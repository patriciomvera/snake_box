import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2470805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762097385646) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 1777877)) (node (node (lf 647199) (lf 1153060608667254972) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 136351522422836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12685025441) (lf 6376087631)) (node (node (lf 7822230218758660702340) (lf 3244315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686313) (lf 15638077639) (lf 8707908163813707907236)) (node (node (lf 981871590655615122) (lf 3211631) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530086) (lf 13893198023) (lf 16040878251))) (node (node (node (lf 73733) (lf 141303419363561) (lf 73733) (lf 73733)) (node (lf 1026915284316102788) (lf 12482723857) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139100906021045) (lf 414381199000682522)) (node (node (lf 401425) (lf 140203706269886) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 6376104017)) (node (node (lf 12282159251) (lf 3309867) (lf 12282159251) (lf 12282159251)) (lf 12550840499) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 1728595) (lf 68726792429613))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 999919527894007962)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 15504023779)) (node (node (lf 84122774184073) (lf 3227973) (lf 84122774184073) (lf 84122774184073)) (lf 270246767524986900) (lf 5436448837) (lf 66528037642341)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 1744981) (lf 139104396091597))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 56630151012419) (lf 486445941139456068)) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 2214846489) (lf 11274616839) (lf 2214846489) (lf 2214846489)) (lf 105016045559987) (lf 8117540287063797563540) (lf 16175194343)))) (node (node (node (node (lf 548871) (lf 62129856946225) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 1777817)) (node (node (lf 1433745) (lf 8523726910) (lf 1433745) (lf 1433745)) (node (lf 1342097980676988962) (lf 116560447045686) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248493729) (lf 8523603999)) (node (node (lf 30238247673875) (lf 3277089) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 15638077637) (lf 1892455)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 855784546461073558) (lf 16040714439) (lf 130857723248810))) (node (node (node (lf 1122437) (lf 141303419347153) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 14630469649) (lf 30239321546787) (lf 30239321546787)) (lf 12685058205) (lf 122610379350171)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 51683221176352)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 12416639145) (lf 6107586627) (lf 16175177957))) (node (node (node (lf 11342651529) (lf 1728691) (lf 11342651529) (lf 11342651529)) (node (lf 1035923583082487942) (lf 100065759117336) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11732696719070832476190) (lf 8389369947)) (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 13758931139) (lf 15504007363)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447603) (lf 7315497029) (lf 132506789404901)) (node (node (lf 10805829783) (lf 16643981317) (lf 10805829783) (lf 10805829783)) (lf 9150418326558640242840) (lf 51132995510293) (lf 9298240007367613317292))) (node (node (node (lf 1679493) (lf 68726725247036) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 139103053766869)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 1630403) (lf 486445941139210276)) (node (node (lf 10404224882845128286226) (lf 3162463) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 6376005711) (lf 16712081641)) (node (node (lf 10805829785) (lf 12214255623) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 990910679573102740) (lf 140203907735783)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722499121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 11658900734477227884572) (lf 136903762026649)) (node (node (lf 1695879) (lf 141304358887647) (lf 1695879) (lf 1695879)) (node (lf 12550774955) (lf 131953610063926) (lf 12550774955) (lf 12550774955)) (lf 1153025970829459616) (lf 14967070927)) (node (node (lf 87421443301523) (lf 3309861) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 15638143113) (lf 495453140528414790)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 5436465229) (lf 130857051963562))) (node (node (node (lf 1105927) (lf 9445818464107210014928) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 15435874321) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 122610245066955)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 6174670880)) (node (node (lf 18143619751945) (lf 3309885) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 13893198019) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 14698586323) (lf 16980484325))) (node (node (node (lf 630801) (lf 141303956185273) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 12819325087) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 3211529) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 57731139264581)) (node (node (lf 119307817394325) (lf 3162443) (lf 119307817394325) (lf 119307817394325)) (lf 99517816152213) (lf 14832738507) (lf 136905372803303)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 414377900465750036) (lf 62129856897071))) (node (node (node (lf 918828892453732484) (lf 141304224653501) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 12819341489) (lf 139103053717709)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 1892551) (lf 130307497681061)) (node (node (lf 102814874558611) (lf 3195235) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945622) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 14967054487) (lf 140203907735727)))) (node (node (node (node (lf 1597575) (lf 508967238012370992) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 12080021521) (lf 125905692598437) (lf 125905692598437)) (lf 12685107357) (lf 51133398212635)) (node (node (lf 927837191354318982) (lf 140754603065566) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 140202699612319)) (node (node (lf 10671562903) (lf 3162411) (lf 10671562903) (lf 10671562903)) (lf 3691405331) (lf 1044953874094915720) (lf 131407277777123)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 14027448525) (lf 62129722662957))) (node (node (node (lf 581639) (lf 9445818464106941382832) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 16643981329) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 999920078253867210)) (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 6778806307)) (node (node (lf 252215324504653832) (lf 3309887) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638464533) (lf 1679437) (lf 57731273498665)) (node (node (lf 6375612447) (lf 14630469637) (lf 6375612447) (lf 6375612447)) (lf 16711622837) (lf 1728707) (lf 16980484269))) (node (node (node (lf 630813) (lf 136904768684216) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 138548666662936) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17114325175) (lf 8389369941)) (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 15369674949) (lf 55531981545509)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 15906513101) (lf 136904835915945)) (node (node (lf 14966841503) (lf 1105937) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 121510599237781) (lf 69826438291503))) (node (node (node (lf 253959) (lf 140754468831420) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542897) (lf 1135028616763703452)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 15503843527) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3244397) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957911) (lf 14027448523) (lf 15906660555)) (node (node (lf 3422871587) (lf 15301640199) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 122060287918230) (lf 17114718415))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 16107233392) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 16711885013)) (node (node (lf 647215) (lf 2089087) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 138550545711156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526513) (lf 8523604059)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 14027382921) (lf 1044961022799544484)) (node (node (lf 981886983952629915) (lf 3244399) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530070) (lf 14966972619) (lf 16040681643))) (node (node (node (lf 172037) (lf 132507192074417) (lf 172037) (lf 172037)) (node (lf 1026919682362613892) (lf 12483436602) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139100906021037) (lf 423388398255423514)) (node (node (lf 663569) (lf 141304359002361) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 6376103969)) (node (node (lf 12282224791) (lf 3178801) (lf 12282224791) (lf 12282224791)) (lf 12148170899) (lf 113813212455107) (lf 131407143526599)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 6107603027) (lf 13429734148748914294828))) (node (node (node (lf 1122313) (lf 6577340466) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 17046839422) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 1810525)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 1876195)) (node (node (lf 101715094462613) (lf 3293509) (lf 101715094462613) (lf 101715094462613)) (lf 252230719546621972) (lf 6241787981) (lf 62129454227497)) (node (node (lf 6375596055) (lf 15436128358) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 51132995625029) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 8389492828) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 116559507521576) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866551) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 1468216364241534982) (lf 486445941139456036)) (node (node (lf 50031738724379) (lf 3342675) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 1695823) (lf 16712016101)) (node (node (lf 2214830105) (lf 11275395112) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 990910679573217428) (lf 17114734831)))) (node (node (node (node (lf 286739) (lf 62129856913489) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 16711884953)) (node (node (lf 1695889) (lf 8523595838) (lf 1695889) (lf 1695889)) (node (lf 1342104577880981547) (lf 119858981978166) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 17248428193) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 15638143173) (lf 57731273482279)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 16040845519) (lf 1071986468854513834))) (node (node (node (lf 1220741) (lf 132507057660081) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 14630920282) (lf 56627600613411) (lf 56627600613411)) (lf 16980091061) (lf 121510733439179)) (node (node (lf 1712273) (lf 17249067257) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 6308986912)) (node (node (lf 13745439023113) (lf 3178813) (lf 13745439023113) (lf 13745439023113)) (lf 837769598330101906) (lf 13758980291) (lf 8781695141208057757862)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 12416639129) (lf 6107586579) (lf 16980517101))) (node (node (node (lf 6198790635083801870468) (lf 15168323762) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035927981128999046) (lf 102264782405656) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11732696719070564040734) (lf 6241869853)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 14295802051) (lf 1859779)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740197) (lf 7315628109) (lf 136904835916005)) (node (node (lf 12819112095) (lf 16644087928) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 50583239802948) (lf 1957999))) (node (node (node (lf 1417373) (lf 68726725247036) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 131952670539816) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833759) (lf 121510733455517)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 15503777987) (lf 130307766132963)) (node (node (lf 10404368998033204142098) (lf 3211615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 7449747535) (lf 136905372803241)) (node (node (lf 10805813401) (lf 12214919222) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 14564352199) (lf 132507192058063)))) (node (node (node (node (lf 1204357) (lf 508967238281003088) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 10201735192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11658900734476825231388) (lf 16711884953)) (node (node (lf 1433759) (lf 141304358887615) (lf 1433759) (lf 1433759)) (node (lf 12550791339) (lf 136351656640566) (lf 12550791339) (lf 12550791339)) (lf 1153025970829394080) (lf 17114587355)) (node (node (lf 100615582834835) (lf 3211559) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 1044953874766020804) (lf 495453140528414758)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 31339772715033) (lf 7583965263) (lf 1941613))) (node (node (node (lf 73735) (lf 9445818464107210014896) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 139100905971869) (lf 122610245066907)) (node (node (lf 3422724115) (lf 17249050865) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 1859683)) (node (node (lf 31338296188949) (lf 3211583) (lf 31338296188949) (lf 31338296188949)) (lf 33538661834773) (lf 14698537163) (lf 1908841)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 14295916739) (lf 15906676941))) (node (node (node (lf 237573) (lf 140754200363224) (lf 237573) (lf 237573)) (node (lf 26940786647049) (lf 126454038577176) (lf 26940786647049) (lf 26940786647049)) (lf 17114325179) (lf 68725718605901)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 125908377182403) (lf 57731139264549)) (node (node (lf 119307280490633) (lf 3195211) (lf 119307280490633) (lf 119307280490633)) (lf 101716973625493) (lf 15906480331) (lf 16175145191)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 33539064422427) (lf 50583239688212) (lf 69826572574799))) (node (node (node (lf 253969) (lf 141304224522429) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 100067638165556) (lf 128104447385737) (lf 128104447385737)) (lf 17248542909) (lf 139103053717661)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 13893165251) (lf 125909316706469)) (node (node (lf 120407060603027) (lf 3309923) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 7449731143) (lf 16040960227)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 102816351084699) (lf 14967005335) (lf 17114718439)))) (node (node (node (node (lf 1597587) (lf 508966138500743216) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 12080783412) (lf 125906229469349) (lf 125906229469349)) (lf 16980091067) (lf 423388948615282762)) (node (node (lf 1187857) (lf 140754603065534) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 119859250413626) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 17114587343)) (node (node (lf 12282175639) (lf 3195179) (lf 12282175639) (lf 12282175639)) (lf 3959840803) (lf 1044953874766020744) (lf 128108608643271)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 16174948559) (lf 68727060930637))) (node (node (node (lf 1122439) (lf 9445818463007429755056) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 16644186232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 999920078253867162)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 6913024067)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661720085) (lf 5436448843) (lf 66528037642343)) (node (node (lf 2080595991) (lf 14630821978) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 1728659) (lf 139104396091621))) (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 139648178307096) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17114325167) (lf 6241820701)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 14832738501) (lf 15638257833)) (node (node (lf 8191210140627843104918) (lf 1187975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 119311307415701) (lf 13503521126143398363182))) (node (node (node (lf 385031) (lf 140754468700348) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248542881) (lf 1135028616763637916)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 14564253893) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3309933) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 14027448519) (lf 15906660523)) (node (node (lf 6644097059) (lf 15301927012) (lf 6644097059) (lf 6644097059)) (lf 846779546229620890) (lf 118761350283414) (lf 17114718383))))) (node (node (node (node (node (lf 155655) (lf 62129856946281) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 16643981319) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 14564368537)) (node (node (lf 9961593105864873607174) (lf 69826438225983) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (lf 17248526497) (lf 6376087583)) (node (node (lf 7822230220957885309060) (lf 3178785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16174686381) (lf 15638143175) (lf 1062975421309026468)) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (lf 828762948696850582) (lf 16040714443) (lf 15235375275))) (node (node (node (lf 303109) (lf 141303419347177) (lf 303109) (lf 303109)) (node (lf 1026919682631049348) (lf 14227767313) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139100906021021) (lf 122610379350227)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 5570617411) (lf 6376005665)) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 5704933443) (lf 13429788193594314162220))) (node (node (node (lf 9739988966106397196292) (lf 1859795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 92369177608216) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 6241869909)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 11953868503918561476612) (lf 15369789635)) (node (node (lf 88520954929289) (lf 3342661) (lf 88520954929289) (lf 88520954929289)) (lf 270245118056103956) (lf 7315529805) (lf 66527500738601)) (node (node (lf 6375858207) (lf 16107044869) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 51132995624981) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 8389492796) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 119858042454056) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 105181121517887267174711324)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 12027736546106338197510) (lf 468429893160960036)) (node (node (lf 50031738740763) (lf 3178845) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930791) (lf 5436465227) (lf 136904835899561)) (node (node (lf 10625473221738958618640) (lf 12080021511) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 972894631594852500) (lf 16175194319)))) (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 17046683655) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 16711885013)) (node (node (lf 1302663) (lf 69826371108926) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 855787295642878112) (lf 69825364451359)) (node (node (lf 10256524826167014998022) (lf 3195173) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3691421747) (lf 15637979273) (lf 61029808365607)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 31339772813353) (lf 8781650092566125297862) (lf 130857723052202))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 15301640209) (lf 30239724216359) (lf 30239724216359)) (lf 16980091053) (lf 121510733439131)) (node (node (lf 1204243) (lf 17249067249) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 51683221176352)) (node (node (lf 18143619768329) (lf 3195197) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 14698520779) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 16711622839) (lf 12470404363979179180050) (lf 16175177933))) (node (node (node (lf 237585) (lf 2039929) (lf 237585) (lf 237585)) (node (lf 1035927981531652230) (lf 116558433779736) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12819325111) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (lf 15369543875) (lf 1876069)) (node (node (lf 88520954912905) (lf 3260743) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740181) (lf 14027432139) (lf 15638257893)) (node (node (lf 14966595743) (lf 16912449541) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 50583239802900) (lf 69826572574823))) (node (node (node (lf 1679517) (lf 68726725247036) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 139103053766861)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 1695943) (lf 128108474425541)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 6375989323) (lf 16175145129)) (node (node (lf 725166411895472272) (lf 12482723847) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276715) (lf 14564352151) (lf 132507192058031)))) (node (node (node (node (lf 1597573) (lf 508967238281003056) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107381) (lf 1794139)) (node (node (lf 1695903) (lf 141304358756543) (lf 1695903) (lf 1695903)) (node (lf 102266259734699) (lf 138550679928886) (lf 102266259734699) (lf 102266259734699)) (lf 1153025970560958624) (lf 14967070879)) (node (node (lf 10268893331) (lf 3227943) (lf 10268893331) (lf 10268893331)) (lf 3959873587) (lf 972891882010476680) (lf 468430992672604198)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 7583965261) (lf 68727060930661))) (node (node (node (lf 188423) (lf 8892402629997261095088) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 16107044881) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 5570207763) (lf 17249018097) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 139652204838996) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 6913040483)) (node (node (lf 2066179465188917542920) (lf 3244351) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 29140480991253) (lf 14698504387) (lf 62129454243941)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 12416622761) (lf 14295916691) (lf 15906676909))) (node (node (node (lf 368645) (lf 140754200363192) (lf 368645) (lf 368645)) (node (lf 2066251531580122365960) (lf 131951596797976) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819292335) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 4058562945784431853606) (lf 136355548954736) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 14295867589) (lf 59930162520133)) (node (node (lf 6789122479188201341064) (lf 3244363) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 14027432133) (lf 132506789404841)) (node (node (lf 12819095703) (lf 139271) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 117112149942421) (lf 69826572574767))) (node (node (node (lf 385041) (lf 139104127525053) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 12819308721) (lf 1135028616763703500)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126800) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 7449862223) (lf 16040960203)) (node (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 14966907031) (lf 16040911055)))) (node (node (node (node (lf 106662426886276) (lf 141303419363565) (lf 106662426886276) (lf 106662426886276)) (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 423388948615282714)) (node (node (lf 139273) (lf 140754602934462) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 17114587295)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 1044953874766004360) (lf 131407277777095)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 16174948557) (lf 68727060930605))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 16912449553) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705591) (lf 999920078253801626)) (node (node (lf 3025491222364862709779) (lf 3195139) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 46734412128323) (lf 6913024035)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 2213861519564692815892) (lf 5167996997) (lf 62129454243881)) (node (node (lf 4228112411) (lf 15301640197) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 14698569923) (lf 132507057823949))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 98967321215016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 17114325151) (lf 8389369933)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 59930430971941)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 15906480325) (lf 136905372803301)) (node (node (lf 1318945) (lf 10200743943) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 121510330671253) (lf 13503584177088541343790))) (node (node (node (lf 647175) (lf 1153060608667254972) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12685090993) (lf 1135028616360984732)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 15637995717) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3342701) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 14966989007) (lf 15906463915)) (node (node (lf 6644129827) (lf 15435874311) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 122060287819926) (lf 140203773452495))))) (node (node (node (node (node (lf 286727) (lf 62129856946257) (lf 286727) (lf 286727)) (node (lf 55528357404707) (lf 16644104312) (lf 55528357404707) (lf 55528357404707)) (lf 68723570860077) (lf 2040025)) (node (node (lf 1302673) (lf 8523726942) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 102266795671606) (lf 32438613270563) (lf 32438613270563)) (lf 17248493745) (lf 8523604047)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (lf 16174686377) (lf 15637995657) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 14966972615) (lf 130857723248842))) (node (node (node (lf 565253) (lf 132507057856689) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 12685058221) (lf 122610379350219)) (node (node (lf 1319057) (lf 17249067261) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 6308986960)) (node (node (lf 1253401) (lf 3244337) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 13893214411) (lf 1071984270166999238)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 5704933395) (lf 13429788191944442740780))) (node (node (node (lf 9740061023700435124228) (lf 1859763) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800968704134) (lf 98966247473176) (lf 819750800968704134) (lf 819750800968704134)) (lf 11732412989545260630046) (lf 6241869901)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 11953940561512599404548) (lf 1892579)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524872212) (lf 6241755205) (lf 66528037642281)) (node (node (lf 10805829787) (lf 16107217008) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 46734814781461) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 8389361724) (lf 1417349) (lf 1417349)) (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866527) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 13893165251) (lf 486444291670442020)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 5436465223) (lf 15638241449)) (node (node (lf 10805829789) (lf 12080701492) (lf 10805829789) (lf 10805829789)) (lf 103916399648939) (lf 990909030104334484) (lf 16175194287)))) (node (node (node (node (lf 548899) (lf 62129722695761) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (lf 11658617006051033448476) (lf 14564368537)) (node (node (lf 1433735) (lf 69826371108926) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 126456051843126) (lf 11745468587) (lf 11745468587)) (lf 1153025970829459632) (lf 12913288357382577569822)) (node (node (lf 10256632915856606773254) (lf 3227941) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959857203) (lf 15638143185) (lf 56631493189671)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 1712209) (lf 129757540335786))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 15302008932) (lf 56628003282983) (lf 56628003282983)) (lf 16980091037) (lf 121510733373595)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 6308888608)) (node (node (lf 31338296188951) (lf 3277117) (lf 31338296188951) (lf 31338296188951)) (lf 31339638579221) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 1745107) (lf 16175177901))) (node (node (node (lf 368657) (lf 141303956185305) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 68725718605909)) (node (node (lf 14161240211) (lf 3178761) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 59930430972003)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (lf 103915996995749) (lf 13758980293) (lf 128108608659625)) (node (node (lf 10671579287) (lf 16912523388) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 46734747664404) (lf 62129856897103))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (lf 12819341497) (lf 139103053766813)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 15503843527) (lf 128108474425509)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945638) (lf 7449731147) (lf 16712016041)) (node (node (lf 2617548835) (lf 12483354682) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 14967054535) (lf 140203907735759)))) (node (node (node (node (lf 1204359) (lf 508967238280806448) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 11275477032) (lf 99517413531813) (lf 99517413531813)) (lf 12685107373) (lf 51133398278171)) (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (lf 1153024871049330848) (lf 140202699612367)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 1044949476048404616) (lf 495453140528185382)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 12396716465226540220432) (lf 62129722662989))) (node (node (node (lf 319495) (lf 9445818464107209818288) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 16107315312) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 120410684874907)) (node (node (lf 1812127763) (lf 1157564759124410608) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 6778806339)) (node (node (lf 252219172996694036) (lf 3277119) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538930286613) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 12416622745) (lf 1794259) (lf 16980484301))) (node (node (node (lf 368669) (lf 140754200232120) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 136349643374616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12819292319) (lf 6241820749)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 59930162520101)) (node (node (lf 7969714099905612644488) (lf 3260747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 6936804533563976614036) (lf 14832771277) (lf 16712016103)) (node (node (lf 14966579351) (lf 1187847) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 121510599237829) (lf 69826438291535))) (node (node (node (lf 647185) (lf 140754468831452) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 116560312827956) (lf 128104984289417) (lf 128104984289417)) (lf 17248542905) (lf 995415378645057692)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914660876304) (lf 15503777987) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3195245) (lf 102815008776339) (lf 102815008776339)) (lf 279253416822489110) (lf 4058707078566841499718) (lf 16040960171)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 122060287918278) (lf 16040911023)))) (node (node (node (node (lf 1089541) (lf 132507192107185) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 12215001142) (lf 810742502202318980) (lf 810742502202318980)) (lf 103916399665309) (lf 423388948615217178)) (node (node (lf 270353) (lf 1153061708313116862) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 1144036915530023070)) (node (node (lf 10671546515) (lf 3260715) (lf 10671546515) (lf 10671546515)) (lf 12282405043) (lf 1663051) (lf 131407277777063)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 1080978823360118928) (lf 68726792429645))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 990912328639266970)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 13060754226330580041762)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986916) (lf 7315497035) (lf 66527500754985)) (node (node (lf 6375596059) (lf 15301910628) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 14698569875) (lf 132507057823917))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 100066832859176) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 8389369885)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 15906611405) (lf 16175145189)) (node (node (lf 2214846493) (lf 10201653272) (lf 2214846493) (lf 2214846493)) (lf 279255615845777434) (lf 990910679573217476) (lf 13503584176538181550126))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 131953475846196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248526521) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686383) (lf 14564335815) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3162479) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 16040730831) (lf 16040878283)) (node (node (lf 3615787041520735256611) (lf 15436144742) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 122059885166742) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2470805 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xec444789c104861d641c28bd51725223e0128023180a2744341888f181326a41878342911f266c4c9899913222df45f4823f08ae02642b180850fb2223a603c02700462e12602c3b103ba22ac22c8387092a099442a4c0397de26a45e189a507722f8c600c73317612ffe3a5885897fb19fc4454bfb804a008412c873311562fe61dc885497ef22d44294bf58b5e17ea5f9c7330e7a27144548bf18c0e214a5f7c02500462fb6186834297d71dbc5d84bd188a62c2a5d7c76f175d2e9e3b788528aef0cf409781bb020e014c000899117a226b408788f711f222fc46188ff11ca05a45d3857713812f9e341888a8aef15dc5f389a497d30c7c1d0838297cf264c00f8be30e661d1c3a289c5137a2bd436084f10e4e17fc3e587e90cfe223c4e8457784862f144d4830f004a008c1218576974f2e9c5ed89a4974f2f9c185830f13520e8c1c18459174e27425f3c3a9174e274422c8383063e2f965d189a897b71cfc5f14bd197a226945f187330e8e1cfc3a289c5138226f436084f10e4e1f2c3f48bda97c70094010825897c31a542ff4ba79332264444588890aea2e9a5e8c02700460dbc185883f10820c3418a89a91362231c4e083b5082a2f444c9801f06b603cc00e84f71705231e1da8415118e2f7e4de821b06b1231e39b88c697bb0c1c24b4bdb911227425ecc7e311312f5e29a864097ab13ac5844bcb91622ef63b78854974f1f640424577978a2f2219ec577134a089c09781bb020e014c0008991174e0cf42bb89a5025e0dac5e58bbd13912f4e1838280977b1ccc5de4bcb934a089c5e589c10d8e1ccc5c84bcb8e662f2a5e8c5cf13692f3e2788bcd8d8e1cb25e5c02500461cec39b89c5137a0c1c5c08bc9868626a25e3c42d00e10cf62bb89a5044e04bc0dd810700a600044c8833d174f26b408788f7117e23fc0b48ba7178b0c7c1d18384867b15dc09781bb020e0dac1b6833c97871dbc5de4bc19162215a5dfc4df0bf52ef61e18bb18c0e21625d7c3bd10b12e061da821b04f50f4e3e68888867b2694113802500460cf44d883d3170227045dc89bd068626a41da841517610cf64d28227004a008c19e8baf170227041eb834307fe26a41da8bb917772ec44de4bb98d6a231a5d8c993003e086c1ac884706461c0c266801c975f26941e9c227175d0cf602a89990006264416483d3067a2e1a463c027004a1b9219ec2c900aa014c0018001067a2ec44634bb78d2617fa5d8c681111627445cdc8a717690cf619e89a905920154029800300022e6c5d888c7918e05aa5d8cbb1176b27345d9c64910cd2ec6012842b10f21e4c3d88b7113792ebe5c089c1004e00943b389bd0d6a1b925c9c993003e2dfe193801c922b262c48a45778aee089c09781bb020e014c0008991172627245bf89ad021e2df447b89a9117e23fc5d28168975b0eb442a4b7f844e2e4c4e4810704622dfa5d5c7e10e512e4e39f8b9313812ea63c98b9d914e21da2bbc12f0376041c029800113222e7408788f511ee23e445d88bf118623fc472857702d52e9e4d48ba5861e2e8e012802306852e861d688568c3313c45c14577933200940108991173608bc042825d124601544cc82f50d021f3c2c986a70c3219142bb89b509be2e0a5cfc4d90a392e6e1138b9a973b041c113823117372e044e04b998f6221e25c0c027004a008c2788b83136a173c41e86e517012e5e3068852972b0ee445a885497271ccc3a289bd0d822e46278872c971f0094010825c971b23945c5c98b12952e1e0428b8711c52e2626c8704970f22fc48d8288970b168c2e74b838b5e18042fd4b81937a1b043a6872c867b0094011833c96ff2de44e0491f8856125a463c903118e247c1444b7d863e0e9c1c24b7b885621e25bcc4f10eae181c39688450bf52dde1878405067d2dd6186838d06852dce2ad807096e31ad43714b6f8f361e7402e4b6d884e01c25adc55116b52dae2d786030bf12da6094837096cf1c0c37f855d0f7e01c25b1c58916c52d963f0879096c70ba404c4b619152226225bc4b700392d7e0be801d02ea05ec294852f00e20a3404c4b5d8a6a00725adc55310ed2d6642483e90c752d5e233846501312d563f788a511312d4e470808496a3034c2e64b4f84021c125a6c4670d3a22825a5c0d306852d261fb81d90c752d1e0be863a968b11441fb4b4388a60fda5a0c23106dd2cfe2af8786967b229c43d4b3b8f02212a59cc8a710f12cde453889a966b1b1c4254b33917a0042598c0db0b992c56008821116292cbe3368070965b10945874b2b86520072594c7890f220af42a98070964f18242fd4b258ff61fe404c4b2391c62c8602e8b1f917e235a45cc8b900212c7636585350f1d2c6e3c88b198d96007258bc011162b017445c898d11a92c4e3a086e2962323844c6895a961f1ee43db8070961b14cc34b863896170c8420a83f69613211c5784b07887a2222582c4f10bed2c0e29784b8960308d411b8aff8022021445e898f11c52bf6471808495f712bc255878695f3146c28c85550b3d2bde1d7815c95eb16e42dd801c95e7046c2fd4af184861cb2577c32306a2007426985e495db03e42f24aeb94fa1cec53f4ae9955a1cec5574ae795ca2b1c567873515a92b965728ac30e762b12572c7370e822b32571c17f002601c2570c02b0182067c0bf808700e1) (ReplayFast.packedGroup 6 0xd0c4d8830b10822ebc22685cf07520e244da89a5044e223c5f1447196f227241ce8bee80a72de44e48053135a041c4d48be908b227444cd899308ae115404c831f07420e1421b8b9b073e269412189c111fe11c44448bb90f9a26f44e28c2184361d845efc6c317b71ea437f48ff88e623fc5dc8bde9737014c4d6810713522fa422c89d1086e008c010888b18fe04f2447c73f191915de2b48c4c80a7041c5bc89c913522e6c1cb80531842274444789cd085621ec3218577004e008c6468c768aef10ac013802319022ee44de857718ed231e1da8c22911f00840118397027a07745fd89b5191a2f6c46389a5086e0ed424883ff111e26e4349889c918f07741cb8bdb118e32244d289c517ba0ffc20a83d9136130864d48b9b18412f761da8bdc984300840118b7913920e5c083813d03ba308463f888a98430094010843706da10f44d884150926124417683b5184132065ed89a5076a23fa4b4c98d12d12e6e5bc89c91352041c5cd89cd114e22cc4e889c5072e3202646c619138132064c980230042007c09e8c7f1116221c21e87cd1362270419086c715ea212a5cdcb7913920e5c4d481071336264c0118021027a077464089d117f626d42d78601170613b42fc84f1112a1a4c34e89c1137202645ed8b9b134a0ffc1da8c8b85f61232644c60119112fee013802317f532261cb8993003e1cec5dc89bd17b626941da821b118e32144d883d907fe0d6442483230bf6321e274801c990b0c8420a8358918f0e5c5ed89a5061620fc18a88c713612f6e1188bda990326a4441802100462de44e48397027a077442f8107004a22dc63f888b110e10dc1b6843d0f9626c420a8c83134a2f6c12c8c8113821ccc3a287270d8226f2641c3b5060e1232640cbdb09e2270263fc027004619fc35186830ba626e44da8c7d8b6e23ae30085f8919b021446688ea98f710141ec4c7993822ee44de4c778ba626d263ac8470f1130160be864096f3041c6028b78988b0e2c42b4c058c0e0e2c42c87570ede26941c98399135a30144d44b798c0e2de260dc8410b9d2de6622810710a62e8460d8b79135931163038107004e008c45889cd188a22d44e288ab13a22dac2d785fb0cfe13c463389c098e70e9c42c4c71884221fa637c17d07f931b63de807098d70b8c1fa4c69885621ea633c7cd110d31963eb888698c7136437e4c618f8220ea238c99b003e1ccc39d873711fe27144de8427085211c42cd80710f7a20ea62fc7c11891317622c8be898b71f3462cc6b50e21307635a871497771ad43e687350e252ebe2268c1c9187090c394412f864a118c1fb4053825e06ec083800113222ebc1b1810f11f2230c47280531776266c4c989991322310c1cf839d134a26a45e28243047e2fa44e0845908ae274404c8563010a314e3ec8888977710dc5dd838b073a0e0c18f89a8977704bc6214b8589e21c9a47fc7330e6e2eea029c9c900a606ec0008991175e0d8c08788f7117e23fc0b5812f004e008c621838b18a6215c3018b851369315e35485650a413156172809898a722c445589cd13a21a0c32486aa98a3137c3884baf975e26b2627c6870d5e31362b588869837009401087330ede306a625c3b910ad2de63038b78975f2ebc0978c4307160e4c1cb89a5177a2722624c7c300e1311e1e18858975f04bc013802318860e4c1c78397134a26a44e488b1139a2ebc622cbfb13692ebe3018bae9887008c010813c98831da44294c3f89aa177a5bcc853044e2de461f48fd931a23f261fc9c10ede08c44d24c3d911615d44444c3b8d36026261cc08502d6238c61bc98f11fd30d644d889d0d3a2c92616c325185930ce3ca873516e130c629a863e985f221c1698446985b106c1fb4c2b8fc6226a614c4371115309e1ff8346984b1f4c4434c23860e1252610c2551349307e21083f6983b0c941c14c1b84b2269260ac7f91131303e26d807098070c7c1d3838297e71a445e4c5330c8115de4cd801f114e21ec43c86710ce60cf63e38070825f15dc21b812f020e00940118c03067a26b41d68c0e86d313a42fd433d886e0cf40978161004a008c1b48bf313822f2460a4bfb8cb2174a5e4c025004630644d28bfb179130664558c178eb20f0c42a4bf3886e0584012802317e630564e8843d13622c2c5e44bf3915630344d2802500422fcc12c4c0d87862ef2601c577086e0cf409781bb020e014c01280230002264460689c1180626b40878be911ee26a445f88ff02d20f541a14c03939210dc0ee8161020e266c4c98369180626945f187330e8e1d144e289bd0d8213c439387cb0fda1fac3f4809913a2076c609c67f110d30463f4889a981b272421b833d025e041c012802317b6269460689ad0752303e5f4838313520c2c1a14c0d825e0cf44e48bdb134a041c1b48c03804a008c6018bc8981719c443b4c03886e058460189d1087a302a601c43703ba058460189b9111e0f3c605cb0b1361300e4cd89930d26076c5dacb251141223e1da81dd173612442158bb48aef15dc4e4833d025e06ec08380530002264460189ad021e23dc47c88bf118623fc4728169111e05aa604c60310b1223e0128023111e302c4e08c091336264c00f8b7d17d2091422b8af5013213e42fd8603180e26d2605c02500461c246048c0593262df45f482e504912e4e3018856911f)) (q (ReplayFast.packedGroup 6 0xffc2464d7d814e02941c58391072e286c50986051ae303e40af4d6f8f26218a6afc6f1164628fc521867f0c8602a4053808b010e222c433843707fe1a7c24686290742286c2028d5f1445345605580a51a29332666488669aab0c7c50d4d4d82422c62669c35b01e62c62665c44d14452da659a8a3296a70eb442c4b239a9a022c04386690d3d1bc602f80630d2619ec6a6867f0c8602a40538d7d14761bc446a8a1f1646284c1cb88a7092e12541ff842b086e286c18686ab16d20d02591cd4d0c0202ac05380a502ba057c2fa85dd0a29235605480a7114e334a378cd4d1ade017c03186930cf635f430085af0156029446a86f107522c8c5c1851502420de426c884b1a4a1dc2591c08b00c613a427885371aaa1dc246acd6f146e190c6a6805f00c61a4c33d8d7d147619fc05580a50c02147428d84bb09b2137c2788a2f14662b9435a87110dc222ee40386a68de3353430086430cfe35bc51b8d4d00be018c349867b1afa1ccc50f85af1b06284c35386ab114e164c2ca81e303c222ec26f85f509fa13c42f280d311aa1d9c1e4842b1ae20d3437848d594661ccc4eb899b0152029c04d8a2f0ee21ad41da8715143608dc1868ccb010a084459148bb943e16bc4eb899b0156029404d808713b62e0c28a8cc7097613644258a2f0d661b843cc8807166a017451988d50e2622ec11b8b529b0735bc6a6805f00c61a4c33d8d7d015602944ed899f1b062e0c28a8115099600726c1c38b143e02a405380a50bea13c40ab8a3301a603e450d830d06820ffc6c18767142e08c44538493086e0dba6c1c3c10ee135f6451860310a635f43b78a169afb228c30188531a9235f43b18a2e9afb28cc45188530e66215c6be8d7594361ad41c588a3075a287c118830d1ae93606186833e9aff0c941fa4d7d9146312a6bdc79310f135e621b889a9aef137c6844d6981a635a26bac36f0e2610dc3e5889a8de3276c4cf884b0d8a1bc400e8d7381e60d7a6b8cd4d0b5e276c4cf86c310960c8c6b8801d09622e0a6b8c5af13b6267c4238323003a134c38284b90bde2bba6b7c05f00c61a4c33d8d6d914a343a6b5c11b17e935a625d85e49acf083c5b84d4d80c6017c6a686930ced3536694867f1486353451b87ab015602a44598d5d106d359610786e49ac71e041fe4d618f5602ac05488b31075357e19283f69ab702ac054883910de20d26a6cd2900c6017c33b85b70c4e353450f8a430cfe02240308d5b0d8e212c19282950f2235763e588869ab7290c33f8d3c9ab3314428a4d578d8e28ca6aac08900c21ec4361878f10960c9414a4d4d948619fc6a64d538f261b826a8c4f114652e362718b8d0109353e595884a9a9b0d8c05480a70112276c6338a3309e2221c44587cb086e10f451186c708361cc4393848d04d2091a6a5ca331a9302ac05284f10eae181c28d4d4781c20d0a6a2c6b51a8708c43894d418786285a69fc769146d34f66338a329a770c344214d398eae214a69bc0ab01521eac41d4d35814e0294699c11b07560572696c0a7014a0e2c1ce8d2c9a631eac43c4d2f8152029c1c5891e9a5b284c695c11b02b934a6031805f0cf9349e030899f043d34964ed899f0d920072691c31f1a431b044254cd78152029c1c5839719ad347e1ff88669a3b083c1a34d1b89be145268cc3b91435345e3f9889a9a2b1ccc28e4d13852a1e3a067c08700be033c0c04d1188de215a687c0ab01521f8c686c7ab106d342e3e588349a131f2c3884d078b7e05fa682c3ad143d340e1ff887e9a0307843574cff914a21e267ec8a510ed33ee18a837099f310dc21e84930836288a67bc4bb0bcd33d63c9887e99e708c438a4cf18b4a169c58b4cef86460072676c9d71336026c06b80df162d2cce1ff8358917b263c45e48bf917e13045994ceb96460212674c30d06e1339e05480a70722335a672c0dd0681338e4eb899b013604240858b0099c31d6c3934cdf8cfe18ea66ec8d500b9336e05480a707160e44246844d143d33662298492917322ec45c4cd799a6287a66ac0e10b99334e22c849499a303841a04bf38b6e2fca667c0850fb623a44b6898692a326344a84ccd8956153c26e4c0b8b6218ea3e0c8b3199a2f1c3e08c0a999b21ec43c867318bd332e1a18345071633261ff8496998f03240924cc58752090c1404bc7885e2f1a661c5590aaa1bf2660c3a9070132fe5ad8536997b226444e845d16c5324e27c8c92997716e427b8cb90e4e17fc3f687eb0246026265cc4f70e4e1cb43f68246996f156c26e4cb1995a1f143e38cb0996b1b043814cb3995a1f0c3e08cb1965e01c4657c42f10f532b643b8879085a2cba655c5b70c8218e42ff80c70cde05fa654c5f909fe17fa653c1c903aa124a597c66f165d32963f7859b1071328e22c889c994310ac1ad4c9f89de1c9a64ec8450bc92fd63028bf499371f843934c498352157c6244c99860e123a64bc4cd0e052fbe1c88bee992b0b9c1404c938fd61c9a648c7930df9323e1908b34991b089c3984c8989fa1792640c2b900e131fe1df885698ef1b1c3934c458c263112626c60b10b1308e309885696c31f8c5b04be3810a111c49bc8e7130a24da5cdc2270e2d2de610d87610dfd24b64c7892c91ff1eac43b488f8d86212a238c66910fd014e0838b791392014c23889ad073a009c0128023174a) (ReplayFast.packedGroup 6 0x349450f8d4d1c0e1acc37880871c1a290c45080cf0f961b0c51787410d8e1dfc5198c511955383670488889c171e141fe4e098f9a355a703c84715de267c4ed84371c0e290c21e8a2308360fdc0be8b189c0f10dc3788e03914e22720a5c437143e02a4053843d1446106c246814b1c01353657785b71a9a212c3788aef0b6e17fc6928b69010e276c3048cc6819f1bc40674dfd914e290a6a6c4f11a993786043805f1b2b03340bf4d4d95de34a45138b690b6e1bc432184e914661cec26f86091426353441e8cd51b29353638887cb0f9a37f45214d2595de34a42db86f11a4a35346f08e030b6e12c43208df1109537863788aef0b6e34a46928d4d0b6e3782702c0e10ba5380e5bf884a9a9b28cc39d899f13b6380c6a685fe9c071acc51984df0e221f346dd8a4296ff267c4ed8b7e9be3021c02f8325064e05fa692c6f115de16dc69484f10bfe04846928de1810e267c4ed8dbf909616dc2ff8121064a2d746554d058b6e212a5b4caef0b6e1bc44cf89db0c862da468285f9024236fc50d831f1bf536fe2db85f9024228fc4cf89db1b42288c58c8db9864a212a6aac7cb0f11353e4cf89db09ee0072682cb69147e2bbc37886431a0a353c51985b70bee13dc50f86c71aaa0e446cacd51143535563638107143e267c4ed886707fe354450d8da1061a288c1b884371c02045400e4d51933e276c677884a9a9f287c682810716d228fc6f08aef0b6e1bc432185f71a9e290c6aa8d510f96228444c843706e20c546dc8a229aab017c0318d7d0cf9354626f8a1f0b6e021c4ed87110e2e1acc35a8227046228bc50b8dbf015202941e087670501353e26f8a1f0152029c3e688670e2e222458383ff046210dc5118a171c0234f61e0848c9a0b2bbc2db86f10bf12da657785b70de217e46828a430c861bc457785b70cd2289c6f08b69023604842fb8a1309be34f46a887cd0e2220f42e6884b01c2355269ec6b31a4a37c45194b69943e341452186f115de16dc05480a70112021c4cf89db0bee2da41c583970722284c50d842b022a123423683211a792da650f810715de16dc6a7837106160f4c5b44d4f943e041c57785b70152029c21b843d1446106c2468e01022a353c6ca83729c03021c4ed8df7824a331c6e2c0c707ed353e4cf89db022a0f0450b8231146613dc6928d4e9a0b1bc457785b71bc217dc2fc81071a0a046c6878a1e9b2b267c4ed830b1a7b212c25a801c9a1f229c44e8d2f1b29341608384df142636ec50f8397114e226444e87cb0fe610dc5198371107e1c42577c05f00c619dc3788dc515de36cc5194aef8de237145158aef145e37dc6828a3b1a1e28dc69e8a430b5e17dc26f87410d6a37fe38887cb1bfb229c44c4dfb9632212a69ec6831b6634f26fcc20f0685343e68788b31bed343e6fb8a2b1bf2343c5214df98d0634344434d759b6e17e2682cdf715de37143788df91a0a290c44c87f31466214c3998857145e1dbc50b83b91ae934166e28df71bf237ea67cc0a9014e10dc67c8d050929343605580a91a1937ee515868310ae0eb450f888b19f302a40538cf89bf322c46fbc05f00c619ea6fac6431b2137ce05580a90f261f8441a4df18f9a1c42577c05f00c62bbc33d4def863e212a6f6cd7d1a5a287a6f5c321111d37a6192888e9bcf1d2c3944b9f8ec62e7a6f2c733173d378e4598a369bc302ac05287330e76354428d4b9f815602945cf4dbd815602a46de4ddf8f9a374a6eec3211095376e595829495df1b0c3d8805f00c619dc6e280ab014a01844cf89db09b21bf438285150ece087c6ed84b315de212a6edc99f13b600746ecc5af1baf0c8c4254dd58ebe318a6e9c683110d37462d785f69b9f1b0410d874f0e0537363dd887919aa10ac50d491f8152029c1dc891e9b971d3c37e4dc991ca0212697c38b19ce34bc50d4dc78fe622626e2c05f00c6180433b4d0d8f9634326e1c7bb19fd370604288e7130a24240f24dbf998e212a6dec7bb106d36ee4538ca2819f033c44e4db988a6033a6d9c5af160936be4258b3b9b6a2caa067cdaf0de222846d983f507ee36e40678b3a9b7318b46d5c17d1b56212a6d9c8a71b6536de08383709b6b212429a8b1d07e619026d9c9db133e2cac42486f10c86018c02f8a3f0cf614d432083f31ade2c726d7c6f113b6018c02f899f10e636bc4248b2b07d22f5c33d4daf90e61bc4031805f0cfa19ec2d88dae9b631e543704daf9142212c6d5817d1b5b19043c183fc9b57276c4cf8b189ae3029c05283bf0c2235c26d4c64310cd369e45580a9014e11641d684949b3b367450b4da58152029c2468895092d368e307815e9b4310144334d9f9a3e12326ceccc51465366e2d8884a9b33211c1fb4b23815602a459148698f2621a26cbc76d142d365621b845319f6288a6c9c40510d536363c987e3106d357e3a9875f14661ad45174b238fc620e2378cd5f0de22c8c51f8a430cfe190c6c64cf38d6a33ca6c8c79510c5363e04389db028602fc0924d8d8152029c44584371a3e124a6c5c8010f0d352e3998d4b10b1362619083f69a9722d41e18a37142e1cf46a54d5f8de2022c043869f0c52189c6af8a1f164628fc521867f0c86362423b847f110e222c43187cb087a1e4c51183f7108e1e1a6c4c6f1164628fc521867f0c8602a4053888b1b0f219c6c2c4371b07))) (q (q (ReplayFast.packedGroup 6 0x12408a8e2f155e0c1c3b68281003a093427482df05ce146428d8ccd095e20a43c54e6f8f9a3992717caab1cda2ad430489f3136e39bc7178849165639c627485f69c5f27cc4db8af5022a38ba737c7cd182539b64f98a27186a37ec54486b5115a229c5578ab30f2a1b8c1008e6b0f96205438982ed0586089c71b827a9cd739844504e699cc6399635a86e3102a1c4c1008e649ccf1a4c4504e6585da089c13c4e61914e2acc4568e61155d398e3e588a11cc31a4c5548e5f8c92364272ec1c7033a07b272dc4d700e139663b588549caf1d9442a4e558f2a2192729c76f10b1394629884b89bf727cc1d48325175e04844db8af51bf5393e3b386fc9c9b289c4db8495091a22cc1ff8419082e2acc43280710f26167441a4e4b8f7e20ea724c4cd0a31391e0b883f69c8b135c37e4e4387fa0fd40d08b289c830e2c1c88a771c7f10542464e3d810a37fc4674c6d8f261e223dfc7bf18d938ee17980851bfe248a71bc8a7156622b455787cb144a27c43998e3714c61d6c3b38aad15561ad43ca86e30dc21c4440988150936159c14f82f31c73138c4918947931a251a71bc2310fe62ab271ac6e30dd21adc2624e338d6a1f343894e3184860e02717c9f3136e37ea716c315087a0f62715c639057a06845ad80709a6f197c69b88669c5319cc338807084df09c4137851c9c4f11fc23983809c4b1cdc38a4e2386ba0d640d580fe9c43115c08b83829c3f00bc3814c55807e315270ec7f108ca226a70dc02b005e179270cc6071881385e3ae87069c2b0c3c1868a869c2716bc708c6030bc538362ab887696af02645ab8e0c9c1f11ac706c69d1139381e50380989c0307542ff4dff931a23826f8c02b005e179a6f2c7f31bb7114c4504dcd8f2a28dc3a98df292ff26344bf4db7861e0cfa697c8a71a5d36ce23183889b5f228c44c4dab9152214a6d3c2270e29357e25d86e09a9f1cd43704d4b825a1ac2694c6070a3933be4cf89db19dd2e7e3f98d5e96eb18345cf43e987e6212a0a5c14b1476181c57785b70de217dc2fc899f13b60fa40908dfb1be234a45bf43e98de22bbc0a58a3b07d216dc2fc866916ea289a694c4b10c812dd650f808713b622c448f885714360f141e18a13198e285c070884b0d8628bc391c20f16e90fa61f4814b1476017c03186030cf90fa63918a3f0c8634a46a58a1b1a9e0fa46d08a229afb22ac44e4d719156215a1f4caef0de216dc2fc85f70152029c4cf89db165612c425486410bca0fa41f78d8f0919353e577814b14761c8c37885b70bf2352c4cf89db1a9e04546fd4d4f943e286c18685b70bf2041c04389db142604941c780c71ae2290c6a783709ae316dc2fc80c71af9352e5778d29029628ec37885b70bf21c8c04389db1ae2049466380c71a96290c6bec84b0c821dfc6afc8ab1131352e2db85f9018e287c6a58d4f886e10f46a78a229a9716dc2fb8d4b1ab722d46254d4f87fa212c3c286409a97222451b85b70f9a382451984f71aa1343e42085cc8e47052c51d8aef0b6e1bc402f80630cfa180c39185f699a71ad439c8d648e47180c1d68857116a352c6d38a431a9228dc26f8a3318b62e7c517414b82961c8a58cc6011b651c8e51f86431a1e290c43383ff10c61e4c3918aef0b6e017c031867d1632286c6d08a23064a11346d583f6963302a4053808900c2267c4ed831f074212341ad843701e622243e58b191a9d1c8e6878a43147e033c51b86430e4632ae05580a9014e218c433879307fe20dc3e58cab11111c8e51f8723019e28dc32188630f262bbc2db808900c2267c4ed8df310421b1c6a74b69886e36da391ca1f1a1e290c51f8aef0b6e1bc402f899f13b6018c3218a330e4610dc21e8a230cfa2da443188670f260ffc6ad8a2f1abe334c3598dae9abf0224030899f13b61f2c3618d4e9ab70aa41ff8a1f087a288c2218445086e275c04d899b0d6a1e7c66987d7110a0214471898f11ae017469bc1930d55334e05480a7091a287c38987110462137c50b85ff07823802391c723020e2bbc2db86f100be018c2fc86010cf91c8e5198a1f1a1e290c51f8aef0b6e0224030805f133e276c03186430cfa35f4431886711120dd41b8879307fe1f2c118830b061a285c50d83b519a6353a0a5cd37019e28dc6878a4315de287c2db86f10e4617dc2ff814b1166290c68688888e472bbc0678a370b6e1c8c6ad87cb1abe35826dfc6c30df9357e51984df0e66357c3884d5b9466137c5778d5b0e6636fc43787bb1a1a31645174dbf8e6628cc26f808900c2267c4ed8d4f0d661c541188d969a9f212c3c387890a6a376a391caef0b6e0224030899f13b613dc391884b16561eac3f08d4d852a1e2269bcaef0b6e1bc46a685ff1a6e17e2391c71b0e46356a69bc0cf146e353c2828d369a9f033c6f14d4d819e28dc090811b1426353426f8d4f116628cc5778669144e190c6868d370e661c4441e86b51b9a28ba6a6caef0b6e1bc40908087133e276c58c8dbe9a4b041c2ff4d0f819e28dc3f186f1019e28dc456889896d31cdc51786011bc9033e067860116d132ae21b8492819f033c5778d291a4a35344238803109a16dc3788089010e267c4ed86c716321b0c5738cab08da05f420d86410f0a0fea655c6c714661acc57785b70de232ac2ff84df1bfd32ae50f86f1020e343a067caef1a52) (ReplayFast.packedGroup 6 0x30ec5578df71cef1f847264e73883639ca61dc9f315661e5461d4e739bee1232732c75b1761396e3ad84f10c120124140851b04822bd42fd85f7023215f404c47019556010c556875b09e227cc51389b7115a229c5578ab30f2a1c0472d8e77108e212439388910bfd396e4568aaf114e2acc3ca8dfb13e630ee6fb878b9cde1232380c75b09e21824024828104822bd457c88910bed010e6fd8a89049e27cc51289b513e2289c4db80430f161b343b38e6d176229dc558830d07221c044938ab516ae123c24882ed060e0c0455787cd102a20643c9858f1876293464a8879156532561c887cd190e0c34444844508863a12643c2350d7a1c4a61dc7670c1201240f58e5b0a392d5e51389b707fe106c20c8417067e2acc038820109ae21943c98706924f226c44e8c3b0d3601245ab82fb19291c063b38bb1144e26dc38082ed060e0c042418aaf124e2ad43e688150f263a2c45b492789160bec4f98a27136e2bd457c8891164a17fc0ed8177190d1c063b38e6d14ee37ec544830d17622ac41c8892713e628944f88a27136e3a1c55a8e7f155e39941ff8419090a105c739833f0f7e3934038822704021f2c26b87130d661c0273fcbb113e6289c4db8e8d083639fa746c803116d3a1e526876717622ac46fd8a891cda29dc1c8830d079627cc51289f1144e26dc44188ad114e2abc5598e7f07fe106420b8e73067e01c4113820109ae0dcc1b7810b126e1c4c35988650f261c0249bc7cf0fa2021449b84489cff38bc246884710922cac72e84cd09d20fe437e877d0971249e304804902b60574069848b06860804141478b93e6289c4db8aab124e1e2c61d8ab51cfe2abc183876d091e3a061ff841b0832105c55980710b3a21943c9883a9cff1f3473d8ab30836123c1768d7b1029398e72e83f69877226c44e858b0d3a2d5c17d848f1d0212523c5c927008637ec5448beb0f1630ec55a8e63155e0c1c55788b3156627cc51289f1144e26dc73283ff0832121420b886700e2393432186490f962aa460985b70a5a18e2732ce2f091a212459581dd09d2313c2ff867f110e222c35786ab0fb211142a18b118b2e2c440424e6395561ad451389b70f9a38cc1138e6305da0c0424188150f261e547458ab29cc72aac51389b704f6080437187951566106c73f4c3b95561ad44f98a27115a229c5578ab30f2a1b8c1008c3b04f6089c731871298770bb417d88150f962be65a68c3b11411e2e5558a27136e1db4557878b156a1f347198c5b044e137c57c8511116e399420d87931d0e0c04745c87f165e3a266e98aa89d0f09e473fc48d1c5e397419083f91cd30ab41124af993e626dc57a85fa8f171db45578aab13e626dc4538ab30f2a1e2c73b8af90a2239a273bc8a71566289c7178e6f87fe2192717c3f71cba12323c5c2770f152be642483691655249e5558043136e1824024815d03d2249c7378ab31cee38bc3c58ab4924f1824024815d0916394c55889270eda0a04141822704022be25dac32107e92be635a8e2509be146425d86e4924f1824024815d091637ec5448a25136a2abc57c8ab50f9a1ad41278e650f2e1e647198c5b044e08dc26f827904021b9425d849b098a14544a0858f1316206449382f295f3229c559878b8f2a39a2021cdfb1512093c4f98a25136a27c451389b7020e1e2c36687671cda29dc1868af9156a2ec4558804307220dc41b984450886089c11a8bb5149a39f45598e7f05da3a141838aae9d0b1f3440a88190f3a15dc04288e3131e2dbe46b890d16de085406e83429cff123c13d83ff1c93080419f4bb58ece04643048049022a0a0417d8099003a13b472440438ece2be455a8dfb151239b453b830d020e2ed4526838f06e6089c7398e7f155e0c1c140848d0086077409d4e7f93e626dc3e68df71cfd2ed67368a770ece1824024885915620e441868373044e0a0413f848b04022d2c0af4af98ece27cc5138af91136227434e869b16ae0bec173848f092a0a0420c814503d92be66fd8a891cda29dc1868767020e27cc4db88ab115a2ac4557839106e6089c57c8df7176a39cc73fcdc5091a049417681cf102a0fdc3c986c31cf32cac73ac4cd0df939ce1ff84831ce52ed64f98a270f962d344508125198e1a6c06383fd0526026257cc9f3144e0464304804915f22ed2736c21b19092be634d85f515f11e2e6fd8a8913e6289c55586b517d62ac47368ab50f1639e452683971cfa2acc73f8aaf060e39d42478e8383923a0620c81ec9cff1f3473d4e7d883612446e281c9024939ee3ca881510ca0bb41ff848e9cf31e2c5558e6d156a26dc08c80491cde2acc7178e77955e0c1c3b6848f0506105420b82249cdf012430489f3144e26dc20d848f09220bec18081eb013201c427685990a2a132465b855d10f938be3ca8e6e8f1737ec5448aab17d62ac47368ab50d6a041c4f98a27136e1e2c52683971c5e2abc183876d1cea07740e4848503da04ec663806b034a010c1ad8225050539d63b683071bf62a24726848d0f960ffc20a8713111229dc11383671ce70cfc100827a9bef07242428df69c5f2ad46fd8a890d6a200c3e68e3311120d9c7398e2f156539ce20d8dfb13e6289c4db8dc5024a073c0eb81c91086221c24685a10d060c045548b2f0c7537161948dc49c5f217c45b478b9bf61c244f989b70c12)) (q (ReplayFast.packedGroup 6 0x25b446e4e33907a1b82717c177003934963c98704992b19245544c3b9066156441c4bcd9cda29da5b7c1cd0929250e083837291771d9442c44b78f96226c55a87cd182e2ab2021cdfb1512010c1c583c1076a29dc25b88bb156a0c344f989b716de250c556875b15ea2f34557830709e232546924bcd80860e2c1da8a771bf62a2418683c1096e22ec55a8c3b136e27cc4a18aad0eb613c457a8b6f1a4a098c5e64d25944e252c423872d044e399257ccd2506e5250e5b7824f1bf62a24021838b07820ed453b84b712862abc183876d15f12cee252871095f3325464388bb156a0c34513894b10922be459d4c95944e26dc7404af9949a27cc51289b513e2289c4db849312960774595849915f20db44444c7787fe106c4328ab298d71ad4555494396de093c6fd8a8900860e2c1e18ab107820ed453b84b7061a30ec45d8ab5061a250c6e98b3b0b6e2aa261dc3ff08362acc432879515561d9c5ab4943846e293445d8ab51ba62aa464389f3144a26d44f88a27136e250c5558cb11566325444482ed06da124c4a581dd1656126457c4943944a26d44f886b518b631ac4a18e9b1565250e3ca88650dc2102c24d894296df37ec5448043076a29dc25b88bb156a0c343e58b6f155a30d6278875b18ed2dbe3e58a25136a1f3455783070eda20cc3c987a90f562aac55986b51c66210a57cc13b026e011c06a88d1117b22f4008494b9cc6124a4a1c81510260bcc2a08929098a23864b68942917727cc5138c34896f010c1e08a4d1bf62a241da8a77090e11fc1c584b715561d9c45d830d049e28944da89f115f22ab44a58ab51ba6221c4448aa90d121a1c22185b7010a2cec470836d131a233c023813901aa2c0435d8711094a210a59dc3730e2e041c26f8e2e964b19fc2ff494b915a229c557894b15652be63b389f3136e13c43608af50e5a089c1208c3a92970c344f98a25136a27c45138c871676089c11b8af912961e7459281b316de263c4718925010a0bcc2c9881896df1e745b7494b944a26d44a54af993e6289c57c8d9985260baa59dcc8711060f2c4f989b513e226dc1b9871306de1c5c0e081090d76137c00888c115ea262c61d89350582112245dc8bb156a3a645578b1f8f9627cc51389b70d861ea43c48291106a0a4c2ce859b00e202640b68e7907ed22ee3e588ad114e22845578ab30cfe1a4c55486491176218a4a5c815102621942ca840d08162396179805d163e249225bcb3b00860e2c6fd8a89076a29dc23f8487061a0f044f98a2513e212dc55788ad11662ad45598e391112221c6e98443088a19fc3438aa9010a16dc472898b129639ac55684f10bfe041c6e28373024a089c0bd8d990e5939ae35a8711108612942714e398f963a5c3e589f3144a26d44f88a27136e1ad43eb87d9108638cc3c9879f0f4220d42ce859b18ea0a4c148809900e206cc0c38cea98eb31d41fa4e3390ca218c370840d0816197424f894180ba131446c872f9316250225bcb3b00860e2c1e18dfb15120ed453b847f061a0f0412789f3144a27c44db8e6b156a3a647468dd3155216dc74d872f182631ac55684f1187617fc1138dc50e5a049425b81cf0c8131ae71982371c711cbe74c824f144a27c41608e39155a13c4120872d0e5e211c6354e399c72316a74dcdd3155216dc4f98a27136e1e4c74d829118262cbc31c8b5f0c753a6e1fa8b1d16553a663e587cd1d2f2ab474ac4f118ed39ae1c58dfb15120ed453b830d049e28944da88a715661e5473587cb10ca2054409840d0816165402e88d7131e24941798e37858a0b0c1b74b3b8eda2abc3ad8aad008637ec54483b514ee11fc1e0824f13e628944f889b71c6e2ad47198c5b0f9a08dc26f8dd3155216dc71c8793182617fc6e28125039e2cec1fb4e6185260fd271cc6b516e21b8440a88130422126c17985931c7138de3ad8aad0d6a37ec54489f3144e398457c87cb0e2608dc71b4e618eb62ab435a8dfb15120b0473088a10f9638dc3894e9387fe3a460698340927f263c49f4e8f883621e2062c0c510953a2e060819f02053a1e02481549d0b106c45b4e838c92218a73fc6430d5539f603884d70f661bf273dc847165613ac3934e77855a0fd2739c7f31141249e3e588a08e030b7c1fe40439bf62a244f98a27136e010c55684f10eb62bd438086c11cda2ec4396872714ee2ac411382410f960c341c88c3b124e2ad4732c373020e38be60985fe987727cc5138373020e17fc7178c1315691c064db89f300862ab4278875b15ea289c3808927156a30ec73985fe9927123c24a8419039a07b261dc701144e27cc0218aad0eb637ec55584f1136e324c18382fb155e30ec73e8ab31cca39ea649c48f092a396c7414701936e27cc0218aad09e21d6c57a8a270e020bec64985ff1c5e2ad4739cc131ccb1f2c63b4e2f91222be2649c70109060bec0218aad0eb613c46fd8a8913e6041c7328ab1187629341cb8dc5024a073c1fb884706161cb41138372987727cc51389b70c12012408c851b0a3202642aa857d09ba16e42fb47019556010c556875b09e227cc51389b70e022ad472d8c3b176239cc7468aaf1926121473b4c938eb613c42468e2f108e21243968c930bfe09040e680989ce7289c20d8e2f108e212439385ff1bef1f2c6094c3b936e289c4f98043155a396c6fd875b1ce6) (q (ReplayFast.packedGroup 6 0x1d8c5d84e4b91623a3a724c3b91909391e1da8e6c923f22c448f4cb7805e32da663c03d198d167e055859e81fb00ac07e40ff805603fa081c02b02050c260548308809700ec02541ed814e07b25b1c04116c5049601e8124848f00fc123410580560412125c03f0495093601f824c849300fc12444dd805e1372112c02d044908860168220844700b4111421f805a087a720c0a71cb938be0158e8a999b00bc6664dfb864a38c257ac8b315e9324e024815c98ef14cc31c4c018b3214525abc4f90e612cae10b807096370f0c72c4af58836312424b494b906615fc41d4805844e0dba25bc5330d8e1fd43c340438086114c55a89f3144e113c2288099086e26dc444888b0f961a0c554853317e60fc40be8b1a890f14cc2c642678b6e17da080c4371111010e243810108fa105453b8dfb15120c3420b8a27136e106403883ff096e010c39982671556395c26b8ab107221ecc402426782020c1c55784b71296010c3a08c76820312dc4a5810100863034558826716562aaa133c94b090e105c51389b7083201c4021873315ea13c426b86c10e5a098413387070ab2145a57ac4b7092a252c243841913e6289c4db84f11cb62bd40f68c93039217fa25bc487008604044a58483096e37ec5448ab1090a39046008aab082a29dc186873316ad30065588b2b8e821f845574487929604043f084b71562010c55787411556252c080873313e6289c4db86c11656121c3da87770f661fd471783f896570b9c171872d07ea13ac5954b5f888622225aec04902bd252e0218733144e26dc5568b5d1296106420b807116be2ac45748737060e16747258aaa96bf1ccc1e18b5f155e0c1c2ce87ad10752d7e39a8e571555252e5ae8aad0202010c39989f3144e26dc5af8ab115d21cdc1838aab091e0f044a58847091e0f042498e5d07f21ddc2434b5f8786123c1838c0096bb37ec5448aad0202010c3998a27136e12dc5588ae90e6e20745558b5d16be0ffc20a8419082e29dc038830d09ae20125afc043096e2ac45748aad0e6e2aac080881d0e6627cc51389b70d86121e37e86ff16be135c10c807084c71ddc37f41018202010c3998263060e2abc2438c1715621d0455588e38d822e12131c26308362acc20b8a27136e106403883ff0202010c3998c3b155e121c6068ab10e822aac36084d70dfa1e4c4324487955e040447142638202010c39989f3144e26dc2438307155e300460b8ab10e82098c5554e2f813205b40384c01955e238e0218aad15d21cd45588aab0786395a243c10100861ccc4f98a27136e123c1e183c115623abc73d894a820326dc4f980430e66121c0808483144e238a243c101060e121c021873315d22ec45584bcd8efa18fa5afc6fd099a2cac723801c96bb0e2c1c88bcc820312dc0218733144e26dc080841908fe121420b80711c9a2ac45ae8733155e1d0455586c11d612d763998a27136e2ab457487370b3a2aac3df883482030404021873313e6289c4db88e38d8e1ca41208eb691af086437f410198022ad46fd8a89096e2ac4080804313e628944da89f1144e26dc5568ae90e6e22cc5558ab31c5e0ed453b8889110e3a5c22186870d06021455488e3131e235c74d87930d8631d43c38b5d16be0ca41fb4e2f80862ab439b8aab091a2ba439989f3144e26dc3d486c318ea1e1c41a8293052215e42ce809903ce01c2600c4b71562010c3998dfb1512289c4db88ad114e2abc5598ead0e820ffc20a8419090a105c5558a7700e23904432830d09ae1e4c402ce490e0d12de1e18c0100850406021873313e6289c4db87cb020220141838301155e12dc5588ae90e822aac3608263083239f2131c6c11cf60c0417d8e2f07ee3aec39587b304c601c475cc19d092131de60b8ab0900b010c08087cb0e663ae420c8a27136e105c0388c3b155e201463b4eb9936e27cc02187330f96040424783c315620f0475c8e7b144e252a75cc7cb1d5f1ccc5568ae90e6e20cc3d48aaa8203010c3998a27136e3abc55783070202106420b80710f96289c4db859d1d4e20d258fc9870fb504067578aaf11662acc18387cb00861ccc4f98a27136e2c7c5568ebf0f263a9c75c83c1076a122443186430c922aa40ba83f703620ca40804eb98d8e12340ce8eb907f13afe3638c751d730a4c75b4b1f9d5e2abc45a8ab1060e010c3998737163e2aaa757c7cb00863abc17d84831d5a2ad43e68aad0d8e3ae275ec4cd09713aee3638e2f0e56097c37f4eb98e6627cc51389b71d6f1c9c717c4ef09d638ba757c043100a31dc7574eb58f663ace26b87069d631ecc3c3854f0df93abe3e58ead156a1f3455686c71d5a200c021873313e6289c4db8eaf156222dc3a08aab0f6221fc63a87870dfa154414884cd00e22cac0d183f69d5f010c39989f3144e26dc1e1848d0e521c9c12084ef09d6026459581c707ed3ab640180430e6627cc51389b711562ac457487411556228436087290e4e090427784eb01322cac755c1d307ed3aa606a8136989321e4624887a9d4f1eb43d780709d4b2c3c43c4ea385220fd2750c19910cd37fe6ff80849d3f197c74ec40d10cd3a6e4328863081a102c32e805c9d330b4c168836e9d2f1114746c68911153a0636387309cf3037420683409ccb086414882be9cc710344338e3983320d02717c099165638bc1fb48dd80ba) (ReplayFast.packedGroup 6 0x1e243c784d30b0a32fa7cdc5df01a61bd41a083ff11013e167c288869f3317340708f329f2f1d8c5d64f458b4619142e6861d111603840b28f449f2b221c7c9c7cb1f1b1b0c3d8878710ee21e45ad8f8c9f233bc45d68a729f1f1b0c3d8887710f21bf42ad8f8d835e19da7c5c6450b993e263b18bad1de22a527c3c43d06e13e167ac87cd146e271c7ab4f838d821d2c3934f818b66134c25c4f7d9efa2b227bfc2ef10313df64df8f7b945e3d5a7bcc441087e33aa7bbc9cb14763d5a7bac9bb14563d5c55f4f7381ce23144794f718e661b8a7b7c6110766215a7b6ca83143626ac7ab4f6b82ce2c5a7b4ca6f134e3d9e50b8f569ecb18447a44f6391e223627afc43d1ebd3d864e98a431ead3d7e4d78a1f1ead3d763068d389eb7028c04f86ae9eb3270c5198f579e8e19cc3388f55961e2f1c43c4f538766308a7a8ca2b0032005c4b64f4f937227d45148a65157a083c1cd8f3c9e9b131c008894489cb129c2b385cd0b96036c2a084e49e970c3c4214f49878a215a797cf2f02d13d1e43b887b085e2c3a272c4c7127a251c45c86bd09c93d1621f8f329e8723e46e44f4183ca3cfe465890892af0794290895712113cf61878843068636dc35b86b901c6036c20088b919ba3cee32b8f398986172a79bc6b510853cd648281e49e67168c32286a70d5615dc46d890903ca062430e4f3187fe36da797cc3715f9159632288430b9a187430d86b70d721a9c058856515fd3cb63558c4f0cae33aa795cf2b072a0e6c5394f2b94ba0e4452f4f29879e1872793c31506dd3c96147878c9e47179425485fa9e43192455e4f1f8d361a7400c4f1d8afa161c28d4f1b9dee12d42fd4f199392281451c8ad514ae1aac35381e303c23c5e2ca859319d53c5607d842906b53bd677a8a5a9e273c4c52f839f14913c4e1cb839514893c46255863e9e1f074c0c04f0d8c922b02785c08b010e1a7a784cacb0e8a29c2783c1cd03d93c165498aa31de22b72781cea70f0d3c0626585e69dff025c2c18efd8f22280c14a4efb8ea61c9a77cc5870b0612e277bc041007a17ea77aca4b1de22922779c1d302fd387e0168e1e9de310f44454cf3959629c45698cf3152d3bbe2c5869f0126075c400871d0bf53bb6016802b06b93bae41088250f0d3ba62d986cb10953b9e26a85149dcb132c28a4ee38d921c9a770c7430e8e2b1a76fc22106c13b762f285e30ab619ec0d4850d02bd3b6e4e58a3b00e13b662d886c309a614d42f38787140618fc3d98ae09daf004c1954ed58c922ada766c6cb003927ee4fd8ecd10c53b4e768867b0bbd3b462f281ad0bbd397637886671cb93b3e09083829d9b2194202864914f13b2e18482b71d930aac3c44ec78c9225b2762c4ab099e3ab272dc3231cb53b0e6d088630f2a29ea760c7290a0a1cc275fc32b007a00fc1c34ebb8c7e3ab475bc06d02fd3ac6016802b06c13abe020803f0e613ab63c38a030f913a6e42585e30bbe0c2c06180d309a60d044c64e8b8d8639f63c489ff0dfd39ee1078b769cdb269c50b85b10bca39a425d86b30d8e1b8439a8a689cd316c42f285e30ab63976313866b140601c272dc0f319770d741ad82b9044127ee4fd88629973183462dc75710b130b636185b109a6283e29a84b894171834503c76310b1280e3c382b10f2127fe156821e93f7192454d49f7841a2dc24f9c6c9197527be3648cb893d71cd462d49e78e6e2ee200ec9c70039277e4db89de93b726bc4ed49d9939e27624c9c9cb1325263e4e9898e931b26ac4c6498b9346262a4c2c9c3130925de4df897692e7269c4b94971936625c24b6c9bb12d9278e2268c2c8133267c04c4963933e258a4b0c99d12c100ee014803a80632654018493b803e24ea4cbc02d1cd1012e014804a808b02740224047813a011a022c0330089011e01980468133265c04c40198032026200bc01701310076501801c93bf27cc00e49db93d600724ecca0b0039264e503801c931f283c00e498d93ce00724c5c9df003926164ff801c92ef27ec00e497393c600724b8c9ef003925b64fb801c92c7276c00e496193b20072047c08f00390236046801c8083010400e403f807e007201dc03b003900c6018801c9277264c00e40918122007201ec03d0039017649d805c802324ec008408592da0212464c96d1191236e4c288da9197261446548c5930a23124abc98512ad25364c2894c9183262c460490f9316243a47cc98b11f123c64c588f091a7262c46946bf931e1afa4a9c98f12ed246e4c789529233263c48d490d931e2432477c98f11dd23d64c6891891d3263447a46bf92e21afa473c9730d7d16b64b085ac91bf258c2d6408591d2021246dc8e70109017646f805c91b3236402e48cb91b60172008c8cb002123264648010918b231400848c19182004249bc7cd126d32ee00c8cba9973006465c4b01806e2c02624c0a7189132f60208cbc996722cc6594e258d6a389272cc6c31d6138861d58e20983f0c8460f4d678e72359a673c38b19cd043601a810c85eb028417a4b658d8e2d9217bc0a105ed079604f81e481cf008c07342f381420bca109c025042508560128214821f00d4087423b806e08ea11cc037047108f601b823c89c700e427144e580721392263c027098d131601384c4808b008402245978146165a023c021008d039601180e49c9b))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a7f1ca9506de08c47df4fcf8262096a7c0cab3160e2a542d886c310960c9c4ec853509d23e027dbc6870d1219fc5378adb07363ea44e68a3d14120c3c56487451f12100c7db8f7b1f7d3ede3a28a3d1412222421f88cd129e39ac7df4967956629bc56d8fb71592259c399873f15a21b0426c8f5e92cf2acc537839b111610fc22088871f52185451e8a09061e3f844b3833f0682080c7f186c31fca2bf463287d315a23f3c56b4fe5986e246414483dd016205aa7f1c88b087e110451e8a090332062c0c883dd0d5a0a242bb891915f9259e445843f08820ffc20189669fc31f2c2d88a3f139e08041a180d30d8627fc3c887890a5a1ed437d80710cd6179a4b3c88b086e221c4b38c650fa62b4456b8fdf8d823f3e3d48fce92cf273451e8a090c2a2bf459086c31fba1c143c987a912ce2b5c0ee859509260bb440d4fdd89b22aca7edc6c30f6a1c127ecc6c11f9f1d2437f4fb795b616c41cd8ef1152a221c3e58fa9139a0c3c1e5820f0e8a3e241a1840301a63edc56886c710960c9c4ec85350f0e280c3c88793052a1ba412284bb0e521cc428285e49f7f2c645684f678f622b2a7aacf671ea93ee63cb859510253dee10786b51ace1f647df4f679ece3dec1cd8f769f2b1ec45174f7b9ece19a443d83ff10ee3e243d885b10cd237c47bd4f89841e36da76dc7930976157437487451db53dd610786e89ecf19a42d88df11ecd159629e8565156629bc56f8f750cfe180c5b5810710ae3e5418783ad1f0e2a527bacf751f122b227cac38d07322a547b78a589eeb29bc7ba8ab292cf273451e86ab0d5e150c02e89670cc93dd64268603172e1ccc7dc8d3915a115962b28f5498730b3461c4e2b90f621dc715863a9eab26dc51388e39e8e19b43378f548acb0c3c334887b07fe180c709885701a60e2c1a0453d91c614f45428a771352279450c8a8314f2159453d8a790d063e522b2c6450b461a0c30e888b02ca10fc1ea856495ff1aec35e8afe9deb193479c453d861e238c29e89d1141a29045388adf156a2b042d186451dea2b741cd88430b961acc7a78acb1eea36dc1ff8b989eeb12ec1008f698f621c127a7c20f1e793bd655a86450b4633547a48a5a8a7b238c7b48ef50a7a1a0c3448687155226e44fa8a29157e3d3c55b8fcf15fa37246ff89051eea3ea47eb8cd50b9617340718b210a823e727ebc65b0cae2c827d4c39b1f270c3c7d44f75955228a44fa89b907360c3c2d285a71182080c1a18db701c603842e2840103ca2c84358859515761d7c7c7453d9ed23dd4443853d1e9e2adc7c98abe9e9f0e6c426830f041e1d147a78fd58686255e41e85c70dc914f6445843f08823d6c2d186451f8e3ccc30d85cb0b9a1aac004807d0a7a038c4ab4f759ed22aa4559888b110e3e4c7ba8aaa9fa7191c5904f75936e289c1cd820f0e8a36dc1ff83cf1e8e21e432187930c3a20f43714ef59dea1a0c5548abd1eea2adc303885310ae1d2c3ae83ad15722aec5458fd18f9a2c1a7e7c43f1f2622227e6c203041633c27e5c30f1f953dd6341830f1eea083c7e5c3991a8d3f2626f89ea9deb3bc477a8abd1eda2a2a77ac88b086e0f2c77a8ab113963c147e38a5702360eac1c1838710920c9c01f86091f5f17ec2fc84f709e61a7c04982489deb0f2c7d785a30c8a3bd27e3c6451f8b168c66a4ef58c0e215c66a8ba1078a3bd27d7cef115123db61d68f6c9f1b1d8c5f84f7d8b4a169c45c4f75949e3d263058f489edb181c42b4f69861e29bc5318a650d06221c3e58f691f1a299a7b4c683111610fc22085a313c2269450a85649eb3046c0ac48e391c63db26bdc5ab1181238e7d788e31ed23d647be8f75041e0e6c1878745067e16bc44583cf1af62afc7e1c6011f793f0610786b51ace31947dfc6e515fa15245904fbd8686034c2f18d690c8620f430e4d7b841e0e6c19f83ff0e8a16bc300834301a6179425d8d7b0dd13ede10786b51ace1f3437285491eb63ed63d2805d12f93d667be8f751eb21ccc3a18fb7172e3ed27bac6831ee93d667dc8f5915b63d745684f599eee3d747ac4fb99de23ee456d8a951f77180c5d04fb99eee1ad4107830f0b5e180c42b838b1ad13ede5cb8ada9f6b16bc3008e1b14761f0456a4fb3946227f46754fb1841e35a27d7cf6115bd35a63728d6906853e962d786051f0b046c2fc48e391c63e1434189bb14563e8c55f4f9f8b52210a7cec1e50d613e6e117822b15fd238e4718f8593a6290c7d18ade91c73e7c4718d2d15a2221c3e68ad71b7b1b0c3d48dd49a5b1d3436088870f962e12471c8e31356286c7d148e391c61c244438f850f961b0c6de85af1f3a386c3e04aef963218645c2858b03ae1a7a471caef110e1f2c4718d2c9ebf1c0c37e82bb043d34b64e18a330f823e12577cfa50b5e386c187888b1eee3d7c57785df1f36136c37a8d2d178e2202577caef1f453e6e7cd85e29f5b0eac7d5c11b07053ea6200820b067d3e9e12e825b03de08f27d2cf590d823e763d88f9d10ee2bbc71485d7005a1c127cfc60310ae3e7c55f8adf0d063bc41d68a949f3f180c2d78e1b1f3e3e945218fa29f4b1a0c5158fa38f623e7471488769f4316ac2d4816515fd3e7e30185af1c363e845218f9f0c06214c2d785df0dea21da7d0c60310a61d2c3ae8f849f3f38a47cec7c70d8621e415c82af0e0a) (ReplayFast.packedGroup 6 0x1a9a818ca7f0f9a29f2811c87b10f21f1c59740d99bfe2bf47eb8ffd0b9a172c26184c119ba036445e4f2d8ea62e1245fcffd0b951b463a2888b0d1219fc44485750f9628644f289a9195a22fc67d8a470da20c541b78231044e408453e46d18e8a32b434485752022408c2e6865b0da133ee30485f9020e046c67d8a72917f255c6ff8afd010a24ac45f8917063a02bc05880d906e23cb41ec4c45988a2a0a817c205205b0834814cdff15fa3f5c814902b9ffa1732814c0df01ae409e66e84bd11791b4657e80851ffe22fc48b8987063a1b42735c43f087a110450c89e5135219fc343888515fa23344a790230b9a22fc351831d026e39ac0838a7d204b13c42ff50239b9223e457e8c37107a21042d386e3021e04dc0f18fff02d60a741ee502189e21cc245fd01b10861b9418d88bea0371ae435b88bc9e5b3cb420950118e8a1a1c6ff8afd010a3724495891711f23cb42098fd70326065c80885cc9e5b0a8415482570dc62dc435c823c988b286c4d588e28dcf1b0c80d45658ebe20ca1e6c53d0aca1b9c5378adf079a29646228f2d15b5407e7eb8cd51ffb16942d388bc9f9702dc0874f2d9f96083c5648f2d041e2b245f8875d0e963e5e56b83d315a13cb621e8f97152935366ff8afd1b92230466e8fd7097931160708399139a28f4504830f0c2a0f2c79e89671f260d041a18ac907fe080c8018ffd086e110421f87cb110a3fec7968c650fa607745688ad709261b0418282ff0f5235321e6ca6f079a0e6c6228ada879b18545378127139a28f4504901d1b6e273451e8f931412049c80e9017087e11044b38f310d0e37fc4678ffb087a2a541d58437061e0ffc1e68843091e07ec176804504a940767c989670406400c7fe8441087e221479843cd907a3e4c4b38127139a28f4504830f202e10dc220843d087e0f347988a950d0e0eac08d8ffb070e089c0ff46e78aca1b9c29e501981c6036c66e88d91172234c115804504b11b9e3739018a0371ec437f50199486274c4714f55864e263a373c6e71ea9405608d900899f329145e7c67f201d1b9e3738cf907362f3a805c5b7200e17fc3488fb6a013182427885faa00f13e47db4bcf9476272c47146e799f20c3c30a8f5520161b9c5d189671f2636dc1a183ff01b6038480a90072012405c220843f1e621a1c7fd8dff15fa003c4678905124633747eb81e50d62165402282f504aa09741138f9b0e662e645e78ac29e633cc40f28f2ca02f0c3c1a180e101b63e4c4b38ba31112222c3448687202e3fec6ff8afd119e24144918cdd186e3f5c0f2816b0d620f7c2ca81f7008a0bd412a5017858e0b34168825507be05ac48088d3008940561878ba30e8a404c79e8033006e0962809c09d01420972143c28707b91b462e788430d721ad4368823d0fb60bc412b50118b4e043c09b500f8b6e3fe2373d00b0dcd3d3e14287888dcf0c3c3738342995b0b1c16882568dcf32b451c8a051476272c4e486e71e9d40361668ceaa0170c3c30a8025041e080c1058967200e40247fe9003110a110421f8f2d1e6207940708ffb0aee319435386571f9a2374473c8430b9e12844735009932a275c65889f8a007222c34386891112259c1018025061e400c1058203041e009418786571fae3f3446e8afd10861f6416688e709420f5c19d85cea00f267404d8cb11459400e59890030b4a172c802c4a11085400e46288c1120637240b59002995b272c51d8cb1158d1b9e41e85c70dce1e4c6565003859a0f7a7f6c20912ce0c3c598900106763fb2800c5cd0ba63df42618cdc9fff37fc57e8cdd1fae130c2e94ffd92ce221c44486890d0e10fc7fdcdff1b922bf466e8fd7097a2cc44604f3d861e083c3a28fd51e793fe608d8ff58c1217e2598c5a7166112f62d284bd0b953fbe187834101b6281451c8f4386e23a647a1810c9fdb0f6461c83d69fd312ec3824f6d87fe21ea798c905120e37fc7eb8d0d8aee1a9a67cccf91eaa0e641c68d0d143e3d4c5094d0d9eaa0e641c68d0d10f221dc2168ff89c2f01744a284c69a1b3fbc7fb8b0e99f33d541e58f6d1c2e33e433f8f311fd2052c6868a370b6e382431d8de110953fa61878ffd1f2b3d246a389a29e630c3c7f64cf99e623e547f48cf911153fa67aa8f310f263bc47f48d671ffe3d1a7f4cf31111610dc7788ffd135e0eb45d68ff510ad3cc679888789a73181c69c4e178402083c7ca887910ee10b40a58b2f005e26fc3838e170e96271c3e689c29f2b3fac7ca8ffc9edb3fa44448b07086e33e47fd8f6c9fff26bc4e1875717593ff67f78b0e9ff70c3c6db834307fe038443d8ff3091e0adc7fccb2f1fef26bc7a989a29fe70f141d68a489edb21e443b842d165e3db44d74fe9910e19fc7aa8201041e2224583843719f23fa41d68bad10ae3fcc7fa8ff70ec626fa7fbc5b71c553fd67f788750922123c15b88270612024c30581ec9fe721e443b842d165e00bc4df8ff18d861c127f7c66f195d3fb643c887707fe10b40a58341165e03847a489a29fd71ec44df4fe9951a26bc6584fe7902a204c1778f169eab269c50b88e292cf0c3c20180e30681159629e85651eaa259c56f4fe3839a124a7dbc019002e00fa4b3c9671f032acc7db867f061e3e044428a6f15b60e6c5598fe30f962acc2d886c310960c9c58c89d915a214d43e687870f52)) (q (ReplayFast.packedGroup 6 0x40fc44487cb213e2bf4590879f0f3641b653d906d14fd427e3ec8b1914f940fe3c986870d1216c450c89e513520f2c21b843d087e29cc57e8b210a8a1e7c3cd86b114f629fc0ee86c30926212c17f8305064e0a5458e898c9e53183c8254b89948e2a0425e8a770b6228644f289a91e52197432f909f1116221c220843f0f9640fc590840710ca1e4c3d08a7b0d861e244ff8b88a13f19fc3028fa514e63cac18a8d75887a35d2794ca81097a29dc50c89e51352219c431840708123ca44458441087e3dba794ca47143227944d4867f0d123e945398f2b062a2c1c74c8f6e897b12f453c85a30d0619644458f2910cd42762038866897b297425e90a5072629cc84e909f1501429684e8a471e922a02745c86710c6101c2048e8aa14719fc81c509d897a2974795839f213a291c5e7888aa13b10fc2208659143227944d4886710c6101c2048f6ea1372eb43ae874b206112f652e84bd1502426c84e888aa143286c00b80191319427652e84bd150219644338409080e218c84d88891d171a1c3448793143227944d487cb213a2bf4590879f0f3629ec53f875d1d15427e32c83ad1c9a3b0c53f860710b542763e587d90faa29f453f86c70ea22e1284dc43d14e60eb421f8441086e196450c89e51352219c43183ff080e102424881dd20d22c8457e86870d5541a63cf879b14f641a453f44bd8cb228644f289a910ce218c62283ff080e102425e888911161f2c344909b213a3f3c3ec87d514fa29fc363874917093f3e32c8afd1bfe02148148b211246261c005800f0f3615142a482f50fb61ac42e9873f1f363f3a84ec7cb143227944d48a7b1d861e7c53f8b2115fa1f6453e86c71e59426e32c8863188a219c1ff8407081212f42db888b0cfe33ec5234f6f988a37fc82d89050a8a3e7225ec7930cb228644f289a9079610dc220843f15fa2c8425e879f0f3615142a48a7b14fe1a9c35885cb0d8622140ee883d0b4e124c18282ff052a1e243f08a7d0e7e3e6c3894b93879a2e4c7b78f0d1b413dbe5c983cd212e424c1cc838d17260f34842909b206a2a2c7b78a4ea137424c1cd83cd172642627d7c5af02360e1c1c183271f5e3afa64ac659192942667908da0a1272e4c1e69093212f40d453250958d82318a849cb93079a424481a9067937228a48334f359eb631143558dff03223cd2848d0352075423e2d785e4a07728a44dc903aa11b2ab43e68aaea11714844ac805d13aa0042842d027155240d63248da0972740d45c98a71156a42141c6839b07322a5c56e8f6f14b542260dd80b702d5421681a8b93210a0f32843c4d90bc9421655a8a7120d716c483550818d6a1ce43724e1181a63842835cda10c86101455a8f8915960c3c8284fbb85960a225c9d035079a3eec8358a632102222c1c59083172629b2841cf2b073a417c522508191161a1c3448e9f13c2269450a900d880a3684432865d201941f63018b970bbe13f46e8500d861e36dc1eb8889054e4032835d06b20fa0e2c1c6839b0732222c5c9907f9526417c52b507da0d6310c83dcda10c860c3c2028e911c2541e674f830f207a00d41b889e8a0ef2844829c1070275310e62186151b42190c829906713922fbe5f789ac988718546d0864320a6222c6d0867f0d46419c6218fa5134141ae838906b20eb27c451289b51d3e222c81ec6870d12368432e8f93164240f457e4f639ec6039a838ca25136a1854558839b20cf0c3c2028da11d3e0f64445865d0d12411a7ddd035079a10f48338a6314be41c47dd8a6ca0e707c414c8288a0e31854754839d087a10fc2208a6320df297c522905f080a3684432865d20de221a830c60520c141be3c98e9f14be291482f89e1134a28543e5903f16421e743d08a6b14ce41b6361878913fe1d7c37f4ea993c2269450a843f08820c3c202906d1b423a7c4328db70682197415380d51d522c844658cdd11ba221c57e890311ea25ec3e9816b0f460f741048288a0db27844d28a15080a368474f88651b6e1974153905aa0cf40d41e68ba320ce41b421e83991f763d94524506d974641ae1cc8f491499416e590905b15f941a63ae8baca0cf0f3481a8ba307362ac41cc9040a0cb034c2f1506384160d12830c11b07062fd41c383270bbe12a401f5041887a2a4c52b905f147228144e4843f088218541878405079634dc81f8da110ca221c82086430cba1f2c590829d0f420f74563816b1db202b44c9505f8cfe3e9282ec2030511416e3438c450aee19747a086ae9f9724240f240538046008402981389d5310fc21e8441061e1a1c35188db15fa310c48188fb16420a741ee816b1f963aa282cca892072293282bc4d90e0d415608d815a974736843218ba320a70c3c2028a251f1216c451690518682413e069904d89b2179a5d1c30f1746185481dcda10cba3a7c21f8441061e10146db8f93208e080c46e903b07b9412621f84412091412e26c85dea0933e4c5908afd0d0e40fa0fdc1fb0479411e1878f930682232c058890302d541167c98b20a087002c00785aca07f241c81f8afca083240c47e88db120a1a1c81fc57703ca1aba81ec889061e101416683d6a077248414450398b6e182c7c25037861e259c1a080db02d540d681383cc90b71da442d50278cb23682686c53d188b1a1c686453d9bfe409c57e43cd8a7a0f3462250339e2e) (ReplayFast.packedGroup 6 0x27245028fef111222cc56a87d5170f2e1c57e4fef80f628144e483990d0e12f45c3cf931fad0a1e34386890cfe190c1878287144a27c45588a4d07363ea42db863b02c2403c544843d160e3c9c74c83df04522e1a143c615061e0a1c7f78a39143a28441cd843d0b6e0dc47938107046240245184fef8d0e1a248198adb13922814549843d071a2c1c7f784011fae22cc57e87d515a940ce343830f07363ea45d28fd7215210f44f484bc850f19fc84d8287201e28427bfca3b13960f2c21b8cf987563d3a143c6870cfe190c30a839b1f522e947eb82871f3a403c4ee4287886e12f44ca89dd075616dc08d8639070617fc19384b1008106261e683cb03120a1c7788f0514be2a2450e9033214d0a1e18786890d0e0a1c50a89a513c229b45318a5f1e5610f45838b311e863c9c74c80e119aa2bf41a181ef1ff90a1e34386890c2a0c3c67c8399050e28944f88ab115123ea421e8b0719ca0dc47938e99021208a457e8c37123205ac7bf42878c2a429403d8adb152610f41438b0680f71a1c3448b93087e01ea67cc6870d120c3c67c8a2513e22ac4544839b1f2310f45838f4306e23c9c74c800b001a02bc05c823115fa0d0c421820f0d7d33e685286870d12185467c8adb13922814549843d071a2c1c7f78403080222cc56a87d51f2133e6187907d19f242a67ce8035006e405e1bb89e89f3b0e6c5d2901699f30e6c5d286870d1210f421f8a9513d222cc6ff9049152224142ca8f9c83130c3c1e6818919f2222c220843f206629bc50a89a513c229b4531839d01c222cc535896706821a9c2008f16a067222c21f844107323fb455989b5144a27c45588fa911662abc67290329fdb0e64445843f08823fb456d88b31f26049c78c500384060d0a7f6d0a5188a2e4a67cc615061e1a243438cf914de28544d289e114da298c1ce80e10ba6259c1a083430976100410088b314d6343444483d31fda29a453386c71ed134363438689087e221425e8dff1e2e2c84491854905e6205a67cc6870d121854187839919f22acc4da8a2513e22ac47d485b711662abc3a38ce51a1a22241e987cb0faa2ab457e8f170d8e30dc48c86b120060d0c100820f15561ec442587050f0e0c9c25589dea0070e6418780d5026205ac1ec83df06760a240fb82589a1b27c451286870d1219fc21b843f110a37fc6864ce5861e100c6724d0d95621d1c4f88a25136a26dc5138f1719ba1ac440c85391f7207741768bc715561234361884b064e0de44ef84e90bfd33e630a90a519f2222403d8adb050f22cc56a87d50cfe1854852807b1392272c51d8a050b6e1a243438afd050e28141cc80e1214a2bf44e4830f0686080c80f407b81c20e643438689061e2e4c03d9003068533e61cc89670d121a1c21f8b9313922814070839919f10a1e187829708022cbc66a863b1ffa05841434cf9861e2cc47c98343040634325c9c0e107320c3c7d48ba50686080c8148035006604e20c4c3cd172629bc50a8a17134e278467c888b110e110421f87cb116629ac3e987cd1bfe06245344b93879a2e4c4458887088210fc3e590a91566289c4db8a2513e222cc55787d30f9a37fc0c48aaca1533d6c44387cb111610fc22090a715b6272c51d8a0511662b543e987cd1bfe2b3c0c4c9050d8e06227a7c5b702360e0c1c38327048a3afc80584f717c1062618786ab03ca061c2018189161e3d3c1ee50a7911610fc220839b1f5241f45d28f310d561a9c50481e51166241c500859516412e4e33f8b93203b403c5264b93879a2e4c852901c97272e4c852c0a3013e1ac284fc5b71f09426e8078a56a03b18545e78a571342277480bc39b203a405a5c9cb9320fa2f3c52b507d8736259a834c8b3138d2e4e8348b92a0db0e6c82450698b6e19fc7d48ff914ad40fe78b8f9c97272e4c01380230ba52e4e21f86870d122e4c1d589dd07b63e466ff8f17120a3e725c9c5b7110a10dc33f83cb172600e44ca8037140a28244ee88b3023628041c185ff0e8e0c9c75f84f70e2e27f25c9c43f0d0e1a2433f8dff120a07943588f17201e0f6e52c88b314a90f361e68b93150a0f6c53c86830c9228644f289a910ce102474d4f7f85120f7a5c4c40710ca0a741eb4b658faa3dfa25ec441087e2bf21edcb93079a2a1425e8a7707b616c45c48b650c8619fc83e4b659de22d927c3c7a113ed3a2e18a8f86971312f453b8a1913ca26a44338863080e10245c48ef11116221c7c88a73088210fc84d90691d862c8453f8afd0ea2319453e4b899d162c1c5b2c603174229ca1edcb9315020f341e58a85097a29dc50c89e513522e241ed8ef11116221c69b8a73088210fc3e58e9b0c8619745b28afd1642101c43287930f421e748364b65950a221c3e5888b086e217c2b18c4f18ca1f4c0ee8a7d14fe1b1c5b283ff10ca1e4c3c482af086a06ac0d08c0b0d8e286c4d58695214239a612287310bde39a25b2c6c7143626ac24982ff060a428414a878916ca3a9c29a816f011a03c40d84e9b911610fc220886710c61a9c62284070a8a33aa1edca5d0c2a28644f289a90cfe1a24343903f0c86197432f8e9b1112427c57e8c371642101c432829d07ae0f6c18e816a9d370e7c2d88a1913ca26a421f8afd1642101c43287a114f61b0c3008e9aa07f1a1c344867f143227944d4886710c60ffc20384090f26))) (q (q (ReplayFast.packedGroup 6 0x33945d28fa9110e1f2c44587470fa61f3412989bb006600dc4fe82590d8e083c14389f884a70c3c2d88669145600cc01b825b04b2083c1294a2b8b6219a47ad8ce5087e110418784bd1e2e2c8435385470a96206c7ba82538c02178c82580d315860d0c30c8253020e04e24b2c379111601ec1e68965145630e4778839b1aea2e947d486bf9eb61afa798c61f0a3e1e1a6bacf7f13b928ae1e68a2b1de23e442d786011c3637442fc84e902423bda5c3c8b3157528ae1cd8ce5174a3ea4443888b0e8e1f4c3e689bb163227f24ddcf5b087e110478b84bd0d4e2c8432186470a8e14e42a589bb14563dd45e38b93156d25961cd8964963f02144c38b1f11662b147bd87da963f1d144598ac495c3067c06080fc8d7f221c3e9888b087e110435f48eb911610fc220830f080635d479a83408d7f2e1c46d8d7512123cc21bcc07b079a19fc1bc8a6d15b61afc44488b315aa1f3458c8ace8d7f19fc3418abd087a1afc83f48e9978e21fa35fc39912c90de6341807b0b820de47c08abe86f31afc1ce86830cfe01ec18783cb06f223a453243798d7e1a0c33f807b079a0de44448ae111662aec3e68b1e8ccb22cc50043799f520e746728ba50d0e1a24341867f0b820f3421b843d110a199457089f5137628ac54585af097a22cc5908abb0a7216543a38bc720663ee440c86b1156e0bb40ee848d0d86212c1bc88ea95c30e7433f8965861e0f2c474c60115c119961ce809f00a20274852813d0276199406a896511d2043a7c8c8b3152138e621e8cf984623c9a58fcb1915712b862d886691be2178c60580d3033e03040bf8341010e3e4235fc6870d1219fc03d830f079a1afc5048a3d14de22dc52c839b10063e9454a843d160e3a641b7808504622c7a35fccf90c861a1c34486830cfe0c3c1e68ae113ea28a45328a4f0b5e3e94302839b1516178c21e8b0701a63d0c1b8836f06863a64005800d017208c41078afd0d7e210a570c6430cfe0c3c1e585b1181618e40b08f99073638e45088fa50c0a28742ef85e31c5a153c0698ae107fe0d0c43f820f0f8e28b27ccc67f181605842d88df1142e29147d2860514be178c71680f71f230ffc587887e9c7319fc187839b1f320e6c6ba8ba51f5219fc3218c0b02c21a8434386890b820c3c71c888907be0b3457e88ef12320a24005820301ce0d0a71cc67f18721d1c8194c39887a22cc61c4d75861e38e267cc6870d121a0c33f830f079a429467c89f514ca293c7d2839b1f222a2a67cc67f061e16c467c8a6f14b20e6c7d286051aea2a5267cc5b1214a19fc3348c0b0c7205846f886870d1219fc1878cf9142e26944f09083148a3e943028a5f0bc6177c5838e991c5a03dc2a788db07fe100c2008071121221fc3e1903f14d533e633f830f073633e47ccc035006e27741b98f7f9f4a27a267cc39b174a3ea434386890cfe0c3c67c888907b20f7c1ff8403059a21fc46d8909207e1eac61c8f27163208c45664cf98d0e1a2433f843d087e12f446d890912320c3c4598c39207e100c6db905d07b930e61ed8bcf9f4a2a42473c64317250a1e3a68b8483130c3c1a083d907ae036c0df8c3880f70f340c4807b1116110421f8287142a27845328a630b4619147cc4287911610fc2208887050e0e644738ab3136a28944f88ab1155222cc7d48aaf0fa6339425e8b211e2e191c35348e79f8e3fb455e865b0cae239a143c88b110e0a1c55989b5144a27c45588aa9073622cc55787d3097a3ea45e7864b1fa52f3e4f88a25136a2e1e445843f0882221c3e988db12120c3c7988f3508060d02143c88b050e191432d8657137227d4514906d15790a1e445843f08820a1c55e8a0514723cca143cf5b214d01ee34186890d0e26e44fa8a2914ca2afc5548abd00f63ea483e8f9d087e12f446d8fd7121222cc0f28abb1e2e1ac20c4c3cd0c2a0624143888b110e110421f8b8714de28544d289e114da298c4598a6b0fa62bf461b8fd719f20e745e74cf9910e1f345348ef114be222c4d38a17086e0f2c67c8a44979f10041878db7206e0a641ee4b87911610fc22088870c862f3c1cc8b871566289c4db89b5144a27c45588fa911662abc3a387d319ca2bf459085390a96151c5e38b931eea2aaa5c9c7b110fd2e1e1cc888b087e1104443865b0cae239c56d89c9140a28e44598ad50fa62e1a473c0e10732222c21f8441061e3ea45d283431eb6083c1018b9311ba01f46328fcd11cd2f3e445843f0882221c1878bcf156626d451289f115620e6c4598aaf0fa6236c4848fa91e6238e62018e389e63079478b86ae979f221c4458ef10cb62f3c56d8a9314ae22cc56a87cd1efe2b3a5e7c88b087e110421b88871de20f2c1cd8fa9174a3d6c798899513ae28244f489dd11660eac5008f4f0f9a27f2143c643061e19fc3448687050e28544d289e114da298c2db863b02c22f3c522839d01c20d042008fd7097a426a5e7c9e1134a28543438689179e426e4448fef87be0f6414d82cd1fae2bf25e7c43d179e297a143c6a10d0e1a2433f8643061e0a1c1cc8fef156626d451289f115623ea42db863b02c233944598aaf0e8e40cc44483df07a61f2c3ea8285155a2bf4363891916421e2414485470f62080c0fe86e5155540ce44284bd1026152c5904fef87321a8c0708fef013a04f27f7c3990d0e1a2430a807b15b6) (ReplayFast.packedGroup 6 0x3e6670d86430cba178c7ee80d31f322c827eec9ad20c226827e1cef11fe622d47e1888b110e1f4c3e68fdc9fc326f43a589c09fbb10fc220860d197227045188dff140e3d145614fc39f8629527e9c83d0dc93f0e3088a35138a222c21f844118b6281c5668ac518ca37fc7a2c4051b423a7c432865d0f42337275dc07b139e0f3445a8615110e3bc44458ebb152228744f487d31e893aee443888b07323a7c1d68eba9e8b0e645bb82031f2610141878341087e110474f8fe509793aee3068cb9140e3d145008eba9e8b39ec3e68ac29d77271451a8acd158a31946b384bd0f3e1e8459049cf80f60f344e788b114dd273e03d83cd1d7622c455989cf157e1a0c51e8a091e89310e1e28c5a939f22d456b89cd147a28244e786890d0e310c52c90a3152a0e3458387d51f26259c57e8f171fae37043584c43916a2b5c62188890f961f3456886c70eae2e12621c0e107320c3c21e8c431c9a37e456449cf916a2b5c4458ef1110e10dc54a8c430f961f3456886c7147e273c3ab87270e5213ac277824513b23f067db8327023a0e0a7dfc94909c5316e3098c5a9f3b3ff44214f818c0e2c1275dc07b1d763e741e68abf116a2b5c3418ef1110e310c7c04faf873233948224c5189b21bf428c86b318a13e862bd859e9d7701ec1e68ebb1f3a222c33f88891f4222d456b4fa18f9a3efa7cec07b11620f3275dc07b1d760f327ccc30f0802418a7c0c7cd19722b4276cc60d20953aee21e83cb1db23aec33f88b1152a40e452c4ed9887a0f2c75d867f024e16c44588c43152a32263018b6b1ba221640908ed90cd603f46444ed99c262b846054ebb8b62221c3e58ebb0cce052c3358669139e2a5403888b515ae1f3456886c71096280c193853513b13aee44387cb0b6222d44588ad7152a1f3456886c710960c9c4ec8ea99db214d475d86bf8d7e18e2621c3ad174722c454a407b80f62e8c7548ba300f6310c84c4f7f8f521bf2621cba300f629b4621838d073241fc820888a9887310c754d0271561310e5368c4321312e8e03d8ba307363aa479fd02714c53aa65d1807b0736420c1ce8391111610fc220906e974701ec5d1909713c2269450a86151d52222c61e86891d3e40325d1c07b204e3cfc5d1903520e22aa25d1d085204e2e8a79fc07b1e7e1a0c621903b20cd310e2e08ba318853cfe2e0888b1746424279ac5930a413c6638289ff0f1d39b635987129cd313343824e5d9f9a170c2ca86a6974b174c2e786571f9925962df8327109523a635586a7036a07942ca8f3e8ccb19a42d886050bc603b42ef8df1023617ec254804086f319a42d886390cca14b43ba88e884a70e6c7c487451eea0ffc67a407b80f60f341e583791116221c21b825315b6272c51d8f0511662b543e68acf12ca295c1d588eb9e9e23aa58fc64b02c618724b2c3cb1e0a221c1e688b315aa1f345678a3b139629b43e5812707b6199455e839919ca3e4c093888b140a28e44438ad50fa612f44e4843f1642191c78c46658d8e16c4334884b0c720c9c29a8eae87b71b1c1ed85af10960c9c3328eae87b71b1c2d8866910960c9c75785350f22280c31f829515c239a2129c3791de201ec1e68253116e2a541ed8a5907563e9452c8ef1152a273c4458437079623ac52c8ef1152a28fc4e788870f96222c21b85b1023641841c1866b0c4e211c78143db84a629bc1e688b706f201ec1ed8b1f14de0e6c67285c11f523bc454a89cd147a2824445843f0882221c1878965147e273c3e585b10d8e212c1938eaf0a6a18e43358f0287b7094c537837900f60f6c58fc5af157e0e6c6728fa9139a28f4504888b087e110458f8ad10e7e31947e084bd15922c8429c860109b23b4a58fc5af0736221c3e5888b061e0a1c564820f1f121d141e78fc2850f1b1c14343db84a629bc1cd8ce51f52049c1bc8ef1152a0f3445b89cd147a2824445843f0882221c03d85c1061e0f6c4b2cad10e7e3f0456487a90d863f747f0870487b71f2c2d889cf0d8e3974425832713b214d47808ae10c7d094e1bc8887111610dc778807b079a0f2c1298a5f116629ac3e68a6907b629141d589a711d6269c50b8f4e8d7f074c31f43db879a22cc53588870f9a29a47788a5f0f960f2c09383db0b5e221c3e68a690d8e3bc452f87cb10960c9c4b984f70bfe0df439843db8d8e22cc1ed85af10960c9c4b986659dfe13dc34f81d717050f6e3638a6b0b6219a4425832712e614d476c87870c7e1e445018a670f262b8414a8e6d048a3b02129c07b06f2222c21b8ef1079a0f2c1cd896504a60f6c5d28fa90cca1afc4ca89dd13d20eac475c6051f5d19961cd8fa9174a222c21b8ef10b6219a46f886bf13ba27a41d5906087b70f3403d837912ca094c44584371de20f2c1ed8f910cca16bc3028e1b07563eba332c5b1111619941cd843f08823bc45d288eb1eb6412458f88db121207945c3c6af0a861aaa58fcf91110e158c34a8f3484a70e6c445843f1f522e946728f5b04a6199458f8b871efe12f459086470d4e14ec30d861f079e3e841018db69eff158c632869f03ae18644598acc963f16c4778888b1f223d6c1cd8ce5174a3ea421f8441110e1a543488f350cd216c4300904b163d3cd63e58c65116628dc56686c710960c9c00e84f7003230e612287309457179c069834113770ffc5c942538736)) (q (ReplayFast.packedGroup 6 0x7ee52e8747143227944d48ef11116221c220843f0f961f343e98afd1b9229f448a83db14f607ec8148fd7040a1ae435388070dc507ee1788799041a095c0fd86e287b71b1c3d8874d1cf90de612983cd116629fc5428379148e0f6c33f868314f22c6433288eb94fa3f4453943db948e2a1450d89ab07963bc4445888714e610dc3e683ab11d629f21bcc253079a2a0452e8b0514f61d144598a7f0b8228644f289a9150a049c1bc8ea90cfe1a0c2d78a790cd20f6a754cc451116221c35386ab097a165440381e3127e3b64590437984a62a1432183790cfe1a0c2d78a7907b718ec3008ae11d510de612983cd150229745828a7b0e8a22cc53f85c1150a28644f28a1b135226ac1e58ef11116221c5398441087e1f2c3e687d315fa29f449f83db06f229e4325864716421e6476cc20d1c692c161298a85160a0f3272ac63b15c2179a582d03b0cd221bc53c86831166221c53f87cd14fa28ae3a6909484a70f3403d8a7104a610145158add116a2b645828e5515952c165388a2b15ba2c141cc8a5b0716273a582ca71160a39ec5654e5d8b623b62582cb05204e2ad264ec5a30c352c165388a2b15ba2ddc1008405061e0d04069860d0ec6136464e8702945736841cd9027156a41ac786425380f60f3456f88b104a521c646988d884a701ec5388a41141a274456e839b04a62ad44388f3d1595242635381b90d6121c603d8adf079a22cc03d8adf04a621c45388add156a41f47d4830f079a28ac321886f14e22b643a3839b0d9a29c452089d10d86397448488430b96128425d870513fe1e243e58e1712d316542a488129213038452d867f148228344e885a1107a168c2d2890912d2165480c8b0492d3296c33f86b10372079448289690d1e15c42ba8711160b2b4c3048b049213080c7e68f7d0b2a24144844e5d8686174c1008fe894572b7c53887b10736290c4e9830f1455242635881b903c921c603d83cd116621c2473c5a30b9521c65388add156a239c83e8fa90736290c4e9830f07962b6448486430c8a2e4c5608871085a2f1c3618cf78a5a2e963c7878705c60a52484ca5b148228344e888e90d561a9c0ee85950c12232c48481e5036e0dc454b83ab0236056406983431f9a1732515c6c317260ffc5e3833f0402135c38248e7a0fa0e6c5208a0d13a20c3c0708c2506860ffc5d288b315b239744738cd484a701ec56f83cd116601ec56f8a7115ba0e6c1878ad90e8e094c33f85af1fe601ec56e83cd145621cc7de4a2b80f629c41cd84d90b5e0c3c515425380f62b74538839b15b21d1c56f85c1141a2744187903314b63e64565820f1f120d0c20180d319ee2b042d782530c86183c76e8d6902ce1adc35c8f729f3301ec538839b206e274c5218e29061e3e6281dc4d9201940de03d8a5b0b5e3ca2819c07b14e22b741cd8ad90e8e3ea456f8a0d13a20c3c67290331596083c1a185af04a6190c35586a703c204c47f282ef04b9094e1cd830f041e0d0c069825299ef16c467b503380f62b74538839b15be0c3c1e684d920660ffc4398871067e0d0410080d30e0a21142f3503380f629c456e839b15be290c4e9830f172638a47ccc5af1f3140362d786010bbd3ef62d7867f00f62b74538839b15b21d1c1878fbd1fe72b2c1078601163235a47f6c6b515a533de334825399ee094a7dec07b15ba16bc538839b1486274c1878b931c523e6626c86011fb617945a5c20116953cfe30285e29dbb083c1a180d31d522b0430e85a11f793aa62d886690bc5322630085e2979f2e4c56541fd83fa0a224fdc0d302b5273e3098a0681931e6c409407b939e27ec79f89fb139e01ec1e68bcf019222d453540c9a06a29942d8888b111219fc3e686031ba22dac53484f70d8e212c0648972979f01ec4fd89cf079a10f452f83ad116a3224522905f179d32264fd807b079a22d421e8a5f075a273c0938ea90cfe1a0c2d78c8914c93aa621e8a5f075a2f3e6d0843d14be10dc42f83cb0c86192453285b114d6269c44387cb0f9a29a4363884b064e3aa475f49fb939e01ec1e689fb179e409c76e888b0cfe40d47cc838d20e93f863b186fe9dbb1014187888b184a0e6475d8e9f136a27c481e4c25873233425e7c43d116a2f3c33f8c251dba36827ccd05915513b7632c90591929309675d8c25204e27c275dca251aeb19648524c259b421a1c32e8659136a3fb25e7ce9f080a3684432865d0cb226d451289f1155e1e746128f7893f701ec4e7840510be0c3c1e688b51d7619fc3418bcf157616bc30189fb201a293c42c8fa51dba2a2c069838d068127ee3418a2913ea26e434383991d3e27ec81e4bcf916a40cc7cc8bcf1aea0e3483d4d759fe63684301867f1aea40dc34386890cba197c44484050faa1f3457e885910ca1e743ca8fe116412f3e33f89c5146a29545e78fa5071a41e27ccc6030b6219fc21e8ff31aea3e646d0503985e21e7440a4f99887a10dc32f867f206e1a1c7cc84bca06f28447d28a1c979f2f3c52a5033873241ea7f6cfaf09793aee4e78ebb1fda40d44fa4fed9fda221c3e9888b139e3aec4fdc3cb1b423a7c4fd865d0c921e744dc8a291ef140361e29035149d3fb61e6807b139e3aec45a8fc3a06a2aea75dc07b079a273c75d8fc29fcb028c78b4fdd92f61e8a7e1c8b51de2221c7f98fc313ba28043e68c5b13f9) (q (ReplayFast.packedGroup 6 0xfe288fc06500d22d5434b8676a23b07540aa511b99a2262a888c849005e00ac00a80130bce19a4341896ca21f2f644e9910f002a004c18f89af1d620ffc19089b3085644444ec5119934e445e1838282a22b26fc889c7a90e09444600a80131092219c716864302c237c431d89b70c9e25b2887c32113660c7c4d7867f1de12f665ec869b0d3a02643f890d788b6226a7cacf951356004c00a910f1d6210ac4ec83ff21ae43c44db510f9f2a0ee44d550f78d6e1ae445c4f958026005487b89d911622fc400980150c0e1d8c3b78857137e25cc107838b21ae26dc1858f94a1ef005400990f70e661d8c3b787570ed226fc4b98985003a083c886c79516e1442e3e68814a213226c34e869b08b6026282ac02b00524152880d101003943de87b838b176143de4238e1f137e435c4db860710b2442407090f6a2130c2c00a8013078637e44b951078eae270a882c72722071cb43fb8246a20342d44c250ff8982172a87ec75721f722c442a50f9805e00a40348fa18a323e8428e50f7878a268a87ac23112e543ce3fc80989afb114c6be50f18cb2219a877c795003943b626184c1162d43ae3c9879521d31c144df50e78ff60262872c7f51df9438e2c1863ea1c300ac01481e9022e055286fc02b00520e1c0aa82e703d2026286ec87b21b7004c215841b065543663fd889aa1af21243018e1aa1ab1ed43d98070a1a703e41ad50d1886210cc0384b7390f221dc218843316e5320643c88770dfe06bc64050cf82ea18fa866c3f7055e0ff2865c21b0dfd41f6359884520fa1b82864c6e3218f20fc19f50c588c60fd2861c21b0f6a1ecc1ac835d035601c258ac2091629326e3638c9aa183102c3d08864a17f1ae41888842a16b1ad439a87cd216a1c4285ec3a7070142de01c90b6a16b1f3444385710072222485a81c50e6a1ad43ca9037119a253c37085712177126c27150b9924a0bca85bcb21215142d61678bbaa167210c1b8836f0d7604240858b00a16310141a050af876e3212856c69b0ffa2282855c1cf024942a62b890a7838a2bf2851c371059e0dca84ec0d506260d02607c5e30bca06bc6074b6d9e2a2db284dc7672133012428c4efd908e3bf284bc4d5201942561cc8e7aa123006401e50838d1631927c4c39b1f1141fe015802f0bd141f625d85dea0f73de425e85471ffa173a83cc5a30c3941d605f80fca0e30c1441b5065841e41941a1506f8e82299a836c1f5042941ae39e87cd206d419e0708138a0c70ad4184505d8f2a204a82cc54b1fbb23747ee50498ca619547bc4f5987563d62822c83d0e2141062008340a07f00cc01b89f9207b083c12c50378146028440c5033887e3e6219ec7c5067940be809820f145940663619011805a00bc7b44ff384ba096416182f48c9b01744af41678c46186c0b381630c9a2c5a7f7c4c30f2e3dd27f4c3ff09213f361ed8aac9f8303846fc4fbd81c2173a74ac2ed091919961e68379116a0de41298a8514fe199433f868314f216dc74a4f998faa22227b9cc511e7a33747a7c65d0f36218a79ec65f1e6710244334e958c0e17dc2fc84f109d229f43e68889087a3a54539466584a629fc1bc866515093b6639788d898a3101c4f9c79d10c919964458437087a29cc1d68887143626ac3e587cd14fa1b1c3ab87290e4e091427584ef1f8200fa1bcc1fb10be094c54283cd116e0de4628867f0d061a243438a790b6e2a0450c89e51352297444489f314e63cac18a8f271d3219945c482310452291c53e9029163229da4f9ca1913ca26a452e89f314fa1f6476c8a770cb2219c431840708123dbc1cf8fce9db318046e885f909d23a5267dc7cb1111314644583799502286c220843d087e29cc67d867f0d061a1c4428a790b6e3b641bc8a470096314276ec2a710c9314652e8ed9143227944d489f314fa3aa46288a770cb242748144c518c02374426f87110d6a29ec3af87a918a127ce50d875313e53b6650d8a5d0e661cfc53e89f389e227cc2ff8e958242263267dc887143227944d48d371d36197432c8a7719f61f5c7bc840710ca1e4c3d08a7b1cfb1d7c3618c6299f729f43a98cfa9cd726243ed4cfb8f963a52582c12d04b507ee12983cd150622c40fd46d1862a0dc47a185a7015e02dc7f785cc86f316dc33f8a1b13560f2c21b843d110a29cc1d5811b1e9e17fc1c38a7d09be2e6a0fdc25315022a0c1bc8a7714ba2a141e681fb07163cac1cf88b3148e29fc67d8a471432279450d89ab0796222c4438437088210fc36841fb84a62a0c1bc8a77150a0f340fd8a470cca10f453988b314fe2c1467dc67f0d06403c53c4b05948e10f453983ab087e110421b8a1913ca286c4d583cb110e1b4679987cd14f23d3c53e4665911619fc3418a790b6e33ea0fdc25315022a0c1bc8a77150a0f345418a5d116629fc3a381fb0cca29ec3688b071f72222458282f10f322052582c6871432279425e843f0d0629e42db8689135240a4590820501be404473546d18d0629e42db86870d1228644f289a9110a1f543e68a7d0d8e40bc368466583f61a0c53c85b70d0e1a2433f8a5d0e8e28644f28a1b135226ac3328b07111229cc21f8b0514fa3aa48148297165e39f431c4ea98d7a08ac3894e7d943626ac17888150f2621fc2968bc6960b13c4360874d0e5a17fc1be884a8ccb1f2c3e683db14f9) (ReplayFast.packedGroup 6 0x4556009801521ba276c1d48029005a090c3ad827ea1cf004c00a90dd13b60d2400e831f131a0c944d988470cfe439c4e9807b110e222c1d487cb0f9a10dc4e182430e6217d41c350e78026005486e89db063e229c76b869d0d36439c44d51538ffe02628a8c40510c9337e66f896ca293004c00a90dd13b60e2c7ca8993063e26341ce89a3005600a48a4811b02a945268a4838b002a004c86e89db1f2a264c18f898d073a268c870839b134e051c8a7809922a2183c4ef5151933e019403380690026005486e89db064a0e2c7ca8993063e26341ce89a321c22b8c4248b310c8619144b690e30c75453e11f8455070d4526009801521ba276c1c58f9513260c7c4c6839d20aa268a88ccf69137d437600a8013109233fc00a801322320d8c2d390dd0b9a453c8a490db13b1437600a801306c6190c32c90dd13b1387e00a8013069200747ca8993108e1ccc3a08e1ea23345544db911913a6454c00a80130cb245428a9c015002644648a989d2a2ab0054009911913a62124017802b0bce190c8a9d14f22a3229c4ec514f90c6453600a80130692007442390eb805e00b4875511991060d8c1a4801500263e544c988b721b644641c583911d6226aa88cc0150026212488c8cff99fe277a88cc01500263e541b18883069222dc86d85a72292173c2e68645223225b28a5cb93137d452606d80d71356268c1db8eb0a2330d241b188831f2a22dc86d864310fe169c00a8013061621242e49119017a0dc40b08437087a18fc4b891418efa0fe288cc02b0052041c08489a30c12055c244815a869300540098349223222cc4ec5119a26645044e9830b133a265400f886710c644641ff82a9137e1e7c622910f0d1245244d984051e7a26ac5908f7915fa0c7c7588889135e0e2c74c5149a282274c899886310ce0aa488c89bf0f3e443c3448c45002a004c7ca8993061626744ca801f06420c944c689af07223a7c8a3cb21228b2bf48a1c4431d322222887cc45110e222c4ce8995003e22141698d37221e1aaa8a0c8ad069144ee2998098a2730a4c3c451339092424e00a80130c8619646f889de97b319a42f3434986922f644e94b6fa21222622e3c69b01310d265b7838b10060054009830b1092211c4ce8995005e007c01690931be226dc1a489d922761c144df85c7134e0ed41e0898d131643040708e79068644e410486612001171e4df801500263e544c9838b06161d142e38843227e45048998864a283198c33086b90d6e0e2c185899d132a007c43087a10dae1b5466e833f0b9e22e44d580d7076e268a89fd12b10c5171e00a80131f2a264c3a2830b133a265400f914110c6219c3d0879f227e1b7c2e3834313560c8418f89b3135e102421e900104523c9a89fc83d133a265400f85d30dca065c89f5141907a26744ca801f0cc2198c2e186e10dca1e8489fc20519e144f62e18842a277200c89d87a9137d44ee00a80131f2a264c4ec838b0f262194431819b0cc20c2c89c89730e8a44ca89cc38b133a265400a801f00260ed41e0898d131643040708cdd068608247be9137908644d636c85cea267066c330830b133a007c89889ab06420c7c4d989af080e3bc421e8b07164215d47938e99130208c43ed51319eea083c897c5c90685424e032806921260d2433e512d8fc23cb2895c8430daa172a894c34322371b7c2e94349802a004c5b7838b212626dc18587ab10f20ffc1a490db131a0eac88d51278b2e447e0f186b0a233211c0178015002600b438287930f76218c4ec4e1f9c3e26fa887c1b719d5424e4248cff8c02386a5b7c01500263e544c98849108e2674017802b003e00b4887898d16de277c2f3864319fe274c88c909313b2218c4338da10f260aa41ff840d12e21c1419289bf135e1e7c1c88b21223e10dc1f68d551111447e321899d132a0054009848f05da0c1c4b9820f188a3a5c12b822d15f9424e00a8013221e2dbc4ef8cff13a600bc01588490bce190c888888b0d5610dc0ee849509220c1c20d83cd136533fe8878ed718552dbe887909313a633fc76b889b113a1fc43f7881f16de026276bc45308b23b5a67fd09313a61704893806500d233fc43b90db223e11646dd889b0fe219dc34c8098a24f44a4423802f005a1c144df909313a6004c00a910f131a3e544c9806700ca449c1cd8391134e276c183832508b210d4247512786160cfc1079126a253424c4e98013002a443c4c683ff10f22764202897108a6387444d889d09221fbc0e68098a12700540098f951326443c4c690930736449e4d391158eda445a849d1270eda004c00a910f131a0c2c423802f005a25cc84983ff067e083c88a509380260054887898d2232449c4b99129091e10dc441830b212625c419289af06de08c43a989c2a2530c2c4238995005e007c01682ed104e1c144df820f0686097407080db12ae210c80d88d10089449e0098015221e263488c830b108e387c4df911712e6083c19f834307fe03844d1912705da095c1138015002625cc441898d108e424c4b88325135e08c45d589c2a24f0054009911712e6220c887898d0616211c2478497086e07a48498971064a113c4d78099048e0dbc11889c30fd61ca288bc029005a445a88cc01500263e544c98847005200b43998e1f137e1d1488c512589e2270a891c745041e1b8a890c1d903a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac787c35d08de0d7a434c013002a1a5c763858313661014434878c9b5b004c00a8d0d13b206ec0fd80651f1236b44c6904712e2424c7878ec71a3e0fda849c69303753e261a4889a9a1b0d240dd88a722112f665ec896c83770d244d78899002600547c4898d1156264c68681bb1141411e00a80131be3409c6d089df0c863b1c2d88df08377005400988a713b20c344ce8029003e00b421b845308ee11e41b783711366089c2028da11e7a09e41ec865d0c9225cc0dd90469f1307ec015802d06ba0d7c6d6846f113d0d267c483491356117434e8dad11393e56465892f081d36b60fd802b005a0d7423f835e869326bc00a80131f123e5422e802f005a0c3434e889d114e22b44ec801d1b5a3b1c4218d9110c61acc1a44dad83f6005400985b720f636844b8817b1b5941ee2db9092a08332d44e15011808e04e266fc1fb005600b466f4f95935e1f2c7c481b30d3a168422e809303f60054009889d115a00743f98985049a3e5444789be9f2b1cd4420883d132a005400f8013114e22ac4ec89930f2a350c4d38f95131a0e446c888130cbe430440a8e371fc93e560fd802b005200b41da8357090609e27c4c7fb21e53b5e20d83f49c3f07ec015802d1a2710ac1af4d0d83f60e2c1c88eed1355337e1dc835c96df10541fa499f802a004c32186391d8d0d2669289be83f7337c321801500263e544c98b6f13b60c7c4c68325136641ec1a4884700ce00bc01681fb114e36ec76b90110cfe1aac0ee899f12e62b8c24983ff10ea3e248744ae385ba0c224cfccdf0c86004c00a8b6f13b641ec0fd8dbb0cfe1aac0ee90e7063e3b5c4538325108e019c1d48491092a21d417d8d1283f7004c00a8b6f13b641ec70f8cdf0c863e544c9831f131a0c944d9885f06920074185899d132a007c4e981fb1112374c127888712da19fc88889b7133e262c1ce80e119ca33442e984011a19267e1d483251092267c033806500d2438408d8ae3229e17fc32085810131387e3e5801500262dbc4ed831f064a26cc83d885f06920074423901113a643740fd4cdf802600545b789db063e26341a4801d1f2a264c4238cdf0736269c70f901113a6410486ec7cd1386436e3ad88c2a083004c00a8b6f13b60c7c66f8e1f2022274c60990409c3f387c4d18cdf0716004c00a8b6f13b6438418f898d1f2a264c1cd89a70f9641042c5811b229e0262820c99f00ca019c0348013002a2dbc4ed83251c3e268c1c590e115c641ec4248dbb0c76274c6e9896c99bf387c4d18013002a2dbc4ed831f20f6337c4e9811b20820eac6dd8ed70b16437a820c013002a2dbc4ed831f202341ec4538ed71135380e33f8dba99bf387c4d188491be226dc00a801316de276c18f83251366267c033806500d2220c33283af21c22b8c7018dd319be221a701c013002a2dbc4ed832513663a341a4801d20660c7c4c687d32082380c4df4e1f909237c44db801500263e544c98b6f13b60c7c4c68325136641ec185839d01c233941a1834107fe0a9443f887b114e274c70f8e8d88823a3270fc013002a2dbc4ed832513660d2400e90330f260c7c4c6907b1c3e265400f8fe510261f4c8208fea9d630e746684cff8b4617325b7c30b1d6233fc1b8899f20f62dbc08388490bfe436c80889d2a1b7229c65e501196de0c2c00a80131d6233fc1b88107109217fc1a4801d20221f34892501199fe2222701d07b108e404267fcb6f20f610dc67f8e0313a541064ce899515fa37fc8204cff802a004c4248443087a11144b88321131a33fc00a80131d6241ec1a4801d108e26744ca802f005a436c3e98afd1bfe4464820c015002641041a4801d061626744ca801f21ba406c3cc8797108633747fe80e304120d0a86dd1330c8600540098eb11c3e0d2400e830b108e26744ca802f003e00b486d8705137e31147dc8afd1bfe43743cc912901c6337286dc0150026221c899907b06c6436c70f8349003a26744ca879310de204c2b48afd21ba2e644df5133a0f60d8c86d801500260d2400e8849133a26546f8887f136e1e4c89990dd15fa45263e98687110d44ce8a5907aa1bb410470f830b132a007c8a44b6fa0f6211c33f8b6f13a64374899886f21ce35743c35133a0f60d8c00a801321b619fc1a4801d16de274c8208e1f061621244ce8995003e37c44db887f17261e4c4df9133088610f422289710642263444387d315fa452680d88430dc608247fe51338cfe2dbc44589d2a1bb19fc5b789d311160054009907b069200745b789d321ba1ec44df87932082387c185899d132a007c221843d088a25c4190898d22661f4c57e8dc92036210c37186e1093e0824460513396de304c4e950dd86c641ec86d887896df2dbc3c990dca1cf005403490e6a1bb0d8c86e50e78b06189c29b50dda0f6436c59c4eb186c641ec00a80131f2a264c1c583911356436c7584b6fa1ba439c44b8b6ea1cf437400a80130cfe0d8c83d8e1f0692007444d87cb102a0bb486d90e710f6077473f50e7a0f6436c24950dd914e41ee00a801313b245348998862a083005400990dd13b60c7c192898d136641044ec91331b41410600a801321ba276c82090e71b754106009801521ba276c8a48349003a0c7c4c683251366002c185899d132a007c4e9807b22aa26141e987cd110e1a1c88889b701b62cc44b3904120f5) (ReplayFast.packedGroup 6 0x270c016802f208145961138388a2270c4c42150eb84920e2249ec93d138e41ee3619112a03322b48b3493d8d8624f400a801322da2634017802d0e0a1e4c8a89164927b24f400a801312e243ac80c907b13b143ae00a80130f2643ac4ec8e8f914e3a3a873c3ff083636dc4d9493d802a004c873897322da24f405e8363133a2654017802d13a61f3433283d3110e07148b7916b088e204c49c8793010a1c142b886b30e2145be00a801321ce25cc49e802f005a0b3c1778713102a34963598d24a2db02f40fd802b005a0e841ae516b817a0d8c4ce8995111215dc44381c517c541ee83d8862a2d316bc447516788b2226a7c4c02f005a3e228b2d01913b13da63618f68a2c70c648b0c5a71085457e35885690b2d444e017802d22254576210835ea2b718d43c650eb8f2a43ac36189bea2b3193c43351578b46193c2e651558d8e1caa847c605211d454e61e8f42a29b17d428a514b921e08528a3c5710e2144ce3fe9152a24b0b7c3c45119852611941fe507f8d6e23024d7c75910b10b2614983fc837716dc4b640bd8592004c00a81bb13b2106c05e89cb116221ec725802d1c9226344d7802f0056181c7a4898b211e0e3c18681fb00ca00540348013136e19dc07085b710ae214c42583c30dd625cc6fc89be8377004c00a80bd139606ec4ef885f0c1a0194017802b00d2179483f85b10cf506ee01680bd139606ec4df802f00521d8c30387070a3a214c41490f88da30f1472641bb817a272c0dd89d30da2268c883c3c5002a004c309885b003a43e485a910690b722d442d46d1935e004c00a802d059202f44e58e49131a06ec4e986d11386446416a8972a233005400983c30eb2445c00e8feb8f2a1c8e32c88628da342d44e382d5134e0f0c3b5911685ab038439140bd859207ec015802d017a26ac20a835e817b26bc0dd89d30592005400982d512e602f44df86d11fd627626d4c3ff1b513fae017802d1fd6270c820c74d19693fae1c8893d061a26740178015003e004c016823106de110c36187050f261ea44318865003a103420587cd1026221c38b8543216d24f6017802d0e661cfc82046d1802a004c4b980bd137e3fac017802d1fe102f61e58015002602f44ec841b0da224ac107874507220c341a1833f032e104402d82a1055209748918f750d6e24f4467804501c21312368c013002a27641078391061a26744ca801f06860cfc88886d1224620f435c86b7117202c406d80af13be428c8498dff12da1a0c443856f0c451b460cb8013002a27644ce801f0f260aa4208893111ba1e5c4e388b310f102f6107874507220c341e5899d003e43041a1833f081a442466e88d911fa1cbc88886d101c203540b480bd107a1b9424f84c4a22311141b881c3111544263cf8f751edf151c43146d1841e1d143688f6ea1eb02c40b44f6f8722430400f830d067e10344ce88630f3e23644788343132a43d407380af21463dba87ac95722551b461c8820f061a1d1419f840d068643044ce8995003e21848918f750d721adc2a388b9015e428c82d40bd861a265400f8843217e1adc45c810901aa02f216ac2d520f61b424f9c40b13e543ce22290e982160dc283dc015002641ec76346d185aa06ec4e989af21d20e44186899d132a007c43388631d3e3a5c622840b0f261b444df879f228d43a600a8013003a36444df90e7805e00b43b38f898d861c0a368c02f005a1d8438342d5849e26bc16481bb13a6005400989d90da20b544c54d31916634c216ac013002a276420d83cb03f600bc01582d513be3e24849896d1f3a437e32190dd8b5e179a849c02f005619a4823c5b10bcd3e76341888b0c3a10dc0b083f69f1300bc01585a11c3718042f242d587220c344ce801f01c233441a182a51b5a0b5432d865719310b5674b82a5188a0b54467892b1be2078c2084df1808e04f216ac99d132a007c7be8dff03de07c42218e371d320b526d6c0e1133a007c66a85cf0336151c64cc411119624ba368c3c1005600a4368860902b52f664598c988da30f04164841b135e0e4418681fb00ca00bc0148013005a041c1b88373086e089c1fb83f504f2073c16b8181013216dc34885330c72190c36881dd028e1ac42c784ed0a291b460158029079b18240af42c9935e06ec4d982c9079a2f644d189d3002a004c4c989d91c3e26341c88dad087a26744ca801f1d1a222461e86d09b5b004c00a8e1f131a0e444e9843d062a00ac01489df00f60f041b881070c0a056a5ecc015002627646d68bd913bd36b64e98013002a27644c983971c3e263421e8315005e00b4070836f1b5a37c44df87bb1fb21c1c4c2876121e936b600a8013132626344e9843d005e00b400e83d31b5a19944e189bf0e9e32d26f8c343044e00a4016820f134e0c1c3b6827c9b5b03841cb843d062a26744ca801f06863bc44448c3d06e20dbc0f781c31d32042457e901b1f392f664e9802f005600540098ef10d0616bc5ec4d0d8c0621a62d78e1a879b181c00980150592276470f88b1037626cc42b83c307990d263308862859326cc00a8013059237c44c642c98376274c4d989af087a0c540fd899d132a00ac00f802d06ba0d7c1c583ff10ce3cf45c483d71d2e30f41b7865d19ba0b246ff41bb83f6019c0158015002600b41a481bb1a1a27646d6845308b6117414a809910d2)) (q (ReplayFast.packedGroup 6 0x26fc35a87090052269c05e81fb00ca005400983ad07420ea44c9898d12e6448c01580670b8e25c4226899f0302278c1fb89d907fe3b1c433499f817a07ec049812321d5171e01789d280d31a344454067802a004c01480bd075a264c1d0898d0756262c2f989bf075225cc10786b5134e448c034806706f7005400989d9212626dc0708343068e21041878dac80cf004c00a85b7134e00a405e83a1131a0ea44b985f3137e0eb44c986b5224600ac4e9879303f642d473d89c712e211342e3806705261f9c1bd915b07f9019e05e8013002a00a41d0898d075225cc2f989bf134e39ec4b8844d0e1207ec124806710d3048c1c4437b817a113414987e705fe0bac41b837b1951019e05e8013002a00a41d0898d075225cc2f989bf075a264c4d38e7b12e2113435a91230056274c1d5898b0e1207ec12480990712158c0838067208204dc07088688b8f02f4009801500520e844c683a912e617cc4df83ad1326269c73d8971089a1ad4891802b13a60eac4c5820f00d216dc840854903f611fc1fa83f7052605ec04c85630d2214cc033899f0d12443a015c0bd08b217cc4df8015002600ac4ec879522e500ae453802a86af131406e8ed880cf17cc4df80150026264c35a898d12e6448c1078737017a0d8c4ce8995005e01a40338713111208bc5f140678f9a019a034c5f3137e005400982a921820d1c4ec80e122f1019e4ce89950fb22bf44a985f3137e083c8408549003e3dec3d2840d01ba0d1a017c8830cc900ae2f989bf041e359c3c990e710f100a605e81fb002a004c01589d308b20e0c1c080670b8e264c1ab8029113622740eb91328053089c05e84590be626fc0178029002a01a400988ad139626141248e25012e137c4d949cba1f200bc01480690be2228439287fd1367167c28b4357817a00ac4e9845900ce171c0fd8383070217cc1ab88ad0ee2091438f88a103ae42b404c4357817a00ac4e9845900ce171c0fd83811366271c3a98356936702f40fd8459070217cc40187710e3e226a2e3c0bd03f611641c088ab22ee1d5c1abc24905ce226a033c5f3137e005400981fb017a00ac4e984591c62261488a801d0e6a1ad41c0822707061c4c3e580bd047e171a015c5f3137e019c00a80130056445c3b6875b220100b685a801c8057019c2f989bf002a004c4d9801d0f2a42d44e1802b139632e439189b68057005400989730be626fc4d9801d0e86019c3ca89a703f62674015801f005a364443283ff03360d5c4c690c12212448c7ba805d107e1adc4a29131098926ce00a801312e6200c03389a7017a07ec00a8013136625c42268381044e360c4c98eed1c3e2632776c1fb005600b420a83569c3f17cc4df8745133a007c107910921823a7c12b88dd12520bd416382c51111360e303885a9367019c2f989bf134e39ec77689aa80cf005400989d91c3e441c4e98d8300ce26cc33291178be626fc05e8029002a004c016827f222e090c113917d0039019e00a80130be626fc88389d322ea02f40fd8067089a278c20d83f507020b7c1138e41092212344598309003a090c8becbbb1309360e88389d30026005470f89a7017a45d48be8d83086e11344d986650eda1d6c00e83d31309360e03281ed220e0054009898b1c3e263405e81fb070245fc4d98d8310d3277c3008868a2ff07ec033841b07ea124424682df116609941844d83861e199466882651b0545f605e81fb08ae45ee0918382a20f02f40fd84591b76441c0eb8382a20f02f40fd84591b76229c1c0889b05ce441a8bcd09313bd45c6248848d105e22da7b6cf6d068143864ca801f06260c4445c5055802600544ec83ff082221e445386648b8f22840eb85c69fef210466a4d0d914a22724d3c0150026269c4ef8d0d13260e2c776898d073a268c3078013002a269c4ef8d0d13260e2c776898d073a268c82a80bc934f004c00a838b22e2272c776898d017a07ec7fb89d308b222ac1c190e113160e644d3917903ae2272870c0bd071607ec22c8381115643848bc889b226744cc3755179817a0e2c0fd8459070222ac11f889d1136441e2c580989fef3fdc0098015071645c44e58eed131a02f422689b3220e409c4ec51079106004c00a838b1dda263445888550ede094a7fbc013002a0e2c8b889cb1dda263405e836322f225cc1cc89a3220e27644588ff6a20f17cc88389bea2f302f48b889cb071607ec2f989bf002a004c718876f130a45e400e90b521f627628bcc38b222d45de45588549ddb07ec7765171a2e2268c1c59175a2ea02f48708065002a004c21b8459089a11544e9817f0132222c3418bf312d945d605e81fb1f5545ce4e38c2b915a30aa8b8c38b03f600ac00a8013005a0e744d58e1f06ae27648b7c3ff21e145b635d86bd118145ae31c91258b161e1a83dc7f90d2e2282820c1b70372222a7c4c24905ce449272bc3ab19bf046c5d7493d85ca09222f9c013002a24f44e58cdf017a07ec03485f313a641ec00e8f890e661d943a589850f9a19944b883ad089a0e041138249012e0b9c16f8e6d111e1e441fe86370a6d17ce8b5893d139600bc01685f31fe11bae17382488be73e243a58e57017a07ec375884b20820e041c488510be62272820c01500d2092404b82e705be228482087909caf02f41d888ab1cad45ae22c80bca08318c429b493d927a) (ReplayFast.packedGroup 6 0x18ea89dc6030bbd44ce2df85bd13b544c62af81af00e135ee2d48d7aa25b06740c051178636210a88ac6831ba6172c26190791116311435381bd05a62c42887c42310f13cbe311861b037a063c797510790f621dc2128c5ea2032c3c219887aa1f3090439450eb8d3a439e22e889ca1c7229c870c7ff21ad435650f80170032276a868c8b3060e20ea861c3230d8e390c18f83211dfa154c25584b10e4e1cc41238dcf215b1d543e450a7804e00943745093a2c60c5c4604c8d887a2c1c1b787cb1919424607980fb030141a62d890e3181541865098019002e262a82ac30d1e6d2dce1ff84370152029420d846f08b2288c50f8e151b6e0dbc100820f044e09e450b401380262dca5b6c01316d9408e00990d0a017004c848433d80260cf2803c01321a93a960098ea49eaf004c7ab4fb78026430a640c0131901303e0098c0e9c57004c7154fa38026408a7a3c01320c1238e00988e29e37004c8034f0380263eda77bc01320153bb60098f469db3004c7d1408f8026023a75fc0131e050236009808c807b004c01e4eaf80263afa048c013012100fe009803e9d4f004c77b404180260102721c0131d5d38a60098f1a9893004c6244af580262bd2711c0131c511efe00987be9c3f004c7214db380263a9a6d6c0131c45317e0098c5e8f83004c3e04cb1802632c25e3c013178d32ce0098cb2965f004c5974b6780262d9a038c01300e12ca60098b28961f004c5874b2d80262cb26c1c1af03460fe26c0c84310c63a7c24f865d0cb225025bec60f01f92cae009803d00822e0a4e9c0131092274a592c54f0a6d274e3018ef693971f2c39849a3802600fc01e89a313960c7c1c249cb8026268c4e588a71162274c215808f13b62df44b8899f164a307c5954cbf835a19dc2ee85d90a292cae43f898f16561e243e58b069657004c4c7801d011e02444b186b3108e1b0c363835b15ce261440081ad0f9a1e346a18551165625ca60fc2ad052926de00989b6964b004c4e588a713b6263c5be89710856268c01e804106b221245928ef096fb268c4e588a7131e274c00e842b064232141ad8013064202344b1899f10fe06b45be84371112222c3e68683130a25b43638d0496fb004c1908c1f07ea06041568b2e9347272c453898f13a6007421583b7074211dc4ed89a312e22df44cf887e96fb004c1908c1f011a258c5be81a303020fd459782ad06bd268e009803f0082268a5bec013011a06b407f866912da06043418c1f1de225c258ac1a50925274e45989cb8856267c43c49c7835207b24e1c42b11662e624dfc3911b0126ce2b490a6933f004c4d987b112c62c3c21987b70f721eac020803b0122267c33981ad09ba167c1ad835f044209c428b499f8026258c58784330f261ec43dc87ab133e00724d9c01312c62c3c21987ab003a1ec43dc8793064226cc4cfc87b114e267a4dbc7cb0f9a3abc4c249b380260c2c3d8897712c62c3c3dc808f012221bc3398b2f13be25b465f85a31dfa1f2c6e98843131e1ad43f9898493570d6c1af83bd0441267e0098433131e023401f803d011e267c4c98b7d077222c443d81a9035a12441ad89a7864211b24cfc013007e00f44cf89db063e0e841c2499f802625dc3a0803f0082267c4b889a3960e1f2c3e68e811309267e2198321133e0ed4110835f035a067c43d8477183d267e0098321086625dc01f803b06b632140d6819f0402088443d8c1f16e211e44c2875b050126561ef81f783ee08ea42ec4c309822c52395c6c70fc21caa2f9c6b503f602f42e385f2817b2dc44fb80bc8be73e6c57e825705462c822e3c22f195a1c4a0fdc20d017b081458b4099875211346fd4067802600fc01e830b061a0c3c4ed8db312e101961048311068500ae22c802987520e1a00fc76b10b9005636387f72271004e05e802900260eac4d14013817a00a400983a11355004e00a801300ce277c00f85f3137e084405e8029134e005400983ad0752264c4b987451f5225c401590c113b100ae05e844d03f6019400990930836278c0c081cf038e0e24113825705da0bc48348492803f004c00a85f3137e02f401589c30052269c1d683a9132625cc3a2820f003e0cfc6db883f108225c4371879301321e544e3837b8d8e44b204cc0150026276420d837a803f269c00a8013005202f42f989bf075225cc107806713be00ac4e181fb01320d0c06e80d5003e168459a401f802a004c01480bd075a264c2f989bf075225cc3a2832d0b8e267c3c988430be626fc4ca801f0d721adc464893120a9267e2f989bf041e07ec37186b3133b16bc42545c7934e00540098029017a0eb44c985f3137e0ea44b98745041e00ac4e1899d132a007c73d8971089a171c37186b90d6e442458b45c7802600542f989bf1cf625c41ff81fb0f2621843ca89c707ee0fd43f086c702c20a4c3c3851f0c4225b40bd913a81330ffc4d38015002600a405e83ad132617cc4df83a912e61d14107802b138607ec4ce801f107e210418786e30dca25c43c98549089a0dec4308795081a271c1fb83f519ba1f8436381610526438424e86211df625b4277817b01310dee00a801303f627641bd887912da21fc45386431f3a274a033c5f3137e00a44d380bd002a004c07083ad0752264c4b98745041e0d0c1a3883f10820c3c37185cd055221846d6402b8be6))) (q (q (ReplayFast.packedGroup 6 0x389e68a8a3f0d86052c359846f147628bc39b86e30f2621fc43b90b1144e1b9426084c3108e275c04d82271a821c442b884e3171637f46e482371c4e287a6fecd15147e052c43b86891bf935061688d4123921a2452151c99a2a28fc8e3c14b175135062ba8d15147e052c3c9887713ae026c57e91c51a8237f28e2cd15147e052c3c988770c12284c6f190b1144e1b0c517809b1336201c3cc8fd7223e2c82816c6c3145e11bc51d87372162289c33f88450d66275c04d8107038617e42ff84df096a141438887150c1215d41688a131b9223e481686e50982338c08791c3815a258a816c2272162289c3618a2f13ae02a4052809b133608040f7827d205a285a8e0c8b318d146fe3618a2f08de28ec39b87090d6602241138713049209343e5876d06fe28dc4508bbb148546f646a8a42a367066c1a051a790ee11cc43f50b18296211485884af0c02178c4b180bf234e2e0a8d6c38904d20e0a8d3c6c3145e022c0448087108a052c30085e3216212bc4b180f321421acc2378a3b0d8e28cc39b84bb0dca083c50b8061044a02a405284df09fa3894113827ca21b2dcc44d50b18296403268ac14b1a293c2e0be83fa9d4322b46884d15908a3a8468a8a270bbe3c2c25790b112c602fc2fc4d97841e365a68ac6c30cb242c406985cd21623c2c75080630b82382468a88450112021c04585a31ea218ec8d38e2ea1633c2c75088450bee12d42fc90b11426178c51386590112021c0458963018e18ec7a885a30d86218c2e58cd5145e1b6c8d38a1aa1633c2c0538ea1108a02940ab81150bee12d44b14ea18d863c2c0448087011646b436589631d420e2c8d990a10c02289c3048a1301c2455c7a8910d14460c3c85851bb8f3e218a8dac65310c546ce8d68601234f1b2c4b18a2f23663a847858847108a02ac0548089010e01840458a27076a08841af83ff22b23d4431c87790efe11fc43288370f2a28da886c845168d3a8651786c714661b2c4b188470d6602ac05480a51d42469c8d9835d0402443437186e5146e1e4c25d876d0a2e35dc41a51b39e16211404480870116034c06080f30c76289c8ab8f50a34f3c2c42388450112021c0458e5b1976289c06980c122ae469a750ca2f08de28ec3638a330d96258c0568847108a1acc044808700c2022c850822523661e543cf87a1146e46d450b8249073639ec10786e50b8e12ec75091b90936130438a8a270462179c50f80bf070946e64cd809b11b2275c8dc822b11813a862068ea1068d46e64eb809b1336236466e88c111ea0c448dbc28b03fd46d605480a50eda0a0a8d9c6c714661b2c4b180ad1e16211435989d70152029404d8089010e266c04588630dc61b846b38211041212ec2a38a1704f2089c38a849b117233743318655144e3d448d7c5e7018218ea8d6ca2f08de28ec39b8d569e171b1c78551ab908e0ea41c14f0b88de02a451d91ab14863c2c3618a2f146642d451b80ab0cfe221c3e58737111631948d685f11a6e20d421b87d9108e275c04d808913361db450b82490c0218247c38389144e284c50f8f130cb211147e78862a35b10dc42386b313ae026c4cd87930ef6218c43286e10dc60ffc0cd82a50a8e0fd47bc8a229e171b1c51991ab14861b0c51790b5146e1b2c4b1867f108a02ac0548f0b235a177c2f180c1017e18fc5c187790efe13f441a51ad8d8e28cc3618a2f216a28dc3658963015a11bc51d87370d66275c05580a50136266c0318a271c12196428a851d09be1db469b87110e2a285c632888b0d561f641158f87036e14f28d5d1ab0f2646bc43151aba35646b451b80ab01521f8c45688368c9b19342cb51b192ba165a8d7c089010e022c34986491ea146b68068a270cb21b0c6c88a2ea35712bc25d88450d66018c3618a2f1c1246b451b91ab0e661db42858a170bc61b941078a1b01e6258a8d6c46f147612ec35987411b6146ae05580a9106a224441d4d3f8c9e218a237c6070d8e1b0c51791ab146e11bc51988ab148642d469f51ab916a11ba704c4af09b9363670488869a8321140448087011619fc2fb85f90d0612d47a8863b018e258a69fc8b1147d34660be863e88df1b0c517808b0112021c4298857029611bc51f88770f261b1c1dc90a114661dbc8d5446f88de290c6208a37145e42d46ab446f90a611bc69f4d11815602a46c6446f8d86215c2378d188e33034c09e446f945e1c642378a3f10ae0e2c6a08e7b1446336605480a719b11c662378a3f10ae214c04480870116344444d87190d8628cc5178795077242841e191ab9ace285a237c14b10f6215c43b877308de226a8d4c49508a610d2665c30d061e332c50f51a78c763d42801c3112005469622187d51119324625d8c9110c5468e3d88a3ea3430174590895f15fa41048cfc5970d5d46762da85b312c5466e07c85e2a3331b9441f8342a32f021448b82389c7f02a40538e3ea32b1ecc26887870b1212e28c9c44d2322067c585519187420d6a8c7c307106542b63a790aca31b10bc587476b8ed60ec442a518b88422ed249ec385127a0e0a8c4c01b01fd460e1ae83590356460a8c3c32106b2461620e841f00e1460e15e8070a30323344c4517f8c921a0c30f517d8652276a8bcc7fb11413e661628f98a2eb218c433879b081233728b9c41902ea06c289dc5af2275456e2df869502f2) (ReplayFast.packedGroup 6 0x31451f834d0c923d442d88839147607cc05580a900c232ac399873714661f8441a90c3109532ae4d387cb1be622245838a17086e288c1da8e3e934f018c51380870112022c0628a3f069a19247a885b10c8607cc02f89a70f2218fc8ef801b1bba05fa4d3c0c5147e018c51380870112022c1a686491ea2176e2d881f31a810d3641c8a3b018a28fc0f9886310ce1e4c3ca879f0f420ffc51b8cab188a0d341c58477076a0e8450b8a1f0e8a176c5118b0b1be60c841fa8d9f0f0d176e74b89d70136266c79e8b07062a337474c8dfe869b018c51380c5147e220c05480a70112021c02f808b091a10dc2ed888b06b6052c33f86830b5e03cc6c38f5102fe18ea031c8391476031451f86591b2228dc031805f0b8219f40f980a7069a105419089a7143e361c6418a170e8a218c3c983f51616367c3c38df38f961f846a28a329b3f058404480870116147c8bf91eb1ea1361e0448087011610dc444888b0f9619fc3418f510b6e18ec1f881f318da218a4d3c3a123a50d36031805f018a170433e8a3f0cb202a40538a23069a287c1d089a70f96361c44449a79b2228dc0f989d7015602a404d8089010e266c0458cab10c63cf43c98e9b106a1a0c7a885b70f1247cc775434d94463a3432c88830152029c044808706c62c1c778846d0d0e0d341c58d9e869b10f418a865913ae026c4cd88631e7a2e2474c879f19d503160a5842b10fe0d3451380a7085602a46f9848d07160e8450f83b5142e124c4598a37134e284c4eb809b00be266c70c80c5041a08148fa835f01fe03041fb8a23160e3a348e051f593ae026c4cd830b064243cc5118b07238340cc3e99028818b1e4c41c8a3b014e10ac0548df3091a0e2c24988b3146e1d041d08a1f03e61b8c5b8883f146603141908cef144613ac64640c588560d3470c89a703e6017c062835e9c33029c21580a91be612341da86cd00c208826f9c9a7069a10ac0a5888303e6017c2ed8c6908ee0d6c062c0c501fd363e10086e2934f10ac0a588391476220c05480a7076e123424b88b3146e1d042ed8359040233d405580a50dd22dc425d8a330c1213c428a45db8112021c18f89a6869b10ac0a588830bb612ec1a648e185e6131447089288bb720e451d814b1106470451b87411b1e10ac5cb86e10dd220fc35a82011466176c1a6c1f31bb2258c05480a70112021c2d98ee90bce0c7c190834d08da12322edc42b03e6176c1b0835f07160e841908cef143e288c2548c8c9b1f052c0f985af0bbe132c6a84b97829633d242bc01b01f920e641c8a27029618346a48a33123e28dc85a8a3f11622e845cb8e132276215c6c784fd1705247e45a8e18907320e4519891f147e37cc391491f907228cc4588c17142e022c0448087123e428444180a9014e47d424b841b0cca288a8fac20f07160eb41e28a1f14263f061868d4690730224043808b107228fc48f90a123ea0e2c1d683c3078a3f028fac883107228fc48f88b10152029c24b841b144621543b78664907320e40448087011642d451b88b523ea0e2c1dc83ad07860f148508fc1943e285c509830d1f8147d605480a70202125241cc0ab01521f2c3e68a37116a1da441c51f38112021c045867f0d063d448f5863aa3e3152c2a286b0a3df0e941ac51ed84420d628f5c53523bd47a635a8712a3cf16c47a850bd863e42f28f2c6450d5537ce3ca8a370ea237ca8f1c79919b947861128282a3bf0224030896302fa0a528eec793169d476e069834101f2286a8ecc17d1815475e32a865316413b162698ec4a3ab20043c451d3889a38fa8e8c7cb0201473e3318866a39b029c052805f2397057c0ae80bf020547261248386a38b186c431851f0f261e1a8e1c74b10a946fe89f84c6a16316f4425502d8faa2d7a713c2a1102937f61d48e309b3b02a405287330e761d1c6ce4b478b7e2d1a6c6c7951a7d355e0f986391a8314d46a84d158ad215d44094af18a6a18e2256c74f15e111be256884a83e7355c0f98a430d8628bc2378a3b1a2a28fc0a58089010e022c69788a710ee21ec6348773221a42820f9c1f31a2a28fc0a58d8d146e22cc47f4cd186ba02fc6d64c1b873a33440708c1a99fb168c7c5496b83c21aaa0f9d02d0d8628bc2378a3b0e6e42c4513867f00c6382442286b3015602a40528e27040225ac37084c119fa1b2c10281ef03e6258c50b871509be145c2ff91bf024209e450f838b06e533f667e85750cfe1b0c517846f14761cdc0a588450d66275c04d8089010e266c04586cb12c602b445e88c11292138c38a82d11b921a146fe8f510ef218e267ec6c3145e11bc51d87370d66275c4cd87110e2615c427181ef129222f436591c292d7389c3618a2f08de28ec39b90b1144e19fc42286b313ae026c4cd8793054e25ac388871309be15c40f785ff0bee182450986cb1bfa258c0908a1f046e40a24b5cd15147e1b0c0a587931c4e0a9c51786df2162289c4eb80ab0152026c4cd87cb0aea25ac02c87970a9628dc2e5883519fa1db42d38a43142e1a243ec82050a7925ae2ba8e270d8628bc36f879308de28ec39b90b1144e19fc42286b313ae026c6a0871509be17dc8e2894912d637f42718afd094a1f642e586450d1d389e3618a2f08de28ec39b90b1144e19fc42286b30dca1b8c26184c11c4e1c5438984df0ae2138c2fb91c51291)) (q (ReplayFast.packedGroup 6 0x21c85088390f96018c521814b114e443443d48399072170406e8a330e6a1ad48f487111f722dcc6b38b710dc22054108849b0586238241cc089010e022c513887d0f96242c85088390f262ea241cc0dd14661cd48f48813102a164c16188389753052c68180e118361b7c1a3490b90fa1f2c0318a4302960cb45d480dd14661cd435a871123d2289c5b886e11026205460c84c10b260a7c12882131216251c271487d80c6290c0a5887d14362cf62158b3c96e7018c8e38a4290fb03745198a2701c201940318a430e6a275c04d8089010e266c045887d1ace2dc4108901f114e234444c80470d2604f47a881e30c8a400243ec0631486052c3c988a7221a21f241cc0dd1466038403289d70136266c6b38b710422407c81488d103c237c206ecd49147620e43ad8a17073e03745b98a3e81bb20e43a98a3701ba3fac5134ce38b7616e44b14b7f9c66172a41cc06314861fcc0f98b8486af0c341b940dd80c6290c3f9814b024e07cc044805f01ba006c2d984cb09d63ba42f387271d0203f43ad831f048d03760318a4306ae037459a85b512c503761858b7f143e20e406e837299970c7c59a4c198d7207bc3714b97a3021f7a5b9c0631486052c04480870116229c68b8c6910f62dcc85049a788b23302483c5a1109520e61c98397142e306451d4357844e07cc0318a430fe6408206ec1070c31018e0318839018b28ec3a08a370e6e28cc39981f30fc22e12031c08b0112021c03190a1107228ec04d899b018a284c1ce8907142e083c06e883d1082448c372833f0686351c1548549093e0d5a129c9450989037606e8a330116022404380632142241c50b88391476094c51f89a7107e373489149a79336026c41c8a3b01160224043806321420314509839d04a628fc8608e9f120e285c88488d9217e083c4eb83431086035483f4253829620e451d808b0112021c03190a11106241c1298a23142e083c0628a13073a018402f841b134e0d0c6a380d3144e21fc76d90dc934f20e451d808b0112021c03190a11106241c1298a230836285c41f8b97224503760458089010e018c8508883120e094c5118a171ace1e4c06e8a3f0296265620d887e81bb03740458089010e018c8508907142e359c10790810a921ad40628a1313ae026c4cd8e9f218242d485f884319ba017418988b912be126c38887d71b0a3dea06ec08b0112021c03190a1120e285c6b3820f107228ec8408549018a284c1ce86b50b8e220c1298841093e0cfc1a182a901ba03548dc490781160224043806321421b344eb809b1336241c1e5830f1d1a269c4ca86b5108616846658a1f19c628fc7a28d5f1bfd338e1d480a9014e338c4458887086e1f346f1849499c7052c05480a50112021c030805f011619fc3418f510c7605fc09082250bf217fc2828282999720e451d890701160224043806321420c3c4ca86b51086269c0628a13073a339474689d7013610f47788b0706e23c9c3418e9919c62bf424f8c3712321b94844907307bd265641c8a3b120e269c0628a1301160224043806321420e746728e8d061e093c4eb809b1466331450f843d1de22c1c1b88f270d063a6457e8dc9186e24548448994998b02a4052875b1989269e05480a50d0e319477888871466287c3e98cc50eaa28da483c1f31446241c3438c65110e28cc3e587d3146e1d545c24907907228ec0458089010e018c85080c51426241c51f90c11d3e275c04d899b134e35043cf805d1642257c6658a1f075211341928e311466357c57e8d8583c21a248cf4d5f8fb2222416791e899970e744eb809b1995350674f839d13ae026c4cd886510c60ffc32e834d1642287c665c30d21e645124d3c8391476022c044808700c642841ce8a3f21823a7c44189d70152029c04d899b10061e546c888b710ca19741ff8b21069a124c50f8ccb21e640b457e4907849e022c044808700c6428441c8a3b018a284c1ce86cd0152029c0a5841b069a287c18690f3120e269c24988b3146e361406980e101aa289c5cb8d351abe20546a0821105420cfa6afc08b0112021c03190a1061a20e451d80c514260e7487989d70136266c74c919d15fa179c80d8d5e9b0b022c044808700c64284186883914760314509839d21e6275c04d899b06860d041088b971a6a350440a881b1d323c5c6e4819311a637c26a0c9d7013638dc71d4d358b261f4c40949a7829611dc43d49078116022404390a108360d3450f830d0152029c0528061091a10dc1b78227044a09e21a6c0a9014e0ea4226848c818b022c044808700c6428406289a7144e049c41c8a3b13ae026c4cd8cab143e0e4474b834d0782285c107834301c6036c4ab8843203623dc483810d03ca428c6278afc869b20e451d808b0112021c03190a10722269c05480a7014a0d34100820f142e09e4113836f06e610dc083848d1d260552655c6091a69269e1858ccb061a3eb450f40c58c1e03121a6c30d0152029c05289bf06860ffc069848d16d20552062c08b0112021c03190a1107228ec05380a5029616bc6998ded143e0c3406283c120ca285a062c0a9014e02940ae815f020e476c6c2837080c7018c51380c5147e07cc044808701160d343248f510b62269c6f78a1e934f0d3441c8a3b018a28fc6558a370e821e544d387cb10261a844434cab80c6289c04380890116) (q (ReplayFast.packedGroup 6 0x284c3788a3f01861e7474f85e10f261e6c51188d9064a20e423f812f04920e246e289630302338c27484cd141d20e60318a2f0116022404380ab21420e6c3a68a330e66093c4eb899b19b2226c1ff87cb213a3aa446086bb0e22126c60d8a2709b2355a378cdbb114e1bc46a488768bc3022c0448087015642841878063145e10146d090270682190c41c904f144d01860318a2f0e9a093c05580a9014e0224030805f049232ac6768a1f11aa1782676ccab00c628bc3af8a370116022404380ab21420e6c3a68a330e66275c05480a7014a026c030805f133608c4186837306de041c21b81c1091a12541ff88a706820cfc51f843501a602bc105820301860f2c0aa879b126e284c6a18e790d762c5a655c063145e1d7c51b80ab0e9a28cc127884d14860de43e68a23020202a4053848d1d0a1252591d04519a902ae0558b23142d02ae055838b00c628bc05480a5043633e2591cb23147602ac1ca839f143e32ac5094b23815617ae1c580cf80c6393451740ab80c628bc05583b91c9902ae0318a2f014e029451d80ab0e661d9c3af874d142e28dc51985eb1bda033c5138b3d147e37c450f823119da284c30483b702ba2c8c0838a231be70c541b94ced81861e743cd86591be63aa46a1883d0d7633b42e64df381861e7432c89d70136266c3e787d1100e1a9c35881b903c63f3a6f8c0a9014e0e8422c88d5091a45bc51f4d9f863e0e8422c83808bd7018c517874d0ebe28ec0438089011628cc51b8a430f9a374c2f58f5099df04041c045eb8b6e28dc0678a3314861f344438d491b3d02ae0318a2f03e602ac2668cef19c6212a055c1f3015602942f54ded8296018c81d8a2e9bc710f47934d5181a60d6a2f5c51d0a2e17ac2748d509bc30ffc4df4dcd9a921bfa6d2c6830c921a9a6d1c0d50685367e0f980890116290c400878923e61e1a6cbc351109535260318d49145d178622c85e11b0f0c9423183809b0b0c7c08d83a5070935b608d83ab2391355e0318a2f03e6018410f87049a931e4c06191a29a83182428e4d1193fe1e22673c75d1729030e0618723144d286e070838f0681178621a848c81bb1d9450d40c38112021c02f808b0bc2428406e8cd71d063d4467380fd15c2030c432915107fe288c8ec83f70cfe10dc229888b1485339e043808901163a0c7a885b100c628bc66b904c96fb1a1c63240dd81ba0f045be896301da339a67cc7670505339e05380a51b4517865be85e103e635425bec063145e134c06e81f316fa086c3b3870296fb018c51784d30b66335c2f385df0036017c5be4cd78c86218a63fc21b16e70ed41ac4a1b8c220f1e1e3885891c30ca4425487d854a0a8412b40dd8bc20224043808b10ca218c32186491ea207cc42580dd00c628bc0f9806106520c844b1821f09a630b438185050bbd178641c88628bb71d3439440dd94463784202863f0bb6286a062c8ab1ec9018e2f080631486031406e8a1310fa22ac63f487d81ba284c30980c48f1712c477e45e180c6290c06280dd142617844518f65078a184c8e645e1818a018c52188ab018a0374509806314860f1467c40c580c6290c43e88a7018a03745098063148607cc0448087011628fc470879516e642843c5838b07820eac50b8a1f041e0c346b382471466052c6c887f31eea0d0c32c88391d8212ec06985e1144d1e2e4708a3f0f2a018c52180a9014e335c229878a99af022c044808716e642844708a3f0f2a45445114b7391c228fc3ca80dd1426018c5218089010e022c1db8d9110ca190c324883907fe3d446d28d569647114c71f48e190fa018c52188ad146d21f651d887d0e661d04591487d9476037450980a9014e335c51f8b7311c20edc43e4bb78b6e2eda470c0631486022c04480872142339c51f80dd142633e41e088e1142d33e605480a700c2017c8d4849691c32dcc0318a431cf623844324cd79476022c044808719f242846888a17029621dc43d879307fe335a688c0dd14260f040318a43011602240438cf92142339c0a58d411a22034c0458089010e428450f830d1ed9350606e8a13014e02941e64d1180c646f267cc0631486052c59e4cd780c6290c673820f21912c8e5918a3696e7018c52187951a2228da485c7951acd20e604480870116196432491e7144d037606e8a330d6a018c5218839146e242c4568063148634447b88b22921720e451b806314860224043808b115a2c8c4858d972141242e06e8a330d6a20e451b8063148622b46888b230e661b8425d890b19f228ec66b8b7299f3052c89d4b7396e628fc0318a43107228dc4568d41144603745198d110152029c43283ff092e124c5ee83a1086e285c67c8a1e9a83105466c4d2f8fc622b45d4c45311352dce41c8b73146d242e41c8a3700c6290c6b6890a96e7018c6b68a429217242c51f4b2380c62c8c521490b944e20e451b806314863a843914839907228fc6c880631486037451986b5107228fc3ca87350dc212ec0938089010e022c32186590c92289c7a885b10bce07cc02f86931096355c06180fc91c3288c1ff8cd890fb39bc24b483981ba28cc39a80631486052c41c8a3b114621dc59e879301ba28cc0448087011642846b38b71142e08045de88e1076221f2470c0a9014a1dbc13e487d81ba0224126483980c6290c69780631486052c59e808b0112) (ReplayFast.packedGroup 6 0x36ce02f8db298bf017c62f47c180be1f02658c05f196132f602f8cbc978f017c5e34cb380be32ca597c05f165d2d9e02f8b668097017c0254b6380be2d8a038c05f00e12ca602f8b28961f017c5874b2d80be2cb28e9c2a91f2947362d285a71601471e2a488d8a3831cdc1088b7105520cfa8dec7530fd613bc8aa51b980be28cc00b8019008245528d4c6b50e6e1b82695c3af1a55468e02f866b0cce01c28cec2b9044946161d78faaa303017c00c89929c0f017c34b86991c0d45fe2ae855f0bcd453e02f821b21961c0c2ae9182a28b20fc1b951158b760492886c05f230943d615e82bb06c13b7e07a83b71dbd437602f87570a2e144c309804aa1b3017c5878788a1af17dc2ff86090249432602f801912e52da602f83850e5a2da439450c58b0a42ae2db8641176e18e4854c1a31a913aae0ec8eaaa127199c31f507f876a0882832c7fb21ad413e02f8017003225c2822c78d20430b8414a4bbd87722ef476f501f876a2992800c05f0cda19bc8118ea49fef017c45888e29fdf017c3dd8e4519013f3e02f84d920961bf43818ed10abe0aec038401f878622d400f4fb38b0212c429b4b918eb62e427cdc12107113e1e194898c9ee31ffc4504f6d9ba619142d187cd222935260e78d489e8f19047a2c3f10f1d3c8e17482e10f113c5e0cb8b209e0705d41fd4eff8e6e29f276dc4ed0bed28ee3b68a3a9d9f0e5c5394ec58b46210a0dfc6210c3606fc87a4ea18fde2262749c5830f0d3a1622e845b214139e618a88429c7f047c0464e3b83aa0342719c7830c8138a621e831506ed38663328a749be342d453f4cc1847e33026f6c2450e51373644588870c360b4c2b78cce9b8b1d5c3944dc194ea0c545394d9d95422a74530890b153d358654e820f14c1355e3208639034605fa6a7c06b0cf93526063817e9a4f017c44e8b69113133e602f8017201533b635a8d4e99c70454081815e99b715e432086390346155c33e45798af215342cf4cd9999a190431c81a30ab619f2662c23f070132ae0eb8a36993f11a486c4c8d8d36305262ac05f0032005c4ec4b758a32146c2aa84dc96d307545b14a438976146251fc049050528ee0248280946f0b9c519c05f1e0528be02f869d1e3e005c86a803f007a0e22513cc9510c5288e18a8c8c89cb20f4272402f849e00ba03dc32d00f5148e3658522943f0c9c767467980be067c03846758cea01b433c41678b46059a474cf5b11d1285e41f90929427093c33241fb804a07ea42ec02510b927de39f8d4280f7220c03d49d7806e3e6a291c5232329273e04f8dc0937712bc76249b38b663c8a4cdc9c11f65258e3a18fee928716bc7a348d58e7227da41cc58b1dfd1bc64228e288bd71ce47c345e1814626ca1bcc039215107f63f98e8083e70ea48a7414b864a4312097c29d03f9033e16f82948187031c85540ab8976144a054c5190af61472052c05f002e00644c2408b993e022602f80170032390a043c05f18a9018e1d989ce80bf017c51d85eb0116022404380ab2142018c517805f14762dd4513876303e602941d683c5143e284c18680a9147e030c3c986ff0402351a054c05f1476018c517876311622fc2053c41b10f5029602f80cf1475026e1e18e4c80c3196466a405f80c628bc02f8a170ece01845138d49013501860458089010e02ac85085c100c20e2c1ce8a130c124732030c063145e017c50b876700c228fc0f980a70c86029405482011b9902a60458089010e02ac8508a1f061a018c51789bb067d02960308a3f010e022404580a70c86018c51787671ac228dc05590a10152029466283a91b3a28cc46a82830502290c10082270f9a1c4c4dd90c6814f018c517876700c228fc6b08a370116022404380ab214202a405280a7143e33141d48d9d1466235414182811486080411387cd0e26431c6a483ff029621fa053c063145e1d9c0458089010e02ac85081f301520294053820105061c0c1e084bb1c0a284a053c08b0112021c05590a1061a02a4053837906860cfc50980d307fe0f047438b69091901860318a2f0ece022c04480870156428405480a7014a030c32c879300c204bc50f830d0bc2284c1e0828305020804113834301a6250c74345e18116022404380ab2142018c51780e11a8e174c10084bb0e0d0d361268280825f022c0448087015642846d08a231a3e0d32030c6590116022404380ab214236845118d1f19b5017e02f8061025e28fa1bcc08b0112021c05590a102af3fdc6a3412f81861e4c055824f00c628bc0f98d270dfd026e0318a2f03e6318a030c0611446093c04d8d4902962e7204dc0ab109a0de2030c41b00c6026c517405f81160224055824f109a018c517875f0e9a28dc519805f148620041bc87cd1446018451f841b0137052c5c9406183e6030c3c9814b110e1e243c38ce323e5017e0308063145e022c0448087015642841cd874d1466093c42680a9014e029402f8a1f079208c4186837306de041c21b809b147e229c24983ff0682034c30481568137018c517875f146e022c0448087015642841cd874d1466018402f8a1f061a08c41b9836f0382220c39989d70136266c061879d0bc21e6c49b8d430e2e1aec74f805d1642253c49984e30106112202fc063145e1d7c51b808b0112021c05590a107361d3412781f30136017c4cd84590756))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca444b88950a12142c26a85e320e3006400b87330dca1b843ca801d0eda25cc10790a101f641c403853298b6218ec993d2eb264b142c2f153239d6e16c41748afb011e142c27e85e3017e2e0a990caa7150a0c3c1a052e5958e2b7456d92e5159d4c7e546839714a13ade66692df26363adc97786391072162c704806f20893ade6668eb7003218fc26e8845263b01bc5d2531b85d23c94822531997fa263a98bc88b131d4c5600b85831a3316fc68c4d73864635ca5b6c31f07422db41ac531395462b740178a6ca61f4c3c5524f979f2e2b7a988cd490c794c3e0178a6ea61b484c1af530b80a62682984c9d9260f4afc4ef5305863e0d72981cd6114e94c0654b839115094bfe1d08cbaa5fb22d45d052fb8d22006400b8ea6a5f32a848a88a7ea5ef088c15f52f5802e0072979c31f19414bc634b863925df16f42df80909d6f006400b8eb709b94bb61008278a5d7030496c525d8bf6031c92e52e9818e030c96c815ea5cf16f42df808ea5cb42d456a52e383b2074460552e194e22b74542839b14e22b4c5a08a96a5bf07640e8863ca5b74b6c96ec66515494b6e3328aa7153a2a7c85a8aa0a5b3067c0bf51258b06449263dc30f18f54b5e0ad815d034a040a96acbc710fd4b4e90992d187420d62967c5b7259b142c965c4fd0bed4b2632c8aaaa58f0edc86952c3a5862a12962c6e515954b0e5388d6515954b065648ad114de334c54152bf8cb2172a95ec301057d4aee1ac835f077603fa95cc30d16814ade2128070936f26dc3e686c7130942ce1908ae095ff42cc421844315fd4ad63cf82a919d500b60168976a56701c42968ebe9e07443478152b18cd6384a957c06d00de10d2956c8bd25514aae39b91e895e316f457852a9887210ec57e52a784360ed41b052a583c21aac0e1813aa5471e5437152a1860e1d54140529f891e124c1d581eca2bb0c848ae529da4520d7a748ce910bcd4a6e038921324394a662ad9212a52f0c74421529590960c8c0205293908e0d72948c75b25194a3e2dd811f0bfd4a3636387f317094a2e3f98286a513181493d80f90bc6156c7119023250f085c1b0444b810a24e4225527b81f2423a919c6c11ed71d3c394416382c63daa8fbc2e5048d402e34e869b14653c7e36091f68f4f01744be87a699473a7c4f98fe69127224c34e869b194622544488f1f145e211c0444f1f8d3a1a6c78f82452016211c93e8730a017091493d4f1f864e005c1228f9a99471fcc8b348939e3e224c6514f1fa4c23c7c234846b24993c7e930832711421c947cd4893912622847b8923324fa17fc78f8849007e0e22449c46908d6224c926900b01221b2493f837f0e61402e8059248973b2e7443d842f06794a1608d928387560e1a76dc6011db54a0611f838881fb179476880fc97ab1d6c5ea527f803213cc78f527d89ee0102919c123246549ee43483891f3648cc91d9273007921a62358868a4f328dc39644ad8d8212b293bc12308ae0e2293ac45708aa4932939c4f70e6149c622683f6a4df1864936c121247549ae5b48dfca4d32c64300857d1dc9499e0d281eca4cb07642c582e924c7005c00c898ea4c304842dd85fea4b349641c2525f88ae021c18f83a108aa33e41c2525da4761cc292dc0d703f5496639892578fee1fd467c52558fd61fb467c490f921e2362929c69d0246024c3928f1f0bfe16ec04652518a6a2e92927c31f074638c2926c4f709f2005c020524b863e0e8c90c5249a372022438d88450bfd491e1228f1b0bfd491621481eca4871d1c5345241835a03fa91fc7f9114148f618f83a3198948ee364803ca47336b407f806b044148de3948245011548d61598308a4671ff43ff8cf8a46308748c187049e3f3c7c2dc85fea45f118c450522d95322a24556809914c548ae3f382fd106948a6191898ea44f0b6418442b18abe22c49138493091e06a41e28071056239041fc52278abe0adc0388d8305ae1eac18452258786123c2488301035201c2911c2950f1948861d58baea43f117444d4e1d9c3a226c3f78cf8a43721d490d521d81ea0d6a90dc35b01ea317a90cc2430709485e3278620a42b20bc41282bea42710a42138070a423089c1188d8515194836906863aa41f16c4605920d8c7205d42968070a41721143c88a03019d48262de85bf1309481e3018dd0a40b108c75152038ede18341d888589b5718343b48daaa3af22c47ab5049a066475c82492018fa61a2c4435049888231448248dff22e9475e8198c51111630f43468dff15fa475c8ba51ff914e3d5a8fec43717cd47ee1fd81d1030147e620c841700e147de3a6808aa3eb21fc8f9c425084601c28f5c7931d05479e2268380999f222461e8ccea3bf2c3c43f51db87e240828ecd1d90d9625ca8ecc7870f1e0b8c3f290c8a31b4634533873f1585463639b874514d1017e02f918ca263017c898518380be460a8c3c05f230d440602f9100a20f017c883401380be004a5b6c05f16d9408e02f9022a017017c805433d80be0cf2803c05f200d3a9602f8ea49eaf017c7ab4fb780be3eda640c05f1901303e02f8c0e9c57017c7154fa380be3e8a471c05f11c53c6e02f8f1a9def017c77b4eed80be3bb276cc05f1db13afe02f8ebe802f017c00b401980be006278fc05f1e3d2bd602f8af49c47017c71147bf80be1efa70fc05f1c3d) (ReplayFast.packedGroup 6 0x484c5b953c3954201ec53f40c7818e00f25f0c5b717c14f06552865915313b2e6d8875f1b621d347654275a2e209d424953b581ee178a8b5c53322d53b2e1f08db10dda4ed49e193c10ece22dc76593cb09fa142c42585fb198e4f4608a803ca79f0a3c17c82be9d970254049937710023b2c24981cd279618ea9e6d3a7110d4f2e2df8985131e25c400e8fd122654f2601e803f00514f1e18f83a306b14f0628584fd27810ad615a8434a78b0bcc40c53c3a76a36c41ff84d90ece135c909933f21e24b729e0c5b726e94efe1eb93bd837a05aa9dacdb119624ed29ddc8190546204a9dad3b5277616fc0464fbb87ba3eec1ec53bba76a1a649dcd3770c754ed66d884d927693ae60d08eb884cb099424653b587c212ec9da85a10b7e41ec9739307a60e315258ac1ab16294ede2478493078239029dac69325994ece37286e10f324dfe48782129b634dfc6d853b1862a2a4a9d7c52d25a936c66d893290a1613f49bc84d525a94eb605f803c9b634dfc6d853ab876a0d729d4c78705c61e3a9ccc391073a29229b7ca9d263b2c1c5464db1a7321a549b7931d27324b3c6d853a79e4a1f3454893a59de22a82792ca9f1de22a3a6d8c75b0d2200b428584fd26f219fc25d873326f6178c8d18627051e3c943c787cb0d66221c6d8402d802e00b27f6cacb1fda36c2016cc55014a00b49315379996e4de29d1cd490bf54e868a88a80a73b005c9ce539f811e4e7662a80a512ee4e6e00e879523514e6666c84fd0a1637429cbc3c102b54e565508da114fd4e4e193808ca7231e548a8538fa72239ca98ed36f0ee2142c27e938f26394e4636384b71a2e1a6444881fd0f120b7c044538f8d8e12dc2fb86190d2a33e492b87890e620a3c067531d8d8e4c729c6c21706b14e2e54690b515214e2617d848ea70b0abc1af5383908a16c447f8ccd1dd54dbe9b7937f908a16c498ec4dd199a4c729b7c4bb26de4dfc65b85dd0eda1d4c9c1938527064ddc0468323270f047c06853858ab6484c65b91a3060a0f849c288210926123c1db89c6a70b156c65b91a30bba4e1431392cca70b3c943c68efd183e4c329c1c665153a29849819081153d4e0620283dca6ff13f4285937926fb178c9bdc5fb017e3a9a9bcc4dd199a01b4779c6390c7e3bcc06385faa6ef05e404653758bf64dce090803ca6e318e49b4863ea6df1f8c1f08e15915a226a6e0ce151b814db601e8382a6d710f4544536983a64baa9b3caa5087a2a5299bc20f15054ca63348cb687c34ca499b83e087cb0ee41ad43e187c20f9437686f91fc10f961f2855b07c24ca427e84dd0b62468c148845326ce189c90353678f1a0ba4996858b180a02429a9c32104450f8699483e1266f12bc25585bd0f1e3c8c57d83f10c82076499b5333951a0e4453d4eb785221e3a1f0c3e51d6e4d4c1f0876d0a164ca43ad91a3082e16c41488f47108e3c2c7534db195962b646d88ade87c33adc26c932907ca3adc228844f07c219a43218771096e4cca9b2c84b26c70ca475353618dda212a970ca97150a0c3497043e187ca3adc99493610df21bb48d185b107c14d861f28eb7234617742d893290ab612ec3998417060a4bdc1908f4504020ab41fd884b02fa1acc3728976a5ef0a4497b535f818617f21f0c29110961e2441183e0a6bb1a5c3fc8486a6b71a4c1334f4586423d1275bc3e5265232dc376874d0ebe4d4c75b4f479e460a443c4878f0a66200275bccb71d6e16fc3158f230f0e02444004eb79e464d5c75b85331e8d3ade7918eb6a6b32cbc2118fa2a6a7114c99443e187da0f8415f52cf8d264b3a994c3e50a164d4c99486ed1e4613f43a6875f04ce4d5e31387870b1620029a9d3290dda0f949a992cea6ab22ac62553538c4e225c3c3535195464d3e6d08a80a69b0d641b0832301fd4d2e5e48016a6930e545a0534790960c8c04653458cca2a9a9a1c6250cfa4cf49a0c3231d4d4cfe54c8ab500f629da99ec1ad035e0d7a83ec09520f94cee1d19304a673484c95352d3863e4b4a658c8a719614cde2c58018a66b0c7c97f533398aa005c998c9771b220072997c9770d6a36c2994c3e50ab613f496781d90c4e1a4498d801919f22e0c26e5319a4260d6a90ad213232141f604b846ca0e317f46a48640974322c45d04eb7900241c43c443e587ca1bb47918eb7086e485483e81d9262a133498c507da42a0f943768f231d6e10dc5788b47234e02444c7874d0ebe02941e9801ca0e30fb44474f45a21a0d7a1f2d2151e8a4b8c75b83e520e24c5421b84cb263141c62278eb687cb3d1497185b11d6e12ec5788b47241e302c0478977012201bc14883e510fe142c2848c55242a4ca43c486b30bc641f48385329a3a2263a90ac4531d6d41f6399907d0dca1e54100921500393d1675b8437199a4b7c68c8f4526524cac44b858b00324c62996c7690eae2002995c7870f1a21141f8863ea6530ba457d808e9e8b18e431e88451e894c9e00b93189d6f3adc3768f23264e20e40ec8017003219fc21b8693262d4c9e75b86ed1e462bc428584fd234e31dc991c03d0bf931de2df8c77002d469e0e8808d0b7e18ea75bd1a726463adc97185b126524cac00b932720d14cae33f8eb7265610dc2659316a6574c8c75b92e30b622c3462a8eb725c64c8c2d88b0d0032005c4bb8087008207f405286b50976)) (q (ReplayFast.packedGroup 6 0xa448d18cb6a3b31a4434a801896e7085c5b94f758cb22a2272dc3f505ae123a615c3070752123216ec2dd095e12ac1f4484f85f6123413482ea906f29dc1078a628eff44341fa4635847e0baa284c57d0b1620da1f4c5bd0d7e45ac9d4801885bb0b742848db107c20fa431a8b470c7218ec9ae8b5907d6213c3bf88a0909f1da4299808f265a1e243768f748c6b0fa416e85091b6218d4212842310ee01c4427854f1a323a9a31acdb118560fa416e84bb0e6618d49c792bd130a00744ec8763265d18d66d885090c6a396c68c93531eeb1b1c9f34e5b87c236c416e85090b06382c3ab91d5109518d66d882dd0a121bb43a5916b23aa223a1f4c2dd0a1236c41f0887f07d22d1c906808f01220a4463a8d7d26590fa66158db105ba396c1f4938f257a261400e898d13b21d8c31a4d6587e61e3a31ac9770ede242c4b943e998560f846d882dd0a12359431a8d190c7e4f9c36383e90f1d18d631a83f70eae0ca49f34d658ec60b72615c76905bb3dd42848db107c212ec16e9343185635948ec8e0b1a3218fc35f8993011e02441f5878d1002224443b939ca3b312ec9a9854f23e64c1c95e93f49acb3dd49a18c2b07c236c416e84bb1aca382c43f8d1927e935967ba9343185636c416e8509097645ac6b28d1927da1e1c448888127e935967ba934318560f846d882dd097618d443f83f706524fd2615c76d18560f846d882dd2686142472d83ff1aca211c7058d191326263401f803d12e625dc1c4820f137e276a705c8470c6a382a6b2d3530a9e47643f18d650f1147669a986350cfe4de41fe8d65852210640384c2b8eda4d0c16e8db11cb60f8425d873318561acc42383f507ee3aac3c2817d23b226346b2897698574d0c27e850b05ba14246d883e1185619fc9cf937d19994c1e9a9863522d619fc8ea83fd05220a4c03881ab27e64c1c98a53f3930a0074633898ea3ab0ca41f3808f23a947d633f93ed0c6a0fdc19491f4a6871d7c9a1539f9a321e1c6ae898ea6f30ca41f3898f1aba1e229a9d3790c7d4d0e37682dd0a1236c43499342a60f075c06852bd8d320ca40be911926290b767ba85091b6212ec5a386390c764d74299817b05ba4af43b6939f13254af616e8db10a1248341488f7507c21dc420b83f518ea4d4c41182be85bb36c4284920d05221be416e93f325790b766d88509241a0a4437687890f961be49ae863b02f618e42998b471eea0f8425d93fb07ea0afc19282dd132626144b989db13ee136441e9306a7f736c428493f3882e48329c1c6390c76153c0ba80709eeb1d4c9c786c70a1236c47ba934326bb14246d8920d084621fa7bac75b271e1d346d886c70a12396c25d87331eea4d0e33f88e123eb007473b898e9eeb2d1c7ba4e77936e221a669c5870b161cc2284ce5b097616fc28487571cee1dbc4c689772412334c4b945099cee14249c18db10a1221fc43b93430b6239dc66685bf108a1e1c3c793ef112247d2284d3430b6239dc26e85390b7e12ec39993fb0a114cde99b8a6e8a134d0c2d88e7709fa333428485bf108a4fbc2d88ccd0b7e211425d93a926ba4fae9f98992a68736c44ca8e771cb61d6c3a985bf09761ccc7bac98d12ee276400e8f7512e54c269a18aaea3eb0fac31e4e778b6236c426b91f50b7e168425d93089cb736c41f083211cb64fac2ad85dd2346443473b8f44a7d7142c9f553f98642105496353eb87c236c472d85b10bc603ec19084d5221a4ca675180709cb736c41f093291cb632da994c50b1b620f849948d1918e24fac27e93f90ed21d5c9ad93e6a7f34fac6d883e12652346463893f90ea6277c4bb801d1fd627629c7c4fd07c24e3a9fcd3eb09ba14e46d88c7107c24ca468c84bb0e664fe49fdc76d13be25cc4c2808f12ee00c44b089d90122023435a8659260e1b942d285a703f6174c0cb8866a7f34fac6d88c7107c24ca468c93f789764fd64c9808f01224fce046939ca7e3357c67553ef81224fb63c393a910014fae6d883e11cb54fa631e937987d61e3a72dc6f90642135c8868e5aa6530c842a78ccd221a1be472dc3f51b123d1414886789b6336c49e98e5b265222c443b4e5b9b621d5c6d887691cb54b3e2d893710bc5396e9e992cf1b621dbc96d93791b621dbc9e992cf0772396c9f3c08f0122023401653e5a16a2a729f1c24507014f869d6893ca6f336c49e987570ed2142c27e8cb7259e4f844229378a7c333342db8d8aa7bf2b4456b8fd1152923ae03d88eb14fd4f763e687169b174ea48b58d8aa6234c442fc4d9d9b3a29d27bac7951ee91dfe3bf884aa7b70c7c1d38cbaa7a71d8c6d853438cb22b5a986c65915a13b2e424863f0d7e36526d8cdb10dda1be4765850b268613f43a687670ebe4f7c986931315aa2b7456787cd1546156c9ed530d8cd2190c25d930d268a16dc9e1933f0cca298454f87cd0b9620f49ee93d2a61b19bc59786690ab610c42db9341261a0d641db80ff017e17f434886950c4e4ea400b53df9b6232c49a1cdb10e9a36c43af9342a7bb212c1938ea6a61b4d0498653dba5a64f665838a92a6874b3c7658db10a161be427e84d90ece4d0c133867f0cca4d1454f8c6715414d0e2db850b0ab64d0c96653d7822e33e29e9c9f7150d3b2e6d88ecb27a621fa9eac9d70e294f4e26b8bc682870e040a18388a79728cc67c838696e7) (q (ReplayFast.packedGroup 6 0x2c9e4758adf09ca2a9c8928b270d864ffc10d83b50e0a3edc3d99007109248a499c8535035a4dc29ffcadd150a4c048ee4b2789ca23ac5538a97062a1d7c56e8adf15b22b4c50689d1148229c41ca8b41087610e459387cf27c337fc7b950b78cc6198466e4b2795a608c41ca8aa7062a1ccc1b989f7190e1c5c35d84df020e2b645538a0d13a229047b988b902122c9c52d48eb8ece4f8427288eb154601ec85b8a80a7c323ac5498acf0ebe2b543e684e5160e2a8a593c5b7164d2e363078aec91d723ac5c6831f224a4f841d18fb784361b0c7db8704a7c323ac5c690b789ca1d7c85b53df822600f290ac6c527c142de361831f224a4f7c3e590b71bc21c143c48787043a307c2968071011e03bc90a53df911210dc18f83a1274e1b0c18f8f89070142de37b87b325a52e3647584e50ebe44943998767216e2e329d3c6f70f66460a983c0f506c142de9ef90b7274e15d4442930715221f3454753078f960c545c493070f26401c3da8863030e4c9c9ff87cd0faa29a455683950cc244444cd53ff94d64d245665307862a1b0c6f087050f121e1c983821d050a307c29683ff07be4b9c047807102c20c8c07780d106b6041c1c58e8aa16f2c1c444888714be27a44d68a1d15222a3c21f90391d5242dc43288631026345420485431ef142de5478a91143a26b44f486c30f261e6c6f08705043a2e944ed852d015a01c40c388d9216e23049fec6bb0e212e3654f8aa114c22a1c8fa87cd13ee20fc5c64aed8b622bb2475c4e50ebe1d9c96e86650e661d9c9e19125153e1f34443867f11d54fd62ff85050bf123ae47586c327e923ae9e18dc11e5623ac5c6c9ed14422a7c5308a870f9a27dc118902d2222221c35d87170ae22e329fdced1200d47768a891dd16ed4fd62db884b064e25c457893f327df190c6b753d394ee0e44544537d8d8637ba9acc08d011e0e849e552098b6e37ba6ebd2091bae2612993c5b101f64f4a98bc5bf1bad41660cc9058a60f0f5c4448d55850a3552970c405061e0f5a938c39b073e291a5a7cb4f068547d65308395150d449637a83e089cb09c437b87b3200e1ed40ba912509ca47568fc8ff0a24b05d4190910d267a0fec899877d0cfe4752272c271200e05d43da87b3224a1e4c366876709ca2b6c66b8f4689cb05d43c9873309ca3d1e8fc91330cfe47543be8535265e18dc21b897289cb190c0d7866b116e139497084371e8e360c16b830889cb218c4e68a0915a229bc5418a9515ae2acc3e6823113ee204c2728716a3ab346431f88490b7a0fdc21b9316a267483431e88490efa0fea892c7a904e13fc619292709e8f123c24981eb07913c2e8d18c0a9d431a5c750442587de14bc320427185ba09c436187050c623c2c6888de11e8e2cbc5c9842500e214b468c93ee9e8f1b0c15c8f4723aa2e4a688c6c30ec220846884f0ba6b221da31bc3291e1518c6638821d165d09c616e875f0d8618dc1388de1131e16fc9be91250c623c8c0ec92629bc316f49f946378c6e44943188f2303b2460231bc6370b7a16fc4c94637a7e64df44c942718d861d7c1388321111e16f42df920927de007429686370f9a44340808d8884e31b0c3af8271224a4fb429a8631086e3c8c0ec93268c6344949f685350c62189c296930723e909c6361875f05ba3fc413885bd0b7e4fbc31b8533109208044c6808f007a261400e88010f9a1e2444489ff086e46b41fb8de1226509c616e875f1fe21b0c138937d865205f49ce8b470c823d1c791852d0a6601c49be801684e30b749f98091011e4fbc4c2801d100214b43e6878911120a444ff8437241a01c413881af035245c29f9c53509721e1c2c493eca7a7468c2f3539f89d212e29cec17d168e43341fb8641234606bc2a8867ca71f0edc94d537d83aa4df28c0c01723014df60d680d0a6f30c948be51398fce44e29b1c5330fca1e1a941c44d25054d862058866a6bb1f646ff4db1a4c236c2965d0cd2345248e6ff892305e94ae61018e33862208ac0ff4e098a5e00626a7c06f1a9d36c665b85fe92e726344ed8985132625cc1ca92b8996f1b1401e46ed877232ea312c5bd003205ec32042dd85ba32dc3768db1095219bc2de8625095619046a4801b1c1132c65838a888ddb0b7465b8669165e156c3768cb09c132f840bf4cb785ba13f43128cb70b62175c2fb4cb79c661bb63a683e1a5960f8416e855b09ba4d7459786ed163a0abc59c46eda5960f8466682dd0ab613742de862526ba1904337801b1c121bb40bf809527da4b2c1f08ccd05ba156c26e935d165e382458e82af196d1bb696583e1199a0b742ad935d0dda2cba9aed2cb07c238ce16e855b09ba16f43128cd899633334376ce091d6d0f861f084cd27a50f863768cb10dda4b2c31282dd0ab60f8433e8175035e360c1fb88a1109238ca376c62505ba156c1f086ed00e205d40d783f710920ca432085350a163a9a376c75f0dda0b741f084cd23a94d4e531823115111dfe7a28321055a1dfa8eaceb7052218bc29990cd23aa0fe2965c2dd0bae16c431292caa647010499153438522088c18291f9057d42565358ad7158a2a8453f909514a94cbe8fc83f8a62b124c428848ca57b0b8c16f87309dd72a3c74b899a8c4b189425782dd0c4e4ea48ec4cb79dd621e2312c2dd07c236c4285862526c618a431283fd26c2) (ReplayFast.packedGroup 6 0x1804a0e85b1256e47e441088230fca1f9c0528ca70bf150763d6852d0b3a135433385609ef720b433f8f7b0f5e468c78586790d6a0f848234f7b85ba09c441687331ef629bc30086890d0e28544f089a50b623dbc6af8afd010a372449c8b8b283a298479e8b211da20a5c038541d8d6a0f2c95b87cb23d222243888447280e45f61b388429ef70b7435a8271105a1ccc8be8f7b110a1c4426f93fe9ef71ad49088bb911124bdc33292dd1aa629d42f58e9f0d123dea97bc5b10c0217949ff80f3246145f633f91f9256e1f2c4448d43086e40741928db522f94ade8fc867f256e4d0c907830525ed4d0e9a191a2a5b3302c5788cf7208e4ddc96c53ff8cfe4ffa95bd10d0642403445fd1a305224adc3c6482d84e222fc4168ac319662b4455689c113fa28c4401930d1a6e1c8c443888b188a1e7c3d082d3234120b6659882ca82347cc3d5887ea5ff199454e50c9802e43222b3c5670e214ade31783faa41b16742b04f17a03a481495b4e7fa04621fa416c8bf04e2200c41689bd145a27e45558ac9259234dc3918867110e319435382a90fb215148d0482d917e200c399882d134a278450a8a6314de34dc7b787231abe31943d091a0905b22fc7ad88bf10061ccc41689f1156626d47b78d370bd6505463291a0938f3cf47bc497592b6165a416c6b5117e200c39988870f961f5c3ec83e1242225d441685390f5a14b42ce85610c861aac3539041162120b644584370d6a0f8439994110d221a5462a882d15064b746b391f905261e4c63a482d8d2a1a4462a82ff086e484c9e5936707420c7ca0b8fab17d2123c02585f1105a14524bac73304e222fc4458437110e1f2c4ba806d00de14e429692b3108a211c3658641138e27649ce80c125ba4bfc9b349c78d6a2ee490888870fae3c5a4bac73304e222fc35a8bb92422221c3ec87d71116200ca0885b7138e2a0c96e93371ace42043c9854909824d0c4ba920d036e39fa4e3c5b7086e484c9e5936707420c7c8b88fab17d2072472089c70c75504635a921117723dbc78bcf1728193cce3318f32a7974434190901d87ee0fd40ba93ca917f32cc45f4ebb852e1e9245fc8bf0cfe200c3998ebb146227f44e08a69155a2b4498687230d0e1a24433879f0f4240748938cad072a0e7c547900f14a532b66568889058a0b3c12b5127840a1b7c2e985cb032e33c280ec9fd146237fca08899a9d7722fc40187331d7626944f08a1514c629bc34386890cb23dbc3918d5f0f422bf46ff941b1642256c8934ebb917e19fc40187331d760e541cf901d283a2a548078a58a83b50542f58d752839407633f901d151150767b786b524222ee4a0dc6870d1219646ff905b10ce50464ad81932817165c3584ebb8e66505435a92111772200c75d8a3d15661a1c344941115fa37fc6e4805700b6235410682a3119e2e2c372825d04ae502c2608045044e08c47fe89750be62a5454180d7063e0e842e683850d46041c09b4ebb9d7617ac7b78733282a1ad49088bb90d0e1a2457e8dff1642256c32f859710ce50660c986b0a82f0e8418f84ed09d2497c50f936c941f1b2c5075411a82a1ad49088bb90d0e1a2406c94111b91505611787d923d1504e2a586e0a653484c18f844d23264ca29e5c29100e13dbe3cf8f6f2351484601c80370e293c5e35a94090bd62ee410791cf0dca2c8466e88d909822524a058f7d222623026a9ca19073640ba45fc2711586299c65988be92f72cbc90648bf9592354c55589f9145a26f445f86b3107a25ec96486870d121c8c43385cb0b9a2bf415485491e2d25ee16087d9111210dc21f8443153a2a3419084151616464c1d0817b1b664d8c9e548bf955627e451689bd10061ccc96486870d121c8c43382a924221f640428dc915fa25ec5c587a32816152445f521193f228b44de8ea90e2608bc908902914a1471e29685609aa72b2455589f9145a26f43998a7b1aa620f435d86bd239e4b243918b3110ce172c460840b238d473e20691ce9aa72aac4fc8a2d137a4b2474f86870d122cc4433840b1aa61f646e4853d28232e2ca054d539d521c4c117853c87c31ccc25d8d5307c1503e1568220a81b1c8c32c8d371d36474c43340d98d120362a05c00f0456138c38a540989861e7c37054078ae2501625284e292eb0e6c6ff89750f4a015c8e083130be538ce32c8e9f1662237446c892111820a2c7194f7b8fae3deaa00ca671a862a329ffc60104cd48c6274804091d7497c1c144e580de48c2138c8eb09ca449436187b104e21c1459393ff268933de0799046964f33dca0048eb89ca449459386c30f621c1447593ff1546500c33248eba24a13943d886c30e0a2c9c47593ff84322e9459793ae91d7449427287b10d861c144758de1164e1ccca0189ff27fe1e243c785331002259404754038856500610e8b2f17254ffe10087b10d8627fc7958dc10f121e3c3e5852d0a664b544008643165e19a4160829727864cfc0478665015a26c44f68a21153e2a1c53a8a61190e26fc1a182311682065c1b981c1229214f267bc2b90f621b0c67b9022a60f0874597887e9f6f0e2c9838f129a232a845838a90964f13943d8827091d7139489287bb04e223ac3618705043a2cbc5d28b930a5a408a475c4e5224a1eec36187051a2221dc7d182b9165d13963b38b2711d613949a286c32411)))) (q (q (ReplayFast.packedGroup 6 0xd6a738ce712681257e55790b5156518ce659876d0c65208e05a80e68c67208c56f827115962b4c35a8633154e257ca1e8e3387c240324afcaa7156a196489388668c6709c44118a7115be257c5658ad30d6a2b7439986331c662a14891941d0f2647e416e94250d221a54a1b4e3395962b4c35a873306421054a1d83e119ee50944c746338796257c138882315962b4c35a8add0e662ad41f08633150a0e6c7194633a35e18cc0ba817d25fe263a8d7c321082a3aac6c4844f0d22498a4afccb304e2208c5658ad30d6a2b7c4af8aa7258616c41f092d9150a3684321932b235e4bda96cc27110462b2c56986b50e6651041f092c312be4b641da85b10d6a19ac8d18427271a4bfc914544190464b0c4af8aa704e22b2c56986b50cca50f41f092d9a08e03ec6d992d8a87f183c8cd543d84e2208c33285b115962b4c35a87330cd60f8497f898f287303cc70d52c39046257c5538adf04e22ad432c92c2a58b368454252c390ce1db4893cab50e663cf45658ad30d6a50244e88a41080e33744a38863141a29c489392c509824a5c115c22b1d5230742b984e2a52f3df494b88b8980b137c60e495f904650e44118c05156a468c20b87af0522257c31b898e980b208c6028a8507962b7c1388add15a638cc1cd943c9c672b2c39986b528122a1450689d1148243043b68a712586083c26085c71c653016411827115960c8420a8c05287250ee56986b50e66468c1f09425052250ec1fd4c05904650e44118ab515be353c602543d8eda29c2602c76d04e2208c3998ad3159629c42f586430d6a50241968867079627445208f95030e36cc4af8643030e065c03885cd0aa21684602543b82fa263a602cc05131d4b6616e92d8a8732d1c578898ea86f498c4c782930c6d3f8e0ec8fe29a0f0b841fb463d8c72341c31e5435851a0fd2a19c66911fd3f567ea8842a8630ed410b8278a85f0ea4a16ca1f279150ae466894f280d50a637285490f49509e3d086e3054a2192a12c5b10a6a4bfc0ba866b0c7d4bee0f992faa8470c942269421a3f24072a0fc3350b9d271e9cf89c6a37719748dd4cf18ba6172c0718cf0905b1ebc416535d8d0e1a2479e89c719ba4d744445411852218dc4c953f18b62177a20ec41d042e0c841ac539f8f42101c43248238eda208a9cec86322a24f02995c5b123463c2c31c852d0cf2411a992d0c119b949463659250a5ff1b2c29a84b91aee3afa97bcaf100d626340468971130a0c3c0bf86b51086168431d4f038d9614d45014ebb9d3e4fc271dc65913bd354e194939d1c76005a5b6c9530a5a1e3a4afc6cb0a6a4d8c89c862492a70c8478180708c5721143158eb6905b10741818291042e0afa411c82d0f56208c4af8aa315b620b43c987af1b66199439189531561257e411882d0f5e36cc3d6895f2346254c6a9495f95b61e4c3918ab0905b32cc411882d262609c4416895f05ba3aea4afc823105a2a0456d8271158e2b3c35a8a6d147228144e488030e662ac45b68659281217ac4af51718b6e05f4194939d17e60ff434a8293002d257e74f8c65110e017459087d912be2bf42cb8b8da0821ab25b6c2dd0cfe199455185b71e8e2db495b8993117f0ca49ce482d90460b74416941d171a22fc55192f722e1340602e8b2112be2bf42cb8d00a2e3484c4458ef1086e2a4c18f83a11e2a45c40f681c90126472245fd41d064244349e592b70a661f9445f932a905b208c56d827105ba2b1c5678a6d0e662ac44168aa325fe31949925343863e0e841c053258bd61ad4a048a39140a27244e3888aa5ff208c5678271158e29b456d8ab10d6a17ac16e882d15461ccca048a39140a27243438689282a2bf479e8b20905b0c8420a92ff18522c2c1fa882d02f60a4c365936300314bfe33f85b71e8e2db495b882d16154ade227845123012db63f2859b09da121a416c17d1325208e138882d283a208c5b687930f561ebc6d98ac92346254c53d91511aa62a725b6c82304e220b4a0e8b6d0cd239fca0892fe96db0b741388823105a2db43328ebb1539483e8d1920e96db208c138882d15920b7456189f9145a26f4a0e92f71a6e3194445843727962a7474d8ef10cba2a344e38b6d052e08827a3c6cb0a6a4e7a411c82d0f8220b4a0e88230f5e36cc8d189530cca3d1c6a98a9e9e8f254c33291a30f261ad46a98a75224629826a9c17508323fc47a34953a34616c499380fb2649208e4118271105a507416e89531aa6199475d8a9e9aa72b444e089fd14620b745c68d37111610dc9e58a9f1e4a3a6c18f83a12426190c8b88f151e0e4b624a9c73304e2200c416941d10460b744a98a6f1aa6199475d8a609aa728544f089a51a6e3dbc6af8c6523420a5c993807092a71ccc1388803105a507441182dd12a6354a7bdce5714e9354e4018d531d764b74a0a86b524222ee47bd4ebba83a4d0c8064953a4261ad43998bb924225054632888b086e4f2c95b8a3d154a4d9c25e831f07422db44a991711e2a08040ee807116e22e1c75d52b79eb63dee2f58f6f18ca34dc8d04823905a50742d8867f0c02208c3d791a31e1619e42f148238e6609c4416941d1ef629a430086890d0e2b444e089fd146216c416e8823153e199479e8b8d1da2177c52980710c860e7c14b88630f3e266c7bc8cad111208041688b6d1e4e2a3a411c2dd0cfe) (ReplayFast.packedGroup 6 0x14cc67c4d8f94ea0e745254637852218da6acca35140229fc52a8aaf073a038466a88411faa174c100885d057e33941488aa096230b7c126462b88362cbc31594110d964fca4c2c2710c661dc401483c1009216dc3048d8f04e218cc30485b7130a2b3c3b88029078201246eb82dd1ab216dc7a3860915aa1f341e080490cd219b45978bc72822264c551811502b6057471781e917e6005c0f993d8930b09c431987710052375c5888a7d0c120f0402485b7130a363e3db8b0f0cde07ac0af815d01ee067c5f9914c930b16dc1e080490e660b747a389851ab321fc20d8bc7085e14b431f93711a92056a4c2c3c10c8619a43368b2f155a2f1c4c2811502b6057406980c103d217345f9883d108202949e781f304022a3c1c88fd49623182431980291622106c5e3842f00be19b429682dd0ac214042cc93ed108a3bca588cb1104e218cc3b880491ab21e4c6c7514d8b3e18fc31d8ccd229935666ac92fb90fe00a28d6c47b2359356658882710c661dc401483c10092375c3368b2f0f720c045dd8d59044e15e42cf82790afe265c3c6509fa13e07a497d52d98b6e27ac6ac84df0af2167c2be864120e246860be8090962309c431987710052375c1e08b1108362f1c02f866d0a5a0b742b0850f0b324fb4422887726e212145ae4b118c122c4435a83c100921ccc8d087b7161e07ac0af819f07c21c4426f851517e6167a8d0c73305ba21fc35a866d165e0c048f48711044e137c13c8515132e15e42cf857f0f192c4630487d90fae29fc50089c5146a1ad41e080490e662c4443f8793161e061c0f5815f01a603dc55786e304223ffc8d4868909864682588ca01146a190c3348b2f155e1ee416e8b110b6e3d1c08a801c9623056c0ae80d303ba174c35586b109861a24588502b8c1e177a7f6c66d10ed363e3e687331026163c6acc7330d6a1f341f08d58879b0f3467783b508563fb42158d8e879b18cc0148271079a1dc26ebc02904e218cc3b887331bad3fb61ac88491dd5375e21583cd19de21fc3c983b50b6e3bac1008fed0d661ad46eb8f47200312ec3744eeb88563bac1b04fed885633bc6c7c87f0f26363a775c42b10fe1edc58787b91dd603bc9b8853513453bae0ba8bcd12a533be1da842b0cd22cbc337821726990f361da842b009233bc43f8b0f01ea07ac1e64cef99de10ac3368b2f10de085c1809431279e4b4c1264ebb8b3e1452677d00118d100a613886330ee21ccc9728029148227445698acb15b22b7c35a879519de2a1458982111a363fb26c0ca03241d346e43283311b0133be56c8acb15be1e5456986b513a229041da8feb254608046428fed154e3cf46288d9110ca19741ff88d906b21cbc91484990989099e87a91a2805309c401486330ee2099c53d85b715922b1456187cd13f228b44de824f0e6627cc74f88872292222433f8689086e09d48168a8d07524cac9668f4684eb02147f289292789099e2db827100522b243198ac515861f3445b87710e66221c444867f0d1210dc68d8cef0c02099c9b784151b12390413a4cef958a1f34564888713f228b44de88b715564b2439188670f3a1e6c1ff935d04ea33bc54e4d1ba2920cb43e689f9145a26f4304911f1f0a2aac9648a8d0e46219c8168c87160e1e6c8e9819720562bf2677ce411b1100a631988b704e24b943b88ebb0e6633bc68d8029283642d43ca8a7d110e452496c88631d3e43043ea83a90cba3baa014d3b30d6a1f3485a8a5915061a1c344839d255627ac51e8a09049e222416780291b92234c5c5804709c6501c09c849b10860cd43724ebb84e218cc3b892e5116e33bc68d8ebb28360f0485a879514fa4b6697f86910d2a219444580a507fe10dc9c44ebb8c1216dc33f8f851d7627345048a3d15a22a0c54a87cd0d0e0e4418692ab046e08d48e089eb01b2137c9ff8ab29d7742d453e8a8f0d0e1a246c8865d0cbe4304816899a9a3729fc5668ad70e66346c56686b515ae28044e28a350b6e3dbc1f090c11d3e222c6328f791e8e10dc96c8aa09a3728044e28a350d0e1a247b790c11d7533be2db83b519de346ca0693412837319c56853418c021e546c886430bc6177c43280fb09aa132c1ff807126824e32a06cd1b18ce46ba88fc60924f6509426593409a371ccc51a89c514022b5c56686b51a3629547b78d37284e357c6328d009a372b3435a8a01138a28d41968f6f07c2503493d8aae99df1ccc68d911f19de4ece56887950d0e1a246c886a10cba197c40d881310ca0b1c150899a99df0ed419685b7049e1ccc35a87cd216a27345048a3d14b21a1c34483e11f7227ac5dd822719de2a5458393b3154a2acc300841d2346177a677c31f19dd4ece35a8c87046e40a46e4805717164ecc26084e2a23f28d44e28a0115ae2b3452a86b50d0e1a247b794271abe37fc4ad8cdd0b2e197c88f4d1b8cfe16dc30480491ce250948d786b50c1219fc2db941b07c227ac66d8d1aa8371ccc5668d5f2835509693d943f25324b1aa0dcacd0d6a2b5c50089c5146a049c3998f6f07c249ec4af94272835099e13384e907524cae50f93e6a5ff2b4443191511116190c54f8af1086e4b62014c437044e041c1b680291529465e4448843059e07e48cb52f7932e09e296cd17127cd33a61c88ce8a587197443151af959a2b0c5688aad261a3642893c1a5034e)) (q (ReplayFast.packedGroup 6 0xb743c685e5132e144413c50298fe2116c44f4f5588ce3bce04688bf8b7e22fa719c6c326c5375e8508405209d360659787c3221d34d62998d809a57117422d8ea12301340e3f8889a99e30e6c73d4cb1803225da5dcc62925950dae38a836b1085283e234889a931b1a4c0ea93f493170f0424a49858b6218ec97585e687d31b2c29a83e8909f01ac99343cd80521f8c45683cc8c67114c9e543cd8d262262138c5bd141d048600c801713bd03661ff841b06820c3c553402981b209c45658ad30d6a283452080290e660f3454281210f262c3c0c3866f0c6638cc55a46338d6a0f8418991608a0301241e0860925ad055e3e891e905862052090c02905ba140406c83cd150a18cc1388acb15ba00a43b88ab50242296c070839d02ae265442746378f2e18dc66e4157950a296c1ce8ab501c2019450689d11482190c3368b2f19aa174c5e3829702ae3df42618aa719ca3372090c3cd04e2036456e80290c661dc447181210782012416e92d510fe01b48e384850a1e472a427cd03264118de03283431efa1b7c2e7412195b22b4c3368b2f178e0a5c3158aa711c61ccc55a864305ba18dc980884f0b9a034c09049098fa2201c4848afc824316dc7a38121131d213e02485a11e8e182408d8d2b1eaa46b231bca85156a2cc45658a0d13a229044b383e10f2e18dc10486df19e118de542830f156a2b2c35a8fd48c570a4431b8b1d131d0f3606c827115962b4c35a80290c661dc439983cc8a0f036c42e42758f2e33c2082d371208d036606c82710c661dc40148ac715862b143e689f9145a26f41278733020a29442838a7b073a18ac42787930f6e2c3c3dc805f102a34d40c38985153a40cc746827508020a7c6db4985830e1e4c40a839d13f228b44de81752266475433f8a8d061a43cc8d2827505420a7c4df484f8e6609c43198771005203645628ac715861f34082850714f618ac528839d13f228b44de824f05ba265454e830f20663a34672914904ea10048068eb1155518ae5288a7b073a27e451689bd0c8619a43368b2f15562f1c14b87b901c2055c2e98a9d12d2452444489671ef1141e6778887085621fc587867f15e216dc31d81731345041606c82710c661dc40148ac3158a1f340248105161e07ac3dc88870cfe16dc3048d3312f64dba082c2710c661dc401480d9158a2b0c3e6810515862b143e688870cfe16dc9d78638820b0f04024866d165e2f1c3dc82dd0b6e18247a38977022a18dc0ae909f26dd036606c8acf0c662b544c28dd7150200a43998105161e19bc02f862b156216c43e685068c57061c3c986b5147228143158aa31e96169c1f0c6b507c118ae0ba85b717e618fc95b9140820b00a416e81050a0316c43349047132a4b54296937087c32dc442e86e0820b0414014899507c201b496a43e18b6e0b7401492fb178e14b48e3863f0a02143c9d14105930a036416e8acf0c662b543e68dd7005219bc082862b15462c1c54985b71e8e264c090c5b7064e04849fa862901a103663998dd707c229f44c28a530c662b3401480d913161e4c69a898d155a16c44278507910e19fc31d86010a0d213e01483e10c66036439982710ee2375c4c2898b14fa294c56687931a6a263455685b1161e1f2c30085e315c206ac0d28c0b20d218fc33f86950efa222c0528437109d26363dc8b0f073a2b344e089fd14620384032898d153e2cb40ba91330cfe3fc4547830d234a43cc7588d47054a40a2283cae10bc50f8639982710c661dc40148dd701b21e4c1278b0f030e32c41f087cd17722dc48d49037102625a44f582110b26017424d894f09c50f8631982710ee2093c0148dd7130a03643c98b0f030e32c435a873313160f848d4900d0f2629543718211073a28044e28a35161e061c42f8aaf0a0e130c42e83cb11ba4274498841099631ad43998a7f206228644d486e3102a3ee45dd829f18324dfa4c5c7b9165d036613886330ee2093c014898501b2375c53e8a53073a262c56689c113fa28c416e900d155a0384032898d132a2a7a4c6c39d061e3a348198ce522923ac46a382a51ff5262e529839d138227f451886430cd22cbc556829701c2335403285d31ffa3df426188d119ba011c0f1813c81b3036416e8985005216dc7a392d50a5a471c31f85010a1e17ec9ba80c28a0f28d44e28a0114fe29545578aa1073a038418788431faa0d042d285a70412084420188c110ba236432b85d282af0a4458e815684e715e42cf857f0f0d03660148b2f052e19b433486430d6a0b744c28dd704e218cc3b887330b6e3d1c5e3830104e6144428387cd02ae221c5dd82270f9a40dc4f586b524222ee4127857113162634100820904f20ea406c8cb115310366779903301b13bce543823701b126364f585710f9a40dc5dd86b524222ee45b886e50f2e126c2718949129e24fc2628b31117a08cc44481c51199262e2b88a750d1240cc583942b232d055e1808291008618dc15f898b131a08041ce81569ab321046a3450794fe2abc5988d5884e700a43368bc704e218cc3b88b2f05ba16dc7a386691bae261433781050a0e1a4431486270d2a167c9f688471d4e034400b85f5279e09cc28a4507805219b45e382710c661dc4597830105ba16dc7a3866f0cd2190c35a89851bae1ccc99180ad1ab218dc96c850704e617f483893cf023e) (q (ReplayFast.packedGroup 6 0x29aa37c2fd047e0a02a36c4cd1ebd341e68383fa86d3048c67c41259d4e04941b453e5844a4f92a35c0e1027951a62d28e170ba5519e28d85190aaa167aa32c519095e2dd2662c32508be3312a31c66f165e0cf446b5461807a00fc1c25451a8a23ada58dc8b51635517e91282b0a8bb335452d545b8a664bbc31f54598f261c8a9f9ccd70c7d4d5e18c88c092bf257c5564d8b8b7a14d46c593f327524d5c66c54578b3a20eaa2ac7bd1c893466035821d16cd263e68c898ea30f0c84886918706b6087407a807092a71ecc4a946318d861ec431894538e0a0b7437f54518c5e0fe212ec8cf19ba0114105825ca89f196ca26c1e30d554e2e7aa8cb122334e2c194817d22313d5604986990c4a3d521e3c6130ede0f1a312c5350c494e2e3fd8293011e1b2c883c5350f2142c66a793269b0322bc6c091069d431b2c8584d2ba7162a524afc95f1569340e4568d2b1d42381c96b8d029a5722b4695889c9eff1b0c7bf544ba6fa4bfaa24c8431a3e2d422b2c7a90ac9511e56f936b110d51161e2861310b53c8e36187a91e45510e59883e08ab315642cf54418f264542a1ec301043228faa1dc4d700e131862ce8c60a86f038c32d85cca82b3cec9908b211fae4e5e07185cca6431e641088b709a37009468d40bd8e7202f28bacc5122e94a26024932085630ac47254fef8ebe3fba76fc4291dbd485e1dd9288a327168c90b4f9b864e3e6a20fc41f232517ce39c85f29d373d6c74d46378f3218da0c4c575031134067ad8d00817b429c05e4fe7a06e3f9a6a9c17d1aa54c8630793969c6b429c71a4ebb80763aea988c5b726214ba61d0932082af1cd40ab49238142248a72dc44f1cb549260e792e8a0e316dc838402d803200b243accf924910ac643a82b0945f1a6c5174edf80d63b7a965c7371abd00be196802e84671af411950ef803243ba7d1d2cb1f454d6639c94149f6f3edc79552a381224d623bfc06f0efd469e0ec91a6a4d313b493452898b5e4a22855c74125453e3e34990aa9def091477b4ed99db23e3a738c8491ce1447e2d7911ea8630c04a184f478b7a3d1a95cc6bd257136c64228db0a7030c3c9c053f18b5e3b6a2edc6c10bb5424e2d89092a0070e6c8015193863e464a78dc2451e3540a64569028a5e719a49f8526587424bca44bc89724c93e1e1908f86a25b071c8964b2589562c92898c2bd226150ae5908cdd15fa08cc45c4a3f878228faa12c969098d08ce3e882330e25504e3e78afc9c671ea4719540d81623eea5b0cff70b6e11e45b083ad07720f0ca0686ed0c0e214c2fb88b509be4e249a286650f9a2a1c530823128231cf438b540d88f22fc64558bf0a7ff086c9f2c28304fe0bec1264b619c9a2d829ecc21b278d4f2e06b88b8a453086c8a78703099a48a29d9c20106c1427e075835a9d874ea49d94b61a796427c5b093d907160ee41e18d9d27ca19647618d9ca7cb2aac53b8e7b14c54f669e588ab27c92d865b093cba7964f6c9ec53e588f221529edc3b907864b6a761cec32729257e4af8aaaa7b311e45d853cb88f222d45f840ff8182067c07f53c594e23a2c52f4b51861621045a8835aa767307c3c74fed8abe155c41d4fa39f463fb481146ed8cca2a7a23cc4791fee1bb29d1c07b14f91bb623c876308f21bb42db93f50c0e17dc4558d26a7134f0c56c46ed88f21dbc376536f85ca09329b5cad70f9a2b7a9b1cac50f9a2b2a993c55f0f911bb6376932725b53f6e10e8fda9d7701040488ebaa6bb4dbc56553419c821232376c4790ec611e43b786eca6774eb465d46ed8b6e11e430385f709d239c49fa93ad0dd94cae9958aa6a13f22ac44e88990ff2427a658c01719614cae9f28aa0a64f1da423c5321863e497c9b652ff874e0c7c9ed884b127a1b2c9d652fba6d62a62715c5b10cd238aa7f6c7c51fd94bb61c68a80a15318e48548640a5b3116c450450781c6141a96bc45b08ba4602965cb2f10de4ade10e8704a397086c99d417f812a006c297817f0c8111e623c88e30051471e08f8cf8a35b2a245398cd51491238e45388e2a32f151ca09512594f61ad453e510f965e21cc862c217278d36562c4858509720242616c5892189121e2a8863a88f311e424380290ff61fe48928c2c99b7353c31d4c2d8b6e3d1c88793f48a0b0ab458e448788f2449428283cd090d141636191970a0a2612377c8470dde0d62243c5b7185a13b466d8486985b00a42db8d948a0b16c48cb904b1816141461651978cd6468c8038fdb055a1e22616cc2d26ed36567338d9527e945862998a02931b1164450447988f200a444c889d05d216dc4c693f516c6431467c4511839607540ae44798a2200a48b08478a1df005c8778976a2c31fec2db93f5259a3d1c887ce3f19f111e6288802908f2443a8a6c3b5263111e61e6851108f144ce1da835a967f14b459f44798ee200a439984791141443e450909f88b6117462a4ead8602123223cc45b08ba11e423b8019002e029451989770076007435a92ed2545365622d898d19f1144604a83cd00521fe42998511213e18f475687c9108a365231ec06d0abe18f284fc3cd0a2214cc01487f9012e1e1c3c68845052a36566a78b0c8a2314cc01487f9012e02543b885b1161a190433591a31b2a4bac18088a108b211dc239824d06b6427c15d82790a2214342f2509f8b62) (ReplayFast.packedGroup 6 0xebc024946e82f328648178a14823f0bf431a40fd8b6203f426c84d5023e1a4c34b832301e647fc23c869915da05fc0bc938682ff005c63b87f902fe468a576c69323411a666ab87c88d2f03f434986970996438434c8aed09b212ec06693ea9aaf0af415d8d728d2f132c047411f8d261a5c2d88edb0c0217e408f91a1002d11e688c847895db16c46be8e730d8e1fcc58692e315d9354e3a28a6a95db021c6a984fd0e612616564908114dd1a662d88aed19ed1a5e34b80cd01fa136434c84cb27ed1a5e34b90e08d33132c4c24697819a03f425d84d9099626148ff8697011e526234bc6990d2e44649c58e07014a4e6c62a49858d8e1fcc72140fd8b6203f4a1c86930c023d1c99146339592316456840fd8d2646842d880fd1db618048e385f888f32bb47aa801681fb16c423c860101f911e63498633234235f433486670b62183c4c28cf70b3e11e267bc0950a66355a4c2caed1eaa3aea23cc4790b62183c2f2851d028217e2319c6930b622bc431c852d293633dc319808d1309526e349902aa9331a6434b8c55209e42848779150934f08fc4d3549795a229f48a88a9e9d9f4e647678a46a92b2a04551915115b5524e126827aa923086413d4c938782324a815c5b120563952a1ac46528693aee00c8ebaa91b07847f254878a8e1504353543389d612e29deca7f0e8229ea9dcc7710096145a9c2c75b04f53bf67aa918082ff16c404b853302fe02443c68efd01e6307c9c2535595e24ee296cc6c31de539562d88e54a3431fec96c519ba77a0f72685c58f1a15439e456889ca1c3229c715430386060a0c15d88349ee32b24541912314dd35f63f98e730d8e468c8b08d7d08ba022273dcad70e822b22130c301091a098415f46f58dea0b726bec45b1ee134f645690e09a6b2294a194c1583d234f25e4c24122a92bb62d886970ff214cc69a86410d9646824e9c6c31f9d0efe3da86fe8657006c1958ee884cf18442d8919b01f20efc1338611077e2bb416e8858819b22ac4e980cd21ce22ac8328016819b033487388ab1eae1b0c365906513b225dc0488bc91136114c4b8860d1ae24d541c58ba7219239ec7424bc98d9602443b98041007636ac2d8860d28ce0b74062948693a71a5c60a40cd8b62212c87388ab13a6033483280170d2e2f224e9d0e70b62274c34b80910a5e35f46ab49d38b62212c87388ab20ca00644e95487a6aa03f2873c8ab0d32439a87cc7f721f1520612183b124d54d2ea4084b1290548e691c8cba9b5f1fdc3c845ef95423c9c548417f8c8218e40d1817e884b00b421285ef0d32119c7394b039156114c68b45ef805a1d5c21285ef0d2e2c0c88c801698b70efc62d4b03884a17bc34b802d2232006436392e68bdf4d2c2f7802d0e961b1c9a5802d084a521c58187f301112c0e212802d0ffa4bbc0488b031b5e33629a5c02d084a521c2df817d2695521e2328f708bdf109401686c725ce17bc6a98f71003117be3fe84f50e4d109601686c708490526360884509e2181ca3285fb10b205240254425884a1a542db802d084a1d5ca28948309ee17bc9b254518b0e162c39353e985be0b8c394527985221ebc3c448bf8e4a20d2212c02d0d8e22fc212927891c313d425c4425a5de23844258425012149e601686c7117e00b42288d531b031d5c0164d53a906021c5b18728982f341c6a948e18b7e238245fcc171b0222fc01687510d8e49e43f5872709ea024293ccd81005a1d4493c532d8aae20d2973c03f00821cb293cc8bf16c249e43f08db30112390c0ba92e717ad305e0168c17117e523499693e928a2521aa47c4ef21b92c0e27a8b02a8a31fd47c184f51c854fa6996802d182e4fa460b874b24f21ecc803942102ea360c424877d0c81305e15888b1182d4cb6a46945126595236363802ca65b2d1c0168af1007e0104721808f265a1cb2a45c8b1014d522600c9170a90f12dc78b90b09c13025c04a85bd1c1218e2a42ca7b061a2a32a28cb4715e202429f4d0b10eae49e645f8b61002a006402092791c852d665ac8f178cda47cc597866f161e0a44a284b5996b2212478b87b70a5a4fa443f4b59909625ec5ac87b910fd520e3968a370e4d022e3fa808aa90316142c08726a8ff4f6c52c4c6f865231baa3ec2bb044951ee3d486c3227151e654e8a9f154e2a8485a8aa4a8ef1b0c14890070f1d286e1868a1aa7b7294c52a90b514a14d6e89883fa9de71c0c15d86fc9a4f2a5c6958a8e96c33bcc312c093012a1892092c21d06bd00b62db802d0d262d84303935b0bf213b469388a3024a446467c4d8b88a62272092c0951ea900b60928b610d2a1a4433f85b71fee181c48f947727b62fac01688590e664b6c6c58ea119764dec26f93cd19e551de72683ad07720f0c9e69344a7cf2b643ca8aca9b17211c1918d8b27cd37c653e8a85150637c453d402d805a115450f93e71d421b2c6c5c5351b1642c4765947580da01ac3e4546185be4b061738790a3b326f44fc8a2d19d545c6020803d0bfd049648f8ff7178645c4a3a86950c0e51842db8ea7024a476475086cb0a6a3d1c36893a9064212ec4af87930e464b028b8c6070b6e17dc2fc84ed09d216dc99193ad22e2113c6a954758d2a1a448b8844f002d51ce5418a95061a2a0c54a8a5928e30e3c6a35461889a0c941d68a1f1d425182158c8b10562))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x144464d872509fe0c0a01fc0491b2e0c1c1e092a1147e22fc0f48071044a3a1c01f84eb099a145c414863d092e07540d58154905320a47c74e87878203a474348bf80da01bc2ce822509ae1efc45f85169b2f18240884b75908e212425c46f181d6268a25ac9d912ee00747638d90869b0f04024834c8223044402483c102b603ac91881111b2e12d402483c10222056c07580f913be1bc401f89d91722361432c8b750ece1db49984b75a7fe2dd26cbc5b90bf512d683d811100920f040ad80eb134612d42598d9700920f04088815b01d6268c64981e909ce006417d84b50962518413c507b80920f04088815b01d603e491489a3085641ec038821728624aec423830125a628fc3ad824d05ce0b7c86c507b8992146428a876d0b3230062ac855710fd12be43c855f0ced04468dc8119022a044483d876f21c21824914818102360124943928f18020b94a188071007a132429584e9095e12e2600ccf908da13b420a832107f60a44038803d09923002947c115251d4a1e22d8cf909da4a1c947c5b900794a1e34d85f6a4530f0407a91c783d62d72257c5b909d2046408d811120f61dbc8708609009212bc4c185150afa33e422d869ea37304543048049238e00f427485b90a2a46e42a686cb097146e630483c123722d740f5906ea3730f0407a813f2371471e08a83c1238e04fc0f5906f099200f28e3c60907822d7407a91b909924eb2870c0cd005141ee8708609209e41ea870c1110c120f0402480f5027e4eb487084e90a3143869d684c9242601c418090e0822318241e080490eb646840888cf909de41ec28d851901f24eb42bf84cd28ca2e12088c75b07820124304811103aa07a40468b5d09d603d428d85190aaa46e69098ead00e1468612082fb050145d699c84d71b9d456e4568bdca233325443350e7a3961d9c9ff50e1a16e0a04246837f049942de04b809305f60a04043848ca0f70f040248b5d0a3614640f5855520df484c9438070a09f0454274803c9d0f04440f48e869b470e741898da29f1f1b043a686fc9eab080476186b30dc92c5e0598197162d3bf62d18ac09d9310ac45888789ccf0f0c4d7802c9bb71dbc1de92289a0721742e74cf7819a2a6a637d3a1154530b636190070e0a08745d2855100e12e7e3348683153514162829250967f05042fe41b5836e06d41b84b23844e2e42586c6c321952bb63d78ec91065283e10e86fe9327006497a498b82d63eea4bdc74f2195238e5258a1b14e91fc610c8b668d27118c44e43498f360d2231ec1e9131504863f88a0e819b03340908693173e00b2090caed0d2604844bd88e30c7a46045918f8f251e14d44c9463d8b6e033404a907b0ff214cc5f98b0d19ee05cc6a7867d0c7a4112591c121167e340c09080cd1562238c56d865916452cfe090897b1546033455888e315b619642db86c309d24a549a74b2395aa3644563497b82422bb4349897b1bb63bf24bdc12115da1a4c63741218d2604845918c2d12f616dc0668e6717e62c343618cf702e62cfa733c69302422c8c6168899115a399c4bd85b7019a14cc5868d4f264e41125dbcab3155e36445554b2382421a4c6ed497b82421a4c299897b09da3e3a090c5b715da1a4c770904f024211ac0918bb709d24e4c1c1838907520922090c69315da16dc77088e31eaa048488c4ae98976174a090c69315da16dc77088e3019a3d54827812108ba439c73387cb216e2ba436186cd09be13a494a8b2320de190c870915b0e761c4438b883d0d761af401b85cb0b9a009c4b48f4d01ae2cc4523515b95a2368453e506f89d2456c0204b2395424f045258a9f14ea1cec5914ae98d8616dc34980cd136a28945598a9915122ab45748aaf149a0e5c7b98c8720de44669478f8f17c214d401e506f93e226d426f84e9252a1c4453b86bb080a427445c4121819a16dc471869319b22bb47708f55209e117487390b71e8e399c3e58ae7235e048483784df251e45c2870d39515ad41be8d787110c661c5c837883d0d6a1aec35e8037158a26f451692c914a23aec9e585cca16f16dc84cc1191fe941be54e8c59153d413e3498aed0b6e3b8473981d509e22eda817caa1153a2a949e08d909dc3005ca444edba0421e4275dcc51216e45d2090c9b5144a27c45598a9902422aac5578f3d036647a47dc8c510f2a30cc60c91511fce4dfa6abc7d11aad35ce118825a98df25ec8c0862508ce31bc6b94ddb8ff2376a59fcb3f0cf925ee3fc897b113131be5ac808d0f0231ba4bdc53325de4bc44bd886f05221e3273cca91072229fa703c16b07b935f607591ca8777086c1dd83589ae7119c4504d57846e47a26a9c243246534d6178881498ef2f2456a8d5315892f26770906f14d9260e00d84e921ad25ce35a8e78913f28cc0fe46999182260a34bc7b10dce1bd43824435891e12548fc9213057a069c21a40fd8eb62f22066c0fd0fc603341e686990cd6468c6d988ad0d2d1a6634c8693019a03f41e6941d0fc616c4586863b26aa46e48c080a512e650fc72088ad2032484c5ee889f21aa432421b845326920c5482749738b622c3406686990d2603f43f193551a6a31541e691b918ee2bc485088ad2032227c21b845312e6413ca20918e8d331a4c81480fc8d2f0c14419414f8926053c24746358b3620d223cc60f21310f363a983cc82ff) (ReplayFast.packedGroup 6 0x498c014867f0d0650c2014c019002e09f401489711c8e25dc1968f87082a120473b84b524c6268c62a8b4321aa0ed444592b5086e3c540f68491190622da014ce77230212d49318017003209f44d18c55168643542409061072e3a5c1da8961007624ec0188a33062a2c1c21e8ef10f963a648a98be70cfe37fc4b688751ee600a45e989928903365c13ece772302006400b90a104fa0e445a189da84fb428425a92630032005c280896d16864354240888d12e209f420b841b23f20ffc62a8a1b10ca277c3c991a30b6214b4907863f0cfe0fac44387cb0f1909f600c801721421404240896d04fa12d493188870cfe16dc770427d9cee460425a9263168643541868e990032005c280888d12e225b4879804112c200ec49d80311466246421b89b713260c1c3958cb3014a00a462a87d704fa3f0474f8dff0402277c19f840b19ba14e47b7901d1962211c3d48c62936f12d49318019002e26da48cc5b72259223618690f30032005c4b08031160e3a2c21e8ef119ca3c9c3e58e99187a19fc57e8875186e24640529089046a0a6e1ef8e2d05360a22240d0a1168643541868017003200ec67c8a3320c222341e083ff067e0d0410080d304f212040aa4b43896a498c00c8017179a4f22446c019002e2d7c4ec8b4320c20f04850850112da39dc25a9263007628cc4468dd7160e25c41fa8f17165e2e4c8b882249baf12d49318017003241841e090e7111b005c00c850112da12d493184371bae1a244468cb321ad375e21b84b524c60c346eb5153896a498c00c8017007628cc3eb87d3014a4a844c94dd786de0dc400c801712c200c4444888b187a1f2c33f8f4310ea02e4052870d10852d7e25a926316be2f3621b943896bf12d493190a10032005c4b0803127924354186911116be25c46eb8bcd160e10f41a080b122a53c5e18082ad04f12f3600c801712e2375c7164b5f8032005c9e490d5168641841e090a10a0225b425a92631cee00ec1fa901d052214e42968b5f0d861b1c01493e496bf006400b8d9b061a444474f8961127600c44ef8e3b0e46219c3c9840b0f0e416c3e58b5e968741841e0801700324284280896d096a498c42388490616456c9e48eaf168643540ba8bcd0032005c4ec8f1723bd456e25a9263086e456a8b8c75b21c1456e424912d8032005c445867f22e12d0e185884920c20f0400b8019214214044b684b524c64f2475790d5168631545e6ce9f22223b848308019002e01040188cf90cfe221c4458bf505a638ec2ea4b4387f221244238f17179a21fa280c4b524c6006400b80310c2a1a0c5f3869f110e10dc16993c921aa0c348888ef112e2140483083c11686276420d90e797b2435e4db801c96871a0c3248e9f0bab31144e786aa8a03006400b804119f23f1c4ef86010bf912d65198019002e0104a308cf9146600ac86a80cd1cee460400c8017008200ec873912d21ae456c6cb83c103d6140485080d302a2040c033839106860d042ea820107fe2d0c28c851504f21db42ac848b10f212d28adc849019a3d4400c801720c207b403681a50b5e45344ef8fc72141439e3848cf9019a3d4400c8017008200ec94490611706277c3228fc70b4642842e689a3076a034c62a90e722b212d41ff915aa51333e48f2c6091925435e67c8a33005607740668f510032005c0208cf921ae2e0c33f91e513bd140667c80171b2e4a242804b438032005c1ff8b431bae2764453833d10f12d0e4248b428e571d5439554818d8e390a7e0c019002e00ec519828104fa0e2c1da83a90782080485090d51f824182a30c1fd014939de3038e769d4f11641c34e778032005c75385b71ea251844ef8e770c8a16844558f491896418466a90a09cef006400b804119f217f433f891f003a39dc93154658c1a31025edc75d17b5518630185af1d4d51063c991a8a5d34ba44ed543b80d60a4486c54398032005c4458be70cfe50c64b685b722e14ad600b801912c224ec01889df1c76222c74b84431a6e1c8c4338c45256950762f2855b1c254ffe55a865915bd4fde18f914ea7d717d40eb9482a797037c2e648398bf620e408c869ea2071b048818f82a74321041ce83409f3712b427b82430e9e1b047cd92e6a737156c1af933d0bba19da9c5c0d301f2173455a53878b5e178a9a7c3b1117546fe2d984d30bce44c4382441d876a10724c7c3e9131d40660668a8b15761f8c80c507b9452033452040b38b46456443185cb0552065c2a48cdd11960174479894512fa02cc072833320f6210a059c00d016646fa998c00d0162464c83c856d0a414c9e54b80cd15154c8e5478ddf152d48e656f8683157d14fe30d861d1d3614fa786cf0d15bd02fe65d80bf24714bd67ba8a948a7f218c433853f031a474a978c68315154a1e8f9928707ed4b8e5508a9d13d62a7a960c643227535de9c6807084e309c46bb8f02a57721e443d87b91c45478e3cb91e2a52b0874038528f84862e42943c3291655310645a8c40a463192ca26522990261c442c990baa3732dc440a8c19053e09449bf51a1992a2afc3228ab2a0f743dc3d14a4389be290a763c6c70eb25202743c0cf25813916a1e943a844b0a0413f8301044922fe36088c3095a115c5b1482989ae401c7c7426180e20cf4722403f80920f048d08307254228fc51981e9007e0aec15682b904c2)) (q (ReplayFast.packedGroup 6 0x315636390f9161e10ac1da836106b60c84191899f24fa354c39681e704be31526a9c6c7002e4d2c8724cf98d82453a5fcc759012322c45fc408f81222cac2ae855f011e03cc2da85e69963497c927408f99620236046808e996302442d986c910952cae1da8f15242635da048c75b1655023e048808f002d2cae595884901e61b1c97384cb09d650cc640c7750e4d2cae363875b196243e4595917f190132c62da85b325cd32061da90f5267245343e487e121852cae1da90f51c46328442483231e022caa62ac1b103a212325e9c7e10d8e1eb441a854d0f0d2f360b7863e9757066c31b4b6384861d545194b5f9562193c55e47ed8fda1fac00b4b5994e629745a1c2311c492ce62778efa94671b1c5d549df910e2b7215ac491092a3ae415a49db95561d0455749d985560c224dbd371216618fa4d5c3a51f55268e8d1943e932708240058065067e065c7b14977819e1e424b8cd531f36090c2568b6303aa0e1427b939292db03344b687890f0e40840378fb292db03343d987b51f663b6a4b0c69d0d36019a082d1a3020924ee01a803706ae27a249ac88705a6222a496c75900f5227e3b38c62911b1b0c3d888770dfa156c640487588d6005a395c3b91781150e1d3835a837722c40dd44818522388a237c46f0df906ee210887b00620c84752806b035a26aa052c321084247ec8c540898c0613c43ab8b1900833c74a33403188422e6200ec8ab20ca32348758e76803310c443c4017803a498c00c80170082019c44f80a4803b120443a872b18aa019c0528019002e258449d803119f228cc363888d1112221c33f81c512da022422187e1003a27cc77081bb0b5e2bf44ef91cf06922c82240c067014a120444487cb126912063958c5509021f2c44380172142006421b92a321aa111422188751f0e0f2c03380a5005243240208961127600c451986c70fc21cb4585801d0e6640e42a1888f03762bf44968971081e2c843cd886492e3005c0c385b7030106ee00c80170d1606ea2a1c72b18aa12043e580292192019c0528a330032005c02088750d8e1cb439987e1003a40e41e58961127625dc8778d9110ca204c0cd85431f2924d6363808890eb00a48648019002e25c4a1c8437005e10f485092a313b51cae01490c90032005c4d190a10e56019c05286c7111a222444384370cfe2d6443a491986860cfc0cb82a9193122363e58481802e00640339481014908bea4385ca80cf019c931822f111a221a117c019002e08bc4ec848112e2106c033926312c200c43e68993116632cc3e08b991ea2277c7b68976911b19fc03392630032005c6e9943090eb374c7a844818052005c00c822f13b2268c850806700f6498a117c06724c600a48648e772302006400b822f12e22464974836b872a38e2117c22f0032005c24089df1cee460401490c90e7e019c931893b006222344458875072a08c49a483750ada20fc50b836b09364afa446c019002e33e4519896d1cee460403392630052432439f888d18ca006400b8231072a08bc5c5848113be24d438a89b70b4a138a4dbce77230200a4864873f0032005c4ef82310e2a24ec0188843142e126c71d85ca926b277c49d8031107a20fc35e86bb06e623040578e3b0b9922361178019002e12044ef8e77230200a4864873f00ce498c49d8031110a3aa443a8395046215b46a1883f0d760dcc46080af0cb2173243ac019002e33e4519896c845f006400b848113be39dc8c0802921921cfc033926312c224ec0188cf9146621d4850839b239e24641e5888d136e221c0e28935045e110c162871313b6095c41e92830416418446c866119a924d649a8dc9088e08c443549b780ce498c00c801710ea24644468961006233e451987d70fb23724222896d8d32276a48cd0a10052432400c80170e5521d603392630032005c4b0803110ea019c9318029219239dc8c0873f0032005c4b08031086e4a8c86a8231088611144358dc8911b019c9318019002e258401888759112222c61e87d90cfe3724346943090d731943eb85710e2d1cae01789708d3311349bc83888adb210441e873f1a8622149a4427d97d21992033c019002e03347a880670b4621aa033c019002e39dc8c0827d12ee1ad42b68c551086019c85088830052432449d803119f21cac8408c330d3231744ed46998d6a1cfc1ca82311a860c6418b85c7183a15cc24d86990fb91cae00c80171cee460413e89770d6a03347a8856d18aa210c01490c90bd61cfc4b0893b00620814395886b8902277a395c64f22ae50242e584c10dbe2c5c435456d8032005c13e89771cee460401490c90ada42841cd8067041e359c19f879307fe2ce22b6c019002e268a13ec019002e09f44ec89a30032005c24089df019a3d442d180290c8a172c25d827d13b21ec436184b50e0a14dc280c06f043d12d63d886c31e3109f673b91810052432400c80170902277c0668f510b46258449d803119f228cc327915722b2218c2e5819705521524590850112e212d413e90d504623c9c1e792a9232615b430e45018032005c24089df019a3d448ac9157032e193c43182a9127625842d185cb0a92337447e88d90e5e1b341e581bf093a131a25ac019002e25c467c8da118ba4282240c019002e010467c8b8284fb0e2c1ca8ea713b500ee1048d7b108500a600c8017096a) (ReplayFast.packedGroup 6 0x184c0888a07861a1ad41c687391f6104461e38a6a80c73d2403186d11589018e4588ad70222049c6218acd00c62a441868a351402271435a83c714d60e3439c820f067e102c20688431faa44244c98efc82230f143098d7115b229fc08880631522310c5668a0717822b5c3418ef126560c8420a8edf0c2a4e94a07909f082a45c43e48180a74b42bc9d24063878a184c621947f00c629fc1e39489863e046c49e547f878a35c2031c06318860f1c196861328fd5206774808ca8ff0f145e0811b175e4b6a089c11312794aee95d8423165a388c43b547180fe02043ed523b88a6124208ac1152475519e214848c829305249f0d10127c151867e38aaea8bf183400f545d8c06311a9f0d3e11709515642383229dc713dc7715451a8fe296aa23ca5919aa2aca434c86921931fe43fd80169c8716ec2dc88451122390a777cc8d002d3a4e8648ab497d717dc2fd81d71dde3a4c34f43b187622faa93eca9b1532292c7e38a7486470c7c191927d220950e600b811708ae472270ec1d71c3950c63418aa8a5f729942d18a629fdb4bec55a447d8ed211f277ecd7b11b111f63d5847c81a3034404648e3950e238c54c411d954e0c3c542403d823a00f2457d45d1509215677e8ab488fb22bc43b8879178e22bc42a847d1fd94f9617382d910654f86303875709e23e042c58f18a79322ac5d44421864210848ae83fb0182067c052539b913a117400b4d95811a005c78f84cd1b293bde18f8d850236388477b53938ebe51529c2c9c31dbe317a99ed0f114c53abe1c58f2b14ba0e745228a5d267a046c7d58a1f24422124757937989d2182457942ab864a12349bc82ab07e94de6192830905ae0fd299ec459089a29c403d8a6080631ec43618f690d2e00c2974c43300d61ec45c98f6924aa4cf2912c6ab291a1a9a764c04b222912be257887a977b22c42158eed1d923a943dc8bbc9c1f323464f8e0f002d3f869128fe0a22b0104a3385f70bfa025488a52e789a201c2237c113196e11bc04650fd877243f296fd1011b714afe191808ca56b1d7c3734c2d81ea0e941ad4031a73621fa009c0310f6231a45cc8013035e30b2077c0ef01194a8e3e38a0ea54303fc1ad5289a52a0d62941d1011bb949561908323174a12ac0464bdb8d862f6a920c491092e0b6c1844bbd835a2ef27f0c6c30f622e6443b81af00e20ae47f052258f6e21dc8fdcb5b0ab612d28edcd0706530ca404642fd9c6248640ea925504861d548aa91bd002e0bf4a3793850a0651f441a51d18d6a46e61bd8ad2a30318344e9517f90ca2b7a8adcb250b0a1e228a7c6c3111e3d7c19484d30119306e3f287e7002d2f76761870497574404690481f81c20e743cc881f0b9e306c4208baa903f03841ce80650dbe368c1a3819b21d9159e39a87cf0ace204a40ec6b50d7208ea1f0c8bd097e2c820e5c7a91b661eac3c987cb0fce1f943f0881d103e1dd43f180170396453c22b915b15922b445ee8a8315a22b240e584971ace29bc1f083c315b50f8621b8ac915a22a545418d6714de0f0452c8ce902121cdc5048a3d030e46a41f084bb156616bc3008ed097bb1ad454a8bdd14de1ce46a1517186420fea8adc7e30fc21eac3ba87e70fca005c8a784570396207c40e8793086e47445698a97092e0e2c8ad8aa7062a45c45ee8b4114e145c655391511509456e3f387e504d5453e3e5879322624b7c8a75153a342218a8a7c3ff10ca2b7c6e98abea25b1e242c2878e96af1fd45ab511d8f121e442a98536a20316ec2dc808ca1eb0ea45d750ef8bc6156c2f242c988be0b22875c611078a2162873c9bb1e06468c89d50e58326273a86bc3c5178143263228ac097970f0c5e54b0996124862859c73526421e648dc50a18d3a005a830d1f91162517a81cc41b2916392c45882b10f6e4892810c0f1011940768fc83f69f830c34a384c738d124f825a3caf1168e02322f6d44715a10e9e1d3821b063e24f463985ed1bdd32d63608cb50dfe15748c14f9fa44e12525ebd12703d916f62de8bd69f371f6421f88889f0f1aec7cf406788ba116c03345b58b6a16cc0464f638996144a78cc5fb27d617da78bc017048e334a775c6c10e9a3b6a770c2bb04413b6ea28948299f31d3c67c49778d8e1fcc4bb81fc9baf375c55b4c818d8e154c7d98c809d4f1a0c7784e3b90c62b7a3acc759076a2ec271ccacb0d062ada6a9cb7506b11f2622883f48de31fd4170c7f7002d09b6170826b88a2005a0e8c06d00d610a407a92a70f9106961da842b034a097c3db8b0f0f7207ac07a938f06c249941908323011a1bc4453886f036209ac24691db03a211b40c285351b5d09ae17d826d04d6354c0e781548de3125c24882fb04da09ac88e8d5284bf211c36486f11941069671c875b034a10ac04783b52202157c920836106b641bc423927d03521cb412f84969c730ed41918ca101de2c3a700ca5b072e2a5a0d2c75b034931562df85bd01192fe63228a8a933f2a441cb8a54834b21bc3638b0f18aa03bc0d2884b0b72267a0d2cb0f10de31540d280ef0d8e43e43d888b3114e2fe421583b50f262124190831f06a2267c93e8eeb1aa61c9c3e58d77091a0bb49ae8e011c72222468892f1087a20543a08aa29c732b6471c8adc9c031f2c700888715b238e63a088149c03357456e4dd78e822aea6bbc1d91c01))) (q (q (ReplayFast.packedGroup 6 0x263a315c0cd0c55355e0668de090db196443649b7a57e4cea449c363112525de3f98976930721244db469986c61a622dcc5b9130532de39a9320985b44049bd41138b62044a5eac31f1859287e830948a934716c44d149ab8e6a355a44ccdb506510b2619282c8864f0c7c4d540f397aa040a046c0f3011905c60b8808c82ef05dc04640e981d20232076c0ed011903ae075808c82fb05f404640c181820232081c3270119032e065808c815b02b4046401b8036040a0c0c01b0301061600d818488d70c7c177846b0d3a1a6c0438a1e88d70c7c177889908d6287e1c18a1f196e37ba235c46b010d226644c831f05de025404b84ed1b6249846ca8dad043609226beca650c9e298a44cc31f05de26ac08d8d8508d611a493f900b248e09246be808c8b7713b4225c6090bf90bbe2dd85b9109211649b641a7834e401c0e8c5af0c02136476841a78f521ec487c8adb15ae2b440788abf147a282480381870f661e4c3668ab30b4646842e585ed1106069c21b81d10fa21f3c493867f0d56521c0db893708962bf418a893f1f0e131a0e8c5a30e76172c51e8a09139a1b3440988150b260b140e886ab036e273c7f2915305e229ba0e8c815058a204c2c986850bc2372449f8b8b284a1aec91441a78f621ea456b8adb0e762acc07891a10cea2afc2d18a09139a401c0c387b30f2607440ee81a703d61aac52c94470cfe1a148a98a8314de226440a82f11fcd07463d880f1157e168c56d85cd01a61ea456b873b1412273480381870f661e4c0e88cd522a62a0c5379213036205848bb881505e20bbc7f38685244945de3d992130f6203c455f88990cfe41e244cc7cb15b6249c22c889908ee2a545a8934883a3168c2e680d314b218247ac8a9503a22a0c674830d020e4d246498a6e83a3074490983b716a24d24537515399aa173454180d326712bde0248af68bdb48e42f650f9813606725f8ca7900f62a6a4d7c06314a90676880910b17e206743b187b10f261b0c4d790f9111d442e3b185af23012fc63b18bf0a1f351b419450ad907a350a6ecc60d0bc906763b183b922ee06721d3cdd9290106763619283033a0ee4505419d874e0c7c3d887a9033a1ec4078879322a53fa63418ab89f2f184c52d43a78f6203c43d987a90f261b0c1dc93a7230646841d38863033b2b7c568936703393bf624b8efd092103c607886c3262e02346c9c4cd1e8d30c66cb8a4a92cb365c50a45bf95be06769b58888820b1b0c95f8d0481e31ed42df819d020a468c2d89007011a03c482642b592ca02320cec7b10b7e1e4c15a94950f261ec406685bf033a26be97792dc833b06743038971878626ba461cc43019a4c4a256d0f901150ad63d88793056a2a0c3918a76856b03343d887a9109a22dc0ce85bf0f6a401c3d986c3056a2a9455992dd061e42b461884ad118643e42c4802912e2296445f81e707523fa47584971875e25c2618caa515be4d9c54a839111123c9c3e5822724650ad63d885bf0f264e720cec0cd0f621ea42df87b5200e1ecc3c982b5033a30c40c387931b26525c7cb8a851506476c53a4f978e764e7456f8a09154a2acc9b590331d1a204c52c830f073a014c75884011fc9364e3c98d93155a1c8c5684d938f263e5c8858aa727fe364c542510b9f2e1cec42688b70f260f4c21b910b07824bbe391933ea2171e4c21a82ed22153e5e39d884d116e1e4c56f936b25ba205444482ed078210dc21a419d909a033445b91a318624bbc06692dd15a22b7c6338f970cfe10dc0ce9366a5df03349778aa7153e1f3439d8813110e1a8443152ef819a45445428a7d23b727944d48a191cbb319c343903318e530c697c8ad6856b0ad43d885bf0f2600b4a4a42b58f6216fc3da879323463974a4a419d98160ea40ce82b4982f3764046417382e602324a9c0ef06b504162d8853509a6041242ccfed111516fe2df8953084916fe42c85bf200e1e4c432817507fe1e4c60b81d919ae516c00b85b71862476a60bc3ff0f260fe41fb877d10924fca4a9d00702ea1ed460b485992a61ec43d485bf200e05d43da87b315ae2b6c42c8ab3182f16c48d1863f0a6a2db6194888e90b328240668adf1506273433f818716da305c54a8391234a4bbc3218657147a27341e5818710b20a9464c485995062a541c8830d28e60d0c0698858a5df0c3435586a7036a164c7f282a51f82273a60bc17523a92db633f817516da475454a4b6d9412033456f8187061a0e447588a590682469406988590c861aac35381b50b26273a2dfd00702ea16f419487b50f622d1ca3f808d226206b42df8c1692a7401c0ba87b512a61df45b686410b7a16fc0464b6da00e05d43d9910d0642341c75592ef002d254e361895316d94bbe19092ef111d51fe5a392ef0a6619040d1817d00e2148c04641258bba04948d153a5876e461a045c08b002d45ce07d91de814b06b4711866901e60ab40524a03885631a443c81ad161d170e41e88630b861b824bbc6c7140625da884c42b034a21e284fc847127911be237893c9f6303d49324f49843a098277ec2db24693b3607c926490b307ac8b94267820e0d5a089c0f70cd6178a088c61110b1018e6218613078a018c55d80cd005a16c4505826702222a449018bc125b60c946dc81131d9904460318abb188600b41e28a0b158a099c53f8acd0b62) (ReplayFast.packedGroup 6 0x133495f8d0500c2247c3688ab50d861d8c4db86fd27fe12ec42a85ca936f018448f86d10f261ec40788a2715bd018603089b723ae2b7a4dbc9b7150a01843068c4115b23b245698a7112162b2a457c44d2071018656589b7150a3b2455a802d10aa018456f8e9321ae22ba030c02d1582397c56c8ab5005a2154a22806114b54bfe194884a9d931d5c69c84f10c0e22d46218b531d91443630685b50d8e1d5c5a9910521fb212c2758328936f2b2c4db875721fa0ee45ca8adf19722b643ca90e7a7fe218a869c0f921a6179426a910c936f4bfc4db4c5b8aae14524dbca711596181c395891f15b20ee456987392846316c2db86b50e2a47a426f87cb0bf6439c4db52ff8c0e1cac56f891f15b22b4c5658a7104624bfaa11d42315bd4bfe54b92ff2847397c56052ff805a16c497f52e3931e3adc8d152b18cca14fa8e8cdb92689303e07c8c0ea1bb368429f50a98f66401c9098d8181de0f9262dcd81005925c629584b88b0b1e243c785850a6d230e1fa846108be005a309c613109a00b42128c5b12e2230a368c6d10a010ef61de88ba8a03282c1dc83c30096140284ac3ad21ba523c27593af02064f8c1c1803d002d04461d981109d9702341ad4c4d908e1b240468cba96e70f146264b6b920605a43104b4788ae2f5a15ac2b513072d1c3339422856b16c44c186692346199c5b582b502063b2c5b992fe9d97018c901909496d7033456c85b10a6a3c0c3e588870cfe42a45b5498380c6474477485351d96260c95851d18b620ad40668ad924064bfc9e14b47864a3a845a351a7a6d62b42705ccf3160e4b8a5a3c5b11b722d1c0be82c90c7e41a400b91a71c1536063638d051b020c8a66cc7e10f1109c606691d123721b341bd8ad315be170432c886707fe315466c8270a6ef13043724271876a31540ea806f00d6353c138906f018218ea0eacc55060e0ed442683cd24a252740ea883518364ddc320852d00e238fc07780d083ab31542c7859d0b361ac4038801703ba05cca3380ef03a95276915859d12a601c28dcc73723712d265a48d070c7618fc2c18016969305ec5a4540d9092177a8dfcefd06b1303e8df821d181e17941ad84d3257d46fe1ae91bf06c148a6409881b053e0b1c472457b81ce002ca06450189b21d8c306851d0a3215ec2804543863e150a0eac1d501a146fe42391bf257d39fe73f84319c4610c4a4e4e7f8b6a39fc19e80fb0866179c37d84d3245139fea508e7f174e1c141aa887ea94316d42f38e7f89b639faa4ec6731c460cf410e949d06be211c95f949f89a61c12a4ece23043a19cc19e85dd29372e9c38254998f322c4a9b0c64926c1164634086470b221a9aa4bd0090c12046477585f6a92b1994212853ea91b215c616471b8e3613dc93e53658d8e4d92a40c1ab07f1504e32a88d88fa31f44a094fe180263f82a3fca4f01c22aa2a39d3af1f554b06370886309764b02a37c64f0165502e276851a9ec713a47b151bd8e2a0b4438850a1874a434a699c0ed02b511e627484cb08f105fe304804902fe34cc88081e91f0a3c7400b464da5962df43268689230237fc32f895b2815193669b864d0d5d3a7634d90a08a07195474e42db848646f407987531c6248640ea80170fda0b6ca3780fd0a0620d2a36cb2b229a06b433e542b8d2a1a4400b53f3875e4fca08ad1010bf617dc08c81151db5505627b93d0a7ef1fb441a53f382362c2490c84f702054ebe22a8457002d23ae18f88eaa74f497c1934ba9860a01c23f4c8ad0fd22ea29cec43d13d14dee06381cf0301451e66e91e304221ba201dc03b0dc9319663287d7228d4db63a790e0a367038c1c8830d2366174a99dc2090dc94ce61c8830d22214c5e18683911cc52bb65198aed019d44be35a884318660cc4432496180ce258444e4c3186c614fc5518391072e47d46188a7497ef1b64897453f97ee2a1c29f860716a71d5c5a94bf78a7e1d5c98b836317ee14fc88ac60709e244544b8804aa6571b1c5c84bf78c0e2fda990c5b51f9d0ad636382b4a62f310c29f52f98d9202325fbc53f0ea22fda977c3c319713b1e0798ec6a4fb4afc4254f53968220fc6a1453fa5de3d4c016853f077249f229fce4d0a7d4bbe368853ea3b708045ed450189b215642cf85010e0d3d4e885853e9b3b4fdc8e58ba78d8a023229fcd9d0a7e18345d391ff154936766ce94650a7d367654f932b154a475c29fc01d0a7e2a1c54f83ad0c0e2f0442d91da8a7f00b454d801d154e367454c8a4b06c6191434185a3136228844f693cd08fa2a9469b8cd50a7d3676016801d15323d4c54f4ba79156312c5d38c411b39435e30990d69ea72a6c2d18a9d0d6a51149958aa511622ef47a98dc110851c3e41f870f06e549fe10490f9217d2c9e5938696a4c3465c79c52478206212a922c66925a948ce58793ae99ef1a1c3408cf7154d48a695f835ea3b74cac55248c7860e22b422c8c5d23b6231c0e49244a3b711641d4848ea307198c9e551819ede4b2c67551779cbe2a824e5c67f0bea272c4434dfd8d124104355496b8d1225aa45fc74f117e37f2059c0b322ad454e18980db068543e641e88411fa90f8680d86e30dc208241f050b3951a1d0454850618d924eb26f0c6011f9d36d6908942a8313259c0c44dad80b642ca6cac7352829159e35a8566962f008c58b498f819a)) (q (ReplayFast.packedGroup 6 0x447c2d78671063e499459a8b2b0bba505c9dc41df8c0216bc30c8ad3177e46f20cacadd15b21d04366813316261b8410084bb03f606542c7859303be0814542842b040e296c0f186ab0cfe09e4300825084f32b7456c8741026610ac1038a5b03c61aac33f81870d9a2ad406f85cd0b4209e49a6838b076a04dc9dc82c7820e409213cc4df09d213c495f8359076a0e8467942519ce20d641da804b0a2a14742788770840f0edc1b0835901f24e2c95f8f4710a9081625d820115ba29044e88a0d041e082453882050b82130428385cd166222f442a88d1008e081c52d8049053d081e0f18412840b29c4196818709761d045208a0d156a081430a85af0c0240342f28e230ce2034c180820714b641d40f19231073a1864342813d15a6011c0ab8e3c840f09e402484df197d0816560866925e640ac307867f289a296a0efc4bb0c86196c8068ab4832b061c56e8ad90e821b8425d81df0c860654325865b0d5e2b0455a867f25e608143028e54840b10ac8ef41df8e82204c40d82c700ae2c4c1008a4113a2283435886a703c6077c68a8a5b010a2bf449482f322460814542842b076e0d8407c938b1ffa2ad20fdcad915ba1d0458982010dc229044e88a0d03f6016c29c8547097e15047dc94870d62206c68a81b9058e273c6e4808512520bcc8918205073e094454288c125a62a5c18c810906e507ee56e8ad90e821b845898201026629044e88a0d03f6083c104821114e248a466e88d911a6011c1038ab510ba3df48894413873a04f214fc6090a2a147427890e0840f274452088d90e5e12ec3a085c1098a126c14f80d3040e296c13c860f0602388c2d785de84f30f040248a3f04f21d6c1138c1d15a5081e1ce8206853f16bc70d420793a2283409c813d020e07847f281570c322b4a0fdcad915ba1d0458982010dc204cc542842b03f6081c24c808d2539081e2e08a4113a2081c4a04299863e4b42103c42b04020a5c1068e2314e20ed48b9836083f704cc542842b15b22b743a08b1304021b8452089d1141a2ad426081fb05320a9414f8207041a206c5388593076a4f1c6428359152e2a9c1859163255a0f5a0fdc7410dc22ad42608a8508562c4c100885f148227445068cdd11b223745908931082623a442185a71efa07ec0f88a7124520ed49e38593190a2a5c55392a907ad23a64e88a0d0616285c1ac83a1152d12861008a41141a034c1b083b5076e29c492d8a5a82672b6456f81330f2a12849ff8e3a89432b7c56c81330f2a3a0c5608add0b622b7c3ca87410c02128437084bb1bea177a250c6010b621ad46c88ad30c86186480685e309964eb2099cacb215204cc361879318c6425426c8705113e16bc300900d1da219ec037821f036f16d4300927b201a1794768804b011a01c42748c5a82672b2c56f90a915b21e743cd879315ba29044e88a0d156a4ffc09981b711d23d643a6909515a62b0442a8bcd22ae1a142e5819711b22c8439787d109413d6655a86c30f261bf425d84cd0b964afc682885491d32b7456f8acb0f264ffc0db867f156a1b0c3ce879b148227445428bb1247236848e78a5b19ba23647e588fd12a21cbc3589117100e425444c84a10dfa172c2e984cd0b42034c0be93d101a106de36187330e8e1bf453884cd21962ec48808b6c82672b6456e90a9156a4ffc56f8acb0d861e743cd87931482274450686a70d56203c40381dd036e2a144748a5b289e489446c872f0942172c2e9884110aa04a409990a324122a5a250cacb097650947c784a109361c4456948e9a1524ffc56586c30f2622dc6cb83b711d212ec37e8705212a3bf41ff8bcc91d32ad42e585d30c12215406981591b264f420dbcab50d562b2c3618a4113a20cb491c91cf1eb22ec44748f410b9606dc2d08ce921ad3d664e88a412472296c8e788d90e5e131c2d285cd01a61aac47481dd1e8218247ac81b719d22a5a91cc0e10b9a473ca34515b889e4ea42969420a22f2ad456f8ac110aa455c34081bf0b9612742904fcb919606e47e550d79b722a5a854cacb21ae42a456f51039d56076a86bce3b09b24ffa854ce831582425436180f10df942563a690e0a07303c4a294f838d8a03aa786c6b9222d09d613a8b7e9d93210418890ed0b9538e646588d91206230424e81be9933083c3a3839b1932526415090f704b92f36786886715bd06be62a81af03562f3429a80d09b034f8c9eb8382996b064c0cb813c97ff03b42f24bb1a58a2a9a2a1c3b909f601842a18757005a2ef44af91a10ab217b45d88ac515762b342d186b528912ec66c88c671585156671c84ff0d0648e485a8ab88a870ee45d844ff8d062aea27dc4fb292a3b2427dc6c30ec613ec0ce86ff0dfa087426b84cd24aa484c6c0807089f71d8c1dc945517fe13fc88184eb09f642a47c744ff8ec651541dc8cb5043a2ffc2a18f8f212a13fc2ac87f51f05150e26b84cd242601c407785429d931b0c3b193e1136f1d8c0ce86c3136d0d4e361835301de401c37f49b78dfe27fc37e915b0f1d184e880884a8b0b1b0c37387b11d861bf459284d7099a025c60f858480c301843b1861311622232309c0610ec6247c36189b70dfe080437e84cd09ae1b445388adf1d922a144ff861314b60e645bb853f084a1612309c6d10ec61b0c37e84cd09ae184c2c24ec980c21b0c3b189b70dfa) (q (ReplayFast.packedGroup 6 0x19ac5b3821904f10cce0668541066619a428081328667033454286c10c861764597866f057e0cf42168ff71de64db419945d9819a2b7c099842521b9172600a80168a8303342a080610b9204cc9a28b2f0cde0cf4216862a8b93150413cc0cd1966018413c86c1268a164c6a7821f01e23f622c9d1a30cd63bcc20b8b6709a60ab40be832907f51506066874f0d82518c621837b026512fe3b290e0877b0afc19e8706866b03c406683bd150a11bc32186c328a6086459791a315be11c456e936d066a1bf2238c0cd084a2ec2237c06114e20e6c56e43bd871603341de8541043a086c597806114e204cc56e8395073e09e423884bf152e296c898834f0ab61bf4360846e8a834a4c1b0913128a50ef6066854115ba01841de85d90eb200b22a0c1ad019a21342a0821d04362cbc0388a710abe156c099839f04f2296c2a3cf830df915061c5854106b2211c81c4541909a44c4a2986c121c24a6438344bf819a484c238c38b06b60d8418f821b152e0e545384335819a0cb41ce839b2602296c53886f5109a03340bf8132857f156c25d8643019a19a455a8335108e1bcc20982bf1509104e811835f01a6174a15fc0cd0cd22ad425d86430ba60cd40668669156a034c07082bf14b50cd637a82b9965e1f1c066945328c64a8c15c83338c564d1215fcc55108e1b149e8860901a218a42fc42798e92438213ac3331a1d09466a78e0883bf05ec5a241c39d562d82082c75521c1037e2c986810d4d03660998ab50d8e037c2e685a1107a215406c8ddd164e2b2a06fc6c70e1204cc55a80df15963d9c7c784bb0b96215408286970c62141206fcab501ae037c56e839715b229044e88a0d0e82036441e883f0d7243dc80d85cb225643b44678913126626040e18e3705e22074023837306de4a9409484492552164c35841c3902a206c74c85930fbd00ee55a8add15b21d0409986430cae196c01d842b10fe1e4c0ca86b3107a1adc0e184a10b921ba20e1ce93156a173c25d85b71e8e49f201dcab50cb6195c56e8ad9148227445068a850386077c01d86b3107e1ad45fb8ad307164c041cd8a71040f1d6c12180f324d500ee56e8ad9156a2a1452089d1141a065401d881f14b5077e3a091470b9e20f499d8f7c83872a1455a865b0cae2b7456c87411482274450680e101b6172452d914721ee00ee0ef81950266217c56e803b15b103660ef8a97156a065456e8ad90266217c0e18a8526020c3489480e114b600ee01d80d883bf070c55a819515ba2b6452089d1141a2a140ef8a5b103e0e740708d0f2251077e01d83ab0c12337c9a281f315ee07a4880801715e6161c7c240d9956a2a143cb8a4113a2283454b9301061a18240ef89190dbe083c8d980d914e1077e5428a4113a22834332896701b30f0402489fb0c6d00ee0e18133032a1e4c56e81df0076036443f81e3a12e2f1a06cc6730b5e180408d90750bca132c9b9403b95b206540998f6103862a143cb87990f262b743a08a4113a2283454b9301061a078c56085af0c0235a410086df041e082453880d91c4621cc18082bf05222a9c421803b0b52247446c8163040b100c7dd40d990fe4e1c06980d883c719a42d88471248a0ffc26a8e9083bf2a1456c87990e8229044e88a0d156a077c372820904ea196c8f18f7d0b9e0cd442141df95b21d043cc81df156a1e4c36f81e3097631549b981fb8d9614d4a198d5683c72a1454b9301061a3f520efcab5150a29044e88a0d1d26215459894371d92210a0e1c13315b206543cc879315ba1d04215887910fe190c0ef8ab5038607ec0f1820510aa172c1038b511085081e52089d1141a0edc23b8a5b01862c2c06f80d7154e3c348764205885621fc32181fb152e2ad4215887f0cda2cbc33780d3020e08143728201279e457494e942b1a9216f2102c0d31482274450684bb1e8e4afc1ad914d07160edc538862b015a296c55380df062a43b4114837283c72b643c9842b10fe190c0fd8a97020e2ad43cc8a4113a228342e985cd1a1e12ec2d388551e8e19b495f93ad06b645341c583b714e20dcc52d8229026e078c87641fb956a499406985d30b9a12ec42a8f472759070e55a8793085621fc321887903860c7c1d0926501a617342d08855166a443c84f8d0483872ad43c9842b10fe190c3cb879915ba1d044e88a0d152e070c35386ab1022201c0fd8127289e0e5c912820514e20ed46778b5110aa428c09485cc840b08b412d82570262446a0fdcab51482274452d83b71b2e2d4453883951a8606d45698f41032217342d0900883872b743a086cd0cfe070c52d8d970c1217f426f84f119e5070e33f8a970f2610ac43f86430f2e1e6456e8127072e07ec5608c5519de29c410281c3038a40941ba823115a5081633f8a9715ba1d043668a41141a40945698cf3135615c4466896f0d1d07ee33f8ab515ba1d0452089d10b461a0434285cb0b9a130406f80d71b6a2b4c0f0d1012049077e0998ad9032a1e4c215887f15ba11c43388ac10b5e180488f8a5b03be19fc3428b191ce22b4c5958a71073e17e45208a0d020e078454b94170bed07864fb823106e60dd418a893683bf447c52d8793085611c45608ad910fe190c3cc8add0e821b3452089d1141a1a9c35592310b1e07848f1922511fa077c08381fb152e0e5c8518319062a05a4420861c83f7) (ReplayFast.packedGroup 6 0x14048a8879513e61014433875d0fbe2ad4017818f8ed6063c9c082cb03e2452c48e476b804a45443ca840510ce152c4f980dd061e232c46e86f3120624444908843042a0b2c05d876a8fbf1d7401291510f2a1014433854b13e6037418791cf1d76237447e88f512220b2c314834107360854005876b83e24efa314d1cf080a219c8a8830f0b8a036c421816b037a18a23aec4050a02219c32191510a961e4c4f980dd061e0cb46db834507160e6c1ce802303323abc46588dd11b2240c47989210af6171406d88430c5210dc0978a0d15824c041f481031c6245b4569412f887e11040978e068c534b8463d8629025d1d4620285930a02219c8a8854b13e60374187861522b219545af8ab5136a27c446588dd11b223cc490802f0dae36dc1a2839d0af51b5e20288670caa45442a580dd061e1b5c3a84759a0e64b82165c405061e0f649c082cb20e51d4637988428deb1d848c746378b424142280c637019a10144338ed50d86164c790885f234245443c98501019a1b0c42f91a1065a0e6c44f8eae8daf185c6bd81f127011a5e361889e8c6f033431b88ad019a18dc81a91510fc61e4c44d843725c20a143c486c715723234033468f8f1a0a146bc83d68c6f10148a887950d1d164e34b863722a2164c36b8dab1f861e5481a8ab68de70a9c48784be8d2f1a5c36bd0850b2718dc2c98405019a018437986f51cce2ad43a886d715951d46066806116c62a5c50d8f968deb033434b46f3819a00b434bc6370b262b2c34b86d7a7222b6234bd45f00c118de34b80cd0b2618dc6d0885f0c1a4ffa34bc63710be368430691a08d1f2ecc55d4637880a0c3c2c985dd00c235c41c5834101a6033442f88670c864e1c8d04631976605aa2eec3c31175164e2ee863123b61774318875d0b2610146db838b181118c620288670c8645442a587931d3e2ecc2ee88030b2603741878631156e26f445a8fdd054e2e241a2843d01a62a3482382dd175918c68a8840510ce152c74f8bb30bba164c06e90c10c6226e446e88cb116a24844798637041e517c53246378b8210141878db7068a15ec1c7839915161dac5324631880a219c3218593061e16c43188e11068918c68a88793080a219c32183e92182152c74f8bb301ba0c3c012820911ba232c49089031f7602b40b5807f08820a2497045dd8b260374202915110ce152c2ee86cd272243044d789c51766197c55d88dd11960ad44908903152238b421e838f25c22ddc84e90730c5301fc0b545dd8bba164c36888830b262b0c9b1807b24064c722eec593125a517403d4593a04e42140168883079645443c9859327222abc36387e1116a1d4457687888b271014433864322a21e4c74f865d136a00b406e830f065a0f2c555874b0d821bfc1008db7068a0e2c8e188b5155e27cc1f4933f119623cc76380ad01ce0e3c54445418d8e336206ed027144a150451c80dd0b262ddc1008b1b142a083c5ed8a2c81bb409c5128a350c52287451a9027144a150451c840522a21e4c3ca8a2d0d8603745bb820128a6177206ec38d071e285406e8a108c5310145d9915110ce28a43c987950c8616c451686c307d2491a2c9c8b50b26290403d876b003e2874308838f1421164e0628b1b14220e6450a4541880a0c3c2c980d306820e745088051009a01d403b804f00e615048ec83450412409c51289d51332454443387930dae190c42186291452185c6bd891d1f7518a61f480ec8b2710142c985dd976628a22ebc7951035164e8138a25080a16c44338643191115068138a25080a0c3c81a8a290b62454443387930c864134069834504021b0ca29450189b2477225fc6d720d911c624f9004885b195443340b3956a2b7c3278a4113a22834099880301650ef68809014857f2cc42e5943721d90ae61e1860d1ca509e626588570bc9070e774808c824b190c066827905722b7c15f812500c24d3c36180f121961bf42eb8470824b049415c80cd04f2190c09980cd15be070c5d8833590ce086c1ff93c68387033456f832510ce0ffc0e14125819a0ae456f8133057e09e4321886707fe049455a8335064a070ea3d8e3324c611840e14335a68a0c7c1d0835b01a610b43609214824b033415c8adf0c8603c443383ff057e09e48d18335268a0c7c0924335857e199c06682b9026609e42c991d50d8a05f215fc0cd057212fc3a5874902650ae613c80cd18aa0ae425f86c11a461d3c8e842b9857e4b645974279819a2a5c13c8ad3097e0cd456f8669165e19bc1de82b9005a087410c88470d8a2b745428a71061a4d249a2843702fa433225fc0cd21c212fc03043358d860cd2092c21d024a1c1a19ac33504f214042ee802d0a82468a2eec0cd0bb3217c0994541843240e2280c0cd10be01840994335819a09e45698a97066a190c50688030a022b742a08a851a32468c55a80f116f2514c37e8a71040212ec39f823104ae43c42e5887d107a21042e387130e2a4d241b985730382248a280c0cd00c214040164541865a03342a08ab50a02164c9a24541819a217c8138aa728f638cc00b845128562d82280d1a30cd61fc213cc6c1019a09e42a085011bb601822a0c2bf1f45140606686c102661d24078897b066713c48824279819a0ccc5428cb30e92150452d86c10c8609e455a80e1085b2b7c64885d284f30ccc3a486c12346))))) (q (q (q (ReplayFast.packedGroup 6 0x4160b783f1024a0fa40e5885f18aa041410b8ec30a5a484c250807101de05cc31d81b10cfe07749ff86aa820b217c0308133024a0fc462a916b02de0ed41f48061020a0c1c1bd827b0af6109c9e781f1049915ee1f8816f076a04941f481cb174a14b490984a10af60d82244c061026505be42f806102de04ca147c6b5215507c61d0925f17d24eb41b0416f83962a9c1ec816f0d8e0fc43f08789096e04940f8828f18aa005ca15935483e305bc36383f10fc21e2409283e90396033c0f8857b0fc21b1c95983e9257e31540b9863b01a217d439841f1a57e366a0b7c12507e2072c553806121c200a454281f102de16c4244852d26e2164a244c3e900e2484c42780fb253a1364110416f83e20fc409283e900c2072c5538029150a4afc870857b18aa164c296853300e2484c0b7926318360bfc0b9835b106612240d8459387d24afc35f8c1b174a1e34361829505ae503c65d883308fe4a720b7c071242605bc0f381b08af72ad41f881250396217c069857b0b424ffc2e6457b87d24dc429680ef00e107c603081cb154e2b4c0148a8521c20fc409283e910be0a5c0378305242607c455a8c550a0a15ec060863b0cfe50ac3f388350b1e4ffc353457b87e204941f481cb154e2b2c35a806115ba29c439f8029150a4a7499a8201152e1b9418a913d0b2514163618a0e83e316c41f4808d191104960f8837b0249075618f9190824b07548d182970cce0494565806103e2190c1f881cb154e2b4c870857b14e219942c98a97063e0e849698cbb0a0a02322c9c06115ba27445068a41062a08c49a4886310ce4aac712843908761e7c204857319d515ee18283d924260ed410b8299279e524a250d2bf165507560928acb00c22b740f891b91006190c1f881cb154e217c4e88a0d14822ad4431886717621e7c3d083ff08122c8466e894912ba353c92892bf09421b5426083cd252e12fc0ee837b15a608ac53881d51906225c1839251257e4cb4a3644bfa2be1aaa250c5cb0ba61694250895683e30494565864303e10fc60e58aa707b2072c1f88db3085212fc3c9885f21cd12fe0788acb00c22b748dc87af1b661e4c42f884f01f612ec37091a90dd21acc56982010fc20d7c94e90c30a6a12a4743873087e301842ec43d980522a120e5c06110be0f643c981cb10920ca429a88630c8618fc0ba8db30265072e1ec81cb108a1b2c3bc877b02fa4d6c31f41cb87b21e4c0e58293089e39bc1fa41cb87b2217c03081cb28421eb409941cb98aa0f643c9885f08a2498c29981cb0f220f8c1f88b490c8638ea0e5c3d900c2217c0e5813287b3217c030813307b2211c44c913928550f661ec885f27fe0184099886707fe077c60d83dd0f0e1e34365829302fa2fcc93143dd8a660f7489c801688df0ed464243d987b21b2c0be83dd131e424c8d191f90c550f76365817d108e1e1429691f907f50f661ec915b25c614b429991f903be005a1ecc3290a6a4b8a030c3d90c0e311c03043d98ede01821a2c5b115e218e495f852d165507c66c88ad8831f14d419440298b26140414e8add03e21014187846f068200a45388fa919e200940c780dd22a2416443341f19e7a093c014802501ba10141878bb322a2219c153854b11961bcc4818843068a0f6400581f123350d16202886700524b8463d81f10c2e0f6214ec40510ce197c8a8840510ce152c01482a7004a037418788cb11ba240c490807b049e1bcc4218345053a0f6400581f107ae0f74220816a87b300a48a882a7080a219c2a580dd004a237449088cb12060c3c7dd80bb02d601fc0de8758868b001403c80071766262a14ec02922a20a9c20288670a96009406e86d7282504be06385fe80530c3c20283450046063c06e915110ce152c0cc80290d9a3f7420288670cb20c3c202834522a20a741ee80b1171206f443381991b6e04bc1ce80e711da23f4318412f8b262ac425f91510f2639f4014c30f080a0d14433819922a2152c3c984bf004636dc280859301ba04bc2e280b50af6039c1ce838f0732281456e8ac7152629b48608b63159e00a41ec8b7d1ef100a646589031562190c0b0861702d62af40d983e920d200a49b981f28af7101443391510a96140406e830f11da23cc47e88cb21820a745c48acb07ba110430b816a825f0c3c202834510ce06648a8854b004636dc2c980dd108604bc1ce80d5140a2b1c87b9324825f0c3c4219151080a0d1443381990a9612fc0118db7031e14042c980dd065a15ec56389f915963f741cd9333053a2e247578b6307ba2b0c05886bd0d762314464890311e62484097915901cd15ee2028867033245442a5802301ba0c3c86090bf1196237448188f3124215ec7dd864f0c5112fe0c784051b6e164c56a839d14aa0c3c1a2885f10ce190c0699309059716d479f418f8b260374202830f22a2219c4f987930a961e543a885c1031e19541658db7068a008c46588dd11e624842bd839d07322b1c34b8a6c8597063c202850113e6219c8a8854b01ba195401288dd12420b2c30b8911061e0cb44218a13097d063e280832d14261dac3ae91510f2a101443389f3031d1dae1e5832d0b2614048a887930f2a1d44563869726251d4606e85930fbe27242808ab11d7623d447e91cf15ba1d44202886722a20c3c017876b068a171406d8629108604bc1ec47df8ea2) (ReplayFast.packedGroup 6 0x96c1188a1d044e093c09a83a1143205e401487a90d862884192844d1c3e1e1c93b838926e60a4c2988016826b0efc508807300ea013c03b804d00a202444cd80a1013a0abc51c873f052a03c451e825b0462287411390130402027c2318a210052286418f8381070a041c09a80d31e1d118e19291e6877f01cc03a804f00ee013402880911336028404e82af14721cfc14a80f1147a096c1188a1d044e0eac6c28cdf04ab28640148a20820b09540398075009e01dc02680510122266c1578a390e7e222421b80a1013a096c1188a1d044e0efc5129285142201cc03a804f00ee013402880911336028404e82af14721cfc12d8231143a089c04f8105027603840838a19063e0e221dfc07300ea013c03b804d00a202444cd80a1013a0abc51c873f04aa096c1188a1d110e19fc4448437044e220c127809f1f4a284409d810707120c9418f866514410a5612a807300ea013c03b804d00a202441df899a81e30a5450c842b00e601d40278077009a0144048899b014202741578a390e7e096c1188a1d063e404c100809f06b20d7c1d280d301e10fa618f842b25a10a560398075009e01dc02680510122266c1578a390e7e093c196901302f2080495a425594820fa451a8295147a22941578a3908c60e2c12a839b073e28645088c690856486c43c4463852a28f41f48a3514821f04512907b0c8a0abc51c807300ea013c03b804d00a202444cd873f0142027404f80a304b61aa4118867f1b76287214aca41055e28e414a8a1908c60e541cf8a1d1422046c62e4463852a2864520807300ea013c03b804d00a202444cd82af14721cfc050809d04b6089c1188d9f14390a561f48a35148201cc03a804f00ee0134028809113360abc51c873f014202741cd8029052a096c5108a1d044e118c1928389115a38746c543e987d228f483d84a98c9242921f4ca4100e601d40278077009a0144048899b055e28e439f80a10146229c1f48a1910320a543e5916714390fa61f48b3c89431b4427d43bfa0d628d2157c91f146a01cc03a804f00ee0134028809113361cf405080a310321f3400e8a40852b01cc03a804f00ee013402880911336028404e838d1ae5098e26585de84ab0e6c1ca8a19063e2872111ca290d062902082c09d013e0e7c09e40f1827a2842048c091147a03c4363810482df028405185d6820b3d6c852867f0c86192432c8a29144a16c4578927c81e3024451e80a100ee01d40398051009a028c0278223146a03c48ec87950e86206a078c10502de1b1c12a80f10dfe098c15790070e521064067425584aa03c61118a35020a05bc36380a1014603c437f87cb0f26205a078c10502de1b1c37f80f119021e4212ac16f0d8e098c12a872884c704140b786c704c50956363816f27d20414127824704aa0a447f882950fea1ddc51b870702ee05b497342958d8e1c9c14a900702e205b427a8016852b1c1c3c384a90a9e05f47d94255877e0a52111c105143201dc03a807300a201340278fdf23b2088c113820f0142027412a839b073228e4a228a10844705bc5194105849e041411143f18f521502082ca19049e27fc082816f0d8e3d7a082c2010df6024451e8541146a0fc451c86c7049e15ec0668105163a12842d884fa89434bfc250457b8d8e1e243c787f51649128603d8a2087e30e6c3a39012812305bc3638091145a1b9c3d8888d04021bf425d88b1116628e451a874707e228641cd901287e310aca018b931452190c21888e714490bce37394030b0902460b782f3147243ec8eb8ff701220f145128a2914323f1c50842f38d9a1b1c12782f307160e7c1ca839b1422287450c8fb1063e49942158b0f23be212c07c835918aa503c33b85510f1d0bce1798a350e861b3412780a10146206c0bc8793085621fc1f4c64321490bce0b788b304e31b1c3f087ab0f0e20c42a681f1978e34c20b7c2f304e207c41c5874d0d8e093c1cf83950736284450e8a190856499476f831f06b22c3c710940f02de072c38e90d884e328f4027805100e601d403b804d0e9a476413887950ea628d2179c757147107c6027805100e601d403b804d0e9a4764399824f02f2404c1798201143a0c7c3a98a3507d207c41af42f3809e0144039807500ee01343a691d90e66093c050809d02f2096c809822704020bcc3a98a3507e20fa41af43f18d8e0c8495f8a2109d607f45118a4087d30284051842b0bae28f21ecc4cb0bc90bce39990130e9a093c0bc804f00a201cc03a8077009a476417992bf01a6027404f813d142203e451282710f261b7c2e985cf0c86168c1f48a2885e7034c3999013013a1d341278179009e0144039807500ee01348ec86c7013e04f450880f9144a09c436f89070b9d09c639980a101461d4c40d8a3483e30d64069809d013e04f41db8a1083971b1c92c416f8d8e1c7c12280eb002e14c43c341259f320bca082c1cb07e204940b78105108a211c3618acb04e2018456e81f107d22a9c0148a851656023429693ab0bce12ec7aa4271948227440308add03962a9c0b7824f020a1b0c56586c715a607c455a80290d665024138886516e2170c20484071e1a4dfa138c1cb154e018456e81050d862b2c55a8029150a1b1c870884702de0fc442f879515b24ffc138867f28561a9c2c7922a820b072c553810507b107c68dc874115b1)) (q (ReplayFast.packedGroup 6 0x4148ec813d044e037450e80a313364aac3e581e71442378c7938a41086e38520f3c13d014603749b780a1146a09040f38a3c8483106c69841e7809e0144039807500ee013408291d902de04f411380a313364aac3e580dd049a024c04b8b11014228d450e81e707fe47e420c84151652219c3d68a19108a190c3c683dd061a2c945148e9122b228920f3c04f00a201cc03a8077009a04148ec813d044e028c4cd92ab0f96037435a8b11014228d41fc83f518ea211c424830b06521e4c3d68db30f5e1e4442184ab0cf2360c2e185e71449028e0508a35027a089c06e8a1d02de028c5108de31e4e290421b88ad1821028e0488a150eaa0c1c5e98c9b0fc21b1c09e824124f247e40388ee3249a0ca40b8845103ce38fc88140a1809e0144039807500ee013408291d90142028c2bd881b0f961e5451e8255146213d452085d7110a3d6a2ebc16f01ba287409e82271482378c51086c706de0c349418a1889eb04f40488a150482089c06e8a1d02de13d421b8f2708a6288227ac13d2016228212ac04f00a201cc03a8077009a04148ec857b0f9604f411380dd0e122eec520936f166d041609e80dd00ee01d40398051009a013c12a8a35020a13d44cd873b0d8640dc3e58b110f1113d60488a150d8204144bd8a1902de027404f8a2b144a155427a410584aa28d405080a30f26041451888170b271f2c1434555a20213c4a4b41058f26095451a80a10146041227ad46b1421095612a88ad1166290451e8d75144a16bc09e822701ba28740b7809f01463d6c33f868314521ac43218de31442302c27a817b0c721efc1ee42558f52095227ac175181509560488a15060e164c51e85550ec204f44a5918f27ca20ec51b84f52202095227ad42b1fc613d451442559952329c90991f904a915560488a150ec204f411380dd143a05bc3de8c3b27ca20ec2aa870704363d6c880824d143219fc392830d15f1164e0488a150ec21eec8688e0d178e21e209ec091142a04f49958a308af71d0481b42958b6a412a09ec0a1013e028c14a8a21027a28d439d88190f961f34520907b08a6226c45088a70cfe28f432486ac827b05bc0488a15013a027c0518345142215ec51e88b30f82289409e86b101c2190c6348a188af7024450a8345142205bc04e809f20a6027c05186af0d6219fc3248659145231f45124345860e15ea14ac091142a027c0518295147a164c51a876d0bae00a44568a1914821abc34186b10cfe28a43218659068a28922ebc091142a0c1c06e8a1d00ee01d40398051009a013c0148a19076a2e0413d91d904021cdc5b88793231e1f2c3f18b071481164e0488a150142028c39d80291432206c3c98795145a1d9c5864295852a164c1ff8bc7085e175a14ac8b3114e28d414a8a408baf024450a8b5b0bae28d43b6830718be515a2ebc0dd143a0c5405080a30e76206c81b87930f961f343478a408b27024450a80a10146164c52088a710f21e4c2eb81051469175e453876d060e312465280670925164e06e8a1d087a0f4c51a87c10b2628922e2c76704360d644238c97257d164e06e8a1d087a0a5451a831502de2c1c793870d1086168c8528a290cb232cc51e457b878228ea14ac0a101460a522a0c41522650a563e6873b1031088e0b88070820b1cec40d40dd812228541d48295143205bc04e809f020a28f406e8a21175e337c83b41058446041451a44a9823646145c18fa5055f161c9d74105813e028c08286af1c062902111c09f014622cc11185411421088e14a8a1902de027404f80a3027a1abc070867f144a36ec7158222852b024450a8d97012228540b7809d013e284414a8a1102de027403b807500e6014404f804d009e12a44cd8737027a04ec05782ae89530c7c0488a150746126e121924f0eb61b1c5b442af80e601d40278077009a01440488a15020e492c4cd832d06c627544cc810f178a23dc47d8227121a406c4a68c1d09c6003c24d82130dc90a565168719239505e61d187671b3905be14a8a3502de28f42bd88a714820abc082c10502f10efe10d83e882df0a5451a816f14320e4450e8105095205e483d416f812228540b7831f077d05be0488a15052a28d40b78a2d04360e2c1ac921302de28b44268091142a12a4514936d1d6905be3a0816e8af715ec2158a19073a0e445088593143915ee0488a150af60c0414a8a350142028c43c887b0f26157c03881ad10361d0439d8105145a28c450e9175072228622bdc38b0af628741c8839714322844215849703d63a922bdc38b0b2628441ce8a1908560c7c2478b47092d15062bd86ae82f305e481b4295852a28641ce8a11072228742a08a3d0b273d6c2bdc67f1b762904341900f1451150614a8a19072228741ce8a1107163d6c82f8a2519be19646d08a2089eb0ffc5d943bf943a0e5c6cb8a10852b024450a838b052a28441cb8a1d077e28f404f80a3214a190c324865914522894357867f06890efe1839265085622cc5ec849708ae499a157ca1d07220e5c50c8a11052b02444b241798f96024450a87cd14621b1c86d41358f16040a082c091142a1d0439d8a2d146203ce07988be81e3040c265940c81230abc51c80f1073e28441ca8a1d073628641c58091049e5222078c07300ea013c03b804d00a202444cd81050f96028404e82af14721cfc14a80f1147a) (ReplayFast.packedGroup 6 0xd450480370066264474189f5019a50ac506886310ca221c4458d370cba0ffc3e580fd13c20dd43a2825910fa27941008f9505324e72241d029002d04f695f8952806b001c00289fd006a28ac3d88034813f001c2d7800513fa1b043a68de0806b001c0908a05006a027c4f0839f07360e544ee89e51d9a27a204fc121140a00144fe8483013e277409e89e507224fcc4f4413da42e001a04fc121140a00144fe8397073a27a44f2842b013d00d64fc803513ca04f449d437593f204845028745207d04f60908a05006e00cc09e89e10e8a40f209ec0050a0227f201ac033006a04f44ee837501a604e21bac037006a49944f4837306ea0c2c18a84371942344c4f68ed7076a503a09ec42b000e00dc01a80f9258e4994185837313d1001e0908a050952277400389e1027a283400289fd006e00cc01a850113d20e5c714893b06e604e44f689e50616034c2a0450189e21d6c1d4928f24da2c22254c00513fa001c1e789e0800f048450280070e8e2804002837b13f90dde71082558fda48da003c13d141a0484502800513fa001c1ca839f073627a44ee89e51dee0c9c8fe89f4800f093c4f8800713d209544f2837713ba395c4f6813d00f628321bbc033006a419a12ac00713d200cc01b8259040227c400289fd006a0e841f48a0904aa27d477b89dd0272034c8b7836084ab0c7c4f88b3322b1001e019803704b204f450680351c520d5c1b989e5061608044f68415006600d41af90af000d04f600289fd09e204f41bb825513f21b043a6910484ab27c40908a0506ee278409e89e9072a12a44f28255019a27d42d18037006600d43a282590402172c2e683730dbe034c18a89ed22ba218c504413d806e0484502837713c200cc25489e5027a27c400289fd09ea27e43a2825904020c7c12a80cd13ea168c2e680d30a021d4c5008e5f1a262822280c005251a27f227ac4f10d820a1c3a687fd0e5a494ca41413d8242281422c813c89530ddc4f08121140a00144fe839b112624ea241c0050eb627f21eec8a722110f3e3ad84f10c1204521bbc005252227f212ac0cd0c8a27d2090c00513fa34e430383dd100600144fe80398eae310c5a99114800b00e4002812104aa27e439c8c0d13c1095601c80051f19048601c800524221ad47c689f880f3048474e4039940a001403c8a0d00721f8c12a403980f22834500873b000a00dc01a80390e2a1c5c41f87cb1c1e226c4f4843706ed095664680671135079e20a83211b16396c74e407980f2079c500416f93c2365c4ee407982de27a41e789dd072e09544f0873f00f1095624189f90f521b0c5bc8254879f05bc4f483cf07220e544f28d9713c10f3e25483cf13c112a601c80371c4a27e40b789e9006a0d5c61089e482df44040b7860915e613a42768103095227849d79184895305bc1e7838b28e5120e01c80371c4905be4ee816f13c20e7c1e7c73f000a00dc019803904b6079c60e871705da28044fc87cb0ac905be4ee816f04ab27941ce8037006600d401c8e2513f2079c09c8a0101c21b0c3d48dd513e105be01b803903ce28046108254827b0e7c1ca84f4800b013409e84a9000a15ec5028037006a264401c81e724221c5c50686b3107a20fc3e580cd114e27d450486491d06219c3c9879b0f0e147c310861b031a19fc8e9898d079e405a09ec4a9006e00e409e8a01095200144f28037006630844f0857f02de080410e84831efe133426b92bf00e2254c1c58258890700144f284a90072484c24187bd0b3a4e4c41a86b31a1105be00289e502de14022bfc75f1401140600289e50952140426684d7257e4b4c1ac89e9071601e2280c7030e0e211c36287bf01de0d7a254c00513ca15ec50287330e761cfc39b8a0113c227e410d83b50b8a05be90987bd1d6501f63628dee80f300dc01a9145242100263009086800f034c09c89dc800b15ec502816f141a001439d88ad14010016026816f141a03344fa88a7141219244568a0100fa00240038079000a26442808e8326c23a7c908879b2116232c41e8b6a853b35ac25484e9020505be2bd8a050afe0e444f4838b073a277466f89ed006e00e414e8a09116605bc500457f8af6281401b80391c4a15fc4fc8a011166282414e89ed12760c94880888e8aff15ec0f38a048af70f742de8a0d0af627e485a857e8b7b15ec4fc80cd114622a44fa8a091cbe28022bdc57b0136278401b8039116a28043e694108aff22c4504457b9156283227ac9dd064e27a21eec8b514010cde82b82191c4509c619b886681bb03747e742559c4a27e20f3c037007205be39d93dc827b30744fc4105908a03763628bfe81471d3436084f1170a144c2bf91011e31028618b9356813f0c7c121924f0746492c5b4906106b5027654c8aa522b22a6a03bc29102ee05b4295807080eb1eac23e88b316f62a0443c88b308fa01dc03a8ac680ef1b0c7f7407588fa106c5518803196601d44598f571562168c1878077108502463b6918e80ef22cc23e86b5159e1d4c1384075957611f455e407397c21a5406185bd1c7d01463308f38804301340108871008d013e0268021006633aa026c091142a01345e18a38809b013c028807300ea01dc026810523b2028439b8a3102de027404f910109e23d6c33f85f70bfe182483b40a1814228d40b7804f00a201cc03a8077009a))) (q (q (ReplayFast.packedGroup 6 0x33409985b7279a525c778902e829b03f442688b702660edc27884e9257e4f3420a8e5a81fb182401b8d97076e213421580fd019a16dc659825f03d607a41ba814d027e402487083d71ce216ec2fe8359002e137c50183d9049611ec245940f231a2ed42b243d78c1215fc020437588560d8465083d9257e503c7708b1c84bf18246cb83b706ea3284738825f0cde126a1bacd9701ea097c24d842b076e182473883591b2e03d41ec940f19660064437837484bf10ac1db942b09362c3c0558b2f0c4e0be498d848c81fb10ac88f8d9707ae365c88f80fd013e151c21586091b2e0edc4268ca106b2053409f8597012e13b42dd82471e3a15f42c585150df21dc412f87308b2f151c1db8ca1027e07a46cb911f01fa182434f85fd0aff13a4075456585d61f2c70545478a8e0edc6cb801910de126a2a3cd97223e03f421583b710fe027c650835901ea19dc03785570ab615442a3856527da15ee07586c5044115963048d97076e097c051940f0f1d151e30484ed0a2614540a085bb04421bbc8808ef901d5027e304884710920c8495f8e7109d220e200cc42b2482027c00c40fd88560edc07e454180b212fe0c984be895322b406683b7082a0c845e8845309523ae40f48181096f03ac1ad42d785ae2762254c4152475126e21591df17263b7a01dc64300762f3a1ebc8b313863b7c257435d800a24d469b85d485bb17347ce8aa8856f0a24112c3d707be06348444153882a113c1498bb48243298c3a38aae8157113c5da82d7091900de01b8a950156190c32492f5287e16c454540ab800a00dc54a89ad10ce0ffc055830b06424afc01a8a8709322a2420480330b462a2c30481211ce102ae1db8037152a365c52f92c715124bd40558a9106ba2a2c3918795044902ae002804d151226b4093880328de2a2c0668a97188a219c3918793109a0f3425b403788560edc01b8a8b0156328496380d319fa2a22055c0371b2e00d45458a890b460c84543842b076e049c32280ab152e03f645384af10f207ac9c2809e8157001454592f11d1a31143558935163e273a01bcd9714be21340668cb3152e2a443a38037108e212419092bf006a2a1c54480fd28aa13ac84a8152806f10ac24d40078c12001c1ca80371b2e0edc15b92c701560b7454584a9196621341ca80cd152e0f345448127152a4bd43918867188a1e4c25bc35b01a6174c25d85490a8e013400282a9100626b4546837b151e4d64326904121c912a606683b7109a126c45b91be89370edc650835901ea0f64a078b0f06eb2c7407542dd800e0e5401b92c715120edc32285a30b9a0d7454a80d3194102ae0038395006e0adc9638a89076e07ac0558a951942034c16e8a911f22317c65988811516190c67f42dd806e0edc003839501562a5465080d3056e4b1c54482dd19fa2a2a16ec007072a00dc15b83b701562a541ac8201194205340f481eb019a2a5c1ba82dd151e0f6454689eb148642021ecc33d260d0b761ba8d97076e097c7a482dc86eb365c1db884d21c2425412f82dda81e2c3c86c84b705c102ae0f481dd000e0e5401b82b7258e2a241db81271eea02ac548835d05ba2a2a1aecd5122ad0b760038395006e4b1c7ba83b71b2208961128a8c8157001402686ab0d6215a42c789ad109a200ca378a8b019a0f3454b86890e46219c8f882a90b2e256c4ae8dff16420b040cb90d50ba613b405542b7800e0e541ff842b084e2a5415b89a317662a2a15bc007072a10ac54a83ff25ea219a112c35b1b2603aa0fdc6c509d225c20b7cc29092100de0028007072a00d45448d97257e126419091f5061626b401b8f750066168c54586091ce23cf4090c0cd0cfe3a6c54b4037800e0e5401a8037151100d695f88490c1e00d201bc007072a2a546cb8037064247d495f8849108e17040908a9701fa5154275874d0ea6054e76f8b0f0c122fac16e81fa81fb01340028e8d257e1264190830b135a21345478f9b16fa23344a781530d6a03f4546875f21c24bc49e64153809a210c2d384e327a903f619086b505e62a3201bc7330e7e515454740078c12001a019c04d0cb2172c89f8f3d10c6219c2a482a91c2d001e002804d1b2e001c95f84990642298452f89a5024e00dc53180fd14e2033453292fb0c8a048453785cb006651bc79e8c510692385a090c0cd076e10ac45384af10f23edc0f593851df903f66cb832114c23bc433f8e70813f125c15b9240806f4afc424803581f20f62019c04d000a298c4d28a651afa3644a37400780660edc1ad80eb01a6365c01a8033000e0edc1ac940f1dc22c745318a6525f63e2a01acd970066001c53183b7109a0d641ad821d01a603d4075938f006a47d401b809f21c21bdc53292fb22ae1734537864318e1027e26686c5200e1bf201bc4cd0d8a1d342758cc30a26054c28b403587961b143d9852b1d8500ce0038d97085629bc1ff933c800f0edc30780f927f24b1c1ae921309aa17942f488450abe15447614005824228140198035000a27a41ca839702dd001601a803307160484502800513fa0c7c00389dd073e126c4f04007806a447c003403580660e2c0908a05000a27f44f2839b07220e744f089e913ba1d6c02480f304860892019c033013e27e401a8a09000a27f43ca837b140100ce0268007000a27f458c867f013e27e42788121140a) (ReplayFast.packedGroup 6 0x1474d4485800a01347a14011800a0042241c005118911b600288bc884f001446043d9800a22e21ebc005009a2bf21e6c005009a37221bac04d000a37fa182c005009a233217cc005009a236a042c005009a0212170c04d11950a7e02688dc80bb013402e4251809a23620fdc04d1641077e0268cdc832b01344eb4185800a013449b416f809a2c020a2ca6914ce42d45354133882a1f2207ed3b1154503667928ad2818f1db428940ab95a62b2c35a819480e701cc95e824680e71e442c1869f0126091a01bc0370cfe13c40668e9d0d3a438c3ff8eeb1a7a1b1c95e8073234236bc3c4851f0f26218c5db8c9d157d01ce01b86c70d3a001c30c8cc7133900de01b84f11ce607f4946875b23ed00de01b807301471d6c36384ac80e701cc0f0409d96ae0b82039c6c7006e13c42dc92bf24ae1cc41238097257a341488e403786f600dc27880930d8e2e14398875b048d00de00384f100e613c48808d770bfe1b1c58c80372426212c9a384c90a562dd201bc007109a1f2c0618b0b008200da01dc3b50b8900de099803b006d01064438dd325e22c1c54d4037952e036452d40078c12447c01b80071b2e03f4055804107fe484c20a8429084e14e404e86cd09ae028c06341418e7e2b32063c0052342219c55f89cd15662a945688cfd0b460c547c388430b96050435e80af1e9902761ff8127028a027418a80c709e20c541ff91a110ce2afc5598ac90b46210c786912b0d660a6c71d81fd0fe6033c594414586f64684433809d157e2acc5688ac9062a02ca0a0c86706e629bc1188ad0818f46848d78867157e2acc56480b38b463cda020c3b701660104274814480830edc05983612202010430485fb0282031c0a2d2bf06b1031e26485150a9a354a059d101008201bc6cb83b70442135c0fd809fa57e12da020d101015618240598041028a05bc04f81e90d3e15fc78e409f828a18242fd816f028a02ac059804101fa447c33a86091b2e0edc08c869f1e3a15f40a0851306c2027c038822103621334063409f876e0d84055806b05660ab49bd848d013e0fec83e416f828a02ac0598041223e18241db8e7107ae17f408c835b06b24e3c07a8141055a0aec10e82b326f6146424683fb199a4c6c2364145815602cc02080fd0c12213427484ed04be0edc34f85f503d207640ac8491091a03d45d488b680830edc0b78e9d0d3a116c0c281eb00e20be424788ad008213a42fa92bf286a060c07592bf01a1010630485fb028a01020c2ce9d08b61a6c3048d97076e124424688ad05f2167c03880f502b20d842fa8513044213341e6416f8c12053684c85b904bd02ce3048d97076e213405981eb03d201c40a6816f0bee077c276848282df07ac0388d97076e213434d8e9d05f2116c24788ad1122167c0b784f109d213f43b892bf030905be1db860902de17ec15d814527a22bec28a414d83d202ac07e86091b2e0edc426814d026622dc0ef867f0d3e222c276843702de0acc24741df8c1239c41eb84f109fa1dc40c2c6ef09c905360f480ab006e001c6cb83b7024e1d4c3af8305029a123c0c2869f002e0f5c22784df053d061630484ed07ae05bc15d8508829b0c1400380ab03d2182401b8d97076e049c412847b104205341eb869f0b0605bc156878c82df151c1b04153a6f617ea0a6c8210ebe1d4c26f84ed053e005c146824b05d502ce30483b707b202ac07e911f0c12365c2fb8675076e049c426867f01663a7434e845b092212340a9889105f2489c03880f5036249743b893a5030a0f32059c84d029a054c21b888b01662b020a9c491105e12320a6c84d026622dc0b740ab8c1203f40a981df24260dd424285b7006e001c1db83cd04a2005c055830b1ce217ec0a6810705fe123421b837081570edc0a981df2426182407e8375090a0f3412880170156447c243814d05fe12341748f03243a01c2243c485242616dc1db835b271e4bac66d42518c12447c3488e7104a24e3a242c1190d2a17f21bac609076e0f620efc15301fa213406686091b2e0edc03781df116e0534920841506ea0f6627483cd81d64f440ac437580da16dc2fe90711a92121a0efc06f0b6e18241db884d079a16741ba84150642077c05583d92856144c2ad938286eb365c2db884d079a0dd430484f113de4f442fd43758b3a21341e68609006e001c6cb83b706ea0564242904f0a25121626493d086eb167442683cd0b6e0334304812706ea0a7c26f85130a9e156c9b8437580de01b43df939309ae15ec383429f809a00148c68cf3053e0c545838ef1087a0a6c888857500163d0a14fca9f153a2d0c530429b809a001418a8b071de210f47459143222215d47a18085016e248414d415381fa21341ba856509d203ac27492bf076e4c640f484ed002e0bfc27492bf109a0f340a981eb0b6e18241db859d090a19fc2fc8145053e153c2ad9310890b0d6c06683ff090a20ec61d87930f96221c8bf4565879a054c2db86090aca167428d857f828a17ea2b2c1eb0b6e182488f867d0bf605146a493d11e2214622a3c13f0bf50f5e3048e710bfa04fc1ad415383d20f640a9942b07ad0f66190841509d213b400b817d1a0d0dd60a6837507af16dc30485f686eb053430485b709d2097e9e885f8829b50ac33f80cd01fa213445b911f006e0edc0a6825f082a0c8472d425f909a)) (q (ReplayFast.packedGroup 6 0x742f6860d04e61dbc6234273803a24645648ad715a21cd48d38a6f04e64b746a28983152909ce537801d12322b2456b8ad10e6a1ad48d382731a862a52088c3c709fe04443ab84ff0c224bf41d98919003a395c96d831f01f232ea27fca6f12322b2400e8adf152a13fc56882311eca22d45dd8ad689ff1d5c87544a18b5e136406e447b98821774250445da39624f216fc2df048d10868318490834306849bd432b81b6038c4124273805a16c4a25418f88ba18f20acc15909fd02962158f570642063c13989951c460a44902842108ee0294650427386423d5c3d88b0f0f6e3c5407d8b2b08ee4574a07918a831f16c433491df02ea433c0c7883883c707ec36b41598f9a3fa2089cf570b5e181445c91ff0226265420d8e230ce219a414881e3065203b49e883f508f611dc0ac41e38c0a16bc26584e90d96262c8478273119a2cfc28a41138c0a078c2d78aa1022613a41954113a3fe2a9c302811315361a0c9e8861918ce2a7a4c5c4f31ca10cae579832a83c70f2c089898b078201244b88b0f03c6263c365899181da4f440ad41e383c6477a4c7c67104e6263c847815b09964f424c7c0ed09d232fa4c5d1ff0cc925c607b893a822719a40899233259d25be58c84f10d2a3b6a4b2c42b034a21fa4a9c83f06220c4c372801104a5253626c81051ba9252e1cd8df8928321142f1493b8782471a126c24d16221f9c3c441c7838e073c0ae427f80920ebc49d8017047e09fc03884d50a3a155c2ef4117822e2bda49dc049075e02a426593df1a6509fe13f82b3050124de55f91a11b2124b600e801883cf0ee445581e6871b083c186838d067d06ee32f86f2803306ec55d801928ca2aa20ddc061178624b45f8806112322adc0dd8abf216a2ae45e18019221a2aa2498c6c7220a16d487e492d80c2246455b81bb157e42d455c801915520ee465c49238fa60f5a0ddc01923ae2aa200cc9230b822f0c0dd847d11620ee4215801918d206a425741bb80c2248c5e18bf1109a22c40dd492380c22afc48c8ab7123e2aec85a8ab91237181c01c491997863e3488588b5115613ea3b2c4b10ec9243e01d88ed84363ad490948c58d8223123b2c4f327d906ee55e948b1c96157c50f844f08a2005c2268793037629e43b28ab7178629946b3824715721b1c3fa8dc490f72dd4194484f86422dba184c8a710f621e47ab8b991d4a1ee456381a911da2a04487830908a6360c3bb889a86132b3c35a80cd157a2ac42d1830908b2213a184c0cd157a168c24884931232327c1d4830892332b3c35a8d3b1525243e45389099b8e345c22992d70b06161c4bb48ed819a2af44538f571562168c43d8ea5034606b45cc8ac703aa2f4483288ed159e1b1c88487f3120f371c47ad21f1e2d23b635a884e886706b4219835a8e3f0f3448a823887270e4c5a046eb819e1e3438f86ea91d33cb458c86190ea61fac9f548e597160f3246ec05d1289236e0819373127923662da89d29133226429048cda2421a7a465c10307110cde3b3903b03a20cf419b48c98d364fc2462c6c527be427a460d0070e0922fe18f90a0917b02342f148bb8b6a303a45cc86f276a2c3a454c6c71b71228e36494329133246c1eb426f89b2157c2ab826f20ad1d0e74c8742912f4a54969487588d221d2448c0fb174e4adc038488d84361d9c82b48818d862f7243ec4d90d86227c25a46bf83ae331a312c09707524ebc64542bd8b6a4132105c20b081626fa0d7c1af0b62189429a86cb0d7e468c1488eb7057a4482438cadd15964aac56941af82f606bc1948f0b08a243320d7c3290b6207640eb8bb90d7e05ec1fb90cd0a5a06bc038485da7320cfa42acc5502fa18fa427c0fd1085188e311861f0bae192c128483b9e5629b49768a92907316c45a444838906240a3b2ced90eca3f82418cc6b15591f1e3388e23178e1f1c43c482f9b1a2b0a412c3d903bd1bce1ba81de814329a485a8a66800b0014050404d809a1bca410c04d1fb90afe002804d057d207e0268f40903b00140268e38902f01340028c988ffb0014026946e8fe301348a347d1800a01343e847df800a013472e43e1809a00141f047bd800a01345f147af809a00148c047a7809a36b23c5c005009a207a3bcc04d23c51dc6002804d28851dae02689928ebb00149124759800a01346394751800a013458b4743809a00145cb4729800a01348764725809a0014681471d809a246238cc005009a353238ac04d1d751c360268d948df700147a646f9809a239237bc04d1f691bbe02687a684bb013412e46e9809a00144e34507809a001428346d7800a013448446a9809a3e52347c04d1a3519e600289228ceb00146804655809a0014667464d809a00149544163800a01340b14631800a43da315c005009a328a314c005009a2bfa313c04d000a412230bc04d23a517ce02691cc8bd300140268dcc8bc301340028f6c8bb300140268f2e8baf00146bd45d5800a013442e45bd809a00142f945b9800a178205ec04d000a02f21bcc04d06f1165e0268f7282cf001402681668aff00147fe457b800a3df22b2c04d1fad153e0268fae8a9b001480d4189809a00140c44547800a3f9a29ec005009a3fea28cc04d000a3ffa25ec005009a12f2284c04d000a3de2272c005009a416a264c005139d12de002804d0a7912b60028fe4890f) (q (ReplayFast.packedGroup 6 0x430410781df1b4618c485548dd91ba39ca428c1230bfd098e2da826310a120e62da82631071273e1828e6a83430a4c19288c303420ff22a1c9b9155251fc2e685a50ba6473c2a149c785d207644e1c58b002d266674590f3021205ba111c30d228501de149829100ee005c2938531044509ae227826a92db1e7c0fd49378d8e184a463c0ff1fe117161da85c48e2b3084532435597d2107c9bd8b0a866b034c0ea427f874209fc527868f066909fe1d0831f04fe0d6498292d307fe135443288670f26190c046949b0f262adc3ca852b241a2aea13fc27f03aa0ffc909886709aa437a13fc355011a132c13f821d036d09fe26585b5024e088415986cb131607261d0831f275e12345eb81c911d505e681983750e29027e04f8ab704fe05e44968abd14ca0e7c1ca8a8b066a0e2c42f89371576293c1bd9488866b293c16dc0f92669027e4968abd02f229941cf8a4f04fe0e2c04f83ff21e21a3c554409f84fe24b455e817914ca0e54545831f073e293c1c5835b17aa3e0c44b809f09a2522408d93a7064e49d48808ef90bfd05e613f81790daa2a2a0bcc27f05b62adc0bc885f23420cd216dc27f125a2af436682db1bae1b544b68a8a8dab24b44cc8abc85b705e442f91a110c61e5455d879f0f4224b40bc8aa9157a217c8d0827f071626e443383ff05b61b546cb8a4f072e2a2c5b188c715722b049658c651bfa26be08894190f5d0b6e2e585d301a64ecc4ab428f840240042f3417984fe24b41c58abd1b2e293c1cb8a8b063e05e455b828f1576231c56082db15721cdc4d78a9b082a11341fb89b79c8230aa16dc08f05b526be4968abd13723cf49cf8e8d16c62ae44d1c6b518ca1eba147c92d157a09fc6cb8a4f072e2a2c18f8b2b0a7205e455b85c11372200c1478a9b1bae1e546c8865f18a2219412883ff0e5e4f1c1008e34851f09fc1c58321051e293c30785b521a50a3e13f838b125a2af41cb8a8b1c8e32142268dfb156e08041478ab89333365c1cb8a4e84ff266453c41178c1e25c408b85af04fd045e0f48116933324b455e839d149e0e44545838b19be22ee0148a9a8d1f183c45d45c398320c5c1b74567a16a2b0435a892d157a0ffc4dc868f14f242ac10081570ace170c5278a2705322a2c1cb89931536165c18a8375087643a24c9c92d157a0a64545832108de2f441af8a65212227dc3e58b4c931f065c354468f8d6a24b455e873b0dc61ad4205868e91b31d9c46c49838d661ad455b8767264107be0f7871e92eb34345aa887492db24b455e87450e6e29945b18ab886631704198833b192a473c4dc88630b9a174c89485a50a92150a392ca8b00522a6c2e0872510c2395ca3f8d0f0685253635e84268e4b170488c44b795720c3425b865388163b7419f44b7925a2af4560830d22864ce48e785c113721c9411a894d07ae194c59884b6929b2df45604725937224b455e8ac1061a450c99c91cf06ae2df42e0837507ae0be40ef865311f6218c59885491c0a043236cc4c10db2001442145c3925a2af400383ff04020c7c8f741f5925a2af43a087950b8626e44a68a79081a0cec107830d0b9a1c940fa9162929b0a944968abd0e821e542e1836313720cb40038a4f230601440ef86a9062a210c36c863101ae173a498cab7019a2b2a0aac3c101d2055248cd1010bfd23763a686c10fe6028c393846712d922f63a686c1117316d46f048ab8e9a1b04278910102464dcc266934b097121364268ae5221231da428c5b50bbe178c26a902100e120e62da88bc8ec737f462287bc8c7b0a4c00b447b9bfa0d721e2c6b5183a46f438f40c58fc622b490f90651ddd00b623d8a95018a0f1454b80cd15162a340168e5f1b562a421e2c3c5152a11ee8eb802c878b0314016863d151e217ca328d2a818b00b4062860d08f5031601680c5078a012c3b1860d09b236ac6948fa10aae44ea016c02d078a2a2401c8a9511623f82016c63d151200e454a80c5005a2a2c5fc85a3177a46b23f7c2d707f118f631e8a8900722a544588d388c7b0f143ab8cb91eba0ee44558a73126218f21e2c2b9151200e45e58a94818b310c1e287ef116a031441c88510c222f045058d26907343ac1e247ef9eca0f161e28c23151200e45d144879a6e1a9c4318867090e151430b46638c1e25321f1c46708ca005c3f787ab16aa160c3c683e310f1000600680010a8519862a488208ca71984329864f136a07ea330c9b9155219840fd41f58cc619842e7834306822fdc0fa840b22960942417c4cd257d20963fd8e9c8edf0c348514769810a24a239ace8315a1006e00d93d08d2730dc0b4463d8a7e01ec030426d87ee09b41fd45d1804e008c2e845ed8a4206fa01cc01d0071150e46e84c6837b1a0c445893516fa18740de87bc816302c40c5816880c703843fe4039978600e448f80610b8200b4496868310be13ec2a18df10bda018c633882e8bdb217c2d1865919aa51422eec6c71aba1c9a01cc60706f600e22e2c5c51b9e135c90944ff819a26da044d3c911560eb43498463175e162c655401989fe006445a8d38803313fc3b48019172a2a0a00cc089005a00748d08ab30032168c27f8cd5288a296227fc089003a181c01c802d0bd90f1e0bb83f684e724d41eb4089a8ca0222088c57706ea25d2044c27325de09cc088804b01110ece26286e484e7) (ReplayFast.packedGroup 6 0x2f1c5ad84d711010b160268abf00262a6c33287670b090b0e472940682db229c3e380bd914e2e72026c01314f222ec4968abd002629e44dc804d02da2b0474f8b7d017a2adc8dd90c10f5e07ec344904112ba467a15ec4c90d6102f60268abb017a36f4554427f926a1d8a11fc16f06ad078e307826282db01346978aba817b004c53c809f0cb2013455d886310ce102c0628331013e1c240098a79096e1c92026c04d15520d244968abd002629e439d804d155207d442f91a1017a26e40f18a65144e473c0ef81fb025e05b4754857a83eb102c3ce886c83c724b455e801314f20134554885f234202f48e7873b1372289c1a489f31b2207ec0ef8543078204bc0b6857b19be321c545416d9086173435e86bb065504be3e786d6817b09d4433404d802629e405e812f0f961f34560804d06160c3454583a9134e361c805922e809b004c53c809f017a093c0978e9f137205b44338865067e190c32e8795009a2adc31b884282db004c53c89f31d3e1f3c4dc816d0f3621840f1416d802629e404f886302da190c55b86c30ece136415e8b4b0e0504be05e824f125a2af40098a790e7604bc06489f31d3e07d2064c595019107d64968abd0e76027c4dc82510df20b0c11982c50e2620fc35d836f084e2a2c05683251dd104be4968abd0e7620543c987950d2e2ada05ec12f044e0f2c53280bd15160c94226838903433ba49b9412f8796299405e8a8b064a24b455e85b5025e4aac4478ab6825f2a2c192844d0f961f34560922f025e28bc34d81a0825f113444d8baf08fe052a05ec92d157a004c53c809f0e7626e418682311216082c1b78373156e07043618185190e27dc35d93170c561e4c3cd8251084e02b405784d3169d01060848628806f110c6294033855224ac4ad8541081d004e01b8ab900262afc0208a8b137202f455d812f15360c540fa85a10b6a210c55486bb006507d64dc8013157e027c02080bd157604bc54d8c511e7a00dc55c81f5156e08fc3cd81fb11a21e4c3618a8b1fa22b044f2884b257e09fc8d08e6915360c5455d8ab90402086c532823104ae09641b988111a96011213fd2bf0d8600dc4f28ab900262afc04f80411516134c7ed88810e0a14c4295820106960d441a7821b00ce01c42f38a65035208c474a8256847f1b0c4318a270c8616d41d392bf09a6179c1a880fb118107d63ca886502db159c676412f806e2ae40098abf00822a2c20a91011bd62adc35a90b5186604bc560820113262aa2097c09f0f2a30cc0fa886c817b00dc55c8041151603145608e9716fa09fc54d8321082a02f460d87c90f024a0a05ed101018a2b040098abf00822a2c74b803715722df413f8a9b02da105440189e5017a1b0c365812f05ba0a44191808d1552468411f886686471054190835f20fe0d6a16ed1710f1a05c46d9412f8d961e142c18581025e45c20b6c26b109e2c2c14980771ea205dc0b686cb1d7d09fe01b8ab900262afc4968abd00822a2c4dc8f3d06d6275c38a423f925a2af439182a9064226e46ee888f0d662adca0492cb135d00de01b815986f62aea01bc70900262afc0208a8b065a26e40ac8aa9234200dc560872313aa0d246c8886715362adc30b8321111e065c2d085cc806f24b455e8041006d05664968abd008200dc2da86c70e12004c55f804115162b044ea80bd9bba2a6a020c013157e010405e8abb047e09fc1218158847f004c0208893158202f455d8abf229226e455491a11bfa05e416e40bd86f601060098abf06c626e44ee80411582406422c8c5d064e0d540918a4f1536432479e8c51131a19fc74e82c1047e1d7413f91a080832ae405e8041157502f61b189dd1572004c55f80bd086e113422a8a9b13b22adc6108248817b004c55f8ab916fa0d8c4ee892d157a26e4193835515363cf474689d7156e308413f82491552025c16c916f039101060098abf13721f7c1e98a9b086e0d52009c9e11576004c5608041063e05641139101111e332c55b8bbb157101060098041017a2a2c56086c70daa13c451182dda202323c54d40bd80262a2c02086c71582184c4968abd14ca0e54880832106461c6c5118a9a80832a2c0098ac113c22aec215892d157a26e455c89e50f9a0104532839504624aac55b8f531726350c64387170886190c218883d094e1c3c5548c670b9a0de4057846c8083278455d801315822ae43e680bd156e391c02040bd817a034c1da89e11576004c5608ab90f9a2794545842b125a2af44dc86b5008202941908c85155208045dd86e30f2631c40038643149e0b744b58c650be502f61da89e11576004c5608ab90f9a10ac1ad83210081004e21589e1125a2af48ff8b3d114e2aa4257864300262dec4268187035a2adc3c9926516fe2a2c26184c107ba2ae45b886b50402458c1b080bd203d0f7645386c70fe6438c1ee890693cb2ae44968abd13ca1cec55d49e5925a2af455c87370e7e1c5638a8ab693bb2a2c6cf8ac1268610dc1d084631536056455d93af063e49dc1c289dd1572278455f89d9156e1b0c8809373099a262a4f0c42b1a6105661d08d9f15824d0c9d78437063e49dc4018889111605644eec4f903950a76527829d14c9052e0a5922f05263a724ecc92d157a26e444586890d0e3cf44ebd39f0f5d275618a843d013e26e477886890d0e450c3ac865493a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c769855f069d0fce8eb84cf13762bec03888b5162a209c429426387fa0a441f9860d04c50fce1f783fd0522388c00c83f31b520fda1f9c3fd0b6a3ba41488171018201c41f9855b1bb10fce4ce8ee90182119a0d7c293052206bc90791a3002e160c834885507e63a821fec3ef09560ff4423910706510ff6774817d07f912ae1f784b309563ba406083fc895713e425983ef0b6a211c19083290f2212ac2ef861110ae2b84a4044f987de360c27c8541161e19ea2a0d1f918e912ce70984b309f3157c2a8878c89670fbc7098d8323ae19ea233c60d12810fbe25983ef1dd205f42da81710182475c70984b70cf5119623384651ced12ce27c91d7003209ac25980131dd21b2c29883ed23d61e3a27cc45300c212cc8eb85b5086e2db497f86c728ca156444544b78c065072259c5b104d6516c2998667234619048fc8291138e0fec4239160895f0c948b44089875a2ebc04481a1864a0682044c089115e0eb400c80390292393448f895e819712cc39080cb0711129e365877b02e20fea1d8c6cb11b505263ab83b10291121629f8aa28903018456e445d9c46098a22dc2011ed110fe107912312960cfc0cb8778881f0c7c49e43e383f646c21eecd37170e077a1bcd1f125850cc61d2831f20462f54944429b987a0c5414d800b09090a763608f8327be0e9422e4273907a44d2134c4ed002d004600888de84cb1b14a4f409fa57621bc04f415990fe027e2408c74813b1f8c45283e3113501ce1898426809b1a24a3888868027004c53c8073157e013455c809d00522a6c6f2809f02b105de1078cac813f01cc55f8f4f009a2ae404f8ac10d1201cc55f801314f224b455e89f322923a7c0148a9b137207ec1eb902d1516026472b8a65149e1d1c5b289d30d422adc45e8542813f01cc55f801314f224b455e809f009a2ae44f98e9f158200a454d89b9110e24d40bb8e97208237f45458b870d5e468404c82511016203453288d3122a22f47d38ab713a601120bbc073157e2b0449a801314f227cc74f89b902ee12b40fd865d0d4d05de560914904e502760bb8331013905de0bb867f009a34b455c4177813a07640d980950cfe24b40398abf013e013455c801314f22af44dc8ab704ca00a454d829d041e1b1c1bc8ac12376222c65690c11d3e221c134829f0f961f4c494893905ea111c12b89bf044e0ffc939817686f31a7404e429d813a299414e83318d3a2b0214ec01314f201cc55f802915362adc04e81d9012a19fc0268ab9110e09a43e587d315760c1c3aa8bd31dc647e40bb4265925a013455c8abd06f6375a04ec67f013a2b0434f856304ca2adc134c04d157224b40398abf157a004c53c89b91116221c1698029218246ec74f8a9b053e07ec4c383d71d2e2a2c04c8e5714ca293c4e987da84cb027434f858b009a2ae404b8f1e813b013455c8e9d0ffe0a1c0398abf002629e4014804d15723a743ff845b00e62a6c3f4889b1c861b1c149801525fe36bca3a81810aa64cba039c04d157202741bc8ac1002609945f886c704d21a7c27c858b19a64b7c0394269809a2ae40098265125a02741bc8ac117e2106c22881d3039a075c755912113c621241989009079109960268ab9013a0de4560829d125a2af40098a7904d21f2c363850115160c341c88ef11536106c11f83dd012a0734132817687bb01340518ab884d3013455c809d06f22b0414e888684cb13dc3988ee304d209921bcd0e31d390d56256881f0d5d02760268ab905862b0414e835515163bc404e8a9a86ab013455c801305860d5433281cf15350cc6248848d11660b5a14ec67f053a013455c801314f224b455e839107360e745458a65149e090c08d9285220249d42ff429d809a2ae433f82c300260cc454583550cca0a7454d4355809a140455c4331802629e40268ab90cfe0b0c56086870d120c341988a9b00f610f46f18e8b2286093c1eb83cd186e24540fbc1f704490cc633f809c8587229c6e3429d809a2ae433f809d1516073e1928936813b106c0268ab9125a2af40098a79061a0e4411f809d09f213dc0bb409da2020e4436385ff020e0d5c11387310e5a02740e783f707f21e0c966887a82ef0ca41fb83f502ee0a4c7a8423f8d8e10dc135880516ad013616183551576013455f829d0836004c53c8331158244046338ac1155224b455e8abb0e1226e433f86890d0e0de455b8b9316da1b0c3d8864309321d946dc8b310bfe2a2c0838391047d0de633f87cd155224b455e873b13d6137c2fb85ff0c12041c527947f073a04dc35186a51a1e44a44094355809a2afc120829c869f15443c342c3809a2afc2da829d0f822aec8ff8ac10f9a24b455e873b002629e430083d3110e071434382c3061a110c1e68b8b058a08c453289830e220d2ea038842858b1c4c38b86bb09c50b0e1e58a8b0f7a36e41678e6c853b24b455e829d15520b1455b86b50e6e2a6c0268abf002629e41988ac10cca3d2c7cd8e8d16fa0b0c2d283051576253c45987ab09c634240484331914e323483289608587319c7cd8e8d16fa0b0c4f5429d858a2adc35a892d157a1cdc0098a7915360c3c0268abf0b6a47fc3e08ac1157600bc3e68601053a35a41e988872556082421e843f08821a1c38f429d802629e44968abd07220e6c1ce829d15150b160268abf058a0b7645387b11732) (ReplayFast.packedGroup 6 0xe742a1802914b10b966c282e5064d0496299838680af049417b405580ae0152115c7390455000e18880028dd313dc3744713907e2fda155c44d055500d6300803484df1d9c137469f8d864ba214ec6c5053919ee03594768c2b185433d46778c2a1a7a31fc6150ced060630a81808a6f185429b41838c2a060a009c63f002518ee31d801282fb05f4009417382e6004a297c52f0025199e33380128cd719ac009466f8cde004a317c62f002505d60ba801282f705ec009462d8c5a004a334c669002514a629480128cdb19b400946958d2a004a299c53300251a4634880128a4b149400945358a6a004a296c52d002516de2db80128b6316c4009470f8046207202ac0550f4d09765c7825c8e071ce46a2422b801e08aa001c0030ed5088e1c882228dd31b2c3b243e1a14e0f82155c3ab05550a563279330835f46ec3744035806a06ba137c26f05291bee4b78aee8b670f2c9e643778ea60dda13cc5b304f11b5e1d594388dab2d6415a46d19ee20ba235fc4fb19e51a8e39b8b708657008c19543a5874a52220bfc76d02fd1a763b38e44807f1d6c01f469b804e1ca234bc0270df5115622a8cc0853b4afc14e46638d96262a320c60f12e118e619288c28c6f18047b1462b874223aa311c6c11899184e42392548c231fac59c460d8d8e2d5a305c7672879181e1da906e875f1b1c6d74243875e090a004c5af0011180e5f783b88bc719c484b45058f6a14122eed0b3071916264ed82b88b0b1b044bd4567a77a0ad22acce7b05d1150e6c784848a834ccc131453fa7a60ae227fd301090113ee784848089f3279c1dc44cf95d60ad225bceaf0785090e08d910104850e1e31c80128487090c90c8387108e040c27b9273138e17fa259c64100250bf642382fc8963198c26c860f0b6a3b443df44ab8d8a4dca253c73b0e251256a0d8ad688fb2a547ba886288e703ec6444467872e294a1c0c38107420ea43324019803220ea232c01918ed117e00c88708613006418444258032242207ec01901f9108600c8f048157006405543fd8032277a1f9c01918dd0fbe00c8bc887db006497243e580324d421e4c01926250f1e00c8f768787006453643b9803227221d6c01907910e3600c8a9286a3006456a434f803222da174c01915b50ae600c8ab0856b006454042b18032295a13ec019159d098e00c8ac684a70064573424983e6115413e41e78c922a0a0b4c235190e38942b987dc829313b42748875119503de30280f71365047e0b4861e814f3a7444a8e608137147c30d408b82de3072044cad1152a25cc564406186520f1a01cc78900ee1e1a016c7dd060a262200fc29308be047a00ec4210929006600e802d011214fc00c809b09f6339c3324019805a022429f86070032007c6ad8664803300e40458607011214fc00c80a70e56199201cc607075a2e840a4885b0033006401c895e805b519400e806112360ae40f386d1005a094c15890bd1806098c0919417240e0ad412442b1863e0ae488f804b0c1a312c9d7847327e213b42be83e517063b949d642638f9a505c609920684931a7c04b824884a7519448d8acd0c1a079c39580190da22b0c3ca802d063e094c1dc8c090e660ae488f804b0c1a1b8c370820109764b4c8068557282e1452129cac3159a094c00c402d83ce0ee4604873328ca246c306872b0da2447c00c81af005a2b3456187952582094e72f86b3043f3414009402d80c2022429f802d087a0f4c03080890a7e00b421e831528ca246c0f3860d0e561b4488f945105720e4c53541e78572022495841c38d0e1d62066c0cd002506be95f8e7109d21afc5c1419d86a2070a099c6230c8e187a060c5f70d7e17ea053c3c31781022e69c8757116a2dcc88a4089818210940098089005a029c00c8039136a010c531808b033a2aac0998a77106e0c341c6840d08163e1c84091bb00ba094a0cec08b0e12029c00c80390182010c361819d03ce01840d787cb0f9a1e24557829119ce087c5ed41e781161c2405380190072030402181e709fd06be0538019007203042128e888117029c00c80390182010c2128089155a2c0c030943101161d2c2ee81af0fc213ea0d7c74b0d8e379c72c82df1f661e42045c0c1014e006401c8aad15560224021808b0126091c36380c1014e006401c84250026440497f92730fc2067e7418795155d022e36380c1084a1d5c04586c7052600546408dae8267029c00c80390182010c2128321082a39241f2940f22e204cc07f819f030203aa053ce4b165a2c3c1318613161e22c405381a3165a11f4044884905621ddc1fc82e907da0d3c04a858b0b1206ba1a7c7770182109440088cd069d0fb63fc846485632c3c5e18b2d04c60ca415883ed04d614c43c843e785be47dc1fc434f90923e02131c847094d06be2fb85ff0c16331a0a9d2bb10e6388c14883f8818306bc1f785af0182054c0b883f282a716bc301826281830f9c2d781af07de054c03884b701820d3c1f9c3291ac64bfa1a7c15300e23ba4267852b069d03060608ee90d9614ac6b2415387de16bc30183e7082e0a441fa83f9108e0ca475b8b1d0962054a1f3c5af035e1dcc3ba899d25fe132c1a7c4e910f5098e2658ed0835f0ff413183e70652211c1f781af052216d430691d7069e133c4dd8afb07e601c445a85e30352214c4139314869f)) (q (ReplayFast.packedGroup 6 0xbb428a85790afa17f409f908f0a7e17840dc85b70c860e1a176c08700020e347678019079e39e40a881e903d62a3c27f87cd031e349c089838d1d9e05440f5800109fe00641e78a8f010e39e40f487cd031e0bb403882970ac6150435a873b135a14fc26e81b90aca12647df871085db13b404b85411d9e182400c80490b323b9c28a853f199a156c2f085b70e2a0e1a0c7c73b1d9e182400c804907161d9c34e909b0152137c00b82fb17360a020a8c087000205440c78d2705da0e34767801900920e2c3048c9302be006c1c6808702263b3a176c38d1d9e00640c783cf00020e3476780190c82021c73c84ff0a8201241c58a8f1a4e4c8c4f5866f09be0b9e30485b702be38bc0098ccd0af214520c7c38d1d9e00640438e79000213fc024838b0ece42dc0a88a8f069a1cec3e682ed1032163c3048c930a36046413441838a661e1a0a8c38d1d9e0f3c00c4087871a3b3c00c8087096229cc1c581510f761e4c23e41518962182c0a3876d068a0c1c37a88351166166c2ce8a9525ea00fc038936f03d6123420c8da1150d021e00c838d1d9e051c1c5876d00920c1c1418a7323c246744cb947d010d051e1a2876d060e0b9c1a687eb007d021e043834500921db4181859b007e4dbc54a8c7500522a1a06ec76d060e025c2cd93f70699021e1a2830710063e445ec849701224dbc0f487ec80030e34767801900920e2c00083070eda0d14456818f194a0a0c51b8c3b010e463c21a87bb28f900061c68ecf019a051c54a86490ee207ac73c8019135a29cc6c885410c160374038853f0a72168c3248d9103ea473c2e5805d0002251401484c70b9a003c3874147871a3b3c3b881dd1cf200640a385410bba05448ff8a8882a303341c686450d5619fc0dc82c3151d051e45381eb019a01243058767017a1a7419e807104c2155c28e85171d1e211442386c502a2051c65e818301a11dc6066877101a61e1467e853e8f0b47fc066838d0ee239e400c8a73152a19243c280dd0f4f36442a04785819a2a5432480d319fe14fa3b8c019071615a63048b5c83731ad47678609003201244d68a73071632dc598878503721ac42c785690b2a1e9c07183390ee201743728807129e13042718c588f4f17342e985a30976033428a8fc909fd06e6767838b03ba06e40af80d30b9a16942d180cd09fe31143c6c22d13d51e1635581dd02be034c2e685a318ce4c9a3c1c17500251cf6300900d24f613c458c804b0a2a155c2be859e8abf1cf439d83c284df0cb41cd84b681bb1d9c2da84d9071a180406e939880cf16d430080090ece22e436293ad0bf23a7461684ed09b20414423806704de4a049cc426f8b6a1804004876711721b149d685f9185a13b419b84d9020a403406981d1019a019c74e86151e0e0bec2af826f0e0e12341008c2687074f8c1b483828f0305f431d477b8d9213dc3bbd10109711dd61c782b08ee719fc31d476ba726346494d4765824618aa0aac4cd04c207ac0aa47598d8a3af23abc6c509a61bf23a5c6c10e9e235a392c66f0e4910c62d7860109b240347688431036e01bc30a414da2023e140a647318b6e3482396c683090d01f6691807d11b51cae2d88ae10bce134c0be42ad889a199c33591f923aa01c41fa82ad04ca05f2394c67f20491c9633680708e43060407547158d2a1a4400b44f590f221dc3368bc689e70e6415844698cb64f2a0e9d3af253d060e0e9818287130e1c9b480128467183c61f40cb819600ac1c482328763035c34d438988d248f43c98d9f07420ec47c4423380563a744c68c5d02464322065c02b063e1b1c3f982331bda11a461c80cb166908ce3f98e9d1319059633f8164845b138c0b6c949129e11b4119830480f3229403c897482cb193c2d191c482931bf4382876713fd00ae0628a7f02da2a0c0668e830f36079c43382a9005629cc4d480df02ca1a140a48a47071207ec116881f12920f5c00c86b1100e203c1e78a7d046e0b121c4c149148e059433f816d15063cf453a845311424404171d099219105260b2867f14fe05b454182b5019a079c4338e830f26052453d86c3005629cc1cb822d032e064c8ab813714ee041c88093f518c508b606681650d0a29fc0b681e701be2a0c741879b10ce0aa40a48a7b0d8600ac53989a90c2e07ec32683d71e4e089c11b822d14fa29743f98f6a82cb033453f816d03ce0ad406f8a831d061e6c43382a90f26052453d86c3005629cc4d48d370d56185c0fd81df0c9a05941ba881f05820e5c74e8f27046e08b453e88dd14b9059606681b302ca4324798402b8056031453f402b805629ec0a4c0cd02da397c541402b900613d42678a7d019a05b454181e710ce1b0c0158f3d032e29d48ab8325133a29da015c16d150603340f388671d060aa44d4802b0236048c52390c9131a19fc74e82c10eb900ae4d4816d15060334741879b03ce219c15481df12a2251c30b81fb08b2037c09782c5044e0e24015814910920c2c52e8b830bfe3e1c7548a770cfe14840b3416d82da1c54453830b0e4213cc6e08ed708360fdc44d889d05c6074c4e14721914e383a38dc227094d1c5627988a7019a3d5c68b8a77224a3b120b6c8a7019a02f40b6864314ee168c2e584bb17321ec43618f69178e106c5ad8ec289e73a144538c8c864f3a7409193730bee13cc00b42f7865a) (ReplayFast.packedGroup 6 0x2e922abc2911d6e09ac317932e8a3714cc13545118cb6195c20882e1125d137632b89690ba513463608dca89430a4c3fd8788892f40b444385b91111122e18084171cc90d9600a86c70f0e14cc29a852d04d6005c8fc8060869b0ca480e42cb8faa248a0ddd02d1d2e248c4434183a05a3a5c44387d30991045636387f5030503b608a8786812b006421283cf01d900fe01f809501b903b6000839100562a1453e81bb1cf240c4076854105962eea076c019084a0d341b280710c8200041c8848b15060d341b28071030e00ac54281bb1cf240c42678a7d01da26a429f83491fa2185c71386a889170d341b2807100020e440158a85037640c407683ff1726374c33743658d8600041c8802b150a06ec73c9031099e29f44d48c87006e22241b28445094e1c5c43583cd0d76137c21380ad09a214ac3bb434d8032182c21241bb80020e4453e80ed07fe017c212801907160c1c0dd87330e6e150402481470c160d3485b883503d6167403841bb80020e4453e801900020e440158a8501da0e2c212880300be049c0dd854109422a0c5be8e97006e10bc258853e885f0c144be83750cb21c8c15480330f463cf41aec4c923e106ee00c8001072200ac54280ed0716200c4d4805f037614fc2508a831ede196439192cb16fa3a5c3d0837503be097e2048032837700041c8802b150a03b421289a900be049c3e08a83031e3dbc9658b7d1d2e0dd412f81bb0f9647a4165c3651111097e43186a30cbe0a9427241bb8b6226a409388610f420d740ef867f030e10243028a7503561b2c12f41ab8f0e49e408ac52d00e103b60008391135200ac54281ab022a03b42a0828114fa40c43ec87d70f822a0c7b7886510ce3a5c3d081ba850300641e7842481db045400c8001072200ac54280ed0ec21d3c81840ed83560454000839100562a1407688bd206103b621281ab00be1d5c00c80ed022a1f2c0008391060e20cc4598a8310ce190c1654115850200041c8802b150a10bc54188670c86079c44381ab0b621ccc000839100562a1402f84250cfe18ec30281611c5a29d424585410e6e0452245c5b10eae1e0208ac11514f910be14081ab0e661f0421786730aad10be399805f0f8221fc2178556850306ac000839100562a1402f8b0714ea0a04541841b10fe11ee6e98668850300041c8801900562a145838a75035626a402f8425024e093c42f886510ce22244438e970a96190c0f3865f088616bc33f86a109ca015c3d0863b14fe15040bd8c1b0d8600e20d5c0010722137400c802b150a10940d5848b00020e4424b8a8300562a1426e8e79160e29d420d851100be10946e9851b08f600041c8801900562a145838a750836017c1c5856500e200041c88019084a0e2c18082808acb21fc336807106023ab43a5936f2921122e000839100562a146e9848a8aaf00041c884250032133c2b386c10c160982245c42500be00041c884dd092e2a0c0158a85160e29d40f58511091601c428dc66d1329122e21280190c160e2c00c842500be00041c8841b10f2122c73c828180920f3c1408a7d224a1c6a288c4dd000239e41c8802b150a40b439991491d2e0f345c5851114fa40c44448365058914463ad801889bb14fc00c80010722017c1c584a121e22a0a250c30700562a144598af509ea3a9c53a4497a1e214fa0edc8871a161a9a02fc42500320e2c0ed805f060e0a0a15dc443088a139208ac115282a17e2141c0490eda478415d8282884b000476787750569057e43182e880bf057c0ed805f019a000415a830d0a82125c8ff88a70a7e10942d18f3704f9125e0af81db00be0334074c3510a82397c174405f803200040ed854102be06c415a838b161e017c320853f092e19bc0744497861a0b9e2d18f37079e09f2074c64103d6012407486090b6e479417392490bea18ea23ec1eb08f719bc07444358c822c3a0d8c3cf07d9057e0ed800100320e44015815f079e37c20afc01900020e440ed8541161e017c0f586410a7e057c0d8866f01d229d20d8c01900562a140008b0703570f3c818415f80562a142f083cf14f903a60ba81b10b6e03a429a80128037182402491e50672057c00b801b035642da1c7c02909090ce608c91e4860701243b38d4083b7000400c81db056a0e3c158876705da14fc3d887930e460ba20edd00700020e4476787930032190429f87b10e462a0a0dcc1750c75015e3448687110a20649dd8f990ed2015a0c7c6830c9211ea09fc52d070d00061c68ecf003200041e78a8e810f10bc1304001827e0e340438e79000213fc3e681b90a82374c767801900920e2c30481c7031e06ac49d41c7823207a428881c70d2a076a176c60f094106e6384838d135a1b3435a8d27178e106c6e081510bc62a220a8c7cd0e761c444218c670b4a169c2b88689045904fe1c680871cf23b3c00084ff003201240a881e903d60f3c3048a8f0e761f340c785411a4e1ad409f81b909761c4426f82ed0a2906e60438001071a3b3c00c83cf1cf205440f481eb151e13fc3e6818f1a4e06e40898a8883730e347678019079e2a3c0438e7902a207a40f5800109fe1f340c785410d6a1cec4d68a7303721b948d4865b067208243bc82fb8af6173a176cc010b3d04fe0438001071a3b3c00c83cf1cf205440f481eb151e13fc3e6818f0a821cec304804909da))) (q (q (ReplayFast.packedGroup 6 0x2a745438a4b153e1f344d591e900aa17cc2348238831330c454340ed81da028c3fb871482c30e3c0008603101e370440985b7102219fc3448687102a028c0f0882720661ffc0c482f912ce0584481863b02d6190c59848278002180c5628a9114fe2b3411187c6831300043018dc103c2094c343868920661ffc042892103124d741b38b07151d062644287cd03120f7c561840124fe0a220f0ca9d154229d454f87cd06cd028e2db81e10146030c71f881d8a6a12ca40acaaf15122a647e882c715592046407881090271a0c408d3cd110e1f2c61a480f871e0f2c02186e90bb92036092863b02f6005a374c6450d0637f411780b1110e30dc16541a5a26e351a076c3b508561b1c0d2896500be19bc95f938d01d912e62db85350dd212e2163cef10cfe0b1a2eec5dd0efb16dc3be45dd883619bc3368b0f00e20a442ee477d883621fc8ef87830a6a14cc3be832904d63b5a405c5b70ee71b1c9b2884b09ee03021c7c38f0cd206e44058772884316c421047738b6218042119387279a2b843b9480b88560ed413885b523be03ec7808c16900f178c251c03516550e3e0dc838f08471d6c251438f8d064f320dcc41b084619a42d8838f0372477a211cf5708361804211886f0d06056225bd271096d20165298a51148e41545244801885631fa3ffca7d14e6449481884a707a6319c0e287c88ff72a4453f905515991fe642f80db22a60d0415284108db3210c1eb8375079a15343f886d922a51fb683089408fd71af43f4c46d0edd06d634281b50d551dbe47b83d7021a1dba133c22704cd1f8e3e591e9044e21a2340c235236d0cae7c3894d108509ce1958273068512c634084b08c3711a41d844839662168c2e584c1217e120c05845758c8a08be34185a31bfa17a411785cb0c3624d4841849d113100b62ba802c8faf1ad439b8c6524fe1f1c1e6853d00e608449bb47d5827e18ec33780708f8f1ad439b8b7d24fe210c2bf83d6800b210487f8004845f195c11740b18b4602c2172c5b70f8e0b9438a47d383be251c115857a8163173405890788f9317cc8be47c79b0a046c1138c050bfd0b1e1638e8a827f19b409f436797761ad43448687111205441b382cf061e1ef20c1d08d1ba500967e381830d55008e0138023004a46644d446038c0626a23ddcc690cde19b48118ea48f6f16dc6dc46518b4619449cb47b58a5215823d5d1430ca91e9e77f8a7a8f474e8c54f45ef89e23a02261caa1138a2a442f78315222217cc42142078d8e081a11cc3d706ea07ec3bc84c319d907e60fc82388f0b168c77a40ed961e03b23c0c54d10851dde2db87808eeb1b0ca1d85b51c461dc636187b110fe0ffc8f984db0bce034c27f4073862201ca193c3270bf1081618785d702c6247410282508b03160429b4769a19217dc27480608acf1d041868f87108616ac11685668e37186458c84f1202a49bc0918ce10cee4dcc0259268884314d421046af87c61aba0acc88b110e10dc3e5815889471b1c37d400d801a128c2ec4135826a212a37ac0970ced1a8e365852b0f0d1a762968013012302440bd8c1a88471a74211845c8d3b477c30ec06b08b917f689685368af314dc3c845698e6e2b2a2b3c16f1c4915062d78c8886bf3ba4046835e8a7f13443a584db1c464b5227fc70504020d1a258c68507ad109630088d887ab21041ea861c855f3e944a182af1ad50e1e5f385b10cd20e1c5e3888b0cfe04fa210c4cb11450e3e334887f0b62477c3db81750f06160c29a826b250d0e1e4458be70cfe19a42d8863b070e477c29a817286671b043a6833286730ac47e382b485cf1b0c8f642818eda09ea138c8470d963b2a0d8c52d0f1d03a62db88e102f9037601c8b0a812b105408a801504d6005c0bd8d88812305f402fc5350d961e1a000c01900020c1c04a82b500be10941c5803f0eda051c1a28091015228fc41a8b1126de22cc06e859d05d2006c8ce8c75071d006e3b6860b096201c40f5801a815307a419c400180020254054848101d20334174853f0c9e0ad4138915681d3109400c860f11b202540548481019a000407440a9812a0004174801900be02a40d887670d86318c32c853e836302540008883084a06c400c40a9812a000417483510f4e0a04000809500be109400c83cf0d861d9c631860b05d20d444418049056a0e2c13e87cd1b4212144448437069e1a0c30482e703d61a7403880a9060314b49f642e7892210642bc4281812a0d442128019079e0532041c08309c50536633827c8003017c1408bc710fe10940898281012a053400084fe829b2f1c18440018a7e159c2a080950032109400082b5061a0b9c30483010cfe0532180c019050219bc038838b084a01241808567079e167c30481c700be220c5e38095084215a41fd912d002d17761fd912d0aad0fee42386cb02fa0fea2b4c66f00e2025c2278557108e48122b3c281178e0064212838b0c1601c40f58b93035a15a2140c2810ace229c27f85dd0cfe1a0c2fac5b7027d177604a82810ace017c45389950841167e58892f68af318240248ce323c90a0604a801900be000415a830d0ce219b42ad853f0b460a0413e8f3704c61d9c6df4567803210941e78eed0ce214fc33685a300da025400082b504fa159c2bc82dd20aa15022bcc095090a000475384fe8acf106c75245658a5a) (ReplayFast.packedGroup 6 0x97653e912502a207e45dd41f7949a0e7453b41a5800a078c3a0914906ce140463c824f06c60694344825d20660f3448a81f707ce0c3c3e3838714a50f9e8188a7d224a20cc9554387861e259c0708eb1080214620fbca4d14ee2ab467281f684bb078454c41a58e82452428088871116319c818908d04ba12f4529830f01c249fc2bf81a486fb19fc34185b70bed0d9e20d83250bba06e402141e383c600141f3866502c22a7211fc5af06ce18049d7845d09da01ac13c937483c7078c0028363070e45241f3866514c20df43d19359047e319a1bec0050d8e16bc59a8b190c320df44e543e7870e10dc002836787521804a16861d04f109768a483630a022a7c5dd8c67059e08fe34487bc83ef40cc3a08cb70d6a0f4c5dd8c650a12110438f87971831078e002816193c62b8402dc32513c6113420d92050b6a388c8ef85e7099605c2002c005000e016c0f1800115222a8418a800502c2044c2db8aaf1de21a24163882683c7001400381e3151a016c54e843d000a19941e983cf1585078e002800700b600043a08023047e078c5438a731512259c8198e8d229249fc29e8401042236da0f1c23f000a049c02d80010e82008c42f81e30cca4c0c99f8a6114ea26fc87c91531e7650dc40b41e380b600046e0823f04ba093c3a08023229240b4888837507ae0f344958c37122a07dc53a81e3153109763418be71de202c47f6423f8226001202dc005000e016c00285dd02c3044c04fc575155d016e002800700b62a340b08a67072a11944de83cb000a049ca428a7b013e0e3c12e82a115562b0c3fb87cd1ea6321c118883d0d76110c222886b286e1fa41ba892b0ff1027e1e5809f01622aaa04fcdd30f96027a02dc005047e05843a083cb000a0f9c011805b14e60fec1c7825d05422a2454787cd06ce319a1fdc68317ce24d40898a890c8a1d8a1f3c41b1dbe42bc587940f109e10dc1358be702b30fec896405b800a05841e5812702b20e3c12e82a100b50f562888a5c80b71d040119149205a3a5c02d837507ae1ffc49581e285432c3c3638995022a19b42ab807084bb106c23e41e3861a49fc2bf943710861fe42a641598796049c9008dd301621f2c04f805b94c6016c53b409f97ce10dc341841b02b2027c3dc81e280b740b43a0885f061a4ce4107894b06ea26fc0cb892b08220a8402d825c847f001c00041618bba00140b083cf264505862ee83cb000a02c40b08042837716dc38a880c81631a0c058416188360e3c341843502b1015699c830d205a1d0434587850ca2168c36c4005800a058402a8a9114d62a8418a843d0cca3bc49a4868301822b3202ac00502c208fc02a8a8d153a10f41e98ac317ce030202ac161000a08fc0dd8a8707ce2a248a48e8d20660f345c583d71492297c4d6846507aa1a0c0608a8f0f9a0f4c5dd822b1f7201542bf84690a110f5644585b30182168c3228cfd1e1a0f542e580d708e2109a1f3c161000a08fc21585af07ce1a0c334843e83770584002823f08e63c4c985846503761a0c34486870b6e030440a881320663f446f18e8b062a10f4583829b07ae29a411481090afe1e020ddc8591de202c49e680c18b6e1b1c42592bf28aa14d427b877b0a160302058c6451d2e06ec61b80b088e70584002823f070e10f421585af07ce2e7c21fc47323bd0f9e2d793cd05b31b1c01a884a847f3c4c6e08665153a26c453a8a8714c2292c6b090f31b4645248168375087e0f5a0dcc5a30c8a3e72002c1b907ce00143418466800b05841f3847702c20f9c789930b000a2a345448a731492297c070894b0187343c41f878b224500160dc81610d060eb4789930b0796217c2618005290a294453d8a67047e30946a38ac3054a15b416c4005898606e40b084650d060eb47898005148e2914186820f047e43e44024005898606e40b086830b6e1a1c34483ad1e264c2c33f902d079a202c16a87ff047e409400280c30c8618ea405c1b902c21a2434183ad1e264c2c52e830d0f8e08fc53444c3837205841f38683075a29dc531830d047e4234556883113ed0f9e0dc8683071d06e60b081b90986119c1f38477958a2a445358aaf14fe0b5452a446788360c843dd877d0cde19b40388291240a45c423b92a087cf06e40b0846507ce3c4c5468a8914e6292452f80e1041e513c4a580651b46466441f94990d350f9e0b081b91e26106c1f384668fef2b0c3e694008a2340c44fb8a7c85b3144466a423f8b6e106c78986c7047e202c16c8ec10fee1bc438a817b103a01821f3c3ad1e264c2c443888b18ce45243e5843705b217bc3ff8a691586083c7e08a5285b3091c16c934107cd119e8d2930b155629dc5318a4d106e0c346d191112292119c0dd44c382c206e41e5888b086e203c37484c3155d203e1908b0b240a03fc19144c39e26480449a888b26161ba45558a8914ee298c5268837037611141868da308cf0dd421fc54d087d0e3e334877c82c3203c0b0838f1022119c5628a91155e2954550843d072e1a0c34380ed159a1ad42614467901e20441c7868302c2093c076825318f21a2434388451092204c81983cd122a20ec7e8846690932a2454c8fd115592116343868904a631e42db8815102640cc1e682f9122a240c0fb883b951a2a3c3e686b523d220ce0fc815083ef3f446f18e8b062a10f40fb481398f2)) (q (ReplayFast.packedGroup 6 0xe3c55a402f804a001452d8ad915962a1454b830d000227440178ab5014601f405540a381c21e2c894407d8d8e028c3ad84f10d2a3b6a017c005004a19a421185e301562f1c67a4025800a296c5658a8500022a5c7e38ab50b5e009453893450c021dcc5038ad2804b00141868ad91596274421185e315a602ac5e386b50f2621fc32181b501be159a002c005004a00bc215807d24ca0fa4198821d01d61f145c986a301ba1c9203ec025000e00be012800500fa02c401787b10d8604040a493c2805f02c403e8025000a0a34017818318ce1e8c3d883ab022a3e3c9d78d81099a040a017c00500fa00bc01240b1800201f40128127000a04040588aa1152210f4778868905363442058c00500fa04046e08001016200940178665267e298453a89b1150e1d1c1b38b930c862cc42aa87a30f9a08c44fb8b410e2e1aec222914904590d9e1ff8bc7067e135c22d41018f621df4392866d08e500be361860b0ece00ba058c07d000a027e334833717262f1c26d852d096901f6058807d013d02c6080800501621a0c0aa8c67004a395c3d140b180fa0404332800502aa1a0c6338a8f01622ab20aac6c30f621d341ed8f8f0dce1fd426b84cd13fe14dc3c741498c161d9c02486fd02aa13349ef4101800a1b0c3d880250c161d9c02486fd02aa13349e8407d80fa00143d886c31ba61f2c3c489ff00b501f619b8004804b0014012810108560fa410e807d010f1c945c9407d80fa2954002802502020efc535839f24ca034c67e8086820301f401280050202052414693c2829304040d48004820301f452a8a7f073a00147e3808782922aba03ec025000a021c1df83a1020216dc03e4101804a0404043926501fe278c00283e9043a0e8418f82f388561ec43618b93174a10cc2a8863e851b278c19281cf02ea05ec19e89950e4a18bc316828d002e05f4273875884c30e74833422fa0861c7a043c101004a001436687b10d86021c09f81a9096e199499f8a75149629840708747200608bc3d187cd09ba09845c986430ba62cc466a849f0d2d09861ff8bc709ae13fa117c7b10e9a3e3c37384bb040235647de41a98d861d9c3738219005d021e0028101004a0d8c04386650d06221c49a888b18ce1f2c3b186451f99021e00286c30f6200943b386e70dfa086426b84cd010e09845c981a30352278c3128ec3183e17f202dc4d91ed100961798025152229545578005054229fc215805b172629ac321822f08ce0ccc550836b15990a860708a1b1f820ffc15042f3804a2a4452a8397000a052619b8e7f14fe4f0c1c7877501bb1f2c6e94025804a10ac0028b9301ba00c63928fdb043a20bc01840dd800a009436187b10d062f9c4438c67086e1f2c06e82f30e9a3c92012c0250202199400287b102923c4c21a87250cda11cc5308a4b14ea2a1c3218367267e1e8c3e68231094e20f466a44738d86155c299867a886b2e4c3be83ff11c50d9e332873106160974471933f14ea292c1ff8d4701c20a865c982010c862ba47b4425d8efa19bc1504149800a040401286650d06221c3e583db264602c48464101800a39fc00286c30f6240ec26c80090bc621f433486730292215c2fe4025800a009402dc801257e10ac953821b066e1a7c8c4402f8e4a021c5c94025800a00bc19b805b0202080410c802480b729cc53b9031160e016a012c001004a370418693230bb90096002833f06860ffc0cb8b930c861c946e98683264600948464101800a1d9c373402f8f621d3c268874b0a7e1b9c1008bab22020c2c017800114e629dc163805b8162177453a402f90ba0ffc5c9855b00e219bc2c98dd2800b016c239802f000a016c0808e5727850406017800500b62b140898501023644045578acd03e6178438a8ff480b7001402d83e9020210ac21a4101800a040402dc02f14aa001453f825d2786278c570813f00b6518212ec02f14aa29fc1ce8ac5138a00142808acd047e2abc1b38aa119ca3e6c74687d6805f00bc12e8473800a0fa4932842b17aa22fc58791df1b2e10fea0780eb04421b2c037878f0c7e14d2134c269275e360212ec005005e0fa4215825d086b0e1c21a40fb885603ec33491de886b0e8418f83e707f702fc20743e787d20674932438787420c7c13493af03924f8c91a42698d8e503c770912c84bb00140178101a4ca0fa4280842b218a034c1d0831f2202040422a819d211a03fc67e81e38e2a1f52080c31f2202212c3658101285907868c488da839f113476b41838cfe04d62db8ff8805f00bc0028e57030604d433241a58236069405481f304d104d68808ff90cfe046c0f991011116221c21b87cb235604d40d24183830600140178e5713622a641de8a9f03c2319a0d2c60922022bca0c1c113005d030e5e391de805f00141b181e30186294453d8aab01c233f4017813f153900be1ce80e1005e40cc746830f22920f5c1ba83cd1d62351c48688cf11f2100410a800b021e404209fc44d13c60c949028ed7052601dc09f40c383c61d0400281a5096e199401180c3083611344f18325240a3b5c0e7829300ee04fc0dc8182827f05ec0ba817d0b6e005c58780710d961e1c2c5813e818712dc981933f14c2292c53a8d4701c2030a0d2c00503c61d041b3850118f2093c1b19149034a150c8198e8d079a24540fb825d073a0c3c52986b502a1) (q (ReplayFast.packedGroup 6 0x314401885f0d0615d43328a7715562a2441888370dc61b9418694870e3900be01789e1005e01e404fc8b301622e6404f88fe80f300bc120802f0f8201e405e80b1023238640988acb14e213ec553811d156a19142d190bf22562dfc3288b311f521a6a098c80300f615d454c411981ba00ba05ec075005f001405e8113090200bc1f4821d07420c7c2158b931cfe1c9415c81b905e502f601780050162046445380bd0612027e8fd8bc6805f00bc08c831f01620fa41d0842b013e0f9c1d283fa8233001405883c9027e1204192841b023204ae0dc82b882331134192920502c2183c22e40dd91660372089c00508560c22080cef1090902c605883070eda22cc63081f081db038466a86570cb6173c7e082110baa0084084813881c72a347538a9c81bb13d43e18c5f0e4a32ba058c0b101ba0f9c40340dd800a02c4215830909020d4406e827d1b2e377c2db85dd01c60c7c93290c508aa03fc0f140e38902121413e87cd160e0e3206ec005016210ac18484810a02365c07680dd186902c601780a381620014051848101670d441e481010d0605540a640b18146001405880b30572001424083c908360c940dc813e816702c40518005022605841e440b1800a028c1e1826309020d441c680b1000a120405183c901660ae412e86830b46191419c860909e2038c3788119220217ea071c6c70bde0b7c04d8790816700141c6826307860d442d781130c021dcc058c27d0f9a1c0a051c005056a028c05880b3034a001415c82b11f8e06a2059c005056a02c424080a30572140413e8263016604fc242830f04a60d441dc8f370b4e16945be8e8d0f1902ce0028ddf06a102c600280a30572120415a8351071a02c413e87cd0166374c08080da816700141a8848104fa0c3413180b30bba036e7e884848163028c00282b5079e0014055c2b905623f1c03e40a3800a12041a88337084609f43e6847b0bc62f1c002826306a2403443f84bb0f2633b2043c54d03f60354108834280b70b0c87188a70fe61b1c47a4005800a00be4538025991a419474e939a800b0014012842b005e016c55a80a324ca0fa4069821d19fa021a051c02f004a10ac05180311725028e00280a314e22a5c1ca805b15b21d1c55a802f004a168c3228cfd0b9612ec1998ad304623da4100825904ae001c1788a5b08d204ac06b813106e637cc35883170b2a1c3a051c02f004a10ac01d405b805e39fc012402f804a10ac002802f24ca0fa41d080d307ce2ad467e805b013e02ac3c9887f0cde10fc0f0409f87420c7c134838680b710ac862872500b500be0028ad915961d04012842b152e00bc5388395013e2ad405180b115a602ac35a82310f2627dc43f87cb1012190c336805f04ae4afc10086df082502c60128007014600bc06040a3800a027c55a8acb152e00bc538839515b21d0401289d10b46191467e87850b96037c00384c114b611a406b80a315a602ac4d585bd0f321a143ae40a3952e296c55a85a308d2191406f8a7115961c240518aa7062a44ac78681b507621d0c69a40a3901e09ac22782470c19027e0028acb15b21d04012842b013e19a42d8887f0f2602ac07d8421051e4a7204fc00515962a5c0178a71072a2b643a0802513a2027c56986bf0d6a08c44fb87cf014a001c5538a5b062a3c9c6f98f8709c610ec084816c813f00942d782d8805f0014012842b005e027c02d83b508561c94337866d042e181c1ac92bf000e462204fc42b0cd2016e4b2887f0f2602aa017c025076a001454b8ad9159610ac4e8802f156a168c3228cfd0b96034c2608ca1000e2d4406f88470642296c7008aa701ae3c34236912b0c9a02ac5918f26805f201c012c005005e027c9a2813f013e00bc0029345064a073c4ff8a850836009402d8ab50b4619147e385cb14b612ec1d588c505561c140f5833c80b7027c0178005268a0c940e789ff00b6009204fc025035200145428025005e0cdc55a85a30c8a33540d28a5a805f009400287b10d86027c9a28101132a190c0178ab50b46172c25d8f69096a27fc2a8912d0c7e09ac6c1402f822600ba04fc02f004a1b0c3d88005150a2a5c1868001066e2ad404f860b06ce021a04fc5a30c8a172c25d8e4e805f009436187b10002001454b8a8514b60a8455a809f066e4d141d685af08361dc47118671052219ec896826b0a6e054c1328e4105661232012c005005e00940518e572689028e01281a5005f00145428a5b005e2ad47e3839d004a2b6456589d1027e4d1408e83a90146081c055402f800a00940b0823f268900960028ad915962a1454b830d0002274442f8025024e02c455a802f14e21994107894b12c60cfc061d15301c6205a017c005159600940588ab5005e2a1454b80010bba0124553896707820c3456c8acb13a216dc30483cf15a602ac8e089ab0f2e1de40fd80db01a62d740ad80c303ba041c3218ce90d5616e435840db97da019436f82fa818701241e0812702b624ec0838d4919d218ec21d867f06a902c60178005071e16c433493450c8208cc061402f824e001456c8a85152e0c3400089d110be00bc5388665041e252c19f819702262ad43c29153102d00be0028ad9150a2a5c186800102262ad42d18cfd0c8a036c0da80df024e27441e7876f0e1a2b4a012c00515962a1454b8a5b004a00bc538934505aa) (ReplayFast.packedGroup 6 0xe40f38d1f1fe10116002805104c60ba402283510f2a1c8c15c405587ae0b2c2bb905c80a30014022805500a22acc4af80cd0c922eda028c005008a01541298051137a2b249648a7b158a2b0c0fa91cf1662219c1a4827504a2021c0668078810f168c1954079800a2b145648863137a07ec0978949159637f41e9914923b2019616782c480a3011402a80b300ca01440008079019a168c3278253217e31e486082be80f300141ce826f034a5142028c0b304a60142032c005008a02cc02a8065000209bc1ce81a514b101960028ad7139a094c03c80cd01610156002870900aa29dc559806507360e44014922c80cb001402a8ab3155629dc0228aaf0b1226d46c8865d0c92197c0668029156a4304817914903f6010c0328a8900b63a5c1eb4055808a015453d800515924b245629027205e473c4f983490d8e021c56589311bca1fcc0b24087a29237f48ec902d126a2a34341806480ab0114059809100aa011405980c1019a021a060c64f1b222714031c06319f9021e0028055008a02cc244805108ca00a41e785010dd201f202ac005008a02cc02a800104de0e741218a5880ab0014022855915ae27340598079019a015203cd27f0b46191467e86510f0a037c59885cb057e141c2609499218e109c200890112aa17b202ac005008a1564059927f15ae2734244914900aa2a541868e97205a0f5c2bf8f3b286e210c043807880ab001402280b300aa16dc244850111524c3a02ac0050b46191402a83bd288d02ce0028a831fd629fa058c00504a631e48d38ad715be2b4495588890c66221c35a8cb71abe07142b882390f92259c3de409187160004103826e80f300144e68ad715be2a5452c830d079e210c537933700f6431c4b180c3129501560028c070ca21e142d1855915ae2b7c54a80552402088c99c830d1de2120c1ba88430e261fc2032c5b71151011606280450902019400082b9056a02440d28078812300041c582b505620e641e18fc70b6e024404ec00500520ba2032c04500ca0ae203cce5700f61212032c00506f609f417482b504c601e41e1876d060e02741c680650562051c0608049068a0f0451f859f26de08048ce8b7718ea1212032c26301c203b400282e90cb2219c20591cf04c60194059409d856a0dec04e409f936e3fc204ec00505d2098c13e807907860ea432c817f0562219c66a84050b4202462428db9089a1b2ca1640798d6a19642f5820f0e723f5442083110626473c34d85ca807f01d4060803e80eb0ea403a4051a1820144011809e80a320fc0284045800a011403c8a77156609bc0218029153101e6022800100f229ec137839d02fe294203cc0c5008a0004071826f073a024403c817f14b501e6022838b0002038c1378075073a196404e81a514a6268439b86b51bfa473c03c88430412255c86092cb16fa146204ec659065e343a048c00502fe296203ac2fd251d011603a8aab1006031455a8005156629dc74f91bb136a43040fd892504a2245446981df00522a640218a63106e1d146568ff305ea011412b8da30c621b94058800f08e20c3411e8b7d0f5e1a2433a4075800a200c0718075137a2b249649027153a473c433886307fe102c062879310421514565854923e236946fe8c450ba602441bd80e11fe22b0c2648037151901d6071837b10060314002809d2182473c03a8be500a2027c39b930d15a61c8c8dd8dfd188a44a41f180e1103e1ac203ac005239e430441f884106220c4c03a869b0e6e4c342e5409d800a273456f8ad10e6e1ad493f8d5f013a1f1c42191c10d1241046fe857b170e196c0ef409d800a2b7c5be8841061e0c345528a951cae027452c4051907a1ae435b805104e5038e0028a830e4600145418659018a2a14622886714f61e846fe89a910060dec3d38a7d1abe1ebc1ba825e81bb113424240c1860e0f0414140b38b4e1a6c2e94075a4fe210c86091cf00e902c602e81df128a0f64052c4c52675028e0ba8db30121027e93f8078813b00141ce873724fe1ad407089cd108649842e78313098201cc23689791226252485d8c1d237a07e48918d1d05521e9203cd0c1239e50240ef857b108601d6189869b283e1b9202dc22302ee297a018c7e10d8e3bec275810306ed00be30187fc800b016c01880750f820014240802f0d0603ec3348540805f016c01880750f82001424080a5090a00bc778838c80eb1f04089403180b610ac03a8b930062016c03a809f00f21204017838d0d060274080409f8856370c089407580f200bc1c6805b0856098c03a83090902027c07e84851d4e02c479b827d0b6e028a058c42b00ea0c242408351071a16840518fd104f9028e3dd80b10d8e030424d83b7109621bc95f94550972017c285850d038e1bc204fc05b01620c8404e87bb0efa119c437866f076e42bc21f8ca0813b016c190807900ea10ac184812b090101e602d89e10009016e03c805b013e229c1e3405b80f2016c05182dd0836027418440a380b601e4058848100ea02ca02dc07905720ad4058802f071a098c04f80cd0b46016c82a827c813f01e403a80a280f3001404f80050f8201e205ec0e3159501e600280dd00f20dec0024079805e000400280c501624634401885f18f201e45658a97150a29c455a8ad3061a19443c28d6723821bda03cc0b1231a00bc0008c79000a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e408685ad08e2311462786e1025221841a0404f8d06374c2d58649126a1f6c2b79471023d003e41e820f001e3fcc89189bf195a0134027886118890086022801514fa17042d780210c0246344e0802923763a7c8608a9f04a2035442186cf0da6218c1a1864301a64e1a010c9c1100600a48dd8e9f21822a7c0fd81df04a226040108a690176035442186b30c62028c02680e90cfe1a1c259899b0a5a088c8ea8a8e81d3221c3e580ad0a6a1e4425982930e2903564e0830d00e62a3c24c83a9089a50b205dc6830c9201342f44021a376430474f82510e5e07ec4c089251226077c107800f195a2fb4026830d108618c406a84e4802300144018015008a17045418ad115be1cdc35a8c651abe03a42d78101108202ec1e5802102262a5488882f9014600448d4849f0b5a02d405c834119d20ffc21b83f9015a0a4c29a811d8e2a12ca008c0050e6e1ad46328d5f10824444182897d05f2410c49788f3238227343d28059232e15142088341016a208c00884a523e21a9c62c8119825222146744113875200fe0d08bae8043001439b88412382093c6af86b518ca1a0c5f3803f20823a5c0e08a951cae296409d9231170e008205dc00515a21cdc2d78101108247046af86b518ca2a9474682f9010a240c49080bb152a4d9c6f18e8b17ce044611a82b68177001456887370d6a31946af8e8d010a248417c85af020221048e0824f100617041b1803f20860f1414484df094a35ac2d68a59016a02ec05c909d026e0f7c1ff81dd086e30aa01fc5a9007d04060028ad10d6a3d2c4218aa5061a2a541d4844d285a33142318baf044e048c95580170f9603ee33184bb28822bea074c00515be005456887371abe1ad46328a83139a01142e093370da2199496e89850f26152438e830d152a16bc07480a323aa199c34e40e9800a27342a4871d062621043418be70bb212744a94099886e33a202dc7fb0f2a44ba028c051081210b2028d39f0e6e1ad46328f6f0f5e1424034403f800a1ad439b89cd060a0f344be8073108647042eb820928522dc2011c30d17da065c19f4015800a00fc01180cd15921924015886300521e4c00a8a9c807f008c066803f1cbe0014011802b008a1fcc4498a950c32099c2f7403f807e008c01580cd005203145508e830f26005600a8e9d1bc900fe0028023018a2b5a011c023007e00144018488807f011421180e900b6008c028804500f627cc04c8a9d1d3e4524210832901da24d4445843702fa0fdc1ff886710ca19743c991d9036600fa076c67f16310266028802301d20fbc4f9807b00b61e548dd90a710ca1034128872f237601142d885c1084238d404c8d6081d301142118005261e016c02285b108420266300936480b701146e987cb186a1b1c2da8b190c321c6c0eb86f51e2d01563cd91b48047008c02a403f822a1722011c02308460112011c05b000a008c0288709008a17041bd846515ae27149c48a6b041e43048dd8e9f195a077c128897f0e5e01341ba8687110e1f2c1b287931c69008e0028023007e2b143aa8acb15920c1c061403f80aa00fc02890c10a0600a401180e9138a2a8404c86490d0646ec548893503f64ce462283d681d30c1c3aa80c39ba62f9c4428e830c921e4c0ed403f800a2b5c0118075152a1d540289339044600fc52c86831de248c444380c30f9604442bb853b1dc6191c1eb861f015a1a4a071c061002d030e02286a70c8623a430c86010fd9008e011805a818300147418ac880b70dec5624023804601561bd8ad88047008c741800506f62b5a011c0510e1201142e080c100aa008c06187a10f3e140c02d81fb01c6297c99c83d70c923112071c7a10a061e7c14f892905ea0944397891703f6083c0078257137e4ce4114886107ae175c34585e8818700140118709266e2a5418693390cca1c7434185490a963f4c2f440c186f6119202ac36300a21c2401180550a061e843cf8029053e24e44c3868317ce0134617400f841e32b417a8257047a003c35c83b280ab0d8c02a86650d0602c613f8be680ab001499b8a6f00461e4c2a580550cca2a946e987cb0dee1b1c01c801505461e1c8ea82570a4e14ac1138017007a1a6202ac19903360d1a028c0050e1201142e08a83135229ec542805114e602c412780c31b221e54432819b205a1d0432e8e9701820154152893f1c69030e1bd8a7e818307ec3548913062a10f46f191430b8608ea058c05114e629ec02285c1016200145418d9114ba1e54432819b13522a1481687450cba452474b8665079a1aa439782a51c6902c60028045016216c453f8a7b14ba1d140288a73150a26a454187090182218c432864307fe066c3328a750cba3a5c35482a5195a19543f0843706ca36cc0ba91410f05030653f8a730e121e4c3f0836514ea3704059c43d22221eaa058c005150602c40f388628163001453d8a8513522a0c3cf807710ce199430b80798d0634da03bc00503cd01465428a7b00a201e403b4091852606ea03cc005150626a404c8a752066070c8a481af111501de0028a83135229ec0288e5f1b221e54432819b07fe200c1a786651c321974192844d1fe20fd4354817b02ea0b5c14b86f100e2074c363836500ee1574074405194fe01d40028a7f15063864192844d00a2219474183ff01460fda028c00515061e4c36387e106ca) (ReplayFast.packedGroup 6 0x146a74137800a4c22099c00507d904c600293c0825700149b3411f800a4c3208cc00525b9044e00292ae820300144e640e9800a0d3a073c0051529035600282e88183001454140b9800a296205ac005156502960028ad6813300145684081800a2b7a039c0050cf9016e0028ac880b30014537404d800a2a92008c5af0022028c13586910099003e3d0896c800700140018ac9001e033453d8029153a011406086490f26219c229803f87fe00862da860111920084412876880432d3431e8c74801f000c53d8015001e2b0c562825315964d8c00283d31592221c0e289f3137a2df474f80c923b2007e12882cf00272e2c162400f818a003a008c0fb014647e499783f705220ca403885350cd6004a007c00500062b245658015001e1ccc8c68307018600140018acb159200545618045001e1ccc8c6802116fa29ec0148a9d14a21cfc2d789bd003e004441e883f0e162a34879802580820dca010c60100920f0423c8990803f00140018ac9002a2b0c53d80450b8200a454e80fb014600448fc8a8d290a210c329800515923a7c5be803722220f5c17c91d911de2434821865d042a218c5f680b501ce16b424c91f1065204a404c83f6801f00140018ac91596200c53d89bd1d3e003c7419361104215146d2400f800a000c5658ac9002a2b0c5be8a7b00522a7402285af137a028c0088a8d290a003c01b91110d661aec35e83d708da02b408980e8802303ec05191d4801f00140018ac9002a2b0c53d80450b822a34a42800f0816219415389be801f0014564884316fa00dc88882f920860f5c48688ef1d3e476432e88630a8a003c10a8bed016a039c2d684a50d4e47c408c8710801f15b43534003800a005400780cd00062b443248d91018a2b32001c01100420054007802b008a00142e080cd0e6e2b5c65b8c790d6a009402c801f154a0c3c67288431f0e000c102401f800a03343258059196e1ad400f8a95061a26ac01188431f0e08242d585d708da2554258803f068206340c98c57026500fe32580590322062c3568f3502650096002873715ae32dc63c86b5019a1704012830f108616ac02d85950f2e055c01f405b8e6e0c3c7c386b5108632dc12882050e5e0292012c005154a32dc35a8737019a007c54a830d1356210c2d580250b2a1e5c01fd12307c242e440d4025861a1ad4128829f0bae24841048680803f009439b801f08fe00fa010c737002a004463c800f0056033439b85030d6a509c01486492376397c9ca886704a20a7c1ff8921003e016c54888410bae082411a8c8706de07fc169828a803f0c943f1814a80230314007c005002a003c2448df100222b4456691bb0052430474f87951b22397c8a4947910ca190c1ff81bb012e0b04149899b0c724ce45474011800a003c244801504a6357c35a8c651be200449b58887111218cc3448305129e007c1e587bd061a0d2a00fc005002a003c12984890d6a31946af80450b8237c4008936b110e1a2417c8dd30b622b5c253888925ba51e41278101087a08ba008c0050912094c6af86b518ca31e47b7802921823a7c85a947913464ce469382530d1231e472b867527b5003e00a80450022003c01080d50e6e46ec74f8029154e1ad4a138c790b5e01cc04080b914e202ec00f8a9681773a6411b845e81731ad410785c681031ad439b94271d3e46ec14f89871272248412881df00521ad439b88430b5e23c455388030b820a2c05d8a71003e2a5c040843704d60dbc6748563046a02e43ee8b3b084d020639b808108920dbc67482350172175c21380a301f612641a6408197161ad440180810fba5014388401f889a43d40918c1b003d01ce1868a97089a0c2c39b8c790d6a094414f81fb00e6261c24c942f14e2083c2e3849902560f5c270811f1c4904ae40180810fba117c08fd37322c902ee420894b0176208a06ac737002a31e435a94271ede319474f89a30d12410406a40fb8cce1eb434e40d590061aba00fc3a9003e50b407d80168177083c95c90811b46127c1ec40218022003c39b86b5284e005463c80450b822a1463292cb0176168442080211e7a197c53a886707fe01e40518ff114e644441eb82f901aa2434821824f04261b9424f85ad015a121c089c535021b19fc25940d594e6210452e86d504620dcc25280b90b5902ee542800f0e6e005463c86b500220114421830b0b5e008479e865f14ea219c1ff8f9d009f028c1fb8d0704d61c54026c5330965008654287370d6a509c4d18e8d14ea00147b7873713461aa474b886714e6190c0f381bb01460b22007c011002a2b4c02285c1002a29f4010800f0c0246340148a9f1082013449a804f22862a3a027c3a9089a0df4274942c809b01142e08015100629f486089c123763a7c1708021001e1ccc8c683070186410c014874503f62604489823b009a2a7c4e081fb126623dc1708841100619544cd8437088e028c1b980b9021a16b424c8c4f065204a41fb83ff2741003e4e091bb21823a7c128872f03be23f40fd8981124a244c1708029153e200c0078a69009e02ec1118a8f0752113472b942d14a643d424c81070b5a02d484e813707fe077461540bba18227048dd8e9f03f6260402690c1138246ec74f82e1005207ec4c081df11fa013c8218913124a0944397800f047624cc47b8841107a19544cd844706e6)) (q (ReplayFast.packedGroup 6 0x407080290c062a7c550873b0f9a0f4c73180c913e60aea022d1771539004693884f30569002e06280450022002c0488000808b057c008800b00020114137802b00160044000804504de12dc3328a75064a48849ef86c906ed0116079807480230314005800100220ad4022807705620e641e181110022011403b807b0127035432483e480f7002c00082b505620e641e1810f013a150a03bc011056a002c00084811cae12140bf807a808b004415a800b0002011403b82b107320f0c049809f0eda045c3008637170637442cd8112813f50bc04e80dc81270ad400582b107320f0c00081170c02374438a8455020603c4335827880ef0e2c08d8fa50c0a35ac2c380770cee024c0e681d902ba01248e440779f4a1c5408d8e5704921212008c12d00ee04b4005809f0022200c1ce80b9134203dc03181f6825b004404f800b000212dc0878117025a048c3d48c1b00be4dca096c5b7025a1c542ff410f889a043a08bc4e909da4ebca1740f7801612dc08b8000813f002c0008e57013e05fc70c409f801600040bf826e8023004404f807793522a1406080770e59027e005804501ee12dc000838b03420c94061844d038650bc3658c1b0a623afc20c809e8227048c33b4011808a044c4d48a8514f6030489287a714fa509c0b5801114e905ae79e8e8d1345044e02280f7001600440d040f7801600041c5811b1f4a395c1578d6b0b0e4ebc7d5810301ee04b438a86d7002e06a41838113182904b600081f3049209bc53a400b818a002a08ec75f0c02002426c903b035a14742ce81a8821b04c454c8fc51495038e2748ebc81232d8c04840e1950e00a453940c388c245ea04dc6490d06221c49a8dfd188a273a048c3f113fe3f7a005c37b000a0784005866501c2120415c84850f521b0c06a865904fa024406185a30d06221c3e5809a818716dc05180c3083247e40d5852d0fce0472061c5b701860772048c3630122168c0de40c381860bfc38a40e18016078400286cd01c22ad404089d102ca2a149a291cf03ae218a070c1e100161994096800501c20464060809900b21cfc5be88030d861ea4086857501ce0c3411893492672450c21b830501c6253c3e582c481c307840058665025a001436688030cb21c8c5fd886707fe03840b584870cfe1a0c2db80c282d7196443383ff05522fec3668e9f02d5038632c88670e460aa46228dfd17f6199453086ed14ea1cfc74f88210a9247c42e585d3107a038419d85c7099104b6002880314ee02d44da8aad1532298c39f8e9f16fa05b45449353006e4ce4105835706ea077c33c89050cba096c43191f1025a07920b6c36301620242005c1e10016120415c82b5000a05b418380d50ec21ea4088838d061a078c341865903b5078e3d486c30b6e07741ff91f9067e1a74100855b0e0d07762db80c30d221c54126826b0fce36620b6c0d5056a00143b0848516ee08045ef400b83c20014366800b156a02044e88165150a409c55391cf02da075e43382a907fe05ae40188210a8a152435385cb0cfe16842d180c281231b0c3d4844d0121043622688030d861ea42ba809181c6028c3e591d5110e14b42db810c8017002c0f080910085038e3c487870356017c14985330832038a088c44d0386027ca1791010a4647e2048c307000a1d84048410f8b6e43d40e1809f285e12ac8fc852f2329024640186c30f5215d42db80a3012219fc061863b096615448fc4091910e076c3e5864301221e2204fc44d1cae027a061c0a3003712cc29a8533065209b2005c307000a1d840f086cd10061b0c3d4800b135229dc0608a7d14ea196439180c31bfa3cf44338b7d1f360ffc203808505f2208449089030a9247c408885cb03ba21042d38c2b02d610dc9d783df050a44b2005c0050f521b0c366880300360c3c0148099016a15d45be8e8d1f36021417c83cd1222240c47d88d3021e093c023800a821f039c0958e8b160e3554112400b861e093c1b1817f01723ac41308d470802043c0058214803700143d486c30ec2200c54c81311efe1bfc2ba84bb0432174c5d280e10a6614b452583c1003502c634186490161074672b844d064a16bc6dc82ad0d8a12ac3bb872b0d321c0438a411194e629f40608a751b8210f46f18e8b1712044208bc5af0ec2136408b860103a200240eb948d09da4eba0f0cdbd0009075e3b085e51da21efc83a91ab0df9073e2268d7e800b06cc066800304c6035400280c50365071e131800586a21e5432480048137026c3c341b38006098c0d98133056a011406a83510f2a071c24285af039d074e22683251cae3fc41fa8e4105ae124a0e7c6c71d06073c14983af0a6a4bfa0e7c8631d06190c0dd41c781aa4e441a841b38006057e022826302be120415a80d50366071c7418010838f0fcc06a41b381aa00a424280110d06035432483b90f3e1e844018e9f001e06ca0e1c32521ea11541b441b396fa24d41f18b8d07ad057e1bd827c800b00140af41a9800a18520d0c00505ed066e002849483330014a3c4089800a02220c9c0050e6906460029474831b0014244418b800a51b20c1c005234d05ee002945082ef00142df416d800a38ea0b2c00527fd05860028bb682b700143194157800a40ba0aac0052161054e0028558829b00146934149800a37c20a3c00512bd04fe00291ae8273) (q (ReplayFast.packedGroup 6 0xfa02bc23106e6042408593490e7e21ac221862906ea19e42b68b0507b9006e00d80cd0056004c0118ecf0006015c52981930f263f1c361889f1559015e011860300ae006c06686490056004c767800300aa218c433879d081a101406f81df11fa2544054806500ce010a032c0570026008c767801b019a192439d88630056219c206879d00aa180c0fd812f04a2037c2028dc100f62a1c7c381b5190e0f5c21381092145015e00d80cd0056004c0118ecf0006002c4e2806300e9006e127801300463b3c005818d003640c42678a7d14e6291c53f888707a6012622284430d0e0dd41e688cf1716015c02382c50d4a0db409d401b80160634127802300ca0f2c3018e9f003627cc8a48049151e40b474b80dc80931cec3e683d30092032422180768037002c00980231d9e3a7c3018003159a2a4401b8b7d061a3a5c1eb80a703f6197443185451b4a16dc00d40a788162194153885c803714e432e91f910c61e4c2a2848b0d4e01c433f817500350196005818d049e180c0708029153e2a8439d87cd006e3a7c4f980c900ed008e00980230056019425b8003019a029c5298029153e0c947e386c3133a2ab2053c0a7019a192425b800310c6219c3c983ff015e0c94361814b1f1221a2057c4b7019a19242af8867080a1034431879d0f260154001810d149626c453085af03f6077c447812f0616040c7548f8704ca0f641008da2814f12dc00180cd0016271404883250d8626740318aae80cb008c032802b002606841d48cc508b2070c74e923e80cb000c1d4802308b200ac177942f0d8a01940148db9153d01960118459019a192443383ff00ca0c940e18e0f014e48fa032c02b019a192443384050006004c033810c8047002c0c680e9004626a40a4903114fa29fc6e98c670fbe19fc53a801f03a60ffc8fc88670c8617d2011c02300ca004c25b80030cca002c074818d06c600bc3d180b103a60ffc43388650cb21e4c0e88aac805f12dc2af87cd07a6221c344868713e63a7c064930b005d019600984b700061994005818d06c602c4361800b031a1edc9e14023801606340098023073a29549ed8a5313421f3403287df0a8501966e9801e8093452439d87cd18ce0324344802f83f61ef44a480648047002c0c6802300060d8c01780290162007c54f402f80061f341e980199ba610dc2db942f0a6a0062011c00306c6002c01480b11542007e22681c30b6e50bc29780198d8a038a009c01301820124073830d001600bc1378099003203347c3800300b202940d3823106e64d242af80f7019a070406080e7061a000c366800b014a0404093804d1f26007c32580230806037c1018341015e1fa200fc439020212b400f86470b220af200fc43902021bbc0fd83551a2a193200cc0c104de01640058099014a0c341188373020e157c0c68183110e1c5c33f84df0895004e093802f0092004c01580cd0032000c324801f0052218c54f879301ef1b0c250845322023a7417188a0803f00bc0248019024e004c01580cd0c92007c2af8867080a10341ff88630f3a1e4c02a88830106114c30180df00ba0b8412881fb12b2240c09780a9013e0c346438f87036a175c3f480b78a420f5c31080b72145027e0108a88810700642af8dc1150e26c45308f87053e017411893491272253c1b981c1030a11240418716803f049c009801900162b345488a6b0e7e0c3411893491cc60dcc08381c1138a033432481270ffa2abc2d7860517ea17e426f867f1d3a1c5c35586a7058215ac264401380160634005801f2062133c53e8a7314fe297444383d304621a24343844300260f3200fc019013e007c078ca8f14d20c348168e6304163a5c8a480dd9e9e266a00fc55f0f9a0f4c44386890d0e3a7c4f980c90c06007c272409f8032002c56689c5152229ac39f830d04624d241058e63088a110c43584c907ae0de40fd40498092027622c83ab05de3eac9bc8102812300a455040499cae002c0c6802f0cca0d8c9e186ed0f9a0f4c443843719ee1a246b682c10f7900be0d28001009200ac01780e70016029404c80cd061a3e1c0808127012202d42d186451662210c06f81b50fd5024604e8002805f02441e58049005603340d280010006192401786030a063a0c9b0886701be1e6c02e82e112b2240c04f80a98b4633f413a85cb037e11c4290402f8092033404881a50002000c093802f013f010c04ec60511b1024602481a5024e01ee6e0802b019a000400586490c063a0c014850326c24e545438a9f036a037c3cd8f8700ba07ec4ac83d70ede148485185ab016e188203acacd00ce2aba024c1a50002000c12781270016063403a80490202060c0608099014a039c39d83d3061a111422188870ece1a1c17683d700ae321c02186a11662054435d846c8093049c0d280750796002c0c680010006093c02489a92062133c53e8a7f110e0f4c06480570b1e1a84181886310ce182446c84bb0c2e065c2e98a7680ef07ec37c84971031012609381a500ea002c0c680011d3e180c00181270ece012430488d90152010c32c88671bfa102c03b834909ca207c16086b1002e163ca05407780021964433840b188a37f43918e9f0c06000c366800b159a2a4401b835d104101d6005818d00ee01d4095809907a6029203bc00b14fa29cc53f8fd114e901d66e0800b031a) (ReplayFast.packedGroup 6 0x3a346f18e8b010a0be414d89991242240c238822520e61b9201cc01f0b5e01540338069017a1cdc4e0803915a501a60348acb1d4e2a32034cc791766101c204806915a62a5c0c686b5062a200c8dd80bb1086094414f85d7130e05a2034c0510d060362033c001003e128c032c667212d018e8a1899a80ab066454f89b1150e2a9c54e86b50e6e509c6328e970f5e061c32f886707fe36cc03c8001076a09c4183884b257e093429a8ec30501007e00f80550055015e000831f2556222411384370701015600083a301020c7c5958f1508aa00946e98be70f96060c21b8db30d4650ba00fc01f005501260058acb007f192439640398c4e014404d402f874a0002015c001063e3ba40469334804b199c38a85f4803f00046cb860107460c7c5958f15022e004426a8b831ba2403409186770afa3c1c32180c70a2a144c07482771991006e9cf816a80230004300831f08aa045c38a8dd080170cb40004003879e01f2000c0030002002a002ce5f0199000600288930001000e001800b000a000400f80110035007e00580050002000c1218e570791002e00180d5003e033432480050002002c1c582ef1bd20f92005c00301aa007c066800b038d008672f8262803f000c13e800b0266000c005835109021f346e9800300160d4424087cd000a00041c585b7003e0f2408b83fd111219fc21b8db1004250b200fc0050002000c72b8011003e0f0a009c4171d4500160098025019a000c01582b90b4603543248005056a00bc66a82b0805f004c066800301aa19246b780f68057001401280130b5e2db4269802b0012180480681ad04f100ae2d78b6d09a61814768900701ed009600980cd0006024a00dc5010785004e012801303660ccc0058003004a0f2400d82b901d2035487883ff03a5009600981b30006006c07983cf01560ad200dc013117a06ca009c00b0006006c1e4848106a209f43e680e901aa004c01282b90cb200ac1b183ad10ce22241ff84370922123c72087ee8057035432c80e9071a347c0e940258026002c001801b079212041a8827d0f9a03a40d984af075a222421b800301aa002c00484d915c24034321886707fe0fe416b848e8027002c001801b07920d4413e84810f9a06cc07482b50772035472b838d111210dc01280130571009630285af0006002c06a800909b23ca4082864310ce0ffc0a782d710c60fe43c980390e0a0acc571401b800606cc15a80d500360ae432c802b056236842428025071a3f1c00f40258006035415a86590016219c20591cf09020d4413e83b9069207ec012402b800603541dc82b500160d44240827d00360ae40d2838d0027004c012ce97205a2df41eb401b884a06ca00ac44100d1000e01280cd000600ac00080150036030401780490171009600d802b0006002c0c68001002a1b0406080e7061a1d342788025220900ae00d80c1000600ac05c839d002a00fc06680499f8e22f405a403f8016006c060802b01720634001839d002a008e1438df70045006e001801b007e00049458014807f006c4498002805f000c01580010aaa0052015c3bd0005006e00d8665005600041378f7b096d00ae00180150036002c0c682870f96221c33f8333004713c445589188037000c00d85010001006e001800b031a0054079801b14fe29cc1e79149205a002c74b8a4714fe26a445e802514ee210418b83190e4611a43ce87188037002c0c6801b00060054011830d004900a68a483d71e9e07ea012c6c117220a1c11387cb22020dcc44381070e51008e0148003016203cc03e401b879e000a00cc12b07a5004e4f98349239e07ea001c00b0026006c08080c1013202e4052839d00061b3400c80e7061a008c02c823106ae041c0858109034e009404080cd1f8e02d42d7802f009a3e4c015402f8d8612848a78e9d27e900ae1868101073a08c41ab810b0212009404080cd1f0e4d246728439005e12b42c886470c9a1ac42368129200500966338b7d0ada18a2011c01b01820064073801301720e74001824f004a002c04c80a501820e7439d818d030605dc0248c668033006c060801301720e74001800b0132029400c8059005611640668fc7016a0e742d78de9009a3e4c0668fc7016a16bc366839d19ca008c01785950c8e1a9c33f91790c020c9a017c39d19ca1cec080854f0fa21bbc2a3402b8032002c00d8099014a004c06080b9073a000c0c680e9030604646338dd30cfe16dc0e991f90d86069c29681b107d612ca00cc01b0026030405c839d00060064012c0cd1f8e02d436181a7113d008e080807f0d0a1d74321903a8033006c060801301720e74001800b013206340c1801902ed008629a80e28037006c00980231d9e002c01089a9005629f45398a4714fe2a1452e8c6707aa08c43448687107a20fc01240218036004c011802f019a192401f8a53032600a43c98867153e0ffc2298fc700422ab201fc0130046006c01780cd0c92220c01f8ecf0abe015443188670f261e741ff840d080a180c06f805d05c209440fd8959120604bc054808308a6027c1868c871f0e06d42eb80b7084d00be01f8ecf0016063433280f1005e157c3e68c6707a6180c18686890d0e110c73183d713e603240fd403f9d9e002c56689c5152229ac0488a55061a4d24105843700ae0634066864900c63a0c4338aaf0f26)))) (q (q (ReplayFast.packedGroup 6 0xffc035c001019a16bc300803506be212c1388839033a0ed42f2822109aa01ac0d4409f801603340658e82813b000407c8d97266a001a03dc9b115422a641a4804080bf0064000809d000d01766cb800080ab031400c402d862a3c9c1b8810b02dd006e00087a90d86017c95f821e803300b404080190036012e0c18dd2803700b400c8803003602d42ba808080370004016801b18420164040804d013201ec0254019805a020404c801b00aa029400c83d3086e04ac074805c803300b402a80a50102026400d8019000203a40488065112d0156016804d0036000404c8c2100b202041b5809301cd014e361806880970dac073402d80a606340008053154e2b4c00d86cd10063084538804b00aa00b454b405580a6012c00d8803154e1b34054404b803601540008c2100ae012c08e407b80f6006a02ac053031a00040298aa715a6006c3668803184229c404f8a9700aa00b655a83150e7e27440b2934910ce218c21c843b0812101c41085450a921a9c2e5802d215902a60008ab513a20594433886307fe102420381d501a619842e940a7a00e000426d85b10cce179c5d385df18c6143c3da808c813f006c049c0010b6e4df203fc00107421d7c18f829d0ed501e60a08a6a80bb000418f83a10122225c03793431f5a2fa40918cd117ae086c7cf405380a60172033c6610b95014e0c78053007d01762db807900360174074807f279a19fc40a809300ce1c8c3c980010d8601ac2db8ba50a6a49f2033c06700e700042db807100e614147ed863b09fa142c9af4093800e000203fc00100fe024600083a1063e01ac214912727b24902042c00100ff225c033c06f0d86401c2b2405d8036017403f8803010a03645478e8d00cd021600080790036017403f800726161d7c7cd8091010a0004035875f184216dc36187a91efe1bfc76184bb099a184c100824b0a6602b4077817301a2041c71f8e8b278a005c60d8f7515123c8c17f82eb1bfa31142e5828507ae20f442085a50afe06540ff40918ebe135c7bf408580021414038407f80020e8461085b70ebe0e94025840f11b612ac26684e901c64e4c37e85170a5e484c41581c880f301fc03c40838862000203fc01b00ae01f6985803f801600fa03dc001184216bc18f83a11e2a225c3df806f09b6236c3ab852b0cc61bac9d7934280f3015400d40678d0e0c540338b0680c7193c8ac8d3f0b460aa402085490b95017600d805d00c501a66f7800080c7002c54c89b1153e04c43918867090e37f4154868300c62a841a486a9032e1734687883d02a1018e00580010b6e2a7c5be880300661b0c1ba80371bde2a1a02ec01b001626c401f805480af00041db868e80ab000426c903b001201949f78890803f10dc9d7888b0cfe049200dc01f00360152020c00b22b2263c8ab401f8016006c00f805715862b2c54e89bd151a2aac9648f9b1d2e1f7c5be83151bc63a2c433842f0be6010202bc01b003e015c5698ab5031a27445538a970d6a1cdc4018f3d23760c54a13805d03be02ec421898902d215ea02bc01b003e015c54f8a8f155a4e7c32c8f3d1d2e46ec622831500c5015e00f86b50e6e13e4a13816b00d1006e00f801b009a0264040805b016a3e6c5be8e8d079a2e2c1eb85e10202015c3e581830072016403b822b0f2636cc2bf88d5030e3cec0fd403980020e8404c805b0e6e1ad418f8455060e045c03d87930dc646a43b682012176369c13d401b8016000401c918d18f2007c00d8ac315962a7455592c90e46121c3ef87930d062b1403b8c1b0fca1d9200dc00b0072463463c801f00362b4c55a8aa714e205942f586b528123cf417087d311e63c3442185cd0b960c7430d80e4803700e48c68c79003e01a49cf801b027e2ab440187230cb23cf462291bb0aea1e4c2848cfb00ef00041d0805f11b500e6000831f08aa01dc1298307022e365c01c930b04a61ccc00f807d1556012439185b70e2a1e4c2ff812300f101f639b8a9f155a4e7c39186591e7a3a3462291bb03f6077c36d86dd0d9e0f5c0d785cb111221042bd82cd05a207fa03bc001063e115400f8c7900ee2b4c55a818d154e2b2c0b28803060e1ad443194270f26045c03d85a319fa1ff4786861b0b9501ee2db87150bfe048c3b68079983618d400b407798f2007c0348077028e04fc3918f3d1d1a2df47cd87df07ae003e0078ac480ef000400f806918f201dc5618aab25923e6c3918f3d1d1a2df443383d707fe101c0fd8549066a174a03bc0011006007c0348c79063e11541d1939f00ee2ab4391865923763cf43c98575188a14242db871511121f2c02f942d275e04942998139208901de000831f08aa015c02887cb0b6e1c5408b85ff0246005c2cd80758a661632034c00b03322a7c54c8131153a200c965872316fa219c0198dfd06e9019e8a189ce807315a4569401f803e015401c918d18f2019c0348a9f150e2a9c5308a9d210617ac74b80790f5d019e8c68c7900ce01d45698a97126229c435f86b5062a46ec79e85eb1a862d040fd85730c9901d68c68c7900ea2b0c533836b151901d69cf801b151e03648dd8f3d1d1a0c548a186870de5019e8c68c7903322a7c5438aa714c22a7440180370bd646ec74b8b7d0f5e0dd432f895b097e219a02ac10101320134040805b01ce04ac39b86b5062a00dc5f38889187a) (ReplayFast.packedGroup 6 0x1c3048d8502364e9c2dd84ed0b06162c9058af2801f000403a80150006003c034838b1e260c7c78a8897006a015405340778106019203ac003002a003c0158f1280af00d49ed839f0289003e0018001000e015c16d4003800201d4007801d002a001c01c807700be000a03bc0010eb6440430080230df64be48778b2a80eb1404007c01d002a0174007801100021d9c4874011829a0e5c0bd400f8002003c9ec876711d9003e000801d031a094c63c804d03323a3418f8363049e115402285630022051c09f8f9b060a0f5c4a7800f00b602940c1815b0d6a2eec85d81ef0dc9003e7468f3d0e4605e4007404d8d0600fc0cd403981ce0e5c05c401d86f6007201ac059073e02e200ec001003a026400a807501720e7c02c8c2100b61cdc1cb80e7010201346af8b7d1d1a0c144a78035016a178401c40358002007400a807501720e5c073839f00b20c7c08b803480eb0074000800700fe000404c805b1b2e46340038081013a02d42f082e480d7299c1cf8a5080d329c41cf8a5a80cf2a241cb8a4c80ab063c01f839f1349007e00085b5063e2cac33384d50bce02342948388803b000400a801f003a001c789401d8002007c00e80151842001c7008f3d1d1a019c1cb8a8f135a015454640679d1a3cf452989a114a201565be89d680a316dc04b86910a6612cc0928139034636cc911401f8002007400a838b00a2015400f840f11b612ac3d4802f8ebe39d200fc02f231a31e4024801f007e0e7c538405580a200541c580550126000418f802b00ce16dc34887e50a6601dc09284b3034636ca033c0bf0c5501560008055274d0146000831f08aa0114183876d005a47ac01e404580020da4315403d8b361f9441a403580021804595859d09aa031a016c001022e0c7c22a85b70e2a17fc09180170b361f9403a4023806a000200fc9a114a6014452d401d802a2a9c0c48001063e0d8c00a838b016216dc42586cb11b64dcca168455002218ac00f87e50a6604e40c587ad2445006600083b519f1005600c801d013e005200ec02d003200544499291000203340228019000e02e400e85a3016a019c39e401d89e20134073831500b6033408088431e1a1acc35b87f30bde25dc11382df0a3e37cc7938789020e042421c81910aa62e0c2a68071016a12c414b8166802b0114040804d0032005400e8019002a01140118080803b039c36084f1144500560228081009a0064034801d008a00f4052805b0102013400c806b0a02016405a9033240200541eb85a302020ef467e80b90d06191458f80d70eba1534106949880d70064035801d808a02040268019003a01a60738b071bc61f2c11385ee803b011401e804d003201f40c880010742140418f84f10b6e01ec80a8069039603a41bf81ed048a0072034c4f10b6e1a54428403d808a01a405a88030102013400c8575010200f407385b7058d01ee1248715015901a600080450102006403d808f010e2f9c09585b500d1021e2d880451006013400c870900d202ac073406980020e84034407b808a0204026801900f61a0c01e8ef101cd01ee040807b01ce03b4778407b800216c41d0807b00d3188c034405f80be301c04340ad80020e8418f838517d217fc22b8f1a80bf26d402f40ab862a02ca04fc001019a1d3436087f30a0a39642ed8727019e13bc27585788117022c00040898f2a04da022c019008a224c2789291019a1b1c3f981fd1d060b7c6364045811247ac022408980020064044808b8e9a1714a2a8730811300040458089000e027c00c4089800200b4022819100321b1c045879307424a3c431864310ca0ffc0448ee10b6e0d848c48389275a14cc315408980020e8418f826906b1017e55a805f153101ee000831f19622cac29284d50b32199c2b04045808a00b403d8001003202243a685c528aa2eaa044c0450032022c044809f8d8e0064016930b031a055c2788a231eea2a245488dfd188a05e2045c00100321b1c2d8842124f9022600c8045261601f40168087807e063203ec00107420c7c08a93af070501ee03e818c80d716bc30c81230de21c6a022c001008a001a02fc627155d01563488134808b0ef400c403d80021d4c3638c9b0c220954275803d0c5500ee3918a4c805b0dec00cc0550032017c01d804d017202640528101019a011405a85a30c8a33f42e580df01ae01ac03d80e7062a3e1c19581b5005a10e41e6407b80020e84029c2ef00a501ae00080cd016a168c04c810100b6022478684c11b3e11b4113894909c63892022c045013e0332022c099014a1cec066805b008a039c04483150b4216ac2d480e700b6029408080cd0c02019c2ef864301be06d4116808a80cf000426a921300d501160008099063e11646cf8c5d044e4aac712892709be16bc77485f126e900ee022805f00aa006406680871d064c2c00086cd019a19245d983ff055200ec03d8f3d0156019c2cb879b128e07ec128872f015e1cec05640af951e2ab418a85a30b9611c426340ad81be04bc16293530b46172c85d93fd098d019e55785a300cd02ae00083a1015311ac6cf409f884a020a043c045000200640668e830f262234218404580aa0064066809f008a094c63c813f1d06192479e8bb302c20aa42d191570b9615240ef825112a20a54043831b0ea20f4424e9192813f006404f80cd1766)) (q (ReplayFast.packedGroup 6 0x1a402f800b016e025c058400b8fca0142003c01f0055001600083b880070354000c00b000a000401780a502a61d1c01880588003001c007800d00223c4c000800307964c2c0318013000a006400140018002003400781210015000600b80130002001200bc011001b0034009c00f00161194062800f0016004c01c84fb07de007400b4013801e002c23284fb07de0074012400f801e004a018c06b099a000c02a8005015201ac2ae807d00ba034400587330165004e017800b013a162400183cb002e455c3278c0722b2004c431402f86f6001200ec0050e12026a00bc0470009003e03a8002800b002c002800300ea003c02b87330d86010405c87a9272600bc03880bf00c205c400b806708ea00f2002c00b231a094c001801d006a00cc001800b04a6001401880150b4617444738e830db6012201ac00b00b61cdc04c40338016463404282528017000c00580298d864404047401980ba1cc2000c00300ba006436083f10e921ea43f082df1efe00043c391551cb22bec2c040278d8614b43d983010966148c0be401391ce0aa404340118006015c00388c70191003601d800280170034009800b001a02d400880030082009c02b808100ba06e400081550375009e008800b00b6026435a8081001a02d40808003079602940cd818302ee1c440e285711776357c3e487bc8023200c0058081001a02d42ba8034801b00cc001800d08a6032c02b805d00ee02f4001400d80160044006804b01010046005800d00660264066800300ae001c0748177086e032c0338e410926124402782d6801b00cc005808500b20264001804301ce08c401280c50102016c08083cb006e389443580eb079a2e2c3418be70456138c2eb800c80170044014800b004e067c555400b8016034c0014047800651640004033812a000a014c003012a002a012c00300f201ea008c37b0017002c00880138006001c02e80af08a603fc00980d680230044001800b00ba015c229801304420382005c06f18f2002c026818c801701bc0088025028e31e400180410376190c433800710c64f9c154800300ae05ec07481d312d6002c0a680331b2240b40508029158615b48c140258006017402b8041008e00940dd87930cd601c4009829102b209aa037c00300de005401389b5007e2ad203dc05d0b6203ec05191f9015601dea0780e080c3015c228806080df00440018c790796005403b886310ce01243cf807b030e180403780d880ef190c30080d880df06a4037855b018d010e02b81cf281e02ea008c09d0022000c02180cd004f193c01388628023000c04e8043002234fc023c0030082335c0dd4041889e0a4c0654011800602740218011004f168c32780030796219c2e582a9004e15240204011800601dc04e8043049e001c1e5801527ce05ec0a6801118f20224041896b2292219c3cd902d079a01ec46980471969020e044896b0066219a03bc04f00ae017406180830386113403b942f1fe2440466286630302156c0dd409d813a000a05ec05d133a015c02780de813b02f406e809d01ad02160018085017a037406b40eb8d1a111444540798b62000c02e80fb014d003e007807881a716dc069408981124b2204ac5af01a5021e0cb8549010d000604a800081cb224400040e186be000206fc271000103760ce800081b320e400040d786460002005c00b090d034e647800081a333e400040cf912e0002065c84f000103260ea8000818f06dc00040c1a30e000205fc13d000102f6237800081770a6400040b98a0a000205bd3a7000102ce1a98000816318ac00040af97a20002056d2bf000102ae8b880008153161400040a79656000204ec41d0001025e05f8000811f3774000408da23e0002043c00b0d510216416800081074ca4000407f8efe000203ecf45000101ee005861680ef107c00040759c8e0002036cd89000101ae6e7800080d30e8400040679616000202fc31f00010176190800080af1054000405584360002027c3b5000101161db80008077000419086c3074d00e65318745155500c69648737023d001e0008003064210541db8007230e0eec1ad806d01d600e406684a917a2114c0c0884f03d20b5c24640078002000c018805d000e00041db8415019a2f44229884f281e0b5c1b0848d01ea07a43904039800200c402e8003000f03a40038001076e1054226848f05ae073a019c00b0cb2311400183cb159a00cc01b8374806b005400140318002000c02e83b7082a0c84003844d083e00c40098db305ce0d6c7c48142803b0004183841517a2114c45693b6802b00042db84150642013a002caad0e6e2aaa001c035000200541c58003000a015478980a9003900d6000801500aa00141c58f13003a0c7c78a8077112d007600a800500aa01ac0018035019a19240628d9100ad00160008003019a00541c5801d0076017401c80670b46193c002821b0b9612eca248d2510c500ee2128005803a005401d805d133e4c7c00a801d00720014001403b818a000a00ec00100060c7c22c89a71d3a48fc022400f8e76490a001c015003a000c007803b00d23c4c0748091006a017c04240698002001c00e801507160634000831f1f56046c9d3843717fa16ea02bca55073e29aa01dc01d0006003c00a818d00aa00d4789805700be01f43c9803b0e460e7c53140558002) (q (ReplayFast.packedGroup 4 0x60028003013e0004003838d0902121475380050116000a003c00701d2001c0028003012220a406740038012002c001800105723fac1314009801200040058021000500260028421015a16c459a40058002003413e800f0012004401480030002033415c848501fa3a0c005800500060334361879d0f363b1435e86bb02c6440444780ad01c6147c8c94011801a1b0c00780231339003e004806900a6003600580010006002401080cc8013002c000827d09021f346e9800b0002001c09985b70012003413e84810f9a004400980410e2a06ec01380730346003c28d84b2802700041c68b070909004600080070b6e04cc240827d008a004402080c10e2a009a008c0010016036c1c64009800e00042d8813309b20194300800927f60392006c0070002024c099400b800e00041a8400786f60314003800d0016000400182b90c9e1d7c7bf84bb11cd003e8fc806d02ea03fc03f8070801b00540008485000e1204049838d160e001c3e5801a801736f4003c0070002000c002803f0901001e00a800104fa12042428007071a002c00082b9087a3a345be88890fb20dd4000800304c646ec0008003000a098c799939f03bd002e000800701fa0e34242848104fa002c1e1800d011a0ac2006c43d0725002e003802300ca029a003c02d000e) (ReplayFast.packedGroup 0 0x14000805d126d))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470805 : (runProg 6 (evenMask 217) (s2470805,get4 s2470805 0) p2470805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h58 h59 h61 h64 h81 h96 h100 h107 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3971,Z845,Z845⟩,Z1486,(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u7 Z296 7),(R Z3210 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4060,Z1002,Z1002⟩,(R u96 Z1627 96),(R u48 Z2384 48)⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,(R u96 Z1200 96),(R u100 Z1831 100),Z2590⟩,⟨⟨(R Z628 u69 69),Z3820,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1370 u123 123),(R u71 Z1997 71),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2890,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u81 81),Z3987,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1514,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),(R u48 Z2437 48)⟩,⟨⟨(R u107 Z516 107),Z3524,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1249 121),(R (R Z1875 u5 5) u53 53),Z2630⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1402 96),Z2064,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4013,Z931,Z931⟩,Z1550,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1701,(R u121 Z2516 121)⟩,⟨⟨Z555,Z3635,Z555,Z555⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),Z2658⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),Z2117,Z2793⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4034,Z979,Z979⟩,Z1572,Z2346⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,(R u71 Z1150 71),Z1758,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z580,Z3703,Z580,Z580⟩,(R Z1321 u122 122),Z1952,Z2686⟩,⟨⟨(R u48 Z746 48),Z3945,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1455,Z2165,(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3975,Z854,Z854⟩,Z1491,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4066,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1632 96),(R u48 Z2392 48)⟩,⟨⟨Z477,Z3472,Z477,Z477⟩,Z1212,(R u100 Z1837 100),Z2594⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1374 u123 123),(R u71 Z2003 71),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3997,Z900,Z900⟩,(R u96 Z1519 96),Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R (R u48 (R Z2457 u44 44) 48) u176 176)⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,(R u121 Z1261 121),Z1883,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1406 96),(R u57 Z2081 57),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z2944 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z947 u81 81),Z4017,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1558 u32 32),(R u48 Z2332 48)⟩,⟨⟨(R u65 Z408 65),Z3325,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1720 100),(R u121 Z2528 121)⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,Z1296,(R u6 Z1924 6),Z2674⟩,⟨⟨(R u71 Z717 71),Z3933,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1425,Z2135,Z2805⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1578,Z2361⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,(R u71 Z1156 71),(R u107 (R u100 Z1774 100) 107),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3750,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R u7 Z1967 7),(R u100 Z2690 100)⟩,⟨⟨(R u96 Z771 96),Z3949,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1460,(R Z2169 u122 122),Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3979,Z863,Z863⟩,(R Z1505 u32 32),Z2265⟩,⟨⟨(R u71 Z310 71),Z3245,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1039 117),Z4073,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1636 96),(R u107 Z2419 107)⟩,⟨⟨Z501,Z3495,Z501,Z501⟩,(R u57 Z1225 57),(R u100 Z1845 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u48 Z2013 48),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨Z88,Z2906,Z88,Z88⟩,⟨Z907,Z4003,Z907,Z907⟩,Z1525,Z2313⟩,⟨⟨(R u1 Z373 1),(R u96 Z3303 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z538,Z3603,Z538,Z538⟩,Z1274,(R u117 Z1890 117),(R Z2646 u123 123)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1410,(R u121 Z2096 121),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3096,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4025,Z952,Z952⟩,(R u96 Z1563 96),Z2336⟩,⟨⟨Z417,Z3352,Z417,Z417⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,Z2544⟩,⟨⟨Z566,Z3661,Z566,Z566⟩,Z1303,(R u70 Z1940 70),Z2678⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R (R Z2142 u58 58) u170 170),Z2813⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3199,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z4047,Z992,Z992⟩,(R u96 Z1615 96),Z2372⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,Z1176,(R u107 (R u100 Z1780 100) 107),Z2574⟩,⟨⟨Z612,Z3767,Z612,Z612⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1976 7),Z2695⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R u107 Z2203 107),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2884 u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3983,Z884,Z884⟩,(R u96 Z1510 96),Z2285⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2424⟩,⟨⟨(R u107 Z507 107),Z3517,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1232 57),(R u100 Z1849 100),Z2621⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u100 Z2038 100),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4009,Z919,Z919⟩,Z1545,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,(R u57 Z2497 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3611,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1283,Z1905,Z2651⟩,⟨⟨(R u7 Z695 7),Z3921,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1414 96),(R u121 (R u107 Z2104 107) 121),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3102 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z4030,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1567 96),(R u48 Z2341 48)⟩,⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1733 100),Z2551⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2682⟩,⟨⟨(R u71 Z732 71),Z3941,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),Z2156,Z2824⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3206 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z4054,Z998,Z998⟩,(R u96 Z1622 96),(R Z2378 u112 112)⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,(R u96 Z1191 96),(R u107 Z1789 107),Z2583⟩,⟨⟨Z619,Z3813,Z619,Z619⟩,Z1351,(R u71 Z1988 71),(R u117 Z2732 117)⟩,⟨⟨(R u1 Z806 1),Z3965,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),(R (R u107 Z2219 107) u123 123),(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3972,Z847,Z847⟩,Z1487,(R u107 Z2252 107)⟩,⟨⟨(R u7 Z297 7),Z3211,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4061,Z1003,Z1003⟩,(R u96 Z1628 96),(R u48 Z2385 48)⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,Z1202,(R u100 Z1832 100),(R Z2591 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3821,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1371 u123 123),(R u71 Z1999 71),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2892,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u81 81),Z3988,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1516,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3291,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),(R u48 Z2439 48)⟩,⟨⟨(R u107 Z519 107),Z3545,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1252 121),Z1879,Z2632⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R u57 Z2070 57),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z141,Z141⟩,⟨Z933,Z4014,Z933,Z933⟩,Z1552,Z2329⟩,⟨⟨(R u65 Z402 65),Z3322,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z556,Z3639,Z556,Z556⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),Z2660⟩,⟨⟨(R u7 Z704 7),Z3928,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),Z2122,Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4037,Z982,Z982⟩,Z1573,Z2348⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,(R u71 Z1152 71),(R (R Z1768 u36 36) u43 43),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z590,Z3706,Z590,Z590⟩,Z1322,Z1958,(R u100 Z2687 100)⟩,⟨⟨(R u48 Z752 48),Z3946,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,(R Z2166 u122 122),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2865,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3976,Z856,Z856⟩,Z1499,(R u107 Z2259 107)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4068,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1633 96),Z2396⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,Z1216,(R u100 Z1839 100),Z2598⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u71 Z2004 71),(R u117 Z2749 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3998,Z902,Z902⟩,(R u96 Z1520 96),Z2307⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3297 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z529,Z3598,Z529,Z529⟩,(R Z1263 u81 81),(R u117 Z1884 117),Z2643⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1407 96),(R u57 Z2083 57),(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z188,Z188⟩,⟨(R Z948 u81 81),Z4018,(R Z948 u81 81),(R Z948 u81 81)⟩,(R Z1559 u32 32),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1721 100),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,Z1297,(R u6 Z1925 6),Z2675⟩,⟨⟨(R u71 Z720 71),Z3934,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4044,Z989,Z989⟩,Z1579,Z2362⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,Z1158,(R u100 Z1775 100),Z2568⟩,⟨⟨(R Z602 u5 5),Z3752,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u7 Z1968 7),Z2691⟩,⟨⟨(R u96 Z777 96),Z3950,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R u107 Z2198 107),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2880 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3980,Z866,Z866⟩,(R Z1507 u32 32),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z311 71),Z3246,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1045 117),Z4074,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1637 96),(R u107 Z2420 107)⟩,⟨⟨Z503,Z3500,Z503,Z503⟩,(R u57 Z1226 57),(R u100 Z1846 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1383,(R u48 Z2019 48),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4004,Z911,Z911⟩,Z1526,Z2315⟩,⟨⟨(R u1 Z376 1),(R u96 Z3305 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),Z2488⟩,⟨⟨Z539,Z3608,Z539,Z539⟩,Z1275,(R u117 Z1892 117),Z2647⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1411,(R u121 Z2098 121),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3099 u122 122) u123 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z963,Z4026,Z963,Z963⟩,(R u96 Z1564 96),Z2337⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4157,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1727,Z2545⟩,⟨⟨Z568,Z3663,Z568,Z568⟩,Z1309,(R u70 Z1941 70),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1436,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2814⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3200,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z4048,Z993,Z993⟩,(R u96 Z1617 96),Z2374⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,(R Z1184 u32 32),(R u107 Z1783 107),Z2577⟩,⟨⟨Z613,Z3773,Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1977 7),(R u117 Z2727 117)⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1471,(R u107 Z2209 107),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2885 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3984,Z886,Z886⟩,(R u96 Z1511 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z315,(R (R Z3259 u123 123) u125 125),Z315,Z315⟩,⟨(R u6 Z1065 6),Z4081,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),(R u107 Z2425 107)⟩,⟨⟨(R u107 Z510 107),Z3519,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1234 57),(R u100 Z1850 100),Z2623⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u100 Z2043 100),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2911,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4010,Z921,Z921⟩,Z1546,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1286,(R u6 Z1909 6),Z2652⟩,⟨⟨(R u7 Z697 7),Z3922,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R u121 (R u107 Z2106 107) 121),Z2790⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3103 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z4031,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1569 96),(R u48 Z2342 48)⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,Z2553⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,(R Z1318 u122 122),(R u70 Z1949 70),(R u100 Z2683 100)⟩,⟨⟨Z735,Z3942,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),Z2158,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3207 u122 122) u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4056,Z999,Z999⟩,(R u96 Z1623 96),(R Z2379 u112 112)⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,(R u96 Z1194 96),(R u100 Z1827 100),Z2586⟩,⟨⟨Z622,Z3816,Z622,Z622⟩,Z1356,(R u71 Z1991 71),(R u117 Z2733 117)⟩,⟨⟨(R u1 Z808 1),Z3966,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1479 u125 125),(R (R u107 Z2220 107) u123 123),(R u117 Z2847 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3973,Z849,Z849⟩,Z1488,(R u107 Z2253 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3231,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4062,Z1004,Z1004⟩,(R u96 Z1629 96),(R u48 Z2386 48)⟩,⟨⟨Z473,Z3469,Z473,Z473⟩,(R u96 Z1204 96),(R u100 Z1833 100),(R Z2592 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3823,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1372 u123 123),(R u71 Z2000 71),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2896,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z896 u81 81),Z3993,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1517,Z2303⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1655 1),(R u48 Z2444 48)⟩,⟨⟨Z521,Z3546,Z521,Z521⟩,(R u121 Z1255 121),Z1880,Z2639⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u57 Z2072 57),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z2942 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z4015,Z942,Z942⟩,Z1553,(R u48 Z2330 48)⟩,⟨⟨(R u65 Z403 65),Z3323,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1715 u36 36),(R u121 Z2522 121)⟩,⟨⟨Z558,Z3641,Z558,Z558⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1921 6),Z2662⟩,⟨⟨(R u7 Z706 7),Z3931,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),Z2124,Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z4039,Z984,Z984⟩,Z1575,Z2354⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,(R u71 Z1153 71),(R Z1769 u36 36),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z596,Z3742,Z596,Z596⟩,Z1327,(R u7 Z1962 7),Z2688⟩,⟨⟨(R Z760 u32 32),Z3947,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R Z2167 u122 122),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3977,Z858,Z858⟩,Z1500,(R u100 Z2263 100)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,(R u96 Z1634 96),Z2398⟩,⟨⟨(R Z496 u43 43),Z3489,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1220 57),(R u100 Z1841 100),Z2607⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1377,Z2005,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z4001,Z903,Z903⟩,(R u96 Z1522 96),Z2309⟩,⟨⟨Z368,(R u96 Z3299 96),Z368,Z368⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z532,Z3599,Z532,Z532⟩,Z1269,(R u117 Z1886 117),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1408 96),(R Z2086 u43 43),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3052,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u81 81),Z4021,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u96 Z1561 96),Z2334⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z4154,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1722 100),Z2541⟩,⟨⟨Z564,Z3647,Z564,Z564⟩,Z1298,(R u70 Z1935 70),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z721 71),Z3935,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2811⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4045,Z990,Z990⟩,Z1586,Z2363⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,Z1163,(R u107 (R u100 Z1777 100) 107),Z2570⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,Z1339,(R u7 Z1973 7),(R u100 Z2692 100)⟩,⟨⟨(R Z787 u112 112),Z3951,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1465,(R u107 Z2200 107),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2881 u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3981,Z868,Z868⟩,(R u96 Z1508 96),Z2276⟩,⟨⟨(R u71 Z312 71),Z3247,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4075,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u96 Z1638 96),(R u107 Z2421 107)⟩,⟨⟨(R u107 Z504 107),Z3501,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1229 57),(R u100 Z1847 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u48 Z2025 48),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z4007,Z913,Z913⟩,Z1532,Z2317⟩,⟨⟨(R u1 Z377 1),(R u96 Z3308 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4122,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),(R u57 Z2490 57)⟩,⟨⟨(R Z548 u140 140),Z3609,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1277,(R u117 Z1895 117),Z2648⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1412 96),(R u121 Z2100 121),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3100 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z972 u148 148),Z4028,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1565 96),Z2339⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R Z1132 u151 151),Z4162,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1730 100),Z2547⟩,⟨⟨Z574,Z3665,Z574,Z574⟩,Z1312,(R u70 Z1944 70),Z2680⟩,⟨⟨(R u71 Z729 71),Z3939,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,Z2152,Z2815⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3204,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z4049,Z995,Z995⟩,(R u96 Z1618 96),(R Z2376 u112 112)⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,(R Z1187 u32 32),Z1784,Z2579⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1978 7),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),(R u107 Z2214 107),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2887,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z889,Z3985,Z889,Z889⟩,Z1512,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),(R u107 Z2427 107)⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,(R u57 Z1235 57),(R u100 Z1851 100),Z2626⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u100 Z2049 100),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z4011,Z924,Z924⟩,Z1547,(R Z2326 u125 125)⟩,⟨⟨(R Z391 u137 137),Z3319,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1698,(R u57 Z2503 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1290 u154 154),(R u6 Z1912 6),Z2654⟩,⟨⟨(R u7 Z700 7),Z3925,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,(R u121 Z2107 121),Z2791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),Z4032,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1570 96),(R u48 Z2343 48)⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2554⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2684⟩,⟨⟨Z739,Z3943,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),Z2161,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3208 u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,(R u96 Z1624 96),(R Z2381 u112 112)⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,Z1196,(R u100 Z1828 100),(R Z2588 u122 122)⟩,⟨⟨Z625,Z3817,Z625,Z625⟩,Z1362,(R u71 Z1993 71),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z811 1),Z3967,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R (R u107 Z2221 107) u123 123),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z852,Z3974,Z852,Z852⟩,Z1490,(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z4063,Z1009,Z1009⟩,(R u96 Z1631 96),(R u48 Z2390 48)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,(R u96 Z1207 96),(R u100 Z1835 100),(R Z2593 u122 122)⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,(R Z1373 u123 123),(R u71 Z2002 71),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3994,Z898,Z898⟩,(R u96 Z1518 96),Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3294 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z527,Z3547,Z527,Z527⟩,(R u121 Z1258 121),(R u117 Z1881 117),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R u57 Z2074 57),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z2943 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z945 u81 81),Z4016,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1555 u32 32),(R u48 Z2331 48)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1716 u36 36),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),Z2665⟩,⟨⟨(R u71 Z714 71),Z3932,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2126,Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z985,Z4041,Z985,Z985⟩,Z1576,Z2360⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,(R u71 Z1155 71),(R u100 Z1773 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,Z1333,(R u7 Z1965 7),(R u100 Z2689 100)⟩,⟨⟨(R u96 Z768 96),Z3948,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1459,(R Z2168 u122 122),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2871,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3978,Z860,Z860⟩,(R Z1502 u32 32),(R u100 Z2264 100)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1034 117),Z4071,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1635 96),(R Z2408 u43 43)⟩,⟨⟨(R Z500 u43 43),Z3491,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1223 57),(R u100 Z1842 100),Z2610⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,Z2011,(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4002,Z905,Z905⟩,(R u96 Z1523 96),Z2311⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z533,Z3602,Z533,Z533⟩,Z1272,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R u121 (R u107 Z2093 107) 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3095,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4023,Z951,Z951⟩,(R u96 Z1562 96),Z2335⟩,⟨⟨(R u65 Z412 65),Z3351,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,Z2542⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,Z1300,(R u70 Z1938 70),Z2677⟩,⟨⟨(R u71 Z723 71),Z3936,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2812⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z4046,Z991,Z991⟩,(R u96 Z1614 96),Z2365⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,Z1170,(R u100 Z1778 100),Z2571⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1974 7),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z795 1),Z3952,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,(R u107 Z2201 107),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2883 u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3982,Z882,Z882⟩,(R u96 Z1509 96),Z2283⟩,⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4076,Z1057,Z1057⟩,(R u96 Z1639 96),Z2422⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,(R u57 Z1231 57),(R u100 Z1848 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R Z2034 u36 36),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4008,Z916,Z916⟩,Z1534,Z2320⟩,⟨⟨(R u1 Z379 1),(R Z3311 u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3610,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1281,(R Z1900 u69 69),Z2649⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1413 96),(R u121 (R u107 Z2102 107) 121),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3101 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z4029,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1566 96),(R u48 Z2340 48)⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1731 100),Z2548⟩,⟨⟨Z575,Z3666,Z575,Z575⟩,Z1316,(R u70 Z1946 70),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z730 71),Z3940,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2154,Z2823⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3205 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z4052,Z996,Z996⟩,(R u96 Z1620 96),(R Z2377 u112 112)⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,(R Z1189 u32 32),(R u107 Z1786 107),Z2580⟩,⟨⟨Z618,Z3811,Z618,Z618⟩,(R (R Z1348 u59 59) u155 155),(R Z1979 u167 167),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),(R (R u107 Z2217 107) u123 123),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2889,Z35,Z35⟩,⟨(R Z892 u81 81),Z3986,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1513,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),(R Z2432 u112 112)⟩,⟨⟨(R u107 Z513 107),Z3522,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1246 121),Z1852,Z2627⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R Z2061 u112 112),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z4012,Z929,Z929⟩,Z1549,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1699,(R Z2511 u53 53)⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1915 6),Z2656⟩,⟨⟨(R u7 Z701 7),Z3926,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R u121 Z2109 121),Z2792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4033,Z978,Z978⟩,Z1571,(R u48 Z2345 48)⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2560⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,(R Z1320 u122 122),(R u70 Z1951 70),(R u100 Z2685 100)⟩,⟨⟨(R u48 Z743 48),Z3944,(R u48 Z743 48),(R u48 Z743 48)⟩,(R (R Z1454 u61 61) u157 157),(R Z2164 u122 122),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4059,Z1001,Z1001⟩,(R u96 Z1626 96),Z2382⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,(R u96 Z1198 96),(R u100 Z1830 100),(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3818,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u71 Z1994 71),(R u117 Z2738 117)⟩,⟨⟨(R Z814 u145 145),Z3968,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,(R (R u107 Z2222 107) u123 123),Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470805 ok2470805)
