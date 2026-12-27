import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2469411 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 139653412798566) (lf 548871) (lf 548871)) (lf 11216124826914795126800) (lf 6376087631) (lf 3211591)) (node (lf 927837191354318982) (lf 33539064487963) (lf 62129722662957) (lf 3506547)) (node (lf 85837127663781805736280084) (lf 5033730115) (lf 141303956185305) (lf 12482723847)) (node (lf 96218610196643) (lf 14027448519) (lf 3195149) (lf 11274977320))) (node (node (lf 73735) (lf 33538661834789) (lf 193520355377184) (lf 3391829)) (node (lf 1220629) (lf 68723570860061) (lf 62129856897071) (lf 3506557)) (node (lf 4228112407) (lf 1630279) (lf 140754468831420) (lf 16912449543)) (node (lf 10920724719606218145800) (lf 101553901283135817486237712) (lf 3490073) (lf 131953475846196))) (node (node (lf 368657) (lf 12752191654) (lf 1892455) (lf 3309923)) (node (lf 1253401) (lf 1564735) (lf 131407411994831) (lf 12080021509)) (node (lf 10805829785) (lf 7969930299079227113608) (lf 140754602934462) (lf 737297)) (node (lf 7315234859) (lf 1630359) (lf 3408169) (lf 13422592072))) (node (node (lf 385041) (lf 2039993) (lf 136904835915945) (lf 3342701)) (node (lf 1269787) (lf 17114325151) (lf 132507192074417) (lf 16107217008)) (node (lf 55528088969251) (lf 14027432139) (lf 3195139) (lf 92369177608216)) (node (lf 4228259887) (lf 51133398294605) (lf 3522869) (lf 15435874394)))) (node (node (node (node (lf 1335429) (lf 17047568510) (lf 1335429) (lf 1335429)) (lf 16174686381) (lf 8523603999) (lf 3457353)) (node (lf 401425) (lf 11584834534455804051482) (lf 68726792429613) (lf 3408249)) (node (lf 14832345243) (lf 1613893) (lf 136904768684216) (lf 1106004)) (node (lf 15503532199) (lf 14966972619) (lf 3326221) (lf 15704850472))) (node (node (lf 1122439) (lf 33538661720085) (lf 6778806307) (lf 3539285)) (node (lf 29139004497941) (lf 11658900734477227884572) (lf 69826438291503) (lf 3441023)) (node (lf 10805829787) (lf 12027736546106338197510) (lf 2089087) (lf 10200743953)) (node (lf 6789194545579406164104) (lf 1080978823360118928) (lf 3244315) (lf 109963645616186))) (node (node (lf 9887797121271134814212) (lf 12752044182) (lf 131407277777095) (lf 3457381)) (node (lf 31338296188937) (lf 1432213954964701230) (lf 140203773452495) (lf 13422862408)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 141304359002353) (lf 15435874321)) (node (lf 7315365933) (lf 14564270233) (lf 3522857) (lf 136352864600136))) (node (node (lf 385055) (lf 12416622761) (lf 132506789159081) (lf 3309935)) (node (lf 10404224882845128286226) (lf 12819308721) (lf 8892402629997261095088) (lf 16912523388)) (node (lf 55528894308389) (lf 14832771277) (lf 3326211) (lf 10201235480)) (node (lf 4228243495) (lf 68725718605853) (lf 3178813) (lf 16912449626)))) (node (node (node (node (lf 73733) (lf 138555109113976) (lf 73733) (lf 73733)) (lf 3557187619) (lf 17114587295) (lf 3195211)) (node (lf 1450129) (lf 104466222637210) (lf 139104127639757) (lf 3506553)) (node (lf 14832345237) (lf 55531042021443) (lf 68726792364093) (lf 15435874311)) (node (lf 15503581351) (lf 16040845519) (lf 3260687) (lf 139649252048936))) (node (node (lf 40134926082057) (lf 11363464594523139899412) (lf 59930162520133) (lf 3490139)) (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 132507192090831) (lf 1106053)) (node (lf 14966579355) (lf 1646665) (lf 210015244501054) (lf 12080021521)) (node (lf 32438613270563) (lf 186922681532436) (lf 3178785) (lf 126456320278586))) (node (node (lf 1286277) (lf 66524279119897) (lf 130857454854342) (lf 3408231)) (node (lf 10330428900450345582600) (lf 1564847) (lf 1974385) (lf 1089626)) (node (lf 6644097059) (lf 5436448843) (lf 17249067249) (lf 16107044881)) (node (lf 11879686309) (lf 1558297154291458122) (lf 3178801) (lf 819284))) (node (node (lf 1302673) (lf 136901614280873) (lf 1117024664621220008) (lf 3441009)) (node (lf 2214830107) (lf 12685025441) (lf 811059) (lf 1187847)) (node (lf 99517413499043) (lf 5436465227) (lf 3482023) (lf 15704719384)) (node (lf 11745452199) (lf 8389369933) (lf 3326271) (lf 16107044964)))) (node (node (node (lf 1122437) (lf 1482805) (lf 6241787937) (lf 3178833)) (node (lf 1812127763) (lf 33539064504365) (lf 1080994218401956012) (lf 3391869)) (node (lf 4228128799) (lf 55531042086981) (lf 1711436585126035516) (lf 16107044871)) (node (lf 89462576903014139050622984) (lf 7583965263) (lf 3522835) (lf 12080332852))) (node (node (lf 6198790635083801870468) (lf 103366442524836) (lf 1603340847750594628) (lf 3440993)) (node (lf 1237015) (lf 16980091053) (lf 132507192058031) (lf 10200743941)) (node (lf 2214846489) (lf 1477224663142154308) (lf 141304358887615) (lf 13422362641)) (node (lf 129205167022243) (lf 1777863) (lf 3227941) (lf 138550948364346))) (node (node (lf 1679517) (lf 12416622745) (lf 136905372803303) (lf 3539303)) (node (lf 7969822190145161576596) (lf 17114325151) (lf 1657386792662171696) (lf 15436128358)) (node (lf 11476983971) (lf 7315529805) (lf 17249018097) (lf 16912449553)) (node (lf 15906218149) (lf 6241869909) (lf 3391797) (lf 16643981396))) (node (node (lf 1433735) (lf 16711622809) (lf 130857655943338) (lf 3359091)) (node (lf 4093911069) (lf 1153025970829394080) (lf 25233924152) (lf 11274616839)) (node (lf 56627600613411) (lf 7449731147) (lf 3178761) (lf 139648178307096)) (node (lf 1450033) (lf 16913244364) (lf 3195205) (lf 15705358438))))) (node (node (node (node (node (lf 548883) (lf 16108044400) (lf 548883) (lf 548883)) (lf 11879702697) (lf 8523604059) (lf 3342663)) (node (lf 1187857) (lf 34638576115739) (lf 68727060930637) (lf 3539315)) (node (lf 10805813403) (lf 6644342851) (lf 140754200363224) (lf 12483354682)) (node (lf 11342766243) (lf 14966989007) (lf 3244301) (lf 11275026472))) (node (node (lf 188423) (lf 33538661834773) (lf 193520221159456) (lf 3424597)) (node (lf 29138736029715) (lf 68723570810925) (lf 69826572574799) (lf 3359103)) (node (lf 6375596055) (lf 56629748359235) (lf 140754468700348) (lf 16912539772)) (node (lf 10920724719606218129416) (lf 132505178595529) (lf 3522841) (lf 136351522422836))) (node (node (lf 630801) (lf 12752191638) (lf 1612349146651181126) (lf 3375461)) (node (lf 18143619768329) (lf 69823216705583) (lf 131407411994799) (lf 12080685108)) (node (lf 10805813401) (lf 8560226109437932765320) (lf 1153061708313116862) (lf 1187930)) (node (lf 3288703013) (lf 14966907031) (lf 3424553) (lf 126457259802696))) (node (node (lf 647185) (lf 12416524441) (lf 128108608430249) (lf 3162479)) (node (lf 50031738724379) (lf 12819341497) (lf 132507057856689) (lf 16643981317)) (node (lf 55528894275619) (lf 14832738507) (lf 3219847) (lf 98966247473176)) (node (lf 7449485359) (lf 68725718605909) (lf 3359035) (lf 1917018)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 16174686377) (lf 69825364451407) (lf 3490121)) (node (lf 663569) (lf 11584825526706189451290) (lf 13429734148748914294828) (lf 3424633)) (node (lf 10805813397) (lf 46734143692867) (lf 1153058409375531192) (lf 737287)) (node (lf 11745419427) (lf 16040714443) (lf 3162383) (lf 131952670539816))) (node (node (lf 1237127) (lf 11363464596172608782372) (lf 6913024067) (lf 3359067)) (node (lf 46731190542357) (lf 12685107381) (lf 13503521126143398363182) (lf 3473791)) (node (lf 10805829783) (lf 13893181639) (lf 69826438225983) (lf 10201735192)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 3277083) (lf 12482936890))) (node (node (lf 1286289) (lf 1515577) (lf 131407277777063) (lf 3506533)) (node (lf 84626873552489231146975240) (lf 1564859) (lf 140203773452463) (lf 688133)) (node (lf 6644080675) (lf 1663051) (lf 17249067261) (lf 15436226662)) (node (lf 90673421238059478307651620) (lf 16711884953) (lf 3195179) (lf 138551887888456))) (node (node (lf 647199) (lf 12416622745) (lf 136904835670185) (lf 3342703)) (node (lf 10404368998033204142098) (lf 17248542905) (lf 9445818464107209818288) (lf 17046683653)) (node (lf 55528894341157) (lf 15906611405) (lf 3350935) (lf 10201284632)) (node (lf 7449468967) (lf 6241820749) (lf 3277117) (lf 17046683738)))) (node (node (node (node (lf 172037) (lf 139654620758136) (lf 172037) (lf 172037)) (lf 3557187603) (lf 139652943691934) (lf 3244363)) (node (lf 1712273) (lf 855787295844155546) (lf 139104127639725) (lf 3187075)) (node (lf 14832607389) (lf 46734412161093) (lf 208915598770268) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 8781650092566125297862) (lf 3293455) (lf 102266661453876))) (node (node (lf 79791760533807327459983364) (lf 11363464596172608667668) (lf 59930162520101) (lf 3318163)) (node (lf 99516339658901) (lf 12685058221) (lf 132507192090799) (lf 1187845)) (node (lf 12819095703) (lf 44535120453701) (lf 1720444884026638398) (lf 12080783412)) (node (lf 1342097980676988962) (lf 1531274456545656852) (lf 3211553) (lf 15704997946))) (node (node (lf 1417349) (lf 66524279021593) (lf 130857454854310) (lf 3424615)) (node (lf 119307280507029) (lf 1564831) (lf 62129856946257) (lf 819205)) (node (lf 6644129827) (lf 5167996997) (lf 141304224751857) (lf 16107315312)) (node (lf 12685025453) (lf 1558297154291458074) (lf 3211569) (lf 15435874388))) (node (node (lf 1433745) (lf 136901614280857) (lf 130857723322570) (lf 3457393)) (node (lf 1946378261) (lf 855787295642878112) (lf 24831082546) (lf 1187975)) (node (lf 774711505958748292) (lf 6376005711) (lf 3514795) (lf 131951596797976)) (node (lf 12819226791) (lf 8389369885) (lf 3350935) (lf 16643981412)))) (node (node (node (lf 1220741) (lf 33538930286643) (lf 193520355475536) (lf 3211601)) (node (lf 3422740499) (lf 33539064504349) (lf 1135037413930401964) (lf 3416479)) (node (lf 6375612447) (lf 97926090784102505085681668) (lf 1711436585126035516) (lf 16107233392)) (node (lf 10920724719606218145828) (lf 5436448841) (lf 3277077) (lf 12080414772))) (node (node (lf 7379382255801213173892) (lf 103366442524820) (lf 1603340847750594596) (lf 3473761)) (node (lf 10671562903) (lf 16980091037) (lf 140203907735759) (lf 10201636888)) (node (lf 2214830105) (lf 1477220814650114056) (lf 141304358756543) (lf 13422960712)) (node (lf 837765199746654370) (lf 1777815) (lf 3211559) (lf 139650460008506))) (node (node (lf 1679533) (lf 16711622837) (lf 132506789404873) (lf 3178861)) (node (lf 7969822186296669536392) (lf 12819325087) (lf 13577312605488510795824) (lf 1916933)) (node (lf 93469629776035) (lf 6241755205) (lf 1157564759124410608) (lf 16912621692)) (node (lf 15906349229) (lf 6241869901) (lf 3424565) (lf 16912449620))) (node (node (lf 1695879) (lf 136901614182553) (lf 1941613) (lf 3391859)) (node (lf 6241394717) (lf 1153025970560958624) (lf 25233924152) (lf 11275395112)) (node (lf 56628003282983) (lf 6375989319) (lf 3211529) (lf 98967321215016)) (node (lf 62125695688745) (lf 14832730268) (lf 3227973) (lf 131956831289446))))) (node (node (node (node (node (lf 548899) (lf 16644915320) (lf 548899) (lf 548899)) (lf 16174686383) (lf 6376087583) (lf 3408201)) (node (lf 139273) (lf 32439015923739) (lf 68727060930605) (lf 3252619)) (node (lf 10537361557) (lf 5033746499) (lf 140754200363192) (lf 13422362631)) (node (lf 127004935774371) (lf 16040730831) (lf 3260685) (lf 11275108392))) (node (node (lf 319495) (lf 29140480991253) (lf 6913040483) (lf 3473749)) (node (lf 46730922074131) (lf 68723570810909) (lf 69826572574767) (lf 3383707)) (node (lf 6375858207) (lf 56630151028807) (lf 139104060407996) (lf 17046683655)) (node (lf 128104984289447) (lf 132505178579145) (lf 3162395) (lf 138550545711156))) (node (node (lf 368669) (lf 12349390998) (lf 1612349146651181094) (lf 3391845)) (node (lf 31337759301641) (lf 69823216705567) (lf 140203773485263) (lf 12483338298)) (node (lf 725166411895472272) (lf 8560262138234951729288) (lf 140203706269886) (lf 819217)) (node (lf 7315267629) (lf 122060287819926) (lf 3457321) (lf 15705112648))) (node (node (lf 385031) (lf 16711622825) (lf 136905372803273) (lf 3211631)) (node (lf 50031738740763) (lf 12819341489) (lf 9445818464107210014928) (lf 16644087928)) (node (lf 29140078370853) (lf 15906480331) (lf 3227907) (lf 102264782405656)) (node (lf 4228243499) (lf 51133398294557) (lf 3391803) (lf 16107044954)))) (node (node (node (node (lf 10872733828) (lf 138554572243056) (lf 10872733828) (lf 10872733828)) (lf 8855234388183685070992) (lf 69825364451359) (lf 3539273)) (node (lf 1187977) (lf 11584834533905444192282) (lf 13429788193594314162220) (lf 3449251)) (node (lf 12684894365) (lf 55530236715075) (lf 1153058409375531192) (lf 1106010)) (node (lf 127005338427555) (lf 14966972615) (lf 3211535) (lf 136350717116456))) (node (node (lf 1368199) (lf 11363464596172608782356) (lf 6913024035) (lf 3391835)) (node (lf 46732801155093) (lf 16980091067) (lf 132507192090855) (lf 3506559)) (node (lf 12819112095) (lf 15503794375) (lf 210015244632158) (lf 11274616849)) (node (lf 8560118009301034123400) (lf 186923151433796) (lf 3440925) (lf 12482986042))) (node (node (lf 1417361) (lf 31339638497305) (lf 128108608413863) (lf 3539301)) (node (lf 10330428896601853558792) (lf 12819325103) (lf 9372026984762365821102) (lf 1089620)) (node (lf 2886000675) (lf 1486230763086635074) (lf 141304358969585) (lf 1916945)) (node (lf 11611234469) (lf 136903761928345) (lf 3309867) (lf 139651399532616))) (node (node (lf 647215) (lf 16711622837) (lf 1117024664621465768) (lf 3375473)) (node (lf 10604478619) (lf 17248542881) (lf 9445818464106941382832) (lf 17046741118)) (node (lf 88253503491431971867082756) (lf 8707854109071898132676) (lf 3416479) (lf 10201366552)) (node (lf 7449600047) (lf 8389369941) (lf 3162431) (lf 15435874404)))) (node (node (node (node (lf 303109) (lf 139654889193596) (lf 303109) (lf 303109)) (lf 3959840803) (lf 6376104017) (lf 3260747)) (node (lf 1812111379) (lf 104466155389082) (lf 139104396091597) (lf 3219847)) (node (lf 2214846491) (lf 55530505183301) (lf 208915598770236) (lf 1916935)) (node (lf 1384489) (lf 1712209) (lf 3326223) (lf 109963242962996))) (node (node (lf 79791760605864921497911300) (lf 103915996881045) (lf 55531981545509) (lf 3375457)) (node (lf 85772108734596) (lf 12685058205) (lf 140203907735783) (lf 1089553)) (node (lf 14966579351) (lf 44535120453641) (lf 1720444884026638398) (lf 12482723857)) (node (lf 102816082649251) (lf 1531274456545656852) (lf 3277089) (lf 131953878499386))) (node (node (lf 1679493) (lf 1515701) (lf 127558852591782) (lf 3457383)) (node (lf 119307817394327) (lf 2089151) (lf 62129856716849) (lf 1089636)) (node (lf 11208532131) (lf 7315497035) (lf 17249050873) (lf 16643981329)) (node (lf 15906250925) (lf 1558296054712582170) (lf 3309873) (lf 1917012))) (node (node (lf 1695889) (lf 12416524441) (lf 130857723322538) (lf 3482023)) (node (lf 4093878299) (lf 1153025970829459632) (lf 2039929) (lf 10200743943)) (node (lf 810742502000967812) (lf 7449747535) (lf 3547567) (lf 136349643374616)) (node (lf 16040452263) (lf 68725718556749) (lf 3547567) (lf 16912449636)))) (node (node (node (lf 1351813) (lf 31339638579237) (lf 193520355475488) (lf 3342673)) (node (lf 3422773267) (lf 68723570860085) (lf 1957999) (lf 3441021)) (node (lf 4228112411) (lf 97926681079912863791333380) (lf 139104127525053) (lf 16643981319)) (node (lf 10920688686960707141640) (lf 7583965261) (lf 3408153) (lf 126455917625396))) (node (node (lf 7379454313395251101828) (lf 101167217803412) (lf 1603336999258325028) (lf 3490145)) (node (lf 1253527) (lf 139100905971869) (lf 140203907735727) (lf 11274616837)) (node (lf 10625473221738958618640) (lf 1477224663142154248) (lf 140754603065566) (lf 688145)) (node (lf 1053937981860438178) (lf 14967054487) (lf 3227943) (lf 13422461000))) (node (node (lf 918828892453732484) (lf 1515689) (lf 132506789404841) (lf 3244397)) (node (lf 7969822190145161576584) (lf 17114325179) (lf 1657386792661942320) (lf 1917061)) (node (lf 1351717) (lf 7315497029) (lf 3162371) (lf 17046683665)) (node (lf 1433647) (lf 8389369947) (lf 3473717) (lf 17046683732))) (node (node (lf 1433759) (lf 1531963) (lf 68727060930661) (lf 3424627)) (node (lf 4093878293) (lf 1153024871049330848) (lf 25233924152) (lf 12080021511)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 3227913) (lf 102265856147496)) (node (lf 62125695672361) (lf 16913244316) (lf 3342661) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913350780) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 8523604047) (lf 3424585)) (node (lf 270353) (lf 11584834534455804051498) (lf 68726792429645) (lf 3375481)) (node (lf 12684861595) (lf 6644392003) (lf 140754200232120) (lf 688135)) (node (lf 11745435815) (lf 13893198023) (lf 3293453) (lf 126455112319016))) (node (node (lf 581639) (lf 31339638464533) (lf 6778806339) (lf 3490133)) (node (lf 46732801122323) (lf 11658617006051033448476) (lf 69826438291535) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 12027628456416746422278) (lf 1153060608667254972) (lf 17046757502)) (node (lf 128104984289445) (lf 941365585509941392) (lf 3195163) (lf 139650057355316))) (node (node (lf 630813) (lf 104465954029718) (lf 1612345298024710182) (lf 3424613)) (node (lf 31338296188949) (lf 1432179320012783646) (lf 140203773485231) (lf 13422362629)) (node (lf 1335331) (lf 8560262142083443769480) (lf 141304359002361) (lf 1187940)) (node (lf 4094009381) (lf 16711885001) (lf 3506473) (lf 131954818023496))) (node (node (lf 647175) (lf 16711622809) (lf 136905372803241) (lf 3285391)) (node (lf 50031738707987) (lf 17248542909) (lf 9445818464107210014896) (lf 16912449541)) (node (lf 55528357437477) (lf 14027432133) (lf 3260675) (lf 109961363914776)) (node (lf 7449468971) (lf 68725718605901) (lf 3522875) (lf 16643981402)))) (node (node (node (node (lf 1089541) (lf 139654083887216) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 17114587343) (lf 3162443)) (node (lf 1319057) (lf 104466222637226) (lf 139104396091627) (lf 3473785)) (node (lf 14832378013) (lf 46734412128323) (lf 2072701) (lf 819207)) (node (lf 15503515811) (lf 16040714439) (lf 3244303) (lf 138549740404776))) (node (node (lf 1630343) (lf 11363446580124630417428) (lf 13060754226330580041762) (lf 3440987)) (node (lf 46732801187861) (lf 103916399665309) (lf 140203907735787) (lf 1089543)) (node (lf 10671579287) (lf 15503843527) (lf 210015244632126) (lf 11275477032)) (node (lf 8560118009301034107016) (lf 186923151433748) (lf 3490079) (lf 12483067962))) (node (node (lf 1679505) (lf 66524279119913) (lf 131407143297191) (lf 3359079)) (node (lf 10330428900450345598984) (lf 17114325179) (lf 9372022478413690945710) (lf 737285)) (node (lf 3422871587) (lf 1679437) (lf 17249067257) (lf 1917073)) (node (lf 15906218155) (lf 136354006106264) (lf 3457325) (lf 737364))) (node (node (lf 9961593105864873607174) (lf 101716973658265) (lf 1080992019110232232) (lf 3408241)) (node (lf 1286173) (lf 17248526521) (lf 9445818463007429755056) (lf 139271)) (node (lf 99517145063587) (lf 1695823) (lf 3449251) (lf 126454038577176)) (node (lf 12819243183) (lf 6241820701) (lf 3277119) (lf 1917028)))) (node (node (node (lf 565253) (lf 3959840787) (lf 6376103969) (lf 3342667)) (node (lf 3422724115) (lf 1548349) (lf 139104396091565) (lf 3375485)) (node (lf 2214846487) (lf 55531042054213) (lf 208915598639164) (lf 1917063)) (node (lf 26940786663461) (lf 5436465225) (lf 3358995) (lf 12080283700))) (node (node (lf 110512261243017) (lf 846777897163456660) (lf 59930162274341) (lf 3408225)) (node (lf 98966516703364) (lf 16980091061) (lf 132507192058063) (lf 1187973)) (node (lf 1318945) (lf 44535120437257) (lf 141304358887647) (lf 12483436602)) (node (lf 129204361715875) (lf 1827033) (lf 3178789) (lf 136351925076026))) (node (node (lf 1417373) (lf 12416622761) (lf 130857387475110) (lf 3506535)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 1657386792662171728) (lf 15435874309)) (node (lf 11476967587) (lf 5436448837) (lf 17249050865) (lf 16644186232)) (node (lf 12684992677) (lf 1810525) (lf 3375413) (lf 16107044948))) (node (node (lf 1302663) (lf 16711622825) (lf 129758144315562) (lf 3506545)) (node (lf 2214830101) (lf 1153025970829459616) (lf 3080313) (lf 10201653272)) (node (lf 1368103) (lf 5302214727) (lf 3383707) (lf 138548666662936)) (node (lf 16040583343) (lf 68725718556701) (lf 3178821) (lf 17046683748)))) (node (node (node (lf 1613957) (lf 31339638579221) (lf 1585318752055590944) (lf 3375445)) (node (lf 10109040946669330530323) (lf 68723570860077) (lf 69826572574823) (lf 3473789)) (node (lf 6375596059) (lf 97926681115943859833552900) (lf 140754468831452) (lf 16644104312)) (node (lf 10920724715757726105608) (lf 7583965257) (lf 3424537) (lf 15704948788))) (node (node (lf 237585) (lf 103366241058964) (lf 1603340847750348836) (lf 3514795)) (node (lf 1302679) (lf 9298010295745849426076) (lf 140203773485287) (lf 11275378728)) (node (lf 10805829789) (lf 1477224663142137864) (lf 140754603065534) (lf 1187924)) (node (lf 1417261) (lf 14564253847) (lf 3309863) (lf 13422510152))) (node (node (lf 253969) (lf 1515673) (lf 136904835915977) (lf 3309933)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 1657386792527724592) (lf 16107044869)) (node (lf 29139809902627) (lf 7315628109) (lf 3187075) (lf 17046839422)) (node (lf 3288719399) (lf 6241869853) (lf 3506485) (lf 819290))) (node (node (lf 1695919) (lf 34638710399003) (lf 62129722662989) (lf 3473779)) (node (lf 6241624093) (lf 4765294659) (lf 25233924152) (lf 12080701492)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 3178765) (lf 109962437656616)) (node (lf 11215841098488869093392) (lf 1826911) (lf 3162439) (lf 138553901154406))))))
set_option maxRecDepth 524288 in
private def p2469411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f418b851313b323841d649d78d1a188a4eac4d70ada19ba4e9c68d0c8d167e346859e939b273435549d18a9e141a4ccc47d11be266428946078d1a181a4e7c0f90839273632a844293970b542a249c9884a11f449949c782ee247a4e2c3170769013e025804f07f5216e42d864e92d7024c048896a938711f449c49b38126024423d89b309d1270624e8472937f0b0412049bd8cea19ca4ddc39f067126e627b8903075925ee201897a908f0244047826d108d163e2c7806e927324e427b49b7914a13da4dac3530699183e349860f069925ae24e896b09d526ce256874e936301bc2c886670b6a04f24d7c25505e526b612884fa935712fc3a7495984a6256439749a98a9624624d3c4f70ead18f631f863c8a37229428d49a58eae268e2a78091011e0b5413082fa93430a7428b499f85ba14fa4cec47b133a13aa2b6c56d0d32144a4cec4af0e9d266e27c847d1271266641f8696932f1a943364995852e0bca4c9c8fb0a2d264649c84f8917722ec34e498f893e25ea4c6c2cb0e6d262e20e85171313228c31b4987811e023405e826701b9261607083d2930711ec2904981893a14fa4bfc549125925f60b4883891fb0f2c47e497b8aee14b24bcc49f0a5925de0cb84d88adf15bc27b497581260234196845f078e0d1a4b9c3c70a1125c6056822e92df0e7c20d46538d1a194a439c169045621cc41e496d925e13f24b5c48f0e9d2586125893f8a9624fa496c9610e9d1a2e048808f049624b22b7c56f0d1525a6160853092cf0a5c28b496582d208ca4b1c16910c925860498091095e123c275495f852e14924aec2710a09256e09c84209227244c21d495981220234125892292af20d421d4955831e115a4a9c18f08a925462a4852090332064323494f84b608e24a6c39f09ad252e1cf84de9293024404681890351251e12a82fc928b0c5421c494388f614924a0c2970471158634a85608b1b1634037493f8122023c496493d815208b22bfc57f009124ee16582f29273206c3454937859e0be249ac0ad075d24ce18b84388abf21f421c455d8abe1572498c4f7015a24be3488883075d24b616a82fa925702b41164929862e10e432483ac8cd301bc25585930c6619a2493c6930c1d249612e8923831206b2445c2bb1115248625c818d08a5247e12e8240920f0cbc483449b809a013c049849b09dd2476126803101a1246e20187e692330b542a04917856e08ea48ac177033d230e087836b1185244e41a84f69223055411c490f83060912486c68909ed242e2bb85308c1319d430446a3893a1a8a484c32b0789241e25b8450920b063c12249038c421a22480c17708a523fe133850691fb09cc28348fb90de1a5a47cc3cb0a1117be03782c70b22199c2f748c786e6231a2e2c2690b89224613488908b2b0aac11c456b80de15ac2ca48f78dae23ac36948f584c21422479c25b0a11172615b85228aeb15d42e448f1894e14b22e1c68d0b8523be471851691db21f441e48eb802e005443248e9892a13ba473c4951185239616a889491c720642ed48e19032188a46fc49f11bb109422148db884a111a46cc425093e111246bc2cb048523560c484528d4714bc2bbc6a30aee1a1c27b48d3899214f2468c32d08a1221e0c48886919f14b44378634919b0dc41a6462783e602022b7c56f0c7115ce31385170ae61a82465c4590a0523262038421118f0dd429648c584da141a2ecc69b0bb1191634d86449187125c02e48c189f6034445fc6910b4318fc2d0487189f2127c43848bd88ca140a45dc4f9117315bc34545a58d26169243ac46b10e90dfe298837f0a5d169e34a85a6916f11f441c48b5856e095417b45c584160bea2b8c5710b8922ce15682909163098412148af88c222b613b8504915712d429f48a989fa229e28b88a58d12228e34d8698914308e411e82b50169227e0c48244913b060c006489b802e004c1d8489984da141244bc4030a61225612a8242912721440cf486390c61712448c20b05f917862ba85e0911f09dc10581ac911b1a2427d488b85720172444c4fd0d121a6c2ec822e910f095c12248858762220e2b9862691031554283487f887a21f61d886498c9219d4312487b845e21e6313863f0bbd21de30286218d36188243ac2710a1121ce41785dc90e314bc343886f8d4a1a8a436c83f0d0d21ae345868d0ce121a61ee851690cf0c942214865884a10f2431c6750d1d16f634285bc90c3155442fc2610a09217614385e38aee178a42dc5770d0e13f242cc47b0a96147a42bc20f10ab0054009822e90a70984283485190a21712305c5730c1521462b8868f09f9213e136884d8ab21412425c32d08a9212627e883390661762423c2b705f9211612d824490870adc2904841841e0a74115483f8d4a193a41ec317087920e6212843a86cb0d8c1b2438f871e20e241dc1b908f106160c2846108a920e60fb808086cb0d9428f48378976152429e48358c8a20ce34d86888cab19d432a483181420eba417c5710c9120b618b83ac9057029c1d74827800e05ac41341db88ea11e40ed836500b916362c685818092158e2b185808abb15740034829800e209e024855d0d2615fa412c58b0d261862411c49309220172410c2ab0521207e003806f0ac21a542c6481d8b1a01ba40dc513103315bc34e481789e613e433c86a50d0d) (ReplayFast.packedGroup 6 0x295612f8a53817a090a528c29902ca08aa527c49f119e25ba526c11307f5292e05683d9075d2926353852c948f17d44864a45858a0b0c2c64a43849e13ea520c4590a0928fe0738828947b0e7c19e450388be140a51dc08b010e108251cc743001618aa307c6cf0e161d043c187e702d2093c27d8a310d1117de18e860f0bed28de1e688fe822f083c2fa4099822e026407880e88577147c29182bb104528d623d851e946704f42b485b48c2b04f41a686150b6928c610786210bb217d411789e3084e10a405780a7053215742bf83eb145f0c641d64a2d869a15943094727884e1c9a515c6f50e52285c3b54a298b6204f250bc3d90836107446385850b6a04f407880f707a60ebc4eb862e8e3714c450b86390c6e176c2f3871b13c5285e29882c3058a083c20d841d118e04dc40e82f70c220a5c44589e3069e175c2e7859307a22856213834c93e3169c40e48c98df21af43968531058a0b0c27b88b387b21a2434886210bce17d431e83af07a60f442138429083602541b8881e8e4f10a440f47238c220d3238fc41d11920fac2c6471b84fe0f4a38bc3dd0fcd1c4e1c1838d068d0a560dc82948e1b1b8c38e875510161dd420e841b027604e4384c39d07321632381c3dd0fd506360c684568dff0f743f146f78dee200a37dc01d003608f2014c08d00511bde23e87ee8de70f743ef46958d2a144c28a829d07ba1e62374c9a10a261b7623e879a8d6f0a7423e869b11c61452358c02b005a091a352c02f005a115a34dc1691081075e11e823b03ae05ca34ac6850a251a4e22f85088d1b11cc0e784788d0b0f743d6468382ce20e2339c41f0ce6137a006c6e1001919f6366867c8cf71ba433d46798dca19e233ac6ed0ce9199e36e86668c831b0c320463f8d7618fa319c6d90c6518c635f86308c5b1b14316462b8da218aa340c2cb1165020635b80808be71adc2f9467f803a2852014c019005100e600c80388077006401d4011810a004201ac085006900460108010806b008401a40818d620202005c00b0101003638d800c8cfb1c24006467b8e46003233cc71f001919d6393800c8ccf1c5c00646418dfe003231fc6f7001918ce389800c8c631bec006462d8e060032315c70d001917ce379800c80f301e4006407780ee0032017c02f001900b6016800c80f701ec006402b80560032024c5f30091001e2f980068be317cc2f8406f8c6601ba2c2c6670b0915a633385688acf199c2b346158cce18522b2c6850ac916e634285b88afb1a142be46118d2a18422e5c6950b9517b634985ec8b2f1a342cb45f58d3619ea2f3c69b0c59179634d85e48b271a942c945898d4a16222e7c6a50c55027e2fa809e8b5f17d42f345a38bea168a093c63f024d16b631f8630839719d40e544f38d0613ca2ccc68109e5165e33e84f28b2719e427945918cfe13ca217c641085d072e2e781ca824f16bc09341018b5a040204fc599013d16262cb809e80df164c03745858b2201ba024c5890091160e2c180488ad3161402440078ad2001a2b3c567000d15962b280069187023c46149ed884a27c224dc0910935142e13d850a8653097c4f642018112080209ec087027905b600a816c82fb00940be417f804a05fa193c027064d0c7e0138328863b005c18e431b802e0c6a019c017063d004600880328743022c1d04035802200d2058c013016128560e68a14930f155450b459584da1652423c555108d00f61e58986805300a401e43a781260e9a1d4c093075102d600d80b4816f006c05b420d8122083201cc029007100ee014803a828b023c0a2438f805e0e3a0c9c02d032505d600e817482e700740b94129811e04a2513c03701b9289619784569447123c290438589ce0e1427743338666135a44ec2cb11391a6634c84fa81bf00dc06f45db8d1a176a081c10305ed1a6634c86889187148446185229443208c290458b8b1601ba50fc3f3054a145a50ec4090a6102a605482a50459161e02486330b0d286e1ee87ce8ce719cc33a863a943310943e845618ac2001a0ffc1ff0ac701242b185d28bf71a142fd45f98d2a17e250bc2ad0a41142e23583cd0a1528560ab8174942705641474a1186421142507c3dd0a251a6634d86990a29283625f8544941711ac1e3850a904b0e84412806e941306e414741298252040c0a24a0788ce14124cbc2970a29193e4cb864e940b11ac4b94a0388d6142244ec70904ba0904366889c94031f5c4ffc47d0fa10a5614a828f020e076a4fec2ab05e517fe34985fe93f710ec21f8427063527e60c4824093e7063c124449980b2015c24c49cf8d3a18e41f989cf0a2d0bbe17782e7048127c627c886d088d27b616980bb048524a6212892892a3119c4ae467b8cf613ca313c02d0c4d22b623388ac925b15344f68951091e24b44fb89f30a8220dc17089f093ef12f44fac2df0a7d27ce208840f13e122f61e388bc93db27b425e84bb095e24b44d4841113e31c5c04049ed925a153429e853f081e10444f649ef86d2147a4f6c2d705720aec17280810d62239c02e851f13d70da4275492d8a9a24b24f4c2e1082215024f3c4250ff1162e349858a93cb116c4d946638d26198a4f1c20f045519261d686490879278618b833913bf21dc1d649dd890210ea40dc5470a79191e21c881b0c8d268e4d1875e8c471a3431183ac93b7)) (q (ReplayFast.packedGroup 6 0x14541fa83f70afe183c0e0885d0bad0dd6107869d0d2e176c2f18289041e29d411680a701d5074e1f689b7134103be20e852d083604dc1ba82f705f6162c0e985b1057e03bc09e4a8f87da2684350863d0d2e21bc34e88b90bb6275c16182c5041e0a744f18a750c1e2154116815f014e13ec38e8755061f0c3c53ec40714f90c3e2c5830f10392a36384841a95171e8424f879c950b0c5c19d4a7f88b6234238fc4251079177e2c5881d0e8625b405580a5061f15fc18785608ba310a421385608af31d0c49a44198bbe168444185dd0c1202b40188317105a247420c833e837705640dd456782d21fd21cdc4fb0d1217643078a750d2218f4343886f02be08a454282c5058614ac0cc428d831e00b20ccca7f027a1c7a0a6c20f09f61a242ec822f015a029c3078a7510aa1a4431e868710de1a3c2b885e50a5e14c420484071506159c2c5881d0af216c42e8857f0b4e1d0c09e80eb08460a341cd839d029a004410081989513021404481a29507078c0f5819a885f17d41d88303085d159e27d86890c422a0a114c4fb0d0e21bc2988407081214bc34485d914ea1794310815f002a083c2b385e50c4205940af8169002a083c1f587430b0e20742fa84a903ce10bc181828704520ec22b3ca810ace0eb418185f48acf159c2b285ab0b1e03ac0f3828c950f162c40e857f0e860c641da4a8589f61a242ec8a750d0e21bc310852d0a5e102420382c31507162c2c7881d0afe1d0c18785651503029c4b6430f861e0eb253fc5b10b66162c3a18a7d918e106a53dc63712dd00f601e872a94f329843b84a77862e10fa281c3c70a0507ee26c84d703f61c2253ac20f053602bc1164a678b4e172c0d9828b012a03aa52ec031067d294623f839d09ad28560b4842512fa12a452e48b3827a107a142c1691092278a0e5c169087d000600087a70f2e1dec36086fd0e621e640e587a30f360f6420184f70d121a1c2f3886f07a614c407282c3050622ca0e5c7970f321e6c1ec84030e621bf40e583af0c3e18842e7886f0c6e0f4c1e885310a5a106c072837905860a0c1a8856b0b26185c50a41cb87b2100c39886fd0d8229440e5853105060f4c130862f0a0e275c1e383ad062e1e520e5c217042a0f6435486a70d561ab44eb85e70c7a0eb41e983d108360c4418c8317050a038c14083710aba18642bf83a102ce12040fe81ca94a30f6420187310dfa1b0452885310a5a0b1416182610a0e0f2c1e387630f2a029418b83ad0c3e173c2c983d1084e10a41bc881e94a30f6435486a70d5a275c2cb85e70c7a0eb4213842907a60f4420d831901ce0dc45164a3187c228ba20bc4ad08a1000600086eb0e4a1d743c887dd0fd6105c409824f119713ec34487f702d228c220bc7dd07b21e4420b87f691930f64107887b126a057c0b2861f0c42173c2c9863707a60f4420d80e301ce0c1c1a88828882f083c0b48a7100cf29843bc40019192105c000840300ce1f3a3a1c3ef07d61602368c24f0c1f083c52840019192093c36884fb0d121a1c348886f0c7a0004033c7df09ea183a000c53105860b1451d85e70c420f645398a1707a20eb41d7841d0002019c1a980af0c291b46464824f0f9e1f6c27d86890d0e17642f3886f0a621b443e8471b87b61602368c6cd0e7e093c0b489e304fe1f5415d83d707a5105e20b87db0fd22044201871b0a6229cc368471b87b21aa44eb89350da329843bb441791961b4420187cf0fce1f7c201820f02d2105c5388a68882f100c20b8a6902d21d0438586cf041e09340568a31045e16742eb891d0b261efc21283c70a061f82368c20f0e361f3c36887430fce098428387e307960f1c15d876b0f7e1f7c1eb824d015a05a418b822f10f20ed238dc53105821c6c3ec8a7314aa1dd2515c3170fe51c6e29882c3058a083c38d83d91456299c539c3d9041e093405689350c3e18a42e785e107a609fc1164a2b82d2214c1e583c714e228ac3b386238c720c5c3114a71849a21ee056887b12691c6e39f86cd0e7a1c1c130850707961da412687d505760f5c3e88531058205a438d48cb8d5a18f435385e70d52275c10788cb0fb21b8c38e87e707b2100c2cb893514df0f4c1e880e314d7039c07287f3119b0c1c2148561000e16cc30b813d083e0d4446648cb9196100c53548cb919629ae53587ce94db0fac52b4a6b8e861b4435489d70fc60aec1eb893514d329843b548cb8d52275c46587d107b224d4533c85307961db2532c96f0ee5232e35489d71196092c126850707960f1c3b4876713070f6441648cb82d21aa42ed89e3052e260c35485db13c60a6414d820f045e2154356863d0d4e10a421388cb07960f1c51d8a67015a2992533ca3b0e7e1b3438387d50ed21ef415d80a307ae159420d839b0b05232e21286a90bb6083c11788550d5a18f43538507119602b413c872914cb1bd451848cb8e7e1b343ea87d30576232c28183d714c71f5c4b787bc93071aa44e989830875232610787810f06298c3c685770f0a100c46440d9817a0362531c78308061e041ec86f90d7a1cb41078a630c3e173c437859307a60f44298852d01ce039418382c306f2163c3c284290ac9298e532850704f2298a532c3cb14c70ebc056876094c30f2c47f4a5f83be162a52ec43d103a0d742c04a5b8e921c442c64a59827a108a52bc39b0835) (ReplayFast.packedGroup 6 0x2f41e580dc8d270f3434946358b9e18d2399c24d0452183c2c0471b827216321c0c381075117fe2ff83268acf159c11741d390ca1fd20e0c20f05322a6a032c06503a61e3438d824d0fce070447d471b8f1a2a3c48d87d883a7019438d824f03a61e0238dc0650e362a9c3c1471b80ca03bc547871791f61f3a077c3ed1175019607780010aee1e3438b824d00ca1f6438e86e30d5a18f435385e7041e1f9c1ec8a6f0be91c5e00080ef0aee1f643aa871d0dc61e34356863d0d4e179c35485db041e29d403287e707b223242fa83d114d60f4a384c39f14b916c61ef85b081f70e7c4b780fb084116c607183d287b700c419d439b8e1222ca14dc0310e2d06660108025033e05a43874165804e008451e8704829b2a6414540ef841e000403285310a5a0b1416180ef0f1e1cb437c87830f1a1e041ec85570f16128c393861112620662077c53105860b14296814d049a05943ed86cb0e7a1c1c3ec87cf135a155c07786890d221f5c2ec863d094608a439385810e120f6c20d41658a6229cc0b287e707de0fac1cd414d8a6214b40a687db0d961cf438387d90f9e093c2ab87d7094613e439386890d22176431e86d105360f7c38d429b8e0e1cf4365853105860b1429684a30b0a16d4107884914520a6c116414d8a6205341ec83ef07d61b3c38587410fce093c52188b90b61053629882c3058a14b4107814d10221f9c38e87550aae202c2518727085f18440ccca170c7218dc4eb85970bce0eb41e883031369053652181990d2218f451d40658806102420386cf0e161d043c187e90f9e1f9c03280ef14861ccc0a6869105861c9c31e85850e8616d42ab813d0fca1c24211439b815a093429882c3058a083c4d680ef0d121a4431085d90c7a215c1178a3b02d2057c1cd858711e210ba424c13d0e121082386c321067a1ce2032c40708120e6c1618064829b093c52186890bb2215c0a64165849a14c416182c50a5a083c056859f1092204438e85571016128c393870d02ca29c2386c6e3049a02b42cf80c10e1a18e44eb857890930934056859f135a0e6c348863d14f908a6107829b12790196056824d080e102410789ad07361a2403285d9045208ba2cfc08b010e021421180d10b3e18e21cdc0ad049a083c4d680ef0d121a4431085d90b42215c117815f0bbe008c01080cc833314c416182c5049e03bc3998a430d121a442ec863d10ae066420e841b0e4204f42ab85b30e320e742c0414d849e0e6c0a64733849e13ec4198a7481df093c42440678e122962000c00100ce1e9c07787968e4f0b14161881c8e2f231c1be833c8d07122434146bd8d5222e434ac4f70f45185629882c3058a145c289841b14fa0a7c1ac858c860f1cc437e86c1058620742c0827f853e1454244879a81df1cc4360827d07da1e6420180ef0d521a9c35688a30bce18f434a851707a60f440e4835505420a0402485970c2e0c1c1a68371083503be3cc840307da1cc437e86c104fa14c429682c505861e6c30a86950a2e072407782a104fe16041e9881d0b9e18d453e46158d3a1a5c2e783d307a2039c14183790e4e165a0a5c73300161902077c4870f35019e00080ef0f22019c3ee40ef84fa0004287814b0c2a1cb437c878307ba23ec4d082c1058a0b0c34e86970d42275c437863d0f02100c125893501dd18560a58001049e093430a88fb14d21f9a30ac14b049a093c125800105860b14160827d0a1e07041a889a10d3a1a5c35085cf10de18f453484030a5a185439e870701dd185620189d7058a083c2cb83d107a60de418380e3075a107420d83570c290d461f68a1a83830b0c162820f0fce1c5c38e87550806268434e86970d42165c2e7886f0c7a0f441e9852d06f20c1c071856b0b0a185c2da834d027a0d4420f414b841e000414e81c10e5a1af437c878307ba100c47d89a1058a0b0c34e86970bb6173c43789e3045a14b43c080a70b2e0f440a58aa4838307040004a29947629f420e858b01ee28a2187c40314fa106c40e858106a20f420e0c20f053a0c3c47d86cf0e161d043e783ed13421a5c2f1886f050e14bc298837f03ce10240e048fb87ba100c4d088fb0a61246e1f689a10d3a1a5c45c886f09f6246c298430f861e1f3c1ee89a1153e1a7242ac7d3093e1f5a187c20f053a0fb44d0869d0d2e1a842ed85cf10de18f442a89e314ea183c116815f014e0c3c201852d07a2165c1bc830715521bbe1a6861700921bbc0034aa986a2106a187c0a707da2684350863d0d2e21bc34e89d705860b143858741061d2a3e54787cf0fb22a9e1ee88ba954b0de4183881e917722ec4d0485d824204640674285823a21720f2c29d050a1fda0d9c1e503652a8e00586309543002c33c4a9f8bb61a6c3e840a9943e238c0544a5787e2295a54ec5811466207254dc16504612a660af81b29467101c53e88c707e228cc2104a9789f61d5254ac0bd01b52a4e16182c5041e0a742038a6710392a4619f87388b630b0c16284fb0d1217643078581103a101c2d8415182a205fa42ec20f0c1e08b42b480950b5603aa2d8c6a90c7216cc2d8881c9093212436845b1918e04f421040678b62093c1268067102516c61f689a10d3a176c34d87f682a7083c34e86970bb6165c2f18289050e054c0d9804502ca03ac1bac0a704610706107829d0b0a162c2d583751342))) (q (q (ReplayFast.packedGroup 6 0x167e20588f08b2312b4229458581160214548455b815a26b4419822c8a5726dc28a44db815a0332078c58701e112961f383e914890e6e34b85cf07a1036612f80d886eb220c2cc430f90f20ec2183c82f0b210c0e04585dc85370b0c252852e850f2a240b48744850b068c0cf81df0401054e024861c82a30c6423f81ca80df1a2452140018002054c2ac80650f4e054403741fd83f603ec2bf81c187e2120c28940fb87e60a8428b406f80de01943d081530f4e1dec0e08331073e00a407d85310d5626f40fe86dd09ad07f63d085310d4e228c0fd86ad0c7a07041cf87310dfa1b0425284a303fa1d8c13c88570ec507f61cf896f14ae10841f9871a81f701943d3877b00de054c3d081c1073e1cc436082c104c203ec29686a90d4e1aac3568607114626f431e81fb09ae120c23e81fd14a61d8a0fec39f006229744b7833d05fe0fcc1f68033806617ec2c140fb80ca1e9c3bd806f02a61e840e084a3073e1cc437e86c1050a1a7c35089bd0c7a03ec52b8a45090a07f426f42858dfa1cc425186c103f61ba41f883f3148909fe31c89cf14ae15fa0fdc29f03cb121428a41c18f2a070429886a7114607920f3c8d908fa25dc41c41e58f2e0fb437441c18e621bf436082c50586070429686a70d561ab445189bd0c7a23240f283f30dba07ea0f2c51705422a320e0c6c3093a127c3ce845f051a114a0a9c06f0a1e01943d380010ab605440a986bd0a61054e0a8815283630a7c28a415385860b143d187310dfa1b043bd815309ee1a2434386911172228c437863d139e295c0d884f70d2218f445c89cf0d0e21bc34488a314ae14b43478609058a0a6c18341538ef61a54343886f0a5a0b0c16287a30e621bf4360815304a613dc34486911172228c31e89cf0c2a0fc40d8c27f1539054e3ca87a309f21a4431e8689114622e439886fd0d82273c30a83f102a6129c13f8a4482a71e7422d815282f319ac2554153893a2342037c06500021e942aa80650f461e5c3bd87a700de094c27b86870d2221bc31e815280df01943d187970f4e13ec343869110de18f4037815382a6054416182c50e621bf450b879882a70544298406f80ca1e8c3cb87a700021e942ab87a100de0546201879881cb10b40bc844480df1dec27d86910c7a1a1c437868f0ae21a2431086450e621bf436085310a5a0b14161849f094620742c785bd0f3601bc2ef874302c210a420d84d3087501be0fe848102ce066c0a8843a80cb000410780450dd61c943ae879100de0a74072881302a609342ac880f0fee05a423e85150d3a1a7c4e985c30bb626f44be81cb087608c4400842708521f7418b831900ca02bc05387cd0af6159422f80110b0623240fe849d120206720a9c79101ca204c3fb86b70ab2203a0a6c13701d718f420f40e5849e0792037c045000220542aa80450f221d7439286eb1026093c46587dc80cb05a41ba85d0808b019400080e5008a1e041f689a10d2e1a84437863d0ab21e2c03784030f0501be296896f093a127c3bf88b30f0d01160728065000201142ac88fb053a03ac20484070e2e0fb44d0869710de14bc3858741041e1a5c2f1828703ce01bc2c285cd0b56054a075c29d0a621a9c45189a10a2a0fb450040a988ca1422033c24d125501162ac8045080602a41a887cf0e821c2c20187e5041e0a744d0869d0bb61ccc34b85e313ae101c16182c50e4e163c2d383af014e02bc075828b00ce06c42b2859706060eb2033c20f13420a7416280af080e0b0c2c285b50d3a176c39986a10c7a019a054c29d041e09340a680a90e0e0fb405689a102bf238c116414d8e7a0fb4056859e8153083c12680a908060a740a689a10d3a1a5c2ed85e3108208b430788ba829b083c12680a90a56101c1f883ed082a1b2c26d87d6808b0534130815f0d2e21bc29686a10c7a17940af86a10c7a1a5c437869d0bb60b0c162804503820d44514404582be1a8431e830f0d2e21bc296820f053a1a742ed87330bc6275c4e98285008a0e6c2fcc0af075d0e6e107829d0bb61ccc16182c5146626c420e40458a5a083c39982c3058a1f5c25187270b0a172c2fc85b5073625bc0238045083e134c3e8816913f50a161f982848bcb1c1c37a871907da127c4b787110d261c12187c73d07da197a142c3f107da291425187d682bf0b0c162829d1342287c28a83f107da1b2c39e87070fae12145228569094616d429686ad0c7a21220a6c2c3058a0a74107824d0152053434e86970d42176c2f185cf10de18f43998841045a183c296815f015a1cf438387d709461c9c5228a6707ce0c3a0a6c20f049a02a4161829d134214541f883ed07ba1b2c39e87070fae121452285870946173429686a90d4e176c2f28841050a0532466c4a7064a273447848c983fa121426c47338026005411845dd8112137226dc727148a1ccc0fe84850bba26f426d48bb82be2a4a32fc08b010e107a2b3c96f0f7d03c632f848a808b011410780f701e2053411840e580ca000407285550f1d039603280010aaa03943ed442f84ce23e2072c6e70e42083c3f4840307b210bc35486a70d5a159c2cb85e70c7a16c41e883d301ce039446687f4885f0f642018559101a1d64390842e90af108409b88568acf1aa42ed820f049a02b42b348b388be2342217c20f0a6214b416282c314e6128c217881c90af) (ReplayFast.packedGroup 6 0x188400483cf0cf623e432080ad14510f3e45186210daa006c004801d07da29c44e28237015a19020a8c0d502a2090c05e83ce882f07d450b41518666002433c84ff0d0e21bc53f40d581aa1b2419980090cfa1b5400486fb0c820c5c20b863102d20544325864d110617841d683d707da19ec2aa89e30a45054636a831700121d0c0fc81cb001a02bc053848102a1105e36a83170012014402a85ab136a18cc00684250cd6105c4e484390cf611ec3bf44178daa0c5c00486fb0c82192c4418a990c7e0c3e05683b083f305a418784f11079035636481f90dca213400483810cf61bec32086d50d7e18c4199800d0d6e18b446b82cb00a6105c36c82410322083406a8509077e114206ac49d0daa002437d86410d7e18c40b4824301aa155433d847d073e135c33889d314ee1b3206ac0510a1a0bec09580d48d7f00242d589b50c66003420bc66b0a0907e619986d50032002400e84ff0d1e19540fc86bf0356061c0c486af02ee18cc00688d9084a28cc37684450486127454741f98036007453786c9132e0ccc27f868f0c1215c4344864503f2002436a86c9062e19f20fcc6d502d200240e5886508f61b6433384ad082e114c19081770672066c1ca81f909d1265e004800d132e19f2186c30d084e10f24cbc3330daa13fc34488a30c42191400d8009003a0c5c54d81cb0d8623e411b89970cf52a6e36a8317001211f4240867b11f219041d880a7015e0542548c32306752a3e2a28135081e0202539c5490a81296627f833380120ccc33e466b8daa00242aa854f0cf6049437643338cd61a5c4378a8f0012092c335869d117213dc37286fb0c821a5c43786530daa18fc12686bf0b5626d452c8633001a0ccc376466b84961b540048a730dca1bec320866b0ca21a9c54886ed153618fc12686bf0b5626d4319800d0667127c1994a9b94e61b941258a9987961c6a548c24b14e61b9416a8243017a296612582d50482090c2a780090df61904028863f049a1afc54c81a505f604ac0a2466b8012092c53986e50df6190454886ed05aa153c121866b0c7e093435f8a9b026a1502335c24b05aa09042a7866b153614fc42bc00910ae296254dc24b05aa09042a781870a8214fc549c39101012a465498009049629cc37286fb0c820b2c3628a910e2e19ea548c5290012092c37d86410aaa141454880649527002412586fb0c82090c54d8a930c612a6e53986e504961b5400489f9152218cc54d800d024a0e0433d4a9b84961aba54cc24b152b153c2824a93849a02f435d4a33803200740d581770daa002400688d914652a4636a80090b5618cc21286210c8a092c23586c9062e20f437d8641044f089c1d845ab8032007423085aa94e713dc53986bb0d0e21bc547c24b151b294c53fc00905820b54376862b8a62100c3154a738496006c004801d04a21b0c47c82370cf629c614b83ed0a2d29be11e86c28233046408d853094d7097c534c0bd11ad299e0f9819281ab03540a24a5983ea064a51ec55111c5278e14b82ad13c61b12519c2d50dd90dce2118373074128a618b83b0943b0f8c28b4a1b87c60eba04fc0a7013d0dee1bd844290af132442b4a1783e211d2500c4270ac927ee2308508883302b420c49cd8012119422f86dc937f057c28a49b588ce1aba4d8c5570a41266624381cb12ef0d6c2894957812a03a20f2c2a303c924f6201853107a60b040708290925702b435a800f12620ec407f835b055215a42f5491b87ea144a171c23d05c608fa480c5690bd60a9a47dc2ad051d23e600d801d056e08fa475c54b11c70b5429f48cb858a287245dc2510ab521e625184070a59215e265808090930a7434c4841830e0b4412348279146209c2894833839605a41d5c3ab045d20a62568a7e904f18842fa843107591abe00c801d0d5d1ba60b4895709f11abe10581ae82a305a435a86af001e0544374883c8f0f109c214855c883305a420c822e861f05a4187477f87f6147a187c317061e08ba3a1c00908b2119c31989630c611cce1e5827b0a0d1c6e00d801915291b7636e800c8e2f0fb44d046e9884e10a441446dd824a18ca1c0c5550a090d2600f801900aa0d141c083488d7b0c5c0b486488d2b0c6418888288d27164c34b466b803600640a080bb01ad197e322866e8c9f274c2ed85e58876178e278822a860f0c5c1838438882b058c413433391b214bc0bb89be84430a8c244851483cf10a410885f4824b11f4212849f03ce14b409284431332194c338841509ad049624f81e70a5e178c296842508fa0494338866f13a6194c4518839087223ac46c85130a2a0d6c07f81c7066605dc45c82c109ee165c3aa82210e6216d612d82408667009c2da4125893e079c296837b0666009c29785e3024a109423e830309ae15ac30185e5087220bc34f84150a2517961bd81ff85fe0c9a0f3c49f084a11f435486a70d56274c32988a3137a20e421c88eb11b2079c2898515060613640e3835b03be03fc0ff4333893e109423e85e50a5a1aa435589d3137a0ccc21c45e58bca17ee20187408bcb127c23e894d004e127c212847d0ce219bc33689d3114621bc41c843911d6144c28a852f038e0c5407f85e30b6b16042da45e3893e11f40f481e111b2193c26c45dd881e13242a245cd8a9e29822dac37b024a20722d5c18904ca06aa2d3c00b0055)) (q (ReplayFast.packedGroup 6 0x1a6414b86a4904b0ab4352c091011e097449d40d785d6023c046804b04be02f405b80d685d71cfc01e87570aee0bac12a86a485d70bac3ad83ed0e6e1bc4041807300e21acc03a843f0d121a44451863d01f618542018a38887f00f44d342eb811e0adc04889af087e0adc027804b0b920bac05a823a887f1cfc15b804f04d608e411d815d0142250c01e875709ee1a24310864501260234514843f10721cec184874b07920cb41a0477f809e250a01ec03d0e7d1ac62aa885287d3156445e403d807a1d2c1f4875b104a0fb4289869d13ae20b44ba873a87d300f43a58555115e211c2948091011e098417e82ad0efd00f6130803d0ea614a442b875b108e15541f48425009e024404782fd055a1cdc282800108d61cec51a865e807b01d4039807110ae1d6c423814b0aaa1094048808f04c20bec17e86b1052e141445684650e5e1cec439824d0079215e1f4812507da1d4c2ac82610122023c17d82fd05820a5c4c9852e87d310940498091093a127c1f487530eb6156427584ed08f6119435f873a909b0fb42894835863226e2419c4250889209623e875308b226ca411c15502e51dfe00087368e8712042bf43e9893e1d4c2a9896a835b06bc0d6815502e90f9e1f483e70b011a9616586a48e370fdc28b46fb87ea0c4c1d646ed9356115a372c3d10a260d2c23d8472863b209c18e46e184ba27e236ec8e1143500d601a80d08db304e420e46d58aae1722366c93f0ebd1b2627b883508791b16243851282a7054c1d046c38c360e82323c47d0c8d197e1cf831709ae197c21c46bf87da1ada35dc0930122267235bc3170c8d1ad6048808f126d0afe17d82cf057d1ac6107898c8d5f10f4278822e8d4b024404789fc820b0b2c352810510411a9612a823a8cf7082c2734679848a299c121466b8a26145c24182a10afd16b62d686ac8c9b100c27b86890d0e1a444bd89b90bce21bc31e8319062e0f4c2988a7d083604740f688248563148c28f82b1082d19061e782bd0a4517b62438944827f15642f682f7027e01722f6c55904120bd2163c2c70bda15fa31fca57083610741cb80f90b1918ce2a584cb13e918c62ab820b09dd10ce21985e28b4f1cac005863e8a0305dc3a384610e9611ac39d84670ea6169c28088e28b4f11ec212849d088a194c338894c801300242d345dd80122882146c00905190aee00482ba852b002414a4079801201e203bc00900ed00ae004802a8bab0024358407b801201ea016c009005900be004802e8b570024352455b8012230a227c0091141105e00488e6882b0024445405d801201720edc00903b50f3e00488228693127422b4343862e26e2199c2b7021e148a11bc10f0289078e004802d0056095412241ab86320c4420a41a582f62a0c22240d584ba0b2c4fc408182c60844117405585aa0974123405192060ec2006c0ad00a10026006800904be1aea004c00d001209543614053897e14fa004c0090cfa1b540068333001202b4130825d0cf218c40b484ff0d12191431085d9045e08cc278820f08760ebc0e485111255014618b887d03f1007e0188a90803b13dc00dc68710de225a00cc40d0a61003e2948000801b002406a800d0dda0b541218241001e007433c801b003214fc2a0813510ad00660bb82d506661b5400f8019001201542a880530c66064c4f6807f06420142029c349003e006402a83bd0a8a113c264805187520d0a00dc00d0dda0b5406a800f003a090c120801b0aa211b40c8844b0a8a04d42ee80808037003437682d500120354007801d04820144370845b0035014616a824109a211b4225853e803b002416a82410a9e2a5422f801b832607d429f400f801a1bb406a800f0dca153c505400f8daa002400686ed05aa27e43198425048205dc1218a590d1e1954222849d030e2a3a006c6d500a203541998009001a003c33c84fb0d1e19540d2846908c61b72007c6d5001216ac4da86dc801b014436a80d500a6003437289cd078e0d22006c0090c621b54029800d00a211f406a833106661ad400d800f003a13fc4cd86990d120a5c07f86451146176411b86410442266437481cb009213c421385fd10660c6a029c00900a618c20a8c4170325014e029868f01aa29640d5405389a2014406a83330012014c31682cb048205dc0a8867914b21a2434388a310de0f3c0f18640879f006c00e82ab046d078e36a8571105e1ad400781691332088450f819b0b0e175410081e303c214ba029c0d500a606ae3728151878e02a2029c0510daa0ccc27d86890bb21a6c37d86c280a30ccc004867b11f205443768051070219e427d868f0caa014c3628001034b1b5400c8009003a06ac357818902ee06940064053801201441c086790daa0ccc0a886ed09f61a1c4378a8d0d1e195402982cb0d020ab4147824103e205dc09482f705e6155c106800d0312069646c863280a3035402886e50aaa0f1c283405182a21bb400488f901aa0ccc27f868710de2a341e7805105820b2c362800108d2118c00688710c650146028814502a2002431f88f90c8209040d286c50ab619f20d2c053055a0a3c17b82f303e2155c0d2820c8ab7083c000855b034a26521e7c2d3017e090a0a8c2d51352054409a824282a30b544d4854b048214fc0fa8a9281ab1b24366800901aa19e40a8871b0c7e1b5419984ff0d12) (q (ReplayFast.packedGroup 6 0x115601a8aa2871f00d41228455071e114a2ffc0350c82147a2f9c463109517964bd83d9093e19322efc3e30a25047e1ea83d1023e255a2e4c4bb0a7916fe00087928b6f04943d045ab830e247a079c0f30ddd15ee43785cf0a6214b41e881ed06f219a22bcc6930a2514ae3d781690ef9140618b89ba801300d400444ed884a10e226cc1870481112e2578806826b04d4225445185be114224dc40f098a14f2228c4c70a7d0e3e099838e889b05a443d444b83ea065e01a8196883300d4208800b005a0ff6015824887f30d44289400f832a003a19cc24d0831011610c804480b30fe402c83fc866f109435b41ab802a06aa022c52900890c3e12786e885d71b5c52d41f184ba21020ddc1f103750afe01a800b0b55070e01a8626832f002c01641578b4618a2051c2ad0a45012e12a804a81270b042974091814208ea047c2b71361023620183dd0835020e051822e806b00d43a34075817a0964122407387da2642038c29d137d019620388f0809f09ec284404d884a1afa025c2d5048100d61758034807b055c0b94035807a1d7c01a854b009602343ad404b806a00f43af85510ea500d63ab80350e560244047804f0eb60194025826b05fa0a5c295404b807a1d7c03a807300e2052c345875b006a1cac02582750e5e020c446404b8122023c026804b057e0bf2041c5d91146019401e875f0d36020c28a404f8eae01d40398071032e052c0e1872f009e147c291847b052e024a0e1c0350e56098c0e141df8c420eb20c1c1830481070e01e86cc832f00f43af804f00d9024e01e875f0d1605a427c86890c8a17642f24065807a1d7c23e86bb0ea500d601a882f0d1e13dc19b403580ca1d2c212803d0ebe00d43a980930aa200f43af86bb0875024e0cb875b006a1d4c01e875f00e601c403a85510d76024c0ef814b02d21cbc233875704a2070a0efc1970eb600f43af80350ea6154435d8091011e0bac3ab84f70d12228c28a8297128d070e42486990e6e0a5c2a886b4832f00d43a9803d12fe1d7a049c03d0ebe024c04884ed095e126a01ac0350eb60bac046c75713860fb439f40838e6e0a5c35a4035807a1d7c02780350eae151c28f808308f601943a5803d0ebe01cc0388075029625f441c872f02ba0994048808d0a0a141c28081a8810700f43af804f0a8e147c01e875f00ca030412d88c50a0a0eec42285010b0e19e201ac03d0ebe258401a406d8a96172201ac07300e201d439f806d093a020c0a5803508f6065a01ac0650e9613dc3478655106626f4212893309ae13641cc81df0069065e27b86890bb21884027895f015a0c3c21b8232810701b424e803d0ebe013c10c885900ca1d2c27b868f0caa109422188330e7e26f441c89330872135c26c843f06220e640e1819702da17fc2db406d807a23ac3af403580ca1d2c27b86890bb202b404086910b42188437880830d6625f441c816b0af2177c2bd813900690196228806508960ce439d8451089a01b2225c44b08ad161e0aa844e8897063c2f9406588961124032445186721cec01e875f1356234219cc03d0ebe269419c803d0ebe152c2c343398e9e13d419885bf067211c401e875f097e062416a805508ae0f0c2a243398b7e1d4c3ad847d073e256427f868f137a182426b849d08a20c8419c83170e7d16fe2df803d0aa21d7a2dfc03d0ebe161e219874e887f10a40a4843a88670b5402943378eae0bae01e89a2858f0b5448f40d781420a5c11d406d865a019601e86ed0ebd00f6163874b00ea01cc03882eb029601b43978169007a1d5c06b872b04a210fc34488a30c8a1bc404186b300ca1d6c50f82211332079c2c1833709e2084c374856508fa0c343a989e50e750cde3598083007a1d5c03a807300e20bac0a580d70e56094421f8689114601943ad8221143e1914036872f1332160c0f381690bb21bc411785f501462802032c03d0eae01d4039807105d6052c036872f02d2035c3958251087e1a242ec806512e21cfa032c03d0eae01d4039807105d6052c294806d00ca1cdc156872f01ae1cac12884f10efe1ba2163c07500e601c4175814b0a5201b403287370e5e10fc344864512fa11ec163875b009e0ab429242c7887e1a24322807500e601c4175814b00da1cbc4be816910ca0d7421280d70e561a4431e868f0caa228c37880830d66287c110812503ce17d42bf80490426157430e82ff061a110c2538a15074204e4204842080db10fc344807500e601c4175814b00da083c16384250be90b1e3a5803d0eae10fc343886f00da0b1c465807500e601c4175814b041e035c39582510d12176432286f101220234041804d0d660974492894908c611740ae81750e761d4c117830d028e0a6c051881e858f0244046840711e214b43a584a3124a11743a9406d80ea01cc03882eb029610fc348863d0d0e21bc34488a301061acc39b88250eb6287c110833700d601b41bf8a7d07e20b1a19bc03d0eae01d4039807105d6052c06b872b04a210fc34488a3104a1d6c1108a1f032a1a4431e85a10d0e21bc34786550bb21bc404186b310ae211c24380490b0e160430e85bf04ba0b2c35289f9052e1d2c2198873103a04e420484210a620e8442e8337066a1b24223816302f921ce254852f03d220ca423c251108d215e01e875700ea01cc03882eb029609443ad847d108f) (ReplayFast.packedGroup 6 0xd6c1ab841a83fb162c0fe49b38e9624e24d8c96f0f2926be4e988b68de3153c42f46b78312099437841d78d6e075a490c9210015264e4c9852c92db25b43cf49ab88b2269e2ac885e934b1554457438787160e1c4aa40a38aaa028a4d1c7dd0f9a1e9c3c88779001a1fda4cbc9970eed26760ec817493331ebc3d887bb0f6a04943dc410b82160bf24cbc76f0ee604943b642dd85ba15022dbc79d0f4e1e942db879a821b0814168810c932b1b6c38a874d0b192636369870f0e8a163238fc2770ab2281a1d4c555039e028a1b3c7ff0e3e1fd21a3c347068a0d9c1d4487b90f61ffa4c4c3c704ca280a19cc7bb0fba1e9c1078338921f02f4487402b805600b4122410d85f60bd4086814482bf057c28b437586ea24d2226c791089a1de2333c6670fa525fe09d841c809f0f34235804e852b14c429682c1093a0a524b3c6211146259c4184977931225ba333c6670fb923a644687b890730b5c2a684bd0a7d09ee233827a8c7f0e94474461d815e0fbc1d74615890205ac41c42b58a5203720c6c2df0319073e0e78986855f0ad4320409f8426027a082c2af0209147651d8614899728ec30e4419947618fa0c5c25503150636265818c839f14740e74333881e1062007c219001d01c6107807085db0bb419942b98aae0ae248bc255122d0ce619c87f6874f13bc1c283a684f709ec282400d849a00324acc83d12b22712333c6670fa120c6418823a92eb109418b896a92db02b43b843398f4e1f343c883390ef125ae1ba83ac92c30c5c324495f901a127c40a495b862e1f32446c88d0f7524662a7891892b30574050823c911b22343da48ed862e08ec11c80a102ba23b24abc7af022e1e6a0d5c0af0355253605f800888730d6c21c49498f3610943ce487b8ff61fb443d83e6928b154448c49438dfe201a0d5c0a7035524fe3c982510ec924ee08b8a48926f0f3c2924225844a10f20d4c98f0ffd06060c081a89267042c086823a8ccf1f5c09287da892f199c2ae42b9892e0ae4293492b844a0142492c25d0307060c083491f844a0ec2481c903036312240d8461d8092160430e881d0742256a40cc6830912206245fc487117e206640c884c9227022c04384228adf15bc51d490381f6291247cc61907410786541852f03c207a40cd48eb8742108a473c0f90845238612a832b0317070c0c5417b82f612a4419443986be10e2276c8a30c8a121c4bb84ec8e37009c01284468d8b0a9438d41cd87e21b1201ec1cd007922fe18c8487087115de0e1824282470b042bb88be8237048c08d48d1849e094c3b1411b8236033a45fc75f0a5d13ae25d84ea851f0b2c147405d84d60172166c2cd117d230e1cf87bc805f00bc01583c4899b0e4426648bf840a0be245ec79702d21e02453c2ad0aae149a450c75f0a59212e25e85511095215e42b878e90fb21f43eb489f87da270a449c8730b19056e0ad800a911b04943d7419183220902445c26113a121ee43d87d290fb0fb4406487b87da1ffa42dc25d05e902ee05d80088d0b09443b845d58f6a01143d0428b8d0a1ee20e2c4dd038a135a0d9c28b03660a22083c25d0ba9040e08381028b7302b4028416d8b7205b234cc69908e921662578a3c8317090c120802b0316002242bc1690f49212e10284ea909309b411d484792621dc2420c8a709ed20963d587dd008a1e5a40fc4570e7d1dfe2aa8a60836b1fcc4098811036a1ff23afc7f9093e200a3adc7b7102601143d1475780021eea295c52b0f251d4e2ac88528e9f155c27541b5824a202a0adc1b502b51d2e37b880681bb037400087bb0f5e1ec409287b481bb00043dc405180a213da05bc0db01ba042c05b474784aa08e239fc9e70fdd09be11c823f04de02d239dc85b106519d600586748d3711f4489466b85a20bea02ec05d094a19aa333c2170b2514ee0718a3e8a6f1044207819689930afc1fec40f099214ec29b8419031b064412483fd07860632264c8e3057e104426584bf0992199a15fc919057e151434d853993e600b412442bf85be0b8429c84c900f60afa101c0bd04be091a0d4c20303511cde05d82468d3702fc34d472f817e0b4c12446ed865e0b4c16886ec8e57097444f429185960a42378c38f0dc1070e16981c304aa0b4400482448ddb002c01746cd8986130400445b98b72160a12bc25713f113260c7800b0992289235fc2b502891aee262854489b3095c26c46b7889e02d402b81728d6b228c50746b384a600c427f88bf01991a961298031112507460e8820c8d371324265800885271eac3e980d50f010756467841e839f0dac2aa81d505f20bd4087827900ba073c094829283ab0dac0ea805d02130424148420784ee0bd417b8207021e0172346c2d90a7d19ae059823a894b0ad4159805c881b0f644b641bb88f21a340dd440b84ca14221f3c47d0a2507ee3448687114621bc14d83e703f6128c205852c83f70b140fd84a50b1619aa1f3c68710de0a6c34488a303f614c41bf840d0b1620741f3866a8d3306dc00546938582225a345c2c1003904fe1658240806b00d409f42b1806a0ac22eec0350bb90aee01a82ba852b00d414a400b806a002a20bc035082d105601a8414807300d401c403b806a00ea02ec03500b9076e01a81da879f00d41e7466983922402326c03515411906059826b0475189e01a83cf08e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1722158c4c5098e00220e7c54f10a60edc48c41a38e261f72086c76f0fc2292c3ce40b58a6e133202bc55314c2043405a87ab00ae1f445118467117a1e5c22c87d30f0211943de873d0d9613443b48339049a00c41078425022e164c2e086510c86175c0d1817b087a183c1148201062a158a05ac5530596073c158405784c2154c4298a2308ce245c15b894f00ae208c42280d3016908de1078598821b154c511826105ca147c4298a61021a285c1b283690572090c1de80bf077e002411b839309c20bea15cca2308ca154c530892d08ce098422c80b513460b944c3851f07ae0b0416982b9093a12cc39f84950cea14d42cc896b11060bc229aca2708061efc5108798892b14d435486a713ae0eb44ab82f1862e078c3df8a4b0f290b9624a84e3082a156c17e42b98aa6148428f8a1705ca27aa085c4030f9d015e02d805707f60ae205ac917021602d4227414185e20504259874e867324b419c4a278efa083c3bd4a258fc21efc49487ce9447154c42f4a21841e1eac006876493d31eec10787a6889b11343d3499f8a9e267a170c2e10a81043603e810c916b090c45a812b1265242616a8a548ec3092c3bd82510ec21dec52982d505961e44022877c8cd7081433542278b26190c30f82271079078e0f187688b5b148c0a1852088230af4208449b8aaa0adc15d89090bb9105e24d845113d2002211ac5ad07a502d611a80b482170adc20b84e3021608ea50bc51f149a1482484c11110911cde484863884c7098c39b44b3896212cc00440ff82ee099c05e8244810326b434485d9015a120402880ad04a2020421b8083046603fc34a48df85a600221c5c475071611da436c4c114491c8e13c88808e270f643f54319884a0c4418c80170ca6236424f88df0b2e1c6c296814f0d4e179c1e983d1013a0ddc51646fb8fe2293c3e040d78c7218dc4eb88a310da035c50e40a384ee281410380a304ee09f437d87c70f7e1f2c3ca87c10556003c11d869d0142275c43646fb8c9a281c37d896f14da28ec36f880d1402275c34e89cf0a2619a450e46fb8c7218dc4eb88a30bce1c8c416889b0df6144c50e83d30e8a1c4a326c5290806193433a4a158f8e1f2c3e081250f85281e3f28a038a361f7a0a5c7fb0f86052c3f64a018f8e20b43f84411893214821b5c4110011081e02c82ad130e15541b582cb040d07f620481fc8e871d0c3ff46dd8fba1f3c461808c8bbf1b742ef4933926605124fec4a9058614ba4f7c3dd07370e6c50742d7885617d20ecc2d905ae00220b9c1d902e524f628988148cfb100c3e646758fee100c3ef464d8fca146c3df44c38982130c00440b38166245a316c46100f7155444c407980ee01ec03c80088c57062422e85908a1b09e41e5850c8b9711ec23e8987102912e625c84b70011169e12c8a5288ab10640f6c52d03da14c20d9c4610089039e2e5856101ce06ca170c2e10011091e136888083c70c5c3b3419790de173c49e418b87b2052e311896e820f153c228849b00ab27a4015400f88fa283a005c35707590026005805508aa041c33a8009032e062c0a581e3001e18b20f1c2cb0491041e015864d001619f427b86890c4228e4004800b032e078c123814b04be292c2d340558056193427b868710de015433a800b020e0b0431540558012065c02a4491892227ba4fcc261048f0b54123402b80160984015488f88ce223a4aec557144518ae005862a8e47149c1d6459b80da275424c8142863f0f6447e850312ba11042cd87c10fee1db43c2839f080600c44b786390c6e181c2f38a5d067a0f44189830b06ee0c7c39186008cc302ac1d7459b87b223f433083170b360eb43bc8621080629ea330c50307b223f43e6840304da1adc16085310d521a9c4eb88a3075e028433046b784da16d40c781d68cc3245c11d87cb052e28722cdc3d9062e0e7c1d686250c42182431b8a5d0d6e1e4228dc7cf0fd209bc4ed431d8a3613da0c0c7e510b21f8a058c8a30c42287428983ad039203f41ae857f0ad201242cd85fd0cc227e418e80b1044606042fa431d8006025c18e49f98c420eb41ae83170915279e40a84030fd125fe20187e28e071c0c40a49098c0e2972436ca1b0762149e3e583170fe902d605a81110a4d213e22c884e8e8720544af852c86ab144c28b83550e2703d433446b7880625ba2f9c7a912de1ed2231c47f0e850f7e198895b0fba275c3f583d9075902de05e80b6871b06242f9435b82d211f4327434187be25fa137c3510fd20f643ed41818f0e122a06fc4610d6d00be1e4802e81b713dc43688da805f02f413a803706b6050406d80df030200ba06fc0db017a242206dc0df017a00dc13a80db014209bc389838d070611a4231846b06820c2420781b500a2199a137c03704ea02f41ad8141005a06060b78181001500b6016807481bf037c13781e282870dac1fd40df84ea02cc0a180de93cb13dc409426f82de0adc13749e389ee2042041c2510426020a4eac2b70aaa1482038c7b700e21e8a4adc7dd12b61fda4ddc9bb0fb127360b487ee9237120c48d495d88c225724e4c7d7118627524dfc7db0fae270c3e849b5936a1ed2145c7b50f5e1ee414589c28123095404849bb94561f224dac7ab0f5e14043d448c391861f5a46ec731050e1cb2163c7f511ba1ffa0c3c187058d0d6e13a8a2686af) (ReplayFast.packedGroup 6 0x1fba01ac2db09ae00d44048545031a0cca01ac4d7006a02fc4f98076806b03dc26b84cf065e0c8426686f7051a0024124824103ba02e421c80bd0496116422e8771100a1e2401884fd0d661a3c34386910c1221bc2d0833d019e21741ac88c7006903de26b84cf065e0c8426686f709560a3400482490482077405c8439017a092c22c845d0ee220143c4803109fa1acc34786870d22182443785a1067a0dfc29880cf06b2046c01ac0f7006912ae26b80bf0955135e37684cf85b612d64aa8078895722543cf84cd0e560ca439782430f121dc40bb8261100a273435242db85b6201437b84b5101212744bd87e285b71bdc25c80bf109e1e7c25582da899b13343e242db822a0b6c45844cd8dee05d622d8174898b0f8c4dc83170fdd12ce2a884ea870b139c1c284ce8957143c255801b0f120a7410787e307ba27340dd44ab8e3e1bda24ac50f003622a2231c001022910e619780bf124201e201ac7ef0912265200dc03508c6169c21c880505820b5440484f700361f8a21cc03508721d2a231c0350e961e243cf824f100a10e62ac8a6087771af43f742b38ab229020e1c2d111bd016e0e185a6806b1dc43c4824d0f3e094c402824b0e960eec2da80351046113a01ac05b056600d421c43bb85a61d4c21c844f10460eec42244398ab20acc1048933128d04be09780ec86f723c4253837a871f0e3c120442f89ee229436243c5894e219a1d5c43507550efe1e383a788be23d208ac7af074e045406f877c822b0efc3d983a7032a0f143d4845f03660f1c19688b3007204521e2c3bf0f6a1eac1db83a7062e0e7c1d686250c1229740d98764877f26ac1d343b78f560f643d643a78f5a0edc3dd84030f560f641d387b10f5e109413083bf0f520c5c52786490f6a05742ac88ad089e14aa1dfc3c7110202a447443a7876e0e9c3d843b9878e222a1dbc1070f650e9e13c83cb11021ee444685590a0d0e4e2aa8a3686d310e441a43478902059c53b4339878e117c479432b8416154416a88e50656171409586be86570b5442d431d89da224a18ac40902321072189c4090db102c631080b114350c2e10980a7045d0b9e2a3853e85b30fb418e429586560f241e241c5838a1de20fec9e70e8507be3cc80450f5901360268772838b1d9c0e28a648057153c228853d0a82131416c802a839f100c3f041c588061daa04fc2fd013e0bda0b6c3ed12690456260834681bb13dc4c786890d0e101c451886f053607f204fc1ef03a101361e58723085e07140d980dd04f202f446b87b5101e1f9420187d70f8e20341f187fb0ea21b7c3f8846f1402027c21288bf062e01340ca811513ae08543248489139e05b206ec279079a06cc0e280dd0f4223fc02780bd00ea294c33c82e71221071613c89d081bb06cc0e28219079a09e444080bd11ae03720e2c50b0a9e0452034c06900d612aa0ddc8ef045506ce13380bd120a01e20bac32d12a601e208ac7d7101e06cc3b98175015a118423587fb0f8e1fc421287e5062e292c1ec88830abe08dc23d87b5130e045440641b3809e0864014417584ca1f5c40787730702203443e89890f8e1f9408ac7190dbe100c525861f0c42275c43786370d3a107450e813905461152061ca4b0fad02de4ce817500b60e9a04fc44104de285432689750df500a604c807904ce027c4878028813f0f2c13380b68133073c04c87dd00f20ce41c987eb0ef2292c31086370f9a203c1cf81a3084606cc04f81151001027e09d87dd1496189430489bd0c521f34407839f0eba1c94375814709ae07143fb895b0b9629442808463067e1eec191855d018614ec04f41b3839e02643bc81a30fba01e419c83930fd6292c31086370f9a203c1cf84230276106c20284010eba1c943758115100212842c587f708c624a208ac1cf01321f7403c833907261fac3bc8a4b0c4218dc0d187cd101e0e7c20d811513ce276c3fb4115839e155445789a2813301e40e78339072602643eb8115093a1f5424f87d303660f5c1378555057506ce3e7810b14c618dc2f383d1069620ec0dd87ab0366114a08ac10b022a233c531411587ae09bc2aa82bb0fa9026603c81cf06720e4c04c876b022a0f5c13781858aaa0aec3f141158f7e1f941cf87410e161b3c49a861f0c4a188441f89bd0c6e106c2118409080e04ec08a878304ee061433a87e1144a127c46c846314be137208ac00d0fbd026603c81cf06720e4c18a840307b2051c14a80990dea1ca435c877312de0e7c31c86370c76275c2f389bd0c3a0eb441583d106160c4c1b4409988060f640568a4b0c3e18a4310886f0b9e168c31b83d107a6244c20d841d12de0dc408a87190f16093401880cd000207b44f88098852b0f6420187671496187c310886f0c6e00042f982950f890c5620183d904ee0c5430f886f0b9e0f441a5818508060f640a586fb0a5a0edc24f87c6830b01e40c283b913f50ede20183d9029624a429688a108f627021c9c1470e621bf436087a10ec61e643cb87950f4e0e7c1ec840312de18e431b863b13ae179c4de83ad075e0f441858313015602941b4c0070aba185c2bf81c509460d320c5c40303150ce63a983bb0e3e073c13088d70b7e00043d587650f521df400687ae862b24d41d681e383c61db2172c7770fb60b943e542f1932e1de2172c7a50f1e00343fa42b9881e)) (q (ReplayFast.packedGroup 6 0x27440a80ff049a0e4c3bc40ff8f2203343fb809b0f4e03d404e881501fe27a408dc2cb075103fe3c887f701361e9c07a87dd019a027440a81a30726113204ec7eb100205a404e83e9101d027604e800e81eb0efc066409b819a0ce404d80cd0fee0f1c12383e9101e200440a847d084a1c0c2bc409b8f2203343fb83c7048e0fa407f8779101e205423e88010662046c04d8651114603d208dc0cd078e091c40a83e9101e231440087f702ee0bbc3f5894f001e057404ec9af0d39026e3fb84250f22111c419837d09422054212875d0dd61c943f58703001e191c34e86a105fe274c19388b70c02180c0b085610be215ac10b809d01360b2409c8405024d03fe1f4880f078e091c40a847d1002109419886eb0e4a03fc08d87dd03460fe441f85930c8e1a7422388330622274c1be88b7064e05740b086010b2a158410b8114823711f434b80f5941e1faa066c7dd0f221fdc07a8703102a1f34066811b1002109435e882d0f4e275c139869d0a2e0a5c476411b8366033207ac77f019b1f343c887790fba033402b880f03460e7c3fb895b105a21dc52e40cd92b61c0c40a87dd0f221f343bc803101ea1674066811b0f4d0336130824d015a03341da80b913ae235c34e89a10229046e1308703102a1f743e687eb03ee0eb42ac8a410c4a1fdc400844f105e046a07ac62111460ed405080ad0f4e053428b40358aaa09b415b82f505fa04b41768144806709840198035152a202201ac8030faa00cc07a850904ce00d207ac03501ea201c1e681dd0f8900d63af80f5100e1dc43ea81eb0f3e02b401a85df0fc507ae0f58033040b09b44b941eb8f8a03d440387d503bb250c4ed87ee81eb2184019c7d503ba07ac3b880f50ebe1fbc22f87c508c21e242788033001a1e7c12d82b711d9077607a87d50ebe1fbc22f846103ba1e7c0f588030e2a1b6c3a687e30f121f143b88317040a191431085f5068e0ec42138429014a15941d680ab07c2160a102c0f50ebe11843c4845f0f8a07ac3b880310fde0c5c0198803093a1704302833f067613542698321060e207c0bb819d02ba0adc4a741eb806603042aa8a7883c712642d641dd81ea1d7c230845f0faa1e243f787c5001a06cc3b841d587b2280207ac809093a00cc16a82e6818f22d404f82d3126500ce0198803100e1fbc3e286ff13b61f5202cc3dd0a26100c4bb403390061d2c22f88070e7e1d7c23588090fde1fe43c487e3001e1a744e9843b12fa05743cf825b11160f34227400792be1ffa001c1dd06a20f2c1e3800303ee078c1e383cb06a2000c003880f0f161f5c20180310066275c2e18a1b01ee028412d8849047a0a5c0ae8a1d0d2e1a84437863d0a62107416080c7122a16d2019c6390d3a1aa428b8513039207aa003c3c707960d4400181f712b60e7c201808d0c7218dc4eb86071146179c28b8513001e07242418297002e0f4c1e880f50602001c39e8032800f0e7c5258a1b01422124398877b009200c430b833d06ee0d32001c50f00b21f1c33e87cd0f7a1d9c00180070c7218dc4eb88a31496286c28b879501d302840a6400784c2106c1cc839d072a1b1c382830901d2275c5258a1b0f2a02840528849047a0a5c252815d143a1a5c2e783d106960db423d830101d2274c0ea834d0876185c214800681d318bc34e800f03a9000e0fb87050f8e19f436387390f9a1ef43b383ad0c3e18844eb886f0b9e18dc34e89cf07a60f4420d83130a2e144c48d837109a607242bf85330b4a249c522834d000603a20fbc1f70ed2230c3c087370db907de1d6861f0c4a18844eb886f0c1218dc34e81c50a2e144c0e481eb0f221c2440741eb8626100c4b787190dbe11520eec3c70a1e281c3df41d588060f44046896f06ae0c041b885f6829b0a5c424409f856e027c11c411b82ba219207bc7e5009a292c3d040098d1a27d400440b1884a0c5c442823680ef0f8c058401f888e07ac221401b80361f1400f87ee8037006c40280f70dee15642328898803f1d34244801b100a03dc3ea87e307c6077437b855902361b6c03b8317105a29e430f86250c42275c2e786090c6e09fc4a883d10836249c3c48397003e0d3207bc01b100a053440480f70ded05363cf87d50036201401a87e307c6077439f86f708f605343c481d508ca0eec3e241d58036201401a87e30faa077437b85590e7e1b6c268847b03aa127427287150e9a0e541f1808d0c7218dc4eb8a4b016107561f1852d13261aa44eb85970446286a0a6c5290ab2119c13b820b029a19ec2778137093a0e540ea41dd83ba1bdc00d880501ef156402a401b803603dc3ea41dd92fe20220a9c25d121e01e200dc4f7023600d439f86890d1e1a1c34888b90caa21bc31e871b0fde006c404811b00ca228c19886db00ee1bdc26884890e9a054c08c831d07e603e428b415390e601940a98409063a162c1f9861911d5054e4e7815308410536105867b070a07dc17d401b89ee11ec37b855103ba006c16e87b30fc60f7434488a313421e7c0a684bb0966150c3ea82e912cd053637b85510299077637b801b0aa20e8c0a6c1d90a81006e28787e307ba1bdc2a8847b07fe07741ca838303b2063410284bd09ce11a400d849509f20a5c348814d05f1077637b847b10960636207836a823700d43fc40f78f8a13143f1405590720ae402a4077890e) (q (ReplayFast.packedGroup 6 0x10600787c0807f0fd4517403380be01840208063007e010c037875500661cb413b80870eba1d042a7898d14161ce439e831707b2277c2c2408781121d64019872d00de1d54043871f0ea1021e02f80610082018c01f8043010e055c175408980661cb4037875504ee018c030805f008600fc0208057140a1d444c6873d0e82062c39c408780661cb403780df0ea90216156895c80df03943ac856f07fe26a42fd875c806700cc3aa806f04a61ca41278731049602cc0ca807503a60554068813280df00cc3aa84f90d1e15c40ca806f04aa2372037c0930e52022404280330eaa022c3ac84f90d1e15c40d081770d221684111815d010e04fc39a806f0e62090412280b901960284171409381120214019875501161d6427c868f0ae206840bb825f00ea29a4398806f0e69022e019875510a2022c39882b7010a00cc3aa8a8902ba021c11c823f04b2028446087288117065410c808b0d1e15c446e408b952e00ce069875901261d742a3874100ae1d4404480870116077424e803310360ffc39e83d90ce611ec50b81eb86ca11ca0eec0d30eb21d0402b8751060619dc31e873d010e022c1ec84228127024c3a2419d88062282049c05f00c20104031803f008602cc17580d30eb2015c3a8849f060619b443786710ca6274c0ca88d902ee024c398804512fa1cd423d89868127024c2da4157824a1d12069c74102ae1d4406986371146003c3a241578ab2021c0ce873107d21ce453087290e7a02b43a0891d02ae286a0cec55910be1194136850f06a21cf448980d70e8102ce031806100be010c01f804101662652068c24b056e08e2059c0b30eb203440ce80e50ea90676044808b109e1d44069863b137a07ac26f40d181661d64044806300c2017c021803f011601040ee8751131a11f426f87310082010c02f806100c600fc4c6816901a2022404286710b860a1c0ce824b02ee0e3a0eec745046e1cc4059875901a216440bb822d0b82077439a85710d1e0b2c1488a430eaa09842ac88d70207040c09742378e62018c030805f008600fc020898d01a202cc3ac82970b2205dc11685c111461d0450e873c845b05a404480850339088e27c8863151102ce06880b310c21d52059c1950446092c129824f0e521cc405982b7079e24dc11c803d07f60d8c23b422384461d440ca8089011613e43478691137a15c431e84df11ba11ec15b852507ae244a111c0d10aae081e256848f08e613941b081af882a2572068c0d104461d52068c20701a2092c0ca8253049e1ca439882b7055e08e4194803d035e081422486268447081c111849b0e61088e068824d03661ca2103c0410086017c0308063007e2634044875902661d5422c845f0ea21ce423e894b0cde228c007874082671d64072c4f70d2218f4069c91307ba1d02068c0d10eaa117c39c80410086017c0308063007e26340ca80d301ca2372069c0d10eaa117c39c80410086017c0308063007e2634044808501a605dc0d080e58b8e182c2c283170e79034e068875508be1ce422c8751010a022c06985c70b86182c338833d0642081a069c0d10eaa117c39c8a8902ba0214043808b129e16d412d8845026608f405c820506420cf430685a3019e1ca406982ef10a50346020804300be0184031803f131a0654044808509f21a3c2b8860911ba0684544817702ba088c3a880e501a208fa111c085011612b422d870d08ad0396044808b056e03943ac40d184720284042808709fa1a442d080d104d61ca2103c3490605081622b86cd048906be0c7802c824f026c093406f83ee01ba0b0c373083904060fb890c818b02b4058409b82020314205809a8203058440780c5013611ac3fb87cd07be1fac34e800f04ee220440a40c98076248a062c3c707961f343ee809b0dd61c943ae8779035e015c2aa87f712b61fac0d1880f101222bc416839f0576200430f86250c52275c10384251252278419183250b9e18242f087bb0c9211ec23f8481067e275429087a713d20a5c0568163045a14ec06480c50b120f5408086ee835f00ec3ee8703102a1f3404d87f7016e276c40740b784ee15641058467111e25440d78155016d07de451850f04de26820eec1dd0e7907ae23e874481cb11f407241dd91461c5a0e9c07514ce294a0b3c4f70d12188441589b90c3a1a520b0c71f0135053611183ae828b0e64200841a825b0adc3a34127901e20543fb847d13ca1a244518703127903d645186c481e726dc50740e589ee21ac26f40bb885208542c94097832202ec121400784da026c102845f01ea199c13780ff000e025c38c86df0ea21e2c3f8804d0fca1fec40c8425117e259c31b86510d4e0c4c1a0817b00ca163204bc219012e1d143ef87ed0f0a1c3c369849f132614b414b86a90d4e1aac42489d70ca6228c2f389bd0142039448d83d307a223241d98355060214ea04bc12508fa1f8436b87490e220256289839b0d2e173c1e9847d0a261a5c437869d13ae14b429881ed0946047440e8611012a0d4c188834c812b191c1d980950ba1001e373878f0fea20343f487ff000e07f421286a90d4e1aac4e989d70ca6165c18c85e7137a074c16380e507660f4c1e88a5102ce0c141bb809701e503fe33a809d0806279c09287e081eb0adc2aa849b019b10442d6409d88061f9204dc0f50fee1e4404d87a7019a) (ReplayFast.packedGroup 6 0xb7409f88d7072204d2027c2a101c9009e41488068013009c1f480270fb61fd40048815101a0f1c1d387ff03fa03fc031804f04de1aa4003885713a60c6443240639312009e00487f50f96009c01480630163156447e40638fb6002429387cb0fea20543bb803b00c61e9417280ad0762187c41f80df0ffe02c43dc815d02ee236405b880c82bb099409f40638f9600243fa8063109e009a031c7ff0fea096c212844f02ba09bc03141cf8fb609bc4164027901a1f6c1378623004d064e46380b311f1009e13789e712dd0026378800908be1194235854f04c2009a0b3c155032500260b3844b02ce153415c800882cf1f2c3fa8167020e1d2c13789290fb5059e3ff854f0866201a053c0a7015e059a04ec09d093e073a0c2c24f02d22222092c0e909ee1f9a087c0e90fce1fa413789c28207078c29040e9809e041c3f1409f84c2235c16581030521013e01587ce8087015c2aa826d056e027c2ff810f0b5900ae02187e9009e1dac13787df00561e0c130812507d20acc3df87e1062e00343cc844f02ba2194325882f11061a7c1da80e90a2d04963f4809b00561f7c3f28003140e049428487bf08be1f82027c09b0fbe0f2c0d988ff0fc2049411e404380861dfc01ac25b006a0e02021c79900861efc1e386b0808700ac3c187df001a1dfc3b5402b808600ac1eb8184808709bc015c7cf00561dac027850b0f7e010c13d8a06809f013c11ec5590fc9013e015876b047a013c3df423d9406010e2aa802b0e661daa015c23d0f3209143f4862d047a1e6412287e909ea010c13887df0fc2109450287bf0056026c24f865f08f62752015c23d0f32091c1ff82450fd2015c015859a848f1f841238639048a1fa427a8043047a1e641388a050acd091e3ef8425047a1e6413889d313ae28144ac87be848b08f43cc82450f7e0f1c43a4245848a1c7c3f242458fbe143c28d423d8fbe02b44c487bf138a08f412287e8847b1f7c05689890f7e2714312882f0e3e1f943f186210c6e182430f883f10de0c5c0ca84f50aaa22bc11e87e1020e140408a842501360c9421e831311b2058c14d81a6848b275c34e871f0fbe0f9c3f2423f85aa26a442982e7031a0ef40fa89f8847b046c3f3420d900a152c29185210bba124c08782d505ee0be4228825d041908ee08882bd0475069e05c85bd02f9031e2d88635068100d602b825b025a155401a81a7018d08c6118834c846f130423c42318c22032a116c01b0a25088e50c87d282cf033403340f18fe2015c3fa4033806603c2010c0210066059a03bc021006601da06ec02100660372103c021006617ba0fdc03300420c72040c021006602020f5c02100661a520eec021092d06e60198021120506ae0198021035506860198900833f0084265419980421e1a0c5c033004207ea0b2c0330cd1055e01080330af5052601980210bc905060108418826700cc13f40e78066008454340e58066008452240db804200cc54e40d980421472069c0210ac103460108564819b00842ae40cb804200cc40e40b9804200cc2c740b3806600842c54095804200cc2b54093806615a2024c0330091021e019858280df00cc2c04067806615fa031c7f50fb6149c32440278a0a141c1e3846e804b0adc2a580cc804700cc01083e308fa0252010c70f0e0e019c38e80230df2018c38884f70d1e1824010838d0e09008601080271509008e037872500ce1c740118253049e1bd437e85a70d161c2a011c0670e3a13e40ca87070d22168401286fd00461bd4535870100de011439240238042008c26d4025804200943478571033e057434488a304aa04b4390870b0e0e250450e406f80c61324388406780c61c4403388af00de1bd4031871100ce140c382870f0df21c1c00686fd109e1c6438a8433063e1c2a037c06303661c42033c5550e1e019c1e387050e421c1c1f689db00dd019e03780630e220e9c390870f08fa059430288a3109a1c1a031c063084a1c3a031c067010e1c6c32886590c8a15d404980b30df2018c0cc824d0a1a1bd2059c71b0e1e195c3058067010e099450587050042009c54287068127019c37e871b0e1e19443228087118a022c1e3815d0e0e20f4382408b91fa096c227408993ee0632043c08700cf1c74012802700cd021e03780890e4a1c3c092808681131c3c01280270a8e153438587210e32003c34e865311b5021e2aa872080df156438c406781b61c3a031c0630e321c3c22086f908de06644be824d08fa1bd41c9872080c71c3c212846508ce1c1437c8169107a1c1a030c1b900f1017e24780570aae210c3d1806300ce018402f852080cf123c2ab8521095a123c239855706ca1052031c0570fe5018602b848f0aae1f2429080570aae1f6418b87fd084a123c42187a3055a1edc107806300c2082c2c9878d0c86258a031c4150aae1242030c03300ae0ab43db84d1082a010c2ab87d9091e210c3d1820f069e0a5c3fe8317084a1b8c38e80610e9e204c24e81170b2613cc32886430b5e0f142218445087a0c8c0a4816b0a76039c393828880bf10542478057074a1fcc02f878d08d218c2030c4150aae123c25781ea80bf05a402f8057055a1edc10785930bae10541d28057055a1edc10782970fb2123c03382310eea02841e4814101b1017e2ab8057084a1ff4402845b040d010e3f280570fcd)))) (q (q (ReplayFast.packedGroup 6 0x1bc29880cb0d5a18f4189404d89ea031401d804d006b00d4004404d80861f5c01789ff00b100ee029804d0076269408d4053809a037c0048003015200ee2a7804d05aa014c4c0803b00f6002201dc03b00860cc4287809880770134159827900ae002400187970fa2018c08a829d041e010c198803b0ed202dc1a888bd0f0209340dd407b823203f2026c4f5005e013403d8403018b03c4090407b809a031403d80f1820e1f5203dc04d0f2e01ec00440c58fa6010c02b85550fae1f5408382bb01360f5c52740a980c6209203dc063022a07dc31b80430662026c36e871f008901360a0802f07b2026c201807b0136100c02183d90006002402b8063022a20b4310863712de1fec02680c50f4101ee0018043026a03c2021c063022a02a43de80030012015c3e3802f0296026c33e80430f2a01ec3e1849f026224ea03dc063022a02a402187bd000600240a589a50001010e05487bd0006002402b855500f60adc0bc87c308c2010c081417981521ef40018009056e09b402b87c70296026c017867d07b2127c0b2c52d0d52275c418414b81521ef40a0c0030012155411f40a987720f1c13086b1077e02a409bc0090006199a098c4250f81046e0318462820b0c4c0a040998e9609bc00189c880c7018c08d82cb14d604c408280988263002400183bf07d2199a092c1150f6d048604d8812823b01bc361410d8b4e076405e840f052903a621a8050819f084c068402f805e1f8a04ec40900d214b2017c10d04de033c3f0809d0f3204343f480e90fce00bc27d868903ee1eb408e87e5095a228c289847b00c3018423a411d821a1fa407487e7005e13ec34488a30382033c3f0810d0fd202743cc80e90fce00bc27d86891146287c0fb87ad0d9e03545358783026e1daa08bc2cf1419043606787e1022e04643f5809d021a07bc3f1811d08260e441c4883b00f1047606787e1013a043408b81190fd607bc0988680823318cc0c64117819e1f8407e809d021a00043d680d70fc5043606787e101f21f8a07ec54b0c66234c17040f9831221b40e186e081af0ab416580f8819f035c16587e3019e1fa406b82ad01f3282403c40d78fbe10943d6809d0f32049408b8688819f02743cc810d01d200bc3f3809d0f321b3c07c80fd0fd6035c344868f0d0e1a44451865510de168431e8a1f00ca1f7c0e6822103f601bc20481190c3614c4160812108420e84535876b019e0cd401889ed138e1e0a051c1ed014503f60c080f981d200bc3f384f90d12228c3e7891b01d21f9c04e87990f9e044401784f90d121884451850f04de03e436780fc82230a8c24282d881fb18842fa83af085a10ac05340f9829a145a023c1c90bd2186432d82a7008e03f407c848b076a0c5c0b0409d813a04743f4409d8fc6052c3f2812d013a055403c406d856e01b42a585ad0222245a0aec551011225120a5c2b712b9027612a804b0fd6051c0e182c10e5e1344092868710de14bc29887e3013a0cbc102414784aa090209fc54b082d04de3ef84fb0d121764451822102d2019c04181990d3504be2a488aa812b02540bc40d7805e035a095c48700dd041644a8105025e208208ec0e90fce00bc3e784fb0d12188408e80e90fce04dc3e7411d86a202441d7410f84aa070c1798933025615da017c24b01d21f9c017878304a61dac53487df023a00bc07487e70f06094c3e7824b0a1e09bc27b86890c420eb418b87bf127210c418888a3090e006c2448687021e1f943b586cf0f5a03ec03381dd028e20a40e94137852e0fb4420402f8fbe03a43f384f70d12228c287826f0a2611f43f28487091203a43e787e709ee1a2445187e30d2218f4343886f0d1e1954310850f04de04743678517075a10c418b87bf005e18ac19587e10fd621cc1bd808b0326239c0fd411f884a0dec0fd411d8f3203a43f382510ed6092c534810d8f5a07dc344812481ff03f40d040f794e620dc0ec40d9885a034206bc0e909f61f9a051c6910c7a022c53e8206813f18e434e86a9139e106c289851701b20d640b2408b8d2218f4343886f062901563af8057100a1fbc3fc87d502921f8a020c01700260eca015c34d023d001e2e783d28007001c00183fd00060afc003c0031116000c2a7800300aa000c1e386f1123211bc0c683bd03e1000e001809b07da1c7c074840300560004003402b8136000c4d3845901d2100c232871f0ab2098428783ed01ae107409b866b0056059c2da82c10a62259c353402b800615640454029880621bc2e7853103da01941e9811d040d001e08a80e90ab2027c14b8a1d13261a5c43785cf0a6207b41e883d3023a0de410340038136143c1f680290432096c01580e90806000c0518a05022a2854020814b00ca14c406b82c3058a293c20e8a6d01661b7c02687f10276019c24483368007001c001846f11e500ae014809b01be06cc1df802b01d201044b486b68057026c201802a80530fb4014869d0d42275c31e80f703660efc07f809a81ef00a434b886f0d3a275c09f809b01d203dc20181c512f20432014c13f005205740e2ca6b08c500a61df802882bb026c1f6850f0a2e0a5c07484030b6e0bc415a8a4b0c3e0a442e78984827f09945028028826b293c3f640ff81d203dc0e28403149626c2020c3ed0d521a9c35689d7114618f40ea896f0081018e4cf854f04c2) (ReplayFast.packedGroup 6 0x82c23485570c7e06ba05ac0030112014409087a70fba256c2dc877880a300bc05a80a1001201443ea40b5805e000c02f825d00bb100c48582c103050146028879b02921e72028c05d02920142050c38d0006024e105845d04ba054c0644003800200240008093056e000c09082690162026c07c8063012f00bc24f840307b20592049c001038201b6000800900da000404b809a80f301e4049817c812f0004090809901be0ab4535802f032e01ec30f8a4a80db000409080f900c6026c04c8059005e109400080b1093e100c1ec893b02a204940708680800300040368097000206cc01780b50faa0f644234097827e0002028c7d100a21db202ec7d30ede01461ec893080030144000891701421f740dd802e80af095404b80d680a30004028805714d61d5a02bc15300a300043d38779135a1a2431087dd149600ba026c3d902ad00b60cb87d4802b070c0dc400180020054026802d100501360008015009a29ac2ea404d82a6005602680e7002a013600087730f4226b43448621018600ba000c001025a0174028803d0026013409187b300f20554081404d8002014412a8079031e06a4026814700ae238416086a309690176000810f005b04b415b8641079e24dc08d803d005a05c423b836300b902e60d0816700e9025e05c81c3012d046e096816f0059043e000805101cf095427b868703ae21bc2c3802f0d26051a06bc2550172070c087819103a102e601e838b03ba05ca00bc079002e024e02684c280a3000400ac1b70259004e16588fa8003004c000801500a21eca040c97b005d01465358012802b004c00a800182a6000200ac01314d6054c02887b1002a263a028c4f70d1e182405e80510982070c29c405182fa015c50889b48027004c3b6879b0fa202b4128840d005d004e27b8051010200043ea879f0d121764322811900261884287896d0f1206144b2816909e20ebc4ee8092810313dc343886f00a202040ce802e810303543d9879f0d0a13dc343886f119621e414d86890bb2188432280130faa039c3b8405189ee1a242ec86210c8a014408c80010026035c08c852b104a1df43b2879312e202b4040405189ee1a1c0f9886f01f20654347865510f2014408d829b119602e42de818104a2083c0d3c1ef0edd06063ce8949148e053c46c405189ee1a1c437887903e61a24322862101f223dc0ca85d900a2102400a829b017216f40c081a7041e07bc073876e834f2a2c3ce894903e21cea073c20f14ea02b445d829901cd06063b487970fa608a40d3405189ee1a1c43786890c4203e434786550bb214b4298898f151621540f4876f041e02b449a80510302291a0fac403005d07ce156802f032e22720f4c87901f21ec446c898f03d2102410341a789f21a1c437829b0d1e195434486450c2a109443888d906f6039416281a708fe10fa0cbc3d9032d02061d784f101020c3a0f8c14f148d00563d787b50f261ec424f80148233234408c40d985ae03642fa40e9814e03a4117412f825e01fa0abc4f70017100c34486870d22022c31085e710de055c31e800b075a0f440f6859f060208c20f7c425148d002e1f5800a82fb0cb425a401780f2063c4aa817d08a60f044438056802b13dc347865511b21a1c43784250812101c2978a4703d2083c1034013802e004c00a86af0d8107ae1f285f882fb0cb422b414f829e05f20f1c6450c4217d448f883c819f0844067416382c61b220eec387046d076614183d283ab06ec05541d387c615e2049c3ef07d60aa404985ea838b216400441c1827e00220ddc4f707b224ba071c219049e0462003c3e501c6001c1d641b98322253412140b58a9626a416a88e3016a080a04fc403013d054620182350a59001e003861e825f0fbc330407d804a04bc0d981b905be01f40fa814680ff029409b407d80fa0b7c2a5853e80fb0b7c26c807d00fe11ec3a584c70d32054402541b9825e06cc0c681b90e96272c47280bf056106e60c689a8836f05bc03c412f90b202240dc402585aa06ec0d981b7025e00920ddc1b70373006c40341b788f612fc23a81b9036e01e20dcc4bf031a272a07bc3ff037102262a4808901ed06e61f188a30bce1b920d9c1b30f4206d642c879e836702643cd84f7005e1a240d988a3001e1e920d9c54b082e1e7a0d4c18f071d068603a81f30b4d060627883aa80870fc4021417b8a1e26ca089c1cd0371013e14f804e8213044c0844179937e026a0a5c28b0249029e00980a6828309640e94137802e07aa09ac2d10b5504c612a8576816b07d405a411b927e049208cc7610189045625c845d11a9042e40681a90155041e1f689da8207090412a825d0001000e001820c80e3000c03840fd800626ea078c0030369037e001875a818b000c3c640b780061b8a058c003101502ae00188108153000c3e4409b80061f6204cc0030f4501ee001877480c7000c3fe405980061fca02bc00308e1014e001846c809b02fc4824043890e1ad44f78637155100ee00189e2806b0eb41d780ab03d5002640280038076000c05880030efe000c2e681b3026d000e01d8009000600d2004c0430076086403181150d961da402680570ab22544427800904461f443c087d306a200bc078809b0216233404f89d30ca617b4341817b00a61a5c350886f0c7a14c41a080e480a7018c08a80fb0372)) (q (ReplayFast.packedGroup 6 0xc2c09b400d854605ac327400b8002001400587db005e0f740bc400b80020014005800d0da61fd4379879b0fe21fb427b8111085e1a2431088a31056145c48d814d01b2021a006c005001a0044016801e8017000422080210f2e1f6c005800100421f6c3e880050fae0d444cd40218002001401087f50f36009c00087f50de61fc427d80ef0d12052c45180f503ca246c11680290fee1f7c08b84bf01ed00a6343886f10f2022c4c681f503d900860008005001a0044010802781c60354080814a80430044002801f807e0032008c001000a003400880e304a200ca008c001000a00ec348863d0d122034373800d005e079c2f385d90c4219141ec840d03d628c40a28a81137200840d5831113ba178c06882990b52184c015400d80021e9444f87a08017093c0808292800b00140e2800b000a026c04c8059001a018c2128011015203f404082268023003400281210016026c04c801f02a6004200fc00100b2018c212812101560fb404c807b049a03140138374801b001404d80590052002c0028121049602641c680c5049a01ec0228a690249002e00281c5000a026c00580a9013201640188063000202ac1f6800d003e25d2018c0050136002c02c802981520264049800d82420314022800d024a29ac03d400b800a002c04d401194d60114092400b838a02640058010804f000412e820b08d202ac1f6809900b2083c1088213004e05b41d6861d00f604dc01b81bf0359009e30f8029005d004600084d1016e02ac02c833100c6048400880c5084a0fb40a9807b06ea007e12e820f024a0b2c0c14011884a0fb440c8169117e007c03685f5010e01bc2e086370ca21a9c2be85d30c36069453e828502c2032c09c8010803f0844109805f026e1922005c82900110016000800b0f2e1f6c27b868903ee1eac02b800b0fa200143de84d10faa21643ee80010fb61e5c27b86891146088450f86cb039a01bc33285d3010e07dc3d586910c7a1a1c437868f0ae21764322889d0f0222f414281e1061a00c406d80cf013a022c115851112f9002e000800b003e1fd43cd82510eda13dc34481f714d61eba00fc00b000a009c00f802d89ee1a241f68051104d007e000800b000a009c12880e30eee007c00087ff084a1f2c29384f70d1219141b3821d044d007e0c4811505a6098a005c00109a2007c3fa86f309f61a24451822d10b21fdc005802e803f0004002802709f61a24016801f062e00fc3ff842503c500b60028027005a00fe27d86890c421764451803e805b001427d8689004e00b43158002804f00043d2879507da0d0a002c001000a009c3cb87db01c6227408087aa804f0014013879b01c609440a9876c804f001401380e304a20124002802701c60e34128805102a6069a028c3ed043e086c2b983ae80930004019c1530eed009e00087a507da13dc34480850ad9001601387d1066213443ea88590fba00043ed879709f61a244518a1f039a1b2c110806f0ba6021c2de857d00ce07dc3d586910c7a1a1c437868f0caa15c42ec889d0f0222f40f08285040200440cd808303320124002817f00ca07ec204819e804f00042688089004e1b4c3fa86f309f61a2434888a301ea18f428b822d0a260a8c42c803306b21fdc046802e804f02241988027003f134400f802f10b21cfc001801b03a62164047401f89f61a2431088a30bb2007c01fc22100ba00fc028405d89f61a24278805c803f00043ff81ef0002205427d868710de019410787b914d6007c3bb4027800213ec34488a3004e20a44a1822c807f10a401f40278002009a01fc427007e03a2047c00109e213ec344805d100d022600087a500e613ec042c0010f4a0fb40da87a70d2218f4343886f14fa1a2445185170d1e1954310879b0912006c04586c109a220a43ce887303f602cc07d80468103087410f887e80bf1b141fb80af00be2762036c2a507ee02bc0af405f854a0fdc1d7862913ae178434e8233086e146202ec6450c42228c0f385f504421b141098137044a0ec202bc89d01c5012602480670bfa033418d816280a313f434481e700a1007e000825109fa1a3c32a868903ce17643108645084a02b4373881706d20ec41098311019e034c32e85bb0c0207fc46d801f029e1ba44b281c90919014627b8689114608842178a47042604dc49586c88027004c27b402d8002176431086450fea1f2c29381e700021e3c42b81f9039620f4416830d0bc60d7c0e480a6802701dc3444003900e0006000800304aa1b54047823b0285000e000855700060144044805d00ae0ab41658681002629ac01781290cfe046416682f9041206f4509872f02b603b408488a708f6138c48384fd0d121a1c322805f005a1e9a02fc02d0fee1e444be880080bb00040428057800202240288003005e16fc07180570fee1e443dd87dd07b213e434486210bb2079c0ef81eb10561b4409b405789a2011402687aa80ab10a421d405180a2000600081c100020024000812100da000c0968255056e02c402b8063012e026a028c05f0011000e00180510aae0adc2ad889080a3000c044805110120174050805100aa020202ec00900a30284001808900be030c01780510f4e1fdc3e687dd10020f644c1842512c2188434484fd043a25d2028c00300a200bc02f827500b901460018089016a030c02888088187) (q (ReplayFast.packedGroup 6 0x100c011400380020024002800300020094003802f07ba0b54008806300b2003c21286a10c8e18f4184800b00a600940028001005e0f7405e80bf00720ac42a283ff07860ef44b783450151002e0408007800600040244005800600040584003804a0004002809b005e0f8c289869d0002275c00480250002026c01783e3000620a407e83ac800b000401280270006002441480fd015218ac0628017024212b402c8487091211ec006809b005e0f8c22084d1002a01841b781251306100c30f86250c42275c003813310de173c3048637003e039449386630a660f4420e85b300d20d3409e830507b5000e00081c5004a009c000802f00b20484002827d0006026c0cb861f0d2e21340e68489008d0016000802f024200a403184d1024a006c0028001004e0094092840307ba0164212807b003a01344c9859705020542002c00d0026006400280210962002c0ac803303b5006e0008027004a048404d840307ba01642128153009a010c03d89d70b2e031c50d83ad042e0854188807f01a204d42448613003627bc1b7834c803b00040138025024a100c1ee8059094e12a40158489090e007401685310d4e1ab4451863d020a21a2016c027004a0394027813b131500ae000802500b2100c1ee8425141e1ad434b86a70b9e14c40ec8592803b0004012802700b21224243802b0d4e1ab4451863d01f601ac00e402b804a009c2438489119614c40c9811301ca1a8409d80ea805300040044027800202da012c001007d007600f80ca800300940008003051e00f400e402580020b2c492400581720012010c141000900763a380048033016c002401380ea0012008c8e50009003612a8004801708e4002400385560012000c00100060074006800b002200bc1ee80191386004a00cc02f07ba216400c400380160b540c3818d00361aec00180050016061c16a801b031a1aec00e832b005e0f740bd401d9212002a009c77304a61e2a005c00b003a0004010801109ee004c017402189ee1a1c437800b00ba00041258a530582225c017401d800a0074005805d04ae0b0427b868710de14bc24e86ed09690076005805d09ee22e4344864511ee00bc201804d00d9002e00580010496005425b832f0969004601382530075002e005802c801b1e14129876c8017002c2688001002200bc00284f70d12191447b800d0182169c03b82c1003a1f72006c4f70d12191447b88b90112003402682530f21004600884f70d1222e4322862111ee00bc044804d0f9a260c3ee4011826a006c1058469005e0f740088019936e08b2008c0110031006e002894d026100661d184b109d1004623d80f2801b1ae4344868f0d0e195443788a30ede1de407d801080171eec27b800b005d000600680190002000a00cc00d0052006401584ff0d12188402f401781060092009c6890c42004c44d8030801b003400d40138d960082006c00d000300040028255002d00360ae84d1005e000422084f9001a1a2434388b9010a188445183dd0a2e072401b8041002600d4044403780e21f72019c2af000900863ee80210f5500c645c804d00b900860c587d6803305d4000c051003201540328021007600cc27f86910c7a1a1c3448621005e00dc1ec8001137205140528005006e00c4022802900be02ec188804b01a605dc300832713d901560328019005e00dc1ec89b900aa015a032c083003200bc27c8689114601f4507405180322164028800280ab043400240518032216400dc01b001a00ba026c083010d011e0418a1d01fe286a01ac3e3143602ec052803480330064016c031005a00a401b8149005d006627c86890d0e191431088a311ee011c40087dd00ba1eec3fb81a309a2109400c802f081a004c05d812f1371011e27c86890c8a23dc343886f1146011c026805500a201cc07d88cb00ca27f406e80cb003e1fc2026c005008e13e4344864511ee1a1c43788a30c4201343f687d10de627f403980fb1196019445480cb052e0a7c037835d01220ed2026c4d1008e13e4344864511ee019c3e9804d005d019e03c84f8808f020c27c86910c7a1a1c437868f0caa1a24451862100ce1ec43d583b70f5e1344439884d00ca22a4023808b0165022604187f7010f0f7404f408580161eea03cc6890d1e1a1c451865510de06c403c408384320012040c2d5124901e645180fb1196047a038c3dd0d2218f4343886f080614b40f6808b14fa0252005c68710de100c1ee800a80d701ac09c811d083d000600081d480db000408540678002266202fc001039d0176000812680af000429340558002199a028c00110f5012600080f0808b0004373403f800202aa01dc0010eed00de00087da80670004406403180021ffa016c001102900ae00087ca805300043fa402780021e3a010c0010f71007e244812a8033122428a81c70875004645181b1084a0dec27681fb01ca0062006c3dd1321002e0518896800b00140058059001a02c400080ab013600bc1f18063084a11f404c86470a261a744e989d7116e06ac00080ab005e286c04d400d8002002c02c80ab000a02c404d810701520034125807900110036000800b0156016404c8005016211f404d83ed0a261a7400681070152007c008838d018900462ed89d302d20154008401f800202ac23e8099054a02bc1ad807101aa0312008c1690396) (ReplayFast.packedGroup 0 0x213240014001800204840178001000a009c012809b00b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469411 : (runProg 6 (evenMask 217) (s2469411,get4 s2469411 0) p2469411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h107 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2469411 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4157,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1187 u32 32),(R u48 Z2384 48),Z3644⟩,⟨(R u71 (R Z314 u69 69) 71),Z1434,Z2766,Z3840⟩,⟨Z656,(R u1 Z1647 1),Z3095,Z3951⟩,⟨Z925,(R u71 Z1991 71),Z3373,(R Z4037 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1274,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3708⟩,⟨Z421,Z1491,Z2813,Z3878⟩,⟨(R u7 Z703 7),Z1746,(R (R Z3206 u122 122) u125 125),Z3975⟩,⟨(R Z976 u52 52),Z2034,Z3437,Z4059⟩⟩,⟨⟨(R u6 Z256 6),(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2594,Z3773⟩,⟨Z527,Z1534,Z2844,Z3907⟩,⟨(R u96 Z771 96),Z1847,(R (R Z3260 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨(R u6 Z1067 6),(R u107 (R u105 Z2211 105) 107),Z3509,(R Z4106 u114 114)⟩⟩,⟨⟨(R u7 Z286 7),(R u96 (R u91 Z1408 91) 96),Z2682,Z3817⟩,⟨Z580,(R u91 Z1579 91),Z2892,Z3932⟩,⟨Z849,(R u70 Z1935 70),Z3319,Z4015⟩,⟨(R u7 Z1118 7),Z2334,Z3570,(R Z4134 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4161 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1204 96),(R u48 Z2392 48),Z3656⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1451 u61 61),Z2771,Z3859⟩,⟨(R u70 Z668 70),Z1693,(R (R Z3102 u122 122) u123 123),(R Z3958 u106 106)⟩,⟨(R u91 Z933 91),(R u71 Z1999 71),Z3380,(R Z4043 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1286,(R u57 Z2497 57),Z3715⟩,⟨Z433,(R Z1505 u32 32),Z2824,Z3883⟩,⟨(R u71 Z714 71),(R Z1772 u43 43),Z3211,Z3979⟩,⟨Z998,(R Z2061 u112 112),Z3445,Z4078⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2626,Z3780⟩,⟨Z544,(R (R Z1556 u27 27) u32 32),Z2849,Z3916⟩,⟨(R u1 Z795 1),Z1851,Z3292,Z4003⟩,⟨(R u6 Z1077 6),(R u107 Z2258 107),Z3515,Z4110⟩⟩,⟨⟨(R u7 Z295 7),(R u96 Z1412 96),Z2692,Z3824⟩,⟨(R Z601 u5 5),(R u96 Z1618 96),Z2908,Z3936⟩,⟨Z860,(R u70 Z1946 70),Z3327,(R Z4021 u106 106)⟩,⟨(R u7 Z1127 7),Z2339,Z3598,(R Z4138 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4165,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1225 57),(R u107 Z2427 107),Z3663⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1477 u89 89) u125 125),Z2787,Z3863⟩,⟨(R u70 Z677 70),Z1701,Z3178,Z3967⟩,⟨(R u91 Z942 91),(R u71 Z2004 71),Z3386,Z4047⟩⟩,⟨⟨Z161,(R Z1294 u58 58),Z2547,Z3739⟩,⟨Z442,Z1517,Z2835,Z3898⟩,⟨(R u71 Z727 71),Z1799,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3983⟩,⟨Z1009,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3469,Z4084⟩⟩,⟨⟨(R u70 Z274 70),Z1391,(R (R Z2641 u113 113) u123 123),Z3786⟩,⟨(R Z553 u44 44),(R u96 (R u91 Z1565 91) 96),Z2859,(R Z3922 u109 109)⟩,⟨(R u1 Z808 1),(R u6 Z1909 6),(R u96 Z3299 96),Z4007⟩,⟨(R u70 Z1095 70),(R (R Z2297 u41 41) u61 61),Z3545,(R (R Z4116 u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z301 71),Z1416,(R Z2699 u114 114),Z3828⟩,⟨(R u6 Z635 6),(R u96 Z1627 96),(R u57 Z2927 57),Z3940⟩,⟨Z876,(R u7 Z1962 7),Z3335,(R Z4027 u53 53)⟩,⟨(R u71 Z1148 71),(R u48 Z2343 48),Z3612,(R Z4149 u114 114)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1269,(R u48 Z2450 48),Z3689⟩,⟨(R u1 Z379 1),Z1486,(R Z2802 u114 114),Z3874⟩,⟨(R u7 Z694 7),Z1710,(R (R Z3183 u58 58) u61 61),Z3971⟩,⟨Z972,(R u48 Z2019 48),Z3410,(R Z4054 u109 109)⟩⟩,⟨⟨Z188,(R (R Z1317 u89 89) u122 122),(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨Z474,(R u96 Z1522 96),Z2839,Z3903⟩,⟨(R u48 Z746 48),(R (R Z1820 u44 44) u52 52),Z3246,Z3991⟩,⟨Z1048,(R u107 (R u105 Z2198 105) 107),Z3491,Z4088⟩⟩,⟨⟨(R u70 Z278 70),(R u91 Z1404 91),Z2678,Z3792⟩,⟨Z576,(R u96 Z1570 96),(R (R Z2881 u52 52) u64 64),Z3928⟩,⟨(R u65 Z830 65),(R u6 Z1921 6),(R u96 Z3308 96),Z4011⟩,⟨(R u70 Z1102 70),(R u48 Z2330 48),Z3564,(R Z4120 u106 106)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1420 96),(R (R Z2752 u113 113) u125 125),Z3833⟩,⟨(R u6 Z647 6),(R u96 Z1637 96),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3945⟩,⟨Z902,(R u7 Z1974 7),Z3351,Z4031⟩,⟨Z1163,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3633,(R Z4153 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4158 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 Z1194 96),(R u48 Z2385 48),Z3651⟩,⟨Z315,Z1440,Z2767,Z3841⟩,⟨(R u70 Z661 70),(R u1 Z1650 1),(R (R Z3099 u122 122) u123 123),Z3952⟩,⟨(R u91 Z926 91),(R u71 Z1993 71),Z3375,(R Z4039 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1275,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3710⟩,⟨Z424,Z1499,Z2814,Z3880⟩,⟨(R u7 Z704 7),Z1749,(R (R Z3207 u122 122) u125 125),Z3976⟩,⟨(R Z977 u52 52),Z2043,Z3439,Z4060⟩⟩,⟨⟨(R u6 Z257 6),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2615 u52 52) u59 59),Z3775⟩,⟨Z532,Z1549,Z2845,Z3908⟩,⟨(R u96 Z777 96),Z1848,(R Z3261 u125 125),(R Z3998 u109 109)⟩,⟨(R u6 Z1069 6),(R u107 Z2214 107),Z3510,Z4107⟩⟩,⟨⟨(R u7 Z287 7),(R u91 Z1409 91),Z2683,Z3818⟩,⟨Z590,(R u96 Z1614 96),Z2898,Z3933⟩,⟨Z854,(R u70 Z1940 70),Z3320,Z4016⟩,⟨(R u7 Z1120 7),Z2335,Z3589,(R (R Z4135 u53 53) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1207 96),Z2396,Z3658⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1453 u61 61),(R Z2776 u53 53),Z3860⟩,⟨(R u70 Z670 70),Z1695,(R Z3103 u123 123),(R Z3961 u109 109)⟩,⟨(R u91 Z935 91),(R u71 Z2000 71),Z3382,Z4044⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1291 u58 58),(R u57 Z2502 57),Z3733⟩,⟨Z434,(R u96 Z1508 96),(R Z2829 u53 53),Z3884⟩,⟨(R u71 Z717 71),(R u107 Z1777 107),Z3231,Z3980⟩,⟨Z1001,Z2135,Z3446,(R Z4079 u106 106)⟩⟩,⟨⟨(R u70 Z271 70),Z1375,Z2627,Z3782⟩,⟨Z548,(R u96 (R u91 Z1561 91) 96),Z2850,(R Z3917 u106 106)⟩,⟨(R u1 Z802 1),Z1852,(R u96 Z3294 96),Z4004⟩,⟨Z1079,(R u107 Z2259 107),Z3519,Z4111⟩⟩,⟨⟨(R u7 Z296 7),(R u96 Z1413 96),Z2693,Z3825⟩,⟨(R Z602 u5 5),(R u96 Z1620 96),Z2909,Z3937⟩,⟨Z863,(R u70 Z1951 70),Z3328,(R Z4023 u109 109)⟩,⟨(R u7 Z1129 7),(R u48 Z2340 48),Z3602,(R Z4139 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4166,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1226 57),(R (R Z2432 u109 109) u112 112),Z3665⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1478 u125 125),Z2788,Z3866⟩,⟨(R u70 Z679 70),Z1704,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3968⟩,⟨Z947,Z2005,Z3388,Z4049⟩⟩,⟨⟨Z163,(R Z1295 u58 58),Z2548,Z3756⟩,⟨Z459,(R u96 Z1518 96),Z2836,Z3900⟩,⟨(R u71 Z729 71),Z1800,(R (R Z3236 u59 59) u64 64),Z3984⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2142 u41 41) u58 58),Z3470,(R Z4085 u53 53)⟩⟩,⟨⟨(R u70 Z275 70),Z1395,(R (R Z2642 u113 113) u123 123),Z3787⟩,⟨Z557,(R u96 (R u91 Z1566 91) 96),Z2862,(R Z3925 u114 114)⟩,⟨(R u1 Z811 1),(R u6 Z1912 6),Z3301,Z4008⟩,⟨(R u70 Z1097 70),(R (R Z2299 u41 41) u61 61),Z3546,(R Z4117 u106 106)⟩⟩,⟨⟨(R u71 Z302 71),Z1417,(R (R Z2747 u113 113) u125 125),Z3829⟩,⟨(R u6 Z638 6),(R u96 Z1634 96),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3942⟩,⟨(R Z894 u114 114),(R u7 Z1967 7),Z3337,Z4028⟩,⟨(R u71 Z1153 71),(R u48 Z2345 48),Z3613,(R Z4150 u114 114)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1270,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3690⟩,⟨(R u1 Z382 1),Z1487,(R Z2804 u114 114),Z3875⟩,⟨(R u7 Z695 7),Z1715,(R (R Z3184 u58 58) u64 64),Z3972⟩,⟨(R Z973 u52 52),(R u48 Z2022 48),Z3417,(R Z4056 u114 114)⟩⟩,⟨⟨Z189,(R (R Z1318 u89 89) u122 122),(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨(R u91 Z506 91),(R u96 Z1523 96),Z2840,Z3904⟩,⟨(R u48 Z752 48),(R (R Z1823 u44 44) u52 52),Z3247,Z3992⟩,⟨(R Z1051 u69 69),(R u107 (R u105 Z2200 105) 107),Z3500,Z4089⟩⟩,⟨⟨(R u70 Z279 70),(R u91 Z1405 91),Z2679,Z3810⟩,⟨Z577,(R u91 Z1572 91),(R Z2883 u64 64),(R Z3929 u53 53)⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1923 6),(R Z3311 u112 112),Z4012⟩,⟨(R u70 Z1103 70),(R u48 Z2331 48),Z3566,(R Z4121 u106 106)⟩⟩,⟨⟨(R u71 Z310 71),Z1421,Z2753,Z3835⟩,⟨(R u6 Z648 6),(R u96 Z1638 96),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3946⟩,⟨Z905,(R u7 Z1976 7),Z3352,Z4032⟩,⟨Z1170,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3635,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4159 u53 53),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u96 Z1198 96),(R u48 Z2386 48),Z3653⟩,⟨(R u7 (R u6 Z316 6) 7),Z1445,Z2768,Z3854⟩,⟨(R u70 Z664 70),(R u1 Z1653 1),(R (R Z3100 u122 122) u123 123),Z3955⟩,⟨Z928,(R u71 Z1994 71),Z3376,(R Z4041 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1277,(R u57 Z2490 57),Z3712⟩,⟨Z425,Z1500,Z2815,Z3881⟩,⟨(R u7 Z706 7),Z1752,(R (R Z3209 u122 122) u125 125),Z3977⟩,⟨Z984,Z2049,Z3441,Z4061⟩⟩,⟨⟨(R u6 Z261 6),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨Z535,Z1550,Z2846,Z3912⟩,⟨(R Z787 u112 112),Z1849,(R (R Z3263 u123 123) u125 125),(R Z4001 u114 114)⟩,⟨(R u6 Z1073 6),(R (R u107 Z2221 107) u123 123),Z3512,(R Z4108 u53 53)⟩⟩,⟨⟨(R u7 Z293 7),(R u91 Z1410 91),Z2690,Z3820⟩,⟨Z596,(R u96 Z1615 96),Z2906,Z3934⟩,⟨Z856,(R u70 Z1941 70),Z3321,Z4018⟩,⟨(R u7 Z1124 7),Z2336,Z3591,(R Z4136 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4163,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1212,Z2398,Z3660⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1454 u61 61),(R Z2777 u53 53),Z3861⟩,⟨(R u70 Z673 70),Z1696,(R Z3104 u122 122),(R Z3962 u109 109)⟩,⟨Z937,(R u71 Z2002 71),Z3384,Z4045⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1292 u58 58),(R u57 Z2503 57),Z3735⟩,⟨Z437,(R u96 Z1511 96),Z2833,Z3885⟩,⟨(R u71 Z720 71),(R u107 Z1780 107),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3981⟩,⟨Z1002,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3454,(R Z4081 u109 109)⟩⟩,⟨⟨(R u70 Z272 70),Z1389,Z2630,Z3783⟩,⟨(R Z551 u44 44),(R u96 Z1562 96),Z2856,(R Z3918 u106 106)⟩,⟨(R u1 Z804 1),(R (R Z1875 u5 5) u53 53),Z3295,(R Z4005 u53 53)⟩,⟨(R u70 Z1089 70),Z2269,Z3524,Z4112⟩⟩,⟨⟨(R u7 Z297 7),(R u96 Z1414 96),(R Z2695 u114 114),Z3826⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u96 Z1623 96),Z2910,Z3938⟩,⟨Z866,Z1952,Z3331,(R Z4025 u114 114)⟩,⟨(R u7 Z1130 7),(R u48 Z2341 48),Z3606,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4167,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1234 57),(R u48 Z2437 48),Z3666⟩,⟨(R u1 Z373 1),(R (R Z1480 u89 89) u125 125),Z2793,Z3868⟩,⟨(R u7 Z688 7),Z1705,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z3969 u53 53)⟩,⟨Z951,Z2011,Z3390,Z4051⟩⟩,⟨⟨Z164,Z1312,Z2551,Z3758⟩,⟨(R (R Z469 u73 73) u106 106),(R u96 Z1519 96),Z2837,Z3901⟩,⟨(R u71 Z730 71),Z1806,(R (R Z3237 u59 59) u61 61),Z3987⟩,⟨Z1041,(R (R Z2143 u44 44) u58 58),Z3472,Z4086⟩⟩,⟨⟨(R u70 Z276 70),(R u96 (R u91 Z1402 91) 96),(R (R Z2644 u113 113) u123 123),Z3789⟩,⟨Z560,(R u96 (R u91 Z1567 91) 96),Z2869,(R Z3926 u114 114)⟩,⟨(R u65 Z821 65),(R u6 Z1915 6),(R u96 Z3303 96),Z4009⟩,⟨(R u70 Z1099 70),(R (R Z2301 u41 41) u61 61),Z3550,(R (R Z4118 u53 53) u106 106)⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1418 96),(R (R Z2748 u113 113) u125 125),Z3830⟩,⟨(R u6 Z641 6),(R u96 Z1635 96),Z3052,Z3943⟩,⟨(R Z896 u114 114),(R u7 Z1968 7),Z3339,Z4029⟩,⟨(R u71 Z1155 71),Z2346,Z3620,(R Z4151 u114 114)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1271,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3696⟩,⟨(R u1 Z385 1),Z1488,Z2806,Z3876⟩,⟨(R u7 Z700 7),Z1716,Z3204,Z3973⟩,⟨(R Z974 u52 52),(R u48 Z2025 48),Z3433,Z4057⟩⟩,⟨⟨Z190,(R (R Z1319 u89 89) u122 122),(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨(R u107 (R u91 Z510 91) 107),Z1526,Z2841,Z3905⟩,⟨(R Z760 u32 32),(R (R Z1824 u44 44) u52 52),(R (R Z3258 u123 123) u125 125),(R Z3993 u106 106)⟩,⟨(R Z1053 u69 69),(R u107 Z2203 107),Z3501,(R Z4102 u106 106)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 (R u91 Z1406 91) 96),Z2680,Z3813⟩,⟨Z578,(R u91 Z1573 91),(R (R Z2884 u52 52) u64 64),(R Z3930 u53 53)⟩,⟨Z845,(R u6 Z1924 6),Z3317,Z4013⟩,⟨Z1110,(R u48 Z2332 48),Z3568,(R Z4122 u106 106)⟩⟩,⟨⟨(R u71 Z311 71),Z1428,Z2764,Z3837⟩,⟨(R u6 Z650 6),(R u96 Z1639 96),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3947⟩,⟨(R Z919 u27 27),(R u7 Z1977 7),Z3353,Z4034⟩,⟨Z1176,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3641,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4160 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1200 96),(R u48 Z2390 48),Z3654⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1450 u61 61),Z2770,Z3858⟩,⟨(R u70 Z667 70),(R u1 Z1659 1),(R (R Z3101 u122 122) u123 123),(R Z3957 u106 106)⟩,⟨(R u91 Z929 91),(R u71 Z1997 71),Z3378,Z4042⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1283,(R u57 Z2496 57),Z3713⟩,⟨Z431,(R Z1502 u32 32),Z2823,Z3882⟩,⟨Z709,(R Z1768 u43 43),(R Z3210 u122 122),Z3978⟩,⟨Z990,(R Z2059 u112 112),Z3443,Z4062⟩⟩,⟨⟨(R u6 Z262 6),(R (R u91 Z1373 91) u123 123),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨Z539,(R (R Z1555 u27 27) u32 32),Z2847,Z3915⟩,⟨Z792,Z1850,Z3291,(R Z4002 u114 114)⟩,⟨(R u6 Z1074 6),(R u107 Z2257 107),Z3514,Z4109⟩⟩,⟨⟨(R u7 Z294 7),(R u91 Z1411 91),Z2691,Z3823⟩,⟨Z599,(R u96 Z1617 96),Z2907,Z3935⟩,⟨Z858,(R u70 Z1944 70),Z3323,Z4020⟩,⟨(R u7 Z1126 7),Z2337,Z3596,(R Z4137 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4164,Z35,Z35⟩,(R u57 Z1223 57),(R u107 Z2425 107),Z3661⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1476 u89 89) u125 125),Z2781,Z3862⟩,⟨(R u70 Z674 70),Z1698,Z3158,(R Z3965 u114 114)⟩,⟨(R u91 Z939 91),(R u71 Z2003 71),Z3385,Z4046⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1293 u58 58),(R Z2511 u53 53),Z3737⟩,⟨Z440,Z1513,Z2834,Z3897⟩,⟨(R u71 Z723 71),(R u107 Z1789 107),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3982⟩,⟨Z1003,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3465,(R Z4083 u114 114)⟩⟩,⟨⟨(R u70 Z273 70),Z1390,Z2639,Z3784⟩,⟨(R Z552 u44 44),(R u96 Z1564 96),Z2858,(R Z3921 u109 109)⟩,⟨(R u1 Z806 1),Z1905,(R u96 Z3297 96),(R Z4006 u53 53)⟩,⟨(R u70 Z1093 70),(R (R Z2275 u106 106) u112 112),Z3531,(R (R Z4114 u106 106) u109 109)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1415,(R Z2696 u114 114),Z3827⟩,⟨Z633,(R u96 Z1626 96),Z2911,Z3939⟩,⟨Z873,Z1958,Z3333,Z4026⟩,⟨(R u71 Z1144 71),(R u48 Z2342 48),Z3610,(R (R Z4148 u53 53) u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1235 57),(R u48 Z2439 48),Z3670⟩,⟨(R u1 Z376 1),Z1481,Z2794,Z3873⟩,⟨(R u7 Z691 7),Z1707,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3970 u53 53)⟩,⟨Z952,(R u48 Z2016 48),Z3401,(R Z4052 u106 106)⟩⟩,⟨⟨Z187,(R Z1316 u89 89),Z2560,Z3759⟩,⟨(R (R Z472 u73 73) u106 106),(R u96 Z1520 96),Z2838,Z3902⟩,⟨Z739,Z1812,Z3245,Z3988⟩,⟨Z1043,(R u107 (R u105 Z2197 105) 107),Z3488,Z4087⟩⟩,⟨⟨(R u70 Z277 70),(R u91 Z1403 91),(R (R Z2646 u113 113) u123 123),Z3791⟩,⟨Z574,(R u96 Z1569 96),(R (R Z2880 u52 52) u64 64),Z3927⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),(R u96 Z3305 96),Z4010⟩,⟨(R u70 Z1100 70),Z2329,Z3563,(R Z4119 u106 106)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1419 96),(R (R Z2751 u113 113) u125 125),Z3831⟩,⟨(R u6 Z644 6),(R u96 Z1636 96),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3944⟩,⟨Z898,(R u7 Z1971 7),Z3341,Z4030⟩,⟨(R u71 Z1156 71),Z2348,Z3632,(R Z4152 u114 114)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1272,(R (R u48 Z2459 48) u64 64),Z3707⟩,⟨(R Z391 u41 41),Z1490,Z2811,Z3877⟩,⟨(R u7 Z701 7),Z1718,(R (R Z3205 u122 122) u125 125),Z3974⟩,⟨(R Z975 u52 52),(R u48 Z2028 48),Z3434,(R Z4058 u53 53)⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1320 u89 89) u122 122),(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨(R u107 (R u91 Z519 91) 107),Z1532,Z2843,Z3906⟩,⟨(R u96 Z768 96),(R (R Z1825 u44 44) u52 52),(R (R Z3259 u123 123) u125 125),(R Z3994 u106 106)⟩,⟨Z1057,(R u107 Z2205 107),Z3505,(R Z4104 u109 109)⟩⟩,⟨⟨(R u7 Z285 7),(R u96 (R u91 Z1407 91) 96),Z2681,Z3816⟩,⟨Z579,(R u91 Z1578 91),(R (R Z2885 u52 52) u64 64),Z3931⟩,⟨Z847,(R u6 Z1925 6),Z3318,Z4014⟩,⟨(R u7 Z1116 7),(R u48 Z2333 48),Z3569,(R (R Z4133 u109 109) u114 114)⟩⟩,⟨⟨(R u71 Z313 71),Z1431,Z2765,Z3839⟩,⟨(R u6 Z653 6),(R u1 Z1644 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3948⟩,⟨(R Z924 u27 27),(R u7 Z1978 7),Z3372,Z4036⟩,⟨(R Z1184 u32 32),Z2382,Z3642,Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469411 ok2469411)
