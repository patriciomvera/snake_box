import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419347177) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 3506535) (lf 29140078370853) (lf 29140078370853)) (lf 1432213954964602910) (lf 123709622493337)) (node (node (lf 1679533) (lf 141304359002337) (lf 1679533) (lf 1679533)) (node (lf 10994736881380318609451) (lf 12483338298) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5704851525) (lf 123710025162911)) (node (node (lf 47830836371475) (lf 3522841) (lf 47830836371475) (lf 47830836371475)) (node (lf 16174686383) (lf 12483436602) (lf 16174686383) (lf 16174686383)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 12684861595) (lf 3391811) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 117660227125306) (lf 16711622825) (lf 16711622825)) (lf 114912858317001) (lf 1135039063399416012))) (node (node (node (lf 1597587) (lf 3080313) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 3441009) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 14832853147)) (node (node (lf 1433759) (lf 17249018081) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 16107217008) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 1843297)) (node (node (lf 31338296188951) (lf 3162407) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538661834789) (lf 16107315312) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 6375596059) (lf 3457353) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487979) (lf 136352864600136) (lf 33539064487979) (lf 33539064487979)) (lf 1745043) (lf 61030076833871))) (node (node (node (lf 581639) (lf 68726792364093) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 3539321) (lf 26940786663461) (lf 26940786663461)) (lf 17248526497) (lf 12839492374438441746460)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 12080701492) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3457325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 128653061865496) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 131407546245291)) (node (node (lf 53328528793625) (lf 3424597) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (lf 14295802005) (lf 140203773485287))) (node (node (node (lf 630801) (lf 210015244632158) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 3539327) (lf 128104984289445) (lf 128104984289445)) (lf 6644359235) (lf 9298167940976408625308)) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 15704580202) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 6644342821)) (node (node (lf 120409073901723) (lf 3309881) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 68726792478765)) (node (node (lf 2885984291) (lf 3375457) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 139653010145376) (lf 139100906021045) (lf 139100906021045)) (lf 119311441649815) (lf 62129856716849)))) (node (node (node (node (lf 286727) (lf 141303419314385) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 3457387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325179) (lf 136904298930377)) (node (node (lf 647185) (lf 17249067257) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 14228168788) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686377) (lf 14228267092) (lf 16174686377) (lf 16174686377)) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (node (lf 16711622837) (lf 128655343566906) (lf 16711622837) (lf 16711622837)) (lf 132505178595529) (lf 1135039063399170220))) (node (node (node (lf 73733) (lf 25233924152) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3391859) (lf 96218610196643) (lf 96218610196643)) (lf 17248542909) (lf 14698504347)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 16912523388) (lf 7315234853) (lf 7315234853)) (lf 98531217821735768159698950) (lf 1585320401457348688)) (node (node (lf 10330428900450345598996) (lf 3326247) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538930286613) (lf 16912621692) (lf 33538930286613) (lf 33538930286613)) (lf 13758980293) (lf 1080992019110232232)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051498) (lf 14631469140) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794243) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 3391869) (lf 26940786647049) (lf 26940786647049)) (lf 17248428193) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 13422878792) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3326257) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 139648178307096) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3359063) (lf 10805829789) (lf 10805829789)) (node (lf 68723570860077) (lf 15034171488) (lf 68723570860077) (lf 68723570860077)) (lf 1761367) (lf 140203773485231))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 1106053) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1614019) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 16644104312) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769540) (lf 195719646969892)) (node (node (lf 1286173) (lf 3506491) (lf 1286173) (lf 1286173)) (node (lf 66524279021593) (lf 116560312827956) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 6644097059) (lf 3490145) (lf 6644097059) (lf 6644097059)) (node (lf 12685058205) (lf 138553901154406) (lf 12685058205) (lf 12685058205)) (lf 999917878962077846) (lf 13577312605488510795824)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3342701) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 9150593986187843240136)) (node (node (lf 647215) (lf 141304224751857) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 1785989) (lf 129205167055019) (lf 129205167055019)) (lf 954875284410613892) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 1786001) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 8117414157133615939732) (lf 3162439) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416524441) (lf 139650460008506) (lf 12416524441) (lf 12416524441)) (lf 132506252353741) (lf 62129856929871))) (node (node (node (lf 1122437) (lf 136904835801273) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 3539315) (lf 127005338443943) (lf 127005338443943)) (lf 12819243169) (lf 68725987057749)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 1585320401323032608)) (node (node (lf 88520954929301) (lf 3457321) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 61030211084331)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (node (lf 11584834533905444192282) (lf 131955623329876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995510293) (lf 140203907735787))) (node (node (node (lf 79791760533807327459983364) (lf 140754468831452) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 3506557) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970829394080) (lf 123709890928845)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 14362402902) (lf 4228243499) (lf 4228243499)) (lf 1477220814650114056) (lf 811043)) (node (node (lf 1270031589472165906) (lf 3424565) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416508055) (lf 116559507521576) (lf 12416508055) (lf 12416508055)) (lf 7449862223) (lf 7584194667)) (node (node (lf 15100813471) (lf 3490135) (lf 15100813471) (lf 15100813471)) (node (lf 11658617006051033448476) (lf 16644784248) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 188022797295638) (lf 9372026984762366017710))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 17046757502) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3309885) (lf 2214830101) (lf 2214830101)) (node (lf 1515701) (lf 126455917625396) (lf 1515701) (lf 1515701)) (lf 62128917192783) (lf 110016824881924623630434348)) (node (node (lf 11208532131) (lf 3424613) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 138554169589866) (lf 139100905971885) (lf 139100905971885)) (lf 123709622509769) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 1204359) (lf 1204359)) (node (lf 810742502202318980) (lf 3309935) (lf 810742502202318980) (lf 810742502202318980)) (lf 17114325179) (lf 9150593986187843141784)) (node (node (lf 1695889) (lf 17249050865) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 15436128358) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 9371954918371161194654)) (node (node (lf 14429708439) (lf 3178789) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 15436226662) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3342663) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 8855446076609906933904) (lf 62129856897071))) (node (node (node (lf 1105927) (lf 136904768684216) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 3424633) (lf 15503515811) (lf 15503515811)) (lf 12685090977) (lf 68725718556749)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 10201653272) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 117657945423896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3244369) (lf 14966579351) (lf 14966579351)) (node (lf 104466222637210) (lf 14631485526) (lf 104466222637210) (lf 104466222637210)) (lf 1531274456545656852) (lf 132507192058063))) (node (node (node (lf 7379382255801213173892) (lf 139104060407996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 15033491552) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3178809) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752191638) (lf 126455112319016) (lf 12752191638) (lf 12752191638)) (lf 14966989007) (lf 8389501035)) (node (node (lf 15100813465) (lf 3342685) (lf 15100813465) (lf 15100813465)) (node (lf 12685107357) (lf 128657893703776) (lf 12685107357) (lf 12685107357)) (lf 14967054551) (lf 9372022478413690945710))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 5167947843) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3408153) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 11275477032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1486230763086635074) (lf 1612345298024710182)) (node (node (lf 6241361941) (lf 3309887) (lf 6241361941) (lf 6241361941)) (node (lf 1515689) (lf 138550545711156) (lf 1515689) (lf 1515689)) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 1351717) (lf 3359079) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (lf 119311441666201) (lf 141303419363561))))) (node (node (node (node (node (lf 286725) (lf 132507057856721) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 3359083) (lf 3020234789) (lf 3020234789)) (lf 1564859) (lf 136903762026697)) (node (node (lf 918828892453732484) (lf 17249067261) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 13422362629) (lf 102816082665643) (lf 102816082665643)) (lf 5704884293) (lf 140202833862863)) (node (node (lf 10256524826167014998022) (lf 3162395) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879686313) (lf 13422362641) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3457347) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 14631256122) (lf 16711622809) (lf 16711622809)) (lf 123709085573325) (lf 1135039063399415980))) (node (node (node (lf 1597603) (lf 25233924152) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 3457393) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341497) (lf 121510733373595)) (node (node (lf 1695903) (lf 17248952545) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 16643981317) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 53332690051153)) (node (node (lf 31338296188949) (lf 3211559) (lf 31338296188949) (lf 31338296188949)) (node (lf 33538661834773) (lf 16643981329) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 136904835670185)) (node (node (lf 4228112407) (lf 3490121) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 138551887888456) (lf 33539064487963) (lf 33539064487963)) (lf 1794263) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 208915598770268) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 3187075) (lf 31338833174565) (lf 31338833174565)) (lf 12416589985) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 12482723847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 131951596797976) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 130307900137643)) (node (node (lf 53328528777241) (lf 3473749) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 136353804124246) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237781) (lf 131407411994831))) (node (node (node (lf 237573) (lf 210015244632126) (lf 237573) (lf 237573)) (node (lf 128105521225897) (lf 57349) (lf 128105521225897) (lf 128105521225897)) (lf 11880144576919061954627) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 16107044871) (lf 11745452199) (lf 11745452199)) (lf 128107668906181) (lf 7315431461)) (node (node (lf 120409073868947) (lf 3359035) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638497305) (lf 139649252048936) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 8389533805)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021037) (lf 128658296356966) (lf 139100906021037) (lf 139100906021037)) (lf 14967038103) (lf 62129722499121)))) (node (node (node (node (lf 286739) (lf 141303419314353) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3178861) (lf 95119098552483) (lf 95119098552483)) (lf 1564847) (lf 123709622395033)) (node (node (lf 253959) (lf 141304358904033) (lf 253959) (lf 253959)) (node (lf 129205167038635) (lf 14362001413) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 10268893331) (lf 3178785) (lf 10268893331) (lf 10268893331)) (node (lf 8855234388183685070992) (lf 14362001425) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 127558852591782)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (node (lf 101716973658265) (lf 131953878499386) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353743) (lf 1957999))) (node (node (node (lf 172037) (lf 141303956185305) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 3424627) (lf 11342766243) (lf 11342766243)) (lf 12819308721) (lf 999920078253801626)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 17046683653) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 1585320401457348640)) (node (node (lf 10330428896601853558792) (lf 3375401) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638464533) (lf 17046683665) (lf 31339638464533) (lf 31339638464533)) (lf 14832738507) (lf 1117020816129196200)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455804051482) (lf 123159530176596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1794195) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 3416479) (lf 31338833158153) (lf 31338833158153)) (lf 855787295642878112) (lf 139103053766869)) (node (node (lf 1220755) (lf 3227913) (lf 1220755) (lf 1220755)) (node (lf 4228259887) (lf 14227767303) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 843875)) (node (node (lf 1269787) (lf 3309875) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 98967321215016) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 129758144315562)) (node (node (lf 123705863954589) (lf 3408215) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 15436824678) (lf 68723570860061) (lf 68723570860061)) (lf 52232641372183) (lf 140203773452495))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 139269) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 16912449543) (lf 16040452263) (lf 16040452263)) (lf 7969930299079227113608) (lf 1603340847549022244)) (node (node (lf 2214830107) (lf 3522875) (lf 2214830107) (lf 2214830107)) (node (lf 1405154423310975000) (lf 117659824472116) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1712209) (lf 68727060930605)) (node (node (lf 3422904355) (lf 3514795) (lf 3422904355) (lf 3422904355)) (node (lf 16980091061) (lf 139653412798566) (lf 16980091061) (lf 16980091061)) (lf 123709622509781) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 3162479) (lf 774711505958748292) (lf 774711505958748292)) (lf 17114325151) (lf 8265118743802991411352)) (node (node (lf 9961593105864873607174) (lf 141304224751841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 15033171973) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965060) (lf 140202699579551)) (node (node (lf 14429659287) (lf 3293473) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 15033171985) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 132506789404873)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 116561655005256) (lf 16711622825) (lf 16711622825)) (lf 132506252353737) (lf 62129856929839))) (node (node (node (lf 1220741) (lf 140754200363224) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 3252619) (lf 15503532199) (lf 15503532199)) (lf 17248542897) (lf 53332555767837)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 101715094462613) (lf 3506473) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782356) (lf 102264782405656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 59930565173291)) (node (node (lf 12819095707) (lf 3359055) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (lf 186923151433796) (lf 132507192090831))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 3539325) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970560958624) (lf 139103322218709)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 1785863) (lf 7449468971) (lf 7449468971)) (lf 1477224663142154248) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3473717) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819161239) (lf 117659019165736) (lf 12819161239) (lf 12819161239)) (lf 100949364644900102929465414) (lf 68727060930667)) (node (node (lf 10805813401) (lf 3178845) (lf 10805813401) (lf 10805813401)) (node (lf 11658900734477227884572) (lf 16913219708) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 188022327394326) (lf 8855513644349823500462))) (node (node (node (lf 1417361) (lf 140754603065566) (lf 1417361) (lf 1417361)) (node (lf 32438747504683) (lf 10200743941) (lf 32438747504683) (lf 32438747504683)) (lf 42336097181763) (lf 12913153249393488019486)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 10200743953) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 4093911069) (lf 3162431) (lf 4093911069) (lf 4093911069)) (node (lf 12416622761) (lf 128654940913716) (lf 12416622761) (lf 12416622761)) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 11476967587) (lf 3457381) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971869) (lf 139653681234026) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930391) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 14967087323)) (node (node (lf 1302663) (lf 17249050849) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 15704342533) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 7895918115861830975622) (lf 3195173) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286643) (lf 15704342545) (lf 33538930286643) (lf 33538930286643)) (lf 5436448837) (lf 128108608430249)) (node (node (lf 6375612447) (lf 3375433) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399027) (lf 126457259802696) (lf 34638710399027) (lf 34638710399027)) (lf 1761493) (lf 69826572574799))) (node (node (node (lf 73735) (lf 1153058409375531192) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 3449251) (lf 15503581351) (lf 15503581351)) (lf 17248526521) (lf 68725718556701)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 11274616839) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 123709890896033)) (node (node (lf 119309428007061) (lf 3244331) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447589) (lf 14630977560) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 13355938164705535279146)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 123159664394326) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545656852) (lf 132507192058031))) (node (node (node (lf 7379454313395251101828) (lf 1153060608667254972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 3441023) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 15435874311) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (node (lf 12349390998) (lf 128654135607336) (lf 12349390998) (lf 12349390998)) (lf 16040730831) (lf 7315742797)) (node (node (lf 8264866511433774596240) (lf 3162463) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16980091067) (lf 131956428636256) (lf 16980091067) (lf 16980091067)) (lf 14564384967) (lf 1974385))) (node (node (node (lf 1679493) (lf 140203706269886) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 12080021509) (lf 58827831861283) (lf 58827831861283)) (lf 5704818755) (lf 123710025195679)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 12080021521) (lf 11879702701) (lf 11879702701)) (lf 1486246156383649867) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 1515673) (lf 139650057355316) (lf 1515673) (lf 1515673)) (lf 101553310987325458780586000) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 3408231) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823216705567) (lf 138555109113976) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043033) (lf 132507192074449))))) (node (node (node (node (node (lf 548869) (lf 132507057856689) (lf 548869) (lf 548869)) (node (lf 3557105701) (lf 3391851) (lf 3557105701) (lf 3557105701)) (lf 12819325103) (lf 119311307448473)) (node (node (lf 253969) (lf 141304358969585) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 13422862408) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 10256777027746147745798) (lf 3195163) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132503030833321) (lf 13422960712) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 10805813397) (lf 3490115) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 123157785346106) (lf 12416622761) (lf 12416622761)) (lf 132505178595533) (lf 1080994218401956012))) (node (node (node (lf 873787397950718084) (lf 25233924152) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144904496058220550) (lf 3482023) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12819341489) (lf 14967070923)) (node (node (lf 1695919) (lf 9482770506747171700960) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 16644087928) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 53332690051105)) (node (node (lf 84626873552489231146975240) (lf 3227943) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 29140480991253) (lf 16644186232) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 1117024664621465800)) (node (node (lf 6375596055) (lf 3539273) (lf 6375596055) (lf 6375596055)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (lf 1761475) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 208915598770236) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 3219847) (lf 31338833174537) (lf 31338833174537)) (lf 17248493745) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 12483354682) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524836) (lf 136349643374616) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 130857723322570)) (node (node (lf 10625473221738958618640) (lf 3490133) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064504349) (lf 138552827412566) (lf 33539064504349) (lf 33539064504349)) (lf 119311307415701) (lf 131407411994799))) (node (node (node (lf 368645) (lf 210015244501054) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 1105925) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 16107233392) (lf 12819226795) (lf 12819226795)) (lf 128106595131529) (lf 195720318304324)) (node (node (lf 837756402579759250) (lf 3391803) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 7584194637)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021021) (lf 131956831289446) (lf 139100906021021) (lf 139100906021021)) (lf 14430036119) (lf 1657386792662171728)))) (node (node (node (node (lf 548883) (lf 132506789224625) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3195245) (lf 99517145063587) (lf 99517145063587)) (lf 1564831) (lf 136904298930329)) (node (node (lf 385055) (lf 17249067249) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 14362386518) (lf 102816082649251) (lf 102816082649251)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 14362484822) (lf 3959857203) (lf 3959857203)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3260741) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280873) (lf 136351925076026) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556937) (lf 62129856929895))) (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3473779) (lf 127004935774371) (lf 127004935774371)) (lf 12819308705) (lf 1810525)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 17046741118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118210990497987) (lf 12986944728738600452128)) (node (node (lf 10330428900450345598984) (lf 3408169) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 17046839422) (lf 33538661720085) (lf 33538661720085)) (lf 15906480331) (lf 1117024664621220008)) (node (node (lf 12819112095) (lf 3260747) (lf 12819112095) (lf 12819112095)) (node (lf 11584834534455803985946) (lf 126458065109076) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 981902380739608722) (lf 110620845065368920025317422))) (node (node (node (lf 40134926082057) (lf 141304224653533) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 3441021) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153025970829459632) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3293449) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 14228185172) (lf 7449485359) (lf 7449485359)) (lf 1477224663142154308) (lf 876643)) (node (node (lf 32437539397651) (lf 3375413) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 102265856147496) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 130857655943338)) (node (node (lf 10805829785) (lf 3424599) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810925) (lf 15705260138) (lf 68723570810925) (lf 68723570810925)) (lf 188022797295686) (lf 140203773452463))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 1187845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630403) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 16912539772) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 195720318058532)) (node (node (lf 1946378261) (lf 3178813) (lf 1946378261) (lf 1946378261)) (node (lf 1405189058262892568) (lf 14631206964) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 53331750412361) (lf 8389501005)) (node (node (lf 6644129827) (lf 3375461) (lf 6644129827) (lf 6644129827)) (node (lf 16980091053) (lf 131957099724906) (lf 16980091053) (lf 16980091053)) (lf 136903762043093) (lf 1657386792661942320)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 3211631) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325103) (lf 9150593986187843240088)) (node (node (lf 1302673) (lf 17249050873) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 10671546515) (lf 3359011) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 15033573472) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 132506789404841)) (node (node (lf 2214846491) (lf 3227975) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 117661166649416) (lf 16711622809) (lf 16711622809)) (lf 8265082710607389065360) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 3375481) (lf 11745419427) (lf 11745419427)) (lf 17248542881) (lf 68725987057741)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 1187975) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 3522857) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363446580124630417428) (lf 109961363914776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 138552693194836) (lf 105015911211163) (lf 105015911211163)) (lf 186923151433748) (lf 132507192090799))) (node (node (node (lf 110512261243017) (lf 140754468700348) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145800) (lf 3359103) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153024871049330848) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 1785991) (lf 4228243495) (lf 4228243495)) (lf 1477224663142137864) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954029718) (lf 14631108648) (lf 104465954029718) (lf 104465954029718)) (lf 14027448523) (lf 62129722712141)) (node (node (lf 123705863938201) (lf 3195229) (lf 123705863938201) (lf 123705863938201)) (node (lf 12685107381) (lf 17047437438) (lf 12685107381) (lf 12685107381)) (lf 1540282755446259734) (lf 9372026984762365821102))) (node (node (node (lf 1679505) (lf 140754603065534) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 10201636888) (lf 32438613270563) (lf 32438613270563)) (lf 4899512387) (lf 123710025195735)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 10201735192) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 1612349146651181126)) (node (node (lf 6241394717) (lf 3211583) (lf 6241394717) (lf 6241394717)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 11476983971) (lf 3506533) (lf 11476983971) (lf 11476983971)) (node (lf 9298010295745849426076) (lf 136355548954736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622509721) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 24831082546) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 3375473) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 122610379350171)) (node (node (lf 1433735) (lf 141303956250849) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 15704563818) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 9371954918370892693662)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 15704662122) (lf 31339638579237) (lf 31339638579237)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 2080595991) (lf 3408201) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399019) (lf 128656283091016) (lf 34638710399019) (lf 34638710399019)) (lf 1794261) (lf 69826572574767))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3473785) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685025441) (lf 12839366271999003951132)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 11275395112) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 123709622460577)) (node (node (lf 119307817394313) (lf 3260715) (lf 119307817394313) (lf 119307817394313)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103366643761306) (lf 126458199326806) (lf 103366643761306) (lf 103366643761306)) (lf 14832836821) (lf 140203907735759))) (node (node (node (lf 237585) (lf 2089087) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 3473791) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 15436144742) (lf 11879702695) (lf 11879702695)) (lf 114912455614601) (lf 7315677253)) (node (node (lf 102815008776339) (lf 3227961) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954029718) (lf 131952670539816) (lf 104465954029718) (lf 104465954029718)) (lf 13893198023) (lf 7315742765)) (node (node (lf 1335331) (lf 3277151) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 136354475212896) (lf 103916399665325) (lf 103916399665325)) (lf 14564384919) (lf 62129856946257))) (node (node (node (lf 1417373) (lf 141304359002361) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 12080685108) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3473689) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 12080783412) (lf 11879702697) (lf 11879702697)) (lf 1486246156249423938) (lf 131407277777095)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 2039993) (lf 109963645616186) (lf 2039993) (lf 2039993)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 2751766563) (lf 3424615) (lf 2751766563) (lf 2751766563)) (node (lf 1432179320012783646) (lf 139654620758136) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 123709622493385) (lf 132507192074417))))) (node (node (node (node (node (lf 155655) (lf 132507057660081) (lf 155655) (lf 155655)) (node (lf 3557138469) (lf 3441003) (lf 3557138469) (lf 3557138469)) (lf 12819325087) (lf 136903762026649)) (node (node (lf 385041) (lf 141304358969569) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 14227767301) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 10256777031044682629126) (lf 3244315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686381) (lf 14227767313) (lf 16174686381) (lf 16174686381)) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 12416622745) (lf 126456320278586) (lf 12416622745) (lf 12416622745)) (lf 123709085573321) (lf 1135037413930401964))) (node (node (node (lf 1089541) (lf 25233924152) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 3359091) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819341473) (lf 14967070875)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 16912449541) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 10330320810210796666888) (lf 3309863) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538930286629) (lf 16912449553) (lf 33538930286629) (lf 33538930286629)) (lf 14027432139) (lf 1117024664621465768)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (lf 1761427) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 208915598639164) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 3375485) (lf 31339370061861) (lf 31339370061861)) (lf 17248493729) (lf 139103322218715)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 13422362631) (lf 3288719403) (lf 3288719403)) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524820) (lf 138548666662936) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 130857723322538)) (node (node (lf 10625756950164884652048) (lf 3539285) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 68723570860085) (lf 139652339056726) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740) (lf 140203773485263))) (node (node (node (lf 630789) (lf 1720444884026638398) (lf 630789) (lf 630789)) (node (lf 8560118009301034123428) (lf 1089543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 83418980840616371454885892) (lf 3178773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 16643981319) (lf 16040452267) (lf 16040452267)) (lf 128107668971721) (lf 195720318304292)) (node (node (lf 981871590655615122) (lf 3440955) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119897) (lf 109963242962996) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 7584194605)) (node (node (lf 3422871587) (lf 3473761) (lf 3422871587) (lf 3422871587)) (node (lf 12685058221) (lf 136354877866086) (lf 12685058221) (lf 12685058221)) (lf 122609976533143) (lf 1657386792662171696)))) (node (node (node (node (lf 548899) (lf 9445818464107210014928) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 3244397) (lf 99517413499043) (lf 99517413499043)) (lf 2089151) (lf 136903761928345)) (node (node (lf 647199) (lf 17249067233) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1785861) (lf 129204361715875) (lf 129204361715875)) (lf 954873085387358340) (lf 140202699612319)) (node (node (lf 10671562903) (lf 3244321) (lf 10671562903) (lf 10671562903)) (node (lf 3557187619) (lf 1785873) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (lf 132505178579145) (lf 69826572574827))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 3506547) (lf 11745435815) (lf 11745435815)) (lf 17248542905) (lf 53332555767885)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 139271) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 1585320401457250336)) (node (node (lf 10330428900450345582600) (lf 3424553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432133) (lf 1925227)) (node (node (lf 14966595743) (lf 3293515) (lf 14966595743) (lf 14966595743)) (node (lf 11584825526706189451290) (lf 128657088397396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1744981) (lf 132507192090855))) (node (node (node (lf 79790579942186610048679940) (lf 139104127525053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 3473789) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829459616) (lf 139103053766813)) (node (node (lf 1237139) (lf 3178765) (lf 1237139) (lf 1237139)) (node (lf 3154468903) (lf 14362001415) (lf 3154468903) (lf 3154468903)) (lf 12101424440460528091144) (lf 811075)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308711) (lf 109962437656616) (lf 12819308711) (lf 12819308711)) (lf 7449731143) (lf 1941613)) (node (node (lf 123705863954585) (lf 3473751) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 16107913328) (lf 68723570810909) (lf 68723570810909)) (lf 1540282755446259734) (lf 9372026984762366017742))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 1089553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663171) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 17046683655) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 1405189058262794264) (lf 123157382692916) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 62127843434569) (lf 8389500973)) (node (node (lf 87650737709102135901454371) (lf 3391845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091037) (lf 136355146301546) (lf 16980091037) (lf 16980091037)) (lf 119311441764505) (lf 1657386792527724592)))) (node (node (node (node (lf 1597573) (lf 9445818464106941382832) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 3285391) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325087) (lf 9150562459341049888920)) (node (node (lf 1433745) (lf 141304224686305) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 15435874309) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 14429642899) (lf 3522851) (lf 14429642899) (lf 14429642899)) (node (lf 11289668610479358230546) (lf 15435874321) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241755211) (lf 136904835915977)) (node (node (lf 2214846487) (lf 3260743) (lf 2214846487) (lf 2214846487)) (node (lf 136901614182553) (lf 14631370824) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3408249) (lf 127005338427555) (lf 127005338427555)) (lf 12685090993) (lf 68725987057693)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 119307817394327) (lf 3162411) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464594523139899412) (lf 116558433779736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637226) (lf 139652204838996) (lf 104466222637226) (lf 104466222637226)) (lf 186922681532436) (lf 140203907735783))) (node (node (node (lf 6198790635083801870468) (lf 1153060608667254972) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218129416) (lf 3383707) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 139103322218701)) (node (node (lf 46731190509587) (lf 3293453) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 15033171975) (lf 7449468967) (lf 7449468967)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191654) (lf 123156577386536) (lf 12752191654) (lf 12752191654)) (lf 14027448519) (lf 62129722712109)) (node (node (lf 15100813469) (lf 3277149) (lf 15100813469) (lf 15100813469)) (node (lf 12685107373) (lf 126458870415456) (lf 12685107373) (lf 12685107373)) (lf 1540282755446259734) (lf 9372026984762097385646))) (node (node (node (lf 1286277) (lf 140754602934462) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 11274616837) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3375385) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215841098488869093392) (lf 11274616849) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 58829040083011) (lf 1612349146651181094)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 93469629776035) (lf 3539301) (lf 93469629776035) (lf 93469629776035)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (lf 136903762043081) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3408241) (lf 56628003282983) (lf 56628003282983)) (lf 17114325167) (lf 14832853195)) (node (node (lf 1695879) (lf 17249018097) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 16107044869) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638579221) (lf 16107044881) (lf 31339638579221) (lf 31339638579221)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3424585) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 131954818023496) (lf 34638710399003) (lf 34638710399003)) (lf 1745091) (lf 69826438324327))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (lf 17248526513) (lf 12839492374438441811996)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 12080021511) (lf 15906218149) (lf 15906218149)) (lf 8486466154191170060422) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 126454038577176) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 128657222615126) (lf 104466155389082) (lf 104466155389082)) (lf 14832803989) (lf 140203907735727))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 3506559) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 15704342535) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 7315677221)) (node (node (lf 120407194820755) (lf 3277113) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752044182) (lf 136350717116456) (lf 12752044182) (lf 12752044182)) (lf 14966972619) (lf 68726792478797)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 138553498501216) (lf 103916399665309) (lf 103916399665309)) (lf 122610110881943) (lf 62129856946225))) (node (node (node (lf 1679517) (lf 141304359002353) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167980613) (lf 140202833862871)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 12482723857) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 10537361557) (lf 3359043) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 116560715481146) (lf 12416524441) (lf 12416524441)) (lf 101553901350691461298487312) (lf 139104396091565)) (node (node (lf 3557072931) (lf 3457383) (lf 3557072931) (lf 3557072931)) (node (lf 11732696719070832476190) (lf 139654889193596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136904298930389) (lf 132507191877809))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x358e017802d0052351c41b8a870c06094c5418a7709a2127c69c8a969ac3100c53f889f153e00b40148c9514f6326c69d802d04662a5c6afc763191d3546016802b1abe29ec18683351aa225326afc37d112a20d401383eb19360d1422a81f104b60adc1094d5d8cce35620a7c14f1546356e1be8358829f00b40158029104a28dc51e88bb117e253c498814f1a3629ec19c83c1089e11441bc82f11a91053e549814f0296356c53f835908760ee26adcaa7104a28dc45d894f005a325468d8a7a829f052c0a78d4f14f6343c1868d3d14fd053e0318a6b005a00ac0008a63110622644128aab153e28d451b8667118a22ec52a894f10ca218416c879b0126237468d88ad14f6241419a83390736053a65dc06314d6000435081c71976242a6acc8251aaf339c4324d558b9a153c4304d538f3621826a8c8c514aa21926a7c3eb06e2113a6a6c30908a5352e33b850b0c5535261268a769a8f00bc01585b69a8b134453b849f04662a5a6a1c37706b1350645f89309a7f20744a68a57144d33561b98cd49a7b0f6c1dc4d3b84a629da69cc7191a6f0e4c41a4d358c6216ea699c7b710e934c632d88509a5f28dc696ca4b149134ae45088329a5317b441c4d278bda20da692c37d081e0d62691c66310c934861c488349a3f10246084d1d917627ea68dc37106b1335653b83a7805a00a41cfc9ad04a50d5666a8930865f24ac129422594d6298c4128a35118a295443288630aa23472002c30908a9000e090819d01f6001465b8a770436000c551838106b5000e1128a770436018c001800114c60fdc16a8223124622b4482814f074e0e7c1978a7b06e60d52112ca770436018c001800114c6346c68f8225124622b4686890514f60c340a74d1f9a36209c51a88c514aa27e44e4881b1972018c535800114c634341af8a7b061a29fc0a78419120a2aac456886311ba34763d5809292af230c4ab4d1b9a1e343453d4d1987260c241364d178d261efc0534d15918a29544314d13946e2092688c3ed0105343e016802b104e28dc525894f066934361b9835a9a1723044e24d0993de1ba2683c895106d34163748d038b6e34064f98a25138533fe2db8cfd866a33ee4e28cf993d6255267bc99d19eb292c4df4cf399ca266a678c38d107133be6298952997f32fc2684ced8f2a33ae4148ce990c6339e51a8ce594ae2952671cc9314693386633882699bf1fb466eca391476288266dc49d0de9336636586e899af268466aca251479154e2a98a5499a728cc49249b3912a1e861be8834800b086c090819d01f6018c535802d005200045318005154626cc12b892b125a231445d8a55129e334c53f814f0f4224141af853d115a0fdc20c88dd1556024c16b886299a7326c6668a7a99a30c3419a49b38436018c535800114c60b244d98cb2997b0ea465ac8c512c526ce29e89b28f431e841af49b394da29941be835d081a102c0534005824200b4014800504ae26b665e89308f4329b45328417082a029a002c2c9196e04840ce806314d600045318cb3033a32d40028553918a13f651a8826800b0b240ce806700ca018c5358005000226cc4fc81511206241448488a9115a22d4485894311e2248c4d681c705f21e843cb84fd0aa532d61648cb4999f220c4284cb7833a018c0008a63196d33361868ccb805a00ac19a4cc986fa20da663c2f1037e0f041e38aa706fa225422a4cc589a233044994cb3812632cc46e4cc389a2330646089a2997f268465ec8bf147a20a265dc8a91206054265cc4a30b9a154437a4cb7820e32cc4784cb580c6000c0008a63044e248c659c8ad120a0542658c9cd1476296a657c389195b227c41a4cab896a1c2a654c8df194f28cc4ca4ca59506127c2684ca386e23272650c7b7102d0cbe016802b065e327e4138c6598ca253a64ec3eb08a9326e1bb835a99331c4444e8832992f0fac42947a1800600045318107044e128c36987a10de924f650b893c992b0c341e383309927295c4fc4c9189021ba2647c6cb0dcd3236443860d106d31c62958c70930f269c5218986990715946414c8b85261d32644c6cd0ea21ce2643c22d0e321c2a642c6cd0eb21cda501ca571405320e17680a6990322144394c7f8d9a1cfa63ec41910f531ee10d81f698f30a341df4c778f1a2f5a63ac35f06ae0e0c08d4c738c4e0efa638c52d10a131be14183ba98db11c42d94c6b8c420ee2634c7bd10fe21ca633c9ef18cb292c51b4c6390462f72630cb3d01be2dba62fca2513fd3036606801098bb10641dc4c5b81a216d262cc4070771315e23d86e498ab28f43728c53917e27ca628c4810b65313e62189c8989b127c5cc4c4b8e8221ac4294c49915a0364623c8ab002131162d98c43918a26f2614c011040e30a2620c5ab0b52009261fc64d010530f620d83be98770f946094c398e8e1d34160852d010530de46e8c3580de30ce45688d098631e3437b4c2f91520364453c8a7002130b6286874a98570044614c06f114e309e52188ce984b21f44394c199832236a611c87d10e930864e48c1f918a307651a88209837269c60cca431369305e4fc86f4982b10641db4c138ef61de40414c1187aa0ee2607c4811731303604988ab148a2372605c8dd012530264218c07917a2932602ca2714ae28d2601c4670e89300610683488aa7128c33285710aa5) (ReplayFast.packedGroup 6 0x25de0df814680c736a454b400381f6000c5518dcb00c524c604983fd11ff238450b8976874f15ac36240639ace000c55180ff01f6018c5558825081e00b40148a3d117e24c41ac835f06f2086c69d42258b0614ea031c02b0052209451b8a3f117623044a788ff025e018c1d38a7a80c7209451e88bf126228d44628a5500c629ac016802914c6346c1b883f706b621944318dad043619bc0e3890b1152236c1128093152e0b341198d489b171b4c6b1c49f0de935863258858874f333453f8db308060de41af8a7704360e9a66ac5431b15089611283f706be0d6410d8cd49a8b0e146a64005870a00124edca4313b534d617e844a9a1300bc0158d3492c70f541a248e5870a0c2422548b9812622e447248b591c222d44ee8672824324c44d08d448007359c07d800306c204844b18d6114f60d8c53b802f005a20d46dc8d39133a2a5c45d86cb1a11358607d8d6700060d8409089631b7a231441b8a551ac22a4c3048a830bfe2a1c6a1840f15560fdc01780291a8e26fc45d899d1bd935866a1840f155633461fb8dac99870f1c1d5496386c200b40158963198629ec45088951112227c6d98a93154e2aac54f8a7f0cce0c341e38dc9066e2a1c4a7860311762a0c4f18cc78af21aba661c9631a860fdc45088951112227c5498aa715562a7c3338dad14aa23144f086af0d5615e43188a830c062a1a4b1c3611072258c53d836314ee2284444889f0e322a4c5558a9f152e199c652c7951b9e268e6e9886092c70d8441c8a65005e00a46a18c9b07ee0ba449588a11112227c2148a9315562a7c1a28dad03e2295411e88c50e2e266c6ed492b805e00a46a887191506330c54b47e393f2295c4cd4003805200ac07d8d67000635841be8db314fe334409787e314f60df46d98a7f061a00b40158029066a25344a78955118a22ec4608963125a26744e28d631b76086c53b835d04ae0fdc66383aa8fc7359c07d80031ac233241be8835005204740168d1b19361f8c1fb840f0816086c4628aab13f2371c53b8253126623044d18ca5152e1c5c4958a8299a300b401588f911fa22ec45f894f126226846a28cd114f524ae0178029125624cc46288c114aa268c6f6c8650b9613426b0cd611bd722845494d619bda20bc44a88891b662a9c5558a7f1bd629ec68d8c9b07ee086c6d68a55118a24ac4a689ed1ac137b644a888906fa2a9c5558db30cce29fc6f58a7b065f0cbc41c4deb805a0c341e38c95129a23144b183ab07ee0d62197c88915560df401680291a36326c1fb8429043621941a28a5504b623141978a769bd3373c54b4de786c220da6f2c3f71a85378e4df85b69acf359c5454de1805e00ac2cd8a870c6216ec4e088bd149a377e3b188429bbb0df441c4ddb950637662bc84d49baf0ddc41c43e187c221626d4cda91b9d24d61f588549187230c49a4dd58f522182497ca3b125d374e67289ec9ba30ce465b8846998b340c64843a38cd6219a001c00301f60e8c6628aa29b9f00bc0168cd89b9b086c1294cc5998a372e1b4836714ee29ec686822b14ca009c6208a8e9b871df46bb4d75881e346a662c02b005235d21d1c0fb07460fdc6ad4cb7980e25421d1ccb7000603ec1d18361198a2aac444840f1b7a350c1ae88c514f627e41b188351b8629da661cdc3093e330c5004dc98c6236546a34db7980e2702662c0fb000632dc1d18361023a36dc6de88c513f229546628a7b06c629dc6e3c8351a721c8c38f8a9715062a7c24f8dc58f2a36ae36586f4998b067407d8c9b1a86361c10d840b106a370c53b8dc5152e1c5c541819d005e00b401488651b56172c66282509b8b29dc10d802d005232944d188c1126636ac1284dc3843608cc3918a971506370624f8dbf8d961be26dec361023a266c3f18a7b06c629dc6ddcdb910691f8e4f6899b125600bc01680291936350c6c3821b081620d46dc8a7704a2329454b87170e222a0c54f84d50fc61bb2652ca65005e00a401386ef047a007c0f8834506920fa407b8603194936e601780291a721c8c6528a969b6f00bc01688a1112a227c5498aa7153e199c4328a55118a27b43b186ec9b6b351c5434daf8d961e5437b43a3805200ac09788fd117e24c44d088f7118a29546d78d4514f6367447c88bb129e00b41be8db314fe0e8c19a4db388060d626d8c2330e0d3516017802d0052326c1bb821b106a36241298d45150536be450888915262aac6d6c66710c936ae0318a6b0002298c43288630cde0b346594da99af224b26d3c7cb10e5369625a87049b4708cc6864da190c2367e67289e09b3b00b40158029025e0ce46cdcd8511f1345e43a8d1710ed366617480a69b2f22f44f24d95938a211c4608a509887310c52a4d938e2220ca6c8c4950de9363e47f88c1147e20926c6c66b0d5e362e2a288609b1300b401487231a75361e1c488369b0b292c4a74d838cc636062a988609aff15e454f4d7d8712349a6bdc99d1af3292c4f74d778efe020a6bac8251ae704bc6b8ca3f1adf27ac47f4d6d8e3a20ca6b5c4b50bd135a645e8a389207290c4814d678b462a3a6b2c8bd1472208a6a8c72319e132ee432855110c524161e08854829f29144824003833a03ec0908003196e06fc65d8a93029e0fdc2078403155629fc3338d5d15460df46a88aa710ca2954462892b129a266c4de89ed1ac2)) (q (ReplayFast.packedGroup 6 0xd2272ac0b9016e1d3c3a88e549d3f2ca474ec75910893a6e1bb83489d3318dc4214e8b91222142744c87d10a132864288b28988f1b343a886e4916322c458c81f9016e02cc119837904c922ae52288aa915b22b423d8c46986f30dc0494c2780de309c4904925817202dc03a80730f6e32843c3881291632c7436688b116421d443c689ef03f202dc05986e51d122c944108a351472231445e89f914421bdc3f3821b03be0a84132892506e62bf2744ce89160a120458485ed0bfe2c3458a8c17893e15e43f28a1d14ae305a744c0b701661c8c7444925847e26fc4a78ab114da02dc05980a9104228d451c88c5117a27e451086f70dea1f943f3821b08b2146c262826506c2249445688ab11a22624008806f090a0c4406b833302f616d2492c2c91562248c11148b183f22c743668e8b1d3220bc5928821146a23144fc8a551d362bf40ff888d165a1e7c11f8ab1016e02cc05486f70dea086c1348721160a1274430886305aa069c39fc09311be22c449282228a331cfc39c851909f13a6e58e83731d331b3405b80b304ca09bc10d882b164a208451a88c513f21bdc3cf8e97911a2cb274acb091d27192c5884e9181b60cca747c0df0b6d3a2e0fc8b1d0d9a02dc0598e8b164a3a441b0826504363a3c37b8c1f983e27e2747ce8f16393a4658e86cd03f23a2c59280b70166209c51a88c513f20de4132821b0dee3a3e3c5879f165a3a3620788749d1702dc059871f1d130e041374e8784361bda742c6471621328605c80b710fe3282741c8cf00dd3a061b088269cff198c3624e7d9cde2c1273dc403089539e672788469813302451c4e778812114273ac60f15ea39ce06f85b49ce31c6c1b48af89cdf12043724e6d890239ae70186e49cd30d9c4124e679a061b92732c5cd0b6e398e24a847109d9397e72f86c49cc32cb472fc6791621229e45488a69cbb0fdc1e084509cb7127c2e64e599812270272bc82101be39467288a3e9cab20645904e5394a2394668585b49c9f35945264e4d881e114a725c0df066539263728c0913e1391e3a98e459086390e6fa8a489c8313b45824e3f89021b9471ecd010b6538ee04987ad11c6277c50c4e3981be08141b18334934f290c4d34e3788ce14a42484e3583e20d441a44d31913238d4688877d1a6138d642a88530cba370a719c6cb0d9a2f9c3d78bee9c630cd419b8e2f86c20f0422a4e2d86f238ae119826c9a230fbc6884e298f7608dc3834e2786f20d5a712c1d70cb21b0a6e8c4bb1ba1388e29c80830cb21e1a710ce21173217cc5ca4e218bee18245dd4e1f8a6a124270ec07300ea02e43c388189c37385c3bf877d187e020c70cc3ef10a9385e428885307da30fa70ac3631c2701340974c3f8c9e30fa708c40f10ed383e1c881d9028d383630586c69c170fac1a34e0989661c126decdbd129d381e38987069aef062429c8d769c0b0c242264e0398ce2082700c81905c2203a6ffc20d045209aa6fec22b06b537ee5438df71a8d37e62db8df7937e37d645d8df3946e20826f8c8651bdf296c6f6cd691041268651289a09bd708cc1ad4de7896e1c3c6f2c78b19d220826f1c9a1117e378651e88209bb719f425885e89ba31ee43824dcb84720d6a6e4c7591535371e67a8a369b77086c38348c1918227d26bfc383106d133e1c7883680c70e3c41a40019546018c00084ce990333d42dd44cf800629cc2678de7005e00a46404c8d918a27242e644cf86c220d2000c063154600041b080fb005e00b40158029099e228444a889f15262a9c54f8db314fe0c341e38337129e254c45d88bf133a27cc6bf8dda899f0d840018a7311422254444889f15262a9c5558a9f099e2a2c3338c8d1071133e1b084ce994b210c495cce5148d133e0018a73020b17ec41c400194f6018c1b08aa3000629cc07d8a6d14ca009c267882b00022284444889f15262aac54f86671a86326c652892b086a016c0a3400180c6000c0008a63020a0db44778a4312b135fe38b8de8899f000c53988390bf6133c54540639546018c0018a73070600bc0148835106e3206307860d19022a0c54989bf138622ec45f899d13e635fc26a4c818c0e36d2090c7b11901018e55180631bd636ec0908a7b000629cc07d88951112227c5538aab153e199c6468667005e00b40148839194a2a0c2bc84d51b66267453f88bb129e3252652c717194a2a5a6deca4b1259018e551812114f6000c53980fb151617ec6dd8deb0b362a1c0318aa70c6236f41e38db314fd018e2cd8a871b8e22ec4ce802f0052224441c8a9f00c6376a6e3c02f0056378a031c06304360d6a6bfcd3b1afd36f6016802b1ba136ee001838314e5359e3338dad196332c42e6432f94762732090cd67065e361c0018a7301f6181c54381211a8d36e662785cc9b53295c4e4432f9ace000c539838f01f6228444a8889113e2a4c5538aab153e199c1978c8d8c0e183c5438a831a8e18c4621c5791382365c3544121938622fc09044cf800629cc1c7802f0052310c5558c8d10fa22145498aa7153e20e4303860f150e2a0c6a386310af226fc45d899d13c6133c2e586a89887000c539838f01f6379441c86070c1a2a1c5498d47188636b26c4c21b1935359e545800314e60e3c2fd88371142225444f8a93154e378454f4d49992627b2031c71700c6362269dc7111bd1) (ReplayFast.packedGroup 6 0x1d403988a90c0618245848b151caa20ac38e8b210f0a1d4437389f3117e270c2da862d0c62328272ac8a90c1e2bd458e8e631caa21f459487591da1395673188a90c062c243048b1511622c7436680b9016e02cc03a80731caa1b9c4f689f3118a22fc4fc89c30b6a16dc316863108e22ca4276849510a21e14492881716321e2c37a4e65816e02cc1c08e2a9cc722a43048b150c062c2458e8b2d0cce39947318b211dfb1e3c4304e639152182458a8b2d0cce22c458e86cd017202cc7858efd137a270c46288bf139227cc2e68e630dd53bf63018b09165a182458a86671cca02e405b85b50c622ca444888171d271e2c4304e65817202cc52a8a5b118a22f44de89cd1cc922a64548b0493471b343a8878f13461b9a454cb1d116222a458485ff162a1b3403a80731dfa2c843c287510dce27b44f788c51176295450f8ecf163a1d443038af51da221f474988509d9f2c847678b2c9dfb17fc58a88b1163a1b3477e8f11165a199c78986e713da23144e48a550ba203ec1ac8f1587ee2192789cb1d017202dc04c80970e9e3c2c41587110fb22052788c5ff162a3bf44588b1d110a20d43888b191e1e23144f68c8f0e9e1d645948e931db93c3e24f8885163a1b344e489f90b9a1bd4786c6630f1621ca77ec8b1163a1b3405c80b7105e20c472a88170dce1e2c4f688c513f229547698b2d124a3bf2785c7591caa224459448a98d9a3c3219ec8b1163a1b34068833d15ea3c2c58488a90c1e3c3a454cb1d11620cf457a8f0b1612034436688a9162a182c787cb051e1b120466248a9964a2c74458833d15ea3c2c58486cd11522c342fc8b051e0b380c64848a98d422c9458e88b1067a2bd478585c90c22130c58e88b1067a2bd478580d11e0a2ca458486cd156229b40548821146a28dc46288bb139229544df89ef0b6a16dc3738ea30c5a18cc23d874f0eba1d440378b21119e3b744548b2d1322199c43085cd0f4a1e7c2534f0b81a23c1459486cd017202dc30385ef0c02170c5928b0d162a208451a8a37118a22ec52a89ef0dce1d3c3a88b211dba2cb433388610f163c2644c88149e0f0f0442c4f058d9a1d647828b090c0e3bcc5924f059e0a2c543058e8b16093c163188ef79ca6210a774c8bd138216d219ec0d111623ba419e8ef71da22c9276ac38d10693b4658e86cd11623b4458a8b2900ea01cc3c380b9016e1b9c4f689ef13e2231445d88bd13f229544f18a1f149a3a74421817b0c6218d458486030bda2c145868f0310563c145908813110a3b52782c5790fca1e3c4448b2c9e072c745588a6d01523bfc59085791d821f9416682a30f161e443c7806f165a233c454887311b6198c0498f0183821aba77fc07500e61e1c58e86cd017202dc70e88150e221e2c77ecd6316313bee03784f9134e233a77cc0b701660d847154ef7963a3bd63668ef39c061b9a778c82918ce1b9a602c81d180a209a770c7111dc22c62776c2390e1d3b9e11c870a867b047419e8eed00e229c477388549ddf191c42a4eed9dda22545924eed9c063ba44588b1d1dd71b343734ee9963a1d643a88b291642226419e874f163a1d644298b289d3f21fc429433d963a3a7c3ac8b2907d60cf276ec87f10a10cf619e8b25078203444588edc9d3f0cf459283c101a222c474f8edd95fa0d9c76ccc9f06713a7e1e08b1d0d9a1b9c4f888bd149a3a7a745ce6f0902340a19ec11d00e229c419e8b0d0bda3b7219ec3c1023a2c740388a711db20cf43a7875116423a2c773c5c31dbb032c07b433d81a222c458e86cd067a3b4458a433d87823b6408e88b1163a1b3419e8edd1dcb29544628ee393da1b9a19ec6a107823b642e488b1163a1b3403a8073067a1b9c4f688c5139227e47718b050c26170c7728b190e221e144284ee5893e1bd43c5879f165a21cc33185cc9dc720c404b8ab500e229c430187230e2e03dc00f80c7047a0d6a19ec8b1163a1b3437389f3117e254c19e88349dc3127c76fc79f0de90cf61e080d106c20cf419c8afc9dbb224443e8b21165a3b6e3c78ed29db322c458e86cd16521d6474e8ed7949a22f44f886e69dab1e2c5968ed38cce2182768c6090bfe2c1458484811a061baa765c37715f922c66fa8b2511620e4c1c48af9040a2bf2458cb1d116222ec6fa8b2514b2287c76588351142222458a8b2d1d9e227c5904ecf8ea21e3c3f288610af2199c58285f716193b2e58e81f90d9a22c445d89fb1bea2c947658af9040a2bf452c80b7016a01d4039882b08aa114c1f58b290f0e3b3c3888b211da21e3c2078b2c9bb312046ec4ed187ee103c4318b2c9d9f37d4592882b116222ec50f89fb163a02e405b8099012e3b3c5908815081e1f62767cb190eb22be4366878d0dee3b3612087e69d9702dc059826504de086c38f8719164230c458c4c07980e27c2764c3c11d8f0ddc1a24ec5962a3b0e2bc87e49d8315e43f74df59bea22c275fc49f0df13af605b80b30466099275dc79f0ded3ae61b884549d6f11fc3724eb588ea125c2684eb387d62bf274fc3eb1d3e2c72758c3c11d393aae58a8ea78c62210a458c8b115f208147558ea69d5f1d3c31688589d5b1d3c42c4eab86e22bf2753c8b115f2081457e8a4903f22c747538b290eb23aa642283c106893a9e4588af9040a2bf40fc8ea587d60d12751c6cd0eb6120c3724ea181a2))) (q (q (ReplayFast.packedGroup 6 0x20cc44f8b1d0b7a3a547f28b110c5a3c94584864311122c545948b210ea62cb43338ca51df93c9658e85bd1d2a01d403885af1142198274acfe5162202e4059862d0c8e2c54419887d11222cb4590878f0cce218452d8a551476295c4e689e10b9a3cac24a8e949daf3b5c42145bd9fca16f479288891fcd3c967928b1d0c363d7c5908fe710e62ca43168f8b180e3e727f4ca3b13e13f9e19e8fe49ebf20d45948b11017202dc3168fd9102e1edc5968f5f162a190c3068b0915ea210c5268a3b13823c4c2da4f5f9fca2ca431686671ebd3c967f285bd1e4a249419e4f259fca2c442de8647162a2c7404b809916423c9443e8b2d0faa199c3c7870510c212546584f258c5a3f94588864b161216f441a8b21163a22c4454875106ee2bf406f8af50c1e3c945824fe596223f8e2d18b0c91f728ec47d4fd59faa29727f0c889106d3f7e44f8d869edb1d8c6e28f6d10853f76526899f9476267a7edc8a316413f6605c80b70e9e20543d7875916393f5e0b986aa9fab317c37a4fd3911a21ca7e8c37908a93f3e7c68b2c9f9b1f044394fcb8d961d8c7374fc98436389a7e3c78b0e8d3f1624085ba9f870e442254fab94963eaa7e0c0cd07713efe43f87b710e53ef62e686f51f77317c4e74f3d817202dc3c5879f102a1dcc58e4f23817202dc04b80991e7a3c8c40c4fb9816e02d41fb8f7e9f6f3ca44304fb581f63ece0a08af49f6302e405b874f0eb2204c3d78b1c9f5f10a41a24fad87ee0d5a7d5ca4910853ea674c88289f4f29743f68a23944a288a7d2c49f1f4715e42664fa19042371e6e385b299f3271467c83329f3f127c6d54f9d8f6e1f045908b1d11623e6e3a88eea9f331e5424f8f979962218264ec0b7016a0e2464e45ad803e008c2d64df5963a1d446fa8eea91bf237c0494f95893e174a651c36719462bf27c9c0fb027d3e463c588149f1f27943584ef986d23be457c4f8d910638424f4c9eb13d13e2e3a988429f1313ac5824f878ec61b927c2c4951f0703ec2ea4f81911202dc05a840f1eff0df42294f7d878e211a7bdc0fb0ba13de66d489e09eef2c743d888149eeb1c4c3658b189ee71e544304f5f817202dc7af4f7190463dbe3b18c089edb324c5234f6b8fca3da652a8f6794ae28727b2c3c108953d8e07981489ec324ac4234f5f9032205c3a7878b10863d7649588609eb730244114f598f2a3cfa7abc40316013d5635588471ea734b44f14f51816a02cc0898383028d3d3e4f78c8e9e9b1e3436986f49e971d3c4294f498f1621d27a3c205191d3d1623884ea9e8717ec2674f418ee602e405b8f3d0f1620644488b251e7f37bc4304f3d817202dc40b884d10253cee38888169e7337bc77e4f378e9e1b92654cca901253cd67958f339b2e2082798c0b9016612d438b85f709e13cbe2fb88389e5b037c19a4f2b8af21aa268ecd1d14513ca652d89fd947627f2793c205066233bc6484f25890238f43764f238ee61f62790c0b501663c7e089837b028d3c760898146994702dc05a8ca29e370d8472648c58af217344e488c513c21aa2726c883016e02d47264f1986f604fa78bc9cb149628a2789c0df1d953c4624f84810b9a313c2d94f0b828e2bd2781c0b7016a0d847264eff81a2394672888249b2f365c51c4ee18782211a6dccdb90b693b4610283389d9f125405c80b3093e2c1427584711d63081466c4eab86d2209a74ccda91469186e30d8b109d2b13c45824e55812a2ad4067811a917f23144e485d0917b02e405b87b10ee62052417cb1d0d9a22c42de882f0dce27b446289f9067a02e405b80b300ea29c44428925102e2c643c586f5092a127c582860309da11a4248482f8ea23c2c590433d8b7a22a419e88b1163a1b3405c80b5165a395458a860d0c1217fc57a8b051612037c2408c9115fa27b44f889f3118a22f445f89c914aa29344e185b30c5a3a64590878f1d2a198c362882f11260d1c7588b289d3302e405b80b5113a205c362878b0cc63a5643485d11cbf0fdc07d8d429cab2cb458e85bd11621b3405c80b70cce268c5908f0b0dce27b44628a551caa205c3c58ed29cab02e405b807500e62244430878711771e2c40945bd91622c7436685bd165a22ec58a866713462c8438e8f13160a1b9c6a48ee0917722ec2de8b2d105622c458e86cd00ea01cc30485ff160a2c242408c9113da27cc46288bf13f2270c77085b30f0a32863168850917716f45968b1d105622c436680b9016a2ca43ac86e713da27bc4f888c5117622f44fc8a55143e29346508ecf16422c543c788611086198c31686c48b7b22c458e86cd0b7a2ca43ac86e713e222f45268e55160a180c3048eab1611395658e86cd116216f459487590dce27cc45f89c3105602e405a8e55161212042d9862d0c62397c58a4e638cf21b1272ac82b163a1b344588b290eb21b9c4f688c513f227c445e8a4d13de22ec50f89e30c0e17fc57a8b151d323a7442186351e05328638e8eff160916f641588b1163a1b3465086e70e9e1d444288b210e3a2c1464885bd161132864f688c519421c743888b051e1e2c62650c9f3117e270c415807500e61e14428862d19422c5430485ff160a31445844ca1905601cc03a878510a21a8474a862d13e622fc4e1882b0132025c03a80710b5e16cc32f8481160a1c5c3e9861b10e522a64588b1d0d9a) (ReplayFast.packedGroup 6 0x1fc03e8784a017127c8058820a01b2094805ce990ba93f5e52689e50c6e3f5c42350098ce22192803c4bd0aae159440950058cba196c04150038cae196404150018cca1abc7ffc5410b993ff621d842906ad3fee2bc878d1ff31d4c3f24ff79046338c37c4fcf86920d140c580f69f7f10347dac10f06b13b3e29985949c7f1b2c71f4c698b462b546344d178e3e3b52634cc691d9e221468b841f1f6928a6514881c9f6b3b3c6348fb49af735ec2684fb58842029a6ccc0471b313d3e3df841b10e931a63488c689e4712045cb4f198bee35b278bcad5014d3c3e29888149d9f17247f24a39840a28e47a34e9595d2029a73ac6930a23108443b446f8c5611bc2884e418d961b345f14d49861a347624f881d1a3a1bd246dca4311b528e6677833088cf119c2884a1397a2180c5cb49ff8dea352437249ef8066062c6e149bf903a3c5c2e648cf905e2ca4246862d119e2c843b189be93931f0463e49bf9652391459248cf9632233c596861b132b1edc7e948cf963220bc594848d164a2c4431688cf162a190c58488211f4228dc2408a4b160a292442187631642253e3898fb0919f20bc594848d164a3f940548a6d0c5a199c4108a371472292c51d8a4913ca296c42388430d521aac7698dad02e60aac3b187590eda335416c806f0f5a233c460ca43142520be417861b091a2c945888647162a3f943258b090b9202e4059862d10423e844608a3508e2120430a8a57160a13ac4e484950b9a199c7e748c196323f94588864b161212343238b15164a02e405a80b30c5a20847d08a37147228d4238848108f6292c51d8a57160a27bc4df89e5139216d406889950cce2cb44a784eb028212544604995823a2ac405485cd0ba21aa43558541032e05c425389951466243c0e2494f96221234592861b1f7e2c846fa87c110e6213430f8744905f3f94588864b161217242468647162a2c9455880a90c5a1b2c4178615023a253c4108a37147a28d45258a2514ae26fc4ff89c90b6a1bd465c86f90ba6173416b80bd0cd233de049810311c2285c47a4c2194963d3a4a7c48d164a308424a8b110c9612347f285c90c8e18b45928b15105e184430a8b09016a02cc4a78b2d0cce20842e88a3701f6292c4df85b501a23c624a7c6cb164a1bbc05c80b31e36209c51b8a4b13de26fc4a78cf70b6611c427687270722393267bc883117a22c4373874f1d3e0f041f583db15fa2c0463ac30d066127ce2d989c59a021ba2417c82f1611230607d85d2905f1bbc2e480b901662ad404c8fa108e2120458284eb0b5213022dec41906bd12364178b210b7a2c64365848d1fca2c444f9864b1612191c58a861b012e29c404c80750c5a230457e89c5165a1f5c33387951f7a3c3c7c48efd09222c74601884d1b0d271643e8d8691831b2c58480b5016629c403a88c1165a21f463a89c51f121bd44fd89ff149628944df89cf0b6a174c06880df1f6927162d4849091831b2c05c80b30cce1e547888b051f7a12547c484f108e21c8c2d98af9138a2304767448d9f02123252ac481099a33dc2d949f183f2323a4e0c7670dcd1236316861b1fca16f44f98b110c8e2c543258b09105e3a54590809714e2026403a8b2d0fae199c4f8884d105639d452d8a551c8228ec52b8471180612344e089cd13c216ec30785d10d56047c57a4e758b7a2c644178b210f2a2c444f98647162a3b4c7f249f18b7a2c644178b21165a1e5458889f30c8e2c547f286670c5a192c5848c9d10c22bf452d8a551476295c4e089e11cea27c45824f0f816a02cc52d8a551476295c4e089cd13c216d42e886ab0712034408f80fb027e2bd274acb211632025c04c8b1d0fa61e346128b2d0cce218452d8a551476295c4e089cd13c217444f886ab160a183c57a8c45823e16d2417c9f31fca224474a88bd105e311274acb1113e6192c58488911fca191c58a85bd163218b45968f230cce1c747888b04988b2c7458889f30c962c247f285bd163218b474a871d160a12046228f0e9fdb1d644214f89817202cc24a849f1f113fae3658f8693e727cc7f3c59d162127ce5948fe50b7a2c6430d80b9016a01c403a862d1612198445086c70c1a182457a8b05093e27ca7cecf8116593d0606f8e5298eb1e2c3ca8873165927ce05c80b70d9612042d989bd137e270c52b8a4b144a27e44ce89f30dea13447e5878b009a2c8457c871f102d16f62de861b1fd63e742de8b111fd629c455a8c410c9601d42d484910b563fb458a8fe51fce172404a862d165a199c7a08b211c8221941fb823918e9390605c80b314b6295451d8a57139a27842e68f2b092a39027f5cfed162201c403a8fea9fdb186c05c80b51fda2c1430488a10d8d3fb67f285bd1622191c594864316123f9c2e48ab5013218b42618fed0f5e2c847f8c7631fe13fd66db85b29fe728ec4e04fed8e0a16a425e4fe7962218b4388871716422c147f38b290ec63fb458a864316123fc62408fef9cb216ca7f6cfe700ea2c4403886a11fd716743304fe78e2e2c1438885bd1fca2c4430d862d0c8e192c58a8b09090216cc4df8a4b13c627c47cec87d1f9927c65908b2d0cce3caa2decb110c5a2c742de87110e2e2c8458286cd0ea227c43258e3f161127c63a886cd16522c443168843149a28ec4f886e509023d7e2ce8b089e4b172c26945bd8b7a)) (q (ReplayFast.packedGroup 6 0x16a578caa5164a020a576cb5f171a2b645bb4ae18ec62b82574cae117052b9608b835895c321141e38b6c95bb0c2c15d82af0e8d2b661e38763158232dc4224ad5808a011c1ae4ad180fe0592566c049008e1c3a564c74514d21e22562c1f506ad2b061028c94957b0d241a38ab9857a084a55ac60315671c5c41c4a698e8a0ad43a64a658406323a52bc88720b50096550802494872a345214a3b951228ea519caa9146528c654a8a30945f2a945174a2d955a28b2515ca9d145528a65428a28944f29f45134a2594ea289250bca99142d283653c8a0c93d72a044f549df9522277a525c4031a79029e53880a693ab29c44ea49d194de2742021c031008500e6533803892f7009c4bd4a45806a412a02dc03100b5015e018805680b300c402c405181560142027c0ab009d014e055805280a300ec028404f8076013a029c03b00a5029e53480a6803b0074053401b8036029a00cc019014d0096572802494872b440124a3b959a0092519caed004928c656c8024945f2ba40124a2d95e20092515cae1004928a65648024944f2b040124a259572009250bcadd0049283655e802493d72b1401249df95aa00924eacab5004927465598024813b0274012409b81360092024c0490049011e02380248087010c0124039807200924bdca650049027e04f8024808b0114012406f92f601ba008c97b002125264bd8948925325ec494409393be024a4d7c9df135d244e4ef8912919b277c46648d5942e235245bca17116d22ce50b88b2932f285c4cb498d942e2632457ca33115d2576519895c923b28cc48e48f3946623ca475ca3311d5232e51988ca935329145064985948a27524c1ca45135124e652289389237291448d48e9948a23a24b9ca4312e524de52189369243290c49048ef948623ba4a5ca3b129525f65258a28922b292c48a4965949625924a0ca571281238652b88e091b3295c46c41ef92fa07ba4b5c97d12d524064be890091c727ac471498193d62742231ca2508c50ab651282ac903b28c440e497f945e20724a5ca2b10392506513881c922f28b440e44639306118a48ac98108c5238e4c2846291c325fc231431792960c5a156c941055907be48b81ee91b324540f7409391c6024a46ac8e1012501be46c806e91a7234c03748b791aa01ba008c8b7002122ce4598010915f22bc00843ff8f2a0ffa76bc7631dad27fe36589fe9aef02d46bb50078092401a70dc8991c353fde3658ff69c3b02dc70e50a78f1a362a827c397209d41061cb9040a14b0dec7df4e259136389217cc0af05f1071605681c4838f02b40e340e580560392073c02b01cd0bde05782f6841300b41044107807a041a081c03d0205088e01f8222844f00fc11344a580821292254c0410951129e02084a6890b00bc242457b816215ea028c02900a1013e014804e8aff02c42bf457d816215f2029c02900a5038e01580e2a0970ac482550a3912a4152850c38912c5327644a8c9c9d9f02e47674f518bf63d4245ec87f1179399638c8e649c3f00dc70f459981721662260c049098112f602484bc897f012425f448f806e123a02dc04300b5165605c85948b2f02e42cb40f7806603da07cc03301f10c2e05b830a80af010c02b4059808601620edc0b503b5320e0248c828237011408d4219806a086211ec0470479124601b8490892700dc2494217806a085a109c0350425085601a8214a06302d481844678a52119a71bc0371c6d427e02a8146a13b1604275509b87b63bba84cc4bb0e1d425e36286bf03b2185a84acf6910c5424e3b98852a123159c2ac8816a11f20442ad8818a11b13143f2508b9bde36b2844c51d0fc9421e28587c30e8931062018c40a10b142c2b44d9f9b3e1aba504ca25141142068408824a10701540a4506d8aa63b4a4a8ca3b12a1281651b88dd949628120bec17d089d234683787a50126237452288d120da1d843af806ea103292451b507f836a0ee283ec5910d8941ee06981289aef214c6bb8854a0f31dd43bb8082a0ef304c429507585160eda839c179108d236e46d8092a0e315ac357506f8c6e0f3c423506d908a210c1e783cd0c6a01ba835c66d10c941a606d83cf0665419e0bc8332916b22d404948d780de277c46b50659bda2882831c75310891af635e8818a0c3204429988169ed715e47b58ed2a0bf06bc229505d9a5a272a82dc5f3106d407e80f87e4a0b3075c22848ab9156004282bc2f7186701bc6198944931728cc4c54989948a262282ac3db10a5414e3918834a0a31d445d7504f8e46183c41d504d8e4640f2825c1f3042d412602a813ea08f07d41db5045892a1c12821cf690fcd410602a860f028d40fe0fc821b04cd29265258a49108940f63078838a0771f0443d48ff917e20821ffc7970f32024c47f83fea0731c8c2fb883aa06f1e7c43050358afa306660c8092a0670a4c1db5031835205f40ed502f88e215ac275502d8fce07e41788264a0571c7c41a4f678cce273651d89cd0ba127e67b389f8a0531c8c79750278e4620e2812c8a30b26205a811c6670ba131061bc83570456310245fc8bf146931065668a8918822ea2810c7e7203f211480ecd2d143d406e10d901981f60d7280bc3bf076e060461c478387aa112a3c0c78101021e0a4c8ca431321405637386ed0d9e1212809c23306ad404611c835ea01f) (q (ReplayFast.packedGroup 6 0xebc0a8890712ba0dba14dc74f053609dc3f38b5b0ee62d728cfc86114b63fcc8cf91a78c66469607085b4a33f29e457c919f1c362d744d191a3a1ca2d6a8cfd19f10c1468618683c501c20cca8cfca5d1446296c1868ff3157629e453b8af915ee386c5ae81ff2322234c4a586cf0d9a1b844578b5b01b243fc31685b8a33b06bc228519b803a006402351999816024c61a8a190f5a1d942bb86ed0fde148417891530d5905b6199816d0755465e36c897ca32b053c49c827f075e02fc0a85193809a13528c8c7650aee1f928b3c2050d963d1c3d59166a31f0714356518d840a462e64f8c74a3131d3c23886eca30f35e48c2c2050dd945de6509177230716745da518186fa113a8bbd17722ff16745db51778b3a45dc5a84cb385a632ca8bbd17722fb199c8bdc5a3174d45e67758baea2ef2a2458482051c362ec44d18baf21cb43fc326864f21c9298653083aa99432db46508bc8a2e71ebc3824a6192d629828adc0df22e22cf2883cbd70f2a2f6a650cca117a933ee10290f49943456c6508b55220e33ea8b7c6330c5e30d28a6c365223f0c348a651079752207c8834cfb97a645bc67d8ba9223e2f4247ec9a111f9447e1868205223e33f48b9511f8d4a45cc1028b0f15a62a3c186836301be43d419a88f9129a38544a08b970d9617dc8868bca99f70c345d48a9116222f441be911f106e2f342fd85f721fe2cec5cb862d06c6037c1028481066a33ec2dd4cfd86c6037c67e8e72a2df2f448b78ba8a2eb18bc8aa516f96222a4452d8ff3061a45bc3668bcd21fe18b47399173967645c62fd8d7ea2df25f452c516d8226050a8b5c0df165d45a616488daa2cf1ba46058523186928463b8806f142112a602688df09a613546538459095145962bc878f0fc9458e58b8adb186d4586369897ca2bf0714358515d843e0874606515b8b3632828acca5b1ad2455e4108bd0a2ab15cc3545153837e11428a8c78f179d453e0898358a29b0f0c1008330a297095c12a81df044d45265f685791739451e4d38e82a28b323451a514393d21aa28a0cbaf1dfa2ec289fc18f0cbd44f624f8fbca2770e5441e51398da61e7c89bc97d226b296443051338aca12f2898d12b17a144a68958bdca2430bcc3f64ca18d2a0e64650912117a62db4870830d22522f545478ad3161e2a445aa8b1117a208141b2912b146e28d432d8d791b0a33945e686e70662219443087a50eb61d74897c3c5225b0fec1fc8c36a2570d9441151298d9a2a4458891278cb62f32892caa5164a196c5f75121a1c24482891c8611dfa1e7c5e0837d223a2ef2890cbd515222d545888b6d17a6196c5e6911f14b63fa449789510d9a08145878a8f103e0df488a88371676284c1b1804d13461b9c63a825304ae1d6c3ae83c5059230ce61982f8a23f218477e879f179e0df45e5911d8e2220d288dc0fb06b144661b08332a22f0f0c46951158c0e35fa889c8eb11a54446178910f837e114a886c7171065442e02083f910c2153c65484a6a21302c405686ae8cb743fc32e865b21cb304c6888852994332841fb840f21c93c5e5888f16a20f2a3c5698b0f16aa2f441028365104a43d451b51058d961b345d687c1175d439e3078d7ea1cb43845c190e517aa219452d8d6921cd440e186897ca1cf2d545e890e7104543965d490e117aa2f245478ad3161e2a445aa8b1116da2f4c4328205061a296c52c90f51fe6252c1b083630d9a2cec5e690ff106e18b43078f230b653286872887719422e0a880c383106932865b68ca1175143fe428885507de304a87ec3f919ed43ee3a7885080231b4436786cb008216cc2da848101b2004287cc1c521ef22dc4884011894e00444cc4ca1a1c22f545e48ad3161e2d545e98bb9040a43dc1b08363167620d441b860f172e120465089cb13c629642e68865093e126c1fd83f9179623543888911179e15e479586af0c660712650cd7919ea1bb42d9874f194143de1028b1115222c3c5698a8f21ea24b44e589e314b217342e8886510c203ec1fd83f90a9e0df445c835d1376086c127825305e2114c22681bf1a221abc28987e1099215f287ac30d19ea36144be833518ea1b3c36880e101b20f0c4538e8321e718bc878c4830b6543be45789aaa1cb21dc5e88b8317aa4384872836106f6209451b8b6d061a2d546c28ba9167643b606f90eb840a0cd2872d0e517a143a648581c4a1cb2e0c8728b5521cf0d945b650e596da2d544128a371b0a33341868a3519ca21941fc83fb147e27a451e8d41040a0cc41e083c50786113c22681bf05e2093c12b803f01562ea45e490e38d5636343178c36a1c32f545e490df8cce2ee286ec6910d26007286dc5590ac613c280bc293202d43665518bdd15ce2c8c5fa8b450d561aa40e181c121af15dc2b88c36a1ab34bc74e50d381ea0fa41a350d186d2013412b50cf835e076a866c2e705d607da865c2370e1d432674e8beea18f0a4c83c8746a18b41e43a250c38e261c12860c09b013e1a5a85fc56309813aee3698ebaa17342e485ec75917e542ee3c68736a17342d45f950b79c821d6437250b58d9a1b92859c7630eb22fb2858c0a10d3542be2bc804d09a542b62b387d701421a7234cc03500660d2234ac69901461a52855c09f01361a72854c7f910021d1282dc1b90235412e24584ea98ef31dc5ec4d3d8166) (ReplayFast.packedGroup 6 0x52c4ae8b5f15f229e418691b91c2e304c5ad911790421b344be8a3692bb25740a5836506c647f48f891e710ca29644b28a5b065e3fcc5918ae7164a2a94551830d0ba2252c2e686cd0da21b3c5f791f523f6023c0ce810100220eac45786330c5e445a8fac09123ea00428ffc2390976466a8fec30d07f60fe48f891fb10c22c9455291b91c36385c5fa8c130f1e2fba8fdca5f13d2296c1978ff314b247c45918ae7164a2a942d18bc30ba217344be86cd0d961b3c5f791e90a821aa48fac62d21fd47a645c88df133223cc08180d9094e448e24085b692bb052c4ae820523d2209451b8a3d1a8247d2871d123038a438a2b9c30d104a28dc6c2833501be036488f91a1199628fc4f48a3519ca28f46a0896510c62194336866b23ca43d446d8c0b118e242c4a18e83029e45bc0e281510d620ec42b9857703ca014417c824ca3f3232c02851f5861a361466591eb19f647b601d803f04a547ae05580af04ad47a68f483f707f60fe45928aa523be47c443091eb0f36386c5fa51eb840a477c8f8886116462b9c46d91eb12a625344aa8d411a1627a45918ae70126286449388db12162a8c18691f523da47de4a086cd0da21b2c11387ad05ea093a8f6c8db136a231c605916f23c247b462886a900d601442be87e104ad47d65928aa501c2037c0e286ab0c5a250487f91f38d9a2fba8f8c66723cd47be113824ea3db302c8b78cfca3d72c8c5928aa515460c348d0911f18ea0cd474183c101be144c5a2837b089e11340e98af10576385a8f4d1df1b5a479e2d18bc2a3cb0b3416b824ea3c70b4c61b51df96462b9c55191d399f6296287ac825146e33d48e948b3916622bc48488df02a2478a4aecaf714ee2aec5af8825146e43d455d8a7715ee081c0ff895d23bd478e16983b0a36b209451b8d852342259418691cf1ca20cb48da51e191b6302c741916f090616ea8efc825146e36148d08a3519ca33d443088630cda19ac1fc91d391b6237c6058e8322de11dc45791cf81b2394223bc4770b6546d61d58cb30751448e485890d11b645bc7a8ccd50d510a6e8d5827e82970c3414d814b06c646e489186671ea246d41028e17182647648e991c9a3b627b2891c29b06c6448c2468fb915ea21444328cc90c1e1d3c52d8b05040a3fa48e25123861a0a6c8e48363040a473c8ec89ed13ea36a46728d0b13d221941fd83f92246351c2e69109128201042a786f108c21b44605910b115612048eec0d90b6d448e8dc91b51c36304c8e9878f224645c45a151cf90a621441f6862d187e47548da84811e2216cc8e78cf51542472e4f18f2aa39346e41b191c92396199c7a8820523b227b48da8c1323a6476e36689409ea32bd47a88b0ca3970d8c8e4836110c2296c7f48951065e472c42a83c1040a0cdc06891d9016602d457a813f1ea203ec2e88b0ca397218452d8ff31fd20d8c8e4848d239647663a791b90dda1b9c24086cd23aa304c7208b9d23af1c5c3d051d594ea439c54251d3977e45c45a051cb8c5a0cac2da51c990a621441f6862d091a30fc0098015002e29d4664860f22e22a14521866710c2470652d91af9fe631420a5c29b235e08148e486630cce217c8e58fe3061a470442a83c118ea253465a83ab029618ac2d18c71151a34428e0c62d23822a348b88cfd14e947068dc8e1b182647028e8c5a3177d472e1868851091a46da8e4d1c9091a3ee442a88650782296c4a88c74a3930a6c8e4874f061a472c42a83c118ea28e44a98c5323a243fc54c87a10e2e471454251d18f421b9c37686cd1c82120438b8b9ca3970a6c8e491cb10ca0fdc316884f06fa113c22681bf05761aac61f89e3004e299c5378cfaa3330f141e19198a39f386c54c91cd8e221e828e5c74f23720c3452d8a5914be3fa44a889e919961b9c366910921ea299c6098adea393214c42883c10c5a31d44a9894d12aa350467289e910ca0fdc1be86ab037e114c178824f238f086c1ab51c589021bb28e1c5f7221947062d18bc10f1e2efa8dfc5a3178146f606f833312aa342c73951af853646bc3368667237a46fc43183f71f720c348db874f2382254c4a68c5314463d1c8e18013002a005c54c87a10e221c5c5508ec31451470e8db91b91826168c4a086cd177d47061868c75066a0f0406f885506fa113415d91b5187d46de4298851236e0fb43168955187e342c0098015002e2a341be88370bf617dc53a8a2901be3f128dfca5b12a231d41e088530e9e21542468fe90c9e0c3488f91a1199629745118a590dce1b348df8a6714de43d28dfc74f1c36304c5f68adf163646b28dec205053546ee10d8ebaa373193c70c51b790a621441e083ed091a0ccc61f80df236946be14d830d10c2296c52c89511996447c8d78085011633ea8daca8d22e229d28d7c29b10c2296c4a891af23670f041028c74a35f0a6c4308a5b12a246841868ccb10aa214c3168205235e0cd28d8c60f221946be06f874f14be27a452d8fe90dda120c88490f90d5546b63f387e505e6435a8d5c6d912950a6e14d91a98cce468e2d18b52a33f0a243a3429b8536257653c8af91c362d743c791a2853729e457c830d10c229644b2829b07f6467c14c83c3187e0ea413b90ff16b50a6e4308a5d144629644b28a5b12a229e457c881f061a467c0348299078630fc428820718ea0cdc06c80df0536))))) (q (q (q (ReplayFast.packedGroup 6 0x254463a91a1223e07ec2d19228a47f19ac3369227235148f618691a1066648ee06c8150a44f18c47be8a4d1fe6489c1b28ae71646302c0a7922f246f46940a8522f81b216d2913c6311efa29347f98d0914a227a45238ce51ad2254418683c7104a31d48d0911f06662b9c59181fb01b2328290fc14b07f60fe490f922716ae48bc1b18b3d22e248da91ccc5f122d48de5dd8b3d06fa2c4c5498ad7061a0f1c10292370c7218ec91c8a4d12a20cbc4a583370da21b3c06c88ab11e2302c081866f0ba148e65dd8b1315262b5c422876f0ec63a0c5ed88db167a33243d0860f0e222e645eb849b196148de1868f7d149a3fcc4a58c510d962e645eb92358c1e1c5c41d52338d963c9a917c30d078e48bc59e80df066625344aa89571a16294c42289410dba16da918c71d107548be5ab8b1315262b5c1e38ac1129a255c6d48ce514a63df442286390c761dbc74188db22e22eec6aac66f1aa948ae2a785cc996319bc6588dd4a44f0fe41fd83c70c623df45268a4714a23fcc4a88ce513d2489c9158abb15ee207c4ae88db12b239cc1b7522b957629dc57b83f907f60c3463a91a10666036467281ff040e3282913d22706c618c47be8a5113d2291c6728a4d12a23fcc1fc83fb061a0f1c684895d24562bcc55b8c0b245b081419b80d9245948ae5238ce514a227a44ae8a4d065e25447f9830d040a314419b80d92456199c2e89109007a43f2916d205129548ae8b88cc90c1e2e52913c6311efa29444f48a4719ca293419789511fe60fe41fd830d078e332c63a91a1223e0ccc0fd80d901be489c33385d1221200f46505227a44e45c4914cacf16163282913caf3156e328290fd21f16ae2d7c912c6312447390c7be521f87f20fec90f8ad715262c4c5ee8365104648861b2830d078e28dc51a8d2d1b0a25947be8845229a31d48d083330a4a07ec06c8e8311a622bc4a08903126e1b640a8827f075d487e1fc83fb07ee20fc1cc86311efa291c5288ce513d23d441b0836506c62b9c59191f124131aac43086a9037e1514227845311b60ae448583f502d207127a8c6311efa29444f48a4719ca29346b489511fe60fe41fd830d078e31d48d0911f19960ccc0fd80d9104a2b9c5918ca188ee25763358f5088ef236c23b8c0a829732840a58b7b12ba443e2ce8b6892bb2de45b78b4b24122ddc887921710ca296c52e8fe913fa288c4ae521da1ae1aa28ebc6cd16e5257657e8a7d1c2e386c872895d0e9e2dd45b986cd0f1e1b943f3848104822d9c6d791d716e1486e5ba879516e148665b9878f16e9443e57d8abf15fa29ec53e8b6f16960fdc1fd837d1c2e386c872874f16ea2dcc3c7921910c2268c52e8a5f0406288c4f491ad0fce18cc178910f0d5548665b792178cce48562d18b6aa41348245b7520d8902125426640d791b6302c8b78e510b66120c23d8e8301ae22aa904d20d24122de2909c48109a148463898da4a413208451a8ce510c62bf453e92090f4e43945b95209904228d467288650cda28dc46e8d792411483e3658c90a41b2de41fd83f9104228dc51a8d7911ba3394904520b91b6302c8b78e5101ba035423bce8308ee22aa904cafd14fa2bec55f8e171c3643943a78b7516e61b343c78c471d461cdc77e847b0a92481e27c8983181522b690289410dd20c4c45652058da21b3c455495d95fa29f470b90e50e9e3bac5b9414b9942052c5ef895d16ad480e3cf8bd8a3a716d48bbc5210b6d257658a8a95061a081470b90e50e9e25745ec5111928227b2459c5510ce2250436886cf116509365ed878f17b1052e650917702962d845ff824d168e08148885199a2de39ca888c0df061a0d8c8cc8bfb23a60ccc4aa8d6f129a33944a98d41222236b4900c5a3178947ee0618106a2230fdc1be83630f4220dc8fd8ba3009a38548888256a3fb0bc422951fb8bee1c5c38e8bc517d22fdc3338f72a3a708141b180df061a0cd44aa8d6f129a33944a98d410782474c6d68bc506c60df441b85f71746013470a8257037e0bc422a51d387ee0df4226844f05e206fc127901b025146661b18aa7164e2bac7348cfb99f628da771c1f5052909365b0824d06c20d945fd8ee3023a2c9c575830d22e2474c41b87a1178a183c3338ba3040a0cdc07080d92332272c52c85cd0ba2126c6d690fd87f643f28ccc481154e2c9c5758d7919ea25f462886ed0da21b2c367862f17d222bc38888d30ece2fda771cb61049a0d945fd836106520c9c1e08aa7164e2bac1869171106e2f143078667174612042db89bd138633d46d48ce51282314c51189e30b9a17446d688610d9a1b2c24d81a307ee0fe48cc424d96c208141268ee318e909365b0824d17f6474e4aa8d0b129a33946d4811d164e2bac1869171178a199c6d685cd0ba221844a083fb07f211842a786f123d13b8e5b0824d17f60f045538b2715d645c45e286671dc6474c4324ee3872a2a9c5938aeb07ee113422782f1199204dc1ae821b19f624b4127424d904a28dc6c2820518ea2a9c5938825146e361488f8aeb023a08142b983f907f628d46728a3f13d24684871866b181645bc46d8e83118e43d41bd83f7147a350467a830d078225f422681e905e209342d9847d00a1052e8bb8ca102960c3477151f599f216d2771cb63165a2ab48dc8e170e9e304c1028bf312bb1b344a08ee28297) (ReplayFast.packedGroup 6 0x2bdc1e38825146e28d451f8d2d1b0a33944f48f7d20de211463a863505524002200c273029620ec93d84db06c60d8493883f907f60fdc18683c7107e0e6466486070c0649dc5798a73166a199c2008a4d148e29444a8832f19ca27a490486350c6e400493e820111d20cdc94580e48803199c5398af307f20fec18683c71efa41bc42286350ede30d42008951065e49e46d0927ca4f3199c93c44db90760d8c1b08b3722e2136c5d3528d980e211226dc667160e2a1c93883f907f60fdc18683c7107e0e6426d8a4d148e29444a8832f19ca27a443092090c6a18dc8008201066e4a2c07288e711de236c081854f0ba94a2e05e85d0a00330d493a8c0a89b7199c5838a8724e20fe41fd83c71efa41bc42286350e9e1dbc61a890d0802302c0e2832f09b6297c4f4900089b72c1c543886111a2136a944c30710314a1e3cf8be6a50b21846ea878b17ce1c4c941c81125031c1c3a382dd060e08e414a527b829609cc93d883aa4ff080419b527d921a302c0e2856d0d5d49ee1b29262a4f308143b78337186a22dc60588ed0a9e039405e85d49077343c1fb883b015a02ac0578b0706fa20dc88a85ed15e62c2c333910913ca23ec497812d2036095241dd253107513de1fc83fb061a0f1c335885f11be302c4578c35232a13dc3af86d90e6d49de2f68607167149d6335895d19aa18d487c86aea43f1ccc13f483b92ce293452d8f7d0e6225344aa8da91ade487c41d8041007a00ec565812d0d4a166c2ea8ace907747ec7be8635078e21148378d9d107547ee0158029000604aa41dc861078e21143a783f907f6234441d859d09b541ee283859489b72ebc1be84da90770fe41fd92751815136e3c5853d1baa1e6c5d68bb10e221c1440787451076149c26d85949b3b0fe41fd830d0cd6199c35288d51816367448488f5186a0a7c1d7815123f641ea90fd21f24e32b2c88a8ab6a43f29347be8635078e211483783f907f649c4200921f24ea445453952759efa18d41e3884520de1dbc61a521f950e2cdc90f9273a2e22e9a938c6670b3a45ea398ca4d1efa18d41e3884520de296c4b383f907f60c346658c75223e496c92881fb1d062b2c1d789370b3609fc56787311da549964118b229a1f343c9328a4ca4df044c0a24d0fa4d6343c932cd6924c949b62e88bc2a4d71674583526789aa2c0a687c30d1a1e499c01580290006332c934c9551ade04aa933cd0f14b6259c7be8635078e211483783f907f60c34933803d001200ec5738825146e28fc6c28d6f223e494409688d7075e1a9449f88610e6209fa933d25b12ae2904932c82524c716745d9525b94b6259c7be863520de0fe41fd830d078e31d488f925103f630d446b83af181624fc335827f11a22182687cd0f24b549661fc83fb24b1343e1868667201a498c6878aa2a01b010401e900d15cd498e7be8635078e2114837921ea4c331d488f925f83f630aa90fc66712ce0fe41fd830d243e100461a911f053e25341d78da902a2497606185d0a4b73df431a906f07f20fec2d18bc315162b3c92cc825146e361488f8c35181619ac200525783d2089a928c30d223e0ccc45b80bf12120542200ca5b13ca24342008c0aa49f327c8a6521f94b62794484890311aa242c335840199aa07143574273861a052c1e3827317c22aac5778b2b16c618c47be8a4d148e29447f9832f196a27a490f836506c62ff45a49171178e16cc2da922f12961174070840107560ea40f688af120e054433481950d55100620081a7248b066435544018b6a03842d9845d245e0c3420082d1075e054448386d1115d100620089791226024c914c1c52001487e3188f7d22b7494c5264273861a052c1e3921f24522a4c5898b57246e09cc046915b06c62cf48b88bbb0ce24944432515b861a0f1c8ad886514b629644a8832f12ca0ccc1d580df033a2cf42e891711775456e18683c7034219c41d58bbb12ce25448ad833284e748dc5ab8b1516262a4c18683c7249e0b14922836106c62cf492b886314b629644a58d2d12ca3df442283ab075218e431d874f0e6609c413988b717b230b4484874702a21d2c05d85611462429400d52578f3a1eac5ed911d17ad49165898a93061a0f1c92a924510c5495618683c705a60ea44b3925392a22b02927cb5716262a4c18683c7249e494652d8a59129634b44b28f7d108a0ea431c863b0e6607b414f88d7127e09fa927cad715262c4c1e388631976235404988db121224fc9258f7d108a18e431d924d8ede3a0a925c30d149a291c4a8894b196a0eac1d481ed0e6a09fc034820102a2492606c8336a48f0c341e392411976491652d8a5912a234b44b291a1223e3df41d58639247a240c7415241861a0f1c46a88db121249047be88450c7218ec7418cbda23e0a7c65e894ca4830c345268a4712a232d491e83aaa46f2d5c18683c717ba0d946318a37146a34b44b28ce5108a0ea4431874f0e6209c43c5874717b148a618683c70c623df45238cb519ca0eac1d4886310ca0b4c91f86311efa291c67288650cd619b443183c7061a32d41d482d3075629444f48a4d1fe63424917922915ee2aec91b52299fe648bc432866b0cda218c1698dad24520d8c9208af3156e48da921c0e1066d490691792410b462c2c91bc8d5121248da920d171159d48a67f9922f10ca19b443182d31b5a)) (q (ReplayFast.packedGroup 6 0x293452889e90c623fcc90b86ab024616d2904cb6f1c9e2ddc9408dd110c90db672782ad16de2ddc3188afb14f648249558a591a5a211c42183c907960db43b68c3512b54826318883f07320fdc1fd83f92502291c5288ce513d24822727c2ad16de2d2c1b48e4f1bde4aac5b751ef8a4e1652727ce4307f20fec3188afb157e29ec423884307920f2c6f689e514b64a82156cb6f1c9e2ddc15691ef148e339495551ef96de393c5bb82ad0c62211c42183c107920f2c8f7886514b6297c7f989e9256329ec57d86310d52147c61a89b70d5606fc1be844f08161034957853d1bbe31442be52af95fa006400e801b144d47be5b78e4f16ee0ab46e8cb6f0cce2dac335866d0c62210c3a7884707960f2457d8abf14f60df43b68c35181637444318a5b1fe6377c6288b7516ce17dc9184dd18f161eac3d3879d16e22dcc5ba87111ba10ab63188afb157e2d2c41f839907ee0fec1fc837d250229345278a4714a23fcc4978ce513d248244ae88df11b6334c4da92170d56218435481bf089e114c1e082f1255e01b4101876f18a20ab42be82750f2a47ba957c6310d56070c3548abf15f625746058a7b21ae30d45ba88d116ce4ab638e87a0a4130df457d8abf166245c45b5866724114a061be83f907f60fdc3188afb157e29ec1cc884710860f041e483cb0e9e113c22681bf0eda30d4605866b0d56278467288611baa1e2c3d2879b16e22dcc5ba8711250141ee2a790fc9c9f393c5b74dd18e8a203c6e88da520f5393e4128a3519ca28dc67a8a3f13d218c4696884312ba211c1e483cb1c9e4aae6d69214a543257446d90011216147c8af4e4f8c622bec55f8a7b07f60fe46058c350a4616ca0cec19d1c9e2f52939c11f0d55393e0ce8b55080206740a5836506c649cc5e48bd116764ab4727893d255549ce0ce8bc908020d8c1b28361033a052c93992a1255b445459d52a188020d940ce8bd0a4e70fe41fd83f7073220fc5e8893d1efa291c5288ce513d22b4c5878b3b2412393e8b890e0927b18c45d44401833a2d540ce8bc9033a052c7278a8f161e36844118bd1161e2b4c547816d080216bc9508b3b24e6219452c8d2d12794a869508a4719ca36b48b88bb8a54316bc49e4e4f88020e641fd83f91aca207c727895312ae26845298ae91efa41bc2928a8f15a62c3c88a837d167620dc2f68a13177201346de8c352541393e7278400a4b744244ae86ab21d3236c0b890e89c9f16bc58792530e6135965e88e4f161e2b4c5478c9f1aca496a200c30d078e10045478ad3161e2ea43188f7d148e32d467283a910c6219465d82d30cda4902955cf7d12562192954c6311efa2934953cd69254b20945e8440188022ea2650cbad0f2a2ec2200c30d078e18c47be8a4d12a2332c63a91a1223e0ccc0fd80d90c623df452889e9148e33945268ff307f20fec5698b0f194109ce7a88ba8833b09cc200917e818706740618150a547393c7be52a198164a7e2b6849b09a54a760d181990259456e0cf9250880309cc0a5840122b62d5a94dc30d078e3df44228525197a4a5c0b7817907560ccc4a88966a2b72eac8ad836506c62f7494cd1151679456e5d58b131526444c5ee837d106e44543018b3d173201348ad9069861a0f1c7be88450a4a36f494b817502f241a46cd812ea52f18f445b89d69b7b080488f82a51b7a095a889ce4f078e2c4c549830d1efa21148898179193e0cca889c5250c7a2764927806e880309cc0a58401222620ea94ac607106d4a4e00d8a0ca523023413f51e3861a28dc51a8d8512ca339463a83a910c60aa48f151138b3a444a947d25d1785495600d8a2e927b05b418683c71efa211431a8cbd24aa219452d8a5914be23ec4a8896513d2332c63a833307560ea40fd80bf221230d446988d712794956333928f24aa49ee2cd8b0aa4ab199c0b692550b362b3a0b6c30d078e05b249ed251136e23ac49f92908e6b0c341e3927b149a291c4a88cb519ca31d488f833307560ea4431886503f602fc169866d02a2242449e827f0e6a252a93dc30d078e3df44228635197a49ac93d886514b6296452f88fb12a225944f48ccb18ea0ccc1d583a9186a3a0c45b81fb017e49444db893711da4a46046808f033a0654072827f0ea61abc096804d0af949ee333927b251f166c545527b9b4249544128ae6a2270c341e38a87160e45548898363166e45c45d386671b5a296c52c832f1a5a25947be906f108a0eac31a876f24f33a0c481925da4ba05440ce85d082db41bc5268a4712a232d40b6511395962c1c543830d222649dc939886524a6296a93bd06f196e41a2939c66b0cda0c341e39255149a291c4a88cb519ca0ccc1d583a910c6034c65952558cd619b418683c71efa211431a8cbd186a302c92a886314b629644a8896524a20eaa65ec30d1979444e5838a87061a0f1c93986671b5a296c52c8951065e34b488f83331efa41bc945863522260392939d273166d45565838a8717660d944118da1861a0f1c51b8a351a5a36144b28ce51efa41bc1d588650c6a19b4928440184e6100441d4d9d94a227a435548d18c6a455241dc59d16a1136e55d8a7715ee0fe41fd830d078e136c4128a37146a28fc6968d8512ca33946b78f7d20de211463a83330c6a0aa40698d9d116e3a0c4308909126e23440a883af03fe09fa26dcabb14ee) (q (ReplayFast.packedGroup 6 0x1732666d2b70296048c2ce92bf25920d949618823146e28fc6c289e9199a453488491a8a57f048c95f92c8a59708d41ab52c991322f3a963c6f122154afe1b28e69146e36147488ccd147e27a46bc910f10c221943cd92bf2587166c96152bfa2120fe41fd90d724124afc35452c58a4a4612961d00d159d46a6430879b10ca0fe41fd91a911aa419c48892bca58316745e852bb8b3a2d5295bd23d0295419e1869066a47b16742cd90e082970c34091814b17be2d5c5ee8bab06ca48f4432886107f60fe444c8bdb10461e6c3ca8a37146a36146d490ed061a4adc2d18bc8a56f2c4c56b8cf5177617342e8897d255711848f4523d96ae0d945d5830d247a037c875d0eb225548f60918bc916ae0d945d58b1315262b5c186915f221e44ac91e8a371af23614102833501b216c44be86ed24b31b443678525185532ce186833307560ea406c81a11965493e90492b70a3a30d291ecb5706ca2eac5898a9315ae0c348af910f2256473c51b8a351b5222645ed923d10c632ec3ce924f0ce2438a927c96519ea11dc605814f02a20ec40f6897ca47b2c4c5498ad713ba47de33790e38b462eea4eec3f907f633d490490fd08ee237c46a8c35001e329c4ee86730ba625f42d986d708fa129a0a5c123029615cc5aa90e317524aac5e850e3a1c62ea28d4c86507f20fec430879b11aa244418692bd24b60f1419950e390ca438c319862f151e2b4c5878bd106ca44ac6b49258a1c72f44895924f147e27a488445738cda19ac5478ad3161e2d545e98ba917a24aac887912b22be15cc51f83f9241227a446a916f122222640e28bcf21ae1ac20a5c30d0246052c8d4886510c20fec1fc90e316c22bdc53b8abb16be2d44319889916ba1e6c605814f22de48f41b38e6918ca47da91ec86115ee21941fc83fb15761e6c46a8911038a168c5a9882110c21e5443283fb146e28d451f897d1b524aea8fbc3c3061a209463a923d146e0a744b283aea1c721941fc83fb10c2438c1b191f7176a2a1c5838acb176639a48878899146e2ec46bc8d850f363a4460592bf986a14942909184a3ef0d8c43283f907f6218418692ab17f62a8c5738b2311322fd43cd8c0b11be024c8b78cd31432080488f8953129a35048fb50e390ca0fe41fd8861061a438c5da8a87160e2b2c5d9836511322ec43cd882311aa28dc51f89111b0a27a48a692bd20cf0f1483352bd838a435c35750e390c221941fc83fb061a18cc8718bfb15462b9c591889917ea1e6c60588d522de24442d183c3040207145e192bd066e036487e85d1139648144be52bd90c21e5443283fb129a25546d48941257727a42e686af08c215e488550e390ca0fe41fd8365221e44ac51b8a3f1b0a27a4666910921c6403486c51a98cce46a48d152b9a2de302a95bc85f24121f942928c34a353199c8bd866723ce46a495ac5a316154ace24a91b589a62c0a8d4c6670cd60d94887912b146e3614666916f235243642b951a9a41243662d18ace99fb09fc1d8414b861a048c0a591b510ca0fec1fc8cfd16c22bdc53b8abb16be2d441b38e6901be226451b8a3f16ba36144f491a106661aa41e190d699fb21941fc83fb06c633f45da8a87160e2b2c5d98e69221e226451b8a3f176236144f48e91243933f61b1886507f20fec430830d01be49b48d48bfb15ce22645fa879b241243641008cfca1b32a8c1b180df24da047486c89e51fe64662958c1fb066946a61b180df24da39a48d48a3f13d225728dac30d0cda19ac9588b6115ee29dc55d8b5f16a20d9c73480df146e28f467a8d85144616ec8d08333066a0f0c44c8b5d256646d443152b38cd619b41fc885f2412236c86b8c351286148c17b87eaa563199c958917a9d230c341e28e90a56347c4955c0df06c60c3473490eb946e3614875526d816202b405586b1025e23ec4f251a981be0d8c1868e69221e28dc51f8cf51b0a35bc666833503f6482c01e803b0255052e091814b16c22bdc57c8a7915762d448d4886510c20fec1fc878b11322d7477e879b16b6236c48585a325562d4c7f9832f245e3e3e87e85d08297048c0a5886510c20fec1fc878b1f1e2ed45848a89160e2b2c5d9836511322ec48a0879b1046236c6b4890b25553e3e9368b231f1e4422936c8610f1621941fc83fb249e2fec5528b2515ce22645fa8efd0f362fbc46d890b25563fcc197922f21fa168c93652ab861a259c4f286ab038a05a41e2816b18264a861d782710e8d493e43283f907f60d94887915f225628dc51f8d8513d2333487186ab0d522bac0e28899121a2b8c2bb8c348297199c8bd81230296493c05880ad16461ac47c7cd972255052e0a592a1016202b47c7524f8cce168c5e18acf0ae70d94102857282974a84927814aa54335a489591f0a49f199c8f3915f86ca209463291a082972794333814b00ca01b42d18bc3159e0d9492c510f86ca493a0a5c3f90cce19ac33685a3178a2a2c567889911b6052c5e0419da1ae457a0a5d0d71216457a091c19d16da06740a58b7b0246443a940c3c9108a0a7c1d451218f3a4482904c3fb07f2302a727ccd50a9e134a6e8c76f14c90db64108b76855b21941fc83fb108e210c354895d0792147c61b412396da2dbc3188e4f16ee048c52d8a5914be3fcc69689e9108e210c9408dd107820f241e592b082470ab41b68b6f2412) (ReplayFast.packedGroup 6 0x5ae9518a5113d2489c5238ce510c20c341e38a4d12a248dc65a8ff31fd24aa40b591a5061a0f1c4a8923707f20fec93a92c90d5505ae430830d246e0fe41fd8bb11dfa1e6c90488d512722624488918f1e5601ac0b586ad0fba081480a52a98c6e4aa2955cacb156e2b8c31887951e562b6c5598ac6a44f2c1c3189226a55318d4318912d0f362ec2951c3f907f60f1c7be906f108a18d43188a87160e2b2c5d8876b225a22dc3cd891110c2297c4f492bca2b70fe41fd83c7061a0d8c93b915b149a291c4a88cb519ca3254199911f10c207ec06f8b0715962ec477e879b232a48228adc30d06c649dc1fc83c71efa211431a8631150e2c1c5658bb10ea61dac89688d70f3624fc4308a5b14b225444b28aa9992a456c554527f8b3a438293ec94b14993f563d4849d1faa3752139d23d04e5493612387eca47f0bd43b587e6a46f00ac0168336a3e31da43f251a9815e1fb2570d209225a318c17a876b12a6288c3f544f781a607ec27b4273832a16748d4827314b220ee6968ae084e7167456991a910c21e543cd88651dfa052c0ca859d024609cc8f8883aa44f02c405686ac9b4321941fd910b21fa175a41dd22714a227a41fc83fb161e20ec46a8b9712223682913c3991efa41bc57486350ed62a3c587912ca3e30e5459d51a98246052c2ce8731913e2f3a139c89f078e0c341b19277179e09cc52d8a5912a20cbc696833319963df406986350b362b4c5878bb924c246a44a542738b5e21944308efd0f362b4c1b1827311f625448fd8730a2873df47a986a88e632c3c398512984e21e2c3ce827f127e235c3a38b1aa1af02c486b4d0f9b52266a0b5c069061a05c40b5833715530ebc0fd827e92d3442496486ae90770fe41fd85af078e0c342618ab5152e2c5c90488db131208143b1883b149a291c7f48951196a4054373833700da01ac368919490770f1c7be906f108a18d4926473186c632540fd911f078e0c3419983f907f649dc90490d718c6465431a914312d109ce1fc83fb061a0d8c93b83c713ca29348848f7d108a236c39886350ed625547418d6f23f506560a58123032a22545b041958296048c41d8895176a2f4c44f8bf71a1e09cc52f89e914ba288c52c896514b60cbc5538b2715d647c45a38395032a2aa469e8ba30af23cac8ba87ed0d5e18cc17982f5037e30d493e81970ba244a45e24aa9861a444c9148be8832b2d1c5538b2715d60c343c5879b0f3a1e3c3ca8bf117d22aa49138d3d174615e479591750d5e18cc0df92c9032e06542e883ab07622f141e182710bf6235c3a68147127e1434086827f03ba28ca913c71723be1c145e29225892a1732554c79517d21e743cd878b164e2bac1fb83fb11b6242c5548da1174547c652d8951061a38e28f1c5790f2a1f92687c2731a1d477e38b8da49a1f227c5fb8aa7164e2bac186886510c20fdc1fd83f906fa1e2c3cd879511aa2fa44888aa91746343c2d18bc51b4227947f9832f1296174495585cc95532ca455487170e0a1c1c25784b3047208ec5199155a33604541ac5129822617ec0a34ab38c1e2aca889c60f0e2e3d461c188389b7b11842534da18af21abc96d81c49acb15e43f64d0f8af201341b188610f3648246878951133e318c23e91929a1f15e44f28a211e5645bc17a8dbd0fdd20ee2ce883b17a5318e1b18e91223e30d241dc123112a052a39ac1c1186d15ce2ab85968aa73ab43f342738cce48020b6c30d078649fa0a5c14b02da2d7c13983630aa62ecc5e88bdd0c623df452889e9148e339465a8a4d1fe60f1c186857310ca218c1d583a9197619b416992268ae72b9c5ee83fb07f247c492d85b48aa705b4960427397ba2d7c1e3830d0ae609cc5d992a90c623df45238cb519ca0eac1d488630aa621922b9cbdd16be15cc5e844db915648220b6c14b02da2b5c5498b1316ae0d9426d8bab18c648dc1fd83f92441136e2d78365222505b60a5816d06ca136c9128b508aa70b4c91f44db82da0d945aa83650b5e20ea0b6c55302961cd455d8a7715ee136c4328cbb0cda208c0b683c7146e34b47be88450c6a478a39ac14b199a1cd41399154999b18c495149779a5e3df2139c2731ea2343a39ac14b0ae635944118a8f161e36822b9c5af1a1e05b42d78d0f0e69052e0a58a5b1ad215cc8948b568ae7052c0918ccd1bde2d7c5fd91df06c20d8c44c89770cce479c2b9497797ea25dc1868be714b248a6365897c92ef2f4437785a31766296c7f991a7168a2ecc5918ae715462d7c52f89e914b2259452d832f12a20c345e185cd0ba225f423080fb12ee48a40a780c325be0f0c10083af066e09d462452dfa2de43da4bbc4c30af234f430889770d5d477e0a58ccd1bde2d7c8ef8bb2a45324344c99229094d33362ce8ccd17a148a652f89e914b60cbc0479228a1ef1aac3548197038a15dc87b4ccd8b3a2d54666814aa5bb44ac5fd52db8af23cac0ba86ae999b296c6b4912a8297052c66692d2a5b315d43aa87e4a5af013470a812d01a6041a96ac3fb07f2237c65385cd092a118438284a709861cb2969c59d179133360a58ccd25814b3e5e985af2305333666692cf17a54b4602684d0a59f16740a54ccd8296333495d52cd8b361a528c7d0d7231d4b260e288d512214b0e357851d0d55393e0268e4ea57f08ec38752b781fa22ac4be91a988c2)))) (q (q (ReplayFast.packedGroup 6 0x4be697c92fb10c94be697c92fb94b635a444d92dca5f321841fc83fb07ee130c44d8aeb164e2fec5fb83650f2a1e6c411920911be28dc51e88cb19a6350497a8b4700a207641bd914b05e2112c97bc3c123194bd66c28d7906ca2a9c5938aeb061a318c4b4c2050eca0cd437380d32409048e091836d113e25a290bc711107125a667d8b7b16de485c4b44fa78f3a0bcc7d352f3a5d2455474192ed8c6a1da442151558c6e36ee1e5884692d325a467d8b7506da2dec5b78b4b22aa4bb44328a5f13d236ea39ac5791e56234435786370e6936ee6dd8f2aa5db33ec5bd8b4b16de25a41b68b7522aa15e4976886114ba288c978c7630fc94bb667d8b7b16962dbc4b4836d16ea45543cd857915f62afc53d92ed149e294451189e925b62344896876b25df0bd43f752ed957e2bec3cd8a7b25d2377c31a863722594bae4f28fd711a23a0a974c3c9243b1dac422515596ce45544328a5b065e487452e8a2314b234b44fe8fe906fa4ba47668b70988b0cbc7f98c450ba13b366d787631d9a323a974cab516d218c46ef521d8f161e545b8871723be1c149128b6aa2ab2bec55f8a7b07ee0fec1fc837d22aa218452c8a5d14be34b451189e9247e487431b87632359487642383cb2439455657e8a7d0f161e545b887170e0e1c1411c823b095e12cc8aa8046a4e73fcc19789e90b6a49cc2e852e79ea6210a1b6c96919f60db45bd52e591b6237c4a18cd325c6452a1b6cb6f242e0db2971c2f9054a4b861e4884486db0db451a8ce516ee2bec55f8a7b16de208451b8a3f1ad234b44f48fd7055a36ee3188dbb16d125a667d812316f222544b44fa79f4e218a95ac1030ba125a667d8b7916f6048c95a92e116ee2dbc5b48b4b15f62afc53d889916ea485c2bc8821147e27a451a8ce5147a350451191751e562194430863312d21e6c89682f521a20aa43f752e199f62ddc5b78b7916962dec09192e106d222645ba8821146a36a4672921715f62afc432886107f60fe43ca879b11be2db42d188f316d617442e68103001a442a970ccfb16ee2dbc5bc92b516d22dec0918825146e28f451a8d7919ea35046d48ce525c222645ba921707f20fec57d8abf14f62d2c43087950f362db490488df0b46334c5b592570b9a45bc2d9845922154b866d68b6b25bf168c5b65217a42e2db2969c6d7043a1bda92bc2f50ece080c12792570dcd4ad667d8dbb8b3a2db24b4c86510c21abc1fd83f90f3605d44b44cfb82460c340a58aab15de2cac5b18cfb078e4ad45fe92d306c6227c5fc82050ec621145268a4f1fd224bc4a88a231e8e4614373833717d61b3c36891f7176e12042418f8f01c203645d288c9115e1c5c02888d3247e0bd43c58dbb04a14b4e5b192b517fa2b6444f8bf8a57b3d4c3584d9d9b3a3df295acbe106ca3334940d1f7176d33ee0a5812317fe225467d4d0f9a1e133267dc14b16c62cac5778aab17c22ff41b29281176e33ec89552ab8d52066c35852a98aee148c3f252a38b462f52948c4970b994a060a591f78b3a2f52139c6cb17d5052e091814b113e05ac091814b112a2f7c1e38b5716262b5c1868bdb04e647dc5d5924910ca32ec431925b148e32d41d5926d834245ea920c1a1248149261e3922d94b234b4925521f83da487a8fbd23d0b5e0f1c5898a93061a219452c8d2d12ca3df4422928107561da40b7929684e7048c0a5816b112a2f6c5ef8b5704e62eac92491f7149a49b44a88ad715262c4c5d59209078e0c3491652778b6a16cc070847d225949d631c863b247e44b2936c66f21c62f228fbc3c716262a4c56b8f7d108a18e431d876b179247dc896524982d62eac0a58123112a2f7c1e38b5716262a4c56b830d2346496c5268a4719ca21843cd920917562a4c56b922c9f1f0814924920482db0c341e3819d0c7218ec896816d01b23e3a92dc3c724971d8c422522789361732554c8d7127e0f1c1868aa8a3470f1c4a6895719ca294c4308f7d108a1e6c31c863b0ed644b2725c3f907f6482489692d9232909ce0b592d2832b3e0c1ac416b8296048c0ca816b04e62d443188f7d149a291c528832f19ca27a444f8b5d1c96199c8c7d1a316a9392e4308f2b0f161e545a78b5923be1c5c5a992250e092b8617b87ee84e74aec0b5c1950296048c139816b113e0f1c570866d0cd6199c72586311efa291c672886321b209d48bdc30d148e32d41d482d30126235449f89092495392e570866722b52b861e3886514b234b47be88450c621d8c5d844f791ae494449f9290833b0d8c725416b913e05ac33384f715c2456c13a819d21b343645694275a56a2c3a0cec66722f60c341e38f7d149a254491b8a47196a3fcc33583f907f6482446f814f0b6a03640708151075e067413a88af129611742d9419d861a3df41e383fb01c219ac1fc88d5122229344a8923714a227a40ce517ba37e2f3a8add17b17512b86318917b127913de1e3830d06c62b8427b8acb0c62037c7be8cb7996e0cca570cb070c62037c93644f7861a0d8c93b83c715c23df45268a4f148e25445048cb5246e3254199911f09ed2b86186836324ee217c33586350c621a8c5438ae1176105ae8ad837d2546291c672886114a227a495592a314a227a49138a4719ca2184526832f12a20fe41fd816b00d205b492d8631127a2ec43cd920911d2168c072928b174d) (ReplayFast.packedGroup 6 0x2fea876cbc30b462f42564cb25154a198c5e886470b3a2ecc1028ac90c162d141b180df066a25344a086cd21ca2fba564c205164a2a9471286c30d7e07642c68b451a220d8c06f8857066a304c4a691db17dd18fe331812306ca208c51b8a3d146a33d46c289651a8236a467290ed25fa218c65d878b0f1e1e745f8863f168e460c0ec860b178a1b1c2c3858d0b4616942878ac8a1db0d944118a371b0a45341868ccb147a35046bc84c3024643b497a91a1040a495c8f58335186a037c464897d00a21b3c3688253007e4b1a981d0ff20ee0fb48015301816a02e436352ff8b462a4297ac365104628dc6bc8663040a46341e092dd16122a245d385f11c4a41dc7cd8baea5bb194c42a50ed86ca0c344118a371b0a332c51a8da9147a35046bc866321da25f410292570d9e1b448f592c7249f010401e85d299670d944118a371b0a45341868ccb146a33946d48a3d1446277465991fd8f1e218a659c66f0ce20d944118a371b0a45341868ccb146a33946d48a3d1a82288c4b28cf513ba218c3ce8cb2a1db0d948768ba90c8e493a8bbc51b225943b62fe86530b3a1afc5488b110b1a344442a4add97ea2b745fb4e3184ae094c16482f895bb0d9458f8a9f15c60c345e786470b3a2ec4102918d22560f0451b88571af236144be874f0d9e1b448c28483258d053626191d3024645dc0a68aeb164e2fec96e8365146e28f451a8d4119ca219443083f707f60fe43ca879b11be302c4658cd325ea2d1c02881d906f647f48a5414d824605348768b4503b22b747188a58a3db191c33a86c295bb2c94552886510c23bf41fb878b17de0dec227845307de30e416d8adc9c63048c876830d25822ecc5a2860b098635e46c2897d23da296c52e892f144638c297cc57b25af01bc4dd4e31968a07645918ae7164a2a94551830d0d42081436786cb0da2495c963836124864b5c61a8e831192248c4db88a700a20364718833705e20f04128844f044e0fdc048857b1f4d4b5e14c82f50ece400c3f7856b0d91490e18683c524854b1e186911f23420cd4617cc2f1d05495e2418765230947b609181d916462b9c551830d10ca21841fb83fb07f21e6c1bd8c0b089e0f047c750ed861a0d944118a37147a28d46bc8d851a823394665886510c20fdc3cd92c521da08148f5833501b247b44569208a1db0d9459b81d906f646341e0844e925321941fc83fb12fa173423084a72216266405580af1252452a0a6c30d02460d8c963814d21da21920a6d2c706c60c340a6886121db296c52c8ff312a20cbc88f8e9124ae2f0c2cd90ed1765495e5918ae715460d8c9608bb301be39cc2e883350b6e25f407e81fb08ba1484615414d87f20fec5918ae715460d8c186878b0f1e1e543cd912517ce482446f8bb31272334c06f8205066a254c4a68c531a8232d492b92d7178612d4387821b049e1f7c8c286e709061b44902912d04fe05341e283aea5af36a42e880fd11594b1e1b18823146e28f451a8d791b0a3504672886510c21e6c962896986c63a441868ccb223e08148f5833501be2b2c904896922594b16329924f920a46328bbcbf517ee0d946ac8aa116420fdc8bb8b4303b2182c1bd844f07da3444801858d0d9145de9278d8522ed493e1b28d12a2ef0d942618cf5249e2f046c083651d22447c58f8a9f15c64b14896859b1762037c8bb8e50a58b1e2c1fb836515422c8429e87a90f4a2f945f684b50e1e463411d823907822b748cd81d108a1493e1fd8b1f061a44ac51a8da919ca21842e6897d08c24b1a8e9c12323a6493a95bc72d0e09493e69e889b17f62fdc8fcd2dd174628dc51e8a35147e361451189a11b5233946b791f9256e2d1c0ec924f178a3c7e2fa8f1ea49f0d946c2911f1af22fdc5d18aa7164e2bac338866f17a6493c431879d181616745da91a1186a11f49628fa0a49f2f4c5a381d90cc636145538b2715d60c3435083f710be27745da837b0c02190c0a486c101a215ac9278332a56f0d9488f8aa7164e2bac350804d1d224b545e292d7256e218c3ce859b176a037c70a819b11aa24440e352d799aa153426952d59d22013488f86710cde4adc431879d11aa302c4888c63038e15d4792cf2502594ade42f912d0aea1f942919192a3f34b7451f8d6f146a33946d48a3d1a8228dc5d18bf717f62a9c5938aeb1a7a0c34350886510c20fec1fc878b0f2a1e6c46a8c0b11ea24440f48b4703b20dec8fc8bc50bea3c728fccbe9164e2bac96a897c83d336141b2830d009a3a440e3812d25ae4adc0fd897d03d2094a8e9c12323a64be2659c8df23f232ca8e9c66311362fec5fb92dd146e28f451a8cf51b0a25946a08da919ca4bf465d88630f1e1e543ce8be90c7e2d1c3059183178a12d408985e8a3072a9c5938aeb098619c446f8bd311960144659918299fb079413f4cb3981624e40a7914d06ca0c348d08cb3128230d48e9830d065a0364129815103d233f231fc365061a18fc5e2859b21da2ed231fc3651d222a9c5938aeb0d4219c445c8c0b13b2318c97f85211d1e18fa97eca2307ee4bf45a3837b2602453c5e253019b0a45341b28aa7164e2bac3508bd313ba460a927c7ed07820bc422549dd8cde361467a830d2342493c91789dca5fb36148a68a2319ea0d945538b2715d63a4497e924f25ff2f4c7399182a5fb19bc97dd20117a5)) (q (ReplayFast.packedGroup 6 0xdec8b648fd86ca2c7c57183c7061a23cc5d8912b146e28d46c28da919ca0ccc0ce85d125161734432907b10c123ce2ce8bce829b0c34091814d11e62d8457c8a79112623f430685ff0c122cbc5a88b4f01be2d5432390ff16b6120436691838b6e4506685897e920b076436148fd91263322479c14d024624144798bf711fa47b27d3cc0b24123e9a47ecaa7164e2bac350860d0bfe17cc3048b47176a2f145d1845d01be19c43378a5b1166302c46a891111fa25546858d6f1ce63854659c175038d23f606f83632342318c0e3857508fa385447e919291e732cc8f686090bfe18344508663061a23cc8a0836314ea2cdc59d82051c4a385c5a091c923b145068a0918312a6314c7cd5183a306296c8e9cfe91f35460e3c78863040a3e6c63a89ed073a280c6445141a28225546859183168229d47125183a3063894544912f1509460e5d7912f173945068d991411dde2f328a0ce2510aa38e63238a9088bb013406f8363061a3fcc47d8951129616dc09583351d22447c23e845d01fa497a482c14d061a048c8c18905040a47b430685ff0c122d1c5da91a9174524161868c2f120a450452d8fe912a247b430685ff1f362d0471c8bae9f3708147cd514191420c3477e8b9d1992081430685ff168246a48a04905985e228418691d314b625448fc89051c4947e64a8830d040a47b430685ff14ea2a241b18f2ca3db228466451d391420c344328fb91c4a2a141028cc90c1a17fc53a8a8923530d8c06f8cff890233fa482c48d0c3618342ff8af5161224140ce518f90c23bf43ca8be2a30732cc5fb510b8be63322659c8a115422c847128bed185e2e7c18682050d9a25044f68c9106fa2ec42ff8836985f22840f4c609199105360a68b5d16be29e457c8b6102461a8444d81e9169e442c6178b530b362d444108a371af212046238b5b19662d52885cb5f16ba2d3c69e889b14f22be48858b530c7e2cbc4108a37146a33d46728efd16b6196c5a8912f89023a3a885cb5f16ba208451a8da919ca21843c5879523062d620f4c14d16c2048c5ae8b5f0d4207a48c78c2f957629dc57b830d0ce219bc5aa859d16a2208451b8a3519ea36144be8ce51166302c4c2920501b248bc2db84830dc2490c32041e996ba048c0f48b53185e3ce45ad4c2f8be2226c617886114b635a44118367165e07648f68b549c4b43fc32c9302985f17c444d8a7915f21e2c3ca8b59096a1c3c11d8239185e38949814c2f8d0219f48cd4add988e0f166e98efc83d3130c57b830d104228dc51a897d1b52339436586cf0b9a21941fd910a829b053469e91d302462b740f491f917f507a669e830d024607a41e28ba1185e2f0c95b859b176608148978bef0f1e1b346488f2713da280c6728c89073a218a897cb25154a2f44659c64721fd30be5928aa50cc617245e886470b3a425c2b590ff17de1e3c3668751122e2b2651187e4878b0f141b28823147a35049638a37185e2b241b28823146e33d46bc8cb2a24b00ec01f820504a532ce6178365224a456a564c30d1b0a332c6bc8ac71726081492b8ac912f930be1b292c4934702c48d449698b362ee2459c3f910af1e7443143c586ca208c51b8d85229a0c346658a3519ca28f46a08a231af21a8433792c7078a268c42b878f10c64b64459859d12d227762408c4691670d94569912f23190f161b28823147a35049638a371b0a45341868ccb147e35bc51a8ce51b522684511896514ce2a145488205231a167496a8335078a2a244ee80d91166218a42bc3651046198c4798a371af21a844d18c2f19662f345d7918d0902191c1e0885723094b1e10291ea9967198c4798cb292d30d944118a3519ca218c1fb8a3d1a8228dc6c28d79231a25a41e08b37224f07641bd844e99670d944118a3719ea35e46599125a31a120462883c1230a18b442bc74f10ad32ce8728ba8985f167489349a386ca208c51b8d85061a2b1c5818b970b3a08145c9833501be32ca479c0b501722c4432386c483d308144d181231a7a07a44798bc3256e2e841028b2315ce2a8c8928bb3090230bc52d8fe912a2495c5648c90a56f0d8c31f8b44985f2e8469e830d024621843c587950c7e2f9c5a292b706c6013406f8495066a1344494ccc112a923ce10289a3024607a45d0820516462b9c551830d224a2ecc24088f314b63fa47f989511296495c8c285b724861b3c3688767185d23ce5d0848116462b9c551830d10ca21841fd83f90f161e543cd8c0b17ce4adc24a85cd137e272c9028cf523b907a669e8365104628dc51e8a351af236146a08ce510ca21843cd892903d23f949638d3d11e617ac546865aa58f34f430d88f30b5e3c7c32d48f3a29a0d941868ccb11e64684102896924ae47ac8968ab70c7e2b3a479cba712d218fc59b41e986ca208c51a8ce510c21e6c43283f907f63bf41868a371b0a332c51f8d6f1b5228f46a086a1173a2efc56f8b1b0c7e302c46d88df1682242c47981e892530d949628365104628d467288610f361e5443283f907f636a451e8d41146e361467a8d79061a4b1c49485d10b9a00f424b820512d247ac8f452c786ca208c51a8ce510c21e543c58da9175a460e91292b68c37186c9804f1f806600dc54486530b8d186e05a80b90c361b22564c6cf0da24b1a31fc1d91e3d05368e9830d0246053456e863f1592) (q (ReplayFast.packedGroup 6 0x254c4a68941149a296c6a08da910ca21842e683fb07f21bc42a792e489ef0c341e38c9503f605bc91b84f68baf1d8c3f74473914249c20b6c14d078e048c0b6896b0bae2b9c59187df12ee11cc1b18b450bea18045e18bb30ce219bc631d25b148e45ec68a44738bae25dc5918ae715460f1c1868c63149a291c4a88cb519ca2bb464a8333075622cc65d8bb303f606842398c0a98c7175c4bb8b2315ce2a8c1e3830d0d423df494d863b0c722bb44a6819d14c22d1433885f5178525de5918ae71546217c4bb8363168a182c2fa860117422f0c5d9866f254229345278ff3144648fc93a927695e30384896497790be2c8c5738aa3078e0c345788a4d149e291c4a88a23196a3254199911f03f625dc5d9819d23422d1430585f517422f0c3378e4a92ef17ac4bb866f17852bc61fd8b2315ce2a8c1e3830d0d423df442292e90ed22bc4950863b0cde22dc5e189110be217d40e38ba1168a312606f819d1b363852578cb2315461a845d985fd0c022e845a2804d20d11f7e3ef8af112d6175c5918ae70cc60f1c5e885a3178619c43378c49148e3394431917b24c531265e88363168a07645918ae715460f1c7be884525d218b43b486c10ad6498c31d8c351f4d2bc63ef896b0bae2c8c5738aa317a22bc45238aed24c52bc64b585d716462b9c55183c7061a1a847be884525361da431d8aed129a0ccc0ce80d1168a0764530867120f62f0a530c3c7061a491c9288a6111652bb61e3830d196a33941d588b3197649023efc96b0bae1f7c5768a4d12a225ac2eb8363168a2bb45238cb5149e288c52681d910be2c8c5738aa30cc60f1c1868bd10b462f0c3378c6324c6250457887e50ed21dac896924d24852bc65738b2324122f447f983f907f62a8c186856b0d8219243228af1053233cc28d81ed0b7246ac36d8c4899e7469489641ed829e0c34035851b0b7203648ca815103da0eba631cb2315ce2a8c93a92628fbf25ac2eb87df12ae294c576cf7d25d22f445918ae71546498c8fc866f23cd1f7e2eb83c7192a07ec3ef8a47196a0c3419980d1223e0fe41fd8b2315ce2a8c5e8859d176606748d080d9168a076483d8bc30cde48244a091950db222aa3efd11f16462b9c55183c71efa21148338769225a19bc87645d7878e0c341b28823146e28f451a8d2d1b0a25945118ce51efa21149749237066222cc833874f0ed21d4c0fd85d7075244a443145d7a0ce0c341e3923710be268c554416d829a0f1c18681230bae25ac3ef8aa3164605b44328a5b14b225441978d691a5a25947be884525d20ea41d587690ea605bc741890315da0d8c5a285f5251d05b63ef8b2315ce2a8c0b68363168a182c2fa860117422f0c5d9856f8ade296c52c832f1a5a173424d92a08adf468c430879b24f24a8406c8a4d21fa27320b6c7df078e0c348ec8c95066607ec0b685fd0bd618045d08bc3168a01344bb879b0ade126c4308cf309a525de1fc83fb16462b9c904847388e6237a0b6c3c7061a2ecc0b6819d178617d45a2447396462b9c55183c70bfa18045d08b4501a6318c45787690aea11cc4228fdd23251f7e1b2882323b228d4672886510c23bf445983fb0fbd25ae1e38bf511fb0d948c647df8f2a25ac3ef45d7829a0f1c186812311fa175c4bb886514b629644a88d691a5a25947be884525d20ea41d587690ea62bb41b290ec95db05bc18683c7246e325441181fb164613da4bbc3f712ee0d841b283631786453c5a2497787f20f1c18691d91996447c4bb8a5b14b235a4696896510463df44228b2320ce1da48064977a3b20fe41fd88611dfa1e544b5839915da1f7e3cd8795223e0c3466583f9078e208c51b8a3d1a5a35047be884520ce1da43ef88d3225a334c01d914a8baf048c0a688fd078e25dc1b28363168a07642eb8da1a45a21922ebc97706ca2c8c5738aa30bae468c9318bd08baf0fe41fd897706ca0d8c5a28b2315ce2c945518361078e0c348b68bb31b42296c52c8a5d065e34b44b28a231efa211497492a10c7618e43a9879b116e235c48488f5127e4a9c2eb8336a54f036495a45d7861a07ec123827f0fda0ebc2a080c30bad368618688610f2a1e6c93c80d101b2052487e805b09864a84526832f1296175c2308da0a5433df497491f8a4f30f1c1868205066d47e631d8639225945b64bb8365258125de1e3830d23b2332c88f897702da219452d8a59065e35a4696896510463df41d58b23176618ec31c927882db0fe488f830d19960f1c0b68a5b14b235a4696896510463df44228b23176618ec31c900d8ea62aa20b6c3f907f640344308efd02da1e544b55145a28a208a4b5cc9503f6447c591916d1046089c51b91f9124505b6430879b1dfa0fe41fd8c9503f6447c18683c70666332c90491f9139628dc4118bb3234205b48ca8f7d12d6294a8fcc30d078e0ccc69689651efa419c8ca51d9878e0c344a68957196a33945298a4110ca218477e8f7d108a4ba4411878b0f362fbc3a7876915462b9c591912d02de4a824bbc59d12ee47268e4886492ef25dc8e4d2a714b525de4308efd0f3625da8b6c0ab015e2c8c411835504a925de64a81fb223e0c341e3833317a245b4411906712ed45b61fc83fb17a22b4c5878823241228dc4b2919491fb2fd41b288fd1782166c5d88c9f06ca0f1c1868333033a03445a181d920f7) (ReplayFast.packedGroup 6 0x44b4331928492d7228c4b5473386ca0f1c1fc83fb061a208c51b8a3d221e457c6968d8512ca26847be8845246e0ccc31c85b112fa22b49288aa90e660eba4aac1fb078e05343ed812312aa32f467e860117660d946794cfd91fa2d1265ec3c707f20d8c67985fd196a2b02578c7af0e0d25560a68123114607ec1e383f7053625548c6896a8537048c0a688a30c3607ec1e383f90fb604741b1805719e60a6c5788cb586c60f1c1868953129a255c6a08cb514a629047be88450a4a208c5518b23174201341028e9d0ede094c12b92e31286251449b8c3502de33f41d7429b853632f43168a4d1ef933ce8c68bb2997b0d8c929429b8b26228c30d83c705361afc364866303ae2bc44a6895719ca294c43088450f161d3c40788150e260c1c041904b0b36167c85f4af186c62b024b5d127168925561b08365089e07645a2429b806600dc2e341fb829a0c3409181ed113a07ec24d8bb512d60f0414d860d0c122d1c5d180df033a2554685912292d707ec44e849b176a0df41fb8af1089e06fc06f8cc90c122e8c70a88f919ea448a24dc5ff199107ee186849b03f60a6c30683c1113a3ee44b58a750f420674388894d12821b2c54c496b87de0fb444e90031b86214224dc30d03f6126c14d44db840a33fa24dc6090c1a22741fb8fb9093629d454282052351126e44e849b1b36216a24dc89d1b86075c8c0429b913a33220fdd1ed0bfe0a6a0f6c14d0fb60c34091896b03da0f0465e8aeb164e2a9c5fd8365225628dc51a8d851b520cc419981fb01a2126c5da892901b22d1c30585f503b20dec69e8ba3178a04fc07d85d10ba619bc24b84da893744ac51a8ce5147a26846a08a371b0a443c1b28601168e3a4424d4cbd997a33ca588c19d01be25344aa8d0b128216dc3658e3309022f9c407871317412a463238b11152122b605880ab24cd07b61fc83f70fb607b45fd8af106ca44ac8878a37147a28d46c28d4113423394748849b115a2ed224dcaa7164e2bac1fc83fb0bfa17ac5d18bc5009a392c24f849b11be024c669894705f2452a725c4d309a233548bb41ed87ee07b435c86471622225c228830715232a448014d9b8d72366a710c74f0ee645e26cdc45114c30c1c801496b829a25ac5308cf317f534563238bd099e72c945528e1b17a1016e0ec837b08a60ae41fa818f03161b240a4859300b532f61b292f698cb16443644c4983b20dec0a44a6186ca46341fc87db078622b61b2830d040a208c51b8a3d146a35e46c28d4119960cd489280d9115a25f449189450da21b2c530496b829a048c624896a98c72c1c2ce8b0e98934b3c44b8f1f0c3634c2578cb471146449a576c30710292b2644b92dc94c3089c4bbc2f9049d25ae5da829b96122a2470d8ba883db225c42a414f8ca6190c5e9414d824605340008b5d05362aec57b83c7061a07b492488651166218c65d878f24b629345238951196a0ea41d581a11816053c49c86db066e490c91d492981be39a43efcc6506651b6e0f0829d04fd0a6e5ae8abb14ee2bdc1e3830d053647b430685ff0be618245978b5116a62d3c06f86db10be19bc9508a4d1fe62544739833723f21dac15090208db7037c2dc92a1149a3fcc89145b98f36126c7cb44f79592293a14dcb5f16ba390c92d41eda5762d42004cfa90ba100060a6830d02461a840b6881f09ee0a6c0f691ed0c1a17fc2f98609001229cc1b1800080130c341e387df00120d8c55b8b3716721b6c3388c6280130c341e387df0b721b6c0048a4d148e254465a8ce5033a0eac4318ab724d900261e3830d1efa002431c863b129a067455b8b390ce22982485cf8f181500267be863b25d218e446b893f078e21143a9830d196a339457683a91166002413f46f18f2a42544d141ed853613dc1e3830d0d42217c8f6860d0bfe17cc30487df0de20d8c59b8ab714e61b6c9508a4d149e291c7f98a23196a339493a923f03da16d43b48af08de30c341e387df103e00042dc86db0de225544ab8d6f14a64a8401e803b156e037c09546f187f20fec1e3830d033a468464a8333223e2adc0fd80d923f24a846db84768db719bc2a685431c422ce4026819d1252134a2dcc30d078e1f7c59b8acb174e2e4c0269069149a293c52388fb12a2267c5118ce525a907b642f87e519aa0fec1fc88df061a0f1c4a8923710be49d49048ff312961bc428d81ed0b7246ac36d80d9115d1bc618683c7246e49d491f8cf283db01b40f6445d91421afa169c59b0b3a2ee214dc4f715c62a7c58f845d23da18342ff8b4317620d8c1e3830d0de229345238951196a339464a8333223e0ea41d58863197607ec06c81a105a6237c04988af127e0a6a378c3c7061a3df442286390c7632f461a8ac1129a32d467283a90756218c65d81a105a6302a2b7c8a12229117658f8a9f15c613dc1e3830d0d420fec1fc91ed0c1a17fc2f9860916862ec45e08b9f033a037c337845d12aa236c5268d6f12163df470a863b038d13de1e3830d23da18342ff85f30c121bc43ef856f10ca296c52c8951065e34b44b292371efa211497483a907561da43a9816f116e242427b836324ba2ce22b7c30d078e1f7c56c8363156e29cc59b8b390ade2cd23efc0ad15e62c1c6248b02800300ac0148001199649a453946f1878e0c345718a9f163e2d0c5d88bc1173e0d8c0ce845d009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf043168846a66f1e9446d533599aa15ea999c76d230a4cc62908842a43b0f3490e4ae18a3a2b82997c8251d333a642e9531d802e00540098a95263a277a996c0370062164c2f884f2a657037c53780271cae16dc0bd852107a622dc4b753298dc225f2993c8991c0946ce42a862d106a199c8d95325872a294a991c017002a004c3068609144a2a142408cf8a64318e44214a53806600c4529531f8c1a294a98ec017002a004c318859d14754c6e1a484230695152e2a5931988b613e298bc0330062109c211813ea347468c05352458cd2491298ad31114754c4e45b896f07a14c462ce89dea61f0f04840530d87b60eda985c033006a4c261f5834aa60f1a6453e4c1d92823072982c3d5076d4c0e170830aa603220c746526781f6044c933506b87f641aa97ec36712510e8e3cd83a2a5ef226c77752f58a3614742d952e582f605dc2da52e38f3619ac43045b98cde16e296ec2fd05dd4b6633c8876a5ab1f3405352cf91362152962c3c721014b06117840b06b94aee7218844a56f168c4ef52b585221d1a953ccbb11694a16696928510854a8637085b6a5374614102928f8b620cd2908c7af24214a1667a897d0dba16ca93cc3350dc616ea93bc57d24eb070c358527186ca08143668ef0a4d300c401a9268a4df0814778526d837606d41dd5269861209ba933c5d1151949762f992539142361a928c20514de299c0139257246e3242926c6cf0da2229a924c6631f1a2ab2923c017002a004c388871f142e3ac450652438bf649061cb8836a47700cc018926ea443488401252378d9e1b44615522d8e2e2a62910c007142d476644a8834a3971dcc3a24573806e00c403d84ef0ae613ca8d9c017002a004c7888481153216cc3888cf5239600928d5c481235308144f951a38d1a277a8cac71709794606204888910ed45ee19785cca2f31efc8bbc41f10e945b6207915f8cc621da894c7630049447e917820703fe443e07090fd890643b623d8c2aa19300cc01881cd021e04fa84ac2071dd542361c7907b81e60d1a834c07f00fa1e1a810c5d31f761be23f1c7e309a5403638e84f29fbb12842518c0c87e30fc41f9808299f3037c67c85b69f73164c2784fad88ca13027d4ca4d1f4f3fa43724f978a9213ea7c7c3b905660efa7b6c7e51e3f33744114ecd9af2287a725c6cd22223e6a719cfe912a238863738d9b90360cc268ac515090933fe88886e499fb2c5400d8019146133ce368830f129530a60ff8c28997b36bc4fcc8630aeb086c7d64473879a1dbc422445d8da20c3c4be40078ec61b2c3ca857510c621840d389f908ba1bd44ff8f6d13f628044fe802f0a4235e46968d6f1442323c42289a30fca1f9c0bd82a711ae234c0378e8319aa1a8c4a388eb1376236c17b857b000e00f401d803f15ae3d1c123848101ce3fdc095847315cd11763ca857510c627e41fb88610d961d8c22e8a21143e3fa44fe8d691a5a323c3728dcf1b5e210c422821b0a4205ec1538a1d1042252c591832115f632d61bb8356943b010465a445d8f2a15d4430854d08ba010443189f9034e1b2c3b189a30fca236c45c89b5133228743728c53149e210c28e86a30af528762a684590a361294333857a8aeb1e54365876314b6296452e8fe913fa34b45118c8f0dca373c6d78ecd108621144d187e7054e1484164817b20ad11763ca86cb0ec611744308a5b14ba3fa4511908d0dc9117624f82750cc6127c3ca8763143a1f942ba856b0af2373c5498a8b18a628f4527882110862a8c31685f308b9287602087950d961d8c5108a1f143a3fa46968ce5191e1b946e78843108a218c153847f02f627e465acc35155115d602087950d961d8c3f287e70aea131437289ed18a633945278863108621144fc8aa902f60a8c61a49f98f2a1d8c16a82cb1b5e27e43f34c31870e258a564c88922e12aa62a68a61834e302a4b5c4970ba5242e119838104d51cce0698311066507ee3698c30829f228c1b1830d0b26053c06f8205066a25344ab8ce51482219433186bf225634545fd414f8b26228c30d8363029e2ed45d98a89040a208c51b8a351af23394710886510c6198c3c586bf14c220520a7c59311460d8c0fd91b3029d07ee4a6895719ca2904432912b0cc62fec32986be829f164c5648bfb225628d467288650cc6053c35f405b83f60f1c41f83f907f60fdc0a6830d02460e6439988a300b62c445518aa5164a2b9c591820512d633f430585f50c0207641bd8d3d17422ecc229848105720c041fa818f031604fc07d810f02162aa455b89ed129a14f448586e892d71f6c58883c707f20c341b18cbd1582255c4b58cb496230f1c47e4ab7803600740224aa997862e844518da90ba2174c3318495093e425c5f3880d0ffe1c1214dc175038e24344c2863c80b70534091839903f620fc39988a30c360f1c1fb829b00b633f214dc1fb029a048c554829a94a707640a44955831e0fd2399c1fb078e0fe40a687db061a048c4aa8cf30e660d8c494819d12ae32d4451896b94a6164c422874f16211cce1fb896b07f20fec8958ab70c161cca55bca37061a0f1c6c29237156e2bcc9104cf392aa07ec1e383f7029a048c55488fd12d52aa61e383f90fb60c341cc8363125206745518ae7164625344ab8cb51146339452985931efa2114864862d0c7218ec3a7876f0d7e) (ReplayFast.packedGroup 6 0x100464786e715321b345338a2b08e617bc3b98a328803081418c823f150a005c00a80130e9e401c54e8759146622642638a9908020d641ab821b0476093c178908f08a606ac05344018632100c205840d081e2a040538aad0f724e5420044c7898e086c1ab83f7081e2ab491dc79f10c5401e0098017002a2a142408a3b047e17bc50b900706ae086c263cff7098e094a803c81f0806102c206840f1502029c1b687b311464e522f7ca85002e1ebc8b987070436093c12982f1009a401c2f78a7494cf29bc5338017002a009c009881b0da21b2c3668331066a2a64515817722e63a0c24a88a701a602f453a85d3148617be2f7923aa733081400b8015002646143748cd90e9e1b3454c8a2b0f5e45cc383849504361334127856b05e2204a9cbc4750d9e1ba298ac017002a004c012931502d620a451b8d2d19ea35e40198017002a004c01a8481272e461453e930b068628cc1e08844a72f120400b801500261d8c3b38a332616289c2db80d901c249429cac58b101d4e4666a857ea6e31b2c009821b045e1bdc6d7878b155a21ec33181b924ce029c348905aa683416c43b53118c5a4d028eac5ff110e20da43fc87f10ed457e414816b8026005c00a816b1f2728ec65ec0150026005c9884a57802e00540098895111228cc0038aac82d705ac5268a47065e35a46728821154a295c65e9325271532f61b08017002a004c9b89391155a29e49ca93890e46285c8ea8a8494af0054009801706c205ac5268d6910422a9434c8a27148e33944fe8a2506c629e49c4933d14ae285c0128cbd155905ae1b08017002a004c7c98aa50d32289c0b589fb14b2457c5569397144a0d8c53c9389267a285c0128cbd8f2a32f29cbd15f155a05ac52c89cb1f262a941b08017002a004c9b883f7264a2a546d68a43271f17ec91d538ba7162a529b8c36106b203ec0898a8d20464c9454a51d58d960d641ab80fb0226086c546849f2041457e0b589cb06c23e4c552840f11120d6407d8a570226457c5464a5786c2103c1ab83591112005400980170d32289c03b8a2506c629e49ca825d08a606ac08d8a5703b505ae00a8013002e0d847c98aa50d32289c0b58aad081e22241ac9371144a0d8c53c91d5037221da9b8c361081e0d5c44490c923aa21d496ac01525aa4dc28eac361081e0d5c444822f10ee21d48d9c567014d352e31885b282d705ac00a8013002e0d847c98aa50d32289c03b8403081610345408165014e46cc51983c71efa3a74316863114562a546a589dea367217400a8013002e0d8434c8a27112a20d49c78a0d06c629d49928cfa82d7217400a8013002e0d847c98aa50d32289c1ac9397141a0d8c53a932502262a54546816b13d64e64519889507b646cc8ea5399a64a2a5467a922d0c62314454253979f262a941b08017002a004c809938f142e4e5c012800723b228ca9cbc36124d14e561b09393911220d29c8c36106b203ec00a8013002e1a64513836314ea4c940898a95151a408c556888922bf457c2e85359806200d4135821b002e005400980251b5e4d629c7c017002600549c48a170d9633d46bc83610e462a142408c910d32289c9c6c32b0b6d4e26018803512171c644854f93904228dc7c98a95146a33949c48361002a004c00b803500660d0c513836514f233d46bc8a6f14ce009c9c59013271a285c40d8311061e0c7418f8c8f0dd216d4292847b0c6218cc4578a3311a64c9c3b38024a717005c00a801307ee103c5568dad256e290a9c4d38914ea0d8400b801500264e2c513836514f24e1451983db15020c3498bd38d006200d4212931706a609929c6c017002a004c8099229142d4e2e1e08017002a004c985935f14654e261b08033002e0054009803506ce29f4985834314664e161e0935f8c62211a7c9ca351b52207c2d783610066005c00a8013006a3e4c550935f142e294c5128367270d4d7e1b0935f14f21c549344f939b520d840198017002a004c01a938515324e248098a0d06ca3e4a9c4cda919ca0d840198017002a004c01a83f7081e102c2068aad014e218c3c5938906a608cc506836506d229f453a931706854e261ad870f01f6125425d936ea70f0d2453e5385903e16bc1b08033002e0054009803514a628941b38f9394fa4c2c1a18a330782492a529c0310c7e294c3058f92a707182c52953818ace1d129bfc7c70d1a21ea0ccc199033621929bec87b0ff221da9bdc37b26f3044c6d9537785d208f29bac137023617cc0ed537390ea4dc6175823ca6df174c546536d86f60764225536b87fa32ea9b4c0fb1b654d9e10d835ea6cb0c444be5363911a3a329b0c3c107b631d4540535f86c20d94983535d834e24c29adc62d10853e4e542803300622a3430b8611093e07647c985d2a6b3103c556535786e60d22613cc2704454d562a0857ea6a71ac42a1857c9cff06fc73f53518de617329a7c54d0de94b563e592d4a69b0b8c3a34c3d852230f292fc20124bd489e3379226a6971b3c457525994de299c01385b30dda496437449d7916e275c32053498e3220e2953d2a710c94d1e4558aa8a68b0b9c1df5343825206fc3615341a1f61b9299fc017002a004c38e871724414c963069324a45b0e5400b80150026183c9929231004a15cc003922ca463227c9184cb7996e211299ec71f24d14cee3c78c88a673)) (q (ReplayFast.packedGroup 6 0x9403b87630802130c0b58a6f0066009c01a88291ee2420451b83c102f635e46968d850686289c239933324de4614037881b0d9e263c94d8484814f005c00a8013141a01dc200816b0fb6029c99f8713145e285c41486cb146e28f451a8d2d1b0a339434c8a27158249bc4f5874f08060d5c10d823d09b60bac16e8a951146164c40a414f94ae08f2053c07702d6053c4a98a3d02da029c540416d80ee100400b8015002636cc8af80fb154a48b40f68a24829f1f6c03b840102d6005c00a801302da48b4517814f104a27ac51b8a35080624a46968ce506ae289c10d84db27062a520b6cd410fb601dc200816b002e00540098a2502da27ac2018db306ae03ec10d81ed145e457c51b8a351a5a33944948a27040a136c1278a9505e24cb4451811b03a2114a494c033006a0f541a144db9a82314c5378027040a4ccc239906f049e235c4a382f9059a0b2c43141ed802e005400986992462289c30186090bee2a2454a8a8d0c62408c6278e7282db01dc200816b002e0054009814f154a1a649188a270c06182418683c715122a5431891bc829f01dc0b58825146e3614053cac1260d01de200816b002e00540098a332616289c53c8aad00ee47645178825146e28f451a8d8518be33946d48a53144a029c540830d04ba28340b68123040a07b40a783350bfa037c544425d8062005c00a8013006a09ac93482330436097401240a7802e0054009807723b228bc0b58a79155a209451a8ce51b52294c51f8d6f147a317c51b8079080636cc52583db076e0d5c0d882e30436029c818844f089622641858025046609766d78a1680ef29e455680150026005c9858a27080201dc552871d0e46225450688370bee183c0008fcb13d6401c6d9407794f22ab400a8013002e4c2c200816b105228d46728da914a632f454a84db00ee0fdc2018a8102461c8438d802519da285a03bc07703b629e400b8013002a28949858a2706b20d5c08d825d150224a42cd8a3a84bb01e41ed83b7089e112c171889904ba0c2a494c30d024624a412e8f6489b729e4556840d06b203ec08c84da94f3103c7c68a7903720d6265ec89b02d620a451a8ce51b52294c51f8d6f146e005400980172616289c053840d03a20d5c227845307820f6c12e8a81231a2832053c017002600545128d8519ea4c2c513840102d6029c2fe85f11512046c06f8db30b6e2a0418693290669029e44d801700260054512930b144e10040b58cbd014e0d6407d811b0b362a2406f8e392685029e44d840b014e161c71c86be997b198c78a80370062004c1ac83570236179c33e84eb014e1ad4542c2dd08a5294e20090c914f24e0c5294a79881e3e34441835710ea0bac8d94a53952a2ab49c5835901f6044c26dd023151910060b580330062005c00a8013150a136c5178829146e28d467a8da9197a2a2424092ff151a16cc2008a950c2246dc3188a751466051407d926720464922200ccbd1512005c00a801309b628bc0b58401105228dc51a8da9248e294c54c8699144e449c51989df25ee0f041ed8a81061a463498b8a78a24f00540098017150a28bc0b58829146e28d434c8a271b0a49448938a81061a325496286df1281449e2019013224e228c3965251907e05ac4148a3719ea12042db80150026005c51380d90b6605e46968d7900f201dc1e083f5108a100c809876f141a081492c5247997a2a245428481002e005400984db145e05ac4148a3719ea16dc0198035144a037c9c351b782d620a451b8cf5002e005400991b714664c2c8978a26a36f34b467a8033002e005400980350c624e147e2834301be289a52bc2eb2699202e227844b1016229226dc401150a05ac00b80150026136c52b8f92a00f01e400a801302360d4c05081ab047a114c388830a9f97004c538c35706b6299e206811a94af2a5400a8013002e1a64513848114ae28341028a6713ea27dc68589570b6618b43188a33112a4d8442a4a678902005c00a8013248e131c8c2802501c203643b3925094af12042d78a95002a004c00b8699144e29c403b807b27124cf450b80250d96295c2bc8a671f961b94519874f21462a0418688510c5a197c8db849f14a9299e24080150026005c34c8a2713ea342c66084cd093e290c9c785ef9d1e289226dc0150026005c34c8a27150a4c944508a2509362a2424080df1a06005c0098015264a289434c8a271142126c54480df0902491c01284c714f24e2450b86cb1f961b94519874f214620dc540830d10a60f0499144c7840a136c40d8c9088032a142008aa5195a004c00a801723b228cc34c8a270bde28340b5802515b227ac6d9840300f2131c54c835704760c2c54e88a114ce03ec3b18839263a210c5268705065e12542f0936e94cf1e2c00a8013002e1a6451385ef141a08141ac835714ce2ab454e8895114228cc54a87630af23dac3f28a431442166c7f491c515112a7603b8013107a114c0d5937494cf222496a81ab08a517be00b801500264e2499e8a17004a131e52b883488032a140b58031002e00540098035105228f462f840114f209ac117823324d2086c50b80251b5e3fdc3659359155a127c37b835914861e2c08c80a70d2221ea200c033006a4e1c542931502d620a451a8da919ca28f44d08d41146e36146968d79002e00540098205272e4e64240847f1476) (ReplayFast.packedGroup 6 0x4ac62cf93729f670c3c9584f899b52489a785cf89104228d467288cf26e2050451b8b051e1633d49b780fb09023ecc57e886507ee346a9b7cfe716113ece05a80b30b6e034406f8fb2a657199c47f43f187e22c22785cf89119e4dc447f41419f12233c9b88821146a36a42e88f8916324dbc4108a351b52339451e8d41146e36146bc871b15f202d405980fb02820d841b48f0a828303ec58c88cf26e24cac57a80b3016a050406881470e362be405c8097012a0264912837509d64abc238820526b14cae07d8b190e262c8438d8af9119e4dc426180b9016601d407f80fd244a13ac9ba84910b9a115c58c8ab1015229b443088650f161e6c387821b26554dd624484d726ea219c1fb901126e54dd63c5870f04724dce2d089d4a6df3e244679371163202e4059807509e213cc24a846509224dbc8a25371817202d433186670d822c529b7c0b7016a02cc04b809501320d8477c8af5028e052406380f313aa08e4957826d06ca2be29a6cda91cb53e269a68b150cce3e229b0c8af0346237a9a6d34d0c353e264108a351b523f9c03a85cd1f1211a62348490a6b31ba440d83349f5b13c47d684f2a69b226c4518b29000e2c823c1c0b7016a1e0a9a1c403268205fc608534186e20d1a99fc30910210fbe1f78c12a67b1c7c69b532d8ea21cda995c4a71326266445588b903fa0b2c127532986b64ddc1ac5325804203da991c2930e954c561a4834503164c5298ec345262f0f741ef8082a62b0b04041530b85b2199c81181a30b9a153c71d53078cce21842e6854f094d215e165885699e31c6467852ff9086211c3b483cb1d05063e29c818f01054b5660983f310a94b467f489511b361ba295ac5930bfa1afa94dc2310e0d3ade3b68eb68393227c934844f0392020a934c89f24cf0c1c2265259878e0f34928c3fd12e63a0a2b6c8d10d521aac2b68173186d492644192478f9a45da916c8891a71488644c8309103147fe2c988a30d914756017802d0dd946f63838705095e08e402451b78dbe366a8d9c82318ce311a8d1c0cf20b5466e57a801b003a00645124e638aee18bc71c483184361c6458c8723160a1c7c59088311cc620ac7464e638e9e1b2c3c58e629d8b0d240658fce9cc71bdc4fd89fd1af2288437284811612475476248819102398a8afc4590b990fc62ce8f168027004c1f84ab780262ada83bc01320ed196e009865aa1cb004c8724e178026385a893c01323fd447e009919aa1ff004c87f50c78026431a80bc013202d0276009809ca183004c86050ab802642aa862c0132189026e009809a808b004c0224ad580262b5204fc013013d011e00980468093004c0244acd80262b326bbc0131aed40160099004a007004c8015079802641e27e7c0131f9d388e0098e229b87004c6e14d31802634c2688c0131a21386e0098e1a987f004c61f40838026020a61cc0131871304e0098c129877004c61d50c99e2e398e05c80b51cc541c60c78183077540e688f85b4a00f307c8534fcb8f161c3a7c9c2b105293d9e1f5818910a93d960c284509e2b06240ed4a618a86298273fc013008e01141b8835a9533004c54c4e398cce1aa2614c48308f630a2712c81b0182218443186f50dee11640f382d5268d1c263d7870891c732e425084fb11c52ab63658a95151a2a945564cbd8b261c4c2764c4f8ba615342e84a8d991e29945464aada2ba302c12782a518692a9610f91e50ded2a8607f85d1033604a254ec5d11cfe04a254cc89b1c492a561018a8d83fa30aa544c3790806404a540c013008e011418685bd13d529f60ff830f066929e62078a7586f20d72537c71d03d9295e304910c94a7037c1a149298c1248c234cc11906b1126e38f883c804f228424d4013804e004c1bd8a748ae71f1495a4013804e004c1b88a7c89b71f0443a4401809a464c9aa84d082d706c408d40178fea1b1200ac7151b61004e00b801500263e4c013816b002e005400980df06fa0de45178a0d040a20a451b8d7919ea361419a833910360c3437385b50556210499543438902340c263425d8e9e1b9a0f6c609106505b607d835e814f41c4275407b893e01e624092d0806f04641af4035879e036c19c40318cde3752013c017002a004c2008027155a103c1ac8357006a01e451780a7006221d443b81b925a900c610d840f02d600dc0188017002a01ec009888d111e05b450b823d1fee029424a81ec82db00dc018807b047605b443d87030f9607b62cb84ec82db005c00a801302d9029e0138aad081e005c00a8013080200d403c835906ae029c446872704761bfc43d816d8372468a053c027155a103c00a8401006a01e41ab80a715421c4c9b940a7881e0d5c3ed87270dfe21d203cc015081e0d5c44493930e2e4dca03bc2eb10e900d60138aad081e0d642008013006a2a94444904f20724d0201ac017002600540138aad081e404c50b8401006a00941ab835922be28f451a8c5f1b524dc201ac72124d1009e03b840102d6005c00a8013004e00d45178825147a317c12e87210e36488201ac017002a004c9c4933d244100ce0038024804f01dc200816b00f2005c00a8013141a029c0128763000e2a640138aa50d324cfc55a8a2715122b644f584031b660d5c07d823b06162a744508a950ae618c42fb8843151a3d9c5264027802e00540098a0d014e))) (q (q (ReplayFast.packedGroup 6 0x368459683170c1a2c940a0888116522ac405b80a914da208451b8a351a5a3394421884705560f049728e8311b622cc580840326d93c2e4408b29062e186c3058b050bea2c346d08b2d0c1a2c940a08ab1015229b47858b21104216e451b8a351a5a33946d48843108e218443285d105564b943ce81a3186d3c2e6d08b2d062e183459288811652228c41080b7016a28dc51a8d2d19ca211c72e88648c373684596861b11423c2c592414191022ca431c8f6f108629347f98fe51b422cb418b8881165211f4582860b02824e1c30d4f6f91022ca431c83170ed2148c59088a30c3618347d08b249eaf18ec423447d8c7211f42d94f0b9e163f9279dc149028e031c07c4e619ef6051a717cda1165a19c47f24da1911e368418b861b0c1a2c943058b051c4b12047d04da191022ca405c80b50c5a4dd4362433d817202dc3db8f3a862f0c5c5968f6f067a36845928f031049368618b8b2d1ede025c04a809921910cf67b78317165a45b451a8da9146e33d418b8b2d1ede3f9457a80b9016a174407d833d0d8a18b47398d7515f90cf673083179ede186c7f28af50b92220459485af156202e405b80b5015229b46d08b211c4a1b14331833d10ca21843c582d9102a205c3a78e2f164a185c9cf87131eea1c8451b8a3516322be46bc8d2d12fa36a46aa8ef31ba23d1c42193b50ba207f48fc809301fa0c5a717cfe515ea182438f8711160a2be458c807b093e32344cd433d9fca217405c80b51ede389436286631b422c8430d8a5b065e35a42e68495273e18245828e5b16321c448b9833c9c4b22045948f6f016e02d4316848d164a389452d8a591ad234b44128e2f108d38962d78f6f0c363f942e4848d0c2e3684590888116524e7c3168ab1017202dc0548a6d146e28f467a8d2d18be16d42d988431eae1d3c58c8819102a3dd43c58e2512f936866d0938b15f9368657a8fe511022ca46d08b25104228d46d493b51aaa339451b8d2d19ea3dbc55880b9016a02a45368e73243a18b431d8639186a1b1460586630f3a21829c5caf51fca22045948da1164a208451a8da9276a355451b8d2d19ea16bc7b7861b0b92185c26186a1017202d49ce86630d8a18b47ab8843108e2c643b482ab25ca1e549c5539d99ca02dc05a886507ee0dc42294f578dde233a6d0c7db11022ca47f28f6f0c3602e405b80b5091a18243628b050cc63e6458c8f570712115422983c107ee36827abc099012e0254957885d016e02d4732837d029a3d5c229533583ea0efa7b7d387104228d46d48ce5147a288c51b8d2d103e22045948f6f0c7218ec7f28af50b9216bc3508ab1015229b4451888f16422cb47858d550c2e130c9ce879d276a302c46d8c35136a1dac99a8845277b0a8c3f753b581fe19c42e8539d946a339451e8a23146e34b44408b290d422184338938b0ed6211415187e6a71728d46728a3d14462ac40548a6d00de30d44dd8c0b266a215c3f6522b86f2404a7edc551245535566d48ce51aa93dbe7ed8f6f10424e1e4508b249edf22047b78b28a5431d8c72251e981ee0d2a759c5430aa21f92440c89b11013a169508f2c994716ac07b48819d0a02e405a861b0d8a198c4408b251d660d846518af50bea182c3008b0d160a2c2441080b5016628dc51a8cf51b52174407d813f01a2448a759c0b9016a3a143628097012a02649ce8e8510aa3acc4408b25017202d474286c5270e026404a85c90d3e13f47af8881164a20949c38b2d017202d474286c50cc6186c6d485d110aa0f049da874f146e35e467a91e9090239bc3768ecb11621dcc59051e9947e35bc51b8d8519ea2ac40548a6d160a182c57a80fd01be39cc2db833914fa11ec6148205115605d44648f1380a604ba765cda90b9a17446728ab1015229b4365846110c221943ce879b0346302c90280fd23d122069da874f017202d474286c50cc6186c2f985ff0c12183457a8ecb11024ef4789938b16313c4e58293bf16121d3c24086e513ea3c4c6858e650b6e03442d68abca77f2c24582874f012e025404c92af01be3a2a9dec6cd0d962c7458c93bb881e136a9dcc3771d893b2e30d85ff161217cc3068af50c122c149da874f017202d474286c5016e02cc04a80990d3e3bbc1e084811d964eec37286ed0d964ee40fc8b1915f21c6413753bb93ea342c2db80df193a2bf29dcc3c1012e025404c881b193a4abc67cc36319f13b2e1b08f130dca206c67c8eca9e2727d46858f130b6d4ede6728e92a70f3a1404b809501324e1a9dace8510a14ece2d18f16a73b4e7458653b18ea23bca9d7c349018e3f3a9d6c1c10d5539367268b2c84bf0d7c12f8358a757208463386e8a7531d3c66753a782c60ef29d2c88d1eed37de6fb85b4a7471d6437353a18ec62c82839cd851a5a0f3c839833883df2ac40548a6d11a63a0c4578937061e0a040f7539f90422c92604c8210c6230229cec6751e2d4e6e0b892d7a5ae15f29bac097012a02643189375162939263b18e489fdf1d4c7f753998c623e2a7fdcffb0c62287c6968f8a9d9b15e424087e51d9a1b929c7c6311c7d3dde05c80b70e9e1d647bb4e77816e02d473b538b8bfe18247f28b09160a127c24085cd0dca35e44e55389861a0d8c51c538791023c5a864c48d21914e16229840907e94e0e1868f56a6eb19e478b53738c624dba9b8c49522e5) (ReplayFast.packedGroup 6 0x249c58c8099012e02543c192af09962be4102848d164a0db457a836702822c548748a371a5a35e455880a914da1864594906f08e64ccc22e88d319f6206c188926f115e1d8c9cb8b21129e2c1267dca6d015212345928099012e02543c192af02822c541b68af506ce43a451b8d2d0c322ca4239906f1af2132c57c933311a611741028d8515620cd44be80d32695186649388cf091a2c9404c8097012a1e0c9578141162a21742658cfb16022be4102836d15ea0d9c8748a351b52339451b8d851af22ac453683db1d7a0cd479680d101a62c24785885924de46242e386cf240a166c4c98b0d0c32130c9834ebd891a2c9404c8097012a1e0c957814110ba132c67d8b0107b62be41b68af506ce206c785926e924f026404b80950f064abc0a0885d099633ec5808af921d228dc6bc8f470e9e249c594882f1d5b0f6c42c4927a1d228dc6bc8099012e02543c192af09962be47a3820519b2148c365836d15ea050458a8a3f13d228f462f8d2d156202a4536906f08e6001c22e897d1d0601bc18888a7137611649cb86f50f52459c2be81c10cda1aba265d0e9146e026404b80950f064abc265830d24522c640a08b15091a2c948748a3519ca132c493906b0132025c04a8783255e0c341b68af506ce28dc6c28d79156202dc05980a900e629b41bc8e2d1d7a1c6c38a81f9042e2c145908335272e077445980d31819249e0a08b15016e02cc3358dd510c22c643cd8e2d0e2a2c82265c099012e02543c192af02822c548748a3f13d228d46728a371a5a02a45368b011d5a2ca483784730996023c0488cbb12ba18d4928461b92f20ff2265c48d164a026404b80950f064abc0a08b1506da2bd41b390e9146e34b47568b2908e641bc11f8a3f13d235bc51a8ce5147a317c6c28ab1015229b47908ecb0eda01bc46b8c351376249c1bc84030c36404c1e08b19236e3dbc60581c10cda1abc432857d253a132c26493ab0df207fc1114f6f8f563cf643182d521913b2e1b38eca9e4312345928099012e02543c192af06ce2ca43b18ecba1020f0430d4ead87b6186a73dc5710f363db230dc0b7016a0de473d436d9fce186c5868b0921d228d46728a3719ea1e0c2468141162a217405b80b5016601cc038837b1e42044c09f85f91b66034407c8b051602007c240836d042e0d642dd8ebd04de0fdc3188b190e4a218c59488991e79186e58490e9146a36a46728099012e02543c192af02822c5433385d11b5a21846aa8ead03460b64186861a9d5b050458a866721d228d46d48ce5146e33d404c8097012a1e0c9578ab1015236b4430897d0d961b34765930a8f074dbc2468b251bde3ab41b887829d5b05047568b29162a18c45808141162a2ac40548097012a29b404c90e9146e28fc69689e922aa0ab43338f6ea1d312349cf4fb19c86211a756c0b507d602dc756837108953ab67568fe707d620bc0388935085e0d1c06580f69d5b3f9c58483eb105e02dc05a838708960fdc1a2834703f203447568141162a12345928821146a339451b8cf51af202e405991230dda323c5828471163236b458685f9096a13aa785c82f1d591236246936e993b2254664448d82822c5455880a9091a2c6464e8b291f6218c44218a4d148e29447f98ce513d231445828f31161a199c6d68ed30b6a1aac4ae924505b231148744c9d891a2c6444a91cd091a2c6444a8d390132025c04a8c9d255e217405b80b506fa11541ed814d160112361be9383164221740a08b150132025c04a939d1652327495788951e161b2c24680b7016a11541ed8b01106a05343918b0521f63b329c1c099012e02549ce8b29193a4abc44a86cb016e02d41be8453270620d499e871d15f22c149e0c205277f4444648539d9e16050458a80070c622c8444f837d016e02d4229845507ee0f047b0cf6110c53c2e0a08b15017202dc3c587951e162c84594889f102a205c3a7871d271e2c129c5c4f108ca124290bc607242d417633386310b9a4174421538789063e829bac5250a3e1ac28fcc3750689432636586f69f631d8c59087111f613f8e3ac86cd1d3a1b9c1e081f906893f660f882129edf3f8c78b4f5f8ece3a0a4e6c9cd14b53c2e3ca8b2111223cf2738c26f04da07c410b4e2f8ee621426d0ce711df1220616b8c0a8283025404b809902823c5a30dcab1015224c20a0c1411ebd0c5e00f816482830c5c30d860d164a208451b8cf51c5e368459683170c36183459285f5161a2204594860b160a208451a8d551b52339451e8d41144628dc69681410b5e2ac40548097012a29b404c8f0b0c5a18ec7b78b2106f63f6474188ef21922c042018783255e236c3ce885710c61fb416a91f90ba6127c2648b1920262be41b28254a3f3047405a80b300e203ec081813f017603e2717c3170c3618345928da1165a208451a8da919ca17d45868e2f22e721940d185d0a19329b40548c35156244b445988650ce2302a7ecd21d25d22bf4580878388061e0a7b7c88116520c5c30d860d164a182c5828da1165a208451a8da919ca17d458685af017202dc05a88a3212e198c4328e5b07ee2c6422884531fb20f041b090809e17368459683170c36183459285f5161a22045948f0b0cde19c47b78b211146208405c80b7016a28dc51a8d2d19ca210c423874f078220542288fe58f163dd61fb88629edf)) (q (ReplayFast.packedGroup 6 0x20a258ecbff20462f1258cc901138d2c561ed8854961b03ec47f4b09946a339476d4b0586e2103c1ab4b0181a20d1a57eca5d1446459257cc89510a12bd60698334956341943f24a6d871e20e2520c87d1d19275620c8356929f4d3451a492782260dd41ad49198f324ae2467cfcf275e007c99448bd98da13b2458ca4d24e62942417cc3514c118663188f5a891b0f1c65b446b8cd637521f8c0f306db0e2c1a4414186e60d1205bc3c7108902d630380b3872e20e204cc889222901c64938070812b07cc109407186da2cb403888830129025e6c884ea812b02545948b2507e24a8204ac07106da2cb44468b2080eb16ec039c0d1069901c6592807515ea02dc05a8141165202cc038838708aa0f0495d407186da2cb404c8097012a4abc7818b2900ea2bd4038839115f211ac6894071816e02d40398071270a1152235cd851a5a02cc1b68b2d158212344224141964a026404b809508d64abc30c8af9105e214442a874f0782050230cc07515ea0dfc30c483199ea16ca3c1c22b06ad18661b68e4c88d70db4596882f067905061b68b2d1e0608144148a37017335e46c28e2081670db459687631eee2c8203ac07518a628f4410846a8153102443a40759fce050441780a916420db4596814100ea2c6436588bd017202cc3c18b050c32323c37288b108e213cc3908af91e8e0cf457e461986da18645964783961202a4590836d165a050403a8b190d9639bc30cc74f1db9050658480a9164201d458c86cb06da2cb45948141110a3ddc30c871d1cf918661b68b2d017202dc40b87b11c39050658480a916420db45968b25274a05046048b1487e305049b98b14815302a45948141162a025c04a8099124e2c94950863107e1123658083c11ced11a611186f881530db4596882f01522c9443e885108d21d3c03a8b1906da2cb404b809501324abc7a38c8f15f207e41c080b7016620d441b883104c911a61b68b2d105e21f442887db06da2cb403a811d06ee361c41a8469193620c439493290c0622a2234c5dd1ca902a61b68b2d1e3602a219ec883126902a67f380a883df248411140a9812e025404c8b0903de1e2c19e92af01521d3c23440a980ea2c640a08b15104228f462f90c914461b2c73787e50fce15c416480a888d3208451b8d8519ea20bc78380df1d1e1b8c19c433d83de1e2c1b68b2d105e0c649d480751632050458a8821147a317c36586f5092a43245848a23103e047405c80b3191e39bc37287e50fce3684582847108f615c41508241041213ac48c86151322172425241ef86da4c0459640a980ea2c640a08b15104228dc6c280df14fa28fc6b78cf5156202a45368f47191e081c8cc920b119207047894075823a0cf45828ebd03de2c9430c871b15f20da44128a371af212343c1807508d11e0e19e8b050c321c043c14469828202e4059870f09d611a430a48a9803e07c47e744698472169c2d289d480eb01d4234448d8dfe1bf4246461983de2c9475e833d160a0db4596811d017202cc77c8b0d0f6e1f045908b1d104a28dc6bc8df50c32311a0f7ce65067a2c1475e836d165a233c3e088a901a207bc57e8783047224961bb8abc919f0cf458281ef15fa399438b8707047246f41bb80cb157907be1b68b2d129e0db459689250f821cbc75e8b0901be050458a833d160a233c08e881f06ce2c3438d871315f22c841028825146e28f45208d7919ea36146a0925726b20ce4796824f08f60a8c40d830d06220bcc2da863303dd2c360a080b9016601d43828da5095e185424884f2924b3af458480df067a2c141b68b2d017202cc58e86cd11522c941b38e9715f21c6c4928b21104a1d4451b8d790dca37d430c48a9817202cc03a8f310e2e2c34454938b09e53a5e1b1833d1d2e2c1275ec33d160a1e0c11c92b09d2f338410286cd06da2cb405c80b71f361b9c590874f0f6e1c4c4094e07890232fe3188e48867b0cf4235c92716490cf60a08b15067a2c842bc836d165a11ac78d8883105228f45118cbf0fca1e2c7464cbf86da2cb444187511c0d11ae40f84c3067a11ac396836d165a103c915446b867a2c84594876300e601d43c48141162a15e426180991df220a451b8a3d1a5a288c4d087e50fde1e2c1668705092a134c266804d090211fc5848cbf08d62c7265fc141162a02a453684cb1fda0a8431b9056867b0cf41b68e96867b0db4596833d164a1edc05c80b7102e1c5457c8369197e1c3c67080b701720db459687b7102a1d3c0a082391d7a39bc584859b0b3a16842cf90c110e53af61b68b2d0d9a381e9dd8b1c997f01341b48495197e12049b7433d910a0cf2235c74508d6166c25e4da18da2077c37348cf86da2cb4467894f9f022c92467c36d165a253c6898da10132025c04a821b06da2cb4207835706e24abc102894f0dde233c08e8d791b0a381c5808ebd078210ec1ed8d9b1a662ca49d086e69d7b0db4596840f06be025403883b91f82059c2d1811a9c0f08141b68b2d158231d459483c1110621526d0caf904360db45968cfb881e389a4a7c36106d22be420790128f07249c5928da106da2cb44938b25104a28dc51a8d791b5212343c180fb081e0d7a246c36d165a123459080b901661c3c3e08b1d1bea3d14623492786da3e723c1c495096a174c586461988e213ca265c6cd276112363db8e0686db) (q (ReplayFast.packedGroup 6 0xd4c387546f822651b61bd835ca8d70f1c8315469883e108400e5467845e0d72a32c2fd04c9518e2109461821e0d72a2dc50d0e894ec608c9426806f00dc1af93b1284e516c0224037884200daa2fcef90e15517608c840d06bd50f625d840d081650f2a2dc4b90e1d51661bc8deaa8af100c1dc545584660de438a9450a8a7344442d54519e3648aaa27c2df102951360c281daa897006400e8a2ca8931034594837108162adc1ad543d803650f2a23c7c50f862adaa22c91d11a5510e3db888d10f1510628693d8a87f0dcc809543d897212ec00c8048a87708e400d87cb213150e600e80190036290aa1bc3e903b54d56268935509a950d63e3887a9fbb0dcc7ee54339f9e03dca18c07d042535c61b4804d105235c4095542f86d201341cf542d8e0e08ec604542b856e0c2aa14c23b083e0d5aa13c7cb0f9a2adaa12cd3d028d508e5bf8bad15122d42a10c2dd0615507629c8895283a11440c48083283f0ad41db541d8a720aec041818383060ee299bc7a7266d506e1bd8db2a4431c549104e999d322082a0ccf4f10ea1ef455b541781de0d1aa0ac60b124e044c8a790a51bb62ca2a09c3e907ce020aa08c74d14d23662a07c5a90b56285a031c063099e183c3944f19913e3c6283ac3e320e950363918603070220e2a05ca710456011a677cf9b19de2b02a04c41f27490ec61d883ad06260c541e583c91855501e38b91d89f6f1e7c7db8ebaa80b225432d5403841a0d12899c70722661c2aa00ca5b14b223744a583a10e714ffe147801aa7fb1b4c60253fb8f9a21d2404c8090d854fe61ec83d701050f961f283e301054fde3e5887b0ac61c3a71dc863197638ea1f7c7b30f6a0062038c07107dd072603881c8831f01c40c7531580e24c5298ec07126394b5603892d4953301c454c401380e2004a83bc07120ed196e038865aa1cb01c48724e1780e2385a893c071224d43fe03890fea18f01c4863501780e2405a862c0712189006e038801a803301c400c401d80e2007286ec07121b940160389004a0f301c483c49ef80e227ba711c0711c45370e0388dc29a6301c46984d1180e2344270dc0711c3530fe0388c3e80af01c402b405980e20162641c0711905020e0388082987301c461c4c1380e2304a61dc07118754fd61559312a7e7081c64782ab06614fc638987b909661c329f7c071164a006400e801b00921c3278ec37f1e394fb62cf85a10692083402253a38d9a4e8a9f5c2bd042d4956038801d24a93a56038868d0d1e3a529f4c7591c7d4f9e43a8ef906bd4c5e0389316a7cb0b0415f834ca7c703bc1c38346a7c3208451f89e9146a339451b8d2d0cce18c4769906f0d56395c4ae886503320b6472653df8c623fb29eec0710e2e13b4274860f00ad1fce0388c130e8d005e3f98016a52701c400e92929e3701c41ad870b1e361c1a83fc1bb20fd195603886510caa020a9edc01f19360ddc0638abca7b31d2c3a282e705294f5e038801b003200744f548e991d223c29eac1b91a854f4e1728294a7a301c4326864f002641da9e7c07125aa21429e6c071112a43929e5ca0113024f263338e5aa78f199c7cc449b8726227c24d45d59f7617529e2c0230a120a5a9e1c7190e0d32ae38d8caaa763045c1af53a98042046a9d2c7cd10f543de0d890f6a7431204266539f82b60ef29cec79f16e53c0e3908f02a717076436353858f7a21ca9c1c72110314dce3668c04a6df104c20892aea69b0c1c22a500380e2204440783070b22400c688885aa6971d3c2b5880ea65b18c43338f1114b6296452f8ff3065e34b44f485b30b6a173442188471c72120c0bb84a30ede4b5a8f7c397210515562aa91eea617048c5b25301800e2dd2964c0710d6a075c83c8814a58308bc71352b9988a1aaa958c22d04d527fe24089fea4e708ec383525992fa29644344f5d9eba3fb292bc4f51909481e3188fed149e28246448c85144629347f487590d9a392475187e50fce11ec2b882c7240d49460f892dd0431487e0f5827ea39b0df41ab51bd8a1a12f28c4c48122cb127c4ff51638c621d8c8aed27d1085447e1028b4c8cc301f433050fb8ec62e2a87bc0cd02c943a63b18bce9f4712047d14ab780e2006455b50c18d961b9249ec93d1791136626c84dd0a7542de0fc821b05e2099a84ac5550a4e165a7f3d2391e993f7611783569f3b0efc0fa823c9f03107c7c04f938d221f1c4394f818f9221d2687c49f090215e46878e5a9eef0bb43e94f4580e2006c00e801914653cc627784f10a5e1242790c74f0e8a42ca78dc1b719053c4e0fc8d5e9e1701541374f0380aa09b277cc2eb164b01c45924ee380e21a4c86e801b00323b7e023804506bd3b2e49e884280b70c6402d4001847e00020a6c85d0299052e18c814a9d7b1cbc85b47d18eba42523e7c7cf014a1f4274bd10921ed39f61e7925880b708fc02d400190ba000254ac02d152930a60168c289cef01047ee414d863205320a5c85d0295399601f915c9cab0d949374e4d815a4b22710ca9722c53876366932c9c131b4c76f4a6181622982554c041155137d63e0870e9b8f0de49604d1588b6345214fc29f243d36661718ee29b2307cc7c94cb789de155c2794c6d80e2006c00c801d142d30267048b2c82d703340b54b2d80e2006400e801b15992ca60388d98964b006c88f4b219b8e) (ReplayFast.packedGroup 6 0xdd41a443b58b3a0ed2aa1d413068d513e176944e9deb1d6477a553f9e8a3a5400e801b003228ac3ac8e0321692c265fd8e4917e90ed658483b4aa7b22548b84f09860e3c22601c9f518a6342c51e88210b662eca584c5a91c3d10b65da8fa117f50ed62ce953f085a2c241fb8e3729f616ac1da8c030e8a21c42b3801d0cc6123c04f953d2a831c7438b87d698070bb4601809c876b18ac1da874aaa7f2c24216859d2a7d1f7e5c88b7b10460c343ef551197fa2feca888be6aa7f38dca7d953f2a4638dc00e849101024f62a9fc2ed0e8954f65178df1145954ee4238631175e418c5d84ffb97e62ffc5db8ba517f22fac7fd8be0a8d72e44a358bfeaa6b1f5459654f3aa6a2e3a90cd21916f514a6a6e83710a520d24a79862aaa732e345fe814d16ed51ae5f98bf928d62deaa9bcb8f17fe54d60a68b78aa674ebc1ad55319e5238228fdd1fb14e554be5f9875317f152c65198a3b146252c4517552d82462e42216c59d085954ae3cf8868aa53447c5b2552797122e045c28b8b0cce2b729ced39d16e154961b88abcaa43227c6645519870220da938c12317122e3c5c68b4d16ca1d64938486f97e21e7c5f4442d885a3ab443754d1842a0b0a568cb9d29a22f8a437c42d16122b4420c886f0b52123c38b85ab281e28cc0198a2c95a32c24437871d0b52123a437c47110de16ac2d48045145e011c515802506b60d848d9486f88e216ac2d4848f146628bc51587131042319c75e442d9c6e53ec58495192a4210b471b94fb2a462b44437862aaa4338dca7d84652a4210b6216952315a110b626b8e370c5616a42d185ab091e0114855804709c610b41ad55219c6e548c2388ad12a41548e2d485ab013d5486a64862b003a00645948f4510e219e451d8cfd14561c3c3188e3d1d792b4600e801915a21242a59cbf10d9a52caa8fcbb717e62e945ff8bf917c21b34703551d97fa380ca8dcbf3188e2fe2437c86f10a154665849514aa2f07e4132442d885e10b2a79c0c929e55266a4c8bfaaa2b16a42d5809c885b10b43645513a1662112a88c00717e9543e85c8bfe89af1384297849288cb135c232848eaa1342cca844b098b3a2c22a86c28d03ed542e20d841d003554265f8875117ed541e20a801aaa0b2ffc5db90bd1ccd540e432886329761e54a5e550185da0b943a34b09961238dca7d840b003553fe44d8850a9fb228c40a54fb837606cc31554f98842107c00d54f782962e3c5a694cd171153bea77812317222e1ca7ac007171553ce0bf8164a14f2dc45b58b6f16f62dd45b393cb214d53c62b08814a9df048c5c74b098b3a2c2275fcbc717d63afc5d254eda9da2fda661c30d198553b66238bf0a9d742cc05b91851699429e5b88b6b16e6429c5b354e9911e1afaa73c30d27f953960a28147030a03e2a71c6d30ded528631894a0a9c32ebc7db8baca9bf344442c54dda826536e1b88344a9a3396c5df54a597fe2fc47db8be89613100c0518023003e0fdc23884911c6e123c03f84e302ca5324584871d0e2e18ac33186870cee159c3a28cc91c822254a5990b3294a52d443294979f4e296a584c403014638dc00f8023092201fc0b294c9091e135c1fb8471292e18ac34386770ace1d147768b0910b210a442854c98d1a18aaa4bc491010201fc2478e3707ee11c438994970c56198c33b85672926386ca6894c8a9b3296c43254d79c8253563748ebd29a72dcc1028b5aa9a337c46e954cf870e41eaa66c7591ca9374e5f78be717f648ec6e98ebca9972ff45ff882118ce42e2943d28717dd53265fe8bff176e52c45f054c7a98e2deaa61d4c317fd525e34687bd292d531e5fe8b63298b08149d554c397fa2d8c85e8e5516f553061a2834b06ea03daa5fcbff178a199c5ef54bd97ae199c5de54bb97f22f043338bdaa9732fe45f28fb717d952de5f2849f173d52ce5fb8bff178a2fc45ef87510dca526e6e98edaa93352645fa4b09a9362fdc5ff8bfb178a2fc45ef8b091041526ea4d94b32932208451b8a3519ea3394a5a88631b5a31daa5acbe11a962edaa4ccbef176652645ee54b397622fd45ed94b18c623e82a57d3230f9e15a2a56cbc30cce2f72a55c4cb17e152a61a2834b071603daa51c5b70b660344318834706c2528aa53c6cd275552964de89c319ca314c43290b8a9472f648d98bdca9433e847f78beea93f3e6c5a8549d9782311c5df549b97762e9c5e08bbf293318c47f754978b3a1244247852f09ae15a2a4ac36106b5524e04194918a0e43129cfd317273d523e24f84cd198225faa46c07f01020fd2a45c8a3271551dea3b90c8a9130e141a6548783821aac0d2812c8f47087c3d186f6a897006ca254c6591463192a42c52f0a6a1b227f3c6d31fcd520e3b18ef2a9030bf4a3fc40b08a551f6184871504d951ee2408830a8f330fc1f6864f0c8e292c2018161089a11441bd81daa82f020ca099416a5630834958547799c6209a706c5931c1951d618a8940a87708441a653b18d261a4459250dd946e28f46968a2320de48748d6507f8b56026a2f3c1b5077e41fc1598296806f1a4486e886f10d63b8c11d835f006e179c86550dda7621a4434990dd022e006420f93e6a1bb3a349d886890d261f3486e943b13bd4ec62d38e1128ea21ec9d890110b4a011c1af5475883e1084436943b165a51ce2d2809ea8e3))))) (q (q (q (ReplayFast.packedGroup 6 0x5264a848821146e30c46bc81f90dd9559e19d8491010201fc0af83b50b56559c1ea83b72b5e027414b55af87aa0edc2d581f31861559e0af83b51c6e53242d185ab210e4c8c02395668677057c24783b52b5e1c8419d55c79d7a301c74e433b8b561244040807f067630c2ae2c01b2a1a433416e8814ab873b4c5df4c038dd24eac6018bb317f618c45ee55af892201fc0af83e10b5611c439395af041a16ac61855af945e027404f8feb81363faaab3d4e106be0dd4a59433b84263f640f983b706760d5aa74cf6f186d53260b0867b0c5547a633c94e887670ecc1468467299247a2a86d50d0035543ea51951d2a6947a6347801a98630f5461891e8a9731ec4a494af9a646027c294c7451f0e1f5a0afc15f0a52559c57c54b3ab36046aa46c09d013e026c01945298b3a14a2856c23b06ad14a6a46815f091e1c7439187170a5253bc0af848f09c647b2294c15f091e1c5c391871d0922387ca4683b52b8602041c48e3708e2350c65a959b04363f6429495af068a198c85683c10e8a52cca5c9513149a291c7f48ce5231e543aae1c15f091e138c92955c18c1a494aa46d48d02be21f42ce8e1f10a156fe4168874a91b16741da815f25b21244247807f0102138c38e87231112361c43b8875291a1a3c981844d08a20e540ed55bdab122eb2addcccf178956e65fb863117b55626ac48be8ab6f0d2c1a2838f01ed4b6644392d89c8f391c51555b586f211327d2cbe9178a2fdc5ef8fa5174556ce0878ab6ab6319e44478876ab5f453c46755ad8cee1afa099c35702660d7aad5c79f19c6358a0b2c62b0b560592ad4cbf117b2352c5d755a786c23602ad2c7530fcd568e5c5814d16e956865c4814d16e503360668044ab3f2e3c5c2863116fd566e0dc959aab3b52b45fe559b836218aaaccc7f90ff61b12acbc67b0c5606a436242fb850a0bec16153818a164e02acacb850cce2e02ac9c35f164a561c023446790f6119c31555918fda0a943f243af875e0eac168827eab1f2e046678f7cab1b2da46a58b6eab171ec443c4ccb999629ea56ac37915a9253e4a7882082fb06040be5587846a0d7aa8ed0cd2a293d960c58f64a9d7037c6fc5445a2122c4a667cbbb0c622e9a270c44d08a20e44818415f82be559c2ce85ab10a2216471b8ccf013613843a581f51ff94f66a2282089dbb37e40bc8fa0999f1674248808100fe38dc2d5815f2ace13843a2874b2b0e4f62270c15f2ace214444d815f0b3a559c2d5849100fe123c271885110b2168c2708471199e0fac21d84411dba03e4841940a999f057cab38ccea9472cb48658acca92f031c0224edd90b254741f58edc82bf13841da8471292e16742d58e1f0922123c26b8e3700fe020427187450e963e1c9ec81f52b0e057c33d94ea82bf028ca5187d70d1e057aac4c63117ad528e2d187c10e36528c87b815f82be18aaac3c16527fe159c3154f878e8a0b9c3a54033803200ca139c2731f0d00ce7a28c6d003600cca254feb9c0600647a28c6d00363fac0125585976a2de47478b46ab071e543338f3eab03082c0fb557f86c2114aabec0a10fad55ee5c58f7d16e921ae81d908709b61a3c4358df50e8e0b8c59654a3aa6e048ca9c8b4d2a522d9487d86ed06ca3382a4bc4e1076a11c4a84859d0b56387c248848f09ae38dc232807f0102138ca51871b1c823e44a7586630cf2525aa75c62b0d8206a40b24f91aa123e42a51c5ab0b46167439394eb294619e433d86772a6a54548658237219a43dc10c54a3aa12528aa75d5090c5605940d486c1294752644108a371af233d469694ed108a53ac1e090b517da2ebca518b72aaf3301c05b557784220d12a93c0b716dd525ea8e9561292e21827c8ce6b2931119e2b084669dbb048ca9344e19dba0ed4238859d0b56387c248848f1c6e020438987210e8a1d2c85493d90f621ff43d981f327fe3e4433d84e09f233e441b88453039a3f3aabac1d123fd3e460918b8d169a54a45b28b8706ca3e42ab9c3c7075d53de1b0835ca9974ffc3a3527185121d2a0afc1b102be0d7c0fa809a9f23208c6338cd89dbb0ed42388edd0b3a168c2d58e1f0922123c26b8e3709c61c4c3908e1b1f2143de1af835706ea468a7c8c07f21ee198ca6592710cf619dca708f91145e49541bd823502360d7a7c8c3611b02228c8ff95731f2153861ac8357008a08d455b52718cc63904855927129ee0d641ab821b1c6a53840688df917de2fec3ac8e66a1ef18ac0b290f703521b0468d9270aae7110cab8c3012adf2adc1ac556d8f760c04a7e556b84760d7aa7bd4f7171a0dc409154f79c8253dc1b08823146a339443083712739138627184e10d7d3b761da84710b3a4df470f8edd2a7e1efc4468874aad308145bc55678c96387aab2c301102954fe346868f2a7d558e33c888b0d7e190c70f5561aac21e543c78be2aac32f943cf8becaabf0e241a3555d8cee15a2aadcc032ab62ec46238baeaab7300c7d08bef188e2fd2584cbef0d9a2c22aacc28b0e95555e5908bb69f0f2fe47c38bfeaaab1e3c3a98f6aa10b1a343e39084aaa72e347be8b76aaa31924041554b975e552c5db554f9efa2dd47c58b72aa9b55344238b8f176a2fec5bc8b47061a4bf2aa6ca4d148e35a4672882110c62ff2aa5d23b175955267c58b88aa8f2dfc5db814d16d14e2e447938aaa8b) (ReplayFast.packedGroup 6 0x208c3b7876d146e35e4a6a847b180a0c3c1889073185523662e496210f16587a140c3650c6241bc8e788d711a624fc457828111b1588645185930be219d457695510d7d587e4118a3519ca28f462f8a3719ea360437a92d310c615340d380d71169459e3d49166a99b3904b0f8b59299a2dc2b0fc79f1c8237ccb0ec7591af234b446e93a31d3a0f0439c827112fa0c841d095db16c9586e10293a2ac332f9475d8becac2f228c1b88591101a162ca09944908995856a248358ac2716440415611970e1e7c5c4560f8b465672b06c63b0c723a0aa00ca591a5a5004831560b82160112b04cb0b159e22d2b03c6d50de95816759854d144227f47044fc7946e34b46b483c7016e1d3c7e35603813602741b8956e9f8f259c52d83a910c609c47e355fd834a57f2b00c3c7061a0ea2affc36506d22cc2afec19b025957ee3388868abf316745d6501b87ee406aafbc7950fcd1d0e31587430779339e67395f5aac2218aaf9c15b2be34fe4a2b55ef974657b65c98631173157ae3469384abd32e8c24f8bc4abcf1ef440a55e58b0a2052a7fc64729fd541e20b9506abc716ac51755e18b5216ac5164ca5994a218a1f0c5a907c1577e8318bd8abbb5544aeb55db88060eda177c3d7208e0bbaaecc6bf08821b02aebc6c509ce1b0aa0bc387282d495600c9254a0ff16a483f4ce987ee1e2c67455518c8a5542aeac5f52915574e28587b30e8957464a78bc6a8db100ca365187880a461aae7d3f5108d572e3d588daab8b236c4a182f891b30c3c10e88d88cc3020433055b19486199c51855ad8bea0764404558d95da020aac0cdef247555a60b18c10aacf2f9c7048beeaac729347f492ea9d633e845d6453597ce2d7c7588b7682bf057c29a859d0b521242aabcbab0cce2e9aa9fc6211f1d543e5d58579172554364478e10a9ef1aec22854d397de3e845d754c58b165572a5cc049008a17a210ad3f9051640cc10a830727f20b0aa59c717092552c69fc83ba8bab362c24f85d49c2f225470b4c6fa9a627ca1f1c3e318dd52be6f78af8a943555c5fe415f8b52057aa4ac38329653faea848feb17ed3e9e7208fa69fd72fc45d18bb51fd62f7aa07d56717b14ff61ea838923d14bae97590b516e54bae85a918516b547a61db82db0899461e18084509013202436050a983f25372842c30906f2112a7f5c6cd0f1e3b327c8cb69040a2d421e2cbef17ea1d441e24edf99a6088a1e2cbef17ea0f1485a4e898f5a23049754e6b908216ea71bc5590ace205265fd3cb1ac531e64428f4e98072d643cf8b5a95f3558443044e58456560226bc7bf111a5592233c045008e53da232c161077d111e77e878f20850ed62b185670e1d0ceea86823700350bbe14381f682bf057c1da859d0b5638dc63c82ef02be428c2ce82ef091e138c664859d05de123c38e84470b560ecca46833b09220204391821900fe03e427284e308ca38dc26b815f076a20b460185a30b56119c220814915f1111e177859d091e1c8c38e849101020ecc19d83b508e23a2496c82190b3a16ac2238cbe98f34c8c76f4c03ab360d6257cc11b06b1119e1dc90470c4e52bca864447911221dc43a868d219a1f4a1f0c5ab1dbd0ece38b848e85df057c756859d091e138c71b84d70b56057c1da847105de0f841d993230e8a42a45178047008a52c4516878b0d7e52546c143b382be0ecc177859d0922020419d848f0e4208642718e3709ae11c4720844715f253242334af99c82300c54094d713da27d44a08d0b2b52563419095c6950355a45b04467914656b4ae244478b3a123c39085ab08e228bc51394c514190f862ce848f09c61244040807f09ae16ac238956326fa52e4a58862718f254fa177c3b30b3a123c27184651c6e135c2d5833b02be0ed42388727088e523457c87cf1f225324aae803307c20a34114826105dd111e2ce8e370b5611c422393231f0e42147f58a2e888f11c423384471c82167454083e10d1a21dc735888f293139aea848e6a950316740fc91e91805111e2d58a2f144e011c022940f150228aca4a93fc8767057c756859d0922020419d848f0e36086438984e308ca38dc26b85ab02be0ed423883b3088e4c8c5178a271466009450688210ec6461c51b44478b5621acae5950f0b3a3e4433b955d0d821afc37f844706ad21ae04e809f013654d21d9c33b0b3a1244040848f0e36086438984651c6e16ac0af83b508e221acad883b3146228ec51994a1004957365fb878f17fd57264519096a7ef56e45d843b388ce0ecc82393f72a190ece1d983bf03ee189c37f887aab6f0a4c1df433b8b3a0ceaad5c3d5299d0cee70f833a82770d2c09d834498632fec5ff8be9178a2fc45d188210da656aa1f0c01b0452543219dc15f076a38dc2d583e108e2124424784d708ca01fc19d871d0e2e30c465f83d5076e07ccadb55678c622eba233c1610d1e119a65fca3b142e00945198a310d9632fa618c5ab07c24b64a64948d26461f3caae8033051a4c1219dc491010201fc232848f02be0ed471b85ab07c20cec389871b2ace30c445295c92646572c1ea83b7051a0c2c2268451070e076a7c8d4991f2220843668a3719ea56a2ae5c0a3014205843ea83bf03ea1c3aae4ca2f147600945198a312b5f18c49504c31891e0cec389815f07c2559c248807f08ca0ed42d5847110d6)) (q (ReplayFast.packedGroup 6 0x2c40568988a1c745f45d54aad946e48543658a3d18be590c6bc8dcf147e27a451a8ce51a5a33d426190e314cb19ac336863111b6400442389b502e6282e2be86b081af28f462f964d0d96590c51b8d791b9e28fc6b78d411b0a33d439784c30fb658f45938bb517be19ac33680d711b601a40368a6504060a9446386e904ae093c23d80510436282c5568b7901aa0dc42da835b0d4a03ec094563d947e27a4b1e8a371af2374490a8a3d18be593436596431b9e28fc4f48d2d098659445d5866b0cda302c46d8c35136a18dc2be88472ca705cc3585651946e35e46e89215147a317cb2686cb2c86373c51a8ce51a5a33d426180d721c758fc65d935b21c5329e1b884b1095a512457294e081af28f462f964d0d96590c51b8d791b9e33d4333866b0cda035c65388deac7b02c40568b0713132c4c31886b092ef208439585930d96198c46c8a37147a35e46a08f3713124fccb1e89771146504cb2387fd0f661ed47a2964f83a23ae2b26c21f0f564322216cbb5090610b4b25c5250dc925de2c993f32c9625dab1ec5932c9a0da4b1e8af2ac9b42a48f5564b946e28d46728d791ba21a84b1f88630f16592633196478b26228caee877715d9577604181d72bb95916a098403268659061db96218516020a9f9c7750a0e4cc6322853a92ef28dc90a8a3519ca28f462f8f6f1af237446e786a10d964cc451a8ce510c61e2c65d8b07147a317cb21859312ee2e9c3388c0b186a05a483c88a315da5544b104977946a3394431878b0cc625da998cb070d9628f462f9643146e35e46e7885f034e4b4c37a854d116a024c73b897912fa0c541fe52159a5a35e43b69331218126263658a3d18be590c51b8d791b9e35046c286630e5e1f6cb20898916f22ed4540836527e6395455286e90f161ea4291847b12ee282c3388bc493131b2c51e8c5f2c8648544c45643808200fc37c5215946a33943508a371af23744b1f8cbb0d9658bc51e8c5f1ede373c6968cf509864d6c90a96338d9628dc6bc962f1ba2373c51e8c5f1a5a08147ab86e9186a234c23d89932c664d94457563f8d9628dc6bc962f146a339451e8c5f1ede373c6968cf510be069c86486f5007e1534b1f564195f60d94963563fa6b622d24c4ca3519ca28f462f8f6f146e35e46a08d2d0b261b2c33184c316d23e4458383651caa4ccc374874f13121e2c451897729fa2bb417895dd049e16ac0ec8443043629c2b1ec60b2915588604191cf8a0e14ea8a3c52310853d5e1e78f56994f329cb1949779146164c2f896210d7e1ddcaa848d98e56473c8a389770b3a2362b1dc06f186a26ec605857d03321aba79bc4711e6e057a46ccb5b17c6390470d88d8812b0ac404a48d9904228d46728baf17e221941fb8a9b15be2c6c18c8a37146a28fc6b48d791a5a36a44f4962f2b9e2f6445188d906c20da45a0860b03b247fc22786452825236658d8adf1536375443288610f5623645df96398ba230140d180c50b9a58ae0498e7712f20c4c1fe55cf9d4e18c47eb82ad2b9d236633a88d892ef451c5f18e410e56386c4108a37146a33945f88b5b0b3a28f462f8f6f1af237446968cf515362b7c58d8baf2c5e25dc1b08369168258acb1bccbb26b64742b15ca9b15be2c6c1fb885f229e1bd45df854d26b525de6bc8baf2c5e28f462f8f6f1a8237446968cf50cc62a6c56f8b1b0fb658ac65d935b177e23645ec866d01ae024c0fe821d128e25da9adc671181658d461a48d99146164c6bc8dd11a5a23642f8874f26b61afa06bc66d01ad58ae5d78d791ba234b467a962b2c6b18ec9728846ac67003c10e84a50df158be241876d0dc958ae5d78a9b1636217c37a8a1d090618e4a695147a39e1cac8a38b592c5637ccb178a9715b62c5c18c8d791a5a4e8c75e8fed1d3a080c290817b1bde58c645b896f10c221943d2912d07a158ae4108a372c5658be70d8be8ac57198c54b8adb162e35e469688dd27463af47f68e9d054e18b4290817b00de3a0c4d89625190a4cdc338866d177a2f5c2f8859311461afab12c5492631451e8e7879f2c4a58ac79f454790c2296446e8d2d14b63fa47ae93a31d7a3a746428521054e05ec2a39147263158ae70d8af714ee2d844109629946e28f451a8d791a5a317c67293a31d7a3fb474e8e091ede48ec153852102f62872b12ce412c52386c1b0962d2c4a58ac593562d8f3e3cfab12cdf31c8220846bc8dcf147a28d462f8ce51d765894704562b9be63f8e6bc8d2d1fc558a670d9628ac4b48ec3cf9624ac53208c51a8ce5147a317c7048a370f3e51dc6c0923b1af2373c696879f2c4a2c9cb13c3711fc558960d3854d11ba087c01f809312f225f41fe8315074a399422f8c7eac47228cb0fc1d91c194fce1028365104628dc6bc86e908f6587a505c36511b6282c3b8806927e60c44556561f86ca208c51e8c5f0dea1bdc51a8ce5146e3604431854d034e4d9473251cf9c36473aa66ce090a9a3aec4118a37146a35e46c28ce50fa23a8c91d81a705aa287404991a10c35473e8e78aeb164e2fa45f88b6110de2de41b288231b0251dc51e8a35043e317c67294cd1c11473e2ce91ce8c87190c95a4989904628d46728a3d18be360437a8863155211644c48484a9ab0c844be54cda47615340d3805b1261473e72094cd16362b7c54d8b7316b62ebc1b28e55040a) (q (ReplayFast.packedGroup 6 0x35c5fd857501ae39745c68bfb042a1fc440288010e9e2d7c5f38b2315461cac26187db0eee41e43ba81691e524d745ee812321da06fc93186cb1d4e18c490f83ad148e294461a8ce513d226dc3568dd50af94d765c68b5f17ce55440eb91ff0c162d148768b77078e4e22876c3e91d713ca6b24960e9cbb035c5fd8575042a397483c42159c36035c5fd82150aeb15d43d1cbe717de1e7c5918aa30a8e218479495668aeb2fec5f7875916be2f9c3d18b8d0aea2ddcabc8f468aeb2f9c5f783711fc627ec52c8ebb0aea48ea679ca0719091e8e5f38b5f17de1e7c36583990f4658741b88fe28f472fbc5f38b2315ce27ec52c95670f4648ec2a6935c842b167410a4535a02e516c517421581ae55945bb8bfb17ce1b2c5af8b2315ce2a8c39584c30fb62ecc10a853517ba18c490f83ad21da3fcc19789fd2c9a168c5e1932d204617349178cf310ca068c73b50ed93ca293452d906f1baa21840378c350f5626ec605857d03321ab229ad5650e56035c5f3821517662ddc5fd86cb16be43b452d8fe91ba258bc29a50ed90ca553402d8b8c8a6b2ddc5f386cb16462b9c5518a5b14b23fa4679894b1a5a14d41888f5721d955362c98989085b4fe42168864842b583c3318b7717f62d7c2c989891146591caee878b0f661ed410a9255171a07441e3805b2bae3834316954c842b58e410a55658b3a5592780c06f186a26ec780563d8f52128c37a4f01981615f47805621a2be1212ab2c0d717f62f9c3658b5f16462b9c551872b09861f6c5d9956517ba18c490f9621171a0eb4b1e85a317864cb46d68dd510c20b644058a4d14a23fa44f49276ac7b035c39595652c1d0eb66e8876f075958861ea963d23ca30441db85072c42058414895d3003958f6ae99639880a101c92a55658b26228cb1c867b0cee49543da9564ac73164c4c4941311465774b2383070f661ed4b279254ac434c8c0b18a2ea43f1db4b1783ad980e3a9a1d5cd7912ca374446b8c35127e302c0d083ad243e0eaa06bc59d01ad39760ad83d928ad29969fc84031d6123669fc8eb0885b0fdc75840d791b21cac06b842d1c362fa45d68a9715b62c5c26187db14ca20845eb9589146e28d451f8d691a5a33944f48fd71d4e2184432895d0eda1dbc16c963a94cb228c4108a37146a2994b108d2d19ca1d3c40287f110ca21149648e5cac43228c2c98a3514ca339433d867710c231b43c59564885b386c2165571904228fc4f48a3d18be28dc67a862d1f421aa428d96212ae14a4e00c9292ac431ea4ac6c5410de955c63168c3f0b6a1aac3548299273549de35586a90332236c4da857d0906147c3724a778b1e14ea216c0d711b21cac26187db085a29dc55d8af716a22d8493b8b57104228dc51e8a35147e35a47eb8d2d242a317c67289e91d4e3dbc6ea876f2c7549de36592771bde0d84451859313122184432878b07ee5634b2381d70cf619dcab88452a4ef164c4c48af7157629dc4118d81146a1e2c3d487ab19ca36a4b2388650cea58e45a9442d81ae49dc21694919e665112216d27701ae1cac26187db085a2b2c5da8a871756208451b8a3d146a28fc6b48d79242a317c67289e91fae3744b268dd52c7548066ea912d10c9202e8aa912c885b208406b88d9146a3394430878b2922035c900836506c249dc46c872b0fb628d4672886507ee375451e8c5f2c9a1b2cb218a3f13d228dc6bc84c32c422f7c5bc964528262e3c405842d20d606fc46d86af2c6726d42be5621946a339443283f71baa28f462f964d0d96590c51b8d791b9e28fc4f48da91a5a35a426192152b9e2dbcb1091e50ba217345c2897d034603141898e76a403035c6c0878b11b24804a48c07f2921480639584c301ae49dc3658823146a36a451b8d791b9e28f462f96431b021eac3d48ce510ca58e446c92012c4328d4672886507ee1b2c51e8c5f2c8628dc6bc8dcf147e27a46968d69242a3744b1995cf16de47949a8cb85267344b46ddc63b1b7549de06b88d90e56164c4c4933906c20da493b867b0cee37bc451859310c221943c583f72b1a19240eb91ff08a6182c180919aa4ef208451a8ce50b26262493b8860a6732364395859313121b2c06b84c3104628dc51e8a351af2317c6728dcf2c864ce433a867b0cee4d446c08dd510ca58843c58bb5242a3744451958d02d244b4af98b7eab1b41e4ac65621904628f462f964d0d96590c51b8d791b9e28d46d48ce51b023754432878b07ee58e4a1c88a306024b242288bc52c66504c5b55351904628d46d48a3d1a8202ac0578b0b04aa4d446c0533991b21cac2c9898901ae360493bc78b2c8d479698b8eb187720edc0ad962081af386c46c872b01ae2fa44108eb10b4652f28bed1e510c60b2c16a824ea1c71b8c7d04eb18cc6299651a8ce5146e34b42c989891146591c3c587fd0f661ed44318c6d07ee074422893390d8926263ba815f27e525de5d684830c723ac206bc8d90e56130c3ed80d714ee2aec57b8b5116c225dc5ab866b0cda20843188a37147a28d451f8d2d242a317c67289e91d4e3dbc3b78c0b11b6299461a89b524ed25de5a888210b261a8457b86cb0cc628dc51a8d7919ca3cdc9f988a32c8e57743c582992c7e218a06bc82112ee236439587db01ae0da48718989155b168ca5f4989947a317cb268a3f13d228dc6bc8dd1155a) (ReplayFast.packedGroup 6 0x34b467a831900ea524c48f866b0cda45549ef8ea71a122c6c56f8be30ede53a203ac319146e34b46bc85ef1c8208fc350807527463a747f682a7075101d63508a371af217bc7208b9d1e0a39bc0fc82a900e9124e1428e4101ae1c8411f87db104228dc51e8a35092615d66bc8c5f19ca2a9c5938be917e22e8c5da93891d76382491d84811d461d742ba4493946e28f46bc8cf51a5a26842f786db06db0db448e8631173a2dcc737847309251b6e51b8d790bde58bc6968cf507320c6436d891f27be18c47538d0916362e744238481233e39aa48fcbd717b22a4c58996288db728dc6bc86db123b1d648ea8e6f160658a45cd46db946e35e4b1786a1146a339451e8c5f1a5a33d458d8adf15362f8c5ce8f6f1e0a39bc154963f2c6d01d618c8e41047e28dc03a83a90bdf2eb45d78b07150e58a21d4ca371af20ea48ea8e6f16062e6cb148b9c875318ec51b8d792c5e28d46728a3d18be25943ac884116362a6c5f18b9d17123a0c469963f1ede324449b891d0db6082418983a880eb34b467a8fed1dc22e745d78385090201d22bac2d51dba2872249c7590eda2c6c54d8b9d175e120431d8e8f186a23244db804f26a90db66bc8cf51a5a3fb44238b9d175e2dcc6488481065a16ea142c2850eea41e43bb880310021d3c2ba80d70e4216740b4866309260a244108a371af234b41b69389108602dcacf436d904228dc6bc91d5146a339451e8c5f1a5a17bca49884510860f24af7836d17ae4d745d5436d8cd619b43188635175a2b2c58394e88513554435f86c503aa168c30b41cb8e42083455681cb1012168c1b64285850a057c06b87210b3a0a242f747f9861a25022f7cbb517462fa43658f05104228dc6bc9389055233d42408b27154e1cbc3ed85ef17be43cc76e8a108bdf2ed45d18be90d963c141548b27154e1cbc3ed83dd27e6020c292816914210a264108575050a510406b8721047e28dc51e8a351a5a317c67287f90bde0a24acf85ab146a339451e8c5f146e34b498e8aad0326247c33591550c6218d45d68acb160e2a1c5b48f6f11b6285e2398e82923f28dc6968bd717562c4c48f830d08e658fc7e34289908e210c15582888bdf51040af83dd2aa2020c2d586630bde2ab40e588090b46429430b45ef946e33d43318a3b144e28a467484812b5a17ba3fcc2850aea035c3fc85ab0e420c64a498a37288208fc48f86670cd619b450b85a32b75285e51b8d2d047e1c84a208319123e4554423884307820aac3b68a17041a0502556d5d3155a006a48fcd7917ae2e645498bab162628c43659215090207747378c910ede082448f8edd11ad524e51b8d2d16fa2dfc5c2959f170e4e3ca49884680e707e403954418046510250bca3519ca28f462f8a17007227444bd94e8a9271db451b8cf516fa2dfc53f8aff090216ec8cfc17727e91fe62d586632aa216a40af83dd01061c842d18ce9233e1fe43fd86bf0d8a075430b519faba6083439094cb039620241b6c61701de0db2674ca3519ca28f462f8a371a5a33d46bc8a3b142e00e451489d112f6290c24086cb242a3dbc33793ab21820aa49ad4aad8f6a532a3a1c8a300090a162ce82848513211c421876d09ca19ac33682891efa0f2c5b88afb14f62afca74428994fe0a22272cb851efa2dba144cb6515862bfc6748b86850b15d41428aad01ae208451a8a371a5a16a427282890b56524a272c5a901ae0c142d58743263a0a2614484e48e870844770820b0e850a16142857501ae20847e88a350b56198c2d488a32926467cae987fb0f6a1b140e8801aa927289c4f58a17061a1b2c4a0420b84160a241614fd184220c1403e8081070a228ca09945b19460d32142c57501ae1c84316828527e6390c7e853e1809e13527e8c5a90c5a0c147e881d10d760fbca7e93e10f661ed400d4fd1860a18b4451884707823f421f7c1d10d760fbca7e545b8722076422a53e193d63df451342859c86035c39093f304220c1477093e105860a14ae9939f00394fce5d18e2517694f8610883051dc20b0c14485ab0e854e7e45181d100091d0e0218047070a09922bac66301ae1c842ba874f20f216740ad8821146e35e469693890e9e210c422862d07821d0a9c4cbe917462ed49aec48121814c5e0ad95510e863ca60c386c49cbb141c99145758b3a15d2674d06f29d115d606b872119d2208451b8cf51cba33a44108a3d18be28d467285a90d96590c2ba8f29262d4c7651d863114614c5e3a3874b0f1618a443183f7077d3ca614985a30b5652fc5218a2714764f84518457581ae1c846748821146e33d42ba85a90b56168c79482932b6143b603f94929e533ca4283874a9e534e7c0414575860a16a42ba8e5d97362eb4ac48c508aeb0a2c04086cb0ae933a60af80d707ba39744108f29010616a42d5815b19d2285a794c28b185a16ac2728a169cbb057c1ee80d70e421b2c1318e5d010616a42d5815b0b46208451b8a3d146a35e467a8d2d18be33946e7964319d2289c4e88a331476290c23992151ede35549ad4ce9852656dc67487469cbb1b2c1ee828b060a30b42bad3f90aea3102356c61f2ab115d616193a703f2082c7828a2884c7057c13183dd8b224fca131c57504c2098c98e421587ba0c1410a4575a62e0854041815b0b5216ac1de8293008a011c68642158516084416140d79c36)))) (q (q (ReplayFast.packedGroup 6 0xc4c4534897912e3bba640c7211cda2e92556c5ab0b5228b41499033077a06cc0ad9079155930c64018f291b852b960dd919c95171b2c7f4832f13fa252c85a8cb9276a3aec18a847b1cc928be18087b5259124761b8808102ca1584a7e82bf26290fbeaa883090c9241e41058743123a16a41f78046935315aca474989803a33f248fce6901be320451b491d870a08441324915a95a3c445e148c1960e1204456480b91924f823d1c3251bf101d670d80748db70de42f7c78315ca2b522a3cb81061a2daa29acb85061a2dba0e5cb950cce2e6206bc0b1015a1ac203ac0750396035c3d18bfa81af035c39080750396168c6188e410a6a2c5c56d8a9717362f8c3ac88211de628dc51a8d791a5a339475b84931fda3a740bd96310642250229ac5470a6a127c805882101f628f451a8c5f19ca36fc432821b0a9f0fdc53a4535977e2a2c58585348a8f2a0c5818b9d0a6b1e7c43085472a61124e3b78ef3085b0a9c42241cb8b3a072a1eecd791a5a3adc50e428581f6086c53a4263816202ac585849f09a5072e397807501ae1c841318aa315ce2c8c5f38ba117f62ecc3658fd503962ddc10a89cb050a2e8210ac4810d9635e46968c912c5e11cc7ab81ff1d06234c4d384fb12fa0c4445784991229072e5fd8bb30e422e8410a81cb1396296472d886517860fdc48e825f1c4e2f747ee8119271e2c943a795d283972ecc3658b8d0e422e847ea84811af233d46968c912c5e1b941d481f90e9e0f7452d832f1cb62f0c0e58bdd0c62211c2dd83c101a252220e5c6751fa2072a1eecb2315ce2a8c43283f7101624745ee421597f61c845d0821513960a1672d91e6842b08541cc83190e422e84365848116462a8c6bc8d2d2c5e1b943a7828514b6297c19789e91cb62f0c1ee8bdd0c62211c355817327e90f7633a83dc850b2184432878b07ee55a429a42638e5e01d406b87210fb6124c14282630e5e0a14365842d171e2de42a2c30d183910b6365872f085a3f542a28acb160e2a1c5bf8b6910420c341e38a37146a34b46c28965242a33947be83a910ca4824896893902f205bc19b81ff075d15163658fd509023c14410802d146e28f451a8d7919ea34b490a89a118be339473788ad2c8621943b786db26722d92216ca83158e2c0c5be8b9316ce208451b8a351a5a485467283a91eae4802142cb17152e2e6c5d68be916e2208451b8a3d146a33d469689a119ca11cc7ab886110ca0b6423e8e8311821eb42a785452741098e39787210fb61b2c1318aa7164e2e8c5da828516f2120478282070bde4fca131c6cb0e421f6c2168821146e28f451a8a3f1ad235e462f8ce513d2373c7b796431baa51141318c4119ca48546968cf50d96120478286db2b9e2dba131c263172510b64008821146a339421646db928215b619285b689271cbc03a80d70e421f6c249856d15d62c9c5f48ba3176a0a145c786cb1faa3c1441082a9146a28fc67289e910ca0fdc904891d13522f7c8ba87708adb124c03a80d70e421b6c58b8adb152e2e6c5d68b87104228dc51a8a3f1a5a33944f483a910c221941fb82d907f62474ac48bd70ada211a48ec80112391b6e249831900ea1b2c36d8fd5123e208451b8a3d146a28fc6b48d791a5a485462f8ce513d2373cb218865288a26245d58b7f143b0ea4405498990ca48546968d790d9639bc3b795cf26a1247e03a891f01ad1b6e365831900ea035c39086db123f20046f7886507ee247618483851146504c22648018b22262236dcb9316062b1c5418821173228dc51a8a3f1ad2487c6968ce513d2573a2f7cedd0a4a2842249c0d7042a01d44108a3519ca2184432878b07ee43b48f24263abde49dc5cc407581ae1c8403a8ba104c6124c93145758fa2301c239449397ce2fbc3cf8bfb0eb22c8c5738481271e27fc6e98ebd22ca15340d389ed116a324c16a8eba84c7167413142898c6a1db4421426380ea2fec5f386cb01ae1c845d08bb30902098c1448b77092611cc3b78fa889272e3418686cb24fa2e3418683c709021b2c423863909264444374449396463d5c5518e83126e240c18683c709021cbc3658ae7092607fc4de894b12ce0ebc0d091dd02a10a2603a8263171a2ecc5fd80d70e422e845f38b2315ce2a8c33185ef17ba0a2403a80d715462b9c5918be70e422e845fd8bb304c62e342f78bdd0cc615d40e5d441039517be24086cb243e18c49c7876f23823fd42f741cb82be55440e5457580ea583c7e880d684c701d45d98bfb01ae1c845d08be716462b9c551866304c62ddc36d8bdd0aea0a2640088030eee0a2483c45758aea0f7236dc4810d9619ac336921f0c623fd42398f571d06236c3d5947b13f6296479e43dd8b52057c1ee9551010616ac0ad8a2f2b6e0a4c55681ad2b321d1a2bac5a901ae0c141eb857484c701d45d98bfb01ae1c845d08be70cc60854131874f1002200c83c938f262e2f72131c0d700ea098a10ac777042917be335866d22aa202c74195cb10c515d614593a7041628ba0e5c3dd0106072caf1449389021b2c7ab81ff1d06269c4a08311114e12647cb88e084c7098cb0740758b3a01d21d4c76f25c10db61088140850b380c9c44075850a035c3908493104228dc51e8a350aea390411f87db146e28f42f78d7919ea34b44d0836d1c8228dc6bc85ef2c5e28d46728a3d18be) (ReplayFast.packedGroup 6 0x120c33690349e6f0e4402a8647113607643058e0f2bae19dc33d9481156d3ca615e82b904c93ac63658ef29d5320843ca8a37147a35e45118c5f0fca15ac04bc6cb0f2a3cdc04b4e6b98262162674c5610fad32a613980750e4e0e141f58345041a16a42d58e7e95c3168c79e4a8d8f3a32a24e9c64d1cd630fa249c58d239d0a169e893ce84e701d43939511050a2fac5fc8bff0d9609cc5f0849316f645fc196c7630c622084a418a3719ea34b42da832d1095124e5fc8bff0ec62fac3659511070a2084a418a3703f234b4754427380ea54444108075050a2fe45ff876317d61b2c51b8d791abe09cc31e8b7a84e70a145ff8beb00ea2fe451b8d791abe09cc35087630d962bbc5558b2b063234b44228843054e05ec2908493252d18f669694d51089124e696884510860a9c31d931319d23a0a142c0752a22208403a87270e4a130ca88863d0b46124c4e98a3519ca28f462f8be9297e2f143ca8daf117e0a1443349d3800e16745464493963e2a7c5718bf717ca2f6ca5d8bc10d96208451b8a3d146a28fc6b48d2d242a317c67289e91fae124cb1e8f6f2c7525de19286e8905f001c5ed463d80ea544439287271e5218f42d1882f10422dc45f48be50ec62a5c58b86a1146e28d46968ce51b52210c4228473016e21848c78865078205ec5c3878b0f3a1e6c1fb901713a62cfc4bb85af252e144c75849d38722076430580550292051c2d49496905f01d4a88882100ea1c9c79487252a222fa45f287630c7a168c5de8a37146a34b46728da910862114430886502f61e743cd882f167e16744bbcbbd152e2b6c58b89770ba2068c07e8e2118164814249482f870a076430580551cc118f65f48be50d42130c11f85a310422ef4338866f0ec62a5c56d8b17146e28f451a8d2d14463394421884502f620bc3ce88db1286274c7cb85af0c7a01b45704f97977a19bc58b8adb0ce22a5c3b18a3d144628d46728a371a5a210c422882f0f3a236c4da8cf5175a25dc9ad857b277920be0bd87e70fca218c15188570a3a20ba794c0752a221c9c7948f9710422fdc3ca8a3d146a317c6728da91b5e219c2d182810ba20a161fb82849f2f01d4a888f97104108a611494649f2f01d47948bf70f2a2c9c57586cb0e4e08fc51b8a3d146a317c6728dc51b5e15342d182810ce21cfa4ecc9d90c813cf62d485ab28151cfe431897d05aa079c39f4f298b3a01d4a888f29104228dc51e8a3518be33946d48f6f10ca37542d1800715c62a7c58f86cb050217442e6897d03460314b154f2980ea5444410807507de001c58f86a12a2228dc51e8a3519ea34b490a8c5f19ca3dbc7948a3519ca28dc69686cb10c6124cb1f4f29800e2b8c54f8b1f0d961ea42d1828109264d6a701c29303ed33f631a8842951b2f945f48bad2b124a8233ac185030e0d1a1f7cbb1000e2ed2140cbc1000e2f1203ace1b00ea2ff45ff82810e422e941f78be1104228dc67a917f0c6231421f7c07505021c845d283ef0cc62ff45f586752ba126a607d8dc6850301d45ff83ef17fa1cac5b1828117222a342ce8be117222ff44d48bb6951b19d433b867b1146164ca2583011c0633f42ce8bc717d62bbc5558b2b176e2a344134cfd86d22d240ec840b2afd2a363658a37147a28d451f8d791a5a25f462f8da91ba258bc860831511c611ec42483cb15190a0603a8b6317fe33f45f0859d07320fbc03a8beb17fa2edc3188f2916f60d941404f298c4e0f54a2b4cfd80ea1cac5ff83ef17fa19dc33d88a30b26512c7018b6317d633f45bd836519c23d1a701c3010e9e42f43da94fc99fb19dc33d944b080a0f541b891e887df386c1f74aad9132216c22a81d31b850fbe2ce8075155a2e445ff8bfd176e0fbc5f089a98c6233f21f7c3ef00ea2edc5568b9117fe2fac3658bfd1c061c845d284811e522dec1868f3d2b5a2f1c4d495c89e7b2e445bd830d078e2edc97e8b489e5301d45ff8aad17220fbc70187211e7a504c2c88f289e7b0e141848721114601d49cf844d0816512c2c58f298b465722736c0831cd70844a6e4e0391462edc5f586cb17fa2bbc5558b2b0e562d8caeb859303b21afc5a485f106d22f1c4138a37147a28d451f8d7919ea25f462f8da92c5e374418988e3294216d423d80dd1ba7320474148e38d9625f418983151af258bc31d8e83134e33a44538ebd11c50fbe03a8aad17222ffc5fe862d07de488c5bd43ef8c5a01d45568b9117fe2ff41f78cfd904228dc696884717c22edc5fe8821146e34b48aa8beb0d9635e4b178aab16560f247418843146a2bbc87193ab08f632041899284990351d445343ef80ea2edc5f586cb11461914aa89413060e320439083850422516c5d2834d00b2120406883ef2a093206aa883070c8a504c451862d00ea2edc5f586cb17fa1cac5b185931d72076435c8b4900ae0da44138a37147a35e467a8c5f1e6e13ac24a86f506e21e2ca7e85b501a24f92556c07517d61b2c67e8aad190245fa556c5ab155a16a49fc8a2d0eea3972640cbff17fa42f464094c285032ff44108a371a5a3fb43658d792c5e28f462f8d41146a2dec5778aab165611cca3d8ba50e422d8ca63820508f62a941404cfd8b3a0f5418c839900ea2ffc5f586cb17fa2aac5958bb7155a42f45f98df31af234b4b1786e71fda3a74153863b262533a623d897d062a)) (q (ReplayFast.packedGroup 6 0x15ec0f789b48a531674294473f8d961cfa271c0750e4e1c9426182731952082c3a7823f182605a42718831104225c63ca8a37147a116c6bc8a2318be373c64790c113461f9c9548daf03fe081c1648c26906301d4393823f04e632a404b820b0e9e304c0b484e30d962d0c7348a371af243042ce874f16863bcc1038e69146e36141b38ae3153e2c7c6098169107e2ec4512848318520e6446b873312e20f4a22dc795146e28f46bc8a2318be373c64790c113461f946e282070a36116a2a1c483185201bc4ec922e89c71b2c5ba921b15f629ec54c8b6f10423bcc51b8a3d1af2288c62f87e7232236bc1508da127b1116e2a092f8859f558422d8529059e2eac59b8acb160e2a1c5d78c411cd20d9c5bf8a37147a46cc73d8ced2412361451192a91d2230d222dd56116ea2bec5b78b7316d2208451b8a3d146a35e446e88311446317c6728ea31c3a1f9c6e28af924764b8c98c885713062aa2105c097195209cc03a815f04163904ab084e314622b6c54b8be516e22cfc5f183670ea2208c8d98f6d1de2360451b851b0a8607fc46e8e1d12fa4c6422d831121dd28c6ab094ff0e7e289c2ce88212ac228dc51e88dd144628c43a88e1d0fca13d42b5853b29bd28c651e8c5f1b5e590cab08a23146e35e46e78a3519ca361467a8b4117b22ebc1b382cf01be29f4ab089a3231e57d497186a30cda0b54ac8920a944f55845a1852906ce166ca5d8d808a5355842948bb08e7f2dd45b987511de620840fc8a37147a237462f85a90b5632246d78a2704e231ea271c0750416390404b8ca904e61c9c316864b0c9a30fc3238a312ac208fc2718a250e7e0b3c59b8baf16fe0d9ca73473f95f62afc4108a37147a28d462f8ce51b8a1cfc6d744e3aac20f942718c410a520b3e4108a37147a28d46bc8cf511ba288c62f8ce51b9e268cb218dc51b5e395c5a08751188e322481b923b245e368423d82cf268d14a658f8a9f15c62d0c5f683671cd228f46c08c5f2999138e5ba8b731042132c51b81f911ba0c0c271420b82be025c654827300ea1c941058b71148614a4a6f4a8d86ce0c3483588b31d224b8c97e8f2d054e43d2521cb3f0c5a192c72b8bac8417057c03a87250416290c294c5070a52473a521c2730416537a39fc73f1e7d28965ba8b4317160d9c4f8c30d1809082e3658097195209cc03a8727047e18b4325864d187e191c14c85a3104228dc51e8a351af2288c62f8ce51b9e590c68889f10f2a36bc6e289a31486082c4308d8519ea153439f8a2517762ce45c0866d01be0d9c45991a123c1289673986671679082e1458c2d04151cfe2a68b6f0cda1cfa105c303041631045468a251cae289a673cb6506ce2cca546c28b274d27c65ba8b431cae2ec204bc27300ea1c94393805507223cdc04b8be717ea2a345f7960f0ea22be47db844714b6086c1788fe913e20992546c09717ce01d45fa87950d9632a45bb87270e4a09cc79b85a3295a2a343bc8c13014e57cc5c64a8d80ea1c9c39282731e6e52b45f38bf50f2a029c5c68ead0d5b1ab461f40a7a20644d204bc0750e4e1c941398f37012e029c518c5a3297a52ba2a7c82107ee339a271c2c304e23222053cf3717ae2f9456d8b170722047426180a709ce181427185f910422eb4a5e8bbd146e28d451f8cf519ca36a44f485d10a9e03ec5188c1303a641240688df908f64b8ca818861260e068c5464a31a39e537a053cf3717ae0e4402a85a3297a2ef44108a35147e36a44f480a702be304c0e98e60814f174407d85cd028e12540df80a68a9f2a5c316864b187e2eb414c8ea8812f025c78e879500ea1c9c39282731e6e0e4402a85a3104228f451a8a2318be33946d48daf04363e5c3a88bd9177e199c811886701f6153a04bcf1d00ea1c9c39282731e6e0e4402a8ca9012e139c30284e30bf2208451e8a2318be36bc10d8f970e9e28c4688864d239d28c63ca8821146a339451e8c5f1b5e086c51b8d791b9e28fc4f48da90d9628c442c4f978f2a40b47584a4397563b4c5d34a31872204743168c3f05321dec181820b04ca29146168a4314623b4c5d54a3199ea3aa45184a439486540c1fb810b06b93aa633390230b6a1aac0b88e96946328c45b793a722062e1204bc0750e4a09cc7cb8f1d00ea1c9c3928055012e1d3c7544097812e216413940979e3a01d4393872504e63cdc1c880551952193461f877b0606208451b8a3d1af2317c6d78097043642542cb82650ab629143a44f1d80ea1c9c392827319523c745f68f37104228d467290370b4652ea78ecf1d1f2f3444038864d0a0e057c29d85298b0214a278ecb750d963cdc78e8f970bf22084a5d8bc1146e28f447f910318be03ec5c590c9043651b27cbcf1d1e6e2f6c1c880551f2e304c0e9814701f6208451a8da91f513e5e0af88590d96193461f8303104228f462f90c90dea086c24a826509d6291484a85970ab61d2278ecf3717b62dd45718a9f163e1b2c26187a90f563c7430285f910422ec4a5d8bc1146e28d4ab88d7919ea36a4879902310b21d3c6098ef3218205a41038c29186a04046054f1d8f561ea479b8bdb072201547cb88591826074c0a380fb104228d46d490231e3a2f027cbcae3163e130c316864b1762208451b8a35147e33d46d489e91f2e03ec7d4d023237d3e5e0a2814701a206fc2dd86ab0d62) (q (ReplayFast.packedGroup 6 0x3cf278ec119156d3c1e44190e49d531484b254e978d962dc2742c375023539ee05180a10fa5398644785109ba70dc41ab4dcfab1e2daa654ca4300e931ee36990ba985b553caa4957a90db5424722442f885e384403a442f80ea223c217425faade043c12f42c7858e0bda217c0970e4e01d4217878b10da208451e8c5f18f630b45f44c7b812e167403a842f104228f462f8a371a5a21b43c58727185a30ea613c019003644a2550c2a7262510be5508075184e025c550842e98772f94ade8dde885f1c9c03a842f10f530b67e490c8984f21ec3efc4110fbd2b46181844a885f10442098433085e007400c8c6d164a006c02180250d96545ca414aa1812e1c9c03a840f06f21e0ca914a8da9562fda521c40f10f528c63df841110f128962109254846b0d7c59282352a291cf695783c727ad025e04b80750e7a4df45188e948e7b103c03a454ba0f2574a273c7bf10e9124e210841f2bd6495204bc075111a139c70d8075012e10242ce8821147e27a451b88dd1a5a35e42d184931c821cf451286630d1a1a3ca22854b14623d12512c88d1c211cf64108a3f13d228d46d48a3d18be268451b8cf51af2223472087db17c62c6c54d8baf177e2fc45ec89d92b521cf4b1785b509021c8465c8b5b1ba2384433186ab27361aa204bce1b0b3a01d44468821146e28d42d184931c82290c04b8b8f12820c345bc8e111aea4d8caf5868f0f7e2ada04bc821146e34b45128a351b5228f462f8d79147e22343ac93a31d7a3fb474e91d52b3e14841e082a707960f1c04b8b0716d201bc4c78a8d0e56130c242916d22bd2a364468309070a103c2264a439a5a33d46bc8b1b15be2a6c5d78bf117b22764ad48b892c5e210c23d9155250a1dbc1898dd294631efc9b14a27a20628da131cb1704c62c0a512cba717764f7c5e2473d97c62f645d78b9d177e2b4424f848127421a8ca69454b9fda3af474e8759274600bc29083c102f60a9c1db8e8304e2269c39c854b0e792766a078bf092e31fe45b348e3975a2e9c7cf8b92906357ac439937d0f7e1f7e2108f448e7f16c4374454383ae1b12294c41b202e0272273c6791c21124e1398074859f104c347887884e71ec49b14097a49e5624318959f1626238a03ac07500e22fac393823f012e2f84139917f17f22fcc3c6875117fa2bbc5558b2b104228dc51e84cb1af233d45118c5f08b6546c3f381fb08f60a8417b81df12862514453891b22de48bc104427380e22fac5fe8aef165609cc6548b7b059e1d3c609816922fe1b2c4108a371af24d94356445b98be288c3cc90c905921f9a167c59d00e232a45bd8bfd04e62edc1678b4901be0d9c2498ead08b5124e5bd8b49176e18b472b42cf9952025c0388bfd04e601d4392872721ca0b3c1c8805502be537c42c807f239e11042738f3a88b73c1c3ef42cf97f22fac61f829917c22edc4108a3719ea2dec316922f023a28fc4f48a351b5228f462f8d790d962bbc5558b2b0b6616d423d80e10b462f1c65c83c521e61ab461a8e830cd20b3c4538c0b044243221e2ce970ba10b3e3cc87dd2556302a0f7c0d91851025e0388beb00ea2fe45fe8aef15562cac139883f0e4a1c9c35086471e6e226c49a8b490b462dec5e38367104628dc51e8a35147e33d46c28a2318be36a46b7859d176e037c7398aa114fa025c5f987510f1a3d340fd82cf0fce05ec16487331ced025e350883f012e1d3c6098169059d04a61e182a118e9025e44d864702be124ca29407180ea1c9c11f8ca9012e07bc5f38bf516ee2d140388bef08b6167403a81ef17ea01c45f7875117ce1e546548b770e4e08fc5d98129078a3edc81b84470906296c52c8a5d05923fa446e8a230fa238743f282f70a7e138e98c82c7935e251a094c2731136025c0f78b4519522ddc5d980df0c8e01d45fa807117de1d445f387950d962b9c39286632c0a575c0df85a31786399c2418129140e288452d8e1d19121f9c3f2886326320b1c294412997ce1b2c7f488fb13fa252c6479567063a172c094445ba4c62f743a88b231546583c7db9037088e296c1648fe91fe61f4417b91991289082e4a58a0680e307bc5f3807517ea025c5a28ca916ee09cc1058bdd09c6304c03892630e9e1e54365845b0a862e32356c6cb0d59150e18680a72206250450f89bd0fca1a8c73944e3841607bc5f3807517ea1e543658ca916ee09cc2a18ead09c51ab66478c290dc9150e0f7820b17ce01d45fa87950d9632a45bb82730d5a138e5c685a3295a029a105ca9904e507be04b8ca900ea082c3a781ef15b62f945b88b3f06ce208c51b8a3d146a35e446e8a2319ca138c720956117c61b947b687e71c3a3bf4431851b19aa215c98c852993062982271cca903de2dc404b8b3f06ce208c51a8ce5146e361403a827304162a64afc8bd718260d9c5f28a9715b62c5c06f8a7d151a2e1c61d845b82b6515a167c367104628dc6c28cf501be0b3c40d8e84859f208c51b8cf51af23bc437282070a8507be03a87270e4a130c654809704161d3c27195610e7e116c294859d10425584365823f147a28d44b881ef1446339403487e5059e18cc3519037175d14a6ab08a270e7d116e03a87251952025c39384c30416138cab0873f0e9e08fc3508529104207be51b8a3d08b635e45118c5f00d6323c3f387e51b8a36bc0ff82c90a82) (ReplayFast.packedGroup 6 0x8543658b910e3a2e9438f8b63176e25c444e85a30e7e3dec5bd4971885e068409082150e3a2e945db84810d962ffc38f8b6317c218c440191a916f508562ce8215176a10bc365871d17462e3c38f8f37113a168c39f8b7915020c349df4803885e068444f85a3100508562ce81a1042a3cda400c60d1afd1cfe6c383770c1a16ac2d48f4b119d0856365842f0e3a168c400872f0e3e34f439f8a7f15fe2e045a68b7f15862df424f8cb112e22d9410a899d139601ec2e98b3301f60df40ec860d028d25c61c4941319891cfe365842f0e3a168c400872f0e3e3ddc7938b4f172625c45b389ed148e253418683c7040a3df439f83369e4f1b2c38f880907562d4c5d38b3916d60c341e38d3b86c63c9a1d5c6cb0e3e127c69f848119623e5c1d58b4b061a450474743ab89021b2c03d899d133635e467a9103192636a469d8eb70dca16cc55f8afb1f3e593472d863b1082217c1d54f9796622cbc7bdc30d278134fe3658b5116d23e4459b830d078e0d8c69f8c7490130df438e871f1a7a0764306814702922024085864901f133162408347068a03440fc8cc49eef0e24a6e95c10b5616a47a5ca711e7f07c40234f37885e227c21781a102421c7c38e85a31c6a048c21785a31006068271acb8116fe2df45c2959f18dd200e1c4871d1992184c2d585a9214a12fc680850b0f66574c40185689a035124a704c07890227ca0d0c42f113e0682545cdad07ee3dec1ac41a18b3a0682418cfe313f6296475d923b04360fdc65a41a1834210bc38e883117ae2f8c5d68b9b17d21d6424089f9a7be301c85a4831834220c42178e410e3e1c745458b8f17fe2fc45d1886f13f252fc679d13d178927e65d18bb517fe45c41be8123119e07e464889ed19ca324c4fc4ca99dd2296a545c42f1062068438e85a307b927e64fc8eba87bb0f744ff8b9d174a57b479f81cb1eb927fe24089ff15162efc5ec89d918df199c7884a8b8eb21e7c7d39165149a56ec42149ffa96a340485c43dd9c822eac5d38b7f150e2c1c5658b93176e3cec3338ed31faa29641ee8a8a92cf33d465444f5949a21120d0c831085e1c7c38e85a30342167427a8bc7177a2e545e28bbf174e120475e89ed19263aec1be91c689eb390427a8b8717c62eb45cd8be909021d641be8cff1cce0c34068835906ae2dc471a892489eb39041be8967171e2ffc5f88ba310de362c24f89fb09ea440c07d8d4316f1259e1be8e4112ce2d3c5ce8ba516fa27fc186835906ae2d9cae093af1fb20f9c93449ff8eb20df44a0916113da27ec9d18f471d7607e45b3821b2b8254ca4b3c37d093e390448ed11b09eb471c81041a1906210bc38e85a30d421c7c1fb859d13fe028c29e891d0f1613d45e38b8116a62ef45ca8bc5177e2e9c3ac84811d7a3e9c4f6896714b6324c434964d1d76582410d81a119862dacae08c9b27b6046a27ac42f0e3a16744ff837d1e6e3904637842f0e3a20c42ce89ff123a1e2c79b858b01460fdc35084f517e22a9c5938bb51746362c24089fb22ca33d43ad875d195316cc65485b689eb10bc38e8e410e3e2a2c5a78b9d174a2e4c5be875909ea18b467989ed18a6280c4a08a4f0e720e844244cf38eb24e8c7a381f929ba2d9a4ffce4108161034a2493d71e8a006c00c801d255e28ec5148a2b061a12043ac8cfe923b20c4217871d0b16009c48e85a3172a2f145df8ba70eb212047d38a07177a2efc3ac8cf313fe125492b856899e72f1c3cf8bbe923b3cdc217802706fa390438e891d18df2e1c5f18bad17362fa43ac848119fe399c18680d12a862dc248ec8311e6e10bc0138e410e3a24745c78bff17e22ed45d1886f1b1627ec8818d7916f242a4648491d9e6e10bc1be802707ee390438e891d15162e745d2886314b23f8cb0e4a8b9c82358c4fd8c5f1af22974431954b090242e227ac75916fa2c0c54186bf0d8a18340eb8b3502ca2a2c27a8cf2923b10bc013858b0146390438f871d1e763cfc2408c6f0c5a1b140eb8431010653f448e874f29ae33fc7338c53149e3d2c19188449e974e745bd4c6f89024fa44f990a918dd3cfe5ce879f17493cee5d7879f176d3cde051807f0c8a14040b248318b3a10bc44288730f7e1e2caf585a310ee1c74418842129f251a46369439003228a45158a3b093e1d644ff4ca982f2275a584c59128250b3e73d82ce8ef7127c7f344e3861a3f9a217c42f171a2f9c04b80750e4e1c9411f8ca90ef639ec5848bfb0b3a2ecc271862d0c622f7444795d710ee075c79f44e397f62fbc5fa8f8b203a138a584cf8d00e91dee654842f17ce1b2c04b8727171a2fd403a87c70f9249542098f0717f61d8c2ce8e6117662f744e9830d1e6e2dda30fcc3f0c3e1dec93844e397ea2fbc3c687510fce1f945fd8b091f16146c5268a4f1fd228246af8c7b19120a8427141ef81c207ba512c4111449274e318915c885f025c3938f3b085e01d444191b910e621dc73d89d31e7f3ddc2b0816493a7220c2ce823f0c5a30fcaad83ed13a60a644108a3719ea1e2c79f8f4b104228f45118a3711ba33d46bc8a351c823e5c7d48b729f2f3e5c39b87390fce1f9428a84e38a7e09e427182f69f5300bc5f18b1b15be2ebc81c8c8e9f2f1fe45ba4f4d977a1e345e04f3f805e2b0c5c58aff16fe2e245b2903909953cee2178f0700e93cde2d1837304be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x103471352e1880a4ff2964c09f2c054aae1ba9414a007228c801448d861a1232294c7c90a5139863428e609f4f1bbc7d34f098efe3c22954c30d2ae549de1bc94809f670d947d94f67886a3d9a893c23b224d28c64468a30a4e31454b12526986e2382a931c0a52789468e28a93188bc7178c8d1418f8582063a92bcc351d06302c3cc88a6a473296483592379f1a2ff2911c30d0c6249f47be488199722c8c5738aa303f207fc102820716be30d47418309114e3c2c2508b450df21bd42e980ff11013c2e1c88f0a8f331e6411086f6a417116c8f051ef97ea2f9c5918ae70ea21ab28f2c667206d473e05f83aea1772dfc5c28b8121762df2008c011112a473a8eec1352651473e7d287a0842b191c10a8850a38f1d4476645959032423c2ca51c189022df28d5c8a11a41342697486310cce34248aa83c4a353199c95c519fab7a2cfc7a0cf411ef9467630791eea3332274690518f8c1a45fe1cb883ca2eb3e1c6c8874aa2db0ddc538401180223e948b041ed914207b2656c6cb1959458645087a0a2772284306913aa07b206440b87770fb1294e1b18a529ff734ec5a94cf981be0f1c1868941137a291c4a68e8f016e1b8c19b46bd861209b413781f127d6085c22a82bf0d7932b691c8cac802325c4008417f9922200c7e241058cd2302a008c17f020a05fc008882f97be2f5c4178be0820b0e241c994ee802333e40bf8be9175a56f45f28763187629347f9832f148e339452889e91f4a3fec5b88b87061a00441e3895117d62c5c56d8a9720d622cc0828b3f01be257419b8c0b040e4662008cbeb152e2ef4a5e89d30b9a25740084ffb97ca3fec41c85f71fe22e6a67cc17f19f240f484a8b790d962e3c2d1913597fe52fc053503d82fe33e47d285a3207904167d28104a07b3a8481e8bb717f22dec3b186cb061a274a81ec73f207a0fbc3188ea10502001c3338b75168655ec6ce8c45149933e60bf85a319f229c40bf88090e7e3e9481e50e5857a020a538c5ab0b5229c479f8fce82ff0df40bf4cad8d96245c62984811f3e523c372878b269505fe7d28cac819303240bf80f6a1c7316c1a350a78d9612046184fa58b3a07a2777c9a109a9295624f857914a907a67d281e89c5f1d445b94d49906e04fc30948978c9a30fc00982bf10a510be08b9328842b3bbc32391b91a2231c4299959702c907a6217821503d20e0471785a3085e07a4391889721c608546a48bad17d62f5c5cd87db1c2e2254872874f1c8255847664d49885e085436587db1c2e2254872874f214e3e9c89a8b91178e35245d25135a26a1b2c8b084811d9a45945dd516196fa072c053513597262e9c5d593cb11c507a644b87db21c610bc10a87290b46444444981e8a253048c5c35111a79a43d679e8b9116f62d8c5f990ef861a392a79ec7db2616048cad08b81169a2e14637d49b1f35225e871842f042a225c391871f07022dd46378e2f9126168c79e4c6f97ca1b2c5c5830d0b462f04a5d94b7137d225e10a88971c362f9244bc5a3112d30c68a085b2912f438c10a842f112e1c745c58b7516ba1b2c186894113da3d1c3a78e16912f08542178729112231bc44b864718622142637c42f042a1ca444890e30d9654b463781230c5a2e045be8b851c5e127c33396111f7943b65bd8ba523562d8a637d52d02462e045bf8b7d18de2e12871c42f1e4e085285dc6671a1d3d2ea7d81649e4f0ddc70b8895126a14e498a82bf187d08562ce8fa5042a2eb47938b71042a2fac10a8be9170e04845f28b1715b62a5c2178763016e29347f48ff3029a1c8c5cd8481238a1b941038ff108fa16dc31d80d9246d3c9e0908215085e168c8548f4b02423c9c21750a997d230ec5268a47065e33947fdcbd717d62ef4a818e5f20453f461ac810f2add08562ce8fa51fa208527f3ca4710913f4621787230242168c7e8838111423cf27e8cfd11fce57bc9fb873f176e2f843658e06842b0484394842f185e08527bbd5091ff63ddc7f5509597ee1e545ff5035814655f2816c5390f113f467e88fe792322ed27e8c73f17f22edc7e3cff11749085610a812129dd3ea61c48fe09f4f55843c68bf2842b167410a4fa592e210ba3f1c7e30de924ae4958ea69f2f0cbc5d593c9174d08562d182149ef7525c55e4f779ff6001c1f78b9f271e2f6a79bc4811749259e2408f9f22ca27ec3b3876512cd08562178f37042a3d2e450838d1e7b200479e44f789ee210a79bc42f042a0484793cd890e513a86a7a8b909b1318249294215824210bc10a89711b1124665ef8bc50d962fdc5938aeb154e2e8c240849f0af2343c7d28a550cca19a44ce899b1af2324c64886e51f3e0aa448c4d8997be33e65fb8bff297e1e544308a5b065e27f458e8daf01f6362210ac42f02420854404897191123842404cbf9176e2f843b18631108629347f48ff306ee357c2da880383f23a8210ac121085e1cfc39181a104291cfe42e828107de001cadc8b9f29763c4210ac377000e20c45f641a1871221742d585a9291a068446781f114e106862d485ab07124294680850b10ba0a041f78007153e2c7c5ed932d2a063b4c1fb878b282232d2090c59d042a2fa421781a102421cfc5c38b71078e0c34217871d17362eb4240871f16b2048c67c8809167d1cfe217871f100622742d1873e842b167421781a10242) (ReplayFast.packedGroup 6 0x282452c8e5b173a2e949a38e4b191221a46d78b4f04e20fdc10d92dc887318243648439106d17565d393431e762ebc8f68609172617541be840b22352a0e3918832824f0c34025813d0cc6049c5e2897f1302396c6178ba2947303e438e8a38824f0c6433d86770cf2198c69f8127061a25044be8a4714b23df47ab80b708e618e43b18ae3153e2c7c9008bf8824f0c6469f80f9024d28e630485930936015c7d640f9914244ec0ec83950c1a4d5438f8d3d0292051c0858ab701f20c042058f64824f0f1c18681270e3e1c7451c8b3916a634ec5ca4a39861a26fc67c849f1669049e1e3830d0632049ca1c8b3914722e5402c86bd1ff528e63048ae1093648c43a78a3916a5049e450830d195a25044be8a4714b23df47ab80b708e618b431c874f024e2e945818a83158e4802093c8a10c12164c8ff8127246134fe9a18bb5176e0fbc18088a1184234fc0ec839528fd34fe02c8d3f0e3e1af61c986bd093530864508a6e94730d8451c4ae1913a1c742c98e00827b012c09e87df0d962ef45d68bd7170e198c18c958917d2111c894919f22863df48208a4d17363fcc1978d4b098a1732223c68d0d1e22242238c6c95170e4c570481d913e0e4c18490910d3a06ec82f47dfa79a3902223c41110ea1f2472041e9902e3b3c408413d8096198c09e8adb17ae2eb454b8bbd170e0c340f48beb2206252c4bf89e314b2293468591a7088e56241568be8888f4f3470d8be31db62f920f4c68d0d1e31b4444841110ea1f245f1934b17ca2eb45c3881d061a1fe472589ed16b227748278b9a827b012c3318e35027a07a45c08bc724722f020f4c13d1c6a198c22381e917161f7c471889521cd238e7508b8e8fbf2e2c5c8831916661f7c9e6889521764c7479e47df970a567c54541e9888e04f471a866306320c343ef81e9279a252c4be8a5b1396396c331812315f241045d247df861a0c643ef8e17112a1d3c48b8c53267244447a38b5c83d3198c18c8123208207a23efc7df24462f6c91c8be08fbf425489a4447827a38d43318b7f17622eac5db879510c2296c52c8f971a5a2e4c22388e30fbe1a72223cbb717621e544308a5b13fa3fa418c93cd1c2e2ebc3a795470dce36bc2238723072642da471cbb5078e02dca9d874f27011f7e0dd81b90632551c1c08358827b1a3c3468e350cc6238c09e8b8117162e149eb87df072a3f843078d0f16f91f7e444841110ea1f2418c8b330fbe30848dc81da8fbf2e245c7959f0ea63964739413d9c6a1a3434788e31112198c186881d072a04f4a1c841110ea0b8422981bf0fbe385c7f0874f0c1e36765ca848119fd1f7e5dd8bc52b76367209ec39511121f7c8ec8fe10c1e4c44394813d2032262209ec3951fc2385c3a788890632104461082fd10ea04f477c826503f21fe44f68c8ea033343c9a347df861a22243ef8bdb17be26241e38411128221d452387c92bbd1f7e1ca888924461f7c7f088750c1e1e2c7de849f17452076444868f0d1a198c18c881d279a46e48678c210fa63a32610c889082221d4170845308a20e4c1f682192a3920761868889103a2eec5e295bb28722ce41e3841101be3df46ce8875149a06fc17089512232114a40ec30d111220743ef88751df225f44e585d106fa406240ec30d078e25f440e89cb12ae174407d9223167a26240ce8dc716ad238e4448b7f26860c3420888750f163be417087c924fa385c8dc874f262a076c1ca91d91fc2183c09e88e30e5209944fd81f918414c56229845106c20e4c1e08a3916a149f61868bab176a0f1c93e953a9c6b386c331935117022dfc5c2959f262a2e445458b3326aa38d2545ce73137a33946d4837d15154c56346868f26964f5a0f4c30d03d24c545d15355872a183c918535186324d44626c89f18994d46346868f26960df4207956ea69710449a55343803200749a1534b910a139a873cb9121ce42ea820c60f00aa1c8c86d869d037206bc82053478032007400d8a28a6232e7c2408e5b1e224c444e55343803628ea99cc381263a184c41b531d8e4634da988cd7926214c5624f89bea46f221499e4c4da67a048a47bd22f0d592206299859683d30c349118c4d137d012e0088be70d96012a093c4431031012e91b8011171a07a4025889b0429012e1868be717f60f1c025950d2a21012e5d98bc312fa272c48b8c5f128223dc4a689bd114632b45d0961f0b262d1406f819d1d1e39cc199833716be120c316863b06c207e444083090d8a03f413781bf0096049a249c49310ed48de0088be70d9600445d98b8d17ba2f0c5f38b231546488c5fd87f913da26f498a910313f6469491b531997fa567491cc795014d46968799317186a45bc8d2523795ce2c8c4e58a59247232e491b8c0aa62f1d9c1038c8ea46f22cc91b531597ba488c5fd8e1b17e94c1e3a99400a5ff4ba497f4fdd90ba540a12fcfdd04bd2916522821694e3168c538442f803e10ba2f3c1bb0bcd213e42790a2a4a30fa49f14fa78fb63e9a1efc3df26850ab688482ac9e03442478051ad934646b281cc02f20711af645186bca02b475480a425f8716097a522ca4524a1016e42e805a9963128c6584d0186e234028f4c0af2b893b8e20291e88067007401945e78142179a427c84f2839309e3488ee280030c6400047998dae1e62517c01d184d1ade35b8a2ea5f3)) (q (ReplayFast.packedGroup 6 0xd6407d835704360b3c67c8e41113e34243d04d3ba04634ec4e58cf521e5342638e9021093e2e745d28667166933e635982ce9437286c3d646b3903e012c20188d90eea39741be835906ae227c99e87a1199216a411e871d013a042c30942cf903e012c16790a107aa0e24359888908124e4c970844d04c250aa359c2cf0712207c02583d5068e034479390a119e6100c359916d076e3ddc826809499e70fbc4178be517d256f43b185b51b6e3a9a359c38907aa0d1c2018d430b5240cca4b42cf903e012c35982cf0d66390469f9509105e0fbc68489d319f218c44218a4d148e3fa46728cf316f60c943734d3f903e012c512c8951c2e2c5461f82bb28f11e0e3338fb68d67207c025878311121acc2948a248f074f341f78d09103e012c9e6882f0c620e64201837d1b660d5c2d488d901f6086c2898d3b16f62fac5558aef16562fe4365876320421284251878316c63d1c4f689f518a6324c6d48d0b149e17448d3922f109619a41e692568f0736cc201878315aa042c7e08b49078239cc6db884a9a7718c4333902313960cbc67a8d2d13ca296c7eb8d471d4e211ca2286ab1da636b49fa819905b239f2684c82f103e012c5f48bf717fe100c1be8db306ae03ec10d8b1d1f7636ba67cc6310b6a26f47f98ce5149a210ca978cf38cce2be2654c6310cce32a44324a39a69628e2656c833072a184a167c88908120b3c43b8c4f90ea1a3477c837d13a930f610d840323992cd64e69036950b3f8c52c4a39abd6289648a85bc937f10643c149a98d6626a483f85bc935314a400d950b0fbd0fbe1f78bac8777188c1dd45bd964a2adc2de49819f1e0a5a4b3c4a12c0d08064638e8300a2080412b492b893e42ba48ac68f112f107443b486f8c66070c355481d9af233d48d248098b56046a294c52902c630f23efc1610e7f56dc83f40b38c1e1c8c05945298f920a44294850d0e991ace28587c71916548a330cc4f094d152e330902c888f219443083f70f16405a1eec389114247b4a2483ab86ae1acc542956e80ef004433c8b7b16d22dac5b88afb14f619dc33d86630d4201dc5ba921b000e259c6178b6680ef3a5c5b58b711142386c07c8a3916f22d9c89e879f07561e82025c07717ce1b2c03b83dd17fa2e340258b772b3a2ecc5f38371088e2fec70d83eb24d22fd41a280d10f2a07e44308a5b1fd23fcc273cc8f09273abc2da4447978632c45ee8ae716462a8c3188007122a4cb4430906b10ca1eac46d89b5088e278c71c921f0af9111e67a8d2d21e628721eec07700962ddc5e18b8d17662f9c365840f1aea0dc40d0835701f6086c81083dd11060cf41f5889706890f765fa86cb17ba2c8c5518bfb0c621d8c1ee8843062a0c4c5268a4f065e116c2e886691ced068644681a12bd63a5451284e687bb2fec5ee916317e90686446849280ef012c008866300ee206c3ef81a107ba2f5c5d68bbd2b122fa42238beb250a272c52c90231cbe21921eec04b0d9601da0d0ce9700ef00440d08b711e4e01dc8548f2717d22eb41c4889f0f42332438e8b9b0c2633142409251214a0f04ae3869d0a962f8a0d0c81d1e4e26041ee80110cc606845ef8bff212a218452d832f13fa2c7407d8e87193506864378f270022198c41788090e7e26a482081a115f2542449549a9871229c2437cf2707df0fbc5db43dd913e260479380110cc626a434e87a119921c7430992510a960f745ff8ba310de33ca4d4c01103764f524c0c01100ef1a3434788890712103c65a80772add2076008866316ca2dac5b7881d16ea26045bd87951f3221845b38a5b14b2297c69689e913524f3444a931d21e926a61978ff316d22de4684863125712606008868d0d1e22249b788751df2473240ec98102461c7c40e49818d1a1a3c9a592ae92ff0e3482947cfa596545235bccf51a5a3b8487140719ea63caa025c04b024e2ecc5f38b8d0d6e1b2c33c8bfd00e20c345e18be715ce2c8c3319103129625044fd8a59140e29344f687cf1c362fd43ca8dc52c7a21a425092091306247454c8bee923b387475184f88f9f19e45fe867b0cee49543318bfb0f9e48e45fa47cf878e440c4e58e5b174229644fd8ae716462a8c45183010b26409440c878b0f6a1d3c4348bef10921ce431c863b04ee58f489646b7824e2f9c365812717ba2e345d98be700961f3c35b8e1b26322fd235bc6b717b91f3e1868bc30cc63a5435b88831c362fd41628be715ce2c8c551897f128226fc685898113da128c8d385d1234a302c08091ef1f022fba35bd22317f504f61bf9466824f012c09e81270d6e1b2c5c346b78cf219dc33d86630fbe1b2c5de8c6d17d62fa41e386b717ca05349258a4d065e26a42e846b798da2284180837d0816390435b8452887318241c0883c824f012c09e86790cee19ec3318127175a2e1c186894113da22843e78be90c8e4f3470b8e1b25ee2f8c5f28d1113ba14cc21c8b9a8f9f2eb45c3830d12fe342c18c87cf01f228e459f912f17351f3e5c383c717d60c344a08a472206296458b8a9715b62f9405b80a7108e3d5c90e88650a4a1e6c89645d58e3e45fa093c04b027a19dc33d812727ae2e046178b7d093e0df4205891c824f012c09e86790cee19ec331830d024e191c449885110aa1d3c9e68e1b1a221f3c29985d508723674988897f122e25f47d3898118be) (ReplayFast.packedGroup 6 0x320c9d2801c88cb1f2c25b87048887049c96c8f530cf2221c146cda71f2d049e7a98c6b024d08de714801a824f049c146816103761cfc11b43e597ee2e8c5ef8c430b6908de093828d03761a2c7a9904d0142028c3ea802307ca465411b43ab855e0a5a146c1271ea60a342d485ab0b460eac85590bb0d390eae33b83aa851b0a34161c403109d0a360938f5305861c6438b85a90b56168c313886b051a0ed433b81f51ff60ef2161c1271ea6110ca9a8c83058631ca221c5630ace1c12211cbb708ca2fca1d9c53729650a3600d828d077e320c1768717067712f486542ef93020efa161c2e305ce1c1a112c63b186d049e0938f5306760894388889d0f72162c2218816844b3d4c093833b12f638d4516802305860ecc3c084031cb208949fc8fc0858722840118f531f3220d441981f103ea1824247878105de108c21582c3077a554431442ef9f3207c47ce82ef2aa21662112c50104493f061db83b9050e18a60ad8629044a020a566cfc1176128ee2408205169d28b6a91833a94533fa43758325129525ee85d95228677049c7a9833b0e2222744bd80230b4620cc30484bd1dcd25ee7a990e306750f8614587770e8d0cee0938f5307c225ec01185a3114234e45168717097a0f9400d833b25c228e451443e58046007c05084070faa0f92516d02b1066182425e4a2983e207cc3879053076d28369d190a892f70f8482647df973e1e3c5ce43e19ea60f84a8387df20410f860938e3507323d4c85787190e2e16a42d58acd004a28cc4bd89d1145a28ec5068a290f161d8c2408ff10c7618e41f083f710c6296c52c8a5d1fd234b45119185108a48fc98950e38e22417a093c403024d42ee28587c3191542de24086cd1ccd42be7a9905f8b5216ac1dd4c839f6e2ca46418706a0a70bb43ea4127824e3d4c635c7110c43227c3d043bb808e012438541278b463d4c42781270c420eeca9190531f321c6438b8ffb18d5414e0118e1f109e411c11693f90a623fec820c4b327b93fee7fd951e8c43049c7a9884f0b56410482980230c421c6438b951f097a3fec1f283b705ce1f52310c6211ea5414e820904d9ea616ac2d4886aa083049c7a9884f0b561f7c2a5904d0ae61c5c82041279ea616ac09390530b5221ac26c862b02b642bc259905ea15f42bc3c0951f091e166438c8ffb208e0edc14380830a76156c2ab870e9ff73faca8483c107aa3424523956319ca3fec2408ba717562ec476d8bae9ff72e545cc8b9f1db62e722cccf99208e4fe429d855b0aae1c1226cc5610aba3bb2093d0af0b563d4c2d48ffb10d61e040938717205608dc38187d505c2547417383dd076e18a41ea93f907ae136410c839304d9049e8578ffb0f0216a42d58599097a049a80cd0b7175d3fee85785ab1ea61f7c81085a91ea654540248acd1ff6406285bcbd9177e41745f84ffbaa823fea857c89516290eee84383bb0a9542a68e28b9ca0ff2edc5d28b7b16c6294c5a4505f84723bb480883570ac25252829c5ab0f8616a480b809e8c4308dc31093450fa941362d587df0ae6007400d80492031410600e8ffaa0571c2c38282eb0fa9049e7a9886b091e0f943ea83dd024e54740ad8629076e14ec8725021a02e1f1400d5019a8be528a7fdc4bd29461f1400d9343268e26247a280251fc318c47f84fc18f1e2eba126c24d17c1119636690ec846f1c1c11b81f508ca4fba1f2c70f294607d423243bb8c9a0f9461f864f18260a2c1dd4fbb8702404a7dbc70b1df21c127cec5610aba1c127ccc7070aca1c2a7cbc41d083616f27bbc89d0e3e463a7b2c78b1ec13d4e2d18010985f03241de4011859e30bc0084f3d85b60eda79dce5d168d2a2e5f28bed01f31b4c39c4011859e207c00882cf1516227407c83d507120d1c20183d51822113c0ec80c881f3100c54582cf1e76029405080f906fa20246d94443913a0c1caa886c5088620d279dca8b059e227435e837d100236cc1ab816b1f393abe33b867b1d5d1af644e871f0d7a463c02c4f2782d60efa767cbb517462de45b08a53168d3abe8cd9293268e4d0c52992ae9d430afc10b43dd877e049e2d5828d00ef16a404e4011824e004433b867b07ba01da471c8e3170d01de03b8b64830b061422a43ab914247b4201837d07552a2e16788a115161ca43d04a8b859e2a2c450913b0c1a49043944e8780b209ba72fc2811779397659f800716853966a9f95509c9716a4a9180452b2538d6449909a9c5f106443b4e0196e22dec9808b7893ff037c19b47898602102c4ff407d80fe01f43c44dfd95362b7c58d8c369b8b0e4c44f902a909f22544278b1485ff0bfc6dbc22f04d936769078be89a771d645b94d09908e21143ac89d88b2f13c4277852f0b2d30ee61d8be899f30e048134c4f9c5e2dd2167c5a3059d28e615e8218944b044c6fe4915808a011c1ad43bb87765562167c81f00960b3c444840910ee245462749ff88a61134359c18703b50b3e1678bbb13fe386c5e28bbd174e1acc5df8759271e34fc5ca46b38d6627fe1678bc7177a207c0258a2505011e0e8a08e72859f0b3c44f881f009628e41678e1b103e012c1cc8783175a2f5c5f58be91a760df49b4478399f2207c025840306fa0d5c10d89ff17562ebc3c18bb693ff0b3c67c8d3f1c3634245ef89ff173134fe44f92ac9a13207c025840306fa))) (q (q (ReplayFast.packedGroup 6 0x2a822a0c821146e34b42a093df17ed15064108a3719ea351c51e8c5f0f1a15040fd446588ca2f6a347d02b17d11a362e780770a52025c2ce8bab176a28c4344cbaf175a2c1c5438bb110421d4c3c68a37147a34b446e8a2318be3e2ca9d8c7b0fce1f944b386350c6e0a8c29f8efa8b9f01dc7c64541904228f451189a3146e33d46bc84cb0ea23a8c0ef87e704820a8417b9057128a469c48d820888cb208451a8da9147a317c51b88dd1af239045ec89dd18ed0f8e1ab8e8506bd025ea0480778d1e1a3403b801b1c52006402480970b3a3d4c22193d7164a37d45158465004a39fc91692af21de4a4a04bc68f0d1a01dc00d8e29003226242ce93431d2a025c7a285bd27ae340420792af08ce333204bc0770d1a1a3c00d8e290032025c70d8024812f01dc346868f1d2a025c636801b1c5200640248043156e2c9434494390b3a198c3ed8821146a36a472d9347081e29e4ab7872706f618542cb409780ee025a0c3c0190036391a04bce290d1e1a3400c801b164a01246fa8a2b1d2a2adc2de93d71a0229e4957929306ca0c349b94077830e01dc2ce8f53012e136c3e4823b0e0e20b4a1442e5807a33da04bc59d1ea61f24347868d0d120ba41728c831bea1d3438b91bc80ef061c29486890b3a104478383e3009601dc5e28821146e34b46e783710f9d01de0c380970a521a242ce83e300960b1433180770a82030c41045418cc6061c2ce86891e0e0f8c294804b17d22e3c4108a37146a36a42e880fb1aea2de4272c30d245101de3e493631e0e14a45eb8a9315ae2c4c5ef8b8517b6208451b8a351a5a36146d485cd0ba2128407d90ed1aea371c03b8fc309ca2dbc5ab8769108218ec1b29260818718c451b8a35147e35a467a8da913d23f5c2da85cd0ba2493c35486ab0a8244d204bc1870a521a242ce83e300963c1c1628663150e2c1c5658bab174e2eb45da8b7f012e2ec44108a37146a35a469689651b523f5c97989030b9a128c46d85d101f6030c0d18d7519862da204bc59d030e14a47838bb507c62eac344804b08221f24331888d0602025c40888170e9e15ac88d43e38b3a061c78384110d121f2429482c50cc63fec1f18ae716462f745e18bb317ea2fec318823b257e125472c8a4d14a23fcc19789e90b6a173c35486ab017a065c08f857119ed396687b955287c73fec2ce81871e0e1a241f1891d978256ec9508bc487c7061c3e48663227a208203bc0bb00ed0f760cb8cf6858f185402b8f30830f16740c38f531112491a0c3c4110d12198c2ce83dd030e2f9c02583e3034208d65f78bfb17662f0c5ee8bf5273234b488c418787ba1a242088663046a2eec1638e1b0f7e22341808097178a418440888170e9e061c2b583611cb22092163c59d0d1208d45d38bbf17760f745de82c517823d344108a37147a35e446e8a2318be07eca4e875109962ac423d87e701f2090414e8571058e24720c3c44d08a64fe4a0982c1030e0fd288dc8211cb328dc51f8d2d13d2211435783c122a508d63318821146a36a42e880fb08221a3c346823487c7220c20883db07c621521eec59d0d123fec92483dd1786390e5df8bc11c86446a1eec59d24923fec347868d0cc60f7472c8bef17ea2f74a4c8bfb0ea618c44218a4d14a23fa47f9832f13d216d479590bb0d521aac2b88171228248947db514388f62a549d1514197422c8c5738aa30dde1c6c5af93a308f6080c54a8e83017a264425385ce87bb49241ee859d1ff61044162866317662eac5d78bb116fe2ed48a08821098616745838a870cc628dc51a8d691af234b46d48fd725d23e2c31a88d31316588462351418ea62eac5658b07150e2e4ca878821146e28f451f8d2d144627a49749063016e3b043f286af07822da41788791037e112c39a8387166d0f7620883dca27b28d46d485cd092a4afa89ac197023e3932815d5892055446eadd8f8b178939663318821146a36a472c5119939627ec2e881fb01f64d9a63bcc4708f63a8c5eb8c77197224745588c1b0af5444636687f89cb3174407d8e589f2f1c6c7cb46279cde2e7a30ed50f17610f8e61f861d07c50f7631383dca1eb162440950ed883e561a873c37f00aa0bfa872cafb258e2bda871cdab17d1432e3e48a42a13f0e4484f4d158382435a4c3cd15130e468a85dc5210a361aa2857c6cd17e137065d18dc1178935962bc95911aca1b2ca3b91910dea0b24741849d11b542ae7cf8bbaa153220c32d504d86ea0d62482c60112090c16182821104dd22ee2b588baa0573fb45f144d599ae1352810ce4318593fee44692469f87549c5c24ab18ea22ac27e0c1cd1f853e765f7875917f53e5e118870c9cb3107cab54e3582d60d7a714c68d0d1e0072639cfe313f5310e3018d50986f181c9204a2d8c062a0a4c0c8890f411196388846492f71f1494d486b84660e04a2843b39ea60ecc0af484fa8662af2419c7c50e99110e09384430d1e4602221c1271ea6110c388888518f257ac232c7b727dd110e0938f5308ca16ac22144658832404411c942713aa56fc3834443824e10647a9846508861a342de9429105a4fea232c1271ea6119434685bd0f9a49ca39fc38f156518a620d93fa88873d4c38b84430b563d4c093848f2a4600744c48b2d26864d1c012878b0f8228ac2ccc6cd238d123e20d93a488cb049c7a983bb08ca) (ReplayFast.packedGroup 6 0x4341c8805501d203bc0988559292e0d4c27784ab156e320e17e8db68ab3008c5964353a92e121ca09808306060d4a084c10d0722015438d823102122adc25984f10ab636c2084c71b07220154958810d021206dc0e6809b210612bc07784f109de14bc0d0d41315a2020a086c39100aa183c3058605021a1c6c9588ccd0146320c1e083eb282615640d04ccd80aa0e44086871b046204d455b84b3199a504c6808c770699340638d8e2c999b043438d80550ab222f2118c23105fa09b20d0c109013612bc27685a90b1e0682641c135021a1c6c1c88055256204dc1a68449156e04240db809b089612bc63bc2590e1522f6259886d8b0213b22acc10d0e360e4402a92b1090e582a0d0cc77034208d64108bfa834324f45e792a117a1043608683910c1e182c09a8605026e01546418d01110633341a6804b081e112c13082fd17a624f45e881a1046a2ada0d0c821034221b451b943519ea15642b188bc9a03103c2274ccd911a0012641c10d00961814305860f07820fac8ab8c77946e34b45e9893d108d04361c881350bf21814305860f01f6043463b834d07820fac1f7882f2a22208451b8a351a5a36a49af8b1c98ef03ec307860b026a17e408681f924d231da086c1370722015418487211e160d4ca09820d03f217e409a860b0c1e03ec08580451906121c0868c76990704d4934410d80aa1c842c7810d09d931de607882f2a22208451b8a351af236a42e88b1d204652ec6af8bea965324f45e9435384da0d4c2254449814a028417e826d1652112a088c39100aa420c27884ef03a614bca09943b010504361c880550892043425884ad022201146ff8ab688930e4402a844904da4294085822f156e12ac5964449892a03ec6418449233a31da641c0fb1daa31de18483911c1630aea888e99181f397c5e34b2d808a2c06106822b04d52bd61b3831115e92a865db86891ccd28ae06081771855274e1c490d293530fac44a8852932b195c009491d88862f5248ccc290b6d240e0258b8290132e342468b768d133cdc5db45298a522eca33cc2bb058211422e7c93f04f916f63a98ea3228642d220eca1f0fdd012e02586792a190f8e00e8019003628aa03bc7692641012e025807712e10e8638c8ed4858f2ed45d8861d09ed06865da92a11761061e1d08b8a812f2e2c5c7959f2541012e2d180770b3a061c0d080970096103c81d4097830e025c207937e846b0dec7da4221a5d2583497f40978b9e06840c3859d012e01dc11a840f083a21ec3c5891d104228dc6bc8d2d147a288c62f8c3b0b7a1a3c51f89e9146a36a467a8fa512ce351c1f186890cca0b1c3188d4b22aa035c4238843079228bc2918c351d06064c60586cb2192088464042c7904228f462f8f4521c624648648495043616a497c90a5058d1a2667a8d471a5a35e45898bdf13122f6c365819325d24a84b17897d197218ec18a925687c70f8c5c245bd950e2c1c5658bab176a2dfc9a18bb122aa064c864919125d21d8c6af8da1016e46b49ec43e387c62e3a20ec88d2b150f8ead78b8a846b40ec3e08421165906860c380971351061e2ce809700ee173c0c38bdd17662fec31881a100962e3452187cb24aa303c5bb8f41214a2d120d0c1870b9e167420483e317ce06845fd8bef17862ecc5ee8bf5046a1d4c9cc845b149d0f8e03b8409012e21ec43b87cb0839061e2ce85cf00ee061c2078e1110f622343c58e7b1c860f8c344446586e22c021f1c3e304360d5c1af837b10110f8e7208821146e28f46968c5f0dee11920c3c59d0b9e025c03b8995120631dc2078e1114861f2c20e818717b62e2c2de8b7506e22a841f145bd861a274a0c3c09700ee384452187cb083a31dc48185bd0c62061c6418c0f881e16746074c838c62265481045bd812e01dc708841d081e16745ec8989181e14d629a9116883b10742de49d397da542436689d2830f00740c34c7780ee16742e78097081e384452187cb1e8a10745c78c77181e2de263bc30d18ed10762078161083a0bbc11c8ffc98ef42bc60e490380ee16742e7809717562ed45d7840f14861f2c9a1890316d2303e1b88aa1905a29c2481c59d12062dfc1868aa092071bbc1cc89032256508a550c59d220a3072481cacb160e2a1c2048c41288621ec5a88bb10f161f2c3a993430326437220ec161083a0ee2344cbab0d122ed2332c4a30cc90f8e00c8b2507c5212e2e881970d5d20b6087904c8f9f010401e85d3159d1c9e3ab82f50fcd199633285cc8d1f010401e8e99159d1a3600c801d00364f5c9579111145515062408df88a5312045d0432d981e2eaa04bc59d065a025c7a9432d865a479c03b90cb00ee167419685cf0b4628c472143a196fe2e147d18b7c865b0b1403b859d0b92173c04b832d17ce012c294841b146208d65fd8bef17662f745918ae70b922fd411a949927321d4c3328669149e22e450489b1234631ea196c07714621a3404b8077065a16742e790cb104228dc6968c3b11ba3904a84897d0a82544c42195b913b2567c3c683a1191115061628bf10a822f7a346c0771462167404b85cf176a2eac03b90cb0d110cb6196807714610cb62ce85cf012e14a4196868c88cb2f5c5f28be927322f8a196c399058a3904a848821146e33d46968d470d1e11942a08b1b2b5227645f88bed0906212c779832d25ca)) (q (ReplayFast.packedGroup 6 0x3bea012c025276650e201cc5930e4213c2012cf37122a495400e801b003200945198821146a0f8c4ef403386121c8481240258066130c42e86a1122a495400d801d003201240218b25107e208451a8ce500ea1c6c38689df0f16218433186710cde00943ea83091146164c65e8643103214dc2484025803a006c00c891524aa208451a8ce5147a288c02489d100722c943468025145e4a843f287e70a3a15ec42b8c1880eb010ca4683091146164c390826d04d240f41c282168067006c00e80190066277c03a8a37146a0f8c7a28d2d0e121c541848fc08e132adc51788451b462a2439e468d8e2a1c221f1c01d0036006473f889b1532426c3464075922a208492a40339e2e217448a8075268e31b424f9255104228f462f8e0907c62a647e0830900653f0600e801b0032010c5928fb586f209b27afc59d1ea53d361be8f3f881e0d7248ac01b003a00641be89149e6f3cc4a254d198e3e3462224c60308913c2e3048f0a9e63012c78b4f0b8e3a3ee2783c58d20953c0e44c90929df7007400d80191b5a4adca1c4ea380962f4a6b5c5f11ad53a565db863117fd3a160258b969cdb0cf44d4900f04bd397e3ab92ee9cb303742da4e47871232d468d8239109d390e5d48bd316523fc2541c8a10c122a0a633c82718ce4e8a139c04b179e09cc5e64e33961e012c59544f59c6613d2714ccf91c1f012c6794dff84721c1a6facb8f08862f4a6e7c1f1109d371e2d4905f047244ca427cabd018e213a1ddc5a90b560eec11691329b73012c5e44d6d81a232aa680c711233133ee3a7884499f342f45ff4cf397a6338e3ac8bcc995f12045d14cab97522f3485b8b9681ef03dc0c6885a99071c446574b2d97022dfc82e8b8e910308bc67d486daaee020a435cb8516fa3cac5c5469d8eca3d7a2accf5317a914be08994e489df08cc65544ab840a1d8c7194449913e35b2182c4590949090664787e71b420a8412093d884b31c6441a423181a22af2114c71910d5068640185b6827706e434b400d917226642e885cd19ee0034253413984da09ac1818216821304246d184ef03421814084822902720e4470580e907d6530412d8d0c827308a41f584ef03421814084839100aa04e418182fd010608c407483531cfe12ac09d8259081a0d72118c3911c1504e6114926909de3c2c108808307220154136822907d6068407481391e7e112411884aa84530e4411480d1060a0d1a255c487003a12ac43643058452034408483912092109c68d4229834217e4302860b0c1e04241c88229092a0c141848f03043635d42978bc30ab22ef2297c52f17662fec5ee959d0c6236e2297c52f175a15664108ce31b7d14be4108a37147a33d462f85b51b7e56f2182cc8300960fbca888c0f105e208451b8a3519ea36a42da85cd0c6252fa118c259060908a60d0852f027203a427786050c16183c084839100aa373c118826d1e1607c46ba83410452229475c452f82120e448248d1b084e0d1a277c109072203bc0e99048860b10347e042319b9e0bc41848c8300960fbca88882f104233cc51b8a3d1bf233d451184710b6a13b49fb86310ad642543f6422987220154182808307220154184858f1e0613b42438046834304241c88055028a383c0d0909f01a203cc07481cd1102156434e8229165a33e4118852f059e3334277423199f21a74084909f039a01541c8814501e61c6c118801d1e6114be68084ef9f5a13bc2cb852f060a020a680c723190533e6084909f00aa0e440a280e90d3a07341148d0100912cb62f484ad29711a7667c888100aa0e44084814501d203cc06881a11c1e2cb402582cf199a1a746e383030106160427984711c85371e67c810900aa383c1c8814501e60b3c666826d1e1607c4a914cf98342015438d84b309e21604041821106063c2a596ccf91102042402a8391028a03cc0688e0f19051a761c88055061216241368f0b09e207c425580468ab32204084909f037e01541c8814501e6034470786630d3a436c390871b0e4633342ac9157146e28fc67a89e9165a1aac49e8bb49b6f2f4c5e58007179d1a7602a83910212427c0e682291c1e1a5c680869c84530834114801a8d3b01541c88109028a03a402389268d2f1a5c025869c910301541c88109028a03a407981a106a639fc84f81cd110212ac680cdc70039220602a83910212051407480f303420d4c73f83eb1c1e39b424384ef09d61c842c088810a622162084c1130211097e29c865e83430e44077811183a6420a086cbf517ce07ec5f74109821204443918721021a0e4402a810f021636dc68080d101de04c46ff8df5034238a4238825f1c870fbc6fc95108343161c2c68ab708160682714c05507220434088810b1b6e340407781311bfe37d43918721021203ec27584951856097e9c5840f0d06097a6ffc3eb06a65304a4b821104c2020c2258487289212ac84e4df59a0203446db810902221c8c6e7cccd190534066db810902221c8c6668721021a03ec1c88055210649a40df81d91a0136de1c880f327d934065d4855917a22ee44108a3f13d228dc67a8e99092a2f4c49e8d4b205e1ac2666c04b00e9320e5e88821146e33d45d48b2d965216d22accbdd17b62f7c49e92a086a708341f594a88223043c086839100aa0d4c0888559156e12ac0858b2c8ab30e4402a8c8286a7) (q (ReplayFast.packedGroup 6 0x194436244679aea178c51843e5a2f245021eec2bb15210a1e0258b5482172d541f28b4b06ce2cbc1b0804b02462d34201828702160d62143c3e516ae012c5b18b4b02462d34201836106ce2cbc8a78b530cce0f74a2b83b702c2119c5ad918f23020a1c725518f80962d8cb168b58a30342b41ab8239052d0f761f28b5700962d8c5a58123169a100c1b08367165e453c1e083db16c216741ee504b902610fc4074abb8eb22d6a1eecb530cce2bdc55d8b510c62211c5268a4714a23fcc1978ce51aaa27a491785d114660f743554467a06616a42334d979042365c6634f6591063e3485283f5a23221d21f2cb4b06c20d9c1fa889b16c2228c4478b63029a2d347b28b2f03b23cf41e083d727f20f64852941b06ae042c1f281672aa20d5c10d914f16a646042c1867710421b048498a3d0c1608e462f904b16b146062d494e087cb0efc0fa82e3047a0bbc1f2874f25753cf62258f3d055e0eda79ecf3d06150fd659781d916960fd47b28453089e0ae4a1083571ecb103c2018b63029a2d321facb2f03b20fd47b29163a31e2a427b2cb2f03b20fd47b28455060e458a7b2cb61165e07648ac91950032162c1fa862d0782063c8c083f7081e10945b18f6529f9460659781d92301465659783f503b21034227918188a60ae48b1d55116a90fd60ec915922c6460400c840d021e113c22982b9232a182c69e813f0316506c1fa519583b247fca12518183b246028b1c1d922b2458c00c91818b164604362518f87da4d328c0c67716a945b642d84251c6d458e0ec840d1cfe195c3be8850a2b30c04a3f5153928227b44de9143a71a32428a0c6851c2139862078f8d1cc221d434182e1003144fe0ec860b0d9134563558d150d5144f61f5909d9136216a12fc85504be214a1f9c3f32139440644a83eb21fe440483b434196d62db4333804b16f503de1a080f6830b0fac6e18805030a0d1a89ac851227e214a342c6830d0944168828bb6819303241a34afd95fa3b6a899c877223721d473d91198ace1a5a882c04b175144060c6955e8d0b1a1400c50f78ac606e400c50ef86e63c6ca1f50ed86fe518286dc0232265039e096812f017a039a3dac7b30f6a006253ece69146e361406f87671bf2037c1b38a7d0dc62bd419c817b21f91e5e3cb958d0fc911e645584791869433e3a385610e9542663e190988a5b1d1c3a6852d0a1d16962d385a501353d461bc8db2932b181c7a84241a62e1d9c120482ba79e26544e840c78c1a20ac0634aa197f22fcc3a88aa0818f17241c683eb24d20d14130825b089a031c64d50bd973e2e8c0038b9aa16f390c5e748f79af233d447b4c4b989649b284ed00f10a51a4e3498018a097001ca5b8dbe8ceb19d40ed4ef785260ef263bc7ab07f2218a2a1c8a30a85299e257848909d111b65a4878f16810f96a2387450ae6140c00c4353857e084a163c84317fd011e1c28a6701d2011ca01809a808f11b41c280470f86412c1a2404794ce03a4068874102120b1c382870f0e3208b402385a917522f447918df8858f299c3a080050e9e1e2c3e087c500320e141a281cd01d203440848385041a026c2d485a518ee112c1fb909d06a644ec8708b29058e3bdc1f2509d87ee1c641a94c7784c231da825c70504b61c3a533c385068d0d4e5ea915910c50016533800506a6304c556c0ef24d100161f58385061222646e1800503122ab21a9d26914ce40f41f5874101de03a41a98141209a07e4a91904a82630e1453383eb0466368ca1f9269028204c478d826108a9426e041865f0606516a533ca6707d6368c0a0904d022e0834a394a679b4650fc93480c7818e299a849c5ab0b52026a81ec71920c11d061c285a10e820fac81e8344a0c32254690505f8f1e2fd2825cbd120932f342658bce8e8316841c2874f20920f0404e822d041a07dc82f87810e824f0c2ce904aa0bf1c541848266a09b5124a1f504b97a2208451b8d2d108a2f4a824c385068e0d14076903d841a02762cf809b8136027204fc38521a6504c436409d813e027400c502f8d1252d2815c5270e8940863ba8591101d3fee9fc840708a13f0e0ec860b213d3f06119871515e13ee638891009f271eec3dc80189e6f1b1436185930c2d3cc690495fb18153a8e7518bfe9df754245744e7f913634442274e758966430a6a6cbc71a47012c5dc4c6d96722d4c5ca8a53174d30be0258bce9833012c5e84b25855e0c2a56ac375229d00e6305805500712ade45584590b6d28ce43082d910c928be3888719029927ae1c88d4c93bf108400c49d190aa196483b4989868e025461747d590ce1e545e7473d87ee453a394d13308da1c2a031c87d071226a41f58fa9067a018c39e86090e51018e43e80628e7b1cf422788770312433a39ec41308223c5422a82bb06151c265f5868d80962f2a03ac88900933e047c980259cea3cc200ec7511739006679b8075122a0094949801d003600644f5804907ee016c96492ae8093007400c801b122a49544108a3519ca190c636804910c61e2ca514643803a006400d864300ea27aa321c91524aa00949498019003a006c73f92af06ca209c2728a3680eb2adc592807487c70fdc691426990360c3c18888af1cca237c3d586f680eb100c1af40438bfa3ee2012c91524aa208451a8ce5004a2624798944b003a006c00c8ad507ee) (ReplayFast.packedGroup 6 0x1f1c20989148b43221c43b88750f921a1204ec5a10139428e3ca8bcaa0871154851844ea0133d645f44e0b9d2a2f826edc6311ce533de5c88bb716922d8c5bd836301be123261fc5a30c2525ee4bd877898131f0c2cb4a8b91660bcc8214833a012236a00dc01b27fe20ca532c1d90c161b023bcc0190f86302215ac5f11bb50a0e1418b75056a0fac1a281f917ea206c42c874f1de50ad615a864b179d0ad65d8828316ea382c31680d11bee2fd2141cb1f15c60c341888b8b07b6100c525930d2216226c4418bdb17f20ad43168779055e0a0c22581bf035240c400c811d229e14f45e094bb0d5627944f0832f19ca17445198cf710c91de661f8bce856b0c345c5910b11062fe444d8bdb08064c341ed8bf510b20ad43bc8a65179d0ad615a874f04e22fb48c08be52ac22a2c5038a091ad2297473491e51686453c5e0510b88060f6c58a853910a5436e1ab82dd228114e629c844f089a062415d8082a19b1a84617cc2f2975428e16f942a818728d40618ce51465416e15590f8a0a72e7c0938bf517ca1a842e48821146a36a45e7804b2976396a67bc1a319ed3f3e69e931e9f8f03ccaa24f618f1618b47b04127824e3d7c5e74285985e2fe2093c8f31e4630bc7e394bb17b60a1467a89e3137a3fcc0938bf9178204745718bb11f9e22545fb4fcf9b52408c6728fd70c6236b45198d550d56068c7264fc79142049a142c8f30509023e046808f0f590a16093889517ee22845ed8bb11a9612048898b9e824f30bc5fc8f2317822c7c54f8383222a48d45d88b9f09020a145fb812716ea3cec4008bda9e77199c3188d4b137a33d47f98ce513c629344328a3311a2211c9228e7c824f30bc1428bf7070648d45cf9115176212047918bf915c62a7c6c3860d17b64fdca5d8d4b137a33d47f98bcf19ca278c5268fd7024e0ab45c542859e762f3c14281f69e7727346178f3a9f7f103c43a86ff0f96518cab74f4b8812113a79dcbf92b4630c45e74f238706044c6e585a49e2b12d477385a49e1f2f5c9018be09dd31d647208ed3197e296c52c8b671fd218f49d14eaf8b3a16aa71fc5ab0e32385c638860300b238fc76a838d1c553a8694686ec9c5738ac219943e8273436c09c4e3f8b56242e70b859598e2180c02c85ed0e32242a10bcea1042e02042ca4e178c0e0e5c9a4490b870208cc4858e2b21b60adc10b4d778c1232626a4c8a11a71321e3098c708b5708a47a9421588aa11340d68f1483ef085461f859d1ea6385c15a82bf0b5216ac04d823903ed08562ce8215190e168c1c180f71ea6012c09385a90b56026c11c835b06ae043c6a484d9076a22548dc8f4a9a9312f482994a2990f16748898f5298e30e049a4433b84661c3210ac5ab0b3a3d4c0258127112a34e442a89351472168c2d4809b13661c5c10a8613199108562d485a3042a3abc33b90cd067530061c68c009863167422149cd872e0962146c28d10ed169e2f98bb88a5f2fe47e38bfe897f12fc2d283830a5e289469e452f8bf6166c2d383830a5d12fe2d187f1097e2f222edc3930bb512fe25f85a317aa168c2cd8ba90b46166c4e68b6d0fe22f3c59d8b97186218b4594889521fe2f343c785989863168c5cb8bcf0af22c3c5698a8f0b3639cc4de89c319ea324c51189e30d521ac4336866b0386294c5aa83930bb62f2c71f87951b5e1a748b487ec93df1e74ac845db8b4a321c2ed9348939b54842ee8dc50fe212fc2cd837d1b664c2c09188049123294c5ab480596fe2ccc5be8a5316991fc6450910a8d733cec5a445e18d224e122ecc7c70f9200622a3cbd90ea22f6a298d18f16e912fe4448cc90bb225c2254c1fb17990e8e52c899d0af20e8c25440f781ee46f46988ba8885f44bc597442386b20d5c82d801f0479061635c916281ef0df48ce8891030a214c42880f7026f195c68840f7912246741be818510a233242d791bd026e45c43c4913518e214c407b83590bbe04642f080191e2a15a43fe845281ef467438e8891026e45c438f85af06fa1c4421780f7237a061485188510c5a10342a387b51c82108c7918c308847467c8cd8b96830b1df44028d111aee115209bd1bd0b5e0df44488cc9030a467438e86950c26108c3f88137021e456400c84bf0a8e1df44028d1108a912fe448837d22b24674388871d0e3e113c2298d11101a31c42b484bf004608f48e647f188460df43f8854706b11fc64488cc9233a1c742d786131b86074c8ce880506fa16bc38e871f1a7a22446a489ef08a9151e2d791bd1122214c4289135084a3c3a211c8911992467438e85af0c2646f40c290e10e220df438f8d3d0f161fc43fe89a92146214c428862d1f7e31a43d98e410846151c1ac83f7084e21a46a48a5b01a23ba22a3c0fb026e114c1fb925910d227342a34fbf85da0bac8ac813706b931a67df8018830b2244634897126c60f9469287bd027503de934818501ee3f3a6becbb91afa2db28ded19d0e223d7a636cc6d16d5467e5a6830d169538fe5e58b971c7e2ea28cec8910f41466e5b6830d16fe294c599411597220c345bd4045822a01128ccc2eb05ba20428cac8890151463e5b389dd16d126be13e893f135e49c24efc9df10ed392e0ec88a308a91e2605087888fff0d646a781ab0ce9119e207835708ce1a1443c94430f7a3be411e81d103e2114ca6e88cf0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x587c3d0d4bf11fd1716a84858909ff1d3c66d880f096f333467942438486383c5ff4243824254241b080110486092c5e290a51f263e74857874f0b8a42b468d8357003203ec11c960b096e3e7427f932b17bd13fe1b095091baa13fca628cf28b8b2e8c5e290a51f260d841fb94490b8a162ca7e842520f633145da45c5a1162f7a125c5a319e5090ea84812100223e745f88be904862b541fb840f2b0233e2121cb6104862ed4122c59d19e5090e5f48ba3178a127c657824b1b82090c1228d7b1b39092e4fd8a011af2330466c824b09a1004644f8c831e8644540088bd283933d4c6794121a352443c55d83631a760da47ce83612a121d3c2e2812101020f9c0e491ae824346a455d910f06d23e74a848363113e1e841b0911d1a761d3c2e28cb52a4242346ee8fd90f120f5409088ce8b8b102c2068019113e44742e29520a3530d84a84874f16c22d1c1b1836916f23e74641889f1b0e46a4a24840d0b8b46bc2ee8ec72636537446784250b0a170c2e294f10a7517761098fd91936177408d51af913e320c04083e7060e537475c820f0cea4ca4013884ea3532d1c5b0950906d23e7444f836316f20d848d483e724cd46a65b08b4706d23e741b18b791a8632d4a84889f1a42361c1b08c83211a37747ec878907aa4ebc090c5ed08460484679508d804e32d47ec88ce9bbb423455d8ddd221f1d645a0508d96c22d1c6eec3691f3a32d47ec8ec69bab228ca09844f089a075c18380829a571a1443c4cdb8e26162440740a9911a1edc05440cd819a06c400f40cd819a06c40104c99a916302626b868490173a0c34e82070dd91ea66ea87a9269d147678d835688f301b4292851d08f246144054b2d904234bc7ab4ac38f52336a55cc37b1c95155638a8309267e204c451855493d7076445189ea92070c1c33c881890d71b8494748058b6a16cc917910e80e32e0c956880500964abc5c8807125362e3c95892b721f6210c52889e9149a4ab4402911316662dfc5c2882b0bee46a45c0482b8e2e3772402c8050fe24ab41148b7d12062e445c2886b169920164818b9116fa4adc5c5807116fe4ac45c08805170a199c79591af13c920160388b7f16fa20ac95892ad1142200424089f303f208a49dc88049057471c9568ab9170a4abc55c8b8500e22dfc5be8481255a1b345c48229256e4ac440285b31fe629349148b8f112620aa402c071100a2d9255cd2ad157208a45a64ab9a56e1a843668b890d9e1b440388b7f25624ab453f8aff158608fc4358b7d15722e043338c090b6a2cb44f289e1065e33946aa9023251636b45199360965b01c45bf92b10d424ab495b86cd171208fc4358b7d15722b0c57f8b8119321b742388e390ad64f7424a929b1659302633389bd19ca36a46aa8c089933199c2d989bd19ea33946d489e312ba30268118dad034628cc4984ab98e2e3c8c2fb84b523be015c604486ba56e2e2c0388b7f25624ab424085790b66270c67a89a113c6464c71c8b331e462e022e0c5ff193116fe2ff8c7080e34a6c03843838bfe34aa038d2ad00e231ac5c5407180e216fc956859500e22ccc2df8b65169a0d8ca9487db171e4ac4956837d004e2ad476b86cd0b822e2444493ba80e34ac495686070706485c55a8b8b16fa02640138d0717222e145c7922500e248a22e0cb9116fa01345c58b850af24ac495686ef15fe2b0c5c790fb245213dc5268a511a5a1e7447d89e9290e21ac71c885f074516fe2df85c1255a0ddc55a844100b20d1c1a4908d0bda4afc55c87191c560e82846c37706920d1c15e8cf10426166c95f444186ee2ad470b8607222a423469e84411ec516fe1bb92ad2592181c88a80f30b7e171a96cc37706ae326c0db93a8a57f0ddc11c92bea5934b2495645bf8b7e46f47fe8346a5930ddc2cd809d237a4afe1ab8c9b257306dc08d52b798d64ab2886c60322194ac69588b7f0b3a2e0a958c5af25621a8494d959ea5632e1495883892b82187c5c14b1981fa03542db8b190255133e30684cea5632e142d792ad16ca4ac438c8717100b458c40252b1a2c22e12957c8a114ad354e3378d52a55b3d7c5c1529b81da2e0a949c1d906f6114a62acc55104549f67549386a4db1d9c10191c4a4b317dc38b8dd6a4af0c24446840f1aea49546a281ab286d495620795b4a47f18ec06e8e50a47308e40225147904a28dc6968639228e2c8291ad21529d148a687d8842a44b199c2cd8b80a40706640e252018cda066435551ef8cda4eb27d9c3651f660cd419c90fd10360aac72a51e786ca461437494a714220aac8db51e38622036419a51cd8d0a21da8e3c903172111e690286e70dca07fc23c51bd847202728dcd64324ad09060368240a33f001c99647978d961e5a515c02b1455371e02595e080c703dc0314a718b46371a1ddc5a30775187e2ce8a7082cf187c84940eda79a07da04dc0ed013505660ac809a82a7054c04d415d82ba026a08bc117013503ae075809a81d303a404d416382c6026a065c0cb0135033e067809a817702ec04d40218042059a00fc01f02cd046e00f811a8bd312c42fc85e88953317c25450cb814a028434b90caa33b223c7c09140a26b44d45ea519b979e2f545e58b97278e2ee28c7cb6d029a2e0a8c0c127168545a659d91638c1a47b289acbcf17962f248f18b96922b22247c0887310ee) (ReplayFast.packedGroup 6 0x33cc51f8d6f147a268465486a1058a021c3b690b30fb62a6c3b78c35121a26dc0e393910676443c0268f24867742cc3a790a50b3a00643d0920d086908de41f8e29067611bc248833b046e12ec24a8043216620fc893801906be0d5c16280fb0972044c1b087110e2a443c7ce8abb009a208c6b88a3d146a28fc4d08ce51ade134c096929d0a3e33542744491867608dc25d8495008642cc41f8491224e00641af8357058a03ec25c811306c21c4438a910f1f3a2aec02688231ae228f451a8a3f134233946b784d319762194096851f2bfa13a60b8891689230cec237c11906a340442d2433ba87a08da17fc67d0d020062125c715067508de02d81399dda169202dc05b140220fc125405ba166016c388883f0086130c5388cf280b720fc85987b719f217247c981930f761ee43c5804309861bbc7ce87590ede2b7c58d8821146a3394769886310c23d141fb8cf30cc619bc2378b8907f2237c669805b0e2a08cc876943f06f2016409c405b87f20fdc41f8f9d104228f46a0819321661f6c55d801100b634ec8f4882d221e01348a54043a166090c02181218f7239d2021c243046e0bfc8598713024212bc3828fb70f6e010c6418351024601c420b8d5a86a33c2c2488056808720fc85984af0e261c143db8cf90f163edc6f58a0105fe00447ce8043221e41b47a2883f216612bc38982ff0022164c30584e914ce11c43d08b210c5a55d2021c83f216612bc38987050f6e33e47ce8deb14021e2c11b82ff002204744148057146e28d467a8ce51da6218c7a283f7197a010c23887a11d1e346c69d412184860d4441f90b30e263b9c090435184860d441bd82370b8a0d62248c89d23610d4624a82431bd6280441f82ff00220d442488f9d105228d46d48cf3009633e42f485cc89233d14859883f1906255469d435185fe015c859874f107e164c1a887031f3a2b84304889d0b82006480681af290a1242381c6632166164c11b883f05fe0044389874f0e06203c445882919f228d4672886507ee0d7c679823b0cf600621a8d0b30b260bfc02b883f0e261d3c1a88f9d0e0622fe451880e8e0708dc41f82ff002242cc3c587b70e0633e41af83f719d50d462c98609113a170470f42379bd6280441f82ff002242cc389874f06a2125425984af046e015c45f8f9d190634ec78a8ae10c12164c44e85c121ee387e8068e1f0d7d3c5641f8f4512ab42340388c3119e522fe07d932e846f043c11b960a86a303ec6f58a01107e0bfc00890b30e261d3c7738f15021e06ac0db81b9008a015c382870b0f6e0d4467c89550bd222fc4128cf31f3a2ad47d749558e263c2c2c98043197a228c243844f1e6e20646ea82b927f2255278ad0b31f26430a6f5d0b309bb1c4c78a42ff8e9e42cc1bc823327e21c4c8098deb036e00647c982df05fe3e5c26e88128c2f1034876446f82c23e3c177859d2aa24044a64846f021e06ac29386170d8145ce3ac876d15be2c6c54d8a1d17111a2e44695e68d0f1a2c34380188fb3204484787d8a11b20fc679908d06321a840258122a1eb1d645f1508d9b8a42ca845c83f1c1d3ebe0258e899ea6320c22185ab024601c271bc8a31f264e547c980190602204225cc4b90976046411b8116995317a47a28825146a28fc6b48ce513d251147eb88d11c6e25746544e378bd220942928a3f13d2511451a86371aaa32a64128a3519ca218451988651ad242cc3ed89170346402c3ac876f15363a2248bc7590ede37f221ac8a30b16557433b8aed0a0210d22f4c6671e8916b6451933115da10d604195510a8500461b085e900220d5c11c8121a12633ca008c24b0e9e542448b85e9024200442d68f9d214a3e4ca2484351bba336c2078cf907ee0d845008821146a33944328dad19e6198c65481d91e893776a0984252bc932a683d8eb919520c1c2c59551212d10d600885ad1f3a103c67c89170bd251241fb9509024242947c983610e9e228c2148435086641ec1258ca90e2643d2654c7a1140234f4308814901a232a41968df88bd3245c2d6812106c254243a78ddd15aa249c9bb81f11f5e249c56a937703e213fc08985e9084a0d122f4d08f1c6e17a43954ddd9c1e37727a2c75917b137760088a010b5a3e7467c8821146e28f451a8cf518be33946d482450f4237ec3478d551af637749728d9c9bbb1e843478dfb1a5a211c31d8d9c9b83182c8ff4d9d8eb21dbc58d923517c535ee338917294031d645df45ad922e04841b09509113e45c464195211002445416785ad23ba249248bc01115760d84a848d3b06ca3e7444f911d00220484a848abb1a760d947ce889f06c24a540e447a18eb22eba121c7591739004609083612a1242bc5b0801116f22a041b28f9d26aa227c5d19295176a32bc64889f518a6342c5da85b7063e245a008c12106c254240088f9d048622344518cf917be1e841fb8821146a33946d692fa8f432f7c56a8821146a36a41ac80fb1639090ea848361024200447ce8e0f048613fc5e2961501f6043c7a2915903b21e822e2c40b081a006227fd44915a9090e70782432a1204843a785c509fe249c2f4821b0cc6159c66d94a489ff33e4a8480111f3a2fc450084fe8b8b090c707812101f6044c2e24a01978a028c7c9856717d2587c5ef8def23c913fea848589002213fa2e2d50900223e742e28bc50ace)) (q (ReplayFast.packedGroup 6 0x108c20691af0bba0d24248821b19364b6408d809a8923127c6398dbe88470df465a8423047a07c48508fa517a911fe1be847f167e2e6ca5e804d09223f8c52c886507ee32d4211823d03e242847d28bca89230df45b89129040a586c1b1840313ee0d5c4618dcc88ff39041be8043092211fc4188b6b0246586c03889ed0806324c8dd835688ff1e7c24f9165197e362c23f8475167a27ec02688dd0fc61cdc29f84f9183615fa248c79f17322e547698a851dd111be16889ae888b1e7c65f42d78c0e548214bc6371cf1091642085b284871be416b86f4808720fc1228042839317b47ef4043907e010c7ce803f0391070e54186bc81b720fc0218f9d007e072441f80431f3a036c0138f4481b720fc8458cf90cce166c5004043907e383c14b84450aa2070c88784b908de20fc06d8f450486208451a8ce5147a317c51b8d2d19ea1db467c8f6f0cda245c31b906f22aa211c69d804302ee56ac7e287a0888b0a5c01f8e41097211bc41f80db1e8a090c4108a3d18be590c51a8ce5146e34b43b686f5093a422c67c8f6f0cda218c3ac89171636124214bd08b097211bc41f8243104228f462f803f1c8233e456184b9107e036c7a288211ad23f5c67c803f1c8228f462f9643146a339451b8dc91b3a070c88784b908de090c4108a3519ca21941fb81a320160dec8a78a00838700fc72084b908de20fc06d8f450486208451e8c5f2c8628fc4f48a3519ca28dc6968d69103e3724859874f0eb217a48458cf9038621847eb88650f1636741fb917303321abc5e6856b199a412c4078813076e0c1c1808445158a0a5a0e1c4b908de20fc06d8f450486208451e8c5f146a33948458cf91ede28fc4f487590bd22c6c01f8e412c8635bc51b8d2d103e3724859874f0cda33cc6ce8ccd0c6e070c8aa88470d6205dc2b586810f16204c1848abb0022384a340d6431262218a2f4c4b9007e390441f8ac319f216b60258bcc81d703ac0a2455d86f213a651285a488df208425c803f1c8228dc51e8a35147e35a462f8ce513d2590c2374491a2aa24c2237c0db1e8a20fc8458cf9097211ac69684c31b921db485987db0eb21dbc58d846f033248d431b8173108d11be7b7846b08de19b491a88db0c6e26d4505446f9fae4b5c35741c78d221a4a06dd0b30e9e071c06d859318121d3c859803f1146036c2c9883f046e00444118a3519ca071c331881f19f216b443040dba166090c84580db0612071c3318243107e208451a908b19ca33e443283f710c21e2c06d90b311461d3ca7e86b50869071e41f8e0f038d08de45183090921071e85988a3103e00fc3a7883f046e036c1218593038e0c1c23741c7a16608dc06d82430b2600fc41f8011104628f462f8e4119f212e451a8ce50f5228dc0e3910f1146207c3a784e90aba17a42d68d808bd3207c3a781a710c616b6679878b199a203a2aec03f1c8212e4b218dc91b3913a685984b7247e1e8225bc6552569036e01f883f0022208c51e8c5f1c8233e425c8a3519ca1ea4b2189a11a822aec0e3910f2166228c350881f0eda1d3c261804d0e56036c17890d104aa087c25b880f0f1636044318d63034e245c02e88b4896f15ac371919281b7071c8878823147a317c01f8e41107e33e425c8a3519ca1ea451f8d6f2166228c3b6874f103220443ec85910f160b141768d8110c6069c48b80db1a760dc46ea44918b264e0a11bc23703a242cc0e388a30922164c2c58059003200fc41f881f216612dc184874f23323ed225cc03f21e912468598309107e228c40f803f0e9e11be25b8818846f42cc18488a3046e10d61bc8452846f42cc184883f19f208dc41183f7216620fc67c88a3103e00fc3a78a3519ca218c3c584b7267d08de1fb81c7221e42cc451874f06c20d9c22a8d3b078217142c58ddd1ec21b120e3c1c7107e33cc33190b31146207c01f874f107e012c666867b0cee33e400c8301104220449db8a34838f076485988a3103e00fc3a78ce3009633340e383070fb220441769292838f338c025883f19f200fc4108a351b52339451e8c5f146e372485995510d8a1b0c2c885f50106280434781691aaa35ec6ce415f8b161a2a012d34b0bc2009202dc68510e5010e3ac8b88807f42cc41f805b046e28048458cf9002a00442378f9d104600fc51a8ce51b5235ea01fc15f107e42cc021805b046e00540088abb1402422c67c876d104632a451b8a3d146a28fc6c28d4119ca36a46b7803f1a7643948929227122e0f3c2488e790cc6419c498886481b70f3c06d8e7902ea385201fd0b30086016c11b8015157620fc8458cf90022208c51f8d6f147a350451a8a0102be1db43ed83711aaa245c03481c7221e013425c81f921a20e7c01f91e8838f0dc43a790b30086016c11b8015107e422c67c8011104628dc67a8a011952228c85281d91c6e4564b0b8019038e19dc67941c783b242cc451948b0d8a180431687a125ca39e20afc83f0e9e42cc021805b046e00540088abb1402422c67c82c508de3e740e38823195228f451a8a3f1a8233946b78a3322fa198c0fc8cf3092234ec1b884b9221e429400c8e37086a162c2ae815f0b5912e6026834506920f040688e7902ea04ba248d0b311460f3c5968e790f4218b40ba8179120a3854887446f98d642ca19dc20522f9071e5008759107e209451a8ce51466) (q (ReplayFast.packedGroup 6 0xe249c943a3874611b44198bf688db0e8c3b5846d2b463abc5e7446d88da18a23b5c2311bae1e8411895610f161c141d1846d178220fca8482311a422b3424a905d11422f6a236c8f3074708c41d1846d132a2b32236c78f0b5e1dac1d1846d10f20c6431495a090f321741188a6d24311dae3c7890488db16bc1d1878f10662fc4307860d0fbe27647f843a384621e3c1d18bd9235611b2314c443106111b63148acd0f1e2174236883317e2486406f8bcd088601c4a848eaf091a0d8c5ad46298f1e08c41d1838317b10e8e3c788330d421dac1d189e31a5a18a42ce8bcc82d736cc0b594568c532fc44ec8bcd088630b21d1c78f10662fc442e846d0d4255841d18acd13b221e45df85db2ac21e3c4198bf110ba11b41d18acd0ed6486406f8b5b06c600fc246862917990e8e42e876b243211b43c7883317e2558437788c316b60d8ca84820509ea0f3c1e683a3173a2436301882a87471e3c58d8a9b15be1e6c3ce87350cda217c33383a31bfa35e46969332918708a4ab0476b90ba11b43c788c30ed62d6c482ceaf1799230e118838910721a843c7883317e217dc3018bbf159a276443c86b713c521e63338e390d561f746228a4d1d4d1dae118885d08da0e2441c878f10662fc458d8a9b15be1e6c3ce87df009a21e44d0899f14420bd44f387350cce2f345df8d2911850bd617a876b1d81230e3508c3e90f31e3c8a487df046255843c5904509a520ce0fb883190662f3a0d0cd7919ea06843744231846207dc5e68831046207dc8a848338f1e2f32031c87d04b607dc031838d1cda0cf44d48c37042b40140c782bb042920c641882310f1629023ffc7ff0542103433a4831846216b60fb8bd4846320c402585ad04611c262ce8bb08b5b20c4419878f237e20cc3c788310b5a30c45c545ad90661e3c8c085ad173e1c2438c8b5d009a20c402595cd2a12167443c488793da27d46298ce513d2293c6d688d1143921e63c78b1f15c61b3456684811cce42d467f89f518a60c4c6858cc1149e11f475a8845075228aa419c7091062012ca8485ad0e322fb45f88bf30f3a1e6c4198bd90b3a2b3443c9163168121e62218071173a012c5f98b5b16362a6c56f91d1092312047f886390c7621e45268fe9092249b4741487984424ba446d8491225a19c4a6c483390622fc42d68b9d0d4220cc2ce940e90ef293c5288a2313d23b0417a873490672fb47f8859d175d20c65e68bd30e121c645aa86cd0b5a2e5c41887091066460412d8bc91676381c04c8ba890671e2c8ca80711112096c38c811d179e21dc7218b6d1afa17241c48889106521de1b18cee9067103c6ba92bf10f206e49d48f7a906345445ea48118bfe494a384d5610e12204c025881090273e9c5f5481197961fc63c68bcc8e13558414245ad8e2e558414287172ac21c242d68bf28e131c5cab0878d0e1108c61188bf91f4e2fac38b91f72a3d08c65fc8fa717d61c5c38c87f122c608c23eccbf30d9a2e945fc8bb713ba331462983c1149e544a118cbf30d9a2fe47d38beb004e41fc5508377257e08c2082c6350c6e15e44fa8d7913d2287c72f8c35020a1cd23ddd09517d11e862d187028ef7120485a469381a21a4a381c5f30bee2e5c41f85ed216d1be62e290ad00311b0e2f985ed0b4624f2349c3c12abd1a3623d86e88d071e3c70e430b8b8a0064568822f1e510ae6207837b03b24a4c22782b906164c0c8bb42a187d6410c1a240e58fca1fbc15082cd20ad002e072800b239d1a060918629888601c22f4cbf726762fc22eec8a122e116861e083c7076e01c212dc88704b6332220dc87510e6106c34240cb957a3b1406594312649096e207825a851b120424f8f9f099a1f74372425b8be6183444385a104b60a3443a862910ee39ec342868305ce3c9c9f3425b8bba1684304804b00e21a0412d85e9172e2db41868bcb0ef62f3212dc25b0d1912a60e8844f08a60f9c185425b8bba1bbc34085a10bfe1834443804b196a34841bb8d43043603ec9d7825b03e208f417588790cc6174425489ce8d1b1a342f4c8870bd11a060258bcf0b42012c5e6869300961a045e54693910e34ca340c37d0d011a2e59d80df17511a0637785ff0c1a1824340823f01ee01c4025868b16da32d46a18dcf119d1a2e369823f06321fe476789ed2c351a06025923716a918a64438c79239917a69fd91cc8bbb17cc691428d910e0a3431486848aa321740914225ab4601c442e95370ec6053453d8abf15f62dac0918225075221146ef91ed004e0f2c306860916d22cc45b38639090208842dc912d0922296c459883289233fa47f986e50b6e0354926422580e2568c0a68b6b169629345238fe9065e33944598afb157e29ec8f680270c1a18245b48b3116ce3fc431c926d244e4ed411244458e3236c216bc0270c4254842248dc50e2217b4720847f05ae2d5c5ac8b5b169e2d4c2228b6285af009c31095210bda11fc3888e410892010c16b8be3173a2fcc5ec8bbf0cce127c64689ed148e1b9c7a3884503f23b245b9447f9a4a25c49b1856702750b5e31087111c8254842f6889f06fa0b5c01387891b8a11243ed847f17d62d245e38ba5093e12445bd961b06c627b44fb8c9312ae1be4560821b00e212e620183568923188438887db05ae009c2248dc5113e0df43c495210bda11fc5f58ba5178e) (ReplayFast.packedGroup 6 0x4cf45aa46078b3a070a301c1c31a5a496c47941c3838634b492d8607113e34b40e1925b0c06181e41f93f71ef9180e18683c71b0a180c7a987a11a5a496c30381c3078e20fc1cc80b71a121d3c3d792828f43070c3018f531a5a0f1c41f8399016e1d3c92d8d0917621ebc44f87112505070e3d086031ea63614696831924b62ec4388913b03862cdc3f1836316a11e863018f531a5a496c6c2837d11420c341e388350c0f1c4438c9181033a2d72301cd2d0c0e1e8430147e3878e0c341998c9506322b048b58f908f4322846c28d2d0f4244ec38887d9a4b62f3a3d0cba9078e0c3459d868b033a0ccc5aa836104b1181e41f8b291ef9180e2728bca811b02340a8449b89361c7c1c983090c0e180c743410182022c3a3cfc7630e7d1a8e3518c628f27127c3cf87e28d4f335c13146a3861a0f1c69680b71b0a25f435180d90dbe0cda351c30d12fa34b405b8087010a01744b286a3120e24ec0a8829f25511a8e186897d155e29ac367845d115d187e0258ad28ae3226c32d44ed8602228c0ec8e4b08a6063ca2744a7924e4ddc8a7446982e22d8c1b28bfc88b70c8c2da419b82c23162080c715199903961b8861e80db2ff44108a371af21c3437381f900da1e4c5fe8821146e33d45f091a7250101b65fc8bfd104228dc6bc86e703f21b9451f89e9147a288c5f08b2b15de039403685130a42146c8c890bb0d621cfc759819b059a024c4a382f71caa53745bd40e597fa2fe44108a371af21b9423886e7147e35bc51a8da9147a288c67a8be116562aac57787a1040a07fc1038b6301ca3a0c469856b0af215c44c888cb174a014c8fb8bb708f607bc61485b50d461a9c0808bc7094a116c5f5871b096a13b402a8b4906ce04ba22dc92118be116c23441018b9a1744080920b094d1e865fe8821146e35e437381f90e1a1e4e5bd879187d6536a386cbf917fe1d8c3864661854e4f647418369152a264407e8661265d1dae2028f870a0e2362386c70d17fe39145fe473f904233743f7470d97aa167470546218da20c4c4a045dda15a3f422e1c17302ee04ba1d1c023074510a60038bd2882b36240b884150e2e3d4c6db842387d6225488083f387e6097a20ac3891e5e20e43078415084632d42148d428a1f17147234415871220e43078f2f01950a161fb8e4682e347dc0b88285123a54b2142c415050a496420a82850e7e0ddc55a80ca885322a442744238712103421193a90b85108e1c4835b265222a40f886031d8e10a46c3441582e24a8c28785dd16f60e2420a8beb0d96108c4cd8c931d7e086c64d8cb525b210342e1c11b1ef5108e2ee8b7b16c62e940b892a30a1e2d2420a8beb17c20e242ac89d3178e127c026892b09a613445fc856b08e203dc44f95210c422ffc3c4842305ae171420690790f6637748d7955f0106170c281853a882b320c8fb84148bbb143c18c91f720fd16b63888af08ac70b243b6876f186514be61880708a1f05c48fb8415113e143a20acbb7082a382c297450f9f72156220ac0ed17a905c68fb817117f2227420a8d930ab110562ac84150c1a05c45fc8c8320fd05c63ed81710a1e2a645ff450f8ec6143c013856317aa3d4c8b18cf701970ddc95f80ca8ac7177492e8cf68a1f47dc48e441f8526027220bc1d11ff506ce0d9801e882b4abc013855887471d1c3a585610a1d0d3e1db82c7882e105400c4287814a028434f417182e20a1c5b14171858e2dec5f98bf902e2474c52642c782e229444f48a4f1412288c52688fb1fd22fcc5fc8105050e2d8c3a88e1d0b5a2ffc9d190b907120d3c5f082c72b4a1f945d28249048e15c41d185af130d0e8e5f08bff16562bbc5db8e0b240e0e8c41c87170ab10e8e307948716910d3e40892530c121a22163cbf91d862f82142cf5f17a905c60b89280835b03fc07e8c0c832b22541c483eb089a11540d68f6703b505c65ea817117c22fcc5fc9399083d05c62b1883f0b5e2f547a9844328d622841c48a570fb10416082823122c104163d083a31a9a04143b582310f1605c4119922b0e1a12cc2e24171869e42cc3f8823107460a143b587a1020a0d3c0b8898117e505c641f878b0f261e44486883315de2cac70582c7176e29345288fef1fe60cbc4f484710b6a034443c8443032a19a446a8911118615ac3588171038a047467b92bf1249230e1be93dd208212bc2e290ad06ae0d6491c8018832b0df4354856b27ba410424a85c5032920ce025883290f31e2c419cbd5232a22243148071221a46c45b6893d17523d0459d434f8ed60e8c118878b083e20cc1a78bd290670e8c2b1cbd5083f012c0fb8bfe869f3094611887d083e06ec41a8019069e158c3864105874608c43d08105106616b4a8f4833911232b49c941058ed6041491683a3050f3abc5ea4105846226541d18231020a26045a4410590660e8c082828716c520ce1d18e85174904163b58285074608c43c5804d020a20cc5f9824d16f615e4830838917fe1c1424a84d31fc62672419c04b0c522db2082c23113662604082824c8fe336e412641058f420a141d18e331d4608141b1878b15b201c48ca8bf315de2aac5e387930f221b347cd81051dad1e861be876b04621e2c6d287a1114217cc41e47a1846234a48ec83a32726547a3b5c2850746204c0258bcb050a0e8c409804b0fe10a161d182848c53)))) (q (q (ReplayFast.packedGroup 6 0x2c7c08287eb23a6288204cc13506c20d8c5798f23161602648b18b1281330e3c583899501322ad490b823116562c0c7b58b1e871f18c497380d685671c4405580ad227617045798b0701be04bc47c86a315fe110c587416782ce2c8c74d8167164604d4159838f19062c7a1c7c7db020a268a159c2b315e6034402f808900c2021c02e8085026a37f405580ad1442287c47d8d2d025e0d841a283c107d63a7459342b3826a059c591805f01120184043805d010a37f405780b1071e2acc0798c8316062c1c58f81050fda28847f489dc82cf017c0308085010e022402e81350cbe2c9c1598dfd1042059c51f83c11ade0d1406880ab015a0d8441946c3904a35cc579465f8bae0acc06880ab015a208451f8d6f025e2bcc1f591f88baf0d8475242b385664c2459342b3aa8a2bcc1b4813506960f04021908082cf4354410413582ce2c9c09a82b30bae2c8c4108a3d14462c3c8498dff015e02c43c587af0fda2c7a314c0af01621e7a2ebc0af01620e243148c83235620e458f865f13ce288c2eb465f96262caca2280d70cce1b0c58543b590ba38ca159c167164e02bc05882b3163e1d8c3f78afb040a04d405780ab144224bc963825106c2086c28e42b385662bec0b38b27026a2bc410d865f125a1a8c57f8d41147a100ca2b912b164630c41be889f1b660d560be80cc85670d5457d82b3026a2bc46cc813515e2086c32f8d41147a44ac5918c31161d0d563d78afb02ce2c9c09a83550dfa0ed432f46fd925a1a8c57f83d918710d563d78afb02ce2c9c1aa821b0cbe24b43518aff077a1d1c83c815b161d197e10280af015609421aac13515e108ee411835523d5059e0b388c31645059e11d8b1f047e02bc05881670cbe208c51e8a231a821fbc872874f192d197e1b4836515e62bec55683eb20ed059e11f889b0dfa0d841b4836515e62bec556926907d6304c73580f3068a059c04a865f0a561d2a37ec89b162608ec58f823f015e02c44118a3d147e288c6a089e90fde43943a783eb10b218b406b423b826a226411d43b584362bc211dc7af0ee61d1440785271a223c0a09ac13511b22c8a09ac3b5026a0d8411f836906ca2bcc57d83eb24d249441a28c13214a025411d86ff0dfa1fca482c3eb280a26a444a926904be063496a48d9876a230e0768b0e876b02bc59383b51626230c59187110e2e2c7c58187631d82287c6968b0f1d4e49aa461cb2711832c4c439c821147e27a406b87f18c62318a1dacb27026a0d8411f80ab01621fc4591836906ca2bcc57d9251076a182c300882116062c1c51e84811ddd0ed685281d910e61d3c3b18b1f0e26228cb0b91591a7a522c00c8c4904760ed2439d0a5015e02c44398a4d149e267c51187ef163e1c4c46190791a7a08ec6244873815e02c442283c1068a2c3c41090930e7e28f40f88b1f1342230a3f8c13506c202bc05887110e2e2c7c3b187ef1442267c3f888a1106d1fc658185ff118104d64398b230e2e2c0c3888b1f047e04d48728933125e330451088ad09022c1c46c9405164d04d64398b230e2e2c0c3888b1f015e02ac058813504360954499892f198228844568481160e50142eb8b26826b21cc591871716061c4458f80ab016204d4499892f1982288426984950fe104d64398b230e2e2c0c8f581f90269240644989d091b302bc05885d6826b02ac05680b11d8e32d41bb8c9b036e0d2407d86ff092a134c4d28901025a2bcc09a8ffd199121ce11f80af0156208c51e8d411342439412a91eb043607e44618b1f10f20d2c439834491ab0464a2348c3815602c43d7871325661c3a43cc0af01620fac3cf8b2690e7034405580ad104e28fc6b78833825e0e1c57947f19f96268a37fc70f288e0d6a11dc6ff047208ec07480190a121d123f1c85705ed1f664228c8f07960f2431093d88f8f1b2ca4147a1a6a61aaa35dc1d10d761e4e3da94fc8ed70e1c72541c3801637ca0cdc76b0386141c28593f903360062384c30301051566190832718090a7e449883483874c8c6e34171a3ee070c0b842178726227c184871f1a32345c13781f1042d070e114855882f317f48ff41518b16522a0a1c709179d034e672906a816f1b4c3c9400b861a002c6968151016d023609f81430c1634f200bc1d91c96162c84788172122063c00b400b9b0a0c341e383371a5a211c0bc80b70a4a00ac63a81c30d4625f4005836701a62b9c9268a1680170c3469680b700861cbc6c283c7066e34b41e3884702f202dc292802b0d462594186847308ba22dc46b890911da24fc005808d075d067e696925a82a31b7c4be408d9a5a3d5c05b8965061a03644be8151033e5804661808d053d1046301888f228210440258bcd0c06223c7c04411809610441e38d2d20c62f3a208cd2d016e104439780428c0f2b9c5518c0c8823012c5e6860311161ec402dc8750822016a301c04b0c0e223402586071a5a02dc02187b10e9e259402486028c0f34b43ec460390e621d41fb81bb2c021a5c138855f0e91126e43a8d250f8e04ea0e1c49b004e070a24dc1c31b0a0f1c3018607113e126c63a87a1267a2d5a3d0c3632531126e0fc820509362d5a303cd2d016e010c39783c7108e1494837860303861a8c2398607151e235c45b889f127e23b43d081f9040a126c5aa47a18b5e25946c283c7061a31d419b800b06c6) (ReplayFast.packedGroup 6 0x28dc51e8a3f1af2317c6b789e9025e04b406a82091616442411dc6671c650826042808700be022402e806101322bdc07d8da31c420c645578a6b0b92041c68688f111ea086c48d9205132e36fc252800f08b208243744211802e20920b6d3af041a1692092c017015602c424084d5104d0406579809915ee0dcc00b80ab015a209c51f8d6f025e03441a3809915ee0dcc43c824b163d02de579801701322bdc05580ad024a368c07d8d8f025902be0578de0802f005c58f88211c6628f4057ca23134205b44d14017802e2c4c0578b27016e035e3318f8d1656199c13a40af815e2bec1b38af3002e2c4c1b083b516560844333810116162c1c9bc863115fe0f1c06b4211802e524205bc0ad016202da080c66724f5035e05680b1257a211a057c3b501322bdc1b08017015e04045938b130fe2005c06b8b1282030c2493483eb11324c9c22a840d289902be59580171626026457b830906c20404593879107d62ab444c93270422370c2e294170b0a02ba080c09915ee0424080882107ee28f456a943f1342098a06bcf3301ad040605680b1104228d451f8ce513d236b43588b0b0c62166c58340af903e026457b81011031005e1b080af0162005c579836715f608ec1258b1f20ca1fb2125c23b01322bdc45183e504aa2cac593824b1042036e4518309146e28d46968ce510c621841fb8d45089a07441e087b501b62112125c8a301322bdc1f28b2b04aa2c9c184823b104228dc51a8d2d19ca218c1fb8dd5089a16441e08cfb102908ee04c8af704762c7c3c58033160602ac0448087010a018402e80b100be208451e89a1115a134c24a824b1c42127c24082d3160d095645183090f220fac1088eb91522075c6e1913c8477026457b878b04762cac6f1816c8477223c20788811a55005e04c8af703b2005c58f8821147a288c4d089a30f1605b4595888f081e49dc695416d8f16026457b80ab01621e5458b82330e1e36c424a871b2369005e1b0881f01322bdc18488a313d61714080801682a30fc4106809c824b1a9c410409982a22c2c1598b231c6602b405880991626199c05bcf330d5d0266042808700be022402e80610132388405882b3164602ac7198151161605b46fe80b7160620841598b23024a0da45798e33010a021c02f808900ba018404c8e21147a28d45118ce5047640dc58f86632c4505b61598b23024a0da4579809902a22a645938821147a2684131860b03b2288c11d8b1f23fe18b44518a371a5a0d840b683f71dc2113a11dce33010a021c02f808900ba018404c8e21015e02c43ca87ec82db38cc042808700be022402e8061013238840b686f1163d05b60a882b3164604941b48af31c6602644518821147a28d44d08ce504c62194331961e82a30acc591812506d22bcc1b28afb06c238cc042808700be022402e80610132388411f892715aa13fc25383f703e2175c5938821146a339443288630cc61e544608b1f0bea0542092c2b31646208c51e8d41047e04941b890e4824b05b457980af01560acc591834b164e208c51e8d4104aa086c51f8d6f047607e405684b915fe2c4457d835706b603ec09280d1263505b605780ab05662c8c1a58b27104628f46a0825504360dec0b68b0b124e4de457d8b1115fd05b671982b316460e3c04c8823146a33940b688650cc628f44d085c90cce119c589416d810a021c02f808900ba018404c8e21015e02ac1598b231c66208c51e8d4104aa05b4379821b146a36a41fb885f28de2c2c1bd8f8306b905b604c82b3164638cc1c78823147a26846c0866302da17248368b13083a2bcc233c8a32c3e098a20ec085010e017c044805d00c2026471082b3164638cc4118a3d18be05b46c080ab147e35bc056812d0b9636aa0b6ce3305662c8c4118a3519ca218c1fb80af015628f46a0825504362c2ca378af3015e02ac1598b23104628f46a08255043628fc6b780ad02da04b21c7ce33010a021c02f808900ba018404c8e2105662c8c58f87951e3e268a1a5c2b3164626b41c78afb07d602ac1598b2323d607e4056834506960dd406886c2871f08fc18c838f147a3504872438f85664992171c37108ce384434281d922b10ace04c8f5f161d07de7a98b0e82cf3b1c65a81f1047a0294171834e826b227c88e409980be0224030808700ba021409a8dfd015e02c404c81f90d9a059c58f87510dce35e420e416782ce2c9c70d8b0e82cf017c0308085010e022402e8167164602640fc81351dea37f20b3c135013207e40b3805f01120184043805d010a37f405780b123d624b44978d7914424e8c59380f7163e04143a887e882cf017c0448061010e017404281351bfa02640fc80af0162059c3888b1f020a1d443f48a211fd207da0b3c05f00c20214043808900ba02640fc81351bfa059c4968d7903ef4e8c0fb8b2682cf02640fc80af0156094410d836100be018404280870112017404c81f9026a37f411f80ab01621c2c3838f99092a1e2c0b384d316062ad45598af306c6143c57d4167815e02c44ce899f1af228849d187ed164e03dc58f409982ce2bec04c8b2306ca081411d409981322c9c09a81f783ee2c3a04cc167026a2bec02f808900c2021c02e80851bfa1d6404c8b13071e2c1c05780b105ae197a04cc05f01120184043805d010a04d46fe8759013202bc05882b30cbf)) (q (ReplayFast.packedGroup 6 0x28434b47ff9dbe134a130cd112139065607b83770f2222540ca82610ffd25c60f882da92ab225488a493f934e468a49ec9a707fd24d644a9115126924ee16488328bc7178c8084935832a24d415d90049263106471a8c5c92571f0c3a6438b87d64b3a0a2c0f30716181402a93ed028924964c184d490af215c3f34917820a245a490c0a506f2171469a491d854e246e0bd85849233010c4214917a0be2fba488cc192b39242627f84d2920f2f2c72d8b9691ef1b2c5d648f58d962ef2474c389150624a420a47d989da0ffa330c4d107fd005e00b87d88c0f005c303403b8076005c33048e7802e43e223cc03b002e11e20d6c03b002e06b2405c0171015237e01d8017254d221e00b803b110d124600b803b0921158e00b8562900b005c01d880490ef00ec00b887691b7005c8f348d9802e00ec7d948d78076005c49848d3802e00ec91a48c3802e3cea120c0170481230601d8ab6917300ec00b8a7c8d3b005c34e48b78076005c47b48b580763452457c01700763cc2456c0170076497a134c017007609a2006c03b002e0032455c03b002e43f2453c0170076246243cc01700763592439c01727b1207600b881c8443005c11045bd8076005c2de42e5802e0b9242fc017234920f600b91b89067005c82b47fb802e2842100c01704011fce01d8c808fe3005c01d8a1c83df005c01d81ee8fd7005c4eb46ad802e00ec35647dd802e4c4a3e7c03b1e011f0600b803b11691e7e00b803b1c750ec600b803b07611e4e01d924c8e6b00ec00b90dc8e1700ec00b93368e0f005c8cf46fd802e00ec90346f3802e4fd2378c0171cf91b0e01d801715291ac600b803b20711a9e01d8a608d47005c554469f802e4bca347c0171ced197e01d80170e69194600b916e8c5300ec902461f802e00ec93045f9807646b22fac0170076459a2ebc017007647822e5c03b002e48222d4c017007644b22c2c017252d156e01d80172001155e01d8e4c88ef00ec00b84768a5b00ec86b42ad80760ab228dc03b115513fe01d88ae89db00ec45344d58076005c60544d38076005c46f44d1802e00ec46d44a78076005c45c40938076005c0494467802e22da222c01711ad01be00b806e8843005c469441d802e30d21ffc0171d050fce00b8e6487e300ec00b83fe876b2d640038b5c871f3de492241cf8ace1a7a0a3c1cf113a18340a3883d0ff606e4363403f807e3d6a171d3a305c50d2e6bc8d2d05c600fc42142e3976a42bc65786e885b70d6c95c8356857306d488c42b3993632d4210811a84eb1d342af852c80db2fac365806c84ab012c1f5888307e508ee38d897a82fb07642fc823b23fd022e44685e101150086446804b070e0f5468f840904aa05f40e68021003e03a41a3426385b62c9212ac3d51e95092e6c08bd48477164ca4584ed05fd08460ec8dc082bb08cca28410783f2536a080cae50d8d022e5188018808342947c9942c807700ec573815d0d1d00f644782e3057100ee0ae803b1b521f3a01dc03d15b600ec563871703da187c56b803d15b600ec563871715de010455f83891a422ad40838aca80832b5c01e8adb00762b1c38b81011366005c56589bd02ba2b3c8d38aef0cce2784523808b14c6010457586311a9641746ed8e39108e1aac28d905a820f05745678667008217341978a5b13c2227c44a8ae315d618c482e8ed30fba38e2080c03d15b600ec4868ac6807704040ae8acf007601045658481020e1342104c0df098d07de38c917e83d30f547178ee3038d00f601e90d882bb168c569403d807a2b4a092c329108d00f60928ae7007a010474c41258dde3d7a083c99b1b52493a080c59d15a5039e11990ee81af0a4c145815d02aa141404140b7979e03dc5e840b183d2155c40b40af9e562e5a056c7c10889026631c90f0802f2c3c2ce8099002e07dc59140ab87ee50fa04cc09915ee005c591838104b2228400b8b2301322bdc0568b0b1c662c4c05583f71f7502b604c8af7002e176c59140ab815a02c411d8d9f1b5902261ed8f02810f162c00c40858ca2319202fc77d1a2101760ac8082802f005c41380851656017c589805d15f6005c04c8af7015602b451b8a3f1ade021c20185c515fe002c593889b01122c5ca2c80fb025a2bcc0ec8b0f0c8e19dc2d486c52c16156c2ab8eec8113017457d840309ca2bfa043ca3f1ade28dc04c8af706f2017457d8089164e18a404388a3163d022602e8afb002e02240578b1e8113026457b80ab015a27ac579812f01be34c45834087802e026457b862900162c7c57f8309089a114c1e093f903a242042c8874f0f26010a042c05f1626026457b805d15f6005c44788810d0a38bc7c68aff164e01860058d1280bf005c4128873164e28fc4f480ad0162035c357405d81322bdc02e8109160604940a88b0680bb2bcc18c801701560214056805d00be2c0c05b81250b92209c51f8d6f025e04b407380bd11d2041a02fcaf301322bdc1b9801701560224043808500c202b402e805f098604041258e21104e084451b8a3d147e2c2c6bc8c5f1ade04bc09680bd0411092e04c8af706e608cca1f871b1e35084618c8017013202ac0438061015a017441386cb146e28f451f8d7918be35bc09780e701a2239c4768349124226340fc86e9090a003c25082231b7d04060808b1315e6005c05580ad0422) (q (ReplayFast.packedGroup 6 0xa2420e8945142a38c449689331af235bc660859b177243846d68ed3253e28cc94e85f50f59034e5e7881f016e0b5c5e940b582e2018c3ed80d3231e05c405a8bd3000e2f2c03a8ba9121a01d45d48b97013a05c403a8ba9016a2f4c4c6857901a62db43b180630d422d54547859b247a2ee47b585b9088e1e7452d8a5914be3fa41978d2d13d21744239933320de1abc32f80dd832e239a069c171016a2f4c0038bcb00ea2ea41c48ab5172e2634069841f07aa027498283bd13a606ca069cb970af2018c0b880b517a6001c5e5876300ea2ea43508b55151e01c42cd8bb921c23dac4c8879b018e110459d88770cbe1a7c4f080d309a1031e17a901d075102d603a8ba902e2207c44a9405015e2f340388751016a361c2f68a1315fa2ee205ac6a100c6048a059c0f7112a0e241f582a1279e062412f40af903e25ea03ac6a10b5e01d40578bd301662cec594806316aa0df405a8f19026a2e5c5e5848114a62db446781f919b227d46298d0b149e16ec3498846816b2f4c0b88bcf0e0642dc0038839172e1c5c5e540b382e217ec7918d7f1796001c39840af80ea02bca9e83770d4206548ec40af80ea2db40578b970bee3272057c06316aa294ca9e8b3a80eb1a840b88063103e2ee48708075172e120405780b701ee2b745e680b30586463a059c6a1120902be24085af0d4205c45478bd316523c4446190b71796320c5b6407582e201d45e580af17a6001c69f8bce815f16bc3508063103e03dc21185de80eb0df488987170b5e20d403a80fb1366018c0b8889f1b6602b620a822480eb2cec0b88bb90d4243842d78a8f2046272c1978cf51a5a279452d90f310de26cc5e98b291d4e376c15686f3108d018e05680f7103e02dc03a8ba900c618b411f8a8f0726225468391d9162a43fc12c872300e22f341188e4117962e5c4ee8751231227b46bc8bb91406287c2f9873719122f2428b827904ee15e431988330fd102b603a8063165202b46a48bca815b01d40318b2904b605c45e98007179e227438f80ad08722e5a056c07500c62ca412d817117a6001c5e7889d0e3e3b5426186bc80eb01d459d8c371c2e02d45e5871f179e02b45e4825b112610a40b840ad80ea2cec05a871f179e385c5e58397018e02b40b893c712d102b603a8b3b111230da03ac0b317961b2c0578a2d172e01d4031862d07024cf46938bcf177202b40b8840f1e92305c3a7876310a22f4a059c0af023a0e842ca40af823a02bc5b6838d1886016405987191c5502ce0578b6d0166300404e40b3913e01d40578b6d023a310c2cd919b0b3e026c11582b2815f047418c80af0b2a2f2a057c59b1772227c5e780af015b01d49e380dc80eb2f2412d85ff02e202cc44e8893179e2f4c0038c711795018e0318ba9015a01d45e480b38bfe546203ac17f0e322f2c0318ba9015a28b45cb80b3179e1a841c98d2717724f1c03a817117a6196c175417f815a34da059d33d015b227c0568063175202cc5e5817f0b7e2f220bfc063175202cc5e58719132a29444f48bcf0d420e4c44480c71a52438479540b381662f3a06ed40d172d031e40f8b971426409a059c007015f22240b840ad912a2f4a03acbc9179e4f1c0b8849f0d961d8c4628f0d182d018e0318b3b015e2f24059904f172e01d45b683a11a2e3d0c5e580c7179d01d60bf817100c62cec059904f172e120406e8bd300ea2ee42d989bd1fe636a45268f7d1fda01c45e680ad1c5d01d60bf817100c62cec059904f172e120406e8bd30bf601d42ea81f71c8239245e740ad815a198c483417f80c62cec059904f172e12040578bc901ba2f4c2d78a8f216e17542fd898681671cc40318b3b02fe02cc5cb417f815e03742d78e4281bb22540318b3b01662e5c40f80b7015e2f244e692431796031e52a8bb8815f018c59d860d015e224c92040af80c62cec7bb8bcf04b605c4306839717a6001c9a48bca80c7265c5b6838d11622f4c0318bc911260a7c41b80c70b4d018e4cb8b6d11622f4c81e899716da22c45e9881f016e0e345e586cb01ba2ee48148b9700c605c43ca8ecd0e9e26a2031c99716da02bc33188b117a603dc43e8ed5122a018a06ec0af17961a8440f88b117a602dc4cb8b6d0b9229548708b9710fa25fa057cbcb132e2db44588bd3103e02dc0578bb914aa2e5c44a897e815f2f2c06e89e511622f4c40f80b7132e2db41c69029015d037640f88b117a602dc365899716da0e347f48ff301ba2ee4814817f172d03764fe832f1fe63fa43658a8f0b6616d42e890f3197211ec06880d501ba03fc1a4883d03f22702458c99716da0e344d18b970e464e4c4cb8b6d13462e5c6a885f7177218245e490e113362f2c6418bcf0ec622c4421499b82e2001c4cd49a39fe2266e6e28bce932f037c4cd8b971f8a268c4cb8bd29347037c4cd8b971f8a270c6298dc5179e27745e6839319ea278c4d089bd19263394240811d0b5e08fc40f88951a0e2a6469c8613179225ec5e580751f4601c43658171093a1ba48f78daf03fe22cc3ff499b8e46266c5e9839323b1266e73989979fe629346e289959bbe2f3a4c8d1211ed222ca4c6cbcd2aaa25a24c3c8c31771126e03a825b081e126a4c0cbcd17922f3c08287531d85177e4bd918e85d7096c07b840f1f1a33246119133038e177c1758f4c92f70b0c5e84697814a) (ReplayFast.packedGroup 6 0x6698859d179e34c4a02857101ba04442ce8000825304a43f1400197922e5c5e58bd116da2cec5c185790f2a39a41b380011b0228f451a8ced0cda19ac5118ce507f21344ac887ed12861f8a118cb3b17060d9c748421587b63ab46b0862d17922e5c59d857924e9066e5b78b6724363b0a088c0dd00b242a45ea94052152196c2b88d31199a01b43a78d6103360fb421f843b1ce254b206ed0a90ae234c42cd811101ba47da088cbc120a62f6a06ec59b023a50142b88111152e2f5c5f38b9b297a2ef42bc88211e6a365c51a81751b523e2406e879d0aae065c2e840dd904228f451188ff2b22464406e41118ae250140888ba103963d62104c1a311ad04463ca8571280a04448558c1f17b904469e382d281e303c4088400587d6001442c41f786f205720f4cbf323662fe20e4c36521d504461c8811083670be40bfc445128d059e259858909e103ae087909e81a701541bf80d3010632dc24481470456582c075414784d60adc13640d38916160427940b786fe420a05ad0df0b362ea2059c38717a62f540578a37146a36a467a802517a207645d4915901662e5c69e84810c7e16cc5dc862d1bf2034404680fb021e174400c86630b16425a059cda919ca34b40ec8ba902fa383430591ff1772198c3168d551af64a144328a33108e0e6c46b40af804a455a031c02517a22f4c59492a0804b01ec05a8bd310fa009424d8914804b018c5aa807b004a02d45e980b316da081412d80af00e221f45e78bcd1f3627dc4ab80b712aa2cec1b18c750782214c42a837d042902de03d80b517a621f4012825b175202dc1e08853201e097a05bc025179e018c03d80b517a602cc5b68b55179a3e6c4fb8957015e01c4186820510fa0cc44ff83611676476417592471f7d02ce12d89a9126a02cc12a40b5816a01ec48a8889093502d605a8b6d004a04145e68bcf0ec601ec12d883f1792018c5aa8fa9016e2ea45948ecb0b321bf45268a4f14a22e5c7f488fb144627a430793a32b4a2cec1238249290d02de03d80b516da02dc0388fa9071222245e686cd004a04145e7876304b62f240318b55103e2a3c88a8a131a4e2cec2bc8981009a2ee480f84f71442287c1e583c90c6a3fa44cf88dd07fe42d494f893f0e6d02de1c4888904b6347c71781e90572465205ac025020a2f345e7807b107e018c5aa83191f3627b46298a03149e322477d906304e210242d0402580f6096c23f807b110a009203dc147179e01ec05a8bc903922ea405b8b6d071234044748bcb172e1b2c66240b7828e2f3c05a8bc9016e059c5e540b781a601c440f8147016e2f4c1e3830d00c62d540e48ba9179e02d45e4837d12522e5c919836322d1051e3ed80b5179205fc0d98811028d06ce03d80b517921d8c3a88bd312022f320bfc0d302e2018c8c741478fb6034c05a8bc902e2018c8c781472b822cea0a3c0d300c605c43ed918f036601c45aa818902fe051a0d9c7db00c610520bfc0d300c605c43ed918f016a49745e4414797722ea45cb807b01a601c405a8bc902e2018c5aa8a8f0b7212445e9890119560344934407b81a601c405a8bc902e2018c5aa8a8f1142051c5e9817f099e204492e8b3b175223a45dc8b9700f62f3c3b185b9092206263ce8a8a80f702d45e4817f10222ea44748b97090249745dc88a1099e2cec1c4806316aa34045e586cb00f606844ce417f816a2f24450806316aa2db4102817f179e06244a98c5303662cec1b181c9175208245378b96839302d40138bc8836715bc89d935517521c445cb920f179506260a38bd302fe2f3c0698071061a018c5aa8205078202d45e48c95066e0d841b180d112523f3c59d417f81a601c40b880630fb605320a3c3c101a601c405a8bc900c62d5440f80b707d62a645b68bcd040a3e6c4fb895718ea0d841b18d070c1a2cea069c1890782018c5aa817f16da08141618bd3016a2f2445083d701a62f3c3b184f506c20d8c59d84b90806508494940d383120f649fc80b5179222840bf8b6d01a6018c0d981c9086e051c81090c70e220c0411e84b8828f018c4948d3d172e2d543da87fd028e0e0c59d8a53175107263ba8591114253f43da81d11efd06ce9fc8775080e101421287b529fa162c2c8841700310656040830705160e8ca684189816a2f24450837d1b66100c1aa945682ff018c05a8bc907120f5485095c110222622069c2c3016a2f2467980d316da0e241ea8811068e23a46b640d3979a0b0c5e9806316aa02d45e480d3179e586c4f68c9302e2059c5e58c3d1d75059e0318b551aee17043888b97175244ec5298b3a81a70b0c5e9839902e2018c5aa8a8f0f1e3e6c2ba89ed18a635e45018a4f143e32243418f8b20c656949788517079e0bcc29f83ff126e269c13e800f09f102d6350806301a601c40918171103e02d405b8bd3179e320c5e5806316aa1b2c069807100ea2ea43508a8f089207245cb8bb921c2127c7ea8c8d110e291c6e88eb722aa16a48bd94d881a702d45e7806301a62db464183d50806059a069c075175202d45e78449172e018c5aa889f222a2cec026881f016e2f4c547820506c6034c0bf8fe9125e25441298257006a086c2b18f470b5a2f2a0bfc17100ea2ea405a80d30e5e2f3c44f91151676018c5aa8363040a11245cb804d103e02dc5e986a1151e293452d847320de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10045cb87130b2622fa211ca351b5228f462f8cb9094213ec470441f804a2f443719080834b2ea431d81a50d162cec1cb8a3719ea361439988a6872f009495241a5804a2f4408e8825175200945e88a8f146e33d40d285b7064a0e5a0d2c63b0c7228d46d48a371b0a16bc2d88333061e0c4484082a907460ffc47884ed08b2457c99781a5020509163718244882f0f040fc91f8880b28d46d48a3d14463f6c7598fff1ed9038e2db8edd01c50fd64128a351aaa451c33043e98e961d1c81a85611df10f663658dbf04861ffa156c9e5149a296c7eb86a91086211c156851f0de50ef61fa8e108767179c99a835e874f17847a78019038e225a1d1ca8f175218e420e43a1874e1f921cbcd2d12fa1b7c4224321804a2f445d480df19ea16dc6c285b50c7618e4547832108f60e52190c02517a22ea406f8cf5151e16dc23d80df19ea16d431d86391a5a0d9c6c2921d07fe0c84199873303c613b2190c0df06ce361467a85b50b6e0c84435897c872b0d9c06f8f2d15ea0ce418784ed079a0ffa1c6ca891795095e83c87b5101e2bb426f80830a0615a2014c029005a095a1c4c1d906ea0f54201844f11463cf21c1c83b146d0e06102863311b616c446c437f844e334c21043778f92071a1aac093128d057e2c985fd09ae1a1425b86c7060e07440af8018867f034c873801885eb28fc4f48a3519ca4802179c3710b22162c2e28dd485af3c2454842258612516a0b2c47307fd037600d8ba881432dcc06f8b4080eb13fc4d5401b804a0b5c112807504b605c42d7801b08da037200dc8a11ea634e422195c10712006c1a2904303ae328caaf401b87ce504c1f495510a0e006c0b280a129f612a206ec5af044a01d44508f531a7246ac1d995c107120b5c06e883f00861e041798fe9141a07e41a294130a1e14042c1933085e716bc112807511423d4c69c95c104b605c452d8f751c8d0b5e11285af00ea340413b42298032162c33e95d4844b009411280750b5e3d4c3889160844b037403a825b02e216bc41f8229004a110c25f8224845301d412d85af05e5037603a8c21107e16bc03a825b0c12037416b88a1150608a4038814d02e108a612d8a571c0103766a8841480eb037403a40ada4a2431203ac229015a16bc744807485af16bc19b42298b5e09dc2d7817105ae0bd4114883f066e089217ac0ad0c620bd452d8a591fe634b442383c118b6557a17ac2d705ea04140b8886507ee32d411c909300490b5e05685a300e903967a98719077502b62d78277004a039405682178bee20aa056c217107e012c0b885af015a039210bcd3f01cb16bc0728395042e009409a8f52842f00945ed85a3177616bc2218071009605c43b18b99065a2a4c2e48ff1020a16e431d8639042e21942d485ab07922d5c1018ea0842f1d8c52d8a591fd23fcc1978d2d0dca16dc16b822081cb009410b80e516dd0bee6418276842f085c6dc85af02e20bd4012844300e205342ed8c86842f016459e8b99042e224217ac5af04ed0bae1e585a88037424c33b867b0c4a006a161c42f169d01ee136825b01da01ea136c0dd05d609b412c8c8316f20b0c38e8bb526aa227c5a391c301be2f146bb94bf05ea2d84540836305f60c346fa43378886009217dc335129a36a44a085cd26e242ba17acdc505d50bce2d5807a85d70bac06e85a300f50bae136802501ba2ffc16180ad888616ac05642c381ba0b0c03d42d7a5161e4a167ca3309a90b0e16788a104da16ac16188011d9d0b3e13680dd0b561a04161c2c324ba09b47a982cf257e424a167d5c105870ddc1368f53190603745ff8bdf1fd608a42d19093178a032c11c835719360fdc0878d67092a1bfa15cc62909a9096606e826d04b10a8666a82a085671e4c37442a189a258ca14fc57b00de26ea13bc0dd04b33d4c03d411183e208f2082c259020a044212cc26d022221747d790e0820b0964082426d8b3a009212cc663122a43842ce8663122a4384167844300e209646418c4c84b3198c48a817121c2110c12c82cf0452076a12ccc2f0cc62454870844307121d8c12c83e92826141c13681650146566cb0a426d8cc62454870883f185e1d8c12c94130a0e0b3c84983890886152c84391750e963b1485293fe83b71544038410590ba43842978c2f000e52f442e90e11c7e076c36681050ec6048c98383891fc647f450f83f725e232d411c8abd01a209b420a861d1d16072a136c85d24fd09660258171185e001ca5e838904b21c5caaf8345039603440fc955704d7120468191c484b30b3c0258c8307120d14849820d03e21054394425592721352129c1810199092606c80e10fb108569d4949683b72f645df8667022305c406ec04b004902c6184871501621c12000c00101ba304c07a926881bb00041f58859200a0374158879081bb00041f58859200a197485485711a62533c06e811124d1066e8518bce82231d1c3a590350ac2076c00c82fb05c20cfc22540dda15234c43a3874b2a0233a2000d4050b3a2f4400083db022215c46988821146a3394124900505160374883886307ee0eda06ecd310ae2196c06e811100020f6c2ce8821147e27a4124862d179e213451e8a230336317c5cb8bcb16762a3c10a879506ce47bc43c42499a6215c40008821147a288c2ce90a91d5a1d3c89a419b96ea2db46b0874f0335) (ReplayFast.packedGroup 6 0x2144128a371a5a0dc40788345069253741e0848b108a211c316859b0256026c3a780430ec6141453b8bce82572ee40128bd11792005c4128a371a5a0dc44b18b8322aa53742898a35023a0b6c0ee8017004a2f44547821b04722f2c3b78ff70d961084250947509fd03c608e80f081ff0dc42e2844b0cea06acb0a408586e2021483d80f1068903ce0128bd106e2005c026942f1d56319c10d8a3f179a35bc09580fb06ba1714284874a81e30dc404e81f10b360b6a042c37116aa03c402b859b28260f9c32a83c10a262cec07980d101fe027401183d517060dc40428b970916163478384f32bb20b6c38090be810b144c07f86a10b5e005c0128bd1151e3aac0268a37147e34b46b7812f037e02145e792e91cf205d42c240ff8d4216bc00b802517a217ac2fe8bb9172e3aac0268a3f1ade04bc09580ff053639e2079c3710b360d244b8809c81e30f9c32a941303b203cc3008f630b8e122c69e4017804a2f441b080d300c6005c5d480f116aa0da459d81d901e618047e38f6326820af47ec8d3d282619547fe823b8b1a44fa078c0d300c6005c5d486a1004a2f445478821146e34b404f851301e2210c422891b054e0f245c18eb1071903c687480d300c6005c5d48361004a2f4445180f117aa088459d836916aa0bcc184809f104228dc06d8fe3102a1dd45e6422183b218040429413299d03c644583e4816722cc2688220802f03c45c1806301a600945e880b306d208ec5e788a305e60f945ea8b550612018c45180f11706034c18c8361004a2f445478821146e28d46bc8cf51a5a036c0198817102a2e5c38a874f08fa005c5e540db8f16036a11dcb55063200945e88a8f0fb61d8c95088210c7218ec51b8a351af234b4974801717961884a1f8873081a41248e2823b172d02ce41f80f1170616bc03180d3004a2f445478b3b059a00f44108bd5146e28d46bc8d2d19ca36a40598bcf0ec622cc1108845082e47145cb92ab17723554194cd7b09a102ce45180b2859b2cec0788b830b5e034c18c802517a208fc084836b172e256c2408fa11dba20841d18a370ede0f2452440f181a6018c078839906320d840128bd1151e0f542018a8917960b345e788a31c090b363658821146e35e4b178d2d0ec64a846af88450c760a9c3ee40f1804a2f445aa836907122cea031c0d306c200945e8883f179203c45aa8369167605145d4806310422f3c166802126f22f5487080c317710b3606980f1004a2f445aa8369028a2ea441f8b291792208451b8cf50b66391436e847b1a5a1db43b78a35151e2e0c8aa81cd87fe06a631087f2824b0f040924145804a2f4459d8bc9151e56ac07994cf1f8e54945c1941303e2144c582892717aa43844108a37146a28fc6b48d2d19ca27a47eb83a920d628cc2ad41258c623ec2078c02501e22f444108a371a5a20fc59488430ec62f3c3b6876f179200940788ba917a2208451b8d2d27be2f3451f89e9146a339451e8c5f19ea20fc59480d3151e211c2d986dd09022e5c0848fc124ae2f2c5ea8f6f0f520bd4150965311a503c60928b9701a608fc0128bc917a22a3c0a28bcf104228dc51e8d2d144603c45c1809f22aa4ba42898445128e15e43b192f11d820b3417b4145828a034c0928b97004a2f445e48821146e35e41b08fe3179a3f045e586cb1d6e34b411f8319151e0474ad5907b06d62e0c1e0895f22aa21143b78466828b0d84069925717aa07345c183d50806421460881a90ce904960698145024a2f3c92b8bd5039a2e0c1ea8403077208268189084839b034c0128bc906c22f445478821146e28f451a8d2d1fc6317c672915507522f348358fc11796050636587a911a504960128bd101a6027c2898bc9098616bc54780f1170620843b192a1146e18dc6bc8d2d25d2211421083c1131605040fc901481e3034c1b0802517a2258c201901303f21f1c5e540d386c200945e88b6d06ca0d9c5aa8b3b024a0ca40128b6d17a2082430280f101d607345e780d30e362f2c365876310420ecca4140d38c0a03c407581cd00aa034c2cf859b0b2e07dc26041cd8c0a1c8419f40eb839a03aa104c02517a210dc5e4802517a22e5c4108a37146a002c6728b8326f22ee42218bcf08922f548708dad08d6402c51982088893100c4468db3214a5062221d3790dde1f6c8cd89bf01390ca60128bd106c20d945aa836716760ca40058b830806404c5e589eb179e34b46bc86cb0ec61b9c193c32710891106331868517aa218443283f713d62f3c3ca922b179510e65c1800b065328dc057412597520494194443797962a2421b4125804a2f446f98361004a2f441b28b5506ce2cec21c8bcf19ea34b400581251706100c8098bcb104228f4511924b03b20f04420844f26da223c17895f717a9049609285b4887300945e889eb080610de0e18b82885f0c247254329975220fc594802517a237b40128bd1149a211c1948df6885320b459d43a797aa222c1d34423804a37845e8441f9ad202ba083c6cb004a2f441e0841f16da041ca41441f8d9600945e88ef3004a2f44365832710460ece31e8a3683bf077c3ff41e388321ef488c813b036a0eca060c02517a22f3c84082a9151e119c476841d136e0ffc4d3874f104a28f44d08a3719ea1a8441f841f0eb21b7c2db8cf3183a078c060887309da038c2118bcb0f5e)) (q (ReplayFast.packedGroup 6 0x34c51b841108362e0a069c017072d017e44d856b0fb600ec0128bd1000e2db402f8b3b06ce034c5aa8e8d17aa208c8c78a3707b635e40ba81ab1f3611445e681d720ea020a069c05f1676226c01d800706f2036c2c68059025634ac0698bd482570de406d808105fa08bc522826481b7226c6888e7f089a075c38440d3804a2f440038b6d06ce226c2b587db0076160c2998527003207443a28453105220c41788cde80bf226c3ed803b004a2f440038b6d06f60764949844f1cfe39841ed85830b1a14cc2938bd517062e5c0a682fd00321d148768bcd046608ac5e585a5200e2ee201dc02517a2001c5b6803b06c2034c1b2836717a62d5459d889b081617140ec805f179e0304030856b0b06344413084550e9e0bc439f40c19136194c32c8a910cae0fb484d4061804a2f440ec86c51bde110202fc89b0612162ca7e805f044900ee0038b6d004a2f4406d8bd3018201845e7858b058e00ea030c0db00c1030606d80c1179e01861cb8bd3000e0e0c03040c1804a2f4406d8bd30182001ca7e874f033d036e2078bd501820fdc0128bd1113604ac0c28bcf29fa205c16b87731b862f342a1866301b6209c5aa8a350e2a3394a958bca830b04ac2078bd507ee00945e88185004a2f4427e8145913605120c2c89b07ee344421386570d8a198c6ac412b881e2f541fb812b0b8905d632b853310b504ae44d802517a2162c2c18bcf1a2205d2060c02517a2001c5b6843305be109406081b30812104c5c180190b162f3c0c2812b17a506ce5ea80c10ad6109416f8433004a2f440038b6d03560c242c5880d100e2d5400c9003080e2f4c5888b8283570bc40128bd1179e208c51e8a230fde1fb43a7876310622f4c42d8747055e2a42060c425086600945e8800701822f3c0c28bd30ec6067e4118a371a5a100c574418590aa0f744294175904628d40a2cce523fa27445e6412b833e344a060c2df07ee0c245aa80c10cc61a145ea80db804a2f440038b6d1aae44aa060c30916aa10c42158433004a2f440038b6d0d8e1b140c28bd3225628dc005806188062e0a01dc0611705001e0038bcf114600ec1f28bd4810b1b340128bd1002e208c51b8d791d6e34b45478bcd0086246474e8085274500ee0038bcf1146051400b802517a20bcc4118a37146a34b4672803b0612036ca7e881702ea1c540d5874317960fdc0eb923b20f22f3201dc03b17960514078803d16762d540128bd1002e208c51a8da9147a317c4d08a371a5a33d46bc80070d423744b2680c1025606cc5cb40c19752005c0128bd1151e2ee49da963507e900ee0a280f1175200f459d8b55004a2f4400b8823146a36a46728a3d1342350451b8d2d19ea35e400383190d422a3c37781b3172e04ac5dc93b51aaa58d48a3803b22fa4e8c1fa879f0752235a01dc017004a2f4454780c103fa091401d86cf18ad06ce0788ba9007a2cec5aa802517a22a3c240847d0b6e3b7420080d5136a26dc3c9841d1cde0aa49d541ab86120e1422640db870a036a0bac3c1282621142c8874f29f9046e3b6841c810b39bc48e4007800e2e0c20180cc800f00945e8814502ea2f5400b80071796208c51f8d6f146a33940d5886310ca1e2c0428671177204ac5cb811b287e2b545aa8b3b009a57f208dd43d027102163ed817517aa05140128bd1000e2f2c0d58017104628d4672886310621e2c45981b3073228dc69686a1151e02cc46f8ba90b920214a1f904d0e82368c04f8151081a140c08d808127a61d220d9c0171976296c6b4839683570dc40128bd1002e2a3c1fb83fb287e42b468d80f110462ea451b8a351a5a3394059853d1aa6006408c8bb8800f05140ba800717a905d60a2919d179a1d4c447802517a2005c1b8840f21b64c3c226414597a61e445e9889b1532325c1c582bf1c4504ae955859b024b169400b802517a20dc476288a903f207cc1ad835728ba319c2f285c5179a1bfc8678bcb0e9e3ac2079c02517a2005c4128d69107e2a3c5e48b290559033668d83df019a304201ec02517a2005c0788ba9104a28dc67a8125025604940798d3d004a2f4400b80f11752209451a8da919ca28dc6968371107e2a3c3168b2903b200f41c4863f17aa2e0c5dc8d551af602cc5e788a305e657241f1844e824b00945e8801701e22ea44128a3719ea03cc5cb847d16aa34f451a8da919ca28f46a08d2d06322a3c1e083d5024a21145c18847179218b431d803d0c7e2f545dc8d551af602cc5e780c105e657248be866307ea129c4308e5b0ec2286a079c02517a2005c4128a371a5a03cc770802517a2005c0788ba9104a28dc67a80f3025711942da40f3804a2f4400b80f11752209451a8da919ca28dc696883f151e18b4594803d07124aac1088bd517062ee45e78d551af602ca078c085028a02145e4837121a62d540788b97025607e40ba941301064d0404a82bf041e0344079809a82eb00945e88017010a2f245aa80f1172e013409581f9073e05d44128a3d1a8243442898081059207e40128bd1002e209451b8d79151e084c0ee81ab2102323c151837e83570a943b181b282eb209451f8d6f0b860a5a095c04d004a2f4400b8825147e35bc51a8ce5147a268451b8d2d06e22a3c1a28963069253741e08b8301a2144c4238d71025e03ec3528d7517aa21944308e4f0fe103c60128bd1002e) (ReplayFast.packedGroup 6 0x2f4c00b805f0c5a02e4362854303a241e47c98e412102156477940b98076198c05c8bd50f7e1a1205cc03b00b602145e980170f1600946c08bd0810b1fd43fb88a30efa370c688865903ae1144362806185da06ec2b3801880bf005c02d874f004a3d6c5e8405b80c218b402f8bd300b62e5c11b800716da021451b8d2d00162e0c06080b90caa0f5c4218195008503060128bd1000e2db402d8b97046e2d541b2859300761e2cb11860b1932198c12540b9975200945e88e57167502160128bd1000e2db402d8b97046e44ac5aa4061804a2f440038b6d00b62e5c11b8b5506ca208c0308bcb00b62e5c2c988a3227e017c5e9823716aa00ec0038b6d146e002c5c180b9010a057c0bc92b503a2073a042cb3b000e2db43458084817300945e8800716da016c5cb823716aa0d942c988a300761e2c2f883a71b061afa042c02517a22ea451f8d6f146a36a451e8c5f146e36140038b6d06ca00ec3c58a8f1772259c7288a9d0c7218ec07e88ad072901860128bd1000e2db402d8b97046e2d541b28593114600ec3c587b71f262f540e88d830d89017e0128bd1000e2db402d8b97046e2d541b285931146017c42d913f07820f6c59d8d3117062ea41868c9f0339017e316865315222ea41f68307000e2db40128bd11cae2ae459d405b800e2db40128bd100b62f4c0428bcb0d9602e402f8b55040a01843298ba919c23242030c00716da017c5aa8205004a016c5e980b917a2228c42d83c107b6462c5c1405f80b62f4c05c808517961b2c0128bd1114600ec3c5800716da018442d83c107b62e0c02f830d13d62cec7348a37147a361462f83331ac625a43454061800e2db40128bd10c5a194c0608ba91676120448f405f80b62f4c05c88a3007617142b3806110b6109c02f40b99146001c5b6802517a20d941b38b55167627ac0ec80c10b8a45b402f40858076001c5b6802517a23e4c042836506ce2d5459d840d13d5021602d8bd3004a2f44451800716da018442d826107820f6c2c88b83244246345aa4061804a2f44316865317521204590405f914641f4130405b804a2f4401d878b0d42005c02f8bd51046360451e8a3518be33940308bcb0f5e016a030c863034e1b2c7cf8f6f0f521f0202fc03b0f6e1ec45e58bcd002e00945e888230da6005c01d878b004a2f440038b6d0d4228dc51e8a350016317c6728b831b16538c37a8bb9093a0e9c6c08863034e0b543e0403b80be2f4c35080b9172e00ec02dc085179900ee0038b6d00be2f4c01d80d3146e002c5c180610206001c5b6803b00b62f3c02f8bd301722e5c0698a371a5a01842398d7911461a84547874f20f2211442181d708a20c245aa82052666471448d40b980c2016c5e7805f17a6005c01d800716da1a84547803316aa081406b8a371af234b46c2800b2c362e0c5e6933308e6040c3a780b90dce4614421881b10d6246a081d033076e515c02e874481af001c5b680252261018602f8bd300b62f3c0038b6d00c216449fc843880c30f04030874f00be2f4c00b802521022f42048c1d9167501861e0805b179e017c5e98017114600945e8800716da1a84547881506122d544118e79162228dc5c18d2d1b0a4fe44228513040a11cc8db8ed920e64eac2d8858480bf00ec02d8bcf00be228c04880d700c21ad4403845081af024402d8bcf114600ec0128bd1000e2db416b885b0e9e1dcc6e18bcd03ae1b34227845106c20c249378b548123016c5e788a3004a2f440038b6d07820f6c6888b830b221df440a830911fa2d5202fc8a300be344432b85910efa1b1421e881480bf228c02f80611b86201c82c40618b22228c8018261101a53da02fc8a305ae216c2a18dc280b700945e8800716da1f6c0488bd31136035c5e6806107320f6c02d8bd50d9a1d44418805f1de246cc4118d8103fe081c51b8a3511ba051470e846f19110186081805f81222f4c44d805f000e2db40128bd106ca0d9c5aa8b3b03b2030493b80608207001c5b68b83061a035c5e6802526e62f4206bc09115322f4a048c03b000e2db409580d717aa034c51b83831a5a2e0c80b8103243a0242081cf57033d035e8ce812a812304ac02f803b000e034c51b8a3d146a0e0c6968a2319ca36a45c19017030a1d3c3a287470356024442383c107720176148828b01ae0064281926300b90246547876907fe276c4b988ef083a361400b800716da1a8431688410b0a16bc0d980911466198c3398321034a2cec19891e314ca0c3c276810312d62e5a0d9d36b09a906ae148828b03260064281926300ba57c20c2cd2d108a210c0ba87951796061431c819f813a2ea20c2c3c10fb6001c5b686a1151e246c2d78a89076e098c9b68321167505d60128bd1002e2a3c43088632112215c0ba412b804a2f4400b87db000e2db45478bcd0ea604ac0698831146e28f451a8d2d11ba288c672921d20c63e2c8fe8efd079e0564168908902eb10743538f6c82b31ce439d86d90a2e152449e84f8825700ec5ea888f10e9017e3ed856b00be2f4c0958bd501a628f45118175000e017c5e980d307062e0c51b8d2d00761d8c42283c102b25904299902a82b315ac0038b6d00be2f4c0698a3d144600ec1c18b830ec61fbc1788a371a5a21141e0901700fe57c49b681591676167c1904175979a20c47fc412b80be2f4c0038b6d111e))) (q (q (ReplayFast.packedGroup 6 0x57e0ba8bcd02be2f3c3c8818d028a07c42d2418d831a2f540038bc9177243840578a3519ca36a42e880fb19a2346a0cec0bd0a35063600383eb02ea2f34854833d1106097c0c6926882eb00945e88821146e35e469681752c4e2f4a0bac02517a2001c0ba8821147e27a451a8ce50d9a2ee43978bc907d61e440fc90491de622643a78e9f10b62f54870862d1b5a1aac1fb81bf1a9d066e1ea8017107e001c0128bd1070e56ac1a38ba916523bfa0cac761054e42020c2c6350ebe3d6a045c88d011645e40e3408b911a1444045418189022ea20bac12b02ea08e42d2417986e22b5468d844b023219d20bacbcb0256086c0ba8bcf06e2001c0bc80af147a317c75d94e317aa1e2c4468fd30f12071a0bcc02517a2044c56a8d7507ee56045ea417583f6317c211412b86e22c145ea8dd30b8a0fdc1ad80af146a3394431878b02562f3491d8bcb097651c2095cb0517aa374c1fb837109722e0c0a28bcf0b8a51740958bcb02be018c5e9415f87d63c0a0a2c371160a2f546e985c507ee51743ed80af146a33948fe8863179a066c095c4bb0dfd04a659d91fd07ee374c5b680af146e28f46c28a23025600945e88b3b000e2f248fe83f71ba62db41b38efd0cda4b8c547823f06f212e45c18231116613444a181290fce1fb43ab852c825700945e88b5506d220a451b8d791f35041e60a8c7d0522071a07ec0371795007e07e840f003d02a600b8007179200945e88d5d1771018e0128bd1000e2f2454780170076208c336866b146e28f451a8d2d18be33948aa8084803f00945e88063179602a45e98017104628dc696801f01fa21ec3d88bcf0ec6041c42240fd804a2f440318bcb01522f4c00b8823146a339451b8d2d000e2f245478bd5242a11ac169923d1b5a111c3f88b828153001c854923d015e42a40318a3519ca02a46988bce81532f547b98bca810b34b4011c3a911a5007e01190332b6e06d40c0801e8047008c3c5866300c62f2c0ee8007170602145e780a90bb20ddc5dc80fd21522f4a07ec02517a2001c5e48a8f002e209451b8a3d146a34b40058c5f1b521a7c5b6896709da174407e84288153159c81a869a810b001c3d892cc8047008c13a81f3202e02142af8745015242a43a78b83004a2f445e9801721024b141e094db16d902a600392cc810b008c13a81f5051e018c5e5864303720d7a031c03700c60fdc0128bd1000e2f540428825146a33946d482d3247a173443384950f163bb2042c02517a2001c1b0823906b60b4c91e8b0c80c7404411c80fb06ae0d840128bd1000e0b4c91e8008806f001c0428037170602a4594806316760dec8de89d480c7001c04280a9165200dc5c1841900c604742f1809c8173209451b8d851a5a11cc10283ff15ea1e4ca4140a9804a2f4401b8b8301522f3c0428bd3002e3dc201bc02517a2001c0428bd3002e209451b860316da00940428bd3002e018c01b8bb90cc62f442078d1b01f60022042c02517a2001c0318037010a103c44183bd09b634cc0d78bcd179e353c5b68825146e35e405c82331f362d5205cc02517a2001c5e48883081e0ef40d78d4f16da209451e8a23036a292c5c1830d146e465c6c288750f1606e40c98a8f017229e41bd8b55167608c48a685f90e9e1d5442983c10e66187a042c063006e001c1b0808516aa035e11980b9881e220c79f809183720ef2042c007004a2f441b48b3b081e3d92031c007010a018c7c68bd2810b3e340128bd11a26001c5e98085046602445c18bc91a5a180c5b6840f01e240eca218ba9179a4e645e7408581222e0c0128bd11f1a2c145e9808516d9024624784191c5e31f43e58019012227541af81b108763172048cc7d091e1f2c00c8419207608e417781b10122346c5b64091804a2f4463e87b7179e08cc5aa8007091e1f2c00c8419207608e417781b106b20d844148193179a1e2c5e48a8f1f1a2f4c3a9873480c33b842d28239052642641a7405f8346069c2e8405b869e094c1df403b804a4722003c02517a200ec3c5805f0cc602445ea8061000e226c5e980171b01001e02d802517a202445ea803b00be159c331878b000e2db406b8287039e1f5c4308a5b1ad2208c0128bd106ca0d9c5aa80b91675035e06b802517a202445ea805f0cc600ec3c582ff05c2569c22940d7804a2f440488bd50076017c331878b000e2db40ec8b3b06ce3602048c05f0cc6016c5e7803b0f1600945e8800716da1a8433f868517720b143e687c917962f340488827146e28f451a8d79191a128c7cd80d6812300ec02f868505c221c4447800716da00945e8836106ce024422940d78ea2314c5118a09262e311c63d91a30a2a26c44d38949136a0bdc3f484c50af5017e02f950d17a9021600580171a25017e02d808517a62f3c3b1805e81830dec2ee4085810a226c428889b010a2a441f68852817308cc8764085804a2f44410874f00be2f4c02d8bcf00761e2c0038b6d146e28f451a80851af2288c67281d718262f347cd8efd23fa1f443f38eb3034e0b2c1aa87e2810b1d3c02f8bd31136016c5e7803b0f1628f451a8a2319ca0e8444d805b179e19645488c130cf22f341fb91fc80bf016c5e7803b0f16001c5b68017004a2f447ad8823146e28f451a8d2d1446339490e8845079e05d202dc03b004a2f440038b6d1146016c3a787f5010a) (ReplayFast.packedGroup 6 0x2ee402d8bcb01122f54030802517a200c45b680071792209451a8ce51b5202441868dad013728cc6bd8d5511ad02460128bd100b62f2c4128a3519ca022c5dc808917aa01840488bcf1dfa2f3404d83db0806292c1db903300ba02a47498744815300945e88091179e016c5e5806101122f540458bb900622db44128a3501362a245aa8ce51dfa2f3420183db076e0a445258da9151e1d3c60981550392395400c928b0a7a18a45198d7b09a9026e6728da900b62f2c01880071792463c4308dad04661e2c1fb870f1f0a29d2048c02517a2022c5dc8061228a125404893731799024602d8bcb011200c40038fc10f5e1dcc8e581231dda1d1c5c1805d1495022e0128bd100622db402d8bcb0136209451b8d8519ea35e40448bd500c220fc0038bc9151e02445aa812317064dec04587db1a622ea434581c9062216d487983808117001c02d8bcb006200945e8808900c22f5404881231706100c1ed809b104a28d46728bcf1dfa022c5e64091804a2f4402d8bcb0136209451a8ce506f213bc5cb886501220fdc8a7805880c3016c5e580070cc602248708061013700c45b6802517a20d841b2836716aa13a459d409180b62f2c0038bc9004a2f44042837904662f34a3e8bcf106215e4558406180c2016c5e580070cc6022491e406180c22f345d4802517a200c45b68825146e016c5e5800717922a3c366809116aa2a248818b8281231b346c28cf51af2081437491e308ba1f448d388aa8113220c9248da713bd0186331805b1796001c030808921c10186331805b179600c45b6800701122f540308b83010a052a044c8831f990216119909900c717149154061800e2f2486f83db0806022a02dc0850806016c5e98063004a2f440038bc900c202141cc86ef01122f3c4108a3d146a317c6728091179a1e34a71809b17aa3bf4afa846b00d719b4035409b87b6220c43a8e2f038e0b9c42a907104bd024602d8bd300c602141ed808ba0661692044c05b17a60184042800711320f6c12f81831629018e03184030109018e003805b17a60214031808b21c22ee4044802517a2001c5e48bd5179a479459a8a5b01f635a47408358811722641ed840910fe21d488c8ae50fee4152031cbb900b62f4c04286ef000e2f240128bd1104228d46728063179a47945ea88830812446c7174063800e00945e88bcf104228d4672808500b62f4c031808b17aa43843ea408b87b6220c2048e2f10ea312c88c4063804a2f440308ba91772001c5e48821146a36a43328a3d18be28dc042839900622db4547805f07e2432440e82d509a90186030805b17a602146988bcf01162f543ca8bcd00c602bc9bd8a3d146a317c67281fb043604a2045c3db1106102458a8853283e4012042c6cb170600c45b68a27015d018e5ea8007004a2f448708f5880b700c45b68439004a001c00b8bd100622db45e48a8f00b6018c5ea80d3146e28f451a8a3f1a5a317c6728d6f13d241bc235828908e6234c20e866d033226dc43283f703461abc2be900b17724dec59d812d099201347fb8fc916a901ae16a88d680c7016c5e7808b111a001c13993631c5e1cbc0f1405b804a2f44003803116da005c4118a3719ea34b402d8ba9107e2ca40318a8f00ee487467a897d0b6a1b5c36a824880c7116c423405b804a2f4400b8823146a36a402d80630f161e545ea83791102275463e8f512762198c07d85d11771018e02d823f00c600945e8803116da005c0038823147a317c5118a371a5a2f240358091243a41bc04240918aee47c2042c01f151e108441982c90f321bdc36a84ff0b3e02ea035c7630fcd018e0128bd100622db400b8007104628f462f8a23146e34b45e48a8f179a07ec3c681852b4a4874837893a80b700945e8803116da005c0038823147a288c51b88dd1a5a0e645e48a8f16aa018c10e821f00b62f343c681850ea61c9c07c906f088a173a02dc0630436100c377801f00b601ac1af859f022d01ae2018017000e2f240128bd1177241b45ea806b06be02447084063804a2f4400b8823147a317c0fd80611799016e20186ef000e1e2c3ca8bd518fa21d4031806b184e1a44148805a80d7432c11e89d51ffa0dec4984063880621d463e8db306be10ec11e81070d2d00f6155896d136a0f44035817702e600f2030c01f013900f62dd84810f4100c60af8bd3006200dc5ea803d179e01840788233287e05141fb80a880c3057c018803717aa00f45e78007179200945e88bd3002e208c51a8ce525c628dc6968d6902ea2f3418c8a8f17522ca417a82ad016643840308b82807b00c401b8bd502be2f4c0ba8bcd0632001c7e080f1007a03cc09290e080630dc40128bd102be2f4c18c800717922a3c5e580d3146e28d46b48d2d19ca018c5dc808517aa4384054803101e63d641568a3307ee03c45e786350fe22e0c46b83d50336064c33a88e4810b057c5e980d3146e35e45e58175179a09cc042801f01e2167c04d8f1326ad02165e98017000e00945e88b291ee1018e0af8bd301a628fc4f48a371a5a05d45e6800717922a3c095806317aa09cc2078d7515aa033408c8b3b170617648aa92e91486198c0e382c5045e22d40788b2880c72f2c0af8bd3010a0fdc2018063170502160af8bd301a628d46728bcb000e2f242358a3d18be28dc6968a8f019a2e0c8aa906b0109)) (q (ReplayFast.packedGroup 6 0x4320b9c01b101105c600d8c2a82c7006c294415f80363e720aac01b2b91051600d9510826b006ca9c412d80361842095c01b16bd04a600d8bdc824f006c55141258036185208cc01b17dd045e00d8bf4820f006c452410580362fea081c01b174103f600d8bc281ef006c5d940f380362dda078c01b168903b600d8be681cb006c39240dd80361cb2065c01b0e55031e08c8dca816328cc17240af805e3e84543407b8b161afc2a1825680e31a14a86404b80362fec5f88bf7176a32bc8d94027846a006e003859d004e0bec078881f017609b400d80af174e012c0828103098601ec09387630c3a2eac54380b100e23dac3ce879b01ba03945a880c70196211434f828905d613446d68a5b14be0cbc4f4884a8197040c0588071148e294467289e910ca4b6c46885a8815f01ec5648f2301f901ee083802705f6207c05d807b04da03b45d4407b800e012c08184c30c3a2ec459b8bab150e009c05880711ea601ec52d8a5914ba297c4cf8d2d144627a434f85a3020a2e9c30986af19e207045a8804d253e4484268407b9ea6168c02580270206130c082861310ca33c4142404b8096009cae0925d019609da025c07b003620fc01391ab04b61c646e283ee804f03c405c81710096009c12c8103098602c4038826d00362da45d49547145e0eea025c00704b21c448b0804b02e2009c07b826d00362da412c8135016203cc038402784b2242c058881f004e076c05d4089815e0222081c09102062e4c083c01b01e209b2081c0b9012209dc38b81031906039c20a410386fa501c136801b0e2e07b45d58103174e05c4058807116d2048c005823314b2334471341038bee0df464e8217246203f6136801b07dd03ce1c9814a81e303b4003401d803a2e7a071c64b000d037606e826c81a7168c00340cd84aa09f205dc0610173012c00340b582c6001a058c33701231674003408b80e22e32030c17117f9017611181e5001e146202dd37519f9004e00993e310d900ee3708df8806f108445588eb01c500c60d080258c4211ec3f9401f80ea13e200bc31109fd001e012806117a62f4400b805b1796209451b803116da001c5e6800b170635e4544961b16a9001e0188b6d00c22f4c012800717a2005c02d8bcb006e209451b800b170628d46728d2d17922a3c39789c917aa41bc01d808b003e21141e684451432023c02e86f10f3d017602d8bcb006e00c45b6806117a600940038bd1002e209451b800b170627245e48bd500ba18c451a8ce5016a28ca047c66d011e218200fc06100622db45e9802517a2005c4128a371a5a11cc0188b6d00c22f4c012800717a2005c02d8bcb006e209451b800b170627245ea803b179e1ebc3a78745146a339402e8b29003e1d1c0d58bc9011634b4837872f151e11144bc809107fa1e7a048c03116da01845e98025000e2f4400b805b179600dc4128a3700162e0c4e4803b179e1ebc3a28bd5146a339451e8d4114664384908855506762d5202ec05b179600dc0188b6d00c22f4c0128bd1002e209451b800b1706272401d8bcf0f5e34b442188470e9e0f043a2874705260174a2b408b80c22f4c012800717a2005c4128a371a5a0a245e4403b80c22f4c012800717a2005c4128a371a5a2f24976805b1796001c01d90e1179201845e9803116da00945e88017104a28dc696906f00162e0c5478a8926f62d5405c8b3a807701845e9803116da00940038bd1002e016c5e58825146e34b490e8bc920de2f540058b83147e27a451a8ce5147a35045478861146600ec0cc92c30d5e331c54484210fc22d544658cd3229602e4028403b804a001c0308bd317a2005c4128a3519ca2f54519803116da28dc696921d179241bc51f89e9151e00ec296841d0c6a1aa201dc06117a600940038bd1002e209451a8ce517922f5497182ce806f00dc0c98663000e01845e9801700622db45e48a8f01a628dc51e8a351a5a002c6a08ce5012208140458bd5051200ec8be847320de111430d409180622db40308bd301a628dc0058b8300b62f2c5448b54806f198c003803701162f5434d853d00b62f2c012800700c22f4c00b8bd100622db45e48a8f01a600ec6c08a3705b235e4696800b08e60a248378b83088a2864544937b16aa2cecb0d80b90f5900de003805b006e2f2a045c05b01f9018602d8bcb000e022c0488bb9015e018405290b080c3016c5e5808b01222ee4057802517a200c45b6800700c22f3c44c80b1179a1b3405d869b1f2603345aa83651046081472a8a370e9e35e466d8d310dd206045cb40cd86121c5484840bb9132022c0dd81af01760c2421a40bb80b62f2c0458091177202bc0128bd100622db40038b55024639545c1874f20a902c60308bcf1132016c5e5808b01222ee40578031000e1ebc3b99211239602c42af81231e2e2e0c20383db0205018602d8bcb011602445dc80af17aa00945e8803116da001c3ed806116aa463c1b28823146e35e47cd8bcd01761a6c2b3855f1916169205dc05b179600c4030808b01222ee40578bd50fb6463c0da8a4a80c3016c5e5808b01222ee40578bd500c202ec0428bcc81773bf420f8a5a815f49240e340918116016c5e580070b9200de01b86948117016c5e5802517a200c45b6808917aa022c5dc809106ca2d546f7805b1796001c5e48dad01530fdc91540918116) (q (ReplayFast.packedGroup 6 0x2edc44d8bf30d9a1d4411d882706c211a41b3910b04662d245c881150ff233fc4f689bd0d123bac0a3862d0d6108ee3668a37146a35e43fc8f9b17222a245b1414d97622dd45f6825d0c5a4dcc0bb837b1cae2d0a00eca99113605341b0910b048a0e2c048823b06aa208451e89a1146e33d46bc827306fa351c00e4355904228d46728a3711ba2dcc90c83a116c908ee44d836122162ec45ba8bed06aa0b5c1b386cd13da26f41198b43028e2e7c2409142828f226c38d823b00aa04dc0a38784829b2a640a6435f930a209451b8d7910360c5493e851b08f60d7c590414d87160e9c122838b0122209451b8d791b0a00ac51e89a119ea226c13983b306fa007600e9117039e05345ad910b03920dec050437d90360c341ba8b8907b62a2442d8b5b0e9e39521bac75106f9007600e9117183a2e742408e250a823a3c76e80d90f260dd200ec81b061a00721d9c825146a36a46728a3711ba2dcc90c8c4f16d6132c88b91fd19121014066cd7b03c20e9414e80cc84e728d45d7827316d21b343fc837c874f09145ba83a704bb226c366937302ee0c341bc8b8b104e2d741ed8a37040a216c6bc825c87570ddc51b43a795322fb21c5c245071505360a695a1223e132a147cbed0d9a3152105c20b0e7107ae22b8182818b1b2c60e401f8252049c07e818d051e2cd48f28cb1018a296c52c8ff3065e237487985cd01f21cdc25081eb003d0e8e6bc87d119ea1b3422e897d0622078c2db8325294d0a866728a331b5233d46bd90230b9a25f487984d511ae0c54189819d05ca2304150811f0d5d00be10081a0805b208451e8c5f1b5e28d467286cb0cda19ac4318c1d05aa0c3446b402b805e00ac016935914f5019e06c8066873f23746bc839f188d0e866448863074a445a1cfd1a30d050e5e6bc8cf512fa15b437543958d9a2eba14fd2f5053d0bfe1c983950f8a0bfa1cac39311aa35aa1c9c4b50271057638d815c86af0d5c07e438d89aa134420e869d09064302111c5230a4a16ca0f3c1e704450e0e5f68b7517161b342a2438188f624221bfc6cf03590df651b8a3d146a35e446e845d144633943e8833e86ef35e467a897d0ada32421bac06710150a36365828c833b36a494885d10a8218840ce435f9dba19021abd3b501e100764108a3519ca28f45118a3711ba35e41ab8c1d003a3c14192854086af1b9c10381ff06ae0cfc5ce8e6f175d0cfe77e91fd0f1e3acc0d3833e86af189c5d841e98d1207a200bc30f002d0d565c5911117d90d3e0ff93aa869312541ec40b5816a05843da433f819a322219ed61917f10cee26c892a813b166c04e8151045708ac16d433784720b6a199cc2f23fa2efa193c15f0232040c07b81631c7a1dea190c2410596504c18387770d761152133c26504ce1c8402c42c7844a1d2a148c3d505be15cc1638291003102d60ad830b218e02d2185c2310e890bee3b782070dcd09668678258826f226c17d8137227e1634688425985165564163825929610c0e319862f07a6119c4b7422d845a380a16fc7c305bd0bee44d945b10b60c0c54842f790c222ec35442bf8dca1bb436882a703b909be02a87211ce20afc13742ef9af234b419386ec85db35e467a82eba71a471216cc1d905b21e0203ac07523450b8e3658795226d0b6644d82e30f0a14cc16c42e982b60b9e77b81a085c70c0c160945a85c34b8c83588b30aad0b7e11e874485b3226c54886c8832f398c33388210af24b6c6cb8a3d146a06cc5118da91f1217440cb88e713de155a16bc31906ca042a169c0fd06ce2ce2167c81317f10af685682bc859b094c0ba42cb8482092404142c989e215947d642bd8d320062157c25304960062154c23314e905fe01a817f1c610a9614b80188537228c12981d101a605d214bc58b04961b12148c16107710a3e0c69138819b0b440664285800e0a12058c0fd031a02c42e8428788060edc25c8ee3089a411c1d5428584aa020a009c255002509d626a89830d9a31fc28c845f1c11057e0af82750e9e2264141c85310a20954688427d8c66396213bc0fb0226408c07e40d581aa078a13ac1190ea2045a139d0511761033e16d80cf06b509b65e29145020909866d48ce50cce16d46aa8d7b1466194426a420184721472034c92705d22b52033c06704010196034806484bf1cbc17140c38cce030a12dc81b10d5087e201821e800f193c00342598c46001a0abc157000d056e0ad800682c3058400342558c9a001a129c67b000d092e33b80068493192400342458c8e001a120c645000d08f62858006846b140400342318a1a001a112c507000d0806290847880cb019412040298052080210fc37b1e79085e41f8d0883fb0f2417540418e2601020fdc379061507d61bd8c6883e71d644fc4097812e022a0f6ca8d020902be0578126835b00ac1244003800606b20f1c02f11550776016887283b7102c960401386ea004a060c5c50181059e3898166839f1c6c0fb41c786e258520ddc7b919b506e61b98b00836b063c29c41b39bf6049a0d8cce70115042e085812a835f3e4c00a41ab8c56001a0d2c687000d06868498006833f307c6c5413d822604f20cdcbf7201204120c9c35706e20de4091401b80364a1a0c6c01b1221061600d870c8307006c303406d803601b20c0c01b23e505de00d828282eb006c79b410d8036) (ReplayFast.packedGroup 6 0x25402f81e1018e132c5ec8bbf0cce37c41fb81970325031e016806b06e2169411c8201018e374c1ad80dd194e0fdc6f29470841f132c5ec8be32b062efa0f0c4cb17110446a1f8da3209a08cc1fb8de7292d03a601681e100271e4493483eb27c6304c7358013012a03a4107874b0a56505a074c09501d208c43a5406980d2044449340a9815208562e285dc80270fac9f180131cd5078601683710f2249a41f5801d00d6061c0698821146a33947ee83f701c6078445482da83c302541a9884f07d20d72071c3eb01ea038c735418786e202a42e280ff215a50aa054c095219e0cec1a9406b805a1e4410681a080cf0684069833680bf100c986405da87e368c042840d042900b602f802d00d600740338123047e02a4ab08e410aba208451b8a3d146a237462f8ce5116641ac9718af909a6129c33394bd19a626c45df805d1b5d02a62ae8821146a339405488651b5a0cca033c05f005a01ac033824d08064dec0f0930d2ac2061a126d5a116ca54a4366875105ae3bc20f0c37b039712e40cbc2390341019e016806b06f600740339561032e37bc43088630e7a56520cbc02d2ac2017c035840326f64c340c3c271104228dc51a88dd19ca3224ae14067951215745c495951e71017e016801d17b209342a38b6f0d9a39545ab853508062a249868bd704e2208450280f8805b01ac00e8067012200b4091805f023a208451a8a3f19ca36a44f488b320d64b8c2ae8187032e199c47a85450681065e7ac8bbd032e00320c3cb69146e23dc881405f847e0dec08e855d02ba208451e8a35147e26846728da913d222cc83592e309a2231c027805f022637640e541138466219443083f70f160aa438780fb092a17447d18b9480bf2e9c5c98667198e4b6c170402d812200740358067000e0dec5b281e100be2e1c0168f5880bf2dfc4108a3519ca4b8c51f89e91b52047437781132b2a2e046f88a33032e017c0064113904228f44d08113030e1f0c2e28350830f0e4c06e9045030d07865bf8821147e27a451a8da919ca28f462f8a3719ea35e453f81e1170e1e546d7885f12ea1574aca8b8110ce017c16a83fc83c32dfc08e855d02ba2e040cb8b7c836335ec46b406780d600745b78007170a048c048837b104228dc0d88821147a268451b8cf51af22eac549811d02ba2e6419691030a82389476e8067028d06c62728bd680d700740488821146e35e467a8d8511ba01ac0f081b10216048c015825d08060334986827104aa48646448b7284ab28dc6c28d79021600ac67a883f06ea02845ad81c91da2081440d85b513820c0a0d8c01d012201ac0f08821146a339451e8a23146e0a2cab0825525c657d416781b10b96260c1aa829c859f00740488821146a339403581e1051628f4511956104aa2be4afa92e3146e00b42e582cf13060a7212ac37907b6100c525903102b6112c568808305e209542a9428b904228d46728a3715124b8c14588b320d613544c1829d059e0d561b3839f16810b3e4108a3519ca41ac97188b309aa260c51b8d8519ea35e401582cf23420df41d18b40859f0e7c5d7428b97120dd45b241e1904228d46728a3d144628dc46e8d851af22f6459e8b6f175607841b382ce80d700740488821146e361467a8d7900d6042c091802b000e0972139c4032066068212ec10b2a52551c5a68b3316ca3cb406f828a80d700740488821146a0de412e8007146e33d46728355047e28f462f92e300d606c4459906b09a6334c1398367061a0b660628b3e84e72dc474b8c1d03ce36ba035c01d01220de412e8821146a33949718007146e35e467a83551bd208fc6c2806b0cda00b445984d319a60b64139830d018a0df459f4273a4362dc474b827328ed0df618691a101be4bf41e185d685b32cdc5b48bad1d220b62035c821146a339451b8cf506aa28f462f8d8510c221947ac921b194201ac59f830d01be39cc6fc825b18390d561bc815d010a0d54333834103962e9c8978b3886ab02a4432425d847e208451a8ce5147a317c51b8b3d16de2eac1b3845d04ba05745eb91070d9633b4a3b8f590f520b540d387fe867f0e748fe406ba5c602a45c38daf00d63d6216cc823146a33944598a3d18be28dc6bc93170d9633b46d787a90b520fec3ff87651b410b3e8d083a2853b0e7c5b941e197b209342a38b6f0fa2322477581e1067d0a2e2da881b11723952139c1e7183900b65c58b65170e1e540164259973a02848914007800e0f6c1748e6a800f001c12a8c1301060a2c12c425d904228dc67a8b9918c2448a06dc3790b0e163406d410babfe042a06dc5c501b5051e0a385b680f32cc45a5807916cd05362408541028f202c06c8792803b034c00e41378f1e132c623868323fa3bf4644911703c20b4414e83a5135d03365d78b691882527a00eca99003a024444d8e41019a2edc5fc8bc717d60b3c5f9875123122e941c58b7b028e209c2348367026e2d220a3cbf9146e28d46bc87f91f362e445b183792215033600e80912ac20e2c0a38821146e28f451a88dd1446317c6728da9029a2dcc6278b7116d6132c88b91fd19121e5c066414d9c82226c51e8c5f146e440c1ba8be3171236bc2018a4b2216086c1bd8e34828f55847208bc116ea2f940a6836105ae0d9c0bb8b431a3a2e7c09bc60b05b204da00ec38b003a2a645fc8b7b0122))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac032836306861ebc003810280db228c184837901ae06ba032c001030203dc07880df1146015c09583630686040c389859300e2205c40783070602388c3c380650a6e022c45e840300da0062038c8a31f2610340e8825302ea240c165406d82c20a6c7c782ca800b00043ed80051f821ebc085806d1d9e41fc4108a37147a28fc6bc8d2d1b0a35046b791fb00e201e45a88b371f222e4c2399333009a05fa03cc0011d9e2cb40858821147e35bc8fd8a351b52339451e8d41146e34b467a82c308e60264636820507fe35ec6aa917d09a101c60008821147a268451b8d2d19ea3b3c0858b6916622dac5b38b4b00f211f402696350902125424b8b190e1e1b0c10d942e80db1ebc45180078e26164c09090c315e249cc40785c5095e08e43bc907902a601140e8825303790016000800700b2017c7678005104228dc6bc806d16a2586c5d7406d8086208451b8cf5021642041e783a304b1017e18487151c59001e00081cf021600140038b51175e0e545da875924dd001e00081cf0216001c5f88b5b0142010c937881b0391001e0e7800700021b349378b61104a420451b83cd072e2cbc012cc05247e0c3c18881e2800f164c38988a30e9e06ecab6881900320c1c12981d1059605d2002c00116f2475c5b98b69008600045bc8b3114f6042c414923f228e42046338a37146a06546bc83ff0fba009485a4001800e0e2c0008a99000d0006044800501e6060405d8005022e000409581191f3627b45018917191209c4000812b1f3627b43fc805f011501ae18f8e8a80cb081418687f913da25346488f2d02060844078405d86f605f2024d1a70745007e33587a51b01001e04480b9000a0004094811700c2001c1f5879103f2007c48b815f023206047728edb10c603f41fb817900d6374a00fc00500c2001c000879103f249a41f5811701ea03b43ca801d01a20fac094866710c2296c7f48ff301c6139c07b4007800a001c00ec0d301f9001e00280f300c204a4000812b022e001c6378118800f001402e8001811200140008061003a220403840018122001408b804901da1e5436580d301ee00040af8119003e001406980fd01ee045c02480ed0f2a00040af9189020604641bc86cb047e226c06d910b011609141c5913f01e60c3488184e30416272c4fd84a304f609e41ab87ff02190006069800501fa03dc08b804901da1e54365812700022a64094818d1f7a001c250808b014e218417180f314b6297452f8315062604247f48ff313fa288c4f484ff01e243cc864806510de1082000c00501da03f408b8103000203dc54c8129031a343a024c09100da034c1bc815d000a00740308a89011606340948127022e03dc0b1811119ea16dc068926901e60c340244111933a272c52c811280db073c002806d01e6226c1bc910b01160c3454c815f03020244074c16319fd035e0e8840d08a5022644c82830efe370c1428e1880db226c098405d800e04d2024cd7919ea25f487991a7028d001605c8004803b3e34441840f10ea159c00e80491cf61f4c88c813d05fa49dc35992548093220c1bc840f1f1a21d42b3804902760d6200ec3791f1a022406b4013870e074c0778148800b01741f5801d00262fe4934879101a207e40748bb71042132c51b8bf319ea001407a849300d903d61b880a9030d00161f5836d050a0012074c79103f249a41f594cf01ea132c5f98c131cd6401415882b7219e03fa002c00510b21d3c036405d80262dec00e8bf910420444009801d00ba001ca96405d80262fe400e8be101222edc074837b023a2dec5558007022a048c5d280550aba05745e38beb00da1d3c0a1862d000e0dec141805d10b1050e4108a351b52199451b8d79262e1b2c67a90f3234e28fc4f48a3d18be48bc7d083c508f619a441e4123904228dc67a8d791556469c09140e980262dec00e8bf9169239a4074811197e61d4411d806c81d300740098b7b169239a451b8cf501222edc6c2836717f22aac003952d022a0de408880e902ba01b2091cc1d21e60532088c0df117249e2074cbb70d1253aa02ecd1107da10fc16382251b3245d4132402d8b8a0af2009c02d00ba0dec0bb80e90026445c5f640e9805a017400e8bdb16ea03a4ad1812305ae0f6c9bd821f104643345e081bf146a28fc6728da913d228cc4328d8d036103a6016801d17b608fc07481e115120e0a074c02d16ea017400e8bdb0aba43345e0811117ca208436580e9146d04461bd8a9f151205745c58b9f11e620845d88df1146a031e6aa819d0b9501760168b43018e0dc40bb805d16ba0da4088937317d9044601680c70f2201741b8817707d600740c3814280bb031c3c89269003a00b45ed823f041a017408881e183c2208202ec0c70f220834016837102ee49a402e8143818a2f92063c01d005a2d0c5ed8b75018e568c0038bed028639a451b8cf504fa0e8a063c02d16862dd47348a3506f205dc06391db17d907865f68a3519ca28f462f8a3711ba55845f2833d2bea2be423582d5034e09d40f287fe818f00b45a18b751cd228dc0638be50d9603a688180071715031e1bc802d168639a451b8cf502ba02445cf912f176101ae16e942a805b03a4016879103f20074063820f003a00b43c881f901d201ac04a805f018e153c0f085a503e2064a063c01d005a1e440fc80e900d6) (ReplayFast.packedGroup 6 0x3cc3ed80df0b6a18b41b086cb042203c41b1812b0e4208dc01983090e9e1e2c373903f2191037e365812701c2037c06c832b083a1ba4464894512b6078c028836f2c9a087417c825081eb03b4000831b063e0c74188830f0d9603dc0828d0501ea078c3b7928d0d5903d6000831f021a0412071c309072209ba029c007000a014c07b405d9eae18ec07080f51fe9014e03080ed01e603a4071800101e604140878001020a03cc085800109861b2c082812712fa250447c89fb14b227b44a687a91ede58bc20e88c909aa066402e80f101be3cb4097820500a503d61e7863b01ea16d2071c00101e60414071810f8ede0f3410384f481c703b436580f301d20004188830f020a017407880df01c6078c086cf570c76394a071c0e30b6d042e1e7863b01c247d207ac9c71fe6255c52683390dc62122074c00101fa018407686cb020a049c65880c1139627ec52c8d7b1ede1344074894b128229344f684731eae58bc1ff40e98d96049c18783110d1e060c2e983d908f60b9410289c51d1d038e73389c30e9e314c11b86e9040a04aa06dce091d7648ec16a868e818335e467a8d2d08ba25f42398f570622078c4bb85b68143310416b406f80de0ffc4dd84ed0afe11d424c84cc800f001c5b4800511ee2eb40509104816b1d3c1e080b528ad02860008bb5150e00d48ad408780de0ffc4c784ed090a0d3a01ac821147a317c51a8ce51ede1ea451b8d2d08e636a46c28c1d08ba35ec188868f11a6174c1ec82e5040a0d9401a40078172001a00ac15b20f202d2003c005002a001c01cc039010e1b2c0608820810f2a5c5cd848110422cb47128541146e18e406c8d2d06ee1e4c0b2403980022e8c6578be90d960ddc51b8026800f034c00a8007010e00140508038818328dc22e80788143208c51b8d7908ba37a406d80a10d9601e2050c60b0b262d643908055059200ca01cc007002a00e4043c36105ae10bc108818f046d00e6000800517d21b2c5e28bff000e00544138a37147a28d46bc845d12fa317c6728da92c7a35ec043823f069200e2043c0010d962a9c5b08a810d1a09a2003c4c3002a001435080d3000d01ae0008367104e28f462f8a3708ba361467a8d790d96037c5538c0524fa16dc188847b002e146c507892313260c146df824303ce49bc76882ab0ee1001e000806b17fe2d241b3800680d701ac5968821146e28f451a8d791a5a317c6728da91bd211cc003836705a62cfc6588d7b11a5001e4108a371a5a11cc22e807910361b2c9428007167d01e64108a371a5a11cc5968c1d0622078c3d193aa80d700045538b4717d22f141b380df0d96209c6028e51146e28f451a8a3f061e0c4467a8c5f1b5235bcac2963d276a11ec13480170a36243c4648053196604ba012c8a306120de406b82670f6a08bc04394fc802b2dec0028b7101a600045bc8a7b16d620846588a37147a28d467a8d2d18be33946d496351af6234c3b7842d1d61001605c80d3004a03dc0798005002a01ac0b181030f5e3f0409582050142034403c826a81433f0469e87af114607641bd9159027e043c00c80a10b66270c62991c500f31d3c03c40a18c5a0a5a035c06d002b009407b80f3000a057c0c080150142040c03580e8814300040828211018218b404583c70ff23f9a00ac0250302057c07b806101e600140508163072e2964071812b046606bc00a8fe521d9038e00081030302057c07b8105040a0d0c074832309e902860e78001020a04ac050808b0183228c108837b0182100c0da81ba81431fe44a68ac0804b02e40124065800242bc4f88b8e804b00040128bb5176e2da40508071104a28dc0058b7f01c601945d340e396d202844128a371f8228d46d48ce5147a35040368b9300022ed45b48d2d08e635e45438b511f224ccc839917d07fe489c19440db840a44ac51b8d791a5a361422e84731eae4ccc8f183ff03c60aca012c0d30049029e0008d8519ea35e45d18caf08ba02360008b611502131c8c28c9118a24e5c6cd8525055606b2044c825146a36a46728d7b07e90096044808d0142029c0128827146e002c7e08827146e35e43d780790e9e41e484083c105d22df4a9491c4814f01b4012408d811202840128001154e1cbc3ed8fc116c22a044138a371af233d46c2806d17460d0c64891c501c246dc11182ab0ff502260128005104228dc51a80d31f822d2c044836100da228c0ec8b6722b2150471280d10c5a023414b95b2811300045bc8cf516f633946d48b6b1af634b4b1a8d7900022dac5bc8a7b0f5e01b45b384810a823894068862d00f21d3c83c88450dda07541e0820303220fd40ab82c511460a9203cc2df061612f477681a080db1c4c0cb8af0804b00940508089004a01e40368043104e28dc6bc8a0d14764baa03cc005104a28dc696807912310226000802517e242bc04480a180da0b5a044c0010d4202240e78caf17460eac412408980022a9c5b08a81104e49bc9b98a370eb61d741878d7919ea361440286e90fd616c40bd8ed0804b0014410800116f228dc6bc8d2d004a24645b380798c5a0842002c0b9000901c60008bb500860e5472a8b51258a31045bf400581a60012032c7af1f820f842d282190472380a012c00116f2010c8eb8e6e800f209451b8d8519ea037c2db825b00490016451800501e603dc07880df00da)) (q (ReplayFast.packedGroup 6 0x32bc5fb8bff014e2f1406f85b706ee35546bd88b301b20ae2007c005002e003a019c825147a288c51b8cf5146a355414f91210111005e0e782d6801f0014003c825146e23746bc8a3500520004672800317ee2ffc09b8bf1039e53cc20181a1047240cc51c8e02800b00040018e0116f229ec5bd8b750ec600145b3882109024a8451b8a350c7218ec6bc8cf51a5a25946d485311cde448c8e288450da21b3c15382bf083a0ffc3ee86c3126e062496f80bf017a09fc5b585d11d321a8c1d8400580062dd40008b790ec6208451b8a351af234b446e8845078200046d48ce514f62de409b8b7305fe2dac6aa8d7b016609cc5b240038172001c00180f701e6003c07686cb000a040c0b1805322a50016007800301da00140308007025203dc07980330076157400b403b800203b436581050c6203cc0788363025600ec3c14035894a1bea019c0010d9604140948631024e063407e87071962488c4328a3311ae0e3c6bd400f800603dc00280350002001c002800300c20d8408280f7025218c407981cf02560d8c078806d029624640458a4d1b660cbc13b40078172001400180f7001e040c079804901da03a4000810502520184318803d214e001c01980f08093001400180f7001e00d60b1800100c204a4081810501e6049c46180fd006a00f6030812b0296294c045937b01e1003e0018005001e03da00bd37b0296022a007c0b901e6003c00b403b80020de41848721020a18c4079830d061e0c44045803b1bb616cc8d380f103c6015414c8e7080773fcc526803c802f00043ed8127020a04a426180ed00c2005c09586cb0c6203a42ae80f10f0600ce00083790d960414318830d061e0c44060808b13c627ec52c840312ba47bc7b781eb0bdd005e3658631075a081490f8017021625f4210841d125a278c4fd8a59119625144db8aa512ba38c43d084d50382014200bc30f062201740f189f2801f02e4079800f039e04aa007c205000201842618105025218c409387db00da057c0c08919149a291c5288fe91fe633944f486eb08f6120c318915d002e39cc8d3890f1372480c3d040038002003c5b48bb5104228dc0058b7f0142003c5b480051756000c5c987db00e21cbc05c8bb700022ed45b48821146e34b4239906f150e0a2420e8a15128a10840058b7f147e27a451a8ce5147a35046c28d7918822d447c88e3122fa4e5c026855b002e023c17a833110823d1a007c0050066000c00782d7007200d602f80590466185c0d7403380020014001800f104a28dc019803b090200a45f486cb06ed00ce0028003001e00cc014c825146e33d46c28d2d005100ce0028003104a28dc00780a71f822a24032400f80022de45b78b670c623892001c0010006003c5b48bb505ae31040e18b7e801f02e40028003001e0b5c0e78367006600d45f08beb0092031201ac003000a003c16b81cf06ce00d4024806b0aba0b62035c003000a003c16b8367039e00d40248631015e01ac4108b2d146e28f451a82f5116e317c672876f08d6234a035c63106121c8459f94bd01c64a144f18a5905ed0126318831f063636542da403595262cf45eb855d0d9600d45dd403380022ffc5f48b470d9620842ae8a37147a28d4a5f8bc518be33946d48d551be2440c7b781b0801f00045bc8b6f0c62208451b80331f55000e00180051756130c3ed80b9176e00045da8b69104a28dc696906f05122a1c239841d128a108466988cb07fe002c5bf8a3f13d228d46728a3d18be35046c28c4116a23e448be8e3105f201441278af50f26021c007822708d6234c33687ce807b211c48c80b51085000e002803d0986000c01dc7db0172209451b8cf51a5a361401d802988e600a44128a371036030201dc00117d203140008bff17be209451a8ce508d60c34024806f171e1cbc2e4937b00d62d1a001c0b9000a00f44128a3719ea34b46c280bb000611cc014cc050da200ea001c0bb00520014377803d098613bc0008bdf17fe209451a8da919ca28dca5f8bc5163a09b4519845d12fa35546bd846100060032014c005007a130c0148825146e34b42398d8519ea117403c803b8d9e02640d6803b066900a60008825146e36146658a3d1a8233d45ef8b61150211740e4833112fa3cb48f180e10d9e43cc3c98029054606b205dc0050175037e0008a89171d02ee01e87db00de4844024c0011036209451b8cf501822f7c0248bf080df00044128a3719ea351c40d8a3f13d228d40608bff297e2f7c5e28df11aaa0a8201ec00116f22dbc30c8825006700045bc863101722dec51f89e9146a33944ae8a371a5a211c51e8c5f19ea1dbc02182f514f61f6c0618b6b24222dc47b788d309a2455401e40258c7e157469e4007861a4dec0454005800e001407686cb01ee03cc019810302c6009405c9153000203b408281270d421f6c03086cb06ee429c085894119fe460c4ce89fb0c7227b43b780d9158632440ff806e804b1b2c07b8053004a02ea029c31d063e3412012c6cb01ee0ddc4fd8ac3133a0c3404587db00a60d0c7458d0502561d3c0af81f9080627ac012405380020c4418786cb01ee041409386a101c20c941918c0725a218e4526847300dd00ce05c8005000e03b4079806100a603d400086cb01e604144a089ed05f6000408280f70d9625044de809913da25f44fd892d0986) (q (ReplayFast.packedGroup 6 0xd140e3835303750486001804109ba04943898371040207dc02b8167109e071a07fcb3d1d4e2cda073c03100061c4c07383c1282642042c7874f00861ebc82540e78006010438983710402039ca6d812104260adc07f4031817200c20b7c62d123105a60018373045505964118d2f2a2505860018fe3171105760a4815780521f72097c0a304960c5c0d5407f8006228c1b8807f03ae09246ea82970b89036e0fe80898e16218a012c00325560092018c03100a61b2c0698049009a00e4038809100ba209c51b8a3d146a35e44be8ce51b52002e31086cb18be58f418a8d7b24fa31dc06d8381001500c6001837101a605740188a9717d62ef40488bad104a451c0618a37146a2f5c6968ce51aaa0ea46dd813b0b520224059886510c60b143d38be50cc62f8c45182f306421afc36281550a86074412b80188063057406986cb104628dc51e8a351af234b462f8da91bd200a40188bc701222edc31089412c5e36ec18a83ff03c632e44d381a91d7a13ec25084628063208c51b8d790d9634b40148de9146a339451e8c5f02ba034c7b78091006203040718dbb011100c60018823146e33d46968d790d9600a451e8c5f146a33947b7812f028648540ab804306e2056c45182f306120c1c19081611b76000c51a86cb146e48546bc8d2d005200c41ff4161904628dc90a8a3519ca35e43658d2d005228f462f812f02ae1d643a787a91ede36a44b28ba716a204ec46984d502d20f2c49c80831cf208940b7853b0e8a11c43c592d300160eba0a1cbbb02862eaa0aec0d3170e29fc5c08b910d96208c51b8a3d146a35e467a8d2d18be33940148f6f0122050c5bf415b80060bcc451837101ae1d3c02187b51029055e4118a371af21b2c6968029146a3d6c42290c10796246c23d81cc82a708f42b4414d87ee064a034c00300d23f1a0a5c3a9025d052618c8002828f092c0a2c58714c9050eb1a8088827b03ec7a8413b8ce20fec432413797762f5c5cc8bd91e1e067a09ac0b50092014c4a7804a826312b425885c50db504be696915520d60502091c8a3052e1714229411b88060054adb81a0822b2dfc01c80c31701044e3c58862800300040cd41118002238a03ec00100f9043e00095e8821b00040c2410b8002097a083c0010695041600085e880230004008410180021eea07ac0011c1503ce00090bc81d7000465740e980023a52071c001181d038600090ae81bf000487140978002025a06cc0012031033600081ec818b000481640c180020fba05fc001105d02f600089d88177000461d40b780020a0205ac001297d02be00093f6804f000401340a780020512050c00129d9023e00095ba811b0004a84408780022c7203cc00120d101c60008aa680df00045f8406b8002041a032c0010209017e0008b4680bb00045da405580022fda029c00117d101460008bde809b00045ff404b80022e8a024c001178900f60008780807700045b0403980022e3a015c76f023500a63b78845054e1b9a005c3151af61a3c25384d51362146c27d8462800b17f43898593000a002c32a82c10576205c7c981d10201005e00087db17e253b42f486831dfa47f4168854924e2069c492400b91461c4c002859325121952001c0910005001e0bd86e71d520a9c2c240058e2617f4108957500ae3e4c0b3902506020062001c0010006001400380b90289001e00380b90002001403081050006045c3b180f3001629347f48ff3002e03dc0e7810302c60baa00bc361039604d2003c0b9000a03dc001811700c2000408280f30ec6049c0058a4d1fe62544003808b02e6325400b81ef0b65001e0008fe9020a2a24003812b078212aa00bc63b0c7225447f98fe90ec6325424681ef028e28a2005c001020a1d8c92d884501160f042018007001e0edc4f6811904e2280c99d400780020414544800f0256586c08c40058002000c00380490006001c0028039001600a405c800106ce0b5c41781850d722084061855d181d002e0008003000a00e40038bdf17ee009c5f48a370d9635e467a93170016469c22e897d0622078c029400b817200aa003c0010dde001c5b48bb5007a00040038bb516d2000c5d88763000a208c51b8d791a5a002c42280970782003c06640078002000c0028039002e001c16b8a890386025a014c0290071005e00180050072001c16b81cf0075001e05c80d30006001401c8007002d00e60008b7916de56bc5ba40058002000c0028039009302e41f74039800200145da8b6900062ec43778039007b0d940e19422807300045da8b690ec62a1c3508f71104628dc6bc8d2d001611cc4228b7f079e31045a893330b09003e0d0903305260ceca834005817200f40078039000900f6001800f000a00f40008003001e001416b83670d72182c0ec855d01d63f0c02a80b701f603440b88df9092a11c427585870b1a00640fd80830316248201ec029005700044118a371af237a451a8ce5147a317c6c287bb17ee2ffc5f4886321c6218498b8f6f034e15341c691a111ad003e0078005000600ac16b8a89104228dc01d800b21f64704177403b8002208451b8ba3195e2fdc176854106ee11743b2876706fd00ae0078005002e00a40008003104628dc22e8d8519ea35e40258ba3195e021404640178002000c4118a371af236140158a351b52339467a80291746) (ReplayFast.packedGroup 6 0xc0488007007651540028361008208540968d3d0f72004c4108a3703423f8c77684d9092a431400880d88077001c0028361005b00b43dc84bb027100de01d836900bd002e0058c1c800f00141b08007006e017c1b480e10075020e3da9079102901d66bc8c5700e901ee3658fbd0946128403a89cb13f629642e890c9203621a203acd7911ba25f43728737062a0c4c03a4037800a0d8407d8007000a0d8401c803700d3034c09a40378fb603ec02986cb009a01c4028803700ba009c51b8a35147e33944f480d308d6012405a82a11b5900de0018109009a01a4a678fc7016a0f9c7ec814d1be1008e001822106020c1c15782cb01de2c240aa4007813e034c011800506c203ec06a80071042024400c800305e6228c065815b018d001e002809f06c2008c07d80d501a602440038019800603ec03f88a306020c1c15782cb010605d4073843d003208d406481aa800f05240488821146e35e46f48a3519ca34b467a88a30d4200141b0815b01ae210c422862d02f60f04003844d0c720fdc20585c510c60abc03d8e4102c2300c014897d0c420da418a803681f7000c17988a303b2456415786c504820b2ca0983070ed5027e04f802281eb000c00283610139027e0028361013e03a60748170818f28dc51a8d2d19ca21141e080c6813f000c184815b0d4216bc04f88210a2628dc6bc8d2d1bd2210c422891b07920a9c7588b8681d3000c18481d9085e048c120941281ab2d8c1b48b48818f205c7f2844c800f37a447b8006815b000c0b682b48047000c00283610046208451b809101ea1adc5db402381aa034c0028821146e28f451a8d791a5a317c6728de9015a00fc04880c700460da40a58b58815b034c4108a371af237a451a8da919ca28f462f8d2d012202b45d58bd7170a2eec6bd8dbb01b70ea40a040ad81a62084048800506c2045406d80ad046208f400185c503ea071c965960a815b000c85287b501590356069800506c203545eb8be1170a2a4c5dd8821146e28f451a8d2d18be33941d4813b028236ec0398baa81ab00141b080e917d62e443658821146e28d46bc8cf51a5a455401480fb00e62d2407a8bb7296a188406a85b481f7000c0a48aab047e0474084836b174a256c75b841c81d3034c002836100b60386039817081b728d46728a371a5a010c0188ea708d62eb2063c1151041016e0a4823f000a0d8408e836b12b625844108913146e28d451f8d791a5a33944f48de900e604548359155038a016c1d4841c80e702740014023a0d634b48aa8b3f14e611ac011403f96ae0da459e403380063c740e340318086455448c884501d218c4a078635079241ac5438032802f1ecc0a94005817200c4002803f00aa01cc025804d104628d46728a3711ba35e400b809100ba02ae0018cf51af20dc40a3874f238a200c891408791ba015403780e1020a47f41d2897c80e7001401f80390062000c02a8823009a28d46728091116636a426186ef06e2034c0248d530276188425384d5133201cc07d819706b501ce024805d00e2021c74c835f1b7a301201fc005007200c4048803f00ba209451b80eb0156000c4518cf506e2007c190862d0482041c2dd941300e502ae02e804b104a28d4069808980a233940268071009202d40638dac807f00c4001871302b100ce1ff85a90111007e06980da800b02e400f8033012200144118a37146a33940f481651af2010c67a8f5b02f600c40bc8003047e00fc0558862807f05240218acd0fbe11f40a1401f812200140698033104628dc6bc8d2d02ba00c401f862d01b6007a077c00311460e1c3b581d906020c1c14b844f003206dc129813f02aa03bcb0940db80060dc4179815504a6092c37c40bd8d1242e200fc043104628dc696884507920f2c6bc91d5146a339407a95ed017a1b3473780071d52007c83580db07fd057602191d5123221140bd8b890d9a3aa40ae408180061d0482681db013e1f0c04085030e92364414a8fc702d1059e87d8176806700cc002803102ce05e606e817282cf000c0198823146e34b40b3874f108a0f0401883850e82011c0b841778292210c422817b17162df45bf80770287120415f4033800a00c406980910066059c01ec00320f234f41b8807f025a004c09240339f8200c2002c0b9006600140a1803c82e7000c0acc371005d050e001803300621d3c1b881cf104628dc6968845078202a40334125866e0682054c00306e202a41a24033800600c40028167012204944128a371a5a28d467280d306e228fc6b791fb19ea35e426180431232544c0bd81cf02c20f240a186a102e600cc5b18bf3176e16f418a937280670f240bd8825146a339451b88dd00661e3c77e91fd073a0562019cbaf177e00cc5ad417397622fb414793730c420c540f140af9232544c04b80af281e0cfc99d4171800606841068ec482cf00c40a3c00305be17140cb8dd2824b000c0188387042a059c0018031070e08540698005024a010c41181651eb628dc51a862d1af233d4696816119ca47541e48147028704340578ccf281e22cc76d814282cf0b7c018412580060e1c10a84b3214a0424a678fc707820f9c7ec86ff02c901e63898f931c6e409403c8301060e020c00c85371179039e45181d10599001607380311146073c002806d008642041e080030e260dc41008041109e)))) (q (q (ReplayFast.packedGroup 6 0x2e400180012b563104084800901d600144108a37147a35e462f80a100060134084804b000e014c08080d31f3e02da004c0b9000605240028109000256ac6208399104228dc6bc8d2d0012010c48c951323aa18ec31c87dd054e2832004c0030212001400095ab104228d46d48a371a5a33d4620823f000e016406980e32c6a016c09e8f94800f000c1ea80470521001600180010732001c0108005009a4dec1c48049016a009c6f88a3519ca36a404d40058006000400383872b560f540028d3d00460022002c00302920004003800507aa0e640208821146e35e46968de928ae005400889191c82004c95d400780060004ad5838707aa04242178c4100160094038804d01d601444108a37146a35e467a800700de42d4085875d03f20d34068826126f60122012c00300020f5408495ab070e10bc004c821005228da002c003000256ac1c38005004a00244128a371af2000c025805d00020f54003806f021607e41a680d10a8100260018001004201341cc937b00820e2402480b500a632c40048d811be2068c3d588d6804b000c00080052b560e1c1ea80251a7a209c51b802900470764451876b230e113c2038229004500a66968d7900020e6400381490086246410b91d52bda05eca0786cd00523adc3ee402580060004002838707aa100c1ef8041004a40cc83c8347029e04ca012c149104628dc6bc8de91a5a00041cc80431232390484080139d5205ec0ab400b80060c241ea8d1f081222342704007800600041ea801505cd001600180012b5604241ea8387085e31049bd8a89017201a4a2b80150086186409b40018172004c003800506c2000406a8067005500060028361001600040038091042a0294012804d17f220849508a37055e00bc3168d79028a02f2012c00b000a0d8410a8001000e009401c8027146e28d46728087005f051c11e803100fa031409781a0804b00040038013104228dc696800b000a0d8410a802501ba00ba012c0a503b2182c2c3802480631f0c11e8a68804b0abc360862d1232210c3a781468017000435080910026001c002811100160094071400b818220840d98a37147a28d46bc8cf51a5a268462f8da9001601345f58b6317f236ec1468d5f0d9637443b1824719720a7c39f400b904228d46d48ce5147a317c51b8d790062002c02940319a5a36ec0224001800e004c0488005021a000401b803f0056208451b8a351a5a237467280af028e1d3c07f8ea706d22d42000c091000e025c086800506c204740698821146a33946d480010dde085429e803100a2017402a80b50112012483588b3001900c600280d30122001c009882106c2000410a8a3519ca28dc46e8d2d021a02bc11e87c31e424aec1e080a88003043405f80e30182199c0618000805700dc72e83690769004e0158007007a073c4108a371af2004c02e80eb009602ac05040138006004c0028361005600f40e78821146e35e451a8ce5006250fc2069459275208cc0674031800650fc1fb9459010a00c408980bc8027000c0a4803d0056413429e943f07ee08cc009823f000e001408e8109004a0dac4ac895b12c22334027806d0072017c026406d800e208451b8cf51b6a34b46bc816700be2edc5d28bf92c6a11f4974841c80bf208451a8ce5147a2684431878b0e1e125402f88b309a204ec5ca9213174d017e5cf9213176100f6001802b287e1034a2c8007000a0d842cd803d010208ac9d4808d292e0d1c9ab83c103f24aec066405b8292208451b8d2d1af22f9403b84810ec60afc95d405981e62e9201ec151000500ae009823f000e00141b08111005603d40608821146e28f451a8d7919ca36a46f4803d01c60164029804d00171b2c00540598292208451e8c5f146e34b467a8d79146a58d40228beb17f2357c3658099005218840ee40459af237a46728d2d1aaa04ec05980db17c900f600181db006602b4072805903721692015c003029208fc08e8109004a05441b580e3018220844b081b3146e28f451a8d791a5a268462f803d0056014c080810f01bd00f65f58ba5051a2fe2015cce51aaa04ec04980b318ee2f92009c0030026001c086800506c250fca2c83f70056208451a8ce510c61e2c0928031a87a51c2015c0030292001c009810d209a14f4a1f83f7047e00141b0811d0aba0dac4b088211be228d405a9595185e339445992a100e6024c09d808e8027004c01580070006016407281b9034100ae0018007021a00141b080bf104200ac07186670002030c04e80c08057001c08680bf104228dc6bc8de9022228d4672906b147a317c69684c3047e17240ed80330a7a166c06080bb18ee129c26a89990056015408080df0d9636bc18281df275500ae8aa802b1d4d004e001855d000e042408680bf00b604d2003c091000e00141b08013005a5154018833700ae00dc01d8821146e34b4a2a801f007a05ba01dc00300da01e4051840d038e37540228487095e32f2018c00506c203ec009c007000a5154009804d01aa01044108a3719ea34b4817800306c208543dc80a5299e3f1c1e094131b22211411a874d0021004e04880070076515400280130072017401b8821008228d4044804a80270244003803b28aa00141b08013066e00fc0908821146e28d408a8d2d19ca017c65d8031007b00f40a3405f80060fdc4278d1a8027) (ReplayFast.packedGroup 4 0x34c07e807b0ce219bc03a89fb14b2593475d8967115e0fcc4c18315129633fc50392711909004e00880e88007004407d802500fe228c00180d301ce0064041400b80520004007806101da04a400b801301ee18c400587070039002e000800900420054069800b19a203f2010c001001e03b408c815f0036246491d8a4f07ee28241db827101f1004e00b80130012100ca2b82090045005e00780290002022c09480ed0d96018404880f70c62005c09583ad01a603f40c68707004e252c658906b14663fcc1978315062611dc13e80b0802f003c0008129012203dc318808b01da005c08180d301fa06347884017800200a4007812901ee18c407686cb00c20084078801701fa0634383802712962194622839b1ea9005e000800f0986004409480ed0d9601842e4813103b60694019853d0b12005c08c815f003624647ae8ca5149a19b41fb83f913fa17bc71384a708ae086c4cc803480530004093400f80ca00060698000800b0024007400180020024002801102d5001e003822c80470024aed80950045000e1908002804f0524156402585e6000a011d4db000500860848002802756ac001401186e2000a005cc11000500261ea8002800f083400140058006000400383890002001400380b900d6000c1c383d50806113413195da800f)) (q (ReplayFast.packedGroup 3 0x492006c0090002003c014801301ee03f43b18129031a18c47538027148e29447f9832f19ca35544f485b5204635ec355811f0019001e0058015000e068200ac009001e000400a8103012203dc7f081290006002c0178062802b073c00540138dde002e05c80030002029a004c0030002045a001c0010122000c0088009114601fc016802501f6515419b801900ae035c041803b064e18b400f40098002003c04880f7000604a4318800902c607cc08c81470e9e3fd4753400981220484001c0b90016000c08d800911460044143400380520004007808b012203dc00580ed0d96018400880030232057c00d80130256) (q (ReplayFast.packedGroup 2 0x60404880f701a6000c00280010012003c014800d000e018448b80fd260e354c09d91fd01662934527894b14120e9439c400d800a000408c4007800a010c00740058172002c0028003001a001c06e81730015003600084c301220184069800f00120004001800b0116001c3b1812b03120044006802f042a) (ReplayFast.packedGroup 0 0x5c800b0002068411c80110971000600280010116))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2896,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3791,Z856,Z856⟩,(R (R Z1559 u27 27) u32 32),Z2262⟩,⟨⟨(R u70 Z279 70),Z3293,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1028 u5 5),Z3912,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 Z1707 50),Z2415⟩,⟨⟨Z487,Z3439,Z487,Z487⟩,⟨(R u96 Z1198 96),Z3988,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1880,Z2630⟩,⟨⟨(R u70 Z667 70),Z3623,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1410 91),Z4080,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2038,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3828,Z911,Z911⟩,(R u91 Z1579 91),(R u105 Z2309 105)⟩,⟨⟨(R u71 Z311 71),(R u96 Z3309 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3932,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2435⟩,⟨⟨Z533,Z3498,Z533,Z533⟩,⟨Z1274,Z4008,Z1274,Z1274⟩,(R u6 Z1923 6),Z2692⟩,⟨⟨(R u7 Z701 7),Z3656,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1433,Z4110,Z1433,Z1433⟩,(R u121 (R u105 Z2100 105) 121),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3178,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3864,Z952,Z952⟩,(R u96 Z1629 96),(R Z2353 u45 45)⟩,⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z3948,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2483⟩,⟨⟨Z575,Z3531,Z575,Z575⟩,⟨Z1312,Z4027,Z1312,Z1312⟩,(R u7 Z1965 7),Z2730⟩,⟨⟨Z746,Z3710,Z746,Z746⟩,⟨Z1481,Z4128,Z1481,Z1481⟩,(R u105 Z2152 105),Z2843⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z3886,Z990,Z990⟩,(R u1 Z1656 1),Z2381⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u71 Z1146 71),Z3970,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,(R u50 Z2551 50)⟩,⟨⟨Z622,Z3586,Z622,Z622⟩,⟨Z1375,Z4046,Z1375,Z1375⟩,(R u71 Z2000 71),Z2762⟩,⟨⟨(R u1 Z798 1),Z3758,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1514,Z4146,Z1514,Z1514⟩,Z2205,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2902,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z3806,Z866,Z866⟩,(R u96 Z1564 96),Z2266⟩,⟨⟨(R u7 Z287 7),(R u96 Z3297 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z3918,Z1037,Z1037⟩,Z1721,Z2420⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨(R u96 Z1207 96),Z3994,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1890,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1414 96),Z4085,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2043,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3835,Z925,Z925⟩,(R u96 Z1617 96),(R u105 Z2320 105)⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨(R u6 Z1076 6),Z3936,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1772,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3506,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1281,Z4012,Z1281,Z1281⟩,(R u70 Z1938 70),(R Z2696 u114 114)⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1450 u61 61),(R Z4114 u45 45),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 (R u105 Z2107 105) 121),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z3874,Z963,Z963⟩,(R u96 Z1633 96),Z2359⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z3956,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,Z2487⟩,⟨⟨Z579,Z3551,Z579,Z579⟩,⟨(R (R Z1319 u89 89) u122 122),Z4031,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z768 96),Z3716,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1490,(R Z4132 u45 45),Z1490,Z1490⟩,Z2170,Z2847⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3898,Z1000,Z1000⟩,(R u105 (R u65 Z1675 65) 105),Z2389⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u71 Z1153 71),Z3974,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1846,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z633,Z3595,Z633,Z633⟩,⟨Z1395,Z4052,Z1395,Z1395⟩,Z2005,Z2767⟩,⟨⟨(R u1 Z808 1),Z3762,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1519 96),Z4156,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2221 u123 123),(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3817,Z882,Z882⟩,(R u96 Z1569 96),Z2270⟩,⟨⟨(R u7 Z297 7),Z3301,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,(R Z3922 u45 45),Z1045,Z1045⟩,(R Z1744 u114 114),Z2425⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨(R u57 Z1226 57),(R Z3998 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z682,Z3642,Z682,Z682⟩,⟨(R u96 Z1418 96),Z4089,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2051,Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3098,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3841,Z931,Z931⟩,(R u96 Z1621 96),Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z554,Z3512,Z554,Z554⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2704⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1454 u61 61),Z4119,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2135,Z2834⟩⟩,⟨⟨⟨Z163,(R (R Z3205 u122 122) u125 125),Z163,Z163⟩,⟨(R Z974 u52 52),Z3878,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1637 96),Z2366⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u7 Z1124 7),Z3960,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1823 u44 44) u52 52),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3566,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u91 Z1356 91),Z4037,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1978 7),(R u50 Z2754 50)⟩,⟨⟨(R u96 Z775 96),Z3722,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1502 u32 32),(R Z4137 u45 45),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2854⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3902,Z1004,Z1004⟩,Z1693,Z2401⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,⟨Z1163,Z3978,Z1163,Z1163⟩,Z1850,Z2606⟩,⟨⟨(R u6 Z644 6),Z3603,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4057,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,Z2019,Z2777⟩,⟨⟨(R u65 Z821 65),Z3778,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1525,Z4160,Z1525,Z1525⟩,Z2254,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z897 u114 114),Z3824,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u91 Z1573 91),Z2274⟩,⟨⟨(R u71 Z303 71),(R u96 Z3305 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z3928,Z1057,Z1057⟩,Z1749,Z2431⟩,⟨⟨(R u91 Z519 91),Z3488,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1269,Z4004,Z1269,Z1269⟩,(R u6 Z1915 6),Z2682⟩,⟨⟨(R u7 Z694 7),Z3651,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,Z2062,Z2813⟩⟩,⟨⟨⟨Z88,(R (R Z3102 u122 122) u123 123),Z88,Z88⟩,⟨(R u91 Z939 91),Z3860,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1625 96),Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3944,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2474⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,⟨(R Z1295 u58 58),Z4022,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3691,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4123 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2142 u41 41) u58 58),Z2838⟩⟩,⟨⟨⟨Z189,(R (R Z3209 u122 122) u125 125),Z189,Z189⟩,⟨Z978,Z3882,Z978,Z978⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z431,Z3380,Z431,Z431⟩,⟨(R u7 Z1130 7),Z3964,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1829,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3581,Z612,Z612⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4042,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u71 Z1993 71),(R u50 Z2758 50)⟩,⟨⟨(R u96 Z784 96),Z3749,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1510 96),Z4142,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R u105 Z2197 105),Z2858⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,(R u50 Z1699 50),Z2411⟩,⟨⟨Z472,Z3433,Z472,Z472⟩,⟨(R Z1187 u32 32),Z3982,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3611,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4061,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2028,Z2787⟩,⟨⟨Z845,Z3784,Z845,Z845⟩,⟨Z1549,Z4164,Z1549,Z1549⟩,Z2258,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2897,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z858 50),Z3801,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 (R u91 Z1561 91) 96),Z2263⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3294 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z3915,Z1032,Z1032⟩,(R u50 Z1710 50),Z2416⟩,⟨⟨(R Z495 u27 27),Z3441,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u96 Z1200 96),Z3991,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1881,Z2639⟩,⟨⟨(R u70 Z668 70),Z3627,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1411 91),(R Z4081 u45 45),(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2039,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z3829,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1614 96),Z2311⟩,⟨⟨(R u71 Z312 71),(R u96 Z3310 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3933,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2437⟩,⟨⟨Z539,Z3500,Z539,Z539⟩,⟨Z1275,Z4009,Z1275,Z1275⟩,(R u6 Z1924 6),Z2693⟩,⟨⟨(R u7 Z703 7),Z3658,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4111,Z1434,Z1434⟩,(R u121 (R u105 Z2102 105) 121),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3866,Z953,Z953⟩,(R u96 Z1630 96),Z2356⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z3951,Z1105,Z1105⟩,Z1799,Z2484⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨(R Z1316 u89 89),Z4028,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1967 7),Z2736⟩,⟨⟨Z752,Z3712,Z752,Z752⟩,⟨Z1486,Z4129,Z1486,Z1486⟩,Z2156,Z2844⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z995,Z3895,Z995,Z995⟩,(R Z1661 u41 41),Z2382⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3971,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1839,(R u50 Z2560 50)⟩,⟨⟨Z625,Z3589,Z625,Z625⟩,⟨Z1389,Z4047,Z1389,Z1389⟩,(R u71 Z2002 71),(R u50 Z2764 50)⟩,⟨⟨(R u1 Z800 1),Z3759,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1516,Z4153,Z1516,Z1516⟩,(R u105 Z2209 105),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3810,Z872,Z872⟩,(R u96 (R u91 Z1565 91) 96),Z2267⟩,⟨⟨(R u7 Z292 7),Z3298,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1039,Z3919,Z1039,Z1039⟩,Z1730,Z2421⟩,⟨⟨(R u91 Z503 91),Z3469,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1212,Z3995,Z1212,Z1212⟩,Z1892,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1415,Z4086,Z1415,Z1415⟩,Z2045,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3837,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1618 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3937,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3508,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1283,Z4013,Z1283,Z1283⟩,(R u70 Z1940 70),(R Z2697 u114 114)⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1451 u61 61),Z4115,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 (R u105 Z2109 105) 121),Z2824⟩⟩,⟨⟨⟨Z141,(R (R Z3184 u58 58) u64 64),Z141,Z141⟩,⟨Z965,Z3875,Z965,Z965⟩,(R u96 Z1634 96),Z2361⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3353,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1118 7),Z3957,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z580,Z3560,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4032,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z769,Z3718,Z769,Z769⟩,⟨Z1491,(R Z4134 u45 45),Z1491,Z1491⟩,Z2188,Z2849⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3899,Z1001,Z1001⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u71 Z1155 71),Z3975,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1847,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3596,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1396 u27 27) u32 32),Z4053,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2011,Z2768⟩,⟨⟨(R u1 Z809 1),Z3763,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u96 Z1520 96),Z4157,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2250,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u114 114),Z3818,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1570 96),Z2271⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3302,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3923,Z1048,Z1048⟩,(R Z1745 u114 114),Z2427⟩,⟨⟨(R u91 Z510 91),Z3473,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1234 57),Z3999,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2679⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,⟨(R u96 Z1419 96),Z4102,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2054,Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z933 91),Z3854,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1622 96),Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2468⟩,⟨⟨Z556,Z3514,Z556,Z556⟩,⟨(R Z1292 u58 58),Z4018,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2707⟩,⟨⟨(R u71 Z726 71),Z3680,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1462,Z4120,Z1462,Z1462⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨Z164,(R (R Z3206 u122 122) u125 125),Z164,Z164⟩,⟨(R Z975 u52 52),Z3879,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1638 96),Z2367⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨(R u7 Z1126 7),(R Z3961 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2499 57)⟩,⟨⟨Z607,Z3568,Z607,Z607⟩,⟨(R u91 Z1365 91),Z4038,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1979,Z2755⟩,⟨⟨(R u96 Z777 96),Z3742,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1505 u32 32),(R Z4138 u45 45),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2855⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1006,Z3903,Z1006,Z1006⟩,Z1694,(R Z2404 u45 45)⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨Z1170,Z3979,Z1170,Z1170⟩,Z1851,Z2613⟩,⟨⟨(R u6 Z647 6),Z3606,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1403 91),Z4058,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2022,Z2781⟩,⟨⟨(R u65 Z824 65),Z3780,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1526,Z4161,Z1526,Z1526⟩,Z2255,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3825,Z898,Z898⟩,Z1575,(R u105 Z2303 105)⟩,⟨⟨(R u71 Z308 71),(R u96 Z3306 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z3929,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,Z2432⟩,⟨⟨Z522,Z3489,Z522,Z522⟩,⟨Z1270,Z4005,Z1270,Z1270⟩,(R u6 Z1918 6),Z2683⟩,⟨⟨(R u7 Z695 7),Z3652,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1429,Z4107,Z1429,Z1429⟩,(R u121 (R u105 Z2093 105) 121),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z942 91),Z3861,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1626 96),Z2348⟩,⟨⟨Z368,Z3331,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3945,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2476⟩,⟨⟨Z569,Z3521,Z569,Z569⟩,⟨Z1306,(R Z4023 u45 45),Z1306,Z1306⟩,Z1952,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1478 u125 125),Z4124,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2839⟩⟩,⟨⟨⟨Z190,(R Z3210 u122 122),Z190,Z190⟩,⟨Z981,Z3883,Z981,Z981⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u71 Z1139 71),Z3967,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,(R u57 Z2506 57)⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4043,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u71 Z1994 71),(R u50 Z2759 50)⟩,⟨⟨Z787,Z3750,Z787,Z787⟩,⟨(R u96 Z1511 96),Z4143,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R u105 Z2198 105),Z2859⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3263 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z3907,Z1022,Z1022⟩,(R u50 Z1701 50),Z2412⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u96 Z1191 96),Z3983,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R (R Z1876 u5 5) u45 45),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4062,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2033,Z2788⟩,⟨⟨Z847,Z3786,Z847,Z847⟩,⟨Z1550,Z4165,Z1550,Z1550⟩,Z2259,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2898,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 Z860 50),Z3803,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1562 96),Z2264⟩,⟨⟨(R u7 Z285 7),Z3295,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z3916,Z1034,Z1034⟩,Z1715,Z2418⟩,⟨⟨(R Z498 u27 27),Z3443,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1202,Z3992,Z1202,Z1202⟩,Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3629,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1412 96),Z4082,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2040,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z922 u27 27),Z3830,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u96 Z1615 96),(R u105 Z2313 105)⟩,⟨⟨(R u71 Z313 71),Z3311,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z3934,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,Z2439⟩,⟨⟨Z548,Z3501,Z548,Z548⟩,⟨Z1277,Z4010,Z1277,Z1277⟩,(R u6 Z1925 6),(R Z2694 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3660,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1439,Z4112,Z1439,Z1439⟩,(R u121 (R u105 Z2104 105) 121),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,Z3868,Z959,Z959⟩,(R u96 Z1631 96),Z2357⟩,⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z3952,Z1110,Z1110⟩,Z1800,Z2485⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨(R (R Z1317 u89 89) u122 122),Z4029,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z760 u32 32),Z3713,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1487,Z4130,Z1487,Z1487⟩,Z2158,Z2845⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z3896,Z998,Z998⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u71 Z1150 71),Z3972,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1841,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3591,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1390,Z4049,Z1390,Z1390⟩,(R u71 Z2003 71),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z804 1),Z3760,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1517,Z4154,Z1517,Z1517⟩,(R u105 Z2211 105),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2904,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3811,Z873,Z873⟩,(R u96 (R u91 Z1566 91) 96),Z2268⟩,⟨⟨(R u7 Z295 7),(R u96 Z3299 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3920,Z1041,Z1041⟩,Z1741,Z2422⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨(R u57 Z1223 57),Z3996,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3637,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1416,Z4087,Z1416,Z1416⟩,Z2048,Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3839,Z928,Z928⟩,(R u96 Z1619 96),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z3938,Z1079,Z1079⟩,Z1774,(R Z2459 u64 64)⟩,⟨⟨(R Z552 u44 44),Z3509,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1286,Z4014,Z1286,Z1286⟩,(R u70 Z1941 70),(R Z2699 u114 114)⟩,⟨⟨(R u71 Z720 71),Z3666,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1452 u61 61),Z4117,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u105 Z2112 105),Z2829⟩⟩,⟨⟨⟨Z161,Z3198,Z161,Z161⟩,⟨Z972,Z3876,Z972,Z972⟩,(R u96 Z1635 96),Z2363⟩,⟨⟨(R u65 Z405 65),Z3357,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3958,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z586,Z3563,Z586,Z586⟩,⟨(R Z1321 u122 122),Z4034,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u96 Z771 96),Z3719,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1499,(R Z4135 u45 45),Z1499,Z1499⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3900,Z1002,Z1002⟩,(R u105 (R u65 Z1681 65) 105),Z2392⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨(R u71 Z1156 71),Z3976,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3598,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1398 u27 27) u32 32),(R Z4054 u45 45),(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,Z2016,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z811 1),Z3775,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1522 96),Z4158,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2252,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u114 114),Z3820,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u91 Z1571 91),Z2272⟩,⟨⟨(R u71 Z301 71),(R u96 Z3303 96),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2429⟩,⟨⟨(R u91 Z512 91),Z3477,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1235 57),Z4000,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2680⟩,⟨⟨(R u7 Z688 7),Z3645,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1420 96),Z4103,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2059,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z935 91),Z3858,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1623 96),Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3324,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3942,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2470⟩,⟨⟨Z557,Z3515,Z557,Z557⟩,⟨(R Z1293 u58 58),Z4020,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1468,Z4121,Z1468,Z1468⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨Z187,(R (R Z3207 u122 122) u125 125),Z187,Z187⟩,⟨(R Z976 u52 52),Z3880,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1639 96),Z2368⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u7 Z1127 7),(R Z3962 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨(R u91 (R Z1369 u89 89) 91),(R Z4039 u45 45),(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,(R u71 Z1988 71),Z2756⟩,⟨⟨Z778,Z3743,Z778,Z778⟩,⟨(R u96 Z1508 96),(R Z4139 u45 45),(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R (R Z2195 u44 44) u59 59),Z2856⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,Z3904,Z1009,Z1009⟩,(R u50 Z1696 50),Z2409⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,⟨Z1176,Z3980,Z1176,Z1176⟩,Z1852,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3608,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1404 91),Z4059,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2023,Z2782⟩,⟨⟨(R u65 Z830 65),Z3782,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1532,Z4162,Z1532,Z1532⟩,Z2256,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3826,Z902,Z902⟩,Z1576,Z2306⟩,⟨⟨(R u71 Z309 71),Z3307,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z3930,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2433⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨Z1271,Z4006,Z1271,Z1271⟩,(R u6 Z1920 6),Z2690⟩,⟨⟨(R u7 Z697 7),Z3653,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1430,Z4108,Z1430,Z1430⟩,(R u121 (R u105 Z2096 105) 121),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3862,Z947,Z947⟩,(R u96 Z1627 96),(R Z2351 u45 45)⟩,⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3946,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2479⟩,⟨⟨Z571,Z3522,Z571,Z571⟩,⟨Z1307,Z4024,Z1307,Z1307⟩,Z1958,(R Z2725 u61 61)⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨(R (R Z1479 u89 89) u125 125),Z4126,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u105 Z2144 105),Z2840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3211,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3884,Z984,Z984⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u71 Z1142 71),Z3968,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1832,(R u50 Z2547 50)⟩,⟨⟨Z618,Z3583,Z618,Z618⟩,⟨(R (R u91 Z1373 91) u123 123),Z4044,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1997 71),(R u50 Z2760 50)⟩,⟨⟨Z792,Z3754,Z792,Z792⟩,⟨Z1512,Z4144,Z1512,Z1512⟩,(R u105 Z2200 105),Z2862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3291,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3908,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2413⟩,⟨⟨Z478,Z3436,Z478,Z478⟩,⟨(R u96 Z1194 96),Z3984,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R Z1877 u5 5) u45 45),Z2626⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4078,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2034,Z2793⟩,⟨⟨(R u50 Z849 50),Z3787,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R (R Z1555 u27 27) u32 32),Z4166,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2260,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2901,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z863 50),Z3805,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1563 96),Z2265⟩,⟨⟨(R u7 Z286 7),Z3296,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3917,Z1035,Z1035⟩,Z1720,Z2419⟩,⟨⟨(R Z500 u27 27),Z3445,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1204 96),Z3993,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1413 96),Z4084,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2042,(R Z2804 u114 114)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z35,Z35⟩,⟨(R Z924 u27 27),Z3833,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1616 96),(R u105 Z2315 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3935,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,Z2450⟩,⟨⟨(R Z549 u44 44),Z3505,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1280,Z4011,Z1280,Z1280⟩,(R u70 Z1935 70),(R Z2695 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1440,Z4113,Z1440,Z1440⟩,(R u121 (R u105 Z2106 105) 121),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z3873,Z962,Z962⟩,(R u96 Z1632 96),Z2358⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3955,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1803,Z2486⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,⟨(R (R Z1318 u89 89) u122 122),Z4030,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z763 u32 32),Z3715,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1488,Z4131,Z1488,Z1488⟩,(R Z2169 u122 122),Z2846⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3236 u59 59) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z999,Z3897,Z999,Z999⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z446,Z3412,Z446,Z446⟩,⟨(R u71 Z1152 71),Z3973,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1842,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3593,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1391,Z4051,Z1391,Z1391⟩,(R u71 Z2004 71),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z806 1),Z3761,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1518 96),Z4155,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2214,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2906,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3813,Z876,Z876⟩,(R u96 (R u91 Z1567 91) 96),Z2269⟩,⟨⟨(R u7 Z296 7),(R u96 Z3300 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,(R Z3921 u45 45),Z1043,Z1043⟩,(R Z1743 u114 114),Z2424⟩,⟨⟨(R u91 Z506 91),Z3471,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1225 57),(R Z3997 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1417,Z4088,Z1417,Z1417⟩,Z2049,Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z929 91),Z3840,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1620 96),Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3939,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3510,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1290,Z4015,Z1290,Z1290⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨(R u71 Z721 71),Z3668,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1453 u61 61),Z4118,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2117,Z2833⟩⟩,⟨⟨⟨Z162,Z3204,Z162,Z162⟩,⟨(R Z973 u52 52),Z3877,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1636 96),Z2365⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3372,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1122 7),Z3959,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1821 u44 44),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1353 91),Z4036,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨Z772,Z3721,Z772,Z772⟩,⟨Z1500,(R Z4136 u45 45),Z1500,Z1500⟩,(R (R Z2192 u41 41) u44 44),Z2853⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3901,Z1003,Z1003⟩,(R u105 (R u65 Z1684 65) 105),Z2399⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨Z1158,Z3977,Z1158,Z1158⟩,Z1849,Z2594⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4055,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2017,(R u50 Z2771 50)⟩,⟨⟨Z814,Z3776,Z814,Z814⟩,⟨(R u96 Z1523 96),Z4159,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2253,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u114 114),Z3823,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u91 Z1572 91),Z2273⟩,⟨⟨(R u71 Z302 71),Z3304,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3927,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,Z2430⟩,⟨⟨(R u91 Z516 91),Z3486,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1237 u27 27),Z4003,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1914 6),Z2681⟩,⟨⟨(R u7 Z691 7),Z3647,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1421,(R Z4104 u45 45),Z1421,Z1421⟩,Z2061,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3859,Z937,Z937⟩,(R u96 Z1624 96),Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2471⟩,⟨⟨Z560,Z3517,Z560,Z560⟩,⟨(R Z1294 u58 58),Z4021,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4122,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2837⟩⟩,⟨⟨⟨Z188,(R Z3208 u125 125),Z188,Z188⟩,⟨(R Z977 u52 52),Z3881,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,Z2369⟩,⟨⟨Z428,Z3378,Z428,Z428⟩,⟨(R u7 Z1129 7),Z3963,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4040,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u71 Z1991 71),Z2757⟩,⟨⟨(R u96 Z781 96),Z3746,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1509 96),Z4141,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2196 u41 41) u59 59),Z2857⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3260 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z3905,Z1013,Z1013⟩,Z1698,Z2410⟩,⟨⟨Z469,Z3432,Z469,Z469⟩,⟨(R Z1184 u32 32),Z3981,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1858,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1405 91),Z4060,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2025,Z2783⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3783,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1534,Z4163,Z1534,Z1534⟩,Z2257,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3827,Z905,Z905⟩,(R u91 Z1578 91),(R u105 Z2307 105)⟩,⟨⟨(R u71 Z310 71),(R u96 Z3308 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z3931,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2434⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,⟨Z1272,Z4007,Z1272,Z1272⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u7 Z700 7),Z3654,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,Z4109,Z1431,Z1431⟩,(R u121 (R u105 Z2098 105) 121),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3863,Z951,Z951⟩,(R u96 Z1628 96),(R Z2352 u45 45)⟩,⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3947,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1796,Z2482⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,⟨Z1309,Z4026,Z1309,Z1309⟩,(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨(R (R Z1480 u89 89) u125 125),Z4127,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u105 Z2150 105),Z2841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3885,Z986,Z986⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨Z437,Z3385,Z437,Z437⟩,⟨(R u71 Z1144 71),Z3969,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,(R u50 Z2548 50)⟩,⟨⟨Z619,Z3585,Z619,Z619⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4045,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u71 Z1999 71),Z2761⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1513,Z4145,Z1513,Z1513⟩,Z2203,Z2863⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3292,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1705 50),Z2414⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1196,Z3987,Z1196,Z1196⟩,Z1879,Z2627⟩,⟨⟨(R u70 Z664 70),Z3621,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1409 91),Z4079,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2035,Z2794⟩,⟨⟨(R u50 Z854 50),Z3789,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R Z1558 u32 32),Z4167,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2261,Z2895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
