import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2089087) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (lf 140750240579744) (lf 990912328639266970)) (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 15033573472) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 40136939708425) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (lf 5302214727) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3178861) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 121510599237829) (lf 69826438291503))) (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 1695879) (lf 3424547) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 1237139) (lf 3244363) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 7449960547)) (node (node (lf 4228128799) (lf 3506547) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 122060287918278) (lf 140203773485231))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14630838362) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 995415378645057692)) (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 15772475619)) (node (node (lf 972865490711134356) (lf 3359067) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 846776247694688404) (lf 136354475212896) (lf 846776247694688404) (lf 846776247694688404)) (lf 123709085556937) (lf 7584178277)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 17046757502) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12027628456416746422278) (lf 17114603743)) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 663629) (lf 1612345298024710182)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119913) (lf 15704490090) (lf 66524279119913) (lf 66524279119913)) (lf 14295916739) (lf 13429788193594113032236)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114325179) (lf 12765570287955625000986) (lf 15168323762)))) (node (node (node (node (lf 548871) (lf 210015244501054) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 15436128358) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 53332555817037)) (node (node (lf 253959) (lf 3522841) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 13422592072) (lf 3959840803) (lf 3959840803)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 990910679573217476) (lf 140203907735787))) (node (node (node (lf 73733) (lf 17249067249) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 10201653272) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235342531) (lf 105181121517887267174711324)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 499757) (lf 119856968712216) (lf 499757) (lf 499757)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 18143619751945) (lf 3211601) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 62128917192783) (lf 7181459499)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 122059885166742) (lf 9372026984762366017710))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 1106020) (lf 15503515811) (lf 15503515811)) (lf 117111478853827) (lf 69825498701915)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 126455112319016) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 15704342628) (lf 846776247694688404) (lf 846776247694688404)) (lf 8265082710607389065360) (lf 8389484645)) (node (node (lf 53328528793625) (lf 3408255) (lf 53328528793625) (lf 53328528793625)) (lf 1432179320012783646) (lf 136903762026649) (lf 1153054011731804336))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 13490512067) (lf 14967070927)) (node (node (lf 46731190509587) (lf 3440955) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124826914795126800) (lf 12080611380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027432139) (lf 128108608643271)) (node (node (lf 837756402579759250) (lf 3391845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405189058262794264) (lf 139654083887216) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1728659) (lf 62129856929895)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 122610379350227) (lf 25233924152)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358887615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 16107217008) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 16107315312) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142137864) (lf 123710025179345)) (node (node (lf 1252017190627065862) (lf 3342663) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550840499) (lf 136352864600136) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3309935) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 990909030104334484) (lf 132507192058063))) (node (node (node (lf 1122437) (lf 17249018081) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 6778806339)) (node (node (lf 10330320810210796666888) (lf 3227987) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661720085) (lf 131956025983066) (lf 33538661720085) (lf 33538661720085)) (lf 62128917192777) (lf 131407411962059)) (node (node (lf 10805829787) (lf 3539321) (lf 10805829787) (lf 10805829787)) (lf 11658900734477227884572) (lf 14564368537) (lf 9372022478413690945710))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 15704580202) (lf 31338833174565) (lf 31338833174565)) (lf 918844288368394372) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3195187) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 11275305000) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (node (lf 12013854871) (lf 17046683748) (lf 12013854871) (lf 12013854871)) (lf 6107603027) (lf 8389484589)) (node (node (lf 10805829789) (lf 3539327) (lf 10805829789) (lf 10805829789)) (lf 17114325179) (lf 136903761928345) (lf 1153054011328954544))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 1044931881915957412) (lf 12483436602) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15503794375) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 119859250413626) (lf 11879702697) (lf 11879702697)) (lf 14832771277) (lf 128108608413863)) (node (node (lf 2214830107) (lf 3539301) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 51132995624981) (lf 62129856897071)) (node (node (lf 6644129827) (lf 12483338298) (lf 6644129827) (lf 6644129827)) (lf 12819243169) (lf 121510733439131) (lf 140754200363224)))) (node (node (node (node (lf 1204359) (lf 140754603065534) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1089660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5570650179) (lf 53332555767885)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1187964) (lf 1417261) (lf 1417261)) (lf 128107668906183) (lf 123709890896033)) (node (node (lf 10671562903) (lf 3457353) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (lf 16040714443) (lf 1080992019110232232)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 14967054535) (lf 140203773485287))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 13422878792) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 1450129) (lf 3457321) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 10330428900450345582600) (lf 3424597) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464594523139899412) (lf 15033204832) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709085573325) (lf 130857656139946)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 16711885001) (lf 1657386792661942320))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 16644104312) (lf 31338833158153) (lf 31338833158153)) (lf 1630279) (lf 123710025195727)) (node (node (lf 12013723795) (lf 3473717) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 61029808365607)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (node (lf 11946737814) (lf 15436054630) (lf 11946737814) (lf 11946737814)) (lf 6107586579) (lf 8389533773)) (node (node (lf 10805813401) (lf 1106053) (lf 10805813401) (lf 10805813401)) (lf 17114325167) (lf 52233044189211) (lf 203416228479026))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 1843297)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 128655343566906) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (lf 34638576050203) (lf 1531274456545771540) (lf 61030076833839)) (node (node (lf 15235063971) (lf 14228168788) (lf 15235063971) (lf 15235063971)) (lf 17248526513) (lf 120410684874907) (lf 140754200363224))))) (node (node (node (node (node (lf 286725) (lf 69826438225983) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 819205) (lf 15235113123) (lf 15235113123)) (lf 1153025970829394080) (lf 999919527894007962)) (node (node (lf 253969) (lf 3408153) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 819217) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 1585320401457348688)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3195245) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 121510599237781) (lf 110620845065368920025317422))) (node (node (node (lf 1597603) (lf 141304358969569) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 15235326147) (lf 68725718556749)) (node (node (lf 1433759) (lf 3522851) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 102264782405656) (lf 4094042157) (lf 4094042157)) (lf 128107132035209) (lf 9445746397716005191840)) (node (node (lf 1302679) (lf 3260747) (lf 1302679) (lf 1302679)) (node (lf 33538930286643) (lf 136353669906516) (lf 33538930286643) (lf 33538930286643)) (lf 1712209) (lf 7449960523)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 122060287918230) (lf 140203773452495))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 15503532199) (lf 15033171975) (lf 15503532199) (lf 15503532199)) (lf 97926681079912863791333380) (lf 1008927826794610844)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 15504007363)) (node (node (lf 972861642219094152) (lf 3391835) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103366241173668) (lf 15033401440) (lf 103366241173668) (lf 103366241173668)) (lf 132505178579145) (lf 8389533803)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 10920724719606218145800) (lf 10200743953) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 98531217785703672605851654) (lf 15101321375)) (node (node (lf 1220629) (lf 3277113) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 128654940913716) (lf 62125695688745) (lf 62125695688745)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 120407194820755) (lf 3228003) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119897) (lf 139653681234026) (lf 66524279119897) (lf 66524279119897)) (lf 14295916691) (lf 13429734147099646853164)) (node (node (lf 1335331) (lf 10200743941) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 12765570287955624935450) (lf 2039929)))) (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 15704342533) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 385031) (lf 3162395) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 12101424440460528091144) (lf 1585320401323032608)) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840787) (lf 126457259802696) (lf 3959840787) (lf 3959840787)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3162479) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 8117540287063797563540) (lf 132507192090831))) (node (node (node (lf 172037) (lf 17249067233) (lf 172037) (lf 172037)) (node (lf 810742502202318980) (lf 11274616839) (lf 810742502202318980) (lf 810742502202318980)) (lf 8338874188302428700867) (lf 105181121531399715324264476)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 8560262138234951729288) (lf 1859683)) (node (node (lf 31338296188949) (lf 3244369) (lf 31338296188949) (lf 31338296188949)) (node (lf 33538661834773) (lf 14630551642) (lf 33538661834773) (lf 33538661834773)) (lf 53331750395977) (lf 61030076801099)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 15101272277) (lf 8855513644349823500462))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 15435874311) (lf 15503581351) (lf 15503581351)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 1053968771877191842)) (node (node (lf 50029859676187) (lf 3244381) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366241058964) (lf 16107044964) (lf 103366241058964) (lf 103366241058964)) (lf 8855378520966094717072) (lf 7181475917)) (node (node (lf 53328528777241) (lf 3441023) (lf 53328528777241) (lf 53328528777241)) (lf 1564859) (lf 136904298930377) (lf 1085498367650955440))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 127007083520195) (lf 17114587355)) (node (node (lf 46732801122323) (lf 3506491) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 139650057355316) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 128108608643239)) (node (node (lf 981871590655615122) (lf 3424613) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 16644014200) (lf 1531963) (lf 1531963)) (lf 14698569923) (lf 69826572574827)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 12819341489) (lf 122610379350219) (lf 25233924152)))) (node (node (node (node (lf 1204357) (lf 141304358756543) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 51133398294557)) (node (node (lf 647215) (lf 3440925) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 16643981329) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 123710025113761)) (node (node (lf 10268893331) (lf 3375433) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 13422788680) (lf 12148170915) (lf 12148170915)) (lf 16040730831) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 990910679573102740) (lf 132507192058031))) (node (node (node (lf 1220741) (lf 17248952545) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 12482723847) (lf 56628003266595) (lf 56628003266595)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 10330428900450345598996) (lf 3277139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608782372) (lf 136354072559706) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 101553310987325458780586000) (lf 131407411765419)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 12685107381) (lf 15101272265) (lf 1974385))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 16107044871) (lf 31339370061863) (lf 31339370061863)) (lf 954873085387358340) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 139649252048936) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 6778560549)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819161239) (lf 128658296356966) (lf 12819161239) (lf 12819161239)) (lf 5704933443) (lf 8389533797)) (node (node (lf 10805829785) (lf 57349) (lf 10805829785) (lf 10805829785)) (lf 1564847) (lf 9150593986187708924056) (lf 811091))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 1044928033423917192) (lf 13422362641) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13893165251) (lf 17114587343)) (node (node (lf 46732801187861) (lf 3162431) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 123157785346106) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 127008828350631)) (node (node (lf 1946378261) (lf 3359079) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 46734814781461) (lf 69826572574799)) (node (node (lf 87650737709102135901454371) (lf 13422362629) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17248542897) (lf 121510733373595) (lf 17181909224)))) (node (node (node (node (lf 1335431) (lf 140754602934462) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 17046683653) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6644392003) (lf 68725987057749)) (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 141302345474209)) (node (node (lf 1253527) (lf 3490121) (lf 1253527) (lf 1253527)) (node (lf 1466515) (lf 14227898452) (lf 1466515) (lf 1466515)) (lf 14966972615) (lf 1117020816129196200)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 14967054487) (lf 131407411994831))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 11342766243) (lf 14227767303) (lf 11342766243) (lf 11342766243)) (lf 55530505183301) (lf 1008927827197329612)) (node (node (lf 1712273) (lf 3506473) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 119307280507017) (lf 3473749) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608667668) (lf 126458870415456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132505178595533) (lf 130857655943338)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 14564270233) (lf 141303419363561))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 1015815) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 140202833862875)) (node (node (lf 14161207443) (lf 3506485) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 630859) (lf 61029808136231)) (node (node (lf 102814874558611) (lf 3473761) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752044182) (lf 139653412798566) (lf 12752044182) (lf 12752044182)) (lf 12470404363979179180050) (lf 8389533741)) (node (node (lf 123705863938201) (lf 139269) (lf 123705863938201) (lf 123705863938201)) (lf 17114325151) (lf 51133398278171) (lf 1859795))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 14630469649) (lf 58827831894059) (lf 58827831894059)) (lf 8486430125394151096454) (lf 53332690051153)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (lf 5436465223) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3506535) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 17248526497) (lf 999920078253867210) (lf 140754200363224))))) (node (node (node (node (node (lf 155655) (lf 210015244632158) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 1089636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140750240481440) (lf 1810525)) (node (node (lf 385041) (lf 3424537) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 1187940) (lf 129204361732267) (lf 129204361732267)) (lf 44535120437257) (lf 1585320401457348640)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 119860189937736) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 132506789404841)) (node (node (lf 85837127663781805736280084) (lf 3244397) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559987) (lf 119311307415701) (lf 110621361578709332567638062))) (node (node (node (lf 873787397950718084) (lf 17249067257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 774711505958748292) (lf 1187975) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 68725718556701)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 401453) (lf 109961363914776) (lf 401453) (lf 401453)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 14228095060) (lf 31339638579237) (lf 31339638579237)) (lf 53331750412365) (lf 7449960491)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 118761350283414) (lf 140203773452463))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 15033491552) (lf 11745419427) (lf 11745419427)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 123156577386536) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 15504007331)) (node (node (lf 972865490711134344) (lf 3440987) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103366241173652) (lf 139653010145376) (lf 103366241173652) (lf 103366241173652)) (lf 132506252353741) (lf 7584178253)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 136903762026697) (lf 132506789224625))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 10920724719606218129416) (lf 10201735192) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12027736546106338197510) (lf 140202833862863)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 630853) (lf 13208364209366475784230)) (node (node (lf 120409073901723) (lf 3309923) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279021593) (lf 136355548954736) (lf 66524279021593) (lf 66524279021593)) (lf 1794259) (lf 13429788193594112835628)) (node (node (lf 2617548835) (lf 10201636888) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 12765561280206010400794) (lf 3080313)))) (node (node (node (node (lf 548883) (lf 1720444884026638398) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 1477220814650114056) (lf 123710025212113)) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11289668610479358230546) (lf 128656283091016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14027448523) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3211631) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 990910679573217428) (lf 132507192090799))) (node (node (node (lf 303109) (lf 141303956250849) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 123709890978005)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 10201366552) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769480) (lf 6913040483)) (node (node (lf 31338296188937) (lf 3342673) (lf 31338296188937) (lf 31338296188937)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 62127843418185) (lf 61030076801067)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 14564368585) (lf 9372026984762365821102))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 15436144742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 3422773267) (lf 3244337) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 131952670539816) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 6778806341)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819259559) (lf 16643981412) (lf 12819259559) (lf 12819259559)) (lf 8855446076609906966672) (lf 7181475885)) (node (node (lf 10625473221738958618640) (lf 3473791) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325103) (lf 123709622395033) (lf 1153054011731607728))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 12080783412) (lf 128104447385737) (lf 128104447385737)) (lf 13893181639) (lf 14967070879)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 109963645616186) (lf 11879702701) (lf 11879702701)) (lf 14832738507) (lf 131407277777095)) (node (node (lf 981886983952629915) (lf 3457381) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (lf 14698569875) (lf 69826572574823)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 12819341473) (lf 122610379350171) (lf 25233924152)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 5570617411) (lf 68725718605901)) (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 16644186232) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 141302345490593)) (node (node (lf 10268893331) (lf 3408201) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 139651399532616) (lf 12148170899) (lf 12148170899)) (lf 13893198023) (lf 1117024664621465800)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 14967054547) (lf 140203907735759))) (node (node (node (lf 1351813) (lf 1157564758855909600) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 12483354682) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 1187977) (lf 3408169) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 50033081278531) (lf 7181492323)) (node (node (lf 10330428896601853558792) (lf 3375445) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782356) (lf 14630748250) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 101553901283135817486237712) (lf 129207851638955)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 12685107373) (lf 16711950553) (lf 7584211025))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 16107233392) (lf 31338833174537) (lf 31338833174537)) (lf 954875284410613892) (lf 12913153249393756454942)) (node (node (lf 14161191059) (lf 3391797) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 1603336999258325028)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12752142502) (lf 131956831289446) (lf 12752142502) (lf 12752142502)) (lf 5704933395) (lf 7584129101)) (node (node (lf 123705863954585) (lf 1105925) (lf 123705863954585) (lf 123705863954585)) (lf 1564831) (lf 1794139) (lf 811059))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 1044931881915957384) (lf 13422960712) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127007486173379) (lf 17114587295)) (node (node (lf 83417800140907063963435012) (lf 3277119) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 12483067962) (lf 16174686383) (lf 16174686383)) (lf 990906280989769924) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3408231) (lf 4093878299) (lf 4093878299)) (lf 34638576115755) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 11208532131) (lf 13422862408) (lf 11208532131) (lf 11208532131)) (lf 17248542881) (lf 122610245066907) (lf 17181909208)))) (node (node (node (node (lf 1597575) (lf 1153061708313116862) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (lf 97322144410151951708749891) (lf 53332555767837)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 128107668906181) (lf 123709622460577)) (node (node (lf 10671546515) (lf 3162443) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (lf 16040714439) (lf 1117024664621220008)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 14161600663) (lf 131407411994799))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 1008927827197329564)) (node (node (lf 1204243) (lf 3522857) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 720660063086346376) (lf 3490133) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517816152213) (lf 128657893703776) (lf 99517816152213) (lf 99517816152213)) (lf 132505178595529) (lf 129207784521898)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 12685058221) (lf 16711884953) (lf 132507192074449))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 1106044) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 12013756563) (lf 3522869) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 123157382692916) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 1612349146651181126)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465551376534) (lf 131957099724906) (lf 104465551376534) (lf 104465551376534)) (lf 1745107) (lf 8389435469)) (node (node (lf 15100813469) (lf 1187845) (lf 15100813469) (lf 15100813469)) (lf 12819325103) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 14630920282) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 53332690051105)) (node (node (lf 117108257235091) (lf 3359043) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686377) (lf 136351925076026) (lf 16174686377) (lf 16174686377)) (lf 6376005711) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3539303) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 104466222547104) (lf 999920078253867162) (lf 8389369917))))) (node (node (node (node (node (lf 286727) (lf 210015244632126) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 140750106263712) (lf 53332555817045)) (node (node (lf 647185) (lf 3490073) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142154308) (lf 12986944728738600452128)) (node (node (lf 117110136348821) (lf 3342661) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 123158724870216) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 121510330671253) (lf 132507192090855))) (node (node (node (lf 1089541) (lf 141304358904033) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 10200743943) (lf 810740302977712260) (lf 810740302977712260)) (lf 14161600707) (lf 105180088500219139439820828)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 368677) (lf 116558433779736) (lf 368677) (lf 368677)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 31338296188951) (lf 3178833) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638579221) (lf 139652204838996) (lf 31339638579221) (lf 31339638579221)) (lf 53331750412361) (lf 7181459531)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 122060287819926) (lf 9372026984762366017742))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 819207) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 53332690034767)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 11275108392) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 972865490711117960) (lf 3490139) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 99517749035156) (lf 15435874404) (lf 99517749035156) (lf 99517749035156)) (lf 132506252353737) (lf 7584178221)) (node (node (lf 53328528793629) (lf 3383707) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705567) (lf 119311307448473) (lf 1153054011731804368))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 761933) (lf 131407277777123)) (node (node (lf 120409073868947) (lf 3375461) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405154423310975000) (lf 16107143280) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1728707) (lf 1957999)) (node (node (lf 2885984291) (lf 11274616837) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 12765570287405265141786) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 141304358887647) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 16107044869) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 16107044881) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154248) (lf 141302345490653)) (node (node (lf 1237015) (lf 3260743) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 131954818023496) (lf 1482931) (lf 1482931)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 972894631594852500) (lf 140203907735783))) (node (node (node (lf 565253) (lf 17249018097) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 42336097181763) (lf 123709890977997)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 84626873552489231146975240) (lf 3162451) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 62128917192781) (lf 13355938164155175485482)) (node (node (lf 6375858207) (lf 3506553) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 16711885013) (lf 9372026984762097385646))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 15704342535) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 69825498701855)) (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 136350717116456) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 6778806309)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259543) (lf 1015908) (lf 12819259543) (lf 12819259543)) (lf 1728595) (lf 8389484621)) (node (node (lf 10625756950164884652048) (lf 3506559) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819325087) (lf 136904298930329) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 12482723857) (lf 792726454291169416) (lf 792726454291169416)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 1286173) (lf 3506533) (lf 1286173) (lf 1286173)) (node (lf 34638710399019) (lf 17046683772) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 62129856897103)) (node (node (lf 6644097059) (lf 12482723845) (lf 6644097059) (lf 6644097059)) (lf 17248542909) (lf 121510733439179) (lf 141303956185305)))) (node (node (node (node (lf 1597573) (lf 140754603065566) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1015813) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644359235) (lf 68725718605853)) (node (node (lf 1302673) (lf 3522845) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 1015825) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 123709890961569)) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 119860995244116) (lf 1532083) (lf 1532083)) (lf 14966972619) (lf 1117024664621465768)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 14564352151) (lf 140203907735727))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 13422362631) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 1319057) (lf 3424553) (lf 1319057) (lf 1319057)) (node (lf 846773498580123812) (lf 10201563160) (lf 846773498580123812) (lf 846773498580123812)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 10330428900450345598984) (lf 3391829) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 101553901350691461298487312) (lf 130857656139978)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 12685107357) (lf 15101272217) (lf 7584210993))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 16643981319) (lf 31339370061861) (lf 31339370061861)) (lf 954875284611965060) (lf 15101321435)) (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 1892455)) (node (node (lf 102815008792731) (lf 3408225) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752142486) (lf 136354877866086) (lf 12752142486) (lf 12752142486)) (lf 6107586627) (lf 7584129069)) (node (node (lf 15100813471) (lf 1089543) (lf 15100813471) (lf 15100813471)) (lf 2089151) (lf 52233044189267) (lf 679987))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 1044931881915941000) (lf 14227767313) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15503777987) (lf 9371954918371161129118)) (node (node (lf 83418980732527781374738436) (lf 3309887) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (lf 1695823) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3424615) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 1531274456545771588) (lf 69826438324327)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 12685025441) (lf 122610245001371) (lf 16712007896)))) (node (node (node (node (lf 1335443) (lf 140203706269886) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 139271) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 1433735) (lf 3359011) (lf 1433735) (lf 1433735)) (node (lf 368683) (lf 92369177608216) (lf 368683) (lf 368683)) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 10671546515) (lf 3195211) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 128657088397396) (lf 12550824083) (lf 12550824083)) (lf 16040845519) (lf 1925227)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 14966907031) (lf 140203773485263))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 14630469639) (lf 11745435815) (lf 11745435815)) (lf 55531042086981) (lf 1008927827197264028)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 109962437656616) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353743) (lf 1071985919098699946)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 12685058205) (lf 123709622493385) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 17046683655) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630151012419) (lf 15101321423)) (node (node (lf 14161240211) (lf 3178809) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 12080414772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1612349146651181094)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 14698586323) (lf 8389435437)) (node (node (lf 15100813465) (lf 1089553) (lf 15100813465) (lf 15100813465)) (lf 12819325087) (lf 12765570287955625001034) (lf 1728691))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 15033171985) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 117108525670547) (lf 3391811) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 12483264570) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449747535) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3391851) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 15235080355) (lf 15033171973) (lf 15235080355) (lf 15235080355)) (lf 140750240579760) (lf 999920078253801626) (lf 208915598639164))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24de3c48bd091eb16f43fa487b937622d2427cba7100919fe6628a06824f02541e4886d131e23d2031c22d0dc500060878127142600041b18c3511aa2ffc63289ee8003049c509810f13d60c3c1ac800106ca279c1218a0712d21f92000c1271426043c4f58c3f07ae286c1e1806313b600ac014800113a61fa44d289a7135a26bc4298849109a213c4e289371232221c4048139035a19fc08881cf10f626cc44c4c8b89fa322a62ec02f0056317264ac311190f0ecc1a14c8385fa0ff233fc02f005600a4322867f0cfa19242bf89fb13ee15942d185a90b5a1164651487192a6211e04a884710e131361d2837c988f14c43444c038fba1ce2244c565190d049e0878489024e300c3fa85b913e616d44ff802f00521fcc62689eb06be279c62d870f188e281a626c7f30fea16e44f985af13ee16d44ff8125005e00ac0148cc90afe24dc4248915092214c4507870f0e023132623ca0f140614c465e8c830921300e60185b50b5e16e44ff89f713e600bc015882f142e283c30d8c94983324dc4dd8956980700bc0158831104a20bc4ff8a171436283c60189f70c3615fc49b884912ae1a143228649197d300e01780290aba2f6c2d286450fee116460189f30a6212343448c93122d300e09287070e26279c1af8c4d13d512260878c190b6a16bc4ff89f709120f0c623893d109e236c6328c3f180627ba623c02f0056332a61cc7d70af512262d789f70b6a27fc2448a1b199a30e462344898b6a27fc2d789f70b7227cc017802b00523334664857f126a24dc4298849138a245440486450cfe192424489fb08b215942d44ccd805e00ac01481391106212449b8ccb8afe332630d8a16983330643fa4cc7883e11ea379c6f30fc122f63bf880490a3214445e4969934e21244b48cc5997a280a45bc9ab116d32fe65f85a299872dfc3ff4cc198522f8265fc56513f532f6017802d181932ee1eb8c3e96ff2dfc46b4cb996fe24e265bc76d196b1ab436e4cb38d5a1b8260cc82f1832285a658c6ad0eda1b7a657c749140531961e58c64995b090c37c4cab900e32a64e28ca790a626943f24ca58ce61e8c40b4ca3891227ca650c4710ded327e1218be8993b201460d8954993700b4015802902720cec64ccc891105325e16c80a8992b15fc29889390d16324e4258958992324f43ff884f13812e9e5d389c4991f1934646c689191713fc4024c8993762352643c6570b4532162a387110fa1320e48a8c81937625a263fc9af18fb257c4434c7b8e1a1fc263cc4710b4d31de226858898eb212c4d4488b9366222a639c7130fed31c6404850b100d31be188839698db02540aa8869111b26d444648bb91761242635c7e9183a2022634c7731009319e17e840498cb0c5c1ab4c638b821fd245cc84d1171318633484cb0c05317e225858898bb186c2bf4c5b8e121fca62cc6451009315e3c7881898ab1fac629c7ff18a3269c627c9bb137131262d787f6988f311c6244c39904a0f5c1ab835b0fbe092c61c4c4d93aa009c1878be9187e0b64126801f03ea0d0c1a383bf07de042c625c5af0fe931260e289d5104a0f5c1ab835b080a0c64166824c97eb00bc0158bf4988f071441283d706b6101413487f2988b15742d24c4387a22e2a620c649101130fe187835697e32fc41304c09981222e261ec66d0b5130ee17e8406987327744ea8c390ce619d40544c3993ba27542d484790dea02a41ed881c986f157c31685fc91bb214446e4c35909230ce4d387e898631fac4d389bb11aa0cda617c57b185b213c49e4c2b8daa30a62bd896d92da266449d4c27866e309649e8c2392be236a610c9bb126d307e5db88d8980f1db46034c1d934a306e4e389c49833283c3a98a02982f1b7460acbe31349304e33585a89823182c3ff4c0f88ba1b72606c6ad0da9302e48c8c09933226b2603c80717df2fbc4e24c0593aa009c18d8319004922c64d188b098072ffc4f54c0186f6239642988e497ff0c0c5fec02d00560cda5fdc47117e52fc65f888b8917722ec48dc84f12352fe641787f297ef11c437d490d934624325fac5510af52fce2ae85ad0b492fc642689ad0fd52fbe42989a50fd52fb63f58bc7978e23525f5c55113ed2fa61878358918b263c4624be786060e941994be591a62f8e4e3897297c310f436a4bdf8b9e1fd25eec3bd01012f6e2ae85af0b452f6648e89b312012f4e28e8bd297af1e9428e80a897ab0a4c39f4bd385ba02a25e8c821102d2f3e3628024979b1abc3974bcb8fbe0e2c2fe4bc992d22f1e4dd89a6978b26644bc4bc381c615e25e0c3e50cea207a5dfc5630fc12ef607183369767216c5d94bbb82ce17f25dcc4590a412ede426896c976b10f42bb4bb38eae01b25d8c3e1103d2ebe36087e0975b1e2440c4bab907600425d4c0eb0af12e9e4298934974b08b41ae4ba3863a0c7c0124ba1862e0e525cfc7a10f3e02a25cec869173701b45ccc83d10b91da63b486de906f20dc0084b978d8e133439e4b958d8e1b240124b9381e62e46008806d106e26cc42d4b8f90ce26cc4934b8d899619bc2fd4b8b86220ecc1cb4b738fba2dca5c4c4710b412e1e21e8b06970b004404a883b136a21a25c1c86901292e063a98b3e96ff212c4de4b7d9336271c4d24b7b88462de6210873696ef159c2b4802496eb046c2d24b7384861bea5b8c1050b1d) (q (ReplayFast.packedGroup 6 0x2a4467dc753153125ae4d5896a910b26ac4424c239b5e27325e7c8250fe926e641787f4910f221c54a868f137219e44188cfa97471f5c2bc49b99532221c54a806f00e6190c2d787f5105e365248bc9ab122d221e44387e4935316b46d24887910e366c54e8a991b2e2a4461180b9016e01bc0398605134e26ec4dc87ff073e26a43218dc5080d26a64d389bb13721ffc1cf89a91356272c2b280bb017202dc1fe83c30796201c53887671b3a1f2c536830f17460d1454481050e0a348453248878fd22a643028d9b153a269c4dd89b90ffe0e7c4d489ab1396379c611856500de01cc6e28643110e2a245d18a6d1b3a29c418b83cb072e0e540b38bcf0fc1354622c8d50979f026403889e1144a37725d1c0b9016e026403889e1144a0c3c1fe83450786040440387670eee2a345ca8ba2910f18146cd8a9d134e26ec4dc87ff073e26bc4af8887135226ac4e58d971522308c2b2868f017602e405b8bcf14e23674536830f07fa0d141e180e30b06041440385a31b4a29943b3810f14ea04d43e5804d0e0a29a25e7cc23062e0f2c1cb8a850be6059c3a48dc9179e2a346f4c7bb0e6d37166cb8dc49bcf366c54e8a991b2e2a4405d80b9016e18143f48de5934e26a44dd89ab1372272c3ff839f0f9a1d9c40383c30805378e0bd86849bc304041a24ba38fc21cdc39c84cd1745366e54c8d971522366c3478d97152220a440b4ddf8e6a0e726eec203172a0a5a6edc31b02d1376618b87e09aa3354439b4dd7845a0d526eac43d0afd374e3a48a8c9ba32e543f04dcf84260cda6e6cc1d1009372e65b8d6d1011372605d80b90e921f2c3c38a8c9b1b20b46c64dc7847a1be2611c68f184601bc039863f150a2a6405d80b70d4e1d4c6e2c8331521370e3b387369b830e7c6294dbf87de0d0a6dec3c306a936ee2588736932f26644cb4db98a62121a6dbc7e5198a15da6dac4591b6315742d04c2380de01cc6d885ab0c8124f649e8c23066921ae4358094982f305c3f24db398a21f926d8c06f00e618fa6bcc9ab13521fb25d1cba31af136be4cc89790db936b66a784b89b570254436898f113a07326d4c30f0fc1369e4ac868a92bb257c4ae4da58aba2e226d1c02102ce351a6d0c789103d367e3ee87369b3b0e943ff4d819b02366e3c48d149b330f8440c4d539aa62a326c6c753152127163d78736909304140a3468f8d1e2a5442487e490a72f443ff48499b1a2a6454e86450c0a02e405b89a5134e214c42489c5137220243ff83c3073e0ff26cbcd93153135863b68d7e8d1f363454e8a991ac2157432286050136025c51289e10b5e1fd434786770bd620bc5488d97061e1f846cc83ef187e04845ca87431519366651289e1068a04045ca8a850e822a326cbca99017202dc5368d97138a214c4db87ff073e0e941fe83cb14e1365e05c80b700e201bc40288091a9e1d9c3b683c3151a2a241fe86c10e7e0f041c487e09b2b2a446c9c7531509364634287ff1b1f313c4ab4d8d80de01cc330866b0c7d362e0a485e09b1311646a84d8381c6360a6c3c1010691361608d8c449b0710b42c74d81817602e43e64d5f9abe1f826bfcca9100935f63b3880492ef1db4402484b92ee212c4e588049af70c5c14a4d7986320a526bbcd6f1aeb324c3f24d738b721fda6b8c0f1066d35be29886829adb272c6b5c9ab12ed35a61098333183e2f826b3c0b7016a358a68ccd190fd5359636087369ac7046c0a24d6180e601bc32186570c81357e00f80210d9535761eb8818979f28944f086c3179d324e64989a89ab70e7c3ff4d5984260cea6abc213181935561b287ea9aa71e243e64d518ece1b726a7c76b1009338e6718be09a9b07243444b7d8fb22df43f54d4b84921bfa6a4c2490df5351e26886029a8b2fb419d4d438d961f826a0c7770db934fe05c80b5048609ba69ec7770dbd34ee18783429a73186c54c4d378aa615545c84d3581c63352699ca2113ba02ac07380ef17212eae1cf8342907726d441d483d907a10dc5d54b9d973a0252698c72f09b612da697ca8d194f1d2454c4973994e25ca696c0ed066934ae38586f690b7216c0364d29817602e43e848398c8a192441c4d2787960ff2692cc510fd1345668a8a8c9a4703c42bc4d2186ca29a268fc3630fd120e62fd8a7c906f20e441b4d1d8fca03c468ccd19135d346e4e08d19985a15e268bc0f1066934563a48a8498c315946304d13812a1e0c4378951132124764d9891c9a23108427584549a1f07d41a34d0d8abe17f2685c6ad0d5e2d5c3c38b5e9a130e7c2034d07848609d2682c793048e1be2667c479199d113e279844e9a07159c23b86f70b521e4c3c88123015134062da8b3899ff16e42da8b0699fb13cc22a4cfb816e02ec54085b50d4d33e61af8cf7809a04e267ac5af164d33ce3248b3299e3168c24a85a899df06cc0df840299db0f5c40d4ceb83be051246ac5cd0d4d21ee43d88d4988b16c46224ce98cbe1a7a673c22d04c1339631b858899c72f243f24ce1934e1f9266fc1f50685337611d835899b71f7c1ab4cd998ea1f9248cc9991231335e1118cd5861e0d1a426c919109a26b43f24cd38cbe334623685a6999f1e4437b4ccd86222eba665c22d0dfd33261248358995f32bc5054cc59842269a65fc6c10ded328e610857e986b08b41ac4bd1983626da4b4c5bd0fed) (ReplayFast.packedGroup 6 0x13a029c03b00a502a64ec80a8803b0074054401b803602a200cc0190151009652a8024936728f401249ab94ba00924d1ca450049268652c8024933f2984012499b94a200924c7ca390049260e518802492cb28a40124963949a00924b0ca490049257e516802492a328d40124947948200924a1ca25004925065118024813f027c012409d813a0092024c0490049011e02380248087010c01240398072009247cc9d5004902860508024808b0114012406d91f201b2008c8f9002102564a88094908725444214861931e2182422c98f108921064c788409247263c491490f931e243a451c9a31145225e4d18896907f268c41f48a9934622a243fc9a310fd21de4d1887690b3268c42c46bf936a1afa186c9b5061924ce4da8982923f26d448f48c1936a2302453c9b5114d21d64da8874913f26cc44f48f3936623ca45fc9b3117d22b64d988ac91fb26ac47e41f3935607ca498c9bb1c2510764dd841c925f26ec4a148e79376239a468c9c711a122564e3889490df271c43748fb938e2502449c8fb1125061647d818491db23ec476488991f62222436c95f10d923fe4af89468fb326843ec48fd933e1f62468c99b0fb11afe4b086be9147258c35f48a192ca1afa2adc9330ab5227e497855a912f24c42ad441d91fe107244ac8fd08390c36468830c83e722840f94893914607ca437c89f03e5061644b818490db22540c248659126061204ac86f01292186436809480db2194036485f90be01b2422c86100d9004642280109087210c00848419082004241fc83f00212f563648bd49a07007468140df81ba037a6d1c56d1b4538663568e189a1f0c646874e1d86323872682c6c51a092f5e0248bd685d302c417441cd815e07320e7c0af039d03de01580f681f300ac07c421b805a086a10bc02d042d08660168218822300f40884235807e08d211bc03f046d1186020846088cb010423244638082118a221c02f088511060178440888b00bc2224533816614ca028c02900a1013e014804e8a6f02cc29b4535816614d2029c02900a503d601580f49ca30ab47284e7d8b7a359a663c049198d113e01b844e99fb00dc67e447b809211ea229c03708a5016e021805a8a9302ec2a4454d817615322a5c0bb0a9504260198108821700cc085410d8066043217fc0b905fd015e021805680b3010c02c41e1816e07825e9c04917a508ae01a822a849b011c1264455806e1152228c03708a1115e01b8456845300d41144225806a0892113c035044d374605b8dd09ca700cc7294df189d637c2688c0371a2139ee2da87f49cf3087c11182969cef0c5c70f4e7580aa0512739c4cb0bf539c623c86fe9cdf132c39b45138f92144c3e84e6d89961b043cd873696ef0f2c5bb4e6b89961482734c22d08b21bea46bc9ab11ad25fe4dd897e90d3061c200485d9cba1dec04a8869136a21743a8874f00d9399e0de83969ccb03940994e6383021ffa433c86701293986330881a9cbf123c248840b088939763108e5b875a1ffa72cc64f1011395e07683ad06692e660c0833490c701b44a88862933b182c58b469d8d3a1f424ccc4590b4120ee41d801085cf0b9c0368b99119525e64d6899912f2269c4dd899d0d5a1b743ec841508c1300e6018394920b268c4824903936a240a72ac7130ba21fe2729c0d303120432728c1f70451393e0fe81fb0729393630286849c970ab41ca4e498e922c7a723c7130b721fe2722c77710092e3e29a8b8f0129390e3248d7e9c830a4c1ca4e3d8cd6207a71dc22d04dd38b62b287e09ba306c40c381e0972b1a2429187ca96ef28f453c89f918ca046c18b8355045a090c58e8b95164608fc7168b2704762ddc09180a9024200942398e3b0b6a38f46e887f29c7f0bf43e44dd1905e2c846e88b1a9c7b1fbc134840507fe06440f04e3b8b4219143fb870f16362c843b6884b196138e63898d729c5b20947164e379642388c5924b9f88e616825cac31706aa090c58e822d0fca26b44cc8979172a1d9c71986de972b0c5c1aa822d04862c746328123147a29e411f80a9173e2c9c4fc823b024200945ca86df0d561ad471a8b1e972b28f44fc831706aa08ec6328121004a29e411f81230152090c58e8777163e2e5471ac4c90e6d38ce3568b1a9c6313242154e2f8a7a1f2a5cfca3d14f219cc5cf4e2d9032206c28f81c1015138ae7118b20973f207c3b38b9f0dbe1ad458f47cf9066151c3e74e29845a043c1ad4e2787660ff2712c6c10e71357e169873881bf037c6af490993662422711c753163538863a98b209c3f090c1aa4dd1947a27e43a08dd1163d3876124835c9bc726f44ac86211bc61ffa6a4c6c51a91386e1f783549c331f9c60a86e09c2f0d1c1a18195021538561ea811706ad384e4ce87d89c2311fc3414c97808e325a6d7c3e11b5d383e3cb83e31031383601980370b1d382e2a88bb49c1316e463d4e078426381621e896c9c070fa440d4e018e1e1fca6ffcc99066937f616787cc9bf715742d7858c9bf30fa433a881a9bef29640544df5837e16a26f9c6ad0d5e2d4a433c9b310cd37c621084d09bdf00cc01b85909bdb1c0c6e4498b9366262a6f5c303066525b62bb896d0da934a64178d289bcf20843f84ddd905e1f326e2c30f068936be18b835c9b4b0a4c39e4d9b8f0e1f2a49cc9ab1271365626687369a43))) (q (q (ReplayFast.packedGroup 6 0x2e12762c6070aa2272c4e489cf127223f4497895d0aee1ac435986af0bc2177c341843f02a213e47624f598ece3162777c5510fd2269c4d28c21125e306c2bb85e10bbe2024402814f09ae14147774f578c1e3b1a7a7c7870ded118e2318b429e9b2cec3b68b3e88c73b742318a1b14be2a6c5698b27166e15447a68b6d06c21fa44d38b5104263b2a7a6cb270c0e15445698b510606084c6138ebd91ea2ae2231cedd1d7a3d347a7864908c62c5a7aac61d0c322e6a7a9c3611e0b0c0c7824f4f9d7a0d8459287e9134e26944d78c1b12ba3d3c231cb2b06c21fa44d38c8919021f8c181821308c63d4619b85738fa615cc36a4f4f90120f141e38a7d100a24bc61083030aa2181c7a18ec11262177c2bb85790d0a0024046872b09ae03cc4914f4d964a2cd45b586491e9a20247a188f5156d3d3632486070aa2285c52d83031e83272c4e489cf127223f4497895d1a46177c2f0814d02a2053c7a08b4e9e9710442214f498412083c69b4c1f983e0cda7a3c43d16993d162d285a308ee11cc33b80a304993d0e303855106060d7c0788d23126a24fc47d88dd0bc20dc419a4c2786be03c46138d229e83106c35786b31076004444d8925039a1a1c26a84f909713cfe2a98555106d3cf630c8f0c9e7735bc5594bb58aa2181c5da4ebd86062b045618f3b159e32a456386490aa23af279dcac30c922b0430385511456279c53383031e7624d447d8c1b11a217842ef8809100a05440a7841b078a14144358ac70d6620fa79dc7f50b7a15e479cc0f1153d3b7676e8b429e6f0aec4334edd9dba2ba2792c559107d3b765b78ad11e4a2d3c794821306c20c0c3f389a719120ccc4d7895d18fa269460d89ad1172157440483c3078e0f141b88b351dba3cba79ac2130d5a22f4799c6d517063cc62728b9a9dbb2a5c52d836106060ccc1cf8bff0ade16c42d68ab71626013475182e10806071464786890d0a2e0c433852b1db93cbe644833701c624bc2c68d830c0a1f4c2f04f2d9902084c356876d0daa139453e8f2b8eca01b44c44f298c922cd2793c40b08c93c966258b6a9de7084c1b087e7134e26946448c1b1de637aa791c5af0fe13c865438a4b1739360e6408c890daa360c19b4f1f8aba16c478ec11b0b453c6e35d8f198aae24c278bc1cd0d153c56118822f17093c4e3bb8f119b9a1f9a787c6091e1b14ac3414f0b93522fec650851f038219da784cb571dd62b22783c11b06ad3c161d0820f06653b7643a860d0d022e6c09b820f1db93c0e132826303ca08da780c95d0d053bfe49787270bbd3bf63b68c9d1add3bee07886070af13be62a487d09def143c2a442e385c61ee277acb830e962e6a779c809100a1dec3a5874d07463bc61e38eef878a2e72776c7dd06ad3bae1b087e89dd31c043f94ee7821e0d5a772c8051a9e1ddc572870115c13b8e0a88b909dc317243fa4edf90ee217a76ec3030c1a182442d83a1067237ac05f835f01ed3b6e17081c508093b66298848e9daf1c1c3f84a7d816602bc344447f94fa007400c801b128d118e4fd8a3f14f62b0c599821306c21fa476589a6882f105c27d85790aee03ac23f84dd08c53b5618189309da71d045b34ed19d7e054a0cfc19f018e05c40a944638886240448488370d72118a767c31904993b360e688451139248e0e684b912462272765c3031842322449883371bd61ac435980f301d60e8441b885b1d931864763c43f0aed3b1625c883f12413ae63588eb89d8722640e64ec18aa2181c34186851916218444e81cd02e205e42f085791272251275fc88d17053af651589e714ce20241e383c50fca3aee30389a7135e3084497893112ba15e42f085df0d621acc34180c109f22e1275cc6b317093ade3428c8f0c322e7275ac2850e753ace2c7841f0b493ac65a0860b16653abe339867500393ab6288851b09593aae74684290b493aa6297852917393a9e4b0874913353a9608383bf06893a8e1b2804d04c93a865a2860b166d3a7e04d80970ced3a760db81e09d37091c37f4e99969a3a5e3a48b5e9d2b0a4c39c4e938a2e1cda748c7030ded3a3e28d851708553a3602480450b4934f635a8d3c9d172cf43058b2e9d1306f40b44e8796c61d245a84a6194c22d743a48b4a9d0b14c4026848e8ddb147c33b80a303821ebc37685a49d0700d401983469d031b2418987e09cff158436387e09ca311342534e138892129a681c6c30ded2efe05a805a94c31d0c3a98b4894bb1d4c5a64a5994821d4c59c860b1655295636386c9004929462c781970b11293618a8bbe949304841ab4a45928e182c4d149fd803e0c544fe4a419b3a28f63a98ade94730114023835a946b01f40b44a318092011c37f4a2d83f60d52514c21317cd28962af858d144717ac39b49fd820227861a38345056a08924ecc5c513ab1c1c3fb49c7899a10aa4ddc6c31a05208e4118e7a804b284401249b393f226ca4d5ca191355268e50089a2934328544d0499f943a267a4cdca0d1335263e4fa898e930727b44c1496593ca25924b1ca0912c52586502896092bf27a44af495193e225424a3c9fd128d02a64f080a8928727844a1494193be2502021c031008500e64eb803891f3009c47c49b5806a394202dc03100b5015e018805680b300c402c4051815a0142027c0ad009d014e056805280a300ec028404f8076) (ReplayFast.packedGroup 6 0x36cc6ce4fb7878a0f1c2ea8fb7148627fc53f8b4106c21fa47ddc36106060e944d389a5189e32244738d9d1ea637ac779833509ce0824075857110b6217c41f88d1111622fc35d81551f7309fc1c04fb7878a0f1c1e1836b0c3636744de89b7138235ac60d895d1f620d841af8a5715262ad47d98fb58d0a201434181c509fe10042028867056622641e0816f03993ece50a83c30c8a200c2b2811b06ae0d6c2d48319063628e4116845908ee1b8c5ab4fb18c3636744e0895d136e306c4de8c7511ae24e41e283c706060e946f58ef31e0a2ff419a820901d61fa452b8a931f5f10d47bcc64d1ef110d64338435170507be0f78ae881d3219c5c18f551d9634642bb843f086e216c074883a9f5b10f42464fab8e0632827d4cecb1b6d3e9e3568be09f4b16ec78e4fa190ce2e0c7aa8fa11d9634627d0c0ef01ce10d642d843510753b1648f8b82907b309c46886d5061220f2613c6b30d6220ea0f7c1ef1685118e3bb8b3c83df118c7628ad116de07bc55b8f85184d3b6e7aa8d231d97154c2aa883a984f03c4181835f0baa3b2c5b58fa1066a236c63e88d31836239446c88b9152e296c76d837d06f6202440381a9058a19143268565170622346138cf902662c4c08785b90b45309e0d481cb0cfa05542aa8c26818f031c0884edb87860d7c3fa85b91626013467c8edb04c93e8e46d8c7d185a236448c8bb701e2013421e8f910d0333e434084909f433e141af80f106060cdc46d8c7d11b222e41cf835f0fea16e4589804d19f209940e282e1080d3b2e1af8a17152e296c68f89a71d962d3a12dc1fb052907be56881ef06c2096a7cfc6451f3b15942de8f1c9f0b084c5a741ef8baa2b440f7825b91ea2daa0f7c7e9134e32240928a17152e296c7c38deb142e2a5c3f489a719123c1452d81251f0e14bc1e283c7134a306c4d7895d1de63adc3268b831eaa219c42d88551f0a0f0c4d688b918420c0c1cf8f9d12620ffc0f782e104b615dc21c80509f0f1fa44d38c891e0a3bcc4d7895d134a306c1048f8b1f0e0f1c1e288031d6d3e763e987e9134e32247828ef3135e25744d28c1b024a285c54b8a5b060614bc1e183c7078a0dbc75b864d02363e141ad822d10dd3e6e08d8f949f332b1c1b18a9f0c8a159408d85a90b4611642dd8abf087a1f944d389ad1902308448c84870cf615dc2bf87d3065e2f827cbc5651ef609242d486691ecd3e562dd84710b493dee12484791ecd3ade7bd81cd1d6d14be18187e9134e322419b80f101d63c147798bfd135e25744d28c1b135a22e447388071012193c3268f8f1f0a219c5c188551132232442d888d1eaa07340aa868b070614ac29781eb00a20ba412d4f93815a02c41324f91887a15dc3e98be09f1f0afc164825c9f1b0b145ce48a1926215ec20888a09f0b1fa44d38c211f093e2e3f489a518362024326864f100e269c6448ef311ce3084104802d06063e2c4738c21041e0824109802d060618647aa8f4910c62e0c498877d0f020b14450841106f60cc42bd4f8b9f063e2c2a98577082224c27c5c841107e22444358155058a0e0a7c0c20d0fd2269c6448ef311ce0c0c7c18f8b06623e027c5c7e9134e308468c857f1e7e10fc42d4f8990ce2e0c42d8f55087e15fa7c3c7e9134e322477989a51836308440288070c9e19341e28f8590ce21ac5c1885b1eaa10d47c1883e9d973224640830304263d447654f838aaa03ac68c44358aa610d42bb4f8186fa31b41bd4f7f91ba26c47bec7e916993dee44c889b10ce3d547bccc8b0d053dde075857a9eeb255c6b74e7d9cfa29927b9c5b91dad3dc647a89e49edf23d45564f6d842628127b5c6c905121ce2779c303074603cc19a4ec588c63b147798b6e9ed31d9c751804d057e09845c1822d17361bfc21d852b08b2122a7b3c01d0032011a779cef312f325e45924f65866a05cc1be4f63809a098a7b0c12904c53d7e26d872e92f31934327864515a22dac2af83610fd2269c6448f53135a22e46408a17152e296c1818b4f04263b741d189790ece3bd47998b6116b21b043f089a916263c7c18c831b156e26ac02684771997332c1304979934a306c4d688b9142e2a5c52d8807078a2e0c4338847173623244888f1f0eaa0ba455b8ea3162625e44d48b589de72c945688ef3169d3d7644688c104fe0e0406081549e5b01342484ef396d6157c1b087e9134a306c4028767134e32247a989af12ba285c54b8a5b1dba3bcc1d18b611e5a3d6e5ac86c10fc20c6418d8d9513553cce10986ad0f023cca77ac77d1de93b960e686869dbb084c5f68dea9d8b312c592462980da253c3144c6d858a31b275dc5171be1118e76e846315d62b6456e89eb145e29ac56d8ec515ce2b7c30385510c921f944d389a5125e306c2f08809029e0f141bb8eba9d8b2b6456e8adb15be181c2a8864914d628bc7628579126a308447d8c1b12ae17842ef87f31dca20244028683029e14141e2837709aa211c46889250d6212e2762c6070aa219245358a2f13d63b147ad880906ee17844a287f5127216e42bb843d15ad3d6e18583090c0e15444e589c9139e24e4497895d0aee17842ef8683086e10fc21e814d09f220dc493885b0eae14d2762c6070aa219245358a2f13d63b144048805078e0f143fa85bd0b722a8456b80e7087a15dc49a88fb11a2177c35886b30a0a)) (q (ReplayFast.packedGroup 6 0x2c6a476c8d7074a0c0c19a85d511da27044ae8fd113a218840bc86850c8a312c7fb49d191da27044ae89b71836239446b8f0506062ff41e283c713a232363268f791916187c766868893a30e9446b8deb04120c0c19a8f0517fa22dc430809510d62e0c43c889d1166233c42c8b9b1eba03dc0e6861f018a1a2c47e8ea90a561ad417480511fd523b61d288d71bd6082418183351e0a2ff41e283c71b3a397430f8fdf10b62e6c42288bf113621e40e680f7000a031443388fd0c9a3f341c088eb11da25744e88c8c9f9b1ca413f44958baa23a44de89cb1b3a18147fa88d911a6236c45c8c7d1f9a125401e803b147604d47f4c0e31bf512560008d9d0c3e0e9472e85d51cca1252000c02b0052000409a4495900a0f141e385d510ba1b6462584948ff313142a44495892a2c7a36cc3c5078e21845c188910db112563b384f7117a1dcc58e8b210d821c0437b87c70e6e1fe427484950a9139961e283c70606193433e88611706326c448888117360a7c1c08155018e39927e6cfcd1fa328ec7708a269f9b17547fa88d91172234c4de8d9d0c3e181472e89cb11d20f141e38fd11fd23f344028ff90db23b844f146d99b3a187c1d28e5d078a0f1c1818b9b10ba083c14f875f054a0e040aa80cf0016003446886bf0db209727fcc8f5154d3fa61e283c706060e94322864d17063fdc7f488f513c53fde7ce8aa69feb26f46ce8605074a0c0c5fe83351fce038c6fd8a3a9e133c247be89bc9fe7046c0a14ff18ef609fa7f7cb8317361d3c7ae4fed8eee0ba47f5c23704c53c267bf8f091efb235c63a8a291ef93f8659185b115693dfe1d28a931dba2a0a784c3031efe3c24015802900022ff446d8c7d02693c267bf89cb11d2367430f83a51cba0f141e385d506063c2401e80070076295c3f489a7135e322463e8f051fbe04dc43183810cfa231c402872504fd3c262ea8fe711ba26c446c88b9139623a41d28d9d0c3e181472e83c5078e1fa45918feb100a21745af8f090ebe2d32784c9cb100a1d9c47483c5078e17541818b9b170622f478486c10e7209e47f083809fd70f141e38303074a19143268b831fd32e6c14f8381029234327f3c9cb11d2367430f8e5d078a0f1c18183a51bd63c147ef82091736218c1c08b83118e193413f885d10093dfe6ce861f1cba3dfc55a8a2713c63f8e1e283c71fc53f966f58f0504122e427f1c7e9134e32247828b9b170619347e64f7f874a3f8c7bf8a571dba291a7f1ca131dba280a7f0cb9b10c6211445788cb1706261c44888bd0ee6055417487630016084c11b825c9fbf0c0c7828335108a03047edc89102a93dfe1e383c51cba367430f8fdb1f9a2e6c782875f1efd3f76005800f0ab53f364e5895911363f345c14fdb878a0f1c322864d1e3e2e0c5918b9b1fab2fb47a94fd193962564448888b10c222643268fcd9916073434448df83de237c5a28ad31d7b3f341b0835f1d7a2db27e6c61b1f8f36747e0c9bd11ae28a45a848df83de237c7e08ac51fa23f347e38303074a3f6c4048fd513953f6e18183a503520df44748fd591ae0cd40788fc29f9b3f4456285d51faa3f1c53f89ff06060e947ed8fcd100d3f6e18183a5058a0dec4748fd991ae28a459c4fd59fa22b1453f89ff148617547e38fd49faf0c0c4de89b711ae23f4472837d06f607c4396827f00ce083c0aa80eb06713f5618183a51fa631c47e6c9cb1392235c62788e71de63c146ce837d0c463f34445885a9fa70c0c1d2886110ce22447e98d9d0c46189442d8c019e0a0a7c60088d29fa70c0c4de89b711ae23947e6837c9fa32b141d28b4106c23f2e76e8b389f830c0c1d2861b1b3a26dc4728c1b06fa0dec4038809058a3e6430d8d9d136e306c404864d0c9e201c1d2830311ca0dec162837d138225744de88d71272175462e8ba91f82299c5158861170622440aa80f3067215e40f38eca9f8324e45d488090c9a193c3228807058a235c2ea83031f820d7c7ce8a63144e3f2a7e7c0f306713f2e4308b8311223f2a7e0c939175220243278645100e0b1446b83031bd63bcc7828335041203c47ce8fc09f331934327861b1b3a26f463a8cff159e3e643f44cff8baa33fa7e6c3031de60cd4075815499ff186c6ce89bd11ae24e418183a518ba33fc1b08a5715262e0c4468ba91f9705540798fc9867215e47dbc2091d952ea62aa8ba899ff186c6ce89bd127231744e0895d136e306c63a88d706060e943f48deb1de63c1419a8a57152608240758fae91bf07bc1e38fb711be2b1467f8fc786be3f0e47a8aaa9edf1ab46b44cff958a0c0c1d288f5155603c419a88dd138636743118625074a0c0c19a88db18fa29fc4ff8b390ea61d7c59f8b9b1136073c67c8b0719fe31ea46fc3c5078e0e9430d8d9d137a26dc4e0893911ae306c4ae8fc31ede28ac4f38a670fc60c0c7bc88671706237c1b480f11a460ce4765820d158d3dbe51589e714ce0f141e383031bd63bcc19a80eb01e2306c7b7820d042a3eba7e2c75d17213f0e7e1835f0c3636744e0895d136e306c4de88d7127225ac1e283c706060e9462e8f7911ea298c5138b83155a084c19c80eb184e15cc47e4fc38c3636744e0895d136e306c4de88d712720f141e38303074a2ff46f58ef31e0a0cd410480eb01e223d47e0ca63144e3eba7dbcfb7158a2b3c7dfc61b1f7b) (ReplayFast.packedGroup 6 0x25745fe8deb1e0a0cd410487e914ae2a4c80c902ba02e039481250278aba163a812c6491ef21a0c5c18b9b107613542ab85dea0332a4c52b86491f6934965568b091f362d1a5f6cb331a4a29ec51f89fb17da35e47f34fd386060e9480c8bd113f628fc53d8b170c3636744db88e518360dec403880918e20b143278fd297a3182c3248d9d17a22022679c61b1b3a26f44db8c7518361fa46798808a033409458b860b1b3a40644de502586060e9430d8d9d137a26dc4e088d711f6306c4ae8bfd1bd63bcc7828335041203ac81286490aa220142ef88fd0a0a1cac20d9027205312e4492806d143e0042813c4d50d054096075861b1b3a27044ae89b7183626f449c83c5078e28fc53d8faea0433ec458b8b2311bf182c67a46818a0a106c5c2400991be00245698b270d023f061b0835f16da3b8455c4cf59a4a3672340c8df00122b4c5a281ef1f822c9c569855f19322db41d28d9d2042236446d8bb7123231f45938ee1157233d434050238356068409b46818c0a16342c4902301c610b458a804d0d01408e2c4842d1dae2d446ab8b5aa04318141818fe90669407e0d38fde99330e9476e8b508013237c2ea81ef00123264562501d82ee0df264ccb1919320d841af8b4120133b845554c99963229fc4ff900916821fd477085c515562c1c0268c991fb33f644de4c9986063674273887b203605f40c08e57193204e280dc627108a253243dc20f1e0a0a9443d8264a01334941d28a7f13fe0c0c6ce8495157f06044a7cbed066912562738627129e3f54036400991be17540f7849500122b042af8abf201220244e58c750fca403a809c01b12bd40268078ff986c623b454f4abf93ce299c18183a5112e2afc40489cb1392235c62788e71bd60cd46ce837d06f60a6c0f380c10c3e217c43188451152231c448821902aa1d24791c08f04fd2afe44b8a2b14ce0c0c1d2864f0c9a2afc4de89b711ae239460d833506fa0dec40380c118d92afe326864f0c8a225c51589e714ce0c0c1d28d9d0c0a187c33d8f8d0fd22b3c2d78dfb1e4616246d880e3085a11642498335157e236448c84869f1b0c0c4d389a51912239c60d8deb06f6201c1538f8c80133fe4004836106be37fc40489c9189e36743028c4b1eff2ad454a8a150abe3c7c4e8866d0cd20f4c6fb4f65803626826ffcc4b180323b455a40099ff2175418183a5112e1cb400481a5912e0c0c1d28d9d0c3e300464d8809139627244e7888511ae239c4ae8bfd1bd60cd41be837b0412030453e8b9b10be218c0d24c9b9b3a19f4322860506060e9464d8f65015a3c7c6fd8bdb14c6038c0878dff026d3d966ce867d0c9e19141d28c010c3e225c1819013108a001401e803b11223c7c0aa8a2706fa04dc44288e8912f0c0c1d28f64834b3f7c4948877118e0692396c5d506060e947bf8009937a26dc44288d711ca306c5fe8deb1e0a0cd41be837b100e202410480c1058a193c0aa888f112221dc43f88c501ee044413f872d11fa225c0049015015e02b409b4f7f8baa0c0c1d28d9d0c3e30047bf90091012272c4e489cf110a235c473895d17fa37ac19a837d06f62e6c42d8845041203047ef8929117e21e40d2c08f012206940ce80f704fe1d0c3448137009a14d2804cd9d074a191433e90091937326c78f89e2a013402c80987e914ad3fe680890091ff13d9672e89bd136e235c4728f649ff328ec53b89f70baa0c0c7fc9017202a20244e5901991ae28a458d50179cba2dfc72b50158c9a193c18183a5202626f44db88d711ca306c19a837d06f6201c0728c6ca02719343278303074a367430f8c011736218c5c189872026201c4e589c911ae239c7ef837ca0270c0c1d2877d058a1dd41bd876311d2235c5144c018606300276fcedf01ed404653b89f70baa2c8c1b087e920170c0c1d289a7134a313c64488e71836367472e837d1012187c3278fde892b237c0f784951582402c807cc4b159d40364e0895d0d093c3630f8f0ca0171754732836307863fb66d98ac1153e157c4f48d9d0c0a27462d889d09ccb28ac4f38a67078a0f1c18183a51fda1fa44d389a5135e313c64488e7183631f46ce8e5d1bd60cd430f82a701ca39945cd884510b6218c4028b83112222fc4c3885d0ee605543b18381041a09fa7f6ca2b13ce299c1d287e9134e26944d78c4f1912306c4ae8d9d1cba37ac30f82a7200d125646f81ef1fda312c24a900986be3fe2803cb9b191a2e0a802c75f1635400e3a98534a0030bec3e84fff8eee2d5a7fec805117a1d9c5ab87030d823fee3e48ff18df21ce416682fb04920a527f6c1ef06d6237c24a836116460d7c55a88ed1526295c1e283c707863fc44db89c1183625747f68fb49fe30f0c6ce8fed8c0a3f861af83611fc23fb27f7c20f06713fb61b08b230abe0d7c55a8a1513a13fae1b08b4c93a3046c1ab8c4506b60c6418d8589083e011a476c6451e3d12567848495189629da24ac3c30baa125444288b711da274401e803b007e04dc0e2840505c2098a4e8c3a50606235c19a8e571bd608247828bfd116e0f141e389d1136e27044728c1b12ba3b344028feb1fbe216c1c088bf1fe2219a7f5c805078a0f1c18183a50c3e3de43428683012a2e0c0948ea91166233c7f68f5c9d9b0f141e38303074a19347f749d1874a0c0c46b833501c628a46ce86051bf6)))) (q (q (ReplayFast.packedGroup 6 0xde63f28ae683e7002457381ef06d62bac0638ad914d628bc4f58add157607cc1b287e9134e26bc63a8c4f12ba106c4048de3078e0f1439586050c3e0de457588050ece20241e18add09ee323c45e877b0ee607145708ae315ca1b0443f8739055e0f040ca818b1a1a1b04336903104961bfc2cc8a2490ff27b420182f52062157c33681230bf6343470e84cd02c60272395c809078a0f1c3ff86831ef20e9c2708b9c88372aec1b287e9135a22e44d388e70baa29ac51789eb0c8a193c326841b0c3e18843fc88070e562e0c4468b9b074e0a7c1bd837f06160552395c3650e551fe65358a2f13d60f141bcc3791705106e326864f0c8a2aec1b287e9135a22e44d38c4f14d628bc4f587ff074e0ea420d88071d421cae15f878105922b8413189a9009a2b5a20dc64d0c9e29ac51789eb1d7907ce5738db31542031c56c855f13da07cc30288ed10120f0c4e843799fe22e6a0f9cae7018e2b645358a2f13d62b743ff83a7075207cc40483c7078a09566ba8fc283e723b455040c794d627ac56e861b018e2b6c324855103e6272c4e489cf189e24bc4ae87ff0bc2177c15484db07520dcc03688fd124a106c39384b909f21a0a0f9cadb0aa22b74324861b14d628bc4f58809100a0f1c1e28adf03e61ffc154872b07520dc45cd85e1170623ec4aa8f7883e726f44db88fb0bc2177c0a883770a0a3ae447e4131874e1ffa063cadd0c362aec7e38ae7018e272c4e489cf12d624e4627895d0ffe3f4c704839f074e0ea481940c79f8e2b9c55d8f451fb22b7430d8a6b145e403c4de89c1138624e44ae8f79018e201c404864f206a2b7c3af88670ff2249c03480ef039615fc345843d2005031e30d8f79145e0f1c53583c510d621fc5c188851272186c4f58ff11bfe0ea407781cb0af206143e987d71d960de4063813104b209540f9500f95762b747e38ae71fa638244044fd99f8e3f645734fc79e8a2b7455d8365201e32a456e861b100e2024638864f0fca269c6408c21189e1ffc1d383a91f8d40b62748548a01f36cc1e283c70c3629ac51789eb0ffe0e9c1d48cd912b2272c7e14f4595ba2aec7a28ae7205a40bc4de89b71386221460d8807101231c43228f9d15422b74327861b14d628bc81a886b10fe2b7c3af900f0ff140d63c0877515c23ba4572502f95ba2aec7a28ae7205a186c3ff839f074e0ea481788091396273c4b5893912ba40ce4f58a6b0c361a0c2708b9b12521a140e28a2f08020f4c1ea903109ee2b7c5208fc10a6940c65368019003a006c4c1502f95ba2aec7a28ae7205a38223fccadd0c9a193c5358a2f13d61fe47504e0995ba1934327861b0ffe0ea41d38a6b145e27ac3958b9b17061fe440389cb12d624e45358a2f13d62b7c5208fc115ca382456b47f98ece1e043be877515c22b8c57286c10e021fe2816c61b1fa626f44db89c11386221460d895d1fb23de451783c5078e29ac435887f0c363fc46ff900f875203bc0e58185018e04ca7f8c75f15bd37fe5178a6b170627ac6ff4fd991ea2a827e9c3c5078e0f0c30d8a6b145e27ac1b587ff073e0e9c1d4840107fe07143958b9b1706193434289551836201445e87670ef61dcc5708ae315ca1c043608ff09e8b2b7430d87e9134e26944d78c811842313c60d895d0ffe3de41d383a91e8a201c404864f1f8d1fe639b87c7199e32843fc4f618fd226bc4ae89ad1172269c610861b1706219c04a8fa1173623244c8800b001e1d643a784e109ca0ba43c1868b0afe3c547b04fc78ece29ac51789eb15be29043ae87491f822b945cd8ae315ae2e0c3c08ae10d823eaa7e1cf7910ce401c44c84e11e2d3f067c8843d0eba082c69b85769e8b29ac51789eb078e3af61e28ea1970637fe5cd872b8eba2b7a004c1ef00121cac5698dff164e3f045698ea11f8d37fe75e8b448e5700241b581ef0d021cac5628a6714562b0c3058bd11b3a0f0c1e383c5137a26dc4e08939183625746ff8ac1201e2b1456186491456299c1b18fb49bff19242a88d231f691cae340800903de0d841af872b1bfe2f447e98b328e571a041af83610e5637fe7e18b408e571a041af8361001207bc3958c4b0d020d841af81ef00121cac6ff83c5078e0f0c1b58eb114ae2a4c6ce89b71382306c4ae8fb49247157408d835b06ae0c6418d8f4514711cae1e283c707860dac26a899d1b3a26f44db89c111f6306c4ae8fd30c9220143958a7714763ed2395c64912720f1c181855111fa177c2f085050e56106c0a685770d0a1a0c26e89229fa723d4554499d8c36267226ac3c5078e0c0c5918b331d62295c54985510c9236744de89b7138223f447d8c1b12ba177c2f088050a0a1cac20d814d108e2184492889d0972073426a86868d03002418181ef074a3f4c5628a6713ce28ac561860b0c922f446ce83c7078a26f44db88d718ea23ec60d8deb066a20143f48acf0d02312c56046818aa203ac47e85df03d21a027e9c00903de3f4c7ec5019934e26944738c1b06fa17644044fd996523f2c7ec8c4b16313f663088fd91b393f2e1d28fcb16813f4e00481ef20322f444fd8a7b20161fa45998bd114f628fc4fd88971fa615bc47a8aa9202a20244e48c4f034940667e98c4b20313b0e53e8f790d0a219c0bc8ec2a0330f141e383c306060e941b58bed0c1636744de89b71382235c63a88fb1836) (q (ReplayFast.packedGroup 6 0x31446ce4f09a0423ec47844bed80ca40dc324872d17da1fa44fd8a7b20151cb62b78f09112e15bc784872ca06f15bc4048f0911be2fb281ac213169940ce2b6831b0fc140be2988f2ca01f16c408d8f2707ea05124bcc60d12f1400e3a08b5e9b9f0d7c2b789cf12ba272c48b88d7009a14c47878f2d0d06217c2168605120a164472f80e31b9d3f8e28d867680cb01944e58c751d722b427ecc589085a355c5a64fd58a6235bc0be86888c53139c3144f69939635e61b08d7880cb01945a14f3586323cbe36487e09deb013467c813701ca04424bcc14d0bc113662f084d90bcd01965b5897900ca3bd455b8f1f156e286440483c31e4e2adc54c8a19100a1d9c40483c30abe046c4e88f4506ae17ac5ac87dd0e6e1ddc5b04ef595a225e40328f2f15a20d8468f89a7191234b40f98c81142e2a5c52d8809078a0f1c4028f3506c232246968a1714322a5c52d8767078e3bd42af86c10fc20c6c18c8d9514613cbe59a83611a3e269c6448d2d190207cc50b8a9714b620241e283c71e6a0d8468f89a7191234b40f98a17152e296c4028809078e3bd42ae83611a3e269c6448d2d135a246445c81f3142e2a5c52d880510120f1c18186c1169e084c76e83711e5e16b4589804d1c123da27e9c04d09193cd65ac8f35169d3bd65b08b4f0ef63bd27e3c0e31f873e1419b4f8b837a1802772cea91dc93e064eb8a271e4f16c44914edb84261ab46c144df8d12137c3424ed9809a3822760c24b0dfd3ade01d803f04c2084c5234e5389ce1a0a6d3c24506a9336e0c480d3021131b640483c5078e0c0c1d1852f1d860cd25ffcb9b039a14ac34449798c9201942b7897916692f96026848f1e4e12425ccc04100763b6451b452f860614ba446cf1f155101960328b428823046c66d8f1c818f0c0c19a837d06f603ac0d48c6c80cb01947948ad117ca2c944048f431db62ccc30e86191119022e48f85511d8225644ab893911fa24bc2bb85df0822135c25c4065801201940458ad1018e2c9430e8619111a2daa450c7671d6d2236078835f10120f141e388050606347c0f989a7135e3084644895d17fe0cdc53e82130412369c431808d117a1dec7a488a0818f031c592452f87462e6214ec1cd1d521a22063c61d16d620241e283c706c207cc77589a7135e32244ae8bff14fa14ba045c60506061914327864d0116299c4f38a2b159e2b042b285fb0bfa0524729829d153e0d8c68f80f1134e3224473833507423d5451280c7100d0a764f48a690c8a2232063c38306fa0a741628f551705022e0638b2506be19f4078808b015a2a4c09c8c7f1dd5022e2ea808a818f191430280c714f227e47c08aa6911b159408d85a3111a16a2063c67b0c8a18147c58eeb018e26b40568a631232159408d85a30b5216ec22c8faf891e29ca7c5ca15152a2ad47c0c565023617ec2fe85a30b52394c446c5bb084a14545df847b023604f41fa8f44818f193432286050baa0d840f98eeb134e32245ff8f55018e0f0c51289d7144e159408d85fb06ae16a418c831b084a0122032c065111a2b445928edb90120f141e38edb16d53cc610483369db70d7c0788fb51a3e369c4d7895d1ef122362ea83030c9e19344468a6713ce28ac5678ac106c6347c07889a7184232242bf8ef3066a0cdc1d08edb100e3e045634edb8c9a3cc4512488d911a2c92696c303074634b2446c35f0baa03c47da808b9f5e022c5b546bf918222341818213041209fc7658edb070624d40aa88d1001a1afa045c0f106be193432783031a3e369c4d3808b19123e2c19b4fb5816602bc056868b027222144ac4faf878a19343278da716d53e1e1818c2119122ea4782833704123eba6d3c0f106be0c0c68f81f3134e26bc6108c8918fa2ffc19b82091f4200f401d813480cb2b440328be5964a369c5498be514f9369e6d38b6a9e8b159408d835706b6387418d824b14723e5c23b8c3c9d6f09e439c4da790120f141e3836103e6219477589a7135e32244ae8bff0a5f296c75b4065964a019429780b3015e2a4c3458be599263baa032c06517ca02cc0578da69e2f159478e4ebd98ea3ae67758b6a8a5f17545b580c786c23bac4d38c8917fe296c1b08f870a5d01965f280c700c92f966b58c751dd63ecc55a40c790ca031c55a486586c21fa45e38ef2818f159407983a30786191408d85a30b762efc2b2811b0b5205bc1ab83190636043409e81c510ca05243018425135501964ac80c703e6295c0328ab483e70d847ea406580ca0d845b5406580d601947f18f0517ca3eca0f7cea91e2d031e063802f0056284c2bf8361184a2ffa063c56510060f0c32280c70082275c01f8a57144e0d8408d87e906ae16a44d68319063628e45e284770dc6292a063c3c50c9a193c3228a2510ce2e6c44c81cd0d1614ac55b85650236168c2dd8b12801307bc0048aeb018e2b640f98c4b15762b9c6548ae715ba2b6c324860b06d620241e383c51d7226f44e08c7512ba355440483c314d628bc7da8adc9d732b7456d864910120f141e38ae70c1629ac51789eb0ffe0aa41d48eb906ca1f9c649872a9d732b9c5358a2f13d6095456e4ea1874e0a7c1bd42e38eea0b8a512c3c7078a2e0a0f9c00903de2bac51281f29c13322c284848e9bff1d7c5cd4a25818e312c56c41f3801207cc43fc9cb18ea0de220dc3d32061) (ReplayFast.packedGroup 6 0x2c9450b8a5b0606047459a86490aa2181c7a086070c9220bc5b38a9714b6022a08ec82f16ce285c54b8a5b023a272c49c888511ae245c6b586290c8a15943968b130a6233fc181835f01e234b47968cf9066e10e433e8f491a451cb64178b670b72168422c847116b21afe65b8b4e8c53273c4ae89c9139618a455b86bf177e2c4c2988689038a332a35fc3030ba21afc5f68b59169e372c35684591262153c5ba46bf9ad60f0c5f68b5902362d3c1ad822d196118a64e588d706060d7c172c0f11f8504762ea811d0aca33fc326864f105e2d9c50b8a9714b60b9440387670eea1dac3b68b83108e2d845ac89110d8218a458985310e5a245464488e70d7d1cb6026872c8c531c1c65042e581e20d7c326864f0c8a20bc5b38a17152e296c18183c5100628943148b130a620b92314c5b9169e1684109845908e20cdc5ac88d9178a32da08ec82f16ce2a6450b8a19152e296c40488051a9e0f0c3b3876d16c22d64360811d162618a47a28ab6823b2a6450c87070dee1be4235846f0492092c4d58f67063604741ab408b860620244028d4f078e0f147a1877301162e0a665c11b0b7a05125f6c5d113a921ee29886891faa0732396cf2d091e10c423246bf81e20d7c1818ef31e0a1afc19b42e590f614c4078835f12b226543dc82e51eaa1a2c0e58f871736245439646298a6201341af88050ee62894314887b91ae245c76d872d88723cb2314c9591ade21ec7aa42538c522cd450c806500121cb455b8253177e403a129cdcf139a265c4e58d6b12d62724032862900122cd43968ab70b9220bc5b386490606332c4ec8b59169e084c35688fd0eda094c5f64ccb9432332a6e7c0650c52002459a872d156e192450c880919970f0c7934bff91f62552396c82f16ce192450b8a9706060d7c39689cb1392273c46b895d1a5a3c145ff8b130aba373a5ffc3030b8a245c46b882f16ce27647bf8b59169e153c5ff472d86be20bc5b38649142e2a5c52d856f101220146a783c7078a1d9c3b9876d16c2211c5128b590d82241c4ec8b13009a14c46658edb11b222e448c848f0e5a397a76dc35f1a5a3c145cd4ccb9e1e256448b8f2d08762d3a5ffc6ad11f92fb62a78d8296f307245ce472d88b2084c665462980ca00243968bed139627244e689cf12d6235c48b8d6b132e25744178f8d156e2d9c4738a17152e17542b783031f3e2ffc5bc8f091f0a094c5898d6f0c520e8c80e42538ade11f44ec8b59169e1ab46e5875519621b54205825308821ee44808529121211825bccf9f0b922d9c50c855f0ece1dac3b68b6116b21b044ec87e116260c6c18c8d6f146218145bc858897ff3e7c2e48b67142e2a5c2af85d50ade0c0c7828edb16262ffc6b74f8d8abe0c0c5b385af1eff0d7c7bf86051db62c4c02685311ade123c7c5c6451b693b6e4ec8b591db62d3a7bfc35f1eb73f1c2c64bed8b5e20243228db117b6201c5f6882f16cd2fb62af876b0eda2d845ac86c108ee1f8406c831913551d1674486008e5b019400483c7078a1cb44e589cf12d6235c4ae874506be2adc4178b671f3e3e141af8ab70b92157c1818bed07460ce4071818102f2163c343842d0a622c4c4ec8b591ccb30345a74bed9e120d7c55b85c9142e2a5c5f68e649e131d5c5a74e6586be285c54b8a5b1dca226c5cd8cf38eaa2d3a5f6c55f0baa15bc30286290b1a038c44cc30307423fba3a2c00900ca1cb44e7895d139a265c4e488e71396235c4178b670e8a19145f68f1f156d1d1654b8a5b1e0a0c0c5fe83c5078e0f0c2ea856f19e62264732874507463e146f547459e0a0c0c5fe8ea91dca1ee4343889b05c207145cd83fd0e8a0e7c19a8deb04123d72732cf0506062ff45ffc52f0c51226654b8a5b078a0f1c3b9876d144a219c5ac889913b22c4c7ea8bfe99e72a5c52d8f0506062ff41e283c70ade34b475486290d051cb6679872d19ff19147ce8ab699e71cb43228bed824a157c2d78bdb1b621fdc09088970c6618d4084858f11bf107c2498450912f37ec66d8d0c8e5b20143b3855f105e2d9c6a7876d1eb62d8226acf8b0bf501960328897159e2d04396835f11be2c8c5f68b3309aa2f425f6cb410c3636744e0895d136e306c47289bd1ad6235c49c83a506062fb4404880706fa0dec638864f058a33fa5f6cab51526295c5098b4106060f1c1e28fb31d863de419c85791f6e289246fc897159e0194396835f16820e9460088df1d6236744de89b71382235c60d8bec91bf225c56780650e5a0d7c46f89c9189e36743028f7e91bf225c56780650e5a2d041af8c01074a237c6ce89bd1382235c5f6c95d10120f141e38a5706063b0c81a833891bf225c0328acf0e5a0d7c3028c0110120f0c2b78fe08e5b2d0456783a506061cb47848b2319e6186c6ce89b711ca306c1be837b100e2fb4404472d9526295c5098b41159e0e94181872d16663ac43248bd11b3a0f1c1e289bd136e270446b88fb183625745f383351e0a08248158ec2912f019444b8ac506c23f2a44bc065112e0d8446f8fbf15812fb61628f9891bf225c1b0806511be2b0c3058fbc91bf32a41b08ff906c620241e1856f1fd9225e5f7806517da225c46f8ac2912f28ac4f38a670baa39944048c710c9e1fa444b83a5134e313c6ce861f1f192fb6032900b17da3c245e89011162d402e30d8cf49f63))) (q (q (ReplayFast.packedGroup 6 0x239c44b81ef17ce3c146ce837d06f62c84104861f0e86218c7ef88c71e4507be1af8d1682e320bc0b886450c92094c31486d910f607bc44cca3f1f3a289a43dca7b1f3a298a0f7c6450c92223418183a51b3a26f446b89390c9a289443d875b060636741d283c701e619341e28861113a26f446b8897138225740f7488d95663e74598487b912e3f2236ccff7162d18a630d8ff71339094e1d2830306be09641298a3b0c3603c46ce829d96fe0cd212cca770c3603c47da425386060d7c80b8649074a09646ce89bd136e235c472889717ce0cd4782825284b30c0c1af90170c9a187c30d89f70c522c820b8c87b11d60a744db8c1b100a27044ae8923053a27044ae89b7183620144de88d7078a0f1c0b888991d860f0c30d899d14f227e45908aa70eda3d1458e4171853a27044ae86d9136e306c4028303074a26f446b889711ca245c49c888d02e2276403480f30672096410482131422240c7bc8a24920724e44818ecb11fa3d2c2be4a119c1215e47658a2493b30c0c1d288d7112e0f141e38c8d1b561a120b8c8050606225c1e283c71642353c3b98a2510c2230444e8ee502e21ed4343488d8c422232475c29d1382257436c89b7183620144de88d71e0a23ac491ca3b144e294c30d876d1ade292c5f68a368db329dc30d86d891d70e9418188d7066a225c6368805078a0f1c761888d8c3e186c778877316410a761e283c71b3a397430f861b13ee29dc51d8b210eb63bc44228773113a20144e7895d053921ee1e283c7074a0c0c1af901710f626f44db89c111ae239447d8c1b12ba225c5f383351e0a201410480f101ca29dc51d8b211a9e1dcc5128ef11eba1854812487b86060d7c80b83c5074a367430f861b0c1627dc53b8a3b16421d0c3ad8ef110c61dcc46388051396272446b88e704af2f9c80f8e5e834b1dfc22e8c2311790476032808b001220bc08e86450c920694598888d0c9229ec51f89fb0c9a0c0c1af9017202a095c51289bd11ae1d6476d41a5905e0694322887b17b6046c462c7531559225e015802d067121ee78f8ab2834b193c324882f074a0c0c1af9017034a21ec64d89bd136e235c472833517ce3c141be837b01ca08240aa8891118a306c40387750ed609fa43dc35f0ea60c0c80b83a510f636744de89bf136e235c4cb88e517fa0cd45f38f050412291c40183c50c9e19247548ecd110b02c43dc487b824a191430288968c531d6c778425384123b320d2c30306be405c092855f0c9a19243228a53141e2a3c5488a11202a16bc6d88bdb144a116409087f7112e181431986351b3a042404089bd0b1e0a6448b842d09262e6c587852b090d0476045811d04a606944e48c4f14b106960048065011604740d2880907863e0412988050eda1dcc40483c5078e353c032808b023a00240d283a504ae26f44db89c111ae23944ae86290db22894460868502e236aa36cc0b3015e1a1a314c257138225741e283c70c1629ec4ec8861160a227443d42579b3a397430f860b0eb627ec53d8ef084a70024032808b023a06944178a1115662cc42e48bd10786248a0d2c82f074a0c0c1af81a504a61d4c2b78809100a353c3b98a4704ad14a66b78d8f1b39095e1e283c706060d7c80b8257110a235c0008f051d5214a43058d9d1b1e1a0a294ca7b0db1095e4de862904a3182c6ce41a586060d7c80b83a514a6283c5478b310c162f446ce83c7078a26f44db89c111ae23ec60d895d066a2f9c78280e50412409208ec065001220bc04583a50abe047447589cb1392273446b8d6b189e239c4cb8d9d0c0a373c1d287530eb61d0c6ce861f0c0a39742af85d50ade0c0c6ff81a506f616bc2c680e3067200b412882571a4a1db437186df0f721adc05985290a62217c48684609a4b157c302858d01c60ce4104802d1c4a34943dc4e2584f21d9c3ba827f118e218c5458e25150d37fe2af83c31bfd3aa60598ea89b9f0c0c55985c90b1a038c19c8213169523ae4178809100a0f0c47589d71442289c529876d1e8a292a475c809078620142af882f11d6353c3b9876d0b5e39f47068dff137a26dc4e088d711ca25746e78a631e8a2a1a6e7c3c5078e0f0c1d28a251182373c310868502e3019c181817902e20ce472fc381041209fa6e7cdab0d0a3834302861f0b1a373c0718899173534962988d249bff16bc7068d9d0c0a1d4c4e88aac9b9f27444f14dcb9ade288a67fc7531505288e3a98b0893b3276450cc753168d23ae402876710120f0c2af8a9114222acc78f89d102363d141ab8b550fba1ddc5118b5c8e5b367472e861f085f1d7c42d411d80ca022c1d2830306be0474129c9cb1392235c62783351b3a038c3028dfa823b0194004882f011604745298753148d0476032808b001220bc2ea8805023a1dcc6a7835f0ea620242b7872c823b2014404830306be405c1d28a0f151e0474587804d04a6235c48b8be7066a382410480e5144a20ec76d842f0a561242396c629110a235c0008a830db30d7c5f382091e0a0e941818335078a0f1c80b8a251d523b6c7ae861f1e0223aa314c3c5078e0c0c1af901712b226f453e8d9d10ce3fd430f875b11b6216c63e800084a723a44de8fe711b2234c45c89191c121b6208ec9d904a6294c08e42538ea61db45a3411d941e2a3c5aa8b4b117a28943ae8dfe81172b44032800904a6) (ReplayFast.packedGroup 6 0x3e663028d9c9e0729743dbc7730eda3c141818bfd078a1f9c4d389ad189e22e46ce852f0eb21edc42f8ef1116200ec7814f8d8c2a185c7784f87952629dc3f386111f613dfe4db88fb0bbd3d765f382091e0a2a4c7bf87e7046e269c4578303074a0cd462788e71b3a14bc7ae4f8591ba26c47c0c7e714b93dfe05680b115261f9c604826288232d941b083a508213da62bd8f61985a1f627a5c1df0d453d262af862d0b1921c643886548117022c0048f458b6a3d0e41887f49e8330942bd4f279062172c3fa408b81162b42791c6630cbe3d9a787c0f119f1221605988849e1302dc05d88870d493c061e28ef58eea201a772cf931db7084c5414ecd83be100275ec35f17122ad2347cebd016e02ec34786a89d8715742c64ebd816e02ec3534eb98ed6201a72fc2651bff098415d82e89b4f01b44964d2586060e8c7e742e5934e3baa10dcf691009022e004821b177e2dac5b38eb91626269c4d689a5135e322448c8c1b18fa0b940458ca099e7139c6db408b86c23c1450b8a9714b619e40268d2d1a4a33cc403877501162c940788cf903462184296c89d039d022e02686450b5615746d885a308b2043c24781370a5a068c0454d259916141c2474cf39de214b42728f2c85cb3ae44d78c7d134a306c4d38b1316ce2dac54b8a5b177e19e44048805078e0f143b98861110222741728ca1956e2e260ef85b71ac50b9664483611a5a073c77a421b80120b9410d44119dba2d2a172c64516d62d9c75c89a7135a26946448c1b0822201c3b68b5905ca2adc2e684710236169a35fc1eb04fd0b961b08645060626a41728b24882319141e186bf156e17342084b7985c20ff235fcc891ea62f141b08a17152e296c6968b7916b22e2428386be96f30d846968f53142e2a5c52d8b79171333cc7784b798c8a194459a8565147b16cc5c4421b843628f4404421b843628f675e89ca843720141e283c7078611f452d8a9716d62d9c1b0876d0ee61f9c512886b134e26b442c88b11172086c55b805103be3c0c17083fd073e26ee76e8b4e8437322450b8a9719e63b6a004c00900c620bc10d487f8eb61b6c3ac885a8db7188433dc3a90ffd106e18c8da686f314c46b78f0d0d1218845bc4255888a241442f421b9206349451e8ae4826325646f18f0d10b5018e692890315d62b7455d800915ce20d43d9806302621914324864f0c9a2b6c2b2821b15ae1f944d28c1b100e1f944d28c1b135a246445c89a7189e192456d864d0c9e19145358a2f13d60de43bb87811706219c49988c914da106c5508f1f15b2186c3ff83a70752095220dc365009a3a8c13186db091a123c26e867b0ffe0e9c369876286f315945358a2f15c20de420d8aa086f30d9402683790ff30afc164826286f3219c43588c9116229b4781421b95ce2b741bc89a7134a313c60d88070ece29ac51789eb157626ec57087770f022b8c10d8ad90c361ffc1d383a904aa0d947b0421b8b5a36c42d1846908da048409189832062091417a83d3051e0b7a098c06310fe2022031c7b315ce29ac51789eb15ba2aec1e383c50ff21914324864d10062b6c512886710d6159445388c911620de44d389ad134a26bc6108c4f11722f1463e806315420d940988ad7009a29b47518f0304c6326c65086ad054e086a650c04d0dba116422d85a91e2a043c1858135018a2342536c2a505d104c655d836514d628bc4f589bb15c2326c5368ad90c3604c47d04a6d8b5a36c422c86dd0d5a2b7a4ddca6d0e0611c44dd8d490b5204844c147f9878a0f1c5738a6b145e27ac56e8abb19421f944d289af18ea306c4ae8de31e1a37fc3f289af12ba31d46f189a518363c3440289ad12320f1c76c87f899432aec1bc89a5183620141e283c715ce29ac51789eb15ba32841b287e5134e26bc63a8c4f12ba378c395861f1bff3fc48034ca195ae2b9c6508adc9b9f098c13082a105d1363e08d835a99431f9c4d7895d134e313c63a8a6b145e27ac6f1872b0c3e32843bf8ff11de132864f58a6b0fce26bc4ae8a2f18ea378c4d38c4f0e56187c3d98ae10e0632841e283c7108e3bc44c987510f0532863b3877b15c61b046504d2592062ba220dc11b083611e42d4441b94da27b47a283d50835018e2b2864514da27b41e1880302363d142d4835b15c211640314d178aca3e9264dc6b9045e1b7a64cc589191b1084636c4eb08a1248e2fe8cdb0b21240e00480651246240a611cb6917db1d4c5a8492395a6248c5b68b510ea620bc5b44b7f9b1e1a2a35dc6bb0ec529668068d9c942307144ecc95d0d0d248e1b08c98920701945b748eb8d06068c34548998aa215da43dc55d0b5a1622045cedb170501960048065105e022a08ec11d167d07c60f88fcc8db3038c0a1425790c6231c1d2830304ad0b16273901a8117022c12ccb3f168604763a98b38811704740328009105e022c129cacd02e31d4c563411d81160194004811d02e220bc5e883a504a60964322864f0c9a1b6430d8d9d136e306c403889910f60c0c4db88e506f60b141be89bd11ae225c04a88611706231c4488fd70aaa3b2c0aa82091f9d1b6612982590c8a2f4436c4259901227246278d9d0c3638aa129cbd1074a0c0c129880904b2186c0f7862996fe367212cc35f04b20c0c80b8bd113ee28ec80a425386be09641819017074a272c4e488d7189e)) (q (ReplayFast.packedGroup 6 0x29b60208b9b0d7d236e19a8c250af1236633987a3103d21964158e608ed31b0c362899a8d7f141c0d78b82892b090c139437181ca0c1c19a42579d4a2f720f9c6b50ed1016e1b883a501160024419805b03e616dc7ad41f38f6607cc5a683a5078a0c0c1af8f311452219435f41f3874a19e476e8eeb03e6280c5238a83092a3af47988256913b006c00e804484af16dc2d58aa680b7022c004836b06e2095c419868f074a0f0c44e805b1eb522761b8808b00123a6446c48978ca222f212bc371074a0f1404587b306060024536889d04ae0d7c5e381ef169a1afc41988658a8e236a12bc3c310ca0f141e38eeb112e173412b4897934e313c6ce861106060e946448897144e298c7dd489d94da0dc41d283c30116002474c889d1dba219244ec83311393a661d283c50f660c0c1b5835f178e07bc5098a5715262d3446988dd0d7e20cc60d89c30a8e367474c86050c4618943af869f1de219147fe486590663bba12bc361074a0f141e383030fd6269c4d681f310ca313c64488e71232367444b83350c22188c2b88575126226ec7ef82570e520e02536c371074a00245368f311eb6170c59183611f093d6e55a8aad1dbb0d8476e4f31874a0d7c2d58f8499eb1e1c37c4a6d811600244198371074a0f0c46c889d1e623b7477748d98012022c1b883a5078a1ecc1af8f851efa1afc5148f5b169a181467a46bf86be0e9418188d911a6237445c88e5138626c46ce84e70fd6284c5498b11169a013410987490ebe09841328a6d1192232c45f8b9b02ee1afc1c04f5b874a0d7c7ad8f849efb3e047be8605137a36727c2cb231dba2c6a7bec35f1ef93e062a3835f10661a7c3228f8111b2234c46e8bb7183626c440287670f8e1c0c3f38b570aba3f627c0c35f074a3d6e181833501c63b0a798c3611ddf10040ef8ab49d9b00cc01b859299d314fc6744e7b8b4a146c6634d798a3a331a1b8c08b00120dc4685c82d1cf50e8621e8b4e86e3022c00483a106e1236e1af81ef01e2234c46d8c2d1a161f4c6b485b31621342e468857b0d5a342c21e8b570f8e1c0c58849bb816602b42488a72907b194440243a1878a1ecc5b581f30b5620f45924371811600241b88b6b07860c0c1b5836107420e7c5e38a99156e20cc02dc1df080a0acc1e08199032a1aa40a3854700b5228e2a286a889b3077c0a343a186c20f0c18183a1178e136244ececd15590e861e287b3074220f65a783610606084c3f389a7135a26946408c8911722ff419b8eb701d615cc41e8931115e232c35986ad1eb91d862a885e086e30dc45b5472181a204221b8c08b00120dc4592836113760d841e18303073e296c50b8b4f04261f9c4d389ad191222e419b8f9309b203941818c89066e038c7a48b350ca22894613855d1b050dc654b808b00120dc41b089ba89b32adc4198ecc89670bec3e6437194b6285c6bc8eeb09662c944e58805128a0dc41d083a306c20c0c4d38c890e421d845128ef110ea13642ac855701ee3cc441d476186c214142f385e30a9e18147ad4721934e3224592836106063f1c77744b39dd6272c402894506de0dc41d083a3078a0f1c3d98303134e26944d78c8918fa1c843b08a251de2211c4c984d90fa615642ab883b041221bc78a87830966139c2f14761939620144a28371078e14142f385e30a9e15642ab86050ec2038c2c68b248ec30e8c1b083030cf20cdc104883b1e051c8640283a3078a0f1c33c8b25114628944308933110222740e78f81100a0e841b083c70f660c0c4d38c89066e084c4d78c7d0266044406589310e421d82451cb2511463e060718eee9ebb08dc712c2e904b9228e3d9877b0efe269c1b083c7060619e471288a31261389633c8f5c9147269c6448303066e084c10483a11f0200344518e249ebb269c6448303066e084c4d78c7d07420e8c7c080cb0266073c7ae889a9f03269c6448303066e084c4d78c7d07420e8c7818f5d92661d82781c87d113604440e781329ddf3d2459a4e25930a1d82045c08b0822094a5e3c0f11a3e1ede5e383348e4b079c14d827e83d307a410c441180123d1420845d991d2272c39244118116002420887b714ba0e9418183610fce269c4d689a5189e32244738997183636743ad889706663c0429787590e8608242ec837b100e1db471245d98a5e0c0c1d288971006221442d8257117e17647dc47b7874a0c0c33c8b6514a6283c54783611dba3bac0f989a7134a313c64488e71836367429784e710c6261c3b184950e4b0dec3928806892b269c6278d9d09ce32241b0852f078e0f1477886511f761252208c08b0012104477787b71eba0d7c7814f5d8f6e3e142d583a506062c8c0f78f038b6e2ad23dbc3a506c21f9c76e8f85134a306c404880515061eda777c3a516ca294c5078a8f06c23b7477581f3134e26946278c891836367440488050a5e139c77888630ef6261c3b14ebd878a0f1c1b081f31dd621947dd86111ddd1046045800908223af440489cb18ea1d4c7f58f809d7b0f0c781836106be285454a8ab51d7a046c02d835706b61f7c18c831b0b4a11a40234f03878a0e941818f8517fa0cd478280e31e06272c4e48c75189e239c3f38d9d1526181429787590e86095c3088ec316453c0e18183a51f0a0cd407183c5078e20146a7876d1e062a4c7ae87e71f0e269c2ae8c4f0b1a) (ReplayFast.packedGroup 6 0x27a483d8269080a06cc41181e09f6b00547da9058a03f0054009801720d628547418983140a41f44af835f042627944d58fd7140230846408a05203e186c7c889f4a0fb41ac50a9079940a005c00a801320f23f547ec507b904a1fca741c0771d05414e018803504e608b45028017002a004c0128cb120a541e6502801700260054839c70f1fb33f64012506f806200d424ac709092941ae3f2906b140241cc4f289a5183641bc00a8013002e00d403b80330682260c1b089e91f6241d283bc61b13553ec67d8807700ea005c00a801307860f5c1e583d3143a05a40548809100e19244a3811b18c20d6450682430eee258a83ac0771e0d41be1cf8017002a004c83789aaa0e701dc0198017002a004c01a836313da0d044d59071873e41be30d87fea0d701dc0198017002a004c01a906b12ca0d8c836c34713d93f7e7ef8a04a0d700c45c450698d6e1ae441f50678bf6147c39b50658f3e19bc40f50638342068c4045061903e1eec40d505f8236319282ec11b0b6e122282dc2d90499416616d824ca0af0c1c498505590523572829c3d71439414627d853689fb1a2c27e8534a09f10c45c8504d8c221ffa825c489128d41262a886110af1411e29887b8a08b186c6ce50278b62409a821c291073941064548218a07f141c36e4fb58f463ed281ec2910e7d40ee14883e3073940e64138816a06f1ac441f4f9f8e121fda03cc0f11f3d00de03a8037006601e42c78ecd0abe18fa815c017002a004c812c70d1f71408680e8fb8a03f005c00a80130ba23ee463dc82f18f540763878fd4a02f0e7c30287fea02b1dec43350118182054a807c7fd0665403601b80310a8e16cc2574ffd8abe1642478c649101217841e18149072d0ec61d8884511e13fe62d78e0d8aba38327fbc5cf09b137be5008017002a004c8058d9d136629163028a450abe37ba7fac84511e20eba7f9c8d113493fc61d983949fd70b4417f4e59878e39627e6c5bb0b4501de00b8015002601da7dac7a501513dbe11f83d306b501de4d58017002a004c7da8017002a004c4d580771ede20cc5004f6f802e00540098f6f13421f947f589a7189e1ffc18b89f1074a3f327f6c2910e713fae3ef8017002a004c302861b1bde26ca7f0ca050e9228327e4c575066d3db63c38faa9af7308449886cd0aed275e29a834f83961a2a03bc017002a004c7b789a10fbe00dc019830f130601dc4d985910c0a26ac3f289a7189e36747e440779af628141a78a1d002a004c00b830f13063dbc4d0807700ea26ac4eb836113d20bf418b83d707820ffa4ebc017002a004c7b789a10602277c4eb8031004e00d43f589a7135a32245e28333066a084c106821501d603cc4f482fd1faa1c44382826f13ea258c11686ad0dc2116c7e24d7b869e287400a8013002e0c3c4c1839f13560e944a883d11c1e206440d84010f2a06dc054468183be10121a7c017002a004c7b789a1061e260c3ee8077006200d47f089ad178a0d3c1b089e905fa35ec7ea434f802a004c00b8fe1135a2f143ee8077006200d41a7868105fa35ee3828a0504de258c11686ad1a7a1b7c4cd87670e720b4c6bd4681802a004c00b830f13063f844d38c890602257c340839f1eda0cca340c0150026005c18789831fc2269c4af8c8906021a044b280f11eda0cda340c0150026005c18789831fc2269c4d688b912be1a0420388011fd51a066448c211902005c00a80130602277c4eb802705c22814109833704ca03c407580f30ae626ac3af893117ba1ac4613883710ae216c02886231f210d3e00a8013002e0c3c4c18fe1134e32241808033006228147ea895f04260ccc19b839f01e2279434081df08020d3c09e4681802e005400988010d02260a7f5c1df0d031a047e44fd5806200d47ea4fe1802e00540098f6f0fca26827eac2fd04ed3dbe7b78fcc9f7f3cfc45282169f77084c4ef89d7004e1d547f08be09f471ac435988369edf004c00a80171ede26aa7cfc2131f460cda7a0c213087a2f8419b87d31e813dc600b801500261c0438789631aae257a49ec93d0afd3dbe00b801500263fac7b7898f0e1a3ed27b7c017002a004c5028fbb1f3e27e45028fd51fd60c047b78f7101e21ff47df4f6f9f3e27e45028fd51fd60c0400b801500263dbc7dc4fbf802e0054009843d0afe24fc46e833704263efc4f44fd59faa1fd47f68a049fdf00cc0188ff29fdb005c00a80131f753f567f58017002a004c2de896506be3f544f44feb9f3e27e41908017002a004c50287f70fe616e42de85b513ea2594500843d01e2186c2bf8317105e24e44f88025137a29027f3c75f1fc31ac43598b909fbf005400980171fb31d4c4d54fd78b9e0054009801713561fd44168fb49fab1c3c7da4fcf8e8200927e6c30f13d90d361a686fe9f970f44412881a9f930c5c4a84fc78f2e3f0e1f388189f7f1c3c7dc4fbb905e3ee63a980249edf005c00a80130e021c3c386896312be3dbc4fa4fb7887e10dc5c84fb5804a1d4c5024d9f8f36367a7d9c5170c013ec6019803103a6045c09e4f9f8fbe16bc7064f878b563b0a7c2c10506893e0638684ae9efb154477d4f5b84262b4a7a7c397055e0e72160c1b10d4109f616081eb04f93cc63ea83329ddf0f841ca4ebd9502006c00c89a29d3332c46dec807045a36f2612c6c11e9d2f7635983051261))))) (q (q (q (ReplayFast.packedGroup 6 0x3561a380d51c2d004e00982569e47004c791489d802622724e8c01313a13d060098f7a9e07004c7b34ed780263e5a04fc013013d0276009809c808b004c0224a39802628e2050c0130141011e00980469d1b004c746404980260122518c01314613aae0098eaa9c2f004c70b40818026020274cc199031a0e62741c18b02d139de1568294998b004c6624e0d887a36da6f7c013008e01145f44d5f83260782662c7670eda28c44b14c638d821bfa614c6ad148a2eb478a8b8304ba0a945cd4bad84623e3c36f4a458422082c5c84a1d879639da50ac20d060a0cda502c3d706b528062e58ed693f333142bd49f581e209a24f8c12306ad27b638787fa93bf20c463146298c522f9a432c6c10f3a3fb234dc79910310d060268f2d20a2123215fc705195909a621e8c29141102a62e587f080ef19b42d1406388f616a201bc43d1fa500ce0268e988063194c404402782460d7200bc829175900561d680ed0675004e03b80a9004e28741eb835706aa00c40098819103607047da4013940a005c00a801310523ee2018c027143a018c0188a150e2641ea018ca05002e004c00a8077004e28741eb8e1f12c61ab41aa822d06ae09a44d68bc50dbe1d9c11f869a804f28140548063006e005c00a8013004e00cc4d087e9135a2f1401887111f7100ce5028017002a004c81040278152281400b801500263ee400b80150026257c0548063006e281403b87b3006640ac38189a10fda269c4d689a5189e322460d8e83130628a44a883cb06aa08b4126802705b60b3450088330a8e1f3201ac9f1049900ce01989ad00c609a44f640338f6602a4031803700ee005c00a801310ca25441e58355045a27944d08269134e26946278c1b0066260c013900d140100ce03b8033006a0ecc1a04027940a22e44ef802704261d743af8e5d04ba218c46782e9057e0af4403486580c621944f6ca1513cb16e463d48658152281401b87e9134e32245148e8313d902a600b8015002626aa018ca050062005c00a8013006a09cc7ea8243045a0094658896280eb0f0c404406393ea018c4fc8037002e005400989e513421fb44d38077006600d403a8fef12ca219450e8a4520da2804502843d006e1fb44d38c21002e005400980f1015215ec08785512095291601b87ed134e005c00a80131489219600b8013002a25944328a01148b26ac6278c21140a01dc0198017002a004c01a861b20e237541a080f1130521961eb886480eb27d403189f9002e005400989e5134201dc03a8357021e046c4b285d30cf229144328a1c948b01dc0198035015241b24f8c2db1abd02a6502843d006e1fb44d78c7d134a306c4d38c211902277c01380f10afe15ec09984e70fa61554831817d17c23c0c10a8b9a80eb28144fa89f9087a005c00a8013134201d41e583d307aa05a405489ab002e00540098fe118c2251c2a889e98c2236da031c03700c6005c00a801313ca26843f689a7189e3a0c4c18e0d0b5627a41e589f11bde26aa4f4ce0d0b56005c0098015203e01dc03a83570246166c0f089e91356005c00a8013141a0e7c52287fe941b10041fe87c3106927a603b83551036207c41486ef0e29279603189f5006e005c00a801313d227947fc89b293cb280450280150026005c7418983087a41e44af89e5141a25bc61690770aed2836502843d002e00540098f711412009407980eb0eae3eea4f4ca05002a004c00b8e83130627d47eb883112ca318c4fc843d01e228344b78971185a23742bf857b0c0a153c3eb8551066e251c10986570b6a27a42d0869f20de143c23d4a0d802e004c00a8e83130620c463189f9140a10f47b88fd89413084c7a087d517c1018e0318a1517f240724f2ca05002a004c00b8e8313061f5c03c907d13c9018e01b8a0500ee00c400b8015002600d43f689ad178a018c4f48273047e090c7ea822d12c6009465886ad20a6287436f83570ece1a6a031c077006600d483689f5203a00dc3f689ad123222e44d38c81141228141098321002e00540098063141a1d244d544818eee201a031c013002e005450289f5087a26cc127807720b2258c0318355045a3864240826080c71f8c1e583d307aa0f5c4f880a900c61e2c4198ecca0b327d43c386c10df208b4130804d13ca407e2d88fee941328141098017002a004c36a8c0d0d561abc504899b0f0e309437c8459045a121c12e852305c21f2a80eca05002e00540098fd89fbf10cc35886d4986b043c61a4fb1845a09ca766c53f0f8d3a6622d848c8d37207c0e08673015109a63f68037802e00540098269136600dc4d08e8313060d8c4f285b10026005c00a8269136600dc4d08e8313060d8c7f789e4806f005c00a80131d06260c01b896506be27a480e8fdf004900de01980311dc217240a38ecd0d3600da134d01f137a26dc63a8c1b0fca285413490751fae3a0c1eb8fb084d300540098017203e26f463a87e5142a3a0c4c189b7183635ac502807712ca0d7c4f4906f203a09a44b180251d32287280fca0500ee005c00a801320d628547418983203e25d44e49059143a41fc4b2835f13d241bc80e8963004a3a663b68e98a0ff41ac50a907d8b7a3fba7d8c3cb13e2280400a8013002e260c7d88902a0b341ac50a807707ae0d5c08d826980ee0f5c1aa8357104a005400980171d06260c03a896506be) (q (ReplayFast.packedGroup 6 0x83411a48398f0202ee40382c7213102de05c80b71a4d01ce0398a791eb2269c610868f150202dc05a8d67023604f42dd80e314ea10f469c857e80e716c46b3406f9a422a54670807314f22a643478a811072026404b809b00de182c23f855f1b5101be6278a990ffe0e7c7ac89a5183601cc53c8a990d1e2a0405c80b70132025c037809b07fa0f0c1878809068a221c32286490aba040405d847f02d217f2039cd21152a32a4713807281771a3c5408099012e026c1e1880710121d9c322864908fe15942fe839310721d2473140738d1e01cc037856f0c862a64540861b1a422a5405c80b714e202ec3b3880707860ff44a1cdc10fc902ee3478a810ea62a4441c8a21017602e40558099012e277404d8f59134e26bc6f28c4f12ba1d2436d8a8d0e561f2c324847f0aca1ce44a18de89eb334847ac4ddd8b2616342b084509a43377453c8d211895427e01081089a4320bc69050959ada20326eecddd212a2a226eeca991bba1a3c54087530c362a4441780b9016e101420383c3073e427642988069bbb02ec05c87670eda3774548509b887e36da4a1c68f1502026404b809b0c8a192423f85fd099a250a84cc6ad0dbd425e1878354a12b2a643a98a910e023722849c1f50449424618b8e2ca11f09dc13a81f50451250e04b806f1286007c149816892870264038894302ce0a52846c42508f5422e3ba87b88c2b185c30a8b9aa1130a54843c7af0e71389e1e58e269bcb02ec05c80b71bc9420e31287fea0fb188c21c85769d9f0d5c767835a9b7736ec2ef4fc19af6110a684cd090ffd3d663f28a949e1315ac3f04d8d81e20cea5ddc56d17751a3e7848a95150a2a646c6868e9e132a147848f5915393c264158f089eb3221c54c80bb017202dc3f28753134a2a4460d88330d4a3d643e64f81899a17ea74fcc1d100d398e39c8a8c907320e454c4dd3868e034470b4c3986c62f1c0788c389b2707243424d89885211ea6c0c7e517921b5241cc8871071354e0b3839a9a2b20a46a948399a2a2a1441c8a950d822a243f289ad178a269c6108c810d8e1b244a187dd0fb61aac05d80b9016a364c6e98d81068e081c3a986d5152210b42c88a7917c229d438884a91b121f2a6c0cd810fb6026404b809b01c6034c08085fd14f2412423f4dd39b021f743ed8099012e026c4fe89e114f2038c069904920f9364e5428839152a1b0454487e5135a2f1445c89a7191232044d886c70d92250c05e871f1b021f743ed86ab0132025c038809b206208a43a9875d0ebe2a446c98a69049a0d8451482130daa2eb42168da7112610dc53c859101a20d62449c9dd0156217c5108893045e20fa6d3cc89189e0eb4731833a9127288405589dd10be216c41f88bf060a0a044494d9392861f6c05c80b5013609dc388847b024216a26c0c839152a360454e8d930c8a1f944d28c1b10120f0c2cd8eec9b27364c3ed809b21062a126c9ca851b26374a6cbc9a7134a24bc60d85df0e4620126c9c0b7150a1d4c5488fb31b022a74542875315221b1c36489430c8a1f6c05d80b915023a7c6c985890b1a034c068860117e61cc424987ca9b271b045448a850ea62a4436386c9128602f441c8a950d56288405d80b5015627740398a79210a1f9430d84a7095e269c4d689a5135e31d422c871118422f1460d895d1bc61b743708a69117a20243428781045e1d7c0d084349b03364c54888291b0134ce6d385349a5f24a429a483990722a12694cd6b0db920e66cb85af1b2e29e441c85b914e920e66978cfb152234a46cb87ef017602e43e68cfb152234a43878a691b2e10f48438a89110e1aac51080ab13ba1d9c3c48731153a2a642da8a811072186c3af875d100a34cc4e589390b7a15fc7e080ef14c934a667d8d291521365e5428d21150a01cc3ed88871b2e29e42c4842308a21c343fa882d10422a642c687db017602e404b809b0e921f2c54687310d92250c06980d10c0219dc2d14d978fb602ec05a809b00e615bc54290851b2e2a447c08a99210742243a48a8d0d921b1c4a1847b2105422654290878d8234ba842c42308a9420e09085a490731f6c41c508182ce180273ecd6d100d34ce30d870d14ea1c3c534896712de2f8c6168c9b0dba15fc73e845b1a65354e05d80b90e92354a83fc42308a11a3e2da868e9e131984784507d8bfa11fa83cc5350d1141de082858ca0eb1b543ea83369c4f02e405b8e26a0e30f2c1a28189171541be188839498db2dec636506d86b2416c1ab506b8042042a82cc3110686414e1dc83bb0101412e1f187a1103d3bd615e8ef4a0571ffc3ac83a910b523fe47f89cea03f157480f50218ada19b40b185fca03f16bc2c445998ad218042fd80d30b32162a792c5571e4940761888f84a01b1e4432f85209ff324bc2ef8761101214140d380c102e60b2c430886b1706224441f8c2702a60c244984fef8c921f944d389a5135e390c6db892f1836257421f843d0ec220247bc8683034e0b2c5c74ed18bce177c0d381771da13f8679886d49fb3151c2df869e9faf090437c41d1905e3f5c20081d101013f5e4178fd585f60ffa479c3a507560f24479885a9f773c3434186850a4e05ec5ce4fb58f4a3f0a7d9c54710661aa27cbc06d13121d8a7bdc6cf1e613dc62af8fb31a193d9e532801b003a00644b2444f8c3a1a1212bc49d089d) (ReplayFast.packedGroup 6 0x2276037889c9e8301bc7a04ed780de3b5a00dc06f003500660378018803b01bc00e4eaf80de3aba5ebc06f17ad015e037805680b301bc02c4bd380de2f4a040c06f010144961548ff4a247139442f5121842a0aa4199511f8e061e4423786fca23b01bc6938019003a006c02486fca23701bc31a863301014466082819103263e143ef858ca22f0ad41144f6580de00747b24df780de19bc3388df6a22b2064845835ca0a701bc829501380de007480950a180de0d6437d90a10df1444e28c91118aca180c05a85fb221f063485d4e678386399a886c45d0a4e123a885c58d0b2216fc228510980de18dc31c8080a20f18cc30051058e7a1cdc16b8294a20701bc00d8019003a2542880c73722021cea43ac87510f9440636490ff85aa0a5287ec197068927b641789ec8993008c264829697ef1c2c5fb50fb82420d7287cc7a5103d3fbe72186070aa21db47f750bb837242ea806c4790a7e403287bc43d090d43d61458738a1e70b3c3e550f188da1682877c3730bc143b68748ae4a1d71ddc57150e9a19a2b7a873c8331c7d43960ef86a6a1c722fc42d50118bca177c0d49010a1c31e5440b50df845a426286ec6af16f9436e08f809ca1b306fc070502d8a1a40b286bc1d70d4543560048ad4a1a71a4c3e6502982e640a2868c5b50b41433e12586f8a19b1d4c57450cb983623ec40488050bbe0b2c2828d12a1931d2457150c789da1342862caf504262af2861c6030bf606340b450c180f6190a85fcafb217b1d4c57a50bb81ae05a285cc06f1036428440b4db9961610f46dc50b780de006444e499d933a2c643088b289727154c1068b92a16b42d430185fb031a13c432150b58a1a13a42a650b39a22180c2fd818d09e6190a858c23f06a942be16a8738a1570f9c85550ad8ce61e7c40b50ab8f422062854c2dd0f55429e3a08b60a14b01bc00d801d003226aa851c73714c142860df8bd2a11b015413b508b85b6349a81bc1230b45349e0378d269b9337245a74f5980de19d4757801b00322f1e023804506b9105e3e9841680b70c8402d4411849e104203cc35f00f129261b18bc6811720040454065864201923d4c31b14911e9e0378189010118f63d380a70f5118ee31d807d0c7923ce1d688f280b7093c02d441190021042522c02d1489022e190808a80cb20040324f15807e3c526d5c0af1b553ace2b08eb29e43281c79049d18aba2742781c51f1d25350635a8d409d571f6c75546bf80821afa74dc6c51d3536963648da49ddf1e646314ed3862e3bba0f8c29f03e1096e169825a9cef14548464e6383ee39da3b4c6c10ed1389e5a9874316a937fe3a98b549bdb01bc00d8019003a258a6f2c753159937267698b609b8301bc00c801d003628c26b3c1c106b934fe567824316ad34e607e80e0992f01bc64b4d2780363c0a690c61b18a93456444893e99f70c3c0394ca786aa31a61e18806950b038c1a2406f80de2a12609c31d0fc12a762ae87e095331ffc34282a9152b418c7dd4a918c92182c3414a8d81ca0cda544cef521152a0618b83e106a929e61878a7582360d62538c11b1d9d29a600f810894cb0c3c70b8dd3003e41b2510c64d18d1277632688bc936304141a349038b921fda449c8251dc1221e0fb82248e5b20fc22f86dc8d1f10f410380b98afe02de071834a816b159460940ab84760d52037ca9919f62a440378d151539026600f809881371b4c19d409983ea385a04bc02308a901ce1eb835480e3038c1cf834480df3d644d688b9134e322404d8099012e01bc8188d21152a02ac4ee807314ca0d8c0388a69042602d43e987d71b020ccc19b8d710552139420780ed00da218c48388cf153211043a9804d1bfe3a8a05ac0b51512026c04c809700de40c40388a6904261a3c5408f59134e313c6408a210156277454c8e5d0ebe1d745ee885f016e0c1c41f87531fbe2a446f68a74816f27740558d21152a026c04c809700de40c43478a8100e629941b18f59134e313c54c875f1cba01c4534875d10be2f741098c8914420cdc49880e5206d02d654c80b51eb2269c640809b0132025c037903100e229a41098c0d09ca1ab40398a650d1e2a044d7895d135a2f146278a210156277472e875f0ea62f74498885b00da0c1c41b892d08163f7c36e877f1e6614d40e4864f0d1102d67ac89a71902026c04c809700de40c40388a690426348454a8c0d09ca26b445c8bc500e629941b186ad175a1a3c4008903191226c43eb840f06660cdc15480ed01ca329c44940719eb2269460d89ad178a269c627809b0132025c03790310d1e2a0451080ab13ba02dc72c888700e22a64396883910cd01c6544868f1502348454a8f59134a306c05b88871cb2026c04c809700de40c4181807314ca0d8c4d38c891902288405c80b5015601c44ee8d071a7e1c2c3828207045229d454883371fbe078c78080e51709221e3478a81017202d432688bd100a2a243b98d070e0a2a4205bc68f15023d644d28c1b14e22a6405b864d117a2014544877315221c146e440b79a422a5404d8099012e01bc818868f150201cc53283631eb2269c6278a990ebe397412789af12ba31f44d28c1b135a2f146448a210156277467d875d00da218c5cd892d11660f2c18b80b71c3e0e7c5448f7b10722e0c0e4864f0d12202429a8485a04612142418d810dc2))) (q (q (ReplayFast.packedGroup 6 0x157c011801f238e05a4913807d246f4874228428d851a08127ffc3e307ca006a3a2c745241a34447ff81c3225d400e5b2900316993ffe2ff8165225d1d16011801f1ffe1f6c22a8d1100fa1d142fd523395fa2bbc5248aa2a15f0b748574c4d91ce31327ffd20d246e126c2498023085a1154688923500fa48cc103801f003605a416e85ff0e6e191491d8e9b1ffe1c346f983c3248620244e5896b2479490e6118b6e9fff081c1e18ffea4831d4c5b44fff9be647fc6c08ffea47f20cc3e6523d8daa2d245a7874316953ffe7ff8b50a477007c0b485ff00360b3c16e881324731f348f152378046114a919d233246b070c0dd85fea467007c00d8c9702d20b5430087df040948861f483e7003548361e5920d24421274052855f003e3dc4913858ca463019457f922f95ea1d2457c522da44648ae00490bea4530c6490a810704420202913c18902d1489628c87cca447002457f5221814a0f2c9068023003e114403e81691ee1487e10f8204a43b12742c6521b860631324fcc9f90fc904360a18145031e043290cc6b50dbd485e2b285a0a42b451c1a15213893a124c2d0521196de2d844258b58a41f1f945af51e9a3d22c6a906c3cb014a344400f802308aa01f40b486690bfd482e33785fea4131914902d20523f9481e36a874915c6084c5655205a3de47fe5af8b4d0e922daa7ffcdf323fe480c6c08fff16bd480e5a48777168d4806413869ea3f347e457551ff900e272c4b58c750daa1f945a651fd9d0e2dba8fdcd8116a147e65b68ad316a247de1098d80a3eb043c1ac51f396d22d544258b5ca3e32d244258b469be737cc5a486b5168d47be6548808a3db1b143f051eb847608128f4c61b1671479e3578d80a3cb36948f1ca611b9147865b08741169d477e5a691dd96ca1d4c5b54cc5998a1db43b5876912c5470e04f809d01423d9440087b30f5a11f43b3855f0c5a1f944d28c1b100e20141e186450bf61ccc262854b0d3e30dc316855f1e9206248e1816907f6077c1ca91db8622336a8ecc62d10663f628ebcfb912c1475604084c50e6d474e31a8dfaa3a301f403f83c0a1cb20cc87251bda37a42627c0c56b1f01473e0e48685035a04da8e6c2310ef21b7a8e5c6630cbe462e00d918a914720cc45142f185e247261e9840497272f845d4857f172615da8e3c55f1ee237c430051c58f161e3485b51c38d421624277854aa383059468651bf85121cf28decc150fd546ee279914691ab151c46a51a5861623428b8c799103d459e2b4811f0b51456e2ae85b120ed455e111834aa1f7215c0274f59820a409a771c14d1dc53a1655b8b671d0a2d0a757d1570f4b19d433987a51026203c7578f590fba3702757c6750ce63abc12590fb0fba0c648d086fea1f7092c1ae91670b3e3a6a757c31b0032092c87d47a5a2ae19cc33a87a502420c6c00c83e722291e966ae91570cea1e943c787991d5e45c48cf5157a2b6455c676515b803e46248ad83e707d245ca8add1890636207c37a90faa2af469440f90f922b638748d085a922ae1f7c023835ca34b0f9c1f4881122e245cc8dd80a10d8646941a986fea37722748b751b986320272730c11b0b6e169c730881707d22f4a878c5ad21e146de11f835ca36b0f9c1f4801ca367163c5288108a363046c78f8eaf235f08fc1ad51ad8e1611ac5b951ab964a46a67248b1aa34f0bc413751a5803a11cc8ab51a3822e0d6a8d0c4770091456e091915aa33f25847e7899aa2cf009c1ae90fb22b6459c8cb8044804f0fa4013519da1161bea8cdc12307aa0d728c1c47907aa0f4c8c1519996a21d4c5b7519788ee1bfa8cac3cb072d464e5fd91918242459a8c7d0a11c3d46364d485ad0a22384a8c3d18716d1462e00c801d133d461e8c38b62a31304842b485a8a30f1d045a8518587aa325c18783d3216e0d628c1c01b22e546063ce879b216d45fe3c88793216d45f6454885ea2f71d245a351798f1e20a440e5177899a44128bac30f1c3d45ce23b8479003201228b8c2490d8a006c3d18e70a2df44746e086e90fb616a28b6c24b1e8216a21dfc3bf03c141462469051092145ae3a98b58a2d30c3c85851678d8a1b0c02251659c2e042c03d8224a2c71d245865161956e1d245584c7f86ca01343f68c7f0269457e3a48ad0a2bb0d940268bf0a2b71e8c3d290b6a2b32efc0a251579d5e159c2d45155993a1a1a8a9c3150626267a17fc2cd05fd454639d873704060a5280ac77d2029453e70788190f2a42da8a6c24306b1452e2e6830f14f2046c7838e1519a6325a8a4c6110bc91f0e3e182b6a28f0efc1de8080a28b15443038d18a28708b453c513fa27e17f28a0c55f1a1a44fe2fd815f227b1314040513b8b5e36c289cc7130b8a1fda6f3c5c50e1a379a89bc3e721f12e461c1837f06120c2c1d483a71721212e3bb884b1a793e3610f8342907b269c62783a5060640646ce4615934e26946278c1b1e0218547c6877310793e361e3875b1f1a219c8154615934a306c78089a7189e1d6c4048c710ca6219c5c18615205544d630b8b9ca2670a3c00d51318f821a8a897c3dd003544b61db83b5010144ae1e583549a27201c6388d12a2530a1c1ca50ff872643fa893c78b0f1a00620e8c1d10d8e1b244af41d18e6e1cf416b878b202501be03781d0a0b301bc82c401380de004a791c06f1e45) (ReplayFast.packedGroup 6 0x376812865701b94b0e3c992b585ea48fa92acc1b1af9227600c889d1a4e0d7206ed025256a0e1c06e849d092619a433685a50f5242dc20d8e8ca49b33f48dbc4551a22180403e90bb0b490376646845108a601f48838e89217606f406e924d0cd246dc959524d8e360d743758a4d2499409695a92bb0e22409441992b12581409695d90b3089a4094926914724aa161c1a252c1893a126c34f52bfa452040402252bd8b56122295dcc8d08a213cc2fd52b5870e418495a87971052206295cc21315d14ade17a87cca56b19bc3389234a56700640b452b18c5a33f292ac5fb1e0602946f8520f98ea1d249075025a04a0c6418d809f013a4952957c21323cd4ab6956876d0ed62d4a956cb550eee2d721c2d29f07094a962af913b254a169294fc311253d4aae3868450a5530a2c39e4f0988463c22953c71108a14a9633490b6a5471f8418f831d1d190e1e1e58386a54325846c089a0a53f0c74113529d8cde1e7c735529b8cd6485a1c8c31107214a661c98602871f06fc85b4385871e0e1415b52978bd61cdc28f87ae84af160412b52958012440a948cafd1b3a2b9a947cc530fc906362b5818ca51b1f8474083150139063601084cd03194a2e5818b191ade2c82941c63101014a0618983151d1949d64de89b718ea306c3f2880716d948561879214a48b081404f523995de2c9c0458ad8a2ff42fc57f501d837e06ec04e831b01c11d1600d90a50032475a1c3c745070e13cc46f901d038617ac3349287003a42dc22a8bf308a140761c387c389e6237c3e18dfd893a485a3e1c56509e6115c2c085a08e8b1f0c0e183870e8a16042af84f311be19a42d283d3216d28d646f85a50e0645fc83f86fe90270b746fe47c3a3c61d143e1844910260e1c2af862d07a6161c388924d09e6451c51a902506891f0e1c384f30e8a157c64687c308a1205612186fe90270e1c3a2862d203a19bc932866f102a204c0e19239246b4294904c01d00363a9e00c8ea6a03b1d142af8387203a0084210818ca03b1d142af8387223613cc228849b07b2407451a502586320c6c050501da3c620a43ca84b2946b28d46f88019031928d605281bb1be2180a3a2c38709e6115c67e923b1a220f0c3a28a3524121c348f14a359a220e1c67e856b0f8700840c6c18d0c051d16010818d0ad6180c0e18813102a19bc91c801c831b06340dd81688723414c1a44387a51a48d49228a35070e1f0c93f83910e8a0f0c80e844912c226ac812899f01421914947501da48a49fc2af83c3191a4a4c28f801d24ea4a023e1c3dd14690e1e91a92450abe28d41c88745085a3e045dd91411a1a17ec04f8961014201fc1458387191a127424d90a5251a4a4439c86ab0b1a1d4c012870d0e223d944af928b25061f0c5db8227135a40746aa8964a523267c04f80a107861d9c94a8cab1ec94a361f08a34a5071b543a982070f86009291aca3507221d141e18d11246a420494692912526205428f801d0c8a114c0509283252b1c3438387aea5271cdc39d87db07261802948c2dd16f6027a946c5fb0bfe1f6c1c9873ca5030064940526f8aca49ba739c56d1ce60062636c1bb013a15b42fe4a3587a61d141c88a35248a157c781928d004200647b8851f249e4874636528d87a61d141c88a35248a157c946849d24dd4a3e8f78f64a51b3234300816900fa01ec83f9104a517007400c8d810ea60094388895f042640c4083928989660202636cc6d25121142781c55f0bf617f4646924f24391ede3f383030f6d28d66889235250e28d492c85fb1e06147c842928980fe440251acd11146a007430084550fb601fc882528785ba3ad48805281933e191494052859ada1202941c9a123de267a940c80919522682939cbbb24e617ea93fc0190a2e4202784c3171e1142062b690809b0f451c18a8d8680270c3c0098342a4fb1eb46e05279a4f22bfa93dcaff16de49e60458ae8a4ef1d0c5b25237861e374c1ac520b8002278a902c00916010e46905855f246e1d148e3816724e617ec1c883e10abe48143f0842324eb16bc74652058c8a0f0c90252739be210840505271a18a2b5292bc5ab24d943ae8758ae0a46f482c9228745246e0f4c3349256a4df19a400e80191d1949b62d18db1216e04842398048a4d7124c2248bf30242027a934d17b16a5499e5b0877716b148e61679238a4cb126c2778548a46f471c0dd924f0abe17ec2758421246d498611382b6a417482c8f1525b80320092924c56d2457475c4d5520b8e8a482c91592491a221c34229856b084618041c887e0a49349241e1925a9f9f3f3c4b0525ba41234445dd85fb0ad6492e75389aaa493344491a925b24ad48ae9058d110e8a492c30081670722027c21187e0a4171d141e98d11246a0f0c90592612492493c51a92590bf61964904870d0e2637249159263861e2782930cd110c02497e3ef856b0ada4976022804706b1482e688925b146a482a92dc66f0bf649662b5856d0141482e9059257803a006492acea72149494e3a48960946b007400c8a3508a94946103826ea49f034c913524da3fa00249188ad4a49715ac2b6809ea493114c22b8021146948ee24d84ef08ad483632291ee8e8b48ec9068745248a44ba923c221056d48ee9068745248a48ec00d5245838606ec686523d8e922d4a91dd23b0d9242ba91dc0a30e8a)) (q (ReplayFast.packedGroup 6 0x37c62af858d0202041c18892d48937157c2c6810120ee4c2c24d8c8d0e36016495d84d50cb237c4789c09f25f137c610f801b04720bcc137449b8abe16349858101020e41dc188849b089a1c446f8905301020e5414582871342266c939896512c6257c4cf864506ca3c4a985c101020e4c0e188871525ab113467ed05301020e54143922a88a733f422951e58c362c7a229c0dd08a60e1c8f2871108aa01fc64a831121260d52900c8391739479606e8d112102479491551c7987e4b54122428d851a006a6f8c65b24011ebe3c491d481bf1cdc44e87ae81bb03748e380df0e1a4aac6468df081bf03748e380df191a11446f8c4f30b5e157c968858c81bf4c0c06f80dd0e2648b48e3844d01ba1c4c8a389fd1be2161c88d834b044248aa6f8d1c7093a157c2c68df1238e12742af858d09263a0496e530584960d52981c0dd13be471a97dc09f0e89471e06f80dd08a61c3438992fb238e48b297dc0dd08a61c1c3898455070e01fc187835521264bea8e3c0dd08a612747a14df18abe4b448e38df1014a493a4e2c89d20ce2712373c5cf1e85037e06e838701be1c1c646845108a601f4279855f25fe4b443f0858d0dce4c2a06fc38701ba4c1498180dea61b1cc43f040df8abe323422892bb00fa13cc88386710cde4b4474492b30b1a037c3d0930b8fde2062984ca1916a94c1e1878cd50fc207e44f0530581ba114c981c49d179d4c065b3861b167d03fe07f8b58a5ff1f7c30084d51bb54bf62b286570bf54bee1878f0714c94be669390b706b54bde28d847aa5eb1f946058f2ca5df0e7c0718348a5d72bec0458ae4a5c3035c0224c3d8aca30f296bcaff15e6186c57752d5838206e42ff52c78cba343496c81b125631eec3de86a4a0cf132c833529d850a0bb617682b6a26744cc919526b85660f02926c565014a4bbc33685fca48b132c32c85faa4671ce484592450f5d46de1bd9089834e0552812c2a50f713fce1c0837d058609fa75acbfd13d521a60c588689d3703c44fc4dfd94fa29fa66bd23315a9203e8be8216893f27e40c08db685d73fcc3f242d19b823a6c51842c181a2011206ec38725ae03743ed855f08aa344403f873d220a07ec96340ff8c362cea06ec0ff2562037432e92bb0bfa127424d82c081bb037496b80ff070e203c32c82eb0e2a1c5c3a2849d093e0b443ee90b085a31d14958889d1a221d1444e84c50b1a335c16d82d104de37f4040821d013e03441ad4dfd831e06541fe4cd7913a131496d8739050a4b5244ec73705ae1cf2175d2d701fe0bac407865901ba4ac41c392e1236e1c7424e844d113a006485b801b2206462c0458983061e409244ec6c10f3a4b6c39c828525aa1632407c0ff256217ec7818d1085d74ac432d92bb0bf617f424e849b1a221a840d88f0281ff37f433680dd25ae203c8db87151bfa22748db86690e8a1274249924d089a127c07f858d223617ac8df926a81ff19a43a28eb501fe0bac142873905b64b7410e826e81ff3ad404080ff19ad3ad636492dc99af335c04f831925a5335e00d9088852b1cec0538294913b03748ef80dd25ae203c8db8715070e12746fe849309364a7444e844d0ce2335c97a8605223617ac75a92eb21493ad63d08eb4a5eb037496b880f236e1c5424e849309364a746fe8671070e2274226858d25ea02041c387450f420bac14282df847e0b7a97ac0ff25cb4b94979c7a125b6027a66bd2f30b0e335c88d52f38b1a0404083808125ca1e847b5809e913b19c467e84551a2201f43008ddb113937f606e92d7101e46dc38a84931bf94bc610e8204a5df028c3d792d8a5db028c3d752eb8fca269c62790bda5d2290485e52e995f6367457252e78f420a1439c51b9863646e2972d0a523af006c8eb51b78e1639b436092e1191a114495d8737220e01f43ce81bd2565203e96b80dd070e1c7438b849325c246dc4079170a36f1c5c360922d236e2934915480f8d8239b434d8671101e3bbc39c82d31b814b863608e6d19fa1154688807f0e7a13548999104a5af03748f1489da1622272965c22306854b0632b8db0a36f0c4c8f64e178a3237c206ec0dd070e10b48db87db0fbe157c2b68cfd08aa114c688807f0e061c4439b873d1bd244143c487bf0f1607dc8998e170cba4b0270bcbc9080a074c70b51b7885a4b2c8db84f3256211449538703179213cc8a38cfd22360bec95380dd070e4b5c3dd83fea5af13cc67e911b0b0e3dac96b87390fba278296bc2ad242946de96580dd085a46dc26a84c51a223234953849d0e064b5c3df873325c62f24970858ca5c7075c7d952e1820e04048a38081248e027296bc0dd236e13546468703093a13149538d11259610b496c8d0d0b1a19745e4810702024b5a5e4c00915fa2bd455e927115aa2bdc1b08bc8a36f03741c391b7254e1c4403e807f09d64aec3008e8901ae007c7769104a5bf0e941c051b781ba0e1c8db878b211647141ad51b781ba4b3c249849d236e163496884cb25b64b762d280d11d194b6e36491330e7146fe36491bea5b305640b192d7a59a02025e4c7e71792303296ac081052a03fc04f52d38b4a1f8409086c900894b462fd92c50c014b3e646871b0f0e3592966cf6b01394b2e06e92c98f12415206ec56501b94b1e3ef8354848b0d5c1aa8045048a42da962c1bd249d40963f086eb06b9) (ReplayFast.packedGroup 6 0xa2c0e8822704af0bec89682b681bb095c00b85eb09e61084335866901ba0a1c383908501be478a143c0dd002e13cc22b40dd802e17b42f483870b02446c2118449050e0372211c01704ae10842f584f311be41fc2118dde946b2b345b38b4b15f62b94559821306be18a22fbd12d0731108e44e91e28843095c00b84f30e1a115c2c089b8876f0b5c16986fe85df0c3c7164257876e478c00b84f305de195c32181990326095c1c3866b0cda17da1a8c1a11f750bbe1db91e30842005c316911b0c6a160412b84490846107c2f484f3070e4a6c3368e4105de36a421685a502361f841a880591d3a28d45e4826f056a320a210c387002e17b488d83171e9d0ede12b8423002e17ac44e8e4084af005c1c380dd09e611542f682570bd2446c143c2871e9e0c7c7464287863a0a1c1ce4017802e15ac21083b70bf53a263a48b3c9d0717045e34e418cd219b400e4ddf8cda16bc95247ad8a3e1eb26bec6590cba00725e5d16316110ede00b8421076e108c10191e289ab479459e43b7802e10841db84d50ad600841c3882f0c0221a474444d5802e10842b584d50bf52f1e89886a092bf081c90a44d5802e108c210820323c6257c32d866f24ca005c2b5842109aa4c0c00e42df85e60b7a4afc0170842108c10191e3070e005c1db856b0842135430080211d063a240c385f7941a20cc32c840305ea007228bcad904262b02176c8b104690a0e1da828305d913ae3fe857e88a72b7c8648ae8876f3c2400b438b8e9247a210dc5110a3e1f32101c56b09aa419c44e801c802f005c2b2821b040617ec27592ab23c50e264108e0e8407086c1c380dd0aca080c1c48ebb0c020e2c6ec81ff06a90e2675d90812495080e10d80170aca03741c3820324e64ae418e9128847b494c4d54203847a080c967423d847a080e18e839504063762146d0c915bd08f638086cb1bb1086e00b856501ba0e1c11e821b177617ec2fe913f1796059415a828d261a207a146c4eb2556132c06e83890d920a34899438989d64aac915421b870e03743d7821b047a35f41c380dd0f5e2f1c1c380dd0f5e005c2b285170e6a323438383890fc108f62b280dd070e08f489f828b174108f611e838701ba07441db8bc6847b0e1c06e81d10437005c06e870d191a42044b0870f12be1c044b1842d047a260c1098c0d12ce306c050809f008a011c2b292bb0c8a1354955807f00fa0e1c10d401788a6471c2b280dd070e412c3d780170bee377c39a908109aa027c05087449bbf4bec27587af210e35f6919922a8bef005c1c380dd08a6412c3d785f7178f420491545f788a6005c1c380dd20961ebc1dbc5f7072e0c7c9154017802e0e1c06e845320961ebc2b283b68f5f36942fb8390876f0edc3ee873521022f1a39ac7dd0bee377a1dbd2fb09d64bec2fb8317073a0a2c1db8080802f114c06e838703a2005c95384eb25a9086e10d84938fba0d7210dc7af23aa35f48c541d1863a390200bd04b08a6037411e8387085a005c35587dd072a0e5c733873502ce07444d0898323ee258200bd1c70e36124c24e904b08a6159406e823d070e005c322821b1a224b742c65087a5f617dc1c8906707120e7414582910102065451c929f24fd0e2618f8389013e421a10dd08109aa1cdc0e889a11306267c3b3821aa5f718041c6873c87230c741c8529f83820382919c671063e059c81d927ea097114c8e3856501ba0e1c5dd85fb0bfa44fc27584cb02ca0a2c94f92a720960e5418e92faa0970a2c0b28bbb17960ad482592330d9248aa825c16520961d1294fc45301ba159489f828b238e0e1c38b83b5072a300c94f87bf056d114e06e856508a64c041c38ebb09aa0c7400f86690489114e06e9301063a15941c3845325714ab69568804a6071e5c41492b6a603159406e838724e63aec96ad08114714b3e75d9081233d4ae62fd85fd09d6057c04052af863e1f828e3c565238e0374904c6c11bb1471e2b280dd23c61c0c646823d0e0a4204904842d238d4a8628d851f0dfd48263628c12851b1b141468247848e006a8e3c9a1130625844af92af1335470e3228f10a0e74ae45684fcf813e028404e927c9c972d9c3b58b6e8b0f4c04590449b8102114e1da912887230a4c1ce423d81ba0e1c1888453047a13cc2c3911b20a6392c1c8423d88a6157c06e8311047a126c24e8585191a11441a387e1210201fc0fc822520e6258224dc4530abe163408080dd047a0c441c3849b191a4aec33491c689370404083849a99fb3f3c3b4449b862211343868cfc847b0374229855f062210b411e849d0b0a3234840849b175e492c2af831123d937c618883b31f09126e188871b093637cc1a38207043e4a8224dc3111b4a26844b089630d5a36041038346847b0374229855f070e16340838101047a37c464684d523861c149678dd90d8a027c24d51c388a6157c2c68107070e037411e81011be245d438e4df1862211348298081072a31bc143828b0506059424dc9ab0142482211ec0dd08a6157c1c390770b1a041c080823d093613ac8838dd1089a1c6c98183b31905126e188905301020e54143828b249508f622980dd070e126c11e8703191a4bf211ec38701ba114c24d855f0b1a04046f88c8d0e3a4aec26a865b0cb208f44c78961004a267c8e1874113361da439b423d86221b1410f823d0519)))) (q (q (q (ReplayFast.packedGroup 6 0x313c21a87d30d6e1ae4841915f23d23e0c3ff8577107e0eac891515f8fca1f54355864522be016c8488af4a1070eb4841515f900e06b43b38af510661ce4145923303ba475221acb1b0fca26b45e289a7189e30841b08a471506280c23e915f167247a472e864d0c9e3e0c3ff83ab26261e044358435262f243478a5313935a2f144d38c2119361b7c1188434a2bf1f944b9c9ad178a291c54185d50cf225cc690c8070ece4c524b9c803035e1b7c36e823111e7141c438430d8e361ecc479830d169225cc8af8d21134a306c9898b609a432b2c3f383651a422ac2989cb53100a1e0445e8a0b149e2a2c23e89af18ea25743af838721922cf46f1875d262301b45cd892d170614d48318688a193157c2df90c8a2bf2b2c5a98b491be6457a443c2ad110d457e3f289a518362c7c5b088090786282c5278a8b0642269c4d78c75189e25743ae8e25167a20cc8af8365156217340ef8fb3080218bc8a3515f9516293c50588050f02457a712c61b1bc61cac89287fe92e70c345a98b4911e637cc38d87e5134e269460d8b61159625cc322855f0b5a4c4490985a308d216242c78121008a18cc91449738c8a25cc1b28d17156125ce58f89ad178a20e445c875f1842282c5278a8b0f6617544b98c7122be2cf432780e9012a082c11788cf1c49457e3af931681d3193c07449738ebe25ca78ac00f045e11843704973963e282c5278a8b10064c4a186c30d06eb2d1c3a48b58861b1c6c186915f1e2a25cc1ba4f158eee35fa1bacce11be611f43f28c81197a26b44d28bc5183634f46a084810eee06bc283897f046200fc04a886b11ee24341e48bcd06ea24c25e6c507082a11821bac30b06ea3c542098bcc92e71d2454b430d958e1ddc4798df30e361754186897306ca2ab4690c387257125ce3f389ad178a4c72186c32108fa0c341b28aad12e6450c69e48d590660db60ef88d4861b2c6c5a78a471506280c3bb8df30fce3c444d389ad134a2f1460d8d41239a326c24085070d7e06bc765886b12622434991830d06da34844385323801a1182903c36110ce26043b2806722420c1c614517b8a8e16cc34f507991ee0f22397c27d0e5d23ce4798a5b152e2d645a78b6115a2499c57483610fce3c448de89ad134a08c45e28c1b240e3502479cdf30e3623cc8bd8b4916a62b8c83c8acaa643241c220531f8c5a3f6283cc3610fce26b45e289af12ba269460d89a7189e32043ae875f1416293c545847d0f664c743b3877f262a2cf472e8f3300da418c327892d20f14c767889319a63a1b728bdd17b1be61d2498c531d88b24c6e3229310a6331ddc5418a47158e2b7c1b087e71e2226b44d28bc5183635048e692078902141c0d7805b024d23ce6f988f31516293c5058b4916a62b8c5658b1f06c2084c3f3875f0eba269c4d689a51902313c64488b9178a481c5148bad086e21bc59e93178baa4c543b3931290df0d8430d8e5d1f06218c42f88c7107e0a0443753159066151c2d986570966471c34f53138fce269460d89ad178a269c6108f110dba326c4038507035e03a44384f338efe3cca479d17b1be6338462793130e921ddc5018ac715be2ce48f487e506c226b44d28f11178a306c32791cd11e61202989c5650b66195c2d0845912e63502988c5ad242d23ce3ff87490e9e2a0c4798adea61f16ac2c4530d821e04da985c121260311a40244e279c4e2d623e2c8330a8a1f1429f9147230a0ffa97dd18506ad4b7657b877715f14b560808ffca59f1894311885aa573171c5b8c55f16e112662d484990b4506b663a83a503593c4e04e8f12a4e7157c0839272914305742fe41ad91d2272c1bd88a1100d068e0d681a2a5570e94181837a9ebf0d841b28aa08347068c09b436f874e0ea41b78f5f1de14aa68969195862e4652953d11b1a194a965898b030c362c1a94fc66f21c14a0e29d87cca25f0f7c8974d53863e354a93fc3170735037e266842b0e6e147406f5273a2361642932c4690855494e2b5924b8bfa17ec0af84c1010148ee0b38bbb1e9e0e5c301911b238e06642768642a467471c91943fb8d3e0fec35052338d4a128435151f7863e26827b2c0191ec947962b5856d01393a7e1e187671d3d3fb63c68feca38f18bc94151338b6e4392898ce770b51018e00e90b700c544a6265878b0e6d0d46302911b0ffe1a1414c8350a19318b42c450c187561ffa54ac809100a0b2c302911b0ffe1a1414c8a949533202440282cb1bfa293c5058b61161a2c7c59e861b1531421e3c08866a10b219c46482e884130824437c305045e21ba833c4c7003937a603f90c09aaf31bc1cd82d5052d34462db87c383be2f1a24ec1671715115e29f84b288ab451c15b40dd8ad600740b28602802f03743e1801688472d5c5678b4d1aae2b9a1c3c423002e13cc22a856b0042115c24e923b1a22037485986030c6237a41c38169036220ac3534de9802e13cc21184550ad6037485986311a22180c0108457093a48ec842838702d202940d886a720ce37a406f50679066478a1c3c01709e6108c22a856b01ba42cc31880811a22421495491e3002e13cc21184550ad60374859863101020e1c89682fb209720cc1ff4f098fca1ddc74f4ebb963214c45814ddf905633b25e4c1b107f917a67448b388847005c2c080dd09e6237c90b4421809201142d34287a25a) (ReplayFast.packedGroup 6 0x17b6033830d0e3611f43d985ed13ce28ac5338ad11a2e2b143f289ad134a26bc63a8de30eba2f1460d895d107222f43af93109a2f32a4419854712be2014404876707864a2498981dd0cba196420282f525f117b60338d170bda3e866ba8dfc8bdb345c033871b08fa1ecc2f68a3b164a27dc58c87e5135a26944d78c750eba2f1460d895d1bc61d7c98e88bd2621357e45e8ef110112e3e36d8ef08bdb1f942f6836506c2345c3568067061a1c6c4d389ad134a26bc63a8c81189e2f1460d895d197a0e1c7d4880510121d9c1e18b8f00fa01fc26984c50a86475427a87dd0d921b1c30282251abe2ba455b89ab022630fa6afce250ffe2eac56e4b8f80ce269460d88050ece22f42f683611a2e0c3438d9207134a306c4048b8f1abe2ba2726c9270a692e3e4d28c1b117a11f499445ed9a2e1ab4033830d0e3611f43d987e71e2226b44d289af0ece1dfc3c08bc5183625741c38fa91c9a481c03e807f09a613142a191d509ea1f7430285ed1f422d0c342868320c62e3a7d0c9a5183620241e186ad135a2f147d489a7190232f44d7895d189e31d43af8fa10ffe38941cf8397265b2bcc1d48ef0a40f269460d880907860e1c23e93290cd219b4852920724464cae89682911805481e3368669214a0bd41e19147061e4c9c7838c3f07fe015c2cd87c1094d393638d847d00ce345c3f389a5183620241e183871e221d9c1868e4d00fa01fc26984c50a86475427a87db0fba1b2436386050c06089490389ab2476034c4f09222a40f1ab43f389a5134e320465e89ad178a3ea4788877f183626bc4ae8c4f18ea3e843ff8e25073e2b744d1834981a60d22726c71b08fa019c68b86ad0fce26944d38c81197a26b45e28fa91e221e043bf8c1b10120f0c4d7895d11723224186871f0f664ca45a185651abe2ba49119073181a139421b8287240e44fc0d08e4c9abf15941e19147061e28347838c3f036637446af85fca653269460d880907861ab44d68bc51f52269c6408cbd135e25746278c750eba1d7c7d08e2515ba128498bcaf3202f3bc4312867a9a2f019c186871b0a8e257c80b83651a2e197432c8ca91066151c40288090ece0f0c944863103ba3ecc20285cd05ea3d9a68bc54712be1f944d28c1b1a2e201280bc657202d12868a3831109422e2a8a1c78d05ea0f348698402a02f0c3438d854712be019c7888d178ece4c4a614c39709430e540af9142886b0a643b240c9819204ca033c4350c8a0c3438d847d0f66019c5438a4b140e2b2458e8b590fca269c4d689a5135e30a46108c4f1172306c4ae8b3b01fe193432787ff0eba1d7c2508d21057a0d9468b8aae857b3e3c40382bd058e0972690c20b0da615fc6db817f1a6d12865258a8710ce12847904c298c8a275e4d28c1b134e313c2a3895f10664c4c3b387bf0f161e344038ded0786075c20190170d49257e00b905680cf10d4186871b08fa1ecc03389e71456299c5608ad112be2b14326864f0fca186c4d389ad134a26bc627875d178a306c4ae88390ebe2e0c4338c291736249c4eb495f8c8a16cc244806b8246471498b40678fca257c21a8645061a1c6c3d9838700ce0d94994806b1a2e2ada035c9ad178a4c744d7895d0ebe01ac05980af1a414ca63228d17154d01ae4d3875d0d5a26b45e28fa9190232f44d7895d134a306c627864508fa01ac614c64d0c9e186c43390070ffe1286493817b01d314d4345406b9a2e2aaa033c9ad178a4c743568fa9134e320465e89af18fa22e46448c210e3e11f43d984a1152e2c945a1864d0c9e03a45c1886710d6019c0358211054a215448686d504ca097478a843700a208b4765920718522ba4073830f0af20d6433e9123821e04ca250c9af12ba448c4d38c810ebe1d744d68bc5263a1ab47d48cbd135e2574627847d09422c64326864f1706219c5cd89270c4214d43ff932582f61a2a250c75f135a2f1498e86ad1f52269460d864508fa175407488f3100e31c43b388711f42066c56e9327242e12849925327861e11b423491850f520912992c30f0aca39ac8c49185048a271e36389c6a62f159490b85a308da11a409092db084103a64d68bc5263a1ab47d489a7190232f4610864d0c9e03a498b886aa24702cc0578a771a4329fc30d868a92bf1f9438d8547086a191418689ad11720e1c690905712be448a991c1d7080d4c7611887812131448e2a390572639257e2a3895f06ca448c531495f92be3e4a98ec9a5183619e42ea88f3100e1d9c32293138a8e20cc259923381020774919515fa28e0c3c1e59071072a450e1458080a0af131431784f49a4326b445c8ee51a413ea6020803f0dc134864d28c1b0baa19e44798d209f431ab44d38c810eba1d7c65e89ad178a313c10990830daa2e6c42d885f086e242c78a8f3f20ae20fa479c6ad134a306c4d68bc51072200c0d790990dba00fc4794ee594d60d847724435861a1c6c5a38435158d25ce364831d03a244a47f6839b0376006a21ac7e5134a306c5a7843512e61aac1774973935a2f144d38c4f1636291c5418a030e3e11f43d98973167247a4326864f0ffe0aa47d08781012a21ac5c18987121a1d8c78a84e51f513e864d68bc5134e30845238a831406326c36f823122862ab41b28fa0a24717348724f83898a13d221acb4f1636291c5418a0315be0d843f289a71842)) (q (ReplayFast.packedGroup 6 0x25ac62784230ebe39743ae806d120e110420788fd06020f2c61450c9862e157c864872d25261e2c3c68f65253305947a792a6a5273a54919c9a1243b1b1c6ca50c987be0f747b284cb0f163cce94c873a9cfb005c864406b8abe19142d6806b093135f6033837f002e1c6c6be800915fa3ccc73e856519de26848fbc56502ce0c7c91d8c61073a19b414880189d2b1b2474a4e6ba0c61a1a6bec71b00ce39aa3d7c8090f5e016c57e47af8a8e257c896880510121d9c1e1923f26261ebc61482f51afa47da735c8330a8e195c2d993151cd61a9c3c681d71ec939f66d281d1098a44b2396c31f24750dfe03380170e361cb41bf4d4d80da2e6c4968b830a6a3532396d301228e157c2d68cef10f6163c88d810105f63b944d045ed9d0210821bfc06716d6005c5a68b57159e1c6c59185ed1682487457e837f1cfa1d7c356875d0c362a4c52b8a1308fa1ecc2b28cef0cda19a47b2878d25b6268405e9265139627244e78d6b189e257436d806d10be24b4919877f19361cb2932c80907861ea273ec47d0f6639ac8c292650efe22f473e89caa4cb2d043af875d0c362a4c50992931392273c627895d0db601b44969264a5272d043ae861b1526295c509880510121e045c789c112ba345a932cb41246714d4341437f80ce2d5c5a68acf16d61c6c2f68b410ebe487457e875d1526295c509847d0c8a193432785651e2a0dfc03e84c50c0642ec24c4f158c9a2a4c52b8a130786200c5c789bd1cfb35ac1878dd721310dfe356837f0f0239f498e437f970621ac48688c10e3e2e6c0b786db0752190c4de89b70bfa35ac47281491e2a09fc1bf521d86220ecc79984a117160e5426282ad02ca0a44363912900393cce18684cb0f163694949873b1bd243fc6304e6b8f1614f42368e6a8bdb151c41985ed0cba19647b2878d256d17b62a3895f228e20cc919931305f61e2c3c693231ec90c361ef83dd1ec90ab66d2816713410a1e2508c691526295c50987670f022e0c5cd816f0102190c7b58bbb1341019e00b82ad158e019c186871b1e66487456f800906c22bd43f389a518360e141568ac7243a2b7c1b087e7134a306c18680671e66002457a80170e364c0432285ed0ece201c1e182872283446c8a0521d855a0c340338f3316722d3c00b8b47148e2a0c501871b26021f944d389a5135e31d46278c1b12ba48746f188bd10120f0c2508af50e56181430f8ffd171e004c91482990449487698091470abe19142d6887b0b1e446c08082fb19de1084772c289248d33be36384cd24c9283688d855f24e6041c90e42ad99de1c6c18680672602005c79982ad159228340048ae115ee0d843f389a518360e12506cb591676281c5258a87002e338495c8c4f155e0d943f38f11134a26bc63a8767183625746f188090786128457b872b061e451c3028a0d1d4a3a7491342ad8f661c6c1868067260233bc00b8f33055a2b445628ee500122af498dd12d0796275a1c2c8050ece0e12772ca671456279c23e87e5135a26944d78c751bc61d745e28c1b12ba20e445e9311053210d69398080855b1ecc38d830d00ce4c0467780171e660ab421a87e4977b417c56a443580121ecc980847d134e26b44d28c891172306c772880510121d9c1e18435070a488c4d68bc5263a1ab47d489a7190232f498d4385a6020e1443d443595ba2bcc1098361225a30a41c28301177a3ff2156c47d0fca451c356871f134e26b44d289af19022f1460d895d197a3ea498e88bd10120f0c25082ad152e2d0c57f8a25061e24cc5068ea5038a020426f8434855b269460d8809117a26bc4ae875d0ebe0ab46fe931b8ebe1d744d28c1b117a26bc4ae8c751bc64c42156c3c3094229fc5798ef102de004c04089fd055a08845cb89a2a63339745ce51d98c0a446c3ff828b073e300a799c01721921c6a677c71b061a019c9808f3315921f944d28c1b135a22e44d38c4f0c8a47642d68b3b0c9e19345ac855f002e33bc57b80090db64ae45288aaf01020d9414c875d1e420af4103801299df005c32285ad2602157c2f6912d0f761efc3c5878d1bda33bc2d15301898a150c226863309e93cce00b871b061a019c32291d91e661f945688ac50b5a193c3268a671456279c2af89a7135a2694627875d178a306c41c8b83012a23dc9808abd0db62e6c528829901014c0660d836b0bda1d9c1e488069e6732a43f280170d5a1c6c18680670c8a47644d68bc526523ccc40193189e671ab44d68bc51f52269c6408cbd1172313c40393010012488c7728ad515e61d7c72e864f1e654c0640387670c8a489c88d8f6b0abe16b42c7931b02024c02994d12d0bda1d9c40383c313af0c5c61445eda25a19144eb838522820bec1458f6b24c10e16896911b0bda0a1c17d8384a44f34347c092d51ffa4b649135207a0a60c441e18c2893af414c188887b0bdb481c88d4067861a1c6c03385ed168e2d6458e8a0714962a1c23e87b313ae1f9459d80ff134a26bc63a8c1b12ba378c40288091ef21d743af82cb2621275e3f288330a8e26944eb8c1b0cba19644028ded0ece4ada809c0192025481e145873b0be60e6a68bc6850d06418c433892709c214d22f6c067061a1c6c23e87b30bda280c5418a47169e345c59c91e90fca269c4d289af18ea378c6278c1b12ba1ffc40288bd0d060aa43c084e12621) (ReplayFast.packedGroup 6 0x2c6453f8a43134610f442d81e31e7e36da922c75d134e30845768aef13de29bc8f5c43d0afe39ce0bf9124914315b445041878c8a005c1c28081238e15942fe818b030e0ada6d9c78d25b50ade4198c3a850b005c12b871f0c8a019c3d98299056e280c5418b4f15ea39cc59c864d0fca269c4d28c4f18361b6c1428db315be367430f8f969b672bd45238a83140601fc14c8db30c0a187c9138b8f21bd36ce1118db2850b2bd45a791e9050a367456f4e7395ea2a0c50182990e3e1ecc3de8b1b0fca269c6278e7315be367484186231f2d39ce3de859985f201ec1118d090c0a356c4198c3b20a60d2c893810a856f01ec00b82570c8a019c38882b70abe39cc5ac8aff0d5a1f944d389ad134a239c5e28c1b1aa247ac5748303248a26ac090831b0b4616a473b847b0f1616642af858301c22bfc0a485f321761cec39b827907060f0c77652458d923dac89487670f1a201c85283c3237202aa8f5c22323d626ac0808cd49aa31b1c2668d51085547ae2af8e809ce7191412b82b7002e019c7398d0d0f76442e0698ffc8f7734347c082f900f601fc0b492d9037606c43dd84049ce7191412b82b70f7a0a6403386051ce61f944d389ad134a313c5e28c1b21ff1ffc3ae90ff0c9a193c74f8d9d07522b8453589eb145e480274fc9ef1d3d43fe5798d9d15b93a7e56a8a3314de43fc57b4e738fca269c62782230c0a36ce6ad8d3a8f7b157c03f862d186e3e04963924f22150ade03d82570c8a019c38882b708ab37a42b285fd0bf642ec89842859bd23e0403382f900fe088c3de856d0bfa058c739828508a91ef621193150d920a2418992b88847088c6ad821d08450d2679f8980856f0d2412b80670fca36cc03d8645134a0adc2b685fd248a42ec0b18f6f25650ade3228f8100f620cc15b86c91ed644a43de878d0d4a075c00d42b7930602744a88963060605a435688d10a9e17f210ec21d05120ada6d9c6451a13088c17c807b00fe20cc8a385f920a64a741a58e7302150d2614c82570e3e019c388824f0f6618141a48d7d1b6634226beca1714b62d645898b2515d21ab421e8ce30fca36dc10689a7135a15542a9883f1e7e308448c898510aa15fc3b280f11af9342630282f90c8a1ffc419839f1a121b1c266818d2252227420181d70039342630282f91a12075c34c9127247e3a7c3c5878d0035342617c860510663422893c1d70d32449c91f505383be101a74fc9511b3a260a1a4cdb30baa019c127871104ae0a6433c83211bde088c17c8d5b06920adc3638285225217e400e4def942e296c54b8b5916262c9457f86ad087a338c3f28db7134e26b43eb88e7178a3efc0f281e72132200c2858781070606a4438434984460be43228d5b056e0a2414284230ada0d2430184cb003217e641981d718750d2618a83488847010c023826e84af19140338fed08462d3c2fc855f22821f944d38c4f04ae18145dd8d0d0bf64cbc4b045f988462d3c03387110c8a3fb400b87e5134e313c2fc91e90ffe15941cf8257227e37bc149829112c24ca40b38643098a180a6f7d27f1aa6190c4b087af898a369212bc07f0516095a2fcc9a51836269c6278b4f1fda0e142fc91c701022eec89f815f1d3e25822fccfed051617e412b8605177617f4922896102ca37ba12bc7ff073e095c6a9821d12c1108e3228fed00ce108c2af87af22820a2c8298b590fca269c62791eb0c0a2eec68685fb12c64cbe0b284cb1bdd47ae03f87ff073e095c6a9821d12c5414e32291410516414c322914100d60a2c14c8fed23d60ed46a951eb9346260c01c88f9128226ac326864f0fca269c4d689a5189e1d745e28c1b21ff397490047af8abe19147f6862d186e2eec89f815f0c5a157c03582f9002e0e1441983b5080e077c084910a8847019c38886450f5e1f944d38c811842313c21190ff23d54c564d9861b134517e63ef87db0e721cf43b385f9100e0f0c1ce50ff8c8a3fb498a8293052215949948643098a180c0b390ff14714ca60cb815f0c06132c73b90d9264701142d450d9863e48ec86c8018a62b191493f8643098a1cec39e878b0f1a1f6c301816500c549fe0af819924fd3fb636384cd22523fb406e5313832e0d2a928d25119c54bc687e8080a1bf1d9c40344239bd20be40358f8108462c2c58e8b5901fe2b8421e85770ffe15fc198857288470a2c03f86ad0845415e7b592f10ece437a3d7c0170c8a019c388838520ae1f943d791c701023e045dd913f02be258c74fc7db1d3d1ebe58e8b0b16b210f414582f9172e1ebc5dd905312c54ae611d92f08f5f0a2c5cb87e5134e308430285770fa61eba82bc0170c8a019c3889057256f471c8f5c565227d3a7e14983911d3e1ce282bc6ad070a0a2c17c8b970845414e364821d063a47aa6f7c6c91fda006a211d12d08462dda6bec04f09c212423d7c94308470adc6a98207043a338c4c7426b802e09ac1c2c54520ad09ae1c2826b20b101ae1dc82f900d50e16188905300d602048e3815f1f022eec1cd82931bdd0dfe0238be880d70a2c11182b680cf019c5a68b6b1d2e019c5b58017159e2d3438d837f15ce084c6be855f00d60e1457e8009074a0c0c2df862d0f5e162c4e580e311ae0ce21c2c71b00ce0dfc5a68ae71afa01ac980856f16d6005c5ab86ad1526284c23e8e7d225a2d041c289cb1392))) (q (q (ReplayFast.packedGroup 6 0x34c40f58234817302e40c38067050a1f92217cae3074a2be2142c3870e220a143a4875f134a306c4d68bc5134e313c5458a4f14162d4c57c875d10720dbc744864d0c9e1b6c5ce436f8abe18b49874285934a306c4d68bc5134e313c2af86450e922a2c5278a0b16a61d7441c828522364a9c5dd85fb2496057c0b2899b010213a425e801b05e608e42178ae30ebe0dbc32288330b561a7a217c21f1ffa041402c826e850b1d244b28299134a306c4d68bc5134e313c5458a4f14162d4c571875d10720a141b7ce890c9a193c98c428585f201ec2af86450c5a2eec1da883320a6042412bc5ab0b1502e60c38df300ce1c442ea80b914062a0c5238b4724062c245a48b4f16361f944d389ad134a313c4bf8bc5183634f46a08481058e141c22d81af0d7e21c4460891f0c361ffc3a8874f06de12dc39740b9830e37cc03387110baa02e414287e5135a26942178bc51836285c52d8a9716b22d845898b2515fe34f46a0848119c610f43a5874d04ad10be6f9824f0f66269c4d68e491842246427589a71c921d744d28c1b135a2f146278c21064239cc9228e890c9a193c36d874918ba2a2c527842f16a539ce3a486791c9237cc5868ce3040e0a9c9634285830e37cc0338711049e1ecc3f289ad134a0a145e28c1b142e296c54b8b5916c22c4c5928d3d1a821204671843d0e961d349594285934e26b461089191c920a14275cdef0e92186c571875f21fd0a164d38e490eba313c610836b06420a1474487490c3631745458b0d0ffe10f473984ea850b0c844d3836b050a18943a4875d0c8a471c5dd8a8b14162c3467182a710be22a410b81e324a6266a05ccdf30f660a6489e80b9142e296c54b8b5916c22c4c5928aff19c610f43f289ad134a2f1460d874b1a7a35042408257858e07942838a6d24fe289205cc2991be6175482c87e5134e26b44d28bc5183602e48f58b3b167a29fc7ed40b98fca269460d89ad178a269c62782990642088c92292c701721b6c30d8256a0b30a646f9824f0f66175433c90590cf20a642ea82230fca4b1e1908df3049e269c05c8e490c4a269c640875d134a306c4d68bc511ce1d243fe8a8b14162d4c5868af910b6217c479883917c222fc4548725042e0c241bd40b9989e30843a48d5b161a2c7c21e80b8a27b0a646f9913d0fca269c4d689a519022f1460d896523d6285c52d8a9716b22d845898b251a7a3504240874b17c210f4959c2c703ca29b435f927f9d96127a8f5cdef0c36188412bc9f704ad44f62ea913d14b62a5c5ac8b610fca26b44d28bc5183634f46a08481058e141c0d78870a27b0a646f9824f0baa259482cc7e5134e26b46108def1232416487fc7490eba1ff45458a0b161a2c7c21e862518722e6c42b8929009e414282cc9a518362b845718a6b1fb723cc2404def9902308462787490ffe2c3458f8ae317c210f4198857e92cb088c4b24bc7814213424b2c07f20b10a161908c21189e1d243ff8a8b14162c3458f875d23d5095e326864f0c36187c58e8a3b14ee48020c3c2570c8a0a148bb818712ca157c88d8def254d259612b818715ea2d3c14280170c8a2c6c3f289a7189e259456f8303074a3674524860523d22ab41c2808103b616dc5e34965830e095c14291770c8a15944b285fd1bdf17ec262808102b20574994896092cb019c3f289a7189e2d3c8bb896523d21ffc1cf8def062a4b1a6f7d177256625824b2c017070a471c040929d114225820c3c285002e095c38f864500ce1c4412787b3035a061c50b8a5b16b22c4c5928aff0d5a338c3f289a5054e25941908303041a35f44688f3f09ce26043b24965964a2c4c5ac86ad19c61f944d382a7135a2f144738c21087a2bfc54b8a5b142e1c7c3d985d512ca2d0c326864f13463b2424f8f2a93471f5c2aa8fbf03ca079c84c88030f020e0c1bd886102ea3f6a4b2cb2516262d643568ce3054e2a5c50b871f0f66175433c83851bde0204273816f1e5506b62af911b254e17ec26287a71ff9061e3f28257050a45dc32280670e22093c4d389ad134a313c5e28c1b030e259487f860525ae44f44d28c1b135a2f144d38c4f262a1b24994819b035a193436d861b0c3e2c7451d8a7713ee10be41c8867085d06b64d385d5167629fc4d1830311e606b287fc7ff055243fa4b2d177002e19141c291c7010222840b786790c8a49fc4b2929da65205642b285fc92cb269c61086451366260c4c7843d074a344461c8964a4ff269460d89ad178a17544f78a3314de2bdc4a8875f0eba20e4994885b11e6066c6388866830f0a1412b864500ce061c93f929d227b15b42fe85fb02ba44f294ec711064249144d391770c8a093c4d1864d0c9e4a7498a8565265217f42fd81bb036213148a38c82a53b269c627824f0e2245dc19089a30db61ffc1cf82a90eba4a72994c6c9225236ce6d9801a9347320459d8b0713fe2c6453f8a4313461ab43ae843d03c62f843af82171f7e22ac978c49f10c549164d38c4f25ae49143ff527f84ae0a144d38c4f22ee1914302927f0ffe0c541cf92c7a58e131497852c7862a15b430180d306894ae610380b6a2ef008c3639176a4ff095c4d38c4f0c0a1ffc033871106420a140c3924507521d74154839f24fe1934327929da53a4ace1898f8ca53b269460d89ad178a258c01c894111f2480293fcb0713fe) (ReplayFast.packedGroup 6 0x36743af8809144a3bc4460818102ee0ce4499c20d1fe521b635681a5087a338c3f2802d134e26b44d28c21189e1d7448c8bc5183626ec7d488090ebe21b480b8ad491d327cc51b8a7315da2c0c56b87e5134e2694627875d18361d7c8418d5e91432a1c5038b0b168e2c745ac8ae10fca269c4d689a5189e246460d875f2106201440482cb0eba216c4c58783070b142427f90f682b305643f289a518362014404876707863a548fb921d12c1056638f8711049e1ecc3568159142e296c54b8b13164a2ba421e8ce3042a08346be84e70eca26044c38f3f25e1056635687110f660e143f289a7135a26944d78c7519022f1460d895d197a20e47d488bd1bfa05645bb8c1b0eba313c61086ad087a338c153886d1c4a2b721c2c4350fca269460d8385101121b6841820d10b63cfc46884a1865a15ea1c2c3c3030f44b44eb40ff8e3e02e403387110f66061c07f8a5b152e2d645a78b13164a2bfc35681a519c61f9415389a5135e306c4ae88090786289422a893316863cf43b240ff830e02e4033871109420e145438a4b140e2c2c58e8af70fca269c4d289af189e306c4ae875f100a20241e182cb078e115407f8b3b1f761ffa250c3210e22280c5418a4716122c6c3f289a7134a26bc63a8c4f1836257440483c308aa2ce479e8e2488ab10d42274385830e0c8405c86ad070a069422a87e5134e26b44d289af18ea3204627875d178a306c4ae8cbd1f5220246fe84a116322bbc397c75f171d1286404875d189e1d7c712931688ab02e422a8066850b0be41424385864202e40338711070a115621a8ca910120f0c227c2fd1066451c1ff44358a8a257a1c2cb0314e628dc4f987e5160e269c4d289af18ea1d746278c1b12ba3892142c3bd2095061e0338711030e2c4c59287e5135e25744d28c1b169e2d643568ce3054e2a5c52d8a170e3e02e43d981a5100a10d43c08b431e7a1d944c0898710ce218c831844e830f019c03580b9050a061c3f289a518362014404876707863a54250807d23aa1b1c8fb8962850b0c845018a83148e2c6c3f289a7134a26bc63a8c4f1836257440483c30942134c00b83851c4a2ce20c3c067030e0a145bb44358fca269460d838710120e1490342858d5a0c446718207190d061e03380b90e221f945398a370f6626b44d289af178a306c4ae8387107222f440483c309420e140acd2a51a2e2c1a05cc0b9169a2dac74b80b916d619140c3855f050a10d422a911b254e3e042fd84c5010205640ae93291341115657e8ae70abe2d345ab86ad00ce1c445498a571426191414c82f90f7a005c5a0864d0c9e11544de8d6b0eba3544397862109d51cbe4de88d713822d04327864d05320c0c1d2855f16ae2a4c52b8a130c8a13ac6008f1f01da072c02c833910da081c0a4826f0c06318411f823b1a4e39dc8b389a088ab19345738afd06062a4c52b8a130c8a4a44302861f1a1a2e3c25b8149189a272221ac64521910a160c3855f0c8a019c388828522363e042fd92bb098a10d2142c0b900ce19140c3828515fa157c5b58b4d16ae1ab4388829905f21ef4111801716823d6402c8455137a35ac3ae8d5111421d9c39748a19e2a49d2397c07f1ed6361c4d044eb90b63bc4433878124e911563ae86db0c9e19345498a57142612dc42d89cb10ce35ac3c08e3b21310a160359140830f02e45b58b4d16ae019c3888b111646061c22a8ae70ebe284c52b8a9315fa0c0c3568285137a25ac49c88fd0eba2f842aa8553041a20fc42f862501e63752142cafd06060e9421e86ad0ffe188c14286d512ce25c446888dd0ae20ce2142ca932106284c42d88bf11160c0c1d2843d0e3e1ab452b85d5050a083449a8f3f11fa23a47f981a91eee055222ac0b90baa019c1278a1314ae2a4c5ab8b4d0e222c445b58b23030e2bf419084eb1682191422a8287a2ee0a1a275c43d0d5a1d7430d875f0e5e12dc4de89b712d624e46b588e509d51cbe21e86ad139627244b589391ad6239c275cbe109d615da143c017238e0a1a22ac0b9030e2dac32280670e2201ec22a829906422bf4033871116222d34591843d16ae1ab45498a571426191412785d50b3226f44db896b127235ac472875d17c213ac2bb88fd0c4a0c2440744eb9f7e154c0f281e72132200c2858b910352268a0c3c0b916462dac033871116222d345ab8a9314ae284c322818715ce02ec5a084eb0a0502ee21e86ad0c9a193c3ae861b01761d7c4de896b12722e4a05dc6ad0ebe420c42d88670f02162c4ba89c90175162e21e8c8118422e4a281cfed002e0e148e38081227e2eec0af87db13420e441499329036a4ac439c44eb9fda019c17c83b5055909ae2bf857701e634da0c3c31100ce1c4405c8b11169a2c8c21e8b6b16ae1ab4322826b16821d7430d875f030e272c4e4896b1272313c5f0857f0ffe081c97744b78c9a193c36d8b8f10b6421c40342ad8516354c10e89a0850f0e14040929d11422682142c43d0d5a420c106885b1e7e24744688307106e116c44a85030975061e3228fed04d62d04326864f0aca0a1c26282ad0c0502e60338711049e17540c38df301722a0c5238b4724062c241428b488173061c6f980670e22093c2ea80b914b62a5c5ac8b611626499c142c7e5134e26b44d2897f178a306c69e8d4109020b1c28386bf08b606bc435891f1162)) (q (ReplayFast.packedGroup 6 0x15143e641599182247c13e8d30825b0cb44fc412981561ea451c40ff95e60c0c56e40b9816602bc345406b8daa13943b2406780d647fc03580b9025202e4035812d00d648f40338711017201ac07f8df322c606943f289a7135a26946408c4f0eba2f1460d8cbd1f52201440482fd0ece1ddc96e8a8b12be1cbc5718b3d10661f143e640ff80d602e4033871101fe04a4096923d06de04b46548805101222f43b387770f020f0c5458a4f14162c3459e87e5135a26bc63a8bc512ba1d7c09888670336418c34483170f52148c1aa80ab045a08fc0238cb31a4e419c7208bb881ff03fc094d2031afd03fe09680ff025248f2096d2671afd04a665485d5100a202445e87670eee0f0c5458a4f14162c3458f87e5241e269c4ac89bd02b22a6457192fd05fa113c274923e81ff093c302812901fe48f2094cdf3142e296c54b8b6116262c949339211087a338c402874d0e9607946db89c90b163efa07fcca90c0a37cc40288090eee0f0c3f2920f134e25644de8def15320a148e340b783963bc2035c06b02522bf407f8b4100ce1c4458880b916d62d5c5a686ad034a2a4c52b8a13016e157c2b7871f0baa04b414389cb139235ac62788e7030e0e1c3ae875f0db6218c42288c7055a2b9c7fe92d5020e4b446a884c50102268414486c90626415a156c8910606486c95588fd019e05542ad808f001e09fa143cb410e222c445ab86ad034a2a4c52b8a130abe20241e187a9030e25d405589a1070e3542055c3190155061e627875d0e5d04b62af8605223618cc17c8017025a272c4e48d6b189e354494882231b0e108a096c80510121d9c1e18f6b0f5248ca094c0b700d62d5c5a686ad0252272c6b58387069204b48fb841d134104b603380b700d62dac09489c9189e2d5c5a686ad139635ac1c38349025a061c3c5878d1eca070c8e04187816e01ac0948b57169a1ab44e58d6b070e0d2474a89a102ce3184186412d8c0a446c3ff82f9073e0ab2094c06b0172127207fc0670e220dbc05b406b816e02e4033871100d6280c5418a47168e2c245a7836f16721f944d389a5135e31d46278c89183625746f18805101222f47868a950ece0f0c07f8af51de20a9c00b8af513a20e345568adf06c62f9a07fc06b169e02e40338711161202dc1b78b390fca269460d8809078620143b389a7189e291c5418a03135e257454a8e9523ee061c4b0406b99520a1c07f80b9100a202416583c30ece01ac05b80670fca269c4d689af189e24645e2895d1bfa0bf41a884851496281c5ac8af71676396436d875f1e1a3c8480384ff0a12323c7048487038a04b4094842d07fa0e341cf87b715c112164d7895d1bfa26b45e289a71912320440483c3100a1d9c38f86ad197a3ea445e8387071a12145748aff16860c0c4e88ab706c634b48908ef10a56394a242c8bd0d5a26b45e28fa9134e320465e89af12ba37f463e8c4f18ea201440482cb0786093c3ae84bb0e5e2b543af81311d3e22b4831868913a22a8c1b1848489772bcc4af8adc871b157c8ad8ffd020e4b442629227228e3a7464143519bfa313c40288090596005c1c68a4b140e2d641a88b3a871b446c40287671ed6320440482cb0786157c3568cbd1f5222f46a8838d0f5226aa1c6d11b053218146fe8c4f0eba0d4499687fe850f02e440488050ece019c1e1828686df18b497e8c8d06dd03fe65480b7017203fc5ac86ad0fca26b45e2838706920e3220ec39102ca4ca21c6c80510121d9c1e18e9523ee26aa1a4c55f1aa103fe05b80b900ce1f944d3838701fd061e36384cd1f0240f472040ff90120f0c4028767189e47642af82fd030e131488384f50e760e343e083fe80d702e40338711162601ac07f8ca915ae2bb45858a73146e27cc38f88bd12c503fe3888aed161629cc51b89f319b225644de89cb0ebe22f440483c308aa2c1c36d8b8f0c3e1caa035c0670e222c4c58580b701721ecc0358ad701fe2c1c3f289a7134a313c3ae8c1b0ebe39744f98a73160e28dc45e88050f021f94649931081ff10d498d406b8e220c44035911b01fe13146d29081131e0ad63638e2c81ff02041c39272816f1c7c05c80670e22175407f8a1314ae2a4c5ab8b4d16222dac59186ad087a069405b8ae702b2272440288090ece0f0c1a48afd078e0a1c5a0875d0c3636743af89bd09d624e4079857e850f0bf43888435106610141ff81dd03ae077c040928900b20ad429f826f047e349a0acc43d0d5a32046278be10eba1d7c841820d10b6217c48e8f3f097624c4183883f08b6107205bcb6b1646056405b89c910120f0c932830f06ae0d548b481230476011c69386c7225102de59186ad0e222c4421e8c811842313c5f08207050e2d0430d87ff0afe0e7c05b42878cae1664143415996d605644e4849d900a20243b38349878647dc949415980d60dac1908a931426313c3ae8159139e25741a48b410c361ffc342817b22490d2632b850282b3201440487670786127494940ff8e3e02e40338711049e1ecc07f88a102b20d245a78b1b15ea2b7c1d283030fca29244d38aad189e367482e91e886931c7c45086ad10da285c52d8b13164a2bfc5748ce3054e0c0c3f2820d1afa269c273893106921d92436c6ad0e3e23a40d2886d147629dc4fb8aef15b2258e3f2895f86060e944d389a5189e3224473875d1836) (ReplayFast.packedGroup 6 0xdbc68f452b8aca16ec02a8f170236358c0db86690b4a3dbc00c8469003601221b7cb5516ce294c5078a8f0aca269c4d28c4f0eba306c1c3875f1cba20149568809117a3bc43b38cef07860dbc57d438d871a14ac6b082b686a316ec7ac835108924a02295c47d151e283c5298b6716aa2cfc2958ab30fca26b44d289af18ea1d745e28c1b12ba378c3af8839117a3532295cca90fca294c5078a8f0642269c4d78c75189e1d744ae83871c4a3d64590438d88fa0e341a7916b19521db43f289ad178a32c427fc22d061e329a1a7ca8f141e294c5b38b55167e2acc326864f0fca26b44d289af0eba2f1460d895d0ebe20e4433892710b614d4310834e871b16ec3228f1686a33d641a891bb1f0906a60d480670e2e1c541c691de89d7485c23484bb8f5202ac915438d995216cc32b8b4716961db440383c3242e1ea4236846901563c4a0d4c0670692019c8ef81a9071a1f945b3876d1b9912761e18e28883b0f4c858438d80ce477c1c687e4847308e48d3438d80ce06a45b38715135a2f1465b84590c8a16cc90b41a980ce477c38a871703521f944d28c1b070e4ab440483c30aca195c2d98cef242e1ea4055804886df3a548fb922a8353019c8ef87e50c8a019c3a98a53151e19e438a85d5134e26b44d2874911ce2f1460d8b5d10720e343bf880306de2b9443881a92436159457d9091062e0f2c91d8a54871b269460d88f3100d0dbe3a9877f0c8a294c54786790baa16cc438819b083908161498204869345ac5aa43318d92081215bcb5522d62d1a0c7c18f03220d1212bc62f0a821a7a0d6c4b109e9019e0d6864500ce2d445ad86ad16da286c54d8b6f04ae1c4458a82b7168a1f944d389ad18ea30846278c8911ce2f141c38331164e0d245808de306de2bac1818d9d0ebe1d2449886050262222c45f8aeb0baa19a4336918b05720e341b183d313a22ae21c6c303074a2f9c19a820d0e4a03147f9908925550dbe5a886ad06de0e34743434996da2d445ad86ad16de2c545a287e5134e3084627833106922c9a22ac3cb06b50d265a88b6f0d5a2db43f289ad178a19a4336918b079a3a1c1a4878d23ee3a544cf43318c3610f467187ff0afe081c1cf80e306620d2c5754435818a03da1c6c55f25aa19b422a42b78cae06b212bc06716de06b438d838d1602095c21a82b7097510d65a28b0116da2c9c30d87e50d1e314a1c6c71b00ce2b4c5b781ad16a22d6c3568b6d071a2d1421a84eb15d647f41b093010fce44b44d68017178a0d24334866d093913ae5a88311076613fc25dc38710f510d61b581ad00ce2d445ad86ad16da2c9c30d83870e922d8c21a8aeb06c2166221ac7e5135a2f1418883b31cce10d42fa816708ab3544994899e886b0ecc8ca438d80ce1c6c5b781ad04af196432e854723160bd422a8e86835b019c5b68b6f09762c041c6855f04ae1f944d38c4f070e10d45758d9d1d0e18140d687bb221617f221ac06716a22d6c5b682570fca0e1c4d68bc5071a12ec5b7836f0e922d8c27583bd03590dbe2af86ad22361d241de92cb16c635448a9425780ce095c1c684bb16021c6c00482b723fa4c048a384ea86a3171c83b42b780ce00242af8b6f16a22d6c3568b6d22360bec1de87e5135a2f141c3874916c635444fe8ee5133d095e1c6806709762c045b78b6d106618b498f871b056e2bac12b836f1571095e18183a50c5a157c1b187eb134e32241c3833501c6095a15bcb6f056e0d4474342b78bf20adc0ee862d070e4b540b48c36871b019c25d8b0116de2d445ad86ad16da2c9c1c68b450c361f944d38c21189e36743ff852b15d50e361c6806709762dbc5b684351a222c045758303074a2c9c5248ab8886b019c1c6869723fa10d468491470102077415b4697906645ec38d438d80ce12ec5808b6f16da18141c68fbd15d50e363028067164e12ec5808b6f16a22d6c3568b6d071a1f944d38c21189e1ffc295c39f0d1e1c44295468f968a2c9c5b687e5134e313c36d8b5116b61ab43ae8a1b15360e9c42d8909135a2f1461089a514be1c6c569847d1a4247ec21b85f30a1308bc64d8cb30a1211822f9cf3f234a20da1c6c067097620cc31791c7228e0bec2f9871120a601641c691fc8be7471c17d862f228e20cc0338b5116b61ab45b6871b15a6151c20381df0d2e2ae402b83650fd626b45e28387094e116436e8767247d17c622c8cb28977019c5b785f11d0e2eec25d8f81225a1ebc4cf45f18c0a019c5b78b6d1286019c5b78b5116b61ab45b687e5135a2f141c3874916c60f2c8ca81d10be2059c6a88a388b332d445b687e5134e313c3a486ad0eba26b45e288b9134a2bac52f8a1b15361d7c2c58b150e222b4c8fc8213086e2eb443744ff96b61ab488d87e5135a2f141c3874916c60d2414584ff073514ae58a868f19c5140e11691bc89ff17cc0b391bf133d13ae2af85fb098a34347c08017244e1efc3998ffd25aa1e9c923899e89772eec7c0899f052625ca24ed3292316267c1488d52890b0b541cb44558f1a48fa211c2f50f1a434a186c5fd25760c3220ed327242d0e368e382fd043a115415b827d031a449c023436f8b861f0a1a8c435186e44b48a3818b0f7a0f02186ccdb1ff90be600e8ebc855b44b41e68402851332046448f5112610a1e00f810a850b347c0788ca3134d09f6111826e830f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14742d4418d83422e448e3818d0ada15ac2f791bf245506360c687dd0d8e1b248368121245506363f08319063648ac0c684cd133e1cdc1ad82db1d9d2e4627f81a124590dfe08082c106fd268e2af862d0b821622009c6332236088c00947ef8036496a0f9cbe9187e08b41e1928503e513fe0d091e31722068427f91e28933159408f81a109321c4c3ddc9fd0fde206c4d188170f7642b416e80628933159408f81a10e3216e424c85a1104a42e25c9c43d16292e4608f85651d021c4c0d0830f0fc21b1c9159189024239dc23d8be90c060294133924f19a91f0600c87c0971f20946764943840e34d21bac743169106860d0811f06ea24dc57b870f0e1a2e3c244800883430dd408f89370e1e06845c8855f128612dc9024b91823e1c34244811f06ea24dc0d08b510e1a2c545938b010e1e2b4c5a28b8f15d60c0c03c8f9d1571068608f870d0912068408f8aff06ea24dc3878009171f047c1ba870f09fd068608f870d03422a662d789fc952b157c25b41a1823e1c3424481a094a30d7c6b44a25887a1efc18088d112ce24d45f092b90af51efe21e83450686038c1038cc0834306843df4245861e461412249fd8aca27f42d141a1823e0dd449b870f0e1a13fc00489ef14de2af45778a3315e64b5c56a927115da02ee3af86ad0eba10f405d858b17c225b40d2895712ea27244b587d70d0a4c744048de300f206846d547bf823e0dd449b870f15ea002427fc565096f3a0418793070fc241b436382c086eb047c417811f18960dd451287bf023e37cc387870d096e2bfc5b78b6124ce2d3c5898b2516de23d40048a65040e2f844b38c1b17c613fa25bc11f144a1efc38791a914a2280c5238b5115062d2457a8ac7167247a44da8009061e2a543ff839f068a038c3a787510db6216c25b89cb127235ac2bc8c9b1e7d12de25b8e44952b26f44db8d6b183613fe27f8d3c94a3047c3869163023e1c3c3df8a250e1a46a46f98a510e922be45058a4f15162cf4004875f0eba1fd42de8a65040e2f844b3896f176e306c4ae89bf096e2a62528c7bf1d0d289608f870d0911250e2af862d186e170474189430b1912262da8565091227f62d08e77133d0fc61f8923e93af43ac57549b5a4062d423dfc11f1042205c3cb929f10361efc1f49221236a3a9a1bac37516a5268e40b881b070e42a24cfc5fb221e180a08fc11f169a21b48ee496387b2258a4c3c3e7103d204609190b68f7b2b7c3568ae08e67029405187aa870f1474889421d9f0204266f4917681b3157c67785ad09322a742c78a51250242dc08c80d90211047e4368067023e0e1c40b821d0e2f206c16e87bc870f019c436811f1036205c16e89a3043b1e7c8f1411f80ce20ac43691e3130e019c4da87670f4220443f289ad178a047c5ac8b4f214a1ab484c86dd070e08b422c85f51529047e4368715130e087403389b50f421f9438b9309023e3e044cf85650bfa06e424c411f8c0a269c62787ff073e1e843b385650932484c67790b7023e06e404e86030d9213143998643032e42fc6ce89d715be087c1a549d7935a2f144d38c4f0ea64264974822d0626487a4dac98700ce2894436898700ce26d440f42af8c6618d42af85ad055d0876436821d23c50abe24c929b217611a46a3421d930e21b438b8067043a2d645a787e5135a2f144fe82af1f02275c3b387a1213242941168a9493af157c2fd84c51a1a3e0496c89c6855f27f45ac8b4f0fca26b45e2855f22360bdc51287670f424264852822d13ae2a541578b96952b46e41aa4a25903e27f61ec87bc843b019c4368717130e26d440f87a1134208747c08d0d02c602ac04e421d903e1e844d087e50c0a269c62787ff073e446c17b855f043a27f42668731013a293485e49fd934e313c3ff839f1792180a4ebc3fd036606c41ab8603099a46e24e3cf030f5d26d61ec89a387b6268600e899f8032475a4c3c86d23c6019c3cf897387ae207a4b8c79707b220724b1c3e91ec9257e1f2809d0e5b15b439649438362493a479c4ed0c0523ae81883a5220523a66868ffd0376493a456cd29137922861f483e7253e3d92437c82919d921b60338803905233b4337867107ae4be43cb90548f870d8451447c1803600744b0438f8cd60e3c3e045f989aa2d821c7c5650bf2126494f90610f2e0e3a3e0c5650cd617e494f90610f2e1eec03147bfa53e205c83087970f7b0fa485247bb8cd606fc0dd8603093244c23dbce95013d1ebe2af85fd249e16423d3c3e11b41080e36384cd04051a5e03d92728d1f051c136834a8bf319ac40b45f58ad6271a2e3c75510b6285419b8f3f0da615ea2ccc7710f6a23ac5c145418eaa09aa295cad506c62a8a24ecd6d196d0e364da873a86df059c050434f8b8e1622063c80918e2031a0d4c2232429019e03392430352019c8ef87150e2e1f942b28b4f16962d1c3b689a518362014403864507861d0c25d8b49242633ba0d4c0670352477c38a871706de1f941c6834f093a269460d875312ee2d6224ec47d22d61ab43b6875316862adc574864d0c9e0d8c68f91bd134e26b44d289af178a306c63e8cb719022a5c52d824f100e0b1c24e886b10b224340298461179a04d42058931065a1b521b7c0670e2e1c548ef81a9071a0d3c2dd87531e2e046c334866d1ede42921a7c47d167e2b94295834f1566) (q (ReplayFast.packedGroup 6 0x1b0c67e4d478df6422c37b4c058a32145437b49838df2147437d48c59e8a01123f8d1c50e7512260c88ab6831320b43878189091201622cdc2cd0f9113c634887d0871f016413b4191918a2aca05dc0b702ca1cb41c8809c816f028c0528d88808b159405d866b008a02dc2dc929b0b4611b485c882109e2166c85b40b7817619ac0c88821071e02dc3f8495f87a2206a0c8c0bb0cd601140c880bb0cd60114278856500c6166e3db91e289e302945e083e512be1cca0c8cd8723c5063617a87c881bf290497440bb81be02ec4f291e281773a5c41788f50bee13c4022866d0cd21fd40c681910b36349c720898f0036429417c8d472316404c6f687c11cf20d646028941130600e498a80ba9d2f478c06fc4f1008a19b43348e9713ca037a74fc0f106713a5e27880450cda19a42b280df105e17dc47a84b70322440c81883031d2d064617a83d303213a5e4c782f91a8e404c7b3903100f21f0206fc74507a61ea420d922b0d8e037a744ca0b149e2a2c5ce4e3b9406291c5418b9c8c7b012499145f7905e380206ec0a50146059404e80dd052e13b42fb44f1879613c418b8f071bee1ea42b28dd903fe497412682b5059a0b4c1ce8dd1080a20bc8f144f198ca048c1e587a91bee159471d8e2d0156349c51c84c708e6180c2fd815f0c8613c427985210bea18f441782fd0e1e1f42714c11b1c523c1a179c2f3047e09d2741cb591f4e2d3a242c70f12d10e6e242839a8bf31f5c14a40bb842602ea1c5c7ff071617e2729c31d1e5d38ee7168e3b1c5a394a2a6cab10e922ab2255c4ad095613bc2a64e799cf22fa273ec7190fed39e664b8c3e9ce7180c86385fc9ccf0f0c2404e61a61a16a2729c6690cda166c724cd2708a938ee334866d003634a2716c31707ba42c266ec11b19b938a664b8358832310141ff819103c10a7614e87fe938b3d84691489d9cf2221a3dfc6ad0f7d037e2b584cd138a037c44e92972165389692c8dd89b5f349c85b8dae9c133d3c14b4df7862e0d52107c85510b6014410782649bdf072c3424dcda14a36961f2895e8f6f1edc18f81672075257e0b28391014619c46c4895e9b4317446394d89899a03723dbc7a105221edc36384cd0e7d361e337906509961e7c5ea92591e65352e40287671d29258e8668ae4914320a4450929f1bee258c6a548a19052228440d4d7f905e1f1a6bec75315fd0abe6108c4f1262356c1574d6d9abe022a5e4cbc91695357e38987fa831306244f64d579a9a35461eb92f89a9b0f646a64d47803200746a34d4d9042352e3cb8818931f006400e801b131d351e00d89b29a7303cc30e85789a4303cc2bc485d8aa234823bec77d10b934de400922c9a6b1d6c815418d803e0632694c66d24dd329633c80648f7715448a443bb87761eea53ec7990d821a6c65288170cea42bc6e0472b94fa1caa2e3c7570b8d34860158ff89a2f29f46a64d1194fa3eea0c4c83303112f263d98bc89a1b059c86c44178082105a02dc80100b5063618d818c9a1302c48424cef8622355a660c55d24d932f62ae92568e8b00743a24ca3a16e45ba34ac69521a51046190841084671ae411944238d2a108a636c1c318d9323e236918c990f1ad48e64c698cd6444262ec24b1dad0d462ae83508f6f1e843db427d85ee09f2506c07b1419314e2b58cee84131ae41044c4d86064b7a5e1c5ab25812a663628d4a93eb157487849718cc23982446c5631a711eee18790708ee3092c7a0469d905225c22e7c6612395132605384c884671dc411986de8b1703047f944ff8fa2144c2a440b7902e206c94f8797016d13563a184d489d7081c1a544bb913a398c39e4045808a036425d40a9906202a225dc8310fe5126641884898b9e1fea14ac35f13e9062617e827504ee07d488b869d080d042e1038fb0808b2e3c02240b78aca16e403181bb037e44c430140458216096408582b70216011491680b7169e2ee457486ad164a042c2b28b6716de2d3c54b8a5b142e06248f18b13216642d43ab8755052a3e042fd8f830976132c92683d321490a563028de90b1645dc4e48c69097502de08580451846042c71b861b217e48b42ea8f9d031222343b68a410ea626f44df89b71382280c5238a8316122ab456f8939132e306c4ae853101e2201c2bf8f790d16409421c80b6831315942dc85a30b4213ac091846d08d20f4c3a24045821603643fb85b923c6062418780448313159474080d90fee16e40858de922ee48ac18a87e1052a13b4321914721f9042e06c8bf881a7034c0c4810a855f0c043eb8bc30689047e356843d023d068648c8490831b0484836411f9ec215da06cc1a1023e06342af85af17b644ec24c8489242643c423485890b1e0abc160911b0d924b9c06c4499823e063427f81a109321c4c73e922c8933047c54c818d89320632244c5650f76047a0c6c1a1189a478c0c68488911b2c845a58b0f0b0e223457292e9087a03c44de89390afd12267c0811f0e26068424480459f0215942fd87e11cee1b242d49189008931360d084ff179a49ec85f8bc917d92f369758b68831b06840c691e297931d4c0458ade97732d9c3b68b6e97232d2c3b68b508bdf029497642958d9215944cf85a91b12147414a448986320c6c915418d823e06343898489023e1c4c0d08de90aca45dc25d83d507a6018c265899f2202) (ReplayFast.packedGroup 6 0x18c2af85ad18a617b22c0cb4f196a2d620b4cd9523c619ac2af8169069e058e3cf801902c6180c398903282d305a42af91e30cd6160424d8c051b820d3c30286970d421d9c39984590bea1e9e79a809c8e671ccc3f28b4d16d62d5c94886ad11591cce4d389ad189e2f1415b86dd0d5a2d2c57a8a41169d1a860b4866b069e16042af91e309361a5c88d921d25991a5e00d90a5003a39022c0d1e30cd60d3c1b78c688937029426590c2869f261c8f141698cd6478c2af8b8d1f0217f41a7869725aa05a424d87af1d0202720b4c0a30f6e05a21a7c66b069e018a039c23f00e5152e28a84251ce515263998bd4869f157c1a7892289c72d9c57283a515f513760e48ea8861b138c26e868282bf2d843578b4e81af11ac2154063980a018c4508c0523be018e335815f00c6035c3c4903881af157c0af80630c5a19ac7c08c3701ae058c04e8e810cd6018c2af815f0c5a2e342fd84c50a9630dc06b81b10d42170c7c0830c81af19ac031855f0c5a035c614815e81af018c0af862d0abe2e343db89a10b01018e0af80630f1219ac40f83e900c62f1c03187a701ae3014436815f0cd61e2463086330a9220a43e34c618abe30a67c092bb0f5d2f560dd881e978f20a494f47a782be19ac3d3458182be1edc1b78dcc80c72f1c2c08bd51852057c33580d70abe27f403190ad171a318483286350b06376c1f78344985319ac0af855f12e60c3c79a8e7f251a027439881630c052f562c08bc702be19ac8a083b900fe0c4461483e51b5e0dbe3cf84cb17aa0dba2c0cbc70cd6057c06b855f1aae27f42d88d950ece1e7c03182b70fca269c4d68c4f1912265c5e285811c0523a67c085fd08f606e405a458182be035c33589fd0b6242fc2c088e91247157c4914e0383362ba450b8a9714b62d0c5898b6715fe2adc1b18d2d169e14c481290470d5a46f43aa86dd0576216c22e88669b2b19ac4b94d57978e19ac0af914107a20ed405d81d106de36ba634cda51b5d21fe433887e978f19ac0af89878f42261a5e1d089070123a630280de82bf19ac6ef815e9007170c7a544ff88b2120c730415f82be18cc40180d70cd6036488d91e310520bec27f4803980a035c335815f223618cc8f183d110da20a417d881d0f2a3be224dc1651b5d057e401855f0cd617ec5e180d70cd6157c2fd85fd11d2057c3d787331b29057e1e88bbb02be0594833919f063a006c25e849a9787385c4b948e98cd61a748f146e9820a0d2a268cc0b09210ede200926b0809035e06b866b1b81035e8f1878f1c7a0fa433583b723c61e3c71e88e90c66035c2af86e91946152426890f28dd319ac053847923122f1a268c63317861b0c37484d118d12f0e71e8c970c6a19ac2af86ff08ee39cc6ed8a9c91d3478c1db878f1c7a19ac2af85fb191a23a21dbc66b076d035e335855f257a30dc5e180d7037211e423b8bd70092355c7ff8e3c9b831e648b886c11cde44dc6d1c3db1b813656474881e8f4720a47da43b7876e2ec41f083170f464a646d74d8983a60ff26c3d12d0729355e4cf84d11ce601f485d424184821bf26a9c31923d92f1e861906711e62f1a2c0c55f257616047c0436f8abe19bc3cf84cb1cde180c363836e9a1b03f42c74b718b922dc400b87f69a0b19bc33887449827323439d4b97972e478a602c66b171d2e5e5cb8825253e355a5cbc8250ce2380a518c79d1fad260e121918e8c8730142128d4687c745944f04389816e0e243388fca871302dc46286430e0220841c4929f0f1e44721dbc3e321f102de4628cfd118a0edc4628cfd016d214e051809d063e08f205bc0b70c8605940e191e3072247946ec472d90a62012321c8c523c6219473687448adb146c28f86f6847b38241ce419785a60b5c37c40b7918a065c05b86430d821b1436187db0ada0e4c11e4643918a02dc1dbc6c123c502de0cb88c5016e0edc2b6c701105a1e4476643b7918a02dc1db91e288eb361c59043b78f3639ba05bc197118a02dc38083b708ea008c682801b02ca15947394475918a02dc380856d1bb10ede3c390f5256d02de8f188c5016e44bc05d8e96816f02dc2b59248816f231405b83b710ca00621dbc3b70f3a1d121dbcd95146102de05b92af0139065e46281970fb61b14360876902ce2eec1c986031bd2029c25e86428727059c1c98bba832f23140cb870108ea0edc124898288eb23140cb87010ada0edc3c88c050dee180c23a836e876f065c1db88c50e020f7c74c4197918a065c053872d0fb61b0c36286c10142059c5dd860309da37a4321c643052e06646a9472d832e1cb446291e309961e6c5ea48f38a32145454c472d9c4a065e46281970fb61b043968d8902ce0e4e4798da2832f0edc89783b7118a0f3c1e6927d0aca0edc0cb816707262e5c31e4197876e180c2fe84ed099a190c85781971a1a18f22b6c56b0ada304a74ccd47192e2f4c37c43b79d320eda3b4c6c30d8a08f611e87689d33231467ec70117f1304e02380490df51cb667e88c4876f23142b28ebd0e5a42cc7538c131cda0eda609c8c50aca1cb475390b31d7a3b941dbcc131bd23f3c8d0842b09da190c74c83b7052d3b9639685650176219476bc01d003618f275ec56517763764753c6c30d8a18f274bce950f3a006a168d19d05a139067dc87c09b1323145dd8cfc9b0f1dac58f4cfd8d8a))) (q (q (ReplayFast.packedGroup 6 0xb4674d8168837727a40dd883305fa006c00e8019009242dc69387051b720b443ed84f1072527a62e7898f0e8a3d9400e801b003228143f28cc5134a306c4b08c590e8a3d9400e801b0032108431e85ab0a9e15944d9847f087a27a48524a05a16e349c50245cf8e8a3d9400d801d0032012402190b71a4e16cc2d38eab0c8a173c5fb8ded1bca35840124de58a8e1c442564a05940a462a6efc2fd0e221f3a6e0c2fd106632123a2cdc10e89376e76a893112a20c041e5835c9b9b171463d4dc1a16e007400d8d2700322fa4818882f24ba258418087f30bee1c343809013131e37b410986ad1b8226cc5f088c512ce11fc2a888d09b8342dc693835b07ae31945f489df2529076e2ae8e8c827f040c0ed813e894f151c25340b58e9202d26dcceab0df5251e00e801b003220246208645128e159431e45eb9e1a378c09890071db2219a215c5890bd610aa6d7c58f09e637ea63cc5b318f136b6593861b16dd368e1d08899166931862cf81c11a8d202e303855111ea3dcc62d86d710162c245a88aad158e14c4324804d1ade25644ab8955122e24bc60d8f2d091e177c21c84310a021194485891f1b59217607785789017181c2a888f5101610f46308577157230843248f7490173dcc303855111ea2c54324885d0d0636941e1880b1396272449c8c4f0af2038c6d1480b8f6a202a6d2c30f212e30fc12480d090bb192451b8a730c0e15444ac895712aa24e460d85770af210dc42e88049b470c3c1a28b13073e4132630c6070aa210f429885771276308448c89571e5a31845694d5f8e120c3c64f919113052dc63a98b3493431f5c1b183348f7720c42e58d5e8e4f018c59892c9165d1aee6278c210aa241342bb82a902fe139442d884500da21e448389890e4e1eec07a832b13421aec49847bb801a030c7e04727984215442bb84e5125e10f42188763134203d406180c112621c9c3dd49a1984215dc2728ba9134220da335c55d0b9219ac5b88f5920ee13cc31f45c18b823d221f1cf2916dd03464f080d107c5365648b8f2c9aaf2c6433785769a6b2cac59a8749165d3436824857b07430e845894d059a2a04e2668cb6f17722012665c7ff09b631a60ba912498c319246b74c538c0a407a61bd2cb010130a65798aed1ade2bea60ac5af0aba39ec5ed4c05998e44ea5ebc55d0b1e46cc068802117ab2f6c97b85a4978f17242b18d0c97671d545d9410d823604325cbcccb07ea3c1a5c9c24317ed2e3622d845d17092a363068dee950b102c2304a41933a2cd45a1860716491aee7d186ba93432f7418287630d7a24c24cdc6c112871c244c148e9928615ea46cc3d517a52056632816c81f716ec07d42398fca30546594143987e0c3c1f6834481f7046c02a81431cea03ec0e9881511b208e42d384690841236640a811b19a1205608d80550286041407188151d5a146c28887110e161c4c03384a7085a477c71b89f90aa2228659a886f965621b63a98b30902b015408d8e7503a608e440a886c8473087c11c801a90db015408d8143008f03ec0238a78902b3dbc00e41a983520202033c06300cd1fbe3f28b6a8f5f20a461d47aba28e455c0404273843e08ec13947338ab224c2338c363060e2a3225dc20709761aac36a466b820e172488c81468cb7154459b45f58fba20521f4cb2717262d421c3c671164506ee00e87ee82d342dc69385f4821305547f940dd8e9e1d4442f40b5803a006400d899a80c7018c32d8dde80c702d43358063118a37045cb80b4817709241aa40b582d206ec05d80dd070e3d94084812301690e1e2b2806320ca1e7c3d74109870e03740dd80bb02d219ac7b2812307d20424474846923720d5a1c3c0dd02d219ac23c886e81bb06ec43640bb837605a43358bb116d602ec5af80dd0f2a49da06ec66b02d206ec05d88a10cd62ec40b480dd0f5506ee399866b03760e1c6ca47af89962682399c1bb02d219ac05d83e1176223643ca87ae837715940b4866b072606ec6d28a41024632ec2b28123016a11641f48e3d0f121d9c3998f350c0a3e04810863c93fb10b42bf48e980c6174c4fe41099b4a15940318119150a02d4474810908f52e1e5aa8db9168d2a1608c8fcc948319ac0b4886f037719ac0b48565072606ec40d8e3d1d5e20a43d541bb8aca06fc0dd836f01690e4e00c8ed681bb19ac0b4856507262a1471e80631482059473985fd004637a406e4a8587ca3ffc00e863c948342dc5eb80b493432e344c3cde92201248e0aa81e7070122b63ad92cf1a6921be8b887990d82368a05dc3e120ca02ec6d7486d9142400a3dbc30f15091ebe1eb881f150208b43b38df30fca26b45e286df1c4d1e9e0aa83808f471b144f047318f66478a350c0e3068d1a5e21e89f88ce33d1c588466f96322e1c59c41698cd61a740b445f597d240c22f6c6c10e1228c224bc4970f9509063858240869f3aec5904063869e4b24031454b85f61f2224dc53d0f8d0d3e1a7886f00c50dbe2a58602869f19c4337923500c61e5c60287a310520bd443687c882c7015417940638cd6018c8f1855f02d2058c4b941698cd60d3a080cde515a1018e8f1816900c6157c1b7849a80c7018c080844923c6157c3d380630202112497291e282d3478c0808063089219c433792f31a090406031855f02d217b408085ad0b1d17b60b4866b23c6) (ReplayFast.packedGroup 6 0x3a9e5778aa315da2af414a8af49d2f2adc5928e971625250e3ef87db12853a5e5748ad1052a2d3a746c67321c139ee2bc857701e2173e2e78aac971f2adc6918b248f3f1e7c3d080188b2b20943fa8595171d24864908b269ce73df42a88f609ce319247224e6f955e2cb459d8efb15c11f6618187d89cc3006408b83d51d9d39260e0914e9c83165c3f049ab93562c5a71ecb2d0aa22c72713cb050aa22c0a712cb2b0aa22c6a70bcac30aa22b02704cdf31261380e55e830315750386070809c9bf70f6c201465b8cb62c9a2cdc2db0b3537e60ef8833080d31761878a790236385462e4a719f8e27f21e0c3c115760d8c54f8df91bf62af4004882907ae3f1c7578a709bf70f2c55d83631bf50fe63e583f90f8d2b2e5658749158d324e3f28c93188d37e6566817115a10f0655d8363078220cc4158ad301162af46fc8dfb953e0bfe18b8f0685570c5c1fe82ff05560e5217fc31705fe0d521e0ca9f03be2aec1e08df9080a10046fc82b31fd60bfc6fd881915a537ee6fc808b1bee2af26fcc3d707962b4c0458abc87832a7c08d8a9f03be37d46fd80190a7e37e43028abb15a20f0420083c307ae0f2c5698abd1b3a26dc60d88090c8a44ca1e0cad1153e077c6fa8dfb003214fc6fc8605073e0f041e183d707d62b4c91f876721390f060cc8a9f03be0f042024dfb953e37e40ef83d5022e1004202819907830acc1e04df983be37d46fc801907aa045c2008405056637ec2e68bbf027a06541e0cc65078137ee0ef8fb322b137e60ef853f0b6e1aa26fac2f5239137be4688967126a2f84197857a93fb199467645cf8b9e2a9a26ec68509ba1a0a47fd0ad215637e400c44a993fa12a218ac8ff0bc10c4e18983150139199e30285e08ccb19943334ded8e1225a2333c667003136566ca8958863f0c7c04e4de584861c1470f914d2322428207cc137027202fc07c478d8f161e3400c45c79a3e269c6448c2101e20d8c3ab8de513f230e43eb85c69bcb03c41b18a150da619c419d81831f6d376e3ed87390a321cf26dcc79b1ce1368e2b4856701392dce1ee90429243181c59b443f96e64532066c6ad086e10fc0178d6b0aa232c43b68cb711fa3ea440281ed139224bc3b085df019a140441f89210e8212e26cfcb4b1dfa2c226c6c753165501c64ac89571272313c6868071209931a671c838906d6288c6a888a118d235bc79e8dfd141e2d9c67a8939137a378c892904c98d315444ac89571272313c4978da31c162fd483e904d0bc22a0c6344d519002351e324896116e22cc2511cb0f14462c4a693cb7116550b465aa8b0b05a22d1a67acb0f1c162d2a675c67500313346896839690ff193c43f4bbb9f022eec04e4cc599a22d62651cb2716322c5c1a78a9083c3081c532418f831e078262cc551209215dc83e80ef01ce413a622c9a7135a2694627875d178a306c3ff88390ebe44d261bc781078a201a60cc6b71e312fde1ed83d9007128e622484a4940b1b0c23b85a10cbe27a62d28c610b41041e08386390b1926ce2b68d4681ab1f7c06a49ab8c922c624c7cb070c922c524b0cb511672192459549518f361e7400c494fa3421bfc64b8643838637d204fc6c10032190c6cf409d813a027a050cea5228e30da04fc0a1013e0062274c7870f9613a46b249498a8a1f1a1e7d12d079e100a2e3c1830b8d23ae121870511d5251e2de87fa92832c8c3088b328f271e4c3c8801891f33c8c2d448f1a4624812475c6c119e904ee09d8058907b4b448ed86008f8317ac68847458b9a01546f2463d841a002c50a833302fe3b7a313c60b0fa63bfa2f5c805059620222e7c43d154912ae2d784710e0e26a475684aa89e3306c47d88f08763181c168cd6f016b3064705401d904a42ac856801b9bf21d1200cc01b003a00644d580499a4e09148c5801b003a006402480391bda258477780b4848b007400d8019048a0f0c51c42458e8a3d943f289a5183600e46f6880710121d9c3228ca283b70cdc199817f05520ec2063c30d0aed00e600c801d003626ac6a8918b0e8a3d9400e801b00321f940ed89b3018e091401c40c7a16e392201cc7451eca269c62790312106010c8098361134a306c4738c89003a006c00c894100722544475805b107a031c16842c5917a1dfc28386e283b7007400c801b03b615bc3a28f650086404c6a8918b0fca269c4738c89189e250447c90b71a4e091481883611bb61f5422a895111d6329402d883d24363c146ce894f02e60b1217ccc3f0011076e3a28f651aa2462c02190130fca26b44d28c1b0a9e26bc4ae8c7d123231d400d801d003201244a088f9007242dc0ed8bf3188a18f42d5898f1ece191417c804d06ca20144048781204617ac3af87c088432524273885b0c4e0a9c6c64393882612e2168c74519563d92021c7451eca1f944d28c1b00860be46a8918b003a006c00c8a390786251a0ddcf791b561a120b4c1c91a21010e3a28f65003a006c00c8043084216dc7b381bb134e347c0b441bb803a010c00c801b0c7a1f7c2a784210b5626cc2db8f670b9e263c3a28f65037637b46408c2112c21ab421e8be11d3615ec10386a12061010e3e0865708fe173c4c787451eca007400d8019008616dc2d58f67136610f42a882d08087173c4c787451eca007400d8019008642dc6758e8d03b63d9c2a789b3087a)) (q (ReplayFast.packedGroup 6 0x24c2691c75715ee2bec6918787057e2af2777c43d0fa636041098215041a3cfc42a885b09ce13842bf849101e2013a0e7d063039d31463f28c5121053b962db8b749dbf1dfc6074ed78e0a0bf471f87cb106640b275fc1df1066319a75ed00122113aae3688fc8926f24dc8bf45699abe15a24c1c70913063aac24c8319061e0164114493799fa24da376c6c10dd9354e1878d530fc21b0c1bf4ebb9d020dfa755c31b13353a9e7c083130fc13a660ee90ba940320c45004e5582b61f826ddc121182935f66be8afa926f45fc49b8c7b8b5e26e249bc8c515e224dc5808f4515e6192457786071caa2bdc2a88af50d5a31ec576843d1dfa25b457d8207105e3804532927098f716e463d917e926f24dc57a8aff0ea62bec386907a926f45fc57a88c515e22bbc57f861110422bb421e85510aee1d2449a8af911f624dc3c486451032177c25892871b7539562de8aff137242fa6f6c20d19be2f726f0c4e7213537766d18a7919a608fc7914dc38b7227521dfc2fd10520f5c65d8dad18ce06cc1df4dbb8ce619d48814dad87ae0ffa6d0c663023231e26cfc62501de34626c9c75d240135e607589f89aa3193c83186849a53193c6c946bb98421aec8244d2386c21b548f38f2b05523dea682c3d307aa144c00c4d03860e03ac19b4cdf8fa61f5c14442c18d861b141604cdda2121622669c5b71e393316682857898d32d0c2988b66901719e4634456b8ade202a215c56b0855330e0ad92d291f3368c47c4cab8fc6016a2a4c1bd0a9102ee18c80ba907b1f7c41e4a0586323372429c16110a5159e2b38a0496e70c5c5b94563861e3c1a18dd1ad02b505ae2b0831a82b70c640b5409d82b602720b0c16101390486090809c81fb03f404e416782ce027218dc563013905ae18d809c81b7036c04e40bd817a0272010c02102d5007e00f816a993b167c6af89430ad13236568915d162530a65538aa9209a2ada5f6cac30c222b025e9cab715a231fc58945a788da16ec2d3460f8aa2183c21c8db6978f20ac586d0ab13f921fe43f8ab894ab0f8c6624a4d804a2aca43fcaa5155621fc79d4969949a39fc04e488d8c922cb243fcaab0c922aa240acdad1689203e5b78bb919551bb68198f3501391a3e30d8d228ba31f946b089a7134a19346278c1b1e0221fa0aec15d01390c7e18e831e876316cc66941d98c8a4ab205bc7dd06b207fc83640258b7a25a45e7859f004a174408d8c6515f63d0c59f8b69118a2cc43248b21161e2d9c308855116aa2a3c5078b4b0e3233d41d886ad0eba10f412780b712720c244b6875f1bc6203a08ac10519a900965a585c90ba2167c4498b6712061c64012807d00f6040c0ec8ddd0c6a44240cc868f0e922d740868115204e29543764115822a30545e346ed991a1cdc3768d790b41044e3b38605213900965b385d10b3e157408983190636009418c87dd13be1c6444985c902363c745ba8f6f1a521bb421290a282271f840898a5523c5044e70a8bc70226223400b88148ba317442cf8bcf161a2b943fa8da1061e046c53c8f0720da0fbc66f4b0d961a0c842e88bd2829f053c5ce4bd3823631947a1922c961b39543dd9139104a02dc59f494f811e02443c147a999860cca2cfc11b0b3e1f7c6648da28b3f16f478e8b7508f2167c0e1894f0fba38a22cfc7a90b3d253e2de8b7508f23c740e18e2917a60c6418d894e8df7460c1ea86fb13660d4c8b6459fa342167c70e492183863a6205bc0b71b422c8403b8b310aa2181c2de8b4b064219e467a8935185a37b45aa86ad11a21f641808afb1e0e04345ba8f1d07be3f8a03bc8c500ee478c73685ed003102de1908b2116d219e45598b670b0e38e4587805912422cc446280b715f6138c9748303137a235c74f8207092924865298a0f0c923df449a8c211272306c4ab89bd0d0a41340e483ab0f81118e59d846316891da63ee8de10ed122262d78f9e84531c2411445978b923e7a03bc5650b7a046403b45958bee478a2b4c7091c72354c02c8229892a341c158822888eb11dc68143e587ca00621d8c6791482288c6a8811f1b3d067e3a18b2e821b06746d187df021a33745df410d8b7a15742b4810c833b3d140ce859704b106762ae8595033a2c9c2b2859707622cdc55c8f7d1842255c4908b1516d214c43418bed07c506762b2855d0b2e3d140ce819f0ece11d45208b171356153c3ed928b12ae1d1e4978dba833f26ac5208c9d251506762b2855d0b2a165c1d88f45033a2aa45208565160a2cc42988a7b147e27ec2a78d23126a24ec6108be3132e255c341868b0c9e19340e5819f1586250c4b08b2d0eda32c45d98f370f71067e14a8b2a833b153c6d185650aba16542cb83b11e8a370c324860703c62c340ce8a2714c6278c5598d6f0a6225644ab895b127224bc4cb8d390aee2ea42ef84310872004441b89250e8e216a0cec6490c0e03c47be8935127e308460d88fb1112255c2ef85e101721a0c3428d6f09f206745298acd06be013409a80090bd63afc0cf4b0d8c0e19245528f7d126a308460d8957161e00246a78c291a962c326e1c6490c0e15742a787db1cf624d460d88fb0bbe12c44a18649100a370c95643b195ca2b6c56c8ad715d619241d88ade8e8f1d1c81287730971165e4dc85970bee3d142ca855d0a9e319486a80091d4d3aa656282951671) (ReplayFast.packedGroup 6 0x2a646d185a90b4a125c61f828d09260ca400c867506ae17d418b88f08653298418d8a991b4616a42d284970bd230fc146867323fa0d5c3ee85f502b60c5c747842d194a0ca457a44938496124c76044978cc6197c34892c300310c6e53087910f26048c18d85e90cc6125c2d48da31bf6387224bc47702b629843c981230dea0d6218dca610f1e47f46be91ff0f261d9c24b812302b611dc18d44979afa47fc530879302461e3c8fe876723361bd418dcc3d1c8634d2167cbcb14c21c0c2388d49059e048c37542cf94c20c6c167870308e235246d18f9b00ae15340378bfb0b5216948d486450b6616e42f491ff0c361fa44d389af1842257461f8683051a148c07884a886371c0c2388d491b46190c3c986fd192e126c29e83f30f950b3e53082418486447c18d87031c3e45340df80190f260b3c179849704813c0e1ea91a294171d243ae8a4f1516282c3978af8998b1f9463a8d351c8617a42d585b72352153430885511b6e10f46624ef98cda19a400c47b18f92144c3d84ecd98f62982744c06f18a935f667e8a60998b25148d48b471be6389469a8b490e9e1d445418a03148e33148ff87e505d6269c4d68c21178a316482481ed061203bc36f88450e4622448084cc5937a1ffc1cf89cb23523894530882f1d120f5c1ff840105f60bf40e2806f159635f4026828d01e23312744cb4923fa39147a289609c8316f44dc8a609b7f184435d418d90661e4c766818c8de711dc8c1815b0de60d72375c79308ea04820c6c793031a012227ac0591a0d04f609e8b490ebe3a2209ec7510e9238ea037c06f1c82158c8f18dbf00de13d477c91ff1c820c3c70a879307860f5c8c291fd027a126c5df83f51f0a46a462e8b890fca34d44ce89a50aa236dc60d8c410cdd0fd68a383eb250504f627a806f1c823be48ff830f07de3e148d483f307ea36fc8c291e31c2a1e4c53c811b18ba092469a8da30aa23e548b68bbf0a2204f43e580e3008e27e4375842d1d1d36fe7208ef9061e01bc8f1856314f2416c0fa8dbf14f2158c82d81f50b0a046c1878f0307d60d0a781c5130436169c38d4eff8b9a3eca77dc7490ebe2a2c6c98b529df301bc0fc91e29c8313d403791e31596390414644f580de478c56884f515d239061b081f923fd13d603791e303f247fc27a8829106647f45a1856307861f944d28c1b1882201c59a8c5d24cd13d603784f50b0937ee1e983d50031365e18792fa8b0b46142b144f58b0a13d48f1806f1b2e29e42d3822d0c8a147c24d92109b2f046c037458580de160e1eb856289eb01bc8f181f9177e13d48ff8b610ac62e248c18c5d07ae2d0c6c28d3514820f8c8fe87e5164a15446cb44f5a3c601bc0fc91ff16c22d642b183c307ae3c248fe41f9905e23d2037c4f50a9a2b2c1af828d06ca47fc8f181f90b0601fc1de806f1df1160e27a8acb0a9a0d948ff91e306be20bc774828d03f2425c4dc90930b5e29920fcc3d307aa00644178ee913720c3c0fc44f5a3c62b4455b835f06ca2ba48ff830f19fa20bc3fa8dfb230a0f540fccef903f234ec1a3921514ca0fac29d85830b0a489427a41f9861e089484981f91c822fa277cc82f19fa0c3c03f83bd05f648542038221031e41b44ef80d09bf72adc56891e306ca47fc417835f15d237ec1de8fd49bf72b4455b836523fe0d7c5748c3f212e478c41787f5061e424c2d78dd29afb425c8498d3a9a4720cc8a3840107fe077417d808099af199440e449b8e06126a60ec8290f1e36625cacc1d188106e65ca81b9003d2e5697081b9004128ce2d584790b4127be0eb8dfa8db343942f3d3030cc90e4e09085a2865335f41948af90e922bfa194c32925922c02194caff126e2bf43f2875f19ae1b6457789a5183626b45e2832113de29bc5198393075a217c458890d0bce2bdc35688391b0222f410392710426083419482fd11a23c9411a8af11966019c22c841504ee3614230847d00b1179e4f78aff126e2bf43f289a70ebe335c5378393075a218c467885f11621ecc4d28c1b135a22e464083210dae23ac55e927106c21b5435982bd1eb90e4e49b8afd0fca269c6448c81072623ac190893715fa2af493883611fc10e4e49b8afd0fca269c6278aff0ffe1d7c66b86d9134a306c4d68bc5064227bc5378a3315ee1ab46c092710426083445e8393100e20243b38ef91b26194c327901a872724dc57e87e5135a2f144d28c1b15ee1ab445e82fd1072269c62787ff0ebe1c7c4d7895d125e27bc5378a331a46066c83181af034e1e3477c885f10b622c448e823519662e5479283930bcd2e5649b89ef14de2bc480d806717293be649b8e5d0c2e2bcc578883300ce38fa691c6ad117a20e409348bd917a1dfc81f4cf3934a306c44b8c4499af1d7457f46d9926e2bf466b8d230db21f944d38c2101e2139c2bf46d999ae348c49b8afd15461b646794d79a1420d5236cccd71a4624dc57e87e5135a24644d38c21064227bc5378a330fa63bbc6c084e702362bb4938857f00aa16ec36c4cd78ade24dc57e87e5134e308419080f3093e15fc3eb85510c3a060c5788af320ba335a691c93715fa1f944d38c89190227bc5378d79042a1d3436a8af90d561ab43af8d229af324dc57e89ef14de28cc42d8ef90fa635e47d14ef994de27bc42d893715fa1f944d38a331b02083479f89f9065a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c0ac42578b76015450281631ac6368c0e98f1d1d5a0062074c7e504ae47f402485e907b605e46f98caf0636269c4d689a5135e31d46278bc5183625747d489dd01d22d2454187511c8a34f42408d410c9e0b1c53683298db6049a074c0490bd2095c8fe83db13ba313c23e8caf063629843d987490ebe2a2c07490631b2618840bd87fe81d320e44ee83290c9e364c4338621124e03a2194cde31a661a2213ec2fd1c7e1ec416e840484af1f9453081791052095c4af922f009217a40318d350c1637cc4d38c4f1b3a0a3413a89f523521544157427594c220a41ed8bf71035095e02485e900c634d43058a6110520f6c322813f0a4614445fb811305ea1e5c3e4871100de3a243f3839f135e2844201413f94c24c0c089c67319d50126530811304ae151c2f38a6102f220cc12b85471b8201bc3f389a5183604fc02b81130c8a1f8c8fe88050ece48fc3e384b305ea019c69a834d235244242df86a925c6077402480810a36394212bc11314c22f2c330827505fa044c32287e5134a198460d91fd10120f0c402876714c220cc91f86930809044e5308113106629c2089ca6110661f8c1ed81791be647f40898acb00de1f9c4d389ad134a313c5e28c1b1f5222f413a8bcb0a8e095c17d84b30fa21d9c0338f11100e1b7c69a83d904620ca402e86170cf6049a12bca61022609d45e5854702f201bc3f389ad178a37cc8fe83db134a306c45e89a718422b2c09f854d10661f8c13e91a904ae0ca41ec8f11069a0db21ecc7e3035e194c403836d9a6a1d9c03387c6865305e46f983db1f5232bc18d813d1df6321c5a4425794c209f48d4816f010203bc8248d350b66095a13ed1091fb109d60bc806f0fce26b45e28df323fa0f6c4d28c1b117a3ea448c88b9134e2b2c09f854d14c220cc33c87e3195e0c6c23e804d0e3609d417082fb05ea3a8c13181e5046209f43e387671e22201c36e81af027a01745c68871024e0c2c399427d854e148c2a2853f1e5a020400c86d302de066c71d4275827e15343f389ad178a05e46f991fd07b6269460d88bd135e31f4530883306361f443e487b10a8a1d9c15c82dd1e22201c0d7813d0652348c146411394c220cc17e811303ae077413a8c8517960f0c53082fd23fa04fc41987e307b605e46f98caf08fa01643f289ad134a2f1460d8fa9100e2024240876724062a2c71f923f00ce151429f8d350102006464b8653079a09f42178cf284eb298417e91fd027e153441987e307b605e46f9831b04ea0d8c1ff828d073e451c1d98545245e48fc3e8876700ce1c4469a8bcb0fca269c4d689a5189e2f1460d87ff1dbe30dc4038617078e04f213ac11303ba075c53082fd23fa04fc419867907b605e46f98caf06360f642a285470a7e0204227805900320a6414687ed0572269c4d689a5189e2f1460d8fa9117a125c5458b4906da26b45e281791be647f44d28c1b07b622f47d487e3195e298413a80671a6a311428a803084eb0bf42cd82748a2b47f41ed8caf188a0f1c716922e892f1d2472284811a822a0c0d78a6d10e2124e30b8e5a87b705e493443d994c20bf48fe88330fc605e491f87d10fce1d9c0338711134e2f2c6278cc50d3e18143ff836d873e0ffa089ca6105fa20cc2028a6105fa47f408987e90786298417e91fd134a306c4038767247e14fc6fd4113878604fc2a68a6110660d8c203828d073e37ec29f83f502261a9209fca611066077c28a91a90b8604fc1b684971006439417d86050a7e0f641ed8dfb18cd0f6e0bc87e314c201bc38d8c550f921ec41cf82dd08050f6628a91a914c220cc09f88030b86439429f8605092e0bec0ef869d00920f6c4f78c67073e3a2209fc1df14c220cc3f18179027e199417a83d918ce124a09fca6102f220cc0ef86450a2a46a42e187e323fa17d40378f110ece04fc35486438966442209fc5c3106615142a3853f0e362efc3e482fb05ea020402481c1027d17d6530883303be0bf4633821b843637ea28ac5150c8a077c0928a61106617d469a84a90a8e173436c91fd069a26dc4d2904d0fce0e7c61d806e869b1544308831b14c2306c47d8805101217ac3b085df0ece069c2828ddf027a01bc1a645f58c8a298441987e302f2018c033865d0cb247f400c82f50fca1f2492a89a48a2b077c0928a6110661f8c0bc836d0952018c033851505f61ec43e482dd0d01145609284a9238e16dc35144a9979605e43f289a7189e30846f98caf1a6a4134308855120920bac6db817f01860cac21e80f516922a0c43b80dc892f44244014493a6061e5c2a3871b0f91006e6a68e8d003510664138e0f0cca205a1a6c05d0c2e31540ba85e30bc2106428287230972293c7624329875a03b462a817d19f10c6e3ae874f16910b3e28d85150bf505e6167817908ee056c18d877106a90c6e0bc82cf024638746d186f2859f460c0bc42bf953204841a986c30dfd05e618d8a99059e2984194810f0246046c090854d0d8611d415f86ff1d821c04565806f045a0d4c02491ff009a13dc3f589ad134a26bc45c8c1b18fa098c09a813705c207140bc840507fa20cc414839f0bd247f462a81c909ce19f42f5813c86530c6c54c8da314c216a42d284970bd20ca41e18dfb07ae144433491fd1a6a0d348a6806f092647fc3808d7e89272e543f5434d8fba0d32194ca610636) (ReplayFast.packedGroup 6 0x6b65dc8b5882eb157c6ec8f351776059c5b986011ee200646368734801b21bc26a80450b5e16d42de85b9001a0d3c2e785af0b7216f42da804509aa00340ba8b69159a2c84324804d035a24e445b904907ca038c6e28cd5073e081c82689b71382306c4ae88090d0a0f0c0958ce7212d06b64ac89bd13961ffc154844282eb16bc2dc85bd0b6a011426a800d069e0fa42988649152225644ab89551272245c627892f18361ffc3a1875305521d640ba85571c2e154440284450eda1dcc480890917c905d61cf802f0bc2177c0ba840d035a29dc12a41ad8a623df482480e31b8a29ac55d806d009a249424785010971003631d8b0f131e2c547138b03154a00340d6895912ae24e46278f7d20921ffc56b830d81c61532006cb0f0e8600320d6c6830a4610b418689391efa412456b80e31b8a0e7c8a3904d136e23ec0d685de861b25143a18753061900361a78a37161e263c4f98a73162a389c5818aa50aee24d46108939183623ec4ab89bd1bc61d842ef86831a521ffc3ac84f90f6a0aa442d880d1116247477884b9001a054a1a7c58b154e0d3c5608d951945162e2a88577126a24ec6108939183624644ab89bd10fe1ffc154844315a640bc5b444439a5219246b78a53141e1f02186c6490bbe2a446b7830d081a13e42218bd9097113562da8b3f0ea63402022c5af0b6a166c2c384d50b6a16bc2de858b133a0e2449b804505de00222cdc5af0b6a267467e80448b1726742b2856900890bbe36082ee8a9b0e7c6e245258b86157429245278fbe1622292c11b027e3c7c7b7865f0031145607b800b0b15142e3858cac89df1dcc3288f108953081c606449798fe30d48ae444f8c164302217c6470c121494341428d8cca0a321fcc009071224da1f2cb31149a3df4572419f833e2cc21edca051bb90f6630b885e86db0204884869f09de16221a6c8171f861992194c01b169d0c6e356843d185e1f6217fc61118b10b263618120851b0f9440d427d885a314a13accdb0b1d08c63108c5483c311a451c41898cbe27d209fc663206d04f637082c90db9006e530804923fe31ec0748a61009247fc41783db02f20c6c8d488c51a6a184400d813f0bd206245e58e410a9a3804565806f009a09d444188b5122a255c8e7910d151a04f411881e104c109d602491ff003646a40bc88c51a6a15443088df3055d062602491ff13ca298200dc04923fe06248fe801b14c1062614691a9009247fc0bc88c51a6a154430880e907b637cc530813f0bd2062456582750e1a2f2c7038b491c8239145d38e7a84eb0f6c02491ff02f2231469a91a901d229844178df3195e1ecc13a87670eee1f1c5278a8b0a461844548895912ae24e47be86ba84eb154430888050e5a272c49c88fd065641220c4c801105e1c3c17e827d1c7e1f440e287670a4645520b4c7bb031104fe0248f4523fd03a602491ff02f203a48fe8169118a34d4324813e82d3012476691fe82b316bc5e7413f9e8a17a2074ca61009247fc00dc82f003501261ed8a6102d219140ac8767009220a440e8e8d17ed01260b481590a1604fc2a683db01d201242f48bcb0fca269460d89ad178a269c6278c2102f20c6c8fe89b51072193c09e86211cba1b6c3ff828d245e05fc6f88dd5235105660b48645027e05e46f983db01d201242f48bcb0fca26b45e28fa9134a306c4d38c4f06361b7422c845d04ea47f40ac88390c9e201c3a4813d15160ca213ac54d00c612a48d485b11b6105a609f854d07b603a43f289ad178a05e46f98a6102d2018c13a84a90ece1e5c8d486dd022615742d8899882d30f6c0748bcb0fca26b45e281791be647f476f816923f909d607480490bd21f944d7895d0fc605e45308063105234d430586830a461f1c3e682fd0e3505a609f854d01d201242f48bcb0fca269460d89a7189e056440483c305fe282a09fc1791be60f6c07480490bd22f2c3f289ad178a3ea44d7895d134a306c4d38c4f18ea1f8c6578a6102d21d241a6813f23fa09d44028de310121d9c77d83c31416418c69483170d123a2c291806707f21f2c1ca82fb05ea28b414b427587b603a402485e917961f944d68bc5134a306c0b4813f23fa20e44d7895d0e920d3454581791be63ea463e89a7189e1f8c6578a610c92193c69a8efb00ce18840e586db0ffe1a2c0bf852304ea1d9c3e582fd159601bc67b42759f52049c403413f82d21d245308829027e19148708274827f05e402485e900c603a43f289a7189e3a2c3ff839f14c220a44d7895d0fc61a1434181c50a4604fc13a87af0f2a1c6c3e3434d8bd20f6c0bc8df31dbe117429391fd0dba018c2858e8b0d0505a60bc8df307b603a402485e917961f944d68bc51f5226bc4ae89a7189e32bc5a4875102b247f40318d350c161ffc1a681690122191c688434d96920f6c07480490bd22f2c3f289a7189e05648fe80631a6a182c3ff839f14c220a44d68bc5190e2b2c17e8dac82d32d241ed80e9009217a45e587e5134e313c0ac91fd00c634d430587ff0ea205e46f989ad178a3ea44d7895d195e0d340b48684869b01242f480e9179605648fe831b0fca018c69a8a611052269c62786450c96257c09e86db245d05665a4875115061f944d28c1b135a2f144d3897f189e0f6c0bc8df3195e0c6c76f92031a7a350472284811c860b1c22d8a6d0d7e)) (q (ReplayFast.packedGroup 6 0x81c10987af1589095662783a50ffe18142738e5d182206643d9816901fa3224181801b0e3e09545958a03105e3e5c153833901c63ff400b87f284ab313c00d871f074a1ffc2738e5d182206640b480fd0ebe09544fd8863108a20bc46388790716081c10987af15850e2e2b788e719120e941818deb067214541af8e0115850956627801b074a1ffc302816919120c0c12a8fe90671095662783a50ffe181410181690abe1d7c38f84e71cba304407e88e7060600b41068863108a231c4488ff31e6a02f40aa808f078e09fc955419982d2313c1d281990ea6298459f8c11056a2cc20f7c08f02a9066659c8c4f074a1ffc608860502d22cac530820300ca44e412a901e82d3313c0b484950332411459c419982d2313c3a98499105e313c0b487530932066446283a503de1b041c544998b0e36720f7c303074a32240cc88c5092a313c3a981ef02d20e941b5838b0f0e3fea24ac1690332231462783a506d62c6c3a9838b16421b043c3882f0e023fea0b4c495163612540cc88c519120c843a98b210e0212640b485cb954e1bd41af8ac0892b066446284950ea632244188303074a1fcc0f7c7010e1229340f78acc892b06644628c890642125438087091791125641883a5060612643fd8aad0b963a7c0f78059040e12545634199989e06643dd46f5874a0c0c19a8be7064228a479c851683331bd43d88831074a1f043a98ee910022c840cc8a0f14a61cd23e0cc4f209a2c6a3d8c83119121ec424c870110dd1ec658b83a506062aa40f78c5b15851bd637a87b116551eee5208d9c8f631bd458d8c4f074a413237ac6f5140e2c745258b2d1c7a1cd63a4875d0ebe03f44738c89074a0c0c76a8bdd0d621b3c7718ff31a4a438a37ac801189e0e9418187530d5a24c40cc8b1716621bd470b89ed008a367237acc891902084c2b983388333313c2a88b211b3a20bc2a888e719120e94181832106d629042ed804506fa27b41e1851717da06646f5835f154d03f637a8a7701fa2a4c644874f0e6a2f9c10387af1db6299a3d7c9ed0e1e0bf42e485c5071d1d3e67f8a8e8e6b20bc39a8a9b13be38040324735912617dc531835f14cd03f664483a506061cd4071833506c6298c030805d010a021c02f80831c760ce410682070f86299c3f186f514ee287c4ed88e7189e1ffc3a4801b0ea61b3c3028a8f12620bf407e8a7b0bb63c944618ff281fb080c32580fd047609c239ec753151d1cd61d28c4f0e7a29ec6088a7f0dea1cd453b473d8dea29dc62783a50abe1ffc302858d1ffa10b439e855f0b1a0d8c2d88a628e7b1fa44d689190b5a26ea39acf991f0d1cce1b0836314ce298c17e83d70d011bd66278d9d0ade322430d861114fe29ec37a8a93118a1ccc078859f14c51cce2b788c5010e0214041806100ba017c1d28303067238ec1098a670b2a1bf636089828deb184453d861b14fe0e941818a4920ba298a0f4c6cf03d11bce1af83a506e228a46968a471fc91bae30b8c548d7f0bd441981df1026101235dcda31f351a761cf8c548d270c3c53c905b1e0d1a463f289a718422ea46db8d391f6d19ee224909f0b1d19d673f837e855b0ab400c434f8bee0d3a32dc86500310cae1958ba28c971c14033464787463fca31dcc4f210517e635985f5861223422a0cc210a81133e0bd817f02710b3e01186c9099d08467b783571df237ec16785a881873c9c1a78d730e0e231471b825914820c3c2a691e30e3e030c1088a53141e2a3c5668b4b149a2cc45aa875f0aa21ab43ae82af12ae25d44e48d29151a4c744ee8b9c84232314190875315062cac5a38ac7148e280c712876d0e5a20141cf89cb13920d1449c8d6b189e24bc0718c9b0eb217842ef875b0afa332c2068ee28187285c5688b4f16ce2cd45ac81ad14aa154435689cb139225ac49c8d6b11fa03344978e650b02326c2be85e10bbe1d5410884130a02030c814454d9a8e0962254cb310c922cfa1a7c34f16de279461143e9813203421a7c34f0b7a0fa4593855d1dc2167c6c2811b1e3a02dc28d847b1bf620bc0118d8f006a461a251c6c125450fa65698b510ade153440a8b6f162a0fa45ad88c50d5a2cdc32d8e071c162bac49c89bd0ffe0e7c51243e98b3e0d3e2fa83e9069d01e62fc8078869f17d42a6881516de2c9c5698b1515720134251888309520d3c57544a986be03c409a857f021e24e463289bd1b3a24da1a7c5f50a9a20545b78b27168a2c5431d8b370cb60d3c2bb882f1dd224ec5a88b5b14ca2edc254463b918a0bbc67e918689473084627857f01c603c42518aea8beb16bc4dc92428a9b46646858b68894715343ff42b383ae0f3a0ccc49903be101420091d1056602040cc81950d523fdc2518bbe8a3320c400444cf8e721cf428c84ce8bd30e542f3c3df07ba00622e7c37f0689166e3ee86c50d860dfc3d142478fb6368c37b86f908f2091a2c5c1210b4913e62ae844489c72cc43b58b2e89ab320461088e90da912de3038cf4888b354c98342b5856a110e0ba863326350ad62af82b50c0a110c3768f35004a16bc0908cc317b6146c3368e7908f644e451a444396ce018c5b4855f1cfe133490e830f0ece138c3968645133e2f6a15ac025056a39fc26692ff107a474a15ac55f0dda018c5b4901f04aa44e425b92ea84ab157c3768f351b7505d618b82b502e9) (ReplayFast.packedGroup 6 0x3dc0b48245206a05a4122808d00ce2b3c41981ee848b023403386791912313c1d287ff0332091429781f0848b20cc19081ef078107c618180fd01ee00b462783a50ffe139c2b689310a9e0a9c43188c70cf2239c64483350ae2406c14f85db000e28ec24a8ff2833303dc62782a7074a1ffc273802d03d203f44738c8906061f0c655836124360cd42978f97033215c40f8408d8cf203dc01681e901fa322462783a5060609143ff84e7054e02343e18cab06c214bc3f38f9718ea1762046c169011a289c54f829f0c962aa214fc0f7189e0a9c1d287ff09ce00b407e827b07b1023607b8c4f054e0e943ff84e7005a03f4644830306c6292472b82f32036217c046827a848b03dc016816901fa239c1d2830314ae053c5998245159e1c145a68b57042a083460c86ad12621d747928ee311861d247f9424582d240d407b414f8c960912033c8330a7e0a7c33c82c302d2295c27b80a501ee00b40f480fd189e0e943ff84e7054e019c59986171de2053c5af8f970f1a084c3e682fd159d0b0e27b80f7005a07a40b480fd189e0e943ff84e7054e019c161856f05e6289c55480dd0c2e3e5c42f821304f50bce07b8c4f054e0e943ff84e7005a05a407e8c8906060d8c72b87e7203626b480c8bc5078e016c77883c50ada3ea451587051e410b0e07b8c4f054e0e943ff84e7005a03f4644830318520d8c5248e570fce28ec58b8ef12031019e0338e6d00350a7e29f88330f8e1e2c00d4245a06a2b3a0f8c5db203507be17e8dfb080a075c6e0824500b20bca0ccc16911ce0c0c498805b0e524aaa0a4c8330d0103de6448303074a0ce462787ff03021814273819901c600ac6f5816901fa239c00d871f03de15c406281f101ee0d8c1af8b4d16462b3c3af8863118e010c7f9800f029217547c38eb08293227c42d4043908a224459186050292176c0aa8b330336080c7b89329008604847b741f1989e0e943ff84e704a203f4473830310e621e444588450ebe0a7c7508b5107020f1c2ed815483df322418183a50672313c3ff818109ce00ac6f5816901fa24c40f7836301ca295c7f38b4c83df0c0c4988c4f00361c7c64483a506721ffc0c084e7033200ac6f581e904a205a407e88e7064207bc5a68a4716a23e5c1b0829f1d420f044758381168e030435c86b71082210c4488879118e07c482680f683df313c1d287ff0302139c01580fd11ce0c0c3af8bdd108a218c4488879118e14547f9861103dd06666448303074a0ce40158deb03d205a407e88e7189e2d9452987ff06c6139c0c0801b16961bd438f884510c6216c43c88c70a2a15c4075819883d305a407e88e71912313c1d283030ffe1d0c3ad84e70ea612642b786bd0c2e07a46f58339005621144318879118e14541b18b4c83d31af44738c4f074a09443d987430eb61ffc27380fd0c2e00b443188c70586176c4558753060624c40f4841116a11af624c856f189e0e9412887ff09ce1d6c07e8c8906421bcc35e802d0e4a093c1b080090a5e1cd633c901a8e4b1bcc35e8c4f0ea60e943ff875b0e86239c39a46f382d2297224ccc4f01fa05a43928a1304a21ecc59188ad117e222c8418b6d09320e943ff88e719120c0c20886f3067215c407581ef126207c41be47258932313c12887b30ea61d6c1d287430ffe239c35e8725164e104439ac6f302ee313416181e72082230a379c02d189e1d4c1d287ff09ce1d6c3a180fd11ce0c0c42288630ada224445588c71262086416180cf0de51c9635e802d189e1d4c1d287ff09ce1d6c3a180fd11ce32241819083115a218c44588bf11560b0c0f7833506c2086400586f383ce46da0f7cc4f21060e943ff88e7060615c4075893102aa069c0f746bd989e0e9412887b30ffe1814273875b0e8603f44738c8906060c846f5833906c20d8c015818107822114431885f112221e446385150ae203ac49881ef078607c452f9187166e080c0ad8e1f20d22d6a0f8c3c5078e07c43d341efa556486c0f781f08933313c1d2816904a21ecc3ff84e70eb61d0c07e88e719120c0c2ea904d0c2e250459389f714762114431885f10f2231c208827b1bd60ce41b1851484f7313c1d287ff0c2e139c07e88e70606126413d434d8e4a4aaa161c3a506060df462682c30e4909ee2b6893084a3094441589fd069a2984128882b2155037607e8c4f074a1ffc30b827b01b91256627856f0ea20e943a487ff0c0a139c33c80fd19120c0c5fe8be7066a14bc80d80e301ba3c6c2c688a90b8609ec0038a270de6086213dc4e701fa239c1d2830304f61264498434d803609444138789069909ee35e87510929095652b8a131709053e0b48a1314ae03f447392ab243609ec0a6814e84a309540318c4f04a112564738f1b0e52125224cc5db1e4a079c62644959dc60e0212ac06304aa09e6964801a84ab313c1d2875304a906667d1893082d31254627801b0932208c4738169074a1ffc302827903321d4c128cb3904a22caa37ac75f0eb62d2a2b6c2a722fa07a213cc8211bce1e2440c83c3255609e4609901e82d312640b48c4f074a15b459b904d164d15b624c8c4f10461eea24cc063092b05a45a8834f24810e2e2b6892084ab2cfc6088b3083332cfc1288b3082d306644ef8168833305a464483a5033209544178b39071637ac24a8e01158912561af90088717))) (q (q (ReplayFast.packedGroup 6 0x2b40228a93152e1f9c4d688b904c608b453c905f14d605a453741f1952e011454987e51536011454981f114d60a6c1b2858314c50a6e0f88a6b135a22e454d80b1015a098c1168cfa83e326b445c81f1151e2a6c0228a93016202b41b0816904c629bc11683e1062e0d744148e4912bd09ee0918c14848b17145e74045952e1d3c41781a1015e011453589e514e623d463d8a6314ee23140788a7b19f234548244219803a006a022c82f03420c3c3f989b90e1a08641eb8f4518f6011453f8a77118a02e453d80718aa201c210cc30f049e425c61f856318f60fa20d0c1a100362a5a0d0ca970342091454980ad01661f944d689971232086422c848f08e229ca10cc6c1184a1bdc10c8a8e84a329fc3f289af12ba37f405c86450c0a182c30d8a7b14ee157c7534245810e0214041806100ba017c67e8a8f0ea638ea101c8690371079e3f38c091f250686101805f00c2020c042808700ba38ec54b81a103ce091454941e786ca0d845318a6b061e385454b8a7f0fca26bc4ae8dfd01721914302860b0c3629ec53b8df1138d068654b820300be01840418085010e017471d824f015a02cc1288a9306ca0d845318a6b03ce17342e187e514e629dc4d6843d0341079e1878e1503be1b043a98a8f0e0620cc3e28df5177e439400c84d903ce4a82128c05f00c2020c042808700ba38ec122c7010e79080e1018a930e022a3c0f8c05f00c2020c042808700ba07c471d42198ece2212101c05f00c2020c042808700ba38ec3f389ad1172080c7c9421182464602101c6d30fd626b448c89bb0e062a3c0f8c753152d07be36086ff23020d620f3c6c10dde092412580471c6a00620cccb6f24ce16020bbc591085a12ea0b4c00705c905560038ce082a30c4c050414f8d823db20a4c4fd0d0904260eb869901ef1e3491f40dd8102442463b408f8abe3e042fd8313098a0282021c34f2485001e644816904a2010c5b6800715a61f0c5a8400b8b861362003c10901ba093c128804301ee00b407e88e7189e0e941818b4518221ffc15384e7108a15b44488931011e001c00581e71785042612881e900862da417e80dd02d22db407b80fd11ce0c0c419814906c62ae475f8dfb0786144c955921b0c96079c14d8b3702a204220a4c25100862d441288043074a03dc0b481e916d2322418183350292030441982fd01ba03f410a820d0212053c55c8d051d7d053e18180fd02d2094407b804303d22da406e820d19120e9419a81490182085408482071b820bf4092838e829332241d2830301ba09440f4804316d205a407b80fd11ce0df462683c303ce0a6c75f8ab906e204246e083c31d7e0bf4103838e8213297c016864b0e0a2cdc5a88b5b18323f1206ec25103d2010c5b4816916da239c6448c4f074a0c0c3ff86db02ee14bc5a2837d06c60f0c75f8ab8811f313c1d287ff01ee239c955921b03ce176c003408d8ee21be2033c53f21c9010e0b481e9000a295c02180f7005a03f44738c4f074a1ffc15384e700ce023495581e7011e093c1098f970e5203dc0168c4f074a1ffc27382a701fa216c12883030642037449880091e7e1cd2047cc4f074a1ffc27380f7054e00b407e885f02d2295c181856d04f6001c498408d81ee00b462783a50ffe139c15380fd00860014033884511c621e40b4812519120c0c02d856d06d20cd449885710869019e0b481e916ca239c1d2830306420dac0b7862102ee2d041be883303be0f0c1db40058086239c6448c4f074a0c0c19087ff0c0a019c0028621210605dc297819906fa0f041e182fd0292274458c4005989e0e943ff84e701ee0a9c01680fd11ce0c0c422885f10c6224445488c7011a0194127856d1262001414f80070016079c1bd8381078e0552003c0f7189e0a9c1d287ff09ce03f40168863118e217c45488451122239c18182190e923fcc0678155011e069c1a64005800a02240038a43043230443a48108811b03dc0168c4f074a1ffc27382a701fa2114448885b00ce010c4738303064219e441981df033215b40f889310782319c1e192ab2436079c06785db203605540448f3e80cf010c0f48a5308220a7c598806720ba2cfa033c1e90822294c14f8b3106d609441908bcd189e0e943ff8605008619e42c3855f14c2080c0ad811b0421010e07b802d03d205a407e88e71912313c1d2830300862d945298ab308221ffc14f83631492395c1b882a709ce211442f901b011a22444548d1f0e9208644d281e718360e0472c81548087313c1d2806700860194127814f03de3044521829e83df313c1d287ff148215bc032824f09ce03dc153802d01fa239c644830315522ca41b18e5706e2347c422885f011a269444888a90e92306c10c8e591245053e2ea8043189e0e9403387ff01ee308400d871f029e47a436981ef0c3630e455541ef99120e94553836306e202320a7c55f189e05a403383a50ffe181400d820300ca192c17e80f7040e056c138823b02420842046cc4f074a1ffc27380f7054e00b40f480fd11ce322418183631cae2114431901b1f2e22444638d1f041a3fcc4d2815518363962021cc4f02d2019c1d287ff09ce181407b82a7005a081c12880fd11ce0c0c7588b41029e411472e8863118e0234567856d05fa24c4138823b169a47fc106874904063fcc05e8042811b0c84127800880cf) (ReplayFast.packedGroup 6 0x17ac6f181ba8083151c87286bf007f197c3318018807b077c77f403b8076291c52d809d14ae021c52580490ea6053c529403b811e294c51b80ad148620cc01e8087149615742d5803b03ae198c35180610b4636c48848639023206fc23b82fb0806114486d914714d2163a01dca37015a290c01f803b003100fe01e855d010e292c32f8a328077021c5258a5b146e02b4521818d0e0a28ac3c9803d0b56157496185230a8a00ec346858920fe237c760403b807a157404e8a57148e00fc01d804101721f9c4d688b912320984369848a815b291c04e8a57007a1f9401d8041135a24642478523091a10b445c803f03ce02b40588a2b0da6457407e8a271eb228ba0f3ca5b010e292c3c38749149d02b604e8a57007e00ec3e387cb05c20fcc17e8a2b04c60d840568a2e81fb027452b8361013a295c01f803b17e100f65238a3b013a295c01e8a2b010e292c3f289ad123203f451b818788e21c2c5c9843f1a920b2207ec03b00823eb201ec0fd14be027452b8087149600f41b28361144e28bc08d8c5d0b0a29e42b18a3f014e11e412483c311f2290c044cca9188100f604e8a570fce26b445c803d1d6e28ba01ec005007600fc4d688b904c2081c13182a1135e31f44d38c4f1476027452b80871496022401e89d314b6061c51f8c5d144e04d409b80ef01c60d2c1cf914718aa134c30d88450a59061e1878a3b1756413207ec0871d5e292a058c09d14ae021c52587050e1603f4529409d810e292c0588c5b013a289c0438a4b01623dcc51b8a471456061c2da85af148628ec03c8a2f19fa294c3a08a4f14fa0bbc2b58a3e830f02c43fa40b781e2282204ec0870b3e292a043c0870d5a291a043c09d016e3ea44ba897d190221440c381e71456021c75b835f128e289a0f3cfa9148e25ec48d809d016e391c51b809d016e00ec02081e6830f3ea4523897b1236027405b803b0082061c7238a3703cf312c7d68a3a830f02745178fa9148e25d464080b70dae1fd40978c4b0b72081c51d8be1146d04be47a8c4b14c904466768fc7022503f63f28c0b173102fe291848e815b0d9405640b986ca334c51340b7813a02c6047882f14a502b62b18a26813b295c01f80410472291a043c08714a6023e523875314b5021e52386ad0e1a1c3c51b8a2b1d6e0d7c1098be1105e3f42042c293051605840ab84c30101020e6ce83a5137a235c74f40458c463b1a002ca97008a299c0028a9319fe17dc54740738a7e0062030c6371145017e41384191c1e1e54146405d813a0202002c0b114d6023c0028317016d001604787eb00e62a6c0568a7f016229ac4d38005079629bc0038a96800b269c02f806101060214043805d1c7602c45358a970ea600144198a8e800b017c0308083010a021c02e8e3b008a299c3a98005151e29bc17e83ff080a44b40eb854501ee006a039c0ad14fe011453380b114d6023c41580730cca257c05bca6f152e02ce0038c32815b02b454b40af8a3637ea056c0b114d6023c05680af0166298c68f89a7135e03f463e8a6f026e0f2c77340b3811e02bc05987e9135e257434480b911da186c53b40b1808a299c0568087010a020c030805d0166017c18780bf016e29fc07d8a7303ce26b448c8491085a38ec0588a77025e3e140828591073e18140c38a96817f2a0c5318321011e02b404180af00ba07c453980b10fd626bc63e8139026e03e405f8875022107c6531808f015a02bc23e87eb134e26b44d78c81178a31f409c8137017e020c042805f010e0174030804514ce043c64f8f210642287c4ed811117d221f4440822d114e309c4878cb308c2003c20582170da9079e04787e8834311b46e985a1043e368a058c08f015a02cc21e84d10fd5023e54b808f14d60d8c53180b114fe06844768a7720be186c53783a5030d06860588fa0830f02bc0598b7f0ffd023e0228a6701622a5c53f8087010a020c03080af00ba02cc02f81870c0a182c30d8a7b14ee38ec3f289af0e92257454586890c8a023a0c3c0b114fe35d405c40b18342298c1b18a6b03ce061c54780b101661ee466c8994830f079c0228a67106629c454d8a97030e1f94074c833134a306c40388050786319c0eb878d01d1061e419804514ce29c454d82fd03ce1f944d28c1b100e0f0c0c38d2283cf011453381e7151e1d9c6ef8a73061e021c042808300c2017402f87e5135a24644dd842d1c7610f453b855d0b56339405041e7808a299c187876703e22a6c42681e683e320ac1eb807319ad06860228a6703be068454787e5135a265c48c88850ece079c54d882b07ae0bc466b41e78ece011453380ad01661dac3b68a8b150e090c36086ff195a11643858fae834302dc53587e3008a299c04380850106018402e805f05fa20cc75f8df90e660f0c1e58dfb073e2a6c537851306061c1432587e51c763c8453d89a7134a1ab44738c1b1daa0df42ee8808825f26c410f816a816f01141ed8a6680cf056c2248526808b0114549812f06ca298c1b08a6b03e2020c042805f010e017403081a11e42093c53c811b0ac6161411680b707862a5c3f289ad134a2f1460d8d3d1012201c54586450eda094454785b700cd04be14d8a63016202b40228a93152e1f9c4d688b904c608b44d78c7d03ce081c057829f14de05a4535830f06b2043c350812e853f0c5c895429b8162)) (q (ReplayFast.packedGroup 6 0x2adc2b480f105cd06560588ad1003a027c0af8017164a1dac2a883a1169e2dbc6af8b5924ce0dbc0ca84d5040e087c4ba89c9015a368c65a8a4108b216d486889ed03b106561878cd51a76065406a828720d6350a1b7c01d013e1dac5898017169e0f6c24280b48163005c5a7824f177e02c41039073061e07045328b97025d070667e91e281632d3c589809f16c2005c3b580b112de30b40e0821d964a290470541c18b6a1fd44168dc8813f3d1400b801d013e0dbc1fc409f871223142ca86ed04861c244cd86c10dfa17b410e809f03820e2c1ad436f802e231467e8b67169e0bbc85340b596ce2c9452080b507c50b9e00b8b25169e2d6446286ad0ed615447b4401798f6005a0bacc8b02e909f624a86d482eb0944726401782ea16bc7cf81751892005c23b91830de2056c1aa4017803a12740ba84f9189216bc55b805704fa2c4c7a28c690aba2d3c6d885a503820b4c05d81210d860b9c33b801708550b9e3618ad1009a4a84747822d085a22ec3f942d387a60afc6fd879b0f5909f650084aa83e7110436a417593be00745b7827d1446171424e81f300ae05d45a78b6716b206b45a18a55139635ac65a8cb108b208b45f98db10fea0a7c091922d0cee0c3c2888e1b1c26394495f8dc484fb07cc568801d02ea2d645b3849d156e2dbc7a28b4318d2153413e41f3849e00740ba876b169e2d9c5ac81ad16de285c89c8b131e8a2d0c634854d14aa3bf44e589cd0c1a182417341758b2e288c2e28c73003a05d493d84431b9105d63f18175003a2dbc2cb8a2316ce2d6424e8b610b8a157c3fb81f3002e2834169858901b242ec88d86331d3a0ef490a836f05620f4c1fe41759b9200742cb8a232272268c224862d0b82157c75d817524f5165e23e849d0b5e39f4009cc49002e16bc80f801317ad12763898597003a240c38781ad16ce2d642e48b4f16de1cac3ef8f1d16ea191422c849d10091cae2e48e150aba3c745ba851b1c511c4e4ef85c913723b8400e905f245a0c3c0828f8513c2343c70d43e3968629041f18d6e84fb1e9c395827d1df91c1e4ba8580812f1c1c3868713104a025a38bc1f50499007600e88210ff61e543cb81130e2d204e20d80d08ff700744108d5c803b00748f147f395a22ba4839835f04c11bb64a186ec8fdb062c0dc461581d603cc30a47e3952a2312254cf4d09521db444647db88e638c23ecc9a908e219b44d940118faa0c1418386d500224c823e2c3610f8916363ed858c8fa31c442a184ae895b0ba40df88ce88df11bc29e84ac8f8b084c61847c38eba2caa3e0c0410f772efc5c447b18ed61f9459947af8f5e2caa05bc35f016d0ace91f853f0a8a0acc00c42cf80fe0bec14582cf24c1080e63283cb040646523b5c7a716522cd459585b50ed61fd23d7c74916691e9e1868b171a4e31ec598477d8e922caa3a8c773051916661288598861b19e42b78b350efa2aa45208b2b0ea22b0c45089e519fa2c14596843d00f22b6c5328207181a25bc5db8c2d137e15fc18687fe8efb2cac2de87f50ea620bc598476b905a21b23a8cb350bee21ba3a7c3111fe10bb617682628e7b25e45ff8a8c8e6b3eac4d48bfb0e061e4463047338e06151c3e3472f97ca2434131472b9e5a244c48c8c1b12b62a4452a42e79ad6265c658902505ce411a394ce810ce91c960ad812120d91bd6322913a8d331a6425c46f38cee3012173c2bb05cd19ce33989f48ddf15746d446bf843e335235ec37f0b191a86360879b0e7d035e36180d68d33247c146469190ee06ea346d1230b451a062d58b428ccb087c64a42d386220f2c1d98d3b20de0d54169889c86df157c77c836f227511ae3ee846b1d21192e5b68b51237a2d6a12ac35906ae08b412a433185260cc2024c959009118f626187368c7338cc58e42558786095230ac29b02f117ce3ae817884ab425484c4005800a09522eec0051f2d00ee01d80050d211506002803b0a81176e01d80051ddd176601d80051b7d174601d80050ba1049e01d8005024d171e002803b1b2516de01d80050b8d16660028bb28b0f001431e44dd807613722c1c03b000a2e3217fc03b000a0bfa2b6c03b000a3eda210c0050841076e00281da8ad7001445642e7800a0b9a297c0051e55083e002820e8a5b00ec2f94515800a00ec3974513807600142cc44fd800a3fd226cc03b1a11134601d8d168977001401d887084d7001401d826a894b001401d8d12893300ec0028ee2892b00ec7d1448f8076001480a448b800a00ec30a443f800a449220cc03b000a432a1f9c00500763fba1f4c03b000a3b421ecc03b1e490ede01d8d10871f00ec0028a44826300140984379807600141bc438180763b2a1bec03b1e7d0dee0028f54869f001401d8f88869b001401d8ef0866b001480d42f38076001480342e5807636aa164c03b0e55004601d8010858700ec41d42a1807620fa14dc03b106d0a3601d80051705098e01d800510d50946002803b10cd08e601d8005108d07c601d800510c1025601d80050129079e0028844837f0014431406d800a01b20ddc00510bd06360028b9a82f3001442d40fd800a00ec3be40b18e9202c205ccc8102f202c65a78b2502be0e8436a40ad966a2d3c5928551074225b204ed1091f0d025e3f987f50b721c62047c711094901062dd8040810f025c11240498076) (ReplayFast.packedGroup 6 0x2ca43f289a7190230840d88367087a2c143668437189e1d7400d875f134a2dc45988aa913f62bc436d81790a5a078c0a7869283630e7c0d843bf9552041408a926303ea29e20d8c61b251d03ee595875316621d743af8b290ed606c458b8b330fca269c6278749165e26bc4ae89a5183626b45e28c21190229041dc89fb0ffe0e7c1b386cd087a2c1407d88eb077e2cb459b8839117a04340ba93250b8d0d9e2bb857f01c613ac2b941b190de06c41dc8b2b0ed62ccc59487e5134e1d74627824f064227ec0928df106ce2bc447186db0ebe079a0d8c3b916560c3c1df8b3707f22bc41d983cb19062e2c0d8818e8857374464143f98ed62ca459989fb0fca269c4d689a5189e1d245e28c1b0db61d7c5978e5911d62cb41f2c6ad117a171a1f1cd8d0e4d0ee656d876b16660d8c554905f07332bc400389a70f61017e02f8b36871705fc27e436f8fda0e52198c1e505d90c6e1fb834a861b1ae415042ef8ed61fa459942e79656018c5a84205863a08120cbc399032e0a5a168c16b0d790b264d7895d021a3de409342af85220062024cc75021a0122155c2fd0f0e13a4050846b02a106d617e83ff187638fc0da8792850f1ab4659813d05d909960a7801a84ab25644de89cb1bc61a0c3ff82c909c210fa11dc30f175d08a627285dc84072fac1ec41d58b660752014c029005a09920f4c3651ec507660ef83b30796100441982aa83ab11c43818d490ace368c2c54195934e07a42458ada825f1e840894117940a368a086c9af12ba269460d8d508217151429f8dfb1a4503fe17e9052816b1b1436180470f4502b60ea8117028900367a2800c813f00bc015857c80eb23ec3b04071857e16a2006c00d104a003447f801a801b003405a80430ade186c5fc85f70e0223143b5864900e2002403a4071816a010c2b7800d17f21c04462876b0c92154438685f7105e186c18780710d0a07146fa809f0e2e425c1e18809139627240568939189e24bc15785770ffe177c31384d70d9a0aa407f409f801a2fe438085f7105e04ba03bc649183623ec40485eb13ba17840d3812680eb15bc49b83890ed615444178203073e413439689b7183623ec40485eb0bbe17840d38505024d00963c3801a801b02d4021856f0c360094190830f00ea23143b58649001a202c71c89371446042c16889dd101201c41e283c71dfa1a1479e8251141e29345a581cb0ebe05e2006c8c50186003473e4075804a02d4021856f1abe167c6e1809f00ee1dac08580751b49027e01280b500861924186807785de006a012c0b50c3615bc0128077137a270449c895d013e167c6e183f9032a010a04fc077136e306c4de8939004a02d4021856f118a1dac1f285510c92027c4bb8e6e80ef0094086809f00ed043605a861b1b86043400d86c11bb2037c49b4077816a010c30d856f0ffe0e7c462876b0aa2192487684891a6e3df449a919511f6362a012c0b5008615bc30d8e39021a07643ff82a9004a15a4462876b0c9201dc5858b0f15ae2a943b6884f1ef901de05a80430ade23143b586490aa2186c03b8a0f16aa29341f28935184224e460d8957026227742f58d2904a101de6b7895912723bf473740258ade010c05a861b0b3e009403b87531612258477e8b4683b3010c2b789c112ba07640128077144615346b741d9938225744de8939021a010c2b78569118a06563b583e510fe19247be8d6f15ad042e30d89cb139e24e44ae8dcb096d03fe5848a031ade177205ac11d13ca047441788f5023a02d456e856f15562c1c4ff87b319fa17dc59c866f118a2cec562876b133a1ab402685511aae25b449a893b040e082c3ae8919192a41440198937019b14b449340b58ade2aac5838321023a03343b588c5071224dc07f83a5193a2ce405a8ac50fa62942066c11d0aa202d65558b070bee3aa204fc00920be24da00ec3a90699005e04f89e5013e005c5928b4f003a2dbc5b385b9016a2d0c4ea8b59118a29542a6810b0ed629044e580c320e625ac0668c0c821738e404f40b59e4e027a058c161072d02b64e4892f139624e4309857902e6178204fc01d002e2d3c589809f0ed602b405886e7016902c60fc80ad8162005c592801d013e1dac2a883a116262d3c5b78ab700b202b45748e9701e215ec49a8be302162d6418d8aff032a0a7a0e0c23b0661042e4cd8319045102b65898017003a027c3b58b4f015a33f47a280b4815b005c592801d013e1dac2a883a1169e2dbc5ac86ad09aa25d408580ad246e06561168cb10bee2d9a056c10b003a027c3b58b6f002e2c945ac8b4f0742154435684d513920c3c10380ad148216d43fb89ed04ce06b4653410b813e005c5ac8b4f0d5a299410380ad1e8a2902058c017164a007404f876b0aa20e845898b4f16de2d840af80b115fe0c5c08581c116b2065474b84d50f7e29944e483b9212607620cac0b10277417c57f410b81622bfc18b819502163e7c4a1914d23da04ec114410b832a02c457f8317003a2d3c5b78b5924ce043408585bd02363c74322825482172c4c5a78b59003a2dbc933819515d2005c592809f0ed615441d08ab700b203c42bd91e3126a24ec3878be3176e42640858e8283b3399c6fb40b181622b4400b8b25003a027c3b5855116de0654574810d060607642cf85bd16ea499c70484590e0d076600b8b250742))))) (q (q (q (ReplayFast.packedGroup 6 0x945828dc11dd62b0a02fc76b166603a456d8025160a370456183610fce2cd40748adb134e001c578876b166603a456d8025160a370456183610a8e20cc04287670b66017c8e1869e804b2cd43b58b33165602143b3867901f6065459b87e71e2226b44d28bc5183607d40128b2c83eb201c0d786ad107222f425d4195810a1e3c3c48b2d165e03ec3b58b330fce1ad407d80850ece1dac59980e915b619e44d389ad134a001c5e28c1b15e2486436e845d00be3c4440381af058e12ea0abcc870d6a22f42408e45016706bc0934085966a006c0748adb166a02cc6938b31165606540be89a7000e2bc44d688b9010a03ec4198c0303ea0a44145853f0a8a055a0facc0303a22cac3b587c70f9a0b8417e8ac30e36084c12e86c1045a1cdc02e8397063e109437f4195810a349c5988b3501f620cc05980e915b6151c6ef8ac3042606544d389ad000e22e43a48af1165e074495a81f508060b8412e822d03a2300c18b919500ba1cdc36392e106b907d66938b311bbe151c41980b303ba075c00c84b30936020412684bf0e6e1f741aa419581d22b6c3b58eeb1665021659a8d27166203a456d80850a8a44b41cc4085873e349c5988b3501f620cc3b58b3301d22b6c33c89fb0f9a0bf456187e718aa05a44d38af1191244b42698b2b04261d7c7bd8d451b4e36042ba833480bb0a441458085003212fc264805c83130a44145819b003212fc264805d2551055e040801902ae46520bec0fb05dd02ce07480b307722cd2059c0e915b61dac5998b3502fa0624598853f0bce02cc578418982fa1dac59983d7166e2cd41e180e913f61ecc6038b2d05de26940ca8c1b15e2201c2f384e30a1a35920bec3d7166e062459882ef166a03a44fd819502f9062691f88a105fa2b0c3b58b3301d22b6c59a8eeb134e001c0bec3cb15e103a66938b31106603a45388b3681d3349c5988b3501f61dac599810b0fce05f417e80e9247d05f659a876b166603ec3f389ad1232269c6108d270cf22cac0be8189160905f604e8b17026a2aa4561876b166627ec21e817d0eba15ec24f834101ce249c4948495031a0a9c6c041e985fa0ffa0d8c75d0319062633c880101f61dac599830f03622cb40c4818f03ea2bc459887e7180e26b44d283c5178a306c0f44189861e452c2d983d31bf600fc0c4846d01aa16820fac10b100206c4596830f0ed62ccc07d8355187e063c691822d024601fc12d81f5165e1ddc8de8b2a83eb1e343f8923f097e0b3400c41e981f61dac5998c070eda0f0c1e3880506aa06ce25d822d058906c6187914b0b66061c0ea8471013a035451e85a5007e0b4c98240d59b46035404c81f716560d543a48dfb1bb62cba0d1c76b166603ec3f48c7513f62ca45208254831f30fc1dd81b9171505f607d876b1666063c0be83d7166d05f61e1804d0ed62ccc07d87e9135e31f44d28c1b135a22e44d388e7189e05f40d18808831f0c3c1aa8c3f045a043c8ae8c7f040e038c2b8869d069505f6026876b166615542a987d701f627ec1e183cb18e2201c57881e30ff23a8413184d905423a8c0f281e8826b1dac59980fb0fd2269460d89ad178a0c3c09a854f0fa629e408d8563045a385465d83c3166e202432285a922da11643708b2c826b1dac59980fb013a2c5c3f489a71842063c0be8135177e02745c48a40831f1dac599809d162e04d45df81b117122ca209ac76b166603ec3f489a7189e06cc09a8d5b031d06ce2a785850b7611b45ba418f8ed62ccc07d809d162e1fa44d38c21026a05f63db8578826b02748a58a40813b0efc04e8b29158604d4582817d040e063c8a38dc501c60d9a0c7c76b166603ec04e8b29158604d4582804d02fa081c5f8818f0fd226b445c8ea309a60aec4fd8b2b054a1d4c256418f8fd226bc63e84cf046105f6026876b166603ec3f489af18fa269460d89ad1232269c627830f13f60d0c64a8cd5242a0e7c57880e309a61ffc63f8139021e19f465d8b371012201476c8515165504d63b58b3301f61fa44d38c4f061e04d41a19215073e05f209ac76b166603ec3f489a7189e04d46e2839f228e05f63ff844d0c0a21ea09ac76b166603ec3f489a518360c3c09a81f519f62cdc1aa83c31bf6202432289f4826b0cfc1bf844902d602740928b2b044a1d241588b2f0d8e04d42338e30826b0c3c6fd83fd031e06cc6cb409d861e3a94561809d1f0a37141a18aa900ae038c103817d245202041bf8b2b056204d41b38b0508921d4c598810b247e129c46c8d2286cf1dac599830f092d04d63b58b33061e03ec2df87e7160a26bc026915d18fa08b48fa813482fb16ac31b820715520c3c3b58b33092e157463b8b04813b2b0c1cf83bd228e44241b38aa9013a038c2d5855d0b12113458284d30b5619e42b780fb0ed62ccc4fd8d55009a26bc63e8139038a0184598875b18aa05f419a4367877a44248a381df020a170c4248593089a2efa10dc30f014218dc085883311461a7c10d83ed01560b460b58c5f05a1086e17e821b07fd03ee07d8b2a83c73c04128856a81f703ec1dc876b1666078c1b28753166220cc0858a71166e2b0c17e80fb10661dac59987e50f9a03a63b380e883c703ec55481e30f8221b20f1caa901f60f6c1dc40fb8ed62ccc07d8ac306ca2aa482f8b2b077203ec3b58b3315860d941df8b171482) (q (ReplayFast.packedGroup 6 0x1f8c6b5801f19361d6419f43998cee029c28887171ca248521c8cdcd1b862d5450c801686cf44e46e685c521da010c1b38389831e146449b4367831e35b449b433f8c1624bc627818f126e1d6c36d81bb18220f642f083731832126219ecc4b105e288a19ac063003d0bbe19e86748477157411d40b58fba02d2170c64d03490b4e69483b6859f16bc2ae8bd4859b233472f42cb89da1cea164c5af1b5d03a60fd80e91c9d063e0c78016840b1b2410242b99a964ab20c7cc65031e006c0cec55d062e39fc7298120831f0b2c15c8389062e0f2c82f82cd031e06746ec8baf05910b3600b800d13ca38da165c01b002d036e21386f101b60d72164ce53058b1b1c39242b9802e00345bb42b1802e0034715424b805600b419d41eb926e2bf20c4c04316d902661878359013241b20bec18d1a5d058611a81eb001e34c207dc3171bb22ebc36286c310a604848b6835c81771f4c36889f8807311b400c4025860e0a8200fcb35003e1df459740238c9e253c402401f966a007c3af8b2a803f008c56d8b350ed6009459980fb01762cb401c87e9134e001c57880fd166e1b046938b310f0e1cdc4d28c1b02fa290400f873903122ca40b08c4f1cba1c7c4fd81bf0bba23dc12583c90949092e0118adb166a1dac59980fb01762cb401c87e9134e001c57886c101fa349c59887870e6e2cdc4d28c1b135a22e40a78ed71586084c15e417d81762cb40118adb166a1dac59980fb0fd2269c0038af11a4e2cc43c38c4f0d821ffc1cf805d8e6e1ce4149805d232905863e18b3481fb0f448b84085934e26946278c1b01fa201201cc2c5033619140128b3501f6008c56d8b2913f62cac0be89a7135a269462780071172306c01c821304962cdc3ae8085057a1d7c72e81bf20f100e60118adb166a05f44d3800715e22cac05d8b2d158600e41588b368073008c56d8b35004a05f44d3800715e2269460d8c4f16560b140e1819b014a191405d8b2d165227ec3ae875f1cba201415c81790ece1dcc01c8b3105fa1c142748475225a0582162c645004a092c59b867709ee2cac15cc0bb0ed6009459a80fb1666008c56d8b2913f605f40428f11134e0b2c627875f0eba39740df89910e921d4c3c142b1983a21b2145c6c1048636e46fd8e1f06b6056c0919181232d05860e8831f072e0e540b0829108fd08c636f86e30d6e118205dc0bb166907de35689a719022f8410989ad12323224610843d03ee013c1b18e9b1a5a176a0fbc6ad134e32045f0820d042a26b448c8c21087a124424684e108b609ac30a861d0bb615ea09bc43d0d5a1f942988ce3134e26b41098215041a24642a084910b6e0dec87d40bb80462b6c1cc876b004a03ec599802315b62ca44fd8d8d01762cdc0be89a7135a26944d78c4f178a306c63e895d1cba2774595875d0ebe171c0c6864f20c624a440483c303560c5c344853520be2aa409b84831bae38620f7c2c7024d06f62f582c883471dbc28940d5855223bc4938981075e01a40bf817b01aa1d8a0cfc3b306220d1209ac6c70e6d03562bf843d0291027602e873680472cd401180d5166204d404e824303dd04d6011819f166e0354598802516521dac5998b3501f61f9c4d28c1b1442269c62787af165e27ec58b8a41021a078c0fb8af081ab008c0cf8b37061e2cd43d78b2f064200943b588eb013a04d40d18645029e06f406a85d304621682125cb3501771ebc1f14023966a05f44d7895d134e313c3d78b2f004a2ca44fd81bd00462cdc39383d71976158c0c7812315522bc43cf86db0eb625cc3228113057208fc26e809d1481008e5968b3500460f0c1e580bb15e1008e59a817d134a306c5968025165227744d68bc5134e313c4fd818f15e21b6c72c8023165504464148110846311e423b8249049645cc86d8d96837b33ec59b90971bf60f0c18783590f62269460d88070ece06f45978481165a11e415f41bd99f62cdc84b83c3053e2bc46fd830f233606f45968b35017702ec59541ef99f62cdc01290971bf60f0c187919b0f661ec44d28c1b1d72201c4048b2f095206f623c81ee83173b4c5d88291022500e6597848f1009007e01c83d7003d02ee3b58b33004a2ca44fd80fb010a1f9c327864d134e26b44d28c4f178a306c36d8022803f2cac59a801f0072207c3c4886c80732cac05d8b2d166a2cdc01c8adb0aba3a0201cc76b166603ec3f389a51836009459489dd135a2f144d38c4f13f61d7c0038e5d15e2171c3278d4a80471d7c2e3401f804607441c881bd0316007a011c03901760094011812f0403147c2f7867680472bc43b386450d92008c3c68789166e20142ae89c9166a001c9468ada80731b2474986c90e7207ec100828f01762cb46b380388177067c3b58b33166e02ec1e18b3501f61fa44d28c1b100e1d9c8c18a98833f1e9459a83d722e245e40cf41f79ab60c3c3608ccd1b4609241498db90bd1009e1168026822f045c66941f58e9a1d2c0bc4195862e17a4074c7ed073902163b58c6b1665009601288a080bf0b740e1851f0031009602f8605166a00945828dc101d22b6c0ca89a71912001c578808503ea44241da82cf003502163b58b3301d22b6c0128b051b822b0c1b08547010a1d9c46a85cd0db219147888b3683eb2c5c3b58b3315860d845548d1d0fae35c41098b2a832b1dac59980e915b6) (ReplayFast.packedGroup 6 0x1b4c69242c586be080206dc61d10b9030e1b392c5003d00d60618111095600d406d411381ce0c7201ac3e722d2028c05391e30f424b6c67d82c50069036e08884ab23c6044c4b98cbb02461e7a061c0db01860f5c62b91e28187036c061428f876e2ada06dc4ab061e1b043cc8739097a433c1f38ec1051e036c5d744bd8f32044c4b944ad8c8a12b225dc531188e175c34544b796f60e62256c6110aa21d1a255d0e902222b92254c32106c60de40038ab6894b1b141248d78834316cc01f81a100310b6653c82d90ac5045e01f811680070c1400141b58e0a06d224ec7d51d55126e2a88d0c812f3a5404b44978fba1e8a1c4c65f071112462ea863e891f175433b448d8baa1902010c5d5004105b62ea816c803f180400f44858bfa007a0b3c167003d05760ae801e8907131c00f447f8c66007a237c635003d05960b2801e88d7130400f44678cda007a22ec65d003d110e32c801e887f195c00f44298c62007a213c62f003d1096316801e8843132c00f44038cd2007a1fec4bd003d0fe6266801e87eb131400f43efa4be007a1f6c565003d092e2af801e841f092c21040298052083a1f1c00f0a110f8640782608007000c2c343c18eba1452155c711055508762ea821c803b0e9c00e43bf8fb23c2a041c30301050ef62b0867a87730fbc1fa43b7991a09821dacbd304c103762df80dc875f0d9467b439d8056185212bc71104ad0c76017856c863300fc65e4159863205620e0c31d03810e6636387da87231c0c23741e18b5a07821c4c55d1465058e3888162870f1b0451843798a5607aa1b7c3c105750cfe3c9833e80bf046c5028da300bd0d9e2fd801e86a317fc00f405f848645341ad87dd02b611dc8cb805f0b510b76301801e85ab046c5028da319a63b9401f823f235e29d416a82dd0fba056c212873e867f1c1465687dd1bc90cf62d4850f19e211ea17ccb6704c235845ac42ef85ea1f2a006c00d0c950016006800485bf00341c342d7801a477a167c00d25210b360068d3e80b7003402d42c9801a300215dc00d159d0ad60068b40856300345094297801a2d7a13dc00d16c909b6006883484c300345b54245801a2c4211ec00d0ba508660068b22840700345734201801a2ad20fcc00d16ad06e60068714834b00345a64195801a1c720c7c00d0e3505c67b783d305f105660918cc882a72ba43058adc81d316c40818eb281bf054c2f140b1843e0bba031c0b100c6030e41491e280c7028c05383e1062e018c6cc911505ae0652058c31700c60f8406180b101d22a0206cc00d23fd02c611e80b106dd030e18b83e106ad02c611e829700f606e2054c31f0161027600687ee812f027439c40438472264a00bc29107ba0b7a009c5770af203bc2b6400d802e004c00680c32611003600680a90b5e3e7c27c40138186025c23e86d70026093c38c8c490151004e00680a913be025c23e80130b5e1fdc2ae8043020a19ac1648bbf04da451c374404381861222009c0a902b2025c05489df01be2b140618acd0a62279c00987d30dae010c06c876d100a06944e589cd139e35ac4cb895d0dbe1ee4812801705760de206fc0130a9e005c00680a900360c3c05087290591004e05481590dae030c054809708fa312438c800d01521b5c09280430186277c00b80d90642025c23e818f126e0964009801f0c163bf45078b4b0d5a09540d288fd1ad60c2418580df12ae272469485eb0b060a1a06fc18f126e313c49790ef0ffd03663228043018602a44ef818f189203642a640c398f602a605481f9056102a605480971e8a0034190818f126e27dc58c8aa7018620bc7008cfd002e18e458d8ac1118a2c744ce801f01be010c4d581a504aa35ac3ae875f263a05c44db89c1183625744048a8d069905c60c789370db614540c68809051a273c4ae8d2881bf086400b40c39c56005a006c0c3193a05c406f8017001a080441280c307ae1a6c00b8a6102e333f406140df802e0864061818f126e3d1444480088187030c0c78063118a037c06c8ef9012e11f462583890026046c7b740df8186312446240c3802e086405480df15b2005c0b880c28403063c91c4171831e24dc00389570cf2025c23e8043194617dc03240df8186007c04b818f126e16bc0ac80430c9226e400b860b01be2b842948b5481bf030c2d789b90cf2056404b847d02e22f5c216827b0de613dc021801f0186005c3058649012e063c49b90ed0912037c5e880071dfa26f44ab8a0f169625ac5468f0d0d5a1b5410a834c82e316bc00b89b90cf2025c23e811b1b0a3c7c1678e77040210a485140c38152030c58c85af13720962061c0a9018616d441880a913be080c5ef81708407388c00b417181522a9c0c78937002e2b6400388b50606007c04b8b2113da18e458d8ac10b96145c026835f11a60984468822f200a080c16640c393be2c7204bc171012e2c0c054c00d002d025e054809720f502a60b882450186063c49b82b50152002215ac70d0561030e12289e5018509162fb82b082e30cf46e685c5048a010c6e1913906ce277c1a8825900ae0e4419f9097187e05c41168123264e44ec37a91f3056a0e6219fc30f22720d4402b85c50fea37ec1f789f508da14441a28bf31ca2384c95f4171802e1d4c501876d227205c484b8c3f045a048c993913b0c8a20148f889cb1392))) (q (q (ReplayFast.packedGroup 6 0x26b448c89a7184210f44f58679157600dc10592f506820bfc493843f07da094483184fe819302dc02080c888cb11943f240c98b66114c06482058a9e15442ba829508d20812064caeb08a6032441982fd1bbe17dc3c640c995421ef457482eb0fca26b45e28ae1134a306c45e89af18fa2b7c3ae85b313d6172455d8d9f0ebe05e42e389090336418c2cf84530f1a186408980c9063918666db8611026a0fb414a82059e6a048205bc0b7040a017c3dd45bd8ebe1d741ce427d84263bac4d38c81189e32246f6875f21061d746818179063a09f22cbcc89184232045a78b131bda15b6568907314122f847c88fdf1e62139c154839c89f710fc1f68cd288cb17644d34295887e0fb42d142478b7a1faa102cda10e063e6c3c98246816f02dc10c820108ca053c1228203034a09844758205057607ac1af829506060e943e98d6888cb02dc06c422b887e15b205bc465016e2c6c5538b251a3e269c3a48007163e081457740b783aa13ec47585c90fd6269c10280b715ea001c5a740b7990202dc0039271157a2a8c5768cdf052908163c386c111d6482487a8da30456092410240b7956e2c4c05b8ad089f7075419480fb803603ea24ec49d02f103ee50b8b61156e0e841b180f10fd6165c4d38aff184215ec24d854f087e03ea232c1d50dae19e43d98ae915be2b645508ad7087a1f944d689190eba114c47586c10f0e2aec01b92f50682116427d892718c63b0454c890911f2119420481208c071e1c271449d8fd2269c6448c2101e228541be857b093a180a30ac83305fa17dc19f460985fa1c14683460396fa367c18283070639165e35787eb134e32246f685971da910ee2f3801903ae100219bc2130d5e3204644874d0daa37ac19b843b07461a4421a460197520c720facd3903e917fe326877b1e2117f67a9852e83ef07dc1c088568bf716d43f245ed8bda2b8a2fbc1d707aa101227ac05f09e916ee35d85bb005d12be2df84ae8beb0fb47d245f19fba0bb22f7cdfb06ad175e16c871714f100b66d1802d0b7705644a84119940a046c6d18f6f0fca390c4d683e71e3e16ea01cc11b0bde04647b780388b77046c5e289191e3a16a42dd84590bad17be50285bb1b462dd22f6c363156117a6553836315b11786322864907da16822ebccb7170e2c722eac0e30f55174e1068d828b9f0fb41f3816489e3154430384f08b9b18142424165880e12140b280188b9739dc1b340d78496035a2e4cf5f06dd171620e8acc806f2a8455d803715ad17065bb8ac08b7b15ac4d345b9881200122dbcc210b162fd40fa430d98320c34498403b8c0e1d5c01d40bb873a02ec19b40db81b6044a2dac607018f19242a889a7134a26bc0868c21125e306c20c895d018e15dc2ef85eb112e103434c45af8d5a1fa44d28c1b134e27746f682eb07020a322cfc3e30416338a063c619018d07d60fa874d18421abc6f6859e8b4b0fb42be82d907cd167e1be8931060e0c742bd832d23cd16762aa8553135a2f144d38c8102f20e3c484837d17c20f8a2beca79023608b42f885a8805f11c454c86ba805b1b046d18249153215f437c859d193e0652015c02f005600b483a89ea8b2f1d2c3a68ef306fa05e2250c307063a128436a45958426154435787eb21ba269c1828307190230843a686d50b160c722c8caaf02c7058c08b458b8aa2184c690458782ca117424243dd862e3c1c1ee81168a03194428085de83df06bc0f7457587da10fc2d042118aea08443ce803e8afb11c463142118aea084463c45758d8211c454c8ec11b4600fc51e45718d822e4a0f6c1ed046915b61f68a3c8ad73204610893109422f822b4c0250665159622e80188ac315447ab404380861e0a0b0c1611a79009618280248abf4b2406c449986060f6424c88c30c8e06ea054c79f0b4211a4054454d841a36022a0cbfb135211c47cd919302462a64695848f0242015c64740d787f2035a29ac17d0d1114ae890876481f737643628dd901f61b0c1ee83df024245cc2d445298d8e18f2291c3f5003e13e627c81650f19112e2ae85ab0cc2112a28fc43f0496146664c83668a2b23cc35044d589061352289c2d10101112e2d190b90b4105b62ae807d061e1afc2c8844b024204a4070901d02d90b36116884b059901860ef85c300c11446356876f181d11263248f1086ef1f5c1bb85e0815f3c7c4e880af1b09035e22480d68a1f079c4a6440788420d9a138c4270992451c17d8109080d09be13782710e220162189c3131f1a0dfa286c7dd0d921b1c2e745098766133c43285e70032059463744f9826a3a540b344ed9dae359209ac3f90269074e3628dc68233074c08c44eb8ea609ea271c8650d823a5439b842107f20fd42f38019225a02a226cc7750ea1133e360879b099d046608c85bb1ce9135e21084d588860d9a024c9a518361924305804889a70fd41b344cf88421cda1b0c32106c20dba0a6c2a1125501d6309814d00ea15da1abd30510220d5a266c0190f263b02265c5f50a5901ee03f807b0919132621384290101131e927848485b70bd416d87cc898b14fc22186a488cf048c6cb42ef8c8a119c1f386830f26148c17744c180c607aa25ec64904a90c563eb8649062a201203ac07512690ede82f820086f7235c1bd818d076e3494106838087cf119c2018018876f03cc49c88d70afa) (ReplayFast.packedGroup 6 0x36417e85f71e6a1e3421f923f026a048419e40eb83f21ab413082b10cf21ecc0c480eb0452097c106826b042a0f8a135c3ad0c4a24f212fcc1f17c108a63d98679056209840c480eb0aa210fc2a780f119a60802075c6ad0ad6047c11488d11ed224544ba862312ce1d7c0758edf17c208340b1420f8d5a0864134825f03124b2410742698fae0c941938c2a84bf1ab410c87d70ad625d476f8915060607ac3d9825f04d230ac15d80d9040e0f2c75f807284bf0c1c18287d70d5a086413082b10cf203cc1968e050c461d7c0b14053806e157c029420f86061302029c0b7006e07e410c8203034a0624029826b041e153c2a885b3027e15d414a846908da048400c83d30835083e130875f041d08be1e581ea841f098410c86ad11a224d40228967126225d445a847d04061ecc11785790c0a00f4100835f041d08be35682b101e603c4075832f031a1b5442b88cb11c20c740288369263a08bc174825e84d707e41938325060e0c143eb86ad0432098461584310fae0c9c1ee826080a700dc05b80530431026e18287d700d2420c31280f3013609aa107cdc10575014e0c481f9034a083c02943e386fa17ca029c2610ebe0984101805302730eb431280f30539014e41985b30a8e11f413082b1086e15442aa8553087e23543538201038a1d74078818d0376215c48582a11bda220c4ba813907c6014a21bc47d0d5a0984158893111a2220c4ba89c911a622f441c875d031a215c1469063008208040788d710272084c02944318ebe0c7204dc3ad0c4a026c2bc420f834a09843af81a503f21ab4107820284d732e4135420f860e0c143eb826100820804078820f063a0f7684186251a35083e107857a84530eb431280f311b5026e49f88dd0135083e49d8bb71b821b5410982ba827732046108c4f1bda24c43af9083094100de05b803716362c9431c813b0452083a142c11b1ede045a114cb2515b21f944d3800715de08a413ecb7706c108a63d9867913ee2b645928b1d16061f944d3800715de1d2458f89ad178a269460d8839117a313c3af89190eba08a40df88c7050209f42a78dd91ca61b1c05e81630412170213ec7e5135a24644d382eb17ba0c1c0b1422989260eb421f83ed18aa13e42e6416380da05e4496829b0a6e10cc22d8486827700dc58d80b7163a18e45928ad90276058c107c279164d08161cf819389f246520b1cb2508fa27dc3f289a7000e1d243ae875f15de2c7c0b1854f0fae04b42d98dd91ca61b1c05e8121009e155c14a4163964a1f944d28c1b135a2f1445e89a70e922c7c0038aef0b66058c1f68575052a394c9854163964a1f944d68bc5134a306c4fb89a70e922c7c627875f125e124c2e3865323de20cc17f81a70ccd04ee56c81630bd104b61d68abf18a9013e0368179120e0a6c220854c806f00dc9648329006e4b2441384ab009e006c19a855107423a6c4b88ab6809f00dc964801b0a8e00dc19a8551104e4b242558b61009e19842d9917b0d4e18140c98d1d091a165455b84f315a201543e8404f840a12aa01bc0b70f6600dc0278a03169e2d44096813b155a119427d413b969e2c243f289a7000e2bd44d68bc5191230846288b47140619e43d980f1093610fc1f6820f0452347409d86051be613e4242422981e20d8c5a78a030fae26846b883ab02f20df40f28d3d0bb9083e3118439050904ee1b187e5134e32246108c5120fa347474d82eb08620c141838025053606ec1d5820e825b00dc0278b4f14061ecc096812508ca10da096cb4f0fca269c6108c5114061ecc55680f1209204b430284c9003615fc14c871f045104b621f883322f5013e3d98679016e00dc096813b009e1f9435689a7135a320448c867f0192313c8418c211bda2f741b083630bb6006c16a8aa4809f281c585843d009e1f4c35986b10b7a1a5a09dc6790f66285c58983a116b21ab4027c7e519c6269c4d68213041a0854610856b12321f5c2ed837d00d22154493826b20a2060c524804e825b02dc01b812d0276058c13e8b5b0d5a286c3f389a71902313c0038ded0eba1d7c8418b0102f20df44988307063a0f747ad86d484fb058c05b87e7134e26b44d28c81189e37b45e28c1b0cfe1d7c841827d08a61ab43ae8839037e05e4459837d046a24c470c84590e8a417c7014453824a1644564413b96b21ab40b187e7134e04ec4988551086f10fc2fa413b860604ea0b1c16306c108fe4d38ded019108166e08360825b00dc05b823f040a04b46e085c8825b1f9c4d38c810cfe04b2102c7b3040a2ada17fc5b30a8e45ec3548423007d08165ac83630fd6269460d89ad178a1ab42d9847d117a0bfc38f820505870d8c3f589ad178a269c6f68c8918421ab40788a1716fa37842bd8307086e00941618985115e242c5428cb3027a07b46ac82a90ec90bfe3f589ad178a269c0cc8b6108b216dc2ba423f96de286c55c8363025b1f944d3875f184231446f680c90fa61f5435680451af6127455740c98ebe31443ae817906fa0bac183831d025a360201bc0b70f662ba44f58aeb01921f944d38037024a176427d403795c22b5c3de87e5135a2f1476f8adf19c6114c103803700e6172201bcae90fca269460d89ad178a20e43ae82a7040e1ecc01b807390660bf42fb826f0f1a08fc039923e806f2a845748ad70fca26bc63e89a51836)) (q (ReplayFast.packedGroup 6 0x31f450e905f158e3c3c556407980a200dc03c83610516017c07d407980a200dc032c045000a1f9c4d38ded191230846408dc916260a2c2b64051800a08448f1404f943a2bea01bd0ed000b013c2af8051009e098410c8037056a186c10181a50562062403c81f90d5a020c12282df04d237bc3af875d0aaa154c032824f000a08041b4905f11c207ac167837b1379001635682e104c2186c0788dd5126a24ec6108c1b17c62edc4ab883917c234a41068004810701e402780370312014415a82190406020c01c8204810711f40d281f90d5a0624130861b040608041af82bb05fa045c73989c507da036406485530aaa080435682610c360ac4003808312ae25d44e48207041a34a47bc826f07020014116890b0f0211843724079809e08640d2803700f2013c0554051809e157c01b804f043201441228203034a083c0fc8261056a1d7c0c4875d0c360ac4032809b0272047c0a4817904020df482f820d0c5207aa04dc0b701360802107c037009e086402881a500f3091410180bb00cb062415a82bb00ca01e41db81ea80a3013c01b80510431081682f806503d501462af8203015601420a4c261056a186c09280f1053a0e7c1d281eb079604ee2159194822f0bf438882610c36080c0d287d706060c1418381eb022e1a3c2bb8d3904020c7402a8299211d045e49a893900ee26f400d82050ffd01463d982b104c2069415a847d03f2062402882bb0d5a186c12b820101e2026c14e89c501b20e942a780c983d637641e586c70251026e35682610c361f5c1818305060e04ec0f5895712ea27241e58f791a5220e42dc812880a31ab430d875f04261d7404d8139051206ec0c688b512ae25d44e48859119624a45d68f791cbe052414681c900a1026e3eb8305060e026c18e896c8157053c06c404f81562b6459287e5134e001c577827d01562c6c01b8b19009e2c0c3d991ab25922c9c5928ad90fca269c627875f1cba27dc3ae818d119606ec0038aef135e25744d28c1b135a22e46448c8116ee2b0428b8e5f057a3f7c02682f3004a403c08640ab815603245a78adf06c62ab43f289a7000e417c57a40c9806e02ac02780c906c2045c05d81f786c61f9462889a7135a32046108007123219fc0af861b04be35ec2ed8aed20be2a920afcaab20be2bca08bc0ab006e013c064836306c22adc08b8b590d5a2c4c1b18ab716860e8450b87e5134e3204741905f041a0c9457f81f71bdd045e1218f03067d03262558ae913d62b745758ad70c3610f43f28749134e26b44d289af021a2b8c6108c4f178a306c4ae875d0afe1ffc3af8f7902fe13f42e3800911d62b82055c0370f6602ac5a791e916722b7c3f4900b134e2bd4627801b0ffe1c7c964839f16a2031c0c940ab806e013c05580c9066a4b242a8801b16260e840af8246819300dc02780ab0fd2269c4d689a5190230846448919178a306c0648229087a00ac0228b6f16b22d0c35688390ad61f5c2ed85af0c3a0432064c037009e02ac06480458fd2269c6108c890ebe0114640802b047d01163ea8044819300dc02787e9134e02ac2cb80bb85fa1c1427a40ab89562ba44f58add15d62b5c30d87e9087a38344d389ad134a26bc086801b0ebe1d7462a87d30aaa154c6108bc518362574671857f1ef205fc2e3838f15c223ac55d404f809e02ac56c8b2506c22ddc0aa8aee8157013c0558adf06c20d8c12b8aac815700dc02780bb06c20d8c38882fd01924b2441483d71b5a02ac88b908d22c1032601b804f01760d841b181170192095c55c40c9809e00dc05d836104820d8c107861b04be00e455789e30fca1ab44d389ad134a043462880c905d632046108bc5183608342b9875f107227741a7425f8c360c9c1918c911745083e12b8aaa822f095c55b40bb95ba045c3f2404f817600dc58c8b1b08fa1ecc8d592c9164e2c9456c87e9134e313c72e875d13ee1d7c0c688cb037622c442c8179000e2bbc4d7895d134a306c4d68bc5117232245bb8ac10a2e0af472f82e900a209743388495009e003c11b89dd0b8e193c26840bb806e1ecc10780bb14062d3c8f48b3920161fa457a89a7135e313c31d895d0ffe006c1cf83ab0e3e4b242ee84e116a22a440c940bb806e083c23e80bb04531ecc11483352592006c2a88b4316c21fac30389a718422f743a6858b0c0215da114c7e9134e308464482290ebe097c75a8045047f08fc3f4425f8fd2269c3ea87d7027508a63f489af12ba269460d89ad178a269c6448a1716de2d645a186ad1bda20e411485af126244843279063021a0df426f861d02f108a65b78b430fd2269460d89dd0fae0c0c0fa8aff0e3e417c1618ab6808b1f4c359804481e7180c00d40bb8452061c01b820f08fa099401440458d62011405d40298fd2269c6448eb5135a22e46108b4315a241cc6f687c506660a246b88cdf1a0603cc3588ec9092a00a4151839c845300dc107814f03eb1f5c3ea87e9134e32246108c81005604ec5a181f516c1083e56e87e9022f2ba430d84ab15d626bc4ae89a518363de44d38c4f0ffe26b45e28c2115be1d7c3a4801b021a27ac3d9814f15c220e42e382510db60352075c83303be2e246fa8117177d02de1818053a0be07aa01bc037034a02dc0fc86ad0432080c029824505be083c2af80eb1bde153c2a8843f19a608041af82bb1066) (ReplayFast.packedGroup 6 0x2bd43f389a7189e1d6c24989ad132e13bc23e86790e621b0450187b30eb221940bc818d125214cc17182510336254400c90a3012e12fc954403d969e002c3a0821116c1002e005803d16d203ec5b740ab899e196a027c5ab016d00f601e802f015601143f489a7000e013a055c0ab007b0014005802f007a2d3c5a580c9001203cc57a40c9958e2d3c125842502d22bd405f801a807b002c01786d7007a03245b38a0f179a2b3459f87e70426269c4d689a5189e22e460d87490ebe1d7472e82bd16ba05e44c5802304a21934402876709c5032601e800b019203ee002824b00361b043c381351ca903260048005001600bc56890730fce26bc4ae89ad1172269c6448c8115fe2d0c50b860316c21d2c0ed80c916263f7c07cca17004a233482f8ab7009a3a8c1528e5e81931c0c2d683bf13522fec16082ef0c0a163201ec0050016092c21280c9106600f421f85ab0b42168c078c69f10061a8c23b854503ba1144390859281930014005842504962d9c5e6874916ba02fe271886512a211740b2400b80161fa205bc7050ace1e1c612838703a645cc01f90db0b45002e05b802f134e001c005804f05fa1c1405f82650183006c6cd878709d23bdc65f40bf934e001c027870500361e1c87340b7801602ae0228b66801700bc0058b51000a2d3c00d86c116961e1c563816915ea1cdc25887e7134e313c24990f510ca26bc4ae89a5183624bc38f8a030dae02ac59c860b0c9211242278c410bc617ac2ee81a7085e010a055cb4b221220cc2d58389007e435c00c400b805e00140058b6f15a61f9c4d3874916c61b045b487870e6e12c4627875d0ebe286c24981bf119e26b445c82130ade397c055814f162902ae3f389a71902313c3ae875f0926079c44881bb125e32240b482131fbe013401280030f8a0ccc1ec87fd2021026e4199143007d020e03484e509ce136c36a90750fa61acc35890110bca223c06082a080f31d7c3f389a7189e124c3ae802b837e233c0dd89051166269460d89ad11723224640800e801700bc36b80050ade1f9c4d389ad134a32046278c891172306c015800b0926006c3af875d000e06fc0dd88b3119e241400780791599003e10982bd05d2097411b800f00061acc75181f280f31e1c3608abd062e0f2c04b8737255212fc1ab400b8fce269c6408c890056269460d907300f2002c0048b430c92012e0de8c4080172b445b387e7135a22e44d389a50106024c5898bbf0016012c1528ea31941002e4d78c7d134e3224005833b02f60ebc650400b81c603b40058ab6812720cc381803d0a8e3af2041c83315a21d2c27284e116c21e1c3998b13177e4bd4650404b96ce3224640856f0a5e06fc0dd86af119e1b5472f842d0096020c5898fdf009a00940ed833711a1020e3818547095d01e68398ad116ce1f9c4d38c81191200ac4d28c1b135a22e449784e7010601e40048b4315fe076c324844918821f5c18385eb0ece024c5b0852f0d823a5404b8865054a1cdc954825d097e130c116801921b61152049c6490bfe1c8c1f440798106139c302856f0cf200f45898fdf0c5601e44a582a90ad1020e0c08183067501e6287862a80cb19246f14029809a00a2017cadf15d21d4c572802f008b090405d402f95ca00bc86a8ae900361b043c384e3012e054c34e9194805f1f9c4d68919005d00f638185bf007a4b8c02b879307221f3c01bc2f5003100be572883315762ba4002801b0d821e1c3998bbf15ae15742d58389171204fc2668aa10032116402680bf258500a64d78c7d134a306c0c681bb113621dc0e780f8800b001416b80051c6e00140148037005e280c5a791e916722b7c5a58b470fca1d6c62889a71842313c0038ba90ffe1d648bf832b0376019419a804506c6417c55640658aa20c32022cb4b135e2574501818d0346242c4d28c1b135a2f144cb8b51021a301c5108e3b058e3bd401dd047046100be0028029006e258c017803b06c60d84244803903ed00be002803712c600a450b8b4316ce02745ac8137134e2c4c017836106c600e455b402f96862d9c50b802f066a01e2014c029164a2c6c0028e208053001401b8029169e2b7c0328b4f23d22ce45a587e92016269c8bf863b0eb61d6400d86c1008a2d4417380fd0f3212b2022cb4f134e313c3ff839f0036269460d8a21021a38ec2f58649010500a6002896300520114032c361143a017e0aa917e808b00a4002803b808a258a014c00512c600a41b0836300be2ada014c005006e02744d38b4316ce285c4b1802f066a00a2017cded0aa200ea014c005006e258c01783ed2486019423e8187005249e490481f4805f490c04e89a718422d0c2a88607176a390c5c78b130ece00ba01bc005006e38da041d20907de07441498515225d00de01b882b000a014658691e2806f19e4002803700a2020c5018b4f16962d445a387e51722358462889a7135a26946108007132e2f1460d875b0eb2201c03681bf035e254c47b83c9100e06bc0498ef5058e1ee436f86e3082e184432a408380a200dc002808306c20d8c14284888107011403cc7e7134e320433f89a5183626b45e28c89035a2d9c5b78b59100e16044028839035e141c2cc8ef3024d014633c800500f22d445a78051006e2c246288b4b0fca269460d89a70eb6280c3ac818d1136073c0038af5135e)))) (q (q (q (ReplayFast.packedGroup 6 0xbe27c92a9005311fc2914011942e13940ed83070fae192462083e9081a00f40084015802a20ac0288015104e112c002401f96b237fc13c8b58802b002c0028029005e0054876875316d237fc3f389a70e92001c8bf89a5183626b45e2875316ba007c1258425087e173c1b38291079a0fe41fa8079863e361a00fc00722fe313c3af8c810cfe124c1f2819b0ca60ae47168318802b00a4005800501ae005421280790191005604d8aeb003e035c014802f000a30cc50d8c89000e2c0407c8ab90aba16ac6e08b151a3e1d744d689a5123200543af8108802b2ae407e801482131ab43d98679037604245ee8931060e00940b1843308b612d444a41098fae042204dc01f01ae00a4017800b000a1f9c4d38dc1190219fc06486ad0fce269c627875f134a306c4d68bc5117a26bc63e82fd1066045c04d84930b8e15740cd90630ca61e3440483c3035604dc91f82b30a8a4caa09bc5ab1d7e20cc55181330166038c094841f0b1d026e08b87e7134a306c35689ad178a22f44d78c7d15aa03e42ae8aa1013604dc2e3409b8b56185c62a839f02fe05ec04d868c826f0bf4419819b0f1a005c15941178fce269460d89ad178a03fc1d486ea81ff1d7c35688bd0eba171c1a68030803f035c01482fd106600bc005800515c21f9c4d3800701fe2bdc12584250b0e13e43c68485003e1a5422183f5055903fe017800b15c2035c0148005000e2bdc07c8aaf189e124c3af8c89140e3704585855d0b5603fc3ae86cf02f219c424a40ff800e2bdc503875d037603e46408a0701fe24c4084c5d307b103fe50380251fbe03f6103807281f320cc07c40fb8b560c5c20e80fa81f303fc030912c81af006c01740c98aba109421f85cb015502fe0028dc105fa1494059826f1cee0e32059c5ab1b6200fc21182f080d7322464086ad142e08e41318989004a24c489083d9041a01aa055c5ab0ae900be0058ae90052001433c8b590fce2dbc4d68bc5005e16ac0558b67035a32dc7c58f10815716ac6e08b13017e1ecc38f8b590d5a1f9c4d28c1b135a2f1445e8839134e322464080b30daa3f7c27280c90336194c05580371012099c1e3829f15fd032650b823904c62624012852a8167081c055c2d500e501e62df8ddf25c61e32017cb6f0fce26b45e2926703323c4422c86450d0236c2014c029015600bc005800500f21f9c4d3875316d2001c58088330aba16ac046818f027e00da03cc005001600bc05580290fce269c64080791bfe1d4c5668213181a10b4003917f134a306c4d68bc50aba16ac0598425087e173c293836705220f341fa8d86816700142d58753159a32041098c0d085a001c8bf8c4f0ebe19fc24983e50336194c15c822706320a0c66e4079801600143f389a7190219fc4d28c1b135a2f1441980790d5a22f4064878d0166063c01b40c98b56313c3af819b03ae198c2e386a30926109201bc8330f1a1f1c3e4853f006d01e62d588330f661f9c4d38c810cfe001c2b78ac915ee023403c80bf884a147a014c02f15d61f9c3af875d21da02ac00285ab0aba04fc3c68abb13d619e4005856f106602cc0c78bbf15ae25245c48aa1005205bc2a58080816720cc04540ab803600ba046c2ff221218dc17d808b02120f3c3c6408b8a8e190c17f408396c22d643a58c0d142e22e45e28199081603e4008402f80162d643568b6f15a22ba400287e7134e26b44d28c8119122f1460d8839117a020c0178b67082206b460380b31e2100be5748ad116b241cc60684e50e3e1ecc0178aff085a15742d5905f027e1e3474a831904ea2dca017ca17005e17f2041cb590d5a2dbc45e883924ce3c4440381af1956049a01ecaff142e03e404181da80173abc005402f87463b72005c00b2332002c0178005007a023405f873101fa2ce43f389a7135a26946278007132e306c3ad8e5d15ea28840458b090a622a2405540bf81fa0324002803d084a0234125802f0fce269c00380be81571d64055408b96721f9c4d28c1b01ae0c7c04585eb1012352c1e18167072e0e7c62a861f015738ec0cd80aa81fb002c3a9808c81931cc400540bf817e2bd2046c00b23c20a2c0058b4f0fce02348f086c1135a24643d9907324f203240ca905f16262b441478e691d09032600587b324f200f48f080050496035c2d684a2811b00f4002808d08fa109433c824b0d0210fc28c408d811a002c589857123c10236002803d084a002c5a787b3049649e43a0858701562d8201ec00b005e00f404687e7134e313c249875b0ea61f9c4d7895d134a306c3ac8a03167206343058649089213643da8e6a811b00f400587b3000a285c5a78b430fce11242778649135a26943b38e4b0eea246460d8b61011a03245898d7719261834831859881931b04285408d968619243d986d715a249e46a5808d162635dc6348c930c1a418c39782e4811b05ac2a0403d805e1f9c4d380c9000e00f40468a1d15e902360058753019100f600587b3007a065400287310d8215741c485ab0119032600591e10516032207dc03f1b61032601e8b4f00161ecc00281950e822d8436086790aba1a041c4808d93d21b0409f8951011900f600580c90ea600f42b88374819300f438580050b7e002c3f389a5183602dc5b086c10aba0e2423889e8816f353c045c645135100f600587b3005e022c01e8753158e) (ReplayFast.packedGroup 6 0x1f9c4d28c1b100a06bc322874316920f0c4d3800715ea313c3ad89ad178a15742d5801f0eb2124c2778e3b058e36d4371401f884a00540b283f907ea0a4403c4017980e2d3c3f389a5183620140d789a7189e1d6c4d68bc5132e280c4ee8e5d0eb238ec0dd8ef5058e243401d400d80062d3c13c800c802b092c2128366801b000c5a7801b001a000c5a7800b15be00143f389a7000e2bd4008c5ab0aba04fc3c68e95106602342d5855d027e0c6401b8017031d003e21288330b5602ac21f86a30d3e200c7ec81dd0a7e331c23d909f0b2500360018b3900062d3c5a887b300162d1c56f8a030fce269c4d289af189e306c4ae8e5d001a113c73885dd09c22a42006c003169e1f9c56f89a7000e2bd4002855d005e0ca2001c00b001a007c0078011002a2d0c005800d095600142b7833523c61c7c3f389a719022d9c3ab867f11ce3224356802500d2008c57f83031a5a24c460c8003093100963f389a719022d9c33f83350ade478c38f80250eaa1f9c4d3830318321ab44988c810eae26bc4ae89ad178a239c64481bb031a1264482820d0466000c36a84410a2212ec0e4828c804b2bfc011c19d18c9004600a800f001a006c5c083350fce269c62789ad178a182c3a992e90ffe0e7c18b818b0ece1e7c0139098801f0444006c00b001a0d2400a800d2486002c3f389a5183626b45e288390d5a22f48768259001e2ee478888070c9e00441b5812680230054005800d0fce26b45e289a51836490c35688bd10720964002856f21da003c5dc8f110c9e07c4224824b0dbe488c12785f10079003e92187e7134a306c4d68bc510721ab445e89a7190219fc62782590eba001c3af8e5d0ea645fc1f287e7134a306c32792ad062e20244d38c810cfe26bc4ae8c7d20be064469484d120461814305804d0b8a173a006c01500160014008800f004600a45a2875d0fce269c6278e5d000e2c04640875f0cfe26b45e288b9001a01940358ad307960c5c012835516c608b43bc91bc80d71ab41098bac80cb1f9c4d38c4f0ebe39743ae81bf118e06ec0bc800723fa1ab43f389a7126221dc58089a5191232042b7871f050201ac569802587963194091878d013500361e583010fce269c640867f135a2f1445c86ad037606fc0c68025132210240948ad323fa084c5d684090fce26b45e2800d051a117c70c8cb5045a1d9c1ae8e950241003638f87b3033602443c687851d2a00340908ba480531f9c4d380070d5a3204627875f001619fc4d28c1b135a2f144978c89002a00142b7875d117a20e40328e5d07ca06ec0df806d03ce05e432788771162231c4928f111012391414087670786069c05e806b018a020c014801a8107155c30584b90bc500a62ae87e7134a306c40483c30ade3f7427c8029046a44b470c8397082a1f74041889e818b2be40628abc80d71f5c3e2806b086903160948409097204d430585e2817b00543f3800b134e320433f86ad189e1d7c003875d134a306c4d68bc5117a20e40328e5d07ca193c83181bb116226bc4ae87b31262009406280bd049e07b470c845b0a6902f618080050aba20241e1867f0f6602f400d84f900523342062c60b00ed02f60dd8025060243147838fdf09a22a8a032c7e7135a2f144d28c1b1072269c3ae80070d5a32043af8c890e922bcc59e8065025a24c41f281bf02f2066c463878d0502057c1e5806b158a026e00b812900321b1c71a406b842608246068671081e0a6a032c7e7134e001c5798c4f0ebe269460d89ad178a01941d6849318aa13e43028b730b9d01960038af30eba0f940dd819b004a1e342048e9502423192011c011001e00543f389a71902313c005867f18ea2bac56e80230db6188456a801b0ffe0e7c0328192805713e41cb839b0bce0f9c21082dc80472b7457587e70ebe269460d89ad178a0f943278e591e222b544eb875d09fa315430281530b9e13e45b9400f8022002c5ad8c33000a15bc005801515c22cec0118a07189e1d743af8e5d037624140bc888b031a263446588af03ce001c57b892f191232043d987e7135e31f40078ac900560f2c82f8129155e3194204810f0ab603141b88133073e0714641402b8fce269460d864908921d242ac860b0bd61e0c282894f01bd003e3f389a5183626b445c800e80470014005801515c22cec2b7855d140e1ecc3f389a7134a313c0038c1b0eba39743af8af7031a05e40dd898d00562b24011806b12621aac6f9849509f2020c32282dd07ea4aa2041cf111a961d9c05e83f90e7e0b7414883e680d7281c0128409079604a2011cc1b0c921d243058023083100ae3f389a7189e1d743af8e5d0055004600a800b000a2ba45b7801100d62d6414f8c65045a46f40ce926680d72bfc5ac87e7134a306c35689ad178a22f441c8b431cb2025446381f1134e32242ae803d0fae448412789af18fa25fc47387b30ade014438f806b1fba0a1c13f8459082a36142ad8ab7018a033c065837102660e0c1cf81c50786320a035c55700d501465ac88bd04c622c411c892516c2499c7388160807b2d643f389a70d5a3b5457f83cb025238b414f8c65045a048c8de80190ece12dc933401196de002c5ac80150fce26b45e289a5183620e435688bd1172269c4978c8919022d0c5748a170f6600142b78ad120e600249118e6509ca076c2ae80830022)) (q (ReplayFast.packedGroup 6 0x1c574802500050026004800d21d9005e2d980830ae900260018363002e003482f8488800f0024574800700532adc1b180028013003400490ec801f0fb42694009801a001c00183630321001e003800909560d840014009800e002400183611779001e0078006802f003402f400f87ae04a48d88004800f0034921800f000e2b74570800d15ca27ac82f85d115a900460258af2800f00343f289a7001e001c82f917e801f00349218259035a2d3c08c8b66801b0044007800d0c2a0dbc00b8f5f058a080a00bc00f0022185441981df000a37d404985c300c22efc0a380ad02061e4c02d40118022157c008800d001e01141b7820306be080401480528023003c006804506c212ac006800f008a0d8456e8ae906de0d940048ad515d61f9402480f2801f044400b800f03f20694006802f040608041af82bb04c20364006802f000a013c1bc800712ea0042007c01700822b845758ae913d6003401785c9000a003c56f804f06f21f944d389ad134a313c5e28c1b01fe01561d486170ffd01060068017005e0d8c55b8aad00821d242f64041801a00bc2e48005009e12a44ba8363155e2ab4008c83305fa17dc3c680b308b20044659402f808203aa012c52506c1005e00b82b503f206241018261001a00140d286ad00aa08041af82bb005e19240128067048a0b843ae8069062e008c14f8079059a025414b40698c920984305820104060ac41bc82cf17a20c0c1d28a59137a0f141e381cb0256235c1288179042a0ce2033c711010616b40f08bf31b6214f4042402582520094117402f84060034100835f057615742b782b5056209840338245005e07ac1e5802300d204a42018483225a11fc1b3402f8d5a0b841818007074a25d44e488391cb20a340f888c1005e26f44db88d711fa23947ee828705da160c69e80e5019e0ce410a8ff280cf020c2d68db107ce10740ad806708de0ef202ac189024a046c78f85b11b0a0b2428d8091091e028c0db81c3028a05044e88f0706b63bb4767805502060c5c0fe824f1cee1244166807f220a0a5a048cf1f07ce046c82f817103d5020e234846d1bf604a200bc017010627ac5758ae915ba054c3248cd904a9020e00b800d000a020c2e4836315722aac557864901220c5c03c83cb00460a7c094822d10962ac404ac6c70f1a38d2048c4a919c10216091848e802f001404289eb15d62b7c5748add15c21f944d389ad134a2f1460d875f13ba023456a8065002e2b8a046cc4f0db639641f24085800a020c0068363156e1f944d384a9002e006a041c00d02363c7c82f80af1b0a146c6fd8f0702b603a404183e71cc2006424882fd23a23622041cf6f02e20d8456a40818c162c6203cc3df13e101de0eb88330a8e198c2d986a680db22f4032406b87da10fc26b83671cee0fe42d481231b660482021c833098a37ec20240018c1626bc4ae8c7d134a306c63a8649009220142f5810d1ef20004021808504a901a61e5905f0275012e4d28c1b0c92182c0254065890239140f78d3c801b000c2af800c80b7020422b8018809f03ec1e5802308e604a201ec0a70f160aca008c22d017d003e0028011001d00ee1e58ba0801b000c00680d8802320cc00285ab084a10fc115857501e20a52006c0030312001400685ab0aba000c10181a504c20ac43a9827b106600ec008804f0d821e1c15d803d03d6219404b90f5007e0acc8ca910907ee1a8a01ec213000e18a402d88b51392185c404880718e2002c3298f8f05190046002800d000609840d2875304f600ec3ae875f0e3e080c0fc86ad007a00441018261056207ac16783030c5226f44db820d11fa23942ab8498807b06940fc82610ea609ec3ae875f0562185c005803d002207aa01ec6ad000e25d44e488bd10720d34018828c807720cc2d5855d084a10fc00b86a3090a3a642d1400d8006069413084eb0006157c006402f8ebe1d7472e818c8053011400440278e920a5a006c00304c2069400684ea804b098400389c910120f0c0944023862e319420e8810803f02440e4817d0d0d003600180d9000600140d2800d03f2062415a82030046005c32482b504c2182c3c3814f0d82069400f80970e6e0aec2588213232a0e7c3d487ff0fae3dfa011c003000a069400681f9029e000c13081eb000a069400681f90012007e17e87050181003606c81890aba0ad4101871f001a005c15a81890c920dac38f86ad04c20ac400f89bd136e270c6b58c1b117a20e44048023024e09841d6860b038e052c0c280ed076d008e3248c1b101223ec3ae875f0c1601b40058925051a069c0418076803f098415a860b0dae1ffc1cf83cb062e417c8ca81d1072a37441488c83049a0d748cd81210f1a12dc00c40178aba00ba006c6ad0406098415881eb000e25d44e488bd1072396404a828d118e0e94181875f0016397431089b7053a1ea447281731265002e3af81b08007002c00b8003169e2b7c3f389a7000e2bd45e380628017000c5a7800d1696002c00b833515be2d1c3f389a7000e2bd40028b390c16006c62a83d1073e008c00f8b0880472d3c3058c55073e1f9c4d38c4f14061d6c3ac8493031a26bc4ae89ad132e14c40d1868b208e07145bc401f83a205ac2d68673003e04bc054401f97820abc601401780062b7c005800d000a2d1c5a58b511722005c59c8c07169e) (ReplayFast.packedGroup 6 0x320450b802f00d216cc03b8091264e154400285611b820a3402b84a7085a1b5424f82a7031901a655b87b316b22d3c35687e7135a2f144d28c1b117a24644d38c81142e19e458983a11d06081c0348ad11e5a00cc10584e1019a14da034cb5905fa01cc13792670a05005e00180150cf2003400b8b4716a22bd45018b1b0fce26b44d28bc5183630dc0348b4b1722122c603880507860f1c0d9909680d32d1c3f389a5183630dc4d38c4f18422d1c046904d112e1544002861107520e9c2bb84e51c75005e0068015002e2bdc58e875f1bfe1f9c4d38c21134a281c0178aaf011a004e2a88611209217e4073801280cb0bf40264017802a003435687e7134e26946408c210cfe1d7c00b8b2716021d4c5b4808d005e15443088ab90bf224c41858012809b000c08588330bee01a400d40178fce269c640867f135a24644d286ad002a19e400687530eba005c032811709f602340808e3709120244511804d087a2f84828803304160332048c00307da16cc09f93270ae90236001801b1066023413882fe80cb000c356917f15de00bc04c8a6500ae048c1038be1181a2bb421685b3264e129a00bc0030fce269c640867f0d5a0054187800d07b6107401f8065022e005c02c801b011a38dc0dc8a2319c6081c13b82f70992003c90a408d800620cc00d806b84e201aa032c003134a306c35689ad178a22f48bf80651066042c17e8af90bee01a63c687cc802b003400a8aff16b22dbc5a78b43164a1f944d28c1b13ba39644d68bc5134e32041f980690ece499c0d6808b00c3000c5ac8b4f164a0c3c20e82fd0122093c5a78b590d5a116404186e1050e2c4c0f28e82802b001c00180610fce269c640867f18ea003400a8b4716a22ce457a91e904aa174400d86491696022c3c6878b08cd005600380610fce269c640867f189e30844d2800d002a2d6c5938b4516022b4c40a875f0d5a1d7436d81e70b3a21e42fc89311a3236dc18580db01e9005603087e7134e320433f89af12ba269460d89ad178a313c00680150ebe023415b8b3b163a1ecc30d86db1ef21d743a485b500360d3486f808a811b1d7c60d8069011a045c3b3808b08c5025626581788117000c18781350e4a1b2439b8739084207ec6fd835480c3000c187841d001a1f9c4d389ad134a32046108c4f12322f1433f806116b62c9c9218b4516022d4440a87b305fa1b6c3a4801b0ebe002c4c6808b012215448a284650bf2036c6db409180060fb42d283e70b4216a411e81230e221e34717801881171ab422c80830dba04f458a83850f0901863f389a7190219fc4d28c1b189e003400a806104b20adc36d8e5913ba30dc2e8828d010b002c5a540618006003400a87e7134e320433f89a51836313c6108061168e2ce458d91e9186e1b6c72c89dd18aa0a341cf83a7031a13943db857e80c3000c3d9800d002a1f9c4d38c810cfe26bc4ae89a51836313c187841d0ebe018459d8b1d0c361d7436d8749003617ec7bc834d07da0f9c4038767026a04a46fd84070842261a030c0030fce269c3af82fd134a306c4d68bc5061e10740348117011a1d9c23183ed0b4a0f9c58c80610b4216a411e8123003214f4210852080c31ab422c80830dc20164583822d24a1005600387e7135e25744d28c1b135a2f144d38c2122fe2bdc5778af325ae2bd43d9883913ba31543a480d5021a0942006c00d002a2d3c2d587e7006e269460d89ad178a2dbc5ac81ad196a3e2c40240379066000c2ae85ab020e04fc01b8dfb07a6197c6748cc106da18dc1109214806f000c085855d0b56041c84b8d2300fe0db416d803e802b0054006806116a21d4c5b48b510b56157409f88330e9200dc5b14061801a01842d5855d027e00543f389a7190219fc042848b01162d1c5aa8749106600dc5a9408b80061f9c4d28c1b000a269c640867f0916013c4d688b90aba16ac0838117186e225c5638b4b155a0944419810b1192022c1e18dfb100e197c3b383f10d4d022e0018b4b212e348c116807f1b9e03740268b08810b269460d89ad178a45fc57b8abd1066055c57c80378f1a00dc045818e80c316ac2ae842500c23b0a00ac00d002a000c18785ab0aba041c048821b083a021490a809396ce017c8f040918006088c10f91090a2500560068015010b000c2d5855d027e0c3c20e80a1007e006431b816d1b6214e423983fb06250056006801b0006109421f8015001e0fe40a84061887e04fc263400d8aba00345ac8b6f169e2d0c35687e7135a26945e28c1b107201845b78b59169e01a4018926680d3000c3f389a51836019e1878dbd237901865b78aff0fce269460d8e59135a2f144d3897f049e014400187e7134a306c5b7830f0142107402f844918821d9c1e185290251017e23f83e7001d0036006855d0081016e0038b511672014e30584bc809f000c2eb81148083006c018c003061e3cd473f837f24c5003600187e7061e00a4008800d073e34ec1a2801b0162000a008c011160100a6001830f0142107423f83e7001e006a012c003061e2bd4050841d0e9211fc1f3800f15f100363f38c55135a26943058617178a306c59d89ff168a03fc59c4009800616b4187841d01060f9c6d840078642000e001800d05ad00161e3803080070034001800506c243b2002c00d000a0a2c8f1400580122ba40148009000a))) (q (q (ReplayFast.packedGroup 6 0x2adc1b28ad1169e1ab45b78aff16861f9417089a7135a26946408c2112fe2f1460d88391cb20144034821d00c101a600180250002013455b836515a22d645a187e5135a2f144d3897f134a306c5a786ad16de20e457f8e5900a2320418780a100fe01a420e8e4301021d9c04b404b804a00040268ab706ca2b446e0802516b200040268ab706ca2b445a786ad16de2bfc5a187e5134e26b44d28c8112fe2f1460d883913ba3964028804b164a0fcc030404b80060094000804d156e0d94568830f0106012a026c091004a000c5a18b5916de1f945a78563135a0f0c5e280890b4901262218564804b000c024802510660004085808d00ae063c037804d0f8e0bd43c5808080af000c0488057006e16cc03b9327094e01f403d84f3228e1234043931280fb000c2d98077264e024402b84a7106645ec674803f1bf6106c69184470e49016e5698365157101561f6843f106616ac21280ab22f633a4663858880930bf402680248087000c187841d010200fc048803700fa010c30284270baa3752021c00300fa0bf4021804907fa0d4406990bb028501260d48002808f000c0d083b0808331d4024805306ca279a016c25b04dd00161f680a7080610840028406804b00943d98001008e010400187e5134e320433f802d024a013c2b185d907862c9c0448b18805b1f944d38c810cfe31d402d809b005a014c1b28ad28083011c02a804080cf0fb42018b9e8083000c1f6830f0082019c00d878b0115026e56283651555019e6cb8dfb1026020202ac00307da011c16c8a790236161434980a907ce07fc0fd85a91cee147439f801a808f009403387e5134e26b44d28c75190230846278bc5183619fc023805b00aa02b4029809b162a2ed459340ad967603fc5a2409b80060c3c050807f083a020400d878b012f12fc8a8408f800616c4050907709e63d62023c00300ce0c3c20e808105fa0fb41f38029001e08f42d085a308e604a40908353043e09ba007c003061e10741f383ed010229e408d8a050b5211cc28e804701c205743d5807f04b6006c165800e80cf000c187841d01020bf438880670035020600188111b2d019e29e878b0f95012e00185ad0142150c226808e805b278c4d389ad134a2f1460d8c4f155e2ae455586db01fd00965808003061e2bcc3f289a50096306c1f6801b0fc23a043638725024204a420e80251b2e019c3c58421000b37a48a8400180023abc0024001800200b45b3808123c20014009c003061e004c145819481030204000802d16ce2d3c5b78aff000a025c6e48b250fce269460d8f01135e25744d3892f0aa2285c10885bb16862adc324860712f21d5c26e4097800a0204000802d16ce1f9c4d28c1b16de02dc0578b6081030004016800516ce02c48f0402d80022d3c57f8005012e2c940408b130fd6269c610802d043a2d3c58983a10aa2127c3f589a71842126c5da860f135a2464640809107422c4c5a787b3142e2adc02c80e70c122b441a08927125212540c682a717c100b659287eb134e0e8404d80031066308401682710c0a109c05c857f228e4ae204dcb250fd626b448c83a100062c4c1f6809f021e046c0918ab700b208f43048ad1076a3f4c0718459092e133420185a08103000404b8b250f662dbc57f8005010207542a88b4f1686192430387e917de031c4d38c410d5e24bc1bb8930810308ac0018703061e12941f78081030e027c1608496812f00045b7800501361f9c4d28097015a306c62080371685025e00183c3061e387c84b8c3f0492043c04b89e101c60ed2056c0030136092c00280a38176111204fc17107ce01c204dc099000900464d38c2100222fd4051408180060c3c66786fb06ad0006000801a80e3000c1878359187e16a41ea8770805b000c21f883307da0c3c08586a503ae1e4c01683571a460ff4806402da30601c2008c9f701590006001809b000200140088195061e004e00186c1094a00b437d8c3f06ae04843cd847480230a2c00240018006026c00280b3018204443c387b3017a0c3c0008833021600bc25987cd258600441a18dd307d630fa008c887044a1cec0ac88f30031000600286d70fce269c4d28c750022308462780810ffe0aa40008551013e1194009805a80032c9c0008b188103184404040c1800a08ec00140bf81a61eaa05ec0b1000902ce3c384ec81370014757809a815b2c9c0568aee8137026c00d40a398ea490c0298af309162cfa04dc00501461fa44d78c7d241602c404d87e918ea0014108924300a60472058c003061e133c2f740af8aba2fec108812312a21502051c0a3003502b62458b208153100c2fa40a38b76001204dc265000902668c98734812f000c0828d0f24c500160028007006901f6001883300fa07742148d23098a37ea048c00322960a143dd4073900e31047a6406b80060c3c2b185850bae1e2c1dc834280a7001c02940698006092c23f83f5018605dc1a34067878637ec4048645080d00ce003904d0716412200bc20b006605341a04015800e00bc55b8b4f16b21ab45b78a170cf2024458983a11d060a9c006926703322d8484c845b0e96079429688a5124e0d0410b400d800602440354005802e00345928aff002a000c5a78b590fce269460d8b6f000a06b4033400580062d645a786ad0fce26b45e289a5183622f461b89a71842) (ReplayFast.packedGroup 6 0x1c00181eb0c92182c0d2877f0f021d7c3ae8011002620244e489cf189e25741698c108027001c001834d003a072c6c840118002000c00381a50ebe1d7400889c9139e313c4ae86db003e0112008c003000e1d743af8e59101205d41e0834d1382072c4ec400980020694004800d8002009c0014009806a018403f855d05fa023c20e80810f1612fc39d8e6300590016000800501b220cc0064005800a002400080d8801f011c00a83cb232a10ac01e400580060044007801b006a001403b80811bf601cc20d80588023000400780d9006a107404080058f160012007c00f00020694125801100620a5a008c7490005003e0008003006a0694030841d00be009a003c0010561000e13080018006003c003800100de034c044400f801e000c0008015143a00aa007c01316b200440078b6100262d3c3568b6f00020dac04e89ad134a2f1460d806c8023004c5a78b590d5a2dbc000836b05f206b41f087e5182e06bc4d689a50a0e2f1460d8839024d003e001800f1066004200cc8330042005401140118002005402e802a801f1ecc38f801316de000c5928b43013a16d400740038006004c0148b6700862d3c000805b214d000e0008011007a000c000401180260044014800116de06b402586790d0200f4012808500c218dc0464011802600a400c800116ce00448f0401980022d6401f803d002a092c21280490b0e02140b384d51b92008400c403f866a000400a800704da0f841e1803f1ba21002014c029012e01040214029812e000403180290026025c5b79267006e012a02ec3cb03d1012e0098e43168500a6000803d0002005404b8025010a00a40258068809300941cd8049090900ae0038001232a00ec06988870055016e3608025010a025202ac6c1002a0172020c001002a001c0128705010a018402d82fd00ce01040da85e7106610ac0cb4051811602ca022c00b0519004e0098043800200f600a803b110e01ea009c0130035008e17e803d087500861e682910105004e0008015004a004c03c805100460f2c0228129232a368c7168399004213cc2e74003804a2a7419a8015010a0444021806f00061b2c2a480208097000402d802500c2021400a855d000e015423f846b009637441b38c830806179a04bc55d000200546ec80038a1a000a04ac9690005024e18d8002811b0b44001408b8556000a044c19f0005021e0ec8002810b199400140838e9e000a03ec6ef000501ee69d800280ef161400140739b2e000a038c59b000501be621800280d30dfc00140678ed2000a030c0a10005016e4b2800280b303440014051a2be000a025ccef0005011e6f88002808b0eec00140439d4a000a01fcb8b000500d6187800280570d2c0014029868a000a012c311000500561d980028027000c10f81c080231424001400f8002002600183ed07660c440154007a0be0006003803500120054000800f012200540048001001e000c00a80110fca269460d89ad178a00240ca9243061e3c1c1e191ef100e19143b38013016a460c37b401380060054921830f1e0e0f0c4038073056e0fb42be8b908023000c00a9243061e3c1c08d8585078648342d3400f804a06441b282528013002400a800f0022004c6e4401180121f944d28c1b000645d41e1830f229a0a2c00890df1d0d0026004801522fe024401480031c6e1f944d28c1b135a2f144d38c81061e093c20e803f0102029427b8047037201641398da300862d645b78b4f162606b417c8e8307c230dc84c81af0661010e71b8c230fca269c640867f144601140218a60808b18442a8848b1c1a2d2a021c00309ae10842148427017e0b72014c003002a0024048830f0aba3a94050807f0c6e03740dc805904e616ac16840098006002400a9243061e45d48a683c30fca269460d88070ece00468c182be801f15c48f14009801e002400a800300b206e4139924304b21f9463a89a7190219fc00883ef061e107404083e7005208f403383928053000c187841d014200a404940098006005492182590fca31d44d38c810cfe00448bf89a5183639644d68bc5189e11f4187824f083a020427b80091c6e0adc61b8239051a24440218b4f16ce06b42c086ad19622a141988d808087396436d81e301090046324805305f1003e001830f002a490c7838a050786368c04787e5134a306c40381ad0022003a020c7910a761f2a00ac015008200be001830f005e00dc022804d0f2211e432f8a991b4603440384041802a1ecc0008043008a01343c884791532368c0208b6f14362c04569805b164e0d9408d8465013d010600a8001008a012c0208024809b000c18785ee8083005402280010086012c04d804d047a1f9402080510786460c2f091ee80a3000c1878357212e30fc03382490241013613280148097000c1878f071c2a29e408d83c3049247bc6d1864522d9010e00180990aba028a012cad106ca2ada00ac001004a013455b836515a2012c028800316b22dbc5898037164a0bf441985f7021619e45a786ad061e2adc57f8a170f66107404084f7002a154407b8b6124ce1d343a58043196a34f422d822d04de081c7418e0512ce184c04a40438aa21ab44ba897b184224c448d849b06160c240778162802b00dc5928833169e2bfc3d98043126a24ec5f18bb712320052028c02500962c4c5ac8001009a)) (q (ReplayFast.packedGroup 4 0x1d743af87490432003430885510dae1ecc017804d00aa0ad427b81eb176a192449a893b184224e403a8131183623ec48c895700160d3448e898b101a177c342889b129e12e40e684131fa500360018001034a00143a480b1052d0026004800500e201f2004c001000a014406c40058002157c0048833000a003c00680150796021c01d919507fe100444380d30125003e000801901b10016000800f000a00340f580090002000c00381f9034a0aec10c85510c2219e435687b300ae024412282df040200447028899061624ec3ae8919002d003e00780088023000410c811f0489003e0328002801b00dc004c003000e000400281a503120ad4004836b004a0054007821909e224d44db875d0ebe00ca004c001034a00140c4800d03f21ecc0f58009002201ac0008007000608642a881eb056a192430581a50d5a080400980530e5a23f41b9831480230004003800303120ad410c8011048a1544324860b034a1ab401c8053040224e447e873d20922264184875f022500460008003000e06945da893900a5002600287b30012000415d8189056a07e4008804f040100460008003000e06940f586490c161ab400988050e5a1d7c3ae89cb1392273c1cf83a912d635ac497895d00f606ec98e8c9b0dba081c1ec8501181a384400840138002) (ReplayFast.packedGroup 1 0x1800105ad000e0008003000e002400280d9029e0b7c12288eb05763abc0c48787034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h61 h64 h91 h92 h96 h107 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3924,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 (R Z1636 u92 92) 96),(R Z2327 u125 125)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4000,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1803,Z2450⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨Z1216,Z4089,Z1216,Z1216⟩,(R u7 Z1971 7),Z2678⟩,⟨⟨(R u6 Z651 6),Z3810,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2154,Z2824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3940,Z876,Z876⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨(R u71 Z310 71),Z3481,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1842,Z2483⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3665,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z2005,(R u54 Z2701 54)⟩,⟨⟨(R u7 Z694 7),Z3840,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R (R u107 Z2217 107) u123 123),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3962,Z931,Z931⟩,Z1715,(R Z2380 u126 126)⟩,⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R u121 Z2525 121)⟩,⟨⟨(R Z576 u92 92),Z3733,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R Z1316 u92 92),Z4144,(R Z1316 u92 92),(R Z1316 u92 92)⟩,Z2048,(R u54 Z2754 54)⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1532 u126 126),Z2261,Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3978,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1768 u43 43),(R u107 Z2414 107)⟩,⟨⟨Z417,Z3582,Z417,Z417⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,⟨Z1390,(R Z4160 u126 126),Z1390,Z1390⟩,(R u121 Z2098 121),(R u54 Z2775 54)⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,(R u91 Z1573 91),(R Z2299 u61 61),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3928,Z847,Z847⟩,Z1640,Z2331⟩,⟨⟨(R u7 Z292 7),Z3439,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1037,Z4004,Z1037,Z1037⟩,(R Z1821 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z468,Z3642,Z468,Z468⟩,⟨(R u57 Z1234 57),(R Z4106 u114 114),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,(R Z2164 u122 122),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z3299 96),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z896 u114 114),Z3944,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1682 65),Z2354⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4023,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1848,Z2487⟩,⟨⟨Z538,Z3690,Z538,Z538⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,Z2019,(R u54 Z2707 54)⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R (R u107 Z2222 107) u123 123),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z939 91),(R Z3966 u114 114),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1721,Z2385⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z4042,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,⟨(R Z1320 u122 122),(R Z4148 u114 114),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2059,(R u54 Z2758 54)⟩,⟨⟨Z746,Z3882,Z746,Z746⟩,(R (R Z1555 u27 27) u32 32),Z2265,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3982,Z984,Z984⟩,(R u107 Z1774 107),(R u107 Z2419 107)⟩,⟨⟨Z428,Z3593,Z428,Z428⟩,⟨(R Z1187 u32 32),(R Z4061 u126 126),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1935 70),Z2623⟩,⟨⟨(R Z627 u69 69),Z3776,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4164,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 (R u107 Z2106 107) 121),Z2807⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1579 91),Z2303,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3246,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3932,Z858,Z858⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4008,Z1045,Z1045⟩,(R (R Z1825 u44 44) u52 52),Z2466⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3651,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u121 Z1249 121),Z4110,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),Z2692⟩,⟨⟨(R u70 Z673 70),Z3824,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,(R Z2168 u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z3309 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3948,Z905,Z905⟩,Z1695,Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨(R Z549 u44 44),Z3701,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1286,Z4136,Z1286,Z1286⟩,Z2028,Z2738⟩,⟨⟨(R u71 Z714 71),Z3864,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1505 u32 32),(R u107 Z2253 107),Z2858⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z953,Z3970,Z953,Z953⟩,(R Z1742 u114 114),Z2396⟩,⟨⟨(R u65 Z396 65),Z3555,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),(R Z4046 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨(R u91 Z1362 91),(R Z4152 u114 114),(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u57 Z2070 57),(R u54 Z2762 54)⟩,⟨⟨(R u96 Z768 96),Z3886,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1564 96),Z2269,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z999 u92 92),Z3988,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u107 Z1780 107),Z2424⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨(R u96 Z1194 96),Z4081,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1946 70),Z2630⟩,⟨⟨(R u6 Z635 6),Z3783,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,Z2124,Z2813⟩,⟨⟨(R u1 Z811 1),Z3912,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1621 96),Z2309,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3259 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z3936 u126 126),Z868,Z868⟩,(R u1 Z1658 1),Z2340⟩,⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,(R Z4012 u126 126),Z1057,Z1057⟩,Z1833,Z2476⟩,⟨⟨(R u107 Z507 107),Z3656,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4115,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z2000 71),(R Z2696 u114 114)⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R u107 Z2201 107),Z2843⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z925,Z3956,Z925,Z925⟩,Z1704,Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3512,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R Z553 u44 44),Z3710,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1294 u58 58),(R Z4140 u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2039,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,(R u107 Z2257 107),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨Z965,Z3974,Z965,Z965⟩,Z1746,Z2410⟩,⟨⟨(R u65 Z408 65),Z3568,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),Z2607⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,⟨(R (R (R u91 Z1372 91) u92 92) u123 123),(R Z4156 u126 126),(R (R (R u91 Z1372 91) u92 92) u123 123),(R (R (R u91 Z1372 91) u92 92) u123 123)⟩,(R u57 Z2083 57),(R u54 Z2767 54)⟩,⟨⟨(R u96 Z777 96),Z3898,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1569 96),Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z3994,Z1004,Z1004⟩,(R u107 Z1789 107),Z2435⟩,⟨⟨Z446,Z3613,Z446,Z446⟩,⟨Z1202,Z4085,Z1202,Z1202⟩,(R u7 Z1962 7),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1442,(R (R Z2140 u44 44) u58 58),Z2819⟩,⟨⟨(R u65 Z828 65),Z3918,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1628 96),Z2320,(R (R Z3103 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),(R Z3925 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1637 96),(R Z2328 u125 125)⟩,⟨⟨(R u7 Z285 7),Z3433,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,(R Z4001 u114 114),Z1032,Z1032⟩,Z1806,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4102,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),Z2679⟩,⟨⟨(R u6 Z653 6),Z3811,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),Z2156,Z2829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3941,Z882,Z882⟩,(R u65 Z1676 65),Z2346⟩,⟨⟨(R u71 Z311 71),Z3486,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4018,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1844,Z2484⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3666,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1270,Z4120,Z1270,Z1270⟩,Z2011,(R u54 Z2703 54)⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R (R u107 Z2219 107) u123 123),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z933 91),Z3963,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1716,(R Z2381 u126 126)⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R u121 Z2528 121)⟩,⟨⟨(R Z577 u92 92),Z3735,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R (R Z1317 u92 92) u122 122),(R Z4145 u126 126),(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,Z2049,(R u54 Z2755 54)⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2262,Z2903⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z976 u52 52),Z3979,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1769,(R u107 Z2415 107)⟩,⟨⟨Z421,Z3585,Z421,Z421⟩,⟨Z1170,Z4058,Z1170,Z1170⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z619,Z3769,Z619,Z619⟩,⟨Z1391,Z4161,Z1391,Z1391⟩,(R u121 Z2100 121),(R u54 Z2776 54)⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,Z1575,(R Z2300 u61 61),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3235 u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3929,Z849,Z849⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R u7 Z293 7),Z3441,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,(R Z1822 u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z469,Z3644,Z469,Z469⟩,⟨(R u57 Z1235 57),Z4107,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨(R u70 Z667 70),Z3818,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,Z2165,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3300 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z897 u114 114),Z3945,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1687,Z2355⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1849,Z2488⟩,⟨⟨Z539,Z3691,Z539,Z539⟩,⟨Z1275,(R Z4133 u114 114),Z1275,Z1275⟩,Z2022,Z2712⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R u107 Z2250 107),Z2855⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨(R u91 Z942 91),Z3967,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1724,Z2386⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,(R Z2537 u114 114)⟩,⟨⟨Z584,Z3745,Z584,Z584⟩,⟨(R (R Z1321 u92 92) u122 122),(R Z4149 u114 114),(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2060,(R u54 Z2759 54)⟩,⟨⟨Z752,Z3883,Z752,Z752⟩,(R u96 (R u91 Z1561 91) 96),Z2266,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1775,(R u107 Z2420 107)⟩,⟨⟨Z431,Z3595,Z431,Z431⟩,⟨Z1190,Z4062,Z1190,Z1190⟩,(R u70 Z1938 70),Z2624⟩,⟨⟨(R Z628 u69 69),Z3778,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1428,(R Z4165 u126 126),Z1428,Z1428⟩,(R u121 Z2107 121),Z2808⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1615 96),Z2304,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3933,Z860,Z860⟩,(R u1 Z1653 1),Z2336⟩,⟨⟨(R u7 Z297 7),Z3454,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4009,Z1048,Z1048⟩,Z1828,Z2470⟩,⟨⟨(R u91 Z503 91),Z3652,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1251 121),(R Z4111 u126 126),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1994 71),Z2693⟩,⟨⟨(R u70 Z674 70),Z3825,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R Z2169 u122 122),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z3310 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3951,Z911,Z911⟩,Z1696,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨(R Z550 u44 44),Z3703,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1291 u58 58),Z4137,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2033,Z2742⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1508 96),(R u107 Z2254 107),Z2859⟩⟩,⟨⟨⟨Z164,Z3341,Z164,Z164⟩,⟨Z956,Z3971,Z956,Z956⟩,(R Z1743 u114 114),Z2398⟩,⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4047,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R u54 Z2560 54)⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1365 91),Z4153,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u57 Z2072 57),(R u54 Z2764 54)⟩,⟨⟨(R u96 Z771 96),Z3895,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 (R u91 Z1565 91) 96),Z2275,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1001 u92 92),Z3991,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u107 Z1783 107),(R u107 Z2425 107)⟩,⟨⟨Z440,Z3606,Z440,Z440⟩,⟨Z1196,Z4082,Z1196,Z1196⟩,(R u70 Z1949 70),Z2636⟩,⟨⟨(R u6 Z638 6),Z3784,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,Z2126,Z2814⟩,⟨⟨Z814,Z3915,Z814,Z814⟩,(R u96 Z1622 96),Z2311,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3260 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3937,Z870,Z870⟩,(R u1 Z1659 1),Z2341⟩,⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,Z2477⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3658,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4116 u114 114),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z2002 71),(R Z2697 u114 114)⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,(R Z1479 u125 125),(R u107 Z2203 107),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z926 91),Z3957,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1705,(R Z2376 u126 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3514,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z562,Z3712,Z562,Z562⟩,⟨(R Z1295 u58 58),Z4141,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2040,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R u107 Z2258 107),Z2890⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z972,(R Z3975 u126 126),Z972,Z972⟩,Z1749,Z2411⟩,⟨⟨(R u65 Z409 65),Z3569,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u54 (R u6 Z1915 6) 54),Z2613⟩,⟨⟨Z612,Z3761,Z612,Z612⟩,⟨(R (R (R u91 Z1373 91) u92 92) u123 123),Z4157,(R (R (R u91 Z1373 91) u92 92) u123 123),(R (R (R u91 Z1373 91) u92 92) u123 123)⟩,(R Z2086 u43 43),(R u54 Z2768 54)⟩,⟨⟨Z778,Z3899,Z778,Z778⟩,(R u96 Z1570 96),Z2283,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3997,Z1019,Z1019⟩,Z1795,Z2437⟩,⟨⟨Z450,Z3620,Z450,Z450⟩,⟨(R u96 Z1204 96),Z4086,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1965 7),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3791,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1629 96),(R Z2323 u125 125),(R (R Z3104 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z840,(R Z3926 u114 114),Z840,Z840⟩,(R u96 (R Z1638 u92 92) 96),Z2329⟩,⟨⟨(R u7 Z286 7),Z3434,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,(R Z4002 u114 114),Z1034,Z1034⟩,Z1812,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,⟨(R u57 Z1225 57),Z4104,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),Z2680⟩,⟨⟨Z656,Z3813,Z656,Z656⟩,Z1455,Z2158,Z2830⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z3297 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z894 u114 114),Z3942,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1679 65),Z2348⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4020,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1846,Z2485⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,⟨Z1271,(R Z4121 u126 126),Z1271,Z1271⟩,Z2013,(R u54 Z2704 54)⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R (R u107 Z2220 107) u123 123),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z935 91),Z3964,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1718,Z2382⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4040,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,(R u121 Z2529 121)⟩,⟨⟨(R Z578 u92 92),Z3737,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4146,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2051,(R u54 Z2756 54)⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1549,Z2263,Z2904⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z977 u52 52),Z3980,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1772 u43 43),Z2416⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,(R u54 (R u6 Z1924 6) 54),(R Z2620 u59 59)⟩,⟨⟨Z622,Z3773,Z622,Z622⟩,⟨Z1395,Z4162,Z1395,Z1395⟩,(R u121 (R u107 Z2102 107) 121),(R u54 Z2777 54)⟩,⟨⟨(R u1 Z795 1),Z3904,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,(R Z2301 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3236 u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3930,Z854,Z854⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,(R (R Z1823 u44 44) u52 52),Z2463⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,⟨(R Z1237 u27 27),Z4108,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1988 71),Z2690⟩,⟨⟨(R u70 Z668 70),Z3820,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R Z2166 u122 122),Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3307,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1693,Z2356⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4025 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1850,(R u57 Z2490 57)⟩,⟨⟨Z544,Z3696,Z544,Z544⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,Z2023,Z2713⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R u107 Z2251 107),Z2856⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z947,Z3968,Z947,Z947⟩,Z1730,Z2390⟩,⟨⟨(R u1 Z385 1),Z3547,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4044,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,(R u54 Z2547 54)⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,⟨(R u91 Z1359 91),(R Z4150 u114 114),(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2061,(R u54 Z2760 54)⟩,⟨⟨(R Z760 u32 32),Z3884,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1562 96),Z2267,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3984,Z993,Z993⟩,(R u107 Z1777 107),(R u107 Z2421 107)⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R u96 Z1191 96),Z4078,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1940 70),Z2626⟩,⟨⟨(R Z630 u69 69),Z3780,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1429,Z4166,Z1429,Z1429⟩,(R u121 Z2109 121),Z2811⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1616 96),Z2306,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3934,Z863,Z863⟩,(R u1 Z1655 1),Z2337⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4010,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,Z2471⟩,⟨⟨(R u107 Z504 107),Z3653,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u121 Z1252 121),Z4112,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1997 71),(R Z2694 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),(R u107 Z2197 107),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3311 u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),Z3952,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1698,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3509,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1863,(R u57 Z2499 57)⟩,⟨⟨(R Z551 u44 44),Z3707,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1292 u58 58),(R Z4138 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2034,Z2745⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1509 96),(R u107 Z2255 107),(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z959,Z3972,Z959,Z959⟩,(R Z1744 u114 114),(R Z2404 u43 43)⟩,⟨⟨(R u65 Z403 65),Z3564,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R (R u91 Z1370 91) u92 92) u123 123),Z4154,(R (R (R u91 Z1370 91) u92 92) u123 123),(R (R (R u91 Z1370 91) u92 92) u123 123)⟩,(R u57 Z2074 57),(R u54 Z2765 54)⟩,⟨⟨Z772,Z3896,Z772,Z772⟩,(R u96 (R u91 Z1566 91) 96),Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1002 u92 92),Z3992,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1784,(R u107 Z2427 107)⟩,⟨⟨Z442,Z3610,Z442,Z442⟩,⟨(R u96 Z1198 96),(R Z4083 u114 114),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1952 u118 118),Z2639⟩,⟨⟨(R u6 Z641 6),Z3786,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1439,Z2135,Z2815⟩,⟨⟨(R u65 Z821 65),Z3916,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1623 96),Z2315,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3262 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3938,Z872,Z872⟩,Z1661,Z2342⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1839,Z2479⟩,⟨⟨(R u91 Z512 91),Z3661,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1260 121),Z4117,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2003 71),(R Z2699 u114 114)⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R u107 Z2211 107),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3958,Z928,Z928⟩,Z1707,(R Z2378 u126 126)⟩,⟨⟨Z368,Z3515,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R Z574 u92 92),Z3713,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1303,Z4142,Z1303,Z1303⟩,Z2043,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1518 96),(R u107 Z2259 107),Z2891⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),(R Z3976 u126 126),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1752,Z2412⟩,⟨⟨(R u65 Z411 65),Z3570,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4055,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨(R (R u91 Z1374 91) u123 123),Z4158,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u121 (R u107 Z2093 107) 121),(R u54 Z2770 54)⟩,⟨⟨(R u96 Z781 96),Z3900,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u91 Z1571 91),Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3998,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,Z2439⟩,⟨⟨Z451,Z3621,Z451,Z451⟩,⟨(R u96 Z1207 96),Z4087,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u7 Z1967 7),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3792,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R Z2142 u58 58),Z2821⟩,⟨⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 (R Z1634 u92 92) 96),(R Z2325 u125 125),(R u54 Z3178 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3927,Z845,Z845⟩,(R u96 (R Z1639 u92 92) 96),Z2330⟩,⟨⟨(R u7 Z287 7),Z3437,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4003,Z1035,Z1035⟩,(R (R Z1820 u44 44) u52 52),(R Z2459 u64 64)⟩,⟨⟨Z466,Z3641,Z466,Z466⟩,⟨(R u57 Z1226 57),Z4105,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2161,Z2833⟩⟩,⟨⟨⟨Z35,Z3298,Z35,Z35⟩,⟨(R Z895 u114 114),Z3943,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1681 65),Z2351⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4021,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1847,Z2486⟩,⟨⟨Z533,Z3689,Z533,Z533⟩,⟨Z1272,Z4122,Z1272,Z1272⟩,Z2016,(R u54 Z2706 54)⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R (R u107 Z2221 107) u123 123),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,(R Z3965 u114 114),Z937,Z937⟩,Z1720,Z2384⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R Z4041 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨(R Z579 u92 92),Z3739,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R (R Z1319 u92 92) u122 122),(R Z4147 u114 114),(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2054,(R u54 Z2757 54)⟩,⟨⟨Z743,Z3881,Z743,Z743⟩,Z1550,Z2264,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1773,Z2418⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R Z1184 u32 32),Z4060,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u54 (R u6 Z1925 6) 54),Z2621⟩,⟨⟨Z625,Z3775,Z625,Z625⟩,⟨(R (R Z1396 u27 27) u32 32),(R Z4163 u126 126),(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,(R u121 (R u107 Z2104 107) 121),Z2806⟩,⟨⟨(R u1 Z798 1),Z3905,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1578 91),(R Z2302 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3245,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3931,Z856,Z856⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4007,Z1043,Z1043⟩,(R (R Z1824 u44 44) u52 52),Z2464⟩,⟨⟨Z474,Z3647,Z474,Z474⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4109,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R Z2167 u122 122),Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3308 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3947,Z902,Z902⟩,Z1694,Z2357⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨Z548,Z3697,Z548,Z548⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,Z2025,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3863,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1502 u32 32),(R u107 Z2252 107),Z2857⟩⟩,⟨⟨⟨Z162,Z3337,Z162,Z162⟩,⟨Z951,Z3969,Z951,Z951⟩,Z1741,Z2392⟩,⟨⟨(R u1 Z386 1),Z3550,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4045,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),(R u54 Z2548 54)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,⟨(R u91 Z1360 91),(R (R Z4151 u114 114) u126 126),(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2064,(R u54 Z2761 54)⟩,⟨⟨(R Z763 u32 32),Z3885,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1563 96),Z2268,Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z998 u92 92),Z3987,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1778,Z2422⟩,⟨⟨Z434,Z3598,Z434,Z434⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨Z633,Z3782,Z633,Z633⟩,⟨Z1430,(R Z4167 u126 126),Z1430,Z1430⟩,Z2117,Z2812⟩,⟨⟨(R u1 Z808 1),Z3911,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1617 96),Z2307,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3258 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R Z3935 u126 126),Z866,Z866⟩,(R u1 Z1656 1),Z2339⟩,⟨⟨(R u71 Z301 71),Z3458,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),(R Z4011 u126 126),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1832,Z2474⟩,⟨⟨(R u91 Z506 91),Z3654,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4114,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1999 71),(R Z2695 u114 114)⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),(R u107 Z2200 107),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z924 u27 27),Z3955,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1701,Z2366⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3510,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1105 u118 118),(R Z4030 u126 126),(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R Z552 u44 44),Z3708,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2035,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1510 96),(R u107 Z2256 107),(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z962,Z3973,Z962,Z962⟩,(R Z1745 u114 114),(R u107 Z2409 107)⟩,⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z609,Z3759,Z609,Z609⟩,⟨(R (R (R u91 Z1371 91) u92 92) u123 123),Z4155,(R (R (R u91 Z1371 91) u92 92) u123 123),(R (R (R u91 Z1371 91) u92 92) u123 123)⟩,(R u57 Z2081 57),(R u54 Z2766 54)⟩,⟨⟨(R u96 Z775 96),Z3897,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 (R u91 Z1567 91) 96),Z2277,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1003 u92 92),Z3993,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u107 Z1786 107),Z2432⟩,⟨⟨Z443,Z3611,Z443,Z443⟩,⟨(R u96 Z1200 96),Z4084,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1958,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3787,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,(R (R Z2138 u44 44) u58 58),Z2817⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1627 96),Z2317,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3263 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3939,Z873,Z873⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨(R u71 Z309 71),Z3477,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4015,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1841,Z2482⟩,⟨⟨(R u107 Z513 107),Z3663,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u121 Z1261 121),Z4118,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u107 Z2214 107),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z929 91),Z3961,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1710,(R Z2379 u126 126)⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4036,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,Z2511⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1312,Z4143,Z1312,Z1312⟩,Z2045,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1519 96),Z2260,Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3977,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1758,(R u107 Z2413 107)⟩,⟨⟨(R u65 Z412 65),Z3581,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,(R Z4056 u114 114),Z1158,Z1158⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,(R u121 Z2096 121),(R u54 Z2771 54)⟩,⟨⟨(R u96 Z784 96),Z3901,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u91 Z1572 91),(R Z2297 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3999,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,Z2444⟩,⟨⟨Z454,Z3623,Z454,Z454⟩,⟨Z1212,(R Z4088 u126 126),Z1212,Z1212⟩,(R u7 Z1968 7),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3803,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),(R (R Z2143 u44 44) u58 58),Z2823⟩,⟨⟨(R u65 Z834 65),Z3923,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 (R Z1635 u92 92) 96),(R Z2326 u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
