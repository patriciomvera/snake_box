import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2460611 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 5704884293) (lf 130857723248842)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 1695823) (lf 132507057660081)) (node (node (lf 84023517546408279781031942) (lf 16107233392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711606453) (lf 121510330671253) (lf 17249050865)) (node (node (lf 10551816850933027127318) (lf 119858847760436) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 9298010295745849426076) (lf 1004422578034032798) (lf 3424553))) (node (node (node (lf 73733) (lf 3539301) (lf 73733) (lf 73733)) (lf 1342097980676988962) (lf 56630151012419) (lf 16175177933)) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 16040845519) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 12483436602) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1531963) (lf 999917878962176150) (lf 3514795)) (node (node (lf 10805813401) (lf 139650191573046) (lf 10805813401) (lf 10805813401)) (lf 17114325175) (lf 13060754226330580041762) (lf 3506485))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 180324605132808) (lf 13503584177088541343790)) (node (node (lf 7748434236364146507923) (lf 16107044869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 6107603027) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 16912621692) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 1558295504352788506) (lf 3326223)) (node (node (lf 24741763391523) (lf 138552693194836) (lf 24741763391523) (lf 24741763391523)) (lf 17248542881) (lf 61029808365639) (lf 3277119))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 7449485359) (lf 5167996997) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 12080701492) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 14698569923) (lf 141304358887647)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 121510733455517) (lf 3522845)) (node (node (lf 1368103) (lf 16107044964) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 136904835915945) (lf 3260747)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 97926681115943859833552900) (lf 130857051963562)) (node (node (lf 1695919) (lf 57349) (lf 1695919) (lf 1695919)) (lf 11216124826914795126800) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 118208171532435) (lf 16912539772) (lf 118208171532435) (lf 118208171532435)) (lf 16711606441) (lf 972894631594852500) (lf 3187075)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 2883664) (lf 3162411))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (lf 11611234467) (lf 118211393151171) (lf 139104396091597)) (node (node (lf 1812127763) (lf 12482723845) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 663631) (lf 3080313)) (node (node (lf 14563877015) (lf 14362484822) (lf 14563877015) (lf 14563877015)) (lf 11584834534455804051498) (lf 119311441764505) (lf 3227913)) (node (node (lf 2885984291) (lf 12483067962) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 1859779) (lf 3424567))) (node (node (node (lf 237585) (lf 3457393) (lf 237585) (lf 237585)) (lf 11879686315) (lf 1486230763086635074) (lf 16175194287)) (node (node (lf 46732801122323) (lf 16912449541) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 5839151171) (lf 139104127525053)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 121510733439179) (lf 3195157)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 2105521) (lf 1612349146650951718) (lf 3391811))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 7315497029) (lf 62129856946225)) (node (node (lf 7822122132367603810436) (lf 12483354682) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036711974) (lf 46734814781461) (lf 140754603065534)) (node (node (lf 14832378013) (lf 117659019165736) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 139103053717661) (lf 3277089)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 136355080093864) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 954875284410613892) (lf 62129722662957)) (node (node (lf 270353) (lf 139269) (lf 270353) (lf 270353)) (lf 11879686313) (lf 14027448519) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 10201735192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2039989) (lf 47834326425623) (lf 3252619)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 23622975520) (lf 3178801))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 12550791339) (lf 963883583311200390) (lf 69826572574823)) (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 7583965261) (lf 17249018089)) (node (node (lf 50031738724379) (lf 1187940) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 119311374647448) (lf 3260685)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 55531981545509) (lf 3359035))) (node (node (node (lf 630813) (lf 3424627) (lf 630813) (lf 630813)) (lf 12685025453) (lf 14698520779) (lf 140203907735759)) (node (node (lf 46732801187861) (lf 1187847) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 102157552558725185994768402) (lf 139104060407996)) (node (node (lf 2214830107) (lf 117657945423896) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 120410684874907) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 131407143526599) (lf 3408201))) (node (node (node (lf 647175) (lf 3416479) (lf 647175) (lf 647175)) (lf 16040468655) (lf 15906480331) (lf 1657386792527724592)) (node (node (lf 47830433718291) (lf 14362402902) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 141304359002361)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 122610245099727) (lf 3457315)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (lf 15235375299) (lf 16040960171) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 6912794691) (lf 68726792429613)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 8855234388183685070992) (lf 14966972619) (lf 1859795)) (node (node (lf 1253401) (lf 12080783412) (lf 1253401) (lf 1253401)) (lf 1384601) (lf 188022327394326) (lf 3350935)) (node (node (lf 2214846489) (lf 126456051843126) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 6778806339) (lf 3375413))) (node (node (node (lf 581639) (lf 3211631) (lf 581639) (lf 581639)) (lf 3288703019) (lf 5436399685) (lf 69826572574767)) (node (node (lf 12013723795) (lf 819205) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 114912791199888) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 16107315312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 190221619183690) (lf 3211535)) (node (node (lf 12013887651) (lf 14227898452) (lf 12013887651) (lf 12013887651)) (lf 12819341489) (lf 1603336999258325028) (lf 3522875))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 14698504387) (lf 16040911023)) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (lf 12148170917) (lf 14295916691) (lf 210015244632126)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 990912328639266970) (lf 3162395)) (node (node (lf 774711505958748292) (lf 136354072559706) (lf 774711505958748292) (lf 774711505958748292)) (lf 5033746499) (lf 1044962122311188646) (lf 3539273))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 14832738501) (lf 132507192074417)) (node (node (lf 47832446984211) (lf 1106020) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 121510330785941) (lf 17249067257)) (node (node (lf 4228128799) (lf 100067638165556) (lf 4228128799) (lf 4228128799)) (lf 16980091053) (lf 140202699612319) (lf 3227943)) (node (node (lf 127004935774371) (lf 139654620758136) (lf 127004935774371) (lf 127004935774371)) (lf 6778560579) (lf 16040878283) (lf 3473751))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 6778626117) (lf 130857723248810)) (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (lf 62125695688745) (lf 5436465227) (lf 141303419314385)) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (lf 1499305) (lf 990910679573217476) (lf 17249018097)) (node (node (lf 10805829787) (lf 12080414772) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 1144036915530088606) (lf 3457321))) (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (lf 1342104577880981547) (lf 56630687883331) (lf 16175177901)) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 14227767313) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638710399003) (lf 972895731106496662) (lf 3547567)) (node (node (lf 725166411895472272) (lf 116560715481146) (lf 725166411895472272) (lf 725166411895472272)) (lf 17114325167) (lf 1892579) (lf 3522869))) (node (node (node (lf 2751668233) (lf 3375473) (lf 2751668233) (lf 2751668233)) (lf 4094009381) (lf 180325276237832) (lf 16175194343)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 5704933443) (lf 208915598770236)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221098) (lf 122610379350227) (lf 3358995)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 1548465) (lf 1612349146651181126) (lf 3309887))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 7315497035) (lf 9372026984762097385646)) (node (node (lf 117110136316053) (lf 12214255623) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 14698569875) (lf 141304358887615)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 139103053766861) (lf 3440927)) (node (node (lf 30239321546787) (lf 16643981412) (lf 30239321546787) (lf 30239321546787)) (lf 13356277955) (lf 136905372803241) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 117111747289283) (lf 1941613)) (node (node (lf 927837191354318982) (lf 1105925) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914660876304) (lf 7449731147) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 17046683655) (lf 118209782145171) (lf 118209782145171)) (lf 16711606425) (lf 990909030104334484) (lf 3195139)) (node (node (lf 14966579355) (lf 138550545711156) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 23622975520) (lf 3195179))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (lf 12550774955) (lf 127007486173379) (lf 139104396091565)) (node (node (lf 3422740499) (lf 12483338298) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 7583965263) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051482) (lf 136903762043033) (lf 3178765)) (node (node (lf 3422855203) (lf 126456320278586) (lf 3422855203) (lf 3422855203)) (lf 140200551866551) (lf 1859747) (lf 3473719))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (lf 11611234469) (lf 1486237360290627659) (lf 140203907735783)) (node (node (lf 29139004497941) (lf 16912523388) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 5839151123) (lf 140754468831452)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 855786745484361882) (lf 121510733439131) (lf 3227925)) (node (node (lf 55528357437477) (lf 131955757547606) (lf 55528357437477) (lf 55528357437477)) (lf 2105505) (lf 131407277777123) (lf 3227973))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 7449600047) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 7822230220957885309060) (lf 14227767303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1396149973036711958) (lf 186922681647172) (lf 140754602934462)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 995415378645057692) (lf 3359011)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 14161600707) (lf 136355549880488) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 116561924366468) (lf 68727060930637)) (node (node (lf 401425) (lf 1187845) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 14966989007) (lf 811059)) (node (node (lf 7896026202252887867526) (lf 11274616849) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148088985) (lf 188022327492678) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 23622975520) (lf 3211569))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (lf 12550758563) (lf 1035941177349128326) (lf 62129856897103)) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 7583965261) (lf 17249018073)) (node (node (lf 50031738740763) (lf 15435874321) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 136354006220952) (lf 3293453)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 630829) (lf 3473779) (lf 630829) (lf 630829)) (lf 15906250925) (lf 120410416439491) (lf 140203907735727)) (node (node (lf 83417800140907063963435012) (lf 1105937) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 14430150867) (lf 1153060608667254972)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 999920078253867210) (lf 3424537)) (node (node (lf 95119098552483) (lf 14630551642) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 11745452199) (lf 14027432133) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 14630469639) (lf 30238650343447) (lf 30238650343447)) (lf 12282388647) (lf 186922681532436) (lf 141304359002353)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 12685058221) (lf 140202699612375) (lf 3522851)) (node (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8338874188302428700867) (lf 15906660555) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 5839118407) (lf 13429734148748914294828)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 1466419) (lf 16040714443) (lf 1859763)) (node (node (lf 18143619768341) (lf 12214255633) (lf 18143619768341) (lf 18143619768341)) (lf 2039977) (lf 122610110881991) (lf 3416479)) (node (node (lf 2214830105) (lf 131953610063926) (lf 2214830105) (lf 2214830105)) (lf 12819325087) (lf 6778806307) (lf 3391797))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 5436399625) (lf 69826438291535)) (node (node (lf 14161207443) (lf 1089636) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 131955422757008) (lf 25502392428)) (node (node (lf 102815008792731) (lf 16643981329) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276715) (lf 190221619183642) (lf 3244303)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (lf 1564849) (lf 13134568224772871192612) (lf 3195197))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 981897982156300482) (lf 17114718415)) (node (node (lf 117108257235091) (lf 11274616839) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 14698602707) (lf 25636626494)) (node (node (lf 4093878293) (lf 136349643374616) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 999919527894007962) (lf 3195163)) (node (node (lf 810740302977712260) (lf 138553095848026) (lf 810740302977712260) (lf 810740302977712260)) (lf 5570617411) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 15906480325) (lf 141303419347177)) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (lf 1499317) (lf 121510599237829) (lf 17249067249)) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (lf 16980091037) (lf 140202699579599) (lf 3309863)) (node (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 16040878251) (lf 3490135))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 6778691653) (lf 130857723052202)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 118208171548823) (lf 16644104312) (lf 118208171548823) (lf 118208171548823)) (lf 1499289) (lf 8117540287063797563540) (lf 1157564759124410608)) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 1144036915530023070) (lf 3506473))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (lf 11745468587) (lf 56630687948871) (lf 16980484301)) (node (node (lf 3422724115) (lf 12214255621) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 1712209) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 14228267092) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064487963) (lf 999917328870719638) (lf 3383707)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 17114325151) (lf 15504007363) (lf 3359031))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 180325276221448) (lf 17114734831)) (node (node (lf 29138736029715) (lf 16643981317) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 5704933395) (lf 141304224653533)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221082) (lf 122610379350219) (lf 3391763)) (node (node (lf 55528088969251) (lf 119861129461846) (lf 55528088969251) (lf 55528088969251)) (lf 1548449) (lf 1612349146651181094) (lf 3350935))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 5436448837) (lf 1974385)) (node (node (lf 117110136348821) (lf 12214919222) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680279) (lf 8043744303020015894674) (lf 140203773386943)) (node (node (lf 14832345243) (lf 102265856147496) (lf 14832345243) (lf 14832345243)) (lf 12685107357) (lf 139103053766813) (lf 3178785)) (node (node (lf 56627600613411) (lf 16912449636) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 136355549880550) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 112163408068740) (lf 68727060930661)) (node (node (lf 1187857) (lf 1089543) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 17046757502) (lf 118209782210711) (lf 118209782210711)) (lf 1482921) (lf 990910679573102740) (lf 3219847)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 2883616) (lf 3244331))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 127008023044291) (lf 1135039063399170220)) (node (node (lf 5570224147) (lf 14227767301) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 7583965263) (lf 3080313)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3195149)) (node (node (lf 6644080675) (lf 131953878499386) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 59930162520133) (lf 3506487))) (node (node (node (lf 630801) (lf 3359091) (lf 630801) (lf 630801)) (lf 12684992683) (lf 13893214411) (lf 132507192058063)) (node (node (lf 46731190542357) (lf 17046683653) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 6107586627) (lf 140754468831420)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 121510733373595) (lf 3211543)) (node (node (lf 55528894308389) (lf 136353804124246) (lf 55528894308389) (lf 55528894308389)) (lf 1153025970829394080) (lf 128108608643271) (lf 3227975))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (lf 11879702699) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 186922681647124) (lf 1153061708313116862)) (node (node (lf 14832345237) (lf 11275108392) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 1135028616763637916) (lf 3391779)) (node (node (lf 56628003266595) (lf 138553901154406) (lf 56628003266595) (lf 56628003266595)) (lf 15235342531) (lf 16040960227) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 1630279) (lf 68727060930605)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 16174686381) (lf 16040730831) (lf 679987)) (node (node (lf 7896026205551489900678) (lf 11275477032) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16711590057) (lf 188022327492630) (lf 3293443)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 1859683) (lf 3244337))) (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 1035945575395639430) (lf 62129856897071)) (node (node (lf 12013707411) (lf 14630469637) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 925777) (lf 16712016089)) (node (node (lf 50031738707987) (lf 15436226662) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 136354006204568) (lf 3326221)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 1603340847750594628) (lf 3440955))) (node (node (node (lf 9887797121271134814212) (lf 3506547) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 13893198019) (lf 17114718439)) (node (node (lf 83418980732527781374738436) (lf 1187975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136010772) (lf 14698586323) (lf 2089087)) (node (node (lf 4093878299) (lf 10201366552) (lf 4093878299) (lf 4093878299)) (lf 68723570860077) (lf 999920078253867162) (lf 3490073)) (node (node (lf 99517145063587) (lf 126458467762266) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 12819226795) (lf 14832771277) (lf 132507192107185)) (node (node (lf 47830836387863) (lf 14630838362) (lf 47830836387863) (lf 47830836387863)) (lf 12282290327) (lf 121510599237843) (lf 17249067261)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 12685058205) (lf 122610245099679) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 139654083887216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 15906660523) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 6912860231) (lf 13429788193594314162220)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 14966972615) (lf 1728691)) (node (node (lf 13745439023113) (lf 12215001142) (lf 13745439023113) (lf 13745439023113)) (lf 2039961) (lf 122609976631495) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 136351656640566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17114325179) (lf 6913024067) (lf 3424565))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 180325276237892) (lf 69826438291503)) (node (node (lf 12013756563) (lf 15435874309) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 1728595) (lf 208915598770236)) (node (node (lf 120407194837147) (lf 16644186232) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276699) (lf 190221619118106) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 131955623329876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564833) (lf 1603340847750348836) (lf 3277117))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 1679437) (lf 17114718383)) (node (node (lf 117108525670547) (lf 11275395112) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995733) (lf 14430134467) (lf 210015244632126)) (node (node (lf 10478020867438799962132) (lf 138548666662936) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11658617006051033448476) (lf 121510733455565) (lf 3244315)) (node (node (lf 810742502000967812) (lf 139652607492186) (lf 810742502000967812) (lf 810742502000967812)) (lf 6644359235) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 15906611405) (lf 132507057856721)) (node (node (lf 84022336846697872777953286) (lf 15436144742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405033) (lf 121510599237781) (lf 141304224751857)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 140202699579551) (lf 3375401)) (node (lf 127005875314855) (lf 55530505150531) (lf 16040681643) (lf 3539287))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 55531042086981) (lf 129757540335786)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 11215841098488869093392) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 118209782161559) (lf 16912449543) (lf 118209782161559) (lf 118209782161559)) (lf 2039991) (lf 990910679573217428) (lf 3162371)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 1144036915261587614) (lf 3522857))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 98531217821735768159698950) (lf 16980484269)) (node (node (lf 5570207763) (lf 12214902838) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 5436465229) (lf 3080313)) (node (node (lf 10268893333) (lf 14362001425) (lf 10268893333) (lf 10268893333)) (lf 34638576115739) (lf 136903762043093) (lf 3178761)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 15504007331) (lf 3408183))) (node (node (node (lf 684626317392527492) (lf 3441009) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315365933) (lf 1663051) (lf 16175194319)) (node (node (lf 46730922074131) (lf 16644087928) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 6107619411) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 122610379350171) (lf 3178773)) (node (node (lf 55528894275619) (lf 14362116182) (lf 55528894275619) (lf 55528894275619)) (lf 2105533) (lf 1612345298024710182) (lf 3547567))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 7315529805) (lf 62129856946257)) (node (node (lf 6641530511650192507012) (lf 12482723847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 1744981) (lf 140754603065566)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 16980091067) (lf 139103053717709) (lf 3211553)) (node (node (lf 30239724216359) (lf 17046683748) (lf 30239724216359) (lf 30239724216359)) (lf 15235326147) (lf 131957033582760) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 116561454579844) (lf 62129722662989)) (node (node (lf 139273) (lf 1106053) (lf 139273) (lf 139273)) (lf 16174686383) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 6715326495144419672198) (lf 10200743953) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482905) (lf 1761367) (lf 3227907)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 23622975520) (lf 3309867))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (lf 11745452195) (lf 127008023109831) (lf 1957999)) (node (node (lf 82814444134824463330082835) (lf 14228168788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 663629) (lf 141303956185305)) (node (node (lf 50029859676187) (lf 819217) (lf 50029859676187) (lf 50029859676187)) (lf 11584834533905444192282) (lf 136354006221012) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 136351925076026) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 59930162520101) (lf 3522871))) (node (node (node (lf 368669) (lf 3391859) (lf 368669) (lf 368669)) (lf 15906218155) (lf 13758980291) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125460) (lf 6107586579) (lf 140754468700348)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 122610245001371) (lf 3227927)) (node (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 11879702695) (lf 14832738507) (lf 1657386792661942320)) (node (node (lf 30238247673875) (lf 14362001415) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 1531270608053633044) (lf 140203706269886)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 1135028616360984732) (lf 3424547)) (node (node (lf 56628540137507) (lf 139653412798566) (lf 56628540137507) (lf 56628540137507)) (lf 14161633475) (lf 16040960203) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 5839052867) (lf 68726792429645)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 16174686377) (lf 13893198023) (lf 203416228479026)) (node (node (lf 7896026205551422750854) (lf 12080021521) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711590041) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 2214846493) (lf 12214632502) (lf 2214846493) (lf 2214846493)) (lf 12819325111) (lf 6913040483) (lf 3309873))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (lf 1417261) (lf 1035945575865442438) (lf 69826572574799)) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 132505178595533) (lf 140754200363224)) (node (node (lf 10404224882845128286226) (lf 16107044881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 1794139) (lf 3162383)) (node (node (lf 12013854883) (lf 119860995244116) (lf 12013854883) (lf 12013854883)) (lf 1564861) (lf 1603340847750594596) (lf 3506491))) (node (node (node (lf 1286289) (lf 3539315) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 14698537163) (lf 16040911055)) (node (node (lf 86321931657363) (lf 10200743943) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 14295916739) (lf 25636626542)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 999920078253801626) (lf 3522841)) (node (node (lf 99517413499043) (lf 131956025983066) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 8781695141208057757862) (lf 3490121))) (node (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 15906513101) (lf 141303419363561)) (node (node (lf 47832447000599) (lf 819207) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 119311307530389) (lf 141304358969585)) (node (node (lf 2214846487) (lf 139649252048936) (lf 2214846487) (lf 2214846487)) (lf 16980091061) (lf 140202699612367) (lf 3211559)) (node (node (lf 88859811120685952352403462) (lf 138555109113976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5704818755) (lf 15906463915) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 32438613270563) (lf 6912925767) (lf 16980517101)) (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 16040714439) (lf 15168323762)) (node (node (lf 18143619768329) (lf 12482723857) (lf 18143619768329) (lf 18143619768329)) (lf 16711491737) (lf 999917878962176198) (lf 3482023)) (node (node (lf 10805829789) (lf 138550679928886) (lf 10805829789) (lf 10805829789)) (lf 12819292319) (lf 6913024035) (lf 3473717))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (lf 4094042157) (lf 1477224662940811272) (lf 13503521126143398363182)) (node (node (lf 14161240211) (lf 15436128358) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 5839167571) (lf 25502392380)) (node (node (lf 102814874558611) (lf 16912449553) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 1558295504352788506) (lf 3293455)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 2105535) (lf 1892455) (lf 3309885))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 5436448843) (lf 140203773452495)) (node (node (lf 117110136283283) (lf 12080021511) (lf 117110136283283) (lf 117110136283283)) (lf 12685058213) (lf 14430134419) (lf 210015244632126)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 11658900734477227884572) (lf 139103053766869) (lf 3277083)) (node (node (lf 810742502202318980) (lf 15435874404) (lf 810742502202318980) (lf 810742502202318980)) (lf 6644392003) (lf 132506789404841) (lf 3244363))) (node (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 132507057856689)) (node (node (lf 84023517438318590189256710) (lf 16107044871) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282405017) (lf 119311307415701) (lf 17249050873)) (node (node (lf 4228112407) (lf 117659824472116) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 1144036915530088654) (lf 3408169)) (node (lf 127005338427555) (lf 55531042021443) (lf 15235375275) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2460611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e42587d4973b19342e94b9b87c6140a5ccc2b1147d2e5e0f085da972b2ba458c4b9387121b6a5c8cad110b92e3e0ca858c971b1aec5c5cac710d92e263228a7a970b2e144624b8790fa205a5c2c003063a22625c1c6db17032a8c2894b7f90c21fda5bec87d0fe52dc625a8b7095f72a2c40b47418e8222f238fc81d0db21c7c44147c180ee0e4c173c73d107a1f02001c00301ee229417388c501da2bea3ddc86b0f752bee01280230d4e217438d879b05f62bec4504b4d8c3e1b2a573c41f0b85000e07682e7118a000c5a688a515ce0094011879b15f7224416888a905360e5c18182f9113a078457d4b4d85ce2314548c02500460a7456f400380062d34452474196ca22e2001c2e7118a228407986a710c61c7c3a08b7d0faa2a4457d81e700051d063a08b7d861a2272562c02700422b123a0c1eb15f51c6603b87190e812dee1c186da96f30d4c1954b778f361c6c4058b5696bf21f43e742e796be0b9a594c69b0c052abe0a4855a884f1fa4438880a85cf22c421382e6953b009c01184f2884f149c4568027004613cc3f787210f422abc2138311053a2282388c71b0fd213ca173c8b101da009c012802306220c1c45088a5053a2a744668b2905ce1c444568b7596ea0b42388c027004a00842698523082a0c6c44e871104252a7618888a1060e229414e8027004a008c54e88ad05a21e8439087ef153613bc45a84bd0ae6148254ec31111420c1c452829d153a1c7c3cf842696530c444508307114a0a745944b758f421c843f784f2953b134c2918415004e008454e4b7387c610ca5b8c7e90e36202c2c44b6f853a0b425b6c36d0da12dae0a4834a8f0f0ddc36747238e461e1a5b4c63b0dad1e06430878096cf2b1c40b4b65804e009455b4b638c522cca5b0ca030f392d7e07b8aae96bb18c45adc5970b852d662cb85c69543009c0108aa096af12d42c84b558b2e18c42e24b53856e0eac1a24b518af62d3e32f86e6969b0bec4504b4b8b1a2d2636b8ac71011162e2c58b47890611225a2c27901152d0e38e880c9683177435b4b3f882a170a59ec72110ca1a9a59dc5911673121c36b4b3790e21e6a594c02500460c4459488a0966b21c440c4b338c5601a2598c8130ea92cbe3528b2d8e3a217a3acc8690eb11d6e435875a96470adc5914b2b8c1a2a1a594c2d1164f2bd43cc4b258f3a1c7443986be96470d9c1a24b218c8a1ba258fc513091a1b5a58ec6370dad2c6e1b683449633009c0118b14962f196c3734b15897e13ba3c1c71f0f052c4e2b88b1188ae156a587c72510f61b5a586c64b0dd12c2e2b386ca960b2c143544b0990ba2c1e438886e960b217438d886f0d7d2a6e013802315352c0e29386b696031e94392877d04252bfe269852295fb0e745084afb804a00843e6c7cd04252be63538af790b62bd6392887b0db52bce1748af1955a1e92577ca9905992bb632286e695d711642ad47a38e461e8a574c7e915cf1c6c572c85d0d4d2b8e1bc806895c32b243534adf8d522174438879b05a12b762778adb8e421fba56cc4ef15af207442587ec95ab0b44569c7ef10261e82568c8710fd12b3e529879e95532aa42204acd8c622b2e35686d91593216c563c87d10f52b1625a844495872a2c42d4ac18b722afe53486a8957b217c4308846957715cc2924ab9883a170a55bc5970b712ad63ea884b10c52ace15d82b900391de642c87789563190c2ea4aaf860e22923d8c7250f612ab63928aab90b61aa2553c60b0dea1b2a448c29f1113009401182d08f9b2a9c3c1471188821f5c3c24427804a008c18882d11141000e44880270042000c44480770e761c443e686ad084e219422087d78e421f5a554c7d5154f1c7c552c8630d512a8e3fb886111012a8620f8440953f10942894a9d8faa110254dc4c109dd2a663548a6794ce1e6a54bc4b50b112a46013802115212a5637a8a9386ee1b32548c441090a1112547c29f06a60b32546c29d03d60b442e38799151721f44114a89880a16e2543c5970b6d2a16309861500a929c62378a709507134c293852094fb127c53e4a818466182253fc6430c1129f613e808a94f71bdc3734a798b4e007253bc4710ab129d643e877c94e70be4185811094e311c43654a6f8d3a0cdc2aa4a6d875e0eb40454a6b8ca21bcc3734a699032299e438885c94cb03ec07c8a0a94c70ba42e287ab14c3212c4144a5f818613b252ec0b90d3d296e1d7857d0ddd29661a281910aa9295e0a4855494ab0e6c1a24a538e3e2072528c0f705d5293e20284ea949b07ac1744a4b81ee033c28a84ed147328e43f94a4988fa1802523c6f50d9d29162fd869e94871bd43664a418be21b843664a3f8b461a7a51ec70b001128ee06484ec94731c943f34a378e4a1fcc2894a1b8012073c50d4a3589c6138400e4a338ac601a2518c371142928be15e82bf003928b6301860904ae11c40344a2b873a0d0a514c739144f0154512c70d0e591c1e3838008944716a422c8606944316a42d5801c943f034450ec0091437015438388690e55286643e87a4942f208c2e14a158c4e18940344a1388ae15dc2a94a1185620d841a24a0f87121b62506c45307e5282e0f781f11413002403b870b10d61ce2503c73900ed281635d8a038e3a21ca500c84d10fa216a4ffc3e707ca18024fec02b016605840a5807900d1) (ReplayFast.packedGroup 6 0x2f66352860d17b132d604d809915561c9443d86db07060f34659c34d160932be48e84d30a4e1adc6578523082a24c4652ccb3194a30c2659c87b11021c9438e886d104e1aec30689390bc6177448a89351963165c5f84caf8a4e134c18e8c84995b2a2c4364cab80f2235409380b1021d329614e809b01321b6c1c183cd06360d3448a86bf039a21e43d182cc993f31cc18f8c7d00fa01e42c28545193e329449e4ca98cd621ec653c87d108532964a289410e0624e4358831b194a21ec392886d1947328c35d4ca5923a01ec46a86d70db618bc3188389126a24842d185d515020812651c60d126132861588344993f0c7c03e80790b0a151c2a28c73123a31f44a08945077e0f1c353885b10ba1c9438d887b10de1b5c36d86bb0c5e0e243058921193b0d1434d860099372e2c35f4c7398e632661838c22992f1aec5c586d698e70c7c63e8941128a01f403c885b10ba1c9438d887b10de1b6c35f8383069a16142a382fb12320d4c6398920992b2f643524c9386a62c12648cb2f10e5323e3188c8d95c21b5a645c10b1441322604e809b0d6e177434589350c162e1c4984c87960e202a63ec52f00fa01e42af858498cb178448a431f98fa24e402b805b0ae615b4297831f18c929e600e8a7905721a7a333c6670b1131061c182e8863f134c03e88d500ae225c37885270d6e310448a831f062a0c242f08c850a462dcc21985090032039a642c07911aa016c44b810f003202c420685089883149c620820b0de2179c35b4c838c161b3260ac4151829310637885271272134c02b8897126212d41838311063a247448c8911039a0a740218c410f361c6c3e8844508860fd420a85090a4602c40734c418136026402d8897059a0b441a680c3079a1424372840d07ca28fc00d8c409903202c406871b0e3a1e6c3e982d1088a31e60618c7898ff18bc3744c7d80ae016c2b9856d18f71bcc60e4c7987ea14225c3c1cd150d20665c387a48a5f016c02b852f103215cc2b54819988a24944a28819127231d430f809d01361c04345862f0c8624d436b887b0e4a205c42d86a3127a178c366891512620ddc2028597123207342dc4c778bf60d2a63ac61f013a026c380868e98e70adc1a24c71813a026c34686c50d1131be04e809b0dfa31b62ee868c9033251402d80570ad6151440c8924989701ec02c801b0b52182434f82b70469206654b880910161c9438d887b0fd22064498840509d61a4436b85b50c5e18c43058c4a98d7168c49a4c69857208d2633c60b0b69319649e8c63952e2d0e5a186a298c321ec3928c5f90122a5a62ec0cf05a1316e2cb8c5983d6171262bc31b122931561748c539102314643087a8989f2204626c861104d2f3e5e786a8989724d4624c5a30c01311e30f86cc988b016c02b856e95d3055c2c6452f95d230e42974c43947224d2620c69b00f601643748609067608d261fc41f096a144c61ec7f318771c94404858898730c742984c378ff6204c3d64c2d8fea21c44274c2983d6245251cc4bf083e10142898a3909d529e646a88970b4a29e2574c925125230b449e8c29097e2ba448886a710b62174392871b0fe61fa46108c0d123a033c17d8918986b1b241e64ae98132025c09580c315d230325a1cb4310bd30ce1a686be985b24a44928c2d0fdf0c74488472185a21e8439087ef181930b61888c2d123130c61888918985f1fcc39288090b1930b625f80cf181a1f9c39287f30a2a03dc6074c2998522492615c6550dd130a60768929097e14543f987250fce13ac613c405126130965be885a98471aa449e40bf80f2015c05f814c984303dc28a4c1f8a2a2cf659e87fa9827304c16743ef80fa01ec02c86e90dce1b343658c1f066208d40dc81bb07de180260fc07d00b61814301854507e2116a60ec09d0136191460dc61f0d1530663178688982f12fc2754c158c5e170a609cb7d0f313046271814a981f0c1c48e4c0d897e13b2605cabf0b6d280634b8a010d51302610085da980f1bcc3664c0581ee2442601c2a505d5280e501881a980312d43354bff896a19c25fec41f0b8d2fee1c18389079a0d9c4904bf9880616d25fbc3f9082e11025fac4c90e0d2fce30586d097e307ac2e34bef8986131450e4bed85660ad400e4beb91a2224c04680c7019a287251ec527080a2492385c86b0e151c3638683ff147928a6514807697d308f43384be781ee145a5f2c0f705d9285e20f84b50cd6210c43e8a1697c70a741754be1897e24a25efc0cb059d2c560678b1497bb0a7c4904bdb8e5601525ecca0510bd2f5e1ce83cc97ab033c2764709880a16d2383c7090e0d2f4e20f851297a31a8c0678bcf90ca2b6c2764bcd819e0b3a5e5c4050b6a2b5c2754b1389b62c4a5e4c0770c7e1cfc403883e87df1a7c1f78bb90a921b2a5e3cacf0b6d1f6e43487da978b0f942368410978713542aa4b0b8e022f04571862916152f0636786cd0ad22d8a5dfc5970c8627aa5dec0b9021d2b8e1bd8ae29777193c0ff85d4977329c422d4b9d885e2e725dbc47908212ed6327868c97672ebc3158629146601a45d8c37b0d9d2ebe36586cd06f228ca5d6c04302492eae26d855b0aa6149405b8565029528ce2b28a3297530e843754aff8a522bfa5d3c6430ba52e9631786d697471c4442e4b3382d211f45994a91952222925d0cae909dd)) (q (ReplayFast.packedGroup 6 0x3466559869e9917225c46a8d191916149268cc595126a10542e18631199e251268ac17509b60c7c68a81070a4a10b451f8ab3912e23545594d1780f2015c15b82bb0295345638d86a10a69344e03c889711aa344634f8d0f89b6149408582b705722eac22c801c9a1b136c34f4d038b2e1834384471b82ea136c18f889711aa340c38d85210216343448c82af1a01343626d85210216250444b88d50d4a2174438886f197624845108d09856e1a7a53cc89711aa10b453c4d058c5e19aa38dcd03128205d418f8d050e3624d435184db0a3e10b442e885b10e221f443787a51a11342e20284f29a13168c076891d112e235435f834d1a12246465d829d12420bac5178383068632f411981030039342644b88d517da1a7a38dc91d1a0a03b4681894102ea136c18f851f1a122514352885b1a1621f431787a50dde1b9c1c182eb054a1c6c4904d0b882a332e66588629a13105448e86310d462174431885f10e2212c430886f1052220435f85c90db2283c1a681eb0706248448a8d07863232f2682c17509b60c7c2904d03863e05d426d855f124a1a8c431884b0faa147c20a8c27896a309c21e4cbd80f223540878bbd191302dc1a2471d8dea1bac1c1839d191105d602b805b02ea15aa355c71d05a105d60ba893d0d5632f2680ca210d3d33fe0e682d099fb1bcc32586e699f7107c67cc5130b86301653087f8955b2ab441146ab980a1aaa67bcac90dad30163808cf68d5705d449e8cf70d5630744a2417582ea0c7c67c8c05128a1b9c32286e70caa303e35b831b0bcd301667b8cf9063e30125fdcbfb181d2cbe04e809b165d30161888919060e247414e8bfb0db6220443087a905d630140768a8312512fee04d809917f533e637f8cf780ae016c2b64cf582562442679c09d0136182c678c6430d1133be0fc85d499db0abc34f4ceb90962122674c41f19cf12d421e4ce585621a7a671ca2f04692e463518b9109d53386269851e99bf107c5ad4cdd97021b5a66dcc3705d5334600b801b09c9326650c87e698df0bac53282e88e771cec03b4c698c8a1bb2625c4610891306e32a86e682eb24b418f805700b615ac2b681750a5a24f460d89450d52217c430880d152e326449c4c1b8a5a24f465e87010d57027404d86ab10be218444086d7165f18bc60d417582ea13d418f8911165e24f42938929098e33446258c690dfa027404d8935083e144c3fd8813110a306c5d2894498d3190c6374c4b928a131c03d8059112e235449c84b50b122034405881110c221c440987f71002221461085130a721b5c48e841f088e18bc49a85a318961a7c3048a2f18d1334629389290de21b9c3178655126a107c28987f91997212c4148c358b86165c4984b2f965e251448884f5063e332c49c86ad10c6217c42d8c351096218443e89290faa20343d28525096a105437a859308861bac08f8383199e0e74644891c99972cbc4a2831f19331bcc5764c3590b621f43f984c718423342597cb2f013a026c04c880d11022a5c36b86db127218bc1c18701186905d60768ccb128a3264468808d023214a449484c70a2a1fd43f987fb10e221f440988011012221429d858d0b121b6c36b815102ea2ce41358cd380ee1cf441e87690339326666580ed00f223546698929022a131c28a87f310fa216c64c4cd9860e24f266bc62f0d15334e293893d19a61c0465e4cd3928a24f404e809b01321a9c631885f1272218444086d70db618bc1c18c35986a1a2a666c389054a1b6c62982ea99970c7c6658921199a149c669893c99ab20342c94cd381da333c37a891d0dd60a941c18cc899a32474667c6f51751333649484c701da14543f9887d10122a5c63d893899970c7c1ce80bf817e1baa664caf105d532fe4328593148b204c408471b873a02fe37c8cbf063e1bbc38d8343068a332405f8a449993152c63ec14918fa1a7a663cb090d851c6e49e86f50e3532be34e845914460d042ad471b91aa225c517869d063e016c02b89410ada11642ad86a506822174511871b0c1632ba65fc31f11aa016c02b88970d8e32fc34e8a2f066e2bac2b64cbf8d8e0c7c02d80570ade15b426a8cbe998b08cc1a54cbf8dde1a7c63e81490ab617f41a54c7d91aa225c510471d839a2452297c4c718410c7e63e8cbf127a0c7c49c852f12821c741ce8921198632ec6184cc390de1c6c660c80b152d301618e8c0505d51c7663e8cbf127a0c1c48e86f9013602641e6831106360d3448c8915053a3304439871d0f3a0b340e6893099830d3429786bf128132fe18f8cbd98c624e265dc3530d7d1b9626a869e863f31f437d852f18fa0c7c3728928993f027404d8c9e8e4b2df440446e5928232ec48e86e501360264188830f127a244464880f7197a1a9c1a6885b079a1c941c1839d0f4a322660189208dcb250404e809b123232fc372839d0d1a1a2c490860b06a61b044398c910e3a24f440d831b0d6a322448a4cbf9976247448c829d1282026c04c83cd069a32f44368c910e4a24f43d2831b063a1ba448a89110c9603dc49a81eb05d932f604e809b19721b0a65dc3a1164132e630586450d1532d638d8caf90de1aea64fc6450d1914be18f852f00fa01e42af858094eb1a5c1098a75109931f618f8c7380fa01e42c3431f993e31cc18f8c7d128225142978caf196a24f265bc6310dad) (q (ReplayFast.packedGroup 6 0x1be44a2454b8c5e18c437389448a930c7c408881d02ea168c40887e90d3a225c46a8a350a92152c5af892109c602fc40d850f00f2251463a893918c22e4c36d891d070608045394b5f8466181c36483488fd305d4408855f1036168c05f850f063e1a7c3f484590ab6309c65786c518721ada3f4c931124a12fc2d1850f11aa01f421884050ba613ac32187e8965f225c46a8bec9023206c2d18175017e0c7c02b805b128215bc26a869f165e168c287807b00b2225c46a807d0862174c3218655127220444a24b2f8b46016402d84590ab6309c1a08caf14fe18b2565c6551915204654b880b102221c4409886f110a1aec56586d6940b183450247eb90c21faa517c3410d3d281620284eb140a1faa40dc9310bba24e440d89410c1a016402d862d0b4605d403d8057112e235425a856f09aa31c43178a218cd632d4422481b9262177405f81750abe249425f840509d61fa63f488711016206a40ec6f11835206e54b89388f532b5c2da471b8d76280c2db43b590c2206a05fc175063e01e444b88d51252136c38d893d0f522cbc29580bf0a4a0ed434f8d0f17790ed618f81751252136c3d4871b127a02fc292869b0b2a03b4597852b1222157c492889711aa288408580b11262247451e8cbd076a2a240df881d12320a7406782eb193213ca40ec7a90ba30ddc17043b5902e207443e884b0f4a1fb4275869505d502fe46a807d017e0fb42d18432817f1ea40ba892909b60c7c03d889711aa01f434f83b50ab6309c19e8341145e02fc21686091446187c33143b5863e05d449484db0f521c6c49e869f188a2474597809b013201ec03c8059112e235403e83e9086628bc2e8892116be31c436486c518360ed41e64b5f927212d446a807d07d210cc20a862f0caa25144988a0f147a21ec5af843c965f05d449484db063e147c290889711aa2cbc0858c451a011d4e4308752988b345c6228ab2965f0c7c0ba89290e3624f43d484db0a3e1054290855f165e2492642cd11110531161f4855a965f247403c88d50622246418e831b12222ef448a80cf0d3e16542d18931126a2a360e68a8c8f531ea438d893d1252015c02d85270add1ea6597891d128224a438d893d02ea136c18f852101da31146518919190a32ac4908cbb10e621843d48ce3128a2f8c1c18d078df21baa671c921197621cc43087a9123a0a741c482ea995705d418f892909b6148428f889711aa28bc1f18cab0a1132160ba8b2f063e24a426d8521188a225c46a8c8502063402665c7031681321626d8c850a41328e38d83111279322e37c86e698fb1a542764b2f8e36336253cccad0d751f5643087d28e3724a43ea86a312822174438886f0d7e0d3438d817509b60bec48c8cbb12420adc1cb8c7d06891c6e645894512821c6c49c8a790d4e027404d809910ba217c438886110de220435d86bf0c160d34345862f0e3a1b6253cc94114f21c6c353893910ba21c443786bb0c1605d426d807b00b2225c46a8cf30cee168c6384a79991625144a0817509b60c7c49a8a790d4a2174431885f10e2212c430886f1052203435d86bf1262091c1a6891d071224841c783910706234404688930b2e185c597863b00ee1ce4435872d00aa30d60ac858c965f24742e285c303d6105448a8d070a4929e653c80ed191625144a0817509b60c7c03d8059112e235403e85250d4e217442f887110c210cc437888107da1aec36c8acb8c1618bc6384a79926a2474352885b10fa1e9417782eb03d60a7448a830d12311f564948a790e3624e4645894502ea247426d831f186a147c29287d50e0225145978aca8f5f1f1c3d74c3582ea322c38d893909b617440ba8945063e30d4317861f126a105446a807d0d46218c42f884b10c220a444085c30b2a283c34f8433195e248261ac935082a05d43518863109620a465186c5165e30d2651c07b00b2225c46a807d18e216a42194c718d3e180430184590372338a2e8c17509b601ec02c889711aa10b42e8869f145e187c3218603037208d253cc17512521c6c49c84db063e29e42928ca3085a2acc34f85d18b9a17446384ca382ea136c18f88d500fa10cc1f68d1c94f324a438d89390216328c20a8a790e0224d45978ccb0d4d344653085c294f305d426d8a78994724a40ba84db063e042c03c889711aa28846884c8b8e3624e4322831f0e3624e45d5c6fb0dcd1c6e0ba871b0abe250459fc6a310ba21c44378ca28e3b0e0c1e6471b967e05d46228c8b0e361a8c42d887d0f4a1a6c26d831f00f601e444b88d514421c741da814906ce156c2ff83488e3b23542d185a902ea136c18f807d0e3a10cc292471d923a0c7c076871c967f05d46228c8b123a1c6c351885f10c22204431884b105232f42ca831f00f234644a286ef017e18bc2d185f9126a2cfc5d54d199a261b6268ac5ff0695344e3188c6a997b1a6c0ba889711aa0e0c65e8945071224841b383450292288265ec383063e1bd437547d5870624741c4892106ce04a465e471b82ea136c3ea869f063e05d426d852519161c6c03c88d502522ef205fc31f017d309e03c8057017a052a3eac415124a1a8c431884b0faa309a645c175188a136c18f8d150d46218c42588291916344c68c84db1a3b0fa42ad8d170d3d344e18f817509b6311468a86a310c6212c4148c8b09b6344a68dc0cf09e5) (ReplayFast.packedGroup 6 0x6ba34bc8570d2d1db642a86968ed7214434b4763909a1a5a3b0c8530d2d168640a85a089a31f9426843e18f920f820d7c771035d1d163b681ae8e871dbc0d7473f8ee606ba39ec76b035d06063b1818082bb1d840ae40af8e8a02ba39ac743015d01de39f80768e631cf403b40558e6a0152397c72f00a91c5e398805480131c5c00447158e2a0022389c71300111c3e3878008950316ac5404d398c6234e238dc60d0e35299601a8a64941700dc5054bb38e022eca561c59715850fbe37883ee9a470ae46914b1b85622c6a5ddc5a7177503fe01a80fe8513024c1444a7f8b4629fa145c09305150676048819c81ab008c06a428781260a1a0e8c02503a1040601a810081fb00d407e41f5806e07d20f9c03703e507de01b81f68813009c204404580420112069c02301a535be37f8d4088ef027423b4b7380822dca5dbc02f176d2ef601e8bbc886301042184435808210d221bc041086d10ce0208432881f00bc20744bb813a12ea25cc09d0971039e01580e681d300ac074429981360a62023c03b008d068e04c81a294fb010453e410f807a043a088c03d0221045601e8114822700f40894205807e081208bc03d022d03ae01580ea83bf00b40ef4209807e0822103c03f040d10460178410881b00bc2064413805e104a0eec02d03b9076601681d883b700b40ed415f8132057a5e2c02f178935b621785da85cf0c6c1734d678942124c34644958d0e1254347485f83c22bca173c9bf0d46217c430888105cd354e22b85a30cae1802173c2e7073a2dec4e14d43897a144a663c38315f1329e44086da9667115c2514a8589b6147a536ccc70d4d1e76430879c90df358c5e44849907e18fa414c16506891fce0c583448e73131c4da42e790de24944578d53137a0a5c3f9831b137e0c344be830313221ce417347f393820d9c1e686cd16661b3a3d2c6210c4601a23cdca150d991d5611583428e6f1cdc03b472d889a1802173c31b137e270c18c894f061a25f418189910d4e2194409875510b621f43f987a510be21844068863109620a4424885d10e21e6c437829d18fe23b449288af008e0c84105892311d61cb44de829714da26d407b82eb05da099c0f082e7150a0d3416681bf0436177c4dd841f194d2a161e68195024610ec28c4a6d8dd632f42bd8a6c8e5b0a744a78923115a12d4335866f0c1609046a382870f2621ac3968d431abe2a1265fc4b5197e1a8a437c30313220c6c4df8d53137a1bec38089c313820c344be8739992a1a8c42f886111021b5c351885f10c22204688885b10fa1e94406885d10e221bc39c84870b111ce614e8d631aca248c45688eb00ee1ce4435872d1acd35ae34484a50b11359e6b389b89ad3110c22283d10811359e30b861900a935961ad86be9ac709ac13482e89ac3168c2ed4d5f81960d6c16742e78b2214640cc841b05cd1cce02a88070e65357626385129ab71a442da4d59883e355e2e18d558d22144a6a9c31b18c626fa61dc5350a4121ee61d887a986f0a7407b82ed186e14626a8c6bf1a9f2c1c3fa4d2d9a5a19aa421c66f161e210a6a6c3db0b85352e2cb89b88e171c2c0044d49850e289602a8a250f252ca659483428f9721643e54d4784be09741744d45869a0d0a6a1c9c11a830d9c36647f790c21fdc28a4b8b97161af269fc24b068534f632a86ee9a7707bc2cf85c49a7318cc31a82e780ee0b9c1ca4d3784660d0a69ac2b10685322615f8c889a5f15cc377415f8306057c0d14ca79a5e170a411c66b194e208a699c45507e534c626389b69a5f1a4428b4d2d8d7a2c1c4224d2b86960d0c0b18a2c9a53182c3014d27850e01dc39b87909a4b19544dd4d2384020be2690c4d50abe1b3c5e18d1f8aa6095c0b18a7100d1347620f8d198d4e309428c4d1790e6203461a86be9a230e4436d4d0f8ad2159c0344ac38d4a2b0c2e3447788ee12e25e5c5971795340637b8b20909f213c34b4ce388721622531c1eb14c52d1601f8b448773187c32283b9180d32f632983ad0dd132be015802f0a1132ae4d189a7183b130452743b9983a1bdc37386e90af615f41dc4ca5853e0a744c74c9989a6149c28343b987460de41bd83b90116223c5b180690d9611d43454c1d8dee3072536c08b14da3262651c3b3193315f43754c8b839a2b3c5c34c75920a022a638c1630ab11cde4348736959f2b3c1664c45805605ac5b14c2d8d2e30b42894c43805600bc285472b82ea25042a489310e5624e43068941192a24f25d5c39d0ddd1cae49a872b128a0c7c53cc64b17551cae0ba89410a9224f4498808d11261a8c42e885f10e22184437880d11021afc35d85890b1a1b5c36d8159048e183430b8b3904d6015431f872b106f21a441b475180ee03f439e883d0ea105d60ba855f0a9202fc53c893c98730a7c1664bed89d62d7e56b85b894f324c44928a73897e28d62028b90904f0eac17c481d867a052a40dcc050a25152e37886e68a9305d42a5855f124a24c405f854918851fa643986c08a97152c49c831f017e15243f448118e061a3a3f4c941126224d42cb841f0fd2170c413886111021b5c5c489448fd324c449a809d013618bc53d89450e061a34183891d083e32922a5c549126a0c7c40886310fd2152a408c0bf0a9224d420f8931128218342a489350b2e29e42e147d38fa621844068a968fd3)))) (q (q (ReplayFast.packedGroup 6 0x166c29d8539026604d4385870f0fbe376c289876f110a1b6c36b838b0916281a6edc4890892100c23185bc86f71b2c367837b1429376643f8dcd97260c1c4c84dc79b8e23dc49789e7138e274c2638dcd15a21f1c2758c0d0a7614e406780c9026637643b78b7d110a202436d838b1b6937662898515091210e42c48809158e1b6c5c9838b0ea1373643f8b93060e265a6e3cdc7098237344bb8dc910fe2e4c18389629baf2e4c6e7c7c910fd37363508dbb1b99370614f82d11b8230e26ddc4c11b9e1fd440585130a2a16242c68b8502ee36ea6eac7eb149d36ee04a8039039a13046ea85990b36293c3f387f10f721e8c29d8539187204c409a845f1b75375604a81cd09820a7c3b5876d0d2e200c56d87a30a7614e46068c390262117c067834f1ba706746e8c7170ed1373e2608dc88fc3067422487e10ed1373626089d11b9221fc5c98dcb860e264a6e4cad1149d371e4ee896b138a12fc0e6892b11e622d46e1887f1726371618389949b870a7c5688b370f920b4461c85990b36370606880c9069e1c1c5ed8dbf880e13aa6dcc4491b631c3c3ef4dab90ba36962cb87c8972b0a7c0e686a7172a2e4442e885b10ca101c1ff8ad1166e1f245be8a45181a0b342cd85130b120344064834f0072025450e40d38dd6034a390c6551391034e06989bf118a25cc48189e313b226bc4e6898909820a7c390888110fe22143f5876b0f8e29146dc8c0c8e4326bc14f81cd1b1a0c144ad80cf0e41034e6de80d31346239c48f897b134e269426086a3191a217442d886515a21f1c5be8ac7148a303429d85390a2a1b6c2c480d1019236c2069cdbd1b4a0c14353885d10b621945688b370f8e2df45638a450db61b5c1c6838b01a60a7c4488dab12da259c48988db12d225ac2638dac9b571b5c59b8ad11b7e26e449188eb136e26d44a781cd098e144c16887c9091a03142cc8daa9b7f36fc06782d1039a30344e34dbf91ae243c6da89529b7b27e44f388cd1216250c4bb89b313a2270c4ee898d039a131c351829f10ba2e445688b370f8e1f2420383ff09da0b3429d859b0146054c6ddc34f143936e62cc859b0a7616340518153019e1c1c0998db78eca06726dac4c10b12163459c87310ed206740a881571b6714ec27687eb100536c60bd8137090609ac3ad8a069b5f236c44e89130db60e341c586a31b5b21744328ad10f8e1f2452284ed0a7614e42cc859b0b12028c2418a089b57166c50440d392fa237c48b898112fe130428984ed0b1a14ec28a848d02ae028c08d8a070e92034a6d4c7dd0891369e26385149b4b2b845c986db1322264c4b18979132e265425f829f039a1a9c42e8b370f8e0b34191853a9b470a941744da1844a18126cfc50907c6148a6cec57b0afa00526cdc2331a5536664628903127627c44ad858d0b12066c0cc8d97896612b45144d9581ee14626c0cd8112bd364e02182169b2301f403c8584834706140d14d8f83fe176a6c6c99d135e2e4c4fc4d8b84661e943014d898f4a18026c3c0890932361630488610469360e020803d0a4536064a68b93129535fe0c5814a9afb02142c24d7b896a010c2214cb193ce25dc4f78cb1134135e62bf84a10b0a02140c786630b9e148a6bbc0850b0d160e2d582b30d3d15fe2c180870afd35d6041807f0b0d19de33b867b0c0135ce26b85a90d3d35c60c78110822f063c08b4b238b4a174a486c00b001a0b02484c997111625e2482c95301ee2652480c01b0372116c30448fd8b5216ac00e48f991ea15b428148f58a1205b428148f1856a136434f487d863e157443e48ed8532094c124860291d30f94205888e91cb32ec35d860d130523862f585d491bb0d4c306888b16c21af246cc06502952356020803f0bb5234e3e485c711971444176488f8c022184316488b839a2a3a43ec5450ac22184034487182ee1cda435c40d0a0521a622c83f290c31804127860890b3072c543401d9186007242ac8b310a9214e457885290a3229c428484f9196213a426c8c71099212e467884a907b228c41e482f913620ba40ac8bf1029204e45d8812900f227c403480591562012400c8b71001215e1cb8b228117225c04547ff912e1ffa3fdc8950ff500ee014803a8063223401847c5803e1f12023c029008d011604780330089022e447808a802b005404540138026022a008c01101150076480801c90ab23c400e485391da0072428c8e50039213e484801c909b241400e484b921a007241ec8e1003920be46c801c902b23f400e481391f20072403c8dd00392016474801c900323d400e47ff91aa00723fdc8d300390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e47c591160072041c083003900f601e801c80ab1f1402a40098f8a002203bc80700ed1c5640387148e6320f43984717907a1c5a389c83d0e251f8641e87e08b4321642d0470f90b21c3a3bac8590ee91d3e42c874e8e9721643a5472990b21ca23f2c86b105d1f7643587dc8f1721ac3c5474990d61d223c4c8690f111dae430876a8e8721843a147c990e2213a1f0c87107c11d164388744815f21c405747c790e220023d9c8710f651d8e43e87628e7b21f439e473590fa1cd23dcc87d0ffd1cfe3e3873e82bb1f1c0ae47738f8e1ee23abc7c70ead1dc640988048edf204c3fd41af9096) (q (ReplayFast.packedGroup 6 0x34940698ddb05ea2b240e6829f0d4a217459b82cd10ca2914598885b158e218c3c184d30db62e4c1c1838d07160c8c08089db171e31e267ec5b9140e11a45134b8f853e0b341a6852912ba364c1408b8f079931e63e38c790d2214ea080c1cd166e0b341a682d109a6143c67e852919c637a40218d93018a084c1408037079a065459d81230e761d3c0804d798ad2285267ecb3705a2030c59a850907ea320c2de4cab966a07342cb8b870c6216e42348ce31903187402a883485eb2b240e6829f09a637b417a89f713da149c5a0831d13e6257425a80431902162217acdfb1956073414f852716062d0467e852709a62cdc63c82d10b2a030c64c85090ace103400d83e31b3e33840c78d790b0a176c04482f5040937b66f68e151b8e27da70acdfb0b2e073414f84d30a4e31e467ec87f0db60c1c67e4e13926623ec5144e11839a31e2692cd2513f531e659a8b370b7231e4168410789a614a408385209c1f13343e44e0d833a164a705c1e903ca2822704c4a50d15381e63189f29c0b12bc2c44e03832a0f32700c34f03920b326ffc4cf099a04cc5044de3897e378a213c42709d528de51b885a9bfb29142c44df98c622d265a48a969beb2a8c36b4ded97260e240f58dec98bf2df462f4ded98a6368a5c2c87f0dad170624f84308b4330844cd43dd8db60e2c1c686d70d221a9c42d886516fa29142898ce300720f742e0848d1b761cec0e185a0916f124425c40d38afe0c8406988b71593279445d892d92621c8245bc57f0642034c5c288b713b6262c4fb89cf12ea27ec26386a7039a37da45bc8b7116637d245bcded125a2b2445b4db9871a0e2c5144ac9853e131c3b1885b0d4e37ea496cd25159222de45b892d0e412b265648db89bef217442d8b370f8e2b1c6fc4ac99bf61a9c5648df69bf7231c49e87209bef07343488df7166e1f1c6fccdbb0db537de36d838d0dae165c34887f51016144c671848d10912e165c288b3139e37d649487209be7046c2c64b85970a22dc496872113b5289651282889be30a946e74b85970a37be4c58ded9232228c3904deb826a28725c2cb851bb725d46dcc89f1b6324543904b85853e131c35081cd1b7236c44fd86db11022e143b54db1853e131c6ed87c910fe36c26edc1cd0d422e146d8c6db1a492e162cd8599098e220443f83b516fe1f1c28985150a7614e401c8b85026a36c46ed4de99222226c3904db9853e131c6dc87630eda1e643b881cd098e36ea6f3c74b0e5d36e66dc89fb1bcb0e246e3c307133d36e60e684c71b722cdc3e38dbb9b7614ea6e0c4b5088536ee1918c389b73165c26387f5101621fc289851502fe338c2c484851092349646789450e41212601c838b0dae01dc54b884899fb0e24453891d0e41338e04a80910b2132ae45f89350e430dec2b48567091328541eccae30d99034e069838319560f644d189a9134e26c42608489146a26ba244c9a51346152c32a8a391355120e49680150022004c40043d987b2120c4dc89e3138e12fc353885d10b621945688b7d19c5120e24189b7136a25f44df84c7053e1a9c42e87c90e421b9a241c483139a25a4458892711de27144bf81cd09821222241c4bf090628d44c44483897e120c5cac8b511e624ac4b589d9039a12263538dc310b9120e14f84bf090625cc50084831b8e1b9a241c4bf172a36ea1ecc3d91372279445c88f71306271c4e9854b053e12fc6928ad10f8e1f2427684eb0a720f7c06484610912144c5be88090b12120c67e448989d6118427680c907be23dc45c848919f9349625f829f0fea202c28985891a4a1d8c3f384389a4b162424288f711720f7421c87e70f7214ec29c813508be33f667e859f1b7133f632a89de887310e427543d987060f644b389b7136a25f44e084c7053e152c39087630f9220243d383a113220ba40f589bb19fa293e54b89bc8e43165c69243d987b2273c4e2897f0a96130414f8a4f0fce1d8c2cb872087b30e0c25f83d9116a23cc495896b1302276c0e6829f0a9637843b186970fce1e6427583a107fe26546e081e30f5e0ba26f0c5970caa27521ecc4bf1bca262c2a58de707b21f241528ccf12f10f6646f88a1097e1fd440585130b12121452787e715b61ee429d8539026a0f6422f8de10ed9379e2cb86551309379625f86a1053e36ec4ba854b1b8e1db456d8dbc9b8f165c32a896e9b7b12fc5274cab9956371c6de86db11021fac5968dd51bca379c2638a4f0d4e26fa6f3c6a71399379635389e29bbf0a7c3e44dd58d4e27626e3cdc7138626e44b388ad11d626dc4da897d0db60734263829f110221fc1da8b7f0ed61f1c2cc859b0a7614e409a870f0fbe376c2894dc79baa271c4e889c50db613046e34dd5897e37544ee8ddf13a5375625f8dd513ce1b6c6f1c881110a1fac5bf8ce3948a13ac67185129bab12fc6ea898d1bbf371c36d4dd58d42375436d8dbb12ed375625f8dc79baa2202069c0d30dd6371c655c9b3135226946ef8ad11955377e4d189a70982247c47387f5101621fc28985150b12163436d86d7090a05dc13587310ebe377c29d88030fd632aa6efc1770152054409b4dc79b8e26346e4c97d130626042608dc91bbd37861558db89bbf21fc6eecb931bb30c1c4bc4dc7853e371c4e189b912ce26d40e689b7098e23ac49188ad1bb22cd43e387c90b32) (ReplayFast.packedGroup 6 0x1cdc50383fb1b862f3a1fdc0cd018e2f6c1fd870a8e1b2e3c3b185b905561c325c7c59b0b321c2a080c91911461222069c10101a625d44fd8bfb171e25726e1c4c3098a1c2a5c7cdc313ee389c067829f05a21e645638b8e9b87232449f89070d4e21746e189e49c5306d411a4e27839a27925fdcbfb063a27da712c87f0db52fee49f86a710ba2cdc4838119110e2194522885b158e389a069c101000a034c5fd4e19897e27426f4c763102e16da5fdc945119e1222496c73b0e9e37a407e40d397f60a7c4968e1901a61a9c42e886310b6219459b8783158e291444382d1019e389449788f71c4f2be41c6838b1c0338047114e25853e2cdc4448e211b8600cc01b82129c43023c049821681a7034c1c48e1913c638843cf87a114a62b6c70d4e23833a1632710c99d053e0b440678e1f860a256a069ce1901a61b6a70ec21d0c05386e20284eb0d222a22274c26104d2083a069c9e31276240c49e88c7118a0a7c440887f076a1e7406984e905a1386601281cd038607244f186a710ba216c4328b37158e2914443892f11ee2be41c6838b1bda2ebe353885d15a238622ddc3d70f9113a634884e90b76182c5d74e198e6e1cec5ed83fb1c2a1c3a6e1cb37166a0a7c0e687e11b85385626280c9179d0fee26183fb09d538063b287371bdb2ce42c44de9880a03242774dcd9bc61b5a5fdc92d1b9a386470a8de90a922fec36786db069a22043ce8c389bd338646f48b931bda38026f4c60b1bd20a7c440887f110a0ed43ce8a45111216dc3488ce31b86223450a4e198d9a1b2c1a683790a9230e45198799158e2e4c6f64e17880a16f26e6c1cd1b9a385645d89311c0337a450a4def863a0c1c4a54ded860e229a6f4c565176137960678ddb863a226a6e6c6cb0a921b343658379117628ca6e4cce31ba61632141c66d0cd60a0c6cb4dc5897e14526d8c4bf0ed524b644f89150911221e14f835101a20b3a080c0050202221c49689fa887f18bc6c9804304c2084c50381e1144e176c20184af082a10fa6d7c185079936b600a8011007d24b64e08975125a2792690c75b0f16088419680a30271347e2578cab80861112496c9f709aa1a9c42d8ac71726267c36b862f10ba2cdc5a38865148a2cd4464829f0642073468f82d106a2030c65589ed0b461a7c15c82bb109e116430088610c12182c11a85bd04060fd42ed8509060a10b42994887925a221a67ec60f096619aa593c1cd0b2e2e1c31e8cfc925b2c9c2af86cf069a37ec68f84d50abe310c4964d1f839a31ce54c8c3898e3182c1fa85bc972b07342de4b278abe13546218db08203001408089fb13ca2e3c4ba81cd053e2204442879d18a22914168858d1bca2c9c18e895c964f0a7c08d82eb1b8d04061908101128a1dcc4e141018202221a564c6cf0d96347c2aa4887915e2494244c37b0ac615942444101853e0c8426a855f0d9e1b2c3b981010abe1b3c1a68c7317862fec09686db00120caa3b9c55f0d9e1b2c12b84d5188634843b9816b00d229c42ac80b31afd1dce12b84d50abe310c285847b081a01a41f28c708203095c1a68c430a4e326428180c302d611ec03482cf17f62c9a002c101000a26344be88a111be245c4c08dc91312260c26086a310ba216c3e38ac70a761b6c099838b064e36b2004c773110d00160808005119a242c4a1897713862774260800913f21a9c42e89e701a707346e14009938625dc4a1890b119a0c744af84c1053e2b545ea81c303921f9c56887b90ec6202c29d85390b1204c409a83df08be2872002c10101a62b240028008968f0a7c700400595922d1c353885d10b621945638a45000a274c353885d166e2cd4350829f039a2e543f0c2d100e31a4427485b8800b1b6c1c5838d19c61f1c56884c1190636d429c84eb09da1634002807108c203443f04b47959226dc4e086a710ba216c59a8b370f8e2b1c36d89b9039a30e41a683230d9a182c29d86910b6d00265a389c113b627dc0048b8f9726371a004c4c11192241c14f888110fe22143f5876b0f8e29145ea85390a7604c409a8133001231e25a3cb47171d367e3188a0e971f2e4c5c78dc513b12dd606781cd080a2dd25c7c6db07160e345c789bf120624ec2608c831b6a20343f584eb1b0310144f14b8f8db60a7c1908dcd09822e3c63c8c8389820a7c0678bd50fce1fc43dc87a30a760c8c1674b8f839a2b54183831d1b012b560678ad517a92d1e4428a4510fe1f1c44087eb053e2e3c4df88c512062764260876b17aa14ec29c8131026a04cc4f1800987be166c38580090ece1f8c0ce858f08be2d1a5c7cb8f136e320c4e94d25898613143834c8391021fac641869117aa0c744a94c83839a22041da8a88971f22043f58b8f137213045ea8c79863a25525c7c1cd11021e7461c834d171e22043ce8c39069e0d4414f82d111122214522887f0d22166c2cc8c790a56338c69280cf1905349667188eb129e03143878589095e1cba63cc5970d2222043ce829f05a222244428a4510fe31e4067831d121e320e46b8dc298f326ec5a08a4e971f22041da8c830b6d2b2614f896712d62b244b98ae112da13046d74ac992d6259c26088db113a244c14f8ac90fce1ee456387630a7614e436d86d7026a04cc1ef838b09161cec4b6859b0e1d2b2618e84ed019e251a080c1011bdd0bd6267870e8203))) (q (ReplayFast.packedGroup 6 0x2e7c71986db1b82338c1c5838d1c551ed626a855f0aa62f0c3da81191c3a142c718c3e51c5b11b42064e1d82c202cc0734c4b8e02272a3dacb430f6a346462586a510ba219459b8a4511222d1c6da4d199a3223ba625c6db043e3464353885d10ca2cb459b8a451122312c7028e3098971b6c1c5838d053e312a3dac6db053e0c84287821f0d4a21744328b37148a22445a387b50a52338c46b8db49c0305842854dd98e0223fa6e0c03900663702641ca270f2639bc14480370429299e380899a8f6b13542af8c430a0e2f0c06181610166052c1678079069a2854368421f87121c0410f43d79c720cb210fc8f31336041c4e54139853e00143da86db0dae0e341c5813912ea244c46d896b12e6259c260870112e218dc73787dd17a20f5a09cc6db07160e34533821f0db6320c09c4a6794ce27044df8701137a1a9442e8865166e29145a388eb124622b46dac6db07160e3436b86370e621da414f8dd9189736dc1a882ce94cf1b6c1c5838d0dae0a7c53389f713b2240c49d870113e218dc73787dd07af13046da880d10161fac3b587c709d614e41eb8c4a94cf1a9c5338865148a338a6ecc19d1b2e164244ec41508851ed629b800506421ed45c98d8d12c6264448d8dd914cd1ed629b829f000a1ed436d838d071637644ba8913113a236c4b989670d4e033c380885d10ca25c459b8a45110e0b3c2c4834f1b2d376636d838b071a04e410fc9c1115a248c47589bf0d4e38cc380885d10ca26f459b8a4517be38aa09cc6db07160e3436b829f019e38746ec89f7118a240c38089f10c6e39bc3ad8e01069e07245a38ad50f3213146e187b1043e0cb402781389c03240c46280cf02323664700880c9bb3033c70e86a71bb221945228dec97bf0a7c1a88bde9c3b0254048808f0b2604943a9880c9c031fac3ce8bd51c5a0b426ecc0cf053e1a9c719885d10ca2b4459b8b3111220b440e183fb006a00cc09047b58f6a0c144a347b5800a1b6c36b838d071618bc6ec89c1124a22bc49188eb137e1c044de86370c621a9439b89bb165a1d942d187b49bb337646eec93b16872d0c6714dd994ce387a3dac29f0f6a20342c6819d029e0d440a88a151c3a0cb2533c6db07160e347198a670d4e21744328b37148a2244700858d0b12241c0ce87010ece23fc2598a2694cf1a9c533888695eb1c0446148f392ba1c044ac400591e600144c68af512fa25847348ddd110221fc6288dd89cdf0e341c58a069bb32c1c7378e7112fe37641838979054a2942738c527060e25e41c48da303d626145a088e5130d39be18e89489bbb23cc4c68ddd1cd139b659c848d088539ae30c88589cd323cc7348881165a1a8c4c44e6991e62624002898d122e237c45086a71cc721744328b2d160e291468b8e618db60e2c1c686bf0d7616246f6835508ce28a2579c1eb15e52bd66af89891bb22bd44b08d5f1312376435f86bb06aa0d5c36d8881076a1fac450891711be38ec4c14e5f9232004400a8013107939067028a269bb30e246ec4d5f8d4e217442d8865160e2b1c52286bf0d7637b41aa83571abe1b6a706cded0e6e393c3b284671c1938ee70d84050c2e07145f784ea9abf245c46f88a1071a0e2c5038a2715d3119c2c448f3800a222472f8976911300144448e2f19760e244398963165a1a9c6af488995d20014717817b1cc20e2c1c4838d053e0d4c4448c39168e0b3c0e188f3197621b443b87b9158e291471d823b018a338c7238e649c7732ec43b8a4510da2b1c7208db799c637b42c6873702ae36da479c38911e624ac4ca8e3f061638ec4a94e6187160e241c6829f06a6398465d887310da21dc3ce8b2d0f722b1c522888918722d1c16781c30d4e240c49d8e631ccf08ec0628e659bda16245038a270e16117c26685389cc7387c4ce4e61992627621efc48b07be28220bdc7a310f232ea054c17b015204e2574cae912ee001472fccbb10e61e7444589e69cbb12a420d844284cb05fc0bc8122844309941104a9995320b3a574c00515d238ba72dc013100d3966009884c9caf395443f4de79bce0352574c00507122ba44b18c931abf0c1c4b9423b9abe1e7468b41a9835208ec11040fd8a32144c05680fc9cab2c1c65d4ae995d20012729ca030d79394605084cb0a29393e5138ded140d393606185069c971d9c503819d09521642574ce3d07122ba4724c30712352ba61c485371c7e2ba471d8e47860e238a71dc353053e1e741678d5f1872070c5a38cbb10da21dc3d88ac7148a38ea71cc1c304412ba63ce8353053e0b3c29b8cbb10ee29147208ae9197621dc522886d158e1ec41c5838d1bda0d4c3ce8c3903860a7c1678b471c71391601180210006048208fc11f042d390e23584b89c830c7446b4e3f90e632ea71eccbb10e62cb471e86a7127538f665d88730f3a21dc522886d158e1ec45968353053e0b3c57486a706a630e40e1829f059e2d1c29b89031c770e2c1c6829f06a637b471ccd21140d38de3d08b31024138c61c5838d1c61346601c80351a32240a71ac4cb01521452718c6a710ba2cdc5a38a27110220343b38e31140d38ce54c8b469c632ce47064e2f99762bd657a886c9c5b070c6e14a3b898a28ea5c0c48d0a2504065c08b6881a710e42894005800a034c0804e2b9b2e1622713c9870c6226125fdc40508810406080898a87f7) (q (ReplayFast.packedGroup 6 0x3a8e26484170a2d3a8606282a3059d361634d8d849d3f004c00a803c9d3b00ac017850c9d37148c24e8b729d330fd42814e97812a023c2224e95898214ea726c1cd1c9a0b42749c0cf1531337631b841b19b93a4625f8c1e9d1f18343384e8d8c1a19aa419c73310653a2e43687b90a713a2635284bf146d3a1e5708b929d0b2b6c3b64e8387c61032740ce7f140d1c36077870c9cff2e3c3b14e7d87d2125c2184e7b96fe356273ccad309dd39de52987609ceb33ac3354e73806600dc47b81cd04250c8e04a832287170e2c738c6390db1388671081cd125d03f63a780fc9cdb00e401a85169abf085c661c21304ba0a22002c0051abe1c0c6614e699c7e399e72b8bdb1ccb184c35d4e5786ae1afa6ddcc610db5330e6c68dbb130e330c4724e41901a345c7028bda9c7f0d5471ec6150d7938e65bf87eb1b8a046c6064df38fd62dfc5228c0d1be63712719c589190f321c35d4d5f9b7636346af898c9c57098413482149c470d5435e4d5f9abe262270fc215042608f41444841908218fa6ddcd8d000a262c37f8d8d1b76262a6ffc0a1179d37be0f58da29bb3167c0f285c49ba338c42814dbb931200143808c63130d363600281071b1a324c4fc87031a3227d26c6c107000a27ec37f8d8c9b6f107c21e4db587ae10f26c6c10713f600143808d8c9b33105c3db4d8d820e32164fc87b598c627d239ac17f0e6908ee309866a820f08ec08380050e061ed468c897096c32d8416748d78c7610746428b688f6f13242894323812619ba11dc7b51cae001408387b50f6e08ec5c988d71b1a1b5c31b86db07160e3408387b50f6e001411d8353197621cc43688770f3a1ec45228ce30645363600281070f6a1edc11d87031a430c744ac423b8e0608ec68cca97190e32ea641ccbb16ef321c2c4423b853e08ec1a988ff118224dc4eb8e2f19760e341c5887310da21dc3ce87b9158e29141678a8f168e03140e18e648f6f041c3da87b71cae2dda625c0951b2d20ce419861a96ef2e4c6f743d796fa1f3a191ce6f0f160c8c2c6804f053e055c0a883d705a503f620a80fc94cf1a442dc47b78f6a395c08380050e061ed43db88ff11ba23da3dbc1070f6a001438185370db61b5c53388dd0c6e38fc3a9879d1c8a24bc54781c3168e0d4c14f82cf07160e3411d8e6f1b2e34846fe87b694cf38fc3ce888b13c11ed608380050dfe1c0c4f98c610f6923ce25f8512912312d4318866a8f6b2e4c3da48499092154a3dac3070dfe267a083c891020e24ec48188c512e60d4c14f87b513b238bc65d838d071621cc43688770f3a1ee45638a45151e0b3c5a381c31cce36da448cc93020d1ed671e8e2e887f12b422442f781a230320e4c58d0b1205dc0ce84b31ba1041e0838881165a072410fc6a713ed0726002810715c21c044428a45152e27c209cc38914a1047e098853a820f04e4190810713ee363470f83211b1a1b5c002870113e218c44f585a3118e25cc317821f087e276408f84d30d3e0aec15c82f711a9047e4f889cd098e22443da81c9050a2d1c3cf879916ee1e0c5be811f0a2922460cd8b7717bd1ed64e684c702321b6c481893b0dae27c431b8e6f118a0e2c1c68d97144e3664406880b0faa1f1c29c8461195510fe2d184d50abe1a7c2a982bb0572116446a421f8b461c0410f857f09a61a7c15d82b91122235210fc5a309aa1a7c15d82b9043e2352083cb93020e267c21f830512b910fe08389750d4e217459b8bdf10ca291471988c9127e241c36d843f13da2da4625443f8d4e217459b8bdf10c62e7c3c18e33119224fc48386d70db60e342d189e5039a010c736843e820f04e408387b49093062c2ac47b5800a1c044b886d70c6225bc2d18b9312c6244c31783210d4e1ed4479896b14ce134c424896894cf1b5c318896f0b462e4c4b189130c5e1a7c15d82b9100e21244b482f7885a149417b85da90932194522885b16fa1b6c36b86370c620e3426388490a2523ce26a855f0aa62f0c34f8459017a0ae440347b58b461c043da857f09a61a7c15d82b9100e224621685eb0ba51ed62d184d50d3e0aec15c8807043f11643048861046a080c470410782722e4c0028107043e1ed4352885d10ca2cdc5228891168e346446bc8d7060a238a3dac0050272041c10f8b9311e60c1453347698572117e2d5869e86471cc43b48e22843f1b6c1c586a71c6621744318865166e1f1c5cf8a4511222f7c6718e2b1bb2087c71c87b51cde289c2c4845f0a7214f41918dff038630e23dac6d7008639b210fc4d517261b6c53386a710ca2914671885d166e2f7c4488e330dae087c2ba85710f6a312e7208e6e8f6b18bc5b48701127227a42d1869f05760ae400e842d002a0f7610185da843f157c3538865148a216c5be885d166e1b6c36b829f1896087c2468b3b0a32046c16782d1069a0734368861f13c1087e2af84d50d4e21945228ce310ba2cdc5ef889110c62e7c71981191cde289c29984af0a060fd465541078db604e414f80050f6a320c083821f1c721a9c263885d0f922cdc3e383dd039a36ea083cb93020e1a9442e8865166e29144488b471a33338c6da410791ae238c0838d1899071b6c1c586d70d4e38cc42e886310ca2cdc3c18b9f148a22445ef8ce31c56010c7368e05190538e638089d69c571a9c42e8b3717be22444328a4510c6) (ReplayFast.packedGroup 6 0x1ba2014c8a7113e3b5c76d88b30016045c37a800f001a174441e829d1e6a213477c84bd0dd20e0c1d183a5011615dc2728029105e03dc66d8c20805300ac01483b70d9e13d41de812a9e6b0034005800f0ba220f414e8edb11661bd43748383073a3b646ed4edb8dea3b6a77cc8a71dae227c006800b001e174441e829d0dea0b5c34f86e90b2a0e8c1d2808b0af615dc4598801098e280276bc89f1dad3aa62608ea89daf1b9c006800b001e3b5c41e86f9109a1a9442e8b071df21bba793c0fb0a293be6007800d00161bd4427839d197622aa76bc2d7005600b41708ed7076e1bb21aec7170f7a0d7276bc2d7005600b41e382e0913f229c007800d00163be4793889f109a0e9476b88550afa1bac37a86fb109e3cce00e8bd911753cc621985249daf229c77c8f271dad3cbe2bc86ea9daf227c3178ed7001e0034005884d0d523cb642d8b7d10c629846ac489f874a003c006800b0df21bac2be88b3063a20bc61087fd0f5e03dc007800d00160c4441e829d05da227c0f58ed69d53033c7544f279df23c9c1d2800f001a002c37586fb003a3cb445d4f27801e003400585790afa3c9a796c00f001a002c37a86f9109e2f644264ef98cba3be2795c39d1e530d9c1a145d185ae00ac01685d09e4f200426388b29e4b0d841a14f0d84e20a6216bcf0d10ca2914007800d00160b5a791c38d0db53c866a3866e9e3f056c60642d785ae0a3654b801c84ff07ec146827e9e2719840454dfd86a629b2179cdfd10c90b5e007800d00160b5c1798701109d0bce007800d00160bcc42686a31e26233c42e885b10ca2cb45838ac7148a1afc35d82471176185c78b4f1d944e3c6e5038f19871e358c36c4f179bda1b5c36d8f15912a223400f826b1a2e3c3e787858c9e271bec16b4cc988ae022a486c2310c050b5e007800d00160b5c467890d055e0c3c453882f0c8a1b9c374819107060e8c664808b0af62152486c2d7121a233a788cb070b5a1aea76fc60b192916b656887c90b5a13aa16bcf0d05ae216a444c19b0b250b5e007800d00163c44427861f001e003400586d50d9a350416b8edf115620f418188889e232b1c007800d00160bcc42686a710ba21945968b07148a1aec35f82471176185c36d86d7158e2254446801f04d616346f68d171e1f05e4514490d96420e741d0890c9e1b003c006800b05e63c2e351884c9e1307346054f078322062c1a34cc9801e003400582f3109a0a6c07b8cc885e70bcc18888a299af165c0f58da30f4e1eac59a8783173e29842da8215088a17143058281094a335a77ec7d508893bde2cc859b0e0d39e60e6840515120b443488e78959f2b3c5ca4edb8dd215f42bd83a301150bce45d82f31db622bc2028ef70f422b6c77e84f29e071a442774efd85e63b6c6f288ae9def0bcc76d88af1bca22ec14d82d1039a227a71bce3705a1310e2e985d90cb20812609c4bf019e304c6104c3f897e30fa40ec61f0c010bce459800b001a003c40e884f18860a6c34e869b1e06157c657852d10021ad441784c7062222ec41e8f070fea1ff43e487af0b2e22fc77e84150862195c2ea81e105e63bda77ec6b505361a6c2ec8efd03c22f944534f07801e00340058c2117a6144c42888bf082a3bf2782c405084e2a5a781c8af097e0a6c007800d00160c7441788bb1e060c4441e82c115aa0c240e688069e07003c006800b05620adc41e8a4b114d3c0620281cd17d93bfe1c18c2a9dfb1a6c1798efb8d6a176277cc65b01153bc61ce8d06903b22cc621805d00c21ae42b6869d0ade32bc007800b001a14b44178ef11176207440a841f0b2e0c1c4538d950ff229842e381eb113f0c6c44f481d903a233c77c862f0dae22145228a970c86230a77cc8b30d3a1a6c02e800f001a002c2ea85d303c210542188087093a125c2ad814b05620adc41e8ef7986e229a40ec69d0d360174007800b0caa174c21880870aee125c377881d0ab53bc645d800f001a002c3578ef10bba3bda778c8bb001e00340058ef10bc63bde00e8ef58c1a321e6438a969de322ec007800b001a20542cb841f0536201c2f38ef1119e30b426484cb0b2e107c44a888d003e235c77a880d10e6220468b858d1c0a1aec36b86db033218641358a289deb2254446801f16fe313428c8ef38b8e03d47054ef1971215dc2bc808b1ddf194c776c3a30dd13bae25a87d30885310e1838c429dd3183400e4ee3880e0ffc50e4c438d3a310c77188ae9dcf101445d4ee58ec621b2771c8a71166003c006800b062220f46ed8a4b897e292a770c4990ab13b7e006800b06ee0d9c1604edd8cba1ba276dc69d0a4e32ba76cc897001e003400580f705d61eb43b78c211b8a131c429877310013b5e32a88be9dab07ac2ce82ed01f21c3a769c5171da330142e34ecf88461094504437d86fa0dfc0344ecd8f5e1a5a765c4c117a93b260a085589d8f0d14126834a9d8b0a742cb8b8703d6205c5458a190b8a0bb4174817f1a713b0e3358abd0d493b062ca86991d3216d2422cb3510893afe1da879d1d7b16dc75dc69305993ae61d583429d6f10142608e779cee16d250dc1c714352e9e2d18ba69d6b0d6430c86bc9d67166c15087c89d5b18c475686d69d6316d4757ca5310ea1aea756c60d17193aae3c982869d530d4c569c2cf15a613b2753c187021d3a96175826705d9))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c02e800f001a002c18382fb0606213441e88070d463c2442e8b35160e2cdc33488550e2222ac78b8805072e3a740a684f49d3b00a416b800d010a043474e4f179e92233a455c00f001a002c0148307109a0bec41e8305105e22ec1818807039a1a8c42e8b37115622be007800d0016213c44f88af019e0b4434a8bd09643043417c48ab8052002c007800d05f620f4181880711760c1c42686a310ba2cdc2cb8f09166a1c444678305105e07345838f45156e11a44328a4510b62b1c5968f168e2300a41d088bb001e00340058711109e183459047118dea22aa334c8bb001e00340058029060e21342cb82fb107a0c0c4038f09039a1a8c42e885b16fa218c5308783060a20bc2878f4d119e19a47a788008cd300a41d088bb001e003400586690af2333c375884f0df63ba2334c0290742003c006800b100e22ec2cb82d702220be40f087110b8a083c37486690df6230a7a7c029074222ec2cb84c71d661f24151851501ea16fc01482d7112a2234006801f0a2a144c0768ecf05f2096c1034f4d9176003c006800b00520c1c42686a310b62df4563885d05f620f4182882f112a223400f86db0dae09ac7a68801098e369c759851301ea03c47674f4d801e00340058029060e2134351885b158e0bec182882f060621745b48b3510c6298459b8b071e9a03d468e4f4d9176003c006800b109a165c41e88071e12073401482e3112a22347a48f451e9a171436c81e90f813d363188f4c9e8b22ec007800d0016091c75a82d5109e033c7a24f4d912a223431e8a070fca22ec0e68ab708d2007c593861d1e970d6c06582d49e931b5400248ab917607345c3860b11561b327a3cead00393d1644f885289eb215c27a884e9cf3073473c869315113d0e1fc85990b713d06446801f05460a843834f3f80160034007884f069a0d7c79ec6cd0dea001279dc72700893ce637986ea9e07107c7694711801a1c447814b2191861bec5904f37897e145a79ac5531e6712843004f158cb615dc3774f1382f21b6a781c27b040d3a8e0f082f89d3b081c17c4e0d8df63832455c34d06ce30e44554e0d87421ba26edc2a9098a1f225e3c4051e061c22463c0f71b8922ce1b682e0914f130427647a98b46175a3a9c4b50cdd1c4632f8f1280c308c4304405f84620eb41a5402f8836144a016c5990e1d00ae1ff870e8053017c005800d001e00a44278367005a231c37f86cf1ade0c4441e88a7005e00ac3a9831d105e018428484d30e2222ca030c60b053a0b5c02e800f001a018400588af0ad6033c525885509b61a7c18d8595100e22ec0e68bc705a11d4e1b386ff0d9e35bc006800b001e0c4441e82d700ba01843a988551bb6149c457856b019e136c34f85950c1622ec20287a909e51d4e1b3800d0016003c188883d1bb61c4614e82d7001e003400580f71496214c44f8801098e14543fa87fd0f5e0bac3e3871080530034005800f005a231c4538029119e3834429800d0016003c188883d0d723a74296882f0a4e22cc14e831b100e1d4c4068873110238146f686bf0db61b5c1ac8f148ea7010c07b8895111a007c3a98c510faa2dfc0908de505da3a9472e85151d46029c0f18a089d3b0174017802b00c2142474e84d50ad93b9e0f5841f186d383645d800d0016003c01688c7062220f401488cf114e0a7444a888d003e3b9c40b881f1042294c59a8ac7148a1e8c43a831b100e073416882cd01a2033c1ac8d110d7638341c78e249e3b183435d4ee7805a231c7738dda9df31a445024ee7914e0034005800f005a231c188883d053a033c18d8e79100d32be5b086bc805b017c16b802b005a32bc451836105c13b6e10285d49db3182c35d4ed78c2e1aea71ec3591c7937961c880f305d530966128516995f32bc01488cf114e0a7444a888d003e1a9c42e885b10ca2c1c5638a19148a1afc35d8d651a2237b41ac88bb0c2e3c72657c05f001e0034005884f06ce318c4618c478e02311a44fc02f0056225e2af87bd89aa142a389c6db0e2314ec1c1812d068917461af87170f79017e45380291156017c007800d0016213474388ce87bf2174202871084c7216c045cac71725017e005800d001e017c42788ab0052233c45386ff0ba220f40458ddb04c621541ef88530a4e134c65743df87120a9444a888d003e13045ea8ad50fce2b1c50c87b90ec61b7c1758539035a358c07980ef07bd022e005800d001e017c42786ff114e00a444b88010ee622bc2e8883d1156379404544e586360012197c5971859098e4558389054a3b62045c8cf1bb60034005800f0ba220f44008389054a0b5c272808b17aa1f9c50c876305d6165407b8d0d10a9022e15282cf069e0b4444382630f4e2b440454263898a130c1528895111a007c17582e9034e3494389871517b61d7c3c78401015213cc3f387b1065e098c0d444e58f422b6c045cee709e5017e01488cf1156229c1c4800f001a002c02f8e2f1079017e16b802b001e0034005802d06220b84659884c8053229c16b805f0056003c006800b005a227c76b8029109e13941ce83a3074a08d40458edb11460edc1704edb8016003c0068577100215ec45984c7093222ac15283531b0e18142ca860b0ed61fa227acc3306891396005800d001e00a4427889f022e213427286fb1e65139644f86e8877b1ebc17641178df2) (ReplayFast.packedGroup 6 0x350c28a87ff01ea03c40d286db191a09ac7674f0f91a2023444986a310ba216c4328b2d160e2b1c5228d170d761b5c5b486db0c32185c31e8f0e9ea3038c2834f4f8b721a4c1684f4d852e1a1a69ac36d1a69232e34a88ca9c5b27fc7164f458466181a1b5c36906d601a27a0c26b1b8a12fc0bf8513091a2f2279fc2bd057e214278bc25f1ce13bce5458b7d1aae144c28c863b0d2213242658ef29aaf2a2c5be8d568b5f091416480550f9220d42d7861a9e171dc44424ee189a6149c2814eb788fa05bc03442f5899a0bd274fc36f0d993a7636786cb06e228b26d6c5df1b3707ec2ea4d8b8c2e2fe26c4ce050b1216342548159145136162be8d83874a1baa6bcc6f51aeb19847764d71923a004c008801510a134ae01380250b79343e6ed82a70e1d2e5e1c48a0f05d218bc5cb4d0581be03940a64cc989aa3b845e14c45817635c2613c91100260054008882e865f0a741974bc1896616225dcc9c91bde26923dbc09b012e1ad410d437d87a21eda005c00b06f92ece0058e9e8f37002c3cd472180161c82564c00b15911226005848896c7002c6d6437b80160dea58dc00b1b152c2e0058d9a8103002c0404af5801635d2571c00b1b1121f6005887c80ff002c03f403d801600f2041c00b010500fe005803e95b3002c6c140418016010246ac00b11a92b360058d0e9467002c69547a580161e92518c00b178128b60058b629437002c5854a1580162b8a467c00b176522fe0058a3280d3002c03448bb801628b244dc00b14290f660058a30863f0fa418f807900fa1a7434d842d0b021564613833706820f644a086cf0dc218221ecc69b07b2182c30343d994fe321c49c43c982de05941a342dd913622ec36788bf0016226c45d86cf0d3a0f64461850b007e010434d82dd0bb22054409860b00761a8c42e8b35150e06fc46780e5107a2e1c40383c90435233e00583d90ffe285245dc00b0d3a226c1ec88c30a161ffc50d42dd919e226c1ec869d117614b435788c305ba1b3a50dc16b142922ee44d8acd0d9e0f6430587ff1176286a16ec50b02d60b7245dc69d0c52311445d4a1b8016213434d803f0082286a566c00b109a0f64305869b007e010433d8a1b8d4600744318ceb0bca12d468285da919f0f6434e889b0a06230e23d840c917f1bfc42648bb881a142a16ec2dd01cd226e00583d90ffe35e21ecc3d9109a226c457cc630039227e005869d113d0f6645787ff0ace002c37f83d8915f1b2c451c3c70da1227e2938d829137002c3ff8b0a911b002c44f437f91361bd442586ff109a228c00e8377061e0bec1df88510d5a216c563888d100a22bc1bf86d0915f002c1588b1b00fe1ffc4578165029a0d0c519824b05c12236005803f00820e245078acd0c5e2232457c00b00fe05b4074855f029a2c6c5c988049157059c1e648a38e02226e1bb837f0d9921660b2814c8ad30a74577437f91362134356800b10261ffc50a862710ba2b441bf85691466214c60e880086ff002c3ff8a1506fe189c30f801d0d9e1bd442c489f8c5e18c446a88149137002c3ff8a1506fe204c313860b0102020c44d86f10d9e15a4519816d10a620045dc831505360ac46c28655102a165c75b431585c20c540ec489b80161ffc50a861f003a189c42cc84b10b20c4442648598d46216444ac2fb10a12166005803f0082216c5638859100a283c3178631111b358440a485986fe0ac418681d905c205b40b086cf077e2c6a38ac40707fe286a2ebc5a30c86175a0bdc59705ae05ec29f871482f72a1c42c817a8e2b382c503820f0482289a29fc1e909d2171227ac0f50a290b5e0e5817b838a287202ec00b007e00f414d829d053e214441388048053071c15082d0803f033c388400f82f62a3a006c5a30cb22432005c02900160c1444d400b8052002c17d88a28017003c006800b1156214c00f84f510e622ec0e78029001e003400583070606213440386ad10ba218c59b8783168e201402e8eb5109d0176014839705ae0174005889f06ce215c0a6818703060be40f0820f05020a1457a83cc89eb00a4007800d00162cb41838f0a85ab061c088401f8016003c00688bb0052225400f83070606213440381cd0d5a217459a8b3709ea0b5416680cb0d2616dc2dc8469119d13d6007800d001600a4183884d11760c0c40386ad10ba2cdc0e688ab10a613d445f82d7115e0b4406580c50a7e12f451f453f801e00340058029060e213418188070d5a21743e38b35058614fc461860b0f9222ec446801f0b36166438a87bf1e7d230e005800f001a213c44f88011176073444a888d003e2e542db859b0b321c3c39784610a7114fe007800d001600a4183884d11760c0c40386ad10ba1f1c59b8b07166a073427a88bf112a223400f888b100a0e5c29f85b70b36166476b8a1c8a7f002c007800d1176222c402834d05ae182c30688c3068a0d0c32185a3025a08c430084470a7e20040a38cc8915f0d34007800d001600a4183884d11760c0c40386ad10b62b1c42e87c7166e2cd40e68895003e1a4c34a829f0b6e16e4402860b08d222bc1ad88cf97b63d0c7a048af801a003c00582d7109e22bc36688010dea1c4c46748ab917600a4007800d0016033c1838303109a201c0e686ad10ba2b4459b8c7d05a11c462028ad91cf119a620f8d5c89eb22ec2cb85bf0052)) (q (ReplayFast.packedGroup 6 0x24f4351885d15a2303406884bf11a2023444985af0e2a2f822d7c0d1166a165404688930b6a16e430685ae902301f403d80790b562044075893d0b4624d4351885b16fa16a43ff85f30d32142c05980b11786120c65c8669125132e62d485a30d323cc259fc5a90b561ffc075893d0d4621745688b3f160e1a6c02c830d03b230cc1704cad8c1a24e2655c69914ad2f86075893d0d46217459a859515112cfe2f9869900f601e403e80c30166037c2aa8925114e120a39fc893011a1cbc468873f03ca1c3a545cb071ac91cfe468808d11261cbc5ed870f0f120a84111873e8be7168c075893d0be62514498869b0d32027404d89351d5a1a8c49c885d10b62c1c56386d70db618bc1c185ab0b521ffc76c86891b2217a4181891d172633d4490481180b62f5a2f9c0eb127a1a8c42e8b071db217cc49c809d0136191437d868a8be703ac59f893c8703183475840eb92620e042ca80eb1272168c49a88110a4e24a420f85f30d6a32aa2f9c07d00f601e4408805b0a920e045f085ab0b521ffc06f8e5f0166168c49a85271252107c34c85f31516156440b848316fa3572655c09d01361a2431786450b862514635ca6111061b5a408c92501d624e440883810d5e165404e809b195631ac3454cab81d624e440885e3122a0e0435784050b4624d42a4859511a20234449862f0c8a19cc4a286cb1282297430c86d7147232e444089290fd614ac2798e3b019a2442408c0eb1272165404e809b10221a24635c60b0c3e29744a0481181d624e404e809b0bda2042075cc31070215242ca80eb0b4631ac49a8527147a24942da8d030c16250435986ca98d724a449a80eb05860e042ca88d1011a016444985ab0b5207743ff809f083e2a2c63589410c1a362c59585b5170e073c0e383f9122a1c3c3db872f03c20d6c2e38cad0d8531ae2a486ff0d952a2e49a85ab00b20b0c0ee838100f6182c5c389150f6e0c2410440eb80b615241c080eb17c2249440f87d7080a2a2c488852b125212d421e841f18d52a2e02d854901d62f844928405103e1f5c56d881715160b0c03d807900fa033c27784bf098224a424184b5087a32ac20a89150b4624d41c0869900f601642d585a90ffe07743db81e104122d540858abb12892f8634c8bd70a1503ae40f87d715b6205c54582c30702165402c85a30b5624d40ee80eb0a4e14b44948911083e12d42e3844303c2010c3db891481d7015c16180c3124a03ac202852b17c213ba1c0c5a3126239c449c8381126a1be44a28ead19ed39c638183809a270f9c2084cff9a261b5a67bc6ff128133d60a48d150ab12d060a485588703152434c805b0b520e044358924870324c45a089390a9233d44a086cb0c160e044a28d130b2a211625a84050cd621142da4cf5870225145a0893912623ab46354b4192620e044a286b70a921a642ca809d0136016c2f1891517ae140c49284051682250452e860b0d1618bc65c85b9039a30c265ccb0f102d2d062a48b4c8703152434c859500b60e0449c8b41126a24c45eb8503124a101465c89410d960ee430589290b6a12fc40b8b7d17a532e62ca8a5d1737027404d8cb894bb10147584381986224c41c08a5d12822e6c62b4bd787ce10325cdc8dd1242172e04d809917ad0e0652e89410d6e2344046807b00f2016402b807d076e1ba42e58935126218341888e5f07020c1c18d8321123a3b1448a4a5d8a9227f636786cb0bda1aae1db86e88a0b0f9c46144178f921e9c52841ab898e373c36d40bb81762972095c38f1ce1025e4fe80ed0132025c03d807900fa24c4351885d166e105c34a81ab01ee2444095830f0632030c3558e5e835727f420b85110992132c34a8691097a06ac49a8b9b12621a8c42d8ac70e56217459a8ad110c62e7c67a89250db61b5c135817f166e01ec03c807d123a0bec72f8cf7090e18dc21e893907ea177c2828915018633fa67bc8d1011a224c503870b038e16e41fa80290186141220bc1ab126a24c4351885b158e217467b89fd16fa1b6c36b826b0c5e05fc59b88d1011a01ec03c889300fa00bc2898a070e76105420b8e7f123a0bec2ed8e5f03fa3acc48a870f039a028415182d09cff234444980f905ca39fa67ac0ed0132025c25f840509de33d406189190256244407b82fb123933de0d58c6a973706ac49a85a3035624d4353885b158e2174568850f00fa24c43958dbd124a1b5c31785d30862135c5cd4cf58132025c25f84ef0186033c67a49fd8356016c498872b0d4633dc42e885b0c5e2cd45be85151b8a12f434889250a060fd42068c6713fd06ae49881ab02ea3c3c4a041ab92621a8c42d8b7d10c6298442e8b3700fa01e42cb807b035624447ac8e990a0e030c0718e5f005227f274cc41f1a8527f620f8b7d158e234404688930a2614642e38d5709961324134863b0db61c3c0bf873a835724c4351885b16fa1b54287807900fa161c7ac8f531eaa3a6408c86a310b62b1c42e8b35165a165c468808d00f601e4449807d0b6a16e430582450356120c4fe89410dae345c30b8b690db618f45138a0702fe34724fec05900b61b445e189fd06da38720d5c6a310b62df4563885d0b2e23440468893098e1b6c6d38c8d0f92144c13580f501e206ac7674f59924a3d5e25f8bd29eab141c7a9c6a310b62df456388d1011a224c25e84d909ae) (q (ReplayFast.packedGroup 6 0x25c4a08eb51aca216c50c8ac7011a224c35d8617144e075416dc30312390b3e31e86d904ce3d620eac8d1011a0a746f28f1a817f24f45ec8940812f082c03e807b00f2016472f81dd127a01c448881b110b628644318ceb10ba2cdc04d809902ea0d9c181891d053a379404b83cd0e0224e416780c3019e03144928bf3017e075433682db039e08fc16641d58362216c50c807d00f601e402c8e5f053a01c44888de510ba2cd4468808d112618bc6b18eb1140e142c5c781d4859f06c442d8a1900fa01ec03c80591cbe0a740ee893d00e224446f28865148a218c675885d166e2344046889305a20b3c0e78bf3017e0b6c33686711ac6365c0ac8b5685b723440468d471a4d02fe25686371d85025e0ba83bf0d9d01c603e807b00f2016472f8097017e0b6c492811903622194522885b14322b1c42e8b37166a23440468893060a24746888319122a073416880d1019201c43e48b8f0e9a1d9c07f819d1d4a2cec50342db853a0c1448e40bf924a06c442d8b7d158e01f403d807900b2397c25f8dc50db61b5c58f80bf05ca05fc135829f1d3102fe25f81b110b62df4563885d15a201f403d807900b2397c468808d0db61b5c3e48597125a3d0204bc0970a5224a40ee893d0362216c5be8d9909ce04644328a451432217459b807d00f601e402c8e5f11a202344498319060a245448e81cd053a15a4168815b1ca203543a387490e0e078c174838f0722392a04bc1b110ba2cdc03e807b00f2016472f81dd127a025c49480bf09a60c1448e829d0632393448a41d587ea16d202cc1dd127a2b840ee893d00b225045ec893901d607541b082b105f624745bd830d122a1a9c42e8863160e1f1c53086bb0c160d0c50882db0c0218bc3218c5b12690b6e096807b00f201f4223853d1eb6120a16ccd290d75075602c89411242234404688931cc606c60ee8c2280b305d41bb86d103ba24f40d8892501320ddc04d81d50d4e216c563885d15a20bec48e830d122a0f343808939061e2444468808d00ae224c02c82d9039607141fd82e101d202cc1a28921141e3c8c16d43fb8d4e216c50c8ac710ba2b44468808d11260a6c1588de51242283c16dc38b0c6e0fea16cc60b03ba24f40d889250d4e217459a8e1680b3182c0ee893d0362249404c837701360754353885b14322b1c42e8b35079a1c0449c82fb123a0c34187891111a2023402c8893037e0b640ec8c0b03661a4434983431a2224845078389071618dc175870d140d07560ba83bf0f0d06c61878bdd03ba24f41bb8bf302ea03ac2d789390d46218c42d8ceb158e30a41fa8891126a23c416d84f70ffe07540d88ba511c130a60ee893d02ea1a8c42d885d166a2f741bb8bf30b6a16f43498597037e24d461484f781d623c416d87ff165e160c27b82e085b7135c6b982db0a1530a650c8ac706ee03ac27f82e105f60ac4597891d12420f8c5cb4bf382ea2fca5eec17503ba24f404b892909a6140c02d840d07c601e47388523055e2ef20eecf61124a152402b805b03ba21ac7b483d78a1a141c26b840c83bb0c447b089250a4e24a4296891103ba03ac03d807900fa397c1eb8415063624540e68043060e247407b829d1602078477d4b0196020bb21ebc1dd07ae1bfc3818941127233cc64343d79ec2249429389290a5a24440ee831b122a010c5ee8939060e12d448e844307ae36525eec09d0136177467a41dd9ec224942a480eb00b624d42cb8f6b03ba006426c840d0a1602d434f41dd926a3d9c494841f00f601e403e805b0622397c0ee84bd09aa135c6a18cf90ffe116c3b7862f0eda2a045ee41dd8a5a3d9c03c89351252107c488807d0a9201ec02c805700b6397c073850b081a006c0ee8307126a01ec48e8209186e1edc6144f6d853a29427b5cf61124a3d9c494841f0daa01f403c85870a9201ec02b805b060e24744358f6b081a135c1f285530906131c1978c309ed714347b4c31d0622039a435c01909b221aa7b3c54900ae016c64c8ee1063a0c442068f658032039a7b1cc4f0db9356e6ad84ea9ec30c6c48a807d00f601e41888e5f060e0c7448e89111ebf0a745ba4d4f9a9e1aea7aec4670b253d6e22c8f529eb3165c2e24d0d856e3432679c60d127217746794f558c222f6a7a9c07900ae3d4c00b823302953d4e03d80590ffe052411a4f0f87d210ca758c07d00b6135426c84d708b62a043ff4e9991a202343e04e7f8cc6180a738c0eb0d3d38ee36d817f0a29364625f8b909a0710042754cff8a721aec2238cf78c16180267ac6430d1931b604e809b0c9631b265cc5dd174d32ae270869e963f2df45638b1e94af138c52b4beb8d2216642cd8beb09dd2f860df8212967f11642a9492d897e2df428a8ac711a2023444986d70db618e431b817f140e2e3c73f80f1125927f62ed85d3043217aa081c405158103ae0758945020625040ba86f513f903ae075893d0d46216c5638103128205d467f89390e022d32553c1990b1920460ba8aa68b5f1c043c34103820616bc2df872a8b5f24d449880eb127a3c3c351894510ba2c1c2d786ba8be705241a445af8c1a24e437d8b9a820717cc075893d00f601e403e89310b4616ac2d487ff0d46027c42e8ad1160e2cdc59f8e5f1022249476b85af1252040c48880cf114e120c6558921053e0d4c16741038d32040c79845af81d6) (ReplayFast.packedGroup 6 0x33ac0e5866a80af016c02c894101363abc02b409b805a25143068b9b127102663068ec480b3015c52988630d4624f402d81750d961b3c1a6860b00b224d403d807900fa0ddc1b383071cbe32946458c5680b7015c5298863005a251435186f91279015e02c89350b2e00b44a280571272016c37d802d128a2e6c2db405b83aa250402b8939005a251403d807900fa1bec5cd805b0132397c0e689150bc6077449e409983aa2504016894500ae24e437d82391242016449a8b9b01360264188893d0d46217442d8b0714321af41a683cd061a0bec1c189151bde247211cc3610b95083632286fb04130e7437441dd9bfa29b4490834d0df6172a0eac057127203ae0168c7b1289016e0168c9f1289015e02b805b128200b44a286f901d5015e02d894100ae03ae5ec893c813b1b0c490834d0b95015e02c89350b2e016c4a0860d0b6a2cac0df811900f601e403e85490622397c5c380571229016e016894502ea027449e86f10d9606c43058059126a165c08c807b00f201f472f8b87150e16d448a81bf00af015c18480ea80af015c02d87b7080a24941eb886b01cd03ae48e8059126a165c075807b03c2082410c81b70d6e1a7c51e84bd125203dc781409d813a072e317802d128a05d437a86ab0d9d0276351886319d6027460041b186ee291a04ec02d1022251204bc29d05d90236202838080b3023449e8059005a2514038c6f918550166046893d063624540168945060e247402c85bf0e560e0c1ce8921012e01c461840978f3228646d1408d811a24e425a8059005a251404b86f50d5a218c42d8ceb14320274335862f0dd20e0c1d0839d123a368c490409d805a25142df872b0dea182c36983b71855025e4a0808d17b224e2046c02d128a1bec0168945011a24f4325805901d6027404d807b0d1a1a2c2ef860b122a010c04b85db157e06c410281b70d5221744318ad10f062e7c10981cb03aa249438484051a3e2faa0eac02d128a01e403e8a3f09a613542c086e6836300b44a28121874230aa04bc04300b2105404b891d1552105420289250d52218c42d878316fa084c0d881cd123204461578a3e812f105402180590d52218c42d8783173e2df41098441039a3654202891912522494269842d165e28fa046c6f718d9016602c891d03c203ac04b85db0baa105408885df0bba245449e81e303ce010c354886310ca2e7c5988443088212a425783f9011a0484091408d91a2023444980f301de2822090c6a910ca2cc442d8a1910c61e0c42e87b3008600b4468808d112606640cd8a0700ee289c38587c3039603bc1548d9302420bac11f823901460cb41ca41b189a6350c4944111927212d40f080eb005a251404b85db082a06c449e86a510c62e7c21e8405124a16fc395807d00b6044430586010c060fa4218845b09a615cc7a98554822324e425a81e101d6025c2ed841500b224740d8893d0d4a218c5cf843d080a249420183f910b62df442e8b37166a17542f5820b0222211c2df88d1011a224c761867104d207540cd8d951252134c21681a703ea1ddc513870b047e027c75087ff0b0624620d3c59b034e16da0eac939096a044466a41b19272044442384b503c203ac04b85db082a17542f089150086110c3e88b35036200b44a2860b19e60fbc4a041b1805a25140f080eb0baa178448a84b50bb601f4338820d1c2e1be44928f670dce10c418f8d72822312d40f080eb012e176c20a85d50faa2cb422186a50086319449e4097805a19544a2405999b207842df872b005a251408c80eb00f601e402b807d00b2025c34e829b055e2acc15d8e5f01ce2dd4492850b0caa0f8c2ed409795ca016403e807b00f20784016894507420bec72f81cd04161a842df872b02322cd459b80711242025c1a683c706ce3aec5868941195a16da04bc02d128a0e8417c85bf0e5603ac03c80570b963ae41a28c890df6053408885eb0ae6136c2a985fd0ba901c60e6802d128a222c61c8941069a291a02cc303122900b60d888630f06217459b807d00f601e402c8e5f03ba24f4046889300e2244404b8915039a00b434886951e122b0416682d1048e11a41a680cb0e662fcc3cb89410c1a010c6618d92805b01f403d807900b2397c04b8915039a06c442e8b07166a2344046889303aa25046b28eb51dae3acc397802d05463d0c387402d9126023403e807b00f2016472f8071122206c442e8b0703aa250475a8d65012e245476b872f1d66073459b88d105a21f24062802c83ab075439581dd00fa01ec03c80591cbe1b5404b8d8d124224540e68071122206c442e8b37166a0d9c1fd82d118ba030c49286d118e213de285850d09a614ca1fdc1dd127a01f403d807900b2397c36a80971b1a24841b389150d262fcc78441d580fa01ec03c80591cbe1b5404b8d8d124224540d8885d166a2e1c30581d5128205d416dc3670da107560ea81b110ba2cd403e807b00f2016472f8097122a2e1c0e68ab708d2165c58388d1011a224c6b28eb51d661f245ed82a31e861c1a0eac1b110ba2cd403e807b00f2016472f8097122a2e1c0e68ab708d2218c3c18a6100e224442cb853f0daa363459b88670d2a0f5416682d1048e032c062873e812f06c442d8ac7012e2e4c16d409783622194522885b158e24846f6807d00f601e402c8e5f00e224440d8885d160e)))) (q (q (ReplayFast.packedGroup 6 0x4400988548b9b361c39585cd0d321492726c0430f99392e1d586ee9c8712fc6164e3988fa1bfc71c83cd02d20c74034824f02be0d1a71cc47d04a601a41e4826d0c3e0a620ddc6050c0206ec11a4c25874a1ba21bac4bf184a1a8a1b9c37506e601a2719cc991dc205ac23d80689c27384c2aa4e2989aa2f0c709c553028211440344df790c21dda6e5c52719c132461b787548c5328c431486cd0d96159c0054427880a109c2c4490189a6075c4e689010712372a314c6290015240626981d7139a24044e78e2f186f0c444bf4af79e3a272a480c4d303ae0b644e645c18baa17042ec42d98dfe1c820ebc6a310b62b1c26981d713a20b644d289011726264a480c4d303ae0b644d2830305f625a4480897e9253217442d8b07158e0e2c57b8b1d071a38fc39b8e6683af324426981d7139e136426b88550d3237dc4e586fb0d76182c49483a3074a004c3288c370dcd24a637d86e91252271a6fbc4d303ae273c27ccbd9138d0956117801283af1a740eb84f906ee095227cc4d305b2269427c89d118e71bd439044f992fe1a94083885b158e2e4c181899284ab384c17084f91bdd075e0eb84d305b2269426c84d710aa31cc566837904aa074c79e4c7389a6075c4bf81bf09aa271416c89a5097a31cc36786f513a237dc3524c7392fe06fc63941d789a6136426b885503ae2b340d889d109a60b644d286a510b62b1c5c982fb132531ce1a68c729c2f0e640094e138d3a039417042d989a60b644e34d4586ca0d8c0344a2b86e20dbc03442d985b21a9442d8ac709a6274426c84d710aa1a7434c86db0dae0e0c3178b0a85b3134c709869d05b23cac4e742d99c261a9442e8b0709a6136426b88550d3a0b644e5860d0d7a0d3451542d98d3a0b6432886531252004c35e83af1a890b6634c82d89c27134c26c84d704662152682cd0505c1382e11981bc9be7107c6164def91361b426dac6470c9200426d6cdad0b5216ac4034dad8c02181c13b86471a4d00b60168eb69b5700b474e400b805a002a3cdc02d0f351c860168720959300b45644489805a12223b9c02d0ee50dee016837a963700b458d4b0b805a2c2a571c02d15c5004e0168012802300b40084015805a00526cec02d1b392b360168acc946700b451947a5805a1e92518c02d146128b60168a2c943700b450d4a15805a2852467c02d119d22fe01688be808f00b40234a7d805a29f2034c02d00d122ee01688ba913700b444d43d9805a0f626cbc24706b921661a48343031221626c7c4bf140136360e78a87048e0b326c3c02d0b96004400a801300821ea26adc02d0ac215740344d47805a005472c4c75805a15dc2bc8c7486d700b41b54d43805a226c3014d27805a005472d4d1f8936136c2ad807b0aa62aa60b28aa89a1f02c408747f383221fca67ac41d0952110a36ec6dd189e3d62679c6311ec62d52673c55d0ab1336e18681d899b319747764cd58c0e180413b823499a700b40098011002a2012657c601195e1812661c02d0c8a2b8c30286e9195f16ac13a8234995b00b437f8488993f29844418cb69913125c1f4845a98f719843774c71898228d2554c187155131b619f860698cb09f413a860298af101421e4c419b561a8a258c4b1080610f261cc6510dcd30de24c860098630e941d18e5e8213042403f4c29831a0302611c68d0d0e12943058e32891f123c7214c1387120a9466d4bf3800a25ea5f5cead130d2f7671c858c9793182c5e54bb3958e1ee436d86d70a7209ac2458bc8973711642184b9792f60a944bc4b639dca1aea5a2c9ad135225944d5891f131e239c04c4b3b935207344b249099212258a597c55b0aa605940a54abb80c615ba559c9ad0c1a26a2554c0b7029529762028ce6948f00b40088bb2947b165c2da4a1f8986071c50f4945978a156c2a9816508f215ba4a0c3b11db924f62bd8b16927312fc49ac41f080a12d46da8bd2926300b400980150022213a496c27b0b9700b42e549298c1a19144e54925805a15f46ce8013002235c401f803d05f124861528b9688731a4421c49018586240248ec20b1e91041e161810692330a746094915805a058403441c999c60722488c6931a1d2406105800485af009416b4715804a1c52474c0391d9d041e36a810691c300dc70548d1853e3aa2449c09119a5222e1f388e890d71a6c4804867917a384a408c4a11b0d193e3278dac8fff169c6c747ef8b563d123dbc6551ac11e6615b8eb88eef09cc7144767892e3c3a3a4c0b71d4d1d1e01680130022005440a42d5816e0b5239fc3a10dea30aa395c02d0022005400988d48e1b036c06046ab805a2d122e5c01316c516be3ab87f08a930d9c367450d8712368a257c4d30d3d0fee7898d8887df0314168402d805a24c21ebc7af18821ba218fc8731be621da11cc353195d038e071853283bb0d4c35e41d5857e1a7a0e5c243047e083a0bac1b7040902fe0db869e813b232c610409b877a20b203cc59714b9015e25f8a04805b00b402b87ee80b306cc0ec402d805a251402c86f5017e01640168079128901f6119860280f31bec49c4059927a015c4888059061e01e203dc4db157501e603e807b00f2397c4a0805712220c6448a8ae5166e2c1c04d802d128a222c04e40eb95a22cd46ad405b966a2cdc75e405982ea24f407586cb0c1624e425a86a510c6) (q (ReplayFast.packedGroup 6 0x8b40048f8b081d2d165a2897a9f171354718840d1f6e019423c8ce70af215dc7e18f8b0a0e197435786e8862f0b8418b80e89ff3318c4d64a85950a34bc24f84329fef269465d897e9feb27b44e78ce913e53b0e761869e9fe712742194ff1935a041c4c340b7816e00f27b4cf691c3338644e14fd79fae1b5a7f7ce051c9d3fb607085069e6b115c79a4feb9726266a337c9c91842255a195c66f048219aa110c32d04420caa7f4ccbb134936de4c984b51b6d3f9e5e989989b6f36dc4cc4fe593762f4c4da48ab82d622aa7f1c0cf17411dd61e6831902bd07463ba81d09fc30a944ce4fdf8e561ffc46a4fdd81f223a27c6cf8d131d3f6e058803c801308740044fd98c0209dc3034b679352283c4cb400980122d9c2f24fd79fa618c47eac99b172626b27e9c9ab17262662795c01112621d1c0098f2b1d313f4655f8fce9b4319746d04ec18c1a3b027e7c01112621d1c0098813003a183451e4fcd810a198a7cec9ad1976261a6dac65d044a180a652c14500fd2d9e6a985a316ce38c42068fb70c02339c032865903163e2a5e2cd3d0b46354c61585790dc21edc30182730e552d9e2d18d53176e10445e280670c0e212412a8cd483f719840fd85da8653265c756899a846b0acc7a940098012286c20740098012087626a840e80133d6c0048e311091002665283f51f8210342ef806500ce11b47db8559025a35fc00b8db519aa18142ca8303043a08d412d8b67004a0c345cb8f9d135e27dc4ce89f913120e245c9835300120ca27cecb970d462174431885b165a2c1c3d98b9f158e3a5c7ce86db1f723f3447389a912f626ac4c78eb511ae390468887369f9b2e4c196835312f13e764d989fb131a3d9e1a9832c96cf3d9c7ce89af13c626742dc8b6717253f2e29180b115b13f262d582550c053f1e15a80c09f8b16ac11486069f87154c7de85589f8338c42f4864318913296718840d00ca019c37d8cc2972f32945cb4c458d3a0be417f8c449f7f0e244c84fbd83163dca7ddc20305f13ee64d88389133d3ede718840d08f2154a7d8c1cd13153e2e008814a9ef713546e58fb10a45076e15881da845b08b47bd83e707ca13843038c6513fe0cfc2ad81911f153ed611586069f67204c4268bd900393ec62b88a469f5f1a7c15f82bd15b1076e15e81da966715dc32d8b32950b15cc54248d9856223627d6c4fb176d3eae0028cd29f5326bc65d89889f4f2c440084e2d89c238b26c8cd9110a53e9634f8583056a01fa716c01908b238b27cfc00513653e6e439886d165a2b1c35186d913f13e5e0b6816f05c131b64d280f7129908b61168c6d032215147cc8f7b13fe3e2e25080149ef708b47adc479081931b61168479082638c420684d50ac2156c00c8c6c9c5b38b42ad4e9d8d4626fc60b89cc9c5b0594636c189029523661b582e0845b3d6c63688d91f2e3e7c1168f7b1f2a13541c18e311f36156431784a11d3a0cfc00a86071c5a16542d187470dbe22046268ae71f1639627cfc8d904fa38c47cd4f979f4631b27adc39d11b131b646c822d178a3d6c5a08c6d1f2e3e6c2508015081d3e6e30086050d320cfc2ac4f9784fa27fc0404c6d8aa6155c34c8c6c9c5b00447cb48d99f3e08b446c8f7b1f463e6c00c8011094238b27cdc22d11b23dec26a8e310ab2052c032806317ae3352716ce2d1f3610327d1c4d51f4338c42a94f9f84fa38b47cc4f7793c627e44fb8f7713d53e763518ac110b626a44cb808b13cd23665e28f5b1f3223647c08553102212846898f9b80ce32ba46ccbc511b200542ac84110d32019c66a4f9984fa36846574f97909a2be44254f95802212645a0c4e316813e4e292851f0a561d227c8c9af13f224744b94f8f936224744ba4bb993262ee44b4437386e60b82722ce4511313e367b589a5184225327c5c52715b13e2659d897a9f0f076c12c4f85802200727c1c5770aa63e0627084e30105236600a801111b21042721c41f1c853dce0598f729eff138427180809eef3ab44f84e718d1611cc206422d9ce23ddc7bd822d00253df628d84309ef706440c48bc2845b16ac63241bd845a06f27bcc3ad075e004a7bbc01b081d3d6e0c881890aad39c67ad84d50b56115c3008e710aa53dd600289b09ee705840a54f3389323cca5fec9d117fa27ba5bcc29f16f102fe05f85da9ee326f425f89ca9edf28543684f6b934a12fc4d14f5b9eb6021c5e2801700361044032814b00ce155c2508cae9ed327e45c889c29ecf27e456089e69ec7107c4f44f6193a2305c4e14f5b88ae1fba7a9c5a70d3d3d1e23687ee9e8b0dc4034488d911a18c42d188149e83282c1744f3d8c2e091c5144f2b9e8e204a78dc06908a22b8a787c18d030e0d2a781c415083e32e44f74aad955a3d6259fc4e1167d3bee1c28387140d3a660098e989d9f18346054a1f951228ec2798a1f09d522ce15888b2813b1fd43d3809c9bd7051c5e142ad855a1d8a67fcb070f8e33fa098c1311bd53b1613c82049d870aec15c82dc9d7b1d6409b40e78a1223d40734eb988b2180275bc42d00812c861d98b209d3b39c474e4eb1925a1762086c10d073e0be26b4c0431ad13aa621685da9d4f0e5c1a24e9d8322128413e8e99802200544254e718942064413e80129ccf196432b8a468eeb1dd43974e6388b2335272dc42d085e00440204e59802a) (ReplayFast.packedGroup 6 0x1fa680c2b71e7d2436324890c976f1d9c2924abb802a291c79848d988ae191c30043fb9ab61afc2c68237176d0f9e1ac86be849b1b6c36b826b1ab61afc2c6823707f5038e28180e30a1508b67638d5a830b1cdc3c882888307070c15081e50e79045e0338aba8013002408b84790826158426a8e31030a156c1f3840d0032052c0c18d5b045a288c12682490d610f9e08b8479082613545eb8e31030a0f9a004c227030a08b469e80088823138400a81470ab5002608b80090abe150a004c227030a045c23c822d0822002400c84e107ca156c0b2814b00d2060c5118fc1049a092468044119c62104411381171ab6168c7da4411822e11e42084227822e11e41138412882310442708185128919e64b381eb1321089e0c2822d1a7e341c11343e791b2156a113c185022e19e42b084d5044e002400c83e507ce156c0a580872005089e08b8679045a356c113822b144519e669f8e3109aa06142ad811708f22f5c2068d5b045a27fc5118fd90c8e19e4126801503061ac269fcd3f0bc9089e2af8d5b044e1a6c2d58ec702923ff2113cfb50456153422b82271d8e39fc1a34d3f822e356c26a8185045a34fc1f283e70ab617a414a8a230cee09343ba4d3f9eb6045a5f2c2951a8a09620c2c185022e150e23c8412830b045c2a181850a8a11e47418bd71fb22f92007c97113e627844d68987039a003a689cd45068d0dc64d18c3f135506160c285790aee045c2a284791a7e344c1b884109a7f061408b8d5b0af215dc11685470a8a34fc7c58da1002934fe763869b1f69061608b84790826045c6ad8d3f0a860f9c1168a231e6609341248587030a1ac635883cc9a7f045c2a3822d0012089c76382bf15e9345613b82730bb52ede0bc8d888a87150c1f381170a8a0fd44ff8f331fb218bc65e8015176e15e47b486d711021fac5968e9c976f150c08b854507ce3f6479980150af20614511822d1ab6157c1268249176e340638283cc976f150c08b854507ce3f6479980151446356c124824d030a08b433b83cc844f0af4113834a8a87045c11680091f5a15142a183f51e8e2edc34d82bf0c0e213456c822b10aa356c6c84bb78a8e0d2c1158d5b176d32f62b8857500292f962ba8bc58a4e3dea5b6c9b9138e390c4ef4117822e0f9c1f2846c8e9326445f2894e8da725f40e689668d5f07ec2f544a981ee025a236c4e110923cd41b8cfd900290dae4c389cb137a266c5258958843b1bdc65e4117843a3e8408b84a9043a00241168f4706d60dc41b786cb00d21bc4357846d168240221b5c22d00123d1c1b58117069a0fd43698749178a205400e884f1026165c3068e530b691b4e11680091e8e08747188b411b5a168c7fe436b822e08740048e310ab20ce4302864506d5045e368822d001212a410e86d31c62156446c869b068617ec08b4a2f8682181a369c6d3045a002469b821d1c622d042ac8ffd0b46236651786068da708b40048d37095234041b5c4a9001238c45a088130bc6201c2ee881507ea0dac41e81cd156e20843918817158e020c040803d007e0874424840d00ce0194116884b1d821b5c34d862f05f221440f58703041e0a0473844a991b20874004822d07ea2db47a384a90da634fc68a8b410ab22124426808101060ce4352860510ba198c59a86e10d963f3a69fc3f51b5a11b45158f471a7e2f147e846d391b212a4116800916da3d1c1fa86d31a2a1b445a08fd08da72364254822d00122db47a3821d07ea3cd47a88b412006180437086d31fa13d4646c84a9045a00245b68f4707ea153c3688345057e3f42254c22d00122db47a3821d095210342368b410ab2213419c86050c5e1914646884a9e8f1fbc2a78cc49a2b1a6c2a78d1489532db446c821d00120dac11683f51a6e1034032806708ba11b45a088490da2213441e803f007a1f143fd8081102a213c40980830b2e1a9442e886310b62cd45838b9f14c22b1c5be85b50c323b0434d82f910a23c6c42585731cb2107c68e8d99158610f42548a649e37165c3fd87c50062235c1678d110e6e35945ed4ec1a00a3c6c5d28e989a6f0af469b4d3f9b5a153c6628f351cfe0d2c115823100d205ac7608d3f1f293b064268815003a323c4254e7f857e0cd40408e7e9b5b3ffc2ac4cc5857a331269fc18f01812f162bc82bf0292017c7ca4b6d843a3eda46cc009045a354c00688d9057a08cc0098b0f828e0d2a542c36f0da123663a480090b4638c45a08601109a212c3178c8c8e93354c1168bc50caa34bc21846b590b618bc5874501893a12842ed440f9f6225d21b5c009045a0ac420786b508f214046ad836b1a7e236235ad00d0d6a002420784d5056228fc20784d50a0e037c7a88009201a08b4718840d1f6e339c54287491e8e2bd23a4c57108660c043a48522950b1354424850701be3d445b682b1150a1a7c18085950fde204c4278815105e2154428841f1b2a1fd43fc8b3514c23b045f8801d0bc636b2806c009081e13541588a3f20170c342f44fc18bbe3f02804cad915e93d1e004840f09aa08b428380e51e8e0ac41b5875500d13f464268081010601fc7e85007859e28a20dec1bd002540163228f1aa00718047ec8662a003155c7ffc3390c0d0026004840f1c62103423c86b51ffd35de0448d769fff13547e185069ffb0204041807f1e553fee75689a89f17))) (q (ReplayFast.packedGroup 6 0xd840de87e1037a270c4fd8117037a279c4fc86a310ba27bc2cb8b351eb60b0c03c8619160a0c84466894306ba053c3d2890d029e056c0348bcf08de403425e8830906f15340a48fc5109520c6557884a8fc3295c59f884b04660af469b8349031205043d28fc88fb70af41a4470d832236ba341c2750689155e14f876287f7154c60885568673157c5a642c9966a2cdc3f087c885271a9c0678ba2849b28e44e6424585922e820dec8cf0379089e2dc84690c3906f612681bd0bd227dc4d7883110fe2c1c1868fa8837b09342f489f713d6278c2cb88d71276240c462824509aa089c440887f076a2dfc6268b070496362c3ba8293037a27340718d5917a636644c4863d0996359475a872f17b61c3c39b81a502e6213474e8d7714ad06f6122824d13d6278c2cb8227110231341da824b0eea06f47ff884d106e0ce20dec5e9048a09344fb822710fe2c1c4f589e30b2e220462683b504961dd414981bd0c8e192469f81911bd506f6122824d044e27ac4f18597110231341da824b0eea06f4426814916263f02149cd5b0d7e188c149834d2025089e126824509aa1b5c36d862f07060ce40a482bf1fa23ffc7638d771ab63a74113818f0e1a14cc80843399616135475c884d0c461e9422c8d5b1d9109362f483390d46216c563824d13522e4c1818996849b0ce44f285e9048a1a8c42d8ac70db60e0c36b862f10ba2c1c47b892f11722194522824d09aa089c3418b0b1ffe0fec409433995c20ce436b86db04d617a4351885d10ca2c1c5228ce30fb623ec45e89ed13563c8c72b8e231fdd1f6e36d830d0fb62da42cb886314c2384c42e8b3516ca21945228ce3160e1b6c7bd901912f63ad46a383910606263a3edc3031f710ce657082450bd20ce44f685970d4621744318b3514c2092c3ba87da906f331433981471f9106f62d5823315020af458d860308ae018c3058e29150e15d40df86ab03791f6e36b86db0c5e0e0c585884f02920afc7ff8ec71ab61a0a3bac4d508b230540a085610ab10ce6805824509aa17a436b86db0c5e0e0c351885d10c621945838a61148a1f6c11383390d07404418c853286731b5c31786db07062c1c3ed8b0b1ffe0ce440a83fb8b52116459f806119790ce636d83831ffe1b5c3178b070fb62cd4585826b09aa165c5b28f7b07f640442948297106e18842288ce708fe181419c86830ee920de75a8b0b09aa35147c582b70f7a38742ac84591e3621423edcd5b0c463eb21fdce1319c6135441e83fb08b23b2460a444b812a023c493841f08850f8620f8d94844f089c7188ec90f490e366a28f8a848b17a429b8245118a240c49d89eb13c627dc4df8597080a235c186898907c21fd443f86d70db618bc22589af071a3ec403c8cbb0c3221cc80a87eb01a213ca225c383137e27dc03c8f570c1627347ff8eb887c310142cb8b35160e2a247ad8eb51aca071c5ed872f0fb6349422587c905461c3c20c83e090632e4c181899c848b17a41058665201620dc122883113ca26a46498982906320dc2cb883118ae268c649897c9ed3071c1104c578b2e235c20281030d46009442e886310b62cd45688b071ef62e7c5308ac70e123a5c70986db0c32407c7ca897a906f24cc45e89df137627b44c286a310ba218c42d8b3515a22c1c5cf8ac71d6a359436b86db04d63da45ed88370c7e12342438c569ed3362c3488d02848b09144f289b90d46217442d8b07158e2df436b86db0c5e0e0c5858f57138e3ffc40985a908b23b643004245841619942cb8245106327044c58103039e20c2122c5970d462174431885b10ca2cb459a8a61148a2d947098ce305ce2b1c7bd8b0715a22cd42cb840502061c241228f69203f35940e38bdb1a4a1d8c80ec2c909dd406e702861ca033388c7ca50179e26163280acbdb1b721cdc31e8f9a943f101459a8ad1143d2fbe27984eb01a22fba809c22b0be6400c426501189aa140a711c6191c453f262d588d91f92004a731c01b0b52398a7e4c6491f9130562d4845907e630545714d47915225ec473891f1a8e26aa801c1d304520962418c8c9120e27b44e0898b0b2e101408186a31722071c42e8863098a130c3878d2515a203ac5cf88310e4e13cc30e80cf2005403e0228444a01b11443f74d479aca401a614c2bf1a8e30a4008490d8b52116446c890d082140160a0855aa007011423384449d732c2c42685a91d713ffe26d8149057e351c589834b0aea08c40084b0b8b560af45854fd1857e351a7e7c63b084a170a757ce6b0c323aba7e0c399073634fa7d8c6171d5e3d6a714cd5b1c513eb66ad86bf04560d345944d278022349a7a2cf8b19223d127cace571b713e2e1a2834302823e2a274c4e90db2097c133820e90d316a443441e983d218f47ac4f8b845601a27bdcb071dad384e01c80370b8d319e45f8e1284970fd4633822680b3092c02c4f698d76345c7308d970d7d3d6e20386170b692c9e31d8b26941f26b4507899a9ea316742e14f478086257a76ac59f1da93cfe00289aa9e6b35147534f338d7621d473ac4b51ce93cc61b1824f06853a9e15b8ea69d83356c5e14e9d9f2a295a73fc577187139c620f89ce9ca70cf4229855a8be70afc2f94dad89c211641f98601093e400a6c8cb8d0db1351e0a48a571d8e0d142ad8d5b02de11bc2b74d3f8022351a683c4e109c6) (q (ReplayFast.packedGroup 6 0x411c7a0477593f218c43ba50479b7e4104513902f81a213b27a0c4bf120624ec3fa887f205e2a7c7a08a06a08318440e78a869e830e2c31a89f90b8a333c0f8899c9c67273425f8ee513ee233c4f846c98d9235ba62bc02d1c652d4632a8c570b4630ac5a886e70afa1aac2ed872b04ea1824632847119113cae17580fb01f23d02730cce31cc136266718d8885070c8c1414c6f915a31ba614c1491851109e25f84268203109408041858126061271cc0151e5502fe2d380be8b9b291c2e646c98d9238e2492c57b12492476161891ca05b167c8164ee9802a3ba211cc29f0471351e32e8d468307167c0c14f67853e3d9a716ce2d167d38ce12b8e329813169c6044ce789aa339a58dc5ab16353eb637d8faca023157c8084f7d893a3df2016c257005940d65138bdb140e40b4383502f90fe1fd47918dc513f203ec667899c9dcb0a7c7728cbaa05b18d40f685c4921332b448445a19ee2272c2d089588cdf19bc4cc4935938627d44f389d113de386449a468fa08e279a24ac68f092a12e20c6c6e70dd639fc329818c9f9f18c436b8fcf11012fd62658bf4953b38fc54e8e5717c93f3e318903486e30dc44d64f6d938625f44c88fbf129e2e4c6298f6c9e7f1e9c7b64ef982d2064a5a2c4bf003d0b4e2d982d2928f165c3d387ab18a21f2453088810992132c7e78b591a22282a484cbed205e2fb437c86eb070640b477c831106360c745a2904d168a2e5c79f88e510e61e7462890411212368c0f58961128e0d4c5e6504d937225f44de88dd12cd063626d818d15753be65c48bec9b7b36f44e4408d9df2023250fc9fb143e273a79fcb97130e25647ce8353019e2d82125c24b13712fb6188831b063a2fb479f40e981660584074504b8b2e10148224aa9955226a2824c47d08ea1a3a5f6c00517da26a2823c98d12ee2dd44af50459d0a13aa5f6c597000a2fcc4d189651f1225342028b750d2a2fb2821c845138541064ef898511ba25ba64fc43509452d7620f8c9f16b939ee36b8c9f1cf6220281fc01110251d9e26d85550aa61d9c7c9503d93e618c44fd503b93c218c44f34fcd810e3f3281cc47d0c592d9e5b389e69f0b004c7c250378c16325a81acc4d16fe35644da4ffb9ff626ca819c9cf206312fc49a89f2a05f1be437586e70cb63f0274ec0111d3940b637c8ba89ff73fec4d6502b98422f92602cbf1180a3652814c76f0ed9409e3b188171511335e2028cd6a04b107c5c14aa9934a28e44d1452189b62aa42904c6b98d62b9a66bc0430712335a811c019021d3efe7df89a29553147c3b38aa8959313542af8ac8a04329945ac4aa98aa62aa42ad501f87461bba80ac3a50ddd404e59f8ca50aa91c560688714a01b0e8c1d28d3e9b6336c44e64c0b8abe302a637c9bb11d6248c4da8c6f1321052e043801908a6052c2ad44898dea1222805c9830b2e261268fc49f1a3d3fbe22b88609fa30e843774fc999a61d1c00a80131cb200446b8885310260a9425f85970ec53ba600880131dd2204a7e2c9e91e3a277a776cf711dda266a524c45114913f061d183a512610fee032847d07f53eb632983a30dd93dce1d7807f1ed7138c7e84bc39cbe0d4c66947bd97861ef40c48f729d3f22fc3158e9e855b115c1564c69874a0e8c73f8d3e8cf719ec0de86fb1ed631a463a81bd0df63e8e32986e89f2b0a941a98c8a9ed719ec0de83a5074634fc78dc6fb1cfd23663d288d89ddb0a943e448d390b628644318a6110ba07ac15288d29d730a943e484c914ca3472225c44b12653a760098015102508b62a3822c9bd7282c2e34daf93be26e47ab89c69aef26ac4d28f6b17a52bb61d886e8831b06340c48bb70ab519ee0de864520162bb433d861f041a06f460a860b0dce15dc776893119a637f472f4d47875a2c2c0404cc39f46302e26a85551ee6142a576c1bd0c8a17a466186fb052e1a2c6058aed0aee12e2605c06500ce302a236c5a908b211b2661c20d0379315e2b986e69817302c0344c15874a15e4376486989c221a2608c3af1ef200540088852981711446614bfd94c233ac31a8f5904ba19b25f2c1c91b89242e115890b1446212a38ac0c90e292e8e3078bee955f165c5574b85913615941ec86ce96cb11447e14aaf950e1c542da4a1f897e1dd2485c22b0be520de2b18a2b0d991dd66ef8b848bcb052404142cb8b2e302a0dec1bd0bc90ab64308e28849726f475689c083a7272c75689ce837b233c0e981bd13ce27bc2cb89f913f617a4351885d166a2c1c12582cb13660c3415642cb93f2279c4f7859713f61a8c42e8ad1160e0b2c4e1885b16fa218c5308b2d121623344a1830d131a1dd44e88bfd17a636642658eb51c821c1c0f78831860626823bac9e70b2e27e4351886314c215c42ba8e9907321dd43248fff1616212a165c40502061afc27982cb061a26323f0c0a701a9074e46781d2855b32ec4c641d3837a074c4d989fb13f21a8c42e8b071976402c4c641db9a4a0ab438341d3837a074c52b87e1167e351442586212019074e0de88311386356c2ae83630c4608ac48685f317ca20dc42581d303b60d22418c1bd106227ec4f789e713f21a8c42e8b070b2e2cd47ad898d121623344a18eb5143d20c60de89e713f20ac41b088310fc227bc2cb85611ab61a8c42e8863166a298412587750f4a08ac41b83489063) (ReplayFast.packedGroup 6 0x319c53786270da12f764dc88f3138d24b62ec892d0ba52f3624d84970ba52ede2ea849f0bb12db6486895c8be70fc42f982bd01012dae14e8dce96c30afc5b54b45939e27044f2898b12ea2d144ae4b1397ba27224a3c29d179924364ab89591d5a255241bc9a1065226620e9c18d028e3dac662807e831b0214043841080c3074c0308573106e1bdc0c64909873a1baa41bc1d300c215cc48488371862074c0308573121220dc48684db00be2aea486c0871a8d23964728f9c80c301845f6484593ea18344f34767930a26344c58beb13050fb603280630c59092e45c88f7125e28a201ec041007a1492030ccad06360c1c0e984db04960fb4030876710891b26804852b0d91211622f831d107b0c4436447678aea15c47ff839900211b264298807102621444178f5f10790fb60e984db0d92117c1f646c989b62c4a1f6c1d30d9211443108947121a0102125ccad03a6136c12583ed0ae215d442243ed995a074c26d845f07d91b260e984db0d921d9a422c45f1c720e641188fff1ffa16a422c8a230c12182c317884513de325c4f64845908a325c4fa89e70b2e410a422c9e513e6165c42243ed83a6136c4a283070ece2aa41f68ffd16273ffc0a4839b07322c4c55d43ed87da36b2364c56f0282156c5db845900791a0e37f86c90a910fc6341834880c316a422c8cbd0c9201821f6c3f107da251a53bc695003d251e26d8f930ab5117e15e845e926b3f144f6425784ae29da209c47b082508766f88fb483a71a84069821d03a60e7441b8c8283a7087461b821d13a2074c46789cf0cca27244e38597136a23bc1838993053a0c6c4b481cd1d5e07ac16481e98efe209443f820f1eb207a4688863b0309074e10e89c713a2272465681d28db3315436c493396c21afa437ce8517a9087618889350e061a84069886f043a415473f8c110e8e28e474e486f926a233c3328307128e23ec49989bb130a277c4f789ed133212fc14e8f110f4e202c43f8ded0dae34444374947926a0c1c46786a101a62db4173897d137227044b389c313220a742cb88eb124622b47a0841f11ae251c5f88c6f104a29846268391166a220c68b8e6b164e1b5a5b6c307063628e425f88b911ee24bc4c1899713ce25b414e81011bc61b5c688863d0e7636bc5b687fd0f5e3b52655c9e720761b5a50fd03313c924d635080d3195a24d437c839d1862017c6088cab1bbe28e48294935995a092c7198935143e277c4f4860d0d7621cc3f58dbc943f287c3188dcc9c67092c4f6903113c92d0622b8f810ab100ae3f5876b09d60aa4153802a8497092c4dd4a778c5a40e453b484b9682212a641c05f1e2a320c72c4df18a9a0d1a6efc05f1e2a320c3a348278b9600545238d711a02209a6ebc4231ea135ee20f8d7a982315e41d786ea843b087437b8e7f18223cbc8294d51833616325c2cb3515a2411a41bc6f1170a20dc3654d47875e320a655cc3118d332ac6418e9d00bf31a415f814900bd320e0a38cc5190532ae1d68f79075e005481f4c83810a15e47b9841188b21042634c65d0462351c2d48c3f88b21822618c5771e2a115c32d8a811f023e0c2ad811720720cfc3024c11875a3042554c1172071246637e8e9f1b55236636d86d7070618bc58547758b5232aa38ac7150599155e22b900511b10ca6194899e849b03ec7ee40d381a626fc4f5824d13c50dc637d83711cfe31d48068fa286e31bec63486ea81a7034c48487750d221a4c65683710aae26ec4f6891913de2aa478889de955321fc1808fd28aaf034c3ba859713520c1c06987750aae165c34889c7132e279c1c490248aaf165c48485770af21be455489090aee15e42ab86f91fd230fc4f04371921226144bd897f12fa0dc461f89868eeb24243ba89bb1392261425f891913de0c044d589991be23f4a3bac3110ee9092e12589c297bb074c4e34adb854a375a54ec7eb09d9287e51c89e08eeb24244bd897f06e2261c3ba898d0c621b5c440887f110a2c1c5228cad16fe1fac4be898b17ba2a723bac9090aee15e437c8c311dba397a1b8c4e50aee15e482a8e5e81a7034c4f58e3301a626bc4df89cd097e27ac50f8371119e1dd44f84a1f8912273425f83719dca27da069c371195a287c4e489bb13561a444f68c83197621cc3f58b7f01a5287e2cb8cad1352165c4f28daf06a635422abd0551d3911de34684770d0d0dc62ab837111f626ec45e89c9135612fc14f891913de377c3b5876d101621fc4398adb205e32b473089ec923315dc2bc87470df233621b8c55705862464721837113a2272c31886d710fe2c1c7fb8cad139d0dc648c83711eda390c48c8cad209e40f450f4f6d9c8624644de8fcf1385390e37c85790aee390c66c8cd29c8715dc2bc8e430df23db47f4ccd91cb13db665684bf0df2413c7e086e90c5e33ea721c6f915533364829491995520c7416188cf0e0624647b68e4313a2273c7f48c83000a21b425282970bc62b1c5d2868c9c870a7c7214f6d936a3db482bc309000924662bb857920aa3964613905312320c1c6b8491992320d4c4678930a0ab0e8c82a50538022005482950558dee3e8a829c01310a5414600c801b0581413e25f8ee49e8313242118c2c8aaf24244f585571c67165c4f14557921226fc4d789cd097e27ac49d88c51dca27dc2ab88170fce38cc6ef882513c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37aa43ecdb7133521a60f78bf4905f129460c4815873a201e37d86ea8f7b1bd456447738d4629a451e46af8ca61bec1478476855b26141a989ec80af1bd43b9403d80ae15cc69e803d1c5a1354357403d8caa168c2b9803d055a296c2e6441193ca262c784897480af104426a80571a7a38b4357cfb71a7a1ef432a8d3d0b46356c7f7882f0adf0e9439540578caa168c40388230aee15e42b785a30caa21f4403841108a613543578431102a006422c80570ab201946bf46af8d5e24b240ac43107c62054808471b93e2278c38d89f6905f0e8c63d48238df635d240ac4d51efa0f8c1f48fc3112d201e2bb85790e551f4e2d28a0d00290b7615e82dc8823135451f86550b46117c02f82bf0bca235432f84108f5b192c53d46c987623eea16ac2d505f11aae1d886ee8cbf15dc2bc80148bcb13542f24623876a2caa2f2c5770cb6115c156855b0b521792160c01900360b046b9409d83d61aec4398b0716fe02746ca45059c62181471885050c11114e37c862308a635d432f8257802a00442e5801304ad197e2bb8b4e88a71be435584530c461be466c801088a7114c32f8623063a1be42d585a911fa33640208083105e20545e283071cb2214420f8c5f1b29114e37c862308a6336400986ab8aee2c5a229c4d50d3e188c37c8453017a336400885771621114e31184d50d5615dc04184531de22cba355c4d50d3e197c31186f9060e1c8466c80150e8e24c444f801d10aa1aac4038e9d1dd2165c25a86c90c5e1ba41ce830d05811b264118ae68d5735c418e8c27002a227c42a80f7053607ac17687ad0ede026c20f869117cd197e311831d0df2135473f90550636004c69380150022309c0208bc510aa152c3a3865f0d3e0a6c40983070b2e214404dc41f03d603dc04d8bf08a9717742a5465f8b2a415400880150026168c32287471c1a107c60288508c471be42bc8d828be719646cd45e18cb218220a5c55b0aa605940a5403f80c2002401f8579075e34f22a5c64b1b0d087637c839d185500fe0048061007e15cc2bb856f043a152a2b7c01b002610c433087fe8a97002401f80610aee017c00a85438b96095e02087b6843b017c008403f8012018401e886900c2168c01f8061001200f410e86550e55087600480610cbe3e040418a0d0a96251201fc061001200f427181491f4d00f61d68c7a801301842d1803d00c200242ee821d028e064412b8cc5007d095e01e821d00c200242ee831b0322051c0428d090c86331476d421d80c200f400485dd0be6161c12b84db0439095e5dd8012843b018400485dd007a17cc4968587060e0c6c216821d0622188c35586c8801300f412b814703223314683803d04ae06440a38cc500c22fb42ba85430d3e0afc0048af48a8700f412b857503222fb40a38a11010e150c20a843107d2212408b90390c0218bc2f0856e8a8700f412b85751a1206440a38cc500c22fb40c780850ba61764317820505ce150c03f82bf01821fcc061834d1232173c4e887d313e924664f989cf0fa72dc4606454388b2150c1f945cf99361b5a2b7c56f0b9e0c745a245e185ce15bc2e789f313ca1f4c52e45cf8dae220443f8b7f160e173c78e8bdc8adf27d44fd8ef513cd095e01e806104ae138427184db15ea15bc2c34257995a00f403082570bc221a62b780128bc3018401e8cad10d2095c2f0872b12620054008862f1dd23ccc00e45e1995a095c2f085011a120812434c5f3125a161c216851b1f5d1d2670c8c108d5709dc5b045f3893a12842e945cf93963dc4289400988b2212455486010012173c4344257801a196411886090a9e116412b85f28a87150c42446238b0e396c496427184e209bc2ea427784e609dc2ea45578e9226d20ffc22b0c46180a02bc8d508b2223a01ec0610b46155c01e80610bba07fc2b780568aaf00f40ff80610bba1aac7c085568d57018402bc39b043900f603085a3007a018402b856f88ae195c54041d58936125c604405783fe00f47c081d50d3e394c041403d80c2168c0ff803d0736385a01eccad007a138427184db00fe32f201ec061195a07fc02b814702920cfc01e8b3f1552288a02bc061195a07fc2ad855508de1164554856f18ca05b4614807f007b00f402b403f89c2138c01f421d925a1aac53e85d483ab138c0ea41ff843a24647b580610bba168c0ff864d0ba610ac5f541ff80c2177452b82bd0c8607fa52bc91900c2177452b403f807e01042ec4a579ed6074c53786430f4a1cac46a81411efe2baa10ec06117da3dac641821d09b6295c043842f0a3e14942958d0d021d295e5f6821d09b63dac0308c551552154c59f85ef161600f210ec0611906295c10e8b0e941b10ac5064b0f94ae01845f68f6b03a62aa45874bed86361a0a52bc06119062fb452b4c838b46018252bcc8318de295c0e98cbd89c2015c0304c838aaa051c6378a5700c22cfc02b4c6f8dfe152262acf6b09b6074c0068c37802a004c01e421d9aa608745544c3193060a744cb4c11938626344bb895f003e279a5f6ca570cae2cfc5f5cb0b010529be7b581d3001a0054009804114dd2c3e006801500ad29be7588fde80af10c47ef86590026414c72c89311d3a015c00e41ff8baa07fc0da8b0f1b0d22fe537821d8ac628ac45f8565113608ac10e4a6f94de1a747a2862508a240043684a6f8d3e) (ReplayFast.packedGroup 6 0x15cc2d1865d0aee2c1c35d860b0c0636d41398e6308621eda0e1c4bf10ba216c4328b2d160e2df45228d171c7e40aa06cc8230ae6036463189ca81b3070c2d1865d01b20f7420a8e8881b31a8c0e184bf0b46208c244865d00be096c2bc857710ba218c42d886515a22c1c59b8ceb0f062df45228b1911e6371473684150ffe1edc0fd8f7f03c209cc30186090c1611642a78fdf044a1aec6e280ed097e27cc4cf8975184203ec4ae836901b2262a1b4c4bf1cda40bc5a38c4b050616445c08892844b2c644d689b1131e259435e858901f63c7c0e58c4a8387168c411803d091215cc32e805f115a248c47589b5137a27044d186a310ba216c4328b2d160e2cdc50c8b7d148a345c71f8e6906d20f7420a85130a322fd40768225060625f44b381c3151d0da601e805f134615cc4da88ad0b4619742bc857713220a940e484150ffe1edc7bf81e104e6180c304860b08b2153c2ab82ed1bfa3f7c076897d01b303647e341c98a3236540e4432d8e1e20ea195c85d10ca2c1c52286bd0b220d3470142d382ee046c44942ad854a30b2112c2af0d91066e48b8e211225054655b89e4828b273c4ae898b0952267a071c4650b1100f6229814506e200f202bc3a30cba1bb201ec22502e6114c0a289f1096a00f44f582ad135e24ec48188c500ae278c2cb80e31ab6157c11b89f70c1a0e0438d86bb1442100c43688770c5e18cc31a87b1148a3f44503899d0f16289c2c982a503520d5c0a8832c81c700f4229814513d6278c2cb8225010e27c425a82ad135e015c26a8b3f0aa625147db89cd01c6107c4c4829f033618bc2f78a1719be1834412882b13ee2cdc3eb88970da210f4061834d05a5066e02b84d503361552112c453028a278c4f882ad00ae089477a89f6855b051402b84531c52017c19588710297351c69f4145828a191402b86ef074a052a0cdc1890ddd052e0a28f1b028a052c01e84530cf6015c3228cc30ac215743d284b90df61a120a5c0571029051602b803d09aa203c15683690296148429484b10d46218c530819b0812021c4a281451ab6179431786a310ba2c1c35f886314c22e7c67584e712320d5c35d85f913c2266c2cb830d18b225c22fcc23706462f6430988b912aa1cbc18684b50f9635a44b645e5874a34ba204c057007a13542048aba8337015c26a8583033617940438145133e3f041868d2f12ea27943178c5a8bcb015c26a85830336102449844b180ae00f426a8583033627a425889ec881324f41df8f14833713542af90130449052e1568369007a203c0a5819b0812051439485e4828b015c26a8fd1055e1da46b98fa500fe17e40a2855a8e531a8c4318b9f0896216c5be8a6110ba318c4e588ff118226b47b189e113362d642cb82a51d7207ac0f787c919ea36545fa8f3a8bcb00f40cd89e909632f644ef44098d4621745838ee90d75066e2298057055a0da401e84090296203c26a89ed1262232449f8907139e27cc0b984b5083e1a8c4318865173e298446a8a451fea110c31786330c6a0fd47e8873b0e6e038c4cf87291ab6164c11b89e50b2e12c45f88bdb03360112204c4d50abe2cfc7db80e286d30ab402b8e2906d2019c158839d1f150cae32d845715021792156c80f00ae00f426a88550f7a10242908529115e18bc32d8abb055a1a8c42e8863160e2cdc6758a61125a0caa4a2cb3f0aaa10cc0c3807a925b18bc4728919935a12d4559866a865705cc4c588c9127e241c4f989b112ba2f7c4f284b506561d4c2cb8aad19fa170c12e8bdb083a1cda457c40900ae34bc44fc3bf0dcd102642a87bd007a22bc317889f0d46218c46a86a310c6298431784e712321a8c4318b9f089621745838f9d0d4621745838e5710c629845cf8ceb096a2b14335860d0c26271c4c1841f1bae102421e49198c5e269466f89a891ab29844e78cdf13c9227e01e88550f7a22bc31782ad93d226ac4f682ad096a227c69648af90aa052c3de8057101e1a8c42e8b07202a334c4988e5f1dd207720a5c057007a135450984570296157421a84bb1665227e30689de8f7b015c3de4855901e015c01e84d51c5221c41ce836303a63dac69b85e50e8e00545d58abb10aa1a9c3178f2c90e3157c3138a84901f015c357c65d203d089626a855f1f42302a02bc577007a114c02b8c75044a27c433d86ae844b114c02b84b5007a27ac63a805f135e15cc4e6841f04b631cc4fb893b1206231426a880f087a34641fa898901c6356c2a28225190d203e3e887cf173e2c1c5be8d57101e39a428c863310e21642204ce3f03ba1cbc30687cb081121f62ce8f4080af114c2b9803d0af215dc02b86450cf61bec70686af08ee35c43a38e59052e107c3518d2710c607ac5308b591d39015e2b9803d0af215dc46a86a310c6216c5cf8a6116fa22bc22580570cbe00440098e591ab21f1400e82fb083e34745e98d990c6635c434884cb01f637aa112c60b1b41015e2b9845311aa017c02b8e070cba22bc351885d160e00f426a887d01c6356c2a286bb044a182c302487d8d46219452283f510fa2a5c4e5487d8d46218c5cf844b1542227c17d887c915f22bc02b8e070d46217458388e51ff123f654b89ac915f15e42bb805f0cbe004400988ae91ab00f463189e8913f1a8c42d8b7d10c629845cf841f1a3a36645e9843d1aae02b407d8691090e)) (q (ReplayFast.packedGroup 6 0x543fd87c500622b8436d8d11071e1a8c42e8865165a2c1c5228d170d761afc6f68f3c8ca7142423c8c988c6b1304782461389a628fa2fcc46d1095179601e899513ae19147064587960e2b4426086bf0d7613ac123815b08d2015441a8ad1098213ac23484050c3512262448d7a8b0318c473d45799d7e1fa22bbc0630ad915ce4018873110214e429d8e610a4115be3ab81228a87386401e83fb8a860fec4da4557920a27122a7c40513c9150e1fd8d3084e309c45da45218d761afc23181551b2d14460878d0e85bb28ac16e834481cf149c05880e709f3149c2698e9b1505039e29384d301ce043e043818f16e6372a073cd0f021e141c00c8567081902c6269850901ce02c400c8a831fe6148a258c6cd0d9e189c56644a98c1e3d52244c7cf16fa19a216ec2bf05b9121e0e6860d1d7d107620c841d1411047614e88171042286439187a3012e084c08e82d0890b063c21e44658d361a741f944539f66213a21ec581007a161a219c47d0ad510262d483f287f7130425f89c487df2c4c4e843dd807a1604376437585460fba052c0a502b62872195c7250a290c5e1bb86ff0d990bc60dc869b10d6180c2388608847326bc11c8988851f1b84371819284f311bc034425b83c21ea2101c17902ee0baa0f6c9c3080a279a0e9cd81137d01ee00a8f8480bf194c576403d807a017c03d8acb00c1052e82689a2822f3e5c18b40a987d210c203dc05f015201ec0a58d1f0dce1bec697848909b600f422b8a13022e40e465741d183a22702069c9ed1976261203dc0a909b6122402f825b01a6351c0e983a5100e01ec01e85350a4101ee6a384db007a041403d89450866045c81c8e6283a7017c12d80a909b6034c1d28d3c8237080c4d640d3802230da054c05f007a052c05480d30caa168c373811b010e115c6a98fef03a60fec244862c8237052c02f803d0152034c2d1825b0235076e5688b370e2a13aa0e9c4570b4629fc7f786770eee1752054c0a900be196c44f8f1483a326e40e1cbd91379067669d8dd717ea0a3a08dcd3d0caa15ba054c489029600f412d805f0236074c1d088070dde18bc05486a310ba2cd4583886319d6298449a81c304f22194522885b16fa2b446eb8b19033a0bf450f8c171cae338c65d86bf0d760d547748469144e2f6c0b98a0703a20bec4c141d18b2e3d640f681da838722b449188eb1382268c82989b9137a395c0b98f5919fa38fc3068b2b034e077414181d0823700f40a5825b0656046c1d28fc91555046e01e814b09120cac02f88070d46217458389350236273c4d28375138d046e195803d0912017c0a588070d462174583893515a2046c58c819d05e20dd44f081c3132d0dd62cb8bd91dd90bc62448e0685a718d4169419d936226a45ec89ac8237096c01e88ad124623ac4da89c11346264482989bb13720a940b985970d462174431885b10ca2c1c3e48a6114322df45228e57033a171c2e285110c5e0bc460a83850df6046c4de419d899613240f881ef14162fd44748d950eca170c0ce84870b210dc61528c408657096c02f8d3d0caa168c2b742f3836a08120e9cd3d0caa168c1d9872a831b07ac10a414b84b6017c01e81d3031a052c32d845715023e047c1855b022e05040a48069065621320c6c3711a7e06341d7837505e50cae2d48a4883a70e74195805f1ed6074c12d8f150dde00540098645003a24c45ec8c6886e3196c1b886e686eb051c66288bf00fe17ec5b0432b80be0caa1b8c45715023e047c18c670d8a08ac3024369851e2f6a195c6f512110bf621288f285e70ebc37742d383e23d62147c70701f2145213cc039006a0dd44774275880a2e8212dc05f0d5d093620a8a5c844b29744c14203934629744d440d98cba1aaa02fc03d0aee15e402f865f0b960044009804101b21edc03040d980be15dc2bc8c7501b21d1c2b98e59007a414c351885b16fa3d5a06cc05f0aee15e4009865f0022150a038c5cb0f6d017e02f803d00c2036403841c9806a1d4206cc03d00c2168c32e85770ae609e413a87b717361822054c9cf09f2272a02fc05f0ae600f406c80d309120e8c32e80a9139e13e40e489ca815302a402f8573007a036406984890cba080c37d828f0cf61a3425282f30d4d080e12d8e070d4607ee25f885d10b621945968ad116fa291468b8c0d11e6371473685890b1a121416941e5897e217442d87c916fa167c479824d1b8902a602f8573007a0364069848904b614dc456892311d626d44dd89c1134607ec4de86a302362174431885b165a264458387b314c22df468b8e690eb207942128737015214543488bf5040625f417e8967137207147674203807a017c4d18cbb138102a6054817f05f62de44be41e591d622b4289869117ea171c18181e512cd07ee01e805f0912270406c857301a60e8c32e81c98df60a3c33d86870d1a182c252832b0d45046e15286a310ba216c4328b2d160e28645be8a451a2e38fc73481c9084a1cdc07d83870a2a21a417840d9807a12241d185730cba017c12d88230b460364481893b139a26fc4f889f703f60b8c10183dd082a089443988770fd62dfc5228c0d1e6e16242c680a102ee046c2568750844b3ea41578c45147d07ee01e89bf0ae6273425f890304b626740fd87f51016371461085890b1a03ec25688931a2e055c54e41fb80be) (q (ReplayFast.packedGroup 6 0x1bfc00440718a06141c23d891480bb08ac566400986da1b3c038805d007a157c004407186da1b3c15880170f36018c0b6831480bb0db436686cf08fa0ac442c824f159a01a408b816d03660c52020cac70f721c4a00ac5c107d61762009c6f919b224f46c2801c8023017474c8013002a0044020803100e21d1a02ec01d1a7e1a8c42d8ac7174a017203dc2d1059a056c12385d080bb004400a801300621d1c02085808077038c2754031803a34fc354885b158e017474c86d7002600540088031109e017474c801d1a7e18c403d88cf1436120c4298c71102500c602e8e990076349c00e8d3f002a004c00886a310b62864018880505de2254052c1eb0a1900c600e8d3f00ba3a64351885b158e1b6c00980150022291c2e581bd00ba3a6400e8d3f0d46216c56386d70c7a004c00a8011014a214c3fd87c500623a4417281e48063007469f805d1d3200ec69386a310b62b1c5b486d70c7a005400980110ff600c41c88a0703d6323c146874f014a214c50c88630f0621743e282a91bb60cb434a8dc305da03fc0218e4d042a07040c2432d803a34fc01d8d270d46217400980150022214c0f5886314c2171c3e280310f92106448842a990a61f1401886910d26167c2ce82ed1bfe1c3a146c01d1a7e017474c86a310b62b1c36b801d1a7e017474c86a310b62b1c009801500220aa4177828d0ff600c452385cb0c7618f439d8391037b06f442842ef9cbe00ec69380150026004448e88048553007469f805d1d321a8c42d8ac70db6017474c8015002600443fd803105f635c41c7839106590a3602e86db1d31029600e8d3f0076349c02e8e990d46216c50c8ac710c6298400a801300221fec3e28031051a07ac5b480a50d260a7415482a718b2397c31e830f184e0dfc387873b072203cc177437f851a029400e8d3f0076349c0f586a310c6298434984190b8d029600e8d3f0076349c02e8e990d46216c563828d16d2029450c885d002a004c00887fb0f8a00c43e48af31a22167c2ce838f06fe1cec3878e590076349c00e8d3f0d460054008801310b628640f582ed0082291c0778aff184d0dfe6888ed5065b2da439d428d802a004400988510076017474c8a470b960bec72f81bd020e20120dec3971a020be2052c05d003a00440098015014a396426484cb1a7e3a6401d8d270d46216c5638b6910c6298434887fb0f8a1b6c20f8d1d0b8e05fc47040a5803a34fc02e8e990076349c351885b158e21945228b3110ba2cd45968013002a004402087fb0f8a00c45238aff184e010c36b86db0c7a099433b8e6b1d39017600e8d3f002a004c008803d09061aa442e805d0982214c639893108a608340de405d803a34fc5528015002600444098597051a24c43e4805d1cbe2cd436a803b1a4e1f14018878314c2029455b8b2b112a165c0f58c5905520a9c29f8b59091a0f441968640814b005400980111026165c01e8483051a24c43e48b350076349c7358b0715a21fec3e28031037e0714052885306fe00540088013054a201402e8e5f053600f42eb83611a090dfe41381bc814b229c7ad84eb07fe16cc05286c0851b2cdc59a801500260044409803b1a4e0a3472f805d039a2e1c166860b069a290a146c015002600441bf41bd802a004c00881bd10a2007469f86a310ba2c1c35f82fb178506f600a80110026201400e8d3f0d462194522885b14322174583803b1a4e1f1401881eb1b460e1c1c286bf06aa362201dc0150026004401d8813003a34fc1468e9906fe24c4181865f1ae100ee72f86e30076007469f86a710b62b1c14686d71d3100ee00e8d3f051a3a64353885b14320c0c6b8829d1ac6005400880130b9a21744008de5166e2cb402087fb00761f1401885cb0dda01ec14b85c9119e1d1c0de89310c76086c39b81bf059a0d6472046ed851a3a640098015002222322e6c28d1d3214dc2c283031ae21734371c319184d1b266f686af912616322e6c01d1a7e1a9c42d8ac71a221b6c36b826b0c5e21945228b7d10ba2b44009801500221fec3e280311d9614bc6a888531cb217343a38b69191e381439b807b17b6286c498835916091aae2608ad4851b007469f828d0d45175e00a8013002201741528e5f15fa2012146c03d090621745688015002600441468853098213ac2028e9c851b219452280150026004414682970df62194522885d160e191439089310d7616243058e088b93177c2eb45818b463f7a2a5c81b0b91095e6fa8da6803b1aac72c8013002200542a5801d04ae1d1c35785811d311abe0098011002a152c00e82570e8e12d43558e59007a120c61e866884af095c74c8013002a00442a5801d111a1b5c0098011002a152c630801c8d571abc183852b0022004c00a86ab063620f2357c0150022004c56c84db09061aac429854b003a0c741888c271cbe2dc4765454b802a004c008831b1a4e0c1c6b886af0a961d1c0f5803d0906204c3648e59083e2d64415876f0cd11b26357854b0e8e005400980111026165c01e84830d56214c2608405208a017436446af86361abc364c3111cbd1abe009801500221b2442986af0012120c2608d271026007c18e8c268d930c746138011002600543558e591a4e0c1c6b880411dce32e43a346af85863eaa355c52709a62b6233dc0630456350a33bce051a2e393a32fc0110026) (ReplayFast.packedGroup 6 0x2f605e807e816b02d403f40b9817201fa15dc4d900fd02ce059807e829b0aec03f409f813e01fa00cc0190299044e00c8112802f005c0a640d98112021421e80d890ab21544ee48599302041c4d3485593ae22444ea48538c5e325a428c9f3109f37e44f6484d9b3a147a373c6f919b21b9c375865b074a007205dc0bb022519be5e9866e909723c46b9807e907b2b1c7eb482793f626c44cf89cf0e362572409c5310d6d203e25f8b1e857f0af415f41e58b4621840f247fb836211f436641fb90b607ec56381b28ea33d8c18e89f113d2046449b88ff11821a8c42d8b7d0cd2275c01e89f517a6366428c86910996235c351886310b6298456385c70db606cc532817f0ea11f2e07085610a0d1db614e85971c2107a60f581e886df12c41b783d9159a1b2a039c07300ea18fa357c7e715a21fac5638b1f1016345c68881b30d5d1d1e56b8b948e3f0a740e68de88dfb2c9416646e19d9626f2157c69b05660aba347c42d164518a61c48e2e8a3b2f5427587fb12a9007e4ae801f1381137e5b6895e803f262c4ba801f13c90f5e2bd8c3887732c8419cc65b0cba004215ac4df09ba1a6428e857d0dc23f7a157c2af056a3adc62140e7860e039a18bc29f0ed9094620f8ed117a5039e18e831704a2177437e80e7067218a44dd431781ce1bf431480e700120ce418b82510bc626e44b38991129e268c33c8597054a026c3e589b507722062073c339062e09442ee85e301ce0f5c3a38967137626444a7897d0da619e42cb8043053a29d21ebc33904a217741eb8a1b13750f5e5cb80e706720c5c12885e30b2e286c4b3894f0da619e40218a7481cf0ce412885dd0bc6260c4b689df1372265c4aa80e71dce271a19cc31d07ae1c7c183831704a217742f183390d1e2e5c5e48d6e8d1f09442f185dd062e1c7c19c83d70b2e1a3a1ebc71f060e0f5a347c3170e3e0c1c822840507ad0ce64ef898512de007c4ab4317863a0c5c260830704a20ce441383fb077217742f186fd10260024407431784a20ce4413884b0bc60c5c18886d2862f209c12885e30bba0ce442683070cf222b441e831d1076010c109877f109e187c18b868e909f0ce4413892304a2178c41e884b039a177442686950d22199435c8b35166e2e1c2dc82cd05a2100c12380cb190121364ea84c11375212e4e984c1137120f64b584c112cd20ee4a784c112a520ae07a88e0904f1bf439048219326131c4ca481b947227ba40ccfbf13850f5e19c82510bba178c37e8983186225b44cb89df03d620644f383b91436271c1fd89b9083e3d5c2a587fd0c5e0f5a40cc2510bba277c2f1896d03d62064174838307121a0c4d448198672274c37e87a715a231e43908ecb13710ce612885dd0dfa0ce4030481592f2258c4c8801f1295204e35589948e8f1bf43a38a30901f27744e9896b12a6269c4db899519ae2752355c9d312d626044a98f5f136d1a3e4c084c112f91a1e18a897e84a3187c1284495839a1aaa060c0c100fd096e20a825a878726cc14f898c84f71a3c4e142518dfa1b2c366816f04f601a4128849484f71bf41e1904884df09ec1378686900f1be410448058dd60e9400846e388fa00b437148018c921ba23fdc405129d10ce36784330d991fa649e89411946004238dc0f7182630820dbc1b70e351f6e6278c588e3f187c18b46758eae3422339c2b3056a01fa324c4a108790afe15f807e873f191c324801083bb1c2c1fe8a26808f187c305862f0c9217c432386430ce619d4322801103120edc1cf81dd13f627944f687db1316267c4f689e507061fa44ba8047063627da023c38313ca27b44cf898b0fd225d418c829d15e20ba40f0871f150e06fc02347e9853a2e1c40c8a4c8fb7165c4cf89fb043626c4186897518b229843d580a484370ac41a441dd8c8a190c324864700220e7c317860b07061f6c4f389ef1342165c10d89b3054a07741868a6312ed07764d989a113de279c1c1898d1f2a25dc18d8f9b03b9086e32486470b01011e023821a8fb718bc30583831b211f2e1528ecd1b451f1634c87bd8c06126c30347a98cae35b23bbc69909ba136c3b4c6030c1211c422d4765892e18223abc4df09ba01fa3a7c4790a111d1e51586fd0ace36aa395c9e90c6a277a394cc1d13c11c965208f068e3733447a947158afa0042376ca4b12a51b8e1a28f3102ca01a206ec0dd00fd1b066a283448cef0a7462e465f84661f6a326ce8b0d75175e2ce8e0e8ba30e941d180308b9b0044102850083cb168c32a81e50f6d172e50789f488d7168c2388c8908d5172669588b88b831964008458187360042271c4e309c201fa040c4c7170501fe03f808088f722045c94083990e27ea040c08301020042235c5ef0ba5114e22989f90d46187c305885d160e1aec4fd445388a6177c3218f4c88a71c044fd83d10c1632544fc43eb83da3d821e8c5df052e0ece1c286430b461a2445b85d2870b190c2d186210d1211ac300413d827a15621bfc1fd0bbe0cb21b6c5a30c9a1bec60d820d093214046fb8a7e865b168c558431592a225a44da801f138d0bbe2d18ae2855327dc2e789f88493092414c428d9a2206cc6c4424f8db62a8c6d34007838e001c01482cd02b6379a0f2c7770c1107062be857b006106f601a8037012e238a0d9c6d704d61b6a08bc3b30021038e23d85028013)))) (q (q (ReplayFast.packedGroup 6 0x24ac48d8917121e0a7424a419b943e24ec2ee893700960134035806d00de0124125820b14ae066c3c287810fae211c74b84051246295416c893e864718bc1914a57943e0c4449d4a55812602547474a1f8d4a218c3c186a10416024c047821503c21aa44318b9f0bd6168c04780950c8622742ed47d39e2e0a1a2fcc083190912b60cf8170871b0e342d485ab029212b42fc8ce71ab635143e944ad8b5216ac0a4869b0bfe11446a28348871b29541c68a1f08a2115c6a284ad0021287e3f78a1e94ab0afc15e8459143d0c5e06783168bf31fbc2fc4a4988b20afa523cb7d07c1290e2cb89c69413240c4628a0887bb0f3414c8f0d011202141ee4a418bbe3d322ddc3d50b7528c62de85b708063aec77b8125047e2f6a512c03d01070c6c04142c7858e31f2256c14714a90d46256858884430d4411046c386b61b0a1c6c3991fb211441c64a1d8d462af433842ab8b360aac3b1494395a22e8c075481f8e5e1c3c1e98538827b138c0b7816b027a1164060412582b2056c09247a181b614223b7c01b0b560ea23a4c7570d3d09ee13d8f1c8c470afc34f427b8c4621ca041ca1d063a09ec161874912ee0c744af8043128623344f381cd05b227ec04186650ede207c3c287a1042e084c7a581e114422e1c47889ee9443097430b861914491dbe4f382d901061dbc13d89d11e060c744af8d95060e2682041c9fb010627d250fc5f91f6a356a3b6c0050055020e306808284f70c743b68a1d05860c1c4d0829d04f52876188898c942729dc5ba476d860e134c2938a130eda372c291818f1a1e194a50bc52719960c440584a138eda242e26985271b96148c0c7890a8edb25dc4af8043082a1db477589f48edb10544bb89e71342134c2938311131a332c4f78cb10eda2092425c0db0a0d026e34a809a8313062400b46e58562212c11988bb0cbd126e15b86e48753180c303849b08b50e9e1a183a9074e0042507c29d0ec503d607a80f11411171e26985271932171c2844417898e0a7420b4a0d8a5e267a4a2cefd101924d649a83f10aaa156424c8010926b051c52c466b8cd619c411e82611a911b96372803e926318dc646492d8b46160c42549198c2216da253c4a70b112456002803f005524464eb8d211d96261a485cd0f2046103428449058b463eba38ac16b068d0c5e2cb840515ba0c5a325cf49005513d626384f48b8f11e45eb42698b8e09a42e140ab90ba216c4328b0716fa291435f8247015505de2bd871481571f1c2638515186a163467187c90a7605dc0558bdb064a3af209cc13918a62e4a104c6fb0c960822471c8e3030e005a471c0b7030e0062415cbdb0952073c2de4735958e1b6c0d9873702fa1cd23f6c4050d222b0438481cd039e071c692872717b6119c2798445019e0112375c6a3161235921c0c5df052e123c34442c58b2e2cd458387c916560b1435e41af844606ba0e0c5d103821baa015c7ed11c6268c4d48405005626b434884c1070220aa3f6c8e3134626a420284eb00562dc44d6402b863a2534485887311c6268c01585dd062225ec067870301ce26c435d860b120a1fb452989a90c863d3473c8964920b238c48289a29217238c4d1831112f6033c3f589059a1626a2478c5dd0659238e16c8311063a253401588e3135a1774381831b060e2c0c4b28f89131e2e5c0218c6d11df2c04473c1e10659238e33288e19362224443b8a4511f922be2c1807e913f14b47b2482b91c226c23aec6730d3d00ae18d802a8a3330bc334402b935600ac28c875d135a0c744a686f912ca00f44d384890bce2c0c4d2475d935225943ae88e2823b04745c3475d807a269c2cb84c704a233ec0f5862f1c1a263a2b9c3f5016114663ae89a513660c1c4c789ab1352165c454891f083e235c2b98b7f189a14646cc90208ae726cc4d5857301ce26c44d4875d134a165c635863d11ae107c183898f1152247c473880d1102345c7028d110636281c4b28a2717e22bec735451396fe3134289851916b202b4415475d860e0c6c4b289ab131e07ac015852709a626a43ae80ed0a4610545ac88250eda0c444bd475d9356263c0f5820b063a0c444a68b971f12010c580457393563fec4d882d9005700ac183898e805701844d3889f13660c744d489a3129a0b8c4d584c10b2e22a448f88e70eba34445b481b31fae1cec073802b136220344398d17115e15cc5cb886e8ebb1304440887f110a00ac3e38ddb148a1d7474a8d51154e04da18fc31f1e39227e4d489ab113e26b44d1893911c7004c4d2489f935201844d389a30dee101426089ab179613ac30587e716fa1ee45c486450dd214e46bb84471f32227a470ccad134d21ae0e3886b1d6523562af8f6e917f2b1c68848af89820b0c454891f0d7e1aec30b8d9702b605546d9489f8af615f466948959ef6401a448cab30d75223611187448b0f2b442c388a690e30a8c06482d090d71a4434a82c883bb2e3c2db85b5038e0772434c14d0d3d09462cb825090c312d44f9484d9c2640d2337c50f0cdd17e601e85f88fa700f448544dd89ba21320f2c65503c904e615281388f971d5c7e544e189aa1f2a177c64305dd136627087d289af195462442bb807a37820a6c4d70575037e15c814c80ff037c03f413f827e01fa0a1c14300fd042e085807e81af035c03f40db81b601fa0a4c14900fd) (q (ReplayFast.packedGroup 6 0x8b64fc89e7155a27ba09ec147027a0afc760839b1d8d04f615f84d50322063c1168849028e0d147638451198a04f4034492f89c605242ac489984ee1d8a146c4d5126908a614e82a513162bf44d841ad853a220443f888518a22c1c5228de507ce1afc3be838f1ac607c436c403589ce14b444c803481ab08a40344035806a1fd45bf8b07101a220435f83e7051900d614e892b098e36640178da71e4e00d443f8885160e29146b283e71c0a372201ac0f9053a06cc01a85730f3a1d2c2e081ad1d760b441ad80d4806b203401a492b898e06ac3e4876b07221fd4405887f0a5e00d2494c97f098e2602493cd4b1375248e52189c8923f25fc1de89488a43200c43988810a7614e45c98520923716cc220491793c2039c4f249138ade11023fec91312e90ef620f81eb01ee2f9c76987fd0d260ef2489c9cf12ba3b9c4c5490f839a2c1c59b8ed705a211ac06285c0812727244ea895701ee095a019c033012501260248a08906701244194907809200cc51849038092374a47fc0490066250a40fc0330092207a3f6c03300921fb22c3c0490b0d1cd602480330e6903d6019804901e919ae024866a9057012441548fb809228820eec049006607720f4c03303d1144e02485128f8300cc02487c0912b012401988948d5f00cc35744a9809212a2003c049000d0a36019828c883b00cc024841c91ef00cc0248ee28a430124290407b809201ea475c04917090676019819c86d300cc024836883b7012401981da91d3012479541c980920722473c03317e92136024884c91bf01246a448db809200cc80c48cf809200cc557435d80920d720c2c03303092276024803317dd224e02480331df504c601980490261211e0198ef6905b012401989288fb301246cb47cd806601245d942f580660bd23d7c04900663bca3bec0331b110b5e019804905ad05ee024803302f51da60248e408e7701247344737809223a204cc03300920262399c0331b851cc60198d248e5f00cc5c7428380660a0a391c04900662c9a38cc03300922eba38bc033009239ba387c049006636e2385c0330092393a383c03311251b260198c4a8d1b00cc730468980661c2a2e0c0330e1d16ce01987068b5f00cc0248a068ae700cc024873a8adf01240198736892b00cc0248718892300cc024873080ef00cc02480768913012438b447780921cca02ac04900a911ae024872e88970124513444180922f6a1f0c033009234e21ebc04914150c8e4408c4d16fe0f8466f895485cb22044428b7f148a2a5c4f483e11a4109de7f089ae84db3f4c4f742498c1212643b4421193e227ac4f1897313f2267431881eb07121b720dec1bd1a2a0bca0dec609093216143b48085003608120c6c7a90b8100de37d83d7006d02564718522807309b41244035806606cc68b86c8806700d448186a910ba2c1c019860b04221aec4834033837a00cc47f40379f5a0042019c8f7006a240c10889070d4600cc01c8863173e110c25284410f0621745838095006e063446d86bb0b6609da04ac0950c8623ea01bc03700661a241408297042a236a108c211143606f447f4277806a240c01b80330f99084647b88eb006a240c3518863173e00cc01c8bfa837b00d41088902831b00d4481809511f6177c10888fe806b0c6c46d831111be391c739877d143200dc01a8096812b02542cb88f6812b384c416872304ee025413b8e13105a1ebc0c68309037909de46f83110319017e02f8176833719140cd42118d462ad46e0419b927a1744374418d920600dc01c8ac311ed025673988da812701245be8dc501f22b1c40786db03660b947404091846608ac0a1813b089e01a2047c091011e187c38086cd0c86187c2d186010e0229c450a409181ce278a047c61f0e021b340738367135e1994467806f0e021c844df84c10c3e2a4c4c4829f080a27ac2cb904480df275c07389d880db11dc248868c80d7267c5028996804301240108033145101265a1893b00920c6c489404d86ce311a00ac6990029012e09f8068809337740248923012a018449584c10622245c0c6892e8093024c49f8049195a24aa024c311063a01ac036804b00de0124026809510ce024c49f80e7126e023c048890f0912249c29380b1033613e43ec80ed0add024e049893719c6202c5838f1d125d066e74b857308950636035806d009601bc024804d012a219c2cb8f00812702540488311122e024c74b844b07ea0c7450b890f12460184067892b175a16bc45340938fb21c8c724806b00da012c0378049009a02544338093011e063204ac19b04220c4449d808f012a1a8c4318ceb173e22742d18ba70ba60c8c49b4211892a24fc049806f00da01ac0268049012a012c1088937049618343388917108e1e047104211925e11ac48b819b0b46082c1968277036a08140cd832d03c208443c188630d4e0c1c49d446b8c86245c24a893f0336168c037806d00d60134024804b0496246c235891f11ce084248fc77f1caa247c1b288ba9237012c026806b00da01bc024819b0496125449f8ba7065a29fc1f481e1057e084448f8e550efd11ae025804d00d601b403780490336092c3218917092a24fc2d1891b03c208443bf8e55123e0d2453f86030f4a05042354211839a024c04782109237066c1964495925e2d0c49d82d9195a0c1c188831d1246) (ReplayFast.packedGroup 6 0xc744ae804310c238dc061850907ea251454b43bb8d56082c12889cf055a0c744ae89fb077618bc2d1844309aa126c4cf80f7199a26c409e862308b2222c304823109b1126e24d83010c95110e156825113f60eec4f986370c7218bc6e389cf04a201bc26385a304160c744ae89fb13ca232417180f70a5e209c12787f507060e4459b8b0b0b5e05344348ce50536262c20787c905a2031439743bb93e609445a489fa855b094415689f285e71c1c2c842ad909e27ea139c27305e508a611487c884a30c6c12882ad0dee110c3d68b0d1f820eec6b344438622004c4f68307063a1ff44cf42518026273c01e81bb098e0ab42f185dd12ea27944f685971ce2094467c81eb0c5e38344cf42ad80261be44f284430b2e00f40dd89cf1ce2131c67d862f18fe201c1d0802b055a267a221c9ed063a257401e81bb08861fe437c8013139e04845064443863625d402189e510c21e0c5cf8443082a1edc0f0831112ea103c10946ab863625d2335c16311c5172606480d1123501b614b85df00da174a1dfc259051a31cc16c8a1b05f60c346428fd711022cb43568211842226ba146c72105620a3416d8acd071b0efc648428d8e42226c072830d077e22cc02c8d3484b30b6450d87510cd6286c16c8c73071a1d44351885b158e21945228259159a08dc63188c112b227a43558e05154e2da46a8863d1225096650d87510dda0d9c351886319d61c4c4328a4510b62df4563885d166a0a3463982db1bde182c0a788550b9209644f489e11c0a2da43348773150e075c1fa83f9038e073c285844108d6030c2d982f505461cd2146c4d50abe37bc0a08ec914920a32376c75105b2286c33586ed0e27389c64646ed94360b641c687510cd61a8c42e885b10ca2cd459b8ac7148a1bb4460895913d226b436d8b691aa2381414f870f1b1a2782376c2d90ea2286c631866b8dda27c212cca1b0e421d44351886319d61e844328a4510b62b1c42e87c7166e0e343c2876f078e19ac0a780cb17be226c6f78acd052223f41158259037e0b4414d86950e2519ae3b7866b06421a8c42d8ac7191a18c41818fd28f43389c6004785991e255a335c6a310ba2cd42e4876f041624c43518865148a216c563886319d612d460086db143a18e465f8e0511be0664335823f0ad21f023b7c6a310ba2cd42e4886516622cdc64789df12de12d40e68043143a0dd4483475185b231cc50d8c84871b31cc16c8a1b07561d443b789f913de2744351886310b62e7c5be8ce90cd20fd44ee889709aa157c070889b071a2d9446a47518ea2272a3b7ca1b07561dbc3c282d9191e278a3c2c2d90f091dbe16c876f0f0b318c4f5476f8c620b645ae8c8d13991c8e41e885a8ddb37e44f546ab93e232344fa43ab89a61c8463982d90a5224ec1d586ab159a159c2af86c70dda0c647cf8ff118c63e42376c22b1f6a0ea46448455140a3382355c72109a624ec4514429885234ca1d5c5a90b56036c1d587a08d331a6428345e588ee1e5a15dc9cf15ee271a14cc1cd15bd0a566ea81bb80de17944ed86f1063625ac4e9889906222604639837b002633644db83fb052a00b41bc8a1514e206ec15d8f00852b01bc00989c50bca276c378837b18e626dc14a831113021b34219862702d20a644ca831d0dd91796037829513ae0c6c4b589d30622260446e802b100e19544ea83070132265217fc2ff13290a56188898101ce276c03786f70cca0c744a98295138a1794106864500561ba472a83831e7d0a56009806e84cb073414e82cd19162cdc30c81e8842f019c14a822b0ede3e1a037ca0b1242275c18d896b063a254c02189d30d4201bc4ed88b5039a09941da87810f3a084c10b8f4b03c223ec5c388f113a9099604186ab136e24844eb831d12a60c6c4b589d3039a010c350806f13b622d443988811d6a359476b844b0f2620e46af877f0f0a2cd459887d71e86243c2dc83f5142e271436d86d71cba06cc13287230c7d243e349859b121d24864908a2193a63bd44ed4a1f8c6e16ba490c6ab05b226da126c24d12411aae18384e7132a0c6c18e83110d55282e18889808a233b842888c989413274c4a0cef513ad233e65b89d491332fb41cb899500120b6418d831d0d5521be23282be8d9f0ac479243dd8112021421e429987420c0c1ee41e58dea1b3c366860b0e421e6c31389e3029e05a4504898903ca0a641ce83c90be21ba214cc9eb0b2e00f44ec89bf098226bc14c83a11132233a14cc29f007a276426083cd10de2504181829890df27ac2cb899d0e3e21bc4b9831912b5233e40b87e71476233a0f2c6f5183630ac1ce900d093212740f24a09807a276437a8721137e1304367879b02ca053c4f186cd0c160bec57e8cd9141227ac2d1830d0caa2d4460d8c250b9a33442c14a0984ee26fc2cb88991cee205c3f383ff080e2a1c187830d12b625cc27680c705ad07ce2b9877903e5144628884f8821f043c27c4a0788f23a0c48543b187621122502cf070b09250e0be853a8aef019c2bb43ab97ae159c28342d587560b545a9493f8b46195c304493b8d8a3fb444d42598da2096456649378b46342200ac0151d8524d60a6875c80af10f402b801087631f742d74015829a134c1008014822f0ec408b4849831e2ef2094c129024e142209ec39b027a051c26a84591092339c6ad822b1a25))) (q (ReplayFast.packedGroup 6 0x2602018c5ab003609240dc822f161602fc4ea8031093218040da8177138a31cc30589a7037627644ed8dfd13020c3c17d830d12a6265404e896a806316ac00d8249037200c40dac4af0afd00c658589a70b56006c12481b5037208bc05f89d50062063c17c8995054a31cc4d380bf13aa06ec4ec89db0d4e217472a89810b0612f46d289d2817f16ac00d82b90caa02fc69e8249036a08bc3db850102ee10c205fc383057206ec4ec80bf057a10541de42bd85721a144ca81bb13b21edc0f086ad10b628646d1868d134d02fe32a85ab147e02fc0dc876505e10ae615c83830376276457c89dc8573277415c89950cd6276c0dd82bd0d2e269a15ec2bd04663ca2335c1bb13b21a9c355885d134e2c1c6198d36857316ac00d82b91a4603b437689db0cee269c58582330cd51bb60dd89d91d8612f460f81d68d5706ec34bce8713b11a3632a839d16151a2e353885d166e2c1c75a81cd08820dd44238ece8d0b06ec4ec8685134e0824343cc6313ad1a1639f89db0cef06ec4ec86a710ba395417d898087bf063c1ef466b9e1e399a32ec17f1b89194624a88408c9708c415b83a70cd60d2a2f4c1bb15f227621b5c36b12a5113613e819109420042140c29d1e3102465948d3713a606ec342868b05020a5c4b585e9039a083c2d181e10c02012c1a282bf07d2176a025c23104560244008844d08aa012a2c0c3990b01186e30b844a8bc734dc2d187488a6306ec4ec86a7165a22d421c42878db62772130c4b50c1a3a345ff8261050d144e5b4889489e3269c272ce5510ba0a5217fc2ff12a5069e0d381f489b306ec64a89d886bb056c1ae41179e7229ac08b449b8b3e1702236c9d3007a279a20fc2bd1c150ef625e81d7065328dc353430990ca29141538ded0f8109ee09e846d057e05241a58cc9046200420f9c59716b209a40f9419b888e182c326406180c2267c18489a1007a126c4cc89970b2e0c6c4b186f9062225e40e6827b1336066c106899310422e5c6f943098612267c030c2d900c10c26030849b13321ae419489970636258c18e894b114a0c241de89928613010c2cb841f18d61ebc46b863d102e20243e78e6b17ee144c184876880c3265c4c8849b00c22654260831b063a0c4440a449b89b2266c24d899100d6267c65689950c6a265a24dc49b05b2267a24dc4d90936266a26cc31b01ce267c0358991015317741968273174e168c6658527015229fa24dcef5132d10e640688731102345c2c486bb0d7e1a3423387d8880f1a442ca8cfe87bf20045d44331875e0eb400886510c3e29ac24c860506621b321b5c9b70376276406789d307be1aa2197c65d02ed0c7e14e8ea4855b01dc3cb42a790ca291442d8ac7202d02a65e680a884df073433b40cd804e008c278409b889214e2035c311063e0c74137803d0376130404d8307055a25e44bf88c70fea1f1c29c8ad109d6118427680cd018e2cd4450806b130a402c4c187c9054e207c18d8e6b12c10ab604d830700d609bc01e81bb1d961f9c3f88b7d0f461be418d88d10056201c4848649055a264c4a3834d0e1a3c1c3228038855b00f40dd84c1118e3f9a04dc30700d609bc01e84e71296255c4a4829d013505ee14e887d0b2e0cbc0e687c90ec21a5c3b19045084a1dfc3fa882514a61e8c3f384071e4e21c4817817a80d709bc37c806b063e0c74273881280d70c4418d831d09ce0c7c183826f007a06ec26086b90bba0dac343806b0872292c1564439811a25520dbc1b71d890eee47984390b110c7e009826e86172b1c3dc86db03662da429d817d0f8109be183826e86132a9c2b743019bf2277a138ca971221028e0518153026d09be0418309037613041378271114a265c4cc831f0b2e01e43f387eb1a2e235c30b8619158e1ee422586db036614ec0be85ae84e31304138888110fe22143f58b070f8e291435d86bf0a7214ec2318155048e307418042718106130436d86d717260e0c317802b04e21f9c3f587b9077509c604186d704e20c2a1ddc8730a7214ec35d86bf088e04b4305834d19390c2e39586310e5109c60418d11036613043328c1d13be340c5b484eb0b5e0fdc3ee87e5089214e432687710c3621dc12386be84df0c240dd84c106220c2c137886d0f7214e42238270863f30744cb42718e0617742d1831b0c862e9c19686010c4222dc138820515021db2137c7030bba1aec305831b0c860cb4342826f091e08140da860486170c442df808309820c7c36b81b306160eec394899b0fce110e68887cc87771afc35d82470c6e3c747328997130634446b2824a861721cc1858876863f2204442830b8fd6291454b87288613139c01f802b06221392180c8b9152e20ca156c31f1305094600985308137253c4aa883b209501be0a18344803f0ab4185809b138209441dd806f09820ab41808309003d0eee04d8251055a0c2448a830186020ab618e899f055a25720f3c63903ce1b62156c09b1382279418d831112ea3d7c4c5409b81360c7418382ad07760ef62888a07142d026e183899f13ca0eec4f68597063a25744e7831b12ea026c1de43bb863625d46e38311131627940e6829d063a257415685dd0e062c0c4e7804301ee23ba156c31b060e0c444cf898b053a09444fd8f8f13ca103c1dd84d30a4e0ab422180ed0a4610b4482444393e625d41dd84d30a4e) (q (ReplayFast.packedGroup 6 0x8c400686230bc20fb400c84711a2502460dd804513b600c44ea89d9033a260445a857f07ba192421e86a7093a126442e8863160e395467589a70412275c4e9806d1d6a183410586c30b46223c22e85e504c101b601889d5073a1a1458582050f6d011601889d5030e06344e281b5008a02246be4045808a275c380803113aa061c0c689c5036a06ec4ec819d1302168c321861f103a01b424784990d4600142418863134e0e6c3c183670121011601889d5030e06344e281b513ba067402288590b4605d42c2842f094212642808a810cea06f20bac03113aa067402281bb0b46061c0c689c5036a2774332885906ce021c1cd818b0fe6048c42b8175085a17ac2ec4045806227540c3818d138a06d44ee81bb13b206744c082670c5e168c1818995053a1a9442d8ac71726269c1b380451a6e0a1c043821902450a1e01889d50b4619940dd8e5b13f9099e0c689c5006227540c381b50376276464689dc843310b42ed82190d1d06d66bc8176831b061c01889d50a1e15fc37a8eff006227540c3850f0afe1bd4615803113aa143c2bf8685132a06ec4ec819d13021a9c42d8a19053a0ba40f083a5087a12743db4187831a0b8c0c389c5006227540dc89dd037627640ce89810d4e216c5638b7d036a1a5414f86db036638ec58f87c0836b06ec4ec803113aa1a9c0c681b913ba168c0da8367072e0adc42b83431a6e012c13386b50c01099e0dd89d9006227540c681b913ba061c4e2819d13021a9c42d81b5060625ac5638397056e0d9c1a1823110ae2df445a860b1136274c09d82991e120044728869109021cbc0d98e3b0b5d06d60ce830310b106364ca81b5006227540dc89dd03762764743804d134d061e01889d5037227740dd89d9031a26547438187134d063601889d5033a06e41818005134e0e5c1b3818c83731bd460d418d856e178a0c3c367006227540dd89d9033a260414e8045030e10bc2168122830f34dc3ab85a30a3e149407686a710b6286404b81e10bb606340c38105068e08ac2f882db159a14d2091cd37057e0d141a181430462120a022c5a30706160442f87a8806306ec4ec804513ae00c44ed81230372323c4ee40458062276c026804484b311bc30041238062276c022804d037627644eb86a310b62b1c022803113b6048c143823b86ce1bd41ce89090dd21c9432441238376276409189b7138a1a8c42d8b7d05fa218c530885d07f60114190819d130222d432e83e113a63d6447582670b5d011601889db0b7e06740228259136d01160dd89d90d46274c20281bb13b2165c4d3819d130222d442e8b351512071c02287270e622e42022c59710ba2cd454481cd10c62e7c59b8ad1080a08ec0228fe317be1fb211dc59710ba2cd454481c7039e1c244318b9f15a2101422284671139070620285970d46040c42e81cf038e23fa0dcc6f5127a33640e041238062276c2df819d04b100c60ce898109e206744c088b50062277414a885d10c6216c4328b0714c22b1c5988d6516d2274c75a88951a223c4c36d899502fe0c144a9812300860c0c4b540d983660c22018c031041a275a018c1bb13b21a9442e8b071cca06ec4ec819d130200c44db825f0d4a21745688b0701b22194522886314c222d411d896b0d762a2c220866703723764398425f86b21854536423b833a2604018831906d506e656887c909da167c2ce85c881b30b1c35f4031806206ec4ec86a510ca291433384d88063036410581bb13b206744c086a510b628644318a6119d621745838753037238f46b28030837312cc11d4031806222d423588df04ba40b412f85c50d26167417485c1132a027c15b8d7281b30ae40f0832112d606e44ca82b7072e16fc01882b301b20be46b9810a81b30adc1cb81bb13b232344ee80d905f20f7c5d442b9864225ac0dc81bb13b200c41598aad13a50ace4ca82b7072e16fc317863113ba392c37482b301b224942bd864a81b30adc06c8207078e0c1416a42b3872e1ba472582b705f20f1c10380bf07b906e60ce89810132274a0cec19d13b606e4504422f806205320dcc22f037109261b082b119b60b82117c22f13aa06ec4ec82fb0d4e216c50c8995116a083432286fb006e269c37489c5054a0e0c2e8887d090223a2117c22f13ae190c0dc88230df60db46128482845f067451041b993ba06744ed82c30a6106d64eb81bb18c627620cec1bb13b2058c34340a181421a2201bc6fb006e3bbc0bb40378df6360c01b416386ee311a05fc7991c9608c40bb4031833a31cc0dd89d90d4e276c0dd89d9033a00c405f89d5036a12f44e9859702c628044d382a5074226520dac9d310b6286442e8031070602fc4ea85ab0b2e058c4d38e5513020acc67684af132a271415288d305d625ac189855682c706741ce803193a6058c4ed8031033a1bbc3228940833b06ec4ec89d3017e27540b189db0d4a216c563885d160e22d44ee8f7b16d21b6c46c88db134d058e14a8c73017e216c56381631436275a0b1c8cf13b900c6018809d9a6e33140c58163002d00c6018862f017e27540d289a7013a275c0da832f138a067463989da833b06ec4ec88b50d4e2174431885b160e39545308b7d0e7626046eb88e70b66067428a80f105fd06d62508fcd0b0902764d3862f0b56006c1cf864513ba15fc36b84d310fe286c4ed8e551f4a) (ReplayFast.packedGroup 6 0x1804227845500d23be400e411d808e2c2c0a681150a160c1c06d869b016e08ac06e82bf066a0ac4076852d0176201c2bf82d9003e0d0400c823100c2182c2fb847d10de01a40b48193002210ac18d813d12fe27244e3895112d207ac0e6811c827b131c6a7866e822b011c585814d016e08ac06e80db0d360afc19a80ed100e15fc16c801f068208c420584fb11160f941f189ff00d21c0c0b8819f0022128c340867d184503b616c81150816222c4ff80ed00d21c0c28381690d6e19fc35841158a0623e423e825881db0b64205888b13fe01a438188ab0cfe1ada06dc047161602dc06e8231029a0c1c6b988690b4617fc09e834501b60a5407685030a0e2f5c2398fdb0a2210d440383c50afe128c0c9801c81db0b64293801f008e2c2c05b80dd003221a42d183071ae6036c14a813d068a0d342ca814d00c203b406088af100e020c08a803512fe2c4c4e489c70cca0c6c13c403581ee00d44a441158a4e06aa076c527008e2c2c05b80dd10d2168c1838d7301b60a5409e8345069a16540768115031e085a06dc047027a0d141a68b0b10d2168c2ca814d1ae602dc06e822b02de2b34034818901b6030415e80ed090a085e37781ab8106007c1838019008e018450881ab0cca0c6c10b88a112fe24a43fb8520842f0a7410b89c9138e09e61328968842f131c814851483570fbc3b3829d1255036e05b8231031200740238b0b01ba08ac09e834502de01a423c88690b4605346b988af1fb6036c27e8807078a064c058857e8313011c58580b701ba08ac566801f027a0d140b78069069a21a42ff85a3029a35cc1838061010e062406188af1fb613f440381ab15060ae43b3829d126506ae24e82d48313053417580c0827b02dc0238b0b10d2168c2ff814d1ae60374118822b027e02cc0a1806900220af40c48475027906260238b0b10d2168c0a68d73016602dc115813f00d20af41188143002217fc06e850b08e604f621a84a3100e15fa06ec231045604f47148d5b00221264664892f06821dd205bc047161602dc06e869b187e0afa06ecd7302920d2a05bc047161602dc06e8d7301660d2a06ec0dd016e011c585814d0d360ac415f860907ca140c2968f651c3a1c5206ec0470792062406e889b0ad903766a28b28816f02dc06e818988fa11bc30240dd808e02dc1e482d90ad902de0238b0b029a1414285404781ba0cf402388690b4616546b981490032053409f80b701660cfc1998383060e018416c8581073a0c440c485c703560c6c3d28505042e181413c850a8357020c3b383ef053a06aa0c4c2d9010600641c1862f089a191c54183ef0ece1b7c2638b6a808f037419e8d73067e117c2d584d5031201941d482d905e2011c1f642f188be0e7426a808301ba08bc25e812d1502111c2a087c710fe236206ec0dd08be08cc17887c50b010bc606e865f046616ac30583d9003e0e741b2808310a622ea15ac3af075a007206ec2b5076e037215ac39d01060b6400f85811ae616a422a833b0c12181c317903681bb0c1c030839d056a0b641cd8581029a0c4415f8623069216542d1822b0bea17fc2fd80dd01820bac17885c702290bc6296840d11f10bae0a682bd022a14b43a78294857b149c32940dd80320e0c06e8fdb01b601a415e8493093a0bac27e82d485d711fc27f82d58f9615fa15eca8305721d9c26f841707dd0ae625b8c9e856b135422f84d50b022d0422b855d1ab6156c6a2822b089a0d2434d8fee85671bc41b74295829a14b442542878b56107a138c4a30021099e4e589c70c6a26d2130c829086508263968068837b16a42fa813f069106ee1388a4e833b140c44f850a832300ac4d7418d810627e20c3c1cd1e120a64166815b095101f62d5807c82eb1a442d88ba080bb0dbc362805c82471b4402ec05d1651024632286f306621ba2039c2a30b81011603986d6806307342744019824600c44ea8019033a260402289db03762764353885d1caa269c036809113ae190c5838d6513ba168c4328a4510b6286456388b5054e1aec35f8ded0c16091c1a686010c06112c11985af00963a9c1408994824701144ed81bb13b21a9c42e8b071dae274a048c1bb13b21a9c4ee8865148a216c56380911e262d5a048c1bb008a276c4ec86a710b62b1c4ee81b3033a260442e8b071c7a35944328a45116a1b242c4406d873a34f200cc019032205cc04381bb008a276c01889d5033a26044ec88b513a60a5442e886310b62c1c72a8783158e269c0ba81cd0b4601b44ee857f1dae17a42748eb51aca1b5c04884770c5e18dc3cb87c305120e4c107856903c20d34754812280db274c02289db03760a5442e819d130205d40e6820b1caa269c42d8b7d0032021401889d513b215f41048655138a275c0368ecf082a35520bac19d130201144ed81bb052a217472a89a713a600c44ea89d912d605d44ee820917b2275a0bac19d130201144ed829510ba39544d3885b158e274c00c8191010e00c44ea86d50afe1b5c048862f0c6e275c14b85df070a1a3c6a28122803300644ee85850902274c048c031037601144ed89d9033a260445a82950bd2323442e885b04d62c1c5638eb51dae359423b844b107e16bc688899506060c144b589530d1618fa00cc04513b606744c084e50062275404881770cc20e8c2bd8045134e082437482b50b46))))) (q (q (q (ReplayFast.packedGroup 6 0xc7429380b10a2213e4087847920461032040c31b010201ac00f86ff01ce139c2f386b7063a0942040c01901060204035801f01ce1304004802b183a2b444058a9713d2348418b8986810301ac180891680c7002400f806b0295007600e89c8807f00f400c40358a3e2124291402d80121db200ec01d00260c6c4b4401d83d6082c004802b007a006417182d90df20c7400989510086007401686650c8a30943748fe9070612045dc87ab0f06298410a8213047a248c0c28e2b0b8900b64e58a9710162c1c15d401d854a0664079838702660bb462881808013007401f8019060e01841908009003e01ac45682e712ce00b433c89b90622165c4be86d3053a02644de820d010609941ad835903d22c1c59b85d70f923b5c26784410f1216cc3a28007044606b40d9402d803a002400f806b1376087404189b900c600b403e88d90c162e32016c01d0012007c03589bb043a0074004801f00d626ec4dc830705ce00d40428205010200fc1fd8061062225f414e86d30032020c37e835906b600b2040c5a3003a002400f806b00261d5c04186231d52018e3178643192e18344de40358b46002400f806b003a0b9c01f830700c6004c3ab869f0c4610b404a803501121732031c009003e01ac00e85a305ce00fc00c830707f6018c118800d03361782031c5a300d600441028657176e176c2ee8497137a33dc643402d936a22b4495859b0b3200b41c783910efa202c4048b071e3a1f32016c6db110221fc5bf8b071dae0da2004cd6f003a039c00486ff0a920f6444d802d02ca00fc13083490be2201c01f808307061b6c44088850fd629140dd402d91361bfc2a4816507b2039c183869d005a17c41a3827d0166018c04080870942127c01a40818bde0afc00e80930cc5018e00e803f003200b444d86ff0a9205941ec85f1068e02cc04183830bde0afc073806304ce105404040b38cb60ad2016c89b063600b41ec8047057e1a0c19d858108aa182204ec2731d8a0d1a04ac69d0b0a00d2049c42d00c7104c23240478d3606f201ac51f0a4a14ac5de402d9ade0f6444d865f02ca31ba00ec2d9008e00740a68cc509aa34dc096834d013a08bc25e80b7003e1b9c0418035005a1fba01ac60b17162362016c0830c5e111c0318540803b02dc317804708be007401682bf0c4604fc0a481430bf60ce41a18035069a020c04985670b9e007a049ca2b0ad900d622f801d005a02cc285840d00ce092422f802d052a007405986230d3202540a480b702860ce400c83070b460e7c317806105b2020c01a801e805b00740238d730b520d04016860707ca024c1e48e00812700746b983410b5200b430383e5089e111c22f80dd056204b40ce8019016e18bc2b682b3010614f4031cf0b0dad00b600e8d73068202dc31780470c1600b41e4847d1136007c2b68c97144900b66b982b1003a00b4285850302c2227a016cd730562102c016806904a6018c093850680c735cc00e8337008e14b40af86b3079900b605b801d00c604ec1cf82d90c59007605b804702de35cc158801d0be20d1c01680930816344a049c50b0a0605ac44f401d808e02dc0b78d7308be024c08280bb0a12142c06d852d0039036e06d836e8177102c0768068803b037404a83070b5202ec6b980b70c5e011c27d856d089e3f64437849f086e1954041801d032a2d2a082c047016e05bc049812881bb037451140db8d8e2b3411583468127011c05b816f0b52117c04a830701b605ac0b680e102ce0d1c13d86d1017608c42fe811509fe041400ec62f00c2020c2bf8193073e007432b86d701260c8c1f74115808e02dc0b78d73012a21bc24f84370022195408e40db808e02dc0b780db07ca17f41e4850a81b7011c05b816f1ae616a404a8607066a036c08a84d70672196c21b846509f612b208ac095060e011c05b816f0b52036c29680bb08be181c06e80191ae60cd47ec82b100c215fc08a86d102e2067c00f80830a5a18bc1cf801d0cae00d61f7803504ad045627d816910de064c24f801c81b7117c02380b702de16a430380dd1fb2018c04a862f060e01842838acd02d2036c08280830afe064c1cf801d0cae1b5c17283ee820b135c19c8645051e303a06dc095060e0c740894095816e011c18384d308be036c04a8105027e05ba082c4d30a4e23d403285a907ca0f8c4858fd90a46147c27084dd020a12842c2409581b6134c22f80b7008e025403482bd022a04f40b7c2bf18ee188a09ec4d3012a01a415e81299ae60ac4093c31d1ec904560598d730b52113c51740ed8d360afc1f28fb4812b011c269852701b60d8c1158343068e1a6c15f8fb514460fa404a40db89a6149c05b80470bda038c2f88c5719ca188c1a380db00d2226c07681150a1238742bb854702522a0a08ac52709a60f8c28f85470aed03b629384d30a0632641f18e1d024e148a06dc063079201c205bc0471616053405b822b01ba036c34d82bf066a045429380ec81c711f4071411d8afe064a08ac0b701b60d0419a82bf05621a6c0238b0b01ba0064118822b029a0c1c03082d9100e007c2bf80ed0a5a02ec08a80c309fe3d940b3819300221154300886f0c161054215831b027a25fc4e489c712d2248c5464115860e036c34d80471616053405b822b01ba0afc19a80ed0a5a02ec403857f068208c408a850b023a) (q (ReplayFast.packedGroup 6 0x17c41188270869307446e8816a86831ab442d8b7d1262274420d8d5c867f253429789a4867b2afc2de41d583aa24fa19dc9c70cd2277a170cd73115e0b8219cc5970c662ae2193c695064e14ea032c06700ca37bc44d85a306ce05ba19bc56700ca04141e38dee85bb084c36881d11bde18940a0827b093207942c082dc866b0d8415882e1061a016410d433380ae2842198c36104fa00342c08011028e3282197c14106462c6c0a4432b8c5e036c31883070125095612a86da86531abc60b432383ca16a4300420596b634ec20a84190b66027c0f289ff081104f61c7863d03e21b72027c59711ae02ec14e80e70c520814027835b1aca04f4439886d0c7a1dac56384cf099a344402485af07ae071c39e878b044508162cb832311ae0814439888107ce34440d98912840b165c19183b5040a1864192c1cf0b6d081614e85970ed618a423b846b040a1e3c17a863d0446071c0f7874286473b5c5018d8a863b07bc3a24205992e1b5c4408c4d0b2e185c3b58d3b04090c6e2d38cee862f062c3de821683171a6c2d48149069105be13e81dd19aa00640b5818b02dd085e1158fb50b02085c689431389822a5c406880b10121fac3e38ac709d614e436b82fd08020fdc2458da8862334ec2e285c303e21072183c00d0b4601f430081e903ca07742c080111a8a018a180c2bf0d810bfe31c8a1e85fb04ac6888a1f0dad09f62d1865704f90bce688870a85e32b1c4078d110b5d0bae36b882f0b1109561c783910e1505be008825502dd0b9607d80f900910b66255863719522c7216ac60b0c7204ac73a8882857b04642d780b301ce1a44397889b01f2053c38382b981660cac2c842b58342086406b42b389822f3a06bc1410cbe05c40ed80d703ca0062156c0bb190e036a154c0b31e4e0bca14ac38509710a3e1568258851707740b5427d83d2180213dc1410031006e00d85a5085a1d5c1f942798712064213bc219042201a2106c20d03ce0042134c6cd0d96084450a423d82d63ef400c420585ea11aa08bc273040a180c304801b0c4a126411e405f8de6017c08b419b93fe066a133c4c119fd099601e898718c60262130c1e902d509663e9828a800f139c003400185420002129c6950a71015e03e805683131bd40c442518a6e15aa00bc537002d08f629b845a847314dc2bf40198ab20062117c555003108b665280188293052400c42298a8a006210fc55d003108762b080188433159400c42178a9a00620a0c1410031051e0a38018842b154400c42138abe0062108c563003108362ba801883d3115c00c41e78ae200620f2c45900310776228801883b7138c00c41d389b600620e8c4d50031003e2d2801b085a310a003c4c1001d00060008006837b076c5694083810602ea0ddc5a5043106de1c781e6836b34ac0ee41ad86423f5a0d5c1d10151067e20880ba81eb008c2e44003800603d20cec02711ed066e2d48428832b1694754418f856e0e9a0c4c3770ff506162d187a88303168c2f9416f8b461782025c233009505b654880e6827f00f409f416b8aa60062060c55b0031021604280c0801300241164169801207920b2c00909ed058600482108297002413b4143801230ea024c009009104fe0048452827b0024154413b801208e2094c00903a5049e0048d80824300246d8411d80123dda08ac0091f51043e0048f90820b00246fd40f380122efa076c00912e5039e00488c481bb00244ce40db801227c2069c0090e0902ee00489f6816f002429940b380122732058c0090a6902a600489be813300244c440958012256a049c00913d5024600489e2811300242f5406b884601ac6eb408783de34ec561848d0c81021605a869e810304dc29e403d8012021404089e300de27ac2cb803d003200dc4e684c70c8a383410682771be5021632280910de6187c5a68c0706f22854374846f195d0206106806f006e1914706803d0032020445489b1134a263c4d589a9098e165c351885d165a28045838cb51a2e0a7435f86170fb1020603780370c8a383401e80190102131c26784cd104222c44e789c9138e1a8c42e886310b62c1c5308a190d76395c35f8617048e110422585b303de34ec5ac848d1126368a041c9ed133e0dc44f2408180de1914706803d00321a8c42e87c70a7604b404089ed133e27942cb822881031f1c29d8b07080e1afc19287c880df00dc37d864514f20db4612843c80d709a43204063857e01ba02bc60300961802015c009043d007e00489f70652273a00ec87b1725004e1c48a4d18a2329a004c3110011003e54b880d0fd6307428e898280130074004800f0636018c00981b9005a007c18d86f9007a003c2d18655185630940db850100ad007e37c81210025002600780e7003e01ac4be89b9001200ac1a9829f06361b4c37e400f8636004c00783070151003e04082d90012003a040c00900560b6400f84b516ee2392016c1b50371004e009831b007a00b200ec31b0059004e040801d12fa02140098081003a25f4004802b01060c6c0834085801200ac14f89bb07f626d45e987f500c3249c3e4401d85b20c1c3508087031a0214030801d010a018400c801f063a002401584c70cde1fd45838e5501a6247c18d8960810f0214004802b010e01841c482d9003e18a44bf898512524092043c6d50012415c0154085860e) (ReplayFast.packedGroup 6 0x3b2c81782030b1a1c1c48182d3069e26aa0a1c93d19b205dc4024113800600b60dc802d1af21bd432a85a304763094008849d03f22042078cc73000502de04482af1259000e00187b4816b1a8c42d8b7d10ba2cd48208ad105ee21945228be480cb084c0e8823d077e044c2d18065016e28540b286d11bde083428d869f058202d432c87fe801f134c04483bf001e168c31140e384420864057404b84e639f42ed400380060c1400182fb18c6256400189870d4e2174568804b1fe2009406386e080970c0c001402586ce0e5c42b82b71a6e324479482310096009205ec005017900960a381410292076c008889b00d216a430084a1004902f642d8ac705c602f2063c39706ce34dc0a68937077d000e0018c6301c5000e001830f18c627844cd8003130e0a740638071047a02844de86a712e202bc42e81cd13d2165c16440c7818e0eac4de80d980761a9a063c9871336272c64686a7098e217442d83a3158e286445f8b1f0b7e0a0432840bd81b21b6a057c89b0b460b6c13e8211042e01a2050c3670569011e0e9820d0171000e02380e3008e000c003c9971d0e26a2001c007008e02f4352885b158e050c452898f07163c8c58e85af0006264405780a1132502be352885b158e2c74791838b0ae6252c452885d158e1f1c56886db035a061c26082b305560c9c27580c70b761702001c143000e1a9442d8ac7008e263c58e8f23071616bc2b7894b114a21945228b7d10ba2cd405e83770962059c4c98003042607443688def0c16039428583cb07ea05c42da8239025a1a443498e5101e202ba001cb7d1aa2131c6d384a9055603c4001837d0471061e0e985a302db1a7c04482ae8287001c352885b16fa28645638047017a04ac36d8b1d1a220e242d788a912ca25340b389a51b2a308446584c90996050a0b3cc8d1fae18bc0448370817b1a9c5cb800510ba216c4d488a912f6263c4b2894d16762cdc5638a191bca0dd458e812b0ade02f42d74041898201020a1c1e30d1102c61b38d3702cd011e00380470d46217459b80b10016318c4f0899b12e226f44c3826f12b1002e158800b04420864108838d00d102c600380470d46216c563832111b21b6c1c181670162050c4de41678562284464880e90491050e49886a310b62b1c0d986db10ca2cc4722885d166e02c44dc899112fa259c4a786d305fa0e4414e83750ade02f6397818680e3084c11040478d4e216c563836711b205ac0a6889b008e02f4038411b89ea1f0205ec00701120efc0078622817309841178147002102c6353885b158e2174153803b004e1b5c3ad82fe806b26a460e89a2800f0c340b386a310ca291442d8b7d158e21745688b35000e08f401a85a10162199c36b40b181622df45638b931f1902c605e8990806b059c003823d006a0864108889b00d2285414890030162059c003823d0e461a8a058c1d30b461a7c82880b9028608341148fd8806b059c003823d006a02c205ec99712f2252c0678bc6816305b4351885b158e06b413689a9135a25ec0e089a2806b0dec0b3800703a608f45cb816d0d46216c50c8ac710c62e7c058820b0b7e168c032869f142a414401a86d11bde10540a7811b074a02d40d28feb1e460e2c1128b1d0ae61de438c81f5069e1434749894a816b189c0e980bd016a0a2c00c8171041a17dc2f783c104fd08f611f822186ce08f46f7822103b508fe1b382190422226c034822b0522400c18b423d86ce1b446f7827b03ca07a42fb82bf0b023ca2003c6a310b62b1c003819385ce0e92003c6a310ba2b440c98ecb000e25620c9c007130d059e1df85a3061a1a9c42d8ac702ce134c34f829b03263f543538865148a216c563885d166e05b4498823d132e263c4bc894b17822f7c36d870f039e0d3c577423d926204ac68885af0ade05b474389a912f625345e08d51096a112c2548a1d039e08fc5774193877e168c186816709a6064c31142398e5e16d20c9cc8d0c5e06ea0b3c6a710b62df4563885d016e01c407181670426044a0b3c6d70db60d041358167132e25e44a58993098e0d2c6d341679d0e0cfa089c1d10a06141c718823c81c7266c74389ac80e302dc1df85a306ce0b7436b86db047218bc1c18b0b0cf60174091814d00e2140c2838def01c6230c1a38e3102ce12ec1f18113032609c216ec36704260b741a443a590321b6a064c0c909dd0e8e4cd898713d20a746d240c990560324423439b89821ce218fc689063d080e101858c863f1d342d780ff063d0e4e3178f5903c20ee21c3c1ef11190de62eb849b0f9105d607a817505a10dc62d182af0ba6175434f842f04e61dda1b7c9ad06e227a201dc4c110ba216c43282a715a21f1c56387cd148a00ec275853903662da41e983b085170094117821900d1028e2cb86a710b62b1c42e8b6910d6280439985ae804f130456887c709da028c74a402584220a2a011c027004600947a788a082db05b4450400b8f0e0864108800b0f350db6260902e86d72cd456887c904eb407454440a196fa12fc6cc8dc504ea0aac0504033897e00ca1b4c4c11b7d08860a0865e80e70a840394131853e0bd4098878d044211aa0fcc7b70caa07e404485d286cb183c5fc416b8db61b5c1c1862f024505961a4822f02d614a470e8e3102c90d2e6cc8eb3000507760ee8019065f0cbc0a3839e84e3))) (q (ReplayFast.packedGroup 6 0x29440598901016d009e50d805c8017005400780270152023c1bb81690016064407380dd003a03b404880db031a00b401a8161061e037404a81870e3602ca01ac377011e05a40c6801d01b603b406e8691097e02cc01a80930c621f6c6cf4035803a061a016c4c115b62e4c43f88830f8e33ac08f853b026a04cc397884705fe12a433682850505002e007800b001e0ac4013808f06ee05a40c680a9098201043f38a5f06ee023c0b4818d01520cd4096830f1d2a02c43e383831c49009e00781630005003e013802d001e1bd4082400f804e06340168099002a037414e801d01da024404780db001e043c0598071098e06dc01a85990b3602cc2638cdd05ca317c6d3403586ce0a7438f876b0c1622040b5402d804e02a404c801d01da005406e80e7012200b401f86f50982044c0a1809302f602ca016c027012202a404c801d01da005406e80e7031a023c00780db0166043c25f8a4b012a0c4c050889b015e0cac04981eb19e62d542a5838f0722209421288eb0b5d009e0308a1b004d001e00389e6804f01840638061007a00b4032802d00c20134013402d80c200dc380801d000a1a9c42e8ad10c3e350401a4015802a058c00a804d002a286c05a805f005a00740298bf301b2279c4bb89b30786270c26086a510ba2b4459b8eb30b5a03ac1b68a3b168e067206cc665020e03644d140b5805a005450d803d00a60134013806593ce274453989c2804f007400289a5004e268a029c0c7002900b60478015800600740768091002a017404c81cd0dea1b546398143060a150c054823b012a064414f8ad4802b0bec0018015001e02ca00ac50f0006007408782b70122036c044802d096a168c21380a91ae6005200ec065003a014c05a803d13a102d600e8065143600f409f89c31036279a013c6a715f20a9c570885d10b606cc01383090eb60bc2032c30300ca007405a80e11332007405a8a1b1376199474386a7135600ec11e40e1803a286c0b1830300ca199402980e10736038c06c82e681c72e5c620800681c30074063c70101c50196047801c80bb000c1bb8168803b000c048801d00a600b600180930166036c1df893901510076181800301ba024402980b301ce036c016818d003a046402e8337142a019410981d100e21b446f781910c160b540708b93199a0b64285888101f603e41fa83b5047216ba032c003061a026414e80db00a602cc26380650f923302032c00301b6014c05984b5023201741868099053a031c2638cdd0122166c2cc806503220b9412b824f057218bc1c18179057a048a063c38f0c72210c12e86d880cb2e4c666888111060b946288ceb0c723c8202ec00301b612d402980910166039c10580a90252031c25f831301f208f40c88b9315b6220442387d50e4e403a00ec02d0006063406e80530166025407b80c7003a000c06d828d04f236ea00ec00301ba063402980b3012a03dc0638721012202640328ccd1b4e095c12781910fea18bc1c1836700ba0072063c00300a602cc06d80a90626371411e8b7f08f60642029c30d00a61c04390831900a600dc063818d131a270c0f6829312bd031e02987010c3e09a40638053011e00dc18186a910b62b1c0c986a910ba2b4426080f10f92307461840f1a016051c2cb816481c709a43158a2d04ee2ec2063c053016b1c04321861f1481014e18680b5001d00960a08d12801f014c001800f018e02a4001818d0132043c1b382b7060a009402080950fce3b2a063c00f00a6000c063810e801f000c04c805301da02440e6818d01b60374087829d001e02a4071809303d6165c5aa82c91049038e001818d00a6043c00780a901ba036c18980e280a70c0c001818d00a6024c0018df901b5014e02980030132168c00180dd053a02a40c680db01ce02440938313047a06440788b35166e21ac06488870d221cc425485b481e31e9c3e8887f0499032659a8ad10f9236fc81780c880a70efc00183ab0606037404a809109a604140c6809901b60194078801d1b761b143638a97071220240c88ac702d5007659a8003031a036c25a80530d22133c08b801d0321045e14e8003031a036c1b382db1bde182c0a78117064a06d2078c5a310fe1b5c5c9862f032206ec31140538006063414e80db01ce2cdc3e387c900a60644666811f01de211c39784a9022d014e14e8003031a036c07386b906420d9c16d8def0c16053c08b87bb0e5e03c4750805306bd045e17e8881110631446758de505fe3002078c72f089603140e782d0800701840a480030362062401f80f104a20c3c08b86d50a860bec54a860b02261aa442e885b166a2df40b3829b0d263e5c0df85b70675059e3e4866f124505261868060822f000c05ac6f50285018605a81170006018466786f507421ba4250862f04ca1b543f48c73090a150c18286a910c6216c5308b7d029205964dc8bd112a905260a385971eb2078417c8fe5062a0a6c6c7414793762f444ab411780061cfc0304113837235e437a803f0caa168c61281170a02004205ac30300c3000c132806113c2266c14e811313d2165c00186f50daa31cc0a1854314010186078811300061a9442e886310b6219459a8a6114322df4522874115a2099437a803f0daa050c2a1823b172e018405a89c707761f2205acad11d960da40de8147132602d44cc414786a2) (q (ReplayFast.packedGroup 6 0x16c026858d02b2055c54c405b800627cc2ef862f063616fc0e7805b0ca20d340c0848100c60042026c1b5091216bc3af848b010100de016800313e6182c14b85df0d4a3234432862f148a35aa016c029005a279c01b8003192a279201bc00313ca168c30589e10c86180422386a510ba2c1c6b28865148a216c56387c7117216fc64683e70db614f40d9883302fa129c328402d800600a4005802d13f61a9442e8b070d76000c4fd89770d4a21742d189f50c86182c3008447160e3b5c75a88cd1aca11dc3cb88630f0607342738d5f0d4a21745838ed71d6a359423587c7166e010c00082f50a7100b60168c95000600b40148975081e067c352833d0d221a4c42e829900b6100c0018975006e000c352885b158e218c3c189750b7e002c11b834f0396077c4d881e1050e053449b8443133d00de001815b119211dc3df891d06bd00c623484630b721a4429c402d805216fc00584e70d4a00b442e886310b6219459a8b07166e1e0c5638a19148a008c01b86190c2e359400a844b0062258c6888ded0b5d00c630c86a510ba2c1c6b2861708ee1e5c144846b0ef6216c56388630f062cdc0e68031041e34440f182f50f9900de00186a510ba2cd459b802310b62b1c2df840f133e0a74688800500f611a453387cc806307342748289041e07dc6c98000805b02f435240298006262c4c18bd9130e00a40018c95131500a6001802d052e177c0148979131a260c450898b0c16185c67884a50d4a2c1442d8865158e29145c9802f8b1e05643ec402d80061a9442e8b0713161aec00189830d4a2cb4450898b0c2e2c140028d170fb100a6001898b13062f6418180030d4a2174583898713162fcc35d80031316182c2d1864300ae32cc753401b96fa2b1c26386db0dae38ec017826b0ca1002e001801b012202ec00580db011a02a2013c359039e3afa00ec5af05fe2ce4746401b8006002c0d580030016007400d88b913ca260c4f089df0d46097c375885d15a22c1c51d86bf1cca0b1c2358029007e009a014c4c106f1009e42d8ac719550076001801d138226e400581c2803b002c00d8983000627944f086a710ba2c1c5458e3d1cca168c00e89e708da1954133401d90b62b1c58e82a70366092a00dc01b001600c400e401b8006002c0158865148a21744f988c9003a009c01f801a804f21ac3e38ad109820da41a88e1517220ffc2e087df0135006e001800b003a00ac42e886b10b62b1c4f988c90bf22c7400d899f053a344409585af0e66153c064401b8016006c00ec00313162f644c3401b80621a9442e8ad1166a0c0c00d400b807a000c00e80a90176026404880e70016024c03c80370a1e028406e829d20961314261805d0051002e001801d031a02a409480bb0132024405180dd053a002c2ef8027005a12f42d18643065a0f4434781e10c16188c35d819110e63144286402d8006177c04880bb09d641143f5859501e621cc18d868f022a1d5c3114027800602ec0598097097e0ca2005c003015202ec14e804d031a04a404880ed020e009c016819100ca12f426085a30c86002a051c09901430c0c0768a1300a70c1404a4029800602ec14e893306b20d4c026818d0122165c0738fb1027a014c22081c7005207bc3c481af0f3d025e52580b280cb000c14e818d0176039c05984bf14961abc7888dbf101621fc12a401d803a26e401e89c3000627044be86a310ba2c1c75a8d65115a3b5c72a89a310ca291442d8ac710c61e0c17389670da613a4153870a803b000c332801d117227944c186a71926217442d886513522b445838a8b158e286452286bf0d7600f41a683590c1620cc4f384011eba0a9c6f6803b09e60cbc0678ea70e0e0a044cb401d807a000c05086a710ba218c42d8b35166e2984563801d080a008c01889fb13da165c167836b0d2a025a00ec0a1003a00c6353885d15a22cdc5838eb500ca2cd4011803080cb1a4c032401d80061a9c4328a4510b62864563885d15a2028446489fb0a9e0074435837f133e3444019850f0146046451a8e151bda130c18f40a38006346c4ae4033800627ec5638d11119200cc4e740a1800600f44c588a1131a1a9c64a8405146a2174431885b10ca0a9c30c8617160a1a4434a84c509862b445308ac71432291408184f31bda056c44a844b05ae26142d789611e320dfc4bc403180621a9a04bc2a701450196348859b00c9023e30580718c860c1a032c5991b7e05d2030c00300bf0c0c4cf405d819e034430c8617089603d43a6886b03de1e9c04b82e902fe03fa029c4c50e62067422084f315ae3d6a026c35b01a224ca01bc003016612fc0c680930b2e02ec0738101006e1fd4412887f1c760b3c2b7804d02421d8c43988171d6a35947ad8440809b12fc2cb80e7053a0a8415187370092145c0f983ff039207345af8b14806f2cd45688b0710d61f2475a8d650546067413a403582821e94197403190ba21ac351885d160e3ad459a86eb1eb611043988a01054606741228ac0801f003c351402d804e073438890270b36166407a86170e8e36fa013c1cd0c320d64567401d80062b4459a89e50037000c2078e1a802b0a040188962801f161c42e400b860e188c20981e50035000e007800b1436000c1878095001e002c0138a1b000606341468191002a03745c9888118a200740b083890296) (ReplayFast.packedGroup 6 0x216c5be886314c2217459b85970cca139c03584bd098e239c01a806d00023cd452389a080d71f2454f806b00e5011603d86a510ba2c1c6b28e551366165c59a805d0e82216c50c886314c21e0c03c804500ea25dc41880099ac607c400440758b2e073429f40458b2e1a9442e8b35160e01746b2807b08ee20fc3e1878f08d6110472a85970d4a21743e484d30e9626cc42d8a1910c6298459b8b350cca139c111804512ee0c0c4d08075070616041748be3090207bc05686411a9a170203ac075072a0ba45f181ef015a0bd42e0803500da0f3c18040758b2e19940b98075073e190458585c31a760f6c17a85b3040a027c3d281e5043a09ea03dc617192901e614e89a1072e0a6c352885d166a1d044318a610f06165c2358477089601cc41f830312ee073429f83cf0d4a218c53080790b5e10845618b5b03c218bc17c8b0b021501e6332817300ea0e7c3208b0b0012042c7514071899a112429e40458d2a0a6402287e080bf1a9400a885d166a1d042cb8b0700ba395442d8ac710c629841678d650a26344402f406d843e18840ee405f90b62b1c18486da808b07340c18ab706ea0f542d94037803e1a9442e8b35002a1d045968439131900c601a834507e21604106802983d20302010c01f002a27bc5728015130a22f45838ed71d6a359422588390f261994352885b158e2864010896f00620a040144031960e3ad445e8ed71aca112c41c86a510b62b1c0228b071d6a3b5c6b286a510ca291442d8ac71bda219a010c6a510ca291442d8ac710c61e0c0e68d5f09d201146f6802080530c0c4cc401f8006199400a800b09ce262c4f689fb0d4a2174431885b166a29845638a1916d20b3c014801f0a1e134c018869500be00dc181899f1a22124401a806d147a0f5426880a7015a2a645f1834d0706197c1a3809f0462079410680c080db1a9442d8ac710c629845b482cf0d2a344424a883510ba2cd459b8d8d10ca291480d40378d4a21744318a6110b62b1c1678b6910ca291480b803680bf000c352885b158e0c0c7dc86da806f133401b4031800627b4352885d0b2e1f2414e805e803f000c4fd86a510c6298442d8ac7059e2da45be8a1910ba232433289cf0db6007c26484cb006201b44cf8d1107ae232c561406d90b62b1c17183088063000c352886314c2216c56382cf0b2e2da442e8b37166a232479187170d12071c16585b908d200c200fc5970f923acc151801e8053000c4fd801513da1a944318a6110b62b1c167859716fa1e0c42e87c7166e2cd44c588c90cca002c4ba840f033e00147ba81510c1611a403d8695053a0a84151899f003e134c01480351e6a087c0ee402980062324234807b0d2a14e41e98028803f000c4fd88c9139e007c71d873680cb0e8c30682c480bb186435e82430b6d0136352885b158e21740268357160901365838e2316d23dec38786da806f000c59b8b350b2e232424a8573106a01cc3e48d8d05ea071c1138a868063000c46484950ae620d40398d8d0c3900b608d86da8053000c464804d006201ea011c29d16de056c16640158046005401e802598c62782011cc63005a009400a8265007e1a9442e885b10ca2cd45838b370f8e395450c8b7d148a3ad46b2803d004626b435d860b0c2e003426b844100da0c0c223875902ee266c29e82531396080c014402d804a0054132803f0d4a217442d8b35160e2cdc3e38e5516fa3ad46b28023007a26b476b86bb08822c1430585a30caa1d641a684d7001a01f402b806d088e2d4c0bb85cd0a7a272c0b980299c6a04da012c003002a00f44f9401598c6000c014800b005a00544fd89f50d4621744318b071caa1e0c6b289b3027e000c4fd89e71d6a23344fa8977039a3b5c23b87971abe01747a34015805a0054012800313c200dc4f24025802a00b40148025006e2304353885d10b621945968b07158e291468b8eb500c900de353885d160e1aec14b85df0c160e1413e84b919e10096001802d002a002c4f98303133e00dc353885b158e000c5c989b100e2009410e87a4806f000c181899f0bbe002c3538e8710b626c45638a1916fa1b5c317803700bb01c431087a51a8a08740d080d6806f000c4e7899f12ba051412d8d94802b00b400a80051352000c4f289e1011e325200ac003005216fc00a89f3118225c435281cd10ba218c42d8865160e1e0c5638a451d6a3b5c6b284e9006d0056002802d00520174353885d160e005435d402580e2011c31087a5073208c401240158016074430586190c2e168c3218071064622a4352869f10ba218c42d886501be2a2c3c18ac71432291400a82f3131d01760018005001600b40e8802912ea26c4352885d166a01740cf8b950d260fd414c807101861e9410e850a80bb000c04789b0809b000c464829d00e6267c3ca830512ba010c6c982411abd00de23b883f008a1c2a016c003005a00dc4f085df13ce279414b804d0d4d00de0168037027e27d201bc6a7006e00a442e8b071d6a35944328a4510b62b1c016805d118201961818ed704aa266a02ec2970bbe013202dc60b076501364328a4510b62b1c42e8b070d76182c175401b8036272a01bc6a70006216c50c89f3005a0c0c4cf8029158e0a046888865148a21743e38b35053a00dc2ef88c90b7e1b6c6468b9307063ee4317801b139e1a3c18d809f1c0a)))) (q (q (ReplayFast.packedGroup 6 0xa000c03d002a003404c80910016001403a801100ca036c306806b0166063407384e7003a21cc43a886d10ee0ed43ce8c5116fe009c6758ac7148a1b6c0d986d7163a0e0c317801f01ba0a7417e8d110002073424385b705a20d6c348872f0d9203141544001963a34442b987790ade1e4414e8ead0c1a09640d3867105da12cc07b80f900021cbc2e084c916c5007e2d180db00ca0c0c15b80ed1466121c01c834d079a3a9c182815e803b019478e80da8023036c059818d013201940c8810f1caa18a43fa887f01ba3c8c1c586d7163a07f42d785730c5e358401080fc800b005400680b3031a02640488065001600442df80050322007400cc6650d7621b456386db11b20e0c0a68019098e016a00ec5bf0cca024403280e70c16023c2d18643098e1804223853910061f1c3b88b7f10fe21dc0d986d71aca008c41c8b810c7d00160c6809900ca18a4002830301b9004604c806509ce024c2cb802500220c8435d886d158e1b6c46c8383029a00642638b63053a0c2a008c3210b2e00444368ac70db623641c1814d0032131c507830a8023019430b86190642165c0738d6508821e2400880dd053a04f4111801d110221fc3b588e7038e0c7200ecb691a2215ba008cd65072e00444408b7f0cd2074400f40118c2e18642208b69036623642b7814d1e26146400c400d802a02440068099005201940c680db0c1a03b40e6857906b60d641a68011032201ac07386bb10e621d443683b519d62b1c5ca805701ba04ac688801d0806112a02bc397056e0c14753834302be00e41e640298122036c18180dd04160194306818d0d7621cc43a886d004e33ac5638d1118022ffc0958637051d004603280db1caa237443f80ed060606345c980dc801b005400580910022024c0c6809900ca027c014800d0d7632d4439886d10fe009c1da80930c86199403280e70db6016c34885b700ae07340a780ed05de1e941c0405b8f72250c3e64057876a362c2db85b508d6071c1fc82f500e61daa006c0650c86168c048860b00b601f400680570c0203b422381cd00c60d3437e86bf0d2a3a2a031c5a31d4e02742ed8185032a396c2c08062813f005400580910022024c0c6809900ca064472a87a7000a177c181832d01ba0784286405b852e177c02d400380060ab204dc00310a1020e0018082812f000c1f6408d80062182040c003035501e600188e080ef000c554402b800600aa03ac003023901c600188c880d7000c06940698006267a032c0030175017e001895c80bb000c4e04055800627ca029c00313d9014600189fa809f000c4e7404980062792022c00312e900de00189b08023000c0c6859709a6026405d84e7004a0c840148011196a1aec64b887f10e621b443c863b0c7a1b6c1da80270b6e16d40e38049008a00da024c00301761aec43687b908c20ff4326853d099e05f4024403781ce11ac22582f50b5e344418540118006063419080bb01ce0044439886d10f231345638b69059e1b6c01b8045808a013c3e04045800602ec1ad8197025e34440ae80dd0196014a01bcac70db61ee430b861900aa008c3f185af1a2205f4038830a8023000c05d860b031a16fc35f834d009e03741cb82b71a6e0d0c1188303040e0be4086810b073e066c008402989a6006401a858103ce00a2012c0030b2e026405d80e703220a7c72a8353104a21fc5b482cf1e4615cc03b85af0e961e3c01080250d7a04ec2bc887310da06a43b587b11ece054c3f0402586a60a7c30c80231aca21b449986fd0f62054c7b44021800602ec04c819106a6039c01080230d7a04ec2bc8873018a073c1da81b48047186430d402186a60a7c0658932802b00540108024803301b401a8d451a260d1411582bf00d2079410e80188043000c00a89e50cca260c45c86a510ba21945838a451aca1aec1f38ae91065007e03680351e6900560018015003e00844f68bd9007a27a2010c0030042011400a86a510ba216c5be8b07003e099401f800b004619a415d40238006139c01f86a510ba2cd44f990410e821ecc59b859700ba014401189b1053e2f7c3e485d7000204c2011c003007e0144352885d10ca29144318a610f8e2cdc2cb8037133e0a7401187c90bae071c17a87df00be2a640aa81590b1614f202fc05102ae054c2c7843f0a79017600186a510ba2cd44f990410e82218c5308ceb0b2e00fc273805d053e1f2426780650966183c5fe805e80cb1a9442e829f0bae165c3e48b3520822194522886314c21ecc59b844b026240b4000833916ae06642d7405d800626c459a90410b2e00fc01b899f053a0b4c3e484cf00ba12cc307805f9e1206d4755867080bb0a742cb846b08ee0bd43c781c7070d00de0a183c7006d011600a80210d4a217459a8741003e099401f86a510ba2c1c6b28597166a017472a885b1432218c530807b0d763c747ce86bf08d611dc055834d0f1e272c01b806513361a5417a81c703de34ec174874504d6088a01bc2b7072602fa010c03d003f000c00a801f004227b45ec89e88043000c00f85f9002a1d9c010903d1919008600185f90d4a216c563886314c2217459a8741160e3ad46b285131a2220dc3528865148a0c14553890c803f0054005801f0042165c352885d166a2c1c3a0805d006e395402f89b31aca01ec02289d108ee20fc220846b0d4a) (q (ReplayFast.packedGroup 6 0x39a001c0650003001c00f8003000e017400486a310b60014040800d005e0144024803100d60104012800100ee011c01b803300c1003600680098cca000c028800700ba0124015803b001e216a003c003000e002402d805f000a00c400b4007800a001c1ce806300060024017805b00be00c4351885b16fa009c011805900d214bc0eb8074800f000c00380148013000c0038009007e01440e88005005e00c403586a310b62b1c01380010c2600dc5bd86e28013014c01f8010800f016c001805f000a00c40048007002f00a43098069009e2cf429740078006009c0228053004601a40f5805b007a0144332804900be1a94431885b027a1e0c5638b691a2215bc3c880431c3d000e003801f0005001e00280030042001c01f80310b4601fc32a8869012e2c2c02a83af002d001e01e80038006006c0034025805e076c119865f1a6e085449f85808037008400280310c26009400d8c948053001401885a310d208cc10081d5050e00a40c7401b800600842df805b000a0c8442286a310b62b1c5be801b0c1a25544e389310a5e1b5c31c802c804b00140128020806f168c002805b0062020400080b9012e1fcc32481a315f223b438e40258b4601ea004c005004e0092001c009000a00842d186431dbe07fc039807d0b0201c401b800280430084025801f800a016c018802f009a0e74074801f1a6e01c2025c027000a0084018802f073a34dc00f814d03b201d201ac1d1006200bc03d807500b201e2012c03103a201b401a8d450096016403a4021804e008c352885d166a1d04582805b0d4a2cb40028321192a009430b802102b221945228b3110c6298401c85931962257c21d812481030e64118806280ff00c42d1865500fa21a2037c4d300dd01ee01881d10d3d01e62d5818a80030cc4000407585c20002039c333000101c6124800080df2e6400040638d9e000202ac6e50001013657e80008097086c000402180421f6201bc0e5000100c61588000805f0d84000402985be0002003c6a310ba219459a8b07148a02040178029000d00be0108005064222e44f086bb096a2c14732802e800f000400280071db20cc2003c741000d00a603184c1000a0c843518bd91722217445c840115a22c1c00586150d75001e5828c95048e00141908617080a001a007c001000a0d8400e803500663a9c03440098d5221745968ad10cca00a40048a9b115900260078008805300040028035003a284466383ea803b00040e98361056200c2006c5f90d462cb442e8b350e8200e404d40098072270a002c005001a00f40028028800f0084352885d15a22c141ae84f2800b001400486a510ba2c1c2d180270112008c00386550baa015435d4007800a008c352885d160e17e44488263009900160118009006e01bc33286a510ca291442d8b7d143221745838b2d003a00242df8007000a1aec68b807b119a26cc4e889a10c3214bc2c682a50406240a01bc009006e01bc332801d001216fc352885d15a2012c26080cd001d012e00289c2806f3b7c00480370c86000426985a3046a0444301893504e6065201bc5a30bbe0a5c5ce829519e10076352885d160e3b64038803f0096008c01b86a510b62b1c2fc80791726007201bc009004600fc02586a510b62b1c01380370c5e2d9c5ec85ca80e300040e980090096168c013816c80971aa442e8b071db201c400480730c86168c30086030046012a039c0090d4e21745838ed907a100de00085a3006e180c19180590ce60dcc07280d500fd01c676f80010012074c32185a306461d72033c00103a6190c2d185df0c9e0c6c5d3868f1cb619cc084822d0109015e00081d30c86168c02b8583126a065434781e50bbe09cc53f401b803627d202bc111000101561398d28806f07442d18067043e05ba00ec01d1341002602b800900b601cc01b805f00a601543568865148a218c5308ceb10ba2cd4038803f0092165c0118083099e1334046833906ca2d5c4448199109a18445f4891880e7015c352885d160e22440118c6300ae1a9442e8b07001200fc35d86bf048e2cd43a08865148a216c50c886314c227844f4899b0b2e0dbc15284cf04060c446b1877c80c7230400789bc80b70c3c0004057807a0022026c8a5105a266a01cc021087100a601180388017008435f835d114d00260118039004e1a9442e886310b62cb459a8a61158e1d0400580091356263c4d9896513522da4735802880171a9442e8b350e82216c50c886314c22c1c026800b13de268423689771962165c152807b1cae39ac62c8a4d08961234449400b8d4a217459a874110b62864563886314c2002c4ef896d014a265a005c26d160e002a026c6a510ba2cd43a08865148a216c563886314c226ac4c789b312ca26a47358d1116d2225461a8b04807300dc0288e8700d10026352885b158e00244f38b93132d0026352885d166a1d0442d8a19158e218c5308b0506aa0d5c01c89ef134217e42cb82a50cca01ec00487c908d611dc17a883f010d00e6026826c8053344468b8894804f0c340004025804210e44f3402385f60002005ce23001500861618000803f0d8c3aa401d932607ec4c8401580a6004602a8c8f0bf10036631805480172c1c72b8f230a2500164328a4510b62b1c36b81b3054e37b4328400383fe0822000c0150122000406d80650c1a) (ReplayFast.packedGroup 3 0xc00283891726220443f8c51160e0ba46018ed71c46395c0f180ef088211ac17a884715b5003602b8006801701bc003c03d00060014000800d012206340498007064200c40178013015201043f3886d0d763b5c30c800a80270004001800500b6008c04a80dd004e03b40f58013016600562978b7f0071004e00180050002009c076805b012a00bc01884d3007201d43c0804317c100460008003000a024460e800f8fd600e2006c0010122024c003800d015228e400e80b2801b001c01380348013000400180911dae000400180050122395c7118440800f0004011814b01ba06440c68093004e004c07640058002))) (q (ReplayFast.packedGroup 2 0x24400380ed003a06440a583890116389440b87e710da3c4470d8009098613140e285b2800f019c003400b807a00040018005004603740c6805b012a002c05980150002000c00580b3001a063400385bf011e0062005c00b001b000401380ed0322063402d80950122008c06e814b0026003409c80b28027) (q (ReplayFast.packedGroup 1 0x1400080da800b000401e818d001602a400880010006001401f818d001602a409480070166003c60b40078002000c002800b015200fc01180dd031a) (ReplayFast.packedGroup 0 0x50002000c77a8090800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460611 : (runProg 6 (evenMask 217) (s2460611,get4 s2460611 0) p2460611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h47 h48 h52 h58 h59 h61 h64 h92 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460611 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,Z939,(R u36 Z1704 36),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3883,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,Z1958,Z2901⟩,⟨⟨Z500,Z3972,Z500,Z500⟩,(R u92 Z1405 92),Z2161,(R u96 Z3305 96)⟩,⟨⟨(R Z709 u47 47),Z4054,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1532,(R Z2430 u112 112),Z3510⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1027 u5 5) u53 53),Z1758,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z370 1),Z3907,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z3052⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3988,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1428,(R Z2219 u123 123),Z3337⟩,⟨⟨(R u96 Z777 96),Z4076,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1567 96),(R Z2511 u53 53),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),(R (R (R u36 Z1823 36) u44 44) u52 52),(R Z2830 u53 53)⟩,⟨⟨Z417,Z3931,Z417,Z417⟩,Z1263,(R u57 Z2070 57),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z616,Z4012,Z616,Z616⟩,Z1471,(R (R Z2302 u47 47) u61 61),Z3390⟩,⟨⟨Z846,Z4121,Z846,Z846⟩,(R u96 Z1623 96),Z2606,Z3610⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2850⟩,⟨⟨Z460,Z3948,Z460,Z460⟩,(R Z1320 u122 122),(R u121 Z2107 121),Z3245⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1508 96),Z2362,Z3458⟩,⟨⟨Z898,(R Z4149 u114 114),Z898,Z898⟩,Z1661,Z2682,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,Z1718,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3895,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1187 u32 32),(R u7 Z1971 7),Z2908⟩,⟨⟨Z513,Z3976,Z513,Z513⟩,(R u92 Z1410 92),(R Z2167 u122 122),Z3318⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3789,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u117 Z1037 117),Z1783,Z2793⟩,⟨⟨(R u1 Z379 1),Z3911,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u48 (R u36 Z2016 36) 48),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u92 Z563 92),Z3996,(R u92 Z563 92),(R u92 Z563 92)⟩,(R Z1450 u61 61),Z2253,Z3353⟩,⟨⟨(R u1 Z798 1),(R Z4083 u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,(R u121 (R u117 Z2531 117) 121),Z3575⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3829,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),(R (R Z1875 u5 5) u53 53),(R u117 Z2836 117)⟩,⟨⟨Z431,Z3935,Z431,Z431⟩,Z1277,(R u57 Z2078 57),Z3204⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R Z1479 u125 125),Z2307,Z3413⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,(R u96 (R u92 Z1631 92) 96),(R (R Z2619 u52 52) u59 59),Z3623⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u6 Z1924 6),Z2863⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R (R Z1344 u28 28) u59 59),Z2126,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4038,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,Z2374,Z3472⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,(R u65 Z1679 65),(R (R Z2697 u100 100) u114 114),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z974 u52 52),(R Z1744 u114 114),Z2766⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3899,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1200 96),(R u71 Z1991 71),(R u57 Z2926 57)⟩,⟨⟨Z522,Z3980,Z522,Z522⟩,(R u96 (R u92 Z1414 92) 96),Z2185,Z3322⟩,⟨⟨(R u71 Z732 71),Z4066,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3545⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,(R u117 Z1045 117),(R Z1794 u100 100),Z2811⟩,⟨⟨(R u65 Z396 65),Z3919,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),(R u36 Z2023 36),(R u92 Z3096 92)⟩,⟨⟨Z590,(R Z4002 u114 114),Z590,Z590⟩,Z1456,(R (R Z2271 u100 100) u112 112),Z3376⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2551,Z3589⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3837,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u117 Z1886 117),Z2840⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,(R (R Z1293 u28 28) u58 58),Z2086,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4022,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2320,Z3427⟩,⟨⟨Z866,Z4131,Z866,Z866⟩,(R u1 Z1644 1),Z2632,Z3653⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3875,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z478,Z3960,Z478,Z478⟩,(R Z1348 u59 59),(R (R Z2142 u46 46) u58 58),Z3291⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1517,Z2419,Z3483⟩,⟨⟨Z916,Z4162,Z916,Z916⟩,(R u65 Z1685 65),(R u117 Z2730 117),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z986 92),(R u36 Z1749 36),Z2771⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1212,(R u71 Z1999 71),(R u121 Z2942 121)⟩,⟨⟨Z527,Z3984,Z527,Z527⟩,(R u96 (R u92 Z1418 92) 96),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3328⟩,⟨⟨(R u48 Z746 48),Z4071,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1562 96),(R u57 Z2496 57),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),(R u36 Z1800 36),Z2815⟩,⟨⟨(R u65 Z408 65),(R Z3925 u114 114),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),(R (R Z2059 u100 100) u112 112),Z3158⟩,⟨⟨(R Z602 u5 5),Z4008,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3384⟩,⟨⟨(R u65 Z835 65),(R Z4116 u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1615 96),(R (R Z2565 u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u117 Z1895 117),(R u117 Z2845 117)⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,(R u92 Z1297 92),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,(R Z2327 u125 125),Z3441⟩,⟨⟨(R Z894 u114 114),Z4137,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1653 1),(R Z2644 u123 123),Z3660⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3879,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2892⟩,⟨⟨Z490,(R Z3966 u114 114),Z490,Z490⟩,(R Z1374 u123 123),Z2150,(R u96 Z3297 96)⟩,⟨⟨(R u7 Z694 7),Z4048,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1522 96),Z2424,Z3501⟩,⟨⟨Z928,Z4166,Z928,Z928⟩,(R u36 Z1696 36),(R u117 Z2738 117),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,Z942,(R u36 Z1705 36),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3884,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1170,(R u7 Z1962 7),Z2902⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,(R u96 (R u92 Z1406 92) 96),(R Z2164 u122 122),(R u96 Z3308 96)⟩,⟨⟨(R u71 Z714 71),(R Z4056 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,(R Z2431 u112 112),Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1028 u5 5) u53 53),Z1760,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z373 1),Z3908,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),Z2005,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3993,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1431,(R Z2220 u123 123),Z3339⟩,⟨⟨(R Z787 u112 112),Z4079,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1569 96),(R u121 (R u117 Z2525 117) 121),Z3570⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3826,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1074 6),(R (R (R u36 Z1824 36) u44 44) u52 52),(R u117 Z2833 117)⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,Z1269,(R u57 Z2072 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R Z1476 u125 125),Z2303,Z3401⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,(R u96 (R u92 Z1624 92) 96),(R (R Z2615 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2857⟩,⟨⟨Z463,Z3949,Z463,Z463⟩,Z1322,(R u121 Z2109 121),Z3246⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1509 96),Z2363,Z3463⟩,⟨⟨Z900,(R Z4150 u114 114),Z900,Z900⟩,(R u65 Z1670 65),Z2691,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1724,Z2753⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3896,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1189 u32 32),(R u7 Z1974 7),Z2909⟩,⟨⟨Z516,Z3977,Z516,Z516⟩,(R u92 Z1411 92),(R Z2168 u122 122),Z3319⟩,⟨⟨(R u71 Z727 71),Z4061,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48),Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3791,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u117 Z1039 117),Z1784,Z2794⟩,⟨⟨(R u1 Z382 1),Z3912,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R u36 Z2017 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,(R Z1451 u61 61),Z2259,Z3372⟩,⟨⟨(R u1 Z800 1),Z4084,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1573,(R u121 (R u117 Z2532 117) 121),Z3577⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3830,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R (R Z1876 u5 5) u53 53),Z2837⟩,⟨⟨Z433,Z3936,Z433,Z433⟩,Z1286,(R u57 Z2080 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1480 u125 125),Z2309,Z3415⟩,⟨⟨Z858,Z4128,Z858,Z858⟩,(R u96 (R u92 Z1632 92) 96),Z2621,Z3635⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z473,Z3957,Z473,Z473⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,(R Z2377 u112 112),Z3477⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,(R u65 Z1681 65),(R (R Z2699 u100 100) u114 114),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1745 u100 100) u114 114),Z2767⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨⟨Z524,Z3981,Z524,Z524⟩,(R u92 Z1415 92),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3323⟩,⟨⟨Z735,Z4067,Z735,Z735⟩,(R Z1555 u32 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 Z1048 117),(R Z1795 u100 100),Z2812⟩,⟨⟨(R u65 Z399 65),Z3920,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R u48 Z2025 48),(R u92 Z3097 92)⟩,⟨⟨Z596,Z4003,Z596,Z596⟩,Z1457,(R (R Z2274 u100 100) u112 112),Z3378⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2560,Z3591⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3839,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),Z1889,Z2841⟩,⟨⟨Z442,Z3941,Z442,Z442⟩,(R Z1294 u58 58),(R u121 Z2093 121),(R Z3210 u122 122)⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,(R Z2323 u125 125),Z3434⟩,⟨⟨Z872,(R Z4133 u114 114),Z872,Z872⟩,(R u1 Z1647 1),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3876,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u70 Z1944 70),Z2886⟩,⟨⟨Z480,Z3961,Z480,Z480⟩,(R u92 Z1350 92),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3292⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,(R u96 Z1518 96),Z2420,Z3486⟩,⟨⟨Z919,Z4163,Z919,Z919⟩,Z1687,(R u117 Z2732 117),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u36 Z1751 36),(R Z2776 u53 53)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1216,(R u71 Z2000 71),(R u121 Z2943 121)⟩,⟨⟨Z528,Z3985,Z528,Z528⟩,(R u96 (R u92 Z1419 92) 96),Z2201,Z3331⟩,⟨⟨(R u48 Z752 48),Z4073,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1563 96),(R u57 Z2497 57),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),(R u36 Z1806 36),Z2823⟩,⟨⟨(R u65 Z409 65),(R Z3926 u114 114),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),(R (R Z2063 u100 100) u112 112),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,Z1465,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3385⟩,⟨⟨(R u65 Z837 65),Z4117,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 (R u92 Z1618 92) 96),(R Z2566 u58 58),Z3599⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R Z1900 u69 69),(R u117 Z2846 117)⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,(R u92 Z1298 92),(R u121 Z2102 121),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4029,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,(R Z2328 u125 125),Z3443⟩,⟨⟨(R Z895 u114 114),Z4138,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1655 1),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3880,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2896⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u96 (R u92 Z1402 92) 96),Z2154,(R u96 Z3299 96)⟩,⟨⟨(R u7 Z697 7),Z4049,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1523 96),Z2425,Z3505⟩,⟨⟨Z931,Z4167,Z931,Z931⟩,Z1698,(R u117 Z2739 117),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,Z945,(R u36 Z1707 36),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u7 Z1965 7),Z2906⟩,⟨⟨Z507,Z3974,Z507,Z507⟩,(R u96 (R u92 Z1407 92) 96),Z2165,(R Z3311 u112 112)⟩,⟨⟨(R u71 Z721 71),Z4057,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,(R Z2432 u112 112),Z3514⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u117 Z1034 117),Z1763,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z376 1),Z3909,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),Z2011,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3994,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1434,(R Z2222 u123 123),Z3341⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,(R u96 Z1570 96),(R u121 Z2528 121),Z3572⟩⟩,⟨⟨⟨Z162,Z3827,Z162,Z162⟩,(R u6 Z1076 6),(R (R (R u36 Z1825 36) u44 44) u52 52),(R u117 Z2834 117)⟩,⟨⟨Z424,Z3933,Z424,Z424⟩,Z1274,(R u57 Z2074 57),Z3198⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,(R Z1477 u125 125),Z2304,Z3403⟩,⟨⟨Z849,Z4123,Z849,Z849⟩,(R u96 (R u92 Z1625 92) 96),(R (R Z2616 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2859⟩,⟨⟨Z466,Z3950,Z466,Z466⟩,Z1334,Z2112,Z3257⟩,⟨⟨(R u70 Z668 70),Z4034,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1510 96),Z2365,Z3469⟩,⟨⟨Z902,(R Z4151 u114 114),Z902,Z902⟩,(R u65 Z1673 65),(R (R Z2694 u100 100) u114 114),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R (R Z1742 u100 100) u114 114),Z2764⟩,⟨⟨Z315,Z3897,Z315,Z315⟩,(R u96 Z1194 96),(R u7 Z1977 7),Z2910⟩,⟨⟨Z519,Z3978,Z519,Z519⟩,(R u96 (R u92 Z1412 92) 96),(R Z2169 u122 122),Z3320⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3792,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1786,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z383 1),Z3917,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),(R u48 Z2019 48),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,(R Z1453 u61 61),Z2265,Z3373⟩,⟨⟨(R u1 Z802 1),Z4086,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2547,Z3578⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3833,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),(R u117 Z1881 117),Z2838⟩,⟨⟨Z434,Z3937,Z434,Z434⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2081 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2311,Z3424⟩,⟨⟨Z860,Z4129,Z860,Z860⟩,(R u96 Z1637 96),Z2623,Z3645⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3873,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R (R Z1346 u28 28) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z677 70),(R Z4041 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,(R Z2379 u112 112),Z3479⟩,⟨⟨Z911,Z4156,Z911,Z911⟩,(R u65 Z1682 65),(R u117 Z2727 117),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z976 u28 28) u52 52),Z1746,Z2768⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1204 96),(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,(R u92 Z1416 92),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3325⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,(R Z1558 u32 32),Z2488,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R Z1796 u100 100),Z2813⟩,⟨⟨(R u65 Z402 65),Z3921,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),(R u48 (R u36 Z2028 36) 48),(R u92 Z3098 92)⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,Z1459,(R (R Z2275 u100 100) u112 112),Z3380⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,(R (R Z2562 u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3840,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u117 Z1890 117),(R u117 Z2843 117)⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2096 121),Z3211⟩,⟨⟨(R u6 Z641 6),(R Z4025 u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1490,(R Z2325 u125 125),Z3437⟩,⟨⟨Z873,Z4134,Z873,Z873⟩,(R u1 Z1649 1),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3877,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2889⟩,⟨⟨Z481,Z3962,Z481,Z481⟩,(R u92 Z1356 92),Z2144,(R u96 Z3294 96)⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1519 96),Z2421,Z3491⟩,⟨⟨Z921,Z4164,Z921,Z921⟩,Z1693,(R u117 Z2733 117),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,(R u36 Z1752 36),(R Z2777 u53 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),(R u71 Z2002 71),(R u121 Z2944 121)⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,(R u96 (R u92 Z1420 92) 96),Z2207,Z3333⟩,⟨⟨(R Z760 u32 32),Z4074,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1564 96),(R u57 Z2502 57),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2824⟩,⟨⟨(R u65 Z411 65),Z3927,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),Z2064,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z610,Z4010,Z610,Z610⟩,Z1466,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3386⟩,⟨⟨Z840,Z4119,Z840,Z840⟩,(R u96 (R u92 Z1619 92) 96),(R (R Z2567 u52 52) u58 58),Z3602⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),Z1905,(R u117 Z2847 117)⟩,⟨⟨Z454,Z3946,Z454,Z454⟩,Z1301,(R u121 Z2104 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4030,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1502 u32 32),Z2360,Z3445⟩,⟨⟨(R Z896 u114 114),Z4139,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1656 1),Z2678,Z3663⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2897⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,(R u92 Z1403 92),Z2156,Z3301⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2427,Z3508⟩,⟨Z933,Z1699,(R u117 Z2742 117),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,Z1710,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1184 u32 32),(R u7 Z1968 7),Z2907⟩,⟨⟨Z510,Z3975,Z510,Z510⟩,(R u96 (R u92 Z1408 92) 96),(R Z2166 u122 122),Z3317⟩,⟨⟨(R u71 Z723 71),Z4059,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,(R Z2433 u112 112),Z3515⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3787,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1772,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z377 1),Z3910,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R u48 Z2013 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 Z556 92),Z3995,(R u92 Z556 92),(R u92 Z556 92)⟩,Z1440,Z2252,Z3351⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,(R u121 Z2529 121),Z3574⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3828,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1077 6),Z1852,(R u117 Z2835 117)⟩,⟨⟨Z425,Z3934,Z425,Z425⟩,Z1275,(R u57 Z2076 57),Z3200⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R Z1478 u125 125),Z2306,Z3412⟩,⟨⟨Z854,(R Z4125 u114 114),Z854,Z854⟩,(R u96 (R u92 Z1626 92) 96),(R (R Z2618 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2862⟩,⟨⟨Z468,Z3951,Z468,Z468⟩,Z1339,Z2117,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1511 96),Z2372,Z3470⟩,⟨⟨Z903,(R Z4152 u114 114),Z903,Z903⟩,(R u65 Z1676 65),(R (R Z2696 u100 100) u114 114),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1743 u100 100) u114 114),Z2765⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3898,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1198 96),(R u71 Z1988 71),Z2911⟩,⟨⟨Z521,Z3979,Z521,Z521⟩,(R u96 (R u92 Z1413 92) 96),Z2170,Z3321⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u117 Z1043 117),Z1789,Z2806⟩,⟨⟨Z391,Z3918,Z391,Z391⟩,(R u121 Z1246 121),(R u48 (R u36 Z2022 36) 48),Z3095⟩,⟨⟨Z584,(R Z4001 u114 114),Z584,Z584⟩,(R Z1454 u61 61),(R (R Z2270 u100 100) u112 112),Z3375⟩,⟨⟨Z814,Z4087,Z814,Z814⟩,Z1576,Z2548,Z3579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3835,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R u117 Z1884 117),Z2839⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2083 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1486,Z2317,Z3425⟩,⟨⟨Z863,Z4130,Z863,Z863⟩,Z1640,Z2626,Z3652⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z477,Z3959,Z477,Z477⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,(R Z2381 u112 112),Z3481⟩,⟨⟨Z913,Z4157,Z913,Z913⟩,(R u65 Z1684 65),(R u117 Z2729 117),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u28 28) u52 52),(R u36 Z1748 36),Z2770⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1207 96),(R u71 Z1997 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z526,Z3983,Z526,Z526⟩,(R u92 Z1417 92),(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨⟨(R u48 Z743 48),(R Z4070 u114 114),(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1561 96),(R u57 Z2490 57),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R Z1797 u100 100),Z2814⟩,⟨⟨(R u65 Z405 65),Z3922,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),Z2040,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4007,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,Z2276,Z3382⟩,⟨⟨(R u65 Z832 65),Z4114,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 (R u92 Z1614 92) 96),(R (R Z2563 u52 52) u58 58),Z3595⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3841,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u117 Z1892 117),(R u117 Z2844 117)⟩,⟨⟨Z448,Z3943,Z448,Z448⟩,(R u92 Z1296 92),(R u121 Z2098 121),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,(R Z2326 u125 125),Z3439⟩,⟨⟨Z876,Z4136,Z876,Z876⟩,(R u1 Z1650 1),Z2643,Z3658⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3878,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2890⟩,⟨⟨Z484,(R Z3965 u114 114),Z484,Z484⟩,Z1362,Z2147,Z3295⟩,⟨⟨(R u7 Z691 7),Z4047,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1520 96),Z2422,Z3500⟩,⟨⟨Z924,Z4165,Z924,Z924⟩,(R u36 Z1695 36),(R u117 Z2736 117),Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,Z1009,(R u36 Z1754 36),(R u117 Z2781 117)⟩,⟨⟨Z368,Z3906,Z368,Z368⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,(R u92 Z1421 92),(R Z2217 u123 123),Z3335⟩,⟨⟨(R u96 Z768 96),Z4075,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1566 96),(R u57 Z2503 57),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1071 6),(R (R u36 Z1822 36) u52 52),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z412 65),Z3928,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R u57 Z2067 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z612,Z4011,Z612,Z612⟩,Z1468,(R (R Z2301 u46 46) u61 61),Z3388⟩,⟨⟨Z845,Z4120,Z845,Z845⟩,(R u96 (R u92 Z1620 92) 96),Z2594,Z3603⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),(R u6 Z1909 6),Z2849⟩,⟨⟨Z457,Z3947,Z457,Z457⟩,(R u92 Z1306 92),(R u121 Z2106 121),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1505 u32 32),Z2361,Z3446⟩,⟨⟨(R Z897 u114 114),(R Z4147 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1659 1),Z2680,Z3665⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3882,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,Z1952,Z2898⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,(R u92 Z1404 92),Z2158,(R u96 Z3303 96)⟩,⟨⟨(R u7 Z703 7),Z4053,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,(R Z2429 u112 112),Z3509⟩,⟨Z937,Z1701,(R u117 Z2745 117),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460611 ok2460611)
