import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 119861129461846) (lf 3154452519) (lf 3154452519)) (lf 1441185969377509408) (lf 129757943210148)) (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 43435877294147) (lf 69826438291535)) (node (node (lf 1253401) (lf 16643981317) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 1794261) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 121510733455517) (lf 3195163))) (node (node (node (lf 303109) (lf 3440975) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 130857454854310)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 5436448843) (lf 7449976881)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 14564368581) (lf 3219847)) (node (node (lf 270365) (lf 11274879016) (lf 270365) (lf 270365)) (lf 103916399665309) (lf 8523604055) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 954875284410613892) (lf 130857723322570)) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 5436465227) (lf 25233924152)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 14967054551) (lf 3260681)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 516143) (lf 140202699579551) (lf 3506485))) (node (node (node (lf 1417349) (lf 3457381) (lf 1417349) (lf 1417349)) (lf 129205167022243) (lf 127007486173379) (lf 130307900350637)) (node (node (lf 7822230220957683957892) (lf 12482723845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 14966972615) (lf 141304224653533)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 1558297154224209946) (lf 3178773)) (node (node (lf 99517145063587) (lf 14362001480) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044446) (lf 6913024035) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 61029808365639)) (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 1486237360290627659) (lf 131407411994831)) (node (node (lf 10330428900450345598996) (lf 17046683653) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3422871575) (lf 1761475) (lf 140203773386943)) (node (node (lf 10671579287) (lf 10201137176) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 139103053717661) (lf 3457315))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 138553901154406) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505150531) (lf 136904835916005)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (lf 91277957943850287122169894) (lf 7315529805) (lf 202317522370608)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 14295802005) (lf 3293443)) (node (node (lf 88521156264080) (lf 125355600674856) (lf 88521156264080) (lf 88521156264080)) (lf 139100905971885) (lf 52232909938767) (lf 3522857))) (node (node (node (lf 684626317392527492) (lf 3342687) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034107016) (lf 1630279) (lf 130857655943338)) (node (node (lf 46732801187861) (lf 1105925) (lf 46732801187861) (lf 46732801187861)) (lf 401453) (lf 5302214727) (lf 136904835801273)) (node (node (lf 2214830107) (lf 17046757502) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 14967038151) (lf 3195149)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 1144036915530023070) (lf 3424567))) (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 2080579607) (lf 14227767301) (lf 2080579607) (lf 2080579607)) (lf 31339638464533) (lf 1712209) (lf 140754468831452)) (node (node (lf 8117414157133615939732) (lf 14630920282) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 14967087323) (lf 3326229)) (node (node (lf 125906229436579) (lf 1917000) (lf 125906229436579) (lf 125906229436579)) (lf 4228358177) (lf 59930162520101) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 1612349146651181126)) (node (node (lf 270353) (lf 3424627) (lf 270353) (lf 270353)) (lf 8707709976289488486564) (lf 129207314784459) (lf 140203773452495)) (node (node (lf 119307280490633) (lf 1187975) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820822) (lf 981902380739608722) (lf 140203706269886)) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 1135028616763637916) (lf 3227941))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 17047568510) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55531042054213) (lf 136355080093924)) (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (lf 16040468655) (lf 14832738507) (lf 202317387923504)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 1761367) (lf 3449251)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 69825364451359) (lf 3260715))) (node (node (node (lf 630801) (lf 3473761) (lf 630801) (lf 630801)) (lf 1342104577880981547) (lf 56630151028807) (lf 7315693613)) (node (node (lf 99516339626131) (lf 1089553) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 7449731143) (lf 136904768684216)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 119311441764505) (lf 3326221)) (node (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 23623090208) (lf 3359035))) (node (node (node (lf 647185) (lf 3539303) (lf 647185) (lf 647185)) (lf 3288703013) (lf 44535120437257) (lf 1135037413930401964)) (node (node (lf 5838659603) (lf 14630469637) (lf 5838659603) (lf 5838659603)) (lf 11363446580124630417428) (lf 663631) (lf 1153060608667254972)) (node (node (lf 4228128799) (lf 15436226662) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 14832853147) (lf 3277079)) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 4094107697) (lf 1603340847750594596) (lf 3490115)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035920284480454790) (lf 139652607492186) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1614019) (lf 13208364209366475784230)) (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 981897982156300482) (lf 1076488969238724782)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 186922681532436) (lf 17249042680)) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 6376087631) (lf 3227943))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 117111747289283) (lf 136355080077480)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 15906480325) (lf 3080313)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 188022797295638) (lf 3383707)) (node (node (lf 6644097059) (lf 116560312827956) (lf 6644097059) (lf 6644097059)) (lf 516155) (lf 140202699612375) (lf 3375413))) (node (node (node (lf 1286289) (lf 3309923) (lf 1286289) (lf 1286289)) (lf 129205167038635) (lf 56630687948871) (lf 68726792429613)) (node (node (lf 117110136316053) (lf 11274616837) (lf 117110136316053) (lf 117110136316053)) (lf 417827) (lf 16040730831) (lf 208915598770236)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 33539064487963) (lf 119311374647448) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 6913040483) (lf 3277117))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 1477220814650114056) (lf 7449927759)) (node (node (lf 711652314142883974) (lf 15435874309) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 663625) (lf 210015244632126)) (node (node (lf 6375596059) (lf 16644186232) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 14698504347) (lf 3473689)) (node (node (lf 8412526040113757855876) (lf 15705210964) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806195463340117327904) (lf 130307766132901) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 1441184869865881632) (lf 127558718357668)) (node (node (lf 1695879) (lf 3441009) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 50033081294923) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 16644087928) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 1745091) (lf 141304358887647)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 565253) (lf 3375445) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 127558852591782)) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 5167996997) (lf 7449747505)) (node (node (lf 50031738724379) (lf 589831) (lf 50031738724379) (lf 50031738724379)) (lf 466985) (lf 14564368533) (lf 3227907)) (node (node (lf 270361) (lf 116559507521576) (lf 270361) (lf 270361)) (lf 139100906021045) (lf 6376054815) (lf 3424553))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 5436465223) (lf 141303956185305)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 14564384967) (lf 3293449)) (node (node (lf 11476983971) (lf 15704948788) (lf 11476983971) (lf 11476983971)) (lf 516127) (lf 1144036915530088654) (lf 3522869))) (node (node (node (lf 1679493) (lf 3506533) (lf 1679493) (lf 1679493)) (lf 837765199746654370) (lf 127008023044291) (lf 139104127639757)) (node (node (lf 7822230220957885309060) (lf 12483338298) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661834789) (lf 16040714439) (lf 141304224653501)) (node (node (lf 12684861589) (lf 14362001425) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 190221820583962) (lf 3195157)) (node (node (lf 125905424130211) (lf 14630469704) (lf 125905424130211) (lf 125905424130211)) (lf 139650795946142) (lf 13060754226330580041762) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 6912532515) (lf 138552827412566) (lf 6912532515) (lf 6912532515)) (lf 6644342851) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 3539313) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 120410416455883) (lf 131407411994799)) (node (node (lf 10330428896601853558792) (lf 17046741118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228177943) (lf 1761427) (lf 140754603065566)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 1135028616763703500) (lf 3522851))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 139653412798566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042021443) (lf 128108608659625)) (node (node (lf 10109040946669330530323) (lf 3219847) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11879702699) (lf 7315497029) (lf 1657385143260282928)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 119311307415701) (lf 3326211)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (lf 1400875) (lf 47833655337027) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 1089543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 401449) (lf 6375989323) (lf 140754200363224)) (node (node (lf 1946378261) (lf 10200743953) (lf 1946378261) (lf 1946378261)) (lf 101716906541208) (lf 14967038103) (lf 3244301)) (node (node (lf 55528088969251) (lf 12482838586) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 1144036915261587614) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 3424615) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703019) (lf 1035945575395639430) (lf 1135037413930598604)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 5436465229) (lf 140754468831420)) (node (node (lf 1302559) (lf 15301640209) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 122610379350219) (lf 3162391)) (node (node (lf 99517413531813) (lf 16643981384) (lf 99517413531813) (lf 99517413531813)) (lf 4228325425) (lf 55531981545509) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 15705260122) (lf 127005338443943) (lf 127005338443943)) (lf 11880144576919061954627) (lf 1612349146651181094)) (node (node (lf 401425) (lf 3473779) (lf 401425) (lf 401425)) (lf 1433647) (lf 129206509461699) (lf 140203773452463)) (node (node (lf 119309428007061) (lf 10200743943) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674166186006) (lf 1744981) (lf 141304359002361)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 1135028616360984732) (lf 3309861))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 138555109113976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042086981) (lf 1117020816129425576)) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15906480331) (lf 811059)) (node (node (lf 120407194837147) (lf 15301640199) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 52232641372183) (lf 3482023)) (node (node (lf 6644080675) (lf 139649252048936) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 368669) (lf 3490145) (lf 368669) (lf 368669)) (lf 129204361732267) (lf 56630687899719) (lf 8389501005)) (node (node (lf 117110136283283) (lf 1187973) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 7449862223) (lf 1153058409375531192)) (node (node (lf 4093878293) (lf 12080021521) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 136903762043033) (lf 3162383)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 193520355377184) (lf 3391803))) (node (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 4094042157) (lf 1477224663142154308) (lf 1135037413527748780)) (node (node (lf 5838725143) (lf 14630821978) (lf 5838725143) (lf 5838725143)) (lf 11363464594523139899412) (lf 5436448841) (lf 2089087)) (node (node (lf 6375612447) (lf 1916945) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 121510733373595) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 119860995244116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094107681) (lf 1603336999258325028) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 126459138850916) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13624729795) (lf 131407277777063)) (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 1053955576194228418) (lf 1144045712696787118)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 466997) (lf 186922681532436) (lf 3162371)) (node (node (lf 270367) (lf 139648178307096) (lf 270367) (lf 270367)) (lf 68723570810909) (lf 8523604059) (lf 3260711))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 125907840311491) (lf 131407546245323)) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 15906611405) (lf 25233924152)) (node (node (lf 120407194820755) (lf 1916935) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 188022327394326) (lf 3178761)) (node (node (lf 6644129827) (lf 117659824472116) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 140202699612367) (lf 3391797))) (node (node (node (lf 1417361) (lf 3375461) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 98530627489893313900199942) (lf 13429788191944442740780)) (node (node (lf 117110136348821) (lf 11275378728) (lf 117110136348821) (lf 117110136348821)) (lf 417811) (lf 13893198023) (lf 25502392380)) (node (node (lf 14832345243) (lf 589841) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 136354006220952) (lf 3293455)) (node (node (lf 88255274378863047984037892) (lf 138550948364346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 6778806339) (lf 3309885))) (node (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 1477224663142154248) (lf 7449927727)) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (lf 103366442524836) (lf 14027440272) (lf 210015244501054)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 999920078253801626) (lf 3490073)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 1441185969646010416) (lf 128108474179749) (lf 3342661))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 126458199326806) (lf 6912548903) (lf 6912548903)) (lf 1597507) (lf 129757741613220)) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 50032947060803) (lf 13503584176538181550126)) (node (node (lf 13745439023113) (lf 16912449541) (lf 13745439023113) (lf 13745439023113)) (lf 3825623063) (lf 1745043) (lf 141304358887615)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 15705358438) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 1071984270166769830)) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 7315497035) (lf 7315529777)) (node (node (lf 50029859659795) (lf 1105992) (lf 50029859659795) (lf 50029859659795)) (lf 466969) (lf 14832804037) (lf 3260675)) (node (node (lf 88521290514576) (lf 117659019165736) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021037) (lf 8523604047) (lf 3457321))) (node (node (node (lf 79791760533807327459983364) (lf 3244383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 1026937276495052932) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 401455) (lf 6376005711) (lf 141303956185273)) (node (node (lf 981886983952621714) (lf 16912539772) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280873) (lf 122610110881991) (lf 3326217)) (node (node (lf 93469629776035) (lf 136351522422836) (lf 93469629776035) (lf 93469629776035)) (lf 1040447) (lf 1004422578034032798) (lf 3359031))) (node (node (node (lf 1417373) (lf 3539301) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 127008023109831) (lf 139104127639725)) (node (node (lf 1237015) (lf 589829) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 16040845519) (lf 141304224522429)) (node (node (lf 14832345237) (lf 14362484822) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 190221619118106) (lf 3227925)) (node (node (lf 99517413499043) (lf 15301640264) (lf 99517413499043) (lf 99517413499043)) (lf 4228358201) (lf 1876069) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 139652339056726) (lf 6912598055) (lf 6912598055)) (lf 5033746499) (lf 56631493189671)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 10330428900450345598984) (lf 1187847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666500304918) (lf 1794243) (lf 140754603065534)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 995415378645057692) (lf 3178789))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 16644915320) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734412161093) (lf 136904835915945)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 12249124497688531386436) (lf 1657385143260282928)) (node (node (lf 10404368998033204142098) (lf 14362402902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 121510330671253) (lf 3350935)) (node (node (lf 2617548835) (lf 15704850472) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 52232909938719) (lf 3195179))) (node (node (node (lf 237585) (lf 3408225) (lf 237585) (lf 237585)) (lf 32438747504683) (lf 56629748359235) (lf 8389501029)) (node (node (lf 83418980732527781374738436) (lf 1106053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318457409680) (lf 7449731147) (lf 140754200363192)) (node (node (lf 4093878299) (lf 10201735192) (lf 4093878299) (lf 4093878299)) (lf 136351858458792) (lf 999917878962077846) (lf 3260685)) (node (node (lf 29140078338083) (lf 116560715481146) (lf 29140078338083) (lf 29140078338083)) (lf 4228341791) (lf 6376005665) (lf 3506487))) (node (node (node (lf 253969) (lf 3457383) (lf 253969) (lf 253969)) (lf 3020251173) (lf 44535120453701) (lf 1135037413930598572)) (node (node (lf 5838675991) (lf 14362001413) (lf 5838675991) (lf 5838675991)) (lf 11363464596172608782372) (lf 5436465225) (lf 140754468700348)) (node (node (lf 2214846491) (lf 15302008932) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 122610379350171) (lf 3211543)) (node (node (lf 125905692598437) (lf 16912449608) (lf 125905692598437) (lf 125905692598437)) (lf 4228325409) (lf 59930162274341) (lf 3391811)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 1612345298024710182)) (node (node (lf 663569) (lf 3506547) (lf 663569) (lf 663569)) (lf 3288719403) (lf 129207314800843) (lf 1144045712696983758)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103722518) (lf 22817710148) (lf 17249059068)) (node (node (lf 8191210140627843104918) (lf 15704719384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 1826911) (lf 3162407))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (lf 97926090784102505085681668) (lf 128108541542568)) (node (node (lf 1237139) (lf 3473789) (lf 1237139) (lf 1237139)) (lf 12819226795) (lf 15906513101) (lf 24831082546)) (node (node (lf 102814874558611) (lf 15301927012) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 188022797295686) (lf 3514795)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 69825364418591) (lf 3457327))) (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (lf 102815948431523) (lf 47834057990211) (lf 8389500973)) (node (node (lf 99516339658901) (lf 10200743941) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 100949364644900102929465414) (lf 2072701)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 34638710399027) (lf 136903762026649) (lf 3211535)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 193520355377184) (lf 3440955))) (node (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 7315267629) (lf 12101424440460528091144) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 15301640197) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 5436448841) (lf 69826438225983)) (node (node (lf 2080595991) (lf 1917073) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 14967070923) (lf 3408153)) (node (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4094042145) (lf 1603340847750348836) (lf 3195205)))) (node (node (node (node (lf 73733) (lf 3391821) (lf 73733) (lf 73733)) (node (lf 1035923583015338118) (lf 15705342052) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630403) (lf 128108608413863)) (node (node (lf 1712273) (lf 3408249) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 1053962173398212802) (lf 1144045712428351662)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 186922681532436) (lf 3187075)) (node (node (lf 2214830105) (lf 98967321215016) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 6376087583) (lf 3309863))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (lf 128104447385737) (lf 125908377182403) (lf 131407546245291)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 8707854109071898132676) (lf 25233924152)) (node (node (lf 120409073901723) (lf 1917063) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1540282755446259734) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 119858847760436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 140202699612319) (lf 3424565))) (node (node (node (lf 1679505) (lf 3391845) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 98531217785703672605851654) (lf 139104127639781)) (node (node (lf 6641530511650192507012) (lf 12080021509) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 14966972619) (lf 208915598770236)) (node (node (lf 10805813397) (lf 1187912) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 1794139) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 139650460008506) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015844126878) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 1477224663142137864) (lf 8523735119)) (node (node (lf 963857191877664902) (lf 1916933) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366442524820) (lf 14027423888) (lf 1720444884026638398)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 121510733455565) (lf 3522841)) (node (node (lf 2751782947) (lf 138552693194836) (lf 2751782947) (lf 2751782947)) (lf 1441185969646010400) (lf 130307497435301) (lf 3162439))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 15705227350) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 1892455)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 1486230763086635074) (lf 140203773485287)) (node (node (lf 18143619751945) (lf 16912523388) (lf 18143619751945) (lf 18143619751945)) (lf 4228276263) (lf 1794263) (lf 141304358756543)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 139103053717709) (lf 3391779))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 136354877866086) (lf 26940786647049) (lf 26940786647049)) (lf 46734412128323) (lf 130857387475110)) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 5436448837) (lf 202317522370640)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 991289) (lf 14832803989) (lf 3285391)) (node (node (lf 88521290481808) (lf 119858042454056) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021021) (lf 8523603999) (lf 3506473))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 129758144315562)) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 7449747535) (lf 141303956054201)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 119311441649815) (lf 3178765)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 1144036915530088606) (lf 3408183))) (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (lf 1053944579064430763) (lf 963883583311200390) (lf 139104127590605)) (node (node (lf 1677910035) (lf 1089608) (lf 1677910035) (lf 1677910035)) (lf 29140480991253) (lf 8781650092566125297862) (lf 139104127525053)) (node (node (lf 14832607389) (lf 14630469649) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 1558297154224209946) (lf 3277077)) (node (node (lf 125905692565667) (lf 15435874376) (lf 125905692565667) (lf 125905692565667)) (lf 4228358193) (lf 59930162520133) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644359235) (lf 61029808136231)) (node (node (lf 139273) (lf 3391859) (lf 139273) (lf 139273)) (lf 15906349229) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 10330428900450345582600) (lf 1105937) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1396149973103820838) (lf 1794195) (lf 140754602934462)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 1135028616763703452) (lf 3195173))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 16913350780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505183301) (lf 136904835899561)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 13758980293) (lf 202317522141232)) (node (node (lf 10404369013426501156891) (lf 14630469639) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825639465) (lf 990910679573102740) (lf 3416479)) (node (node (lf 2885984291) (lf 136350717116456) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 69825364451407) (lf 3244331))) (node (node (node (lf 368657) (lf 3440993) (lf 368657) (lf 368657)) (lf 1342097980676988962) (lf 47834058006599) (lf 7315693645)) (node (node (lf 99516071190675) (lf 1187845) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 6375989319) (lf 140754200232120)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 136903762043093) (lf 3293453)) (node (node (lf 55528894275619) (lf 117660227125306) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 23623090256) (lf 3522871))) (node (node (node (lf 385041) (lf 3506535) (lf 385041) (lf 385041)) (lf 4094009387) (lf 40136939708425) (lf 1067481769849749676)) (node (node (lf 2080563219) (lf 14362386518) (lf 2080563219) (lf 2080563219)) (lf 11363464596172608782356) (lf 5436465225) (lf 139104060407996)) (node (node (lf 2214846487) (lf 15435874321) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 14832853195) (lf 3227927)) (node (node (lf 125906229469349) (lf 17046683720) (lf 125906229469349) (lf 125906229469349)) (lf 4228259873) (lf 1603340847750594628) (lf 3424579)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 138553095848026) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624713411) (lf 1612349146650951718)) (node (node (lf 1187977) (lf 3539315) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 129207314768067) (lf 1144045712696983726)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149972701069334) (lf 22817710100) (lf 17249059064)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 6376087639) (lf 3211559))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 139654889193596) (lf 128104447402149) (lf 128104447402149)) (lf 97926681079912863791333380) (lf 136355080093864)) (node (node (lf 1269907) (lf 3506557) (lf 1269907) (lf 1269907)) (lf 16040452267) (lf 14832738501) (lf 2039929)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 3422871587) (lf 12080185396) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 105785658223678075989245982) (lf 3522863))) (node (node (node (lf 9887797121271134814212) (lf 3539297) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 56630687883331) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 10201636888) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 14027448519) (lf 25502392428)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 136354006221012) (lf 3244303)) (node (node (lf 55528894341157) (lf 15704997946) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 23622975520) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 3211631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 12101424440460528091144) (lf 8523735143)) (node (node (lf 118208171548823) (lf 15301910628) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 663629) (lf 210015244632158)) (node (node (lf 4228112411) (lf 16643981329) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 14967070875) (lf 3424537)) (node (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 3825606689) (lf 130307766132933) (lf 3227973)))) (node (node (node (node (lf 172037) (lf 3440973) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 1663171) (lf 130857454854342)) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 1679437) (lf 7449976913)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 14832836821) (lf 3195139)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 6376054863) (lf 3375401))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 125908377247941) (lf 130307900137643)) (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 1695823) (lf 25233924152)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 1540282755446259734) (lf 3227913)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 140202699579599) (lf 3473717))) (node (node (node (lf 1286277) (lf 3424613) (lf 1286277) (lf 1286277)) (lf 129205167055019) (lf 98531217821735768159698950) (lf 130307900350669)) (node (node (lf 7822122132367603810436) (lf 12080685108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 16040714443) (lf 208915598770236)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 190221820584010) (lf 3522835)) (node (node (lf 95119098552483) (lf 14227767368) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044462) (lf 6913024067) (lf 3375425))) (node (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 1663051) (lf 8523735087)) (node (node (lf 963857191810515078) (lf 1917061) (lf 963857191810515078) (lf 963857191810515078)) (lf 101167217803412) (lf 1761493) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 139103053766869) (lf 3162395)) (node (node (lf 56627600613411) (lf 139652204838996) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969645944864) (lf 129757943210180) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2354010801f0452155447488e516462e5c5c1882b0e5e241439a884d0e261f0448482f509f229b42d083e90ba908a658e8b1b11ba008400f82cf05e21ee43dd87bd0e721cbc39888bb0f421f844598bc112121c4c11489050da22364527862f11e92eb645887a0963b2c6c46e8b9111aa008400f83490d8a236416782f10f721eec39c872f11761e843f0822912120f1458e86f903f6081433a862111f108a6010801d059608a41858713175a0fea5e0c5a117792e3e4808b8f11d92e5e011801f172d2e0e1c98021003e2e0a5c7cb1b11ba008400f82cf05e21f0439a882b0046007c5c74bbf87261b6a5dec3c50df52eee2d08b6f17732ab429a4bb7914220ca5dac8bd105d2ece27c882716be173a58dcb9111aa0d1c58d8bb18d9e2e562aa88e911ca2c8c412872f17292c6e58d8ba90d862e4446a834701ca233c4648021003a006c5d988d9059608cc3d0872f104a2c8c47480d917612ece317862d11ea23e44728acb169e2e525d8c04b02352ea65c888d5068e008c00e86d10aaa23a44728b2309f220943978809109a11d429985ce94db15544748b2314da2dba58dc8ed172223541a385530da21b3c010801d1636242438984ff120a23a45918825104e1cbc39887a111661b5c32688f50c5e2d0446c4b1b91da2e4446a83470aa61b44010801d078a2c6c46c82cb04661e7c39c88bb17521bea58dc62f0c5a218447a88f90616176433b8b1b15952186317862d11ea23e4565867710c21be439988c2975f114c3084bad872624125d5c021003e0b3c5804b57898a2d5a5d4c59b0a0e23c23aec30b08011cb603b872d0eb92e460768b90974f100435185d4974b0e241b04ba389f217525d0c867117a201a5cfc5970ac52e7647c8acb11e92e461928b9097370c643674b6396c614725ccc825116221325cbc8250a312e564048b50972710542344b9191da008c00f801d0346043c3ba872f104a2e3e27f851d11d12e3616782f0971716542ea4b8987461bba3d4c7370f512e1e34086f68f4722843d14b8595ba216a5c1c2f517032df436d4b7f8c961b62565c02300422b2a5beca430f792d765ae8b2296f7290c4134b798cee2dde2ec861096eb176430a4b73964623a25b8c5d90cee184a5b7c5a10df52db62df8b6b8d221c2a5b4c6f716cf2b744254b658572022a5b1c82716c3175c5afc731109d2d7641586db0e6a22da536ca6d11752d6e5aa87e096b31cd445286bc96af131c37b4b5591621eea5a9cb030ded2d46011801d15b12d3e458885c969b295c3cf477b90aa1dea5a5cb450d752d263e288bd0fbd2d1e398889e8eff22a43bf4b45913e22843f1475580ee04b43aa878191561e025a1c021003a2d061658232967f193454f4b3d96721ee256fc6bd15be1bea59dc53509a21bda59cc73911761bea59bc3a306e52cd6451886d0c252cce1c186da8f4b1ccc3d24b318cd201aa597c6bf0db62cb644e8b2b916222ba594c72f115e1b6a593c54f0da12c962a786ce9647008c00f8518964318a43684b158f8a1ce458a4b1f901211f258ec021003e0b3c178830f14ae1ee258dc85d0c262c66397886895fb176457e4b178b361bea559cab3045d2b1e56387a4962b1e7c1174b13861e2c4656187c4961f19d43104b0d95120bb2585c37d06bd1f0e39b87c296132c144124b078e7222ec37c4b058e5e227435e4b0395be1af2580c6bf113a22c43dd82f095ff1cd44154afd804600842f98afb90b62be639c888d0d692bde28c8af590c2221c4144af385e22bc64158aef90aa1f02576c80915d722c44124ae9868a1b42573ca7f0f7d2b9633b8ae38d822b8637c8adf91362b7645e88ba95b7193447a4ad989f211f256bc611154a226a56aca8b0d7d2b4e44f8ad19142220a567c72702592b362288610959717642f94ac9901a2b1e44388a2958b1c743d5824e8f3322643cc47d18e721f42561c7391583226c35f4abf85a22af6010801f05e12ace55987a495772ad43d34ab98c521b2a55bc67d0df12ad639a880e95671ccc45186be956319743754aaf88b214d42698610955b20cc45088c0900322644004aab8b52116429a4a898d7e1ec654487ba8e4f1e1439387b1049d2aa6168838905d92a9e3dc8aa5917a219a551c4b700d52a8621885f2953f17642f84a8d89622a3254ec2cf1176230439c87310f721f7c3e482ef07fa040c1884a9b8c06180425c84409527138c5494a998d26138c0454a9784c2192254ac2110c5a188a549c2bd01152a4612d8378951f184c1158867117a1e7a546c4b30dd12a2e42e8a8991622272543c0f301e2292a542c7cb10db221c4364a838172145a540c3db0b821c4253fc73310c129f6076831094f710c428a4a79840a0c3a53bc0ed14eb031c29c851714e729b44174a718e5e1eec1774a6f8186145a536c739104529ae30285ff0c5e07ca52cc00503ae2962534c50f0a1a0062533c58300d529961d38a5294c7190c324828f096601aa3a4c7550e43015c390874894c31c740618a5f8e36001252ec4970c8d296e0028a5980ae1c6c454874694af22f43e24a5590ce1842529c6650cc601aa528c3cf0df1293e3268a4d87261b62525c20b041a292600280770e3e22ac3aa4a478eaa01da522c6d714871cc44594a418d6a1aec44688bd113528fe20b8640947b078417f4a3b864e1af251cc1ef0c05) (q (ReplayFast.packedGroup 6 0x1632688c59716bd343e4278c9696bf2d7c64b4d0d909e22844198c4c9a1713e4684c1a30bad341e2cb8c4c9a0b2d9c2e8433986721af2681c68712e92d860d18b6096bf2d7c360482f905e22f44258c96995f32bc4174d0196220c4267fc5d719f321544294cf78b2e31a2678c1ef06a133a659686de99af2c145df4cc78c9a17ba661c05d00b2164c64fc5010b211cbe1938b2e8ad333a46638cc30b2a01f403c85690e0e17142b6897d193e213439788af19ad317604c8097068e155466a45699986259467889790ad2165467b8c5d0d9533de2ca856919862594674897d19e225e467c895519fe33dc36b864d12d933fe2ca88af0e5e213464f4cfb89f2257267cc393059e0c6c67d895119f233f65c082ec99f718bc316896d12e2257432684530dbe22b439cc739105e14d267cc1d512da2574314897108a614d44178739115a1b6a67bcc5d0d961b3c1f5862f063225344ae8951189a010441c87a918c531762aa8c5c99eb0e2436d4cf386422552678ccf1178f2f1c4574cf199d225f4663856900fa017459989590dae1b6c325837b12ea140467886410a061262678c709189f313c1b94cef8d72192c5f64ced976a212a675c72f115e1b5a674ccc30ad201f403c857f0b89339e33b86f699cb1aec3268bec960b2c144574ce38726334a670c6b30c25336645c87c305d9331e663859500fa01e42e4856d19b1337e3538cdd9176336e45e887e99b325f44c0807b00f20f8c5de88bb0e7222b466bc6db06f60e0c1b9895899ab036408f4cd396861b6a668c6d7199f2d0c37b4ccd97da1aea665c5d10db63326595884c998f15a403e80790afe1722662c62d12a1330e27f856899831a7c2e74cbf8772256265ec2cf05d91cce442873310a2173a39ac73510a532ee1db8cb90d51311e38986b10d5e192c33a8c4712e932e633a870c996f0d3406c8350996b075454f4cb38aa60faa658cbc3195932be39c889b0d7132b61e286fe995718a434e4ca999061ae2653cc9716be1ae2652cc97194732044254ca191761ce44258c9f992e257264ec6bb12f1326e06382f0993308143094c9789f2173a446c739111a0b3c35a4b199632223a64ac3c5177a324e1878c9191821f2645087c8991f2304646c8a110d5322e0ea82ed15ce2a82644c8c515fe1452643c64112e9321635e8c839136320639c88bb177931fe08a855898fb114c63dc4f90a6a31e641787391096173a39acc250e6a222263bc83718eb21543e64c73906222c44474c7188a610c4539c53514e61452637c32d0d7931b618c8c6b81723142634c33f18cf068c35e85d116bf2d7c44f4c6586f61b6a631c62912e231861028c5f859608c262ec94d18b703b40d18c598a72315e41787391096174262ac1a30ba115a602e80590ad21632629cbb5113531465848516989f01e402c80b702853136076853898970b3c1774b5996b220da624c05911a602c40704c3f987e0bba623c07d17be1902622c07b00f2310e1d183dc98830b2c3544c3f976a1ee25c2cb850be130f62ca8c3b8cea1c2a61cc3450d9930de5e785f0986b2a2c2f84c33877e2c5a39bc7370fd130c62d086f6985f145c5bd86dc985b068c0844c2b85ae0c42614c6dd1487290c42f4c2789f21a9a612c4f90d61308e229861498430c3c11083fa983f10bc2f74c1d884a112c23c4c1b81da30661dc8310982f036417f4c158c961bba609c2050c291f163e288bd0ee5304638986e895a32b443bb4c0f8a9e25742188960981b19d430f4c0b800a1e5c38fc8ab0e3d30260d184028e931d2403b4c07889214ea602c0ed0a75300e13b827108053006076831297ff2e842394a5588a613e4353887f117a29525fec2cf06212fee0cd83c308012fe61a2824897ef031c28c4bf5834617525f9c37d07f92fc61998bef85a20df417647478e8e015a5f6ca45113d2fae063851694bf10c42f7471d8e3a297a5f4c4530a692f9e45b8aff0a2d2f9606382ee97c710c42f78be195ea14525efc41f17b215bc37446fd877e1bf2223c8a910250ec620b84af088d0ebe1d88065075d2f764568739117629425edc2150c452f66546849897af12dc2204bd5896e111a5d6c59b1429299e2c28a668f772eb43dd4bd387720ff25e8c3330d792f3e54586b8979b2094397884d0ba12f2e28c8bc9904a2f1e3978bc5913a1ae25e1c8c117632d1c35c4b8384520c9c5c1480d910e2032570cae10d712ea632585fe973707ec3134b9796122c8a5cac5970ba12e3e2248626970708a435e88a30e6620345a888e496bb07ec1874b1b879e2dba430c29b08012176575889c8e630a2c03543ed878a1be21f5c3470d9d0c161a386cc845324041148305172223545ca8b9a860b08a4480830507da0cbc46c862f0c5a23d447c88e51596217442f872f0e6222044598a4f120a1c4c484867709f21abc1f5886094db2d0c36b43ed86322e4446a8b1b11da1b442aa8b8311d22394412872f109a2d744828713121213e453685a107da17525aec39316b92d0e56e88ac96372e4446a8afd8aa61b42182c90104520c6446e8b1b060a0c8c46c862f0c5a23d457e88f896372e4446a86d10aa62ea44764229920208a45c888d5163623745a18bb0970715545b94b438042007c1a488d9059e0bc43dd872f0f422d0a114c90104522e3a58ec8b30dad08a658d88dd1722) (ReplayFast.packedGroup 6 0x38be31e86008f7b22843de4e2d83da1802715c65f0c8212bc2ff4e2982b60dca713c18d06e5389652986ea9c4709641b847538ea601da710c28304c9387e13c82ec87370e6c36d4e1d854e0a941874e1b87ae169c37d4e19982a1ac23a7c057108e1d3a70bcc250c96181270ac42108e5337e27c8cdf1861219e43388bd10fe309a709c2cf01da0c7c1898c770a79384659588309bb7376c3534e0f81ca0c4a706c62f0da1382e2ec89f49c131cf438fc71f00091fe642387f88fef22643fb4e0785320a5c1874e0584be0dc2701c37b06e11fd645587f49c0302bc0ab80e09bff07040fb4dfd83860dc26fdc26506e137e633a8df78892187a6fac0ed131537ce5568c4c9be32d0c36c48af916222bc36c4def8d0e1c426f6c6750e2137ae10585e10c2537a613083709bcf0afc0fd823e9bcb18bc3664de38c9a1b626f0c64d1bb9377e3538cdb99b6219a6eec6a91bb71b646eccb2b1101375e1bc837102b2298a6eac0770ea61cea6e9c64b0d6119b632e86428cd719ac034866c8ffb22a43fe4dd193ee1a1c4fc486b914221ac3094dcf85ae0f3c1b04dcd80ce019433743e18afe17442cb89bc87bf0f8404283de9ae722cc4278d730db5372e1eb85b50df5372666f8a509b8f185c6b7cd6f10d537162c4858700d5370e2cf85d51b83130c29a4dbf80ce01a41d64dbd85fe0bec0b180de9b770e0c4eb4a9b953600ac3014db98bb22f8a6dbc3231b6b0b5c6d9c3b9061d223e44786b495db1454576847896cb00ec5b24db18a8a187a6d7c03b0572085a6d6c9cd14f6272a6d2c1d51b4a32d26d5c941011536a62bd841f0935369e2ec8a249633114c35a8b190c211d4e45487529b4b2b9c1764da3882e126a639c6b518e614d26d0c80b12fa15a44b6864d12fa2fb44bc4d7d8e321c2a405c80b12d935762248c049017147c2bf89610ad225e4405885c9987194416486b0988f0b441764a698a2a2bd42f948bb97be14d2419c431104b11cc373caed0a2915a666188bb0e26147c2b4870f076e15fc4b089750dce21a443588b111422094623896d0a2a202e218895c8dcf330c45d87130ad21c3c1db86e712e229a46ab89751aba2284419880b1b1a14d26aecc4712da17646c68610988f220c3f187130cba1bac1bd8d5d0d9a18bc4ae895109f20b2c623480b8a3e330c2b48d570dce25c42bf896111761c4c534859f12ba20cc405890d011a233c27c845308e614ec30b8423150d22ee6ab8da1117622f44258d7d12b936866ab86e712e22604673c5a119cd367e072811512993676389870a9b3716846ccc1a3194617426cbc64b0dad365645e88bb1781364e27c8d918c96363e16586b09b1b114c4ae4d7f840a185a650c37b0db929a633a86770e162602373c9750ad2330c6bf89750a3e330c469891114d215bc2b886e712b2355c4c085a119422c6a373c2610c8e1b9c1bb48279142209c28a4d8b915a22f445d83ec9b0b19346c24d8996f614526c3c8a1104d36162188515148b29144134d838d4e360667588809aff1c4c6b34d7d9302168464b4a43948617c242fc8a110bd35b628389648eef22843bb4c759ada230a407cc75101d35ee33b86169af30d2c3684d77859e2efc18d8d709aeb22844054d7382a217426b8c8b30f920c426abcd5712c91f3e3f587ce9adf228446086f89adb21b43084b618d722d8444f4d6b909e34226b4c6a308012b2656484729acf1a1c3854d658bb2193452f4d638cea190a6b0c4310a39356635c889f114223041f64d578a0e147a699c3b70df132a605983728a3f016402e858d12d2147c6998978988b14d43088bdf90da20d2561cac310cd22162cd8ca88b230c9c56f451f8b22311428f85691aae35644c0807b00fa1c2c68186990cea22143258bde910b1b2c367895d0c6a13e41a486a7129a22140d1888710a2175a6afcd410fc935662c88d570a3e25a42cd8d5906f60f145de88bb117a1f7c3678d5d86320ff41fd81a3059625341a489508fd31fa43f588570ba135664b4859b0dd6192c1e28d5912e219dc37d88c31ab7221c4428cfb0d4d3566365862d12ba25441658c25190221fa6abcd310b2225a438989810b3625746aac4f90b9e214e4298855118a2f022c8c05900ba16426a9c64d17d9321e33a8c869aa308443104c4580b2017462285909a9f2c145994d4d8c5218826a5cbc71665352645088330a69351e19e86c09a77112429a4c45988a34ec4ba4d459186350e3578d41910e221269fc4531a7b13e42394d3b80fa017432e86411a73107c24c4c458a3e15a403d805900fa017469c89791a7a34fc5ef869d0c5234ec2ff4bdf80b6016403e87130dd61c3c62283ad06d22f7c3234d3f80f601f434d86990e262ae269ec07b00fa1b8432e8ab90d31217635c885d0a2934ee292858c9a73016402e858d1a6625a269bc59718f934d667685349a67257465385971a6313fc4b24d2f80fa017400b81c10932191a658c59b19612bbe0f7862b0c0520ae4158aef05dd34b62298b769a5719dc2298d2997721bda693c0ed064a31341e28c770621144600980170a21349652b88229a470dec3754d218c5617fa68fc30b0c2d347630a8d1b8d660c3a68cc311150e0c3a3abc75700ed2fb65f686b89a2f114c29d4d1588a6301256bcad70d71344e05c80e50229204e4548813090d147e02c805d0a3e))) (q (q (ReplayFast.packedGroup 6 0x3a464f9859713e13a3e2ec85971d1b281c3438a049d0f39c47458e87135e287c4ec8b3d13893a1e7458e711d1a273448f8957136a27444e786b91962227444d88a515d61fc45da8add19f2145c2b1855f0a721bec2e780c901863a1a746ce8b1ce239ea745ce71146a288c484894712fe26cc4ee89ff143227240ea86b9066e0b4444e885d15d62d543f8881d086610ac28b82ed0ac61774051814b1d130e1452d4b3d877e2cf44874e8782ea04ac26082a71d0b1e045234e83922e23644a786fb07a60f4435c889d114a2bac3f8881d19f2145c2b1855f0bb617742e780a309822922740c337137a1ae4658889d1136229457587f1176a2b7467c85630df6049c1e889b91236254c4de89bb0a6a145c2e885630a7213440a780a3020639fe5238763019539f640a84869cf7394473cc8c1168e39de35e8e7586560c844ce490f86fa243a738ce711ce7166c2d08a009ce328342cb8a189cdf0b5c1874e6d84a61912735c2611bad39a627b84f10e91399e29c8e6581da2652731c0ed0a793986196832b1305397e0c681429cbb10fc3024e5b856e0aec0e24e59842a189a72bc64911a6098a07ec19101f9395672889d69ca7363c4c14e51879e1bea727c4f9008211ea6ffc3cf06bd2f5e272869d17a702142e545c78052009c17f45c38b8e021c2e14b7d810601fc2e54949832203fa025c097009525161918325130525063268a1c927b03b44c74439882e10e449449198026246249cc3890c9a247449acb7d0db124c601e803b0c4d24b62ec881c925319044698672924b190c30288c983822322490c1a317a524760ea8aa89233034c48ac2ff05fa0a2c0fa49118e8e05bc3a9490f85a20cbc0ea82ec920f0ee4479c32307f5234e32082830c9123360d1833b0805232613f81f2917b0b5c1dc8323040a0c3c458cb4907f522ae51f843f09321902454c323040a08c462680449143074c54f4899859e394200cc8ef0031225647588949127241c449489192062242447c90b111d221e47f888690f3239c43c485991be216242ac8d710a9211e47d8846908323dc420483d91b620f241dc8e3107520de47988368117234c045482191a6208240fc8d1103d00de0128036805b232c01647dd80361f7244bc0291bfd0aae1558bd6809700940254049804a0122022c08f0089010e0478042808f023c0234045805e0112021c02f0085011e01780468117233404540118022022a007c00f01150036006808a803324b400c489592520062449c945003122464a08018911f252400c4887927a006243cc9250031216648e801890ab245400c484792720062420c935003120f648c80189077248400c483792620062410c9110031207e48780188103020400c407f80fe006201ec03d003100ee01d8018806f00dc00c402d805a00623eec8c90031020e0418018807300e400c40578fba015a002c7dd00091d163ee87448ed31f743b44077908e01da394c8470e511d0e42387428e9b21e43a6472b90f21caa392c8790e49206643c8818900721e4401479b90f21e6a3a0c8790e811c8e44c87228f2322643c8476f91321dba3b2c8990ec91cfe44c873e902b22ac40a47ad91561eb23c7c8ab0f1d1d8e45587628f5722a43d5479591521e523b5c8a90ed51ed645087b48f0f22843c3481d9162223a256c8b10959104e45884128eb322c43ac47f1916220f23e9c8b10fa51fae45e883a8eb71fac3ad47518fd61d42055c7eb01551f5e3f587d68efb1fac3be475f90aa1d7a3f7c85510811fb642a88368553221c15441bd910e06f235ac8970d691ede44a86b48f6b224435a478b91261ad22f1c8590bc5135641084d4895b20742564789903e12b2209c7ed08251e1e3f784128ebf1fc420942a98f6a0aa23adc7b7055106f63c481bc8eb31e1c0de47518f1606f2055c75f015501de3ad80768e9b1d6403b40578ea2015a3a5c74b00ad1cae3a68056800b1cac00247298e520012392c72500091c8e3918004953b0c7c54e4c638646318a543c031150d292e0198a4a8e37008438d4bab86422eaa54cc03d153103d601880f4819b007c06641dd804207720ecc02103b1076e01081da841f00cc107445b806a116a22fc03508bd117601a845c886f008c21b4435804610d2022c01d0089010e00e8042808f007402340cb803e032a6ffc27f1bfd2f5e04d8e4e972700f45c94bd580562f5a27dc02b17a9027604e84fa88cf00f4233446b807a11aa234c03d08d111160158444809700dc02544fd813a13f206ec02701b9037e01380de81c3009c07041a78132069a0d4c0990351012601b8048952700f454940f9807203e207ec03901f903ee01c80fa843700ec10d42178076085a07fc03901fd1106015844081c7009c07142cd81360b320fcc02903f1069604c81a4843300ec10c421d80760872221c02b088507de01481f683eb00a40fa41f3805207ca700c0271c01368e2578da2876300ac1d84c07862a07ec60386248e3717642ef85e1000a076c38d88a90f19394635982d903b217c2727c27d0599393632f86009c97068c19883fc9c93059c2c98e4780d20ed2722c59b15bd227e44f88a111822dba721c4650c4d390666e86f89c7f12543204e3d83f62c4a71dc4950d12190271cc31f14f938de5b385d499d333a435e4e3587aa1be2719c1fb0892188a718c8a70d79) (ReplayFast.packedGroup 6 0x2cf44de4edd819a1c943b34eb79d6e27244ce89c707c20efc5b78edb91823b5616b87b487c3254c48d895511ba237c35985db0bba0efc5b788c1117e230c4628bb70fa61fc46a08cf90a6a3b541f08dc50abe173c2b181a104d2128476cc12914b53b564a9891b11ba1bb4374837b0c960d841af81270252310439184d105421d5a75bc2d11daa26cc75b891711b20b4428985db0bba0efc1be8b6f118222fc46387bd0fa61cdc1b08e4b024604a44c1871d0aaa1d8436780cd06320bba76ac3b91da93b5e59e8a369dab243c1978ea586fa3a765aa87e11d0f0b2c1fd4dad89f211ea5cbc09501221752236ce87076e36b423689cd11c2247c4cf89d3136a27444e789db0b2e2e5c4ec83370d7a217444e889b086210ac5758bb50a2e03240618e818fe2158c76a855e972f36745cb8e811d230b3c40e4e819b3a2e5c4e889cf0b2e20c442685350a72173c2e882cf098627344e88af90f6e208c3f785150ac6157c219842b1d9a20663c28819090d2e5e2ec89d50d0e275a236c46d1d223a3c5cb8e931d12165c50489a511da258c4958e809d1f280c2cb8a0e972f3a4c1688b97141628046ce8e8f15f2208c7524b9785a20edc2cb88f1125e259c4d38a1703aa3a724b4c96900220034007883688db11b45cb89f5143e23d44d48933137e280c768c33705a21af444e889b114a2bac40e8bb51d9733e429a8eb39d46173a5cbcb97134626e44fd82d1066e1af444e881d1ba21c2a5cbcb9714122694476896312563a044dd4b97972e27144de86b9113a226c5758bb50a6a3b2c29c4b97972e3a26478892f12ce269c50a8e8183aa0cdc35e8e9f11392e5e1688b97135e3a0457c889b17a13a065cb8e810e152e5e5cb8e889d4f0df4745c2cb117911b674589f5144223d449989bf1406283c6ce82d108da2bac3f8881d0a2e14542af84110186128c7598535176a212c2e784c11d4d3b2621b80050ff53ace28a84a30a2e030c208893311ea1324753446d85a220c442685350b9e130c7598af90f6e208c3f785150abe101c23684a71d8b10dc409c8130fe53ace2e784c3126623d42078ea310461fac2b1855f02521284753cea70bc23a62753ca1b0d0e2872751c40f0986145c28a80c308da129c7624e8b9d16268c4dc89fd05a236747598dd18bb23742745ce8b141626ec6ce82d11d4a208c57c85d91d193a2e1db8e8b11e224bc4b389a7137a285c0ea82d11d3b36747518af90d6a208c3dc851508560c7474e81fd0f9e0c3a751c5d914221a1c5094e8b9d16271c6ce86751d4e3a8c75cc2d710393a8e48d88dd1062213443485350a72173c2e884c31d46208c57f87eb0ac6157c094840d09423b243db4ea78bb2270434389c29d47246c46e85170a2a0284081814f086210ac06587610ffa1c746f5845c9d171adc1688e891362367474087b715fe3ae2740c5d913561a1c4d64dad9ce236b47518e8b0df6230445f8d87176e2d1c7538ed11dae14d429c8ecb13463a044fd4ecb8fe22c8c28b855f0a2a028420684a308623b2a76bca091d022692768ca1f1d0226a2765c0351d953b1e168881c9d4f269c50a8e819d021af26d6ce711b593a8e7388ea313fe27d44d18b3d13713a8e7388ea31406283437d8ea7117d3a8e7518a19141e23c44978967134e26f437d81d5117e0c7474f4ea39d4623d449989bf14460b4437d88c1117e23146c38bb70f6a1fc467c85150a2e14d4207855f0b9e128c23680c31d8d3a8e75189c911ba246c37d88c1117e361c5db87f10a2a145c29a85390abe10c4219842b01423b2a751c6b71d461bec74489b29d470b4446088bf1b0e2edc3da87f1164614d42af84c91d593a1e743870f1ce23a8c6d6c9dd13a6273c7688aeb1b593b5629a85391d5e05d440e812b05a63b4e39187829da327444ab891f1062213445f85350a72173c2e886fb0dee130c0b782a70e9a1e147668563107e3b3e6c38dac9d9b05bc053814902553a8e7388ea3139226e44df88dd1236254c4de89bb1d422bac3f885150ac6157c21884330856049c0948ecb0a6a1fb446286fb0dee0f441ad84cd148e20742ee871e9d971324757881d1d930b7474c4eaf8bb217747574ea39ce23a8c4ff89f5167a268a751c2d11ce23a8c47a89331446280c5078ea115d61fc440e85150a2e157c20580c309463b0c29a8ec11d8f1324762c4370fe61ff438e85e108b93b0e3f688c51ca13b0629a846d1d7f173c75ec84b1d772b747284ea98ede1d5a751ce711d463aa44d98ea115d63ae628a843113413ade7288eb1903a22fa754ce710d6e3a247544e9d85a20bc474e8c469d133ac4418884d0a6a14e42e78229063a0254261803503aa3ad42ed85dd1d5a208c41687eb0f86158c2af8c47024604a42508e889d5b17742ed85d9006a145428b843101863ab275ac2d11d671ad43e1890e9d632d544874eaf806a1324756c45d1d5700144024ea9941a3a84753caeb1d4b145421889e09d4739c450c89a7063a07544b3892f11e23a7c750c8bf1ca13a7e1688aeb16aa20741788c470bb6177474ec0c901860e1438e87471d3710cc28a4e99890e1c8c40b4b9785a20cdc0ea86bd172e217444e889b114a10cc2158aeb16aa20745da8cf90a2e0bb42ee85350b9e03240618385006a025452d4e97903a17645024e878e1e3a1a74ac597139d3a4e4de85971375)) (q (ReplayFast.packedGroup 6 0xd6c4e489c7137226f42cd8f1f137e3d0c4de859b1e0e1bda7a1c8c519f23ce664b89b69e67081464a4f1f85ae166c48d88dd1ca23c1646088bf118a361c3da87f119f214542ed85dd0ac6157c2e784330252130474c4eb78bbe3a7e2f08a489d131f5c4634e79884214621adcf1306b639e4484894712fe26cc51b89ff1d1228d419b86bd113a2bac5aa85151d3e288c75b8c4706f62ac45184eb78842071c3028ea78cba28c274fc1d51d3d3a264ff89b305a23a245118ea513360cd40638beb105a1f0c78f4ea58aa61b2c3148ea714553a2616881d51e66266c2a986cf06320ee4752890e9cf30b44789835b1cf23ce419b8eb70b36169c2d289f311e224bc4b38a171d12283c35e889d11362bac5aa8add1e0a1d5c40e85150a2e102c061872303662fc278bc2d11e2d3a2635b8e889d6f3adc73c4f399e7227f450b8a330b36394446088c71b0e1cdc5f589990aa61b3c18c83bf1e830df47434f3985a23cbc728859b0b4e16944f988f1125e259c50a8f39141e3c143a98f3f131e0cd40638f3317d60744414882d101a1f0c17783870e8e278c020842d09e611f279fc5530d9618a45088f3d8cee2942782c3d11e0a1be279dc80d0ef13ce62cd8967125e23c42d285a705a20754799898f0aa61b3c18c8a51079e243c1be87b914ae1f4457c83111c3a0d842ed85dd148e029c38f4f378862278a79ac431104d3cce19a8af3818e2bcc5f54f3189f23c2a797c8c70e6e3c0e1df8eeb86fa3baa741cc9713bd39e616889b11346269c2cd8f2f135e39e437b86751d0626a478189ac9d07166c7414f2f934e166c48b88d905a214c41df837d0df6230445f88c70f921ed43e987f10e6e0d841af855f1c9604a409381bb0822260c38f85530eda1b3c07a831906213cb637d88c3118e350439b89b70596241c1bd86eb0c96309256fc3bf067a2b7a795c40708bd3ca62a786ca9e4f25bc49b87489e4b2d543f08f238596241a790c20303fe292278fc37d05dd3c7627985ce9e37180c2ff8f19851a07ca78bc3851e2b074417647f38ffa1fca789c4ff06b53c4616588cc913f197444f8dc50dd13c3e27c88c31e1b3504785c2cb0d5d3b462e78ecb89f227a244fc6690dd60a2c14086050c86191c21e84df17b10f8627c8edc86b739c41ad85e507c2227c4fe89c7128624145058a3705a23944759c8c1118a361c5db8ecb0f69227e2f28e71113e3acc51a8909128e26cc50689ff1da22722759c89f1ce23acc50489a51d6e26ea759ce71113e3aca784cb990a293ace75989c5137a32c4783c9c30cea3c0a782c6751e06284a759c2d10bca394446088c51b0e2edc5a387b519f214d429c86b9006a08a475989fa9e0719743208eef8dd21bac5468efc913f39c444f8a0d1dde3bfc518489f9ce2227c7818eff140d3c0e3148a0513c231ee33b8b69192d227e738889f1dfe31ec4e14f0188423be60e3860298f73bfc7388c7b1df226b277fc65d0dd21bac2ff84b71dfb059c2c64c7b9ce231ea761c7250ee131ee76186b70bca14d429c8449045231ec73d862305763bb610b8ec1802e06fc54d4c7b806a0b444fb8ec11ca1227e44f8eed18f626da77bcaad0ded227e16886b70bca227c76185350a7208a401a845313be19dc37b8ec1918223146c387b519f23aca44fc62913ee3b7464b884f1b0e2edc760851487c30d6c738889f07c2282c51b8ef71ca223045db8c4d0d9615544cc4efb8e6e231a77cce51079e0c741028ef29def18a45148ef59a5627b21f0ce7107c228344c0890b1dde28c432e86010dd21bac1458dc49ddf18a45158c7d13dd0f8673883e11dde26ea779cc911cdd3bbe1df8b6f118223145db8cf90a6a3bb47774ef185ae0c8c1874eef8d96155462a89849ddb18a44e08453136d3bae165832f07f53b7631489e687c30b447388edd07c2269276ec2d10a263b744d383bf065e0df45b78ee9918222fc46387bd0fa61cdc773c2ef06c2392c1fe8149014605b4772c12d019a1d943c14ee3879e0c4276ec2d10a263b7446c8917077e0df45b788c1117e231c3de8bb70f6a1f4c39b853506be0d84725840f0376048c094871d0ec2033418d82ee9dc322fc37b4edd85a2144c1df832f06fa2dbc46088bf118e1ef45db87b50fa61cdc62382ef0a6a14e41b08e4b004207240508035081e048c76e4edf8ec2033276bc4e308cd39ee314861e913f0d6c73d89c9138a227c4dd4e7b8bca39c41688e7b146a24244a389b3141a0cdc35e889d11362d5440e8bb50a6a14e4207837d17e20bbc0e480a10e52178c22989ee9d430b2c6124e7b9ce23a8473d89ae9d4339c472888c1168e3a847718a149d43231c39b8ea10fa62d541688513077e0cbc1be8e4b05de0d841af8c4707f6048c09481af03a20b04562c0cd158a1d8275dc0d70a5d3ade19b846d8d7a3aec44d435b9ce20d6c4d489bf14460b441f0ce511182231c3de87c90e6e0efc197837d1842311a1adc5c306a611b47388eb706b6271c76b89b086b739c476f8e711dc227244ce88dd1236254c4e289bd07c21ae4658889d11361fc440e8bb515ba0b7416f85350a721bec268817b07a20d6c3ab8567081a1c8a771c3370d793b867388ee1146a26cc48787b18f622f42770cb3d135e227e73a86bd077e227a75bce711d6e3b7e50689a5167a26ea081c1030ba13ade75b8a19134e) (ReplayFast.packedGroup 6 0x25fc4a38909019a1d843b3871d0e5612142af4fa7992e27ba7d2c4ff1ce1247639381491f4a0c743938149123a3e964d383cf1e253e8e4608f3f88a6352248ec72702920f3c7898fa30d7a28547db8f1312ce24bc7a9891d141e3cfc4c78fa51f4d3cfe7898cf5115a2b745b78f3f14013c4e2cd8fa6975b22cc4568b4715ba1af45d686fa8eab19dc4fb47278e4e1d547894fb78f8622e467a4fb582ea029c0964faf89da113c23d4fab82fe167c523429f853e093a7b1ca8905dd1d56393855d02920f3c7d589a30eaa0c647d786fb11822d1c35c89af1ec63ece2aa86ce9f63003c41e4faf863216844d28e75164a26ba3aacfa71ea6245c4a782d10712169c2d28cf5116622b43de87d115ba0bbc1b0835f0df2028c3aa4fab863a3eaa7d6c00f11213eae7d58f5385a20e247a94fab8aba0b441c48cf5116622b43de87d115ba311c78b82ef06c20d7c37c86fb0392028c15085a7159d3ea635e893e9ea70e6c45988ad0f7a1f447a94f079e0e3e9e37d8fa1117d3e962d285a705a20e2467a88b3115a1ef43e88add05de0d841af86f901761d527d1c89d1f432cac67a4f9f835e09b41274f9d814214e27cdc4ed0ba92e4600f801d1722042a7a8cf51148d3e6623e895a9f2f1f043bd810a9f2b311c78b8f938392296a7c8c0a70a711c9e0a4872713663e3e18e8cf511661ef46c3897f128e24241688389188e3d6c78b82ef0392030c28a87b508161c743a38f8d885a27ba393c149079e1c9a7c5c2d1116622b43de87b50fa20d841af81bb049e014c0e8812d01860bca393ccf5115a2b7437d85a50b4e1be41c482d10fa20d7c15083611166361c2ae8a6f0e4e253c48b874d0f0a04b4796c0c90a2d1c9e18e86fb0b4e1be415087bd0aba311c78b8f2d03921c9a796c2d11eb60bbc061812c967716cc59d4b5789a214d21adc5a516ad05261ad81491392271c4ce83bf1e5a16847c4c50713753e1e33b89c09f0b03140874f838dda1bac3348a669f0310c423c4f7788622172774c0a106212fbe2ee85db0e3d0e162d0853882930d6c7748149136228dc5f789991eee28cc063833505a20e141c3c2ef0f822bfc5f54385818e0cd41c283cf070e282c2d08df39be62dba1c3c1d514420e1c0e385131f021be44608d870a3210843014f818cea3c7c779ce7b08c62a6a1c3c629145219dc1028ef30df10e1619a80c705a20bc43e08aff0f722b7452b8385070e24144bd8943079e1bec37c85a70b4a0c441878e1d01ce07f47bfc7530eae1c8c7b887469eef031c19a897b12860b442ae8339113a2d5417883cf1eed3d960e1826297df26c418e89b10aba2fbc51983bf06fa3dfc4878a211f02282c5b788c1117e231c3e987371eba3d927c0c5530d9618a47458a289eff1ee456e8b6f0a0e282a5f7c97b12861af444e8b55077e3ddc5f841499dd20d6c5f789b3065e0b441dc814913363a961be8dfe82930ee44d98f81146a25fc4a389090aba0df47528a0d0292311c0e38f25121e288a792cf251d4e1802792c6291d1628aa0a4c37d05a21ee43e08b5514ae1f4457f87e106220c3c1b08f5d07fa0fec07881fd02920b1c7bf812c9d4b0df47528a231e4a243a415c82b0a2d3e064bf894712120b442ae83370d7a22744538aeb16aa1f4c39b8f5b1e2e0df45f882ef0392030c7bf83b91eba04b41b04f7f8f061e143918f710e553df65758a7a9ef7023c049823285370a6c152822a9eeb1af444e8aeb1ee93dde35e889b15ba1bec2d285a70df222745aa8f5b0fa62bac0e4802105a23dcc7bb85151ef3102c40e4f778e4a1c8c3c28757025a0a841b3451d8ea61d1c219851c9eeb1d4c3ab87471ee21c8c7b9c0c318a13dc621385149edf2d1c3ea4c219136229c52b873718413aa61888e1d1d5203d27b5c5151ec310843024b5796ae173a5f7cf61063a2fba74ec84d192d2fbe7b08f6b1d3a3dbc37a8bef0fc63d027b7cf611d3a2fbc4608e509ecf10c42fa4e9d9ece075472885a10b4e3a747b4865d1edd3da62838a029d3b1bac1bd86f51d3a1bac1bd81d103920b442ae8f5b05de030c165867f07f61f843e98361159e0d7a7b3cf6707a63da27b3c55d1ecd3dbe2838a069edb031c6b04bef8f7a2fba7b5ca511ec20efc46387371e813da646387371eb93d9e46088bf0fa6231c39b8f658f7a3d6c16883bf06fa0fec62382ef06c20d7c16082c70392030c5674f638662260a7b0c4810b423d7e28389a49bff031c7258b5b05dd12061df86fb0636231c39b88bf0fa623043de837d077e245c46c894f0aba311c7ae8dff09013d761be819b07f937fe1c282d104da37fa7abc0ed1305120646087bd1eb622fc3e982d1077e0df47ab836106be311c17780a3035e04b43c187850f221c8c39581db0856120432784f709593d6e16883871eb303241774f57918e1cdc45f87d311821ef416883bf06fa0d841af82ef07f6028c09682951d093d56008800d00753d4e177814b06c13c6630185ff037e3c627a8c7810f5a093c1b280a302593d3e33086049e9b010423e4f4b8c9e13dc3534f4983aa3d1e5448c469e8b07542fa4ee99dd20d6a78fc67714513b9e4638737117e1f4c46087bd05a20efc1be8ee69dd33ba4789c50113fd3ba628089a31dd23c1e2d0850713e11d5615087549dd30b442ae83bf06fa0cbc77486fa9dcb028c772435b9e26)))) (q (q (q (ReplayFast.packedGroup 6 0x422c188508d876e0dca845c81d0f8d29c61888a710f8d42261dc89dca10f0dcc1408378a10b26cc841c3831d154206353907f95a61aea83ec37306ee0ad4710507b83de180283cc393065e07548384d71878a0b3c6b88a4ca0ef2d3c4405075872e067420150738622412c1e18752a0e3217c3de906f8be241b635982eca0d71bf466e8c40a0d3128c21a506788622bee57d85eea0cb07bc330865f05f60bfc0b1806aa0c3177416987b494b3073c52c505f8732196436c505d8bba0b4c40e50578c9a176433b905f0df2415c3088869191a2cac44186d907ce1aa282bc64d1b02415a82cc03520b1415e33b905f0dee133c82e80350df2415c0bf85d90c9a408c396880520c2418e2f78a7f116a1b5a830c4cf080e168422d505f8c9a29b282ec6770c9a309c82dc64d1b014166390904ea0af19dc32682a305322dc466d86a8a0ab0e2441550538b7e1a443885051831203e2827c4cf209b05fc523504b86220a8c1895049889614ea05dc0bb05aa0bba823c00f002200e2822c5af170d3d2619b8f48a087009c015852e9727138c5c94f99812a023c7cc50419f3e0d7a81fc67d089e34a25accb590a712c1e58388aca07b030c3914f97803e00741148abd1f2e235281dc10d0efa20e281cc64d0d6140de32686a6a06b22b43f5855e8faf1f5c45c503395fe1eda818c2c507f52f961988be4a05f0a3c1d6502d883640ae26d846695e32bc428c50298dee409e33b8a249edf0d7c7b786baa04b35043535023812a024c35743d187a219fc37c4b318cce2cc2810cf7b03aa25aa80fc44909ea40762168472a03700d4018853aa0331cec0224a6194c21d1a80bc4330c9e3d12393c3bf0e4e1bea80ad00b2027403c3a390118ca61b5a807c38d0db5403636a8714a0170e2c803c6550db13e2621085149843332436b4149984227240a490070b3616847c489bc9a8b351437c50098cee1be44608c8d1afd401e4ce8323077e1bec4638737118635044ce82cb12a6246c46e83fb08020e041bf819b136e13e461286af0c9619d433f86770cfa270c4e08a470c861c84464864f137e18a430050058676068c200500389e6175a7fdc2051cdd3fe632886a883ff17840ff86129f1b105c25784429e4b0efc7d24c21890226cc610831d1f6e3c944ff8cf511660e244d98d8705a20bbc0618f5b12fe251c48485150f6a102c7c68f949e4b3fcc4d989ef1e2e0e244d9897f128e242467a8fdb116e22e427984ed19f21cdc7c585d11ff61c840cd82c1148d308624089b3146e30841be82cb200626cc165837d1ff226cc197837d188e071c7925003944640067fc890e9fff193c3288ffd8e7e1d2a7fdc90713653fe65aa87e1120d3fde39b8856958b2b142394ff58b9e3fc60b985d69faf13dc25586a69ec3071c7b04c21890226cc51a833705a20df435e889d16aa2fc41dc8c209f8f112c29a4f8b83421742789c0a101e93c162ec8a2a9dcb0a64118448189023b9467a88ad15ba0f3c7898b6f1e093c1e27c89a09dcb12041c482d11dca0f3c7898f0719ea22cc45688b90f921f4456e873706c21bec55b86f902f23f1c7c58093120d3e2e16888ad0fa20d7c15080770e9a1ecc3c28f8a9e0f3c4c78389f29ea711043024ee589020e2416885131fae166c2d383cf1fe20c747a98cf5116622b43de87d105de3b941b04ff19fe233d27f9c4ff0a0239c27f8c33511721cdc7dc4fd78a260f3c7898fd70df531d6340845118ea2e1a7edccf51ebf33242e74f51812a39a2562cbb5100d120679789b1158a268c240859b0b423c167af89a69d4b0cc4752448186fa0efc48b88d905a21bec45f87d30fe20d7c1258481134e157c23f89ad0c8e197478289a89dcf046c08e815d03492b167978ac50b3614044d34ac58a263cbc1df86fb118222fc46387bd0e6e3f6c77389a705a20df41df87d306c204a4091835f0636325462382ef053a06d41368ac49dcf144c2ae831b1dcd3cbe1688f2f077e0df419782cb07f61f8c3f087df0f7a1f4c56e82ef188e3c5c1b086fb0df22adc0a581c902f2166c33f892f12ce3d42797cf2f0aba0b4472885a7077e0df419782cb0df20fec33f87e30fc21ef43e98f1705de311c1b0835f0146052c0e48ace9fdf13e43574fed8c523bca69dcd3b0c453fae2cd8bbc9fd3231c39b8fda9fcf1d940664fe58c0a3f8e46486469fc313dc2e74fdf82de0c420a4c71702913f7627b86ae9fb70efc7ecc37d1c953f5e1978ee69fab048c2b14fd38fe2159a5c7c1fb171d3f4602084789f9f1f4c3f04f2b808211ec795847c9f9b0df41b04dad806a00bc6d689229f9719743774fc994de3aa27e3c03100660c5a7e2c65d0c093a961688ea4844b089430b4fc3808611ea7e0c24b0c851c9e39388be9f7f3ed46e74fbb8cb22282771c2d71dc512161df8fb8829312140a48fbb13912c4e1028b129f77254c46e8fbb137a166c7df88c1117e231459587f119f21b5c36d85630abe09ec252838d06b2015c3da881b0822121c26085ce9f7f30cc4de4fbd864626727ddc3cf166622b456e8b6f1f113ee61c18fa583460ff27c7c955001a00440078858923b291c32987208e4f2cac599448582921c9c48e89b3063a26cc1c48cf5115a1f4416883b914320d8409181291f1e27fc45b8cf90fd622cc3e487bd188e3c5c17781c91f4a12140818310890b) (ReplayFast.packedGroup 6 0x1af44528cf91146203444e8aeb1ee617442ce877090071adc298833911ae0b3c18d82e1004e009435e889d1146226c45288a715d6203452b8cf90e6e0c44187840101ca066c08a834d11ce087c7b9877191a2232c00d80f50eda1dc43908741100613cc78e842d1ee2010c38f84750416133c22f47759a02017c0d2831b0016002400390ad076e1dd438888910cea436a8b9c6bb114a33e4451886d11a2232c00d83ef059239a47ba871b0baa45c62678610a1b71aec47384f9220d42b619c88d7059e0c6c01380250016002400390ad0622039408b855311221af4453873722dd42b60058009000e1f243e787e3114e0fec872800b0012001c2a990db069242b28b7c31b07fa066c1fd85310672235c16782e1004e00940058009000e039408b81150aa615441a6889111ce23ac10f86bd1ee6227444d80f516aa295c3b682ed061e1e3c13881ad1eee076a680c05f034a0ce446b82e100c2002c004800711260ed48aa8d010aa61dcc4484d018672235c167831b004e00940058009000e436c08b80e522de3404448516f87260ce446b82cf0636002c0048007069220f418887c90fc63a1a87dc69121f54556030800b0012001c1db83b910760dc48aa8710a2db1f848b5cb2b177d45a63cc820ea2cf0af41f15165856e022a8b1c25f07b20de28b0c3930016018c01487e30fc21ef459582ed149a07543258f5311ed457e110839307f5457608b80ff1292063c387515b859e0c6c1e180f30621456646888cb00363e4e0e88f929eb30e447ac50499196006c18581ad20912d1635e8b4507f916ce2d9844f0a69455e0cb811697e70c6c1dc8bf2a2ab0adc045868d04c9454e29882cf0636002c004800701ca03fc0c48311031e0ee48a8c3731075453e2ca870aa29b009c01280070236047c0c180fea29718b43685049a0921c7a8a4c42b0e45451e1e28ae498b30ed41b94773978e2efa19cc0070012002c3b988910672229467c81a30bae13e44734773859e0c6c0058009000e1dcc449914318b222528a1c393018e44e262ccc5907860f04003800900161dcc449839303460c6c27f88ef11ce450c42790f8a28b167c7cd514381da0b3c46888cb00361ef43e48bb701760bb41899049035a1c7c7d58a47089e398a62cc0070012002c3b988930726068c167831b1bfe0ff444a87e309fe1f2453e88ee8ee70b3c18d805f00160024031800718b2006427f88eb0eea1dcc48587131bfe0dec8a0c6ed227f141c2c64773800e002c0048c590032239c3ba84ff11d6031c0d182cf06361dcc6ff80e901ce0e3c1c884f90bae0b3c18d88d11196006c427884b10ae361c3de87c915ba1cdc178830f156e10040d682c51efd1dd602f800b0012001c1db83b9078a20ec48587130e1a1c3c2dc85bf0b82397c04582b706f11dce003800b0012316400c84ff11d6031c0d182cf0636017c03181090eea1dcc5aa8a5705de0c441bd837d076e0f1441d890b06e61c4c376870f0ada163262cc1a30016002400380ed227e225428088370b2e316289fc0ed03460c6c06381090eea2bac5f5513d871e41621c3c0c7070d44ee36786cb0c5e0d2a89cc2ef0f7a44de4598bbea26b031c5784c9f80be018c64f90428217042c3e28312a267085c31343d787ae0c440be86faa263195c36b512f814604aa1ccc399200d44b61eb80e9062144ae35e912998a614ea893c59b0df6158c1db812106e51f6639587d8a24b112c52451238bb231ca890c8f7157223ea88fc62511f544765f48846a23703cc29c51198bbe2a1a82ac0c720a9445e6328300a22b2be444d4b35966a1aea889c3b70b2a1c427aec3bd1eb90546200815107f544461628e1d0d5d443e2538514a21b442c1fe814f0a2d442e0a98516a21313e443c5107914a33e44518d410d5e0fbc2eb51058016002400385d9110e1a1c47d51038cfa169437b51018336174287fc2c51c3a1aa281fc5b3207d43f62cb8c96a1f71a4c04550f989f2175a87bcbc70db143d6390817d148d43ce0eb838f05d943c61ea8e1d0df143be12f8642a1db068c42a50eb878a0c3a874cb2b0dae439e575881d0bce14520cfc19f0bad439635e8890a1c7075461acc350d75429685190a50349438607281970229437e0d183fd0fc62d1c63750dd956a1f9a86dc05f004e009408f811b01ee069286cc5db0bba1c7286bc24504920ab41664af183aa10c457882f0a1ab154c869c3490d9d43463d290cf859608aa866c2cb2197081411550c98bb6177452d50c787260bba862cd411849430e49a82eea18322cc36c4c3f818e30fc62650bf83aa0b2c83887e307f542f62d58bbca177047c08d8183034942e65b38c96a16f10c40ea8a68a16b1a1c38648ff81161a3c47f50b388ce189a858c64d09f21b5c45b8cf91a1130866108c96a15f10cc2158a5aa15b0b2c41e50ab95f222b2854c1970ba1429e7fb83fca14b061438750a18e261b3c0138025000e42842a98949022a428e0c381a4a143367438782bd07ba063c0c281148cb319641ca86dea13f198432f806aa13b08142ef831301e21c8a84dc0d905f942661bd8300a12f14ec5efcbdf0c292e865d0847aa12b081407684530082301441a88390f4a1df43e78231021a0fbc18a509388ae1164524509187520eac0354aa38dd61ba41d483ab15451cc637586e90c02059c398508f8772)) (q (ReplayFast.packedGroup 6 0xc4c29c853b0b2e3eac2cf87810eae04bc40080ab0a2a101c525845c8157030c05547758a9623bc0058009000e224418d86bd1136295c8ad8bb506720b3c46888cb11ce1d041e08775193e000407883130a7214ec2cf845322d21d5a64fc6bd114a33e4451880d113a2d5446888cb21421cf464f8a46a143144c3b190f903420fa406682ee8eeb001c00580090e820f042a588ef11220c6c35e889b14ae456c4528cf9176a0ce446b82e111a2232c0138025043e0d343ba8fab148e113c8a290e10a791dd6170821f069a001c00580090e820edc289854b11de224418d86bd114a33e43b190a10eea3ebc7c550a1800e002c004854b11de224418d86bd11362ed429c8faf8b2e140441b47758a9623bc18d86bd113a2d54003800b00121dc441d833911ae0b3c02f8027004a03940788115019a06940c082ef06f60dca3a0c00b0012001c448831b0d7a229c39b889b14ae0ce446b82cf05c2017c0138025062203943ba8741043e0d3408a8f17832e06940c28d77830245023bac39103422d123a0c54b11de0b3c18d86bd1136295c18880f1061e144c8ad88a519f22ed446888cb0016002400d80070e820e3c28088370b2e3c7429a87210e96113c2258a47040e1c8a3a0c54b11de0b3c18d86bd1136295c18880f122b6229c39b88a3101a22745aa833911a2232c177874107f51dc62a588ef0672235c167831b11a2232c0058009000e0ee41be8771112a1dd42aa889111ce1af45a2889d1146226c45381a103362d544068a570e6e311c1778e6f06220fec05082210e83381c06687610ece1d4c3a08c9f80863eba3bac007001600243b8889511c61dd444848e38a960ce446b805f004e00940038c9f0e2642948ae47718772152c19c88d7059e0c6c01380250016002400385130ee245343ba8903069220f447188931aee4584072915717e5238e0058009000e0ce446b854b0ee245343ba8903069220f4170806100be0d4c1d6837d07720c6c38986eb0c960b2c45e90bf22411dd6170806100be0d4c1d6837d0772152c477833911ae0c6c01380250d7a2d1444d819714ae454c08b477180be0d4c1be833911ae0b3c18d800b0012001c3b88bd11206239c3ba87c715d62cac5aa8f59188e0bbc0618cf5112642841a4883d0a2a10b421191588eeb0ce446b854b11de1dc45e8890311ce0df41dc8353059e0c6c02f802b0016002400380291cde0c440fd80f10eea224c85086c9069220f410288fb0c0623dc64591050c411dd61be88d11196006c67a88b3115a22e46c387bd0f6a1f4439b910d0a2a311c0dc835f085a108c1368a5a8ee30ee42a588ef0636002c0048007113a228c44d8aeb16562d544068a5722b639bc3b888e70eea33d4449477586360df462381ad059e0bbc0618f590a9623bc02f83530672235c46888cb0016002400d800721420d2441e8f170402088c7d78f7e8ee3152c28985568a970ce446b831b0016002400390db0aa6224435e88a70e6e152c47183b906fa2fcc0cb90ac8a97002c00480070672235c86d85531122152c27f88eb06361af444e8aeb11ce0214170806100be00ac03180290eea062c0c68181027a163428a843111ee1dc41e2890b0e1e45441da916f8dc618128a8c06100120dc41328fcb0e311dc60058009000e0ce446b90db0aa622442a580f709fe23ac18d8f7305c2009c0128115069a087c16786bd113a2d547ac88a70e6e229467c889b14ae228c4068aeb11ce05ac29883110ee20c3a3bac54b09fe23ac86d915107b61dd44854771a2de0e3c3b851518a960214030800906f20dcc132837b22e60f148a8890aa2e70ce446b831b059e002c004800721b6154c44886bd114e1cdc44d8a5722820c440cb916ea2a30ce446b854b01ee13fc475831b059e002c004800721b6154c44886bd113a2d5417780c305da3d6445387371136295c451886d1a82239c0b585c10e22065433a8687032e211c27c9141080637ac785911122e5436e19c88d70a9603dc042831b05c2018402f802b004e00940058009000e00a408b8197214606140c0854d0892436c485870f0e2219d48a88bf310760de48aa82650c7a228c343860510da211c5bb88f6a2a3152c19c88d701ee00940138117030a017c85190db12161c3c003800b0012060418d82e10fc61f845a38b2b22aa238c67a915111254556030805f001600240038373076a454638990e4a2830c6c0058009000e0ff45f9837b22a1436e19c88d70a9603dc27f88eb000e002c0048025004e045c2838837032e05ac167831b1196006c1e2859b177a230445f88c70f7a1f243da87f10e6e3d64188830f0372157c2b18bf30822029c769812a8a97002c00480070a9613fc44a4775878a0ce418d87748a97152c48583c506720c6c3ba80070012002c2a5890b078a017c0d2833911ae0b3c18d8027004a045c07283110f92230437d859b22e91dd629888d7059e2344465800b0012001c2a988910d7a3dcc44d8add14ae386c37c8ab71d51152e19c88d700be06942a587749a030dcc401c7130769152e01380250a82152c08b47759a0213fc02f81a500c61dd41bd91551006240c389914090070e441c7833911ae13fc4758531059e0c6c1708027004a002c00480070d6e200c35e83f51136295c188830f01ca04541a688e7043e436c8bac507106d3ff67fe8042a1b7) (ReplayFast.packedGroup 6 0xb5c41d854b0156224a2e3c01b11be009c01483008a97009c014833987460c02055c0070016002402f801b11be009c0148339116622e45a387370d7a240c17f8301068a0d1c1bd80aa8673006c46f80270052445a097c42b0a2900ae00d88df004e002c0048007005200ac1dc883b06020e8c4498c650036237c003800b0012009c014830106f60bfc02f88b311722d1c39b86bd12060d141a380ab907a3c4442a402b8056017e00d88df0632171a015c01b11be009c0058009000e00a401587c90f9e1f8c45386bd00bd00ae0058009000e00ac3f18b4721ca00ac00d88df004e002c004800700520bfc1a3885511ce1f9c031ccf91a15018659487e080bf240c17f8301068e0dec7d2885480570c44072801b11be009c012800b0012001c014830106f60ff40cb811721d9006e030890b078a006c015805f118e1cdc78b405f8a9623bc0308bc1121500ae2a588ef00c202ac485401b8a9623bc030890b0b420f1419c88d7059e0c6c46888cb004e009400d802b025e2f44481855511d6239c02f87c70f9a1f245758b550fda33e43f188c1221a14e42d98f1d193e1bfc07280f30e420454523819710c1017e167833911ae00ac030890b00c60f1418d805f004e009418880e5022a065c0d281810c4a231c39b91408c4b017c01580270672235c01282cf0a9623bc18d806112160f1418880e5022a06940c0819701e20c3c8ad88e700c6168446888cb0016002400d800716361bfc41d8e1d06e645041bd87e30f7a2edc17685b30a6a06b4892412f80c6018448583c50672235c167831b00be009c012889b114e295c39b831101ca04540cb8d77034900ae2a588ef00c2242c18d800b0012001c01588910d7a365444d402b825e152c4778061121616841e2833911ae0b3c18d802b0016002400380290aaa0d2436488eb11ce20f4312830f040a23ec30188f70862188433a8c890dfd18963e687c90fda23045f485350dfe23ec22486750c4904be2a588ef00c2242c1e282cf063607ec18780ab8f92022e4608bc080c7018448583c50672235c167831b004e00940058009000e02ac042818f030a045403181fb042e0c3c1a487cf1c622242031c0ab030a0ce446b8025004e063c08b811502d6021c2a588ef00c2242c1e285a1059e0c6c46888cb0016002400d800711ce022c2aa834911d620f403186750dfe230446287bd0f922edc67c8f151eb20c3c2d98f1d04021d22055c54b00c20ce446b805f004e009400381a501fe0f8c8b38117022a022415c806380c6239a045c8e700c2242c1e2854b0115018e030890b078a152c19c88d70016119c03188db0692022e3a0855680c7018448583c50a9623bc170800b0012001c10f834d0d9218944238453201101862a588ef0672235c1708027004a002c00480070ee220ec055812f00c61f2c3e68d410fda1dd403083d907b6022c07f8117022a0d2436386c911ce20f410b88030e1616542708be9223d200e33a8f308eeb02ac19c88d70aaa238a030c77505c2001c00580090ee220ec055812f0672235c01380251006045c030811490071dd403187cf114e001c00580090ee220ec2a5831b05c225240c491550e1d0186030805f0d8e1c343878803031a31623bac0630f9a1fb41708007001600243b8883b015604bc2a588ef0672235c013802501fe045c08a86c711ce1c3438790fb0b2a4472031c2e1000e002c0048771107602ac097854b11de0ce446b82cf0636009c012915b0eea045c08a85550d8e1b241a488eb11ce20f4680806311260e4c47f870d0e1e0dcc1b884e5031a459247fc2cf11a2232c015801b0052322a031c05f00c623fc37683b707b20f6c2c6830f011616ec102870b0d2223ea680c2e1000e002c0048771107602ac09780270672235c0128775022a045c1a4883d11ce155447586c90d8e152c477915b059e0c6c46888cb00c2017c015801b00520dec1da88ff19170edc1ec83db06220c3c04580f1040212fc523860311ee2fbc64548ff8e1a1c3c27288ff1007018402f800900c602142de818d0b1a0de4374863d04c91dd605580070a9623bc170806100be03fc4a4818f22a6200c387412f80c2017c0d281850302340485240ab800e002c004854b11de0ce446b831b004e009444886bd114a33e43ba80ab112a04bc08b81971f5e1742097c775000e002c00480ab112a410c448854b11de0c6c35e889b14ae229c39b8f17076e0b84030805f1292454c1da86e50e1d02ae003800b00121dc4448854b11de0c6c35e889b14ae229c39b87751e2e42845da889d16aa2bac16788d11196006c7ac812f062614e429d80ab1f56145c0618515209210b489e82ec825f152c4778007001600243b8883b11220c6c35e889b14ae229c39b87751e2e42844528cf90672235c013802501ca03c41858117025e42a278bc33911ae0b3c18d805f004e009418880e51e2e045a850c33911ae0b3c18d8027004a0f04703904b080203948ab4f15871e3c523bac54b0eea155a605c4551816083a64fc38f05da20de13883fa8ea31d441c78250825f0edc35e88a310da227457588d1119601840058009000e16542cb85331f5620dc28a812f11f61c4487d86930d0e04f41328378825f232c00d86150bc2102c38f40ab86360b3c2a588ef0d7a22745aa8f591136295c8ad88a7176a2bac46888cb0036))) (q (q (ReplayFast.packedGroup 6 0x463c4118514a31f168456e8bb50dfe2fa429a867512e21124316861e9673257427c84ff12ca2ce44a685550692463a59cc5a1078a068c59c91eb909617528f4c0b905de03644aa4c4b8726312a8f3c2a5148d479603e805d0a0214142818499152e208221cc43d0871478e0bd8538a3c333ac41851df872e1b6a8eec42d0a2902b604c809700b2047c08e80ad01c1476e1938314a3b3243404688cf21db0b1487651d78caa0b2435451d583f644728e9c5ff0c0a08ec31b51d18c521b328e7c3e303860de271ac67f1c6947361ca865519d12d5e2698b5696772ed456e8b3aa39707a41804b4180820cec5a051c9918222fc6c391839656460c28a4ba988422ea28e3c1c7045d47161c186d8a387142c06f8300898b131426986a6a38319fc52351bf84c619228dec2cb197732ec1fd51bb8596100a8dccc43216946de03d807900fa18b487d861f188607ec2248e131f1d46d6313861f047218e28d9c41f0932143c4104c15874630521fbc3f7184946c62188a8aa35f297c4ae4fa5867e3e928d6c27507f546ae32586a10dde0dec1fd4a8b8d722a2c2f951a98afe147a8d3c13f06ed46965e48516a3471ae44bc51a19aa625e2831c64d20c5467e374897ca33b068c682507789f210c435390770bdd466e2189062a33329fc8cbc8b51499465640e87c714f9464e75888d0a32302d407f518f8132025c03c917ea31b1414410518b87aa19fc37f475b87aa19fc16182010eb5462652383950e41461e233861ea30b10842ff518388422ea436b51818b42329a8bfc11d023e02b407f517d87460dc27e7c73707f5241e1dc82d7120e3f3c1af517b84c2191a8b4c2ff05f6058c8b4517985f645de1cf83a100d545ce17f82fb0c02180c0b184b922d30a3c035487d8e5a21f28b2c68f0e2145863168ae8a2bb12ec0b3806aa2b305540a144cd8fe2157c2b186fb099a05dc051814b054e1d343ab8a470f0a1c8c5f7812b05ba20728aac3a50dd5454e52983ab0dd945461098620a29b195c60f51459b66276a8a0c023004217d289ec00b05b21c8a2f4c5e920d92e6e1e78a51061e19d45cd512581a6036c0a1512381923e2c5cc8516a24325340078011001a215288fc2cf22454476167831b061d445e27b8d00a2133fec1878311040a03b44c95105933a270474589b49ff728147fd89ce804f07ec317896d0c5a25c44ae910500b60174317866f0ce618b403d807d1b3a087400b81c3004e1922882c64b0bb219d44338612a1f7026c04b82430d9208fa876c2c90e914396203853498cf01ec03c807d0a0214d42cb8968954701ec03c807d0a0225a42cb8c66800f001c5515091800e4242823c007208d2cc60038b30a13f001c84f4e25800e3892832c00720c91cc600387309f07001c7c14f55800e3d5244fc007113d39ae0038e6a8103001c0404b7d800e2df203fc00700fd00e600380388107001c041403b800e00ea01ec007007924c600389309b8b001c6e24dd7800e375a6dec0071b79299e0038a6694d7001c535406b800e01aa531c00714c5294e0038a5294cb001c53250df8972110a86dc5ab0ded43162578498a15b0a1c16650a9867e437a852c159028142862cd8590a09b2f0c448504984fe098a7dbc0071f6d410e0ad8142961b0c841678b0ca01313148264faf8d0e189a6d2cda51122192c8048fae95c70f145715009800e3694448865d10822084529864b000e0c9c35d88a70e6e22943bd889d15d62d3c33a83ab028e00ec01e802d103e1f743138847153e19e40e383010172035406d8855112a068c601867b021203a428e4fb78cea19dc49888469f5f0c9c88490809b4b001c4108a53075619743328da50e261bb478bc1651c630bf4180834503e93696003803b1042294c1d586650cba192c03f8081006e223c1f182cd078a369417e82fb02ae07d459b8247107618b442388791b9319dc27c8dc89b4b0d1c1a28855107a0b2c8028879218a1f926cac1b5041d35de2da83c90dfd34062d085ce991710cc2158a5898b314ec2678538980f2a7c45081cb14b52ca628c81d5165210ac17882f50d660b5488585f10e4609ec3a54b29839e0b4c1784af781da0422578c0c711cd2aa67db8aa892171a2c87748e788622bdc4734903871e075c17a48ff88a623ee2cb853481d703ac2d6853891ef0b1c0e9822a91df350462048eb86fa0b446d248e783aa2bc43598aa091c710942ed85f291bf0afc1fd48db8b5614e246bc37b1c9523462d586fa9197165c29c486189ca19023bac68d0b761c422e3c17102e61bea2a5ccdb0d5d017e16583931bb900ae1fd86d900532cac3f040278aea126200dc2a3003500960db81ad05d9006e14b83fa80170b6c40e40098846296a003c00b0012001c01588910a96017c00d88df004e00940148a3b1136229c52b87370b8e0dec1fd83fd057e0b2c0cb81a311b6235c1a18115047e03940fd83148a97006c46f80270052426400580070012006c46f83b91076152c449802b0e5e22423b8c5d70d4a100a015c02b00be006c46f802700160024003802905fe0c041a283470d8e0dec41e885505961dc41db83c51216068c38784030b2a1fa23b8c00b0012001c00d88df004e00a417f834710aa0c041bd805f11ce068c27c83fd0e8333fc3f3462580c20ff2055c7c9176e301a015c0070012002c00d88df0056) (ReplayFast.packedGroup 6 0x35ac3a982050e76011411848f79ab60b2c453873711461e9436a808d119e0f0410083fb02a223dc3ecc7d90739219e18c89790d7222745aa82e1059e0d3410f886712c23d6414cc95d1146203444e8aeb169e02ec04688cf086213e423e82991ffe010a433c2e1069a087c167831912f21ae444d8a57114620346a0889d16aa02ec4a6890d011a219c1bd8b0d23d236344ba855112ca25748ad84f92222313c2f6847308fa113c6ea80429b1b026404b8079182e045a627c8a31a82257427c86a70cea4792433c05b10ce2ce44c08d5b00ba179440586ef0cde313c38291e4989f14046274d5b8e32219a698cb4717a132fe05c8302996b0984321486792f2219c6a9897c98570364180486790ce257260bc50509fe03fa607caeb0a292f3e00980e096c307ec6da4a5f877230aa433c9790bca202c27c86e90c96219c4a8833d20fe363a433c5e5101625e4376805b00ba1ba4337864b09f201ec03c805900fa219c4b08a5f1f1e0c8435d88a31a821a9c33a91e50759297e4338961167226042f2880b0dd2192c05d894d0132025c1a180d9023e04542a880e512ca305c0e386b9186e226c2ec8bb50a7225c4681914e90cf2f3c59c89810bca202c374864b10ce255402d805d0cde1bb403d807914be17648dc897090cf10c427c83210d7622744518b4f15d6203423e8299886202ec48688cf14be3d146b085dd0bb6037602180c31c1102ee43385e51016303c06e88650e6e1bb41bd832503460ff405d83a3197d02ee6078b391302037443287370346179440586ed064a0dec1fe83b70e1e165420182990f8601ec03c807d1f1e32f406e88650f8602ec42d8bb516c225c4486808d119e073c16783c305de031c4b084ff12ca424c7314c0f81ba29fc4518b391302219c38991a290cf037453f88b5242a25f23b8c3b91f7103765b089710ee225f43268b3f0bb217bc4338719181e25942b481c7020201ec03c807d1ab63e3c65a895101ba07ec6984d5b8202026c04b8d5b12a20d1411f82ff03f602c46c686151b7a21bc3f6920a9ab70cec84a895c981f2d844b885d909fe25848cd895c90cf1dc44be91a116c225c42ec877112fa19342f78b3f038e040403d807900fa15a44338f8f196a075c0e7895101ba07ec6ad86cf181e25744b2914d084a114c30a886916562d54486808d119e0cc41c980bb0736296a433cb6112e217643b8897d0c9a17bc59f81c70346219c4a8820520b22572551c6350d99219e59c89810bb2026c04b8345047e1b3c0fd8c0f12ba259427c84530c2a21bc4338cf9241d1dc659c89810bca202c3b889790e261ba4551864b16c225c42ec81011672260403d807900fa3e3c65a8a9f0bde25440e380271ab603762f2805900ba43ec4ae843112c2110c28280dc9ab72d844b885d903f608e43658c0f12ca34c60768d8d212d009e04d80970d9a009c11f4aa383462ce44c085e510161c4c37486ed064a0dec325807b00f20e8c4ac8c4307721c341fe86751ab61f923b8c33f0ee22a8c69847718d72229c39b88a519f2179440591af0c961bbc1bd81a30ee146be5b089710bb246bc4b04b6196c2257290ac64d0dad46de28585091041368600b8216998b0b3c1894b61998a179459c898100b601745b0897920b225443168da10ce646dc4ba52138862418a8dbc07d00ba1a1c320861f0836119c28384989b432d844bc8cc520b2254431685e51b422ce44c0805b00ba1c4c37686cb0d9a1ba43378687216a1c2c310861f0b2a151411a91b712c941660d184f9011a233c19d8041059647fc11887a70f4a1e8c3bd8ab50fca220c0878f4d08f6233480286b10d5e054c217827b054e4162908cf650c852d8627c8b60a41f30f42ea520d921a023446780e901ce2922905c4ff18ce2592904c5dd035a17c26b5c90d011a21f2662c95d09f233146b5487d90fa1a12662c95d09f207ec9048627089218841928d75168e11ec35d8041198a25e2904cb391a062602903c6830df20a8c8fc520586f61cba901c0b101bd110e297850308852c5658a83129c730b3c71c4c8f991e1bfa900ccd30df147fe020833b03460b2c27c85d5109e21443d18d751a8208cc7a685ed184947f613a827b080512a625485d69f3716947cd51f98bb2184a8fbc1f9038935be0df81f49adb19443a34cfb878a17641028d6f0c252ce66b68b3912a20b2c8fb87e51a8233ec35751f7967225441658d6d0bca47e44058323078a0fec1bd86ef0c9647da6b6d1f9167225441918d6d118e1cdc4618d410bca202c1e282cb235647ee612895c9adb01ec03c807d1fd635b44b451f992fa193403c807b00fa25f48f8896914da35b65e08d6ca3ef390462051f5864633660ea82cf07263364526486b840a21aa8f9c50f0a1a20828f8ca6d1fd5463e4598a4ca25b106c2344b39967225e419386bb11362b748968961178234c2896c97912ba1aec7be889c96731bcc04d8099012e01ec02d807d0ad22ce44b0918f225a25341a48553023e02b41f58ae90e2a18b44ae89710d3a19dc2ec90770c9625d432186ef05f20e8c7b2823ea25b463c03d807900fa44b48f7c59b23db141c4b4512d864a068c10f83c5011a233c5de88c1118a231c42f87c919f21cdc7c585d507fa100427b84f104e61a948ec874b225a1e4444c408b976e022a8c7cb3912c225941e2895d0862)) (q (ReplayFast.packedGroup 6 0x233c522837b1a060bfc1a3894d0346233428b85150bae17441fe82c1058e031425387212011340e5418960948b016417d8301068e480a405c223004e25b418c8a450dbe0dec17d81ef101529164598b472346026c405c32312a1088e03d807900fa3e3c18d8a45163a33344bc807d00f601e47c7822712c21ef45db822317d6145c28a894d01721084681807d00f601e47c7850f1016009c4b68099012e01e407f8393059e045c17686c91df1340e4b2802712da026404b807b00f201f44b488cb01ca045408b83490d92144478d422380fa01ec03c8f8f044e25845f587c90f7a1e8c666897900fa01ec03c8f8f044e009c4b68099012e25342a982cf015a0d244a8839305da0bbc0e380b9022e03941898d71040a088c4c0897118c6340c7794d6ba3ba108c7ca4cd98712430a64dc3831e45319e7c48602901701640708099012e01e44054bf9863e326a405c0ad10160452113cbed12f2089c27f896519b225c44ae845300fa01ec03c809b1f1e319c8b5883097c318bc5f0409b804e25b4317809b012e2fe26adc0d91a270d0c17f4cff8b2e157a66cc22700fa140c28284ff17da20842338a9512f12fe60f78bf899530e2436c4c5d88ce2a525f0c55516730d243684b0f878a4472113c22712f225441958ccc92ab2c347c74547837e085a17cc1fb161d0b0e6d084668533081416784f900821e8c3e48d75046208bc1898f4d08f60b0c0e4840708a24832113c95d12a2089c4a684f90346363c67f8888844f01ec03c807d18ba15547c78a4d07260cbc45987bd1b1a0b3c8f440bb91022cac526402780f601e403e8b39130202ec4a6829912aa009c389897d0a8e31747c78be11166089c5f088b51a8222cc42f82990a8e2ce44c080270e2625f417c85e500b6017433989550176253404d809700f60d24368862d12ba25c427c8a9f0d4e071c4ba8675047e47949084be180fa01ec03c80bb129a0a642a38c5d1f1e2ce44c080270e2625f44aa8a4c8a8f2ce44c08299004e1c4c4be82f912aa02ec4a689610a8e0d1c3688be112a218b44ae8971189f17648cd4be185322ce44c080270e2625f44aa8d81059625548fd45479672260414c80270e2625f417c89550176253403d807900fa151c7c74227a0f22542013c07d00f601e41138f8f004e25f44aa82990176253417c8be10d9e363418c82cf017230561c990c297c3009c4be829905f201f403d8079044e3e3c4aa80bb129a151e0568319069233644a842f9853202ec4a6855512c236144ae422792aa0a6405d894d18ba0c144b0895d1b7210c44b88c0f0a2a18b440488811052254453f8c2509f23d9c113847c804f0a6459c89810ad21bb41bd89550176253403d807900fa009c7c782f91892151c28084ff0d9e171418c83490e1e25441db90be85f301f403d8079004e3e3c14c8b39130215a4376837b12aa2f844a881d505f20c6483887e3110646f217cc2990176253404c809700f20be25f0c2990176253404c809700f20d2417cc6cf022a154c8c840278532255405d894d068e31744b0895d0862009c17f81c717c23d9a013c2990176253459c898112ba13e462e8961086215a41a386e90dda255405c82f90a32009c41489511a82363a4aac2990ad2192c4aa864d233d255614c8b3913021c4c326897c92070e0c8e2886780523c8a405c55301fd151e2918c4885330a646ad85e500b6202c43383b7077225642a38955074645f417d88f7838207d22a3cb391302219c1dc8959076e202c4a882cb12f20c9c14c86b911461e9444e8b550176253404c809700f20b3c0ea822b161a0bc44ba81fb040a0dec05c8971022a047c34386271952151c07f4867901625444bc832705321ae444d8a57113a2d5405d894d0132025c03d807900fa219c7c782cf03aa0c4468982f090cf25e419386b9114e1cdc405895105960fec1bd8299113a2bac05d894d05fa02e406c851712c1202e6ad8979064e0a6435c889b14ae22745a788f712b2219c0fd880b061e447460a8955038e0e8c17d480b91ee256414c8d5b076e202c4aa83a3189e0bea405cd5b07860f0443381fb12f20c9c14c86b91136295c4518d41113a2d542f2880b017625344868099012e023446782cf0626039408a80b912060bbc1bd839107ce39a470c486791ee256414c89790d7222745a785e50136025c03d807900fa08fc0e38c1510ce0edc6278f8f112e380c5864c4f8532356c03c80590746078459b82fd015e47cc0a14c159ab6179440586b3059e17c460a895490cf025c04d8299047e071c4bc83270d72226c52b889d16aa2bac05d894d01320c44072811501720bc443348f792f20c9c14c86b91136295c44e8b5515d602ec4a6809b0132025c1dc82d7061e0c440fd80e5047e04540e380b917e2219e4aa80d912c235844ae429992f2356c35c88a70e6e226c52b889d16aa179440580bb129a026c04b807b00f201f418c886712b20b5c1dc830f062207ec47b895106863e3c5f8837d17e6071c0e782ef0036068412180a1053202ec2f280cd0ec218c43ca8607041d23de18c88a70e6e228c6a0890d011a233c79182cb04020dec1bf838117f61bbc7348d9090cf0d4c18c89791672356c35c88a70e6e228c3d28d410bca202c05d894d121a0234433895506860e8c4a886ef0596192c35886a9184a131c27b8bfb11ee) (ReplayFast.packedGroup 6 0x230c67350bf8b4234aa84ac4db08361262849c0170926099283cc62d0c4141a63498710a0b304dc1bb435986b2158a3cac7950f194156102820b03b141461ca904f85920fea27ac4f5085e11ca824c7470e961d4c3c8889921fd411e3d58746a01315942af8179225d0a4612582909fff0f3c16b83169f2b2d0c5de4f898b7a3e3a7b2c19b1ea13d5690989b69e4f29445a191c49e4347145a18e509e2b2cac8e24ef9892e119a779c2d71c113abe16b89b49cd3165c2e74c198636306270cc5d90c9a382685586d69c07274c0ea899e9b4326d41c191049b3f063c1ee459380ca164a6c6c64d13a535fe4c289b50ee30c943b84d3d886234f26b9c9b9138235944db4d71804e00348234d578bb217ba5e6c1a3179a2faa616c0c7066230b23a8c31b059e176488f86b5103a34bc22c84570f8620c41dc83c1078614e43ab807701e22a1c39187b3039e1d441764d2f98e61ad422c84570f9e3462681c5bf0d1a1c2a679c2bd0d3132f618d82cf01da031c0d18a7d0f8a042264ec027001e004400688929917192c3208940990f071c59f4c638d1a281a624c2bb0a3f009c28f4b9b85ae2e6a5b2c21f16c930fe19a91348d2f13fc8e1431f859e0c7a34ac02702ae01aa2c7c69501121a5a2c5c58b00ce163a608c6b322792e0619790be96cb1bcc0a44ac98042322a522c3232129260601a909292fb00cc790497985a241524bac31b1ae125c619b90e2863f0c7c61f496d91f23c9a475c32f11d52596198914292c30cbc78a495d88223aba4acc035209d2556204906892a30acc7b2494d89b644b2486c1c12091233e05990509157009c007800d0022211a410c6870c85202e013800d0022003c4984569804e2d9228fc00f1ea90bde51b838514150b1e0f9860485331df4416409b970201ea04bc3cf1cdd009e013895c811b004c0f48dbc80fb0e4c03dc31b1979016e20c84ff0881016667c8c96804f009c4b6851f00b2026c02d91a90dd21c5c03d86290c0213fc04b407b8a3e01644c084f9011a10844b884ff12ca01e62d0845308e6017639c880680b725d402c8715004e25b4046851f087a026c03d807d00ba01e424c88ab190e1a7402d89790a422ae203cc5010a3d016e02c898109f21ae48838ae080b3023402e82f701360b1c4bc8299004e25b44ba84f9011a016c02c807d00ba10f42808505093220848bd83b300f1147e046805d05ef106422042c7811a017428f80170882026c4ba82c712e213e4046842105ed01e600b807b00f201f402e84ff0a021494294896512d2126469786ef0602165c8bd897d1f1e3f6c4ac451f811a017420c918d08810bde27f896508a62b2435c42c7811a01f402e8687147e1904220850109310a662b48c10844b2d9c6804223838e2c32056c5430d950266020833b0465025e03e85050a06119c41081bf0c450236046802712da026c2ff408d804e25b40468965015a25e4314897108a6025c04d860503d2026429a882f013301ec03c807d0b2e0bda04bc0ad12f202344b2802712da088c013896d0c5e2544314897108a617e44648097154a25d432186751afd025e013896d0c5225c4229862f12a201f403d80790bf2016c0f98013119213e404c809700b2201c23d8041129a089443787ed0a6a14ec2cb80e512d2140407081150d92045a112c45309f2201c23d887f12ea190c33a82250d5d02b60468965004e25b405682990bf225d4163918113010b1e03e805d0d0e190c32081c123650a66013822312d9026e04d8974815b009c4b680ad044725d4302809b804e25b4325865d013502b635b8637004e25b40f78cf3011a25944b8845309f2009c4b686b70c6e07bc35c88a3101a11ec4ba85f9038e01f403d80791f1e1ae44528cf9113a2d5435b8b0d059e0dec17880ad072625f2056c02712da3f2c28f857f0bae02b4083894c811b009c4b6805b09f202344bc862f12a2088c44182990596363c357864b0cea29ac30289750382190a14cc95109f2009c4b68d8f0c9618140f491b6844702344bc802712da18bc4a88323011a25e4013896d0c5e18a427f8223191a1f243d18d8709fe2584013896d0c5e254414c894d0082318a14cc02712da18bc4a8862912e2081404c8097068e154c08f811d0172039418986b30c2a14642378c6284471f244b889510132025c03d807900fa3e3c18e82cf040a0a64189894d01ca154c6248116811b2ec4046409b813625f2046c6b709f214c46ab82230c960b1c4c087170dd225f4329865501190b1e111864b0a62355c013896d00f601e403e82c70dde18141bd81c7236e07a44aa42c789f2088c441884f0d6e25f438c8653192e01ec03c807d0b2a1c2c33a86af23da16642ce85d703424762113c37b1619023603d807900fa47bc4609103109e243404688cf1ae6175437b87210b8e4702111c88309f2026c353897d004e25b433a89750cba190c30281c1236d02b6013896d0bfe181411d85570159026e40586d711662d1c64e802712da088c113880b0dae22cc6c388b719f222e439b809b03d20b1c8db8964858f009c4b68223044e258440586d71166361c5db88b719f222e439b809b03d201ec03c807d0a2e02e416382fd068e253407688cb05ef47cc4b442c7804e25b40f48099012e01ec03c807d05ee47cc4b48597119631346cf409b813625444b0890d011a))))) (q (q (q (ReplayFast.packedGroup 6 0x230c4638d410e6e1d6c3578f4797f63d4276bc65f0c5239ec31090950386192274bc2cb2009353e0f082fa9a63188476b862297b3192c6134b6183d2181256fc89d11362cac56e83d115be2d8433e85af0ded2d861e98a89a0162a2256fc89b15ba0f4444e8b2b20161bec55b85b115131d4c80947f98d1e281a083c4ff0ff2041c5058bd91a9e273a3fcc4ff0a0a140c00c8333067a26ec4d281e115bd099e12e800e820f1fe427f8bd9139e14142818019020e283413389bb05a20ccc1be920f1ede092c0e2426789fe2f644e78107141a0efc3fc850114022b7c72241078ff213fc0838a0317b2273c2828503151226ec1338adf89fe3d1a133c4ff0a0614145ec89cf020e280c3fc8a8913761aec44e889b0fa6295c5b084ff139e141428180190a02071456f837b1cbe0c0429386ef0506294c1338089010a396c15a85c50e212b7e27f85050a0600640e2824b07720b5c1af4a8980320b44199837d1d2e07141258d310d761f5444e835f103a0edc2ec8a05140e47042338fae8ff313fc5ec89cf038e1fe44dd887b86662a245f847f989fe1414281801903c226940f28dc5038e041c5018bd9139e14045008963125623b4289833d15be1aec16581c7113a228c4538b4f1a821e9439b8f490dde192c2f88c410d6217d454f85db0536131c27c84a70d0a10d43fc887a9e930dec7914adf867a0b2c1df86bb15be2274451889b114e16c42d78b4f1a822b7439b83d10df20fec0a8875323560dfc3a386b1094e17d274bc2d11e921aec4d2889d04223a5a8f7c1e507520c027a3c319067e0bfc06c898c820f13fc5ec89cf0a0a140c00c810703d226ec0f189a5066e071c0f38dc523de1bbc1bd8f46820f13fc08391ef242d48460e1921104cd485e37785250c0948460448e5b2165041e27f91ef020d3976349870c92b30ee44e7410789fe2f644e7920b137639741998065028e0dec16885011402141428180190356258c49588ed0a26181421089e1242207141258f6f141a13e4360889d114622945aa87d3101a33e4177835f06ca11f423983bb02521124083844d140a3ebc313869304cd041e38e871f0ec2256406681070ba93dbe1df8f6e9cbb13fc90589bb17b2273c28285030032397414081c524230ccc0fd86c11136295c1dc911ca41f0ccc0fd83bf241b1aec44d8a572239482e90583a907563972905c3011cbe149c59886eea3e70ddc0c581429cbf036c1804bd989fe2f645018a3b1136295c44e8b2b0a0a140c00c85011cbe47cc505920b241a192c36c837b241e484432f8a06a42301ac3388261038a0dc41bb81fb076e055c180911d1375483e032825506e20ddc1ed8142a41b140428284ff0a06006451d889d16562f645018e5f23e6282c9058605087e281c130864322f61a3424c520b83d22efc4dd51f389fe2f645018a3b113a2d542828503003247cc0e381e703d237144dd91ef0dde0dec03d51f3a3e6181421f852524071bbc8fdc3a7074a01aa8f9c4ff23df197450351ed8dda1ba41d38b309cbb01ac5988e5ca3d32a5c3218a65051e4796259867297b32f6472fca3b11362b7472f51c39fe61bea72fc4ff141a140450085050a0600647388b170dee0edc33a8e6b140d2f6627f8d531416470c51d88a310da141428180190a02397c3258a070c8645ec33a868d1d1a2f648fc870503f60dc48be81c506f6088c4dd4e5f89fe470c6a98a0b1476228c6a085010a0a47941b88379074e397c38886750d4e13e44f051e589fe470c6a98a0b1476229c39b889b14ae228c6a0889d0fe22d545a783270a0a140c00c8963125623b41db83db07b2003c25f91e506f60e9c1d183a507fa0fec03589bb05960b2424f82cf05de0c440a7816f2091479627f85050a0600641ed85e50a0228042c083770dde1bb409081431b9a1c1454b847f0ac947666cb8642a38713fc28285032386006265bc2fb196e0c028e1c261140d4706348871109c2189a8dec4530b56278a8d6c27b235920de13b8836a2bb0c8c16c81fd21d5009e013915ca2d3009c8b45179804e45e28b9c02722e5001e0138006a123009c8484b31804e2cc284fc027213d38960138e24a0cb009c8324731804e1cc27c1c0271f05227e013889e9cd7009c735400f804e003a006c0270019004601380109b8b009c6e24dd7804e375a533c02714cd2a660138a988093009c0244a93804e2a4a035c02700d5298e0138a6294a7009c5294a65804e29922c0c37706e2062c821457d804e16042be806aa373057c84d41f7851607da8dbc02721221bac8d9c28d06013eb601380111f5936ae01385bb0b7a36aa8d7c5950e1d46a638f872105a625828d1c02703de41ec30184b922d146865528a5718261acc189519f960623428bbc02722ed121624280292389466e0138a530c85464601383a7074a0dac0358a67092215ea7d8c02700223ec28c6cdd90d4d460627f850b01bd454e1ec8371056e1c42713c1931c4d219618e82050bb207542f9885b10ca295c3d487c3061e08ac1f382eca29f188c30f91438576085a562cac50a7544f6608874a991f19dc6478b709a4f16846935135804e00340088da484c7191c32082b704c53fe61648ff8a25f009c007800d002220ea896c3b9223f0c9c68c51118ec61db287dc2b504c5438e01385830b0a424471250c3804e454c3744ce790da) (q (ReplayFast.packedGroup 6 0x108428793310eea4d2c347934da64a4ac29a5cfad001e217444a534993ee27c45f489dea68f396c958534593b226bc8418a26a687352c4e65341a5a64b6c99c800ea46b48d40ec5115a22a1ae299fc2cb135124c64058e5912614cf6106933b81e226020a0c14104ce13942bd532b93ea4cac4fe53398c820adc32352698cee39444ea4f05801a49a2663ca231e0a331a934cc9d1156003c9348f849cdb1a3c736533783be071299ac0850d39094e34782530c8504ee09d807ea6671a4c1098626a6631084986532fa62e1be2996c1eb05f54cae82b89f6a653137c6d153278e321c32992c2670c854c8e12b8646968b068c196838307722d1294cd29906014c865058a2917d227b2757c2cf1d5d4c7e516931d8d72226c56e8a07262e2dba98dc4570a694c661df89daa62f0efc4eb531583aa271a989cdbb165d35168138d44a62314544fc530f801e221a986c9f910ba28b2985c2590c8d331e5118cc7146d4c2694f82590c86191c24a869ca60f1c5c7c1530594ce0e947c152cba5962832981c56b0c82139434e53019b42271a384c56b0e12190297fc9d919ea2712589c32b16254bf64ff89c9179a266a7e8c9f90a2a3f4441445758a1a15d2826cd87168e413297dccf513854be60b2816706014bde4e18cf513ad4bd64e780ed130d4bce15e870a8aeb14045ea8574a5e327344ff848113712c26584851496970cfc5a552ef93b6271c976c37d25b14bae1c48cf50faf1f5c1af52e79666274a96cc9db14523a2c4d852b38022003c95952bf8c4e49ea901c86314fe2bfc451904d8d7214544fd4cab9b761b6a2bac501257e064c96c92e7253e15d490183b725a61904272801119564132972c67715c115d696c92bf0e1215d432052bfa57e4b6496992e4a5d345dc18052e78a024afc96c920307624a7428792e525ce1904272801108894b9e15e8a3f01014b962bd836f0c8d4136006904ca5c720344288c96a5c3143c03f52dba5a64b6c22052df943e28d45199057144d4b761968990a5b701a4131504d911e165482652d9a4064b2296bc8910b22223a826d04d0df5486601292189fa320344f489ad144a281c7e88994a4970b4492552d58d36202a966d2cd13b54b4e257841708814b4616789c29ff73fec4d252cf93b227141688360a59b12044e352cb939e12044dd4fd188a63f425c8cb9111a94b2628692c78a1e221a962c50d0a1e4b0e44a885d11213f361688fcca58305244ee4abf957e238295fd2030a1a143c958807f07b94af66d184170105380e70189b4a5770c844e452b9882a119a955cdbb25554ade1a182fca26718b489952b58a1a143c04152b3801a221a94cc0af25314abe51686b9255e2272958c50d0a1e0202957cb2b145e4ab64a086d6a557250436c52a980ce01a41d952a7872626fa901c501240515162a28466a54b0ae412d81c4a5470f641ed800ea53725045175203a4064a6a950c6fb0df219dc940529f857a0ad4321529b802e111422085fb095e4a6c94ec193031615ea94dc00f0ad20ad40e2529982ae0502611ca0d1456308c4f74ba585a22e92901d203252f022404383dca52b26ac4ea8eeb13814a4e08d811d02ba0382948c9d513823f644c9528f8292275a946c5bb0af54a2e51a885d13fd4a2635c8a269a9f0d146a75287868a0bea432c2cf10c94a1651b85a114154a0e2d08a02a5031684502527f88a6281a93ec45313d149ee6d38a1ca407480c93a52798b42281a93bc5a1141149d6044808707c549c638b86e8a41b25944c852038112005c2dd9203241a49c42fd86290c5e086c28081c508820dbc257857aa40749d42459202a4eb15ec1b586eea4e3005c937520d8a0249c42dd871916d617ec00b83b7088218dc257917b0af60dbc1b581c503f608e417d89c3145a0c9c9065273859e0c3a938c5bb0e322dac318526f8a021112936c3a700d549ae525830ea4d3415c4205059a2ee4162933c18f03120de2932c189016603fa931c11f1c1a012a561cac323f10f361e583cd148d3e160078f84a4c320c4626525f842248fa92ec61f0c4e18ac10b525b8c5649660f18a9aa4af0cf4165907e9753350440686a7175211ca92ac1eb06053ff60d081a31ff93d967b28400a0ff41fc61252538c56188276cc1231db1494619e8e8690eb015c43a865aa49f035c3718168a49b393c4cc524b871232a4924c7d706c1491e3a3877f025549160088886a4870e4c1fe52419892188a91fc62b0c4548f6400874aa477118c313523988fe157a7c2c00d0022223a0cec19d1f0948de2858509111d48d63c8874aa467125c1314fcf9f9e22e2918c687110d48be1658ddca45b118c232800d007948ae008800d001e0062914c3811ea1489e38c870e96972d2c74b5225870601847dc4285848e091414282cca4471a3438852219b7a037c03281f486830d040208ab289af135c233521f83d20bfa90ec6910d2635c23cac04b02390a760258557023509b60d6829d04da1e525b4cb690ba54076887901ca25344a435c521b81aa0bf290cc39300360fec1768c9f04421e56107879503b5485e3e487b50bbe3462907c64911a625428e0c50d0a1e211a809c3fb16b60bb2711c3a51c453dbe37586e90b0e42427a4c4311e1239a2483cc251bb247121c5c36706c60b7416f838d0716296a3adc2cb120e0e041bf832314a2) (ReplayFast.packedGroup 6 0x190c94f869c844f14342878f050af2071c42c88470cee1be41db822706e54eb68bd8261038a125432182bb0d394eae53686f8a7530ec43024fad801a3eb29d3c1f10c09164e0348592a74b0dcc1bb82b504c94e8e14583b4a7432cac9cfc6d70c9a4b9a9c6d38d11654e767f789eea73707f47ba53998726271298ed31d14614e5e1e790888227424408953958ae2421a9c9c0810d314e4627c89dea6df409c5185331a2ee4d921d8c501076212dc2868440a61f08144d1527da4fa185a2c7c7bd00f911ae2c7846b09ce4c3a963c3b913b500e601e80390a994abe1c189dca5170a04323504d840a26b26a1cbbd1182231452ec7c919f2325c2ba486189f20b2c6a188508afb272c63e89d48aeb272c4d08db713cd15b69b7889a828305042b69330828315b40a083b1087a15fc957456d82820ec42b58421147e218499c8675002215b42de859525161bdc82688c08adb05041d8856b2672218400885bd147e19d452e85950a5a15f42bf8259050209fc2b6830324d20c645de8b53118a01644f5456d8ada28cc4e392c7146d15b69ad88b3115a2d1c56e86b90dee28d20a0c3b10aea050425b84410ada421c2be43b18a1a0ec261fcc3f138d4e3e62089b0a5572cac9558a2e987f27b44fe89b1144230fc4cc538d90be28747a2c9c31e8a26b294cca1d13d226b44e189f915e22652852d0a525313006600898aa7170ee44e95389937207544d15387842e481a9c2ccdd19594e0e1b68646a70328b419386bb11362b74518937fa04e0fb298ac13d06f14b1e1908b52a40f138427286269fa308540074bff84aa07121d8c501088a140490393150a1e141c0a084210c5e4b4c1d8917b0c8221e48e08019107a19d422984f9040a2ffa2fdca2b136627bc5068a4513350ec690385010bf63d4c033931502820ec42ba92c71fa2141c5188a0726cf2894908d0bf13d13f46280850f01c218bc2fd8507084248449b386c30d8a06949318fd0a6cf1c3c38685bb1cb61a6298ac62908894b5698a89b0a5870204041807f25a9481e287850108424b0c28092d30282108490351bba37626b2962c26106f10ec62808bd50761044e180811305f50ec61d88444a42304f42de9210a57b070c3135207a2f64c32669d2070e910ec60a085750762143c5c485fb258a18a43178f5300ce4d941bd92bd1e0a141c5038a2f1462409c6698c30a57b141c9b392c9257a4dfc0e252bd86da096c908928d25794dfe10d81c31cb60de42bb8710a6cf143c8bd864710f2211c00c836d0af6165463e52c5828215d41d88421266245ec96252bd8b7a003a782d17b0106190499c869c876312bc1d891770bf60dc41b992e9027e1a5412c8255257921964e9899f10ca27525e9c08917a5050628081409ccf0204041807f1e091d6e5148a21136219dc67d44fba10a28da0a0c4450a024d9c3ad862f0c5213ec2108bd502821bbc1bd850726fa275c8138a51118235d4733537d93ba28ac74589b2a6cf14049b352cba5824b2c0a489cb133e27546bdc45319ce08146bd537b938236dc4ce5379944a3a2c4d6508593ba421451553678eb618a42fd84fb1ea62f540a085fb00ce18bc954928f24df143c9b244fb8eb613ec9b3862924dd13ee3ad87130a021ba437584b709f6299c1458f52a333274c70189d51b1a26d48cc8b3ea6ef286c4d5890f13814dd684189a8a6e733e476853678a024d9a9b8c3b913ad4dbe52b8db6a6db3a2c4d25367a6ce1112475c9a313721934475536788421d6c2fd8f530a0e18bc287936726da20964e589d5139a20944e7536da6d214544fe89f726d7420c4d153699052361c40688b326b64d729b3c06725524d9618082fb068e037a9b1c7371dd54d863e48db6a6bf2f74599475b8eb614045ea4db7840a36da9aeca29141634fc4f6535b8db64d661c1839313694d5e6558a2ea6972f1c65553419cea1aec453873726964d044cf534b890226741df9250a6830f14928532f877e272a934ca3513ba352c51b40b3816600e2490c3bf13a91d6e3ad892124d14c7e81386b911362b7499752dba4ee28d2934ca310a0e4c7a6acd2690ded1d6e937892125b618ac280842125a61904323867504964a2c6ac8901127e27643ad89aea5b72484280814090c312544304141a5a6110496d86410c8e4ce403380130282021c34e527f9a962772733ca2513d23b2c93f847295b33d745234921a4de4d2c37486ef0bf615d421085010a0e143c4908ad9214a48442ca85bb0e064ae449884410c6e36fc51686b911362ed49a48bcb0172344c7335329940a31344c94e679cce281a908c711265215ea56cc5010aea1dd49a04921a4de4d2c28385010a1e1bbc1bd85fb0aea108404285bd242201fc8568def088218dc9698dbf0c8e15ec12581c3024224844ec89eb144e282416b84f908a60ee4239835d0fa2201a490c6b91146226c453880d176a1cdc4908d13068602e456c823e92430c9c9ab89cf124226329abc85d13be27dc68a898a84eb1abc13a86a6a6ab262c78889a286cb46ec4d5429f86ca0a7c1b0482589f2114c4124ad9979600fc56c89dea6a7203469f4bff97fe185a9a5d34b0b7a15d491352118b7a021404385fb0a02141c287871100fe1a6430d8441038a01a4908534b8a024d2a55ecabd11b94d464368c12a69f114c6094ffb939e0ee47fd534b8aea))) (q (q (ReplayFast.packedGroup 6 0x18129bdc50f0a1a4ad49c94633a89a5244319865d1a6618140e392711cee228c3d28e752196226c52b889d16aa2fc49bd50cb93aa267c16590caa92351343188d330cba52043029233038e07bc0f186b9113a2d54287883b17e22162567c0a302db0fec1fe829502da2b3aa21d4432789523e4df85d913815236533856f11a5522e4e989d529131764520429185a22fc41be93f9038e0d7c15f8290a90f3c2c4d650a58a1e137c95a857b03d24292a42c087010a1a6271fc68d1c7d4bde5958d33256a1b5c325860503d24bdaa41c3cb28fd432e865899ea89b18c431b8501043e141ca268d330c6e1ae444e8b2b1b2e18140f7935aa90307b47a7547f8bbe178438f89811f5614d2a26c9ed1452282c22984f912f6250c48289fd0d7244a4451889b01e603b4078880d10da2ed49ae847b289a108c021859f14961cec30a85e10e3951f622c8457225951ee38c870b044d51e622c9424a25b0b5c896547794c60a041d95475830a063c08e53a1a7422272a39c00d001e19344205471a42a286aa32d46513b551be6db8a26a8db114c6db8a85182551ae4e6930f1cdd49160079244a8d34a7ca33c643121a1812a32c2d715f13f061c18b2b0fa647141af864b1f81518e4b793f112b5518600780111081517e50e89f913d210c4986545ba8b62792a2ec61506122be2a29ca0328a62642a2dca1b17d2280a9fed3fd136d51664ea89cf17d2272aa2bc9f713e234b44ef5455965632aaa29c1a315ed4d5e35c889d16564d5aa28c3d91cd60202a27ca4d136951365f48a28a89700440069444a89316e4385544794162ccc4e7456d8ada351aa22d3dd1125510e2488640a8830f6c9518011287f003444a53dfa7be27b2a1ecc69224150ee1bd86db193950e64368d410cf647e414b86a89feb19ec34f8ff5148d50de0618ac8a86b3aac22d542f8bb250baa19ca530b0a50c653286eca85f2a7c56485eea85b3d442e7542b864e0f0c68c54298b0647ec3755427950e2dc2770cec71dc1509622b8a86a847160c3744227844e18c2143c28b050e08faa10c5d9186d507e52986eea837506c377541d87462e24a0dd2b72833035452950e3a1c6430aa0bc00b149550561908bfca82709840e254119eb21d22a07cf3d13b550360ae815f05f9502e4c38b331331502682b89fca80f415c505540583ea07049eb540396aa01eaa00c5f315ce01ea9ffc2b506e54ff61688af8a7f70b9c5e553f986fa0ccc1fd53f7939e0b444dd53f58b4227829f9ce5113694fc604a808f12c6114c23d53ef88a6398a9f6c343132d4fae6cb8640a7d3171c2e853e7841a47e265fc1c7197d48ce00b9232a7cb1ae444e8b2b25cd4f8e021847ca7c32ccc4ea53df9666272a9eecb3310754f6e3b989bea7b312448bd53d7a0b212443235059a0b201aa9eac25914cd4f4e16787b4a7a3171c2e953cf8d0211643085361a6c239429e6c19b0ba54d869b088c0a797011411953c98122024c20053c78292274a7d8c00d1f614f0e2618610a4db4f0c711926ca78b424437753c386e60dc409b9340a783025404885d6a77f16942d38a4723be1c829b1c20504614d0612c806aa60f227459591dea2632cac89852ff806a00cc30a5269892212f247bc27f11ed195e21986570bdd2c1e0d085d6844f49a451a8b071a664bfc32e82270c0a27740e3927110f6272297fd269146149c69df93c0a4d32c1c699926925fe19743029341144e19dc93889af13b24c1c52883bf277e231c9b189c4a68334cc58392ff0cba18149388d33160e4bfc32e860524d24d029e0c1f114ce3f2a9a0d30706f64d049dfc28b0cba07a4848849104c54ef653386eea77735049dbcecb0d4d4bfe97f8a2ca63f0b5c7e68c1902ea029c52552ffa63e49a6583822716620e9c09b865d145a2f0c84693b6995331044d64b0799522c1c934522f870648ba654cca9144e19dc58389d9146634cc52888bf165618dc97f81ef0c0a192c8e252ffa5fe28ca972c1ef20ca18127e1c5f90cbe45a278fc0d506053c562ef8610995332a45838d330c6e07bc302864b1e3e3c54514931925c93c560f786050d72192c78a889c9e3f2fb44ed4ca9a7762c1c65493bc9ac71cfc7e14ca99d5e1ae41e7889b15ba1be47c38f1f113a2cac5a383891952192c6b14d1f88a6347c68b53bd960e275433b89b506422b8a9ddcb07263d358e3ea88c106be1be41258d62a70305f49c053b58f023ed284ec38905a20d7a772c5e12139080e1018ee4924b19d4492538182e60432699c5f707612c1e11385f92702197c84f8b07026e45dc97c93b90b2a34ca583c2270c964ed45138a351466271433b8a3527662c1c52650258dae22d427c90249a67143c286837706e6098469953b98af618fc1bb53b58c960c9c35d889d16564ee4325832727694ee651b8a4d13914ed635d889d16561b5c51489ed0cee4ed29dbd0270df14ed627c9080a7670f1451a53b18f9244729d7c8c90c854c1698286e8a4e307b45339270a5af2e240f88a66844f4e0496b8f05044e1434287888ea5af45ec13093ad0922125432181e700d61a7409b929f25893c1628688478a1e2242113d3810762089c30281e9108d34ce1db92d6908f143428791c11e0a1ae424885790cee226c8bb8add1a660dca113c6b927020ec444d8add0c0a14342878f05092a15e41138261258a) (ReplayFast.packedGroup 6 0x4d8693493c4a63f339c696506b9182217c54f4f47859624244a3937d1b6e0c8c1bf83810f961f246a094390fc63b767a38d8e9b9319dc2d0906a9b4326cc4d48d6b8cee29442ec8eda8a97288c9419360844b14042a589d503ce08944e08da10c5e3b744d5831d13ee28a41c482d112de24dc47c8cf5105622cc06180c91b0e1ef46b58514844b152c51281e70a96368476e84f9145208946998dc90cea360c325860503d24702977c9e713ee36145144fab993626aa112c54b13aa28ac1e781e71b420f842838a05044a4a826d0c54b14b328a44fb8a1b28e222cc6c38a7b13cd152e280854b03ce296431792ef03ce296498f85070a963abc3178da1284636ec4708957139e247c4cf89cb104a15f418e8205085a108c16583931056030c06488b1076e0f047d587110e3e46a433a8aa71bd522c6458911ca847141c2ae8dbb19ea22cc45b8d870f9235d467c8b230aea518c6d68c9709f2175c0b98cf511661f246c387b50a2e4774a118c18a9430b2c4cc924d21ba233298fc50703ce2964317854b259529662808a58a5db19342ec90ab238948361dc931e9acb114c6738b7894b3141c52c4cd9a5da276a52cd4af0c6a152c75781e70aba29644df89f527fa0d249064a598a9629644e694a3139529662ec8d650706193475788e912be249c4dc89df149e0c6c31988b315f641c466c80a3029610942178a58a907003442054459dd63d74a4148eb91d627329fed3fd11ea24cc4b589f513a627944df8a0325ce114c1688c7d1166168c6c38d75176e1ed428b901d0a76508e2ef937aa7fb529c6f3864d1aca4dd662789ca9acb19342ec91c5116622b442f8d6527f9379e6f389cca66b19dc51b52f78cee288a93ec087266942164ed89fd146e26644e393191d4935ce6b989bea09b12ec3394e17944636144f7454b8a02152a6bdc70f0e164a5c6794cd1a6ea274a2a5c1e7294a152c4ed862f136227b469982cb040a36dc19187cb1a821e9411581c71c2d152e66894a50a96141c0f3862f209a1b146bd504d83ce18bc38586750e1e33cc50392f710d2413493e454b8a0e3344a528dc90cea079c699862f1b7642144e7899f1396114c10284f90596152c30b5085a10a420c4d04dc983ce1c2c3628dc8a10b143427c8d830c9618140f482d7210a22cc6c387c91aea2edc64694632942114c63e94230b3e177c591853b26bf2a1c30b50858a1e51126e4cd330e223f0ca344dbba6d627326bdc04b13d227e45038dbb08a61b6c76588b3116e361c5db8cf90a2e14ec2eb80b901ca065c08a93f899a333445178cd11462409c9af89d697432e843084cdfa422281a668c1e7294a18bc2838cd1141627b44d88d7b146d3346a5281e70c5e421433b8d3328ce192c6688dc919be273a668d3f519a137263258dc8a8cf18140f881e904c61254958869d28cd52d65db89f10b422fa2a52c507294952ce21889eea963310466d8c98a94b5294a57ca2113fa52b650589ed2957114c27c8832a9531f24a4a54a583ce529408289cd1396274ca51c431104904161a294a313ca27d4501845309f24b9c45988b71b0e35d45db8cf90a2e11ec29d85d7017200fc0728105032e04544c85461801a5182a53c9e113e219346274de793be13e43268453238a22cc45a885f1aea32346a08b3f08f62dd461281c7007e379aa52d4a511c2255c4e7899f139a247c4e98d8d05960c8ca54885f167e072ca5354a986460b2c3f1888311662fec6208d8f1bc6196433d83971ea1529e2ec86d720c6382445988b5117210ac16d8bb7191a50e439b871f155e2fec52354a5a6ea528e32691c51daa22caa50cffb0646269276ac5d91da9527e9418c7d1405527628a8b7b27c152465a48db6a9031fb43db547b837e00ea5ddc453177551b64e789cd139651362d08c70a8471e2c35a886d0f9e2ebc2ba53a793be51b44d148478cce508a0f3c1e7108e28b29c9c0ed06520c4a6cbc7370d69211e3188d3303ce27645138d970cba181493889c506fa211c74589ae908f1974302948103c648cc4234d97a726079c286850f1122141c5048a330c6234cc51381e313d61814229947b0cea18f40e28d9703f622cc6468616a727079c9a28a32a6f702841c186db115a0b440648af90bc21c8c3c1874b025a1954319456f94ce15bc3329322a4930b1410683fb23f22a943ef520387723a92852c5171e830324a1b4a7181e2030c5384ca98faa0d825d8d203285d18ce16b8383238a0ee49244295858a19ec6f041e7a89a18cc3188d33052a52149bd81e714ce2ec485281e9268e1a625d8d44d0c6618c4699829526f6079c53386750a1a1ae44518d412926019ca4b857b02420564377864b1952179410f8bb083cf19a40f38604852b513411386330c6234cc14a86370e163d0438881ef252e181433386e3292236a27a0ca670dc24e9a14ac2270e220edc31986b9114e1cdc14a8e7513ae3d044d64295844e51343198711076e18c469985e5043e4e4c14a94930242019c94b8da8a9372fc44e14f419e82270aa4cc9cd136a30b44c3549789be126aa48c6ef166217e4a485495944a36dc4d6549396621bbc302828b075952460ab8300a7f3068c4ca4bb193ae0ee414ac6b9176222744eb87d50fc62d544e182d106660df45f893f9106e0d740d7829503b6093c3d5878ca727299c3348d3303da)) (q (ReplayFast.packedGroup 6 0x167c2d192170faa1f8c7e683fb025a0b147424825820a089441289d513ee52749f0842111721cdc6dd8c9b147226aa6ddc9d513820c6ca4841ed8bfe180496981ed03c6098a49ac45326b65114459842d0846361c5db851717d214ec0be937a904b041411289351b76272c27c88250842180c2ff81c703de192c4cf83231b1e432c729c7a9111536ee49a8dbb020a394c1a3822529760e0c74591a3134952ee59988b3116a22dc6c387c91aea350467c8b230a2a108430185ff03de192c2ba845309f2477423d8d8f0d62175ca3182c91ff9319e6c38c669ca736ec49a82250ab22ba408286d1063252ec5998421116622d42ff87c9176e350432585751ff6114c27c8c051ca524d60828225297a26d41c988250842180c2ff81c70c9624d403d54bd9b760414112855d07064d6c45988ad1172361c3de87c90fa21cdca5e89bb06360ee4537807b1eb620dc7378fcd213a082c0b654bda6b622cc6c38b230a2a108430185ff038e192c9ad88b3176e406c45b8cf9116a35043de8eaf297a254c4db8c97077213e42cf85d707ee485aa5ec38300f536ee0828dbb297953060f48a9a9b7727341128fb9068e468c6dd54bfa5a64ce699c890d0c8d52f64dc89f1124e257c47489cd07724e4418d82d126b63f6c459859f242d52ee6c48b32a95b3d442eb549195523c04a22cd8926b54ff694b8710a6eb05a40c281a69f730ee44c5832513e2262c7dc8ef39692306a6b9c8b30f92306e16b832518352bc619a8af099a327d44dc893913452e86a488e96820b041451089fd0a0e52b451448eb9452154ca5642e793b6271c90189fc820b0b9c0828345068e23ac66885d905ce04141a28ba126ea0d1c6b94ba19b7627da082c2e7044a1b445d08a1b13a63bcc2a9810519a13bce97388b90e6e274c3b88990974308943688ba10aa64ff477994119b0a279a779c5d9294e52ac3268ef313954ff611286d10aa627dc4f88de71b752e865d088eb93aa51c4475899297432e849fe93759b1a4dd29fec5d9174235ce9cf88b90e6e1dc49098988974327344c583830c9a1b64475c8b90e6e1dc2173c2e711d62e8267ad0ab19e92e8618c89d5143627046b98939069226aa475c8eb06322e844e989bf07060b441c38991069233425d0c5d90c9a3abc70448eb939a27d44dc88eb149e0d2445c83b91742262a6b9c9d513ee2704a08899285cf141c1734a59a156293a173ca5929764d6c45988b91b0e2edc39b82e70bb2523c47a893312d6274c5018a6f1ae626a419794449ae715749fe42e7a9764d6c4598d8710be500c6b989d3136a2cfc17385169ae70b446b954bb8aba27d49fe88eaa81350244fa4b43968632aaa5cce511d8e22faa57c28b00d53b6e76d8e50a92f02bc0ab80de9673154c59c547995060bf2a2bc9810a6950461688964967b26ec59e89c6a80742ac9ad528da112266c75289c8a49317642189032a3ab27f44ff8b3d13e13d3e4ea8a2914564a043934b3d8b421c9a143c9cd13ea27c42ec93a6844b14040f3c22503ce2cf41438f4f0e26211c7c1870f1b3a1ba4286865d1662525c679815925193d3e0f38287167a08943898f831a66299c1458f4f1af520ce4e789f11d4a2632143d479044a079c59e8d9d0e261c3c15e83b70cea18d42838eaf1af60f746cf816b030a062ca5b858514ce38941bd94b9050e27dc50d8a0513ce32f418d882b086213e44c980b90a2a0d2463f8829007e203423e428786f609a414383491066274c4fa8ea5132120ce41989cd28ae262c4388ba18e6e3f62143c37b04d2087c143893313ca27d4501845309f20c6c538882b017231fc01f8ba108f61c6ca018808850f0dec13482871067176455388ed12c624ac4f0843120ee13e418d85150c9e20cc924882d08a21f0ca084aa78bb252ac472892312b60c6c538882b249203245538981295e1842143c5d913be27c49c8945708a62e84438803f0f9e475414354b9938226e44df89bb295626daa5bc7131b3a1ba431d857aa52b4a545adcb5b26ed2a9e0e78deb154e01eaa57cc4510d2167c5758f7ea94b270c28b94a3818e2652a4fcc41133931fe63f86cea8f308940f38b3d0e2651b68718d7aa597160c5339091051a1baa59ec22503ce2cf42838d458c5e351496554678e7221fc3574d458c5e34cca338a3119be0f144d583e105963512a33c65d28cd51367c188472121508e06a8b30a07f0df454e4b3d8a0e508c7578b3d043e4c7c4ea88f9126e25bc4fb8a2b1436270450289e7079e2c6c81f88c11186231c42f8d870f7a1f243da8d410e6e0df418d8e9b221a327c8ad85e920914c7e98f93c793a627945118a03079e2eea98fc079263d2cf6a1193c713aa28ac50d89ab13824a0459e532f93a626fc51189f513220efc75250e189f2031c0d18b629dc3272c4db932f1d4a2622673cd871aea2edc67c851921c211f203cc5d90cee339ca268ee1086213e403c89cf14a23df67be88bea89b26eca2689b69dc3272c9fa8ee099cf27c46739456a06740cc28a4eb58bb23ad29e3d423278e4b040a4946ca847079c31a83450a0e35ac4ea89f71456286c4f38a0525020f3c21884f916de23044628d871aea2edc67c851908fa4ca4870c3850baa02e401f90e09ad735ac4f2949f144535ae6b5931f941a27bca5589fe9ad719dc6b589cf263e272a9bed4790a71) (ReplayFast.packedGroup 6 0x1e1e3fc837d05a20bbc1768f41039e075c3c347f98c9e3a6c57a942e863f0a1ca7285bd0b764e9c2ca94b5063e1c4c3fc48338d5e25847a847f985c2156489d431f8e260b8418f883324560edc3fc870c863f0c6c1688f97063e2b644c8431f86fa0c7a56cc94b122644841dc829315b2311429a8679106220e45a78aeb0f9e53748654ad985a2116422b926b0f8e1f245a78aeb0fc6537456c53a78b2a4e9ca1fc9ff1ca2524446053a7a9ca27f44f88713298650fc9d394ed86923792a1fc5950e2627d44fc943f0dd2192ca7654ef801e2252a76c9f113be114c474895f05a20ee418d9349188a20c441c8679169e1f3c2f7842524d550fe2de85bb0b0a15ac5338a531cda4c8c286943ea9d729dc4e754e9a97228daa73c37d05a22f944878982a9870b841dc94c2a9cb33d4a71c9cf0afb16542be54e194de50ba393c7271419537e662860d0a750bce3c882f30e450a7e3c187af1f6a0a7aa6cc7470e961c743c882f381860bbc179832f03b524d61de8fcc84f309e403d428781ba289c1438a2d0bb2276449f8977120228244fd81e705c215744f5893529b1537674d94db1e5a1c82a6dc65103ae2a7a143c0dd13b233d406e8a27141227ac4fd81e7050e52aca6cca33272e287a7fec0911ff9535e332930a913f140444f54498d0e512485a8b6d0e16170440582b50c924a7c2598569212a189a935c31101e603c49355049a2824122266c01f09992ca65918b28a50302449404c07a282301a454cbe9115137fe1988dfe9d4700d475148b1863622c2975c2d125d522668a088989ffb00747fe51e984c247a28dbc069236d468610291a0841317841045473802251ca92dc01724b5535600b914ea26b003c89a4c19859e306277fc89f1dfd51463479450a6df181c9b754d38a62041a2a2c4e10a89424e0449092a2b306048ac50c5882e4312013c28f004d533e3908747148e082438e4cf585a233d2a62cfd7086d52de138827918061734358545789e2173aa1bc0910126100a9a1c65d0c014a36064882aa503066c2e694569763168c88042098cf60824309451d86fa0b444fd8a09144e25dc49f8901143e2ec406182ef0f7e1ee43e08b5514fe21b45da8aff0fc22abc28c8f5d25022a7c3288ed50a394a060eb85ed287214725d8c37d17621efc3dc87c116aa29fc4368bb515fe1f84a178aaf1d363d7432887470ea63b5633d801b0c252ec61be82d105de311c0eb81cf286e1e1c3278bb08f0f0df43a38721088e1c7422b87870fc63d74244886f0c2a184400d875f8cf2291a244c7ed0ebe14d42cf84888f0f115c5db8c8d0f0e2abc2444ce7a68627f25b2c3c70d061bfa553c901127e289c50489c5146a4b6c168837d077e394446088bf118a2edc3da87d319f20e142ef85e1259e3e2c7da8f911da50a1e51680dd8a0e03720f6c1a3018e10c45b1410593fe4a344ee40dd850e0414a62822503da4e5c06e8b6513aa27dc50289212502279c50d8aa709f24a8421883471182339c4624b65820a53141438225272e35aa553c105298a0a1c0f68225272e1adc76a40dd954e0404a36807913aa23e449b89f71382248494089e714362d9495084f9086223046c38d75176e418428c847d1f8e037203cd46d00f24a0c69589e4a72f19742ff94bf0c013b569cb8ed525424a044608bb726513b5633b8a51118252dc76a8a02a99317643da54b78cee29444628cf911822edc64687c90cee16841c28b970a6a08a422c8c1b296d349e1be807a954f4cbc7578aa7272e4a8446088c70f6a1cdc2ec929083db0a1ca628105044a07b4693931f8cba49c430041ed850e0414a62822525824c7c32e81eca63f0a1c98f8a2aa98b0a1c11294c529922bf41a48347251d3a261df8a511d123f32a64d4c9144953362868a9aa9930a1ca6454c58a0e275c14394c5272e28c495088c70e6e533c4c68833299a3a5c1bd89a529a307bc94354cf850e4e5c51892a111822edc4ca80ed070953364c683251e49532e4f88c1b131519be259866ea993337c51854c783e21802a62c2870a0e1adc51889d7204e281c52888c519f223046468bb70b420e146808b970a6a08a42788c4d296f264c4c8942523f151b650280791405349e69389fe9af752a44604d279446283451594ab13dd152e2a589a8954f273c4ee8d27130d0a1e082871328da041411287130d96141c3668d9d0e1e0af41db86751d5e35ec1ee816b031652dc2c1858514ce3894529826906f61cc42ac8349220a0a1ca6289d513a62a9c4e754c59d5e4a549b68e8b154e26a2419c8331375530e4f889b913163f645a48e389af704143898d7a850f0a1c4fb54bd8efe04b26facdf513e152ee38a86cca96b480c4cc41058a0e0412a4ec4b30bfd45ce0f49172a92352d44ef4dbb948a26c268dc2050646346c64c4cbfa5a63f8a369c3490da52ba618d8325130920965dd89ec820b209451481051b7608944fe89db15d20d1c8d189b125b20c8c1658db7040a0dec3e387cb15d61e9428b8cbf04552ba64f68a0b133215645228ae913614dee78085149b7720946dd8a28a6d32abc865d15b148d3a161dc831b06fa0b444158c7d0192167c2d18d190fc60fec16482c5148e1c8421693690a2934666c387c90a2a108c68c4dbb941627f44ed89c713da25ec4a189050aba0ee4168837d063629c44158c7d0192)))) (q (q (q (ReplayFast.packedGroup 6 0x94e2a581410bb203742ca807904a60a1c2be93c71a8a4c7c5188e5511822f94a54457d81ba16548ea857d121a0a7a143c287291e1e1c4e1425381ba16542dd85bd101e094c393c71321c6513493d425381ba16f42dd859511221c9c129890d145e2b644cc8347264227b441a883908a613e440687cf08e636dc21092e5136124362f085df0bb20e0c36d88b3116e361c5db8cf90a2a2c8c28b8be9203614e42e780a1221e3b22129ccdf04a627f2393c5d913ea28844b588f50e4e0a4ca30480f91ba254c4dd89b9291e270c7c782930e4e271c38993508e4f17841c186db116622dc6c38bb719f2145c29c8535176202844c0457d8e4e282a0a0c0dd0b2a01e40a089d50afa3b6c515457d93ee275406e8595140a27044908a290e26438c51241418282152e4e7857d01b9050603c8141121a03742ca880f0a9626ec5068bbd11821f246db89a517ca35aa2a5cbbb00f203740a0890d167a203c2ca854b1a8a4c7c5188d7b1779152e5dd807901ba05044868b3d101e2f5c5e9854b1b4233ec6e4864b1ba937266e48f469bab4c0ca214cfb94624dbc67d4bbb80f203740a0890d167a203c5dd8be5868a03745e98d4503de45cc10e8241059a0a2483d4bbb80f205044868d6a967b16544e48eaf1d624fca486c0dd0b2a16ec2de880f0e2624344dd90e3140d243648690e318fa27a2486c95312363e3c149890d133a2b644c294ed136e31c44df4ad9989a31dc60d480f81ba16544074aa795d629c65958c6528f1248659988b3116e361c5db87b519f22c8c28a85172036439416f82dd1f16174438e81a30ec2032a486c2cb1b6e0c8c3e587cd0f921e9443687ed0fc62abc4548bfb1ba9203e407889193c2511c412ccc9192d203e16b8af918e622b422993de8a3b420c4d24287967a27220a0c0dd0b2a01e44dc943f028227f438990e313f1050606e85bd0b76337c0a089f504a727e434789f107724dac16b862f03de277c9c88fc10c06114c4048e14828327c47dc936b0686379a03cc079144e050451685d9143e276416889fb141224fc4bb8901050e1654170855d154e0df42dd85bd1b561a3c149851d0cba4c9412992331122027c18d83b91d16203c3ef87b9193e1c6c03d451d93b23a14519414180f228244ec8a2712ee2404143859505c21574553837d19ea16ec2de8dab14660a4c28e8a2d0d1e197499282532466224404f83b9101e1ee403d81c726860504302480f94ae2ed48ad911d0a6a082c4c0451d80f227ec4ec82870aba1654891831b0a391f067538a228e134f4c460431f97ca264203cc2870b2a157418f86b300f224dc4fb88f9140a2754384837d0f8228ac4908e512246230445f8bb70fa60e1429a836106be103c7c88fb503763b4a3e0c9f70b7616f438988ab0f82286c9a88a248f83275447c893724060a4c1be86b305c217942ee8da70d1e1c341db831b14e24a545f7821f0e7a1e5c4f38043041e13e4218911d101e11f2384c079140a27dc2ca8a2913aa23e45df88b31fb63a146c38bb70a6a130c756429f9dea28da03cc29f0b2a01e497189ce80f30a7c5e985d90b2a0b845eb814900f21c9c5018a07141618bc179c65d268624343214079853e0b840a485d905e601e43179397242228c203cc07914450bce1798595077217647428825146d0bce4e689f113fe0efc5dd89de853f16f42dd85d90b2a1c2414f87130f820bcc4e989d726a244ba3e0ca03140e4d4491542f385e61c4c56c837d0f8253b49a893788f8317643e04ad998fa1fe2179c71305e6176456c9351240626529a8c65d0d1e4a7c3864ad9a4062642179d20322410a7e384859529c617842ef85d90d66157456c88ed1256511c1be88b3115a22e43de87c90fa21cdc03d8c1917e60ee418d883703420bcc14f4ad995b21764742c2e126b651147ed88b30046361c5db8ea30a691c262de85bb0bb216544fc89f519be1a3c74289fd0e261c22742ccdf0d1e27c4170939113be4d242298831106a2cac4068a4d08e6192c210932504a629aa18fc287063e27542ca8e85297228aa742ca050b7a16ec45589d513ee165467a8a290e263a14512868f0e13197438687090dd13a164b789d511f224dc9018993224633d4514871311560df416882e114362894347870d07720c6c5388569055e4a541a489e709f210c4a0081c7039e075c11f803f08fa20244038aeb176a3a6c7e38a5a99bf003400894ee863f0a1c2ca94e5063e273c66f8e8525c7277433b895711c20b3c1e2831b195a23043e48bb722b60c3c1888535041a082c99d4e8593b6165438989cf1d0a274ca7694591396267c41a845326a13a164ab88e1123e1d4266fc9cd0b2a53ac4c3431f850e4e9ca72859505c20c7ca748e85141a51b46a2939719bd3a16a5c89ef146231c451187879a8a4e5a18fc287274e53942ca85bb0b7a0c7c3c38a0b0e260df474294ed26d93a16501837d0e2648ac74589a50692278427c84312802071c503868f0e1a15a4157823f007e4b8c23e47878aba3a143c350cb8cba51a2742c37d15b21c4ca768e8508a6311433a870d26f2197494f83dc9d0b3a2c4d04ad985c224144bd89431d0a27b23fcc00d0022003c43c47878f0e1f0663e89e48f0f0c6c1dc837d05a229c48918c7111ca256c49187870f7e1ee43e08b5514fe21b452b8bb515fe1f84a6e8ed526d1) (ReplayFast.packedGroup 6 0x27245db8f409c9f115c78a4d198e761d1c02281d104652f9610e8d87164632345db8d7517ca114c5f48baf1a2e4fc430b859f22312f9610e86191b0e2c8c6468d75059e37aca3189ef0b420f145e94619843a0ba435b80790c32361c28a851711ba254c6468bb717ca34644ce89b708a62fa468b86170b3e168c050897c9b07114c7274d199b0e2fdc4e38515084218bc4db84f90bfe192c6c146198d6e01e41748bf70c3225ec4828c8d176e35d44f6932126ba114c68b859f17ca4d7a30cc2e9043a361c5378bb7203614545918c8d1aea2ca45f28d1908a64fc430c4d198bca37ac7644be588ae102c3084619976e14d42cf853b02fa361c537901b16463234167831b149634645f286189e8316845f489b69da716f4600c3db0e1d087617486b700f227dc4dc821d116623047698677180227fa769cc3113fe26e4600cbf71e8227f210ec2e913721f246ba8bb71e8e1adc03c89f70cee27fc5fb8ed313fa08744d182cb13be02ec612421d8d6e01e431789f70cee27fc4fc849718020d244ef939108a611ec239803f08420a1430181bf0439300633a898b06623004167911314f930064c582cf1cc6183c6004f4785d21adc03c89f71e8e52444ff4f4793722fdc4fe8ed31e8e18bc4ef939108a62ea48cb4f4f89ee173c6648a4c9e8f017c4d14f41949a3b4e32589f9092e38fc758ccfb1af6337a5fbc71316cb3e0c42391fa9653194c27b80bb0d4d0ba61748b2912a6246c46e89c1137626fca4789c91f0e16846228bf7109e3e2c5b24bf788ae116446e895317ed2ca61748b291446286c94192f71d6223046564eb1940625ac47a8eb1143535de876873708012fde5db8c8d284e0e12594ced305d22ca447689631256281450685d90cee2fdc27c90770c9e3cd442788830d5e308c2d385a5160e43b2611c8c11106213c7a085d497ef2ca44f04019a7b2143c00c4b299da60ba461188f9126e28ac2d0912317ee26ac1658b291e6a213c4418d77222e309433f867d1e9d2ca64d58a2b0b42448c4b7893711f22ca44608f469e9f194434f93cd12d93d1e5de8a2a9aef230444182cb0b4235dc37f86af18820f1c3288f5096530b2c0ea832f10be361c3d187bd176e405c59482330a6a030c06380450e761cf486c91a9080e17ca5fbca2b0b42448c49b88f9043e279c27c8bf7109e220c46091170baa066c7a0867f0cfa25b4164865118493d0637f83ef0d5d2fde218885f1b0e35d45db8bf70a3211f47e380c300861cec86c871d039e2a8253bca7713253c161e292a09cff0cbc8104c71960e1c82611c5d91da639fc1748f05109e308c2d08677224631c45cb88e516c9308e2ec8e7f121225fc4f78c711dea167c2d18809100e2d3c5758aa529ba308c8f38d2c9e0b176442f8d75176e32345659463155e3bd44f7838516f250945b84ef588a634f2758c7c9176e14d422c8eb09da70ba44f889f713ea27fc33b85a10bb2257c4748cad11821f246468b79279e3ac622b8e6d859e0f1418d926a85d30ba435b80790e262cf4a198a1d05d21adc03c8713167a50cc50389f91cda2892753c2cb13593a1616286a89cff00d40188033212d39b6a5589e8967b50a437442e98d6e01e417489c1137e271c82b89c91386125c6b582f79bce3e3a174c2e9167a282c51489fd120a250c4bd9335144228dc94285d9224631145b2845908ae2edc646942705ed0ba635b807905d228bc70acd6b092e32746f3c3db1af50ba635b807905d228746eacd6b19c635eca308497892e04fc8b14d7b827a4b146e44ce387b24a8c1ed801129050ba66bd82e9126e25bc1c9864d0dbe22cc6c387bd0a2a338c28b42e98c9a0ba48c74dc98a1a4b82174d4a7176e361c42f85171e5a29bc80d82e89b431a3c8774d7b9af627d224bc68f04be514424b86489af7333c4fb4d6b892a1a346a2ca97256933ee1ec9440999f1764663c891149d2d962ec8c4508b2213c44188c1222e2d946bb87531ff21d1a59eccc726562cf450d928325ee333c5df4b3da5de2cf4a034cc7945627fc4a3897f14460e4c32686df1166217c6c38cc7214a2cfa174c3930c9a378c59f942f11720ba439b943699c73d0403d4be5878251fa2c9c59320992f4e18d87c9176e456c88e8311267a14d25ddc6fb0dee0edc33a8e6a967b16845df88b3115a22dc6c38bb720c22b7467c8b2314de2d942e792810ba12bde7a082ec91234f4c459480f99c62f023e2d40714051e1e079933a8e4f50244ff46b5864643aa129c62f20f5079e575918281bb07bc8b9824480f3037403c89c5144e282412985d9143e28b40f3857d8cba49c49d4931e83cf289c2ec8a1f13b227ec519890d1666165445981e71b0e1f2428a946f084228e44d7424584920914156821c8ad7068c1928c1b0f8a2bda143c56b14ce1b84736425381ba01e44e289fb1412276416b87b70d6a2bfc3e7946f183626bc4cb834315060bfc0f08f0482831b6c05c8be681bb03742ca80790aba0504129893713ee23e44b78a0513aa27041438a2b1e9e394446088bf118a231c3e48bb70fa633e439b83850a6a445c7c5840f01e2152c50d8be513564574791872306fe1d2a2a5c5dd21b21c8c3a3878306fe3efa143c9c10b2a16ec2de88ab05261c9c4b7893714524f8445988b71b0e2edc67c85170a723e2c5d885cf0ba2028427881a31cfd)) (q (ReplayFast.packedGroup 6 0x2e145eb446b91d612e400c846b0eb74a6c617875b0dae22b456e8c4e985f1c9c6178c4f978228c2617c345117e2a9c5174bd78b4230ba235c50f0d6e01e400c83a311d612e42358bd7026e4d940fa828d0ae22e22617d0270dfd2f5e9d2837700d2019447b933088d71adc03c83a3250e07ac5338f41274a2e2425984b50d6e01e409e850d256215dc2354a6b8346266a475c4b90d6e01e400c88eb092e14345358e151baa35ac5eb8dc9001a51cc66f88ab189e21e25ebc497001e4a8c6bd4a6b8e26438a475c4b90d6e01e400c8a6b002609845fb871517ae4eb40e288eb04360ae415d8dd691d71c9c3259287068a0dec17f8dbd017223ac1f547278e4e27da475cc2f11d628825ebc6b700f2006425c8a6b17ee09840e381e103ca501482c864b209a12cc54b867517ae15ec09e91671bd20dec3ad86d9116622b442f8add186228ac54f8a228eb71d6c51b4bf784c2004c1d1917d1a9e0ddc09b8a5326ca4c24a024a6b8d6e01e400c87bb0a1a143c73347bb874629ac19c82fb068e1eea535ca6b03ea0a349848e2294d70e8c1a281eb05fa299ca0e87bba92e2cdc2b9c50d25624b841f144b98d6e01e400c87bb14d615cc28792c903d212e469986050c9627e47298319068e19c49b28bf7145d19c6033867097ef0dec8bb8bf70dbe127c00f88b3116e22e46ba8bb719f21cdca31901b132a2ec40d180c51b8643b42014e5383d2487c17d80b906f62fde6178a2e8973180430184b9266219c6032867094d715cc24b8a6b0a1a362c287821b1e8e4ad403f883d17ee0b2c19182051a6621e45229121068e38fc7e184910c0a394c3204f4783d2504a5fbc50f1b161434449883d112a0b2c19182051e8e2fdc2ca8f890456071c3008e4d213e45dc97c813727713e260f387a09e8f362c41e82cb1c7e38ac72688791ca719d40e38f311ca608aa7a0d17700d604dc9d24bf78a1a143c62d88548f771eec9b38a308f77006435b80790f762fda71fc3471a89362e3178345234535168bb917905fa07c406a806a97ef143428791c1111e168469588788f7707a413093ad0cc2197c82c4573a89a0e8c5fb83b10ae61b842c292d724dd15ce1d18b891662199c334813720b22cdc83e825b07c6064c0438da88763197496b821d8c0a0ec430040198d6e01e410e801906eb281c24b82e985d20f6c6b5922a85d3125c3ba8d7b2455006610e89bb140a283400c86771416362c5df4019843a0ba435b8079140e197400c93050dca299c12c930b26120bde2b98374803319747e5850d003247ea10ec2e90d6e01e410e82f713821eec5128a6b892e29ac1ed88ab0d1a2f9624a8a97238129ae24b8775101f35ec45547bb8d6e01e451587bb14d6203c5144a6b8cea409c32e86410c86124412c8f408f7728ac2d0912312de24dc47c8c31078a0b3c18d88c1118a231c6c387bd0f922edc67c873722b644741888535222e327c078874b0f76081c39184070a291eee47c893728591d06167831b22b62be417787570bbe178481e42f78d6e01e417482f714d608747a387bb0d6e01e433a85e50e82270c24b8be50b763e225f2c4970e220f6c7c78a75892a35123a0c6790cf619d41c9831b226e361c3e48bb714ea02540488741286d29d680d915b0a2a0b3c1c9831b1056030c00f928d0eae1fdc53a85950e220edc88e820b1efe19548288029149929d663e90e5086e12ac7a747bb928625ec48289c70cea19ec33c82cf06361eec3e48bb722b6485c3da860928fe03c429d47bb938e28bc53a831b092e250c4bd89050fc6213c4418bb10eae1cfc5f289b105961eec2ca8711076e0f6c2008c9d0b9a364471f47bb976231f489185cf0f7640761c78f5097cb22cc53a831b059e087c5f2901d0086114c27c859508f61c444048807076e207452b85df24d54076459884f043e2f9427c845317d2175441a819b1ac720346b1875694eb03b465e911314e93d1e10e86b700f20ba417b8a6b0cf619e433b9335139224244a3897f07263d1c6c387bd0f923cb428a8a6f084201ec8ad81c7148e180c31789ef1366477421191a89e8f0e4c4bf89471212213c4598bb1149a291c167831b0caa194c946872094d72fdc33a85e50cee4dbc3e086410c864b4c12c826114d53d068fd93bc8c33421c13242f78d6e01e47a08f470c32220c80e899d1882270c32584971c7e0bda80ec6b700f20ba47a08f470c3222cc441901d177e2fdc79889b0a03b1adc03c82e91e822fdc30c88b3177e27b23ddc4f109ee0c6c1658bfb059e4a341fd83c10ea61eec7a84f419e8e186446088831e8213e461886af059626ca7dccbbf146d3e461c98f109e8318644608f409a330e447a847bb92c21eec68c4f478c322304441884f05d21adc03c8f4712a6246c46e89b71f222fdc4e384f90d4e175c5d88c970ca606847dc4ff987820b142004f91986227227a3c2e9043a186444187e31e8e114c31786b71f22208c4148aa5176a1ce44068e4f0c2e14ec2cf93f104522a1a7c8c45316463cb418d8f9110de21c455a87ed0f9e4fc480e901b17d2456c7dcc59f1e293e462298e4f0c2e3e445f4853b0b3e0c2c9e48a869e2b13e478a4f91906a13e45d44f478d6e01e41748619116623045f28f41986227ba78ad0ed0d5d2f963178bf713da293432589e9092e38fc30087f903c6372230cc61917ca) (ReplayFast.packedGroup 6 0x15cc00b8507035215c41d8862d0c52012c23389310c4e04f40c7818503860ddc1d383a323f603842c1857b26a22a321d8c13f003215cc0d485710c4215a409e83b08ae30af434d43b1803204fc2b981a9076e07ec10881c306ee0dec1d183b106db27241b689b2835346442b782610dde0ddc09b8a5281f703ec0d48194807700ec01e862289af4d7450e44b58a1a006401e92410c524da209fc507027d0ec64e183c5135a0db616588b0827f15c41d88019027e0db49af929b146228bc36b8a1d115a2b745de93f51b0a27e21b6ce3b05ee164a09fc5710762006428785790a1a020c222836d0cd6187409f84d709b612f48bb84b4827f28c45178019152a04fc1bd86db115a2b7493c8bbc8c3b0ec400c85710af228c45178a1d0cd64a6c28684450a1e020c30e84d709b612f42bd813700d609541b8837b27461b6c5ff88ad04222b749c68bbd15e24fd230eca2f143a4a6c00c8a9513860b3c52688b3271a217c3da85eb13f2122e7b389e886db00642b885790a1e0ec404184450916135c26d8dd50af60db41d184b59a9e04fa1b6c0871b9a069470084b50c5a1874025836d0dda1b0c362811f25312a4616789be896b138c0fd82111bfa0dec37186cd063228c432584b51385136629a8aad177912d625a83c5170226b225ad283059e3252245c50f0ae2020c1d88019152a122c1d1813e891715c4043850f003215e404180ff09b22a5402583b10916186c26f857b026e38040d2836d26a21bb21b6c3a506da47da245c571010e143c00c8579010603fc26c8a9500960ec43138dfd23f60e9c24581a501c2139c25a93510dd1136600c850f0ae2020c54a804b076211142bc808709c649c430f81fb1bfa15ec33a84d901fe0e8c1d38dd51c0206943718c7f063228c41e292d108d515e628786890a1a39ac041457187622d9c2bc85930a1e4d1c96580190a1a4b0c98a857115221a6a9a3c50f076200646bd890b00224da2970c6230c3e0aec34d45798af24b2e28684668af302745b383b126da19ac287850d00324b0c22293150d364b849659347026e15e41b884bd295d4db628783b1003235ec2869368a4834904498536988ce24c43458cdf0ff232746c2946096cf4d7c5b353518d86045c94c46e78dce34f25b3c01924da143c9a883b1013a1434233844525864c5434d92e125964d1c2bc8dd522fa2d9a98ac6271262070c98a5299928a4a6217bc58323f6299c2c28a5304b20bda694c5a11a5149b6936866309221bbc9c1857aa6cf19943775351a6a200629afd39514cd4d7669e89e8a6a3143c2868cbea657188c624861e997f18b42338a9526550ec628380190c520ec427180190c5232fa1d8c3b10e2a143c00c86290d9a2ae42ac834729da4cc400b8f1b08764d42998c467269e2a6a1d8c0190c520ec465f84e2a4e3137c26d861e997f143c286947b2999138e31084e30c45324e92d92b487630064314933124e2324c1d88cbea4e30064314858314ce49c49a8c44125725352649c50f267a04dc59886010bfe324c95c934fa8f6188a99ec57b1b5212bca4e4cbf8cba4d0c65f85fea6630064314925b0a1e1434995c4670076188a521c393253649ec36f8a4314394a069408998a64b28ac4e489b307260b2c10288b0a61328a451b89c713624cd470a82cf040a11aa982c64b0cea4eaa981c3c5059e4bde102867708d54bbe50189e514364d3c4d452e3a2ee0dac01384b30af504fe1b98371026e04fc47b93649be337c437d52e1a5960de296bc0171e354b2e287825b0a1a0202964c7b900f54a5693885ff096601aa3e2c7c514094a064c99057132149c6301828d0bfd49be56e937ea4670b3c18d91389b77282c51489ed1b762662908c3491c19480ea4b8300a3cf193451151d5938227244e39057137d469e03380650ce52bc621889f890f323f449d89730e91216647a893312d61d2242ac895107a21e4420885515e221628cecc911779465e9f08a28a31f276c6db89b0a3074ffc1bb516393fa26644e38a2113622bc44f6514987262a7288cc2cf12c943be6db89a8a14b0d1c57e5087a8e228a2841c32513150376317834501b941868ce8e50a0b32ff44dc504d9ffa175281ec9cb1e62267a7dec51f0509006628380189f1333e47a0d3f91d961752733d3f91ca73b2c2eb4e2d93d226548ff89ac9c2b0c6c7de4dd58dde12f48fd4bfd86362ff26e4d3bb1185042e063810a9b874dcc4624ce19e6235043e54c938bfe1bbc21d91fa989f16145338b311c5930be14581f896cf0a340fc4b3d8562091a1dac28f076923aea198b3c8eb7068c37c8b670bad0bde17b930a88d7324c37c437594464bdc618401988d61adc03c837508d6281c2358a0d140a006435b80790eb623ac3e24bf7864a03d25ebcd870f6a145416d82d9229123ae2358a0d0032362c4d28323078a281410292a10cee23043e48c8d0f773384187475b87621eec1d88bf689733b4c959446b88d623ac4fc446b8d6e01e400c88eb097211ac3ad929b143a28946dc89e8970b0b6c391475b87461c4c37586ed1b9a299c9658283234e4d92235c8eb097200643ad846b097223ac93d86b700f200641d18d4f03ca2e245c2864b145626cc9b794b083cb004c2c28a6703ca4d925c2c4b908d6006435b8079074623ac50e801324f62e243258dcd26ca071c0e0917d076e))) (q (q (ReplayFast.packedGroup 6 0x84c9298a1f1a7a27aa6c8c3b9127e24041658eeb1e460c8c5fd89c506fe510c7a88d909de32ed452b8a090a6a0ee42248faf266607ec77889aea5631ae449c85b9092e4ac44e785b91136295c2dd8327077239bc0fd93cfa5963eba98ac37f1ea14ac649c889b176a1a3c2ca85350892396672c92b092430ee41938e6e921b243449051899f162ec48c44bc7978e511a8a8c89d11362cac5da8535288d3f1e56c898292734f3c98a93cf143a16e4503850101f6275c4b9893b11fa0064149859513d245444d682cb1272270c1dc82d71f8e3094325929b0e261ba437583a914cd24e616582d106fa07541978939202628bc1db87131cb93f1e191888311161f245db873706220c3c7e3853517f603c40fe844f14912e3e3e48bb7061e2e3c29a53e186fa22c29efc50113f14c5628080190b7218a42869314a2a318b48a84da39f1613e478e8fef08a2368a9ecc6b911362ed429c80f101e6313480d8535148e1d5c3b18801019611748728bcaa7af13e42278c251b47368c2ea466f8dda19bc37453cf8b2a28b49e3c6b926e74dcc45253bd810a02241d88dee966b090c12481fb06322cd29ddc3db0e2140864a99021129d4ee632689b0919b26444d4933f119930266048986a75b0c6c19389c4a74f15ac4cb51b3a78a42448d953a3894e173a9cacdbf0ddd379e6f38faca71b272c4e98d2d139d4e0e4cc8d0b13d90a5e27c82751fde17645618f4b0c220a5c3a384510ea5402e805802920a10176229805c9a97352c4ea537fa8de306c9f689aea6db183c23953698096045294acb3100d61bbc1458600a05f0f643884da3833643b26a5cd4b145119be6e6902e851f0a3c3374671a4e2368c2ff867125294d7e3498d7ca2a31a4c8a84d5f9abe3c8a9aecc9726a33c8c4d0504d984a26da769d04d08f53a1e10992529aff28b44f4925713592e967438ed3115a22e46d487d10e6e35fc1c98e4b174a261a779ca0b1362276c7798998a68f0ee44c353158b7616f45c052e783420ff2971c1a313214b4620d861ea5874eec45a529987723bce7798e969e0f1a9c6208f06a5271a449fe5279865e260a920c5bb0b7a0042919c393246548c66c789aaa443217c59f509d89f221342eb4ba58726490c84e8ba503422b3e0d78acea3ef0ee48974775a52e1dd259ecfbd18922cf252cc5d914b147a645787c6a39f012406e50c79de61dc27aacf3f109e1752769d2e70c9a391a6d4ceaf116622e43de87371b5235fa743ce471d5e22cc45c87bd0e6e431c6bf4e4988a613e4a334b49859e2d22723d1c5289d38ee7c686489bfb15548694ddf99b63cc25a4c3111692490a6eac393227136a61c982ec975f377c5d74d798d1645425c0c4672655245654d8f1b03e601a42204571a44224521b5c64b0bfe4a6a07dc01904b60dac04385bd07b604f476987111bde1c4c33a850f1702005c1b983790a0e15c40e081c3074203ec1a3846705fe188c05c862913f24a6c28b93bb10512e0609e83db15e10dae12d801906d616e42dd8d790a1e2e026bcc017001e119c3498e589703096c1b580190b764ac45c044d79346277c4fa91ff1315122e7d7888686d7096c00c861d0a1e135c3168629009635e4007869116d606a46ce87110d861b1494d850701fe0dac5ff8c29023a287400c81a9091627e2614d40d0349122e00c81a904b61a446de81c7037e0704313837708920dec6ea8c2909152ffe0258bfe86d7012c09b836b034a0474a4b82fd253135e6287801904b6187495a8b8180221b7e918880a8c3b0f6483444d780322e0400784e3037e53345c0800f0032096c348861f08921c4427181c3037e08446ce81a91af236a41bb837b0c3a0d1c17f80b9143a4a6c26b89a3272227f46f18dd91b1d135e28b8829101a135a30ed29b1baa187436f4dd5936252844f64da9826e0dac9b24d799702003c00c825b0d22187c23280ff09c6084402581c31b3a49c45b58d791baa04dc7008da9034a1b1c08a4dd58af639241bb4da9826e38040d281169af315646bc4bffa5264a625c0c25b003200ec5be83b120d200425bec69108c2187a5b3c7c917f92bc604282b095271934610461d8c3a22ca2c9cb0f138d15de27084e50c3d096e09f80190b26143c54980170a0e15dc12d808503264b1434d846726292a4e287813f0a1a141c5be461d9aea135e26b89f884b7003c12d8379057a119c72c46198dae1b6c32692a6856318641bc42ad85620ab4310461b85660adc3104593827e00649038089010e4ad42bb91ce8af331044d945719c9236a425ac0671c8d06a624a8689152d04fe09f927503510db62bd858314ce47ec12ac25506ed06a60d4801906da18a409f84b5002e004c1db85790ae24a6c5188a2f0a0e119c50e89f91262189c09e81c306ee0dec36d8df111664fd46c38431262115e600c836d0c5218b425a8017002606a409f82610a0e4da409e837723d2186c0e2828b03f24b8c9eb436d827e12d400b81a90032141c1b6846725c115ce74389b286db00641d8813d076e09841bb836d253a009c323436d86f61c5400c86cd0632141c00b849122ee15cc8f4867508ce188c54a81fb06da1be446087c9061e1acc54882cf13723d544e34573802e004c99844b5803212d4286850f258512d60d4850d0a1e141c03f84b487634cac2b48a930c4106a609f80190a1e) (ReplayFast.packedGroup 6 0x183c01f81c716693f0610987410d1e41a415c850d0c4e141c7e0512b936e34f44df5087939a274c69e89ca9f83022423347418a0e0adc50344978a0e0adc24b8a06856f14042988741056e01e424b8a2c8f0f3ed41ae42b78a02084c15b87412256339c8438225225a45442f2829312f624144a186b91146226c6a08bb510f61e1c2cf8a4728ca18262cf85df0bc21c7c0788d17225218247e0515183ce2f12896ca2903ce227494450878e8244ac15b90871aa64f92843c6b911362274595908714421764a3242778d7222745758b2322161d1c13d8277186d44ae15b821307b2489a817d12b0612185243dc5a322351d0615b821326bd0ade3a082b70b770214044868f0cba4d3215bc5010a6216ec15b80790e82084c11286b9113a226c5aa8a5713ae21ec0e3949b03de525243dc87b0c06108442e47418a0214c42dd82b700f21ae44528cf92782157414985010a6216ec43d82b700f23be435c889b176a406c44e8aeb1646295c45287410b46167c39687571036401c02ac59f077244b40018054a00f2bac59189d30bb23a6c193948b0016122616c8c11130210ac24447418526140429885bb10f601e435c889b176a406c44e8aeb1646295c3a04ef98d72226c5da901b114e1cdc52b889d15d625bc4ea8a1b1d360c9c1dc82d7062203cc07880550a6a384422789e69c232c8c7088a468e8314d4a3e9252856f125c5168213205e0adc33a887b092e16ec77c8a250d72226c5da901b113a2bac59188a310da35045aa83d922fa125c14990231386168c2cf8f2d13860ccc3a08deb071e3dd27e0c5a30e5a1feca62885c9df316ec43d86b911362ed444e8aeb1646229467c8a57114621b41ec8213205e0adc8be8675092e0a4c29c8535172e28944e1915b1bd64cea60ec2130e211d0652b8741138521ee2808ef90b76084c11289fb183a27e428089cd263e4d0c4dc81c710f53c2619386c11146226c4368a571c9e44b260ec50113f616ec77c89cd1e12167c4af8293124e168c3ab873f13ee23a44fa86b91146226c4068a571b6e306c8968043183a277a784cef90b7614044fb89fb0a620a4c6054ef98a02125c4fc4ef3857242ca708d10d1de101562cf85a3064e1af444e889b114e2bac3e98a57176a1cdc591901b221a4f243a68a470ea61e140968e1105ae39bc1ae8c1b00aa1d1a1aec37f07f609ac1ae40558e9a1d9c35e889d16aa2bac02a8c511efe032c0d68bf09de34f24876872106fe0fea708c6bd114e1cdc4518d41113a2bac4e98e9b17de1c84a5b8651186d36ae1bf87208b77084c2dd45bd8c96190c4fc45bba0d214c415c8693011216e6965862689171cfc16593ca8837106c23342138a0216ec2de82132482147c006800f007a16e4245801890cf18a499545b98b7a16ec10985b9245616546d588671b4722ac51d889b176a2fa43fc4d918cf647e2433c21310cd24e628f8faf2565219e92085bd0b761b7e006800f0dbd0ad61c188668427384428085950b720a4c49c84970d1e084c00c82b5216a1c4c6c88da30706140400c8d79166622dc45c8cf90e6e4d726d1c91f12ae273c77884490a6a20c45db8aeb1656213ca2b8da29de339ec4e989cb1cb310c47848c969c2324e41098501003235e415a90b50e261a3c24b85b90b2a282c4ed89b105ae0ee419182cb1de63844224853510721f3c39b830f06223bac20081fb01ca271c0cb8621068e1e5636187949c23140400c868f1cb136462808213003224e415a90b51af2268c24b89cd0e2627f41c1868f07720b5c7918fc10fc135e63168d78856b140400c868f0b7616e415c82b51f5e3be4324478792f628a44828d9113b50a1e44e889b103a2ed42f085350f0e14e2109c5010b72084c14385951272125c03c82931a96302c35c889d113622948a88aeb1656295c67c8035288e116422b8b23172e44b46d1cb2313b63e2c28a8bb10b9e4e8c7a89189200d302e70889f0850f3bc4109828689a319749d49342850f46ac01a85010b2a16e41498939092e01e435c889b176a229467c8b9724a6295c4518d41050e28144768327077239bc3078da313c10a1e01a85010b2a16e41498939092e01e435c889b176a229467c8b9724a6295c44e8aeb164651f435c88a519f216547c5889b176a14e444e8aeb164600d4453873714ae228c6a08b550d1e125c149832707720b5c73780f101e6302c4e090e30afa0a1c50d94431d36192c9eb93d909e213448404c0b806a0df464f8eeb004a302c7ba51ab8a0216542dc82931272125c03c86b911362ed44528cf9172e494c453873714ae228c436889d16aa2d3c29a8a0511da24ac19383b905ae36dc73783111f16082c95889bb21c615f450185d90c224ccc14391aaa6672a7c6ab8837274648d2958c2d707720c9c1be807b05de3d7464f80a11eea1c6c33c8610a4a723844ea89cf0a6a14e419380f101e626042f082d914813bc649c84970b7214041098079052616544f889f71c2327344af88e91b230ee419382d70d82226c52b8e6f0622082c07880f313021ce2109c9390b72125c2ca82130e3242d415c929f1f5e192c22491510d7228244ec8a330a6a0e0c70886d884274ac449c850113f616e424b89d90d1e1654778884b10fe1f7c4038f8b1b2226bc99984490425364624b89d907721a3c1498eeb1b22271414390e28427)) (q (ReplayFast.packedGroup 6 0x27d46e8861108b23c22174c1a902660adc1098c1d05d2104c11282f30aba06a415b83dd0d722274453873711362ed452b88a3101a0a740b583b7064e4f245f28055056e0f740b5855d05ee06ac8e04be593aa274c77a89ca882704cc60e82b703520f7459a84910a1a0edc19386bd1136295c20982d71015203e2e686ae88270c9c35e889b14ae119c7d781fb223a0c544da80ed2122261c287948d28f61bbca0c830085d304cc60e82b703520f7459a847f02d614341db850111d2257c49389cd064e0b5c40789f70d82227444d8a571b660c44106820b01e2302c4c0859f1e122a1c30584130842432c1744b35a91a4a7253ac65d28d234cc179480f8a02273416b83270d7a226c52b880b9b6607ec8594055864e1ae444d8bb5093622745758b2314ae22941ae8e6f1e12083430780550a690d761dc83c1148e1d5c40a900685ef2bac591896f13aa0ee450d832715d644343e98e9b025e0b5c18880f10e4a19643c2812d06b90ba64fa842513bd06a609982b7035235ac6f341a982660adc17482f70266084c0d4868d1af906a640583db076e140417b8213056e04cc0d48cfb193a0034008800f11561f74016881f14760c9c6d1889d1146226c453859f15d635044368a570e6e14548868d7d0cea4144627480b85ee084c91342f782660adc1098d6b101648ac1ed82f69017084c0998a7510162d9438282f785ee49b2405c13314ea1a3433a880b04260adc0d486b9113a228c44d886d176a203c1ed8b351155203e10982b70352203c6bd8b359c9e2bac591800d0022003ca30849b10f6207c2ec941723f129d6109813314ea1c4432e91910c864f547e54a7584264eec099880b056e1ae444e8aeb114e1cdc44d829d0e222cd453a821323220edc5918bb50daa0d4c15b8ce32546003400885d91d36126c193887b103e2be488682cf21da3e3c1fd91350fb21bbc1348a66966b4eec0d48be51155202e15b850110161a34758480b84260adc28093bb14ea337a0d4cdef0d0e0f6c40581a9256919663a587470e460574078904a826704cc51644b9a21a2cac5758e9b0cb210ac395874b0ece30441888a7d01e2032a099ca070a0204cc35c88a70e6e229467c889b176a295c451886d1a82227457584b90e3227e4512829d164625cc51783272622126c5d88b35076e44348288c4f0cf61d5c43c8f711822447a627ce4f1fae44f488f4b3584261c3a25cc13326ae04cc38c821316d60adc25c47bb82a23d92304c27f04c904ce0998a2c891307bc1a182fa826704cc5038327144a1af444d8bb50912126e22c849a891314044fc86bd1136295c451886d144a157459a8deb1c9e122410683c10f75122644d8bb510f6228c6a088a5113a28944b9893b11fa291c3ab88150e3e3044244800b050e17943044b358a0227e435e889b176a21ec44e8a2512e624ec47e82130cea19ec5238763189e1c441db8b350c1e182c29d8309103912265758a2512e624ec47e927b143a20740058e9b0911313e35e889b176a228c6a0889d15d62d3c16794dd148218241434b358d82227457588a70e6e443444d8a57061e0c5416d80ed019631422dcc3f50bad125e8118b230d521a9c88790ec86db00d4018853b125504ce5168327026505763a9871d01e23162099cc9305ae05741b68213056e4a4c59a93df19260ee435e889b14ae36cc0fd85b90cea04cc62786bd1136295c6d988a70e6e228c6a0889d15d605ac24b413382d604cc35e889b14ae36cc45387371146350444e8aeb092f443424b4b35901619d459a4c9382ba275a627c62b189e41ec649933c826718ac627933d02662cc49ca9294992704cc5984b5184da0d7a1b6c36d1459126e2cf853486db14040ae821325260adc4fc92b302d624ec4b98a0713ae287419383b90d7a2274451889b114e2bac6a0880d14ae2ed439b8e9b221a0db45a84497877224ec47e89ad290e4944100931486db0b5c1dc8e1d16ae384214ec035006244a4495415d856e14041b683b707b6125c5b28705101612fc6498fc1069a05746bf849b13f50576025855722fe06940ae850f01fe0a727e0c5010746143495a81e915360ce417d8d3306a2508c3024d7f864e39dc44e889b114e2bac52b873713f24f2447e893b140e26b44e18d7f221a456c88e91ad04024e6a786c1a3131132f634892b295e33ff423e44d588622f2a24dca09138a32f44cb44978a02517a1b6c50f0a1a084c38886910cea1c3c15b850106da4cc46998b35027a2bc41bc8373038245ba1b6c2130e221a44286850f0cea140415b9245027a2bc41b68b3708fe126c24f8a2d13f205ac35c88a3168e35044068dad09aa014c24b44d5a0462d4450188f513ca13e478a859f089e13525a8c9e920462d4469e8f15089e281a779d05d086d2cd67d680110ff22e0435c84f90c56228c7868fb0892f4c34011816b13f21d0435c93c71136295c24b81970b9a065488380e5282a270a3a0c9eb0862287a24bc6b9064e227445188a5114e2bac4068cf90e6e36b42eb8ff909f23d4479689b6856f141c28082b70032084c28680890d263bcc83442b7892e0adc2838a088b77112469e449784261d043478d7d0a0e084c24b8741056e14047e082250b7627c44e78a03140a1ae4451832707720b5c44d8a57061e2c4c4d2880d0bb2459415789e109f234f4218847d2362) (ReplayFast.packedGroup 6 0x2882803cdf506293f7e36b8a369f8331544c644d98b5613627c1c3c506290a6614c810e9edf081422886790c2d3d965de83c516cf2d9c4604f098b36325a77cd0d91adb193c6b64ef58ce6209c4ff4eb1976e3452708c8ff1431379e4038bb511fd377e0df8d309ba3075432690709b7b11342288a4884432a7c354920904e2088491a4db3979a26fa6d1c0271edd367e31686cc99bb337452845cb976e23ea2e2c5c500aa172a6bfc6eb1af712ec2c6422780aa089a6b5c6b914651f163e28a0c94b702940a98a5a9a67036c699830103d2223e2818505111d34ce08f899b064a019c1bd909122ee28dc4ee908909fe140c28282d7141a362c2fd888f14fa18a40f487c70c022cac5bf411f97c2012c06d83470aaa46e408f4a8f864608145474d2783d2338c51589ef246e339e5068e7118f9338e280801899bf20a4575880d109a11f4649cffd0bad31fe4ff8673192631fc50c4c93936619cc4f78c9319a320a465ec51513fd324e6a08f310cea5234a214c7f936627bc51184f90a2a21747a48829146a28346a0880d1e6234f47a686750892266c8528635246e4af43214c4f83aa29a447380c30192432260ec3492295041660e83450692041260ec34506920c645798a18820b096c0824af393920b3c4cd89ff128e24240d18beb25fa2bcc4168aeb0b3a1f0c39b884d1eb23fe460194ac8ad7266c19281a301da25fc4a38909183a302c4ee8c1b0ad62b643e387cd0f9202e42cf85a3169e1dec3f68cf90fc6043429d8ff91d2e0ff43ab8a4713660dec0a9873f068a3bc40238303095211bc0e381ef0bea288a61fc2fd22f2036c146806a983b4224605c50104b51e5e2988e7118b5115610787970f3a1c7c03b859f08aa14d25ffc393059645b41fd4be587260f145df913711721ef43e4873705da457c8754bc785c24d6a5d2c05513a12cd63e4913695ef1c0c382819494eb427c30281f103d2098c258806a908f294c9b0480b82e23f7a01fc03f08f919ce4ff94b31445124691789ac86bb0c944cb428f8c5641ea0f2c327239a28ec44d8bb514ae228c436889d16560c9c8088b2b23be1d2c0f28c110d66115c81742138d261c2a0f2ca410bbe178432c807528550156283805503ca140400c828f0d0e39ec109850d06ba119a0f2c50703c90ade66889cc83cb079428080550426006414786870e1603ec6f7850d076e0adc2ae835d1b3e0f7423381851f5e187c31686c30d8a44cc025811d0026070c0df920f0c8636f4248864b1d5e30fc3398269128a2e92147c507051d1e1e2c788b28eeb1ef403d457d93fa273448189a2851f084c02a835d0a02015400c828f0c521434287933086bb140407d929300310a3e283850100aa084c147870b03ca19d41ae44138c5a30e21e5d2f926c90c361dc831b06190a3e28081e5051e19d402a835d81f64a6c9558881276d0a3e02a828f010e140400c82130e22063c286850f197e119c02586270c3e51ec36186c528ea36f45ff428f851e015428080fb056e0f72147c0550a02006415b8213197a1c420f2c50100aa006410987131b3a1c3c5b586870796062c147850703c90a3e3148f83108e4cf4013873083cb0f2c28080550032084c6ce86870e261c3c286850f00fe0a3c1ae8a67075207921aec50100aa00641098d9d0d0e1c4c38783cb0a1e143403f835d152a27e407d89d7009606ac0c2818f076e3abc3378a670b0a09a40708c7f06320d2c08b86c90c4607ec209933f27c226fa209cdb30f8e1f2c3e687c915d61e943f687e316463a6c28a902106da44343a3842b08621c7453789b68797140402a801904263674343871316d60adc959435d8a02015410987130032141c5b592ca851f1ba4376828f253906a66ef8c988267279c79889aa80f30ee494840558a0e084c09981a905e604cc0d482130a02015403c86870e160adc38c8def1f5a062c0c2850d0d0e2764504850113f62cd4248841307960d744e243cba1225234a218a5302d202e406a93a686bb0b5c18d83cb06b9104e53a8a1e87970df45aa82ef12ee24fc13b435d85ae1f1c405427795d62d5457b851480ab015409981a90ee9057616b8deb1c9e057438e820d079603c418b405584ee140402a81a9042615745e38ce7082608946a5915106ba276a13bc50100aa06a415b855d082609da25cc67b27cd09de5e38d4b19ce09dc1aec3270d7a227444d88a715d61f4c52b8bb50e6e2c8c1b6849b10f60b5c1dc8db327924434188820d0416291c07887810f0e3dfa13bc91f12ae276c89789d3147605ac2ec889d113621745958bb50866126c8b5835d07821d4c13b8de28827015409982130d0e35f21aec8e1123e255c4ed89d314760c9c44e889b114e31445758a570e6e12e428a42f78386085a02ac213026606a402a82f38d1a4ff2174c9b91fb2262a02ac0550352273c099821305ae0ba419386bd113a226c5aa8a571b6607ec9e782250afa4d0c4dd81c71a4d0ba602a8a030a0227c47bb89e080ab04cc10981a90a020ba43438225272e04cc174868703520bcc14e86750aba1ae444e8aeb16460d7416b889b176a21ec453873714ae0c9c1dc8db32792015477c820705ed0d7635c889b176a21ec52b88a310da229444e895713aa274c24d8e4f23f20d7452582db223d0bce28086b9114621b4343867511d2257c49389cd13ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x477c59986d70db609ec25587470efe111c8048409230d0ac663c8f8500aa25a40708fad0022003c006881f0fba00b41db82b1193a1ae444e8aeb16561fc464188950db6477c9ee86d70a2a0dec1ca84ab06e61d1c1e083c302421d4c265c56309961592641c0e11f5a320c08342b1990603847d6800f00220034158810711290ac60708fad18f23e148fb8327076e015415886bd114e1cdc4528cf9113a2d54008800f001a0b3c3ee802d1eb232fc1f483e72382175a65fcc791f0a01540708fad23ee0c9c1db82b10d7a227457585150842145c5aa8011001e0034167881f005a0bb413b81c728c2181459886690cba0e9c6fd4c83876e31e47c280550022003c0068c83112632fc8fb82b19f1e0044007800d05622cdc6d2814302b62e2265fc3c1078631e47c2857118f23e14008800f001a0b3c0708fad066601544b4881f0fba00b435e889d1136207452b8bb50bbe17845558a470e3e03c4a6f47b181c21ec47d64c83a3ee0edc1e083c319064aca158c00f001a3e3c158814300ca0e846fd4c8381c23eb463c8f850d72226c5da889d0fe22cac02a8969001e0044006803d103e1f74016851f1f5e22ac555875319060dec1ca839706e61d1c0908565094a1b5a641c0e10e5e3eb263cc0e11f5a31e435c427d84fa090a63cc011001e003464185a10b3645d491548bb813a49a2435caab17d2114c68b85ad1d3d219e10288558df211ac46086b310d520f645d86169067236c2d58ef68fd316ac69545718dbe22aa070c7f901c248ac2b888ab0fd242fc7c247e98ae222ac27c80e1245601544b4859718f223fa2b8c00f001a00440708571197e20f22b8c6df1f0a038491585a10ae11b7e00886de8ae3003c008800d1f6e3c3c37b40e1801e0034008803d09fe03842a987e910663ef4433862d0ae221527dec833001e003400887f909f213fc44a88ab1f7a20f431788410862434e6dc908d8a2a1944821c64f19bd3ef607088ab0aa6448444387f8906703842a991210ff24a2445588331f62221e194916e9067003c008800d0fd200dc7de47e981c2003c00680110ff213e42a9912109fe225436486c703464a243f4883d1872175c7c7884f1b0e2faa3f4c31901c2154c89087f922de22aa070c0e1001e0044006803d1ae2153494984ff112a165401b86cf0e2632743f485d1032e068c08e91208fd3213c4268d871656145c36d8bbf01720dec17e8f8e81c3003c008800d007a35c42a692930a0e13fc44a859501c21c4c3628703193a1fe464b8d85110e2134a308e2b165612649f540e1801e0044006803d1ae2153427f88950b2a0384869834522422f347c740e18632003c008800d007a35c42a6850709fe165401b8fb1059620cc44990431f1e0d2c0708117032e1fa484640e181c205940b186eca11b065c0d2915917e610040af908d1075410e007800d00220b2c01e8d710a9a141c2ca8cb32242068c2e888570e6e3a5c20183b723ee0dec59b90430dd920ce007800d00220b2c01e8d710a9a4a4c283896909fe22542ca881f0fba00b44198f8f196644840d185d1109e213442b8d8716561fc439b85170dae40448ef8b330ac62fec05e91fd248d20ce16582cf17fe2efc1c983b707860f0445988b522721c343de8d41019219d44195293802200340078507007a35c42e4854ca523165c62d528b99123faa944c00f0022003401e851f0c4549b61db911ca4a7019412c919aa3832fec7fc901d08054216929912d0032096c842916124a644b400c899913fa28dc4d88715157227b4510902f2381494e27f8df39be6282a74fc0f1150e185c30a867b1d3d49168178514a28b451416b89daa48326dc4c48ee10e2644644f65235a482154c91a8ee0a4832ae44f28513246a23944ad8923136e27bc77085530d9618b44d084811396096c4f1859b14c30cbc16581d5078a2ef41678c951182404c0fe885f0f7a1ed41c78391202e0bc42ed8a609dc327bc4db851313123b8412d89e30b362f3291ad44913d135ee6e68d7a899b32cc20986070a6213344f28a23132226a427c859b0082325c427884d1aea1fc47a6847b0abe10b421184c908be483e73e87fe9d3b031428b44cd99661334218920f0a2a266c575859b1d391336659898913de166c62a859b1246256c427884d1096361c56e85150a2e10ac26686f6a41f10c427c851510522bac406884d1e9a3c244d951c189f247fc7a688111aea1cdc4418e970dea3cc28dcc9f32363361450b51439cf6450c31151ab896e0c0497c852d0b19464601381670c0a12dc20b928b00d546264b3805512fd000e00180a30aca158c8c3c4cb090d45e66f38d82a2df0b2c27c80410346175c42788510f4635d46a08c5f08f6183c7f742359cf6118c3148fed037e08d448a510f9322443c507516b9a0e26426d5c3811b55459651b859b142d457e84a86409be737cc4cc5151941a328c7e0513d8f2e266a89bd2d124e2461a01dc50d0a1e00ec1088d309be728dc9428df2a077366c4e74f2b933226c450b89ed1416068c683804101da40ea6f9c3c51be53aae02081a30eee1f246ba810d22ba11ec7a68f2b01ce101c7554f7d9efa3faa897c84b15ba3faa896c999146e285c887c1a30b3634166828feaa20f145c4fc50cb86ee0dc40c59166a1130f1484450c99cde4bd418a50b3927a2802817c9ed0862) (q (ReplayFast.packedGroup 6 0x2b74451886d001e0044006881f0fba00b410283c522ba0c5487586b305b62ef410186f90c2a05f43418a470e3e11343fc4203970e1a04267861683d703847d681eb0d7e2274008800f001a080c4208207193a2d3c59f8011001e00340708203108217641038c9d103a0b3c7c78b4f006e3ec47dd8b2b15d6207c3ee802d038e072c148889518ca32da148c5170cae145421585ed14b61b72103cb550022003c0068203108203847d680371f62081c7c78337059e1afc0ea82ed1146226c3d28a57040a44741f3822a840f081c01b8fb101c23eb46a3889b14ae0a440708fad006e3ec40068011001e0cf46db883b07460ce465b80b918a22252148c011001e080c01b8fb101c23eb46a388a31a82015447b81f500d21264959864510061fe2101c0371f6203847d68011001e003414888950d7222744518aeb0f4a080c44982b10656081428b80b9079a0ce40e390ce879b003c008800d0522225402a803701c23eb442e84210406224c959865d069e181424c806903e50d3e32e8fe485630044006800f107603847d680370ada3ec2101c0e11f5a00dc7d8800f0022003414888950d72226c52b889d0fe22cac575805512d2207c3ee802d0a2e1b6c36b885d02a609ec2558721040620ec19582051cde0d5c26583cc8407003c008800d0522225402a896901c23eb401b8fb10d72227459586db15d6145c0a986d704f61f7440f885d09561d1c223877f0e961fdc451886d0fe217941a99009081210dc7b7848682f7226c52b82050656228c43686130d660c4c187817b0bbe185c0ff8bb50f4a347c07680f113021c7480c8202852300dc7d880e11f5a0cf4360889b176a1fe402a896911fe041a023caeb1ed500de0078011001a00f428f803728c248fc45581eb01c23eb435e85511136295c02380e11f5a0ac488e820b041a50545da8c791f0a0044007800d00aa25a440f87dd22b603c44c088fa808f147c0078011001a00f401b9461247e22ac7c781ef008e22540708fad0d72226c5da87f91ab6448468a834e83d703841938fac806f00dc64e80e11f5a1ae444e8b2b0dae00dc3268c9c806f03847d6800f002200341588c791f0a01544b4821f103e1f7401686b9113a228c44d8b4f1a82295c5da81eb05220ccc16780370dde192c2a88597119623ec88e90ff22b603c4904937d08a915460078011001a011c44a834f89fe48aa0fbc289059900de008800f001a0a4416780e11f5a0ccc17086b9114e1cdc44d8bb514ae22745aa85e5056200dc28f837b03ee42b417783fb07fa0bb4121823f01720b140e7834f032e0044007800d059e03847d68333008e2254158821f103e00dc3ee802d1ae2045c3188551223a50544058607245603c422a429181c23eb4007800d00221ae44538737008e225401b8d711f1e0a441bd857122420d0c06c8c29022915c60708fad05623e92148cf8f03d61bbc103d135256507ae007800d0022011c44a8dc5040e3e3c0f583a904d3149c1804207801e00440068047112a37140708fad0d72229c39b889d0fa62d54158820704d21b842b88291107515c663c8f850022003c0068055008e22542c384991b8a535c9594269840e0044007800d008e22542c48e252565081e63c8f850022003c00682cf01c23eb41998047112a16240d28dc50d72229c39b889d16aa0ac401b8d7106f61b941d282ef1c9602e4890811707ba15442e2870e808f0044006800f008e20ec16b8c791f0a01544b480e11f5a0c9c10382b1103e1f7401686bd113a226c5758b2b0fe2207452b85152896158c2af86df081639bc23f84a3115606e42ec8ed928c24acc134865d04c5011e0708fad064e081c63c8f8500aa25a410f8011001e00343ee802d06a615c416782db05b2314435e80b9113a22945758b2b0fe21dec28a87b10ac6157c420814b081210c460887250e3a1e0c3b3873b0256032c023819902ea04322b8c0110ae23e3c0708fad064e081c007800d18a21af405c889d16561ec442090e911260e8c95b943c8f633e3c0f7833928760c022b8c0e11f5a15c43b98c9c8ae331e47c285710daa31e47c2835301c23eb4193820700aa25a41588011001e003440f87dd005a1ec47ac8bd1113a229c42e87f1103a1cdc2af840b0bc2176464f84a3197e5362103c00f0022003463c8f8500aa25a40708fad0562207c3ee832718a21af444e889b15d6295c28a82071076297c16b8e6f02fa028440e86df081622ac2cc8a4a840f03847d683270d7a229c39b889b14ae22745aa8c510172003c008800d1906224c15883531b4a0ff41fd814f02e6081c41b807b1f1e0e8c695420798f23e1402a896901c23eb457585150fe20c9c1588011001e003440f87dd005a37ec10387470e961dfc3a990091c0e10246084dfb98f23e1402a859912d136961a980e11f5a0c9c35e88a70e6e314405c8da518f23e1402a896901c23eb41938c5102a61af444e889b14ae320c1588011001e003440f87dd005a32fc2cc82069b4b0dec158838f04e63e3c2008d2ba56e068c890420795d614543f88f710946159480480a302f21e0c3c08723148e3044103830e997f0c9c62881530d7a227457585151136295c40f87dd005a1f643a382cf223a3dcc40e81b908161c72641cc791f0a01544b480e11f5a0044007800d103e1f7435c889d15d62cac3f885170a2a) (ReplayFast.packedGroup 6 0x7b44fb89f9108222564ef89f313e2224e87e8ced17d1210607d81ed13e63a0c4258add1fd627fc6818cfb0e1e1c34347831e86db0e4487641ed81f616540f689f30b36165c4ff89f10e1e33ec68189f883db165407d858b007207b4385870f0cea0af41db83db001a12fc348868d11263a4c420836d112a263c2cb898c912b53b474785150862278c2cb89e086db208c414882d154a295c5da8a7f1a8220343e1899529da3a3c1b694631e962894167831b17fa536c56584b91eb243d2420c1011081224e86a8841a94a20b4575877d0e6e213441d899515d230b40d18b91006205f42008e4b0bae3fe41398d189077261468589b683db03ec2c580391ce207b44e490d513362fac575884d106727bc685899a83db03ec2c580390b3639c44de85a70b4a0c6c16783c513c624bc4b388f109f207b41a4898f018e068c6ff8d0916c60e4442b842d1aed07b64f186cf1bca154c88781ed131d207e4db8be91375200e1678bf88ff3169c54447dd945626cc6db89dc8f632edc6c3851726911cc65f386d6818b086ca0940098a2e14548ee80c5017a002236fc26106ed1b7681a86d68d07177c40e4285838a0dc40fd926c84fb0a140428b3c83bf077c13e93368caf18042ff81f1087e01aa322d387001918ee14681f48c6318ac8d145fd8d0e0f347d745fb81121a248df4571896642542b845818b3627ba287ca230b36283a11bd14111e9020e30f82370c4d0206287850d00ff01fc0418081001915c631d861e8ab714bc27f855a8adb22745958fde8a4f275460d89928053282c4c689bb134a2efc0148f908a3f0b5c4e744cb91a22ab446d44798b562ee446843cd92a219221e5c0550796190c32090fb00d242521e5c0550cbe198484a90fb0c910c7e2e085bf00590c26018803319890ac6316848085571e944068c5f1c6611e2148c65d0dd217fc25b873085070b841be82ed0506539c9c44283863e27d2134d2970e1a139438742479b8a149c8f74207828a069c0b440398072141410380390162091a110c4311311081e103803900260f341d18221050609a47e5865d002a02c417e86c517aa17fa141c0b7007109a61d18377274a019403482830b1a2e22123c2070072004c1d18e3100d201942c691b28443141401c4207879a1c4c60540df98b6265201cc3cd0e2600e41d182691712192c103824704420bec17e80df292e37341bb83730c7a098428f83b7038e03ec15586c30a12107430f82908557071c2b68509052309fc1488a01141a280c8358fea852309fc738829118b6266a148cd9b1322263c64785d9232619dc184883284ff264c1488a2a84430f34123820701f609a45c4864b0e2600e41d182e106320d14362827f06024d9405c9497028e37341bb918306e618f41308217076e188428f85090bf608844c982919b362812110ce71177a2304461885f1b0e1ddc6ba8bb71a82514c5c894632692323c74d8677044109fe1d1828d11ee07d48be837721960a4400b818b00ce37341f1864901121262123c24704d22e24334865d0746081c1e68039292e4e9400b808d03d21b1454d4247874653441348b890cba081c07d83cd0e260bf419c86c503d2147c284841d1ce2450c5128a31205223045db89e917d2281a103c26917120f341d182071662199c06d8c3f06721b1c2fe852e840f09fc1348b890796091c15583cd1712192c38984cb09fe1404103850305621b146988a3124f628948138a070aa329544f444cb94a6198c06d844285570e8c15981c31c4238c406d8a52848f0f34155803907461b1c36182fb187e01240e088f70cc60994159824687970f341348b89074645f41bb818b07960bf4280912487970ddc0c586c70a06140489290df0a5d09fe1348b8900ca0a0c280829084d30f34389803907461b842b885810796371413f826887970f2c0e0827f0a3e15440b284cb05fa1b1420c85fe8aa3037c03582fd1c6212dc36285fe879b0e8c3768551079a01542b8c57f04b515461d186eb0dda12ec04c801309963894035907d015e46da265c0651e2d0f361d186eb0dda12ec04c85810506371403583cb02ca0704718403987460d1c84d82fb05fa03ec06a80cf052209fc03580390dd612ec376403987460d1c17e80cf05f6426c07d80d50522070428f827f00d61c4c26580391ce21544042826514a6123c32086750dee0e8c1a382fd01aa426c07d80cf05220bec0e08713007239c41e6456da2962c8447b45518286460c1f183728a3f020c040807f01c100e61a382fd019e426c07d85530a12020c03f85c90071132e38983a3068e0bec84d80fb05fa03540678291038248dc265429187460a42265c713068e0e8c84d80fb143227fc50684cb0e260e8c1a382fd019e035484d80fb05f628c45298b890b02163425b88f70bfe18a469344cba9a2288c4f7844d89f23d221f3cbb30a2d0f364628cf91182361c1d1834705fa02e42e7851727210ac61d182fb05fa246447b80db052347cc8be420787460d146a7932d05fa30fc06980db0cc641f40a18085031609948be420391ee0bea04cc3a30dd61bb45588b310cd2056c97c81e9274900f6698841d0c4500464e589e115b22622007c0991ec23d32006cc791f0a003c008800d007a00b449c88aa83d740443904037a7461452016c0e11f5a00dc7d8833d03d63e14360889b14ae))) (q (q (ReplayFast.packedGroup 6 0x3bf43754bb98f922ee2710c6eb0dda2cc42fc92f89bf746ac3774a75813219748618ab1000e059c53a4db38cd2531a6d2c449247d35de78d9143122a118495c4d7398f21424a604d718e2634d6387870d290a13942e246b593464c3c35a40d19a62034409a937506e534c61a3921a9a57197455886e902ce01ac14591911ea5349e3239339119247ec0f68fca99bb33747984d238c5a2ce268fc6630dd22a3425b834e9a33429c6854ced89c206440064ce7802e34c2447ca3714321b5c66490fc8713277427f888f141a339c5f081e313364d0c3008a370c960e246b98d1899cf277428082d105c226cc6768a37071234543258ce70c06071c68c88b30f7a0bb418c83350da215544cd4d198db228da673c52119cd34562ff86012672232467dd0c509be190a676c65d268617fc99c88c9218a137c3364573944633b4280888f19f615cc3e08a368ae714044478cfb063215ca67dc2610bfe32dc862917a8ae70e4c325909f149a22e439b8573076e37a40ac92c499db0c645118be1133613fc4478a0d04c2078c07693430c02071451b864b03f60e4c8f48cc499cf40343654cd189c6188c69892b925ad25d633c93c30d4d07ae3f188b320a2477c0f5493d927a25d2214c71f08521c8265fc2d7211639ba65bc64309be191a652c6891c8531fe63f808904be0dc415e8ca38a12141c640c6430c9212cc24c4c7f99020bec17e88f718fe0dda640cc8104c231e2640c37106ee32740c588cf001a16fc3468d030d8e153426d864898ff055c8c047098e122ef263cc50b0a1201fa605c5350a76165c49e4b798aaa0d1c06c811a855b27bc4e4851309f20ab4852862d0c5226cc3398cd11a82363c518864b18fd0ab627c85130092266c685884f109a21443d18d751a820ab43398c0e855b27243148b7113660a3c1a281ef0cd2092415682cc96e30b2c6c7864b001d15ae2b58e7095e7006467340a98bb210ac2198023191a2dc433b8b790f6a4bfc37b81b7117e1fc42b1855f0152132474c4a71909e21346c38a7094b70b1433d8fef154e22021b6d1b9141d07b607d858b007207b4389836d137a27242cd8ca31e710db607d858b007207b41b68a5b0e262bcc6058c7917d632944c44c799902208a579ca1913360cc45794c0b8b36302c4c74c759a16278a605c0c70b360cc40d1892f11e2169c1e282cf1bfe0e441c78517105a2bac39b884d1ff252b252dc36d103203ec2c581ed0e26087c1a485531c1a452c52d850f1816166c4f18a11184719dc27c84310bb2423483b4c0b93de28ac3398a7b09f217645348db903ae410a52dc0fb14b627bc77a8d0e94b7296c4f18a11141e19dc27c8431104e308a52dc53114b62ef25b4c9e71cb2286a52dc8bf0fe2157c4628cf91182323464b892311ca27944f385d916f241743da84c9081a0b54a1a436d903203ec2c581ed0e26249c4af88e913e627fc2cd836d0692154c4ef93911c1a452c4fa89f70bb219dc63a8b690dee066c0d088c31a823d2c78a436d81f627cc2c581ed0e2627fc897898b0662068c2cd88e912be249c5fa84f709e20f147f58f65118e03a439b8e4b06da100240cc0fb0b1607b438980391ce2206497e8cb714b627c462d898a94b739c452d8c0b06a631e485e4cb7930a366c4dd481981f6162c0f687131ce200e440c89bd13923d0c7f54c29940230a485c89e0993b0ddc1b8818b07c5323e33b90da903303ec2c581ed0e2639c440c89f313fe3fac4628cf91d05320e258909498f3448c46088bf118a361c5db87f119f2145453790e5185b158c2af91171761206607d81ed0b161c4c73882cf103223c44b38a0114320c6c89183c5185a2bac5aa85151782230446288c70f922edc67c87370a6a439464b91170b9e327c2618e6d247a1172616c8bf0df5206607d81ed0b161c4c0808e711032213445f8feb1f4d30a67f58a0c90330b3c07d858b03da1c4c73887f1103223b44958a0d06363d9440e85630abe3254053817501ea10440dc8ec290330d4c07d81ed0b161c4c73888189513128c2048747088e121c27884c91a6a39a240cc31b15d63cb4537851516461fc4167881d0ac6157c20584a31762213c3e48bb722b60c2429a812b1512113c40c4bb19762173c09584c1103130464dd8c0b979a26325fcc2cf1fd64a2c8918f65118222fc759842b01e22edc2188e80977323047f54a7f8ab21b2a420c7511cb23b823a8cdb3132107b642081ed01f6162c01c8a7f17f243543a889c1136e31f44dd4751a1aa0d241678c0b12b6248c47289e713c627843a8831b13de448ca7689e517721f1c426915b1cd230442e84bb995d62ab45dc8516982313dc27890ed0fc221a44408ad909720fa47a886511975302e6f28e59140631f450d4bf9908207b407d858b00722fe45e689b71cb236cc317829113852fe64c48c97109e361c4ca8a7b132218bc77f4751859e3fac3a88eb29773192c691827695b31f1c418931b24d52ab65a78aeb29c129fe3168d9f0d960d2453f855895131fc440e8563081604ac3c187f71de61c8a53fc0fb0b16367c1a4884103da00e44b492fd078a1bec4628cf9192e48d252dc9bd179a263a4b4cb6d123224e61ed83d9001924665b68918908307b407d89f3108218b46cf86cb06921564741884b15ba3fac4ff8b6d19f624663878e5d11571704006484181f6) (ReplayFast.packedGroup 6 0x342c20b884f10a23c5c4ce4007801e13fc2838b930d32001c3a8846913164e444f9900d034611be89785d488d319bc21890e1131d001e28384ff001e2e4c2348417000d11a6234846f13fd11a63e188970b3611a48b2489791de21064128bbe8f8740344fe8e8319922efa337c59b1081001e00784ff0a120d3c3378007153519be27f800f1726141c0e3866f0d3327fc4cd90f517d519be11d89f9294642b4411882d15ba1fac3e182f506f60df487a898f224e261a2a0cbe7177d11be4cd8fb916f62faa234d119131d00264a9891b11ba26144de89b9136e27244e3859b18aa213c4268d87165600241ca86da85cf08844c842b7a81e28a213ed281133508ee11d9279130908ee198833b1339077e55489c281f33f647758982815b35ec337400f89fe02b40ef90a718f203e413e83b704764a8c68182b70d6649ec20b800e856f02b427f8c7901f209f411d92a31a06270c1678e52847713fc056850703be429c63c80f904fa0edc75792972032192c173823b131626e44e68fd908d2365a11dd0a704760adc234c5d9291e26444f2837d1a310ade15b90a685cf31e427f80ad01f209f41a7913b19e6150438542b79d5e08ec57c82b710963a9441d42b79312419c4c8423b93a636e44e541df815a03e427f90a7076e31e40d5823b03bd09f638981df214e1c4c1db81ab0477361c574823b12a6246c46e8985137226dc4e38d19072a002211dc7c90f7a361c1678bfd061229e411d839300f60bbc5df80a10f6a22e438d8737106d08ee4cc8beb13f903e627f80f90b7e1c3c911871321ae077e42788b310762efc9c140f9815a13fc283850b0a1231e4234823b0e1e1c4438981df0a9a039407c88cf290a4b140fb935b116622dc3bb87c919f220ec60c949883ef0b9c4cc41df8cea1c4c02486c70d8611bc34c81df04fa51ec0e1824903ee0b3432380690931077e10d90a7128a077c335809b038e071454d8261056d19ae4ce898522de26da04dc393013511be36186c70e2619d402480850d1e396c59e81c708de25140ef446f8d86429c4e185c124822654063833108de290a2e0c9a31316277c841916e847731e42a085c1001a19ac38686cb0d9e396c11d834a8cd713fc2e085950e0619ac4e1889713f123be4cc89c7179a27f244bcbcd132919ae63c826719451276346868f0019077e4cc89c713fa458c4f680c708dd02b6056891920a619ac0ef871309fe142c284834b093a18a45908a9b0a864d3a335c50b0a1215242e08703126112768b187111bde19d44d6929b0dae23bc45a41df815a246427f85070e26162c829809d0092142463c862d24b62a5410881df088a150c2a49079229641a46f78a9906320b3424e866b048612f40e3889700d625e4098837892f328bc6d48caa815b31e4056870512f2084483c4979815a1c1477084ff0e261c1c2858c7906962c848b182b725460f6c23280f90a990ade9ad88b3116e361c3de8cf910762ba482682b712f240a2770c6c30a86187a056c0ad06961b3c2a0944912d21c2c33a8507015a13fc1a586cd0c5227e491a8ee11f7b19bc6bd90189dc3458c94d9024815b31e431680ad1529394e57c88232159003e4fc89ad132a270c19a8beb1a4a29e2003c34f0c5231e427f8007001e192c2838b931462409c27c86a71f7a21fa007cc7909fe003c003c08d03d21b140034dbf95fe1e9a007c4ff0c520d3c20b90a71726003c4ca4b939dc2277a007d36f135a13e41658f3111061e8c6ba800e869f105c32e8d270c5213fc00c8e531a3e1c4c63c85090a16016c9698fc5119232dc32184990d3a019c2588085057a050c962949280b7142463c865d069e45ec02d8bd51b7e3f2a4a6c65d129a0d3c5c986409ca713fc6938a750d8a023463c4d27882e13fc21dc65d0bfe4d0c9cb92d300723f8a20bc4ff0c5e2ce483590db0092394c06e865d268617fc21d84171a4d394e27f8b6393f218bc59c906b00920374729446f834613e46858b63109e21443bb8ba908de043a853c99313ee279c85390f59732342a874c62f1672473a729d3f9132a270c5f58aeb109a394a86dc4ff0c5e142c92c807ea1af361c856d4a513f1429e4c98beb138142363898968a0ef16647bf506b89fe496c63c504d939a261c5f589b4a08742d46b3903f832609a42e250358eee0432814c9911306243c4c24bdf88a62f7c5f450198dd636fc7194bb9877232fa35acbb90d6940362cd89f29fcb26844d28be913553ad650189cf1376269475a8a049fbf27d44e689a313ee3ad44dc4fcfa112273c4c689bb207e2ef27decadd1f4d3eee1df89d09f6f26f446889ba9f631c340c9870a8ea3143c3a889f49f5b277416889c89f4f3fac5094fa5868a0bf27c8d3690ab13e3e50285ab14213e16165904c9ec30dec7e786da836f178440e81b70c290886110898a9e3f0eec1de837f2451134632e8fc509a237ea77ec3bf18663bec80247358e6a342a68cc1a3064a3462749c86121f935fe6bf86ec9a5726ec74985a100aa272268fcd1f1a550a261a281ef051e09241448efc9e2f1e8c6ba8d4116e13c3e7358c789dfb07bc86b4e21802e5302003ce2107562cc400386049def261c4cf89cb128a45ba779c59b18f53b0e6db8a109d334ce493890c49d0307bc1478b310dc63c7a736c1930b8939761d58b309c8718bc61c4e338dd2)) (q (ReplayFast.packedGroup 6 0x316c50244e789ce26348b789a489cf47845f441a793c2316c4c440d1834e197c15b88af09fa45dc5368d8b0232427c32e869b07b60f643838f47001a18fc2c580d100fe107420f84e6834f0adc457865d0cbe45dc53685571b16046484f864b0e1a1c2c34d83db07b216547a381a7001a31e431f84dd0b1619246dd836f02d202e43d88b1c94db1a3c346863d01c20f6c1b848af8aae362c15b88af1f861b1418c865f023209a469c865d0c9629b45ac870d0e1619240c98266915f155c6c58119213e197432588af06322d640f48e211cbe13fc1bd92d915c24302677d35113952d6663c8f2b0dae22cc570c7c9176e15d47fd852708a6302a536c1190cba192c33a868f0c7a086c5708c791e561b5c4598a6d11692b860f481c494ff27f44e69225131525264118d8714ae22cc8cb86d7231d22be2ab86d122e631e42ac863f8a0a140c03f4557856e362c84f865f0cba192c71f80d5068e34c47e1940d0da22bf408f8f9106f602d496c80ff12921b5c0c788b3116a1c443e48d410cea22ba15bc2b70cbe45dc53f8c791c7e046484f865d0c9618fc1db8df31ce2155c89e91508c7f37cc73885c30c960dcc1b881350262097c31f863d00fe038420e84e70dae13a47af4a7f84c207a46f492a5193929b63e48d41115f309c2ba42b78cba192c38a8e43056d1fa62cd898e89f728dc5058a29142e1fa44f642b7a11213ec15b86d7275622e439b86771f5627522c9c6771f1d155e53692a0856f28a48c78c91056d046608c8ce302321404314850700aa197438a8c1d14fd04662ab80550232192c2838cef146a276493b8f208aaf015432e8119146e28cc4ed832708da141c9424389946e4cd4570434d8e2a2ae214fd285053e282a0d6c9dd139642fc4e7413f8712272208cc119026f140407d4119823216543258137027e1b5c4568add00aa28d49d986fa827f33bc09bcdd10cba046484f8a33026e14044fe41379286015451b89c7120a16540a3813706421af444d88a515ba295c67c918b059e17442e7880b203904de2ca897b1286015451b8905028e0ccc35e88a70e6e226c52b8add113a2d541e282cf00f6462c88e8ab707fa327c0d6819b1ee904666e8909f026e015432e864b0a0204fc04092c50dbe09841db837b02c6057c2838593141628cc942832716b203941a685931be6155c08c45938b2628d495d8ce88b2737c487b92da869b0c641a681e3038a07ec2c986bd146635dc4e24593913a226c52b88af0b2628da6e8d09f026e197c8bb86df010117f646985fc9b53497c92e43d587aa387437f4d978ffa1172609c32b1146226c0bd886d14ae2ed48d08c1301e61acc7728b571c3a1d5a2a0c32307260b3c5df854119fa22cc06480c31b0e1ed48ee85df1f2533562d58fa311a1199628185871b8a19949918257196e126260bc04b16f32de41a3855519aa060c60b4d7b8aaa1b4221ccf8d0872437c3204d77966a44721d2cd0d074a29946e286e89a1b1bb42c48e2487570eac17e4cc9859e075457c92c88c8b1a1c85a8d6720863ec41ec86450b8a137454b4c1d957253b43148555060a35dc7608cd097cf0e4c1678cfc97531c4c3654b938aa61c541f54b7b802e118c8a143b183260ec2446c5d911192cf606c90ba955306842ea4a998e2a3ca2521c3c5139128f62aa8c1c92f31c5461c494d80aa1c52498c99513f23a944e1425b8a0e096a477c9b31d4227ba12dc0550a02096c51889d71d96281c2d08ebe91cf40ec4c348cf8b2a47fa413c34514792066231861e8f870d246cf42138e1e2dac10983db00191f0668685d48cd347b46e2866922a91efe20b881923d916f64418d410f92383c2de46b593d2138e79889ac80b7001c2a984ff0a0e142c2848c790e26138c3df805b13fe27cc4dc89f7059e1ad23dfc9e313de26dc4d0858113ce0c6c1678f3280b7141c38984ff0a1e141c003871318f2142428584ff0aa6138c02d89bd143228444d3866d86364c0a02dc71318f21424285850709fe001c2a984e30bca1efc2ca859b258228c43e0805b129a098465b84990a9a19b403380f722ce050c96247bf89fe325c426884b0fe22b742af8feb08fe016c518469b8572086a2dec82910a2145c2eb80b922ad138e0d587150b7a18a45908a9b08760c64a3d8d4d09c6188c33a869b08920a4c3e189c9136627fc50c89ef1212251c4bf82cf059613e45d488290f7e1f944288f2d14de25845fd9077192d1f0e3148a9b28f6353433a87c3104e269c1e28e411e611f0e3148a9b038e26dc4d082cf05960f14809814906f61f0c4e548278b36239a2dec8cf0a1e277c4f989b9134627d47f5831b059e075416583c51186404c97889f91a820dec1308c25219616f2287c8cf104e2794507850f11cf42e47f548279c2a239c41389bd1efa26da473c9a11efa269a413c827124623944ad89e30b022982413c1d505961d441c88431104e239c9458a691106007c061892f12ce3be461248cf939226cc4ff89ef1212251c4bf867314463bd418e82cb03aa220c4738a69184a03240618ef8912f385c51b48678c0e26744e48f87078a219a3e1c629153651ec0e090cb1a991d4616783c520251a661978a4f07263744459466f838e2a6a234cc79152a150c8a540098c5e4962003c00f09fe31e40d58507000e26144de89b9136e272400484f90cde) (ReplayFast.packedGroup 6 0x5f6325865d213e051c08c8a330d72228c6a0889b15ba150452b897b12862414164874f0f66130433c90ed098616540bf817d06c6183c8ed43638cba37b41db82c9058a228c436889d0fa6046450b81b7049e17dc4ed812706c60fc42d645f79136295c451886d113a0c9c68e81fb0c16207416789c71e8e31e2260c65d12f6250c482909f028e17943258a330232285c164874b098243b42ce865d12f6250c482909f028e17943258a330232285c164874b098243b4261c6b9114a33e488044c18d72228c6a086a70fee22743f884ef098a13042618ad70bc2177c2b384370e46028c5e54541942e25ec4a18905146e4cd41c490450a821aa2285c42d10b90a161bd889b14ae1974330865f0b5a142c284807f03c61b7c1308695050a0c044e345ad9136295c451886d13b6451452f860f0c1651722c9c4ff0a5115ce253885c8a53197427d8a330232141419386c111362ed499045258b5a446a27dc64b0cba427c0a3811901a203141d784fb0a4327dc4f989f10b2e225227dc4fb0a0a1b5c45988b5116e361c6a08cf90a2e007c29293c10b46165c2cf892f0a42278a292ca0112c624ac4f0859d0b3214868ee90ed1849141650b8597141513ee27d86d7163913ee58e88b719f222cc2f28c97176e361c4f08c01136e23944f389231e9e0b3c7048a6f21ca178476443af801e18bc59c80d1000d0b36391824387821d5a103c59715c22edc42790fd16b105564e89291130d0316007862f01a20464330909f0cba192c27f85050a062f8403f81e30c06108429085290a4a383418c80c502aa28a44f68999141613e422980ed158905560aa89bd13764a444c24155809205541d79359040e1b6404288b3059a1f2412181fb198a4bd41dc90c882ab0554130868d1bae07141db81fb149a4ec445940c5801e18bc282850300fe078c30185211c1a2f8427f80d10232197432585e509f603144e4813f8ae604fa062c59313760f1406245938b2616ac49e89bc8b272ef44608bb715c112064de848113a115061e490ec87c326243f48c968053269c97b8a10801f197408c800f01a2192c01483e1148602ec2a08a4d116a350447745418cba003c325811901a200a41e283e1a6124c9470a80c510ce2702062ca4d072622b46f88add0df213fc2c9402980524c2406289c9136603fe18e8bfe818b4c2470a93ab1f0e19dc1678be5135500a601480bb878a28da014c3c5128e24244bf8a2b139226cc4ff82cf24660f0c02f83c11c12030c33c8eb6801f034432e864b01fe02ec0628eaf001e1b4418c857d12924c0466c935926f633f2007c0c50176197408c80ff01a2427c0a3864b1d5e4c0466c8029001e14c41f040c5922a17e4062854087c317dc1f040c58a1203121f0c9c107c229346ec92308bef040436b88b3116a22dc45c8d870f7a1f246ba8d4119f21cdc6d68e15157a17dc87f89b7134225841658edc8bef4f0427c8c27184a363c2e785d70cf20fbc4ce89a7134616747e44541922a02ec07f80d10232427c0a3865d0c9600a62a086c5005219ac6dd85f7214d19ae3358b1c8053282c33580288a831b3c89d831912de282c50289bb0a8227c24b7c04b12de269c4de89f31422383c4f1496f8b2e30040118c7d145225bc4e089ab1a722a2436e4c7d8046165c44a8b1d1c2e31f436e89b71342256c544c1d1151130066008d889b7f36fc11540c58a1631e4a2880c482ab004c00b945101c24a8c0aa491581a202ec368834b0632197407f864b122a005c54d81c71c2e37423c3c9bd142e1e1c5264e17809634e44e38a29136227b4707c2cf040a0b2c27c85bd184934e636b88b3116a1ef46a0807d1a7137464fe8be71371245648a84191e35362651489c113ee36245264c01912a2c7428a88231b0e2ed44598a4d103d02ee06880bb0aa6003a18fc31f1802038205dc0ff01a2046432e864b1ba227f405d89f09ba32c7405d8a05137615064d288ed12c624ac2a089e08177144405d4be98cea444a58eca29142e282c69b89ec817702ec2cb86d7116622d445c8d87176e350439b8fe526923e14165832f0a2a0e4c65d84210d863c6a335c66b134a278436b8a4585962912335c04b0cd602ee4d389bd0176278a522cdd9184919ae2cb86d711662edc3d888cb0172039408d45f7847619ac5268393116622dc45c8d8719f21cdc9aa8beb131e43f44c4418f834626620b0cbe913c5055609892c481ff13fc068865d0c9603fc50589bb134a278405dc4f90176363a07fc65d213e04640688a450096192c0aa8b1d01ca03fc0b088b32602391c66c40ffa4ca1414281807f01fe063c9624161976e1f2446589a7142236dc4e841558cba427c08c80d1148a155406b864b032e05840af81550a5e17dc21e85050da201fc18c86df260233649ac86d9116622d445c87c9176e350439b857506ca23fc27c8d8f134d291632580291b7637445ac8597134e2844522898e9ba32b844188835165635045268d399f0a26725acc9e32522262258ec0d70aaa045a570d3290a722fa4076898894db2a5c31f48af928a1f245db8ffb17d2149a2e0c3b9244a260a2abc3b9244914762e089f689fb282c273ca050a3a273a15bc1e91e8e39ac952821a81a322bc15b865f22ee29b42ab8d8b0232198432e864b01a20dcc6f487110d2a31e42ca82fd06323cac0d384e71326)))) (q (q (q (ReplayFast.packedGroup 6 0x10c49458d158a0e27425fcc155139a273c4e58bf909f2274c7a4843113a2145402a8aeb1a7227725fcc155139a273c5ac89db035a238448f9397183a096c38989d11ce22fe44ee4b598daa34544e98d8d0d32267c4e982e116b206b269cc84d1a01345616782e102aa27349ac8c6786361b6c618ccfd1166071c6334c01846a35325e3cd0b123b0aac428415582aa261c27f879f9802273a0aac9cb035a28f44cf8155136a0c74757879f13b61a649ac8cfd177e274c0e388b50c5218046a08d928f3f06b451e879f13ba1c4c4eb94490c891e7e4e581ad147a05545e389d70f3e18a432e85011a291e7e1e281ad147a267c1658155136a0c7475788e112ae247c4e98e030a520e3c28089d11fd6166c46188c7192a350439b82010ea105560d681550ebb28f460b42078596081c3d0879f0f4a2cac56e87e50dae38d455b91ad20ea2472103c0410c522d0462f81c703f618049828d4c82ab05541a28319130e068c4cf82cb13960104685884f10ae1ddc3d18737021a1d7462f4155930e06b44e581550d9e367c2a7899f139e081c69c4155835a272c27c898702aa267c31691610a9e273c10389dd1a021684427884b176e2b747318df9186105560d689cb130e36ec02a871313b6055416589cf0e6a153c5908d8c9b77272c69cc9dd065213e40d6860711c2247c8448d9b1d2e2f1c75587e29a3b0cec62f4be59a4e33425e3c67d178e2f92604c67d17cb16949c2903c978f169427c81ad147a13fc4c389cf03462cec8f54ae18b4e4f3252dc4f921da3c54358867f0ea635b2492c629272d0aae19d80410f4a0aac7808b4090cb29e43598c98835b296c4da831b1d5e272c0d689cd003227444ea886509f234dc4e78ae1209a14545f285530842267c02589d7040a0b2c00785bd124a1aba570c9d5035a00644e889cb1de6277452d89b510522bac6c38d41109a22cc6858c97178e261c2ca89db17ca367433a903c94b7272c0d689cd003227444ea886511c2255c48f8c0913ba13e468e8be5068e267c02583231a6e273c2a98cb30e26276c52d897515c21674523815f15d6361c42688b303d6175c1f486da82bf145c05c815e92eb325c427884d1b0e2cac3f8897482bf0d1c93190bb02be51e268ec86513aa012406e8ef69813272c0d6801913a23bcc4ea41ad835a275469c89d5035a267c4da8c090cda2772604c1ad133e26d418e89d5040a347438989db26b20b2c36d9233116622e405c87c90e6e33146048403009603942aa91569a3b06b44cf89d5040a219427f89cf13ae0b2c4e5805513a226d444f89db26b222c41db870d174b19d474941ad835a2e92600cd9b13ba081e02a929113a106b64328531035a01544e88be1040d06b629881ad13a9219668e8c0113a62f944c388650e26276c90a88b719f2368e68589ca90cb219427f8c011a3a272c5f289d5139e4bd4229853b106a21b49c686750e1640fc3864d89a06a22ca62bcc5711fd34764cf8c0100aa274443289d5139618d468e871313b6466469ccc171ded34763658f290aaa273c8bc8986991f34346d190c28bfb08142fe40a98b36323c4608d8701521452432c9d3139621944c389cd19b310c487a851490cb272c4e689d313aa52ac4e789cd13a6272c2188be50c6a429443289b499a74ce410e4be599c627441a48cd317ca1c4c86a8fb31bca272c4e789cd089a274a669c9db19b222cc6694cd999c627444ea8d87176e33644e989cb11fe29ec4e784ff139933663178b3918f9334e9ad86d7273e07bc325862f0c012f964ee8ce313a227545f288c1176e300420b8c7d939e23fc4e54c0193aa277467189d117ca2304646867713a6300427f8ece98034e344ea4bff8d6618341894be58b3635625d2c4ff139d2d664e589b513b629344598b470d72276445b8cf91aea0e4c2f2862d09f2376c33a861f0892421c51e8d09130d2c7656e8dca95c316942cc8ba513b92b1621886510592303c4408c24951319440e98f6692eb238428b86db02a6145436b84ab12ae09ec3a3896f888e1dfc2af840900eb158c2af8003025601d42434949a41624f60f4863e922b44c466949118ca20e3c0eb906e912b09443ac47f78b4e4fa23f4c1c30c851eee3ce820e8ea30b2c5fd81510f761d4c6b68d8e8cd7286c4f38a29242627da332c7130e1917f62ec8bde85330a6428b454b8062152a2fcd2ff299d17de0798e9e8b5b1bcc7e7407980f227522c9c6b31dc915be5918eac8a8314c4570452986361d42261c5d912e9130634385fc844f096c1134009802e002201dc50700750c36168830c87e3034c33241438d0e1902069c56f010101fe069807e826b04d403f4139827201fa067c0cf00fd02de05b807e816302c403f40af815e01fa05ac0b500fd027e04f807e802b00540a140138026050a0a2c01302890d8e0be8cb6856f4cd405d86f882fb197427d8a331452164c4fe864b0d72228c4528d4119f205f42b9885d0d4e19d499a8d7d0b2a4e8a142d3350cea4c9a0bec65d09f628cc514859313fa1ae444d8add114635042948119213e051c325854102fa1aa433a8285076e4c9a142c65d09f628cc51488a31a82192c35486790cf6229c39b889b14ae427c193897b128624140a3840107f60a144e3838f12222ff2142c6750a52197427d8a33064e28a41b18c79050a0ada1b1c5ad1451) (ReplayFast.packedGroup 6 0x2e845178665211a143c1db8fd902a919ae4ca823f14620abc33a8345135a0b2c2879005076e19942968a2f1a7227a2287c50f13290abe11f811f0cea19ac35a8a2f0e26199436683b7144a1dc44b78f291a0205541578345126125be5038771047e19ac33a86b5145e36742ca80de8ee3289411f866b0d6a047c51787130d9601542a9896e8d6b289411f866b023e1dc44e18b4d132a25cc6bd83490d6925ce4f4823f0cd601543b889c3165227e45a68995148a36142a9921114391dc611f866b00aa047c3b88995214a25be52289e88ee308fc33581010ee2068c33a85d70ba21a8c34f85950dae1c4445c83b70e6e0c94200477190ae1cdc4ca896f0ee205524b7c23f0cd6015433d884f109a2cac50986d70caa194c3f88d8712e623f433c835318ee281c27f89f923be145c28a88790e8e16744b74c7780aa284c2cb80de97432d344ca4b8b8cea047c5408c790c3e18842328fd0969b270c5df8331116e22e467c87370cea0e4c0d1924308060edc3518b8b0e212cf67f48c3295432d3462f450f8fce33e47658d08847f096c509859b1b863e9a08fc23f0cfa19fc813862d135a047c12d8629143a012c5508b7913860cbc0ea82cb12e623f449d8fa7078a230c46385291a821cdc1c78750823f143c08f89c29543284c2cd8e2c823f047c01c8155047e096c509859b10c73b2c75f45499b9a35fa287c23f204e18b431489f90de60b8412d850e847f08fc2a48b3c847f152408f8675146219941db87131a02055411f841715420abe43182ae95431524512423f8a9228c408f86750e2634040aa823f21aa218e659856993860df49bc42af935a2e844ca423f823e19d451886651b3a16fc15782b90e2634042a48595009218d427f8d0f068a08fc0e389f913d2287493d8aa11f12218a2a4c11f0cea28c43328d9d18ee1c4c6808fb10a9215a2687c71304b63ef263bc9e9146219d408f87131f6236742e28d930c52287408f8a310cea19943898fb11b3a18b431485c509c20edc4d689c3063a07541678c77257e07ec18790d10f9531de08f8675146236742ca93d31a1d29f64de89851a0e31dc53e4d93807209a259ec25b13d22894522ca1311b734dc503422781da236a08fc11f0c524a6c3168a2f143a27a44d68a452429047e8138a2f13d2089c317866b00aa289427c804b127623f44b989ad1426221c4ca86b51386047c4fc8d37140e154c0af882915d6361c6a0884d1166363c80886db04f6214a35ac9ad05962efc1c9832f116a22e46a08737080606840cd86b4823f15541a3811f167919ae9b78a2a844f089c93d929b13d228bc3358a1d14261b5c90988b313f22edc47f8d8d89fe281a335ca2f13d24a6c93d8a110cd61b5c45b8cf921fa13fc5024d39a16228725bdc62916f5347e31485fe8b5f342c4f745898cfa16bc5a9452d8c5213fc6b943a99b8a0ea46e281f1060237140f88589166214b43024d159bf61812081c5970206232a275c59909d6173a163c0690cce0b1a680c70b0e1a0f642df4777933a38544c289b70082068c41d884f10ae1ddc3d18737021a317c1858e9690cf1bcc4334b2993f226b407f832f07261b6c45c8737237605c445987bd0d3222b449d897311fa0684167923300fa258457c80c30392177c59446b5935a0b2c4f486b5184a19e433d86530caa21e2594c39329b21c7c3af8b28992328dc51186991365219e4e08e1510cd1d7e33d875e98e319348e24c098636402c65f881d0f6a2be4106820b0fc21f5445987b917e60d7c52682ef029e093c32990468ad34a5c1ee85690d26189a5f1ca751a3d2e1e7768cd096b308145dc4b2d93ca26848fa89b692eb23ec50348ab872e2cba05ac0b50162046a2dfc5bf1155239e53d8a1c91c3324458d4299818e0a620c4c14902a902ce747945a802b00540c48012802b02cc0c4801490a719e434f8c711fe920b63a38d6d03ae17d2340cb870d0245c23cfc6b9165a0e6a2d8c321059e0f5a1e5c5b107921bea103c5d9169e2cac40e8b3f05c61b620d6c44911f505560aa89cd035a181c4708957123e081c314862d13a6267c4e5843106460b2c56283cb0d6614544118829105a2bac6c38a571a821cdc4268f3117f6325c2698e1d0f3e21f21e5c1ad040e272c27c862913a605544e683cb13ba01544e88f4917c6273c6c68d0113b50f2e0d68207139605544e6862913a62b14316899f11c2255c48f8c0907961e7e1e283230fc6220c798867f0ea10f2e0d6820702aa27344e586291e6a274a11ac4dd1cd9081e473885313b61e7c4ba83cb297606b44ee9089130e0c940aa89cd11c2255c48f89cb23922ef41f686751a9a3fb411a81ef0a0e267c4e885b1040d25d60aa897513990f2e47389db02aa27341e5897593a636144e543cb82aa273402a89d10f3e239c4ed81ad13ae1a1c4e58e7b1a9a3fb44ba81bf0b2a0f2c388479f90a61e7c4c348e790a6261c3cf8853035a239c5ac8d018e2651244eb4b59930e272c68588570e6e213c6c38155139a422474b89d7133e0d3c1a289d31eda26d2473c853130e1b3438989dd11ce272c685884b15ba3fac68a485396b226d48528305139e272c27c8d390e2627744298d009a7305544e689db0e2a01544e8859712e92fe60f3884c96b32fe45ac89db035a154c365871313ba348c1708155139a272c9478d2713a6)) (q (ReplayFast.packedGroup 6 0x213477a8b2b082e3ee201dc9ef1066154c5068a6b00ba0064316803a94d743f450c4a498c5e27fc167839318cd26ce32689f49213176450148ef927e240452443b18aee0ec23f9c4370fe61172475c6b9113a2bac537885d1e5a42ba447c90b00190b9617285168af313c42cc85ce8adb1ae456986b082e727bc2bc8a35111e288c2b6864b11d627240b9821d0c0a1084653885d1ce2534c4ff4173946e195432986b9114a33e445187a51a8213e44bf8909128e071c0f789b3067a0b2c798822b054a329c2eb885302e6134c43e48eb946a1ae444e8b2b1f7115b651a85790ada1ae2447ca350af2354c51b45798e2e28d42bc88eb0bca223c4ff867310b9223e38b888f0af123ae5118a751461223e6478a308c77167488042dd8bba0b7457c45798af228d44e492bb0e2e3eb431d89ff0d7a229467c89ef1fe6325a31dc9dd06fa28d428986bd113a2d545f882ef038e030c31d8a23146220e632e8ab11f8a1ba48c88bd48c77277451a86bd113a2d547ad8bf112fe251c5648c0e8af31c5c51888eb074a27fc51a883914461ae444e8aeb0a2e23bc05c888f1136295c4518d410fe228644bf89470c76029406180bd01462be487389c91336158c2ec83a305fa0d0c2ce85990af243fc43e48ef874a27fc0a380c91c4a0e8c4e4488f86324aec19f83a305fa266c06a8d7e8c7723ac1d28a2313fe217450c87dd06a625fc48489470d7622744538b4f15d62d543f887371d36314405c888f06f61bac6bf815b0dbe18ec488905d0ee918ee1bd83530daa25fc48489c90fb20ce459b82730c760edc20092b714d5223e4ff8c5101721aec4538737113a2d3c42e897f1212251c44789c907460ce43758d7f038e192c0ad85f1166e17741db904f215d223e5aa8aeb169e244413b82d3215e145241cca310e2e0d4c51a897f1212251c8f68b650cba227c5588a75143227fc1bd91fb13924aec35e849f151a12dc42e8f7318a2227445186411f8a03245aa87f11a8219d40e3939d05da0b2416987748fbb50c437447758e561d2c3c2872308124022245c48b0e95195e00b84988907176c0948ed917de120c523451b9f2a4e7a0bbc6d70dba22b43f585630c9a1b5c4568add1166361c37b86fb231619f40bb8a47102a146c251842b090d146e831851b01462fba2b5cb2914210cd675383fa833b4d0c32e88c90bfe33ec3234063a42a4884459405d80ba266c4f789b318ee0cd44e4805d133627bc0ce8a0d1366018c511856b23fd14ce7f991fe80c728c419a89c9007201744cd819d13de19740e88d330cae018c31487cd0fb9074651889ef124a074219aca31136601744cd833513de01042998775146e197444781a310221df43d48737021e2d041758f108eeb14cc4d9805d13360cd417089ef008206743ba864b111e20443d488390c52334430081fb238d223e02e899b13de067450689b309f2360c4778f4c8eeb1b5429989b313de01744cd819d141a1dd455a84f9111e360c7a6811911df2d3451547758daa14cc170819d141a27bc444888f184e046433a93af043914ce4d9805d133627bc51181d5168204fe03187a680bb14cc60b89c913660c740ce89ef141a28c427c813f1456081422987751446003c4778605043a1084738805d08e523be4d982cb112f071c464822b0c861e8c33a88831e611dd610285d91fe62f7a09fca310a66305c4e489b30aaa067450689ef027e17940ea8c91029205542808a19112e18fc13087751c763aec8cd47758cea432c798837b0eea220a44bcdc51d2619d4929453393fe06744f78a0d13660c8c51884f903a20ab40e48a230ce63d2450c80fb02aa10ee28a882310522bac52b880d109a297c69e8533192d0ab64f781d113fe1c5460e8896854728ac00c8e1083a32bcc51541c98c5210ea0cec19d09fe27fa0cec19d13de26cc4bf8909128e0a8c51b82ad0bca23bc51581c9172627220e4c32324662efc1c982cf19fa032445981c903a2361c3de87b523ba177ca6c48ef8546144c4d9819d06460ab451b862916f6429454d89c9038e2f9a156c897054706742898a310aa6012c1518be31a4e18a402d803902be34943ee42a38a2619cc28a89ef14462b14289867313660c8c4bf8909128e20a45758d41109a3cc4477864f10a628ac62782ac833b13fc4d9899b0676068c4ff89ef008225fc4848947146213e463b834f144619cc8ff8f4d101220446ba8b4f15d61df43d4873711062a240ce8931021e4e0462f8b411d2e3cc405082a30396134c7bf4c77859628dc4438735145619345118b218c522f1a498c1a30676043241cc839145504fe4e48a230c5204fc5904839941a03b42298205180a425c41c86b30f9e24c25d0c18b0025137e31f826114c61b7a24cc6430c8e137c24c423f8cea08fc8af861e97170d147064b4d8842347a055cbb70155291604480850b8a18724b9cd9d07621992335c9e1141627c46c28a02823f143c08f8a06855f285c5db884f21f9047e4f48675055e19ac02a811f1426165c87e884f176e37dc29a40ab8a72444c055496f941a39c43e044e189c23672498d39314191dc665586b5916e150e67c8e668a1f0abc287811f0cea150a335c23f1461150e30f85430da1143e157823f023e28c42878349068e154c4d689c3175228bc5c5937101fd143e11f8a31055e19d44ca866b1386) (ReplayFast.packedGroup 6 0x1bcc086894f02e625dc316808f012225e44a940918462023c4bd80910125043e18d8b4881270f1418d83930c49023e118810d129e05cc4bb809300e201bc036805101220134027810f12be023c4a9803912ae0efc1168963082e348c42c895b129610c41928f9921ba1002116c091012a08b471b8b6e811f043c4af831b011d043e118810d129e05cc4bb8a3d09fe252c6cd8962811f08c40488095011e258c11685d50616215a047c10d129e05cc4bb808f00e201bc03680510122013402784171a4621644ad894b0862031c7cc8f3b021d08c6086894f02e625dc3168091012a25fc118897b0e261f0c61c86cd1296254c18c82991e52258c11687c08463163c0b98977021a253c18c834512a645b4118458f92b605cc4bb858f12be04344a7862d012202546c2896b17f2175a2c7c17312ee4624086894f0c5a28f4593894b2522258a1fcc3b724e504d609a806a845b165c2d0918882e705cc35c41d19ab606760f0863e821b04340e88976821b01b4037804f00e20134028810d12da06744bd895b07f200644b3858f12fe1c4c69b88872782258c4a5884f19661e8c11689528b1f01b4037804f00e20134028810d12da0fe400c89671de6256a1fcc3f9087714044b343f992b601b4037804f00e20134028810d12da13fc4b18de728c50a6604780910532257a0cec093012a4f044288d410d5e0fe46ba87a300da01bc0278071009a0144086896d0126023c04a93c1109a21445958d41242a1ac44b5864b12b63e6423d84210c1e067430243f980da01bc0278071009a0144086896d0126024404a87e3109e220c35786750cee25fc2e985950e220edc17cc323080108c61c99436845b01b4037804f00e20134028810d12da024c047831d26c506760e3822c821b01c4037806d00a201340278879021a0be44bb833d033a08c44b5430b8e6e0c2a118c093012a08c435d81c7114618046a08dd2833b0be44bb819d12f6024c04a8d471146350481c42f9833a25ec049807100de01b4028804d012a013c17c88590c9a416c35842f985f2043410f895b00960fe44af8b79178e252a1fcc10d033a25ec5fc93c086170f149e442f9833a25ec049807100de01b4028804d012a013c17c88590c9a1ac44a982f911061e8c73f42f986160be40ce897b021a024c04a83f90c0219d43258d810d590fe617c810d0c0204642b886488617043410f861b06160bdc310430b85f2043471742f9838e06744bd8953012602441c9832f0806163c3f142318d762b1c7bd419d846225ac086865d0bfe108410f82a312ee0cf40ce82ad17120ea4584895e855b4d0c6d9865d0bfe4ce425792d31b8a4f120cec21f021a08c44b582a30522067402a871685470a8c32e85ff268600e498f8e98854719749a188c90c861a2c2a38be484630c8c0e8897701260244151803912ae08c42009437077e0dec156918884630434049808f0fc61f943d18d4104620be481142ad8072255c0498091012a0ab432586b111161cdc1dc8400855b00e44ab8091012a1bac389803b0b360efc2e98ff727910a8e08685e5043e024c04a895320421e843d287a316aa1f94441890f286e1ac4811895706f6192c33a92530dde187c3208a671905074619586bb02e7229467c93c0821b0c8c0e8897712b6013c028806d00de01c4026817310b2087c0498091021a254c81087a10f4e1e943d18b55156a33e43f288831f3210c44af82ad12f6243c4ab82a3074904360e8897712b6013c028806d00de01c4026817310b2024c0478095021a07ec11887a70f4a1e8c55a8cf90fca220c7cc843112be0c2c81c897a8617024c0488c8f05471c4c2009023172e1bd401d410d92b6023c04a810d0f4e1e8c55a888308f611243138675204504360e88977009e0144036806f00e201340b98859043e024c04782311ef604340e382a306010ab60498095207104361bd81c70126023c04882a305fe0d1c362894b055a20443be8737021a0c2c1fc42ad92b6024c04780951f3211ec218844912be189c64786751bc225ea151c95b0126023c048809501720a8c7cc847b086217b4224895f0c4e305c33a894b0d562b4408742a38172023c048880910222bac3be810f129603646b0895e83a305cc35b821f0c7105ce314895b02e625dc049808f012a1afc4518d410f4a20347bd847d038e10846e9860482e718a41958976820b31e420e846709b6234c2fd405d82e600ee02e803b020a28f44cd84ff034627bc27c82a2820b00ec518805d020a288c31780c5818a18040f1863e820b0414515803b00ba087c2ec89ef0a02283422984f9128e25fc50c8e7103a223fc622819b034620d433d86791ac5041627f803b8076017410f89ff020a0ab45159211144627bc33984f921a50ab602e8105069200ec8a5410593360ab401d805d020a1b42156c05d0c5e3bd442785ae807700ec4f784f90aaa266c0d1854f054714044b741d1943239c462b403b93fe01740e889c900760d144278d87054615641568a71146d0ab602e84170ce632f2151c1d10076213c5db8d8700ba27241a289ef13fe154c50682a3055a14543e18e810ce5074641985531492213c4598fb9141a27bc4ff84f91cd2286407d89dd03a2288c339831b0875292650689ef13fe01746c38bb71dea0a8c5248a37146219745a68514906701742ac8833109e))) (q (q (ReplayFast.packedGroup 6 0xbe085893f064e00bc085893f045a041a017c927021624fc019802f006200d448b808b12360cac49186bf1566227444d81c715d62cac52b85150a2e0c4c210843101720b5c499891f0c0a0ce4180864b1942250a045c035122e042c49f8337061200d448b810b127e0cdc5884035821624fc01a891b06420a7201ac927005e00d44918aed011624dc210843115de24ca085c10b125608bc4a38031006a168409f422f821624ac018803500aa24bc2cb813f8a6e0a6441a410b845e244c08589170676248c019802f027e317a085c22f1226022c49b8231006600bc01884130c5a246c7948ae90216249a117c08b126e08c41178933006600bc01885531966246c16782cd122e0c7415742cd8c5a1b4a157c1d5162908c61188507125d08c649182310e26251c2cd822f1266396427f8926846308c448b89231286022c49b862d045e24cc32690251b0a143c493804f153108c611789331286193416586d7116a35046128922845f08c418c808b126e18a4019802f20d6245c5bd82af1e522a6c0e38dad157608ba157c2af1286141c49780310e26251c166859b1eca246a157c23106320abc045852d126d0b361188345122e0c64019802f00620f145508314855f246c59a8308853320346d64231811624dc3148b27124e2bf44898033005e36b4404881115d61ea45f58515123610845778603122e071c194822e82170b3c085408b811624ac14c82310c0e00cc01a82af0bb224ec49983af059a185c33a830b0cee251a185c70d0e164a7c2df42af86164bfc166893310e21f3c4378ab5055e248c045892b053208c4017803506610c2e97f82cd126621bc55a808b12560a64118802f006a246c185834512460cc65928f81124d0c2e48d92ff10e2245c118808b12560a6465989130f5200cc0178d1c859b21c43d48299046200cc01782cd1236390c48b8c5f0462022c49582991966244c7218329122d0b3643887cf053208c41848319063a379448b42af86320c2214cc93f0532251c35c8231006600c401a88a3113621b452b86150c2e1acc33a870d076e0c5a14cc327006600c45888f82846308c40198031006a0abc14c88a3113621b452b83130d661852157c327127d0a7635d889b14ae0c2214ccfa904630a641188933006600d449d8b75128e00cc018887110da1f3c461829d1ffe247a14ec08b125631e42838bbb0b3624ba14cc231126600cc01a8713128648544598c8d16e9090e531826128ed08c61188917006200d419191a1100e36b2118c08b125618bc59c8913082e250c303802f0062068c874891b177e0cc46c4408b811624bc3038033006200d4118893f0b2e14fc41888350fe221b45ba8617126619d449d84fb24721902045c055128e022c02a89470b4200c401a853c846332bc80d422d8d7e314c80d417385b22e1209cc4091cf9043e29a8a008167280c6028990812b0f6c1b8825906e604c4035849f1bd204e420280710242389c6f7805502d6294c32086eb0cea1c4c04a810f1b8a12dc63c86b9113a226c45287f1176a33e40598a11140a43f42bc859711f611749078560816737a463c86b9113a1fc41b98121016627cc5cf89f0816737a463c86b911362ed444e8aeb06e209641b981210a2a145c05c817306720bf4116835103de02cc218822113c6341c4f0422d81720bf495b91d303e905ce35c889d15d6145401188a519f2226c5da8a57114621b43f8804d064e0a740b98b9f137629bc1678deb0af2292c166830e82e701344de8a011bd629bc167849b0e46090c88f410f8262507a04ac3db06e637a40988a531c4e1bac3898def00aa28545138c79141234dc4f5407184c2096409c8131091e01aa036d0951251014640d8486809f014431686870c4208446bc804e80a301b43168687069235e4310821118f228f402880550c3e11240388e2b1a8a42540a1864b021a071c08780950f0d043e505850513da0abc29a410d8c06105454d40958c5a01543438d790c42084463c806d147a01441a480711c56351430f90950286192c04a84490dae02ae2e588b2812b27c44dd86d706360b3c1c98c3080e30154343861f089201c43358055012a27cc4ef89f50b2e2a4a04ac6870c42084430f844900aa024c2ca8e8f1bde0f6c006927116fa19241b480b1256e025428a88291b0e20344598a4f22550256218859713c5024e29a8831176e2cac4278091992e48544f24071941614144fe902f14e501b6316868700a218841088c7900aa01b40388a0b2522285a038c06d0c5a1a1c30f84490c4207ec1088c7900aa01c450090b3064a024c4de8091015622ca049c1a31c26043c2ca83b71bdd02466c586d70c9a283a038c06d0c5a1a1c310821118f24a44038808f9a162782038d2910c5a21345958bbf13760d148d1806fa42a280a036c62d0d0e187c310821118f201544c6898f0b2e11246058bb7109e325c4c440518c3e13844b9404f8d0e188430f80551cae15c484a864300d2254200ec04d003a00bc3a4404d812a10ec048896300da01bc0278071009a0144047809312d902560b98977011e00644b3806d00de013c038804d00a225b40488963012734dc4ad409189fe05cc4bb810d129e257c4ad8091278225ac427884d082e361c595897b0a2e1b6c5df80b906f63e944a940918862013c028810d012a337c53d408f8462) (ReplayFast.packedGroup 6 0x20a49a98a10863f0d1c06886610cbe15c43438d4d1a8a0f32088c00903de2e2c0e480490222344a062c62f009e0312122c4f916e108fe11a816100761c4c50b8393048a22cc3de807b038e361c11f89f30a2a108430186050c5e18a4007856a847f08d40b0803b0e26285c12288b719f222d46a0823f131e2f844d389e301fe3cc45f48c96848b08d40b0803b0e262efc50b423f82c200ec11a8713142e08fc67c8c74847f0e4c45b86da839307bc3178345051209120b0c1610de61c5411a416182c2072431781ef2686284a0e4c16100723eec11f8a0116de231c39b8155134e3a5c4c78c1713c6072466e423f82c200e40aa8417134e278c66e811f039229241a741c9823e19dc0e48a1082c3058420b805b046905860b08a110c520c7c33a811f1c56197411f431f82c228443798e71140226f418f83c5059e0c6c6568d29118211243e48b5d247d0c7e3798e71134e1bdc4618d411e62278a0b0c6770c0e1bcc7388a01195a23045db8160846b08d401d83c5063e17cc50888070cda19dc20b8e430df242cc5b389bc900f08d401d8a170be6284418f898f064a0f1433b86f911821f246468865134e390c8a489bc8be70c7c4c78235007617cc6cd8a008be718a42f9906b0546284a2f9c6291e5227cc4f191d1063e263c50b9119137a0d145e389a6863f17cc18f8a108be753b44d3823500760f14102866d142e35dc4de8cb30be519b630389a7064600a433681550072219a18fcab90aa6307211aca13076213ec5088937142e08d41858d030d1e278c2df831f0e1e05541db83831a32201a1d8c6290762359a11aca01126e285c50882350e161c3c3468a2307b605541c190c7100f3a2c4c794ed134d08d627d8a111402165411a867513c6114c27c8e490e720b2c164884b100e3c7476942358e1a08d432043b1876242d2014c2d7079e00a249bc89f126d021604480850b892a260b283aa928f2a945da8946950f377c3004a6b9312431c4f04a49868e292240ac815090d299e1df803a94c319d433b86650075292e6b88713144633cc7d846e581b237143728a4a848f091c31f4a5b8232334a525c34324a9292606c921f0c7d291e044808517011cce27c8733184d28ae8b58a0e9447171400692f30e1d2836491853c902b205429e49ef9b364a4401d8055141d277606c834303de0bfa4c0c97b0c7d25fe4c99291142125f60278a2e92f70844673452b83de45841a28aef0a560bfa4bcce1d10f925de5b0863e92e74ce4302496f8c560b1a4b6d3f3139125ae06b8168923f1df4200891f0805259e0cd877c92c726f48be89d092bf19ec742495b827e2be24abca0925b6165c02a8a1492a706840cd94bd062525466f5894f8e362dda4a5c89b176a228c4368947a8ba14ea101c2030c8501463f88b2b0dae1b6c2b1855f0caa194c0a6840d0992015c02849438b1e14da184c6b7007639c45de88c1176e250c29c82290f6a231467c93490a6a058487e8579136e23046c3856f061105860b08a10928739c461445278a4e2812117c22f13c124fe20885cb8b961e12157ca79055d24ee1c892e6926f3bfc3178be29267382c4fb490992122812497caa514ae2192477c5610625215628783128be719dc2f989a5040a0c8c42a45f38be619dc10283231b8e46f465688c10f92323443245f3934e33544d04173a0aa17ca017c02f02e5013602688ee91d700bc02688ea8eeb00bc0268774891701342454483805e01342414853809a00bc429482d809a20b2495c04d18111d7e017804d0ebd24a6017804d14b51d46026802f0ea12456026802f1229249e017804d1825248e0268daa923f00bc78f491b809a35b248bc02f009a2ab2214c04d005e10a20f5c04d03d5244e0268ad88ff300bc02687f8921f01340178f9291a700bc0268dbc82f700bc026817a90d70134017886a90fb0134017887c8bef013401785f690eb00bc02690ae88ab00bc0268454906701340178a60852f01340178296850f01341434811809a4df20aec02f009a057232cc02f009a1962404c02f1de109de026802f04ed1f66026802f27ad125e017849683cb013401781e48f9f01345e947c5805e013478a454b809a152a2fcc04d0bf11f060178ec88f4f013443a4787805e2f5a3bec02f009a43b23abc04d005e50ba3a9c04d24191d3e026802f277d0e2e026802f07151d36017804d1db11d2e01790d88e9300bc02692168e8f01340178ade8e5b01340178d2e8e57013401790488e5301343ec4725809a00bc8d44723805e01345644721809a00bc6034593805e164a38fc04d005e41ca38ec04d20291c6e02689808da700bc5f746ad805e01347ba46ab805e01347bf468b805e3d422fdc02f009a3aa22f6c02f0e51001601780048b9700bc39245af805e1c7a2c7c02f0e451586017871c8a7b00bc0268a468a6f00bc02687568a1f0134017875289c300bc026872c893700bc026874c80ef00bc026807688770134395433b809a1d3a02bc04d00ad0cc6026874a865301343904313809a1d1a184c02f1d650b36026897c855f00bc38d429d809a2a1a14cc04d149508c63e28d9b04f908be6cd8988845b32345db93ef1a5a26420bbd17b0962195a0a2c18b028904fe16b89d88217192426e8c808117080410689aa806b005c131403386be0d9c0a68fb480630134017864d02ed)) (q (ReplayFast.packedGroup 6 0x475c82a44e78a560442245c21d1ce2013c240448581860324477421d843a1b544a64443879a28121b6c3cd134908962f687ba843b16542408443043a359c738421d888612041e6848b02aa0db411280550076087494183bf07061b3418c8485005626343e189a48887110c6718e7088870f3450288ed091605541c1836d044a1b542ca870f076e13f428f91c5187222cc45c8d2b0f7a1f2439b831b182a492c67e8c9f01460abc495421d8232347c221821c891704dc2ca8e710e1e1c2c1ed8a230d1a12061e68a068887110c2ca848086db192c11285950c9a0f345038a0306da18042ff8443090339c438593390d1a4312221c501297d0f362d0859700760154007436d8b2a281c09b8e710e1e1c2c1ed868d144508961b68e710076089432692830c52338a112c03b0b4239c42ca83cd02aa089431689a513c20b2c48343cd826e39c21b6c36d02aa015400785970b2a278427c8c3b079a19345038e8f076218bc27343cda31a47121b6c055001e165c2ca870f0e160f6c6318a22866f084c738417b82f61afa155c6b911362ed42ec88a310da2abc44e8b4f159620342298d1709f211cc21285f6847b161c6e2857f04ae195a0b2c33702c901be0378a0a82cb075458040af801e1ae450a400f942608f44d382cb055602bc50b8713001e283c0b28c8f074a34344de815506f640020b2c23d134e0b2c15580af142e1c4c1b686ed1afe05941e689bd00720bf40aa83470772263c80292990fc628043e494491d850f360578a1705561c4c1b68d7f028e1bac32589f3047a269c165800f141e23c40ea832f079a0e3c221885f0f461ef480b8f671006122a221c0af142e0aac389836d1afe003c507823d134e0b2c375864b03aa0cbc1e6837d02aa0e3c0a388f10fc6220c5fd8c411b1e1a2c33a867b1a021914508436d847a269c16582ab015e285c389800f141e0dec1b6864b0cc642444de81d5065e0f3683887e3110632ea1b6c37b047a269c16582ab015e285c3898e33151a050c508836d137a00e445e815486db003c50782ab015e285c3898e33151a050c50885d906f608f44d381d5065e0b2c1678a8f20260edc53042898a921baa057c00f141e02bc14489f2815f08f44d3800f141e1a644de8c17047a269c0078a0f0d3226f41658a130c9a263c057867506da30944f1436d859622044458b2b0e6e31c48028155076e0c76735863e815f0b2c9178c411bba0554445837b0e6e140c80283b706e60dc46f480af04b238c2015c64d059600aa155c02913e608f44d3800f141e0aac50b8699137a278c0258b790a66263a15fc67d0a790aae11e803b134e0c8c1e28a13059600a44f982ab1b8a0afc74b83fb131e0dec60b848124a6096486542bf8fbe2b745e082be855708f401d89a706460f1401489f305561f7c56e91c2855708f44d3800f14260b2c01489f31d2e0fec4c7837b0aaa1bbca0f866301ae110a11ace1b1df62fea014c23d134e0c8c01d8235055600e40aa823d001e283c01489e308621454411882915ba295c40685bb17350aae01d8235001e08f450789a711e226f4155883300b639c2155c9bd046a003c507803b047a12044d381d505960c7416783c520260dec50985130fba35fc0ad86df047a269c4de803b001e283c478883318f239c211ac235142d0a266c289e28493010c11fc73f0a6d08f614489f3047e37f44c789e3049218b4508823d137a003c50784ff1402359401d8d0b10ae1cdc4278c8d001e283c69682ab0cea047c50b86651a1a0edc46b4249851227cc11f89e31bfa263c11e89bd1e5228046cd8d0b0076213c3e48eb11c7228441db90b5142508fe14489f3001e283c11f8a1709fe1c4c500803b1b36263c51e89e31aca284211fc24914221b5411f4249801e283c326823d137a0a244f98a4d11662cac42f8c8d29b6278c0078a0f11e2092415fc4ff140109262ec909d229a34b40cd81a106521d7a11ec28913e613fc500836d13c613e411e8a1700721c4c0aa803b1ce23afa11ec6d5047a28441b6823f847e1c5211ec28913e6278c27c836d068a003c50788f10bb2359401d8713142e19346108baf0b461d7c12486d1057e263c5bc80d9047a344a15fc64d03461cd484e82c9169e2cac8a68de3072e0ca2124c00f141e0db414489f313c6359401d8713142e19341a285550d86263c02481a30e6a427415f8b4f190e09221b6c28913e6278c1a28b251b3e280450882ab142e323c50942ab801e283c6b2803b0bb219346108c3d14a90a264f182890a26003c1b642898512263c0078a0f043e278c21882ab0e2600ec1e68a111a4614547388bb2879b003c6118a0e85570a244c789e3001e283c3e190d5142252ac5004289801e283c66c89e2846b08d44f1423f809e284a11ac00f141e1b548d841618bae35a437c400f93c608fc4de800f149201240b080dd02c2284411f89bd001e29244c78887134d058611f89bd001e29244c780490c520a244d3804105561de449884ff2165003e11f89bd0222269c007898f110e2c84508400f846a08fc4de8111134e0b2c509804b13e6058431486c31422003c1e692d30c0a071c10283230ad736fc0af43cd846a08fc4de8111134e284c0b08629001e1b0c02589f30c8219d479888831b0e057a0b0c161007608fc4de8a1313e64294500831f0bfe108496985150286) (ReplayFast.packedGroup 6 0x12c4014848b1e6a22ca096c12d0f0214f2258c46f012322fc595848b0122003a245c51301f64e7a048c03b117e2cac4628cf90b360242240c1c3190111be7f5803a887326144dd81e724c1046607d811914b64b4c68f427f95d62cac3f891dd0a2a1b6c211815306620c4c2c784470005039e08f8d0b10a2350427140bd8772144c0248325244a010405e92911d4a002420b81c9137502f619285130772489402081a31d4a10e405e89e501ce279c20987130076160468240e791ca068c19283b905ae176475c87b717721f1c3f0884d15fe0834105831107fa18ec2bc80e706fe0e0435540bd864a144c1dc922500820b5c6858d19109e212c67c837f0702361c56e85150a2e2c8c53d8feb0ce6108c21680bd0e260cc4209858f143617843db4011807215742ac801122c20d143678713007609fc7388c7b045d00460aa83b9128a00444c689e1134a342c7fb8e96802305541dc82d7079a3f1c9488011192e34dc749884f132619d45c7446b82862502230d00d08dd10e64c289b7137233644df438786a63abc1c389b7137249244df438786a63abc1c383af9312262c9248990870f0df457483531d5e0e1c4ef83b91a310d362c787ae865f22fc3f888c11b0e145c159c14b0ac501661e5918b0a7901060208a17056603ec0aa805913da141c5058a37250a42e458d404180b20acc02089fd205e4a2c51b42f78cfe080423542b38566153c17b805921090ace17b82b2863f238477142f785ee016438a8dfc85ef016451b89b10082288460b89c725aa140431f8503145e0b2c966852904c20dec8658de9053f49d464041f78146158a020c04100b237cc020805903ee28a438a8c1c83ef016414f804193da13fc17b862900822ce418f80fb09ce07da18fc9ed09fe0bdc31480411672016489642f780b228dc514801922ca31ea020c0590082154c1a6404193da26c427c899900820bdc6a0880d249a11f422484211cf6347c33a8bd885ef01644f688510a0e459464b42b380b237ca11fc2b305ed01b6191886f10e21fb43d4873711522fec11f405980da27b402c84f900aa063c1978059063e13fc4fe938317324912197c5051eaa282a036ca29145e01644cc89ed00da21449c1406d809e26c402084f90f4a203423d84491f5e07ec68e405993da241402c8a2900da27f419783af144249146dc83ff958a2bac327884d10a50ebe1978675145e016451489ed00aa003c03689fd1a6e282c2a983ff075e26c402586430c820b2c191820525a618140e3856b11910cbe02c8a2913da0154007806d13fa34dc505855309f210e41ff832f1362012c3598f31064608142de443993da2884922902f1b722b14414864f1a823cc466f432f93da0ffc0d489b080db13fc4f68059145201540078d37141501664f684f900aa118451e80590aaa26c40258a2116f2271c96a8a2f0d0e10e41978d8f0c96050c321806d09fe1202036c68700aa12c40368627038618fa240c52f0c7e140c06b81c304ae01ac313848d08cd0cbe19788830f462edc86781fb0c4e112427f85050a6a282a230c46112fa26c2230c9ed13fa13e410f84610b9e16542409245205e20a46a0880d1b1e3cc42398a2f0c9619d42248faf1bde1fa46d7448193da13e402a89fd08c2173c2ca821f03ba28ba230c84f10a2361c6a08515248a363c210864b1a3d0c7e1ff89b113da266459089ed110e28a202cc62909fe0ffc18f8cd11e3210f452389ed00aa14144d88547059618043258c2500b2222218fc62907fe26c44f68055001e2f1c4cc8347214a1b445058e930cea047c73d81dd063e151451f8d1e87ff0ffc2308111138d11863178461167226641ff89fd17d62bac426938288c301544f6850512fa20bc99043ff818a28ba17ccff90a1d09c6138922f133909c67d088811e0d087600b846124b9026e042871080c3018445988830fc6026c1b6821d1ce20b2c0078595079a16742cc921511da3a3c36b86db09021954329839703ba0c4c19484430a1e0c8c3af880f1ff1018610e800f0b2e01820eec6290d0e4ef473d8d4d1c5642543208ed7042d018604d836d0596018433a81dd1a560e4c1978bbf116a22e46a087370d5e173420141dd85f20874738809b00c23a3433a800f0b32167413885e5191a1e8c1b682cb05c20ffc1ca83e5040a37ac1e0822b03ba1e3c29e43ff93c23cc46ec86da85f30874738806101363a3433a8c8d0f92346c1b64061843a12041388e71191a1f2404d836d0b2a1c441db806106f60e0c17c815522a60f6c1918865001a110c3148d4d24e22a5c6d74061843a39c404d836d0b2a1c441db82cb00c223ca17cc21d1ce2026c1b685950e220edc07f8d2b04e2361c165837b06460be40d1898d068e292417e8a8313e10be620087e10fce2cac67c86d70d3e175a138c21d1ce2026c1b682cb0b2a3a3c32686d7116a22e46a087371882363c33a8711076e173417c409b891608741388e8f0c5e0ffc24084fb20f6026c69543ff843a09c4747862f0916071c240831789f61802138c48b088617641388cc71a5509c610e800f0b2e0b8410e800f0b321674738864d0916110c2f286d500de22d46a0895f0a6e1e443b788b90e6e22cc64687c910be018c2ec821f0b2a14cc33a8711076e0c5c1ca82710d6217341ff431783b2226482a8001062e2fdc18745338c26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22dc45c89931a8233e439b8553242226ac1b280ff03360f04099857910f906060148055001e026c09d853103020694a08802900aa003c04d813b0a62060466781a5943623d45488619063648cc4b288b3115a22e406187c90f6a1fac39b85df0bc216bc2c7876d0f06060c2b181a510160f0c92141a581ea306424541838eda16642ce853d01ea412a0c0c09b0052015400789c111ba523c4df816fa42a193403188b3116a382483181b1191a3504a1c82db085610cc00285af0986206c29e859d090e1b7209dc09b0052015400786d500c204ec0c0816f13822374a4789bf242a193445988b5115a1b745db87872872251c264887b0a6d05be5df88b3115a22dc6c38bb70fd633e459185170a2a29bc465855f0ac6325c2e890e5030605bc3da8cf509160b4c2e541838a6a29bc4ae8292830326ec0378909112104ee2bf85e500c200a402a800f0302026c0148055001e270408ecd37136d03de5158a02816b26246c289908137026c05a851301ee018436a81a70cd636144f78990813704ec07b802900aa144c314811d0d0e0ec40ee8707013504763148183027602d407b8061034a108428a8aeb109a04720d2c6d50c060dac0f486d7229e22dc2248cf90af63f020c1c5e5027602d407b806100520154007877703030e4c237413b816a03dc030802900aa003c316813b0bca139c21c9119177e263445988b7059e361c5db8cf905261ed209dc029009e02d407b8061255a22dc67c811d81be3f0207bc0f7016a00a4027811d0d6a4ab208ec0f70a2600260048c7881ef03dc08f811d0c52060207bc13b005202d43038055001e1bcc34380f70d8a18a44a28513040622cc45a88b71172361c6a08cf90e6e145429985790c7621f47fc81a305cd03de01486870a2603dc40c861f0a8a06946f7418181ee00a402a81810d0e36c40ee4181816a04ec0c0852d248106067338995123a26b209dc029016a51244b4877081ef03dc23184650052015409d8687190218840e18c78827702d4368834b023e14b408e40f781ee1b2a08ec941255a22d4086cd411e0d03de05a86d1069600a4289861f0c46453c33a86870d221c0c62481c31c42153493389410922055204dc055013618842888216816b02d40148055001e1b5415c80f70c5218b436286c308d6012c3438def0406165445688b70fd633e42af8c9708fe26840a18c8b1206469c0aa90a31e1e39ac522811d19da44ca07bc029016a015407b804f0d0e37bc30f86210aee043440c85bf0c36042a086c09b058503de0148055001e03dc59c8061021a079c4268ed0821b181c4a092ad012609c436e88b7027613242068cf90ec2325c6cb40f7823e02d428980f7021a429457e8c010ae1043601485130136141473d8d4d0a8e043207bc029057202d434886930e06003407b8197030606040ef8061199617441bd884d06e651520efc11f016a144c2a990a515fa153418c81df021a15c20efc1c711920de40ef815481ef00a43498691001a012c15c85130ade154c85280f7022e380457b456f80521a4c2898505170e0d1c8b98217007914162898061023e1b544a080930cd612442b542b9816a00a485a8919235e32e460e850484e3144c36a80930cd61124167861f0d0e250495686dd1c1222cc45b84c91b0e2edc67c856f052502d601482710e0a015400780b505722ce4030861f0892024c273857f03ce20c447d457f80c2278442089ba8af7079c41885348127144c36a80930cd50ae605a802904e21c14310802904e2144c38280b5034a047c02a8daf0572151c2888fed214a15c64a090251659069602a861f0c4236bc28881c308ca328a05ac02904e21c1c38286d50c5218b436286c3009651d42358203116622e46c38737002a05541c18c9b19de29ec4d4401580aa187400680b5234e06948bf811d18f2005412186de816b050c321849304c202d2101c6db0dae18641bd864b040514ce783864d13ca3cc44d4446b8c5a18a408f92ad1bb211aa282c941012109c601487c304e230ec1098505116a22dc45c8d4119f21cdc6b3846b060a1b2c9ac855319de018464b446b8c5214ca138c1930b2a1f0c01485130daa09c41a983d912d2003460e84dd0cd6024c2b5864b08d515ae0148055001e1b5c36e88b3115a22dc2068d870fd633e428b85150ac63e2c051854989462ec2138c19302aa4a5c2e28553289232cc55c8941023e09c2299c9411e0d141602a8cab03ba4e7a271d1850a2912c641286da88df1b6c45988ad116e361c3f58cf90a2a157c2bc93a3192e102476242938a6a2c8c7518e68827722cc45688b71b0e1fac67c85170ac631547c580a30195024639989e88053144c048846f0052046407d8155003218a401d86d5023e04ec1b58f268277144c048846f0052046408f80fb02aa00ec09d8bdd25f504ee01d84b100c21654289809108de00a408c811f003218a436a867101f605546c58e2116f6450c2208bd508ca127c2bd813b001a0a4c52885a70b4a22fc59586d70db6403c13d88788963144c048846f0052046407d803b1686395208cc119003111be01d846f117e2cac36b859b0fe2157c25286db04f6158c0a688c519f202442f284b10046102402b87fb192e10da258cc8908dd122e051814b0255024601d8513012212c401480fb21122dbc271848b1ed1138e28389e08917) (ReplayFast.packedGroup 6 0x70473589d1005a137432081450e1a058c52986e31cbe152a0b1c64b13a2003c50a8a1708d60e0c674402d805a051627f85c2805b39ac4e880170216097406b8a11005a0b5c0c6818703821c340a28641218a058a0b4c98f1ab6269a0b1c0d71422003c50a846b0d7a2274302892d141d05160078a150c96051450b846b1999051612b83f10cc6294c371816302d1035e00b82670d0e035c6f7810b038609747d792070b7e119a06bc2670d0e005c0c98267001e359c38c82670d0e13fc1db8d6701ae11b4324825d152e05140a18449001e285423583f114a61b8c1ee82e7030a25aa236c0172055035e1338687001e28547d781fb042206fc0e189a70c86192419584b30d82226c52b830f1cde0b3c4e889bd01ae4ba2133c267076e003c50a8a1908d61af444d8add16de041a133c00f142a0c9c50c8267142e003c23689d1142a1af444d800f142a2b7458d810688db1c5c1d24267801e285423586bd04ce22744e88b2b18ca37a2133c2d7079e11ac0078a1511e211b45d686bd0b4a226c56e8a5721e21fe20c9c10b0326070c903826681af1a1c00b800f142a39ac54b8261076e4a8c26d810b0c862dac7d782110e32269c5a58a5301ae263a084c4ef0cf21a9a074c19901d204220abc1570671152e0a589bc8a8b45dc21f89768a0b176c2a541638d2a058c06d86df0a0914ce22987388a0b26f40a589d089cf0e4c6bb82cf2431138e9a08498826b0b3c878407184be0964038800d091a424c09a44c592961afa248c1e1134d11be1e8850f0e3911ae00783271429118e078871a88730f0c29e441b8e3242d2206d20905b20c3a150d209041d052e1dc837d001e285419983b1114e1cdc1fe82d1113a2d54177814f193e2fc43e9835f159e3f32096c37d05a21f8c3f087bd0fa60bbc1af8fcd054205e4051814b02590ec60078bd114290de62f0858e86d7003c6a98a1486cb226c5da88a31a822d5c2628dc121010d5e014804085cf140408386bd11362ed460542c38c96427c67480db21310aee1348a4a85733a5c1ab8f1084ff1e042454271841a0f041874255914e1cdc44d8a570786202c1fe41718d421d7c1fd817108050916524801913ce27dc50880290b3628a401c89d509f23afa10dc327059e22745aa82ef114e1cdc44d8a57193e5054725833101423f9a10cc1e713ee08642218b68843327dc0148a290e26079c86a85530c6a2ea2101c68f0b7d079e02a8a1111f2079c4fb802914521c4c49b811f0406264ca7689ab13ce0b2c7988e93110622245028d870f461ef467c8cb30a2e145431d85791382030c064842d08460c6c392890f0a7a022c1154203805201545148713126e047c101841713ce26ac4308d0a8407068c02a802914521c4c49b84431a6a17445e683b710ae270439b8e431d2e26aa0f3c2031326079c3898669113e047c4f38d0b109e21443e48d411e6226ac20b85268407015450886f314922f844e089ab040628a45df80ff13ce22d445b84f91a8233e42e78f310af21674153887c84072f844d58a4913821c4c334889f13aa047c1be8d5f0265079e51481e71a16279a0f3c84f109a21443d18d75165635045df89c1144a13ec12989e7048a26aa0efc2cf209506de4528cf911362b743fb41a795d627e428a85171ef210b424285e1144906968d688372841057e0d08cca828309846f484b50cad04ee1e28d76816b49c420d409b8b562b743f58b3b00b2158c3c0812a8127086410d869b057639aa028d0e909f60692014c051027600a463c8d4f104e0dec0a0402980a200a40af813b0136015400785130daa069c31a90a5128a02d40d1855702aa31fc1bd86db012622e439b88cc834f13ec0d28c79002e07a47a9806725521a5c1a382fa834b31e41308f470c860aec10d4183817239e20afc0510276026c08f89e9144a361450e90e9009626b47988887110626546c3855302bd024e36d88b31b0e2c8c45c873701260d920b7cb6118f1044623f917a81572e841bb40938bb205ba028c6d5013604ec030805102aa0b842898093022213f448689e7070612c2049c5130daa2da4486866a80a304ec0148061013601542898051140a279c4bf8c9709620d1c427837b05fa02e43d840518136144c014806100aa003c04984b1192e34dc1ca884f109a23b464687b100a206dc13f4093830604ec014835300c2015400789e111ca26840d382cb068e024c71f849f034a195436b856b0155069655387a1106221344548f8b0e7e0cc2049c9e106a6018404989e50c9a15aa0c1c5130daa04ec014809b00c201540078345022229c45b48c970af218ec335809311ca279422b92150c9a386401788b5287214da0c0c065073e2e8412a413b8136060c4e08181027606942a99211133a385410282cb136e270c27d81df112e18120efc51308424b4c28a8641105219d46a08fee834b060c0c0809b138613ec41d8777109e18bc6c384e2830706940c0813b0052015400781df0202154c908831b0a622efc16788b30f461ef43e487b5157a177c2f082cf072648cc06185af0e7a060c25889a1008a31820efc1a503021adc57482cf1f2e2efc4598d870f7a1ed40ef8beb0a2a3cb4537807d0bbe18bc4c4842d121e260a0efc09b1b0e1ef45f5807d038e0c5c4ca41a5830204ec04d802900aa003c37982cf177e0e4c18d8965116a)) (q (ReplayFast.packedGroup 6 0x7bc1a881010a2a12ac18983310eca032c052809f0142142438f8c591401043e0078a1508d63142022c025137a05a4507804513a2043c848849f06f6003c50a88f1064e28ec16b83b9113a226c45387d314ae1cdc52f835f06c20ff41fd826b014e254a087c00f142a043c4c78489134e0cf4360800f142a043c4c78489134e0b2c19e88f1113a228c44d88a715d6350452b8bb50e6e061450083b917f636d452f8f2302a208040fe80f106fe1a2c785894916ae1aac4f94185821e263c24489a713c6286429888a70e6e229467c88a3101a350444e8aeb001e285419e88f124ae13e4798864b0cea1bbc1d485d70b9e27cc0cd81a10b2a134c38885b7076e210c4248845101213844008f71085a19ec22f8472821f043c4d381ef09a2284a087c00f142a0ee45a54045943200944de8169141e026400783a306a628541938a3b1146226c3d28bb5030a263c24489a70596061c0e381e903e2011411581fb040a284463c8a45021e112492e8faf0e0a09944b1418787460c0406a8b311a2901160078a151476229c39b82cb17f6228c3d28d41038e07a411582330402081463c8a010b3e143c39d804510fa3cc20c2c00f142a05a45078025137a0e8c4a489f31476229c39b832706a61b5447881010346061c0c2827308020edc1b99497067233c417e4187834604040078a151476229c39b832707fa3c441db89a706e607bc90141859476068c4528cf9113a2bac2eb84f722161ca20b8c5eb179502167d8808507b905a60078a15064e00b44f9800f142a1af444e8f37181d052e06c92b681df4e8c21a4025801e2854478802501de27cc016c02d142503be19986bd113a2d545a7891120ba23aa012c169142e0094507865d1425009650c82e1029627440b48a17004a28445078a130d0e050c485864304c2497426d9095218a25bc7154025801e285419988f102e21aec44e88a31136229c5aa8d4114ae1cdc4af8025076e24ec1678bfd223a327c10580ef103a177c30585610d4e13dc18940ef8d76226c0778af90d16182c84040259432003c50a8169142e284c0b883330d7622745a78025032606140c3865d141e17642f882e3103906161678193001e285419986bb113a2d545a78f63037a00b44f980c30eae283c32e8184837b003c50a814b13a20ccc0a38f5914a627cc377864304b237120c9c14b13a2025424e40259432003c50a814b13a205a450b8a1302e20ccc35d88a31a82257c436889d16aa2d3c478837b23f6127c0128675093a310461386a70d5205ac27882c90efa14f43c787f5161a0b3c6f581db1eb217642f78f79086900960a589d1074e47ec5328a19001e28540a589d11cd6127c1bd83330d76228c6a0895f11362ed4436889d16aa2bac4788a630c82092c12f848d091e003404f816b150228043888595005a0d9429a89f30e36115c79682d30bc200940de81cd0bf105c60b4817113c506160c28642831b2ffc29d418786f6003c50a814b13a21bbc19986bb113a2bac32182591b8a27cc1728185801e28540a589d104be0ccc35d889b14ae23c438885950b7e09c41438a0082e3003c50a833311e21af4451889b114a35044068a5719f205c41c784f90bae0fa41fa8fef10a64474255936c82e3003c50a83330d7a229c39b88a519f2228c4068d41030a05c427984ab095234242e7847d08e6066c22984cf0b6e21243a284e100860b041fd82a71e1506160078a1506661af44528cf9034243e20b8c00f142a0ccc35e889d16aa23c413c84f90d7a229c39b88a519f2228c4368d4106760ca443981710cb60a5c7f88ca682d3003c3b98a1482bb365401940d79c7a3292016c02d0c7d02be63c8261196d00b60078a15005a1af45e88169137900b644d8267015e1b5401680d7142205744de814b13a209849518363111a283a0aec0af001e285408380d71422057450782ab13c505a60078a15067a0cfc4d381d1131d058e52986e31cbd02be0078a1508d61af450b800f142a035c5088163141e1764057911505ae27420b1ca1704ce00b40b4816313a105a600b800f04c24a8c346810b1af9058e44d8a57113a11ac0078a15005a0edc06b8a111f420b5c4de8b13062207a44d384ff1ab642ca057c89d1656099c016826125461a348ec402d82c6283c016836b142d00b601680af11362b7450c80d714223cf44e88e6b1bd24b1493e83a7002500b606b8a11001e28540c289bd09fe280435c889b14ae061c4e8802d038236dc60d8168805b06144de818713a2058c50780d7142213fc500802d001e285435c889b176a228c43685d911e21c4433a849d155e445472791f902d60b7c0fd82cd092207120c3c26122f9061606b8a1102c6283c2ec800f142a06ac478814b06662f444e888a31136229c7358de910da1cdc27f8675093a0dec5bb8a0102d63b5438d82d515f1058e06b8a1102c627440a589bd03d213fc500818502bb19740ae4185801e285450b846b05861af430288a30842203469f89e282c7005c0078a151bd24b141bd8159213e138c21f85450c0a088c4de415d847a07a49e2843f1f8900b601681459bd24b140c68159002500b6016867501ae28444e881630e0612741018a0102ba051450b415d82d6003c50a88f108d61af444e88a311362cac4368a57176a057438e416389ca49f42e44145991e152a016c0170216) (ReplayFast.packedGroup 6 0x26e4010851113e2158c2af8797024212944c5837323060c4c1a383e30efe111c17e816b019e04ac20280f1090e132429f4021800e0104014802701f600ec8068bbd117e2cac4628cf9008200a45df89b90e2a32cc4c58d0b13bd001e010800718f100b6053800e804302a40138039004207b43ee871300762ef407d800f06a61adc4628cf9014e3ce2010c0a9005a00e401380fb004201b438981411dde050a036c06d0152009c07d800f06a61adc01d80a7859e0c6c5de8f650e12325446088bf045206e43de87f10ac6157c05381750822163c3c1848b02d204aa036c0a9004e03ec0168039001e0d4c4dc89bb133a01b4389803b14863edc23c84cb251622fc462832f01e2101c3f88cf9185901b601c802701f6003c3758201174a26da010c0a9004e03ec0168039001e008408e89ba80430b3c03687130dd638cc1bd849f004102a601380fb0b2a39c46ce8713018a1c3a010c2cf00da1c4c49b802113ea02a44d1406d8c0e0c22010c2cf0c0e003c49b8309059e008447a8a0313524cfc18d8205105622c406183b707860f0465c883d08b21c6c03681fe8043176401082cf063602a44d2928d105609dc3e387e110622204138915b1556143c3be891b197502a62ec8cc88043008c0109400805b009c01687dd03da197401c800714ca294c0ad80fb0446460c63c83770c7a02a432280e1097e36742ca83b7028e192c00783530282051420281110262176416d87b50f162bec41f94390ac6157c09284a3102905160138039005a1f740038a6514a631e432e81ed02b603ec111918306ee18f405486451b3a16540a080e1097e0edc0a3864b001e0d4c04f8131826204420a0c9f7140a270410c8a7682631764098885f0f6a08dc6ab8a9f059e0b649c4899d114221d2098c5d90fc620fc42788830ac6157c09882cf137223744dd899d1c2a257c3a881d314d210242a441318bb22be457d885b0812128c54f872127121c8c4ce411193ea2a4447a8a03137e286c4d4831b14f21d2439689130f9a213c57587ed052502a607d80a8818b1a34070402d8e262994016863d219500b60038c790e26197401c802701f600b404480a8805b19740038027005a097c389803901f631e4054c03b001e39c40628309059e2a444dc89bb01522702062c01708921364119402d804e03ec640841f0c91005e899861e800f009c07d801704c2001c5328a531bd21b7c0ad81310fba1c4c132829e800f009c07d8261001e05dc37487130076166c01380fb001e09840bb86e90e2600ec8bd847f196e32d42888039177622fc3f8856702424b1494f869d000e348c02d4027818a062c33a8501005a18fc6f492c502b20484013827314a600ec7f9917b07da11fc7e988be804f031431f8501028213fc02080610a0200b4062863f258a37a4090837b028a062c33a80270e1e00ec37b88bf16561fc413381110acd009e062863f1bd213fc02080610a0200b4962812106f6009c32586d9115a1fac2b14027818a18fc6f4839f09fe01040308501005a4b140ac8013010e0484281917b0a8a11fc2b3883f0fe22edc42680270aaa148c36386c308ce209c17f8d6f0c4615047e04027818a18fc96281210a0200b427f806122f611fc2b387ef116e20fc5db8de902b2004c04390c5004e151429780d9242a03da0a0d2c51bd205640a041dd940643f44f2418b818a0c72085d4810a71031631f81dd06de14042818ba100ce12640c582651902042c93a8273018907761db850104d618fc13086df09fe009c0ee865722f632d494f8cb7095e19d495184b5007639c434e87011a3e230446187c91a8209e40fc81fb161e0a1e4db8f31133909e627f801718b9077631f86df14ca192c1bd84ff04c2005c1358501076e0ed413c92a30d1a042c062d1a709f603140ee4279808201846f8803a804f0984013817681c30f6c1ec80e084e71c4c1d2426b8a02003c01c8041076e18fc27f86df06f60e8426f867504ca0f6c01d86f9117e2cac3f8826722f611fc030855e84cf2dfc0204265893a459a0a0c3b50281097679889e883f3504c617936703f109668bb8c3e84af010401489f8847b03ec2884233940627c472c89e0844738a46bf4201a3f62994546864083fb0b4409387b5195107c60cd83c907f9073600f802105e902ae0558370821b043446141c58efa0c6c2018ff9071e21520e1c15513b106f601d8a348327071c7e24187866643ca0b4c39105dd04d614d887c821f07ec7d740258a1e3b7a007c025078a003c50a8025021e26f41d8889b15ba2adc4538737066624ec70d88a519f2295c44e8b5511e20b3c09a8c9f0a1e0c4c0b4898f0346400c4f14169804a003c50a810f137a0ec444d8a57114e1cdc199889d16aa0b3c64f8add026a2dbc50086f9156e24ec70d88f1020217ec00086ad09fe27ca087c00f142a043c4c7833f1582009456e83c5004a043c4c781690df1061625486d682d3068c0078a15067e1af445288a719f21cdc20086a30bad043e170802502020f14016800f142a0c9c01289f31476226c4538add14ae1cdc70d8bc10df22adc6288045808a1d8405280cb02a64b9a052c0a51dd101163b5850f1e260a9418a4025805a011450b846b001e285401289bd02d2283c47889f30d7a227444d8aeb1656295c5da91df0db61b5c1bd8395021e02e48e582fd0602))) (q (q (ReplayFast.packedGroup 6 0x363427f89e100422694476800102aa01540078909140600b46fe8713008201bc3269063116a18cc003842f1a82049c09186790efa3092016ca03000205541dc89e1131a00b402087131a1a00e61bd8d18805b018432680c4804f000438982ba8043087c0008155004213fc74584fd06f61c4c6864021843e047c0008155292a33844f4401583821822000c001005a281c00a80010072047c01380211b4e154201cc0150bca000494d803913860b3c08f80270042369c0168a07163227a2013c0210002289200ac0210d6e009c0de8051005a000450386b7004e06f402a800f002a016c020802d00c2224c00089e880b7000438986691439005635b8027037a015401680210002014400a8029008200e46b883b700b649ec47a8a03137e3a3c548831b0e59016e0148041007200040108713023e1efc0888001135901460f38a1a804f01440208027005a000412d86f31ce2003c1a986b7014d009e01c802680a3018c45f8b2b00a22efc013405180a200b40008a071b36016a031c02d00c22ef202dca1d14922652016c4ff002a0084000802d24f600a40208039143a270c16787b715fe29ec4f4402d80b600b427f80210002047c0318039214e04444d64063808200a428e405b89fe00045b1402d80ce154c9088063008200e40168667096e016c37440678156019c016ce3f0aa613fc06f80210002047c07d800f06a61adc08889c1043200ec2cd802c822327e412e88831102361c3de8c8d164632644f486b3138625840d340df800248444d640ab8aa6484427f80fb0002037c01c8b3118f218145e781c1038e02ac025837b21760c644d68001023e0084165811113820864294803a82230814547822b0f42270c5aa906c81bf13fc000825680c713fc028c0290029009e00089c28043014406f80270c96018c01086291a3e10f427f810d950e3344523821680c7018c013864b01be00041a986b71282010412d86eb1386003c389803b0123166c0534063804213fc028810d00960004013809112820104325802123f6161c37486c50d861c4c01d811f04b6003c06f859b0dee23043de89c3059e0e9c1bd8063217602e470a82ee821b0004013809112820104325802123f6161c37487130076047c12d800f00a2166c37b88c70e6e0dec27f80631af60c641e283348123009c32580df00a200843148d1f0c0210f414581f309fe2a1a013c001023e0434088825b022e1c4c0138090822f000412d810d023e00ec7388dc90ded044602080df0002047c0288ceb1102527c02f89ac821b0444000811f021a423402092c30dad043601d8001023e01442cd810d0ded044609b800e81fb250467540df80a2008460b8039008213fc000806101be281a071c9831a0e2692062cceb109a028e2e785d109f23c32031c7130076000408f825b07da23045db800f140e341c4ca4051804213fc3168980804f165419b4021802a00a40208021211a1c4c1098595004e1f0c01480410072000406f8c10804f008400a802900821c4c1098595211a08f45228001023e00e407d800f042e005c14483a72146009c02589e907ce02e40288117022a1b2450380630892453a031ca730a6a10c45db884f03b901462ca80e519da064490e92bf00a226ec50190b71349014629c810b106a0b3c6a08286804f428c1a580fd01c63e443674021802a00a4020803b000200e407d800f06a61adc2cd80a71385005e60e834b23a1005600089f8800f40940204001800e0104014802701f6008400b8001002a27dc3438f0f18f232d454b81810a5a479200ac01506f600040138007008200a400b860700a227d403181c705f64a1c1a38c7e802b00040138007008200a400b86db116a350400a805113ee27d43268063038e028c18c82fb0742277c6138675048631e2051c007008200a40138001002e005402889f513ee1b6c45a8d411166323432684c310be355c03184b911d2028c16c82db018a0f0c183853716ea101c01740c58db622e439b8625106e066c0d084290a7900560138007008200a436d88b90e6e000401080172892013c343935515023c3c0258553068e1c1c29680148147009c003804100521b6c4598001002e181c02894c913e900060138007008200a401080170a6223a407d800f06a626e41678bbf07260c6c91988b3116a22b445b88b919fa1f246a087eb19f21cdc05189f704e2031407083b7022216542cc87110a6e14f433a87910f02122c00087b50aca06cc208858e80031f2418d82cf000202843da8cc50bb208148eb81da822307dc159811117ea068c27b84f10389044606687610af2143a070c9b90636416449d80a51c96033488880f4818b202c1e186248147071c027868727123fb44fa4017800e0104014802711d203ec007835300c227c400b89b9059e2efc1c9831b246622cc4568cfd0f921ed43f5915b0366158c2af80a3127e122a00bc02701f6003c0038041002e0dec36d88b719f200a4054c9f100db43f44ef4017804e001c020802901f601844f88c5b13160d1c2888021001e34c417e80b9019e107420c841f00da22cc45687eb0ac604841b99183018a005c3d8406d8042001c020802701f6162c36b864b26161904035868d013a12f2010c007008200a401388e901f6003c1a9803b201a47c45de88c1117e2edc59587f10db62efc1bd8395072e) (ReplayFast.packedGroup 6 0x18c06a87131966015449b806d0002055400782190466224c47289e50bb20214622845908ae3ae416b886902160a748fc408580c61c4c65980010cea29840428c3a81ab00040aa8055001e01b4020802913ee23a44ef8383166622cc45a88ad116e217c5db8d410fa233e447f89f10aa600b45c5939113ea24cc59f8295206e1934831914d0cea19e4612842501a2174c2ca859d0e2214f43be83b70f5a048c7cf838a81a306844b34063800201b401d8063149203441298119001e166c6a140638002055401d806d00c6338c007859b177a231467c80d51db6038e4998c9716d217644f240d581b2034e413863e80c70004844806d00c600ec60b92a1003223044628e7114b9018e031806d8002034c03680e30cea047c082862d01f618a41a38cb30e26141c844803b001e166c5de88bf0fa6045c8cd80d50755045e000815505ae092c47b835f06f60bea07dc0d300da038c082862d023e0d3c27f80fb0e2601b4283800f0002055401d859b1d7a028a082c675023e000460688190c42119428384810209038e03680d301c618a44a48d728223003c2cd800102aa1bdc4628cf920c20f82071c06d01a600040aa80e3022232cc69187130076294446088bf118623146c387f11a8233e47838507001e045c4ef8cdd1345045e2cd8c970ac63b6c5918fd513ca04a43a5891a8227096c4f48f09001d0446089811113d2039c4ca411181a6044c12d800f000205540888412822701b4089834508d1044e03680d301c600040aa8507001e03ec088c7130076166c051884b15ba1bf207dc06d0a0e003ca24803b099a166c26b40e389fe01b606986b701c606f43898001018a01b450340e38002055403683bf01a6038c4d288ed0a3e0c8c17b80fb131a1d744f089f119ba047c33e892514063cd43f188831e460dfc3a840fb8002055419183bf0a3e0bdc16582351d2e3bf43f187e10fbe1e8c3e487d315ba3b8c55b853d0f021eb401989e11f3e2d0207bc32503463fe45068f2481c701b406984130e2600ec000815513c213e475f862d12f6104c389803b010239ca069c06d00020554020802901a627c4030875d070626347e0884d10ae2cac39b8c711e22280c29589a481a7034c316804b0c520104014800101c62de44fa864d0af9038e069862d0139034e02080290002055485280d3068a2c9c4c583b921064892069d0a5013b01044a2800102aa170415a8b32810f0104014800102aa0ee453f406d800205540718087001e02740208029166622dc67c806c813b14c4071809d01a618a42ac86d1175203da069c53101c602740008155010e003c1e6855922c2135c051884f109a215c6c38bb70fe21cdc28a85631456088421882b913410276298809d183a1f0c0718087001e0f3400081550d6e034c2e8884b15ba30cc07d80c50379034e298809d183a1f0c0718087001e00040aa819701f6034c0628a6681f7047c4fc89e909f23a4c7a489a881a702741f587c301c614c41a38087001e0f340008155018a00ec75f8e5109964e4446080e51b0e2a0c7c8409d868e021c00783cd0002055435b8713007642247288edb08f2132c46088bf118a103c22480e5045203c407987c90fa633e42e8819701a6188c0fd8097013a4b8425f83f3222e0b5c6e7835f0376163c3a6824d0a6d02761a38087001e1c4c01d85310002422426580e5079a055472888c519f217440cb80d3117e1f4c46087c908f211241ef85c30139034e3168794813b065c0008155007a187c0fd86891892025c0ca812107e6373a043c0e300aa03ec01d800102aa0f342988e51117e2cac04380410e2a00a436b8c1d1365021e1e68055007600040aa8e51118635044608bb701c614c407d80f704b6438c492808101a6143429a8539088a11240728a95009604443618ee70236021c06a809d108d04460408a9504b6034c368803d17b6303430f85471e0e1a24089864b117503ee02a803b079a00040aa8e51118a33e445f87d311822edc3e48d870a62038c02a803b0aba0f340008155299600a45918539189a445c7c580411db603c4282825b132218a415640f780760f34298800102aa1adc18c8345068e422472882d7063e230446288c7045237d407680f31b0e1f245db8cf90e6e14d44c1910d1db6445c8ae8f23081e0dfc32c40e381c6015401d80010eba0f3429881551ca2231467c8c97045d038e000875d0a62055400780fb01ee14ac31482a3008229ac87e884f10ae2edc39b8c9b01c503de07d800f00021d741e6853102aa0444647871300762c6c46088bf118623145db87f11a8233e407b8d071faa23541178f1d0b6621ec494411181f600040aa875d008204440278945273e0ad42e04111808200041e6851b007503ee3ae8e65001e0f344658bb7109e3d0206fc00103110316a24904281571c4c49b4051a3fe0142053c0012031019e33b8cdc80b7279c4d5800102aa1adc1dc805b037a079c31a8a1b00ce1f8c3f087e50f7a2cac6a0937718e204cc85280410cea264c4678d9c80cf0b2c00081551dd640144e090a51325016e4d5800102aa0ee4165805b1e0640144e08993048a018e31a90a480b71f7c27f8add00323fac007402d805200049b58154804300040aa82d722123b8c7ab8ffa800f00846c684ff134a0154000800709f618bc18b85ff2672431426e82f2800f)) (q (ReplayFast.packedGroup 6 0x5544e083b913563bac0f38b5a804f0044004800102aa01540078607004e010498084fd26b201847d088930fc24d42013c60700020554008800900423abc3898019004e09a46868a2306f605ac7d891050cea385474589a5135223642ec80bd103a2ee407888690416022c4a7402180a20124010802c80a3012404280410e260024008801700920154004801100021c4c0538645015900b6004801108860502010c0010092015400780090022181c06e80191d6a3f7c1e6809d0041006602a80090156009a004c0110002055400480190291002602d84ff0011006602d84ff00a2181c00c80110002055401680410e2624dc303856880b70144303801100b6034c3898087154618d41a585531751021e069805b010e0044000815509fe0e1c02840d38002055427f85310022010401493590db60ee44dc88b311720c6c91987c90e6e3d7407040878e26435202dc00109fe01443038019001e0044757803b0b362ef446088c519f2038c3da405189fe0044028801913ee016c853800f0aa6484410c80d316d1014627f808701be154c02480510c522ea406e4051810e13fc02894490e260376042804080a3015427f80110002037402840df8022021c3bb823b09fe0004757815507720df407c87e30f7a0a0c03d862916f619ba043c00102aa004427f80870076422406f80411a462ba407b8417265e03ec4db8cd9130903ee000815500223abc27f80870076422406f80411a462ba407b8417265e18b41be8ea51312088494580fb118222fc46387bd0fa6417439b82ef1eb2327c7e6835f018605b207dc00102aa294460684490dcd03de4dc89df05d2262c1be87e70346366459e8a9d19f23e6c073c12d14a1037e01d800102aa422427f853100223abc014935913720c6c7d08dd50f8e1f8445f83d701c1021e27f804f01be348c04340df80aa13fc0088001082e03763898fbc81ab00040aa831b06fa0ee40088eaf1f42155c31287c70fc248cc67e92eb03363c8c82881af04da076c186878d0ed63c4a015c00102aa0ee40089359005502f62ec83b921162ff204ec055010a01040088713014e192c70a800102aa3abc10c809d133a523c5ac409d86fa3a2c46c89a31352176457d80f7103a2ee421587d511061f1c43484c30ea5021600081550772004401489b901fe268a036c011137634ac02a8893001d012e00081551bfa28f422189e709f2012c031cebf0075012e00081550e263f6c020404981be0046036804b00320044024800102aa018c85283050a4200a40208713007639c443140638096004412b801113d201b40318635009600640078049013a021465987131de600ea04ec04900da0864122803a810b012c0368019001e004446d40638c5e018c008804b00da00640078051023e00040aa80850076166c37e88c519f2044a042c06d00960064007804900221c4c10c8cb311b5018e00889e880a3047c020929b005240944ef404b8096012603184ff002227e4008804904b601b4042859500c6014401480410e2636748d78289290a0af46214085802201244fc89e9192e213c6c388e680a313fc042404980a20d14024862f22e6072203fc25b1ce5018e028801100da018c02080270139018e036805100920374008800102aa00a4030894100c601fc4f880071e4200ea03fc00102aa01b4031801100a2012406e8a6b00c249ec22982d718e5019e02a800e80c7264c8638a0480a3018c0208029002227e427f806300a201b403f804080a301b4033805b08860142033c063008201b4014801113f2010402a800f000205540038531079a224c5354063802201b44a28063004e016c0008155023e0ee4033892f10fe0972033c98301ce2682031c01104b6047c088803a804300040aa82d701ee20fc427855f0ac6173c2e885790942049c97185d90f1640cc436842b09722052008c01100c60124033806d0032021c1a780dd17c61c4c7388020802301b40318067003200040aa800f05ae03ec06a8087017a004207dc3af132502f6000815507720b5c05e805b01ee1f8c4278e971a16268207bc7c90f6a176487740d580ce018c0368019010e00040aa82d7001e1adc4c589df2722068c23081bd0e26342c49b884b12662be2043c041010e00a484140d38b3600ea042c019001e00ec2cd80011ab20214462407f80c20082033c4ff00fe323c389806300ce0276000803b009201b406e9089045e4a8446088c3118a231c3e48d4119f21cdc2938677013a08b47e0409d800205541e685a50b4e4a0c476898d1e9603da033c00102aa01fc64787130076018c0368021045e0db4033844280ff027403f806301aa034c0208055001e0184036800102aa01445358893000d01464d589e700a2264a069c04100c2000472180d281ab027403f806300da00ec06a8e430461027603f8063164a0d1404e407f80fe1c5206ac04100c201b40318021807600048448945233a008203fc04100c601b4000815500aa003c03f834509fe29ac27e806121fa22bc427407f80da01fc07d854f01a903ee368893d033a18d206ac063127a0104030800101a74e7c45b808599f2028a03fc2ff05f6036c02a800125520ecc28191690502195c03f406380c6012e5bc80d901a6012a031c00100c6015403680d50e2632cc49b8521010a0f3474789e1121210c428f9032810b) (ReplayFast.packedGroup 6 0x175478e80d0831305ec03389b71382018400086c111362ed447f89bb0cea270c0c4860503c631e20bdc067136e270403080010d82226c5da88ff1376228c6a084f9133a05ec14392570cea270c32581898c82041c96941818c961b5c0be417b933a363c785864b0cea270c321830b11923f1403f41779136177c5da8aa510d505d685586da82e70c9c191808e82db165c149416988a6249a034c06923650226348808882bf3a1c6d4415b8aba1632009c55d002505662ae8510801f1614007413d827a003a0aac583001d051624a800e8103020400741418a0e003a09fc501001d00b6359802c826f0c8c3a84133803e1dd2098c5d902e504ae1c48084824b09dc415403f807e0212091c6b3055d047e195817a823b03cc231411b8666244208ccd4b00a103a619280e88113022410e4117803e121208ac02310e9044e01187c082230c6c625407184c201c2086c661298d042e1f8863e820b0c9c00440ff9756022a07dcfef00f1000600093ac81f300044ab40f78002256a073c0010ab50396000813e809b000402640e380020a1206fc0010e810376000922681ab00049bf40d380024eca05ec001273102d600092de815b000496740ab80024d12053c001236902760008350811f00044d7408b80022402043c0010e2d02160008a3280ff000438c4079800227aa036c0011411018e00089fa80c300044e2405b8002265a02ac0010c6d01460008a26809f000450f404b800218e2024c4870ac901061cb815e807f282c65788fa807716fc3838e04805b176c2ee865880571eac2b08f9f11c500a622984c4804f0004193835c804323fc7fd401b96663a5200cc00100aa003c4ab855e802f000420d4011800235aa004c0011459001e16b908e8003005c00486b7003606f4008800102020084020802913e228f40038a0480030044004800102aa009c1be83b9131a392c3f38cf9011d0046013831b000205541be80190f7a07343e4801107723abc1e68e391cde00ac016899304161f3a016c02b000205541dc8027063600643e48e6f0d6e006c0de80110012005c757803b0f6a1834025802c80770f346a4402b800205541dc8027063600643e48e6f03f60f345db80170c5a34ea00cc00102aa1adc00d81bd004e0df400b87e311662fcc36d80410e26006402787c327f1006635b801b037a0004013815506fa01540078011001222cc36d80410e2609a45118fb10cea0ee43f18fd900420c6c1fd82c50faa3f340948f5d1d5e0064015899111aa01e42ec881d10d22542015c6b7003606f4000802702aa0df4008800911661b6c02080190e2609a45118fb10cea0ee43f18fd900420f34427831b002e3abc6fe802d01c6311440e810b08b208a448940218012263400880090002015400b8eaf0e2637f43e194ed014e27844f88a031212192c833401b804e00040aa837d077200240088eaf00361f54460835f2542294412582b10cea047c60680b50c91006e013831b000205541be83b9001200ac00d859b0b4a00844c68e4b153a039a010c00900361bcc73885a70b4a166c015800102aa0ee43e4802706360044757837d0f7a0bbc0528ee3020214042fd8f1313e23a243b68f592769006e004802b004e0c6c00880011d5e1f2487581551dc60394010837d0f7a311c0e781d707720bbc05280b9039a35d400b8e510b5a231c54e83490e6e3d7449d8bf300363c4c34581970eda04544f08429007d00ae013831b000205541dc837d1636231c39b87bd039a008462381d70f92456c0088eaf21d6006c49d868b079a3afa010c021004e0c6c000815506fa0ee400b821f001200447578a03250623d458d831f192a230445f88c701e603c45db87d30e6e0d7c00d81b513ca3cfc22a4021800205540158e5100422302015c0090de639c403f850102310086013831b0022000475787c921d607ec3de802102aa0df41dc8017001239442d688c700561cdc46f4021804e0c6c000815506fa0ee400b821f00223abc35b83cd16360c7c45f8229192a1f4c1af81b51636231c39b831b06fa006c4608bb7063e03c407983b9004100ae317800102aa0d2412081c7188d009e00b8009002200040aa8d2b004e0c64574802b137e26dc6f28be109f226e401480410e26018a013c011001226ec695800102aa0ee400b8eaf004e26fc024803b12da325446081fb176e207c29a8da51381012600880091376005c0008eaf00aa29f45f094ed13721c4c1ab402b802200244dd8d2b002e087c0008ae9136e13e4015803b12da359446088c3118a27046ba8d4119f228f42ea89b907ee10c478e865115e100ae0088017136e13e400489bb00aa00ac0074027802200244dd800102aa0ee400b8eaf0d6e009c0de8055001e29f44db84f900573d244dc8a3d00da2702013c011001234ac0008f4327e5005e00b804880431f3c22a401780420024008800100aa003c013805100561794314801719a21c4c78c8041087a4d64086864b19d61f844268cef21fa03544dd402b80a200440048e1500b626fc4ce802b00821c4c32289c280b70044004800102aa015470a83b9001e3abc1be805b1eba3c8c1fd836d1352236416482c500c201049dc94030c661b742ee848280c3002402887130c8a26b202dc0510002055400487e10fce3e8467c80410e26191450383cd1da1014601380110002)))) (q (q (q (ReplayFast.packedGroup 6 0x39a0cfc4b9150a09c20cdc19f0baa0ca4117417f8392175a087c5d10b9e15e427b81c881df1af444d8bb50a6a115c4538737114a33e444e8b4f01de05fc0cd8ba682170b3c0bd40d18c9e307a032c1a1172900e602e802b000200e427f806d0056018403c863f03563fcc09f808b01a62dbc2658479059e03c446088c5118e112c3de8cf90e6e163c64f8f1d12760cc201cc039027d00f62478640807300ac0008064805700e411e803d0216534c1d1802b12b20ee4087402b847a00e401e837b074642444a4810b29a61b0445387371136295c44e87d3169e019c24f83fb07fa034447689e11406273c28f81a11cde381c164836106be0c4c094802a81a308f401e837b007242444a480d102161b04453873707fa0fec1d1889b176a019c24f81a1033623ec0879251058a0b240e88859089e27920e8c0670d82226c5da88cb0b2e229c39b8a5705ba07445c18cef1cde03c42998454821f019c2cb8b5f1395042e085803d0746422401c823d03ea04fa06ac4ed0b321752068c03d074608a411e803906f642444a480d501a24d1c36088a519f20ee46d140d1893e1b04452877b1722229c39b889b14ae228c436880d07f60ff492882c50592068c0cd81a101a24b8c7fe8989130e1a2c11a847b1cde264c224810e805706d40154229807a0e8c844837b007204fc1149089214108a6854899a84472b542fa41f59c8a28c20d9c299061d058e111805c8297025424e9252807b091c01e40e7a6e61aea06ac039047a08a201ec0d501ce052c03380d51f961bbc3258c8f007208f4a6986c111362ed431f810702c607440df81c7009600f40ce859728423f9492b89e6833b279450188ff1435039ea0f80db0dde3f2c073414b81aa042e0438c8e81ab00e4a69823b0dde192c4a48067007208f436088a310da035406c863f03a247bc615804b1ade071c673810a81ab1b044528cf901aa281a085d27b186e4bba06ac5971e8101962cd8c84807300246478949010e00e403286e10dca023c0338079009613fc0368d371d26014433a91370285019664784ff00ca0dec1d186e303860744047804b1d160144034c1430d0e44da032c6ef283e019427f80f900f213e403481c30c9613fc036814b1856426c047804b1ade363c44187c9007a0352034c07909fe01b40278069029601442fe808e807300240858009129206740e183b900b601e401c941f0dde036c073c0e70832437a0cec3a31712507c331825901b602740ce92e880d313fc06c81b3029601a46b7804b19ce07d211ec02703a205ca11dc0870dd908d62ec8679159905fe0bf91e28467166c5a94231814a0332117c59d0a7908b61e0843884370ccc45387371276086a0f6cbb503d908a636085431149088e58b813e84434694042421d80c627d44998c36843337ac10b85df0b1d085e6f586130c22083446941e383c6084e1089412828b19fc15f40f38d120512026c0f301e2013205fc08b0a1e013405f83128413021403c80f9184108063498e86828b051432041ff85fa0c040f7809c83f347b4375815523f507de17e82fb292e07ce1bb9183002907260d0819b10a906ce1d18c2a83630d7c1b38923024e14f20cac23f1f5d05ee4db89c300c20004038860711ba019c37984f90d82227445288a715d633e439b817b00fe1b540ca85950b3a16646958def076e069c8d684ff137229ec28585d703421e9a0d3c6c11146350483f8c27058a21f20cac06100022d7a0bdc06100021b044528cf900e251246958c96826311740658769100901c60e481a7138605ec4df806100021aec45387371146350444e87f115d62d3c0ca86d51382523c46e8067026206c461a94390bde1ac421084e9094e04e4200840318060edc1aa837b136a1ca4711837106e6051c0a9806b00e2294c28b84bd0b0e26e209cc4a70336173429e81390abd06c609881a702f626fc03080010d76229c39b88a310da350444e87f1032a1b544e0948f11ba019c327865103620684194833b0fb6066c0d0853d0ebe3b54357839d0b9a0d620d8c9c302f626fc328864f0c96069c03080010d76229c39b889d15d6065436a88dd0802100c1db835506f626d43948e2302a61bbc28b8dc5137104c60d3817b137e018400086bb114621b444e8b4f1382523c46e806705920b140d8864f0d421a940688ac316ee06cc29b879105b60a6420381308367018400086bb114a33e4033859d0ba906c616582c50592018435d88a519f230d40d881d90f1a18ec28741af82a206ba0c5c4f91746062c554819b036507b62cb881081df1d7c3fa80ef1982355a0f3c6bb114a33e4451886d18a22174215863b08b6070440287fd0182138448d94388393018400086bb114a33e42bc80668383116c3ff88050b5e082427041b38a1e06be48d8c24834f05eca478061000229020cac00102f601840c8c9bf19ca271a057cc79015e24e46f4418989f23c2c35782c5030211440c5859d0a6e1cfc2eb80d103463f5c9f1418189f209d4785847b032211ca0bdc061000226dc36088a519f2228c4068d4109f205ec10f818908f611cc0c0827503233f5c649418180c20004360889d165606020c4c067136e270403080010d82226c5da88ff1376229467c88a31a8222745958451032206064e181810311064627c806111ba1abc27f89b90a1603442eb418b89f2) (ReplayFast.packedGroup 6 0x4b44608d87003a0526003811b00c504b602e8087013200740038063025a2ef402e412d80c219fc33e808b0b36169c37a800f028a143c0e1873b06fa3a94797812d00860fec49d88090d4610cc03c8c0f163d016604c801d00ba013c0038063010e01644608d87023729ec03c40599fd606aa00ec0870132007402c8675000e29d4000865d0dd22ac40b3805d046607f4083c3ad051620e202cc65d0dd22ac40b386430c820a04546806a803b017402c801d00022b8a00ec00700ba007402c80010d7622745a78b9d11362b743aa8f870cee041c50d400f8fba003c0aa91fb1c49016600e8099010e017400381ab00b21d5465840598d72226c4528add19f20d6c02c401d8132021c02e8007003a29d414880010c561aec0a488a31a82033433a8cb103fa40f2066c65d0c86190446492d31f8900765e1805d003a0fb202cc6b9113a1fc40d58e1b1866166c8d2856304fe016200ec05d0cfe19f433a811b0132021c51d889d1146226c45288a716aa35044068a5719f21cdc06683c51fd60c9c0d589bf15222c3c64f893b03f6189c4f2844909f211cc23d8ae1085a0072066c05d0132021c33f867d078a3fac19381ab019a194432786a10802072407fc0ff11b9033619383c5169e181c8a0840d019a041c4db41aba186003c0aa90911c49046e02e83ed000e27d4003805d0cfe19f44748607078a0c9c51d889d1146226c45288a7169e350452b8cf90e6e277c9c88ae10a1e06bc350840d019b0c9c33f867d09f2495c6128ae10592051403b878f0f3a226410790ea81330264004409b9f163f8418940998d72017404c926f1135026651d80cd11362b7404c805d262e026a066c0992639026e58b81408133021c02e8007013647b404c8001023607e4375837b23f612dc06686050356071c35e8589113a226c5aa8add13860bb40e682d513f221741e58e350a7a16bc21189e88237021c04d809923da001c598800f13f2000435e889d15d614544528cf911362b743f8805d1c6a166c1ad85d10272173a04dc08700ba001c04d81cf000227e44e18a1d0d7a226c56e889d11fa041a04dc09b000e192c6e6811b03ea12ec89f411b93f2000435e8a1d000201744e1889b15ba22745a79141020f2d3c5aa811b15d638d470d910320ba3cb4356409b86a6021c02e819503aa041c04c809a820f06540ea805d06a6021c08381cf0137000435e89c316063dcc628889b162e03241e4809b140d073e1d186ea820f073c6e684bb020d075604381d503fb47b40fc800f1661075604381cf001e05548fd86eb020f0654003864b020e01ac14691fb060231b48b441cf810e07f45c486f106f6287400086bd11362b7402e89c3113a2d544538737176a295c3038a0703e20e142d081cd00f62c3c16783d501e207540e7845483fb0654003864b03ea041e02e8107043e270c00086bd113a228c44d8b4f15d62d546a08a57143a281c74d8f2d02360d9458e872a83eb0e8c11d41d185a20df48208bf0833b0c6400091a302e5065600389f8829f14f42878329123610cc6ab411d89561452083c0091cee39d44fc889d169e2d5450e89c3135a3d1408d897103aa405c21586b30bba045c17840e7853a185a066cd21058d01a610f805480731df448d86a880571aec4538737113a2bac74d892310120ff40a78c50800f13fc015800700720744066865d00d10336028807900ce02b669b806c8057041c01580cd02f6000400380e7032a1aec44d8bb503ea13fc35d889d16aa2afc453873711362ed43e9806703fa0df45f880ad032e3d8c0e393431f8a0154210821f023a279c4f0859711f63e740ce881c823b1aec4528cf91146203427c811d08fa11cc50284511a1609220fecc7d13a907d60bd806705a213fc4ea89cb11fe4fda0cac00701ce1974066806989fe1a1c321814300d240b43158194833b178438d4107800e19a401580cd02f6019c073865d033a1c1431f810704c2191c9628bd10b2e11fc0908fd31139067632e8163996a18fa08ecd1100cd03be69093ae819b001c02e8087113e19a44eb83bf005600045818162815b049c49a400781de02b4015803902f6067402780670a260004108805103860b440cf83b90bb20df4045919501ee32fc40e800703fa1f7c3dc820b10d20474078893b05de2ddc06687630ebd02b6015800100720674077804f005607d43e387e1015a17742ed81c302f60df40cb860701163c8c52f8db5044a03c4108c4ff00d9065e1dd9030815b03bc015803902f606740e181f50fc21f1c1be82d107723c8c5f98e4b07f624ec0cb805b058a0024062868704221ee43e880ad06be0484125864323361b8492742118c0e0b44027851305de0bb40e78cbf0462083c3cd876683eb00ac01c817b01de013c0ce81c305a20df45aa82ed039e075c3e9806701160ee4056835f049607d400485db0bd217ac343874d0c9213dc23f84ac83eb00ac01c817b01de067476381c281a317640c4867b09f2034411a817e833717b42f140d589f2068c7fc80d50335067631f84ff0072019c0e880ef00da01e469b80510d0e07d48168a9681df18fc0e884ff007200ac0338001020e1aec44d8bb511f611240fa819d0d76226c5da806711962e0c47d85970a262d7c4f380ef10222b0a0facfaf0d0e0844025861e83a30024073c02b000200e408380670b2e)) (q (ReplayFast.packedGroup 6 0x456c0328fe1005901260078195001a05ec00082cf143a1af444e881d00732d5457585dd0bb63a6c0c3811718a100ae0eb838f00f500561be83b9012236d2006c007001a018c01c8015038603941dc804900a200ac0258173011e29e410282cb0f8e1f2c57587a50a2a08ac035c4210325012e006802b0072005432e81c307720394003806303de3f1403c92d3084213e432386410a2a092c33a882310522bac3e88d41109a0d7c2dc8fee809300e400780070056197401740158072003c00a83a3005619740574039800e0034031804f0092014401c80e5249201e201cc049001a013c028800700c6022c01c808f00f2176453d8db907fe06a201cc02b00920034027800700c600e402d8cd900f10126006800f000e018c00a802b01321a1c024804b0c3e1884232823f1945012610f804f00f2037c53d84f9158a20a45758d87101a213469e847d0bae11247fe84c10c9e11fc3c4403d8b3208ba01dc09d03ed0056006806d001e019c00380150056197401780511a6e01e201cc343001e019c00383a300720254a0d92b705f6192c24e8a8902b6078401e80ce807300340288343009e001c03183a3256e0bec05c81c70a2e2bd454f4015801a013c00a8078805700340044015801a003c033800700c61134036400d801e00ac00380150cba00bc01c800d00760ab442e84211f8a07bc02a400d801e019c01c80070056005432e802f001a1ae444e889b0fe2295c42e842112e63f1423f81ef02e633fc7fd400d801e019c01c802b002a19741708353074636840a58095064e134424e800d0d7a07a462886410926123444e809f017211fc03587f103fe051c08080cb0ec21dfc8044039800e003c01580150cba00bc03388e913ee0c9c35d88a3113622946a0880d14ae33e401c803b139a0ee4490946b03de3f149c889df084211cc307818880770e8c0574039800e003c01580150cba00bc19386bb11362ed403389f10b2e4d22017c68702860a3c321823f1f5e4b4c0b7902c802b00540ca802b1792145428b8421017231e48e58e5d16c1005600a800f00ce065401585e505c228ec4528cf9113a2bac591889b176a295c193802f140e275c4ba81ed1241005600a819500560c9c62886bd0172228c19c87a5038e07bc51290cd13590056007802b032a00540338bc50c0e17941708aeb0a2a10845778a3b02e6226c4528a57176a33e4017caeb0a2e1454591803907720b5c6da80a5005e207201cc9cf0b2e15e487e90e5015100560078015064e31aa00ac3a3148a0ce48e581f3002a02dc8be8089127100ae0078067000e00ec01588f513ea4e2c4e98a3b064e0b5c44e889b114a314440e8aeb14ae33e405285151cde18ec2bc8107005f3de40dc819a805700ec007802b000e029c0078067147622745758515114a33e431d85171646229c39b889b14ae228c6a087d3007215e402485d9005d0126193842b14ae27544908a5f0772021c16e809101420dfc08a4039864e003c033863b15d6145c28a8b231d362d3c37986070af200bc35985e70bd643fc082850f10fa030401c402f95d61454215851716463a6c3f8881d05ae00bc3c1881709160122054cd0711f6232c03280f10261029e03388e9139a1ae419383b905ae2274451889b114a52243e98d41101a295c5da8cf913ee24842bc868703f63ebc22488fb13e2035c65189df0496060427a8e1d036100ee007802b05c2019c00383a3012a127405388f513ea28ec193889d1146226c45288a718a22bac4368a5719f21cdc28a863b0af207742988d01007602643888a1b076e029408380a9080e07046858045042d041e359840b036502a619380a515ae1854022829903463a74213877d0801029e054800f00563ddc1d180a701321ae444e8aeb0a2e02e419c81c713ce508432580ae820b17c435986d3020d029e054800f0056019c7bb83a30de628ec44e88a3113622945a78aeb1a822ed467c851701720ce417e81c70632029c28a842b16463a6c5da8a571eee04142f38121025a15e432881e710a62b5a096cbb511f639a40f6869f158504867bb8a050af219442cb88fb1b2e026a082c63b0be25084359890921fe01942bc887d092d029e00783a3012a127403389e1035a029a054c00f000e02a4003800f00561ae44528cf900ce15e445387371136295c451886d1a8222745a7832711d20e8c04a849d05c2340401d8711076e02644fb84b9034a043c09b859d0a1e1e34082864f123605fc3528150820b087420681d881330e8c04a849d1a0200ec8a9800d0132294c05740a98d72229467c80a900cd02661d18ca518f206fc0ab86de8057287400780670d72229467c889b14ae228c6a0889d15d60654591809906a615e408293710c760b5c01590e7020f43fc29e4099801e019c35c889d15d606545918e9b114a33e444d8a57114635043f8810513ae469431d83a3017221742bc8339085607cc0908565090e206c40b84e1005e439c87f409185ae065c791836102520892043c1a107020ff2017c12f005d01661a080ca803b34ac5de400f80ba021c04c801d001e29d4030805906a602440fe40598132021c007865d0dd22ac40b38a75000e041a007c00f1182361c00e8149009d003e00e805900ba003c06986fe801f016402e86f9003a01742cd8099010e0efc00781c280b3007402780590002) (ReplayFast.packedGroup 6 0x12c043809199ca28a2043c00500961aec44e8b4f173a226c56e88a310da475402e85d90d02386c15b8b2b20be0e6c48a407b8c9a081a025c005009628849538b2e80971aec44e8b2b242a0014025817b002a01ec00286bb11362ed452b8067141623ec224806a80f701fca244073800a1124343889b176a22743e9817b141640b43248535049616546f783b700e629b44ed407385a22c2a035c0051f5e07ec1fc801680970174025813f000d012e016804b0d762274595839b0732485435d88a519f2226c56e889d009223d4194859b046633ac0a2869f27a1012e0028a210d7608cc2c488a3114a19fc6a08cf9000a166c482818b13d901263298ccc807303cc4474037878a139a016c0050321001e0028007009e0214012c0631b0a01e2003c00713720c84002800713fa33944fa4007800e26fc002802c800f00040038025006d001e00280370022227448282cf205e001a01bc0051aa6271a015d3db1441009635e889d15d62d54595905f004a1acc015402d8ee62882015c5dd0bb63a6c01640258d7e227482e86b9113a2cac82f879f222a0b5408a93fb151500560028a2e801f145c0314007969e2bac40e8e9b1e5a001a006cf3d012e3b8c16b83cf02b9001e28c882d01861d2a002c005001e019c0038063011600340bd8001059e009400a81c306fa0ee4415806b1bfe1f1c3f0884d14be3d740cb83fb0af214dc28782c90ede026c2cb8f12802b009400a865d001e00340bd8007000a018c16780011b4200ac41580c7018601ac3e387e1109a220401b82c907f60edc01c85bf0e2219d407d403980ce01b487e8078806f00140078067000e018c2bc863b001a05ec167804b011600542f286d5006e14c40248329093e47ec01c406b801e001c0028063002a00340bd8aeb16aa1454035807a80570094006800100561f1c4268881001e00340bd838f06f600e6002800f00ce001c03180150cba00340bd82cf0096179436a80af006f022c03680f91cd2043c27b8e071c3a1e9c354402b802a003c006817b000a00941c78353000e018c16780010096022c2f286d515d629bc28a851708420bac043805100f210b4211832906761e9c19881170f661784105875904a201cc3af8c2719b60862012c009000b0034007817b00021af444e8aeb00ce009428a8421114a33e431d8beb16aa3cb40488abd1136295c451886d005600542f286f3000a3f140e382ed071e00dc2bc838f18a2030c31d82710d161ab473485d71bd60fa42fd40378d7a229467c8579113a2bac28a8c5101862fac44d8bb514ae228c6a0803712f201247eb8328800b1af444e8aeb0a2a314406188a519f218ec79688a31a8215e4512800510390096015800713ee0034007817b00021af444e8b5501222af44538737114a33e444d8bb514ae228c4068d41002a019c13889f90cba00e47b18255004a038404a83b91b422732012c0650049025603389f101c216fc1db87110cea06244ef40258b2e2aac6838f9d004900e6003800f00ce00340bd802b00021af444e88a31a82229467c809116aa2af444d8a5713ee09c44068391071e15e4087859d0d1600e429b85d70e7e068c1fa83e91fba15b4589830f0956010c307847513bd0246006810b001d01263b6853d01ea077a015c00f00ce00340bd80010d7a2274575802b0de6145421080870d7a22745758f2d059e0122043c015001a003c32e868701de3f12024c6bd113a2bac28a88a519f218ec591889b14ae228c6a086070af225e47eb87c513d100f601e86bd1136295c4518d41113a2bac1b28979092d00f608e87a7071e387a015c00713f20054006800f000e1974343814325a634840664015802a013c01e800f00ce001c006817b00a2018c0458001059e067c0258049109a18ec2bc850f00560c4c0a78af51d3500aea6d8ae70055012603182cf0096067c2ec808b169e2bac092891729b629bc28a837d1236045439187ab0416225201ec00d0002003c00a8007001a05ec031803d0f8e21344408063059e0124025c0c9072220aa024c0670af218ec1678607009e022c37989791e961f1403c403d809e2bac08d40058bbe17842d780050ebe1fec7eb87c5086d0056006800f000e005402440398d16229467c88a31a820ca401e875f0ba6012c3574015800205ec03386bd01fe227444d88a514ae33e400a808700722a4450d863b0af209c47b985370d060de440e40398072021e35e889d12663a42025c3ef07ea086a00ac17b00ce1bcc0258014806f15e428a859711f643f487280370fe5012e00086070d7a22745758f2d114e1cdc4528cf91136295c3f888a301fe00e4548863b103a3dcc28a857912f2102c6a08fd70efa1f140e286af022604e40dc81bb07820aa201cc6bd113a3a4435986bd00722272016c11702e20bc200ac00101fe27d40bd82cf0c0e1af445387371136295c44e87d300ce207482e85db005a00544e6402d80ce05ec35e88a519f21a1c3799391160e277c9c886bd1136295c5da88a519f222745aa82cf030e00b44f888a70e6e228c40680870096167478e40878d7a226c52b8bb5114a33e444e8b55059e061c01689f10c0e229c39b88a3101a4e444ef804b0c9e13ac0d3404b859e061c189833101aa1d2c39f804b014a02841db8cc51cd607ec91d809e80970b3c0b28b8d008617ac23e402d8b2e))) (q (q (ReplayFast.packedGroup 6 0x1d1c4e6402b88ae1c6c1668d90803b1afc44e889b003a2072010c0070db61b5c13d91df18a210ec02b87671036000c065401d94ae2ed40c6401b8056019c00e801b015e01ec05386c1113a22944538aeb19f21cdc0708021014218ec74e85790bae15cc48f40218036007401580a70d82226c5da80671a0e13fc04a401b8002013401086bd113a2bac59586d70c96006c0f7802c803700ac033801d0d7a22745958cab0dae192c44d8a57114621b401a807f006e006c1858675040621941db80dc80371af444e8b2b019a006c6344021803a00ac03386bb113a22945958cf9014613fc00d401d8056019c00e80af013e01fc01080990d82228c44d88a51a8220345da8cf9031223fc33a8015012a05f41854021803a027c057802b00ce024435d889d114622945a78d41101a21b467c809909f2330c068401d800200ac01e804d00aa1aec44e889b1656295c5da80fb0042388436b864b2696043413185ff095e0072010c06709fe00842ba404da7421aea01ec0010d7622745758b2b273e07bc4ee86d70c9600b63028421166600b201bc983168a267a01acb0501f500b628a89cc805700ac04f809b01822b92015d27f01ae4224572401da5a600d422040198e9e1742003c2e10003000400e8085017a00ac0de8067006e018c36d88b719f222cc5db8d870032179403082cf000e01b40b68174800f007403f8085005606f401680bd000e2db403c8939235e12c201bc01d00f200ac0de806700c202145df88b719f243f4108402d800e007401581bd00fe0314004402b803a01840428037000d0076000802b003a2674165817b13921aec44d8add1c6a229c39b889d165602a446e8a43260e414420085c702390076015817b13921aec44d8add003a001c015817b005a18ac4e486bb11362b7471a88a70e6e227459580a911ba290c37c930720a219d4743815f1aa248b40b5811c80570494000804d012a1af444d8add17820004092805f0142013404a86bd113a2d541678f591136295c8ad8aeb015e00ac2f280070c0e00f2026c12500be028403482cf000200ac2f286bb113a228c44d8b551a82295c7ac80990a1601344b080af065221dc10f80070c0e1e9c87f80d51b1e131c342404d824a01a404d80010d76226c52b802b010e013400a800704021a1c03581e3150248b2026c89b14ae22743e98b55024a0b3c000802b0bca001c303807b01ea02dc1be804c80d304941e282cf000e017c05080af00021aec44e88a31136229c5aa880d15ba295c39b8f59193e16c437c8b0f0cea05140fd83290c4e407c04c405f824a005409284ff0002001c35d889b15ba295c082809b00e601aa026cb5117e1010e71a811a800f044c0388001014a021404580bd00a20b3c021800700c617945df8175116622d445c923319fa177c2f087c91a821cdc06185610b5e1e3402685e100fa076c091806900bd01f682891d700d319e4116404d8ca6195408b4043822601c405282cf00a2022c0428001023201b452c8129116622d43de87c91aea32343da8d4100fa0444138915b0bbe178403c84531d62010c0848537009a1e442c98cc503b6182c8eb404380f2071c0278051010a192c32986550c0a01a405f84210f263dbc2778743008611da034c1c703b601a43004129814a044c0428bbf00e1046608980a50232048400441198a62144c0898071014a0b3c04280bd0002070c7d083b900f21f1c3f083fd1832202c68c893b246608c48888f12814b0004089807100ce04a4057809f059e029404a811901310296094811300e202941be807b02420052052c0010252044c03882cf1ec600540008129013e044c03882cf17a2226c52b8271113a1a0c3e98b55015e048403d80f5016e0744052820b069904a60898071024b0e4c0008b2e824301fc085411380ba044c04280bd00a219dc069920082270174000812119ae02ec08941219382290c5724075a30e01d208ed1030a7a4044194411b8b12012442a4119948205dc35f41158b6a0f4c37d411395ca027a087c0950176467a083c129128500de30380190bca2efc45988b90f7a1cdc01b41059782025200cc02b009e041403080070a26002403f80850c9a00640289449000900660429215116e33e445687eb116a35044598c8d10be19342ec8d570986041c0e1810b01f2006464b84a30812204c4aa410b9a06340449c820301b9041e1688e08820b00ac0278085017a018404281bd0c9a293c45988ad15ba38d445c873703e222d46a0885f0d32415c03c8c270cfa14dc3cc82a102750016002820881ff001411040fb800a465a07ac005258d00fe002803e802f001400b40f3800a469a037c00500dd03c6002827c81c7001407140ef800a04aa070c005031d02ee00280ba81bf001481740dd800a037206bc00502310356002938e819f001439340cd800a502a064c005250900460028010816b001405a40c7800a4a6a060c005263102de0029144815f00144824085800a0212054c005138d01fe002807e814f00144cc40a1800a27f204fc0051451026e0028a36813300144f64095800a282a048c0051441021e00289b080f700144ed404b91962e547668b9e80570014015800500960244002808702f6019c02586bb113a228c4528b4f1a8220344368cf9173a01eca6d80d113d901ee043817b0d7601ec44e4087800a) (ReplayFast.packedGroup 6 0xb48a391e68023048400d4003800600a401f801111463504015809f0072021c6c784f9013100ae01d801100060254057802b008a021a01dc03b007e00a4001832700361aec451889b1a822b74020803901aa19d40234041803600a400180330057000c014805f0056029400a403f8052000c00d864b00860044020809f007e01ec31f80db0199004600180108083000c02080950c9600ac04380af008b05a404c40438006010401d8327021e026a020c0030c9600ac01d8029064e006c27f86bb008200cc01fc02f002900ce00a8093006500ee001806702820254008889b15ba014a015c029000601a406886050182028421080b9179500a6001832701221aec44e88a31136229c5758d410f4a2b745da87370052021c01f80d51b1e19d42638043012a014c37980670056013402280a11d36149401d81d3026901160018029010e0c9c35d88a70e6e024444d889d0fe2228c6a0803f01aa363c2638add059619d4021809500a6019c015804d24a20dec20087a5008a071c111829b0271013637983c1078621f2015c003064e1aec44e8b4f11362b7445387370052021c01f88a31a82363c06a8675098e010c04a886d012202bc1028a9f009a24b45ba81cb07860b6c01540539782026a021c00305960c9c00d8043008f011c03f8d00809b22846ab84a70075010e033809b01762ef42e68400807f000c0148087064e1aec4538737114621b404880c70c9e194401d83b70176005c04f85d901c6326201dc003059602bc00d835324a2054405e402980060c9c35d889d15d6024401480a114f60262014c00300860254014803b00be0c9c35d88a519f2228c6a080af003602a405b803f0132127c2cb80650fb100a601d805f00060c9c35d889d15d6006c32580c70082010c014809f006a1a1c0a180a1002e145c321902d01720da404180728053000c04a83270122176401480988087000ca6980a101be2172020c89b15ba000c023403b80060c9c35d889b15ba019c04d8bbd0192000c19386bb1136019c45387370122534c02640358d0e058a019c0c518f1001e1e5804280072fb4019803500760104003864b064e28ec44e889b15d62cac3f88add16e61b6c32986550006014c4fc802f00b900ee00d807f000e25a401d4041806a0104037c6b9114a354c67c81dc80832fb403f801b018e042c01dc05d110a00d601a8bec8073017c06b403580ce0174019832714762cbc44e889b04f62bac5958add16e638d40db8397023900ce019807b00761cba019c3270d76227459586d70036001c01a864b018e242c397837b008a23dc4108c9c803f192c01c80c6800f001c020806f003e0c9c51d8ccd113a22945758b2b0fe233e45b986db0ca6195401980cf00070404628815300ae0cc440d8765000601c2067c9f113ee214c08f4033935607944d2401f8066007a037c00700ce017451d889b15ba3c12020c327003e1af444e8b2b00f61b6c01dc37b019a18fa00fc007064e1af444d801f114a33e45da889d0fe22cac5a7803700360d4c03786d7173e012c36d8597029a1e1413d855f094a10ea00fcadd00ce3c1402e400780fe006c00f803b064e001c02e810b1a0219d435e8ccd113a226c4528653165633e42bc91cd144a477c31d89ad125e0f0443c4007864e001a01dc32700ce0174003c4ff0a621aec44d88a715ba295c39b8bbd0076386c2d280068077451c4fb401f803e00ce90280dc803f01fc00d84ff0076007c0858032803f0174067859b234a1ae42c880410e5e06dc5f6801f078e0f9432a811a807713fc298806700ba033c35c81b7113622944538add14ae33e439b835b000f040419383c50df2001c628400180760002078c1ff000101166158000800f001c02240dd8912000206dc5450001036651c800081af18c400040d193ba0002066d1cb0001032e1478000818b3d1c00040c3a5ca0002060cd13000102fe9748000811b023400040bd800e1ca205bd177000102a684d8000814b419400040a3a0f6000204bcaef000101f606d800080f70364000407386060002038c007019501ae0f4800080d307bc000406183c2000202fc3430001016600080931e8e18fa029d0bd13e1013600380a10132295c56e809b0202386c05d8b6f156e1be402284d4808f026c05d8b16806b00041a19205213500ce4a08bec805b0cb4078401b864e006a010c32d014d006e010802d00ce006c04a8d110131006e010801b005a00d400a402d804201ec04d80c1005a391404d402d8136050404a86c1113a226c3e98add14ae2cec1e88115012e3b8c24d80770f0a1ecc16b8033036a093c13780531f7d0086026801b004200b435e889d16561b5c325802f008d00b658286d70002006c010804d0c960a3c01e931280431af444e8b2b0db64abc000801b009a017c35e889d1656018401686d70c960a3c32986db04f62bac59187f100b20082030c6bd11362b745a3805d21120fb470d8b6f0282051447681ea80bf04fc84490a124fd016635d88a70e6e226c56e8747133e38d416590750796046a023c001000e019c3f88b2b15d6192c32989d7051e0b5c36d827b071a27a447e89ad13f21c741988517008e111c3b2881d10ba000c0e384230b1e06e402c402f805e000201ec1430d0e190c27f823f205a3eba016c8e9005900de56d8236806b01fca24402d93fe)) (q (ReplayFast.packedGroup 6 0x1e4000806d01f23552007c0090002000c002808f0596001c0068c79018a098410a8c9d01a605cc7b040078002000c00b8005011e070c00386f300ce01e400780e502e6326c3f187e10fca1f243e98d41002a363c62084ef12f1003e004800d000e0014325803d005d001e00180070002070c002808f037a03941e7817319361f8c3f087df0f922cac56e8ab707ae11ba006c0090002000c027864d001a019c00c801100c61b5c45c8737116e33e445687eb116a35044598bb70f92361c42f8353000a023c03f812102e60b2c6c790b500da03e40078cbb09ee0edc28a8f8b1f3a10341ca81328033000400181c3009e19340028903011d003600d80010006001c0de804f0c9a166c67588bf001a00c4031400d800206f427f806d01a62342002c009001a1a1c002862b012e38ac0af8d51082a18fc22040058006000402780250002006427f8004801b002400080030032007431580cb00d2393484f800d017e02e403e873100c500360018001037a00648f880090002000c00e81c3070618ac0de8019043e1b6479386331e4222cc456867f0cfa05e43e48add0fa2126c03b87850f3a0674006401d800600040de801b003247c200dc13f0002000c03c804f1b0a018a00cc00300120004325864d0196013a00bc6070013000c00080510032018c03c80090016005c04781730dae22cc45a8d870f4635046308d8f08e2145200bc0010006005c03480090032018c36b88b31b0e006c02f80c10306030a00dc0030002006c033801d0012006403186d71166361c00b806900f2014402d8eb10a2a01b42108c790186036411c9412803b0004001800700a201e400486d7116a35044af8109115a1f440e180e5003e03dc31980150376177c083401b8036002600080510032018c00b864b0012023c0b980550596081430085ff038e10841158c0f0f4100260008007002e0024325805100f2006403180690c0a1084969801d00ce191c320824b0cea007c8bd8c7900da114c28a8a73104616a45528bb50a76393c073401f8002000c0e180e507060ee43eb8b32803b000400c806300a206f433b80d30df223046c380170c9601a47b5401b8006000402881bd01a619dc9d54019800200240008003002e006402c80aa8033000400b807901a2016c028801900ce13fc0564019800213e402881bd01a619dc3ad40178002002400b80030002013c3268004802f000405a81210002000c027805103860394976401580060e0c1de812706c1002e0008008800f00040454003810a000600080150006001c005801d0002029c19f86bf11362ed400c801b00ce1a1c0118017012a05641ec8d5d24b90076001802900030064003801b0016000c0338021003a009c35f889d1656007c0ac86db06f603c4000949720fa032a00fc0210016001c0018c79011a496c04e401d80420064003801b0016019c001802302b2005c49c802f0112197c05880b701e1004e31f806b006a197c009909e8017007c00a801f013e000c0538c6f11362ed452b88a310da227419f801900ce02bc015809501d62aac076912917fe007422b800b05b20a642d7875f0c2500ae003801f02fa00ac001801b006631e4051808d04720312015c003003e00a6053801900ce13fc67b8094803f008400f80031476227459586db06f6001c07880b915d6441a00fc021003600640038003004e28ec44e889b114a229c5758a570ef61cdc90280f10172525c36f8373076e24e425f8c7916e6145c4fb898b200e22ac00f804920a2083442a402189fe006403386b9113a1fc444d8bb5114a33e40018027009222ac8e6877b172210ec3c280210626229c39b8007003e068c2bc82f88043000c00d83530096263200cc0030032029c01086bf1136026c5da8029000e00ac113809500460052015c0190006029c01086bf11362ed40a0809501923132014c019013e02ec07740198032000c013401980ba1aec00188a50ef62e4467c889b15ba22745958e35239a386c00c81a10239008e00d800318f213fc0f1809d0119007e0018199078603a41fe837b017203c2009c07d017d001e00380150006001c053801301421ae44528cf911362ed400f80670036048407f81030129007e003809b0006029c637889b15ba229c39b88a519f20cfc07080bb02c1004e003801b0026007c0088014803f001c04d8003014e0cfc27f80bb012a467c09f4013800e007c00180a7067e1aec44d8bb50026001c00a401380ce000c053801b0242004a00fc09f0006029c19f809b01762b92009cd070129001e016800700ce00a45f6401180ce00d4343863f01e639ac26f83db0025001e35c889d01fa001c001802d00561ae444e8b2b0dae001c0018e610022006c00f813d165e0dec36f8080800f1ae444e8b2b255a000c01686b9113a009c5a7803711362b7401c8029004643dc4558395000e27fa01cc01b002202040308212805b04fc27f806e8057398435d889d16561b5c014c023136500660c280188047006c1a986b90e5e217444e8397072a008c5758b2b0fe2145c36b84ab00ae10ec40d87852012102403a401197da000c32986550c9a264447a8a1b0022280c35c88a31136229c4368add14ae2ed439b802900ce03ac55592dd016603b45ff8457003a0b6416d85f90e360b1483a40298c9a0dd450d40118c9a286c4a080030022) (ReplayFast.packedGroup 1 0xb000600240008005011e0034003800f002600bc32586d7116a35041658c2500f1003e000800f037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h27 h32 h44 h46 h48 h52 h53 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h113 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z903 27),Z4123,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3827,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),Z1853,Z2823⟩,⟨⟨Z527,Z3933,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),Z2362,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3683,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z4151,Z952,Z952⟩,Z1693,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u6 Z1909 6),(R u56 Z2863 56)⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u27 Z1379 27),(R u105 Z2145 105),Z3320⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4036 u100 100),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1513,(R u48 Z2388 48),Z3509⟩⟩,⟨⟨⟨Z161,Z3739,Z161,Z161⟩,Z999,(R Z1741 u100 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z428,Z3883,Z428,Z428⟩,(R u32 Z1168 32),(R u7 Z1962 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u105 Z2197 105),Z3355⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2427,Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3780,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1048,Z1784,Z2786⟩,⟨⟨Z472,Z3911,Z472,Z472⟩,Z1269,(R u71 Z2002 71),Z3198⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),(R (R Z2298 u41 41) u46 46),Z3412⟩,⟨⟨Z873,(R Z4103 u100 100),Z873,Z873⟩,(R (R Z1583 u91 91) u96 96),(R u57 Z2503 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4129,Z911,Z911⟩,(R u1 Z1647 1),Z2606⟩,⟨⟨(R u71 Z313 71),Z3831,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),(R (R Z1876 u5 5) u53 53),Z2844⟩,⟨⟨(R Z550 u44 44),Z3937,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1336 27),(R u121 (R u105 Z2104 105) 121),Z3257⟩,⟨⟨(R u71 Z723 71),(R Z4020 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2374,Z3483⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3712,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z4156,Z972,Z972⟩,Z1699,Z2675⟩,⟨⟨(R u1 Z385 1),Z3866,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1132,(R u6 Z1921 6),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R u27 Z1383 27),(R u105 Z2152 105),Z3325⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4041,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1525,Z2393,Z3515⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3757,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1003,Z1746,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z440,Z3896,Z440,Z440⟩,(R u56 (R u32 Z1178 32) 56),(R u7 Z1971 7),Z3098⟩,⟨⟨(R u6 Z635 6),Z3978,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,(R u105 Z2207 105),Z3373⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,(R u32 Z1544 32),(R Z2432 u112 112),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R Z1795 u100 100),Z2797⟩,⟨⟨(R u27 Z480 27),Z3917,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1283,Z2011,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z682,Z3998,Z682,Z682⟩,Z1456,(R u105 Z2303 105),Z3420⟩,⟨⟨Z880,(R (R Z4108 u53 53) u100 100),Z880,Z880⟩,(R u32 Z1590 32),Z2548,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4134,Z928,Z928⟩,(R u1 Z1659 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3837,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1105,Z1886,Z2849⟩,⟨⟨Z568,Z3942,Z568,Z568⟩,(R (R u27 Z1345 27) u59 59),(R u105 Z2112 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4025,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),(R Z2379 u112 112),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),(R Z4161 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1707,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3875,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1146 71),(R u70 Z1940 70),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R u32 Z1387 32),Z2170,Z3333⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),Z2398,Z3522⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3761,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1028 u5 5) u53 53),Z1752,(R u56 Z2766 56)⟩,⟨⟨Z453,Z3901,Z453,Z453⟩,(R u57 Z1223 57),(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u91 91) u96 96),Z2253,Z3380⟩,⟨⟨Z856,Z4081,Z856,Z856⟩,Z1549,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3589⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3792,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1069 6),Z1812,(R Z2803 u120 120)⟩,⟨⟨(R u27 Z490 27),Z3921,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1293 u58 58),(R u56 (R u48 Z2019 48) 56),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z694 7),Z4004,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2309 105),Z3427⟩,⟨⟨Z889,Z4113,Z889,Z889⟩,(R u32 Z1598 32),(R (R Z2563 u52 52) u58 58),Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z948 u91 91),Z4139,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u105 (R u65 Z1675 65) 105),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),(R Z1900 u69 69),(R Z2855 u120 120)⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,Z1375,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u32 Z745 32),Z4030,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,(R u48 Z2384 48),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1724,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z421,Z3879,Z421,Z421⟩,(R u71 Z1153 71),(R u70 Z1950 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,Z1391,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3341⟩,⟨⟨(R u1 Z808 1),Z4052,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2420,Z3563⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3773,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1039,Z1763,Z2771⟩,⟨⟨Z463,Z3905,Z463,Z463⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1994 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1434,(R (R Z2271 u100 100) u112 112),Z3386⟩,⟨⟨Z866,Z4087,Z866,Z866⟩,Z1575,(R u57 Z2490 57),Z3602⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),(R (R Z1823 u44 44) u52 52),(R u56 Z2812 56)⟩,⟨⟨(R Z521 u91 91),Z3927,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1312,(R u56 (R u48 Z2028 48) 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4010,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2320 105),Z3436⟩,⟨⟨Z897,(R Z4118 u53 53),Z897,Z897⟩,(R u32 Z1608 32),Z2580,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4125,Z905,Z905⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3828,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1854,Z2824⟩,⟨⟨Z528,Z3934,Z528,Z528⟩,(R Z1321 u122 122),(R u121 (R u105 Z2098 105) 121),Z3245⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2363,Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3707,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z4152,Z954,Z954⟩,Z1695,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3862,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R u6 Z1912 6),(R u56 Z2869 56)⟩,⟨⟨Z590,(R Z3955 u100 100),Z590,Z590⟩,(R u32 (R u27 Z1380 27) 32),(R u105 Z2147 105),Z3321⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4037,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1514,(R u48 Z2389 48),Z3510⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,Z1000,(R Z1742 u100 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,Z3884,Z431,Z431⟩,(R u56 Z1170 56),(R u7 Z1965 7),Z3095⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R u105 Z2198 105),Z3357⟩,⟨⟨(R u65 Z830 65),(R Z4058 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2429 u112 112),Z3570⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3782,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1051 u69 69),Z1786,Z2787⟩,⟨⟨Z473,Z3912,Z473,Z473⟩,Z1274,(R u71 Z2003 71),Z3199⟩,⟨⟨(R u70 Z676 70),Z3995,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3413⟩,⟨⟨Z875,(R Z4104 u100 100),Z875,Z875⟩,(R (R Z1585 u91 91) u96 96),(R Z2511 u53 53),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z913 27),Z4130,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1650 1),Z2607⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3832,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),Z1880,Z2845⟩,⟨⟨(R Z551 u44 44),Z3938,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1339 27),(R u121 (R u105 Z2106 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2376 u112 112),Z3486⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3713,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z4157,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1701,Z2677⟩,⟨⟨(R Z391 u41 41),Z3868,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1139 71),(R u6 Z1924 6),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),Z2158,Z3327⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1526,Z2394,Z3517⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3758,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1004,Z1748,Z2753⟩,⟨⟨Z442,Z3897,Z442,Z442⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1973 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3979,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1422 u91 91) u96 96),(R u105 Z2209 105),Z3375⟩,⟨⟨Z849,(R Z4078 u100 100),Z849,Z849⟩,(R u27 Z1545 27),(R Z2433 u112 112),Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3787,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1060 6),(R Z1796 u100 100),(R Z2800 u120 120)⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,Z1286,(R u48 Z2013 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z686,Z4001,Z686,Z686⟩,Z1457,Z2304,Z3422⟩,⟨⟨Z882,(R Z4110 u100 100),Z882,Z882⟩,(R u32 Z1592 32),Z2551,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z4135 u53 53),Z931,Z931⟩,(R Z1661 u41 41),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3839,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,Z1890,Z2850⟩,⟨⟨Z569,Z3943,Z569,Z569⟩,(R (R u27 Z1346 27) u59 59),Z2117,Z3291⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),(R Z2381 u112 112),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z4165,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1710,(R Z2695 u120 120)⟩,⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨⟨Z610,Z3965,Z610,Z610⟩,(R u32 Z1388 32),Z2188,Z3335⟩,⟨⟨(R u1 Z802 1),Z4047,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2399,Z3524⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3762,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1034,Z1754,(R u56 Z2767 56)⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,(R u57 Z1225 57),(R u7 Z1978 7),(R Z3104 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3983,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2259,Z3382⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,Z1550,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3591⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3816,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),(R (R Z1820 u44 44) u52 52),(R Z2805 u120 120)⟩,⟨⟨(R u27 Z493 27),Z3922,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1294 u58 58),(R u48 Z2022 48),Z3211⟩,⟨⟨(R u7 Z695 7),(R Z4005 u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2311,Z3432⟩,⟨⟨Z892,Z4114,Z892,Z892⟩,(R u32 Z1599 32),(R (R Z2565 u52 52) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R Z949 u91 91),Z4147,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1679 65),Z2627⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3858,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),(R Z1901 u69 69),(R Z2856 u120 120)⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,(R u32 (R u27 Z1376 27) 32),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3317⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4031,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1500,(R u48 Z2385 48),Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z992,Z1725,Z2729⟩,⟨⟨Z424,Z3880,Z424,Z424⟩,(R u71 Z1155 71),(R u70 Z1951 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z619,(R Z3969 u53 53),Z619,Z619⟩,(R u32 Z1392 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3351⟩,⟨⟨(R u1 Z811 1),Z4053,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2422,Z3564⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3775,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,Z1768,(R Z2778 u53 53)⟩,⟨⟨Z466,Z3906,Z466,Z466⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1997 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z3991 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,(R (R Z2274 u100 100) u112 112),Z3388⟩,⟨⟨Z868,Z4088,Z868,Z868⟩,Z1576,(R u57 Z2496 57),Z3603⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3824,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),(R (R Z1824 u44 44) u52 52),(R u56 Z2813 56)⟩,⟨⟨(R Z524 u91 91),Z3928,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R Z2326 u125 125),Z3437⟩,⟨⟨Z898,Z4120,Z898,Z898⟩,(R (R u32 Z1609 32) u64 64),Z2583,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z907 27),Z4126,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1640,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3829,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1857,(R Z2832 u53 53)⟩,⟨⟨Z529,Z3935,Z529,Z529⟩,(R u27 Z1325 27),(R u121 (R u105 Z2100 105) 121),Z3246⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2365,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3708,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,(R Z4153 u53 53),Z957,Z957⟩,Z1696,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3863,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R u6 Z1915 6),(R u56 Z2875 56)⟩,⟨⟨Z593,(R Z3956 u100 100),Z593,Z593⟩,(R u32 (R u27 Z1381 27) 32),(R u105 Z2148 105),Z3323⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4038,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1516,(R u48 Z2390 48),Z3512⟩⟩,⟨⟨⟨Z163,Z3753,Z163,Z163⟩,Z1001,(R Z1743 u100 100),(R Z2750 u125 125)⟩,⟨⟨Z434,Z3885,Z434,Z434⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1967 7),Z3096⟩,⟨⟨(R Z632 u69 69),Z3976,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1416,Z2201,Z3359⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4060,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2430 u112 112),Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3783,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),Z1789,Z2788⟩,⟨⟨Z474,(R Z3915 u100 100),Z474,Z474⟩,Z1275,(R u71 Z2004 71),Z3200⟩,⟨⟨(R u70 Z677 70),Z3996,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3415⟩,⟨⟨Z876,(R Z4106 u100 100),Z876,Z876⟩,(R u32 Z1588 32),Z2541,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z916 27),Z4131,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1653 1),Z2610⟩,⟨⟨Z315,Z3833,Z315,Z315⟩,(R u70 Z1102 70),Z1881,Z2846⟩,⟨⟨(R Z552 u44 44),Z3940,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1343 27),(R u121 (R u105 Z2107 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2377 u112 112),Z3488⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R Z974 u52 52),(R Z4159 u53 53),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1704,Z2682⟩,⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R Z1926 u46 46),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3960,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),Z2161,Z3328⟩,⟨⟨(R u1 Z795 1),(R Z4043 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),Z2395,Z3519⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3759,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1006,Z1749,(R u56 Z2764 56)⟩,⟨⟨Z443,Z3898,Z443,Z443⟩,(R (R Z1213 u96 96) u120 120),(R u7 Z1974 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3980,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u91 91) u96 96),(R Z2221 u123 123),Z3376⟩,⟨⟨Z850,Z4079,Z850,Z850⟩,(R u27 Z1546 27),(R u48 Z2444 48),Z3578⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3789,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1063 6),Z1800,(R Z2801 u120 120)⟩,⟨⟨(R u27 Z484 27),Z3919,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1291 u58 58),(R u48 Z2016 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4002,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,Z2306,Z3424⟩,⟨⟨Z884,(R Z4111 u100 100),Z884,Z884⟩,(R u32 Z1593 32),Z2560,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4137,Z937,Z937⟩,(R u65 Z1670 65),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3840,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),Z1892,(R Z2853 u120 120)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R (R u27 Z1347 27) u59 59),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z735,(R Z4027 u53 53),Z735,Z735⟩,(R u32 Z1496 32),Z2382,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3721,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4166,Z979,Z979⟩,Z1715,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3877,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1150 71),(R u70 Z1947 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z612,Z3966,Z612,Z612⟩,Z1389,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2401,Z3540⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3763,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1035,Z1757,(R u56 Z2768 56)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u57 Z1226 57),Z1979,Z3158⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1429,Z2265,Z3384⟩,⟨⟨Z860,Z4084,Z860,Z860⟩,(R u27 Z1552 27),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3593⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3817,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),(R Z1821 u44 44),Z2806⟩,⟨⟨Z496,Z3925,Z496,Z496⟩,(R Z1295 u58 58),(R u56 Z2023 56),Z3231⟩,⟨⟨(R u7 Z697 7),(R Z4006 u53 53),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R u105 Z2313 105),Z3433⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,(R u32 Z1601 32),(R (R Z2567 u52 52) u58 58),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3672,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z950 u91 91),(R Z4148 u53 53),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u105 (R u65 Z1681 65) 105),Z2630⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),(R Z1904 u69 69),(R Z2857 u120 120)⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,(R u27 Z1377 27),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨(R u32 Z751 32),Z4032,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1506,(R u48 Z2386 48),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z993,Z1727,Z2730⟩,⟨⟨Z425,Z3881,Z425,Z425⟩,(R u71 Z1156 71),Z1952,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z622,(R Z3970 u53 53),Z622,Z622⟩,(R u32 Z1393 32),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨⟨Z814,Z4054,Z814,Z814⟩,(R u32 Z1537 32),Z2424,Z3566⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3776,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,Z1769,Z2784⟩,⟨⟨Z468,Z3907,Z468,Z468⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u70 Z670 70),(R Z3992 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,Z2276,Z3390⟩,⟨⟨Z870,Z4089,Z870,Z870⟩,(R (R Z1581 u91 91) u96 96),(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3825,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),(R u56 Z2814 56)⟩,⟨⟨(R Z525 u91 91),(R Z3929 u53 53),(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2360,Z3439⟩,⟨⟨(R u27 Z900 27),Z4121,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R u32 Z1610 32) u64 64),Z2586,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z909 27),(R Z4127 u53 53),(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R (R Z1875 u5 5) u53 53),Z2843⟩,⟨⟨Z538,Z3936,Z538,Z538⟩,(R u27 Z1333 27),(R u121 (R u105 Z2102 105) 121),Z3247⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2372,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3710,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z4155,Z963,Z963⟩,Z1698,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3864,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R u32 (R u27 Z1382 27) 32),(R u105 Z2150 105),Z3324⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4039,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1517,(R u48 Z2392 48),Z3514⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,Z1002,Z1744,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z437,Z3886,Z437,Z437⟩,(R u32 Z1174 32),(R u7 Z1968 7),Z3097⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,Z1417,Z2205,Z3372⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,(R u32 Z1543 32),(R Z2431 u112 112),Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1054 u69 69),(R Z1794 u100 100),Z2796⟩,⟨⟨(R u27 Z477 27),(R Z3916 u100 100),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1277,Z2005,Z3204⟩,⟨⟨(R u70 Z679 70),Z3997,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R (R Z2302 u41 41) u61 61),Z3417⟩,⟨⟨Z878,(R Z4107 u100 100),Z878,Z878⟩,(R u32 Z1589 32),Z2547,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4133,Z921,Z921⟩,(R u1 Z1656 1),Z2613⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3835,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1103 70),Z1884,Z2847⟩,⟨⟨(R Z553 u44 44),Z3941,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u27 Z1344 27) u59 59),(R u121 (R u105 Z2109 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),(R Z2378 u112 112),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),(R Z4160 u53 53),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1705,Z2688⟩,⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3961,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1386 32),(R Z2169 u122 122),Z3331⟩,⟨⟨(R u1 Z798 1),Z4045,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),Z2396,Z3521⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3760,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1027 u5 5) u53 53),Z1751,(R u56 Z2765 56)⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1976 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1424 u91 91) u96 96),Z2252,Z3378⟩,⟨⟨Z854,Z4080,Z854,Z854⟩,(R u27 Z1547 27),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3579⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3791,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1065 6),Z1803,(R Z2802 u120 120)⟩,⟨⟨(R u27 Z486 27),Z3920,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1292 u58 58),(R u56 Z2017 56),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4003,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u105 Z2307 105),Z3425⟩,⟨⟨Z886,(R Z4112 u100 100),Z886,Z886⟩,(R u32 Z1595 32),(R (R Z2562 u52 52) u58 58),Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z945 u91 91),Z4138,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1673 65),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3841,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),Z1895,(R Z2854 u120 120)⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,(R (R u27 Z1348 27) u59 59),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z739,Z4029,Z739,Z739⟩,(R u32 Z1497 32),(R u48 Z2383 48),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4167,Z981,Z981⟩,Z1716,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3878,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z3052⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,Z1390,(R (R Z2192 u41 41) u44 44),Z3339⟩,⟨⟨(R u1 Z806 1),(R Z4051 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2408,Z3543⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3764,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,Z1760,Z2770⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1991 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,(R (R Z2270 u100 100) u112 112),Z3385⟩,⟨⟨Z863,(R Z4085 u53 53),Z863,Z863⟩,(R u27 Z1553 27),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3596⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3820,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),(R Z1822 u52 52),(R u56 Z2811 56)⟩,⟨⟨Z507,Z3926,Z507,Z507⟩,Z1306,(R u56 (R u48 Z2025 48) 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4009,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2315 105),Z3434⟩,⟨⟨Z896,Z4117,Z896,Z896⟩,(R u32 Z1604 32),Z2579,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3674,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z4150,Z951,Z951⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z368,Z3860,Z368,Z368⟩,(R u7 Z1124 7),Z1905,(R u56 Z2862 56)⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,(R u27 Z1378 27),(R u105 Z2144 105),Z3319⟩,⟨⟨(R u48 Z752 48),Z4034,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1512,(R u48 Z2387 48),Z3508⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,Z998,Z1736,Z2736⟩,⟨⟨Z427,Z3882,Z427,Z427⟩,Z1163,Z1958,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2196 u41 41) u59 59),Z3353⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2425,Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3778,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1045,Z1772,Z2785⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,(R u57 Z1235 57),(R u71 Z2000 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3410⟩,⟨⟨Z872,(R Z4102 u100 100),Z872,Z872⟩,(R (R Z1582 u91 91) u96 96),(R u57 Z2502 57),Z3614⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3826,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),Z1852,(R u56 Z2815 56)⟩,⟨⟨(R Z526 u91 91),(R Z3930 u53 53),(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),Z2361,Z3441⟩,⟨⟨Z902,Z4122,Z902,Z902⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2588 u113 113) u122 122),Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
