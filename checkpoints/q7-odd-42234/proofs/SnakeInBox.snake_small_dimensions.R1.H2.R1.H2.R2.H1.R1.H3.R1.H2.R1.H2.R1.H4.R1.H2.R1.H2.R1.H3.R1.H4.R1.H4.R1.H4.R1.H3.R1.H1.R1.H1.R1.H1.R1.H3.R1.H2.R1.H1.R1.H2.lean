import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2172510 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293449) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 12685107381) (lf 51133398294605)) (node (node (lf 1187857) (lf 3506487) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 119859250413626) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744825) (lf 6778806339)) (node (node (lf 2214797335) (lf 3309933) (lf 2214797335) (lf 2214797335)) (lf 12550856883) (lf 58829979607107) (lf 130857655943338)) (node (node (lf 86441664369572614550798358) (lf 16643981317) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023577) (lf 6107586579) (lf 1153058410315186360))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 10201366552) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 15101304989)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 13134550210374361710628)) (node (node (lf 50029859676187) (lf 3424633) (lf 50029859676187) (lf 50029859676187)) (lf 103916265447573) (lf 5436448843) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 12483354682) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280873) (lf 120960574963860) (lf 69826438225983))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582308) (lf 128654135607336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117051) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 917590) (lf 16040452263) (lf 16040452263)) (lf 14295802051) (lf 9076870068535266394310)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579116744491030) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 94905178124557991190806554) (lf 8120967255) (lf 1153061708850118846))) (node (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 6510321745)) (node (node (lf 47830433718291) (lf 3440993) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446912512144) (lf 15435874404) (lf 864788446912512144) (lf 864788446912512144)) (lf 15637995717) (lf 66528037642281)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 62128917192783) (lf 16712130791)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 122610379350219) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 16644186232) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 123709890977997)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 141300197728417) (lf 6913024035)) (node (node (lf 88520954929301) (lf 3408241) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 129206509478091) (lf 7584129101)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 14698569923) (lf 8523833403))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 1826911)) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (lf 15235326147) (lf 13208364209916567371814)) (node (node (lf 50029859659795) (lf 3539321) (lf 50029859659795) (lf 50029859659795)) (lf 828761849185206420) (lf 630853) (lf 131407411994799)) (node (node (lf 106113677910169) (lf 14228185172) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 5839151175) (lf 14093884496544365527102))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 100067638165556) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117039) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3211609) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 14630551642) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 9076870068535266164902)) (node (node (lf 981886983818403986) (lf 10200743941) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 14027448523) (lf 811091)) (node (node (lf 6644097059) (lf 16644104312) (lf 6644097059) (lf 6644097059)) (lf 103916399648939) (lf 6510256153) (lf 17249067233))) (node (node (node (lf 647215) (lf 3260721) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 12214517814) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 123710025212065)) (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 17046683748) (lf 3557187619) (lf 3557187619)) (lf 14027366537) (lf 16712016041)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 66524816023607) (lf 15101206735) (lf 16577781943)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 121510733373595) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 98966247473176) (lf 56628540203047) (lf 56628540203047)) (lf 12685058221) (lf 14832853205)) (node (node (lf 1712273) (lf 3309885) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 116561118134336) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595480224) (lf 15504007331)) (node (node (lf 101715631349909) (lf 3359091) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 120410416439491) (lf 62129856929895)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 46734814781461) (lf 17248788669))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705583) (lf 69825498701911)) (node (node (lf 14161207443) (lf 3162443) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 14227996756) (lf 11879702699) (lf 11879702699)) (lf 14161633475) (lf 131407277777123)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772796967) (lf 14027432133) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 14630838362) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405433495704) (lf 5839052823) (lf 141304358953183))) (node (node (node (lf 1286289) (lf 3375401) (lf 1286289) (lf 1286289)) (node (lf 101716168319113) (lf 12080300084) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 136354072559706) (lf 62126769446953) (lf 62126769446953)) (lf 12027664488512300269574) (lf 66527500755045)) (node (node (lf 2214830101) (lf 12080021509) (lf 2214830101) (lf 2214830101)) (lf 9076653869361651925158) (lf 13893198023) (lf 2023651)) (node (node (lf 15235063971) (lf 10201735192) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 1794139) (lf 141304358772929))) (node (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568160) (lf 1153045214564942032)) (node (node (lf 100615582834835) (lf 3539301) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405331) (lf 139653412798566) (lf 3691405331) (lf 3691405331)) (lf 114362498449544) (lf 8255299691)) (node (node (lf 2214846487) (lf 819205) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 5839167571) (lf 141303956300009)) (node (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 11658630518499585654812) (lf 999920078253867162) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 123709890928845)) (node (node (lf 3422724115) (lf 3408193) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 12885721152) (lf 12684992677) (lf 12684992677)) (lf 4765294659) (lf 57731139264549)) (node (node (lf 828746454143238280) (lf 3539315) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608667668) (lf 981897982156300482) (lf 62129856897071)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 12544200348022960848916) (lf 17181671612))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 96114251522628260181950494) (lf 69825364451415)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 15033172054) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 131407277777063)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947558) (lf 1695823) (lf 1144045712696787118)) (node (node (lf 8265006124671624773776) (lf 1106020) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94902964506261946789871642) (lf 12617996332616565440534) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 3522857) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 1144037465621381278)) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 128657893703776) (lf 106114751783081) (lf 106114751783081)) (lf 15503777987) (lf 66527500754985)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 9076653868811560468630) (lf 16040714439) (lf 1859763)) (node (node (lf 12013887651) (lf 12080783412) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 104576584825608357357961242) (lf 141303956119745))) (node (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 1153045214430625952)) (node (node (lf 819742003801809030) (lf 3457383) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12282405043) (lf 16643981424) (lf 12282405043) (lf 12282405043)) (lf 127557309071496) (lf 131407411765419)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 6107619411) (lf 140754200477928)) (node (node (lf 774711505958748292) (lf 1187940) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557187741) (lf 1810525) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 917521) (lf 30239321546787) (lf 30239321546787)) (lf 12685107373) (lf 51133398294557)) (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 6778806307)) (node (node (lf 3825410071) (lf 3342701) (lf 3825410071) (lf 3825410071)) (lf 12282388643) (lf 12175328513094859710530) (lf 129207784521898)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 14698586323) (lf 140754200363192))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 126454038577176) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 14832804045)) (node (node (lf 82814444134824463330082835) (lf 3359043) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (lf 13356277955) (lf 1892455)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 6241755211) (lf 69826438291503)) (node (node (lf 87045020344130017658339344) (lf 12885426183) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614280857) (lf 117112082825364) (lf 1720444884832075870))) (node (node (node (lf 11342651529) (lf 3227941) (lf 11342651529) (lf 11342651529)) (node (lf 89464347790445215167578120) (lf 11275206696) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372719) (lf 105784551419033653416149022)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 16643981398) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 9076870068535266394278)) (node (node (lf 837756402579759250) (lf 1187845) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091763) (lf 7449731143) (lf 1007715)) (node (node (lf 2885984291) (lf 917511) (lf 2885984291) (lf 2885984291)) (lf 105016045559987) (lf 6510272537) (lf 1153061708849987774))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 12986944728738600452128)) (node (node (lf 47832447000599) (lf 3490145) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 15704342628) (lf 1466419) (lf 1466419)) (lf 13356277897) (lf 16712016103)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 66524279136309) (lf 62128917192781) (lf 16712130743)) (node (node (lf 55528894275619) (lf 12885426193) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 122610379350171) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 17046683665) (lf 56628540153895) (lf 56628540153895)) (lf 12953559221) (lf 15101305051)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 12483166266) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3441009) (lf 101715094462613) (lf 101715094462613)) (lf 6863008549520194945170) (lf 120410282221763) (lf 7584129069)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 14698569875) (lf 8255266907))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148527) (lf 53332690034775)) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 14227898452) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 13208337187768711561254)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14027432139) (lf 140203773485263)) (node (node (lf 123705863954585) (lf 704519) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 5839151127) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 102266661453876) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 140202833862863)) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 126458467762266) (lf 62126769446959) (lf 62126769446959)) (lf 56630151012419) (lf 9076870067985174806694)) (node (node (lf 1286173) (lf 10201636888) (lf 1286173) (lf 1286173)) (lf 135802505322647) (lf 14027448519) (lf 811059)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 8120868889) (lf 17249067201))) (node (node (node (lf 9961593105864873607174) (lf 3277107) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228145) (lf 141302345490593)) (node (node (lf 84022336846697872777953286) (lf 3391845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 15637979273) (lf 136355080093864)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 31339772715033) (lf 15101206733) (lf 1144050661371723958)) (node (node (lf 88253503491431971867082756) (lf 704529) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 122610245066907) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 100065759117336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058205) (lf 121510733455517)) (node (node (lf 1204243) (lf 3326271) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 12885606464) (lf 12684992683) (lf 12684992683)) (lf 9445602264933327044768) (lf 15772442819)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 129206509461699) (lf 69826572574827)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 6241820741) (lf 2097372))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 105564391079976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705567) (lf 69825498701903)) (node (node (lf 12013756563) (lf 3195211) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 15235375299) (lf 128108608643239)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 14832771277) (lf 1144045712696983758)) (node (node (lf 123708011454617) (lf 15033171975) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405299277976) (lf 52232641470535) (lf 141304358953151))) (node (node (node (lf 1417361) (lf 3408169) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 1144037465621479630)) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 139652607492186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12027736546106338197510) (lf 57731273498665)) (node (node (lf 4093911069) (lf 12080685108) (lf 4093911069) (lf 4093911069)) (lf 9076653869361651925142) (lf 14966972619) (lf 2023635)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 52233044189259) (lf 17249018081))) (node (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779502624) (lf 1013431976714698912)) (node (node (lf 100615985504407) (lf 3359079) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 15704391786) (lf 3959840803) (lf 3959840803)) (lf 1044949476048404616) (lf 61030076801067)) (node (node (lf 4228128799) (lf 1089636) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 6107603027) (lf 141303956299961)) (node (node (lf 99517145063587) (lf 15033171985) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3358995) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 10201251864) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 15101305045)) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123812) (lf 126456722931776) (lf 846773498580123812) (lf 846773498580123812)) (lf 5033730115) (lf 6778806309)) (node (node (lf 828750302635278472) (lf 3252619) (lf 828750302635278472) (lf 828750302635278472)) (lf 103915996995733) (lf 1053955576194228418) (lf 69826572574799)) (node (node (lf 35736342749213) (lf 12214255623) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703129) (lf 121510330785941) (lf 1802428))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3244369) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 819286) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947542) (lf 5436465227) (lf 1144045712428351662)) (node (node (lf 8265006124671624741008) (lf 15435874311) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 94905178124558541550665770) (lf 6510272597) (lf 140204310257855))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 1144036915530023070)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 15033303136) (lf 106114751766697) (lf 106114751766697)) (lf 15503843527) (lf 66528037642341)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 16040845519) (lf 1728691)) (node (node (lf 15235113123) (lf 12214255633) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 104576584825608357357895706) (lf 1157564758855778496))) (node (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421857) (lf 1859683)) (node (node (lf 819742003734659206) (lf 3506535) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550840499) (lf 17046683760) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 129207851638955)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 5839151171) (lf 1153058410315186360)) (node (node (lf 810740302977712260) (lf 15435874321) (lf 810740302977712260) (lf 810740302977712260)) (lf 12953559227) (lf 53332555817045) (lf 3178761))))) (node (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 1187952) (lf 56627600613411) (lf 56627600613411)) (lf 12685107357) (lf 12839366271999406604316)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 12483067962) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 7181492323)) (node (node (lf 2214797333) (lf 3285391) (lf 2214797333) (lf 2214797333)) (lf 12282388627) (lf 12175328519692063703115) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 14295916739) (lf 8523833451))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 128653061865496) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 14832803997)) (node (node (lf 10134659219) (lf 3391811) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 14227783764) (lf 3154468903) (lf 3154468903)) (lf 13624713411) (lf 56631493189671)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 630859) (lf 140203773485287)) (node (node (lf 87046200935750735069642768) (lf 12886007872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288604825) (lf 990909030104334484) (lf 1720444884832075838))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 136350717116456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 123710025195727)) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 17046683734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14295867589) (lf 8781695141208057757862)) (node (node (lf 981871590655615122) (lf 1089553) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107957927) (lf 7449862223) (lf 1007699)) (node (node (lf 2886000675) (lf 1106032) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 8120885273) (lf 1148553160883421374))) (node (node (node (lf 647185) (lf 3522863) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 105565330604086) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 123710025212113)) (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691421747) (lf 917604) (lf 3691421747) (lf 3691421747)) (lf 15638077639) (lf 136904835915945)) (node (node (lf 14832378013) (lf 704517) (lf 14832378013) (lf 14832378013)) (lf 35737953558569) (lf 12396644407632502292496) (lf 17114783975)) (node (node (lf 29140078370853) (lf 12886089792) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 121510733439179) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 17046839422) (lf 56628003266595) (lf 56628003266595)) (lf 12953559213) (lf 123709890977949)) (node (node (lf 1319057) (lf 3178813) (lf 1319057) (lf 1319057)) (node (lf 499757) (lf 136351925076026) (lf 499757) (lf 499757)) (lf 9445602264933595545776) (lf 15772475619)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 129206375243971) (lf 1639368545190641708)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 981901281160872082) (lf 8255266875))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148511) (lf 69825498701915)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 14161600707) (lf 13208364209916567142438)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 13758980293) (lf 140203773485231)) (node (node (lf 106113677893785) (lf 1106006) (lf 106113677893785) (lf 106113677893785)) (lf 7084382990303170461848) (lf 6376054855) (lf 14093884496544365527102))) (node (node (node (lf 630813) (lf 3260711) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309487) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 128657491050586) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 1908841)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 135801968320663) (lf 14966989007) (lf 679987)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 8120967193) (lf 141304358969569))) (node (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 96716463925156082222497824) (lf 141302345474209)) (node (node (lf 84023517438318590189256710) (lf 3424613) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 15435956326) (lf 3959873587) (lf 3959873587)) (lf 15638077577) (lf 1925227)) (node (node (lf 1302559) (lf 15033171973) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 1008921229322190992) (lf 2039929)) (node (node (lf 88255274378863047984037892) (lf 1187926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977645) (lf 122610245001371) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084401006900703232156) (lf 14832853197)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 15772442787)) (node (node (lf 720660063086346376) (lf 3424627) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363446580124630417428) (lf 129207314800843) (lf 69826572574823)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 6241820693) (lf 2097340))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 116559507521576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 69825498701855)) (node (node (lf 14161240211) (lf 3342667) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 8338874188302428700867) (lf 135805726957799)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 31339772698647) (lf 14832738501) (lf 1144045712696983726)) (node (node (lf 7084274890716363292816) (lf 15033491552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1531963) (lf 52232641470487) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3424553) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 123157382692916) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866527) (lf 1008928926708908190)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 15033204832) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12027736550504854511622) (lf 66528037642343)) (node (node (lf 4093878293) (lf 12214255621) (lf 4093878293) (lf 4093878293)) (lf 9076626847213796245654) (lf 16040714443) (lf 2023603)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 104576584825608357357961290) (lf 17249018049))) (node (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 12214730806) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 1153045214564941984)) (node (node (lf 711652314142883974) (lf 3408231) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 127556637982856) (lf 131407411962059)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 66524816023605) (lf 5704933443) (lf 136905775456441)) (node (node (lf 99517413499043) (lf 15033573472) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187765) (lf 990912328639266970) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3490067) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 123709890928797)) (node (node (lf 5570224147) (lf 3473729) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 828750302635262088) (lf 3375481) (lf 828750302635262088) (lf 828750302635262088)) (lf 99517816152213) (lf 1053962173398212802) (lf 69826572574767)) (node (node (lf 53330676293663) (lf 12214919222) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 121510330671253) (lf 17181671612))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 11275108392) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405487) (lf 69825364451359)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 15435874390) (lf 16040452267) (lf 16040452267)) (lf 11953868503918561476612) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (lf 11437233557518980268054) (lf 5436465223) (lf 7584210993)) (node (node (lf 8265006124671490523280) (lf 15436144742) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 94905178124558541550665754) (lf 8120885333) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 12080513076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 1843297)) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 136354475212896) (lf 797232803100295312) (lf 797232803100295312)) (lf 127007486173379) (lf 62129454227497)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 35737953558581) (lf 8781650092566125297862) (lf 135255098540210)) (node (node (lf 8338730055520019054755) (lf 12215001142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 104576584825607806998102042) (lf 3162371))) (node (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 6913040483)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 139654620758136) (lf 12148170915) (lf 12148170915)) (lf 58829979623499) (lf 130857656139978)) (node (node (lf 6375596055) (lf 917509) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 5839151123) (lf 140754200477880)) (node (node (lf 810742502000967812) (lf 15436226662) (lf 810742502000967812) (lf 810742502000967812)) (lf 103916399665325) (lf 53332555817037) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 16643981329) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 123709890978005)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 6913024067)) (node (node (lf 1677893641) (lf 3375473) (lf 1677893641) (lf 1677893641)) (lf 12550824099) (lf 120410416455883) (lf 7584178277)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 14295916691) (lf 8523833435))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 10201464856) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 8265136760400524181660)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (lf 14161584323) (lf 13208364209916567371846)) (node (node (lf 32437673615379) (lf 3506553) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163571348) (lf 663629) (lf 131407411994831)) (node (node (lf 88521357631641) (lf 14227767303) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184553) (lf 120960574849172) (lf 1720444884831944766))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 139649252048936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117047) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (lf 954875284410613892) (lf 9076843046387410583718)) (node (node (lf 981886983952629915) (lf 1187973) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 100949364644900102929465414) (lf 1007667)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 8120967253) (lf 17249067257))) (node (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 116560447045686) (lf 58827831861283) (lf 58827831861283)) (lf 1581121) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3539297) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 16643981412) (lf 3959857203) (lf 3959857203)) (lf 15638077637) (lf 15638257833)) (node (node (lf 12684861589) (lf 1089622) (lf 12684861589) (lf 12684861589)) (lf 35737953558553) (lf 14027448525) (lf 17114783927)) (node (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026781) (lf 121510733439131) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 92369177608216) (lf 56628540137507) (lf 56628540137507)) (lf 12953559197) (lf 121510733455565)) (node (node (lf 1450129) (lf 3277117) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545760) (lf 15504007363)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (lf 29140480991253) (lf 129207314784459) (lf 1957999)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 1744981) (lf 8255135803))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705591) (lf 53332690034719)) (node (node (lf 12013723795) (lf 3342663) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 128657088397396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15235342531) (lf 13208364209366475784230)) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 14832738507) (lf 140203773452495)) (node (node (lf 123705863938201) (lf 14630469639) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594008) (lf 6376054807) (lf 141304358953199))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 14630649946) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871) (lf 62129454243941)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 7010591510958326464662) (lf 16040730831) (lf 1666398938913718322)) (node (node (lf 12013838499) (lf 10200743953) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 1549304248956256280) (lf 141304358969537))) (node (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 12214632502) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 141302345375905)) (node (node (lf 87421443301523) (lf 3457381) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (lf 127557309087940) (lf 7449960547)) (node (node (lf 2214846491) (lf 15033475168) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 1728595) (lf 206716307046456)) (node (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977629) (lf 999920078253867210) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 105563317338136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 14832853149)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 123158187999296) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 1053968771877191842)) (node (node (lf 828750302635278484) (lf 3506547) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464594523139899412) (lf 129207314768067) (lf 62129856897103)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 5704818709) (lf 17181671612))) (node (node (node (lf 1122439) (lf 3490079) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 11274993704) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 52232909938767)) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 14630469718) (lf 16040468655) (lf 16040468655)) (lf 1613893) (lf 131407277777095)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 990906280989769924) (lf 1076488969238724782)) (node (node (lf 8264866511433774596240) (lf 819207) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399003) (lf 52232641372183) (lf 141304358887615))) (node (node (node (lf 1286277) (lf 3457321) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 12080414772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 1144037465621479582)) (node (node (lf 6641530511650192507012) (lf 3162463) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 13893165251) (lf 62129454243881)) (node (node (lf 6241361941) (lf 12214902838) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651826838) (lf 14966972615) (lf 1859795)) (node (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 104575551798932480008470554) (lf 17248821441))) (node (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 1153045214564843680)) (node (node (lf 819738705199775878) (lf 3424615) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 92484965266054652776169490) (lf 139653681234026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127557309087880) (lf 131407411962027)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 5704933395) (lf 141303956185273)) (node (node (lf 99517413531813) (lf 819217) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 999919527894007962) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 123155503644696) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 15101305037)) (node (node (lf 3422773267) (lf 3522881) (lf 3422773267) (lf 3422773267)) (node (lf 3288719403) (lf 12885819456) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 6778560549)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 1679437) (lf 69826438324327)) (node (node (lf 53330676293661) (lf 12482723847) (lf 53330676293661) (lf 53330676293661)) (lf 101716973658265) (lf 120960574963908) (lf 2089087))) (node (node (node (lf 1122313) (lf 3293473) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 126455112319016) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 15704342614) (lf 12819226791) (lf 12819226791)) (lf 13758931139) (lf 135805189808295)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579666835849238) (lf 5302214727) (lf 7583965233)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 94905178115550791936065562) (lf 5839167513) (lf 1153061708850118878))) (node (node (node (lf 918828892453732484) (lf 3244331) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 136351522422836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 53332689952801)) (node (node (lf 30238247673875) (lf 3408225) (lf 30238247673875) (lf 30238247673875)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (lf 1035941177349128326) (lf 66527500738601)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 1712209) (lf 17114800375)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 122610379350227) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 12482953274) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389089) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3244397) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 50033081278531) (lf 130857656139946)) (node (node (lf 6375858207) (lf 1089648) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 6107586627) (lf 136905708339384)) (node (node (lf 810742502202318980) (lf 15704342545) (lf 810742502202318980) (lf 810742502202318980)) (lf 103916399665309) (lf 53332555816989) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2172510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d643468b390f961f1c3e28ad7152e2b6c56e841708a229b41b48b1b123a1fe443c833b01ba02dc0b4805f0c462c0225ac9b513ea04cc28f88050bee2b1c3c38adf0f3609ec139874312de1c3c37b8b4b0e4a115456d8ad707b20c0417d83090f2a29b452a801b0f961f1c54b8add06ba1b5458d891d0ff223cc35384c9096a14d402f86251601201628f813304f609cc4028ac70f0e2b7c46586fd0f6a1e52465c7590f2a1ee41ec480593ea26d44b785f5100a185c02f451f91962b7c09983c5079a0f241f0827904f609cc4fa896f080a0fec200805f152e295428f8b3496b31fbc4378312966b2b6c5ab8ad7166a1d7c3e3875d0dee1f025abc765169f1a343ae4b3595ba0dd41f087470daa1dbc48e891f0ff21fbc479886f06220c4c05c8b4f0e1e1bf43a88b34969f02e43a189f5136a27cc4d9896d0d521a9c0e08b350ea21d9c37e8ab914da2d2c3d784cf099a08440b6879300d6188c4088aa90fc602f45a6c7e1000d2cd64fa89b512de1d7437b8b390f8a1f0405b8791032601fc2a6853716271314580451f8a3e29544fa89b50ea61d5c37e870f16961c940b68adb15ae2c4c3c987c30c46064c5548b4f16022d3452a8743166a21b43fc88f30d5208041ac8a6d041628ec5a8c6e90ef12d3e1ad835d06a629b25a6c6cf15a92cd63a383110626030450f8ad503ce1df41d58a3a962725bc4da8ab90ea61d1c3a189f3136625b43e38add16261b541ba891d123e1fe43f788f310de1aa435383110626080426784cd03822cd400d80930162001c1ac87e114da1f8c1088b22966b27cc4d9896d0b0a2aa406180bd15aa001c0f48b34919704cc1e6827b04e627d44da896f0f0e2b1c202805f100b18542fa85d78b16162400d413393ea25bc09985d70eae1d641ee880511962b7c3c38ac7080a100c2fa8b458c2a017a465c8050266175c3ac83df13ea26d422a8b4c900b04cc2eb875907ba0f7c4fa89b512de04dc56f845508a601fc28488048baf26d44fa85d715be232c5a586fe9197175c56f8133136a25bc22a83db07be0c1c184801b0e06228e4fa896f0a1a2016202840300bd175e09989b512de1e1c56387030a2e04dc1ee83070612006a09bc405169d04ce4fa89b512de04cc0ae8137027e050459c86ff16962b7c5a78b44826f2014099c11f0e8e1d143a189f5136a27cc4d9896d0266024c0a08309016a04dc053813b158e0f5c3c3841716a22b7c2288453088229b403f8a97168a1bfc29c850909f61a343cd879515ae2ae42fc86270f8e2b6c56e8369162624743fc88791146232c19c833b0bae083c10880e90b6e01ac40887e30fc2001c2508b53896e168a099c9b512de2ce40998b3b00360c1c5ac41338266051440dc15f0f3504ce563878715be2d4c56e896f136a2ce408f87470e8a1d0c4f989b312da05b4099845507ae2d1437f875b06020c1c17d84fb0e1e1c943cd8a6d0036295456d8ad70bf214bc24b84a506c61b54313876f157224743fc881b119623cc2eb86a90d4e18dc2db820f042201ac40887e30fc2001c05180b90b452d4e4b789b516b61d5418383d100362cec5638b570f0e063c5a98ade96b725bc4da8b3916b30f5c5a886fe96af2b1c0a2878702be2b7c3e3879696a306344fa89b5058601fc2aa8b44900b2b1c3c38adf168a27d44da896f07c20f1c0ae83cb07f6100c2008a9700be2954286852f0a12201409d818f00361a5437f870f0e4a2b6c56b8b5115ba2d563af8b538f8e1f0a5a8c7470e860dd436a876f123a247c3fc87ef11e621bc35483110402077c0ee4805958e1e1c56f874713ea26d403f81450e5a02d437f868d0f262b543e38adb160e2b741ba8b17123a247c49087f90fde1fc443c88f310de226c188831303ce07a44028a3a969f27d44b78787158e100c287805e968b27d44da896f0e061c0434986950036050409d8ac70f0e2d2c56f480593ea2b1c3c58ad90f0e2b7c4da8145015a2d144028b4d8e022d2e396872b00fd201605c851f13ea26d44f9896d0a5e1424296807f0e5a1bfc1628751058e16941ac846f08ee2aa4536842302a2030402781a5100a24b441d4b458172147c3a3874313ea26d44f989b312da08045a2852f0a1214b403f829d0442087c56b8a6d0d520ce42d2871708462aa403580c3169320445a3c04f0fc620125a2c7430e061c04346870f0d522b5a5a1c7110d512d063838ad8967f1f7c05e8b3d8fba001a59dc6930a2e1c0a59cc6930d2a006a59bc007166b013c3ee892b10052cce49587dc966324cc43c4b2f901e24ac45c4b2d88061e6a595c5150c9e17ba58cc7590eaa2c62594c42f0f492c9e1078211164b001c03587e1125a2042591c81100d52c863a78b17122224cc48e4b1f8952129437e4b1d8726046a58dc6d50edd2c6611186c6962f1b6c3b74b13962e2c4c4da896f06b60dfc1c083751476287c52a8b010eb616142c380d3003607cc1944b1796260d6c1b4838106ea29b450f8a5505f22c0406985a10f220c9a589cb130edd2c5606985a296271b6c56a4b1186ea2992587ca65161b0dfc5174b0b961229941ba8a4896130d8c1b48a4c960f2c1c5738aef0d9e2be2583cb0715c21b545724b078da21b6c5764b059576170456a4b0196022c0c55285c115512c0e2e385bd15712c065598ac30b762b7257fc029014e056c0a1806d00bd) (ReplayFast.packedGroup 6 0x25743e7898512fa18c45e68c218c6230843bf4bcd804600843b1876112aa25d417287151799308636686e312e230844ba4c0b8ff224c46064bc397ea312c4aa87630efe1b3437486e3129a25f44b889751836302c5e14c4b866e2544011802105ca0c5443687f912622fcc3e3898497eb0cdc4a881031292008c010839707520eac3b9877712aa25744a682e5062a21b43fc891112621f1c4c28bdf084a16d45e387a50e9e0804105870f0cf61b0c4ba4bf38c622f7e21287a6977b248c46143378206252419b8bf4918324cc460433792ca0cdc4ae87cf130a1f644b68631020625241d180dd0b7625845bd8bef0efe25345de86e317be2fcc4aa4337820625241d180dd17ea0cdc4c2875f0efe31265f786e317be25344ba820104162e0c4aa4bf587461df43c187630ec225544ba86e917ea2f7a19bc10312920e8c06e833712aa1d8c5c1877f04022f7a19bc9650b5e10943d389310ff22144622897d066e311e5f5894c988b040c4a483a30efe2dec4b08c438b7630fe3e9896c9787008c00f86d717852dee3aa8943003a034c5bd8327184f0a641944bc385a2092219bc6cd0dca30fc4b88975066e19f438a8bc318352f7e36686e3184e2f7a620cc3d12e930fe36686e512e225d460d871511de1e943f98938984f25d46138970987b306c4b84c3b88221e5261cc60b0f3130de308879a986b1fdc49448d79256235a619c2fb07ea0c9240cc8db0fdb01ac3f6881898631d8c3be4c218e2a306c61087a2985f1d6437f4bbd8d9a1f3c4c283910ec6008c00f8bbd17060be420b847d04021e9c192893104961fe44a68851048930b639087a298570e2c3bf410382062592614c4010f35309e6058c1a984b05041ef48598fee2162611c92310a930865cf88e8983f1ba44a64c1d8c661eaa60dc02500462e5a60cc715182f19f43534c158cfa1aaa609c67d0e2a1b3c3544be188762f82608c2230d85303e180845107b1303631887a68207038c4aa85c50b86040c4c0896d0fa61d8c0128023003e1df43bc839507221b34371894d12ba25f44ba897105a219f412486a118172ff44294c098e5e1efa46ec7a3173e2372603c2bf00fd30161c5877c98072ffc44c488d911a0fc25efc023003e1b343748bde98030e743be4bff925e21ba5fec92f11d52e8e58d871517452fee30c8bf9898a167a43cc8791266225a490c7f1124120be495882e97ef2484491889a97eb082c4a64bf3841625d25f8c94d17df1ba45d54bed8f4e15143d2481180d604c44088831925a20c25f5c6cd0046007c12482d112f92f965f2886c97d3145c2fa4be78e361e8a5f2c7f912621e9a5f1c40107b12f86180835297bf09144a64bdd896a1aa25edc76305f20e2c1a948578fe6215a5ecc61b17af1f243c94bd58e9e21b4499891097a70fec3ca4bd18986167a5e7c7cb0f292f3618a886d0ff224c43d14bcb8c461e4a5e4c7d90ef12f1e011802105ca0c5419c8bc5966221b25e1c8eb0d522f063f788f4977f18b43d34bbd85f20e141a94b95972a215a5ddc4010f292ee638786c2976f1f543ca4bb58fee21da5d9c40d00bd2ec648f892f10de0c525d7c7ef11d61a825d6c7d50ef922fe49788be97570e843bf4ba996ba21ca5d3c7410e221c325d2c7c90f292e8e3d28ba1923a2e7e4998930973b23cc48e4b9b8e822e66490892312152e5e33e86a0972b243c492484b9236212a442c7f911092e4e1738b918046008418a4b8f87221df25c6c61b0f252e2e4918936915b246c4564b8989921a9a5c3c5f90ba92016402886e970b102c24a4b8385f21d8c1c5835497031f2c5bfc40b0f292df641a8861920a2182479c93311e52dee3aa87530b42168c193816b16f314d402f4b778a5e1c0a5bac75f0f9a1df25b9c52f0f2503fe1728931126e1fe43f8886d112e21f4189847101fe0cea5b5c55916d52dc613d870496df087437286c696db1d843ae4b6b858601fa5b4c71115ad2d9e1ae86cf0e860b4410581e70d522d961208b6391e624cc4284b618eb60f2c2f84133826604de56c813715b523e613583da91971c1c56d4805925e247a37cc0e901ce2c9a2ebc3390d52142643f84b5921e23e209bc70715a904ce09b8adf0266175c5b04133826e2b7c4fa89b5026609e4284807f08aa12d437c85d7100914262eb813715be04cc25a827313ea25bc284805f080a232a451c0af0eb9175e25a813304e627d44b785d70a5e189402f45d7826e2b7c09984b50df609e413d827313ea26d44b7879b0f26228c1e483cd078a0fec202801b00be161c284852d0eba01fc2d287b1014a03240de8196826f12d4099827904f609cc4fa89b512de1e1c09b8ac70a2e145428785d7003601fc02f81410612185c5af4b618ebe2c02402c8050f812cd64018b3496bf0f640ca85f08a3f05042f844b5896a1d5c28f86fc96bb1fcc4774b4b81c60cea59cc20b0671147e4b789b5026609ec25a85d7158e1e1c56f875b0a3e27d45a5879508aa1f1c1ec80b5003616145804b358e16013a25ac13304f209cc4fa89b512de12d459a8adf0f0e2b1c09f8141027201fc59c805f0dfa18542ad85ee966b147c3cd8b3509692d6e3ca87af0eb92cd6099827313ea25bc0af805f0c46147c465c795100b1f1c58044b5896a26d44fa81330a3e20142fb8ac70f0e2b7c3cd82730e8e25bc37e87950ea2)) (q (ReplayFast.packedGroup 6 0x107c3d24b85811e02341ce8b849997005400c858c99930cec37c83389027204c0354cc78f962f32471c8e511c5319600b814118c933163088b0099871d6c28b85f707aa2cea660c5bd13d132fe50485c113d932be046808b074632ba65ec7590df931861ad83a918c20cea65dc5c1141132e62e089f4815f02bc038806d0c22186c32a4b33800e2ccc41c4cb78e2a1e8a628c67d18a132d64988933120d32ce39d86fc99630bec1ec4caf81a60472656c707140132ae636871514022d3c4fe4ca98b3a13c2653c2e50621329608f85d89947105c3e04b5381722d4a650c0cd0655327e0d089d098ef31dc3ae4c59811e02343d587a3082e1e2462c4c9d8dee0f7a64dc9e113ba0c041ec4c6d8f0a31b264cc0c10629325e36686e913f2275433e8c9584161aa25e0c20b0e9e1aa45e08912992710945ef8c918672323e49b8c8d924621f2645c9371907248c47b4597862a165c3504c7d8d1a1bf263bc015002e1a5a057c9e913da31dc4f4808b015e023463e811b13a216fc4f64c7d815e27b44f48091011a022c038898d00a2251c641866718fa16fc4e8811501b6005c64587790ec2137c27b4c8b8122022c038898d00aa251c26386e309be13c2644c1e706312e5e0f38b9698fb0e8c63e4c8785a2091a642c4c909e1320e4f487f513d931fe5f58312815f27b44f480af0feb16ec4fa40af93d227b463b89e90c52199c63f89ed18fa2764046808b00a2251c05780f1072e036c08e40af81ba27a44f6857101220234045806d131a01544a389dd01f60b9400a8017014a02b4057811d06b60eac1d489d513ca320c44087f5118e16e426484c709e1320e0378053067a0cec1058417084a10644fe8a0d13c21d843e083df0e4a09fa63fc08d011601b44c68c7f1902282460280f907460472640c5bd13d931fe4f6806d131a029407d8c77180b1d8c6024c7d8b7e274263dc06d00a231e605a814498ef16f45044c758efa11e4037806d0802301422d4c7387c20c42638cbc5067531be047808b072a30fa636c7130f4531ae1f0879a98d308a43654c6784521b1a632c51b0bed227e20f8bbe8fef1fdc44f4c638e3e1a9a630c0e313a1317e176833a98bb0e2c17c832498b7105c2178c5989220fec4f04c578e3e1aa262ac0e318a7106419d4c5184161aaa627c7c70f252d3630887928fc324b43f047e38fc612e45a64b49969201aa626c2e506750cce3c2871f0665312e0ce842308e902fe05f831298930f8c2384c4786ea0b9c1f183108fbf1f7c5004b3d8dce1b02401c803009d1f7e3838a048a031f7c59e44fd888e124a133c0c10625099613282670bb21754092812d0a0213f459b47a9883e1ea2458c92b11613116252852d098d310e2c185f097971e545e58bb298830e3461fc22304bd2ece2078bb2987b089c3614c35871a0d42610cc210c3e1e4a610c7930f2a18845d94c1f96e614625fac535098d2fc63c98795081a2d1630b8b44979b111c3e14bc7874a06cc08d494388160c9a477c4db0d8123ae492876e90ef034c08b486f90ee30d43b747f38b3a13e23f8c78717bd1fbe2de8960866b10bc6064333884a1e92121c67b04021b0a081c98106660cd41ad81030efa1d8c3af8955130a1e244ac8bbb12a20d745e9895c82070cd41ad83331302040c4a48943003a1f544ae82430eaa1d8c3af8955130a0d741b287890f0e25444a6895912d210041938325019e07dc02f86150f35090e4c087d512ba0cd4121895106e22534374898116f60cd2121c9810faa257419a835b01ba1fc43668242866b0ccc3a38981020625240118021066a1fbc3b187610ebe25544ba89850f1225645dd8951062a21cc3f988ef10de2f0c3c1486f87520eac4ae8bcd12991fbe3a3802300421de43fc8951062a21bc3f7877d10a60ea41d58c4712b91fe61d1877c866b0ccc3a38981004600843ea895d0fa625b419a87630ec21d7c3b8895512ca25d44c284250c6225f438a87ab12621fe44368315188a254219ac3330e8e1d0c012802300420cd43668bc712a20c544758872978f260419a80dd189123ae3f988ef0d4225c219ac981066a1dfa3f8c77f13010cde34686c0866b260419987d512ba1d1c0818949004600841d18397075625444aa894d062a21b43fc89310f8e26143c2842512f22f1c3e98201041625b44ba868d0d861c3c3d5863112c90cce4c08337066a1fc4475876312aa0ccc3af89850ec225d44b285af178625f447487150ff224c43d648eb86b61df23f8c35b0f050cd619b898111d62fc43b187610ebe25544b28975130a0cd4199835d12ba1f644b6897d181a1c5449b87f111ee25d42d886ad0d9e25c25f8cb7b17e21f544ae4bf186e2307a5bdc35b0efd23ae19b835b1302040c4a4895111d62dec4b08c4312c923ae4a8833706b626044b288eb12ba1f643e7896d130a30844be48eb86b61dfc36680dd0487008c00f8bf112aa2e0c100897d17de2534168824310a61fbc4758bc297e30d945f84bc38d9a1b8c620433793022f0c19b4beb87c21e5219bc33712a2040c4a4802300422fac5fa87630ec225544ba82e5062a21cc3f988ef0f061b3461e4bf58206252419b89510efa2fae0118021072e0ea41d5895512ba2534172831510de1fbc4298beb0ef21d843af8975130a2f361058425178d2f0e4c08965187e2fd419b89511786) (q (ReplayFast.packedGroup 6 0xabe45082ae90cb2284445418191ca0602051c8e5014520de47288d0903b23944634547921e151a3a7c9190e9d205e48b874e902b24543a7480d92221d3a2a3c8b70a8d128645284a085ef21ac17b42af90ca0aba0c0c8370301028e40e80a280d7205c0354809902a01aa027c80d009d201e403804e8fd7202402740078fd6001a3f4c7e9000d1f9e3f380068fcb1f940034b718d2a2dc2132c78d04c903fe1b080fe8df300c437c4b2780662c9a059c0b318ed31962c58c648fbb008c3ee4cff8cfa33fa3d4c7890f510cd63c483349a7b0eac69e445f8606117a6b4c3ab1a69358e3b48d629a2f1da468b4cfb871e33ea5f1c2fb17c503b601880ec85ab021c16a42d3810e0b4a0d1c0850345069604281a4818b00840624b298f122ca20f7c02303dd07ae01181ea83db008c0f640eb806203aa10ac0330429084e0198212842f00cc10b44d1806a134226ac03509a9134e01a84d2897b009425e4565811215925b7c69116dd010600f80409a770a4469d4d678faa2f4a6b2c08f1ac9331e3b38cc698df1b946374bf5805a2fd226fc03d09bd15b6048856c81af00a406b40d98052036206dc02901b50b7604782dc85c3023c17041b5811a06d20ddc08d0375011601b8044837b02340de41b7811a06da5b5c03d16d503d601c80f481f300e407c40f7807203da119c03b046508b601d822c81f700e407d42df811e0b7a0ffc02b03fd06e604681b8846300ec1184235807608d2117c03b045d131e01684c683fb00ac0fe41f9805607e20fdc02b03f533ae2968cea988b00b462247dd8cfa1a1c344800703da1f7449588409acb0a3c16f4d638602345a6b0c1a106e611c26afc56709e135760d986789ab7145437e4d598a2a1a3439386fc9aaf1b943bf4d558c622a926a9c36116953546021811c8f031d843c04871924621c26a7cab10db62aaa6a6c639154d352e0ac848e9a931d7c3e04d47831e0f626a2c27307ad203e407806a9a870ab4155833882af055c189480b809e23644054d418cfa2aaa3f0c7e1000d30be61783d69a7f06cc5804d3d8dd21e0a69dc1cd03f934e62fc879a9a6f07540e983d69a6b010c08d4d3381c62862698c04309f134be14883d69a5b15ac3394b2f965e01aa695c27b07ad34a625b86a09a4313246904d2780862f1a692caa50b8a2862691c707155d34862af84f08f031ba43c04d1f8dd21dfa68ec579154d346e34686fe9a330ae437f4c77816a31da455c92b1155345e111835091ef248c47b86a89a2b0bb421783bc9a272ca43d28d11883e299222fc22906b1117626d86c686af117c03c845c869f0d5c3aa834e98231da46084d0f8c821e9a633c6910ed2319a630c7470e9631843d24d0d94762b6c56f8a8305a2107c2374c7986021d741eb83dd089e31e2685c80506213426312862300bd341e30f862100bd0946129825109f13416241847d06a1340e02d805d082934060ca846099ff1b443b78b9d0d5533f6194832502ce036267dc44501e60d4a67cc36519ef0bb420c83389227244c3a74c078076301a67ac029005a168a679c297082933c617382e514c533be3af8ac299db19f433f8aea901f24ac4074ceb894a146a674c029005a1692673c60b19893396173831099c71f1c3af87be99bf02440458c8499ab09ec3814cab995627b2667c7250f7d01464f680510c1618444fa8cab8b7627a2476c92311d931866308938992f1f3c3be4c8185a211d263ac6850e3e3252441c8a11105318625a86a698b71e143d24c598df60f7a5c5c7150e2627f43468a00970b02cc0a14931874a122a029c7470f4901460578091011a014402a805313d2189c6678c811411014e30d89f500a632fa43ec1e706292156048808b131a01c427b84f90982137a3f9cba10f4511e666a87a6820f0c2c3ae40538c3627d405787f3020e28343af87bf0f861df43bc887d13fa2814387841700a601443ca83e108f231d44f2841510aa114444d89dd124623dc64b487d940a27e43928cac820f186c4fa87f3140a27c4316878713f2041c4f28b8513b224c43be839113ba0b945c587a7126e248c43e8c6113d92e2e047808d18b524c65c289d90f0e1d8c3b089dd13da27f417285790cfa1c543a78c5917162452083c9f10c5a1e1c4fc879507c2041c4ee842517be24dc4988923126623dc44b88550efa1e0c3b089fd0e2a325a42ac35b08e211bc0d082d113a20eac4ea41078ec630143be877913b20d6c1cb83950d9a27444ea81a105a2079c23b889b124621544388249020e0c6264fc9d519371ba427b47f38fe627b2461c6cf1832322c3d347f399be186c4fa89f10f8e283431687870faa279450287910122023404585f90af232ac49b89351262248c49789331186233444b85d9023e326c64f84c90b7203742e189d1023604543bb87f2993f0244046808b09e213dc2ce86e913aa0b4423a8777023a327a655c9f10c5a1e1c6068bf30f46107c64d89dd13c231ec3b183011955337e30d89f513e21f1c506862d0f0e1f544f28a0519be0d6c048808d011613c427b859d0dd204744ea837d13a1337e4fc84c919be27f436787151832338664587a299bf0d6c66ec76119b71b8c3bf4caf93a232bc4ec4cd993fa335e38a8a049937105c212841f193533565d0876e99a713ec37e4cd192721d04486c90f1219333e3e98676999b) (ReplayFast.packedGroup 6 0x2b1451b89ed14a22f945e58a929b7f37046df8ad312d628e44f88a5317ca2f2c54a4ddf818a1f9c4124b8f8ec62e3a6dfc5791bbe29542e18a111b7a296433e8de914c237045248dbf1bc30bb46dc4ddf8af237041738ded0b86377c5238de5111624d43d38dbf083e37ba6efc2e71b8237846ef8aa3132221b4406867d1b7a2bc26efc4671bbd37861738dc117ca37bc6df8937102a19f46f08de3953636f63b08dbc9bc337846f18dd700a21d4c67a8bca9b7f37046df87a69bdf1d8c3be8391072e285a6f6cadf12de27d451d8be517962a5a6f5c3e10f3937a63b183970ef9378e6f18dd71bc1379e0968b369bcb264c4a7894d13aa0b9c2c7867d0d021a0c51f8761179628cc20f83e3181a24dc49a893d10e221ac3fb83bd1ac204940968501103e1df4062835b0625378e33e87530ec233a44fe8bca9bc327444a58bca9bbf261c5068bcb154536fe2178d8312ae27745e54dbd8dc61de26d9cbb30f2936b66de84171b7e37446d6878f1b662a9a6edc9f10026003c00888a49b5b2c0420b8dad1b962aaa6d6c75f1b5a28d45548aa7154a293c2e1857905ce338c50c877d1bb60ea44068a9110da26426d6c75f1b5a28dc5288ab90b921df43bc8a1b072e0ea43718a6915262af456083e31bbb0b444994dad8ebe15c42dd85bf1476295450f8ce305ce1df43bc8dad06b60e5c371888b14da2b5c43d8b389bb719f433f8aad0e4a2aba6d6c67d0cfe36b26dfcdd11b7e2c026ecc2e7111536fe6cf8dc11b7e2ad45558a3515522a9c5528a4f0f4e2f942bc82e7126e2a4440a867d155a1d842e1877d075228626dfcdc11b3e36fc55d8ac5146e2adc5288ab90f4e2f942b982e7126e2a4c40a867d0b922af450d87611baf0ea43be4dbf9b8236fc6eac5bb15a936fe2b885bb147636fc52a4dbd960236f46e9c75f0f8536f66de8dd1950629f42dd8a7e9b7b37046de8dcf949e373652a85bb14a137063c4878f15a536f61738d9f1b822ad45558a3515522a9c5528be50af22a442e18a1907521df43b08763155a36f45334dc19b82372e56a85bb1575372641588129b8336cc6e08dc7947637162dd8a369b870c0c1174dc18ae60b9c6cf8dbf158a2ae45f285c91526286c1d4877d0ec21d8c55e8dbd14d136fe17385bf0b76287c56f8be5152e0ea43be87610ec62b5c5368dbd8cfa36ee6bc8db9911624d26dbc0350a7e134c6dac007115d36ce5638db18b762ada6d7c88b0cfa2af25eec20b17b936b656b872515b136ae55f872515792f9620f8be5132136a64188b229b4f369c1bf83751459369e5198379149936966d2836d06f229226d2ca2d06c628ba4c8c3e31321368e3c48787150136863c48d109b3f367c6d08ac70c722ae26d0c62d0c622ada6cfcadf158a18ac5694d9d85da0ce26cdc26d0e0136662a6855709ed365e3b78b050dbe28ec6cac5c1146d364e2b18561169136460c781449b1f0af416081dc9b1b089c3654d8b94ee2a346bc8afc9b1309ec37f4d878aa61bf26c2c1a10cc535ee2ab84de98af1a1462b4d119a2235ea6c1c41f085e2992688c7a71af234426c0cd7914ea31b45394d7f831e050a6bec6910d1e35c26bdca7b17be298a6bcc42f0f4d31465748a4715e2314453c4d778ab61cec6bac0790cb135ce01580290651195e34a82fd0eb9194e32b807b0ca535c603b80730cb135be2c286930eb935b60c980f49ad713142784d65898213c24dcc9c1137134ee0c980fa98ef1a3c3604b6996d22b6260cc6dd0dc22b9a5b7cb6f145e0d9c5074b6f86fa0d9450949c193822ae42e28a1e939b1a4c34a801a9393168c0b4859e938b0bfc2c3875c938317042e68a1a937b24442e0891893732b7456185c3145126d652a8a510b82297a4d8c30b007200ec1a749ad80b6050a4d4c03d00761b2a4d2c6e10edd26865088397149126763678a3e933329bc1cb8a20932b0ca4193829903f126461738371131b079c188494788320d94237494183420df423b493385da10641b2820b067224be43c846e925b1f5c610492b8d9e306200dc97f003524664b38918922f258c48b491592be2452489c957122524464b78910921f260c4874905930e2412472c97b11c923664a988d891a3252c46848cd92ee2332463c973118d22de4a788b69167256c45948a592d6229222fc76908bd248e3b08b6e80ff251c03f4895928e225201bc027006d246e0158d3a85630ac46b24045804e0112020c083005e010203fc94100fd004e009807e8023004403f400f801e01fa00dc9c5003524664d6801a922f26a400d4915934a006a489c99d003524464da801a921f272400d4905939a006a472c9c1003523664cc801a91a3264400d48cd937a006a463c9b9003522de4ca801a9167268400d48a59362006a44ac98d003501d603a801a80e701cc00d403d807a006a01dc03b003500de01b801a80ef01dc00d40398072006a027c895009d001e44a800691272254449406b91b201aa3f4c8d90fd120fe46c883e900323644004809920a20223f5c9050fd51f9e48287e690d32414434484d920a21323f2c91b0fc9210e48d88429057246c41548239236208a3ffc91b0ffd228649688b290bb24b442e4821925a208242dc92b10b5211e4958846904f24ac413481592462052445c92f1225128649784a0910f24bc466486b925e221a406c9331019)))) (q (q (ReplayFast.packedGroup 6 0x203435082f30fc5236e34186810fc10b3611c82cd11b62d3455448db95be28ec4f989b30ba239f454b88db13222b5246dc37107c6107c3c482e710da2ffc4428b9f11320ef41dd87a50f4e11c40bc82a70a8a053440787ed1072236c0d285bf0c8539f64fa896f17e139e656d871315b139d63188cb69ce3074c13e4d5590a60902166cd5504720b343c48e66859b0b347334df987c637e2734c5711589399e2dd8ac49ccb2a8c20c8a789cc300bc01982449b93020c04382489b53047c2f842a385460aac1204861930628245f8457592422222166c2cd0ae91e8619d8d431b9203b22bac58f16010b4e41988350fca21842ba8268859b0b4c166835f06e20ddc73282d306ee0dc41af87950f2610340288e6116890b361698da9059a1e8473486311ccd39a63ca879307c210340288ce5168a21b45cf8d79171e255a3d0c2d31b520b3473486310f420ed43ca879307c2185c672841517fe0a4c44c870f1cf22a7c3898715153a346c54d4e6985a60b341da879507c233944368b9f1a221e9c20f8e68859b079c16687950f261034028897316890b3616681e71ce218d40f38e75153139ee38a8a9a9ceb1e541f087a10c6239d45ff88991cf311bc73bc2d1158139d63ca83e103ca078417385d11ca60c4c05e8ac105a21c4c38e846f113221ac1de83bb16fb04c45be82689ce31e9c72fc41f15310b3673882cd0866397a739cae50e262b8a738c5bb1ccd0b362e8893d0fee24d44358937059a398a735ca9d0e262a7a731c1e7153136a66d486311cc639b47354e6f8cfe2afa736ce3f126d398e6d486311cc639ae73387a5083e344c734c5c91bdd398e1698da90c6218cc31a8e631ccf1e543c9840d00a2259c5a24e63926e21c4729893510d607940f0802305ce17447318431083e278c4d1881316461e541f08313017a39342ba87e49cc724dc4388e53126a21ac64681e705ce17443ca83e106260ef405e80c1026220cc418882b01da0cec7318e659bde2992731c93d0fee11c42378085059226dc5914da99b5210cc3d18e5f086624f43fb8e57126a21ac49b8c8d05ce1e543c983e100a20ef47328e629cbf24f43fb8e57126a21ac49b8c8d05ce1e5472f83e114ca0ef4732c1770675398e49b88710f2a1e4c1f0840d06262d140608e619bde255a72fc93710e21e541f08313018237ba6d4c5d105a61e8c49b893510d624f43fb82cd10e21e541f08ce51cb610346d48e5d80a21e4a6d4cda903ce25ca72dc5bb15251a2e4ab8bf0859b21c472982e71722107c1f1846f19ca0c4c1de83bb05a20b2416681e1017a04c4419883510c209a42ba89c30fc915d62ba868b10290b4e1698e598c6228da6fcc0c11ac2300c18943e98d2a09c437f42d39bf228cc20f87a7186224f43fb893510d624dc43883e3083e264c4a689d30ba2339472b83e905a5395e1f1819d08e136a65a2879287d30fa44a789d505ce0a141dd8bf1083e28ca434c0e3141d0b4e49b88711ca624f43fb893510d60b9c20f83e31b5211bc1de83bb19ca0c4c0348097038604c44198835108621a43f581ed0e120b4a72ac571102930c61ad835d186228ba729c2e707d6394606183129bf3253c4ea8bf09b5324f43fb893510d624dc43882e7083e0f8c1de83bb062611bc04b8131053e36a26aac2391aaa1e246fc4e4f8026003c01d4e4d9062217413483bf012e04c2725c1a30cc5392620687949c8f1c1c57c4e4583ce1b7c721c86f19c939064388313017216826aacd550471208e49e87f7126a21ac49b887105ce107c1f188229aab35546fccb4d156935565a68a351aaa37e2408c2a7102138fe4388beb19c937e64b189e905ce17445f88a91083e0f8c1b88df90f4d38f62a98cea9c77219449e4e3986f238661738e189c6f0c542c8c7490b221a8271ac5c914392f165e2899097532ea418a4521893e2f9433f86830fc2001c41d88b50346198c290853b0a0515de2ba85770a0138ce59981a29c6316043f24479883e0dfc23c4e2f8e0e290a716c9fb13762d22715c1e716a538a63b78b53123d389e3838afa96a72ff45ff86a116a60c52712c68b1c4715fc4454e21841208145924e1f87c60c4a3f9c7f30edd08fe623823f08dd38765228dfb15f1386e168846e9c330fa470bc1e50621385612482470382085a709c2d11281384668487929c1f20542ea85d91bea1a1c290853b024a140c45888029c1b1e4c3ca8b731c09382e56f8ac50b762ad2704c889119e09941dd4e078b762952702c16b0c4d380e6068d611c031fdc49e4dff9af210bc1af820b191e36726fecdef14d137ee168837108dd37e649b8935127a21c443587f710470c4c1de8d6108e2053404b816f0262031441188329bef10bc19d4df58d0a1c7c6f9c88b1b7f24d43d14dad903e0312605cafd13332b7c2e08ac48473367c3298dc1076a36b46058a3d15aa295c57482e7160a2b9c6df8937127a21c464687f71bca2a6420f837107c63584672846f04720ce45378999186137964b989f9179536fe4b989f90f4e107c5e58a989817194c1da8dad1b7e367c6e08de5181626d26f6c43308622d226cbc3791b2d302e6f68d9f1b82302c2e08afc981737cc4ea894f148a2f2c6d38a331b2e107c605891c9be72f946f985c1154137ce2e08df1930628245e54ded9b3e37046f64dbf9b3e37046df8de592ce) (q (ReplayFast.packedGroup 6 0x17fc49e87f711be234e2e18a929043152c2b645ff86ee1f5441085ff1b0520863c482e70f4e1e945f6862d0c6a26bc4f78a95159e0f8c46f8ebd0e3a226c4048871106a02fc18980bb026117fe3b187d50f12107c54a895f153e18b463687a3153a1c3c38a8a9b19b61a343b187770d860d14114875d1ade161c01d45478bfe160c2e880030b1e1e2417382390faa18442a387a5126e208443888d28a8f184411c80030faa160c2e8858f0f120b9c1da870f0a8e2bfc49b882110e229941af8eb095ff160c3088ce90f4e18a42f78c430b42167c29684a51d8e03440648aff028601ec03983e919d5151e2e8858f0f120ed459988210a8d2e4e6bf85f496671d8c30885830f4e303431485ef188616842cf8ec701a203242528397028624640c6818b1d49151e2a38a9e8bff000c11c85ff126e21c420f858305ce1f5430888d38b4202e47318c6b062d21f61f083128a8f1d8c4af86110b061c3c38985468bff107c3c483b50bfe18c43ea8a928bff18443d1870f0b0633a43ea8d110ec62a7c63685478e2a2a7454d868d1d8a1d7418283031d8624520d1cec10bdd000e00189371242068c51d8add06f21dbc291c6e115b5068e0d18b0089a7162c182875c8347068c7468eb90347000c17382390346148c5688e8709a62bbc57c85470e162b9a2a3ca07138e260449a88870f121f6c23385ff1bea222c1db85470cfa17f440589010e1917fe2bc8ac28a8f24ec4718935110e24dc3c4888b076e176470786890d0e04b40958e330cc5134e7438a4504721f6c57c8ac314522b444e389811276238c49a88870f120b9c2bc888b0cf60edc2ff835f14ee1da42a384d30bf217645c985d48bff1e2449a888715a215e41db846714520b9c4458a07138e260449b88711c3221f42c385850a8e243c53b81bf09fd0ede2ff83b68a8f161c2c2890f037e2b442bc86a3130224d44438937177a0e3c6be88d30bf203742ec85d50b7204b424f8db689ff15e449d88e3126a221c49b8c8d12721e2421783390676081c2d880e701d2364c27f85fd0baa392c24f8b3289ff2d1c4018b230a021c6c27f85469afb161c2c2890f0eb61d4c1148d050f352e5e57a867f15cd21f63c4893505ce222c4e389811276238c443893710e221f42fc85d90baa04945c9c12d0256148457348d38ed21d6c2c3858511a60d52470c70715e9237e20f88c187c63582291cd95000624dc49083790ede170475b423f87c608fa0d1c583000624dc43882e70c22068c522852314ee0d7c43e45238472000c0d18a4515f23a1c51486110b0624dc476852315de1b5c2cf84b7172e2b9a43ec5a1017221f457348218f120dc441145238fb61da450485830c2233a441085a10b3e134c2f7852301921304348807719d520863b48ce90b42134c0648d7c8347365449b85830c220b9c1bc8c6b1c81000e58081a315ba000c51d83791d6a365a291c6110b063abc2f7443386060efe34a875c82af3b1c2d0400395ba28ec1bc896f13e625b44d9858f0f1235e43d387a314da10cc218870f15b61b84636871b0e2a1dbc56c8ea710262b5c48f891d115a2ffc44388c11c723a1c7658ac7157215e40018157076f04942ec40038af220841738b4700060c4c1db82838bb2148c2ee41a396021e2417383b51d7e35e43d387a3082e10cc218841f0e1e2e4c4c089831412271c5038d8b15422be4636871b0e2a2bd47538aef0d1a1da47438a29071e3b2c5688ac30af20efc0d182831a12134c3ad85870b0a0d44469c229121d134e3ae859f060a0c0c260890e80070314001809509a616e20d1c579101220f440988ad1056068c5a388e111be17f45de8815110e17542ec849f025a134c07585b890cb221c2ee43bf85ce17fc1f581250bb21bfc469826310ca0efa765c7690d1a160c3088ec50eba0c141818ec313513b163b4868d0b0618443ae85ef060a0c0c28b89a897272e4c6ca4ec39b0e145c32c8ec1831e17d2725cd931c95334e404883c97273afc5808ec10b9a3b0c1bc8ec50dc21dbc48f892717fe221c4718e391d162e4c3c487a30e2a1c6c636870f0f4e107c21884331d4e202441e85c1157e2af455b868d034617fc0928cd30bb5068e6c98b47034617f43314ec9844a0d42763c15b014e035a760c37905ce3b047614ec59cce26aa761c5c115813b06370876f123e2ffc7594ebf9d723a32757c50f1d5d3af617383e31ac20ef475dc86b11313ae65808631146e0de475a876f1d6f1b845604eb585ce247c5ff8d9f1d67160c3088eb18b4202e4635831282af0b9c0ab4eaf97661e6a408c2e706260ef41dd80bd02f22042754c70f1d51055e1f581569d5b2c8c42ec85d04d102fe17383eb017d37e61738df89d570eec754c2630dfd3a9e2198431164537de1768df69d4b0c0c1a94ea3834211c2750c9d9001e004c00888d89d3f170c5624e9d9b3e1e9a74dc16502393a6655687151561262628188b5009e26240034e9782ee026c0984e958cfa1b4c3504e93802222da748c011121d31c60818b9118e22552747caf50e262be2746c63115853a2e2e089ea9d13160c2d04e8781fa26e2733c5c1138d394e34686c29b9b399c56f46f38de609a2166c2e71ca60c4c05e8130847308e41668dcd169a293a742c7610d953a0e3188a509d03297438a8a589cff296c3898a5c9cfb172450847e391b6) (ReplayFast.packedGroup 6 0x2cfe40787fb008127c61bc89a5123e2ffc17389f113d2258c5f88aa693e33acc4b589f1125908ee560897f140a18e45f88ace817f151c0728e41017e039411d8a09130624b23f1c5dd0baa04b40928601166d164659f880284771e2417383790dc2269448f8925123a2ff45ff8857173e2e443d38d790f46105c38d8de5047616f455d81e71b920c542c880bd1cc21e243f18ea684770de450c8a6703662aac1c78e4507c2123a05fc0e5017e37c455985bf158502fe1bb87890dc2269448f8925123a2ffc42b8b9f0f4e1e8c38d8de5017e172c55540bf86ee02fc1738b911c32079c6e483150182269c11d4de58c3637946f58e449c831e2457c83791c821e9c49b89210ede1b7c5724e4b956216f45604e4192fe281420b842f14ea266451381b3071e123c2068bb31a0e15ac33c4e338f12107c7078e259c021e9a2a3c0e50a8e1f5c6be8d931c4237ec2bbcbb517fe24a444c85769c430de41b88aa09bf735f46c98dfb1c4a24a43fb8e0f152515de4d285769bf718e46be8d9305ce37ec7598e211c4b2694550899115cd388649487f70aee383c70ec5bd1521364e20f8aa106f21b84549876f123e2ffc20f82e70c7216f46c98a949c1f0f8c70d4dfb952a37e64c88ac89bdb182c3cd4d939d662a426becaf906f22a7c1f18e4515c926662e28ac0847f1fdc11f45478f12151c3d38937127a21c449087f70fae15dc1bc876f06f21b8411f457795420f8c70e423f95f208fc54f4547883e151c49b89210fae2a846d389a5153d151e20f87890f461f5c5508da7153e25744f189a30dc21c6c3b7891f17fe2a6471c84739c8a0fac11dc7091bd908e61818ec8824f16ec52740e59332298452a82391afa1f5452e8e83145a293452a8df9149a0d94524876306b6295420f82d10f121e9c49e87f71272243449a886b126e320c476893b13ae265c4a88cdb0a8e296452b87151b16230c33e870918261d0411d82090e16158474a849901ca293c093819d08e60f9c40185770a020bd440a41278ac208246c98e2107ce048c17a83bc81cb29344eb899712a229542c784bd14a2229c4078501033a049c07281809bf3107c3c487a7127a1fdc51682d108ea067423783e507ce371449c890d126e308c6fc82d113ae265c4a88dfb0e82158c6c98b470ffa010412382070412268466e8a589bf71b7452b4df993ae265c4a8871d0e362c8c52b8709168d37161be81a108e936de1058d9c9b171a2410286a89afb26644da4d0d883e3a8a4ccc0030472266456f8a470faa2a8c57d82d106e20f8c505898515d2079c4c886dd10e62ffc42b88990492250423b819f00821c2438587ff100d33a6308859e91cf1fdc4734cd3812a03b24ccc00313322bf2599c5830c2216824ccc0031331227e66981a490bb21c41894003800608e41328a3b13e626cc3c482e7076a1f5454b8adb083e0f8c1b88d0d1136226444b887110d62e7c70c8ce5077a0eec3d38bed0f4a07840bc82a716461c4c42e48238a5a17d22ffc5831b3d151e36686d7059a1dfa290cbbd0b7113fe0448d92859b1d843b18a7084cb09941668dc514690b4e1b98df8859b099472c858f04ca08e400187d51466107c4c9894d0f120b9c3d38937126a24f443887f711be283c1668a3909fe0b4c51744ff85ce1e241f1841f10d60ef4096812507760d746498ce506260a940e282851af90b4e3b1839719b628fc51e8a370cfa15e444542cd927a1fdc46f8a0f05ce1e241f1841f126a21ac1de811f0b1e17442c18611104617d42f885a10b3e0d742528553019233ac51788b70ec610ca132c003047213fc13242c987523372132c78905ce1f541648265059a107c1f1837105a211bc44d8899112e21c44358b9f0626339470c83bd0f4e1e945f6814f03c205e4316871d0e2626bc4f78e4d16450b363c482e715222a544ae89a30c5a15cc2fd82cd126e24d449d8815110e238c2e483b70baa1764096812b0a422a62166c62d0f120ed43d18d110b921c543b18b33142d09963c482e715622b3c4e1897d14062a7c44f862d0ae617ec20f83e3126a222c43588870cf60eec13285d504c62bcc27d8702859317442a38937126a24f443587f7059236dc72d8a90859321c43c482e71562270c4be8a9f083e0f8c1b88e5708de0c4c67283bd07763864164809703c20b4c16645478ba21e2417385ff0a8e18d43188a93083e0f8c1b882d10f4a11bc38e871311362264438886b1c320c4c67283bd0776025c0a781e116f9151e3c485470f4d17fe3c48a9f083e303456045478f12107c6c185470c622a4a2a3c7630f4631b43878715153a2a6c34686e30d861b0411484d909a6245227fc5470b1e000c11c87d50bfe33a449b8935127a21c43fb8d8b09fe36de20f8d9787c637ea27fc58f0faa24d449b8871127a1fdc6c58c8d0f120b9c54a8a171b2e360c532835f06723864101862d1346278c4ae8935110e24dc3c48a930af220541db84fe9b2f1f543b1839719b62a6c5498a990af2365633e88149b1721ac3c482e7159e270c4be8a9f083e0f8c1b8847108de0c4c67283bd077638640cf82c9012e07846bec0c5103e216c2808e2504d133a63c48ce9083e3a72674c23900061f5444f85ff0f120ed454a8a170c5a1e8c68887150ec62cce1cb8cdb1535227e3c48acf113e2a7a57fc41f0f4d17fe11c80030faa))) (q (ReplayFast.packedGroup 6 0x3b8610f8443069d3b7e0d989bc886b10d46a187a49dbb168c48b4edb84f21bfa76cc9bd121d3b5e4688ed581c62462080c19901ba00a40138101022a252a666c425067121063c48ccc8687003400580090eb60d0c4204ed38676037408c4eb59d623ad40dc4343801a002c00483431da3243c764c5bd1231210667a891683d721040f54ec18d021a0c2804c0187561df249fc20b0481199616889468c6f1f6460043439d921f4c3c98ec90fa6259c3aa800d0016002430d860b12c62294768835b12e61de46de86cd0dd2233400d88b70cfa18dc1a184cd0b7e252c1cb83a90746255c4af88d904160b440f38b650d550d0e33e835b0ae20b8c0058009068616fc4a5839707520e8c4ab895f0616082c76089870f0e324a31bc02d004e00343328d7b09e10d0e1ad875505c6251449f801d0c6e18e44c387c31d82105c1a1895b12ae1e3c7528cc89da33b243e98eae9d9f047408c818503713b36006800b001225cc765c70700353b264b3875b19ea3afc4b7482189ea208427c4ec38dc61b0a760c7550f8e1f0c1e187949d7f16ec4b14ebd8faa1e4a75cc5530be93ad60c387c29d671f1c3be4eb1831206e2757c7550ef93ab61d18ea781a60c9a74ec4cd099e2c9263fc4110826017a5bcc7950f2610442098b7898a31d843b18ac506b631fc25b8e9d14560eac6284e9d8ec22bc43b18a79158a1dcc1ad8e9d1546038c1728eaf15d219f45068987169a2b4c2bc8ea7151e1e54708c4031c213a9e20c8dc106763a96441874e9d3b2b143b18c7f096e1d841ad83a718a3314457444a38946137a628caf10cfa29e41728a0b1396291c10581e70da63a5447488f111e62cc442c8c510d520cf412284cf1a8603a40718b3e98ff1d8c3b087750ee60d6c63f8a471d3a2bc453c820b05ca1e541f08ae906221b4c4398857096a09147538c5098ff1d8c53c8ac50ee61d543a9835b074e0eac63f8aa29d3b079c5744c7f85ca0c3450689871456038c74e8ead151e31fc43d833b082e3a94757c5bf156931fe5158e9d17fe31fa756c2e508320f8c19d8b5996b221ea753c4c9007e13d2752c5a30b3e3b1c6848ea387b20a4c1ef4e9d817203042d18ab49d1b060c3394e8785a21b843a04e33867638cc211880e9d071d2c1884e6d831206d2731c38b071226e2730c45107ad396e099878f150539660998a829caf27d4008800f1221393634182e91029391634182e9111538fe1c583509c731a3c34888e49c670cec154833c9c3302ec175831296871a145a14e0f8dbe1dba6ffc011002600e26fec1b3023937ee1bc8e449bd7171455d4de5805200b42d348058ae61762142c805062509a60e1828504d130c636d8a3c907f1f645c741e18b7a2ac205fc0e5017e078441f87d31c8228e431c8a3698430b2c23749f1836619d2133c37304cd20fe41f8a330fa630c451b8a43107e28cc1f1841f0f120b9c3d3893510d60ef41dd893d0fee24dc43887d3132619741898ce508e211bc05c814f012e070c142819902de0b2c4f88a350ae2030440a8a0f034a1f746f48839145e211c10a8c9293e31f4c30d85a70b4219e43a984e70ef120fe3e9894f13aa308211dc5711469078605f80e5107e08ec4f887d31c8207846f58de517fe22645498def883e383a6f5c37106ee0d7c6fe4de583c22a4c638c991157507863c482e70c8218fc31c8a95135e27bc20f83e306e2383c44d8899112e21c44358b9f19ca0c4c70c83bd08621e940f0814f16461c4c72649f18fa639044f8468b8b06181c2d0423b8d1608ea4b5c707157d1a2e3ec8b8f12d60d7c3ec8b8f0eda1a2c3ec80af12ce308240cc8190c8525ae057895718411a2e05782e70c721a2c2178c711bd624dc4388de512d6079c1f08ce49bd710bc31c863f0c821e2417384311bca079c36e896b07c23394439886d10ae2cc46e4857706762c8c2da80e711b620324b5cc210f2e182c4b54de592e63082345c0af0d1629aa6f1cdb90f4908ee3ec823a93e32b3c31c8ac0907f02fc072883f13e22f943e98789076a2a640f38de31bde3444532893706be38fa6f1c9f117ca2a640f387d30f120ddc73687d30f461c546f14be586e238ca4f8c789153e2f94572483f817e20fc072484590c22afa41fc7d91b7a02bc5c78c210f1225dc6ff8956820b1e8c636871515d502fe3c480e50cba02fc4e98993148a290c4f88a331b4e107c08287a708621e945f68713107e28f22bac3bb0aea1dba41fc3e305ce2c5c48f8bff10d6311c1dd83bd03c607a40bc8eac820b0f8c1738937126a24f4438892110d61fdc6238313162e0eec1de847103860a140a7816f020a07b40d2883f108927c605f8a4501ca27c451b4d93947a35f63838a4093e327c42de8a3493e31f5c4a789d5179521863838aba8aef00bc01989b70a8f079c12244798112021c3a044318f1210c438e87a488e737240f389f6815f02bc6f5423f805200b44b1861b0b4d02be0468091015e19e205fc0bf1c4208fc6be8dfb1b2615da11fce21047e2be47198aa0847f38843c4823f1c6626944ae89e31346247c48e8bff173e38e43d387a30e3611cc54c423f9c421e2454f841f08f21e9c49b893d10e208fa05fc547017e08ec4f88ac30c72218456849f181ca27c46f24e418c161e4a6f2cde501c937ae04680910ced37964b389ed125927c631c85bd13e1) (q (ReplayFast.packedGroup 6 0x24005800d122e3794006800b0012186c4de89671296009c4c1494b801a002c00489bd12a6260a013c01d12de170c4a58397004d3b3634687291db53afe39287c09d6b062c07a4d738c7231b268cc7d30ef1261e3e487c292ff0fb40f4831892ef18fc616495f92be08ba4b1c7d71871257e1608d1892b71c7c62d405784020972014c4c919fd009e02b8029004e3b3a4abc7870c721e9a4a9c07f00391dee3ea877a929f17bc2ad86fc914b05cc0ba87a686870ad416f42a1857e08ba089c35106b20e5c07a407f8ec60e445d6402b855200aa016c1c703820c42015c2a108dd007600e800900160034016895312ae0bb44598343005200ac080401d805a254c00e895f12ae0d0c014800d00160024015807f083222cc080c401065501fe03f802d12a60d0c1ad8d7280ff00b44a9801d12be0d0c014800d001600240158101191a220c44d8929022601fc4c14113868600a4015802d12a60ca4006800b00121dbc780894f073e256c468410192ae003400580090676040444d89210226243c0168953068600a4006800b001200ac19488a512960e7c45b8f010edd22964ab800d0016002476a411392ae0cec0168953068600a4006800b001200ac19483a31dad04064ab833b005a254c00e895f068600a4015832b07c2040203fc32906560e841f088b708de0b444bf402d803a257c4ab8977130e1094452802d127a1fdc089402d92ae259c00e895f12ee261c03f896f001a002c004802c914b259c03f896f12ee261c00e895f12ae00340058009191a24dc016cbf30f0e22940168ebe8227255c03f811312960b9400e895f06ba015c0148027067603744b181149c2f0fb470b428987da0c44144846e8b1b16344094963833206e40c3818312c525de004800d0016259c03f896f12ee1704487497780fe044c4a5801d00ae00a401380090ebe1f1c75a8efe92e71f1c3ca4963803a257c4ab835d06860034005800908e231241f08ef48cd309e41ef41ed908607b22ebc5410d4d01fe004800d001601fc48c458d9096085211fc2c308c501fe089894b12ae0b94006800b00123be476e83ab116e08fc4c3875f0f9a01fc2eb87bf0b1a3b9c4b945d78226252c77c8009047e261c3e68029004e34ec08a86690f2501fe00e895f12ae0d0c02b800d0016002420b84190f861f04459864b0c9a191c03f458d8f9a1d7c3bc86cd0f7e1c3c2eb8976847f00744af8957084a003400580090226252c77c8edd075622dc11f89630ae20b941ae8f07114a16343c38ecd119a082c19c887b111619f44b94ecd8686003400580090ec23b345a788e49e0f3be4782c7d31c813bfe08a80fb1a7606443e14ef9847e258c006800b001216f4487442385ca0d7421180e9067539461f78e5098930d7420c8c489def1c4c62d4ef587b222ca11fc58f047d3b7601480270012046408e818501f536463d38bed1031256e2e2891882270024006800b0226246203fcd9100fe0af41ef41138226170c4b7411392ce16fc11f401d822600746b38982803b044c1a18029005600744a983f50655099611686ca803b255c089800d0016002413288b712e60ed400e4945914e1fec02080c1097900760f386df06c60b943b7891f17fe0c54188815508ce251400e828d07e22244405870912fd10de21b833b02fa1e9a132c113001a002c004826511a20fec4ad85cd12dd00b601680290c223b4e2c185a492b71f5c4ad4dfd87e233d63f5888e92b71e5c30d8f0484cb255c1b1800d0016002400d82651dfe1dba132c3a50052009c08c891d1662044c1fd895706c60b941a1800901ba0cec20b83d9031603ea089c9570226256c6fe8edd129600340058009121e3b240058009001a3be446c8363130e10bc1768029004e245c11f896f04ca0e9476989870f12323449b8d790bfe33d276ec00d001600244878edd0b9a3bda76ec009001600342e5890e9bfb0024005800d0226261c4ab8dfd12de3b742e189189dbb252c014802700120ea408e8119035203ea6fec95b0f1210bc1768ef5001600240068ef911b23b746fe88d11e0e222c43d8ed506753c1e3ea89730cfa25de6de89769bfb0ea46fe4ef59dea08fa780c6df12e537f601480271bf93b76014802706b60d846fe894a92f7220c19e4113822625ec00487cb001a002c783890f1dba1d4c7804f0792ce1f2c3af87c10892112c03f864b12de170c6eb894a9e031f04224844b00fe192c4de497b822625ec0058009001a3c04783875f121e3b7676e89669e0f25ec3df4f058b96258a781c3a916e93c063a987be9dfb16ec4b3497b8016002400687d10f9e3b62089c00d0016002448c897b1dfa044a77fc6db12e5044e005800d0012044c76c4efd92f6003400580090226243c22587d10c9a1f0c3a98edd805a00a4006800b001216f476e41138896003400580090ebe1f3c3e1864d032606244b7896702263bee2e188d0822700a401383a902253bce406891c92f73bcc396897a9deb003400580090ae224622ebc20b1dea175a77cc343005200ac205832a9def08fc4b74ef586860d6c1af8d7312a53bce03f872b12f73b344bd4ef18e221a145e04c1d8e363072777c7d70f293bb638d863f0f550406080847082a711d40a9846e9dd71f243df4ee998d611ba773c00d0016002433f867d11ca1c944bb4ee5879209f2771c6470f85) (ReplayFast.packedGroup 6 0x10941268a048793335c4fe806d00de01c404689f513ba1fc46ed870f0f3e119c23180551e8e1d84502871314020f247a2878913c23c5417d827b1e750f263b08051193601bc3cf806d00aa01c475080bf13c21bfc3cd827b07923cee79d875c9e8f28244ee8c9b13aa1b7c028806f00da01c47a38ea103ce31ac4b34f479e8a1e2461489e09e8b02344fa8bf313d93d0e10588f69937326c5024f3b8b16162444a47f18c5a1fc265fc08d1e7e27d23fac08d0fe9326e4ee8425011a27d4048808b1e7632fc7a18a090ec227b44fe86310f5624dc641892b0992326a7a1c08d08ce1e7c3b687db1cb932fe04689f50e2a27f43b08cbe9e773cec7a0ccb914113cfe3d5863113d932e64f6808d19713cf611a82569e7702344fa86e90efe0eac4e885c313d93ce617283129e6f00540a14f35872e1dfa167c2cb059d370e1a98dc3069d2f363b38bcc9e67118c0e983de9e632e0c231451f8b121d72057c58b0a3d023605787d30f9202345044f2f8e262102796c42516953cae28b85ee966f1c2459b4c5b9742316a794cb9f16621e9c3a38b4a9e4f12bc26f4cad88161e6a64fc7c90f2d093639e8ee881030d64126835280ab27b464f89f5015e015450487c90102283264fc05519752e2e0a083dc8fbf1d643a8838d06a50236506808113d9015650289f900aa1a3465640558eae014402a89e90b3e12a44fc8a050b4202e425b8e5d0122022c037806d00e227f436787df0d2a225406480cd13a23a843e38a0d011a2e2c3ea893713ca23b44388c8306e6330449581e7193d1f7e3ef89f8993f132464f405580aa281266fc4a9098d2e2e5c58c6d0f4628043c48f2713c1023604689ec80ab27e42c78e5d00a21d5c037806d00e201543838a010faa1f4c3e3868d0d2a1a4c4f289f5141a27f444a84c71716337c49584b5127221044f08f270c5218b428f8dda9e4f1a5434988950eb21d5c037806d00e21e8c3d58787082e376c0a08c590be93c960a085f49e47322c3d24f21911621ec5a54f1f8af236e44ab48a39a6e08b2047c0b11145020604089fd0b8227d405789f900a2023c36d8a0485ef1f9c17b4c41823a046c05280fa8d931d4436449d98ed21d72046c091011a18a4318867313e902062e089f513f20204057408f8f3e01c4036808d012219cc32d8c410b7a17144f489d10b061f5c04789d91e3b034c2d0408f93ca1e7c038806d011a0244339865b0b06247c5ff8bfd011e022c1ba8b330b3e02e406484b70982225466081df03ce27543738f17843a096a660c6a10e960c52620c08f011a022c037806d00e21dbc1ad85bd0b8a27a44e8811d0236034c0648ea101f60dd41bc89e513aa1b9c620408181023c5c66040818eda1b44040498b89ee128c27c4081923a2e7c49284b5123e2ff43eb89e50cfa0244046808b00a219cc50286290e2a304c49587ab0992337c21284b709ee1a840e0891d173e249425a86a313160244046808100a219cc50286eb0c521c54609892b046e1eac00e84cf084e3c6e0358f19909e084a78bc6d1011a022c037806d00e21dbc1ad85c113ea02bc2e289d10fae04744f280d306ea3a8278ac40105f60f5a75fc7651d7d3c4e5318a8f18ea2a22150c35505420d4a75dc01701b1251e20c82ed128e3aec1dd43ff87fa0ffc02f4f118f8a3c3e3a886fe9e1b09e41eb82c30dfd2eae3728baa9e170e841d180449e1320dc49d4e318b161624489457f8afe38c2783c2fb1d4d3c063c98ca91dff100c3ca4e8391da21c474186a09dfb08843614efb89b21b1a77cc44b0f853bd64ee8011001e004c4894ee78ed21b0c36084d9045200f275cc5831d72310a468c9d10022004c00788d09dcb0b941ae83389dbb1d6c3a9835106aa064407a4ed98e22296a762cac114fe365c5494d6d8f8635b41ac4e4f9b6e0ce419d820b01c6288a708ca2d14b2292452e8a4d1bba292a6dbcabd1b6e29fa6ffc78f11152de619480ab17e10b3e1678b48801300245bc4db38012384263fc00918fd342e0048dfe979700245e54d098012393a683c0091d8901d6004807480e700240394039801200e203bc00900ed00ee004803a807b002401e49a9801226a267ec0091a1132a60048d0697e3002467e4bb380122fc25a2c009176526c60048b4480bf002402f491182d6057c1ed431b8f0e18e43d140038006186c76c89190012000c31280730c362254311831b0372244403b856d0c2200e401e80371952045477d431b80121f546d940038f261e6c4d88d0b0f8e1f4c00489050eb601cc01c88950b42167c0b3831b098a017c0dc88d901ae100c6b480031165342e3cd87931362245400d8d0b121d3b6e29685189daf0a4c7724d0b80121d543ad8759007600f42d0831b1dae23645ff8375123e2c6c685876e9daf0f8417180b9063623641ba83129ae300246b849b18012102c23e848307f626c276ac15d02853b465bf87d50fae3b62654c1691952189a6f2c29104f924b6004892c9a171b3436388cc93070b6c12b496f82be05124b3c36305ca342c3b749538d1a1da4365494b8d1a1d94365492d8e1e1c544d488cc85470c9c19583a103f1009e004892c803b190421487aa801b082415186a88017078c1748314801300340058009004e3b440138efd12de252c00e87630fa61df24a5c027003a00340058009072e23442df8918804f))))) (q (q (q (ReplayFast.packedGroup 6 0x13a47de8a5f0f8e1cec5308cdd1082268449a886b1a293ef63b689b489d31f4c2748a5e9f77051402f818d1f73100c13783d689d3186c05a859f0b42130426280d10d92295c46c8b2d149635fc0a48f5b02861e4c03d81830bde1f243eb867319d629845268a5d09d21a5413886db02361bfc1ad870f0ede2e8442040b5816a3ede06485a09e173c2c51e86d915c13c2e36886df147d01460288f0a9e030144780400980a200226d9c0511b6531fe0288c7e9a1701446854bcb80a22f2a008c0510021003e028800e802701440094cfd80a233f2654c05119512ece0288bb2804f01440134b4580a22d124d8c05113610116028804496d701445b5405f80a2017a7dac3dd07ae25be0c6896e83d307a47d9c28d06213ec60288caf001e004c008803d0d893ebe02886130c1e017a7d6c75b0b0a161c19481f300713eae1ba8b1a9f530b9c1ba8ef39de62c6a7d3c29903f93a4602880131d213e963e08ee106b13e8e2de8ac49f432bec2128a9e9f3f29b41058ad687ff01441ff458d96521c542188d790a8a10bc17687891b3a10dc2c64f9d8dc613ba79dc051080a100c1e3805f1362143c2f94e9380a2004c7494d4780a21da41aa86c71e761b0a446c1951a8d0a2e1af820b0da619f40f386a111d223c44798b3110b22ed403786ab06720cf4006824106220c542a1817b051611a40aa880f111931de3aa87590d8e31dc7cdc2c10459187602886190c3a017a7ccc305002a2e0c1c580a513293e5e3d58c8b00dd022e38a808b18253e4e21287aa99df01447c987931f1a1e54208840119fa32a46d18a7d150633bc5474f958e061bf415e827c99df171c2dd85c9151a33bc3fc8a1491670144008800f002622ca7c7c6fd1f1e1c02664c41906d233227c9c0510f263e343c78795082232a45638cfd1f2336c45534f8f8d2a0aec13e4f8d80a2185463f87949f1701443ea8bb29f130e9c37487d50f05355e3b08d56992f1d7c64b4f878aa212ac28c4f8580a2143c02f860d026a17c27c1c01701e93e0639887c49eb7062c7ad4f7f82c206d27bec13907b93dee13986fe9ef319fc7794f778e0e295a7bac04309e13dce3838a5a9ee3098c14d4f6f885e0bb41a04f6d81de01ca7b5c19d09fd3da610e825c9ecf222c49a87ac9ecb1c7c0294f6394960bb4524451b8a5e146a629c35d18a53d8654281e714613d7e1ae8371145d3d762fb85ef02be050a7adc0ad02853d66028800f1a153ad675a8aac9eaf19f47ab4eb59d6a2b5a76cca5d1db229627abc6a70da61b3c5214f55858e09627a9c5490a5615b27a8c1991ad13d3e10f8350837706e40dd8161008604627a6c2bb0dfd3d2e22b8f469e931cac3df4f478e5a1f027a2c2c30e6d2d665ac8b4a9e83137c79fc4f509ee14c42634f3b83222daa796c04304c13bc6021825e9dc30b046574ed78b92286a657c051195d3ad62e48a228fc71e3c3f14e9d8dae3bc205fc237017d39863cf8e608e6b0d9c79646c980a2056c02f46c58d921b12399c73300fa1cd23f1c5730fc502fe3cf80be9ce300d474e4e61861a02fa6fac7851be936063c48d809c5b25d47164da1876a3682689c7891a252bfe3c48afe9c2f0dc470b43b78f1e0eda6c3c55b1b0d318e3428c629b1b1a446c64d798f1235e268ac7891a29335634a8cd492971c944a54e5d871a3b82723c3011cc131463af8c509c730ae47384de583b23b5a6a9c1cd1bc934263468e3899eb13d42a584f899b70144008800f0026233266cc0510022003c009891491df23bc65d4cbf815a3ad265ece4715e932ee028800f002600444d44cb9948a088c5774c0780a2301a657c0111a1132ae1688bff113225023ccc3fb0f31329e3a187a293f310bc6ce405180a227e263dc2f9064e0d441f0841708dd31be1ae8ca698bf18c46364bb98ece0c04228835081af005406b4b8981820d841894a0d81a60e7c1944a098eca1d72502c4251dc928060ea822c93fb08045dc497b92f623f202ac75f0f9e375a028c0510f263d0402a87c7141927d62558cbc93db07340fc43f399ea0fca4f4cb8909e12796069832a93c3086c1a849d5802a036a4e8c41918bd22561cf80d31aa1215637484f88feb0b9419e43c9910e1752089c4471869015602a8f4081230b946a9408d802e035a045cc8b0f55015602a89e50faa397202ac3c900aa3d043b1808d13ea27b42e189d1072e336c66c4055811a27d44f68cbb079201540458c6f13aa1b74502408b80aa27f43678a0480ab01547a0406f8cfa1aa202ac08d13ea01bc20f89e1082e0154655406d83fe077202ac3c906021d8c02a875d0ec60c0403685830b0e161463d889507be074c089406f811a27d403789fd0cfa32e450489ed0c621eac49b893d11da320c3fb86a7099202344f689fd0cfa27d4048808b0fea27a4502885509e21ba425b89d50d420b440f38dc5195d01c617c8e3e80df0f2403789d518de3d02037ccbf126e248466b8a09127a1fdc028806f00da01c450089e10f360f842008ea106e2386c5024cd786fe383a500c3c90f3e08dc5008c9b8ed20e2c66d4a01811a03924eec709101e054c59a405386ca109433e86d304161aa447e84b5110624e40298ccc879328141e489dd084a02344fa8a01112e2e7c79f4a0199362754168805113ba0d942128ee88793277464d89d506ca0f2449e87f700a2) (ReplayFast.packedGroup 6 0x30ce6198aba85bb0a5416e4fd38c3a16827e7c45706a13e163248f8491bb23743314fcb84461da41aa4fc98b7a2aea204c409080e017a762cec50be13f1e2c18c431d8b17bc09c850f00bd39de3ab86fc9cdb11bc60183109c870e5c1ca80449a8b100c6a24c9f8c36327a712c6e91bdf0e543bf436f86de285c1b48a1286df0e041b78a649b5f19e473686709b571e343c58a80977f1e543c9883f8c4631fa1fac583156e1e3c06f8ac30b0e161448c875b0ea61d5c3cf83f5082e107c2178a9314d220fc1c883511b3e08040e9821b0452089451b8abd177e338455f8d958dfe1c0c2aa873a99c31c7c6708c56977f1b4c55d458d95821c5455e43f58b1a0fd4549879f0b062adc3c783b501be2b0c3a9856f0efe1df43e98d9f0f4e24dc49e87f7177e29441738ec5146e1b9455d8d9515792efe06f8ac30ea61df456085870b0a24642c18ab70eb61d5c5df8a1b1d5a034c63f87910652169c0e6852d15761c0c4b54bbf8ea61df43e98ab915821d6c07e8bbf14d23b7410d8a371adb0b446e24bbf86ce2efc6868a3707c231ee0f983248b1b0fd454980df1586160c55b858d14a20e8c1c583a1143629a451b8bbf157230d63e98b8c977f1fc449e87f71cee37122c6c3f51526160c06f8ac30b1a0f8c1ad879f156e1e3c3e98ac11572367c3d3893d0fee37bc6868a370756286a41cc9910cfa2f522c6c35b07ea2a4c3cf8583156e1e3c06f8ac3158216345348395146e2e346f78d9f1c49163656080df15861d4c3bc83f515260f8c3cf85831cc20eac3728a1b171a2af407f8d9f0e2a1ea21fac0df15860c7e3ea8bca84ef09dc00840df8eb60c7c06f8a9307ea102c7e343f581be2a4c18f8ac11576161c2c289190eb61d4c3ab8a5107ea0de41b18a3714d2086c0ee8707157e2f2c1388d05086333f43cd43f587ea29fc06f8a931576160c55b85870b0a24643ad87530ade10c456285758f962f2a218ca5105ce2b0436d878f037e27ac4d5876f017e398448f891d11162e7c598867d0b1a2af4534821d004e30d455c8417177d037e18f8abb15821b6c2c18ab707ea29fc3c785870b0a24643ad875718f62b1406f8a5105ce0dd41f18fcb0aea098c0ee40df87ea29fc63d8ac5083e0c7c55d8ac10db6160c55b878f0b0e161448c81bf13d626ac4b2856f1b561dbc48f891d12522e7c59887f715fe21045df843117da17fc31e8715101e2c8c30d8abd107235b453482ed0b1a0cec44582d111b611d40a980df034935b62c3858512321d6c1148d6d06560ca41f0838708de0b4451b4d6d8b0e034c76e83210f3531ee18f8abb1582160c55b83f514fe1e3c2c3858518f629446b68dab8eb63f3a6b6c5850b0e0fd453f8583156e1e3c55d8ac1063e31ec52886db12321d6c3b7891f123a24a44358b310fee35b46d583e1082233f46d7832917ae2ae4721841914d2086c1c48a371c26286a721c20108de36741688a69043628da6d7c5850b0e0fd453f8583156e1e3c55d8ac118f629442088cfd0eda034c5eb89b89b570fd4560831f0b0a161c53f8583156e1e3c55d8c7b1f9229426b6ca7f0eb635b41f08fc69adb161c2c289190eae1d6c0ee82630b062adc3c787531ada0eec23782ed05a229a451b83870652034c76e4d6d882e10645348351070e0e2451b8a1b1ada0b443e48941157131ee36d89190ea615bc3ab82e706ea0f8c6d78dfb0ede28dc48f888b0cfa19fc55e8dab10df1b9c361431f95762b0436d83f514fe077c18f8a5118f62a4c1ba886f188d31ee18f83f514fe161c2c2891918f633f430d840d03e21e543e580e498f70c7c56083f514fe31ec3cd8a5103be2aec36d83e11c8531ee18f8a510b0e161448c81cb0eb61d4c1bc8363146e29a461a879b08fa1e4a18fc5870b0a24640fa8cfd063e32b4549431f8b0e161448c81f3146e07d467e81cb15762b041fa8a7f0ea60dfc58b89290fee1e6c16883e1063e0c8c3328c7b14d136be1738dfb0ede28dc48f821d1b5d3f463ad81f508220caa7e7c35b07020ca40698a1a9de71a147794fcd8e621f022bac41f0ae93f2e1ba8201083e39843b7821b123a29a45988ee49f931d6c7e3c32b0b361e6a1fcc3dd031a05121fac3f515750fde1fc83f700bd3f0e3cd8fc1880a1ede201805e87eb0fd448e8b9f0b0e161448c8583156e1d6c7e087b7158a1e1c5608fc30e0e2afc7e3870f0f4a105c1ef815d028a01ec03c818b0e76117c534842507f62a4a7e1cac10b062adc56287870eb61d5c1eb84170f4a1c3c3898fc29f8f1d5c37f4fc58f2a307e2018cfc8f6f3f041fa8925096a161c2c289190b061d6c3a9875715821b6c3838abf0dfe3354387872d0e5636ac60f801100de1edc10083d707be3c540ee83e1031629440ef835912ce29a27e1c6ff157d3f062c38585123209ec7dfcabf18671c1c56043f587ea2aec58b8ac0934333f461444e98ea61d5c39787c50aae1b2a1fac4e914d20d8c1fa8a5089d30d6c2c3858512321d6c3a984e914a20de41ba8a371526086c21d835089d30d6c2c3858512321d6c3a984e906aa0d4476e843b01a62a4c7d6837f146d13a61ad81cb043630cc51b837f15250fd61ad836906de2a4c50d83f51e0d02d62cf84c50b421b2405a84c111b2034407e811f149605240a18d7f0f2601ec03c85ef19d61a54138879b0dfe0f84206870f149a)) (q (ReplayFast.packedGroup 6 0xb9c14250c3988a41dc85f90c3212217bc6c3855b19be01747c750c3988a26b400985f5098e1d5c860c05d1f2942fe1618d9b1f1d42f608c8ed6a14f02bc85385ee9e4b162c7924ec9921e3b2448b4ca185fe3282789ca871e2628c285dcb010c8a004c0078fdf217316f448b50b78e7232ea73fce7f14c142d65438715151542ce5468afd1cc2297a6dbca691b6e28da858cadb15ae2b64536907b147542be6d3876ea15b2a3452f82e7077942ae53f85c5142942a617383e3077940ae55a8ac50b7a2bf25d9c07d08b52c46588902b1765429e67584a500ed429617c83289ec33d8452550a394f20d8c53050a1872a1df284cc0ad01e940f682685a0a05b0e7c1934bb39622405c0c6904d1d112c460368c45176640b43c987b916221f4c81e4b1197663114588806d21320fec3cd5099a05a1e4c3dc90770fb6191484c503da142162481e50a1988a427e84f858b1ae1427e2fa81411ae10996372876104c94276007801aa1371d8c180875ca133004c0078ff29d973b2c463507b84162d0a588cbb3188a01b4822903c96132c2453b835d15412c265848b109d7b1dc43ae4bb3988a41dc0368bb320f6118475e9084a12f0be44a1509581ca424e5448a850e0e2a2a83dcc4520ee424c4d6907aa127193c2f790918b12162c03b49ad8026003c4d684c6976742448498bb288f711ec33c509388fa1e6a848cc4500da41142fa85ef20f201e41ab90850dc61d8c0598ed59daa1e6a847d08f0f121e14544508f951e1e3457b507382ba1e6a826c0a7209941162c4858b00e940be7e48aaa80db40bc0369089002241cc822806d205740ac80b5045a05e01b48449045002142260ca818d1885421e1688a98a08b4114839c69520e9411603c806d0b06005483990168c6f09d40ee425388a61154008406d8c6e0c1c8178019096e131c622805b00ba3354275902d032a00446038275210e094c3748c29211201b2129c19500221134229843d04ea301c3148cd5060e005420b86cd1852036c84481dd03be07fc12980fb023240dc7f490452116423656185bf1451422e1b7876ea08b413c48f891d17fa2e7c35090450f5542263ab903ca10f1b8c842d037206a16f457c88e115cd420e51e8ae115c629bc4ad8c75991631d283fd05315d941f65578a6715222aac5588aad146a1c4c0294b93946e335c54946378032005431b8757098e311402d8b930bdd416e3d387a520aa1c5482d507585863d3231bd02f09c200642638c4520ee016c83a805d002a00440a182c30be641f42fa87531b1a196483f86e903fe18dc1ab90818fa6301283fc79b0f261f5c37581f31a053e8e7d18ab4a0fb00540a1907b8be641e63dc8792a0eb41d483bc195031a17ca83ac0150022301c0a182bb0bea1d6c0ee50738b4241360ad8142a05f4134817807b002a3ae40a1815b1d1141c651f8a871536365c52c506f864a0cac1c48f7ea0db046408d816101b541ae56b8a87153629644608a22a0d32a2c54f8a5d15b60b4c5135067956215c45604f9f9f3e28ea670caaf19c22ab2832cb450f35418e204838506494136817807d00f6006400a84c7188a016c0a1906108ca118403f902f00f6311400a8019098e016c0a1904ca0c3193c2f9504da09a17ca82fc39b1d4d4116571871f15c140be822902e98f70e8463d505d87420c92145c2e505153e5e1058f96a07f40fc55d505b95ae18c455e505595f62b043188adaa0a31a445b6504b823a3b5a818cafb15da3384579502fa05e40c41838019082e1b342638c4500ba14c466a84e10dc61ba4399904b0c5240f43ab8c290f3607fc1e281dd04024064828905520b32b8c57090578f0a338282ac08b20a71c1c575505195da2bcc572871f1f2d413e6768ae30d0a2b82826c6451601412e66a87330ab94126561863115b9411e16d829aa08b40ac75c4b05960a2b9a817d031205e410e32290418f361e4c1fd87daa07f18c456a503da05617d281dc32506560e7c06c503996822b5281bcaab155e1c1c55850359f7e2aea819ca250e0e2882818c64f205d3b5e76b90311432170c55450318b7616fc50f4ed795723b5c552502fa05a141c7e1502d8be640ae1e3879a8d771aec0ee4c098eca30227bbca5d1eee296a814c40500bd24b649687150e263424466502786b60d8c1aa8ef4964f2c9c19c50258a1e1bf27bec3ff1ef9408e0c8818b07bd40860c580ad01f5407e0f3837104894076368806f173a1dba795c5c715bd10b62c48f2a885710ac2168b229fd700447f5501b85b2110c249410185f6040280ccae9188a1bf47138af6a02f160c75c8ceb0be93da60f98f68a02b09c438150138e4a1f12808c7590651403e0fb832ca01b1c1c53a4f6b9ed611d26f3c1251bcd402e1bf8e1aa01329cc3838a6ea00f03c41d95005860a0c0c00145238a4628ea801c30300e540061f784769fff12a42cf4ffd88ae11640094ffb843e0d3a58cc6e709b22c627fcc6670b3d3fde3258eea9feb03cc1a74ff3918e3fc676588e49fdf10ec1ec4fed968a1e727f4cfe915f53fae007801312093fa657b870715d13f9e2228c0705f20e142218f5906a93f9639487271eb13f8e17c83871a2d3f86007803c82c7058c0da4fdf8026003c00889189fbb0be41c38fca9fb705a406c42df84be097414a82de9fb31cac3e24fd797e203647eac05903f1) (q (ReplayFast.packedGroup 6 0x4f665d8d8d1351020687e808100f6068c675850f0f362d142738793027a1f6c3248e8d0be104f687e80810346311459980b90f2601ec675850f0f360f842758b4518fe13840b6806d0d9a194489085f10d921bac0c1818b027a3b1c38786f50f5e01cc05a811b0eba06fc1ad839305c60a144c08a07151a2b9c5778ac314ee2a8433e831310e621b425a8b310d521a9c62982110cd7039c7384285850a1dba040d0fd00da1b3435987b1219a19ac3cd8daf004e0f8431486450d1602e488681670a1e017c63f84eb052e0a6414989ad0dd642ac88a86ff220a1d443ac80811ec624545468afd14be3684584885c922b3d8c48a8fb706de37ec86490c51b0642d2855c70f1dc2095c1ad90cb1bf743143b787f3123e1d1c3c48bff218d26b687e866b0f361acc3d88daf0d1644342878c7f0c8a0f84373910f001e00444598ea11d223a4c6fd88c68cd71acc3d890cd21fa01b436684c7188a447c02d805d09d617bc2fa910d0dd62e140a18f5b0c52191400a8f950ea21e4c0138d0b0cd6045484689ad123a422a4d6cb9f2156368476447b18d6643f403689ad0dd62c043cd84c516661e4c6d783e120ca31fc05c904d02ce1f6c20a8eb90f621ed414991150dfe1d6488280811ec6441c88c890ea20f446448ac9cd122a233448988d91f560da41425105814a00e2876c419152126b635990fd00da356488f8daf09c2448432c46b3a1fa01b487691070c8e191467585f5221a441426389ad0d66016c02e86eb227a050a89fc571206944f67ad87930f3602cc3eb876b082a0e1c7fd46b3898e016c02e84eb0dce2e140a18f5b002a1e4c3cd86b30fae19ac20a81150762265289dcd23155544e6537900da01a29ca84cc649213144de2c18b00a26b050c13b855b0be544c68988a510b8a2842899c6fd057a1c0a887c68d0e52445437f826d221e1682898c36306f6284a866d0cd0c8e17bc2f884e7188a19cc0c18daea23344642d0512fa25a1c5453a8d79151544b65438d7914e144ae0f8825684fb1c0403e827c9b371cb46cd512983e20772893c11502320e940dc51258bde14542d08daf0d92448e03c873a83b304f403941d585b607640f881d50536120c12b5003860a400a890d12120271d9480951218d1a356475f86510f6a252c3b286ff057232ea88fc68d1ab22fd42638c4500ba1c0c0d182771f2942662f986730306050a685cd0b043e0d441ac8393213144760fb8324a0ef41dc80b91030b41446e2aa8ceaa23303244dc511794f6109453151158d2a09dc37f50158d2a4052889d10d0b4144460298ef4a00f0d641a890070071443e02f827d019601d2886c5ef220617d2364c5f11b5e1b2405383e900e53d8e6788f62a2172afc56c90eb181944262178a66a20f43f487690fd220a2c02686ce011a19441680b8b332207063c8265101814e2cca359c7690eba1acc1ac50ff99161eb2685c00f1a1632bc1ac50f58b922aca876c5ef20ee311272fce5f150943ae544841f153943363038bf4a0ef17bc6d7807b19d51eee20c8a9882bf057c38a871315d5057e576871f15e501b60af90eb20ee16243dd84a9094a433403686e90b1243d487689b0a1ef19142ae50eda136359c20184630f2a43ec8768ebca1eb162487b875f21e943f629a8611098d43b617d90eca1f70aec15a829aa1f32abc2e58a24a19b01b430890cca0ef12a425285890e0641d458f83d30bee065483b50cda19a01b287bc4530c9e004a87ac5f707a21d72879ca6f06c6295a878c30113b143be13987028f7706543dd4e6f9cde2aea876c30703f543ae036861121d511ee17d847aa1d72fd403650e9a0ea09cc873c6ff0e06145439d50e580ee1cea871c1911eb13bfe77f89b0a1c3178437e855b0e75437e192832d05fe0362411c589002e145c411460d8c1a017a83cc07520f1437619583250712036286dc16902d60caa232c07b08c943661c390a4a1af29fc0718a14a1ab0b0c3df447f88fe120433b506385f2418a869ca7d156a398452750d18b9616f450d50cd8c162c02846d08d156542fe1c490a4a0ef156c009415f82be01b483b85e1217e0654308853517ea337c6c38012a0ef01b430890769ffb1024193446580fa11923ddc07b031a33ac2fb415f80da18440368535188a2fd466f80170b12057c30585f7032a1eec842865900fa118403f84648f77162400c80170f721eec3278ffd0f2a430e63f8106a17741fc5705077988a2fd42c48017104717dc0afc15f031a050a23dc3ff065501b623d806d0b061e6c2018405078e208c02f4ec9958a17145154b1186d21dba036c47b162201b462290771e4a42ec86190cd0f7a156c00980771d92433e371873aa19b1bf4380875707a617d2861c2c3163e01d285dc5ef0be61d5c1e98702a0f3003c85d8e90a07b0634039858b0be111ee588806d2186422423d879b0f2636bc23e87b908c136be2c1903d0be111ee0368b11218642242c1807d05860aec15a9075217e2c7c3a887590d1a143c03a84e71f6e168482680cd0196310c02f862920f2196486686e903f60a6c23d87d31b5d11ee3ec847aa19b160c2d080a5019a02e415f84170d9a1e6c83283e106ae0d541ad90c921972a3457e8aa114be2bfc173885d90ba24da864d0c50ede247c48e8bff173e1e9c3a38789218f0c4c52550c5951e2bc457d8a611636) (ReplayFast.packedGroup 6 0x389c574428b91d61e6c10c808100da17b420284030f26017c3e387d30a5a427a10cc2190516092c040806d0d7617b43cd8d0b18b23c942fa807500ee0f34380873b0f6a1e4a685ca090a5a3f022f6ccd50bda233262cc7590bda31625c2c3071a5528262fa88d9879a1c0a466c30720211aee47582198f3601b4040828b119a2e141258a091c7a068c2fa87330dd60c1c1e688d90ea2410432280110ed6086435d8f1291b30204125806d1b020a2c4668b85141238f42fa81390346100c02f84c5079a13ac39986eb060e410400a86450022342c10c9021058a095446c4baf82be1e8a5c2c081049636dc09c813f119a0c1c0368a090c9e191c008827507ae100c589cb1300bd28261838fb9120b17bc2f8852d0272017a472ca73084a2a7246cd06d17212336145824b0102360403686cd214e18a471e8f25121e236446688e514122ebc482871f17092ebe487864713792e163c287f2941300e401d835b06c60d3c48946b5965a017a145c08100da0a2c6ac8ecd0d6a0c1c13d80110f5f04fc1ef46b585161ebc346824b0102360403686cd11d618a435a86e714111ad634687550d6a1e6c6a286fd080a14b402f4a09896e217448788d90036241445b88c7125a079c1bc876f0fe6247c3a18bae91d7092c0408b2d1d892176184875c8f5f01b4270912089d31a845ae88ea85170204036828b202e05042748ff28c6f155c2ad86ca89d30c1c80b8139098a3ee402f428b849602046c084c7188a138402e86e71e4a068c2f781ff05163fcc82183070d2218dc113801085171d9432784e90eb20a2a274cff30d2218dc35c813c89cf1d5418390b68517282418387ae8497160c2638d81049613ac02d8c450b1602046b387930eee1f4c145908d20da3b5a145c0db0372412a125c0810f361e4c2748583188a162c3ab824b0dfa1c0c14587b510b9092e27486eb0102160c2708c4509ce162c6c0806d1fe6363482087331aee43dc80180111236093c12582c48d77093c16244e98b06131c02e84e1188a139c2c5875b0ea602046c0806d0d9a1b9c0ff879b07c20fec27490411aee1aec6ac8cd51d9a3a4c48788d90076231c80381e712ce38c235dcd770b161d4c3ab90b7170a191435d44e98b06131c02e8d810dce07fc2708c450b160204036912109d23fca85dc70711c942de03a807700e642da841cfa114e9349654d842514e11aee692875b0eae17cc2ae83cd0d7534963ad87570d72156c0ee885d879a17ca274c75b0ea61d5c692885d1a6e13a431b485d8eb61d4c3ab885d07be07742f586b90f89400e3ad87572005404613d83de9b03020403682fb2022360429a859d1f5e0ffc697847aa0ef29bc54c842521053b2e7658d08a0c32a6480cc707153940465fa8d80a007004410c86369a4b04fc3288d249e27004411286369cef2af451b8a93157e3d945344d81985202026bbc13f0c9217ca6bac5bd157921761e682751a4a418442e46378c6e00425c2c753027a1ec485b485d8ca20042145ccd500ee041637e91330e75020625b8081227a43f43c9879b0ee21ddc3e987d507c2041468184c70b062ccc83b86e90dc644340b391250aa6017c42e8e1101ca267c4ef8a8514622a1c1458a6290bb35dc32c83e92006064c1504105a1fa1e6c63f852d222643f4040879b082631fc2968b8508220f843c987d50fa61ddc3b8913d00da1b3437486e3020a217475e910d223e404242ec6e30dd2452c36687570ade433c847904f19c242ec42e8d81126e320c40a8f1305da4032670ce5f2105217682a8d75150628ec54b8ddd14d904165c28bdb1c7e3d6c10085f30bea18a46bb87571cee423c82790312032057c6708105126e320c354885d1aff16ec55e4d75a0aa18c4422427d80fa35d2059c5ef0bea068c6bb8d7f0cb2005413e80b2a29f1c54029513584560d42867c6e3226632cc37e8f950e06162c867807b2269453653a8a2f1b2e29928a5ca8f15e22bec5238aa31bba29e28a4cc8f0681451e5168c95149145162c1910d202e33ac826c07b2099450e54e8a7315d637745204cb3a266253c6595141a11a03d2889c583222544f604087c7169a2fd43c9513795c228fc54d899114b1429617c838b214a1d7488fc1d11329446e54d841914e144661958325074603625c2c75b0bea068c5c24ee38ebe1f3477150eda1da29f267cc20b19f1443e0798f58a00b1da4802875ca20f1e2457f8e7b0f4543b62de8a7ea10b038c6fb410b86a2042c1ac4d819b02421454450d182be1fca866ce1d1525432e5458e6114b943260568038a18f0ae414d4e659cca2a3a862ca87083e2a6a846c193211942ae2128a7aa133412457e508d831617ca734ce691569421e89787a2a10b31b4545494f8a2a253a83cca6106ea2a8a73dce7b153d41be17c838706493a3617c906e9bf70d8c1424daf951a29145778daf15f136de2f885f50c9e33aa6d7caa11bba29da6c6cbd7226d34963e2911b0be52e4684690d11a4925465c889509a9705746a549ad94fe29a454984191b6d24563ad8753044a0d6242ecad916862b5a3d8c75b1b1e41123d7c64f20f11bd654f841914e91ace8768a66810343f4040858b0b06139c62284c700b61acc84c8b008d93421c51e46b38102160c263805d00b631142c5875721fa1acc37e8703226a3e52359c0810b064212345c2ed14ed)))) (q (q (ReplayFast.packedGroup 6 0x1f6c0e2d15501431c5433e8a5f138e26045468789083e0b9c4208937126a21c4641881510d6304c495849d215a0eec05081c5054a1fa44278863042609a463751559f8218543c94ded8c161c5433e821922ea131c7e08ab3151a1e241738841126e36a640a85711585339e6f687db0f291be637c915498370a6414b8256902318c47c946f99b5245f41f08ce70dd6010c28386cd0ba208648ba8fc1098e204438a86f9082a06bc0b3811d022a0d6c1c980dd0ede24745cf8b311a2629ec525918114c520464fd89bb1536296455690c5150e0dd43c482e70ede0a1448f891d01862ffc4358b9f10821e9c5f688108df345fc38a867d052e0a6448f8925123a2ff448684b5173e2cc460d8479182624ac10082570726344c53d8a4b14fe298c89284cd084a1be48b74da9a2fa339c28386cd153e29741ba876f123e2474490886b173e01b46d490de9d53143c7e04da9953e0f848ba8fc115161e24754841f05ce441c1de87570c5236a28c0c42522dd45fe8bf8fab219945fe52785bd14a127a6366867d0e2a01b44f4517d99ce1e6a8bdca9b06ea29626cac2b105ae3652754c789083e0f8c1738ea8a1bf1f6c3c945078dd6141c20590df0816010c3cd8399081618544d881f705b6457c831832505fa431e8638234a1bf1e6c1cc840b0c2226c430b81f721bd141e28391558fb633143c94507a2aa1bac5c88ded00da31fc2b580430c1613c429b85070a16137a8bbc60b043245dc3cd5179873e033c0d78d50a2ef182c63f91758ad6430a38fc7850e3e1fca8b9c56d09e145b67c6879291ab45b45584605809e23543024f1b8f4a222c15481c71e3545c648d8256a2df0d8c626516d8b96289a8b5c27b03b945a62e38aaaa2cf1a540ee4f7d8b8e2b6a304c6090ad619c20e8c1f903a207347be5165860e0f7215dc2bb07b1458e13583d6a2c3222c43d83389caf004c72b4e3797fa2ffc71b888aa2bf0e640fb8256a2bb100c13990ef0eb20f728adc3e306ea11ba8acca7f05ce29428abca8305ce29524f0c30313c1455603684c6a2a70ff40fb82fb064945460168212a29707c4138829a892b0e940d98494a283143c66a4f7d9efa143c3814f7d85f63df402f4ce98b0633a289ec6951b11449639084cf0d4d4486227844d11e53f1e7d78fc6a23f010412445cd8b9a273a867c085010e11d2749c00f1d2540a68678d45205143de63f879aa1cf279c2de89eaa19f0f641eb8139219d39663c48e58a1c3279c2e389f2a1bb0824391806ea19f09cc02f50c38a1e14da4f6c29113d91c7e38f87850ede407448f8925123a12d45cf8c6312b60ccc2a0842702fe01ac409884f115a084c86181c71115430e2a085b3093a134285ec06d162942c6061909f87de0c62846c5830c2208642cf504b915212f262bcaed18ae2bca821c37f0702283a808c0cd1da5401e53e88411521400e308806d1fdd3fce5458b2914e93fbe2c1859e9f9b03c401c4fb993d626ac40c4f138b7a29f277fc6870d4d2c562c18b149dab257c76a822521cd3b8e527836314cd131e2c184c69d53222449b83bb1d521e9274bc8311d2d3b560e9895e9d8b160c3038f1c9d231e9c3d190830e2a34926c6c3011fdd24164828afc8a230f4428885f69b033bfc3c94d77889e11340084b8b86122e2a670ccd504f6077428a86ff05821cea66fc5890be217bc09c850b00bd2d562c18faf0b3d23ce0078e908c1b182430648679d463eba16ac80f10ce0b52275c2991f5d131e303859e85031444009421980da1b8c6c640818b12004c09f85f680db02040368d8d16aa36347c580811b02086429a84c70b121ba462285f70c16185c4d88019002e337c03684b70d9a13ac7ad814300f601e408282e1050242540048c7f17b63af414d82e303be3384847904f0d4223a4479880d216235dc7344ce199c22ba2275c0811b02086429a84c70b1236343058f8b188a17dc30b89b109d6337c201813f21361e540dc90210eee046c76b4eb19b063992718c75b0bce3a8a713ca350416299a1ffc47b05f60a441ff45df95e2291c57b8aa314f22a3c83d850919f10fde1fb83da8103363410c85df0a6a01b4040875f1dc626c430887c70f2a100c89e8017003212a48618d3b9bd23b5a18ec707155502066c682190bc6177c29a806d1362185c3058611010209f400b8019095213ac37486e321c234ec1408f8b1d620b8484a800918fe1ddc75e829b063a412a6bbcce120fa16ec73b4d3b88063a8c5f183010f2a036c69d87772179020610c85e300da02046bb8ea3061235c247cc40311f1363610c860b1b1936de17c90dc9b1b2c046c0c4c121fa08626bbc30704de0f7a6acc397228101c63b180709a57156c39c46b595622b042df8a26843308642528589002e1ad42fa81a31da9342e54c8a9d0e0e2a7a587c7651f991eee3dd8a848d6b086425f86b4929f293c0f38a348f6f1e6c26187b68d6b086425285890bea04e435a43ff87fe0f5a1e5c7a7079631b4841490594ee109455045ed961e0da41b68a3287972a745ef8a72851716240d1894f2266004a125cadb158216ec5584219849602043cd82190806241210cc79b0516086412580811b0201b471e8f250bea068c09c83cb0f261f1c3b887770fa63af46b881d706a217b2475c78507991aee66887a28bdb100c02f80fb098a036c27590bc879b) (q (ReplayFast.packedGroup 6 0x2ae454982d3143508ee11d8b7d00da1ba4036823b189e01b411d87c70ebe1df41ad909d21a643d46718bc51ba627a48018f63082e1c3c3668615104615b43ca84df21fa0f842788e11007e2d8c5188f6120de29ea5b1ce11178a3d8c5b190712247300c89b4b6396c644246e38a34a21337741688a6f21f3079c7364b6395322994519867d0416079c1228b6319292f165218a8b15da2b9452e8a9f178a3be287ac23b00da1f1c69d5069a0d22ac2869cf8b00d94276036823b1dab1f1c7c68c4e9aff2a645428a5715d22aac56a8a21083e0b4a63ace0111bd08ee03686e9047601b47828c39a1a60394619ca7f0b762a0a11dc06d0dd201b4782823b0c132ab46bf8ad6847701b43668ed5186631d47c5823b0fa630e43048c7e98eb2bec62bc15f18e930ce76a806d2102315c18ed09d0e0e0c746ea8c32a13b2abc7d1cabf0b762b627ccca93152238fe2dd8a9698af01b47c582f90ec63b543668a8b15f62ac454f815f108224dc6418c5704022e0c7cc8e3f03222b0407a85bb0ff21f4c56d4ed580da45b47c587d31f463b5411dc23b151e37865428a3114c6453c53d423b8476360e56a8adf147629b48a78a9684771b346c1909d148e28f411d8a2f0f121c54420867d1bc14276861909d158a453c53450c395d240fc537878905da082c852c365192542767cb820b19f221fc25a8c131c153e5e2dd8a669b072a8c54c8a9314ca28cc73d8d830c623e5a76acf8b1da93e8e5458afb15ca1e2433e8ed51f4541be1688e6c925f24bc77250539eb2003c8364f3d857e08d2136c91b04da0ac479e504980f6448a80dcab5158a16fc51550038ebe374c3df89e91e893ff60af871115ed3fce008909c98eb2bcc5218a7518ea3fca07cc0f9016d3fbe01c8b829dab3b543ab8f749dab0be43b18ed5170638fc0c88feda0ea1182283c00f0a0d3e8e5218a7510322a7c43d8cf89efb16ec56d4f758ec63dc27b9c1cb007508ee11d8a369ee30e2c32b82f9214a1d74150869322093d2e8848a7c9e570d7c52f45e59362179480a4f1b9522293464c8a169e1f2bb477cca9f14ea33e45214ef395d62a745398cf91481068656c81a1144905660ac81b8998b104472f4bb3957a1c4456049e980f62eca3e2c76708ae1f1249fca87151628c453d82d1127d01b603689e916fb182c5eb49e9998a08644f4429f88de11c414f816f16f93b4e52b867d14b13b161738c4707c6456c0ef83bb058e3dc272fc1f720dd37b603d80790e6d33263e88bcc990b1f4477c493f946224fc5314c6387c60a125a1c2ed199127060c3819102350e661cc8ffc9033419c40c8a7492c70b6c245495b9eea2e42470c0431909219e53e8e271b3a299a40cc2ed1115178e4d88c288b8f03a473845078022004c46344c78bc6219a083c017003212cc083449d88ae1f02199ca3d153233e453742a9874a124a152c7671e950a2e1398f0e838b1a4c28b828a82ff1d5419340a181a23a22036c0a102fe2bf40368f2b19d22ad20bfc0a115fa08642638fa2816705c40d240a18dd6028457380b315aa05fc10c85c71fde2aaa0bfc61122d102ce5708ae50e2a26dc4fb82370d9a174432e80b3209e2b8c3c281c514420a9452b837b0ede1fcc48f8925123a12d45cf8c631686256c2a0817f055220642d98ded1de50a9630582a50816258a152ca9907021dbc48e8b9f12b630a472f41c58f0a197438a89b713ee08dc36685d1093a2a640e28a571f560dd448f8925123a1fcc25a8b9f18c62d0c4ad83330a8205fc2138f1b0b6620620e2cec5205d02ce366917714ae0714510837b0ede24745cf80b315321f5c305821922ea3fb2059cae115ca1c5405941c595ca2b848bb8a570e2a127454c8fab123a2e7c059c841150a182c10c91751f8502860598af911c2028410c81c5054a160c3088ed320824194287910c838b028437680b315f22bbc28386eb046e1f6c550879507c20712152c2a5016628a405090f515b923562b88ce68143182c0598aef15f2141c3758237043245d4376879b004e0f847e080a1154102ce15282190166270426388d50e0e43e26dfca230b8a2af2059c2191b7e3dcc02d805d0a1e45d48618567020a1d443ab904101653dce15282191b7e419486f84c7172137b61728f1a9bb31f5c7204dbf854a182c4e04d239ea615b42a786fc971709cc5c5440f8572074c11a42a5881e2bbc33e850714be0a94375849d04322b0c8248aef15f21c546628fef156615c48208a8d19cf1e2437c8dbe881f1bac1528219093a103c4f4cfef1601103e20789e90dd60a9424e8b410c22171c691440f8dd60a9424e8ce707f62d14206840f0c2a143c10c85370ace04143a887570165339e3cd86eb054a12746624cbd828201da4f4c6eb054a12747be900315611be63c48dd8893b0e94021860b0fae06cc5e386750c8a1924620901b1eb10a961528cbd054a413c28386eb046e1b3424e90530df21f6c67386cd0dd608dc28382a5209e127480c823702be1b3424e8f731f5624745cf88410f2618547e0871f8e0e2a2237cc6cd0dd608dc28382a5209e12748298ce70d9a1bac11b8507054a413c24e815f00861c1c54e8a5b1f56249448e84b5173e27a4420856b1f822a2224ec15f1406270c5768a9f14ba2bcc1ba871e854b141c37582370dda1be45778af914be2a8467383e11bda) (ReplayFast.packedGroup 6 0xfbc736500395621c5431886cf0cfa2a444f389610dd21c1c5579003126e3234641892b224a13345938a671bdf1d8c6f74b2785ca10941ae8b26a0073e4c3d58a67082e1d8c18083951a8a40a428f835313c226c42878f2500713e7e3b680570f8e3602703c6e9200537563d1870f2279147e349851e9b771d04384856480af015c58046858f120bb46dd42b384c20974159823480af3e2c02b46478cfa09f66ea8aaa80af18246e880570c52191c342914504fa34047cf8e0714a22b145498ac100e2107c100808b1575381e8a2805704fa34047be86291c0e01c410085bb15be2a5c20f808b15a93e7e3238685228a015c3148f9f158a2a4c53487891d2224dc6468cf9230628da7cfc6470d0a451402b86292316457c56f8a9714da28ec7cf878905da42928c6ca3320f629928c5c64700ae1a148a29182a2bf16ec34251458f8e45148b68a50a28b16ec8b68a549bb30c1407a468580ae191c5278ed5155609f46808ab115222ad420f862901161a1410080708d0b2a4455a841f156218a40458ed71b32389a323cdd90d0a2acc5778a8d2316457c5618aef0c8e2bf42b88629228a2be28c5c68516013fee1c98ffa8d0b3c1434251898fa61e4a8c3c77918a21e0a359ca9904ce2882342cdd90d6618246e88685061a03948c1cd991dad1a16328864f0ebe1a1433d8d410f8e460c55f91871fbd460e3e3875f0d0a19ec8c185bb15b2461e39690750f81461633e8dd4a30716ec72b46b38c123e2c35951818ec642827a3c4491e8d219e2dd8fde9047003c00991808d671acc6e8466b8422083c33546b39bb21acc186886701ca208c6ccc0430dd2366432c8193031235a276ecedd220d208e1868dcd23061c5441148679bb21acc32786511dae219c5608a930f8e3f7c55d918514d20a944b5518587c61f1c6ee8d3d146d219e71f88671f771f1c6f4486787c61d7c3e388671a7a3eec6ee91438b7628ea7ddc3e305ce3bd45378a2f1f76105c38387c10e5a450a8adc7f70499219e1868d3d17891ace314830d15222ac43598ab50f12107c883915b126e24f43fb88671b2e1d8c1cb8d1f14691ace76b87c70d65460600889169bbf0d74637831303c6377a359ca9105ce37a469e86b31f7628d28b4c3e305ce099c4c88a0ea2ab005c00c830a9bb345a46ec9154a2d3015c577915f22aa182c02b8aa1151a2b0c559857115de2be45eb8afd0df21c5449a88408ceb06ac33a515f8cfa2b9a20ec41d2151455602b8b00a28b1c546734fbb87c63eea7b9c7891ee5449e0219126a0b71e7c82d4149802a0522813cf59204d3c7e3c38f1e81830b9406044e78612139a83dc6d720f531a63b48c68a27f30ec6548792a2131c943af87cd0f7e1a3432587c1032a41d465d4b27867603a40738b269f770dc48844e098f1638221e5c79f079524be1ae892e82933eec0a45027995e409a05acf1d01693e963b38fa49c771e2471d42d5810e0b52273c75909cd02fe18680be841b1a2410650dd8da643721ffc05d07fd40f62ce914498ef065481e4c53803231da309c2e518a5028630980a0990b1934642513585b6457a7fec6a31ff943963b4913498f70bf463d4fb78b0e3eda634c69118d1044e3b381129f031d947c04eb1876a3ac284bc46722d12c261868b088f631d5c3d84385870a425a869c7631c493b6e2528edaa1870e94796465f8cbe11d2720c085010e11da106c719041a1aa26cac71900561aa2699c7171645235621387230f55015e78280571a6608ec46a916d1dae0e8c7a8877f13621e443a8875502fe0c94063829103ea2cec37f807521c92356699805704763b5c1368c3890471e241738823152e2a4c31888d484db0eac3bf87630ea2010c69e8f8b1ea218544d887911b2a452c691826d09f231143814057a30208ec7b280569c77107c4208e3b2151015e11d8e410fa6460489f83a300ae3d463bf87530bde3d4c86945df95e2177c36b8a4690cf32347b18a91149e299c4338c53189203747a8507d80ba43da73bcadb158239562e18a2680af39043e987d51a6608ec4d887911caa460473b8057212539de1d1915480af0e8c705824b02be413c8478d13126e320c02b8e77157a29c42b882ed102939de1d18e0b0496057c68989371906015c3bf8755064a07dc8618e770b762d8a02bcaad155641f460981f70086015a72ace410fa634cc84a913f0ec608ec6f74823883e210472a8822a3072a7c834c41f20d144fe72087d30faa34cc89f48679522293c7af8866a27f3fa46e8815f209e3d8c8478d13126e20540af8d13209e24d440c913f2275460672091758fa63b5a720ce410f2634cc11d8ed71f1a45d484a4c5795f6315c57650c39532430c51e517f8b86284284ed09d14f9208e4118a509a6708ec3af8b598f8e1de2352cd3315490d063528340818303041b08b58a2fb2ab48bbc5bb15ad45d61d58782a2d341c41b38a109aa744cc6a98702a2b72aa45528a91156a293c50c841f11be380460651558ec61dfa87ac75f0f9a1de262ac2ed06ce3152869cc4509de12ac2a884dea13b29fc2df8a14a0e30d741b08a169cab395449b4f7385da222c43d87349dbb1be449a4bf185f2162c2c48edd1ee62fc2837c0a702b60362801c3ab0efd3d963b18f34989f16ec5344b6395aa2b7c51d8a9715b23d94536423ba11a08ea411ca7f154a))) (q (ReplayFast.packedGroup 6 0x99654b8a6d1dca2952040c2650a221d5c02b86910d1e01dc0a085f70aa2155403e807b0102359c23186e3068f1d8436283470efd1446288830700ae1d843ae892309ce179c45149238102144402b8761060e1d74132807d00f6118c47c8923078e179c3cd4923914617ca47cc5550aa231a2451c3070c2a26c47e0881184de0f72288c08104ca015c3b0909110ba1d7428880768ddf1b8c02b426ba0ee301c5b586c284cb015c13580570dc6020402b8265060e414445186f10ec21b0c603843f027e1bba378c2c30e711bbe02b808104ca0c1c82888a30ade35dc20b8201043a074c1ee83e108021bbc57d8aa314c229e44978a468ddf33741ad91391eee204463282e50de21bbc8b048a39e7617943cd42658ec2217445182650eb616248228039007601cc7c58d8108c61ddc1aa42658ec22174451875d21360f442fb88f9216e12ac13282c3057e3a1247cc3cf1f16330c37f8073047d21762c5885c91471d843cc85890eba0f442fb8cc3095623623ccc03b007a1b1a040cd670101139e3ea879885030c1c828408180ae020414087590d1e1a4403b8141015e3a8c4d842818502015c040876100fa01ec371845d20de185c4d888a3037238c46b185f7204235a476b42818102015c3b0807d00f61b8c47787270e1e1174100906f09b602bc14085ef09ce01dc2b788f91a6e248c1f08c2918a531966328a5a98a73fa4408cf7722720b946298c650cfe1e14383888b15822b6c54f89351021319654e8af311ca2904497c2d1125d314e54c903f15c632443c28c92850301f403d8589050217ba5b0ca5705ca29ba47cc761045231a422f83510aaa356246cc6c70d820b0439c408180ae0204135c68d04d618546328eca84d7015c0578eca8103020402b876104d626c41368e3121e21d7427386e309b2314a132c73904c91ec673c8ade8f5f10940e8426b8102015c3b080af11b21b8c5b0875b0b1242dc279873904d61ec41eb84031e2a07fa279c6c3044e074c3d78fb08103015c37280810eae1a3c348868d11f2185487e856d18ca00f401b84f291f302bc2f790a7007a00dc7a984f28103015c3728761205226c4718875d04da139c26c88f90d8e0884040426d8c2a3f044d8827304d940a602b86e50ec202bc46c8b610b1242dc10e86c30e720adc7788ed696c31d742f785f1213e139a46ccb610eb640a4287879b11b217ca5b0c75d16c21e6a6b1c3951ac53b2e348868f1d9523e64d884ab0bd21b0447c8738a13f12ac09f90778d8e3b84360506f8aaa154436048a38c2a26c47e08e3121e2228a801c3a316e93bc637483ab1de13c161ca8ce080af3c1402b500185ca36e27f7c7d31bd130961848c249f3f082c38a81d0997f32fc1ef4cdf98a22982135c0af04ea09ac66f80749efb21b46374b8985ca2e227a8c7d31b013d3e4bc89bf13fe2d227a5c971136e27dc5a44f31843e097a15dc2bb07b90efe18383be9e1f13dc27a85310ad9389e7878a8a81173d2c5558e270115014e53d8a31150a014c5314eff867637dc8554da1a25e368488b87aa9dab2a445c58a4e9c7f2e0c6038bda9bdf32bc16f451b8bee146c2f84d9989ea12a479f4ce1860211347a74c9186ba0d945164c4d882e2e2e1ae8c4c8a171e6c2858fc0965f0a640ff4945856e097a2f1c03900760d52136c94521dd074664887a480af3e2c3b6805704da2cbc2f181d120692cbe20089728bc7178c81b85bb026d25de5708ae515d228f436b90768bc709b476a81d089a70e8437482de83a31db402b826d03a21a4c34a81f985f610042f18b8b1a8a00ec03a807300723cc20e8c76d00ae09b417d81f919c21db402b826d03f207cc0fa81d083f31db402b826d05f6134c200916d03f2040419283a30ee641bc3ae851f17c6162c822807308c507e617d897703f243a46a2497783ee178a269c76309a6147c01d8fee928b17a41ed44ff87da13fa48ccea304fd240621082cb08e922a63b1830106a1229e2668efe83cb1fec401804103ca092224cc65108aa1f0a136cdcf093209b46e5465f9016200c48085010e1a0bac6fa426d893209b425ece3f152509b625e8ac1157a3e7c56287150d9e2ae424c876d00ae229c44d890b126e09b44228a3706e20b44029874114d21d8c180851f1152105c32f87aa9153351481489b10a1e4504454426d958209b476b48a99e4a2462453cac1157a2b1438a86cf135627ac4b288ed184621c4641870b114e28dc1b881e705a21c246c58e95049212e48588b4710061ff4280804105d63262453cabd158a2b046418c1304021ba476b80430756366412e825f1ea20a544d8426d84da25aa25ec49922ee12f424c85711f3e1db402b86cf114e04cc4b689b313e62b7c38a88a914760b44384870b128a242c49b8741003a416c4bb8565084e2cba4a2c1e706e219f44768c2310e220547268e9504920bac25c85011006251484f48a982661ba46f7893720b610944544def8dd204cc33e8571102a0b94454cdef14d9229e2dd8498897b3df424c426d8dd2366413644999f3e1db402b8aa5155a25844f389a715522a445558ab515621b3c3188715200628d44a7837105a21c2c006889b121624dc3a0801d11aa13fc0cf9000801b1c54385870905a20dc4367867d11da308c64186a1001a24ac8928d8b093212f445388a9101e1404027842905d6) (q (ReplayFast.packedGroup 6 0xb6412f8c0709153ec61d280431aa213dc27a81ad0a621024807805e9f4708d403e80791f4500e601c848581f607cc10d825c869b0e94021817f069a097c2428d50869b0e946a883a50eaa0ca40f98399008606cc0d4811900860d3411086bf195e159c27b434d869a08d403e8f0f1f47137c7c6c01701f53e060ef8d530cf61a827b5c54f0ab619da5b2c36504162d9464a4f5d8ae62b4a5dbc40b176d3d463e9913e9e77187c63f4f339e66355c02b4f338756406a77ec5c31455316e2128c5b162105ce10086ae82e305cc0b8833a9dab1f5c5a64ecb8b3e3aae2628fc29d132c445d08f929ab70d9c5144ccf8eca333a5cec0131fe51f1639687c4913f05bc0a6889e96fb1d9c22887c2961b28cc1c18a168487222c121833891b316f46ad45f78eca1cc43df40b596fa02d2248c6a7173a2c42154c67f1531092e0d482a8820f436c88c40b59d1202d424880570bee1f1c60481070b121e4c30a90fd0ada3e72083c5f709221f1c6e98b0d08b2236405a805719c61c94604875f04da092c3c98f8d020d2c3605a849100ae17dc67187250f8e3024125800f16193a2605a849100ae17dc67187c70ebe1adc3bc4885910a3aaa28dc13f0a353a165208e2f147936be76a8a669ae3446c8354c3d8e3230f2116c1d30459358e1058246927f3d8449f41cba186072c11a4d5b94d20d8c5284d3782a63daa65dd15b125130f6108806e98630be40798d70984b16f44d547bb8f7629ba0f6c13110661c1c0f64b2b8d22087422e414396562be40a18ae4965730646188a44961b004c69b49a9955a2a445338aab0da22c42433ca8314da106454b486186d22c32411d0cf059e2d1c1f2846e8ca30f945a3464f85a2447a2fbc24b0c9e194472b86510c9e02d443388228bc30f84805424b816a092c396849100ae1d7c34686e3125e1bfa24ec7670939092e05a824b0bc23e8c2f088610b7640e22f0c0b52275124605a8b0088e70f8463743af862628b2088c49102221232135c043022908ee021825a82af275c23989d2827b0ccc54240b59ab602d467484c51cf102d609e80b50b06184488085f082871b7c521413d984a26e46748d9b0c9e02d4328800f098a02847db85e100bd02d66cd89a9016a160c2fb83ae816b309467489a9027a13046cd85830c2217c46b18143027e01cc742879b1ec60f840ab823b0b0618442f88b071d1202d405c8b0909460a140218dae8287160c4d486110be233a4262907300be2cb40a1413d8982366c2c187650c22404c34687251656422413584e1027926a667486111b3613044d486510c9e1e4c10c87b50946445401b49a98ca2193c3b2868d0e4a04f465d89a909c230f2742c76708650ebe03d85151eb909661d7825896172c245858a5e9cf3184487b4d9b99d22d5481e8b329a6b0e9469a4bb197621dba5aac61116a9138e271825a987b1d946cd8c3c83b7076c3ae4e3194ba1b6c52b4d37802234da6cdc68f0d2201d25aac79b1f82100c2628b548bef1cac28a8b710bed2cb63088b2c8bc317846cd4d818e9a0ef26b8c38906a5358e3e58b4c9ab71f245a64cbb8eca193c3288cba9ab303341fe4d379fe2141a498c1a9126134ae80b859e88f7067c23843fd85f611ec1fe829107b9330e5f48c40997b079c1f18c6585ce39b2251c4a31e1d314e1b88a0e984b1f1c5a645f78b06193c39585151ab617dc3498cbc97d306e40b081650b410c2e00b8019061635ba4a2cdef1dc2251258ac3a3162a08643bf48d3942e234c54b4b6b94fe170c50a4a019fbe170c72b47bd8742454a083c45b0f7a06342fb81070a35248e89b8a8691b31f3c328844b1ba51e663948efc8ddf088c1ca85e79a8e345a279cfd7132912663948704807700f401d80750f321b14346873884db015c3b0808104da1f1c24c426d80ae1b8c13644dd8bce295a136c08104da193c02b876109e6137400784530f8e2c3a358c3a319b913ce34883070022094c39884f289bb0204136864f00ae1d843e384dd0bd7114c58744dd8026141c00d87990e0e3422136c08100ae1bbc46c826d0bd6137400845eb80ae02042f586b119c517ae46c805701021bbc3b085eb002632ec283801b0e4a42ea46cc05701021bbc26e800e8ddf114c7c0426d84da00442f5c057010213763978ce284db020402b876104da1a3c684801b00ea01dc3838506868f14cc2b6426d8f3209b41358f81002509b639784dd0d81020602b808104da1a3c348868d068e04fc0ca85ea868f3e2c377834690bb32345c54347810221741a385570cb10d1e02b826d0d1a1a4434787590102236403e855b00ee050448c834708c5236646c8c070de21b1246cc8d91f621b1403a82b91849236669582bd184a01d242ec0570ec234622f5c07900e60c2448c427593da0f72136cd670102015c3b0892304da0c1c82885eb04ea01e40ca88cd0e721b8c279426d80ae1d8442e808104da16247a88d7084db015c3b0885d12460204500813f032a01cc13686e311b109b61368be891b3248c50080570ec2217403984d911b128060408f510cb109d63b0801104ea0f7c371826a923324641ef492f85720af436149238102015c3b0807d0c6e155c2ad86c10dca248c3ae909b1401248e03e807b0eb642442f582291e65228e5628a6114f2024451545e795562d8435945119ce62ba2040cf510101) (ReplayFast.packedGroup 6 0x134c749859702c2244c00185e28b2f1d8c3af85971de9134e0098011001e00dc3748dee82c3004c008800f0a0e231c66e8cdb0efe1ba4749836505a2082c0b088d109a6165e8a78fea89a7141c5ba8a0082c3119c00d85070026004400780371eb2046c08c819902c2034c0dc8ea116ea0b947f58ccd084a323444d84748037141c0088013001e00dc7ac8caf122e3f7c2dd85bf1cae234400d85970236414c0cc81b31c7e134c3588cd91dea015c8018e9305a2376c7f583650c721e1c2128bdf1c0211d22cbc011001e004c28389171fbe006c2df88d100760d6c1d4839707460eac66c8ef51d423a4c17282d111e61b8c4638cdb03ce082c33e824110a62ff45ff859691e70044009800f006e00f479f45078a0e1d6c3a98011001e004c00d88f3007600dc7ac8fdf0b7a171448b88d10b06376c4de8feb0c7224b43c387a3126e24843b7835b204e04640698ea0835f03440d78114937b23cc008800f002626f47ef85bd17b2245a45bc56b1ad5141e47988b70022003c009803b006e3d647ef89bd0b7a171448b88d11fce3a84684876f1dbe06cc48f8e93023604545ff838f01723bd4172831503ce141a7f3c61b1e3934266848ef511e63f7c0088013001e16f448b89bd116e00ec1728fe71fe3186c2d04fe781723f841424d0999b223cc7ef85c511a20044009800f0b7a245c45b801b007600f401b8fe707260e247498ea105a21dbc48f892517fa243446381e71a1213d427b84b70abe1a8474a87410cf6336c3878ee69a13004400780130036231c38386eb1a1240127f3c8f31fbe171446880110026003c2de8917137a22dc01d80371eb232bc08d834f0332105c3b789290fee11c47f0c3e1121f186c3cd48b78022004c00780371eb20d6c45b8cd906ea0e0475088d102323f7c06990b8916f0044009800f121e22dc76fc0130022003c01b8f591fbe26f42e28bc711a1243e1ad80110026003c01b8f590706234476f811a807700ec66d80110026003c00d86cf0a0d00ee0088013001e3f8448787610d9a004c0078011007a1de401b803b0f9a3c3a7f0c00f0022004c00d86db0a0d1aee3c386390e2a1aea27fcc4b120213fc23b4fd7923634b615882568b231864696420386e20b440f3842517be0b9464989371cda080c438881507da0fbc38483150d0216427cdcf9b0d8d3ec629a832b21b616743134fa38ce219dc7b4c16503693d0606f85a09e6327bc05a8a0a9de329c453c87150c5a1e1c3d14ed18b8629a2734cabf0ca3170c51243e787ce19420d0c1a1153913ce54b8a6d143e315454140a5932a02942794e659442170c55d4e1f81fa3b5a6dbce69016a1212154c8e5084a0aa268ec3dd07ae063411f44859a3a12145524da18e1e301a6ccce651d62445a6b8cd9d21ae0cfa6afca6b084a2a5268ec4851a3934fe7588d9c8227087c089485d97be109442e8936996f29b43168a6a8cab368449b893d19061fdc37787891d6235c432a8a5711862972377ca8b150a24ac54346558dde368449e87f7126e21c47b18eb11ae2195454c88c3153d2fd65fa8a6c980f344c88b87a497eb29245098a6511be298a59aca55152e29b42128b8a96271e143c38acc90230c1c40848c1895e3af2377ca2b144628845138a151d62230a32cd11d00bd19561b98e1e8a97380446045318e122cd225fcadb15ae2b1c72d8cb715bd0d365558ac90bf62b521a5c7d31e010d265ff888b1c8a0c64175850107de200a16ccead01a61e4463f82b3898a169a127c68d0dca1bba11ac1930211072e02183a51f6e13dc4e084d91fc104461d280430396097a084c655016a196201cc2350072010c1d28119018e034c08482b31da234d40d484d700260b645e38111180e3bc45804111807234d402183a50232031c069810905663b440d484d700260b642058bc702221f54580423580860e9401c8119018e034c08482b31da2102c11a805f03ee44d416d906321861b9c8634235897e08d42784109874a033c077c1ad1aa100e602183a5007203bc07882f906920d34067810908160acc6db910503ee093c02f848b097e0d2c7f384d71abd0e6626b84f0869b03bc17c834900721ba41d28d3f1aa10d261d280d31f5a168c1cc85351e3903be1d280ef112a034c7d681a90b463c7407d8535069103be01c86e9074a010c0778d3f188103be01c86e901de0e94021807b032206a46a880cf1fae01741a684e109ca137c255853119522c02298c1910a6e3f5a1a6c1911fae1ba41a69105097e13c42b58b00869b06447eb81930dd200641a68b00890b15cc2b88ab6869b15ac2788bf50ce50ace0f982fd081640ea01cc0ef008600e403d81a9112a0acc00c8f4085670e9401c81a91aa2033c07780f3008601ec4c582b303ee0c8c02f82358a661e6a01cc0ef074a010c11a8d51069a3ec40d981ad17de12147ac84d70a9600e427c801501e20acc0fb8b12890b3ec407783a500860b64861825f03e6087c7d1423581de0e9402180c7019e04242429105046a13d426b8f5901f60b647984235a20a12fc204805f05b608d2077c3a500861b9c7db80ef1eb2136c7d884f701a6031c2a78d99182203ea077c6e7074a010c7b480ef032206a40398d5109b2033c27b84f50a623f5e204896300bd3ede11082d904bd0d2617f8398846b3edc12f848b069208d27dbc07d00f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289a113c003044e09dc39482c491a728ac3898a2491a3102c77748c78eb62de23dec7bd159123063aa832491471c9c3948002887f10fc00148758d86117439c48558b161624039483994d617ec53648059b461e8a3dec6db159d1e763ac82fd05fe42da09ac1350be91e5e3eb8b45091d1dd63c4878f158a02d455b4773950e2a6c5388c5514451dc651086dd141d1ace56a86dd1475096656486dd147108ee11d8258895312a400c90c08ca329fc1768a688bc7323c4ab45b5973e2cc46bc85b51bed177e7b486708b373ebc78e4597870e454c4d0453f8f121e3c283caa3016a2a52245c03100661fd44cd42ad8f460ab43d344778006192c7a444658df229221ceca79063629a216eca7514de1b3c53842a3944e34f4521426f939e274c69e8a0684cf1cf423b41b78b1e1f4c7808cf10f2a0f840138267176a36f40db805714f62a6c54a867d0ae61e3c3a7426784ce2e2453241b78fa61e541f08f0119e2099c4368b31173e21cc42b83730b1e009c6de805704de1f4c6de8f01004e0a8c37487790f06461c0db841f0cfa2b2c4ab8abc854703f418683ad0efa1d7c6cc8e61114509be2c78dbd00ae33c41868a87150219f42b9880d1b46461c36686e9127d076e22c8002834336dc406886d03422a4c0ed8a3283430c341f18311034245a44a741f9952a37e451c41db861a2a6454881e70ae207365ea8f1a836f1f4c78080270ea21d8c3b0875f1b3230d402b8485036e31446788da3231232a43ca82930dfe1c3c6f141b78fa61e4c3b08057004e1f4c780875f0ec6366465487950822337c7b18a531e3e29420d0c6b3155504f664688150cfa04f20a3cbd70dfe1c0430f86930a3101164b98044827727a43e0855b0f85011602285850b0e01cc3cd80f999fa166c7e84051873a2eb2022cead0d4603e406a804500f606dc0a340458d4603e4218805d019a3ab42b681a100e6014488e80450f2a262c4608d6480a31a8c07c80cd086201742b681a100e6014409d898b095e1dd43ae41a19d5a006463d81f509be011419284f109ee16743bb8796828f1a8c07c8431019a01f40a3807318f607d4192839d05c21e5414d877303b5051e03a846500fa1a8c75684c109ae33a42cf8d9f0bf233f409d8325223a0b74022848b0f2a13d46b286cd0ee2157c6b7908f18ae25dc5b18ffd0bbe237438381a08277130402884f50eee1e5207ccead00ea0c9c1958b330b42168c0288cfd0c4a130461d81f50eee01cc251807b028e03e203ac40105f62eec3e987d50f8e01d400a81cd0d4609bc0fc8587019a0c9c151838b00a21ddc02e85a31ab204ec25183ff80fa118a06cc7ab01b21e9a0e6c07517761f4c03b81cd15822af43b08abb1dae2714346896a87fb0e2c193428d99fa16820fcc07722ea2eea0e6cbbb0fa61f1c0fc80750faa01dc200828d04de105c0e682759dfa2b7a0fcc075002e00545dd87c70faa020413f80af1e4a40440fc8e3c84df01d400a82fb08022f8c05383ff054507366cf8ed7002e005417d8587019a328419382a307420e2c02e829107fa168468e811f027617e4231807d0a321c0409b86511caa1e1462f8935127a221c3fb81cd147215e42ec41cd8e0e35b4510407580ea30a206cc7870e2a2b3a03acbbb0f8e1f543e9807705f6100413f8fb501b233f431287bd0c460a441378045064a0cac7d8807307161dcc2cd80750eba01ec257917281b3041c0e6829104ea036415144d3816a09fe308808084eb01640b482a280ef10043ca82fb08020e8c19380cf1e0e09b406383f9064a073414887d50f8e09d403a807904fe01cc349805f00f6143437e873b1aae27b203ac2fb028a0aec2318cb080e701dc03a807300050fe617d840107f109d63e387d308020e8c7838e0b05f610041d18327019e0c94783826d018e134c148805f0ec607342f187d30f8e367c13a89ed1e0a09fc349879b0a1a1bf438785071962105c3d5450792de30c40a244d385f6100478a83dd089e051213ac7d307461004783826d0f8e0bec1928d9f0ec6141c72c84d304da2b1c49a8887090a176408f8e0704e9141e1d184011e0e09b43e984850f8e367c2698f910f0e24d444382fb08020e8c19380cf064a176408f83dd13da0a443cd805f0a6a14cc0218854851b1f1c3ea87d305f6100454b895d13462a645518a9f051a0e8c783832504da2a440ef8a950bf618b42b987870d622a6c73d867d0d9e1e8c49b893511da320c40a88870d42304c49581c7100a175425c85bb0a7e134404f8db489a717e461443f987f23c52146c7d50fa6234a0b0c9ed064903863168afe81770c541888155051a37f2051cc2d0e421504356403d8f923c0201dc28f04b500de654879c8037082c3d281d1126e1d2c7a1401385ce15e409680e101763864051887480230b9c41c400f888e0d3a001cb9d0a0e0044009800f007a00dc001816100361ddc68c8f0e8037141c00d8c3509a6141c6de8cdb00260044007800302c2231c33e8b511d263f7c01d8e570212170c67188d10e1e375c6f483a319b23bd475082d103ce2d92269c01b0a0e36f466d800302c22d4474980130022003c4638fdf1fd61c5461a8e570b8623446eb8de9222233620b0c01b0a0e0044009800f007a00dc3ba8c351e1d000e283801b00060c7c66c40038026004400785070036231c66e8cdb08ce) (ReplayFast.packedGroup 6 0x21b42da8edc847b2b046de82c90fa62b6c2dd8cdd06460e5c53a8ae5065a36f455887d320aa2b6c54f8a0114860dc40f38afb158203f44e1897d05ca3e8411e83e107de30dc56787870fe23c7c42e89370d021a0c07388710a0236b418a423d85ca0dc40f38c6f1cda21cc4368b5d173e2cc43f88bdf1dca2b3c3a1823d1a5233a2196c76117761f1c2c5832d01f5162e3e3878115ca2a7c5218ac1016a2b3c2bc87610f2a0f847dd8a75065a2bcc33f84eb0ff22972275c2e503ce20347be432da2123d0a191c6b114b90c762e18ac085ff034c76742fd8b862afa169c3a10b062c540698f1d0eaa40b4275832884ff3d245098a4906e62992083ca4d084a2982040cd9b04fe26c45d582d3082202040fb83a120ba0cb417f8fda8103366c02b86e31b360b4c02b8761185609fc6cd80570ec226c41698411020e02d4040860b1f160bf43ae867b17560c7419142fd816a1d6417e879d05f2162626c8e3e85a7366c2c482d3016a3cca169cf8b04fe182c5d580b51b3602046bf858b0e3e35a47c5827f0c162eac05a8d9b010235fc2c58c390e0e2b645128aaf05a6296a6b4cf8b1a1530e620f8d0a8b172a7c57d90691515162613f860b016a366c0409094820f1d6c2c4858b020e07d40394bab84fe182c5d5427fa31209fc5d5cd9b00ae1d8405a80810d62381c61c4ba99dee442a191c323153d23ae3b08baa89cf0e546ab432395f62a2c5608a2714ea419c7b9427f9b36462476b413382ce0a64191841481f704cc05a908f04fe139c80d807520021f4c13685830b3e2ccc25b9017017204e40a0813f1d8e06e44758d6921a603ea475d0110e8e1d0c4758af315c629040f386dd0d420dc45d4501b953a1e14551501194b61e145305001969a09b2099cff30f8e36f4099478187561e022fbcdd3181217dc3c5c455000504ce544834b0f1640045578133157d40065448ff31feb1f1c7e24f6985a2082c36b835d0e8e40023c5ca8900ea1e2c5298ff30ebe1f1c0568a6b1ace2a547b48acb0e22400c7fa8a38a0071f1c3af8b5082672a242dd8132a003079c5b382410e1e21443e08b31082e2ce27e2cfc50f251cde78081590f2502b6180845116fa1f042ad8ded0e6e3e9415e8e4707be101405681449feb2d9c5644ff396262bdc3c58ad29fd728b474e8a5a9fbf09ec62b4fd198ae000a3d7c7150f5d006e3518a4d145a2984740842500353ed617284251cd93ec61d38d569f37359c54545df9ed6153c2ef4c539f0a285c6298a109f0b3e141bb837314653e16526837d14593da6567878b15e53d76395872d00052e3e3e78b8e9e93425c8388a4c9e871a3475f8ccf032a361c0844f3f81ca28c230fc61f1689370e00180f3088a370a792c7951a0637e278dc41918f53c5655e9057157d3c3e534857914d53c1e562857915a53c168278a8911153bd65308ae9151e2a8c5238af11b820042777cabb14fe29445498a3700222af2773caab14fa28d45568a4f00222a4276fcb4d00ad152e6cc8a7f1572286c5288a9314d2152c5ef4edb952a107c5404ea192ae294205bc0b700e52fd65fa8a789d3f1f040ca87be8343295c54282e7034136ae54782e714c12a266d58a890f1e2b3255acf5d15693a6e3b08a5905ca0b32749ca73153a2b643f88acc931b2af431c8aca827b3d8c438813d12450ebe7b1892302b62ce41d7415b949229bc4c68a2e82030bec200810107ba029c0ad83f89c5f38bc5204e7d8896000a66dccdb0f81395e3b387c0856f1d9c2238cc7190a1f0432582b70005395631c8afe93b31a344ec4e3f9f361b026e2c41f01c238046e24e35995230a2711c0fd034938668778f7b0aaa3b6a702c0cf1d3537f678485d49bf31e4c70287949bdf142459c4de385fa0bfc0394dcd8bf217625d2cba5082236d26acc0cf1ab136d66548bd69ab30e241934cb18c9632c2684c7c71ba61f04678cded19b7156c0844cd9803212c47ca4cb18c9a000a184c30900e5155e2ab8caf8326000a633c3931fe925fe7c281a286930dc40f386d30cfa2ff45ff86a112fe0c5429484b90e8e1d341a44739802a319c77385590e7106160c3818506b1328633e868304290ffe03d83fe98f70bb47528d9c98af1d5c628c6ff0aaa1c0a61dd00117bd30c60ca80028a6b168429a85a28cd311343344bd585a21b741204bbb87522eb25cec07b00fa11825c4c6e9173a29845c48bbb156a434c8c387d5186233743bf875317aa010c661807b16ea128c2cf4bd58dd22e745308b8917a930c65ce8a610dd22e241d58bd594563a7c56f4bbb8b1e1ba45ce8a611712382a5cec6e907421e0c1d087d3173a2ad466e8bef21a62bc43a98755008a1e445fc8c7e973b1f4c6e641bb80861ba48368d69002e06ec03d84df1e1d2e263e9918696c7293c52a8e071cf90c3e187859882b33b5c1d58d5702b126663838ac882b32d8c4cc87910f8e359c703875502b12de61ee83d7031a118a0acc3ab0dd2010c5ba807b00fa118c620815907b12dd61a3898a96c71d8c7034a018756355a4dec715063526862978f86933334f476b49779c6a2b1a4b9c45508a6000a065c0cb00e502be21680af00e525be5788aa314f2291c67c8a8e928b1d8c17c838b054201e40c8822f00e124b613d9164922f1a1c711491385be01e44a2403b83e200ec89448f389b2130427742c59332)) (q (ReplayFast.packedGroup 6 0x13041688a4b1ec203243cd800d142a0f8444d894080a701dc5a687d315063e2c543805317ba2daa090c077063e2a3c5438c33150618b43c385d115161c5454286cf12b2277c4cf8a7b151224dc49a89391906221c48687091b361bbc51882d121ba1c2c383874114fe15843308579114e17542ec8503116a013c09087ec9b372dac5414cef8b8629fa619cc3500ef427453e8a7f00ee298c7f78c3280ef2a1c5428a7d00ae2a046cd8a8f0c7233bc53d8da30ae619f41978c3b14961bbc6f080769b372a1c5428a7d00ae2a042b98c330f8e1d7c33e81b72126009c62587790f2a29ec53186e907c228c42758a4b1e761e4a677ca810ae62a3c6d18a8f150a19f454586cf0e2a1f545bf8de91a7a298c7b18bc114611bbe5438a8f17ba2a046778a83151224dc6418a8b150a1bbc60984c9040233bc1d580430dd213d4251807d05bd33be3e98d3c97bb015c1698f8b043302841d58c3719d22ccc099841504320a5c79642d385a6015a5b3c37105ca10941058b3903a221fc3a18bdc9513368c31689cc8e93078c3a48e44916706cc1c78492836f06dc265cd9b151106de0138a7b1dba2a3c3e48c4b19de2a2c5318a4b09962a343c991090ebe051c30d8a870e1e29f454281b716ce28546008a3089972a1475e861b14fa3b7454787c9004e2a2c53d8cef1496312c531835d0e8e1d0c4ac89df133e3a4458b891f124a24a45ff84b50fee39443ca814707c21c3c392872d0e56259c1428a871166078c05e86a71b2a05b4298880f0996140275ecebd1dbb368c3059189151a39f48764c4b8ece312a0a3c795016a36d414981470dfe1d447fb4ebd97ae2a3a748c6db151539f63c48a8b0f3e423c6d187471cfa2a0c308879b07c2009c53d8583150a1b6c599910d1d7a143c1ba8e909d7b02e488682850a1e3a4687b8a4a9cfb368c3cf8e7d211d39de3088e769cfb184432e876d2226143c73bd06521bd32ee65d8b169c7f088c3b4830506b114362868f949c6f3dd40404e27888e0e342464d0f8852343a6d6c71d084e1e926cdc0b5211d35fe17580bd06291d263a287490e9a38da625c7c908ee0a9465887c29693213c10a473d8e161c2439e8c4b02a62d224eec2d1189627726b4ca6f0db629d26acc68f0d2244126a4c7c71a9134fe06d875c8cab1e7c32a41a198a606822a5c79f0a9502b605a80ac99671e7c7484c9786ba3ed261ec0b5196530e61978d3e85530cbc1544bf19b7a2c02151c58705452eae17c8d588b37160c2cd4b6f8d9e30f258cc58317e119a618086688bcb1c9463e45878bca2152182cb190199036e2c28304819b0c0c06d4073819a01ca064c0c900e5031e06380728283050403940a9815201ca055c0ab00e50c162c38072814f029c03940db860a01ca058c0b100e5024e0498072802f005c06d4145802e051200ac015028903d600a80f48bbf1f242ef8eea96ab289c50b8a0f1b2e285259fcb1b0ede1b6452147c580fa01e408487c4963b010c58e4b15814639da4e6c7a3220e42d24e2c0a3144d25fe51c8f9f1595041e0838a488f9f2a542b98a9081ef1f3c3af8f470f7e1f0c3958e7c811f023c07b4477854a116423b497d96de285c519836b14c923be3af87cd10321154229847690331f343af8dd30f821cb4658479d938a35bc03947998c7229a42128a928d6b028c35a471f8f321482306c60d12fd16d606e8d3486130c1c184452180061c9c47743f982d233f430880cd05220fe2178c5dd0506140a16ac7510eb20d540eb82a0819f033c1c242a38b0a188c67e901504e2315c28c423d81a642fa0bfc521126d028e19183a901460bc453a40a386460b54567823d00ae2b940bf8a5d15da160c07e80a30546101e172867d06be1b4c71540a386460b54567823d00ae05fc52e82e5016a028c57d87891f3505fe2c183a90b362c54069840702fd028e191823d05aa2b3c57280b515f62bb407e8a031386028c151c7d50545028e49a88f510f6214c105835f0da6151c86e80a3086e2cfa16ac3230752119c11e8aed01fa270c2da8a750e3e0b9464b8afb0f0e1e74151835f15ca2b0433e81e70af21d3c4458bb51f660b523cec7d506450b56369820b10a621ec47a8935048210dc86e80a305a9151e105835f0da6151a38fc323176e29722e3c573156116d6191833f87520bc63b18bac85df19f44ab8f1f126e0bbc1788c8d19060cfc2e38c148b172ee422887cd1ba63524326864b1dc114a685e8056864703c4560423996aa015a03bca9f047a01dc57640f1953e08f457680f114ba01de03b8a8b04721f1c3e98afb15b641542dd8aff156224dc16c8c8d0eaa0be47038ef8847308f45768ae50cfa01dc5458d3d0ff23014713875f10f62efc02b8dc1103103c611e830d01e22ac42dd8adb0fa63fbc69e8f01178903c6186823d0b1e2b941918763072e37a47128fef0efe1f1c52186cd15f64154865830101e208e404085290af22b3a11cc3010f8e1d8c6b7823881e3005407882a084730c043b189cd00e63af413d8c570dfe1cec6bb82388a53079c57d8aed138625f407d8af302be40c45d78df5040a24dc17588ed19063a544538529000e412a191c30d047a0c8c69e8fc517890cb63c38c3a86472a7c53a835d05ca08f45768ae50cfa1f1c3e98afb2106415478f8acf166633a461b80b9098a0f847e083131516) (q (ReplayFast.packedGroup 6 0x2a743888a9a8ceb2fa406481148c9b15e41b082e51e41188628887c71bd21882325c999159918863af87c72142188431dc6e315c22b8c3888ae48c431c3c6a4845100a61f1c2238417010203ec3718c051db2314c173862115e6290454e81e705a20f8c736462197661c1c56785790b15144657d8af70e0e1442219cffd15e102be3b183010a3e160c3b1909b086602bc0a086690bea3ae40018c7718b117de54d8aed0ec6389451f82d11fde1f4c8408a5918a62b840f387951e020f8402990c518c917ae25c86a08bbf177c15d85f10bea154c00145df827e2d7a283c75b0b3d110e221800312c6087c60d44ed8dce30fa24ec62b0c62141a23fc9bd1916304a22dc6e718210ff63c3871b0c761fca1d7c5c3142d0bbe17c83fc83431e1c00dca59145a1e7c52e86d70035051e369820b21ba0bba086cd8f18ae1cea07bd1330005006e5268a591492324400d40ab949a29645168a491922082c3d740778e3234ca00bc147002e32c439680771ea23dda03bc0b500ee12143e68b8c80ef02ac3e6875f0efa0d6c5f38077028e005c658872d0e62413c07d81a101ee014c173858b0f26186c0868de903ce0c34827880d0e0e3b9c4368c9914490436173888b0e0e21ec77940f78f9a3c02055c1a117ce051c00b8cb10e5a38ba03bc7cd0f2a10346da4017828e1f343af801701ee1df46de87c308fe15a47a24017828e12741618417021a06843e6875f016a1e7c87a877d1b7a2f9c1ad8f510696014c2ef80770f2a116c1d683e1030e2f1433a86770c42186c2768db7022a02e400b89d5015202ac3ae867b075e1e3c29f8acb14d628e47b48a52875f3d8c445880d10f621b41d745df8f9a1d7c7a28ded13d237a42ef449d8f9a374a086c1470f9a1d7c08687c30586438a086c1470f9a1d7c03d85691ed63e8c086877c828f3d440a344498af23c820a3c7cd0ebe1df41ad90f50d9a17ac24e87f108da014c05a879f17ce35247fb87bf1d3e105c001862908922f140a380fb209e1e4c2fc861b1b6e20343a78f051dde2054474885110da220c47a85f71786055c0fc91371de6122c8c683e31c11051e3e681468bef29645298a4914ba15e47f545eb8ebe1f3422c458b953e290c0088aec893b1d7c3e6846d08b23d8a236c7c10f7e114c65844599fee3a7c24e800288971c1c56641a188963524387844b103206847a887cd0ebe43d43be8f03171e1b341ad83a714422d845378a3d0bee2aec570904f01c6082c4bd8c948897068405a8ac9196a3d4452b87cd082e1104224844708963d8c6588a6f000603dc22c8f6b0e5e2a1c0d9904f144230cc55d4459834211246588ce2834311b40d084571962338c23681a108ae11640018cb10f9a3dac2a7867102ca3fbc0da41a18f9a1d7c0d0864b0f8506866a4846d0f9a1d7c6e981a10c9a0e5c7708eaf06a106863e6846d0bee46043e6846d00ee413c2c580b5159232d47a8879f186a06822c5c7cd0ebe11442c58b7d0f820e5c3268cb10c960af4616446d950e2b947a88a6f16c202d45648cb508da17ac4778ae115c63a745f38a3c88db02d45648cb5192e2a1c7a88b611532295c4b889b713ee1f343af80530f7604ec1f1846d15c61e4c2fc8e090c521f0c3df87f11e8911b602980b515922a6465a8c9711123d4452b87bb215204b4095812507c6226c3e6875f0efa2b94537835d12e226dc32e910915c22db434386890fc220ec5f386c9075a388c2364b6d94de2b8454c8f5114ae0f8c543835d16c202d45648cb50ebe203460e886d147a381c5b64cb581f61e3c47781b6992f2a1c7a88b61192e17ac477904f1029325e64688711ea2295c54c87cd0ebe014c1f18b6d18020ccc3f88ae096db3d4461a84dc950f02d45438ac8918f2db44ca88c701563f5475d4c3386c23c82616c301197e3e922fbc7cd0bed30761058f1a8bef2c3c6588dd28bd71f342fb85eb19612f9e37490f491f31a34180909b1d9a036c66a827b11f235dc001902308bd2f7665a831a85ff0e7c17f42ab8d560aac3534b6b87123a9a5b3c0c9023127c630e89f08d3f1a7c2cc4a89991e0cd2543c57915752a1607280528a6b034c29a84088887110c22280028e431c840c580148e4343240c5814489fb1f4427e45d7985a1c842eb4a319a8e0d424acc6e700d9246e5258053151a298c7b18dfa8c7b246c37f42c98c7a10a43d3405380a60b243f8c7d31b790b266e882c900a61d843718d191b350b2602982c90ac30e5c66e42c980a60b2453d8dbd140228c43e987c715162a0c5478d9905a22a143f886dd0ac21c6c6688c1c8fe3298c2128053140228c454582d1150e292c1af8f6312b2277c4cf8a851ec2325c1f08c371502368c3f8862d127a324c3fb820713b92a1e02986b1186a366a4a0c38b05f20d445c181911f0524fe1c582f90ec208a41a88b830ddf064407a4661894a167a23bcc6b192d093e182824e88e718fc5f3412181ba16e203bc76308ee206202ac7150dae2d9a029c0530f8e014c3af8b5100ee015461a8a8280ab015453d8a87150a28c436980530ebe33bc50a81210efa37a43fc835b14c6292c7b0893f10a61e545ff847282431f1c029405580a601545b54053951e2a2c0908a8114fe2a1c38a80530ec601dc2c1808108662d343e98a831f1629ec308858f150a25644ef899f21a633a45998a311c6e) (ReplayFast.packedGroup 6 0x243442b87f708f2055c1338794870b0de45bf89d6819f0ca44f1868d046e1f5c1d8835b07060db41bc89cf13b6275c06782f90ed20e14205879b0eba034c192858713da2ddc31343b18652278c3b68a030dba08ac3468237010e020c3b789251252243442b87f708f2055c6e482470e1e099c0ef82010dfa1e6c36186c50a5e23047c3839b0c222e42194c76d14061b74115868d046e021c041846706fe2c5c543892507c2243442b847902ae3724123870f0f2a077c10086fd0dfe1e6c36186c50a5e1d4c3aa87650ed223042558f870aa20cac3ed83b107d2031a115ca2d06520d6c4f4868d046e0dfc1c1836d06f2278c4e789db13ae102c1c282f9064a33ec4f6822b0a261adc37f4ab59d1627ca194c329145b1b8c5034a098fa61e52194ca09124a215c1944a098092012c030806300ca011c7078f4a86530124025806100c601940238f4b13d21b3411b81571b92077c504876d145a0cac19483e1169e280c54389e30736273c5c885c501bd2a1e58b8bf71c8129062c290e6945b1d6c6f189eb0b7a279c513c4c10b452826366823702ae1ae44f549e98d9a08dc3aa87610ed2281c4ed89eb06da280c3b789251252243442b87f708f2055c6e481df04ce0cac35cc5bd0b8a279c06989ce84cf02141f0840b04ce278a289c68d0d963f941aa422b8d1a1ae4114822b018e000c28986fc93ab26bc18d89aa933303c4815460d8db62bea1f4c3e90c1a09da4c2c0730b4125ee0788c0a92f30b6c02f49718ea62fea4b7c05f0c3a2fe22efc1390bbd03c65c480f091df12dc2d348e581b63f4a469c67d15c9231e2de8ab6912319f455d4851938e260459248198e021bf4131875119460eea405c7d717951ffe260808d0b451f3e0d181090bdd193e405880711221ffc32783f0826b143c30a8a08816f21540b58167026a145c05b47cd8ed243948878352817f28e452980bf15011ebe06485a28f33006434a81cc8e7b21540a085f51d52177a2b0c7a30ac21e92391d0dd0e46109c79146758b7e27122c4ca27153e29d462a8ac08ac31e646af4511990228da13acd4d154903c62b08aa30f5e2ba413a8af10cfa291c36980f114c2079c57d8fe905a2162433a88f111fa3a5425b851100a6043453c8c950e7a1c3c3ab8d8901b504363b183010f7e1e6c2cf8b2f0eae036c13d810d0dfd1efe3128cfd08061efa288c0f10a2203923dfc30104e635bc33b8c7907ba315c34a80a70b4519d65238ae901e2298413a8af10f5e15845518fe915f60b442c483710da6079c2888adf10b22ed43fb8bd504922644105803f00a629e47e283010ec635bc3df862519fa1e441398d450cee31e41ee8417089e315c34a90c91ada19d451547bf8f360f847e08319098a02e42d345898da6079c308858319d21cf425b8a791d2a02bc4788053176a26422b0c31f0f5d0d16184875c84eb1b8c3b080f10a223fa434687af19ba09d43ae834501ca014c1df858906110d1680283451df509d63d78fe904ea144457d8aa301e229845748adf148e1efc2b08a2b11f2014c1f18cab13211efe3d780db0eb63fa4346851101e209d4371876101ca014c13d82bf1f822cbc66a86ff098a07747a987b78d7a3e7213ac761177609d22cdc4d9061103c607886b104e903c6574851115be291c505898513962bc4369867d176e2a8c2cd82f905f629e44b78d99041621fc64684b511361aac64a8543158a03c43db8a2a81e30d940788b6f13b91ede6b68afa8b372edc5518a470f6e29e41b28af104162ba433e82750b363c1c03a80531b823c6a2cdc3a300ae166c0698c271d4d1ede2888ac507161d8c56f877d0f5e0b6477e4275958a144413a47b18b0a16842cf80d10f6d1ebe2888e0a8e7b082c1af81e7080e35522fbc0c90b41171e1c582f9127e231a288c7d30a223d44530458b831a0052288c7f1004e0d2c76f830d186a1cf20e6c6ff0e06155428c40ab81561b8c02980171b82162c1ad85111bd207342fb458b959e2b9452e85c70b1507360e6871517d61eba0e6c7cf03991ebe20f88411cc224f451687f71c35073654c8a33149a19f40f382e7039914466e085110e7b2ad477a40ab802e1e0c6de87790ec63c047a880531ec62f1466f87891cc202aa389cbdd0e810afe1eb8d1d16f20afc361467787ae113c22680028a23398400d431d80fa01e432d42fd8a220c743b08b5905f9193655c8a6d158e29543268a1e88670ea43bf42fd85fa3fa218ec2fd063a10cc3af851116b10c7617e8afb002e2c5217ec2fd138a057c3b0879f0a22346418e40e198ea038218ec31d0f610bf6288871302be1d8468c879f0f6219dc17e88d28cef02043cf815f0ec2144468c87b10e7a39ac38d871d0e261dfc50083970746290473f86771ce51cf60af87610a221f543bc45118a221b8c0af467786e219744ff8979137e119c7498a7311ca24f43fb89dc8c7723b46944621959e1c4c56645118dc614445768aeb0e0e18ea288c6e30a221d7c00b86210cee2c545b48711157e170c5dd8a248c43144400b870f0ebe1f1c74f8ce302121b8c3108d49082e119c4f480751db22c545b4871114e60b941ae8e690e7a2ce46008a408e7b1b8c38785111a92188400b875f0f8e3a7c671810908ce27a403a8ed9082e2c543888a7306ba27fc4bc89bf16d21c6429c8c8d11361cf431d4677953e)))) (q (q (ReplayFast.packedGroup 6 0x2143b283b1082e11d46ce89e30882277a1d8c7c10f922ad21ccc049009601840318065008e3d2c1b6870f040a08040f786a31826282c20786ff0ea21a5479e87c10f961f241cc438583de276c08e8087010a109423a42059406081438789f706db047436d8b17173211e2102c08313a60db44fd86e7040a019403180610096011c02486c31e961a34360436d86da08144f18a0307321b540f789db023a021c044838516361064212892513be282c48687c90e821c3c236439994061b544f181ef13b604740438089070a2c6c20b8419124a24a44ef890d0fee1d04720870f0e220f844ff8c2f04e60e0e21890e086db081408e808701120db44ef8a030daa2c6c492890d0e821c3c38a8a0b08821f2c3e0436d87060db41f0839916890e0e3e58a030706282a1cccb73140607bc4ed82ed023a1b5458d891f124a21ac48684790e1e1c543888a0b1e6227fc3c7881886db161c0f789db023a1e24217836c840b019403180610096011c0248205073238b41d88f3113be1e3c4f5857903de276c176811d08721dbc48f888b0cfa27da21cc6d113ed0ec6030806300920194023804b07320ec4716424b80860e940d98d271882064c0c889f105b6092a1ccc1ef13b608144ef8765141610bc1cc438583de276c08e83848763280c1c1c11d010e02241c14205840a0e664f58a03023a021c032806300c2012c0428047009217042de89f313ce25c47a58b1712521fdc23a861b20ca278a1c2cb1117ee433a1c1c7150daa2e6c58d420583de276c102842513c6009c55a4205941627ac2e085bd13e6279c4b881fd9f82327a0f7c9eb0b7a279c55a820513c604740f789290fee3f8472041ef8106274c4f585c5139e010c1c981ef023a1dbc366838313f6088c61f825d052a07f434883050bcd0e0e10289e303de275c7d58a02840b020c4e9838d1d1627cc4f585c50b7a273c4f381b30086349c6a880d104090db65d18a0283df0db40f789ce86db0be404189d313d617042de89f313ce08ae0f9822a823b047455a424793ea03320f9ca0d03e6036a115c0d3141a07dc7e9411d8106274c08e89e307020da41ba89cf13b6275c17c89eb0b7a1ae44f38a0d03e607dc472411d93d60d6c04189d30b8a16f44e789e70072010c0d98d2713ae04741b180d113b60816079820504562904123861d088615a41cc42478106274c0218d270366047406882050b3d08ae1029105043608ac02f85910ad622dc27c86e71af508ae16d912a840b1314260805f220a055e16d821b2255033e06684c10a0d020e0ab8a07010612ac1bc836d06fe0e0c4eb89db13c6273c4f585bd0b821ae44f389f3070a2daa041c08300c2018c0248065008e012c0678e2d02ae281c36c823714061c5423c890b12422cfa0f7c5c513d5020e5018a0b01062e944eb80830456009c4f1408394160184031804900ca011c02580cf1c5a055c50386d9010e022404189e30f962e044eb83791636249448688570e82186438789db088e395a041c157140e0184031804900ca011c02580cf1c5a1b64043808306fe08ac102824703de1ada102c157140e0dfc030806300920194023804b019e38b411b8857124a2cfa0f7c9d702ae281c1bf89f300c2018c0248065008e012c0678e2d0db2021c0418089048e372410281df0b9a07bc42188ff08720ec444e890d174d10e64f982f902ae10e450345cd85f2055c503837f150e0f8421cc32507121732115c157140e0dfc030806300920194023804b019e38b436c8087010a02247d58925125208ac48688570fee079c3a086191c8211d438883e30e1a10e4449890282af1dec50587c7016a1b140ab870f05fa352446087951bf201745b98701078a3e3a460c77b1416055c3878d49082e1f1c3af808700ca018c030804b008e01247e28575177e1e543be8f4b13be278c4eb83e106b60b9c87c41578ef6282c3e3806100c6012403280470096033c7168a030dae08dc23c890b1846320c7a5867d192a276c6f489cf180a2e3c7c281568ef727dc030806300920194023804b019e38b450187150dae11e44838b9f1216320c61182370cfa304c64a820113b61dec4eb81571cc20dc44ef8d6713c51dee03a807113be105c3c487a48d8b1b144f540ab986a02aa362c01714161f4c0678edf13de0184031804900ca011c0258e2d14061c5436b808701121c4a360c7071e9d1ade10589da8c330184031804900ca011c02580cf1c5a021c041835f1ac5073e0e781fa8b0f2f3c50545138982167a255c37906da275c17c89da819f033c024804b00c2018c03280471e960124032804b00c6011c0308f4f0e0e280a204c5bf13d50fa62dd89f287630f842058e4113c50e16204861905650ca64e785c313d5099e6a58720819f033c4fb422b8ede2e546e440cf8456033c503876116f608ac0678a070ec2099c4f18a030dba021c042832900ea3d444ef89f3076211d4720841f07c20e1479843b184561a34043808311362274611890d048e27f423c438580ea277c04280890f361e542fc87c701e218b420f866311ce433a194c22b019e281c3b0826713c6280c36e868d046e275c0ab885310ae308c5ff889d12162644720847913be0f843878f7b0f361b0437e89b11341099e3bd831f004e0ea44f389f30b92273a067ca030dba08dc19489e3019e0e143b789251252) (q (ReplayFast.packedGroup 6 0x14c1c18935110e3c3c166865d076e0b745248f9707631d8c16680458eaa1d4c022841118fe33f45fc41358ebe03c4166876314d204d41f48a6b0ec201d4524814b1e1e0b7653a895514de0b741d843e9880a1d543a984d30bbd0ec6023802f0cfa1c543c389bd126e320c40a8e4d0e16229c1758b36826b1d8c3a98751076217e41f4834b0f363f0409a883917f2299a1f4c76322710ec63b191390ec60ec41f48f0f14d21d7c0788a6b0c721e1c1668a75137a24d444385d9023e1d843a8834b22ba29b437e810500be153c2dd8a670c46131429b43e98ec21d4c3a8808109a630f21d8c76314ea0b343af80f10ec213ec1d880570102143c1e0cb2d00bd0ec65348a6b1e1e1e1c31c8dfd13790e9e2ad865a85ef00bc17b43a199aa14bc3cc439b86aa1bbc1a843998d162a321cad12d15e10e1657e8a8d15de2b9c53b867d0d090e0e3c4908686ef1b9c346871e850f016c0e6409d808e00bc43582ed165235e42178df7086a10dc2a287a100d6027404d8863111634541e082870de50cfe1038211147d0cf63b68e0f16090b4e468876d160205fe1cd80d30062250a01aceb7146d00ce82f80319bc61d6c0698a26805f00bc4d1833f1366202c01a402f938600c44e382d302fe266c1b489a5172a0b4c01889c702fe266c1b48033005e1b8464342d393260cf401889c705a6263a19fc9ab0062399a19ec33d132e0cfc01889c7006a3f9c4d985c113550cf64e18031138e05fc4cd83690916220c494833c867f00c44e3817f13360da401a875b03e6265c24588831252270c19ecb17136d05fe4d58031138e05fc4c9837f0b8a263c01a8031138e00cc01789b71c1e1b7c49288570aee09144cb81df04790b4e2e289aa82ff26dc0bf89bb04461b9c18282d309b6136419e833f131e0e4c3e68fcd06db1a446a3433f935600c42e289c6867b26ac0bf89bb060a00c44e3833d1f950b4e0bf89bb0dce088c3b486c70d1a0b4c4df433d872617144c742d38e0e270a01ac9a7006230944e3403182fe26ec37187610062268c5e48031134626ac4d9817f13761b8c3b08433067d00c64d5817f137600cc018803506da266c16989b30b86263c358899705ca0d7419e8881191a207449b8dbd0f8e272c3188bf30e8a16e21b6c17f13761b8c4d587611e6a263c16985c313650b4e0bf87f1137505fe0bf89aa84df24944d2417f85a6272c0bf87c702fe0b4c4e5875f04de1de20bfc9c706da05fa169c03505a626bc2bc80310c7216e45de893713aa1c544e1417f86ee271c1c189c305a626bc2bc8031006a1f4c3e389cb1b3e05fc4de438386ee271c16989af0af209bc0198031006a26dc60a88fb103a1de42dc875f0c72272a1bbc2d3135e15e40188035184a269c2e089b306ee23ec40e85b90c722f644e54377806600d460a89b685a70b4c4e383770b8226ca1bbc2d3138e0db405a89cb006600d44e187150d5a309425a89a7124a24e476a89b71346335c7d588411622264c4cb899f0b2e266a1b6c6d513850b4e35182d306531f4c76f42d3816a272c4d9863105a623145de84b5126e0ca44e1433f8b86263a194c033006a1c5465386ae85a702d44e589b30c6209bc01880350b721d143a685c3131e3d944cd8f8b139600cc01889a317be10948a4426f93860b4c4cb826f138e0ca47a889b2865300d401986cd136e305425a893911f62074169899704de271c3518031065216e42e1862b131e14a44d743298e8a15e44d780b51cea272a169c26f138e1b340198035136e305447e88590dd226dc3668033005e264c80f857706ee151c4d1898f067e266a137c6cd0d4600cc01880350eda01b44d7857904de265c2de85c10b8a269c4d9898f136e305447d84b5103a24942dc86290c72272c3b686a313861bac7d589a303661f441d2824b13e20b6c27e426f8d461db42de85c10b8a269c4d9898f0dd6081606988950456010c1cf81ab1bc60be47c6811883df1d4c30e89710b4219e402f80d11efd02961c5875b0ea61d5c2e380a5054104762dd8aa681132a942fd8ab8810f25dc553408585f2088c7f183871fba351c6ac8326810711541eb87950f921f1c139879b00cb33f4580406383523db469a4061890e097c130821d1f4d012e35e891280933b445364047810a0474503808313a607bc02389ef1f1602043088049139e0b4c61b82191f822ccc3d89141019101264f5811d140e011c4f781ef169a1f4c102404793d604745038089139e011c50580170409011e501806100c601240328047009602140438e2c8113280c030806300920194023804b010a38b40448a0b010f021c36789f681130474503808313a61d7c3e38c00810f27ac030806300920194023804b010a38b404380890d7508162e189f283df279c4f581ef07d2047450380830fa609ba0f7c40913cd021604189d3023a281c6ab81ef0106274c08e8a07010e02141ad83a107560e9c1ca89d7139e278c4ed842505ca11d444d8c8d0e6a27aa0f7c08313a604745038a0b002e27cc3e3878106510476024804b00c2018c03280471e96047436d8a02823b280c08e8049009601840318065008e3d2c3b789290fee24745988925096a0db4387870713fe0e644fd83b114160e144f1811d03de276c1028201141627e44ef83fb0e1e1a3437f8273004e0e0a1d8c205040207bc4ed811d010e) (ReplayFast.packedGroup 6 0x131c09f8d2a816f04fc1ec8ea30a1e233405b805e827b0d541a9820102790586396872b0f1504d613d9166824f21540a085f4823b2b7456190990c5602d456840c19b4a29147958a768123170c56a404582c21bfa00dc75f003603046cf813501e21d8c3b080450e8e1d2c17282ed00a601d474d8a5114aa3a043d189371906170c50880910faa0ea47c487830d9a451a048c135008a0bb4029807505ca29440608a55024e04d402282ed00a601d4172875f0036030474d8a5514a203c43b08a5d0ec606843748a530b86284402183ab0ea6330c52b807908fe080416f40458ebe006c0608d9f026a03c43b18761008a368c3c3807515962adc5298acf0e2a024418f8a951abe3e4c49b8c8d19062e2c56485b11255024600d875f01e201143c38ab70182047472c40458ebe006c0608d9f01e21d8c3b08275196624dc0228485012220520ceced700ab03c46cf8cb3126e323424280550376037440a80a301e206740d0866b0cfa1a2a0ddcb350b762a442128dae80ab03c455c8abd154a2a4c5608a510b9210945c580551436037451b819d875606ea048c7610c9e03043b0917d0182191a022c76304ea1d7c00d80c11b3e03c43b08cb3126e32340488075033a01143b98abc833b1d543a98f1d107e3ab2022c0c10ec60112048c76304ea1d7c00d80c11b3e03c43b08cb3127a1fdc49a8887126e21c409a819d102a02444b28ab9156e2af45498a51122e1a2433e842506ba0a2423d85970a4a17f42ea40918ec61d7c00d80c11b3e03c43b08cb3126e04d40ce88150122109433a8d2481231d8c3af801b0182367c0788761196624dc09a819d102a163c49e87f7191a21c449a8b15066625b456b8a55152e2cd41a0809106ba0154073881f05120b74637831507de0312199c8150ebe030400d8d9f026a03c43b684790666040c42e895c8667205464688710ebe030400d8d9f026a1d84199834115362e2c073854515c10d065de8c8d0d121a1c22080e7068216e223cc7611da50cce199835d08f10cce048858f110e0ce419d81c901d2039c19984798cea2a6a199c81f051211ec19980c506260c541f18563159617f414185d5025e127c23c88348ac72ce416e419d996624f43fb893b11c624dc6468871126a0e540ce8579152a357c2d58b8a833b259455c8ab7157a2a4c56089170b0210945028b8b06ba1c541078289088211e4416847b0666158c2fe88dd1b0a0674076447b87de11ea13ac01b0faa09d45e58484872b29442bc8a5284eb359c060875f0036367c09a80f100a61a1400d80c10d721adc18f875f1b3e03c43b187610d761c54556827507291aee4698aec84eb09d435cc7d5026a1d7c078842f17a6014a35bc75f003603046cf80f11ece1eb413a8761063e1abe6a08aac84eb1f5406081350ec2193c5bf858f1da609d48c28d3d1d69193e4488abc84eb450c49b8c8d06be2ce48bb413d882e193a060c0c10fb246247248ca881831d7c0788c35003603045538787026a2a4413a86af0fa63d445588a4f00aa217451a8d3d0d490306357801b026a1d7c0788763027a2a5455b8d5f0fa62b3c7a88a5300aa28e469e8a1d01820f84504413d8ebe1d8c09e834b1b3119d633e8a9889bb1104199413d827a19d4560413d9ea21f4c3af80f10f0e1abc00d8c35090a1d8c3b087150f4a24dc4388f0114123d8c09e83e1102a34f433e84dc8d5f006c61a81350ebe03c43b08aad0d5e288c05187d31a7a2b843458f5114b11abe3b085bf15791ab61a580528d1712144ba8acb131a2ab454d8a3f0f0e080a0d0c1a114a519ae5708a99147a015452b465f8cfa3c7a32ac9370e9623da327d0ff00dd011e02388508c33011c327402f805e011c6c84147808e051a03bc02f008e01da307c047005e27721f3c04707cd14c60238530869300bc023834889ff00bc27f40bb808e02ea101c047005e080a302c02f008e227a2f3c02f1045177e0178d368b9b00bc6ef4597808e00bc32f41e5808e07922c3c047164d0036023802f00190b3e0178047059d15fe02386048aef011c0178b428857011c017842a8a8f00bc0238de68a8b00bc76043f3808e0fca294c02f0afd1406023802f1c6513f601780470fc5134e0238e70895700bc46d449d805e011c3d0448b805e1fa2003c02f000d11e601787e688cb00bc3f04443805e1f92220c02f0a0110e60178047164510d60178047102510ce023802f101d102601780470fd9101e0178047101101ae017804700d50fa602387ea809f011c02743c1808e201a1d8c047168d0cce023880285bb00bc3ee401b8ec20ca43b0805705ba39e40238f8b0ec2015c16e8081026a1d7c07887630ea6006c3088b33076202e40298f631b32443410c878920b6145413f8ec7126e24f42f88871191a1fdc314810906760ce4835854b0caa05b44a8866a80373e2c3b0805705ba1d7c07887630762014c6cc878920b6006c02981350ebe1d8c3b08753126e24d44388c8d12460ccc2038f3e87631d8402b83e907810b763a9860f17f10b3654b849d152504d63af80f10ec61d841668a750e2a04d402982dd00ae3e2c1948d13127a1fdc1d8838380a63e2c7588a4917ea08648a642dd8ec629a43af80f114d618e43b0813500a60e0c49a8f0f059a29bc33e84650ec60b747a88a6c85bb1d8c534875f01e229ac31c8761026a))) (q (ReplayFast.packedGroup 6 0xa451b800915260dfc3b68b011372037c01989b5134a247c5ff8bfd006a259425b84c1206a2aec08681e713223d043508a7f21fa33f433d8e1880673c74731803101a63a9c85f89950b4605ac0fa84c500bd00263b68b0101be26e400489b50a6a00ca004cabb0eda00245608029006a2c0451b83791c1e247c5fe8707157e2ffc0f3830d08ce037c4b28119096e130474a86a1019a2af43a5870916ae039405d4119861a037c2d189c901720c5418c915907c210ec6c68b8519d205140534009958200a401a8a370eda2c044dc80f300120e3c0d48445023621dc1a7803f136a08041bc89a5124a215c12281e715750026549876d13722b040148035146e2c0406f89651576043408c89b51e3a398c0188ea70b461e44004411999ae247c5ff80df0e0e264455f8a7f0602113c2d08d4519f9043666b892510ae247c5ff837f0eda26e407e8b010172034c4da81e713221c2c18c83ef01ef1c2430c40298eda26e45808393008600a43738ac1157a2aec07b816d138203cc633811b0232080410d81a901a6032454989b5092e0dd480e8cff0e2e1c6434484d081ef0a3c3b68b0101be168c147802915761b9c55e810d039e1db458080df1372034c4da829500860e4c2cf862319fa03dc0ab87ae852b034c55d8ac10086037c54981b91f562c7448f89290e422ffc43587f70b3e188c67e82951f9a03de5608707157e1a4c69184f109ae3e1c07b42d785ae000c26b8d650a92153c380896a852b2a4c1c98303043607c460d8fd703ba1e643a88811021629fc26584171d890a3e5608abb021a073c3b689b900860e4c58084c50982017c14a80c9043607c412b828f0f3225aa14ac39302323b3c0ab8fcc805304343b68b0101be26e40148294821b1db44dc8b0101a204340b28f40852b010c1c981f90006087c12c805f098a13e4299859e80531db44dc804307262c044e080f31c7e319c08d8119157a080410d81a901a62aec0648a93136a13041ba802909e907e6021839303f2017c67a84c104b2086c7e68b6684b3097414a825e83f313142b384f8839f1db44dc8b0100860e4c3088b3319d2028426284c100be032423c879a821b0e4c6a840a582a614c2043cac9159e112c56786c11472096454a82d1021a005c56387c71592021c5df8fc50f2a294c02983e103ce0dc40fc82e71cda287420c8de914d5021e08687c70f2a0f8456786c11472096454a82d1021a005c3e3801b1bf22dcc2f28acb010e294c03a87f900a624cc5358f7519960292043cac9021a1f1c00b8df916e61794565867d07c22b3c12c8a95039e1b0451c81e7072229ac6f4808687230dc416882e516ca39b420b868684b3043400b8ac70aea3e420e7c6c104b22b3a086c1cf021a282456341cf839e04340138ac6839f0f840e78053021a2b1c3608a3915922a5423b8a6b159e0e44332447787c2073c0788edb152a014c0868ac70d8228e45648acf1fde0b4450e837d08de0e4644d887113223d44529426780360e445f0843b04ce36320e7c10d06962b1a086c0f10d8228e45648db1154e073c3a180fb1b460c7c5678075152a096452981e708ee2b2c8a78a6b0602195408684b7098a1a847e088e90f362e7c67e80d9082e351223bcda300ea03ec7e2831f0d8223e423b8cfd0f2209cc76683a105c207ec1f241cf839e2b3a16cc71b0871073e6d88aa7063e36c45538ac9152a073c53582d90bbe195432588f9159619f43608a39159201d452981e704b203c456587150e0e1e8c56689370c76043232ac65d1b3d0b663608a3906fa0dc450e8a5305b237a22efc0f11db6014c0e78a6b0d8228e454a82d104b22b244b4865515961c543918841127224f448687f70e821c2c2ef465581e23b6c02986c114722a541688ac9193632f452941cf8d8203c41978a39152a0d9432a8ac9084a1c1c566868d05a236c455386cf19fa1b4c6b6846f143a0f8435880bf1ef609cc7668d1d05c2073c1f246cf8d8203c451c8a9506ca109436786d3912e2e7c5f98ab68d9f2a543608a3905a23ba235dc4330a6111de56786c114d628e45648da300ea1aec5298a9503ce0b4423b46bb8eda1aea360c6c1143a1b161d586bc8d832adc2e18ac70fa6006c5a846bd8036347a32acacb0e2a28e436b8a6b1abe082c4bf86550f491aee6b38ad083f32a541f18a39195607e235cc01b0f261e540b58d03082a37e4149830b0399195e66586568d6f10d442582128d172d148234689915a10d233ac6750e56076a1cdc303073501ce03989451f051a1e38787151a9203c233ad04908c119ae6f7907a8c8f006c3fc82d980620b622fec10b0b4d16ae0698cfd0f2216aa07cc0f901b516c617c8b6a8b570e7c80743e58f360a6c67e4207a10a35c44a48a17143a283c10082070cca0b4436183e50e1e177c3894597a1f6458a2b1d17f14a1038e50f8ab914da038c59a45458036042400190d51ba5146e029841f11be2d52285c0d3073e010c78e8fad023107ce3ad81f2898f131c36e899c898f290c3698aec88af1da436141db88ae076a23cc21b18350d0634a870286670bf474742dd86020b7400142df831a05741e38f36834737ac51040b7816e160c308850b03450b76227891884eb2bd452d836314e502de09f80b70c22310a05bc2750612160c0ca8193098e02dc0d142758b060c2403d851b032a) (q (ReplayFast.packedGroup 6 0x2a61bc80a8806b00242e08035026d02863ab85a080cb15e472d888a806b019400485c10eda2c0451d803515aa26e4021800b02222b5c33e80a10b4e33a42cf80d1158e15bc02f879b1cb605148ab8415111615d449a8d9f097d05162c280db04f6335462b852b0233137c6b540a1801217043b68b01147600d456a811115ae19f4032800b136a26e4262805f01a202842d08ac70ade396c0778a9715b63ea47e18a8281df0e9407741118eda2c0403280090b8228ec01a8ad5001626e4373868d0222131402f80d101421684563875301b6396c1bb821d034e1b0c6a88adb0e1e1c941ad86db1816367c3f941118d1a1b9c02185a70b3e13e406880db00be1e6c10e852b19aa1e4c6a98415090e096a07cc3931f9a0d52076c0db0b41019600485c114761db45808065016a017473b4083883e3c7a032c76d00121704580803515aa26e4041806515b1020e02e879b05261e6406d859f0b4213040644065801217044654035801217043b68b01137200d41d2839314da01943088ac71cb615e456a800b136a0b941ad80831112226c07c880d123a03b207ccac71cb6017454b80430cf619f433f8ad715b21b9c56d8821162e130470c891f039a2a0c4338bff05263b12041c92101d900d63b68b0119fa020c3b68b01137200d400589b50012170416d8adb01f22b5c088895915aa2b1c2bc8e5b028a04645364145881a00242e08ac70af219f456d82db0eda26e4021800b136a05146058d9f0e2a11fc67382011506095c180843b1a5d05163e58e2682332b5c33e82e506c62c82088c04316ea01f40fc811081f32b6c16d805d00861b9c7db90c310422b5414881f10982018c00184db09ee15242a787011681020e3b68b01137200d4021800b136a00242e08a9706ea3b3c2ce806501f2046c0dc807b00ba1db456d88210ada1b34373895909e21dbc56a8ad7158e132448f89250cfa15e472d8cff096a222c1008c1712560b8c8ab8c1b16d2020c56f40f98eda26e40218b01006a3b3c2ce806500ba02e400589b50012170454b837501ba03e456d88210d9a1b9c4ac876f15aa2b5c5638721123e249448e867d0af2396c25a8b31111604641719157052e0ac41ee411986ea098412b86e704022b5c60987f50cfa3ea456f8a6d15063f0460740f98eda002c4da83750012170458081df05220a6456a8c370e4203e418a82e307ba455a07ccbff123e03b658b8ada80cb1db4032403581a205946a8400b801217043b689b91602002c51d803380860e7c01c80350a15002e3b68b011372034c11b800b006603b407c85a681db1db458089b9001600c45b58093898a31fa005c76d160226e4069800b0053169c26290f680171db44dc8b0101a6002c07c85a2801700242e0876d13720b4c11b85ed1602034c01884b7098a130456a86df18fe2ccc67e832b0522077c274867b0cfe073456c40098eda26e458080df0012002c4da803105a6034c2d184c5098200a201ace0505fd00a655d80df01a6168c25b8f1d18fe2ccc67e832b205a077c1488a3717261b7c48f8bfd0d4219ec0e68e6e801729a406f830d05ca0d8c55d800b146e046436f81e70172259c59980291e8238a467e867b1cde386453f80e507c615d4549400b805229a41b18abb028a2b0458b891f17fa1b6c25b804301fa002c7a08035157a193c35080ed03be080467e8093074a260a0a2c0b9001503b61b186d10ede24745988925096a0b94355901d06721fd46a1854302f6334c4158434806b33f4373804314d22aec02c803504b20e945608093952613045348363162e24744948b310fee03b413580dd20422e2c3098417012503b65498059033206e40c381831892024e53f83091d4500d602184c105ca0d8c55d8201043a2b043838b17157e247459881448017010c26084c5096e2ae453482e506c62aec07e800b006a2af456086db0e0e2c5c0498285157e247c48e805f0d1a2ff45ff8b311982077c635859d01da080410e814586721fd420b80dd224e045403181891526404c6668ac481db010c12e83a515260f8c53f90fd1c31024e06886251e8100d655c82e506c62aec368867d0d4603f40058043098a037c4b28ac1094601ec29c876f050a247c48e83e117fe2d4c59881e903be1c243cd86250b3a33f4893814501ba14c41d883e906761404447842b07e1002e26084c515760d8c17280df12ca1db436686e712b22b0455e864f156e1c1c58d8285157e247c48e892712520f845ff8b531662238c3fb81e90016077c384879b0bf233f40a28531078214a401a888b1c321dd453f403592ca1c241f4888f104e0f8417287590d2a024c22089170eea29fc1f8815701da00d462683d682af0b9431781710cc61cfc27f414587de0fac5498a7f006a1a2a014c0df00521d443ac90351ade1a543d7402994d20b941b18abb01be168c05c81190086167c01484f919ea0d1a08cca3701531b7c0f38bb080531b3406f85a30172167c53482e506c62aec3b6876f050a247c5ff831503be079c51b8cfd0dce010c1f08ac1061a00a43ca8119061202a453f81d507c62a4a08cc04322aa00d414d825505ae02ec4e083da8177060c0c5811a806b09cc4b5402987c22b043ae876b0f2a2d6c3e58a9307c629fc7bd896a80132b040148a3700122a4c3b68b0101be00d44b280bb0b46043455d40bb9582) (ReplayFast.packedGroup 6 0x32a43cd40d9810e2b44569876f123a2e7c63680d9159a31f4565415d8ab60e0c0ae816b15a6070e0138a95174a3c040c7ca53012e2a020b5c15d0e1e18a40138a95010e2b440c78a3906fe2b3c370879f0fe63c040b5418f8e1e021c5688629004e2a540c78805126e24846418a81012e294c3cf8ac9038629ac7f182f9070e2b2c368806f04020e441a841c3810e2b440138a950f7a2c420c7cf0102bb009c54a808715a21ed4333836302d605741ba8c2914a505763da836315a62c4c0b587470ab61c3c3148027152a0cac48f891d17fe2e7c7c98a6b06020e440ae81c3000628e40c7888d17c60f84529831103ce2b221c8c76920920e9a1b1c70f010e2b443da8ad30c52156c0138a95063a0e9c39d8391010e2b441b4837f07020d8a1c8c7bd0fe50e0e1618c3086c729ac51c836314390de62be888a86c7088c63343498ece11620d8c7d7168a1e5c24681b112f10cf62b58b44866f10f421f432b810e2b443de876e8653034c159430b81b62f440ad422b810e2b441bf8369070228e45358a1d05f208aa160c087118e2b42153c67d15910a261eb826787be1014390415d86020af4160866907ae05741ac41c38e1e0c04314855b0f463fcc0e1831d0e75070e2ad82230e5232bc1ac41518f921d9c625846d015a1f0c3988cb0812f025c098830b156d04c6043800915a1025e0438ad104ce247c5ff8c4706ea0b9c1f1831312521fdc4358acf08e211bc0e182cb0f1a2b240a883e305ce25a41448269077205bc04b8131053f20bc298428992d207b642d853083870f8c0438ad106ea099c49487f708e20b9c48f8bff062605445678d970512311c43583bb2152070c0b7809703da0a7a133cacf010e2b441ba8179962e2b220a7c3e305ce226c44c887110d60c4c1dd90a9054e05e404b814f04cd0c2e1da84671db62b4c0438ad117b20bfa181c65d00110bfe2de8aa684730c1c8b541c58e061bfc82485551dc1032e06d859f0b421314065805e82b7036c4c241118c220444184873c828b2c3c65840658f8e36f2024c065142602ac02441118c220712032c01b02b629240a28a65022201943bb8bac82b7191c0ad4145822201943bb86bd028a01960ad801b00ca1dfa0a2c1110eee28bc53781e714ea0b443e38a790fa629b47af815b19ba29c401f8ef1211a021a01fc67d0e2a1b7449b893911da308c641890d0d4209244958741096e00fc690411182b63f140ad8b4d1b7a29c400d8a6f0cfa1fe45248c01145e079c6eb8a650ef229d405586cd14c640244c8830b10e61e4c35c8b5d02221d5c0a241d58e12151a0e6c4bb09720d2438581cc82b7299c0558c4f14d9019600d8d1900ca18440ad40658756006c5ac8a7914de403453a80650e1e1c54538868d03a9019600d8779074629241d58a2f16b229bc5358a750dba079c1ad823907c21e441ce893710e23a0c0328318847329bc806879b0222036c00d8b5914f2346465b8a6b07460ea453283ab145e29bc8068a750dba0b4453482390e261a34072855f0eba014c479830882b7160c2d080b507560e8c1ad801b010230dc1f081c501920efc7b183831806056a11cca75015629b400d87790efe2d643ea83a3075629e45328a49145e2f9402982ff0472021a17fca6914e229d45178a7912aa3bc449b8a6f03ce16ec00642d78a2e1a342c1842d1b0e1f3a169c2f913b10ae63b38cdb17990ab60ed87c28467410c58642118422108419c401f803e008c124411b8bc21e6a04ac095067503ce0d580f3023508c61188233058244f214bc7251a350a562dd864e851f025c0a7812e851b028c76b4267826220c421c41a1a0020fec13340ab8fa6006c3f88d190efa1ba405587f907523fbc00b80f10652068400b80f11cc21ab2055c26f00fe420400d8d190dd21f4c3be87f10652005c078834b015509be01387d300361df468c86e91ea20eb212ec67d1781096e00d870f066e0bf2122c2c9055a10e209ac21b026906960d28407107908b65448df683f3054c027c565009e22f20fac5190e0107a6624887913a1075636181cf8dfe0ae4116415d82ba1c820e6c0bd018613720d3c01b17dd060e02b85831ee905ee2458b4882e318c431580f1016a021a080c40b0aea202c5e5831f05f630dc8208cfd04e63514080848107f2250a0b5cdc11b462a3a077c0d101dd055e1148417021504360218f1681ef068c1628707157e1714512400b921e002600485c100162b52032c0b911dd002e08680090b8200d411b800b0eda2c044da837903ce0cf448f8bff0622019454183e301ca15d454b4065801217043b6800b136a00d41bc833d123e043458080a901722ccc56380650cf6079c5ff831102aa24745cf892510ae2b6c11b89b92072148c4b680fd076a055c2ba8a971c2e03da0abc0090b821db45808b33158e396c6058d9f0636375438780db1ef60a32086c0090b822b6c01a823700161db458089b506f205ac0f3852312da2c0c3a3874b0e9a455c3508709096e055c674849b158e0cf448f8887021a367c5c39040821b1db458080090b822b6c01a8237001626d41bc816b2072079c291874b22ae1a8425b8ce905ca29b44b685750ece2a5c3df810d0b4d05ae56d8b5d04dd055e3a582e905d61a84003904a8293188c67e86111f82052440841458d4212dc3d741118c4633f430882710f31))))) (q (q (q (ReplayFast.packedGroup 6 0x1c69c85d4800f320c0068dc7097a0b446c585250a0622d44508007025210e410482ae801b2a4451a8a4f15562a940f3800c815b1f540d04023810202ac07d80590af2413c44582e500921db4173816b015a367c0b18baf126e320c17482e3030e05cc2378023082e101440d83d882e701241b890d31b25008e07d808100b215e4827888b05ca01243b682e702d602b40b180ab1b3e2ebc49b8c8305d2061c0b9846f02f2109c04c892b04f900860108023063105ce3b680ad02c6413c17e80fb01020c0400d818708de105c2138289013205cc1ac418785960b4404c892b21a628f20bcc07d060201d40b781790f363f0400d81d3078a0d441cb8187056505e600d817882df006c00c85851ffe34fa03ec081015602b46cf80fb0eda058c7e28baf1276238c49c890d126a221c49b88ed0faa194c399805905fa0c0403a801b0bf21e44312811b01b634fc34b84af0966063c15d82dd0a7215742af90d30ffe3cd419186cd0e82211481c86c90af2198c38487070bb22f0c54e816f00f9063e02c811f0bb215e481a40ad80361f1c05641878036035c04681798d2e34fa0b5c0531519058e0788afc82bb33f4065415b9e1a1c0c37f8b790aaa19da0aac3ef062502a60f380a906220554298409989a60bac1bc40958132025204ec2f918fe2eac32c400197da0bb404e8001093905363cd8c2f029309cc67e413185d6110a08dc625029102fe392913c801f111c3e5800f03260ae202cc0590261025e1398ca8810f07dc71a40598582016203ec14d059d01665538059159602fc567808715a2009c54a8a6b06d22c6c48e8b3102362b4c0ad8ab700fa2a0404b8c5519f2294c50e8205147101f63878711159a01f40ae845508a6000c2b48eeb00fa057422a80270f660a2c0f7415da27a3c44139861d0195056e153808715a21b540138a9506d22c6c49284b5092232542648a39156e229c2678969010e2b440138a9506d22c6c48e8b3115a62adc2bb8a810b8a287402188b703f9046e0438ad1152a29ac1b48b1b123a2cc436a8d5f0e2a2e8c74487430e8e124419d85b7156d02fe02c8aa7159e192c5658acf023618740678bd901962b4c3cd8695017e2a046148fc1080a09ec66a84c50dfe07142aa85a703ba35dc39d80d703fe03647fd40bf810e2b440138a950f12107c05f411b804e2a5402e861b0f3643dc201818e8197036c28980ca817f025c1158ba280b3046c3b48aa7159201f40138a95010e2b44567815b0c36033c0ae8a3906fe383c168891d12522e7c3fb816b02c60164087869118522a0476d884108ea1c3c0cc86cb09ca19ca02ccacf0ed22b2405f8707159a1a344ec80db047209ec59781ff00b231e20b5c08715a20dfc5648e0f124a215c100822917aa043c0f38a5282c7021c5688027152a2b3c1bf8e0f123a2e7c492890d0ed201f40b18e8710821c1c2af8a81159a19cc3468ecd030a14820aec61b019e009c54a86e704460574540809714a6043c7f1838706d9058e3878e530c41057611186e70c36033c3b4807d004e243c7e08591098a15ac0c28d3102c5056e03e8ad30ed21f2460482ac82372a9c5648027152a021c5688a6b06d2056c3738acf14722c5c494815d0fee105c08d415b954e056c0b58ace8237046c8058ad307c2327a0b5c08715a2009c54a8ac914d60da458b891d173e186c20b807d17ae2b4c1ab8ef7159a1e6c7668fc108c6061c2c8415b954e056c51c815d810e2b440138a9514d60da4564807d159e2c5c49487f702362b4c3b289868237009c54a808715a2186c6af811a82b7021c5688027152a29ac1b48ac9159e2c5c48e8b3117b22b4c6af815b01ba40844e88b8b15022f8c529415b82b63f140b5415b810e2b440138a9502b62b3c6af8ac914d60da458b891d173e3bdc566868d12521fdc48f886b0c3615ac2b4807d0cde31ac23782c702ba376c11382210e52043c31e823a82bb065c08f8d151f862a020adc08715a2009c54a8a6b06d22b2403e861b0ce619c456781990f922c5c56989291abe1fdc6358470821f036c289815a80fb01f456987c9038501f65678629004e2a540438ad102f22b2c38a86d51d1229ac087808715a205e45658ab7159e1c5436a82ff010e2b440138a9500fa0574314861b019e167c56484c10e0e2b340ca8a811b46025c3f9822b8456294a0cad13d1a8a032a087c08715a205e45658ab70c522b3c38a86d50f3e0c740138a9500fa05743ab87530eb6099c55380db0b0a35ec7448a6b021e08040e990570dfe2b32087c35906a2064c07a8f59021e0e4c2a686eb09ed05e60438ad1159e2adc0ae8179032a0bfc195c7530eae036c10e886e84cf021c2de8ad0832b009c54a807d04ce021c5688ab702ba18a451c89a5123a2e7c57f8c6d15022b3489e819482f3009c54a807d04ce05e45674267810e2b441b4837f06ea29ac51c8fe314a505e60438ad1156e18a40bc891d173e31b456682ff004e2a543148b9f15fe2a040ae868d1ef632a489e8ab721e229ac6af8ff11e5228743d880c882f3021c0bc8ad0832b036c17f40d98602099c33b407d832a036403e865b01b21ee4229816b804e2a545408097227e294a06cc195082e009c6588ddb1a02118c2a98acf0602021c568815d0c5205ac3de80d882d7009c54a808715a20d6c1bf83751472294c200832503ee) (ReplayFast.packedGroup 6 0x188c3c9800700921f1c07880fb05fa020402c80ab00fa01d46b381370c5a1e8c49e87f707c2006c04480a30efe41841ad842508de1b241688d7c811b0b942e6407d91d63ec402a8a01186a01f4044c00700921f1c078800d05fa020407d8561126e3234071856305ca01647328fbf0af2170c40a867f144901f67e2805580aa359c0068d0b00fa001c02480f1001a01d413680590ae60ed43b680890bf618b404d8f76811302ac146800d207101f6006903680ab02ac3e38bf0801b02ac6b38075001a09b402c80070092029c03e85f90f361e4c1f087c701e21e1c046842517be2c5449e87f700aa324423782d1147617ec51a405581e201643c38049011a2f7c49e87f7126e3234438842501122954071826505ca31bc1ae8055075608040ef846f0dca3d52044c059011201240788787011a2f7c49b8c8d0376006c2fd8e070d49023654885fb152d01f6053800d1ace01d403e81590f261f1c078826d090a01640038049076a006c3b68f9901362d8a03ec00d04da01f404687c70c1238342f2408d811a029c006826d090a01640038049076a1db4078809b001a359c7cc409b8f0e0b941ae8bdf10ba0cb46498937126a040c0e48871110e17642ea809b02ee127c2218833051e0554097408d801a01d46e7407d801a09b46b38075000e373c02482e500fa1f1c3ca83e10119029e006826d003618a46cf8ce30f8e05843e1408d8d6a01241728485003601f43e380a715222aac0468a3480fb1a8c03e40a780920b94351848500fa1ad46e58049003612f46e3808d8cfa3da4275407d80b203c43c3819d00910036003800d00fa1c3c046856f0b06016406d88cd023e30d418f8ff501e217fc66a87870ac213ec4328934811b01f4006801b015a0c241a286f707ae307c00d83bf011a02b40538344815b023400d8d6f07aa1a4c38184a509f60efc056811f186a167c02c807d0e1e17e47fa80f11b3e1e1c2ed8f090f45023600d800d00fa02dc6b780cb011a03b42d140d981b23f12076c4c3015e017a046c01b001a01f405b80cb1ade0bec076808c815b02b459d40ed9f8a1ec406cc79119fa09cc1ed40cb8036003403e80b70982272205bc309193a0d12057c75906121294877407da27a01f413980cb029201f2053c0a7014102b613c8273016e3f1c7d780030aa63ae409383d50a3d01f6006913d003601f40568d6f014e0f7a056c0ad227a036c3ac83090cc21c12056c00d015e3f04617407d815a01f4057c52f0e0101f600680ad122201f2056d13d01d901f689e80db003601f41a28b1f0b4501f6006805f0eb23512006c007003600341e883d3031a35bc0568141014e34fc18f807d01423fd431183ff03e902b600d800d07a235bc1e983bf0d2a160c143858a801b006c0068075015a0efc34a827b015e1e6466a913d20ea315c296852b04a61cec06c87b70329036600d821d0dca1dfc12881c2815f09ec1d040ad803602b46b783cf07861a4c18f8075001a016420b800700920ed461a8ff51b3e2c5407883ff0f0e1e9c49a893d110e1fdc3cd85f920ea1c0c00184fb02da17542ed85790b020e5455c896515762a4c1ae847b053e04ba056c31f01b601d4006841700360c241a280af0df60f741f0801b01b60d14346867b00b2001c0248c351f8a3fd47e0879101e214b4056878720b6169413f864d126e02e42b188711e7102be057915d19fa1e6c1e28700815f006c06d83450d1a0c7c003807d08aa412203ecf5d047d003600d8583077e0442003c007001a01f430880ae80fb0204006c00d1fea001a006c00700fa003406c801b060234fc3478179015b036c2fb400d800e18942fc80ab1b3e01f447c82fd00360c0406c8d3f0d1e02b402c80f10f0e40d42bc831b126a221c2ec811f001a06e40bc83971f9a032408b4179800e01f447c816f015604dc2e1903482df40cc4e2407d81b2001c00d83011a7e02b403a90d303f605740bc869700fa05ba0bcc40304e60a6c2cb82e081b3001c0bc82810d2223e40c9801b0dc61ce422e844d125e036448a4179a1a6064c0038301023601d405580f100b2065409b862d02f106560e18b2f0f3505e60c980ad00ea065459781c31a16064c03a8195165e070c00d81a102f23a120e1c695047106861808405078e1c841ac4179832601d40bc8695125a2cbc11c417980ea02ac02c80f10f0e0c045d78137127a1fdc0ca83e1080a05e41ef84171eee35841b88e1b138905e60bc8006832b001c180811b0f35064e0558059000e0c0400d82010452075c0e9821b0eba17fc0e2818f01e21e1c82c90311e2a11fc83f418f898e2b9457086d71479061e18089d8800f02ac0038137000e40dc00386b502e716ec422400d80f601e416e4007800e3d9409440078dc602ac86980070d2a1a4c006877705aa3f3476b412981563b5a006c0ab1a75001e869826d01560c0400d875d1996001c15083971dad001e1368ccb015602c425684a7000e00341cb8e430eee3e0c278879300f60d1a003c26d199602c422780071bd23e0a006d0d304da0c0414488a904f208ba003c26d00b21f1c07887870156367c66580b1092e434c36686ed090a02b403a8417089e113482d8f83000624dc49a893d064614e447688871786182400680070bb217741418603069a140c4588530800f1c5429c84170f0e1bb462b8263078a)) (q (ReplayFast.packedGroup 6 0x34011407380b202d40b14011a1a6004202ac789083e380a008c0111bd20034055800700aa014a008c073001a001c0298c5300fa004429f8a9b149a28cc1738057016a01643e38579153219f40f3874f0f2a2ed4639401180fa01d4006917f00ea01f40b88073010200442e18a0e810301d4003805301e2441c700851a802301f4039800700a602d402c878f0af202045118011144102062e1807480fb003403a800700a6294450d8a93146e2b041f18e13113621c4638407380ca015e003805301560394006c0570c8e015c00680a300ea05cc02b800d2276028a038c0b500b1015e02b807d15c201f4006907e80af01c402b805880e3003404040578036015c0d38129180a30ac36687c7001a0bf41c5807d209e03ec03a800701e218b44e6893719061aa41008b8300e2064407a807280af006c5f7800d1d0a01240038053001a015c20c87bb153a1c1c37a405792fa001c029804905da003403e8b3910fe12d482782fd031e3252006c00d00ae04a2006c05700fa001c00d8bef001a0e2c602808b00e61d5c1cd81d3044a1bfc33a8bdb01ea1f1c824400d80ae006c5f7897d00fa02ac0038053177e1f1c0788d990f12003482d408b80362fbc03e8f70801b323c006405780ae006c3e387f880af006c703807d000e006c02b81830c8e3dc432b875712be25147f6807080af001c024807d00a603c405580750c8e028c02b84851b3e1a1414a808b155901f63b6807d00ca058a03ec07d11d628dc5498075158202ac003805300361e7c20f80a507160be43588a1b127e023c6b68d9f112e2e7c3d482fd0d1a34fc2e48aa4814b01f44758a37014a1ac450d40a5952601d4560800700a601241b2841f05a21e7c00d8d6d1b8a226c44b8059191a2e7c0408c3916521a34100870f1d8501f6358807c811f2c64169808080fb04a403e80ab0b06006c040868d0eba378c30882d680fb023c02480070d6201d40298bbf0f8e03c46cc8335126e32342c4808f009201d40038053066a24dc2e1893d0fee323403e868d0d62006c5f786e312fa1dc4103408f80fa1a34358801b05f224fc3ce407d8d6201d42e1816e80eb01f404787c7177e02ac70f8074811f023c03e838b009202ac56d800700a601d407e8ab909e6323449b886701e21e246bc8b291752416c6cf870f0d1a409473c8ed680fb02ac03e800700a603940558a9700fa01d455c8adb14760df405a80590af2001c029878f14aa0f8c8ab82d115aa079c3838e6d15b2105c3e38ebf00222b5a047c0ab15b602ac56a808f01e22ae40038053152e107c3c4807500fa28ec1be896d05a2029c6d68bed1a1e10cc056889b014902b6055808f01e2001c0298789152e107c55c80a70f4e367c03e8a3b15aa1c1c56c905b0d1a18a4420870f00ea03f44388c8d132213cc52a8d070b8d029e03e80ab0d662a5c51d800700a6023c07882d115aa2ae420f807506fa03f400d8937127a308c4388c8d0fee2644279846f14aa0f841778c5d03be09041008b8312820e6c882407385f2006c4ca80730541023e00d8eb280fb434c03e80ab157201d407e800700a6219c2798c8d126e023c078878920b5023e03e800700a602d402c878f01562a5c03a804906ce0bb44338ad715722b5433e844880fb006c3728b5901562ae4078800700a62a5c20f878900ea03f456d807d175224dc64684e709e501f60558ab901e2001c0298a97083e1b9403a80fd00361a34127837706ae13cc0478c8d126e255c4208aff00b21c3c12d86290d86136410e81d910aa065c2f88165037901d6055801b143e381c03a807d014e02d401140a7815601f40038a848113226c49b815308ea2fb416481a480fb02ac50f86b1015601d4554805700b215cc00380530f1e271451d8ad70dae287c1d18a9705a225b400d87f915aa1f1c33e80f11b06107c38a88410e0e1c8c17c8937126a24ec55c8d9f190620544438713118604f44538d8b224a0bd4293870b01ba151c27e84d31312066c0c040758156287c32380070156287c03a8867015628ec4e28ad501562a5c52a8371000e014c1f1915705a243e203ac00700a637a402ac7c701c9008e3e380ab000e3c92006c00700a601241768e4f1bee21a44d640079ace01f40558007009201d4172802300aa003400d8a93153a2a6c54b8a3306be2a7c8c6866b096a105c49c8d0918be03c203ec0ab00463e245498a9700fa0eac1d7407d801a020402c80231f122a4c2bc805515362a7405582cd000e012403a82e500361df43e38df501e101d6055802300fa01d4526407d803601d45288a55177645fa011c34b162a01f4006834b014e022400d876d0e0e2afc01181630f8e2d42053c00d05fa022402a807d19da001c07d8049098e020403a8059206a3ddc2bc82e5178238ba044c07d00aa003483f407d8eda01f40b18ff50eda01f40b180171b9601543b6807d02c62b8400b800d000e012400d8aaf156201d468487c7149e105c39b82e506ba19ac51a407d957601f402a8ae080fb02ac011c075001a3ddc006808100b215e402a80fb000e0124212905b127a1fdc49a8937191a2c543cf8d9f076a1db45c584230136040c2fc879b07c2008a02ac05500ea00340038049076a1db405580811ace1e6c3ca8f7700b217e43e3813701e218b481a80890af2028c04d906080ab1b8c00680551f82) (q (ReplayFast.packedGroup 6 0xd6c161856b036106ce89882c3018205241ad81b305920b6c3eb8ca90cf10b263eb849285870d6c0608043029206cc5e382c18322310215cc7670eb90ade03f837b14350abe7e18e7c81eb03d422f42ad888622ea146c21905190a9e0a0823a854713dc2ac898a85430864614429f8b7e01ca14dc36100e50a56314823a851f0f8c0b5428d83fa08fa145c769044621d2144c0911f890a1e056835085071724039427f8b4207ec140827f0b3d0a0611f910300b109fe71e8ceb209a08ea13ec1fb0b4109d6115879b03f62fe47e0426f8d221a3c064426d80ea022c0a48f38824b221c43583b7024a3602132c00904bb023c12dc0810e0e015a0a2c7c9028902c61cd80b106a905163b281450f85032e7bb826514aa032c011c7250f92008c75f40cb81963ddc52e8a5700ea097458b891f1da601c4625803d14963d8c6ff825b00e109767bb825d00ea05246258fbc84cb0c0c03a425d804e032a12dc57914a1083e430808b06ca02aa0e6c7690d2208a451841618a4e1d02036ca4d06f6285c6d3814902c200241ad81cd00da2a4c02180f300062a6c54f8a9904b60974551820f04ce088212eca9b153e2a6412d8cb104ba1cac80c425b8aaa099412d82679256322c4de42658412406212ec20f04b7066c551420f95362a6454f892b096a24e44de818103f6083c11f41cd952616a40b08181153229341bd8a171b4e010c00484c9116e2a4c2d68a9b0cfa293430d8bd90f362a8c7e08e7b19ce29ea0d3c04309e215ac2b48fd71f82069a012c025039900ce102803282a311440a842538ba2189a00ac5d1002909462e88cca849f174428c42458ba2147202cc5f500b108fe2f78058847717c402c41418282016211cc61700b108be2f48058827304e402c413f827e0162115c61100b1089e30a8058844b192402c42218c8a016210cc60b00b1083e30380588413145402c42078a2e01620ffc50f00b107f642a805883f7160c02c41e586ca183a00fc01f03c907d63c3824480c3120c03041cb8dce072a0f7c2c30ce907a61c78dc283b326a403e40f9819a03e20dec787059106ee3ab8cd883732e4c03f409d8712027209ac3070269069e1808676834b1f2415b41a38a5a12a20d0c68d0931067e0d1805682370c1c08d419d9b7e01920cdc7c90691065e306816283270a8c06d418f9ad2022a0c6cd4f00f9060e71880748303433405141798fde02920bbd0f300ad05ce771807c82e3428c0b1416fa0f2058a036c149001201b40668a9302de130470e406d8292369c526837b142e002454f8a93043e010c0b0917b0daa0d6c0b890791cf601b41a783510ea21d4c2de8a911fae186c7f8859f01a213044b791291f9901b620b82b518c2097c03680590cbe2a620b8c7671f9d05be866861b0a0d05962458f1882c329341bd8a171b4e05240acc35b029f010c0a741558be601620a7c6e704460c1427682590686345a003c00704e905260038b0a8183001c0604143800e050a08ec007023904f60038398808f001c023413b800e0e1209bc007172d04be003895a8253001c8904127800e36a2036c00700d9045e00389048223001c5844103800e42b207fc007216503ee003904081e3001c65c40ed800e3882071c0071831032e00389b4816f001c4dc40b5800e37c2056c007076502ae0038a44814f001c56e40a5800e2602051c0071541024600387da811f001c57a408b800e29da040c00715f101fe0038ac280fb001c5594075800e297a039c007145101960038aee80af001c5734055800e1baa029c007160d01460038b0080933c2c85740238d1a333c7a68cb08043001c1b78a771ab62a8200dccb11991005e0038b908023220c4948b10801b0bb475289d0800f0044003800d002e006c5dd8ed6800f0034010800700a6006c5dd8f8900a209bc072402180fe0032008c31f001b01d40068a9300220eba006c76d001a058c801802280231b14011400d8022012402b800700a61064011807501560194006889b126e237c82d8c0d1402286a006c0570022012403a835d000e014c1f1841900ca008402a862d0c66003450d8d6101fe0202006c023015601543cf8d9f00ea18d4319862d00420044024800700a61064646805706ba00347b183e310e20c4c04a8df701fa086424e8cd3154a38ec4148e511d2d015601080110092015c1ae800d000e3d8c64680531bee03741f18871062602e401180ab00ca35e42a5893d07561fdc6248199022d008602b8073002201241ae800700a60f8c4388419191a00347b18313012a008403a80ab00aa0cd449a893d0fee11ec03e8ed70b1e17342bd86810df101f6008804900ae0d74003805300ea0f8c19a893d0fee31240cc8871191a00347b18df701ba0c4c05c80230756045a039c0230156006c55d80911c0e2882032c00700a61db43c7878900e5015e006802300ea006c70385628047015c0328023001a001c029801101562c5452c8a9b223628fc8918d968047004402486a3000e014c05a80590f1e00340558b150046163c7b1807500361f1c09d8795031e15141f0816d1d3e3844387808b1922377451b8a3d129a15e42e1867d00fa222c78d80e711ea083c19f84d31ead022e5498a33153215e412e402380ae02d40114081829e210203ec67d07c610643c78b8b03d221ec0cf8bff1116245c2c085cc8047) (ReplayFast.packedGroup 6 0x3bb40fd8ff117f202e43cd83e11f820abc238891b1ec636b430283bc802b017400880070c36043c00a8f631b3205cc048893710e23234490876f0d9a063c0a183390676010c10080dd035e002c15985a10142017c3ad803b01b5002e05c887d00150056008810f00ba001c0b387570ade1d4c3ad81fb01b61e1c0188937126a3234490876f0d9a063c029814305ca0874595804310ea0054154888a802b01e419d824301ba1bc415e81af002a0f7a0b3c61b1d95043e52d8e7f149a29240c18c5a81832e7c6d04093820e3a8202ec011000e0174051808b022e058c03f807505ca01cc30d873510f632345ff893712ae07ec7f880b901ae0a3c189407b832e318a02ec0c10dda0044003861b01262474598805d14c22ba457d8169032e035c07d85a080bb0044049891d00f624a43fb8b31173e0304003861b0f0e043c6cc805d180e255c1268a92821f1e1c06b85a11e82036c31c8dd481af1e6c0b3840301ae057203dcb31173e030430d801103f6167c7f884c11d8e016411d82090c520894001807b02d239f4688407b80f60c2415d40c18022016c049891d173e00c47644093a116067c36d82c480b7186c0fd859f1fe23b1c02d407b8c363f040608db28023024c63f8623065200445d280b68023004405b40338c4607ec08781728023004417c809318fe188c2098411098a25bc4b8807b0616169c3ab8d6f064202c411481d3038900a650d8a151caa28aa008c0b7174a02dc0b88093080236642098411005200cc0bb896f01be06445518ae914f205a40cb80108323255c49b819f191a248458b805c82d32a8c515816914f105de63f8623080207ec087c1ff0502043a0b8c171016d05ce0fd827e82e301ec0494169951e3154562407b98fe188c2098411098a25bc2b5830b03f6006429b82450aa601ec0da8590821f188c13e40d39e4e154406940d58ada3d4c069c72b0e01016e02c8e3d047500c602d80311525024e00580288123024454e8a931ae62a7a048c091157e2b047978a7e812318e44ab8aff21d635cc545405d8b122a2a02dc7870c720f2a018cabf14d22b042128ef6805300cc051802904ba2efc0188c7f0f220ca402d8c4b016d016e63f8bbf0f220ca4039807f098a10040b5841308220f8417c816300b6029c4b78971021e169c3ab81bb064202c471c82290389016e20f87891a1a3032018c90f005216c405b4029814600cc5df80810052186c3e48163022e00c47f3820503f602ac03f895705a224f43fb8ee880632efc01487c9022e058c30d808b014601cc3cd84010822104c09e816b12de0fd40fd85e30e6900a6040825d177e015c04580a3014a00cc053809100e202dc069802919fa188c0c987910b5602ac0a182d1006227945ab85a303be0a4403284c10cfa2d94105870f0e321c5c12087010dfe215c1278751113a154c7ec841703c900a606980288067024c00480d50c360ca406a805b00ba0d6c0198093046605a44b740d5812600cc17c835b18fe16c4193832501aa017c0fb823282d31d4c0b44093814600cc04980ab06fa01cc11e80d30b620a6463f8cfd0565024e01982f906b6331467e850b02e21d4c049417186b600cc6628cfd0a160be40b48093812603544b780b681270c9c04985a482d3036c0f9814984360e6a09dc21b13c20d5412b8191056a1182019c0210066083c2f680a281f7186c0b18af7004e2ba458b891f018b1e6c5ff8aa302c60c3406d81fb0eb61d4c2b7875707c2031405c85a7098a3f045478dab0f1e311c4c8888b03be291c33e8af1043a1b9c0ee86c70562138a062c30d02c60a1418c8c891b560b940ef8a47026a29e2060c1fb04fa3b1c02c823b0a5a3fe204ac0950189023e383808e816b0304311825b011e02d43cd857508fa120c24483fb02c601fc07f816b01f6001c04585b5045903ee11b868d0d4601743b480f113c2143407c40c18c4632b201bc209047d00d60ff8702800f052407d8b450f3609dc060804302920d6c09d8cfd05b6001c14882d50dce430a003c149018209dc09d817701f600d41ad81690352001c33d867d026e1bfc4518064800f00d40a480c104ee00dc053813b0aea05c4115862d0f0e17e404081b100ea0b9403f85791e3e20540038685082e233c0b58ca501b105a667e8b450086258c1608d34827703ec0a48169027605c20b4cb45179d04ee0b9814901f6030413b803706b605a40a480c101f608e402f82db0f3e2d1413b8037008600d4040835b00fe04742b88007229606b409d82d50396314411741cb8eb21a4c0a083dc835b010c3738fb70d1a0a6c6918003039624c20b4c253035a05a46a840fb84ee0b3406080fb02921b9c167804300c21e6a003c1b1006a01d41728007026e31b43c28db881f7052401a80c104ee00dc08e8035059a0524167827701821f2c01b807f05ae03ec09d42d78ade15c45fc807c85ab103c8b842cf8f260b363118149018209dc02880378fae00dc30f833d1ab908be13990ef066e08bc1fb42c38e3a0b6214dc68d0e4e0b0a125c24b0df900d601a829a849707fc02f4035818209dc11b8149006a1f5c125429b91b205ca13bc1b122620a6c03a41a1800609dc0d040e981d2039c02342c98cfa1c546f942c384121bf201bc7d7092a0b6c01b41b383fe08fa0d8c08b226206c4004808a836303040a4808b0366)))) (q (q (ReplayFast.packedGroup 6 0x25410a884d104901e635180110026032c02d80a3003205ac02b8bff132202ac03c80f104ba024e3b287250d1a252c195803a80f321ac00880130196016c051801902d60f8c038878f05ce022c20c83bb04c60a5c12e406d8d0205ea02acf79162d00660088013001601e43a9875b01b6006408d806d04f602fc02a8093016e010c3cd8cd518ae3f047a9811880ab09ec00c8451227a391c4668f5d0e563f040c584df098a33541ac8f53043601542774093823608c40ca408d96de1424108407980260044065800b00b6015c03c80b7011a0194029825d0cfa3f14765879119fa188c08d82731c8e0354045809310f623d4050814d07ae1c3c0578c95182e238405540a185ca028c20b897308aa2ce45c58c5117d202ac06e8693019209aa049c01101963b2c7e2879119fa09cc723808b05ca188c06a80650cfa2d4c71581df01560f940218093029a03647ae82a304aa02ea049c04312e611546288cc301a6024a046c01300b6023412e407986b6001c5dc830108a20ae40eb807904b90236046859b16ad024e12a84f6811b1d940c387250d1a252c59e81ce81070fbc29840138026002c4bd401381060044005858f002607ec2ff878700120294051807500ae05ac053807f15fe107c1f182e701ca038449b89351e3e01cc438886b024a19f434090a900ca04b404680b10115004e008805b00ea028c041816b07c6107c3c482e70016029c02b80a50b1e047403f80e515fe380c49b893500e621c44358103023e024c0098f1f024a04b433e868100ca0234045830513b1024e0088075014605ac1f1822b02e6016411d85a10412042411a80b903122c7413640918f4e1e8c20b870f0299020e005828880f73f142fc8cfd0f221764139811f07b901e66a2815c80db016c12e405d9c8a026202dc00b001100ee123875c805307fc7e1400b8c362f5c00540138146058c03a807f02d604dc1738082801700ec06d81fb0ade002c008802902c6020403a807f00ae1e1c31c801300b605ac07f82e701620b24032405b80ae0044040861b0016024c49b88ed04ba0304029806504ce11fc33e84c9040206540e18393034e01260ef8d28802700a403f803b03f6058c31c878700ae004403a80810146029406d81bf00e60dcc024816b05ce0f8c20f8aff00263c7c49b8935127a19fc340887110d61fdc2218311077611bc42f82cb04d10126008861b01ae3aac2d34029802200ec06d81fb0ea61d5c005861b01be016c014804914c205bc05640499cfa18e402e806d00a6273449b89210ede01241ad804313c203cc5ce81ef222901b631c80cf045201ec0588da7215e1fcc48e870f173e254c22b895709c2028202ec6391cfa0172014c05b0076037c00880db03f61d4c0058079012224745cf85c50052285a02dc03b0c36004402d806d14c205bc57d8ae9162e1b6c48f80c51fd101b606f801101b607ec3a987570016186c3c3863900da375413d8937124203040248043072603cc6708fd081830044114819501630e4c0a7406d8c721e1c02ec05d00a6057c3f9806d06ea3dda02ec0cf00ba24dc490807b0ede0564857407b8d9a050c1c981cc80bb08a4067805d0636169c387807a80b700ec06f80db03f61d4c30d800b019e004403c805b14c202b657d8ae90db60f3407d405b8ea601e4048891d173e1e1c31c8dd500b502461628b17033d016e3a9807900b6014c868407986b605246d3405b80321d4c3ab8229016202b4373828b00f2113407a403b8c36002c06780111fe2167c2608167007605ac07f80a302c601d403f82e70f120f8c20f805b01a20324021839312de086c7eb81f122521d4409d405b80ea02e40398ec706e60c4c4368b9f12ae0a543d3403b8022002c0b3861b0b3e13047f880b9019e016c01d80d1019225bc04889d90f361a541388133038a0772048c61b0b3e13047f8800b019e00440b380b900b600ec0648173012224dc4908f770182014c3b783751a1503063b4826f0452042c5ce86f100f731a4270845680b72984551816f15d236ac03d8a8e80773fc405c8011001639f402d80f713b2014c01d86390182273202dce7d1fe2004476380b90016186c02d823b13b218a402989cd0076030649b89210ede0b142e2819d00da3eac50840a1882e17f2049c6390f0e0c6c6ea833280bb18e43c38baf02ae255a01dd15914a20adc5498c6314fd00c61ba806c8017186c5eb800a802b1e3c0db400b802a0044005807501160b9403f8163022e028c052805d01fa19742c78057006207ec06d87870c723c7c0df885d0d02039c23288c90b9d00c6008807502c6028c02e861b1fe2167c76580b901a213040b5879b12de03243c483e305261a5413686ff018221b200ac25d0017017400880070c36002c5308afb14f20b945748fe9032e2c5c48f80c50c363b2c049400b80ba0044003861b002a00c401d8f631b32024c3a981fb01be255c49b8871191a24843b7800b031e014c0a18eff00860ddc06e81ab0229024e30d80111fe22fe42cf80b901a2017c260879b053203241f08cf3050a1b34029810d028500ee00880070f620c2476587570ea607ec06d80df0f0e18e413d8dd5126e21c4490876f0d9a063c02982bf05ca3f0400582b28063017407e8011000e186c32e8a57149a29740c1810714a22c5c48f891d125221ac5cf87f70126) (q (ReplayFast.packedGroup 6 0x1aec16588d5009e242c64185ad182d013e0b0804e802319f400e831b0ae236b42398433086a017447a88a70022203443680679ca214c202ec439114210d433e85711c8a222c04c8011097212842928504805b007c005800500fa01fc2b880570102028c05283b501720c3417d8401054202a478087870c7224dc49a8939127a23b46418887121a1fdc062805300ca19f460988a705921c2c0e3802d06b60cc419282f703be027c35085930bb100b6609807f0c721e1c2b882c9038e19f489288a7182e0c3405286ed00ba00b40b684290b7e01cc03382f7013e37343cd406780fe0294197814701561e6c1cf80430cda310202ec427059636540a9816107e500b62698439013e2284178401f8016001403e807f0ae2015c04080a3014a02e438787150e361c74032868d00323dec3c38639195200b449b887100ba01d47268047003e050c07180bb08b61d2c34086990116324c6bf817a808f044407680ac803f01f403f8571126e1e1c03a8e4d127a1fdc6468c2301021c54032871d0e1e028c0238429084616fc045845b01560b440f3870902a62f5400f8847042d011e03a8935126e21c403f878701021c54032871d0e3601f42b880a3014a0b0c023802507de030c0f3801704da02c4055405d817200140408715018a0192023c71d0e361aea016c6390f0e0194346800b00fa15c402b8081014606f44ab8bdf03ea01ac2198417022e213c3fd830118521da422d8075028602ac16881e706e200944298e1517aa010410080fd050d00960528bfd17fe39146bf84ab0bd6011a002c00b030201747e4808700ba025c05780b90cba1b6c068891f124a24744948bff121a12d45cf8b310b7a25945288031004a1d0c3a387871ca2006455e86a7203a001403485410a7a14c474487ab1d0e1d04423846922a1001680e84b50db61a9c3fb802d00ce10a43d5817d02ea45bc23a82d10a62211c4558213000a1342016d01d005a235432188d70a6100b636d802d1f723a22012c96517fa1b6c3d187a51b5a1d24214842501922af4327901d0bae1adc0f380251d2903265ff870b117e1b6c35180190ae60ff421c8409086a22bc26a80c90e9612ac7288d7f017a0ec434e86010b3103262b988bf17fa222c00884b909421a842e9830e810f017404b80af017202a449b89211f92100417d85bd162e06e41ad8087064902a6150878705f61e9420b8d451c69017604b80af017219740058961031a2aac55280c9149e00c458b891f124a2474494890d096a2e7c59887f70e160c6c00e80190d5e2ab4353901d224a229c2c3805d0e8e00b421382cb01071d040b081f8805b2c5c48f8bff086602a435b8083005901763d18dad0b660172064c00b154a063404b82fb08020a843c386390fe60d6c1bf8325010e28d204bc0af01721c3c38a871b0e3a025c0648fc90e2a034448e8b9f019e1e1c00c8d7481a316f458b837514a1033e38a8d750db61c7438d87150e1e1a3400c8573037a0b0c035884f0b7a25945288031162e247c48e8bfd17fe391459880cf146e079c6bf84ab0bd61192067c23708b608545028a688193002c5558aa5149e2ab4018868d00322c5c3c386390af2247c492891d1c8a215c5cf81bd17be01ac533884f042e116c51a894f17a9025e0578715019202e404b868d1ae9032605c800b155a0316346809681830bcc17a8164817f02c400b40bb8ae22054172808b01620a7a05cc25d001602bc42285bd227502be0058e4a812f0bec2008c29012e056a01ac16b04320a6c01d90f707c2104c20881ff006a3e540d08263044a251c0aa808b1eb60b7c22f40298d021a0c0b58093173e2cc404a8dad086a03a44258ca11edd00663468219003200a411282211ef6092c0018405027209e415d8705040e0c22014c7290e4e00a41128002809f013c3a0401984321a340148f7b003100a63948727000604fc014815481271e240db402f8cba3ee4049802e812b1904687809395fe06da03bc09306d201da049ca6914c61e2468740778b7a29fc3288789086d016e38483e70bce048c1de40198432016c0ff82071f82017c00c81391259016e5b8828c807708643cd401983fa0a9a009c76512e61cbc236401185d204c2005c05b00ae00ec032867d0022004c06580a3003205ac1f182e700e21e3c00580a7014a014c040807f023a15e44458817102a23d441b8889076e024c385807708360aac1068103099a075203bc67d0af2222c47a807681271e3c095841c80ef1c2429883b1086601dc2678c168077004400980cb00b6028c01d800706e20dcc03cc0ab016201ca01dc0130eca006402d816b00ae028c00880cb001601e4429887b1132024c33d81370d061a043928081012a1f1405781e71b2e2f5420b82012026252c2ab803a815f1c94056c45b015502560b580cb07c6020405086a3014a022c33289d119ee05ec073807e8127002c02d80110026032c051801902d601e444c88530eca015c040809504ba1c9434680ad012602ac6cb8bd5082e0804809894b0c6e08d401dc03b0eb60d62049c223012502b635181e7015603c404940a18836308204ac00b00b6029c00880130196028c00c816b00f2226443d83e305ce01c43c7808b083219946b0846f08f60b2c12e87250d1a0254442886c812b1a8c17380570b1e0c4c18881e301161e3c03f857918f6) (ReplayFast.packedGroup 6 0x15c402b80a5012619740068017002201a4050802507c20f8c3668053010a01d200bc08102d6210449e87f71272243449a8887083e015c05280930cba050c05582d10e8211bc0a9870b07c2013c01d879b0c7e14ec5c34011865e02040518841126e320c49a807f00fa15c402b80a5046e02fc02980650cfa304c45380c111150036051816b108224f43fb8937191a308c20f80a5027a022c0e888151dfe1cd40e4867d0d02039c25587fd10760104006817b0dba0b4434d8248801b0b2c480815301650016000807f00ae02040518003012602e4005870f0e2a1c6c38e80650d1a001449b893d0fee003402380750022116c16980ab05a20df403986ff0dfa00d44f684b104a2031c85f40118d1a0d6c646800b00fa15c40b580a3012604f40458021041e205402186e70dfe1a0c34082b101d2097c1008f6e801b1a34051816b083e01fc005807d0ae2015c040800d08b603fc05582f905a211bc1f0801707120112006cc8d027a022c40a8eff0d060032002c0b901021c54032868d0e1e028c0b5841f12ae0864002804700ea0064209801108b62eac055837d00e500460109179041d0016040871d0e36028c04a8435109605ac57f8629083e255c38a870f00ae02e400282190172019434680570102028c197876908b603fc05582d305f2006416881fd082606fc6348229042e115c272867303320614746847503be226c6118bd4800b020438d80a3012a05ac20f895705862bfc38a80650d1a002c03e8093000a08dc168803501fd003634080e8800b022c09e816b083e15c40528093000a225c2d78df7001a21ec255886b00b50016045813d012600a44064001800602e400580010302002c8178093001600440298e4b000a29fc55e841f10822e8c49b835b06ea0dfc1c0836911da320c5288a37143629a460b8c130086027426482010ad604bc25b8c4503463e0486c8d2d0682031a002c093001605e4002893711da320c4908cd7162e16f41ba8a7d0d5e2ab40ec8a35002e293c35388a7013a1c2c26485ad0b5215ac164812f05e60bd425b844103d61a82008c01115822a9453f86db108224dc49081b9162e172c588835b1436053c5344011802200162de90068003002c817800b030200042c6800b0b7a3a62000c70f000602e4005868d000a2b04552801d162e2e84000401d86fe0da451b845b14d1000653f841f0e3a1c6c38780930cba2c5c48f891d1252248459887f7003a00bc2e58001011229a4168845b146d007653f841f00ee229422d8510800b002c0028011926e248466b801d0b8a16f45888010803b16f40c640058016001431c8aff1e25006683e824a800b002c0f085bd001629f4002837f07020da4008ca35143202c45334005883e086465d4003817219740058005014a028c040807d00ae01fc2b8801f005a01d40018937126a24e449e88ed191a320c48687f70022014c032867d182e304c4539125099208042c3808b003a009400c87871c8a049c17584651092084c16881e7007d007603a80570146002c1ad837301da01cc0558043034e3f5c25b8c450d42077c0e187030ea21a4c07c4019814a01fc6418065114e028c03a8c8d0cfa44942c3808b0102304c1008c17099223b43858871001601f4376865d00321d1c728804f058e0b4405580170726010c0d3804904ad00660528c8300fe019433e9125004a229c646858718261c2c2b88e4500ba049c21482eb08ca212410982d101050046002807f003e00b4001893710e201d4005807d0ae2015c05183b50172197400c87870c72007400b8011028602ec058874b0d32022c18a859501350046051807d00fe15c449a87871c8a007400b80fd0c721a8c49b8c8d18460204008806900560cbc05880ab05a2079c5ea8249042e0104400884e805715c405180a5022e022c5c58ee5040630ec073806c803b028c1b9811101da01e2008c93d0fee24e44868937191a01fc03e8081014602940088429084616fc0458073016202ac168801c8023029405180811272243449e87f7004a01fc3c38937191a24d403e85710022005a012c427059600760a9870b009d004672286a3014610e40358025109e079c055821501622814045400380ea002c03e857100ae020405180a501720c6c00c805300ca19f4008835b06e6044407680730156010c079801d0a7218fc89284cf0252000c47d8ffb103a048200ec0b906360d6c088804301e600dc076835d0032014c10c801d0cba002c01588f5182e304c26482010d6e069c0df8c4503fa0a3402c822102821a4c082402b803a0c6c3768bff00561d1c026403784320a7446a80030c52082401b8fdf051901361ae835b00d610cc35d884f117201341f780c30aca0c5c0ef81e3026a084c0fe8c131906242c3a082c708d6095c3d5821f0c5200dc001402b9b5a0172008c31b0032019433e801d0ae20294376865d00221d1c015863f224a133c7c988f511f622fc5ff881d0b7e1c2c2dc87091ca20ec42bf882901d635fc05e869e80571bb4052831b0032019400887470cba021c43d889911ea242460b8c13114e161c045830100ce109c165802b02a60fb402740678e8e007418d84330b5a1eac20b8d45012e23c45da8066812f10cc45c867d0432197435d804d0296159402f87410ad607fc29b82d1096e1adc0e086a0810f00745ff870b1ca2))) (q (ReplayFast.packedGroup 5 0x417c05b4005800e015c040808f000e000c07f800b00a1000e0038001000600140b187cb001e111c3b381a5002a006a002c00704ba00740038081003e019438a879f0006014c02b800110160474010827502d61e243d18937190601bc1008275002203340fd822b00022f2c3cd8b451a0a07fc00284c50a6e1d442a681048043001c00e8057003e020403280030cfa01fc2bc8787137a24d4443888b00fe15e4000880b023a008403a840b1cbe10c2010c2e300020b9c0b583fb00f61e6a009cb810001000e00380010026058c001857500a1004e0038057003e022c032807f0102000400e880b023a008401c807505ca004c011c5790f0e0b22010c001101602da00fc00704ba1b9c0038003014e0004346801d179602dc01c83a5008602d407780611042017c2608d2305b6452c12c806309ee1afc1bb401d8006014200cc00704b9005e141807c802b32140898e5d11663762007c001198e1d9c3e584470f82003c67880010f960e342238cc70ece1f042ad82a51eba1e4c11a818906a61f7c2478de50e0614bc5a2400f80020e346638223001d004e13a822b00664192008c1fb0456130410382810b49002e180800108760fec6a28430800f0024001c0270003000c0008011000e312c12e4007800201c4005801100fa15cc02b80a3014a0064065808b000e0b9400986ed004600f4040806502d60054046867d101a205420c83e310da222467283bb1ca207b4134401384ba0046000801901961e7c005801302a2312c00884cb002d004e0008019019601c43cf800b002600f400a8017830236dc00b85bd14fe2af43278fa91581005e3578aad15623ea453e4013803200040098f63002e16f40119034802f002c00080230026132c00c80cb00621e7c6db801680271f240098144803300040058ba500a1005e5578aab00aa2ac2008c19b028a1cbc0ed400d89f60f22002c2270365000e00580508003002c028800b133202e432e800b0006024c00080a50146020403e805700fe05ac2b88005108224dc49a893919062434006835b0022005c0a180ff01560b441be874102c201cc00c80650cfa229c6c591251116159417a82ac80330be4055868d05a600d41288995018e06ec25884111aa60c9200bc32f0102210449c890d126e320c49a8057014a08dc00b805300ca19f460988a7224a222c17982f50882122c45c884f04260b2c6dd40178d1a1da43738223060a28c2008c35b00ae028c005813d000e00841078815008619ec33e80650dce004437f8703188a13d4628804a80230ac412f826103ee38e2006c0010102028c001816b000a210449e87f71272243403f800b00fa) (q (ReplayFast.packedGroup 2 0x10bc055813d06d62d2c03f4009800201442ba800902c6014403a800501160b94001805704ca020407f807f023a09d4011857900ca1a3413a878700020fec3cd80910bf233f449a800d21dd0016003800504ba000466387670f96111c3e0855b014e000c15285751d7e07a400b4005800a0be4000840b00a2) (ReplayFast.packedGroup 1 0x4013800900a2001c0028073023a000a002c17f0001000e00480510026000400c800702c604040b58005011635e449b8c8d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172510 : (runProg 6 (evenMask 217) (s2172510,get4 s2172510 0) p2172510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h54 h58 h59 h64 h100 h107 h114 h120 h122 h125 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172510 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4006,Z898,Z898⟩,(R u126 Z1514 126),Z2334⟩,⟨⟨Z315,Z3578,Z315,Z315⟩,⟨(R Z1056 u69 69),Z4081,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1620,(R u57 Z2496 57)⟩,⟨⟨(R u44 Z534 44),Z3816,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u121 Z1255 121),Z1869,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z709,Z3933,Z709,Z709⟩,Z1394,(R u57 Z2083 57),(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,(R Z4025 u114 114),Z931,Z931⟩,Z1539,(R u126 Z2371 126)⟩,⟨⟨(R u1 Z386 1),Z3620,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z4099,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R Z2565 u58 58)⟩,⟨⟨Z584,Z3860,Z584,Z584⟩,Z1307,(R u6 Z1909 6),Z2823⟩,⟨⟨Z758,Z3952,Z758,Z758⟩,Z1416,(R (R Z2166 u108 108) u122 122),Z3231⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3488,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z4043,Z973,Z973⟩,Z1564,Z2401⟩,⟨⟨Z437,Z3716,Z437,Z437⟩,⟨(R u71 Z1155 71),(R (R Z4128 u107 107) u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1721 100),Z2641⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,(R Z1348 u59 59),(R u7 Z1976 7),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1454,(R u44 Z2229 44),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3522,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1584,(R u44 Z2446 44)⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,⟨(R Z1214 u120 120),(R Z4147 u114 114),(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u100 Z1828 100),Z2665⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,Z2019,(R u121 Z3027 121)⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,Z1481,Z2304,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4010,Z905,Z905⟩,Z1519,Z2357⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1629,(R u57 Z2503 57)⟩,⟨⟨Z554,Z3827,Z554,Z554⟩,(R u121 Z1261 121),Z1881,(R u54 Z2765 54)⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R u121 Z2107 121),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z4029,Z939,Z939⟩,Z1544,Z2382⟩,⟨⟨(R u65 Z402 65),Z3641,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4115,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1676 65),(R Z2616 u59 59)⟩,⟨⟨Z593,Z3864,Z593,Z593⟩,(R Z1319 u122 122),(R u54 (R u6 Z1924 6) 54),Z2845⟩,⟨⟨Z771,Z3958,Z771,Z771⟩,Z1420,(R u44 Z2172 44),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z4048,Z977,Z977⟩,Z1569,Z2412⟩,⟨⟨Z451,Z3726,Z451,Z451⟩,⟨Z1168,(R Z4133 u114 114),Z1168,Z1168⟩,Z1746,Z2645⟩,⟨⟨(R Z631 u69 69),Z3903,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1365,(R u71 Z1988 71),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z808 1),Z3974,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1459,(R u44 Z2236 44),(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3548,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),(R Z4067 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2465⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,⟨(R u57 Z1225 57),(R Z4152 u114 114),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1838 100),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1382,(R u100 Z2042 100),(R u121 Z3040 121)⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,Z1486,Z2311,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4016,Z916,Z916⟩,(R u126 Z1525 126),(R u126 Z2361 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3603,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4091,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1637,(R u121 Z2529 121)⟩,⟨⟨Z565,Z3833,Z565,Z565⟩,(R Z1291 u58 58),Z1889,Z2807⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,Z2126,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z4034,Z948,Z948⟩,Z1549,Z2388⟩,⟨⟨(R u65 Z409 65),Z3661,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),(R Z4119 u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1684 65),Z2621⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1324,(R u70 Z1944 70),Z2850⟩,⟨⟨Z781,Z3962,Z781,Z781⟩,Z1426,(R u44 Z2179 44),Z3243⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3508,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z991,(R Z4053 u107 107),Z991,Z991⟩,Z1573,Z2424⟩,⟨⟨Z460,Z3739,Z460,Z460⟩,⟨Z1181,Z4137,Z1181,Z1181⟩,(R Z1768 u36 36),Z2649⟩,⟨⟨(R u6 Z644 6),Z3907,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1370,(R u71 Z1997 71),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z828 65),Z3980,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2276,Z3300⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,(R Z1610 u64 64),(R Z2482 u108 108)⟩,⟨⟨Z503,Z3783,Z503,Z503⟩,⟨(R u57 Z1232 57),Z4157,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R u100 Z1847 100) u108 108),(R u54 Z2702 54)⟩,⟨⟨(R u7 Z691 7),(R Z3925 u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u57 Z2067 57),Z3083⟩,⟨⟨Z872,Z3998,Z872,Z872⟩,(R Z1505 u62 62),(R Z2325 u125 125),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4021,Z925,Z925⟩,Z1535,Z2366⟩,⟨⟨(R u1 Z376 1),Z3615,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),(R Z4095 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1644 1),Z2545⟩,⟨⟨(R Z577 u108 108),Z3841,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1295 u58 58),(R Z1900 u69 69),Z2813⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,Z1412,(R Z2142 u58 58),(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1560,Z2394⟩,⟨⟨Z421,Z3689,Z421,Z421⟩,⟨(R u71 Z1148 71),(R Z4124 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,Z2627⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,(R Z1344 u59 59),Z1958,(R Z2856 u120 120)⟩,⟨⟨Z789,(R Z3966 u114 114),Z789,Z789⟩,Z1449,(R Z2196 u59 59),Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3515,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4057,Z999,Z999⟩,Z1579,(R Z2433 u107 107)⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,⟨Z1194,Z4142,Z1194,Z1194⟩,(R u100 Z1775 100),Z2656⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1374,(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z835 65),Z3984,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),Z2299,Z3309⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,Z1614,(R Z2487 u108 108)⟩,⟨⟨(R Z525 u107 107),Z3789,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1246 121),(R Z4162 u120 120),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 Z1851 100) u108 108),Z2742⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u57 Z2076 57),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z894 u114 114),(R Z4002 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1510,Z2329,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,(R Z4007 u120 120),Z900,Z900⟩,(R u126 Z1516 126),Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3579,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1626,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z537 44),Z3817,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u121 Z1257 121),(R Z1875 u5 5),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u121 Z2096 121),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z4026,Z933,Z933⟩,Z1540,(R u126 Z2372 126)⟩,⟨⟨Z391,Z3621,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4101,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1670 65),Z2594⟩,⟨⟨Z586,Z3861,Z586,Z586⟩,Z1312,(R u6 Z1914 6),Z2824⟩,⟨⟨Z760,Z3953,Z760,Z760⟩,Z1417,(R (R Z2167 u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3491,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z974,(R Z4044 u120 120),Z974,Z974⟩,Z1565,Z2404⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨(R u71 Z1156 71),(R Z4129 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,Z2642⟩,⟨⟨(R Z627 u69 69),Z3900,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1349,(R u7 Z1977 7),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z798 1),(R Z3971 u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1455,(R u44 Z2230 44),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,Z1585,(R Z2459 u64 64)⟩,⟨⟨Z484,Z3762,Z484,Z484⟩,⟨Z1216,(R Z4148 u114 114),Z1216,Z1216⟩,(R u100 Z1829 100),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1379,Z2025,(R u121 Z3029 121)⟩,⟨⟨Z854,Z3989,Z854,Z854⟩,Z1482,Z2306,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4013,Z907,Z907⟩,(R u126 Z1520 126),(R u126 Z2358 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4086 u120 120),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3828,Z556,Z556⟩,Z1263,Z1883,(R u54 Z2766 54)⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R u121 Z2109 121),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4031,Z942,Z942⟩,Z1545,Z2383⟩,⟨⟨(R u65 Z403 65),Z3642,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),(R Z4116 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),(R Z2618 u59 59)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,(R Z1320 u122 122),(R u70 Z1935 70),Z2846⟩,⟨⟨Z772,(R Z3959 u107 107),Z772,Z772⟩,Z1421,(R u44 Z2174 44),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4049,Z981,Z981⟩,Z1570,Z2416⟩,⟨⟨Z454,Z3733,Z454,Z454⟩,⟨Z1172,Z4134,Z1172,Z1172⟩,Z1758,Z2646⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,Z1367,(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,(R u44 Z2239 44),(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3559,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,Z1592,Z2471⟩,⟨⟨Z495,Z3776,Z495,Z495⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1841 100),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1383,(R u100 Z2048 100),(R Z3050 u107 107)⟩,⟨⟨Z866,(R Z3995 u107 107),Z866,Z866⟩,Z1487,Z2315,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4017,Z919,Z919⟩,(R u126 Z1526 126),Z2362⟩,⟨⟨Z368,Z3612,Z368,Z368⟩,⟨(R u70 Z1091 70),(R Z4092 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1638,(R u121 Z2531 121)⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,(R Z1292 u58 58),Z1890,Z2808⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u44 Z2128 44),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z4035,Z949,Z949⟩,Z1550,Z2390⟩,⟨⟨(R u65 Z411 65),Z3663,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1685 65),Z2624⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1328,(R u70 Z1946 70),(R Z2853 u120 120)⟩,⟨⟨Z784,Z3963,Z784,Z784⟩,Z1427,Z2181,Z3244⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3509,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4054,Z992,Z992⟩,Z1575,(R Z2429 u107 107)⟩,⟨⟨Z463,Z3741,Z463,Z463⟩,⟨Z1186,Z4139,Z1186,Z1186⟩,(R Z1769 u36 36),Z2651⟩,⟨⟨(R u6 Z647 6),Z3908,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1371,(R u71 Z1999 71),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2278,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3568,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,(R Z1611 u64 64),(R Z2483 u108 108)⟩,⟨⟨Z506,Z3784,Z506,Z506⟩,⟨(R u57 Z1234 57),(R Z4158 u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1848 100),Z2713⟩,⟨⟨(R u7 Z694 7),(R Z3926 u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,(R u57 Z2070 57),Z3085⟩,⟨⟨Z873,Z3999,Z873,Z873⟩,(R Z1506 u62 62),(R Z2326 u125 125),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3401,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,(R Z4022 u107 107),Z926,Z926⟩,Z1536,(R u126 Z2367 126)⟩,⟨⟨(R u1 Z379 1),Z3616,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1105 u118 118),Z4096,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u1 Z1647 1),(R u54 Z2548 54)⟩,⟨⟨(R Z578 u108 108),Z3854,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1301,(R Z1901 u69 69),Z2814⟩,⟨⟨Z742,Z3949,Z742,Z742⟩,Z1413,Z2150,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z953,Z4040,Z953,Z953⟩,Z1561,Z2396⟩,⟨⟨Z424,Z3691,Z424,Z424⟩,⟨(R u71 Z1150 71),(R (R Z4125 u107 107) u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,Z2630⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,(R Z1345 u59 59),(R u7 Z1962 7),(R Z2857 u120 120)⟩,⟨⟨Z790,Z3967,Z790,Z790⟩,Z1450,(R u44 Z2224 44),Z3256⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,Z1581,(R Z2434 u107 107)⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,⟨Z1200,(R Z4143 u120 120),Z1200,Z1200⟩,(R u100 Z1778 100),Z2658⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z837 65),Z3985,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2300,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4077,Z1048,Z1048⟩,Z1616,Z2488⟩,⟨⟨(R Z526 u107 107),Z3791,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1249 121),(R Z4164 u120 120),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2745⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u57 Z2078 57),(R Z3100 u122 122)⟩,⟨⟨(R Z895 u114 114),Z4003,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u126 Z1511 126),Z2330,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,(R Z4008 u120 120),Z902,Z902⟩,(R u126 Z1517 126),(R Z2353 u62 62)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4083 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,(R u57 Z2499 57)⟩,⟨⟨(R u44 Z540 44),Z3823,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1258 121),(R Z1876 u5 5),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R u121 Z2098 121),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z4027,Z935,Z935⟩,Z1541,(R u126 Z2374 126)⟩,⟨⟨(R u65 Z396 65),Z3623,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),(R Z4113 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1673 65),Z2610⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,(R Z1317 u122 122),(R u54 (R u6 Z1915 6) 54),Z2843⟩,⟨⟨Z761,Z3954,Z761,Z761⟩,Z1418,(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z975,Z4045,Z975,Z975⟩,Z1566,Z2410⟩,⟨⟨Z443,Z3721,Z443,Z443⟩,⟨Z1158,(R Z4131 u107 107),Z1158,Z1158⟩,(R u100 Z1730 100),Z2643⟩,⟨⟨(R Z628 u69 69),Z3901,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1350,(R u7 Z1978 7),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z804 1),(R Z3972 u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u44 Z2233 44),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3543,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z4064,Z1013,Z1013⟩,Z1586,Z2463⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,⟨(R u57 Z1220 57),(R (R Z4149 u114 114) u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1831 100),Z2682⟩,⟨⟨(R u70 Z674 70),(R Z3919 u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1380,(R Z2033 u36 36),(R u121 Z3036 121)⟩,⟨⟨Z856,Z3990,Z856,Z856⟩,Z1483,Z2307,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4014,Z911,Z911⟩,(R u126 Z1522 126),Z2359⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3598,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4087,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1635,(R u121 Z2525 121)⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,Z1269,Z1884,(R (R u54 Z2778 54) u62 62)⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R Z2112 u107 107),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z4032,Z945,Z945⟩,Z1546,Z2385⟩,⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1681 65),(R Z2619 u59 59)⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,(R Z1321 u122 122),(R u70 Z1938 70),Z2847⟩,⟨⟨Z777,(R Z3960 u107 107),Z777,Z777⟩,Z1422,(R u44 Z2175 44),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3503,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4050,Z986,Z986⟩,Z1571,Z2418⟩,⟨⟨Z457,Z3735,Z457,Z457⟩,⟨Z1174,Z4135,Z1174,Z1174⟩,Z1760,Z2647⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1368,(R u71 Z1993 71),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R u44 Z2242 44),Z3296⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,Z1608,Z2477⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,⟨(R u57 Z1229 57),(R Z4154 u120 120),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1844 100),Z2700⟩,⟨⟨Z686,Z3923,Z686,Z686⟩,Z1384,(R Z2061 u120 120),Z3052⟩,⟨⟨Z868,(R Z3996 u107 107),Z868,Z868⟩,Z1492,Z2317,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4018,Z921,Z921⟩,Z1528,(R u126 Z2363 126)⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R u121 Z2532 121)⟩,⟨⟨(R Z575 u108 108),Z3837,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1293 u58 58),Z1892,Z2811⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u44 Z2130 44),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z4037,Z950,Z950⟩,Z1552,Z2392⟩,⟨⟨(R u65 Z412 65),Z3670,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1687,Z2625⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1330,(R u70 Z1949 70),(R Z2854 u120 120)⟩,⟨⟨Z786,Z3964,Z786,Z786⟩,Z1428,Z2183,Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3510,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4055,Z995,Z995⟩,Z1576,(R Z2430 u107 107)⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,⟨Z1187,(R Z4140 u114 114),Z1187,Z1187⟩,(R Z1771 u36 36),Z2652⟩,⟨⟨(R u6 Z650 6),Z3909,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1372,(R u71 Z2000 71),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2297,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3569,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,(R Z4073 u120 120),Z1041,Z1041⟩,(R Z1612 u64 64),(R Z2484 u108 108)⟩,⟨⟨(R Z522 u107 107),Z3786,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1849 100) u108 108),Z2738⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1388,(R u57 Z2072 57),Z3087⟩,⟨⟨Z876,Z4000,Z876,Z876⟩,Z1508,(R Z2327 u125 125),Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3408,Z35,Z35⟩,⟨Z928,Z4023,Z928,Z928⟩,Z1537,Z2368⟩,⟨⟨(R u1 Z383 1),Z3617,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4097,Z1110,Z1110⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨(R Z579 u108 108),Z3858,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1303,(R Z1904 u69 69),Z2815⟩,⟨⟨Z749,Z3950,Z749,Z749⟩,Z1414,Z2161,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4041 u114 114),Z958,Z958⟩,Z1562,Z2398⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,⟨(R u71 Z1152 71),(R Z4126 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1715 u36 36),Z2639⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,(R Z1346 u59 59),(R u7 Z1965 7),(R u54 Z2863 54)⟩,⟨⟨Z791,Z3968,Z791,Z791⟩,Z1451,(R u44 Z2226 44),Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,(R Z4059 u120 120),Z1001,Z1001⟩,Z1582,Z2435⟩,⟨⟨Z474,Z3758,Z474,Z474⟩,⟨(R Z1212 u120 120),Z4144,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1784,Z2660⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1376,Z2005,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z840,Z3986,Z840,Z840⟩,(R Z1479 u125 125),Z2302,Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,(R u57 Z2490 57)⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,⟨(R u121 Z1251 121),Z4166,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1860,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u7 Z704 7),(R Z3931 u120 120),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u57 Z2080 57),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z896 u114 114),Z4004,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1512,Z2331,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4009,Z903,Z903⟩,Z1518,Z2356⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,(R u57 Z2502 57)⟩,⟨⟨(R u44 Z542 44),Z3826,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u121 Z1260 121),Z1880,(R u54 Z2754 54)⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,(R u121 Z2100 121),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,(R Z4028 u120 120),Z937,Z937⟩,Z1543,Z2377⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4114,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1675 65),(R Z2615 u59 59)⟩,⟨⟨Z592,Z3863,Z592,Z592⟩,(R Z1318 u122 122),(R u54 (R u6 Z1921 6) 54),Z2844⟩,⟨⟨Z766,Z3957,Z766,Z766⟩,Z1419,(R (R Z2169 u108 108) u122 122),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z4047,Z976,Z976⟩,Z1567,Z2411⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,⟨Z1163,Z4132,Z1163,Z1163⟩,(R Z1744 u114 114),Z2644⟩,⟨⟨(R Z630 u69 69),Z3902,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1353,Z1979,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R u44 Z2235 44),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4066,Z1022,Z1022⟩,Z1587,Z2464⟩,⟨⟨Z490,Z3764,Z490,Z490⟩,⟨(R u57 Z1223 57),(R Z4150 u114 114),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1837 100),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z676 70),(R Z3920 u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1381,(R u100 Z2038 100),(R u121 Z3038 121)⟩,⟨⟨Z860,Z3993,Z860,Z860⟩,Z1484,Z2309,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4015,Z913,Z913⟩,(R u126 Z1523 126),Z2360⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3602,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4089,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1636,(R u121 Z2528 121)⟩,⟨⟨Z561,Z3830,Z561,Z561⟩,Z1277,Z1886,Z2806⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,Z2117,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z4033,Z947,Z947⟩,Z1547,Z2386⟩,⟨⟨(R u65 Z408 65),Z3651,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1132,Z4118,Z1132,Z1132⟩,(R u65 Z1682 65),(R Z2620 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3875,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u70 Z1940 70),Z2849⟩,⟨⟨Z778,Z3961,Z778,Z778⟩,Z1424,(R u44 Z2177 44),Z3242⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4052,Z990,Z990⟩,Z1572,Z2422⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨Z1178,(R Z4136 u120 120),Z1178,Z1178⟩,Z1763,Z2648⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1369,(R u71 Z1994 71),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z826 65),Z3979,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,(R u44 (R Z2249 u36 36) 44),Z3297⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,(R Z4070 u114 114),Z1035,Z1035⟩,(R Z1609 u64 64),Z2481⟩,⟨⟨Z501,Z3780,Z501,Z501⟩,⟨(R u57 Z1231 57),Z4155,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R u100 Z1846 100) u108 108),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z688 7),Z3924,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,Z2064,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z870,Z3997,Z870,Z870⟩,Z1493,(R Z2323 u125 125),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4019,Z924,Z924⟩,Z1534,(R u126 Z2365 126)⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4094,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R Z2537 u114 114)⟩,⟨⟨(R Z576 u108 108),Z3840,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1294 u58 58),Z1895,Z2812⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1411,(R u44 Z2132 44),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3465,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,(R Z4038 u107 107),Z951,Z951⟩,Z1553,Z2393⟩,⟨⟨Z417,Z3684,Z417,Z417⟩,⟨(R u71 Z1146 71),(R Z4123 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1693,Z2626⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,Z1339,(R Z1952 u118 118),(R Z2855 u120 120)⟩,⟨⟨Z787,(R Z3965 u114 114),Z787,Z787⟩,Z1431,Z2188,Z3246⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3512,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,(R Z4056 u114 114),Z998,Z998⟩,Z1578,(R Z2431 u107 107)⟩,⟨⟨Z468,Z3750,Z468,Z468⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,(R u100 Z1773 100),Z2654⟩,⟨⟨(R u6 Z651 6),Z3910,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1373,(R u71 Z2002 71),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),Z2298,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4074,Z1043,Z1043⟩,(R Z1613 u64 64),(R Z2486 u108 108)⟩,⟨⟨(R Z524 u107 107),Z3787,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1237,Z4161,Z1237,Z1237⟩,(R (R u100 Z1850 100) u108 108),Z2739⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u57 Z2074 57),Z3096⟩,⟨⟨Z882,(R Z4001 u114 114),Z882,Z882⟩,Z1509,(R Z2328 u125 125),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z4024,Z929,Z929⟩,Z1538,(R u126 Z2369 126)⟩,⟨⟨(R u1 Z385 1),Z3619,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1113 7),(R Z4098 u120 120),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),(R u54 Z2560 54)⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,Z1306,Z1905,Z2817⟩,⟨⟨Z755,Z3951,Z755,Z755⟩,Z1415,(R (R Z2164 u108 108) u122 122),Z3211⟩⟩,⟨⟨⟨Z141,Z3473,Z141,Z141⟩,⟨Z964,Z4042,Z964,Z964⟩,Z1563,Z2399⟩,⟨⟨Z433,Z3708,Z433,Z433⟩,⟨(R u71 Z1153 71),(R Z4127 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1720 100),Z2640⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R Z1347 u59 59),(R u7 Z1971 7),(R u54 Z2875 54)⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,Z1453,(R u44 Z2227 44),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3521,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4060,Z1002,Z1002⟩,Z1583,Z2444⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,⟨(R Z1213 u120 120),Z4146,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1798 u107 107),Z2662⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,Z2011,(R u121 Z3026 121)⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,(R Z1480 u125 125),Z2303,Z3318⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3577,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),(R Z4080 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1619,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3813,Z528,Z528⟩,(R u121 Z1252 121),Z1863,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z3932 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u57 Z2081 57),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z897 u114 114),Z4005,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1513,Z2333,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172510 ok2172510)
