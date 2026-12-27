import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 128656283091016) (lf 30239724199971) (lf 30239724199971)) (lf 4228358177) (lf 123710025195679)) (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 468418346611146760) (lf 136904835916005)) (node (node (lf 47832447049751) (lf 13422362631) (lf 47832447049751) (lf 47832447049751)) (lf 252230719546621972) (lf 14027448519) (lf 139104127639725)) (node (node (lf 6375612447) (lf 128653061865496) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 123709622493337) (lf 2040023))) (node (node (node (lf 73733) (lf 3211543) (lf 73733) (lf 73733)) (node (lf 3837174995301750325284) (lf 123159664394326) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624713411) (lf 6510215200)) (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 252215324504653832) (lf 16107044871) (lf 252215324504653832) (lf 252215324504653832)) (lf 12819292311) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 2214846489) (lf 131952670539816) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 423388398255423514) (lf 8389492796))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 125359358771296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 59930430971973)) (node (node (lf 29138736029715) (lf 14228168788) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 13422960712) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 5704933395) (lf 131407411994799)) (node (node (lf 6644097059) (lf 138550545711156) (lf 6644097059) (lf 6644097059)) (lf 1135011022027194524) (lf 15101239453) (lf 17114587327))) (node (node (node (lf 1286289) (lf 3195205) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 16913318012) (lf 129205167022243) (lf 129205167022243)) (lf 12027664488512367419398) (lf 15638257863)) (node (node (lf 117110136283283) (lf 16644087928) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 1679557) (lf 62129722662989)) (node (node (lf 4093878299) (lf 16643981329) (lf 4093878299) (lf 4093878299)) (lf 1116994424628641944) (lf 118761551593620) (lf 508967238012370992)) (node (node (lf 95119098552483) (lf 116560715481146) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 53332690001951) (lf 139654621692128)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 139651399532616) (lf 100616656707747) (lf 100616656707747)) (lf 34088887451680) (lf 140202699612375)) (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 119311039013063) (lf 132506789404841)) (node (node (lf 100615582834835) (lf 14362001415) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 16040714443) (lf 139104396091597)) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 123709622395033) (lf 2089143))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 1843409)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 58829979607107) (lf 61030211084387)) (node (node (lf 101715094446217) (lf 16912539772) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 13503584176538449985582)) (node (node (lf 6509830173) (lf 100067638165556) (lf 6509830173) (lf 6509830173)) (lf 68723570810909) (lf 122060489179290) (lf 2072813))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 468429893160960036)) (node (node (lf 46732801122323) (lf 14630821978) (lf 46732801122323) (lf 46732801122323)) (lf 7583703087) (lf 5436448843) (lf 130857655943338)) (node (node (lf 120409073885339) (lf 14630469649) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 6107586627) (lf 9372026984762366017710)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 16980287645) (lf 17114833121))) (node (node (node (lf 1417349) (lf 3162439) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 6641530511650192507012) (lf 17046741118) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 5436465227) (lf 68726792429645)) (node (node (lf 10537361557) (lf 17046839422) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 51682885648406) (lf 16175177905)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 69825364451415) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 125358553464916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 9371954918371161194702)) (node (node (lf 1695919) (lf 3162479) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 128107668906181) (lf 132506789388489)) (node (node (lf 7896026205551489900678) (lf 15033171975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307680279) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 9150593986187843141784) (lf 1144050660230742198))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 123159932829786) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 3422740499) (lf 12080021509) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 129206509478091) (lf 58830516477995)) (node (node (lf 7969822190145161576596) (lf 11274616849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655833) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 123705863938201) (lf 117659824472116) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 15101288605) (lf 8523726942))) (node (node (node (lf 7379382255801213173892) (lf 3211569) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 7315529805) (lf 62129722712141)) (node (node (lf 120409073868947) (lf 15301640209) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 5704925252) (lf 62129856946281)) (node (node (lf 55528894275619) (lf 125356540198966) (lf 55528894275619) (lf 55528894275619)) (lf 8523341879) (lf 1135030265628426396) (lf 16980582641))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 139654083887216) (lf 4094009387) (lf 4094009387)) (lf 8486466154191170060422) (lf 62129454227497)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 5302214727) (lf 132507057873125)) (node (node (lf 1319069) (lf 102264782405656) (lf 1319069) (lf 1319069)) (lf 279256166205636650) (lf 999917878962077846) (lf 16174948529)) (node (node (lf 125906229469349) (lf 136351925076026) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833775) (lf 69825364418639) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 270353) (lf 3342703) (lf 270353) (lf 270353)) (lf 3288719403) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 13745439023113) (lf 1884167) (lf 13745439023113) (lf 13745439023113)) (lf 279253966913847318) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 423388398255423514) (lf 16712016057))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 131956025983066) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 1876069)) (node (node (lf 10403094675) (lf 12482723845) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 120410416439491) (lf 486447590205374506)) (node (node (lf 1269787) (lf 12214255633) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 8855446076609772716176) (lf 140203907735759)) (node (node (lf 2617548835) (lf 15436513332) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 16980336845) (lf 2089199))) (node (node (node (lf 630801) (lf 3277117) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 127558718357668)) (node (node (lf 86321931657363) (lf 15704563818) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 1679563) (lf 59930565189677)) (node (node (lf 981886983818403986) (lf 15704342545) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 5704810516) (lf 62129722499121)) (node (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 69825498701915) (lf 1144052860462170336))) (node (node (node (lf 385031) (lf 3342667) (lf 385031) (lf 385031)) (lf 4094009381) (lf 44535120453701) (lf 66528037642281)) (node (node (lf 47830836387863) (lf 12214255623) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 7449731143) (lf 139104127639781)) (node (node (lf 1302559) (lf 119856968712216) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 123709622509769) (lf 679987)) (node (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 105785658223678075989245982) (lf 3211529))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 131954818023496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4228259873) (lf 140202833862863)) (node (node (lf 1433745) (lf 3162463) (lf 1433745) (lf 1433745)) (lf 11611234469) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 84022336846697872777953286) (lf 13422878792) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524872212) (lf 14966989007) (lf 139104396091621)) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 136903762026697) (lf 2039991))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 3837174991453258285064) (lf 125358687682646) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 13624729795) (lf 1843423)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 252219172996694024) (lf 16107233392) (lf 252219172996694024) (lf 252219172996694024)) (lf 855785096552431766) (lf 62128917192781) (lf 69826438324303)) (node (node (lf 53328528793625) (lf 136350717116456) (lf 53328528793625) (lf 53328528793625)) (lf 8389107757) (lf 14967070923) (lf 1024060))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 15436873824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 14362001413) (lf 46730922074131) (lf 46730922074131)) (lf 3288719405) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 10404368998033204142098) (lf 14227767313) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 6107619411) (lf 140203773485263)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 16980385997) (lf 17114718399))) (node (node (node (lf 1417361) (lf 3227973) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 17047535742) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 15638257831)) (node (node (lf 99516339658901) (lf 16912449541) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 15906480325) (lf 62129722662957)) (node (node (lf 2214830101) (lf 16644186232) (lf 2214830101) (lf 2214830101)) (lf 1116994424494424216) (lf 1761367) (lf 508966138500743216)) (node (node (lf 99517145063587) (lf 117660227125306) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 69825498701903) (lf 138555110064352)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 117661971955796) (lf 127004935774371) (lf 127004935774371)) (lf 34088618950688) (lf 122610245099679)) (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 14966972615) (lf 139104396091565)) (node (node (lf 6375858207) (lf 98967321215016) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 9150593986187843240136) (lf 1892567))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 1843361)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 12175256455500821782594) (lf 59930565173323)) (node (node (lf 119309428007061) (lf 17046683655) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813337) (lf 101553901350691461298487312) (lf 132507192090855)) (node (node (lf 6509830169) (lf 102266661453876) (lf 6509830169) (lf 6509830169)) (lf 95509714816837451367415836) (lf 15101288661) (lf 2072765))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 138553498501216) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 486444291670442020)) (node (node (lf 29139004497941) (lf 15033171973) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 5167996997) (lf 1941613)) (node (node (lf 102815008776339) (lf 14630920282) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 6107586579) (lf 9372026984762097385646)) (node (node (lf 29139809902627) (lf 117659958689846) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 1008926177527169180) (lf 17114800369))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 1908841)) (node (node (lf 7822122132367603810436) (lf 1187847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 5436465223) (lf 68726792429613)) (node (node (lf 12684861595) (lf 92369177608216) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 47834259308566) (lf 16175145169)) (node (node (lf 125906229436579) (lf 15436562490) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866551) (lf 52232909938719) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 15436775508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033730115) (lf 9371954918371161194654)) (node (node (lf 927837191354318982) (lf 3211631) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906349229) (lf 128106595131529) (lf 132506789388457)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913945638) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 9150593986187708924056) (lf 2039929))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 125358956118106) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 7181459523)) (node (node (lf 5570224147) (lf 12080685108) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 120410282221763) (lf 495455339820105802)) (node (node (lf 7969822186296669536392) (lf 11275477032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639543) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 1008894837821505680) (lf 119858847760436) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021037) (lf 14698586317) (lf 8523726910))) (node (node (node (lf 7379454313395251101828) (lf 3244337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 83417800140907063963435012) (lf 1884165) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 7315497029) (lf 62129722712109)) (node (node (lf 837756402579759250) (lf 15302008932) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 5704925204) (lf 62129856946257)) (node (node (lf 29140078370853) (lf 15436529718) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 1826911) (lf 16980582625))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 66527500738633)) (node (node (lf 30238247673875) (lf 11275395112) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 6375989323) (lf 139104396091627)) (node (node (lf 12684861589) (lf 109961363914776) (lf 12684861589) (lf 12684861589)) (lf 279256166205636634) (lf 123709622509781) (lf 8892402629997261095088)) (node (node (lf 125906229502117) (lf 138550948364346) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 69825364418591) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 6510329936)) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (lf 3288719399) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 18143619768329) (lf 1884295) (lf 18143619768329) (lf 18143619768329)) (lf 279253416822489110) (lf 62127843434569) (lf 62129856929871)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 51683154083866) (lf 16711884985))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 136354072559706) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926090784102505085681668) (lf 59930162520133)) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 129206509461699) (lf 495454789460115498)) (node (node (lf 50031738724379) (lf 12215001142) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 5839167571) (lf 140203907735727)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 16980336797) (lf 2089183))) (node (node (node (lf 630813) (lf 3309887) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 15705358442) (lf 129205167038635) (lf 129205167038635)) (lf 47834058006599) (lf 129757741613220)) (node (node (lf 99516071190675) (lf 16107044869) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 15906480331) (lf 68726792478797)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 14564368581) (lf 508967238281003088)) (node (node (lf 88253503491431971867082756) (lf 138550679928886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705591) (lf 53332690034719) (lf 139654890193136))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (lf 7315234853) (lf 44535120437257) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 7449862223) (lf 130307900350669)) (node (node (lf 2214846491) (lf 123155503644696) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 123709622509721) (lf 6577340466)) (node (node (lf 25841275035683) (lf 123158724870216) (lf 25841275035683) (lf 25841275035683)) (lf 1144019321196232862) (lf 123710025195735) (lf 3227913))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4094042145) (lf 140202833862815)) (node (node (lf 1695889) (lf 3211615) (lf 1695889) (lf 1695889)) (lf 12684992683) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 84023517438318590189256710) (lf 14227767303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442524836) (lf 13893198023) (lf 132507057823949)) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 119311307448473) (lf 2089191))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 3837174995301750325256) (lf 15436791894) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 111063963566275) (lf 15101321377)) (node (node (lf 1712273) (lf 1187845) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 58829979623499) (lf 9150666052579047833768)) (node (node (lf 252219172996677640) (lf 16643981319) (lf 252219172996677640) (lf 252219172996677640)) (lf 1515577) (lf 62128917192777) (lf 69826438324271)) (node (node (lf 6509830175) (lf 138549740404776) (lf 6509830175) (lf 6509830175)) (lf 8389107741) (lf 14967070875) (lf 8389492796))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 128657893703776) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 486445941139456068)) (node (node (lf 29139004465171) (lf 14362386518) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 5839151171) (lf 140203773485231)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 16980385949) (lf 17114833145))) (node (node (node (lf 1679505) (lf 3293509) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 131957099724906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 16040911015)) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 1941709) (lf 68727060930637)) (node (node (lf 4093911069) (lf 16912621692) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 52232641372183) (lf 16175194345)) (node (node (lf 125905424130211) (lf 119859250413626) (lf 125905424130211) (lf 125905424130211)) (lf 96114251522628260181950494) (lf 69825498701855) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 119860995244116) (lf 127005875314855) (lf 127005875314855)) (lf 32989107322912) (lf 140202699612367)) (node (node (lf 1433759) (lf 3309923) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 14630469639) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 16040714439) (lf 139104127590605)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 9150593986187843240088) (lf 1892535))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 101716705222823) (lf 138552827412566) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 3422724115) (lf 11274616837) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 12175328513094859710530) (lf 61030076801099)) (node (node (lf 6789122479188201341064) (lf 17046757502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 123709085573325) (lf 140203907735787)) (node (node (lf 87046200935750735069642768) (lf 109963242962996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 15101288653) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 139653010145376) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 486445941139210276)) (node (node (lf 46731190542357) (lf 15033475168) (lf 46731190542357) (lf 46731190542357)) (lf 7583703085) (lf 7315497035) (lf 62129722712165)) (node (node (lf 120407194820755) (lf 15033171985) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 55528088969251) (lf 119858981978166) (lf 55528088969251) (lf 55528088969251)) (lf 4228309039) (lf 1135030266031079580) (lf 17114800353))) (node (node (node (lf 1679517) (lf 3227975) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 66528037642341)) (node (node (lf 7822230220957683957892) (lf 1105937) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (lf 34638576115739) (lf 14564384967) (lf 16175145137)) (node (node (lf 99517413531813) (lf 128655343566906) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 69825364451407) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 128657088397396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5570601027) (lf 9371954918370892693662)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 119311039013001) (lf 136904835899593)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 279253966913945622) (lf 53331750412365) (lf 9298240007367613317292)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 1794139) (lf 2040041))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 15436824666) (lf 128105521225897) (lf 128105521225897)) (lf 55530505183301) (lf 7181459491)) (node (node (lf 3422773267) (lf 12214255621) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 129206375243971) (lf 495455339820105770)) (node (node (lf 7969822190145161576584) (lf 12080021521) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 1008894837687255184) (lf 123157382692916) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100906021021) (lf 16980336853) (lf 8523595838))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 129757943210180)) (node (node (lf 83418980732527781374738436) (lf 1884293) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 14027432139) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 1884177) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 46734747664404) (lf 62129856913457)) (node (node (lf 55528357437477) (lf 128655075131446) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 53332690034775) (lf 16980517089))) (node (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 66527500738601)) (node (node (lf 47830433718291) (lf 12080021511) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 7449731147) (lf 132507057873101)) (node (node (lf 1286293) (lf 116558433779736) (lf 1286293) (lf 1286293)) (lf 270248416591036442) (lf 119311441764553) (lf 811091)) (node (node (lf 6641602578041397330052) (lf 139650460008506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 860289795624386718) (lf 105784551419033653416149022) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3326229) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (lf 6644392003) (lf 6510329888)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 4228259887) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 18143619751945) (lf 15704342535) (lf 18143619751945) (lf 18143619751945)) (lf 12819308727) (lf 62128917192783) (lf 62129856929839)) (node (node (lf 8191210140627843104918) (lf 15436415016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 51683154018330) (lf 2072701))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 138553095848026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 84672462880915) (lf 13422862408) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 12482723857) (lf 50031738740763) (lf 50031738740763)) (lf 8120639541) (lf 6107603027) (lf 140203773485287)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 15101239501) (lf 2089151))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 16108011632) (lf 102816082649251) (lf 102816082649251)) (lf 47834057990211) (lf 1062977070777794724)) (node (node (lf 117108257235091) (lf 16107217008) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328720) (lf 14027432133) (lf 68726792478765)) (node (node (lf 2214830107) (lf 16107044881) (lf 2214830107) (lf 2214830107)) (lf 1116994424628740264) (lf 14564368533) (lf 508967238281003056)) (node (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 53332690001999) (lf 139654890193120))) (node (node (node (lf 647199) (lf 3211601) (lf 647199) (lf 647199)) (lf 7315365933) (lf 468418346611163204) (lf 66527500509225)) (node (node (lf 47830836371475) (lf 12482723847) (lf 47830836371475) (lf 47830836371475)) (lf 270246767524986916) (lf 4058707078566841499718) (lf 130307900350637)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 119311441666201) (lf 2089209)) (node (node (lf 30239321546787) (lf 125357748158536) (lf 30239321546787) (lf 30239321546787)) (lf 1144019320927797406) (lf 123710025195727) (lf 3178765))))) (node (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 138551887888456) (lf 96218610196643) (lf 96218610196643)) (lf 34088887451696) (lf 122610245099727)) (node (node (lf 1302663) (lf 3277151) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 110514274869385) (lf 132506789404873)) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 14966972619) (lf 132507057823917)) (node (node (lf 4228112407) (lf 138548666662936) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 136904298930377) (lf 2089175))) (node (node (node (lf 565253) (lf 3326231) (lf 565253) (lf 565253)) (node (lf 3837174995301750308872) (lf 128657222615126) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1613893) (lf 1843417)) (node (node (lf 1204243) (lf 1089553) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 58829979639883) (lf 1925227)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 3825655861) (lf 101553310987325458780586000) (lf 13503521126143666798638)) (node (node (lf 2214830105) (lf 139649252048936) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 14698504347) (lf 8389492796))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 131956428636256) (lf 58827026571307) (lf 58827026571307)) (lf 117111747322053) (lf 486445941139456036)) (node (node (lf 46731190509587) (lf 14630469637) (lf 46731190509587) (lf 46731190509587)) (lf 62125695688745) (lf 1679437) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 5839151123) (lf 9372026984762366017742)) (node (node (lf 93469629776035) (lf 109963377180726) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 16980287693) (lf 17114833137))) (node (node (node (lf 1286277) (lf 3342661) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 136355146301546) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 15503777959)) (node (node (lf 117110136348821) (lf 17046683653) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 1695823) (lf 68727060930605)) (node (node (lf 4093878293) (lf 17046683665) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 51682885648454) (lf 16175177961)) (node (node (lf 99517413499043) (lf 123157785346106) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 52232909938767) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 123159530176596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1597507) (lf 140202699612319)) (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 114912455598217) (lf 136905372803301)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 16040845519) (lf 139104127590573)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 9150562459341049888920) (lf 1761463))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 139652339056726) (lf 97318121824393) (lf 97318121824393)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 1812127763) (lf 11275378728) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 113813212455107) (lf 61030076801067)) (node (node (lf 7969714099905612644488) (lf 10201735192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655849) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 116560312827956) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 16980386011) (lf 69826438225983))) (node (node (node (lf 6198790635083801870468) (lf 3178801) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 15436906596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 130307766132933)) (node (node (lf 46732801155093) (lf 15301640197) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 5436448837) (lf 68727060930667)) (node (node (lf 120409073901723) (lf 15033573472) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 46734814781461) (lf 1974385)) (node (node (lf 29140078338083) (lf 123157516910646) (lf 29140078338083) (lf 29140078338083)) (lf 4228309023) (lf 1135026967093543068) (lf 17114734817))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 7896134315035445444742) (lf 62129454227529)) (node (node (lf 7822230220957885309060) (lf 10201653272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 10805813397) (lf 100065759117336) (lf 10805813397) (lf 10805813397)) (lf 2287666513556575436826) (lf 14430036119) (lf 132506789224625)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 69825364451359) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644342851) (lf 1843297)) (node (node (lf 139273) (lf 3309935) (lf 139273) (lf 139273)) (lf 1433647) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 252231819058266134) (lf 62127843434573) (lf 1957999)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 51683154083914) (lf 2039993))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 128105521160329) (lf 128657491050586) (lf 128105521160329) (lf 128105521160329)) (lf 55531042054213) (lf 13060772240729089523746)) (node (node (lf 10134659219) (lf 12214902838) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 129207314784459) (lf 495455339819909162)) (node (node (lf 7969822190145161560200) (lf 12080783412) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 14698586269) (lf 69826371108926))) (node (node (node (lf 368657) (lf 3277107) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 129757943210148)) (node (node (lf 83418980840616371454885892) (lf 15704342533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 13758980293) (lf 59930565189709)) (node (node (lf 981886983952629915) (lf 1884305) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 46734747664404) (lf 62129856716849)) (node (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 53332690034767) (lf 16712081633))) (node (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 139654889193596) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 66528037642313)) (node (node (lf 30238650343447) (lf 12080701492) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 6375989319) (lf 132507057873069)) (node (node (lf 1548445) (lf 117657945423896) (lf 1548445) (lf 1548445)) (lf 279255615845777434) (lf 119311441764505) (lf 811059)) (node (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196298414) (lf 105785658228184424664121374) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3162391) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 119861129461846) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 53332622835744)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 8560262142083443769480) (lf 9150666052579048063176)) (node (node (lf 252219172996694036) (lf 15704580202) (lf 252219172996694036) (lf 252219172996694036)) (lf 12416639143) (lf 53331750395977) (lf 69826572574799)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 50033282596890) (lf 1024108))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 139652607492186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 55531981545509)) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 50031738707987) (lf 12483436602) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 5704933443) (lf 131407411994831)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 16980386005) (lf 17114718399))) (node (node (node (lf 9887797121271134814212) (lf 3178821) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 16644882552) (lf 129205167055019) (lf 129205167055019)) (lf 12027628456416746422278) (lf 16040927463)) (node (node (lf 99516339626131) (lf 16643981317) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026295952) (lf 1712333) (lf 68727060930661)) (node (node (lf 1946378261) (lf 16107315312) (lf 1946378261) (lf 1946378261)) (lf 1116994424628740248) (lf 14295802005) (lf 508967238280806448)) (node (node (lf 88255274414894044026257412) (lf 109963645616186) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705567) (lf 69825498701911) (lf 139654890127584))) (node (node (node (lf 9961593105864873607174) (lf 3244369) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3984766962290204688420) (lf 468418346611163144) (lf 132506789404901)) (node (node (lf 47832446984211) (lf 12483354682) (lf 47832446984211) (lf 47832446984211)) (lf 270246767524986900) (lf 14027448523) (lf 139104127639757)) (node (node (lf 4228128799) (lf 15436283928) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 123709622493385) (lf 2040039)) (node (node (lf 30239724216359) (lf 15436677192) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 140202833862875) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257c40689470a8617545c18baf128224bc2b3856908ae03c45c9480d80c6252c2df894f1636257c406878712d120364ab878b128e150c2ec8b8311d602543d887210e3e18743da817f00fe203444d886d0ace165c20c845e9637018c2df894f12961eac3d487c712d2176458d86ad128d2c6e58f87b4927f029405186cb0daa1dcc395895a80c7018403285cd129625940318953170e251c5ca895f0f9e25a43cf87a30d960e243564063970e018a3a6c7170f65018e0318b9f12d1018e3a6806307121e8c4b24063928e252c2f4874d0f5a020c040806300c2021403287b50f622be41e183cb0e2e24ec49f837f0702055400b801904ca130436086f10f061f6a3a6c74d1636257c5c4867f12ad2c6e5d3894b163625045e185bf128a14f45df80a5013e2a9c25046ad8bd2150c3564bc3963625045d3806100ca172c5608bbf8d06255a5ddc5430baa159a58dc94b17761e1c58d4bbb97761d3c3d487ab129625a45df894f0b7e251429e86ad0bd22f064a38b878f16255a58fc3d1163d1ab6356859b0f6a04e41e1836d170d2efe30b87e09583029404f8ac097771df44b4894b0f02251c2f4874d1776256c3e88b6712bd2eee04280650df21b0426084210f2a19523a6c083010a1d345dd89630f8a1dfc3a54bbb8f521d344af87171296255c5cf89691776251429e8aa70caa196c33586830d0a07244a08933068e0b3c2a8876108f6089a5ddc5bf17752c6e3e4894f128e175458d4bbd8baa2e0a3a6c71712961d343968bbc8e9b1c5c4a5874d0e662ef64b487d51777253c2ec87b08e9b020c04287c70e992e9e3138ba6977307c43428658976f0f2c3d94bb58d9a2ece316864697631a1432a4bad901a01fa5d4c67f0ca92e9e4a5806100ca253c2e585cd174e15dc2c28947128217545d48b1b12d12ea62bb8947022a2ea42a185d515ba061c3d882a911d602542cb859b0ace13c4057807f101e22544128af902052e9e5d68969125e253c5d789470aea2e9c4a04baf8baa2de25d6c94f125e2eae2ec8b78975317642bb89470a8615a25d3c7c712be2e962928ba38356188258dcb8316352e8600c815116b12e7e3c28956973b1b3c3cf4b9b8a862dba5c9cb93025d2e661cb87a2972f0e243d14b958dbe1e7a5c9c55f09312e4617082fc971f03841854b8d86c20c22200c4010c392e2e1ae80e506c12e2605280a30f521dca5c3c381127d2e1606783009707149430d46ad8b2e1dec3d884a30d5a1c5c360895a97030e2c1b94b7f88ae159a5bec135125d2dee05f8b5a96f306ac30e4b7783ae0c0a5bac53b0ad12dce3e485ca96e319544a94b6f81f615a25b6c2cf0eb92dae38b877296d314ec2a84b678e321ec25b2c77f12ad2d8e0d5812496c310dc2aa4b5f8ce62ad25aec4270aa92d6e29d85528347068c30f4b59898616a25abc3cb15912d562ef87b096a70ba418a4b518a4a1d8a5a7c3c50626086c2034b4d81ca0c2a5a5c4350c892d2649d878d12ad2d1e07d8b45878a0c525a1c2f10ef52d0636a87a0967f14fc2a08a90967b18b436b84390c892cee174877a967318b4366866d0c892cde3c6893a966b00244208b33913e1fa254bca9700fd2cc613c8b2f84e6101a596c5df16571e144b44b2995f61e2c4a34b2784f209cc2064b2585c20c52591c1a5079e102a567c0cf159d2c861c58408963f1e3c49d4b1d867a0b8c1c582fc96371f1c4af47fd8ffa017a58cc53b162f033c2a947e78ce62c423f2c7e70fc92c561d087a29627033c17f4b11886e1912587c07f0e4e20444448896961b0924126859b0b2e04ec09f84a9094a2a42438c89d10e10ef621084d708a50eee1de806b07752c2e270844e961313842294b078cb2234254ec5bb15392c1636586549607175430e4b0191ae1b544674aff853e102a57ec3d10f652bee2ef8af987a21ed257bcad3117d2bd6167822695772aec07d88b50f1a234a579c1f10d26195a575c02500462baa578c1f10d261bc432b4ae389da2b8a441c89d1105204e44587f580fe1fd44094abb9576230a577c5250c3d2bb62a185d50b352bae170830095d31c140384ae78de21dca385c44b0ca91c26384870a95cb0ae40494ae389de1ec2385c70b00e120a644e882895c3066c1fe4adf8f6a13ec3d9480b80fe050c405882b913e20aa56ec5df0f692b6e2b384f90f612b6638f87b095af17a43da4ad587620e02569c02700462b3a568c44d00e12b3e29d8554959b0e443d14acb8e1e01c255ec02700462af2564c5d90f69210e44d8842958f0e2c1b84ac585c62b0e012802306012b0622584a0957f226c4364abd8a7a155255dc78b11a5212e417889510952ae6171839705f92ade170832906012ad621b86489567196432b84e30e0e01c2558c2610d912abe31686cd0d692ab636a8a869557136c14380709553094c1c14aa7884e1542552c0bf0aa52a8e0bb8380954303ec18a4a9f886e1542547c00903b22a3a54ec5b900e12a6e36186c90526136c0384a998572071a54bc80b0fd7017c3f587fe8fcb1f940044a95897e1b1a549c0d115230024547c05f0fca22743fe4a8d8cda191a37fc7010dfe01c2545c3db0f652a2636f8a8787421e82231c46309721092542c00900fe1fa444f880a9507202c03f4a8188421b0253fc347131929f6192830514f70ccc19e89a894f3297c527866d14b9) (ReplayFast.packedGroup 6 0x98460386c29867301c36045078122141c36488f704c5142e2858507084906660cc8110984f309c618c3cb0f6930b66168c2f94d61b5452c4c2d94d6309452c4c2b902e30a636a8644984f2be44e24c258c5a191248fc91f14ca1b54529497987b61ed2496c9eb13a60ba41ed83708c2700b401583088c23184c047861092531d943b386c0924f19c433c8a5480a7027c029492392462634198896a92470d14197896e923f1b3c36f8a509217274448589a8923725e407d89cc922f1734489c1750ac1243e36088f70e2923be0e188ee9217075c55c490786120c1c14781f692070b8c19c81d705f923fe1e2832f080d23ee25f842491ef1b0414386c891e706ac1a2840c91df0a0c0fa48ed85c2309200ec8dd0039239646288fe91c3230447d48d9916e23da464c8e511e5228646688ee913f2384476489d91d2228244dc8d9113d225645e889c911b22cc44d48899156225243bc8d5111921ce468888890bb22bc43b4857917621ca424c8c910b9025e4538856807700a401d4031914600c2049c01f1091014e0148052809f00a4027405180520142024c0970091011e04b80468097025c025404980660122023c033008d012e019804a802b005404940138026024a008c01101250076491801c91ff242c00e48fb920e007247bc8fb003923ce494801c91df244c00e48ed924e0072450c92d0039227e48f801c913b240c00e489b91ee007244ac8ef0039223648d801c9113245c00e487791e60072439c8ff00392176487801c90af23b400e408981120072043c08700390106020801c807f00fc00e403b80760072018c03100392126450801c8117022c00e403d807a007202fc85d00bd002642e8008904f2174413481d90ba207203fc88900fd1fc644487f0908f222443b4803912a200a3f9c8950fe51fbe44a87ee8fdb226c3f6483d913620f2411c89b1045206644d88188ff7226c3fd483b913e21ca40fc89f1091204644f883a901f22744234807913a207a31bc88d0c6d0bce42b82f280ff204403f4803901e01fa02fc80700bd2006400805e8fe7200c02f40098fe600223f8c7f100111fbe3f780088fdb1fb4004450180821402575c32d15d5041601a810485a3026c16841ad813206b206ac02301a9035e01180d683bf00940ef41db804a076a0eec02503b9040e01a8102840700dc1014205806e0812230c03908c1117e01c845e887b009c21e443b804e10ea293c09d0a4d01260108048808f0084023452b813a14aa294c09d0a51012e010804a81a7008c0694ae78cfe2b9a585c02f16152c260178b0888eb010423a446f808211ba238c04108e111ce020847280a700ec0294539814a14e229ac0a50a6914de052853681d300ac07440eb805603aa076c02b01d90b6e05182da85bf028c16f404f8076013a0dac0a10369014601d8050822300f4088410f807a043a10ac03f0429083e01f820e822700f4089444f805e113a077c02b01dd0b7605182dc836702840d94213807e084a10bc03f042d084601f821088a700bc2294451805e114222ac02f08a907de01681f683eb00b40fa47ff89ae1ffa1dec02f077930963bb82eb03b6191a611c6fb0cad30860d5833b0811307e0bb85d100de0f0260ec4bd0d81306e0fc8312983312f439f86c0982f013424f4c15897a1442609c3e10f6530460268136981f094c15f4c0d8df61b0426b8654981706541c04c098a86282a603c6f50dee01c2602c25b06fd2026404807e980712c43604c01850e09921d4c3a90f452ffe15482a706252ff61f185e50f69032e06583a905fd201602f888910092fee2f48bf98a86159a5fbc6cf0f412cce599800890cb222443248639136218a5fac29d05360c4a430c87d113e21825f9c6cd14292fc622b866897df07141bf4bed81f625d25f5c28306fd2fa6130837e97cf110432a4be58d9e28525f1c54314192f8637a86c097bf112432a416b870e0dfc0b58a9a95d31c1c5744869913a21a25eec6470c9a18bc21d4bdb8ce22db21fcc2e907b60dca1fbc3f9011a0fda5ecc5cf0f452f5e1f18bd58be61ed25e9c999148e29344f382cf0796101a280c46f0a0214343b94bd18b92171c0384bcf8b8617140384bcd89d6159a5e5c39113d92f261748bc7878a0c4a5e2c1e50cad2b9601f8ae4978700ac0178560965b14f454f489185c60b844e248178c5a296a404c89d10111ffe21084c28cc3255c59589570cc225944a98bc100c21ffc4a785ab128a14ec2a8843712821e7c36f895f0d0e24fa3ffc66116ca185c34647e9913a2242346c7ad0fb919864a98b6500c216bc4ab8bc10b6a251429d8563014a027c2a8868d084e10dc2c6894109321984250468d92ae2f0403085b5128a14ec2d7894f0aa2109c21c84370862154c59680bf128204544ab88eb014a028404f8095114a159c2b4861b0c3a115c07880a909d6058c24d812d08be1a34192886b1266227c3ff88170fd2017c069800903a60e7417282fc975f01fc081880f112a20925d3c2e305f92e4e1708aa097131b543cf4b878ee62c7e365879e96370b3c3b147a587121e92573c0a501461cac573486d8bbe2e0a406c2cf08151ab63bc85528b9f059430e4065803202ec5ac40638e2e1b0a030c06100ca252c03185cb0b9e1f243d587a912d21ab45e04063974e252c05280a1013e018c2df894f1636)) (q (ReplayFast.packedGroup 6 0x48464f899917a6292c55c8d0e915b22b40d64ab986720e5c3d086cb12062ae452081c918fd343e64f81210fbe2f4e4cc83650fa20e2c19c8bd29a1b195c32d8695089d327e5cc8c9e9a17112c2b04cd58a8a159a61ec09d1879334e3bf878313a5327e0908c9f1862177c3c08994998b150c3bd4c9f8242327c61885df19a932f629d8566993f1f4464f4cbb8836117a64fcc9f194b0f2c63e4c9f87962b743c08a28993b1ea43604c7d871631f2090c1210f3a1f72633c44b0d223156378865494630a14361494981a22d6a486c5230c350cfe33f87030cad0486090833f186224342da8a4a92231484368875a921b311c482c78b1485240609d859a867f0cfc61848ad900620da405c169017203a219fc121067e29cc2ec85b5147500ce01c803318ce24021b3c78b14690cfe09085e30bca17642a68d09067e24346858996867f177c2da8ca5145904860908a4b149230c45078999067e28c462a8a410a7a26641a0894d119624441718cbf0ef6154464e8427148a1be432d81c911de2e9c36386c309461c5c2cf83670f650cfe4cc8341141e2534488859518e60f2c3d98adf07160ca617182ff06e60dc40648185101504860908c310bb224344a48997141a28ec1e58c9e86372a0c40f8250824332ec61882e30bca178c2ef8121126222b447889a31326263462483db151632fc4118c4517fe033c58b8a83060206e466e41218bc6179418d833f120a1654684812113b20f6c66841218bc6179409083dd19890c6e2f185e51a1a34242ef85e30bca165418d89d907b60ca4545838b19790c6e17183cb193e00d401b831b11f1327e1a08cd292871be432d49059286241464f4cc5819e0cfc2f185e505c6048403c8cc506010486067833f05c6326456283010396339401a8033024132ee65d89a3132630c447888ad12620b8c2f285e307961ecc625838b197e2c741ca8371037609bc1518cd8997730c42f285e3197634364a189051432342e1a08c9e99770f2c65d8d09813a02643104cbb8bbe34246398cba9a13178c2f282e307160ce42038373058a165465f8143105e200c3c6891898e70d041ca45198e4231ca1efc3df07ba2a0a23fc51908b611fa63cc2e918f1341e2688a969a0b1e2c4dc4d0389aa14d2680c1ab081133fe49b8011002a004c4464cfd822e18720b8c171026d060e0c180af028533ee415814299f3004c42e40d581560352575c013113d22d657588b498d331a406a45478152151c2b44cf78046008455d812099eb112c32e4cf38a8e02bc2b44cf18d5e0942677c2e3072a0bfc064814295b717c456d4ced89f2159a65bc5e3196d33ae4dd8719137933a60668124818f20245418cdd0aa6154421c84310ffa031c5994ce799ba1542672c8091506339466e855299cb033406187fd085a2cca671c6310c5e2cca670c5df16e9337e58b8cdd8a7e15045994cdb884e196266cc809175a1fb421687fc99af07141314cd58f0228b2669ccc5163933461c58c20999f14ec5174ccd878a2772665c82d105e1fb421687f299930a7c1538220998b1ed42f185e50f660e540e5802505c632fc662853f0aa2331e20b877a998b1fbc3f6882f175a050c1518376998720243fe84390ab133064048bad0ffa10b465f87ec98af0b8c0eb8675192e315a65fc5410192154a216c53f085a154265ec2e305fe0324492896110470c545ff8823020932ee3c78a2a99731544213865a996f2b8c30d484b8286212c1284cb594a61c645284cb38c5a289a658c2590d8532be1c58cad834a10221cac2e3072a32ae06882fe8d770054008803e8d6b1ad426686ba99531bf432d4ca78cfe195a652c78b14c131c6316872518e1327e17183cb0716327a651c1d7174d32860eb864c90170a8c4054c9f85fe0dcc2038c21081202ac0ae82c501aa20645d64c9d8bde17b4644863516662a0c1ee8c9b8e4a1eca62ac3410a7a2534465891105c6075c3bd8c99060218bc31880d10192315264cc34107270b8c1c94c978602153e3ba854f0c9132560e581d3167d324e29f85410fc932462a587ec8ddf1bbc02f888e991f255448c8a96991b19f44fe4c8b88f2186a644c6330a921dea28fc51f0c35321e32c8655052207d2642c2cf080d0e4e1c98c8383a60bf2102c227044a06e410248f3859e23ca640c43d01a620744334c7f8d1e195a63ec2cf0672101a63dc819105931e61ed831498ef2dbc4eb4c758da61faa639c2c70ec131c63238a830dae1faa637c3cb15b931b606a87ef103531ae09f8a9098d320644004c678a4a11fa632c09d0132187a4a5c94b002a0044009884898c7106c275855108f2133c62c4c6185c61dea62fc7ed105931760be80af02ba050262dc43108bd0026318800898b310f442f886990d2117a411c8231759002601c84f108be00244374c5785c61dec1808ba70c5e18c406880c9072631563f287fd18a710e42a84c518baa278a627c9b30baa26c2626ca0f141a17545054c4b868e0cf44c54c4998920cd41a089a89893262c196898c92070e2c4814c47988e312451885e9144131262ec85df143d311e5268a2f0baa28fa622c2e90625310e12a86c498830f141c88406987f09840b54c3d8a46147454b4b4190e62d0444d4337866e26341a5896e866f0cdc19a896a9877275436a89d098730d2c0228226986f296433a89a6986b) (ReplayFast.packedGroup 6 0x2c0348067025e03c40898dab1a620c5c2b4856b02f20e2427b82fd175a06e4590c8430405019e45b800f001a002c0cf8b2100ce215a590c327078a2c82033c19f116e0c9c03383891a0e1022033c0cb115606bc033800b0f9236b46ca83809b631c643d94dad80ce002c1fe82b5070a36562d7815480d322dc19380cb11560bd40348067005600a4007800d001623241e083a11b5604bc0cf840907a236544744dab916e158c1708327001e003400580f10226064418a8197078a0e0442b4d8d819622ac2c08bc2831f00ac014800b026604dc0c781129a0f0f446c64c21914e228c3d3c7b515be204a065c00b001a003c06588c1019e154c29d88e50bf31e2c43b40cb81962334007800d001617e42d588488bf31e9c61085f911d1308657c88b68f4f032c466800f001a002c2fc88e90bd223942b98bc28bf3032c466800f001a002c3e48da88197003c006800b1b5622dc17a811506be0b841938029005a06ac06588c90bf20c4c20581f9058208e442e82cf043a237409280cf11c216d44248b790bb21f1c47445f98016003400780cb119222dc0d583d111d22de431085f911c216d442485d511ca2f0c2ba87c7117a149400e45f9916e0f3445388a3079e2de40d5862109da200c44383d11b5a2c5c29e85f8819722dc0d582e1064e0e8406582fd18422c9c1e683cf0356229c451801f16f21e9c31084ed1a0d36ae45b82e1064e003c006800b1b6223246d98db507a223846d588e89b6b0e845894dab9b5623340d58bc30b0622f431085250f9623726d9c00b001a003c6d888c9074236ac46681ab116e0c9c2044db18016003c0068db10f0223926d8cdab119a22dc007800d001636b447085b5109236be2a185d516dd36b645b80fb03560c9c067811e9b571f4c005800d001e36a658a88c89b4f075c1804da58e322aba6d1c72310110f8e1f1831503121ed26d0c6e90f3d367e05581409b3b0e9c68a4d9b8b360f0c09c838090b31fcc42c44ab882612aa6ccc1010ad12c1e335802f005a19b45834d97801e00340058d958f0a21da657c3c9195d364e29e85529b231c7c2f887b69b1f102c0b284069b1b1f244744d8b899e2da26c4cd870812058c5ad4d8782ce2d6a6c2c71f1b07178c3d84d8185922ffc3ae4d7f8be22b626bec3910f41356e017802d1ab535ee0ec839d05f90f861f08bff0f6535e612f86c29aef0f441894d758c761e7a6b9c63f0aa918ee3bd863b0aa135c633a81d70c8d35be0cd8195070535b6649883903b535ae31786310fc935a63ba855491ff0b3c47f4d67826e04cc0c781b29acb1bcc3604d63997e07640e88d6181a2357e21c84311521357658a888c9ab71b2c36f865b11a135663758d5787461e9a5d9c1d91765355637e86fb00e1354e07283069aa30e2418543b9876e0ee40384d4f819e15526a6c41f08e9352e07d89889a9305b41c24d4787020a141c34d4587020e1415a8c009a8707c432b4d41859e19e43b04d3f8c8e34f63bb82fc9a77132c21d48a1929e004c00888a0951f07445474d39874e34de37587a09a6b18c4172877a9a6700e43f584f703162a0a698c315054a0c5a22cc54508b215aa060c0c105ce0bfa568c56102ee2b42697c04d0939328e1a08ca29a5b11345d44d2b8bda1ec2694c53d0b35349e3c58a2c9a4b1f5451e4d238b7e16ac51e48f18cda266a18dcb9902420c6c47887d3134934761648406994b121420f8450926334745414813902617d2478c31b02421f4c6528a6e8727108c282846e86370b8c1c989a5126223c44d189a107960e2c3da83dd0f662b7c38b8719133e0c6c4cd86f90d8609141b8431b87160b8c58e837106e607440ec81850635348643d8526813b027404d876087bb0f74565c7210f651c363868aca9a3f10cc23e4d1d99c61dea68dc039006a15aa650c4390dc232824aec6cd0c890e4e19c8c311a360e4a490c4330aa10e4e19c82e314da248446d895d07960e2c1c98b1d05fe0dcc1b88adf0f66072c0c280ab02be0a8c03f880315062ccc426882f04a232240a14d1b87960e2c6424d198dca1e7a68bc3991a2b1b9c3d04d13884e2da2688c29f054e0892682c27b0f4133be36e87a099971e0c4d44cb9868a31ce0d5840a824304844da89c307962b7462bcd0513612d3e21084d708a104865cc812086eb1dfc5314121824229dc1ba89a707161f4453882cf134e23fc3c189dc86eb04844d389671256239c53a8341169e28741ba8c5714b10dd60908a7714ea2d3c50e8c730ba61f843818b1d039232e438181c90f560e2c50e896911d20b8c29e8a3f153a196c32b876d0d220a54585824508420dd409c85a89933148c269875a992b18d43bd4c73824229344d38a75143a259c49588e70fc21c0c30e861b034a0b8c1a0838b05fe03246398c99163a072c66581c919722c740e5838b18e632641a082e30a7a3254677851506e60f1c6604d0f8a7a154264fc6330ef531b631987ec969f04844d38a75068229dc171838b163a31b464f878f169e277264fc5b5188d31b60908a4d134e29d453b854d1256239c5bc89890b6a327c51f8c6d145d327e2bb89a714ea0d041c58ca314b20b8c17f80bf0ac2112c029861d033e04dc097810d06b931b61c5834105c6150c3bd8b1d05fe24042b381cb0a8e106c6364c7f88b233525e9c1a90c392ae605481048243))) (q (q (ReplayFast.packedGroup 6 0x2e3602f888f0dd918f631e8d3c911324bc009801500222222583c2e1064e0c4a574c49116152b461668a968773104466a400b80160ee2386c00b0e192ace0058d549557002c56846bb80161aea54ec00b18692a6e0058c3e8113002c0444a91801630ca043c00b010d00f6005803c8117002c045403f801600fa020c00b00812a3e0058bd091d3002c57448dd80162f3a0b5c00b02d523560058c068e13002c38448d180162a72466c00b155523160058ab280e3002c03848c180162a6a37fc00b0dfd22f6170877a9177033c0d585f9024a337c3fc804a916f358c5ad48b38bd21ec2457c62d0ef522ae2c2812e914f135c26048a385160b7244fc3491a012176141826290a70cb45c8485187a21e3446c47a58be60f543db479b887210c454747598e5619a227bc56b09ee15a23a0c0f90ad2060408f461383aa073454845f983a20b94180457d81f6047a2a7c7411af114ae2f48c30891317a45b3447f873a0764181443585e20dc2215c3a50f4508e62a1823886a310ac31786488537144c24d42398bd215a210ec1ab023d06fe571852a831f0b2461e411787aa2a5a065c5430baa15a2033c53b0ef500be29d856a805b143c360402b82fe06043da402986a20c22005c8d50f1a002a00fc719176d003e1a68308801b06fc0dc82fc8017003c005800d10ee007c468811711ba00bc016867f0cb1007e007800d0016045c46e8db5116e184c03388b3005200b411c840708120b0410e88950912231400f869d0536090c0fc83551905007e3098db5001e003400580cb0472102410e88950912231423f8407031e09dc45388a3003e217401582c5118210d42a788ab0b1223340d2857d175a20042ee84d10c3515f6007800d00161e6c44f88b70c2636d411c8409031e101c13b821d112a11fc24488c510ba0b1401588c1086a153c29d867500ce228c00f87fb1032012406985550c8610c411181fd0fd9153e29d8db5116e184c45388a3003e03ec0d08b6f063215ac27b81fd19b11226065800f001a002c2be8579111206ac466447f9b6a22dc007800d0016032c30982ed062a03cc07f88ab0afa239221ac00f001a002c06586131b6a06a46c488cd0af2239210dc2ed0a821dea0c7c00f0016003410e88950c2636d40658239080e0b0408b88dd0a9e07e40c7829b10ba086c32388d50c5a1a1c44d872b0f4219a446484890de61dca015c79b0196019c459802b005a16145c6429b805200b434e823c843b184c6da800f001a002c3cd889f0472101c08b8673043a153c14d85f908fe10d432681b90436080c168884310a517e611c821d0a9e07e43098db5080e0b0408b88dd005200b416588af11aa1a2411e454f916e003c006800b0c2636d403388b3188a215c3d085f8843b184c6da88b7001e0034005879b113e08e420382770ce6102403388b3005600b43ac847f086a13443748481119208746cb88af061222ec1aa82e91112046c18a447f801e0034005879b113e08e43ac86730c2636d420484070a9e11fc4704759916e003c006800b0c2636d403388b3188a23a22fccd97119111fe453801f0bf21fac428802b005a019c4598309022e1e6c065829b05a208641b0858108fe069446645f9819606a40d388cd0b0222aa23fc02b005a019c4598309022e1e6c45388a3003e1ff43f58809106621441688219043a0d8408a85f9035a11fc462454f801e0034005879b113e19cc3098db5116e08e420488a71146007c21b85590aa2058c3bc85410a7e153c400831303721fb211cc067116600ac0168d50833f18842768528822f003c006800b022e1e944644117833e2334007800d00161e6c44f8db5116e032c3098067116600bc015802d1b2e2c1c184830b11760e241748315080e102416788af06aa222407d8117023623942b98579118222f446a8bb911a210dc11c8759090108e621b8d690fcd067e6da88b70c26019c459802b005200b46d98389080e102416082cf033e06ac45788ab06aa04b411c80f103f20c626dac00b001e003445b83c510ae019c4598d97119200ac0168db48f37032c03388b3005600b43cd83089b6b2e5c18540cb80ce22cc015802d06160e2445b800b001a003c06582e911d3215c6cb88e89b67019c459802b005a0c2a6cbc02b005a356e1d8830a99072224610c0fb06312f0e21885508197019c45988b70056003c006800b005a032c1e2885706160e241d888e98f4623223d2cd5b00ce22cc015802d0f4a0c2a065c0cb0c27019c45983250c25032e45b831501e2019c459802b0052003c006800b005a0c2c1c48409080e067c0be8bf5025e222407d811703562f0c460800b001e00344728d930f0e308447440678196231403388cd1b2e23a457d88b6966b0e74641445d88ba2cd41014b2f873a2cbc17e4dad873e36ae0d484088aef15dc2b040cb819622ac007800d001636ac2fc88e09b5722dc3c388e907a2019c46680cb064e158c17088a7114632fc5fe87b315be208a6cac25f070d17e62bb8bc280cf002c007800d00ce2394007800d001617e26c6c2bd07f9341e12f83ed070d019e033877f11a932ae1708327079e040418a421f873e32aa0c7c2c103f200a4016866b043e08f445740698be2116c2b340678c4e0bd406588ab0ac6063c1ae82191b1a230429d88b70ac6032c45582e1064e229c451802b0052) (ReplayFast.packedGroup 6 0x174210ec0cf067608725e0c17307812efe0308013002a00444644bb5893a127c26e84528d77018435d4b138eea318a1a1c34316250c6e3d6831a86970cc41a54bb38d4e30aa5c9c32b17252e7e36c8bb28e9301840b480708e8f1d1c048874897231ddc5e74613804a184a3cdc0250f350c6e17a831a895f12bc6de4b7d91a6323a59ac62d1b710ce619c8b3496e31c14696441d8ce23282004c41d0011141e2878506813f18b404f4b65882634ea5a9c2b319ad21760e1885c969301840098011002a21da595c0dd01792b960308ae48d77004c35d4b29943629dc6708a2c96330f6c6224b11835615f257ac32717212b9e05f855895b3176430d411999be0462568c0e515330d5418449698baa165a4b2c3d1160d21660e181f6875721641d549638e9e1f8a4afc2610d85256e1e28b5292af0d542c280e51821254e204840d053a0b42030c06112ad253e1708316928f18c40dc86468e532a64394494587120c1a030c061165525063368bb487330e6469b406180c2255a49dc4d10c4109d613a82d092671794475c3d50f69229605482fe8f6f191c1c481c9060901863c680608cc31b8c3fe406192ae24ec0308b29129d15ee38c8bda841b176457c41198e421d82040c3a105c20bfa030c081128a16ac03040958f6a020e0c38568810308344b28119010215ec2c48947128214ec2158921023202042bd89470a762e7c4b4820d12ca2d944b18adb15a2045430b88eb012a229456c86610fe61fac40488370f6e06b43d989570e420a7c4af840b068e0ccc499893b0d12020a330c3a30f421bac36e86e712a6256c330895e95b304645b2896315a208344b281150c2e025445288310ffa06b413b8333169109de1d187a104ee1032040cb9f12d22d944b1808117812b465cf896907aa1ed45cf89690be62f02560c3330631252e1648ad08303034c0d681810a8d24fe19882e1069524de3908c1291171fd444585f6925f0e8c68a480d89f633b23dbc8eb012a0f4c1ea8a828cc32b9c4ab458f83d60c2a08ccbc10a76158c10689650a9a04644af87d70f9e258c4b480810b1e15443cf84270d96255c343893f16e10d1633d8045068a2bd208ccbc10a7624bc2b1820d12ca153404a88a50aa6154458c87a30f3e033421384d3126e09f436586df00be254c433865b0caa07240f8866b126604644b4866108ee255c34089630b1e0202330c953177e250208cc7cd12c60d141678c39044e10f408c84110ad514661d1840686a713b427d875a86970f4455042c78e322bf2106c5af00c107ee33c8b6c814b09dc20340a382a20e12050c87d0a51027e3378b10810b2fbc10740838146027c10683530481020656089410102252c63f4081814a19ac28c80f112ae198434289330696371433f895f15822504050809f01060204042880d017e04bc49781fb058e33fc0678b7c83f72b044a08957014a198433f895f0cd61464078868512660d2c406894b15b2027c05080bf025e24bc02280f9015223ac04a8bad03f61eda4a5c0a512ae198433f87ad0106020404287930bd2177c4a5894f10db16bc3ed480d814a255c4368660858f210c49d80f111d62294406892f01ea01143f681fb059e08120fdc2c703f60892406c0a1013e0d3c09a47b78a3203c44ab80a50cc21a14499834b11d6229459988210f6d0d2e050809f06951ede560894112ae0294330867f12be2b646e28685126619ac28c88eb012a203407c8045175a1c8416387b7054a0892406c103030e05f44064dc5814a255c330851901e2027c05080fb125e04bc05f886d8cfe257c560894110da2d6c4a24b3785d607f46bb42f38fde0bca052c661166e259456089410a3223ac05280a3012a22943cf87a30d9609f46e287b50f62061c38b82a90ee6257c38f886d0dca2a0c4a28d870fd5371659b89650f3e1b2c03085df129e16ac4a28b691b87109c32a4b37810602040428b370df21c0c4ad895f16ce17a42ef894b0b5e253a59bc9570a32195421380f10142027c6e189450a76155405f812f166e24ba6e1c5b500c114666e189450a32371209bc137026a02dc0894dc58a76020c0408085047233844a5894f0cc216bc2a88965160b109c582879e9b8714645608941014a028c03085ab0b6a21b44a7896512be177c3d88717170d1466560894112ae198433f895f0a322df643689448a33255c330867f12be1a14499866b1582250447580950106020445280850a7615a411c856b09ee33842f9894b129e16bc2a88965086611e43d1879f04fa361c3f58519150521b603085ab10da253a1a5c32506962df259bc0fb166d2b063308957014a027c3418ac10942344c4a24dc18c921ddc1804d4d893e35342504dbf88ea108c3604dbd8df6110c360850d084936ee1d8837e9b731b343594db782ea2c2c00c80ea9b6b09843634d6386120c140b98d629b670c146cbc3ad075e01c26b4c309060a195c32c817309c6358e149807095331fd444c46bd8bbe1ec42b384f908bd05ae35e8291153205aa6aac25f0e8a1b0a680c25f06fe0af43614cdf853a2b2a1cdc79f0f461b941cd87fc99ab0e041c38177050a01c2588c6cd16213246272817700e1320e2a48c90987f0bbc3bd4c35905e05025a5c6e9169530ce49d80130022005446c4c078f662b7c015829f15052f4601380250c992f3e10d82eb0fd9)) (q (ReplayFast.packedGroup 6 0x22441b98e4e987313846868c389cb739a47248e770b5130e627087e30b6201c43c48e6914c20fd415a82af172e0a523dfc34f06111a2e3df851087e3143c00a42bd9cb60fc42d182bd1d010fc67438e930b5616d41f88c390fbd197e047808d0d16197c6584c398b6a16ac34d87dc87e3396c7438e93087e157c24684e1194a3a7c2da85ab07e21efc6f48cb118711a2e0cb8ea287e716ac3f143f187e60fc43f1868b1d4a1d0c5a44ea5982a2d2274fce5b1d0e12342708ca50e5a2a04229855f0b6a37a460a8cb11d3e30e672683f518723a8e0c980bd010d3a8656689e89d3f0fcc1f88e9d977e2b346e74e8789c211545a784510b6e16a400c8e869c37395c3cf8e1a9cb7396c3de8e9b8f060fda72dc7bd1cb63a662da8e978b561f721ffc09107fd3a2e2b88bdb0b513a2600c84211d21227e44f8a5514ce2ecc539489f8f46292c44f89869cd3023c0c987ff0b51396e1de8b0900323a2472d85a90f82066c1fd819b0b5e39a272dcb09077a0f0c213866b1d16396c7494e95902e2576747895c9d272c241de80191d233a242d44e8f9cae1e7a746ca1b16d228b2745c0191d121f042d44e8982da3a1e0c981528cbf197c3a54e858f0a2d22741cd9706153a060cd87c107f50af615e86c09cff110c18e8db299ef38fc29d8cf6872f1ed44fa839714ed33ae67589c29cfb135c210844e872f29ac5388397138533de3678a26915333dc4544e7b94d61b3c5384b8185c62e0273cc12113e92b1656288b89cef1ffc04883f486c704bc1b14e758ba6109c72c4e6987ee02447344e7386aa0c1a6e9ca5914d618b46e94e7180220072737c33d064e2762736c333139139ae52b8a690c5a2572734c78f0c29392605c8e48920727cc4e089031349137624684dd08a9399e036806f077d39961d089b69cc7174c1e1866b1cb139862fd87dc9caf247c72b8a569cbf09740e34e5d87da0fbc0094e5b8ba639663da8e369caf29a43668a6e9cab29d4729ca5914d62ce45384e519c5a1ed2727c9f113c20d0c4b84e4d857a0ad43614e4b87222fda724c16902a5391e34b8e45824227aa721c99d13d631f44dc4e41826604d40b780ec99a3290c4f58cd1137138fe50b853b145138f64f1853b13c138ee5358a771766296271cc8170c922ecc4dd81d7133d38d60e48e349c6f30b453b4e35902e19245274dd39ba6270a719c64914ad374e4d38dd314b137e61ab8df89c630d5c1824e2f94ee28b42ef8a4a9c4b38945114e2d9486177c5124e2b94e228a42ef8a4692bb29bc534895d14ad205e40b8a4e9c5328ac2ef8a489c4f29a44a08a569c4b177c5204e23860a0c2c1aa80ea9c4318b43244e1b94de386c5394e1f9422285450b8b39143138765158a2314522ce45134e1b94d22ce452b43b5876a01c270cc4dd089d385e27286c09c2b01c425b8a909c271b0c37a88d51b8b365c6e24191832202ec08943d98d221c2a1ebc3d707b22a0a704c0131c1114fe55a8cbf0ab214fc2a84cd783c6335a708c6931bc538362bf8e0c9c1f15dc07284e1151e002c42dc1ed06190f9642d83e499bf337c2054c6b827631aa642c347190915de07285769c1b1a0c6e64e0b829e2d224a9c82902810e5e1cb8bf692271f1c52e485590aa254a074c561122603a2668ccd112fd38260088015113933a60d38ce89c0f0054008801311c938161c78c3c9c0719e44ce42dd848208fc14482dc9c031cc46ffc2d70ee5368e3928da29a3f362c68f44018bbe1e8c2008adc8edb1db43b38294980b0ecc6024d63869a358a6fec349066625ba133c28504cd37ee1678cb89bf3078c1824df78e3e34aa6fac385032605526f9c3b5076601c25c5c30517160c2a587c7b315be2c3a052c27d01492cde1978b369be3055403881930766095c1bf4def949e19d44ce4c9194ae19d44d2406180c2324266ac06119a9358e0308d629b6701846d94d6980c235a2005c06100151c36030870c956701845594aab80c22aaa54ec06115392a6e0308a9a95230184548401380c2004a008c061002100560308014951f018454748e980c223a246ec06111b9235603088d48e13018438448d180c22342466c0611199231603088c4809f0184027405180c20142038c06100e1230603088c08dff018437f4ded947a2b5c53b4deb8de61b126f4c0610b6e16cc0384de7867603026f2c29106152bae030801515d5378e03081f11a8619642718d629bc327746efc78d14c537761e88a709bb70f4418a4d9780c2365a6ecc28f02ee0efa6ebc0610dfe1b0a67cc061002a33e26eac16d17b5302e0cd8c0a9ba7075c3244dd180c216f42e080709b9f01840098011002a215a6e6c0610896195432c891309ca0a440384dcb8a0a108c2604dc9803612ec1324dc780c212dc2d8807097b706445ed4dc582920e126dec25b0d8536e61a4896c9b3f26fc19989a89a770e8c1668406830b167c2cb81851b3d34de1228294967714ec59d4d2d832e02f2681c4ff1a053456083808699db0a0416d4cdf834a30f266bc20b047d05ae03084bf096e05240a8807102d60222650c7b50f62165c15484f5161d30a63168c28991f26ac17489a898ff13642614c638baa186a4c6c3271689242e485898c9873065c1fa4c2b8b5205b40a94c1380d617425edc0bb02a52a4e58a89b68a7f14fc0e88a92979f0ef42d4816d09c2) (ReplayFast.packedGroup 6 0x140c1f985b516161a44727850307e616d45858683084e1e1c2da8ed087e7140c723867f0d060fcc585401d803a2e7444d4e479d7a140c3288ee70d221a4c585855f0b563a1c7234c6f93e629dc5168c6f14953b9e75e87da9dbb2b3461c4ebd8a063b7475e855f0ca229845cb830b1dcb1e8c1c883a113553af62708651084e17443c38c391d1a2e6473b8ebc9dbb1e1c76e4ee3959a27c276ec4270b563b72770ca610f461e7c5e586cf1dbf2b344f74edd94c23adc5b48a249d3b021c74e4edb8f721b0a722c6931c893ace3c78eb29db30dec76bce7f0f65390e3c689dc8637298c18d8e7f1c853b567538a629da70f2c4ef4ed1944a3b3e5b48a129d9b289c5b48a149d9739fc3da4ec9817e0c2a18dc9ef063626f2666cccd13e938a67148a74999f333c50e402d897a00b2763c3cb1d8b279c2ef89e29d870cf44e14ec1869a0c1275fca2516de25fa75ec9b116d226ba75dceab00e12b0e56188b09d730d74096494d98ca253275bcacd13c13ad6167899a9c3f0ba44ec45039c3e140a05bc0b7007917ee1b08906856f1b0415b86c68a0717ec2814eb393d625e44e94eb193a226dc19682fe9d5f06cc4554ead811a1d2a755c74504aa1b0a281c5030fc5373e0f6830499a314243ff45039c3e140a624c3d11389140e28185fb0fb90c7e0f381c706120c7c10a490b8ae21e42472cb4f0d461cac36045038a063aac3c48a610a0613846528451091a2394755872d161237a46588e890bf6157c49486c30b4e095414182850616312404380bd01e2041c4858cd113e20f144ec4c49802233e46e78aeb19fe21cc1c88ca29217224462489eb168a242a647c3c513b522464488c8e9d571a1c754cb4f12513a9e4f58e2d18613a8e5138a451c6a2b72281ce1f0a052ece5d98a608a0717ec2814e93879627a273fc3cb13d5396e1e589f29c6b0f2c4f645038a061f72719c1d71381140e3e385029c3f16d458447c18022054a2fdc5ab1611140e3c28a6106fb3a843d18b8917950dee52e871914b50abe3be87de826b17f428840298f2a00a427087c10842107c0cd8e5b026a1944220837b11a216bc1d982af002a0df429c87e11c661a2a1bec7c10052066c72d81350ca20dec46883b3055e00542d7844508420f0c213867f0f8e387c3038e511d450dee3e08135088a110432880290336396c21084e1084e140c71a85b100e21ef473f837d0b6201c41bd83fd055f0ad4157829486f70f0c1bd85a90ba61ed4751437d8bf616a41be837b052a0abc1fe4e7f8f1a39fc748c9b91cc32c545304e35878617440a485a90ba638cc7304503826a194401487c10842138428185b100e2188c70fc5a906fa0dec3b64503826a138401487c10842107c0cd8e5b088a1f741f68e91002a140c29883f18b5205b42e8413580521f040cd8427026a387c2da8e1a833710843638e4d15020df42d4819b07e1387e26e81350f82107c21080291cb638d42d787e107da0054306868a9c3b387c5b48e1c9c6b00a43e08e5b09ba04d420f8421084e38d43ed83ed0d160052731ca1116d2288a71ace631c670fb43068014826b04d42da80290f82108420f85ab0fba1dac7484dd39c66192454941358f8210840148e9311a204d4190c25b0d8d04d6749802911a216ec2d784e108aa1a743438493092213743e0841f0842109c72d83b31d2219ac71a83fd00320fa40d98015078619ac3b2831d0642144409a85d301d60c1c3da8dd29c6b0ad41578e3505293a4e27084550d0e00a43e08421084e19ac7498bcf0b5216c41be837b00e22a5471a876c9d4728745b48a2e9d37144400a4e9380521f04210841f09ba3a44213819b1cc63934540872f00293a461f683ef002a183439c85109d131a4c34e84509cd30ff472dc19b1cd132ce6598a228f831ef474c87c0982b28b44e089db15d32e4c4c348e58c1a1d0c60a486d8e5a1b0a3e0cb0916161a443de8e5a8d03393412d86c30d8e12f43a5450786fa16a21fdcb151d450fd647282bd96d22382014c0291c9a1ef41fa8e9b05790fd600d83f50a0e066c00a42bd857a16ac1fd42bd8f7a0af4585869110da1a02287c5a30d82143c3a5465f8ab62ba21fdc7bd00520af432886810abe16d46f483f71c9a1f0472386930cbe0fea723c12113e62c544d547c1863a0c22340cb0b0d221f821ffc28506150fd600c84bf1d2100a61fa87c100521e04311819b0c2a1e0c1ff40298f820fd434080290786298c3118e5080530af401483f5033619443038015056a0abc72388d10f560a52730c7b5141229345c18a709c8f0fd43e08e608d031f043c683f6872f16c4038402987ea066c15e8651072e16ac2af87c11d121a043c086151c8e00a41ff4e898f823a641cb47c18f820fd21cbc3f5057a194427084271616343434186910f82393c2e983c3072e3a243c8831d1d253a9650d853b14593a262fd8e770ba10fd674483f49d4726f45ce89ba9d3f0c2c182834f01d53a4e1828b971d193a1e1858e81972e298273bc17502ee0c2a1fac3f50b5616d43de8e770fbd0ffe04783fe9cef1ef41fa82bd0d1e3a621fac2bd0ca213845858ae91a1a124c341869107ea396e3ed8e4f8b5e1f8271ec1211873278471e855087eb13846868c3911a216bc2dd87891cb639a41e181b307ea024415a82af0ffe0a542d48389001604e45ed89b9025e)))) (q (q (q (ReplayFast.packedGroup 6 0x2141de84530c0e2f3c2d880710642205c22a8ca50052109c335878f12ba006c34e8213024f1d9409a40858646049c3e281270b5e0eec04283f30c0e0c8c2dd84210b52138431186970032054c04682df0036023c46886511dce09a414a800b1db239e2108c2ad04210d8e3dc8a8086470c8c3c4808507e6110430383bb024e16ec21085a900321e1c3e386a50272194421387ab1c46274c5098c39078a2da45c089b08647049c2d787e10776049c2d7808507e611041f8858b09c2194400d8421003216ec30385a902a602340c68bdb00521a4c02982110f220c8c1fa80ed06c50fd60058e9e87e31384328808507e610842208127003216ec30385a902a606345ed85af083e0eec745878f0b260fc407683f50d261f82227c3cb19990fd60298eb887e3002c77a4127810a0fcc21086070776107c2d48427024e04ae76e8e8c824f13840b685d117b6189c2b840858776181c2708127010a1a543e68e7d0f8a0fc2042c02907ea2344602802907ea23446a385a7024e04ac1fa83bb091a121446883b30c0e138401487b906fe1444129808482570fd446881270b5e04ac1dd860709c200a473e844f0a72107c2d4814f07661ee434dcc6f06fd0fd6093812b0776138401484270ede11043c383f50d36227c30585d0913f16c472c80708edf049c09586510776181c27084271cfa113c35280190b5205b403883210f0e1a6c6cb8e22824f1e5409342bd9b2e140a093c12b1c9e049a042c441084e2e8415e869908821244328878f1552021415f412789c200a409380710c17052466a41278256181c0148127090a123472c87470c161d24288460b805204ac09384411cb20fd41dd860709c2109c5d0876f0d350af615e814f0c16021a15ec013057a381a3b7c44109223acc554469b87f63a32093c607077613840358e7d089e04ac1908019083e049c1fd8a6082570eec30384e100521a3c3498691025639f4227801b083e1e2466a8923042605b40a7801500e21cec16a8c0e825719441dd860709c21a4473e844f0032107c2d4816d029e01c40938e9107661dac3b28c6f0ed9049e3288d971d063a7c6d980eb0256049c4854493962a26ea09ac5a9029e124c09a8c0f002904d6298813489271dbc16a8e9a87770eec3be86070d36124c2da85b7084e19ac44f83f3003210842d48153011e3b9c74a489f8d36124c2da8029084e19ac73a8e948d370eec2d584930b6a37a430384e100521a54222853907e639646a385a7029e1e04530869b04a62e5c1bf469b8e8e11c42888b4889270eec34787810b5616d4213866b09261e0c71d8a4f144a29845d985df17122912249c3bb0d1e1a6c75443bb8b5616d43f18e991d9a16d42d58de90abe16dc30384270cd61e2424980190036108421f85a90d463a240a9808d1e1a09a41dd81ed15320c2c1c4889f06fa323c4f943bb902e1a8c16c84270cd60eec14a81c91ba53c363968a809d1300a43038e9909c23b3465284930842248c6f4843f0d460b642d485b5029e005439d8e810455248e39c876b0a21124e74c80290f12156c2708ecd0f0e16d42d58de90abe16dc213866b07e60fd42288e8919aa124c0a885a7029e064419081b3025e248c43b825706fe0e24147899f038e07e47864f0f8b6a1f8a766c5b5088a00a41f98de909c233540a888771d67095c740837e9ceb37a472cc749064131be1298e9a9553010401e85708fb30e444fa47498b4e351a311c68f0d361152303c7950c0d182656689e68c0f181c30487488c0f39d43038c6f084e387430386230b5e39d472c85d3084e11043a487850fb10ab615982ac8fb3284c5b48a2914422e0c4fc47498c4616bc3f086078e9200a42d2862311a2396478986070fb239d42708aa908aa1a1c7874aa98cfe188c72c80290b4a234478986070fb2174c75987490cfe298a3ecc3b315511d263e386239cea31bc21386230e923b3430487d89d9b3a347838b9d1d991d2631187491e27138473a8f129e2b04bc1b04f13884e3c4c22a86871da13c4e213867f1da139d663785b51e2639643dd84450cd639d2789c5a509c200a466a4c6f9cb2168c01682b718de005430789290fc139662d284e1005233541f9460b84ae0e1a303c6070c160052637c5fd0c0200525d9ca4f17663c02614cc6f1d463c4c72c8c291c493c4e7498c291cb539d62138e371cea3a4c72d8c291c693c461e289e89e1f174c7658a629e1b3be451189d112fa26dc07d894e855b0ab414a4f0b84a60dfa784c7b51e022d9c6ee4f07942e2da45144f0595f22742115c25304560a5253fc33314fd3c0e57c89da9e032be44ea4eff949e1b5452d4efd97d61ed277dc3d113a92396343868911c93be67108c250daa38ca4cfca6714a226ec4cf89d503ae214a15fc257038d08ae11582be9c6738cc4d24c6d98da2eb277bca6f0e3229da6eecddd13ad2fae1e889d2961709841c343f587e600a41fa84e10abe37a4584cd9717d63a0a3a4c6090fb9197e3c287d887eb0fcc014842709c2197c5848b0b1b2e1944242837f07020c2c1828e7702a216943a480eb024e095c2b883f49deb0c2c09583049de70f444ec4ef194c63bbe1bd8eed95fa274a72fce5f00253bae3968e149dd336d40458ee78d820adc3a54ebd99c228921f9c79507e53a1e36f8d7c9c8f0f144e9450386160c141ac80ea87e7) (ReplayFast.packedGroup 6 0x102a063c0c701da1a8c0b28a4f0d3616e43ea87b5078609a409083b513d51a6e469891912aa11dc3a78a610ed6131c2d68a4317b21e7c3d887b5196e1a6a3b5c76b14c11a6e37582a90d351dae61889eb0f6a0f0c5cb81cc8e8f004467c43b5839a30141da465190f614a22c5c76b093107361c0837f02921db20b2c0ed018e1a8c23b874f0cd61d1c0b287d5133a284c52183470c0e27ac2f288d312322554353858b176e073458781d51991181e37988d104b60ecc1b18d011c160e122c5c3c30b1639fa0e6c5e5161e1ecc1628cc9054e363c65c81cd044a01243fb87f91926314c3f5458b980a23420b2c74701da031c35184770e9e19ac4aa891911a626745098a610b16290c716879f0bc617943d186e90dd60594328886b066a181a435ccc90f660a7415282208ca3073432185590aa2059c59f416592322554404816516f9162e1a386171426234c48c89550d4e11dc3a7866b0b2a10ac6ac86510ac61e3c4e98beb0f662b7c435807b17fe17d43bb858b110921ae409872707c6224c3bb858b8b161faa328cd59142610ac469891912aa28942f885f30a7623943f58651106621ac16283d308161ecc0d682a7044a047408d855518b600ba472ca1308723b4244fc78f1415059643d81650a5218823b7c5e30bca2a0c21587ea8edb096c03847498f1e27223a3c0ed149d14661e987b285970b2c28c46d789a61e7a34dc05f0fd6220454185290056187a34bc7eb075632b454146638506216208bc42b022d031e0638a5a8ca317cc54187eb0c47361c3d1458b88721ba432240c78b1603b44ce8a4f018e2e2453082690f69031e527866b171229842da87d51c5a205c52782691426031c303c78f13a5031e59b87b30e4a086c0638adf11a624644aa8c2508621fb43038bac818f1ecc3928adf11a624644aa86d90c0e031a134c3c317d639fc1d88dbb15aa054446885b5050609a22c9c4f30955162e52d80ed0b16205c335899d1372293c6b886d90dae16d450989b9133a0d0452781d711a624644aa86230e46164c3da83d518e203441cf83028b271c8c39285930c0f179430346238f621ecc0c583d30b26178c303c7d51485164e469891912aa2df406382e5043d162e5308a5b01da15be4dc8aad149d15b66b18e671d8114e61a3834912d514360f9865a891b2c744f540ed891a393c24680850e0603b41fd865a8a173b2c3c78e2c81db12343ea870301da3912084c109007913763658d7c891b29842468493959a27aa042c64f010912461bd87b2891b1f6c3b380ec88db3bcc53a41f58d2203b400e865b03ea07cc0f58e81045605442d387870f7a0dfc1328091011211cc21241f58f9e1a4c47781f51bd2307c3de837e83eb1a4c14787bd08a9049e47786c281db049c7278a6314be0074093865b01da07a446840ed8d26049c00e865b07f623bc0fa828f014603b443b85d31ade1694285801502560f9c77e43fb83e62342076c01d024e196c3ea86910d2607d403585b50ed61d94076887703ea0a3c035826b11de0fec2318a1308da12162d3838488db0f0c62585a9084a2464014814f08e60a5c1f381b30ade15b41ae813111522b7c4dc8955133a274c4bf82e107c62c1c0fe8ce488c707d4147845591de0dfa1fdc4b90a2211b41bf83c31ca10fd625f84250d82143477343f382a2351c1c085a91bd20e0c0bb84d90ba10fc6231808a825723bc09581f48777004457543978e6235e21c1c5ad072d0d8e25e872f0d810c8e36e8d5685bf07cc74142d39a8e37a2156c06f182509a673b8e9e824f049c3ee422b87020e1415a826484230a3c1e04127803a16b42d8812700e104ae1478382824f196c0f98e90803b02143bf80850f0a0072014c015029e16a200ec085003a16d4270802908aa1a1c7274029803a16bc042867f0fc10076042801d0052049c47287da824f13843c584270cd6049c2d58c291c6d049e21384550d0e3872014c029024e37a43a48127003a37a4213812b0642386a095c127010a138400e878b0b5600a46f4855f1612109c33588e50d1238dc3c6812b1df204d62498a68825738947824127803a13840428607084e0ef422a86870f162f3c74685b100e20c84747401d8052049c6f4844507e61d240938085088a0fcc6f4867f0ca2181c2d4832102a2198c15f801d1191049e042867f0d06181c2708029084e39f42d4816d024e1e2c095412780e20c843c58e8d07f61e7c58480bf1e0e15645f240858f2a0eec04284e108a6049c21381350f0e1f1c1b18e1c826b0eec04283bd09c2114c30381270b5216ec00c84550922329421381351d16054c04782111dce3872108c3bb010a0ef427084530c0e049c2d480190b7604d40a9808d0b5e329422a84911d16234449484550d3a114c00d84270cd6205c1348e3d00161db40e486491cc504d61dd8085077a13842298607024e16a446884dd194a00a41d98321029e04d435087470a220054169822a826b0eec04283bd09c2114c30381270b52053c46883b309ba329401487650d35049e27083bb010a181c5e785b1077a11542488ca5084e049c745812a824f13841dd80850c0e2f3c2d88071077a109c3358321102e25741dd84e1010a115434e8135077a114c3038bcf0b6201c4190801b194a00a4213866b055a365c1bf82830422049a156ce8d1c722a4a09ac4e10776)) (q (ReplayFast.packedGroup 6 0x5ae35f816a961301bc5844cf78a9a33da4c6c2e1131914fe035853e94631d145184dc98a7a2c5a227c365089d164e26585929b6f02446e444ab899612aa593c55f1b6d229e21088a680c30a4c030427b993210f2139c27304f62c9c30c87629c8b1be432b4e3d8bc238e60d2861c9c6f1bc41b14dd589261f4c3c08dd49af31be432a8d790cad375671b8dd50f0638e44f54e3b87162bd271cc44f1ca138de6ea8a628537115c14d4c779c7e28a44c18e2b18ed389e75f89d29c4728bc4fa8989168e277270dcbb713dd385e0f986569c1707bc32b4dd58f8a124a5f6cbed1415374e0f88ec09ad307ac6b44dc589c219526dfcb15137136a60f88a989af339f46b7c2b710ba1b1a5a3c2e906622d1a0b4cafb143903ae05c816901d535b63bc8aa5060d358e4db86cd137508de00c82370b51355e5db89e28af71b342bd4d37802221ca696c08f1d5932b62728714991f004c7384c1d886e282249ec28905160c2a2d2c0110b4902163ca808491fb141445bcdd50b5114de0688c8e810b021452f450d81fe0c521dfc8d10f52143210ec9e713c226ac10e8970846f142426140c7948a06ac4c0400f83e2003a042c3bf018e0214468870f0a1a0efc063808511a21c3c4f5865b039232b20fac33313a9031e0fa81770d420efc46883b703da3b042da8237018e1e1c40b89eb183a1dec509853b144907d61df87a9077e23442da8177046e031c0fa87870f56387429b802713d223f44f7893d13c227b44d589e3116e250225cc08f003212e40a985a8846f0efc0bb82370d42031c37c80850cb60fec4778eda995b2c744dc4237877e08dc0428ca511a108de1df80c70f9208da60ec77905d20c2c55289c89097101c204829902f6212a11bc0c70f7208da29bcc1d0a6d22864e489a9162e25ba11bc0c7077e16d40bb869f046e0efc0fa89eb183a23442dd8701114214da60ece4713d514de4dc82e3163a0e2c1ef81c906e20b0469b42378f0e031c46885b90b761ea43d581ed003a32c460e808f0a6e36fc47d808706160c1406d8237195930760f68eab11820044711476783da3b021dfca6102ee0efc4f58a5d1c96296a1dfc0c70f721d9c1df8085183a33962d88ab2983b196c3618283070502ee3a18c1c80cb02ec65c8064994b07bc65448c1897a23da1dfca6102ee29745278e8713d50a164608285077d221625b8e168ecf05dc3f1460d9c4e29ba0fac789018d05de0bb80c719ca1f1c3b3860d0c1e07d46528b4883eb031c3e381f48ecf031c0bb8ce5110a07d63b381f4910b1cb43788d55110a1b0c1b18261169233e61f783f3010d339e3838de899cb031c3e38492999307cc6f44cb989b216a2652c767072d2d6646a83628b4b004c00a887285a71694169417782ee296c52780c70f8e2d6264bcc9714d226ec4cfc3a1133d2c465208a2313a22c444be4135826a325e5498b5997122982549ca9314ad1f063e0801516b1307e3c489da82ef1d9c0bb4a3187da2a6c044492380220054491417782ee307c0638a310e5a36f46f44a31946205dc60fc0c70f8e2572518c0c70f8e05dc06387cf0f7a1cb454d8c1f06fe097c518860d0c1e0054008888c94631cb454d888507e622320bbc76702ee28c464b806b1bd1325e06385b300e21a6c39687c7114207b465886c1061612fc0708922946305dc6f480c702ee1cb45188c969247248c4644c978f121b0c1418b8a82ef1d9c0bb48e1945a216656689e28d470d841834177818e1f1c0bb423387de397400a801111c105de64b80c710b21a8c65281770465042e085803c995b163424c48598d3a325c06382ad0e5a32940ba81770d8621641854ca5855a3baa64bc7cf018d323e064879a98e305f40d64c6f84b6028a62dc2b3038a085a625c1510115310e5db8afd1389303e19e89b8818f031c3f085af181d30462c4835501c606c46084b6f96de277261cc2f90c9130a61968b24982709840e34c0f818e1f6a5f2c971159a261a5a1cc9316861f92485c6f512152ece0fb81c310d5031e0638a62967f096c1c242b5856a0e02450c28511811dae29d89c88c0f0054450453f91aa1cc46214269992e1dea076c01701d5031e52f866b01da031c34e876b04d2205c2dc88d10b6a09ac527821912aa246446989ff14b6284c59e843716be14fc2ac8551039226e46b680bf0ef2002c186800f03720c946bb89d284d309a43b586071d9509a652f80ed0ed6031c1348a4e95d73a4c3d943df87160cf420342698d3a16d44ff8a13086e1f54521826905f71dd42a842698bca178c21b860713d6234c48c89550e9e2d7c17d87b304d20f7c4dc81d119cd0bee48c89550d4e1ebc58782a3039215442ac8779017e0dc41c482fb061626e24b5ca6112d6293a556cb4b0eea2482554c2f90aa914fe21b853e950315642a880d1167d1a6e37b869a8ed703b45278a610ed625ae5c48a5a846705d473b8233060d25767728a60925312fc47b476b8ed6124e2498a6092472b3442b476b8ece1daa485c4b71b6923960ba8070911b36a4446489387e634b4008486b90d612dc3634885897e0d8c1cb80288ed71dac3ee486b9b8a01c234dc3ad05b21a6a3b5c7651b7a0e0a34dc25b03da0a52063c0c714bd0ed6066811e822f0f4c08b41a380be1fac4408a830a52068a063c0c70b6a3a5c06341659b2e073204cc0990136) (ReplayFast.packedGroup 6 0x26e212ec6cb1c9907961fe808f0e960e0c12d879f0d961b0a0b5ca7703ca276a077c0ef0f0600a44e98a6307a2124412f85ad0f8903be01487d30f0603bc0b58e571dde1e7c53b41e587a21daa0b5c0290fa60b745a485fd097a0fcc0b5887717d22c2c3ef8db482d700a43cb85ad039903be014816b0b0e1a5412e80ef009e079404886291a990796077825d00521f4c0b5869503ca1e0c10a83870c2a17f41f9845483cb097401487d30f060d6a077c25d005205ac34a878307e2023408881e502a202f407782b483cb023404883f50112081c0f28e5e87eb11042e8838287e305ac014878304ba1f4c34a835b070e18542fe83f307e2183c0f2868f07ea19645f78449057e01c2307cbc507e10fd6347819a87e30fc4220808a870f1f4c300814f07e6043c315819c86b70b74307861485bb1804281425d80521f4c0b5869505ba0d6c12e815107e90976329825d06fe0e1c31281490336195a329cc87088202221adc783042a1a543e9835b169217f41f984550c1f12f42d8860f07051156435888908aa110422486530e22022a22ac4550cb1222622a865690d721ac32c86550d1e0842435c4410892022c31286570e230afc388462591de3a44108435b829e0fd216ec7830d2a00a42c3804d06b61f4c16e808d026e18941f981131c810b7616e821703ca2fbc451824282d700a43eb816a8fbf05240cd42bd85220af23e8c3d118751f2e143819b07091dae5168ae9138118567038e091866222449f8cfe82d705ac6ea460f84b62acc363416b82d6174c69b450f9dfa298a26dc5d10caa136c03844af8ed6272a0b5c0290fa618543c184af13a605ac2878a6282d716b41c1825b0f8a36341fe86810c1e05ac48747c5839a335403085a70d8d12be01487d30c2a1e0c7788029095e0ff46728e4c895f12bc01483f3039a05943cb888d1616052455982111a191e5e25f838300c20c823cac02b0811185601487d3029e16a42d6838319aa39f43ca85d114c23a3c307c68104b601841c245d18cb20a4432a450f86f62bf2281c503029e0fcc58580868a0702340478e6087eb351c1c143c194e21b7c52c436391ae24744ac8a9686b3233c48a8951152d0cae1958b84856b0ad41c2435798fe16a2193c327065e262a15bcd63137905ce1938b2481df05cc07742af8b7623443868e0a80531e04014419b85260f020ccc5a902921742016c2b70c1e381a014ca25033600b43e8802912d500b63be802c82d30bb43f6402d8fbe00b43c98e75055e0ec400b85bb11a2079c281402d8fbe0abc0cd802d14261e5c5bd8906805b1e4c73a83b10f8a38c2014c7931cea0abc01681690f9600a20b4c26106b2384c3978013029e0e144858d9680531e4c73a82af005a0d643c187d1005205441b1808f06ae066405f8b5b02d10d8e0a883fd00220e0403083628333054405e819911250d5e06d8107017900a63c98e75055e00b41ac878306ae00a429d8ccf141e2bec4e443598e62097c7094029897e0abc01687931cea0d6404780290ba6302c6cb84e116fe23ea1acc01507fa2d64036816486af2274044808b010e3a02016c77d00590ade51880131cba3a32016c19b0f2639d4157802d0fbe098400b83b11b7637e41c281490dfe140c3408bb2805b1e4c73a82af0f06304c1ab802d060a0c2c1ac80eb070a0e0412d825f07fa0adc04780870e96037c1bcc88500e100b66cb83ad096e0adc43b8151195a16a40168ee686af1e4c73a835703ee198c148828f0d020dfa1abc7931cea0d5c0f682b710ee32b44358379005a18547738c0b096e365a1bcc15107e616a41bc84b711ca0c1a15bccad097e0fd415b850f179d304e1d88c130f2e0c12609c7c503ee0a443408c048f8b07b446846fb8e0a2f7a0cdc77d03351a3e036806b0e21094e0f58c1283371e4c73a82af03361bec347825303d639dc46242539b8a094c3e24dc580d607cc46247c59b2e01c40a4822a84a71c146e2419b8f2639d415782530f061bec3478e371d2a1bc41cb865703d607cc27081651b2e01c40cd83fd1816021c06f88928df70abc3c98e7504a61f7a257c6fb096e0adc773850f095e16a40a88ee88f33365c6d9830703e6038c038425387621f1474d87830f5216e42dd88d107f6140c6d9815101461e6456a82531cd2197274dc6f907f6196c00e86569d330f34164840a9d2f14944a5876083a71fdc3fe804903a6089a74ac68f18a93a460a48386855f28941578a4314c6177c69bca630f063bf2157c7c5055d332e164875c855f332c1574d0787de3a322d2cd371d1a1694518ca3102a2341a746c14f1616183a69bc3ed1cba0fbc00a8d368c1f02343078cf91cc312fc0144a318e8a097c51884bf0d9108ce1f6823299971f443e58e61136226d44e18afb19953a2e3da87b107861c5c54d4e898a6e0bf2743c2e100cd3a063038e0715f630ca0b4ca0f02d22722582cb0516d139d66ea8a5e9ce306ac0d480d29ccf2be44e74e639e0629da72cc6f91c8a21743614b6f96de262244ac011002a004c44a4c178b1214cc60b4e5187922e02727c0d10aa50e6e68b839a9c1f01347574df1802e37c2632c3551c1d22ee29e859e86770cec45d469781321a5a194c4fb0651068e63281a2980f1eb4784489382a2224a04dc09b180d2f765e88bdc9be337c40ac48ed97a223b2725c67716a1))) (q (q (ReplayFast.packedGroup 6 0x1946f481351112157c3be84b9047600f42978a95127a1dca01ec7bb00ca16dc6f485b3026a222421f855f00761df425c823b06ae00f40468785029a0634043895703ce0c7c133830a807b10fc30a855f0b6637a42db81b30f8222ac54a82d5091e1dca01dc1350efa365c3c48e830c1e243c18381ed03ce05440d98361007600f44554065814604d4032844b01de01942ad85b70146157c09a843f08961eec3be84b904761f1c3c48797009a03a4047852f0a0a23f424f40e986ae1854282818d1155028e09a8065087e112c3dd84b90f8e028c668873b0e7216a41ad814f0ca5028e09a8065088e112c3be84b90f8e1eec11d87890b6e37a42af8211014614143c3811107861e1407441118f121df41af8135088e08446f4843f089612e411d87c707e6351c2d387850222054c2978511090e21dc64b411186be02240f08c9681471e2425c87c70f0e064408987cb014503a62b78c1480cb1df409a84b9047637a42e8806501d203be3c484b90f8e1252032cde90efa04d425c823b0ba21e2409a85b30b6e03a403287bb0efa12e411d87c701de023c3c28797048612e43e380e90f761e1c23a84230b5204e41be874a81df04d42c284b90f8203bc2fe8c2a81d303a43be84b9026a08ec673870a81d301943dd877d026a12e411d87c7026216dc3c48787022203a439c82bd02a503a63be8135097208ec3dd8789022204c42d980650f8e0844074411189721f1c09a811105a503a61af8de90b6e08ec0a9852f090a066c0744485809e126c2348c96833714bc16c88770ee6122c0cd8287090a1442098c7bb0efa04d425c823b0b0a16cc169821102610b4e1ad815101de16a2098c4b9026a1df411d80650f1216dc3e381308423053c1f78cd4826316140d981530a5e128402682110f0e0d7405f81130261084659a86950e22270471989a5156e276a0a9c0150ca503be29780ee80cb1df425c87c70f7604d4048808d0b6e37a4108878902a6006403283571c9214143c382d312a22572282c1b30b0a2c920a9c2110b6e02343dd877d026a12e411d8c2b09b61df409a84b9047602343dd8211185616dc0a985050f121f1c3cb8243092b1e1c169cbe506fa193a121c5851a5d084625c8de905aa16dc39d877d026a08ec3e3878507da1e242e889150712018410887730a262c2c1af82d3092a090c38a8a4917462612585c5850ac202fc5858b35937e29cc37b8a8696172c2c34a4b2b809a08f211dc68702ed081e47483d883c30b5434e820703c208ea592ce0f06ba04c2585ca5b14c21b54585469584ba1a52585c7a114c12ba633a89a08c9f193c4f94a9580c237922fec5850bf9267e04784bd185525667378d9e92a31a0c2e845058a0a108c1ab44b380da12cc0438152923b07ac32d491587da3c2a088c1350aea161400b8110921f0fbc0a78d468afb06ac198857c895713c4255490b899e186a451ca690c5a295a3efc467084914d63c28816826b04d43e784b98b561f7a1ffcd07077504d609a87850efa1f7c396817711460ffc04785b71bd216cc46a8cb10a6a1dcc140828b05122a545c7808687ff228c3ef890b026a1cb43dd85b71bd223544878cb1012212f425c808b0d8a038442e83fe9147228c3ef890b1dc9243e3ef890b026a1f1c39685b71bd2235465889231d5604d2451c7df0f8e228a485c135120f1cb41fa8de8920707cc65448fb8ef20dca155c2ab0d85239636282810ee523263c489d2826b16ac09a48b78f92228e3c28a60911b23a43b9828911890fae3c2877d14bd04d63c383eb0f0a04d404285b51dc2224c446489d85b207b412148939bd237141be488d8f0a16d453044ff8a262daa1f5c5b5026a08de3c2895c826b16cc6f485b70efa22242ad855f026a365c584860f1d060c1c1f783eb032207b40d980531e2904d6444877d0b6a16cc6f487bb0f0a1f7c0bb888d07860fac09a8ce7088a07a44498d5d014705441ad82370b5213fc3b982810516028a449ca2d13b627044648b9302e605444c380f1165522363c2877d02ee1eec1f9813519ce11140f4888c91131df42da8de90f0a1f7c0bb888912d6339c664865c91131e143be81770ba204d23a5c9db138227cc1e2874a83d307a432b46538026194a2b7c56f14b521de16c824305221dca435c3551bc5214e52b89c11ae226923efc77d1e1d1f5e33b89fc8cdf19bc52a47d394de19b452b47c594de2db44d2464f945a2d1c4ed401d8c9e00723cbc37d1206295a3b5c6cd0eb51d2e5c089f28e231c445c489ba8e2b1e8c4ed8a57138238cc42947119712267a37bca6714aa1b54539469594ae399475846818ce619d44c84653977e33fc1d08b408c4b119c24b4615916e130c1ab806d17b5183e74183ad05060e12088c01902a233e4088855d01790af61f7814f05790b4e2da80e905a60fca2fec0dd0ac112e62d4816d0971161e1e889da88ab272c257856683cb079450b43f584b61bdc36143f1996a29621adc15106b50e1e12b838486b732e45d042dd8e322cd215ec10f036a067212ec9b705c227420f2c719142903be28284968053375401487d701de079412e8a630786124212ec0290fa60b7412e85ad1b2e1c540358c6f05790b76672825d8d020e0a0f2c0ef0f063bc401481658b5a0592077c0ef078607942488a6283cb00a407787830fa629840f2825d150e) (ReplayFast.packedGroup 6 0x36016800d0f0a124a019c1c5041d0036019800d0e8612f464e402f839238ea006c2ab0f1200cc016803b01761cf4042800d0df219542138ece801b00cc3e380bb0e7a29e40168177005e02142ca89d315a6290c4f582e90a76090c1998bc7001a0804083400d94ba066c006417780761cf450940bb806600b401d81990b2a1e1464e8085097e2d240bc80bb036e284c72c802f020f2b4c4aa89eb13a6391c52783331b1214ec6298107029b10c45b4410785d20c5407f87ef048220bc0a182108177021c0a685bb0f56375c42e8a7d142614ec5ad80bf017a0c2c0788107112208744508e47062900b601981990f7600ec01682bd02ee0ffa016c03303321eec01d82d30f1202ec01681778e8612f42d482ad02920de205dc0330f7602ec3e18177097a141c364417781760fbc169819900661e1461987e307de2efc01d823316d2109c19983c31b1214ec2a980110026005404b8031012605dc58a827b18aa169205dc033077e1d0c05d8061110a07321dfc2d30f7600cc28181991d090b4e01982bd91a20abe3de8c04848320043fe87ed091e03fc6984237869a378a019c785144a00cc120878514ba05dc11b896b160a298213dc53b18a6356421887f31002206c5c88315154203fc069424192c600ce3c48032831f363c66f4111817e39ca077c28304c900ce3c28a5f0f0a244c3c28a5b0f0a00ec2ca8033144a284c29d8a4311a6255448c89eb13a6391c174833300ce18cc31a80ef00f6092c6988d8906ee03fc62f814280671e140198a2481470b34369875c806700cc3c280a30076284c68983be814700cc3c2803b142614ec527809d928207245528d5a80671e1405180330cee19e44ff818f133900ce3c28a7b014608dc521802f0c72066424a84e7006604444dc84e713a6362404e8ad30a76090c1708b0705a603f459786d10fd6252c02f8a830ec2102c43382010c322a041dc827a822314ec4e981111c9e26e2088c09d15a614ec12183cd150603f43688c7481fb0274569875d0eb6362c4a5403383321e140518237005e290c24a84e715a61c744dc895513a60b84655894901fa04444ce8033031e27fa019c94919562b4c7258033129630a428f85651a3d044619c8110831f1a64157403388ee00cc72540fd8d52019a019c2cd080600ca051c03b0e9e1e1453c8a13007629ec017859514862bdc3ce8199092a139c051818f149e1b343ae82c9057a03f20c7c2a90481028e52780991b120d944a08b3d031e2cc403d85e101461a5a24acb49029e0fbc2dc8cd4891f20243f280ff09ed122e17488ae831f2504598866d0d9a2f4459e80990a7636240c787eb0e3a2034541418f8d9a1dac0c7875c807327b41e289d4805f00e401a802f1211121678889d088eb19dc33c899088bb14940d58972888f10dc5af84238aaa07241f9c0bf1ab50df61b78a6d15d2294a1b7c92711e2268a1afc45b09f90c7e18f8a6d14a619cc501431f863e19bc5024033866600cc3108e990a4a30f44fc8949135906663be819886b7279c1e289ce863f19b43eb42ab8f0a28920ccc785033207863c38a2483331e140cc81e1092506663c2803b03c202443dd8a3107da0aac0bb831f06b619543ff84e103310d6e47487050c150c7e518896a855707843f14267918a07bc03842438bc236620f0c7c703c1090629d8d1b15a6255452d8a4f13720aac05141e18f0a0784121824114b9090e37c8eab11a109063c2824304ce39d452189eb14b624644aa88d30a760a5c46480ef86660f141748bc7062a1dec07f81010c6618d459988411506080c28e80ee83c31e1452e8595052e1e141218267010a39d453c878914860c7c0cdc53b1a3625544f58a4f13a6314c19983c505d22d1c5e3831512fe07e408080ff0336159c0f0851d08b613e46a0876113fe2674160804d06aa09020f0cad303c22a0a18fcad3001b29ec448853b12aa290c4f589d313720f145e38cab072a14340cd800d0acd0b4e4888e9684cf1eac13342bd95a614ec68d82ab92aa296c5278b3d14b6290c52789b90bc217745cf8949152d09ce3c28a1284cf245446842438f0a08de01d8a1283c336240d9419b8bba178429d833315a6346c6c4809910062a0c404882f0286066c1748c4504222d1c0f087fc84230e34203826d06dd0786401881b00ba154c66c80d303722c720d9c09912961fac1c68406833727bc4f4866d18a6338c3f582730dc6191a0c8c38d0fd5054e01a8bae803b1be4722801d0cb5003601c838b165e31f4006845d198104d64ff8673149d04c66458cbc82270e2c6514111987a2c6a07ec9b914b625345098a4f144a028e4a081d10d9a2f4459e8b9f16720d9429d8d1b197a2dd429b89490f361ff407e880f10e2330c127871b014503be38d8d4081d3280c3f38a5281471adc2558c24807b27fc33b8a5c807712e43e78de9097200ec39685b711aa32c4494803d0f8e028c07480ef010e0a14361885d171d028e25c803b0f8e028c11b40ef80761df409a84b9047600f405187c70e5a37a42db88d501de32c449140ef8a5e12f447240e98076028e48384b8807b12e401d85b30b6e00f2032c769055500f646a8eba80771e2403285b71bd216cc09a8889087e157c01d84b90f8e112c24a80650b6e37a42d98135111210fc2af803b0efa12e43e3823b007a1ccc4498a60807b)) (q (ReplayFast.packedGroup 6 0xe141bf819307f90b061f783ed0021098e170832a846309841c2422f88ce08b621f84968453195c32a81f3089a01c2044c089146504b65e888ce8117082c0e340898cda28e2043c71914d90206043808b01120042036c79f1bda28b201fc0810de61cac360803f0f1a1a2453a812d1412340c3b98e0105820b64114806d0462270c117816d19aa0ff4047822c846301b40058e7702ea08c4183422d845a234452c88a718a908be4fa850307bd08b646885c9147e2cb450e422981021bcc3958689007e1b040968d030ee60b6426c8070825b00fc3c58a2f0f1a277453a808106661bcc39586c30d1204b41148989009a08b416c8615050627d42818b2b05d2306a116ca2f0de61b040388e1509ae135451f8c470936150c5bf42298de61b0426c80710c2a2d1c4fa412d945e2774035812d131203ec54788d1143a311c5ba412d80d601345178a4d151e234450e8a3f188e098a040c7dd007f18a453a87d5007e29dc344872b170d00fe3ea87710ed218ac16b82d90e5604b4038803f1806004201fc2d90e5604b470a8a3f00e21e344ee8689011e00fc33784570f161b0451784d7096a150c23786ab0ad601346a5403f85b21cac0968e15147e01c43c6820b045a08a411786c1096a020401f46ab88ae28bc2378543094216246a5856a810307e44ee83330f1628bc0408309017e03846c98a1c825b0b643c689dd066629dc395806d025a1aec0a286c10d5607e411682291b66270c58383c319a91aae355866e8d770b043c686bb13b904b6160878d13ba0ccc53b812d0d7731044fa412d85ae004460c878d07fa01b43958a9b0d82372c25d866f007e051c66a408193ba270c040894f017e03c407d812d13111aae6e38dca8d2f1cdc39a80108d2b27ac4e98b4712fd1a364f182e91395194e2c4804d0d29181e0e880030bf20bf40b38c688af72ccc66e84110aa90eee34c886a839b1aac2cb41b78f620aa43da416581220ff205dca270af6265204bc9831736275a049c5430b3501063c689c880630ec46fa8dba802b27f43668a0080272fcc50840118dda1eb45a48013002a00443648bbf10a22c543da80bb0d1a33fc3c586071c0e17a44248031036e1e341fe81648063194c1dd86c9177e004435d8013002a2d2442887b50e2a1c5c3c58e070be60104334866b0d2e1d1c1a3842b0596025c04980311b62368c0e687fd0cfe1a1c43988950c5a2d2a1cdc6db0f3d0cd668c87ea81770054008801310ae194c1dd86c9177e2d2434b8747012e024c01887b315be1ed42e9878b1c0e17a42f988490f1a02ec61986a7066a0ba45ff880907362c3a38ac8510f651c4648585508d2f1a5c376ce851c111aa62cf84cd0f3d1a5e00a801300221aa434b46b38a8617a42cb8567083212b234bc6b3036e1b245df86970c0e1eb4009801500222c5467f8b490f161e3470383fd15ae3a740b288488d671bb46d881cd0d662d22376c01500260044354c3d10d511b260098011002a1aa45a486970c0e0054009801107a21e2c7038ad70b5e2122359c013002a004402086bb0d121d3433446978d2e0054009801115f21aa646c878d16911a5e2ef8e070f162d22346c6170ca61a3234ac5330d3a127a337c6890eb1198609e8e508ca71dfc5a4464f8bd22be230ac06b04b6375a305c6fd1b7915162a28c9e8af315e4235857085a703342a942bd89c20c2c73b855f0b95001629e87a30f3e154413e816709a61ff43f9805f1036219c447860b000a034c17b82bd05a61dea002c005015a35d421e460b8a7a1544269843708521bb415e80d3015a02ac3bd86ab11750af62a884d3197e0af43f245ff800a02ac45d8d290bfb13cc25645e18bbe17544ee800d139917460d4816108191696125837083230e3c0c8456f8f1a276a289c9cf12f62d1c4f3451193b629dc7178af88a1b2be44e54507944214ec5074495999e003424a4505870a0dfc0c98d8c892b125411f8a0a8a0733342278c4889fb30ec4ed44e7985e29da25cca07086e295a259c3d1139912ae6be89f4892b08fc5f1448f92ee2de451044039a8e2f041c04081938627740408a7687ff37cc1c043bf9bba26f40b989d686f3373c03843578dc21982169cd6b0c661bb215ecd3505ca325437642ad8fea21bc29d8b750ace2ebc002845e8537119c220849a852301c43868bde847f14f429d8a1e8413078c104823e84f71a0c32a426396d22eec30d8427053508ce1838db301ce0a4403842118f3615520bfc17f02fa0c520dec4e90d65041e3428de28077287460e8a58801b00343e6800d0bfe041c01d81bd001a1f2453982111dc508761988984842306f40838a3107fd06f6083800d0bfe06f401dc0910e8600ec25e8743001a17fc55883830b5224a462541bd8f1206f20e6c015191d06f600687c90f9e041c0e68785037a3b7c53741bd801a1f240e685950d4e29844e981bd05d227aa0dec33313d60e441e28d17178e2d14215837106e606f4057884a841f134c5b442018d0a350a0e6ca310f0a341c5a441c583de23120dbc0150022004c44d419b86661e344e541078f0a296c3c28107001a1f3c52e4107973a041a0ccc1ad081505de16781ff115a102a083c8b7001b1df400640bb80220d5c61580110966130a016cc7b01a500363c3802d001a1e1473a40859d12154201dc4bd11821b244cf801704c5) (ReplayFast.packedGroup 6 0x19e45144455945a2d6c50d41838d1a0f8a0b0c37106ee05840c14037932619e450b40358c5624ac22a8925123200dc01a878d11f20f44560462b8f0a246222ac77f123105a667a81ef151d052e1758168828b01545ba80ff0c4a1ed40db8311126102661f7837f0702051403986ff0f721b0203bc62b136901d6335865514f101ce130825b0296051425a807080b3023404783e705ad015e2f0845480ab015c02a805900e601d403b8b7d013224822bcc0f10af102664918935013124a60a38070924701dc03a807300b2015402b892312ce1e145be49239252248a49ac929066624e2494c78d12a9249e56881ed1ba1248e1e8893888831bc440543fb9c8a0fec26a86f90caa35bc2208a8f1cf924863bf89608f271e4c3368a70833f067c30e491f8f461e7c1d286e910091c1e3838dd086bf146c1af4913942e1b7c508490f924a237c5424415882a331a20bc4170b2e32f4265800909e23162484ccbf0aa2393c6af49078cf229c247ec42715cd07166f485b70389153e2a7801091eb1e2c531451d8a3a175c30d48f18bb638e2475c631187d239628e88d98e360562468c7f3100220bc3f684130309230600d889a914f260c4eb8b471451121e243812e8883391437c8d6f0caa229c22484410122217444d48bb88ae127245bc0e50611228632d84450101226e36186c70a1213021f3c37f07d20f9c00840f995fa272207ac0f901ea2a1244acbf10ad5224e51c8719146d21f63bf837b0efa298a405c72b0d851f46218864881bf037c05e47938c721e4c61b803f14c51e561d38d051a791ce61e98c9a8e1b22244048da31a55100e405840286130c240f98aab060d145654783b7151e07cc1858a8f03e61724386855f0cb511662ea8cfd019510463718a8c864f175c28a861a847726e44b6823b13521f4407d82390f0a270a11dc79513520c9c4c589b30fa226a44b680fb001a270c39c87170e6a24d445888f506962cdc18c87770ef20bb40fc82a715b62f5c2b58a831012115c59986690822116433589ad04761a0c4de89b7059e19146c783568fa31e2c4d847958efe26e239cc7ad0e6a1eca2f5c1ef0479173e5378da514d113f62a185eb01f215a2104c3550e71042602682090a66162460b84a1083e036c0848132845b119411644818f1e3bf21b4c3d50f2906fe1a78d52823717543d1827d0a8615a42e7861d1a121dec2cd817d01621ff41b4895280f33bfc3ce80790efe1bda03cc8c10f3a01e4273891f0f9e226a03cc42b0f1a1f4445b8adf00f201cc03a88a080f31e343e8879d09fa0ccc05288b7123e1d3c4608b010fd621f40df88330ffa220c414879d0f1a13f457c85d30fa22b7c3d9889b066622ec03d807907c21c94153829f0ef20ba417682eb14a22b0420587e5028203c40d6811b01f622542fa85790b3e224c2098673090122ee3c687d115be22dc4508847117523063ce878d09fa1e142738afb11771e2c44a48b78dd21b6c52848ad8d2e2b9433448ab85d6325244dc89b148122864508a510dd60d8a450c6dd0daa0d6244dc6d5148902562f98094912b289c36a8a229127280436a89fc808f10dc33987750c921f9c0eb81d903a2324c3fb87fd09a2156424080cf008d223e19682e107c522262f788ea910b2d6c2a88cbf1ac119ee33d8b1a90ef1dfc4f5426983a209a469a487389f60a7c4044861887a2184294486b8a7a166c2cb85ff028201f4256485783de237236bc6d716d12146215839b0ffa045c6d187b290931b8c1ce81d91a7a2a32423c3d517a9203e39085188faf059c2ac4005800a364a3e6c2e701920c02134c7750ef209a2338c845040510be67186470c8a0744217418f8ce20b3c5918d8f031e20241ab8b1a8f97274433689d68ed72acc11445a58aea373223cc6b70d721c7438d8c6c87af0ba43f68b33175a0f5c2d2439588f215420bbc32f02ed0ca61ca83288563158c71341598cda1daa032c2b100c903863958a9080530034014408181c202020a3c1470101052e0a5808081b3036404040dd81ba020206dc0db010105460a88080817302e404040a7814e020200cc01902b1055600c8154821f00640874017802e05523e1c53d12411f0629e84cf0aa11efe2f587bb82022dd23cbca3d14961754516477193f22e944bb4769817e364a2c3c58714ed1cd639a89a88eb3274c4ce88ff13d51d3652581ab130d1d2e19989d68e8f35a406f83068c4b14ec56d417588821892018c175151e16d4070828300611d162b186170baa38ac0068a388e8703943df473b945229c46ee8ad68e7303946b347378352187a39ac3d1138517864e785e113950ae615c82148e671d0c3a280108e63290452286cd148d1b264de86c9136d1c565178543147d1c3e1e589e48df72b5c4d840bd817a0202376c9f505c6270a364c9ad013e26ba35dc4f3049e2134423807f0bde164a1e4c6910df50af61e383c9071a381200ec943003a0af2355c3210c2a1424453462b9362313c2ef800d138505c607181708c0b0b6c3b9460381c60d3c18345f9801a2dca06fc0df010113563878e1688d711ac5dd8a0a8907120c70c41258c06181400840d78246049405480d689371cbc398801088ff11fc18085f906060b9c1cf8d5e866b34ec2158334892f2b5c5144165811e0592217cb33085e1faa237c3e71b290cae5bc898885af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x442588db712511c3e37487ea8d4700a451d865f066627320b8c58502e117d63e78a3e8a2f0f3c47c4315964221320bdc94705d60c4a0a1c947040503561b280d50e1e28fc1e2831481ab0e2c0148a3b067a102417182ff02c6035463e8407165e2c744638371170206ec0bd80ab0532212c0a1882d105e20f43f9880303ba145c46c40d587160b8c1b2802914760cf451c8795147e1c3c5db8c3115be1024203802b10e60a7c40a8803110e1a8c2fa82ff06522e040d481ab01a91e5651c8b990f8e28f2385c78514691a8e4f28b99147a1a8c3e3802914760cf44f282e307160bfc51f870f0be6101c2048b8102c6026c0558cfa8d4727945cc8a3d18621f1c51f465f8f1a28d231fc4310c7e00d43bd4583901a0d4c5e6875a862b1e244e641c594c6003451a410182020c540d1c18b16e9048656d86d712c101b617083e10ef61e541d48315162e25dc36b856b126a2dd2030c6830e16018437886f90cbd01863c28683117204842258bb90d0637342c28e0d0b4a1c2c36584770e0623a403087850f1a01b40e28c4702da0e040d1879f0b05071634181c50241160e4ed897914ed01b6341870b0e061e1447485a50d960f0c2db806c82431a0c6e685851c1a169422586590e161b2c23b89710e0623a4378858303d6070c3c2812100c23522090c1211cf23b140d145838f1a1a0c385897111d237342c285830896321c07380610d4525c63c28683117337342c18e0d0fc1197e6e685831c1a197a0d1c9f5135627cc4f689e312e2279c45c81a296271cac3b940dd81ba04ba1f2c07f07c92c3e4e785e116f225ba586c80d0e3a23e20e6c79f039a046a585c7a101ce3542580c78513a52ba64cb800d134d2b9e3cf87a3085609f4269895c82ff0f3c0bf84088333045c3fe87eb0f6621cc419819880430084012822694bf00a452f4ae585c234c21d3c79f14c1068e3d08b5507520e9c39287230e320e6c0d14ab781c6231242bc8571c892a8e25285968b9b2c640fe80ae8807100c2b084e10b9a05b45514a9b87a22722364c7ed10e90aee054831485731b244dd421583ae098a109c213042a0ae415d8a9a9563034c3f7881a9557009c0118556800f001c25681849543370c2a84a97997a2c4c63142f392a20bca545c0ab02be0502476c2cd11d92a163be8140950703cc1c6838f124105be0b781b4950310e45b44a7d911206dc47c4881910206b2328cae310121942440c803106d0ace293805f110100ce15980328cf73a64404442188421952290c5210cf51d4e3a9862094f7207c47c47458e8a291a518c0c901a2052a338c7f10ce11aae3558ca48e13172438448c18b8e2a3c2da8df31be20e1a24fc5c7151e16d412c88c086830d046d342099672291a0b8c04d06aa05c4104446988d214bc24f499f86ce287a084c69d0211264638f88f8835f096c282412f835e3454097498f957e2132433c05f10cd05a634c816890b70d5442d40bb8176288a3a2c745145105a63d48168931720ec47c470581ca36a22f5c44d0e090a3614685ea911b01ac44649739ade196a4b5c8091a41259e4d38b57131d258e5208b7912f921f60d2894a810f21f404347838f1a0dea382c7050cb9021e0438a668db71b7436d87fc8f0329245158e290baa003451d477f8fda2132289c51314411a5634a8a248efb1fbc417414b8fca1ff2014c78100521df41ba87830efe052a4b0c8090ff9052e0a58a24923f28b458a89b082972fac56b8a34806b00d40a54145806a051202ac055123d243e02a890e92bb01545c64909806a015448448d1806a01544684047806a01540234005806a015400240f5806a015407a47a7806a01543d3470d806a0154386488580aa00d444243d7806a01541eb447980aa00d423c442f80aa00d4217487380aa00d4439418f80aa00d40c74851806a015442846bb806a015435d457b806a15ea0c8c05503210af601a82bc86af01541ab460780aa181a19ac055066911fe02a803508fd1ca602a80350e510ab601a80550559255e01a80551abd084602a80350421090601a8055048106ce01a81b2911700d402a888a82ef015401a8176810b015401a808481fb00d407e415380aa054a377c0550ddd074e02a81d2929700d402a894a92ab00d45a1453780aa00d429b433b806a0cea0d1c0350345204e02a80351025045e01a8055022d1dbe02a80350edd254e02a8035161d254601a805518d5253e01a8d6a929b00d402a8da2929300d402a8ca0875701541d54939806a320a04dc0350135184e01a80550c251e6e01a80550f3524d602a8d32926300d466e492b806a324a492c03519c50ca602a80350651248e01a80551981248601a805519b1208e01a805510451fc601a87f08fdf00d43f74919806a2cca3f6c0350fd91f9601a87e491f300d402a8a82909b00d402a8bac9013015401a88088feb00d402a87f4900700d402a880280ff00d402a807e8fe701543f9480580aa201202fc05500bd200602a88008fd701543f547fd80aa1ff21fcc03500aa2c32014c7810efe00a41fc46819c5a3bf227dc0790f3d0fe63bf877d14861e04512837515f6334a014c5ab00510bce01a82f284e31a04646899a8167387c4f840af80aa00d41748a8b12f20f6c63c83e107c613ec411807f016602bc426877b07f20ddc1388cf08f7321bc22f462b932a) (ReplayFast.packedGroup 6 0x11a2116c575045905d6341817485371a0c14d48b5916a231a3a5c74b109518ae31587968dfb1bf470b47938f260c9a3e5c7cb10d900fe006803e9277303c52f47d38fa61f720fac1f51181246e7618326922f32443ee4483986e0c9a20fc41f090516a6487878d181d0e0e2d4806a80530e0c035402580520092487c02912b10df6014837c8f0300a43c045fb805217ea059c0290165242e014890e80eb00a403a403f805200fa18fc029063d0dbe014836e8def00a437b446d805211b2481c0291c3923ce0148e5491c300a45c5436180520d8246fc029134523660148a48918f00a446f47e180521f822c6c0290b1923060148a6686bb00a41ae486d80522762425c02914d91f760148a728f7b00a45024591805216423cbc02914551e460148a188e5b00a44df46a580522612350c0290f211a7e01486a48c1300a434f44d98052295226bc0290d41100e0148a78823700a400687dc80e724cc0db8808801b1e1c3c287c70f9e01cc006811b00d50bce2a1821d99e6166a08dca4311a629845278a250a8617543cf87a30dd61ba41d287fd0236166c679894e822700a453989f314ae044c4d2412b8c5e18c412040d9805237f410e89d880e71f3c3de860910da1cb4378895f0d8201cc06c8c550cb61a4c095838109b2365a06cc60908061f1c436872d0de2257c36080730f0e00340358f0d09ae212c1c080d9071202f407887a305e6292a272c5d51485100e3e388c10f0e1cb437886c1094618e4006806b0f5a1a9c3a787891bfa100c24a859711521e5c6268ae70aa1100e014886d0e5a1bc4304895f0d8201cc3e38787001a0f642c887bd09ca0e0420184d71b2d182639686f10d821e1c25187c70c12003403585970a862382304c00d00d61e5c3048acd18a123063c3872d0de21b042518029001a01ac51585430f02165a436c6f110d91f8e01487e2916f1b0c03986c091331fd444c42f3819628b2066c5510aa603344ab40b5816a12a425282f289c315dc270861315a231946cb8dd890fb0cf46dc47db80521f6a00ac015140521de006806a906706a443e41c39b1e102c56f8889110103be0e180ee849f29ec127480780a6359a3b7cb9b1441117630d845d0c391c565118bbd13f9139648b84e509b21b02362c4e509b21b12356c4a30d5a165a385c7331b191ab62a1848e8467365c11941cb839624621ebca431d7a284a1bac87713e10c9e1ba8a74829712a4252814a86271654174877b0f161c5203dc2e919121dec2a1854b0626256c48c88211082080c03d8bf518e60412012c02503b207440eb89670d5a1e342818ac913ea00fc4ee838b170229ac657813f19120f5c19389508d5b298c284ce7f15910f9e68086c70d860b5c28483e68cbf0cf46bd46038e3a332a050c7eb0141150601487dc896718743b7893b0f3d0c6618c88150576034c0b38daa857702b415d4319900e202455c82a706310de62a986ad0a82208a035c8b70cbe12cc03543678016180c1bc400395be0ba40578003104501ae3da806b0f5a0d9c62346ab8b0a342a113c679044d1a8e3ba8d728c87255c2a8461381ca39ca15ec1ab1bf623cc15e86208877242c21d423f86fe096c547419985ce1fb20c0cd030ee5047e2e488c0823b0cf407bc21f01a21ab2035c06b1469035621b80470aa102260d080f7023d01ae3c580d5136608fc51e806b0d5628ca035c08900d62a0450f40898d4600a451d806b143e06643a7870b011228cc06a823f147a190c30b88c71b1223745b48b5b04d610c43f588011066206446c8997059e102c0c080c3023a184c11348d980d6287c5ad80bf047e28f406a89b311ba0edc2e188d903da3b0474189cd1236256c4f248d991ba2d6c1db80bf10b522e65ae865a8e1703544d9823f147a1aae3e48a3f0c8601ac50f81991b6228dc0d7c8dd16d2109c48140d5835e00a451d833d00d6190c0cc8a1f1b1208fc51e861702e632ac5c982e1160e03fc597870b1b1603546388831106623643e48a3f1b2236c40bb8809146e265c164872110ae19ac3b040d5805228ec0cc80d513ca08fc51e870b00d6287c19e864305c22cbc0b980ff195636242058e99059e265c45c8a3f1b2236c447c8a3711b21be435588dc91b31d3c0148a3b118e28cc04486e1085d22e611f88d88e1701ac0148a3b0332287c19e864305c22cbc5c98cab1b1208fc51e8617118e1fac41981ad0816252c6c888b8847f1c2c0cc86430d4601ac50f8d3b147e211c407823e8347061c0d146438c8606643a780290e161f6a494c6990ca9190e3e48a3f0cbe12ca23fc55101a2190c23f4323864621420ccc199035d17d661c8554833328e46928a390bea0f440148a3b066601ac30b88c708561ecc57c8adf0f460e8c4cf856317ae1b5c11f8199054e3082035c06b116f1c2c51f48938b020d3c45b406b80d606be32f89cc80d72834035892900d61d3c1e88a0d035e2b344f287b30e2e224c4b886fd1ba125c650686c304b637420d7cd23141901ae51c8d25141a28e46e88029061e1eb450689710f460e241d089b300d613ec0d783f480d701ac47481f315e62e2a4b8cacd13c9251e1fa8dd0925328cc5ca8d22847f287c463823f0856048246cc7c9147922e63e48a3e91370d3c56a80eb1ab5221e0d6840890971db444d4795878636c212fc2e107c101ce12f825b00e6)) (q (ReplayFast.packedGroup 6 0x150c2f488471291024e04987870a2a024c3e3817d0b7e0c7c2da823d0f0a29745128bbd13fd08f65228a410e6218b4502864682fb024c3c4817d042f14543848a8e82fb024c3c380930f121f1c2df80510b6a05f4453851308ba17543b8417d8f8e14542e48a8f0b6a047c48a803101021e144708609042e08f414083851b7602d61f78154812714542e385c9151e16d42df83e5016a045407281bf076e024c2b1857708a205f41798503159229ac52c89dd13ea298c316831285e729344e789990b9a279a0bece8309ce15d2049c0930a062aec5358a5913ba28bc4fa85430915024e2ba8b0902720f0c55d8a4d145e199c04940c78f1e199a05ac5bf0a2a2a3c0c0826b0b6a1e3c1f288a9061e0bd43c68a43149e199c247861d0a86032c063817d115e0bcc2cb859b094a02d40ae87f311d630d20c0c515151e06042af87088303145454781810e130c2c0f3885a830316fc2da870903021e2c55141818b7e16d43f080510302290c5778efd06552bbe2ec8a628e1314542e38a8f0e12157c228801b10b70c2c0f685fa8e1316fc2da87090fc21644028856103021992384ca430cce123c2a182b08ccf17542ec8a2e8ccb140c55d885b149a27746d78a2e83031c2454785bf023e29cc018808111c21a2411e86670cca0604212401f95de289c514801f13c52bbe2f48ad7186238d424489ee95cf22cc5124ad195ce2b42453c8a713dd2b9e2f48c0695a3289c4e582c714512aee5648ad714412a8e53185031592290a54bc5d91df90fae4c285bf152e0fac3f04a978f8e0c9c3ea88d9152e21b254ec6f3093e1eac547869b11c200c42fd4a97841a16d2502c1c9169924d646c899f15f61e5a42dc97b159226222b4c49b1bd50f962e383e48a430d1c4d343e58a420f94192800b037e0c1c18280e700e207b429c4521930a0f92273ca0502a90f9606c832f01ca2a3c1dbc3b710b50d7e3c083330bc10ce637688ae862f139c5438a7680c70c9c4d388ef00c635020acc3270e36298c0ac875b1a8229643658bb1134d03165388a0914c629ac1b28543062e020c062871b094e179c1af40838316020a18bc3cd1c8503162a18327067a239c42688f910120f9442182e11156322448c80ff062e15a42b58203067214841cf80c505fd148650c852112692a060d3894a8fbf176c47c4517879a145a104ca4504122902222c43f0fbd0a3607382010d0a2ee4226844500e20204105828c8d8f0cb43634a7b829229e454e806a94f312dc3604a558f16100a4c8c72113211cfe39f8a5494db29b43604a758d820fd4536c32d00e1299e3128bd711f113fe3d884ff0c35295625e86c0931f1b943f543a78a8622cc0db80950d7a20344c7416982d20184530806114b6297436783a694730b8460f4a379b2616b24d1c34f0f31117e4c2845e8def03ac076822a89b739f426d445f947228dc4d186cb0b5a1bdc3ee845f0b5616bc03881f314a928de4d188c114da1f745338a371095299e5368a670fb929ce14082d505ad29b653683271182231c5398a7508561b6a53ac7250e1929ce193846d0f6529b622f87cf1345299e3ea89a294ab329c52f4a498cfe37146e84a39934628e43ea8a3f8fba28f658a872c9477109c5d44a399346230422f884b0fba28de3e48867864e11b46d8443d8a7a165c69484a9087a057c43349a39346297a51ac307061607c41b049a393461e1419349a394be1eb43c6846d1345093e150824e9467111432a4a1f8d0a382a35ac4c7143e1ad2518cbb706e928ae183830501d603ba50fc2451be60dfa50cc6d30da21ff2039cadb00e5103e20787e4941b1ecc3928a0c81df0e1415a80ee941b24cc56f88f8940b0234077805893e31c8c6c149e5876236ec56a80eb060e0c2c1a6866293b324cc4a687b2939b297c4dfc78b0f0126ce3c78780832b06540ab49a391b21e2c56e879693431e34436499f8f16297a4cbc46d130b1e3452f41a5835206944b048fb8f1a11b209dc901027623ea4c1c9830e8a2de439849718f5635b223ac475134219f45014967944e1b3451148278026285a22fc8c10d9e212a10eca2d197a286a081c4eb0a86117c4378827043a040a40ec45f01a6207443748338a4a20cc72548df8f0a26e239bc52515de237c39b81a510120d5c5a842078b82081a4acc3a30fd520ce419862091bf149430f851f106523462a38c80916f03fc48c41cd8a860e6c0e6432f94fe21b419788de8f8313b46c587c1102513463ae84d10ec104ae3ba812a8c23175454b400185ca0002303c0d9162118063e98e6a8b97257c45b45958b2a172a00cc5950031005e2ca801682ab16540aa44c58b2a1312260c5950981055e2ca815682a31654308406b82a201aa2d1c5a300d516ce2d9806a8b6f16dc03545bb8b7601aa2d3c5a700d505260a4806a829f053c03545b58b6a01aa2dcc5b900d516c6300806a8b5f16c403545ad8b5e01aa2d5c5ad00d512fe2d5806a897b12f403544b7897e01aa196c4b700d504ae3bb812a831f0cbc0c741d380462342010c02103a500060008606810b021417f425f865a097a217cbd1085d212619e884881d303a4425460d8c1a1f72429c8530fb9099e349826690c3133c43043318a7a2a8a044c3310111255e0118a3081eb2aec07a4109869e0422307c02712ad15d6037860e86cf0d3c1b344698d0e) (ReplayFast.packedGroup 6 0x10ee3f88636855722bc522423d8cda15242a5894111ca2ce436681d10c0624e43f2884d10be176c39b843a814303fc33840098c5a22f2000c0010f0e000415580a1149e000405085bf0032234c222823d074e21dc06585430ace1e2443b854308ee121c3bd89d301fe00242cb448791be0b84580448185c22322222c5bf00021f1c11e83a7014229745c189fe876706a458143a78f0a290a11ec00110ee08f42ea82aa847b16fc52180a18f0a0002041c4b70889000604188f5003216fc0418a590fc21d3c52689c3000216d46ef8667145e0c9c5dd854311ce11dc4ee82e10cbe2c0c11e81a909d60284264859682bb05743da40838b6a0e9c2ec83b301050e9e2df8905010716d42df800108ee2aec0da8481074e020c239c78d1449020e15487af0a862fec0418adb109a2afc35e84198832165a1d3c5bf157606d415487af000211dc286854301062b6c03f8897074e1a9c3f0874f0e4d0e9e780854308e60e9a240c1b50f5e399c3c68a4288e712a42cb43e598620dd2000c3e511ea00021f2c0010f1e0f94000878b1df90f962df85b50bb2241400043b38f161202012c78d1ccd000600c85bf084a00042da83b31386246c37689f514b229341c58025174d0ece00085bf076610942da80010b7e00642d483e5158a06d455d85031da63a4c15487af02fe147c239802505fa0c040b38a8f196e24cc135896088e70b8c22ec78d13d50ece1ba8781186108fe3c68c26800310945478001047e298c39583f4847f16d454783b30b7e2aec0aec3c3047d0006547826b0b6a16fc00c80011386239c5358a59149a28bc31686670a86331417282e715da165c30e815d029500062df845d0b6a2a3c1d9826b0b7e00642a685a9036a2aec3d783c3065604541c081390b3616743bc854b0a86152427a8ac3136228844fc8a2314fa147c000891888cb29ec0a7849a88bb1e0452f845195f22682212c5bf0fc10f964d8852b13550ede1db878d1d961ebc17943b79166355a179cad714490af64d889c3137612244de426d9b622302127c7350df5085e1c589ea84131e2c24841fd849e2aba0caca4113ce273c2458a44803300642e3800a82ff29341e589e682772aec20388e714b227744fa8a2f149a0ba40bf83710a86199c09d877b04da04aa0c6c78d0501055e53883cb13dd05463c68e7f14c5042e203840903422a02049cdf7141228bc22d85e717f100c624b8a708033024c00c80e50b0a0c2c01887c9151e079c2b08785087e1e1c43b8a43144a032c07880bd02722bb2018c0190126184c01880e50a2a0c2c3318585037e0db42df85b5151e17242e387a90fc2079c2b08151087e202c0fe810b017a06540ab8571031a121a0fecabb14c5006600c87890b7e00c400c85b50fc21e3c17983210a8617a40da85970e2e128c6b240198a2a2a3c3848031151e00643c281810f0e1a5200cc0310f52127c040855d0abe02fc28a85b50b7e024c1f287e100321e2c54e846503fa010c2c5849c83fb140c5218ac916c626220b8ca5d148627ac4ce82bd12fd00c604983eb07ca00c443b87c70a2a1f2410b80e5037e16140b88b4d03922a3c13581e70a6a1584213843f014e1e1c104837d0c92233c5288a2313a2294c4cd8eb50a862bb42ea82210ba2165c0fe814a842f00c43c4821700621e243c380310f9202fc28a87c7012611dc1f28b0f0f0a205c201860714860edc22886470d2a0724212821911c11096547826b01ce153408f8425010111463668982884b21dc17a86470c8a10941e183ef02f605540ed8385107e09144328b650d7110961c0822d827208b21dbc9810afa289a116caed144900c6049803101ca06fc2c285bf0c262d3428a8663039216d42b0842706da08b43c58a431592298a116cabb04590db61e18dbb0a0500c60188515151e0db43c7870886db2a3c2da8093006216fc28a8a95127a0c8455d87e106563a8c1408e930d0e18b455d81b505e61ebc2a184ff0b361dec1b689e6845b29ac52c84831c4106d645987b10bb22882018c1b50f1e024c2df81b50b6a1f843c5803114c61e2c14040318abe16d42e3811f00622384040869d08ca08b429784c508490a062848a4284af095c1c38059002d06d604985bf036a16d4547855f0aba1d9c02787e106420edc14082f30d0e22ec5fd43b78b7e16d4190832b86260bca190ca4d1312199c5bc43138a862aec2f48d9a85e72884333848e85033b2c7638aba836b16fc2da86650b7e16d43f0855d0b8e024c08f80310102238434e81b50d4108f6333861a836b08bc222852f0989024e04987c70b7e1e1c2da878513fe29745128bbd1485060604c87330c29043e3bc859e81272a3c049870104d614542e385c90b6a16fc1f287e1021e03940df8151030215dc5a78d6f169906062818abb149a239c5048a59145e27744fa86670a8638f4174851f120204ac6624151980a096c2ba805902ca05542608568821f024c08781510f1e06020a8ca8f0e0214542df85910ac22d3c1908d6f0615043e049810f0f1e024c08785bf0fc214542da8a9d0f16140c5218aef15920caa087ca8f0b9216fc3f08701093e0204140808f164e1d3c35385b5047a199c00c878d08e61ab421240198b7e16d40a88a8f0b921f8414081b50a2a2a7408783f700320672140c49b1522375c25d8255002108f65268a2102fb))) (q (q (ReplayFast.packedGroup 6 0x15445178001143a28240d186f90cee1a9c21389431762072429089a701260b3c1108227054a11ec394876080c728bc0008a1d00c635e44fa8685134e31f40d789c280c7000424a8a1d1412154437c8001143a109c4a18bb1039214844d382cf044e11ec08f806286870ccc5e442c786660ba45ff81010e510af60628a09000223d452c8a1d092a2a7a062c015018a0f2c157845d0a050ace1df86b2818b005400080c50f661be415e40c5818a1eca085c0fd12961b8c1598760818b042c00082c70686031408ec78b149d031608e80c487d7185c3d341918a7a0efc0c881b30812058c2a943d986ae0e9a1dfc53d18a50e9e293894b0ec50ae63c589d2818b1c842b18617018a0ae21a1c10b00020d0c16343679636076a0c1c3670666060a1b3c8471395060e1a9818286870d0c1048a22868704741a143538be61eea1a1c7210c2e0d0c10489f8868710dc5b480c5886e031218fc78d14250b4637f8a6c858f284c3c58a0b04132b5c2d6410b802a000410489ef02161be45db82bd8e2e1b0c3608e7d12860a0c46e410b80020054353820913de055c15e8a1715be2edc3da874b13ae31e408581890141082600a82af04110af65018a1714a610dc3c78f06855f0f0c12bcc0511b9082610480148483170c1b342098f661c5c0a8c61511b9047644485ac8217294c5018bff0ef22a7a050c8990e4d005630b8001002a02845358a0114ca27b450a8e350f661e0c4608adf101e1ecc33b87b511ae07d44ea8c7905d20f8c47c8151023a000c2198191021505466c485651a3e06ca08ec80f018b343c3d340a18142047447a40a1823a28241938015018a000450e8677092a298c51780a1014624443c6832713ea239c28189dd06660ba445581011b12151412040a1945e000424a8a1d0c2e203438e878d145e0c9c4fa88e70a06388c4ee811506660ba44558d89179204044ad854502ee028208ec015018a1c6462181511b610316538815704120312076c78b06f5027e04f8a66818b000471f8a2902ae29c43da85f30be21ecc248872511f21e3404fc9ef11b61d2c4eb82e91bb622ac2a288b6802b005404f88c110961e3c433409f8c2e0004062809f11ae29ac5008a1501da29442d6853d0f862224407811f13760cf408e8df7100621344a58363106e0e7420681ad1a9e0d0c214819881db000404f8a1514022cb42d6409f802a027c47a40e991ba171412b409f802a03b4062809f002a000415780e905731e2c4ff40e98b5a1e2c55e8b670bda1c6448880e913710abe38c828083c3004c50889af0c5a05c654681d903a2078204fc0c5002a027c0b888f485130b3c6fb87b10bde13446a0880f12d505c608f8288813f00040b880c5002a1c64144809f15fa1e3c4e3409f813e1e3c00c42898e320004140cafd0e91056631683b1151a0724182879511350316062801481db1e2c01e40c58f16297200ac015109623044338985002b005400080ed1386239c48d8a6b092a28745318a09145e04740ac80c50f86390c0fec2e10f7e22ac6448b2f048105665358a71141219dc0fe8a2f1412116c28d847d084e05620feca2f1412298c5388a1d092a29ac47386171c8619dc08e82e1020222ac2a281fd1222028c12041fd8e3a2c34445891901fe2dd2076c0ed007a1e340fe867714020b1c4e341fd81da07f401e40ed800200542d682bd01da2af456882810126097c4fc8a270f8603a2140cad11452097e3c188b281d32d9c6d8818b0e3203a20fec001002a29945148a171c7e18943c6884711b626f44eb83bf05c2097c45580ff0a8a1dfa0aec8b30b59005600a800102ba047c50e415d82ba0dec57385ac82bb16b43c68ad0823f237451b80d583e60fca00ac3650002047c0ae817103fa0ae419e80150eee18b45618a01142a047406a41fd82ba0c7c15c8171119e29444fe8a2314a628441f88911108e1894074c80f023a028c4b0401581d200544138437120503a618f864703b2074407481e114021f9c50a41e196ce36c438c8353031607f2074c0e9142d05c601d8e5282bb136446087bd1096027c3c8411f8762000446e85ad120600ec56880ed146e02fc1838b09069a0f0c05dc03115ae02ea076ca15142e1224505402181da03ac6a2401994a2296452982c713a100061f58019023e237c000802103c2112c030815d12860724246415d800200642df85a9023e237c01081e10f8e05a4030844b158a27ac171838b05fe02fc2b0858502e1008608f828102ba000408f87c703c205a4030847706ca006446f88770b521e1c52e899d144a0b3c33c85d501960ecc5818aed0c362de462e8523105200820f0c28913fe047c144815d0f8e078443b85d517062972144c785023d0a061578a8e82bb16fc1d3811e824f2ec4093411f82ba047c2da8a630b7e0a020aec001084a1c0c1ec811f14c60a242da85d90b7e047c0ae878f0a1d0576168866714c61eac0ae42d18cce298c52d89ff144a24cc0da87230a3e0ecc0db8b7d04d62a3a0ccc2e503310a2608f85bf148508fe59782d0823f16fc0008425067e0724222811f0b6a2c744fa89e70bb208fa08fc0010cfe1c0c519833f16e2018400c878d1be62a3c08f8a1f05120a0c3c5846300b214040b288ac888b000421287031752000403085bf00321e3454785c90ab6157c50f823b06ba201a1e3c3c71a39) (ReplayFast.packedGroup 6 0x222442688f914261ebc4e980bb13720b841348087043e05cc4b28221124a03cc0bb40bb8f5e234c4078df7111220241d880e9133a0b3c6c78357017503a66fb880f111221343fd821900960bd429e88f9102203a46748553022225fa0abc03114b9042e2058275081100c63c5801980620c9c00c807d8666378200cc15700620c9c0008a5914e219b45178a1d092a006403e85830dc61b846ef810a82b313ac2768cbc821727d4473850313ba3624174812b00cd006600c803114b2055c0ac800114e228bc50e801508ee185c6ef89f5064e19b4473850313ba3624174810102161b8407e4159800228bc50e84950d4e20346ef89f5064e0b1c4ee415780620c9c0ab891b0a420d241998989048227720abc0311bc2000400c803114e229640ab8a2f092a0d94193800114e219b450e88e7002a11dc30b85ad0f7e0efc0ac810b0bce160c27b8cbd06ae03fc2788829028216620acc001143a056c37f8b5b00c603444e14157945e287424a880d1bc20c9c47383650d4e1e742d687bf077e1ca416483cd054e2ffc2038d8f160e1ddc1d58279082103b61648e991b1e31c2018c0ed0f2e00c41ba83cb041103b601880ed03a23b5a076c031002a00040768a111446293c29d8a530e421c7c4f48e9308ee185c4238c31132220243fa883110de055c3aa878d13a20ccc1748067197615ac6c4834b18e2102a0abc07f108a293c46781570f1a27441998d890365055e527853b041e1f0458d878d13a20ba41a1877b025b070410140ed806203b45128ecb0bd216b2076c031000203b45148a0b0336278c1e587210e3e230c096899103220faa096c78d030503b642380190d4e00042d685e915ae30c40ab89e10e3e264441d82b281d3202443d8357074e10e43e0864d0c8a18c40b8403180621e5c2d68a5f11f62b5a043c53d0ef6066421885f4806300c400c82af0f6500c60188019002a11dc38f8721010e03a40768a230a7616b42f48cbd111204763fa84190f7103b6390871f01da289446989b9127614ec42383d9101211fc1ab40ed8cda1c8438f86a70b5a14f4444899100fe20ec42282b3118626c419e8d3501da26540eb87cd124a1f4448c40ed84321e341018965139503a60008a0b142616b42f4804195f2010205dc66d0a7a04b4152843908461932043c0190f52018a018c019000228a471f815d1452203442386a70b5a02841e980308033000400a8019017603a4043832681d323d408e8a5502b203b40ec81bd08ee1b343c580e8837b27bc0768bb682b3079414040bb8032005430b8001017605645358a59092a0ce20acc08702b2100c15b8315145105660f08159142a289c4dd89ed1c6a0cf41c587b50bd20ca45db4159837a11dc0ac41bd94ca38fc4de89ef0c5a318205dc019002a11dc30b800105ea02ec19388e714d628745388a59092a27d4366866d0c5a250445782ef11e62cf42188955107221ec0b885270e3606f20b8c76316360b340ed40bb8032005405d837b14620dec70d81dd06f605c40eccbb713d905c6201837b1c3611dc30b81598d9a056205dc0190176021e0438a30817700640ec80bb02e200044138af70c4a203c423880904da07760ee8a5084db1b341ab8e3504da36220ecc019000202ec0ec82b78cda07861f88aea83b30bd40ec88d7142a294451389ed1c6a14ec3da862511d617cc1ee88f903c209b63c681f483c320446c481b300ba10e46c583670c9907767498db083b31c640e8c78d1885056638c87b116721d6c27684cf0a4e21ec16e801f10e2164a05dc01914ca294c31689ef1452000450b806705d2056200cc019017623d2074c61706f61ecc40783d50eb62ce4571843912d502ee00c878b0176296c6d8878f17d502ee00c80bb06f62bf43c789d681771e2c00cc0150c2e000405d801902e203a45358a710d9a29620b8c967145103a605d80010c2e005400c845f056e0cf4413847701d205c422f8a5107e21b4c36887a50c4a203c1ac88f91012361c10f80d1102221ec18182e50a4e35040ee417195a614ec36686e30dc211fc312880f108e0d8a074cad30a76299452986d91a6a221200cc36508ee006452f8a63144a29740748a4e80330d94136801911ce29ac50e8a7114b2125451789c3123618b43368e53151a160c0ec81d10c0622bc21882e70332183c42681a31b11006600c8a271452288c65989b10cda05c200cc31508ee03a43c6801881d319b41f981e10a761d743ad87a50592362c07441e183c228521f9c1e519d60f663368849108e26445ad80d1019210ba18aca65142e294c4de862d1d0e05663c689d6817702ec52f80bb0b5a298c000837b057a22cc513896702b10af64598a2882b3288c57e8159139503a62c1896a81770ec400a85ad0c52237431380e901762304193884b09121e5a05dc001017629ac50e8a7114b228bc4a081c916f6356a05dc3b100020af405d83c307a236ec56a8b090cc603ac05c830508ce226c094849901f2344c4e542bd800207b43c68d5b0ed203e2136c327109623ec13642a590f60f6207cc1e501f1018e1d882a4802b00540318a5e854b2374113c25b07cd018e3c5806284432b7c4078889062a2592031c015132e018a0d7c77b15522ad2062c3251661018e00a832704121e5a00ac015018a23d200ac2bd018a29c400a8a630002287403184950b5a)) (q (ReplayFast.packedGroup 6 0xa744044019804a00645314073810e2e7c316826901d900663c580250032270c0008a1d14d628bc52c862d1d0e390a00cc02500fa009453180190002009452c8a6b0c5a01cc241878d0f16287424a8a2f0ef603145b740738f1628745358495145e2dd452c862d0ef602c450e88e70f1a2774455831100e50066012801914c503b6495877b05ce183c2aa82f91c41012e1d5880510a9010e31686d901d900663c6878b0002009450e8a5914d618b44ee821b0666000c52688e702021254517877b11563a1c2ee801913860ec42238a090d0e010c24180730622145c1b6856b0af6198c7644043941228bc24a8a4d143a239c10c80c5131216340d580fb024615ac021804b08ae2ed420787f6818b0d544b840739b1218b408e864280af154c020ca8b1a5100960128a4f0006015c012800102021d3c40b8a131dfa290c52d830f0f1e1ec439188d3126606dc5e98a2507ae14ec039402580ae00943c68f04804b010401280570f1a0312076c1d50c8d03163c581010e9e00047808bd301d218b43d881b715f224cc2868723095e3384039c77b18a602c403981530fce06ac328861e8083015c0008040804b000c02b8024813f1e2c5104057818a04440008057142604043a7809f0f1e3bb204fc81711a6293c3c78a5b0f5e17942f185df0e4a25344e98815109e0ccc0768675021606a40d5809e810f2cf404341118f16015a04fc21b023e0b844114057818a177c0018a27196638b42ef88c30002282c51180030bca178c08080570b5201dc07b8111176e1ecc76283c307a6213440486b50ffa197c36c8779033210c404f41118b5201dc2ef88c30bca178c3a787250f5e2534401882501da19cc33a833b197e04140b9812c80af177c51180030222015c3d983d1025b1e342f041118006044202bc5e30bca1c943fa886f129a213c40a87af05ea177c46180011416000c080874f01da19cc33a8461021606a40d5811f0f1a015a08fc21b01a60de2076c87b167a04743fe80ed034a14a420484370fad047636c8b310c8d03160018a430f16000c5228a43000603140bf89e714821ecc0018a210be617c4392884d000628843168001141e232c03382f105de05343f640c5800628842f985f1000229043168a0f1196031408e89b500ce1ecc1e9884d029a066208ec0030002141c507877b0f660f0c1e889cf13ca0d3c4b840c5800628842f985f1000218b45078725129a1ebc03f8831108a03142d489b500ce2d6c6c480cf05ee221a088c78d06bd03161d8800314420004283862d141e04043a780c50ef636241928970818b213c4188a210a0e18b450788cb018a19d43c689cf06be019c08582eb035a080c07d8ac0818b18b43bd8b3d0ffa1b646b680c50c8d040600187e081f31be436186c111de39f44a140f3916a22c2076c1a50c4103a656988c281772f4c48687fc80e7177c36c80730ff9000e3ea8002813f1dec554864a8123033c6f382110605021e5cf87fc80c714f4727405d9112007e1f0895280332cec4fa40158952242a001c0030f1e007a001c063003e1e2c001831b002a0064043805c8007005400c801f00c601743c585030ac600041fd85ad0d320cbc5318a5d188637dc76587590e42284c2f789d313d6234c4ce838f071a2cdc0018c7901e62482031c01f0122018c0a88d2d04ae1e3c3854091803e1e3c02ec01f0f163bc200fc01f130a01746ef801e80bb007c02e83b70b59017600c805d002a11dc30b85ad02a21c5c15e88b30122021e34c885680bb007c00a802f00ba16b423b808708e5024631582891329017600f8a2904be16b2017c001063d007e00c8015003e243c06c83bb065d007e00f83270f2e11b4104401f8032005400f805d01222774017868314c500be4fa83fb1c8a00bc4e1409180ba140c00c801f0df2005462187170d821b0c2d682f30d063914606842110ba0244260405d803e018c531801f0b5a018c00a84770002017439d80871449018e00c86f900c60054341827b1c8a11246f9885711de0f9a043c53d0bd232f43128847101e047202ec5ad0063282c32789c8803f006400a84770c2e00040438503003e239c5358a1d14e2125451789dd13ea0ba43bd8545115636244ad8bc9168e040407f81110fda24643f288351082286407681fb0405007e00f8c430002140c07c809f06f61c6438f872100621a0c46b8a2713aa27b426a853b06a60ba414889910ef6056c415881f0366256c5e4816100ba0704128409f94ca28a471f89d713de0ba41f0809e810f00040438a1d145e277424a8a7114d6239c1b2801508ee16b43df88ab0176270c1708e87043e3224088811f01d2129c2f384f70b4203fc54240e9879a03a428b411f85c2087c45587bf185207f459780ff0da212941988d8b0d6e179c49082990ebd044638e880d161a03a64268919157e03fc65d856a8177000450e811f0031021e56885ac8063079438c871f0e4233ac51389d51df63a1c1708353109a210c10f8b9312ca05dc09640198062267c00c403180321e3c018833305720062018c01911ea00c400a80190002055c3c78503184e310c2e9808713d22744527857912b5021e56f880f0ac6185c3c589eb11a6284c4e982e907c61e9c0c889908063021c0188a62810f00642d6801514aa055c23b861700621e3c52780011dfa3bb44698df7101e) (ReplayFast.packedGroup 6 0xdd437987b10f6a1c5c1e1809f016d00be193872d11b2231c03e83650bb2222465f80d0804b01dc00180250016040400c86f30002021450e853d0aa2109c063802f0ca9031e50e8a4d138614f42a88d93019223c44738a590a6e2c7406380d18a7a15442188d350efa015a063c0c7149902de2e583fe813f0f24606869301f1021600c8001000604040058025013e0212058ccb70141027e3a786a7010e0c7a042ca0f1112021452187b1036e1a9c3a780a10c4a027a042c5e90f1e288203ecb5706e901de0058001010a287429e810100321bcc2a8842700ee002c0008085143a000c526853d0aa2364c47380190d4e29646298431016227d4475807d0b2e34a430d84e9095a02ac36440b18002000c042800b143a364c05f802507620c1c1a7878f0641021e2ec80d4810b0094005810100321a9c3a7800300022224042853d010e0004001800b004a0214058817f0f1e2aea058c00b0a7a000c01283b10aa602fc183834f0f1e0caa042ca0f15922d5c1e189e115aa04e4576889e805f1a44349876501f100960808019004a002c37980010162040400c800b0d4e1d3c0018001005e222429e8085139e021e2ec8948810b002c00183d1041a241455d40258016040400c800300021e740428025010e23645ab8326810f113c1b28087143a293452c89dd0a7a0ccc2a9855111d610e415d804114c6183c3c5838d0275021e043833316ae273a043c6a70e9e03b42ec89cf05d2021a042c90f0d4e1d3c05b88e7143a29644ee89c30a7a364c3c982e101a2032404285510f360e7421c86ef0ffa253c32340b78d4e1d3c05b80ed805e399c06ac53d1266252205bc90f0d4e1d3c2ec89cf136a0b84043c3d100b900960058003004a140c4fa8ac913cd00960058019000600041d88025010e2874526853d16f2154c4c480bf1ab639cc33183850a0a05b43628594810f00941d8800b0006021c3c5850e810f0c4c28640258016000c043800b000617642f489051441002e00580b7000626cc00583270202006401283e4816f002c193846d0f6a002c00189cc8017002c6ef81010032002c01280030f1a142a012c6f308ca16e46f9838504b616ec038400b804a002c531404183520e3c204400b80320404001803f0016035473c402580321a9c080874f0006009405b85030082290a05bc019020200945f586f30f661c5c05b40258006009408080190de61a9c3a7872b0d86091406a8503112216a462180ed1266254c5ff829f138a0f7c4d440ed93ce2b1c4da40d580320404379872b016f16ec53a4025800604043a7800b003200942818a430d4e0102057c779178600d2020c9d313d60ccc17489790bca007a012c6f308ca0ec41c285bb0b721db2005c10100321bcc001872b0e7e359453c86c3065a002c2dd85a30b4e0b4453a8259050609541fb830b0022036c05b816f0339006601280191309009600c886d064e000c49a4019804a040400c87030002010405840779752298a020c003008200940c680ae8083010453180250002010403b8a1c80830d9401280ed01aa04440208a5a80af14f402b40418bb21ec40db8723111223e46c9882b0081044606a8003148503b60008a1301ab1e3405740b1943a14f406a8a62815f009400080af143a01dc53140af804a000c000802f00ee2a5c52140778a7a04040768018805f283c10689c8804b00bc012878d14b500be012800314d6291477d8add144e1e2c52d4025815e1e3c01280af00061e3476a4025815e1e3c057878d14c60094057878d11a6000c5218a25061e18cc31a8777005e38b403b85a913722dd45e98625108e06dc07a892302a60e7445240af823e23d4058811f004a00bc00c80af18861abc3c589b9042e24b2057c5030ac618d43bb81010e06000c579832f18862b7c39286af0f16290c4e988d3125a27ac49980af1506376a058c025005e040400c80b10222298a058c003003200bc0128775016216a4079811f0c6a1ddc3c58a431dfa274c4dc8beb1266178c1f08dad165e248a08fc02f02020064381811f14c628bc6898ba8823f0094017810100321c0c00186811752109c17d41118eea03b638180d5954e2ea2058c5bb0b7203542a940258162377c01240d581aa01c2058c0250f1e0094187802f000600043c680ed01d238b452181b70f6224cc51283d713721c8c0338cbd0162054c47c82e5019e15ea076c0250f1a01dc0018ea680ef00bc00c85bb0b7201c40f98d5b017e2d6c5124025805e0094531810100321c0c5d4842716d21e2c517402580ee3bf40018077148600bc340856302021d3c4e985e50bc60f44199821b0f66276450688d30e4a213c01287791262208c59b81ab0215009639288d304360ccc2f285e3115624642dd85b90aa615442168071085200941358b7c80ef00bc08080190e06000c19f8ba90392109c07681110f1616a4499807715f21ec40db850d13521c8c6708acf0f9a054a03bc9330bbe178c2f0807707a2086c170826310461eca088c0ed02021c0c5d4842704021e2c001811116d21432088c0e90bbe17844ca83d1166e2834498855081db04043818ba9084e000c00085510f16141a017c02f000228740018a0f1392284c57d80c58f16282a00cc01914be00640628451064d031600c8003137d021e526807d91ea199a012c1a902ce067c206840910f6)))) (q (q (q (ReplayFast.packedGroup 6 0x3241c5853d0cc20dc4124824d04960fe42eb892080130094001800b11be21dc000879110da243c03e884b00120d9431c82e1118200e417f80c908be231c01788f10a3a2bd4597826f039e0f3400a847880730e74017c53d05c2087c4638551162e23c428e8cbf0aa600bc2b1806310561fac2528184805f14f42a98617118e1e5c3c08bbd0e2210f2012c0030f8e0094005800311be0cf403e8877005e14f42a8842711e203dc03d8ac300ee002431c87ad00721a9c37c894300ea072417e839d0132147429e85511b2603246e489d3010a01cc0318c990fd5026603b8a5c8073364c0648a5b0072274a03dc00b0006237c03b848080c7208447c810515c9015e004800b00061be439e8127128500e617088f11b922af429e8c8911561dec48c87ed0c2220844168105131a34c403d80568013002401c401d8f16288a00cc84900c6006469a877b05ce183c2fa4009804a002c0018001001200342d488df10ee03cc3c28a4f142614f400e40858a3a15442ea8bbb177a0ee43888c5880e72ffc394401d9a6a00643bd82e113ae212448440198eee0efc32f8d350c5e255c35183008013000c43b801d0012158c005801911be1f1c2d480f300c601cc29e8085148229444e88a531b2637244788c891156147465f87ed123221344108ab915c9021629e877b0c6218bc1df865f12ae364a039c0f304ba0b843e5807313a9002600580190006237c43b8001117e28545078a1100121f1c11e8a16803b002c00c800311be21dc3d68001092a00243e3801d19661ddc2d480f300c6021431682ab077e29944ea8243109204aa042c611148100763bd82e1139e00744e54009942a27240048a1080f7175c3ef404186c228aa01cc07714bd002e03b8a5f00061e24005401d91e215442a985d51776032c631845907720e540814013869a041a005c0030f0e000c43b802f0a7a004c00586f90f0a1f2400e8a430aa2109c4b984a312d2289200ec00310ee00bc29e801300161be43e482f506ca0ec46aa818101320074399801103d6154c36084bb0962029c05f84a300e228d40ad811501a620544148184801700e4020807d00ee000c43b807b0a7a004c3e4863905ea1544005874f144a17545dd8c6319160ee40ac88608017274c199800a808301f403b807b000621dc1d88d93017e356c11680ee801714f42a98551157a02141e282e91792010415d877b013a10540e0800b087502763a28a290262027a042c9e313de175428e8bbd077202ba03dc0030f9221dc3d68001142a283c4e4803900f5002e1748c8911561dec005838d010a04fc09e895106d6052c3688478810b167c358837680f70ccc45f8495141622ac2ea82431776032c1d98aed0c36165c07f84eb0952052c48c87ef11f2145c0528b31048e20bc161827f071a0502009c0250006004c35388770002021403d88cf1422274424289e90a7a0ccc1748d930ef60aec2a88c45082a070421d407b810a0064001801305ea00041398003001a21dc29e809d157a15442a9843100f6271447587870bc2272c5bc8bd30a8e2ac203dc00310ee14f4006809d0aa2154c55e807b0f16297419984310a7a27ac1a1895b078a0104475800b01520e34307407b866614f42a8843111e2154c55e8a9f013e19b428e80af13c61a341e2807a815f36bc5dd80cb076603fc40e409f8a7a27bc3a28a2905d2151c20b8066813b14f44658a47139e279c1ad833305d215442a9877b087210c431883430576002c4a7838f071a1ff2042c0190006004c00682f510ee00040428a4114a628444e887870a7a15446c98715144611dc2ea8daf07660ee438888d0810b000c3c3802f0006004c00688770a7a0ec435387ad00fa154c05f8d5b060e0724192807713a614f42a88431157a021429e8a9f14ba289428e86e30baa2eec43480ba810b100c47886470eee289452e8d810766147439480fc80fb006452180778f0a000a01cc787000500be00082730005004e0018789002500963c480028027000c3e38019000621dc0008013119e29045298a1114a2274429e83330aa622ac478851d004a12144f48041188a0aec1748c89001624643f2838d11f228640a5871d04961ada012c8770a7a154c05f83b11ab603bc09c8aed0f0e288a009c0010032000c43b82f5004a19b4009853d157a00bc1b288eb032a147403b89d503ea00e447882e900f7064431d8d8111f101de336853d0aa210c428e86cd115e0bc43f68076805f0004001887700320bd4012866d00262af41df853d005e29144ea81f513da364c47883b1017e154428e8d5b086203bc09c859f095a21e443a87f5015e18ec6c0402f8002000c43b801905ea00943368013157a14f44a086cd167200bc0ca89c511ca18fc03bc60311e22132017c0190002000c43b82f5004a004c29e809c8027000400c800310ee0bd4012866d117e28545078013139218b44a08b3911ca180c19981c9005e27841e2811d02f6063c03d402f884e00040098a0f117e000c43b83b11ab60c1473b85f900de131c26f883313ee1bdc1aa8ef502521264250845708d6135a012ca4711b6285c53289d70a7a18b46c98a9f1156086c3bd83bf0aa202bc218887f0fde067c40d8e7080331f24001400b85d20f1c47f8373027e19c2001c0010006040400c800b00ee009446c8791064e00bc26c85d916ae) (ReplayFast.packedGroup 6 0x3bda09fc0010e9904f60008510827700042c34131800212e2096c0011d4904ae00088a282530004249412780021832091c0010f89047e00087d282330004347411380020a12088c0010ad9043e0008e2e820b000430041038002395a080c0011cb503fe000891681fb000447140f980021f6a07bc00114d103d6000854081e700044ed40ed80021f7206ac0011381034600087e2819f00044c340cb8002286a064c00114dd031e0008a4a8177000453b40b78002281a057c001145902b600087128153000452b40a780022692050c00113e5027e375870e8107032c5818c5d15d9011e00684fa805f01cc4dc401d897a0e0a004c01d001236fa00ec00114c200263c28001008e00bc0048a7715122962004c02f008e002404f80a7014200740548a4101061e2c5118b550ea21e7a041ca41173236741d489e91b0a020c4fe8525023202b4543401d8e9e2a2452083f116aa0072056c6cb0dca02ba041c083015a1ed474583c300d62e5c1c040af86b205e404e40ad8f163892054c047005e2a24053c0011a4e00040508a4b0bbe1e3473140a58002295c3a78a690c02173c16e8b671b620a8427985930316262a050c009097e027e017804700fa2a243c58e65119e00bc0238a230bd20ea46ce87a11afe263c53e409d8e7e153a04cc00102d5024600089f31cb60b8c1c58bb718620f7c1b4829f10e6213c11f402f800200bc048854080cb1cac36186870a661dcc0328cec812312fc004402f800200bc023809114e200fc18b409180fa2c540234085836a2aec3d78ad91ccd01f60008d2700b7000403e8ad6805f011c017804700b601b60008b1514ed016e023805b150e01b2034c88900d101b6000805b008e00242a688e3122e269471988530c9a1dd43bb862d068234fc0b3806d0cbe20044318bdd0032349a036c0010996165c2f48d2680b7011c58a8001008e238c48b89a51c66044c1b2805b00da0004052807d8f1a161a02dc05b09a613343248dc10eea18c431781850b3e20b405587ec80db000444488e300da0e7c31e8b7705fa1924056815f02c61de4172810f0812166c20983d30bda1dfa036c0011112238c37787fd00d3253428c870c808f00044db89c1172a00044db878d1352270c45889c1137a011c39a8d590f662b7c215879f0e2e002436580790daa1ba43fe87e90e4e0f8444885b714e9007e1ed83e3003d011e3c689c30f16093a00cc54315ae22cc04a806905520282004c0090032212c39684d900022a243ee40198002002400c89af1422286c5448a16803300644db802f8002021200cc009005e237c19e8b15000221dc29e87d3003229ba017c02f162a0004017833d0012238c3e98a6f14ee09a4424880f008e276c2c382e112ca223c56f821f101201fc3fe8845083a080a023c00100120cf43e98a6f10921e3c000826911c628b47528884805f00044e08009172a26f2004c001147e000403685a900022a4c004802f00fa2c5400088e3140e12e433980f704d2011c5b08c53035e1ddc317865f12ad01f600088df138222c44da89c3135a1e7c21b8a9f12661bac37487a30ef2156465b81670fd626e447c83e10f1a26a2017c00100da0004004807d005e021658a8a56805f0004004807d005e21dc006853d09f6228c51c877a805f002403e8073001201f458a8001001201f423b88e3010a1e2c017408580020b842b7402f8002292c53b8e2f1d4a28b4594821d036e34d43bd802f0c4a025420d80f5055901f600088df138226d44e1840118ad01ee0a488d508c901ce58a8076801301cc58a80010012298203bc00114c101ce4dc8009800228fc3e78001001201b650d8057962a26ba004c78b00ae2c540044063812a048202bc001145a3a9402b84b916d1015e000806300120cf453b878d13b61cac02b811508ee1a1c2c4853300da013432984a108ce0ef45f0845280db00041708a5711c6245c4d28e330ef61f344a789250fee012411181ff14cd002603180570f1600043a788b1022a27044e180051362002404a878d121e26a44e1872b0d4e1d3c2d7873511aa29d43d9895311222ffa031c78b00c5019e079800480c701b4031806680db00040338a2d11460004743856e80cf270c3c589b1001200044e089bb136e22c431280951ab2214202bc7cf0f161e3402b872d0d4a0c9c3cb893f10d9015e3c6807700f6000403b878d121e015c4678a5700da296202bc0770f1a015c0338989007e269c10a89dc80cf000403b878d121e01f407983a91a720214067807305c2098c48f86a300cd01ce1d484af00e502164bb896f0dae0d4c0958e8680fb000451689db130e03ec2c38c2880ef1e3402b896d136200244d480fb0ad6115c11d87350cde07e4560405780ee015a03dca1d12ea282c49f89c880ef13ec03b406d92fa288c4e8853b01f601b203bc00113b6228c75288bc80eb20041a887ec80e70e84048406380f22a1a02bc00110fa22a44e089b71376270c4d789b100733564423862510a100be29d8bfd028900964e7876f12f500564f489e10fce277a005ca290bd2285c15e8ad7197a2dd415484f9030e0282004c9af0a7626c2001c53d1811000600187c700061e240018025001221dc00087910a7a1544213805714bd0026001800b11be21dc00080250f2221b4170890f00fa087c46388c100120dd41c583c505fe)) (q (ReplayFast.packedGroup 6 0x2b841fe87b30706065c38b80de8213005403d846f00332e5c00c40df896e1afc06f8a74803b09841188d970dea1b1a00cc01500f60e041e183e90f6a00442e9801c802b006400a81090f120362088c8a10011042600c8195001205fc00a8877003207c43828109031e032c00781110a7a02fc45c4109801205fc38281f102120664004801510ee006419287a307121da418641999cda00620cac0150f1229fa0bfc0190212063c0bf874b1d421b7c00c879f031d05fe00c8109031e011c00a412f8f0a01da084c7890029038e00487b70f41005607c800900320c94084819514fe041c0048019032a042407a878b14fe03640c78191009a0c9400a817f0d9623543d080e3128901360048689182204bc46a804c81bf037c00441958f1a042608480190666274a0c8c9270011063e19980f28213042400c8347133904d600481bf0e860a3c6e8410980ee00640c780090f1e064407a8019064a04240af8135029e27ac5318a4f13fe284c5128e7f07222edc1cc8aad0a761894311884716fa23ac32182a30869064600480f50032249c0c7c34912fd06361a380a6831710044cc418189c200220b9c14f0253001450941018d222f9a00fc52f0e5e1dca00cc1290f0a03e400c80bb0252007c0b980a18f16019a00fc0190252007c33f817b017602840b980f312f21e2c014810e803f006405d81010252007c08ccad7015b1e2c057401f803202ec054874f014204a4056878b025a1e3407982e9115e007a056c019014204a425f80bb0f1a03cc3c5810f12f10066094878501f21e7c09480190302046436580ac82330064094867f02f6014601480f480270024009820117721c1408c84e300a201c414682931469061e004868503e22c2c3b54073911201ca0c0c0f90252006433f817b02f3374407a41778b6e01c20b8c8830bed018e29d806282d727dc33e89928227269c33e8a0880731b2c0b5401580f21e845e5839113d218b400a401989f605c407c800d00322b344fa40198072044c0bc874f0d4e2b344ef801913c502c655d81b502ee0aa449980b082ef28844fd80191499044e04d818302ee0024094818103061cac3618a790cc605cc73b802902260964182830b01b60d820c1c87701e90606094887700721e2c07a817702ff1cac34486c10d860e4c3378b5305b218a4589401f85d2007a0bcc78b025105c63c28128807304a43c2803901f1002e0058a70807305c43e78b1f007105de2d788d4815b2ea4213878b02ed022e0bd8028807304a40b880ad00ca022c343878b02f200e40bdcdc5001105e60b881290f1602b4032808b00722ea4213802902ef000c2a88eb6807301e43d08bcb00721f62056cb1f02ed013600485330b120eec1aa804d113a128427180ac82ef00240b88129040205e403c812f0f422f2c094808b02e61e2c01c8e22825f002429986870b120d54026865319ae11a4233817701b604ba0bcc1710a6604a4343874f0d4e1e2c01f8b1305b200a40be8858811704a40b8808b02f2018427d41798b822354032408b801204a40b885330d0e15fc117806102e605d40bc87171ba207b416c8773050e2a54045808082f301e462184aa82ef1a5c6ff801082eb002429986870afe08bc0ba80811ba224f454a8b1282eb002410581e3038e09646e841738f1a04a201cc14f1afa27844f1803913d105c6094816f8f0a03d204bc745012e28a20b6c00901ca1aaa0b5c53d1541058e46d8005142d05860f88693156e2a620afce11001105764c0804f12ed056655e800482af1e3c0574153846e00220a8c06f1ba1053e07488be829b27fc33e899c813328845078507013104de17a8008805f1e1405d4009805e1e1400440d58f0a29c2060c80f00e5026e43b80f88013002407c40998c46018a047c5fd10d501b66c2806c80e737dc036cd1912c1015e12d802880130024487878d14be26e419e800980121e14004807311bd013e2ea81cc8013023c060800902a6013c033805700da2c5439a8ad680cf02bc09d8ad680af04543a7806700ad01b600189b112ee2c5c505400982a60024017804f01ea030406a835d013608ec04c806c81370184029809a8133093c58a809881bb01a40a5409b81362dc433f86970b0204dc0d880710c52223206ac009005e2dc407a85c104cd03063c6802e81371604030867f00a61c1c6e88a3303d20372048c4d307462572047c0bb162a270a027c0f5001200bc027872d064e023c3c580c10f2e1a9449f89a0811f0544027c009005e19fc07a80910182026c2d8814f009e0e0c25f80d4809f053c2d8808f001214cc2d585af005223a41c1814d009e019414d84c2829b19fc16c81ef16261ffc32e40c18cfe12fc04d85b1029e03041c180d58b5e136a060c14f0b62023c33f85330b1205d42d788e90b5600a46a383e901822c4c2618382813719fc34b809b002216bc01488e905aa18a43b9409b8cfe14c404d40c1851629ca04dc88d005102460a680d501ea1d3c0a98ee501fa02bc050810101220e2c6188bb7108e0b8c1ef8409058a21cc04d89531062055c0678545174e03040e541578c2e045425f81ad043e032a0a9c78b005d053605d814d13850546076872d17320dd206acee501a905365cc89f482971b6c3cf4009801228f4076411b801a0342000c001023505260008454828b00042e741418002) (ReplayFast.packedGroup 6 0x59c02c803b0c2e00b408a8015032229fc5688121026a22cc38b860b1ba104d64ca89cb101e0b3c1e881c28243288c2f48f0482071e3400140d582ce000c02c802d1452058c09a89d70c9e0352001c0030f3d012e01681030805000e02c816d029e048400181630d9e1b9437387a3009605b4509412182da06340da86e7038a01640a78efd1426289431185f30a7604820c6c16d036600540ee84c702ce058c36786e71426016400187a3029e012a0b1c02d022a058a0b6c18d036600ec016816d0d3e06d43678a5b039637420dac02d14b906360d986cb00b200b400a805303ae01f40ec81cf031a196c05f8427088639f406d8db5142633dc2aa41b3805a067c52e4135826a00ea090c80f0241067e36f8a4e820700f40ec809a80b31e7c3c580588137380c52e4059822a0054016803b0206026c02c81630dca1b3c3d1827d142614f4555804a8183222406041038f3e034e0698167005a244c29e81030d4e04540b186df0dca1b9c467819380961e8a0b3c02d013504de43b86cb020600a412d80b707cd034e01d802d002a03940c88dd10b7a02dc0da8181037e198c3cf81030366067c0c9870b0d8503460298106813b16cc2db8181013e01c2027c6cb013a040a025c1150aa6059c02f880110f220642ff80d280770344016c03b025e00b201dc02d0f9e00b43c2802d001a00ec43b8a5b144a234c0278a42808304dc0254009808200220f1c91d001107866e9800883bf28d400441dd934600220edcaf1001107661dd8008820f041c00441d78e0a00220eac5fb001107462c78008839f1e6400441cd8e8e00220e5c6fd001106fe0df800883930c2400441c78ed60022040c0810011036e06d800881af04dc06b41c1845200220dec201001106de1198008801f003c00441b5952a00220d9c575001106c61298008835f1a6c004419f961200220cdce770011063654c800883033a0c004417391c200220b2c137075505866cb800882b336cc004414995e60022073c0e700110396072800882670c140044129826e077a086c13703b503fe185800881e30c1c00440d3826e034a05bc3ad001102ae1d78008813f07cc004408b83d6002203ec1f1001101961a6800880a70d54004403b8f0e00b601680bb007601f4029403b81ea00ec01a805380ee00b601d874f022a00b447380f500a6001450e806514c5014e07a802d0076298c01ac67f011500b601d874f022a00b401a80f50f1a01943c5805280cb29240044035805a005401d874f01ea00d409486a100b3002407285771ba2113416f4035801203d4016803b0e9e0454449878f02e500b6004803b005a19fc6e28050805b00ec01680350d42002400a85ab13450136512804d0a760252026ca251426296c29d8adb064500d60168a4308022892016c015005a00ec026878f14fe03d425f8beb15be1ecc38b80591426267446989ff08560b2c4e98a5b166e0e6c42888010ffa0f8c49580350852154202cc3f5005101360b08008805b00ec3a7811502da013401681808093002437883970dfa1812016c04d00760054024816d0e9e04540168053829e0014018402d80760054024804d02da18e43a7878b142604dc08a801506ca14f4555879f0f4609f4444842b17d62b7c428895d0d52134c2668557030a02ac016404d81ea00ec348808a809300241e489a2807700ec02480a9009a02ec0ca813b026e0634053819501e62cdc06580fd022a01dc3c580af1b1205245b482bb08622ac2024c009007602a402680bb01fe0054072804900a601642c084bf00ca04ec56b87b3015e1c5c2bb8dd10b7a109c74181c907ea04ac324406580120d3c09980f1021a08e40574059807602ec063819502762b7402c4049807602ec00a80b7009204d409d8ad700b3065c0574049802a02dc01d819b017500ee026874f022a005407a804904e2016403288e70076287461680050b5e298c46a872b14e9019602c80f50e9e045400a819f0f461e7c27d83890d9604a439585cb07020f0c56b878b02b2282a02cc00901ea005407280091ba213ec1d68a95044d012607a804d0e9e04540d281af00b2060423b874f00ca37bc3cf807911a61a9c5278a7f0f46045444483a5013e1fe45f5899d12a6012468887b280b306bc0d280f5001200546e885c10b7a13ec1d6825b06fe0b5c02c838502ca14fc0aa84c0835f069407a874f0f1a04d43c7811502e5069600480f5002a13ec03d85ab0052365c59f40658f3e13ec3658064833f00543d184fb0712015e03d8056833b264c33a8a1080af015c1c24199939e0f4455d418b89f6005400e80de82ff062c4ca40b7801203942c285610b6e16cc21f80711d06079c0358574809b00240bf81990152067449380cb0a7a013454f80b6809b06740cc804c8337066c063419d8332031c05d817f0337065409d8ac8833300240bf874f022a03d449381810012249c3a78115033204a40ac8009124e27241e88ad70189066600489270e9e04543c7878d02e506064738005143904a608a88d3025105fe004817f0152060449380cb009a02dc03b878b025a2a7a026c04d00ed060609b80bb022a031c4998195031e04ec07987b515ba1ecc56f810f063206041bc80ca832f1e2c03b41958f1a01da0bfc0f5002a13ec004869b00510076004807b0039037e00a807b172e0e1415a83810786))) (q (q (ReplayFast.packedGroup 6 0x20240a5406f800606841e7808900de1022028c5630e9e007400180510f1e017c4548a5b0e722fac4e980730e721e7c0d586dd096501ce3d38369011201be1c480bf03bd014600e86390a7a1e8c3cf8aab04fa10ac68784d300a22572032c003002a1e3c021805b8f460e243b481de804f284c02d86a114c60c3c00a801d00a6016c013800300ca081c4bf899d14b628944ff8739108e011403787230be21ec2037c003115201fc4018809108a206c102842b01ae1b6c20287a080cb017c52d8a431c5a27c439c839b126606ac5ec827716f9017e001897e80b7009c00e8003002a1e3c509805306c201746e8805b14c50176037809f02b1016e00a801d00a6000c4548a4312fe2fac4ce8a5b03560b2c39c84b280a701f434981490bd623a40738180804f009c353874f002a00ec021c05701e9009e509801d0de2076c00180150f1e0d8410981b101ea15cc0e48111013e374200ec01d0f0a009a020c53d05a5007600e80a9002a0d9405d805b01ee1ce402080c9024e0504082814505ba2d9c051805c8083007405480530196016c07b8b3d01fa1d3c02080a70086017c03287fc80bf017c00e80bb00b603dc39c894d10121ec43d985f102ae04ea032c003003a009c02980cb019e0d243c580af00b2362202fc01d004e02ec42380ac8083009c00e80bb00a6032c00180cf00b603dc39c80a9167a04ac1a480fd002a0d9410c805915be1ed408e80411012213c3fe81a70215010607e81a103120ed4020405b803a014c0658003019e02ec05480fd00be032440780650c2e01cc444853d1bee0efc404805b08ee0b4c1524073803a01dc0328069802a02ec02c87b30e2e00a405b825b11ee169c1c24065803a02ec00180cf00be03241a480c7027e01dc02c87b308161d5c310405f803a017c00a805700ee1a9c3a780bb02fa02b202bc029016e015a02fc74f002a1a9c00e80530196000c06783490176031c09f8087126601ec03b805f07860e040b080ab065a038202fc7b315fe254a02ec1bb0d75016e00e8053019614f4098855080a7009c3c2801d00a6009c05d805d00b602ba02ec78b004d01663c6813a80a70074013878b10ee1e3425f813c804f01dc00ec01d0f0a009c07c405180d21ff2013c02709f5013e4ea8a4515f6289a013c74f003a1a9c0278051004e28740be80c480a3007400a872b07ea0142027c015003a1cac1fa8003009e1e341b0805300060d8400a86c112be07540fb8081096a056202ac72b128d013e015801d0f161a9c3a7800304321e3401f80d90242013c0ba817d1152272c4fc8d5907a20154215805d107e1ddc17582ed1696043403a404f8162021455d888908ee36841e9865080570054015804e803b00743cf402f8f1205ca00eca4f003a1b7c52e401d8096003403c801d00061e2440b8361005d012e27d80f90d4e012c02c80271425016653181090315012e3a780150d4e0074025803b009d014e37a81b6809f16cc03d8161070a0e043318173063a04ca025c78f003a00543cf87a30d960e2468082d70cc605ca016c003004a28842f48a4c803b13ec00e88770d4e00b4013c53d002a0d943d18551074a0e8c0138d930f3e134c02f87f310f220bc0c28413011d00b60168a12803b13ec016804f003a289450986230a76234c3cf87a30782083c13e8adb022e018c5658a5c803b013c35380150e9e00ec00e804b0212298a027c6a7005a000c00a8365009e25fc50988d30f1e014c29e8d930f461e7c68782d301860e8c1e084d300be1fcc5f581d310f220bc56f800680a71e3c027879f13a6000c4bf8015078204dc1e88a430f6606ac3a98a5c809f1a9c016874f009e014c4698a130a7a1e8c3cf827d000a364c687842b0186134c4ae80cd1aea0bac4e94053809e00b40328a131b261e8c05f838901e1013e00a801d0f1e012e06f8a62805f038c527402d8f3e067c03c802d001a2972016ca5d005a01e4353802f007728940be8a62805f01e400a81af005a1e3c4e98a63041a3744521402d80f22974015c015035e16cc0bb4003805a000c064802b023e012c33c80d1014d00ae001803b01e600bc0158003009e029c029810700ed013e001802d01920b3c01d818f022a21dc03b878b015e04ec05d8adf00e500ae001803b031e00b40648115009e029c167805902462c6c277802b015e04bc039c0f3017604ec407884715f6363c440840a8057000c01680c9059e063c08a856300561e1c07980bb0276203c10681c2805703cc43b80bb0276203c57c840b0056186440940598006013c053802d0076063c05480c90dc21b8c02c812f02750166001802d01920b3c07e801506ca32146c78164809f000c01d80f3009e00be02c80af0c9e00bc03b404f843200b4001803b031e02a407980c9022a005443b80bb0276203c57c80a50f662b7c03b8717009e0164057810f108e2bec0c8884d1006032c41e8843106e36240a181ad1aee23b420540598006065a027c6cb009e29e44af85cb1a2a036c05e403b832a000e3cf800300b200ec00a80d500e6040c06980e515ee1e140b380590006040c2a186e70dca1b3c0c98a1c81cb03946e8806f013e0602081c785145d01ce06a86e702ce053c0818af70bd21ec4390842b00e5040e08180d50dbe1b2c0b3800300b200ec30b81151446272c0de83330269053e08180d50dbe) (ReplayFast.packedGroup 6 0x3607c800d00162c7c0de400d80161e1427d81a50016003401f878d0f161a9c3a7800302fa0364018897717560014009400d801a003c27d800b0f160062007c00d09f6000c005878d007e1e2c0ba8abb001e0f445d5896e80371e3400540198e9e002c00386a70f1a00fc0be81210ce627e2009c1991499003e005878d007e05d40cc400d805613ea005c077002a004c0038003001e026c00687890076003c00380030026026c3c4800b0cd6005c012400f802621dc005807d0032003c509853d0f460e2400d400f800e00f4005800f02d100660098877003214f400580030f12009a00dcaa501fd006600a800b00a6284a009c0770016001c00c80130136284c03e801b0a7a00743d1879f071239ec0f08eee803b001c335801518462a940c0401b8032004c0058007013601f4509803d0006005400d801d0b5616bc0b08181004202fc49484270ab1007600580070cd6072c014401b8fc2004e00c800b0c72001c3a7801d029a284c00d853d0022298c2a987a300460e940094011800e19ac001801503961bc41e48101072e195c16d816100e2022c00f8147039a00441c083e906c1006e00e8019005a00540038a13029a002c3d1879f07121b2c080801b000e19ac0018015017e03ac2ac80ef19b500b60218014804f154c05f8025972e077a00ec019001601f4003866b14261e8c1c480ff11fa196200dc1d101fe01ac04f822a8033002c003800f003200f40b4809a8033003c00580070cd6000c00a80530a7205342d28207148622a400b809d0cce2de40ae401781ce23a40e0400f8016001c3358003002a071c05580e703be054c04d8c670299002e003840300ee011c0258076800b000c4548007002a1a9c02b80051a1e1e8c3cf804109a6190413e895c800f001c3c280770016001c43b801d0006003c5cb81df017e364c509400f8f12001a005c00b002a001c0128789000601140168877003a009c0ef802f01ce01f40b4800f07de0fb416081250032006c00b8471070e0e14038844d0a5a078c466868a8033039c088808102aa3512007c025008a00540038789005a0074001800b004e00bc02f887701b210ac454807d03be039c1bf838118b604e45128543056213f452e86a90bce24bc3f588f9052e003c15f8071089a078c365860314b5003e60081108017001c01287890006011401680d910ee025c454842b125e346400787f3105e002c2728018808b005400e8053172e00be00a801d000e1e24001836100ba21dc0ef817301ce022c01780ef016a02e2017c87706fe0e0413280b9011a0552016c787000d0096003801d0006005401280270f12077c0738151038e2acc038809f04b6017414a8235005d009e0a88160804b046c0034019800e21dc0018b790049003e00388770006036468c842b125e22a43f9882f00161ff400e89cb144201bc0d5851d0cf5002e001801506ca25dc041897a800f001c05d800b001e0064064813b1b6203dc3c5813d00ce01a200cc007001e002c05d80a1003a001c005800f0cfe05ec3c580290279003e3c6800b80ee001e00380f9003a0c94001815f0a71001e003800f001600b40368a6a8017002c00780070006007400c88a90c721d3c2158013143a1e7c68786cb1475004e06e80271429002e00780070006007400c88a90c7201840058013085600b44c489a714e2282416783451a3224bc02282250372200441e8128805b10ac00188a900ca0374532400b8f1a002a007c0070006007400c88a90f1600b44c48a6b145e01d450e8495085601e45388e7b17ee180c2c1838900e606840d18741081602fc16781df001e269a03cc02d00ea287400c801d0f1628bc33f8b0480eb00b40038a6b003a00643c6800b00db2e74538403394ca28544ea8efb126e0cd4533402d8032001c00e802d01f200743c5800311521d3c33f878d0066185c0248739009a211c036842b0c4a01ca036c00312ea272454d8bed06962bf45608779009f1c5c0fc8894809b000c4bb89cb00de0f443d340498006260451389d51df603ec03787b315820a9c4a94033800622a402787390066288473385f30be210ac03940338e72000c00e88a9002a24cc4f8839b11f200cc01dcb97001100ce33f807d037a2314365815b12b21e82016c78d01f2002e00180150cfe014c5b8817b06c2058403880e701e1001e001801d003222a431c801506ca1a9c3c5800b131228bc0198543085600b450e87a30f3e364c68783a30d96083c06184270ffa25740e9827b105221c40498006805b1e2c5178003131200543c6803b13ba0d846d7805d1ba200b2019c01d00321e2c0058a2f000626244548015008601343c687e114e212544ee8b6f125e01bc30b842b1a3203ec3fe84f702e1002e00e80190f161a9c00a805100da019400584410cfe076c395878d00663154024841f0cd1019600188a908560192036c01d0032000c00a878d00760d8402e817880cb24bc06040518f16000c00a8043009a1e34028836100ba00a400188a918ee203c4978099126612cc0d4806c80a301f40de819b1565013600a80030f1a00ec1b0805d009a02ac07381de809b16cc038403b830e1b2c0de40278f461e7c0488d0e803303e400c802700a2298c074854d009900660288a630d421a9c028874f007600743788015072e0062028c027003a01940288a6280e7)) (q (ReplayFast.packedGroup 4 0x42f48450800300440008035000d000600087cf0006002c4368013001e0c9a000c005000600040044013800600140c18877000e002c23680130e56015c1ba8015048a13743614015800a000c1ba839101660dc2009c4fb000900460b78006801f00343278796801b1e2c003400b8f1a001a004c45f0f3d001e0018a5e800b03b4001c00f000a02ec005805902320024002800b000e1e3407980590176000c067866b097e1e2c057812d01f61ecc0278ac08013002c002878d0f1604f2002c0070cd6004c008800910ee0012004c0390f3d0016001800d0a72002c00980051152004400b8007002a1e2c00c862b0c4a014429d8095003600cc0048851071233ba00cc005001a001c4838ae88023001400b800d006e001a002c00b0f0a004400c80030036004c02d8011000e0034089800300360cdc00c800b00261d3c07a80050c2e22a400b80150f1600241c4804908561e8439c86dd00c6013200cc017001a05ac00340118022004c1e4801502c2006c00b800d00060022008c013001a004200bc013001a002c003866b00060054030847516e2005c0b080f100360d82009c00d000e0df402384fb001a001c241836f06fa002c001878b0026067429c800502fe19d4712896280270034003837d0016005402a80f4801b0034007c7850015) (ReplayFast.packedGroup 0 0x70f0a03e400887cf0006001c193800d0f2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h51 h58 h59 h61 h110 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z4108,Z909,Z909⟩,(R u32 Z1590 32),Z2412⟩,⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u164 164),Z2675⟩,⟨⟨Z493,Z3955,Z493,Z493⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),Z2788⟩,⟨⟨(R u7 Z695 7),Z4027,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2262,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3424,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u148 148),Z4124,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1673 65),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),Z1851,Z2695⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3971,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u123 Z1367 123),Z2023,Z2815⟩,⟨⟨(R u32 Z745 32),Z4044,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4140,Z1002,Z1002⟩,Z1722,Z2553⟩,⟨⟨Z424,Z3918,Z424,Z424⟩,Z1163,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3992,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R u57 Z2074 57),Z2845⟩,⟨⟨(R u1 Z808 1),Z4061,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u96 96),(R u110 Z2368 110),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3633,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,(R Z4156 u51 51),Z1048,Z1048⟩,(R Z1771 u51 51),(R u123 Z2628 123)⟩,⟨⟨Z457,Z3934,Z457,Z457⟩,(R u57 Z1220 57),(R u110 (R u70 Z1949 70) 110),Z2765⟩,⟨⟨(R u6 Z641 6),Z4009,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1426 u96 96),(R (R Z2167 u105 105) u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z872,Z4079,Z872,Z872⟩,Z1552,Z2389,(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4112,Z926,Z926⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2420⟩,⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),Z1830,Z2680⟩,⟨⟨Z503,Z3959,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2000 71),Z2793⟩,⟨⟨(R u7 Z704 7),Z4031,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2267,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4128,Z978,Z978⟩,Z1695,(R u128 (R u110 Z2475 110) 128)⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1869,Z2701⟩,⟨⟨Z567,Z3976,Z567,Z567⟩,Z1377,Z2034,(R Z2832 u51 51)⟩,⟨⟨(R u32 Z755 32),Z4048,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1500,(R (R Z2328 u105 105) u125 125),(R u128 (R u110 Z3198 110) 128)⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z1013,Z4144,Z1013,Z1013⟩,Z1731,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z431,Z3922,Z431,Z431⟩,(R u32 Z1172 32),(R u6 Z1909 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z616,Z3997,Z616,Z616⟩,(R u32 Z1394 32),(R u57 Z2081 57),Z2854⟩,⟨⟨Z845,Z4066,Z845,Z845⟩,(R u32 Z1537 32),(R u110 Z2374 110),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3642,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,(R Z2643 u113 113)⟩,⟨⟨Z468,Z3938,Z468,Z468⟩,(R u57 Z1229 57),(R u7 Z1962 7),Z2770⟩,⟨⟨(R u70 Z664 70),Z4014,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z2900 128)⟩,⟨⟨Z878,Z4083,Z878,Z878⟩,Z1572,Z2394,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4116,Z947,Z947⟩,(R u1 Z1644 1),Z2429⟩,⟨⟨(R u71 Z313 71),Z3818,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1839,Z2685⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,Z1334,Z2005,Z2803⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2274,(R u123 Z3050 123)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z988,Z4132,Z988,Z988⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z382 1),Z3907,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),Z1881,Z2719⟩,⟨⟨Z576,Z3981,Z576,Z576⟩,(R u32 Z1381 32),Z2045,Z2836⟩,⟨⟨Z778,Z4053,Z778,Z778⟩,Z1514,(R u110 Z2359 110),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3546,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1742,Z2583⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,Z1186,(R u6 Z1921 6),Z2756⟩,⟨⟨Z625,Z4001,Z625,Z625⟩,Z1405,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2860⟩,⟨⟨Z854,Z4070,Z854,Z854⟩,(R u32 Z1541 32),(R u110 Z2381 110),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z4164,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1796,Z2660⟩,⟨⟨Z474,Z3945,Z474,Z474⟩,(R u57 Z1235 57),(R u7 Z1971 7),Z2780⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4018,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R (R Z1450 u61 61) u157 157),(R Z2218 u105 105),(R u128 Z2905 128)⟩,⟨⟨Z886,Z4087,Z886,Z886⟩,Z1578,Z2399,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z4120,Z951,Z951⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3825,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1113 7),Z1847,Z2689⟩,⟨⟨Z529,(R Z3967 u51 51),Z529,Z529⟩,(R (R Z1347 u59 59) u155 155),Z2016,Z2808⟩,⟨⟨(R u71 Z730 71),Z4040,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R (R Z2298 u46 46) u173 173),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4136,Z998,Z998⟩,Z1710,Z2541⟩,⟨⟨(R u65 Z399 65),Z3911,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),Z1889,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z580,Z3985,Z580,Z580⟩,(R u32 Z1386 32),Z2063,Z2840⟩,⟨⟨(R u1 Z795 1),(R Z4057 u51 51),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u110 Z2363 110),(R u128 (R u123 Z3242 123) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3602,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4152,Z1037,Z1037⟩,Z1748,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z448,Z3930,Z448,Z448⟩,Z1202,(R u110 (R u70 Z1940 70) 110),Z2760⟩,⟨⟨(R Z631 u69 69),Z4005,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2875⟩,⟨⟨Z863,Z4074,Z863,Z863⟩,Z1546,Z2385,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3670,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1074 6),Z1800,Z2665⟩,⟨⟨Z481,Z3949,Z481,Z481⟩,Z1277,(R u7 Z1977 7),Z2784⟩,⟨⟨Z686,Z4023,Z686,Z686⟩,Z1456,Z2254,(R u57 Z2928 57)⟩,⟨⟨Z898,Z4103,Z898,Z898⟩,(R Z1583 u96 96),Z2408,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z921 u51 51),Z4109,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u32 Z1595 32),Z2416⟩,⟨⟨(R u71 Z302 71),Z3750,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1089 70),Z1826,Z2676⟩,⟨⟨Z495,Z3956,Z495,Z495⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1993 71),Z2790⟩,⟨⟨(R u7 Z697 7),Z4028,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2263,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u148 148),Z4125,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u65 Z1679 65),(R u128 (R u110 Z2464 110) 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),Z1852,Z2697⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3972,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1369 u89 89),Z2025,Z2820⟩,⟨⟨Z746,Z4045,Z746,Z746⟩,(R u32 Z1496 32),(R u110 Z2304 110),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z1003,(R Z4141 u51 51),Z1003,Z1003⟩,Z1725,Z2560⟩,⟨⟨Z425,Z3919,Z425,Z425⟩,(R u32 Z1165 32),(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3993,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R u57 Z2076 57),Z2846⟩,⟨⟨(R u65 Z824 65),Z4062,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u110 Z2369 110),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3635,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),(R Z4157 u51 51),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,(R u123 Z2629 123)⟩,⟨⟨Z459,Z3935,Z459,Z459⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2766⟩,⟨⟨(R u6 Z644 6),Z4010,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1427 u96 96),Z2170,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z873,Z4080,Z873,Z873⟩,Z1553,Z2390,(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4113,Z928,Z928⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2421⟩,⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),Z1834,Z2681⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2002 71),Z2794⟩,⟨⟨(R u7 Z706 7),Z4032,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2270,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4129,Z981,Z981⟩,Z1696,(R u128 (R u110 Z2477 110) 128)⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R Z1874 u5 5),Z2706⟩,⟨⟨Z569,Z3977,Z569,Z569⟩,Z1378,Z2035,Z2833⟩,⟨⟨(R u32 Z758 32),Z4049,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1506,(R u110 Z2356 110),(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨⟨Z164,Z3522,Z164,Z164⟩,⟨Z1019,Z4145,Z1019,Z1019⟩,Z1733,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z433,Z3923,Z433,Z433⟩,(R u32 Z1174 32),(R u6 Z1912 6),Z2753⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,Z1395,(R u57 Z2083 57),Z2857⟩,⟨⟨Z847,Z4067,Z847,Z847⟩,(R u32 Z1538 32),(R u110 Z2377 110),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,Z1780,Z2647⟩,⟨⟨Z469,Z3940,Z469,Z469⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z2771⟩,⟨⟨(R u70 Z667 70),Z4015,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z2902 128)⟩,⟨⟨Z880,(R Z4084 u51 51),Z880,Z880⟩,Z1573,Z2395,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z4117 u51 51),Z948,Z948⟩,(R u1 Z1647 1),Z2431⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3820,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1103 70),Z1841,Z2686⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,(R (R Z1344 u59 59) u155 155),Z2011,Z2804⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2275,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4133,Z992,Z992⟩,Z1704,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z383 1),Z3908,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z1883,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z577,Z3982,Z577,Z577⟩,(R u32 Z1382 32),Z2054,Z2837⟩,⟨⟨(R Z789 u96 96),Z4054,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1516,(R u110 Z2360 110),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3547,Z190,Z190⟩,⟨Z1032,Z4149,Z1032,Z1032⟩,Z1744,Z2586⟩,⟨⟨Z442,(R Z3927 u51 51),Z442,Z442⟩,Z1190,(R u6 Z1924 6),Z2757⟩,⟨⟨(R Z627 u69 69),Z4002,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2862⟩,⟨⟨Z856,(R Z4071 u51 51),Z856,Z856⟩,(R u32 Z1543 32),Z2382,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3663,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,Z2661⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,Z1237,(R u7 Z1973 7),Z2781⟩,⟨⟨(R u70 Z676 70),Z4020,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1451 u61 61) u157 157),Z2250,Z2908⟩,⟨⟨Z889,Z4088,Z889,Z889⟩,Z1579,Z2401,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4121,Z952,Z952⟩,(R u1 Z1656 1),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),Z1848,Z2690⟩,⟨⟨Z532,(R Z3968 u51 51),Z532,Z532⟩,(R (R Z1348 u59 59) u155 155),Z2017,Z2809⟩,⟨⟨(R u71 Z732 71),Z4041,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R (R (R Z2299 u46 46) u61 61) u173 173),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4137,Z999,Z999⟩,Z1715,Z2547⟩,⟨⟨(R u65 Z405 65),Z3912,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),Z1890,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z590,Z3986,Z590,Z590⟩,(R u32 Z1387 32),(R u57 Z2067 57),Z2841⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),(R u110 Z2365 110),(R u128 (R u123 Z3243 123) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3611,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,(R Z4153 u51 51),Z1039,Z1039⟩,Z1751,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z450,Z3931,Z450,Z450⟩,(R Z1210 u96 96),(R u70 Z1941 70),Z2761⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,Z1421,(R u110 Z2154 110),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z866,Z4075,Z866,Z866⟩,Z1547,Z2386,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3689,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1812,Z2666⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,Z1286,(R u7 Z1978 7),Z2785⟩,⟨⟨(R u7 Z688 7),Z4024,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,Z2256,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z899,Z4105,Z899,Z899⟩,(R Z1584 u96 96),Z2409,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z924 u51 51),Z4110,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u32 Z1601 32),Z2418⟩,⟨⟨(R u71 Z303 71),Z3752,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1091 70),Z1828,Z2677⟩,⟨⟨Z496,Z3957,Z496,Z496⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1997 71),Z2791⟩,⟨⟨(R u7 Z701 7),Z4029,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2264,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u148 148),(R Z4126 u51 51),(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1687 u105 105) u113 113),(R u128 Z2471 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3900,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),Z1860,Z2698⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3973,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1375,Z2028,Z2821⟩,⟨⟨(R u32 Z749 32),Z4046,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1497 32),(R u110 Z2306 110),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z1004,Z4142,Z1004,Z1004⟩,Z1727,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z427,Z3920,Z427,Z427⟩,(R u32 Z1168 32),(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R u32 Z1392 32),(R u57 Z2078 57),Z2847⟩,⟨⟨(R u65 Z830 65),Z4063,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1535 32),(R u110 Z2371 110),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3639,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4158,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,(R u123 Z2638 123)⟩,⟨⟨Z463,Z3936,Z463,Z463⟩,(R u57 Z1225 57),(R u110 (R u70 Z1951 70) 110),Z2767⟩,⟨⟨(R u6 Z647 6),Z4012,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2188,(R u128 Z2890 128)⟩,⟨⟨Z875,Z4081,Z875,Z875⟩,Z1560,Z2392,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z4114,Z933,Z933⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2422⟩,⟨⟨(R u71 Z311 71),Z3773,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1837,Z2683⟩,⟨⟨Z510,Z3961,Z510,Z510⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2796⟩,⟨⟨(R u71 Z714 71),Z4033,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2272,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,Z4130,Z982,Z982⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z376 1),Z3905,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R Z1875 u5 5),Z2712⟩,⟨⟨Z574,Z3978,Z574,Z574⟩,Z1379,Z2039,Z2834⟩,⟨⟨Z761,Z4051,Z761,Z761⟩,Z1512,(R u110 Z2357 110),Z3211⟩⟩,⟨⟨⟨Z187,Z3524,Z187,Z187⟩,⟨Z1022,Z4146,Z1022,Z1022⟩,Z1736,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z434,Z3924,Z434,Z434⟩,(R u32 Z1178 32),(R u6 Z1915 6),Z2754⟩,⟨⟨Z619,Z3999,Z619,Z619⟩,Z1403,Z2117,Z2858⟩,⟨⟨Z849,Z4068,Z849,Z849⟩,(R u32 Z1539 32),(R u110 Z2379 110),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3645,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2658⟩,⟨⟨Z472,Z3941,Z472,Z472⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2776⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4016,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1440,(R u123 Z2204 123),(R u128 Z2903 128)⟩,⟨⟨Z882,Z4085,Z882,Z882⟩,Z1575,Z2396,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z4118,Z949,Z949⟩,(R u1 Z1649 1),Z2433⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,Z1105,Z1843,Z2687⟩,⟨⟨Z527,Z3965,Z527,Z527⟩,(R (R Z1345 u59 59) u155 155),Z2013,Z2805⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2276,(R u128 (R u123 Z3083 123) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,(R Z4134 u51 51),Z995,Z995⟩,Z1705,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z385 1),Z3909,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),Z1884,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z578,Z3983,Z578,Z578⟩,Z1384,Z2059,Z2838⟩,⟨⟨(R Z791 u96 96),Z4055,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1517,(R u110 Z2361 110),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4150,Z1034,Z1034⟩,Z1745,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z443,(R Z3928 u51 51),Z443,Z443⟩,Z1193,(R u70 Z1935 70),Z2758⟩,⟨⟨(R Z628 u69 69),(R Z4003 u51 51),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2866⟩,⟨⟨Z858,Z4072,Z858,Z858⟩,(R u32 Z1544 32),Z2383,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3665,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2662⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,Z1269,(R u7 Z1974 7),Z2782⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4021,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R Z1453 u61 61) u157 157),Z2251,(R u57 Z2926 57)⟩,⟨⟨Z892,Z4089,Z892,Z892⟩,(R Z1581 u96 96),Z2404,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3420,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4122,Z957,Z957⟩,(R u1 Z1659 1),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),Z1849,Z2692⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,(R u123 Z1355 123),Z2019,Z2810⟩,⟨⟨Z735,(R Z4042 u51 51),Z735,Z735⟩,(R u32 Z1492 32),(R (R (R Z2300 u46 46) u61 61) u173 173),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4138,Z1000,Z1000⟩,Z1716,Z2548⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3916,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),Z1892,Z2729⟩,⟨⟨Z596,Z3987,Z596,Z596⟩,(R u32 Z1388 32),(R u57 Z2070 57),Z2843⟩,⟨⟨(R u1 Z804 1),Z4059,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u96 96),(R u110 Z2366 110),(R u128 (R u123 Z3244 123) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3613,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,(R Z4154 u51 51),Z1041,Z1041⟩,Z1757,(R Z2593 u122 122)⟩,⟨⟨Z451,Z3932,Z451,Z451⟩,(R Z1213 u96 96),(R u70 Z1944 70),Z2762⟩,⟨⟨(R u6 Z635 6),Z4007,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1423 u96 96),(R u110 Z2156 110),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z868,Z4076,Z868,Z868⟩,Z1549,Z2387,(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3690,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),(R (R Z1820 u44 44) u164 164),Z2667⟩,⟨⟨Z487,Z3951,Z487,Z487⟩,(R (R Z1291 u58 58) u154 154),(R Z1979 u167 167),Z2786⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2258,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z900,Z4106,Z900,Z900⟩,(R Z1585 u96 96),Z2410,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4111,Z925,Z925⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2419⟩,⟨⟨(R u71 Z308 71),Z3754,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1093 70),Z1829,Z2679⟩,⟨⟨Z501,Z3958,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1999 71),Z2792⟩,⟨⟨(R u7 Z703 7),Z4030,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),Z2266,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3430,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u148 148),Z4127,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1693,(R u128 (R u110 Z2473 110) 128)⟩,⟨⟨Z368,Z3901,Z368,Z368⟩,(R u7 Z1129 7),Z1866,Z2700⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R u32 Z1376 32),Z2033,(R Z2829 u51 51)⟩,⟨⟨(R u32 Z751 32),Z4047,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,(R u110 Z2311 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3517,Z162,Z162⟩,⟨Z1008,Z4143,Z1008,Z1008⟩,Z1730,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z428,Z3921,Z428,Z428⟩,Z1170,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,(R u32 Z1393 32),(R u57 Z2080 57),Z2853⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4065,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1536 32),(R u110 Z2372 110),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3641,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4159,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,(R u123 Z2640 123)⟩,⟨⟨Z466,Z3937,Z466,Z466⟩,(R u57 Z1226 57),Z1958,Z2768⟩,⟨⟨(R u6 Z650 6),Z4013,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z2896 128)⟩,⟨⟨Z876,Z4082,Z876,Z876⟩,Z1571,Z2393,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4115,Z945,Z945⟩,Z1640,Z2424⟩,⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1838,Z2684⟩,⟨⟨Z524,Z3962,Z524,Z524⟩,Z1322,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u71 Z717 71),Z4034,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2273,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z983,Z4131,Z983,Z983⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3906,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),Z1879,Z2713⟩,⟨⟨Z575,Z3980,Z575,Z575⟩,(R u32 Z1380 32),Z2043,Z2835⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,Z1513,(R u110 Z2358 110),Z3231⟩⟩,⟨⟨⟨Z188,Z3545,Z188,Z188⟩,⟨(R Z1025 u5 5),(R Z4147 u51 51),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2579⟩,⟨⟨Z437,Z3925,Z437,Z437⟩,(R u32 Z1181 32),(R u6 Z1918 6),Z2755⟩,⟨⟨Z622,Z4000,Z622,Z622⟩,Z1404,Z2126,Z2859⟩,⟨⟨Z850,Z4069,Z850,Z850⟩,(R u32 Z1540 32),(R u110 Z2380 110),(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1794,Z2659⟩,⟨⟨Z473,Z3944,Z473,Z473⟩,(R u57 Z1234 57),(R u7 Z1968 7),Z2777⟩,⟨⟨(R u70 Z670 70),Z4017,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1449 u157 157),(R u123 Z2216 123),Z2904⟩,⟨⟨Z884,Z4086,Z884,Z884⟩,Z1576,Z2398,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z4119,Z950,Z950⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3824,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1110,Z1846,Z2688⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,(R (R Z1346 u59 59) u155 155),Z2014,Z2806⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R (R (R Z2297 u46 46) u61 61) u173 173),(R u128 (R u123 Z3085 123) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,Z4135,Z997,Z997⟩,Z1707,(R Z2511 u51 51)⟩,⟨⟨(R u65 Z396 65),Z3910,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z1886,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z579,Z3984,Z579,Z579⟩,Z1385,Z2061,Z2839⟩,⟨⟨Z792,Z4056,Z792,Z792⟩,Z1525,(R u110 Z2362 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3559,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,Z1746,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,Z1196,(R u70 Z1938 70),Z2759⟩,⟨⟨(R Z630 u69 69),(R Z4004 u51 51),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1416,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2869⟩,⟨⟨Z860,Z4073,Z860,Z860⟩,Z1545,Z2384,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3668,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4167,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2664⟩,⟨⟨Z480,Z3948,Z480,Z480⟩,Z1275,(R u7 Z1976 7),Z2783⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4022,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R Z1454 u61 61) u157 157),Z2253,(R u57 Z2927 57)⟩,⟨⟨Z894,Z4102,Z894,Z894⟩,(R Z1582 u96 96),Z2406,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3422,Z35,Z35⟩,⟨Z958,Z4123,Z958,Z958⟩,(R u65 Z1670 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3868,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),Z1850,Z2694⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3970,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u123 Z1357 123),Z2022,Z2814⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,(R u32 Z1493 32),(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4139,Z1001,Z1001⟩,Z1721,Z2551⟩,⟨⟨Z421,Z3917,Z421,Z421⟩,Z1158,Z1895,Z2736⟩,⟨⟨Z599,Z3988,Z599,Z599⟩,Z1389,(R u57 Z2072 57),Z2844⟩,⟨⟨(R u1 Z806 1),Z4060,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u96 96),(R u110 Z2367 110),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3632,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,(R Z4155 u51 51),Z1045,Z1045⟩,(R Z1769 u51 51),(R u123 Z2625 123)⟩,⟨⟨Z453,Z3933,Z453,Z453⟩,(R Z1214 u96 96),(R u110 (R u70 Z1946 70) 110),Z2764⟩,⟨⟨(R u6 Z638 6),Z4008,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1424 u96 96),(R u110 Z2161 110),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z870,Z4078,Z870,Z870⟩,Z1550,Z2388,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3691,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1079 u150 150),(R (R Z1824 u44 44) u164 164),Z2674⟩,⟨⟨Z490,Z3952,Z490,Z490⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),Z2787⟩,⟨⟨(R u7 Z694 7),(R Z4026 u51 51),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2260,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z903,(R Z4107 u51 51),Z903,Z903⟩,Z1586,Z2411,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
