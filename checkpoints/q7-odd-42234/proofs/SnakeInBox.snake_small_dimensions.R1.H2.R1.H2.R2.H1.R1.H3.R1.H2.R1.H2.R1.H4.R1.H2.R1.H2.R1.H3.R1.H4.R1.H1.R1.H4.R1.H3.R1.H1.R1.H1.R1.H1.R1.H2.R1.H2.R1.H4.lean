import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16107044888) (lf 286739) (lf 286739)) (lf 7449600047) (lf 12765561280206010400794) (lf 141304358887647)) (node (node (lf 1319057) (lf 983136) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 15504007363) (lf 3375413)) (node (lf 2214846487) (lf 17114325167) (lf 13355938164705535475754) (lf 3408241)) (node (lf 100616656707747) (lf 128656686538946) (lf 131407411994799) (lf 1089656))) (node (node (node (lf 303109) (lf 105565196386356) (lf 303109) (lf 303109)) (lf 62126769446957) (lf 53332555816989) (lf 3227907)) (node (node (lf 1220629) (lf 17046683768) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 8707908163813707907236) (lf 3178821)) (node (lf 53328528793625) (lf 4765294659) (lf 7584194667) (lf 3219847)) (node (lf 89464347826477860678582308) (lf 6375989319) (lf 141303419363565) (lf 14630838362))) (node (node (node (lf 9740061023700435124228) (lf 128655075131446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3557187603) (lf 69825498701903) (lf 3293453)) (node (lf 100615985488019) (lf 12819194011) (lf 1071984270166999238) (lf 3490135)) (node (lf 15235080355) (lf 56630687883331) (lf 131957302051044) (lf 1105925)) (node (lf 11745468587) (lf 12396716465226540220432) (lf 2007219) (lf 11274616849))) (node (node (node (lf 1302673) (lf 15435874390) (lf 1302673) (lf 1302673)) (lf 11363446580124630417428) (lf 12986944728738600452128) (lf 3277083)) (node (lf 10671579283) (lf 69823216672815) (lf 66528037642281) (lf 3424615)) (node (lf 125905692565667) (lf 1712325) (lf 69826438324271) (lf 12885991488)) (node (lf 1417387) (lf 1810581) (lf 17114816731) (lf 15704662122)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 122610379350171) (lf 1153061709118554302)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 31339772813353) (lf 8634112179769926238370) (lf 3359031)) (node (lf 6375596059) (lf 35738356228129) (lf 131407546245323) (lf 3359091)) (node (lf 127005875314855) (lf 6241787981) (lf 140203773452463) (lf 1105937))) (node (node (node (lf 1351813) (lf 125356405981236) (lf 1351813) (lf 1351813)) (lf 91882494649641645491191824) (lf 6510321693) (lf 3449251)) (node (lf 10537312403) (lf 66524816023577) (lf 1892455) (lf 3162439)) (node (lf 53330676293657) (lf 5570617411) (lf 7315742765) (lf 3441021)) (node (lf 97318121824421) (lf 14027448519) (lf 9445818464107210014896) (lf 15301927012))) (node (node (node (lf 9887797121271134814212) (lf 12885606464) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482931) (lf 69825364451407) (lf 3244303)) (node (lf 13745439023113) (lf 1581213) (lf 1071984270166769830) (lf 3195229)) (node (lf 29139809902627) (lf 13893165251) (lf 1957999) (lf 1187845)) (node (lf 11745452195) (lf 6107619411) (lf 1859763) (lf 12215001142))) (node (node (node (lf 1433735) (lf 17046683734) (lf 1433735) (lf 1433735)) (lf 12148056213) (lf 6913040483) (lf 3227941)) (node (lf 981871590655615122) (lf 11732696719070564040734) (lf 128108608659625) (lf 3391851)) (node (lf 6641602578041397330052) (lf 1044949476048404616) (lf 110621361578709332567638062) (lf 14630821978)) (node (lf 1417381) (lf 47834326425623) (lf 2056411) (lf 1187960)))) (node (node (node (node (lf 1597575) (lf 11275075624) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 9224371956933029675210) (lf 141304358904001)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 35737953558553) (lf 13134568226422340206660) (lf 3211583)) (node (lf 10671579287) (lf 11806208975238511067168) (lf 9224444023324234498250) (lf 3375481)) (node (lf 127005875364007) (lf 7315628109) (lf 62129856946281) (lf 11274616839))) (node (node (node (lf 188423) (lf 12080578612) (lf 188423) (lf 188423)) (lf 106114751766697) (lf 1826911) (lf 3383707)) (node (lf 1237015) (lf 106115288719529) (lf 13208364209916567371814) (lf 3195211)) (node (lf 1335331) (lf 1613893) (lf 7584194605) (lf 3359103)) (node (lf 8560118009301034123428) (lf 16040714443) (lf 9445818463007429755056) (lf 15704580202))) (node (node (node (lf 1417349) (lf 126456722931776) (lf 1417349) (lf 1417349)) (lf 12282388643) (lf 140202699612367) (lf 3195157)) (node (lf 10330428900450345582600) (lf 12953493661) (lf 66527500755045) (lf 3440993)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 62129856897103) (lf 1089560)) (node (lf 1053937981860438178) (lf 6107586579) (lf 16443547829) (lf 14630920282))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 11437260579666835947558) (lf 7181492323) (lf 3309863)) (node (lf 6241394717) (lf 106115691372719) (lf 16175145189) (lf 3195245)) (node (lf 56627600613411) (lf 58829979607107) (lf 132507192090799) (lf 15301910628)) (node (lf 3288719403) (lf 1540282755446259734) (lf 25502253148) (lf 12080021528)))) (node (node (node (node (lf 873787397950718084) (lf 131952670539816) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 9224362949183415074970) (lf 3162371)) (node (node (lf 14161207443) (lf 15704457322) (lf 14161207443) (lf 14161207443)) (lf 35737953542185) (lf 13134568226422339960868) (lf 3408193)) (node (lf 14966579351) (lf 17248559281) (lf 9224435015574619766954) (lf 3473785)) (node (lf 8486322024707295297670) (lf 6376005711) (lf 13577312605488510992464) (lf 12214919222))) (node (node (node (lf 1237127) (lf 119858981978166) (lf 1237127) (lf 1237127)) (lf 7084346957107568115856) (lf 53332690034719) (lf 3178765)) (node (lf 47832447000599) (lf 1564827) (lf 131407277777063) (lf 3342673)) (node (lf 87650737709102135901454371) (lf 15369543875) (lf 132507057873125) (lf 3473791)) (node (lf 8560118009301034107016) (lf 1712209) (lf 203416228479026) (lf 1106040))) (node (node (node (lf 385055) (lf 139650862661696) (lf 385055) (lf 385055)) (lf 1482805) (lf 53332690051153) (lf 3277079)) (node (lf 10671595675) (lf 35738356211743) (lf 66527500754985) (lf 3424613)) (node (lf 88253503491431971867082756) (lf 1712327) (lf 69826438324327) (lf 12080685108)) (node (lf 7315267629) (lf 14698569923) (lf 25233924152) (lf 15302008932))) (node (node (node (lf 270353) (lf 15301640288) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 15772459235) (lf 3326251)) (node (lf 1286293) (lf 140200686117023) (lf 1080992019110461608) (lf 3285391)) (node (lf 56628540203047) (lf 129206509461699) (lf 140203907735759) (lf 15704563818)) (node (lf 3154468903) (lf 51133398278219) (lf 210015244632158) (lf 786456))))) (node (node (node (node (node (lf 548883) (lf 983064) (lf 548883) (lf 548883)) (lf 11879702699) (lf 12765570287405265141786) (lf 141304358756543)) (node (node (lf 1450129) (lf 17046683744) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 15504007331) (lf 3391797)) (node (lf 4228128799) (lf 17114325151) (lf 13355938164705535279146) (lf 3441009)) (node (lf 127004935774371) (lf 5436448843) (lf 140203773485263) (lf 17046683653))) (node (node (node (lf 565253) (lf 12080300084) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 6241869901) (lf 3326211)) (node (lf 29138736029715) (lf 66524279119897) (lf 9003056068993060733092) (lf 3195205)) (node (lf 53330676293663) (lf 5033730115) (lf 7315742821) (lf 3375485)) (node (lf 89464347826474012186542088) (lf 7449731143) (lf 141303419363561) (lf 786439))) (node (node (node (lf 756683911430455428) (lf 131953610063926) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691405347) (lf 69825498701855) (lf 3326221)) (node (lf 86871553228934) (lf 1126004372394033306) (lf 1071984270166999206) (lf 3359067)) (node (lf 15235113123) (lf 56630687948871) (lf 131957302050988) (lf 1089543)) (node (lf 11611234467) (lf 16174948559) (lf 2056419) (lf 11275477032))) (node (node (node (lf 1433745) (lf 15704342614) (lf 1433745) (lf 1433745)) (lf 1387139475112755220) (lf 1585320401457250336) (lf 3178785)) (node (lf 120407194820755) (lf 69823216672799) (lf 13282196226605860044840) (lf 3457383)) (node (lf 125906229436579) (lf 1908933) (lf 69826438291535) (lf 704517)) (node (lf 15906218155) (lf 1613973) (lf 2089211) (lf 16107044881)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 122610245066955) (lf 1153061709118423230)) (node (node (lf 1812111379) (lf 15301804132) (lf 1812111379) (lf 1812111379)) (lf 31339772813337) (lf 1876069) (lf 3424567)) (node (lf 4228112407) (lf 35738356162593) (lf 130307900334251) (lf 3391859)) (node (lf 100617059360931) (lf 7315529805) (lf 8855513644349823500462) (lf 1187975))) (node (node (node (lf 1613957) (lf 126455917625396) (lf 1613957) (lf 1613957)) (lf 132503030849709) (lf 12839366271999406604316) (lf 3482023)) (node (lf 12147925139) (lf 66524279021593) (lf 56631493189671) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 13624713411) (lf 7584194661) (lf 3473789)) (node (lf 101716705222823) (lf 14966989007) (lf 8892402629997261095088) (lf 15435874311))) (node (node (node (lf 1286289) (lf 119859653066816) (lf 1286289) (lf 1286289)) (lf 12148170915) (lf 69825364451359) (lf 3260687)) (node (lf 10330428900450345598996) (lf 1482925) (lf 1071983720075411622) (lf 3277149)) (node (lf 55528088969251) (lf 15503777987) (lf 62129856929895) (lf 1089553)) (node (lf 129204361715875) (lf 5839151171) (lf 1728691) (lf 12885426193))) (node (node (node (lf 1695879) (lf 14630518874) (lf 1695879) (lf 1695879)) (lf 9002839869819446395028) (lf 7181475939) (lf 3309861)) (node (lf 1286173) (lf 12953575607) (lf 16175145191) (lf 3441003)) (node (lf 8412490009117514285188) (lf 1663051) (lf 132507192090855) (lf 786437)) (node (lf 15906218149) (lf 1540282755446358086) (lf 25502253148) (lf 17046683665)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 8191345281055680184474) (lf 17249059056)) (node (node (lf 10134659219) (lf 15436021862) (lf 10134659219) (lf 10134659219)) (lf 66524816023607) (lf 13134568226422340206628) (lf 3277119)) (node (lf 12819095707) (lf 1441187618644951072) (lf 9224444023324234498218) (lf 3408249)) (node (lf 6715398561535624495238) (lf 1695823) (lf 62129856946257) (lf 11275395112))) (node (node (node (lf 319495) (lf 139650057355316) (lf 319495) (lf 319495)) (lf 132503030833321) (lf 53332690034775) (lf 3178761)) (node (lf 47830433718291) (lf 106115288703145) (lf 13208337187768711561254) (lf 3260747)) (node (lf 2617548835) (lf 1459208065340948484) (lf 7315693645) (lf 3383707)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 811091) (lf 16107044871))) (node (node (node (lf 1417373) (lf 128655746220096) (lf 1417373) (lf 1417373)) (lf 12282388627) (lf 140202699612319) (lf 3227925)) (node (lf 1269787) (lf 105565197271196) (lf 57731273498665) (lf 3490145)) (node (lf 55528357437477) (lf 14027382981) (lf 62129856897071) (lf 11274616837)) (node (lf 1417261) (lf 1794259) (lf 2007221) (lf 786449))) (node (node (node (lf 927837191354318982) (lf 131956025983066) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835947542) (lf 6913024067) (lf 3457321)) (node (lf 6241361941) (lf 106115691372703) (lf 132506789388457) (lf 3342701)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 140203907735783) (lf 15435874309)) (node (lf 3288719399) (lf 12617996332616565440534) (lf 25502253148) (lf 12214255640)))) (node (node (node (node (lf 1089541) (lf 11275272232) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 9224371956382669815962) (lf 3187075)) (node (node (lf 12013756563) (lf 139653681234026) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 130307497681093) (lf 3440961)) (node (lf 14966841503) (lf 141300197695665) (lf 9224444022773874507946) (lf 3506553)) (node (lf 1384489) (lf 7449747535) (lf 13577312605488510992432) (lf 12885426183))) (node (node (node (lf 1368199) (lf 12214599734) (lf 1368199) (lf 1368199)) (lf 1466419) (lf 53332690001999) (lf 3195149)) (node (lf 47832446984211) (lf 1466539) (lf 128108608413863) (lf 3359063)) (node (lf 11208532131) (lf 15369543875) (lf 132507057873069) (lf 3506559)) (node (lf 1400875) (lf 62128917192783) (lf 2056437) (lf 17046757502))) (node (node (node (lf 647199) (lf 14630469718) (lf 647199) (lf 647199)) (lf 29140480991253) (lf 53332690051105) (lf 3490073)) (node (lf 120407194837147) (lf 69823350956087) (lf 66528037642341) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 14027382921) (lf 61030076833871) (lf 12214255621)) (node (lf 7315234853) (lf 14698569875) (lf 206716307046456) (lf 15435874321))) (node (node (node (lf 401425) (lf 15435874400) (lf 401425) (lf 401425)) (lf 855785096552530086) (lf 15369789635) (lf 3178801)) (node (lf 14832345237) (lf 12819292335) (lf 1925227) (lf 3309935)) (node (lf 88858040197222780681601030) (lf 129207314800843) (lf 140203907735727) (lf 16107044869)) (node (lf 4228243499) (lf 12765570287955625001034) (lf 210015244632126) (lf 15301640216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683672) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 1712273) (lf 126459138850916) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 15772442819) (lf 3424565)) (node (lf 6375612447) (lf 140200551833775) (lf 13355929156955920744490) (lf 3457393)) (node (lf 100617059377319) (lf 5167996997) (lf 140203773485231) (lf 17046741118))) (node (node (node (lf 1122437) (lf 119858847760436) (lf 1122437) (lf 1122437)) (lf 91880723694654925561987088) (lf 6241869853) (lf 3350935)) (node (lf 29139004497941) (lf 35737953443865) (lf 9003074083391570215076) (lf 3227973)) (node (lf 35736342732825) (lf 5570601027) (lf 59930565189677) (lf 3391869)) (node (lf 89464347826477860678582280) (lf 7449862223) (lf 141303419347177) (lf 1106016))) (node (node (node (lf 237573) (lf 12214796342) (lf 237573) (lf 237573)) (lf 3691405331) (lf 52232909938767) (lf 3162383)) (node (lf 100065692762246) (lf 1581237) (lf 8781695141208057757862) (lf 3391835)) (node (lf 8338730055520019054755) (lf 12027664488512300269574) (lf 130307833233580) (lf 1106053)) (node (lf 129204227498147) (lf 131955422773392) (lf 2056403) (lf 12080021521))) (node (node (node (lf 1695889) (lf 16107044950) (lf 1695889) (lf 1695889)) (lf 12416622741) (lf 1585320401323032608) (lf 3211553)) (node (lf 14698143899) (lf 11732417495893667069982) (lf 132506789404901) (lf 3178857)) (node (lf 125905692598437) (lf 1908945) (lf 69826438291503) (lf 1089622)) (node (lf 11879686309) (lf 2007189) (lf 16846250203) (lf 16107315312)))) (node (node (node (node (lf 1204359) (lf 11274993704) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 66524279136309) (lf 59930162520101) (lf 3522871)) (node (lf 6375596055) (lf 1441187619047669808) (lf 131407411765419) (lf 3424627)) (node (lf 127005338427555) (lf 6241755205) (lf 9372026984762097385646) (lf 196615))) (node (node (node (lf 1105927) (lf 128654940913716) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 14832853149) (lf 3514795)) (node (lf 12147990677) (lf 106115288719541) (lf 61029808136231) (lf 3342663)) (node (lf 87046201075363972919820304) (lf 13624729795) (lf 62129722662989) (lf 3506557)) (node (lf 128105521160359) (lf 13893198023) (lf 9445818464107209818288) (lf 15436144742))) (node (node (node (lf 1417361) (lf 12885688384) (lf 1417361) (lf 1417361)) (lf 12148170899) (lf 69825364418639) (lf 3293455)) (node (lf 10330428896601853558792) (lf 1482909) (lf 1908841) (lf 3318163)) (node (lf 29140078338083) (lf 15503843527) (lf 69826572574827) (lf 1187973)) (node (lf 15772016811) (lf 5839151123) (lf 1126034062429536434) (lf 12886089792))) (node (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 6778806339) (lf 3162407)) (node (lf 1946378261) (lf 12953575583) (lf 132506789404841) (lf 3457387)) (node (lf 8412526040113556504708) (lf 58829979623499) (lf 140203907735787) (lf 1089632)) (node (lf 1941677) (lf 1540282755446358038) (lf 3113068) (lf 17046839422)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 9224371956933029675162) (lf 17249059008)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 13134550210374361710628) (lf 3350935)) (node (lf 14966579355) (lf 141300197744817) (lf 8781713157805590528170) (lf 3424633)) (node (lf 8486285992611741450374) (lf 5436465227) (lf 62129856946225) (lf 12080021511))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 132504104607917) (lf 53332690034767) (lf 3211529)) (node (lf 30238650343447) (lf 105565532897460) (lf 13208364209916567142438) (lf 3178833)) (node (lf 6644080675) (lf 1459221259950268420) (lf 7315693613) (lf 3408255)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 811059) (lf 16107233392))) (node (node (node (lf 94568470151300) (lf 131954281152576) (lf 94568470151300) (lf 94568470151300)) (lf 1466531) (lf 122610177917086) (lf 3277077)) (node (lf 1270031589472165906) (lf 1564735) (lf 66528037642343) (lf 3514795)) (node (lf 55528894308389) (lf 1630405) (lf 69826572574799) (lf 11275378728)) (node (lf 3288703019) (lf 1728707) (lf 25233924200) (lf 1187936))) (node (node (node (lf 1187857) (lf 14630715482) (lf 1187857) (lf 1187857)) (lf 11437233557518980268054) (lf 6913024035) (lf 3162411)) (node (lf 10537361557) (lf 140200686117047) (lf 15638241449) (lf 3162479)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 132507192058063) (lf 15436128358)) (node (lf 4228259887) (lf 1794139) (lf 2089087) (lf 12885426200)))) (node (node (node (node (lf 73733) (lf 139649252048936) (lf 73733) (lf 73733)) (lf 62125695688745) (lf 1810525) (lf 3195139)) (node (node (lf 14161240211) (lf 16107110512) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 9003074085041039229124) (lf 3522881)) (node (lf 8191210140627843104918) (lf 9445602264933327044768) (lf 1941613) (lf 3539321)) (node (lf 31339370061863) (lf 5302214727) (lf 13577312605488242360368) (lf 12886007872))) (node (node (node (lf 1630343) (lf 125356540198966) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 69825498701911) (lf 3244301)) (node (lf 47832447049751) (lf 1466523) (lf 131407143526567) (lf 3408215)) (node (lf 11476967587) (lf 1876165) (lf 130307900350637) (lf 3539327)) (node (lf 1342097980676988962) (lf 62128917192781) (lf 2007267) (lf 196625))) (node (node (node (lf 647215) (lf 786518) (lf 647215) (lf 647215)) (lf 1387139475112869924) (lf 1585320401457348688) (lf 3162395)) (node (lf 10537361555) (lf 69823350956079) (lf 62129454227497) (lf 3359079)) (node (lf 95119098552483) (lf 1908935) (lf 61030076833839) (lf 12214902838)) (node (lf 11879686315) (lf 1810629) (lf 206716307046456) (lf 15436226662))) (node (node (node (lf 663569) (lf 15704342624) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 15369789603) (lf 3211569)) (node (lf 1810589) (lf 12819292319) (lf 59930565173323) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 129207314768067) (lf 140203773485287) (lf 16107217008)) (node (lf 4228243495) (lf 12765570287955625000986) (lf 210015244501054) (lf 15435874328))))) (node (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 138003676373211) (lf 1153061709118554334)) (node (node (lf 1204243) (lf 128658162139236) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 15772442787) (lf 3473717)) (node (lf 4228112411) (lf 1581121) (lf 13355938164155175485482) (lf 3482023)) (node (lf 127005338443943) (lf 5436448837) (lf 140203773452495) (lf 1187847))) (node (node (node (lf 1220741) (lf 12080382004) (lf 1220741) (lf 1220741)) (lf 91882494582086001678942224) (lf 6510321741) (lf 3416479)) (node (lf 10182728842672787832836) (lf 66524816023593) (lf 9003074085041038983332) (lf 3342661)) (node (lf 53330676293661) (lf 5033746499) (lf 7315742797) (lf 3416479)) (node (lf 89464347826477860678565896) (lf 14027448523) (lf 9445818464107210014928) (lf 15301640199))) (node (node (node (lf 368669) (lf 139650191573046) (lf 368669) (lf 368669)) (lf 12282405043) (lf 69825364451415) (lf 3211535)) (node (lf 100066162565254) (lf 1581229) (lf 1044962122311188646) (lf 3490139)) (node (lf 1351717) (lf 12027736546106338197510) (lf 131957302001836) (lf 139269)) (node (lf 15772000427) (lf 1728595) (lf 1859795) (lf 12080783412))) (node (node (node (lf 1302663) (lf 983126) (lf 1302663) (lf 1302663)) (lf 16443187381) (lf 1859683) (lf 3522851)) (node (lf 14698111123) (lf 11732696719620923834398) (lf 15638257893) (lf 3359083)) (node (lf 125906229469349) (lf 1712265) (lf 110620845065368920025317422) (lf 14630469637)) (node (lf 1450157) (lf 1098999269451923604) (lf 2056427) (lf 983057)))) (node (node (node (node (lf 1335431) (lf 119858042454056) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 120410684874907) (lf 1148555359906676926)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 35737953558569) (lf 59930430971941) (lf 3162431)) (node (lf 6375858207) (lf 1441187619047669792) (lf 129207851638955) (lf 3252619)) (node (lf 127005875298467) (lf 7315497029) (lf 1974385) (lf 1105944))) (node (node (node (lf 73735) (lf 131953475846196) (lf 73735) (lf 73735)) (lf 132504104607919) (lf 14832844956) (lf 3547567)) (node (lf 810733704834072708) (lf 101717107974313) (lf 13208364209916567371846) (lf 3162443)) (node (lf 105563922071696) (lf 8338874188302428700867) (lf 7584194637) (lf 3539325)) (node (lf 6789194545579406164104) (lf 14966972619) (lf 9445818464106941382832) (lf 15704342535))) (node (node (node (lf 1286277) (lf 125357211287616) (lf 1286277) (lf 1286277)) (lf 1499315) (lf 69825364418591) (lf 3326223)) (node (lf 10330428900450345598984) (lf 12953493677) (lf 62129454243941) (lf 3408225)) (node (lf 55528894275619) (lf 127007486173379) (lf 69826572574823) (lf 196613)) (node (lf 15771984035) (lf 6107586627) (lf 2007269) (lf 1187926))) (node (node (node (lf 1695903) (lf 126458467762266) (lf 1695903) (lf 1695903)) (lf 34638441930791) (lf 6778806307) (lf 3227943)) (node (lf 6241361947) (lf 17114341567) (lf 15638257833) (lf 3178861)) (node (lf 1368103) (lf 58829979639883) (lf 132507192090831) (lf 15301640197)) (node (lf 1433647) (lf 1540278906820018198) (lf 3113052) (lf 11274616856)))) (node (node (node (node (lf 1597603) (lf 128654135607336) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 9224371956933029609626) (lf 17248944320)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 13134568224772871192612) (lf 3375425)) (node (lf 12819095703) (lf 17248559289) (lf 9224444023324234301610) (lf 3449251)) (node (lf 8486322021408760414342) (lf 5436465223) (lf 62129722499121) (lf 12080701492))) (node (node (node (lf 1122439) (lf 12214517814) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 69825498701915) (lf 3326217)) (node (lf 47830836387863) (lf 105565532881064) (lf 128108608643239) (lf 3211601)) (node (lf 2886000675) (lf 1614019) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 679987) (lf 983047))) (node (node (node (lf 385041) (lf 12885884992) (lf 385041) (lf 385041)) (lf 1466515) (lf 139652943691934) (lf 3227927)) (node (lf 87421711769747) (lf 35738356211759) (lf 62129454243881) (lf 3391845)) (node (lf 55528894341157) (lf 15637995717) (lf 69826572574767) (lf 12080021509)) (node (lf 3288703013) (lf 1728659) (lf 206716307046456) (lf 15301640209))) (node (node (node (lf 139273) (lf 139652607492186) (lf 139273) (lf 139273)) (lf 11437260579666835849238) (lf 15504023779) (lf 3195179)) (node (lf 1286299) (lf 140200686117039) (lf 16175145129) (lf 3211631)) (node (lf 56628540137507) (lf 120410416439491) (lf 132507192058031) (lf 15704342533)) (node (lf 7449485359) (lf 52233044189259) (lf 69826438225983) (lf 14630469656)))) (node (node (node (node (lf 172037) (lf 100067638165556) (lf 172037) (lf 172037)) (lf 35737416605737) (lf 6510321755) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638497305) (lf 9003074085041039229092) (lf 3547567)) (node (lf 35736342749209) (lf 1597507) (lf 62129722712165) (lf 3187075)) (node (lf 89462576903014139050622984) (lf 7449731147) (lf 13577312604388730732592) (lf 1106006))) (node (node (node (lf 9739988966106397196292) (lf 126456051843126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3557187619) (lf 53332690001951) (lf 3260685)) (node (lf 84022336846697872777953286) (lf 1400987) (lf 131407143297191) (lf 3424599)) (node (lf 11476983971) (lf 1630279) (lf 132507057823917) (lf 57349)) (node (lf 1342130966160048171) (lf 12396644407632502292496) (lf 2007251) (lf 1187864))) (node (node (node (lf 9961593105864873607174) (lf 15301640278) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387139475112869908) (lf 1585320401457348640) (lf 3195163)) (node (lf 14698127515) (lf 69823350956063) (lf 66527500738601) (lf 3408231)) (node (lf 125905424130211) (lf 1630345) (lf 69826438324303) (lf 12885426181)) (node (lf 11611234469) (lf 2007261) (lf 17114816747) (lf 15704342545))) (node (node (node (lf 1187977) (lf 16107044960) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 15772475619) (lf 3309873)) (node (lf 1302559) (lf 17114325175) (lf 13355938164705535475786) (lf 3375473)) (node (lf 96218610196643) (lf 119860593516738) (lf 131407411994831) (lf 983045)) (node (lf 7449468967) (lf 12765570287955624935450) (lf 1720444884026638398) (lf 15704342552))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f622f89fb8bde1b3e49986ce93bf0cfc4ef49f9847a09724fbc15511f527d60ba84b0925f05d42dc84b1125e1c2a345c7170d1527ce39b86e18e2e1b824f8c1cf0a3127be23f851093db0bbc30448ed8f161d3424088ec92b30aa409485d908be256438a49eb8e4617ba4f4c15504c5279e315871093cb02e41f649e3849217324f0c5490b55276e29189da93bf152425749dd8a9a17e2132c2650f7d276e4e5849293b3048423149d7920e124a4cfc08300fe0a1414b899e937f23a42494629831e131a134c381083509963f085230fd202844e782650f8e0a8c4ab42658fc211ac13482650d3a124c36c86290e5226fa34ec08300fe133426f81b90f85122624485cc8c5f18bc34e49d58ab212ba4e9c7ed13a310f42fc49cf933a1fa24e6c5e30c11272e4c988bd917a1b624e4c7bf136704a41528312933b26cc31387131339271e26885d4938b1564258499d828e020c03f89c50f861754266899c938b137c2ea49c3879618624e0c24b049a00624dfc9930fc126f616287cc93770bfc3f649ab850a09dc13a82db047a26aa4dcc125014a032a46bc8d700bd26de0428083009a15cc2a285aa936b08f413949b38fc21c944c949b1814a097a4d7c6dd0c621c442ea49ad8252118a4d5c7c705661f324d4c1b30a9205bc25849a789de130231cc639009126963f085cf0fb2148c4c889a38ba61f1c4d0c7e9132a1efa4cfc1b703121f224cec1b913370a142ec4999831225fa4cbc4ef05561f0a4cac2a30bb1264e29185ec93231c4c30dc6270e4a17b230cc61b0c31263e389898d8c4e1c942f849038be2240c392498b892222fe45f86d89313017c2b3864d0d9a1bea4c3c3d3082926161588189036d260e2bb8981831a130a4bfc2b104f525f602680850a8a16c24bdc7750ee225e623b84a292ef0d34260492b89d6130a494c29d0bb1241e47485d4920b1c4c45849038c4e23fe38985d48e8f25442ea473f8eee148c3b746bf883a17ba35dc47f09811a0e48987228ce710f432dc2db0bf9193e47f83ea8c5b1c5c35f462b8e661aea172c2e50ee501163bf890500890b96485876e833f017c172812d8c961be434940458ec602e43ad877f016e02c44bb875f008a1e0c2ec82f512561d5c010801f120d01163af8021003e007400d85d90e261c6c313862d0d06196c06880450eae098411d894105d60ac4141875302de240c49484cd09be1dcc3b7818f0b9e11dc19e84a3093a07ac0b440458bb21c6431586730e2218c4398875f008a1d1c010801d0e7e091c49582ad05aa09fc2fe85fb12ba05bc226812d0cc6186c322864f00be1dcc0fb8189033d25de00e801f0efe176438d862d0cb60344094876a92eb11e42e649578bb2241e4838712923f008400f823d123d248e1cc89568c9f091c49182d5050609f40b782af12521d4a312c05f0c4a193a4b9c3c908660ff24b8c23d04c125be07382c292db14e42d5496b8ac617e24b1c9630bdd241615182a9120a1d5a485c0230042242a4b4c33d0939259e17a892a92cb1c6c2ec4963917a1a124b0c46909652506175894092bf0624261495d887a17f24adc21100e5256631486d092af0e6c2fc49558e4e1a0a36bc7270dad254e38d89178daa196a34bc8b90a9e245a344c6890e661a5a4a8c6290e29197638f865c929f0c3c4a6c7150e2e1a6a4a5c7310c621a5c18749498bfa0e942fd465f8e42197a4a3c24f062e09f24a2c3eb074617e24a1c5550bf1067e0cf87529283093c13e493f8e321b8c258493d8c5619ca49dc37b083524e62ec89378bde24d638989338e4e1c92498c713083e189c39285ee925f189c36f492d886e17f2495c247055a09f2494c4d91207008400e89030345248e3a3873f0bb21c4431887310bfa17ec1d28922924b249434449278e62249631887110bb1248e2b2805e924308dc0db491f84c21a0c48ec62712371c4c2ec4919848e0abc13f46878db61a1a48bc5fb122b1c44489c7330e6123f647e8710922323a42ed490f8e2a1c5c381490d883e17ba485c469092924261298251003119be387866e920f189c34182629207240c339461f80be191c30f865f01a92416162875e920718ac38c85dc92030d0c1f583a5095d23fe35f87170e6d1aae38786aa888b0f24222834307d5239e473868291fb1ccc36e48fb88d2124a0f8c1f103791abe357871f0d4123e624f88f78a7e0152477c3b511dd23d62c483b500e523ce0e7851a91e311ac29184fe8dcf1c8c39986e691df085403948ed89060062475c47d0b9923a636b88e78e4e1c4a371c7070dc523960bb81790c3b187400248e384ba051c25246db8c561b6a470c0b904e5237e23f85cc91bb095412b801891b7144c0f6805491b308440a248d78c8e2356024861f0c75234e2a584b08c33186400248d1890a0df428c48cf890a121c00c48cd800a012430c871f0c71232e138871111931ccc34448c786f6114420848b78b9222da462c52b0bd90d261a488c386ee0cba30ec05f0c3a1c8432348c18c8e017a45fc5eb117b18a439448bb8baa176426a829310a922e626a85d6916f062426348b5849e1732459c4db0bad22c614985d8915f13542ea48ad82ce128a455c82b09aa20ba454c29d1069229e4528835053a207a452c28d05262082451c8a31116224c267889c9147228c44284d51111228e26884db1121) (ReplayFast.packedGroup 6 0x1942347c71f0d1d19d638f86748cdb1c7c33645b98e2e16e2360c7270e151a7e39386c48c871ccc32146678e661b0a09cc69f0271193636a86c68c971b5436045b98e1a16e2321c7090b7104e6333813880bf193402f463f8c96017a024c643009118f631e80488c4718fc02440058c460012310c621000923ce24385e711e529862a78a6091b7179c46d48e580662392286c3db0a1923f623488fc93730a6c4dc497d810625f24a3c2ff128d29562678a54949f139c5274a5184a229424fbc4d313ed260e2418982923f0a3448f48f5807a23d2114c07b0451089e03d8226825701e409540a7803e029a112c07b04490566010815882b700840ad40bf806202fa0bdc03302f505f6019817c868b00d41a24347806a0d1a199c02306650efe03e83be918f1794463403f803a00fa1e0c07d0781010600e8040866b008c19a48df8bbe237a510c1df14d125b6272896c878b17445104351807a0d4211cc085078902be01380ae83e3020c11c4043806e010a097c081025d07560ea81f091df00f447740c38072030a063c039018d031601c80c4832700ec0c941978076065a0ccc03b0331065601d819491a31794468416d805205b20b5c02902d505a60148168948317a45204a8d849e294a545c12905360c3a544c37b08212a1e10c859a8e4b1c9439a4a6f86f629ba383c51b0a22071c2a346ed8e0e1bb2542c9910bb11a1638b86848dd31c4c323c7270dd118ee525855f00be191c390863b0bda14a4293804895070ce41974a818a76015253fc0f30bdd1916322805e94fb08040ff827094f70b8c22185fc825b10ec0964a798e4a1c4a320c0490d9a190253bc44714eb0f241f54a738a4217b2341c9dd0d0618c2538c2c70a8929be20e841094db0124199863d0d4b1c3c3524a6b83ea07cc13846a38e421a8a262c5490bee0fc419f84c494d304f40b64a67883e17aa532c9910ba9298e30d87348e4b1c9c39288c4894f05dc23a84b0894312842de84a694c315442a9812d80be04b41734a5f8ab217e237fc953019d1b7637f86dc94bb166c52dc5ed12661c0246dc2c301ee236a354c71f0d512966249849908da0cca52bc5e50a252956234854f0961294e0c4827a94a3063c1414a4f88ee0d342634a4d8e52292e21485ee9493113c2fe4629890618a2523c5d9148b239c12e4a438876118c1cb83ea91fb13442eb88fd096529062f188768e171c2c2dc4a3f82be127a4adc03b12b528f62bd83010c111a1e0aa868713ed281e3dc80728e2b11a4235888e8c8b1c7c32246878d0e0972195c32b07010f7e013802b07cd0af61ef87dd0e2a1fb450b85e1140a107415e87e50fd2175438987270e4a18c43f0857d133f183c30382ef0c2d0af63ee87150fda285c2f08a050ae60af430343df8fba1c543f687d90fd2021404184cd09b61f942b985af057b0f7c15e47158e2a1f524c2c52b0fca13ac51547158fd21f743ec87cf083a10f438a899e8deb1c7c37a47158fd217d4041807f099a136c26f87e50f8628ac50385eb0c2a1ca44c287170f921c542ec82970f7d196602f80bf0c961be432c4a3b85fe0a0a51cc23d11c128de29185ea946b133c24849c18e9a1e2c4e0496d810a020c2b5896c8db31c5c36c4689861e1a241394a31847a17bc1438a3094670214041851d0b5a16c42b584e50fc2148c3ec4a318e521a2c139468d8d3e1a32287c50f058524263a6878b121128be2a587e0945b24542fc4a2b810a020c28e85230b5615ac3f04a29926a175a513c479144b179c2e64a2382ce1f1a382c7070e09288623b816709d2128a50fc51f143926763f0851f133a287623584928c93192402f499f926e1752076c0ed01a9266e17f860a91db0bbc30548dd8556267c3e146d38daa1b4a467c52b0be518c629085ea8c4f04a43df42bd857a0bfc3e482ef0c61143600a80e704d110be3738500857b178c502841d00ca018c3c5804d00961d3428685c90b96093c46e825504920af430787c90f8e0b4c30887e50fd210bc146841b06fa0cac2c5854314121f64252849d09d205a2286c5e3140a0194026804b0c4e0b4c308842f07a6183c2e688cf002a039c20d82c30a1a0e02467c06500c61e2c3a688ed119e162a313c6270f920b14318c7cd0fd20a4c20e89388c4f012c21783d3058a178c502841d0c1e17342a487e90c2e168c2b985ef0e461c9431886270dba1c4c4cd87dd08ce020c03f80630f1609ec0b781410962065426881b902ce1f62502ca050fd1286e05883f094330f244f24a1592c60972502ca150f9a0b145024a0b94321f0a502c7c7140a28543e68a0b0fca020c03f85d9051a0a843e487c30baa133426a8a19930a1f7250aca150d7d285e025842e941f0a4c49c4a0d809a012c1694a0b8862282c50687e90c221f3420e87d512b21efa506ca0b083a283c3e687e9010a020c50b856d0fc228342d8851d0bd6285639286270e26176415487be941b283450a4a17810a020c2d78937142b13342eb82a71425283638986270e4a28342f54a1389ee1f0a507c2ef010602045074a118fc215b42d6491d923a1c92507c31d050a24e43f44a0d8a4613c43ec4a0b80ca018422b4a07810a020c5034a09916614ac4c746ff8e661bfa503c5b10b5e14742a485eb0d0617e2502c41d126d280e4c785d6940324dc2eb47318e6218c44f549ff8252)) (q (ReplayFast.packedGroup 6 0x7342894b6b8b9617041efc41d07bd2da610c830c96cf14745424b658016002400385d90e2d2d8e14e893896c313dc5ae4b5f96ae12925aec02500522d724dfc4df02aa26fc2eb4b5d846e06e25adc4c3040a07c2237c46d08de18625acc2230a9e29725aacb5500312d5e28e85ec96ab01f437c4b5382ea1b525a8c52b00312d3e2958770969b147429584a50ee12d2e321872296930ebc20c4b478556176250ec15714392ad6315864307de0fb4120823f06420e8455a453d8a7a01525a2c17508e609d405d86209687014c2a2461d86820d0c30e4b418b722cfe39485ec887710ec54f4b3d883a17ca487c1e105851a1e11e868683f3166448785d6837b07e409b81bc967717440b3849e94b70a640aa8724824b049418947258db21a14249871f8b6a097236ec385066511663ea800f001a1c7a1c4c5350bd90e1e237823f0d8101f62958469099e153c03e84af0c361b7a03ec52b14b6153c39285f9074200d42fd86dd021e133c234852b00fa166432286250d6a1ab41c384910db61cac2f5838908b20efa1c3c3a106420e1c1a2843d077d1b762a784cf0a5607f40fa8a550dba166a59cc3a1021e230259bc27303fa09d259ac0a30482097a469c47111a52cce26f85d69663003c0088038965f15ac26148e791ce097a596c4db102504d609a815a965714ac2cc4b298e46199c1fd4b2789ba287e0aa8a1e80fb01f403d859c964b155c2fd407780ee05543eb46338a9a17ea01fc633007d2c8e23886c09643012435c4b1f85420a6442b4b1d8d4a18f258dc5310bd92c6619e85cf09392c5e23a817109612bee2738afa8d9f1b3c2304b158252029a0d2c1f503492c4e342825e962314bc2cc4b0f87a62aaa586c3cb07d52a9603e8aa4960b2c142084b0b8a721272584c653014d2c1e44c846b111502fe05f83f2960b045420c4b0388c60e2422f46bb90c61aec43040f581ea02540574b018722235257fc5350e992bf63e3800d0022003c3854afb88ee25a257cc46909a61252365c42b0c461b2a57bc00f0da92bd6007871695e7247c3ad4af187e20fac04780be95df22f42f640cd81120f341f640458ab2224a00ec01f003a01140664aed867a1282575c149119902361e6808d07d92ba6081845e928b11344a24ae787460faa327c44d0c9e25aa572c47f09952b8e417854f1055069e12882530e1d01de03b807b034d2b860fb81ff03412b7e2a7885095bb22242a68886843b166c2cc821d15492b6e24381c514ad2b66008800d00752b5e23b84e5093d14b629683bd0b312b360aa846913ee15945664ad582aa1262569c9510bb12b460f48168959f21ec2a7887e87a30f443104acd892a23041c788d495971f6c3d588d695930f3c3604ac782e605c430e4ac5945a175a561c2a10bb12b061d8837e95070f545414abf8b9209f255ec4cd09252aee03e807908c52ae643c885f086621b23e8c7d10022003400786cc956f00143534ab5868e00143564ab388d21b02558c8250866208a557c3c907d92ab655682a7053a201a556c80b05422082404c809052a0a8440f4809900e0a344044aab95562ab4435844710b92ab621b843d10b52aae4418869086621da554c881083e21d2553c1cf11b52a961de83bb11ad0d861b083630b552a8e38b87270de21c8438688b1154324d44c94a9f81720fc254ec8410a4620f254dc883083e21da54cc88d09be207254bc20f0426051254ac18d09952a4e0e78a810a252a4627584c0951f04a4230435187660d424e2c471138929a644d8523111928862a584fe933b09943ec47bb8e2a148c24847b988d612423cfc79f112e148c44447b580da115a3d8c029004e09aa125c487049617323d6c5a30b4a14423d4c3d5090a17323d2c11901851e8624084c085231374270888a851f0a3c40482910fdd0a3e152828f0fe51e7e290852b110d1e7643c841f10d91e663fb80b910711e5e1bf851a849b09341eb85cc8f271b3420f871e8f13174c009824d0f111e3e01e803b09950fa60ba86c10966077e1f48274827b04f40ef478b89c2175a3c4c0ab02d709ac0f4816a8ed3055412e41e38a22078c28d41df83be05a23a6c15311f51a1e26986868e8b136c4ce450d8bd2143200cc77d00311cce3b287328e4f1d8439347218eba1c8238fc76d0e3d1c5e3c087168e1f1e14387470d8ef21c32385c7590e151c263a887088df31dd437c46f18ee21bc236ac7550da91b363b486cc80e71d3403946c98e9a1b22363c74b0d8d00de0128036805b1d0c016469580361a523a0c0291441010e0128042807f01dc01f404180ee010201fc02f007d0106017804080e71d140394011802201ca007c00f00e50036006807280331ed400c47338f3e0062393c79d00311c863cc80188e3f1e9400c47178f720062387c7bb00311c363d880188e171e5c00c47098f1e006237cc7ad00311bc63d480188dab1e4c00c46cd8f420062364c78b00311b1e3c4801880d301a400c406780ce006201ec03d003100ee01d8018806f00dc00c402d805a006234ac741003101ae0358018807300e400c40498d2a0122002c695000919e634a86788c6f1a5431b405f8d9a017a31fc6f90c7d188e37c86228d671be435946218e1e1882334c70f0cd1195e38786568ca71c3c32946c58e421bc2361c7210d911ac639086b08cef1c8433b46518e42) (q (ReplayFast.packedGroup 6 0x14ac5b88a8494ab002c00480070daa295438c8027025a0bac3aa878094ab163c013830716e204b45b2800b0012001c175827b02de1c5c3aa87130e2224cc48982c50e161db4262877109be24f436d874b0036055456a838914960684320867f045207dc0fa85fa805313143b8812d004a002c0048007005206d45ae818902de006452a86f8974315642fd4b4f8bda13145a74b9f85fe27325cec4470bf9009e01389628eab2dc42628771025a2d942ee89c709be1dd4529875497370f2421983ec96e3002c00480070e2e0a14013870b05461d42013cb65004e00a42e9826a969b00245b88b4c898b173c2624b9988222e5e1db8510972b0c1c1694105820604142fe4b9385fe2e4630785a30c152e1e17f860e898b13143c04b4d8426065252ec22314b925d649986988f6318fc349c69305d113160058009000e131436a87b112ea00ac0148b4d170e12925c7c9910bad2d362e3800b0012001c26286d50f6225d401580270bba1c4c49985ef083a0f9a543c19505051de630887788f632d9414282a10f6125ee087819e898b04b40058009000e2a1c39382b1169a00644bd85d50e321c1427a84c496f70f7c2f54b4d825a0ac42798b5c8ef30bd430444c58016001c00484c50df200ac01280290942128c0dc851d08f208643bc854b0b352a1e004800700162d34385829d150d2d360968b65004e00a4157826a950f002c0038009150a14745bd8b4d00311d760fe81f3061913160158029150d04b6003800b00121d740968761098a1d6438b88b10e2624cc2e98b8e969b002c00480071699165e2cb8312969b14842958b4d0e1a11e43b84b8f87be17ba5c6c15104b9075e12e81d70619061e0c384c8971707341614b898cd2056a5bbc3a1095d2dc62c38b7096bf073418082c285b308f414382d9017a09ca575c15115d5253e4a785d8948b11b4310496380a2013c169479392c6097a1efc00b0012001c1ef8792898b04b4028804f04b20b4a096c78116ee1d7409687850016002400384c50daa29143b885cf16bd2e1e2eb871312662d5a5c2c55f0c892d7e146802b005225d42eb871312662e143ba847716bd2e1614689750bae1c643718713126600ac0058009000e00a40ba89c50e1a11e45af4975805600a426684d912e929160aa84df05c70a3411e8a450bad04361718273021a17f256ac53315aa2df61c685ea898b1d740968785098a2df25bfc2e3016a09ca262c00b0012001c5bf84c500312e0e2ec89e707dd1316146823d00160024003876d0f260f7c2de85cf0ee222cc03e87090eca1c443ba843d0172244c464862b09de17e42fe827502de13125bfc28d047a00940058009000e00a411b84f7036605bc38485d90e22232413a80b90e652df63ae828d12712dee015802909e612825bcc3d307cd2a1e274897887bf0f4c1ef412d85de001c004800b025a1d7454385bb0c12184438b80190016002400385d30b9e1c2c3b8828d16a714ac542437386460dca543ca87000e0024005875d0e2e2dec5a98611003225ec2eb8b79078e1c4431584310eca27943a84b7992f6175c389893316ca002c004800707be18c43868a27119e1dc25a9c12d13992a1e0968a8695d30bbc3064a8785de29ae2f1860e925f10fc574412d96ee002c0048007025a1cca18cc7930bdd04b63ae892f063204b24bdc4cd005600a426d84d512f525d64bc8774825b002c00480070e2e0a344928751001600240038717051a08f407f85f5060e1d2c3a180b9166e09cc2ec876d0e2218ac09689e48633002c004800716f2002c0048007125e0be4535875d0c16184400c8717078e01bc18c857d0ef20e042908b7d0bd61ca44a885d9052e1d4218cc00b0012001c49782f914d61d742a480ff0c16184400c83c700da01bc5b286f90332162c18c87710b9e25d2535c00b0012001c2298a868633133c2db85b30e86002c004801b000e1db438b852b127e1d5418c870b051a22cc50481f90e261c64388842912661c1446483890b3629ac5524319804a00a41598319035d24be2a4892f0af616142c4820904262dfc2e7800b000e002437c80190eba1de4238871716f6135401280290bb61c64371893f09621d545a981b29703175c321871096ff1d74497857b0b120824109800b0b0a1de400380090df211c400c87710a3e002c00380090a921c5c0058009000e006437c8771099e0094014893f0eaa06bc4d7c285150924fe0ba8295127e1e2a497c75d00e615e42c38583125e002c00480070df21de42a480510a8626ba5bdcb65050a0a343d8c7b10eb126be0158029094211c43c084cd16a626bc2584a878d9a0f243b2492f8f0201cc2c1877900160024003857900321dc428f85870df2133c3ae819907620edc2a48a870eba24bc11e8b76950f009401483c716f62df450485eb050a0a5439587550e0a2a1c0d74b7d80160024003841d08221e4a5bdc00b0012001c5bcc5e10d9a0f243994b77858a1d62497c51f099e11c401280290b72190c49787030e221d542cd88b904320a140d7492f8a9611c44974b758862183a5b9c22106190c2e38d86d30e321c142ce830b08c92d96003800b0012093c3ae82490e161c5c1468b6496e316240394b6b931e17625a9c00b0012001c27384f516a61be25b2cb6b16c92d36015802916992dae5b5893696df0b8453e85fa96db) (ReplayFast.packedGroup 6 0x27c422a497592ea0c3a4f8c0e70831258e04280830a3a148c508494f849e179c3d485cd07ae1b2247dc419057e146247cc04911aa1ae4460810511ef0f0423148db8402187246cc4950b6a09823d8c25914191e3e1da832e8f0b08dc2d440098bbe00220efc5b703bd1e062f389f0859b0b2c1668054868f10f42fc83eb07460d1a3bec4870a1207ac46c84c48eeb095412b87208ee307d4592461f87b60f6439043d181fa01521e7c3cf07a103be20183fb020e03bc30f46618cc203523b6c5890ecb0bdc30447618f92003c00680110e411c2623d847d0e411bce48e85ef0d67116c4a741f78bf6252408281f711811266011802109311aa626184c10696063c01e463780921bcc29b442187a62d244c3424b86ea1acc330409981321e92068c7bf001e00440068708819708f41438270816f03e405740b38662176438d86d3122e1c4431587190dc624f438986d702521e1c042807f00ea018c030874900ca0f9c05080cb01a202dc059824b0fa20f2421983eb148625643ac833f071a108419983690d421a9c26686a90c6e0d1c0288040849704a42ec871b122e0cc41f380a1019602cc13287110c561e1c030874900ca179412584570fda1054208843d012a0df44ac87590d920e341998131156d092e19883e704ca179409485d90e36245c05080cb01721f2405987110c561c4c4aa87870e92092c2188959071a1d6419986a10c3204c401287c70156091c3d486c88eb30c84586424b8bc2261c20885e107ce099407a809506fa092c364475580c6018403283c707a60fac21987d08ea316541894007800e2cc229ec0070a791d360038ad88e97001c5494743800e2a9a034c00700d1019e00380668073001c01c406b800e01aa01dc007007500f6003803c8d9b001c3c744f9800e23da262c00711b512fe0038a8087bf001c47c4055800e015210dc4470bf1054e00385c9007600f426684d502a5068e29588fa833f138426d86d502ce1bc20a9c4c70df10146234812d00a2052c0a9405191f61d340284153958e23040d081d911a9052e0b98ae1096104b60a9805182962332027c2b105d62a32015c007007600e411d823d14761c82012c14f047e098200dc0b90195002e2f3847f0b022db2003c0070ea100262be8608800f001c004800b16e20094096801b0eb21c5c2628771055e1b5426f85dd0e2624cc4c9870d0bda00ac3ba847f025a009400d8759055e0ab4262877100a21474295877d0ad613ac5ad8b71001600240038025025a006c3ac8717098a1dc415786d509be177438d86d3055a1d84015877509d616ac1dc876d0252067c232401b80360144027825917290326276895e8037001c0058009098a1dc4096802b0eea00945b8874300361c9c15887170daa137c0aa85dd0e261c6438886d71266255449e826304ba16d42db8493092a264c295870d0efa11fc2b584eb09861d940b78ab50192068a015c02b025a009410d82af12c5086e003800b00121db43b2802b098a1dc438b89c70e361c74369862f0016002400387170daa1d840128b71025a09b43a587430e120adc094819f08ca25641cc843d087e26cc187821b0f6108e610f81530341067e2e983de80e710942f7402b801600240038733098a1dc40058009000e0094096871708d20ab43858b7105621b544df8155138e1c4c388862b0e321b8c49e84d10e1200ac3c2819f00e61b320cfc12d05ea13143b8800b0012001c2f0819f08a6182c3088b50833f04b417a800b0012001c36a84c50ee211a45b280c3050605bc5a684b1034218242ca86110ef901ce09682f5098a1dc423483c9070e1b04120819f07da02dc039419f88661db2039c4a9025a2d943a587430012006c1f683eb0162187414181ef032900ae2628771001600240038025025a1c5c4e3871112260c1c156870b0e120ac436a815508d22dc44df8713004e067c36b8af9071e1c6c48b862b0e321b8c4aa89330e96006c0158073016e04141f880cb06820ccc0528b1c833f13143b8800b0012001c012812d0e2e271c38889130e321b8c389895512661b5c1568b7105621c24183844d089e00ae262877100160024003871708d21c2c36a84d1025a09b43a5874300e600ac25885fb02e6067a039c4c507121dc2015c74b0e8613143b8815500362b34014c0a504c5009e226896a804b009c0968b650016002400380290f0a0bd413e827b0f021c5c3aa87130e2224cc31584f9004a178c304860b02322d32012c16f025a0bd45b884c50ee200ac012800b0012001c30880190a562d3c03986f9032a23f4038833f047101ce3b6812d005600940c880730c1e12fc2c3823984720da2039c0b100160024003807289f3009c09680290f0a0bd40058009000e1e0438b87550e2218ac389893316ca09f4058827b098a1dc452a8611003213e43b6852b032212e45a7860f00e7046403984510eca2e6c3664b4f8b762dea52ac027025a00a43c282f50016002400387810e2e1d54389893316ca09ec5a7877d09d6065410989cc8f031e0426287710016001c0048b65004e04b4014878505ea294c37c8b610032133c234827b02de09f43aa87190dc612c42a4800b0012001c2a5870d0bbe1e943074029898a1dc40138b71001600240038a550e2e176438c86e3005213dc2778b5494ab1e040058009000e13143b88a550032)))) (q (q (ReplayFast.packedGroup 6 0x55457c838f08d21efc3ea871b0da61c6437189330f0e01d43a48a4b071201f41c386c10c72012412086190d720c84257856311ee2b32398c6270e260194031806106aa2bf411c87c302aa1fa43df82a312aa1bce2db825c84730194031806106aa2bf43f487bf05461f543138711122608e4220896b0bf21f742aa87e509da28ac54242398fd20194031806106aa2bf43ea87bf0c4e1c4c499838914961c6c36987111192244c38c86e304721f343c380750e921bcc4d085330092235435c87310f920ac4175824f14a61f7450588c111ef048422188f6941715942fd81fd16191cc6151878700ea1cc24d0c2a315091cc611e8b7f16de2302379c7e900ca018c030835515fa0a8c5a9462780ca018c030835513422bf2256c7e904721f34041807f099a137c2688a0a86ab08e44de42658e6217ea11cc7d50f9e10f43f483550fba13442ea871b0da61bcc13682650ac615942a787e50bea0c1c2a48a930e3224f4388862b0c4e08e42318913095a0b7c4ae44ad8f0e01d431286b9078108e626887d50f0e01d43a481270252048c32486450cae18e457884ad09ee1f0c15382388c4f13442ea871b0da61f543138b029467076418943558fd21bcc132854906aa17543898933060e17d430a85ed118a28cc3f249a58886180616f85fc86ab009426684df0c01099637987d50916009459084cd0f9e1fa426f84d109b61f0c3ee82bd0fca257c0c487bf0ad6131c15489a504ca0cfc1aa85d907ce1c44315875496431f543f485d50e22244c58ec9d10f9d2c3623484b095cf1d1c39b4ad9883e28da563c2a716652ade0aa82e2956b298c2fd4aa78c2a16b2379c7e90faa1f2414985d90e22244c16d86f30cb526a60e789a89527021404186150b5d265e4cb88dc951b173c2524a8181e20c3a53fc0e7130d285e03283d307ae0f541bf88f30d91284e2c68a56942317f408583ec931b263435e42218a6208842cd4a0d85ea182a502c13f0585277e2ab82e10bf5276e2988a84874b0e9457349458c56244c4a249d387b6039c2f4841493770b742b285fa936f14ac26d89029353039c3644789804a278a04dc09b04aa1b221ccc399074a166233ac37d082118064af87c28b2f165c23141ad850606b413e450d8baa23a424a42b3810a01fc19e8368804b0acc23e847b0d9200945028a1700ca11e428642b38fd20094159841d0fba1f642d8c937138d0ace2548477057906be0aa8a1282e3148c2494025804a1efa059c33d07cd009601287e9010601fc0b8806100c601942e185c70166009423c847b070210443e887cf07921fa423b87dd08fa1b2402681d10fc217242de804b0bb21c4c591833d07ce02540558afd047a1f2416182eb05a505c614282a305561f1c3e1813982ce13d40dc402580ca018c030817115fa01342d8848702da06bc3f487d908fe1f744e3871312660acc09c828507121c4431587190dc6255424286c9010e02cc2e385c30b7a0f9c0508095012600944c387d10f9e180429984230be5180649985c908ce0f24360823d0f92180425983eb02de111c4dd82828c031e1c03a87490682186431c8a4b0fa906be3ec87e90b6211fc3ee89c70e321b8c38986d70566119c042808300fe0cc4248849506c6147429581550fca1f0c4d485aa82e31f643f485b108fe1f744e3871112261c4c36b8485090e1b2415985c70b7a119c042808301560f9c198849106c6147429587d50f9e1f942d585490ada274a09cc7d90fd211fc3ee89c70e321b8c38986d7090a121c36485c90b7a119c042808300fe04e43c480ab04d6051c0d189d7092a1f9428e833109ee0da44ef85aa82731f643f4847f0fba271c38c86e3127a1c4c36b871d090a121c364808709f617242e385bd08ce018c030804d00ca2bf40b681af0a5614cc29a87e50c021f0c0ca82a102aa12540a58331037e04e419084b302ea0f9c3e4809304fd04e63a480750c7a1e1c09c81710c4106fe4aa893314fe098a09cc78700ea1d2431e86390c4219d411f81bf02711806041807f09ee06e20d7c7e908fe1f744e387190dc61c4c49986d7090a121c36480870166171c2e185bd08ce1e1c041807f00ea018c030874900ca17cc4eb849113ee055c0a78331071a1f0c0d7816f09660c8430c8639084a1f441f38095082916c615987d908ce1f844e789da85671f643f48085010601fc02684cd09b6134426f87e50fba1f0c23f84830b6218044be85ab097a06dc0d9816d05661852059c06100ca02cc22b449b8e6217e2059c0b30c0226dc3ee849b0fd21f64268851d0862119c2ea87130e221b5c499862b092217cc3e787591421126e042807f08f613c424d835106d126de026854308f2151a300c04d08fe11dc2a245b188fe11dc4db40b3941a18043f285b1099a1fa42e385bd010a020c031806100ca13c427584f70fb21f743e187cf07ce26743df87d50baa121c242856d05561c4c36485ad0dae02ac3088afd0f9a05540598af894ab2c841e04a438d6e0f02300c06514861f6423c847b08fa0e0430086c894871fa43e7843108ce136c29585d50e261c4436b89330c5612443ac85f314231f541c680750e9210a419986a7071201224c5c52b1315283619e87d9141a1f941b185b0941b1fa4198846709b614ac48384908c03171c2e1806100ca28322d8c085010616ac30085b0941b) (ReplayFast.packedGroup 6 0x13c427387c30fca1f7411181750342051c19e84a48e63012c28e80410fb200944b446db80821f642e88025067a012c28e849d094a13c40b187e50d1a253c3f046c9850e27e2354c2550b991a7621b841f08b9098612080a68147028c130466d8cda1662346c521009519b63a387028c6b1f24313c24f0d3916be28e804a897711044a144ad8a9201043ec8025093a1294273813d0fba144c51743e3828e128a025c04b0fd109ae220896a8097018403180650f7e012c4d08afc8137239c2ec404b8096270402087d90136059c2e784ad07c626bc13544ad80821f6404d81670b9e0094256404b80821f6419d809b0b9e00940258167095b13d4251404b80821f642e7833b07aa12b41f38015009602ba256c0410fb20cec04d85cf004a13d425187bf14462cf41c7c72912a22652159c5e30b99026e02087d90b9e1f54012806300c201943e1838f099a12b43ee87e909c21f94159896d067e0d2c3e787bf07022d1c3898711126618ac2f58755083a107c3e885e9013512b626c87e884ef1f543c380750e92077c3df89e5017210fc13a82770b6a090c12288db09610e3e53287e8857b093c513404180821efa11cc2c50c2d06be0e78512810b296c59f404d91ce175a020c0410db61c6402687dd138e1fa2020c2390fda06bc02687dd08d201043f280850c221fa426889d70a461f842ef80250f621f1c2e987cd095a278a042c2390fda258c55e8084835f01043f282390fda018c0308065057a1f343088085071e06bc57e438f937a0af611c87ed00821f944e784ad0faa04a41c785df004a01d403180610e92019415e85cd04922bf40aa8157053612ec213842911aa19f41f2869b15a61fa225dc7d50ada177c2f6872d0e5e1b4c317830f05aa2dd422f44ad8faa018c030806507a61f3c3e88433083e25643f442bd871e01043f282390fda273c2b685df004a019428e8511057a1f1c256837f04921ea2256c02507a60df44e085cc857b01043f487d5091e175438e862f0e2624cc15485330a6a04a403a874902aa292c15e438f939e01043f2804d0fba08e43f687d500ea018c030874900ca174c3f48afd09a21754151815502ae1c4c38e89330c5e292c1c7853312c62354308867d0f9a04a41f2c30f062607d4113438f85461f543f280750e92033c3e681290be6109c15ec30f062623540fa867d044d033e2b685df0c2227b2042c2390fda122c04280830b5e15b44be4041819e174c02087e8819f08e43f685e3009a1f7426787d500c6018403287e90baa1c4c4998041119e107c3e883d30f110106032806300c22bf402687dd099e175438989330a5611a42488b7d0faa01343ee84cf0baa1c4c4998a4b07121c6437184690a56124403a874900921a9c02084af06420cca020c52b009a1f744fb87d5099e175438989330546292c3a480750712235431a804100921a9c31c866d0346053c38d89170e321b8c23484910f0e154c2a8864502420ccc0678321016a05ec259404d891612a415e82390fda018c03080650fd20f943f0838f009a1a340c781890f86137c2568afd1222055423582390fda02140418a1f09261f9428e857309d616aa256c2390fda122c01285d3095a1b242f1824c895b0f5419b8744871f1f543f484ad04721fb4012806300c201943e48627071e12ec38888c90c5623dc13a87c70476174c2f185cd07a61f3c5cd87d08977189c2ec43e58fd2019403180610e62174c57e82a30b8216fc11c87ed0afa177c25688dd067e1f3c2ec8711119218ac47b87c9009a12ec1f286a908aa2e1a47bc38f11bf08f413a46a9804a122c25482bd0d5229fc07384311436027a46ec2390fda15f40128a910fca29e44d1473184721fb42be85df091612a415e802500c6012c3988015002e0f5419b834b0f520f9c2608ae5015e13bc12381928e6308e43f6857d0fd212b4398823b12121f24313838f124a09d204dc419013617323a2c99d07cd1cc650b88de8de70bd44bf469d85fe09ea346c28505560aa415187c30f9a1f1c17a824714a512b60b784ad0f9201363f48997004a08e43f683550fca1fa445987130e221b5c315868d0696013448480b114751a3601282390fda0d5437987e4809b122c25482bd04721fb43ea802500c601840268065067e0d2c3e783f117361a7421887d1078e178420a84110702151c2be89a914ad12b601282390fda05bc1aa87e50c4e0e3c256868d0e3a22cc3f444ad84721fb4313802502de0d543f284ad0b6e1fa445987130e221b5c315869d0de7132c2be87448d3b0cfc1f787ce8c4f0a5c3f444ad82de009411c87ed06aa1f9413982d50fd222cc388862b095a22cc38986d70e8912b62ef857d0c1e132c218833f153e1f3a1aac573125508e6031806100ca1fa41aa8afd0c4e1c4c4aa8239099a134425687dd0f921efc46e823d04ba08e43df84ad0f921fa426f87c3099a189c38888c9010601fc0a3869d036605bc4d5838f81721f3a11cc6270e262554032806300c20d5457e87e90f7e0a8c11c87c302aa1bcc1c787dd00ca018c030835515fa08e43e187e90f7e0a8c39885b5130a26fa398c74900ea1fa4032806300c20d5457e87d50f7e0a8c313871312660e2452586d704721f0c56a863d070e05544aa878704c21b040518a44871f1cc431387130dae0194031806106aa2bf411c87c313ee)) (q (ReplayFast.packedGroup 6 0x56641885d502b2084441588271062042441982d50a9210f42ff8735126608542df85bb0b9e20a426d87c3105e107420f8575104a2bf408d81130829056641381590a3a20c42ea84cd0b7a0844415877d09861304084883305aa16ec4ae8735126617ac533841d104a261c1a6811300950846176883082b320c42ea85d902b2133418a821110560bb64e38400842320c42de84c3098208441d48afd05da0bcc4af8aac85db20c440f82ed11490c5641885d90baa13342d385ab062a09ce41082a90fe10566418882f09b61002084c831021218143018159075609cc33085d5099a1df42d388aa8cc30bbc084815910621c7431782730cc220b41d586030c0a0b5441082ff103e1e5445285cf1052147c4178b690b5909ce28e82730f2b0bbc084815908a220944188827114a17ca330c2730b7616f40848159075e18142888451104a20c441387e90a3a20c42f9c5d90e260e364998a6682b3042408d87cc82130bfc084882f05aa20c43e287570f2a207c3dd87130e321c4438e86d712661b8c464862f0cc220ac45587ed05de20845b985cf105211a429581a3092217cc2f7838d0c7a19a40ac82710966090c12283210c4105660ba817702b11fb640f88310fd30bbc4524661903e1eec38989330cc20424417830306021fa457e45f38e3a18bc3898933150217ca3f4c5bd069a130427388c510511eee3308831021220bc3f4882b0fda22943dd47ed906216f417c82f715fa175426689768fd322bc418466185de20c4084882f114a19843ddc8b30801198610a882f0e2624cc1818afd0b0629cc41641098f760c0c1808afd02121fa4418834d0cc11fa641884cd0b7a1304330c82b09a21002084c1090803173c4144109821209ce17f881e821316ec3038611104e0b5441885bd114a175c389871112661a7c4648273132620b4084827102de052426183ad0f5904262db810884e720c42dd86070c2222942eb871111921c4c499882705aa10042db8273016219844c9882c8cc300942e085bf0b7616f43f4851d0a26144416081c7039e0de402a870b0152027a200c82b08d220c42dd86070c2222942eb87130d3e24cc41387d1105a1b04084c0250f8a1d5c2dd85bd048a1fa428e85330a6a144c28881c706d60dec02a882501d6107c200862307f6042433047e98b7e16ec53385eb14de20923f2c5790c0d1f86088811705851f7603e882e8fb30644261477d823616f426184c10766012a0e5c02501ce037c07285c10b7a0dec1be8afd00aa1c2c0e5877d14ae07a454b43f3889e17f408583f28fab1cd43e8c93313251f3e5ab85128efb00941be80df01ce01543be80688f9b0c0457e47c99226199c2fe85f907f608041cf89888e0f0dac38347c78f3e17b23e1c5eb146e14ac416856b105d1efe0f6816c8f7715ec2bc830315f91ec65a585ea8f170eb4196837e8f13009400680068f0f11a451a47818602183a262c0250b8216f40e684c48eab03e4169474d829e09723a4c5850c111d1e10a858a8e8b045c47747318426010601280408e4f13ec3dd46dd851628e20d1c4cf034514962928a1c825b008409646db89b224fa30ec0350c391ab615089be8d231dcc565468d85322e3231ac47113a9184e2698afe8b5f179c5af44ad806a2ce218ec483152909362e9824c85cf178c51e4277890e1e020a4c57d15c904e62e78afa81030c8c36e407f88f62a0a03ac025001e003400886f880cb0094007800d00221c9a031c97700c300940068011001e1b3202ec81b0312224a025c02512b50106007874c804b1f5402580410fb200943f484f10fca139c3ee84f50f86088c03f8307155a22e438e862f1391012e3f480410fb2012c3e184f50049012e02e80258096147402087d9004a2c6202ec06500c6018403f8afd054201043ec84f109ce1f943ee878b0e22244c02e87ed0a9e2c743ea405d80821f6427887e500ca018c030807f15fa0a8427387dd0faa1e2c38888c90f9a020409c87c9047a05d413a8271021617d438c86e30e2624cc266878700ea1d2402585310a5e298458b893f096a11cc52580490c7a23543568b450d220d1402e82e6827301043ec84f10fca0194031806100fe2bf415087d50f161c4c49980750e920bd43df804b0d1a14c4525852f0fc218f42ef831700821f6427887e500ca018c030807f15fa0a8427387dd0f161c64371871312aa13343c387490c12152459a8b170c4211cc25783410f9d020e2e780b2810301043ec84e703361f340318139032a020431a80410fb213c43f2806500c6018403f8afd0542139c3ee878b0e2223243898955099a1e1c03a874902ea08f413a82710216097c12e808902a20524025852f14c21efc49f89b108e62332040c0410fb213c43f2806500c6018403f8afd0542139c3ee878b0e22244c3f6854f01020b542fd408181060204309831c827301043ec84f10fca0194031806100fe2bf415084e70fba1e2c388862b11921c6437184cd0336004c2e7833d0f9e030c09c82770f92094402087d9004a16bc252813b04fd04e602087d9067a173c27387dd09e21f9403f854b0a9e1f843f685af0bbe12b203fc6db0fd201fc3e182c5054e1f3203fc6db050a01043ec808300fe04e236dc6db137909de0ba827709691b6e36d87c90fd201043ec85d1004a012c2ec851d0e3224f439884cd09ea) (q (ReplayFast.packedGroup 6 0x13c454688a995fe29bc4548ae4951b2a340f4816904aa04f416180f70e890d261a4806a951b0d8c54648a985aa0bac4544a6f85aa2af42fd82eb14dd2dce218800f001a2bf45b986d481f7045c07d4bb7801a1f325dac02503ed03ee07d809e8eeb093c3ba4bb38ae2073452b4bb186f615bc3e14baf859a20ca5d6c90f00a92eae0f4805486ef0ddc0354ba986ee004255ecaad16fe1c444a8891315792e9e4a28690957b2af45d38ba10fb61eac3b981d8974f1f7c3d7877703b12e960f482d297471c2c39086f90e2e1b54465c29511952e6623d847d00712e5e1ec801101ca106a5cac5e1172126164888984971b091c2e641c384aa070c1614b87911229cc4434b4f856e09f25a3c84505b6215a582c185042d284e1d583b70b5923ee429865b1081143e1ec8b05169e2d1c00842bb8bd209dc2068b68850317242f4840d0a1d03e62f488fb081a2da45a7843105760b0c0e381cd0e8a03e41408b8715990a0638b870b0df2006438782810a9e2b1215dc257057601a450948fb8bd223ea5b4c25516d12e1e08c809e970b114c12b80e70b5e2b325bfcaad0bad2dee57f85f8966317a45984b75955a2b12140c03900760a1414682810e412dce1508ac4956f2264443882d102e2adc42044cb87660edc265442f8a4210bc539477d8efa210a5b8c85105b620fa5b6c6470a012da60e782c296cb213c29188529397272c3934b619132214c563881696bf17a413b806b16bb1f0c5a3858c8827104c06147b580e21ed24bdc3a112f52d6e290859a96af025c01c44138232104a5aaca291141104e0888412969f17941bd8b98969b17941bd8b9695bf2b7c42a47d395761f4a18ec061063a1b325a4c0930071165e0948596968f14441078518967b0a3415187f2952b20f4414828d04bd05760ae8144800f001c0c28a9505052ce64048a849663183c2088b2587620caa58ec0db01c62c743a24b218456085a58ecadb00cd2c0e2e5809905052c0613e827b0072062c3c44007801a001c02082828f7320f44208a9d0f712b4e228845315a52bfe57f854f0a9a223a57fc8910ab2225a57dc867108a215c418880315ef02e45184af58bd208340e38a570a320dec2c64af18582106a454c8a11132206c449889d11522112572c8991036224c44e88570a42152c52e416b848e05aa147caad051e215a569c7bb120f0044007800d0e1a1bc429189070f712a261668afc85730ae44c34a798bca0f6c544800c93e7222c4508a79112522a645489f317412b3600683af13e317a41ed89f08e9f1484431401d803a1d3a565c89b0a42227a55ec85317422142176c2ed10552a9e423828d106505ae156816a94d701bc5354a95812e030a549c00d003122a60ba88d2914b2294422828710ad229645288a8950711442088a8187b20f6c0354a7980fa2272537c73712a2105a535c11b0226261c20985e5065529861808303001d291640e8ac710b108562fe85fb1456153c517420d842a083428944179012175a209c4130b8a105a17ac2f512d928f624a8727105a055440b4a398a461ab2022c045113128d60f88aa69447288c42f4a2f90f610f44304a2b913e219421e887e8e2b1c544438471110928a6433843d1101289e44b881911122274417846b0d59288e21e8878919708f446545178f3e186a13fc285051a09fc3b045158a2e170c28a474b8bce1d2a50fc4f1163119d62f283d90ce915760b9855d0961268e00789a2943b14ac4eb4a17846e13b40db442187a61084195841881370f9c050809a940f28a446249f9879210cc1f549d58afa27524f6c93314e5278e333871093ab177c30749cf858a207a10ec7130e3224cc3828a4b163608724e4c115049e270616181e103a126fe09488c507c926f60c28282916f13bc1a588b693630df43e149ab8e62131a4d4c5bb1331268e00680110e1d2676179804b048e0ab4178878904fd16062c0857f0f11265e2ba85770f1119a6334863c93130044006800f0e65261630b860a92ff120c240803892fb064418283a90b86130a4bbc5870b121e224b6c6170c0d0f1644a881d10660f14446496985fe29aa4b1c5611709256e17386090af21e22168c18904fd0b3e16882cf0e89253e07c874483ef07dc20a4943930e07de06f874483b31a6c3948737061a0c3c2f685ef03b207dc0788b00927f24fc3fa82930fe524fe1548297106924ae0af84a2924b216c2f7841f10b9244616482c70e8924262fd85490f9d23de23589930a4610ba1e8c3d11026136444243d189a2137c40a4025804a0f42003c025000d14f6012853c8e9700943a54743804a1d0a007c025001d0036012800c8023009400844f9804a13e225fc025097d23d601288f487bf00941ef4043804a010a477c02511dd232e26c81751196175a473c4eb0aea0d3426448dd804a01040068011001e00f426448db88d213442484055804a10b402a48cd853a22e20b8c46b02e11fb614d8b348fd311ec23e87168f9b00940088af48f87179428847bb804a11442298a068f2b182439882828efb227c16d8854859b00941664745804a0152330c02500222bda2ddc02504fe131c3a284c2880317fc4f98b0c86f3005c1bc81d087531624307415989ca130a084c10910660564388891305aa17f4413843d10450c5627384c285db1564416415982b2208a108c297103d) (ReplayFast.packedGroup 6 0x1c4438e893312aa244c3178a4b00ee2b14488896b0bfa159442782df118217b42f786510d8a109c29b8151043e1a3413189b304c101de488803b099a00cc40982cd10520a842eb871d0c5e1c4c499895110f21e9c3eb876f109e07642f685ef05ba116c2138a330fa900ce20b858f099a01ec03b851d0a7612fc1888033102a20ac04282c910a100ce01d84cd059200ca188c5d306c60f6a03bc07b082e1794266836300ee2054166882b02aa0a842eb8ac50e26152449989551222185435f826301422de42de836513e101de266803b00f6163c488803380661d4c3c887c11022202c25687ee806711a41668b7f155a2dd438987190e221c6c2b185650dae24cc49e86e312261b4c485807700661ad4426882114962b5418846b58bfa0b7c46086450d6a255449986d7006a184c46a87e5104e17bc3edc1550f5703cc13144ad938e0aa44ac87130e221c6c5628429084e24cc48986d30ac61594188c38911f101ee488807b099a20542ea8713126621441c482a70dae254443d87730f561f6c0ec82dd0faa2b54166882a855701544a1407b899a01ec40887c10f221d4c4e381738e261c643888933006a1b8c489838914161f5203dc4cd00f62b1c2eb82ab12221fd203dc911099a1c64371817308d200cc38986d7121624cc256884d0f96184c01a87d480f301e403d8310895b1c6449e803b099a12b41668076895b0a9c26687190dc605cc23480330e261b5c485893312a207642fb82cd0c2600d425687d515f205544134a39801a19824fac397095d27c62d68513040625ee0f381f091971ad41e048a9859a20820facae10bf607d40fe81a08fab110422188c1149623520b9c1730aca2c32399c07b00f20c4a01ac9330dae14cc5be88da806700d401984b280ef1f141508076882f00ec2c784170e66221c40b87d511961c4448988a891970b3c5b048a9911e17e42b2896b0eee1ebc3ef87130e36254436b89330da6184c43e8a4d11f21fa621385330bd51f9646a83c10852049c23047d58e6621f421e886281f317a407c4733882e00ec3998815110a1f443898ac7059e2142399c4cd0fca1cca3e6c7d50bf11cce01d88130ab2105c2668733054e0b3c427473394462b12351c105061d105e399830700761c5426684170fbe1ddc443882d102e1ab415085350a66175c38987110dae24cc3158a3d10c61a8c43e8a4b00921d643c7c6a706651a8e21e887c895b175c38889130e321b8c56284af0bf612b419086a30665105e38a878f082e09b438a87cd0fcb1f4447f47cd8ab21f5c3d3881310520a842eb8ac50e321c4437189130c6a15744bd8ba08f1f20544158a391109105e20b87130dae1e3c40a882b110a1f0e0aa81708f1f105c38c86e30e2624cc38a855913261df640989f510791cce266803b16fe1c4448987190dc61c4c4aa89330dae2af455687330fbe1ebc3bb8887111e214c41688170bde282c16f838915aa055413180f311aa230401388628e67133401d8b7f0e2624cc37c855916ea17a421883d314461c0e3238933146e1fa447846f99326221201dc5e900751b6e20e809a8c3f02ac5bc43a188e612ba1ccc39907421c0c370863487b70f4c05688a8834b05cc0d2403b899a00ec28e84f1059a244427a83db11262274450881b16b2215a2c6c5fd0bf21df42a78b708827104c141440f8e6a0dac32384fe881707b42a143db955a2e3a1eccb4711410dde02a898682c30c0c17f8301001a058213fc38113e1085e06f82d282c30b54180830302c108361bb8a8282c31d8403a87cd0cc2232c57e40fb88a21f9207cc2550586085c072800e80770d8c26684f10db611e40b0827f00760f6438783db01f62d3407c820d0236268a1ecc3d90f1d09fe13f8b4d081603e616680f88817083408d8bb682c311e412a8277039e29bc1bd8a5702c21d142c680df041a2da213fc27f07b20f6c38b427f8f1e03ec38b403b859a1b6c23c84f1099a00ec5a68b5d080a0df407c820d023601d4566800f0032153c27a8b7281f32d345ae837d0816101407c403b8c3e1b6c23c84f1099a175c01d83d907b62d7c1bd840f0df209fa01dc4f1099a175c36d847906c61e3c07d803b151a09fe38582a109ea1b5201dc47916be0dec25285c114de1c2c0338069007200ec13f461f8db611e427883630e22244c39987c307b20f6c5af837b081e187c37cc1cf16d2295c106858c8c3f0f641ed8b5f06f6172c0a384cd0e1601a401c86f9003216342a78a570bf604f416a81ad05c6187a3e1c36309e21b6c399847901f61f0c546c161176903ee12b80e70e1229fc20d8af5041a0dec3a280fb00191f0e1b1878f00d601a42c68a57038e2ed2399c4790e6612923c7c37d065e1f0c1da8b5c8e67170453785bf0e22244c3c7873294df09dc0e7814506f6295c109858c8f1f1c4c49986bf14fd1cce399837b00d61e3c3e1473396ba0df403380690df200642a7873313a2116236dc6db09e222845d7889b113e27b426687130bae0a8427a881c8db70b3436d48a980aa0f9a36dc4f50db51fa620e836b08211b6e2788aff099a22a453784670b9211f436d80e70e120b0c4878431037607445bd820b0e6e25443f4889d085e22623f4cac5082e0a1413d46db8db61fa2384c0e7175a29fa36dc47d08f617242338b9900321be401d86d505061b6c3844a6f899a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2e14d89be8e87137c04246b589322962327c5e3133d0ab61a1864e848f0ab412344cf899e1ad238bc06d1391168e2688a0a837f00440df4407880e168a1a4ca8106911c3e2f48b968abb11c42ae470989b628720f1c5e503c507de2c281f6841b1784106431588ee0c5237bc4870e951bc62f38b688da30964452437980e20de21c2c5d302110dce1c28372804b07b401246bf887e048c22f46ad8aa2230230fc2dd0aca17fa28ac43d14bd0fa61e689c2876b0d0441b439b9696231203ec87910f601f44414393962607620b8c4d302e10dde16a86dc866b003437843259112153c44642f5801e2a4a177c00d0669091e123899d16010a26144883085970ec41c042bb90c623843ff42b9876a0ec4197806a850301bc036858a84ef11c451041e386f6078a121c2f50c1d06fe006800f16a21bc203dc4f100f5052e2f083030592019a07dc53f09f2037c1bb407b806601ec0a587bb01f6184417340fb829600cc03d87bb01f60b3442b888b1132148c26688310bda1ca452d84f7103503ee07d85a505cd03ee0e6857b06022ecc140851480f700cc0df80330bc22e440a580330bc20c041818bb700f603ea01dc37b00750406166883080f70d8c019814b0bc22e4c422888b1126219c03d823d059620c203dc5e106020c0c5db85a507a601ec44c839305aa2e4c15c852308d2107451b87b10e521cbc1e586850d1618bc1668857108a1f9c3bf8831114a28c4065830f04be022408088e480f70dec13b807a83bb174c30f41bf85de2e520a5c0330576077438a814b037e221442f87d70ede18442f084cd0baa1c4c38c87110dc6232431582ef09ee204c192843108a2114c121883d049e0fa2121c55d052a05d41214325941a18342a4877c837f00cc2f082bb0c22133427b81bf0e26175c1668809141a093c07d845307d106fe3e8814b83ba00cc15d8863110e1c542c785f5099a13dc162888f0baa1c4c36b88170c261c4431587190dc624f43bb87df105a28f415081550d5a06fc0a5853311aa012437b86a706660c9419089010ad212ba122c2ef1399090e25981df16460fb4121824507350fa617f895b0f290aee16682ba873702f430e4335801e004437842bb899a0774019839b09ee2dfc38987110c560fa421882bb12661afc3b787d710f217bc21384290bda14a431e86a5066a0b9c56943e9899a13dc01985e103ba0fa42bc81611721198611e809a87370b341cd45a388122eb21cdc5a30862077438a858f099a198438987190e221c6c49986e30c561b4c27b82bb0862264c3b787d7110a213c43c85ed0a520e6c3fd42bb955a1b5c38a8887111e20b43ef877710a6205c4318a3d0c2602140aa87590a660aea2d1c2cd0b4501e603c87ca8b4713dc01985a303ba13341f4c969156e2dfc38888c90e321b8c3898aad0e2a1afc442881310be20a441e823d07d11afe5508b7e8a1f143c4314661899a1752287c85310fa1ffc42083db8252006a0eec91103ba12fc06f80330ada14ec28e82cd0bc213341e9842d0556231c20c8453170a0df40fb806515fa003c37884f7010a19820fbc301082e01a20eec91109ee0f4c16680330bc213345bf8aad07b61c4c02a81f712aa2e14287845303ba1c2c37886bf0da9143e242837d0a1d1afe015876887b700cc2b68adb038e234452b851506f60a0416a830105fe0c0c0068ba2850317841408b9085970b2c2e9805307b51ad637187050aa62c340f9859a8d23252c5d0452581ce01aa0b9c851053a20aa019c911006500ee0f182aa806705cc019889f00762234295889513e6216416688331322233203ec07d10fd05ce4888172895b0a344da4145839e05120b9c033007627cc266817311122214427854f14462b1415487fa88c314bc21385ea82e713340b9889110a221ec51785d50a561c4c388893312260e242f585f9097617f421384290aae0b7c348417380fa215443f84cd0baa01f43d9877b0fc613340b984ad10010b2e165874488b701f4432403389ee244401942bb837e29b2019c03b0066207415d8431111a225423488a10f061fac2c784cd10b2116c52286d10e261c6436b86e30c26220c402839b92b204a4213842908c6235435b83c1073627d215dc911006600ec446845b0e52264c44d85e5055614ec13b86bf14fe261c15d870e88b700ec019888d1142254427b8a4488b3004422c431181e20f9215dc0e503b900ce27b803280ef01dc292407b80f6106a0eec48717620772155c5e5055509de2f2848506fa2ec45d98b9683bb121c5d9800e806700cc01d888b057600cc0ee851d103600ec44588930a7612fc18882771061054635b815083bb00cc01d888b03ba0aee5148893113215643e6427795de27da0eec911007600cc166881b111620c40aa8b1f04ee093c22d87b503ba115c08d811905762a1a0eec61506f615bc1e18a130a2a077451a445b849e0f4c2f2845b059211842b78571176e1a36072890f06ed118620b8717090a26c222dc5e505fa0bec5db837b0ade2bc428a4417890e09543a14365820a1182164c2570e1109de42b87e70f6e1dfc42283d90d921a140ec421f8092235435c821e84c3158c1a184ae843f23041e089d882a323041e0812308c101ee13b80e70e2d01de45e8388806700ec0198813110a1e9c3eb841709f6163c2668879059a20a415085d70e26) (ReplayFast.packedGroup 6 0x226444e8881111611ac28f81dd1146224c2a587030e0216641dd82b3083a10441b58092856711ac318898b0e561bb41b988f083c70f4c20a89d3015f037c05741dd913a0f4c2f0896f0c9e15242c38bb701ca105420d841d06d618c437388f080ff0774451807f0f3e107448141dd80fe1e7c20e80770d1a240c47a8b3d16d5070630681bd858e185a03fc07707a61784208841513a60dac072807f0b7a193c1d88b25037a1d1c4c241bd8a920f4c2f0896f03c6004400784cd1355024e27f86e70f8d01fe1e985e100ee105406f841113a602bc592864e80ef0b3404987bb060201dc0de840704ae01fa0dec0930f760c0444e889900ee0cf42e783d3037a06ec2488257042e224c238854b085d024e488809303ba015403b845308a226d4389893312860c040e088fb00ff101402a833d0b9e0c0448587910fba0d7403f41dd85fe24ea049c093058a0f4c03b85cf0126092410b833d03ba1e945bc80a108a611442f08617056611644c480d100ca1ed403a8297025222ec4a9801a856709241808795127e1764159871b122e143a159c93f136a1c4c38d8933122e29cc43f8865100221541ed8842842f11dc159409380ee173c2f083d3067a2de407a84190826085c229845106020e9c248825701261814296882d0b122102302c9470f2914b6296882f1086162659e86608a5b27b438985d5115e1764455828d107d12462e7833d016d0e9e30b83a6882711442928380874f173c19e85e1060206f41078608842f139c10b41bd91f602da03bc2cd082620c444c888b113a219c44087bb074e15242c488a3112601dc3e886df0e020e84586852d139623dc19981bd0cf21a9a1d3c3a70f75104e229845107ea23b42a484130a4a1164006800f05de006438684db0cda267c56983bb06e70204357837288270b3447685890c0a12442094791881201542f081c307c11246451879f083a24ec48888a71405104e476820f0c0a23ec476858911461c542f0860508a611442098331066e108403482551222124438985d716fe001c45344918f3e1b5c4998491170d104e476858911460f4c05b85e1041e18142e082c3081a16f42c487150f3e114c22887310a921754389871912661b8c3f78791095e0cfc1978069152e051c17189d7082620f23c8c8850fa21e4205bc0b716f123a64748980938723a44b649bf8b7a26024b6c34b065d23d641784db105123b62298451074e1494006800f05de006438684db0a3e2992474c481090601a23f7c82d14e620ba057c0af16f10e9e18083a7139906c627781b085ef25b417b860e81b719d420a80db097e2c7221dc0b9052e2cdc3228343087500ee2c1837b11e600ea301c2ff0c051be61dc89e08c071784136824f12d2243c2bd857901ca1ed22a2c61111d90ea60078aa2869f23a446d42f98df2223a101c4510bc21d142a280df0b56169c20c860307020b0c101852483d71f342d541b9846606e40f585aa83c7161c1a788f50fdd01862f0857d0c0e275423f805503c60ea430b82f900c1085e23b82170656150a4dac93f0bb10ea62c483a90c0e0bdc30b476d8c221db2336c51f0cd926c6228845300c10d3e240834f00210f8618083e100d126ae4cf870c874f244430b41ed80d6039c20d83a7075a13240c9823303da16aa346c5e112de09b44b482ff049e161c34687b4933f0bbc5db88f10dd31ba42ea499d8b9e11dc2a14987842e120c10649839132148c44543e184ae101a0a5c1290ff5031e1e9801504ae039c0a580c713a60f8404f40c586060394062493b849e101a475c3050c1d1c3e12888ea8a4b1144229801080770f4c2f084510b060dec01d841b090a1492385c70f03ee0f4c2f0870b15fa1214228858300751f060068011006d1c3e037870e8e1707dc2f087c10e162bf4073893a8d1302e4344493b88a224ea4bec57311b925be18083a892b7064426448ef80da019c12b89c09187260c007420987660edc26042058412081426146dd90520ae642f883d0dba1fea097c1c70a76144a08ecadd1119032e426883b0196209a025c2b9009623bc26140c5818a04bc08e434f869e230a4a5c829047a20f23f7c9ab06390ae626387310981085e1d883ad0981079e1d887ef0836039c48082b881f309542f480f90586079c10b48fb8bd223ea280c4710a01250e008800f001a0064539870c921711ec23e80688a8712743ee8542920311ec23e806a91f7095c4b7427f802a09fa47ccb430f99234623c81c70a7a1462452c8c51121116e22d886091372bfc2fd47df859a1f323eec4a303d612723d7c82b10661f7441447778eee1ebc3ef88d6836f1dbc3d387d711ad06161168185036d1fbe23e86a88fd7148c41647e582da06623f1c7e316e217f23f1ca5f11f51f360f682d28f6707dc0078a610f651f06229814a8f6b010400887890ec21dd451d43a186820e822d7c3030f650cd619a87b305de07de0fb825701ce16ba3d9c0e50de21c3a19ac30114c20c0c00883348e1f01b4229814b06fa1c3a0fbc5e90b0a07340fb848506fa146a262c863098a26223c8c88f00ea1316180858509891df62fe85f905aa152420b47698c8627aa22dc45b10bd06660dc81b5040a06623a4c479161518ee17b87488ac3158431d447588ea2d1210ac5f504291c5e08d87168ea716244be405189a6014210fcabb043d)) (q (ReplayFast.packedGroup 6 0x31600d80b70ada2a2400d85e10ef21d84308828d0bb21c4446485e101a20ddc30440b7803618442f0863a8127114c2288431003600f4003856d00c61eec29288dd08b201941a880d1001e1f0446e8075055204a42ec87130e361c7436b86d30c5e118c1dc836906620cf417788db0a3a0d8410c831280c707dc003404387a2175a003c2cd1222010c00383d30bc2018c59283dd0821018e0218337067a0cc400d8007007a25a4049841d00aa03e406282d50602018c05b8afa80c725a400d83d30bc2018c46e848303d903162f0860e8127001c4b48043067a0cc400d803d07a6178420889d30656261c04982d5016e2204418886710ae200c42286d1019502de38a88a7136a1c4c388871b0dae24cc46489170dba0be426887b90e4e1434416850f04b60aea049c3d3166101e62ec817300f2271c414407b8126106a03cc9c7132a1fea021c0070036178403c8545008501e600d803d0bc2173c07d81e317561282021c07b000e006c03c842d00aa180c06380430af2031407140438036001c03c80550c06031c03d80f900aa10b420e803d01c60f0c084804306d20d3405b828f1062222c4c1884511261a1c40d4109846607aa03cc07b000e0f4c2f08411082a03945d482cb0bc2006c01e800700f6078c2e085bd07a6105406f80e513a610444b480630c1e038c16a810905820f0c10683ad0da21d141b481d3008608cc0ae85ab02de14740bf80791102219c42b8803108a032e094823d0d1101e64da87130e221c6c38e86d71266232448b862f0572032c00e8429084e0be447e88db06420ccc3538079009105fe0bf886710ae200c57b884482ff263c4da40f98bc20c0c30740e380220ea205bc937136901ee003801b0af617843c0403d89d601ea003c45108a6001c006803d002600541f0403d88a209fc003c2cd08a6114400d800706620cf401e87bb120e0bbc26684d112fa01d201ec007066e1784034803d00aa102418081c2807b006c2bd8007067a178401e876d0c2208bc03d8a710b5100f601e8006815f0c140c58251050500f62f08421003615ec06f87cd05a608ac1b0400788a61144218801b07a6178400387bb0a4a11640078afd0e1a00f43e080b705de173c2788369077203441c089950e361b4c22e841d015e106205bcafd0a46268406840078036001c2e784f112161f7402a80b6800f006c0038055045610142bd83d30602101c3c885c913860cbc012807b06b216aa003c01b0af6178400386110ec9001e05b85c103de006c229845108620f4c3d280e3000e1dfc3f388991062222c433898310ae224c40189930e521b64342868b0c5a27dc3f6881b03be211436482d9153e053c30e400780360f4c2288453016e038c03d87a5060217042bd84310bc2001c48782c303921d04105820305060ee41b382b5136a0664389871b07a224cc3698ab7132621e43fd89ad109d001e3d28301016e1704229845101f2001c5a740f981be0f4c00d845108a602dc0718715060215ec0f789b50e261c6438889330dc623240cb806903920b4c07c81d302de05fc1e881bd05f217bc55b84b101e62ce42ad87d10a4e2a740db882910be0b644274197856a103400d807b060216f42bd83d3002e0cbc1ac835f0372065c06f8745057e2c820dcc1b90fc9038e2de857b037e2a4419680e2837b0f445bf871312aa2adc3e8894b15290636291888e81c725b41aa818d00d101de1168b04803701dc00d81f70379018626f8818803701dc01d80770b5e006a025c1b3036a08c415a401b80360cf4071804b066e0cc403b88a303ee1ecc19a807503822eda025c33700ee0f4c03089d508fe15f44638a6b00960d5c18e40e380ee006c198833d066e038c451845308a207dc3d983350f7601d40e0c0190a560d3c2ea40e388a6114423f857d063a26c4366835711d1006e16680e300ee006c0dec03b0b5e003200dc077037a006c03080e300aa074c20e803b0f6616bc068870b176e116403a80110f6a26244ca82a3047a1a5401680190d8e02e438987190e221c6c26a89330e0a232431586d31496238446f8b3705aa24bc0ba81c108762a942a4867b0b3a0c2c11240e383ee01da00dc2cd07a617840de841500ee09a400d80e314f1006e1e985e1037a105403b81e304d2173c2088675118e13ec15580e50c9e1ed43d981cb098a0cd40e98bb708b203442a4857d123e0a5c01680190d8e136c295801b132a01d40fc843f0e261c6449984cf14962a92134c58505ed084636888a71061079e27a892a83bf0c144de41dd967a08443f841bf863a1b341ae89be837b114c228843100ee17840fb87b30f761494020800d1312116401e80190d8e1a540a4801b083a10b402a840511a226dc19a401b80ee07dc03a88af0e36245c388862b11921ecc3da81bd0e16174c00d829701a106f603b81f700ea22bc38d89170e2218ac46487130f6a0a3400d85cf037e186a00dcb79014203444f28a9f00360f3419481df06860484472411389ce11dc3ee4093875a0cb4134407f8502044c3074077859a01dc03f81bd01260cf42e783d30bc2090c12782ff0b9a079c2c582c9121506f603b807f018e07740de40c78026031a0eec33d0b9e0f4c2f089010d520d220dec07700fe17842e7833d03c6024c02a864f0e8e06f43054093867a139c4ce407f80ee0f4c2f083f500fe) (q (ReplayFast.packedGroup 6 0x13ac31480c900721e842a4857305e629a41978a2d0bb2260a064c79f09d618a40cf8a9109921e842e185c9032209e45ab89c080570bcc3cf80c90ae629a42a4851d022e03fc01582b116ca260c1578329063a0a142ec8b630e221c6c1c88913122e17ec2fc82d505ba11341778331016226e2064c51d0f3e045c12981890192120c240803905fa0a0a08bc02b0562062447384eb001a067c11685a90c2a05cc3a9402b8312239c12984eb14a60b4408b800d033e081c0c2802b06b616aa0c6c18d1109048644385270a521f5c3b7879f0b1e293402486390d7204841e08397124627e40e541218fae1e9c443845d08c6107c09081c1000e29a44b189d0865b0cb443c43318662221c29a8776866314a429181b6865f10f4511832d8a4621f2195c44f14210bce431852310bd0bc617882f300190a7e134831d054a2d94134831d053e0b14194c7eb10510c763ff85230ff50c6627583c30b4d0916308857304890c2e394872312a2244c2ec85fd10ea10dc4404305860a0444009430596ae044400a430392d6158c5bb427b8b7609ea180c2db02a50be6225860082d304ec0b4406788f6019a17bc5b5095609d217ac91314f50bbe0c4825305050b9e01a85a311ad0b2e16f8a488593155c16e85fa858f0a745a942c18886041422f42bb907a136c42140d78072035c04f42b98b6a11d203fc11500fd07de23881f6856b03844774231849e08c20f5c57d03d5094e45b80aa81d30f5412940ab84a203a2033c0ab00cd037606e806681af035c03340e181c2019a073c0e700cd027604e806684a70f5c0334095812a019a074c25300cd021e0438066802b00540744013802603a2061c013018503ee2ef807100da05cc07d42b39222212a126c24d0f52019a155c9950ff905b612a816c852f10cc14b8a2a853309245124297800e21ca148c5e711690a3e11e8a1483df20ec0f78836850f29a42f6427f81ea06e20c5c299118a062c39440c18d7a065a04fc09f00cd00e6060803884d3205c291881284af208c558843d000e20ca0d9c47d02d1069e1db817282db095c033409787660464006407b831213b413481a704fe0a0c08482cd03620a1403d897f0182265c26480970906170c4e0890f045a05b41af81b280f7069c14180b11142131c261833f033e044408c886917060f1c1e48877148201ea13fc18911ce0bf417d800c836306242768a5305a2045c2dd89970906062427684c911ce0034116818503620d6c3df85aa84d313b40c484810696131a12dc56f0ae20032125cb290bd5091e303860905ce046c006423587d60fbc219879884670ac44a042318bce0bec5c5422f8a9e086a115c6bf08ba03541ca824a841b0c0c180800c815302a4033420388e62b22100c3d707aa019c2df85c703cf0cf40f341b5801a064c265406b88fe1e2c0da40698a9a2272033c06700d601a400641b58a1213020d2c911034a147408488471142216414989910bb222820d2c56b09da06942d48109108e22843c288590526086444188b10e3a18bc1898129100906964888614821306242768108833f15dc2ba800c82170d34548410988fe2cba05dc00710b502b6056874480cb107c49c404190b2001c425403f8bf208042fe402d89ea2c6200cc3c907f900462958a66801f1c444648175052a1c6437184d9096216d413a8271021611cc25a8b17127a02e405d861d0c3200fc0d2400d976e00643898933005a268c0038011001e003418c402d92220194008800f001a1e240208109005901d61e4844701de0fac1938374805b01d44a88bb7122201940078011001a1b1c34a802d1512054e14e81d882130b5416d87210eea0a0a03ac019176d00f620f8a00806f0b6c143823d072500662ec8019007a019200cc5d5099a0a14008800f001a00dc020801900ea22bc26c810912421b5200cc4cd050a0044007800d006e1e2402082030daa285c0da8019033e054c57e828d05a21c82101c011001e0034561829515fa091c390403d8022003c00685d911620a9c14e803d0e4107e62a78a2d115d07de1b7855b09fd07be21e8433108e001c41c41ed8e4a2cfa0f5c5df13dd072e53480070381072642e841f10b5070e1d78186838321b42918870837f20e416d884a837b00941f341b9921e1d520ccc65b103d065e05c8b9a8317055426e852b0e49061e08c817282ff1c4c39a85ff11422a9c2ec417388aa001c22b4161913a224c46988988067001c019415d90e621fc5cd886482b3116c43440a385460904051410980220bd201ec789008200f207dc58511d503e62748b3a81c7149c294863c81b72b4425240d1847a0402065c5170e25031e29f85aa818b11dc27284c0816f1b0447f406181262274030888881270a44596881a80c711dc0ac404b90f6135443f403d95fa246451c403b80621962015c4ef030d006e43e8879104e2c9c40840078036001c2b6803d005610b402a84bf00761844063403b859a00ac00d800700c6024c01e8055003615b421684bf15b6178401d85af11ba01043e0860f02c208cc5d281b280570b340038093003615b4015861115d100ae1e98007118e018c2f08093003615b406d8bb715fa019414e8a790cea003c01589290e26255412e8147006e010401e88dd0556180c307804b02c1024e003845108a6024c05b87bb018a2622063c2350b51) (ReplayFast.packedGroup 6 0xcf4074816312f1079e2e7847d03cd0ca641d8845000e20e40f787f3083e256441a8931132a273a186c0070fe620e41868845132a271c40f883d067a0a4a14cc5d305310bce2e7832905e505ee2348961033e05ea186c93110750b5e38b8a0505050a4e2e888ac82f305e416b8270844316540e5810382060c32099c22109620d640998b8883af13642eb410382060c4a044c293047a1c4c4aa825f0e3a18bc38888c903ae12b4545835901122c22160c29305b6249c359865a82a321ec1c78a66829b1c6c369871112260b02000c3e90ca2197c2f7872d0da61c8c33387290d0a17f416f803f0726000411f80d504be09741ff80a7029a05421c9c5ef0e46199c2fe82df007e0fa41b4865f07260ff404587930482035208fc11f05be1a42076c5e711a1022e04580ec87d30be401f836e87bf248c1b388ca87870efc02486b886bf0bfc20b427786be1a4a0f9c1f310fd04b629086eb0e5204b413b439d81ee0c12129c5e3133505661588253031226a205dc85f10ca056400880ba800b00143534399858a212a1cac42906350b462aa836e852f01c4036817282f70da4337817a83c31d140f082d084df1aac1b44099813229420f9c29710c90796240896c82a32a3c1c1839506ae0542063c053018e07941ef416782ce13d4576419d89e22bb209bc4d5026e11c42a783990bf21cdc39a86e10c8e12bc1ce8276826f13541f489dd0dd213540f983c3021e0da4337854f0a0217b4394872b0dc2254438289c50bae166c1378137033a05ea1f4c4d515cd0f0e2a78ab483e711c42a781f30e7218cc3b881fb07862d6a0f9c54f0e0a1b8c2cd81f31389020e100808287c3023c2f643dd811e17aa034c06911310f6e4c9888a87af2cf452343cf8a52149c1a843c59102219c5aa8433000e21d21e1cb6d0e010a26404881b051221121e0c5b50e22232414a800f057229f41b443bb86e60d4218dc36706a10b3e167831a826b0b3c09a4301859e18da017c02f059e0c020e5c02f059e072a173c2cf005e0b9a1dbc2cf005e2baa007c02f059e003a0a9c2cf005e054a03ac2cf005e01d201bc02f059e00da071c2cf01c500ee167803a876300bc1f44151805e0b3c0a8421f805e087a1d6c2cf005e1f520ecc2cf005e07621d4c02f08dd087601782cf04390e9e01782cf12c50e5e01782cf0f9103be01782cf01dd0e4e01783ce80a30b3c0178050857300bc15c4381859e18721bbc2cf0d950016017800486eb00bc3104373805e18621b7c02f059e23021b4c02f059e19221b3c2cf005e19121b0c02f059e18921afc02f059e18fa02fc02f059e017a1aec2cf0c450d6e167864080930b3c0244359859e18f21abc2cf11a90d461678638869f0b3c0178560808321340208848869b193439685ee82e3206c44588991306224c45f81708687146c1d787968063176c049881916662222015c02b14cd00be1a187b70f1a0aa43d1802f006204a437f85d8869311e429c8a1e868724443cd4335838e03643a24331919e21b2197c2cd10490b3e16787e6865b019c1f3431d81ba1d12167c2cf12221f2c18e85d8859f0b3c3e582a90f790b3e16787c505461ef2116c47f04590ca619c816c863b2534399429988fe0a6218dc5ef084a108c32042fd8792212204dc5cf078e0cf404d413583b619a4246813482730594576407b80160032019c911113e2164019807b111a0cf445089910bb222bc14e82a7078901ee01988591142264403d4033913e2b2c295888d08f22164295888d0a3a228409c802d163220742668033054e2a6c50042f38b9208ec47141e983d2253a177c5e702da1732148c47f05210b462898ac10a310a7e2f1807100da05cc4b742798a42299a134c41f109501ee183848b0baa271c4588a4509b62254423807b113d0106219843d008108b6277895e843315542248ac480cf11f403342078bc60b0a0ffc64707f209da0e5c5530d59027604e8488825b0fdc2f8408f8056260a02bc313043216b2015c32d063a00ac53480070382107c4888b6512b210e40158a69000e070420f812d12222d9439f808f0f3e163c154812912b2176421a871b0e3a0cc4369862f00ae11945198a54825b00ac5348007038210942f7872912a2072a015c32d005624445b281cb0e22244c4dd87131266023c13589a50259072e4888b650bb20aa418e419f896607fc257418d85be1a8a0c2c9750bdd04b65258330805706344c1832d00562a7448882f316ca22c438889130e2624cc3398a69000e24340e0411788522802047c5330a4e221a01cc4ed03121322015c79f0a3a13ac01582f30072023c03885750632042c1e185ab13060a7c3cf832d0bb21c44489811714d218444bd41178bea257430a82d506362afa047c117011d048649389d0822f1e7c1a584eb0f4215cc534898305e61524015829f0bb21c4448989d10659023e3cf84eb011e045c0cf895b0019045e3cf84eb0c520bcc015829f05fa0ad42e185e90bc613040e08a690a92260c2ec8915043503264bd85aa811f0cfc179802b053e09a418e832d13061764388871b12a2244c31589170da627e400e81c1000e29a41978a4d07e20fac09087d30062023c2d983cb0a6a14cc26f812d00921e3c286403985e600ac14f8039067e260c05885d917061c441e4862b03820fc4003832f14d100e6015829f0f3e)))) (q (q (ReplayFast.packedGroup 6 0x1de0e682fb00ed06fe00380088297052c42741979092065c3fa41af8a3a0dac1254183873a27020bfc0fd05a504f609f839d040d044e3be8b7a800317bc24d89fd0e46158c093891300020c242fe411182460b7c18740cd86e20db41dd405b86ae290a004c8751222212c166882516c621d4488884b059a209414e80cd10e2016c4368b5310e6179c00485f50c2a21ac3b38429084e0b0441c821d02261c4c38889511266244c0ec85ed0712269416e851d06a20eb41b38ac50ac61524437847f01c7042406cc00b025e07c427585a8819b0b344128911109621d4004886b0ece029e14e8b630bb22a1421484270e222544294891303b20d5c4d282dd0305016e2e7805b1222212c43a800910d6179c23c80a7116a20e40df82c104c9029e004834910e6153c11a409b890e06ba04cc38104820aa2004c009065d016e06680e8801321dc02d8871001224444258875053a026438989330bda1474053886d16a621cc2b6809b10de11fc27581eb0f16130204dc86b1222212c43880990e2624cc52587670bde109c436838906b619fc1ac86a50bda147438e862f0dae026c06c874b0fed036e120837481b321b40aa8af9027a0cca053c25908f2173c19e802d01b5026e43a828909a20444407405b8132244442581c110de21d414e886b0ece1c4c38e89330c5e17bc2f68a4b14e6109c294835b0cfe016c26c817f07c9016e4358911109621d438989330bde109c3b38a4b0bda14a41ad867f01c6194c1e7868f038221bc06c841d14e61c74317871b0da61c6437189550e2211c414e809b038a09741318241014e04a454583e50aba0ba402d810f043d071638989330bda29cc439851d01b221b40a3819c813721b4488884b10ea0a7411e809b0c85036643a84d1132624d406c41c189f624444258875053a02b40e08a848307060c220836e83071c4c388893312260d3c2fc4149896212d42398344828b0ef4588411190da11e401640d990ea09342eb40cd90ea09342ec8713126617b400488710b8e14740e08521143e21ca004c875049a17643898933019a00242f38487039e29842c187ce819b002416a85e7090e21dc0e780990e261c44499891312110266126821c801321d4066886d001221bc268824d0bae1c6437187130dae02642f384870222183c2a4856d161a21cc0b781a3028e0362088c0cd10da0024437887710ea134412685d70e22244c435826b0e321b8c38989330ece0e2452582e708861df2066c5e7090e005c37880f70a7a078204cc6f1022a004e07b80128013121c00b80cd0bbe15f404c89d500120d0c09f81c50292130c3c5831503d61eb42a3409985aa03342be80990f1623ca04cc0cd013220e42be848710ea0524260816f0306133440782950bba1c444648271047a0cba066c487002e21ac43a8877019a0b5412685d906161c444a88913119217ec2fe894908862c3c177824d05aa21d443587670ba6173c412886d0712054c52587e910960d5c175836f107208f453e40cd90ee033441c887510d61d9c12685d90e261c444998913082e1df453d85490ad611042fd88730bda17bc170852f0a620e52066c5e704a2294420b81cf063902663fb886b028a109c21480cd048a21cc12a8825049e0bfc4cc880f049a21d40888767066221b410b809901d10cc62ec871312aa24cc1c4815506a2028c1d48708828b21d4066824510e609342ec8713126602b419840cd849a21d449c81110862216c43a82cd104a0bfc12785f5148209342ec87110c561c4c4aa893310d61d9c2148427019a02c408c83ed12ee0f1c2db83cd079618242f6821704ba0edc30b81c10212203a066c1110862216c43a82cd104a0bfc127824d0bb21c44315871312aa24cc36b8a51050603a40c4880f042e21b40aa89e9019a051210bc5cf042d08762ec88748223178c4cd89690ae60444313818f862e185a088c87512d215cc4398189101e138412785e312de161c00682ff13aa063c4e0811104fa0a142ee80ff10e2152443587670a42087218ec7e10b0104e627a813885af093c159c39d05850aa61e686c0851f08f45b741c7839a071c19a800d06f20c72144c87509b2137c43780ad10d909561838398849b093443a87f705520e62126c82510ea0a741594235815a21ba0f4c5d30499078e2f182ff049e15e40d38187022a0b5a0bfc1290fed04f643a886d08da1254190849310b60f2c43587f70546176c388862b046a1d642188aab038204f42958872828b0e2443a87670e3e09744c985ef150a1c242db823d047e21c41c8887310720d441b98113092a0c8442d83eb08622aac09ec56d12d1044e43a84df09a2203c084886e81b309540a240ad89ce11dc05685cf067a25e458c81e9037901562188aab0bd201540f140ad81b202b410085cf067a044c2738979071e05a418a8477098e051c58c851d0512152419f813d06520f4c5428aa9051e20c209ec3c7161e00cc2fc87370c5a25441f585d910cd036605682010b9e0cf408984e712f20e3c0b483150a92293c09e80e90b96171423b8b190a3a13e41aa88c3161e036416182d50c3605fa056c5cb015a139c10085cf067a044c4bc838f02d2293c09e80e90b8a0adc17882830fc2030a13dc5d913ce27e2056c4e708ee09ec2e7833d0226139c4bc8477163206240c7816901d202b40de438f8ba2) (q (ReplayFast.packedGroup 6 0xb0c17f807e8087010428e802b0692010c035807f932201b6458883d138e20fa035c0410a3a0d242b68007001213ec127896905fe2e7c07d84310b4a01ac2f687290c5a25442ec828504fa02c4557885f138e1aea035c2ff049e025c04e404380821474015856d0bbe001c004829f00861304035833f11e601b410688dd0c1e0464218807f049e02764d7827c80ff0c1c03f898d14ea217441b838d120901fe0e480e907920fac14c864b04222592036c56d0215010e2b685df09da16945cf8607048e182408d83af11e606d2020c53b0692222c03f804108ce11a444980070012177c2b6802b15520f14021806d049207a203fc007001201c61e4886680831474015800715521ec411d80091102299c39686d30e46199c394862d097e03ac29d856d0bbe13ec43383c5002a010c1fe80d30122010417f8207059a142c036889308ba0fac1c18341045501b61838070808314740038aa90f620344422402b8056033c42b402b8692001c01580cf109e09a402085b110a101060678041000e033c00482fd0ada177c23f812f00da0964003802b019e09a4004804300e303a408584eb15220a7c10688dd0696183c070811902da1d5404f406d819e22a2021c8f3035e026a018c41f0b6100ae067884c8037067c2b440198a220dac003801515520d3200ac0070012219c1e483c515520fea009c015049e001c17f80130bc600ac0c1813d0c4e0a1403780190f3e00c402186f30036289a021c0070bc6093c17f80130056060c00c81c500860a04061404392ee046430b82528037001c00486f3003500c600a80070bc6093c17f80130056060c0ae81bb027a0064037800911322c1c44e80310de6018409d4031913a07142a4842e802b093c00382ff0026178c0158183027a189c13380148057001c2f1807f0025006600982ff049e178c0038019030605740dd80cd049e001c17f80130bc600640c181e112d100662bd81f0802701bc17f824f04fa0a1404a824f05fe0a0c009818900de260c0c885e314a2270406980190056094c44e806f00c2001c0048239027500ae0378013049e0bfc14181910bc629444e080d31306006444e818900c2001c00487170276069c16281c48033001c004857311022aa44b48a6708621c8c43386670031004e12782ff04fa0a14141816f002a01bc2f18007001200c409f81810586004c133811512d21524015888b1552206c418815502e100c6018806f049e0bfc13e8285050605bc0ca8043114601b439487c680db1b844a885d702c100c612782ff04fa005403881df062e099c15b401580de0bfc12785e3000e00c4036809d050602bc1058191002a0b0a04ec031000e178c03fc2ff042e0b5a038c06d00e20bfc12785e3000e2e7c3ca820f05ad00c612785e305fe00c4003818302ba050c2e681bb027a01bc04e807f0a922c0c4b4409d849e001c17f80310bc6060c09e8627050a01bc04ac08f150901fe44c88f7111500c603782ff049e178c0038283006206240c089c1008601fc00ac09d01ee0052021c5e3049e0bfc037827d055e08cc141818111f206ac0d680430e2e078c0988172808708cc12782ff04fa0a0c0c4828500de09b44b485490af2003407f808f0bda1ca44a885d9000e00242fa88991116260c449885711022aa440185ed11ee04a439581850dda07ec0fb82768063093c17f828300de178c00380310a82010c09f8013058604544b485a104a5010e03780310a822d0c12782ff0506065412287de8063093c17f827d050a0a0c03785e3000e002402185cd028227040ca84b7090212f415a809512d223741d580c90f3e01840e2816b144e04ec00dc0310e261b5c1c6801a82772264445881b110220c413c88bd0f85032612280c88087093c17f827d050a0a0c0b7806f0bc6001c004813b032a04fc00982c3022a25a42a4802b1132222c449881b07b6134c39486d90f860402015c71500860f44389871912661b8c258802b10f504ee17f8a5101d104c61d585aa80df093c17f81310506178c037813f04160afc4e0406f8276102c09d813100de063c12782ff04fa0a0c25c8b9f062e07120c7c1310276093c17f806f035a178c161827d0506001c03f8013032a01c40c7879480df093c17f85e3058603dc098827d03a204ec12782ff0bc60b0c098828300de073c03f873102e625a20e7c24f05fe04c4141806f0bc60b0c52884770322073c006833901c101be17f824f0bc6001c0378071002606542c38477041225a209dc24f05fe178c16180f7026213e410e824f05fe0a0c09d821f042607c209dc24f05fe178c1618283000e11f409d8013022a2e442e7849e843f178c0ca8573018a13944b483b30e2e237210ec0f709f2093c17f827d03a30abc119813905a504c617f824f0bc6001c15980070bc6093c17f813103a2085e10781f1852e25a20e8c9c103a2014c182413185fe093c2f18007026205763f08012826306ec0f08969019b093c00382ff027a189c1428131016203342ec87130e2224cc323862b124a1524058800700122abc5cd887d0bde0fdc283850308e2148443d857302b9033600380090efe22644338aa9078a22041e48aaf0d7a18b434f838d07fa0fec29484fd0d82293404880cc83c30464061401380260b0a0e7c4a1093a174456841c78a26071c28841c58c2e27320e0c3610df9) (ReplayFast.packedGroup 6 0x1bdc073411f81a603e424285108203155c16840f593be29ec16885f881db292c21486ce818f11fc2bf80c6810f021c3a2406b81c2173c05280b100d503ae2fc86f908b903262ab8224818f03ec28840b992220842033c3c9043600fc1958347074a09ba015c4d709aa206a012c0ad03ce080403380b9004a020c01980f515fe031c23385c30b9211ec5a4802b0192226401b889310ce2204075841f0a2a103c00440c980662bfc2ec871112262dec2188a2f03e60454076821b10c500ae14280c900560774388827d12260b5444d40c9850a20c4401888101d60a6c145841f10ae2114004811504fa0ebc17840c789ea0cf42e78542804b107403380b9015a0cf42e7803301d6009409c80c700561762063c0330e22244c02a8b7a8057175401580c7019103ae44c889d078a1a0a033c4f504020cf42e781670526019c0de40b9837e04dc075811f020202e41e4886310ca050c45c84d50e2607fc5014101815a223c44887fd0a42054205cc11f01d604dc080823d024e225c43187ff1172135405c871117022e0c46482f6824f2c8c48d411f815a04dc0df889911262274401886708e20f240098845047a02e459185b90d7a04b455740eb826e03ac401828b0203004c19440eb826e004c59e40c7854622bc40040b38372027a035c0d701ce0452021c91110ad00de44c8043112611c401b88a1037e01ac440841f10ce0f243b44043824e222c2e78127111611dc01b88a10a3a010c09f84e515ae018c2b9849d018a0d4c06385ab035205a2021c127111600dc450851d04b204f409f804308ee13940a080630ae612740b18193018a08141a985aa806f244401b40b188fa28fa052c5cf08f60cec24e4037824e222c2e7806b1102147409f80a5083a107c0708803006e20c419e832d143d00de07085cf006e0284059403790ae0a6c440877f006e097c422868112aa244c34c8a8b05aa035c0ac40a590062264293852900d62204166885702521dfc418829b13fa06143c9844308820b74052831a80d72264488880302022284058881b01d6215c440877f00d60b7416f85270a4214a44fd8129023e0f7c232411f8e6a1cec49986d3075a117a035c857054a01ac44040eb824e222c1c888031222215c058881b054a04042db888111321dfc294842906a203ac056889281d7228442b81290d22047c16e8367055a219a06ec15d022902c61668127111604fc488819b10ae200c2db823b11321474418823f04820a6c0ce815f02ca0b4c07485270a521484440880302521dfc07583cf06b60dcc33f831f07ca02a406e869b013e18b40588867078a0fb2080c10102c308f4009884482bb03842e780f507ce0cec38780e682b3093c440889910ce145444988b50906120407389c1052e0452093c48b1305048e09381230635050e3a78864827b04f400941418ba22b5a09fc8990a42227209ec1370a3a07ac2be80070bbe2e7c30b82430386259a09bc9111062006c09e8137037d04f62ec8830815f20c44888273015e20a409e8007105e14ac4188991116504f6418882b015e20a426881bf027a023c09f413d922209cc41840af827a001c4888821106206fc037881f015e283a09fc0af140504f601589111062006c0df813b815e280209bc931104d02f605e83c0826b166c1c5859c8267001c1f04131847e1d3202cc42900b1033603c80cc81db148409b405380a603b2097c3f506fd002620c8008823310440044115882a0022073c0e70011042e216800881bf037c00440e581ca002207dc37b001103e61be800881c30f4c00440d78bd20022069c5e5001103460108132819f0a3414740cd8bce071a055c0ab01ad03261558892818700841db409b89de056204bc021026902362ba8318810f179c09740798bce026a031c57300c501b6579877e80a30aec422404b800e0692021c47701f10106025888080632a64450402b915620c200dc273053a0a8c3fa40198b9206c200bc9a5007e0d9a003c043008200ac1a4856d0bbe001c00485f509f6163c00d8017063e12141ea851106d6006401881c90792107c21284230f3a1dac43d84d108d2271c05b87130e321c4411d86d7126624f4371862b088a01b440882a70c260b3c1ac86fb00a209040f480ae80db15b41a4802b0082010c00d8019063e12141ea85df0a220dac01880070f3a002420f887b138e1c4431587130d3e24cc26881c9079211a405b823b0ed6108c212801709ee01b4201808d03d217b44138535047e0eea036c007001210c44b4830d047a0b3405740318bbe001c0048b6300da16c443d8861105610cc018406d96c6001c0048ab910be20a4018c3c90ba62e341fd89e300d900662ef84850031006e166800700120d240158043012e0104183856d0b1e021c03c87130e321c44371862b003600c2043c881078a200c55489fe8037072422280af000e00241e489330bbe17d427d841f084a108c3ce83890ed61344234838701360d641a8808706ea1bd400d40af883e209a04ec5d9138e0a744144031806216c443c4031806216c442f40318866256401887fa80b3049c4fe401b8682006c1d0405186ea014458b80590ad1025e43d889310c2107c21989590ff901fe486883a80d704a40c24043808215b40f5847f000e1e2c5484041808212fc28e802b0692177c02185c9090e121423f850b01ba))) (q (ReplayFast.packedGroup 6 0x3445185d70e2624cc452800d00061ebc01988a30bae11a438986d705ca24cc03e80350712292c00c80ba801b000c006882b009a2252006c911000613442eb87130dae24cc17280291066220c42c8a4b007617bc143841d083e179c06f80e10012045407c80fb02da00c4006818702361bc405940318bce08c40e6884705860b54044402989a2175c38889130e321b8c38989330052209c4108389134a045c0c0402989a2175c38889130e321b8c23483030e361b4c38989330b1e0e2401a803103020414014844300b6118a018c4d10bae1c4c4aa89331496213450087db006100ee2998427140500a623484d110ba00ec01485b7009101363b9887b145e21842ec87130e2225444998955122629343f48389007e0d44026862b12260cac5d3403b8bae1c4c01a846912660e24388862b12261c64371895503020d441ac804d0d820fcc1a080da806313442eb871112261c64371871312660e2438e862f031a134423483031416060402f867f0622280200cc03b0051000e00181bf003221e4018847f0afa014426684c1067e09ec42f40518032000c027c08b037d00c600181bf003221e420f891d07b900665a98003003221fc03281be8033000c48e8132801700f443f40038032000c5a9888c800700642c78003006211fc027876f10f2002c511885f0bb20484389871112a215242c88933122629340b385eb16360144213835701e9002e43c85d70e261c4449989131636002a018c58f006221e408e812110bd013e5a980188063163c06588b28017292c25d88790bae1c4448987131266288c01f8a010bda109c28e81b701fe035c03d40038032002c2548031009e21e442f81590aae15542ec89270e261c4434f862b0005013e16384db141222cc025841f084a1c4c38c87110ed6213449987051226232458d8357009e026c41d40318126175c389893300e62c6c01885d70e361b4c38889130e26012c3b7887906ae107c21b812d071a04042c98364806300440184003925a10dc1e4800313f1012e2978423140500c626d85d70e2624cc58d80730e321c1436b8219058e14ac504849908460d6c1ab83590cfe1adc35283bf0d6a2cac2cf815501910066030889f0032012c04a401980c2220c3c1888d113e0064005881d0062055459987130dae24cc1c48a4b15aa0d6435286b5122202aa030c0611222002c043887f10aa13bc04a847f10ca04845b185490582257c421407b818e01ea043c0611222006430a809508fe15ac0c18b6700f303bc2b5847f01ae03840468087019a01e408581150152061c04f4067909a20ec16d81d880c3244400c806100ce2222055c615004501864888019001602ac030877b103221542eb81550e861c4c38c8711140214d4299893312aa24f4489862b0f561c7c12e81f506ee0d6428680db075a1d6443240ab92220064033c615150a008e28e808f08fe034c2b580d88033006403288788033008c00c889f0096023c2f988828033176401187130e221c6c4a88933122618ac369801900ce13b430a85ed07c21474084856b0b4e0ee409f813d0bee1a740a14067871201cc3bd88550bda076417c853305ba0d5c1b784490bf20e8c53b886480331c4c4998023003221fc0278ad90171006611b801909da1c443158913027e04f42fb81190e361b4c38889130e2624cc533841f0a3a03aa001c00300cd008e011888d150a12a404784fb10be111c1e48879083e17640a683970e21022e01e88788047008c40e8b330e2624cc2f7841f1105008e0118b8f09be17cc40840238016244401184df0bb224c440840238a6614d425485d70e261c4438e89510dae24cc4aa869f122618bc039802306b60d5c1a8867f0cca197405581d90bde0be416e841f06de1124562839f01160f940958b3501aa100c1e4880c811705544f4825d011616dc20140ab901614d42eb8713126601cc299835b0cfe19c438889130e3224f44aa815505c605540fa8229034204c40be400b801620cc488892702d5002e4148b53105220bc00584df100e04244168aa10bb1002e2eb871312662444417813b0bda035c070824f0a3a023c00580c7024e11fc2b58291070a003437881b9010e047c05540b7960e0584321409b847a04344ef836f0202248c59540198562006404d404390060a6c021404d82620ec201dc3cb079a00ea024ca0101e6013201dc04906a21a9c1b98333025100a626885d50e321b8c38889130b460c0c3898933071218ac4aa80b7070e0cac11e824107020b9c1f7817b007605541508028830b004c4a540df81be12fc093418188d20c0c173415d893a06cc25040cf90f62c8c43e40b9905e02e443f884310ca05642ec83c90e261c440c0891311920bd44a284a9019e057208cc83b0ff2286442e40e582320454072800c81df0384077418382da0d2c4d34181908620bc448823d156505c6055817282d720844138257033105a642688490a2a2142011c023003e008446c875680db01b43ab4167899a257c0304165854e075a0b1c85702bf0a6c4014135826a0f0c2ce415d8382159a0acc927027d036e11f80da8253053c28640ef81f204a2001c003064e03ba0a1c84d0cb620ea093c12701ca096a0a0c835109a17644f38196827f086c2fc843710b904f64968b9d10b904b621b8ac482530cdc0f2411981f60462093c0df023e) (q (ReplayFast.packedGroup 6 0x663a8822101e20d5a00ac0050066005448888571062057c4498005113a153c440891110ae219c1e289d10e6a1cec39e89330da618bc40185970bd9005600280331222006c00c80150bb201b4388895100ce244c21e858c8033001401989110036176438889130032005410a82d50e36245c00e871d0c5e1c6438287131266000c00f802110f621fc020884d159e20443fc802713b6088c09281348043173c002891113a210f457f8adf022611e42f38b630bda093c0748ad104fe107428e849f06c60f9a00cc0050031007e00280331222006c2ec87111226000c00a801f10f621fc426822f03f22d8c07080d70862107406e401f802a244400d8003000a17643888913042a0b544e88aff15be179c5b1824f04fe10740414015800a00544324019904e2b8c4e88822802b244400d85d90e2624cc58d8711122621743b1884914960b244d28014802f219c2e781bf040200b440180110a3a21141c680c0802b12ec1b7846106ad003e0ba87130e22003c36088c90aa202f413a400d803e00844b8875a801308f41ab84d500120d6c1ac866b0019004615e8012801b056c0518374801305dc2538275016a072a003c0530e890016003883100860012003c0051222006a002c001015a00240028007006e226409b8161037e224c238886707922d02004c911000a04dc0038001001a15cc03180c502de0cfc2ec87110c5623243898933037e01bc2f1807f047a09c416a860f086229d442e8009109100364888005026e001c0df80010bb21c4c499806f00fe050411e8b63083e21741e480ce8013107c5b14005800202b400080051142220444988670692226401b8a630a29001600080091222003444a88831066216440e816509b22804389841d083e24cc07085ed0a3a173c19e84f115da0f9c0a38004801b244400480010916163c2ec87130e321c4449986e31226003443d88270ed62174426881113760b2c01484d908e2156431a8b170131003648983490022269400a85cf0b1e0cf4278800c802b1dcc41580a7111d003613589bb06ce1bbc006851510461d8c053400d891617bc2f684270a3a14dc0e9815c801300040048833104e208c090834905d900262ec871312aa24cc488800109e6173c00688830bde17b420e841f0a3a035c03580e10162029417980e700120ebc0b98187023602ca006c5d90e36245c388891312a21c4c488800109e6173c19e8749003a0044017800d03de1f8a006c9330bda1474127800c802305a4429400d867a173c50f81390b8601542fe82d504fe05fc04140058142255a000c003111620c4006889d110200040df80110e46001403880b6800b000c44588310002003444e8005112622040df80110e46199c23f857d0bbe1c1c00a4005910206fc00887290db2068c0a7852b0f0e11a43918667083e1dfc4338015079225cc04083230b720244002400d8006220400081bf083e20c40038037160e058403887b08003000c4458911000227cc42b88a11062227446287231226062c40d83c50cb617e44228549045a01a2000c0171222185400188a11102222c00080230006222c45089110c2a005c00084cd10ae2204418877f134a0f14433865b007e17e44228549006217b4394872b0e461cbc36c86850c5a1bb4317800d11322c1c2af83a706de0da435086e50cee195c00c881b02aa125c12e80810b6e08fc12080db0a0a075419089b3017d0066254858f0336138a006c5f90a9217f416a84a90b1e13ec23f877d0fb2003401a40018b1e215c44088310efe224c26980010e6e1cd439e8685126618bc1c487e9149617b400c835d091e19f432a825d04c60f941208b148003224c269881b0b1e215c44088310efe0f1432d85fd0bf2211416a8549008a105c03b8001006b03a42f3824f01be06e4487874501fa039400480f901f605c200bc9110c2a000c42b88a1110220c4445877f078a219c00b8893006a008e39a893307b617b42f788990a3a107c23f856b0046060c03c40359126219c1e2861510ae228444089d112ba152416a83d9049e00c404285ed103601743948039050618b419f8a1a8063147401b847f0bce038a00bc469002e1cdc39a873d0dc224cc3178261003204441b782dd0aca1d74200401788d2163c13589a50cb600fc018801706d202142f681ed0cf61ca43978157029e089c370862f02f60c4c1a083810246036c1e684270f6100c629985350a3a2694135861f0bf2005c091836f0a920d4400c80ed0e5e0ee4317805680330e243f48a4b06ad003620f83c90cce0e5c08383fc8007003400c80031146013c0068003110a006444488a3111a0c9443c869711721c4448985f9021e1c4c4998b1b0e321b8c382876f04d604845258145036e0d640fe86ab029100660068019000e000c38a8185037e001c047885f079216e43948a6710f100a649985ef0bda0e4434f89550e221c744a889130c5618bc0a98027059626ec1b783670d621b0c36286630a6e011c51981db085604ac05180748003107c0004019801a24444278879111a163c001888510521dbc511809d014e2d8c54280590e3a109c180862f029628ca006c003001a06fc09b801910f6107c5048891000e023c0a887fc8033134400c800d0052281c43f4029837e134401e4019801a001c26881bf0bae1c4c499808f14ce1f4443e400d8006) (ReplayFast.packedGroup 4 0xb3448880031062058c00280ad0001000e488801b000602b4002c0091126001444e8015000e228c0158025110211e400b4007802a02bc0038009108a08f44498005113a244442b8211037e219c1e4800b1116003439486850d1616e4364814708ce0b6411e81790b9e1dfc19e84a3094a13d428e881b14ba0ae42a88368801b002400a81bf0bde107c440400b88d20e6a004c911000e084400185cf002a02bc002800b001220fc11e800d099a138419e8815004a11e41f183d6801b00540038009122208440df8a01083e21ea004c00b002a02bc0048911000e0844001848b037e1354466804b14021c4c38c871d083e109449989550e0a1b8c3178b1b0bda00341ab835900321994007820304ba004411180c30626040c3f6812a8023025c068400f8b6a08f406d83b5095d002e00a80af0012244400382110006173c0028891108608f400584d9067a206410086db16c5002e00a8005000e2444108800b037d002600a80af1222001442a80070422214445c871312662c6c38888c90e321b8c4aa84d5106a08f402481bf0406012c3af8003091621241e4800f00121fd2003c015015e2444008885702be005400380008023244400a801b0006001e12780130bc60bfc0df85cf0f520044074835f0de2160c07b812f000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h58 h59 h61 h62 h64 h93 h94 h100 h102 h106 h108 h123 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1130 7),(R Z2301 u61 61),Z3245⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z4144 u112 112) u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),(R u121 Z2528 121),Z3563⟩,⟨(R u7 Z691 7),(R u93 Z1575 93),(R Z2722 u61 61),Z3827⟩,⟨Z926,(R (R Z1901 u69 69) u102 102),Z2845,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4050,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1178,Z2333,Z3321⟩,⟨⟨Z421,(R Z4166 u124 124),Z421,Z421⟩,Z1390,Z2590,Z3632⟩,⟨Z746,(R u1 Z1644 1),(R u62 Z2755 62),Z3868⟩,⟨Z973,(R u7 Z1976 7),Z2887,Z3962⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u57 Z1226 57),Z2390,Z3378⟩,⟨Z512,(R u93 Z1468 93),(R Z2641 u123 123),Z3722⟩,⟨(R u65 Z834 65),Z1760,(R (R Z2800 u102 102) u126 126),Z3896⟩,⟨(R u93 Z1032 93),(R Z2034 u36 36),(R u121 Z2934 121),Z3981⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4126 u107 107),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1293 u58 58),(R Z2459 u64 64),Z3446⟩,⟨(R u93 Z618 93),Z1552,Z2665,Z3787⟩,⟨Z878,(R u108 (R u100 Z1836 100) 108),Z2821,Z3914⟩,⟨(R u94 (R u70 Z1091 70) 94),(R u108 (R u106 Z2156 106) 108),(R u121 Z3143 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2306,(R Z3259 u123 123)⟩,⟨⟨(R u1 Z370 1),Z4149,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1377,Z2537,Z3572⟩,⟨(R u7 Z701 7),Z1593,Z2729,Z3833⟩,⟨Z933,(R u6 Z1920 6),Z2850,Z3941⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4056,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1187,(R u62 Z2345 62),Z3333⟩,⟨(R u106 Z454 106),Z1394,Z2594,Z3642⟩,⟨Z758,(R u1 Z1655 1),(R u62 Z2762 62),Z3876⟩,⟨Z978,(R u71 Z1991 71),Z2907,Z3966⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4092 u107 107),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 (R u93 Z1249 93) 121),Z2396,Z3385⟩,⟨Z529,(R u94 (R u93 Z1510 93) 94),(R Z2645 u123 123),Z3743⟩,⟨Z847,(R u100 Z1773 100),Z2806,Z3900⟩,⟨(R u93 Z1041 93),(R u57 Z2076 57),(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4131 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u94 Z1312 94),(R u57 Z2490 57),Z3491⟩,⟨(R Z628 u69 69),(R Z1560 u29 29),Z2677,Z3803⟩,⟨Z892,(R u100 Z1848 100),Z2830,Z3922⟩,⟨(R u94 (R u70 Z1100 70) 94),Z2185,(R u121 (R u93 Z3150 93) 121),(R Z4010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2323,Z3299⟩,⟨⟨(R u1 Z385 1),Z4154,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1381,(R Z2562 u58 58),Z3608⟩,⟨(R u71 Z723 71),(R Z1612 u64 64),Z2747,Z3858⟩,⟨Z942,(R u6 Z1925 6),Z2860,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,Z2382,Z3341⟩,⟨Z474,Z1406,(R Z2616 u59 59),Z3663⟩,⟨Z792,Z1693,(R u62 Z2768 62),Z3880⟩,⟨Z999,(R u71 Z2000 71),Z2911,Z3970⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4096,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1257 121),Z2422,Z3413⟩,⟨(R Z553 u44 44),(R u94 Z1519 94),Z2649,Z3760⟩,⟨Z856,(R Z1798 u107 107),Z2812,(R Z3904 u76 76)⟩,⟨(R Z1053 u69 69),(R u57 Z2083 57),(R u121 Z2981 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1344 u59 59),(R u57 Z2499 57),Z3505⟩,⟨(R u6 Z648 6),Z1565,(R u100 Z2685 100),Z3811⟩,⟨Z902,Z1869,Z2836,Z3926⟩,⟨(R u7 Z1113 7),(R (R Z2195 u44 44) u59 59),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2327,Z3317⟩,⟨⟨(R u65 Z409 65),(R Z4159 u124 124),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1386,(R Z2567 u58 58),Z3615⟩,⟨(R u71 Z730 71),(R u94 Z1628 94),Z2751,Z3862⟩,⟨Z950,(R u7 Z1967 7),(R Z2880 u64 64),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1210,Z2386,Z3372⟩,⟨Z484,(R u94 (R u93 Z1457 93) 94),Z2627,Z3696⟩,⟨Z814,(R u100 Z1722 100),Z2780,Z3884⟩,⟨Z1003,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4101,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,Z2437,Z3427⟩,⟨(R u93 Z609 93),Z1540,Z2656,Z3778⟩,⟨Z866,(R u108 (R u100 Z1830 100) 108),Z2817,Z3908⟩,⟨(R u6 Z1073 6),(R u121 Z2107 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4140 u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,(R u121 Z2519 121),Z3525⟩,⟨(R u94 (R u70 Z676 70) 94),Z1570,(R Z2695 u124 124),Z3823⟩,⟨Z916,Z1890,Z2840,Z3930⟩,⟨(R u7 Z1122 7),Z2281,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4024 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4029 u76 76) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1139 71),(R Z2302 u61 61),Z3247⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4146 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),(R u121 Z2529 121),Z3564⟩,⟨(R u7 Z694 7),(R u93 Z1576 93),(R Z2724 u61 61),Z3828⟩,⟨Z928,(R u6 Z1909 6),Z2846,Z3937⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4053 u107 107),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,(R u62 Z2337 62),Z3327⟩,⟨Z424,Z1391,Z2591,Z3633⟩,⟨Z749,(R u1 Z1647 1),(R u62 Z2758 62),Z3873⟩,⟨Z975,(R u7 Z1977 7),Z2890,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4073,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1231 57),Z2392,Z3380⟩,⟨(R (R Z522 u76 76) u107 107),(R u93 Z1480 93),(R Z2642 u123 123),Z3733⟩,⟨(R u65 Z837 65),Z1763,(R (R Z2803 u102 102) u126 126),Z3897⟩,⟨(R u93 Z1035 93),(R u100 Z2043 100),(R u121 Z2939 121),Z3982⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4127 u107 107),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1295 u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3469⟩,⟨Z619,Z1553,(R Z2672 u36 36),Z3789⟩,⟨Z880,(R u108 (R u100 Z1839 100) 108),Z2823,(R Z3919 u107 107)⟩,⟨(R u70 Z1093 70),(R u108 (R u106 Z2158 106) 108),(R u121 (R u93 Z3144 93) 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2313,(R Z3260 u123 123)⟩,⟨⟨(R u1 Z373 1),(R Z4150 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1378,Z2541,Z3575⟩,⟨(R u7 Z703 7),Z1595,Z2733,Z3835⟩,⟨Z935,(R u6 Z1921 6),Z2855,Z3942⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4057,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1193,(R Z2351 u42 42),Z3335⟩,⟨(R u106 Z457 106),Z1395,Z2610,Z3645⟩,⟨Z761,(R u65 Z1673 65),(R u62 Z2764 62),Z3877⟩,⟨Z982,(R u71 Z1993 71),Z2908,Z3967⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4093,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1251 121),Z2398,Z3386⟩,⟨(R Z550 u44 44),(R u94 (R u93 Z1512 93) 94),(R Z2646 u123 123),Z3746⟩,⟨Z849,(R u100 Z1775 100),Z2807,Z3901⟩,⟨Z1043,(R u57 Z2078 57),(R u121 Z2944 121),Z3989⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4132 u112 112),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1319,(R u57 Z2493 57),Z3495⟩,⟨Z633,(R u93 Z1561 93),(R u100 Z2679 100),Z3805⟩,⟨Z894,Z1852,Z2833,(R Z3923 u112 112)⟩,⟨(R u70 Z1102 70),(R (R Z2191 u44 44) u59 59),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2324,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨(R u65 Z396 65),(R Z4155 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1382,(R Z2563 u58 58),Z3610⟩,⟨(R u71 Z726 71),(R (R Z1613 u30 30) u64 64),Z2748,Z3859⟩,⟨Z945,Z1958,Z2862,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4062,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2383,Z3351⟩,⟨Z478,Z1412,(R Z2618 u59 59),Z3666⟩,⟨(R u1 Z795 1),(R (R Z1715 u36 36) u42 42),(R u62 Z2770 62),Z3881⟩,⟨Z1000,(R u71 Z2002 71),(R u57 Z2926 57),Z3971⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4097,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1258 121),Z2424,Z3415⟩,⟨Z580,(R (R u94 Z1533 94) u126 126),Z2651,Z3762⟩,⟨Z858,(R u100 Z1826 100),Z2813,Z3905⟩,⟨Z1057,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2982 106) 121),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4136,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1345 u59 59),(R u57 Z2502 57),Z3512⟩,⟨(R u6 Z651 6),Z1566,Z2686,Z3817⟩,⟨Z905,(R Z1874 u5 5),Z2837,Z3927⟩,⟨(R u7 Z1116 7),(R Z2196 u59 59),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z4017 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4045 u124 124),Z35,Z35⟩,Z1168,Z2328,Z3318⟩,⟨⟨(R u65 Z411 65),Z4161,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1387,Z2573,Z3616⟩,⟨(R u71 Z732 71),Z1631,Z2752,Z3863⟩,⟨Z951,(R u7 Z1968 7),(R Z2881 u64 64),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4069 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1216,Z2387,Z3373⟩,⟨Z490,(R u94 (R u93 Z1459 93) 94),Z2630,Z3716⟩,⟨(R u65 Z821 65),(R u106 Z1727 106),Z2783,Z3885⟩,⟨Z1004,Z2019,(R u121 Z2931 121),Z3978⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4123 u107 107),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1277,Z2439,Z3437⟩,⟨Z610,Z1541,Z2658,Z3780⟩,⟨Z868,(R u100 Z1832 100),Z2818,Z3909⟩,⟨(R u6 Z1076 6),(R u121 Z2109 121),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4003⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4141 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1370 u123 123),(R u121 Z2522 121),Z3545⟩,⟨(R u70 Z677 70),(R u93 Z1571 93),Z2700,Z3824⟩,⟨Z919,Z1892,Z2841,Z3931⟩,⟨(R u7 Z1124 7),(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4025 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4031 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2304,Z3257⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4147,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,(R u121 Z2531 121),Z3566⟩,⟨(R u7 Z695 7),Z1578,(R Z2725 u61 61),Z3829⟩,⟨Z929,(R u6 Z1912 6),Z2847,Z3938⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4054,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1184,(R u62 Z2339 62),Z3328⟩,⟨Z433,Z1392,Z2592,Z3635⟩,⟨Z751,(R u1 Z1649 1),Z2760,Z3874⟩,⟨Z976,(R u7 Z1978 7),Z2896,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4074 u124 124),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1232 57),Z2393,Z3382⟩,⟨(R (R Z524 u76 76) u107 107),(R u94 (R u93 Z1508 93) 94),Z2643,Z3735⟩,⟨Z840,(R Z1768 u36 36),(R (R Z2804 u102 102) u126 126),Z3898⟩,⟨Z1037,(R (R Z2061 u102 102) u112 112),(R u121 Z2940 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4128 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u94 Z1307 94),(R (R Z2461 u44 44) u64 64),Z3470⟩,⟨(R u93 Z622 93),(R Z1555 u29 29),Z2674,Z3793⟩,⟨Z884,(R u108 (R u100 Z1842 100) 108),Z2824,(R Z3920 u107 107)⟩,⟨(R u70 Z1095 70),(R u108 (R u106 Z2159 106) 108),(R u121 Z3148 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4038 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2317,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z379 1),Z4152,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1379,Z2548,Z3579⟩,⟨(R u7 Z704 7),(R (R Z1609 u30 30) u64 64),Z2742,Z3837⟩,⟨Z937,(R u6 Z1923 6),Z2857,(R Z3943 u76 76)⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,Z1196,(R u106 Z2362 106),Z3337⟩,⟨(R u106 Z466 106),Z1402,Z2613,Z3651⟩,⟨Z763,(R u65 Z1679 65),Z2765,Z3878⟩,⟨Z986,(R u71 Z1997 71),Z2909,Z3968⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4094 u112 112),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1252 121),Z2399,Z3388⟩,⟨(R Z551 u44 44),(R u94 (R u93 Z1513 93) 94),Z2647,Z3756⟩,⟨Z850,(R u100 Z1778 100),Z2808,Z3902⟩,⟨(R u93 Z1045 93),(R u57 Z2080 57),(R (R u121 Z2945 121) u123 123),Z3990⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4133,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,(R u57 Z2496 57),Z3498⟩,⟨(R u6 Z638 6),(R u93 Z1563 93),Z2680,Z3806⟩,⟨Z896,Z1860,Z2834,(R Z3924 u112 112)⟩,⟨(R u94 (R u70 Z1103 70) 94),(R (R Z2193 u44 44) u59 59),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2325,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u65 Z399 65),Z4157,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1384,(R Z2565 u58 58),Z3613⟩,⟨(R u71 Z727 71),Z1622,Z2749,Z3860⟩,⟨Z947,(R u7 Z1962 7),Z2863,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1204,Z2384,Z3352⟩,⟨Z480,(R (R Z1424 u76 76) u124 124),(R Z2619 u59 59),Z3689⟩,⟨(R u1 Z802 1),(R (R Z1719 u36 36) u42 42),(R u62 Z2771 62),Z3882⟩,⟨Z1001,(R u71 Z2003 71),(R u57 Z2927 57),Z3972⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z4098,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,(R u121 (R u93 Z1260 93) 121),(R (R Z2430 u107 107) u112 112),Z3417⟩,⟨(R (R Z601 u5 5) u29 29),Z1534,Z2652,Z3763⟩,⟨Z860,(R u108 (R u100 Z1827 100) 108),Z2814,Z3906⟩,⟨(R u6 Z1060 6),(R u121 (R u106 Z2098 106) 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z315,(R Z4137 u124 124),Z315,Z315⟩,(R Z1346 u59 59),(R u57 Z2503 57),Z3517⟩,⟨(R u70 Z664 70),Z1567,(R u100 Z2689 100),Z3818⟩,⟨Z907,(R Z1875 u5 5),Z2838,Z3928⟩,⟨(R u7 Z1118 7),Z2276,Z3211,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4047,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1170,Z2329,Z3319⟩,⟨⟨(R u65 Z412 65),(R Z4162 u124 124),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1388,Z2588,Z3619⟩,⟨Z735,Z1638,Z2753,Z3864⟩,⟨Z956,(R u7 Z1971 7),(R Z2884 u64 64),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4070,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1220 57),Z2388,Z3375⟩,⟨Z493,(R u94 (R u93 Z1460 93) 94),Z2633,Z3718⟩,⟨(R u65 Z824 65),(R u106 (R u100 Z1733 100) 106),Z2786,Z3886⟩,⟨(R (R Z1025 u5 5) u29 29),Z2025,(R u121 Z2932 121),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4124 u107 107) u112 112),(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1291 u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3441⟩,⟨(R u93 Z612 93),Z1543,Z2660,Z3784⟩,⟨Z872,(R u108 (R u100 Z1833 100) 108),Z2819,Z3910⟩,⟨(R u70 Z1086 70),(R u108 (R u106 Z2154 106) 108),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4004⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4142 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),(R u121 Z2523 121),Z3546⟩,⟨(R u94 (R u70 Z679 70) 94),(R u93 Z1572 93),Z2706,Z3825⟩,⟨Z924,Z1895,Z2843,Z3932⟩,⟨(R u7 Z1127 7),(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2305,(R Z3258 u123 123)⟩,⟨⟨Z368,Z4148,Z368,Z368⟩,Z1376,(R u121 Z2532 121),Z3568⟩,⟨(R u7 Z700 7),Z1587,(R Z2726 u61 61),Z3830⟩,⟨Z931,(R u6 Z1918 6),Z2849,Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4055 u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1186,(R u62 Z2343 62),Z3331⟩,⟨(R Z443 u42 42),Z1393,Z2593,Z3641⟩,⟨Z755,(R u1 Z1653 1),(R u62 Z2761 62),Z3875⟩,⟨Z977,(R u71 Z1988 71),Z2906,Z3965⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4076,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1246 121),Z2394,Z3384⟩,⟨(R (R Z525 u76 76) u107 107),(R u94 (R u93 Z1509 93) 94),(R Z2644 u123 123),Z3739⟩,⟨Z845,(R Z1769 u36 36),(R (R Z2805 u102 102) u126 126),Z3899⟩,⟨(R u93 Z1039 93),Z2064,(R u121 Z2942 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4129 u107 107) u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u94 Z1308 94),Z2488,Z3486⟩,⟨(R u93 Z625 93),(R Z1558 u29 29),(R u100 Z2676 100),Z3801⟩,⟨Z886,(R u108 (R u100 Z1843 100) 108),Z2829,Z3921⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u106 Z2168 106),(R u121 (R u93 Z3149 93) 121),(R Z4009 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2320,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z383 1),Z4153,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1380,Z2554,Z3606⟩,⟨(R u7 Z706 7),(R (R Z1610 u30 30) u64 64),Z2745,Z3854⟩,⟨Z939,(R u6 Z1924 6),Z2859,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1198,(R (R (R Z2379 u102 102) u112 112) u126 126),Z3339⟩,⟨(R Z468 u76 76),Z1403,(R Z2615 u59 59),Z3661⟩,⟨(R (R Z791 u76 76) u112 112),Z1687,(R u62 Z2767 62),Z3879⟩,⟨Z998,(R u71 Z1999 71),Z2910,Z3969⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4095,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u93 Z1255 93) 121),Z2401,Z3390⟩,⟨(R Z552 u44 44),(R u94 Z1518 94),Z2648,Z3759⟩,⟨Z854,Z1784,Z2811,(R Z3903 u76 76)⟩,⟨(R u93 Z1048 93),(R u57 Z2081 57),(R u121 (R u106 Z2980 106) 121),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4134,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1327,(R u57 Z2497 57),Z3501⟩,⟨(R u6 Z642 6),(R u93 Z1564 93),(R u100 Z2683 100),Z3810⟩,⟨Z898,Z1866,Z2835,Z3925⟩,⟨Z1110,(R (R Z2194 u44 44) u59 59),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2326,(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨(R u65 Z405 65),Z4158,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1385,(R Z2566 u58 58),Z3614⟩,⟨(R u71 Z729 71),(R u94 Z1626 94),Z2750,Z3861⟩,⟨Z948,(R u7 Z1965 7),Z2875,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4067 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1207,Z2385,Z3359⟩,⟨Z481,(R (R Z1427 u76 76) u124 124),Z2624,Z3690⟩,⟨(R u1 Z804 1),(R u106 (R u100 Z1721 100) 106),Z2776,Z3883⟩,⟨Z1002,(R u71 Z2004 71),(R u57 Z2928 57),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4099 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 (R u93 Z1261 93) 121),(R (R Z2433 u107 107) u112 112),Z3425⟩,⟨Z607,Z1539,Z2654,Z3776⟩,⟨Z863,(R u100 Z1828 100),Z2815,Z3907⟩,⟨(R u6 Z1069 6),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4139,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1347 u59 59),(R u121 Z2516 121),Z3519⟩,⟨(R u94 (R u70 Z667 70) 94),Z1569,(R u100 Z2692 100),Z3820⟩,⟨Z913,Z1889,Z2839,Z3929⟩,⟨(R u7 Z1120 7),Z2278,Z3231,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4048,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1174,(R u62 Z2332 62),Z3320⟩,⟨⟨Z417,Z4164,Z417,Z417⟩,Z1389,Z2589,Z3620⟩,⟨Z745,Z1640,Z2754,Z3866⟩,⟨Z972,(R u7 Z1974 7),(R Z2885 u64 64),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4071,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u57 Z1225 57),Z2389,Z3376⟩,⟨Z495,(R u94 (R u93 Z1462 93) 94),Z2639,Z3719⟩,⟨(R u65 Z830 65),Z1746,Z2792,Z3895⟩,⟨(R (R Z1028 u5 5) u29 29),(R Z2033 u36 36),(R u121 Z2933 121),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4125 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1292 u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3443⟩,⟨(R u93 Z616 93),Z1544,Z2662,Z3786⟩,⟨Z875,(R u108 (R u100 Z1834 100) 108),Z2820,Z3913⟩,⟨(R u70 Z1089 70),(R u108 (R u106 Z2155 106) 108),(R u121 Z3142 121),Z4005⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4143 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),(R u121 Z2525 121),Z3550⟩,⟨Z686,(R u93 Z1573 93),(R Z2721 u61 61),Z3826⟩,⟨Z925,(R (R Z1900 u69 69) u102 102),Z2844,(R Z3933 u124 124)⟩,⟨(R u7 Z1129 7),(R Z2300 u61 61),(R (R Z3236 u59 59) u64 64),(R Z4027 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
