import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 113812943986883) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (lf 1369121227842879528) (lf 14832738501) (lf 16712016103)) (node (node (lf 6241361941) (lf 119858042454056) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 47834326425623) (lf 16040960209)) (node (node (lf 29139809902627) (lf 1753174) (lf 29139809902627) (lf 29139809902627)) (lf 11732412989545260630046) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 147339658756124) (lf 3522881) (lf 147339658756124) (lf 147339658756124)) (lf 102816082649251) (lf 44535120453641) (lf 59930162520101)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834789) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 4228128799) (lf 136351522422836) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 136903762043093) (lf 811091)) (node (node (lf 99517413531813) (lf 128658296356966) (lf 99517413531813) (lf 99517413531813)) (lf 6644342851) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 5570207763) (lf 3408207) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 8560262142083443769540) (lf 129757741613220)) (node (node (lf 119307280507029) (lf 3539321) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 15101206729) (lf 68726792478765)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 136904298930329) (lf 140754200232120)) (node (lf 96218610196643) (lf 55530505183301) (lf 52232909938767) (lf 3473689))) (node (node (node (lf 10182836931263069331474) (lf 3539287) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 1053962173398221003) (lf 130857387475110)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 123156108132508) (lf 138551887888456) (lf 123156108132508) (lf 123156108132508)) (lf 103916399665309) (lf 14967087323) (lf 1711436585126035516)) (node (lf 26940786663433) (lf 954875284611965122) (lf 53332555735073) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 127007486189767) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3539301) (lf 47832447000599) (lf 47832447000599)) (lf 97318457409704) (lf 5436465227) (lf 136904835915945)) (node (node (lf 12684861595) (lf 128654135607336) (lf 12684861595) (lf 12684861595)) (lf 8120639513) (lf 1540282755446259734) (lf 16040730801)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 105015844192414) (lf 105180088500219139439820828) (lf 3482023))) (node (node (node (lf 13691617436) (lf 3178821) (lf 13691617436) (lf 13691617436)) (lf 1053944579064430763) (lf 12101532530700077023240) (lf 59930162274341)) (node (node (lf 819742003801809042) (lf 3391859) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608782372) (lf 16040845519) (lf 59930565173291)) (node (node (lf 6375596059) (lf 109963377180726) (lf 6375596059) (lf 6375596059)) (lf 1116994424628641944) (lf 123709622509721) (lf 2039929)) (node (node (lf 810742502202319010) (lf 1917034) (lf 810742502202319010) (lf 810742502202319010)) (lf 6644392003) (lf 139103322218653) (lf 3293455))) (node (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 119309428072601) (lf 3391869) (lf 119309428072601) (lf 119309428072601)) (lf 34638307581975) (lf 5704933443) (lf 15906726117)) (node (node (lf 2214846493) (lf 125356808634426) (lf 2214846493) (lf 2214846493)) (lf 33539064504349) (lf 9150593986187708924056) (lf 2072795)) (node (lf 127005338443943) (lf 11953940561512800755778) (lf 123710025195727) (lf 3244315))) (node (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 5436448837) (lf 57731273498665)) (node (node (lf 102814874558611) (lf 125354526933016) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 1531274456545656852) (lf 61030076833871)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 53332555817045) (lf 17249050873)) (node (lf 89464347826477860678582308) (lf 1630279) (lf 1585320401323032608) (lf 3506479)))) (node (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 127008023044291) (lf 6913024067)) (node (node (lf 10256777031044749778962) (lf 3457383) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187603) (lf 5302214727) (lf 15638241449)) (node (node (lf 14832378013) (lf 100067638165556) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 122609976533143) (lf 17248919729)) (node (node (lf 10773132750418941878306) (lf 126458870415456) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4094042145) (lf 123709890977997) (lf 3178761))) (node (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 128106595147973) (lf 13134568224772871192612)) (node (node (lf 963870386419851410) (lf 3539315) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608667668) (lf 53331750395977) (lf 13355929156955920744490)) (node (node (lf 10805829787) (lf 123157516910646) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 123709622493385) (lf 206716307046456)) (node (lf 30239321546787) (lf 13624729795) (lf 9298154428528259072156) (lf 3277077))) (node (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 50033081278531) (lf 13208364209366475784230)) (node (node (lf 7969822186296669536392) (lf 3506557) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835849238) (lf 5839151123) (lf 139104127639781)) (node (node (lf 2214830105) (lf 1523770) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 51133398278171) (lf 1794235)) (node (lf 127005875298467) (lf 125907571876035) (lf 122610245099727) (lf 3195173))) (node (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 7315497029) (lf 66527500738633)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639543) (lf 121510330671253) (lf 16040943847)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 51133398294605) (lf 141304157634784)) (node (lf 97318121824421) (lf 56630151028807) (lf 123709890961617) (lf 3309873)))) (node (node (node (node (lf 11275534473) (lf 3375425) (lf 11275534473) (lf 11275534473)) (lf 10994736874783114616866) (lf 1035945575865442498) (lf 106993846205060452603936802)) (node (node (lf 118207768879251) (lf 3457387) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 100949364644900102929465414) (lf 16712016073)) (node (node (lf 8117414157133615939732) (lf 123157382692916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 999917878962077846) (lf 1071986469257216176)) (node (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 1441184869865881632) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 15101206735) (lf 68726792478821)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 119311307448473) (lf 141303956054201)) (node (lf 56628540153895) (lf 55530236715075) (lf 53332690034767) (lf 3277079))) (node (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 51132995625029) (lf 15906676941)) (node (node (lf 123705863954589) (lf 123158724870216) (lf 123705863954589) (lf 123705863954589)) (lf 8389107741) (lf 12765570287955625000986) (lf 208915598770236)) (node (lf 1035927981531660455) (lf 117111747322053) (lf 1004422578034032798) (lf 3227943))) (node (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 13758980293) (lf 15638257893)) (node (node (lf 1946378261) (lf 102265856147496) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 118761551593620) (lf 16040911023)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 68725718605853) (lf 3219847)) (node (lf 101716705222823) (lf 56630687948871) (lf 141302345474209) (lf 3424565))))) (node (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (lf 101716705222793) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 3424613) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 15906480325) (lf 15638257865)) (node (node (lf 6241624093) (lf 123156577386536) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 1540282755446358086) (lf 16040927441)) (node (node (lf 55528088969251) (lf 123159932829786) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (lf 129204361715875) (lf 12101532530700077023300) (lf 55531981545509)) (node (node (lf 118208171532435) (lf 3309935) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 16040714443) (lf 1925227)) (node (node (lf 6375612447) (lf 138550545711156) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740264) (lf 119311441764505) (lf 811059)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 5033746499) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 1008921229322191048) (lf 68726792429645)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 4094124061) (lf 136903761928345) (lf 136904768684216)) (node (lf 100616656707747) (lf 55531042054213) (lf 52232909938719) (lf 3490073))) (node (node (node (lf 10182981046451145187346) (lf 3359067) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 1053962173398212802) (lf 1908841)) (node (node (lf 87421711769747) (lf 117657945423896) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 123156108132504) (lf 1638472) (lf 123156108132504) (lf 123156108132504)) (lf 139100906021045) (lf 14967070875) (lf 17249050845)) (node (lf 26940786647049) (lf 1026932878649893058) (lf 1585320401457348688) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 127008023060679) (lf 6778806339)) (node (node (lf 47832446984211) (lf 3359079) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 5436465223) (lf 128108608430249)) (node (node (lf 14832345243) (lf 136350717116456) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 122610110881991) (lf 17248919785)) (node (node (lf 55528357437477) (lf 138553095848026) (lf 55528357437477) (lf 55528357437477)) (lf 105015844126878) (lf 105181121531399715726917660) (lf 3514795))) (node (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 12101532530700077006856) (lf 13134568226422340206660)) (node (node (lf 963857191877664914) (lf 3424627) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464596172608782356) (lf 1712209) (lf 59930564976683)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 136903762043081) (lf 25233924200)) (node (node (lf 1026915284316102818) (lf 138555109113976) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 97322144410151951708749891) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947558) (lf 5704933395) (lf 16980484331)) (node (node (lf 2214846489) (lf 126456320278586) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 1794139) (lf 2072763)) (node (lf 127005875314855) (lf 11953940565911115702338) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 6241787981) (lf 66527500755017)) (node (node (lf 120407060603027) (lf 126454038577176) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 53332555817037) (lf 141304224751841)) (node (lf 89464347826474012186542088) (lf 47833655337027) (lf 123710025179345) (lf 3178801)))) (node (node (node (node (lf 145138219417609) (lf 3522875) (lf 145138219417609) (lf 145138219417609)) (lf 58827831894059) (lf 127008023109831) (lf 6913024035)) (node (node (lf 10256777044239291965458) (lf 3539303) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959873587) (lf 6375989319) (lf 136904835899593)) (node (node (lf 12684861589) (lf 102266661453876) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 122060287959238) (lf 15906513073)) (node (node (lf 10773348923201055662114) (lf 128657893703776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1441185969646010416) (lf 139103322218715) (lf 3211529))) (node (node (node (lf 1695903) (lf 3375433) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 110514274869385) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 1513254010252525640) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 125356540198966) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 136904298930389) (lf 206716307046456)) (node (lf 56627600613411) (lf 111063963566275) (lf 9298167940976408625308) (lf 3326229))) (node (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 6107586627) (lf 130307900350669)) (node (node (lf 6509830173) (lf 116561655005256) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 52232909905947) (lf 138554170359994)) (node (lf 127005875364007) (lf 117111747289283) (lf 122610245099679) (lf 3227941))) (node (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 7315628109) (lf 66527500738601)) (node (node (lf 981886983952629915) (lf 1245208) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772715033) (lf 120960776315076) (lf 16040943823)) (node (node (lf 3422871587) (lf 138552693194836) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 68725718605909) (lf 3162371)) (node (lf 101716168335525) (lf 56630687899719) (lf 141302345474265) (lf 3227955)))) (node (node (node (node (lf 13423018121) (lf 3408193) (lf 13423018121) (lf 13423018121)) (lf 96218878664867) (lf 1646665) (lf 1876069)) (node (node (lf 100615985504407) (lf 3309933) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 14027448519) (lf 16712016041)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 122060220711062) (lf 1153052362329948336)) (node (node (lf 99517413499043) (lf 128658162139236) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 128107132035269) (lf 129757943210180)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366442524836) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 136903762026649) (lf 136904835801273)) (node (lf 56628540137507) (lf 46734412128323) (lf 53332690034719) (lf 3375385))) (node (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 51132995624981) (lf 15906676909)) (node (node (lf 123705863954585) (lf 125357748158536) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 12765570287955624935450) (lf 208915598639164)) (node (lf 1384489) (lf 125907840344261) (lf 1843297) (lf 3408169))) (node (node (node (lf 810733705035423890) (lf 3539297) (lf 810733705035423890) (lf 810733705035423890)) (lf 1450033) (lf 14832738507) (lf 136904835916005)) (node (node (lf 4093911069) (lf 109962437656616) (lf 4093911069) (lf 4093911069)) (lf 3825639449) (lf 120960574849172) (lf 131407411994799)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 53332555767885) (lf 3227907)) (node (lf 128104984289447) (lf 12027664488512367419458) (lf 9445746397716005191888) (lf 3473717))))) (node (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 127007083520195) (lf 9445746396616225063072)) (node (node (lf 30238650343447) (lf 3457381) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 15906611405) (lf 15638257833)) (node (node (lf 10805813403) (lf 125355600674856) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 1540282755446358038) (lf 17248936145)) (node (node (lf 29140078338083) (lf 125358956118106) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 1679517) (lf 3457347) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 12101424440460528091144) (lf 59930430971973)) (node (node (lf 118209782145171) (lf 3482023) (lf 118209782145171) (lf 118209782145171)) (lf 29140480991253) (lf 14966972615) (lf 61030211084363)) (node (node (lf 2080595991) (lf 1474612) (lf 2080595991) (lf 2080595991)) (lf 1116994424628740248) (lf 123709622509769) (lf 679987)) (node (node (lf 125906229469349) (lf 1884262) (lf 125906229469349) (lf 125906229469349)) (lf 5570617411) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 5839167571) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 119859250413626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107771) (lf 8265118743802991411352) (lf 1153058409375531192)) (node (lf 127004935774371) (lf 55531042086981) (lf 12913153249393756454942) (lf 3522841))) (node (node (node (lf 10182981059645553156114) (lf 3391835) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91277957943850287122169894) (lf 1679437) (lf 66527500755045)) (node (node (lf 102815008792731) (lf 119856968712216) (lf 102815008792731) (lf 102815008792731)) (lf 3825655861) (lf 1531270608053633044) (lf 9298226494919463764140)) (node (node (lf 123156108116120) (lf 117661971955796) (lf 123156108116120) (lf 123156108116120)) (lf 139100905971885) (lf 999920078253801626) (lf 16980484285)) (node (lf 57727649128485) (lf 1026937276964839618) (lf 1585320401457348640) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 118211393151171) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3408231) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 6376005711) (lf 16712016101)) (node (node (lf 10805813397) (lf 138549740404776) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 122610110881943) (lf 15906709713)) (node (node (lf 55528894308389) (lf 1785946) (lf 55528894308389) (lf 55528894308389)) (lf 4228358193) (lf 105181121517887267174711324) (lf 3547567))) (node (node (node (lf 647215) (lf 3342661) (lf 647215) (lf 647215)) (lf 1417261) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 963870386017198226) (lf 3473779) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363446580124630417428) (lf 53331750412365) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 119311441666201) (lf 206716307046456)) (node (node (lf 1026919682631049378) (lf 2031736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13356277955) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 50032947060803) (lf 13208337187768711561254)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835947542) (lf 6107619411) (lf 15906726093)) (node (node (lf 53328528793625) (lf 128655343566906) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 52233044189259) (lf 1925339)) (node (lf 100617059360931) (lf 112713432342723) (lf 123710025162959) (lf 3457315))) (node (node (node (lf 99516339626131) (lf 3162463) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 7315529805) (lf 66527500754985)) (node (node (lf 102815008776339) (lf 128653061865496) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 121510599237781) (lf 1648378493627121710)) (node (node (lf 3422855203) (lf 126458065109076) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 68725987057755) (lf 17249050849)) (node (lf 89464347826477860678582280) (lf 56629748359235) (lf 141302345490649) (lf 3211569)))) (node (node (node (node (lf 145140366901257) (lf 3277119) (lf 145140366901257) (lf 145140366901257)) (lf 58827831861283) (lf 963883583378350274) (lf 7181459523)) (node (node (lf 87421443301523) (lf 3359083) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 7449731143) (lf 136904835899561)) (node (node (lf 14832345237) (lf 109963242962996) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 122060287959190) (lf 1153052362330144976)) (node (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969646010400) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 1695919) (lf 3408201) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 1513262256791076940) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 123709622493337) (lf 141303956185305)) (node (lf 30239724216359) (lf 1613893) (lf 1826911) (lf 3211543))) (node (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 6107586579) (lf 130307900350637)) (node (node (lf 6509830169) (lf 117661166649416) (lf 6509830169) (lf 6509830169)) (lf 8389107765) (lf 50033349713947) (lf 2072701)) (node (lf 819750800968704162) (lf 125907840311491) (lf 1008928926708908190) (lf 3309861))) (node (node (node (lf 117108525703317) (lf 3440993) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 100344827939109294114947140) (lf 57731139051561)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136297) (lf 990910679573102740) (lf 16040943791)) (node (node (lf 87650737709102135901454371) (lf 1736788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 51133398294557) (lf 3187075)) (node (lf 92919941079177) (lf 56630151012419) (lf 123709890961569) (lf 3375413)))) (node (node (node (node (lf 13423149193) (lf 3440961) (lf 13423149193) (lf 13423149193)) (lf 102815948431523) (lf 44535120453701) (lf 57731139264549)) (node (node (lf 118208171548823) (lf 3342701) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 14966989007) (lf 15638012073)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 123709622509781) (lf 1153052362061512880)) (node (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 1812111379) (lf 3539273) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 114912455598217) (lf 129757943210148)) (node (node (lf 10330428900450345582600) (lf 3473785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366442524820) (lf 14027432137) (lf 59930565189677)) (node (node (lf 14966579355) (lf 1490998) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 136904298930377) (lf 140754200363224)) (node (lf 56628540203047) (lf 55531042021443) (lf 53332690001999) (lf 3408153))) (node (node (node (lf 46732801155093) (lf 3473751) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 102264782405656) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 46734814781461) (lf 16980484301)) (node (node (lf 123705863938201) (lf 126457259802696) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 12765561280206010400794) (lf 1711436585126035516)) (node (lf 26940786663461) (lf 125908377215173) (lf 53332690051153) (lf 3424553))) (node (node (node (lf 954848893111279762) (lf 3309923) (lf 954848893111279762) (lf 954848893111279762)) (lf 3288719401) (lf 14027432133) (lf 128108608659657)) (node (node (lf 6241394717) (lf 116559507521576) (lf 6241394717) (lf 6241394717)) (lf 8120639541) (lf 990910679573102740) (lf 1076488969238724782)) (node (node (lf 93469629776035) (lf 128657222615126) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148527) (lf 68725987057749) (lf 3260675)) (node (lf 101716168335497) (lf 12027736546106405347394) (lf 8302034753247350751392) (lf 3506485))))) (node (node (node (node (node (lf 141841429446674) (lf 3473719) (lf 141841429446674) (lf 141841429446674)) (lf 8560081976655523119240) (lf 118211393167559) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3506533) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 10537361557) (lf 126455112319016) (lf 10537361557) (lf 10537361557)) (lf 8120639529) (lf 1540278906820018198) (lf 17248936113)) (node (node (lf 55528894275619) (lf 126458467762266) (lf 55528894275619) (lf 55528894275619)) (lf 105015844192430) (lf 68725718556701) (lf 3449251))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 12101532526851584983048) (lf 57731139018789)) (node (node (lf 118209782210711) (lf 3359091) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 16040714439) (lf 59930565173323)) (node (node (lf 4228112411) (lf 102266795671606) (lf 4228112411) (lf 4228112411)) (lf 9150418326558640242840) (lf 136904298930391) (lf 203416228479026)) (node (node (lf 125906229502117) (lf 138554169589866) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 5570256915) (lf 3244369) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 101715631349897) (lf 3375485) (lf 101715631349897) (lf 101715631349897)) (lf 30239992635415) (lf 6107603027) (lf 13429720636300764741676)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 9150593986187843141784) (lf 2072811)) (node (lf 100617059377319) (lf 11953868503918762827842) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 86321931657363) (lf 3440987) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 5436448843) (lf 57731273498697)) (node (node (lf 120407194837147) (lf 123155503644696) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 1810525) (lf 1153060608667254972)) (node (lf 89462576903014139050622984) (lf 1026937276964864197) (lf 1585320401457250336) (lf 3457325)))) (node (node (node (node (lf 13020446866) (lf 3391803) (lf 13020446866) (lf 13020446866)) (lf 1400875) (lf 127007486173379) (lf 7181492323)) (node (node (lf 10256632915856673923090) (lf 3424615) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3557187619) (lf 7449747535) (lf 15638241481)) (node (node (lf 12684894365) (lf 1376296) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 119311441649815) (lf 17248919761)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 123709890978005) (lf 3383707))) (node (node (node (lf 148439304618014) (lf 3162439) (lf 148439304618014) (lf 148439304618014)) (lf 3288703019) (lf 119310502125765) (lf 13134550210374361710628)) (node (node (lf 963870386419859607) (lf 3506547) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464594523139899412) (lf 53331750412361) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 119858981978166) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 136903762043033) (lf 25233924152)) (node (node (lf 1368103) (lf 2064508) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 9298167940976811278492) (lf 3227925))) (node (node (node (lf 84672462880915) (lf 3424597) (lf 84672462880915) (lf 84672462880915)) (lf 12684992677) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 5839151171) (lf 15906726061)) (node (node (lf 6509830175) (lf 138550948364346) (lf 6509830175) (lf 6509830175)) (lf 68723570860061) (lf 51133398278219) (lf 1925307)) (node (lf 127005338427555) (lf 117111478853827) (lf 123710025162911) (lf 3178789))) (node (node (node (lf 117108525670547) (lf 3318163) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 6241755205) (lf 57731273269289)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 119311307415701) (lf 1648378493358686254)) (node (node (lf 6644080675) (lf 128657088397396) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 53332555816989) (lf 17249018081)) (node (lf 89464347826477860678565896) (lf 47834058006599) (lf 141302345490641) (lf 3244337)))) (node (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (lf 10994520702001000833058) (lf 1035941177416278210) (lf 7181459491)) (node (node (lf 100615582834835) (lf 3391851) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 7449862223) (lf 128108474212521)) (node (node (lf 14832607389) (lf 116560312827956) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 118761685827734) (lf 1153052362330144944)) (node (node (lf 99517145063587) (lf 1835104) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969377509408) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 13825851550) (lf 3424585) (lf 13825851550) (lf 13825851550)) (lf 7315267629) (lf 119310502125705) (lf 128108474179749)) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973625493) (lf 14027448521) (lf 1941613)) (node (node (lf 14966595743) (lf 128655075131446) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 136903762026697) (lf 141303956185273)) (node (lf 56628003282983) (lf 46734143692867) (lf 53332690034775) (lf 3227927))) (node (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 1744981) (lf 16980484325)) (node (node (lf 88521357631641) (lf 119860189937736) (lf 88521357631641) (lf 88521357631641)) (lf 8389107757) (lf 12765570287955625001034) (lf 208915598770268)) (node (lf 1035923583082487970) (lf 125908377182403) (lf 1008928926440472734) (lf 3162407))) (node (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 14027432139) (lf 66527500509225)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 120960776315028) (lf 16040911055)) (node (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 68725718605901) (lf 3195139)) (node (lf 128104447402149) (lf 56630687883331) (lf 141302345474257) (lf 3391797)))) (node (node (node (node (lf 630813) (lf 3473729) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 118209782161559) (lf 3244399) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 16040730831) (lf 136904835670185)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 119311441764553) (lf 1153051262549885104)) (node (node (lf 125906229436579) (lf 1867876) (lf 125906229436579) (lf 125906229436579)) (lf 5570601027) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 3422724115) (lf 3490125) (lf 3422724115) (lf 3422724115)) (lf 90673421238059478307651620) (lf 128107668906181) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3506553) (lf 101715094462613) (lf 101715094462613)) (lf 101167217803412) (lf 15101206733) (lf 68726792478797)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 123709622395033) (lf 140754200363192)) (node (lf 10846928735012546469922) (lf 46734412161093) (lf 53332690001951) (lf 3424537))) (node (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 1053955576194228418) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 109961363914776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 51132995510293) (lf 16980484269)) (node (node (lf 88521290514584) (lf 128656283091016) (lf 88521290514584) (lf 88521290514584)) (lf 103916399665325) (lf 12765570287405265141786) (lf 1711436585126035516)) (node (lf 22542605918217) (lf 125908377247941) (lf 53332689952801) (lf 3457321))) (node (node (node (lf 954862087519248530) (lf 3375461) (lf 954862087519248530) (lf 954862087519248530)) (lf 3288703017) (lf 15906513101) (lf 128108608659625)) (node (node (lf 4093878293) (lf 117659019165736) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 1761367) (lf 17248936173)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 53332555767837) (lf 3293443)) (node (lf 101716705222821) (lf 12027736550504854511682) (lf 9445746397716005191840) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e6e03b80d497330d542f2875b172f295c4394b95862e034a5c9c60f0c912e4614582a8971b01445c64ad1813e2b425c7c32300ee0ca25c6c3b509f12e2e0c68a04971306343174b878a5e2ada5c2c6b70c552e0e270888b10952e0620586870a56111a5bfc52b0e852df60aa85e496f70174156480591762012447c8bb111d2de60c682a9146a281a5bbc09f01a52dd61f4878e9013217c43c880896e7216446588a896e321cc2f249db898a0fcc1e1850313b61382542c30902aa1cbc2f288b9950a22e25b7c33d0eb52ab65568b5e96db06341584b6b86162d9a5b4caab11692d9e33b873096cb02242824b63898a1382565c6711596281a5b0c31b0e7d2d7e26284e296bb05342f34b5b916e1cc25accacb0c592d5e4fa862c937b1c9c4de873096ab07443304b5383a2197a5a8c3090e5d208652582b08f1b1e344104b4f82aa004418280bc969b05fc15f4b4b85260b324dfc9bf11052d26332872a968f0fcc3264b458ace13ea0eec2cb03ba0e4a5a1c07705812d061e0862a967f022459ec37305992cee3b687668cab19541704b398d721d6259bc1b90c992cd626484cb13ad27464e882cc9667182435d83c50c552cc63408b2f8ed21cfa400c80111aa1eea596c051057d2cae14987269653141c20f80b88eef23143bb47978f2e00ba593c3e90a0d2c960448506964708e411a8398964322d43954b1f80b20aaa532c05d14c92c7619f83949637055405d4b1985fa0a3419f82a88f2b1e540104b1786061cba58ac35505fa2c4e582875a96231314587c05d09c52c3633883c30c551dd6521862a8ee71dd43b94b0b87e6140a583cb07117d2c2602e88d1160f29142714b05919a1e1e3c388b90e5d2c0e1aa875a9603017415549c1878618ac4e0888295ff0f0c315888509c12bf610882150ab2155c06c80dd15f7115422789d686db28d4316436b86da008c1b54af98396082a57bc47f08fa18ea57ac1cf0cbd2bce37c81cf0cb52afe2098abe95e3039c2b24aef89020f82576c41115d2196428d86f90dee2bae053803695d300342088ae78cb22b9632f86f903a92b8e57189590a4e2552571c52b0a7a25e2570c48107c92b7e37c871c95bb258c33a899e95b70bfc56cc01101792b5e4c0852112e916762cf859c95ab14fc3014ad388121962568c5230a2d2b3e2058516959b0bf43974acb93ea1caa564c71f04d61c52563c2f10e5d2b1645b872a9587072c16e4ac194de1caa41cc8a510712afe37b8658957b16dc2f24abb947622da3c5c8530e5a1e2c45f4ab987ba13e255bc31d0e812ad618e873e95670b8c3a04857835e0b723c7c78f10ae140a558c52f0e852abe34c874290b722ec42d4aad93b6140a555c8d510ad20563d388a110292aa60d286910c792a9e1f9864890db069434886c90c791eae461886c8f0700bc3c187aa954b0d2c19a4aa382aa02f2426c84d119621ca550c72509c92a7e1d68416953b0c443a14a9b8db200a23eec8bb0fb92a6634d8742952f2a443ad4a959486281a549c3dd0c75273636e89cc952326fc3fc4a8f937e213a546c6070c992a2e0e5865a9513102c32c4a8784e600da542c78710e92a0e18887409503206c3fbc8cb0fed29fe335873094fb171c28a4a7b8d361cfa53cc8351103232c4404a77917e1f0e43c87c294eb1a6439e4a7387b213ca538c80111aa2062537c78711711f1e46187c694db22e445d881c94d71a7c51c445788ae0eca534c68d0e79299e1ef802894cb13142724a6386220b6a3efc3450eb51e263c487de94c31c9c3fa88d5114d297e1e984f294bb1b8c0144a5b8eb6296645b8a579196232252ac5210e85294e340873c94a31a6c51c4a15942a07aa527c5d30a3529361548a4b94961fda3ffc78d0ffd292e3c28a49916e1cba523c30d05b929163c5885294871394442c885114a2142520c2ad147f214c51ec8790ff928ee465884c94730c6c3a14a378c5e28d64f487fa9467149c5064a318dae18f2517c649145b222c45a4a2b8ada1d6a514c3f10c91289e41c88a511791f6645987d8901b1e3c4064a258816285a50aca150fbd20ee3c5883a94471da439e4a218a6e1cf250fc3f90a06125c3244a1d8816197a50dc60f0e4d286626685c107f2140a50bc51f0a2d28563c488bd0e61284e39889f393e61fda508c31105b9283e3408a0d8ede1cf2505c3f90c1e1ba43244a09851a0d2c154488b91aa222a503c3c30c5d2816303862c9407131c3934a018a4214524ffc63f0c7a120c36d802893fb18fc31e848307c127de25389f693f7182435c86ac93f3231c44ac8d5112927de13b80368d67182435949f5910227ce46588b693e3201c448c8a5112127be0dd81bd138b271400349ed80a2138a4f5c17f0c8127a63c4888493cf022416649e5878613824f1c1b905952786473854312b1276e4ed885693bf1e143fb82aa93bb1e1442684e293b71e3c42549d98c8218ec34a81a893ab198c39e47a3800e063c4ea459d8b3a00a23cbc7a30ef300843bc87968ee71dcc00349d7800e2756010877311861e524e9c2cb13a322d44e7c8d51001273636f802893970d543ac49c98816144a4e3c3c312b127160178777118a1e8a4e1c7a3005d27063ab89bf8f0e23324dec8a711aa22d24ddc3e90c9926e604f8516936f072c32f49b580ee13e24d9c30711ed26c617882fd1221) (ReplayFast.packedGroup 6 0x19ec32c461998fa26bc492861b18d20a344d6890f1302263418084cd0e5e22dc45a87f7104a2aac2818505074e0cfc58c82ab02fe060401d877f146232644d486190da20fcc3208c9b87ba258a64cc60f0cf2269264bc6d70c7532561eb83b2992719e432c4c7d98fa267a648c3010e5d323e43789f3159931f64c08c7d131932360318c8b8efa1ec211fc18b068209fc108823e991314ec643c3170e8131f663e8924990b020416d4c8381ba275a63ec90f051a133463b8c7d135d32061b9893c98ff1a1c39e4c7d8c1231ee3a389a887fb0c0414684c50ad21cbc45b88b5117e28ec4128aab10ee140c2f183a70916138c2708057083a11a41fe4c79851a209211fc6bd047d20a618b873e87fb0f24414882f0ee6184c1fe4c778e4e31d63ff886e90631fdc437400789220ff4003883098e70a3451d87f7104a0ab45eb860b0c1a017c02b83470ee61e54638c57b18df0f142704c6d860e0bf447a4c6b98d60bd4180891098d723d417588f690df0cfc4374c69932e26042db898c98cf0a4c1654c6589f20eb428b4c63893a12942234c6186e6317e1a2839298bb296459c4c5b8112142217bc2f711ee0c2c46d42f785ee0bd446b4c59926e1ae44994c57932e15b44c64c55933e19cc4874c53953600a41ef864084e309c413a817c98a31a0c32c4bef8ce622e259bcb3717bb26a435c899e966f26a4461899e91ab2dcc35c862a919726a44cf88c5868a2ce2461c6090c5522ee4cf890f134a2cdc49e48b38062175a458c141015522be45788f705de235a457c30505da236a456c4f9022a13ca455c0a505b5229600488a48a031404167483f82f220fa453c18d1411229603888a1857e0af412781aa90fb14dc43cc6870e8521be14682f9031a0aa2432c37305da0e4a431c53710bf1a4c3a1484182aa0c141cc483f848606a2413c18b1409205e3348bdc8043205c0104007902e001a3d9c8170f6500be437802e8eff21bc3bf479b91421e6a3c0c8a10f011df6450877c853b22cc14e477b91661dea3e9c8b30fa51ede45987b68f5f22cc3d747d1918a1f423f1c8c30fc51f5e46187d68f9b22ec3e6482591962fba411c8cb10c9203e465880e8f5323543d4481391aa218a3f9c82310251f1641187c488eb21e423a479f90f21e7a3f4c87910bd0eae45283aa847f229411f4175914a05d2393c8b10e4d1f9e45787268f9b22ac39347a9914e1c9a3d3c8ad0e4d186643e86188933210424c4475907e11d21d5c82507551e7e41383aa853b1fcc14e42658fd2099211fc7e7047d05d63e68174805f1ea4017479b8f4e00ba010c79f00411e663cc80208f031e6c01040078f02001a3bfc77f000d1df63be80068ef71dec0034a038c12280a5bcc67516f12bfe3338afe945b181c5164c25863e30925c5c66917152dfe3498b7e97b711e45ed4c4f97f22632626c6950e85286e0aa82fb072922a646588a91435127e38b849f0e3d312e00b844698930ba44f34899914a2262623cc3d0e5d31160fa844298872c1459c4c41802e03523fcc8bb0ff1225e4658896987f0f6c3214c3d919222da61dc4cd12c930e636686cf00511e863d0802e98270fcc6094b9387e62e4a61bc583186b0d743ad426384c609841654c3380b20d741554c3182020aaa3cec02110de1e72617c4cd0a0530b62b689669857295c42c4c2981020b3a40ac815005d1dde3bb8006905722cc4154c2780a20aaa612c69f0a861d12611c56d0ead308604488e0983f0024026833b0e9e089a464c8cb11921d6260ec5430e85306e0dd86130c95306634f87429827304c3244c178d2a1cfa60ac4cd12cd304e390850698230f6c31d4a9b8db62a6a417c8c3105d303e0e582d8981b07441704c0b8812197a1c4c13f028628021c3c38900620e1a5e4c8cd10ea160c5e4875a9813105424d84a70e31301e1c289f6980b0cec3a78271044d300e2d685ab0051169e2d385a9005130062de85e70916140a5ffc025004e0da25fec143071528b6332872d145a19325fdc2bf0576044c03e4bf98ea225425fbc345129911fe23f84c295ff181c57f4bf585da2fce149837305952fc634d8b6097df22a43934bed883a178a5f5c1990c7929e653c842697d3131c4f24be78a5629d25f2c18d078622125f1c68d0c852f86146828b124d2f7e29084f694070f0c501862b13d222b25eec18d17ba2e2a5b9c6070c122682595cb2b16e62d923d0c8c30f412f7651a82a897b70ebc22f4bd98e4e2dcc281408f805e023c3d388a10f712f5e14682a8910b1384442862e97ab1ae43ab4bd38d6e1d5a5e8c33d0ebd2f3e3788658909f22ec42748839176220a3dfc8bb0f7d2f1e1458b0305ca2f1a5e6c75107152e263038669171120de45d88369797147c4e44bc981f617925e3c8cd100a0b32405c82310152f160aa85e89787224442e4bc1838a196a5dfca590e592ef63958bbb957613825dcc68f152528f60d2867f0c7d214e4298a3d05552ede40482cc976b182431642c98592193a5d9c2f10e611e963d2802e97630fcc2834a2f945e1caa5d7ca590e552eb633c863a975713342db8b6497531b9c38d48b982aa179445c873290ef21e443b4ba786aa2c4a329c3d70c76194c1d94ba582aa2d945d0cba10bc91e163c288c916052e8e335872a97432aac4384b378c0e2cda5cfc75b031a2e7646987ff0551)) (q (ReplayFast.packedGroup 6 0x1aac3cf87e6874b2c141a58b03186e1d642b3858114960d2c4ba8bed133e0a343c3881117ae0d1c15581810f321e7402887af0fca13ec1da83dd0e5e258c45b88bd0cee20e468c80631a12004421383a7074a209268cc03d00820ce4412825d1a1d345e2c4878110d1331e146834b186e233446387f9101a331a68acc37152230ca657c581195d344e01d84d10a09344625785e69a1f1aa410c4d0d87ba190a685c3dd09e534265eb83471a0f06044eb4d0587ae13ca681c28d068e0aac3c0803d0f960382680ca4b197d33fe05a8997121e33f617c857d1606233453787f9109e0a341a5872f17ae332c1a382ab114e26b40bf818100ae01744cf88f3197a26042628b630f9a0ed41d0863f0ee61a4c3ca8cfb877e258a67bc28d119a231c3fc880d19ee0cd267cc52f04c933de1468ccb0556015c0704cf58996015c2714cf391221e9a24ac4950a0533ae3d08ceb138533c6304891e99df016c05e4ced8d062a22675c79507761dda674c7fd0f8629143fd883913d2017400883c319ae2b6c2f0842a99cf0ed431f4ce58efe10444fe422582f60892671c86f133d3386262898099bf14bc64347c98f921f2c3bd87810af60eea66eccd90a36336e2e88036959f14b45674cd9882600da66bc3c30cea13843908a0699ab096c13081e8877713241dd84e083bb22d446089cf0f1a0772669c3c309d13346295844895032a041554ccf898a1412666c33f029e0e5265bc57f196d332e14683491993017c1554cc7855603e419a4cc5802207b2653c63f0c7605dc6534cc3807a0382660c6c918e532ee008842a98e719e431e4bed831a19cc5098bd6960f063431940b5816a29a63a489ae8b1b0084435858c816b02d44924467908612ca1d4cb070e5d05d62b88c6e816b265c0ba80b5121e26bc4ba898d098e15a41d489ad06021cbc45b8a3b0fee1384233899f16320ed40bf86d70c81119e0c68c72875325d42b484c7121e0a345f6899f197a23cc17f805d14822c3c1d4817f10aa16d43e28a690a56258c00880b901021a3431f89fd075a146a1d4c569098e0a345208b0f030206244258a3b10261ea443985590aae178c06c80dd0752119c4eb4bed851a063465d88f30a5e1cf443787f50f52181c5f64cbf86020d1e146834689bb0ab439084dd0c5d32f62978a6899770bfc520c05d14822c3a65ac4c909961dca4f2c4c70ad227920bac175132d31ee26a877a9637148439e4831831a32d2352c67712b505d60ba80b5133e243c4c689250d4a16d443782f90ff61ff43ff88910f86230458d89ad0a42280439e851301020fa44184b1b98aa1cb2418c6990e821cf4331890f12c620c452988ba90630b8c18b88f300222c6a352c925135e243c4cf8831135a1a9463d486590822194479831712791a96290873d0d4a31d634c89628d4b148439e86a517db1a044d246a58e7a198c3a082e30d4a31d444446a5831a0a343048cb5111a21cc316862f076a13e427980510ace0ab43fa88130f522fb4324864d0dd61a940d9855b0dd20ff265ac8810fee18bc5c682ac9063267c4878c5506021cb441888b682eb05d44cb4afd8a46099604f851482eb09942da8afd016a26b448789af131a24943a383010b7216ec4d48cb517962694336872d116e05d445e4cb5921e0c044b186770e5e22dc45e87f702ea32d44d24cb98c2a32ae269882482eb2244146860f104a13542698ca10c961bac3d2877b042a06040ba4ca1836e06cc4e2426595fa02d44d68997121e26bc4c689250e8e0c0414689a919562694336860f0e5a22dc41284d509a609946504cb3867e0aaa650c925060219b439688b70fee32ca132c9ad121e0c044d2866d0e5a22dc3fb828d19420f7428f84f904ca014460182ad0dc627aa650c9ad121e0c044d2866d0e5a22fc43b88b70fee29bc4b1828d0602135c19f8b1919420aac0c088f30ee6148c3d6826500c6159c65bc1530bc932ae48783010cf232ac4b18b67116e1fdc65ac67919671b5c31e817f163132c62b58caf8962178a656c17f0c7932ae5e58a25151212a40a085d4995318fc31d8ca784a206a2652caf70985099613284f69947027c16d4347868e31f60c482a895fb02d4433c52114d10ff626a84d301b62712132c4f300a218d4155833d0ecd02d663e8265135e186c63480b5135a265c487898112ea26341fe89248f1f1e3c45a40b598d2265c4c08975131a24942b484c5051a1a343a389a910ce183c5ec88250f520fa41f9885910e6212c4b185050bc6179427184e1095602d41da84410a8623ca433c28d130225d426289970ad21cf439f886711e6151402e841b16be212c55588130f52140c28285570c2a185c041800690cf0b8c1468317127a0dcc19f8867109e1fe42708ca317ad219e408886715fa0cca651c3b502fe18fa30cc05d0ad2138a132cc7d0c3226bc6348997121e26044c68925051a13343468265134a1d1c4d4860f17b20fcc510896284cb1334146868d05f20cfc39e853b0a6e23cc4b1815500221d1c4d48ca10f7e1fe442d87cd01762b6c5eb85030c2a185c043808300b205fc0c483e907de1ddc3b9863f0c7a1e543bf865f13860ed435b856b089e12c437381af06ea09f4109847504c932860aa833f103a21d450d88410bca179c1ba837704fe15bc2b58c9f895e1e5a64ec68d0c79326625384148eff) (ReplayFast.packedGroup 6 0xd2c14682ab00a207744b1890f132e0e9427c8b03076a233446988370f1a219413e81e503c6109c21584930bbe12c41ca837306ee24f44e18d230e860c5c47943cb921e04744d68a0902fe0d2c14682ab03ba258c26b83470c36265c1e5853b15ae23cc619805302aa2e642c0879d1a12226c26783eb0a062f6442c861514ae1b1c3ac43cb80a20d2c4878997074a2c0c69688d111a612c425788770f1a2c7c2f288650ef2053c13e89c2874b159c27b41dd8d260f2a08ec301174e265c1808d0f0ada0e9408e40b5816a26bc3b481dc959b13144c0852f19f2145449e808116792196487884107322194479814701aa217c00e43a782aa018a0eec90f135a324445b87f719c626bc0ee83a690cf1d244c643a7932e243c4d68c91116e1fdc51d88b512ea0a34180833f0556015c5c48867163206040bf86d70e8e26a43a483a70c8226341da858d898e13821d3c57b09b61e643d486150ef5077648789ad060226bc146833f0e5e22dc45f88c10fee1f0c3c68b19074e16d456688f30b1a2bf449e837303b92b3619f890f135a0c0458c89970166055450d884106560dc41b981e3127a321405d458d8e9231a21d3c997121e26b418089af0e5e22dc3fb84d70b1a23cc69b8acd131a0e9c4c04acd8a46243c4d68301067e2fb44cf828d0556014439784f709f222fc2b383dd10ee00742f2814701aa033404f8322874f0cfc180828d159a133445b88b50f521fdc4118aab16320aac68085030302344c1d38c8c9a6f23cc180833f051a35142918d3700a20aac4f98c909a8b0cfc180828d0f0e21d447984d7132e260456688b7116a1fdc5558b19055606040288d131a6e14e44b18b1f00c61eb43b98d4387d634ba58fc153020217922c6c301067e2fb44cf828d162e2a140aa8867116e22f445a88bf11821fdc41c8aab0f8621dc3c68b1905562c7c2f3839510820144029846b06e60dd41bb81e503c616346848d230176134c3da89c31802024a6a0c3dd1a7934fe02884fa9a7b147c2794d3b8076024269cc52309ed326e12c81ec8b1b159c26b858d08de11ac27d8cbb193534de2cc84f690bf150c42f4d3594ae200a548ca91160534ce17f8b009a632a441554d2f899e140a68fca0117be012468f4d2d96062e5c2f14d2b955620ca694c6c50f29349e262850290f3150c43c4b95813e14bc5ca4d258a562722691c2ff163e0d1c3bc4d218a6e342a68fc52117be13cc65e807b075a1594012874d1a3b128422f4d1987ba1a3c68ac6c90c75343e2be8ba6946319e45184d018ade03642ac4cff8022109a67ec13d009d331e2f3846b0bc9330e0e98660997b041c025807a99670a3419f8a1b066a203c40d4349851a0d22618c67d15110d261a48c30985b0cfc19a4bd786062c5c02e88b70fee32ca58fc28d06922c7a5c4c3010e5e27cc66548678602340205ac0b51249177625783ef08511136362882682530d140aa8394824b1cbc45b8a570fbd02d605a8125121e219c4ba8129121e0d2c62b8b03118e20341468b89131a0cd406c80dd10ce25d446888771026233453787f9132e2f5c1a382ab114e06044cf872f135a17745be88f300c632f43d687b113021dcc3c084cd089a155a5c4c90f10ce25d4094890f10ce25d462b8b0311a221dc4668a6f0ff2265c453899f0e5e26b42ee8d1d13ab2df4479486799fa265a355c57d185917763468b1b18d10f2e1ee863e873f1de43cc882b073d08ce08880d4824b33fc4878975024a04a6173830105fe24f44d68c8911e5049667f8975121e265c2a5828d016a0d2c1e58cc7023a26b409487fb0fea1ff43ff89e91072273c40687c311a60cd41998b030eb208cc2c087810f96010c166893d191223cc5c4853712c6004405d80b9029a330a021c12500860382094c975023a26b4663828d06960aac09488cd118e234c402880d0f1a0cd450d803d12ea23cc031853b190e1eb449e87c7059a0494070412986960a341558051198e2c0c3ac85670b022f7c27b84fb130214ec29b83b511e6258c02980111a12133c1f585dd068e1e743f28bd703020a3419a83331a0600ac0948d0f17b104765258ba706960a341558051068e25d45f6899f198e159c2c0878709f61e6440883dd0f5e0cd439789631a0600f445f8125023a018c3e1801101750f2e67f8975121e265c2a5828d016a0d2c1d289ad0796233446388d10ff220dc40688770556229c4cf8d1d11e61aac68a88668d5716043554867851a1fe415588f300a6243c5eb8181068e34643ce8d0906721f9412e82190c2a1f34267886713011aae02889750d5614dc4b184b117891aae27c83b507ba258c00884b113a90f2e4ba890f074a26b42a5834b160630dc3ac85810d561fec3fa87fd13d220e455587c307961b04312c74d13510f2e4ba87790f3220ac68e88f317122b5c29b8963002234841ba839f9a3e270c25783ef084a140c2148625073e0f2a690c12b024202ea212c4af07de109268fc12f0b7a270a5c4c56709ee13cc5c48051076a258c0088adb0bc227564ea842a9a3b14ec6438c80971313cc1da8d0b18fe267c5c489a49a37181c334862e8d57159c1468bd7068e0aac0c0879d00a21f945ef84f709f6260429d8537076a23cc4b180530022342426783eb0d56346419c85dd902220dc42d84250bba140a68cc1271a051aae12e82191a1e))) (q (q (ReplayFast.packedGroup 6 0x38ce3108d589c6304fc0554d2f822601ea1cec39d1a5d38be24183e29b370c246cd47878f0e2072716c10901e138ae30787cc94270bac1458a129c530af4160831b03551e8e1e283bd0f453356303818b140a33547144e278a0e124c2824a05940a209c7134e299942270c0f482370ef133560db8cd50c95062e0c58e278306275a712c187051e0ab2711c089016d31fe29e8c7e95772aec2724e21862a29ea70fc05d14852a465488a089c3b211470dc011197637642134e198d8a0d5c3ac4e178e02180270ac6851515290e33a83c314862fb2709c76b1c2314f439e435186a2063c1584e0f87e6383626685b70a0520562e98514870320541c04e0b810e170c6674e0984fe062c0f44e078cd20fcc702c3c319fd380e2608d789be700446f94817867e0a3440b4d7b9af6311a700c35d00b20ac26ffc57317792fb60c68bed0e46281a6fec3b90c1618ba6fdcdef189d215e04088569bf306bc1044df782aa02da6fac791002537ce1f684269be315f46dc8725161d37be26685b70a0937b62be8b629a971a246a54deb8ce61caa6f4c09f0a5229f26f3cb051395379613981d69bc7295c40d4de1861a0afa6eec25f1bb9377e0b981690551377612b83929bb7202428344cb852e132c4124dd9891612d26ebc5e9091a12ca6cac3c31b2a2c326eac5730eb5374e3b48a529ba3131c2b984e298fb0d4463e4dcf846a0e4a6e6c52309f1372e2be8b029b930a2c172837b011a0b32683c1891a0d33261a98cc89b8f1cbc536ca6d07292c761728373163937163d087eb0501370e09980b09b831a243a14dbf877a1dea6dec4c7075136ee1aa8cea9b730d5402e857d1b6d34462de8d10965301742628d6d05561fd43fe8aab0f862ca2429c05d10a62c426dbca91055533a602e8ce89ac306e46b04bed831a19d45f64d319a621d626dac2271b671be4136865a9b6319e431f4daf8d862c1c237875696d31cbc5b485068c4f1f9c3938825148a1ffc45b84e5055a189c3984dad90160b3a5dbc089176e2d926d5c08d0a0936a63d488b4999b0ddc6664da7898e138a6d2c18f06a20aa26d1c59909f5187e52b861f0ead368626f82ac9b3f1bc4676461f9476209430f84e09427284c1544d9d8dee196a5abc673031a2d5c3964d9b82aa0e5440e8a6f16a11f3e3e781909753181c0dc8c671006201c44087891072224431581ed0856192c35b827b09562ea26ccc0d501a202740b04d978c1618343b94ce9831a33a41564bed8786281c156872117d9365639084e49b27182c30689d69b230d546b64d8f8fce1fa45924d8d8a7a29d26c5c0d501a204cc0b0484d909a17926c4c05f1b0f0f141de89d69b0b1ea44634d83826e05823b0c6c506ae1d825dac51d09ed1b560c78bb48da71b5436980289b0306e430882cf01161dea6bfc077057935f601280230dc935ee19e82c09787141c42ecbc30c990e3e0dc808907e619bc0088b2510ba21843c487c5101607b405d838f05a135e634c84489aef0fdc1fc89c486cf0d941b380289aeb0dcc6b382cc9ae7141c6b8c82510b1186626386189adf23343ac4d6d898a01746b5c85309c910661d684189ad316f462d4d67904a200a6b2c2810731358e04488f29ac3223432549df93be200a6afc18d121d35760d2863c9ab70d5417c818d11061fe43168d598e460aa26abc13702bd2e265c4862a8f47061c3d14d5586b61b143ac4d538c1a0a3c4124d5186220b626a7c13901513536166825f059d133e26783eb0a0d352e0e583150411352602982910555351e1aa82fb0ff2220c15882a900b2014c391828f0c5a18bc36186c50772275a6a2c4f709f2045c5334d378ce61cb2696c3d91a79348e378865a9a27145c2528a9e9a1f1c343024d0987be2eb2681c4c70ab133ee024807a99ef12a437e4ceb80ba2c5c4f9c9f3055508c60b58231043105be0b7819299c71f144304cb38fe6234a648ca450fcd2c0617d8b00991b10c4619c3ad07c52fb651f84e4972f173c2e68036971327a43d34b1f831a07aa52ec6e114b92b6e2d184f6959b1e4400a49c98042212244dc525139102d605a892490cb19243908502906f1a043a147c98b06177e1a7875a87970ed45b1425b84b609840f643a184761d621cfc30502aa0e5a1a3c6130366192a0f1c4f3023b0ebc23c83e2816b243c05a82f9121e04744cf88a70ffe234c58188cb0e9a315a08ec90f023a26b41a5899703c61fec3fa87fd0ffe1fdc41c8aab0f86234c40d8b03186e1d642b389970afa25d435b834711e614ec1d284f300d601d41eb83df001e00a40ce8c9c868f159c4cb857d12ea34844b185810696243c008834715ae04a4420837506ee09fc1cf43478ace265c2be89751a42258c1d2805102aa2b6a0f1c90f023a26b44cb81e312ea15f458188cd100a0a341a5890f1a6623cc504817f068e16d4566884f051a0aac02b8ccb09c21f341da83a10c7e34243498cfa868f243c50481810afa2c0c466884f19960d1c1a5828d0556015c3e488d30f1a34cc47980511a5a2e640a783cb072621941ba854319d612bc4b143cb918e204c466884f04fa0e3c6758cf70912131c2ab41e38796243c08e89ad141205fc1a5828d03ba258c26b89970d1a078c29d8ad711e616dc2df85bd186605542ef858109622c0c5cb85e88bbf348c68189c306ea32ca0f1ca0902fe) (ReplayFast.packedGroup 6 0x11de5b184e1098e25da1e6c3cd088611dc1d94fb3832e3c2256ac4c115a93ec63488f469f5f0a6c3d44fad8146146a7d5c5231cc13ea60d082c29f4f01dc6e64fa58cfe196a641c0d9190532ce65983348f8f027c294851481bf1f1c06f4f1d8a3e3c727d1c4f9115a01ea7d0c17f15213e7e208800e9f3b0d541ca4f9b862600740664f9982aa265a7cbcef30cbd3e5620886609f2709a438d4cef9b9e09fc0f7415182a233ba7c8c6f71f1f1be401b424d8e3a1c5412682889f1b1f4c3cc4f8b95361c627c4c33d14553e1e1868c0e9f0b043c0af4f83861a2b0a7c0c03b01253d861a281291ec2206a6ecc4271bb210aa77bc30d1ded3dfe01483df09e52fee5fd807d004606aa7beca5718453dee18580110e6629dc05c4f798f8a234a50ac30b002228527bbc65b03a62b4a24dc49b08293dd61448c089ee714d479784f69ee326944878925147a267a7b7c2850e3115762b9855c9edb0c5c18a80189ed714842894f698d3e14dc18a87429ecf0c2417888da9aaf18146ab85fa848b09141144f6583a60b627b1c1990c7d3d8652b8a2a94c321bc3038a609933196c64c865e8447088c01b4f5f8cfa2b4a7aec44f0f2d2e3e15d8b8f05813d6e1f98bd89cf708f473d4dcf8472373a635c2e3057e31aa7accf59120a19b44cc4f598cca19cc4834f57933a19cc4864da9898a36a439749d38cda06e44e9872c98171a0c6054f558c0e19943154b7786262dda7a9c6c90d693d462cd859700513d3e0878d7e9e870c3c03b8f429ceb182473a4f4d8626328a7a5c2fb1a913d2612882c09e8f06946ae863f090639427a2c88b139e3cac39182ce9e8735fc15f8f41849e3cfe08b836e9e7b094c12882c29e7715f45ea4f398d0e110c22085430031385e37f8e169deb0b7432f8ef50cb53c4e78981289e6f145479ac04901513cce1f884af08513cc627b84fb0a620f8a797c5a10b4a00a2796c3dd1a1618ec31f88ad090a09440144f2b837219bc3264f2989420ec422e4f278d12196a50ec68b14393c9605282e09e4706641384efd82723bf2790c5ff0e1e17f278fc10d02bd3c7620385129e371a742234f198d3a1c7a78bc60913793c56051800e88331adc25587148407106410180189e27378c3ef4f11812a003a787c27705b13c360a0814305b53c2e12082889e1307141044f078a4e144a782c1d30cb53c0e489829312212cf61728b3c9e0336143ab4eff9292063447c4efd809a03c277dc91111b2244c77cc2ef06e604a2355c6ab12d215cc4c14b0f8b7e3282426c155109a2c3a77bc1c705b137de02e82fb1bed058e0b08163021a005c06849df93be279a77ac13f13ed3bce13a80369b77029c28a49c18cce2702674c2ff19d133ae1818cea97df0c1c5f74ce58cf6339246ac6a311a91b5635e86d497db19d45f64ce98cea33a21c7c2ed071d36e61848dba99cb30c467248b9861222e240bc2f9102d342617d8db898fb0be463e48278db234221d1c669104d001e1d18006889b19a42264e3f8df238fa136c51d15b5089613682249a9f01346a74ad395a600da628c40918a13bc62be8eef94b61cca776c7c510a93bae466875a9dd30c5c42f4ee7867a014415e4ee58012067c5fd48578f7e1f7405d885703d53b8e1aa8b9185ca2e42770c56d0fbd3b7e35f87969dbb004418281ee9db705dc32f4ed9813e0c3c16e4ed7801201ea76acbfb1cfe002472d4ed380ba0ba415543cb879618fa765c6951d953b4603b8ecf86320afa766c34b0eb13b2e29d8ec9863e1d0a763c8b714ae3a0a762c6790cb514062808b649b5b36b44494ec38cf61d0a4e0c607138129ee18f8a7a9adf01dc27d4c3d987a1caa6adc3551ab635ba760c1c305b13afe1b98b4a9d7b0fe46b44ebb872a0e6412c82809d730e541cc877904b21fb41404eb785160b3a75ac28b119a20141674eb38c1a05a43164eb1910218aa624c28b18913abe005807a9d5b02ac72d4eab8a7620da615cc2b0ead10666bc8419088d08de11b823d07313aa6239846d0bd13a9e3de80bc9be30bec6f84ea58d72182459c862d1d470cf40bf82ba9d4305dc0d54e9f81fa0e5274ec35505160aaa74dc12b0f2d3a662628bbc9d2f0d6474ac5870eb53a4e2c283bf09c13a4618b87429d1f0f0c5de4e8d8cf61cfa1e4c61f07913a2e0408a62892f01741584495892e1252744c19f05813a1e5478dd09d0b05fc0f54e83868a1d62740c357072526de33f89b69cff0afc0248bfa954301745504e7d8536209273dc237072539e639589f50c5d39de0a583949ceb1ae43164bbf977e1d5a4e4c9c9096539ce2b987569ce3378c1ca4e6f95562c2a4e0c57d138139b6412880313cd39ae1f48bce9cd3105432c4e67876a18ea732c0d501a601240584e638d6e1c62730c07709ed397e2238419089139761a2892686db19d40c6836d10dd140639285009cb70b746f282da9cb30454577800b00f9394615f82bb0226394272bc2bb1cab0d7c1b080289ca70afc15d863d0c7e044c2418e5184a600a2727c689147121964458aab10c9393618d831d0031392e2a280190885392629084f29c8f121408b802898f7134c63d4e45898e26f2721c76709f618e41604e41898214c42fd4e3f8d0a38f60e4865a96831b0c5a04e3b979628940a080a89c73163c5da4e378cb6196420281d1001d38d6010889d0d8d)) (q (ReplayFast.packedGroup 6 0x4e402682e1035e1a3c3319015935a26a44d2872b0c1e22f44488b469f8f00cc5ed8139082e293c01883b507c2009c23e8229202a07640be800f01de15942e58fc6a07b253c4a3857d12813f1e6708fc6a02b00c4013802500661bf47fb8fcf0b96159407785b3202904e60a081390ac933866708974a077172c2b281310c0140e603a8f72a06f0bf44925035861a0aea819cf730651097619c833504ba0862818c8bd11223caa817c9790afa2592816c805102106467c68190a0570dcc49549f393e61cb2814c3291141409e2be8990a04b0bac18188daa04725fc4b9892314ca23c2810c19502f9407e077800ea03b128c5ed4fff8e9a3ffa80dc34b0671406628b90178092003a781c2f11e05404e7f182c09e070dcc4e94be197c23c0a6e1cff7058119861da86608e7703544528dc301a110fe4cf89a90e7626ba21dc43f087617ea808c6090c5d3ff619482bc9fe706344914efb8b1e2b825fbce390eb62f545fb49199df624621f3c69907cd3fae3468fea809b1d440264f4385ea274a426c99712ea249442688f284d31654014404d809a15841344e9992e613144bf45b385820aec187807c84d33d0c026874904d20f5c1d6863709020ed433186910d1a16cc2b38e990be217cc5d787370a3604fc1c54e998a262ebe4d68baf1fe61f7c4b98e9912fd16ce2d98fd71fb7045408b82c09e8701347fe82690c6e198c348868d1e860e1a7ebc0b512a13d0e2c784f1135a3f6c2cc858f0ace0dc47a182c1067a3f5a801c943011223727fec269009a3fd63478aee9fe725047ef8bbc9f9b0c3c15f42698e9a09a27c9c13f02763ab6027800e9c731f7c4a4426984d21584026473784ee3e4a134c7370d321cdc134804d090238e42cc858f0ace0ed41f1800d0cc61a6c3408de507160e1c09f8a11016a25344a4894f0e771ae439d436d933e0db44d74737809a38e41da85990cc3198c7e94269809a12046468e390b3613ac289859909e2163c01a803104ee09cc13490071fe6002c00683cf0cc23f341c381610d361c6c00e873720263ab27f9c04d1c72163c01a9007090216641f186991fe53fae34c83e29fb31ae47fa89e911a93f5e39588b714ae1d6c4ca8d9b11e138e63a4804d09020f9c1da866320052c861498da88e771d5c46688831ff901363a6804c8bdb3954160404d8ea201322f5c9b10e59158e4a8893d05263faa1b5c479075e0f82137cefd0ac901363a4804d20220e2c01a8fd704d209bc13b8fff0c6e17b41eb83df001e0dac27b8563009e14342f585d686d701c4037836b04aa00a22f6cfff0d1a40441c5827304ee00d439d8b210bda198480a4b21809a40441c5826904ee00d471c473b809a16d4808838b04d209cc13b8035070e3ffc3318e390e760c3c16e8081135a2c845558975199e260239dd011071609dc13980350bda19841c38637076a198c39d82e3061a1a3c7ec500b80da013a7ecc9ad0e5a22f441c8963121e23cc4c089a507e633fa71cc5c7200e3f3239dce7f05b90136808838b006a2f6c7eb826904de09cc13b83871ffe18dc1b886630a9615943a48fe31fb213dc26b83d707ba0f7c39d800f009a03ac16e802905c608b412a836b061e38e42a385db135a26bc19e8733188e22dc4608a570f1a2dbc2398e9f1a2d38e671c900aa02300cc5ed8fe69fb33ffc7eb838b006a09dc1398bdb0aca3f8c808800b009a405c2f686610d1a18dc80a82c11fee3f62616c28d1859405e28d84310cf2105a808c38b006a2f6c2b28fe304e609dc31b800f01e20eb4084866105824044346901592ea25444d48981134a24944d6828d05fa183c6d45013819a0b5406a5011870e146c04f868d17af40444a78973135623c4491828d17ad40464ba8951124a23cc4d6828d1b713bfe77f8912881b1474206500f8aca3f8c27b440d8a2a144c01b80a5081a003a2f6c43120190db65fc892512c62f741b6890e8bd717ac2f6871aa01b0eb420a473b97be14ec39d82dd009a02aa805d0070e361cd43b8500986320af2803c43b08fa130a802c2fd05ca24e2801c6991fa53f8e0258fe2a003267c4ba8963135e26945ee89c1132d3ffe33183b51fd31d247f48ffd966e26ba7fdc17f1cf13fde012802706dd3f961aa891a9faf3f5c7fb803704de2a1c7f2863702f93fe628584149fef050c09d85650e9a2f6a7f2c74d1fae2f6c7f2866302fe1d245fc899f135226bc73a86b913d23fd64678e829fe709a413b8fcc9fe308840be4fef9ece1cb27f6cdeb121d3fae48789ad124a0c0448789a5135a274c49e4fe98e9227a44678bf9119626ba7f2cfe51fcf050c09d85649fcb00dc543826f02f93f8e08380f09a3f347c7b54b47930226945a38962954b0a345524abb95761caa03fc0d101a6043403f4fe18c1e192a7efc943098a25027eec00d00121594078802507c210fc21885129fb702d45fc4fd98d1e0f827e2cfc512d53f5e3a88fd5806a00cc1c54fd3935a26bc39589f5166d3f4663687329f8f26b44d789751f8e265a7e7c2891f9b1dc438d4fcb86360aea5b9cb731336183c4cc4fc99302265c6f689749f8f15f45de4fc58afa263a7e1c6091cf13f0621c8fbf88fa0f825c4c60917113ef61f984c5084620ec3f34fbb831a0be40f54fb986fa0dfc4e1414d829a179409680ba9f6f06dc7dac6eb0c95140642c88030a01) (ReplayFast.packedGroup 6 0x17c59a4e399f8a38e27ffc7df12953fce3ef89409d4b1f7c49f4e9f822a00a25aec0210ef221244e184b316b93a560d782d89cf739ec3164469917e21dc45b888102aa3aa42f484691ea93a06239862a9cfb23043c688b714ae0d6474f875a9bd309fc7404c9586ba3a525c2c663076a2e140264bb1878a1b0c31549eb9102295c7524105826204140af41b38d1e258c348874d13521d244d789ad0a96313c31a866303662ec222dc081017506ce48789eb124a26943078345060e1cb445b8a570fbe1d642b386b70d8219040bf81a7033e06cc4ba8b0709e63fcc27d8029001e0adc03b845b1cb632542878d3483670d1448783070e5a22dc52b87590fbe11cc45a8aab117a20e44d28e970afa00843cc88491bd2020472d830f11e6004450a8dd903660edc26c8e7d0ef537a64cb8909130237a447980111ef6137c6ec49eb86021cb44f588b69feb0c1c18488d69fe701c427d4097812e003a609c6110c9127ae3fb8a571d9a282435b89ea85930fcc1648c12960f01e45834f038f0621247814fd386960a341994d818c263602799c3010616236264dc1b7193514261858011010e1cc445a88bf15561f0c284812301753c0e213842908d212d25d8c9a5121e26b449e82931e0518d631a804c975f25844a9857d12b12c1e7a884fa921313145d842698b2209a21f3c4f309f601dc2a340fd834e17b2062cb03124901367ff80c5009a120458383e6818b1d24583875101fa18dc484804d0ace0ed43318baf075a002c2898f33018a26ba799c8cd14de3fca062c56703da2dbc7ed82c1018a01f274dcce11e6539be3038aa698d7183c3264b07809a16642b383b50cc62c1c3a6843e97af0d144a84b0787ae31aa1f3c68d07cd296e49f88fb12ba08d44944a4f94b61caa484c561009903c60788fe31c5a008c71446618ede40ea2a4c9310afa24aa122ce9b132504e609c88c3123d04e64618b0712110136026868d1ffd013663582450e921d3402683b50cc6198409c868f1fa504e63a4874d076a198c09c8fd2875f0c3415e4139875e00343a687510aca0eb400586630c6e19e43488fd717ae00c409c81d7149e15225ebce2d202519863308ffe8bc318242f08b388cc331ac1d782450e921d442b2800b075a18dc1eb86610a36144c09c85291c5a3f8c1608bd68cc30134635800b001a0ebc122874d0ea218dc1e883d70cf21a442b286630cc200c409c81d70a930b842a446619c5a3f8c73742458e9231ac3a8874d0cc20ed4331863707a20f5c33c8691048a16d42e38ff1116a3fce39589ac9fe32aac4b18981134a338458549bf92a226bc1a289be9cdf0b047374b7986aa2de27f4c4c5161526ce17889b29fbb1274254871a937f267c4d489bf135d087610e817c9e6726944878963130224f41c788f29dfb3fcc4864c6b8ea231aa062c2c1018a0aea74dc57d12dd26fe46a89bf1671370e7f880369a6b04e40554c6b81fa3ffa459c03511652fd63a68fe893a73a847fb82ba84df09bc28a45e1937e18aa2d9c2351a6a1f7a07ec68d01f9158e817897e8847409c4d1437f85820aec18e807c81fb3ffc07e837f0b323fd21bfc0fd1ffe18dc331868f0d222bbc27889ad0b1e159c1bf80b50e56253c45b8a5703d90dfe2b382c1057e0cf4171872d116e295c1bec75b135d08d60dc8bf483db1d6c1a28b03122507661a28355122503f63a48fff076a198c3a681d90d1e19e434880fd084615242b18951135a26bc4d2890f12c624f44cb80b51f560bd40dc82930e5623cc4e988b7117a004450a837f06fa295c3c488391e6607b421589c30f9208d425887788a9326b44d489a5121e258c49e898103c3183c17a83f303c1108e07e8fff0d2219e434781d90e9a18dc3318dc3076a0dac1f08025084609164d682451fad108e2e385651fc63bf428d83e9135a26a44d2890f12c624f4635860f03c340c439840fd9ffe19e4348868f03b21d3431b804d01fa07842b18fd71ffe1d340ec80fd009a18dc34786790d2207842b1866312a226b44d489af134a243c4b189971f56183c1a2830711e61cac6238155002222dc45e88bf11821afc3608a57107222443e1878d0f923ccc7db80bb1d3604a20f0c3e103c2171c2e884171fae0094211830f0a923fdc28b80a50b65108e6518ed4848b26bc4ba89970afa1cac45b8a3b14ae13a4122875a83c30f84012836b1fba159477e851b05c2105c01a81d681fb3ffc33c86910d1e1d341da86631b8603f44d68951135e269448789631302265c80a83f30e560d1418388b7117a230452b88390f1a1d6c21184270bc207841cc40fd8a96198c1da868f0cf21a442ed84d701f9401e29a8e6081fb25444d689a9135e2694487896313020fcc1a28307202a1cac62388b7117a230435f86c114ae20e43c6875b084e345c0f080fd0731370e7ff868f07c20dac33c869103b21d3431b83b51b8639be4a889ad13522694487896319c224941468301115222dc5b34dc39b8601447f185650b6a26944ba8963130233842728e6f10953f3e25284169f8f289c65d45638b8e14748078bdb0942144a122c33d00a20b020ecc0311ffe1a4433c874d00662f6c09c868f082e293c33186371f8e40fc37e81d90aca172c8038fcf0ee21c6c1258b8f1fad076601881d901de003c0be8245171e158c820cc8112a140fe33c803317b6)))) (q (q (q (ReplayFast.packedGroup 6 0x380e0cf89fc96f303ac0274b2792a20db45bc8e0306da031c5bc89751df60c443a189971dca3d1c3a68e5b010215f447981550fbe23344688b3f109e216c43b872509c217a41da898109562c9c7254efb92ea265c3a6857d0fbe3b2659f8e2b852624f2701c5431af30c743a14cf386223d1a5bcc95106da02d456a85431d912cfe4668ce11c5626a256ac9752106265a52dc60f1351217e18e885e840723340f64107a05624ac47082ef12d2259449588e1025203e653886ce818f03e4063852720f1031e0838973129e03e41b6897f133a268c3b780c712c2080c149828d12761cd44914203898a181c67940c78ede14f43a280c7040526fe149834b05d235b239ac3110e7d1b3e14982ef167d041e07c876f06da041c293873c820f03e480089750ede0db40838311062a0c5c36789491fbe244c47c88dd1c3e384449f46cfa002041c7b68317062a0c4407c8975068a1b3c4cc897b123a241c47584c5051a387c4df895d076a14f470146cf933e40040838311062e25d417190771249041e07c900112ea0b8c1b68107129625247ef89270c0e1b3c2a0831d063e031c4898be111f22de449f46cf9286252c1b688dd0d9e24fc29e82028d9f0f0c1f9838f164a23e442c831b147629944894107934a267c07c900120fa260430389750ede0db426286cf063a0c7c5f0882510062234063810714b5031e3b784c115aa17ec0638d79088e0eb477d46cf8c0e0db439a82038ede130430185fb022209a40af80330062080c38f871d0d9e1bf283ec60701f214f42a08734a0f31dbc1b6873c9c3f0bfc70f473599c2258c4c088f3127a0fcc39a4cf399e6041a83bc28d20ed37e64478d47151a05fc6fc500181f20db48005077868a181c479805d05561fd467087a8a0031dbc39f4fbd82fe281a740c8d30f1a3be267cd02b20f224aa2d9c2931ace08d207cc9a5132e26bc07c85b312ea15f40f688cd109e24947eb8df1063e23ca2d9c311063625d44a8857d127a16cc48740f981f2265a5e3d07d124903e64d78e8101f225444ba8925051a15f468488f319f214bc49e90410a2a02045e34e81934a26bc07c895112ea267c6708925051a15f458186071b0903e64d2836d01f21d0c29590008f4f012c15e82bf1fee3a0220cc24f005103e64d780f9078b15f44ba40f986da25d43a180f90a8a106c3a68b7317ee2334468884f10b621dc5ee8fc912a2267c4c08ce111e63c041e283bd02aa0a6414d877b180217a442384b281f325d42a18951133e2604670896320ee0d14303866707e603e41b88a94820f131430387a713d20f0c3338e6f1f7a18ac37384188097012c083807ca10f14bc76450018e9a4002842c3450cce03e24f6c72513da0af2841c9af11e624941468d08a1031d34462507f851a41f668488f2a0f71d344a6507985de04a283bc9af133e24f467087df0c0e0a4c6c25075816a2502839c0a51cb533a64928963121e33a4479507199221382818c92512c6243c6708be486db1d241b64e8b86e23a2a74ac58f0a6613ca6c7c31120e5321e80b88a0969f0f0c4b14b2d8492092c1604a9594c6020474a4a0582fe2cb21b6c74d06d926fe17f8d6c91ab29c411a473b80ee0c7429d873a902f2c9404482f3206221823e4c541190d1cd61498d8e8e170f0c15e82bb00a205fc54a43c182ee003a1b6c9a5135e0db4385804d03661dbc39a868d0d361a6483884f309f2159c028890f12c625444cf89a917ba265c5ea8817119a24943df89b5169e23ca1b6c9a5135e41d44df81b30d1a2dcc34d86990cc6267c4d48bdd06da26044cb895112c6243c7eb83c119120c4447989eb103622345a3830520ee04a21e0c3f3121e24f445d88d50526223444883c107721e9c4408a5709a21f24502436d92a2258c4878b730a423dac1f4836d150627c449e5077835e0dc46a8507583661a344df906ea0e733e476a507183661a34837c699200126fe0d989bf0b1e14cc2fd84f30e1a01327ecc3c31fb126fe0d9868d0d32198c4b1899f12ea0f0c4df48d591aa21fc44588baa0db002c0544e959d2a2f0a82cc94f12c2243482c893a8f171e2c5af506b81120bcc167506991162062659c293068a3a0c1b98cb2a0cf069c32050658946117a831c99302aa23b2830c1a51bc127461b989d0a0bf0c2446c4e81849e0424014446f88de3a0282ec1a12069416e307903a961f0edc587864ca0b30fcc4f8c23513e23caa7d7c57d12d9270626885bf13dd03e6303857d0eb623344418bb1118e203442783c3140e270427084e90d8a1c942648335066603e40b58faea0af0c0445343a38d7a0e8a82ac4fb11420afc0cd8f50a0a7193416387a8848b09144d34ea585260cd2462cbf7207a3f144628244960f008c5834baf92c22ebc75250519d0640f2827c97f0ac61f7c4a1504d8132003a664c72519913cf629f831900e60574620486b9e7a3d422c5c02110d6162a825c10d021e0af2824c74b12a1411e44888ba89eb2c0c2b384f4a08b14e47304faf8f2a2b0665a8faf0ee506ce3a48ac1119a26bc0d9875112a23a0c3a68bdca0870ce41bb80e0a07f26bc2b387df17f12b0656089ac946b18bc51a8b90a0770a343d4503190160b4226ec8810fee1374412502f854a2aea813c3f318b52b063318ac0a02b2d043908e92a0270a9427245df8b0e177a807c4e909c2) (ReplayFast.packedGroup 6 0xaba60cc2e916f523562958c188ba3027c18b8fcb19450a1614281c704150e763a8839d21221d242e8907b20de1a3483f89a512a226bc45788d4a0df421434c906ea10b41fc4d2906f0a561d0c1718d33135d41ee2e890910e920e743a8869b14720c6c2958f4720df254482089a512ea265c4b189af210a267a2e8d0910e920e743a880c70ba61744188907b0e9a424c83b850d20de1d0a849c3110d1a277c3a1850d1cb541ee34d8a390a1a41ea848c39d0ea21d245878fd7211f1a6c843508d8e3e1c541358288a1171da44d746b98eb61d6412286b91f8942263b48e20978f2f1c4925083953618ea83fc31d156141de83b8a10a0f7291c83bca8714c5413e18a8c1899d325444ba8997124a0a346744fd9862a305a5e3c28b178d116e22d851a8b3f167c2ce8a5d034618f27e5ca8705b93c060d28fca9b7f213c3e684e1052e0a546df4ee5852e1dea764c3850142298a556c4c5155902560348095009d304636c8c109cff008c0d389fe9cc71a547644df79caa395c15e81a700e600a26c7c641009a18f21cec7290ea20e72667cdcb135d304e4b18ee912792ebe1fb8c1296df1a3468a4ac985161f3254acdf719c6333a4f6c975132e33844d7893d17ba15f41458f0091ff254449288ff018e17243b7868d1d223b943b7853d09821d147268e5e91ff26944928749130223fc303899e91ff25d43b788ff0e6a198c34c874d135e267c4b18fd9135123fe262876f127a363c1498e91104a1a6c4018235121d0e761ce89ac893b055417786cf1002388a1cec9a5073a183c83d839d209e181c06388b317fa24943a48975133e1a3424e83111aa2277c7a381d6893b181c4cf89970d1a23fc4d7439da09e12744a5897b12da264406385b50e920e744d1449d92a2413c24e897490132d9440486ce8f5b28ec52b882516de27b21cec57d098a1f7c46688d1109e216c3e688771bda2d7c1ce829b053232dc2f2877302aa1eb4030449d818e1d244598bfd0b6a24945648a63028200dc24e84a9135e298c0408d51062226042628e630a0a216452b8baf07e62a5433186670e86267c2a289df0182075c0d28fcc9cc7131404086990e86150c2828e7f10b205dc52b81d71d0607c47314ac98b6a41dc5648e2b863a307634c8c1c959326047158ac8a0ef23cc4c084c5165624f2827c9ad13c327844d286258c1e18924f0c9a512a21d244f04ac9898a1f9c3f48fe912c5278683b89e10b92172c2da89751592260259fcb0111e52b26262828d135e1f9c3d487e9118e3fa474180370d6e258c3b7869909822b224f0c9e1134a183c391874912ea1d3459f89a71b96264a23fc71d08fe1c5a4f0c9e11349371e547875695ab0bec46d49e1a0ee27845344a7b8ed229ea4f0c9510e9a0a343aa85b5053e2cfc82788c5016a2b5418f8975189a0d1414684c50f52371c5ec87f507e62c044f04c4b8a7e1304625507d8f2a1e643b987d300ae0aac15782f90325010e3e58042a0f30ddc6165077818e26b2839c05f0afe138a82dc05f09c50b2633582c8911f0a2c4475059801241ca66dc5d319b5285633b8a149cdf199c737455d898e157266ac66919a92ea63338ba88a1319dc2844f7b8cee3dea7a2c1b91e8937ce3378df29f6f183c7db4f9b9f36033a59ec28b167933760e98cdca0370a3480d502b8cca1cc2800c1d319b13fe62528ff89cb313c472c4e4784a6391a6e3c28d0afa3614581414f86ee053c6e346d18da218f27f8c5bf1fc3053c2f241bd8dd606f47f04fdf80ba0ea277dc96511c21b3c4954d8f930225444798ce1127a0a4c6b386ce99d333a44cf40c78e92031a610c71f093e130a414c2ab20761fd21b6cc2112c9031e1b688291466031a699c8d512a1031e4d78d33018e0c444a8831b063a0b8c4d288d5932e23cc820893d121e23540944d33818e2c3c18f8fd6818f26bc4cb8951134a0db406388290e8614bc5bf8d3312ea15f447989630fbe055446688d30f1a3be449e8f471b1e243c0bf866f060a004442b4d3390520db43a1852f161f25d449289af12a241fc4cb4a5b834a40d24efc19f1ca524b6240863a911f017417489de9053031c1b6888f105225cc4bf84c514b625fc4d1876f125a1cd47488961127623c4764838f1219296e414894f12460cfc146897312fe13144d1888f06da1dbc52d8e21161e24344788d330e9a1fd44d3860f0f51296e447876f1052248c4bf897313460db4496874d129e0cfc26289a714b6183c47890591ccf15047334829911e031c414836d0ede24b47488ee58e6a3a6c764c1a50636394a748c541063a1d12587c5411d2120a6447836d0ede2c3c414874d130226944a88975098a0d14479892514b70a3458087f514b61ea2587c36d13022c3c4d24e67863e1d12708c6db0c752c9e17282ef11b12c3e3b7873d0a821d345f08951068a25d449e84c511e61b3c40187f711522c0448f492d8ede3842447c9af134a25441b680c7164e3b943a6892d062225d44cb898106da13142be8f4712c626a448787df07e6183c33788cd118e2cfc427885b111e3fc414d8ded143e2c3a496c975132e23fe2be8e670fbe24b44668ec9100a1b2411a8d5d11fd399e2be87df119a3b2442786c91cce37b2772c951018e0db44ba8997130215f40f688c7119a213c2628ded076a18ec36489a920b62492725c1a51d9d)) (q (ReplayFast.packedGroup 6 0x135c29d8d6315ad0fb61f683f113891aae355898b132a15a44b942eb85d60a2c3388e44a217365c30a86c69e03354c14786c71893185c4124801989220047114ecb8d121cfa745c689216537ee50284e4981f159457880eb006e073c0074bd18942117a4d8c97519c213924bbc8b7135a26c43974443880a0f44221487b898e13144bb41c3832e070c10443cd880a0f3231ccc0f03963bd21cfc27d06ea0e7a150c8811cea061c36a8a570c122f5459c846f05420d74412879918f6345a31ac03f01fe275a094c1290a6e0f74456412980f2008c4b18ecb11e604a431a893d05de21ec1608f01033e243c00884f70ace3cbc7a8810b132e055445683d70c6e18e4007804f010202ec3dd87bf10ea17942f485b518d212ac28980a307d23d144d28f9119b22de6850871890f704a403c80231a8918d603c8311153a0afc15e8637022e13f2094cecb11e6258c03c80250a6614844cb815516f224f48308311121e0af431a830500220d9c72a898d18d226bc4a8856d0bca21d443d87bf0f1a02ec745812896f337ec76588f309ae2b5c04482ef0a66265c0aa89630a9618d418d890f002202ec3dd89cf0d9e313a31acb070c6a14cc4cb84d715ae3b2c4798079057e18e45e88b789bf714cc4cb84d715ae148476588f300f200944c68c69099a44045d289af0ace0d9c721873905792de654989a500462de25e8c4ff12c61a3403c815517a218ec6ae863d07ae243c0cf800f060a0044885893d011202ec3dd89cf15561b3c6fd510b8d1a35740118311057a042402780a1216e3e4401a8f750efd2f460aa84ff0bb601e435b86d7135e442c31c8b07131a31a4266856d2202179449e88730622295c5e882bca21701e401285ed12a239441888f4f81f224f2765cecb003a03525bcc96307e618ec6ae863d076a0f7c1eb890f003a067c014800f0cde01e406a88f302aa0c140088427106620f455587c51c1e02ec4c6808116f1035603c831d0a763d3c06a51098e4242fa6c9d08b0c7600d41358d930e29422e31d849f0e3e364e21c8ca49a13131c4c64a43831a2214521805700be364a59ec515013a00da53ec88f1b82031a447c315167a1d44820831b124a24f44ba831f11e6254419f888f14fa260259ecd09131929f6492893d051623cc4ba80c70ea2254419f8b010fea273c59e808114fa374c5874d0994720c5449e831f05c61cf4492828b12ea23cc02e8d09132e1dac4d783550ae636da684c925051623cc4ba8d09211536ae3928297052a141c6d58d76a20f2cc4063510592ea260456b8e490c6a1d0a880c5db09fe26346349100a207176c27f874b0ea2313c4d78c69099a44062b68ba4a1ff176c27f875112ea33844c68c6921fb15a45d24ce380a2313c05b8ce31bdd1e8e3d184e4a1f7249484f88f3100a207450d485385f60d542b98852a1f31db472041218242047c1664217842e1ac25a7c975169e267a477c2ef11dd43de0d3863c93a30a4c4e850f58cfe3572879c59504d243c60d189fea1df1afc3608798a1db05fc76e4f398c12361277dc66d0e61371e0838dc709c1376e343840521663ce21b6c965128224ac1b68ddb1df53a0674087dea1d71b6c38c50e985d643aa6a6c7990f2a1dec874808b1a9915ee2bd87948487090c11350eb851636a27d2c1cb1f4927be04d89eea1d31e843b9808b1c4d2b164128ac4a1cf0f0c55d49c792d2271c4c750e593fe068c0144dab8b7e36aa871c67b15a943867418940a1bf256c4ae89998ce22662083c941020e25ca621c97112de25ac62189729657182459550dda07622d2861c68b2185246613d839885073d643964205923207b20e0c2830d3a07040ca8204a1b7005c72f4f499c8e3d22490d005136224827b1c6971ec5384633e8e1093f7067c32049f993f227ea711c15505de388a86cc9a70c1226721d9c4050765435e3928334a1ab329438c50d3835e2a324f7c30f05b5116e1bd89ee88430fa4210845aa1a30a1c0d0820ca19f007406550cd833a18f24adc6650cd6256a865c3191e8d43267b3872e993f12c464f50c78ce219cc47d50c5880a1102861c1c90cb943060aa88e8a1730ec432c48d785f2235a837c35520dd35a604484cf011235a44f78eb698b70584086811109ed26d64f5888c89d713ac708486b80d613e2026c53b1cc201dc18e886b0a760c744da804d0e8514064668a5710b6140462d48c9868a23244014a6b8a6e29aa07cc0f91df124665f088cd11a61fe43c690b9123142fe6d68725071d42f64f38a71025142ee1498daca1730d541544a218d2628826d6c3f303720bcc0448dad1e5538f637d8e3ca16f105456a50b593fa32a40d4802707c142ce0e5831521633bd460750af8ed61cf25fdcbfb114142b618e8878a157412c0b050a9881e1962853caf3006d42966709094a14712942548658a14309ac133865aa13f2604492893d189223ca84ec5f10e7927b649289a9133e18244f6509b95aa2a1c4fb865aa133102479c509792360a2c499509592ea258c492890f11e6387c4cf50318c1240c2849c315181d2b5632f8ef30cb1128625184a10cb129d65938ad491ff1dbc34d8e66818f0e7447f85c70ea2031a4f0c53d0ede29d247fc39d0e521d444f088fea123092c38f508584a206b283dc00d19513b4e1458ed2a0df0a2c1728db69f97069c16042af80ba) (ReplayFast.packedGroup 6 0x1e427b42278c7e055e1da89af132e24f44ba898119c223cc87f857d1b8d028e34080a3001619843b78c0f044e2a7418890b307121dfc7628e3708220eb420781d30a8a007431d803702ae2a6a1c4c6610ede028c37f8652844f028c1c4841101460e241d686610d0218ec37f8ec5035e1adc3b483e9181e186c14f8645044e20dc18e8ade87131a046498cfd0711089e330876f0d02028c60f8c0f0a8a002c51e863b15361bfc0398ec503aa00c4058822698573a0c4a84c1590f6305260fc3d1080a28f41c44c0f8cc2028c3408e7f104e0f5c014863b115a01e439c8aed89f6391c15e466181461a0439a8b6107120eb431f863b0db2444c3304ab591c62df44bc466181461a045b0873507121cfc1d6863f0c762a6c36b86b705660adc5b7840f076210141f4873d15d22ad42a28c0f0cb61be4380803702b219843a980e50232159c4d7893d1302338457688f28cc316543304c0f81461a045b0873507122ad457483ad0c761b5c35b83e90c360a7c32281af15bf2b7c3a889af131a24f44ba898119c223cc2b98aed98562c9256fcf71127a260467088f32082205a057cc8118cd028e3408e63014602bc39a873d07122b7c29b853d085e325c5764adf8936105456f81d51b392bb6340800f1cc602bc39a83890e7e0b8c39e8ab5014639fc2a28c11005201b42178409086a2dbc31f82b315be00dc0718e19027e04cc60f8119194a1d4a56fd0a115bd0e265728c92844f0c7485690ab219d02be3b7876901461a040078e631cfe02bc0198031071200940718e19012a04fc0a080a103aa196c32f86f10dfe419420a82270c762dec2178753106e2bc41718ca4871302bc01880330ed2028c340800f1cc639fc54d80290c760f6c23c8415179e197c0ea8ec91a621d4a057c0a30d02398c73f8109071202bc54d80290c760f6c8068c090a1700d414443898cb636747c7410999261bdc87140af8d02003c03680250ed2028c731865702120c4418e81d5015e00d46d9804f01d203ac22e8f530ea5042632b806d004a1da473186811cfe3b0c15e8e5502123cfc027838910be2b4c05782731ec90e2620a8ff9006a12842b282890ea61b2460440a38d02003c55f838901462b5401b909b1de6102c8508db30a161b5c54d86c90db201b45e88a3308fe2bb439c850f057a04240274aed8d0228cc036900120fe20dc1718aed1a9e14445bd8753181e32962b38ca48ebb0d143ae4ca5935e2fe44cb88f320823c4a5bdc36106752bb6027851501d61752285c7190e2e1dbc65240a38d022afc7318e7f0062028c1448aed16f638646188ca51f150e26340800f0cb6197c37c840b19b2028c5088b7b1c322a6c1c4850a9c33038c8054b7b8b9e149c28a450b8d0218ec2058abf20fe398c73f8ca5211a1da42858b7b106d142e05185210e72142c1f0802502ca051407687a68713028c83f8e63070e0e240a1813b0e9614540278527132e01441968963135e313c4ba890f11e600440aa88af1ba2357677680bc95db028c32b81d51d3a3eb2329c6f10d0218ec80e86f90dee357473f83ad07a20f5401b865f003a00a40ea8a9d0622412c70c865315da029c74ec14314c5386604d8e1882af026c0ab8e1980e6032a329c65307a21512698c0a101de298c0278fe700da12040144cfd97e21bfc6ae4c658e7a1dbc4cb4b7b98e62afc0cf82b7001e2dec56a803708161be485090d496f7028c67e85149503344c54f80331e690586145833f150104c61aa8d30821f043c098816080f7148403d84f709f212041f1800b075a319405481410a2501ee2908b7b0b6a3dac50080491f4601ec1d6802507c52dee5bd89af22321fe446687fd10ee2dec290874305c63a744cb899f12c623cc492893d06aa055450d8caf0bce17941bd8379095e160c3d08e190f2944665bd85210e860b8c0288b909d3b014440e87f91723249449e8e9d135d2c7628b851302822e42540ca811639445e2b38e489a2714846898a0097233cd405484f7001616ac1f14b7b8d361da458d4aa189f23e8c024800b14023f3c28b45eb858a0a7c4cf8a6f154226b433885ea95430a2c4cf89af0ff22a8417283550552063454c890e90d714ec4354aa1933e1fe418f8317121e24f40c6886f172225441aa857f8e9626ba2bdc99f0af626b453791168af7106c5a78975133e213c550899716f606340c3818f121e1a6c88d897519c2131c65a898d14fa14bc479805d19a615fc2bd4b7b909e267c4ba841b169e2a844cb91190ff2220c503866315ba199c48789a522361c9467084c7131a1d4453e89510a5e23cc5bd82af05c60d2c88ecb31135d446e27284e100ba15f44798a7b135d4466390860909c226a42be8747135d445e14f8671206e1cc2550d04908362d3c4ba899f0ff2220c55088ff121e0be40c68add1ab2281a550c7f9109e23cc5508b3ea0930d5419f9049135d44562998a0ca22704a4888c1a70051443e3b48d9318421cfc12481ff05114436404893ca15f0034827c177193139163a389a90e96254426984d50e4a1c8440788810c5e18ac35d86bd0ed21cf434d890f031a060c0c5892519062a0c82083430669358e36b8bb889cf1fe442782fb12ea3b4c580805d127a1c9414682b112a205fc3a8898d0c32265c29e8d63121e06344cf8693215e26bc2b98ce709cd358e29e904e87e3))) (q (q (ReplayFast.packedGroup 6 0x89e18888b317fa354453181d1190e002c458407d8096028c340807d063628e45988227210e14843558751207a09bc84088d30f1a0db44cb426f80fa0c6c88e422780fa0c6c59889af0d0201f451c826f0a76028c0258fc506362cc43558751207a152414983c5044e1d341228f3911890f1603e8681147209bc29d83c48a93152449d426f927a012c03e831b1662265c13789af0cc315b415ac751131909be025807d132e0c6c59889af130223cc129c0f912a101f62b3807d0cc226bc2b3807d056a094c2b6826f106e0c7427b8051130223cc49e849d189d09be2b3807d056a094c2b68837063a1a040518ae917be39240388079001e38ec08e8abf214e26343a885d304dd0ad6025807d056a1ae44cb85370a76135c49e890f15ae23cc4b183f1115e055400880bb0f76273c3678ce305811ae603e85210a6e1a0402585670cc2028c3f3800d15ce0eb435c84fa8fcf32647508177049209446048ae6856b01f429b852101461a0415a87390fce0ae412788a11d4220260068c988fcf012c2b3807d0cc20ad439c82bf0d7301444d789970ada19d629d84d7131a1d4449e8ad708fb23cc24e8950856b01f429b804b01461a0439f82b50cea11f4717800d075a2b9a23ec47d004e2cb46104675968a01f223ed08d08fa308485082888cc3028c3408b311ba61da429b866106ca0ad43b28367211a11f427d46618ed21d9c36f89cd0dba01e427d8e29001a0f8a03ec07d06fe1d242fac9750ad2263203ec04b0146263c4b4893112061a0403e837f09fe41fc3a48dd30e961d1c47389830a562b8c4a38993098e15c42ba89c7002219d4149860914061f9c35e883b004221246ec410780fa0dfc6e9852b16620b8c051874b0e921a0483f84ff009617d448188e7126225a44c7898315c6251c4e384c7002219d4149810720e221443048839132639ac21345f591e625d44c684c72082243c4a88add12c62d3c00884e110a2215451d878910721f143c68873197605441cf8cef029a327a1bfc68100fa41fc00c804b0146094c1bf86ab135e25d4479898d02aa131c24d87df0eae25442f0c74f0ee9126e4ba88cd11a2213c43b84e10bd22d3c2558b8086ff094c340807d20fe1d441bf89af12a224f474088f286ff1a043a882530096028c03e907f207a26bc1b6881b068a295c3a686b886db15f467c88e0820f25a44e384e080fb012c4cb898100fa1d440258c690e96041c35581570d02028c4d78975121e23cc8568add169e37b421f884b16ea2f3a15bc96b17aa25ba083c07d0ea21d2c02586ab02ae31a41298981174a24f203ec04b19c201f485681070e9231a447982b712f224c44048946856f23cc63482b71286250449390fd12890ade634910d1301041e051804b19c201f48568253020e23ca129c04b132d041e083899f135e24f44a8857d1df20a4c30f881a844f25e4262896880fb012c051807d063a2cc44cb89af044e25d203ec04b01461a042a28dd318ca094c1f48bcf00f9094e08382b7044f15f4056cb4f12a23f2454787de8097028c340876f1d2228cc39a8b610e7a1cfc29e85330096002c0068ae707d2089c056874b0e921d1c0ab837f06da1adc36f87651c5201441298b4f127a26a44cf89b10526182464840ad8d0228cc3b7873516c2012c0068ae707d21cf42998e91015a1bc432d81af0e9a1d3c0ab9041127a2604487881711e502b63408a330ede1cd45b0873d0a6614f405180ac87131adc3ac42b792c223c4486893b12e625fc4ce85a900222c9433a8d2b084d089e02586810ede1cd45b0800d14661cfc39e85330a7a028c15982b703562cb412887170e3e1bc42f88767015b01f419687510eea089a03ec07d015a397449d407d815a01f2025c6810ede1cf429e8b6114660e240258edb0d021dbc39a8b6114661cf429e8ae70713105424d80350711012e340876f16c21cd40258ae682af305443d8964815b258c5a7890f19c226a44a8899f0eea19d41498b8880fb24ac499893711ee24a449d8a3d0cea0f0c2f0404b8d022f3c3b7873f05c61cf42998b610e6a28cc74880a3001202b432c865f0dee3bcc0d7815706fe19842e58751070e012c160833d1fee2f442fa80d7208224f403e880314ae203c7528949129e2ce44a645f58b9615942fa8144947b316449d407d98ce400c168404b809601f408681448cc3028c340876f0e7a14cc7488b610e7e00241bf8a330a7a19843bacbdd135d19863a9832d044d194e6e884e50b5325841e1899c86ff0dfc160836506ce11de25f908c86ff0ad403e81150ecd055e340876f0e7a14cc29e8b610e6a28cc74880a30e02055c3a589cd0b52056430085b5127a2604670836f91e620244a84253929224fc47c894d0c120f0c33a877482af00246be837f04a60dbc1968156844f258c4d78b4f12ea243c4d48c4f133e19d44618573110e291423b415792c626bc5a78975121e313c4cf86750ae610fa051c681014600340cf8c73044e324c37f873d02ae14f429989fc82af089c64986810146277c188800d033e31cc37f86530dae27fc35b831d0c7e04a40ab465396362f9c4fe42278ca61dbc11346538d02028c0cf863f1cc62bcc006873d085e27f458d849b082a0e2637b824c844f028c0cf8c730dae1adc34089df063a0c444ff8fdb0e721bfc1138ce500f22f7a113cfdb044e) (ReplayFast.packedGroup 6 0x26bc4b186710e9e254474188cd14de2eca500c1cb0d0a348a4fcc541141d27de5cb851a93ab0c3c65149d389e613dc1ec89c780f200a24c5c5311a15026655f85130a2a026404e90a71f3d22c629f80171161262620b8a9f130b002c7d149838dae2aa24b3c17703a9259603b89438a6a2b6a34bc6972195058e00b8265013e2ddc09b816289373e9424d81cb136e27dc09f82dc926f19c439546a78d4e155a381c76b0e064272498c3110579192e2668ba4868f01147bd42c98b0a1afc3ab412b80223c0a045c8b5139e06e417a88bd112219b43258723059e0b2c09586110c9e0d1c5558789059202240458d770ee62b3464d492b8cfe197a494c241040d22ce2b484c7148122c62608f1a913b0a34530438fa17e1c841c7487d964a0a2c6b8487b8d022f3a42bc07502ba03321bfc37f105b0c6c03e4817863e2a623f3c4f909022f7a3d3c525081614623bfc9cd00f209b22bec9750afa26ba3aec09d0132429c00746f98a22050456a46c7a1462b540a085168d730cf46ea404980fa012418881068ceb148418e80d500ee3662301c31d172a328c09a90aa8bc32b943bf45d7959e33b404e8f908abb0b4c40787f706e22c6419f828d02fe0ccc155820f0a9301440be8f92893726dc20881cb0cfe36747d28f25001e30347918aea86df24f41b78980822317ec301811102bd11f65bf8e4d19a111c62d1826d1a5e1d9a1e4c31518990ade396835518b90a8e339873113ea39d201eca571476131c6ea875709c208f407f84710f2a1e0401087b1105a227401e83c900c20a8c15b910b10490f26001803f079100f651d84c709c211c441183c3076e1b1c15b8061007e00f441286a70ab90ade51d84e108e233d4780877284df2f7c27c83df0b5d02b602589970eaa01f418e831b0622012c479893d015a13fc08e832d2205047649e895105260472056c0ad056e16d43aa807d06360c44171804901460dfc4cf890f130205545e58a0112c6020400880bb04de1ef215bc049014602b44cf81550bca21cc137ca570fbe09ba056c07d063a23ca03ec0490096028c3408837166201f415b847d132e02b463489af20fe14ac00d8975131a23cc4a884c702aa126c3ef40ad8146012441b8b3100fa11f4056852b12ea1d343ba89a9133e26bc4b18b4f12a21d7430488cd1106213c3188a0519a50db61098332815b01f44ba847d1662012c4d780a3009201f41b690ad01590db6598804b135e012441b807d08fa15144c089510fbe295c4668803109e1a040258049166201f415b847d132e16d46f68b5f11e625441da805102aa1b3c49e836d057e1e9c15e85e91fee093c79f84ab0c7215946ed90990e9a117a23ec2b700fa2cc441b80490096028c3a88c6909fe14ac3a78775135e1d5c4668883109e11f456b8b4f0b1911f64b38957130a262466983c30c1201445a68630856f028c598807d0d020124025847d0a9225a44b9896520fe23840aa85e510e6295c3ef82b70ba71d3c4a045498096265c34080a3009220dc598807d08fa26bc4c0907f0a5623cc5a781550bca21d4439884f14ae13843ef84c7189d14364a78751131511f659889af08fa42b427f80a3166201f4024804b12ea2d3c0568b63109e23342f0875688fb012c4cb8049166226bc1b689d48897302c01b43c583a20f0677a82d886db028c024887314ae1f7c4cf826f92a2094e5ea80f18e9e26a203ec04b132e01f475588370a422cc402580f118d226bc2a58981127a091647982b504a503c603e88370a423aac5988049130226bc49e88f302aa179443a88730f7e295c7118ee70eb501f6745804b132e028c0258049106e2cc4755887d0a4201f40788c69121e2b744798963060a055400885e510ea1efc42b8a05017903c64cb893d135e260447980c1931a133488040959262239c367894680fb20dc75586810096028c03e80c10dee1be4078800d012a00da08ed041132e24f44d7898111e6254445790bc812b229429088a100a213b43a8826f012a265a078c87d0a42152c452800f1932074485782bf00a219d44cb40c1914a148443e80c10cb619641e08ff9082a0aec01982bf0ea238b427685648183148400686590cb60eb420780c10bae229482a84ed0ea203c42b240c1914a148401881d504de13b482a407d906e148443e868100fa42e42508e6880fb028c7558b3100961bc403e4095927a11f44c0407d90fa047482a805106d9012602580a30d02159c03e8a9d06222cc40248eab10fa148404a88a5018200cc122874d04de0db45ed8d3e86db265c487899f15ba26bc479896313520c140aa801113d63a9a137cd351fce298a122c07d06222cc4025822798ae26ba060c07d0622028c0248095114a1a0454e85211d5602ac83b82dd0dee0744854800e812b3a2c03e404980fa0c4459886810096028c02490b30d561d441888a9d044e030416e8a63012a074c09d838a844f42b454e852f06220afc85788a0812b1aac3a883110ace0b7453181d303a22ff41c58565012a1d34225800f0762196437389af048a3f144fc88c48093012c03e831116621aac3a88681153a028c31c8049044e14342e98cdd05b90126340804b0ace01f41888b310d561d443d38639014615943a684a100920b740e88bfb00162f4401389d280930c4405186810092429c0e8813f1aa10126450804917f5)) (q (ReplayFast.packedGroup 6 0x20420f9c00b0d1a1b5c31e82490c761da429986e30e7e07fc0d4908d001a3f02005c6d70d1a1da438f871703e600c413b82750c7618f40bf874b0dc61cfc39e82e3211628cc29985410be23f043b3800b067a02ac170904117c2249415487f50873273c84f41f38dae1da4346849f0e2e1c7c3a3863b0dc61cf437e8439211614cc2f881f293f309d413387169023422c408863c8d0f14ac343840b1a4a12a456f48998d1e304206bca5710461d6c2ac833d01ae0cea309c613104a05cc326481d9aa238c450843fd8b462cea119c07304650f860068e0283e71da4346873f0e7a1b5c31d863d0e961d9c5ff910f07c20ff41d681f3125520466c9870384920a22371c9830dae1da4346873d1cfe15748458d930511155603985548abb1db42d3908d0ece12fc1b34555861e0af2036c06d001d152637190f689332bdc8464437885a3efa1fec6810dae18f431d89f90ed231fc519804b16620c8437a81d1216a06a41d6824f0492324c3b387030e3d0ade88882ba84531b2464e42138d12421a107c31f1d5504ee2798bdb0ac9013e3428a0103962ab44928b2f05c60c5402782e1010226b432f865b07d23e44053898102762da42668c4e827726044cf89a90c120a3419f813b1ae61334433413b903a26b2027c2b7155a2cbc18a89ad06260b8c4cf8925140226a430481cb0d0a0dc416a865f0cb6367471f909b0dce301c09d8951051a0cfc2ae820f04262c641558b3f02fe01444ba8f93009e05f41148195003610dc2198fa284270fa44d486090ff61fd43fc8899101a233419a8333167208541088213135e219c1fe84d30aa6155424c8c8308da1ab2107c33f051a0dc43e687a910221fd41998b190556083c0bf85488abb0b8c2ae4b2f83961a148584aad8d0a2a361868638903b26bc3ba8c46856f072c34282b7061a3bd47c342b78d0a072c32f8411080a258c1d68a01133e249415b86850396196c7c8899f0cbe101440e838512a224944b18a012112388418a8743135e1dd43838e8315f2233400d853b0af5207649286850396197c208840512c60eb45009093056f26b433889811352182417e82b70e6226bc45b88b50fee1d2c4a8828d20760cfc67084cd055626340288da28c4b1a6c17d80b303b6135c8448e211ed20c544d7876f12c6006c3a1899715ae0d540aa8a8d133e2ab44d283f30cce1894597881d10ea233450d83991a223fc43b082590f421fac75d4b2f8cce37e2556ca0115f226a413d8b39152b378c1cc4a8d9c421dbc84484d70d360c543a18ad70a4202cc7b4801b05f62a544cb8155135e0d547b48963155a160c2c08a8c955b265c3ad88cd11a21fe443b85e5165e31a2546c99702aa26bc1aa8c57165e1ff43fb87f910ee206c4668d1114360e6412c875112a2333476687a1046e1e52312ce210ede265c84489af0b06160462b815506aa135c34d83150e862b5c2908f6912c60bec5468aad165e1fec3fb889110360e6413d820b15f206bc4d28625168d2cbe0bf8a0917f12ab671083150d362a5610687110c792a360aa8355062a267c54a8d4b041a08244d2827b035e0fcc1cc906915192a560aa835503b60a7c0bf8d47103a286c1b88ec1035a08b475c4065817602f401d80648deb367432f8c99201a41ea379c6f30dea00da1a9c62f13d222f426b88850e6226b4063898d0ad215cc4cb8a95135d0d461a882ad1c4a0ac414883531b0d276e4cb84d7018e26342b48317134a26046348aad133e276c60e8962955b15a418b82c50166304c1f98e0f155a2164346873f0ed200f44d74a958ed61f22511c13502660b8246ac2931ace319a24bc355092d045e03a811709ed21e629d831d00ee0342426c41321463daa400c567220a315a34fc69f100225d429b8a2290031a7c43c89251c26265c26b884d062a0c7c447893d11e614ac02e8981100202248208a950ea231a2426c4d7220e135c46a8ce10d3e21e47098c69109921e634f831b165d213626b884d018e1a7c70988790ed2309243cc98d132e15a426b8b4c909b135c76588790ed6265c03e884d0ad2441c4c64b4d931a131c4264b458b36031a037c06f001d2c6e1458c18846b269449e890f046a2542575ce871ce52b963a68f290d6924a63088caa8df70f747b14195832a24a48104441880a09e61e78440839f00dc0e782230df609e2571c4110a26173456fc5170df2144a56dcf2f1efd2b562e78515159b04cc2fe4a678c7a18ec0d38a66951f01e42d284f694e319f45304a6384a206aa530d0a315a9232633f8f468d971d5c4d740af935a280405786b70d9626bc3a7895114063b1c4644a0385e224f2464c72f13591c765828c22815f1c740578997140224f434286f1135a1c5c13d82f10e8e26bc3a7893d12a20d14630881b14ae1d34515898c8e3b1d1c05787708d9b2d3c7e440af8d0a1bc44d68a03015e1b3425f8718815f26b438e8a01127a1db44d782f10d0a348c0d78a610d6e281446480ae94c31db43a68d23035e1bc432c89af127a3ca43a786b512a241041078293068a02bc816833294071bc4342865b04f6280449e82f1140529062b98974947b25d451cc573162928163a789508e3b1bc4342865b140224f44d6871d05e209ec501c1af127a1d1c3a789af12a2318453880ae8e3b280449e86850de226b438b871d0d6e1b2436584c1133e) (ReplayFast.packedGroup 6 0x4ea098c0ef0d121cf46e08705026207f432b844682631a2440380ef0e7a002c6e081310e0a11043838f91062a083c4d782e31c9e197c2b08751113a051421981c9040e159c0bf8204913b00247d1901d07b210cc0ca8f5115e200a22b0c689100e03bc39e800b1b821c1c18a820f135e393c2b081c989e610cc3a8820717c205fc492877510b904c63448a0c81df201c6e083151c9e1a241078131039222bc01b889d0cb619640e281f9080a003c07788b30b1e172c09d48b3801626bc0a2842d0e321adc3a88c2b02cb41044668805213d051600780ef09e613e4456901702ca1d442b08387028922be204865d03fa12de25b84468263201c20a81c9026110566e083151c9e083c344807b0b8e163c68f4131900e1a246e083150016393c10789af05c6196c32c81f9026200cc20a8815a01a2612098c037081e30243a886b71c5e2f8427c805102622492403c0c70d1222bc0e48a8b100d07260e48f26900f031c3448807102a00dc459882d00162afc4f648b3863e15046e04815900e23fc0638807102a002c41689ec915f201c063800b11fe20b47c888af13da2056297809d102922be18f86890c7122763438a88900f1d440638807113a1a240058a33161d22966a588af15f1227640380c70d121d44005889d0036229418a81cb1a962be440488af849206b2452c975124a254447989af169e26044df893c913b002c40380c70d121d4453e853d161d21764e5835514ea2e72403c82d018d1da6208865886d3044c12782b906d1186618f8eca88e323cc5848cce871705442ba89dd0f790dbe1b788d711b10dbe17d830511e907ce0e28a1c82af25144a088dd0c32244a025c4531eb9002e1c581f30ed20dbc27f800b15ae2a0a005c74b0ed20e2c1b78cdf03e6239402586990d021a6c331800b02ae148455083b51a260294053874708e2267c5b98807016a23e2403c807031a2492403c92512a228dc437436f8e9607cc4ba800b00961a6c34088e5100e0dbc3b4838b191223943a4804b0d021a6c331800b06222a0c45285330e8e20746348b73035e26944c083f310ba2c2a403cc7500950e2e1c5804b0d36002c34c801d124e012c34089a5127a012c34c89630e96012c340800b0e8e1a6c4038b73121e26044a890bb11e5201e025868100160e2c3a586990d36198c403438b83e625d216fc0c305bd0d4e1b988d483e7012c34c89630e92263426b835311660f0c3a588e500961a0434d866300161da444e892f03e60c445418ed520b2149c0bf8bfb02ee28446a880a707161d1c5b9870b110a18bc3b28569110e1cdc4738903107612ac65d41f386a61d2c3a484d7113a1da402586990d36002c457874703e524be44e83531166012c34c86810d36198c26b8981121e26944798e9b1c0e181c18888351daa22047de489d86a622cc3a588e50e92012c3408769170e24bc4ab8c69130224f44d28951052622724abc7690a822ada497c04b0d021da41a98b870f92276a459c00b133d0d4e45984d711ca012c34c86810d36198c0058925133e243c4d29095169e063417c860706a523963a482770ed22394644804b0d321a04497852115062a8468980a5014e255c238c5a304da11c478f8d0e92af1da4005804b0d3223944978521150632243408aa10e82344c04083b505c61d2434d866312c6267c4c6890f11e639144cb815500221ef405d492f8e9223da472c04b0d321a6c00e800b11ca249e493873b1165249e3b48b871165239602586990d02002c331869b0e961d244728981100f148448083e9046a411c40349018a26145c58e81411e6a13e2472c7250e4213344ab890111ca24bc6d6898691ef2604266898c9167002c4cf804b0d022694459804b0d361a043a582349167249440187f700961a6c34c8963116623dc437874b124d22ce025869b0cc6243c40388910f12200c440860703723cac0c68fbb083e346a44ec6071eb50dbe492899f12a2243c44e89a482af25ac4a088fd12da227448b404b80161da43a4873d00961484299853b18d2055c710836e82af1d243b4873d009614842998c690a761cfc3a58157062226344c084cd0be3254488688f286df1d1c3a58867133e26044d4895111e624f42668b2a82af1da439e804b0a42002c3a3874b10ce24944cf898113522544556890f099a182463b404b8ed21cf439f874b0016012c2a0831d0a5e150c53d90750e8e219c4cb85690be1012e3b4873f05c61d1c3a587490016055c025831117e225d40f9c049131a0dbc4a481f312650dbe024904112c625444798b4f127a243c4d28011175107ce263829303e5012e3b4873d0096149c0ab874b0e92002c59d8e2117c224944a88277067e28fa025c1570ed21cfc171874b0016012c4928981155a23cc4ba8b4f209235b2025c1570ed21cf42a2873f0622012c5f88e9a82af1da439e873f0e961d242958d8d02ae31a4459831106dd22ce3b48d8d0e7e0b8c3a5874900162bdc4338925133e265c55688f3121e22cc4ba4af79b1a1cf42958e2115ed2d3601980310df922ce0c688b29677002c2938ce8947f24944cb8975169e2cfc51f911a966333c448d4af782ae31a41b74aad92a20a3449246e38142003a2f8c90f133e25d44d48add206109de684897483e72dcc393880b0469002e34687690e7a07cc005868d0dae18f43b4873f03fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x652561ceaf1dae406255bc5271e0e145c2e78aa79e6a41b41f184f8953315e43cc4a97899a39b246bc6891515220e4408a570c561d5c1da91168c63233444187f911ae18c24fac53b062e1d0c60e869b003a27d44928bdd133e14ec18b87430cc6356c4874a958d3235e2282c4cd0b86021c2824a8986320e3a53dc5831ddd070e00b81c3098214fc6258449075a01a404b80d084f3100c13c4a758b9a3c72324c5cf1b75098632682610c9129ae1878d7e8ab339c43ad432fa0e2138414a829710a21dcc41c8df2858f009425f84811aad08f6290831706222a8208fc5210e862a7418b8aa080f71a6c09d908f00f5037e2db856d116e22d445f8a57155621dc3ad823d1046133428282c70bca20942ac811f008a1e5419780de94c3130478c4a598af230d251fc4cd137928de26383c31bfd28ce37b8c509333256c4cc449f8e2e127c37e403d8ae600f2493c4110826249a50ec295189128361898a0c9423145c289809d14c11d7620884130eb9283e7c88718941b027c56149f580ee14ec64480d50ede362a17ac29305ea02324f6c51d0826144a274c2871e310e9e36d8bb8808301041d3446d89020f8a215c3c30ce21c8473c8b0d031a063c0c38cb50f221e54239846d09d210ac02e801293bb1cac52c8c9493b714a44dc49bf8c4636824dacb5f09c233d46c441dd89a205fc0ee4987862201f2055c13f0155261680082e092af14cc507494582ee06a2497c08300aa02e62728eed0171249e05280a7214d01fe297807e92271a4c54949118d1a2832473c56d0b6e2e8470748db8cd2181c4408b411bfa236a472c3f3099a20d442c85071432021c78148db91021fdc2268e011a92275a46bcb8d05611f76182884f0fba36fc63884e31c12016c3cc48c58a761d0a461c18709ba354a459c671158922be76c87c7038e2e5a455c671126e27d446145878b0e016c1d4403d947600f46e84163862614b40b144dd8e421c9426e46d38da6299a44ec07514ba18ec1ef83d7113a00a2452c51f1e590db6149877b0eee1e947dc836c913b433403548798dc621ae0718eac90bb14d427b8d0500d520c61898638903b3574271407f882a01fa40ac75520a10e2e02d838a9013440c4a848078eaa231224bc00d183d05861728160820f20b408340f585f6125a038c5a321f101264168048801f01c400740e981d2003a071c0e3001d03b6076800e814b0294007406780ce003a035c06b001d01a6034800e807300e40074009801203d2054c009015102ae00480aa8f1f15a47f0473b80ea16941ee84fc8e7301446e8437386e63d82382c57d132d1bae4558ec1001d03ae075800e80db277c03682bc8ceb13143c7872e8cbb13c47e58f508c0713145dd872e89b30f4486242638e421d5c26c862a811b19cc78b408b85ea22f445a808b1122273c5558f451e56023439087231b02125413187a4858f03ec08185e4811f1c8c1f984c710b222347f48a190a0e2a9c32685c3008a0b1c130808e80ff027c18b801d20b2180c03f441980ea166c27b40b180ee0c7400e80d50162140439d83df1afe106415f45018a022e1a058c879063a14ec5cd813310d63e9c058465780ee3f322fcc09f1a251746145860705ce19a4418456183720b9c3348b1e8a230bb41aa828b173d140618e852f1cc219d42fc8b9a89a32a5c154445b801a10442f04415862e14bc13289b908b622ac20a445b8a5e26e420982650286174220acf9f0a2230321f8c14321350e3e03b8d8a83db26d4737404d92c626a44d2860f018e135c00589af082a267c333804d14a207b456b83f1136a2a9a026c963134a031c0268415133e199c47989a90c1e135c49e800b135e243c1c78ad70e821dbc1f889eb1ac11056063804d11e6135c4d2841512790fc6063804d11e6258c26b89a5127a0fc420ac68d1cc61d0c487838f15ad0fc64cb80c7009a23cc49e82ef134a002c4d780a1041f1d44699420b82aa243c182800b135e26a44cf80c7062227ac3de813112c6004405e805120aa07f61da8bf4826314dc55740a18c8a267c5b980c700161a6c10585210a7614dc4c089630036199c4d489af11e604c418d81fd127a0a144f5888d01422d1a0fec00b0eea26bc3228b73018e07f47418bf882631914063800b041614dc290898112c614ec47989af07e624940b2862505f60d54466893d02621fe4402885b06f635246b4420b8016076c4cf8a9905c60c7c18d8315135e24944d4877502ca23cc49e86eb0dd2234c0aa828b06aa1e3442e8a1b0732063c102c37b1b8907f6177808913521ba437588cd100a216c5358dab12c61f344f382cf099e134422d41ed900e072629981458d362832050c1af103a28446a880a1179904ee2908a5081df20b4403820f01de14dc00d85330a421a24005813b101207b40e489af028a1ce40fe820704f623cc492899702ca0d540aa8a9483ff3e4432e41fd83fe42140d6802718410516344814483db1a2418a88a4827703bc403820f035e072c09d81c9964e236c17d8910828b082c1048809050e06b209dc93d001624944d7816507e23ad2098c925135e265c1aa90fa81df03bc40386891b820c541718e4f041e002c4d786f70262105409d865f102a326209dc1af027616d40a28165924a1dd44e5414591e62604280893c827704ec2b3875102ca07b209dc4f7197a) (ReplayFast.packedGroup 6 0x23cc182899702aa25d44b18011127a2f1c02489a5018e263413b8d33103a01543a789a90c1e05441db83bf041e295c4548dd5052a0d5c31a420f90e622345e2841d1e550546307866f00221384838884b10aa28ec14a888b0f8a21cc79581bd029a0fb2049c30502aa00443de87db103620d44398151017602f40a684271976179401d8093092612c43da87b90ef21e6c704825f1bd107f600589af12ea28ec52b8df10fbe24944a88751131a37544988dd0823f243c4b188f3002202e44cb8521041e047c28b8f6b0102029c2da8155060a02ec3de87c10f7e295c3fb883910ea002c4d7823d195e17944d28567044e160c3378e4917be0ed40288df303fa1a3454e892506aa0ac47a58d06847b002c4d78109130e1a045e78164823f243c4b188f3002202e44cb83e9023e0ed411e89a51a2619bc0408427107a1f1405dc155060a02ea11ec20f0a4223cc05c89970826002c4c38681124a249c0aa85150b6a26bc4cb83f105c2074c66d82271731047e08f852109f201447248567041e243c4b188f3002202e44cb800b130e26bc1b7892502aa02f47bc8b02823f148427c80511c92159c107890f12c623cc00880b9132e269411e8aa10cde047c4cf800b135e055418280bd0f7a295c4f587df140a26a208fc68d023d083e2908253041e22b43469082841f09bc197820f15022f7a137c2530a423b0c0518320841f094c1ef83d7121e23cc49e82f30a4202e472c800b1fd626bc3a18321014604a44d2820f04dd0cbe12985210a2e3dac0a08f3509f20f7c5ef906d121e23cc49e82f30172002c7f58109135e1d0c4d283211a6604a472a865d04dd094e2908253065e3dac28b81411e6a1f9a197c253121e2b744cf88f3127a0bcc2908963002202e44cb83e90ac20cbc72484f90b5601444d781550a2202f449287c1015a411a197c3e9132e258c47983b50902109c5ef883d00a20cba2b0c3e9132e258c47985671c922f7c1da8051084e20f4197c7c51545094e19782530ace30cc724432f8a423dac28b8141154d094e1f4890f15ba094c1908521106e29546468aa084a7002c4d7899f121e23cc49e82f3017202b44d288bb1a66223452b82528173243c4f0896300161dbc4d780b912ae14cc4d2866f065e2a0c49e80b111e6202c4888a8f133e181c1d28ab707d222ec4f8888d12a21d3c5ee8882874b12fc5ad432f93c2258c48780b912ae2694337800b135e1dbc49291150d1a267c0c6832f13020fcc1d288f30f9224f445d888d0fee3b8a1d2c957134a26041f991150d1a267c303818d001626bc33785db00220bfc1aa83a5076a3a544c685d105520a3c46d888d0ac117461f987fb0fee22442b0c26111c90e963378a791a350cbe487892501724454346899f031a002c4d78957134a14cc3b789e10e820b8c1978aa1076a346c44489e90ffe233c453895106aa1d3c1588bdd00a20e943af432f8172255c4d291150d1a267c303890f031a27844b1866f0a66002c4d7876f0f9224f407ac3550ba228d43ed888d0ac2107c45d40b98ede02e452980f5124a031c13b89a501721dbc4f0890f1222267c5a79095031a181c68d887f0f922d1c49e40f592ea002c4d780c7131a15cc13b89a501721dbc4f08963121e2a0c49e80f5170e244455988f3133e2d3c008860715fe0e2c19786c31a5103d63b780b9150625d400589af018e26342b9827713c2258c48789a50cde260440583f311e63a443468b4f170622ea05cc975001626bc3b789e112c6176c48785270a82260467088f301722694063866f101626342b980f5124a1cd4188868d1daa267c5a7817f0c0e221207ac00b135e15cc1f9866f00222c444258a3b10a6222c472872304c102e648789e112c6150447980110a4e33844c08975001626bc3408049124a429402e82ff0dea21846538855109e0ed43e287ff119a24bc05c8089127a074485a835502a203d41cd817f1a0e31cc2c286b70ebd21864c089250dea29941da8ca6901724f44c09109130224f404483f303722c945e188610e46202c58f4b5b8b42355a2bec5431222150c2be885f124915f6349899700161cf4172835516b62dbc11483dd02fe15f42684b5b86aa0b944cb800b0d2626a40ee857d0eb61344466817f109e1f34307863d0c7e269437f83b518623f220eec1dd0ace34820eec35505ca07725a3c28b0f51001e69380070aad2b26564893c968330a46894b3b86363132595c08701062712593c00b135d0c5e18b88c4963f2604835893c8c9716dc325438f910228ec6fd862e81ab0c7429d80d5071d116e33d845a963b19ec31d493180a224c2584c5210a4e1d543824af5905a0e72498c33d12612b3e2a8833894e3186c3948c550cca02bc4d243a186b60e846ac49478cda22a45ad4803857e069c6a282bc8b8317042e187a48d5736cc78587188d0f300c1b28c03034e0b0460181a70b5a297427886408a3716e42b584ad0bc5055e2058925186219f4343865f15ce06bc0bd8acf0d56226c5e5851b0102353c054813f016a200c5fc81569007401440188b71d6e432449c46ab959e19f432f8ae702f62bd46188687214629c466d83f115be173c09e851f016a25dc0abca3b0d56055c4a346ab94ae0cec3a5833d135e1aac3ad4acf959e14b4618867d013a144c2548f9695f3202c46090c895ef14ac5574af1838a)) (q (ReplayFast.packedGroup 6 0x1c94148828f119a231c3a8847110b6204c4c68415130231a400340ad810e249400589af06aa243c17c807f133e063429b80ad13521dd40b286090c6102b605c80bf010f021c00580ad135d021e4d2807f0172243c043893d05da030406a80d71a662c9a06bc0d7017201fc4cf89a5010e24f448781b90182035400c86690e961d3c0788751044d03c64d7852b133e181c5ee843f0d32220c1da888d1376111206bc0b900fe267c4d28607010e24f448781b905da030406a88f30cd2265c4ba80c704ee17d41a989510e9626bc3ee88cd1e7603c206ac52b1529030603f8e2b010e02e4058800b0ea20472058c8f3130224f44cb8c6911ee03042bf85f0810f267c4d2860700fe02e44cb8311010e002c4d78131155e25d467080c70bea150c3d68c6911e621cc5be408786222bdc03fc087124a02c447980b9132e258c03f898102aa002c4d780d501462694473898d018e04a43468a9b14cd035600589af010e249405680b900fe021c492800b121e2b744d780b111e6265c0aa896313022694473880b131a1d341054087921e258c05888f3002202e44cb807f05fe021c4ba8ce100ba055440e800b0e09021e05888f312c602e403f898101ea002c4d7808717ba0352043c00b016223cc4b180b900fe260404380d70d6e03564d7890f05fe0a7c008899702aa0d544e588cd11a2234c3df88770f1a34447ce884104b202d406a408781ea002c4d789a9121e02c447982ff12c6004405c899700fe26043ed87e10f12295c3e18877103e05541aa89cb017630dc6888f9d10821afc360808704b21e5a06bc0f50d1a002c4d789a9121e02c447982ff053e258c00880b9132e01fc4c080d711a6224c41e8151134a2c7437a8c73076a0f5c0d7817702fe10940d481e7045a09246048109186e046c4e5827d1dbd054634689a90022260433783f3172610a421386e709560ed438c8be304f643b206bc00b135e243c05888f305fe0a7c4b180110172265c03f89810f8a1ffc3c6815506aa035c7ce884104b205444d2866f016a177406a415185fe05547ce83551082096414f8011163a05441da81e5084a282406a40d79066222c41a87ff01ea1a3400589af121e02c447982ff053e01fc05c81eb163a1bd463983d702ee05fc41f81a9141209244a88c09021217843a88c4f070a31a447b822701ad07ae3c687c5001626bc4d4829f121e258c05888f3002202e44cb807f130226943378b931f6e02d437480d481eb03d459341518cf61bd431e81af1d0903d60a8829f121e258c05888f3002201fc4c081eb107603d434686c904522dbc41f83b507be109c33789a50de22b945e741eb8ffa054448780b111e60bfc114817f141228120a8c90f016223cc17f89630022267c56e818d001626bc0a888870fc21ff46fe81eb1c0206bc1078b8b134a1a04691420f8d861b143cc83551a92377c3bd41898512009c57241518fd2258c03f8981017203d43a68c6911ee140a07ac3e907e621ec4d240d586aa02ec50d808701120e02058c9630172035449e81510a7602c4492800b135e3f5c0c4861b0bd623341aa80f4831302e406a893d02a202c4492890f05ce01fc0058fd7135e0a2c29d8963133e1a341aa81891352083c31e875102fe089c268420f927a0a2c173899713021adc54d89cb01ee106446688d1131a31a447b87f9100a216c56488771a8631f46e48617196235320c4c1510172035405880be82a302cc03f89630172265c00581370d0201244d7870502a1035606a80b300fe258c05c8997001626bc38281370d02261c0a8c92506aa3bac492807f12c602e4427857b1f920ed465386f4826f002c4d7897513022694063898d1c1e00f442c40d5803a02e418b80d500161a344d789f5017f1d3c7eb409380ee200a03fc01d0172024c297807f12ea02fc20a85f9172a09944568d82817f2c9c00e809300fe25d428080b91fae02fc3aa893d003a024c03f89750a02249429789630172054433d884d0ea22b7c11380990eba41bc2ea8051026e03320a8c3550eaa24f4297899f0bd6233407acb3901e102fe00e809300fe25d42808925121e24f42978963134a19bc05f899f031a181c07a40bf81720074049807f12ea140448789a50372249417384ff02a2159c4008e4917be02fc6894151851641bc5818051119a37344028b4080ff024c4b180b9121e135c00589af0e0a054430d807f127a083c3a8827704a626940c489250d1a41fa0c4c2ed20de2c0c1aa828b09a2017c46681810312213c3fc87cd1d26184483e42538016135c4878093017201fc49e82ed02a21c144d7867b08b641fc4fe823d924a05fc1aa828b09a1083e48780930172135c03f893d05da002c0a88705135e25443ef88cd100a08d433d845b20fe27f47d0892482a3243c56e899f09ae02e40058705135e258c0498151134a031c303898d04ee2f945f48925109e0c74466875b067a1c2a0a8c90f15ba135c05c800b0e0a2d3c21f899f135e258c0498415127a1d344c6827717d22144427837f13d223344928daf1aaa0b9c521411f92a20d2c6db4093823e25d405c899712c623cc27f890f001626bc3828151058a083c4cf8add169e07f4049420f8172002c382890f060a265c0aa897512c6004434681fd0f7a02ec05e808100ba24944c3831107c2396a0a8c11f0172243c0058705135e) (ReplayFast.packedGroup 6 0xd5458182e5119a1344427817f079503be49e8975132e0a7c34a9087178d03863aa870512ea03844cb8695062a03bc558849b018e09dc23840ef862a258c4cb86950a8a02cc31c813681c3265c3aa85370a56150c4ba870519c211c2062c3551651011e54d86db207100ae7e38b6a8003031414f89ad000202d42ed87f706960a3409482ab03d2243c0c08cbf20ae295c766875b08e604043c08e3510d2054402385890c2a41f2000c0c5135a0a7c0ed8127000240dc0b74001824e076c0f4880f14ae0d2c146899714563b343ad823b08e61e0407787cb104a0384015800102d6410a093c0c5135a1fdc52b834b053e1d6c81b834881c3295c1a5875b03d2203c7e98aa502d61544015404783d2295c766834b0eb611cc11d8795051a0a7c0a88825016a32d40e4402b83d2295c766823b06961d6c239879d0fca1e643e987810f96203c14681931672097402380e10056049c0f2416f851a07a452b834b0eb63b3423980ef104a08ec2ed87f70556136c68b81e914ae3b3411d834b0eb611cc0b78a9883d31fdc58c80c5135907262ed8d1682df295c1a5875b0af23b34239880f051a05bc0e441e584623f4a0e4c0ef1049054652b834b1d9a1d6c2bc90ef08e6203c1a5828d02a205bc41241518c2e1b040a841b387ba13ea0a8c80f19721aa40a8416f8aa231ec0b5901a82a3320c19c40ef84763e3407740c582a2031452b834b0eaa001c0e480c082a3031452b834b131a37544ba411f8d36041e4478744818b047c08380c5000d041e08f899f00f61fdc440834b051a2694063860702a213cc5c2810682a314ec4798533132e135c0b78ad6823f047c3c28b0913021fdc1a58755051a0544299853b132e23cc0b7cf4f0c4a001a0a8c9750e0a150459f4131a1460fc208fc7f714ae1a343a182e31d9a282435b8cac820f1d0c27b82e3184d03be310816e814715e4777407d9db23794651407b814624f4003807d0ace002c34d89af00f6031c083875114fa03bc2a085430a5e1b34427820281df249400589af0ea22ab44ba88f300ba0ba408f40c58e9a03ba03dc58f132e002c4d780a3000e159c03d813105c60c7c18d88f3124a05541aa87512082156203dc0a30b1e001c03e807b1302265c7a8800b135e24f42b3854b018a0c7c12240c5800e0a1c00589af0d362314479801b05de434411e820c8147001c03e83150d36013c0638f51062e3da4479801b0c4a4344492407d8ace01f4051874902a206cc0038fd9079217cc3a88951000e0c544d78cf3124a031454881e5119a05fc84388c5109e339c7e441e591e6001c14f8625161d06ce03e8749135a1cbc45b8a57207d05961a28eee82af1e2c4c041518cf20542051c0a302a2055c53441518366054400341578146269449e807d0ace055c4d68165124a39fc1348f51132e25d439788b7117a28ec52b878917a62aa46c7863b121e05fc1da866d037207a477884e10e4a0e347a14157800e055c0634165853e1d54051807d0ace0d540f280c702ca26b20f3c66d121d079605189a5127a3d442cd83a702ae27fc4b18007121e05fc4d6866f1425028e49e807d0ace028c4d6874903ca05964928ba7135d028e003869521e6001c34a859f135e028c4928355051601f42b3899703ce055c4ba8a7d178e13442a1816502fe27f437f863f075a19620f3c0a3000e1a542cf89af0e7a18645e3897509d63d420f2c9ad03ca01f42b389af0cf239fc7a8872f116e28ec52b8bd31b1e18ec87a819f076a3f245748ae708162bba0f2c2690b2a069c0f341579ea2166c87841518d2a06ca03ec07d124a04a4171815102ae26b454d8b451d1a1bfc46b82e51279054603e89250252159c6c781a30b3a09a47a889af02ca05444d6416592ea363c0d1819902fe249406389d90ea20ed44a88aad06960314466884f0ff23f24157821311e5055e03e90368253001c4878301135901f6171807d03ca069c0d2859d000e04a40ab81651c8e24b20f2c1e5058501f617181eb135a001c34a873f167617cc276807d073907ae08a872903d6069c0148485090204a431d41eb85c6079415d41e79536363a0f2ce471b1d077618488f282cb055c72a8e471e82363a0abc2e30579054614f9036825319e40d940a9979628940a080a8823b0cf406041098d0e35ba07dc7671c8601e452e40f58b761e3a078c3fb0922124c2ab40d78c1a035614c87a88183089c1be40b981f603fc05e40ad849e044c014408789760f6c224407f9e2a21aa003c07f000e1a4c0438925015a14dc1ee88630252393454d844917c612f488840ad817201fc0038087124a028c00589970e0a031c0568ee9062223cc5bf80bf82aa31a40fe8b70815b001c043892500fe217c05c807f000e021c49280a3018e09dc4c6800b0e0a25d4349841b132e23cc0588be7015a13841da847d0e1e18ea056c97502aa26bc51d884f10e623342f285e91d2e1d6c36585b906ae3aa44e44087801626bc14f800700fe106c05c8355010e1c1458188cd09ce23cc7748c13051615f4670827702ae031a043c00b135e021c49e828b03b9021e43183dd144214dc3498f6d08921c3c48940078172243c4cf8087124a001c4d28669001602fc4d7899f0eea356a003c90f133e021c492818d00fe106c05c89970c8a0be400589af06aa02b44ba87050a2213445818fd7127a))) (q (q (ReplayFast.packedGroup 6 0x3cb429c801915da01e400783cd00510b5e16b8ef48333066433f8f08887f1bc438c442582822b32188caab092a222c01788a30dde19ac1f9864d0f5205cc1888b6b144e04aa1b7c82505360dba1a4c609147d05360a6834881bf22dc4118a570ada308c35380de883b227427b441987be042220ac6d7146219e40d3855c824323043c688b5139e0dec090839488131494204404d809a1bc4355441386163312204c40b0d062d4c57180a50a2d0fee3fb88b71a6d068e34783dd0a6213041f88449034600621f8c5311e5e342a1f6c07313fd0f8e1e188aa87b735543ca42cd923e0174476403b80760b321e5c02708ed0f2601b85cd0221034e0ad809b01a50e9e0c68b1a873b322c030438d8f5e1e921bfc05d00790df63a781ec86df22543d486ad0d5e0a6422a844f0422275a1b4c78310910d4e25282dd02862a1a1a5ca9b1771075e0bb81d68177004405d405f80ae017c4eb43498f4207a218bce83196623342a987cc85cb00441cf831705c90ce60de8d76865f26b44b189a511e6243c49e81b91429034682680d0864301d44e6431f8b5a273218ec313012e0b72119c017063208cc544431b8f3a1fc218bc7b70f490bfe20484b685630d541588d5900a218bc1da84f4846f0d5c11b8c4683871a740e1411f85fe047a18ac77303d10c463d287d9037d0726392888b15560722182c15b1e22033217dd04f0c790be633c804c85e733b45e58a250d061bdc37c42e98efe0ff2173c6df07f90b960aa830501763e0405e41359e3e04d409982da85a316d42b28c68859f129479b4221806e0e0c65e82cf00de044c110833a859f2b0c67d8985082d0b1e3d084668587065c6f042b986323ea2157c00f09ed0a9e01a8031216d09f615c84fa84df01dc7254269a11a308428584c284170f7c105425f804643ac12489fe84a701dc1878523100509461868f46848b0c347d8423d80f2419c014423186d21902116cabf1f223c1401b42298d1e3432113c0750231084e128800d0355083e29c84fc841b05541848a6d0e65041e0d2830d020e395a105c6d90c8508260818d16840b159c101cb0503d907f67ac8bbe83db2f743ab41eba04a29320f4c6c10d7e1e520f2c55f0ab631ec2b787988393414c2834095812a25e20c0c3d9090d05be40a875682c3431c352890482a31ad423d8ae481570b7405582d8828b3cbc4e38f30825f04bc279413b9e5e14c44e941379e5e2ed2097c2c707c504a603c89cc824f1a2c205852d1421047e02e8bec823b17343e341078db230fa07cc51f157103be14a8ee481c3161463740c781120b3c1688725025e2d92062c68709f60f7c1b382c08183000452440bf861a072c7c3868b1de902c63388730814301dc76881a11ee501ee1eb810880b30f3c279404d8d923454378874d0d6a11e47948bce8097375c2f24049809215e42bb879c80931d6c3ab83590d861e72005c0291e5e29ca003c007009a012429e8058800f01243b7804b000e305c02580071fb224f402486951cce23cc026807b0a4e2604044800b135e25d44b182e30636249414580c4809701344ba8049000e2d3c025868901420b8c18d831f111e0c5449288f30a4e24f414589811ada0d5459340a1800e012c344804d169e25d402480a1135e1dbc47f8bf100b2013c47989250a4e24f414582e91b222602050c76b0e7d012e026804900962604293805880f7041c00340598092001c3b7811e809701340638277131a267c4d2860712c6199c5a789750092001c1f9800b0ede23fc34d8bf1135e23cc00d89250ae6012c5328885109605fc44590d3041101360248533028a001a025c007063e0c54479887d127901260248997000e002c34d804b12ea29f4382827701c211c452889248097001c0248817000e01245288997009223cc0aa8925009601ec27b8051009a2fe2025c00711e6189449e828b001626bc024835505f6265c0aa80a11352076c4c68227017e02c4060855909a2016446888d306f20dec3c68399164613e4140804b076a1fac3f687a10ef212b435f84748143001c00589af132e1d3411380e111e602840aa892505f618941aa85590e9e4102070c0070092205a05fc0070092014440b80b18016089c00389af11e60284492862520de24f2050c0070d36012409d8a9d01610136003862502c224f2024c997000e012426b853b15ae23cc0268925001618944d780ef12790136003882d009214ec4798007009a24943128126809b002c024899709ae2b5c29b89630a7623cc0aa89a5135e239c4c680070d360134679874d009214dc4b1899f0cce001c18d84d715ae265c4d480a103d9013600380490a6e14ec18d899709ae2b5c4b188f302aa2694473898d127a013407c8a048093265c003897501c214ac2a1869f19c223cc3828471124a012406380bf0161038608e80e1119a002c4d78705160503864b180070af60384593411d924a258c0038af5000e249418d8975132e263413b85f500161a6c02489a51e8e267c5f486670c0e213c38588cd0239049e4d288f3127a265c26b85210a6e2b5c4b1812710e220643fa87bb02523b8c5934129927a23cc1748997053e001c0ed81551c462c8c68882a721f60e641bc8204824f0fcc04482e9139e2aac75b8b25099e409c75e89c081df03e440440e18eaa1a544ba870501c224f414580ef1302) (ReplayFast.packedGroup 6 0x17ec7c280c905bd16c601a84b90dee1c6c38a824b0d0a0a222c7c30f1bed035606a8ac08aab009c011858e894f17dc38b44a38cf208b2243c5550ab600a2223c447094e397a21dc43b0946121a2d7c4b909521c522afc4c12119039e073844a87630ec468e45478c1e16ca291c5610a2914461da8bac89032f6c225410b874a0d9a031cfa707ae148c7d38e61090216547ed810b033e018a26ac2bd05820694194441995a23f3c57e42b78d222faa0bccc730cf243340bc90a70052039419d4109837241aa06ec3d70c7501ee0bb826f00ee106403d81090d0e031469c82b7033e18dc06e8c9884fb0f7c13e8c5287e338fc1c181d306560b6206cc823101e340406c90d686d315cc0b243378bd2012c24685bb06d108562db81e58c12133449b8671116e22d456288231556035c14d8d011a862bec0f24149859606ec6e784d482470ddc06d8337066a0e4c1ca822f042a1c9414d814902462bec2af434b8c1e37747da42298c1e1ba451441a38346151c1a541a383460fc436d822886df22dc1b788b48a170d5c3bc40df899a22dc06f86bf1ef90d4e2638d851ba90bb64d9850b05da1442132c09f13720d4c132428d851a20a22d6c67121cd09ce76c827313a9167e0ae855b0bf916765cb87c687171c841c5404d8cf201320e4c7230391166e39189be81170fcc0454599898e194a16bc53b17210b5616a82d68b2f17344f6454b8a9617622cac54b0b5d164e2a587528b23152c2ea458f8a9616c2004c54b001111862a5846088bb152c22e44638a96118a079c54b01e5162680f898c81d703ac4c6457f8b2e26322bec59b1319039e073898c8af716644c6456b8b9626322b2c5c9131915862e3898c8ab716544c645598b2626322aac5911319134e2c7898c88b311644c6438b8e46134a026c6c900990bee00682fa86e7131c1c542ef85de0dca1d2c025074902662918098892f1a0c24b400b8a62002a2a9c69121c9104e33b841286170c2c56c448585de1212083c68f020d00ae33b802a80fb0c3c03e41c3861e070a281c72b0a0515467f680b4881b2e5c20642ff8d060bfa13cc51f04f1151e29c873a89b319f426c44438cfa110a2a2c53510ad150e2d58d2c8a83106c4cc453d94e202d229dd037016914de7ab85028a67315405a4437875a10da142cc6d0a21034e00b853f01a6072c00b8284889715944c642858d160a1422540678f8e2e5c0e380668a5f2ee41ee8539115a2a6a16ec92305fa140a033c09f06260b72031d04d00cd001e003806288ef001c23b42d3800e0b4a295c0071241149e0039028865f001c19740af800e02ba290c00718850f9e00383e68a37001c5c74329800e0ca2195c00706551446003890a864b001c1924323800e0c8a285c0071271141e00387708a07001c4d54501800e151a26dc0070d4111b61fb84db175d0abe00782af08da13e227ecf591fa113d600389ab129e2674647890c89ab209449489e309aa1dcc3e744eb958e24cc5a4893489cf19c474744db84c21bb2269c60b0c1a3532268c69d21b5133e0038f6711de24e2261cbdd188d12ee1da8eb080cf019c756405b89c2138c02d8d86889f0bf482f436d8e5e02d213bc2931ae9078e0f186b481f71a1c07d41e599060792121c74d131907960f2856b0ab507560bc824282370bec37a80dd854e075205ac0071359024630488bf10ee22dc44b889f0f32146c35d844f0dde1ab2032c5db016a0a7c45f87c3116a273c45b890f0a960a4c75f8cb9104a020426384cd09aa23dc13b87770efa28943da87b112c60074048801102aa08341a1806481230204479809100ee148c066811b18b5018e39788c10f1a22fc43b88b7101e063c0c3818d121e018c25d904112a202bc49e833f185a26a466680dd19720db428d8c8280c722d403187a90c0e2692031c8c10f1a22dc3fb84c718f6134c26a87ef0efa1ec44a8833f1d760aac0aa815300c512ee30d804e896f0bf46d24255850e0952258c51f09ed00ee01f803a856f0c3c1b38555056d12b63c38ef887231c843118aba802b335c0258015072207ba255c07720111296148877a8937160435f8bbe869b1b041a68c468927067c6d8408585e202144e88732890b052c04280b688fb39541ef827d0c8111ee3d08df51e0511e63e88192812714d4187809288ef0b0415e81a52065016602c82ae88eb1c5c2f7871888e71304347871488e31b0c3bc40b98e5e22fc3e180b914f5119e52f82ae88b73e1c16b8f82846714e41199044888b06941f6906087830dec4e143279d660a5416542d392e62c544b841778cfa2a4c3648176836736d419d41778cfa2a4c0bb8a9b05a60f7436b88270df638446da8e3f07820c9c222840500de06cc2cd8752888b05dc33e83dd0c7e2a4c649892b0e023112193c751064e0ecc03780e91d5a04fc19d43c19f223d7a193c4a108c10b4e0898e47036505de33e8f2d0a7214dc1ee863f05a60f040cf8177064e11121e0c2d30cfa2a4c54d8f2d0a7214dc1ee8ca900f213ec7238ffc85a719f454986c915361b5c1ee8e110782116c6548079160e13ec3a9810b1b6a2dec16983851f223b1222dc67d1e5a14e429b83dd0c7e067c19544458cfa197c202886307ba2a4c35b86d7088a25dc52b89af13962492222c9df001e2bb21e0c67d07820f74708867d0c7e2a4c0e581d1128a)) (q (ReplayFast.packedGroup 6 0x273c11a40b785e6068434e828704aa127c38b82710a3e003c1158403006a00c479a85910a3102a6032807b1ac601e400485430052014405a80ab1a7a0ed4054905d05e63d6414188bd117e22443e189971352267c479890f134a3f0c0aa80b7017a02040ef8a1707d231aa054c07900ca002469e85430052147c02c819b0152146c4e6869d050e09540bd821b040e10f4219871919ee144a03dc2e90013019405a807b018a358c00485670af6300c065d05d132e267c479890f01222fba041c97901222ad2004c07b0e96031403280b50156219c397841b116a22fc55588770012265c4cf88f3130225444d2809102aa13346f78e0d01ae28642f38cc701060fdc11084b280132aac03c868314662a3400c80cb0766003c0048b5305a20fa461789808197118c1e68460818b02d4864807b117e1f0c45a89cf00a21d2c04a88f31302388c49e40858122178a03dc5a300ca14c417389d280cb1d1c03d8687180615ec2d180b50156021403b8a6b057205840628fa7076a1d2c4cb872d2082058445a89cf1352267c49e8951046a18245f9806502d23f0a062c74b1352267c49e898112a2243c26682f4810b01ec60186870af6168c2b380b501560214162905d02c21ccc45f8877018a0ed427882c102fe06ac0798abd019503ce0d590631f864302062c0ab00f6168c05a86871806021482e81610e660b142bd8567018a13e428084ff01971d2c460878d117e1f0c0b08997121e258c4798951117216ec2dc82e4818b014404280ab00f6168c05a8687180641740b0899712c626a40f088f2810b01ec3438c03010a02ee160819b0189021605580b500f615ec34380bb180613b43a5808500362404208800f0336146c3428af0818b0b040d08526817702ac05a807b0b4601fc2bd40918b6e260203fc72f116a2aac4798997127a2eac4c0407b8e8e02d4055807b14d61d2c43380f30122265c4798963135205540658a5b0dae243c33b8b67117a22fc41c87c301760c2c0408051018a3a2427d817f0c6e0ed41eb8a1514ce32ec67f807f035e10841708fd50b21032e4b18a6b11e6265c065899f0c12078402884fb05820ed47fd41e18e6622fc3e1899f02aa0c2c05b80bd121e020481a804f148e05fc4d281af1f86107c51640cb8cc605844ad830d151a032c4ae41ab93263f0c4c740f390ce1d2c03d8a6b016a02ac048850107ce13dc1da8051132e23cc4b189a9130225440aa80f3133e296c4878b6714ee0c2a079c5b711561af435d81e4812303cc03dc0b5012201ec3a59007028b24f4479898112a22be4367407b812202d4055807b0e960f9c1da8145168612ac0bf81610e6622dc440899f202226a20a2c50109ee24f44cb88f313022544028849c80f7024405a814500f609bc49e8963135226944c0890f0cd60782048c2e9016a3eac05581450e96219c82080850c8a24f44cb899f11e6258c4a889a90c12055433889370526083445a88c1158a0d0c1a089cf0f1a2fcc1cb8257116a273c45b8881012231ec19381b10d760c6c14040858e5e22dc45e88b51122273c49e899f11e6258c4a889a9134a2fcc3388293010a06f411481bb115231ec3d241458dae260c26a851b00f205fc5338679065d04a603b81aa821f0d9c1b186e107be08c427d40fb88ce00a2079c76d07fa03ec36f89cd0dba01e40a282c1075e084a053c2db1dee029c01b8ec108ce003c277850f08ad032e33186390a81009601282c309f60f4c05286eb1d5a3e4c07940ab816a077409485ab01561624171865700ee29ac107819709f60f4c04b8ead021e032c0fa831c841f02d4100c307121d06ae1ec820e825302d42c482e306ce29ac15e82bb00f200a40d08ff48157168c171876d01560d9c15e81290ecd02ae2d190070e8e219c3b6858905c6009401384bf0dba0e9400587670a3a09f405581ab0b62030a055c76d0ece02ac06182010dfa09d478742018e2a1c6c10084da8b13280c05a42b986ca0ae2151c18d05450f063ba89cb135d0de61bc83c0859f00cc16743b3879e0eca2acc6c70a2514b62948b971679145e31586330c1a08e40c8443b8a5a310220ccadb00ea04da180c4d313150b6614f83010509099e4db867f201a18ea110c77b108d07ee2b38da70ab107de3e381a30a3a2ed43248d050a263c7c20b84b90bf907362b085cd172e173c0d1851d176a13cc6828a9f083240640e685931b86067c11041358b9a10c2061c4b9006a1db43b3874b06ce0d947ea80c307960a2426d8fdd08761c6a061c4b9006a0c3416c82db026a127c7ee81f7018504d618684b903f607c42d780c39bc218042fd80c302690326260871b0e2a092c34e8288813f00c43b6876709821cdc064871b04ea027a064c76d09821cdc018876704ce027e06488670a9614941708605013e3e12218c76d0ece147413684f30226042c54f800b098210c4848410b84da044c28e876d0a2e276c0858cfa81db162407685928b673e4470a8f05006e12e4381871885bf19e47c88e1519263c14569900d081e3dd2153c6790346209c06e8c73049e02b40148137215e3264153887903960a2401b8f9109721c62116c0371f22330a0d5c2bf026a1804786854a81570d94159822d0d0a3a8405581aa845b18e42ae41d38a3a0bcc2798649006e3e44251822d03a6330c7ca812f191a09cc5ff40c98c02) (ReplayFast.packedGroup 6 0x136c1e5403b816a1d1c01d84ff000e1d2c820808110ce25d449e89a912a2269417884c70526151c30788a90f521c9c48788d504ee22dc3fa87f3037602ec30d8983124a0cfc58c807516020a341998d3b042211e43da40bba056267a05bc5490ab902063a590410076001c4338975127a26a44a884c705e20a4c040899f0dae28c45d680c502fe0ed4064408185260bc4304882504ee235445b8081035e02c44b1868308161e9c2e781fe80771d1c05d80bd00761d2c0038975130224f44d489a50c1e02da05ec52b13060bb201dc0bb0e961b5c0038a310cf22eb40bf83b510ce02f401d40c9924a0cfc58c8d6b0fea1ff440687a9148a0ccc30b861509c208442b8805e818b260c20a403ba0821cbc4ba8ce1130224f44d48951116e22d450e8603052628ec3fb8cb9139e15d44d88b1913ce00ec1ce40bd85c614ac7a382ec8177001c4ba899f130224f44d4860905e21d2c05bcb2112a102b62b087c681073d341c1859c80f7158428940418816430c5cb889a8073220451d88252026281a006c4c702e900261db845507d61e7a003c0b5000e1b5c5dc874b00f6001c36b80830012003481b84d710ce265c4b189511fae2ab44d2866b067e076c3488beb174627cc06e8039116e22f446087f7101e24a4448878d163201d40bf86d1135222a41a582290f4a00bc3d7877b0fe201040c28d648157383c4c040a9851e1292041c009206e001c518817f00f61d2c4a88a4b163101ee004892480eb036c83c407187ea11443cf404182a60102012c1530ade2af2003c009001a1d2c49280b50a762ab44a8899f132e0db445b87f71632001c4334023931e19c44ac400d804a168c3b6807104da147432480750046003478f86d7094604d42ff407584da168c204807b14ea0c84218400d80e20094011800d0169008e28e85a309e609b43a5876d1372047403a83ad082e27340e983fc801b00242d180710a3a13cc1da80250c9209b43b68747025e3c7c00d800d075a3abc302840d0216008c25c83fd035a08b435b870d0e26020c0b084fd116e220409c899e8107071c10340718e96168c00480830a6a01c405486d707fa0cf45ff8117128610742a980b500a2198c6368925155a27ca038c8670a6a1db42d18071098218140ae815b139a152c1fe803509520322054c0b50106250c03a89cd07fa0cf4028874b0012249429d8963133e2ab433889f281071d2c3a38025001201ec04186d707fa0a9c43380b5089e24944c089511352269439784cd0c1e437203dc76d0b4614c403d4083816a00243a58747089e219c4c08963133e2ab44d486710691009605a874b00122f84012852b124a254419f872f116e1fdc1558051128500962d180250a621db403dc4c11aae181408684f6804b1d2c03d8025016901ee3b685a3001209b428e83a500f61b5c3b38113015a355c5618a310972262203dc51d0b4613cc3b6812f075a2402012d041001214ac3978439116900263a380ab016a00241b385ab021e00940948fab00f6020c39788b51556195c0bf830f08ca0d8c43380a906e2265c4c08c851bdd02a645b88c111021e344cf895112c626044d48997042a19c43048e7a81071d1c04140a7916e22d4460880f139e2aac3c68393133e24f44a88981132e14f414981210666133404880d9158a08bc1c5408380120d8c1b385ab004a04a405a8fab021e219c4cf893d12a2258c4c089a9052619c42668609158901ee4b2802590ce020c0048367004a150c20d846506c60cf405a80ab0e5e22d445f8095155621dc47989511302265c1ba814f099a02440aa8c01058e179a012c00900f602a443387470156020c05a83670b561cbc45f87c311821e3443b88b71046203c27f82c506c60cf404a837111e625444b189a9132e055409180b705ca243c18680a7004902de25785b90bcd02a6041800906ce16ac1b1833d016a02ac280846710ce1cbc45a8aab02ce0254479895112c626044cb83750b6e38346f78d4307de2caa04ac8c10f1a23cc7cc8394810700241b2813b0bb601ec00483670b56043c1b1833d016a02ac3a3876d10ce1b7425f83a50a3a1cbc45b88b51182225c3c68083058a23cc4cf895112c626044d4837706ea1334304831101ae22cc14d83310d66115422989c481070e4c1ca827b028e1c7c38d86010952152c5a681430282195203dc00906c641041b3833d016a02ac03d80830a861cbc45a89cf012a366c479408380f600241b1904106ce16ac087833d016a265c03f820d11e501fe4b18671133d01ee004836306ce02d43b683a50a3a0512032c93d11e62544367898080131d1c03280b5001201dc29c84ab1686358c0bf84f9076a02a2004c065001201ec6b1807f0af6300c041851f09f20f3c16080bb0336029450b85151d5a101c09e8590810701fc601857b0ace0194004807b1ac602d4065857b0ace02d4055874b0e5e22d445f89cf10ee025404188f30c9624f203fc00900ca12c4032800900f6358c05a80ab10ce13ec16083b502fe01fc1d780a99352267c2998fc280f7168c29884f68013019420d80b5015601e40048543005201ec6b180a90ace15ec05b905d05e60a0c45f88c110ee1e343a58997133e23cc4a889a5121e05545428469073e0cda05bc0a90af6019403d8d6300f200242a18029016a02ac18f82f30e961d8c05b8283116a)))) (q (q (q (ReplayFast.packedGroup 6 0x25cc4a98b170ce2032e45b82a10002174c4b740c58812031450080cb02c21cc445b874f000e043c4a480011339043e440810f00023bfc47c88dd127e137470f410f800e23c44b0811f121903160038409018a26744748bdd06063f9462340c5818a2f7408788ed07c6237a087cbdd06062c5c62388b706b60d744408a3b14ae034416481ed01ff04343ca40c5800e269c47889610606017433880b101e622dc4a78a3b0b320ad2052c0070076102427f86450bb6248c48d891711b2245433883c30e5622dc45e8881147620e480a80ff14021bc447a80c50056386c1f4848b1086330c5aa882f13ee0ffc1cd80a481ff001c48d892317ba2cc4586403b816a25d44cf89250076043c29588f3015e243c07f893c821f24944ba852b133e26a467088f3127a1824087410d8e5e22dc3fb8a3b00ba389465a84e50b360432087c28b020100ee05a8975021e2494500844f0e5e22dc3fb8a571476044464a899f19c223cc1aa803a8223001c088899c821f113c0878924823725cc1aa8520821f013c0874117800e26745ee89ca8223001c4788efd204601741a8410f800e26bc4cf890f054626a2086c1010b0e0a3c1488d86821719e408d40f38c121cc445b88810fee230c0798c788203017431340ff87f60e9a07acf5916e626f2077c5310891036613981d71db103464cd895f059a3652065cf330509031646c88f51c0a2452061c1030b1502ee01c88b6816f131c61d407d8ef21e741bc89c30faa0b2c0da819280c319ac4a9404b80be0ab430e8390807f0c34464400d8c1e02ea004c6f11d89001e3a380b5007e219c00686d70012001c3a589751352265c025872b0e5e2d44331903704021114479404b8ad2131c4a888b7117a22d445f88c11476208c44887c310ee1e3427184e101ea01441da8bad134a183c454903b155a0a6c14c89fb20c2243c3368fb700962a142ab8d0100c2114c1c6404b921e03d42b482c5012216dc2dc807d0f4a1e0c479877b1092055417283bb009500fe433800d0dae0024003874b12ea26a44cb893d12a2131c2b48ac7052622dc4548a3b134a1444270400d816a267c0068551158e2d2405b400d800e25d40048997133e26a430488b7117a22fc460888114761fdc4118789112221dc3c68867098e15a44f2800d104a138427183bd007e40dc4928075011e0a2c2998665016f24f402789a4807f00fc4cb80f50ad2131c14f80c3196e2df42ab80b70bc5030e01f8963133e265c04885b9018a269433280c304020c2417888f302c624f2061c05112c6032c66a80c3121e051c0aa88f3063210ea062c99f01a214cc10080cb018903464b1804f024e24f447980ef02aa211c02540cb82a603fc0258399072a210c12c87a0818b258c06181550bae23ca061c6090bd2272435e8b230c59023e440808f0daa28ec30488c3196a20941488d8709ca0a947e140bd86961e8205dc8b7104a22f444888b50392132c50e8338816f114c25980610f662122047cb33017501d666490728013002405a405b8cca23a201dc05d1e961e8c41040098e8e001c4ba876d00b61b5c43384c70e9625444d4803b001214ec5568925067e01d44d2860f1152251c3d4828d116e243c3fa80510e621a445f58b19167e19ac0bf831312c6190c260847307a214fc00b80d1088d01d602d874b12a20024492833f155a14ec00389750eda1b5c43384c7007628c433c8bad02fe0ed458c8d6b0ffa1fdc02e8a45116e23cc27087311062159c48787670cee093c2af89628013001c4ba805b0dae219c263874b12a226a401d80c5130602dc4d28201121e198c347860f0e62251c4b188b7117a22d445f829b14761e2441c8891155600244c0808f11e6004403a837304fe3b74209817f047619041b783b50c8e109a047c529017901d6263801106e6023c01584e11be611ac03a408f877e0edc03ac0d50f290026114860f098e0fcc0048fe918d6170c650405b933e03644d286651352182400389750076176c3a5810b10ce131c02d902b04020c2418388f3115e070c4c0896300ea0fcc41a8859111a023c6b98bd904c2286404fc12d08f5016e00389751352267c06c89a50e96042c43384c712a21994304803b0eda22dc45e88b5117e220451d8823104a224406b829b00ea130406580c3121e0e8c7db81011302149405e8649022223cc1e485cd00b6159c04f41018746199459984c70c12043431784e509c20404304818b15f60fdc3cf410d877a361c3bd8c830aea170468140c3898200ec3b6869d14c213a438a826b0b4e030c37e40cb8c121adc3b280cb0c5a08fc0bf9035121d01d651d8881000e25d443384c7133e2694332803b0eda258c5a78b0d071e138435b830d0ace1d9c03a83668217254433286090a762ab4492902b116e22043fb8825118603ce59986d519962cd206dc2911b0e404c31740d99352267c304800712ea00ec2ed804f0a6608044878731116e22f445a888114761fdc41c8b330e96254411f886f124a219c263808d01ae0a6c06580d912c62d3c1c784e1061e15d447987791c3903663b684c10d061c7c1e5855d06ce2cb43b3805103f5032e35b89cd0c5603dc6c34081831a131c3048731011a22dc1478291110228ec36a862f0102361a05bc9830dae02da064c3071df502f64ea830f04c902ee36a87948103131c2ba905a80eb) (ReplayFast.packedGroup 6 0x44400089a5014a24941aa813512c619ac3968eef116e159c2b987f712ea147400380cb89ee01440654135814a249406081110002068c51e412f8d2219ac7778c470ace1adc68284f709e62fac03783df0aa504ae0958011036e096c327412794760dfc6e841238b4a27fa003c51d09e60f7c6828bb503ee17340038a9f08ba1b2437986b504464062060c2b5014a02d449280c112a1047e336866b11f5047602382b710b9046e17c883f1981044608880b4822f15b40a68c228223249405280c1132e25443308b14821f1adc61182b4821b0d3424d877882030cec65e8bb48003000405a4007800e073207fc0070aa903b600380ec80c7001c03140ef800e164a070c0070b29036e003870481a7001c36540cb800e0b5a05dc0070a0d02a600386e481471b1423840018002267a041c825143e11b405440138d8616045df4001800e029400986650e5a22dc52b8925000228141e04013814a2924009891d06aa295c0008b3912961d3c4d040818d8a1d6411c862c80eb0d64051404f852e0a546bb403b8f2a2bec3f182168027001c00989af009e02bc01d40678486130a02bc51d00ad017e26985fd020a112c12184a117b613ca027c013124a013c0258de6809f001c49282b509e9004e4cf800700be249400989af015e013c5ee89a9127a182414580670782233453787cd0e5a133433889810082258a033c007135e1c744cb40578d0a2b8c3788bcf1c7a2f0466c8b971e2a1452020c6850a62130422081f300ae010202fc99f000e249400989af121e14cc6ad8007135e243c69b88b714ae35544408daf14b21e643fb818d06aa0ac45818e33055215b431780a9132e0ee4298896280bb1a0c26080ee80af289478a8f908097090c5ee403b97ba311c15a81d88073130434186aa8047040c316846f0472345a009c0b5206e001c009891712e625ac01d8953126e22dc00089410e9e0172009d037000e004c011899d1f8a2c5448d4023802600ec492872f116e295c01c804b1b96008a01cc0070e5e22f441c88b70fee28ec44089610b5226543388075118610ac2d68c7100721c8c30584b700bd012e39788b714761fdc52b8d5500ae1c8c025403ba06e001c01d8973002625a448b805d05a615b4121403b800e004c492803b133a3f1458a403b80261cbc45b87f714ae28ec4928067014a355401d804b00ae19946e5899080cf001c009872f116e1fdc52b8a3b124a02944e58d5517ba367c033804b1b52158c58140678e4614f402bc0ff0e5d00ee003872f116e295c64a8d5514761c8c392828f052200ec6c3866508461382025c7210c1a182c070804a8027004c05a403b910228ec52b88c3104a355464a80da8027004c4b5803b12da245c00389730cca176c065872a8027001c4928013133a0bf439788b714ae00040408116803f15cc15a40138bb600ec492808321be007c009872b0c0e015c86f88b7117a20e405d8a57192a28ec44088c31aa614ac16c83030856019c46f401392ba0f0c3958013116e1c84306860b110228ec52b85ad202a355402f401f800e437c2ed89610b52268c30380138e562b2c45b88bd031a061c0c78881147600e441c8725085632d400f87911086403c6ec810319d6004a02bd0df01a6015c30390df0e56277445b88bd110228ec41c80bb1aa61314215895480af25ec4ae84c507861cac4ee84e70b5a22dc2c2805714ae00e46cb83da81a7001c74c89610b52268c3038039116e140a041c03b01e600ec49280d30202029417e89a50c0e1cb445b888114ae00044618bb11aaa32544a88795196a20941458291127a361c0418d5f0c5d040649280d305fa14fc260803b014a04043318f59002e22c42688449088e318c20083e515c21cbc24185fd11821c641aa81470f1a2462080c9a50c0e40ac07fc8b7118602ea069c9250076034a079c6651349034e00389af134a23cc33283030e5622dc52b8d551476277446180bb0e421c8c30380e10c3e03fc47540bb8e5622dc52b8d55110227745d88795196a2b141488d87205e39e2058c0c30e5500ee05a8007007625cc48b82fd00ba1cbc45b80010ba502063a789488077029401d80811472090a052c007135d00ee0038923010200ec05980a5116e00f412140818076249417e80b101760202061c03d116d02060038529134e267486c80810d0a28340938a11127625843ae82eb0a450206003899d0a6e243407980810a1902c6058892501772f746f340b1800e249401d897f134e436474c800705ba001c4ce85db0186034c2d489610ce202ec05840d3800e43a449d80d18626034a061c007133a14dc4868efd0e6202045ab808d116e1aec35e828f110228ec3fb89b50c5e162c26f810316d9029648d872b0e5e37ac33882e311ea2454069852a811f19c44a9403b816a00ec4ba405d800e046a01dc007124a029401d899d11d2425c6dc403b8076023c49280a50a56030c479805d0a561cbc45b8a3b1ba2090a061c0071b3e23c44b0805d016222dc51d85990485023e4cf8925014a00ec29580c317ba1cbc62388b706b60d744408a3b14ae07b473985850ac21e5444d810d01a2237c338808e8187001c2ed893b134e4364478828b00ba040426385611136258433880b1116e220451d87f716661b5466980c31da503162b0889a814b001c01d85db08120294062896b11c2)) (q (ReplayFast.packedGroup 6 0x9fc11d81ee80cf15cc589402d800200840338087134a25444ba802d127a41041498f43121e21b44d4809714fe2d444b1869711e5025e3078293068a22dc45a8e7d14ae203c45489cf1d060ccc2648c6703d205c4560402d868a25d44d285db058a090c4d4860f012e33844c0872f1b5222dc45e88b5188e0a6452b88911556177c0f487d70f5603541fb867516d204b42e2802d092a287c328866d037d025e4d48345015a23cc5a88c47116e22f446086b714ae22443c685df0fbe07a404b8963013219ac11480bc81330ddc73b40978ace02b42b0868f0a4a130428985fd080e0414240863a812b0944000408780ce254406d812480e32aa400040678002008403385db0602134c80380710e5e22f445a8789107222444e789a512c623cc4c080650cd60fcc122890f00221424214812b091e12344324067800200844d28951132e019c49e9041052612b47a188f304de243a033c00112a20d144cb8245121e19b40648165117a22d42c1889100ce26040a7824313523edc08689c307f216f4374886480cf00044a8866d019223043c688bf0f8622f44488997058a0d1427f82530486019c47980951352258c1bb822905c901ee08f895d0cee241a038c51d0ac201ec2698d0509ee144c167841680cf00041ee8d4101f2025c11e856701990086052899f134a199439688b71102181c52b808112a20d1459c88cb02ca11bc45a8aab117a22440108981048601242668a190af2228c41280d708da1e5402cc29b0ee500ae000853100b10086052802100562524043896a805700ac2ed8021134a25d44a8866500ce01c40b24087868a2c4c62380718ae6012a033c6070cca1cb445b888117622efc2b986650e5a22dc440860714ae020445a8bbf0eb23d541a78209077a1e5413180d480570294010872f116e295c0158e390cca254406d8164805726447d78ffe8043029404c8f590e5a22d44e78235000202647ac872d116e220452b88bf00ce147454785db0c92021c03d89a512a2267c48788f30c0e11340b28e831196159c2bc85770d6e1bcc27b84f30f3200841da88491a36060c63d88250536062c1cd800f00e212d4015896300160f6453a821f08ba1ad203dc51d09a613dc03d84f281330264052409d800206840cb8f2f01f50266044807d013a254404c872d116e22d4460888114ae203c4e7878d134a24f44cf82930c0e24a4040904117e605240dd83450fbe39d4037409d8002019c28e895101322a3c324830d013a198c86f800b098229d40d08279006e37840e0800e813b01f40ed872d116e22d44408a57101e26944cf860701020d143ef85670af215dc27983b50c5e064414c80d702d62b3a04cc00100ce147454784d30ac2401c04c90df098217f456a815e8133147426984f3076a1cb445b888104862cda03dc5610c9201ec7f1844b04862f6c22c83b0812f15fc696406780ce0292043c00101b2195a033c951068a019c043808981e6267a043ceef010715b44cb4067868a019a03ec29f000101be2bb85790f2a320c3f1825c80d7308c3ab857312d1000605a892505fa0002029c68f0a3e03e41ee8d41022a112425e80e0808f2a6c61f80288067004408b402f8b6e037a000c0010182029405a8a3d124900767c88f768003020c000802f018204440bb803300d6046c191801d00a603dc0234053924a029405a898112c624f448788f313521cbc58a835501120a2c7bd88b70aee32e40f580531a0d011e0bb867915360374085401d82ee0074023406b80660004017882701060304088861b0aa603dc2d2811d014a02d44928981127a23cc057872f162a0d542668089051626a445b88b50aee311c50e812103d6273c55586c11c4e01f2023c04702b6021a023c8270cf23e4429a8e6502ba2a6c4ff8029219a092412f84a710b900ce0008083005e19e4088804700d601bc1c2803306560f1416d8ca907ae1b8a019c03302ee209c33c85531516072c13385a502b20b840a08e1680df000401781110106011c03583f10cf21d3c4138f91006e196c7d28c9309720744207825f195236d401482df01d201bc35b8ead05aa0cec19e80a5188e02d2035c001005e03040358a0101dd01ae08d80ee808f19e40bb8535008e037463982fb012e16cc035815b1f35021e01881770cf2007404389670de9021e29a867913fe021c0a08544810702d40008111005e030404189250e5e22dc052812712e9020e33c8abf104e05dc28e8ae3010600c42e786490a5a145400d8325027e04cc78a81990236021c0ea819d1e5e04dc01480ef02260402043c67918e6048c79040838cf214745718abf1f2200dc84d90a71c7e046c0778083010e2a6c36d806f026d021e33c8db3214238fc32d89f918e61c640d4824f0bee0402041c679157e00dc8508f91008e11d404c402f816a03040008087026a0294492861b134a26044b18355099a19ac1f98ba31dde311c45b88bd116a23042bb857914ae1fdc4488aab0f1a286458585c3013a1e944e1802f0f421de445181e90742020a04ec355069609841d08e34810f030408880010272173c4d280a5124a0d5404389630cd61cb477788b70ace15cc3fb89750a3a07dc0654087814a130434781a312ea15cc2638eef1fbe19b4479890f0a4a173c0ad809d002e17f407f8086819b1adc5df4087810e3a7c06641398182) (ReplayFast.packedGroup 6 0x1cbc45b88b5101e273c02c904112a226a44ba893d069a0d1435f829316960cd40218a570bbd010e3c0804280b319e401a848718e62eb42d9856b0196112c01483d501d9015e05d849904d1012e025803700420024077404b8002008401b80310cf200d40048827005201e42be84fb07ae1cbc45b8a570096067c7448c73067a0e22025c0eb1d5a2f4422590a30df2050485b404992a619dc47e4041921e19dc4b140098cf200d417c8225001100de070803704861a8c01880bd02c21cb445b88bd116a295c4078aab12a2267c4b1898102ca0d1474184cd0d8a035c020860b07720fac6a1854d075501062bc85770f2a01640374037848600c401b80bd02c201041b48974808324fc4a08a37129100de01082430d4600c401b90410082058439688b7116a230452b880f139e1e344a8899f121e24f474183450d8a01241498c670fca0ccc6ee81b10431010600086f10d0a015c55f8d2317821da405d847f001e07e40f882be806f090c01880211402058439688b714ae00dc4a88ee1132d00de00086f10a3a165c5478649187208b420882af044605440f1403180961304010809b018a00c435b806500320ca43978c47116e0cf4020803700021a0c54d844300d9010601886b700821cbc45b8a570eae2904121406580621adc02080650e5e22dc52b8a410ead0196000804b0982026c02080c5004200c429f80650d6e038454d84d902ba01cc2ad8c47067a046474480ea80cb1adc364806514820302032c001187201cc0ae86c90d6e0e1c010859f0ab615ac2b286050e22073c5318d7a80630084062804b007203bc018403794ae2f7474180a68063008403280210096031401c86830062038401ace7f000100c6000804b0a7e00842eb80c500720104260868301c222645d68c7309b200a41da819f006e02dc01885670e5e22dc51d8a5709c23fca018c00102ba01a42fe803105121c647c88f1101c6033c1598118806300d4018854a806f167c2b585651f222de401b40e197ba03765eb8c468073130434186f1087e2f3c01c90a103110316020804b00421a0c06e86b7017a02a439788b714ae03143ab40a98002130429f86970632005c8688449090602a206ec0010082012c01090f5017a2f7406a872f116e295c5fb80c5818a15cc87040c58042019639788b5139e026c02580c500c9035600084c10d0614fc18c801711623ecc17f840501aa01a418240bd815e008202fc0011e5e04a401440418042012c04d8041017a03bc02f40c989821a0c0bb80c90e323e4407080dd0ace030206ec0010056066c06e8b4281c300040ad85311e5e04a42fe8029027a089c06ec33d0eb223344cf8a6f0aa103260008077165a3dca02fc00109821a0c29884d3151e00ac80384f30016066c194805f07b2146c728856b0496283a05ec00109821a0c05e843f0276092c124851a817b00042988a8f187101060008021009605dc04d80a1008202f406480dd11e5037e3418bc1005503765ee9041127a267c4a8898113520a4c30484cd062e2eda06acf911ede00da064c00109821a0c29880a109a6017c547802b0ad6027400581c51f2205f4143824708e902f600084c10d0614c422086f1178200ac0078f2f165a3d2421f409b8002012c26080210d06102405f80bd0136006439788b71476295c064804d1cfe2264221801d146600a422f80cb016e29043ab86b7175a0ed427089748197121c2b580e681930084025872f116e295c06480bd017e130434186f1179e3c141218a410eae1adc21f80390311026e0008021017e012c26086830a7e0c3c00e83c50062056c4f7809b17fa033c2fe80690ace101426c8bcf17ba03062998bbe817b02fc29880bd0182006417f80ef0195034629884c10d0600ac0e890a7144610942fe81311819033629884c11c82355c30281590a95032e29884c10d06134c02f802b0ad6429a05fc0bf0001030600084c10d0614c42208d23003a0744015800f10f23cbc61c8b2d087d02f600081770d06034405e40a78002253447c89490ce627aa025c0210d06030402580a70e5e22dc51d8a5702de1adc06a872f116e295c0b786b712a223043c690410176008440386f10e2e09ec62f40a781820084341840b0cbe06bc49e872f116a273c5f98950809700840bb872f116e295c4a888cb0182032c0108177015e1cbc4a888b714ae41044cb899f0a66004c7418345014e012a065c2f30041030605d80210182032c39788b71476295c0b786b7019a201c06acbad076a3f22066c6830de228045e78f050e2e1c5414484bd04822b92065c0c101760084341840b1b3e1cbc45b8a57100e05bc4db86b710221562060c0bb004205dc39788b714ae0304064cbdd1855030600086830de228046918bcf1e0a0744202824d001e10d421684f8817b01dc18783c5114102b654680008133401c0004097834a1a441f68ece810f091400040679f620002017c8ed005e238a019c2291f6e00ca016c00100ee195c535824f1ee500860528001005a00844d28951068a019c49e904105263d0c487886d1352183c1a9897504de23cc1778a97132e26040d1851d025e258a033c345010e019c4ba408780020d1430d8245121e19b40648165116e22f4460856d0aee15e452b878911221e344cb8e830126068c4798963002202640438e350ef20d2c11489c2810f))) (q (q (ReplayFast.packedGroup 6 0xc00dc053134a23cc48789a9132e258c03a8032800f192404d8007153600842d0803d00f239640594015807e13ea001c0a50176007c05d8bdd002600547fa872d177e22dc4408a570eb2040c02c85770006006c1ab890f133e23cc4b1898113522cdc2668e75077202340c1818b0c6a0d1a00dc01b01762f7400980151fea2efc39688b71102159c28e802309e5000e00d80bb002600547fa872d116e220400c800300ba008e1da8b36803702ec5ee8013002a3fd45df808300b1005605d8bdd0006004c0ed868500b20054011801b00761cac45b88b5187a220452b8897139e2aac0f680ad0af215dc2678357133e23cc49e8981008614141c5403b8d0a1474571809b015202740e28bc115e606541038b971e5e1c1c38485fa8047004c00480bf099e3fbc5df88b70ace295c0158759005a071419e8065043a01a40054015802a0162001c0bb17ba008c009805900063fd452081fc8007016405d8b7317ba008c0098009065a135c7fa899f0e6207f46238b59116e22f42bb8579067a0d5c0bf8881112e22443cc80650c5620ac028890f134a23cc4d481831f6e31ec01d80f5000601147bd83c6804702ec011801f80121cac45b8a5703da007c4ba40438af215dc3168081011e05b40b587a9099a153c358897c8047030c05e81db0176010c5b984d70026133c7f78bbf116e22d44408a570eb2040c4cf846f010218b4047816d0f5201f42ed8023099a260203ec0131fde22dc4408a57099e2efc5b989970b02267c5df87590206135c009808100fa18b40608799011e1404415800508360f1a021c0bb017a005c5b98043133d030e05e801301762dcc02c899f0186133c5df80c10ada14744cb40c3802e010a060cbbf0e5a159c45b84bb09e502f65ee80bb8e9e002205bce7d0f2d00fe2bf857d00f200f40144001807e000203ec07d0a2d02ce11e80008163296c00040ab89aa0002054c2af0001029e249800081473a2400040a1820e0002036c06d0001027e3698000801f003c000409b951e000204cca670001025e87a80008127125c000408f80fa0642045c7ad000102167ed800080f317b400040779caa0002039ce57000101be03e829c80d301e4000406585820002031c2bd0001017e1af800080af0d84000403d834e000201cc19b000100de0cf800080630694000402d832e000200bc30d0001004e05280010012004c01680b3002e0104487820112c61cb401b8059016225d40498039127a26040458031134900de0048013005a005c02082010e5a22dc52b8997006e19e401a810f00ad00de000801712c6004c016804104021cb445b890f0166269401b893d0116260402c803d00c625d201bc001134a005c4b189970012004c016804104021cb445a8aab0b1e1b6402f8253015600da02fc001061e08044ba80db149e0cf415e82bb00a203640ab4031800200c433c8e7f00ee209c72a84768063000433c830f0b1e394c36c80310b6500e6000852900ee3e9c20c83df01f900de000858f14d615fc23e402d812e000200bc00100261a5c0048017136614bc05982b512ea030c3974025920619b44c84017800222642c74013814a005c0598009004a0584009897501620ad2009c001002e00940b0802d13661cb445b8a57002600240329006805b00940098059005a267c4b18975098e15cc2734025802e02cc02c80250a6600da012c001002e0094009853f00ee017c0008077002e00944d9801301323cbc7a4803917ba032202fc9b300120a0c45b8a5700ca13da012c0590026005c0598009004a3d6401b80010cae29ac127836100bd012e47e867312d5009602580008027016400b801302c20056004872b116e295c041837c8027005c05980090836267c299890f0aa208044cb88b7117a22fc00988811476295c411878910ee005415a80690ada26040488761010a133401285570912272200ac9970026036c4ba80d30ec23bbc74b80a30f2a1e4c42280150c52060c65a8bbc80d3000403b8d3900cb159c1be404b8d060074018c38513dd005e052800100b202cc01880a1002e267c4b189750ce202c200bc0010062028402c80b3002e00de0588974802f000434e84c10a7e005c22483b5006e070c050804b0ae6163451d88b709d500c60008059063202cc018899f132e258c2b68671149e02c419e8d7f12e900c60008059016608cc01889751406030c1b640318002016411980b3006225d404480b080b7023c4b5403180020c640184059856a0022025c96d0cca25aa021c001187a3a8c5ac40218a3a2b6a004c0090042280a01bc0010d0a3cf406a8c3901510086010800905c62cbc10040318d0a116a010c00914060024100800903ba000401b803103b6008400482e30166070c03390df134a1cac45a8aab117a224441c85db1302267c4b18ce112ea0fcc48486071616287c130809e806f00040048021115e0772018c0010012008405081dc8043002410080a500120b8c01b800100420024122803121be08cc184805b11d500c6000872b116e295c01889971f1229aa010c00905c6008401bc03700ce022201bc72b116e295c4a880db0fbd00c60ee800880430004004824503ba00041198a6b21be0cf439588b714ae090c5ee8758801302940108037001203bc06e8001006e00c402580210cf20f8400480350d6e43d45d6836b00ae) (ReplayFast.packedGroup 5 0x5c00dc3090405005e001801311d219c446f4015801a001400980bf099e02ec101400d80b2000c03f856d0ace00140018663002600241798007132e14c4260802b01be110401681c50dee118c10e80cd0dfe060400f8028800f02bc002c0a5000a00340014005800e00140098059002a005c26385730036133c86483a9116e014452b86b90155006e0018663012a001200bc00300c225b200ac059000a00c4009800901420054267806500a2005c6de800712e9005e02c80071481005600186630012017c02b8046801b079c4d24007800e00140018663002600240118ff500f622941ee81a3004a1cbc00680150ada0244542802e801b01a454d8098800f001400186630026002404f805700d202ac04a8d1900f500160448003814a001400182e30026019c7fa4005800e01643968003000a22dc51d89750ae62efc2c686b70a21001e001800502ee004c00486790046209c003803500ee00a403480a300ca05fc479890f12c628540d78ec50cbe3e4460380e51809001e00980090cf2008c4138035065201dc014806900c5000600086790de2013468a84370cb1001639688c10f1a22fc3e180030026001c26b80050176006c4d288f313522604670893d002e003200dc0bb000e004c002872d116e23043c688b5155622f44488a570006269447989a913023a5c50580210036382c02c40219f6e0d2c487833d01610016003872d11821e3445f87c3117a224445b889714ae000c00980bb134a23cc4d4860f1d2e001449e81bd0996005c00d86e9145e306c24883f5062a1ab200dc7a1138607a45df8c470b0a142a00bc01302960dec242801b07290016003872d116e295c05d801311e63a5c4d489a50c1e13fc45e8891104628ec004832d058a0ad42b984c71ba22efc04588a900aa07a4877801700de20bc487800502da184c0b98a1501e1006e19e8051015500466ea833d0e7202aa003c975000e02ec39688b51556273c45e88910006004c0048023002226044d288f3121e26a449e8fb70372042463580c7009d004616280090006008c00380bb0e5a22f444888390f12004c4d288f3121e26a44c08a0b0022265c0d1896307e6142409540118e5a22f44488a0b1f6e23043c68009065a055424d8237003600441f980b90a121e5a00dc01b0b7e0e0405b401b917e21dc5378bc916b9001e05d872d117e21dc3e188bd112222dc52b80030026002400389750046016400c8329004e006c28e809b0041009e013803d00e5008e018869100e2082c54d801f80d201e2003c0bb12ea000c0098009010e0ad400f81a30a3a001a00fc0130e5a22fc3e1801910ee22f444888b714ae)) (q (ReplayFast.packedGroup 3 0x22dc52b82b50006198c01a8899003a28cc03b8029070a03940d9803716a6029c0bc8c0d010a10b421786b7084a01aa006c0050016000c00381770081002e0038003002602ec005804b1fea080c2b980588017001c001816100260064002866300120054194800d0a62130402e844107b201dc039806300d2003c01c800a802b001c0098ff50176000c0b08019000a003429882ff040a0342006c059000e004c7fa80bb0006080c2b6898f0ce6240a003c009000e001404b86b700621b6403c8051004625d45758058800f0014001800d00b2001c00a80bf00b6005c2b9801a802b004c2678a410405003600680150176) (ReplayFast.packedGroup 2 0x16a029400280030026001c00082f700161cbc45b8a3b14ae004402c4003801a001c0248002800b000c331800b000a00d444c8029001201dc000800700260ca4049806c8003000c0038041000e004c0058005001a3fd400480010e5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h63 h64 h120 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,Z1773,Z2485⟩,⟨⟨Z474,Z3776,Z474,Z474⟩,(R (R Z1186 u8 8) u56 56),(R u70 Z1949 70),(R u120 Z2678 120)⟩,⟨⟨(R u6 Z651 6),Z4039,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2185,(R u120 Z2888 120)⟩,⟨⟨Z847,(R (R Z4131 u63 63) u127 127),Z847,Z847⟩,(R Z1560 u63 63),Z2343,Z3327⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3619,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1041,Z1806,Z2548⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,Z1274,(R u71 Z1997 71),Z2697⟩,⟨⟨(R u7 Z694 7),Z4060,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u96 96),Z2252,(R u57 Z2926 57)⟩,⟨⟨Z882,Z4153,Z882,Z882⟩,(R u1 Z1650 1),Z2366,Z3382⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3682,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1086 70),Z1846,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z557,Z3864,Z557,Z557⟩,(R (R Z1320 u89 89) u122 122),(R u120 Z2054 120),Z2762⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),Z2268,(R (R Z3101 u122 122) u123 123)⟩,⟨Z925,Z1705,Z2393,Z3436⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3724,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),(R Z1902 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4111,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1513,(R u125 Z2305 125),(R (R Z3184 u58 58) u64 64)⟩,⟨Z957,(R Z1741 u66 66),Z2450,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,Z1778,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1962 7),Z2682⟩,⟨⟨(R u70 Z667 70),Z4043,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1394 32),(R (R Z2195 u44 44) u59 59),(R u120 Z2895 120)⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,(R (R Z1583 u96 96) u127 127),Z2351,Z3335⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3632,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1054 u69 69),(R Z1824 u44 44),Z2560⟩,⟨⟨(R Z521 u67 67),Z3835,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2707⟩,⟨⟨(R u7 Z701 7),Z4065,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u96 96),Z2256,Z3052⟩,⟨⟨(R Z892 u66 66),(R (R Z4161 u63 63) u127 127),(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1659 1),Z2371,Z3388⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1851,(R Z2615 u59 59)⟩,⟨⟨Z572,Z3874,Z572,Z572⟩,Z1339,(R u57 Z2072 57),(R u120 Z2780 120)⟩,⟨⟨(R u32 Z742 32),Z4083,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1487,Z2275,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z931,(R Z1716 u2 2),Z2410,Z3445⟩⟩,⟨⟨⟨Z450,Z3746,Z450,Z450⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2651⟩,⟨⟨Z612,Z4025,Z612,Z612⟩,Z1378,(R (R Z2143 u44 44) u58 58),Z2818⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),Z2330,(R u120 Z3301 120)⟩,⟨Z973,Z1746,(R (R Z2461 u44 44) u64 64),Z3542⟩⟩⟩,⟨⟨⟨⟨Z161,Z3593,Z161,Z161⟩,Z1013,Z1786,(R u57 Z2502 57)⟩,⟨⟨(R Z496 u3 3),Z3789,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1226 57),(R u7 Z1971 7),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z4048,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,Z2214,(R u120 Z2900 120)⟩,⟨⟨(R Z866 u2 2),Z4141,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1601 32),Z2357,Z3351⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3651,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1828,(R Z2566 u58 58)⟩,⟨⟨(R Z526 u67 67),Z3841,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1295 u58 58),Z2022,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z714 71),Z4069,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,Z2260,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z900,(R u65 Z1679 65),Z2380,Z3417⟩⟩,⟨⟨⟨Z421,Z3712,Z421,Z421⟩,(R u70 Z1102 70),Z1863,(R Z2620 u59 59)⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,(R Z1347 u59 59),(R u57 Z2080 57),Z2784⟩,⟨⟨(R u32 Z751 32),(R (R Z4089 u63 63) u127 127),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),Z2283,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z939,Z1722,Z2419,Z3489⟩⟩,⟨⟨⟨Z457,Z3758,Z457,Z457⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2661⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1382 32),Z2161,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z4120,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2334,(R (R Z3313 u96 96) u127 127)⟩,⟨Z978,Z1752,Z2472,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3614,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),(R Z1798 u67 67),Z2511⟩,⟨⟨Z504,Z3806,Z504,Z504⟩,(R u57 Z1234 57),Z1979,(R u120 Z2690 120)⟩,⟨⟨Z682,Z4055,Z682,Z682⟩,Z1415,(R Z2221 u123 123),(R u120 Z2908 120)⟩,⟨⟨Z875,Z4147,Z875,Z875⟩,(R (R u32 Z1613 32) u64 64),Z2361,Z3375⟩⟩,⟨⟨⟨Z368,Z3656,Z368,Z368⟩,(R u6 Z1074 6),Z1836,Z2586⟩,⟨⟨(R Z551 u44 44),Z3860,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R u120 Z2045 120),Z2758⟩,⟨⟨(R u71 Z723 71),Z4074,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),Z2264,Z3097⟩,⟨Z907,Z1696,Z2384,Z3427⟩⟩,⟨⟨⟨Z433,Z3718,Z433,Z433⟩,(R u7 Z1118 7),Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z590,Z4016,Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),Z2122,(R u120 Z2791 120)⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,(R u32 Z1497 32),(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z949 u67 67),Z1730,(R Z2434 u127 127),Z3501⟩⟩,⟨⟨⟨Z466,Z3763,Z466,Z466⟩,Z1158,(R u70 Z1938 70),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z638 6),Z4034,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1386 32),(R (R Z2167 u105 105) u122 122),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1539 32),Z2339,Z3320⟩,⟨Z982,Z1763,Z2477,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,Z994,Z1774,Z2486⟩,⟨⟨Z478,Z3778,Z478,Z478⟩,(R u120 Z1193 120),(R u70 Z1950 70),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z653 6),Z4040,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R (R Z2191 u44 44) u59 59),(R u120 Z2891 120)⟩,⟨⟨Z849,Z4132,Z849,Z849⟩,Z1571,Z2345,Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1043,(R Z1820 u44 44),Z2551⟩,⟨⟨Z513,Z3824,Z513,Z513⟩,Z1275,(R u71 Z2000 71),Z2700⟩,⟨⟨(R u7 Z695 7),Z4061,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u96 96),Z2253,(R u57 Z2927 57)⟩,⟨⟨Z884,Z4156,Z884,Z884⟩,(R u1 Z1653 1),Z2367,Z3384⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),Z1848,(R Z2593 u122 122)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,(R Z1321 u122 122),(R Z2059 u72 72),Z2770⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1484 32),Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨Z926,Z1707,Z2395,Z3437⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3733,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),(R Z1904 u69 69),Z2647⟩,⟨⟨Z607,Z4022,Z607,Z607⟩,Z1375,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4112 u63 63) u127 127),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1514,(R u125 Z2318 125),(R u125 Z3187 125)⟩,⟨Z963,(R Z1742 u66 66),(R (R Z2456 u44 44) u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z1780,(R u57 Z2496 57)⟩,⟨⟨Z490,Z3784,Z490,Z490⟩,(R u57 Z1220 57),(R u7 Z1965 7),Z2683⟩,⟨⟨(R u70 Z668 70),Z4045,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,Z2201,(R u120 Z2896 120)⟩,⟨⟨Z858,Z4138,Z858,Z858⟩,(R (R Z1584 u96 96) u127 127),Z2353,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3635,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1056 u69 69),(R Z1825 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R Z522 u67 67),Z3837,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1292 u58 58),Z2011,Z2710⟩,⟨⟨(R u7 Z703 7),Z4066,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1427 u96 96),Z2257,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z894 u66 66),Z4165,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1661,Z2372,Z3390⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3707,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),Z1852,(R Z2616 u59 59)⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R Z1344 u59 59),(R u57 Z2074 57),(R u120 Z2781 120)⟩,⟨⟨(R u32 Z745 32),Z4084,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,Z2276,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z933,(R Z1718 u2 2),Z2412,Z3446⟩⟩,⟨⟨⟨Z451,Z3749,Z451,Z451⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2655⟩,⟨⟨Z613,Z4026,Z613,Z613⟩,Z1379,Z2154,Z2819⟩,⟨⟨(R u1 Z798 1),Z4116,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),Z2331,Z3302⟩,⟨Z975,Z1748,Z2466,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3596,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1019,Z1789,(R u57 Z2503 57)⟩,⟨⟨(R Z500 u3 3),Z3792,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1229 57),(R u7 Z1976 7),Z2687⟩,⟨⟨(R u70 Z676 70),Z4049,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R (R Z2217 u105 105) u123 123),(R u120 Z2901 120)⟩,⟨⟨(R Z868 u2 2),Z4142,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R u32 Z1609 32) u64 64),Z2358,Z3352⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3652,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),Z1829,(R Z2567 u58 58)⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,Z1306,(R (R Z2034 u8 8) u56 56),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z4070,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2261,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z902,(R (R Z1687 u105 105) u113 113),Z2381,Z3420⟩⟩,⟨⟨⟨Z424,Z3713,Z424,Z424⟩,(R u70 Z1103 70),Z1866,Z2626⟩,⟨⟨Z578,Z3879,Z578,Z578⟩,Z1353,(R u57 Z2081 57),Z2785⟩,⟨⟨(R u32 Z755 32),Z4102,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2289,(R (R u125 Z3155 125) u127 127)⟩,⟨Z942,Z1724,Z2421,Z3491⟩⟩,⟨⟨⟨Z459,Z3759,Z459,Z459⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2662⟩,⟨⟨(R Z630 u69 69),(R (R Z4031 u63 63) u127 127),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1383,(R (R Z2164 u105 105) u122 122),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z806 1),Z4121,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),Z2335,Z3317⟩,⟨Z979,Z1754,Z2473,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3615,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1031,Z1799,Z2541⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R u120 Z2691 120)⟩,⟨⟨Z686,Z4056,Z686,Z686⟩,Z1416,(R (R Z2222 u105 105) u123 123),(R u120 Z2909 120)⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,Z1640,Z2362,Z3376⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),Z1837,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3861,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1317 u89 89) u122 122),Z2048,Z2759⟩,⟨⟨(R u71 Z726 71),Z4075,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1475 u89 89),Z2265,Z3098⟩,⟨Z913,Z1698,Z2386,Z3432⟩⟩,⟨⟨⟨Z434,Z3719,Z434,Z434⟩,(R u7 Z1120 7),Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z596,Z4017,Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),Z2124,(R u120 Z2792 120)⟩,⟨⟨Z772,Z4106,Z772,Z772⟩,Z1499,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z951,Z1731,Z2435,Z3509⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3764,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1163,(R u70 Z1940 70),Z2675⟩,⟨⟨(R u6 Z647 6),Z4036,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1387 32),(R (R Z2168 u105 105) u122 122),Z2845⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1540 32),Z2340,Z3321⟩,⟨Z984,(R Z1768 u3 3),Z2482,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,Z1775,Z2487⟩,⟨⟨Z480,Z3780,Z480,Z480⟩,(R u120 Z1196 120),(R u70 Z1951 70),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z661 70),Z4041,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1392 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2893 120)⟩,⟨⟨Z850,Z4133,Z850,Z850⟩,Z1572,Z2346,Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3627,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),(R Z1821 u44 44),Z2553⟩,⟨⟨Z516,Z3830,Z516,Z516⟩,Z1277,(R u71 Z2002 71),Z2703⟩,⟨⟨(R u7 Z697 7),(R (R Z4062 u63 63) u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u96 96),Z2254,(R u57 Z2928 57)⟩,⟨⟨Z886,(R (R Z4157 u63 63) u127 127),Z886,Z886⟩,(R u1 Z1655 1),Z2368,Z3385⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1091 70),Z1849,Z2594⟩,⟨⟨Z569,Z3868,Z569,Z569⟩,Z1322,(R u57 Z2067 57),Z2771⟩,⟨⟨Z735,Z4081,Z735,Z735⟩,(R u32 Z1485 32),Z2271,(R Z3104 u122 122)⟩,⟨Z928,Z1710,(R Z2406 u63 63),Z3439⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3735,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1132,Z1905,Z2649⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,(R u32 Z1376 32),(R (R Z2141 u44 44) u58 58),Z2804⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4113,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1525,(R Z2324 u105 105),(R u125 Z3193 125)⟩,⟨Z964,(R Z1744 u66 66),(R (R Z2458 u44 44) u64 64),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1783,(R u57 Z2497 57)⟩,⟨⟨Z493,Z3786,Z493,Z493⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z4046,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2203,(R u120 Z2897 120)⟩,⟨⟨Z860,(R (R Z4139 u63 63) u127 127),Z860,Z860⟩,(R u32 Z1589 32),Z2354,Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3641,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,Z1826,(R Z2563 u58 58)⟩,⟨⟨(R Z524 u67 67),Z3839,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1293 u58 58),Z2013,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z4067,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2258,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z896 u66 66),(R (R Z4166 u63 63) u127 127),(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1670 65),Z2374,Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),Z1857,(R Z2618 u59 59)⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R Z1345 u59 59),(R u57 Z2076 57),(R u120 Z2782 120)⟩,⟨⟨Z746,Z4085,Z746,Z746⟩,Z1490,Z2278,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z935,Z1720,Z2413,Z3483⟩⟩,⟨⟨⟨Z453,Z3750,Z453,Z453⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2656⟩,⟨⟨Z618,Z4027,Z618,Z618⟩,(R u32 Z1380 32),Z2156,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u1 Z800 1),Z4117,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),Z2332,(R u120 Z3304 120)⟩,⟨Z976,Z1749,Z2467,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3610,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1022,(R Z1794 u67 67),(R u57 Z2505 57)⟩,⟨⟨Z501,Z3801,Z501,Z501⟩,(R u57 Z1231 57),(R u7 Z1977 7),Z2688⟩,⟨⟨(R u70 Z677 70),Z4051,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,(R (R Z2219 u105 105) u123 123),(R u120 Z2906 120)⟩,⟨⟨Z872,Z4145,Z872,Z872⟩,(R (R u32 Z1610 32) u64 64),Z2359,Z3372⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3653,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),Z1830,Z2579⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,Z1307,(R (R Z2035 u8 8) u56 56),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z720 71),Z4071,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2262,Z3095⟩,⟨Z903,Z1693,Z2382,Z3424⟩⟩,⟨⟨⟨Z425,Z3715,Z425,Z425⟩,Z1105,Z1869,Z2627⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,Z1354,(R u57 Z2083 57),Z2786⟩,⟨⟨(R u32 Z758 32),Z4103,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1494 32),Z2294,Z3158⟩,⟨(R Z945 u67 67),Z1725,(R Z2432 u127 127),Z3495⟩⟩,⟨⟨⟨Z460,Z3760,Z460,Z460⟩,(R u71 Z1155 71),Z1926,Z2663⟩,⟨⟨(R Z631 u69 69),Z4032,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1384,(R Z2165 u105 105),(R u120 Z2836 120)⟩,⟨⟨Z814,(R (R Z4122 u63 63) u127 127),Z814,Z814⟩,(R u32 Z1536 32),Z2336,Z3318⟩,⟨Z980,Z1758,Z2474,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3616,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1035,Z1800,Z2545⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,Z1237,(R u71 Z1993 71),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z688 7),Z4057,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,Z2250,(R u120 Z2910 120)⟩,⟨⟨Z878,Z4151,Z878,Z878⟩,(R u1 Z1644 1),Z2363,Z3378⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3660,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1838,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3862,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2049 120),Z2760⟩,⟨⟨(R u71 Z727 71),(R (R Z4076 u63 63) u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2266,(R (R Z3099 u122 122) u123 123)⟩,⟨Z916,Z1701,Z2387,Z3433⟩⟩,⟨⟨⟨Z437,Z3721,Z437,Z437⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R Z2643 u113 113)⟩,⟨⟨Z599,Z4018,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),Z2126,(R u120 Z2793 120)⟩,⟨⟨Z778,Z4107,Z778,Z778⟩,Z1500,(R Z2301 u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨Z952,Z1733,Z2437,Z3510⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3773,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1168 32),(R u70 Z1944 70),Z2676⟩,⟨⟨(R u6 Z648 6),Z4037,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1388 32),(R Z2169 u122 122),(R Z2858 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4127,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1545,Z2341,Z3323⟩,⟨Z985,(R Z1769 u3 3),Z2483,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3577,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1000,Z1777,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3782,Z481,Z481⟩,(R u120 Z1202 120),Z1952,Z2681⟩,⟨⟨(R u70 Z664 70),Z4042,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1393 32),(R (R Z2194 u44 44) u59 59),(R u120 Z2894 120)⟩,⟨⟨Z854,Z4134,Z854,Z854⟩,(R (R Z1582 u96 96) u127 127),Z2348,Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),(R Z1823 u44 44),Z2557⟩,⟨⟨Z519,Z3833,Z519,Z519⟩,Z1286,(R u71 Z2003 71),Z2706⟩,⟨⟨(R u7 Z700 7),Z4063,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1425,Z2255,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z889,Z4160,Z889,Z889⟩,(R u1 Z1656 1),Z2369,Z3386⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3691,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),Z1850,Z2613⟩,⟨⟨Z570,Z3873,Z570,Z570⟩,Z1336,(R u57 Z2070 57),(R Z2776 u56 56)⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1486,Z2274,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z929,(R Z1715 u2 2),Z2409,Z3441⟩⟩,⟨⟨⟨Z448,Z3737,Z448,Z448⟩,(R u71 Z1142 71),(R u6 Z1909 6),Z2650⟩,⟨⟨Z610,Z4024,Z610,Z610⟩,Z1377,(R Z2142 u58 58),Z2806⟩,⟨⟨Z792,Z4114,Z792,Z792⟩,Z1526,Z2329,(R Z3210 u122 122)⟩,⟨Z972,(R Z1745 u66 66),(R (R Z2460 u44 44) u64 64),Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3591,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1004,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R Z495 u3 3),Z3787,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z673 70),(R (R Z4047 u63 63) u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2205,(R u120 Z2899 120)⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,(R u32 Z1595 32),Z2356,Z3341⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3642,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1060 6),Z1827,(R Z2565 u58 58)⟩,⟨⟨(R Z525 u67 67),Z3840,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1294 u58 58),Z2016,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z4068,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z898,(R (R Z4167 u63 63) u127 127),Z898,Z898⟩,(R u65 Z1673 65),Z2379,Z3415⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3710,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1100 70),Z1860,(R Z2619 u59 59)⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,(R Z1346 u59 59),(R u57 Z2078 57),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z749 32),Z4088,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1491,Z2281,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z937,Z1721,Z2415,Z3488⟩⟩,⟨⟨⟨Z454,Z3756,Z454,Z454⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2657⟩,⟨⟨Z619,Z4029,Z619,Z619⟩,(R u32 Z1381 32),Z2158,(R (R Z2831 u56 56) u63 63)⟩,⟨⟨(R u1 Z802 1),Z4118,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2333,(R u120 Z3307 120)⟩,⟨Z977,Z1751,Z2469,Z3547⟩⟩⟩,⟨⟨⟨⟨Z187,Z3613,Z187,Z187⟩,(R Z1025 u5 5),(R Z1795 u67 67),(R u57 Z2506 57)⟩,⟨⟨Z503,Z3803,Z503,Z503⟩,(R u57 Z1232 57),(R u7 Z1978 7),Z2689⟩,⟨⟨(R u70 Z679 70),Z4052,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R (R Z2220 u105 105) u123 123),(R u120 Z2907 120)⟩,⟨⟨Z873,(R (R Z4146 u63 63) u127 127),Z873,Z873⟩,(R (R u32 Z1612 32) u64 64),Z2360,Z3373⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3654,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1073 6),Z1834,Z2583⟩,⟨⟨(R Z550 u44 44),Z3859,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1309,(R u120 Z2043 120),Z2753⟩,⟨⟨(R u71 Z721 71),Z4072,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),Z2263,Z3096⟩,⟨Z905,Z1695,Z2383,Z3425⟩⟩,⟨⟨⟨Z431,Z3716,Z431,Z431⟩,(R u7 Z1116 7),Z1879,Z2639⟩,⟨⟨Z580,Z4015,Z580,Z580⟩,Z1365,Z2117,(R u120 Z2790 120)⟩,⟨⟨Z766,Z4104,Z766,Z766⟩,(R u32 Z1496 32),(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z947 u67 67),Z1727,(R Z2433 u127 127),Z3498⟩⟩,⟨⟨⟨Z463,Z3762,Z463,Z463⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2667⟩,⟨⟨Z633,Z4033,Z633,Z633⟩,Z1385,(R (R Z2166 u105 105) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z821 65),Z4123,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2337,Z3319⟩,⟨Z981,Z1760,Z2475,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3617,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,Z1803,Z2547⟩,⟨⟨Z510,Z3821,Z510,Z510⟩,Z1269,(R u71 Z1994 71),Z2693⟩,⟨⟨(R u7 Z691 7),Z4058,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2251,(R u120 Z2911 120)⟩,⟨⟨Z880,(R (R Z4152 u63 63) u127 127),Z880,Z880⟩,(R u1 Z1649 1),Z2365,Z3380⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3677,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1079,Z1839,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,Z3863,Z556,Z556⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2051 120),Z2761⟩,⟨⟨(R u71 Z729 71),Z4078,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),Z2267,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z919 u3 3),Z1704,Z2389,Z3434⟩⟩,⟨⟨⟨Z440,Z3722,Z440,Z440⟩,(R u7 Z1127 7),(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4020,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),Z2135,(R u120 Z2794 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4108,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1512,(R Z2302 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨Z954,Z1736,Z2444,Z3512⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3775,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 Z1174 32),(R u70 Z1947 70),Z2677⟩,⟨⟨(R u6 Z650 6),Z4038,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2170,(R u120 Z2887 120)⟩,⟨⟨Z845,Z4130,Z845,Z845⟩,Z1546,Z2342,Z3325⟩,⟨Z988,(R Z1772 u3 3),Z2484,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
