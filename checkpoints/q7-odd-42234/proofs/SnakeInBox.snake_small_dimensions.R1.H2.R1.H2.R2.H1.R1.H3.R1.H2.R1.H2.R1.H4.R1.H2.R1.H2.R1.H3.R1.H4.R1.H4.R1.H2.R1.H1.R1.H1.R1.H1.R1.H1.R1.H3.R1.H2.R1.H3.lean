import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2375324 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8255135803) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 17046741118) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 68725718605901)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 100065759117336) (lf 3288719403) (lf 3288719403)) (lf 6644359235) (lf 59930162520101)) (node (node (lf 819738705199775878) (lf 3350935) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11363464596172608782356) (lf 131955623329876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 2040041)) (node (node (lf 4228112407) (lf 3473779) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 14698569923) (lf 140203773452463))) (node (node (node (lf 873787397950718084) (lf 1720444884832075870) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 1106006) (lf 11879637129) (lf 11879637129)) (lf 106115691372719) (lf 995415378645057692)) (node (node (lf 1812127763) (lf 3391763) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 11953868503918561476612) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 136354072559706) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 62129722662989)) (node (node (lf 53330676293661) (lf 3441021) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 120960574849172) (lf 141303419347177))) (node (node (node (lf 1253513) (lf 1153061708850118878) (lf 1253513) (lf 1253513)) (node (lf 1342097980676988962) (lf 17046757502) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588483047582) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 125356540198966) (lf 16174686381) (lf 16174686381)) (lf 12027736546106338197510) (lf 135805726941351)) (node (node (lf 981871590655615122) (lf 3391835) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558581) (lf 138553901154406) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 139104396091621)) (node (node (lf 3422871587) (lf 1187845) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 8120967253) (lf 1666398938913718322))) (node (node (node (lf 1679533) (lf 1157564759124410560) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 141300197728441) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (lf 127556637982856) (lf 15638257893)) (node (node (lf 14832345243) (lf 3408231) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 16174948557) (lf 13503521126143398363182)) (node (node (lf 10773132750418740527108) (lf 1089622) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139101174472885) (lf 121510733439179) (lf 206716307046456)))) (node (node (node (node (lf 286739) (lf 1711436586065690684) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 10201653272) (lf 12282290339) (lf 12282290339)) (lf 34638576148527) (lf 68725987057693)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 10201251864) (lf 3154468903) (lf 3154468903)) (lf 13624713411) (lf 13134568226422340206660)) (node (node (lf 18143619768341) (lf 3522881) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996995733) (lf 14630469718) (lf 103915996995733) (lf 103915996995733)) (lf 6241787981) (lf 15906463915)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 51132995624981) (lf 62129722499121))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 11879620745) (lf 1106016) (lf 11879620745) (lf 11879620745)) (lf 140200686117023) (lf 1135028616360984732)) (node (node (lf 82814444134824463330082835) (lf 3162391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 61029942616103)) (node (node (lf 10404368998033204142098) (lf 3391821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091763) (lf 15435874400) (lf 105015777091763) (lf 105015777091763)) (lf 1695823) (lf 68726792429645)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 5839052823) (lf 9445818464107210014928))) (node (node (node (lf 368645) (lf 1148553160883421374) (lf 368645) (lf 368645)) (node (lf 11611234467) (lf 12080783412) (lf 11611234467) (lf 11611234467)) (lf 35738356228129) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 9076870068535266394278)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 139654083887216) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 139104396091565)) (node (node (lf 11208532131) (lf 10201636888) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 1794139) (lf 1859795))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 141300197630113) (lf 6913024035)) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 12885688384) (lf 12282388627) (lf 12282388627)) (lf 50032947060803) (lf 16712016103)) (node (node (lf 12684861589) (lf 3539303) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 6107603027) (lf 16175194287)) (node (node (lf 15369281699) (lf 1089632) (lf 15369281699) (lf 15369281699)) (lf 139100905971869) (lf 120410684874907) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 12214919222) (lf 15503646887) (lf 15503646887)) (lf 69823216705567) (lf 121510733455565)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 126454038577176) (lf 7449468967) (lf 7449468967)) (lf 14161600707) (lf 13134568226422339960868)) (node (node (lf 101715094446217) (lf 3178821) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 16107044950) (lf 846777897163571348) (lf 846777897163571348)) (lf 100344827939109294114947140) (lf 15235375275)) (node (node (lf 12819095707) (lf 3473785) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 121510330785989) (lf 13577312604388730732592))) (node (node (node (lf 1613957) (lf 141304358953151) (lf 1613957) (lf 1613957)) (node (lf 15637881009) (lf 15436144742) (lf 15637881009) (lf 15637881009)) (lf 140200551866543) (lf 69825498701915)) (node (node (lf 14161191059) (lf 3162395) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 138550545711156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15369609413) (lf 13208364209916567371846)) (node (node (lf 102814874558611) (lf 3227987) (lf 102814874558611) (lf 102814874558611)) (node (lf 135801968320663) (lf 17046683744) (lf 135801968320663) (lf 135801968320663)) (lf 7449747535) (lf 16980517101)) (node (node (lf 864779649745617040) (lf 3473791) (lf 864779649745617040) (lf 864779649745617040)) (lf 33539064504365) (lf 52232641372183) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 141304358969585) (lf 1286289) (lf 1286289)) (node (lf 12550791339) (lf 12483436602) (lf 12550791339) (lf 12550791339)) (lf 11806208975238511067168) (lf 139652943790238)) (node (node (lf 99516071190675) (lf 3244331) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 12482953274) (lf 3557187603) (lf 3557187603)) (lf 13356277897) (lf 1908841)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 12013854883) (lf 12214902838) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 104575551798932480008470554) (lf 17114800375))) (node (node (node (lf 647215) (lf 3227907) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 15369789603)) (node (node (lf 47832447049751) (lf 3506487) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 13758980291) (lf 16175145189)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 5839151171) (lf 140203907735759)) (node (node (lf 12148121765) (lf 15436128358) (lf 12148121765) (lf 12148121765)) (lf 9298023808194401632412) (lf 990912328639266970) (lf 136905708339384)))) (node (node (node (node (lf 1597575) (lf 140754468831420) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 12886007872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405495) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 130307497435301)) (node (node (lf 828746454143238280) (lf 3342661) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1499191) (lf 14630518874) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 129757540335786)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 120960574963908) (lf 132507192107185))) (node (node (node (lf 1122439) (lf 140204310388959) (lf 1122439) (lf 1122439)) (node (lf 1044936279761125512) (lf 16644104312) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 7084410014100092207262) (lf 69825498701855)) (node (node (lf 12013756563) (lf 3440925) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076626847213796245654) (lf 138553766936676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449731143) (lf 15906676941)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 5839167513) (lf 1007667))) (node (node (node (lf 1417349) (lf 141304224751809) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 6510338081)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 15638077577) (lf 66528037642341)) (node (node (lf 85837127663781805736280084) (lf 3424613) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 12396644407632502292496) (lf 69826572574799)) (node (node (lf 8338730055520019054755) (lf 12885991488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 104576584825607806998102042) (lf 17114783927))) (node (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 1859779)) (node (node (lf 100615582834835) (lf 3440955) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286629) (lf 119860995244116) (lf 33538930286629) (lf 33538930286629)) (lf 14698537163) (lf 1908965)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 102157552558725185994768402) (lf 16040911023)) (node (node (lf 8412526040113556504708) (lf 16644087928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244527) (lf 53332555817037) (lf 8389615707))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 155655) (lf 155655)) (node (lf 10846928735012479320070) (lf 139271) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956087) (lf 68725718605853)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 6644392003) (lf 55531981545509)) (node (node (lf 819742003801809030) (lf 3375425) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11363446580124630417428) (lf 136353669906516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 16040960203)) (node (node (lf 6375596055) (lf 3506547) (lf 6375596055) (lf 6375596055)) (lf 34638576115739) (lf 14698569875) (lf 9372026984762097385646))) (node (node (node (lf 1089541) (lf 1720444884832075838) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 14630469639) (lf 15637815463) (lf 15637815463)) (lf 106115691372703) (lf 1135028616763703452)) (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 12080300084) (lf 16040452263) (lf 16040452263)) (lf 13758931139) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 138553095848026) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 53330676293657) (lf 3473789) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 5839151127) (lf 141303419347153))) (node (node (node (lf 237585) (lf 1153061708850118846) (lf 237585) (lf 237585)) (node (lf 1342104577880981547) (lf 10200743953) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (lf 13893165251) (lf 131407143297191)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 132507057823949)) (node (node (lf 6644097059) (lf 1089553) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 6510256153) (lf 2023651))) (node (node (node (lf 918828892453732484) (lf 1157564759124345024) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 786449) (lf 4094009381) (lf 4094009381)) (lf 106115557105825) (lf 6778806339)) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (lf 127557309087880) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 1080978823360118928) (lf 16175194343)) (node (node (lf 10773348923200854310916) (lf 14630469637) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139101174472877) (lf 121510733373595) (lf 141303956300009)))) (node (node (node (node (lf 548899) (lf 1711436586065559612) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 12080021511) (lf 15503515811) (lf 15503515811)) (lf 34638576148511) (lf 68725718556749)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 14161584323) (lf 13134568226422340206628)) (node (node (lf 3825410069) (lf 3547567) (lf 3825410069) (lf 3825410069)) (node (lf 99517816152213) (lf 786518) (lf 99517816152213) (lf 99517816152213)) (lf 6241755205) (lf 16040878283)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 94905178115550791936065562) (lf 6241820741) (lf 13577312605488510992464))) (node (node (node (lf 1122437) (lf 14093884496544365527102) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 15301640199) (lf 15637815461) (lf 15637815461)) (lf 105015911309487) (lf 1826911)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 126455917625396) (lf 62126769446959) (lf 62126769446959)) (lf 125907840311491) (lf 61029808365639)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 16107044960) (lf 101717107957927) (lf 101717107957927)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 106113677893785) (lf 3383707) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 52232641470535) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 141304359002361) (lf 368669) (lf 368669)) (node (lf 12550774955) (lf 12214255633) (lf 12550774955) (lf 12550774955)) (lf 11806208975238779568176) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3260711) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (lf 1035941177349128326) (lf 8781695141208057757862)) (node (node (lf 4093878299) (lf 3375457) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (lf 14966972615) (lf 139104127590605)) (node (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 51133398278171) (lf 1859763))) (node (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 15504023779)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (lf 1486230763086635074) (lf 16712016103)) (node (node (lf 14832345237) (lf 3309933) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 5704933443) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 15301640197) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 999920078253867210) (lf 140754200477928)))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 12482723847) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 139103053766869)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 15235342531) (lf 128108474425541)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 16643981398) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 130857723248842)) (node (node (lf 14966579355) (lf 3506553) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 121510330785941) (lf 132507192107241))) (node (node (node (lf 188423) (lf 141304358887647) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 16107044871) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200551866527) (lf 53332690034719)) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 139650057355316) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 15369674949) (lf 13208364209916567371814)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 126459138850916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5302214727) (lf 16175177933)) (node (node (lf 864779649611399312) (lf 3506559) (lf 864779649611399312) (lf 864779649611399312)) (lf 33539064504349) (lf 12617996332616565440534) (lf 9445818463007429755056))) (node (node (node (lf 1417361) (lf 141304358969537) (lf 1417361) (lf 1417361)) (node (lf 12550758563) (lf 12885426193) (lf 12550758563) (lf 12550758563)) (lf 11806208974138999439392) (lf 139652943691934)) (node (node (lf 117108257235091) (lf 3260715) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (lf 14027382921) (lf 62129454243941)) (node (node (lf 4093878293) (lf 3539297) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 1712209) (lf 69826572574823)) (node (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 104576584825608357357961242) (lf 16712130791))) (node (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 1892579)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 138551351017536) (lf 31339638579237) (lf 31339638579237)) (lf 14698520779) (lf 16175145189)) (node (node (lf 2214846491) (lf 3408241) (lf 2214846491) (lf 2214846491)) (lf 12953526425) (lf 5839151123) (lf 140203907735727)) (node (node (lf 15369347237) (lf 16107044869) (lf 15369347237) (lf 15369347237)) (lf 9298023808193998979228) (lf 999919527894007962) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 140754468700348) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 14227767303) (lf 11879637157) (lf 11879637157)) (lf 106115691405487) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (lf 55530505150531) (lf 1062977070778040516)) (node (node (lf 828750302635278472) (lf 3211591) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638441930775) (lf 125358956118106) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 130857051963562)) (node (node (lf 8191210140627843104918) (lf 3375485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 120960574963860) (lf 141303419363561))) (node (node (node (lf 1237127) (lf 140204310388927) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230536) (lf 16912449543) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 9371810785588751548590) (lf 52232909938767)) (node (node (lf 14161240211) (lf 3211553) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 12214517814) (lf 12953460911) (lf 12953460911)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 139653278580836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 15906676909)) (node (node (lf 3422855203) (lf 1089543) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 8120967255) (lf 811091))) (node (node (node (lf 1679493) (lf 141304224686273) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 704529) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 53332689952801)) (node (node (lf 99516339658901) (lf 3244337) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 127557309087940) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (lf 12953526455) (lf 12396716465226540220432) (lf 69826572574767)) (node (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 122610379350227) (lf 16577781943))) (node (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 1859747)) (node (node (lf 100615985504407) (lf 3522875) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286613) (lf 14227865684) (lf 33538930286613) (lf 33538930286613)) (lf 14698504387) (lf 16712081641)) (node (node (lf 2080595991) (lf 3359091) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433594008) (lf 14698586323) (lf 17114718415)) (node (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 68725987057755) (lf 8389615675))))) (node (node (node (node (node (lf 286727) (lf 68727732019261) (lf 286727) (lf 286727)) (node (lf 10847144907794593103878) (lf 1187975) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823350956079) (lf 68725987057749)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 97322144410151951708749891) (lf 59930430971941)) (node (node (lf 819742003734659206) (lf 3408193) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 16040960171)) (node (node (lf 6375858207) (lf 3539315) (lf 6375858207) (lf 6375858207)) (lf 94902964506261946789871642) (lf 1744981) (lf 1974385))) (node (node (node (lf 172037) (lf 1720444884831944766) (lf 172037) (lf 172037)) (node (lf 12416508041) (lf 14630838362) (lf 12416508041) (lf 12416508041)) (lf 140200686117047) (lf 1135028616763637916)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 14295802051) (lf 1892455)) (node (node (lf 50031738707987) (lf 3244363) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 139652607492186) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 68727060930637)) (node (node (lf 87046200935750735069642768) (lf 3506557) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 6376054855) (lf 141303419314353))) (node (node (node (lf 368657) (lf 1153061708849987774) (lf 368657) (lf 368657)) (node (lf 11745468587) (lf 10201735192) (lf 11745468587) (lf 11745468587)) (lf 1581121) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 131953610063926) (lf 16174817457) (lf 16174817457)) (lf 15503777987) (lf 135805189808295)) (node (node (lf 981886983952621714) (lf 3490139) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136309) (lf 136355548954736) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 132507057823917)) (node (node (lf 6644129827) (lf 1187973) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 8120868889) (lf 2023635))) (node (node (node (lf 253969) (lf 1157564758855909568) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 1187936) (lf 7315234853) (lf 7315234853)) (lf 141300197728433) (lf 6778806307)) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 12885606464) (lf 12550856883) (lf 12550856883)) (lf 127557309071496) (lf 16175145191)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 1728595) (lf 17114734831)) (node (node (lf 11611185315) (lf 14630821978) (lf 11611185315) (lf 11611185315)) (lf 139101174472861) (lf 122610245066907) (lf 141303956299961)))) (node (node (node (node (lf 9518817198302440767492) (lf 14020088513050138345532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12282355879) (lf 12080701492) (lf 12282355879) (lf 12282355879)) (lf 69823216705591) (lf 68725718556701)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 10201333784) (lf 7449468971) (lf 7449468971)) (lf 15235326147) (lf 13134550210374361710628)) (node (node (lf 88520954929301) (lf 3359043) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 15301640278) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 16040878251)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 6241820693) (lf 13577312605488510992432))) (node (node (node (lf 1220741) (lf 141304358953199) (lf 1220741) (lf 1220741)) (node (lf 12416491657) (lf 15301927012) (lf 12416491657) (lf 12416491657)) (lf 105015911309471) (lf 53332690034775)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (lf 125908377182403) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 16643981408) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 725166411895472272) (lf 3408255) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026805) (lf 52232641470487) (lf 8892402629997261095088))) (node (node (node (lf 630829) (lf 141304359002353) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 12215001142) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 139652943790286)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (lf 14027382981) (lf 9076843046387410583718)) (node (node (lf 6241361947) (lf 3408225) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542169) (lf 139654620758136) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 139104127590573)) (node (node (lf 12013838499) (lf 12080685108) (lf 12013838499) (lf 12013838499)) (lf 106115557187757) (lf 52232909905947) (lf 1728691))) (node (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 1876195)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 1908967)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 5704933395) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 999920078253867162) (lf 1153058410315186360)))) (node (node (node (node (lf 1204359) (lf 141304224522429) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 121510733455517)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 14161633475) (lf 130307766132933)) (node (node (lf 720660063086346376) (lf 3227973) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846776247694688404) (lf 16912449622) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 130857723248810)) (node (node (lf 12819095703) (lf 3539321) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 117112149942421) (lf 141303419363565))) (node (node (node (lf 319495) (lf 141304358887615) (lf 319495) (lf 319495)) (node (lf 1044936280432230564) (lf 16107233392) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 140200551833775) (lf 69825498701911)) (node (node (lf 12013723795) (lf 3244315) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 102266795671606) (lf 11879702701) (lf 11879702701)) (lf 125908377247941) (lf 108202919607636519910162470)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 131956697071716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731147) (lf 16175177901)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 6510272597) (lf 1007715))) (node (node (node (lf 1679505) (lf 141304358904001) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 12886089792) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 6510338141)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 12483035194) (lf 3691405347) (lf 3691405347)) (lf 15638077637) (lf 66527500755045)) (node (node (lf 6241361941) (lf 3375461) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 104576584825608357357895706) (lf 16712130743))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 15504007363)) (node (node (lf 84023517438318590189256710) (lf 3359035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834789) (lf 139650862661696) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 16712016101)) (node (node (lf 2214846487) (lf 3441009) (lf 2214846487) (lf 2214846487)) (lf 16711688377) (lf 6107586627) (lf 17114718439)) (node (node (lf 15369412773) (lf 16107217008) (lf 15369412773) (lf 15369412773)) (lf 1564735) (lf 1810525) (lf 140754200363192)))) (node (node (node (node (lf 1597587) (lf 139104060407996) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 14228185172) (lf 12416508069) (lf 12416508069)) (lf 106115691405471) (lf 139103053717661)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 55531042021443) (lf 1062977070778040484)) (node (node (lf 828750302635262088) (lf 3227975) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772698647) (lf 126458467762266) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 1941613)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 117112082825364) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 140204310257855) (lf 1368199) (lf 1368199)) (node (lf 1044936280432214152) (lf 16912539772) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9371810785588751548574) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 3391779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 119858981978166) (lf 16174686383) (lf 16174686383)) (lf 56630687948871) (lf 135805726957799)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 131956831289446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 16980484301)) (node (node (lf 6644080675) (lf 1106053) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 6510272537) (lf 811059))) (node (node (node (lf 1417373) (lf 141303956250817) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 1187926) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 12986944728738600452128)) (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 136351925076026) (lf 12282405043) (lf 12282405043)) (lf 114362498449544) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 14027448525) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 122610379350219) (lf 1144050661371723958))) (node (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 1876069)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 125358553464916) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 16712081641)) (node (node (lf 4228112411) (lf 3391859) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 14295916739) (lf 17114718383)) (node (node (lf 56628003266595) (lf 16912523388) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 53332555816989) (lf 8523833435))))) (node (node (node (node (node (lf 548871) (lf 1711436586065690716) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 10200743943) (lf 11745419427) (lf 11745419427)) (lf 69823350956063) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 13356277955) (lf 59930162274341)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608667668) (lf 139652204838996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 15906660523)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 5704933445) (lf 62129856946281))) (node (node (node (lf 303109) (lf 14093884496544365527102) (lf 303109) (lf 303109)) (node (lf 15637880999) (lf 786439) (lf 15637880999) (lf 15637880999)) (lf 140200686117039) (lf 9298154428528259072156)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 12080382004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369543875) (lf 61029942616135)) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 15301640288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 88521357631641) (lf 3539325) (lf 88521357631641) (lf 88521357631641)) (lf 846779546229620890) (lf 6376054807) (lf 141303419117745))) (node (node (node (lf 630801) (lf 1153061708313116862) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260913) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3162407) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 136351656640566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15503843527) (lf 9076870068535266394310)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 139104396091597)) (node (node (lf 87650737709102135901454371) (lf 10200743941) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 8120967193) (lf 2023603))) (node (node (node (lf 385041) (lf 1157563659344281792) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 141300197728417) (lf 6913024067)) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 119859653066816) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 16175145191)) (node (node (lf 14832378013) (lf 3506535) (lf 14832378013) (lf 14832378013)) (lf 12953526453) (lf 5839167571) (lf 16175194319)) (node (node (lf 12148056227) (lf 786437) (lf 12148056227) (lf 12148056227)) (lf 139100905971885) (lf 122610245001371) (lf 136905775456441)))) (node (node (node (node (lf 1204357) (lf 1711436585126035516) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 12214255623) (lf 15503581351) (lf 15503581351)) (lf 69823216705583) (lf 105180088500219139439820828)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 13624729795) (lf 13134568224772871192612)) (node (node (lf 101715631349911) (lf 3391811) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163571364) (lf 15435874390) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 16040681643)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 12544200348022960848916) (lf 13577312605488242360368))) (node (node (node (lf 1351813) (lf 141304358953183) (lf 1351813) (lf 1351813)) (node (lf 15637880997) (lf 15435874311) (lf 15637880997) (lf 15637880997)) (lf 140200551866551) (lf 53332690034767)) (node (node (lf 12013707411) (lf 3277079) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 136351522422836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14295867589) (lf 56631493189671)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 16912449632) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 16175177957)) (node (node (lf 864779649745649808) (lf 3441023) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311931) (lf 47834326425623) (lf 9445818464107209818288))) (node (node (node (lf 9887797121271134814212) (lf 141304359002305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745452195) (lf 12482723857) (lf 11745452195) (lf 11745452195)) (lf 11806208975238779502624) (lf 122610177917086)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 15637995717) (lf 9076870067985174806694)) (node (node (lf 2214830101) (lf 3490145) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 139654889193596) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 104576584825608357357961290) (lf 135255098540210))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 15369789635)) (node (node (lf 47832446984211) (lf 3473719) (lf 47832446984211) (lf 47832446984211)) (node (lf 6863008549520194945170) (lf 131954281152576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13893214411) (lf 136905372803301)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 6107619411) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 15435874309) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 140754200477880)))) (node (node (node (node (lf 1335431) (lf 140754468831452) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 12885426183) (lf 127005875298467) (lf 127005875298467)) (lf 96111964126363120197550110) (lf 139103053766861)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 128108474179749)) (node (node (lf 828750302635278484) (lf 3293509) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163456660) (lf 17046683734) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 130857723052202)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510330671253) (lf 132507192107217))) (node (node (node (lf 581639) (lf 141304358756543) (lf 581639) (lf 581639)) (node (lf 1044931881714614408) (lf 16643981319) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172895966150788) (lf 13208337187768711561254)) (node (node (lf 102815008776339) (lf 3408215) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925142) (lf 136354743648356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989319) (lf 16980484325)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 8120885333) (lf 1007699))) (node (node (node (lf 1286277) (lf 141304224751857) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 15637979273) (lf 66528037642343)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (lf 12416639157) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 15235113123) (lf 12885426181) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 104576584816600607743361050) (lf 17114783975))) (node (node (node (lf 1433745) (lf 3293443) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 15504007331)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661834773) (lf 14227783764) (lf 33538661834773) (lf 33538661834773)) (lf 13893198019) (lf 16712016101)) (node (node (lf 4228128799) (lf 3457393) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 6107586579) (lf 16040911055)) (node (node (lf 125906229502117) (lf 16643981317) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244535) (lf 53332555817045) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 704519) (lf 12416589991) (lf 12416589991)) (lf 140200686117051) (lf 1135028616763703500)) (node (node (lf 5570207763) (lf 3358995) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (lf 55531042086981) (lf 1044961022799544484)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947558) (lf 131956025983066) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 53330676293663) (lf 3416479) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 990909030104334484) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 52232909938719)) (node (node (lf 1220629) (lf 3424547) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 12214599734) (lf 12953460909) (lf 12953460909)) (lf 12027664488512300269574) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3359067) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 16980484269)) (node (node (lf 2886000675) (lf 139269) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 8120885273) (lf 679987))) (node (node (node (lf 1679517) (lf 1157564759124410608) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 106115557171361) (lf 1859683)) (node (node (lf 117110136316053) (lf 3375413) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (lf 1044949476048404616) (lf 15638257893)) (node (node (lf 12684861595) (lf 3359079) (lf 12684861595) (lf 12684861595)) (lf 136902151184567) (lf 16174948559) (lf 69826438291503)) (node (node (lf 55528894341157) (lf 704517) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 98966247473176) (lf 1433647) (lf 1433647)) (lf 5570617411) (lf 57731139264549)) (node (node (lf 711652314142883974) (lf 3277119) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363464596172608782372) (lf 126458065109076) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 1974505)) (node (node (lf 6375596059) (lf 3424627) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 14295916691) (lf 140203773452495)) (node (node (lf 56628540137507) (lf 17046683653) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 68725718605909) (lf 8523833403))))))
set_option maxRecDepth 524288 in
private def p2375324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298c51389e70afa122c57d86a10192030c5938b97801a077c5cb4bad834a0e5c129824b14ca28a44f487f70ffa2cbc58c83db00c6243630b85f104ff160c2c08020834b29944f481a504fe1f243e583a7121a2eb459887f70ffa2cbc58c83db07b217c45d7c61700c52eb648681a504fe1f2c1d383a90f92299451489e9086610c444480870e2e2e8c59787f9163219242f9490d834a09fc3e583a70752299451489e90ba22cc42198431010e13bc27c890c84ff06945328a2913d209fc5988bad11121c6c5d783a7074a0bac1768bb500412ebe5148a6504fe2cc45d688890e361c540d289e917462e8459787f9163213e4043843111760ea25d6c27f166206945328a2913d210cc1d283a90f9a0bac176802117421c645d18b2f0ff22c6432585f297470f6c5c94ba194ca27a427d84f1121b2c643fc8b2f07b60f64031427f834a299451489e90fee1ff45978b1904fe13ec2e883a711770bac17680208ba31fdc59783db174509fe38c8b9307b618641d387cd0be106965328a2913d209fc0af81a5027604f45cd85b111122cc43fb8ba3165e2e4c45d45b18e2a1c6c13d851900c5069613f815f14ca27a458c81a50ff22e8213fc11f0f721edc3da8a65145227a45318a2713ce09fc04b813d05da02ec09880ad026e2c641d087fd0ff20fd45d68b31165e10bc218841f17262afc0438ae911761c5429484ef09ce19cc40e881916522c2c2fa8621109a212c5958b2d06922d8c4c4888511d2243449f831f064217440ff820101e216c4039889510de21b40068485113f12642ce427f94ca28a44f48b9b113e04ec09a827f00420bac1d08bad0e2a1c6c5c984f9165e021c3fb8bb2913f2ebc59689e914522e6c3dc87b516321ff43fc8b31165e227c01082eb07420fd45d6842f083e1c5455f8ae90e3a1cc439b834916562c9c36c8b6d1312262c442887d11d2255c18f8bab0d15227e5dd814102c205740a38b190ff22cbc5d78b2d13d228a45cd811f113e0e845d68bb50e35227e23b87b90f6e1ed45318a2713ce1f3417282df103a2afc553871d0e621cdc1a28b2b164e1b645b689891316221443e889f12ae1a2c34481dd03be12642cf8afb093e013c443886b10d2003406180a901de2c2a5ddcb190ff22cbc3fe8b31175e2cb44f48a291736047c3dc87b70f6a29945318a2713ce05c4096843317260e8445d87150f9a0b9417582df09ce1d443b28775103a2afc0108aa716562ca42fa851708ee12241a286d70c421f845858989110a227c49f895f0ba21acc358863b0b6207fc1008073112a21bc436800d01522ee605f859c975f27a45148b9b17721f1c175839b004209fc58c8bb70ffa1fe40c98b31175e2cba13fca65145227a409d8135173a13ec5c9871b165e1fdc13f4bb993d228a45cd8a65074206445d687150e3614645da8021176e04d427c8063010e09e415081d8976f2c640a087fd0ff205845988b2f1096206a5daca65145213ec27b8b19010e1ff45d9c43116612eb60c88a65145227a415280870ef6152459888bb0fee1ff45978b19026a2e4a0d2cb190ff22cbc3fe8b311176299451489e907560e440af839507a20f641eb8ae900c62a9c278851709de069409b8193004219ec38a87510eca1dd45958b29175a2cb45d8c7d1175f212c4224bad8f721ed41a786d70fc226244c5888510fa257c47086b305fe2eae0fd81db03b1069658c87f9165e1ff459887b914ca28a404381410efa02ec38a866d0ce6205c593884d10962cac5ac8b2d069e2db44c4898b131a221443e887f11d2257c470890705fe0c040ef81a4974729944f487f70ffa2cbc58c83d909e6018a45dca65145227a438c87170cf219ec010813d026e2c643fe827f91122cc20d2c9e914ca2c643fc8b2f17261ff45988a29028202cc13f81a50e2e22263be877b010d069605f84ff14ca28a453189e70a2e13bc28a80870efa1c5415387c30552167c19e844b08a62bec55f8401029e031c02781a51112266445d427f817e13fc3dc87b514ca28a45318a2713ce07ec5d1851709de1454043827f041e08345948abf0d660c7c2cf875508022bec03980c9175322545d3c04f174b21bc4444ba38f6a1c6438b86730ea21acc5944ba197262cba5cfc86900192e7633c84fb0e312e6e33c867b00412e660068b97809e21a44cb8886972b26ac4744b938e7e1cf40314b9189f219242f54b8f85be0f2c1d14b8d8f961f1c5b94b8b881a208a5c4c71f170f0efc4044b8589ea125a5c1c1ff04022e06006807310da266444a4b7f912a01ca5bec80716f721fc4d04b79891a12243894b7786c2046a5bac6d70fc12dce10886cc96db1b643f04b63945227a45b187c916da2d442be857f00421f8436c8b2703d22dc63688b6f89661a7a5b6ca2913d20cfc1a9834f151a2a9c5a887cd0afa15fc06f802116d3079c1894b6396c60cfc1a48353069e2afc5468aa705ba2d4406f859b102a0c425b1c7e10da21b645b48b2716a22d8c25988110d352dae06f859c96d31b5c36c8b290cd62c9a5b3c34f156d2d9657f86d716012d8e5a88b61896616625afc33f061e2d765ad8ab7069e2a6a5adc34506922a7a5accb59166e2cfc3698b4496b32d6459986d716692d6636a86d916792d5e58685bb164d2d465a88b5596a62bdc2dd8afa96a717042db8b0a96a32c0c58985b51659) (ReplayFast.packedGroup 6 0x1fdc4fd4c0985d20b9c01048c9930e2322603c35f0fd930163b186c891eb221447a4c03909e205a600c027004a0c0a5ffc35f0fdd2ff625984e497f71b743f54bf98e6e20625fbc98f135d24764c3891c90df21bc47048d387c211d243ac8b710ea234c1204bf585ba1f541ac833897e70b341da82fe97e3199c2b887c097df26ac4af4bed8f8e1f142cd859d062205b4290806297d719843454be982da189428b85250e312f9e1ee8062979f145c5e74be5859626a44d7888510fe237c48188ed06021134084832097bb15345ee4be384a61c6a5f0c7630e352f7e3e987ce97bb0a940434bdb8fa221444204bd98cee00825ebc5190be12f3e28c881697971f341ca85ec97931dc45dbc84d108125964ab886f933e262a2e8c0f101de2e0a245ca8d018e2a9a13fc97912c9069613f8b31034a17445e741a584fe2cc45328a29034a09445e480870866122c38785d110de2edc5974bc990de2cbc2e8827f166206942458709049629944f484ef00c60f6c5e54ba1816a1f3a2e8c86f165e122c0d2824b14ca27a42e885170c3a018a2e8c86f165e09fc59881a509161c44384825104a6092c5328a2913d2207440b8ba107260e5c1c783d107b60084031857f09de14543e780870b3e20bc05580d30366066a13fc86f165e122c0d2825104a6092c5328a2913d21ff42e88b1909f613e4279827f0042021c031813d05da18645b14bbd817e0c0a5dbcbc9108521be24581a504a2094c1258a65145227a43fb87f916622c6427d84f909e609fc010808700c621bc09e82ed086605b41d14b63874606642f6486f89160694128825314ca28a44f487f70ff22cc458c84fb10de0084444c13d0bd920f620e83a289170694128825314ca28a44f4848b107a1f143e487cd04fe2c643fe87f916622cbc44487130e3a2e4c39b8731164e2cac5db83a3086610bc20f8087157e2ba45b180210afe1fe459787fd16622f245de4bd59102256a5b1c14716161f1423b857d09222bec5b18bbc979b03b41904b6387ea1ee43da8a63144e279c41b884b0aa22cb42a986d906922d8c4c4898b131a221443e887f11d2255c4ba8321063e1a24345879101de06dc24f82ad17312ede4f48a29034a094c41e827f16321fe459787c911121c4c5328b93091602ec0968021176e2f32444c9e914520694129883d04fe2c643fc8b2f0ffa2cc43e6848b14ca1c1444488190866212c1d180bb00422f362be8b50907b0694128824b14ca28a44f4883d179a2cc43fb87fd165e2c6409d813d026a021c5cd8b9300c61c4c30b854f0bd52f3641e81a504a2092c5328a2913d22f3459787f9163204ec09e813510de22245cd80630bd62f4e2928712979b069441e839f0916094412987b514ca28a44f48bcd103a206c5e3871d17261c1c39b8731109e212c5948131025a1f3c5938b2b15d22cb45ac8021010e1f6455f834916ea262c43e89570d1212642618496979b2f3441e4bd1903220b43e74bcd834a092c53289e902c2018c30d8b9309162f2e40c8bc990962d4241ecbcb14ca0694245883d0be62c643fe8b310ff22cbc5e489e9179a2e4c408861d10822f3e3e88b50979b2f2c5148a65034a122c41e85f316321ff459887f9165e2f2412587b913d21c4c40c87c30f9619cc5cd884f109a212c4248b2915d22cac59683f5085e2afc1a48b7513122214474832101d602f40b580630c362d425e5ca2914ca0694245883d0be62c643fe8b310ff22cbc5e4825304961ed44f487510e1a1c1444487650eea10cc5958b2907460b9416f82ed10322afc5538021109e212c5748b2d06821b5c5ba8989110a257c35884b9092e1484031861d16a12f265e483a30f8e2074382884897930e6440d8831103a243638387ce907b122c0d2825104a6092c4868b190ffa1fe45988b2f17922f2c41e8bcd106e206a5e6c1a50496094c128890d16321fe4597848b0ffa2cc45e48bcb0e261cc45958737164e1c7441e87b507462eb417282df109e212c55f8aa715d22cb41a086d916da262c43e89570d1212642cc8b5097971c14419881897931f2c3838819106e0e8a41ec71310222eb41cc883d0f9d2eb61d187c7108524365328a2913d217c44378b310fee2cbc486861900c5122e0d2825104a6299451489e9072e2eb4598848b165e1fe458c827f0be621be3258649010d122e5d68b31034a0e3c1cb839307560944129824b14ca27a41ed83d107ae2e8c0318ae9154e122c4374bc390fa2384180486f97862cac5e38b2910de1f4442587cf0e1a210a5e3c7d7178b19cc3e74bc3909a1d944218bc18f861c4a437cb2d069e0eac3dc86d70fc226244c5888510fa257c47082ff060202fc43787510e261f0c5e0486f817e1ed45328a2914c6289c4f386b30d6206dc5e087c30fb21c4c5858abf111220b425e84bb040205c440b80730c36225457d886f018621b40064bc194ca28a44f487cf0e1a2e6c4248843017a20540cb80870a82149c5dfc4af16a1122e27f8aa714ca28a43e287c90e261d4444487650eea05c45958b290916205c30d8bbd96a22eee38087ea976b1bdc34d4bb386f21fba245c9e914522c2c3e287b90f6a298c51389e710962cb45b186d7069e26244c5888510fa257c47086b30d620bfc18081fb097a12ec0db848b0042025c05b800d067a21b455f886f04022dfa245c1db0f92)) (q (ReplayFast.packedGroup 6 0x1dd44214d1180ea014405d814098cb1fbc22a807700ea0f5c63284389a1f024c047836319c134362c1813e9a1725943454d09842e1b3a683c84d1031242642688169107220c4844d058c6a2082681c0ed14893406169832096f72dec4ac4cff86b20b741874cfd87ea103467dc47107a2294267cc57110d533de0768cf587ee0c82679c71d103921b64cc886c97532ea40394cf185960c82677c19f08021142676c3ad08992e7e1a782cd075a0bfa5bec6ed0d8d221e443804e931b2df44c6486b90d62e7a675c3bf101525be06383008ec301cc3b0889b129225ba24ac7cf092a335c2f0881687df122428a84b687db0fbc02e83ec99d315ec2f64c3190b6339c60e87471861339e40d88190c3a3172672c6610ec62cfa671c7f71016266c44289a917153386108823a983b0f9460e4cdf8a3e146c34d4cdd8ede336e10a86c899b30d6c19a4cd7979e13f266ac521096d333658686d3161d332e665874b0e9a3332669c9f113da3346335869e999f332c3a48747199b2ebc03183e51035332e40b881907c62ebe30c8bae999310944224cc587c20c42660c4c70d8d32e63b186c699671b943644c9d93221f8263ac8e7193a1f8261ac2c508d9302e2cb84e497671ff465e49fb808204624e0c76b0d9126e62068c7692b70c744ef85bb13cd23fe13b80629103197c0fd86c8863b31d44e389c1004627dc18e8881067e23fc3f787c70faa1f444e789ff0ffe1fdc3fe89d313f6278c65989cb0682275c1e8881b103218645c948ff91020cfc18e89f718ea271c4e080231816275c47f87c70faa1f444e789ff06821ffc3fb87fd1396274c4fd89e307ae0c4418780db03e22e4c0318617103923fe4fb87011371220618e87b913ee31d44e38027004a30d45d987c70fa227fc3ff87f713a627ec65989cb06062394440895b06f223fc3fa4cb39382008c1b883d710362064188816b172532be1b887ee986b0c743dc89f7004e009460589d713ce30d43ea87d30fa21f8c4e789df13de27fc3fb84030c6a27ec42b89f30ea620a44d4888511be0c0c65789ca986b27dc18e87b90f6a00a4013802513721b4465989cb06062394440895b0d1a33124dcc9f713721fc25f6c6730d8d26e666089f6863b27dc61a831d13722fb43ea89cf06361f444ff87d313de277c2d386fb11fe27cc4aa8753110a26a44154bed867e1fba4dcc33f0fe90c7661a833f13ee009c0128bed19721f0c3e387d50fa61f443f189cf13be27bc4ff82cb063a0c6c1a089d710b221744f389fb13e631dc3a989a9135e221443f88df12c60c141d583b513a627bc63a89c701d626e42d485b50d72276c369804113d6046c259845b08d21a7c1d0823b03d2094410c4cb98e0232e2663ccad100d32e619f87f0995b305c4cd4bed986a0cfc63a89c7139632e45f68cad13bd32e64e58cb398a227da47fc6d10dea1ba447f4c3593ee30d465c89cb18ea271c013802506f232cc3ea87d3139e27bc165830311ca22044ad87f50da2303c662c6f513d532ce63a8bb3138d32363b28bda986b27dc4ef89e7198232e44e58cb313ae214c42e89ff13e618d461a8635191a1fc261ac027004a1f543e989cf13de0b2c3a98c34991b1b4437a86e913d632344f74cc3910a26a463b4cb3998232cc6608cb91396009c01282cb0606237c44289a9197e27fc3e88cb0998331d41bc89c6997f18d465ec403104932ee4c78938926b26ac49a4cb993be279c63a89c706e216d44ed8bed18a132de3e88c50996b1c043fa4cb3939e1f54658c7010fe132be63a89c706e21fc45f68cad93b616d44f34bed8f8e270401180df17da0c44655c277062532a65f7895491ff27bc60789ea882f01cc20b889912da23fa653c7c303ea1bcc34e4ca58e62205a651c66d0f9d3286309881c993f1cbc34e45318a5e14c2611c367184532764418994913b0b7c1e5830e90f701cc43d889c99370ed41c44c8d8ea6303c6468820993315bc31685d2992f1f2c38a4c7598ea277a64ac3d71039324e09e83a899231d0c0314c8f8eba2082646cc1712a9322e1df8307191332144054c0f8052009c6074c8789661a6a62ec74718b932165bd88e299071d4c640c6610d6131fe33086b698fb19843a986d30d65311620c8c4498f708443644c7985ca10bc1d14c778c6a209263ac5bd13cd31ce1728363066d31c6482845298df1f541b187ee98db208460b894a98d70a840434c698dc61faa633c4b90d6131961ac87ee98c7317c4824c618b1e276a298c5311041317e4cf88e092af267c4ab4c5d8e92018a62dc6fb0fd53166257859898af23a44d5890298ab21fc4c648b1932e22c2629c98d131e241a628c7011835313e412853b104522560398129112a22ce4cc88b2989b1c7c3698bea989713ec2f84c498eb22082623c3d7074531161728336988712d40314c418faa0b741ac8336987f0ebc4054c3d8ed61eaa61dc4f90be530e63a68062986f1bac1ba87ec986b0c0c46f888513522082619c76b108530c630d8816985f202c616c98b1857267c4ce4c2986d61fb2613c8510fd52e3e20f8b8e984b18c44124c23858a11d2610c4fb0be5307e44188e6983b0f8c0314c0b90a621646054c1b86de1fc260cc989182f26ac4d44c1597de2622609c98d131e25d243ac875025130462fd880a981f19843464c0d90d6233c1204c0b93fe) (q (ReplayFast.packedGroup 6 0x35663808bf69a4b1b4c3444d1b80a201543144d038fa22102194c495065230263098d1a872b364c52e4329872a29943748673092a1f4c52e888500a2271450280550bea29e4314857b0f9e0b246ca88bb181229446928a4d0ff61fc41948a7d0c6a26e42068d59135e34ac6814d958ce6014c02a84fb0be634941cf8d6517c21d3a1caca65092a29741ca8a790c26364e2da8a58872b014402a88030c4e18a2194c4950fa619cc02880550c5215ec3e7888500ee01d43ba884110920e544298329087124ce4c789329b23263c4ac4d8f90a61fba6c6c4031b15243642e890c9b170b2c67583411b15357e3fb871f1906357c4034d8b934234ac19048f3921623ca6c1c66d0d3535b638883a89a6b1d4c69a4d2580ea0144688c0b9027d30264e28a05181133f616e87ce99f71d4438a4c6986e611aa62dc0b30745125602880550c42299424a8d54983321343b587d710812fde04a808f140a01e427184e5094a132a49ccc191041125649c849514fa234e3e88bba892b360c5328939092a234c53886fd1a4926a63ea8c5a921b1f4c63448d394c218c43fe8a69121a29544698a4913521fbc1af8a4d05962fdc41289af131e23b46818a5c97ef024c0488cfc9353234c52487fd0faa1f4c5268a5d14da0b2c2b786610ea61f0467d8bf712fd243653086310ffa24341d58c6f149a100c65e89a91356240c65a833f089a068c6b6490d94c218c43fe8a691032362c1fa840307fa34dc5268a511a221f54172890d0741362e04a808f1a9229b46058d89897236226a4c7d30dd21faa49cc93914b9302e3698c831a52209249ccd8314ca29844258a7d0c62216452a885714e2205404a8091011e15bc6a489af131e24e46c584b90b6603ac2de8a45023604543f48c0a9a93298431887fd18ee32fc41083fd1a6e29345288d110faa0b946a44d8b812a023c6c4c70109c5361e3e98d858dd21fc26c1c05100aa18926c0c09501261c746bfc7630f5935f610586c89af730b43f04d7988ae0c3a6bbc3f506692ff61728ca28c4f1bd45fe449580a2015424a86270df22ff269bc3f508060ff469b4c6598321f8224acd63092a31926bac9b10f1e35ce4bc897698cb01e402a87370cda1c4c27e848917691256442807700a601444e28a0500f201546b9866d1ace29d439b84950f061f4c36e869b0d3a35d431084ad0b2213f43e787191176095224ac05300a201e442587d110321fbc422845518ca0fac1c7838d092a1c626bac07900aa007c0e584fd0e3135ce02880550e8219b43108d718de2321a6a9c66b03ea1b8434f4bb987fa208a469c09301220dac4694b9b8642174418f4897912e01ca4a7c765108d1b6e36d869a9243265c49084ea90ff1f5c3ba884090fb213c664483192a2253a1cac05500a218941ca8831110a281402a8051138a18a42bd887d0f9e22ec1cd8c2090fb29941ca842f149a107c41a83f5110a21f45ed8d5490fb1f2c02880550c5215ec5328a7914aa22142fa8a0500a627145388867173619b409e8a690be61c7c38883a707560fcc4078d53133a291443e8347034624142264395910a015402883951ac6212c42887d110a6212452a86250c5215ec53c88850bea281402a8053138a35c41d082c905ca22ec16f8a4d1aca29241a0871d0e9e0efc256880f134221fc4718bb9060135c650289c50e1a1c143e788bb1acb1f3427d8b9d073e17ca1cac885140a015402889c5102a35943e688bb072a30843124d6f84a60ea26b5c71f0d11359640a888500aa014431486250af6358c3e888490f9e359409e85f30e1e0ea26b2ca05138a2e6a6b1ca651aab29d42dd8a5c910b22145268d631ace29d43e88a5d14ca16f45228d1586ca32c2442c88514aa346c6b38a751aca29e46b18a5d0bea0244047807900ea014c0288d6b106e20cc532864f0bba177c2de8a451aa629241f983bf05960d046aa89a110fe238c18080bf1a29354e048808f06e2354a6aacc3f1aaa203a6b5cd6714ea358c3e887ef1ad635b61bc8a449ad729742de8a64910b358c6b38a751ada293442987d11aca29e452e85f51ade0fd420f8a510ff60b4c4428d69101629241d5836b1ad522164cd888511d21fbc681c33f06ee340c1904d6f9ac6359c53a8853012602441ba84729adb214c0498091084a0d7c2394d6b81260244235883708e935a63fd83b51015359e6b38a5c907315ec2ee87cf10721c4a61fc7fb187d2ff604a808f17f9359e2dd8a649acb346c03c80750c26193a6b1c07900ea194a6b0c753104126365b6871f1319357e5f7899a9abb269c60f82fe92e326ac4b84d5b8f061c4a6acca4d14fa1fdc03b807514aa110465e89a9110a266c40583ab077e0ebc5248a511aaf0b7c1d14d558e3a29441d187cb0e25354e06f811c9aa332b44054d4f900e353665688209a971b442724d498ea62f145364d47985625326a2c59709b9350e16582fe9a83047c2e94d3f85ca0e8269ec3f51085227e05f889e9a77036418a4cfb81260244414882107ea1ffc67d4d398e1a0ea269bca51149a0b941d14d358ce629b2699c71d0d1134c62018cbd1a5f0c7c696c9af1a57263c4764d29935e349e4c789629a4b025404987310f65348e339871297b328144e2867517b134861d5880a9a3f12e426e4d1d9a2e297268dca5d1a33296468bc5b514c934561bc811c9a27) (ReplayFast.packedGroup 6 0x2c0c57d82c50ea21f8c3688a1d14b227746ec8aff1bfe38ac6ef83730b8e2a1a6efc67308d606ac0ad8ddf074a1f1c1288e169bff19cc3d68c970ac2157c125825100c6021c70b812d1bfd37666488b0110ba2c0c16287e30da21b546ec8afc99231d443f186d1143a29644ee8c9105760afc2328e2f160e1d4c57f86731c662c0c36c8afd1c7738dc39c80631c2e1f143e383a3074204c41298709004237bc25384969c6f19cc64b82531bde1b2c10d869c9c671b4450e8a5913ba1f4c70bc6c90d8e380c6f7c4c7098a385a648c7e30f0e1b443f98ab914b2277471983ab07960f441e78467079a2a845828063059637bc58387f7101226844c788e31c6e1b6464882ff15fa076c39c84b10d4538de7198def160e118471b4e398e721c4c28a869a9c6f1d4c57f8b031c6b1f4c3f186d10fe138ce3a88e2f160e1d4c57f86731c5e1e143f186d1143a29644ee8e331606217c36c8afd0e6e207464b87130d36145c12584a700c622ec0b083a29c671f8c3688e3186ea37e2717c7850fc61b4450e8a5913ba214c5818b650db21f5c57e88490cd61b24363820f098e131404388bb1c5b064c1d14e2b8e661cd40314e2997262062713c24b0741224e44980729c4b18241e3880a9c470a4c148831e9c43105470fc6391049387606283c70601386e0aa83009c2f021c45d8e17074538662a685450e25223e0278949111d385e09b80209c2b17ec57c4e1386ea1fd2708c7ab0a3e1ec2707c89d154138360c684729c171fdc4044e098cc22bf248bc479122d21b6436800c9bc7378c23849178f1a1e2c157850711ba12844a489169bb31d4450e8a5913ba19b4397871504961eb412885610abe018c043812d1bb20e8a3f1c7e31c0f0dd458183731b792e96157804f174a236264bcc97074124564c389149c0b0a14141831e9be30eac1d04de5817e0c02489c99912251f8e3f18cb516a137361e888188fc71f8c5a84bbd839607e2470c04102251f8e5de87c711c21fcc55c8af70fa61f443f1885d10b22bfc5838b01160a2bec3a98d05135e26b44c7899f11c626746e68afd1bba11a46f84ddd913a2a843f98ab9059629646ee8a871bbe0d0c6f24ddd913a28744ee8041023237ac11e816308ce07a4073801d1bb9373642e8dcd1601380e0e881cf07413806336869c9bbb22ec6ee80209be337ac2de8a869bd7010408d4dd38ff217ec4034c5b8df21fc25decb511bd21fc2470c7f3143a37c447087c7177a119462d8dea977b1f0c3f986f9143a29644ee8df5079e0f34474c06309621ce434d48e18fe62ae46f8889d15421be40758a1d11c2119462d810100822ef2470c7f3157237c444e8aa105961be40758a1d0fe22c0c1a287e1131626244cf89ab11c223a419181fb0476374c020846b0312040a6ffc7c707452ef63f88bbc9bfb22ec6fdc4c50d8d37c66f48def160e37c457f8b511bf31f4c3f84df7933e26744044df588d6316c0c481049be709ac1d04df19be22c0442e8b509be32bf43f98ab915ee2d446e6c753088a295c4ed8859160a2bec3fb871f1a0a26bc4d689b11b9a263c4cf8979122a25644b1899d12ee261c5f58dbf10121e3446d820104c60aba6f7c85316a137b63ba88489bd704140c783a29bd31c045a84bed8ea22fb26f3c1ff0cd21aca6f2ca5913ba0eac1e883cf079a0bfc582806303b61fdc25888090e3a1a8a6f1cdc90745378612983a09bbf0e8c6e4846a9bbb02b41d14ddb83b60bfa5decb03068a1f84165898b1312267c4d588e111d20c8c0fd823b047211a40ed8bbd0239376645d84a70d35374e1d584651ba522760fa889c9ba70bfc0ed823498b70bb462d4dcd8ea619844d789b1131e25e44ac896312ee1a24641878b0a0e11e42504dc9830e056c0d64dbd95ee16fc54347f38fe61f545a84db98dfa1fb23f9c2e506b631145aa8b0314b2287419a820d1ba61fcc58349718e3e37224afc97112bd1fce1ad833504222bfc104820d03f60d6c57b8dd7150e287452c89dd0e0237343f98afd10ba19846de8b01135e1d4c3698db89baf16f457d4dd58e021fca6e9c853108621142a78197010d37462b78af89b9f1d143d94dcd86b603e40208da10042021c26184a709c1372e09883a29b931e344048dc7985625ca6e2c4b10d35370e1d483a102be16c2648c33f068a2a841e5846a8e8b1d146484dc180e6224c46b4dbf8cc21d4c3594dbd8faa217442c885316022c1457d8b070fee341463b875307ea2bfc6ddc211066936e64c789630d6536de169840d071136d65c588231b670ff455b4db1842e0cf26d7c57b0c26206c674843d8bd609ec0af8bcf00c510ee26386cc867710f4040843a86670cec3e3833298f71f6c63d4647882a191c4124dad90de0bfa6d5c61d0c36018a116c22f045a13926d4c46108ae0cd26d3c05f00c20faa6d2c6d50fc2305435b4da386260c3c0b480e49b43108c07d83369b3f0b4c1fb831e92fb25f43e04c6b807a31aa6cec7730862210a6cdc02d006216726ccc2cd05962ad26cbca39010d224e4cb889299531ac465486889a3300b4018859e91330d24190449594ba346424a40f380e603cc44c896d115d365616682fe9a33184c68c4d038236047405581049813212c6814329892a3024194480d93422032613c7d1184d2fde37d8bf69a0b1fdc6824d1b8fee201a194c3291a36)))) (q (q (ReplayFast.packedGroup 6 0x226e4d5889a921726ac49f48fb921623ea45fc951128922f64a8893c8f8326143e048b993061f02450c97f0f81226e4bd87c0912326043e04579926215e2288c9290a2112164878484838f22f40e3488d917e071a0acc8b902b102a645080a880e7226c039404f9122013a445c88b009d21e6446804e801b21e4006487790ee0032439c873001921c6438800c97c719ec5f14d5f8da6357a5f2c34317c932a63308ca88ba300cc2e84b83806a2e0a667c85b199d21a601388689b4319846d249b98ffe26e265ac379196930ce3eb8c329b0b0b9c6d84d5d86f237aa4bcc7db12f1343e3ed8dba86bb0d746d04c4785be311a66ec67719b903d601980f497c319cc5f042b181160ac2159c08b0565033601280cc97171ffc5c542af81160aba0f0c02703c1078e01381e2840b00d41024203806a080a25fc037097d130601b84c0894300a42504559811a15622adc08d0ab5032e01280ca9a071fdc5c34cd58fee208a5dec26b1779334642c8dcc933b024c4ce487d8fb221f2648c6eb1a1d158e0188cd4899700fc26541b1812a158a071c02d01c5039601680e481cf00b40734091812206c20d9c091036506b604881ac97bb00fc5ee40ff807603fa081c03b0205040601d8100820b00ec08240e9805a03a2163c093058d06be04881ae843300f410c44b7806212da0fcc02f03f123060488dc887df00c41f748698cc2199c334800d03c621a44cb88c097e31ef416a81e10d15267613482c692f30b946dd497783460d34226496382da18a44acc06107e5087e57b8afb043e16ec58148ed89f217aa44ec4f90e31087e1ba821f0fe7217437e87f4843f2bec580821f06ea32d232ac6f70fe9087e10f84191572107c58383f50fe61f4c57f875315ee18d441489b112f225dc4d6899f133a26bc4c7897f12c623b44ac8375143a296420d841d010e14a42228a5713b6286c22d8859160a1fdc32a8afd113a2a841658bf117360d0c54380411a051fce3f98b5096cb13e438949178a9e15043d848e98f56150c3d947f38fe60dd43f747f38fe62d42473c4f90ce61ddc38947f3843e11646c287f2917713e42a847f396a22bfc10f845908322ae420f8b0707ea111452b89db10ba21645808b050ea61fdc41189af135a26c44c7899f12f225644b1899d12ee195462d8afc8fc70d0c5e646558fee1d4c3698dbf0cc21c7c5f58c8304021a244048263122d087e32a8cd10caa087c3f186d114b227743f983d1079e0f3403188bb11ce2bf433584b111d21e5434d48e98eea217a473cb030db21d8c58048bb8fe6118471a86548fe7195410f87630fe62c0c3f18b010db22bf432a866b0da2287452c89dd117619543ba821e9177217c39b88ba8fe71f8c3688e310ca91e1e020811c8cab1f8c3688a5913ba2bfc32a8787079e0f3403187f316062d9436a82c50ac2373c57e47f386ea1b443fa47878caa2bfc10f87e30da2287452c89dd0f0e2c0c5b286d5058a2bf423683731bc61f2c236837308e237241d2870511751e1e1ba846d058a376a32ac7f315722bfc10f87870fc61b4452c89dd11d22c0c5b286d510aa216c3ca8afd160e2c1457d8ddd0fee32441d583cb079e0f345508063059612c435181db05fe239c48589a7136a202c32a882099231f8c4748b0316ca2bfc36a8afd043e1e543688a1d14b2277433688bb8d361a7445d84b103e6018a474caff043e1f8c368837510a6217458086d315fa23a415d84650f0619b42a1854d0fe2138c3e3822907421c1434e421f9922087c1628dd919a330dc5a8421f843e0f4458283cb15421fcc55c82cb079a29644ee83cf00c60eac64887e30da238445808dd91c662c1c3fb8c3716061b641a28afd0cd612c434d8cd10e3a076c6ae88089bb332446ed421f99221f8c3688a1d14b227746ec82c51602376c61b8b030db2087c57e4ddb8fc61b445b28e13160537666ec8c919bb62c0c64882c516021f8c36c8afd1bbe277450e86d108ca0afc15d8a590cd638ea6edc9dd143a1f8c3688ddf1922119452c87d31bb5377e6488465058a2c047178b07057e1e1c3f186d115fe2d943698b0315fa21643368b0515f62bdc3fb8d05135a267c4ce8a1d14b2277471c806311761c7440385f50bf62be409a83a3074a1f346e5c7090be122ee34d869d094e07a445d8dcb0041377619f83451c1d238e4c788e2992332445a84ddb8ce61b241078e169b0707cc34e4c9190ba2c041ba87e30da223a457e86d31bf22bfa474c853160e21645828afb0fee1e1c3f186d114b2277457b8d05135e26b44c7899f11c6267447483ab079e0f3440480630e3a12c46c148e986ea1f8c3688853160e1fcc50e8df518b61f1c6ee47878fc61b4450e8a5913ba1d446488787058a0afc5808e0716062d9436c8afd0cd6087c1e788e8843f19ac6fe8dc304a60afc15d8def074638dc3658739043e018c0ad846e986f1f4c61b47878fc632443a886d11bbe0f3c52c89dd079a018c7088b010f0e0f2c55083d1160a1fcc55c82cb0756381c581834516ca1b6457e84b11c662c1c3fb880913421ce44c786a311c6376a719c7d71085381e3a883751bfe2c1c3a98aff1bab1f4c6ea4dff8fa2210a6fec7cb0f8e37f26efcc911bb3381c2364c918fc61b4452c89dd19222c041628dd9079e0f34031875114b227742b08e2b0f5937666488b0110ba) (q (ReplayFast.packedGroup 6 0x174c28185d89e5b243c2ec4f2b832617c2794c2e71e4f19ec3e74f2582ba02b40714f2382ba167a70dc2cd1c352256166830107120e1c061817f11293c8639b881c9c370ecc70d4f1f8a1e2e9a78ec5c116253b4e1668ed29e370edc404825b070d3c662de8aa29d1f0b4c7474f17875e3c560d1844c9e27292400a8019002e2522788ca991e1f16f458b4f0d995a35a270ac6051c293c2e0b3811c9e1317ec3188d691e0f32b44124f0589d6249c0278a0300193c0e0bd80a102513c062fa859a928f0a2c120460f8c1e21e44a34eff802e25b273bce77019909660dc825904813bf65bd88089df71bbc6034ef99d760c1277bc5bb14b51a8e25986a29deb2c0c779c57b0b353bc625685989dc73b8c5984eef903620643a68bae9ddb17045534eeb8cca198c4364ee78cda3b9a72ec7d51cb93ba60e782549da70eb47694ee78e6e1a72772c567162d3b8e2da8b169dc32bd41fb8aca9dbf047c2f64edd98aa23e272ac3211c46395407a465995ca19642264edb8ce61c5276cc75315d93b5e37a87ea97ff1f545ff4ed58b6a2b92769c0c712ee318c1804ed18cf6092438a4ecf875a067c2264ecd8ace2282765c2cd07663b2606483009d8f06342384ec58032005401e4ec385521e42760c66d0e761a8275fc7210aae1e2a63acc751b293af60b4859a9d7702fc2cd4895851a225221ec81b102e10f42f64e739cb2185c30c8e729d733ad41c44daf8c26206c40b827b0af634646d78eb702d2018c5e785f1015a376275bc57b0c26166a75ac8fb13693ace36e86ef16521d4c5954eb18aee21c2757c61d17253ab65358a2f1751227e4ab8c5f0d1a227c1814eab8aea24a2754c3ad060124e649c87e09d4f1cdc7538dab102d3a9e3a6866d103209dc13686a10e2a1c64256854919ad3a965828ea3965e3a862da8b149d3f2cc458b85b5160d3a7637a8e9b8cda1cdc40b88190d36148474cc16d0c413a5e43988ae9d2b31dc4bb8e93910626d2748c3770fe9301e3ea8c069d1f10341904e8d92523a2e4d688209d1319ac36e87d30d8d3a1e5a68b310b762c5a742c66b0d353a0e5978b4b1d0316ec58a4e7f8822103c5d44e7d93f229d473a4e7b819a21cc4534e79824a2e6273bc8a5111539d672c861d0c3639ce5c98e71983a2062737cb27161a18b458d4a6194c2006400a80171261395e72b8afc924324844884e6d859a24a2735c3770fdd39a62da8b269ccf1f444224e6595aa398e5678e618b6a2b42722ce45024d397e43888b49cbb0d943f64e5b95422a9c2da8aa29cb3205c40d83e51725395e59385b51619395645688969ca73734728c9291359393e58c8e4d8b6a2c22725c9290cc22c3a724caa50c5a2a8a723c775161d39164598b7e9c871ffc3fe8ad29c831ffc6d94e3f9c7e390458c863d161539063188635161138fe5988b170c5a2c9271ec2d3063d38ee12287169c732cb42fd8b209c6f15042a584e29c6b094c6e14e338aae15545d44e3181c20f7c1884e2f8326050270bcb310bf62c92709c74500c612d43504e0f842a1b3a703c2531c561c526fece2b0e2537d604285471bdf1c6c4ce82549bc71b943634ddf8a96151c24b4ddd832e040a6e7c1a30cb936ce6d98dce9bb70ff42068ab69b6720946e68db29bb3064c09f4dcf959a32f455a4dcd881a20926e4c54f0f0636fe04086529b7700bc01683128ca319ec17087ce8c9b1944041864c9b6301fc03d86529b4b1e6c3d087129b0b1fec3fb8ae0990715f433c87ce97e312bc26e4bbd894a1372506ca21141929060cb8104947b03742cd816f0afe051251ccb270bf62c6a510ca21161616fc5464a358cf219ec0104a31945a18942cc4a2d8b3a05ac2cc49ab85c615fc3e74885910a18444d54a298ff21fec5694a2584d21c52510c5bb0b8e2a2250ec97b0b76261250cc9310bf625ea50ac48909522792508c7fb1ad2201c38f8aa8941b2cb458985bd152928265538aa30b762aba502c2ef007600f419949fd80be04fa4fac03f007a1b3a4f8c5af06452796389899d0e9d271653f8365153526f6389899d0e9e148c29285a09357177430a899d00c5267e27d8496933b1c4c137871a93330b2c5f849978da6320a010c9f5004126164f08984930727744c1498193b226024bfc9d112fd25f64fe897c92f727a44bd496d93f225b24a8ca0112a125264e68948928b27244a2494193e2250249fc9ed127d24f64ea893c92632794498498f8fb63612043c9c5010d24064e28900807300ac01c4987805e2ef214ac2951339021e4de8086803300640434017802e021a00ac015010d008651a8020930b28840104983943a00824c0ca19004125fe508802092fb28f4010497b945200824b6ca39004125465208020929328340104945941200824a0ca31004124fe5168020927b28540104931944a0082480ca05004101f603e802080f701ec010403f807e008201ec03d004100e601c802080ff01fc010403b80760082027c901009d0036480800c80e725240394877929221da43cc96d10f121ce4b68872919725b44654579930e15e2438c98710e1230e4c388c2915b261c45648a5930e2292491c9991245233e4cb88ce918f265c46348a9932e22a2450c98f114122364c7888c9253267c4be4511933e1442242c99f0909071e4cf81c68153267c054490f933e250247bc99f11ed) (ReplayFast.packedGroup 6 0x36ee4f48dbb0b7a26126ddc9c9005a00ac0078377023a04640d481049a430d9c189480d80b228044ea87ff13a210340098011001e27a440689491e1224c468c8d691336305c63b89849a33004c008800f0c0a3f8c2bd8982901b3f0c01680130022003c0178ff7062625b41b480878b8e251202cc9d11f86016401680130022003c0178fcd201240344be8d19083e109c2148255010e20344e6831308aa0c52406c00f00260044324893113c215bc50c854713aa1fec16983b51bea1c5c32f871d1142203268cc00f0022004c806897d20123f344e88fc300ae403c4b68dbb1fce215480180211292334c3f0898b1856346449e8fef126238bc50c87f91a420e8a7f7d009001e0044009900d12fa27447e6900f12da36ec7f3882f13d2215401090031292334c3f0898b1856346449e90111f8600b401585e513c229041d185bf08ce11847f7501199a61f844c58c2b1f86004c008800f1fc6328c4f6898d0e3e1fe440789310756192c32483a104a2021a7f3c00f0022004c7e6900f12da210c3e28fe6a01f1f444298842a01b003c00980111fc2278442787d113d216f473589c8a0133f348048011001e004c805900d0fa225b47f3cfe713c140368048840a0171f1442050098022003c00988531fc134664f480130022003c2e08d69130617d450c857b1a31400e7e1802d005e0c4c23083149f9b400c7e64cd38da200c401786d90dae334a801c0110026003c8018fe0a00f192c2f54fe7806200b40098011001e16dc7f34f738ff63dca801c4290026004400787d110a621140cb818d13d2278480190058b7a2512801c02d00560ddc0894ff79f8600b40178ff69f9b1df47e650018fc23ffe44d89889ffb107c7fdc3d107413fe67e1802d005e0f8418a4dbb9f860cfc1a28dbb13993fde1b583129d9f0fec7674ff58ffe104470f4ff38ea220a27f8c39304a93fbe08989c89fdb0aac711878c9fd70aec1534fe9841a10841994fe78b3a260a7f2c2510e293f8e0098011001e17d43028d1913053f8650e896c9fbf100c18f4bb98ffe2ee27eec7f719d53f6e19080eb02313f56015802f1fa9342e68587e09fb306640c983a49f8306540894fbd9f7a3f040d74fd78b6e26127eac2c504793f4e331866510d53f4608e81191f9f06240d74f4389c23d0c2724fc393c227a47e189dc9f9b1dec04349dd8b6a27727e5c89b13353f263bb8dee9f8f151c2f84fc58efa210a7e1c7cd1b353f060c588449f7f212c3f74fbd831a06ba7ddc73b0e72018a7dcc3711f6f037c1884fb58df61392248c4910a7e132a7d9c4bb097a2e027d8c3e707d2018a47fc819102e1a740b688fe9f5f23cc3e04daf9b5e184c40d881707b20f6c29180629f5b04d42f84fab8b722a627d3cb1706f23e9c54c4fa9890e132a7d3c5bd16613e962b788a097870c845e188ea9f470e8c13683a898271e2c60987e09f2b07d434e4f7d8cbe1f247ca86889abf0c847d18401112532e66c888e30d162e5e3de82fe92eb10bc1d0495f8a021282497c1a510022b5248fcf7d0d11246e3fd8913834a2b5243dca65002e00544bd478f8cca0b3c45045a583ba2e5a2c5c6731971142e1e2872b1011141e33282cf1251055e3fb871f0cc21b4c3a98fa51042141c3588ca91abe258469380290a16255c615897517d620243c7878b02ae098c02785310cae24bc2ac45078ea61fdc7d288210da6198438f85370a0e25d44b98d9118561a2440384790b16246c2d284be8b17142c489858b094114261ac83348a0f1fdc3a98fa5104214dc01b882312be061436986610e3e1e3c3c5889310f624ac48f85070d122f544d188070a12195c2ac45078a6e11e428384bf0c6a15627d2c7530da619843fb871f135e26b44d88d911a4e30ac6b98beb0d12303c63e880710121e3c3c68263036e142c1418157174e223c46c88c5055e340c0f0495f8ea61b4c38f828f050a31f44af878c9f470c8414783229f43030416883009df7217477d4c438b3616740b68c4297cf38c45f34f9f8df23e7602084e09bdf1f2c6f74f9b802e006401d4f998b6e2b927cbc02d006216827cac4990b311b6e25a86da9f2715a42e94f918a0639fa7c7c2c30f5d21be4378300837b06f40f14f8d818621c27a6c88f1e993e2e25986a09f1318043018e7e9f0f266c48585ce9f0b16dc50d4f8391f6269a7c0c2ab089525be1a6896e97f71f4c5fd4f7f8fa61faa76ec3871dba1f827becbd511211e3e046808b0f1d3dee3ff840f1ef31d6c4114c398e9630e27bbcb010b6e2c427bac7d30dc61fc27b9cf6f1ee2221c3038725100d3dc630483b910153dbe1db8f6d8e4e20227b5c5b515413c561fe8f149a8f351c32e4f698c2616627b3c1a30199254e44189529ecb1704583450d8aae14343c54f63813203d20e2c1c504813d8647183009ebf05c43294f5d8dea1a72642cc851ad13d6e3028af69eb332141804f578af638fa7aac7d51ea70d9437d87f09ea332ec2d94f4f8bf635a2719c08d1c653d364b5872c9e971f4c3ea8ac29e9302fc7804ed3869a3b4a750cea1160913061bb8d86890312042604f4787fa20927a2c5bd15c93d0e29f81b09e830c845644f3f9bb217c2795cf2b0bd53cf6397869a9e77160c17487ce9e7315bc5894f2f8bfa3cba79bc3fd1e6b0eb44bb4f33881a2f32798cf250b353cbe09085d28a07))) (q (ReplayFast.packedGroup 6 0x5c00c8015128940161658341063d3eee3e687c5066a0ce40ca80fe8923139424884e09b5f0ab45d4400f801e36ba5f3c00f17cd3ec60078fb09f37003c7cd4c39801e30e2777c00f1f7538a60078e289ceb003c73a48ff801e23fa621c00f188510f6007843c9d8b003c7774e73801e39ca753c00f1d89384e0078e129cb3003c72c4e71801e3a9a703c00f1c0d38d60078e3480fb003c03e4dfd801e37f2442c00f110901ee007807a8077003c01d407f801e01fa01ec00f007900fe007803e93eb003c4fa4dab801e36aa3a2c00f0e89370e0078dc29c57003c7154da3801e368a673c00f19cd31760078c5c9863003c6184ccb801e332a60ec00f1839333e0078cce975f003c5d74063801e018a2d8c00f0b612e4e0078b929747003c5d14a0582da05841d24309801e0c244808b93001e0c243e68a050b32148c4c2859b007e00e406e8169128a206c73884e30b7e3abe380896c9ce3003c184807f0f4606c26a2c7fd0c7a2082502c00f0612240475743099fc2261400783090c3a01ec480861b140a06bc4bd807f204a06c4309803b007e00e46a281152009281600788591ce10c2640b881d140a407c00787cd00f600ec2cd8169061206bc6ae80e2a03f207440b8a0513024094010901f12d940ae28a84fc9fe309b47f8502784e60b1a80fc00f0f8e1f343e5803d007e166c18490271292317c1a7898b16ea407c3f0502787560b2405f830912920d3c1804db1801e36c2502c00f07c2115c23083d1140940968139025102d40a60af813ea04f003c4809027001e01fc30d861309fa24046d587cb04da1c62813cce7204b215c7f050238ea21b3a80dd01b10b23f826a2c16b1a8a1882810c26b04a9407e36886cd1281407615f8232a0370f844f08818a033059c0d64fd782c205026d6c345059636b43f04c858ce61f5c36749e193c23f824fccfd713052786007890117260fa439887370e7a00fc01c807f13c2212c40d861d096e06c438084de93db0dbc18849e9836213724f0c00f12022e4c4f0898106de003c398873f00fa1114163800f007a00e4380823a93c3003c1f4807b007a00ec03e8a1d12da2fd41b588591036059c0b5846f06220b7c22149c9877e203a015c49f093a1692011c35b083225e2009c1dd059e0c0a008c35b0665003e4f680130022003c4c180130022003c50e89e10056008c4fc4031990a2fca015c0130022003c50e803113f1008e01189e90b7a27241b2802aa02f19cc3bc8fe4a02b063c0a0501382ae008202bc2a9089500b625c8da08057015c016802b1fa12ffe3fe863d104900c60118bff10b200c2808c8530fd93f0e333866910e13ef62f58dbb8a9e1c4a6cdc77b0c9221220bcc17702f22092520c299058d2866424879b10892806615890493bb1fec40449d990aa109442149d1851e27420e0c1c1036e0bfa4e8c2830895273616b856d12510c9604c8b9880b307ec192402f87ae0c52011c023139a3f0c016802f13a201644fc49d19f8600b40178023139a0c4c0098011001e0db450c8944926317fc3fc880a80b30dbc189402380b227644e88a411402100c0118931136a220c6dd493193a2278402c89d9148228044f480130022003c65f87f70ffa24c44be402393c227a45208a0100b227644e8840305960d040098011001e34ac01189af12fa32fc3fe89319262366c4ee46cb8ce61b2a6ddc9d11b762724165805913b20d0402b802d00560c840758fbd0229403e1dd82ff1ff309742254fd59ff2225a7dec19d035e062c0c38fd49483003c009801113da260c4f089e9148216ec4b64a419b76272402c8057005a00ac00787d10062212c7de8a40a01b18146b44fd580b227644e883411f86004c008800f089a33b41d58fd4a0131fe467550039186078a4e1c5370d6126ee4828c2b19d5008e3fb83bf138626ec01188eb1a5630ac62f8907135e340c7ee82ff1fc611344128823189e09942878151050e05e45d44ff9919208127fbc2a508813fbe128843107513f9e3fe863d1a613f8e1df844a948304540828a41032a21127edc2cb0682100407883209d930ef47644ced86820fdc6764fd5874624f27e6c67f0fc13e5e12883a89b77003c0098011130a16f44f44059801e004400980591b7627e27b6c5b51309016e40583ab186900c602b8031005a016c2ce8f970af618924f6c9e10b6a27a24eac7c30fd520367ac880880b320347e1802d005e01644e683cb0629060e20a83210306209202cc05913da275268cc3c51ed928662df898493db004c008800f13d2346450c405993aa016450089d113d227b42e389c90dfe3f6a4f6c7f7068a004c008800f004226344f68031005e1be4336869e93ab004c008800f12fa27547f189449b3700c4016861319a715ec2cf4c358c621ff441285d307ea047c1d149d593a20d140098011001e0dcc61a802113aa334c3f049d586e600b401589d5023130d640683d10056004401782c51faa30d411986e70836086261ac85b186927564c48b95101a0f444e8834505963f0c00780eb06420fd41d1818f020920364e8805913aa20347e68fe71392004c008800f12da25f47eb8d9a9fb70dcc7ea4d9b8022003c0098ff912920d14500840d05a600b4015898306e63f6c50087ff1a5626bc6e68f571b353f9e0098011001e25b47f1c5c713d13f3600780110026) (q (ReplayFast.packedGroup 6 0x17cc2f581610a4218a285bc19d1ab942d6106833493f706bc048816313f542ce0b483f2a16310d47e250af80a2005c00c801512f942b626590ab89c2138c28d84b6a1533b4c54b50a7832a2f72852c0410479428e020823aa1430a8c53a509f8b862a0283cc5c3151129d60288a74a03f1c7c3b28b109f67385440344ab8cf212aa7b8c34720f1188e028815d00c5187e30f805f0c453c6e3de901e8057009c0154f09806e3eca756c7fb1e3513b63fd8f08895713b42554a15891a28524f7c9ef1d5939061be8e409b6b1ffc6da4f478ffe3d1a3a1c7fb1ee11b6e3a186da9edf1fec7b74f2f90023cba6fac54f1be932463fd8c909c1f19dc7074dcd8ffe37326dbc7ff1b6d415e33d9056990b1dd46424fe986b63fa24afc47b12bd25d61728974a1371f447d341c584b60712774c29b1dd13fc60ea8ff0a043072c8104ea789c214fc2724e9180a2005c00a8019128137e60288017002a00644c04cc19982359e02880150032005c4fa4d6384222cfa6acc0d3017931ae0288c6a94eb005c7534a698faa0d9462d4a6587a2206a313c7b510410e562068e3c80a301445348a651ace29d431383949aab0efc6a1c3411a8534763ec82e5085e0cd268bc7f7197d1aae3558d04901b1fec1da880c9a0318dc6474cb381be0db41894c91876a2022633c367061d304e201900497b31b746fc4a7d90ba3a4253cc7d110a639aa028cd6300a229f43e8909a94e30de46584a61891e37ba52ecc6709b92966129871494ab082419a4a4d87ee3402524c36d01be1e1a142c44d08a60a141584a458eca2154480c41f10851f8e16583228f63212c3f541b78cca06dc34545098fae1dac65944958aaa1d64609405180a2358a194c4990d11025616587e28127007407140519a3a29646ac805114aa29946c38a5d06ee16f4522408f9aa2208a03cc6051a3501de33086b280a301446b38a7514ba345c6ac8a5880eb0b74284405180a232446b140538e46221a028ca4d14ca014404a8093011e01dc03a805300f2125453883290ea2359c53a86fd0f621eb442b871d14f22f64524836f0476355410c8d531b2629845ef85830b0224026c9c5fb14da32b468d4bd988062f644d08d029aab024c047823d039208ea5d9c23d047607240fc4a6d8c622eca194ca651aaa12545388a4d08060ca453688230fee29e442b8ca494db125453886fd149a100c4d78a6d17b2306c5244bd99a562f6452e4bf78dfa306a5ecc093011e0d041659005179a07ec5228379047529b653287d314ba2fdc6c94495949a100c5328095011e427c850849514ea1f4c52e8a6d0c6a2f6441444958f0a100c5328445103e1f7c1a48b6d0db221944c48995182e220c66a882914f2125440b881b0e3a0eac609865b08994286532875314da1f4c6aa509fa136358a84ec2190465426e53287010fe20de452285bd14b9426616f87cea12f0efc84ac2cb0601424e3018601174d28562568a14a1231e0c38a508f87864236306880aa1170d943f84daf855636ba844c727055a1e32664c7d91991421e36e87eca10b2fd422050838b021f3a840c35b1a1d22262c18888a0ff1fec1d788088a5f14bc29d878aa0f3100c5e6507789f617aa5b9c6e116e5124e24984caa0d309842254d89867a089c19b4d81827a0e9a69bc7cb0f860d6c19b4c1f877e0c02528c92d0ab5257638f90790d1101460288d6280ab349c35840518ce61f24194805514b21664246866d14d20144538859b017e126483b865f012a023c03b807500f229b4369867b1202034c06c8a451e26257453e906914a22f664d78d271b12265a4aec8531096295453c834d0e3e0efc344895d17aa307c4d183010f722e22028d07714ca214453e885710ba1f24194805514b2166c3e186fb0fe20cfc69b8bd91b02014269bc05517ee2962028ca790fee295403b807500a6014403c80ad01a603645228f1307e6068c1df8b871a6e41f6500844c80ab01542c2866d1a6a0254047870109c934d624684b694a334d441087ff20fa2942834d06914b941f633d867912021f2c3e4807700ea01e441088290ffa0fd4530813d1ada17c283dc13d0be141e65ea89a3100d41de3e18bbaa0eb24a44758bcc974315bc7288bfe816f02dc5d050738af61f3a838c4130eb620a2837c37302353bc62be8ef0a0db047408d80ab020941ae3ed87cea0d318d4532506781be166a832c68d0f7a0c0a831c4e31f521392830c4cb0926123c38944ab8e7212ac389854d092d417e1d78ab4a0bb0b143d5502d8dc240b282dc3e5172541661eb82df0741344e3eb8d1293e31efc4f8505784a61c62826c313061e05a4826505585be0c3c829c3d307aa018a828c2e10ce2413e189830f0d3a1a7c0b48523209b09ec031504b886209443be88490f861c52824c25107420a9438a5047850a3de2822c6eb18350ee6403880b0e4a0ee444350438f8e0e8c1d4816d04da018a396c6810e59410645f89b2a07f14940b680629d6315d4758503d85be3eda81dc3d9103140e640d881707b6317281bcb9307d2206a81ac20f0d9140ce4298c36a063293400b8015003225fa817c85b058a1eca143c823189e05e41438b7e9aa70b8c33987c705c227d416f8def0a32122424786c71aa640b6373874ea04b00a40138690a03f273416a8870972f1a045cb4fc78af63f1c6744945948a) (ReplayFast.packedGroup 6 0xcf46d68aba829f2c4436c91770f9a37c458a8ffd15ca2dbc4c88d7318aa15ec5848a1f13be15fc3e2814f07420ea41d583db07b2047c0318e2f028236ac42481710ea22c2c3c5878d055a0aac71984af034217f40ac80bf0b41053e58886d922ee1f346f88b151ffa2b945b78995110626245ca89911ae6262c4878c5f12ae41a42bf857d130a296c50f89df07ea10bc21984311576005c294865707560f6c1eb83d9089a112c0318aa3055a13fc16583010642053c0ba8fec8caf10c42bf857d130a10cc00b8529085e2aec1fa8b110db21f347fe8ae520d215ec5848a5b143e277c2b287c91fae0e9c40d811f028220d40a38be31616139c32b87b91a162eac18f46578bae17642fc86570c66441c3c84df1a2ee2dbc4c58c2b12ae15fc2be89850af62c243e687f91be22c4436c871f1012201c1d585f5074e0e840c8814102ba107c5728b8915460c540ed8691093216826f8cb090ff21f348bc87710ee6407c00b8809086637c28bccb090f921c5438e8dd3161545de2bf857d04a626128b6c84d20712dbe83487c50f9245b4368916f161e45cc3648b6f161a2db43b18b1096df45b436887c90afa15fc5b78984a2eb07a434f5173a2de2c3c2bf857d041626128b8c25303b145be368857f0afa26143e486d5161a2dbe0f48b6ea2db1f84834d16d15760d148348aa2a2db0cfc2bf857d130a1f343e2916d15460d3c572820908320cd28b6c33f0afe15f44c287cd0f8a082419c8fbb01be4552834c33f06920d2c5728a89079640f23b0c823189e1d827fcc26720d127161318ff881771664257859b0c4602ec252894901ba041c08f8a9d028604fc6ec843d0106020433d8b930492207438a83ab07c61d4454f916d155e215c42587831566361c5dc89c5135a23dc6db516d8fbe28228b5c14100c606441ec8247074145a65c9881c817702ec82d5167873a449a8b2c7670ed20052608c5c91452304282dc0d30b350146028905aa07f014481f504380a2410a826c051209941560289054a073014481c505180a24142007c051001d3ec60288fb09f3701447cd4c3980a230e2777c0511ddd38a60288e289ceb014473a48ff80a223fa621c051188510f6028843c9d8b01447624e7380a239ca709c0511c2539660288e589ce301447384e0780a2381a71ac0511c6937f60288dfc802f014400b401580a2005200cc051003136ae0288daa8e8b01443a24dc380a2370a715c0511c55339e0288ce698bb014462e4c3180a230c2665c051199530760288c1c999f01446674baf80a22eba5eec05117b9018e02880628b6301442d84b9380a22e4a5d1c05117453f5e1d38fd70741458e00d81cb074e3f5e0c88fd6970715ac2b68b82a2c31b540ef8beb04ce0bfa8afc6e50eda131c365515d80a229d400a8019002e00fc365515b8cc21b5434451598e621c5a8abc0510c2a184403151558f9a15f42bf831303ce00ea8a9c34f16e93ffe166834f1ffe2dd28a8c0df17cd453e13b81f8a29b09e418a4eff80a2006477f4d9780a219243258d96a2971f248a4c5230a4a167a827c05103ea413a8a3cb4908062bba8a2c7c30f8a447a606c349181a1f82829c05120a52f9e0288fb706262f9c13b914382da0fc28a0c27b04f20c5a7eaca0120fd14ee5c587531ef6373429d840d05a61ffc71e81831fa944fe0288b930e2944f602883db07b20e440318baf09e617ba853c0510fb60ce436690a70d91371e6e3878aa27705848664e2d833238b278dc7b91e3544e641491379a5201da89ac6110be144ce2018828a26344c45a787f9164944c63fb87fd164544be5a387f71691342e3da86d91a1544b638c8713053e095249ec051002e005400c893ca2531c4c8948716a2571f0c41d871297370d245cd51298cf6449e14e8254a24b014430b86191f6238a281bc051206e205a891c16b0621448602888591ce544261ba90df1b1e2ab45598d87155644243e187c515461c043fa8859154e2ac40ab8aa91ed6447e02884b316c21a6c34f8a2d0a4a09e4031510986ea361c5558d8f1566437c55687ef18b621648844d8f8fa2363a88ec545091e13f288dc7d30dd61b2288cc2ed05d6252288bc781109143360c790cca22b17cc889c39d0e314446152829d0e29443e0cc81910bd9443609a83a6a1471bfc851510b808241b2884caa902ae2ac2883c2ad1fd944160ff81e0a2070f04156844a9fdb221c4458893118626647f64c0d932a220c4c48b95131623dc61587fb075e0b4c61f907f1ede38f41c483870a1e053444389d1037e3032880c771108143fe02084dca1fb08fc13e50fb8a8e1c4a87cc195017943de1bc8786a1eb26b45c550f3881a0b4c19350f181ee01ea6a7c7f71a9d43be3fb8d1b195a32f2876c157155943ae0528126a1d3082c11c50e7925226b441550e5a0fe438e6568f46a1c3305c48588251042173c14985350ec1437e1ba87f2a1bb2a741698a9a99eb0d0467a50db95da2ba45778aeb15c62b9433086050e3e43662b390d79f96201a86ac1950871434e2f985eb02c204fa868c05d0c51433e56d871f15ad4336059813ea1972a7c54d8a7f153a43261a383f71e2d431e02880151f35430e8618afea18b198469250c39652170c54850c19c2a2bec2ff8b18a17f13442698526a17b42ec2f985eb02c2147431450bb8a7a144c0d850b987de))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc51e8abb084a332419a83371086084c0cb8771002d28f619f857f0afa26143e6834506962a8c54480df16d116562ca89c1867e0ab458a814f15a215fc2be89850af62c243e68b0b0bf630446b483ab15461e760f3830e8b2b085c1568b150af62c240a78ad10afe15f44c287c50f9216545888855161617ec6088dd31ad20eac38e8aa30f3a109c21480170ee243ec805479d8e3a215442288430a9e1dcc80f8017161a06340f784710f3a1a722cac2ad162a15ec584814f15a220042bf857d130a1f343e48b0b0bf630446e98d69131a0eac38e8aa3161a07bc35085950629263e1fb8c0c8db715fc2be89850db22c340f4898e842f085c5728381055a2c540a78ad1075e1f7c2bd8b091616219c608853b1af5085e5728381055a2c540a78ad1075e15fc2be89850af62c243e287c9161630444d08c55042e2c3c8b787e0842f1a9410b8e471081085e36d864f010a1dfc2a588430d9e085c21c46db8d4a066472388428a771f143e486d122de45cc4e08b0e870315fc2be8985069e2a8c0f38e2e849f093c00b42ad8f9a0e041568ae50a760f846f8453b855a2b941c0857b029e15fc2be89850f9a1f143e48aa30a760d441a28a8915760d741048cd903b239d41248da908b636ac40e8a3d172514ee0a78ad1055a2b945b786db161a15ec584857f0afa26143e687c50aca14ec58b8657909e39d229dcaa3059a2c4436c8801036a296c50f87e1131626244948c17172a198429d8b0f1576082c24accd916160fd461242ad87021b6c5868b6f16221b642bd8b09029e2b44400857f0afa26143e687c9092a2c5c63a8aa3059a0d3c1d682ad0cae08fc0ec4c75829e2b4424a8b1707021b6c5868b6f16221b6471787e11312305c7ab8f46892b0e0436d8b0d16de2c442bd8b09029e2b44400857f0afa12545518c751c5f1f3476e4c758afa15fc0a78ad10af62c2440086db161a2dbc5888381092a2a8c36c89850fc2262c4c488f7172a31d471783f71c2538be0fd8e3d1c27082455d4c7595a21f3463a83ab1be3384c18a859322d131d62bf857d130a1f243e681d9047e15ec58488010f8a31d41c382d315760d5c18980df1f7531d61fa83f715760d5c19a44958db226143e285650f920b341a78e4b0fc2262c4948661161e391c1d8c6ed0d910e0636d8b0d16de2c440a78ad103b637c4551838115ca0d3c5cf8c5f13162db21c0c57f0afa26141c081e51b550e066f88aa303b61b6c5868b6f16221b642bd8b09029e2b444008a5b143e277c2b28e2f18ea207440d871d109e2c2c71f8b17092a1f844c5898918be243c60b8d951e5e30941d883811f2131d655181db161a1b641d58c749c5f053c5688df1154615fc2be89850392076c36d8b0d16de2c4436c857b161220043e687c50f920cfc1a28abb19b238bc22b8e749c5f109458b83f5103a1c745858c25135e36445f58b0f0dda429a6f8c57f0afa079c4c24b6f8e6230c457286db161a15ec584814f15a220042bf857d130a1f342b287c916de36ac2c98b0b1c5e2a8c1a78df1162e341c136827703b245cc725c2cd0fc2262c1058e4a9be320041fe8c251be226ba717c7cd03d60f9c18a4b6f98622b9436d8b0d0af62c240a78ad1100215fc2be89850f9a1594484881d162e0eac1fe8b0b184a26bc4da88e311062dbc6f88aa31c5e3b7619f83530626037c5444e2f96160ff478a844d151206745244df198aa238c166834f173e3f344504b6f83b6079c5cf8aa28db715fc2be898503d21cdc3e48f8a8caf0ff476e42ad869e07ec1fe87e10412262455d8b952009053e5b78989182e053c1564591874e06440a0414f8afe15f44c287cd0db637840a78b0d0b22195c3e6857b0afe15f44c286db1ffa018c5b7898b18be26241fa842f083e2aec5728df103b607bc8b18aa322da350c1df8b149be32e542bf857d130a1f343e482531be1384e3e680e1062937c61d381d902ba07ec83446db8756053c58685910cae2dbc4c58c2b0afe15f42bd8b090f921b6c1ed8b150ff2202c2fd8b0a8db726143a28df08caf15fc2be89850af61f343e287c900be018436d8e13161e076c0e481cb03de45bc7f68aa3075636b455d842f067a40541d44591829e2c345b78989172a262c615857f0afa26142bd8b090f9a1f2432b8591162a1fe40f48e2f0e3a20241d58ffd0e72018c12981d907420e9c4ba81fb07ea107c0ae8abb15ca41a618a900515453ff602e82471fdb0e841d38433028138be2bd857f0afa26140a78b0d0cae07a43e486a1096a37c6129871520ae1dec27e4d0b879e0f340314591829e2c342bf857d130a07a439b87c90d4212d42c88ce7903a2eae1ed8b7187b2018a4c7c7c916e1195e58b857b16121ff4588814f161a2dbc4c48c170afe15f44c287cd0f8a1f24129865707ea208c3a8875317c61c545878739223a082c3674657930a094c1d083a91b860eac0af81411dde020c040818f20ae1e0c815898f0d421a6c55d81db03de1b446d68aa2829f053c5b78989182e0ab658b857b16121ff42bf857d130a1f343e48b0b1c7e309441083f50ea238d20a7cdf1162a053c0acc84d22da339c1ec8daa829f37c458a917716de264413f857f0afa26142bd87cd0f8a1f2458886d9029e1c7438a90570ea21df43bd8e4719ae005c03b883503f60e841d4905903b20eac0c78aa303b6) (q (ReplayFast.packedGroup 6 0x5450e51e78af647242f651e39c2627f41528b7923c601f28f2cb37169a46e65a591b9167d478e2bd905b0e0228324fec3ef235a47844fe91bd0bd637d42a78d3500c244a24fec3ef13fa00642f884b70f92018489651e1854a38ec89449f993f225b28efc0150a8e41ee2c1907aa3bb2d348e587e0a3b7125469dc2e31a75476656c875315b5475e24a8314a3ab2b7455782cd0711474e16683ad0711474608a832d0239473e0428438a39b0b7418951cb95960d1455951c9a356166a07fc0b301fd471e1b68310a38b005401051c396ce2b1c1a08af096cf2d6c5b351c185ba33128dfc6490bd646f62c0858300fd27f600c801513fa12da8d5c0ad235523ee47d87c0a33b1a2448f8bd5233a268c83f51bb8b02160c03e51b982ae2d128dacb050b6e2c5279fcaeb077e2aa2709ce131e7e46dc8da8016a36f06640c88ce8a36b19ec888517d8b8e2a6279fce131e7e45f43388697235e46d412987150dbe1bc43c151b585d60a8412681d8a35f10c42198016a2fb45f479f4325864a1f8279fc01f003646bc3e48693096e0fbc02f8f3f0bd546be8d786f516a146ce6c287ff15bd46c6412882323261d4c8ca51af9c260fbc8d68017054a1c4a8d6c199032217ba8c7c437086a005a709d18f0af619ec27c87131c2617aa8d5c15d027d36ee2a38dba99370b3464d40e78232046c0b180e6a3532ca456c8aed15563cd454851a795b62bbc5568b2b1da62a4a78ec5671e3a2c2a8d2cb010ace2c428d1c7d9084a1d828c7d18f0d2e19c47ae8b50a343307440e519f892a0d54187519d95a2159c567518fa31e020c1f7801b003e12dc02f813f00c217bc2a79128a3370da47db479d86de1e728ccc36f061d465e5a78b150c6a2cba8c1d183161946565948635161d464e5a48b110c6a2caa8c8c67717bd463e27c9056a31b2c4c31a8b2ca3170afc13e518996ae2cda8c3c81d102e0f444325185841207628c1c635164d4606187831506da03926ebd1812306375c54351838b6a16e45465181961641e457b517f8a2a415a8bec3ef20ad45ee5c3880715c61814574517987b6018a8bbc13502d20e9a809d013127d45ce03184f31bf945be16f87150e6638ac8b6d0532219458e0c780b30209305636a8077182a1f8283bc5b7162d102e2c09076881310242058b7ea20f07d41b383169c5f005c71750fb858a1b9c11d50e987ce1d2440c402f85be00ba85ac7670ed2431a849c063092a1902834c1e721d1408e3e58312a03f07c418b4e79824239e280ac0dd102605ba7fec66b0dbe447a7fccf8307113fb6173807a9fc7221c45881269f9b206c1f28c389f77068c1df8b8905093e4621a84370031038e2ce8a2d01c52e3637684c517193e2e15d82329f1303ec1994f7b89f61c4a78fc3bf08993c5685086cc96e719ac5b94edd88320e8a725d0a72101391e27385ce9c5f005400c89509c27153c0cc82a5002d37c63b6876f218d3366461888a999313ec8964c75802a00fa636c019002a005c4c24c2588ee13aa606c86710892dbe11d823904e20b1a51ec77b1091270616e835721691e966158dd28ec3219c4204747885e212236dcc6d0cb907360e881cd046d1ab61ba846d08de0afc0b3806283af1c5c38981d704a9190e21488428c83036c188459584221f6c19c453b8f4a1e8413e449587be0f74031426184c217b2143c57b19d209862f5813509e6018a0e0c7f708061ab433381c082a30efc3fb8907134226bc7f1844d1a0633ac130828702a23c7a1c0c99d1dd10d4e1ec8e2686971c041b187f0864b0c94542834915010c961a9834b156d0ab67dd82090079085e37d8c2683830efc1a082cb104626bc4d689b511c634ac6158883063e0c846758b87201e0c040e081550a1e0c92109c81b102e1d1c7d8418390b239d20a7c3810b2a26544418989182e262c6158213162e0ab458a814f15a215fc2be89850af62c2452d8a1f13be085c5728183092a103470944958af62c240a78ad104262c5c2ca8989182e200429d421790020ebc1fe8c3f20fe113422586010c063fe45d38286830716544c48b95182e262c10b8213162e15ec584814f15a2200452d8a1f0f9a1f142b28641092a2aec169840d03060c7c71189290d5a1d8224ac5951312305c1098b170af62c240a78ad110021f343e284948c832c5c4118b8b07ea336455d459587021f8410b8b1122de2c3c3e491730f8a1b44602438187020fd41098b170af62c240a78ad1100227044cd8c170a7730945854381947a2aec19f857f0afa26143e687c514a9085e1098b17055a2c540a78ad10af62c2452d8a1f13be1b6c29d87e10702085c572453b9002262c4c48c2b182e3dec29d85950eb21904410459588223dbc4008f8911260ee229dc989182e3dec4c58c2b1ede20044128c4f0c86224c5bf90930771085e1098b17055a2c542bd8b09029e2b442bf857d130a1f343e2833f147a2aec10b833507ea108c21080170a762a8c2768b0a8a771f143e6833507ea15fc7dd8213162e0ab458a857b1612053c56888010afa26143e48fb701be0eac18981ef161a055c38f8b0f1012266c60b84c72046208a10bca3d157615fc2be82091309084e2bf857d130a1f343e282170b2a268462a821316221b6c3f0833f147a2aec2128a54842716544d08c550a761f8410b88550afe15f44c287cd0f8a) (ReplayFast.packedGroup 6 0x3cac127912c81ff03fc7cd4b7b96f6324207fc20d066a0cf41b080fea44b07c418752239582055c56251fd95da47f4579922182ae2bba90fcc91154d4876580815715fd486e1368314a433034c5065217959a100c55a5215876a0e2a909c67b049e1c52908c67b04921c62907d20d0b35481e0978139240e018a906c5eb240217c2905c5ed23ce188c05692079da201ea86ed1ab062936666cc90dca407103455c5201832646aa4f8cbef172a27c435b4f9b802a3e6c53a833ca3ff2cb454a85c316052d6e5ad91c3153547f656b83fd15d547e656f83fd15e547be3098562a373005409f50cba1962a9a889c62b0be541ae1b58310a0331a4c34b8f5c810f1c04043453b85ca0cb63ea87ce810f021c29d848d0912160438c911116f20e742f9819906593d065608345155135ae172906a913b092c38c453b810e14ec8f79157113a1bfc6b586930dc247aa6b5c53b23de227430985210dfe217c8ab8597010e126436884d70dda35ac20e8419079a0afc12591eb04fa1f2c11783a708ea458c08c90189ad7184c8ab86150af6444c8fc91eb0cf6197c3e58d6b0882065409d92009ad70fd404082a51c7601f40d785e3017a03ac0818787067e35ac8ee87e1237135ae4c5898912ae305c5ca8d6b23621ee43fb8f409ad72cec5a48d6b169d444e30a842d222546e68dc8b36a3f30b7c829903104d607ac1d3813b027a01f42204bc58fb62f128fbc7cb0cf6480285ad0c7216a13e438b489da3de12cc44e51f3962a2ac45648095152d227629d91ef010e107c30a8433035e455c30985970a42126426784d709aa22741179202913b10bc219841f08621b4481891f30dfe1bb4125889d043222ec00a90c7215e04548fb896c917719243bd88baa3ef1f2c32f837b064a08cc4c5902712ae0e9c09e893f1ad628d28f9c4330862092c44e87150ef647da818c2df206147be29d86f90ac547ae888824b0e2a1c6427c8782a3c301fc3c151cd975e0f64762519f8bba1c4c2a78782907f177441f8712810f1be4043510795ba35a45574f0d861e0c5c17180e49a230bbc6888c3b987600524fec58113f9384e3e7865105c601ea67ec7d919f927f600e84fb13f9332e42c8cca97cf0d5c8e6493d892a441a35ec2a5108116de16e919e887f076403e44218b8a16dc54440878a7610840cc85dd23c2021c5bc832d8a9e0062043c53b084217748f08199087e455c44e85970c2a177c2ed84990da2135c26a80870d7a194c2218db10a9e47bc38b80bd204209a4196832f04651af630981990bea20fc3248885002a24f4857865f127e00843fd895c810f066444e86fb010e194c2218db123de02f407c8a0c810f066441b883f0c923e3c0438438887f14842b18d35003e37d400c44218a761484267849909ae13548fc857b0c2a165c8ab84a523d61bfc2108701087e06548f9443f8676184c8ab857b0bea0fd43688443054a4444768865f0f9619cc8ff837317ce384c7408d85087e2b5c4ae8ada887f36147438a091e1a46c2210c43f0e02108221fc083010247f4173867b1da21af43e7442188420a9421f889d1fc2005427c85f306b6433408c8a0c9c272d348d98e12913b092400b867b1139108690384212225480e08e8a0ca3ff480c22151fd832a064403d82e9017947ae29d91f9094a455c309859709aa135c26785f509321b4437f91eb0852109c90486e923fe1dec00b91fca413481c3bd801723ed481e45d8ed123ef00547f051eba2ae184c30a91eb0e0247da901d11123c201f408187cb0bc602f28fbd1570c2615ec4339203054a47da902c3b5075e2a7a901ced110821f0c3e3912b2222178c21c90d5240302f403d51eb8bea1b4421b843523d61ba48ff877b231e47f28ffc8bb1da247f68578015127a3a44010893f23f71fec330895ca3f30fbc2b1801d0b0227f28fbc43921aa47ce0c581151419474656b8c3f15d5021e21b8435231e06bc00a887b1dfe474404351f1892a0c428f7c2e705d201fa740ce81165d27f64fe85f2a3d710dc2129113835e47445064e13966e2d2c4ae8b4493fb05840c8813e8a7714ec25989fc8d7b1af43c149fd8a761a4c88889fd1c26444c0cc91df0dea129c4fc5113a3de14ea818d053062914ee8f59113236e27f429d903123be384c252807f0ca547ae88991b713fa14ec81891df1c2620fc3248b7923d540c629d9113236e27f404284310ca514ee88991b713fa384c2058889050e33a403e893f00fe092c1c8881d215e14ec4a890310e2a19cc74881570dfe0082818c07d00fe47d4757ca1d1dfd14ee70989fd1112102c03e807f236e33a41c8881d215e00fc1cd8287049600f42bd85eb09321b44217841f190a40c44c08e910cc247c43e1870b108214ec5ea89911d5e3df61a487e08a771b447be868d0e3e076c29d8020a3e315ec38a883b0f9d444e4fe8e1307de46b483d911323e247cc41f854f003201fc4fc91f58df61ba43c151f38e261c5c3e4839d0be147c61528b7900f9444e2f585ef0f92444a4fec9fd096627f434991111c2647c46fa86f50332005400c89f8a3e327f48f7c6932222384c20586f523c627e48f6c58311da00528f1c19100f6160c2f649fda3c6384c4fe91b70af6479c8f6801523923f1a8f6ce1313fa47b42528db0a3db384c4fe91b723c615ec5c88019002a47ae757801923d3))) (q (ReplayFast.packedGroup 6 0x8be1048335045e0762943cb950fc525fe3ec80fe866700ec01e833f068a0ccc4bf528582760ea2941c5e900220984940c3d9103949fe17687cea4eb152c2a786cea4bf091c0ec45e98e0217a28a3d1471589389e5768403158527e692f8b008bd315ec2c189f90022021c82b87cd0bd235ba34bc011010e0b7c34b8e270a42165c8ab90531be640c28cdc2df0796466a713c08700221a5c2bd859b01c20b7c25790531c4e018a34bc011010e49d434b8562a4eb0044043927520f6415c7b6c9831eda25ea93ec7f7127149ee82b807f24f31c4c8668782a4ef17bc939c3970e311a5e34b82df0962414c939527585be14541f790530d2e49ce1d08d572062092c31152718b6a2c3a937cee90e2936fe0428dbe917722ec2f5526d80fa01fc03d8e2ea4d7055c56b52699b921c4a933cd2d064d356e8668fbd1ab5483e2bd920ea4cb2cbc931cb150b7a2a5a930caed07ee2b0a008c7010021487690e8afe9183230458a525f968e1814595521da43a2d021b2c365066d49763098b50a1c7438c61f525b9b0a202a92ccd85101648145708a9d1fba2b327cccf9915c5495e4059205153a33ac566520ba40a482c54e525585c20b8c4b64ed98ffe3d1c76c8820a4a729d48638332a4a332445554c67892a319a059c0b300753b867708ae0a49f1f14795524d95be2b543028acea4972b641fe8aeca49346345a64ee59dca2c1a923d0af104147262bd91c8a48b03742cd4fbd89f23ef215bc245056e09f2921cab3069e2bd276cced915dd490616e8357061d48fe6e485ea887f1c54850843f0f0548f61c38dbd82fa04a2210d1ff084236f24a3c38b128e0e2291dc70f049217bc91cc12f00c548563fd9214a45f2b444608d68a44f005409992199c26018a905c3bf1599272e60089ca80231be40084f9b81da2a327adc1ab022923067ad8b0a88e311b423883731181004691680109c1f33640f04981a45e2ae2472c2d3158d02ee6b38e0f13e9004600891ef0dfe260479584f3103a307440b8865002247bc4c08f2b07de3adc05f881709e620741d584d7183a3ec42678171010e1b4432592270bda482c0c3818f02723c943a8870b105a01ec05d811b0f9e06d419f8361059221bc4fb8a7315ba2cdc59f8b13158e2bc4330830111ca237c13f8b950d661ac467a8201146b03bc784486f90de1f824c0c01123de1bfc0438f9b16a220742578eb7102e479c1d591a11f6202fc8d5816910ca0fac7e3882f106609b4909913f0f9602ac6c48d99130248644b64981a43228d44c0894112fe25248a9834910dd02ae055803aa45f0fdc5714f9b802247bc04388e71f36479c26792270ca50046008922d8af62d4290ec605165116fe6ec8aa30b7e29fa8fecafd243a2c12866c713053e1c626ecc34506a22a02127cad717162b02008c6ff0dda00441278dd923fa020c040819703261e0c8668db1245a1f2c6ac8a0ca45b467c90cd2190b354336257867b1da2467c03190cd0b3547f637f86ed0022093c6ec84990da23724329808509f21c4c38b865f0f9619ec81082551b6209b48fe8597241947f68f28e811b0a18ac2cd83150bea177c05e8e87141a462450480f912ba48bc56d8ac5135a3732857d0af0ea62b146e68adaa15f2b646e68ac2a02707941194e2f802a42bc7488017202638ba8f4c24523fa01f26ecc563096e0fbc02f8061117717c47958dd9003637243298717010a095226ac015246d093e37686ff099e004432584d5117612643688b51245a093c3e5923922ae1774709921123d148e636884990dfe1bb400884cf09aa22ec5a8922d049e1f2c257864b0b36433405780631c2648de00b8a1ca45b192c56e8b371b2e2d2c59f8b4523f61df4330871f0bea484c344859b12da2f5406c89a310733244557424f8022133c26a88bb16a2192c12791571072177433d91e924131df471d424f899e135445d80110c962d44257859b219a018c506905b143a19ec12781e5002e47f610381d890bf005442f50cd81ba283242fd0af1d22005c49f80210e3e456a008c6ff0dda004485c84af09ae021c24c86d1241217d430a859722ae217c91682e105c63f8242fd1e51d02361442f8e87141a4624504922f131626b43f091b1067e0d141a781190f0e47f48668189057e17cc23684f904ee431c119820d246b2afc2dd8abaa46707940ec5231822a04641b981aea41317ac27c859b23ce482c837c0810f05004637f86ed2172135426784d7010e1264368906f0bea18542cb915723f600443e187c70fb2384c904922d1d0247ec5069189141248bc4c587e1067e470c0d48786a45f255c61591b91ad21c7c8ad8ad8a45b07c4189836d141948ae407880b0ff6433a8dccadb1ad22ab2709c77d048a1c52008c8bb10921df4008867b0e1617cc8dc80b9827201ea008c84510ce21243be88bb0f9e384c7f6801100f602d405c819b035228328fdcadd166e2d2c59f91fb16893fb615f81d503ca074413e8461046534461748fec8023431c850801700223442709ce13241148a638f8c90a0df17b42f586ff217212bc26b80870b36479c9058623015a061c0c7870f0e1601ec0f2906f0f8e0764113811b141941be0c781871c262114792906f10cd489e9138ded8fae37b2913c67311ce344c3258833190a1f5c38a829b1acd3e6e33988e70ac612dc1f780610e32) (q (ReplayFast.packedGroup 6 0x2caa7c5c2071f150ab62c0858305594c3e4c38232a6174c2c986cb290b762c3a985d30d26162cba986c15716564c2e2dd9304a6132a0c5428c3f152d4c1e580815716094c16588815716293da62bd8f68a607027c0665301a282004297fc733259d3d965988f651699497e175925ea5fb38ac96e52fb85d60e9a960c1350be2151c9604ec783323b1a960d2c107454be614e83a29a1b17ac68685eea5ef184c652487b803221ea97ace2b0ed238ea979c36703e208ca978c8a10ace2c4a977c3d9049622743e583a6a5db0eb41a7844aa5d72b441668aa2a5d32b541668aa694ab0b9c52a4f7b9c6a15ec7bd896d0e6a38ac27d91571f594b9e68592a69cff07744a343b7876e39fa972c6070e52346a147c077051e208a971c3d303e20b7c18743b78e560edc70552e1900e324492652df8a16221a96ec67b1bc24b7400b4cc9803e19e466452dd8ed2484a96dc57b0b314b6656a8d69154d4b5e2b285eca5ab0794124827ca5a719e427d899ca5a32b6461f8aeca59f13cc82b50f9930618144bd4fe185da3f8487c8014a59b45b42798718a247448c03152cb826a17ca8b6c2df22da018a964c1770cb93dee71a896d0cf23dea71ac67b05d638d2963d05712fe13cc68552c585da3f82961c75d097a1ac2960c41b083a3bfa95fd157050d4af60108598a577455c95cc57b256f03842cd52b580424a4a959c2df20a64a9a958c73309e6158425786110a4d0b6e16d8f088a5b14b43585179a54e0d4c8bc52af9f62207273fc7431cfd4ab6495855aa54f0e8c1d08135254d244e3ff8912a5571cac1e08e0a933f19e44cf52a98fee18dc31c8b7f174e18241e1880aa54f092c03152a5806e00d435b52a3975e0982950c4f30a4d42361e3908c9a671b4424c8d33002116ae29b85ab08fe12fa94fc91909414a7694e81f7175e3c8294ec2770e6e19b40f78fb109e644b294dcbaf10394a66306860b110d4a5e2f981611ddd4a5607c803aa5272d445b58a0ca523199c3584b6b8af62daa947caa1068a2ae267dc8f9135e0e1c411823f19f54a364598f02a5170ed41668386a51313fc0315283876a338a93ecd0b1db949ce1a28ac8a3bf473489787f716822b245798753226547364128821228e1d4c713426f879a09bc1d04edd85ca3b724a4c949169944668ab8ce8a203477c44450dd8c924402868c39b09ea17ca2b1c66d04ee47ac2b18f20a127473440b509187b22eba821c42d0856005a6c0c2ed1b0140a627d84970e26153493c4fe5a0ae094c0ec84f90e2a0a8c3c14cc7998e208a7f0c13d11123e8c1d185f322ae05b428b862886d30da48494eff802a3bfa7dec7691fc9378627c87670e2534d67d19156976309dc8ab45db80c2434225bc87111a10e5e13b83f2810f160400c813b0be500863768011872e021c7de801117620082008c01116a1008600886f907de008429084b70b020e5c7de85f30c32007469a8de1027e020c93c80110df20fbc0108521096e3ef45d78d35173a09b42ed4de180221be41f780210a423ef46f08bae9f7b008429080110df212dc2c083972171378669a889c94332bc41df8aae8d27376c77040118e0200841cb8521010e1a4c50c84a50022455c7de87cb0cf63e8c09e8fe094331a4c50c876516f128663498087072e28643e180210a4237848ab4fbd8c26455c125889d0bc6410c2f48c0c8d27008404386ff0d2612947de8010a033081c9194fbd8c26455c2b187cb0cf63e8c09e926c8d271bfc0109157010e1a4c25680110ac7227412585e309f2158c7d190910749378600890430bc622726d2c24b22ad17a668583a4872f36943258649004217742908de1072e34d42f484b6872f40641cb4de19b4a00848ab864b0c92021c2ef85dd1bc2004490480189bc33e8c3e5889c9b4b36941cb80210a423ef46df8de11a6a1ba48cf4de18042455c25280210bbe021c6f04fbd9b4a0e5c01085dd0d261b749344de18022158c7d182ed1b61369637d8397872e2d422edcda510310e5e25283968ac70bac12383a8872f008404380110bba0e5c3e587190496455c5a843978a42177c82185db07520e5c12591570ac501d63ea80749b3b2afc3028ab89adb2c0458885b915252dc681490dc8043008424684890d2d254640e84a916e12526563840315e1250610682a690bf15042a787ae8d2f16047958fbd0bd3433400c443f96562c442da8b00872f1a4c3e743338fa221446ce40218e021bb42f480110d2e021c24c86d1087e1be46f086ff223225446b6907b0be23cac4b6894900fa2504010807f072e0ccc5ba871713161e0c4ab8833102e217a4a8cd6f0a2a2eac6f0895112ca3f8288cc087002210fc6f0911920f63f8288cc087002210fc6f085e707460bb47f04de1a0ae179c5b34d6d8f96179c6b6497f85d637824a8cd6f0bce2d9c7de862b21220ea4125825100c605a44a8897f23bd25464b68949128200844a8897d06661d4c93e509185da0e4c03e9090a09705a405e4e919d7a018a6b7d2730be12d9e1758d6e92ff065c05e49658c960bb409e8fef23bd10fe37685e900221a5c0438499111217ac2f68261250613e409d824b0df21bfc21f83a105d644644b6807d128200841998964887f092c09d888917960f3413b897f087e19ec936497f8276412c00b8eff1d223c4c4bf802116ce259642f896516e9) (ReplayFast.packedGroup 6 0x2b345688ab513920d245e68a9d16d62a0a44cc989172a262c61583f52582479c14e91110bea455c4fe871b0e3a09e440388990bc647a43dc87fb01d62b345688ab51ab20d245e69308a65b020c8f386110ef6256e27c89e48ba32d4406486ff16ae211442082a50ea20fd4368857b0ef64b042148191086e33a42f985f50e0600848eb898f1316264444c8c2b04fe256c96892d900ee19843fd86b1149e2b4455a84bd09761742929d25301f60b746c4532b8b6209b41f8498f93d6299c59a8ad715d6263c56053278316065408d4899931626246158b951132474496cc8071016433c38f83af15dd22663dc87fb159a226455a52bd86ce079c18b51f186ce47c25abcb5716a1493e59e8a1115b12f4e2798bd2a46b08ac18751d78fc24a4c504834524692d5e5ab8e80a2170d6c688833496af032437f932710ce442c5ab930ca00f0afc2354b578af62d5c3be92c123ae401c8edc7032579475e5ab877d2582455c30882bf036228841b9804103520474235859704f609b426e90ff973a132a5abc8490f861f1c87f8b57081633a49278187027204bc279807b00c6481c1249233057e09ec113846a96af17d48ab8611133a06c427d84cb23ae26846c88b57144219840208d3309b9475e8eb871d100e1fec994891aa3af48ac1d582bf01024b5438a807b2042476c96c91b914224ca287fc8490f8e1f0c8f385f522ae18444ce84fb099643fc24c80110b2e1c7413c91d7265626846c8915b16ad4cae008871d100e4b643fd93298b762b4287fc611036243fc510510b90ce10a441a91a308b2116c8854d1f8082347a885d10b14414c9e04186ff01921dec27c9327265634344f2874f0f924ca2686c05f0a4a3432995c6ff264e13e4064877b010a1c4c38b87c90cf60954994c5db17214c9e27c80c90ef60214041857b172217cc30a9157235604fc433899d00360afc3e188492346116410c932704f208cc26b859ca64f15ec010859ca64b1dcc2138846a64710cc03d92c58b064b12945c66d1bc140ee3fd928a9ef72ebc3a4903a92cb365c3b984311ef625941768d3480ab01544d0531589f24c5298fce2b1bc127663ec89d8a62f1d443a34d358bbe34d23a3c7d90e8d4c2e5e487d9010602143b88439108d4bce1b98472a583005400c9236a57710c471a807ca1631f6485849dda40a277234bc67909f61a5a95bc615256d468695d8062a31f1f1c188518d8f8e036c8e3517d8fb2210c86e918e933f16044cf5077962a23045728c3f15a13dde32591e29ecb10cc8d780190b8300544c145a595d230fc56a4287906e459c2f940c981922cc45a6930b050e2e4c30c85c1160e45f415bc0dd1de50a0e13f8d730eae01dc141878c850f0a1c98586ff00423ddc0648f64850f032437c86ff169a4c2c4328af516762d0c3308b49224a2acc8a9898b12ae34cc83b8f69160d06fe9068cd28193032437c918881934bcc59f86ff168a1d4c33080c9152a0adc5578a73146e27dc98586d1165a06fc38e8b930e7e051c8d080510b862c0c1438add0ffe463458983e5104215cc2b889af136236446b98beb1d7e1692143c57b0c320a1c09a9317258217c417584fb061100ae330802aa3432abc5a2886515e2297498f8adc94bb2e4c30c8ba3103506fe98586ff004206fc52e8f778af6184c6699187234213cc906402b97d600ac3444a5d81924bcc8ff41bf8dfe4bcc5a28b3f056e4c2c4328af114ba0eac7bb81bea643159c1f2531f875a06fa98cd1a110ca205a979c0c914413bb685d81b10a861c4a745c24b1b0122ee14d81cf04310f963ff82891d15032637f930b01923bb41e88c1d07c60f94028861709e60084293855d24f21f2445d4eeda61603241b980411dda2e4c0d5811d01ba2d42776d2f3103a4c2a736c13d00fd11fe2a1871685131ffc73640c9856e4c2c37f80c9167e2d145788eed075621940df8ba31eed06fe3a98661155e28dc4fb8add0ffe0ff41668bb9135e26b44718d27114223dc63e899708fe47541c380a7037e0a2443b88cd11aa080c12c8d429eef2eac535c617102d297640c930a81930adc98586d10b924bcc77683ab1eee297438e8b93174605a477980c894bb1bfc43292f3102e4c2a44ac27704e608ca064ca5d14d628bc5768aab15fe492c56c834f0ffe0b343f0886f131626240648c5f11ee305c5dc8825189e22527bbceed25e60adc98586ff0da22cf45778aad0cc20d3c3f0898b12ae34cc4328817172605a46698f769f3313cc5d54eeda5e64c2c37f88651035297602082b714ba3bb48a98f989ddb3bb45504a5d8ea61b444c5899112ae35cc13f878b0aa61b4433087531a662972979d25d261545b639f8295056a44fc38c85490f053c363ff83fd075a0b3467d42b7a6164c641f082b71e1a20745c9873f25762d426e5c1351b9645b2786c36707c2184c5d7861903e23c3215bc36707c2010415b881d1726036c0d5811c856f44941f08617175e20440f882bf25e60adc2db92d504314c6698586ff26314c76205805f255e0fa41878315044e03540ae89e10bde19ec38481d8a6370b7c1eb8c95238e036c5c9531990ca44968929036a62f0bb409e8d8107460a74125841d22ae440298ac99d257d4c2e9858e86a62745048ab530b8dfe1be48f28b570dfe1be498591e4a60315ec83380df16d64c048ab531182ae)))) (q (q (ReplayFast.packedGroup 6 0x2b745a280c90ef61df477f842916ae2d2c07f87fb0e3e15ec5818b13165a2d9416982cd158e08bc55740ff8056032400882270ef61df477f842902e21d4459f8b370cc21bfc56e8b4514e627dc3688b4b0ff61c7c16c840b0bda17ac09c812f031e13cc381896d100a018c0da8b13158e0afc16992d5075620244d089a31a4e03fc45042d980222cdc37f8b4516961c7c56e87fb044e03243bd877d1dfe05c40158751167e198453989f70da217d440389a11346349c23e8aaf070a2c0c58992f105061ac416c82da870b2cfc37f8b450e3e17d440389a11b2231340ed8d2702e21b4430885b718ce2b1c1648de7070911f636886ff168a1c7c3fd8807167e26846c88c4d02e20b340ee83858e3e201c4d08d2713462cfc3308a7313ee2c4c86b80ff85061ac42b98f08805700445788227166e1bfc56e8b45167e03243bd877d08fa12143e487c50f9a16042bd858316062c4c4b6849f005644940f38835263a08bc5c99181158e008495783ab204e0b4c1fb84f325421c642f784d9047e073c08f8233070a0cfc1b688f9152a34ac5e6402b92da06d4589877d0ef63bfc0b88af10ea2198456e8a73146e27dc3688aaf059a0eb407f8ac723860fdc43a87611e121ac44b0896912ae317c4798d431d9640140ed802b03f61c740ec881d1b4e48ea24fcbaf0bc21cfc908448588fa004411380c90efa1dec77f8485224a20b4328868710224ad2242c48508fa004411380c9167e2cdc37f8add168a2c4c92e8af1155e0eb4166877d0ef63bfc0b887510cc229cc51b89f70da2102c2f685eb221e1a1c097818f09e61c0c0da880500c6008456391c304ae4b6c1fb887516061d847848ca90d62127424f896110e2317c765888a890b1c7495a84848d0f102c05c85ec890b1c74010847d0022089c064877d0ef63bfc5788b3f166e198437f8add168a2abc16684850d0e102c2f6910f023e063c96d880516062b1c97883f711f2474a343d25d08f912165898add15e22abc1d682cd166e1c7401087210e461df43bd8eff02e21d443308a73146e27dc36887b724ba102c2f685eb221e04e40c784e712da06d44028ac723860fdc96d8b030ec221d478486b112c2317c6a18ecb0d0e222c242887090eb0aac100844b00ee2fbc48148058fb234446c4447d8022089c064877d0ef63bfc5788b3f166e198437f8add168a1b445a587fb0e3e41fc1d789a1133625c46c888f5189a1a2423e87d9086e30323b0c0ef01862f0a113c80500222cfc59b86610dfe2b745a280c916961fec38f82270f8a15ec805884916062c4c4338425165a2b1c1698b64896f109c2148efe844f004459b86ff168a2d2c38f8add0ff62cfc33080c9096e17b42f5811f09e6089c56382d30ec22bc45898875155e2e6c5818b6516592e6e24a836723ce46842148187200d2d9630290d890eb004459b86ff168a2d2c38f8add0ff62cfc3308c91134236449788d3325b62c0a3b0c2d30ff60ebc83f83f71ff112de0088b370dfe2d145a5871f15ba1fec59f80c90da217d440391fb1342266c6c888f5189a076c43a84b706ce1d845e989e5092a13ec92a830e8ec31f0c3e588411af2212225bcb4b166e2cfc5a28d91189a2b743fd866101921b4457883af12e21d8467e847d946e27dc56382d307ee0e241c388a10372096423e80a7096d1d8606487c30ec125c6155875712e121d65a58b37167e1bfc5a287fb0e3e17d440389a11b22313455781dd03be0b344d18d730cc228dc4fb80c90da2172459682270506228423e8875088a2c4c78e857310e2003446d8919055e226625085570f2121d65638aaf076a269c441899b11ea1fec57891c307ee11348e9903b0342029c0b944f58106473a1abc083003a13d409f85f285033c842f6827702be018a008d22d002108be3e2835724a60ab207fc77b045e2e4c38185ef025e057c07f8835103508be3be877b102e207441a8da71b12431c01d923b045d004644c80110bd61c0c01092db16a105ce225844d050205cc43a4011a4ba00425adcabf213e2ae25abc84f1ce5288655486611555263e1668b9f075a4bb40ed8387055243f244cc011100b20145a8483b83e24902402c57b0c2617b48f3840b0bd604bc2798b93240d17463bd8b64888f102c2ed844680231be4008455584d62e72239d22f1545111e27d840b252e33221a4c61522ae3bbc760826b0e29098e27c899c844f1f648d1884880233a045a880c90ba20d2441d86ff0f861f649968b570da21df496082270fc2475c5ad8a21067e004429181a908de09ec3a7422781921bfc2e887c30fb24cb41a4877d258205c441d87510f8e1f145ab898b1322255c615844704c617d42058ce90bd604e4097818709e61c3c03d8063057e48cc113847284c71114368922b0756155492791b91422098a2aac367246a11b2131cd7315ae284c56d8a4f15aa433c1418c4d0f1a1e2c13182af0aaa3702223c7510dfe1b4422385f523b617aa223c98f13122e544c8827f1ae6262c615895724564b6496887b50f721fec40292a5181e456c3588adb149e2b345688ab5097a11e43c6844717350d2606486ff0ba21f0c3ec932d0f8e1f145ab884711320d245adc6d10fc20c9419f930116b52266213842925810d264c48b95131630ac4ab83f50da2263c44c819119d217d491592d90f6a1ee43fd88051a66) (q (ReplayFast.packedGroup 6 0x40ae244902aa07f09ec81f5051859a18143fd8fcb1ad140461b990a49da70224045845283fb1d5c0fe86b29d9b1d545bf4dc1880a1d7c4144cfd8562113a1f7c72f2515084e04d8946818f084c6e080c7002233f489283ef1bae0dc476687f1175e205440887c30f8e463c18780d104d607ac5ce871500fa478267ecdc1018e084c00882811bad21d63ff82cd19fa2ba4572863526410fbe3368737253a1a72140c3790fe21f0c3e283ef0e6e1a6c34e84b103e62ebc14043ef86f21fc43ea87c3008232d48908ecd0c2e18645d78815102245b496a8eed10ea13941f787189d6b0ff45dc8eb523a53b363f887c50bd642ec7694ec19a5636645718aa1157233d467680eb216d35e657b8ae3150e33dc55c4cfd87fa2ee47668da699f72bbc1fe8cfc84273704063801110ae084c112c9a901d1084e336844681d3215c65a8857194a1cc440c8baf04da2e748f782131b3209cc47484cb04ee0eac30c8ccf01d235e434987eb0f861c642f187c70f8a1f0c5ce87f5067e138411281d9007202f407587610ffe33ec695832116b535e66bc8ace9b83031c00887d10f61369e6d38aa28e833cd462b8094888f03fc3a088fe887b37040fa823d04720aec10c40c7802210f4063844706d63b0267cc57319f137060f790508d5f1abc1934ce38fa24042223c0c70022111c3ea835f0fe1182e6c28aff160e2a8455c8b01045e2a1c3a980951a5a208a223cea51cca111c887860b161e23045888abb15462c5c3a992828c17182c306cb9b15fd182e223910f1b0a172474f8dc10ace16d44f38a63157e2cac5538753081a208c4d688f7185626bc1da8ce30c1a182c8c04dc19b0a17244ed8a5715f62a8455c8b01045e0ed44dc87531b8226bc4d685f50c1230ac47b8c911ee636dc45888cf023e4b5c84f51819a32324444388b1119e427a813c8fb068e29fa063c0c71d493b568669026818f004421e80c71bae0dc4760c7f10f861f1c82740c7a21e36140088e65088e218c65a91431daa3b046cc85c3018d111e21e80111bae0de40208cb50fe21f0c3e2872f088e4a2c34e84cb03e6138c3cf87a70e2a3ba485140c7a40a279c5138a6315d22a9c0638b309d832a345428a8915321814760514395f62bdc5718b0715422a1c1fe8f371d2631da89dc37118b5443e3e8843d1dcb3b9462d50fd93023c5e1bc8c5a9303260455c8ae3150e0d1c57d8af715c62ae45438f1721b3315c67b50a98faa1fc284fcd2b05a636dc45083871e06071410090f2a13b1f541ac87ec9dab0d8c3fa4cf785a60d1c67b4ed387de136c2478545099535e656885b9150527a658685b9151d031e1fe80c691f70d041a18a84887b23ec1ba843c91f723ec582843d13d20dbc55849e995e62cbc56f89e906f22a5a4f4ced307ee0d8c56448fb91f63b5421e48fb91f610f44f48379218527a66bc89e9213a2c9a4f4cd7913d22c342dc8379151d27a66bc837913d128462dc8a8493d31984302909f155a2a745518a110ff627a44d0509f8c0a170c54187fb059a3fe26bccacf15fa2bec5718aa116021fec5c4836306f2269c4c08d79150d427648d8b2b15d24ba45858aa70cc2159c7e58b88887b004421e87d10fe123ee646843d91f610f48454ecd9d9a26ba845cb2f164e2ca49888b30887b10f49388afe9f572d3c58a9197264110f675088fb087a3a7a7c1d30715f923ee77288fa9ec322840a84ed586e2375a063c34d018e39867b0815091f73eac7308ad516622cbc48d8b29164e19848458ae9075e2bec58585671daa1f143ea85ed157e047c16988fb1b6d3b5600887f09d97159c7a38eb9851226b2730d08b1cc22d045a1921d24964b446c2899b182e31dc5874e7384ee018a730cea121163eac0088e61249a23043f887c50faa17b408f8eb880e301c41584e61a1163eac00887f11d961f143ea85ed023e39847398ae09cc3398478e8ed5075e30fc7c18db69d7336143028d9d160e2b8c4c082d31a2e0ebc75c508b86ea217400887f4a0f302b40ae80e4a0df0de43f84fab9f56375a7dac7d521153eae1bc8fab10ba176c00887f10f8a42e483780411f6a13842af87a7099608f400f81f8a0df1f1c3e287c30bb6450c8c7830f02d618a429285170be646ac0409027a0421c62765cecb159d402e5a78af323f242a27fcd257134222842b390789f5700443fa8ee586f2375a739cb4f15ea2cec5658ee51b0a39ca78ec5b515753b2e5828b0715ee2b8c760c63521c539ce61f866105a63f2a3d9c5250f65395e72b816d02ce11d272bce2b0c521ece28e87b29b8f0dac3fa4dc1960a2b3c5838ce31571369e5688af716162b947698a889af3220c79a4cfda34e2c02654c84b2249319e7498f36981b36445f54bcd8b6a2ae2109c85721d22ebc1094bc387ea02525cdc5b516512d5e57f9271165129ae26b811c93d319842b388a10b6a4ba2150c2a1043125b65a38753169d25a659a8753167521d64c38245052a4272416c08320dd2016292874e8ec32c1c7d58b168e9700fc03f89e88bdf093c59d45e1802e47122dbc03b17e913666e3880688fb11f457040118e020042242c5b515a911f69358ada887b395c982930702ae0e162da8b2a85b7072401e42d99342382a117d203159d089e2bd8613087903fe3a58a6a805717ac89d85f280231be4015822700222cfc59b86610dfe) (ReplayFast.packedGroup 6 0x31ce3ea8c729eab2b8c1df8afb1436295c4ed8ab920a20b2c68b84031ec22f9430489af0ae215cc47182249e0f396c75282171d3e1fdc783919d13be296c50f88c101472c3c5858ae5161a33ac33089a1133634ac60b85c31512028c7aa8aba81471fdc165840306823d8471083211046313c0518e54a33b3c1c10b8e9f1ea739a45cd85670cc216d44f38a2714c62ba47b08f53157d45f6412882107ea1d4471a4f538faa16e47a98a8c9ec31fdc165840306823d82783c2171d3e1fdc0638af715fe2bec5718afd0cc23c1c3ea82e5210645f44d68c2b22f633ac38e85f5111243e496e8253085a4a128bec7f718ee34141fa8751258a38d44c150838cf2420a783caf715f618d457187f7157241441658d17080617d44d78f071112102c450871d21f2159496e82eb20ed3c1e3fb8f0722f5450e27c92cb263d436e2da8b049cbb39742e05077810204ec2f685f30a2e258c31483a702d63f84830c4fb04a601ea828caf715f62b8c5828ab9160e345c6568fdc9ff34c145864faba4462b227c1cf83160d3cf61b787f4995f1f146574ecb8ff61ffc5a74e53a4422baa063c0c716a138363ff82d31ca50a5e11e8239052e08626e3c66d1e7932de7658b0481d31bec42e8dc6818f03a40638cb71cb534561b78c5a9a2339a457e40c78c16031a5abc5b5154d27168648a88927f10d44e040e981d22d4248bccb5152121d6099816e838307047ef44738fd6426c3fa40e9a38a03a42398b568f6b21741ba82c5122e194c0cc8e0c88e711cc305ceb91bad11ce324864b08e61f4442986611f8a182a239c64b0c921f44330865f08e61ed4425893f161a21d4636493f90961f44330865f107e16d459388758e6e1df488888428f6b11cc73287d10cd2199c33087bd0f6a17246eb887513be287c5858ae520ee0eb44d0899b134e34544718d2b11ea220c55d8d4319ea33b41fb8341138a06848e791d690eb375c3e886610b6a3c5c593483f8b6a21ea305c0150032005c76b893e88e7192c32487d10cc2197c5678afd0b821df46eb860b160a212c39b84728c171f447fc40e981d22d5a242c9ad1e8d11ce421883f102d03a68e2862b05e203a48059051090a2b4458b8b110ffe1d4c41089ad185611cc8908b14890b182c242860b20a2402c31591210ace344443a8b2b23862cc2688c96d1f55182e828900b0c562b3c5808b070ffe1d4c41089ad1856448468886531d72182a688cf83160a324438e866d1b75182e583862b16021d4c56787ff104226b46158199032e448456782f1160a0ed4305925b19220d8c3ea83370bea1c7434b8d10a0a31924325905110a61f448308fc518d9418642987d10b6a3f1443d505190a61f442e08fc5884e3f12805cdd71ebf0ddc3f94e5d90f628d62da8c6c90eb159c82845c1802a00642e040e981d239922c3c20103fe28d2074d1c501d239742c388751d7301043808e370ca6065c0c68d5c99f73ae476c487585e23b8c67d875310e9161e8e280e91cba161c6eb8f5f199a2c527c8c5b515d13d7e6668ecb8b6a2cba760c341069a2a0272ec62b05e2397458387ff1db2450c4d789b511063b0473dc7d51a2939762c38b051bae33364258cb48b83005c4c142258682350c18081dd1cf503a673291c50b82161c31582170dfa08946668857088e39740744ccd95e62c547658b4e844b33342238224999b402c59745c18b0e2c1422382170449111e42b86ef13aa111a112c8570dfa08922c3ce650b82200c66688631ebe3e442c383790ca933362e087d120c23e4478b85878ff60b3486d917d234a159c5868ccd0e3e161c8ce517d8ff60b34828889b16562c9c4cd8b88a0c319243e887fb059a17046eb8ff920c10bbe00e801f05dd41865808ae315fa1c7c369919d0e0232d4020849910661384272906121fb147c0d84ff994d243f22e0ce650c560b343fd85c11ebe3fe42b388a120a226bc5748f4716613fe640188c1162e438c5724f5f8ff60b3431585c915c62c1c52b8af715f6276c8718f4721ca0ff42fa850f0c1226bc4d688a1185623dc2b2857319363ab408f88870be222c42a38f5f02511706324864b0b82214465a8f918ff60b3440182f11f22159c4608ff916153e4617892050ff60b3444d905111be47822e0c8510fa21d9442185c1196a26022e0c765216245f47c885c0a3c32a344b78ae8a3b70afc0f99010a39f230c8e78870a3af22d44688f03128d473e06181e306090fee1fd91d2a38b031c5a851c38ea60f928e0c72303be2faa1dccf6f077146ce0209230a363207c8d8516b827245aa0a1c01b02852e863fe8ba0a3571cfc9774e9b8cf23a6a684c7db1a1143863fe90e09f770d347dd43b98ff60ee26e5cdcb00c53f8609e8fe0838300d40e0474b80721d2a8b5c5d1244d050e8b58142933340944cc4eb58ffe3ad24b8c6d312e10a0e36982829c5f006471741fd8cd207f21a4c66d0691469e426930aa217108c88551a38332478a74dc7c923ed2036166880c99eb0b2c67a4e719ce23a6a15bc615056d468602e92f4a3031df495d516d859a48524fec9fd0815326e3fd8c9a8f3b0b843ce505b8afe416a684c6771a1135662bf8d58a26b15ec89a51178fae445a703c67b1c0d1a4e1be8692a04f1114813510f90aa4c9285bc2f123850d561aa91c096e71f6c5b9434b8faa0d2a84fc81f2365))) (q (ReplayFast.packedGroup 6 0x158e5d78c950e7a372a06ac287018e028c16f80d50036094c25588630ac63f9406382df23320dbc1e983d5207e368c2d88dc9195e09822dbcf8315fd158e051828703ce0352255c3d70f39035606380a305be111c01785630b6e0c3c18a837120f20e9c6ab824b04a21104255808300f6468c3c180d517a6018a2dbd05307a613cc255926d0b0604f42db92690be5158e06382df06de07c4255926d0b0604f42db92cd0ac636ec32992791c5a13cc82945b78e9e20145eb4563827a160c16f8261258a17cc1c784f3224512ae27d858109561d3c402852308163cac6ef86528957160427d8d5b205243348cf90b8805f0b7c22383d7224a12ac017830f06e21f9483c87cf2106311c2c191bb00f61102255c2df088e0f5c16f836f03e20c445d7931b192a41e439e8dcb188e16048dd91a30881111e3ea8f3b210600f42db42878146031c16f866d03490a06336873909e6433493c8d5b233e12ac2f9813d24f5069637b836f209d03fe35080210d39028e06380a3034a0a043e880ff0cda3fbc1f7843318da19242e884f90ef6210439d828687df3fbc6cd91bf18d90a060d28af715462b945858b0f01462c5c14088c1162a3f741df89a111c6170c54483ef0ea619b458886ef0e5e1a740ed8a691a862aea1f7cb1511823f744cd8c170fee208c2018ea115750a060d280a3018e111c33687370502424c40a8baf049622748f582ad8bc60e92140c7371e421a5c83d8baa834b260c5cd89830146031c1408751055a424455383ef16621f440d28b2b066621445ed90dd0c9621ea0d2cae9165e0efc5318a2713ce06943a890f90eae1d548bd866d1342266c4718d2b0ac62afc172842f1e76420c71a897a8ac7159c16583411fb6226c18088970cce19a47c643ef8ea21d4c759866d16561cbc1f7869d1f7a1c4c38a887b04d604ec83091730b060bb483b8e2d032e412a1ddc3bb1c650ab622382ac8503260c1408f90850f2f8c38d91bd050d0ab639b866d01fe1bd4773869b094e12c42b18bab25350a0614089af1342028c8488aa7018e06941568b3101fe2cbc87c8b86855b031c0d2882308062afc3ea8f1705590ffe1ff82ab08a1380638e81db1c012d5e5a7919722650a064c182811f210ab63ea82ac8503260c1408b5699bf01047cf84e50a7e337c0d8428193063d543c291c3014642445988a63144e279c69585671d422afc16581c11ee22cbc1408a8ca38b12ec94851c39dca028a87cc71d0cda3fbc2e8918110f53d963ea836318b53d564c18b571eca3d52848c5b513053d964c185b5042e2caa7b0c6ef1b8d3d560518d2b1306159c6eb85b513ce289c5318b311656111c59781c114d22afa0e0c2cb068207047b04ec58c9610cc4224c6f859622824c1c0a3018e2bfc5718aa1130631bc48389a1135e3b143aa8753160e19b43e880ff1eaa2c144e48afb0c0e18241df8f171436295c4ed8a8721f20d340d189771572114c2008dae9d8b3b145714f5581fe3d52762cafb15423d9458387d101fe2c141df8fef1e2e2a1c4bb83f51b363b127b2cd051eca2c12637c0c70146260c6378aff0ea63b945834f658c6a3d92637c0a3018e260c4718ee518de1e1484842ad85ca0d8c1568ca298df1bd45838ae315f61e145508b0510c60efc68289ad1856340c38e866d0d3a076c6a18c6f157143e629d836305593b963e88ee49eab1c743368fef0ba23d54762d1bf0b8103fe4258ec501fe2eaa4c1caa115c62bec5808447160a353458387f70c6a260c4d089af1fba340c68b85f50e3a2ae434b87d50cda45f479d90f893072c042238b05077e1bbc47189830ea219b439783ef1f7a1a7438987150b82076c8308d430b0614ec55c498393062bea750ca691bad260e5808447160a35345838d05135a30ac7ee86070bea1fdc7128d0311c61bbc33e8ea10e3a0efc1328d43157219b434b87d51e761a740f489829d43295c4ed8f4c9a9b1f44199885121ba3d542e0864b1ccd028e0518ea12122353283dc4f3259e41ea848c2811bad41ee83d898485031c0475c82809ecb44cc4148ab907ea1f54172836306a645e4841833714aa2ebc279907b00753a866a680c71096297652e8ea09e270aac3c64ea1902e424440c4d4d8146031c6a68aab15522ac4556815715661f447f78f7b23023c4a6a6c0a31eca422c6a68ea0a30310cc8df4fefa3020bb409e8feea37f04ec5b391a58102192c991919d89f6021a8c0c77d04a2460433c903989f61c6a7bdc6491b3613e43bd8be3237a46fc2f985db100a0e7438b4f658fa21c048378dd69eab10c47b24d4da1163a7c3fb91fd0c0a3d545998aeb230625a46a68fdc9eab49c42da93049ea7176c4024f079a4e34ac1658fdb114215c42b98f0910e21ac43aa88968147031c051836590ae3dec81c40a39cb63a9410b8e9f0fee0d944ef8a5b143e23040518af686cb085c74f8f5306c9330e27c876721062f8c03f4365842e3a7c3fb8365018e2bfc57d8ae315fa19847aa84f90ece1f541728be3210601fc83d813d0bea258c67583a313360fd466143659cb6031c10b8f070ca6065c0cc862b06ca3a92639c2ed1c5a3e8c85980bc86cb3a7c3fb8c7311822bdc5858ae519d6266c60b85c3197a2a2455d87d505ca0d92639d19d1cd22e6c2b386610b6a279c5138a6315d23d846398abea33b2bfc57e86611eaa) (q (ReplayFast.packedGroup 6 0x27d409a91bb18410a06017828117964b145d783cd1b36380c7294e1989922e12701c7d30eee38d474484c913e9368e16f8bde9b370f34017828117961f4c7018bcb0fa61b746e587391dde4b9c09a8a050f9a1c242f94bcb90b230da1e6c02f175e38641e64baf8ce600ba1e6c3cd05022ebc444802f1706368c2c0802f0fa646ec01f89f523ea366a1e6c281111200bc3e9840b04c20f344bf803d007e27d403e91f50d992ebe42c8a64850300bc5e582810f9619d433b807f027a4b144448fa3175d0a065e58281005e3944729c8e700ea3d4a728cbcb005e38664448777081636e671a807e979700bc3398bcb050200bc3e98db91c073d4c3748dcba58a2e0c80b8019002e00fc6cd4dbba0a22a826dccbcb258a00bc3e98b8308161ba46cd803f1b4738d43bc80169b373c5405d42158d9208540e7928522b92f2e0178673179601d630b8bab175e18645c9824b00e92f2e01787d317961f348bc873d09e649dc40e4bcb8f9e4a8c5e5873f1039360e5c98d649b031b3485086c699831ddc66042818502218c6c0499f898a129c4cf4d8197f600ba6a6c5490a8a1b1a140c02f0dba19ac14087371e421a6c2588baa99e333c479f4d2f97ee2a5a67ec58f1b020bac03e4cf1a4422bb266fc2cb1ca1324e1768c92999f0eac665c7f7104a330e6568e0a995f1f1c3e182511b85023e3fb808e995309e40fc4c4f8cda092c7778718988f1fdc6634c459ff22c3a5fbca911526055c5474bd79c4e451c2018bd697eb394c5764bd782ae2baa5e9c69f04f21a6a5d4c2cb0682021a5c1cb5702764b145b3807a96af0204041919c939b020c8d249c195562acc55890ed1551261602f805d0e9d260e4f58a2b14ce2ea24bdc041202208ec4c381c9229e0e82446c37510ba36e241fc219047520a615e8699841a08ea2c7d2f9074d15b61758f268ad707e414b456389c6138428d81b0893b42bc72092171051123657182ad1541111e53a8b6e87df138424690aa86bf0fd4156c34119e10a0630c8baf1872360a0d6c8030fee35448ef407984f60fca03ac2ad113900be063802f00ea01e43e8841f06be0fba03cc075005e01e40638ccf10ba0b1437e83750f6a395c444840b130a19ec0d687c50fd901e603a8079161a2c5c587802f22424c1203cc075005e332c57b88c1018e437c03c40a39a5e208a043cf59101501e66658b1500f219b458b8b0f16221d4c3e682eb05da261427d80870e3a3bbc6a78135222501e6140866d16162c5c3fb92e701460fd420e841b236231b44d684f9237a30ac03c871d1b7644520d6cccf10ba0b1437e83750f6a395c8a182610bda017439a83cd02763ef423a8a75214606b203ac075201600ba1afc41f10a60f4453286170d5901d603a802f018e44841af87d110a63dec7f78ec512f50d7e017912100ea16da143c4f9237a17c203ac02f21be00bc06380750fa2214c20f8fef1d8a366c4bd4075818e00bc03a821e85030a1c1404075805e0dd403a87c718b501d6063802f014616d403a40a38cda094c0f4828701463f92140c66d0e7213cc14091bd24f101d6063802f00ea0dd437b8ccb0cda16e45468c5b00823ae466f87c5052e42f434c84e31c323ea2199c37718b50a1e39c92ce81473bbc685910c810f13ec9348d6480eb19b43ea841905ca0d7c8418f3b188a0cd401d8e03258e0f3c777402f818e028c043802f050e01d43e88fef19523dec3f291a518d901d63e8833310a243747628c6c805f021c58b8ae5161e028c063802f11822c541438b0d260a182c03a8abb08062c3c58686610fee2bdc5858a1f14b6277c16f837d06de1bf4223807921de26844cd86390c6e36446958c1710461d7c44b88ad0ac6228416b82d51bae21c4020849d052e076c347456388061efc2b68b83064e3f7c255c34701e9111e0ab86610fee1ca43958447135e26b44998c2b139a202c84783ab1116221c4f6830f119e02fc0ed84ab0b1e228424e8f1a895722b469584030f7e15ac43881ff064e3f7c4468347048601bc07a444788061fdc4118c4f1c4232f43af92a916fe01cc4d38ba711ba220c0d083c319f901d6063860b05be01d4223402f895600bc33c89850b06158a06ac2d710e1021e06380a301aa182c04387d11fde35344288c8d21ba192c41f460b85be19ec129860b22de1d9c00b813b074e4bfc82940878146035404387c317ed1c1e41087f716ad01d633c87c3018e0b7c4c180750856270203acbd322ca0dbc33c82df002a440427c80752332408c81f80ab0e2e0e3c620407597a6005409e87c909f217cc2a091650dfa0dbc33c82df00ea3604188870701561eb410d8bf480eb2f4c00a813d09f217cc2a0910122ca1bf416f830d207e02f485a87ad071e086c03a4bd3885a03f46204087818e028c06a860b05be111c0438583027a2f4c5cd8dd697a704f4220801522020e8c81f8de09737034407b80bc810f031c05180d50c160b7c22380871ed9182e3b4825122dd021e27d80a301aa031c5cd80830c16021a5abcaf316ae2b225cdc01908824c7c02f92b29307330c03e807b1cb9035614380c7014603543e88fef19523dec3f291a512f721ec2da85c08fcb3fbc00b91af237d17461b7870116dd035614380c7014603543e486790cf6158c2dbd08b0b6a16da2b1c2df07ae158c7458353007a01f403d803b2109) (ReplayFast.packedGroup 6 0x1efc1c44da38e2e09a43d64a019ede28048814d51858207c411e41ed8ce207b434e47818eea1f5c4208ded0ce600f48ab861304c61e0443384291acd087615f846b043a09f234ac69500411e063eb8781222e31a6420842710cd273642692f689a3487c56a432b8fae19243258d66865306a46344173877e21ba01ec7d106521ba43f5884b0af63ff46c3833f042e312c2e489cd0ce61dd45e386c70d921314263832b03a200f405789ab016a16742cd84d10bea455c44282571bda0fd4635818b022a36e43a081730e3e36c4575417382e6366a639ce5715c905ce6a88df71b46266c4d38c7311ea220c86583bf12ee05cc5414f27834211326dccb471b722bba78fc76b17b53c6e692906c86530d2c1944f159f52158a773c57b0b321674308888501a619e43a54ec5886a212275cc6490c960062759c3bf17513a8e1df89c905960d047ac432986522736469885110961f442bd8fef0ada273473680150032386401f87010ac539b62bd8e6c9d4336446264e6d8c921dec27c93150be619e47364e19802a006401c4d25835e058c0b3859a86530ca470c80110fa241ba0b9c3bf1e3e40ec64d81a10372026c0b94c1f8da62572194c8d31096499470c801111a6214462587d10af61fc419f8d25183e2bac6288aed15de2b34330871f0da62a7c4ee83291019307e69288d310a236c460f8df69a4b3864008857b192719b488f4c1f91a621446dc8e1900221f443f8833f189615ec6d88c511926372c1fb8ac31582198460f4c939a4a36646494e8b8af644648ab8f309caf16f45424c9395a22ad45418a9d01da068c6494e198fa229c470c4e5381a61672728c57b20ce037c1b8931306e22dac01087f09c33234c428857b0fa2312c42588331c3219b44428b609c3338646cd4329934202fc6c883290b393866932857b1b7236c46fb8dcb1a4b37dc6928a9115022a3c3308c51204e307a692cd251c0716f455d4db19b72433c38f8b27151e2c346d88ac09bef2c2c55f8ad512362a3467b83af1bee23aa6e5cad11b7716f45414d259faa432260fd07f1342269c60f8d91110602fc2ce84991a4a2a3c8648ac09b732a4c5628b2b16222b6c6d8d0d92191368e8e891b90e3e3532639cd991342269c471888318e6432a3a0cadf15e62cbc5648a9715621d0458a4d9b950a360e7a28ae89aa33544566880d153d35466a68c1f9b3226844d388e31106307c8654d4d93ba272454e4cdd86de4b8a649c32118ae3c7a007c00f1ed131ce1df82fe98970dd46c74bdf85c62f7a61dc77920692ebe3bb895a94bb08441b190a71a1d258e6a6848f1b0113062c084fb21a50d5e3bc871a849b17cc2f5816106ad08560178075042a192c2198dec842b00bc3748075049a192401787d3042a13047f780148eff0dc46c342158cee0bac00b91af0f020852260c075049a192401787d31fde00643398bca849b01d401785e512c61304126802f0dba19cc4b1802f00ea17943e9877f0eea359a3bfc075005e1dfc8de807f1c32302485c4963805e01d42f28583027a30ea2f2c431222d130626080171b0600ba260c075005e1f4c33984c0899314740d844c19796130429d9117003113063bf84c90d8d01d6017867300e90d9669582ac85031fdc6a8882080eb00bc03a84c11bad09366c1801680eb0a0401787d300ea1b8c126836519ba36e400b4365805e1f4c14080750dc609341b286291b461d8c2c5865922e604d42f28c73098a2f2a2f2c53b19264572126c54b0a9e1b1a03ac281005e297403a82eb232217941264075805e1f4c5d7828100ea16046d84075805e1f4c4b18baf14ba0a046cd813b033201ec03a8c4a9b37194c140424d9b361f4c00b824d07521ba429d4db98276366e0cc8b6692c700bc3758962996f218c3f54c73832e06646394c938ef2094438d8c9309f600fa14fc29b053e1b2252ec02f0502152c2a787d30dd61b1a4accaa9161a2b0404a8a8e91832c5c5598acb012a2a6232cc24b0e6a1c52140c02f0ce60a0224fc6c30f590f3602f89588503127c17583cd06ca00bc371828107ea1f4c305876304a6381c6c186c90e2a04d429d904303f61c741d3841d07563a7c4608dbb1eea0cfc75187f7100e332c4d089a71a56220c52e86350cb129765748a5d157d23064608cb70fee20246658d9d134234ac31a8ae914bb4014553449f879a0a041b2802f0dc6127c8de9142893f00bc3e9853b083a127a1e6c02f0ce60f340178a5d1b0713e43bb8be2984315242a28d08848f091c1d34a5d85020f3401787d3237a2ebc3e790d100fd0f360178673005e1ba414083cd005e1f4c29d841d12c7218c7bf802e8c5316042c18bca893f04ec5ab807b0b06127a29dcd8118d62f74364449f805e368c3e985ed0be6258c28b84fb0c522f2c0b582ed0b1e3f821e6c02f0ce60a0401783cd05d64644175913d093e094c40e83a7026a2e4a1e6c7d3175e0f3429d87cd0b0246ec01d803d00f6448452e84410fd20ce229dc7d3175e1f3c29d839b0bda18641cc91211b0644fc03d8ff6975f160c93f43cd8fa62f2c2c087cf175e18646c1428185020d94962802f0dc61f4c33983cd0eda1b1c2648db8879b00bc37187d3079a0bac3b18214879b0d9401786e30fa60f325e5c03d007e1b325d7c5eb0bda04ec6c08b83891e00fa1e6d2c51706372c3b18e2b1ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ac01e8855084d00f615c915700221d9430a8e2b1da24b4c09c82a7256227342bd803d027e116c03d920705c6036405e819510921f0c9958715204234ea09fc03d00221d9437f82b922ae185471584591da24b4c09c92b1139a4604260813f1c3200fc2cb84e0807b0ae48ab80110eca18547158ed125a604e4153803d0dfe4ac41cb845b00f6481c2678849031610dc86a8a0d01a602ea267c7c7141a03dc6ac445b807a004437f813905721d948ab86151c56091422cc55f09f2368a1cbd15700221d9430a8e2b1da227347368ec52302092c3e58a751c321c5c2f183a705820e5c11b42b98af62e4401e8139054e00443b28f59048b4b0477f4139854e00f400886ff25621d944e6857b01023fbc8878def08b6133c2fa861522ae38ac0d7845925a6468412282b925ba1f0c3e5866d0bc601f442483f50272036405e8a49020504e61f6827d03b628340698d590f0e03ac19f84d502722abc56e8031169504e609c87e089ab36644c5898918562e541908ac9153635a455a44cf8af60a9c2f68fef0102472222dc081010a1f5c6f686730a75109e16187aa854f0044153842722ae17748d042a7854e129401e864b0c9213546cb44599c564862213c011054e1294325803d141a416c15b92fd00f90a9e325864900221bfc3b282a725b618548ab84d70bba38ac8d0871714ea3864810832b84d208da153c649007a00444e689651fde1f942608eb91439093648f89f112a904fe0f890308273462436a930c81c7010411b40bb80820452048c361008220a2015c2bd1281004601e857b01c612cc2578011005602ec1718091099e04fc153824d02722e6c506424d802a47b43bd824d22ad0a9e07184b3095e004405d802b012204fc01e877d0d9e1f0c634413f854e1d3a048c01b0af6184c3438090817700f4071802b002212bc25280bb00f6327417081eb1966283205dc0e3002200ac05d803d094a04fc91b8efe8177129425780bb027e12cc2bd80811fde1df403e921305c21d3c13d827916e20c542cb85ec8177184c9578fb11726278407082e103ce0c52015c01101c612bc2bd86490c9600ac17180d9002a1df449f80bb20b6377405e85e70266018c71d82a784f609e469d40bba2ae17747738e3a812303643098657255e3ec482d809110ea2e4a015c64b0c92038c252803d005648dc6cb402b81c6129425780110056192c32484b30efa01f49098f910e9d00ae2bd8613255e44944f0882f0ca1004601e80e3054e109c19580bb099e0044015877b1e2a0104506402b8bbe0cac01e80e3054e02ec50684cf095e00f42bd82b720b6034c03187810f86212442088670852116422d8015022e13e40154781895e12cc01e826313ca00542f180f71ab21f1c4248f551081177e01e85df14191b3e8b58e132231177e07184af06560a9c04281b1084e02ec26780111fa9133e7f784c0884f15ec3eb87811bda19cc3ba8b91236e31ac29d84cf0d9d0a9e01e8a0d007a038c259832b0c9202ec32580150efa3fbc2578499056e416c03185df0bba221412292090cbe1f0c3e586730e3a40fc13a82791ab22d645bd80eb01f236644198427054e07ec4fa8b5f1e821a245ea89a3141232449394b5f8fc2262c4c48957172a1a241918ac093eb4ca456a483390ce2d7c42187e107ea262c4c48957172a1a241908ac0865700f405d861320b6283205dc32b017604fe2bd8e6d1fc102ee01e8a0d01c627d409f9181065602ec4194b7b968a2cdc5a5871f16f5327691c911893eb3e7c071803d027e0cac05d84a510663fbc3f28eae827f038c19580bb0af6184c2f6813f02763cc4419c011106504fe2bd832b0c2617b407184af027e017415b8e8a827f018c6de813e817712942bd87d70f0237b43398775172246dc29d84cf01750cae1958f9e89af192c324867b002e1df4442432b81c61294195864909ae20ce0208f1489af038c25782b700c600f424c84b3094a0cac41989f50c96192401084d70e3a09e413a8c9d16f72d145578add166e2d2c59f8b7b218932765ac9189143a4c3400b820722b608cc5ea833f193927d63248fef0fca28746cb4833807a038c5068613094a0cac3258649056e2e4c40b802110663c5490980388657192c32487d70ce61dd405d832b13ea133c66d4ee7a07e4532071c0e3007a4a4a02ac71f0cc20154403474b967232045a040e3807a15ec0718e531419130673691810029038e2bd80e31dce4b6c26087810c2618442bd874b1fb63f8604184f921a53f6e00881b11fab0104831474b9cda1f948c0874a89831e0430880851fde06c400884c1003a3ea2634cc691091130604280811fde13042bd80e29f7b0dec11a44c1802215ec2ce84db01a613042654fa98996136a773d2db1dce3e7e01e8a0c9f0742dc5ae8aae9dcf18442bd859d01a63e0c3be88850cf63b9a7c8c07d048a19ec17090189f1b1be48ba4deb86e637aa3a5c0190e953e0e32586491d72005c3a54f7b968e2ab41da8ada927f1f6449f4cdb8fae3dec66d4f7f898a125a7bdc6750cee01f27bac46108ce41b27b6c6ed04693b1632c92be9bdf1f64762424d9da215ec04284f9049a01fc38b8def01b2408490d4f59881617ac2f684f3025e38ac9034f558852219a7a2c66d17a539b63bd84f917c639b26fbccf9125136f6309873f250136e66de838a9b63) (q (ReplayFast.packedGroup 6 0x8ca5c8cb070c0a2d3a5c1c14f0b352dee61787e096e740fc3504b7194be004453d4b5f8c6a18b4565801115792d6e03185170b312c16290862485b332e416c4a7580ba189252ecb4f0c622c8a2c5c6730b161d8c7038b831bf929265748abf151a33dc56a4a359c2e2d3a512cb0b162a17ec5844a1d8dc61f4c60d4a119b3a2b224fecb0913eb16f454549f1935e34ac74749e18bf62c944b68cca939b2ba455f8b31165e100c665413f8ec634ac09f49818e3a382a4b2cab720be2b2207cc96501f22bda349cee10d26485a4b6cabd08062b9a4b2c0f91ba1253e3bf8dd6928344c45a7896d1041239e7d190b307450d9665e840306ca26ba3f2c49d135e26d4693888310661ffc34985e70fca2aa46058aac90672b6c56b899715b11f96419849d136a220c4d788e31b321a4c2f387e515d6302c577487590ea2afa470c58f088121d654d8a81156e3cdc55a483f954e2ba455f84030559091e175824690672a645488a8f15262a0c3498c0a901b489403147e5869a3aa23d1ce931e691d162bf8e528d332c948988fa48ca7206440d873f1b55047608e81190b42059c7e740538e42014a327cd9122b612642dd814f0b3117865f5878d036e097470745c196562ca458c892f1ac22cc229fd0c116462cbc2fb8b048a370efc73044df9f72037c40a8fb1096312bc2d0449f8ce6118e3758a5c887b065c19742db80820dcc49f84e3264e131463a41f9847608e415f81f8843b19ac63d8b7308462f72067c0631872371201ec04106e624fc16290fb202229d40d4803d04f209ac13b9327043900f602080f7058a0dcc87d9011041610f40d4806303f2033c16d84c5094e137c231803d08ea06540b4811288c71e8c3f240cf86e6033c406443d80be01842b081f909621d1424f84de86631f2c3e684968617034480d429b86e601042e0823a81ef03dc1b9804102320c2c06f843d05360cc414d843d01ee37ac0d4804106e6046406f86ed0bc224fc00c90aa866337a483184e10ac6146c6a88062853703dc02083730232037c6f480f71bd601041b9811901a20c2c21e81a9066200fc262848f00323fa415d9063052e08ec0f890a10536018c28f8716887b10f418580410dda131c271855d00c607c415f9010887b021407b8deb03520dcc020843d0e020d2c65a8f7508d21e7441f443d81ee01041b9811901be2d42198c1e71f16005a197c64f0022194a185c37301b604360d5878681ef043416e80f706e6037c8aa859d23e21484833410d86e603dc52480df22aa06a42ce9067020a148447340c98022032207bcde901ed03e62b48567161103de07b8373008203e404180fb035210f4524810d003e42b2086c37301f206a43c380db01ee03ec020808320c6063c0ca80ab065e0a5c270830b03e20c34249848f00c6147c1d18ed481f303dc1b98041021a1e1c19888e10356314423190c7098614fc43a84e5003603e414b81f1177e018a231c8e101ee0dcc02082bb202208ec0f3820d1065043607b83730082034406d810d08c602ac19784e10986431c08283ef85761a62197c0ab0946125403182bf065d03de1b980410dda41a449f80f7218e131c47084e309c2037c06880ab0a86129c1f78c7b020903de3768373008241a407b8195035201ec3c384c501b6138c270851b092a401c031493f841e0aec11d48e785c647c2197c8e7047611ac197821891cf021404082bb047631ac23548e186e601043c384e309c206ac28d8495203e018a419c219010a02044194881988a2c5a43ac03b08c704140f3820904710cc61b98041231e0cc411d84630f0d0cc61b9878706e61f1c189821b03ce463c8f880410352119c08c80410662083c3628a750aba138a198c331043202141518e110ac620ce265801d020920be38f8efd1899203607b81a911c11f9633586df0d351e0637a91448ec30de46c347418e82361c017474186f21d82367c5bd15311a1e16f831120aa038413c80628c5336cc656925888770d342018f711a5605420e8c1d10f8e1f343e5843b0d921de43818f2b002d155656e880d155d05de2aa8cc882eb05dc0ba83208bc319ac370836d209e1f1c6c045dd8e6a28943d541f783ee1a7221cc2d710d50e5e00c85e0857304a44a3413f9252220418f403d83524bca008c011072e0ae409f802f0eea1b3c74484390bba00f221cc011098e00ba01ec011027e00bc3ba86cf042a0e5c6f689fd05721f444208853087219cc36e86c903f60fd43438a71041600f403d91a30c522f7c2fa85db1b4e3ba438a871d14221d046cc8b5b204e0c7c4758c2b1a991b3e008813f042a0ae41cb802f1bda1f443ba884110a61a1c78f86cf087227f433986e90d921e041058f768f03176c7a9926e8d9f19cc6f685dd086e13e44738d0d175d1a1e008813f005e0e5c3ba8c088c970d0c043448d891a2ae2324c5db100a33222f3d26123510ee67b792990771133e3ab84ce8bbf21544a745dd8fb237b43ba8673086e359a2e0d0110393072410c44d782520e2a26ac7d70ed6215442044cf840201da260cd7d0c51116e56a8abf07ee2ba222ccb290dae2caa213c77d1bdd0e5e15c86490c9621ec00886490c9628d42e042b9802204fc01787d1054d03ce01980f2854f19cc3758c3a827f00445a841398c0a495a01ecacf13022c12008c0110eca1bfc15c861522ae) (ReplayFast.packedGroup 6 0x58c06740a1842a187c48b884b01f2215c35685f506fa209c78e837d042a17d435689170c3e215c42580f9104e39341be82150bea1ab448b861f10ae212c07c8827020e02844d685b515ca29b458b40a18596085430f8917109603e471f86ad0bea243c5e589df143e2b9458b83410ffa0d944948f930b9e34c4050817b01ea120c0e18e9697970df410a85f50d5a245c30f8857109603e42da88279c7e289c4f38b1915d224bc55f8b2b16162cc41b282cb06823f9c4138403174232f407880ef0386237c4d68ec9121e3e4c2e781270906397a4b1c4330862005248bccb51bad209e1658403182e2e5444d8823200a197c3a8875303f6446c59446ad842a087c72782150c3e01d410f8859186e334429283d10d5a0fd420f841906ea18840b38475058a245c2b4882716622cac4978aa7157e1d4c1658e3f105626bc450866117f22c9a413c21f0b86087c2b482150c3e01d442c8c3719a214941e886ad07ea107c20c83750c42059c23a82c5122e258c5498a7f15022a643a982cb0ffa18c441389af11422fe43308a8e92c7085430f88591969245e59485c3122d25063188d4e84df18540174161874609bc0b080629113035c03d44438816222403d4421877e33c21b4c94116810d5e12992fa86ab17ec7c38dd28657199c75543178afe15f403d87c909663e32185c1e5065648ca184c6730eea2f7464242bb8ce6146488e830884572cec5938631163508a658b82811629079e3bb877900290516893829d0227107400a405186ce0f8402881e70e7a2e4c39f81ab193e036c1b48317257a0d5416f82e300f60c2c427881102de044c23591670322110c0a284fb06ad044e15d822b0452258c0c78112861711d423782bb045608a47e0896283cf1f2c33a867706163312028c1e700a210822c1c5830b0201ea2fbcabd0bee2afa4b1c673002a258c7e441e78fa61bac42c8c2880a3014440685230a4a32cc5e5820b03ce19dc0ec87050b321f141d84cb381b215fc2cf4bcb80f6014440685230a4a15f42cc480d86ce38c424a880c80a31bb4028493d8f9a1662028c05105c21f1c3e680d90ce62f2c25284c51efe0c2638186c680a319cc376893d19661f1c61d805122920c22659c367062247c481f85230b3d24f63e287cd0afe15f469081e717950c261b39141127a47c43a787631aa501461b3914100a236ac66292bd0f9a0b8c18484a50b3d327e02f8fb1231932763b186730e661eb42898712825f04bc2f84c958fb608443738c0498eb2c0c2ff8b208edf1dbc3b68014870319cc3b688550fae21fc522854724ea0e045f04c6d898e378a602c673180931ae3ff8801162e31a60088b0895872b645768ac319ee2a42627c53f050246d2622cb11152616f45954c2f81c63ef22d6cc17172a37342d68e8e9837455c8334c0ba0ce1674290816d0c49054e0ee800900260bfc0a98e7697bf2bd40088ae697bb3ba438d4bbf9216266a0dfd157037d2ebe01980350fc6283a149c821052620925b4c6f719c525f637c8c8691ff19b439b88170d36148447f4945958a2b043698ac290f732d45494437886e005227ac4f51086153c42243d787ae1f1462843d793da03641eb879d00f51a1e291859887af12942cc8dab06de48921acc085088101f61ac831080eb01d403e83d71bae0b7c06c89ec8c4713f438b407580ea01f46eb459181c227b203ac0750d0e325203fc5990b36148c31140758b22212c03e82df07ae01d47eb807f01cb092c6d5407f80fe03944f647e9802201d630980748b230f5c40d82df1c5201fe0b589ec80fb0b7c1eb8371207a0c3c188821501b603442c8826b00c601f440c8525103501f616f83d706e20c4406d903d042a03442c8830f039609ac42c884b1cf601f40408b9300f619e4031808310ae13c43898d870f0501f616f81410b1e11046ab407b80fe01f403d80148b230b7c1eb85908fcf358458745918b224162343c3d706de1cf4343443b9d6e03845c943978e3e374a122c6311e8d00fe0ee8eb1125100e637d8a710fa604fa00cc2cb0875005e3778c9e802b00543f38945007e0e5c7af8244802b09143f3894506f21f9c4a28019002e005401c90c7023604640b181ae8fcf31b42de887a8f4f100c1a082cb0a35111e6278062807f1e1412280170032005401f8039088e1e9c3f485628f4f1e1422387a7177609123d3c245002e006400a803f00721f9c2b144478f0a091472e8d870e8a111c6fc8d8f030638ba223c2450f0a111400c8017002a00e438084468e8b1e0462d46f18ffa18f43a98d751041162e25986f11b8d0ffe02e824b227d0eee67783ff0776114a0e4c1c90fdd04765978319023907263f886fd10c504fe0208a71196a0de43e281c8823b498c58a8ac91d4a3a045a58745023a0374069813f008229c43808cb506f21f1443181c99e36020c04090630f4e428c0e4823c827f2d3c57986e91a921f4c431858b027e2ac22c5c58b213d04765a792631d4a3a045a5874506f2047209fc2cb068218d42018cbf06ca26bc4d685a3027d062689891570ce61d8c32c411d95922ac41658af308062c546c38b41023a12cc59c866117422c8c2bd80410f0e04640c48f1a8e8b037c1b88745023b010408e47458e8a0dc406f84a512fa0b845b4474586e2037c171905b0e8a3ee4189852102da39ca5cdc987052a))) (q (ReplayFast.packedGroup 6 0x3adc7b489e1017e12bc1d58bab06022b6c46f85ad19f52d763c08f168b4f169c4124a9982a633e24f0c6131d6e03748b449dd8fa6421a4eacc8905fd14ee0cc853a939b037c7e849a986de15ec72880df20ce1f1c8e38bb1062524060f2823c88432f5c2108cca91f70dd443147978f2e2a0454d834d156d23be55f8b5f157523a619d819a90af1f4c822483986c6361a415c16904ee0c341f5482986f237523f6c3751b0d13b620684ec85870b0c1368ec68f672fd457944638f9a1f2423147a39a5e2a623bec77b0efa00523ccc12d07511e5e81388fb153d04e65798d8515c604e457447958ce6344c3ba887f03320cbc27a8df50a9634223c9c5851bad117637d845c8f172aec2b78abc8ee72c5c2b78b24845f08bc583474d8d262b445858a8915462b9455d87a319791176398845c817b02f403d474b90ea2b2a381c8430332210207ec015065e1dcc5ed403b81fa00ea34cc7d315560b2c7a5445d90ae205c40c816d0d321c0c3e9845d0a42018c136827311d21d2c97b902b0e311d2e290802f0c41117642b881710321d2c03087b30c363cf442b874d08ba1fd23a6c16d01420faa3a5c70310ae205c40c816d0756018c7d88c1d175609cc42b87ab0ea21f546cc87d10d261f143a586211c7e1fd42ce833f213602fc721882b135e26d44718d2b110600e443a830114fe2a7c7b88aa28e971f4c42b92f7005d1c0e42b87ea8d33215c4ea464f8fa2214c4804641885200520b0c525207e05822f7c89d07fe152481544959546392431a80111565036e06d8f0a87d341042e741f78dea44ec3e187c703ee12541f484d28b2b066419742e3902e3a6440c42e185c20b8c03d41f78e9a07da296c7c30f8e0692269c3710c81005e3368016892b1bd406741d599fa163c0ea82ed85da01ea15ec2110dce343c2ca8195214e37c433b82110dce1b2c8af8015057a20a47b684d319521eb223ac3611f11108e3b3876900290f7e76a86a086f73e1c40343598da61d54296878a8453020c1ac411d90da126c5d341118e5e1ccc71587310e3a0fd43a887690e0a1d9c3b187930f2a1e643cb87030eca00540c8819903160474114811116722d041bd842306760e9c3e687c70be644c43f583de8847062c23a842306ea2d2a211c3f506e647cc5a08b390daa23ac477895704fe456c3a584990972136a1bdc32518460cea192c2df074d04463b287630e6238ac39787030ed21d9c00a8733023a08a40c581910f321e543c987050ea21c74088832506f60cec6118ae106760fd455983751b0a17bc648437b8e621cbc3b487050ec61e4c3ca87990eca1d9c00a81911c561ccc381811d045210741ab83a704320b7c6548473185d0c9623a833b06ae0e9c10c82df195208d2088c7650ec61cc4715872f0e061da43b380150e660474114818b033206443cc87950f261c143a8871d07ea1fdc211849506760d5c1d382190f9a1f1c16f85f3195204443f68823198e26bc4d685f518aa30ac0b788090a7e38e479f80dd0daa0c92088c7c70fd61fdc1bd8cc7046e17d4088816e892b062c3cc87950ea20fd420e84750c9e26a424a871d0d3232445544699867e1d4438e869906ea20e24d4c33f15ae1a641ba8adc8d331b5434c464f8fee1d4438e83f50c9e331a407c2d31f5e38f2327c18b032217d40b791ad01c214fa211c18b03221e543a8871d07ea108c20e84951846193a34ccc6519a9193e56c871d24a112564cd8c1719a9108e3fb83f506762bb41d382df1046203c555422987ea1c743a887930f2a1e64216849508461a645a182291675108e2168d8508461d4438e83f5159a2b843278823153a203e4d68c2b1a0508a6330842d07ea1c743a887930f2a1e6421184950d322bd4407909d169a41fc36a82291341203e4d48b4d13ba1b549218d7a8d3310b46c284230ea21c741fa864f104632b44ee464f885a36140c581910ea21c741fa8cc70bea05bc8d680e1218112565a78b391682427c4d483df8cc22d3c5a588230daa26bc114cd911a4e31545f586b30fc2076c0fd833f046904763ca87930ea21c741fa83ab207e46b4898811d084610b41f6909d045220245a78b4b165e2ce45a0882314ba26bc3278c4e8453266c60b88231d0d04761d5822907be047422a87f487bf0f541ef833a845344c41d583f50d32125468585ef10122d3c5918b4b165e2ce45a08ac9156218c41a282288bdf26844cd8c55182e208c40785ee8d3344c41d583f506760f5434c88091342266c62a8c1710462cec407cb4d16861b548ee4699a2622d3c5918b4b165e2ce45a0863116ba08a636a8938823b0fd471f89cd023a2784047880f04522cec5598b431596268433082cb0d31047608e8ac898531f245fcc7150a921c6228cc7150e36146427e4bdd99be32f25e5c5210b3927ee2158f96904f03740b6859a8e471c047718b07069611cc42b88591f4e361c3f887c50d5a010478d808309923c542cc46ad95323c3c59840e780821c040738d5d003a27ec04184cb0ac5178636991c10e461782050cdd7042a187c03a80a11cb515ae1d383a103221102264c4c920c5028673d80a082f71d4c6a240a186f2085407c861f122e212c71f88110d5a01d42fa80a115c62bec57c8ab9160e1ff45368365135a03ac48785cf0ba6139c08f90572356361c3808a71008235742b587c30232) (q (ReplayFast.packedGroup 6 0x36ea469c47d0faa22343ea847d08ba20ce1b181c888fb2b6423e8adf1cca060c56c847d15be20cc6e58ad48803312c46987d115ae31445668a9d042e1002469c84b11a5284e73183770e8919561bc865510661f447df46558caa2b844e9c7d114e119561bc8ad9103e1952419cad506f220cc3a28e6290672b6457089d315a62b5422e8a29135e349c56d8ad7106631f425c81fb06f2010438084e11e2a02145b749d386f22b64008802f160e15ec5f5882b153a2b7c5708acd13a6293c5098ad503921f5455a8ad10f4e18d405f8f010c5120ae15b837913c23da475b8b9310560fac01082732149195656f88630caa11f25f5c01106f2448486f8adf0e8a11f2583c9a9005d28a67218631160d100656c8adb0cfa2b7c51490cf08fa0efc5c487d112e226844d189a71b22238c6938d7311062b545388b5f077e0bc436989d3149e284c541834d12ee3e841a58ab51b32100470e8359023a2dfa514cadf0ba2004451445b9959e16e45684bd98c264c625ebc1b704092ec610887db05ce0cf25d4c4f122592e4637d8ad1184e18f4570446d884a0d6c23648cd817e02f2370cb6d185a2e2210ec6e1043a42020c2c8cd04090476775868b0d12077408e412b82fe06148ea403b807604ac05e4b8d909637fa3f2c1410f9d178640f87e4809b01342f046299b0a18a23a6c81f0e9904fe7af813e8bcf179c56c4707903e1c1a5c2c81f23990d66330835896ef00446ad43098eea0c225b4c2d31e6506260c485d08e8300443a04b5f8da647024fdc57b1835133e36984ce8b0316045c247e79aca0bb22bfc2e513f50ba63ba8d2285cf2e3406c41418afa0ba206cc2e7028101ee06c807a826304c403d412b825601ea09bc13700f5034e069807a81a3034403d413d827a01ea057c0af00f502d605a807a816302c403d42e98afe01ea056c0ad00f50506174807a812f025c03d401d803a050200dc01b0281041600d81048e6f3bbc6144427810a02041978426887f01045bb422f8e3a1cbc39b80d7087e2d541178ee50fcd245e0d68c448fcf218c48b422f8a7e1bdc1ba8b69226238fc3f887d51d4a201c4cd8c170fce2d7c10f822e8fcf2c443f38b1696bf38fc4cd8c170b6a17021b4ca5d06d12d761768ca296ab1bdc5a3c31719252c1e4108ed923b1056e0b2815b06ad21160d68a928c83214c3e88fc5108221143bd864095df04b45b34aa18b7a29fa080c491192502de05b810093573c6453f473b9356320c03d452d8c7a2aec2018ae4887f14b468a41d1835a35b206bceef018e035c0e8802f04de4ae20e8c0d7018e07441b58bd883a3035c3e986dd00221cdc3978cb6837f2e4459840d7818e2d442599292818f1cec21f9157018e137c39c87370cda40b406b81d103d2082c0ec8709241d035e39d84df087e06fc8ab857b1dde01ec06b859a933f1f6c79d8f2900f510fe5aa843f23fe1cdc008872f018e361c47d8bfa92830cfc5ec443f96aa031c39b873b0e7240b44a0843f16961f4c837443f802210fc3a08b4c887f1c7439b84df0022174439792e11336305c39c873b205a1a94336876115ba267c0208aa11b9a2b1c3ed83611ac630ec21f910b16dd2a86008924892f730ec21f49418ec22aba063c73b018e15ec8ab8b60818f137c063487b81d637aa099c13300f517467658d8515bd06fe2bd84fb095a06fa117cacf15422c1c11783b51995137e2e884df0429174626f8b508b5b1c7427d870905da0ea41d383f5199d137e77781350e7615ec8ab85f109f61c2417683a722ee310a176c2eb05d910fe660801487bb1494237846d02ce09d403142978c5a0a5c8c943098ce626741844385835a16ec5a2429780222c7a10dcf51135d07e62fd8940835b10fc0d68385163e00443b0802f056e16b41bb8745166a0f745568b3d0cc216145a4810714de28cc4f983190596137c6158c5f125221ec3808a7110b22cac3e38b11168e38942b885730a1617440fc92e5111507e60208aad020e28cc4f988a510e203340da830503f20a5c1508f7b043625ea2e8c1db03ba404443882bf2512222a26fc1ad070a2c7c3b0802f07ba2ab400882b709be16b65a487ff225e2b6c5c98cd087bb15ec1bb8c1b1ca2037c1ee918e89bf26b418c81ad06ee1d841c28b1f005e1d140088b49020e0bc443d80410e0229c442c8b2b232646c45888b471a0a491c1fa875122fa32bc10c81f8870b041c43d81ad06ee137c1c28b3489bf1d8459e86610cfa06b442c8b47165617ec1bb8e7b158a137c6c78b490c621ff416582f10e0229c43e38b110ade2e8449488a11c1a0fd44d6894308fa25ec2328c3489bf06b407b8aac835b06b421fc34b158906b61bc81ad070b1d1421f41ad8b5a2c7c18c8041070a2bbc3b08b3d166a198426f8b5d155a29c458887c30f8e1f445a49147174218f416990ef035a11f438e83ab20921e7410c85d096bb137c3b08b3d166a19841c285ad163e1fe45778a3313e60efc165834119d62ea44ea89a1134e02fc0ef81dd1142220c87b8eb1033a194e46d82848b5b32d41c288030022218a26fccb5070a200c4318011163e17ec595438596222d1c1c28aad196a2cac2da8b0109be1f1c53843858b5a0e1458045ad869616b465a43d98ca60f645d18dab102d16b65778ac506820b2c3b08b3d16ba2cd4330884b1692451c8c98ba1163e) (ReplayFast.packedGroup 6 0x26fe3398bea92df23a43c28c2b1fba23dc1fe8c9b029a340c28782cd1d5a1b3c62f896f18023d324b7cc2b1fba340c38e88e912de0d0419f85f5059a317c1da86fd21522ae45608abf0fe23d3c3e28ab3157925be1a683411856200c2c2900d151a2c9c5348a1091d330ac7ee88f707fa326c0a68d030a1e40ec1668ead0d9e317c3fd83b511d2009404d888f1116221c46288d5114a22c44df896f17122bd46ca834d019a2b5c2c4812900de07144944af58372078a4b7cb0112de21124dfcc2b1a063f7428788f707fa326c0a682cd1d5a1b3c1da87fb18be40ec47480251116229444788c5110e026c2c280cd069a2fcc0dc890383c606f438f8a331bee2c42474c301060a0d3401381b9108a223c5c48c888d9f30ac3fd83b50112022c3678a5311d22dc47a78a6291d30ff42278903182e23a24c1c7d5106523a652d8c7714c51b3e4748a7321be26fc05f88e914e61b3c52b8c2b14de260c5258a6f0d9e295c4748a7318be30ac3fd83b51922202c38e871f0bea299c3368af517e6076c7ae4af58686290c78b8a038f8a166a4dfc6cf14ae23a4539806900ce01940238043008a317c61583b5059a0c04182833f03b6437c537898314960d0c521876114f227bc53d815714ce324437b8c5b0e3a1f0c34e49838ff60ed41be8a63182232444058a5f0e3a1c7c2fa857b14ce19b434b832c91d3317c1da82cd15ea02fc180835114860d3c52983451496011c021806700d2011403288e913060c140ee81db067e1f7c3678a57140626fc47b8c2b0ff63244405871d0e3e1a042fa8a6f12520b1464f8a5f0b963ac44688946993f1a5c37380d3041208d261dc5cb12512bd661583b506fa2bd452f8c1114c52bd63678a5718561fec1da857b1e02202a474c6cf14ae317c61587fb076a0b344748a5f0af63244405871d0bea2ace2cd89c9817e0c140ed890d8cda03fa474c8e90ade296a474cc2b19221fec16689290cbe1b3c52b871d12f91b3e6158d690c0a298a0dec681037902d60088c9f167617d41a58acb016a2d243a0857b0c26455c5a7871f0d9e26a43b08ab3168624346c890c50932167405f8ea311d124360088c9f167602d45a487410d9e1d844d48ab30c262d3c38f9157069617d44d089c911d32bd415f8af5110b1c04020829b010a1322367c0110d5902d63a080110dfa0d2c2bd91570c2a1b3c3b1890d0ec21f4c39a8ed10ce62674131888525a606cc61d87cf0cb2178c00a80b511d11b3e1a5801116621bf458b813f0d9d329e135813d05da0e9a64fc0d70cda03fc0f9915700223a7a41ec13b10791b9e37380c899273cac19785ea8dbf1b7c06445378cda035c07f4533897e14cc29b85ce991323140f14c87a26228d44058b4e8e7b13cc39e86171add04be2c1816d02d204bc27d80bc98f7034c2ce4c67803e19ec2a4432d81b20cb2632c1e903e6018c099911894bb160c09e85f11f322d8a296c8210a5a208a115d08b045631943188a5d02ae2c72632cb1f0c622caa296c52d12d9315e2a6854309c51bee62b8d9e88e72bd437d885d08e531266248396989f0bb43e74c4b898a0bb24fdc371005e27ec06f8cab1f6d312675089a0988b12b45ae49518afa166c2cc80dd17262542621c0d30b3530de0c8801a985f0b7c39d82530b620d5a2a4c7150e32152427e48fb874210b4215801488fb11f447d8744981312e42d945e5810a020419785e48a771f4c604853b171930b65858abf16322a9c60d8a8c984f152c6044c2386ee1fc2122cc670489306e2b78343059641d25fdcae70bf62bca5fac6dd1d092fae3b1871496c72d8c2c785ed0be2151c00a4b6382762d8a5efc6ed19c12dae316863517bd084e066800904252da60bd8d2918f91b2e3cf86ca959b1bb463d47b3842a1f4c839449d893a0d2c55b449d863212744d787b315c912760088af5159a117403a849c959b004457a802f15e61fdc5fa8bea8f6700bc3d98ae916d6395a3d9c31900222bd40178acd0bea165c3098ae915e618d43fb84b3094a1ecc1708bf5135a30ac40583ab13d92b36017857b20ce306c695857b00222bd454280ed095e1294031859b05c201ec5fd81eb159a2da4879830f209a07ec13980210469306e2bd92b697f72fec291917e97f7414c3ce4bf58af636cc412917d07ea4acc27987330c2217c434b813c97d72e1457a4b69867e0dc45b48a8480fb0b7403e4b91839a082c1854ae182ba007256fc7571d992b6e2b7907495b31c7c83f4ad78bfe30fa569c6eb18f51ebe22982a90f5d27361b689cc8d63101c70f42918d6e0a443584acfa0fa202a55ac0d30231270e37382110d951ea669689b88edf1dbc3d640b38dca157c3d4401d803a063c00d401d8166063c00e4691910e014c0ef86908ebb323c3ae89c2953b429c19a4a838dda0322527c1bb03c128a60ee868c8bbb30142ee8ee8942719844ab8c2b1252313417a8808933f0efc49845598ab21e4232ac317223d1946339899e8c8b194403d440195aa372c3b08400893f036424f45b98c8a3122200c5b9080219545098ad48cab28a43c2865494531004514802f15a62b3c56d845d17222b7c2ff85b914d2085c7af8ab515c22b3487786290e3a329c89d45b9950628a42dc401783b6005a514cb550801234e33686f5190d11f63c08ed68803100456a88d308fa399437d8ad1027e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c47b82cd10f2223c19988b7118a235449481e30516029c0dc923c849f30ac3fd908d076a202c64888f7059a16240618929025205f4127440f98561fec1da803f101617d4648850f0e3a346436788f718be0b341788d95060a0cfc1a8802502aa21e4447888b116e229c46a82130b12030c494824f07ea071451f8b2523961a5c06c8d0f1f862d0a0e2c40f0822071426b424fa076326c12781c48dc730ac3fd83b5002e202c648850f1a321b3c47b8c5f059a1724498860318ea276c50d8879111e222c45388d501fa36541828351042503f661587fb076a202c3018c910a1e1b3c47b82cd01fa1b8a3a0c259207506f60de892885171fec1da82cd071245b414582588dc70ccc494432d82821662120cf39164106fe3308b0c827328dc4fb8b80807f00fc0088c2b0ff60ed44058a3919221c74008866d100625f429f40fd8b963ac40dc916c807f004400b86cf11ee317c61587fb076a200c16680fd007e2c844f18b191c4a3244405850b0a1e18145d3888f1116236446a88a5027221545fd834f173e0c0434282130fc2314c7dd4139802203f4615803f163232443b287fb076a202c70a85f50e3a23dc1668139037e0fd481d823f0e2a1f0c19641bf8022210c42387c50a8e2aca09cc7170e2608fc3e18d3d070d00fe00880fd002e1b3c61587fb076a0b341be8c911016142c608850f1c72180c51389e70eca222c01f8ae910aa04e201fcc5f0ff60ed4166834f007e2e7a09cc9e7144e1c7462f89d920ba2afc36883451b5a00fe5cb803e81fb30ac1da837d19221c7c0df40219fa624a200bc017004230ac648824111ee1c7407e81390e3e2c9c7a78b1a88e7142c3938b348667099466c81bc865b0cb442040fd8fa22144646876510860fd40cc903b047e1c5c2a380fc802f090400b8c2b076a200c643432d90860fd40cc903b065e08fc2a387168483005c3a0801704821bac3e980b518be0ed4166857b15ad0906010801700222cec05a8c5f1856255c1da82cd168600bc330857b0b36166405f8d3306022b5c3ea8c9115961c7c1a08473169106fe5958c11163d04e65958f4f163d03fe11f81cf1aee0e1a010cc5f1856008437b87f1067e32447008bf28043005c62f8c2b0ff60ed440182cd0f861f143e886f71922202c38e85f50d3a076c18280bf0b3606fa00bc8330272005c86f8ae8802f04e401080170272008407f83b518be0b3418280250cfa30ac3fd880b1922143c712837d18221e14419881f0d9e23dc7a682571d5a096c206838b023e09045738efb157909067b084ad0dde15ec88c832d0f6a2ada010cc2b0ff60ed440585f51922143c38e8e2506fa304409c878501fe20cc36788f718be0b341208aeb163627ac42e8f4d04ca3ab4182840d017e2b046698021180d090661583b506fa304409c88330482437c573424198561fec1da880b0bea04e407f8c5f059a15ec77c8c2b19221c743fd83b5101617d434b80ff0af6142c2878e2506fa304441986cf11ee0b3401381dd0d02223c43c88d5116e251c08f85ed0c560ccc2ee87d51e52025c094806f0822090481d4333881a383481d80a70665177686f8ab6893f0d0c4f88dcc82731b3c47b8c5f18561fec1da837d1922202c28781392452142c595884513e63044304888f10f20d2c46a88b7158a36dc206834320762fcc7d0833384b2093e0378128827330ac648871d01fe20cc09c88d315d504e661587fb076a202c2fa8c910e3a03fc62f82cd02722c9c37b866d0d3a076c0f4830502823aea09cc1391006207c07f847d049d0cb6336832c849f30ac3fd83b5103e202c304837d18221b3c47b8b3313d62cd44b48d191ee622c4467834b076a0df4560824f1b6e10344d78f03207634ac87981ff0402090209ccc2b0ff60ed440585f519221c7407f82f106fa1f4c09c8c1106662c6c2bd86970ca22b0420686eb184625643d48b0c86670ed462f866b1856324438e86dd0d3a076c4a08d9482731f4c6158c910e3a317c1da8b270dba19ac34e8bf51846076c2568a8d1b2a0d0c24f8abe81ff317c61583b5059a0bc4474802f0fa604e437185dd201a2c9c3358c910e3a03fc0ed83050666122a2eec139185648a44b7885d185648a44b788e9005e19cc2ee496f900627e46b445dd91d200bc61586eb0fa60df4648871d0ec61772371c13911d200bc3e98c2b06fa2bec648871d12de48a458086730ec6217437185dd8bba1c524b7cc2b0ff60ed440585f519221c74712860713b600bc3678c5f059a2bf436e866b0d3a076c6ca8305067e277442e8b011a321a5c43c81e9114e20e404b80cd06862ae209cc833103e30ac40182f106fa04e2474cc2b100614fc6b4483391ee30ac3fd82cd1a060ff47ee871d2076326c11f88e912de28444df883315fe00bc3308c3b15f120ce1fe88f71856340c41982cd0af63f742fa871d207608fc47489bf18be0ed437e8a6915af1fc42cd833f1bc929a637e857b076a0b343ea859b017e04fc534483398563f74681871d11ee0ff481d823f11d217d441987c30f8a1c5438c8767156740ac2cc4a699d820c02419c8e90dfa30ac7ee8445103e200c71f8a2510663d1c4d78d2b12de30ac7ee88f707fa326c0a68d030a1e40ec1668ead0d9e317c3fd83b50fe20cfc6008bf3172e2ebc44381b91bed284661583b50b0a40344988b19005e) (q (ReplayFast.packedGroup 6 0x298406c421d85ce0872132c2bf0412404a12dc0d9094a24f2127c3bf1da5084e252859883d319ac06741e3948616f452d41c99dee298a0e2c4a50b3906f682382ae82ab03f4743414d829a180c300888e829b202c40383c30e52223a095c13516c5042e4aa899b0d1620240ed83ab233103f659880fd0ec23c4207ece9f01fa2d5459d40fd8e4603f45a48b430da6198474f8585166227fc51f8b4f0e3e042c5928a350ee644c471f8c4906f6435c4ae847b12be06ec1a5891108722b2a085c0fd1d3e02d42bd85990b36129425786ad056e32d40858063057e218a085c70106f20adc02080d31202018a07ec0fd1d3d03fe1bc80df1f6e419c4d4859d104e2c1207ec6ad08ba437c37e876106f207243ea813e818713ec176406f8a7a40aa010c0c3007e01ac01080270d9e23dc61587fb076a0b341be8b311822324440582650a1e21e419988b7125203f40378009037236e2061c03f00d630ac3a18b3080d7030c61587fb076a029c4058c5f00d6182470d834f15d103f661587fb076a202c01088f72076326c0dc80fc818730ac00b80a719221fec1da880b0a1e00841328027037a1b3c47b82cd15e20ff481d8c9b03720534447896b018624a407ec5cb00dd030e132872c814f03f401081db002e30ac3fd83b5101603fc03586090c060b1458c86e7202101ae6158c910ff60ed4405850f0042099401386cf11ee0b3443c888f116e2354199892900d6030c037800903720e1c1c58411025101be0108c2b192209943fd83b51016143c3678027111e235443c88b711ee0b344a380a7025201bc0be874080d71fec1be800300d600145138c11057103fe07f81bd165503fe0de8a33018630ac64887fb076a202c287802104ca03f401386cf059a4034712888b110e0ccc461892901fe077448140ff918609940f1800900160e142bc40fd837a005c07e8b4514662a4c06185c5021503f661583b506fa03fc07e812b1822289c061412b98561fec1da8803101614fc2c2810b151503f601081db01fa172407f8c2b0ff60ed4405812b02aa18142e28a8c82ab042c543412b985632442e480ff0ff60ed4405850f0042099401386cf11ee317c1668585025637641808e1b10f2223c45388d50216084a095c5851856005c648871d0ff60ed440585f50d2e03fc37385c9058a143c0108265004e076c36782cd06b608d410480970216281c5468a8f1c4a0774340888b10e224a42b88a88821730ac64887fb076a202c287802104ca009c3678c5f059a0d4470e85c70c1d03fe615801719221fec1da880b0a1e17d401082650e3a009c0ed86cf11ee0b3454a8e39165a1724373900d1c4a2c0c44788d506660b1449480ff158e0d6c11a82090d462cdc0ee8697128e025c12740ff8042009c6158c910ff60ed4405850f04ca1b3c43c88b7002e23dc178837d1b6e029c0948f030256127a07ec72f1219030e0108c2b192209943fd83b51016143c01386cf0c0603f4445402198be0b341da8305004a06f43678c2b0ff63244405850f02aa030c33e8f4d18be0b341da830518561fec405858d0041027e1a28abe8043317c16683b5060a1fec47b8c2b1922096c1c5809b023e3ab40be809f0186202c0aa871d004202fc6ca833f10060df4085834506a224a4066865f114622c409485c918222afc29f86f301fe1a7434d81e9095a036405e92951519042e00b8b03004230ac648871d018619b46b8409f8186317c16683b5060a30ac3fd880b02aa17d464880bf1b2a06f400b86cf11ee162404f810b04b63ab41c5817d0b9604a445a88a5019a0d4477a8b20821719f40aa850f004a3d32061cc5f059a0ed41828c2b0ff6202c0aa80251b2a030c2c4809f038a042c066424f90f222dc58185650bea047c2e58129164205c42f68fc7065d071661587fb076a202c648850f007e1b3c47b82cd1146229c45888790a16096c7568b3b071610442e581288187317c16683b5060a30ac3fd880b02aa324428780251b2a005c367892901860d440608a37166e3f4c96f40c38ff60b344948c2b1922317c1da8305101605542878021004a36540de803f002e1b3c47b82f101862cdc5158b3b1e9a3d0412d8ead192a0e2c599809b0cd2199c4398877116e229c46a81c512620332061cc2b0ff60ed440581551922143c01286cf11ee0b34285850710f2223c45b88a711aa084c4a385ff049d008662f82cd076a0c140128d95037a005c36788f718561fec5a28a331922202c1a8850f02aa0a2c59a847310f2223c44388a711aa084c2c480c300410a2e0de83b518be365400b8b45068a2b14166830518561fec401880b0bea02fc19f88f713f2166c07fc7c90f8a1f340a081e901fe46120dec6cf11ee317c61587fb076a0b34648880b1a32143c1dc8585081e180c0de8d95060a009443c888f114e23540858212837b103c47b8c2b076a1fec68c880b1922143c3678603004e223c46a828b0b96231416681bc881f103c615801719221c7438f87fb076a202c2fa83b90b0a317c1668b21166e272477a43b998561b3c00b87b513ee00fc58183b9119e22c43fd908d169a1b8c1da880b192223dc62f82cd09ae0c142c480c3049e24a40e283888f6b1b8c207cc2b19221c7c3fd8d19076a202c47b840f09ae05348b6828b0372400c46844d7804e30ac648871f0ff60ed4405850f1a32) (ReplayFast.packedGroup 6 0x2b143e880fd11de1f1438e8e2b0c2a324c03f8401026a16b203fc7d50fa203f4477848b158a43942ee40058faa11cc2458ac50f8a1f0c3b380051bc24c7c13184f90c2a01fc2f84005801e000c3ea848b158a12543b385291e962b0433087d101fa2afc47787f715761f0c55e878b0bf600146fe8713028e1c7468d90d71336305c4858c770526174c1c180a502fa3912002c003001e1f5455f8abd0bf61e2c2458ac5092a1d9c2948ac10fa203f447787f71576273c3e387c309ce13dc27785cf06f6243c45f8729135a269463b880b07ea0edc1d584010cb2001418244958f0211ca245c47310061f547a587d101fa1e143c08faa88e71f5455d8ab90b6a2afa21cd0570a2e319a170c8e515b9086e5a68add167e2cdc56386611c19071638d85470a3101b63ff9246806f1bb4339897a806b2be43168afa80670b843e680df0389000e0018a370872287a001c06d126a287c0198037000628fc0088a230ade135c2d94003800628bc6c3833f144e01b449a8b950dd2287c01a8033006e18d42d985bd0f7e281c1918fb5141d01b60368a17143e289c0018a2f0dd21f4c611850680db266c50f8003145e00d401980370696283c51385bd140e1dfc50582cb06820c8c4788d2b117a26bc6a4806d147e18d465f87b70b6501b6008884b144628ec2fd90088007000c50f40058ece38d2001c033006e122c511856f000628fc00284d70fa216cc5138937185601b442588531476285c3fc85fb19d63144505406d800a000c51f87d108e61faa002c0050435001e35181f31b55000e10d8003000b28dc36b86d5146628ac336872f1ae23e12001c0370916288c2b780330c7a16cc49d827f197626bc49b890f18561ff40368007000a000c4db8a27092a28cc22e8a3b0bf6173c2e9850f1ba6202c395872902963c12287c48b144615bc01980370c7a16cc65d89af127609fc51384951466117451d8937121e30ac4db853a8437122c511856f0d4a00d40198037087228dc10d8a3b09ae16cc49b893b121e09fc63f86b70d7228ac32f8751045e143a29dc00f0ff217ec6e9880b0b9e174c133850502963d32287c7f9144e1c4c2fd8e4689af18b4513421b887228dc26b845d1466122c511856f006600dc4258a3f1c7e086c0bd44d7887228dc2458a230ade11cc01a8033006e23fc5158c7f12ce22f43f585b30fa218f451f448b891610e451b448b802228fc2398a270c6a122c49d8cbb04fe26bc24a8a3309ae141e2de8a0689af117451d8fb5141e29f468b8a16892b00d401b87530c4e1aea245c011147e289c31a86a5005e11cc01980370b661edc3df85bd140e3ed4507848b1ebe0ddc8908a330e8a28ec0ab8a2a891728fc01a8033142e32f4201926688e710e43808a36887316ec51344118f92103e338866f18f5035616a80d4863316d457c424f8b0604cc05e41e3892a2a9a0e4c43307460e840968b931032212c125881d1b562d4207fc253049604dc09684f100c50236040808311f615aa045c73110b6206460e87310ac21bfc81740898dfe4172034c1a921e237aa032cb8b11de2082023c465047608f4105914e808b261c6548714807f1d8437586730eea019404480690112004401f8b190b7a2c2201fc0890eea19cc569803f0087380c55f403f811240cc6c180890dd61dd433987d30d9207ec10580650022011c1a3808b161603b402288570fca2a9c02187e3080200fc475408b81121bac3ba867300ca004402385fb0b7a068c1a386eb0fa61b2410586c71bae215c3f28aa3098a0efc56782ed07ee1002044c6eb0eea40cc3398ad30fa61b1c364820b00ca00440238a85151a2a2c5408a970bf6215c53f8eb31bae02fc0a0859d16aa085c26284c7095e13f44de4047808e2a2c3fc8a96808f011c034cb1500cf16f459740658fa61b1c613853a808f1fe44fe891a808b2bec375903315d21f4c42b87b1154e2cbc29f8eb30ec2122a021c6730fa61bac176804301fa1dd46fd404396161fb4574804315d2244c18c8cbd135e34ac02287611f35011642b883e8087003c339881f13ce289c3158e3f042a1ecc3b092bf05be0b945468dbd154e2afc00c8b2e801f0234521824f039229cc00789d314f5003e0e48a7306f2003c0218a6f0dfa437c3f88a530f8a1f1c3ea80ff149602245234043801e29dc0328067008a01a4021804703c627bc0e48a7302ae1d145334089801e29dc1df87f701120d04201808b07733d24567408b801e29dc1df83411da6318c84b400f83c60724539824f0116297c8908613001e02345218b0713c220ac5d588131d6e254496780d2811b0ee452d408b94b6022c1dc8a428117093c0e48a7308ba29bc0328067008a01a4021804703c627bc1bc808d14f6022c36886d30fe21e04533408d83923334539408b94b60194033804500d2010c02381e313de022c04686f0877316f4531424f94ae296c2da8a6283c707245398d8703c60724539808b01120cfc1b7837906ea0d8c5238a4314a6292c20182cb08a2241c6958f7114b5078e0e48a7314f6298c1278a77109620a40f1424f8772294c5318b710ff217ec20781c914e60cfc1b78a471376093a207c1c91b0e29ca1dcca7b039240cc539431789660c5c516438b862e3ff21c2c31716c10d46162837321450cce1e887c714ca058440c430587460ae609880628517))) (q (ReplayFast.packedGroup 6 0xc1dd453b8006003c3d3451b8006003c28d4019801e000c00c40f3801e03ca287c00319f1089600182248a0f003c5d244d78006003c78341c18006003c0e0449f8006003c6d74409801e000c204449d8006003c73c4151801e000c0a8449580063f4a245c003001e4382239c0031d6110ee00780031abd0fa60078f0887cf000c77543d7800638ca1dcc003001e39521dbc00310ed0036001800c8707000c439437f800621b2189c00310e10c16001886a84df000c0078b7e84c3000c007889683e3003c001889280e7000c0078072828b003c43c404f801e013a09fc00f111504b60078ba68257003c44340a3800621a2036d08b027e2202032c7d3005e04cc095812d00da1f443e387c30e020dbc3fa886300ca09bc8ab931f1c56337491281f1265609b4189879f173a165c7d440658fa600bc380812b06de1fd43e8806d026604b443180fd0faa1f1c4fd92650fee1e0400287c50f8616642cd84a501c201ec0318e2b0492182c3ce8ed12466100434983ab0ea207ec1698065014626bc4d68d2b1a4e23dc1938389023e33a4315849d068e2a245478a910cc21aec2d78e0c825b184c21d92ae8257003c03687d3005e04cc3c080050fa203f43ea87c5025a11743098eb7025602fc2008d990d26483441587ff236213e43cb8f25135e26d42f688e31a56220c315832f06420c7c8d4874d0bc205c44e58586825b01b43e9802f0f021f44096908b10c6220465a813f8b7a1e8a096c7d30faa1f44017878100da04b4380813f24ca1e5c6cd8003001e00143e880fd028a279c5858019151905160078003077e00143e880fd08061fdc3c085850fa61f140a289df15121e9c0d183b8828b003c00183bf08061fdc1658cbf0c6a16f44d789ad1996271c5478a9111c634ac61587290e5607047128a99110d04b63808aa3154e270409f8aa082571f4c017812b025901b60a291210fa600bc0998781000a1f4407e87d50f8e1f0c86f91091102422c31a806d22ae0afc44287a301da127c2008d0b107a4a9c1fa841b012a00546958263135e3fca036c7d101fa44843e9802f0f02437c440908b0c6a05148848701000a1f543e285990b3601b490684010ba2491c27c840d135e26b478a8d2b002e01048f941458fa600bc09987c7101904ce3e2861118b101fe5748b6b15c901b63e9802f0fa21f143e1806d00c213cc89a826116ee324c6e4854b0a462f8c6698581015901b63e887d30f8e1f143e192e70836107400a895b09f248fa002c7d101fa1f543e98f4b000a2b2422e8ac50ea601fc200806d005e44846da89b511060c14890882b0e9501b63ea8abf0faa0014564845d15761f4407e8abd0c7a1f4c03f840100da26b4487878b1e963cbc0a2813315362f34182c7d5000a2b24127c7c70f8a0f5c1f38fb11b5631620a2c7d5028a2aea03fc7d101fa3d2c3ea8abb000a2b2422e807f02562af43e980751536051c55f878b026605163c08bcc82672b144e78ac1128a04ca095c3db0f8e1f143f4812a8267003c00186610ea61ff40bd89af1362364469388a10f1e35cc5af91c505a23afc5cc407f8faa001456487c50f8601fc2fa916917561cf42fb8c59157101fe3ea8005159201fc099878b15761f4407e8abd0c7a1ff47a5845d158a05ec4d6890f0ba6047c3e987c3172646ac55f871324f2018c2a185b51572186c2578526826711743e987c50f861fa45c98b7680ff1f540028ac908ba2b147a587d101fa1f4c273807f005e13cc096cdbd00c501fe55d8abd0f161ff431e83e902f500163ea8abb1e961f4407e87c50f861fdc239848b158a2afc477849515821984002807f157a1e2c2fd812d09ce40ac2e78943121e22fc45089ad134a31dc682880b06fe1d442008659145a2d6a096c00f0faa2afc03f8abd0bf61e2c0028f4b092a2b04330848b158a1f4407e88ef0fee2aec4e787c302661004127824b04a200540b8812d1bfa018c3a884ff1a0a0a044d789ad114230ac4878dd30ba61cac052814b1fc504b600287d508e6122c56281330802093c128801504a6092c55f807f157a17ec3e880fd0fee1f1c096830510160eac1d18145156e0efc2c88a9a860b1f5455f807f157a17ec3c587d101fa11cc3e387c51336305c4858c3502da3af2127c7c70f861c6438d8e2b02221e6421141338faa2afc03f8abd0bf6122c56287d101fa23bc87185dc80ff00143ea847309162b143e880fd157e1fdc4018abb0f8a1f0c182807f0ea234144d68c2b0266324c38c85f522ae202c12590df12c904ce23987d500fe122c56284230f8e1c3c09991b7049e4a14200424f8faa01fc55d8751157e1f4407e8d05135a1f4c3e38021153627ec2de8a8082671f542458ac500fe1c3c55d8751157e1f4407e8d05135a30ac3fb88030f8e17d42f1880b07560e9c200896500421fcc1b58a9a80ff0c143ea847309162b143e880fd11de1f1c3e187150e2613cc27d807f00c63b44135826d049604cc50183150bea437c3144133880203f403d80d31536005c86f890510e901fe00780030faa11cc2458ac5092a1f0c182871309f61c540028f4b158219843e880fd0fee2aec4e781470c2a093c200807f0e521cac4438133036a33e450180e1153636644508f0d0bb904ce30a805d04aa04cc6df8ce8849f1f1c3e18ec504a610f4444824e860b00143ea84730916) (q (ReplayFast.packedGroup 6 0x1f44032913100b62b945128e3f01fa001465e89ad185633ac55187c70f8a019c074cfb901be302a033c0a1162a1f44032913100b62b945128e3f01fa001465e89ad1856243c58487d50f8e03e461f880b0ba610041d5811f0746163c22081950316357202dc7d100ca02848988e3f0fa61f0c02d8b0b1612289458a80e900ce30ac48781091102070c07c8fb30b9e1c74273871324f21bd40208c5683871f44050805b0fa604243c0888082133d7c074c05b02122a8c07481a581421f443e987c70f86069444040e980b604240748aa28213016c54480a10fa22c2c0328a250fa60bc42e18af70f02042444040678fa203f4032805b01421f4c58791311c7e26b4410875321be2c4202dc0a100b62cbc0e182f10fa2019489880050fa6019c54b8f5f06d226bc06a878121b5019e050806680b7070c3e880651c7e087c00282cb01fa07dc2b7836b014244c43ef824f00b60c7407781d102f6437c42241d1935e26b44508c2b121e0cac33488071016173c18983c7078a141409f405b83861f4410f81f7049e074405087d306ca15bc00282cb0fa20194050913101fa1f1c2768401070624a445c88a1135a22fc4d0805a870715bc3e880651c7e03f41c18937135a1aac2d943838ade1f4403280a1226238fc00280fd0f8e30ac487880b0ba60eac08f8c35074626bc1fa8d2b19760e0a127c36b03a207dc3e8806501421f4c3e287c30bea17ec2cd8599151a03741278b27045e3bc425a854901a60924031424f8cfa093a1b5c1d10fa202843e985bd06cb1e04127d0df2115087e3e98b290b7a1f4407e87d3165207dc2fd81d10ade019405091311c7e1f143e18a910f023d7c59981ad0e3e353c1bd875109ce1c4c4ce89e5100a1a1a0e8d00b01421f443e981d10cfa16da0e8c7d30c1a070c3e880fd00ca0744050853f03ee15bc00282cb226238fc3e387c30ea605ec6a78281135e26b438e87270e4a0eac1da83c71142243c19584010cd2174c2e78d11023e1bd434d83a3074e163c10f869d094e10740e585b5012e00544f385291e0907de0328b19063202840328b2316321f4407e87d3163a1e0458d8157163e3d7c4fa41c3838602840fb8b2f0b7a03dc54b41f78fa2028407487d3049e07dc2de847d2115093e07b8dd683ef02843e8836b01fa1f4c0fb878117ed07de3e387c520ce466c06f8bcb22a1070e55380e71ebe2a82073c7d101421f4c55389c108fa3daa050c00501420b2c169840100ea442400280a105a6100403a82cb15462a9c7b5800501420b4c200807505961f440328699154e2a8c07e845d155a1f543808aa50b7a29fc02083790f8a1e0478d8aa901022da40fd8b6e814311743e880651c7e001407e87d50fa6028472187fd00ea2c745848aa5163e1d4c073818315ce25b489989af1a56349c3c082ad163616a44cb40e780ca1f4407e80a10ffa2c2418c8912814311743e880651c7e001407e87d50fa602845c289af038603e445081f71bae03f471f8b85135e34ac12780e7107e16d457184030919093e07e8b0b15ee2b9455185c308060ab454480e781d60de407341f788ba1f4c03a824f06ca07dc0df43658fa6183422e8075049e19840fb8d10849f100403287d50fa238fc07e87d3170a26bc69587c70f860d946bc8661034a27a20e1c24f03850d965618b0e83871f5422e80a10fa2019471f80fd0fa62e144d780050b0222840788781037d03c63ea87d100ca38fc07e87d3170a26bc0028581114203c42018e270cc21e0457540f18faa1f440328e3f01fa1f4c5c289af000a16044508585136a220c69588e3135a03c44f38b29154e2ba441f8483012a0d0407788a3201e028c6a18303077a0332078c8a10fa2019471f800501fa1f7c0e180f1063a0d944eb40f1914234ac47187d100ca38fc00287d301e2120c57682ad01de12543c08b32890732ec69586690cce0c1407783838d5e16ca0e1c7d30f022882078c0f10682120a078c0950b0a243c18f8321038603c4077838309072bb43308b5515d50e0e451900f066604ac066830106060eb40518b1d0bf2140c2e7812709060e0c45b4581970a26d444189b3106226bc69588e3135a0b8c2c0856f15ce25b42d182ac8b03277c5858b09161e2b94588832b0aee100c60982ad06821d4c0ff900f060a0e0c45783330256155c2fc86db1b9e067c07a4333877a3c9a050c0650142060c07c42e3954615bc55240a190b2060c72c80a10fa2019471f800501fa1004706806510b20ccc2c681831d3a1f4407e87d30b021d4c1718afe8b0311744018b3d0cc21602199c859000a1f4407e83f5081a0ccc200458d8fa2019471f80fd21ce0b8c3e9858d0306382457f458d90b201942c4c6f51ce10b8e42c858d05c63f3440b42e38b0a216403287c30b220b8c6688819179e3b542c445918fa608ba2c6c8590fa606fc2c2858d196a430a2c6c6611cd106fe0df8b0e8b131f0c2908b7282a30d040a88d2b0381161e182812a8b032cd422e8b388af307c4095410988ba1f440329131000a03f458a8aa315120d0c86f8ae5080605346c683bf02122b3a0a6c9df162a14ec55140d596822ce45918ab10cc215bc637400380060352007c00f029904e600781388ad7003c34845438006003c56f411d801e000c08e44178006003c20b404d801e0132029c00f00a5054e00781528777) (ReplayFast.packedGroup 6 0x2e6c1c1426986d603243ef8a0d00820d845a884af094a018c1b880d3041207941198269070709d4633437186c204647e88265252904ce1b587df16a2053c506813304190dae3ef8a0d16a203741b4816717050836020836105320054106827100c612bc272851d0b3104ce3ef8a0d00820d845a8932701f62ec423a811b02322c3c08081fb041206a406f8b0d01a62b9450484a5069e00b427040c98fbe2834020836116a20adc54181330532032400a833581f610fa14cc04106c20a640318ea7094a09c41049295156909c611c827104750a66257855d09c904ce106823b056a0a6403191570266096c19a40c98fbe2a0c5a88a0d056e01041b080c9002a0fbc0d740c98fbe28341b080411506089c0088b1716a20adc4ef806d01f606a4568811915ca273406483fd017e28249758b15069e146a113ce37087a0cbc0c6811a819301041b08613044e3adc7b482b710ca12bc2528c5d00c6034c064881c86d30d843c343658eb209ba18cc31916310d26002906e86332c242de8a8b062f0de416b43098cf619e463d42d7800a32c216ad13710450a5e2098f7884bf00145dd424f86620bb2040c08501020cba10fc84f1cea2d42101c87f1a26107c25b85470a960c220fbc2611192080a0f6cc1d231507ae48e8260820312cc08041d9800a0b7c12987e483a3032c41a88370aa1035606a84ea800f1be418b8c39000d072e0a0859e8387018453a41c18ce606963bb871a82a320449228b92825f207413e8daa824f0a5c58840f98ce635aa078ca8d16162afc076883e81d3001419780150d7a399a073c0df06da010483391550231038633a8f7e81ab248c13740d194da34b47ef40cb886a10da064c2091129028633683de811b300c40c861b183901ee06e816e80e31d4476d406d80ca15ec5ab84fb0cf23cac8ab824b113a09ec7ec4065827601ec674911900220bb47d1841d0496023413b903f085a019403687c30e2a01c40ec86c10fb901c609d807b2232092c674801105da3e8c20e808d207e01b43e187150ea2019430983ab032a0fd42fa857b017a034c0089265011e3a1a036c13b00f633a430982ed22323e8c20e801100ca2184125808d04e640fc0ca857b0be601c42b687cf017a19cc38580d301921eac0364065827601ec6748613223200441768fa3083a092c04683d3075610b40ca83f50bea15ec03280fd0ada02f405f80d324ca1fdc405899b182e2094477807f029a3acc65f8aa680f70bb42bd8199032e34d40658f2a80e304ec2bd807b00e202841768fa322ae44647958197019704ec1d18fa309e62d9c09780628143137c5ce8da50d2d01ee2bd806500f6455c79584fb16b901ee032857b188a04ec03d8fa30f961bdc5e9407b802204ec0cc8ce91e8a1b74377882d069101c62bd80710b3a04ec0cc9119032a15ec34a84ad09be0bb40f680bc80e304ec0cc8ce92232165c36f8f4480cf1d5c789405b8b0604f42f840598c16414c125813d064900e65968b13249218b40088b20805300a44378aa5154e2ac42fd8b7a80532d2c71c8087155d00662bd8b62801f379c1f48c80800b028400c8ea5014200643e98b2f001e01943e880fd00b644c40028af3197e26bc02c878101a90066007805b00ca00143e880fd0fa600a44f38b1916522ba42b78403003201640a88aa680331f440328e3f014244c402d80fd000a00a45748cbd135a243c61589af1a56003c58c856f0fa62ca44f380190faa1f1c3e287c30a7e187c87781c10b4a202c2e985cf0e3a2a9c1d5811f09ce0dc426983a30b1e0e9c8c7830f088209ac0e580d1264e018c25190bf092d00a6007805b005200e42da8ae28073019402d80a10052006400787d1226200143ea8059153e0b2c01c80f08053006400787d10142016c0329131000a03f43ea8d17135a30ac014805900ce17ec675803901cd019e02c87d101420194898800501fa1f144f18aa519d63d2429d40598032028403287c70f8a03a2014c0050fa203f40078d17135a30ac0508065226238fc29f90e321de202c67583c107860c643e880a100b6019489889ad185614fc40583ab080203e448789af126600640838e3f0faa1f1c2e985cf023e14141d1858f088205c402c8127116a22dc4528145019600a4630405980ca028429f80f9135a003c3e89131000a1f4c16b80ef125216d41c18afe8033375c3e8805b01424994007800501fa019c02c85bd13ce2a9c00c8ae880cf1f4402d80a124ca003c03291311c7e001407e87d30f862a2c5428a91151a271c2b784031a2e17ec4d68c2b121e1e042e985cf17ee2a3c27386612556364c5d090e310161c7439482d707861c4c0958423116205c40934059801e1f44002806500b601c42b780ed014244c471f80fd0fa61f143e187810212019c2fa85fb0b3616645948ae901c212942578661080632f41a3807b00c638344d781eb080234ac02c925e821316f459340718b7a2c62033c0ed0ade16f44f38b2915d22c9c2018cbd21de1984394872b135e26b45d08cbb1856243c16a82d70b66202c2e784bd09760f0c782400f8fa2028402d8065226238fc00280fd13be2c2c5848a2515ca2c542018cbd135a26cc4da8c2b1062220c6758aa300ce2a240d283470346373c6eb878508a2113412f83c30f022c3468d800f0e522374096892d00e2156a033c0a1162a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb459486d510dd03d604180610fbe2cac7a181b10da21be43768a8309ba1f845938b291632070c25c898b132219842b7892f1b4209fc49481fb132e0b24974889503922cc200ec7df141a01045a880e31fa2165c0738061017e036c50480130b762ba41a785f501d603d40998b2b1e861b4437c86ed15061f845938b29163200740e1898b13222624330856f125e09fc5ca8929029e0b249748273052a0e9a0a7c34f047a08cc37681fb165231f43f186611ffe2cc455f8ad5175631e2099c6ff058208f207ac0eb0fbe036c504834f002616ec5068b5103b607cc135827904ee2c9c07a8e8119420074099830305920e9c974413399422c642b788df18be24d44c58b6d16561bfc6838f9d1c7e302207ac34f1236322a073c7df01b6282400985bb15d20d3c2fa8b5122ae36ac0318b191d02147449783bf1a962dea071c0dd02ce1e1a06dc7df141a2d44057c04106da03dc05780e681931c742a440138fbe28345a8814f0192004c504906701ee01041b680af81b62732009c013015d025e58a8b0d162222041cb8c6880272aec1a28133161a05c40718b1116da262c4ab86d90932010408380131706025c58781bf22b61a340ba871f03b607ec58a8dab01ea0dcc80e4171817e004a071c6ff09322aec1a28133161a041c0b88b0f037e1b543f0898b12ae1a340ed801317060bf42fa817503f6038c1608dab22ae2c5458487f916f505d61a286d50fc226245ca899104fe0b2c35b8c15063e1f8c711853903023d8c456826082e3053c2cd80978dda17d402084af15760d140998b0d012e018c6d5915702ce2c54584878701761fe41b980eb131a2b946c68b111b162c5c0c483f50fae1dac21e8848812f1bb40208abb02662c3402e809704e20dcc07a8b11058208dc13c826b137d03d657284a515760d145b68989132a2e544418171017603ac8b182ad19ea0fd407a417195ca01740ce81af0316061c67680f595a20bb47d1409780821294165834502662c340a781fb0416025c5888b6d13122e540f64097841e082c0fd86ed0082062401e801515ca43c408a819d030e02f41768ad10df633b2009c041094a12bc24c8b0b15760b2c1a28133161a053c0838013012e2c3c0b88b110db22db407a886f13162624031867312ae317c5ca906503b605d42cb81cd03f6082c0f6c31f0fc60fd407591b3022a01a40c68ae51bda3f7c58b41cd808208e4071837304ea2b940b983ad162a2b448f785ee82eb19cc1d5859b22d2034c58a820b076a497c56841719576025c587810716160b2c1a281330026010425284af029e03d403182c102e2166c06981cd041619dc1854171895e2aec165834501ea018c1608097161e041c5858133002612940b8874923de2c240ba8ae51afe13340f6830111be305c5368b1704cb213461e41ed85960eac6838b1701a220640fd86ca8313131c2af84e282eb00f42af902e82e317d416082cb05e22c540e18011162e06240a6808715ca0eac1da835120222b441058ca681eb0adc06e8b09170617d430e8167162a1e1c3fc8087077e03d204bc10716160b2c1a28133002612bc58686d5012e05c403180dd170618740b38b150f0e05cc07ac37315c9025e58582cb068a04cc58686d50cc21a940838013008212bc24c814f13be2c4478a80830a521f84437898b13120eac4ab8c5f113e2e548b0915b03b61c74390871f162a207430e85971b5646cc0f680eb0ad604b40a28321087623f420483c8802712942578499161a0d14165814f13be1f7c36886ff0dda2a0c5888b0f037e2c245ba886f131626244c989950756255c6158c5f113e2e54418888322c2456c1cb801303b61c743908b15103a17d46d581ed0ad604fc2398097125217bc6358ad0812f277c390814511fa22a4615839707560b2c3e5867b012e0c141958c6b15a20f240ba80f504960d7c1d04175859618cc0ba865d0f120eea0f6c3bd07662b94568824b03d902be0a78309157604cc586814f0b3a02fc0208599145a02bc7ce84e51d4e147403181b1058205c436a8b0f098a2e4463d4171858201041a282cb0fc221bc4c589890756317c5ca830303b6404411b8ae503f60efc6098b15162e1d2468340af8dfe1b440a7859d017e16645858abb05960d140998b0d0fbe2c443f0886f131630ac62f830303b62a0c5848397162a36ac39f86ed00820eac17881711032099417680af15a23fb41d68ae484cb0104177824b04fa08c415a81eb264e0e920f5c187031e046a0b8c3ab0f9e1f7440c8bd1109e2b941d683ff15a104ce0a784b3081e1be488f40c98fbe28345a88361008204cc37f86ed0df22c445878b0d019205c499380fb08ea046c08c81fb041206a406f80d315ca282423b834f182a36843aa875703d612fa064c2690fbe2d440a7859d04d204cc37c8b0d16161bfc58886ed037e2c3c368836b01922c243ef8b51029e277c5068b5301be28241c1844504ca2c5451287f90e3e0e5c624898d12ba26844d181df03ba0bcc4508d73050611cc2ba857711b60c1415789111131099602083610b32186c6d583df04ca31ea1f7c00d12310e0e06f8b0d16162c445848041029e2b940d79153087e262c6158397162a166430d8dab07064a541efc73f0cf23bb426e84c3223a433400a42b5856a09d400a84c3177a0f4e29e847e87070d8410481e50466) (q (ReplayFast.packedGroup 6 0x2c642b2849100c645a45c9892f0dfe032497483eb1252195c4d68e3f0b8103262be814104a6415c6148513013f132c5f8406f802616ec3ef8b51003a0e14593802d165219840148e8100ca036c5048a0d093212bc252806301ba0adc2cd8b190f9215940a0892f01ea2ba41a7806f013e1bfc5958b6d1ffe262c56a8957175633cc8ad406f963224bc0e780c900dd03d61b9810c813f004c2dd87df141a00a47408b5100ca12bc03182b71632037400e8385164e00b459486610082036c5048ae9069e027c398881d12122eac0b28e8725d22b541b48ddb1741027e24c8b290cc21b545958f1516da02144c582c712ae08dc0ed868c805b1f7c5a880291d02019400985bb003a0e1459380db141a1bb4339802d095e018c06e82b70b362c643e28141125e00dc10581a7180a1b243c38b2b0ea21dd419f80f4805b19cc37680410b42166427280dd0282018c8b48b930416144c82b88171daa0fac23282368053019400985bb0fbe2d4400e8385164e283402080db1412027c2d080bf01ba018c1968029005a2ca437684e50aa6158428f85131656415c38f86d915aa0414010823b12e63b0a016c91b070a2c9c02087df0cc2043c753855d09de2a0c2938bf116321c742a6856f17c600b2087c6610d4a007c48d80410fbe132c7ce8bf10dfe2a0c85d90fd16562c6482b871f0ade00b69748fcb09a100a600f85a1017e246c4018385164e01043ef81fb041608241038b29157e1b541658345020a05cc574802d099600547ce81a9264e2a0c111846b075600a2016c0410aba00b45f84105867e0dcc1b08ae9157e0b2c0b9409f80ca004c2dd87df16a200741c28b2701b6282450684af00c6037404f81330082041408c81151eb60d840ce815b15d22afc56a8021120a33b2082c91b100604140ce81ab021e056c574920b069e1b845958ad5214600841548c70820b0da43c39163020a0dcc0b7819515de0fb2099c0dd01cd046e1b092950671027e3ef8a0d16a20194257806301ba051c24c80130b7600741c28b2701b6282404f80e78282166a071c21911761da438a409f83f616ec48d89e7036a082c1048b29157e1b5433082cb068a01bc39587290256143c3e0889111e609fc19185a918fd01be0fd820b04122ca455f86d522b60b2c1a2824c80cb004c2dd8065163215bc04f8e8112361f7c5a8801d070a2c9c06d8a09141a01bc36886ff0dda2cac594908b0e3e284c4c591530fc22ba419f8345157e109c12d84250fb20d7452a8d89002a050494a8a3d094a19e46ef406f80ca01843ef8a0d0082038c88e8f9d00de138a071c09f0fbe2d4400e8385141a010400985bb01ce0504071813281cf1f7c5a8801d04261f7c506804116a2004c2dd801d013e039c09980d3023504ce02e806103ca19ec908899d1c5609d47a185631e2a1b0c11b411b8fbe2d4400e859a81eb3a1c71f86d91271039e1c280411d4e129462180e380ba19ec1249211133a0694715877b2115019600e87df141a01045a8857b1506019471b88ec80cb1f7c5a88a0d003a2a0c04f80111d0e15ec740838501b6282400985bb192613ec071908b05821cd477980d303ca4b5496e901100ca0fb2071c7df150615ec2dd80410b3615ec4f380bf01a607941058651046e2afc15f853b15d1027e3ef8b51003a2834020809f15063da475b84a501a6004402e8061172619ec1248ed1102e2f6498f8beb0f3e418a04fc7df16a20074506805d00c245a45c9826d18ce05042cc859b094a034a00ec0130b761f7c5a88a0d003a0dcc1b08abf013e038c3098b19125e15bc0038b2701b628241658ae9067e039c47c890701ea226c4c48f7d16da1b4436a8b2b16520b043a482651d0e38fc5ee40f5963224bc02e806115d2010432f866116521bb45c980f516563d0c5b684a50bde262c2a48ad508b6317c136898e81eb1bb402081890ec637f4815911d1f39039e16588e318aa22847be8b6d0cbe198433f8b2b16522e7c3b1865915a9038e00985bb15d217d43ef80db14123a040e1891b002233ac743899b0806363460b85a6813f1f7c06d8a09002616ec506801d06c22afc165837315d20cfc2fa8b5122ae36ac58c8e810ade24bc1df8ceb16f627544d086d11142197c33f8655164d00762fa87df141a010406d8a09002616ec5a880e3003a455c6d5806316323a04257851d0ade24bc27286d10df21bfc3768b2716562ca4330898d0e3e201c86b89a105e6303200ec01d0fbe2d4450680e301b6282400985bb057e027c0738b2908b203d437c8a83164e2c640e1856f125e04cc08d8abe82670f8c00985bb163215bc3308b2b057e1f7c506804101b628240998e871c7e1d4c5b483e503f62b5411982e5083237ca099c84f08d9046e594866105960d1480040f58082132404282990535039e15f806100821bb449f90111e8609ac0f28279094a01a400a84c707a6138a04fc01d0fbe283402086ff013e062401e409f802616ec00e87df141a1bfc8ed8b27008204cc13c826b03b60d440fd8b5101c6036c5048b290cc21b5461881c301ce126425285970d1a0dc408c8955157e027c075928681cf01047ce8ea721fd00763ef8b51141a038c02080db1412004c2dd8ae9069e3f4405f85930b2e039c00e811b035e062c0f580f50dfe04cc7ce81f304d6079413b8b27074a31ec9748ad5098a) (ReplayFast.packedGroup 6 0x5c3fb85f522ae4b4c0ea83ab1016266c60b80091049072e42583d8839305b41f940f180f203c20dfc141188505c633d8170804f067c203844c804b009401383068377100456e41b981fa2d320dbcdab02d1038e07182a10f960e820dac12d14a1027633d8a588133027404c40df81be471a072c3d9102203920d7c81d01cb039464b41a790862f3c5e041298eca21343988d070252210c5d583db0f862f3c6fe419985a20c4a0c9c5170e25062e1e582df06ce0c42032c61d00c9006e4bf8b670326057c00d4189a0a612d435081ef061a072a0b4c141042605a20c3c7c50f92050410583b0830b0a940cc854f002903fe128824b01fe005427784f70571044e20d811283031ca4096417781be12c208ac0c902ee0454020820d05321f242be856300de132a08ac6ff022905de0d4833482eb1e34286850681371be45a3407f875a0b34483890511c623dc180838723a60a340bf809b029201fa0b9c31900262c820b8c2eb22e105be4d0899b1a56305c41288c082d305042cc859b095e2224031401987b2184c00c82ed14b905963308c7f052207da021c31700862a0200cc6130032204c34b414f8dfa0d220a1c85f234d04a62198431002a1dc439881431792151c094871682871cc43e1871502530e3c40c412798321dac61989c30a96032a08cc84b0b11045614c80910029042e5748105800a29c463940f184a625fc1e68c668133026419040d78a5614d426c40c7833a045a053c631182e242c41282931a02174c0be8416812f00143f8407f825222cc137407d800a29c43c94071826e0e8a033c00517d9016629881f1255900d63d48e8e805f0dd416b4017862e4992005c42f1c690026001862b0c8238fc07e8009006a035c29b866d020a05dc76a84f318c9002600190df0c56000c3208e3f042a1004017867301fa001400b81e3014e26b400480c70dba1a7410e82a711de40840388b8a8013000c315864101fa38fc10a8401002e078c05389ad001200bc33980051006460c00592290dd6266c47a806711de2e2c02c875102321b22033c4630ca1016631580030c8238fc01786eb01fa085420080a7135a0ed43398005081a2e2c08a87510981005e31580030c82005c71f4035a306000c3f6881f000600148ca8157111a464a00bc94f005d002e324840a8013049c5954003802e01640018e6f0dee002c0f181f50011002e00b831900ce000c737807f001626844cf8b550069002e03f83bf00b2005c0018e6f0dee238c03e88ef0016350a03ec01700063d94737406780b2005c0018e6f0dee0c643fc807f10062894033866d045e3e540f18ceb1342238c6aa8f6511dd019e00b80031cde1bdc02c800b83b60026336822f0d39000e02c8143002e0c643fc825f1c7e214403f86610006245c0f1871f0da62e241df89a11346266c4b88d911a4e35cc8628c4d181e14bc0ee8009161618cc130826f08e6002c637814303ee1ada005c7f908f20dfc168889a8013349c2b7863f09ae22840fb82d107d21ada001c0590286005c18c87f904be38fc428807f0016076c00188ef0012019c316882f1655019e5858c49162100261d583af00fa10042178c7915c23102001c00b03b60bc402c8143002e0c643fc825f1c7e214403f80090c5a15bc31f863b13ce2cac38f8c4d000625545ea83c107862fbc4d184cf100e07c4300812a80170dbc02c8143002e0c643fc825f1c7e214403f862b001618b42b7863f0c76279c595806711de000c1d583af061e0b7c20040038da61c7c330880912e226844d1826103e236444508d731186000c49590c5189a266424d825d0ab1019e369871f05e2198416e8cff17ce042c1d58169113620244b889a1134609846c88d73118631340788a4e80170bc402c81430cc219f400b83190ff2097c71f885100fe200c3158b0b16222894319862f012e1c7c3698c491342268c4cd8d911a4e35cc47a890b00ce0984461891d001223bc67f8be7075605a407881e1001606ec0db81b9029e1d4435a85ab0a65053e0028747109210041fa838681e3200c12b9089262e0fc2004c01706322c2c317863304be38fc4288b110e3e01640a1807f0da619f44018097134635cc0338261118622b44d388831342349c6958d9118921984002862b01e21d4442483f500120f0412e87910cb6113a004c1e113324414004832709560c7a078c6b32112441202cc017007e38fa00bc25f1006004443186fd069623bc02c840101fa01fc1a480f503c6005c475890501e204344e24059802203f43fb825f1006218c03f8005042a15ec036862b257e108c2b680610e6a092c96984430fce1c5c02c813d0bea13e40f18fa319d600541fa89a10afe34ac47782ad1d6603ac4664143965204345874133876e061208ac81f1c7e18ac76f811482333d4c2ed8ee900e104563fd83891b6e0b245e288ee821f035c469410d8c6a18b407e80110631041600282150af61f9c65140f5800a314206dc3791491030e3b285df2256210200cc57b0c2645a409a8fad01860062064c0dd01e901461f08051103901be1ad82e70422392a006c7bd059e0b44346800d253d019630d8dab0c262eac0a18246805b12cc2088d7080531f242cd401d8dfe1584272401380ca004c2dd87df16a200741c28b27141a010406d80291d0200b4594866100de16847b4859901ba))) (q (ReplayFast.packedGroup 6 0xbb469c8c4e80db1f2c17684891139017602e806d05da1f2c00c8e350496050403a808f8e262de42788a2d00c501d602e806d073e0e4c17687cb000a006471a805b04a205041a580ab002a023c2438075171a03945c9864d0b3e25440b180b7033501d603682ed011e121c02e87cb000a006471a805b028201d2055c06d05da130c047c05d0e1201b417684a5066101d62cc8a310a4a064a036c0191c6a01741258169003201b41d18e3502820174125816d00c614842ce805d04a201d400a8005003238d402d824b1b5601b41d181411906191405588e70c9e023c326819a811f001422f84670fdd01d600280191c6a017402d8173049636ac00b87f900da0e8c0b680630bea0eac3f286730282328c641834b0086020c03a80bf0c8a034c473864f21be27043d182cb0c9501d60a08185017901b602e8005003238d40a08c83049604c405680631796001400c8e350fca320c014c0ad0051016e128824b00da4afc8ab80150a8e3f1c02d839f2105017600c8e35000a017403a87cb20720bb203acc83027a0ea202ec0191c6a001402e8075190602b41d4407580ea006471a81410f960bb438d80798912166203ac05d0032281403c80751726189203ace35192e1c548298bab1a161f2c33c80ad11cd017603a805d00f3149428b871680bb006403a8a0500b901d600c8e3501cd017600c8e3502820014031805d189e44fc32c8a150b39017600c80630f960d4c312802880330d2c002801907360e740c88c8300ba04f405687e5026201d40e6802900f2072c5c9861b0452188a03cc019073a0174002839b190602b43f2834b032201d40e68029026204f403c862509de452c38b407980ea0d2c00c839d000a0e6c641805d028204f405681310322073403c80170fca19cc65183910086258c07e808f0e2e1c748a5806304f20c544e0822b084101e6715871700f2023e27e902b0a2e167a03cc2290a8e2f6a03ac00500320e6c02e87e50ce6197c641813d02e6050465180ad07220fd41a580430306107c835888d01fa270444082cb1741017600280190736320c1ce856d0cf615ec61b805f0a9201740c1811300ea04443bb822f130901d6002856d00ba107c2bd8183226203f400c81730aca047c5f184e71c7e176448789ad22f9017600c839d000a15b42bd839b190619ec61b805f0a9206441a581cd0a3207141148c8d039602c200cc005003201d402e856d0cf6094c1ab807918ce415c04e9111185214542898113235e0f3422e8783000a082c37587f1045a05c203cc01900ba0d5c129867b000a15b40b9871d1746005c03c8113083e0f3c39b80fd0b6238ac3a88777031101e602e835717461c741d582530cf6007c03a801907ea01e404791af0ef6071464680b196aa2612047c0170012332c07e405d800a023c6418399071a0b2433c80b100ea00640b983f50696010c081845d07b2072c71f80fd04521ff441289ad121e01742fa881122221c5438c878309ce123c2e7856f05c62c2c572834101a207ec37486cc80bb45a402e81b6820700140478c83073219e4058814107ea0d2c00b81030e361c643a881cd0e3a10cc07e8c470bea084a081c08f0282006427884891461023e058814100ea00640b983f5069600141768b5d189e197c339808f0e220e9c085801702de0f343fc843309fa151c646810282170eac0028141189e19cc32f81730696010c22e83d903962eac40a80fd0a2a06fc3fe91b10b3e1e5c61689af017e26ac4719094811f00140a08c4f0ce6197c5ae82ed016201d400c817307ea0d2c04784330396005c3fc825f10a2040e08185f50bf606fc616410382e6005c3fc865f0086040c05f80d3034a26ac616410382e6005c3fc865f0282010c05e80eb122e040c63d849902162aac60f8aa88217362c08541a59d66042a047c08f000a050462782ed01620d2c114816f235636ac0d28015032a3a6c4448b9322d20e3c38b41a5853a163c5d1871682df02c41a580050282313c32f807500320fd400b81a502e603f43fe8009185a05bc2fd89ab19d6042a0d2c2ed02820d2c06981bf017a070c0ca81c911c1023e0028141189e19cc32f82ed016201d400c83f506961d4438681cd074e10cc0ca8e9b105a0eac07e80d308ba005c0b987fd185a17ec04740b1800a0694058845708aa1fba0d2c41f01fa060c00b8113003205cc0028c830cf213dc1cc871b0e3206943a887670e3a08bc0c4c1f9211502c61a58043083e00640c1841d028201d400282ed16ba313c1d3865f0ce6092c05880bd030a018c081800506ee1fc40d58a6b146106160a08103179606fa058d13102e60fd406990df13821e8c60d888080eb001416f8c8300ea0f2c83583570162191203ac01902e601d400b87f9000a0b7c64183f5069606143e48565028207641ab83ab20a60f546178751054a0734041843301fa208c4d68c2b121e073c21c90570312139c28a85130012173c2fd8a391c161c7c5958a1d099647d426d41cf9302005a0c2c00505be320c1a5856d2132191405e8195030a07340e7838f13d9073e19287172296414a0e6c77d1fed0616388832520a6145c28a859e803300142bd856d003215ec089828709f218448ab85f31a16092c0c283a70f96098a00cc06d00220fd41a5822908823fdc00c8ce900da0cba00cc01101fa00142bd856d0032) (q (ReplayFast.packedGroup 6 0xe04321832e80b7000c5068003005a2d4202bc003002205cc589856f007200245a58e390b9d0156001801102e620041be876513b22bc459687d9162600e45a8856f005a2cdc0218bb7109221045a580cb1c720ebc608855f1342266c48585cf09ce07442638b3f0cc2228416680af155d00b6397802c80870d8437f8041044d00fe376829e805f1be434d402b85da01c2012c71501fe1c4a00cc00310ce210a00bc00310ce344a007c855083e0f3c162847117590026001800902e61fe474140098006004400487f71d0d00260018e82800b0944215802a800700bc02a8105062e002402a801908020d2c3ef8003037201fc1d6804307ee00145448977120a008400b884b177500261a5804300fe0d0400c8401001e34ac02a800901ea1f7c00181b90022245c0b983f71b3201d400280950ade0c840778025062e2a4438087b1002e17ec500803101462282012c7df000600fc0dc400f8fbe000c0dc803f0fbe000c0dc801900aa01fc20083ad002205cc00480f50696245c4d08c11002e212c00284f501d21c0c3a8804307ee241c79a80250ade0d0422582ab00ea23e48e981251d9e366403e8057151e271c2f386610da624a44b0800e80af1f7c00181b90032015403f8401075a00440b989a11822333400b4025999a2a22001c34b008601fc00c840107ee002402a80750006241c4d78f37236231dc3b08a88800701fc1a5804300aa0d0400c8401075a0fdc03a802500ae18c431b8003151225dc5f280788007015c0018017103e38fc02a86390c6e18c4012834b0086006420083f71a5601fc1a080f51b320eb4471830101323a3c083882b07723d8c57b8eb511563b249464057804a0d2c021807f068203d400c8d991a56100474780eb075a238c18080bf00ea37343a689b506f2220c0638cec804b01fc02b834b00860d0400c8401075a238c1fb8d2b01ea36641808099004a015402d89b9135a26d44418333012e375c2c282250ae2198c14440978696010c03f83410032100402a83ad137226d44418ced033a238c69580f51b323a3c0758301017e0de408b405780ae0014586810914e22a3a02bc34b0086006420083f70156025c6e68057135d025e40f80f50032001471f810f14e2369a02bc34b008601fc1a080f5003236646958fdf03f6238c0558401075a0fdc03a8dcd0e9a26d404b888300ad02ae1a5804300aa01fc1a0801908020eb41fb80f51b3201d408689b9135e26b44da8d3111c6008444181fb002e112c15480971bae001e0038384812f1bdc00c840106f208d40ed8d9480eb006420087df10021ffc03a407f81ea01540028a71135501f6008811880f301fc5dc407582e600440dc405b8ffe0ff474a400988ba005c10b80fd029e260c07a80550032100400489ab00b63902033c02109090176008817280ab015402e405b804226b202ac05b08ba005c585801908020d8c1b7805501b5017602d86fd012d016e1a5805d1616016c08380190802116c5248d2b135e019c07e87ff2361019e02d810700322c2c52488eb00ba01d4033801680eb0064200800500423144553406780321004008817310022ba402d8043068e0b4c22d8b291616212c2c48b270cc22b6a02ec03f161603f400c840115d20ff4375805b020e00143398839006e0cec52480b71a5626bc5ff8bb91e8e05cc3a880670c561b24262820b0172160c0cd85ed02ce06ca02dc00514e22a3202acaa7004223aa014c2cb0449006e38e84e706f5006600c807d15f62bdc2de8317150d00661a5801900ba1d4401485650af605cc0a0897f16ce057c08f801b0306072c5c980fd1eae415c3fe852d09ce3cb44d6401b803200a40a08b670af625fc08f83ab003605cc2b2805d002e1fe400480f500aa190407e807500b6415a03ac71d198645f202dc0fd00121fe43a884e700f2176202acb6712fe057c078402980ba1d4400c80050ada015402d82ed189e04c409e81370e1a1df41d080290bea0eac07e8e3f00ea186c140801680eb2eac3124029800a15b402a805b0052313a02dc055003200146418679073e01d438c848900b62814791405b80aa0014641839f0cf201d438c848909e2139c2b6805b023e16640b9805d0ea217d431281cb01fa38fc3fe85d500f341044104075803201540028c83073e084c5028b930a4a1c7402e8751002e17d400486251a9e02d202ac00500ba006403a80550e0a0e9413d903f0b3212a47484055800a006402e8075190602ac02a80790b39024e05883d880f312a4036806280ab00142b6801900ba01d402d81730156320c16f82c90cf211dc3a8834b008602fc04980d1002e002405687f900f2092c128870f00c613fc254824f0b322ed425c85f501ca1d943ba8a79035a06945548aab0da60152072c54d09721d4400280e5184639ac3cd86bf0f05039607e80430ade005c3fc87df0e0e26bc4d68d4f050232ec450890f04ce3cfc2d985d30cca0c74077814b0b0d01e633c83a50e322fa403c405b80b62e72056c00519060b7c551801901a2005c1a5804302e6289405687f914f20692068c3d912a202c640a8dab04960e92056c17301fa1ff471f834b1616001464182df0cf201743a880190086005c512814d05022b9441083ab184639ac4d683a50f3630ac12581ad072e018c58684a9176902ae002801900ba01d42528a2c80eb) (ReplayFast.packedGroup 6 0x2ac00480af100e353c86b815d13361d443ad87590cc6139c60b89e50c8e13fc06a4045800601140878013067e000c0a58045018601740f08081059602bc09b871d001202ac1cb899b032e020416580090156017406185fb03de0e5c4cd804108d206a43be890b0012017404b80570ade139c44d865f0cc2267403c86ed1765065e02e80411bd6025c836856f0852065c44d8ded0cc201e20f7c05d021a01e433080a9a1ae15bc04b4045800607840a581370026046402280a91725072e33087531d1902a6064801c808b030c0208081059602bc05c871d067e002405580f50dda19cc04b8039015207bc4d68821137231dc3a881bb07ea38d4022823d057e1d3c28f81ca83df2d944ab8c2b1252142c40492e502c615c402782f91232128434740a98072025c0ab80c3059602e419f87bb0cc619940f78c2b0f4a16d42858d1b10124b940b18095027e17d417d81690626089c0d280ef023e02a20f7c7bb126e26b42dc8e2118ee41c4130831b123a12042d941cb8a4613920a5c1e101b60d1406181e101b60d141a1807f00821be40a581cb025107b60c2871283cb05fc0d341e386a21bfc16282a305361db401e40858dfe0b14042855f0ede0a6a0f0c013016106560ca906c83b304d40b941d782d22d820eac7d90f9d040637c838b008204020e8c4e30a9a418a0e7c34300fd073609e8172839716d404b41c9834e48040b941a1810202c40019094833f06840cf8578838b243c47b8f2f024236c20e1c5f90bfa127a0dfc9971a5205ea0dec185034d012e0de82b28093012c024408f8cf2023a000c2cf000100463df8010804b02740124127909a049a046c84f011906ce2e48620835b172427e41738be205ca0d3c5eb02e506962f68172827b04f40b941a38c2205ca0cdc61502e5064e30c81728323178c0b94135826a05ca09dc13b02e5062e30981728313185c0b9418589f205ca0c1c4fb02e505fe279817282df160c0b941698af605ca0b3c80300122e220b1c803001238920a9c8030012202a026c803001233aa024c0490099023e2be808e800300040a940118f720042023c461008d0476812811c82bb1fe41bd414f8ff20d520a6c6ed05b5052e1c581008237036408d403b81b200ea01ec6ed007901be376806e81671db40594143a07e0f7209cc6f923b5024637f809080eb01d400e40ff84a603fa032c2eb00c904de7a0807082534a3c04a4119a39606e208bc0410dda08441738bdf04e2290468741118f960af2035cdcd00d626b2001c0031f0500e60018038821f000c10f410d8006080a085c00302710426001821a820f000c2aa410580062522081c003143103f600190b681eb000c8f240f180064752074c003220d039e001918681cb000c6b140db80062822068c0031419032e0018e7c818f000c67240c380062cb205cc00313ed02de0018af0816b000c43240b180062b1a057c003168902b600188608157000c5a540a38006219a04bc003162502560018b028103000c557407f80062a5203cc003167d01c60018b3680b7000c5ac401d80062d4200dc6b1052607c2007c003001e2d42008c5cf0bae05fc875400f800628340018075002205cc02d807f001e006c038844500121d943c28013165a2d2c59b8b1314322abc71c86610ade202c4d089a71142220c166801d03760d8437f8041044e1d1a03ac003015e2832038c00300262cfa00ec003088a286440589a111c62abc59f866113ee2b1c7c182cb1a8622840ee81df00f211cc0d086528037006c3b282e90ce61f5c0088c6d0a121b946f1902b223a3274110801c80ab000c0088b4b15ba38e402b8bbf187d006e007844500221cd400d80550fae01f43d082bb180a3ba45f0405580062834001801102e6016c03f871d003601c4009805480e3004c001800916962cdc59f8e3916260b84330856f21ad015602a8adc8037004c001873500b62cdc04080710cbe198459f8003002205cc3b2807f00122d2c0078e390072006c3eb807505be1cec5a8408180060044120407980062b1c2ba85770ad21efc4fb844514322abc7c18d55044a07740ef81a308e6194a038c76500e21d1c0018043141901d6001844500f22d42038c00300fe2d2c38e8009002238e486b82c90e662b1c1658aaf20a6000c5898b2d0b7a2a5400180df16a1003e001805b00fe00243b2801102e6004c5788b4b166e27640388b13167e15bc33080750e3a38ac00780031c720b8486b40758006016c03f8013166e2bc40388b3f0cc200440b98b130ade1d944ec8855001201d4170808111723e3c45f805709ce157c8d080c30e2e0b0c00a40758006016c03f8013166e2bc40388b3f0cc200440b98b130ade00e43b289d9158e2d2c71c8009148a01d43e18aaf0e260b2c27388b9117e173a040c00300b601fc0098b3715e201c459f8661002205cc589856f0eca276442a800905c222e445f805709ce030c04081d680ff1d94094884d0e623294683809507c601fc60e4095909a329404a873102521d94008816d07d609cc1368143227e19e466b9158812b1cc442681290eca43a440c90371f6201fe0d38517225101f63eb879480f305043eb8c6d0dca378c2f2896322ba13144248137032e00ac17690b30179006e5f1801b013901d63b28a450f86107c71a8b8f031600940ae8e2a80e321543b287d709aa)))) (q (q (ReplayFast.packedGroup 6 0x23ac1d682cd00ba200405883f719da25dc2258333033a01fc155807d0eea19cc02888df11ea03c41c3811f047e1c5489f88112029014635282cd00e2161418082ff03ba02c440080970ade203c02882051196229a014c6a500be004c00f802901ca01963eb87750ce6109c642818701bd00a6019805f01b6004c038801f03760b3405b83ad18be0bfc0ee81df11ee017440080c3017202c41fb80f1070e08fc03280af0052197c3318b970d061dd424e871b0bf2155c2738510805323dc019805f01b6004c05b801f03760eb402e8801059a02c41fb80f118be030c03880b90b0a24a4090812507ee0eb42ba85cd0b96127401485571e6a254c6e740658fae21346198c1909ea165200fc05f02b201b43e287cd0282007c0328253011a0224068804100f62e4c8b4905718522eac85d809e80f701941ed815b01ba01ec8b180ba811b1dd471a8433006d0226217800b16ce1df40c78209067901b602f81590066036c0098071018e034405a807900b60f640a88099102a36ac30d8065049625d404680b1011223ac4b08093035e0e843a8806d1a3e3202049c0b707ea258c21982ad17f23494075867901a602ea044c03301b602641ec88151b56092c4ba80b10596186c0ac8151011a01e4330889f03b604bc0208089035e024c3be81d1046207aa044c04112c610cc5fc8f1b011202fa05ac0b500bd031e02e833f026e3474172842f03aa074c07140b5816a312c5e340bf8462138a05ac7d70eea19cc5be405f82aa017c0198585016a1f140b481411eae1ff400980b9016e020403881bb0186025c7a383fd075a0b3412289af135a2e8403f88e311ee0714330866323a601e409286ed041600a460280cb016102d60198013010202dc02f81bb075a0ff43ff82cd018601c405c85850072025c7a38e95135e26b403f88e311ee03c408f80b51742071409286610cc601e401480b105ce2f1205ac033010202dc0dd83ad031605cc0d2859b030a0cbc21e80bf031a10fc0d040458306011202fc15500be3d5c0a081690aca1f2401987fd002602dc040807107b245f412980b5135a1cc4063890f20ae2fe405884e72086176408f8b6680bf055400980710066020405b809700720f6407080b50ffa15bc08b89ad121e031c05882e50232017c068411987b217d46d588150ba6092c08f83a6818f1cc45ee865f018e0ffc04e81b6822f03843fe882522fa0fd408282e501c70d4c0db405f98b2166c5d580dd00bd03860c583d9016a1cc440e80cd1755037e794828b0f9d03360bf8173007b00f409d842281970d8408b409987b231640a88ce6806700cc7d8861b02ee0342030c61b02d201842cd403381a200cc06f408989261514044408d836242ec044c77b0e2d020e61081c080bf206c02f881c80c305fc0e4405f98ba02d2028c099019900d60288c310c36017c06591691726195c22b846108ce0f440dc80970376018404680b110f600d2030c6730d4a01843ed80e514aa2ea408d40518c360142022c4a501c100f609a81291c0e04f2016c751015e1d4c0f6807880070cfc00181e102ba0114009808101060b1409b805d023200e400e802d008200f437f8351053640440448bb303ee081c42d8277015601ac07181ba826f004c0018083026e022c05541378006020c1628013008a057409b81bb007a1bfc0f1835105361eb445d82070ac2342c07141378026025c0f080810106003c08c863d00d504a60c186790e250426209875f04020b52073c1ff038d033e33b8d7c8153008487a4083803a026c00980830372017404680ab018602bc0f080810596011409b871f072e266c485805d0156030c2fd80090152015c33084e705d201e2041c083002600e2041c013012e023405580af103e057402081e101020b2c0228003067e030c00e8101026e03d438f86ed127e19cc11380831a3603546a7899b0ea2305c0f68dcd0375020e2fa85fb02d2020c0d281eb002902360228003019e307440e813902ba0104001833f01ce36ac15f808d04d607dc3769010811b000c0ae80e7019204e409b80cf00260cfc08481a9011a197c330913f03ce01e2046c0130006011406180e7011a04640c586310ffa17d40f080810596025c2b78ba1114238341fa89430376350404941099b5630740209007032a37aa073c003021e04640948003019e057419f80e70006033c0c98063057e207c09c8c1d02ba01140208013067e025c01c856725aa053408481f702d62fe40c8416b8f9619e409e83a6829b0104376893f0ce6020c7768015029a0ca2073c1b30356039a09cc003019e30740ae833f0272018c0d58f2101cf05ac3c340cf80c2017c06786ed03d205740fa80cf00061bb40f9805f0082011c8b440cf802600e400981f5000607cc02280cf0df2213c04b820301ce0422101c5650ace316404a41f791764c3a067c06100be033c00181f303ea01840ae804500820cfc5d984651039033e33680ce83e707cc0fac61b003907ce72c80028323092c44e8113032217a20f7c185022507b680b8673013a1c4c0c2818302fe044c00a8d0b0055073e3ad8364832f0a5c7108365104102160b186091a8d020e339877703d900f601e80830109052e389865902fe018a044c1e3011101160ae8003067e052c02282c500821bfc5d98279047905760f085bf039e020206ac63d0ade) (q (ReplayFast.packedGroup 6 0xc7a00ac1690ce610641728edd12fe0e8409d80ff027a09440f38015034d00ce04180af0e3e374c06380b925ca058c09680f1007a02c200ac0150182377a012c0390372020404181bb00d6022405840098026025c01c81b9018601c4041801d001200463528035037600943c280111336305c04680d307ea050403785fb0ade027a012c0830e3a00cc33987630bf615bc32c80250e26139c04e890f117e26b44d2808d02a60fd41d583a3011e0bb201ac1b90102020c03580350161002604080830b0a01e43308073001201de1be84450022266c60b808d01a60fd40a0806f0bf615bc06580698596029a008cd1b1ba617d403b400986fa19842228083017200244cd8c17011a034c1fa8141003e01bc304856f014e0b2c05e400981061ca4395837d0cc202e40b1812b119e004405882cb0012090c03489af135a02fc28781dd01cd01a607280b503e100460b1808b0e521cac1be87850b0a01a42fd801102a501a60b48068803f0df43c2844501a6050400f806e8193083c3bc841b04a23faa054c02111d602a43548394803f022c31885fb0e521cac07280df036a007c137894b0192197204fc90b091605f404f400980120422078c009032d03560048c98800f001c06a401b8012006a02ac00700a9015e00380568033001c00c40598012016206bc00901ad029e00480a681d700242dc404b8012012a072c0091a01038e00486b081c300244ea40df80120a4a06ec00711cd036600383cc81a700248be40cd800e03d2065c00921ad03260048178818f002428540c580122e1a060c007142902fe00488a0817b002444d40bb801224a205ac0090c8d02ce0048c76815b002464740ab801232f2051c0091041027e00485d2813b00242e7408d80122092043c0070159020e00380aa80c3001c051404f8012202200fc0090c62305c412890b0e521cac2fd804f0116249c1378e2102fa018405340118012051445b813f0c621984008894d12c226b43ae801f104a06d4964826e8023002448a866112ae00441958929094228a42394011921e317c4ab801105ee0bd44af906480e7001c0048661010202ac05c81bb059a00841da8961135a1d7400f8ff504c201cc13788a511aa020c0438809020e0b644d0899b04b2228447a916d02924c0a043c009076a0b34395808b02c618244cd808713aa23d40a48e7e8107001c00480ab010206ec1da80b90106022c404810705b2268406081df1b220472045c72b0301020e00483b5059a1824062808680ef05a4006806f03de05ca037c05b001a342c2f483a304960bb40318183033605ca034c05b001a49f2030c0090aea17ec27585d480b7068c39980cc802f001c3eb80370866005a028c0450ec619cc0b480b30296009404e819b034a222421e80bc80930f140ef8cb8807b001c00480ab0e3e48a440481bb075603e40b7897f04a6020c821403586b6044403740338e3a1d8c0f6401f80121d7c147400d826a38ac01e40098012001e00f808b003a001c0098061001a02ec0dc400d803a004c057803500f21d4c40f806100b601c405c801f088a030c01c800d006606ec3ff8821135e26c46c88d271ae601dc0fd80510e3a2e4c14181470cc201240ba868880a300cc04f80d902d2062c00f8e75103a30746d4817f011a12bc29387c30a8249e2006c013003a030c038803500b602bc03c875300c2198404b856f0ffa05ec5b481bf135e26b44d881fb097a12ec6c8890f1ae63afc49480970ade007c01c835b0592003404083e1107638c405a400d8592161405c801f059a003401481bb03b624941e8841902e20464028881c80c3004c00f8061021e06e2030c01300e200d40588079012e02bc00f801d0072034407b80c901020b2c034818b00660182034c56f0ffa072a01ac6ed0026030c00f8673003a39d406880f706e6010401a80c9008e3d0c5c98063094a3bb415f92d504e201a427186c5006d025604b85b5012902ee00f884f06b6109443e87d91086153c858877d1cb210f40c68143066e34dc2378ff10e32145c60e40b59b5645a2030c061183a45a204fc169031612940c181c90b3d00ce0c58032813306f40d2813b002900ce00f83d1013245a4019816e8133007c1e8881d22d207640c181850e120bb40898ffa808b05a402240938f8e0bb42628b7c81130d6c044401f803e007201dc03b065d02360c481e4811319cc3ed86ed04220b9c54e4065816e0d3407e80cb00fd017e09a806280a32e4c5d183a3023e04c461285d8806704d41ab401f800e007a014c2cf0331007e02f800f002601c401480790cc200cc02f80db016e007c0dd83ad059a017440080c30172016c0578097007215bc49488b9114222444b08973117e23e45ea8f2f00a62d7c02883f905221d5c0fe80f109763afc24e40518cc215bc494896100a1014e400812307f501461eb80510e42014c09681f10a8612f464040518cc222e445f892912e6258448f83590f22070c24f85010b9d00a6019805f01b6004c05b805d005204dc1a6807f024e032a014c05f003e004c03880b7006600a4475890500a2197c332866300ca1dd456640658376036c1d6800f015e01b435280b9016229346cf813301de025a028c05f001e004c02f801f015e0144108806480f719cc566406d87f23e02028c013018600cc02f80db016e007c0dd8029120a) (ReplayFast.packedGroup 5 0x4314330899b121617ec05c8585012e015c2b780d512be11ec05f80a507dd00160078001802601c40008005019a02dc0dc8083010202bc0b3899b182e00e405580a301621d4403d4005802a000404380130106040c05b81b901860204038801d000a007c00e801300e206e40008087002a001405b80390156325405840058f0a020c08180b70186020405c8585000a26bc4d689b511c630ac44180c725ca058c0278011028a1a1446c88a705fe0c1c14282d11ecd001603c86610106040c05b80c3010202e407280e30072025c0558f47011a037c0518007016206ec1fa87510d4e031471a80051342266c65d890b001a17ec2b780d5017e16cc05285bd01e500360a082e500b6003406e8fa30746018c0b6809902e6060c0c2803a802b000404380130106040c05b81b90186020403880b9003a00e404b801500f2006c00fc9ad18560084027804d03761c742fd86730ec6024c028401b80f2025c01c80b70372030c0598f4707ea04140dd897906c2034200ac661002a26bc4d689b51a4e30ac44192c30022009c13784050ebe274489c40158cc21e1407280e30156037c003801b04c2031416c88d71342269c0ef81dd0562349c441816508a612ec1f4819f005215cc30380ca800f1ca4395871d01c603946e080a30036067c13787510256004404289a70aa6220c3d74001802606e404080710106007401c8001015e033438f80090376008c05882cb019a008c058808300e202bc38f8097007206e406186730192001c0b4804505da00544d68c2b009e346c1d585f5013238b419781e7030a2f8c0e64015808a0bb404680a301a60fd400a4007810601c4057871f0bf6001a00ac7510ce6370c0a0802d008a1c240b081cc8023031c97281630259002604183b500d6332c05883f505ce4202000c0010026025c01c81b901860204041801d002201c403c8015037619843688097007206e406180830172161403b872b0e521a1400f89af135a238c6958c2b02c60514453800901620b2c05d83030aca15bc9818bc300dd007e222808d01a60fd40a0801f00de058c1e386090ade266c03480e0802b1b440dc8083015202c4004c11501a10006009808100e2007400480cd004a020c057871f012e00e422281b9018602e42c280151342268c4cd8d9111c634ac0248d73182e037c01180b101e203ac05a8261119207c446b82cb02ae1c7c0258bd70f220c8c2ab83d701da03bc304800107ce0c4c2b880ca802b020c05781570e3e111405c80c725ca058c0278d1b1ba604ac09683ab0bea231c01989af136236446958d73002a02c416588d9006a1e3470282ae806b1d6c0e78bd7082a))) (q (ReplayFast.packedGroup 4 0x2040dc8039004600240dd4007803a026c00980c30106001c02e8079001a003c057808100e219841cb8c4913360bcc04b856f0179001e0098079018600340668095001a004c05781b90ea6030c04184b3000e07e438e866d005d001e0098083010206e404b8d05135a00840dd800f000619b4003873912f9006e2129080801f007404d8000800f342c007824b000d005e2fa85fb03ad00563ec8bfc801f017c93e400d802a000c64a800f01a20034008c10100390036009807900e2007401c8097018606e404080b9010600540018017016e02440218067037600344d68c2b009a17d42fd816901310036330801500061e140718dc1011a02b4069826f04c20fd4224800d002217ec2b789a11336269405f890b106200a404e865d09d2016200bc01d002a000c37f8114802b00742c58000800f106469f40058bf614bc06b814e8003004c0388001000a00742c2800700c202bc00a8079002e01f200ac0c300ba020c1cb899b1216268c6b989a11a4e364438f90c506b2015c280847b1242257a003c013003a01c40408001000a02bc00380790106030c02e83971336242c339877500ae139c4ce871b012e04343ba86730fae030c5be86ed006e00fc26280cf085209542de802b00fe010402340078106030c02e83971342364462681dd0e3e) (q (ReplayFast.packedGroup 3 0x6ec1668009002201c2005c7d90006003421782e5066e006407d877c8003000400e40098cc22b64002c0bd13350006003805d0026025c2b78079001a02bc0418003020602dc06d80c3000217ec00480e9037601544d089a31336269c33682cd0062139c6b988f51216220c25980bf03b6014c06a806d01421a7c3338669024a1c743688005021500261728003085e1f6402e8c83002a0504005897f16ce1dec06c815f035a111a003c00d02aa004c066801d00f2003405787530186020c00181030072005c14040038006001c1c5801c8007001c007800300120b9c00d40098026020c00680af00e21c7c0078003000e) (ReplayFast.packedGroup 2 0x75001a000c0008013010201940074001803a004c003805d0106000c05b80db001a0004057807901620b2c04b856f000a026c03840058cc200140b34001800e036c02e800d0006004c04180b7015e01e404b856f00020cfc1a6807f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375324 : (runProg 6 (evenMask 217) (s2375324,get4 s2375324 0) p2375324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h100 h107 h112 h117 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375324 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3124 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3938,Z916,Z916⟩,Z1540,Z2337⟩,⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4017,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1656 1),Z2548⟩,⟨⟨(R Z524 u107 107),Z3613,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R Z1292 u58 58),Z4119,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u7 Z703 7),Z3839,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,(R u121 Z2107 121),Z2850⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3232 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z983 84),(R Z3960 u107 107),(R u84 Z983 84),(R u84 Z983 84)⟩,Z1565,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3403,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1715 u36 36),(R Z2592 u122 122)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4137,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2765⟩,⟨⟨Z755,Z3876,Z755,Z755⟩,(R Z1476 u125 125),(R (R Z2169 u108 108) u122 122),Z2896⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z3258 u125 125),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3978,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1585,Z2396⟩,⟨⟨Z424,Z3488,Z424,Z424⟩,⟨(R u84 Z1202 84),Z4070,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R Z1769 u36 36),Z2638⟩,⟨⟨(R Z628 u69 69),Z3735,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1376,Z4156,Z1376,Z1376⟩,(R u71 Z1993 71),Z2790⟩,⟨⟨(R u1 Z806 1),Z3900,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u44 Z2235 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3313 u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1626,(R u57 Z2490 57)⟩,⟨⟨Z466,Z3564,Z466,Z466⟩,⟨(R u121 Z1251 121),Z4089,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R u100 Z1849 100) u108 108),(R u84 Z2677 84)⟩,⟨⟨(R u70 Z668 70),Z3786,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1409 84),(R u100 Z2049 100),(R Z2829 u53 53)⟩,⟨⟨(R Z866 u20 20),(R Z3920 u107 107),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1520,Z2307,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3180 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z926 84),Z3944,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1545,Z2345⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4022 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1673 65),(R Z2562 u58 58)⟩,⟨⟨Z528,Z3619,Z528,Z528⟩,⟨Z1301,(R Z4123 u107 107),Z1301,Z1301⟩,(R u6 Z1920 6),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2124,Z2875⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z989 84),(R Z3964 u112 112),(R u84 Z989 84),(R u84 Z989 84)⟩,Z1570,(R Z2381 u112 112)⟩,⟨⟨Z391,Z3422,Z391,Z391⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1724,Z2601⟩,⟨⟨(R Z602 u5 5),Z3672,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1349,(R Z4141 u112 112),Z1349,Z1349⟩,Z1958,Z2770⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,(R Z1480 u125 125),(R u44 Z2179 44),Z2906⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3263 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u117 Z1037 117),Z3984,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1593,Z2422⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨Z1216,Z4075,Z1216,Z1216⟩,Z1784,Z2642⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,Z4164,Z1382,Z1382⟩,(R u71 Z2000 71),Z2794⟩,⟨⟨(R u65 Z821 65),Z3904,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,Z2276,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1633,(R u57 Z2503 57)⟩,⟨⟨Z473,Z3572,Z473,Z473⟩,⟨(R u121 Z1258 121),(R Z4094 u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1857,(R u100 Z2681 100)⟩,⟨⟨(R u70 Z676 70),Z3792,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u57 Z2070 57),(R u117 Z2836 117)⟩,⟨⟨(R u84 Z875 84),(R Z3924 u112 112),(R u84 Z875 84),(R u84 Z875 84)⟩,Z1526,Z2320,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z933 84),Z3950,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1550,Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4026,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1681 65),(R Z2567 u58 58)⟩,⟨⟨Z567,Z3632,Z567,Z567⟩,⟨(R Z1318 u122 122),(R Z4128 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1926,(R u117 Z2745 117)⟩,⟨⟨(R u71 Z726 71),Z3862,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2148,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3244,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z995 84),Z3968,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1575,Z2385⟩,⟨⟨(R u65 Z403 65),Z3441,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1186 u20 20),Z4061,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u100 Z1731 100),(R Z2615 u59 59)⟩,⟨⟨Z612,Z3701,Z612,Z612⟩,⟨Z1368,(R Z4146 u112 112),Z1368,Z1368⟩,(R u7 Z1968 7),(R u117 Z2781 117)⟩,⟨⟨(R Z790 u112 112),Z3884,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1486,Z2188,Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3295,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u117 Z1045 117),Z3988,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1612 u64 64),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z450,Z3521,Z450,Z450⟩,⟨(R u57 Z1226 57),(R Z4080 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1829 100),Z2647⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2005,Z2806⟩,⟨⟨(R u65 Z832 65),Z3910,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,Z2298,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3321,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,(R u121 Z2523 121)⟩,⟨⟨Z493,Z3578,Z493,Z493⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,(R u117 Z1884 117),(R u100 Z2685 100)⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,Z1417,(R u57 Z2078 57),Z2840⟩,⟨⟨(R u84 Z882 84),Z3928,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1531,(R Z2327 u125 125),(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3206 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z3954,Z950,Z950⟩,Z1561,Z2365⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,Z2586⟩,⟨⟨(R Z577 u108 108),Z3641,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1322,(R Z4132 u112 112),Z1322,Z1322⟩,(R u70 Z1941 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,(R (R Z2164 u108 108) u122 122),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3254,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z3974,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1581,Z2392⟩,⟨⟨(R u65 Z411 65),Z3454,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1193,Z4066,Z1193,Z1193⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨Z619,Z3719,Z619,Z619⟩,⟨Z1372,Z4151,Z1372,Z1372⟩,(R u7 Z1977 7),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u44 Z2227 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3303,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,(R u44 Z2442 44)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1844 100),Z2658⟩,⟨⟨Z656,Z3778,Z656,Z656⟩,Z1405,(R Z2033 u36 36),Z2814⟩,⟨⟨Z840,Z3914,Z840,Z840⟩,Z1516,Z2302,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z503,Z3593,Z503,Z503⟩,⟨Z1280,Z4114,Z1280,Z1280⟩,(R u117 Z1892 117),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1421 84),Z2086,(R u117 Z2845 117)⟩,⟨⟨Z896,Z3934,Z896,Z896⟩,Z1536,Z2331,(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z919 u20 20),Z3939,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1541,Z2339⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1659 1),Z2551⟩,⟨⟨(R Z525 u107 107),Z3614,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1293 u58 58),Z4120,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z704 7),Z3840,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1440,(R u121 Z2109 121),Z2857⟩⟩,⟨⟨⟨Z35,(R (R Z3233 u59 59) u64 64),Z35,Z35⟩,⟨(R u84 Z984 84),Z3961,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1566,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1155 71),(R Z4053 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1720 100),(R Z2593 u122 122)⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4138,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨Z758,Z3877,Z758,Z758⟩,(R Z1477 u125 125),(R u44 Z2174 44),Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3259 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3979,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1586,Z2398⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨Z1204,Z4071,Z1204,Z1204⟩,(R u100 Z1773 100),Z2639⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1378,Z4157,Z1378,Z1378⟩,(R u71 Z1994 71),Z2791⟩,⟨⟨(R u1 Z808 1),Z3901,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u44 Z2236 44),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3314 u112 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),(R Z3999 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1627,(R u57 Z2496 57)⟩,⟨⟨Z468,Z3566,Z468,Z468⟩,⟨(R u121 Z1252 121),Z4091,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R u100 Z1850 100) u108 108),Z2678⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1410 84),(R Z2061 u112 112),(R u117 Z2833 117)⟩,⟨⟨(R Z868 u20 20),Z3921,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1522,Z2311,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3181 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z928 84),Z3947,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1546,Z2346⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1675 65),(R Z2563 u58 58)⟩,⟨⟨(R u44 Z543 44),Z3620,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1303,(R (R Z4124 u107 107) u112 112),Z1303,Z1303⟩,(R u6 Z1923 6),(R u117 Z2738 117)⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1453,(R u44 Z2128 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3237 u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z990 84),Z3965,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1571,Z2382⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1172,Z4057,Z1172,Z1172⟩,Z1725,Z2606⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,⟨Z1350,(R Z4143 u112 112),Z1350,Z1350⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨Z777,Z3881,Z777,Z777⟩,Z1481,Z2181,Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3291,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1039 117),Z3985,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1609 u64 64),Z2424⟩,⟨⟨Z442,Z3503,Z442,Z442⟩,⟨(R u57 Z1220 57),Z4076,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1798 u107 107),Z2643⟩,⟨⟨(R u6 Z641 6),Z3758,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1385,Z4165,Z1385,Z1385⟩,(R u71 Z2002 71),Z2796⟩,⟨⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,Z2283,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R u121 Z2516 121)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u121 Z1260 121),Z4095,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1875 u5 5) u53 53),(R u84 Z2682 84)⟩,⟨⟨(R u70 Z677 70),Z3816,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u57 Z2072 57),Z2837⟩,⟨⟨Z876,Z3925,Z876,Z876⟩,Z1528,(R Z2323 u125 125),(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z3951,Z935,Z935⟩,Z1552,Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1682 65),Z2570⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,⟨(R Z1319 u122 122),(R Z4129 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3863,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2150,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z3971,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1576,Z2386⟩,⟨⟨(R u65 Z405 65),Z3443,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1189 u20 20),Z4062,(R Z1189 u20 20),(R Z1189 u20 20)⟩,(R u100 Z1733 100),(R Z2616 u59 59)⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,⟨Z1369,Z4147,Z1369,Z1369⟩,(R u7 Z1971 7),(R u117 Z2782 117)⟩,⟨⟨(R Z791 u112 112),Z3885,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1487,(R Z2196 u59 59),Z2911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3297,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u117 Z1048 117),Z3989,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1613 u64 64),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z451,Z3522,Z451,Z451⟩,⟨(R u57 Z1229 57),Z4081,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1832 100),Z2648⟩,⟨⟨(R u6 Z650 6),Z3764,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,Z2011,Z2811⟩,⟨⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,Z2299,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨Z1271,Z4100,Z1271,Z1271⟩,(R u117 Z1886 117),(R u84 Z2686 84)⟩,⟨⟨(R u7 Z688 7),Z3827,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u84 Z1418 84),(R u57 Z2080 57),Z2841⟩,⟨⟨(R u84 Z884 84),Z3931,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1533,(R Z2328 u125 125),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3207 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z978 84),Z3957,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1562,Z2372⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4048,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1699,(R Z2588 u122 122)⟩,⟨⟨(R Z578 u108 108),Z3644,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1328,Z4133,Z1328,Z1328⟩,(R u70 Z1944 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z735,Z3873,Z735,Z735⟩,Z1466,(R (R Z2166 u108 108) u122 122),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3255,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z3975,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1582,Z2393⟩,⟨⟨(R u65 Z412 65),Z3470,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u84 Z1194 84),(R Z4067 u107 107),(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,⟨Z1373,Z4152,Z1373,Z1373⟩,(R u7 Z1978 7),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z800 1),Z3897,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u44 Z2229 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3305,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),(R Z3995 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2444⟩,⟨⟨Z459,Z3547,Z459,Z459⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1846 100) u108 108),Z2674⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1406 84),(R Z2034 u36 36),Z2815⟩,⟨⟨Z845,Z3917,Z845,Z845⟩,Z1517,Z2303,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z506,Z3596,Z506,Z506⟩,⟨Z1281,(R Z4115 u112 112),Z1281,Z1281⟩,(R u117 Z1895 117),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z697 7),Z3833,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1424,(R u121 Z2096 121),(R u117 Z2846 117)⟩,⟨⟨Z898,Z3935,Z898,Z898⟩,Z1537,Z2332,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3167,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z921 u20 20),Z3942,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1543,Z2341⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1661,Z2554⟩,⟨⟨(R Z526 u107 107),Z3615,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1294 u58 58),Z4121,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z706 7),Z3841,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1449,Z2117,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z985 84),Z3962,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1567,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1721 100),Z2594⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4139,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2767⟩,⟨⟨Z761,Z3878,Z761,Z761⟩,(R Z1478 u125 125),(R u44 Z2175 44),Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3260 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1034 117),Z3980,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1587,Z2399⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u84 Z1207 84),Z4073,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R u100 Z1775 100),Z2640⟩,⟨⟨(R Z632 u69 69),Z3739,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1379,Z4162,Z1379,Z1379⟩,(R u71 Z1997 71),Z2792⟩,⟨⟨(R u1 Z811 1),Z3902,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u44 Z2239 44),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3315 u112 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),(R Z4000 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1628,(R u57 Z2497 57)⟩,⟨⟨Z469,Z3568,Z469,Z469⟩,⟨(R u121 Z1255 121),(R Z4092 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R u100 Z1851 100) u108 108),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,Z2064,(R u117 Z2834 117)⟩,⟨⟨(R u84 Z872 84),Z3922,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1523,Z2315,Z3085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3183 u58 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z929 84),Z3948,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1547,Z2348⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4024 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1676 65),(R Z2565 u58 58)⟩,⟨⟨Z554,Z3621,Z554,Z554⟩,⟨Z1312,(R Z4125 u107 107),Z1312,Z1312⟩,(R u6 Z1924 6),(R u117 Z2739 117)⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1455,(R u44 Z2130 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3242,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z991 84),Z3966,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1572,Z2383⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1178,Z4059,Z1178,Z1178⟩,Z1727,Z2607⟩,⟨⟨Z609,Z3690,Z609,Z609⟩,⟨Z1354,(R Z4144 u112 112),Z1354,Z1354⟩,(R u7 Z1965 7),(R Z2776 u53 53)⟩,⟨⟨(R Z787 u112 112),Z3882,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1482,Z2183,Z2908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3292,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z3986,Z1041,Z1041⟩,(R Z1610 u64 64),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u57 Z1223 57),Z4077,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1826 100),Z2644⟩,⟨⟨(R u6 Z642 6),Z3759,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1387,Z4166,Z1387,Z1387⟩,(R u71 Z2003 71),Z2797⟩,⟨⟨(R u65 Z826 65),Z3908,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1509,Z2289,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z484,Z3575,Z484,Z484⟩,⟨(R u121 Z1261 121),Z4096,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1415 84),(R u57 Z2074 57),Z2838⟩,⟨⟨Z878,Z3926,Z878,Z878⟩,Z1529,(R Z2325 u125 125),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1553,Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1684 65),Z2579⟩,⟨⟨(R Z575 u108 108),Z3635,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1320 u122 122),(R Z4130 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3864,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2152,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z3972,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1578,Z2388⟩,⟨⟨(R u65 Z408 65),Z3445,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u84 Z1190 84),Z4063,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1736,Z2617⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,⟨Z1370,Z4149,Z1370,Z1370⟩,(R u7 Z1974 7),(R u117 Z2783 117)⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1488,(R u44 Z2224 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3299,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z3990,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,(R u44 Z2436 44)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨(R u57 Z1231 57),(R Z4082 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1837 100),Z2649⟩,⟨⟨(R u6 Z651 6),Z3775,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,Z2019,Z2812⟩,⟨⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,Z2300,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3324,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,(R u121 Z2528 121)⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨Z1274,Z4101,Z1274,Z1274⟩,Z1889,(R u100 Z2687 100)⟩,⟨⟨(R u7 Z691 7),Z3828,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1419 84),(R u57 Z2081 57),(R u117 Z2843 117)⟩,⟨⟨(R u84 Z886 84),Z3932,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1534,Z2329,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3209 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z979 84),Z3958,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1563,Z2374⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1701,(R Z2589 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3645,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1330,Z4134,Z1330,Z1330⟩,(R u70 Z1946 70),Z2753⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,Z1468,(R (R Z2167 u108 108) u122 122),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),Z3976,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1583,Z2394⟩,⟨⟨Z417,Z3479,Z417,Z417⟩,⟨(R u84 Z1196 84),Z4068,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1763,Z2625⟩,⟨⟨Z625,Z3722,Z625,Z625⟩,⟨Z1374,Z4154,Z1374,Z1374⟩,(R u71 Z1988 71),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z802 1),Z3898,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u44 Z2230 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3308,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),(R Z3996 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,(R Z2459 u64 64)⟩,⟨⟨Z460,Z3550,Z460,Z460⟩,⟨(R u121 Z1246 121),Z4087,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 Z1847 100) u108 108),Z2675⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R u100 Z2038 100),Z2823⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1518,Z2304,(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,(R u1 Z1649 1),Z2541⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,⟨Z1286,Z4116,Z1286,Z1286⟩,(R Z1900 u69 69),(R u84 Z2691 84)⟩,⟨⟨(R u7 Z700 7),Z3835,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u121 Z2098 121),(R u117 Z2847 117)⟩,⟨⟨Z911,Z3936,Z911,Z911⟩,Z1538,Z2333,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3179 u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z925 84),Z3943,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1544,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1670 65),Z2560⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨(R Z1295 u58 58),Z4122,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R u117 Z2733 117)⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,(R u44 Z2119 44),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3235 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z986 84),(R Z3963 u112 112),(R u84 Z986 84),(R u84 Z986 84)⟩,Z1569,Z2380⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,(R Z4055 u112 112),Z1158,Z1158⟩,(R u100 Z1722 100),Z2600⟩,⟨⟨(R Z601 u5 5),Z3670,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),(R Z4140 u112 112),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,Z2768⟩,⟨⟨Z766,Z3879,Z766,Z766⟩,(R Z1479 u125 125),(R u44 Z2177 44),Z2905⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3261 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1589,Z2401⟩,⟨⟨Z437,Z3498,Z437,Z437⟩,⟨Z1213,Z4074,Z1213,Z1213⟩,(R u100 Z1778 100),Z2641⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,⟨Z1381,Z4163,Z1381,Z1381⟩,(R u71 Z1999 71),Z2793⟩,⟨⟨Z814,Z3903,Z814,Z814⟩,Z1500,(R u44 Z2242 44),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3316 u112 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1629,(R u57 Z2502 57)⟩,⟨⟨Z472,Z3570,Z472,Z472⟩,⟨(R u121 Z1257 121),Z4093,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R u84 Z2680 84)⟩,⟨⟨(R u70 Z674 70),Z3791,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1412 84),(R u57 Z2067 57),(R u117 Z2835 117)⟩,⟨⟨(R u84 Z873 84),(R Z3923 u112 112),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1525,Z2317,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3184 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z931 84),Z3949,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1549,Z2351⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1679 65),(R Z2566 u58 58)⟩,⟨⟨Z559,Z3623,Z559,Z559⟩,⟨(R Z1317 u122 122),(R Z4126 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R Z2142 u58 58),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3243,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z992 84),Z3967,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1573,Z2384⟩,⟨⟨(R u65 Z402 65),Z3427,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1184 u20 20),Z4060,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u100 Z1730 100),Z2610⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,⟨Z1365,(R Z4145 u112 112),Z1365,Z1365⟩,(R u7 Z1967 7),(R u117 Z2780 117)⟩,⟨⟨(R Z789 u112 112),Z3883,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1485,Z2185,Z2909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3294,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1043 117),Z3987,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1611 u64 64),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1828 100),Z2646⟩,⟨⟨(R u6 Z644 6),Z3762,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,Z4167,Z1388,Z1388⟩,(R u71 Z2004 71),Z2805⟩,⟨⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,Z2297,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,(R u121 Z2522 121)⟩,⟨⟨Z490,Z3577,Z490,Z490⟩,⟨Z1263,Z4098,Z1263,Z1263⟩,(R u117 Z1881 117),Z2684⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,(R u84 Z1416 84),(R u57 Z2076 57),Z2839⟩,⟨⟨Z880,Z3927,Z880,Z880⟩,Z1530,(R Z2326 u125 125),(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3205 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z3953,Z939,Z939⟩,Z1555,Z2363⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,Z2583⟩,⟨⟨(R Z576 u108 108),Z3639,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1321 u122 122),(R Z4131 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2161,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),Z3973,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1579,Z2390⟩,⟨⟨(R u65 Z409 65),Z3446,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1191,Z4064,Z1191,Z1191⟩,Z1744,(R Z2618 u59 59)⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,⟨Z1371,Z4150,Z1371,Z1371⟩,(R u7 Z1976 7),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u44 Z2226 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3301,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1617,Z2437⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1841 100),Z2652⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1403 84),Z2025,Z2813⟩,⟨⟨(R u65 Z837 65),Z3913,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,Z2301,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3325,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,(R u121 Z2529 121)⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨Z1275,(R Z4113 u107 107),Z1275,Z1275⟩,(R u117 Z1890 117),(R u84 Z2688 84)⟩,⟨⟨(R u7 Z694 7),Z3829,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R u57 Z2083 57),(R u117 Z2844 117)⟩,⟨⟨Z889,Z3933,Z889,Z889⟩,Z1535,Z2330,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z982 84),(R Z3959 u107 107),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1564,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3401,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z4050,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1710,(R Z2591 u122 122)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R Z1344 u59 59),Z4136,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),Z2764⟩,⟨⟨Z749,Z3875,Z749,Z749⟩,Z1471,(R Z2168 u122 122),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,Z1584,Z2395⟩,⟨⟨Z421,Z3481,Z421,Z421⟩,⟨(R u84 Z1200 84),(R Z4069 u112 112),(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R Z1768 u36 36),Z2626⟩,⟨⟨(R Z627 u69 69),Z3733,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R u71 Z1991 71),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z804 1),Z3899,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u44 Z2233 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3311 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1625,Z2488⟩,⟨⟨Z463,Z3563,Z463,Z463⟩,⟨(R u121 Z1249 121),Z4088,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z667 70),Z3784,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1408,(R u100 Z2043 100),Z2824⟩,⟨⟨Z863,(R Z3919 u107 107),Z863,Z863⟩,Z1519,Z2306,Z3052⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4016,Z1110,Z1110⟩,(R u1 Z1655 1),Z2545⟩,⟨⟨(R Z522 u107 107),Z3610,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1291 u58 58),Z4117,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u7 Z701 7),Z3837,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R u121 Z2100 121),Z2849⟩,⟨⟨Z913,Z3937,Z913,Z913⟩,Z1539,Z2335,(R u57 Z3118 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375324 ok2375324)
