import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2464491 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7584211051) (lf 286739) (lf 286739)) (node (lf 2066251531580122365960) (lf 102264782405656) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 864796144299262110) (lf 123709622509721)) (node (node (lf 99516339626131) (lf 6577340466) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 9482770506747171700960) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 138554572243056) (lf 29140480991253) (lf 29140480991253)) (lf 113813212455107) (lf 811043)) (node (node (lf 123708011454623) (lf 3211569) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 12396716473473078771788) (lf 1117024664621220008))) (node (node (node (lf 13423149193) (lf 110621361578709332567638062) (lf 13423149193) (lf 13423149193)) (node (lf 128105521225897) (lf 105564391079976) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 9150593986187843141784)) (node (node (lf 1252017190694215698) (lf 68726792364093) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 4899528771) (lf 123710025162959)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (lf 101167217803412) (lf 5167996997) (lf 129757943210180)) (node (node (lf 3422871587) (lf 3350935) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 5839167571) (lf 130857723322570))) (node (node (node (lf 13825851550) (lf 62129856716849) (lf 13825851550) (lf 13825851550)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 14899962010)) (node (node (lf 252215324504653832) (lf 8523726910) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 4228112411) (lf 3178773) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 1695823) (lf 7047258185)) (node (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 50583239802900) (lf 62129722662989))) (node (node (node (lf 1220629) (lf 132507057856689) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 1835104) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 6789122479188201341064) (lf 141304359002353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 119310502109321) (lf 141302345490593)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 14966972619) (lf 62129453998121)) (node (node (lf 1026919682362613922) (lf 3318163) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823350956091) (lf 47834259308566) (lf 139104127639757)))) (node (node (node (node (lf 1335443) (lf 8523751535) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750308872) (lf 117657945423896) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1144019321196232862) (lf 123709622493337)) (node (node (lf 117108525703317) (lf 17047683286) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 9482761497348356702400) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3195187) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026805) (lf 123709085573321) (lf 61030211084331))) (node (node (node (lf 147339658756124) (lf 140203907735759) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123428) (lf 119858042454056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 52233044189211)) (node (node (lf 118208171548823) (lf 68726725247036) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 5302181955) (lf 140202833862815)) (node (node (lf 10805813403) (lf 3178765) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 6241787981) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3260741) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 6107619411) (lf 130857655943338))) (node (node (node (lf 3422724115) (lf 508967238280806448) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 53332555817045)) (node (node (lf 119307280507029) (lf 69826371108926) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126824) (lf 128657222615126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 468418346611163204) (lf 53332689952801)) (node (node (lf 6375858207) (lf 3162391) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 7449747535) (lf 7584161833)) (node (node (lf 95119098552483) (lf 3342673) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 119311307415701) (lf 68726792429645))) (node (node (node (lf 46731190509587) (lf 141303419314353) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 2031736) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576584) (lf 141304358904001) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080969475564880040) (lf 138553498501216) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7969930299079227113608) (lf 1153045214564909264)) (node (node (lf 53330676293663) (lf 3326245) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115739) (lf 16040845519) (lf 132506789388457)) (node (node (lf 2751782947) (lf 3244397) (lf 2751782947) (lf 2751782947)) (lf 69823216705567) (lf 14564384919) (lf 132507057823917)))) (node (node (node (node (lf 1122313) (lf 69826572574767) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 128653061865496) (lf 128104984289447) (lf 128104984289447)) (lf 35738356162593) (lf 136904298930377)) (node (node (lf 954848893111279762) (lf 17249018041) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (lf 270245118056103956) (lf 129207314800843) (lf 486445941139456036)) (node (node (lf 1008911880453079192) (lf 3178813) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 33539064504365) (lf 132505178579145) (lf 495455339820105802))) (node (node (node (lf 13691617436) (lf 1144046262788374734) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 423388948615282762)) (node (node (lf 117658348617879) (lf 140754468831420) (lf 117658348617879) (lf 117658348617879)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 7315628109) (lf 60480119652422)) (node (node (lf 1351717) (lf 3211591) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 6107586579) (lf 62129722712141))) (node (node (node (lf 5570224147) (lf 141303419363565) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 88520954912905) (lf 141304358887647) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 139652339056726) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 436900847076114464)) (node (node (lf 14966595743) (lf 3195163) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 6375989319) (lf 66528037642341)) (node (node (lf 125905692565667) (lf 3178845) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 118761551593620) (lf 110016824868412175078228012))) (node (node (node (lf 46732801155093) (lf 9445818464107210014896) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 1826911)) (node (node (lf 32437673615379) (lf 141304224751809) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187603) (lf 136354743648356) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 53330676293657) (lf 3309863) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205571098) (lf 62127843434569) (lf 136905372803273)) (node (node (lf 96218610196643) (lf 3285391) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719070832476190) (lf 14430036119) (lf 139104127590573)))) (node (node (node (node (lf 145140367032329) (lf 69826438324303) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (lf 292768064666533920) (lf 9150593986187843240136)) (node (node (lf 1237015) (lf 141303956185305) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 138551351017536) (lf 7449468971) (lf 7449468971)) (lf 1026937276964839618) (lf 123710025195735)) (node (node (lf 4093878299) (lf 3293443) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 1053962173398221003) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3162431) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 1080978823360118984) (lf 495454789460115498))) (node (node (node (lf 148439304618014) (lf 1144045712696787118) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 1474612) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 423388398255423514)) (node (node (lf 13745439023113) (lf 140754468831420) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 128657088397396) (lf 35737416622121) (lf 35737416622121)) (lf 113263121064130) (lf 8265145767599913156766)) (node (node (lf 2214846487) (lf 3244303) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 14027432133) (lf 60479716769830)) (node (node (lf 55528894275619) (lf 3195211) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 51132995624981) (lf 59930565189677))) (node (node (node (lf 10134659219) (lf 132507192074417) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 1638472) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 68725718605853)) (node (node (lf 119307280490633) (lf 17114718399) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607919) (lf 131956025983066) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 141302345490649)) (node (node (lf 12819095703) (lf 3211553) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 14027448519) (lf 66527500738601)) (node (node (lf 125906229469349) (lf 3162463) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 52232641470535) (lf 132507057873069))) (node (node (node (lf 10182981059645553156114) (lf 9445818463007429755056) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 11953868503918762827842) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 141303956250849) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 106113677910173) (lf 3244331) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 62128917192781) (lf 1117024664621449416)) (node (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 136903762043093) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548883) (lf 69826572574827) (lf 548883) (lf 548883)) (node (lf 3837174995301750325284) (lf 105563317338136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1144019871287689390) (lf 119311441666201)) (node (node (lf 117108525670547) (lf 2089209) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 9482770506747171700928) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 139654083887216) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 106113677893785) (lf 3244337) (lf 106113677893785) (lf 106113677893785)) (lf 103366643761306) (lf 114912858317001) (lf 9150666052578913616040))) (node (node (node (lf 368669) (lf 140203907735787) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421857) (lf 9150593986187708924056)) (node (node (lf 1252047977422446610) (lf 8389492828) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (lf 103366241058964) (lf 6241755211) (lf 129757943210148)) (node (node (lf 6644097059) (lf 3178821) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 6107603027) (lf 130857723322538))) (node (node (node (lf 1204243) (lf 62129722499121) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 122060489179290)) (node (node (lf 252219172996694024) (lf 8523595838) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62126769446957) (lf 119861129461846) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 1843297)) (node (node (lf 6375596059) (lf 3195157) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 5436465227) (lf 7047258153)) (node (node (lf 10773132750418941878306) (lf 3178833) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138589) (lf 46734747664404) (lf 62129722662957))) (node (node (node (lf 29138736029715) (lf 141303419347153) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 1867876) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 68725987057693)) (node (node (lf 7969714099905612644488) (lf 141304359002337) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864788446912544936) (lf 128657893703776) (lf 864788446912544936) (lf 864788446912544936)) (lf 128106595131529) (lf 123709622460577)) (node (node (lf 35736342749213) (lf 3195173) (lf 35736342749213) (lf 35736342749213)) (lf 33539064487979) (lf 16040714443) (lf 66527500509225)) (node (node (lf 1026919682631049378) (lf 3342687) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956079) (lf 51682885550102) (lf 139104127639725)))) (node (node (node (node (lf 1597587) (lf 7584211023) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 119856968712216) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 2039929) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3162371) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986916) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 864779649745649816) (lf 3309875) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026797) (lf 132505178595529) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 140203907735727) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 51133398278219)) (node (node (lf 118208171532435) (lf 68726725247036) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 136352864600136) (lf 12819226795) (lf 12819226795)) (lf 5839052867) (lf 122610245099727)) (node (node (lf 10537361557) (lf 3195149) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 7315529805) (lf 7449944135)) (node (node (lf 11476967587) (lf 3293509) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 5839151171) (lf 1941613))) (node (node (node (lf 5570207763) (lf 508967238012370992) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 53332555817037)) (node (node (lf 119307817394327) (lf 17249067247) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124835161333678124) (lf 131955757547606) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 468414498119122952) (lf 53332555735073)) (node (node (lf 10805829787) (lf 3227927) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 5302214727) (lf 8121032777)) (node (node (lf 99517145063587) (lf 3162451) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 14497259716) (lf 68726792429613))) (node (node (node (lf 46732801122323) (lf 132506789224625) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 2064508) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 105181121531399715726917660)) (node (node (lf 7969822190145161560200) (lf 141304358772929) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1080969475564863656) (lf 139653010145376) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8560226109437932765320) (lf 1013431976446263456)) (node (node (lf 35736342732825) (lf 3162407) (lf 35736342732825) (lf 35736342732825)) (lf 32439015923739) (lf 8781650092566125297862) (lf 136904835899593)) (node (node (lf 3154452519) (lf 3309933) (lf 3154452519) (lf 3154452519)) (lf 11732417495893935505438) (lf 14967038151) (lf 139104396091597)))) (node (node (node (node (lf 40134926082057) (lf 8523735147) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 131951596797976) (lf 101716168335497) (lf 101716168335497)) (lf 35738222010417) (lf 123709622395033)) (node (node (lf 954862087250813074) (lf 16712016089) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 954875284611965122) (lf 105784551419033653416149022)) (node (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (lf 270246767524872212) (lf 129207314768067) (lf 468429893160960036)) (node (node (lf 1008911880453062808) (lf 3244349) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064504349) (lf 132506252353741) (lf 495455339820105770))) (node (node (node (lf 385055) (lf 1144046262788374702) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 423388948615282714)) (node (node (lf 117658348609682) (lf 17181941948) (lf 117658348609682) (lf 117658348609682)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 14027432139) (lf 60480119652390)) (node (node (lf 29139809902627) (lf 3227975) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 102157552558725185994768402) (lf 62129722712109))) (node (node (node (lf 3422773267) (lf 132507192107217) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 101715631349909) (lf 141304358887615) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013063) (lf 53332622835744)) (node (node (lf 10671579287) (lf 3244315) (lf 10671579287) (lf 10671579287)) (lf 864792845361676440) (lf 7449731143) (lf 62129454227529)) (node (node (lf 125906229436579) (lf 3195229) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 14295793812) (lf 132507057873125))) (node (node (node (lf 46732801187861) (lf 8892402629997261095088) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 141304224686305) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 1153045214162190496)) (node (node (lf 10625612834976808796184) (lf 3326247) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 270248416591036442) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 11275657378) (lf 3309935) (lf 11275657378) (lf 11275657378)) (lf 106115691405487) (lf 999917878962077846) (lf 9298240007368016167116)))) (node (node (node (node (lf 110512261243017) (lf 69826438324271) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (lf 292768064398032928) (lf 8265118743802991411352)) (node (node (lf 47830433718291) (lf 136904835801273) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (lf 1026937276964864197) (lf 123710025195727)) (node (node (lf 6241361947) (lf 3326211) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 1053962173398212802) (lf 130307766132901)) (node (node (lf 3422855203) (lf 3211583) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 1080987069898670284) (lf 131407546245323))) (node (node (node (lf 1433759) (lf 1974385) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 2089087) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (lf 117661167575234) (lf 9371954918371161194654)) (node (node (lf 4228128799) (lf 3260687) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 15906513101) (lf 1908841)) (node (node (lf 29140078370853) (lf 3244363) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 46734814781461) (lf 68726792478797))) (node (node (node (lf 10403094675) (lf 132507191877809) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 1736788) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 3615931174303144902723) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 17114587327) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 136354072559706) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 14966579351) (lf 3244321) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 14966989007) (lf 57731139051561)) (node (node (lf 125906229502117) (lf 3211615) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 52232641372183) (lf 139104127639781))) (node (node (node (lf 86321931657363) (lf 811091) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 11953940561512800755778) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 141303956250817) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 138554169589866) (lf 33538930286643) (lf 33538930286643)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 123705863954589) (lf 3309867) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 62128917192777) (lf 1117024664621449384)) (node (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 119311441764505) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 548899) (lf 62129856929871) (lf 548899) (lf 548899)) (node (lf 3837174991453258285064) (lf 109961363914776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1144019871287689374) (lf 123709622493385)) (node (node (lf 117110136283283) (lf 2040023) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 9482770506747171569856) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 138555109113976) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 123705863938201) (lf 3309873) (lf 123705863938201) (lf 123705863938201)) (lf 104466155389082) (lf 123709085573325) (lf 1925227))) (node (node (node (lf 630813) (lf 132507192090831) (lf 630813) (lf 630813)) (node (lf 128105521160329) (lf 116559507521576) (lf 128105521160329) (lf 128105521160329)) (lf 141300197744829) (lf 1794139)) (node (node (lf 87421443301523) (lf 8389492796) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 125357748158536) (lf 12819243183) (lf 12819243183)) (lf 5302198343) (lf 123710025162911)) (node (node (lf 6241361941) (lf 3293449) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 6644129827) (lf 3195205) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 5704933443) (lf 1071986469458493610))) (node (node (node (lf 1543675923) (lf 508967238281003088) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 14698496154)) (node (node (lf 252219172996677640) (lf 69826371108926) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 62126769446953) (lf 123159664394326) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453641) (lf 53332690051153)) (node (node (lf 4228112407) (lf 3227925) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 5436465223) (lf 8121098345)) (node (node (lf 10773348923201055662114) (lf 3211601) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472885) (lf 414377900465750036) (lf 68727060930637))) (node (node (node (lf 46730922074131) (lf 132507057660081) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 1917034) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 68725718556749)) (node (node (lf 7969822190145161576596) (lf 141304359002305) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961229026328744) (lf 131956428636256) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128107668971721) (lf 141302345441441)) (node (node (lf 35736342749209) (lf 3227941) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 14966972615) (lf 136905372803301)) (node (node (lf 1026919682631073957) (lf 3178861) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956063) (lf 423386199232135190) (lf 139104396091621)))) (node (node (node (node (lf 1597603) (lf 7584210991) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260913) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 17249018089) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986900) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 1008894837821505688) (lf 3227961) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026781) (lf 132506252353743) (lf 59930565173291))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 125355600674856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 51133398278171)) (node (node (lf 86871620378770) (lf 141304224653501) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040452267) (lf 138551887888456) (lf 16040452267) (lf 16040452267)) (lf 5839118407) (lf 140202699612375)) (node (node (lf 12684861595) (lf 3244301) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 6241755205) (lf 7449894983)) (node (node (lf 11476983971) (lf 3342661) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 5839151123) (lf 62129722712165))) (node (node (node (lf 1812127763) (lf 508966138500743216) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 119307280507017) (lf 17249067231) (lf 119307280507017) (lf 119307280507017)) (node (lf 11216124835161333661736) (lf 136353804124246) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 468418346611163144) (lf 53332622934096)) (node (node (lf 10805829783) (lf 3277079) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 6375989323) (lf 8121032745)) (node (node (lf 125905424130211) (lf 3195219) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 118761551593620) (lf 110016382146554406048989228))) (node (node (node (lf 29139004497941) (lf 141303419117745) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 2080894) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 105181121517887267174711324)) (node (node (lf 1269787) (lf 141304224751857) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 128658162139236) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 1153045214564909216)) (node (node (lf 53328528777241) (lf 3211559) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636650) (lf 1712209) (lf 136904835899561)) (node (node (lf 3154436131) (lf 3342701) (lf 3154436131) (lf 3154436131)) (lf 11732696719620923932702) (lf 122609976533143) (lf 139104396091565)))) (node (node (node (node (lf 145138219417609) (lf 7449960527) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160359) (lf 136349643374616) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 136904298930329)) (node (node (lf 954862087519248530) (lf 16712016057) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (lf 1026932878649893058) (lf 105785658228184424664121374)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 103916265447589) (lf 981897982156300482) (lf 486444291670442020)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 132506252353737) (lf 495455339819909162))) (node (node (node (lf 647199) (lf 1080995317913600174) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 138549740404776) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 423388948615217178)) (node (node (lf 1253401) (lf 140754468831420) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 123159530176596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 846764701413228692) (lf 3162383) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953443865) (lf 13758980293) (lf 57181181886502)) (node (node (lf 55528088969251) (lf 3342663) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 1744981) (lf 68726792478821))) (node (node (node (lf 5570256915) (lf 141303419363561) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 1523770) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 51133398294557)) (node (node (lf 119307817394325) (lf 141304358756543) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 53332488618016)) (node (node (lf 12819095707) (lf 3277083) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764072) (lf 7449862223) (lf 62129454227497)) (node (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 118761551593620) (lf 139104396091627))) (node (node (node (lf 10182836931263069331474) (lf 9445818464107209818288) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 141304224686273) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 139653278580836) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 827491)) (node (node (lf 10625756950164884652056) (lf 3162411) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 279255615845777434) (lf 53331750395977) (lf 132506789159081)) (node (node (lf 11678318759) (lf 3252619) (lf 11678318759) (lf 11678318759)) (lf 106115691405471) (lf 123709622509781) (lf 9298240007368016167084)))) (node (node (node (node (lf 11275534473) (lf 8523735119) (lf 11275534473) (lf 11275534473)) (node (lf 128104447385737) (lf 1376296) (lf 128104447385737) (lf 128104447385737)) (lf 292766964886405152) (lf 9150593986187843240088)) (node (node (lf 47830836387863) (lf 1153058409375531192) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 140202833862875)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (lf 103366442524836) (lf 1679437) (lf 128108474179749)) (node (node (lf 6644080675) (lf 3277119) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 1080987069898670280) (lf 130307900137643))) (node (node (node (lf 1695903) (lf 62129856946257) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 105565196386356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 14899962058)) (node (node (lf 18143619751945) (lf 69826438225983) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446959) (lf 136353669906516) (lf 62126769446959) (lf 62126769446959)) (lf 117661570236615) (lf 9371954918371161129118)) (node (node (lf 6375612447) (lf 3293455) (lf 6375612447) (lf 6375612447)) (lf 11511308769138242289688) (lf 15906480325) (lf 7584161893)) (node (node (lf 55528357437477) (lf 3260747) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 10403111059) (lf 141303419347177) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1753174) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 68725987057749)) (node (node (lf 101715631349897) (lf 1153061708313116862) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 141302345490641)) (node (node (lf 14966841503) (lf 3277089) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 16040730831) (lf 66528037642313)) (node (node (lf 810742502202319010) (lf 3277151) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244527) (lf 51682885648454) (lf 130307900350669))) (node (node (node (lf 99516071190675) (lf 811059) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 11953940565911115702338) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 141303956119745) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 139653681234026) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 876643)) (node (node (lf 106113677910169) (lf 3326251) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 12396644407632502292552) (lf 1080992018976014504)) (node (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866543) (lf 123709622509769) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 141841429446674) (lf 62129856929839) (lf 141841429446674) (lf 141841429446674)) (node (lf 3837174995301750325256) (lf 116558433779736) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1144019871287591070) (lf 136904298930389)) (node (node (lf 99516339658901) (lf 2089175) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 9482770504547611443392) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 139654620758136) (lf 31339638464533) (lf 31339638464533)) (lf 120410282221763) (lf 1876069)) (node (node (lf 123708011454621) (lf 3162419) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 132505178595533) (lf 61030211084363))) (node (node (node (lf 630829) (lf 132507192090799) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 52233044189259)) (node (node (lf 118207768879251) (lf 8389361724) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 5839069255) (lf 140202833862863)) (node (node (lf 6241624093) (lf 3326217) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 5436448837) (lf 127558718357668)) (node (node (lf 3615787041520735256611) (lf 3227973) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 5704933395) (lf 129758144315562))) (node (node (node (lf 1812111379) (lf 508967238281003056) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 69826371108926) (lf 88520954929301) (lf 88520954929301)) (node (lf 11215908654132681343016) (lf 125358687682646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 44535120437257) (lf 53332690051105)) (node (node (lf 6375596055) (lf 3277077) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 6376005711) (lf 7584161865)) (node (node (lf 10773348927599370608674) (lf 3244369) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472877) (lf 50583239688212) (lf 68727060930605))) (node (node (node (lf 29139004465171) (lf 141303419314385) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234859) (lf 1966192) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 68725718556701)) (node (node (lf 7969822186296669536392) (lf 141304358904033) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880044) (lf 136354475212896) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262142083443769540) (lf 141302345375905)) (node (node (lf 53328528793625) (lf 3309861) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 16040714439) (lf 132506789388489)) (node (node (lf 1368103) (lf 3195245) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 14967054551) (lf 132507057823949)))) (node (node (node (node (lf 13020446866) (lf 69826572574799) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222823) (lf 125354526933016) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260897) (lf 136903762026649)) (node (node (lf 810733705035423890) (lf 17249018073) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3195139) (lf 981871590655615122) (lf 981871590655615122)) (lf 252230719546621972) (lf 129206509461699) (lf 486445941139456068)) (node (node (lf 1008911880453079196) (lf 3277113) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311931) (lf 123709085556937) (lf 61030076801099))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 52232909905947)) (node (node (lf 117657945956498) (lf 17181941996) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819226791) (lf 139651399532616) (lf 12819226791) (lf 12819226791)) (lf 12027664488512367419458) (lf 122610245099679)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 7315497029) (lf 7449665575)) (node (node (lf 93469629776035) (lf 3162439) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 6107586627) (lf 68727060930667))) (node (node (node (lf 3422740499) (lf 132507192107241) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 119309428007063) (lf 17249067199) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (lf 468418346611146760) (lf 53332622934048)) (node (node (lf 12819112095) (lf 3162395) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 7449731147) (lf 7047028777)) (node (node (lf 99517413499043) (lf 3277139) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 14497259668) (lf 110016824881924623630434348))) (node (node (node (lf 46731190542357) (lf 9445818464107210014928) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 105181121531399715324264476)) (node (node (lf 50031738724379) (lf 141304224751841) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 1153045214564843680)) (node (node (lf 53330676293661) (lf 3227943) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 53331750412361) (lf 128108474212521)) (node (node (lf 1324083581899038754) (lf 3162479) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732696719620923834398) (lf 14967038103) (lf 139104127590605)))) (node (node (node (node (lf 145140366901257) (lf 7449960495) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (lf 292768064666533936) (lf 136903761928345)) (node (node (lf 954862087519273109) (lf 16711884985) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (lf 1026937276696404162) (lf 105785658223678075989245982)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (lf 103916265447573) (lf 1053955576194228418) (lf 486445941139210276)) (node (node (lf 2617548835) (lf 3309885) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 1008921229322191048) (lf 486447590205374506))) (node (node (node (lf 647215) (lf 1144046262788145326) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 414381199000682522)) (node (node (lf 18143619768341) (lf 16980476092) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 1302559) (lf 3211535) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 15906480331) (lf 60480119423014)) (node (node (lf 29140078338083) (lf 3162443) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 51132995625029) (lf 59930565189709))) (node (node (node (lf 3025491222364862709779) (lf 132507192074449) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053937981860438178) (lf 1572928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 68725718605901)) (node (node (lf 101715094446217) (lf 17114718431) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 128657491050586) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 123710025179345)) (node (node (lf 14966579355) (lf 3178785) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764056) (lf 14027448523) (lf 66527500738633)) (node (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 1761367) (lf 132507057873101))) (node (node (node (lf 10182981046451145187346) (lf 9445818464106941382832) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 141304224555201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11289668610479358230546) (lf 131957099724906) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 58829979639883) (lf 7181475939)) (node (node (lf 10625756967207516225564) (lf 3195179) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 105016045559963) (lf 62127843418185) (lf 136904835670185)) (node (node (lf 11678310562) (lf 3187075) (lf 11678310562) (lf 11678310562)) (lf 140200686117051) (lf 119311441764553) (lf 8855504637150434525356)))) (node (node (node (node (lf 13423018121) (lf 8523735087) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421881) (lf 9150562459341049888920)) (node (node (lf 47830836371475) (lf 2072701) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (lf 103366442524820) (lf 5436448843) (lf 130307497435301)) (node (node (lf 2886000675) (lf 3309887) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 1080987069898653896) (lf 131407411765419))) (node (node (node (lf 1695919) (lf 62129856946225) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 109963242962996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 252219172996694036) (lf 8523726942) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (lf 117661570228418) (lf 9371954918370892693662)) (node (node (lf 2080595991) (lf 3326223) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 1062963875027697860) (lf 8121032805)) (node (node (lf 55528894308389) (lf 3293515) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 50583239802948) (lf 68727060930661))) (node (node (node (lf 84672462880915) (lf 132507057856721) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 1785946) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 119309428007049) (lf 141304359002361) (lf 119309428007049) (lf 119309428007049)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 123710025113761)) (node (node (lf 8191210140627843104918) (lf 3293473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 13893198023) (lf 66528037642281)) (node (node (lf 1026915284316102818) (lf 3293535) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244511) (lf 51682885648406) (lf 130307900350637))) (node (node (node (lf 117108257235091) (lf 679987) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 131953878499386) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 141303419248833) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 136355548954736) (lf 33538661834773) (lf 33538661834773)) (lf 12175328519692063703115) (lf 811075)) (node (node (lf 123705863954585) (lf 3178801) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637210) (lf 12396716465226540220488) (lf 1117020815994978472)) (node (node (lf 57727649128487) (lf 1245208) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866527) (lf 136904298930391) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2464491 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1782695c74b186534a62d4867318e9349e44386209a4b16a42ef4d238b5219cc2ef4d218f7e1c3a68fc7ab0e4534761ca88a69a37235c3d04d198f7e228a68bc8370f41345604580ea9a271eac4514d119002343e37e87309a1b1eac4584cdd893a3372685c0611a05342604283229a0f103c3674d0586aa022c1ad4d0388ca1742680c1bf173533fe0df871299fb1ffc45f4cfb8ce22faa67cc7ab0e1d33de038830e99eb15ec3664cf3837e0c2a678c3db118533be1c4836e819f036c067805e99db168463a4ceb82e21b3a674c387114d339e0df831299cb16842ef4ce3858a211a670c7ff10e5337e2d085be99bb1ffc3984cdb900622fa66cc49d09d5335e37b87ad0e21335623a85c299a71d5c5ce4cd188ca170a667c67d198533361c388b6999716842e04cc982ce1b4a494c02909f626dc4944cc78b422202662c6771987204c45f4cc18a2e18f265fc8e1116132f647088ae9977204c3984cb98cfa22fa65bc5a10cba170265ac57b109932ce25387349963204c3994caf81160c8a656c4730e1d32ae234849f099532a62d5890c994f19c431e4ca585ea2202651c65d1145328647988b8993f11942e94c9d8f5622da64dc65f193316942d38b48992f1bdc3db84770e1d32563da88a4992723b44574c918dee1eb43a8870e96d7001c4b6890f93f2243a488c91108de2daa5adc16f168b2d6c01c497d80522d144b5491d92fa13ec48e89c0991f09bc134841c92df15ec4224915807224e448a896f03dd32363cc87930a4a13ea645c06d06192f660388bd89913079c3994c87865a0bb41c4830a990b19c43204c83925200a2640c7af114531fe2d08c7d80e2170263dc75718dd31e6178890c96a30f6c1be490d921a2d4263bc3db070e111263ac4a70bb931ce1cf88a698e301c41864c6f88ea1c3a462c3e1118926de4fb89b687a7117c29a849887a30f4c01583d098c723d46314c0b8b26302a5e1c3c9178531b629d85390e4131a66348c6b8fde22ba634cbd1115d319e0c386ec98cb2b842ff8ac698b7316c6328a230eaa2a92632c7610ea628b262dcc5b15dd318645787ef0fe23182631c8af0fda1fac630c03118bf0f244594c5d8026031262dcaa90eb628c262cc7410e86288a62bc5630aae21da62ac8290b1621da629c34b031203a2628c6130de1313e1e2831e989b19c44614c4b8d421ba2624c2e10881311e43c8c45854e21ba621c1f1045931063d58720987f19cc3674c3d891e1752424c7ab109130ee01c83eb133b24ec4f8899c9873079c39b4c3783b21da43914b5d96ba274a61ac6fd0e8a30ce2538730986307643b487d30e452ff62a38bfc985f0cfc5f14bcb867e2f2a4ecc9f713b130b61d7831c98570cfc170843e9853278c49fc039123a24fa613c39506dd30962bd86d2984716a43398632984321fc2e14c1f88ba12e260ec81d117d306e1dd88b69833042c1c24c17876a22ca60ac7e70061304e34088c698230f1418e4c0f8f562292606c48f0e41302e3f3887897f71fac5fd4c099012301e37a8730980b1bd439a4c03855e0102600c49d0e612ffe34086d317fb152445f4bfb8fda00c25fcc38706fd1ce6409873897ef122c2e5494f93ee253a5fac15d080d2fce461855511812fc601c80f9126e25464fc895097df19f44614bed8cfa2fae40488be97d30f144594be78bba154c45f4be5901e22fa5f1c2e1088d2f8624885d317bf0c6c3944bdd9052163443a4bdb8dfa1cca5ecc5a10b852f5e1c788a697ab1aac288864697a712142e54bd18fe200c25e7c3f716652f3633b88c297970b842244bc9867e0c725e3c937103e00e25e2c3bf116d2f0e1e380309783123c2e54bbf901223025dec64d114d2eee252873097731bd43894bb793ea25ba5dac8e5115d2ece3ed88b0976312b42ee85550e6126ce4fa89b2975f129c2654bad902623025d5c7e5175323cc4574ba78b521a145d2c4ad0bb92e8e47585fd0d461bc25d0c4ad0dfa20543984b9f85da0e541854b9d88ea1c4a5cdc6f50e212e6624885c9172f0c8c5cac3c3078200c2146c28d04752e4e39387230a7a1fa40184b918e4e1c8c29e8492971f094c3d44b8d8dee1eb43c94b8b83620c8a5c4c6f70f6a1e425c3c7b5165d2e1637b8798970714dc13d8030970314dc3224b7f8c7a2df629b88ae96f728340388a4696532ca40034b7986f6191a5bbc0610b812dd60d8872896e70dfc0ae864096e3042c3204b6f893a15aa5b6c4750b7d2dae487800696d31ca4390876d03b92d1e00381c1168d2d9e1fe838496cb0efc59c4b638f461ea41438b618a6e00c25afc2af035d2d764fc895896b724dc5acc02916af24444954b5590021cca5a9c90d00d62d464858006969f144c3d34b4d80d62d2e0398b49800e2d1e014890b168b27dc4944b438ea21c4259ecb3d12692d0659e8974967f26dc59ec9f713852cee13d837c96731f8c3f08030966f144459ac6b10c792cce1d7837e96631efc597c39f11492cb623a8aa2965712c42868462965300e448789f9126d2c9e49b8038964b117c3d04b2383960c82590c08b0ba12c7e39d87450e961d345548a31163b123c58dc1d90e4d2c663a28a4c961f2c3c5864b17865a295a587cb0f03b22c5652b8b13866e2872588c74515752c3e193831d161b295c1968a3896172c2c578873d15fd2c2e39f874515dd) (ReplayFast.packedGroup 6 0x3ade0a8818c9d6b1fd401884910e513ace15682b1035d3ac61298e310f453abe71887a09d5b00fc2b087a913ce0952755c5650ac2118a754c15b01613a9e2b284be99631bf46584ea594aa3a8e6d288c29d2b3a54750cafd0f6a2bd274fca671d3b336c5324e9b95fa2c0c74cc8010f213a5e0ab810c9d2b2bf47488af49d271bd43da870e9d231bdc3874e819d022bdc3da8aee9d1f15a441b86bb80761afa35bc6bb007a1ada746c85510ba1e82745c48b09d13a260ad80b29d0f20045714e858eaa1d7c5784e83943a0cd44ff4e818f5e1efc5764e7f8112173a73ecae10c9a2b5273dc2a9008139e65318e651471274e4e988a3114a0e54523864d148939de17282811ceb09d43d14cf3801233ca739cd1d11461efc5244e718f42279c3fe4e6f8f4639b639489df8356277a732c1bf173d33ce0428c6986420c7c14181de93f3144c28584950b95274e4e988a293ef0bb41948cf293eb12244f8c51308c5279e3d0827b0f5127860b883350839277e13b81dc93a729e43268a76939f06f45cd49cd91ee31a24d0c2a11cc900a64d08028800f26840034969934225a24b9c9a112e5249e4d089268073278401c491993c224624dfc9e1137d257e4f0895e939727844ef492593c22492497c9f1125d246e4f8891a922f27c448b49bd93e226f24d4c9f11351244e4fa8912931b27d44c6496593ea25924a5c9f5129525164fa8944924727d4491498793f2261a17bc9f905ed26e64fc89e6933327e44e9498b93f226e24bbc9f912ed258e4fc8962928727e44a1493d93ee24f249dc9f7127526264fb899892eb27dc4ba496b93ee25aa4a4c9f7129116ce4e785b2930f27342d9493d939616ca17bc98905ed24ee4c382f69267262c17b4039927a00e2497c93b007100a64998028925b24b4014491b925e00a2003c91b000d246648c8006922f245c00349139226001a6bfc7411afd362637a8d88986b200461a47398dfa1ce26f6c3511bd936ae39e8daa9bc30d446f04d018e863402735c8f718cd379e13b8de69cd30d0c6164db3867e36ca146c261051935be29a8d6e9ccf072c0ea825692171bd437f8701000e071448589f712c1399613a82e69cc71f743914e6182e20cac20c4e5f805e0f6272ec01b01d1396e40188c09cb30f6c5f74e578a2218f272ac58309d1394e355863c9ca319f44634dc59b8a1bba727c5110f4139360c184489c9715a42ad88769c9321c42ae88789c8f14442b54e458ce21baa721c1030c81390629b86429c7f006c0754e3d8f3a191270dc74b153924de09484429257387c40c8039126e27e44958e1b0f7a1eec0144e3b90262ae271cc7dd0f4214d43904e3782ae0dfa71ac5a9156138ce03180be9c631f5c3ec80309c5f09ac134830a9c5b2ce44584e2b84960df2714c125114d24d649a80389c4f09ec12b4d0f894e343a712c8231c471f5c28587a09c431334267844d08f9387e3318e1d874e229a70dc8a511460e9c1d286610051386634188c29c2f01b41d3830c9c2b0e9c4538e13824a0c32498c02913c224c2708c6871c1f16a42ee4e0d90f61c3a705c7ab0e5138263d788a49c0f19345594e058dc621e2701c8710a7621da700c151088d37fe0c384449bfb1bd455b499d933a00e2487c90f000d26ae4f089aa9bf719346404df9858e2d5e0148b57130137de0148479125a269e4fa89a69beb09441be4df380c20c326f8c9c5134b27e44d24def876a22c26f6c7770c2e22726f5c7ad157137a602d812b0129379e0d581e29bcb006c0704de3835a0df26f0c01b0c2e03a26efc64d1145377613b837c9bb712343924dd98b1e1baa6ebc57f167b2cf401c4dd584a60df26e9c671117d374624187209b9f0ebc2214dcd910a2ac26e5c14b025206326e4c1810212057a6e3c4a71b6d37160c4861f0dd136de6db87309b8711942b684e89b83211c0d882b7044d36fe1c388a49b7b1efc4524dbb8a1e118a6dcc5a9156536de43d85e09b6b23fc2ca88769b6707646164db18b261bba6d7c48d0e4130561c2837d025a2d8a3fac7e918291fce3f9802f0fe936b601c893512fd26be4fb89ae9b571bd440487329b531d546714da7918236961f08a569b4700b401587f69b4322cc6cfc6410c7a0a1c202c12d16fa00c2201c4050076100a6cec4a70bc5366e33188a7023e1b3a6ccc6911185365e5158ae515d629e416283e1082d365615682569b2719dc6754d918cf61b4c6c7c5450bb93636016802f079d362e2bd88010e8e1ebc4224d898e7e1cd26c3c321063a04cc0484d858dfa22026c1ca7d071e2a4a6c0c53b0b2d35fe37a8c6e9afb07343914d7b85ae20ac43b4d798b462db26bbc27f079d35d61768a549ae717e42e74d71825a191249ac9f7126935be22f85169adb04cc5fd49ef93ee27ba6b5c039014224ec4f8894c9ad30bb41854d6788ea13226b2c7ff1971358e3da88a29ac30b144264d5f8e7a1c3a6aec6f50e8633fa63bcc771181356e3ff87a29ab30f6c4604d5782e21b526aac5a91aa71bd44404c098e7a30226a8c0130409353e3ff88c09a9b16a463a4d4b8b5219cc2ee4d498cee33d26a3c8091a7135163438cda9a87129c6a0c57b099134fe26382089a7b19cc67a4d3b8ece303269cc677117d34de1f088c09a6b0f6c5df4d3385da0c32698c76710f134be37b8710927324e401c4d2d894e)) (q (ReplayFast.packedGroup 6 0xd8449e8f911d723c7c5798ad515da19dc7838f4b15213c7e76a8f1f0cee2b7456b8f0715193c7e0df833105da1d6476a88c307b60fa41f38f9515ba2a6478f8f969f331c4c593852f16b13c7e19882ed06160e1c2da85fb0bee285c55680131d760adc222816117fe1b4c3678b27126a15d478f4f97861e01842e74f95837e0cc41858f93870e22ca7b7c52f1e6f1f3c01489ec9d733ae479b8ed5110a3dba7c8c93d1a1a28d45148a2f0cee3c1c7c6cf4b144124f6686893d198a28a27b2c88514653d6e37b82ed11023e2c2d88913037208e40d3493d9a1a3d0c1b0893d15ba2bcc33b8f5b0eb23cda7adcf311e6f22145824f31837e1bdc19887111e6e35a249ec93d1eb622145788e851daa3cc27adc93d1d7206fc66b8ed5110a3cc67988a969d732214578493d85da16d42eb83311d7219dc56a86f7037e1d6444087110e260c2c187804b0f6e1ee42288393127a320a75cceb90e9a17dc19882ed1186336c1f08f5b0dee06fc6854f5b95de3d666318a909d733ae43ac8f1d8ec62a9275cca6306620bb437b81bf0e220c2c3d58f589a1b3d0c1b08a53161234344428b069a171c4c685830e9a1b0bb457a8a37037e3ae41988ed506163c741c386f71a1a1c427a1cf651e863e345758ae914562b4c5738a471e9e1a2c3468f5b15c53e367a18f8d1f1f19dc52f4f8d9e863d945838a3716122b7c5298f4f0cea19e457e8f5b8e9a3d6a7c5c7030b5e22027c4c1730da93d6e17686fd110216c42d78f4d0e66205c49c8913047206cc0d34f4d83d607a45944f439eca0d847a18b0715d628dc5848adf14a63d3c1768afd0dfa22042d885af1e9a3d6c7c08aae9ec30e241864f5b94a60cc47b08f5b16053d86198874d0dfa33d42bd88010c96212c39982c11ec13d6e17687e50e4606c47ac830a9e9b2c1c51b833105da3d342fb8f5a9e9b2c1c51b8781155e3d346318a9a9e9b0bb41988f4d143217ec7ad4f8782de1b3a7c2c5fb0b953e0e6618ae29e873d0c5354f81891e3dfe2fb85ca9efb192c7bdc5750d993d0e46188bf1e860f844098c631e9e2a4a7bcc16108893dde0d887229eeb1c9c390828503b93dce3f2886e98db31b42cb4f71858a105a7b7cf2f152d3db65e188b89eb73d6c2e74f6b8b9622e42488bc29ed30e447b3c1bb06153c7e4a1864f0d962d6406181bb1e3d3d9644283609ec70b144f04f6183d207ec4898d69072624b27afcaf70af62a9a7aec9b719053d6e2e580610e320c347acc38711713d0e46188bf07c2204c7a14f018b4619242e08633118601c40798f009eaf16846c24f558ada1b32795c5a11e553d4e55c8cdb15753d462d48d849dcf19242e0436186c229ac7738ad115be294c17685a91e9e361457e4f4f8fb622ba7a6c171071239844f086cf0da60f741ef82bf0c9e192c2b78b449dcf3b9c51c4f4b87c2230a7a4c2c50652105a7a3c34f11393d164a289529e87202457b8f0715293d063b287229e573cac4404ee79da63b9c46188bf07c22a2c7838f3f90262b22773ced31e563b9a79ec48908c53cee3d98b589e5722fc43d8f1b8e5a1772773c2ed110216a446188bf07c22a34783845990262b5a1b0ced306ba3b9c7958af314922bd456a8ac70b520bb45708a2d0b6a22042ee85df118622fc2a98459028a0f9c1f0893915220d8478381b315da244c3c78f1a9e731c4459387b716b13cde46188bf10321edc3dc83931e6b0fa41f38b449e6716a44404f3198c62bfa797cf0715f13cae7958a5c9e5b02dc3674f2b94be3bcc51c4f2987c22fba793c0f516913c9666d8a309e472fbc5844f21928a24b21b0c14507ce22fc2a9892f126a251c4ae8f1f0c661b3c07783609e3f0bb4327864b19060e441888d69008a0cbc03b4f1d95fa3c1c54d436186c205cc1978d689e37013431c4f198dee2202785cf0b0c653c5e5708f15958e19cc56a4f1394522b6c0df83311df13c461768ee49e1f11ec00389ac9e0711642e085bf00d6130c2938f029e1b0bb44404edf9dbe03da785c5df0dea04fc44080f705de244c4a94f098272013408a80f69e0f22bc4598f0587922ce2781c47b13461c044864f0187ce0f847704eff89861b3277ec1731df7246c4ae4ef985da22041878d690df21bec039806b072224346418ef78cb63ba623b85be9dcf3ba452a8ee7156e2acc5588a411de716a477a4ee794720bb477385a31de63bdc6a98ae09def168c176864911021c0437e86ff199616fc3188ba70d9a01ac29384fd122626ea77ac2ed1aa53bce6a98ac69dd33bb47748a7914ee3bc63398a749dd33ba45238eef948a19cc5214ee985da3ba2776cab51dd72acc3398ab09dd33b9c2d188810dea2b843398ac69dcf2b545618ee58b42354a771c95702e53b862d186490d9a1b3c5fe892f12ba05cc08a86329dbf25445934edd8c9222042e086330c621be437d86cd008e150c5944edb8d9e2ffc32d8b449db33b6419b832d14353b66510833114793b5e50e833114713b561c489f69da73b4c76a8ad30d0e2b1276ac6770cfa2b0a769caeb15a219cc56f4ed1848a1e92767cae70c9a2b6a766c55b0aca13ba765ca210eaa2a52764c25318293b1e5738aff142a1b3c366816d02ce3b162bc857316893b0e26c84df10e53b0604683c3063d3afe50e833b13fd3af653287b514c53aee19d801304113ae657a8759146d) (ReplayFast.packedGroup 6 0x318457081bf18c622bc7838ae50f562b8c3aa8d2e9fbf2b944018ae286c30d845354fdb8b4a169c48740a3809a028a7ecc4650e4d3be60d682549ae32f1c64345bb9e023ebc0d98bc71fb60fa41f388bd1db50d866b883610b7629b2730c3891cc13b762d08ad08b773b742dd8ef91dae28ca77cc5bb1dba3b2e1988a688b773b747658ef90b763f7c7df4edb9fb205cc76d420185da0c3c038806b1e023ebc46088c30d061a047f58fc3126a2c9c48f895712fe320c4a88f7302e603e436a83750aea15e40cf8017059608027f5c29305320a741008375040603e43b189531fd3248c00b4fb390122bfa2ddcfb30b753f9e23a875b0b7e21ec5ce45bb85da16ec1874e3b85260a7410145bb9f6216ec71d4fe585322d127d9c625036606ec7d78fdb178e22f41f483e7183a3f0a5e3c8c30d021a0c4608faf03660bb47d981bb1ee62f1a7d9cfdd1f6616942df8fe388a622027d9c9171226255449c80f91fc53ec66308af09df30bb46308a2d1f620c3c77c85bb90f616ec38a87ab115d3ec66308a2d1f6606e47d88fda9fc70a641ba4fe1926a2c9c6418f7308ee171a7edcfaf117e2304341868107ce3f0e49a8939164e320c7b9846b1fba244a765cfc31d963f6a7efc2ed037e1d647cf8ef89fbb169c03585c088d7169423585be9fb70bb446183e907ce0f847d78f011db63f640b980711f260c327ecc95712b224d47b98fd797fa1b327e1c2ed0c4a28841f083891182230c34186811f5e0c341b7836d00d62fc276ecedd1f860ca452b8edd115e3efc0df8c5e9fa3130c3694c5f8f56317c3a187110dee2ce45324fc39f863f447eb867d115e317c6318b391f9e200c4428ac89faf318c7838e9e9fab03b43204fd388ea1c5a7e8cecb1d453f3e4428aca9f9b2a443b28fcb90122a527e4caef10062bb27e2ca9310062a527e1cfc31f893f1e37b8ac89f8b3e4c6b44fc39dba06fc7df8da69f8322145454fbf98c2298a7dec847108a0aec7624edd9dba3eee33e8885144d3ee612487a29f63318c51888031f613ede1c48fb582d210627d9c39105da07041318a2d06da31841f08a209f633c1c5174faf85da0e4c6e6c073061935c61b08dcd1ae229aa4c3c98711013eb63e987809f571e4c29287989f5325dc5934f138fbe1ca26d0c013099d35c61ae8da1146e2b045838331116622bc6cf8387050e3e8c57a8c610fb635c41e74da19b423c4a7d3c7c11f4b15e44224f998dee1edc3c94f39837e1bd4680881f1f313c9637b881b1e713c4e5128f131d9719c46cf411585da0f841c481149b433c946d0833106522a5c7978c6118c62bc457f81bf1d0a335a6d0c8af1d9619c46d04ecb9e4a22cc1c3835d11860f847658fa318c23c1c6318aed19b62bba7d1c1bf1ad13b2e45988af050e1eac1e78d9f025a04cc32285d30ac211946b787db0faa2a447658fa1837e1c5a3c7c3c917862df429e86450f1e174a792cd9f0ce23b7646183e114423c1c6318f25145d37361b08a6b06ba37341b48ac09b9b3b746e68a2497e30a645f84115861a0dbc20b8e610832011c08a82b900ee251449c4dcd9e2619f46e64d9f9166367c4574f9d9a5e2ae2789cf13156e31847cdcf4b15113c4e0df8ed51512318c55d875519ae3e7276ec35d06d322cc45782871b420da43ed87ef006235c609681330c8a174c49ec5611add0da645988af050e36841b4813300622df4322878f80b63a5a1b4c2870b9e174c305853d092a00c422f8d7086c324f41b08a531482291c5288a451dba29245208a47148a19242d186770c6618c446188bf06d222047a7878f14953b7632485a30cee18cc46180f307ce0da476e436186c22982685c81b11812ece3b2845990122b921b0c2ed127a0d8422c8a3716122b0456f85a30c9222145838331110231f42e085bf1ed201cc03584531a1619d433c8e3b15ea3c4c6438d69070e2ecc57e8705122e24344ae8c8302e6149c36a4f1388ca06c40d987270e522434489873b0f561f6c3f28c8312722bf45818527100e211271dc1bf1df1342e22986310d9a14842a18c83136e243438284fc88b30bb449e83611a163d6c22c86770d061a045598add1e262b547cd8b27127224d44ab897f1c7622047b48f7318fa16fc2e0845300e601ac5ac89130a4e067436a8c8702e53dce32f865b16b13da61988f0185da3da271dc92315660cc4176887b0b4a169c48981b3190e0c3c6b4807300e216e41c8817316b21b542b685750a3e15e4550801715b20b2c3b382011e9e3dcc0cf8ad70ffe1e6222ccd0b1c7622fc7808f1315aa2b747a784589e270cc444582ed037e1d647898f9f861e3cc643d85bb0e253b867a18ee09c77342c55f88c3117e38ec7988ab69c773d3c71d4f3187c22a243ac8f311f3b3c1c55c4f9b87ce230440d8f4f15ad3e5e0d981bb19313e5624e8c089eb722145344f438c92168c63e4f1f8b4a169c4864d0d8cb63dea685c2ed146a289451485a31a1628b47a78d85145d342e33b88c307ce0fa42d18edc927b0d847a1893d15d62ba45158ad315c2291c0df82ed110a2b9c19887591daa35a4547839307223c1c57186f71e62342c388868b0d1a17ec2fb87b7141a2a8c4968c831d763d6c1478934927b343449e8a51148a19dc78f8a4b1e0e3e467a58a3c9e3f19dc7a58a3d19b6318c5264eb98b62244a49ecd0d1e86))) (q (q (ReplayFast.packedGroup 6 0x257452b897709e60bb447a8a6720ba0e4c6b4830d06e606cc0308067047a174c48785350e061e445e18c9c840308045304bf185da0c341b7836d00d6050c5f84d71a0b241ac2948b58978f0f9c1f4846b125e277434985a10b771c04440420186c216ec10088c307d20f9c1f08bc714523b845124bc791860f841f383e9117e2f1c1978d71157e2af45598a8911ea3da455d880f191641645ac8ec50c961b326b8cf431f662b6a5e3c8c307c2418c55f8a8911ea2fac55d42018cee1a0c3408a2915ba2acc56d8bc71ed2417c10083e707c241644978a8d1ee6257447a817315b23b1436a45bb86c216ec6b888c307c23b1c51a8a2111ea2fac5184ec791860f841f383e9117e3b6c1978ec7157e2af45448f6911ea2aec7a9875f101e322c5938b590a3a14c42968bc320ca3e8455b50658fb622da763c32f11860f841f383e9117e3ecc5828a9711ea2bfc4078ec69f67230c1f383e9183a419a76dc8c307c222fc76d90649c270e4c7094f899d8a1b4a76dc8bf11860f8432f8fb311860f841f383e91ed23b6a6b8ca1d0d8a1a04341867105da35c41978f89157e2af47b481150c822a240768c8b11ea2aec3af906b11820dd43ff8803102208cc55c8b2712ee2d643d1823d0a5a1f6c0d981a50e262ada835c8bd20b22114807c53116b13e2619786810d0618945e38b051f1223047308a9711ea2bfc4088ec79d8e2c9a7c4c32f0d024164763cf011ee535c652d862514d21a047b48f7320b208022ddc3611ae229a450e8a5b1d8e16ea6b8ca1d1ae23e2452d4ff9847a0dd27c4c62514d22f1e340868320ce0f9c5e34d7194b61894534905f1f1208061988d7104013e2619886810d060f9c1f08da514d623d449a900f14ce255c2bc8f889d8f230c1f083e707d20cbc7638abf157a2a247b488f51576322c7fc4ec7865e230c1f083e707d241ac5828a9711ea3c0405a8ec6a0db06cc187506b9fae419a834c7db0e51322e176839319152f1e038832f05da2f1c187506780e20cbc1768f69061e06cc7f95065957e2a2447a9048a0c722fc46183e10b763ece5828a9711ea3eca830c2330f4516ee46183e107ce0fa47b4905f1db5080619885bb0401417e1988faea0bb3b147c4505b872e2294133836ca0b30fa41f38b26a0af1f2c4e7436186c228e282ac0830269414e46183e707d2229c45186cd1fae0e5c2958b44a0a30db41b882f501f1413e3068bc0a09b14cc2cb4f6582e210621b0ca611eca0d848238a5e9c0f19747035041a08e28a24e9c9d315a60e541768d1d06de18a446149d3872a35a40d982ed061a3c047d18ad307ce0fa41ae89d31a3a14c432c8b5912622c9c4bd89eb0d16410480e8f8b17ca1f32825c6531a39407e80f900a9dc724d408e8ee2a03f411c80f504990122aea823c64d1a393d967b28a6c827f04fc02680f8a08b052433d8b26a0871bd43a18712a02705048095041808e012c1b98881052e40927b2cf6514c140fe17683951a3a22942988f011c2e40f6334891b13a940e61ca82ed1a3a229470990078a6219a44eb8f0100513d961b0900720723f94461867d144e3b5c7b24fe591861a043418e1f072a3474452866105da35a41b688c104e23f9281cd033066240e4461503b835e00ec0fa50398cfa40de8008a68a017230c70f900aa0671894819500b8d021a0c68e86611e022d648058b26a06b3c8403b503385da0e5468e8e1f06de230c33086832025401e8038a1c9ef719847bd502f8bc6177402880a081470f841f383e905da0e548178d1d1c3e22946b4830d0cc209c403180a316b2246c6418931117e2c9c4aa897513d624ac40780f90f9a0dcc0dc823ca05f0e5468e8e1f114a35a433082712051401e8038361204240bc52d832f064e27fc3079001113a19f419789ff0c1e0f9c1f48395114a1eac2e588bf0ffe24ac4048a6514ce1e8459287650ee2142c24a5031808a16b42ef502996b240a4593502f86c23b2c810502d8ade1b4a815c67d200140a63408fd717fa1984813cefd0da540963c6823c9c67142c2cb40a387ce0fa417686810cfa1b1c4978b2712aa25345ac826706e603e40518e32a047173c55e50218c4a407e68e86611c3e0f9c1f482ed072a35a4780901303662d644988373164e25ec340823d125622fa80ecd691e02406e0d98b48a0333c045ac50178b5a01342ef500f87c20f9c1f48f0116b22c9c340900ea02b12242e5501385da3c04186891b008e40464aa80f89be737cc2e745b3800200142d9500f92b22c9c5fe81730da5403609d86cea0172304176839505320db2804c2ed072a22941b688c10f561e2411987ff0f462b8a803c3611ff629825f3c68f17cd40162a985dca0071a3c60e5001910a29727ffc33105da0e5468e88a51ed235a47d7830d0a6206cc03585b9190624b44898881129e25d438180f91ffb08f41b94ffb8cba34727ebc6811fad11ae49a846b164d0d861b08a388f1f22bc459878f1b3d3fe676286cc9fef20245264ff59496200c5264069926a2c9c7b98fdb0b8216fc23b846f190601a44874ff3926a2c9c7b98ff31fb617027f9c06f00ca11ae641846b121d3fc64c58b2692233fbc440871305e624427f7c6fb0df2243a6cbc67d19c90d861b08d9715d13fb64098ae29fd7332c29685c29b2f28ac7f58a8f06520e247d18ae106ba22bc3f28d969fd7) (ReplayFast.packedGroup 6 0xcbc67b41a394d60cc4176875f2112068c4888c6116a606fc86e830f1e62114c4404b5392220bb43388d9f15aa168c4408f0713531bf4576491186623e4c4d4867112222ada4d4c6712192435455841a386620bb43af867109821b0c7fc85a11102068c0df90dd08a71be437d8b5283470cc417685a111023ebc343845306623da43af8bc71cb61a1c347869106623da43af8bc7118220440d144538b4201c463f85c308a614b423d866b135227527fcc33118c224447c98ab692231814374858f21b122d63388aff160222d45658331081613041768f691ff22aec86a8aef037e1d6418780711e6201ac48889211302005c871c209040a0a3c16550d58bfa273673589cc9ff33fe47bf8aef08ca357245ac33105da0d7434390d515b21e3c6308abb15de06fc3ac8fa3070e22d444087ab0df21bec7d0847716a543865f58a66a1bf15f4780c02913912d4e1768f011f5e0c3c5a98c82a1bb11dc3e08fa09e5f3fe47bf8f2f15e23a1423286f721b71eb438750d9978622ca86bd0d71f273e4c7d150d79e0e2bb286ac5a10b522aec3c78ad897e342245f88feba19a3fac869cda5177d434623890cf8ca216fa7f5cfeb05da2bfc54a83e107123c04643830d06de0db45f988c10366050c0238117053200e44978b27121e25ec4aa823d1f1603e2866cbeb21973d2c54a4feb86620ca454b4fe99b4a23044048fea834724e47f481a29ff317f45e04feb85da1b0c57f8a9506620f841c48feb061a0dbc1b68bf31182106408e814305323b827f5caff06622a541c48fa315de0bb41868fbb00c22aec3028c3c97e323dc53541a3964e25dc4a88f6906620bb42d08faf17e222045ac8feb05da0c24035820501f2068c7fc4d7180e2170a5e3c6870d1e0bb47d78d711fba2f1a864c6051781431e25390c58e6221ec2ee50c390222302860d0b7217a320c85fc6610f8a228a85ec66321770e6445350b99b363dec64150b7872e42d63e388a4a167119466f50b188d2243a103c293053a081a857c271114942b6103820504d20b2a855c7bd114942a619a8171083542268448a38a14f1f0c42350a58e0207a439950a38b96428622f85350929427e320909d822a174a843c395210d426e25384c8a133248c496509782e201da84ac6cd027a1b52849c5790a5e2112848c7051101423e4008844a11b168c2df508b91021c0c489508980ce29b2843c2ed1be5421624f8360a10705bc09286cea10301842e9507f90023ef283ec5fb0b9d41ee14d8291040d41e62d786ff110141de2fb85cea04b051402b4ee19dc205d20d2c1a5204940ae314836e9f1b24c44bd839505da3e32033c06714c1404e29a864480cf019c50e500b8e461ca43b584929f770cbc6384f8d973e404c7dd40679f1a019c6d2900b0652295a1b0c5ab0bb9019e033902b06c140e616087c7108d0d86033903906c141d6408823d208324c44bd5039917e23ec7e0c80914cd3eee1b981b304793e360338fc11f763f041b08067146a23c47c64fc180ce0d847e08a6aa06716842ee502197d62c027e0c8f111da3f027e7c9b1095d3f067e78beb0cfa3f0480fc3e11e913f3e54a83e117de3f3a80cc32f191640627a4c3891e9140261c3830c8403080431e4fe5891e1d9c765c7d30e41028e13c87a280cf028c0338a331d962b9c5199021208e2b6a4e9c90f20b1028e03380a314560cc44e986251fca2ad480483e907ce3ffa7f2c5b50662189481c40a381460cc450e40a380ce407c820862501463f9280fd01f00cd40868109032a0e71ca4838c9df0f4d41be32f80731995417e327905e9df71b3c366813902e615e477d506b87c23982833c57b19ea0484369406780ce2982831c5770f62211282fc0ef0c65417631985230c71019e0338a6a9f67004c265420182ae1912033c06704020d82792c1731dc324bc4ae49878da614a4367420197d63b8446141158256016c047406794d229ac0338333191619f434086830cee19c410082ed06c20d7408a8a29144e3c9432085f701da288c4c388c106ea0dbc1328299070e0e245938039116e28845ac89850f5623d42ba82c714621d7442649878d021a0c1f383e1117a00e4510898511ea28c42bd875d108a212c13682c6822b019c19986810d0619dc10085b506c23da47d988c1130e045454688f510122b624c3c333191619c4176864101da0dd41b783870712261c45b4edb8202003a4c3c2990cfa1a0434186770b6a3b6c4018b2712ee08f40008005034a261a76dc6810d063b6a7d9cf690cee0d8452f8333191619c4176835d1e4a22f41f0867d0d023ecc545905911ea2d64565851d0af21d7c5e18c9d10893ece45e83e70d021a0c2fb8ee10ebe41647628fbd16b214bc6d08a589ea7295c47a8a669e4b172c2e786410c7a0184095805b021a117c29a830d007a0e1c28b8ec7967222da033c20114d6019c33b836114be28741988e131ed219c432080ed0d8a1a0434185b505da045479288c106de0dd41c38299116e2c9c4a189771d8e299c401823d000206cc03b830e9e4b3b843af906a9dc3299c47a8da49c270bb470940678cee0d8452f8a6b0ce2190431e80ed143a0cc47b486810d0616d4176811500ce23041b78375070e0e4c14c88b7125e257482e8edb94ce3b1e47a87e50faa2a4454981bf0eb23c92033c6810d060f9c45e9059125e)) (q (ReplayFast.packedGroup 6 0x168c2e04c13901e304a8c9c80f0d1e231a8c8c41b023e105a8c7c5270a52337a8c6d18b0832048408e8ccaa317049c0918ccaa313212c20886d4a30f06e47ed51858d1e2f927d8c1890dda1bbc3098fb0a3070e54452518183820e6c185517f84a21e8a8bed17d114534be3ac8d2ea2fb220438485be9a5f06fc697517b8312111a8bcc759037e1c428bbc15d02ae0e028bacf1f12c2070a8b9c6f90df624328b8c2c5040545be4048846a2db129c688516b81d6039c0a6818ea2d31f543d051678e6a02747a651659fba07040dc916380e6458623b846f1691457e2b08644a2bb0554200515b82a2063a8acc67d1d49455e3e583a1115545562fa85cea2a7070469751518fbe1f74018514f81160c7a8a6c02d00561fea8a5c1b122930e1c19151478ee213c28a2c4ab095a2ca28a1c3cb079a00c28a0c53d115d44fe1b488b3227b22bc1de83bf0a7a00c289dc3db06fd44e60818644a26f1654277513588ba12fa899c5950de544c6164841ca25f1ffc438512d84f60e0a895c37f070a09e41ec512986fe09e41c2512782961baa892c295033e08ea891c37f07060aac713512183b21c8a88fc2c50ebe212a88ec3a302d6107288dc8a511460e8c1d0852921bd446643e830a93f3173c08a89f90c89445e0a8818aa22b148423c511383b244463ef87dd063a0c84887c13300612d1e0dc8b46a21b0e94885c7cb1149441e37d82ef1101441637a873d10121cc440488bf0aa2441c460910502921cf437a87bf108a24d449f89c3136a1c3c2a8844d0a4e12bc33e857ca2132d64879510790121cf437a87bf108a130c3875105853636aa881c395061944061a08c2ca1ff054c05650f38aa240660a48b26a00f018c178830c9fff1dbc00d84ec9ff32bf45aac6fd16a9353638d871d0a7d322e2458f7e98cb43cc8448c6514d20f9c1f48c8b1ffe0cc468e8e13072a22947b486c321f63fe4300860915622a7480390191a993fe687d8d1d072a229429883311c263da43618a07140a17d47fc90071a9a282287dc6130c0a281a645c39505da0cc43618c711915319653490f321f643cc6328a5aa1fb1a2c60e50fb87ce0fa47ffd04b1ffd3e8e1988fa2a1f316ac4874c8b865e0e547b48d1d114a322c2988f351ff23072625c58d189543de16c8040a1e7407c8798a6aa1eb11942e550f398c63692878ca650b463612877c68b117d3e763d587d51f3943b60df830ea1d7164c37950e985be1112873c5a30c6543966318a96a1b3016404750d785be21d286ac1890885432e7a681a6a10f0b2c101507598c62a2281fc8f3116540ae2d58880a03f068c50e4ffd86da3fa60cc8263047939ae3a88a2c8c5306740e241a38346422431490e114ce3fa47fe8d1d216e19943338b5920021a443478e6a9ffb1b0c1ca82ed1a3a229485b8ffd06de1f1408d903c9a3f06c468f4fe994ce43841ca82ed0d86407c30a86070bfe40ac1978fe9140d40ae176839520563fa67f4868f1f762822815ca0715621a1c81f501fa1c2299c80f8fe90d1e400280fd0e1203e0cbc4ff86711b4a23f462d501fa1c2299c1ca86c31a3a229485b87c51c263fe681e868b1e6918a60d190890c523fe27fec39505da40ac68e4629a03e18a45344f8d8f7e2112314c39505da0cc468e88a5216e0c2c7978e130f8a1ebc0d9862906da41d446046299c260bb41ca8c831f1a25d43148ffca03f0e5417686c315fe0cc47d18f691a3a22947098531126227ac3e6901906da1e2446050199a3a0e5445285310662384c1f483e71e6a1a2c7ff90069ff3068c5f5839515fe0cc47d18f691a3a229446188bf1c2614c479a8931103227ac3e64fe99a3a42dc33386651e693efe32b86591e693dae4a7813e98cb0cc484341a38346287262fc2bd082d316e0c486ec88a70cac63841a3834642247b5845318b62c0480f8a9898b719c41ae88ef18be316c2ff86111f7e319480f8a8a9f7f22bc4598d8d050e0f3c09681310c861bbc7d8c5570b313196343901f1519317e1768a950712316c30a860714263eec55d4c5b91de19c41ae86ed115e22cc09889cd850e0f3a229ca6b05da1b0c53389cd0c2a181c2ff86111f7e316c62f8c6514122ac40df845298bf3efc4e686110c2a23f4348868f1f620cbc50781bf18be22ba7d8d0d710063cbc7d88a0f154a2c9c83190189f7f1c1c47e8fbe939b23f44e68fe89fd71d547d84c2998521a4a7f4ca631e0e1d547d88a64939b19c44e64f6b9ed6432c80f8a569ed7068c8448a6b1ed63a7a7d8c1bf19ad3dae47e8f0697e3129c54e41a3834628725e8c9c30af9068e7f581a317e2299c535908906ba2fac3388f6b15561d847d88acd17a22af46308af1037e3c1c57c86f7173939ae593905921852f462fa8bd11cd61bb437485cf0b9606240478539001612527d8c6710bae1a1c56d8fb10f1e37142b68f0715f2200c7c9c7ad10893dae6308f6b1006230453183311f460d7c5c64f6b98c20cc486b4f318c12173a797c3e721852f462fa8f6b1cd62f1e3f78bd096a7062430486ec922304bc37948b599b62be2238c4710991068e84481a31fd243320d1cbf105da42241ae90e10ce222d40d18b0512222b345a98af11b3e2b6c7978abd0b463c1c78c8af896a7435456649118ce21a1c56d878f1f622af40df8b530c2624425a9c1bf0dda0624488ca1508a7) (q (ReplayFast.packedGroup 6 0x1cfc5cd535d91ca2fa29adc2ed263d4d6600481a91b0d383670685bea6af0e8445253558df6065c3884b6b96d607ba9a9c7ad108d335e3a88cd6a6a31a0460e534f903e230414d933ca69b16b463a510b872e442a9a5c10d0c814d261e288b6a68f0d048a749ab935626129a2c00b011d4d0e136827308394d06298852b0da94cfe13582c8a05b1a04816533d8dea1cca99dc7b50dee325499cc711070e06c418e53378352077a99ac7c319054cce3ea88b6a663200c6d4532f846208bc0d481e2a65b118425c532b8faa22ba994c81110954c9e0fb822696eb1eac5ba53258242106268ac6091a294c8e2d493218d0e31d298fd08106194c7632c865716b14c6e004810ca633230c98bc1450bbd4c561d193138cce229a988c3a1114a09b420e5261857a4982987c7c70586211a986c631114613cc3d587a0a61745f423d530987b6353a983d26f0831278e49f89e30d294c161d090b4a60701c41895301813a1a442ef52ff8f8e22941358846a00b155480252fd83a60c8a97dc3e3103e230297cc68717d54bde2328c40a5eb194c84652f383422202978c38f11494bbe0488322a5db0e8420b52eb8a8e155442252e9900634da973c5130c794b9637a8c7aa5c70b1420e52e18f2a4b7e279863ca5bb0f845df52db894e302296cc8430da530861998c7100e23082773c5a31dcd4b5e1368416a5ab238c45952d382ca1062968c10b07054b3e3da8710a59b036c04b4e29874e38a418952cb80fe1882780cf010afd4b2632988a2a58f0e1c18952c58cba3202637c75318dd4b0e3a3896ea583042c32252bf83ee08aa836c2ef20d94af62328720a57703ac074805901654ae62328c4111454ade19d801301814ad604585cea56721f418752b189de44d427852af92e207ba956c7dd090e1e842b38462a5570e3c52a52a985c221c2953c3bb06f94a963d68790a547002c04852a184a61e9a94cc321063a04cc94c529f863a4a761db83b900614a6e190831d0e461c9c099853d25330a1c0184b5f8f360a145af8c14a5234a4431e86410a220424020929584a20df415987a2a5234a4412892950c7614441bf929782ba010294ac7a10c8a15a4949c10900814a461c1863b0f4d430e14890c2a51f228c45387c50732320a8b3d0c50bba178c40e887b0b5616b48b3528d868e0d2400e528b8766040c09a52898c364a1e00e84ea98df1eb463745f98bf2172a75cc5af1d714a1617988809baf19dc69c85bf08ee11d487388c31fae1b340a0829f1bad3b7e31c86310282046c76f5283916622bc1df8bfaa5032ce41e688b2a4ff174c38f8322a4fb165430286e8995b1f24656527b872a0e941f58989190549e67bd86cd0d9e15bc08f8b44a4ef42f433090b71bf149d647a82e110f149ce45392718d8e1062937c8c117e647d41498b26a4db165447f86f2a4d700a44f687cca4d31c2c88c515fa2be19024dec4fd137a2552921c5790cb6490a933c16f0cbe1b3a932c133011d498e4008a4aa4c30b0c5a24361889a0d828b2d1651995497e44088a31c3e1144330865d1bed497629e8494a4b71a1c45f52598c1a023a92bc5350a29495613f82e6a4a704b408652518922174a927c7bf1735493613b8254a49704bc22250198a8e4062924c31f06460d1c0ef524783622e6a5a8cb511181491634883e5118d490e33e86cca483238c457523f873e22aa5a3c47708de2d1a91ec29b237d48ee5d884ab247313fc22d52358dea48bc9168e3b246948de2f085510bbd48b65cd89cf245948d67a68b27040609b45ac4e3b83d638ec3995233813a177c09e80bea46323dc783522f837a48b60da8b48a45716842e181bf245211bc187831310fa0bc48c58711122609cc496522983720bbc187475b80e21d6a913c773113948963438f4aa447004c6d091eb0995483e42986ee8eb71d6c907522187360704189499d933a0fc290fc09d0d12339290ec743094e11d47d952098026482290dc3a32433196445352178d1a230a90ac3a700da0c4a909c181088d4846221843f10d22402905c5a92415483e0df90ed10fa2e7237cc4690df21c4a906c56d09d5482e34385dea4131284265520787ca2d12902c6871185480e2b388dca403197466f51ff8cba229a8fec5a10bc147ee37f8701122547e631e91f78ad21e828fac13b027a230a8f9c2f1110147be14d91eea3e306840cb830a92fb25f40f751ef851e105a8f6c6f50e1d47ae2a28580a3d31b542a3857e9087210c20e4897912e0c828f3c3bb0645479631d87a4a3c7194c45351e18b46194c2e051df858a47762bd884a9ecf0e6c7b351db87fa0df28ecc39b0616475e1348416a3ab01ac02b51d3873a05bc20c51d18bf617428e7c65d18e5426684c8014a39b25940e251cb8aa21cc28e4c2b3080d2d9e1288b66a38f194c63951c5873e105a80dc1bb203537361ce8dcca387129c63a84c90ce215b437451c191862fcc61451bf921e43ca8dec2ad070946ee47d8771113946e640c8934a36f1f247d091b58a5a228a8d9c04701ed46c61d290b4a35f382c45151ad8c660f6c076837e932b246c4ca4c4991ea31228d5c67d19d946a633288a2a34f0c8420f83228a9f153c8d2c44f09f5403633f900ca347246c4ca83a8a3431acc31e519f821219028cec3f723370ed41be5199875e0df27dbc3df1f6d465e1f48e18a32b) (ReplayFast.packedGroup 6 0x53ee8af86451ade174aa7cc87510de0a8413a876905c553de23f84eb29eb14cc231549580622e54a4a4c518b2a3142a79c769288953c60e68b90a9df2114a76d2f7099153ae2fd92b4a9d3075419254e78152010284cc16f02e242629edc92100293c9e9ed841a81df03bc7934f71866e3dc2a72c08b23a1538e3d587a31d7953861e984eaa9bf2384a3f54dd8f5e338aa6dc94f01ed53661ca8e08a9af26149b054d583722432a69c6d90b95534616a8226a99f144c3d054cd873e1062a65c17115d553264d9892ca98f1bcc3508598a98b0a9443a54c3915e4c7481f54c1921a119c03c54bf88ca3242a5ec87710de0a0417154bb92ca24b2a5cc387177952de289942ea96b04c40c554b3870e0c7aa58c64d19d50e361c68ec4a3d7132c8f584cea95f007427754ad845e08b413e82e6a95700c424885caa9532a945568c95154d529e6c380910056077a6a8c33b1aa1529613e82e4a9470c8418f8c691a9a2e52a50c0210c32039aa4fc1db25321ca2a4ec4b50be5508634f9420a937209ca4cc2d710e5525e15182e4a373206c8dc4471a31e11c2a4ac087063d341e33e865d114e341c5f754938ca618daa48c86910ba0a228e2c6410c7a040c2858030a01f0e7c8e28419165e31cc136926f0242403a7b2c3391ec9523e1de8e2aa91b27fca45c33914ad522650883391525445e37991170dd14f2632493c8a90f1d7c4225485839a1c9aa41c809159542a616290a8a903072c18e547f916622bc98ec7eb22853efe797931d1f7e51f640790ee9f7f0fa485b8fbf126a4a3a98ecf2f216e230c5f9868d126a2c9c98e928ea8f7093c02054798dfa3c32a3bcbc7116d51d643386eca8e7062c375547187660ec4018546f877e51b61de8030a8d722cc45783bf178d51a64709282a8cf0c746828322a8cb23cc94152d784e64b5a8ebc26f23ad518e123837ca8c32094a2fc827008151763d087a7055a2094020545b80fe4d9aa2cc73f0e9a28b2a2bc2732345515639f81c1173609cc18554538dea1cfc38754518faa1e92967c6f7259d513e14181e2a89b0cac803544b850a0c8aa24c6b10d660102a23c90f16b20bbc7b3544583b24484393853d2531510e0438341063d51064a18958a87f19f42d0865d1972387c3678c7d1fae230c8fa829f1e4950f636690831e0150ee59c87a2a87300c4907c5070c792146428920ea86f01640564e3782ba38daa1ac4a50ade1332a19c5cf0ba6181424a543183621c42a17c7a70f420ab412a50a78586429aa16c8d90f4150ae1558254a5034a04457542991e23c1aa13c7e5115d489e1a688fb244d50962af84610a29508e006850f04ad5086285941f8062507607e8640a837073475954198dda1bbc2fe85989baf34e432485a31012375a9dec1532779218e37688630dd5505e097818aa82b1ebc525541382ba50426b3c7571acd50460aa8640a81f040c1c1540d84961e8aa05c813149550263ba93a8a80f0e3c8f154058ae62112a01c1c303de25ac4b054018dfa1e429ffc2c3082d4ff61d1932511554fee0c486f0a083410489253f9803618728d9c6370c62050c8d953f78106017a9fac77510f14fce0f3933ca7e30fec9f7c3f9008102ae055800e9eab3d5443b53ed843e00729f5c3511c7d4fa62ab904ca7cf029400753e5830201029f1d08914754f86417882714a6441452653df84ea0b8a9eec6df030e38c443a405380a603da9edc1691d894f6632e8d62a7af159460153d585060df29e9cc8312ea08ea2f2c691118605142f253d19026301a9e7c4a7180d4f362ca86110dd14f2e2538741180d4f2633986cca78f29fc53d93a1143d4f1653d81bf143d39e673c8a1ca7870ca450e53c188c212fa9dfca7f0f7e29ea9dec05d02194eee3a98d4188ea35029dcc7410e7a2aa29dbc6f51abd498e9318a4c9c0f381c55a865315a52d2e2d281b916954ed62ab85330b354ece1e9863ca76312fc9d7c4ed09de14e424c53ad88ca13b29d5c01b04614ea600d822ea74f0ac402053a58f6a1efc564882315954e8e70388a29e0721ec781527b873e49ea9d0c7bf1a01319617c8c64834707e40d14c71866631c280fc8bb203d019e17c8066a49f1cf492751538f72454a419c12b006120c6418803f10653c2e2d48f0aa4f70e9c93d4c6583f231929cfc75312dd068e45d81a2a55b1efc423510385da440a80fc2f9203d019e45d8066a54b140495650dd8dee4a927b3c3291ecd1d563aa90dc939f1d0c4e74ead8ad23ab275dc7631d7532ee37e8cbaa0af1d0c82b4c6f8dee31ba88ac44f22294e764418a6c834b099c0d24ef985523be2996c55f265949360d5924ca1ff017487f539b88ca139a2acc4ed0ab213c29cccabf1612365c567539783ba1ca29cac90711654e4e1c39064a723123c2e9538f80c20c7a9c6c00903a6361a9c5c0610b8d4e264dc8b26999b33341854b5b82d22d6a9c3c8f1115d4e1645386cf04e647d493c538386160c4c1788076a703018c1875329a1864ca29bfcd6f0c794df64ef837ca6f71d1c8b653798cfa336a9bbc009011d2f963408be4a6eb180c278537381164dc61a28320a6df19cc318536d83b22f229b5c8fb1e8d26560d581de875b26541d64c01980213a2254c4a90e614da612987a2a6cf18342e75365801202529b1c3450c1a022c71f53618832107414882c8a6bf))))) (q (q (q (ReplayFast.packedGroup 6 0x572e12686710e7606bc0d895c391862bd4aa38afcab3702b4ae1871d2b3635bcae2804102ba5714a088040ab8f230c46088092af1571615982ab0f45566eacd95c702ba5712ae4c1a3149d571e31f80fd2b8b010460182ab035d570e006849907a65706016959aa55b28dc5848af515fa2a6c58182c510024ab2adfc8ff10e95636ac68b06ab37566cadec15d02aa18faacdc0092b3556e6adc95bba1122a0aadcd089150a29ec8828a7ea69704ac08640ad807a02b401f934b0811568ead18a4cab6f072c0d74cb395a232cc5575599961232c457d534ba69602b401f803d00121ac459b863d22be140c086802b025604b409482592b3256d626f85ceab3b0bb46135599801a125438e9599110656743c055b3ab46309c5388a7526f629f2ad1ca4314964dec51f4baf95522ebc565559d835e233c10a8211089210029a5c0ad007e00f4006959d0e3a568c28185110ac2124c3b7934aab631ebc42355af81ce03a40978094a69707d49a555ad8b422b147fd8a42ab572aec2d08aca96f72204ad4955b16f6170aad4c6fd15714d2e00481af04b200ac9a555a7957629345ec8a12ab4b29c453a959f18e9568e056803d007e2cd420455a1978622daacfca750b4229caaa5d54b156d5676056803d07a600240068499005a566e08686449f631ac432140ad807e3ec48af837b015a1c74accc7692abd02b68af8377116e3ec400683db08ca1cec0568771092a14d49508b352b2f18f433895959186562aac9c9a91a0956465768ac7154a54f62538cba9a0b1c4c7498a4b037e28ba056d53d22be0ddc45b80ad0ac24a8439d84651f623414ac5867119e102b67d8953d22be0ddc682837b001a1cec31e85030abe144424a84df0eea22dc23280ad1111563eac68ed92b1e2eb457d558f918255947498a93201e292aac6cbad15f1562e74a8b08815b26a401f803d00120f6c2f985cf015a07d404581af2a6606c4ab3c9a911821c4cab2c81315d934168af8103007a00343588b350a06155c24a84df09c61dd44438d052ac3239c3744d0580620fdc0c785cf1a0a4aec08a81cf253d54f67d8800d2a7a1dc43b28496aa7b559ca9e95611f62559c0068767092614d43b4871d007e55943215589960e2c2454d8a531db25332ab3c3d32acd56066588af899ff33fc5295533aa662c22ab3c63d0d561ac44444cff946e33fc57a555985c6241443a543f9a0e50faa99cb07146e2bd4750917914a53ec601f953322be0dec7d8871d2a6b1db4aaf4fb1aa6655648af8377116e040c1bd953500120f6c2328fb10ce21aac2b092a12b12137c27187770916173c0189567039e5604ac255898e76560caba5587868e5202abacaad2aea2c02ac1d55527a155f61a3831ca7a32c0c57b8aef159655a49e84fb1aa6655648af8377116e040c1bd9535007e00f4006800907b6119431e85030a221254018888509be138c3bb85cf2ace073c047888d080e56147d8957d2b03560cac0558595e628d46ae8a50ab072fac9d0558196062bdc40988c6aafb55e4abe957f96122b3c33e8ae8aafb4e84abdd1052a9b553456353a1946e2bd49d08a52aaf32c0c565867d15c9559e01f803d05120ba4213842d1cd24aec0475559aa6600fc00695590ed61c743b684930a6a559aabbc737154e129c5645575959e4dec57d5573959655c6ab485dcaadf2bac5578ac10cba33d2ab6cb032ad732c457b5569894e2aa2ab3c6452acb0decaaf5559aa6654d4006846509320f4c24b802f0a7213443bb95652ab1436e5808afb21b62bca4d4c6f51351559634d86ab0ce20f6c322837b2ac6079460d8a6b118654eaab1c03f2abf07d40d7553baabe2b42a99d535007a54cc38e953b22be123c248837b06ee040c0d780312a320a2416d8780aa7754d4a9d95618d562222aaed55d15fd54eea9d9532aabf2bac9008ac0aabb2be455e92c515cd556e32e85beaab34a84418856aaa771c74a9d5553835e1dbc0fa5533a2be0dec1bb95530a06040ca998030aaaf2b3433e8ae69a5f2bdc5188aef15fe34bc5265553a2be0ddc45b953508ca4a8431e95532a6154cea99877aaaab2fac74a55538ce20f6c39d88c31d29554657d8cd715e5553e45b88af076a241aaa6c67d15c1552e32e8ae0aa930c7419183450121551e37b8712aa8b2adc55c8abb19222af2aa1cacd158e2b2c6488ac8aa6b220ca9a5541958a2ac456592c5159154fea3788b6aa6b54d438e953f22be123c248837b06ee040c3c081af00620844144553faa6a54f638e86b12a7700fca9d876f03ea06bc1bd8640aa77003424985350c7954e652c8a6714ca54de6c58a60aa6b54d41bb915eaa6b1ac43bd87792766457c245837b020600c4a99c1c9051208440d75531aa562c12a97cb2f11462a24a96c65d151d54a6a948a4eaa572c0457d8c9115e554a65268a4b19222922a93c3bf0061549626c85390925548e294903caa43374c31e551f8d5e0102a8ec0310a163abaa8dc7a30fae38c4a07d29d281d54661578406aa2f054c02e80b2aa2b00b401783d6aa2723fc9fd55118e7e4cf2a87c1d9067e0c92a86c8010dfa1d14398550b82ce1b3c0a380c2aa1307aca83c8170e65421e0f49086a1d723fc87555058a721bcaa81c7bf0e21540623a8c9716972e747ee85c7169616faa7fd15f1ade1912a7ec8b3115e1f6c5e3812d0266) (ReplayFast.packedGroup 6 0x5714592837b0c8e0574b2056a799222ae2b52d54519be550ab51ca9118e62922690caf51606348458456a1914654aab4fc7690eea1252b4ecac90cfa2b8a7e3cfc7158d5a6e87f85f29c8f1ac44168e46ad33092cb4bc8230f455a56ae2824b0f461e9c2888836ad2731cc567569182b20102b47ca6d2d1b2304b45c81314c95a26451968794ca1ebc53356859002338ab41cc8114c9587eb0f8ad0ad03422452a567f997229d2b3ec5f3111159ee5408d1d149d59e64788c609f7728dc5298fbb143159de8448a84aceb2f5c545567395722eb456056719a3a29346408a4aacdf0d0418e566d957e337c567563f807a58fab35cc8114f959a6a9c9574accf2e54a875665a1362a8ab31c8a714d5598644384baacbf29ccacf85beacbb2e5418e565bac5629b2b2cc1af001d595e5398ac1203e2902b2ac8e518c14fee47593faaca70e541c78a3caca329ec5eb8a90a98b0acca62564f972a0c7ab26c8fb21ad58fe01f840888075744201563d95e22be47498b04abef574445144039146436a056c0ad080658fcafb95c52c7a1224a0996472c9758d400749119222173ab22c8db2c89590e29a87a6ac7b100cafb95c52c7e02b4b1e815d2c6a590cb24c483001d590eb1e815d08065714af087a12c8315a40205637a53a0c8aafbd643282658fcb1e95f72c6a100c0569637214259029d0d3a11605591e5b8800eac8b471412588d90f45590eb1f840307a659063d3837b0c8958fe20195c5015a58f40ae8ead008158f620195c5282258ee72b8040884b57842128492ac734b9c00756378902003ab13c63d0c824284af695b4abef571420155eb960e3d2c54b4d33950a34cc529501395e22c1caf58b04884b00bca1744038806109445b8377077a0efc8098030884b02b421284032bee1224b10d4ff2c1f042c00755f7815a109438e84032c42583c1ed95f72c6e107c33896352b2e003c02084870c8a1a6c1bd8377020600c414482df2c4d58deafb960f080d588601f82ab054a35bc9608645001e0ddc08184872c4158d60208561258158cea9d8b08abef583c1fe841f0d62010220fcb712b2e18f2201c4032bee107aa6cca8115f25364582563195fa2abc5818c3515a158be4098c32ac2f2a9c5178ac92c2e2842b0ed5ab0b425872b16c8a70cba2ae47048aba9b172bf45848aaf1606362c575562b947235d480f962994fa567c6c2441f883e583c204803f1ade0f6cb12863cac4f230cb11561995f258645825623ac462c22b12c671118629b2b11cafd15822c0c9628aea819b033411355c995022c1cae48a329feb3fd452955e18a6a117c24955b396122efc58054d995fe53645274c27901229fa5d7ca83161228d40d18a50883f100cb0784250e3a02b41ed84650e760fe412e8c27091e1244a7f80ed2bda2364443888311b6233c5cb81f70c7a35bc2ab9597020200c486b878105b60a2420f82272b6600446ba8baf149e28fc5258c351485309eb07871d07b6119444388db119e18f43208d6f0a6a117c2ab80ed2bda124c26f86e914d62e5c5308a5d240229cc5208d75184d100eaf08402ac430a24018561f94ea407c521561d8f5e2b22b0dcaaf19da2b42730ce61142d58665558ae71b162bfab0bc4a71f65585657e87af1605578646d95e0ac272ae45588a9d26f62aeab08ca8b150e4dec54a560f807a35bcade4cef85da33bab06cac1150a2bf45688a5305da3d5ab05c38918e157be5d68a92abc3190431e81551ade00fc20055cb8ce257ba212c425015a53fc08595970c7a0ddc45b83db08ca572caf055fb920a21d43bc55ef88ca5652acbc45f001d1096acb94132bde22dca7f88af2bda10942e784df214218f446a8402a78b4f1451d55efabf6565c1ed84652bc257bab04d5ed29fd581ea7f95ed0b9d581636b86d910e9580e1c38e80ac03204c57d55fb91b657eaaffc345063d57f626d85390b2d57eeacb95efa9fe0554af6863d0a6a117cada8494ab2f57bc1e995970c8a0ddc45b4cff95ea2bf437b8cfeab2f565caf783d307b60ff4322863d06ee22dcafd4b17962e29a2afdc4652bc319c4af055f994fa29ec5408c9114fd565e1e995bd07b6119439d959707a62cd402055f185da331aaf7d5ef2be257de4578425116d57d647a8874abe30f4c31e95ef2be2100aaf9c12d277957c646a88aeabdf0f4c31e867107b6119439d88db2b2957b602d934aaabb55745824e819d022292af5d10515fd57a626d85390935570e016802f07a9566e268845d092d02b605694130082566caf495c52b8557a638e95d6abcf2a441cf8a48abcb073c14455e38ee221d429c8494ab87566c05694130082575c1fe8d6f0c7a19c423295c2abc31cecaca559b815a504c02082ab1806566c38e81aeabbf2bfc5558af926f62b32ad9d5b3160a57765568afb159e30d458055b3ab6629fc6138a4cab375714acd55db858a2a42ae0c1870061566e01d959b0012570426f85cf269653faae0c0ad1ade0034ae08494aba33a04ae88af2abb3229453d83951491570e0d883db0e76570aae5c8db0c79566e056800d2b36572c38e95d32bae0104084815d0c7e35bc285825309261e8c3b38836abaf0abcaeac24d035d574e1fe83ff0081572eacd80ad07b611941e992a10c7a05740208c0307fa572aae8cafb0f5a2c02ae7cb072b9b2bd457e8c911605)) (q (ReplayFast.packedGroup 6 0x2b1432e8ab0ad832cdc05688dd2b5b20bc0204d1b9a3618f2a8ad5e116f75d7c020443d815a100cb6496c108ca221c38e951509be138c3b7848d14d62984b1683872ed635bcb84803f0d6207d432095ed2a2e2e5c6ba976d00620434004825d051210f40718b7b2b3e56b41ca8a40aedb35bc01f802b020209640d79596aed70e1c31e86452e1619c44669517172e5dac0b086cf0cba2284539918314815dae22180e306b15456af084930f0218f4322970b0d622334ba980412a2a0b54b83c441088a0d2c6e556c192125c24443871d2e0e5b0453557099ade5ca435888dcad835c2cb6083232d795c1e1c3970594d658b453056c9910e100c38e87672bc2124c31e970b0a721ac4020882b119a21d416c95c3064629acb6096bd9aea29546c295ad14b5576e389870f0f864f7ea5d81c2a24f170c09285be9a67576c516440388064f7c699803d040235bc28590a1116e2f0c26f84db115e5af4483869f224e1902b5ec4031a6608041e990a109be173c457803d1ade142c35988cb2e0934ce20193df2d925c24b8396bd116e22bcb1383870db219c434d85cf00c25c2c099850b214200c48a184e304fe0a0c13c877b28761ffc9d38227064e22fc69956bdad9212641e9802d005e1914b5e810c9d473a8c5365709ad92100c9ef87792e12122c45796272b422334483576980b2003a96cc17125b15d9eb7986d9115d5d961ad8c68ad93100cb64867127be1194bb18e9f2b9d5a9eb538ab6aec72334457575d8d3e5caaba9c33f06414f86086947b0ad2190a201d3e108061a7cb6a864109be136c8934403a7be100c9f097070e765d4c338869b0ef2137cbae572d956e5cb455f575d80821194baf83d30082173cbae9761aebe142cb8687a3048a5c42bafc7a1055a1e9aba9c63d2c4e0f4ab8dc33313fd5c1e34e96d50c7a190426f84db07a61bac0a59626a7c35c6cba9971f27be100cb8d975327c23a3c72786bea7c34f7c20187792e365d4c809890109be5c1c24580ad08ca1cec2e786ab00824f8433882450f465d763ff88bf1a432bd437a8d20aeb70914bab800ea7c300c4044808d0266020c0978061008235d4007970d054e3acc22281b1291a0c3c52893e114915d4e9ef84030ef2137c26884db1c8e5c6c35997070916173cba99759aeaa00c2babc1f1035d5d56b9f8040aea7020cba8c041105e5d3eb86800eae0f12641e9802d005e5c1aba6cb01159e2ba45f68b08ae9707240d757499506369c5845747807620dcb3e57458c7a14442e796272e0a5d0e01d8836ae8329fc68e8a4cae7f20bcb9ec2450f455cee0209739820e003ab93c7bf23055c6e20186410c7a5c9c9ef877909be4ecc245873b0b9e5c14419805b0ffe1e7c00781c9035e079cb8d972faa22298ab95c6430dd6052c08656c7aba25caaaecd5d12a561c3caec555baba211941e9863d0d3a5574b52952b2a961c3c748887b1572556c5714403a7be100cb9796c6ae6f075418e573592061bbc0a5818aae67298cb98d10514cd5c968828a94aaab460c523421b863e086c1914403ae4a119439d83d30c7a100caa2c6991111100e33895452a6226a4201865d2aaa2b92b96d10515755c96b9697252e5f137c3bc572daba2119439d83d30c7a26a434e972b8806436c387954aad8f5bccb6357298ac635bab93d3df0ef55c96b6394ff0b9e1accaf65723830249b2b90c39514715c5e1ca8372ae2b173cb8585112e2a5c36a3d87a2ac0f056c02f53dfac0e4f7cb4f8775005a00bc29a97072da959f607e81072e194f7e9ef877f09a2137cb8b820107a6173cb3e971f8d5e2222b3ec64102564ef4b3e571da11222fc542571ba67a2bc2b8cca9b151632e45475717ac0e1dfc26f97090b9e5c2c288848b28be1e8ca3d9715ae225c4e1228040ae2300c4b87c083001d5c36b818030ae1718f4b788644ae1312641e9802d005e18f4b83c6451d2e5af6004942ea7bf581c41180ad166e5af426d93df11d2237443a86b321ed4f7eb5e877509b6137cb0388230f421e8c28583d30b9e5c14466887505424f7ab82c6411066016cb81cfb9001d5c06af68322adff2b3c63a8aacadfb0dccb298a6aadf7243485c4d759aea28e2b7ccac915c65b345f756f7868203a2b7ac1bf14395bcea7f85cf2de3055caf656ef918622fc63196e8adcf12ac2ee5607adce5b24338960718c65bb67528a6cadd72ab46198aceadd3204cb6656e788ca5b9639d96dcadc7170c2d08ac7159e3a4c56456e1962e28e2b6fc4df09b61ba2b6eca6b2db7298c5328ebd1d215b660f9825b05695b5e53d83e115215b56850863cada72a0c1f08a98ada3204c69b56cf95022a5c1f0958cad9b29f41f08a92ad9706fc5285607997a5af426f84db2ac2221cb0388e92d92512441596c585b221d2ab0c69d2ac1581e39d96c90d66581c53584652d895b269d996c78c7a589c01e8d6ead8b5b0474996c3956e2b1caa58cdead83360cb5fcab923fe2b8ab5ed0a1092a1dfc29c8b35234218f4020882b05ae5aee4668874ad735af451c96b9150229ec53896bb14e95af65798aad160a2b3cb5dc4a71b115ae675e9182ad6f59444538d631b055ad646096b190125ac2b59caa91596343c57b56b190262bdab57c343063d5ab634d856aad571d943b8849491a7234c2b556a985560a9414455a7ab4e2b2ab20c45f0f4e) (ReplayFast.packedGroup 6 0x4f842488e532e3a47e4ba4890124222224bc686410bce173c09780311d6e0b6c1a58440af1b57b483e8dcaa42348441108444ae9347e4ba49789aa8a1902ba4d5ed22aa2222b8ed1f92e3a5d2435f97790bce01042e7975f01065d84018879f054e0a22ba4d1f90c825de402081012f255c76bbd85992a8a5c72ba3c0891e615c7648197490c121ba28fcd78d1111017602e8e538a2247e202ec0ad08061c740668d5b0ede394cb8e8901091a5d1c02e86bf0bde5de4020975f0c76017cbbb80312ee201ec097835924215dde12282d105115d1e01e803b2e8e20dc73b844502a21902b8ec0cd2a8a5dec02ec403019a01744444e538806123c06684652f12341cb8e85111ca55c760668403091a1194247876f2f12341cbc68d5b0e3a017433897772cee4224613971caeef0c74191835b010e01f40188041048a5dda02ec48d2f1a134426f871d0c8217cc02e9778af1303344819788a3ef14448fb57a394f25e8633e8a74af3f294c1968a9aaf3b5d1caf6579b865a403abc9c031048a0b3c14457499206190437781292e6949de13f83d69ab7356c06684030e765d243c093e109225e4c93b97998ce25e56bca8fc114d95e5e3ff9795917e29b293bcb9503f2102c1c3863d0c821444ba3812d00820f5c145825f04f21e8c3ff8a6b114e5e5445f8a8516062bac557927723b95e5645288a70a625e54460814914c2198c3408b44af2b2a145818aeb24ee1b144255793aef65e4625c978711115e3e45f8ad1218e2ababc5ce1320795e1e34c85f52be54f86af08493084a1e843d3975f005a00249f0803d106d5d266ad80cd0806137c2689787111249ce34c95f29ab7570c06684030e3a1c1c232873b1ab61e04249978b03f20f44ae183870f0a2224bc6978f010a0c842e783270bce1904b1d812d05160f5412f82790f461ffcba48a61114a229c298866312622d644c289eb0f9a5bb4362884b058e49cc879814909922c9c5f28aaeaf1f494c8af9778af170f44ae1977b2f0a5de4444808522a9356eae180cd1206100c38e846509be13442478a6b2f16341cbc695f30d5619c41c397790bde0104baf863b00be04cc1ea978f04f2356abc7ca5b117e47fc57555f38c8257cc2f9578d807a5d1c3578640af170334bc4d5452dbd5e1e1c3848f0ede12345ca965721122ebc8ff8a78af0b5dec34f97470c815dee288869b0c795de6bbb947b001d5dde3d193a72cb1341eb1995c72bbe0f845418a7914e6341c53a55df95122a6454792011515033620180cd2caa22bc45b8cbd24825decaef9781110e233431e85352286119439d977704ba5de2bc1d37b14e95dde26f84e3091e5ddabc0c6410c8a1ac46b75777870e28e46ba812d2bda545c0c79776aef7033445788cd2ef55dfe1b9977d86da050407c577b819a22dc45786410c7a04b429a803104f2232ca1d577995562b9c5668d4315fd5dde0718a5b14d231c44ff577594f2291ca3c8ae2aea3212c1368844a3432ad45628a4717b2283211ec37306de0a5c11e421194ea5b2468e40cd819a1acc201843d2bbe1e1401d803d0e3a1c1c232873b2342190429a80fd0296041cb3e8031001e1ffc3cf825f110e232c0d7955f03ce08443b782890b320e1c37797512edf2c045748acf1a862ab2ba8ca612ea229c453a84a70e6d5d4685e88a5114e14c401489ed1e421f32aefc6b3007a4dfa21ec6b3007a468432085351ade208cb3e40cd880602b421e8491091e033434e86412bda4554aef8b372ea259a602081012e7e00c2aefc69d0c7a088c4d04e7b873e29ba4d0d5df04bb29645338a65186a2972111c69d11ce5c24067c82311b90336201843d091e124438e80ad04ba2cdcb3488871a361e040678223008220bcb9f976105aa1e8c01885cf1cf604040664223815a100c38e843d091e0974b3488871a361e040678b370166088c32088d72e9d088eaf6810d0b9e04b409482230c41033e59b89092ea20104417973f2ec21e8c46e8ef90b9e268431d80cd8c42033c066805e9e4329645308a5d0af63c82b34c43d04ba2cdcafe84030e3a208cb8687a32cd21904466887529f20b7c16c8254acd3208cb868edb2eaa3ad212ec403087a123c12e88872cd124de096893684470d2c0708223087d5db6468844484bb100c21e848f0ed20084a7f95ed0b9e1c74056825d0d5a1ac431095fd119a235ca8b88752ede43dcbb6576f9d6a0b4c020576d825a04a4191835501c10976247876929fe03b438e84650e7618f46b79709110e00fc2a088e903ea5db475a810d0012010c12e9491070e29ac453976f10f621fc52e85ab14b2287452a8a5706de129c39a83df1e995dbe52e8f2114c21b14b60cc7514b13c8684d8a58887b10f434e84030e3a1194443863d0c8214d4af095ed09be138c26d876f0ece5b7c37588eb0252062c018810d277a02d4073825f00865b04535835505f20c8c1c388a514b6229c33286672c3a170c7908074aed72ac463a8a9caa2b2d54571443d880602b42328887087a2cdca8a848d1a365b0433888cd11ae18ecb8687a3001e0104b9f82a100625dbc925805f01325dacbb9cabf19ca2b3a925c13324955dae33880991d52060c22283872ed55dc60408b96ad832cdca8a848d0c825b044659759ae1a3b6cbac576f94d6296c530865d240259d4b2f576b94b633948ff8ac4ad93))) (q (q (ReplayFast.packedGroup 6 0xd0cb95970b063d5cae1c38d172ba2559e4528a6aa55b00bcae197d70362077c0d587a7255a29acab395f71b4a5e0aa51c05d27c2125c3bb877109be126401683d32bd25f54056972b0eee0d0c47e96df2e161914a5180091d2d5cae1e98499005e00b4ae182eb2fae077c0d581a900121e9cbae972b10621a6cbf1c2b500815f865338a1d1e92295a9f0d3e100ba5f7e44688aeafbb5ac46d357dbac362b02b2dca6d2d6259fa9f0d3e100ba1db43b297d52cb553765358a6d1ab65372becd70b29fe35bcbcec03d2bd9537650f8a8514fe29bc53e880929b9596e51c8a55203e29b29f0d3e10922017438e965b06865972b2dd3e100ba1d94bea965b1a2e0804bce4d17aebe394c68b565b80ba5f5438e87650ed64f84248965b1ade00f4bced4ff2bda224c2e7565b8a2216644498885111a22542e792b5063a0234bce83d5222e190413c8e8f0f454f8602e876b0eca1c74bea900b27c21dacaf0876d0eca1c74bec965b0ed6578438e83432e160c82becc76d0eca570cbeb965b910a596abebd70b06455f56441805ca78f4f1c51d57d38f7e3e82be8ca8314f229cc9008a74ad935b2456757cf9602197457257cd86460c741a48090af972f64541500da01a49e2be3ca8316122b3c54c8f2915d15ea66ad8a52af232a2466f8a8aaf0f2a8c5628d0f15c558260be83589cf734745214bd9914e2776b298e7b1475100e2019574884b30cc53a4403914e228c6c187af019b29fc5eb8a9480bb03345ec840300ba22bc45b842513ba2a0457c8b07102658242488bc32d9f34dc54b5609960e2be4af0960918c65b3ab04caff0c7a19c466d49dd819a2f64201805d115e22dc4ee96090922450c5e189072ecf1da4b405609884a5784be58a6c9b6f19c4be449dd819a2f64201805d115e22dc21283870e3a119439d86250d8623cc47b960909225d9c8a1863d09e635bc2af97871b6e5ac446088bf13ba5b32b04d5e12f6209727b8d79314aa407c51e8a1b07c23dc2939cda714a92f6620180cd00ba22bc45b842517b21da49f0849124e54abe619873700721c049575273915e22dc5e189071ca65e42722c2331a9e1e8a6dbca8516062abc5688a532f3e2a6c25382ed061a01842e784cb0992182450c80bd017210744208db697b322bc45b84250f0223cc746853522865a025aecf4d0e6910961c3889f08ca189426f84d109b6123c3b7848d0ece450c5e1890724e657243619657084a5e4c40497931db2341c50f8a752b3e28ec5378cdf17b2449c1629245223e10748c7817516ba19aa683d01f173334dc51e44259db2595c5428b03146e2b4476e8a5315363d242e18d69058a0f7c1ee806b036610748a281611c8a177202ec0cd08061c7439d805d084a341c3b497a911125824b40888914da2994409849129d622fc3388a551976369c5cc8b97093a50dc2f957a98806341c3b4876700ba033438e97c72f525784be5cca72f93330c53257a988ca5784bd897a92ced5f1e0668888ada329e4b688a8eaf532c245608aeb0cba171cbd488a6af8b21ac22357c394e20f8454349dd8a8232ec65888130dfa2eb40f3879902920a6c119819f125e06bc4ee800f0d26010c8a257c18c124ad2bdfc12108395ef6b198ca72f7722fc40997b995f62b24571920115715afeb5f8afaaf6f33f4adf57b58ce25ba645f96e911855bde5608edd0b85341e212805d019a100c68396f72f6a5ebcb04d60922a95ed6b7b8d072bc25ec4b1197ad2f555eceb168e0915c95ec634c863c885f0c842178322af5f54e4535573592061a6431f86e90c025cd25e4cb9517915eb63388e9eaf57578431e57a9870e018419156f79a0e2682b37ca6f165e28ea683c76f14da5ac4683966f2e2a374cb7b9680ae2b136c26884df0d321bac2f98187277a1902b37cd070ede240cb3796811a0e5c54b7bc4d109be1c7432095f32e0159be34c96de9a0f1dbc2478a6d14d2123438e8d072c562e54b7b966f01615bde246848f0ede29b4b158b952d621c74b7b974994c25d2445f56f794da58ac27184df2f520624b7b57a994da58acb5884db09be1cec75f88bf0ce25b7c37581610876299c5328a5d13fe0c9468885db00c202fa683c48f08ca240c68397152dbd5e9e3388ea4af4b5ac4a90579394fe407c526578f94fa407c5255415a82a2932b8ac6711d3e5c52bc1ca8314f21974539442580ba1092bb0ca7d14e25e0c53f545f82b6517aba4c67d14b9555eaab8b06ae2b2a145848a9b2c2a4bc2b89c7af25e158c6b188b06a8bf054c31f4edd9dba2b02212c03d1ade080202ec0cd08061c74056805d084a1244729978f2e92517c3d1970d2e261904bb08e530d7e517c3d185e72e295d8647f9760ae935e3c20184251ca6033402e871d2e9257f4bc9578f8806109424880cd00ba1da43b3871d2f1e59f4bd3578f807607d4100873b0ffe1e7cbd286410ce21abcbc757a7ae3e1902bd2c1072cb15e4ea2f89052e315d86bb090d704f20b7cbc6c6df08895d8612a971105b258142e757499ca6517cba457139db65c4c75a57499ca65c343d18041001e5d8415082450b9e581475a971d82021902b8cd4f90f4559feb8c8d372cfe29e2908c69f0c8259f40a5885523f3215c3774425880601743b395e1084a1e843d38825040251ea6add01f147101760668d5b08061c74056805d0f02) (ReplayFast.packedGroup 6 0x588402e57f3927a5fbabf8d7eb00615fbe960800ea1f32c9c2d690f8afdb551c74887b52c315fae1de88b6afd3091c0d757e59fd62872b65caf717da2b8ab63c20d05695866b658a34abc75b1cb615541aa822c0c9718a9aaa83200c45e900f1529549647f8dc4a9475f3c55d52e3873e3822956d6192f725dbcaa092ad157630d454e52ad8b7e4804be78c3515453776b608a5c9b9f2bdc54992e3145d3486129838499134a746ee9636892f322444984970b9e02146448885001e3224232805d092e306c69092ad256a02b42e797e92daa19c485088832542528c0468eb7092a00bc10086bf007e15a43b9888d112a578c6e782e2a9471cec9f0ce9f2b154ab624b8c890c0e173c042808d015a5f0402e8d212a4a428424a96d5040214e434d800f008209341be83af2559348638e8491112a4a7a644c05d1836125c2328c8909be172469090a1092a5b54960853927c2528aba9c3af268d528e3bf95b9294655ee0e5800ea9471dfc338873b06425d4c9b882210c421ab4afd8cfd2b154f8624b805d1912137c2e48d210bea4284abd88889a431c7424896369913125c2e78085001e017424b80ad18364ad42e7808d010a528c6448d210a6a18f43228dcb0916007c3bf82010a724f840e597ed25422cd435585692fca30ac18e82212bf55f9639d9745070e5b8e75e88a499134f8438e84911d6a4a7464453e1a7c25b8aa51c49700ba02b42e794a3010a4ad4bf297eb21421dfc00f96d504021a6c00797ed8396010412681f105ae0df418b8226afd7173cbf4c085011a5492bf3c67119855f96a518085011a5b8e3bc952589163482a51c085011a4f862488d21a53a00c4644d3e106f9125e02e80ad1a42322426f8d87092e224c30c4d878bce18f224bcc8909be125c38e805d015a348496094a3113618546c354a3815a017469092c11912137c24b871d2a4a528c00796f72dc618f2bebc32301b60c72ba2cb09159e2beca9e8aacadc71a6c36c97d4a9475ec425d92c10f0256e400796f72af65b8a9d9c1f12ba9322602e80ad1a424b0460d84650e76528c24c84972bd2566c01793b30ee21ddc6449744af67197455c4c89a582306c44196f7001e4a844d488312d5a0104126837d075e588c17596b119120ad2b63d6c70dee5ee2baecca315c15c5632e8d18a767528c02e8c1b2bd2125c0568d212582119439d97152eba1dd400792a12f664ecc31e82010ce21aac020824d06fa0e1cac597d399865afaabbd565117d4ece60d84652582126400792a1005e00b4abb92ef18364a84be989052faa00fcaac856927655f5602095d51d660a8c43a57d3807a00ec41c9558af67528c056805d1a421cec2328c1b25825c54bae800f254226a4af48b35087a221c31e97bd03625ecabdec7132d855ece020882b2baa0a8cb5d56c3ad862bcabaed7152946017460d80ad1a424b04232873b2e8b003c95089a92d8d55de4d492c103621c4cabb571588ca01740568d211836528cb7b971528ba5b92b9ad34f168955de4d48ab7145a2bd40078ac715da55dcab28195117e331c34880492a12451465d571580ba02b469096f72946566caf492c10ef655ec00792a103965b8e41896ad2dc55bde084869f0c7d5b8eaea81f1008155deb718ab6a94701740568d2125821c74a5187650eda1dac8058e69004200b4be695770c7a0804442889522b64aec6c355779cd24b0460d88832f6256e432283792aee59660f39658aaef1cecb1196b12aee2d54533562396122c0c51b8a9b15fa5854b4255d5abaa0102a51c71d00ba02b469092c118361194a5187670ed2124c016802f0a724bbcb7b97152e565ef431e86ab2c4620e4759800eac472414a7c955910ea588c007572ba58256e2b8ac05d015a3484a5192c10e3a1d9c249802d25de5bdcbd88888a5df0ebc88092eeadef10f43b384930a721c7402e92c10c7a235c35888cd001e21d4a7c80412c470a8c0d7558390465472a51c05d18361c740568d2125821194a518781092636cc01685392b065bdcadc97a52c455bde48197350dd2445c338869b26e20184b7b8e9f2c571e84baf8836ab0701740568d212582306ca5187810e3a124c0169549070e119439d88872b0656e4bdc97b32edd56e6950800eab0702b4690957b8d3a18f2a51c71d091a4a74b1b837d06fe20cc9f0c247001d348629a83d3253a1c741be837f2c6e042c41982472b2d017602e97df1a41357653d8d5d143d348602e8d2127c255eca5146bb807e1aeaabdc7712af5528e02e8d2127c2528cabdd0a12b714f46ac5957527a255ecac155b991265376b8585cea94701743bb97d529464f84adc84df1a42173cbec8d210916017426f85cf011a00c404294a327c25f54ba28885001e3a3c7dc54a380ba348430385cf27c2528c3b894dca947017469086070b9e4f84a5194dda1425c2aa51c05d27c25f54232873b0eee528ca6e8af516122c0c51b97d314a5528e690848b00ba181c2e780ad011a00c4a518343172a23f4220827d0639528e02e8d210c0e173c04692b509b64ab644691169a434f84bea805d092e1dc43bb92ad2b724ab402e93e1092e1ddc3b883d32faa119439d94a32e2a348468b962aa9bb29ac6ad93c6a9474ab402e93e1092e1ddc3b883d32faa345c39d94dca55b01749f084970eee1dc424c97d50e76528c23283d3255a)) (q (ReplayFast.packedGroup 6 0x1c3c18496011142171a9e8c2432d8e0a22806c9a90ce2119439d86ab0d36562cae595fb2e8a4034ad39591117e1c4c0dc940a9ca72dec4d48671001a11943bf81e12a6611fc24080312922090c02086ab2ff92dee232871d0912121cb1980310082090ca484b6b84860df224bc05d08be1914100843d092e19c402e845f087a119439d9580892f040c33884650912121c018963300820b4caa295fd2f2e21d221ec2011ca62dea02ec43d00ba2dac9e884970c7a190420f97f91ade0de4141803f2a6a5b543bb955e892f10f4bef8496aac7564457a4497887a220c02e93d116d624f432297f306f219c4232873b092e4f841c3873b0e3a06bc0f3956d2b32518e7048a64892f2dac02e8497087a4f44bf9893d0c8a0de408182010eca1dccb55802f0a720f640f2956311f65f529e8cb6b087a017424b80ad116e4f4420f94632ff14f46441893d0c8a040c100867108ca1cecb1197f306fa091c126803100821aac34d964b2ba24f444d487770916436c4518d052a95592e3b58e9f1b15588e33884650e761d94ac0d7c92b1546766618a2e96d701745b5919d16e218f432091c502120a0c2889778a33b10f4bef8b6b00ba3fe4ac080ad00ba125c29a863b07a64284a3884df23395886099912aab0302b402e843d092e1dac7fc95e10a6a18eca388893233b44ac09985ce96d701740568b6b1c5647125b5c43d11062dac056805d2b02345a5b5c0ad00ba375421e876500ba1dc485097ee887b10f402e80ad16d6467421e805d015a37545b5805d015a5882b03cff90c7634841c2824b04a200c4099800f2c0e58d2b10d5812fdd578eb1595818c760dfa8cecff90a6a18ec6908ff90c760e148ce824b02b6003c01891a18266017a8cecff90c760e14128964a9ff319141bc87a699ff1acc0858b672c692dae21e805d238a092c32081090c7a1444056837d16e20a0c0078ec91d66010221ed19d107610f4b1081951ff226a402e8497015a119439d91a10ce224f432282012b02227c67f81f90eea5a7c28e88b718c644f41c3837910aa21a465980410a821aac5b589a911865644389870f04e222fc9c4c29f10262a4c3e783e5271156560b7936096d72c1c54d979f16d532ce0f882b496d72abc3388ad1196636748428c7523de01445b54cffa34210f47fc84970e7619c42328cff135222fcabb940b0e2606fcac7c813145d560602e91a1127a0804338919d087a58840ca8ff9015a119439d95810eea578c1be824d00821aac34d958b2b2a5d14ac7900d9352564445f870f1d260a7c3e588a115922a9c8068ae2abc74674ac0969f0a7200bc7fc8775087a125c02e91a1127a191408182010ce258840ca80ad08ca1cec1c3837907b20b84ac595a70d5601040f88cfd0569569eac597b72e8a563e45295910f6a1f2c5648aa715c636748428c75217201444865581887a3fe424b91a10e7626a4a99867108ca56028d0d19d087a0174b108ff91352125c05684650e765b54bfc8775048e0df41de8283076254ccac091a103ce5fa2ac0c9a92aee3414b0c8712aa63293c57c8b05152e2e1c57851a1935254ccac788bd0e65467639d80ad00ba3fe4b10843d0ef2467449e82010c8a040c8d095452a9d468623295311d020e1c1be8247049a00c4020848b0d561a6caf1519d88ca5fe4123837d070e0ef48d09012887b58847fc805d015a5e04084919d087a1dd48508b35008220ac12681f105ae0ad221ed19d00ba58847fc8497015a1dfc26d843d197a5e040819449105609341be93d507b254a616996baa7ab20ac47496c4887b017405697f9048e4f5421e519d80ba5e0408181092c4200247fc8497015a119439d877b0ef2137c27188872b021ac434e8041049a0df41c39623077a4674018818f09160254a8b952901c629a4ad396a7184228446488a0eac475e0408495810d6201040f881032ab6122c01881c92fd1560623297f9048e0df41c383bd2fea4686740952a9ff3017424b84650e761c74b1080091ff21da43b38021087a46846319465116e0e1c1de83bf1d6a5fe48ad95e1012a19141008379035e079cb1186bf06aa361c0758a6d2b0232c45258ab9184228428d0c71d2c423fe43b4843d00ba02b48d0893d0c8a0804bfd824706fa0ec444497b10d5657f448297d4aff7040c49e84651d6a58ccaea97fb1bc558ce33886ab0d365eecb1957fd8d365eeabfdc3870ce22224bd897d314d9588e01f81f4887b017421e91a10d621a7446695fd2fa9468631e97f91ade091cab14ff980ba588424b80ad23423fe4aa788b7077a5514bfc4ff98e3a1194b11876f1ff25fe4338893d0c8a0804081803109225fecaea86ab0d365eecb1857fb83e222243558040aff318f432085352a83040c0184ff98e76091cbf4837d03ce0ec4aa0956d17d63fe2aa0d6e12a825ac45ed8a64aa83294c57e8b092a822f6ab11c71d0e761e04247848d2ff219c449e8645020600c4123837d07623a7cb1157f98f021cec32081030062091cbf4837d03ce0e1c1d889032c465b7cb588bdb2d7d468602e96210e3a125c05684652f02221c08481032ff218f4358869d119a575402088af1bc607c41c3878109be138c247848d1bd229ac01883b1031e0d54075962d23415fe6bc08103110e1c7429a8d6f006200fc123955f2fef1dbc4d057f595f22bfc7048b04ac43) (q (ReplayFast.packedGroup 6 0xfcc16c837d056a0e1c3ff88a5118222fc0a48a6113965ecac01c9df050607441be83f3001e60062868040aff71ca44ef8a6b114e0e1cbfd837cafff3654a7c57fd95822bac52991cf15355fce65c9786ad8b5b24b62568f8ed201745b8863d0c82040cbf9968e93975ae44e557f59db25fd2ac6c37f07060aac12b5589911256245b8876900ba1cecbd8864102065fcc3948a6d11fe29acac697fb87b65a32beed0d7006156364ef864102125ec427985d70d860d74312837d070e0a0ca3888a503ba14cc28181a90dde010421982b50ffe230445f814914ca272e37e8cb119761e643de8551224a1a4c4e5897aab131d9c3b4805d0e765f745b887290c7a190408197f10362277cbea837d07b6563476c96732fea2bf451b8aaf16122b445298edd1536562437e8bb11c5238ec63a8b2f094e11c409e87bd16895fd6af788c128162eb48078afaafbb2dc402e97b10c82040cbee97f38e525fc60ed81d300625f7e283800eafbb1904081876900ba5a3e39489df2faa0df41ed968eafab0a0c1ec57d382162ccabe8c28307015ef65ca8288af7701040848646af6f1f24451579fadca2beabcbc1d52a915e4641588dcaef32a5c1cf8a4eaedf5f7452a576d9b4a29b2874d0e90061518ea318a66ae272f64535565facbe2f5cbc856c3ad862b22b80d29d2f995b965258c7315255b165218c7315155b0e66f8ab8ad5b1634b5656bd84fe0ad2b19c8231649562e37e8734aa5307c4ba5547585be51c414453e194e233d453c4e5394f22f5c5474b7bacda2dec64097b8841b33ac50b40ad97ae2a6a02ec05d08be0834bef80ad0c79226e3038496815b083444193e128ea017422f843d041a02b4ac5803f00765af4232889b0e7658ca44dd58b08be00340058483090e00fc2cc876d113620c43228e970056096c1758e529137191447e8e972a5204a444d86f2ab1719c4b25958aaa3f1aaca8f564b8d361a7c0205611ac222a4a9f0c20d11064f8402e845f28ea10f4b25820cad7b221435f56bb94c25ae632e8a5aad575ecc571564b8ce2562e232873b1d3e362c3b5958aac470ebc1a195dea7c3017422f843d015a0834441869928ea19c49f096230eee3a7cbed562388be080434d80411106191408184650e76588cb1955fdabfa3a445255633ab1658c6531973114d5588e0068487106207cc0188243056a09fc1be53e188ca1cec24493e0abfb3a447d08a2eabbf0df41508440aab72a9c5178a4b15721d6c508553385b21112a94c9371d2d51d61068c9300ba117c1068883087a588a106c05d08be083431e478395022c1457c8af1152e1ed4978471da4a65c0224bd4750dd50b3e144949110d61bba106c05d08be002c167820d0c8a080492988b6841b0b3c02e845f015a1cec21e84970d5a1a74106871d2a661194241848916f6577cbdc97d12e265dba38ec45f04021ac402086ad001a002c3228e970056096c09492530e761c74a94955b09021e0aa94c4830f011c7646882d52ed9083624b869d0d6257f402e845f04020104356800d087a0b3c00586451d2e00ac12d81290226494cb85844b015a119439d93d50e3a0834240877513525ef4b61952915062afc51a8ae9159e59b40de81b50cb6320c48682f5198d54a67498d832d7d0836415877f05ae0ad40f3820d042a0c94b5c471d88ca1cec38e848309121da401086190646545c535835501d25af4b0b449788ca02b402e82cf08be10f4b72800d0016117c3228e970056096c094820124a611942418489092e19c441887812c66010446895292dd2362aa94c6710d325ba4b1848d185aa10fc10a82b4892f122438e800d0016117c3228e970056096c094820124a65c2c33884652c66010424b88d12f625ba45428b0915822bac54d93d18cba2f5a468c6712dd20c8cb0644978ed20b6422288551ca50b3e02e845f0c8a040c24b9529040202b4b2586b1008251a43bc877b08fe00c41de82cf117223449e856a7948206fc512546d916e1214a36564b80ba117c21e86712b035f245365529890e5fc2956d47106f9125e02e845f087a191408182010e76125c35886ad0d3a0104afe92ad2a5254ceaad84810ef154a602e845f0c8a040c21e84970d5a1a7410086b1008257f4956867108ca1ceca99952908fe5604ae5cacf157e1684b7f5581ad8655167499534aa5320aca948030aa674ab44158481090a1dfc01882cf2d754ab6232871d090612242438031048654cc39d97b9255a1e04bb795ab059e38241c38288aa6720aca944b7b9576528c66f8aca892f125c02e845f087a19c4232873b27c2017422f843d092e20c43228103040219c405684650906122424387812c6600c402082cf27a20e1c44497b12fa6362a24bc05d08be10f4100864516f6125a806c1bf259d2dee08180ad16f60de4806873b08ca19c4ac0500d90d22154006846509121da4b1980411ca707cc15a4b7b815a119439d8b7b1ca6562c1be8b7b0ce2403423f84850efe54ccaa255a7954a56665638ced156d54ce33888ff14b630ac0b08cc315f62b8c32e86cea01b19c42328031048609dc02086ab0d36241480684812f7540365e4877e9ca72dec434885510ce02b4232873b1ca61dd4806804127a200c4242958b0ce254ccaa2c9050d32330ca9acaa7157233b456455338ce223fc52d97d3135222fcab2940b0e26) (ReplayFast.packedGroup 6 0x2d740e98889285e142c2899844b08f02342e958458062003c080808100be17bc3205837927e2724c1b4e459c8a0db2737cb5d305e1f4c3b498331cdd610e0318f4cb0830e54176836c9cdf2954737983f918228746328a389cdf1ffc737583d8676004c04e85e3027a030ac1bc4cb099a149c2c0582f94da60bc5ae87670ed260cc39d9836b0770e5c1cc835f1f563cd2c1cc8330c8160de5348a55143a29944098cbb19622eb452c8d0f094a12841f48a5d1e9a0bd46c285a70096014452d92b729ca27fac19c71900b960be5ae87690c4a60bc5838a852cee2c2457e8a3714a60bb41ca86c306620c346c28d1d23063da42dc8e130a6240f2c17ca55147229945d68c651439500694e983296bb272ca0087df16ba60bc5365835a8e260ce32298318f3a0e0ac17d0e10ce24712bd2c80912dd5006a008b5d139660bc3fc85372f4a29b2c17c3b704f60df41ed9825ad6a29b2c0bc3b1167522d657f88b5160d5fc629b863ca803272c5ae87ab06ba50043388e9f1612605c529540194d618f427997f12d6250045324b5d93961c6c39d87d30ed21d9c3f387f510ba2184081982528e2390cc178b331c6e0fcc02086ab16ba29b2c17d471020660a40ae83f3305b457c020582b914629aac14c441088a060c1ac58259c866094b1b929f304f021c1ad58258ce21eacbe48b0915362cbc52958239f622ab2bffcc752d8b168452d566382060f62af1ca5b2bc6598c81996c8abc76084b6288a7094e3ec654e865d1545161e4e5805d0e52161c0e98fb107fa0ffcaf19635ac6a2dc2af1cb3500813ec602e87290b0e074c0ed876713963ec494e83af2ffe219c29f95e3119a1902af1d29d0a06074c085810906f2578abffc9cb30460e14bff85330c89608e085810906f22cd4af1c76903e60104415800f056a141c4358d4c9f6356340858103166a00c4007850708c6221c25e458780ba1ca43b489cb13be608c2c38fb111d25f5408188cf07093ec60ee89df2bc60ff41fb83772ba60b8c7d888290aae21d2af1c1a9070a040c08497d5303e010435895e2b03f20ac16c82b48b0f607c2c358238ed2277c4e5828303a24b4459a97b3aba60df259ad7b31669608655684a7159d607e467837cae5720a443a55e3905223722c3c38306fa040c1fe83f72ba600c417188290b0e21d24e5c05d1396578c3948c1b115e581cc0c981f20ca0efc018850b2e55607e1419064ac0f1da442a89df0f45578e53689cb00ba1ca4b0396b12bc607340eb88af2a9e22dc1df8031303e003c6e98b70b03f602c28386dd1a99578e4e5805d0e52306cb0396b110621e044ef95e303a206a4457954f116e23dc1df82eb0062163c29f85031ab26072b03ca6d0ed201744e587291836277cb0381d1035222bc45b886710aa21a41df80310a7e140cc0e83db06ee3134320569d91862eb4b4e581d870a0ad494956078ed2272c02e95e38e52306c0ee8283116d2d4694e837e93972d444e5981d23ee578cae29296abc747dcb1585130a16581caf1581d80ba272c5a8872916e260740e891c4b03b0174c0c800eb0371e8c12591c4b033144c23187a10ace58aa74dd2a104a606bc28887a3056220da5a8c9cb16a22c241ae981714a6017439d872903b228dc57e8b0310021bf4b0a8c811c123a6c3c990390e66049c2919040b02f2bf458188010dfa585439d8c811c1246c474d8793024e148c498897b224a2d52bf8cafd0dfa585496f8e9a96a3272cbd697f116a16056259846296a3272cbd68b50b0234b7c3c8580b8c8218f4081850700612d465a8980b30220734c09cb71241f19040818031241e003ac05cb5100ba075c39452e18f5e4b825a8c9cb2f5a2d42b82c23306f92d464e5970500ba2d44084872913be0e12b82d6b11ab12d46c08805d13961e045a881dd0012277c1be8385025a5f540189259070e07740d489df0f0220c4c058041056a10d421997d12e0949662e992590b95602e02e980a96a3277cb58828316a12cae595800eb0230174394580f8762378cbf4580b8b06140c29f57d18dde1394376571f93be5f440ee49cbb016272cb8f917f2a660102a4ac341292960362d08d2cb017272cc04d17f2a666012c03c7ff1f7160168cf8040a2ff209c8bf55138c02544aa99c511104a1e824e5c9cb14d94e161f9953293974e144e587670ed21cec5aec671117e230c60e8813154e2b245179085094e36745ae8c74a1570e948555385939601749c297fb8bce172a9c2c767139619c434c9384ae8b0e94453568f8f7a2d229c2c8bf1026230c45f829f15f62a9c55c8ae30cba4e1465149cb94da5a3c4e587670ed20174bfd97452fe7172c2e9808b0c415d1639d97450c7a13ccbf98aa7159228bc5718bef0cfa129c8018d9d18ea42145aec14510f616b45ae57f38dfa204c3c887bd102632ec6588bad0f765e1cbf988bf0536290c70f9108b007076cb1b57fbaff65fc65b8805d0e52190431e81032fe15fee4e5805d2ff50b2e49a897f05955fee3208f8521395a3e4e5805d0c822dc431e85cb0ba6182408a872903b6074cbef883293972224b4789cb16e218f432081032fe24bba4e5c9cb14d956260d981a785de07a40d349cb8e7656243b4805d2d1e190408481030c7a2dc44e557b38a1a003a4e5ca6b09e6175c1ae86252ff61ca44ef98030062077428181a90082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d644e48b270afe47d436958758c0a172a67cc73b08ca33e402e587396b215fc331816f0da161c65ac83ad1f6a2c9ac37c277132961b66728cc70b42051402785dd007245144cf82f307d561ae651865d1b36414ca2b88a6b0d34c5490341a7834e2992c33d2d7139d619619b86830d0222f41f190a530c224e44e781bd04da09cc491820913c2005ac31c691164e530c5ac58618d0601a2a61c6672316229a979c00503d212bc39a52c788ee1f24387506d82de1b526f7c8f329850bde2a691a4834f069c4e589a90efe130439d881318f20bdc45f8def18c628847ccc8132a2232ec5d6855107c6052401c893912e226cc0f785d925e537be51a92cf1d26358c64a8cbb269e2eb4137852d024e442217bc9a90982204c17c86252a2222fc65d8bad029215440f481eb102643cc49c8def12ee26cc69b85d905ee22026f7c1490aa207ac01c8939133e26cc1f585d91bde220217bc2f7004e08ec7cc45d98aa2176422b84ae9bdf0bd41b38f4d08aa2e1217bc98b12ee0bda63cc9cb14c5314647f891d831231420d3c9cb135220ec39d81a7113e24745768a4b145e45e40df83310f56017438992c70a5e2ae4237985d152623d463c8f691bde29f263cc3310f9e27944f5893100e641b463c830eb0bb06fc198871308de45e42978e3b30b62074c2f83e530b9617e198893513ca1f3c011945505e248d2c2ed2d70f9e27944f58935126247d41ce8418b0b706fc198871308de38ec85287310e6622fc4608551029243cc7a68fdb23e54b1e2e988b700c24b1ac2cc14b30af04a40c558558b2a17f4374491d834e318c48e584d997615446589153192e2eb40a4829b221200e47d7899f07d5247640981a713961dfc39d88bf0ce224746cf864110ba0174c24c5cb3077174c3068114923b32c45d6829b102622fc65d85511db226a43128a63123a286c51e8a4121e642941f08c9712ee262c7ed888105ef0bdc00184fb0f221e643dc9124923b0a6c0a4855122a6247451289350072325c641897100e648a40f7491da2a60a6c2a88c6522f206fcc1d41a793961cec48e840b034e2bcc57d8a352c02294445f951103d6612465d41a7923a102c4e5877f0e76069cc268a64b0a726b423c5851917e1cc446090f3089a269423c584d8b6a26a42608813309a34149678d63192a2e24296826f024e445401489acb09f1ed48a98d05259e358c64a852d024e0bf492f903cb09b204c5168a49117e32eca849849975a15440a48c651875069e4d4984915da292c5178ab9066245e40df87cb0f9234147328e3b08de069c571984b1592331c17782f11c522d220d3c65d1c3e3f74498892d12f6244c11f81a6b09723fc2ca85fd0d321ba279cc81d1e71612640988bf0ce260febfa8a62b07743cc38987b712ee262c226912509f62e12bfad2df1711247639d89cb0c4a5fd44d48a632f9236945328a6b1a0a4d3c96788bd0f6a32c465d8d63192a1134296826f032e2e243c98551123a08eabc4c4b3001d527e017949ead9f164c0185463866e0ce44fd4f71902629f25d5c0850ba5272e4e58a6c96bb60ec83249cb96ba60cc5d589cb28c61f6c3948f7115fe2a044049789039a075ca17850b2b425b3abc4ca812f1248c4c1f9088af135b3c5404f71b0662d74a3187db0e522eac4e58f71039a075ca17850b20ca22bcad089070a1600c409697889ee360cc5ae94630fb61ca45d589cb1ee260fc4ef87a7308b142cad0583f878a41927b8c7db116e0e1c7b8983b85061f6c0e991430a1650bac1cca73303334dc54457af95ee2b8c7af884497332e6451d55f3920e22baa31ca6928c62eac4e58b5d2be61eacb588e9f0ce2299437e9810abe75ac445b83c524e5518e5d596b113962d74c19873b28c61dbcaf987ab178e1fbc9398bc318c223dcb5892731d3e5ad433883db14ce5ebc2e9812b0c815ebeb58825d0c8218f4094932d108e0adc21f834b0c465a6aaf9cb5d1756272ca3196b1115e22dc939843711ee0f2421897ad116e19043b79833277a57cc2e585d3022a17ec12e55f38ede60cc6f4825d0c7a4cb4af9862301c208743945463ad6260fc52a4c858d3e19024e5cb5d13962f1c0818bab0fb65ac464288be97572d74c1987e513962eaca31872903b6074ca1790650a16450abb3d6e91a6e5b4433e8a8aa8c72d743f289cb18c629546d2968c97572d745d587e513965d9a5aecb5d14d94b8633386651905444e34c85fd0be539be279970a96bb2d745344e0b867e382a590c60d1641382e0ec91130e512d76a318b5d1cde60cc39d8e0b0ede4b8452a51118e364442970d2e114d63f0446088bf143a299c1f39039214a5ebc45288a3108a4bac1cc85291e695ebe53387ab0f8a606439481db03a650bc007850b008600c4089892d2212244cb33c6ff0e614b865358a552d623a7cb5a8a6514ce5a1c37e8e0925d660ea705d46316ba39bcc19878103b2382c52a81d91e261ca43ee8fc1117e369c33898392ccd382e7058a6b04ba2954b5897af0d322294b5a835f14ca4b84533582f84d64422a31cb5d1cde518c3b78d5b14a9518e737878128c660ccc178a6b14ce28e44049183117e1eac33898190e5218f432081cd03ae142c0078101006160be5ae8a54a8c72d74737946296eb460c5ba8b9ea8c72954535972128c539be53698331cde60bc3e9872903b6) (ReplayFast.packedGroup 6 0x606a78dc6050c8249f424b977b25ce217442a88ff0252052c02e818b2e1a17345e2c07f001d24ee49d89cb034e1dfc78d87d500ba62945e29074a66751bc99950759186318c1ed95272dad2f163ea805d314a130441d873b30fe41d45128a2b0dea22fc60e881f30da196c32f90fb30ee422412f8a1f178a00c283ad87f0faa017439d90749edf1bd48bc833706163d9c821839d1edd61762a28730a0eb6294c2e90751e9629cc46183db2a4d6176c5284c130ba22fc40f9898b14b1f54c515899983a1bd43ea883b313261b432d865f21f661dc4e781bd04e6410c2de98a51edb23d47b658a59db20c4c51e586d8d9e1b348fa8935138615fc23b852b0e1d617646183db0dea1f5444f878510763d2cc2e986d3147142c2c8853eb0db43ec51d9527b13a523ca9350fba28622da78dc93b1396069c3bf84c1107643ec55b8af31e362b84aa58d9b1946229c45f8c1d0d9a09cc40f852b30ed3c6e516883b0d861654c4a98a315221654c4a88bf183a230c3ff881f311a1a6456385a11e3661b2c51c785066e3d2c45f8a7b103a207c98a88c307b60f9459389351372255cc4e8387253a22944538a490cca1f340dd934323e70c4c0388174a1f724ec4e581a70efe130441d873b21f6289451a91f31456366c8da8ca3269e30743e59876a3e7289437a91f314421654c4a88bf0ffe207440f988d11861a64c368a26a3e7289445f881d103e61e4c3088c2a1f743ec49d89cb0efe130441d873b23e62afc55a91b51b36415cc438c1d30ed619e60e8f351185556685e8f349beb51c46fa51f3927622fc3ff81a71c461cec4e5877f098224ec87d955930ce1bd445f881f103a230cc3681a714d6230c1ed91b520ae47ccc358a473106626e53c98979e6a42ee33390bab0cf1bd445f881f103a230cc368a99151e46d48f9986aaab343ec49d89cb034e1dfc260883b0e76621caac8abf156a61e48da8c1d11860f945938935138661caaacc40b120a20ec45f98970ffe00bc3eb850b0b22556443a91e585421e9287dc6f51276272c0d3877f0b2a62548f28327066e0cec87d989b0d321a7c34d9866a1f72a2450390fb031249b2c33d86711fe165445f88c30ffe0f6cbee818721ee111ac33ca8b008216845f3828b19ca2204461814530cd626e2ca9895117e1ffcc468a56b0cf24e4027894b014147960d389cb0efe1654c4a893b09821cecc3386990d3e1a6c8f2989b14b55f7671897dcb1072e54c418b32b143209c16c83f327ba1112c4dd8870dea22fc60e88c30ffe0f6cc368a8b008223fc16c93dd088a2b3c8f98b95148547967a598871076625c55f8ab114e646d482b9003117e230c3ff83db07ca2c9c5ac81131c6200c412591e52251625e20586f50f0a230cc4d9057312d619e4e581a70efe1654c4a893b30ce62845448cfd3119628639d98870dea1654c4a88bf183a230c3ff988d15326284c368a8ab143230c1ed8c1d0e761654c4a84c10bae47cc7528a3d313f4a74c4ec37f31070df4081988ab0cf1cec7a598870b2a6254c338abf14e646d482b88bf183a230c3ff83db07ca2c9c5ac81131c6200c47dc91290496042cc41586788161cec37a8595312a1e1441d989d20ae625cc33589d8e761654c4a883b3137102cc4386f50f0a30744619861312f6214c2e8a50b0c346d4c34493b9396069c3bf8c7912762874c30833718c6295ac30d86114b561960b893410daa149ca2958618e76621c37a987f0faa130441d98610046009c4e781bd04da410c104846f30ca62643408683246a24d42d3891f002e01942e086c71102013c05f5865939e1bd444f878530ba4b5cc329897148d6186c3f9860b133318c547589787c2306c53c58958fae0174c2f493b92762872c3cc7cb26ad24ee49d8c79139661e43bf58938afe1b52c3cc83b14d6415c8da873b310e1304c3c8ab531231a043418b27126a2d644e186630afe229c08f86d4b0f3415cc30c73b09822984c4386f50cfa1a04341986130f224e2c47c6810d062c9c5ac985b8cc60e8c453493b93961dfc63c86f5034e33e4c2d82f9127629aac43c1eb103e4cf2c42c3db2da64a741be8dd506fe092c0ef88330645618e55f84772cda612e298870e92771654c2f8a5b236a1cec9a790570d8619c4312988711822fcc3ff9863310a47d4c46893b066e295a49dc671311a24ecc258a8ab11b165447f988d0fb2435ac46c031030e5f42c45c24b0061612ec258a569277415c39d86f509824c5420d841916b2320c1c789b125e63c7c440893b0092000c257873503f61c4445085c0b1072d3c007585f8fae61f2992c3a3264a229a8dac7c9236a514ac2dc73b0dea1e1441d988314a22afcb0c833130b661748bc8e3b0e26207454c852f08de612cc2f8691159d620e39d98830c4a1b0c82b988717e61bd4963934f0982618c8f98a4330963b64c4551f38dea4b1c82b81bf26261c4c5ac8c83125a11bc4d892f31e3e47cc489588bb096622652b900f1471621e37a92c7269e22f40a487310aa26216c318c28b1071cec9a785950dea19c42608a412d4e0cc48bc8e65236e1c4c3d58a7330a21ffc45e900f151223fc86b91c4b1031f548e2824b077a2d3c968800f1baa54cc8bf838302aa0102c3fc8f3265561f6285853ea5db0afc976587b8a5e228a989c3a7262561e64d992f2af6f1984bdb58778052)) (q (ReplayFast.packedGroup 6 0x271400a91ea86eb19c40d387751396353c3d5885d10be38c41ba973515e62adcc03975c86eb353c3eb8e310fb2217c42e87ab301219c44e581a70eea07e439d83752e6b190431e92e5825635fe85085d286eb044c338849b300e0dd4c6388a323065e0a1bac3751afe2294451839730465cd49728ab4ae6b1a0434186612e69601e37781290c81353ec048d4f296e19c4320863d0a1600c407e810122eb57ec007501185da06e44f488811e3e14c44f287ce86eb2afc55686f519a6631c138847515061e1441d8625300e2ba4340868306ea3bdc8938f3686eb21fc2d39175032e066499e88bd103e0dd41b6892f02324042c03cabf155a1bd466982710f0a20ec31286c330be634c018853102263cdabded10d190557eea9995faa0eb449c4984d7f94e229ccbc18d7f20ea229aa5bc00d296d5c760e59548a0eb1f245388a7314f211d483a85c70246515aafdc041104e5c32993c8ff17954846b8e800e9a9f0174c0487850ce2272c0d387751076097c16e97bd15e629ec9088ae12a9a1a0485e95fb1a9e292468e91830cc249aa6a7ca7b005e097ca72801f264e19849a595591a9d4c9e0ea8ce92ca2636cbbb833f264d57ee4e58a7b15e6552cafd8d1d1491484653d825f0f0a20ec9088ab7300e292468e918326261994935580794f64b9cc6c980715216386289846319ba3ababdec9cb0ce26024bde921100ba069c3ba873b0c826384c71805b0ba5638e32092e705ba00ac017810d001e59f40aa814b03920924c6d885507a2111c10a81aeb1c318f416e802f26960754bf987ff0f3e174ca728289062e007c9f98226b18329e468e8a46b16f630451d58b58ffe301a908c02f0c824b9c90895ed28655ef633898b714d6069c97397bd001e190408394612e7a58eabdec2dd31b60e1cb5d88a6abf74b9c0d382dd005e272c3ba81d5316a190431e81070a225184b1d8597048a5ef4afd58b5b16a5e0c0078fb931b61ffc1e08da6b16b33a4c6e5807b16a34dcc03800eb16f62dc0d358dfa7ca1bbac6ec00f31b707241248288b1b307540178b9531a25ddcb1d58b78ce24b9c39d98b5001e0924c5b58b58c825dec083804128c25cf24f4caad157e294437a847519a616fc0dc85a70b4a244c78f8e0d13d2247c2e387cf00e262d2c6bc015099d63561a581890891634e5568abf15061bd423a8cd319be16fc43f9175032e066499e88bd0aaa207c1ba81431851634647f81811795633e5388bd7150d633602d8322b01319c4c0498cb8fb24712c64caf3318f2ab49728abeb18b04c437758098ce26022c61c50b2541630670f9734b17f0f6c1c258bd8a2654cc8bf97bab17700b4a8e58b9a81e142c3d3540fa81e00c2c5bcfb92e961ffc9f958b5802a14ac267585f8b26617ac59c3b705ba092c0ea8288b163450c45958afa5e22a5ac56c6cd16b21514c55c9c50da162a64d984aea99f3b24a67800e97ab042c5b88bd5070a1abc1288040b14f4a846ea850b28e1629602081812fa16266807988587c661a2664c02916b227246645835903a12b43984cc9964e15fc664581b86c211e20d3c1a714d157961f995bb87ea0102368cb270afe05a436841a7834e31e278dc2492bc924ee2899814834f272c3bf81a712763ce478d87d52656017445b90fb0ba623cc0998031077a5a0278dc9cb0efe069c49d8f3910763c6cadd885d10be38c4c4289cb0efe56d484487ab0e761bd4c48983519f2606ac48ca3b22f2287ac1ac103306956d6c23808d2b6962163028910b0a304bc2e75081a1020c4aaddc73b139620ec3bf81a712763ce478d805d2b76606cc288a35145662448448a1f11860f6cc4258918982366c8da934f183a61dc12f9847006161464e5883b0efe24ec78d95bb30a1621679c9873a8e26272c28c4c10e76621c5358a6120ae46d460e8d9b30ed606e2609851146a28ac510981b13f62c8476c88bf1436207440f900f236a0f94c3c8e1f168961462da84c130a2422476c88bf103a207cc398a8f147a2a6470f91b7221a61dac39c8c307b61bd43c283e5164e24d44a189b9138661cc5748a8314a258648bc90431ede14bc178989d0f9e0e1c01182bf2442278403b5873a36a415c5ac98730746291c45381bf024a0c4ac28c4c11642307446183db310a627c8da905730a22a3caac8a6eb0a33d2c53c8a01303733ac45f86630cc2207440f987930ed56ee02e89cb30ea1dfa78dc9cb0efe069c49d8f1b1e731f5c2858591091614fa78dc1a7127619c478d87d90c8220cc37a8cf90ba53c6e02e89cb0efe069c49d86711e363ce4515867d1efe289a83ad1b530f24d3cc474f3980ba1bd44e5877f034e24ec3388f1b09821cec31298873036102c83a8f39117a42943988a6b20ae46d42a88149007224e44cf89b307d61764aac888118520bd48a24f399182614484495bb147629e482b8e1f0d063ce2c28c8c10ffe626283ad47120ea1ffcc2888c0b0371cecc4389cb0efe069c49d86711e36130441d981b15322a3c82b91b53121606e02e89cb0efe069c49d86711e36606cc5283e114a9629619b88c10ffe626484495bb201e28eac4cc671269719049738bab0ba659f49a5585187b66272c0dc73b310e1bd44e5877f034e24ec3388f1b0b6a1304c0d83db117a627494e8a6b20ae46d4c28988f208606fc523581b834e23043ff90758ce2) (ReplayFast.packedGroup 6 0x1ffc60e86f5113e20ec9039059128626e48c3857514b1461e5518a472a3e11d48c3520794e2010463d8cd305ae09c4afa8a7914e629bc6869267240d5cf602886710faa4b9c320863d0a16144499588552cfa57ec020800f02025cf401851879102461c38957fb81da33babe9c389065a105ab9ac7d500ba190431e88b725ce22bc2e9850b10aa20ccb3e83bd2bd9556653a82ed1485547e53c82ed148d535e54f867d1545533e0a580408aeb1bd46698c7b04e23dcc37a847519a631ec2df85c70f9e169c7ed80250aea4d040dc84cf017a01d2a06c7d5317a47141de82dd2e6950062d68880a7ef129c65d8a64a27304849b0507599862b221baccc3154d014602883752f9140463e5871104de22927cdc6f5183a230c65698e69b0f18842e549e99d92533c0078e310a2644e2028ca691396298c0288d8713d21e141ba81a70eea3e6c808873b0dea33e4bf98a6b183a230c8da907531ce28ec53a910d1b3a0514c5b50119f3601441ba89e9034e3a9446183db117e1ffc3c286f519f240445358c1d118646d483a98e714a941d653c9861148d4046a7585d3011a5c2c718850b26962e5475b8c2a9f3701441ba89e9034e29acc4a88bf0ffe1e1437a8c1d19f22f5451c986114a93e467c88a3a97ab172c2e9808d1c6200c49a582dd2c0901460288f9b13d20dd40d3873b0dea33e480888bf11861ffc1ed8ec9001e042c5b88bd522520dfc35d963520ea056c9fb83d8a0eb1dd417090750b9618841a59471087e03542e950758fae142c322853f0f4a0de44339706a023144c89c98e09f3727a40d387751396636c80897fb2fe501466c389e906ea272c0d398951f361dd480898950e76500452886c3107622fc4618c1d0ffe207c1ed85cb0bea182483a8acf142e2a642538d9d06660f942ee983700a224e484280b92452244aa00c8bf11861ffc8da8a39221a0f6cc4a86c30b6a1894c4e8387114a229c3d5903d02265034018501180ba428489c8e309f3762cc7cd4d8786ea069c3ba8aad1b0e404451f8a710f0a3074c3050118eea29c48858c1d11860f6cbe1989b154642f4aac866120a5361e0d38775155a27a41ba883b1b0e28fc8088aa3236a443470f8aa3183a22fc40f9876a0231dd451f8aad0dea62548da8cf9221a1b0c51f8aad0b6a07e441d8625183a22fc46187ff103e0f6c2e58609140a0ccc8088a8720eb0b8447f9471088a1b8c0c397dca0230e7ca6b4d878eea62cc7cd87d70a16625402e97f31b0e172a7cdd89f281e00c41bd9847280201724f4c78506ea272c0d387750e7618944f48af115562c1455e8c1d1f36293c23a86f5173a4b1c88693130372320c49689b71e3e13fc44082f11226128422d4f9b960a2af47cd8abd0dea2a0439d8c1d258e442c4618f4b07b6556454b989b15cd3e6e582873b0eea2aac37a8c1d08ea2e74963870f04e21eac45f88c30ffe207c1ed9869299e5f4c54b49e986ea272c0d3877503f220ec39d8f9b13d2298c3c286f520ea2ab455f98c7150629446698271202141d63c29075183a547c5398a4130c30bb41ca91b51a3a442c46190591e6a25dc092811b062206e411e551f8dea307423a8cd3236a31ec46187cb31d2625c51d507594e22a7451f91b522164c4cc3349e98eea27a45528ab7117e230c3ff83db1d9233b45638bd5001e144c4f387a904a2547c8e249e98f0a1dd40fc883b0e761bd4c308aad157e631c528847519a607040dc89e90a621f3c4f289eb1e3e41d2c30c6f50eea20ec39d98e5269e3074c368a5b118630748da86f508ea334c63d827130c263a4c358a46b0db61b454e58e58eea1cecc4a934f183a22fc46198e50ffe63b452d54d798e60f9481e80390242535ac76c3db236a1bd423a8cd318f609c43d5986131d228f4170947111fe56fc1be84450b1a09449f258e9a62606e46418f1f11020c042e158e5953a28fc1ed910d30c261cc5434f9b8f0a0dd44e581a70eea20ecc728f9b15e62ab455f98c715061bd460e8cd304e2230c1ed96d320b2626c4dc8ae91a1a1f3a7cdd8e506ea272c0d38f9b05f21dd45528ab714f6230c7a583db2dae626c5708d0d30d5626ec4a98ea9f37639417c83750e7663a460e8f9b236a4d3c461989b156a29ccc73d10b2ab1626e46191b50dea31ec3e5986130d6626a7cdd8e931ca0dd40d3989531ce00c40898c1d117e230c40f83db31d663b47cd8a72b1db1bd48da8c7b0f963cd4c7658e784be307445f88c3103e0f6cc7398ed1e962a248da9896b1db29ccc308a6eb1cf0b74c7358e98dea639417c8375034e1dd439d8a7131d262547a588c3150e0f6cc75c2e1067e23fc5ca8440b12b164cc4a58e9953a608c5518bd7258e61aac73c33f078223fc22058e5834e62cc1ba88bf11861ffc1ed98bb313d61b6c11986d1545638e8c18a80b1bb11d4749437586ea29a2c6dd8b32389636642f98071c612d2e23a8b4a9933171c2df8073193162ce3ec98b2ae6b092c96898dc86eb272c0d3877503f21cec312837513525cd4ab28aa531a62bb2b9ac375139626a40d3877503f21cec312973515f62ab4b0098d3996232ec5d6829b0aa243cc25081491272262c5db8c8d033e07bab9ac3752e69617e0bf95ecb0130edcb9b575d872e2292b9aca650ce2204cbfa51eb829230a26a7c7b50f9222845538ab908ea199c6108b591242))) (q (q (ReplayFast.packedGroup 6 0x5ac400d8c7928621eb45498c011a6e163ca378a7ca72b014463c96f9272964769bc8a8ab237291c52593070c064de452156f99faa1eac4e580510ef21cec3bd81f9098239144d49431171539167228a689fab22dc63c4e4598f23f5472296f916ca5e82b7cc0512df2646648388af18f15be672296f9139601443bc8e451faa31e402e8f9928de5e8640492729c8b3f542688c79139601443bc873b149a1bd467c97a1120e22bc59c8b650266174c72257a18c265d9c4568b3916ca061453f86ed0ce24332bb3ca951f3251bc6088a7e9fab31e40288fd52729391654a8a4d1c8a0e2453f4fd589a231e40288fd5116e5be63d59431939601443bc86130ef6006c983c8090e7621142b68c018e761bd44048cf918013f5644f873b152a293437a8ec7116e1eac388945303824c1c53f83e107120bb4866836f0ce23f52983c1850056044c36186250206471409a869900c202245658abb08ee640c6654e45952a293455d8a7f0dea0cb41f082ed1eda22040dc8fdb260e5f4a608c3e107120bb472244d194d231e44e580510ef61cec26883c5067e30444d49430982331e426889cb00a21dec19f8c11067e072c62783c5116e1f8459c87e31c7a55ee040970b2a4f144c0074e3d820638f4a0744d198f2272c028877909821dec0fc873b09a2549c483928113525ac45c588b307765be45f597672f425b42a93cc79139601443bc95270c0a173cc3a808d2af626a467c552798f2272c028877909821dec0fc873b2a4e26a4b588b8b32320eec46096e92d9a19c496f90dcb2335ac44d488b70f56368c38881b124e65524004810b2245549e4e5873b00a21dec3bc8c792af600b487d87ab2a4e491cb76867125ce00b487d83cd063a0c8c10a80810256003c31f879d035d549e016802b2a4e503c8e282ab2c95644e2818507097d50c645b87ab286155ee59c805d116e4a048a188ad1f33163cc3e4dd3916e57fc0438b3889a331e44e580510ef21dec2688c7900a2241c94096b11ba6367a5c5d6b1152a2bdc7cc88be89a31cecbd886990c8213441e98b8b2af626a2268d7c130ea1344889d0ff22252e2e34c86412f6213040fc83d31716644cabdc6990c825ec449d850b228643ec3f18b3910660404abd832297172a545c58af7322f3e646614b8b8a16450c87d87ab0fc61c444198b8ab22b07540185913ad6213cc86e8a64b223279c8e2525f914a0bf492f4c7998f229b2c87c57d10896436452931511020e84496819b321725940e1589b914a228c13786672346626c641590986021c4ac83d737006164168828ae4b1ff15b44254c79b1fe31e226dc6eb09b661d2a68c1f129a163fec7f8a6ab20700a4335c9d70cd5640646088810536068448a58ff80a25cc2c7ec253035d63ee33088a2b1f32fac57758f7825e04c418f58f59402280c96e8a12b1e728045018bd7142d63c62c786e8b1df2b2c8828ace96972e740e08b4ab1db35b445758e99d92003ac72c04b00ed413643a904d0f4963862d380749bef38a46fb58db99d605c433086630da62d644e2857f0a926172c6bc8f5117211240c18bfab1a70f04b9b58d18c1a4ad2c63cca51905631637a888105e60bd49638667190626dcc4d890d1d2648ea652cf1f194a2432c5dc81727a562e63eb98c2a86350c418e58b783be06acc5c589b88de16dc44082f505e62432c4bc8b310ba22dac40c2f112254bce60d885d25051b4637a8c8316b248d44d7890d138a1b4433f92f280a30144536587780020bcc0cc986d86da0dcc1ef80f8b0d7205c0cc93d2b0d3092c1c15867abf60104007825125a16186457973d90be63145fd5735820619142b096efabca0dfaafac2ab06fd55de2459874a713140c9c4853ea9f70b6441393dca81b1904b6a909ca713213c2b55333904e1e8a903c2e1312a626c99398d11806061c2ba8030a30f22cc99588af17f635b409694faa1cb1654be886e90296184c0c550b1825a19027cfd47107e611127b6cf9f1101326e00480908aeb0cfc0ea822680a3014453441a792ea4492028c9cb0aea01440d390e50ce255dc33896ef0ce2227c3ba883b0e76326c631928310ba017460d88b70ba60e1ca3780610a3a0dd46618a9314960cb498f922924420bc446188bf183a0f941f19389164e42c4a294c9b935220ec3388375113e330c55c953519a631ec34c87ab04e22b8c60d8d0d1eda292a5a5c2ed03722d2c64d8880a1cb15d439d89cb034e26a40fc90e5230e189440998d31985461e2ba8a64a1cb069c3ba8575154e43940288c632f862eb2872c051034e2dc4320863d1b3e042442e885510d222dc1de946f06f20ddcc058503001e32cc0204f6d8f9e2d2c4f5865f12613d668928c8c9c472484c6b457580a25cf42ba8e2315023d2c8724575ae7a01440d389cb281a15d47ac8e238faa0174999802d005e61f442b951c8aeb1f5402e8575116e22bc2e9886710aa04ccc3e80a3006115d63ba97350e7661fc45f87ff1c461f542ba8a731e963db454445758faa43ec3c291f7117e207c3ff8c1d11861bd444f883b240e165c09b8b27128626e48c385752f860b84afa5735917e230c3ff83db2a4e523cc5d540dae7a01440d389cb281a62047acca7b1e963d62a06c73b0eea5cd4c3f88bf0ffe503497387d50f0a190431e850b0a2243ecb3e8a5b240f165c46188bf103e) (ReplayFast.packedGroup 6 0x5f761fd97718d6623729cacb9917e201743bf98a32fba4e5401594b703be5dc400757dd97e201743bf98a3172a2e6447488232fba21ac2c5985700622e5441187a32e7e09dcc0c8091172d615e1a08449088205f49f7539587ee620c2858d1a97e308945cc930710464e54c2b802d005652dcc628775319a003c0408edb001e190402f86710d5a0264c468ce517e2178ac46d88d159d63165cc8823272a615c01594b7005a6314c66800f01025d92c62d85700562e644119395296e00b41129307318a6336afd86b32cfa1902c62c0871db6003c32086710d5a017c04c8a6b311a339452d588dad922a2c5eb8a74b0af2e64c2b984dab06208c7dc81d52a661e8c3d0973f04f26132c2bcb99104601743bf98a300623ee4a9987a30f425cfc13c8277309b144c0079819b19a5d9e02086b30c81457e46d915eaa4f1684aa598c52f054e565cc8823272a00b40158103313e503c5b383ff0f42094cb1a9526a72b2e6441195830496546a983c8e1250148eec678aaca40f029c00751bf86b60c92112cb9910461a74473989511ba6364a9995c50f4646fc1fb8b95311a49343bf831d044a481a8dfc8e710461a748bbc8dd285a57143d1851322bf1904b3e837b0801444e0449366a12b203499e828f108d3e663e08f9919053fce91d890c9f3348a41878f1f0e1a170a722cefb19c9329e406883d212a2c9a4b5c96b134531e60358b4698031f0464c4b9980a229b25c5c8b3115e0eec8a1853d0a6e274eb8585d293970e441348d6880a3272c0288a62932f26fc4c2492790fe3732028c05114d10a5637a829489c72d9445944d18a165c2a14acb9b168e1c3a036d5f11599014639d89cb00a21dec3bc84c109a230045cc87ab03f2189427196b1237e274c63c82950b6a265c5c58ca7004a2844a298c09066605b4036844d018a11e400c892713590a56b5886f503f2265c5c58845052a197c3628cc3157131e639d96b1237e1bd426093951c8a53fc26f81150b9d274e39d805113961de463c84d118021dec2608b9909c65ac48df87ab03f21b0c4e98b8b9f3200945cd8847108a30246d581b9051e15142be89c312d725ac0f749d38dea13045c5939511ee18142e79875182e5f62335c11529fd138e39d89cb00a21dec3bc84c118f213445cc87ab03f22ce408984e30cd6265e4048f991736514c42390931b5606e40e0828f12f919ae335805113961de43bd81f918f213446008b990f562ce408984e30dea1cec38881b919f2514c4cb85d31efe04540999579159619048af864506c260d435f879d22ee29fc78695c70b5a274a4cbc7ab14261c440e083331672044c44f8abb222611dc5a3835d16ca24c480388b3132e241c20583aa8cd701444e587790ef607e463c84d117321eac59c811309c6130439d86c30cd63e664048b9b28a6211460481c10a4e3e62335c6c30dea227c39d862519f22e6ca29987503822aec23b8b47005219ac7ee44e38dea1cec5268ff709c6291c38888471f4e36ac134935527bd138e260873b0d863fcc520860530ea138c9834ff38dea1c44a298847108a302423b82691f33151486f4295ad6207e47cc9395052a296a7ccd6b1149a291c5258a411c1a325c86e884718123a7c5d68be5234a430c4c590f2973330042688c79139601443bd81f90ef21cec02e8b9913525ac42608f99237e39147f985d3022a33ec3204ff3ad62329c6d596b114222b8c55c8333052a01c491496b117d65ad45f286c50d060a6cba88ff29c8b5ac426093951efe39127ccd6b1098261d48df88b7070e3e6491ec8f7115d3e669ca8c091b563e6419991f1200e5d9c610846f17d648f4b5a5395ad622e2c55d840b303146fe5268ca714950a566048dab272a28443d68c91171a330c5d68fdd26aa11bc14a91beb033284c57b8333309a22fabb3ca89322e2ae29cac33300e231f49148fdb17d626c42ec4f999406645c5084b9980ba272c0288779272a1cec4e580510ef21dec0fc8c7909a2300402e8f992b422e649cac50b272a61f25ccd5f30dea61d445b838728de63d4bb388091b562e64c0c8a6f14ea567c9229835320160661769818aecf5d9c5264f9998f201447cc95a12f0b142c68b5113949a284c5728abb14fe0ccc03882ed11023db418685a50b4e06e40e0839312262d1c496865b0b8d3e664e580510ef231e460095f300ba24ec7cc86990bfa5e1432098570dd613548895919947631f4500581998e26062b7cc24b25a13f5615481ad03ed37065f58afe994f437466d84f3194d30067ea9919139601443bd877918020d2c00d873b1b56079c6e087ad14c93f56c8c89cb00a21dec3bc8c7918020d2c00d873b1faa139426f8dab03ce37043d588b730fa2f0a6e0c8091b822e6a7eac9cb00a21de463c8c012df264644e580510ef61de400d8fd50f564c1ac8dd5791d3d64660288a66adf32f0c782850b00ba14fc9cac5832c553916abc88be980329a40288c01120e4e541c3873b13961dec0fc87790982134472289a917165ac400d8c7932321eac1438da3079e00c45be853d25825be45cd925903720704c8d8a8f15264c1c301991cb237130439d832d260e5444422860323de3024c8b8ac90a8a2b8c55c924500d164660288c0132315be652587ad323550c630685ca9803272c02887790c264e5439d877b03f2130472289a91716)) (q (ReplayFast.packedGroup 6 0x2e6444385b5014626a43128f692fe6017467c87ab2ee32a449788a7aaecf2e648af80a31352298c31e84f30c8233e42e995ed02aa23743ff8b8914c95d565488a7b15c22bb450792f10f7a636aa54d4a922ea1ed474992cf192a2e2497887970a5a09bc1cc8a8f140608dc40a8cc8a2eb2a4c5718a2f22ea2842a54ca6f14f2287c5009175a0ae636a7b4d6b713521cec8ba84c10eea3b64a548a2d152229ec5708ac714923da41c48c871c3e1984176830d0366320c4409031195152a668294a917aa594c3da870d1ad2292aa54ca3b309e29f28bad6b717e2228429894a922ea2a4453d8ae1158e2924576832d1f6e387c86387bd16b2205440b8b26a2eb1ed43e58a4b152629f45718ac918ea321c85c908522e9457e0518b9911c2239c8af96c7ad8e29aab89cabf0b422ec45798c97155a6324b7f84a7186611d43dc867f0e6a0a748938b44ad8f5adcbc1954b2d561ed49788a8927b22a3a8afd15f1732238442e805d11ce028c39d85d30b96022c44386210eea5a661ad8a6b14ca4cec531566f910e2e628afcb9911c2217402e88e7014626a439d81e122be2bcc54c8a8314a22ba457d8abf1daa325c5a58a350eea2ab28afd6b72f06552c5ea87b514962b8c7fd8ab883c3078446aca9915062944430c389065a4d6a0f0cebd17e1028e5cc88230146078442e88610faa38c48af88d4ac4f1a74a16c1870ddd457e5cc97dd0f56457c358804107f250b4a48c3872acd50b62208445305204a410a86450f3a0ad28dfcb99110e492c2e985cf09be18843bf818322ef0d2c223515fafba23741fc904d966e010246ac1e11c6223540818b9910461f648e28b370c8a1acc67f85130082346e1fe98e891ab078442e8b9911aa1a74c6c48d591aa07843ea80a3237d23560f08e3102262e6444387d50f56028c39d88d50ce2346c3ba904d17aa29aa826ca7b0dea624268dcbf115e62a645418aad14a25bfc56786f50e22514c19682ed28aa16ac2d681b908e62d225f8d66f17ab594c45248d58c8203f4112d62710cd07860f082251732208c0f088e92fba2f5402e8e25166e219c34e88d500824f5427285ca97bb0e547d148d5973223a4411877f1c660b8443a486797ba19020f0cbd503c2461c68d8b9901462f540f088670d661a743588e251046017446a95fb07a210f40078bf1285a560a46ac77f0b2e21d4434c2d70081219e5cc915f03c32f5402e80a31732208c47088671a360f440f0877f209a1ac435988d52bf610f4c3e8041001e21a401880830ba521a64349177048a5b1a8bac1b90b5a2432826cd1b10ce2f5402e8b9910464b9c320987d209907865cc88e10146346c1e888e717aa01743ba91750d621accafd81e1087a010479c800f22ee00c4a16c1010106173409a860d032145de1229490a2eb2f5479c8d1b00ba2e6441192e70c824136b3e8bddabda174a5eacb9910462f543ba904d11d20b8443a8e2517ba38ce71986b10b2d38ce41188dd285a54cc7194bdd904623a434e8bdd27e22372826cb99104645d45ea877522ee457c35886b300820b5c43a904d0b2e09140169582a2bf208c46e942d0f465714285915ea2ef2e6441191750d3a62548bb515f8a26457a8bacb99119a45d2adacced157d10f6289843ca2eb208ca9987a10a16144c320967d2cd245d2abdc8cf1731346e5cc88232d321e8c128944923892f560518b990efe2f541128c631a3623a4ac194b710465f74afd88870f4650ac12a8edb11ba4f5416c800f0ce21a742b6924b00be0264bb996bb266f1b34c604d1b904623a4bee90d70b165d52112cb9910460fdc11287a12b06142c1d9989c97ab2e6465e80a317aa346c3bf805d1732628c01891bf0d3a239c2ca9806a37f29acb5d97129a37028c5ea8b992b06040ca99917f2ecd2f565cc8bd50056208ca1d8279197d2f565cc8bd517e3208c0178d1b2a661e8cb9f851322be5dc40204bd5973208941e888231f7207840179491048a208c466953325ce1904b3e8040844b5a645cc40a3973208940518e31110e0234c2395b50b9e42843bf86450c7a04b434e93950c41028e112805d0146611c3ba805d17322f54017958297ab208c01898b317aa5fcc356934a814701741128b9910461dfc79c98751642265401580a311d25f745ca82df21ae06342c593ef08892656ada803081472e64112882301461e8c13b9466844b2e645f8885d10c238c43ec87d7044a0f0c4ca833f179604bc18f499590465f748df9337132a1ea42888041260f0fe4c0f51bf972e04ac92588db0c8108965cc930710462fc444387d70fb238c442f88610f5608943ba91bf319222941c3957b001a12ec72381cb06464a64b85812b042a1e74bf1557baaf6086ac13caad3046633a9cac0872bfd46fec4f88db2389089639d8b99260e08945f888870fae1f64718885f0f561dfc9ca91bf001a126453588a5070e609c00e861d30ad609e04383230362609abf1c6410d66236cbf1582794d660ac5cd954aa37f221c0ef9827003a1874c4185132e16191409691beb1071264c2bc4e9166e12fac13c087304e144c322984d825a0c8ac13c087001e040402f86410132029c338988d14d6177c672959f30334bc454453958fae1f6471883b9281e265494c982706452fc61128b9910462fc447497dd2bf64e543ba82e110ea61340168b370b2d) (q (ReplayFast.packedGroup 6 0x2ab4567837b1a1d33e605f8b991a9e0ae44749187014626a467c8a6b17320fdc4748c95070e3434737d7f50ffe23726a7cb99017e23a48c38a6b173202fc47480a3135233e415c8c950da20e1c686c6b10d6601045cc88e907f20b648df8441088a3adc06985d29697153c53546d1afea0dee3ff97dd10cd02fe5318b9906f639bc05f90e50efd02fe15c8b9906f61b0c5a586d125e602fc17c888706ba028c4d4873b0c4a07e43ba966d1a1a2afc98e8aac9a1b32543da92cf1d263416296826f024e468c81e85b732190dee15c80bf17322d2ca348a632e2629aa167cab1158a4f6456742b98146299205fc6d11cde2d2c5cc80bf0d3a190493e97c10c7a0424081877f03161bbc42f88570a66237494e803106f6075416740bf817e2e6473791870da2221c05189a905721dd4531873b19f22c841ad933b14d50ae65318cf92fe502fe5cc8e6f230e1b4444380a3135220ec39d8aed15262b8c5648afb19f25fcc2608775164228bc8ba94891422415c33f867b02e20ae433086630ba62d640308b27017e07ac2ed8734857305c482b98650daa15fc4e189c5126a2d6415c911c8da32e644438b4b014626a441d873b1a0a3434338869d1a9e13043ba8f6f28d21b427b7ced913522bb45258a9315c62ae45178ac92b6a06fc93385a1113e3dbc8218e3b17623bdc178846f2456511c2de98aa9a9f1cec5cc8d051a1a1a7433888871696028ca3495449a1b2e647378d0d21ca2d2c68687751f3a13046828b99110e028c4d4883b0e76353c368d6990da22bca7ced46917311b4676c96992fda2a6455f8ae914a22b3c51a986308de16848a9950924562ec403585bd00e61b426a7d4692b6934366828b99110e2d2c05189a910761cec312877f03f234343618d4f28d2298c7ce8aad150e2e1c51f4f9dacda3e7455f931db1922b3cc3184750b421ee489399029f3b32b47498c95259e11d40938df784de40f26a7c9a915da292c55c8aa71592334c23a85a1094e0704b61912718f611c46a799029a1b2e645a594690e7634145cc8887014626a453295012d925b1c6828b4b014626a49e98d0c9a0b2e64bb9869d17325dcc338873b263a1dd42608e6f110e461c2da80a30c4a34147ce8af29a0b1cec0518b991cde461c98e8775110e16d426097730ce237dc4d4883b0c4a34145488ae114922cbc3d587bd00ba636ca188a0e9a0b34146b1531d973239bc8c38b4b06ba028c4d4873b2df61a7431e84f314ca5a8c579931d14a15bee5cc8e6f110e461c5a580a313521cecbb98a6514d619c4bcf8aa515222b845638a49210a129c63a839f065a2cbc39a85ad0f7a47c4b7d579f8d661ac4312804107fa153abb9ce6f230e028c5328a6b2d472d2c05189a914c64f4e39d8d631d2614b49e94e6f97322334737454f9ac63a4c64a87b5259e14b41c3812704de0df46418233136e1e4c2a78796ad335a8c686d54b1a1956d657d8a4b152642646395545aa6a5404c1196c92b3256d4aa287b508ea54bc5204f9d9bee3e745358d059352341464a852d024e3254967826f1a0a613c4968a43134e606a6fbced913522bb457d8a4b152628bc5648d0520ae2cbc0df83610f9237daad2c00b0a2d39be5cc80a31cde5694b4c8a6514c62e644708a6b1732239cb89d6bb1ac54f4e6b18c950e764b3c13781270f6a0d74bfa863d09e61e5c0cc829927a55a663ba885d00ba238439d8b212d315696737877517322d2c47080a30e765692b51c7b5259e54bcb5393d9148d5696532835d14c63e74535863d09e626a46828c950f6a4b3cbfa852d024e1e5c137986a9cdf2e64470885d00ba239c05189a90e7639bcb5188872b4a298cb3696c92d765b1eb898ae8ad472e6444397f2a1335aac57d4e6f9732238439d8b4b11ce0d7405189a90c7a13cc443909914c639bc98e8a3f14a228f45238a43195a32543da8663094e0e843cb8c83034e1cd298ece6f14d6454c7498c950f6a2e24967852d074e1e5c40b81b927a542663bf81f911ce23844d4883b11761cec5768afb14962a4c5718aa7073e0cb4656910d263a2b2433193cf094e320c5ac873513de260414e936110424264a1a566d9ac62afc55684752cd956965768ab9154e11d444397b8aa0326a4686979f1ac62afc55698c914a21ee4a80531d91c2457ebcf8f9d9a1a39be6b18a6a9a1b5a8c5794b4b9732457c7378b4b0d3a367a5a5cb9922be39bc8c380a313521cec5a587752d8e1ab46868cbd1aea29746638ab72d4e3e725a5cb9922be39bc8c3873b014626a444396c70ce25694686931d2b322d2c6ba9767998e296a98eca9d153e57c451f4d0d997a4c74c4b4b4b95622b145218d0d16955d564158040ad8f457c6cf8e6ead6f30cc56354a995624f3c54e514b807a00fc414840111b943e6c0085169cdf457c5cc8e6f21f2439634e97d10c8204a487250f994d62e64737869d0c822e6405189a922be39bc34e90f9110e1ceca54914b11ba215c41588292ac21bbc30f817f0081452e0aa95ed14ca298c967914b192952a66ba88812b3e3af45ea50f9973239bc34e915f0c8249f431e90a10ba657b40aa814b23f22372737c0a32d8e39bc5354f6985da0cb41c48fb7110247c487c4e6faee61dd426097670ce22e6444385b5014626a441d873b0c4a5adc7b498d12eaa1cec67c94a91cde174abb9d7670ce2) (ReplayFast.packedGroup 6 0xec11253f3ac0e4fcc11256098f7e299a9f9c7ff01461dec39d8a6325ce190431e810701fa142c3cf800f00624fccba556079732085446e94110449578e01e8224842b085453553378f7e4bc291bd2370d2908565cc933711d61b0c10a80a30ef607e4a95c6251a090f565b1827907a9341653186f51a0a54aaadac14f02b203a2682cd0514ce1efc927945325e2460c296989b15113416a958a7f14de2cc437a8a7f277e493c4528d0528a555eeb28952b9146229c9df87bf071e2a5299bc21501461dec0fc873b0c4a2424205933713525744abd8b0115e62a0c57d8abf10024254a958c970f221e4c42288470a86469411a8997932e0b1aabdc0a3266e0854a93d5d114ca228ca51954b10025fd299bd33714d5540e19f964ea66f028c48482150ef62e6439d8625110e190431e850b16de37a4739c833067e634a5b7c4db16de1bd4577954b114e39cc1c3833f063d2dbe26d8a6714c642dca818d190f7e06c4b649183172e549c52044db94f629fc53c971514e508560518779042a1fcc02e987514d6028c48482150fe601743bc877b173208941fd8e81070e19042e985cb0296183408a833f087e086418e421581461de410a86050c8208940a584da842b2e64051877b16de242499b8214a7fb0b6c21f42159196089497386410402052c08380fd0a16003c018967d04925d2c16d8287042a10fa99bd3f1121138ce1fd804096df2e644658b9901461de4719858911d6395cae889a90e762dbc99b863c96df2c045798afb1002437468884f316dd4cde2798d83914a360c3c8880114fe4bc454a4e339c66028c72b95d1237f29ac721d6bb114538ce0518e570fe601746e2c03d10cd33fe32086052bda173242ed7411ce64efcb288a3b14e629bc9fe8294909f23848c3458790560fe446e40a394d2028c3b38b99109e21646e286710d621acc356869d10ba33fc2c387e70fea040c02083fd06fe0e1c94e94712bc533fe67f804090bb2e6434e86ad10b21d9c3b4983310ba161c3fa85cb0ba602243104dc59732028c4278dc513c6161a6e2c8230fa662f43d182532c8d278e72187f4909f028c5cc88591732213c34e80a30ece1ab435986b10ce21da4c198dc513c6572c71991bf27de010452e93372ffe608a99bc2d9114e228c1c387ab088a11049ea83410b2e00b40c651bfa37e608cbff96c89c67609cbff988c9c4b208c3e98e251c661e8cb86971921ae4f5412a49e394d61a7435686b30d62278cbf993ef0ba6172c31080db01aa0224223844305be0f5a8dfc8a3266e01043d5856d27a9278e34e86ad2fe6278a42ec69d0d5a208c3e9885d0f4537165cc88cd109d278e76c8bd917e235d4450931f14712176bf98e6c909f028c5cc884f10b31f9465e484f81461d9c3b4983317321cec4f1888710ba23743ff884f10ae216441187291b8a29ac46e8829104620ac3ff8887237e530632094cf0ddd46fe0d891bf2982551418a8447299e1902aa2c44508820d046e58640a98335d476b978725e6229c185865d14814bce1c394c1008146fe52e8a59237e343cada4dc5a5e6371439454c1888a582422052f38c82174c37791a7829657b26e2ca5914ba06c4bf98d751dae174c030830f1a1e292a42ecb99110e028c3b388e71b8a217453591a7237f5aeca6051a790ba46fc535485d9732028cc198767110e239cbf980a33066217439481b10ed235d476b85d300c20c3c51c4dc5814660cc5cc885d0e52215447488e7110e1d9c3d187a12c0e09dc0d585132b06003c76d98470102017c04c9827311a603452d49e394d62e6405198332af64c7497988870ece469c4f183fb07f2371431e85930b1a43e24f1c6c330664c74443876711761cec3128a5914ba19040aa84010516299452d8d0f2ffe603440a814713c55306a60950197ae29528d3d2f31732028ca80954507f60fe4320863d2bda60048d381db03a6003c08080412cbf140c01854c185f2297445188a704e629943dd86fd14b6337c8c58ccb198e24b464191a305e60bd44a294c114b15516c19931d0e76221c3b383db304e6234b5d88a3114e597c729838704e6360c2978d0f102e20545878a572ffe4c9433f8b44aa03221cc19931d27a735d452e8a651eae296a98ec8230fa63e72979c0a3306645d28dfc0a31732239c474876930663b648df8b75af062dd4915ca410cba291a8dfcb9911d22f628bac6410ba643960aa95ec9f3b57147b7c7a3249a1ca267fd17f1c62040c5b349e9a89220ac1fe8cff13d139be3da9779114933e628899109697140c31e42cf8faa32f215cce312a6502fe0aa8866814729a45318b99017e028c167869d18c60ae41fb8cf914c90ae65cc80bf059e0ae444380a3135229945a5877511d21a744438cf914d61a7439d92cf192a06c41c397d10852297418e8d75198e5a9a5a5c69d11d2549442b85930b1a5f7446e863d07f243e2167c0bf18c602fc5cc82cf07ee1cec05189a90c4a2d2c5324cf991d239bc53542cf817e318c15c873b1732221c05189a90c4a33e4535873b059e4b3c6b18c9504de549c52d4cf995722b2457d8ae321325ee453e92c70b42228c23790bd22fa1f2c17998c685730ae4531437b87b6237215cc2b9173202fc4748cf90d3a190493e863d21420dec6a7c3f70212343646e86d190525d521bdcb9911d2461c443873b0da2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc452c87730dea298439d8cad217a442c8cb8a1d0dea621cadb84a5168956de398881d1689566610a87650ee22a948d3954d2b31469e4428214884b05c40624375ab6e08543b289a90ee21cec1ba8b092c022214b754375ab6e29b439d82150ee21d948d38a63110a0dd42128a7d15922b8c7cdc67d1f35109610a8771234e56dc442837510261094b3f4375a9ae0dd2212c8130e7608543b287732b6e469c53189a9110a1094844834326755a6655a8ab12d132b04b38d64f197159beb378a5cab2711d4ac951a7ab6e08543b287710e76221444d966f153e2b3c5648ab131ba2b1a44dc6410c0e226c8d385ceacdf26a4536968b2cdb30cc52c4f3f9e7e2b42b35c9a918655986a058a52acb32a9c4098aaeaca3559457a564f9572204c56055b791060852aa2d17511b941fe2c98b9496df20d4bee4b5da5ce2dba4b4c07318f108964b481c2842b29a410a8b9920fe089238dd5ab15ee51e4526425b9496321c5494259945e1bf45128a272be2286a112c2151732028c1128b5d2caa60cc6cf86410c7a56dc12c88cf0e3622b409683cb22861ca417594390a06074c0f9825b056a5cea38dc8b7178e1c6caa256078ba6611c5e395e397be22da12cc63d0c82367cb2a9833119e578c016802b025a03f408082eb116e1c6cb038517007e2cd412c955eac0f0034b6c9800abc72f1c45b872905060f3aadbc0a3044a2d74b3797f6aa8b04ac191552b95c605c45085527a3de3da25aec0a3044a18f42798a6514ce2d74531541d90022b2a9f9ca8927df331c5455353895a3442979ca4924c64d4c5264b5d90024372112c215014608943bd87db30661ca45ae89df0f4e142c915d0650c822346141812d0061089610a8b99044a60cc3ed88d12caa1ca40ec906521620f3a872c8e31b3d08965cc8225042a41fe4658d9e9d3323947834e4f8a5a612a723c6f5149108965cc82151c8e2e6410a82251aea221c52d8a631dca2972723c64125ce2cdc31e850b21f62ce43ce80fd0202003c02081f12b6d0896320822525ce18f407e850b167259f210aca6b01460854533863d09e629944cac7af1a0920d601e803b1069167e53f8a7114ea30d453e421597322654417859f042a395cc19804113ce2dd4394827703a22d3c5b749958b3e0854723899514d5391ec19803b1ede1f7c5ba49959732167c10a80a3132a1e0472b8e470f561c6c8a886412bda04a409697d1064623ac5f84e478f42142c2898e43aeb219026e2c82d1c9d2dd6a10863c932b167c10a983311a24b9cbbd863d0c82142ca1080310202010400781cd28f65d5a2cfc9950146167c53596892946426431e87af0f3d167e2cf80a3132a2dd442e859e96eb20d401d82153066219a4caca6b132a08546e2876f0b3e2e64417882d3066028c46588d90082279c394924d294a2d3c5ba81d316dd2dd676b8b751c8526565cc82153066167c4178dc510ce279c394924d0f4e142c72381db1329391e5e0983b0c81390e5ec92f3114d371610a859f30662e64416882f01461e04b3784bd13e201044f38729039a2dbe00781070c81279e8a8879b01fa18fa468c1d71e251e7e2798d048b3f29ac051879f0b3e5aecb44459f973208543cf859f0ede59bc59b983311a2279cbc1863d0c824b9c2858b6f007657b4bac87ab0e36460c5cb922a96df3dbc8a880fd0081279e45188a70f560e1c3d087a31ede1ca42858513048a093c01d89df2eb200c40078081063e017c1a080b091a31e7c0518215173260cc48488dd1f3a1eac38d88a52a5e0e1c51c864121ca0c8a2cfc59f0f3e028c3c082152cde279cc1988d093cf528cc1196c926f64262468c8a30f561ca40ec84da8b3f0854c198b990146167c3cf89e727e22e6410a983301461e7c4f388d100763dbca0e915091a360cc05187811732167cb3784bd13e2010431e86410a165d648a8879d025204b446849e7921223747ce87ab1c85167e01f851108521ea43d082550fba00342cf96611c8d1e7e10a80a33066279c433876f30661cec09b8b6f14c22f04320863d0ba6183407e8107022a1e7c01885370a0e1ca467fc1d3001d1e7e12f879f03b6198c39487ab19fe299a682c6fd1d3133fe50e907f14c92dbe5e0864109ca135c4fa49e79732279c4438215014660cc2ce84bd0c82219c4d089f581fa45444fa987d2cf9279e10a98331b891e7e45187ab0e52076c26dd6712cd65d02214c51113cd08565358b9901461de410a84db0ef610a442e87ff0f3e07e45b78cff105e629267fc9a92ba260445324b6f8d8654aa42ec5630c7910a65cc80a30ef2085426d879f0d861dec0fc88dd0852189468297dd27dd10a65cc821511ba221c051877909b600f401f8401166e574453289a90f3e3a041c397d10c8218f421495ed09e60c7c3c88d7524c622048c1959e8f3f1904b6f97d1029633fa26dca6b042a028c3bd81f917321cec312888727e6549c42e87ff11b220b44178b6f09b60104aa294a32a964b9c320863d249e4cf4083879f03625962aa2c8a7114634741c39609158e2adc5248ccb2a8a018410c842e96df298c682957b29465e0c32e87bf3031217605193f30e762e6410a9527110e1dec31288dd07b64b9c59b86410c7a0554af6850b00822dbcae287ab0ffa0a1414388a52eb60c8c02196532dc25e0c42e53f38146578cb0393f3106a) (ReplayFast.packedGroup 6 0x513c0f18449050a38122ffca63042a02b447c889d0c2a184400f86e30bfe220c62c966f14b629747728d751f365b62371c2e1045e08c40d481f705620abc43b86e3088d31ae1f08c6a91a302b410a88f9113a18546d288d10c81369647c889d0c2a220c51c8a6d13fe295c6d28c6a815b220c0564d4195d22b84c828aea815b02b4442974d015a0f56b9983d498d70cac80740ad94c2221405648d181220c7c19095c311a102b663597c72d7602b4635c61b1a820c9c1a6834f18d62ba45708a79148e39945154c6b910a31ac77a865d1f75350630d88851a822b8455a8a79148e3c445624d41910a085447d889d0c36190431e8d75207e5b248d386171b964f846a08abea34f4f3c535503f91f622748d3903f0c2e0b846e58c570892111c096815507ae300c1418228a34f29ac9c391a72e763474b3f5387a70e29029f0c65d158231ac1708e59088d4f3e32e8c6b2d320b8428585110b2e21e43cd8876a70f2afc68e8a728c3723ec10a8343110a2274320863d0c364e1c5ca850b0a6e14cc9e7461b8c36024418f8b950a1614dc2c893cf8a0621bc43c82a71071024602d812b01214eee1a18ce9270f0c7c06a95ed02aa110a8d5c87f16ee0c7a056c0ad14a9456653a9159150939865848a992da63982056d1ab015a2c228d5d15914b9469eab18af49e532b045588f2915112fbe5f795b6a16329b452c91ab14b93bd677a8acea07f227430b8fbb98d64224acf99189deb35d46a0cee515e531ae8448a72913337a40704643897e13aa1bac74f1459085610a83750c860da444c85cf0c82172c095805d16725f625bfc4a72775231652487ad149522365248a1b1b5228f2321c215110608541ba8643111a23bc45988af21622f1a446c375042a190c44287650eda1dac39d888d2df659dc404908914ea29c453c84a70cfa4312446c88d0efb22cc63591428c8708541ba8fbb0efa23bc45988af2e7a0a1c4628d8d079e1fdc09681310c861bbc28897d10b3123164598b7f17851df610a88851f760dd410a873b0efa1ddc3b98d75118a298c9c38d40918b2aec57786f5207d1df67dd8375042a1df43b88ef527c6469ca1488c4a1371bd440493e129524f3cb9d973108ea15ec84d97439a6e29d2b9dca43235628fa9c3c83b270e23c478387ab2b4654dcb9d94a8a79f4f3c551573b8dea5cc49cf93cfa79e2b12b98ca712be22a7a9f1c83b14f6292480f8af4a34f469c5298a371fd62bf28d3c83b27c64224bc78feb143d40fe6638aca9deb3eec10a877d0ee23bd453f477d86ea08543be88ed234e618481f51a79f76469aab1caaf1dba2db28d3d677211259fa7ddc375042a1cecba197311f761ddc8d3973b1ca2558ab98c2152e620dd2ba1c8ef116622bcbf89142aac73504ab1573bae624a04a1488ef1a822bd4869d54d17d535068698ad1155e2b0457584a71a81434e40490d314ea4f3c53857319a0e299ab8cc8ef1b3d4f864048a87279e2a2a7ddc21506ea341c3be8a671ca23eec44288c49f7723bc30888b331e2450a728c8f117d1231652a8a611ca229b452e88090cfa2312728ca9b15163f2c6d28e509a0f23b4a3f489b9e6a23021bac21511060dd2449c32f13fd0dd68d3821511361db4c19889306ea4444b404375842a226c3b6889306ea2ebc449821511361db43b5837527c23eec62d8a6d2df6341c80f8a549f7735d4b0f8a551f76595ab0fd7a91475316e47e861518b5341e51d8d0714a53eee1ca901f1f754f86b3b90892df6587c53c97830cfa4f82ad5d18314a53bd6ad58aef1dea2932683c8091a0d5beebc98b02add70abc0fb56c396022024584557195de202457a4d8b807a5d0a44acc7f1431224e44a98331126362a44ac8951b1608543bb96d51127085444985ca912b22546c55537ad62200457e489586ea1df410a953700ba122c3fe8285112a4a62a9bc375042a1df430585caa223181c2e54d8b842a220c10a88851b153dbec7b84429b173dbc10a889b0ed60dd4aba8f6f042a226c3b583751b161dac44688930c7a1ba42ab85330b31362e6c59111293e1ebca9b96c2a93f5b2c5645111959656acabc95709edf085444d8375110a08543b6876b004260cc44a889325ce527c888872903a650bc288850b1ede00c401d800f31ee020408092bb0162017ab61cfb111453dbe41b8f6eaca711d4557559984fa09fc191489b94d6226c5314f9b8a1618f244dc21511060dd4b988a6c87ab2bd45818ac12e2a2baa1bac215110629b453582150eca298c10a8771110a296452a821506ea226c52e873b1f3629821bac21506ea1d945314375842a1dc41ba9599110a1dccb7d83d52ca629d450f8a732b3e29c45378a3b08ea415c19485bf20061994c4c56538ee6594c4fb8d752dd527de5138a8b13ee290a1eac2150ee60dd4acc8771110a5bec39d8a5914ba1bd447c8a5b18661ffc1ea921d943a48744ff43d586921854b6183d5030a1bb2b89c343172a5a9ab7dc2150ee22214c4a873b2db235d452e96eb8dea5d9ab6fc8f90ee21dcc010834f0312185407486f125760564be256d986862e54b618a58ad8f062430a80e92576056422156c38dea296cb53c31d03622e72b51c1a9001d56de5438fb117ad2fbeadb838f07c22fbc8ff8ab0ab6f2a248d58a8aab3308543b89599234e56dcb3fca7514e629c48d58a78ab6f)) (q (ReplayFast.packedGroup 6 0x2bd45f78ae09cc30be47a38e60b13359e4a1489a8b12f0be481f587d90ee36044384211b09619c4c3e82111106625c5688beb1595625e4418211312e29fc53c8bed1509625eaf88883042262463388abb17d62b02108c21114a9621e1a78617237508466318a5b2be208445674de18c2e006c3bb8ecd0d7e056c0a88de0a73f20049cf58838fa65712c3ed84b0ce2220cb764e619cc22ba24fbc38913ed61ae4769426b0c73f7414a58618a76166ab3ac89f2d9259d2c2bca891e962b02c27c77310e1612e0568a68b0770b6c0eb93aab05712340184f9d8fa6239c41188dd10de1e847ce85952bc160a61ef8cee98d731ac573581f957a01b4540581b80e6197c2e058199dee48b45ac8f73300f01cc2e0522d8f8607045cd492b8e8648b240dc81b12554a3e85b928eab8f22ecae353318f5a4cc2b34c1072cd135463b18d50afef1b0c03354438786510aa49c5a32925475617891d4aa6f20eca9b52358e8648d27ccc7c31f315cd61d997349b4b23fc6d24e25a772389271ece3d006159a66e2966898cb22ec63250958e7a4252b6fd6df1c09577e1f995deade75bcc2e553dd8dc24f729e6c8fb27992d7e1298b5eafdb1cfc9a752098e9e48220d1c2f9034507b638081eca9f71b84a7d562387e6588abf1c743310d51d60179474991300bc644561d8b6a5872a84c6fd2a1147562d391d4ac4f23acb134d1b905e346a2bac2db0ae956263809588ae2f0bb4b8b4c6191ee31822c3c8e90b0d5f4634e90e485ef148417b5423807e508a8d2c5212349495e22f9256af8f2d646418b2703da24329d5c34b27555b9e6418fc3121a19fcb7357c5a12611ea034c7c3000240c42de867f194e01a41ee82bd10961b2420d4fb587be3ed2254cc8703620cb47db82ed0e8a0e24186807300d65e1c2548ac72f562b247868d1116aa16942dc91f1121e26c459385d90ae61b32254c74528aa0a540dc87c11f86320c40584a912195eae3ed8722aa4f0cb41c48ab92b5234445aa84ad2a4d5ea633f979f82d21b3a0f6c80d03da1ccabc3c80d23de1ccabb9c80b164d3fce57f8b0b15e21eb414a4c7980d6168477b9455037231e40148c8313823fcab8cc72303623332b14c3e3103e231aacaca97160e555c7a54fa38b5a321c1c482ed065a3e8ca2a81b9195225044bf959500ed4ee63e99532a1a7011c11e4f57aa3e3d5a635cffb160902b60569719110a31aa84dd0d32772426a8d3c7db0e42469c3914c6b815a58a49ce8883285231ac52a976d2b8d5d9e246922aa6f72b4457e8b0326f62abab2dc9a9110117fe30b863d276a17fa906c49d241958a644280ad2c5223bc44188f118d6596abadc5370fed5ceeb9d8a7eae7b076c391573b9a6e2a52b06cac12c1a2c0ab98ca1914a6114c54d56299b3e02b2b06caf515a22bac5bf8aaea73f1eb49cf55c191da4caa73dc8791c92165a635c0ad11da367a056c8850159186e94d81d9046208b416a81f6815b02b410a8c6b1cf60d0c30d88fd1c0a227430895c1172a18f4af085370e41570618f80910c81186e52e861b2e624e72654c5ad19514a6e0e9929aa7a75b64572461b98d639ec441861a9cf731ac0568e7b14ba4f4c441960d14aa085447e8a6d1ab60d3444e86111f364b9cbbd8b910b32075cae086eeac1b35d4b14888327a6583410a88fd14ce356c1a6889d0c2252be532937b14b14f4e10a93d3279f38143e992dd2a661c843088595226a4f8ca574e7b94d64f3c4418e7b14f229d4b6c8a849cf739ec9e788832b6e5cc653096d99f8232e2adbcaeb15823fec52953eb8c2e4faaacfcaeb2c2a328a9e7cc6b015a085444193cf26d71f4c39092dd26d64f8c8448a0114e65e0cacf8c7d14754f8e47d922705c2136443c536b8c2e4daa9e7cd75279e58a273dd6c91cf54f3e10a80ad18d6220c47d93cf069e4dac30b93e305c242229f1c63d0c82578462b872118da1fd443b8937056620e29e7d08911f60b841a6863d0c82315c6e58d6f08921c8409687f498d731ac53552dda79e41c2835c6152b6d31ae52a8a57015a41ac635888327c64b72b4cc4ab14b94f8e441821511f259fc52a8a5727c629b4741912f87c20e3c20b92f111820adc3d5912eacff18541a4889c98d731ac441966f94aa295c96eca6d25ba299aae1cf3f1a6d31ae8358c6b015941c63e987210e4657848384c6b842a220c77a8c6aab6f0d4444e4c6b8c8237a4a8b95b718d6295aadbc8f90c2a22741a8802101c60614a54c7f52f561c82635ca5514da28e463589fea0d741ac54c8a8311062c24abf8f4a88a70e241768452a7c70d1ca2253e1a57a48029e7c7d30e421c8caf081d7039a50ba9c3c1d926e148760e98b90a34f57848acd75f249a1e9a835c88320d6456453c506b91063ca4530865d1f772f5c52b4f2994e63ca455a4f479e8e3eec81f8a8f148e31ac575503f8cba2f627ddca0d27a2280a7a3cab515122b04520906b140d3c4609a814f032102b60568a6a9deb18447324e0591fa18547a340ad815a298a468d6d7118102b60568a671106441453645ff87a6139c230855f097d02b64428a63015a17fc7028a5d0dea296c2d088d106923b966ba888091a32344732c8f90b2a1ba2702c0ad0bfe296c52e86110c2a23467728d75068e487452c45ff8bfe29523adc32f0eb517fe2ff88d09b4b0b8411782310352) (q (ReplayFast.packedGroup 6 0x5e1694e803102065632b0dc7e70e4214d4b0d5693a3ba29b45309647ad6232e28eec88b00a2237c8ee8765303e1f4c8bf872303a65a4cc4f929d2c82101c71b9646ad27142cb0dc4872fdd57061a4923eab2b1f74bc2523fa53a4a7c18f81db010e00c28eeca612db229b28d0c7db18353f36394805d0e452eceb64969291bf237c52e4b698e8e4772424c41708360e1c3658849116d237eae0888b00a2626446f98a30ffe20245d9881315ca2b8c3e993b90e4645fc3d087a3008209dc08495952a3a467c71b815b2341237e44580512b82626446f8a5b16d22a64441870715363f348975045873e203491f883f107a1f1c3e284170d9a2d648224b6994b62da48e78a3896d3222c02895c1313229ac46fc7ff30d6237cb0d8b032d621f6c5b4561b91be1ffc3838801101254dcb0d8b69b14a1e843d195e10496094c5b458a58fb61dac390848d2a7d6266c4c8a60b147220c575589ba252095ac4bc57b312d62664418cb914d9625e930884ab09712acb334dc58f561ebc5718b671b8a611668d8040b03f1d9476557bb82060e1246fc8df28d53e963e28fa4ab83298cae08a5682db05b436757318e7a48b2208c4110da55706ae08a5c8bff1ddc2ff572d82d21b4a208c8c70822212aae0d5c114c141b68368b58ab83296cae0888314da490e33e880924ce490aae0d5c114cd5c9615e8846acf744943994d1b87fe59ea5b3cd1b02162d9ab3dc1091a4200ec35996472ceb144cbdd4d1b905e094468d85130f5125ae39e86f50e6625acb35c73d0dea30cc3988fa7095611e2921c5a10e7a177425692432c524914853c935214e320aae0c88b00a257044769282ab8328e45358a5b2b822982af5c8c3117e0f6c3ff8ec8ab83473c52b4ea196123a8465155b795622adcb278a9d0e8259aaacac51304a6003aab7c6110ed62272a96c0ad0d3a41d4728943dac6229b29e9d8ef158d4bdeb968ac0a0eb296c056869b0d3a0d0c47e869f0ce24bdc568804120ea0b6441394fb08922e54c4a8e02a5ef02b434d92f70ce233b452c53cf9c6256fa9ddc615257546ae8d58a54a5ef1dc4946c8f90c22165444e928d25614ae61a3876d28894a26b928a90a35702b434e8ea38ce23a8a897c65d2572480284dc33f28893dbe3b794449b83076494d82a3846208b415181f680a3014453443d5972a0c740ed949480a301446e0912f1ca2220c7b780ad0ce2426c52e8883015a3dbc33883d514b646ac3b590e12ade2c0a8d5d1ab17d64f4a8d5c5a115d6197445192f70b7d3dbe7288a6b14b6220c7b78771216229827b7ca5b279e02b444186bb08121afc2b085690ab6159447d83431c022274725886f05be3dbc530865d277619127b7d289235614f41c38f6f00614f3e52d88fb1ca20d0c056815d02a2110c1c38a6b235747fc530512f815a19c451d912f149a220c5f58a52a25f220c84487731c013e462a2943c9b833704056867111063a945424dc180a202b46e088830ce26262674c88119d246aa6e0c0ad0ce2220c6e08d071e473e445294dc1aeda37045678f2315d1370652b8c6bad762f5a036d2f12a5a228a028d84b0ce2084455e8a8118d61a7c34d869d00822c1c028912f00da1bd437e8af115f2370447f82d90fa6209c43852dda1ba325c27d512f8422612c635869d150219c4af54c6b84222a0455e984b225e1bd437e8af115f24b749e78c6b0fb6318c8fb98452c554f3e5788ae705f25954582865d2cf54b76108912f0dfa2be437a8af115022af4c25959525ba2b9cc4b8b04a5bb1f6cbb1512fb03e0846c25867105f2084434f869b0d3a56dc8978a8500821bd437e8a7b14fa4b74b3a8765279d4b7653d8a7d150a0be4b3a9731313544be34d869f0ce244bc37a86fd14b64e74ae090e105f2628c3b292dd14c9628e5638ced1549570647e86112b82407cc2bc34d0eee2272897c69d0ce244bc47788af30ae1bd437e961b31461f6c5f58af6b1471bd4c7c5857b0d64cac4d4561b95ea1f6c57e512f8ce21a7417c86f50dfa44bcc4d90cd2c36615ac4dd89b31461d9496e96cd1185628eb6b88c2b1372bd457e876525b944be338869d0d361a7c8979899a19a29b2c27c101026944be30886fd0dea23e43b8889d309e44bcc4887ab0fa62bec9788a92b123311c020512f864e1bd4579912f1521613e0208af515fa5cc63e98c46ab6f56dc5398a7505f25b2e6ba8cc6aceb2fac53f435386a62272899c61122655706730877126d556de52d82ed198e29729b5c6110b2a489c00e92b09cc338140c4834f0c2a621c3b98021257536961a68da5244d311e47c87710b2a311a5f7c2d7309d0846c2582110ce20be437a86fd11062fbcc4c8e61150a29ec53e88bf101229fc3b2936a9cc3220c5f786f51cc20be4c488671213656dc7fd8beb15c9426e58496c3117d398617c909b0ee2398284dc67105f2569c3b28e61a112380647d834d05c2392c35f815d1c012fbe52a88830d761bf437a82f917de3a3c8448e612cea2b1c5648acf0eda3d1e3ed97ab1e5349343d14e6191060be45f790891e521bf437a86711cc23d1c6f0909b0eda469cb658afca1372bd484d8aee9e8f0be486697309cc33ca4338976d1cc22b945f58aea9cc3625c7914bef91061bf437a8bef30d657044d44bef85f23ca484487731cc237845f792dd15f63fec5714bef95e6) (ReplayFast.packedGroup 6 0x54b2153ca7b150a29fc8828a82815b17fc4458211235628e41a188fd015a1a7c34d86712e66007c9c68dc114b60a9cbed8e771596336c5644e77afb616845f59572854f5d3473b82a7054a5714224818722a10a9e2218441030e0a9c15091510f4539de20488371cee1102ba6cb950782142c3ee942eae6738141a781890c2a4aec3b68020a7770d3c0c493baad8f23f41a796c6adb30e1cac24b5f96be19c4b6c571391de138ab6cd0e12fb55b16477946a96bf2d7ca5756a7803e08c25b0d67916c21c82adcd6c514b952be52e94af14cd2d7e2ff864102122d7a74dca13220a283a71ed2e716e256e471e863e96bf2dc431e977b238a58e40208b5f252a0a0c74d56898fbe4712b42d1f5083159e639382850e4159d60848c84ac8359040848b711a42003ab20c03b007a59d2b1ac8ef116622bc60b83bf28de14ec5be86ef0dd25bdc30a818aac1b5744750cea115dd57d658187bf15e9567e0388310a59b042c020805f2b0a04cc9665587a49e2bd22ffc8850bfd4f8e57986f527c55616afa8382aac721e443782a705c554ae55f8af3155a11d4ac2551d914e229484c87b52a9551d64e4857ea7c71d045ce51f7805226b423d51dd8fea1c82858c4ef09da14e42cd4f5592c207126e0c76d068e3702728ce51152539665708ae5154631bc5714e5195c654ac7af86d29c0323145264de194c629943d68a66812f04cc04b41e58506079246fc28707b1126e29e849a89c7138c45745ff8bfe2972448c5d90e7117fe4418a5b1bc222441a1888b00a20ebc18f85ff11f6588c73488df1ca22b8457586f51c02399c5718383102602449e598871545380646f8ae1111601444488de11cd217fc8fb8e011cb2077c62c8aa3005e5c4a728cde111220d0c4458051075e0c7c03085ff11f6588c73488df18c63d5473383830122621c7284e679cce61ba7aac343075e0c7c0308c631cb2394665b8af31ca22ab272cc343075e0c7c734988701220e0c700986e9ca31bd43a096a69bc3220c6f08a6114da5a2c65c4de194b637845304e018ee638045b892e7001e471412981c90fb251d26f0c5a10bfe237c4488c6311160144535865d14c6378433e8a532ac631f4c438a189bc323ec85887710cba29b465c87ff1eaa0b7ca8e802d1cb261ca2ffc88311be22442ff8e5125ee35041a1888b00a20ebc18f8061196e22442ff8e5114d517fe44188df0bfe3784ae88d4125ee328cba64de19122222c028889591e2305a2ffc88311be2244a148d4125ee5d3432e973314a64e84b0688951bc217fa46fc891111601449f18e69075e074c0ed91dd0eca237cac6978502161f9c3908487001d237e0ed81d32772607c3e988df001e6334c33551b8a2219129f1c88311224774b3c888b00a24f8ca8d8a6114d61d9489753e38eca4ee4c0f87d322fe1c8c9f1907113be5a4c241947125a2010400783f5314d4f8e47d876505c24f8c6368878a3bb220c52d88912cf2477453096472b3e2c228eec8831122222c028959528e2627453683db2b8d38f608191509a0f0f6c11992a69123224452e48df890e5904c4f48919c7a224455a8ab91106333c5604891a3ba237c4488d071c7a55f65358ff994c2298c7fc8ca2aa375a2455a4ba589f60bdc5d24ff98f6a29926e7ca932a56373a750ca91145a2bb4458c7492d0922464418e3d23ba3a8444891dd1c7a222c02888df0776561c5318c1b11621eac54d8b03146e54dc6d448b1a3ba224446f888b00a20eec5308e3d0012306c6d197cd03564a9c1ed88b0912338f48ee88911d434bdc6a096d91d4122c633e957c9123222c02888df077638f47fc810b25a256348918277112222c27fcc88b00a2237c1dd8e3d23ba3fe4a8d81032f9a077c1428c1aaafb5ac4463551bab1a0e0c017802b30de5c027fcc88b00a20eecabe81d52f0a563460d853d0a6e042431e98a5001d38f6445805111be38f48fb88831ff147de12998c52a3620940208109070662e494e4ff991be38f48ee888b00a263147fc98bd021658d48fb98c9319e628c5b958cfa53e142c9604ff99116014446f8e3d318a0d1cc5998bd2c6a6334abe929f0fae142c7fc58cd82166324c66831b1c6e4712c66c10b00be3aa45b858c980fa029402f58bd9116014446f8e3d318a62f400758c5904e0944a8d58bd8a26237c71e888b00a208040208407057200b4c4f4e3d910638f2c5bcb673089628e085929d062e142c02f8ea90c8d47dec3781df05064b4271ed1dd1116014446f8e3d04a6628c0d791f703ea0abc1588c14a3ef222c028957d076e0ee48fb8b62b147222c02888df23ba38f412981cb039e62dca078537171e47de74791c49c7b222c02888df1c7a62f48fb831d06460d24048838306fe0944a098406a3ef4a741db850b3146003c08598ab0c8e47dcb1558bd91160144c5e81df30de0a14141969506f962f6445805103aa628c007810b315647148fb86bf2c5638dc285929cb1572e043fe58a38a26628c3fe853d25ce0804c52ceab0d7d628e2898d169c7b0eec9408e3d1123224418e4e3d9c7a077c1429695291d38f60ea8c1b0fc238f28eec88323b95a4e3f38daeac3700b401587f8ab7b074cc7e51dd9116014446f91dd2d261d94c4c961b001a074c5c9802d0772040ca07837f049a101c01e85172b79586ec4c961b2f09626601581db1725)))) (q (q (ReplayFast.packedGroup 6 0x5b14049876b015a59d442e803f16be1854005810b2b0a44a41c283d9005a145c5f74615988a09341be83850c2a040c46f872296bf00fc128986705622d7c60c8c4496bf2d7c6ea4c45ac923dd25afc6152ba921763b596c52cea07d4020869b16e21b84bbd80408dc7144471e46e18dc6217442f8483091a1c7c370800e90bf4df4393485da6fa1c8a371c6e30e4e1c84b0d97d48dc7120c246800f0c2a1c8c370d7e90ff118564ef97bb2fa902b63b585ff0c22006c8358351015a00ec95d86e116e202ccad740ada95a07dc0e68de324aa08c2049c5ff111602b40498211235641d451c40938bfe02b430a80931cd20ebc1a1831f10ba217c00f8091070661bc3b986e290bf3814b6387730041217647c834310ba0fd41d78e692e66074c0ed80912b1a1914af0981e90bb0ebc599844303120242049c615015a17fca3288f901260fd41f9885d10be54ac020964b14b62d7c41298cb188a1d6a5afc3751b9121762ff88f90eca010434d885d0eb7163434d8877015f10b43774093815a17fca328615015e00ec730809310be1d6c52d8b5f0ffe209c6d2837598b20dd45524b5f815a185405780930bfe217c01d8e6128ca296c3ad8b5f0e7641c46e4ca6d2d16369652c89a92b265ada660d3cb15d92fbe1bc864496bf0b6447c8e0310ee51c47cf86df271a0df2049c2d90bfe23e43b2809318160ab495640af8bfe02bcb258e7710ba0102435d55b15d921966ff87f4815f02b42ff94650c2a024c42f802110ca2d7c5f7964b16e202bc6e48041188a4534ab992ad005e21aa622c58d11f2593402e980b0dde12ec0c3938900612fbeb6f869f27752d7ec4a987290cb17fc049946511f23814b258b7110ca02bc6e480410b1a21dc43782df0ff621aec0585032a312196b25964100821634c65886e90bf23e43b98da520d6007a049c5ff11f21d94702801f0dc6024c2c9947110be4df47a0485f8b2651c43fa8865030e040c9258134812721bc3f387f528e2061c08181350dde1bcc2218c85012650dc34d92cc8dc723e41a686e3244d185605685ff28ca23e46228bef2fb621ac30a8827055a0acc1be929d0b2652a4338885f0e76572a42fc8f92cfe2d7c53646158bfe02b447c8c4517de21acbed946519820a9415592d10e76631430a859310be4a74a0796a9036226a45318a59173a56da30ac0ad0bfe5194bed886b188a2fbc47c8cc105560a9496898c50e7653148de86150ce2560230ace412b0a1ba4377861530b1390694e83771c8146f6584960123794b467018871253a503c968802b2e0133062ff8e93253a164cba6867119821cec83895cbab965606be48ac1155e2bd4c6e8afc998317fc749929d0b2623e4b3f8cc09d270dfc1be8103021661bcbe64cc194da17fc47c887710de0a846608b5f96be2964adb8e9318b20dd2749ca6308ea3a4cb0b486b988a21ac3ff8a5914c64f2c52e486b90d65604c44c3db2c49619e1288c14ab0321ac33897db015a5604838c25119821e8a6e0d14d20e13306bdd8e3090d72fbc05685ff28ca21ac1ed8dc114d921aec4497db007e12f45f780ad0bfe31145b8974d10d6164caf49867007e4e3415a81f3001a3302c44d7db17de02b42ff946514da62241ed8dc194ae28e49e18dc0b11317fcba6859328ca23e49c68641020600c41698871056a237c6f181f2b0cf3b244f8800eafb717fc056964b2e9a1634b3a8040ae9b23e4a545701850a5c02b56d675080d52a6a5486150dd155ce7138b83001a0104a8cc4bb2d591d6e55f8af3155a294451a875b142d46f65678af327962ab2895d19f080d39de01e964110712fbe05685ff11f21dcc835801f1cee1a6c34f804105ae2fbc1a3889d045e1b5c158887697df02b42ff946511f21dcc8358e770d361a7c02082d7003e31145f783db2a3208bc1938dc114d92fbea3288f917dd078e14281e297df0b5c3b991bd17de380cab9912b070a09448a64e778bfe02b447c877320d6007c73b82d72e9a0d1c117823103e20754c09574d815a39dc16b803b0bfe23e43b9906b003e3114a32974d239254645f78e0304560a148e287faae9b02b473b85ff11f21dcc835801f28ca0b5c3b991bd17de380c3209573820600c446f8b6aa37b00ec01f82ad274e0e141be822b02065f5273bc5ff015a23e43b9906b1cee01042c694a8a0e3237c1be4e77acea17fa6e0d88914d505ee5b880af02be05ec8954c458bfe02b447c87651cee1a6c34f8dc120e201048de8c4523920a941558c0b10e21fa4a074c45aae6040c04887f5191200c42c98c45181555ce1bf8385253a0a8460551bd8d3e1d9447c83530dae46f48e49567854a21da838cdc10bfe39dc34f869b015a1d9447c967f20e201048de91c9054a302c43887f502061914af08517001a3dd28ded465237a040c5c997d526f946f61c2824d0c8a57847ba4dc18bfe39dc34f869b015a1d9447c906b003e010416b8c0b1b82040cb6c80ad0bfe519473b869f0d3623e402091bd2392559c5f751bd815a17fca328e7711f21d94835801f0d3e1a6c02082d71816370408191bd2acf1eacab351bd91f246f45f754a98dde61643204e779cee02b29c6cb71049a090c9074e778eca190408194a89b830b5c3b287f500622fbc0eb93a704552d7e5678aad15f628d4253874f197502b62ff888b16be08448d58a39015a) (ReplayFast.packedGroup 6 0xfc1fe8103271a0df446f83d916760b4c7495255910e21a644189a0814321a492a884f0d3a1acc35886ad1106028c0508041160a2a046e08a97279a4774248859727421eac97853cd95562bc4a9887412fe61194b1e40a1a4aa220c051869d0d661ac405093a99b820102050d2551106028c434884f0d5a1a74050936b2fb253fc24886b30d62010434e86b10b2e1ab433893a10f561fd438f984d05162fc49c453a190562334437538995d22b3c5568afb1506294454c84a70e961bf49bed0c51ed21cd29b5c5d30b965c2c310808916c102864349255109e20ec44186ad0d3a1acc358867101420a2c02040a181421194a7f80ed14d625245638aa515da2a4453d84a70e960e3c86292f118ea1e2443f837292931cfcb6d40a1935216d4bf9936b271201842e68621016a02845648a7d15c62bb45258a931f463c32050d37d158e2a945708a91149229ecaf38d9d065a01148c18fb501421ef44a490b8a7134e849be8a7d14964e2454953a19522292453d938985da0cb4734537d8f6a2fc29b5c9a915d22b3c5568afb15e62a0c5288a990e96129c6c490c51ed320547b451dd8ba6172c310808923b9370641588e905b261f2434d2551106028c34e86b30d62233446b987d1b8243dc4344dc191ae233492a869d0d6231b443787f502064dac6e04869a4aa1ac434e88830146233446b987d109e1acc9c4846510d24df29c4d2551106213c356869d2fe64b44535537d86ea5b729b5c10302665614a2452d194ae29945318b8714714b3616e8231050a21ca965c041049a5eca956c345288949de2219277088d4a3646694fc939b368c4e6478f91ca1e3a92ac883237b1ab44d051ab93521c3c5778b5515d944fea38837ea2572bcc5289179146941d658298af150141c63ae8aa4a0d71d4c578500b96021d445794fdf9db20c327e4c63d007e00ec6b788669eeb55445804ef5aaaa29e2168c3b105a210fa74dd2cb0b953a4e2cb88729d072be457887b5160939de3ab8759144539a61cf830c9cc3398495d4e65a26a42c2730d851031d397e6418e41837232a271ed0a10f51378e89f85ca9b932e2c459913f24ca174a6e0d7810ba53696925808e98b3529c6344c4596fa4b02607ca5d2b7217725f7d89b07091dae3b58aba9703092c3ec87a296bf3f2457a4b3b805a397a44ac247070521ae40190dc90bf1bdc3c8485d807e00f4c00863c8ed7200c55c46e79fbe2baa370ca931d0621aa36ecab7158e2bd4aa6903286a71234a3740ad910602b213fc77706a24ea2108c8f90ee641aa056c8850125025ec0e837d070a09fcb3140938bfe222c0498097042246ac51c88fd068655bca9640978bfe024c04b80ad310e1dc49b5869b279902b62ff809711fa024c3089857015a39a41d783432c465294ab78449063e61bc0c48091070502b62ff809711fa024c30880ad07ea0fcc020869b0b121ba2056c097112a02b4a1e421f9d36285a056c5ff012e23f4049861130ae1dac702801d015a1a6c34f92b10b1e1b7ca38844506fa0a8402040ad8c2223f43b5985731e251c4320885f06fa040c24189df0062605c80540978bfe024c308809711f21dc42ca821f015a4a3434d8e64843f1b7434f814f0de102b605685ff0126184404b877111f22274a3285950dc23bd434d869f25620d4c3b8821f008221dc43c82ad1b811b8647c8ef50d361a7cc4887f5020644cc098837e815b17fc04980970ee223e42ca80ad1dea1a7c36ed1c92ace101a056c5ff0126184404b877111f222742ca885d1dea1a6c95880ad06a70d4c06e9132815b1dc410f8041104e21da04bc097015a0f6cc1285ff2e261b8436e86e7253a1ff401596f92e011b9e28596f72392101c15587a88dc3565436e87df281e09443ce96f7080d02b605680970dc23a4c1c383bb253a29ac7408a6b181e142c96098c3087a003a370c0ad012e17fc04986110ed65b143708b5f1676163c24684f1003a1b9c5364b3ba53a2cec3fc4b5f8e461c840e981db091a5e12373d6b10ed65704016848d16c25482371c6fd0f251b86aca989e8dbb5714b4a84070d3e4712056c0970bfe024c30892b90eee0d1c44e88ef2879025e04985ff012e0f6c37080ad0dba1b8c3738a6b2d6a4e82373c8ef116622bca37837717011b8e2ff8093012e02b436e86e107b65c4c53593a121c21b8c37388c11fee2cbc7e546e78f565712371c671225502b605686e1812e0f6cc12809707b61b84ae291510206589432046e18bfe5ab404b46dd8c22006c1a895b5080e00fc36e46158e92338a04bc0970c2a02b62ff8093015a50f230ac0970c2a50f236ec6110eee006c835835125621b9c95d4615812e17fc04988ef2c6a22bc2718ded0ce21eac74f8af514a6340451b417b91462c22056c61111de22cc1df946f0b1e445a04bc5ff012618443b596c5015a025c00e835302f600fc95886dd16e218520bdc097015a17fcb6280930ed61b8c0fa817b00821a6c5b886e08dc71b8c2ff4097815a024c3b58b5f007602c45f7810b00be025cac24bef807600fc5f7800f03e20734aea4bef890659e4bcc980a96bf024c2ff80ad2d8a1dac371817b00821a6c5b88b5f188a0734b0d8bef0e4e378c24697e9006131166be8b5e97df586c46f4b5fac922caa0bdd6c50d3e04240bd46e390ba010434d86e290bb1a7cb2040ad8bfe)) (q (ReplayFast.packedGroup 6 0x2c142da84c91b021194bf98a4e9b030bb4686857b1a3a198c3308747094e11f626490b7230624b43df89a708f9343637f902a817301fc441869d0d661ac405c80a32751100e0468b9681731ab434e888308060b4435986b100820284417828b00fe1ab434e8d0d0f1e102c35986b10ce2189405c8d8115522a8c51f8a71218242f41ca82ed2306253c3d5843d2e1a003c02187a304665dfa6c0c6ad0d3a360423280be9b0319c4356869d1106028403f8d0d08161e3c14580b913d220bc35884bd0d6627c46c08a431b0e460a6c0c0a10d5a1ac425e89f10ce21a74441807f1a1a102c3c7828b017227a441786b3094e31d443d87351b02361e3d5970d1b0d360677a9183114a3dec85e8a4d072e15ec65a84cd03fa37e24f4ca7914ea29fc51d8f7b094e36748628c75210a419c2bd880b10f616b436991b102725f1a05ccae9155a2b3c58090c7094e3674833857b10161334369813901763c9203fc88301421ac434e807f1046028c05c94491e4227a44278b050d5a1acc6c097f308ca397c21e8d4f119a38926a7d0a1092a1e9429c8d4e9b03028c7908aab159a129c54084bd149e3a6c6c04f2195561d3c3a08a3315e20b5c3e98c6d10e53a6e2328aab0146397c264856d10e60a843d14e5f8f561f4c8f68af09b030bb45558acd13e2477457886f50e82220474d8cad0f5638c408987110382397a05cc6b10d66010452c874b14ae220c35680a10d6601fc4278f2108ca02e45358d811046028c6868f690f5657ec007808514ba19c42538d9d099202642b6805f10e618ec8f24f69a5e229526c0c0a111061a7403f86b11046028c289843d28921ea46c082a10adf233443b40b99e42119405086b10d3a01fc44180a3109e1ab435986710b6a343405c80410f0a1894145856f150e2a7c5518a3f14e20cb41c482ed17e23ed46cd923b190e0c343308271206224c448d897b12aa3fa407c97168adf208c3128a570e962fc41458f691ef6495453a8a43217a321c19682711f6e2d64593856f094a132292ac7ab0e96129c264856d17b221cca4d88a10d960adc76c841c9ed32b1453c8a4731825994643832d0a52384c138903c81732ba45568a99159e01045418a510e96129c6ce828b065a0e24176830d1f6a011426484cb0ade02e46b54f2181421ac434e807f1106213c35686b32fe621a425e89f111aa2fc43d58e9babf6361e68f800e9a9f0a844394d1f9d36174a03fc88314d21a74356888300fe100e20197f280ff01fc356869d0807296423281e080ff220c356869d1b0e028435686b1097a27c435984031a1a274c28595ad0ba6235403f808917e200c43d597029a1b1acc358886996ce0102201c0a1119a53f445788b3167204b40998d7f0c8907863a580bf9e42299a050c887017e078447580a10c7a190444188690146161c2018d1f10525ca4a6794c110ce164c42d80fd07f600c422283c11a19347e475863d2a8a23743ad8d6e880723ac6a742d18e8a1d2c55441e1910629a405080bf0c7a13cc87288831ed2085420189a111ce347c2c9858d1ade611caa280310ffe62644d481e11a562e241684d2b954a34ac56344039ed2028405f863d0c82100c4738d1f0b1a35bcaa2882b299e1bb4304909c8807028405f90e51ed218f427986c30b6a189492a8609259a167caee8af714962a4ca4493052306100c3e2978aa59b167caee86fd0806360ca0a87bb0f7a5844196978aa4ab173cbec85ca9ed3028405f88690c82042431e88e71a3e164c2c6851730020ff4bc84d1f91ce1904ab086ef0c12616205fc883017e29a2670c2dd03aa08c2660c56d19c1315e5ec8ae9159e2ab457d8a9914a22a0c37e874b094e343c39a88171ed10dd60e8980e85a32b246608aa683c32b3c5568afb281e343a05fc8871106495405182d10142190431e837503c223a4a8b80bf2fb235bcb848c570b9e109c170842d0c42008407040bf8142190444197f3017e3436474884f0c82237441494cf10ce174c2e580fd022a036c93b41e186ea220c92a80a305a20284320863d03c25f6485097291ade14d401e85570b9e18846869899255a00c4171810110e61c7c38e4d0d91060dd40f080a10c7a428492a884f014619040768d7514d6343451f8a3b1486292c3a596fd17aa1e246874d0d961a29545ea8d1f173d07864419255109e5fcc051837526d607821bac88324aa028c05086410c7a040c08492cd06ea23a41fb8d0ca59b428420f97f90fea1b460e8872286eb028431e86410206220c92a80a316c2220c92a884f2fe6028431e82d10c8204240818b7106ba028c27986d1259a01042818557166a00c40ca825f06ea0b744678876a81f1cfc3a58aa486eb26a41ba8a6314d6457c7278a65192a1ed45c48797024e62ea966c883014218f4320810902062dc405185d30b96045406d80d90082140c2ab8b350062091c966837d03ca557a9e6cb95268d3a4e5e38031116e0a0c39142d1910e028431e803f1ade00ec43380a10c7a00fc6b788832fe63a4c1fc85870c822dc4081938d279a174c2e58b61022a1e0406d80d505aa0b44c05800f283632ca9e6c0a11d26161c31e803f1ade220cbf993a12aea19045b883f90076174c2e5811501b60354168980b001e580c96553a191ca367a749c88724aa220c051884f014218f401f8d6f00761904bf988671056) (q (ReplayFast.packedGroup 6 0x30665328a6b14ce38241c392cb001e3cf424e950c93eb01fc247960693cf041c03f848f0ba62f0430681150c8a13cc4f38c1913ea292c57d8a7d14220bb41ca8333263d27d64fa8e6f160229341ca8a7e9cdf34143d78a6a9833041c03f848f0ba62f0430681152892279cac2838713eb29945338e0914d527a6b10837e93cf4a34083c9e7020d1e7e87d878f9b061fda083c78f020e220c57c8af115fe1eb42e9879f11062be45858af10dee512431283fd13d2153c582478f8f1e279e2328883020e2bc457c8aff0f5a1bdc4fa478f9106041c52789e729b2220c54082ed00fe5bcc2e9878f0c1a018454b8a1507120cac18649e79106041c57c89e711062bc457f8e6f11062bc43d6944907fa30647ba807e9cdf220c7378b049eeb5cd492c4c198dee3064960823309e61e5a4f3c07f119a279a77ad29d25952e2e2a591a493cf2e2c45788b313ce0a1c3fb4e41aba25a82083c6b30d62041c020479f8f3e5c2a26dc6f71c823c32083c07f1106136c0838bab010a26a4232848b29fe04040188d832ba22c2c6d2c70f14c5360e87d91432895041e0838d831106574426d86b31b4a5f64a7f9253064626a40d88b0b0e22298a6d2cd832ba2041c2e9970b09e6299c6828a649b0727a426d4d1f88c23a9a67cc52d0a4e1b3226dc10719f2136c232888314c6378437a89f596161c3a26dc88300fe516c021800b0d6213042e980612e16145c28e85371a3e26a4ae885b51aea136c8058d831aea27d477a4d83949a1d4452449f59d020e54b8d89f52bf1136eae895d91102114423c89a3134e360c26d8e811dea198c4968397074a28ea6c1cf7515e653545284d1f8f1e363445b4cf9820e1acc4418cf908ca53fc74b92531b4622dc4d48b0b2bb133e6358807f17aa166c08388830b96174c92c860d2e1604cc6d184f30a2e118445b95d113521dec46688db19f20b546d24cf99b0623523bdc77b250d2f56016848b24b1041e35986b10082220c08383fd0c4a2c2c4d48a6b14c6153c53249f5a63e0c3c137925e820f5d8c3f98da3020e27a64668b8a884b29844ff842514ad041e35986b100fe041c4f3851728de4b04965800e93cf122c29b98490c89041e005848124b102e61fc882f11b901fe441807f14d102868a8973e80ff01fc0508641166e4b9c31e850b0172208c4f883ef13d21f4cbac40b9814201fc05c92e70c82279c4fa8bd5042a041c5ea80a100fe18f428592e7166e19044338d1f105e33e268fd04d014133e6bac91510e3e040438e4bd5814201fc31e850b238a627c3ef964493eb279c050807f01724b9c32089f5042a2f54083cb75020e1f7c368800e97ab028459b95ad017201fc31e89f50c82279c87280a1166e142c9738a6b0b325d643d591512c4e2fc24fac07f01422cdc3208b672525279e05080b9166e01fc31e850b0b324b9c32088831616279c01d813716ea041ca60825f001e065412489f505f2073c46581af2abe1e8c0f381f90f56298c37a8711267a30140e1855312c224d44068a6693eb01fc05c80a1166e18f428585990c82279c0a586eb0c1250324f3c07f13d2028459b8868817301fc05088830172208c05189f113ce1f4c9dc8ecb1c7258cc72149f1a5ce18f4320850b01fa38c4b3e49e78172279c03f89e9adaa219a4f3c0a100fe208c1f7cb81238902fe0ed8f128173221c16880b911060fbc05f447d820e191a1f7c4652fe5078668c8a628173221c4f4840b19f202e403f821503c2028445d8bd513e21ffc020813705a227d423e8aa9154628fc53890c113121904076959d2e2e0a5c1f7447d85a204dc3ff82150b6a189423e89e68d2f2b149e58ae088fb0b4468f847d15962934ba095692796431c8c18aef0d8a53b223ed0bd0af642dc42290c10f7e1f144ec8b5912b211f42bd88450f5653bc39184a7094a06c45218697173e1b4c199817288fb2b1c52484a7309611f268fcac51dea2b94a8f8a4731824f2c3d588a10f8a1f1c5708723207a06c4092831093cf1ffc53c8a7514fe129c9e5857b099229ec23289e70e4127d65748aad159e2c0425393cb0af653bc57949f199f22f5444180b900fe0784050804114d627c451f8e9b14e127c61688d75097a167452a8e9b149a290c523857b2182129c264846513e2290c3208d1f13ea003c72381951952220274dd1830f561e8497386410a1659f25eacb37014127a6443807f19f202e40508e9b05a21ffc3c2862513d22aa45568a87154628fc53890c1261e0e2464390bd05da253c4ba864130ee03b411e49e980fe33e40508e9b05a23dec09b87ff042a40ac4f48bd50f564b9c31e86410a1603f40838031001e1b4453193cb274927a653c8a7514fe28ec53789e91f4a19ec70f9896a05733e405c8a6a9ef707840508e9b1e4320b40204e9b99f202e4441890903c201fc72fc8dd2822100205cc07f042a02846cf864125ce18f405c850b1c4b03f459c88cb2cf933e603f80a1238a00bc67c83f70762627267cc0a103c233e4416984499f3220c050807f238a370448488dd19f2574a6e0c7e32fd5078644381e09b0f4bc452b4d81926a43020f0c0a100fe00ec5b38a5903c2119443340b990ce5b54248922b2f5501fe03f869d0d62220c05c94491b022bfc0518dc09b03220c05c8aab0d3a2b9c2bd8747014251245b38a810d5a2b34253807f1d32) (ReplayFast.packedGroup 6 0x122c24081071cae347c7348e650ffe39cc68d800f283e09240e781af2abe079c5e48a672e5e2a045788b05266e2a5a739c0a1011e2f54734963b020d3996050808f17aa39a4083807f0902122c72b80411a36003ca0f8887042a00ac12481cf16c60c7419181af2abe17241098e649cd3041c03f84810916347c72b848f00762d9c417800f2e1a1ff4142871d0c81347e03f8883274243ec8a198d11672003c0468323063e072c1ad4bd5811e01fc050848b020e1ab435886b317aa0214020882f28b63aa402f863b020200c47688d09850e0a146844b2b810a01fc74c90fb2286516c0c8984f167107264669280811f220c050846500fe123c73481c9020e023c68f848b165639c6b3486409cd30724047807f0142122c083864102022ce4b344e258eb228c20e4c0a108ca01fc24781c91106347c53389f514c61efc53541c9820e1ac404786b300822d9c3388009014201fc4418e9928b629a46ba848f08ca2c344fa87ab116e01741c381c91c4a13846f94e25949a291c4fe92d9147907261ab8a69161a27d43d588b7070e513c1518a391ce23572047c10717aa395c441807f0142123c5ea848b090211940838e251cd2346c007941f0056347c739808f039139ce083807f014239a47128d1b17aa220c4438e9a9a3f2bfc5788b050f7e347a0e4c48b283e08542478b0b08ca39cc3ff8f1303ce29ac73c81c909c2173a73ccebf1cf24f1a0e4c1c91d6d3c4e99e8a629d6f08ac11682db06ad3a6e10a848f161611943068e65003629a474d806126cd3a6e5318ed71aea1bd451c8713061a4f141ca96189ce73ee43d59453149229ec74d8af29cd3220c03f80a1091e12042328107001e0104a3d882f1cd21e8a72ec359087d389603f80a117aa122c24081071b3e19047128e5c9ce335a4737d6f514c539765ea8641014201fc245848f08ca041c4418e5d025a22dc734c7ab13ea347a72ec0311b82043268fcaff276e2bc25eac88300fe041c05086b30d6256b4240848f08ca2f5457f8af1001e5c343d593b697ab003c595970c91ab23344594835980e2bca3bdc1b12c6d0286050810700fe220c59b92e70c7a190428593b50ef6611c5d58f7f00621e7c949800f039e092410a84bf1e26557c0d784eb03ce084c94c934b0ffe298ca888a688f3f00ec5b3810c8ef72dac050c79f0d5a041c03f80a131a2611c5d585d32e16144c28593b51a3e00c405f86b30d62041c03f88830ef6010400782452a510796016802b1ce21ff4289974e814351243cf85d32e16041c285851303ca1acc358807f110620bc46688db106a235404180a1006123562e980610b96183492c9265001e04bcb8687ab10c20d642218a691aea3b5c46a8a39230639a453748618ede521241ac8db119a041c41786ad0f3e174cb858d1f276a142c289807f0b9618340f286b30d62220c3bd88350532020c16a8eb700621114143973e90bf5c6c51c48358b9618342e9811524b2003c01598ab2e191e7e35986b110d2041a0f2c1071106174c0f2970b0a161e7cc238b3921f51e7e74c829994d2295451c886114ad079646684e2820f01fc083869d0c0a190486490e50c7a1fcc0f28d6f00ba00f42c4855f0dd21bac27788eb0252062c06885ce83cb041cc3a807e820f220c03f8299091e041c0f28bd509161e7c2328b0b1352574431e84f30e1e2bb46828aee8f3f5f643cf429997aa07940838299308e08545b0863c8533220c14c95d103ca01fc5ea8b21020e18f43208bab10ce45d47bf85d309e64ed401e883511ba242442f8e81070e39749e0877a9cbb0cfc739831d03965f7a42fcafb1a0a2c0214ccbd505f2079408388832742219c31e8bab1f9204dc279960713522c2c5318a651bc2217c3888797036208cc14c81f92abe519cbef914285331e5c14c819904c6070c40a893512c1217e531885f14c92f564418a6900fe2f5424784651b4b298c5338c9114c930660eb822897ab041c5b5c20f00fd26561a58e5c841f50c484f41e5820e083c0f2807f091e2dc431e86410ba604245b5802f076e24944ca90f896d720cc29b920f0e2b074c394420f841e0ba64418a68841f0794083871516d61fcc03f848b253a107cbfc89e7048e073c1be8289253e0fdc10782e896d7079438a846518362cae3d589f5a8a6298a492c3fd16d51c5638a87f31106041c0f2807f164218f43208bab276a0424492802f076e279cc00800f0a2e091c0e7855f253e0a243bd820f841e5d2a4f3d38d23b5249632081090c7a4ed42e9807f1efe2c8444188330a06644c3bd9813008207c40e5938d035d1c56441810703ca2c2c03f8b2113520be4260864127420eec60d85d30c7a0424a4687ab2eb609ec142806104be0df4a3383fd03f2600453187150e2206540e18967124a006421247159756003a0f2c10703ca01fc2478714932b00fc03f848f165659e40e882472aa51c563208b71020649620f2c1070c82040c31e8b7100fe220c92c8465083e5fe46b78247007e2c2c4ca95d103ca5d2c0f391aa83cb57444d4955f0362079438a837d07ee58324cac88300fe2dc4320810324b22c2c4d4846517aa51bc45b87ab1b49041e4418a6900fe041c24785d313ce27d460c970b09e62994535899514cd306608389e713ea01fc2478bab308e174c35986b100820ff460c863b06fe0e1418d8b830e51))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c837832d083e2b8c84c8afb0d9a5ea4822930f1d89136603f86ad0c4a19c48de84c104b6295c9718a6b083f2334a35429980fe296a12dc28b16160f6412d871b14fd096e4d4825b1482292c5239263118a28f451d8a4914864bcc3998fa73096499c1619355318d096e4d4829915722b8c5648a9315da29f412d906f065a0e241768c7906190a664d48299083e2b1caf88a7a883f335c6488feb22a6107c53a8a8b12d20bb41968f60883f06e42d091652eea3dcc4b681ef16a90f661458a67062f26a418b8a411496291c93188c5147a292452192f30e663e9cc2590c524ce12b467282c324c24d5464183d1813e243218bc31715722b8c5648aed20de16848198ce5245a12b477b84ab19062d1404f910712190c5e4d4829914c632448a98c9708de0c5c562941d151634447c992670ae6320c4d784ae862f335c0dc87ad192e454c648835d206633944b482d320de2d1c641809f12ea26dc7f0823b100a0642169c5a1192211bc64b8e8717624b747c98b3f0af90a6655a8ab1156e1eb46808cd7192220040dc896a84272aa463d8aee83cb22cc4e688ae83231e545c58e90821b2ac455d916d1539041e55a8aa319da2b12047ce59156901fe03f808f020e1a74473927c820f041c59b8191021a023c41189f100810646174807f03ca023c0868641020e4b9c4118b67091e119401d95ed1e72173c0c88101001e298cafd87ab28a507960838b670076219c086c1070d621acc086808f1106028c020808f11d201fc79c882305b20fe414c88772496174c26c85ce821b5124083810d110601fc04780a31e72208c42798d1119a0a6404698470b9e13644378d7b0f560d6ca48831e832338c401882d31d850436a24808f00fe220c05181071e72208c46682992226023c083882300fe3ce444180a3119a0a64427810d07a2084c240848f0d6606441ab818d001e57ec3d58a630dea07946bd82d703e2137411742999c6200c41698870842704344418298831b040482a410d8d661ac44348106821711140698440820f023c427807f1106028c083810d0216123c245818d0c79042e083808f021a23a403f810b1642221cc238883014618f43208dcb042645d418b8b9521d10c5e2c88537322621e427582e10039084e03f8b21011e23a42c383f7075e042461588dd088a600400e882910b6190a086c10b020e220c03f808f014618f432098d1062e084cbec85cf09c25f646b7803d00fe122c247808f110604341ad831f19e6494a086cd6f007e00f408681012b2e072c38e410d806204340ea82dd00124afa109c883021601fc083863d062e35bc2af808f0b16122c051841f2ff24a740e78323063a519c2e484ef04265fa218bc10b020e190431e8883011e028c4279847062e20ac414929307b10c5e0859847020e18f4441808f0146213c18b83d996c21e7a18bc10b308e041c31e8883011e028c5b0810702160d7403f98471756634431e84f305f2220c04780a3109e26a418b858b10ba140c2af800f09d600c494e8195039e091c00e825f05ba0a240fc87ab14d229ac5328a632fea1e5c39f881704764b3cc858978862f1904084831707fa010218bc641021201fc7bf8bab31a218f4047804113ce0c5c94e801d0b22644c2754317a71a279c16b8cb32fbe4a720c6c8e92e5235bc2c58c5510de0b7c3fd410b80fe042c24784651106023c42783d914d1042e5b5810780fe023c35886b3020e0104415818d127a042c24594ff25825374080803105a6342476141e5862e0792085c08f0d621acc083804100fe063424594ff020200c4169810b127a20aca6e84d909be15ba18bcbf1225506360838bab020e063435886b30082023c03f87671056002c004810b0ba6020cb8587f50a2e1c940178591293207720c6c1071756023c35886b3020e0104415800b1106042c0c688e905b2028c701851713a5063635881070d660104085808f109e1e7a085c00b011e213c03f810b25820ff41bf85170b2214dc9ea8b3a820f51240c681070d621acc03f848b0902003c77a97d9127a123c047884f110653fcc688e9724a6537438e914d063e13640e593d506b50636a248107308e023c03f818d0fea34ea0c6c107308e1acc03f8b21031a023c2e9878311d20b641fc8447062e11123c1c883011e213c31287830f3f298c5328a6b14aa1ed46c3478387fa26a45348a6314ca29ac126c73f0a9d041e083944883cb293c5788d011465041e047882b020e24f403f848b091e213c44181e511d20b641fc80a310ee21c426c87fb302e53720f2c10700fe1204007808f091e1194441884f03ca09343c183d994d62524531424da9fe0454047882b00fe1acc358884f2596040c46f83d905a63b0c2e741e5820e53fc03f8481001e24f430694dd00fe1834047882b0d661ac4356884f11060ff49658103049a237c1ec915b012e017416981f110e60d5426e92ba820f5124047807f1106172c92c85d30c1a49940959585053223a416c83f92495028639f8a62811f023c34e807f0c821814050805b0b9d0286083808f0d3a18f4285888300fe4324872864125ce2cdc302987508ca028468d814b0dda232c475967d0f5627d483a40a1808200ec41781e50f3d023e03f80a1091e122c0478bc9020e2f545958e711a121ff2595c00916ba2caa5e4c88300fe02842478bd5011e) (ReplayFast.packedGroup 6 0x11bc42386e303f6098c2b9899725b902de08383f90ce202dc631882b11d20b64051887110ee1eac2b684da8d6711042239471172a0a1c09883d689b729ac530810d914a1b4c1c38f78816f01fc083840b051619c408684db016e2b9457b94a316021bf43598b0b0e9a28c42d08d851996229c030838705fe543c58c46b38b42366c6658bb119ca136436740b78816138457190991996339481986cf016e12b409c8ee289c312a453044db820e19c4145810d0b42041c0c79655135206ce52a8f0d26ba28e20c7c8e5182d0436205807f0c4a2ad455c95a915762c4440090c5095a12ac0869655157e1ebc6cd8c811c121e44ad8866104d624a2086c801156e1eb466b8c91108e2d54b35826903f626ac163410791061ab452e86ad00fe06cc3388625020e043412c8ce5031e2b8c5498a7d27a22bea0c7c4ab095a168414586fd1102013c0c78a6b0cba480436788a719f20b5c6cd8ccb09b304e405b8f2485af197493397a90add063e5478a7915d2394c03682f3262a1994b47410d956a2ae4ad48a8914e62afc1c78d9b25e21ef43dd8c83021a22042ee82f505e6096a086c94f10fe16b4654823930d9041e532807f0ce2043435681b300a22384a6f818f0b42041c260883b0dfa0b5c26d942709b1136e5378f0d1479136681984ad0b420a2c51c92670dfa3c342708a7a831f20ec55a8ab92b522a245398a4105da22040c79427156d063e176832d07120c34643873f1daa454c26d8fa312fe063a0d9c107021a028c03f946903662be45738a97157a2c148e78a4f09b2157e9ec8af0836701fc086946907fa041c05186ad0c4a06cc5648a8b2d922b3c37e8c73148613641268ac6836701fc0869469020e1304051883b0ce218940d984d907fa157c4d4828b206629ac256864315c62a4c576909924ce1cfc96391573159190e1268a9115c2552c98a9201114e5ea467c856f87422d122afcab92b522afc1268ab689b31acc358969331323bd4bc241b380fe19c4086883b28d206cc08384c1051640cc67284d90abe197490086cd0d9e33e42a2857f02722cf22afc10d28d229aa270c73f192e454c0148b5913922c9c2bf972c89b316845718a47151e2ba42558b2f1b0a4c4c3de87bb05e20bbc5a441b3956a2ae4ad48a8914822afc1cf832d114a1ef43dd8d9b123624c46418947130a06cc44085dd05e20bbc12dc4ab121906ce43f85ad19520c2c18681b300ee063e0b89360820f01fc356810d031e537c083988d0c4a01fc33886ad021a063ca6f810700a2096c2d08c75304d096e55a8ab115722a245398a9d157e0e3c3a58d9d094e43146cd88a52ed61e243de887f06e63dac85c410780fe04340c794df0d5a0a2c3388107158a2a2c54f96c9159e229c36783a102d249e2083c299031e0d7403f810d29be0be4356883b0ce21684a9a810720665bfc32e92011b36229c45186cd199633e477f87bd1f22515a0c7c6ad00fe0a2c338825b00a213640c7938918ae138484c865d1ead0b5ea8f8880831f096c08680a310561ac4470987d05ae509c0c744d9956a2ac455c95a9151229cc54e8a410e96129c9be425b80fe0434a3486ad09c2043412d807f28d219c43568a5b0146136408344e194862ecc54544d98d5a19c42d0912f2dfd096e03f810d28d219c43568a5b22be608c67696c884b340ccc46418f80fe096412d86ad1aea0d540c786e109b22bc45248a912c16283a26cc6f727de331c4fb8a42831f0084356807f0c321acc35892bb031e04a4097802d29421914ad28e8884b72a0453e8a7b14e24f1437b8cd284b32a245398ab714823b5451242259fd62a42086c8830d5a01fc0868051157a2b9c57f8af904b20894466946b258a2c12112c07f0d5a2af457c805115ce2bc49ec822516090436356825900fe043426c8ac91596096c26fd6c919022b3a26cc4d909bb1d1453344d994ca299c37e86ad0532168433885df20660434383825905f20a2c4d084c114c2295c933845314aa2334a3584a9a58a29aa229c4ab1002168444082f505e624348a289411346027403a97c50b85096e466877c821b1ab403f8671161604345588ac515922b2ca0e8a8b158e550c9cf92671a223e4c7d387ad08de15cc42384af05865322086ca6514ce298c585807f04b20be408685a11352189464b87ad192211bc12d841f94aa220417a82f3000e27045d28d0484b726a458582590c4a0ff42a78a6b044b0eec46a410d956a2ae45448abb156e1eb466b8c9110022d54b358ce3108e4d544d682c30449023e04796112b4e54d4086903324ce325cab487ad10022d54671884726aa0b0c4be425980fe1ab412c8af915fe2b9c5278a9700a2107c9718b0b0d5a01fc12d8050883f0d7457f807f157a19c43568acd24ce168414586250bba0644971825b883e2c120c8caff15e21eb44008ff322a6325c0008029126227044bd823b03210966533862500fe19c435691bd0982096c26c84dd08a62b145648a7514862a2c37e82ed065a0e24a3c8ffb061a169c2d28acf0b72420c25486cd0ede15e480e825888a7136403f86ad09ba1684bba8671206628e43388ce50516137c5498a7d065a0e2425682ed08a63ed4186806b1ad5137e2d086fd1e1a295226ecab515622a245208b112a4e29ca26cc745147201fc33886ad0c4a46f4260825b0516136455c8ae31592)) (q (ReplayFast.packedGroup 6 0x27e04f81910f13318c533419194ba01fc04f965510762c2c0c780510816299441d880116aa298452d8de114c642540c84783a3223c9a358c01b295919ee13b8256813f027c53443d983b20d1418e409f94ca297404f83d905321bf453394df2d950f6604f946914cd027e04f8a6484b312b433d409f80fe189404f8a5d046f296c3a285a114c2200437e984b1762295c52a888105ea0bcc48989bb25ba323411b8258813f027c52e42d385861ecc423409f8e8a027c1698a5707762c3c03f8a5b14c2168438382f906ba227c45d88010dfa343cc258bb10f1246341ec80332f0e1ac418b43d9a31a0f643ca81690f051e564c3841b058661c2169c09f14ae20ec4d482f910022d546f08a631686425430a884726aa0b0ca01409f94ae1d1458680b705a60a64530870706ba023c45d98050a8220043c48a39231a150437e984b013e0c5c3d887b324c25f1c4248fdc813f46342a085a1006619fc0b48ce5130e106c04f82c316e25b9c0ca8b348f1330d4c258b5505360f64672814513391e0e59383170f623cea18bc847108a463c93042d380fe20ec5858a5b14ae01fc312880114c620ec3d68c6f108e0af416983168efb06c47e6471d8f660b04423467b8cf640ca38dc75d0ebe288a370c17114091ac63d887b307591ab63568aff1c4a2bba356ce851cd628ca270c4e115fe2bbc3ab8aa889c313848358aaa8c872ad45968ae0811f220c047455f910e2972273c3d3276a0b5c9fc84e689c31d4483844539592137c565408f910e297405b807f0bae023c2298ae700a22af45828b672aba028c27089e327c11386582855f15f1114e03f80b7011e114c52d84e1042a1876535912f14c1138605b8453011e0a64270858714d6298452b865d2a01138614c808f14d6298426dca632e2a299a229c08f016e2d9c14c84530146136c01f86410c7a040c6b78b6089b702845b389a9016e161c41d85a10bae0a2c03f8bb109b62b8cbdc909915f62bb4549847508ee5ea48ab893f168a27240b7989289b702dc2c384db151e2a649ec8a9089b716845b389a917620ff405b8587051601fc3128a6b0c864c5426d865d0cfe229c45183a10f762d1226dc54f15c113668c58c8304e609bc388445380fe023c5b383fd05320a2c229841f09b2426457d8af71146229c0e487c50f8e462c33f867b168913662d0835d09c22c04be78d85114e332c451918b05fe1eeca2b441f95d22b946e28ae31d0e107c37183872e09114e047807f16ce0a6405b83fd0816242446e82ad06fa0e1cb5f84e116025f3c453441f95d22b946e288a485d74b14533426b9726075c01841b395722aec58887af10023204b168d05108e2114c2586610cc609ac2a18928811f02dc26c808f0366595452b41b3816e1364533829905d602dc26c8b0b011e06cc74c8a56836729944d485a10bae01fc028828b14c220045aa819103662a42175c0b709b2023c52b83b513cd064666b87ad192e065c42381fb04d20b1c6fc898120de258c0e1408f816e023c10a8191083e0bac533441f807600fc41787db1c725cfca5b8e4285d701fc2eb8299011e01440c88a610e0e0a2c52a8a6504b316843a286fd100230d4a3c8d111762612c1ec85df24ce114a0c8ca67051601fc2eb8299011e02dc10a805116160644530810d007e298c5bf8a5901bf01fc31e93b507a6144c28584bf22860b5c273861d01b2037c18f410d94c2043433d84da821b168420585dd021a29520c8ca6714ca0a640478b0b0c4a344425589a90b423784531870f192e107a047c40b05320a2c05b862516ce023c5738af904b2293c1758aff0b422c2c57881910cfe19ec356419186ba16842ee8b0b30360642047c08f016e102c175c2eb119651aa1ecc67f127e2c9c4d697c519be1b14ba88f7285d751ac1fe803f16e2279c1df88ad077a4e34bfc94390e52003c0d4981d039a0baa047c29907fa2d9c20585a100fe0a2c3128b0b13520f643ff82ad254e023c5d882d30b422b8c57b8aed149619fc356d819164d0b4e4d485a118662ec41698a6709b719fc2d08b2714c6606451c42d393522b941698ae087b32d9c1fe840b016e01fc3128b7113ce0eec1df83bd0c824e34a1c80ed001e06540478a610cfe2994533828b1a222d542ed914503ce475415a82b725e5023e2eb828b011e13041ec44d991c2367a16bd3b529c109661dd89e6820f168477b918d24c22d641c58416816f51243568a5d053202dc0838e990ce22984205828b14d6072632e8d9b199640cc67286cd0d9e151426c410780fe1ab40838671016e2d9c0e4807f0ce21ab405b8b6714b6623452b883b05160b5c53c8a832f06096425684a724025ea4366893f19f251d20e4c28b14b60964c4684ad14ae072416bcc6b14d5072653c8a7f15065e0c93392012f521b3467c8ec505ae42d2086c4ad0219041e14c8a57020e1ab452e807f0ce21ab414580b716ce014452a8a61095a0724086cce51aea2c3451c838918e20c347db90311ad5041e03f86710d5a303a05bc07f015a041c1fc86b10d5a01fc05b8051031e557441588e905b2028c701887128e2605caa096ee816f1ab408383f90ce202dc56284db18c620ac47482d901462b3c43888770f5615b408644db80fe1ab405b8ab115922b14083840b05161894565941d0e8a137c5aa9655158e550c3d68cd71f26) (ReplayFast.packedGroup 6 0x2e4533882308f901fe04b822301e212a4028869d316e085403f8a67104623747ce813f16ea560c60184010c820aac15295c5020221dc3d596390b2a06bca0781b117365dc209fc7d91cea21c2078c097044601fc12680510d3a221cc5b82150c4a12a409f8f9b0172114c26c88d9053201042178a5d1aea1e1402886c311761894a61972101e110be028869d16ea060405c807f172a111422182db04fa09d4140842f0682557c5a797690122057a26cc0510d3a189403f98b7042a0934443813f017211f6bee804088a762dc52a4223812e014434e8e57044503c685b85a101e204320d9d18f03662112111c05111ce025c533807f00a223ac47198b70c4a1a7410a8887027f1e1436188bb14d6297452b8a5514b656e41c7874525e242dc086825d262a1eac3df89b714c603c443e82f505e62ec448684ff09561c84232845a81e327644ba894f11021bfc380890d047a04fc80b80f1246d06ce297853119bd025e5348a6508fa014434e81b3012e0854111845310521d6c46e445389521364533422388fa014434e81b3012e12a444f914b08a5025e532847d012e06cc3cf84a900a21a7410a804114ae0fec5b797dd0ffe1bf4028869d2fea088c27d479f895211f40d9809700a21a7444f840b08a608543cf87ff0ff62954028869d2fea4bc4111ca630f561c84111863c8ff7102c8ae80510d3a19023cfc0510d3a102c72f447d94ca025c25481b309b211f40208a6700a21a74051858d105221bc43b82810dde18f432081292cbd1ac63dd87bd125913ee028869d302106ce44381b28553288419d8a02836712a40d9805111d6239c15444dba5d6363c42241b38366299212ec7c5235106ce254805111ce06cc26c8aca836712a426d854100a223ac473807f0d8618940d9825d152a1ebc37e874510021cc42558c811c12341437186670cca13ec1328f5c84bb01444738a6700a21b0c25488e709b615043d7825d0982446c30ec745211d06ce55d8a8916221ebc4008c350365165e88d8d6089b7014404b869d300911f6028869d233d025e028869d012e12a423e821509b6165c2c38a668b2f227c229882b11ba0a9443887ab0a9f3da452b44db94ca12a426cc7af00a21a7496f8d0488fb025c028869d07fa237441584a914ca299c3d7847c895329ac126d7d100a1025e443805111c623ac473824d15f22c1457f8a970f5e025c9788a80812f093446583fd15f2014447388e3160a1bf431280971616153c578424d80a2238c47588e7049a114e53582a994ae2954b4392f0849b232c1fe805111c6189404b89a905522b24563824d159d0aa6229809787fa014434e88e316e2239c04b82a906fa12a47e682872fe21fe2254c0510d3a5a8c26c980a812f0ff4028869d11c62dc4475803f09521364c05800f271a074c04b44d98506249223ec0510d3a22941c389e688a711f403f80510d86239c47588e308a6168434e8b712ba226a458584d915de2a445768c3510022ec40d944d993520ff438881b109520aa4b01837c89530ff4028869d007600fcaea800f3016249412196bc88fb01444718a6a88a72afc55c8a8916222aec3d78c35100221149a9911a846f05f48bb41918ece165a028c883110e014206fcf4500e902de55f8abb1a322ada04fc4650b8d01a653f8a7b15065e0c68c405180fe0644028809f016e395c034408f81f206641b9406994ba01fc0c8806901be023a086d0b725c24a3a06fc0b7042a187452d408f80fe01a40c8808f0f3e38cc03f8069016e027c0c8879f019e0a6453084db01bd041e5318d1914cd037e0348a6a819f23a40674069816e027c72b8a5d013e02dc0c8807f042a01a43ed97ab234e5d9c3904069813e3a6404f80b7059e037c585808f03220a6410a87ff14ae29845338a550082298c12c93cb267a04dc37a8a5903ce1cc424e810d07ba42540f6828f03d6287403483270d625232034d7d30f86168477b86f530960964083918d10925f1caed80691995043605b809f0b424b9c5308a631dee04dc5338b27127224d45db84d9046e0cdc086423780fe28740f784e7032a11f4007410d858a36a420e87c302de2d6206fc09f016e3a64167819100fe023c31e82150a2612fc52d8f471616295c5308a6714aa298c5bf8a5901be139c0868a3907ba5f820c8c09f016e08dc46c81910a222de43d44191846e0ffc0c84237813e2cdc05b809f2c8206460478040813f297405b8191042a027c11b441fa7560bae0d481f68323064404f808f016e01fc1fb82eb0ff6114a175c07f016e027c0c88a5b07ee2dc404784a9083e1ff417580a311d22374414937f105e278c390482f87ee23a446e87ff00fe20bc1d78b3306fa040c73392ee905f19742d089a919962204c1f88a705fe292a175c2eb15ed1ff61fb808f016e1fec572441f80fe027c0c88a5b09520fdc20f92c514c9107e41d841e89530fdc04780b715d22bec2548b010ff723a446e882930091ed607c83728323064404f8ae7159a2c1457c807f157a197466f88a3258a11943d58e8315fe028c390479f94d61e56b5d84df9f7629520c8ca5d013e064453380a3046f0a6430e957c832301fc04f86250e8a0644c46823714c9064603f809f0322137c564419180fe027c41d8625032229944008d11186a12a42568ae9151e37140d9d11b1089064655a81b3157d))) (q (q (ReplayFast.packedGroup 6 0x21a411793ab0352003c0ea84b129ee00c22f8c0b3014a26540b0801b0696039c03e808b00c2314c2ed85f1255a15922f8c34b00360b842c5822f275613bc0d484b1001d176e3b787750acb17c427d86bf0bd22ac455985db1a9509fe05980a5132a058400d834b01ce022c0308c530ce209fc76685650ab61dbc3ba877708fa13a423286b90d6a13ec35fc5e90d9e381c55f46b9a5ee170c2d18adf15ba2b548828ad884ff02944ca817d00360d2c073807d18a6032435e978900360d2c052899502fa1af4629886904fe1ae235ec1cb29a2010235cc01b06960294073851980fa003a13fc0c9001a221c44286bd17320a8ca7b991481931ae402886be816702cc052801b0696039c03e808b10d2139c007899502fa12c402082d5096603241fc8c0304fe2222064c0a5132a006c1a580e700fa022c43484e7001e05f4258804105aa12cc1e2810b11ca23c444440b380360d2c05280e700fa022c43484e7001e0f1462980b32f2e00c2059c47f09da13a43ba8583014f618445b40a58696006c06480b30ede1ddc23e80a531a2029c43487f3078a139c00784b3189e0c7406381d5043200c421f847f1062146427447f38ff61fcc418c0a50152029c059877708fa0324434810f0696006c443883105aa0abc1138575039600c4007847f0a126052418c041081212d41d783830496094c018800f08fe39523f9c7fb019202cc3bb80a50ede634405480a708fa1dd439d834b00361fcc462800f1092072c23295e92b360f4ca688041110e26a480988310ad61a847208e0721b523160648869014a6344059877708fa1dbc00d800d09661464274847f172a00c40ea85752d5207da434c34b010e219e0c18e3e8a3357a423185330aae14623fdc0a50152029c064834b00361fec42484b309d253d4064834b10ce38fc0c1843290cf0d2c04380c71069212600781cb29a2010425a84e90b0659723fdc0a50152029c1a5801b0ff6031c0c18849008210cc23f800f03965342424c03f1092003423f81f7109f15d401848499646003a3fdc0a531a202cc3b784650eee02a423e877501920d2c00d8e3f00c2021c41a847f2ed206540e594d10082221c97b87fb1202350422183af0b8601a443d85a30b4a2b7456c8ca521811fee3508dd8814b6344059877708fa1dd43b780c901320d2c00d80a5257605840c480c7189e17c627d884909f617c43fd884f159e1efc9d1484fa3fa348c24e8add1c0e48046e186d488fb01445cc40a581661dbc3ba80c90696006c01e80a502fa38fc030808708fa135425f846102b2056c375945f109e217627d85e914b5213e1e2843f0432552223ec159106a01843ba876f013211f4bb4847f09d2163c29d853328be4d24427447d82b220d40ad876f0eea02642738dd908fa13a49da945f109f13ec2f488499562348c55945e98f3e17a42e0447d89ce02641e9945f08fa5c723cfc5a30b422b0a27dcae515d22b847038d1889cf072c1e2954888fb0e1c3cf40b381920d2c00d80b3007a02a40be861b26c611f400693b088fb03241a580b302fa38fc04393630152006c30d803d2562054c0ac976909ce0a8c27681d5063611840188c2b0b1e14eca2f837f22b222dc27d847c8167082c064834b0036022c03e8087018e2124bb484e709da12cc0594849801a072c94d8c43008202cc25a93ae89cf5da423f8b9500620b6c2734835972a4ff4018482f8b0613aa3fdcad915ca348c56545f195aa2b846918ac6819303241a585f1063d11f655f8acf15d22b74324867308f917c62f880510c0618343098099070e0f143cfc79f159e2ba46918adc8f3f381c45345f180360d2c06487fd0c06183430980990f3e17c41928387078a1fea3fec76f0c351fee97b8d4123fe4e623cfc2e10eea17c49d5475b8696313a2f8c1d90362180c30680c90c2602641a58c4f0be21dd410545f188424bdc6a085a10bbe4e646cb95872af117a6703864915b9139e21b81f7045d10de01f803b05aa08bc601843e88672e54a7480308847335c5334421a7a62b42105c34b00360c7c105822f086a10cc6f68e3f0c06222400d834b063e082c117843301c20b54a228c4f2a060c840e582b705c2108421a8ded26c638fc21180410c0602cc00584e71d4e480a211cb0b0c26180c04c80a502b62224007805111ba53dc22e84610ffe1274269853f0f5620d45858e07108e02dc8fe8aca84170d2ca22820b06960c840e585e9007607da105c34b0642082c0e5831f2a06006c0c4817d084610dc6f685f101ce180c0fb803f0562222402886b911b917c600d80cb03ee00fc1588e03216217c425f800b016517a61a5831f07820ebc77c83c3189e006c9f5936301c238fc2f48613111207dc028803f05621ae45b1858714d613ee70395f689cf0d2c27d831f07820ebc627944500360b8416a8435086601046f6936301c238fc2c185e90c2613ac273888908ca14f4028942f16f61a767038a6a89f702940be8de489b30ccc178938089534b3c0dc91530dee358c64a8e4f05fa0e9c440892d1d7240f223eccdf1a961b34232920c88a715742b486f0885f0d0c76044018c162f0214cc31f253e02341428030849b194c63f422394aa460c51c421584761e5a078c3451edd025e74f8afc80ff2b04b298af480a3220c534809700a21a7472b8097044603c4028869d00fe) (ReplayFast.packedGroup 6 0xbac1174bc9957a194c56d4bb391ee2f0c2214bab80a22b0a5d2cab70ea22aea13ac27505c92e66046803097171d345104b7f91ce1a8c46e497d8c26006c4be4b7b83720004914830b024640d25bccb551002067c5c64b7595360144546478b8f1618c25b8c8bf053e230a5b7c34b17c52dae3b78c0c96cf29b492d8a5c96bb0d0c47e889c969f20fc20e4b4b94ce54dc9398a6c968f00fc2034b3f8a7a172a59ec88f0b952cee2e585cf0a7a20ca59bc08d0b9d2cd61dd88b2965b19dc7a54b2b954a1eb45534b239bd62ada590c66516331eec4514b0f99f216fa4fbc013306d27d63ed907293e306e44f3ceb911010b9e14082e693c7195c31b8525114527362d486871dbe177422a84fc93771ffc3d249ab9fae3c9436749a18c9a5d124bec5950eea13ba4b6c2e10eea36d24b5c0f330510d463b8835092d3168c23a86530b7d252695e85be925318443b8913681c702240c280e2924b4b5414392409213381447e811506862272436c02b049650ea1a8c60f003637b41a88e61007a00ec958886d28120bae175823091e3182480a48d997f602348aa48d59582197458448cd80de1702465c38723c52316046927e916b4ac476686e889ef13dc40a879090d30cfcc04485d887a5fba219c5a323c6228c2df8273024614bc641891b0052251c4d689ed10d222d403a82ff10ba10cc44048b58006012498548698b4616fc297847508ce1f3442e80750092011c440878b292521762df852f1fba0b5c48648498006011ca4990e7106b153427e48318cfa19cc417ca6d0ffb014452f47fb9a8e29b23f9d83322211e7e0ad80e88eef181c2e7475b958a2b3c3268ac280b331a402c8c588e075aec53546dd958a168455a46c79dba01442f846bf94ae4aac53546bd87060df40aa91c88d730f6c1be86b48be317c43cf8ab08d6b5db452a461ba3c2170c30bcaad08ea2bca2f8c79f1b7117a65048ac519d62a2a2edca990ca62a222eacf8f14c115d6a37837e8acb1f0499a44fb83b600c2276c4a1094a2ca20b6c64f02d913ae22684ae83f72e6c423935504d207ec9ef44e78d425272269c881220e0c4c178890d073a320a219d1730e061f3216bd10705de42443e6427f893a4eb2105c48b0ba902ce0ad80c8814b60ecc15409780622f1c6d7407d8aca02cc301860d0c26185c1a5801b014a082c13f876f012e10cc018807d01aa15d427396eb1069025e1a58c4f08fa0f141a580d505ae0b5421f82af05660aac1fc82271da606c4a1d809685af01f4273800f01aa11f41e2834b05ae0c7423e84d31da600f441b81b1012e2ce4211c5090f41025e04b88b50846298a16bc07d09ce035401783c50696043cbeb8219087e0f141a58219089223942048dd32b1909fe05283c50aca02cc301860d0c2e0d2c00d827f05b60b54018875b00fa0354273800f05ae2224269c8e507f6110a13fc0a50696313c9d581cb0696006c11780a5078a02cc06a843703ed082e1e2834b05c2635a052c0b30c2e180c3068613014a0d2c00d827f00c21ff46f2816104161dd423e84fb09a62afc5678add0c9230fa269ce070d9e3c5452f86731a322b2a230c7bf1bbd0b5e23f8041096220ba13fc34b1ede029400d834b05ae0584070807d01661834301861308c21274269827f25ee10846a085a10b821974535427f8aca0d2c1708775281209fc9d5800d2d45134e16b81610166180c306861300a22174170877509a5118616b816101661834301861308c2014427684d305c213aa276c77509d713ec2f48ab11a962aca269c5db083d1186301860d0c26185c1a5846103ce134c170940889a74bdc2108d410b421704363903285af02cc301860d0c26185c1a5801b05ae127426b84d30ffa13ac170940903ce11844748d7b083d11862308acd1b122b1a230c461157a2c1465b8ae688c3118439f86dc89d713b402892f7084235042d085c120661974abf4461980a1b7216bc0f10166159427582d7007e180c30686130c2e006c2304565814a0d2c04381831bc913ae1a58f6f003600ec05986030c1a184c30b84618aca107c2b282b705c213b4585805125ee10846a085a10b8611942e084eb294619742b696c31095107e1a5801b083e08ba16bc0b30c06183430986170696006c230807d00821ff421982d505ae15963ba847d09d90b5e064822f274e0b5c2c888730a7a13aa16bc2d709d91186059861708c2159423e80410bb7029400d834b01c20b5421b831b2755159605986030c1a184c2b2876f0eea13b22b2c01b06961af405986030c1a184c13f861b09d909fe1a5801b19c209fc018446180360d2c35e80b30c06183430980d50ffa10cc23084ed0eea09fa276c4fb0d7e17a477544618c26180c064860d0c2e006c23e827f05af0b5c31e427f80361644275847f001d02ce052834b0036039c6298869132a0184045807d02c205f4059827f0be21af435a84610aca17fc23e84ec8acb176c276d2b109da42c429c8ce100611186052801b0696039c03e827f132a05f42f886bd0d6a02cc0b0808b00c2314c00784610c7a176c052899500360d2c073807d18a621a404580b304fe17c40be86bd0d6a003c230863d02c2018495882a30c36075401885910ac91ad6bc485f28be309fc052949d04fe21a42f886b505b62d2c01846b5814a006c629834b01ce022c2ff847d00fa)) (q (ReplayFast.packedGroup 6 0x14434a8a8514f220243a28845117e1b14451469580a2460c5298a47095b2fac3408f2f1b01051e3ed87d317f21eac0a3818d960212b453f41478fb6020c5fc87ab028e01440c68a852b562c220c6c809117e22144184147949e638c5824083828e1f6c3e9915117f2274c34a80510f56356c0078101010619042e786710db606341c388a517d62c2234ac7ab160229fc8c188a5149a0e1c46244ada30629320a3cb911e8a01443ed87d30d862fe4312915102261eac7ab8e87028e2b3c5688acd14ea1d1440488bf25d6097485b889a828f1eac3e987db22a2044c0288bf91e8a2e446708f570d8618940a38a68836724d408641478b4206cc5428b0904ba42dc086874516b227644e284ad25d61a540a385e1301a1cba256d03319da12b4397c72f321d06ce2d08be70e8a20245df8beb036621144238149053624d449c89c319062edc2be82c1094e0e340f74ce1972201443ed87d317f2454408987ab19c23d5e5808b03157629fc45288a3072e19946418d8715963cec79a8d9912692e468a897b10d322e4432085131db533863ed87d300a23d143618bf90c4a454408987ab19c23a1e55e8a73157e2b045888809108a228c85b952299c31eac3e987db22a2044c0288bf91e8a338272ed29b01020c7a670ce5d14d629b453488090e8a338445f90c304ba42dc39b9109118139765408a83150a1d1440488bf19c2430c452825d0e6e60bc4604d5b97223d145d7c05111112e467a2847d0fbe2fe402891510fba1f6c3e987ab2f621a64bbd94210f3a19040208833025a04a4a0c890322aa356c6dc8e5d03a62ebc2b686eb0bfa2e4272ec1af172e0abca4b8e5c9b730734bab4d5ba832240ca4a86010dd615b42cc8baf069638fa5d7cbaf2b925bec6dc8d5b143e2024a434b91801a2e4472094f103623a1cae496571aea3b5c67b961e93a7144c24489d29e8f2b3c8198abe9e8b3d143ef87dd10661ddc0564f458c8219c402887d32f292fe679e968922a21eac4528103070e2fe40ae951b2b0a01027a0c79d19e20e1279ec7db14d53cee2d08be69e73062430986ea89cf17f42734f278e9a28c278ac6771d3d3c4e43f85c08b6f21ec45185b70e1d3bbe2eb86c30ce63bbcabc4ef5854a52920e4cb710391316e08f81270d9d178e55495690d86175c05a8d2915b2014458195790d86175c63a85e30b5a3074ae38b71028a35aa3cfc6ed0de61a9c2cc434f910a0d3c0c493bb0f3e316a777c05115b13bae0d481f29dc7001cc294edd87ee110a768c9a3135a25d449a890d00520a3433c85b120bd3ade7f68aea9bc71dcc1a6922711f60b8430582eb007e61f26e4c16f0da519ae3bb866b2221357eae889a915e6357c5804c4593fe28e41958a56906329844188a5c86d30da40564b3d805a368c87d48ef82660a0c18d83ce86d323bc1b48b3d2fb2223e44785ce967b23bc59e836891df22146e48c4511de2b8c0288afd0126591c5644dc9910a3724049805116063114477991a9b93311444785cb08ca53fc0818dc914c61eb49db4dc989222f1ca9f4c45815a378c459860f28de31146e442af855e07d2754cd8515253a6e0c086a50dd93a5e9448a98843f087c50c4e898f8e45ba743c9fd1432407c500482d905a56b2742c0fb07093a0e5708ae30f5a2b92733ca4d1cce292273cd4c70dd939d607d8e3706fe05642f94d798c9235e2739ca5d0b52297a738ced514a9324e45998ed0b9d23b601e803b107123265178a232a7a289a049cc9317f623b44598d6d079251fc94187d530d6220c35a8093230e173c30388c8812735d44d48883110a024c738405f80be003a738c5f1110139ae1fd84449cd32a141768a52919329b444188851da65a2c4644e67947e31bc52049bf8a9a08ec4bd89bf00721a3417b4e65831223fc2244e618ece5a4a72fc2d907f2111a72cc4890e51395e0c486130de50e36380888103421cd21c5c3dd07be0e2c1c64e5591ee22e2721ca431dde19f40288a529c83003490e46e18dc22a1a719c721090e00c2712c8831605059e96a83cd178e4902040c081001d01e6353807881871d848ef40c1865e030c0608167308513ee27d831c9c0f1f4c7a04e058886112415282e480f31aa4020404581860314022807890af215c42a86f302a21ba26f6d421040137ae910830f24520c4c178839d22c1134e19481bf0e861bd4680871324420c3c297846f10fe134a5eac07106661f0c6f585c3184221fc5ea4deb80e20ccc914870d09b20c4c09391609ba71cf4405985d108937169028aca968f00f45a3446d921e11b45ac4dc390464c245364db9ab562a126d4c7a30ac61e9a6cfc39f260526f608a837e8a87047c79241fb8e7a48b43e181fa82ab0e0c1be8155080d148629097a90d9a03dc2a189bc9b2f181ca5585cf202a5c3a6c0c6831b01363e12983829b0f207c1f388c084174d1c045820b1729347e47f942c90c3123c430414d829a1baa68dc7230e42076c24880309a131ba494088af0a761fda679c28503bd33864238a66996f2a8c33b8aae99672bd4570867715a932a60ad92ba99030fd41be42aba8560aacadd42198432112263cc80315fd31ae19f8ec1172a641a634c53d0ba5316601691432729315e03f953a9887194c5604c0fa38e2b025f8c7d70b2621ba5f1d47107ea11125eac1271f310bae3b9860f003e) (q (ReplayFast.packedGroup 6 0x44d406b802f0a7a558a06bd13501ae22d4308877111f222742ca91330dd203740bf81851d9a24a4020845d188e1fd424c513591f216543088771113a22d48a380dd0de5035e45a86110ee223e444e8595226a174406b9146a26b23e43b88885116a184444e8595226a24a406b8f30a2e300fc01d86c0a26b44d401f8567297922d62ca88f90ee2184400e8885116945b604e809b165136864d2847a8ec30cd4009876102e215ec0628da100c2327a8b2c3e502ca5332712ce25110654da8b1c801154d3896b588e24a2bf299c6888a64a2bb11bc389515b8102017a5b9cb732b0a60b25b9c10916e5453601f93b2a15f0e9485791188bc7178c5725137878a44be080831c9a170f8c68550ef9f7624d48dc90eea25704544f44b758ce619f45ba50d380ee0004869511b89fa18c2586d2b5161943e687c9113978e02341e6927ea1f3444c87c95e2a227174c87cc49121f5231660d88c5178d3cb63398f2d1a4543a63e18b42a1cb00bc3f79396a1a3196449650b1901a5dca84bca5f201b194c52d500185665a42449c893147117e6505807115650d4680f8a3c86930d2475e8a6314ca0d444418a6d0bf2181c9138a1d0e86007485890008bf323ec2fc87410e86296450e860b30ad17e637b85f9143a489c6f188850c161ffcb368a5c8bf340342fc8a58a01b182c8dd8343201a28e21a8ca6314ca1bdc1a48ebd212e0d4450e90d10bf2296430590dba1ea1c3a2fcca610dee17e43878cad1146297441884690cc64d3449550d1803a43422fcc70f08ca17e2868c8851106297453690b1902632ec687849d125229621a8c351212e298c75e90b0a18b23e4303889ca163295c5978a392676299284bd0970e76299485888830c162214536889d14ba23e485cc813216b32e453050b194c61d0452c509794c6427c1a8c34725a10d2675e8a6314ca425c1a49887110a0d4484fc74314390d26c438a5706922cbc99d8a3886930d245978a38a12f299453186f714b21d04441888514da58bc52e48798ee216543088879113a4fb445a508f8b521a2404e85dea0eb194c2195073896a13ba70cc3e51c3141c633188a6853b1cd414e8730a0db0f94b42506b80ba444262dd7ed26a2316c3418f6f126a198c4e1989298b7366c78086d2827319cc32688a704e616a42ef8c5b0d9e22043198139009e320c1b294daa0bf23fc170905ea0cf1ef46618bad221232ea82fc59527e9387632c8e1ca0ab4f5441585950efe21c2822c58d2089216e0c088ff10b6164c5f1504d87ea04241bf4ff19fe213f2822c8e92e5540d64388e49107140ae309926ca04b1a4498c501380f22372735c1811cd5402e36686cf0a562d6a7f9c80b107a41b46534fed91862dc449a814120493f8602590969c47307440e91ca8a53009c298852908da3e847114fdf88ea1d5c43d871318f606fc0e081b91e3e247c64185310a56171c2678071002905de8fa81769f9320745dd4fbb8d1a0f944614fb58dea22049278fa385fa22927cdc18911fe2dba77acccb0b7e3f748b14d49828a230a5a0c7611ac12a063248d488e7b181c913988700420d3a2cfc1b91dea441a146c88314fa167c4438a751f36014453b85a909821b0c14681671aea3612146ca7d14fe200453d87ad15021d44afc88450e7a149c0828b8d108e15f45a0828c9f3b1dd46bd4f9b9bde35d40288f5114ed167e44388831502014453b8a7d14ea16a49208f9b0b3e1f946ba8f1914f53e6e4418a811bde167a7ccce4f1dd13e4ead095f28ea715543a94f918af625bc42692eb0ea70a4c49a41bd8ea61f0c0de8fd29f1f14240214df188f637c42bf40358b4618cc318884901ee00d427e4f7b8cce23327bcc66530f6337a590d3151642320cc428f75a37223027b7d1b52fda2d127b6c7c30736070488c8b429b330f946cc4f6b90223da61f188c09ebb118453f4f57a3ea05ca7a2c68323ea1b3a219c43323c13cf6178806b061d3bd643d887f1ed911b67f787110e1e06e42364e87a2a2346a73cc8010dc5395e4758e569c8306043774dd38c12173c80a8bc48987130c2df41fb804e07ea036c89f00d9367e37a8dd286a308441a84d4f85f23f7a68bc8271a9d2de60288d168e7b1cf45bc4d8191163192455c65d115513de3a88f9282230cac6cf41058dfa13da042d42906d1003e042800e81ff03fc0074095820a003a03dc07b001d016e02d800e8087010c007400b80160252087c00b021d002600481109ab700240874cff866a45c2670c5db1519309e324979e981f168c8684bf9a2aa04bc73c4baf8b46194429385be95bb2b745748673159d2e4656f8ad915a62a8440492c294532b6456f8bed1585276645f90cd184d24ee09881291b1d226e03091e0912f303c54d44bf801a12fa041c88301051cbe098812f064506be0e981ae8107020c3e9888514da297c2ffd0e10d0e29720a3ca2b0cee28a2080c4491dea110a041d1510106051c08085ff308e023438f88970b9d01b603697828d2b0f6c221406da5e201b454441018f561f4c8a880830fb6051c79e847d0fbe1f745d7872f0d8a040424798468203014445283870d2a19c43208833020233fc191472f828e01443ed87d3010645443d588a5070e231472086950ce24b9c90846c5890624ea34ac8a321c2063646a8aea828f1f6c3e9808317f21eac0a3818d14d6) (ReplayFast.packedGroup 6 0x144307876d1566384c8c18531173e09c4498897b1c120674586c39505da0dbcb8b82971fd106762fc918300a2183c3b68ab3173e09c41ca88a71c260bb429885b50d8640f43168881033a1bfc0774ab3872a229c44f832d06663384501860916192a3619488808e7b45545e445f980ba29a430782d7072a17e439e8a6700a2297c1ca91b1114e384c17691830a62246c4a3830d126225ec8f190d3200e24b45cf889d1102067437f891290572aec3df8ab68e7b23ac17c83271dae1cf403c83f905aa111c0c4971a8e7b23ac028971b14be2d4c382d1e314b517e616b83951c12299a1bdc3952306229c32c873c85af183c028839505da20ec8c188a70f5614c41bd85f90f0a1ef475e876d10562e7c1868e130d6200a44f68a8d05ae0bb43828ab30b7201ac84542d78f7a14c416b87050b722aca546c60f23061eac1bd85f90f0a3af43b68a8d1057239c17c83271dae0b843b4904510e220ac02083fb24252a368c185b50f7a0e5445385310d862e7c709903d0e7b1ac4382c531072a0bb4382889d11010dee3b6837b1a2e0e5445391830a6220ec176832d1102384c85792691b0a49aa1bdcd17072a229c8c185310f56183c473805105da2a344408d730e0a2a4c3d182330e7a0dec1b6473d85da0e5430791830f56345c02e8d73114e14c40288a8d11021c1454987a1113e33843539257162e4c7a382c7050f7a1cf26b9c8231d51345e0288d17151a16a44438a8a9a2f0e5445391830a62183c361805100ba0bb468b8bc9065a321c1868e1304e216e46b94d178b6a221c30786c300a2017468b8395114e460c298832d190e384c1388d73a07a22744964d1795b616a45664c458b0e20a49f2885093e35b044ebc6f5158d02be47388dd015e4fc23b6c05d14d117e64eb8a650c1e239c02888bb00ba0e5417688230f4213cc3b68887019e404c4f886710d4e4f5416c832724ae1b5c82a830d0b960d2c36385f9110218c437a8ad78ca62ada4f8c82311ce033c80994fb1cbd275e30788e705f227c44eb8a6493e3183c47389f107f60fe40208079015f41142c680ae945311742b549f18c1e239c4f8858711ba20a4020872311ce06048fc49f18c1e239c35186a700f220ac9ea82d90b2a1b5c438873b0e52183c028846524ae1e8456b8ac9154e16a48e149d790461e8c4ef89298ed24aa247ec56124ae1ca239ecf8b0f1a1cf244ec62d1d720664b8b48938af63882307c60f0ff91db61ed906130811cf607783728c1f0e541a8cbbd14c10d3e1ca82ed065a321c93489f0865309c4a5d86288403124473d405da73a0e5417689d700ba181c6f9805d0652275c30788bb113e50f430388fd064e2274200876d00420d3c10043298c1e275c02e860706520be454a91830f7e1eac548901506a2407c3b68723188a0734494435185f22e7c0d887230eda0d42307c32914ae01744eb8607072a0bb4913873d04020c34030877684030be44498a1c80bb298451491830f5601743b28f77145201741ca91830f56275c1768d690622018420082f90ba6173c248860f188a1d9447d8e7b05c2019a02eca63072a2ef452f91831d7a0e543d58a2913ae0bb41ae843d1e520c4403085d31ae6173c02e860b092a428468b96d5005a00bc8dd8645040215a498d82551c793ca64eb8329036206fc3b9ca570ee62872514ca292e4e299a598c03301f128a61ca88a7230614c43d589d70b6a0bb45148ae115ca46c4033876d110a1c8c56281b10622049497c903c94530e5445d91830f56275c176835d177a298c033876d110a28a43be85d309221224598918d0e463a3c35d8f2896635a1c8c149d7815a297c8258a5a86532cbc19487071d7a1eac6084329865220ec63983e12b3a046c597853105da416c1ca8b31061a24c44f587cd13ae16e46c249d7965e0ca441d82ed07c2416c63985312b3a046c598893113d61f345cf98410f1a259c0cc81c503f200a44eb8f4998e60f84ace811b165e14c4176806711021b0c316866896634f0c6398b2f0f560ca4598832b05da0e544ff821114b6298c530860f208e297c3be85ce96630cac44f85b5278627fc1088702865331cc1f0959d02362cbc298984105da416c1ca8329008e24c44968c8312ce25ec4a2894f14ce2cc47a48d69065601dca0385b901f200cc0d288809e9306640e283e105f20d740fc8f492f250ca61868311065206645338931166246a23b9d2270ee60d34170860f0c165a9a3bec0610efa0c42314c70b0c513f8e2288fe2a40714bc29688a8a40346cc2e251ff9fba16fcc0d9160a3db118c02f51e59f3e01028efc74d146d477617f8f12a3b715cc33a86cca3ab06e438951cba40e017a8dec3f32ebe142cc39518da31a3f328ddc201019218f23fcc7212cf21fe27c8cf9119052f7e24785d3011a2f1c5ef88b8984f19e4613454b895e152c2a88630a3571bec94244f78ae6201427b51a992ce0712600cc011c19467e48d892d12aa244c22791b2818b047c09180c4a0cf1eec833510f8506443a8c6c1cd03ae4844018518795b219dc572424d94b627fc52f824d14b945de2c7848d09e145d6926803f24ad451e2e785cb01122ce4a36513588ca41a2766c593222d311e3948489001d24a65e285ce916b06045f145638f461e9c2b18514906f3acc41b46118d725ad206ece370081035e3b888f90b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x246c19489550001015602e804b23060e54453853100c609c41f382ed152e0f84c20959d0332046c498891b190627ac4ea808f110218b478f805503f23d22047c2710e161e343e6404b87ce023c0258063072a460c45382710a6203e4197984103320cf40fc81bf24d61e340319183072a229c29882711906067417682f906f622048448f1f11390cf68c18395114e14c40318271125a0bb4194834f00aa2202197c06323060e54453853104e2012c04780f91236263c4a3805d016a102c1768c6506520cf418688810b72639207cc05d07ce2bfc1ca889f05da0be41ae81130cc6046c7098ae706de0c9c47f818907b649da047c40b072a0bb445385f9011e198c08d8e1306de0f6c2f7408fa3060e54453853100c609c4176891b12aa023c03381f906520006440873d00aa00040cc836d06e60fa407c405580c6460c1388395114e14c4498897b125a259448d895505da071464a823d00aa03e4019814113d9023e0319183072a229c2988271190617e402582ed05f21b0c47f818904ce0ca419788811dae2dbc1ed98412b3a06643168f1f2079012e3da876d00ce07e4025873d072a227c453869d0b6a019c0fc91830a62018c13882ed14162b4c1998e17200e246c496885112aa259464a808e809701748c187ab00c606c423e87230095023e0e29197011d012e312876d072a1ed4453918300c63af43c2804b2a961c3448c865d1842283248cc395140e0ccc803885080971ed48c18ebd0f0a18943b6806703f20e54453853100c609c417685b52e360c34709891b12620ca44a3897b1102434c0258851a3060e54453853100c609c41f382ed0666385c48d8931207a49ac4aa897b037208f48cb80f88f6b017453486c3072a229c133971b0efb384c197c2ed00c60e5445391830a620ca444082710d860c342dc873d2079099e031918304e20e54453853107ce0bb45ee8d81066256741868e1324d60cbc2dc82668e7b018c8c18271072a229c298834f21a10c460c481a484cf18b481e41a58b1a392443b8e4b10a1018e1f38395114e460c29882ed0622018c383812504ce49ac0d28d84865f460c02e82ed110231943c6984084cf0bb41ca8311114e04948c18d69033a0174133905b06e60504023873d0ca6567c07c8953131a1df458383e1065d1df61768395114e416c39e865d07b617e46b48c870bdf0be42f78ed68e7b0bb41ca83112306099c1b9804720b605041ed88a7024a17e46b482f90eda321c1998ed700ee25044a780f9177a17be5308a571f365c6a197cc650679069603182ed072a0c444538125230614c43d580611ad201741ae85b9009606943de826720b60dcc0a080ed0c5a03e44a9894f128a274403b8669016a0ccc19786c315f22af456d8a3313a611f48118fcd181a19040e686210bde017a0d2c04b0b720494298891b128e1cf2031c2ed072a0c4445381251ad2017403185b90096069439ec077066629a20d2c395114e460c298819d05da25044a3894f12364434133905b15ea0dcc1f4862d01f1018e17683950622229c09291830a6235a402e8881034a0ccc0318af122e65ef20d2c2ed1102460c75e8785072a0c4445381250a620f9c0ce873d15ea49ac133905b06e6011c38086ff122e24644aa894712f606948f180768e7b0e544538125230614c4176910d220e246c4988955128e25ec869823d0ca61ed22fcca6707cf067402e839505da460c4538e09236214c42fc85b507ce189432c877d1ad20c440308b59123624c44a3897b21a60ccc5838ecf0e7a2b348c2905924091df61f38395033a20ec70491b1114e460c2988659126225ec586862d12ce0bb44408629034629b21f3c5f90b6a0e540ce88a7230614c48d882f90efa0f9c0fc83312112384c44ec6c320790f9e3be83e723061efc1ca88a7236238244bc477d86ba0be444f805d033a20ec8c187ab0f7e0e5445385f90b6a14c48d88e0905da2b6ca6c8af12b9210f45b5847d0e461c843be81b10922408c188918d024a246c498903d128e25ec36190d3016a179c31045f980ba2a340ce883b157a04344ba894f26262c1c2fc8395114e460c17681a3113a0c442dc806b0f6a22040d2836e951b17e40ce883b23061efc8d883951c12229c1f38a8d1582068c4bcc89d02365c5c5868199239a25e244ed1830f7e0e54453853123623824176891b12620ca44aa896712f622040e28b0d00aa2272546c3e723061efc1ca88a70a6246c470482ed26260434498894f12ea259c58687b5061a0cc40e28001113b0664bbe47b5a6260e54453918305da16e4035888101f2050444e43e7872a229c8c18531236238241768d6906220ccc092891b126224b44a3897b21a616e403591fb110106961f383e9034a1ed244ed8412b3a2cc40d245f9872a01740ce883b114e460c29891b11c120bb431291e30cb22f24560891b126224b44a3897b03460d3c6b483110666434a1a7c395114e19648c1853105da2274546419d872a227c17680510c1e0b5c2fc9183114e14c43b68ab3173e0c347098271123624c44aa896712f60674670834f1c122c340238d1701f218b444086290dfe407268bc03307be27b67f49840869f2b648f18aba833b014430782d70bf21db45598395114e384c8c18531173e09c401489ed125a1b0c2da903d033a2a541bd834f0f9906761ca85f9114e) (ReplayFast.packedGroup 6 0x4bc43186f3110245c42c680dd1ae9035e047834301a2299c47c80ad0c0e220c44283491c621f642e585cf011204cc09788630de644cc2c6885324ba27e43608e3d001a45c471b8254811f034453388f9110a023c06b8878811f17c41a180d114ce02b44428a5d110629b452c843d0e421c8c04784910912277c50e874f27ee158c3d1946107ce1b446f6443d94b217c40688a6711f202b41a4843d0d2a2fc409f80308d2b298c3a0888514ba129cc5a443d8c0e220c442802d0056172c2e78495214204cc095812f001a10f4592942f06fe2e7c0ae86ec8be3034453380ad110a29744418a6d0ee241ac52c8a5f1ce64c821a1c0d114ce02b4303888314da221452e8b37049a0d2471883430ee241ac52c8347a646297a1a1c0d114ce02b43038b37049a0d247188a6311f25f044428a5d218a2d741a388791d9a427c52c8031094e62d409f424d8eca08463fa8d1a81a302b444f888514ba220c536883b2c622fb4530860701a228e459b94ab03b64be452f877722221fcc7e690151d0e2d74143827b001e5f6444181552bae0df2068c0ad110629b44428a5d113e20ecb188bed14c2181c40482f901a2297c3bb91110fe6405424888c1117e19c4320890900b620cc09586b5048e1b4446f86b881a3220c536888525f22972056c88314da221452e80ad14be034497c8a6681a322144418a6d015a27a452c8a5d14be1a1c52d85f1068628e43958a63200608445308ffb11862dc434a80d0842302b412680d78422621c06b472b815a296c52f8653110a29744418a6d14be1a1c6618a652166607a1a1c9e914b222144418a6d015a297452f868714b6194c1a18a5717ae29543958a631cc24ae4ae080d713fe33ac530472b8686295c442888314da02b452d8a5f0be2297434ad0030d0e496c6618b711f7624fc4e090330dea1a1c329872b09564b1c88d434393d22964442888314da02b452e8a5f0d0e296c32985f106861a5453186f519d11a5647d87710686220c5368e6131322e5401888c32d5e04bc34a49e9910a29744418a6d015a297c34397fe83a3221452e889f0ffe220c53690b50c0e44442e79015092227a402d8833048e0744759955e80bb017451c4b9f88a61b043764b99875e3202036c06d11452dce73b8f1d145926ae5cc94328bab175445f493791d2397a48ec519240e0392445c8e900a20d041d78bcf07ee222c49b817d021e356c28c831e84eb0a8413a488b875e3b723c4cabb26f22ac2362cb711b3626aa2a1c00d285d09fe150843e81a3409461d40a38816247453080a30c1a180c52d8b9f14ba20c413f8a5f00a229b40e48a6b0d8a1e22051cb73123a01f41a0840b181a4d1c068827f14be3114631888b14c2014453680a314b602d453587031946229c7eb87ab063e01842e384650a5e1c84139883b0982298cbf18c5b23ea150a622c0510682222c53386c5120244ba362c341189e0c7404381b128ee298c66b8ec714c909fe48e8a61268e296c1a086490b46170463b8a6b00c2313a068cc0d0816060c3628a6b01a2299c7a98bfb117103461a086c514d6313c030891d14c230349a38a5b01a23b9c52f40d196e630341a086c514d60c740d88c4f01a2060c0288a6d188a51dc5318c0904fe410a622c88b08f91b160be8161123a2984606934714b60d0405a888b2d761b3c4188c4514ce31dc52f847d0d8931de9c791e08d8b4d1c48e8a6114b64b1453296bb06823464531929b0d89311636786d50a8e15b4260888b107641d452f8051014629b43418ca3114e4d04139857f1386271449a8b590516048c02085c7096a4e6a606d8d1173f0f14535891d070e1c0c453491d988a247447f8c0d0312184c6ec8b95173e50f4309818906820c740ed8dd9292931965f58a6c8d8b0c7c3628518988b247447f8a67181a308667d8a6c923b184c0c4891d24da299a48ec83b123a0d04309818900fa30845ca858f0de530865ee81011c0a110cb54815d0082156c379491d8c26062403e83410de224742c78b95225d3036309818911d61bb44758341031201e41fc8443172a163c72b4bdd88920a0470246a391d61a8c3764bc98d421a940204b9f831201f41a088f724da44da5b9c07d14392dbe0c4902a841718341054b318eba25ba58ec60911c6249496a97c10b9639fc89e83ce962f3b6c02f4b0d9c86291a569c73b0e422c2a559c2530496025407d850900612a3601d815494171efc57049ed8cca3ba24eacc771149274e2c68e4b0dd1263e2e9849122860c8a4c6c7750b2a35ec03c896d1052637a46bc2e111ad25e63b78b1c92331da484d48d78696502244ec8d71889217607f803090a3194c66f47b596fa51ba3c6c6091e620224a55477d869643523b6cc4d0ddd1cf62c988ff1cbe01e4377470b8ed2302a2fcc4810b9516e6bd587db0e42456429a90fa8aa7430c16343e7ae7232121bdd0a503d230142a984ae86db47a4367434f8682399219ec33f18590cbe8de832f0a161444a38904d00810cbe950885c84cf099c32c86571261099e45388a307461f24498419d85b600c208dcbf7006103e60818b72811f1c8c0e681d71b2d018eba387f480ab1194a29404b8c0a49b2000c19d14da000402a83950096229c17c97f71db2019c133877c80030e5402e804b114e07e40008b171c2500068c18395114e14c4031827105da)) (q (ReplayFast.packedGroup 6 0xccc0b68f7d05da3cd4a2a8b9f15dd11ce0d185d488632b9c57f8d4715b5068e23e832f285229dc9188c63081610c48328ec7116e044c3d581a315ce2bfcbd28aaa834711cc0d185e3149911ce5388a7f09a229e20d1c2ed03462aa45728a1315de465c9a883331b0e514ca2a893508e6320a0d1c1a30666283450284d190122cc20d1cf2f0346134422c8aa315c2211442397310aee37e2268cf2f232e2f9449a897f22de272c2a944319e0a2f0c6318b78828f318c9188f0708fa29dca1485e30ef20cbc00f8e99028e10c426881131d8d10c61e3843508624cba2f1ca47147e3fdc59844d18c4a51f4404840117d621143468cb3196e15dc49a97311905051e3128beb196634040a3447d9d3229b2197ca771d3248c4a148c63035a178c23e8aeb155e2b446a18d2908ca2b7c2e9808916720cbc2688f928bc7178c565447d98c606b45618beb1d3248c4a148ed32a9a11f44414ac3a4622b0ca6b8bea9587202438392310d2e202474c94292462318c96d8acd1a722b0c59887ab1f262de62858b78973f50a463187db110641943c083871786124483481b122b2073428485d300c22f1442f831294ef50a4631873b110613822eace9914da48c440485d4835b17ec0d685fb0e5e3a6491894292a9e17ec5e88e9924622e7c53f8a77150a351c53c41ad8e5e3a6491894292a9e5a041a58f07285222dc2e585cf086a2f0c24284910a6a2f143d39159035a1de41144be9896e36ea5e8cbd117563b1c6458bc297a33a649189088975702244334b9f9cfe5374763850b1785220e3ed87210922220a5bac133050e03425aec87d05de0bc47718712962f0cc48764b078eea164427848678696219a550c1f71faa4cca4fccacf158e2b2c2108461175527a62c584ee82a7052c0a980e892130e7c189911900c2340c38948fb900234143718fa7108e3b4488a427d845a09f411748f9b0ce404a46fd0b1223d22d6adf858d0b2622d402048d9901e2c9a447c92312710a96152987c910b00fc01d80c891072f0c83248799c16124463548538ea6320a3f9cbc31ca91f6646c8ca08f371fb4650463f8ce218fc769415d82ba4f5a3c1d2d70f051dde49889eb0fa11dce550867315451dc63d68a908ecb2fec45b474f8e523eb43934741801e173a397ce7f16711cae9f3805e8d773bbc5654695811657fa335c08b270d0fbe24883ee8c774564394460b926a2f42303cc1f0e4117c647787288b77022409a4523a11e0ce40b8926108360e2c20e443d91ee2fa21e8c3d1126910a63a28429085f202497588be8853336c3a28429177e052459388091a0a1b8c45288a3024e09942918b5888532024423828f1961100640490c3108d0d1e712834687df1f9c39243e783960cf21b4d29d2b090d36093903c86932c1ca888af4868f31e457c4343901a5c92175c0ab00bd0ae63de87bb19050aae5738acd2aae19cc0288ada84ef3b5c534425583a64402126cc3703b21fd439786ee83a316ec48940fbb0de1e8a06ec65318f9034659f8030816719c48704093a8c23aba047cebd114502165478b751515020e1ed969c80bb220c536805d14d6024c53388090106295404780851b4d023e4428a5d110629b452f868700ba29ac04990e081070174535809314ce221452e888314da023c04183bf01f1023e02e8a6b0126299c442888314da02cc047809306d22ce45bc40b380ba29ac0498a67110629b4442808f06d2142c056cdc10061023e52e8083a5f2297a02ec885011e2984418805d14be39cc32680dd011e29844428083015a03445338349110629b452e80b31aca3aba059c1d1015a03445338083069202cc52a824d04a20104129824b011e298402e8a5f0c9a03ec453838706fe0aac52b839f14720234924424d8f4e1ea47188dc31d0a5182059c08f14c2017452f864d010602b40688a67069222144188bd714ae02cc6f19227069a0b84413860b05d502ce4418a6d211210bc67e8eae80bb220c536808f14c2221452e8d65049a020c05680d114ce0d244418a6d011e221441887a30f42142c28980b300623ee413b82790496295402e83232112378c752405d94aa003c02e40b3815a03445338083069209343d085130f4607444418a6d011e22140598a5504aa06ac15c808d147242240fc8c110ee50ae62e985cf0c16428212ac02b04aa3b6c35d864081670fbc12980b32e1e2c5a126c1d1010602b40688a670692220c536808f110a20c43d58e3123761e6c1268a5502063d02126c883011e034453380ad25e2295c6f1842f2111074605680d114ce020c1a4882503a254cc15c84290a221f5c322863d1066040c59d85d31d5a182c006925c83a302b40688a6701060d24412808f14c2297c32681d11a261e820e8c08f14c2297c32688851ce620c406ec4f30c61020e44280d114ce02b44418a6d14ba100452c80dd14ca020c0e89533068d074606e8a650106034453380ad080229643b2808f110a29744418a6d18da0d1c0e892b9049a5cf4046842f111e558a0e8c0ad01a2299c06e8a65303e122424880831c0e220c047888523760d0c84489df14aa1e8c948946128e2504c0e84343a31a075c0e680b30c7600c4b87805e81bb023c530888514ba220c06bcccf14d9023e0688a67015a220c442860711f20d0c04780d70fea020c0318a650cd6173c37e8e730266) (q (ReplayFast.packedGroup 6 0x66c648844d065d1e2ea358bdf1ae91d8637e8a6488630144739876114d6238421888810dee509c531476194c229740288a5f106239cc160c64d0c6213d416040b980a2297c04e8a6500ba29a452c80b90d8618242fa89ff14ba39cc3a7883b0ec2423c37e8817200a1d2c2538735110206844fb89148ec302e42fa8a5d14b20274532805d14d21d2c687423591020bd411a474f817217d404e94ae8bab1bdc79940b980ba02e46934403aa16100a265d75116b110c6a6f94691ae90b063268ddf0f1604e204ec09d0c12183405cc5fb0575027602e809d0172349a102c64d19e902e604e8205143a17dc418805114ba29844ff8a5f00ba29a46918d4b211e2e9c0b6809b095602e474c8a57291605c44c382c114c6132c45b8cbd070e10c453344cb8dea0174534873f0f561f545cd8a67191e5f1a160c76116d502e65308a5d14d6344c6ef8a630f562daa04ec05d14d2181452c874b0bea29740288a5f013a29ac92088e309c61f6c9408d751aaa298a04ec5f514ba181452c84a713fe017453482050172522c52b80511ce6297c6968099013a0e345d3838b14c60b0451c839f00022cbc52a87ab0996133639481b12101132e2e484910912158c12582530baa00c2160c05d14d2295ca45860514b2081450e8c3114ce076416091210e5211942e484c90996086c05d838710862292160c7ab22a222940469148817329640288e7314ba27fc52f96c1211e2e9c6968671013623ac05c8e9914d6129c02e8a690e9628741c682c110f2298c1c5c6f5180a0a7448a42c180ba29a43a584a7071a23ac4ff805114be28e442f800114aa0fdc42d88dd14ce1ffc8d88c33309621f44858913121a0c3c70b89531906220c4f1420580ba29a41c58a63040a208c3e987a31a7629643b1888714ba129c16089ff0c42004c47384cd19d215b433880af29f10b064438a5d0716298c10287d31a7629640288a5f0c1234a453042058716298c0288a5f14ce081416087ab0fb629ac6ef8a610c1217d44ff8a5d1ce60174534908f14b2004c3af81f9094e2e9c6968fb3099a026c232874f0362354475d8f4d1082612a160c05114be0e2c5318a67040a296402e8a690ebe07e416086090bea27fc52e8781094e1c842328fb28583014452f838b14c6299c1028887057720c4674420580ba29a43af81f90c1a123c30285f713fe3afc5308a5d1062423c6918d4b02da026c3b0872903622e9c2558f4d0406081415d82c101763e223b0c7ab0fb61d666ef8a6a871707e40288a5f00ba29a43ac8cf314ce345c74c8a57162a1d8430686050bee27fc1ad8a6114ba20c47b181712152423c0b683870da60e2c7638a55116e00b43d5829919c628e414f8f6d1d891d866798a671a2e3a6452b805114be296465a87ab248229846948a5d0ec217ec4ff4cb580ba29a474c8a57058a1d6465a8d0114c228e447192809a2f33cc533805d14d21d640288a5f14d634643df864d14c2182430285f513fe296452e8e73002632ac2538ba71a5a42541c6916c99e7221c0288a5f14ba33cc3028d1318c6537c47084e314ae39c451c4d1394c229ac681cddf19f71f2437a813899e701447398cf313fe18244188ddc99e7296452e883b00ba29a43ac805114be02d431086c3211e33a434286f5094e0a744fb4ce980a239cc6ee4ce188d21c3a65fc47708de134cb988b4c996f173c2e5808909223a4a47dcd05020a13e447d4cb39b361b3445188a720a614aca2b4ca190f64c323daccbf0f6a45a2154d4630551321600191f69797228c453931504e614bc935483f907e42c4427c417027610720cbd30f0e6624b40cb91cc829f16342c988ff31d62e545e5814f030e300c42744d79c62518443790d709ae00c4282856a98f30e8cbdf4c7782ea1072351c60103121a8a42dc3f7202620a4020818110b61bba62dc2df17c53116a379064983f0d2c7264c1185c26352606c73f25ae475c5cd486591fe1da4170886525512fc689585ce9633198458c4bd1873e31cc4528b9f0cb20ae25cfcfbb21fa24d25c8ca4b00e228425bcc6870dea459cbf19835260218c42558ff096630b0c7444adf84a262fa56dc0410b1a1a84a894ad98016481a157ce67149507d60f981f5055e0ac47644ac380ea245c4a340e582c2039253bd0331e064f22522c67711862dc49a88633028230ea4e5c4652715220e023811701ed1b26367817120e91aee1cc8f34832704bc0c9423591021e443c982f309f213d411a8b48812b02541bf469788ee194466f45e39f762dc459345d581fe017a22fc45f0e411346364841c88fb1aec57244738f5e341431388a28863498420e4403926a0ae211bc3fb046d0f466b3883d18f50cbea29909519f211e41e889a281f303e419787db16721f8404684030ba612540068c6b19e50cbe9a480f883471a5c55141479d3248c4a148c632a9e3c1c3ed8b390fc23b040468c6b0856479cc3792a681f350a49188c6308fa068c1da80f90862318c9188a7708fa068c1da832f01f23a64a14954f1d8e41943d581131722051c5548ae5230e2bbc7be8c1d28a62e6c2328469037207042e98c83125a01844868eb905e23fb207cc0f91d8d0cbe52688b70f56178a0d1c47d2462318c0d1832f148e3fdc69c8a44865f318ca149231065e11f40d1843108e62aa45728a13230e29fc56c8bcd26a2) (ReplayFast.packedGroup 6 0x1e741e1924b0a2a4c1c6ba85d3001a07cc363898d0629141616c86a90ce222ec9ea96050b2a344c6ba85cb0d8e0c564f88880815f208c02887d31dae1e8418a88e70a0a24a405780cf2026158435493d524ae344c73640af90460c5428287d311b602ba282c31511ce208c3e987a11dae0144a7c858d24ae1414c41804107fe4c72282c31511ce208c3e98ed729f216343d080510b2614544438d1711ba19c436b8e7111761b1c6ee43159dde23f476b825110461f4c3d0831507fe01042ab88cf29f10c5602e8eef11fa2f2c76b88230fa64da43d08505110e158c76587290ece1da4010971f06fe0c541dc831b22d6217430c45639dde23f45e587b51dae208c3e993690f421414443805114be58cc29a856306fe01ec1c3805f01321dcc4538ec515d11dce77787b5110e014452f869d0eb63f942d48d251a5a1dca47eced710461f4c9b487a10a0a01441fb88e912522f3c067971f11f92f2e77787b5110e208c3e987a109e61c1c0288a5f11761e1441d8bf10d8e1a743188add1dda02145e585be97e3017476b88230fa63bbc9b487a10a0a1ed44438d3b1c4a188446785cb06fe2fc429a929c9ddf208c3e987a100a23b5c7778767110e297c778ca5914c234a452e4eef8fa61c8c8ba8eca9dd3014452f875b0b525bfc3268c7515453b8e3268a609dbb02147298bd71de13b5e3e996969da726a43c98a2f15da45e45254ab395661e8a768c07b00bd3b166918ace91f3239c47c4eb391ce1bba756d46117013aa619c8a189d1316fc2e0806f22c13a163d58a9b161228dc57e8bfb11622c0a73fc05d0d2a519a462c3bb11892cae5958aa88cf72cdc74341ab835619ea10cc219020139de7d4823a834f069c39c42259442089454946e18d9a1b3c2bd86e08a43113c290455d8ad215743754e71964a172a733c82d2391030e5138a9f01862b2a72fc56b00810a6694e82989caf377c4528a47073e2a3a4c1d0fd0bc505a60b483e50831251e27c84f51691245e41d81c1037206fc6a985a31d7216bc2d88983121e245c4a38e57150a2a6c1c49361061a05c40b780769caf19dc5e688bf103a178c82c8a6e9a8f351c2e74e55a52a0552726c32d23011f3e79b87cf23a605bc4f583e507c640b401c4807900e5c9246fc2c50e8a5e1c20e884f02de3b1446f4c158af618724c7c5d3131e124438f90fa90bb3b2460a87d317c22172725c7451016501271cc6cd0bba15148054dd9873e0cb463988a50cc619843de900f16b238641f18dd89c4b1f4c3d18d3b0f424fa4a7c4e13a28a0bc4a004dc9a2ce40ba226c73f0dea0cb4a2a8c0d03820bc445e8713121e1134603466d9c721da4872457f8afe1b346e4866c9c1724d47058d9b130e320a705d88f1c134d04c7d441587c249bc20a895116b209848284e0787c249c47a54c3d8bee30f26d0cda1164d37b625a80409bc73f9c1b68017082a0822470c8b7070e4c7a3dac82311c21f543da477784e2373464187770dea06e478f88809bb3206c3408b269037206c45f4dc39d8a409a6e0c76f012d36ee39987370dfe12ba600c4750dea1cfc2bd8cd328a606fc0e081b91802133c5ea8f7327b5369e64187b11f790b1eba882c6994f0a6c61d49e58cc23c9436a49918f424fa443948ab874a1f1c45543a99016329a08fc2731322270c4f283a9004a048c08f8da70f9936c61d78323063e0cfc0ef4da78b8e11d41b64d978f7a5d726c0d10b1edd35ee1968023073a3734039831310fe0bbc17885c30b8211d42338121121a10744b082c5038935ce404887d05de0bc47b584ed0e6114a61968f6d08ea3f7c6b885c30b7e01ac29499029acf1dbc3904d65a24e01cc3868dea9aab0f946144d51b212170a296cccb2442170c296846f1906244c1788dcc97c32f8494e4d3f8bea52aa5a0c809230a129c95746c5817a1d2c71045cd858a3e840df8d3f168112560168609011217348a384948bf317e436247418bf21d025bad2d5248218145ba85ce9a8f451c5e24997ae621d147f587ad19221e444238d9f212a265c8d24563b116158a6a1c8ff1b621fca385c2e10e15349e42e837c9a2f16543b3886e97671d34a8486fd1c462eb466181491875217642e87a0956714143d0485d86fe1416128824b15660104282942310b9067647b8bc3176611040c3819c9a2723fc2c6859300822e542c383f905b25e32165c2e1067e1102136c26d059533ce3e48b58997b031483840d1805e0344b2185ca97a72f4c3a04cb58636173a647c1890c1243ac9e6473d8e7a2e520d9cf2f03652fe604588a5070e57fa5f3d0bd22162f7e8cb8ad58dea388c7b7499f85c239924afc1232345254e425884704e214ac5ac490b92fe0b2242dc19b2121136e80284da9087404c7358f2090832b540288af4902f2f9c7bc8b448f172afc6398a88841f19c41078ed28ec300b42fa8bf88d8b172c2e7848b2e21148e1f58c3b133e40b44af8f5688633d1436242238f561fd46ef82230112060c9458a5e8173027405c860d0c0a17dc197c83114c229942188a6700a239cc52e8a5f14ca0cbc6fd8a6a865f299c4ff805d14d2014452f908f14ca22ec19788e514ae522c0b88ceb0c9e192c6c886d324c2148c20d841d070e22dc3d5899d100e0a5c371432f94ce0174534805114be352c69184c114ca16d43b088810f16298c6f08cd709ee)))) (q (q (ReplayFast.packedGroup 6 0x1cfc37a88a719be22041c783a3074211bc23b8c831762253c4db84fd00a503de3648f170cea2db445385bf07460e8423b84331e02355a04ec05d00a21a7452f883b15ce2c1415586c91579014e31886370286014a019c151006658cc04e85ca806701744438151059e02c406780af1046014441d803301ee03ec5828a4f1d9e31ca07dc05114be1e14a2c856306ba4da402180fb03e62ba45798acf15ba586436786f50b5218c4319871302de14820f9c40b1cae229c63995e71486291c72383fa81f7102c0288a5f0f0a1d6c0f98ba7041a147a07bc03300a2297c05780b1059e033c44385b502a2102c41188bb107603ec1338a6b01ee1d6c0f98ba7041903de63980f684cf017426b8ae681f70174019805101620b3c067840b01f62c14bbc8ecf114d03ee019805114be02bc05882cf019e221c0a8840b104620ec07d875b0b522e9c0f9820d15d22b74258420d80a2297c2d488bb0f0a196432b8e7d0a1e443439f86f5220e4da44968c830086244c4f780ba83e729443268a4681f700cc0288a5f01620b3c067888702a2208c07d801b0c1a1e843ba81f30a6a2c1a0f9c515284a27a207dc1f318e6290c5238d29147d00ce0288a5f015e02c416780cf110e0544411883b006603ec106808b31a21a549b9940f070e06c413388a703e760840f9426780a23ba42e98f1708ca2ee2106c05114be208c05882cf015e033c0a88887107603ec17c85b5117603dc7718a6a81ef03dc5748add041903de3c2826715c22b14506873f0dea16a44538bd711460e8c1d08a790f92320c5d8908f26d2253c4db89ef008603dc05d84fd0c6d099e1338ac713ae282439f833902e233ac45398650cf219d41d183a1125a320c36a8945126a3c0402284df898a0a72133c67319d6340c50740fb80ba2b9c56684df00ba2b9cc688d29155500ce02e805114be16d40198ae7160a2bc456682ab14663b3c07d826722ae3e1c30784ab1a95183e49689a70b5248bc63a84792085099e3e48dde81f716a480b86328067014452f88bb0f0a516407d875b0b522e9c28f864d0cb2195c73e8a2b0dea0cdc82b888104ce24b44f980bb00660bd4021936914f102ee25580bb309500ce4899235214a00cc410451f974e16a45748af3146a193c3258d4b1a461bd419b84ab1102013c91a892b028a4b5c79b40fba8b2014452f80fb15d22bcc5678add146a1b3c37a85a91a962ec469197a90d9a0cdc0b786310c6612ac026851f246903ee02e840b00a2297c453838701f6183c9b4800f2ec9183e2058e531dba183a07dc0fb1cfd183e6758a1717ae28022b1c40b0a1e2a0c5798a351daa2942287c05114be27745de8a790c1e291a26fc05d09af2c147678a15055633aa0a8c05114be02c416780cf0f5605441278a6a85af173c2e985f724b9093e9788ddf14f105460a880b11c621f5c3d582cf019e02bc0288a5f14d6102c4518e570d3a39f404686f50e7e1dec38841f395d2352c567415180ba0b3c58287ab0162014476788a2819f0b3c52b82d702a20d7405780b11046014452f883b110e0fdc12780cf0ce2135c5288a490c9a377c6cd81f3114d135e764805114be12c42d48acf0eb6229c45183870f56349a258c4b115e62b1c73e8ddf1b362684318852518ea2e9c78086cc89631bd45358a5d0937377c1fdc7c902710b5e0588a60849f208c5c083f71d9202bc5e78db1156604ac7184151816229840a88a5483e71f24a2b4151910e014473980b1110e29ac418882300a2297c326863319422ef41b2888081770a7441040b183e6295c05d8a6b104602c447c8a55015e239c80981f300a20b5c5eb92f11472425ca71809d2f822cdc1228ecd006102ee473932a8163017453480af0142221c52e883b015e239c0f983db0162574c99580bb00a2297c12783fb02a2181452d865314d5054602e805114be16a42ca88e70de61ba488b8151296a01e40978f9d298a0d6c3d58a630936491c19243fb8b2a239c30986f30dd2061403c8e31298902ee44380ba849f137c53540bb80a2297c127805d017602d45318a6914ae1afc7398a5514b2297437a8419094e3ccc6ee8d2d1b1204f417a868523de35aa127c05d00a2297c05d80b52dc229ac83a97c114b502ee05d80cb80ba523453440bb80ba032c52e8a6314d2295c35f8a5513fe296437a940f0832129c6ee8f331a5a04f405d8d8923561a1417a838b19563d32065c87f0b522b3c53a8a8b071e229c316836e816301740f9882311ce221c057803d0d4e16348a586e90dde02c4065818b0c3e505c01685d32866428451440cb9046239c35381f32296061406580d51d6238c47578ab30a1e017a058c03d0c2602c40c59859282e24ec02f850f096215aa0f9c8e703e60fec46d93f1049e16343748d1f09ad141602e8a68893735d418acd5314c5093e02e831503e64fc42c6882311ce236c057877f049e21ba18ac1f327e2163446d82e1208a093e68f8e3083e7017405788e71046221c06788f9202619c4a7d86a70d520b6449b844503e61ea43d08eaf049e0f0c925812d1aea0c542828359131a126c04e85ce8a0b2dbc798849a862b017445d85d30d8e0c541ac8b6f097a118c02f80991102177c4eb431591ce0d2c4c680b1097a47b20f9c8e71046404c06794fb05b21114353867111f202bc44380511176495c2828e310fae) (ReplayFast.packedGroup 6 0x9da120c5d70d8602644188ce483fb1d243a2852081830be4205801906560304864908903fa09045368e9f2afe10a423e42418f56090430c967684835ac44608e9f08fa052437e874516aa388c65340c180320cac20590c9018207f6a4f8afc81830304409824081831bf417c908907562bac51b8b0315a22864725874d214a1d6cc2588472a1245b40fe80c087571bf466196b50dc61e440a482970a9a30ea195c4d7219229b485c826681af143c459401981ae21843fc939116d62f1cb87844b091e1dbc39381b11636018482790c903f20cac51c84c1061e0bbc178890f12420064212432b81ae21843fc939116d62f1cb87844b0226123c3b7872703621eac58d80611f02432444f840b2caa1dcc189830f10fa0bb417782f11226264c1d582651ca62bf4120879281af3e0482787f90ede123c58d90c901ae0174b2a832b14a629345868bea865737c41998a1914262fb450640d79f02413c3fc876f091e2c6c86484d71472050c1338a610656147cb2a80d68ee7292c3b98a528ff33e048278979272204546e790c914da1dbc2478b6b0ff214dc31f8e9e9ca7083c74f4df184ce0ccc5044dcf81722f0225ccf5114e90906a9b8b02829b2f2425c8599008205342f941af801e2cdc0d7824129550cd64868b1283ff00dc37e85510a9a32ec39c8799224a067c1c783e103de0cd40ff84169b07256c3204d7387c630a26add2851949355e5b890ee9a9313bc2b392b09a6333b41fd4d2f80022952385c8ff0e150ab616c82ad10e934ae084869f0c81349e2c6869b0ddd347e9c28040981716546984be38ed223fc170818118162f8a684cb950b26544a681cc9314d5319e47f82df05b200c403c8c669927324c52a42019a761da417082010e4133e618f832303b20d6a655c7691af932863b4903510e20acc156837c88bf22eca35850f2fce1da46be864112b6117c2654c93800228e2640c8bf18bb19c43204bf7846646625f8c2971ced2f2e244872096f714745bd8faa977362145d64baf92b619125d5cd3714a92e961dd8b85863e0c740488af8959b099c5308acd14d92dee119946f06f92c4e3d987b119052c4633b8cb29617326c97e4b07a6460fea582c4f309952bfe087898d0a312be61c1958503551d0e593898b0dee2e14646800508aa32ec39c874312292bc635786ab0081233632f88cc95cf132cb78864495bb24f46b7979d0c812b4e49e853521425ca432090fb1d8604b46bb4acd999e135a55ec60d17ed2ace5f788850c812a3675c892c8ee32a543b88a928ec72a34565471b8e3628c43b18aa8951b2b243d78ace8c732b243d68ac68c6f2c8c55d43719d7a4bc21b7c64b15190dae43f887d0f2e0dac31b4261895e26c44da890f03da24fa0b1c3df01e60dc41b784170832098411c887f05ea058c09e89470c712aae37e91ef2a0d205637e881517752a5e32985a32619277e39087290ede277a546c64f24c129de42f8f9b04ed29a69f3804094bf09dc47583f905aa293e193917b10bd0b062d482c094672c4c2824a298a8e463c5d78c28942f211c295884a942b1a446a48d9c925719cc49545538e8e35ca166c553059907ee01181fa86f71d0c1bd49f185de2dea4f7cdef1a111e063c08dce80a721fc02946638cc63e1a0e4c67d0391186e2d1861a93d300bc6c146c1a6d22aca214c7af0851189631286c080131894004498d8c4a356a087c625021d145631285148a37189428d46b78c4a1ada322c64514bd19063208a5e92b7583c52f49379db6297a286c50d14bd03f607e8a5e8207040c52f41098212297a283c50714bd1abe3578a5e8d3f1a7c52f469b8d36297a34cc69914bd14462888a5e8d571aac52f45038a06297a289c51314bd142e2858a5e9257192453b40358ca600d21bdc00506f521263298848884b032c2124907913e5472482d7b731cd240e3268bd68d770e5c35d431191fe0c42480c32b22c90cb61968f6c91fb23cc6494213842612c247ccd2b0161046e302811a84d71da413545278a4e37c246dc33b18b917be19685ee919f320454640a58ede0292444c60d17552176474898c904700ec8a6482191d639aa406c76f3075038e30480e28c5309c431447df8fbe5cf23dac4c1281d1ea65d281508f03522426b477f962205423bdc4831ffd18f667a8c250cc619848d88b7123ea40a2265c63d14bd05ce2bd817312b2256c4918015286a133c7928cf9101a132a323c64714bd1de68e28a5e8ee7290c6678a468eb71d1439946d7811a0b5a364d2071da1017602e96e084ef017413b46ad80ba1ab21a4c05d06910aae02e82aa8d53017456944e180ba1382353c05d1a5d1a7602e97f28d2b0174a92462d80ba5a92311c05d2b9d188602e94668c3f0174aa1461980ba553a307c05d0c310d6e02e835a8ac70174481452180ba28ca28fc05d152d143e02e890689af017457c435780ba0d5a1aac05d06a90d6602e83588963017457f449b80ba2402219c05d12090fee02e8aaa859f0174310426780ba2b32106c05d0c3d07ce02e862282a3017455e414380ba285207dc05d111103de02e8780819f01743bc40b180ba2bc2057c05d0efd027602e8b0a80ab01542e540519c322dc449a40338f0a02bc05882cf019e221c019809d11761b1c028869d14be20ec53580f7156a2ac46fe849b156d03de07b8ae1158a)) (q (ReplayFast.packedGroup 6 0x127405384e8827b05740ad850510be07c4533805d001605f40c18a6d10120864a1e8a63027a09f452d413d8a0a217c0f8807b14c20574533805d001605f40c1815b14da202410c8a630dea1d142eb8a39027a1c4ca29865f060e06e42b28f1f0b8509060ae815b0a0a217c13b81f100f62984533805d001605f40c18a6d101208645318603003612d412084e9276a156c2f980c723a2296c6eb84ca848305740ad850510be07c4533805d001605f40c18a6d10120864a1e8a6308ca090413ec1ad1bc2514a120c05d0a0a217c005818300f629840ad8a6d03e20574533817d10120864120803104be150453186f50e8a175c2608a5b093204f47b9844b1f9e1cc2120c4b5007e298c42f860304ee006c2c18e8b09d2296c1e98dd7045b2bc426542198e8a217c301827700360174193876f014a3ffc2ac849d00820b5461c822e83e3141442f807b10620574533815b18c9002e282815d14ce217c03d815b14da2024ba481f10a0a217c13b801b00ba0c9c301899501d6002c7bf80c9a6ca2b62005c3270a0a217c13b801b0c0603ac02e899502ba056c064943d03e2299c536821900624ff41ed800b035a396c532400b8016126210cc48b08fe4d9490340c983e2141442f827700360174193876f014a10dc0648603132a1564a7340c984ee1dbc282815d10be01ec530801b14ba20c482795b9019233642ee41f183e2056c282885f00f6298402e8277111205745338a6d14c6006c19387fb1012302424e97490c0603ac6f4864507a64ed427441f18a0a217c02e827702ba299c0ad8a6d00360c9c3b78437083e1d1440482b7109615b40f88a5d0c06265427780a91bd907c6282885f00f6298402e82771112296c51c815b14da333ca1f8a6520ca29aa0d4c5110f4106763a2916e82bb141442f807b04ee05748278a39064e01740ce87e50f5646fa0ced04f101a06743ba88d700360b8411881a9125221cc47a859114d61c0c01896eb030610fc1d98d1d14a9057602e82770a0a217c193877511ae006c1708231035228e4a278de702b9067646b877505c20ac420f415d82ba235c00d82e10eea08c40d496eb14d60df4697415d91ae006c1708775046206a4b758c4882b7141442f827700360174193815b05c21dd446b88e9046e315411893a71c06300c0d492a90d661f940f1415b8a0a217c03d8a610ffa0574535864d00ba056c0c18a6704ee130451c8d1914c620346e7803114b614742d1864d1a3222ac98985bf005232144d6800108f61704002919e82bb0174282885f02b60584533807b14c209dc2608a3902ba298c04e819d1d3229946f087fd14c214140e6ccd728a606e40e0909511f506763fe85050c9230fc09e415d830620346e0415b80f629843fe815b00c205747738a5a82bb01ec3fe827700ba18344ca8099110e29744188d2482b701ec5308277064e38fc6f286030132348c52e407b84ee006c282805d064e0624309815d00f603ac10c858f033a056c53688eb149e110c16d813328e20f5a0adc50500f616240ae821904ee006c02e861318a6062419388bb02b60734054804105aa09020e6c8bb02b614140ae827700ba0c9c10c807b0b1e0674309801b031203ac62981f1287a1dbc3bd822d039a5da20f8c2770036184c193805d03122974282807b0b1e314c04c80eb093a135413e8031011247f452d415b84ee0174193850502ba086403d858f033a162400d861318a606240ad8041015207c425f81f683e309dc00d805d0c26314c282807b0b120c9c0c4815d0432163c0ce815b008202a4075806103ee50f44308fff14b656e4668415b803600ec0f892bb287a0eac903407b90be057410c8277003601743098c5303120c9c1958a6d00f6056c01d82d503e24aec223920711ee58c41d5c4b30ef5056e00d861318a6062479c815b17924aea195c85f00ba297c03c93fa80f7184c00d818901d6090416d832b2c621dbc8bb84ef045a13c401881cd08ba01ea195c8f70de5090611784470ede23dcb1842198c260c9c13b801b00ba06240758c5302b24aec120832b174613bc2748f3914da1dbc3508bc92c62300c16a88f72a0a0862195c27700ba0c9c2c7858900824fc416a8a6d1806086611782270ede443cb1888f70431090613b801b0c260c9c02e818918a6056495d84b3096a17b4903804118064fc416a94d114da08bc0e684d52c6223dc378415d90be09dc02e8a7718a225f40ae88d6827b1bd442f8a5d0c0609dc00d84c114720c9cb988fdd048204f436a856d0a8e15e41958073060e618c0148713107a26d423784af180d0cae2e085c70b4611943fe84e91f2a29b209ec85f064e058409e80eb00c217042d285a30ffa29b47eb826118110906367816101d601842e085a317d620ba073c8f505c249d43f58bfb1786307a072c1030c89032652d827710be1b0c2b693b5019200f42ce801b01ca055c9e4864481cb217c2eb80e70132545c691864681931b0c9da856d14b6299c42f83270bae0904064855b0656183c52c93c90ffa191c5368de90cfa0394612432b8192156c52d856d0d864ed4120827710be006c073ca5b064e4f243fe8a6d0cfa1b4c0b088990c8d032652d856d0d864ed4120827710be017419385d70b36167402080c9005e006c16a832b265e13940738de92792191a195c6c30b3a166c29c98611ace) (q (ReplayFast.packedGroup 6 0x28e44188001114e2954b5d947109223e120d2c15d0a0a039c04b813b14ce217c02e87ab0d8629ac11191be82bb14140738a6b04ee025c09d8a6700ba0b8451c885f064e2984732870b28e234ba073c8bb04ee025c09d8a670ed20174170800b0a0a28e442f840b064e3d4c3f280e71c92057453085ef03120904732415d8d8631b209dc13b034a29b4461809700ba102c51c85050666002c52c813b02ba29840d28a6d05aa29ac72d8a65179a19c4183d0650996142c5e142d5982615ec16a8e1f23622304341881113ca40a20d2c5050016296451c815d14c215ec199805d08161ff40d28a6b0c9a081470f91b11bbe1b5433c87c51df9069604b965500b90576282885f00ba06240058a590eba025c51c8327034a29b452f8c6114d601e4475800114aa0fdc221844720260adc0ae87ff31fd069609d8bbe82e7040c320413b812e01740d28c6100162964282875d14720ccc13b81f900ba102c530857b060e33d46128121027605ca183ca61081620c415882fb910e29b20d2c00b14b214143ae8a39066609dc0fc805d081629ac0d28a610af6000470f91b105aa05241588a6d07da1ff44cd8ddf0f8a2d6216ac2050c7a20ba0d2c50514d60f6c04b8a3910be01742058277064e06240d2800114aa0bec22193fd087e23ac16a8a6d19b622fc5b88a650ffe203c61d8137028a01041828a972416296c52e860905990c1628883038d36132a17dc50514d620ec04b885f00ba0e1ca3888a50f565a1c17d8a5b23c61ff42858a6d19fa1e8217dc60903e10b36a55808922a907c61d883b3295506960a4850510be01740c48a6b07b628e42058327000246c452a81a514da0fb43fe88eb133638742218b590a3a51c20d2ca6b147246c4000814904ee07e402e840b034a430c16683eb131225fa0d2c8bd14d628e400081490ce2141402e800b14b21d74205884b0ae230ec14d856d0a0a217c02e8189001629643ae8737094e297430086ea82bb10d43774097801629642828a3910be01741938a630eae05740d28a6703e229b4183818906560f6c221843f11ee0adc53587bf221a025c45e8846812f29ac3df85050eae21342bb809716e20c1418182fb074e49ec3888c830282051443d805722e50cae282885f00ba0c1c0c481a514ce07c4536815d00162964531875704ee0cac47b98d5056e22e43d5884d0ada1db2195c1a503e250f2183c505034a299c0f88a6d02ba002c52c8a630eae28e4199827703f201741938a6105b60c1c53588c30f7e5edc8868e1f0d063e4216dc3db05b50c1e282800b14b206945338a3914c215ec0f88a6d14c61d5c199885f04ee07e402e8e5b1826299446188310d0606b452d8475099e230400a8811111d0b6e2bd875708160ac467a8c2502c2048409d843f056e213442587c30f8220446e142b18d061a0445e884b2ea2430c6d682cc83e3057402e81f114d6239445941f18ffa14140d28a6702ba298c42f8a3900ba0c9c44f846114c20624475844307ee025c1ca8a54834b05742828a6310be28e413b805d064e0b840d28a6d006623a4532844107ee2954c6b8a6b072a32520d2c50510be0c9c0ae805d04ee0b847328a6114720ccc20598d714d6000452a827d05620694b5d81f1020616ea158c05d0816141451c833310be0c9c0ae827705c2399453098d714d609f40c181f084fb19dc326843083e3298c282800b14b2217c193815d00ba09dc1708e6514c228e4c6b8a6b0666387c20597b7221a2d644ac8f57205a09f40f88cf084fb298c282800b14b2217c193815d00ba09dc1708e6514c228e4c6b8a6b000229541998e1f08165edc8868b5912b23d5c8168c83131207c44618b7107d605146618d9d14ca29741be824b04a200c4130caf10433142c26541f18a0a1a0c7b741a594c6141442f832702ba017413b82e11cca298451c843f08920f6c47a8a6b17e63d148868e1f1edd05762828a631472217c02e815d034a299c37a81f114c217bc10c8a6d11fe06246788671092e1bbc5a986010b1a56e4af28ee4848323fc5e183c9076a2fec2c9963f298a4a5c6a1421990be01740c48a5f00f24fc42c68eb283e307c4631805c834b0574005883b019d05761c38a6302ba299c04b805d076a35d437a800b14b2141442f8a3900ba086452e81a514c2300452d80f91f0a52fc53241a580ba23dc0d242199102175c0058a590a0a0174adc80f9186a29920d2c50510be01740c486010d463084376415d94c61bd40058a590a0a1d5c42f805d081609dc193883b05c206947a980e717860f1c2b685391c064cbc3ff80110e62129c52e8f8502b9069613b805d05c2141451c885f14d607c453085ef031223fc0d295e51a5d07c653583871472017464a8a650002229c4528a550c9a1eaca38850b0c8a04241bc94610f49057652d8475099d056e3ff943a82a703a465486ec812f36f4535407b8792025a005c00b0a0a0574533885f00f629840ad8a6d00ba20240f88a631a725d2442f827700360174193860302a60864099886682a702a40be95b502a61abc0af41f194c2130428287070dea50f45e183b51aea029c52d8c8b027b20c45f540a790121d14398888117d616942d085a70aa21a0c130400b8a0a0574533885f00f6056c536827700360174005817d030607c4301874510120864531943d0dea090409e84650e62) (ReplayFast.packedGroup 6 0x450c1c3856101261ff4a6f818b0726322c52b8a6113fe299c0b8841d1062297467585a9211e36441b743938126221c0c582bb0125062e04994df0276450c1e688e3248214ec31e874f222d024e0c5813b07761ad41c385050b12062c25f92810a1e04ec8a183cd0a16132c32281570125062e09d83cd0796046c09d84bf072661fc8a187e10be20f341dd876522aa23bc0c547658d6a29b42c8d20514b90e4e8a183bb0a162b9c1c944bf897e04ec1dd86b5070e14143b285898b1216445e68f6515351d962b0850502760eec8a184bf0a3a0e1c35a8a610eca2a6c7b28a188ecb5f2446095ef0d063dc420b841902de1052307c78f0b9d12fe09d863d1bde04ec1dd86b50be212fc2fa85cb08ca5ad431144bfad6a4dea1c9c5d307264502197cd230132017c0768c22827704ecc6884bf065e04ec30780b90e8112fe25f832f827663443b288870eca4b54197813a905f0f6c95386b48ecb1d9409d907701f5202e92d88bf0cee2b123fcc645127a19023f6d6b11a7229822cdc59b2da22b8a3ecc247112a233c4c647cf8b5208ac34391ac8ef72b142ce85e88ecb02343bd80d78eca035a3d2c28114b91e6e0958a6c8ef704ec046811b0f361dec5a5478f95ce2b742e5477b8a0a306c8899465027618143a0808d023600340178247112a233c0aa898d007e145c2e584cb08ca19c474f95cc8eb34c8c562474994ba34f452c46cf87fe043a2f6c22b14d916262c48aea8b3b19cc33b8ad083473adc0d1413b827616742f6859d25aa53ac34e813b20ca22dc3d585050b3a4b54a7587fd08ca1a84a298611954a34a456345eda5aa17b22cec13b097f22dc94087d50a1e3b1c046915501f504ee09d8887027622dca6f859d25aa1ff428284bf01161a7429e878e897f1eac53184bf08ca1a7225fc4e1097e3a4430f86731ca1166e33b96e88b0729e43738d368a1b3d2c7e288be879305c446d430386062a4c5458d4515290c0e1818ac915964ba453a43038d0e48147a596cd1a8a29fa0efc50d060504ee0ef813b116e37bc8898b3d14da297474f86710502132c5c1861085031a1c74f422b979a481456241df8276166c45b88b30a1e2fec04685830fda077a09dc505079217d43ec85cb08ca1b3cae694eb0d9e17d42e59155011a1f6400f88b7167e497424e800d050a0a0431080cf045607dc74f803f007619c409d94728d9f455404694768b13298435a8bcc879314142cd88b3116e143c3d5858917f6119485086a10d661b3c35a96e9179a0f22367c6a301c91acea298af48d4719dcbe446a1a8a62b822cdc8b30b36143a349c671160916262e985cb011a17d42c445f1a2860eec3f784910be2174a32fcbd3006118f61e583cd0235183e763808d06460c7c0e5835a8abb142c573418b8bea172c5e990a10f4220dc6c5818b0ab917be69487fc8bdb3b1c04685cf110e0b3a0efc08b256a174c92e800d18b2077cbeb459d931e23140468bc721f622dc24885f08b371f9487d898f116e00b4017831b1d6916465068bcd1431163ea3094508b132fec2874583859e173a19bca9b066e28da2bbca9519ae2a422b0c561019653acbe0883131a233a45364561819653acbe083270ac215c645d86b51062230a2b0c3bb229d156e5198b150a3d1566be098d10a1e1a74457853d316114d60c4860921d5148e37a880b177513be0a4931682d705ac93044e98726045432286410a6a534a1c9c5cf0ba61b6429a84ca847b1eac91e8c6311761eac45b8619047a0e1c5e18a7d15da12449ad423d95c62bdc09587c10f8622ec3d588b70c320e1c53e8d6917ca0bb41c9905903723cd44bb811704790e4e176830d072615948cb8f2f17ca24d2272caa7152622ec571850f10761f3a26ac679164d12fe5718ae119222b9225aca910ee21c3a24ec7f7093300c42e78133116d11fe1e2934682572f3423f812b1786230c46086710996142cb58412b8256230a1c0c64517060e02095cbcd0ce204aa16bcec720ca4b92095c8b70c82132cb5a8ec720ca144c09582d72b8d11fe45d850f189a101645788b3050e132c202864088fb16347588b8f12761584377442d830e10b49e74229844e08a43ba801e88a75204007444b8a161e9a21bc5130f41109622988b481931dd4406904f0062060c06441a982fa06a220fc50b2c550fe6baf80410d3e132a1f6c0370d250f5e40888d8879319c426542d585aa1e821d5c1c914850cae3d08b8105ab142c01842c7979635f46c142778212518436042418af60b1c5b44237917e330436641a58e1e1c5c37d826f27bd0326301801b034a06a40758041019204cc21b4223825a19020d4c0a9034b180c4ca415d80361dbc9ba413b8a76166204bc5110995002e02e8277064e141442f80970276299c1708769001629b43fe88e9046e039c3d587e50fce1acc1fc80410eb20c4453040e791d20b849548e492ea9002e0ae86c30016069413b80970276299c3b4805d05c2039c3ff887327d2204c3d08a6481cf14140ae80e704ee025c09d8a6700ba217c19381a91ab2088a0d4c8c10a0a217c02e817d001629640ae80e714d628e4199840b0352010414580011c3e148c34188be835306940058a590a0a05740738a6b0276299c51c833300ba102c3a58d390002387c45f81490a460a6c6588a65104a06a2111c2e1087e22fc1c386c314d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ac40588bd0a290e160308009012601742c4822b07b6202c45e829f0ffe04cc941835d113e0b3c08a85cb08ca0dfc1c2838728de0efc456851d090a14e49bb8bef00860a84439873b034618444d4839326a21c4c38781c109ca0c343c3887f1dbd16262c485d3214236dc2654589801204ec06b8387012616222c8d40f13520174ac88713117e1c3c1389661198613922c4c1e5016a018402e88310a2b299446188bf16e2206451c830d10fe0bc452b8a5d07ca35ac2ef41e5859e04543fc85ca8277040c3fc85d30b96022416741338276002428781e5116622bc59c8133025a174c850863f13b229b20f2c09303c904ee004850f09c629b409d96b1101504ee004850f09c61014338813a85570aac7a5449d947a290c9128a3a892b5ba43438a8b2b8629d21c9ca3f2646290a123ca430d0e3c8a0f1c267096229b41fd92db0161062e0818bc682773a7c9bd4131826604b42e990a10c8903465df818a819f290c5298a4b1a8a2932004c5050012033c42c924125aa35b453187ab01a1033e0048b750a0a002492087ab25aa033c59c87db0266298c068cc9f28a5033e0048b1d0012490496a88e3019e2f1c3f7813101721e7a067c00911c6490449287f71b4614ec05c91168013033c30480d1001223cc2ca86f3030a2fec5d4400981a2033c09d81e3001214120f1d07d1efe12045e28089191600c43048303167209243d387a31b52145434c86411b1657b2004c0cf027641f40688f7f09022f140448c8b0c12091c307800903c5091e018946f048e1f641be8699168e145c265413b94da034406786090126002c864813b02d60c0c6ba8f3100c202248048ec686072af4397953e82d7024c51c413b819e182409d83030c1d04ee06880cf0c123cc455e85cb011251bc24e8481116e09ec5e281550fb200fc6b7816a81a304ec28280cf0c12024c1c9907d1f0a022424a8ec7167203446c683cf04f2158447887a71b5214542cc86990dd6617c3204561a1421e9a24ac0cf072641f40308093001612546ba85892ede125606783931f0a119430483bd1b490e4e06786090126002c1c9849520ca0e1c1de8d750ac237cc5294561819e18241c98495077a024c8328d8d0fb623c43048f3109322f1412487a30abb1ffc939449594da0e4c0678609092a1ad475286710b22156685184ca892b1254068cec728de18246a3825301a10e4e0678609072629b41de87a50c1d0ef62e58cb709221c64a9f4393819e18241c990f50c450e4e06786090f4a172c850816baf5a132a067c0cf0c0a05ac47985951222445a0b5c505019e1814049800b02d64554030811503c60a8c6ba85891aea002c9398ff71f960d5e186838914a9078e7c08f7f08ca322cae6976f28de127489688b682d729b404981e302d6033c302839305af173c151c115054604cc1de93770bf10a8e7638d8f005617e20f1c16b019e181404985cf022a191432085110ce21a7c02096ed0ab256120b5c0cf0c0a024c16b85cb029b173c08a87f8819f033c09dc8f328ca04ec2fa88fc82771ad453688c30ce2164420240cf827605340b591550bea172c06790650fb640542488133006209e43d38da90a29033e030801f01260d5c00581e3070e04cc9bb944f019e0a8c51c8e6f0625078e27080930b96119400f835700163b1c45b87ab24ba003422e81e3019e0a8c51c855d15362bd45578b030b9a28da2aed0e1203e19c46ae85f31cea50da0b5c093029a04ec2ae8a6d001605ac1c9c6b50b2105ae1c3946f16ca14740b58a6706de297428e835d0f0a16a492d8687204a1ffc14f83d72bd6262c4e68f8f0f4105ae1c9920503162fcc0b58a8a8abb024c0a6813b113e3b1c4598a6d0b221ad408986c30b6a157453385cf0dca04d40768a5d0b52496c34390250c660f5c82e89990cdd157608a913b0b21053609d8093001615742b091550bea01842e58491029a0e1ca378d750d6a0c34b5a8a52829b04ec2ae85610126455408a814d0d6a024c6ba813b0ac24554030800b2d6a16265298a9b1ec22a120a6c5f50b96124480a8575168e56140a645618f4a4dea2aec13b09c20b5c2fa85cb08ca298c5328de11d210b5e3d28a6c8277024c09d82d720ca1f6c2ac8a6d1d4a49cc33887ff0c821e8c0968279079d0b5e04982d70ab229b475286710c82132c274c1151afd0b5e09d88b31d8e13a45368ea50ce2190416b84ca89d3039408190a129a6190209dc0930aba04ea173c133025a1fe42e9413b8276024c00f8357116622dc2748bc70fe2158408a81031676174c35a86d909121c6438f84cb0a2e00fc173823114da299c72d978e8ac319043fc94d28277024c09d855d96961566a3784e916fa44f484e86448277024c459813b116d12fe5f88b8c827713a43fb827b0d726092049c09302760f3605c92b482af2bac1f08a78827704ec8a1809329d612fc1dd86b5079a4a0428785ed0fc2142c265864502ae51721e6c13b07761ad404994eb097e17b409d9143012653ac04585f1077615641e685d30fd62b4c26586712dd912febe0809289472a4c5478ccf1515105620b8419082a532c50c4415918623045f991f5052630a40b8816f082a28021e6c60f0aba173a1e5cb0307c229fa0b5c41702d610621c9ca09240a28620b5c16502d50dbea3e8aaf15a2128c3428e0e8317371458140938276) (ReplayFast.packedGroup 6 0x4b43f287692e3104b602880090a1e3d3c20286710a1903f6004808500a251ac28787e501fa34ec54340fd810a0024028946b0a1e1f945478a9b012603f469c8bcd198a1ffc1ed8a931d9222dca3784910cd903f6042800900a251ac2878a8f0e961f9454d8093147a01740c988b7152657bca3793511962330c65d829b0292124449c84a1048d0216028814d0fca34ec0ad816b00a205343f2883b0126002402e85b5010a04b45758aaf150a59dc734874b071207e43b48d7d061a2f2c0219079190e25ac0d897ab15fa36145558815127200e44a28913130a03f40db9130825b024c004805102620174a8f8a790712019c3b4830b0b3606c4bd5408582b605ac028814d0fca024c004805d0e0e22dc1c38d8d050602145578a852cee39a43a58c871f6e07e43b488e103625eac17387f915fa00c40768aab102a097c1b9893903324732042c093001205ac0ad8051029a1f9445b8387050602146c6812d0ce21abc57896e928c21e8c12285e7093104b66c683870c82132c096932d277a17cc2fd826b0d6a42247b28a00810b017404281691e9629c453a96290e9636742538c75218e421443d85ad103a1cd46b591f122d90a0e049815b00a205343f288b71b1a05ac004805d15d6547c53c88e100ce1224b4f8f4b1d2619c4111424791c20736177988082df4764164415b82d601440a687e5012601740abc8b7070e51bc24884cc829b00240288a6d0a1e3d3ca35814d07c21e6c2c1414d94f229f453f88031a7222fc338840482670f7462f405180a2298a044c90f121a237c7aa405180a2221c04440fd82de3f82044c089012635d402887fd1aa616a452e408980a2221c02882e914ba298c02880090126022407e8a61098204cc05c85cf06060a8a099c0510ffa024c51c94690b6a02745328de103990226004809300a21ff40448a3901fa2984a348a9501ae51a457787fd0b521774260835d0b6a441c04e86f5095622041788f0b121a192c64181c116b903f602880d9811233a206bc16f0c9e30fa044c0091061014653680890012298409880d901ae014428f808914aa0f846268f7f090217dc2e7860f19161904af6805b106603f469b824902b5035e028851f0112295400482aa80a3024c004808900a23a9433b951f151e2b8453c8a4702ae1bd4440862f19dd014602880892f4d014606c80511efe12042fb85cf0112183c64586412bda016c41980fd04921574a1d4051812600240448051048e08ac40596d702ae035c5378ef31515035e14f88bd1e963eec53a8d4b0b5204ca028c0930012017404480851e46036406b889f118622fcb6b81570ffe276439f86f50faa10dc45b838700a230745378a8b05da41647868d691a1a16b40dc890e80a322fc40488c316e213042da8f4b07ca29d4c1a8051127202d4306894b205e173c70981951789035e0048093010a5ba2028cf4b00a228044e189d102e2261c2bf40858ce22c3404297a30c820f84bfd408994da035c107867701b205342fb800901265f2404482d6841f0024530414d81ae0024049822b10160a7c51c8a6314ba16a470884ef0267441c37a8e1281af036400480930326022406b85f7029a3dfa06bc00901b204cc678820e8113183455e85cf28de022406b420f8326024c107946f077e122c55e85d3022a4ddc559420f81ae068e081837e8327138c28787d5116e0e14a374133812619c4320810301ae51bc245820e81b329b409980d900122984098c6771d490366049813301b25e9c0984133826629b20b6c29b069104ce06c8f5b03460024271850f0faa04cc06c816d0bf6057c45f87ff26d2351a0b6c0930012068c271850f0faa04cc0c988bf2bd61ffc45b946f0a3a108c021816d14c108c63da8ce082db017451c8a6314b227fc52b816d0eae05c481680510bc6320c7f781c126861c420d1d7c903270024099815f8cee2982099ca6d0012036404981310d5e2bc409984e304a2143c2c787d50a1654fa099c0d9012636dc098c5590c82132c2fd84e881b329b409981310faa03640af80090126017424e880b04565f0cb6b88bd02ae064c48b8ccc832721fc63a955882af055c547413182be125406cc0d9032629b206cc15f02660024049932b0faa22dc09883cf1aee09e414185610ba6172c16780d901b62d8c42a82312d01064e004815f0c1e0b3c09981930ba64284bda84ca8327024c004805d0c1e17240448bfb2dd22c34bd182ed11c1057e09980090126068c3ea88b728de0efc1c286b702be2bac5578d2915a1057e1c2822b10160f6c3ff8ec90846057c2e785d3059e428429c8e3d04a20de425d805f0ad629a20afcec9178a0b3c0c98115268a43642e5815f214214e471e82510976397a1c2c50b04ee19120d1c009159a0024049805d0346294c54d8afd15ea2bac5578ad10dee1d5c8a984e50b3a3df469185a91e6642140279107122624b41ce9083070913960d18afd0126294c004805d15ea2abc3ab91530dee2b445758a9b0b6a04ec06b838728de14741c280610b9e174c16790a1016a132c4f88671210a420c8188b48870b2bd4914830d19ce21fc63a84a7176219fc1c541a3812600240999283113e1624405822b117a0e142e98465034622dca37851d0b21068e23287ab034618444d496590f6a1c3a1c2c009012616241c2808901ae0e1c05a806100ba)) (q (ReplayFast.packedGroup 6 0x2b440483e307ca1b0c0048a5b14b222fc345892f164e24d44ae8c1b0eba303c0058a391af6320c9308953073647cc20e42838426299c0288fc1050603f427085d707c60f943618a6314b211d415588bf18521bd47e4428389c20f8c1f083e510120a0c1578a7b14ea0a8c53842af855e2962164c1cd198d0abe3c2889f055e2b1c8c2803913d623e45a084a710fa338c23887ab0fa2306c7b38a48855f1b0c23a82ab117e0a8c2918c28854711d42d082a28557168c10188bf224e1a2c85342a3a30a449c49a82858aca0c5a141c009153a2adc9e58ab085031a7c0204247926e1902109cfc11181083e86f884a821301040848640841b15940db42038b4611dc86741b78afa498442641a396720b520b5c4cb0a16144ca3780311b06040c6c7416983b203da098c253012902b63ed8305116e0fe4285946e80cf1a6404286410a16040c056405180a2019c57e96cd2d69019e536805100ce024e401927280cf2a541e596b51605014602880671eb5021634c84ca80cf014436180090126021457e8a93154e2ae43ae806715da05a42d18c0f1f763dac0988a4b00ba35eca3e892f127249845a2895d073610740ba8d7118e2119c0e64131801205a47dd8c1b0f562f1cb588beb0226211c345926080cf00240428ab901262a9c3ae8a9315fa1b0c44f8067149635ec1968529181e3eeca3e8b591ed62c9a033c009010a2ae40498aa70eba019c2d18cd500c2306c8f387ab03623f4a042c09300a20024042813102d6294c54d8ac1155e35ec3ae81690b46303ca9b82d3125a34446c284a1039905a634c81690c820ddc0c9c10328ed05ae1688093100604c4361800914b605ac54388bf0ce2396c7b583db029205a437e8e2317b62e7c2d1888116f6068448a89c3031715f488f416b8012336c72d867107b605a466d868b1cb60524401835d02d630ec14d8bda82d7336c34585a31cb60524401906305a63dac8778c8317b634446c2865503422454261911e82d351ac0ad88b709961904a3783bf06f2578408485030a0e01046c18db901ee2d820a6cb23156e290437b8b43038206e4096408581260d74004806702620b440a68a9b15822abc6078c1b2a6e0b4c37e808517b505364018e5b18360f6c3d592a704661b8a098c09301fa29646378a6281fb002452d40678776014400486991836132c320853701ae1fdc4f4828501220c743008066812701440048b03012603f41688b031576168c5268a9515523eec57b956b1b0a32ec97d81a105e213b207ecaf718361eacb5896b5019f341c37140939552002455d8af7152a175c1ae86c3113e1a642658641020604240498a4d00ba033c5e388b728de140c02082d12d6a3a7c14586fd1f9247aa067caa915762bdc2708aef08ea1bdc8a9859f192e326407e89273205024e5548c1b01ae1eac2708aef08ea3a42028c05109620fec3a3805114da12c41fd826709ae200c6874051a6f60b44004813100a251ac04996132b465844b58805d2d66033c54f8ac920c61bf47e4814c819f584cb5892452d665ad47b5918507b6056c45b946f0a3a033c5538d7b0aa605ac5a040cfa30a49147b58939164e0b4c5ac8dcd30960732049c0cf012605a41b7828115162a7c5648c0f029905ae7b38b4482d30a04565414d99b6396c0a488030299056e5e388ad034504c6098937a82af119c27c849f08b504c602883bb2d6a0f6c1bf87a501af062c60d405186ba1b0c004889f00a2035a06cc4e10e22334c59540d781ae0abc02e80d902ae04c404985a301fa21f47e386f70d2e1a1c79d8a930bc639346e68b5881fb03f44408b2b19a60c0466a413189c20abc02e81310dee2a4c5538af7157235ec294415781ae138415780d915222bb45528ac715de2adc5af90631b323cec0a6cf6b1af60b4c5a2413181fa1dc4595863719a611d4138861f0c5a16842988d65320503f62708711038206e407e812d154e31ec55c412d99b6396c40192eb029212fa07ec2131575036e52c8a6714ca31bc52d40d980fe573206bc0b109ae0fec2588c6f02a1024e55c8abb1a8a2ac2044cc9b0122448a028ca6300a21bdc53240518012138453183bb116e1eac387871100fe06c43d2831d23ce0144bd68067967a0eec45b800900ce034c375853b0b32155c2654067a546326c6c1405181b60832004c50514ae024c0338a391176002402e805101fa0364247885901121f6c8348b6b13be1aa40d887a30ffe20b409b8c8714f229fc50f82c50c2a447c101857303d626743c1408980a2036407e8093147201740448c3d00c235d41ab408980a2024c004805d00ce1ff451c80fd01b2216409681310032123c38380d705da0e24643830d00c2174430687811f1620043a28b550dfa361416991f10b62022206bca7d14ea287c25c88010e8a035c45882ef05e2612c19a412d80322bdc53f82ed0712353c0308d85187a04b2098c0192a3e29e457183891a9e361403085a9187a2b1206cc067110e036403340fd81fa01446e78066825b16a456540fd80a2024c02e80fd00a2024c02e80671472083c0ab946906ba04b43d58aa9154e0b448b186fd0c3a15e4169808516a904b63d594690bde221c5658c15159103f651c87db02ad02163d58bc70f26044c8204067810a002454d80fd151e04c404280fd14de002454d8093147a017403382ed00a2) (ReplayFast.packedGroup 6 0x29b4058805109821b0c5338a572d621d1474f8a65143a457ca848e5b223e0b142a883e5142e182a058ca6d14ae299c0fc80b101a2175c361800914b61d1474f8a6522be2d5472d85511ed60f9461489150b46001406b40b180a203442eb802509820eec0588a6d14ae5ac45338745177e51f453286b907ca0f8c37e8d11046624e43cc8455315109e63ed876f1b5e3112111d18f21bd05ae3a282e681a3141453683170d6a00940b592731d4a1ffc33880d10fb61e8c3d088b70a1609e41118030862f0c5c53643358fb61e8c4ef835320c90c5e0b580250bfe02b20b5ca572cde29b4012800902d61e94058416bad62296c533874514ba491474f85a130961a3c06bcf6b14ca28e449c81cd1b0902c61dd80d718360dfcac280b12245056e72d83db02b502c63f78bf5168e003428b864681133eec87e8f6b12290096012850480cf0524653402594ae29b40128a670d6a2efa012ca6d011202c40338051013a299c26086c314c600247b5947d1f7624d44e18939176e202452d86f51b56168c0b5802511010a160ba9342836f106c99f8418831715142a3903282d724d41b7802703c502c653680b102d6147c52a8d37062e05ae058808900a200240db816b15122a545488a8b14de16843a891ab1e5e409437a8c07228a0bd49f9416b91a21e1404e973b2e86130400486c33072366492d88bf1ed646142d08b27007224d437a834912c625c44e1875b110205ac012c27b004a062a0dbd5711f9602c40449483001241243c28d9913b21a1c34788090b4229fc8d5881f0dea2c9c440898b05ea4514487846f08b60d1ca29416b926a270c2b281b708ee28a438b870f0df6070a058c28504ce0cd40b58a390012054405884b10a3e022404e878506ad083e50b820e86df2c9c49a8b590aca11dc9db4357a48a496c7b5918506932c9c4c589390dea168488388811c260734237845b0e1e0d1e29284fe857b0f8c15e97872322285c1d64335850a0c5e40484b0850b0d74004828515122a545488a8b0ea23f2c37a9511306a0c0e2d088c1204a329a142c0890f0a227c5338fc101fa05ac1428ac71492017404e82e7b09649142d08f3b1ed62c9c49c81cd110237343808317121e3cf47ee85310eed0a160b580fd1f82299c1428a4300ba1d444608f6b0b3e0f944eb95111c4624540df8cbf20850a1602884c10d860a1216ac50b0a7d0a1692285a10ea23cec7b58039126a25c44e18285004a449c2be8845223e1c244408dab04f706840f7416b9f8202245b383bb18363b1c3f1810302d6561471b869b008102260448b4a838721346b082c3038508962378b28811329b402880890bae1304361800904f626a404e96b1044a1dc431b8e0100ba0b5453288bf11820b9c7b583e503f21ccc7118c29127224542d18d85000a073216ac09d2d6226a457782d52ada23042cf92fb03f2388c1f28914844b0024028808904f60d742608a671eb608940fc96b1013a26a42eb814d06062bb45258b432a2206e484a870f1812367c23784af03de25cc4da4303ad6202744d483031522211445f8bbf080240644bb879305a659ea181d6b1060628f44cb85a304250c0e36196b111823dac1f2884519222ff423b860a85cf200c3d687b11cb63dac69983e510962ff430542d58d5a2bdc5778a310f721bdc0df859f1e7a1c4c8b080731bd5089635686a7044a147c26b80b126621482112ced9029a08945498aed149628bcafe832d22f206fc3aa846f10fa1bec5a6830e844b200c4468847044a0b0c69982af8b3e04b213dcde100a20224b58809d14ce26a42eb84c10d86002413d8ab915da1c3c4228c091b3e11dc275857d1366271a13dc0cf1cb5067637b8b4281130144361800901120674155827b15fa2c0c3d68af4855718e4565427b8112227c00486c300a20674700805d0c6e1dc4260827b055614145768b5f0f661ec49228f3b1ed62d14593893523163734039896313860c4c177857d223e0712155c5a10f861f046b28f3b1ed636645a2427b8b422bdc57787b90f6e441c77a8d651906640c3438d56833b0d7426089a9013a067428f8a6d02a202c41338a3909ae16842588347085e49147b5893911023a4423781cc833b29b404e96b1033a2a2c5648acb15622b1c521842f04262efc45f84010b4635520ced6b1013a26a413d8847033a2a445768a49100e491472d87310e660174709840d23e10676b58925b135206745498997147909eeb5889a915ee2aec5778a4d2006331c9af88bf05de070434886e317e22eb2109d10722a604b20cec751033a05342d08847108a491415e918f055508363a88cd71e32066c096414d829a2ae20cec76b1fea01743a8832d0b422044407859f1b320f5c49c89350a5a01cc035846c8113141460d83bb0012227c6d1819d15fa2c0c57a8e8519ae06c48f3831d068a02220cec7ab013a26a41ae8051001208345498a9515224fcc2bb819d033609a4096420d8982299c52e96b11b461eac04e86c3041a0f6c1f283e3254e08cc13d80310a3a084c2d088450557136c305421395722e3455b420dad6202743619673108a211c9229193231e0af430541e393860832028c21300a2147c53681e3206e12c440492f9015a2eaa0f1c2131eb6084c0f142a38a1643ea141c6f52796129c1e8421394da295c10986b500a20a0c3ed821314ce))) (q (q (ReplayFast.packedGroup 6 0x476c93390310dea43a4be341a380e6298208bc0fd002e01cc3fe80f58c922982079c887002d035632491db05ea0dac17984f509f23c3c489875d01a9024e04994df002d024e5318073002e1ff453380fd0b46024c8d58a6114ca1d442d186490b7e11bc8ed87ad1e320bd452b891301a9024e532809314a903564038c271271024e03980170ffa299c07e8cd70362479c0308ee714c101ce00b88e32502298c52b80170ffa03f46f78073051a49043d586c3012603542d18b6d0b82299c8d585bf0406439c3a8846f022e03d407980ef121a0b0c0f1884d0a92211a06ac0170ffa03f42d18def00e60a3492087ab0d860be432a865114ce299437b8235100a31bc648846f01a9024e00b87fd01fa37bc039828d24821eac36182f90ce2024c2d18b6d0b7e080c2378a670ea24bac53280d58ea246ac37b8cd71ab625844e1857d0385024e00b87fd01fa168c6f788e300e60a3492082f90caa1944c5888b3005e14ec1c389ef0dde05840498a6714ca156c0658cd701aa06c49b84093a35610745338a65058a0b0c9ef8cd680e7238c59a40258c9219dc2d18f45034616fc3188b7121fa113c7f8401794da295c00b80250012296c5308b2d0125005e0048073002e1f5410482ab0546009452a90890ed235f48d387210906398413589371d461902151c7d5250216e41518e8c855701cc00b87d5070a005c03987d504ee0aac2ba95c517e90826104850485571f5411cc2770c81082653680170f0a009410482390d6a295c53092731c322fcc40f8b2714aa25dc1738a38847308e452b42798dea1cfc9a8859f11023f6c5934239802e01cc0048025041201745308e1914b608e41f18a3926a224e45938a63057a1cfc37a859f1fb63f0c44081c122ba073211cc7d51182230c3ff8671086e4da46c1420980e6005c1048ea500e6005c3ea86710471098e1bd81b519a508e610c90fa84131f5460d41a38cb62c3a00bc0170a09024e324867713063eec4a885a30125005e5368017004a1a8c53040898e9a289200bca6514da295c0128a6103460174be486830d02022407e80730fca28e415e881325f649cc49c845f124628743a68cbb214a3f0c1cd8f6703760afc178820913c213b400b41a3811201cc3f28813183649ca044c0890a0905ae0b591530dee167c78f888105e245842e183012a8d067e2d385a5190648bc4d78f1f173a0dea044c08914d9024e2e0888321cd0226be4802502be002404986810d0626a40448a8915262a44409873f0e622f6caf7829b21e630ec3a1836704723f6c44040898012024c0cf8a5b00ba298c0448a390e7e068a044d6610e7e02220cfc0930d021a0cb4588c114ca0f8c4178a6304661d0a0b5cc9704f1024e0128a6080e705ac53688bf00e605ac0128a610a3e024c53686710cee34dc52a821902e651bc04980250a1e38b20b5c073096220245364073812600942878f4f012600942878a6d001201cc5448a8f152a2a447e59281147a22fc067cc011b561bd434186811182029c14d82ed187501ce04e80930f0a00945368009113e0aac02e807302d60b4c52d80cf149222fc3418681057a230497d8263033d0af6493981a84c7196c2bc9188833f2d14930975107361342067c89f0012009453680930f0a0aac02e8073013a05ac1698a5b1f4e033c2eb8263066a1a0c3408fa71a6e391ca888c0903f60af41b78b27127e067c4da857b09d6176489342d380e6027455d8aef149a22fc0d1c6f50e62167c46092fb21e63f6c226981b1dee44220b5ca6d10120aac0128a6d1fee002482487ff113e024c3c2805d00e602742878aef1bae022486681a314fd022640f881d0d0622f42cf91d3181a3f0a039c09d156a2b9422c8ae1148e3dac2cf86f52a222efc71188bf02d65cc41f28c2906de022403984d28557009428792810125068e43681a284c7231c208926707ca0f8c2b990a6819f024c012850f14da1d44940805d04c61d447d380cf118e499c1f283e3214d098e34085730821068e0d183bf02060394c1888b8833f2d6c7b986d4819f0cd472140938a0a024c0128a6d2d62143ca359272812726a404e802514da5ac4004809315122a4c54a8a910ee212d41a48e9f171a43742bb84010eb60d740cf8263137d024e53696b11a6e299c067809314f9033e0128a6d2d62027453382ab0bae0c5c69b80cf14ca230466d82d31c323dac5f28b27127e3dcc4da91890af634442ec84eb0b7d05361a38c90819f29b4b58800915722c8cb3980cf02990c5eb588d37013a2b8c5708e832a2a0b4c1ab42ab801200945368a67013a5ac418b835305562b249218aec85575ac469b89a9013a22fc16993792a9a0aac3ad8357a6aa04b21a9cd3715c62b8436e8e8305a608321a4ca8f1f8a2a4c54a8a9114de13dc5c691971e5e23041b38239164e3f6c78c4347a34a21aa19ac751065a3dac70c8be50b3e2c9c7e18fdb3035053655d87a902990c5e0128a6d00122ae43c48ab482db13bc4ce829f02d90b9e17683891ffa321a0abc8150dfa168c253815719da562c3448f4c84f3454c64140d78b461954c0340d19486598492d405195624c8c54e4025804a61fc53680510d6a5a32058c7ff1a2e5962056cab90dee2ada028d465004b1414b37802500a202c43ed8c1b066a362c7338279015a4194a3783bf091a43944c68d208163) (ReplayFast.packedGroup 6 0x336c084c2b10af6296207ec007149608f4bd740d981ea28e406c81b1001603f46ba87fb01c903f602b93930615036602b80a70fb6002483497ab0ede07ccaf0962b0f421ffc2b485671a72084c2f940a7800e3e0407c405794ce298c07a800700ae03640518751014e02d407e8be514aa296c52c8f2f232e11d42bd8b27126a133c48f8015037a3dcc70685c70daa04742b240fd88fe001a07ac00914c103663a880a700ae00240058a6101b23a7c33b80db14b628e45328a551f5e05aa06dc1e30bf6183a06cc009014e002c3a88a6101b2295451c8a5b1f5e3cbc8cb8be50b3e3f0c1c881c11ad1036602b8007001206b410440a794ce029c53140b38af60ac2053c0a700ae001c05980f501460d048809753189e06c40308cd7154e2ae406d8cd28167029c02b8007069602cc05191012ea6313c0d88a5b00c2335c55380d901b721ec66a40b38ea2029c1ae80570012002c059810901fa296c53280db147103f6003834b03f20ed405a8009025622dc07e83db05b6368c1c08aa70c1a605c59d41099e2a02ce3a88ae30dce3a0c5239153171a06740cc812c814f002407287fb14c1026e578809680af298c53380b300ae002474f8a6117ca19dc5328a551cb605344c5905880af299c5318009014e02cc52a8a6100ae296c09e8be5232e3cbc49c89b3164e27fc50e86ad0bae202437a8bbf1b56098c7d381fb1fb6233479a40578012298405380b314aa2f948cb8f2f164e27fc00386ad2d020f1445981091062297445b8ec70f56023418f85d30876119409a870f031603b443d887d2062026c02b4109800e0f1487086710cee22dc76384cb0a261b5a059ca67021202cc0038a6314ca396c40183db17ee2e32084ca67014e02cc53180f594ca5f9451c40b380124384059810901ca19dc5728d35000e0ed46ea80f48213299c05380b314c6296c51c89ff143a01c458b8f1310fa2f548bc40b3a1c2002407286770d0e02cc56240f5800e2ccca4780911b61033e8478c3a8167001c0a381c301f1029e53380090166033c87080f5098207e453086810d06027452d8a551e5e24e45db8a6310121bd499e827b014d033e00380cf067e002407a8ba5189e024459983db01ca230c33b8bbf15c9036e3d69153055d033e07a90e114b6299c0048a61000e102c51c8809019e298a04bc097021102ce07a80b301b6298a059c0090412080c00480f503e602ca101c00704060f1400480f5116e43843d586770c861a82101c00901ea080c07290e11aea002c530868314aa299c5318a5b14723cbc13c4213a1fe191a059c0b3041b132c320932d2d35039600383b5116e3b1c07285110f3a57948cd420394b608341018a13141a2a04502420d948e29345408a3e8407168c7a186431ae1078e00488311d3d03d60af80f50012078c101820990624382101c5f70b9e438408a8c5c83c703ec00381d1991631aa0afc00902be43820e1c5f705ad03d600380f901e9062e7f7870e81eb299c27081f90012001c2058e9f14c629840958677056203f47af4009800e3184004406b800e0f149b64009800e48c45368a630012299c0358a5b0b4603f4532406b80d626a4772809d14ce01ac1ae818b01ea29920c5c75114963fd47008cd7108e09a410640fd99b61a4c43540f58f5a084a039d231000d005e2d18e348013001c47b80090bea172c00b90c909221d845e387f2802f00242fa85cb08ca001c9188da48013002463080068013002400388f7182e48c40358073002e2992039cd7515de2bdc2ea8aca80d710f4003401794da200c5b34009800e23dc60b9231115e318445982872eb62f0c5738c68800f1414003800910b2005a003ca57002e01cc51c80f500ba062c00487fd01fa1c1c2d186490b7e3b9c0358c27057a299c8ed8745000e220207ac073002e28e402e818b0ffa22ec43e82ed05de03f415e8ee705fe309c3248a6723b603d43a297868317298407e80170ffa168c00488e328d601cc6ba88810dfa29943ed924081eb3f0c4ce93fe8013005c00482e8800f1bfc380890f000e42c44d69093312e11ea079c88105e245846a8400980e603d400b800901e600cc51c87fd0316298a0d1d07903a1062e52d8a570b46441c5308a670c920cb48ff40f3801201cc51c80f501e6296c02e8a6314ae298453288310e7e499c0b5411792562b8207ac073002e22ec00480f5022e35d444386c70629059e6fe8880822f238c27140f5802e221c4d48073002e28e43fe88bb00121b1c07a94651dc903d64d480d794b6035c440809d14c60bc46f0829481ab19d426a409386b62e12039c505002e221c00b87fd01fa168c03980930fb6059c06a8a610c9216fc232863b09e64dbc52e40d580e64684049c0f314ae045c07a80170ffa03f42d1809300e6059c38385bf01aa20ec52e86731a964f2477f83610316149a06ac5a30b7e29945338a551062297437e8d8501aa499c1b08d5b1625045e07a80fd0126005c3fe83bb1dce01848f38af901da308c52e40f5802e01cc0b38a608127005c039816701e901ce531809300e60be4004811714b6295c00b87fd0b4629842df85c108de29548d5888710622974675926720622b0a07ac7fd001203d452d409394c6295c00b888701fa01cc00b809300661ff42d181170346080c2df85c1184e11bc03091e703620274533883114ba)) (q (ReplayFast.packedGroup 6 0x393c452826f069a034452984a915f9034639f8e2301a203cc2548ac881fb17d434c8b5324fa083207ac60512da5c8ca30404b809629b2075c0af02f1012e06081e51472012c072c0072879012e88694590002029402580e501d6287c51080fd073e41b456a40eb8bea06fc4848a5681cb46d437a8e23269e20ec88686c30b6a089c0df821d0c1238a456a80e51516240450440e58dea03d407580e4844f44345138a211b3231cc7b78935121631e210ec1bf21ea410a025d10d28b21b0c2da88ff00961bd48da821d041e02bc0bc87ab1c62228c5cd88a5022640f40dc82fd13ce24b210ec5f51d3505e647f946110de21c42c690f6809720eca2c80010d861bd47118179143e289c079804b01ea288a0bcd459236a1bd471188ff081620ec00087850b6a06fc68087ab043a29d411a80af153e1be411381bf221a38746418b59136e260427e817921c508d60df904308ca61d210ec1bf2086119468087ab11fe20ec00086c301e661d4057821d044f34ac13b94610c8221c434d90f6843b1bd410ac0f514e103ce37a85a911020bc40794213973e486c641404b91fe34ac93e804b0d3653ec02040cf819e4812107c8ff014d07ee43f82f5204a451449f8b271c22270491c890e83cb030436180a50b6a07ec0f242039906251c4ba821483f73af44d4945922f212a451741e59d7a294c5258a1b2816544445f8ed303d607a4a2989cf114a2e24460835f137d078e3e281c38cae228a0cec19d10dd01ee000807a82df001c54c8a832da60bb41c48d371e965f4c83682930ea625fc0b7413f8f4604fc43882a105c506f60638496835b004c062419da7d21e820c9cddf0c9a1eac11b418f812a010203bc02303760afc7b38313083a0bc40ba944100ed062e6ef8ae082f346dc8868e1d123625544968001037e1be400981cd13e22c5c1858eb902ef22848d941679f76059a0b5c8ff31422f220b3d1b91ed243ba0afc125024e0c4a0aec3db1bfd056e0c38010828f004c0a3414d824e1c447278df6828f2d644968959128a05dc022413d964e0f5c5fe8f8c8277168c0d1413596d236ea01bc0372186083a095c00114e5047677e86d4814b02942824117997632c45d6829b228903f60898e1d1c621a6411c40f98052320c4e4890d0b0211a425084c881eb1cfcbf68e23221a129c07285ab0b5a301443f8a151ede24d4c1b8f4d1c2a247c1998014814b029452d40f3a20e5fb488691b500021a1c70e920519063dbc76f890d08aa1792075c5ab0b5a00a464189ad121a11e48ea40e58e7e5fb4711910d1102441c81282f1228a3dbc2f0838b1ad606fc198921481b73af496440d9820638c413b40a5814a298a06bc6990bfa1654c2a86eb0c8223fcc2c40a59472002c39f80a50183001c53540a78bfa1654c2a86f329f62f22052c59f0dea443498992c719063c7c079409f91fe417c170896d0f5638c43ff946102f22752008c3b3002101eebcd8a6e8013579402081810885001e0038c6300110046af2844480131414003800926ba0042039c61115c1004600480072caa299c03d8009002201cc4d48a390ffa22ec44386c701ad00460048a61000e28e43fe88bb0816221c363818f1aea059c0088ac7022e2202008cf430c92004452e407b801600240038a3911ca2ed40c78d7511660e1c5e1853d263d01ae1a08183010e03aa02bc09f0e4d00463a882592e621bd477b906f1fba16fc722846f0cfe5f1a004ca6d00d600440048007014601ec02b871b14ce001c1e28a612d62296464e896e80af001c00883c526da015a03dc00701b2004653380090022422403d8a5480230044060815f00d6015c004800701ea029c74f86710cfa29743018641099637a49da8867014a0572053c0f503f20044003840b1d3e0b4452c80b32d6901ee004801102be015c30c8a6502b651aa008ca6700ae057c07280c100d60024b408007069601ec07287db115e469c52c8a610af6029c39d8011043a44d426740c180d6015c827815f00ae0304004806b01b618641de8bc70bf604ea060c007023a41945e184910a1627d203dc80d0ede01ea053d065000e2f0c1e384350896142c77c9159044d01ae5338057001201ac05380c101f21fb453080fd1d3e296c5f286832d622954b5a8f2f143a416449a875f13fe2994852871d1fb623346d340fd800e0f1459a8ba508560dfc0818bc70c3103e600380c101b30f14832805681830024035908901823a7433880d900ae04ac52a40d981b203060358009211203040728a548183015c3ed806b001242243fd80090c3229e2053c05721f2015c0048007014e03e407e80c10ee503f607c80a700120b3c07e81e50b9d03f6405880314c903e6053806b1d7e015c00496b101f23e0438d80fd14c2336c338812b14aa5fdc51c40f9814e036600487ec814f015c00480070fb6029c07c848f13be1e8c3ff8e8f10160c1a053c0a700ad01ae02b806b00120364104407b80f6419208ec7db000e2dac07c40d994721d1406c80f5023a3a7c338800b1e2a015c09a81b1025635d452d8cf713fd04d606c80f51d3e19c40058f152d6207e402b8007081604ac6ba96b5056215e42bd8a590ede1c8c003840b0f562f1c4238113052238bc6fc412d88563062095c007076a064c320411d81b25ac407a800b03f2015c004800708163e04168812b01fa) (q (ReplayFast.packedGroup 6 0x29541b98173148e08545628a8f14564bec6cc80230e9a1bf44098cbb214a384a0b9c36f094605cc70c836726a24bec3a6892f129a0ddc1bc8aa71592129c33e8dc886ef123c3b3837706f3333c6ec8a4286ef292c6208b2e86df08fc1b7437394c201ec844820114aa0d4c11f836f1f020304be48a6514b22c6437e8813175a1d2c3988a3917b6387c855829b22110dbe71287ff104e22fc3388677012d0dae09c8dde86cf28bc6678a26840303ec1008a6c85d719342018dde840301ec844840b14aa0804163ca6517662872100c0f914c20d4c33b87d3179a22fcaf583db0ffe2e0436081dd1d6a0ecc1bf407b80f603ea0cec7ff1c4905ce1468cc304d101ee03d8a38822b28f45238239147627747038bd880f703045368353022a08fc03d817314c23e042488489033a08043d587f51bbe0dba100cf81092212240ce87691cf60b7401886a306dd06763b487d3033a09ac6be946101fe5c3c17541738ed23b2c53097c90ce219dc10081730fe908066be8bcb0e4a06c4163407b8d6a01ea08ac115147104b66cb8b1916b1045606080fb06ce0d4c6978201022a29b424484911a5e0b843b4812d0fea0dac1b7c1030ff104b6a3882e10ed235f473d836b12b60e0cac2837f1faa04b412b436b813e298208aca6d06ce0d4c3b48f851a5e08041708114858f256c2e982c700c22bc4b6c8312822b174c08a8a6114ca027c4098c8084030b843b487d31d9608046be8bcb09222a84a38826b01fe1b241bf801f085608ba1b3c35306c33e0407d435fa156320a1abc49104d5019e5d68cc300ce32c2100c7d304010d4e02585048693062429a94710062038ca8b85ba868f1934611433580020302003c0071e8d0cce00387628663001c81042a7800e0a9a196c0072f950c5e003878a862b001c4fc418d800e063210fc007043d0c1e00395b28603001c74b417b800e05ea17fc0070bb50bf6003861a85cf001c30b42d7800e1afa169c00711a90b0e0038420857f001c38140b7800e02da034c00700d10af600393e28563001cb6142af800e4bda155c0071a810a8e00398f28543001c84c4295800e63ba146c0072afd0a1e0038d5e84f3001cbc14277800e158a134c00715f5098e003849a847f001c219423d800e2a6211cc00714a108d60038abe8463001c5804215800e2ba20f7c007161107960038aac837f001c56741b9800e2bca0dbc0071469064e0038a8281f3079406c95e50d5603e20c5c0071a05057e3e58cf2828b213c63b41419a4630fc7848c22826b24b4861829b136604d2082c00703162bca011cc73165e14c4000979b2006366497d8b27126a262c4cc89b912ae1f34011934304e219a40ba84d9139903f645f88a30c4e1e42052c8ff01f9012e0258a6280ab00cc047404b800e29ac39f804b0282041451c80a50b6a051402a8ae4828b1ff42308a66828302942da804b020a1ff451c873f0066030475e8ddf09522b8a082c0e5020a012c53680070e7e1bd40a08a51148e28f48088e1930b62b520a0c0c11076050470f83a7151e229c07981bf02bd050639f86f520222b540a08a8f07ca5e6a0a0c73f0dea404456a8e1914ad04160608a39020a29b205dc881176202ec0e641058e7e000437a9011009602942da91b51c465fb45308e1f15aa24b449880291236320c34191f5128a2edc4d9897b1382230c661823f028a05040c985d7036e041452a82150b6606e40f78ebd1b12514c22b8fd1095d08562d7864d09fa18d20dcc8c307b60792082c87f162e0414c7241b780961cfc37a9011000246d471197ed14c2387c56a868323ea230c0a281930bae0f6c49689b3176e102c44081cd036e06e40fc827b1b12128427594531d7a07946ba41b991860f6c6ba81b903cb036489f81c18fae0e120dccebd22f246720dbc64d1489064e41d86d31e02367452e4105837e562482184d908a2243207cc5110c8d027e33b81928097012c44380c10096027c0528a390e7e1ff436185b501f216a402a8aca81f3299c3df8fb4813f012c019809f01823af4443803314721ff437a873f17363e8c44085a915162e1c564409f8096029451c80c1110e027c42e80331d7a20ec37a873f0ffa1b0c0008b9b28a6041444085a915922a7c53a80f901a22822082c1b9038200cc75e87fd05e20bf445492030cb2320c486823114b1027e0198ebd1a022872025c04b01c9015637a910d0f7e34647da924f114a393c0dc8127151a0d32025c0c10096029402a8a6d0e7e20ec0fc86c30b6a027c0798a3d000212a45378a931a56036432086710d36230c56f804081e71cfc9a791b50dea404407991f507ca4c945ab81b681e71cfc37a8e23269e2b5401c83a3130a44e4453409f8e7e1bd49a791b52022084c52b405594da015402582e111fe20ec06086c3014a027c07980fd147200040f286f5042a29d2079c73f0dea404471182e111fe089c51c8e1d01e63dbc09b868d28c2230c1ed8a5d14aa0414adf88b50b2637d2113c21d0732486210ed10b0e7e1bd471191b51ede3cd490b41e59a560364a3086410c8a4f7434d850b23c904162fa8e31030e0ecc0b5886281f31cfc5cd81b9020a454c65681e505e20bf407c86591151034647f80d083cb361470b8a8c81a3304429a947080ab030475e80a501a217d402a40d181823af44d486c3014a16d439f88a31736) (ReplayFast.packedGroup 6 0x84c4d189c3262209c42c08313017a38820eec3530bea295c1cf8769114a1eac80a85cf0b9635f4b878356824b0d4c41d80b502560c32058c07b03160d74008802506a643240588239147a290432985a3114e228c1d083a325f643f47dd810b84262c9c297852512a24802058c353004a004403d80b080ef2a24512839f114e195c97d8fbb00ee084a058d0c90182296c8e38a56812b27dc00981eb040e1cda03dca6d031600440128353016208e404a8a43264601ec51f40958472102c1ae802506a6049451f809502ba07741a4409584720d4c0128125147e102c1ae809502160d2652089fd0b46478c9648c0f1ef6515a19ac18111fe14d462d8348861b41d452d40b1816203ea146c8ff0c1203440c48535004251c41a493850fd20b7c21280408163062c01280b10d4a07741a98be3030223fc37783f5030223fc2c9947106b2110a0eec6a5030223fc146415d8d4a060447f830c816303040c58011012a02c2085c8ff0c02062456d82d921d63e7a058c83b0402296a04ac02506a602542fa81f111fe312c2e780412bca0b640858359088102562fa81f111fe034462585cf2bca26f203dc07b004a0cb41fa835317c606043b388ff06ba02c48f192c9070e1eac2228d1705be23b46ea809503ba120c39240b1a19223fc2058ab105da1a1c3e98cfd1a2d01ee092876700f6432426088ff08160d7452d815d25921eac058925b15922ecc513415d91fe1c2c82f82e112da51c43fa87ff02ba2302196c18111fe165435285fd0de10c362fa86ec860b1d2c5384303a00612ac6d0427b9146229c1cc8d8720cd09a61c98a5284b706fc99181e483ff29d49918a70834f1bf483380fc824b17f42ca88ff24da1ba40c38bc90fea0b64605411191fe0ecc6938d1e80230044282409f960a1e42008ca6d1472062c1ae809f004a0d4c0088305034e044411e8235037e09a480186fd198e0bbc17892fb1b32045c8a280390e9a1ce44b8827a82231b0c383883b024a096c1cf9313165e31cc97d906d0a62044440990ab1986419c35882b9177224c448d874d176e25d44c2895d03fe05d49b04111959249ac0888f3b262202d4770425b95162a4c7bc86fd1026400c66382ef05e24c4c85583031906096c39c41258d8620ec5448ab115720e7c5978c732156400c97d8d990a6200e481e8985024a0484186936105de0bc43a68116834f069c0604111942249ac138811080cf2a1c0338a92834f009404f818b00220c1452d85d706ba1b0c98997c914ae0e7c59792fb20da47046148a65117a15342a886fd21560ae40d38798860b00941a9818b0fa645fc0c7c30500821a7c04b401186a600940c5818f00220c261ae840b058d0bb65128bb31571063e3e983052bca063c695946080cf1d2c37e8e2300cd0a5e34c88ff03120a3630086ec846f22fc4608d8707d230a20e1c8ff0d32615204fc025013e0d4a0dec74d0e96288a04fc0fb219217d48aa8699025e027c2658115059a4cb436881bd0be504be2fa8699041904ae0318cab1ba504563fa812f10c5027e2fa86991ba60832008c2e10e1623fca388ca10fea061c693801080f71f4c0bc40718572070c64140258a0a01ec03880252ffa07ba012ca6110760d4c383807b013e01c408a908901821974012832c822b04ac55a4071813e01ec1a987071076102c0388ac103de2bac1698a53146e59dc3a693131146229c139838723ba045457e8b191b0a542415c8b591e3e3e5c4c0908680e301c453042018ca6168c0b9cc7d20e901c6060807b013e422452d840b06a61c1c41d865d1946229c1c3807102e6286c6598bb30ce219dc0c98a4a82e71974453838704e61c1c70f81150cba229c8ee840b21e20a320b7cbb313f501c632e88a7194609cc7eb8f452112287c51d874d1766387c935852f268216fc2e3887b00e20c2471d8f24813f141404f8a6c822b20ec3c2926b0a5614bc36685bf0ce2168c0c9409f94c220ec1a9807b013e0454383812b018200961a98707107619746518f45114e3f5c1398025147a4c5497d8b21126a49ac4a0852f268216fc2e3817131c1009632e88a7070e09cc7eb8f4506ba473c98991dd03922a2c01296e52bde1bf44098cc502e5009641d8785004a49ac06c852b0a5e363c36685c70ce2018403886471406144c8e5412b948208d454483172a5e387c9a8839f1bb24bec70c8661126a49ac4a0931104e205c49c14115840207e408a812b207e05ba095c12b046903263388192813f032403d8a5b013e29820c7c0d91a421e8c3d0832b086e094428883b3031d027e1a9876901820d74170840b013e328c32e87ab114e08dc1c38671032628e4146c65d114e3f5c7a291dd14ca1bf44098bad02e736140b98c3b0b4a26dc14b8c8c8327036432385112ddd0326205807b040203240c9828d14820eac11c428d85da00040df828d1e5608d20c9ca730326072453a4201948e08540008a788193102c03d80c90402290411c8a3b149619746518cb31b2e1eec34090bd1e6a2eb2100c40b066a29cc13c819314fa3d1437e881b0d0205cc4538bad00ce26bc49a91dd0e960a6c4488880819301ec51c833506a61f4c3c2876914e609e476587231afa009423281d70b8e50bc03895e10a22142c500834b019101ee03d850482e7387c58c835e80f729b4100807b211216d41a987071076))))) (q (q (q (ReplayFast.packedGroup 6 0x49445f412b8c020b341ba8dd2824b04948d8825d26262d62092c1491336276c1f683ea806f1d144048bbf117e1a341f5932903d600dc83d84c50e6d0376864812e817b1ff407d40b3a0ce027a000c00101810056498892d12ce0052000ca611472102c00080b30ffa193405d81e31146229c3e383a7072a246c4aa81410abd02ce05d8a6d211204aa000c00114c100560e284d9122500060598a390ffa193405d80150002387c8d88ddf0f8a246c4aa814114b9005605d80b30ffa193451c81f901ba217c025870708161d140f188a3114e1f1c3d783a7072a476c5ac8c83126200a449089810752253c4db8967135a049452d8f8114b215ec5b4824111261b5414781ed002a1ccc0e280bd256502ce51c8a6114da07e42058c9306ba387c05d91b101662efa095c809197207f44048bbf117e1a0c34091b11c3e3e9409a8c3a81672f943a2880917d63e9465c868301662d6461d89b1053636ea06ec0c114c2102c06e80b5028628e405d87fd0c9a228c45387c7074e05440958a5c82a3037420580b5110e050e5368a61147202ec4048cb903fa20245df88bf0d061a0470f91b11f4a04d481440dd8182037453041098ca63f7409d40dd99260d7406e8a390ffa002c025870703f202d4003840b0c9a02ec70e8ddf1342229c6fd91db0f8a00a448d892d135a27044aa8923002a049452d8109209e0b444498a9f025719cc77d8d22824b168c77391dd0b7e46cc7f184fc82131c1c2da85fb17820b444498a5881bb030451c8a6114da03ec0fc840b000e037416880bb177e04245f540dd8016387c02580b508161dbc00d8603178206a452d865d114e3d141d280bb04ba40a477e828b0daa01042b690728177001c533402594f63d7453c40078016001a008d0bd17bd001e00882e9000d00460608025000e28e43fe883b0022005c0928a5a802302ec00387fd1472004401283532192037441d80330d86299452b8b2f0f5605443b48cab17961c84391849103ae00c4b8780b90b9d037605d83532192009400388e7002228e401987fd117603741ae878d04be00bc015826b14ca182401083551c3a01c44c48a57073e2cbc3588dd302a606540b08eb90832107452e84ef05220fc206ec0bb06a600940038011147200cc3fe89dd219204ac45280011c3a29f45388a75143e0c1415c84a7174e383ca848689126902c63268ab480c71fd46ed80308023001c17480c1017600940038a390ffa018c00880b1002e296c06e89fe81631ff400b80b116de06f46c282f114ba039e52d8a5902ae2872058c03314c9004603180bb004a001c51c80330ffa0d4c3b480e702860044058414385c23e6c18893f080c702ec3618025000e00cc3fe8353107643240a18a6500c6054637e81bd14ba16a45d896c10d1227fc52c8a1d00ef129c04a406381760d4c0128007147201dc6ba860900c614d46339045031223a49f88445070e37ca0a1c0bb06a600940038a3900661ff4532801101cf1c2c3b483f717c651c4073889d10c900466ba8d850b520042092c65302e502ee060883b06a61c1c00387fd006628e401280bb14c2034637e8b1906d6297205dcae31592193433985a91bbe366c4d086310a4a49aa058ca7d15722e44881407b80260baa012c887000d008e33982c08023000453a4007802200941a98007018228e4011851f1eb601ec8e3815080f729b403d82668047001c5368011004a008c13386870162054469880c102a2194c1338a3916de31fc0a140b18022001c011826714da00941a9807ba1922c1a03bd0c901a20a34010833480473d6c003c011004a1b0c1a98707107601ec03b8007017609a4058818b18e6194c0118ac08177096c0f740b18e0e20ec0588a9b15a22abc1cf85a90e96129c45388a50cae19645d38c750d12049449c8b27007224d45ac89f3057242bc05d4125873e2aac14e90af24d502c605885b50d861c1c41d8023873e31cc45281250cae196487e92fb173e2f444d189c31906008c2c0827126862a7c3628312824b38746398b2f1f764bec5cf865712ae0a1464140b195164c8c543400780ee01ec008802506a61c1c26090c9000e294c11c8a3d1482290c32986871ef2481466f903307c60f941814007a192001c44b81ee800f4324058823d037e08d434392052006001c45f83e307ca12ac39682c9127102c641d90c90316471c86486c30e0e20ec558925b1026008a03bca6d00f600440588077024a08e451e8a3f1482194c60788a707420772092c07700f60044060883b024a062e1008a8880ef28e401285f506a601ec0088707107601dc0608e1d14ae0e7c6398b2f25f6195c5e885cf24d6287403081bb062501de01280770bea02c4352803d00f603041a9876914ae0e7c45287ab202a173c65586072ed217ca058c0c1016228e20bfc52f074249aa058c02506a643242ca807700f600440588125873e1c12058c5fd0d4a0bfc54485a318fa280c0bf86ea80ef29b451c8125016201ec0c58011004a0d4c06081bd0d8620ec70e90fd040e0804512807715122a7418b839f25f63eec4fb8657289a2c9c2509446840f0d74103806725f62f4453242078bea1f4ca308ead26d24554a558e712e1d077697d8212824b02c403d8011004a030436183530e0e20ec09281dd21fa08045038a89153a0c5c480839f165e4bec3a58657126a) (ReplayFast.packedGroup 6 0x2fc53287d3032e02ac5ca802b03ae50bc3208513126d02fe4098815046d02ae00087f50bae02ac01880bf08ca124c5928fb30ffe518425288bf026e30a202fca5500be07420f8c0f70e41075e00092fd012219020e8ca61095a299a0c1c00104c60d040519539025a00ac1e180870306543c702412d825a02ae8a8819680bf000402f80270022295448c883b0816361c52c81d113fe02ac0eb87d3032e00ac0ee872903622874b5d8a611d763d147eb826d11450776af085430925075e00081f30fea065c5ca803103b65ddc578820c83a300040088a55068202ac0e7c7d3032e0f52055cd8714c242f405541978a165d7c116412d80022e5427d405f804e004452a87671b0e39840cb811300be2984055d19726a22c9c0968a6480bf00043b389190fa63b2c391915908ca120c0d881d31dd614440218081126e017c0558a1d00825184b5d8a6114b6620c16c82b51e8a3f5c2df8233164e21ec43f85a521963f6a0cbc001313200c2013ca550022009c0cb81af039b3efc53341af800217d459b94ab005e0f040ed88ff0fea0b7c72c82891faa2e5c0d78bc91726312c9f28496832f102c0abca61025f001c0ab4027802205dc7c0812f00223e040bb85b514aa102c3838197038a27fc52c8027095a2982013c02715c90716a9c81bf90f200020cbc00102ee3e042da840b0e0e20ec48c89ff14b22984013c0071b0e42f48cb9351164e24d44a18963134a25fc50e8013215a01140f48197004e0e5c71086cb114d065e00381c721c505dea758000823f202497f4117977e2f5c08b92f1175a4b5c298926a822f0f84992405d910246ac39f86f5306a0bd48128f991b0e045c11281fa80970e5c454401181f6298c53680c10022295435a804b14b6065c52b401194c629b4008804b220a295452d8a670d8646d4113811f0d32441402e8297003e27fc0dd873f0dea296423a8cd3143a06d49048177244506ee00088ff05c2053c720818a8353001c8f1895f23c101761078ebc8023102c5318a6d00961bd439f9011002201720cbc38f17ae4c94332910b1e9634dc8368853082d06562d1865323c246ac0328e8883171eac75e946110e905de65289c2823f1cfc37a901111462294a298399069a11bc64185b71ab5017600382a714e629e413c8a7b10765fb46519351114e358c08f8f451269012e0608a6d00ba012c0bb817314a905de00094590bea1a642e785cb08ca5b6c26582192142144c32089ab0e8257b40e782492075017602e80c082eb00040ea81cb0cbd054e00082e1191e0cfc2fa98eb059630bc2c98b3f196a060462595bf274e08a202eca6d009617d40a9805d02e7089c5314153800207e41538a8514f620ec0798a6f191e172c000873f05c20cfc37a846528a61c4c3d58ebd0362417c11490a103ce3f544dd951080bb00040fc804b2f8201740a9809d01ae503a0a9c0010bea172c23297c10d32054c42094530f7e132c58180d72141054e2fa85cb08ca1b0c2eb96db02a60e3c7a5906d1a6e0f8420b8555052630a20a9c0010bea172cbe08699099608648508c6b01ae4a2202ec04b054e01740528a6e809703040258a5514da516453180bba21600460088a60809707e4025805d071e02ec000838f08161ad42eb8bd729d64bc4298841480972954025815314c6089c53641538002054c0e8940e82a7000419f815318d600bc285826104321914baf85e71675054e4d4815314c505860038af515c2055e3268b1082a7000499d8afd15c6404400840bb914e193432c8aeb043a2b8202ec2a7150a29ec41d80f280972a445378a9b151e1cfc5f3400785f2000628280c10176001c51c8157073e000402e804b0e0e1ff43a281e3114e193432c91b1165e2d64496812112b2054c0b09079061605cc162901b083a213ca26817482e70ca40cb416190fa0734b4c873082af000452b4153910e001e2828a6d0002295c05d80c11472001c361839f00020174404874516622efc0a988bf114e0f8c3328667125a2d648848b2f12ca4064398911f0c5244620a9c39f000201743a28b31114e054c3e28b2e82432d3c41f812116b1054e1cf906d1ed620243a2821302a640f41628c7882a7084c81e8e1510fa0bbc3ad8e231229001e060800714da000451c8a67236243845308e1f0d0600540a8cf6b14ad050e1d88e2a826b1a643bc412b8ce2027a000c0010a09049641a80348213377c4518653156900de52e81c914b500565f28b27217e2d62000c0010181002e3a28a151b0e2d02000c00b14720054649804b01761d148d8812503c63874496800114ba16a4c2581cd034636145b38a65006e042452d403787ee02e40f88dd5202a010a000c1250002324c20586c30176012c383835d006e1ffc4008a6d11d60fdc809986714c900de70e874503c646c42148809177e51f445f814916b2320c498892d13362c9c4a789b712ce10040f6829b006e3ae43ad81c510fa1bfc185830f09fa05da092c7fd01f600560008c93110e04941ae80bb0d86102c00a8a6d1c3a46c40f18a1d16b2266c01b4015910e012c53681f91c3a46c43a281e306ba1c1c2058809177e51f445f86710d1a30ec00a9329031218042b686ea802b1d144ff8c3b03da0a6c00a86ff0eb504960008c930ffa012c05d8a6d0bae0d74361840b177e0f6c0928a5b02560372092cbbf1012)) (q (ReplayFast.packedGroup 6 0x194c3e388a28087009401180110ffa010cabd865305fe29cc55b93371575010e0218023004a00443fe804d00d2296a026caef157625a455440438816009400887fd00ee012c0f18043110e42dc02680698ca60782026cab7009a281a012c02300221ff403480ef05a2009453381e3110e295485b8a5914ae2f5c978838f024204cc4ff8a5d1866371cc258ba70e0245b2012c001004603bc16880cd004a00443fe866b01ee008452c817714ba16a41168d2d14ca02640718e8681df03348648024819b008c0348a6314ce1efc2a7406980d2008c00880cd14ce295400087fd0e9e01b40df80f70cf5033601290c900d101b65329687100205a2034c011004a06540118a670816010c85b87fd03c627fc4438a63009b1efc68c8d9f212a19646418935211e2972021c023013a00443fe81e314f64efc37a8d19114a196408b4025818200443fe8069004a010c02688870c9a0a8c76e8ceb0bd22a247968cca80d3008c012804300221ff45728a8f14f228340f18bd7071e196485b813303e6320c49a8887174e2b12026c0250086008c00887fd0c9a013406686e1110e3b72012ca61004a00443fe864d0096221c3a44025804a008c00887fd00d2042453084c10e0e102c3fe864d177a09cc0b190bd14ce37ec86091db0f8a26bc4db8b59125a269c3a283a900da612c2d48673223501b68ed83a914b6168c2df84eb2cce11ea034ca61009b009400887fd0c9a008c6ef8bbd04e63e0452a8a670f8a29742d486731a96308c09c863108aa1c04077404b8046299a012c011004629843fe80250c9a42f46ef8bbd04e6221c18a85a91a4619cc611804d0d9a0d9429581a31259010e060804b00d2010c05a802300221ff4205807701ee01b408487ab03ce078c3e3816303fa2ad432985a3129107f632690bd14b215ec10286d50cf23bf20f3d0751575058e53f8a73016f09740d4406d8002008c03b80110e9e4ad2034c02300221ff405b807700d1010e000802300221ff402180b703b219ac03687ab0e52119411b92f5044902deabd80250c9a2b94547933715c1010e00080110ffa010c0ec866b02121eac394846500221ff405b92f5156902de00080110ffa2ef41c3936c8087008c02180110ffa01a60398177021201a405b80d194162b9205bc02300221ff432680b71af2298a034c069154901ce039806914c234a418a40699552118455140438002008c00887fd00fa634407880692af6194c11240238182008c068874b14b1008e021801100661ff40118a5514ca296452b881517ae0e3c5558d970cae19640b18b4481cf129c5d3820c80470044019804303ce081c01180e70ffa43240fe402380221ff411c823d0046093c5eb838f0c9a19640f98ae3158a0ae45558ba71269008e5498a8f00462a2a11eca6f14fa29e453a824f16321bf409c4239941a1934151423784f24234539422d816a00443fe86fd14aa297452c85a9094e2e9c63a8f331a5a0a7434482f51ad507ee00087692559079e000801103f602d4021803310761ff4be0888703ce41d45448ab915622f5c1c78d971556058c5d38659126a01c20fdc00101a202d400887fd03f653ac77842259512240c55a4219a9e60002068c04301ce0344864821180221ff40fec2d70e09012e00887fd14c20b5c5de40438002039c48c8043009501de0518000809700040738919002200cc41d87fd03fa0344361804b040e299452c881513fe287403b8a5c841b423c04a404b8002004406881fd01ce246401987fd2192221c00b8a5513fe299437e8d8514ba0bcc17a8bb1211e296c50e865319965424037893508d60ae40254201a0ea281a068c0110066081c53080110ffa0344532407b902a542403d41fd800202d400883cd03f7004441d830d0ff9079e83a8a7280ef423c03b40e7802200cc75e80e70a9d0656be0800081cf039ca2c8011281e21740fd81fc81cf00440198ebd03f608040f389a90ffa298c0738a5513fe296c50e90570329081e443801081cf004401987fd16de221c00b8a651102297452a82f501cd079e0088001040e2174170833f006626a43fe8a63173606c411481e70e661ffc9ac820d2dd6161c5bf8671002e3772106c00126b207da103c001067e062439e899e840307ec00881fd80663af408487fc83f700440198ebd14c6514c23280b90b95045e0038a7b2022468a008c0110181009e5df81e316620f8c109401194da009c35a801103f62954383811683f7009c52b41f387be4b4a0ebc6990bae1b0c9398ea517e61ffc40f84370f461e84614850b0a2204dc020947b048a091c01841d1986e00020e6d003306d009e01380c0832f00042fa8b371d0e3e0407b4169914622943718d050dfa0d8c3158880804f009c536410d892200bc3ee811b0002346c0b48728804f009c07d40bf84220002055cab12ce22ad2013c02709ba000401380111232010a02fc397190649ac35d8f7480871d3450e402794aa010c0e68043004e295400887071076296c85d865323c64b242d183970b7e14bc13d926a808700040138a550022017c34c80ab21c2299c52d8d87101210a45df90b704ba043485d8a6516b23cd480c85411c464bac42586ff0e021eac15b890d2c56144c2858043172a4bf478d88330c8102ae0008a550bae017c3618699004e004448c81c3143a29646c3829713fe) (q (ReplayFast.packedGroup 6 0xebc5e783f711d25c1a02aca5b03f2503c41d805520ea004202ac007120e3af40478ca32a96199c332864303490046000800b075e036407c8b3318ae0f6c06488c28017004402a800b019501ae62380008017004402a8b150182000407a866b03b2296c000800b0ffa194c0088327114e0e1c44d832480ab004402a8ebf018203d402a800b0ffa0044193806b14b6168c32980a311d6062408385bf114e11941c38bdd02021ca2083c06b14b6002c05a8106814700040358a5b0146296400587fd0ca6295405a840b14c2041c53382050af604244538c0f0cf21f1c1cc811c820f1ff441d907481eb030400587fd00d6296c329810700d6002c06dca5b0ffa00cc06d406b832a0004005801101161ff41938a610c9a52cc45340558002002c3fe806b0182296c2d1865300aa07642df8465235d0156531800b0ffa03040358a5b0ca6346402a8a66815335e410a406d9d7a0422035c00100d606fc48c80c114ce2954005806d0ff901ae035809d0182299c53186f50f7e0044060832700a101ae0058011064e00cc4d480c114c61cfc75e805180024ce4452402581520c0419c821e8017002c53680252f42299a021ca250676281a005c01100163afc000800b004a028c0108011018229b452a813300a20c9c02180f701ea01ac52d8a6714b229748c28a15036501ae00081890fbe4a6c300806b123a454471940f5804a0304536813300a2102c07a8157030504b6111884c823f29b415582c3055e19f40e4833080a3002c0088ebf004a002c008832700a2008408f8177041229b208fc00103123452005c1f908160094005813302720b440608a6d14b6438452a90bb1b0e299c404811f04ba23045ac8df92032212a021c0250057299c2148a648017000401581f9004a00441938a6d01ca2c7c86481bf2d62010cbb096b314b2002c52e404380020764190808d0bea010ca55402b804a29b453090e10cfa2974000802514da004453083270182039409c90e10cee07640a78a5b2a72328c09687ab005a00ac0ee8728829f009406080e5038a04e6000876f213504ce01280e481eb008c06040e9800214e434e40cda2b6000202ed075009b04bc55a402580220c9c0128b150d6a29b402680cd01d2086452a8a5d14c656e452d86f500b903a600097c1019503362b88a6c809b000400880cb162a033430080e90ed207648908b93030a013446140e98022033406580c1032a522c41d8a5714aa296c83a92f106e21eac0eb40cd81821e540088177019502a67548a9a80bf1e843d1813f0a1614440c894f8804b0094060405184160002012c0011076004402f80a9004a033475f8a6d016a028c647907500a1033600080250152017c47f8011064e3afc53680a30312008405d8e65088e2e541ed85930ed902ee0008c8f05b202c4066907f0d2902c634d8280804b0004054805f123202c45368a6301d2417c01287ab017503a611381fe804b0b8447f859512da1dd430280f513a61ba401288388163000448c82e100be23fc008832701d229b409981390b2a1dd405841398002017c48c80e90266004453682e1015223fc193940f003e053c4528387264e0b2c0c0963f0812300c1598229085a06c44d487112b2104ce00082e111fe1eac82f801f029e06ec34f818a81d30004054805f00220c9c0518c8f1f36267c1ed8b950b26589434a40b1914a0e1c09c40a98002017c47f8011064e02c475f80a30c02062401080e901522b6c16c8133089104ee51b833b143104e643b9309088103be6fe814c8163000402f8011064e24640778a6d027204ec0b980b0827723fc4b687ff117e19c4c2a4139800204e417088ff0bea2cdc0ba8153045258fc601818121d631aa09cc0010c0206244cf8133a1d62e52077c0011232017c00883270d3203bc05281c3003e06ec536800100be007c0a7891905c223fc0088327114a0e1c37782cb03020f6cb1f84091182300c1598229085a06c44d4964f2ca2334cb2c40ef800234244cf40bb91464b2432c8a73043a2ada02fc0fb0816004409d8ebf016a29b4530827d0276004475f817714aa42f405d8707016a102c41d919702721a0407796b91146017c3dd8a6480bf228c02f88a681df00040088ebf064e073a05dc0010276004475f80a3037a29540778ae101762baa077c0010276004475f80a3015e05dc05a8a55081629b409c86710d0203bc09987ff0996510c28580311c620b7c4c8413394c604cc460413b8002295448c8a6d14c242f48cb8a6326a2360209cc2bf086104ce340890482431d9c6e841178b16209443940ef9d7a42f404788a505a65aac3308397232e320c79a8f7481c731ac00040e18eae3a52066c00111fe0d041a7818905b20b7c69384430082056434f80e10d2a021cb6740b194e229cc4b48a7a81332b0403f885115a101a632980b0809b19c4431404b8f7e298a021c02f18d500de5858000804b00fc01d8624804729b401b8a60802303040088025042100460008043004a008c00887fd1176012c44386c714b6194c8f091e30b7e228c030838708ca1eaca8781f0809700040218707004a008c00887fd117613040258069110e1b1c02690b714b6194c2e0825d23c642ec45185bf00c20e1c49687ab190a0c8c8ac84f302760d94a49404d88160132034c04b002200943fe8a5b0ca65a0a026ca7302c6) (ReplayFast.packedGroup 6 0x5ce00381c682d30c8c0004163863e000203ac00700e905661db800082a70ee4000414f875e00020a4c31b000104e618c80008267076c000411d83a60002085c1d90001041e0e5800081b70cfc0004099868a000202fc0c10036017c0ca80da80ef4034451405f80be0302036c8870035017e000801b00663af43fe806d008e516445188a50c9a0e1c5709247195d011e5fc8000803703045368047003607ec0de805f0016006c41d80770132037c07d4101816a41d206fc0010c02022ca7282cd0922600a03bc00100be006c004883b047e0264a758077033a202a03fca9f1e7e2b2445f88151851019e005835d00cd017e02f80fa80ef20c4be4405f8016011c004805f00ee23043ff968d170204d203bc6c30bae002c1ed807714ca5f2452b8a59102a05246b9407781b244a409a405f8012006c0fd8b15047e05dc03b8bf311821ffc02f964f2bde3adcac78e1925da2c84532405f8fa6017a03bca5b14ae0f8c1f2931514c20afc6518fd7114e24d4139840f1c12320a023c01b107602d4827807f008e01da043cb510001011e00d807f209e1c1c41d8a5b000e002405a800b06ba168c32992c923c609cc52b8fbb262a021c5f98b2124d6278c29785250b8a46cc02380de810f4c547dd92c923c609cc2d1865300160d741f190fd021501fe043800b003602a403f40e18e9a28aa043c01b209e002c00480a3000208fc078807f0fa6017406c812100be1464395946080ff00043b38e6131324a740188103010e4bf4ac6401b818229b4080801b01c22dcc03f883b0176403445388a304e602d40839075156d041e00480b520ea0324544410180025f0403f40e1803620ec05a80e1020201dc004945901ea228c5318009114e09cc52b80c99f760322080c00100fe184c95a40f58ca60bfc32b8a25156e03be82b97e30425038603f801b14da008405dc00b01c202ec45340e1800e5164005835d0152298c75e89a914b6393c45290110cce468c53280c79c462ee205dc08f070e0364ac2818e80ff002441d80b50176031c03f8a6d0002006c05d80af0012031c11f800b14b203844538387195e61bc1be81550d7a2d1c15240e180021934a758758818f006c05d8b73001220ec070807d001202d457a8a3715360cdc06340e1800253ac07d40bb817629b2063caeb2f6e0634560817b22ae229c98a815f190624844e28de30e1a06d478f85be817720ec05d80c7013103261d18ad4818f02d40bb822b10160a7c45e8a6114ba377c531864d04fa16a4c3c8e388177002400d802100fb5164041807d1ff1020e5448a25156e2ad470c97e320ae5edc0418ad480436344000401b8182008400d80012f82028e41d8099816a0c32010c00100360d1441d80b500422bac32688a720ea0e1c8a78ac08043008400d80a3001220ec05a90750131028e0008345229e0e1c1a8407fa0ea026456040218042006a03bd0751581008641d80b520ea008200dc0c10002002c03b97c1003602a4051807f15ea038455740a3a81e028a056cab7015a0532051c001001602a475e97c10d860d140fc80a30d3218044528387010a190499685f3063a0c7c06381d51066164c37540a980020364322818f0a160da200dc00100ee5f0400d87750c2616544be84f108ba0f4c0428ea70995028e0038ebd114a023c09389a92b2203bc9638711202231ec2db93df10b62a9a03bc009014629b403b807d8016004402ec00101b20172008c00b01b200441c1958506fe0f6c5fa84071182191c0ac87ff00f9028e00083450016453c1c3929d03825b8a04cd40f15122adc54e8ab51bfa61e4bdb8fc91c324d3c7b78083b11e198a03ec5130f3a03341954077ad76023a02ec2531b1e4a743eb844a80430004c688a5a802300040058387253a070448340098002002c1d78341002248fc12a83d9063e00b428c80090ffa222c5e783f7021e46640be8275087d002606080010682002c1d7831f00c25d4c004802100ab478452d402180020d0400583af00220c7c12a85190042062469581df2bca010413f9198804300041a0800b075e004418f82550a3248fc28383d9005e0c74243846314da098c70295df02fa52940208441254a12dc0414009800200441a0800b247e0ebc18f82550a32121cba9840b016a20ec3f3802100ba062447f8593270a0024280853e80430004008800b075e0d0491f831f04aa1464243850708c603ec2f584ca8023002c0088055004200041a083af0ffa2f3c1fb919930de09d4192843f010e05f457f40558002002cba983af00fa296c03b81b903ca01543fe83f7013202a202ac00100165d4c52d807d00ee0794173801103720d041d782870146015417e8061064a06c415e4055800207bc03e81e503720ac402a93cb0529028e00081ef001601f40f2823103f20d041d780b5042a0b6c18340778002002cba98a5b00220ebc20580b500421ff41fb8077013323ac3be407780160d7408481e70f8a1f1c0d4405580020d041d79737026900860728011818200040058055111620ecba98341075e02d403b802116e600440c488ff069e4e1422183db07ea2b6c05d809920ea481455840119076102c005835d0146004402ed07500ba2b02051c007011e241caa58fb1024e5aac37b9011195a468a02ac00100165d4c1a083af016a01f44cf80a300aa0302051c00105c2)))) (q (q (ReplayFast.packedGroup 6 0x2b1c847930506862e9c5a240978dea02e486d40939146229409385b5001240440d2871121b624b40e982cf134e0014260847880db007c07d403d81b6008401e89a900a30144531403d8016038c0a780db041601b4115848503e206c40c1801f0042142423180fb0ffa077c087803d097a55dc042cb9b0209007e443801e80eb2bbc57a842915d9007e0728021003e26a403a80771146436c32685f514c101de4d48af515da559407e40759352175c01085b503f2228c5318073914a049c38890111c9e074c48d85b30336220200fc01f107600840fc80090016006c06588a30cae1964452807315ea2a4487e8fbb25f615ba039c8a30cb2195c32681a508ca172c2fa8a8f01e62baa00fc0210016053c06d820b01c607c403681b10456007c4d48073043e17d4388810480e7002c0eb80e30416053c00480a50a0e56346e584cb02f61aacaf2401f81c61f5c00f402180963af4010803314cd01b60eb821880430084533405f867203ca010cebd0f56008407d8009003e032a010c02101f500b6004800b06ba2a6c5018a91151643f4012d34f019d008675e80210f56007c0058ebd038a1eac2da81f90012295c02f8af514321f2c3e486f500da00b445383870746057c496894500e600945754073938a05c4675804506da1b5426f80d4805b00b475e87ab0c9a2bac2fa811b043e172c85092a080db1f240048a190f56002c0c88031022602340af816902c607fc8aa89c5042e08fc5758e7b0c9a05c4260836c80bf03cc5314025a2aa002c72a8253001e1214284842319ba118a00fc00b038a00240a780db05c2082c0718219045645fc242850908c607dc5f484b32bca007c10e8e8d045d008675e87ab03f20024005802115de57d402f802501e62a5202fc14f01b6082c07181d7043208ac20f9295012e121475540218016002405481c5038203640c880e300620dfc0468f108037070406c81912b0a026a004c009018100569928b44801301cc52d800900424b22004c7fd14da006c0398009002a021450e805f01464c147e59038808f2b042148ab8802b008400a819500ee011c0108092808f1ff40368015032a07e402f8021008e1b0c004801b05860abc452918b013a01d44208a9b0506367c1d0841302590276004801b00be1ff402382c304ba0084452918b0b42002c1ae84db00ea210454d816d0dea493c6068cc70133066c0e940758042002400d88a52316168494490251ed60e8440b406d80be0084023800900362c0c54a8acb114a0e1c1d083a3044a366456a8aee80bf006c036809c8043011c0108073016a005c04c80750f5e1f143e388a700be01cc52d40b580e61ff404287c714da028e02380090036438452d8a5d29861a442d08151102d026600d80b503cd021600d8a66804300843d580470036002c04c8209021603c40fd81bb0e52018423284872bc2076c95096132c3a170a039c1950029008600a801b032a20ac01087fd00960402036c2d101e2022a023c00b00360054023807301be002445188a5070e403430087fd0d3201b4042864104ee1bb429b810303f600c4069813302d1024e6df822481171d147934073816a002c004801b002a011c3d5806d01be079c3e287af00e601d4453827314b6168c02f407580122c5400a86c3003602d432986570cb20bfc4508abb144a1f1c162891b12ba0512039c00b0012006c00a80470f5601b406f80b50132042c11280f103f606ec1c381e70e521ebc24395e103b64a848f18ab880db1ff413b86990c0202143208d2b0dda1ba408185330aae06440fd80310082034c099824303960a22023c8870043006c0724015803602d400a8021008e01a400b810903ce229c3e287af0f8e296c02fc0b50b82048c014892d138225144248074808f1ff400a80fa8043005401080bd008e298400d904f01ee022c3268ddf114e1eac1c38bcb03fa0cbc004801b1bbe1934453827315962a2c06181e31fe5011e004801b002a008405e809d00e613040238ae114562a3c57280d11b3e165a023c01b00160d7432683151bbe308c0a088a70ce616a408c895504e618c4292891a8043022c00a801b0016082402381b90042073c08387ab1bc2064403980e90a160b542428bae802b0bec0bb80090036295c5308a6714b60afc7a293051ed64c5400a401b8182006c02f819501461ff202fc01b0ffa20ec05a830d00be413c00d806d0575001e00381468003024c00041a5800e0692116c715000108ae2298000845333e4000422798620002112c3d90001088e5f08000843f2f4c000421d85960002078c0f10001086e3a08000843336c4000421196360002106cd130001082e1f38000841319ac0004207849a0002102d199000107fe10d800083fb4bf400041fba47e00020f9ce5d000107c619e800083df2e6400041e18fbe00020efcbcf00010776743800081030204000400f801e00020edc5190001076659b8000808b001c02241d790d2000202cc0590001075614c800083a7001c9ef41cfa6e600020e5d59900010726ade8000838f001c8d141c5b16600020e1c69d000106fe644800083774dc400041b9abfe00020d9d6370001068e3108000833b001ca2b4191a53a00020c4d29f00010616003893283073b0400041819b6600020becc2d000105ee6158000811b0234000408b811600020bacb330001) (ReplayFast.packedGroup 6 0x12c45188a5010a196413781c68023000c0198ebd000a00244d4802308160d6c0284003800a002c1ae80111d7a26a400180751d02228c09390110e1e393c5ac81c7190626dc00f96b11d3e5ad404b82f707ca0f8c5c4813d15ed007e51b8b0311622bf2001c0111d7a00140168003003e102c01a88a2803f010c0164003805a00444d48ebd000a0024005835d0b6a011c03b801f1146229438886570cb20e1c1d081b1125a05a438789a700c2025c51b8a1915fa06d4a848eb90406596c001804f256e11e2023c02d0816010e00889a91d7a002c1ae88a5011e195c32c80a2805b00444d48ebd000a002401680430552007c45188a50742049c0238049158228dc50c86b315fa1b1c56886652a1216f45d88b5924662c9a024c0470086001401680bb00223af445182a12a96012464b80aa808f004475e802d0086228c4d480471c9e0134024818c809b004475e802d0012011c45188a513521b0c34c80d7015a31ec5539659013d01260028ebd114a007c1d088a313520a84063808280870014008802d08160294005835d05da2b02016c00b002226a475e835d0b6a00b445188a5024e007c1d080470e1e1c44727814d0086119449689310d86070c4d38093098206d423c8003030a3f8a023c9a91d7a2bd457695650256330a021c5d7114a0e8400481270b6a1c3c86d814d00e611942fb85d300c2010c50c83c9155d010e70c8ad4803f007c548402d80220096205802394c6007e4d48ebd00160d7445188a52022393c09381c680230044072401b82e238649888bff25f6382a008c785000a0024008801b003e005c01280210046281c55b8a251562102c8da803516f100960048005158228dc57a8a1902762b443298cdf19961bd423b846f00de019491787111c76487c5d3815f164d008e004800b06ba00845038ac1156e37f455898350049007e00580a90046001400482a90022006c00f8ac1146e2bd450c8aeb15362b440c6953b19964c5437a82592f526194663846f009248d2011c00b0022006c205814f013a064c0588022803700443c28005003600b401a88a3114e09cc0108a891582032455b403581ea310a016c00b01b200b409a815930d100b600d80050012175c008883b003e2b0451b8af514322bac54d818d22ae1bd4675817130ca4c540cf86d516da151c780401f8022001403e401b8016053c00287850022102c07c801f02d623fc00d809d0012228c45387ab04e600b419685950bfa5184020818b0de211f4273843900b100b600287850022102c00f883b001202bc010820102f2010c5608ab7144a2a7409b90fd002603147b7401f80420134560401b801603e420580090ca601a432686570cb2281c0218ac1156e289447f80a7006a2a72008c83b00160024002801d003e0aa4008801b005a011c361835b00be195c04c806d0fae075204cc09925f6084cc3c8ac726462a9204cc009146e286456880e7155d025e7dd8ad480db18142ca821b26d2518442b8d48808f00b400280090016011c45188a70ef60e1c3e78af519f62baa023c64d0cb22b145708a2b15d6366482b8ad48037070406c8191008e0e0a008c01f0016001400d85f503b238c40fa91550b960044c7e825322fe05240aa401b8016006c00f800500be193432b8a8f15c228ac0778aea80bf001400588a3114e1eac1c3929502aa011ec3781a2803f007c07d4029829e07bc1fa8130803f0014005840b01f2011c45188a70f5600a402f85f7003d017e0048ebf00a6002c1ae88a302c21f240ce805f025e29b202fca0d035a2a8a029ca37025e28aa023c00b01f2002475f840b0b6a193432b8659003e17dc2fa8aa315c228ac5758a0d006b415c003402982ba083c075401f8016172c2e7808d1c620044758825303de5182008c21f043600c41258560800b007c00280110ffa26a40fc88871d7a023c04b8ad6802300143fe8785002200862d1865300160d7403688a70b7e0e8c1d091e1114614bc014891b138225548d9844f0249004600f8a5a800b007c0fc8021000a3af44d480351076011c03a80111d02228c5a183a3074219940e9819b0b6e220201ac00513523af4010801f03f2228c4528a6300be049c2db89ed20221c4404c8880800b0014072401186022a6a002c021003e02e43c281f9001620ec02f80110012002c1ae802d002e194c8f091e304024c541d085bf11460194297919f24d600a448d8005071a45f44e08955006a154402940b981ca175c3c28021003e07e441d80b900be194c2d191e3114609cc83a806d23c2423498a80650a5e49ac744892d16da45f4384846f034226cc2a5873480bf00245038a891582017c55b405389fa014a05cc00b0042007c008c0a900ba00445364021803e102c52d80a50016027400f802114b6102c03680b9031e047a036c65300da228a05cc00b029e02d606c8193311205d2010c40b003e296c01080a593523af4005835d1146199c33288a50147071c808826515ea2bb4ab286e28043007c52d80212592002c04d809d87e609441024021803e296c205802100db168c329800b06ba229c2df8273007b14bc0d44021801603e4072401f80da1ff400f802103f200f44d488a314c6025e32c86570e2240440e9819b033222042d4862b0f2e2b2201ec06d0ffa00f400f8021001200cc45186570cb2025c5078aef1522)) (q (ReplayFast.packedGroup 6 0x45a003c0050006001c006801705a200640454017800a000c39d800b009206f424785d3001f023405f400d800a000c39d8009001607740a9808d0451001e0028003001606041b081bc800b0284001c0c1001a001c00287fd00060024007822900c20152007c005001a1ff41c38704801b005c0058005004e001c004802f00461ff40018021045200b4046810b003200d41ff83fd2ba6505c03c800f001a263425d8895070600c42488585045a1bbc5c188d2801f0234035800f021e448a01ac027000e00bc00580050046000c0048021005a006401a87fd2c22486c0858229011a0df41bf82331faa03b401c85a92d82423c53389e30d0a4c145ac8b27051600ecbf48031092208b43d583428077389c035403995962b241998e78806b00245088a13141230d45024021870e22943d58222802f00140138007005e008c3fe8a5714ce486c98281e314ba246c4aa8017004219cc2398ae2805f002c0018049005a06443f38222805b002c001800500120d6c01787fd0452068c046811d005a2be4367805a805b1ff41be837f04ae016c01d810e804f001c00280030012002c0198027005a08a4046810d03ba45440188133049600bc1448221034500b60c881530219009e00380050066221c3fe8a6714ae4c140f1921b1236255400b8831004300143fe94b114c1005e004800b06ba2824506864d0281001e00580050ffa000c004814f03be0fdc0c08205003a008413a802d012207f40b481bf000e06ac6ca803f0076009c44388eb02b6005c22288dd021e00c433886df0db6146c6a692b11bb9001e001802d0016060400283f7040a008413a814f013a001c4758842800f00143fe840b0042001c0f1800b06ba04243e381a914b500b6001800b030200141fb8205004209d40ef814f0ffa009c4758821088a04a44c6810f001e06fc9288030804f008c005800503be03b43fe8a5d068e2982011c88700090086005800507ee08140ef814f00060024019888711d2008404881fd02d206fc6ca81ab11ba00fc16c9385110a1b7c0ad87f527a9008600288e90066002c1fb820503be1ff40018009002a04a40a58dcb0fea2634087820d055a095c00781be802b053c222938505be06ac0b4808d1d69001606080050006005400480ca802b002c00481811d7d004e00a8013157100560b3807105724d5a003c02d157500165368005005629b400380fa8027194c8f192c902fe4232003c013000a001c533802714ad001e009800b06ba102c0038a5b23c64b2413980b70059001e001800b0302102c0098005001216d40cb8f8101ee04bc0ee805308b22b945068aa302264bfc0f1800680270014001800b21c219c453380151a6a004a00ac50b0fba107c9508647254a256a009c19106fe0df4081988a800b03ec009802100060054536883b000a5f243388a57262a299468586fd102602ca002c0030e0e194c8f192c904e600b498a908d0a5e001493540158012002c00a801ba3c60e1c44d8228802b1f4c8bf809a8027296c00580030092011c011802110760024009801b002a1b0c86480670072486c97d88c90096204c02240158012128c405803500863ada009c00b000601240238023004220ec0048a19146e2bf45688a9b1742004c57590c9155e129cc1e809480272e84a84800b06ba05c458c9311002a004c2538cbd307a2d1200ac04d0cfe267400a404d9b36332200dc00b000601240238023004220ec004801b0d864324033803900160d7497d88c90096330c37e8cb119762eb440986711c4607a41f290f3013e01fc4bb898b0f7a12ac11d8c8c80972a9c5648013094e28540e6403994222824a9e8a048037128c025800b06ba4bec00d8ac51f062b8c75b8d99200619c437e8cb13096027c01c893f0f7a25ec4e08f58809700245088a09199e2832023c0230042000c004800b14b60124026835b005e013c7c0804b008d013e2fa81d91a7d00be01781330311012e0018f81009501360108003001203747c08a6d0097019c5308009003627fa024c10b0ed207441f787f5011a06ca023ca19146e2bf45758a9b155e486c03d4045a5f6069a021c64d1b2500d65088cc51419008e07d8a5b00061f4c1138021001607d40e48023006a29b2011c5f503b2008c2e7403580160dbc530402380d604cc69f402194da102c001800b03020084011800a80430084005814f081620ec05a802d80160d7432985a323c641d4451908d1ef60096297819c80430084536800b00060604184402386ba0b1a010ca5b000603ec0d7800b081603e40ab8a6c803f0024005835d143205bc508400380060302008d58501621902002c1671905000e00187fd000a004400f8ebd13523a0445183870ca6296c01081a303621c447504021804a007e00880030ffa00140048785003e008c1548021114622946ef86570cb2194c17f8abb140e2adc51283a11b3e4edc6b0909516b224b42cb84c7164e25140b28044804300844154023801600240a781df07ee02440a18dd50431007e002801f004622941c381a303622e6c5314023800a002400f82a90022000c3fe88870046283c5168a9115de2b1c699930503c6423c5d3911d168a24b40f681eb12ca05cc67f40238022582200fc0050022002c00187fd06ba102c0a781df07ee02746ea814304320b94419808d001e1474087882114ce) (q (ReplayFast.packedGroup 5 0x3c864822929720382008c0070006022c01981bd0016001439d8009029e077c1fb888711d20814008809102d207f40df81ab1b2a0b642c38db511090046004800b2192372c00a400d800e1ff4002800302160044006877f0b46194c8f183870025003600182d1000a002c0c0800d0031004600387fd0022194c2d1800500160604004802c802f001c3fe85a3000a042c010801396ee05a2008c00b000e00cc00280490012060408580030e7600a40108169012256141bf83ff2ba6505c414858b0022228c3d58d7d10e60b74ac640118ffa01a403c8eb2800f03040028003000e0044045877f0216004c2d18653002e228c0159614802f000c39d800b1cc62ddc0d94013800e0044002800301160b44009800b0216002400b8191004e06ca00bc0030e7612341084013800a000c008808b0216001c3bf82d114c219744538ca3070e1eac0b489cb1acd004600b8007000a1c1c001883b003606f40448b8b0022194c00e801f114e0e8c009401fa3be000a00ec0030e76002400581e10fa63984090819100620d6c0f94011802e000c00d8007037a0014008801d0016000c04481bd000a229c45183870f56048401180030e76002400580610122171c57c8fd8803b002c001873b03c21f4c06c805d01523984090917f047e021c01882e3027e033472490008023002c0018089037a001432e80e10152004400e816903fa2be4081895b0fea048200ec59500120074001873b001606440ac80210fce45dc08e81212ac61b646c140118012002c04880110292008200dc017000e00140048025003e006c014402d8b82018446582288053386c001401f804a0014085802102d2018400f9195000e296a00fc0050016042c0108169003e0094113800700061cec3298ac12c9e496c55885fd005235f44118bc9022900a6002810b00061cec0108727090612340b4808104d500960028007003e042c004800b004a05a4013c09100210096005810b00061cec0a98b928043000c39d800b02b2054c031401f800e001408580030e76296c00f88a7070e05a44e58726803f001cb5d4017800e000c002800b030206f40458021004e022432985a3002e102c1ae85c1003e01bc84688a7004a228a013c00b029e002469580270fea00dc090895b0021009e0c381108043001400380170006002c0c08089037a022c205835d01c2197445388a304e61eac0908021007a4232010c00b029e0084011c1fd02d2256c099958c8043002c0a780090122008457c817c8043000c39d80610272015a00bc003000a002c0c081bd0116053c39d809d03c207d43e98e610392048401881f3005203fc0208175084e) (ReplayFast.packedGroup 2 0xa0a000c004800b000a001c3fe80010e8a1d343a58231036e0794024810b046a00840b4801701221924ac2821500f2239c2ca82068003002c00387fd00060024006808b00660044007808911960002007c00d000600440048007011606f43fe80050e76))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464491 : (runProg 6 (evenMask 217) (s2464491,get4 s2464491 0) p2464491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464491 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u51 Z2807 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z972 u148 148),Z4018,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1581 u91 91),Z2256⟩,⟨⟨Z453,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z453,Z453⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2390⟩,⟨⟨Z613,Z3311,Z613,Z613⟩,⟨Z1277,Z4163,Z1277,Z1277⟩,Z1879,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z775,Z3546,Z775,Z775⟩,(R Z1478 u125 125),(R Z2035 u8 8),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2830,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z995,Z4035,Z995,Z995⟩,Z1615,Z2274⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3178,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1749 51),Z2413⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z806 1),Z3613,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u57 Z2067 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2869,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1031,Z4052,Z1031,Z1031⟩,Z1635,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,Z1799,Z2434⟩,⟨⟨(R u7 Z700 7),Z3412,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,Z1958,(R u51 Z2650 51)⟩,⟨⟨Z863,Z3670,Z863,Z863⟩,Z1518,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2765⟩⟩,⟨⟨⟨Z421,Z2898,Z421,Z421⟩,⟨(R u6 Z1060 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨Z574,Z3292,Z574,Z574⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,Z1840,Z2471⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,Z1431,(R u71 Z1999 71),Z2666⟩,⟨⟨(R Z895 u66 66),Z3756,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1538,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2811 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u148 148),Z4022,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1586 u91 91),Z2262⟩,⟨⟨Z460,(R u123 (R (R Z3050 u91 91) u115 115) 123),Z460,Z460⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,Z1727,Z2395⟩,⟨⟨Z622,Z3316,Z622,Z622⟩,⟨Z1286,Z4167,Z1286,Z1286⟩,Z1884,Z2547⟩,⟨⟨Z784,Z3555,Z784,Z784⟩,Z1482,Z2042,Z2704⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2840,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z999,Z4039,Z999,Z999⟩,Z1619,Z2280⟩,⟨⟨Z507,(R (R (R Z3183 u58 58) u61 61) u190 190),Z507,Z507⟩,⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u51 Z1758 51),Z2418⟩,⟨⟨(R u70 Z661 70),Z3372,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u6 Z1920 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3637,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R u57 Z2076 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z2883 u64 64) u184 184),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1639,Z2330⟩,⟨⟨Z557,(R (R (R Z3237 u59 59) u61 61) u191 191),Z557,Z557⟩,⟨(R Z1186 u8 8),Z4127,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1820 u44 44) u164 164),Z2444⟩,⟨⟨(R u7 Z706 7),Z3422,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u7 Z1968 7),(R u51 Z2654 51)⟩,⟨⟨Z872,Z3696,Z872,Z872⟩,Z1523,Z2158,Z2770⟩⟩,⟨⟨⟨Z428,Z2903,Z428,Z428⟩,⟨(R u6 Z1069 6),(R (R Z4074 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,Z2351⟩,⟨⟨Z578,Z3299,Z578,Z578⟩,⟨(R Z1214 u72 72),Z4145,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1847,(R Z2482 u110 110)⟩,⟨⟨Z749,Z3496,Z749,Z749⟩,Z1440,(R u71 Z2004 71),Z2686⟩,⟨⟨(R u51 Z902 51),Z3813,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1550,(R u123 Z2206 123),Z2792⟩⟩⟩,⟨⟨⟨⟨Z141,Z2815,Z141,Z141⟩,⟨Z984,Z4027,Z984,Z984⟩,Z1595,Z2266⟩,⟨⟨(R Z469 u66 66),(R u123 Z3085 123),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z4095,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2401⟩,⟨⟨(R Z631 u69 69),Z3320,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1294 u58 58) u154 154),Z1892,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z790 u72 72),Z3598,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1486,Z2049,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2853 u115 115),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,Z1626,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z3206 u122 122) u125 125),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1155 71),Z4113,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2422⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u6 Z1925 6),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z845,Z3644,Z845,Z845⟩,Z1509,(R u57 Z2083 57),Z2756⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2887,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨Z564,Z3245,Z564,Z564⟩,⟨Z1191,Z4131,Z1191,Z1191⟩,Z1828,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z721 71),Z3443,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u7 Z1976 7),Z2658⟩,⟨⟨Z878,Z3742,Z878,Z878⟩,Z1529,(R (R Z2167 u105 105) u122 122),Z2778⟩⟩,⟨⟨⟨Z437,Z2907,Z437,Z437⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,Z2382⟩,⟨⟨Z592,Z3303,Z592,Z592⟩,⟨(R u57 Z1226 57),Z4150,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2486⟩,⟨⟨Z758,Z3505,Z758,Z758⟩,(R (R Z1452 u61 61) u157 157),Z2017,Z2690⟩,⟨⟨Z925,Z3823,Z925,Z925⟩,(R Z1560 u27 27),(R u123 Z2216 123),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2820,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z990,Z4031,Z990,Z990⟩,(R (R Z1610 u64 64) u160 160),Z2270⟩,⟨⟨Z474,Z3095,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4100,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1744 u66 66),Z2409⟩,⟨⟨(R u6 Z641 6),Z3325,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,(R Z1902 u69 69),Z2579⟩,⟨⟨(R u1 Z798 1),Z3606,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R Z2060 u72 72),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2858 u115 115),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,(R (R Z4048 u27 27) u91 91),Z1022,Z1022⟩,Z1630,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z529,(R (R Z3210 u110 110) u122 122),Z529,Z529⟩,⟨Z1168,Z4118,Z1168,Z1168⟩,(R (R Z1795 u67 67) u115 115),Z2430⟩,⟨⟨(R u7 Z691 7),Z3385,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,(R u70 Z1944 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z854,Z3663,Z854,Z854⟩,Z1513,Z2124,Z2760⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2892,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),(R (R Z4065 u27 27) u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2339⟩,⟨⟨Z568,(R u123 Z3255 123),Z568,Z568⟩,⟨Z1198,Z4136,Z1198,Z1198⟩,Z1836,Z2467⟩,⟨⟨(R u71 Z729 71),Z3470,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u91 91),(R u71 Z1991 71),Z2662⟩,⟨⟨Z886,Z3750,Z886,Z886⟩,Z1533,Z2181,Z2783⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2911,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u2 2),Z2386⟩,⟨⟨(R Z602 u5 5),Z3307,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨Z768,Z3521,Z768,Z768⟩,Z1462,Z2025,(R Z2694 u115 115)⟩,⟨⟨Z951,Z3868,Z951,Z951⟩,Z1569,Z2252,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u148 148),Z4019,(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1582 u91 91),Z2258⟩,⟨⟨Z454,(R u123 (R u121 Z3026 121) 123),Z454,Z454⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2392⟩,⟨⟨Z616,Z3312,Z616,Z616⟩,⟨Z1280,Z4164,Z1280,Z1280⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨Z777,Z3547,Z777,Z777⟩,(R (R Z1479 u89 89) u125 125),Z2038,Z2699⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2834,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z4036,Z996,Z996⟩,Z1616,Z2275⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1142 71),Z4105,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2414⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1914 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3632,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u57 Z2070 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z368,Z2875,Z368,Z368⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1636,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1178,Z4123,Z1178,Z1178⟩,Z1800,Z2435⟩,⟨⟨(R u7 Z701 7),Z3413,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u7 Z1962 7),(R u51 Z2651 51)⟩,⟨⟨(R Z866 u2 2),Z3689,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1519,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2766⟩⟩,⟨⟨⟨Z424,Z2899,Z424,Z424⟩,⟨(R u6 Z1063 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2345⟩,⟨⟨Z575,Z3293,Z575,Z575⟩,⟨(R Z1210 u72 72),Z4142,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1841,Z2479⟩,⟨⟨Z742,Z3489,Z742,Z742⟩,Z1433,(R u71 Z2000 71),Z2667⟩,⟨⟨(R Z896 u66 66),Z3757,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1543,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u51 Z2812 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z4023,Z978,Z978⟩,Z1587,Z2263⟩,⟨⟨Z463,Z3052,Z463,Z463⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,Z1730,Z2396⟩,⟨⟨Z625,Z3317,Z625,Z625⟩,(R (R Z1291 u58 58) u154 154),Z1886,Z2548⟩,⟨⟨(R Z786 u72 72),Z3560,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1483,Z2043,Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2841,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4040,Z1000,Z1000⟩,Z1620,Z2281⟩,⟨⟨Z513,(R (R (R Z3184 u58 58) u64 64) u190 190),Z513,Z513⟩,⟨(R u71 Z1150 71),Z4110,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1760 51),Z2419⟩,⟨⟨(R u70 Z664 70),Z3373,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u6 Z1921 6),(R u51 Z2600 51)⟩,⟨⟨(R u65 Z824 65),Z3639,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R u57 Z2078 57),Z2753⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z2884 u64 64) u184 184),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,Z1640,Z2331⟩,⟨⟨Z560,(R u123 Z3242 123),Z560,Z560⟩,⟨(R Z1187 u8 8),Z4128,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1823 u44 44) u164 164),Z2450⟩,⟨⟨(R u71 Z714 71),Z3425,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u7 Z1971 7),(R u51 Z2655 51)⟩,⟨⟨Z873,Z3697,Z873,Z873⟩,Z1525,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2771⟩⟩,⟨⟨⟨Z431,Z2904,Z431,Z431⟩,⟨(R u6 Z1071 6),(R (R Z4075 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2353⟩,⟨⟨Z579,Z3300,Z579,Z579⟩,⟨(R Z1215 u72 72),Z4146,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1848,(R Z2483 u110 110)⟩,⟨⟨Z751,Z3498,Z751,Z751⟩,Z1445,Z2005,Z2687⟩,⟨⟨(R u51 Z905 51),Z3816,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1555 u27 27),(R u123 Z2213 123),Z2793⟩⟩⟩,⟨⟨⟨⟨Z161,(R u51 Z2817 51),Z161,Z161⟩,⟨Z985,Z4028,Z985,Z985⟩,Z1598,Z2267⟩,⟨⟨(R Z471 u66 66),(R u123 Z3086 123),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u66 66),Z2404⟩,⟨⟨Z633,Z3321,Z633,Z633⟩,(R (R Z1295 u58 58) u154 154),Z1895,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z791 u72 72),Z3601,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1487,Z2051,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2854 u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1627,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2424⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R u70 Z1935 70),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z847,Z3645,Z847,Z847⟩,Z1510,Z2086,Z2757⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2888,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨Z565,Z3246,Z565,Z565⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,Z1830,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z723 71),Z3445,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u91 91),(R u7 Z1977 7),Z2659⟩,⟨⟨Z880,Z3743,Z880,Z880⟩,Z1530,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2780⟩⟩,⟨⟨⟨Z440,Z2908,Z440,Z440⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,Z2383⟩,⟨⟨Z596,Z3304,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,(R Z2487 u110 110)⟩,⟨⟨(R Z760 u8 8),Z3506,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1453 u61 61) u157 157),Z2019,Z2691⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z3824,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1562,(R Z2218 u105 105),Z2800⟩⟩⟩,⟨⟨⟨⟨Z187,Z2821,Z187,Z187⟩,⟨Z992,Z4032,Z992,Z992⟩,(R (R Z1612 u64 64) u160 160),Z2271⟩,⟨⟨Z478,Z3098,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4101,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1745 u66 66),Z2410⟩,⟨⟨(R u6 Z642 6),Z3327,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R Z1904 u69 69),Z2580⟩,⟨⟨(R u1 Z800 1),Z3608,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R Z2061 u72 72),Z2729⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2859,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,Z2317⟩,⟨⟨Z532,Z3211,Z532,Z532⟩,⟨Z1170,Z4119,Z1170,Z1170⟩,(R (R Z1796 u67 67) u115 115),Z2431⟩,⟨⟨(R u7 Z694 7),Z3386,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u70 Z1947 70),Z2647⟩,⟨⟨Z856,Z3665,Z856,Z856⟩,Z1514,Z2126,Z2761⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2895,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),(R (R Z4066 u27 27) u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1661 u161 161),Z2340⟩,⟨⟨Z569,(R u123 Z3256 123),Z569,Z569⟩,⟨Z1200,Z4137,Z1200,Z1200⟩,Z1837,Z2468⟩,⟨⟨(R u71 Z730 71),Z3471,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),(R u71 Z1993 71),Z2663⟩,⟨⟨Z889,Z3752,Z889,Z889⟩,Z1534,Z2188,Z2784⟩⟩,⟨⟨⟨Z448,(R u57 Z2926 57),Z448,Z448⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u2 2),Z2387⟩,⟨⟨Z609,Z3308,Z609,Z609⟩,⟨Z1270,Z4160,Z1270,Z1270⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z769,Z3524,Z769,Z769⟩,Z1468,Z2028,(R Z2695 u115 115)⟩,⟨⟨Z952,Z4015,Z952,Z952⟩,Z1570,Z2253,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2809,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u148 148),Z4020,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1583 u91 91),Z2260⟩,⟨⟨Z457,(R u123 (R u121 Z3028 121) 123),Z457,Z457⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2393⟩,⟨⟨Z618,Z3313,Z618,Z618⟩,⟨Z1281,Z4165,Z1281,Z1281⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨Z778,Z3550,Z778,Z778⟩,(R (R Z1480 u89 89) u125 125),Z2039,Z2700⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2835,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z997,Z4037,Z997,Z997⟩,Z1617,Z2276⟩,⟨⟨Z501,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z501,Z501⟩,⟨(R u71 Z1144 71),Z4106,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1752 51),Z2415⟩,⟨⟨(R u6 Z651 6),Z3357,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R u6 Z1915 6),(R Z2590 u113 113)⟩,⟨⟨(R u1 Z811 1),Z3633,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u57 Z2072 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z2880 u64 64) u184 184),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1637,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1181,Z4124,Z1181,Z1181⟩,Z1806,Z2437⟩,⟨⟨(R u7 Z703 7),Z3415,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u7 Z1965 7),(R u51 Z2652 51)⟩,⟨⟨(R Z868 u2 2),Z3690,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1520,(R (R Z2142 u58 58) u170 170),Z2767⟩⟩,⟨⟨⟨Z425,Z2901,Z425,Z425⟩,⟨(R u6 Z1065 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2346⟩,⟨⟨Z576,Z3294,Z576,Z576⟩,⟨(R Z1212 u72 72),Z4143,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1842,Z2480⟩,⟨⟨Z745,Z3491,Z745,Z745⟩,Z1434,(R u71 Z2002 71),Z2684⟩,⟨⟨(R Z897 u66 66),Z3810,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1544,(R (R Z2196 u59 59) u171 171),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u51 Z2813 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z4024,Z981,Z981⟩,Z1589,Z2264⟩,⟨⟨Z466,(R u123 Z3083 123),Z466,Z466⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,Z2398⟩,⟨⟨(R Z627 u69 69),Z3318,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1292 u58 58) u154 154),Z1889,Z2560⟩,⟨⟨(R Z787 u72 72),Z3583,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1484,Z2045,Z2707⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4041,Z1001,Z1001⟩,Z1621,Z2283⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3199,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4111,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1763 51),Z2420⟩,⟨⟨(R u70 Z667 70),Z3375,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u6 Z1923 6),(R u51 Z2606 51)⟩,⟨⟨(R u65 Z830 65),Z3641,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R u57 Z2080 57),Z2754⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z2885 u64 64) u184 184),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4059,Z1041,Z1041⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨Z562,(R u123 Z3243 123),Z562,Z562⟩,⟨(R Z1189 u8 8),Z4129,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3427,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R u7 Z1973 7),(R u51 Z2656 51)⟩,⟨⟨Z875,Z3699,Z875,Z875⟩,Z1526,(R (R Z2165 u105 105) u110 110),Z2776⟩⟩,⟨⟨⟨Z433,Z2905,Z433,Z433⟩,⟨(R u6 Z1073 6),(R (R Z4076 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,Z2354⟩,⟨⟨Z580,Z3301,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4148,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R Z2484 u110 110)⟩,⟨⟨Z752,Z3500,Z752,Z752⟩,(R (R Z1450 u61 61) u157 157),Z2011,Z2688⟩,⟨⟨(R u51 Z911 51),Z3817,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1557 u27 27),Z2214,Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u51 Z2818 51),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z986,Z4029,Z986,Z986⟩,Z1601,Z2268⟩,⟨⟨(R Z472 u66 66),(R u123 Z3087 123),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1122 7),Z4098,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1742 u66 66),Z2406⟩,⟨⟨(R u6 Z635 6),Z3322,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1306,(R Z1900 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,Z1488,Z2054,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2855 u115 115),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4046,Z1013,Z1013⟩,Z1628,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z527,(R (R Z3208 u110 110) u125 125),Z527,Z527⟩,⟨Z1158,Z4115,Z1158,Z1158⟩,Z1777,Z2425⟩,⟨⟨(R Z682 u110 110),Z3382,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1392,(R u70 Z1938 70),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z849,Z3651,Z849,Z849⟩,Z1511,Z2117,Z2758⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2890,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),(R (R Z4063 u27 27) u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2336⟩,⟨⟨Z566,Z3247,Z566,Z566⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,Z1831,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z726 71),Z3446,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u91 91),(R u7 Z1978 7),Z2660⟩,⟨⟨Z882,Z3746,Z882,Z882⟩,Z1531,(R (R Z2169 u110 110) u122 122),Z2781⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2909,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,Z2384⟩,⟨⟨Z599,Z3305,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4152,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z761 u8 8),Z3517,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1454 u61 61) u157 157),Z2022,Z2692⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z3854,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1563,Z2250,Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u51 Z2823 51),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z993,(R (R Z4033 u27 27) u91 91),Z993,Z993⟩,(R (R Z1613 u64 64) u160 160),Z2272⟩,⟨⟨Z481,(R Z3104 u122 122),Z481,Z481⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2411⟩,⟨⟨(R u6 Z644 6),Z3328,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1317 u89 89) u122 122),Z1905,Z2583⟩,⟨⟨(R u1 Z802 1),Z3610,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R Z2062 u72 72),Z2736⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2862,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4050,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z538,Z3231,Z538,Z538⟩,⟨Z1172,Z4120,Z1172,Z1172⟩,(R (R Z1797 u67 67) u115 115),Z2432⟩,⟨⟨(R u7 Z695 7),Z3388,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1400 u27 27),(R u70 Z1950 70),(R u51 Z2648 51)⟩,⟨⟨Z858,Z3666,Z858,Z858⟩,Z1516,Z2135,Z2762⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2896,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R (R Z4067 u27 27) u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2341⟩,⟨⟨Z570,(R Z3261 u125 125),Z570,Z570⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,Z1838,Z2469⟩,⟨⟨(R u71 Z732 71),Z3472,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u71 Z1994 71),Z2664⟩,⟨⟨(R Z892 u66 66),Z3754,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1536,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2785⟩⟩,⟨⟨⟨Z450,(R u57 Z2927 57),Z450,Z450⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1718 u2 2),Z2388⟩,⟨⟨Z610,Z3309,Z610,Z610⟩,⟨Z1274,Z4161,Z1274,Z1274⟩,(R Z1875 u5 5),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z771,Z3525,Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),(R Z2033 u8 8),(R Z2696 u115 115)⟩,⟨⟨Z957,Z4016,Z957,Z957⟩,Z1575,Z2254,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2810,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z976 u148 148),Z4021,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1585 u91 91),Z2261⟩,⟨⟨Z459,(R u123 (R u121 Z3037 121) 123),Z459,Z459⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2394⟩,⟨⟨Z619,Z3315,Z619,Z619⟩,⟨Z1283,Z4166,Z1283,Z1283⟩,Z1883,Z2541⟩,⟨⟨Z781,Z3553,Z781,Z781⟩,Z1481,Z2040,Z2703⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2836,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4038,Z998,Z998⟩,Z1618,Z2278⟩,⟨⟨Z504,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z504,Z504⟩,⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u51 Z1754 51),Z2416⟩,⟨⟨(R u6 Z653 6),Z3359,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z814 u145 145),Z3635,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,(R u57 Z2074 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z2881 u64 64) u184 184),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1638,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z554,(R (R (R Z3236 u59 59) u64 64) u191 191),Z554,Z554⟩,⟨(R Z1184 u8 8),Z4125,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1812,Z2439⟩,⟨⟨(R u7 Z704 7),Z3417,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u7 Z1967 7),(R u51 Z2653 51)⟩,⟨⟨(R Z870 u2 2),Z3691,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1522,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2768⟩⟩,⟨⟨⟨Z427,Z2902,Z427,Z427⟩,⟨(R u6 Z1067 6),(R (R Z4073 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2348⟩,⟨⟨Z577,Z3298,Z577,Z577⟩,⟨(R Z1213 u72 72),Z4144,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1846,Z2481⟩,⟨⟨Z746,Z3495,Z746,Z746⟩,Z1439,(R u71 Z2003 71),Z2685⟩,⟨⟨Z898,Z3811,Z898,Z898⟩,Z1549,(R u123 Z2202 123),Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2814,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z982,Z4025,Z982,Z982⟩,Z1590,Z2265⟩,⟨⟨(R Z468 u66 66),(R u123 Z3084 123),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1116 7),Z4094,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,Z2399⟩,⟨⟨(R Z628 u69 69),Z3319,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1293 u58 58) u154 154),Z1890,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z3585,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1485,Z2048,Z2712⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1624,Z2289⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1153 71),Z4112,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1768 u3 3),Z2421⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u6 Z1924 6),(R u51 Z2613 51)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3642,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R u57 Z2081 57),Z2755⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2886,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨Z563,(R u123 Z3244 123),Z563,Z563⟩,⟨Z1190,Z4130,Z1190,Z1190⟩,(R (R Z1825 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),Z3441,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u7 Z1974 7),(R u51 Z2657 51)⟩,⟨⟨Z876,Z3703,Z876,Z876⟩,Z1528,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2777⟩⟩,⟨⟨⟨Z434,Z2906,Z434,Z434⟩,⟨(R u6 Z1074 6),Z4077,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2355⟩,⟨⟨Z590,Z3302,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4149,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R Z2485 u110 110)⟩,⟨⟨Z755,Z3501,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),Z2016,Z2689⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3818,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1559 u27 27),(R u123 Z2215 123),Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u51 Z2819 51),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z988,Z4030,Z988,Z988⟩,(R (R Z1609 u64 64) u160 160),Z2269⟩,⟨⟨(R Z473 u66 66),(R u123 Z3088 123),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1124 7),Z4099,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1743 u66 66),Z2408⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1307,(R Z1901 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3603,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2059 u72 72),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2857 u115 115),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1629,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z528,(R (R (R Z3209 u110 110) u122 122) u125 125),Z528,Z528⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,Z1783,Z2429⟩,⟨⟨Z686,Z3384,Z686,Z686⟩,Z1393,(R u70 Z1941 70),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z850,Z3661,Z850,Z850⟩,Z1512,Z2122,Z2759⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2891,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1053 u69 69),(R (R Z4064 u27 27) u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2337⟩,⟨⟨Z567,(R u123 Z3254 123),Z567,Z567⟩,⟨Z1196,Z4135,Z1196,Z1196⟩,Z1833,Z2466⟩,⟨⟨(R u71 Z727 71),Z3469,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u91 91),(R u71 Z1988 71),Z2661⟩,⟨⟨Z884,Z3749,Z884,Z884⟩,Z1532,Z2170,Z2782⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2910,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2385⟩,⟨⟨(R Z601 u5 5),Z3306,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1237 u27 27),Z4158,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1866,(R u57 Z2493 57)⟩,⟨⟨(R Z763 u8 8),Z3519,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1457,Z2023,Z2693⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z3866,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,Z1564,Z2251,Z2802⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u51 Z2824 51),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z994,Z4034,Z994,Z994⟩,Z1614,Z2273⟩,⟨⟨Z487,Z3158,Z487,Z487⟩,⟨(R u7 Z1130 7),Z4103,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2412⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1909 6),Z2586⟩,⟨⟨(R u1 Z804 1),Z3611,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R Z2063 u72 72),Z2742⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2863,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z4051,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1174,Z4121,Z1174,Z1174⟩,(R (R Z1798 u67 67) u115 115),Z2433⟩,⟨⟨(R u7 Z697 7),Z3390,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R Z1952 u110 110),(R u51 Z2649 51)⟩,⟨⟨Z860,Z3668,Z860,Z860⟩,Z1517,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2764⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2897,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,(R (R Z4068 u27 27) u91 91),Z1057,Z1057⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨Z573,Z3291,Z573,Z573⟩,⟨Z1204,Z4139,Z1204,Z1204⟩,Z1839,Z2470⟩,⟨⟨Z735,Z3473,Z735,Z735⟩,Z1430,(R u71 Z1997 71),Z2665⟩,⟨⟨(R Z894 u66 66),Z3755,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1537,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2786⟩⟩,⟨⟨⟨Z451,(R u57 Z2928 57),Z451,Z451⟩,⟨(R u70 Z1097 70),Z4086,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2389⟩,⟨⟨Z612,Z3310,Z612,Z612⟩,⟨Z1275,Z4162,Z1275,Z1275⟩,(R Z1876 u5 5),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z772,Z3545,Z772,Z772⟩,(R (R Z1477 u89 89) u125 125),(R Z2034 u8 8),(R Z2697 u115 115)⟩,⟨⟨Z958,(R (R Z4017 u27 27) u91 91),Z958,Z958⟩,Z1576,Z2255,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464491 ok2464491)
