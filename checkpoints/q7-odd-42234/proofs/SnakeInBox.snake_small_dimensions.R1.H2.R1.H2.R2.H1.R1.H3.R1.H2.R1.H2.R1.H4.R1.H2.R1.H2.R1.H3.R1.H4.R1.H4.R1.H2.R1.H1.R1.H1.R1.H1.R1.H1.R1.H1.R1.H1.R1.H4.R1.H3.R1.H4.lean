import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (lf 102816082665643) (lf 15369609413) (lf 14832836769)) (node (node (lf 3025491222364862709779) (lf 3342663) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 15906480325) (lf 66528037642341)) (node (node (lf 102815008792731) (lf 16912449543) (lf 102815008792731) (lf 102815008792731)) (lf 12416639145) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 1466539) (lf 138550545711156) (lf 1466539) (lf 1466539)) (lf 69823216705583) (lf 999919527894007962) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (lf 4094009381) (lf 15637995717) (lf 59930162520101)) (node (node (lf 116558702772373) (lf 3342687) (lf 116558702772373) (lf 116558702772373)) (lf 33538930286613) (lf 14966989007) (lf 132506789388457)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 423386199232135190) (lf 140203907735759)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 14832853149) (lf 140754468700348))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (lf 3154468903) (lf 1044953874094915720) (lf 129757943210148)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 16174948559) (lf 15839346858)) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 16711885015) (lf 4169459615997977296944)) (node (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (lf 17248542881) (lf 69825364451415) (lf 1153061708313116862))) (node (node (node (lf 139273) (lf 3195197) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 7315497035) (lf 131407277777095)) (node (node (lf 84122774184073) (lf 16912449541) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 14698586323) (lf 16175177901)) (node (node (lf 1318945) (lf 119858042454056) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 52232909905947) (lf 141303419314385)) (node (node (lf 3837174995301750325256) (lf 136354877866086) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033730115) (lf 17114587295) (lf 17249018097)))) (node (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (lf 12550774955) (lf 1630279) (lf 999920078052524192)) (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 11289668611578937106450) (lf 5436465223) (lf 132506789404901)) (node (node (lf 102265185861787) (lf 11274616849) (lf 102265185861787) (lf 102265185861787)) (lf 136901614297257) (lf 972894631594852500) (lf 69826438291535)) (node (node (lf 55528357437477) (lf 117659958689846) (lf 55528357437477) (lf 55528357437477)) (lf 11732412989545260630046) (lf 51133398294557) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (lf 15906218155) (lf 15638143175) (lf 57731139018789)) (node (node (lf 30238247673875) (lf 3342691) (lf 30238247673875) (lf 30238247673875)) (lf 270246767524986900) (lf 16040714443) (lf 16712081641)) (node (node (lf 10805813397) (lf 15435874321) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 8191327264458147414166) (lf 16040911023)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 139103053766861) (lf 2089087))) (node (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (lf 7449468967) (lf 50033081278531) (lf 1062977070777794724)) (node (node (lf 117659959230615) (lf 10200743941) (lf 117659959230615) (lf 117659959230615)) (lf 279253966913945622) (lf 1974481) (lf 62129722662989)) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 16711885013) (lf 132507192107241)) (node (node (lf 15503646887) (lf 125358956118106) (lf 15503646887) (lf 15503646887)) (lf 17248526513) (lf 69825364418639) (lf 17249067261))) (node (node (node (lf 1187977) (lf 3211583) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 6241755205) (lf 130857454854310)) (node (node (lf 7969822190145161576596) (lf 10200743943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 51132995625029) (lf 16980484301)) (node (node (lf 10805829785) (lf 136350717116456) (lf 10805829785) (lf 10805829785)) (lf 12685058221) (lf 414381199000682522) (lf 8892402629997261095088)) (node (node (lf 101716168335497) (lf 138554572243056) (lf 101716168335497) (lf 101716168335497)) (lf 5570617411) (lf 140202699612319) (lf 3187075)))) (node (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (lf 1532075) (lf 12027736546106338197510) (lf 1153042465383121056)) (node (node (lf 46732801187861) (lf 3178845) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 6375989323) (lf 136905372803303)) (node (node (lf 4093878299) (lf 12214255633) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 52232641470535) (lf 13503584176538181550126)) (node (node (lf 10773348923201055662084) (lf 131953610063926) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12819325087) (lf 68725718556701) (lf 8389492796))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 15638143173) (lf 468429893160960036)) (node (node (lf 47832447000599) (lf 3309933) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 14832345237) (lf 16643981329) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 999917328870719638) (lf 140203773452463)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 12819341489) (lf 14832803997) (lf 8523595838))) (node (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 101717107957911) (lf 5704933443) (lf 68726792429645)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 136903762026649) (lf 132507192074449)) (node (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 17248428193) (lf 14967070935) (lf 17249067249))) (node (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 14027432139) (lf 130857387475110)) (node (node (lf 1269787) (lf 12482723847) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 50583239802948) (lf 132507057823917)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (lf 16980091037) (lf 121510733373595) (lf 811091)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 14967087321) (lf 3260675)))) (node (node (node (node (lf 9739988966106397196292) (lf 3195157) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234859) (lf 127008023109831) (lf 1594330349893869634)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 7449862223) (lf 136904835915945)) (node (node (lf 6241394717) (lf 14227767313) (lf 6241394717) (lf 6241394717)) (lf 16711622825) (lf 51682885648454) (lf 16175194287)) (node (node (lf 12148121765) (lf 116560715481146) (lf 12148121765) (lf 12148121765)) (lf 17114325175) (lf 12839492372788570325020) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 15638143113) (lf 130307766132901)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846776247694688404) (lf 14027448525) (lf 16040681643)) (node (node (lf 2214846487) (lf 17046683665) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 119311441764505) (lf 62129856946257)) (node (node (lf 11745435815) (lf 139652204838996) (lf 11745435815) (lf 11745435815)) (lf 12819308705) (lf 139103053717661) (lf 141304358756543))) (node (node (node (lf 1695903) (lf 3309873) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 119860593524939) (lf 495453140528414790)) (node (node (lf 252215324504653832) (lf 15301640197) (lf 252215324504653832) (lf 252215324504653832)) (lf 855785096552530070) (lf 5839151123) (lf 13429788193594314162220)) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 16711884953) (lf 132507057856721)) (node (node (lf 2066251531580122365960) (lf 136354743648356) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1153025970829394080) (lf 14967038159) (lf 17249050865))) (node (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 14027432133) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (lf 12416639157) (lf 50583239688212) (lf 139104127590573)) (node (node (lf 1400997) (lf 125356405981236) (lf 1400997) (lf 1400997)) (lf 1564735) (lf 999920078253867210) (lf 1728691)) (node (lf 8560118009301034107016) (lf 11953868503918561476612) (lf 17248805073) (lf 3178761))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (lf 11745468587) (lf 15369674949) (lf 17248788689)) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 15906611405) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 12416639129) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 97867944738980) (lf 139650057355316) (lf 97867944738980) (lf 97867944738980)) (lf 69823216705567) (lf 1810525) (lf 140754200232120))) (node (node (node (lf 368657) (lf 3227927) (lf 368657) (lf 368657)) (lf 7315234853) (lf 13356277897) (lf 55531981545509)) (node (node (lf 116560313385109) (lf 3195235) (lf 116560313385109) (lf 116560313385109)) (lf 31339638464533) (lf 16040730831) (lf 16712016101)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 34638710399027) (lf 118211661586583) (lf 140203907735727)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866551) (lf 121510733455565) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (lf 4228243499) (lf 1044953874766020744) (lf 1062977070777794724)) (node (node (lf 118209782210711) (lf 57349) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 1712333) (lf 15973564586)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 14564384921) (lf 508967238280806448)) (node (node (lf 127005875314855) (lf 136353804124246) (lf 127005875314855) (lf 127005875314855)) (lf 12685090993) (lf 52232909938719) (lf 140203706269886))) (node (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (lf 1450033) (lf 5436448837) (lf 131407277777063)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813353) (lf 14698602707) (lf 16980484325)) (node (node (lf 1297054836638056464) (lf 125355600674856) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139100906021045) (lf 423388948615282762) (lf 132506789224625)) (node (node (lf 3837174995301750308872) (lf 138553901154406) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570601027) (lf 122610245099727) (lf 2105593)))) (node (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (lf 12550791339) (lf 56630687883331) (lf 1153043565163249824)) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 6376005711) (lf 136904835916005)) (node (node (lf 119857371906203) (lf 11275477032) (lf 119857371906203) (lf 119857371906203)) (lf 136901614297241) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 119858981978166) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719070832476190) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (lf 11879686309) (lf 14564335813) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3178861) (lf 47830433718291) (lf 47830433718291)) (lf 252230719546621972) (lf 14966972615) (lf 136905372803241)) (node (node (lf 12684894365) (lf 15436226662) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 999917878962176150) (lf 17114718415)) (node (node (lf 30239724216359) (lf 117661971955796) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 139103053766813) (lf 69826438225983))) (node (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (lf 7449600047) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 963870386419859607) (lf 11274616837) (lf 963870386419859607) (lf 963870386419859607)) (lf 252231819058266134) (lf 1728595) (lf 62129722662957)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 14564368537) (lf 141303419363565)) (node (node (lf 127005875364007) (lf 126458467762266) (lf 127005875364007) (lf 127005875364007)) (lf 17248526497) (lf 69825364418591) (lf 17249067257))) (node (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (lf 11216124826914795126800) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 11274616839) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 51132995624981) (lf 16980484269)) (node (node (lf 10805829785) (lf 138549740404776) (lf 10805829785) (lf 10805829785)) (lf 12685058205) (lf 423388398255423514) (lf 9445818464107209818288)) (node (node (lf 128105521160359) (lf 139654083887216) (lf 128105521160359) (lf 128105521160359)) (lf 6644359235) (lf 140202699579599) (lf 3195139)))) (node (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (lf 1417261) (lf 14430101703) (lf 6913040483)) (node (node (lf 83417800140907063963435012) (lf 3195229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499315) (lf 7449731147) (lf 16175145191)) (node (node (lf 6241361947) (lf 12215001142) (lf 6241361947) (lf 6241361947)) (lf 101716973658265) (lf 52232641470487) (lf 16175194343)) (node (node (lf 10773348927599370608644) (lf 136351656640566) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 17114325179) (lf 12839352759550854397980) (lf 8389361724))) (node (node (node (lf 1417361) (lf 3244321) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 15637979273) (lf 486444291670442020)) (node (node (lf 47832446984211) (lf 3342701) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571364) (lf 1712209) (lf 16040960203)) (node (node (lf 14832607389) (lf 16644186232) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 14564384981) (lf 9372026984762097385646)) (node (node (lf 10846928735012546469894) (lf 131955623329876) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12819341473) (lf 16980353229) (lf 69826371108926))) (node (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 13893214411) (lf 61029808365607)) (node (node (lf 31337759301653) (lf 14227767301) (lf 31337759301653) (lf 31337759301653)) (lf 105015777091751) (lf 5704933395) (lf 68726792429613)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 2040025) (lf 132507192074417)) (node (node (lf 22542605918217) (lf 139652607492186) (lf 22542605918217) (lf 22542605918217)) (lf 855787295642878112) (lf 14967070927) (lf 2105599))) (node (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 13758980293) (lf 1908841)) (node (node (lf 50031738724379) (lf 14227767303) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 50583239802900) (lf 139104396091597)) (node (node (lf 1319069) (lf 116560312827956) (lf 1319069) (lf 1319069)) (lf 139100905971885) (lf 122610245066955) (lf 811059)) (node (lf 8560118009301034123428) (lf 46734412128323) (lf 14967087313) (lf 3293443)))) (node (node (node (node (lf 9740061023700435124228) (lf 3227925) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703013) (lf 126458200178887) (lf 1876069)) (node (node (lf 117110136316053) (lf 3162463) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 4058707078566841499718) (lf 15638257833)) (node (node (lf 4093878293) (lf 14228267092) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 51682885648406) (lf 140203907735783)) (node (node (lf 15369347237) (lf 117660227125306) (lf 15369347237) (lf 15369347237)) (lf 17114325167) (lf 14832853205) (lf 139104127525053))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 1044953874766020804) (lf 128108474179749)) (node (node (lf 84023517546408279781031942) (lf 3342703) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 14027448525) (lf 15973843146)) (node (node (lf 4228128799) (lf 17046839422) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 1777879) (lf 62129856946225)) (node (node (lf 12282306727) (lf 119861129461846) (lf 12282306727) (lf 12282306727)) (lf 17248542905) (lf 9298154428528259072156) (lf 140754603065566))) (node (node (node (lf 1695919) (lf 3309875) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 1679437) (lf 495453140528414758)) (node (node (lf 252219172996694024) (lf 15435874309) (lf 252219172996694024) (lf 252219172996694024)) (lf 828762948696850582) (lf 6107586627) (lf 16175177957)) (node (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 1794139) (lf 132507057856689)) (node (node (lf 3837174995301750325284) (lf 138553766936676) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1153025970560958624) (lf 17114587351) (lf 17249050865))) (node (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 14832771277) (lf 66528037642343)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 119311307530437) (lf 9298240007367613317292)) (node (node (lf 1466533) (lf 126455917625396) (lf 1466533) (lf 1466533)) (lf 34638576148527) (lf 999920078253867162) (lf 1720498)) (node (lf 1400875) (lf 11953940561512599404548) (lf 14966988961) (lf 3211529))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3260685) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 12550774955) (lf 125908377247941) (lf 14832771233)) (node (node (lf 29138736029715) (lf 3195211) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 16711622839) (lf 8117540287063797563540) (lf 69826572574799)) (node (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 51133398294605) (lf 136904768684216))) (node (node (node (lf 630801) (lf 3277079) (lf 630801) (lf 630801)) (lf 7315365933) (lf 15638077639) (lf 59930430971973)) (node (node (lf 116560313417877) (lf 3228003) (lf 116560313417877) (lf 116560313417877)) (lf 33538661720085) (lf 13893198023) (lf 136904835899561)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 122609976533143) (lf 17114718439)) (node (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 253959) (lf 3309863) (lf 253959) (lf 253959)) (lf 7449468971) (lf 1044953874766004360) (lf 127558718357668)) (node (node (lf 100066162573463) (lf 139269) (lf 100066162573463) (lf 100066162573463)) (lf 34638307581975) (lf 16174948557) (lf 1941613)) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 136903762043033) (lf 508967238012370992)) (node (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (lf 17248526521) (lf 69825364451407) (lf 141304359002353))) (node (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (lf 62125695688745) (lf 6241787981) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 139271) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813337) (lf 119861130461395) (lf 15906676941)) (node (node (lf 10805829789) (lf 126455112319016) (lf 10805829789) (lf 10805829789)) (lf 139100906021037) (lf 423388948615282714) (lf 9445818464107210014928)) (node (node (lf 101716168335525) (lf 139653412798566) (lf 101716168335525) (lf 101716168335525)) (lf 6644342851) (lf 122610245099679) (lf 2105585)))) (node (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (lf 1433771) (lf 56630687948871) (lf 1153043565163184288)) (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 7449747535) (lf 15638257893)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 990910679573102740) (lf 13503521126143398363182)) (node (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 12819325111) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 630829) (lf 3277083) (lf 630829) (lf 630829)) (lf 12685025453) (lf 15638077637) (lf 486445941139456068)) (node (node (lf 30238650343447) (lf 3195245) (lf 30238650343447) (lf 30238650343447)) (lf 270245118056103956) (lf 16040714439) (lf 16175145129)) (node (node (lf 14832378013) (lf 16107044881) (lf 14832378013) (lf 14832378013)) (lf 270248416591036442) (lf 972895731106496662) (lf 17114718383)) (node (node (lf 56628003282983) (lf 119860995244116) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 14832804045) (lf 8523726942))) (node (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (lf 4058562945784431853606) (lf 1486237360290627659) (lf 57731273482279)) (node (node (lf 117659959279767) (lf 12080021509) (lf 117659959279767) (lf 117659959279767)) (lf 279253966913847318) (lf 5839167571) (lf 68727060930637)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 16711885013) (lf 132507192107217)) (node (node (lf 1035927981531660455) (lf 131956025983066) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12416589985) (lf 12913148743045081579550) (lf 17249067257))) (node (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (lf 11216124826914660876304) (lf 7315628109) (lf 127558852591782)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 1319071) (lf 139649252048936) (lf 1319071) (lf 1319071)) (lf 16980091061) (lf 122610379350219) (lf 9445818464106941382832)) (node (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 140202699579551) (lf 3219847)))) (node (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (lf 3020251173) (lf 15503843527) (lf 6778806339)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1532083) (lf 6375989319) (lf 132506789404841)) (node (node (lf 2214830101) (lf 12482723857) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 47834326425623) (lf 17114734831)) (node (node (lf 12148088997) (lf 138550679928886) (lf 12148088997) (lf 12148088997)) (lf 12819292335) (lf 12839492372788973043740) (lf 68726725247036))) (node (node (node (lf 1679505) (lf 3277089) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 15638143185) (lf 486445941139210276)) (node (node (lf 47832447049751) (lf 3162479) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163571348) (lf 1513254010252525584) (lf 16040960171)) (node (node (lf 8117414157133615939732) (lf 16912449553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 14564384981) (lf 1974385)) (node (node (lf 10847144907794660253702) (lf 136353669906516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 17248542909) (lf 16980353181) (lf 141304358887647))) (node (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 14698520779) (lf 56631493189671)) (node (node (lf 2066179465188917542920) (lf 14362001413) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 101717107859607) (lf 6107619411) (lf 13429788193594314358828)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 11658900734477227884572) (lf 1777817) (lf 132507191877809)) (node (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (lf 1153025970829459632) (lf 17114587355) (lf 17249050873))) (node (node (node (lf 3422724115) (lf 3227973) (lf 3422724115) (lf 3422724115)) (lf 16174686381) (lf 14832738507) (lf 62129454243941)) (node (node (lf 50029859659795) (lf 14362001415) (lf 50029859659795) (lf 50029859659795)) (lf 66524279021593) (lf 46734747664404) (lf 139104396091565)) (node (node (lf 1319065) (lf 117659824472116) (lf 1319065) (lf 1319065)) (lf 139100905971869) (lf 122610245001371) (lf 679987)) (node (lf 8560118005452542083208) (lf 55531042021443) (lf 17248805085) (lf 3326211)))) (node (node (node (node (lf 11342651529) (lf 3277077) (lf 11342651529) (lf 11342651529)) (lf 4094042157) (lf 14027382981) (lf 57731139264549)) (node (node (lf 117110136348821) (lf 3211615) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 14027448523) (lf 136905372803301)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 47834259308566) (lf 132507192058063)) (node (node (lf 15369412773) (lf 119859250413626) (lf 15369412773) (lf 15369412773)) (lf 17114325151) (lf 14832853197) (lf 140754468831452))) (node (node (node (lf 112161730035856) (lf 3227941) (lf 112161730035856) (lf 112161730035856)) (lf 4228259887) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 1712335) (lf 15973843114)) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 16711885015) (lf 508967238281003088)) (node (node (lf 15503532199) (lf 125358687682646) (lf 15503532199) (lf 15503532199)) (lf 12819243169) (lf 1826911) (lf 140754603065534))) (node (node (node (lf 113261375897744) (lf 3227961) (lf 113261375897744) (lf 113261375897744)) (lf 16040452263) (lf 5167996997) (lf 468430992672604198)) (node (node (lf 252219172996677640) (lf 16107044869) (lf 252219172996677640) (lf 252219172996677640)) (lf 855785096552431766) (lf 6107586579) (lf 16980517101)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 16980091067) (lf 52233044189211) (lf 141303419347153)) (node (node (lf 3837138962656239321096) (lf 139653278580836) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1153024871049330848) (lf 14967038111) (lf 2105597))) (node (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 15906513101) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 16107044871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 119311307530389) (lf 1957999)) (node (node (lf 1400999) (lf 131953475846196) (lf 1400999) (lf 1400999)) (lf 34638576148511) (lf 999920078253801626) (lf 2039929)) (node (lf 163830319906859) (lf 11953940565910645915652) (lf 17248805025) (lf 3227913))))) (node (node (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (lf 1417387) (lf 125358554316997) (lf 1153043565163249872)) (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 1695823) (lf 66528037642281)) (node (node (lf 120409073901723) (lf 10201735192) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 29140078370853) (lf 116560447045686) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 68725718605909) (lf 1153058409375531192))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (lf 11879686315) (lf 14027382921) (lf 59930430971941)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 270246767524986916) (lf 14966972619) (lf 15638241449)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 999917878962176198) (lf 16040911055)) (node (node (lf 1026919682631073957) (lf 138550948364346) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 121510733455517) (lf 1153060608667254972))) (node (node (node (lf 647175) (lf 3326247) (lf 647175) (lf 647175)) (lf 4228243495) (lf 1663051) (lf 129757741613220)) (node (node (lf 117658348617879) (lf 1187845) (lf 117658348617879) (lf 117658348617879)) (lf 279253966913945638) (lf 16174948557) (lf 68727060930661)) (node (node (lf 6375596055) (lf 117657945423896) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 1777877) (lf 508966138500743216)) (node (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (lf 12685025441) (lf 69825364451359) (lf 17249067261))) (node (node (node (lf 663569) (lf 3162431) (lf 663569) (lf 663569)) (lf 62125695672361) (lf 7315529805) (lf 130857454854342)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 1744981) (lf 15906676909)) (node (node (lf 10805829789) (lf 131952670539816) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 423388948615217178) (lf 9445818464107210014896)) (node (node (lf 128104984289447) (lf 136355548954736) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 140202699612367) (lf 3162371)))) (node (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (lf 12550791339) (lf 12027664488512300269574) (lf 1153043564894748832)) (node (node (lf 46732801155093) (lf 3342673) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 5302214727) (lf 128108608659625)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 12416622745) (lf 1761367) (lf 13503584177088541343790)) (node (node (lf 10773132750418941878276) (lf 126456051843126) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12819325103) (lf 68725718556749) (lf 8389492828))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 14027366537) (lf 486445941139456036)) (node (node (lf 47830836387863) (lf 3244397) (lf 47830836387863) (lf 47830836387863)) (lf 270246767524872212) (lf 16040845519) (lf 16712016041)) (node (node (lf 12684861589) (lf 16107315312) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 56628540153895) (lf 125358553464916) (lf 56628540153895) (lf 56628540153895)) (lf 12819341497) (lf 16980353237) (lf 8523726910))) (node (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 1486237360290619458) (lf 61029942616103)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 279253416822489110) (lf 6107603027) (lf 68727060930605)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 14564368537) (lf 132507192107185)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 17248493745) (lf 12913288357382577569822) (lf 17249067249))) (node (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 3984911095072614334532) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 12214255623) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 10805813401) (lf 100067638165556) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 121510733439179) (lf 9445818463007429755056)) (node (node (lf 128104984289417) (lf 139654620758136) (lf 128104984289417) (lf 128104984289417)) (lf 3615931174303144902723) (lf 9371950412022486253726) (lf 3227907)))) (node (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 15503909063) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3293533) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 7449731143) (lf 16712016103)) (node (node (lf 4093911069) (lf 12483436602) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 52232641372183) (lf 16175194319)) (node (node (lf 15369314469) (lf 139650191573046) (lf 15369314469) (lf 15369314469)) (lf 12819292319) (lf 12839492372788972978204) (lf 68726725247036))) (node (node (node (lf 1417373) (lf 3326241) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 15638077577) (lf 130307766132933)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 828761849185206420) (lf 1513271052884099088) (lf 15906463915)) (node (node (lf 1302559) (lf 16912621692) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 136903762043093) (lf 62129856946281)) (node (node (lf 10847144912193109417990) (lf 138552693194836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12819308721) (lf 139103053717709) (lf 141304358887615))) (node (node (node (lf 1433759) (lf 3244337) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14698537163) (lf 61029808136231)) (node (node (lf 252219172996694036) (lf 14630469637) (lf 252219172996694036) (lf 252219172996694036)) (lf 855785096552530086) (lf 5839151171) (lf 13429734148748914294828)) (node (node (lf 14966579355) (lf 98967321215016) (lf 14966579355) (lf 14966579355)) (lf 12685107381) (lf 16711884953) (lf 141303419347177)) (node (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 1153025970829459616) (lf 14967070879) (lf 17249050873))) (node (node (node (lf 5570207763) (lf 3293509) (lf 5570207763) (lf 5570207763)) (lf 16174686377) (lf 15906480331) (lf 66527500755045)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 11511308765289750265880) (lf 414377900465750036) (lf 139104127590605)) (node (node (lf 1368229) (lf 119858847760436) (lf 1368229) (lf 1368229)) (lf 9298010295745849426076) (lf 120410684874907) (lf 6577340466)) (node (lf 8560118009301034123400) (lf 55531042086981) (lf 14967054497) (lf 3350935)))) (node (node (node (node (lf 92369178460297) (lf 3162391) (lf 92369178460297) (lf 92369178460297)) (lf 7315267629) (lf 14564253893) (lf 59930162520133)) (node (node (lf 98966516727957) (lf 3318163) (lf 98966516727957) (lf 98966516727957)) (lf 33538930286629) (lf 14027448519) (lf 16175145189)) (node (node (lf 6241624093) (lf 14362484822) (lf 6241624093) (lf 6241624093)) (lf 9150418326558640242840) (lf 51682885550102) (lf 132507192058031)) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 16980353243) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (lf 7449485359) (lf 1044949476048404616) (lf 129757943210180)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930775) (lf 16174948559) (lf 130857723052202)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 14564384921) (lf 508967238281003056)) (node (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 17248542897) (lf 52232909938767) (lf 140754602934462))) (node (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 6241755211) (lf 495453140528185382)) (node (node (lf 88520954929301) (lf 16643981317) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 14430150867) (lf 16175177933)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 51133398278171) (lf 132507057660081)) (node (node (lf 3837174991453258285064) (lf 131956831289446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4765294659) (lf 17114587343) (lf 17249018097))) (node (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 14832738501) (lf 66527500754985)) (node (node (lf 10404369013426501156891) (lf 16643981319) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297269) (lf 121510330785941) (lf 69826572574823)) (node (node (lf 1466535) (lf 136351522422836) (lf 1466535) (lf 1466535)) (lf 69823216705591) (lf 990912328639266970) (lf 140754200363224)) (node (lf 163831125213227) (lf 14295867589) (lf 17248788697) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2471332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235444d8a97119e0bcc006800b00122a1c15588d104f61dd4577838d09ea0c0416f88d3119606a455c8ab2952f0bfc46f82f31589226e17f88df1136233c05388cd157a0e6447188c7072e0e5402e828b05f20b6c1bc8b1505ea232c0e188db152e2ce659c87af15221bfc46c88dd1653068c3508ab18db6190254bc3b5152e2a445584b159136233c05388cd157a0e644718379004e231400480070002230c3d880dd028e02ec0b1881f117e20ba55cc67f16512a9e2458b1491430a2c553837905be0b640d482fb1571226e053889b11c6228446a4a5f861a2bd2450c53b14bd226e46688a111352abe1868aae9137001c00482ff11be0bb446a80a7015a03740b08027118a2d2c3d787b10932058c41787e91136173453388d30a662d125a5c00b000e0de4162837f11a20d5c1ec83d704c60c345784b3d917e226a450c8a111a92ca654088da914322843e988e2963309bc1e94b11851a0d5c15948a1800e002417f88df05da037405680a7004e231446181630fca20bc46e87e9101622843d787ad070a013c29d8b3c914323144618b18902b22843fbc04f0fee205252fcabb0a6f2c4446942ff814e14dc05888cf05fe297c5944b0186920caa52fca5f15d62c0252fc2e10f0a19cc52f88cd05de232c34c86a515c7236c54888d894bf0b845718a5f05160ed459f42ff814e14dc05888cf05fe23341828b4995de2c3e54388d085ff14dc05888cf014e1f8c18280cf05fd296e2718b0e8a6f23540538a5b0a820b843c280cf0d5e232c17482ef119e14dc4664a5b91aa150452d4aed85561dd427a4a5b8fc623543bf8a8315da296c4674b11801a00245884b478dde00f25a2c4df159614aa5a1c6ff0f592d0638487ac967b16f42e28b3d0a552cfe0bb82b2967b138c46b4b3b880618fa59cc8c70ce619ec33b8a9711ba23641b4836b076212fc01e8b378dde1dba59ac6f316192cc659888e316670e6455e4b319542070c46d87af0dfe1f9446e4b2f8dfe2cb630986589657184c32e4b2985c2033c17f88cd05de2aac46542ff8516297c17f817705660adc1b5854d01412c9e57588d2964b184c37f86750cb52bbe1c68aee9647070c3344b218e161eba58fc5eb0e5e1eea58ec4170ccd2a5e33b8a969637096c02e4b198e0a1c1c0274b178d221dfa17fc2ff0f052c5624687ac95db002c00386730d5e2bb2589c3110f052c4627a8a670996235c587c5d10a55296e2a08a5a961b1bd401e4b0b8d521dfa584c4030c892c1e1ff850294b71dfc0d48a5b160d209e45f8826960f236c35781af11952c163d884990f5d2c0e2f5805c905323044144a298f7a1efc2f68a28960315344694aff8d8e19d452a4afd8e2a1ef257dc3790f612be628c84970f592bde38287ac95eb09dc1ed4af38ba6115c2be4af183b2232a577c29105b12bb60ef88ca95d700340048ae495d3177c573c72b0f752b9626684f495c70a2c17f82d895c3178c22b858095bf1be401e4add8d322b6e18c878095b30c645554ad78b7a1eb256ac71b0f792b4e2db879c95a314f4567c7e30efd14de182828b14be2af40bb82b3056e0dac1da80a10a6e1e0a533c00d0012299a566c68b0f092b2e2de87b095930c443c04ac78a821dfa562c00b00122b0e13e82aa95830e4c50a4abf8d5e1dfa55ec28b05f20b6255dc4df0a66176c2954ab9956a232a55bca8511992ad633f8ab38016001c0ef4aa7918a230c3d887af09322a9a558c8d903460aca557c27707b92ab637e8668955313845544aab8d5e1e02554c59b0af52a9e385804e954b0dbc01e4aa38f62238a550c28b05f60b6a54fc7d70f052a762a0878495370c340d181f295331bfc3d74a97952a2362548c61315212a560d1828f05652a4e36388d8952300340058630908722f44214a8f860a1e02546c7130cd12a2e027848700b92a2613d8776950f09fc542c00b00120aaa541c3050f052a0620b8a6494ff1a7c53ec403088929ee345877e94f31b8c3cf4a778732238a53ac40d0a32126432c4a7386221f843c04a71882e19b2537c00b000e078a536c80f10ff22f443f4a6b89aa16fc206851894d30be45304a67899e13d2532c4df0a6a14b2531c7d30a76176c3074a6186da0f7252fc28b05fe0b6a52ec7df0efd296e20b86970cd9213e45b884e94b309fc1a482a694af09f417182aa94ab184c3174a538d9a1b3c0174a5186d200f2523c475148d293e322864109021bc401e4a4b895a292a526c2110d85292e12f805c949311dc2bf4a4788ee1e72522c7210f8a1eea521c1850c8d29061d385ed0f8528fe04182aa947b0e4419d4a3b87ea18b251cc0b1059128de0d782c68bd302c428d45e78bd2179c02e4a358fd60012519c08909e5286e002818d143528c62d4803c945f0d9c3744a2d8d7a1b0c11a8477007928ae1c9833894531cb4395805c944f2034512c02f14471fb44004a218fd2022450fc7e7000928760028a1b805e1f9c45f87fe94331a043174a17901622fc44546e98dd61ba401e4a15851a0d5c19d4a1386fe1eba508c4170a4d283e0d88a0d800a013c3f588c11019282e406804e94130c1c0764a07837a19b2502c0c10a59280e0e1866c94031de44ffc09b13fb065415b49fb813614224fcc97b0cf625f24fbc9b10cf626ca4fac9f313b2278433a89e693e727cc4ea867b13ad27ce33b868113bd) (q (ReplayFast.packedGroup 6 0x1e6c57d83d8977b030418180ec9777133c2de8bb98ac61eb42238bb78dfa1aea530c06d00d60b845304a6980da01ac5344ba58be200d401885d10b7517c62f88ba4976b0a2c3bd4bb381da241a5d6c76d0ede1c6c376892b0cee249a5d2c5f51236247c5d285bd0b062eb45d8c907099a01b403585e91732244c047890f05f20f741a1836d0f2624da5d7cb33121d2eb603580691742039a5d5c3430f252ea60c582ae974f102421e4ba5923616f4053891f1747133428d4ba181062e625cfc6dd0ed52e762c1860c973713342784b99899a13ca5bcc06d00d20b841768b78972f07243384b95839219b25c9c59f0f412e4614182c8971f0be41ee4b8d89ae1fa25c5c7d90f392e260d7865c970f13442698a1c946b239c463805f010e023450e47eb91821faa3f6c7ed07ea28d2513ca27009d2e16058851c970702c41654b8184fa0b225b9c06d00d60b9c5b94b7f81160aa2572c08f15c92df63ff802e96f716f430646298c5213d25bcc1f70386244a5bbc4cd16e1287e1bc83388fd31fa450f4b7586f20d0c1ec4b7396de244a5b8c08f09e52dbe1cc83da96db023c1544ae189c62b825b5c04f0e1a204c44f88b896d322fc4414b6788e6101a16ac17705aa0ada5b2c4e10af52b4e3ed8b65154a1bcc5694b658f421e7c2dc8b34966f131c59b4b638602070c0fb4aa586e22a925b0c47d08f218fa56fc30105ad1bde56f85b30dee1e7256fcadf16b92d7e0b985b50c152d763ce879f0b6a2a925adc7bb0f7e0e745254b4988fe101a576c71f0ed92ae6035806f123e14f430746f995721bdc37c8aec967f2ae437a86f315db28c401e83710f412ae63ce879f06de28c62d58a3094cb1c8425f876c8a6f0e643df4423862e2ae217fc0a705fe2994465842305e2233417588cf1666238c4638abd072a0e5c02e83790a6e009c46487b10b7a05d425e8ac58aaa183a551c36d056929de20a86668847108c466802711922b1446783031691108e01388c90846235457588d30a9e0c3c053809b02ea03a2211ca6511960bfc53b82ff004e23242a1842311a6299446580a715460bac4678abd072a2bb2551c02711920c3c59f442394ca232c17f842314ef23341788a768847009c464830f084529de53288cb14ee2a8c4694b4d8bb2181a59fc0a7001a00242a18b3f11b62a0420b8b4d11a52cfe53288cb05fe19fc53288cb014e002c0038b3f119e0a2c16d81a903bd2cfe53288cb0016001c0d781de9663026c2a580e8961b04b42418b0c94cb009c4648a6511aa2cc459f4b5984ee0f5259fc027119200740538b3f119a2ae40138b591191299659f802711920074053854316b603b4075812914ca029255ac2e7158929960538027119200742a18b5b01da2cfc46682ff118e2a0453284df11b61024209852b02a201740dc826f03e207dc0bd842505b6233c1738ab496b7009c4648b3f119a2d66170830716af2b144674b3f804e232459f88d516622cfc46a802711920c4c00e80a701d6026c5934b4d8a5a132c27a4b3f804e2324053801d0626150c55c4a01837207d229bc53705fe280446582eb119e029c17888cd157a0ed4170828b167e0b6a500ca0111a62bac5a688d496a706ec16d4b4d804e23245a688cd0a862d4a5a8c77905b12d365a688d514022c9a5a6c0271192150c29b82e1004e2324053801d01da2d342968779032a0f2c1594b4d804e232400e853705c2231c209819507a205a40f881b900b9280629b82e105fe009c46480a7169a009c464854f0a6e0bfc5008b5111992d5614982d894030b8401388c9014e231c04d8a0101d21424283812d08fe00f40cf83cb05752d4e29b82ff16a30b9c46782e1004e2324053801d01da0a4c1e082d8969f1764209852e969b232c17582f1119e23341458abd01360ed415a4ab982ea03b229bcab90a6e23345a4cac5119e029c5a44ab98a6e233456288cf004e0c0c4644aa385fe009c46480a70a72137c55c852b0b7a2a8a55ac2ff014e002c0048b4d055609ec3b9827d15692d363398677088a100c46c4aa3814e002c004800705562a1c0ef827b04fa23440d488cf05be0de41d18aa296971b1431f4b45835219c259cc1c905b52c5621085088a6f14dc01388c9162a2cc6575854f11a52c5601388c90a862352576c8c7001a002427a8a670996235c296852b0bca12ac02e453795da009c46480a70a6e2bac469809b01d20f2c578c28f056914de05388d50a6e108e01388c9014e026c26f80eb0a12108c2964aed804e0c3c4644ab5919e19740d482da954315643c2489b8ab21e0a17fc8df05fe009c4648559113529de006800b00122bb244dc7850ce61a8c34b8ae285ff009c18d88c8804f029c17f88df113602c4467802705ea0bcc46588cd05c22af453b88c715422af40df81c306f20e5c02e88db16622ce2559c04f07122a5e40888b710d522860d186a10c81009e44d80b1119e0bfc46f80af014e009c4718399157a23340058009000e0aac15780dd04f60d0c0b082d905be0c040d488cb03b2077c1318687152e0f62430c8c110c1009e0058009000e037401388cd05562a1c13d88d115de0e3418082df119606a455a81c911b5009e01388c50016001c461828b157a0be41bc82db0f621ebc0d485c902c620bc3f4880b1142013c46d823f03862bc254bc7d111b9226e05382ff11be) (ReplayFast.packedGroup 6 0x13143b44c6386020a44630c1bb05ad317e378876e98bb100431f4c5b86820ce40928a2c98b30b84173897306ae0f4a5a3c6c50d791bc63788b4698af22fc43d4c558c5e18d430a83f898a7184c37f865a98a3070c16b4c4f85060dfc1954c4d83920b7a625c4e10b4a1e845b28c498af208d40928a470079311e20a866c988b0e1c621c5cb0f6131062d985b5007930fe2448518987b0f141da82d6987719dc32e4c39856e0acc09780a0986f0e5c05e82d8986b065c32043a58e460e943de4c338a822c2a618c27f04fa2612616c3ab0bda1efa611c8bf1015304e4958bfb126e249c2c1878f0d8e24bc3498c12916b22fc45a4bfb8b3e00c25e9c04f016e204445b882497a309fc1534ba780de01a45d34bcf8cea18b252bc18b14ad2ae63e6878281c7038c49985f10fc62ae20c0c6130cf22f4a071c91f01c606025cfc53517f5220e29d860e830330b449d8937110624bc2c1818100de01b4035878f0f261b141a1876b0dfa1e6661187ae8303220c3ff40e3923e30c4441892f185a24ec01884e30be20604293853101c61f6c49d8b9f0f5d06060188883125e138c61981810dfa2f4449584090ce62fdc32c4181925610245e7867303021e643768b9f165a249a0c0c1810ef530ce01884e30ef61b74389818183021af2618c91f006230be2718bde985b220c49787150be2220c4978c2b8fa21eea611c37907b1038e1bc891300da01ac1bf891706ba0f4c0718c229853023c27c48838a76220a5c8c4e30ef5220e01884e30b06220c5c88c29176a243a614c4e3126e2ff460b8916984f1bf435e4b91910624dc01885831722138c4898c2705ce2f244874c27814e244c3c983431792243c5fe827d122e0b24606c29506f22f96108833897930a3c3bd4b918062138c2f8852a910700c427185f10a56220c49d85830be200c427185a5123630345c880c10a4e241c2048bc90dfe19643b884f30ef6023c5f24c25977224aa5c8c913110624ec036806b00a601445c882e105d60b9c485890f06da0f4c1d6819516212e4648980a70062138c6128b9105913096489803109c60dfc5e289169847014406248838be200c42718c0d0a4e14ac0538c230182220c4894b9184f61dea441c7c90f7e220c5c84c23814e10244838c0112260bb43e487bb0f7e1bf4392837912560b243b986589843062c1554c1f8812110a60ec06f00d2015460dc41b08852e7e037806d173d30662c18bf2982701bc03686c50e261da2604c1bd0cd12ee637f86588fff1f9449740318ffe17c4037806b0c1e304c3ff8c09006200d42dd8937177217c4037806b0c1e014c02a85830f522fec3c786c50fca1ccc22c86ba982f0a443bd4c158d1619a25dcc5f100de1ffc035860f1772304e3e9893a98231f8c4994bb9923e302449b89230b062f9c5dc4c0f87e213c2606c06f00d219cc33d8bc908852ee62e084d51771302e037806b0c1d29f6037806914f930263ff85f100de01ac603c7dd0c1d300e34f8b3a97e3137c29347ff8ffe2ec629d891e975b068c347864494d30db448747ff8ffe154c49947ff924617fc2f88031006a160c3ff85c11276151c48d85bb14d2300a5b9c69f0edd29a649185c11276170c2df84d51732301c4418b7314d20de43e086fd175a145c162865e975b239c02f88c70a3a102c2aa8907010e283c5f84a6991ce017c4638a690a3a0b34164840b050a283a534c0b114d12dce5d6867b125d203e407804e94c32984534c555120d298617682f3122629a4487488385c22dcc530890e8fff17fc2c187ff0b5e15545d8891a8fff248c26a851900be231c2c189370f1e1e4c2b1856508c20444112848f07ce00bc3ff88bf1106112a603c92b0e4a1eea5cfc6fd173d2eb6037806d0ce62eb2602c3e70895300e600891296f30bd45bc890a98031f2429b4bff8fa61efa5fdc4df14212fd6108834097df1b1c3164bed814e147a5f0c4d50bd117c65fa85f112662f8449b858317de0e4c48b8bfd0f26243c1a1831117d92fbe5fa85f112661f34036806b07b20d0c5f089370beb160c3c945f197c224dc5fa85830bea17c45fd89128be32fbc48f8be1126e17c44838bf50b7a160c036806b0bd20bb4058877509aa1e4c3c782c912460d0c36283790ada2ffa5fdc06d00d60e6417c8bfa96c72d8c4854bed80da01ac1e987b907b917c62fa85f100d601a404d830f0a9e03ba2fac90f17ea160c5f0893717fa245c1c9806d00d617d45f64bff87b21ed435d4bfd86921e4a5fdcbab07a52fe6053851a96c72d8c49547958d8a1e525c8c37907262e4448b4afd87322bf25fbc6930d3e24ac309892697eb2fbc2f8805500a2166c2f74bef8bea176c5f08937127616f42c18bee9713184c5c44bf38d8e1e3a5f8c2cb0ee6196a5f7c06d00d61ec41bc8bed97560f625f5c28d06752fa604d80ee97cf1b143c74be58516243a5f1c3050f092f862d785f097bf0a4c3bd4bdd84fa0a9a5edc29106712f66362879e97af0de43de4bd581060fc4284479b831629522f8c5f10bb61e6a5e9c18b0c612f4636e806f00da1f6c3b74bcf80de01b43b687990ed12f3637e87ac97971b143164bc9882e24aa5e3c40f14db29b40274bc5852a1dea5e1c08f05552f063098bbf835e196a5ddc27d0eed2e9634b877e8f3724ec2f885d1124617d45d2891b0b7a160c036806b1776))) (q (ReplayFast.packedGroup 6 0x324637e86690cce06a42048c8d85961dd428e4bd992362f644dc87bd0f7e178464d4aab81922aaa63fcc63130e190c6408945016203241ea83db06860d5c0b0897304fa0b9455589b5054e0b2c065818518fd32060648c71803a15540ba80ef18e20f5a63cc6af10f715643c341ef8dfa1eac28f84090cd503260648c63130e190c0e7891911a623cc0f7826304ee26cc43d89af0d4e32144b9827d0fc626d417387d3137231e44a280b105961f740d489b7101a26c433486fd0e7e1d143668a4098a712343a34c1f83521ea43538321123223cc60f89b10e4a19a260fcc530e8a31b42598c1e98a72a5c32b81490a3d2a860bf817d0671285e362864090f707bc13b89b304c6318c4c38643123223cc3e989b90fba26dc3638bf30e8e1cfc6228465154e12d43838a168cdf0b9416541ef98c6261c32181ef0d4e32144b9827d0cde0d0c1e58aa104fa1a9c3c28559128a02c41728ca904fa3242337cc63130e07bc642897304fa1a9c064864307a6058433789b505ce032c0fb81a9059602c463c89448cdf09f435387850ab2251405882e5059606a40fb801701b510e633789b083df318c4c38643135e07bc21c834306ae0d741e58973136e09f443d8aa1936a31641538c8d030a06a40fc82cb003a294e058894490f726bc3f08c75136510e64d781ef18c6261c32183d302c21f8c4da80cb03f207dc0c287d31372324c0d48161039e246446988f318a626c40e08439128a02c417680db0596006c3b987750ff218c428d851d117e17241ef887b082110e648d816900ba1054393866683df1ab44d981ef06860d7463a89b683df318c4c386430d5e26d435689b30d3626c41e9816101961f4c52989b88197005c00e894501620bb406d40c998c6261c0658c8512e61a9c05386430a1e032400e81ee8197190c2878c63019a054c50a8973019200744d780cb014e261c0f7caa1136a155465040cb8c86143c34d86ad136226cc06581ef14a610e44dc4a538dfe1f7464086c7136d10e663187c9136e0334363815b19021bf43e140cb81961f4c4dc40cb8d5a26cc34d89b118c6190c28786ff0fba26dc52986c70196056c0a68bf31902160c21b84390c11294e35689b30d3626c463189871232234c00e855514a5190e4d58643195f26c4656c4170d36281a655c6fd0ccd32a60d482ca9913110c2208479080d31ee37e8ad6907717f41e946439356318c4c381cf1232234c479891b1076322430d86a7190a2a744b989b504fa0b9c3218c9d137232941ea83d704c609dc13989b30dfe1cfc3a286c5096631ec4a2880d0f3e26da406c2e70dfe09f43d78387070a203263dc6a70a8600740b78c7b0889329648d834306ba0d6c1ac82a7136e00f40c284010f222c0e36286488c87318c4c38ca504c609dc4d9864313721bfc39f874508ce29064dc891911e61eb43d78aa7096a05241c28a168c8709dc4d983c904de1a9c48d8b030d8a2f9452087b50a6214ac20f81970c8532963e98c930fba26e437f891b136e14ec3d685bd194a0d0c1ad83cb06b21e4c01e8583194f130c3044ca587a605b40b9853b052a0cec52d810a952f1c04381804f152e0e2a644c9ab123626bc6448c9d13722f644d982770d5a0f541a1835d06b60d644db803d098a1e44362876e97b31bfc64a89b706ba0f541318bd90e7d32264d58c890fa626e46528c92942f285c0274ca5935e184c37f8c530352329c1318ca50e7d329e4d781f3030a18bc652c6c70fba26da581c26304de1cfc37e8a4194822c0c3e14c89935e184c35689b30fa626e437f8c53165e10246444be58ef22f92644c9b918c632244c34c9b895e0172644c7af05823222647c3430f21320e146833894a71bfc30981cf19021b243658c53165e06a40d8840903e2061431883f107be0fe421e8875096622f43a2885704d120ee63189871356073c48c88d311e6029c641861b0d4e32144b9827d193e26e454e89b519360b9c16482cb070e0e140d48ca5128a323c4db8ca704c6203413b89b2901b1bfc39f87450d9e2a9c027880d11822006400883b14a6064404582aa994f0f540f98343030a0a9a652c6a7003a328e0cb81f499371a9c6318987190a25cc13e80a71946251417282cb0352323464d4ca3990a25cc3538543003a1e144da8ca185ce09f416581a903ee07d41e88185147e03ba64fc7d3193b176c3df4c9b818a054c64cc295067532361a183c9192132160d18b109907318c4d78c83137232346428c8f136e32644d982770d5a0f541a187910d8a13243b74c998dfe3252647c35d191e0f5a64ac6c70e7e1e44131834307a9321664689af190626e44d580bf003a32544db8c85136609dc64bc6ad03f205dc0fb4c95803a150c48d835d07aa0f5c137827302de017401e8413097210f45a484810f4532163638c84991b26bc64189ab191a324e3f289b299230a9c0c281f2991f05340624c8d9372318c4c386130dfe314c59787af0582322e2048c898eee1eb429d8c87899616f42934c858dfe3202641c9ab12361f4c5144c818c2618bc39f865b030a098c63fc1a903e131f6264817318bd31ee200803c98f300740ba855501d931b663686588f031aac3c04c778d4a1e0263ac6c70f2131ce357878498e30d5c1ad80a498df13544d64c6d8ee21472635c6ff136631a613b86ad18cf1f94264876c98cb) (q (ReplayFast.packedGroup 6 0x1f745af40b9802202e2135c06504d509b6032826c82c7018c0b1409580120252134c06504d1064e0058192831f002c0c741918016064205dc011017502de00880b6836b004c0da41b3802606ca0dbc013036d103e00a840e8823005420843fb801a0fea1fcc00d07f10ff600683fc896b019c25a4019800e006225bc067096d006e003801a812700240494a9d8d462a72661c311162132161868c8484f301b413c47e78c26185c00281910fce22fc41c4cc18522314265fc01d01d9316622b86c08bcf106433840c98bce03241c989b912360e3c1c8805d06f231622f3c0c9072626e41bc87af0bce26c2652c17307b91e0618c878098e3115c35d4c63895e12843b64c5f8ece128c3b74c59882a1a6c65587ae95bb115c39386ba9017138c29341e986f21eba0f2c2e51471032662c8c5f197e032456c89b503ca335c4d741e598b2317c56c8cc313722b741ac891b06b600f41ab8973198203243398c63080231c418b8945130e26d417381e5082e202a0f2c4010cda07940f4864908fa10fa638cc5915b22b7466189b906ae25cc6318987136a0b9c1ac891b06b600f462c8c5f198203243398c710986334c20b853b08752b7662f8c5915ba32fc3898cca98b333440648cbf18be0f243f18c63130e26d41e58c5919b226bc1ab897304fa19cc6524cd9936a335e34087131365334662f8cbf0e26334266ac53b0a4d334e4a2880b130d33463f18ccb936a03244d98681135e317c65f86731236334461a86e70d6a1b943938ccb0679334612c8ccf852a0ce2405c1cf1232234c47989ab01621eb42e5880b19930e143d74cc398be1c9465f4c7d803a03ba62fc0c90ce6246c4d88cc318fa0d6c1ac803d199226d44fb867704ee131462f89ae999319cc18c8cc9136609dc26286df0edd332633a8c77135d31f666189b1019219cc48d8cc9136a27dc33b8277135e31f41ec4cc986320f5413b8cc8999b1ad43204cbf923632fa665c05d020200f2664c9b3019226c44fb8675136a26bc663c31918ed33162e089ac99871f8c4da80c90fca27da660c91b0dfa32fe14a8cbd8422316a65dc12107ad32e637284010c9132de37286bb08e618fa65ac4d513552c363cf8b0d0f4132ce36f86e1007932c6374879e995f082419c4ca9823a1e4a611cc23009d32862ea87be99370d443c94c95849609241634c9381160d441544c878342082411b4c7f86a21e4c635c11d0551201e017889f100d29062e084d50a3121de0988608901b1b14323466f8ece11f43b6443984fa02c433743cf8d4a1e12064c0c9062e2514186897318c6261c13e83cf039e0b8421c89b9101a02c416482cb035223cc4698919070a0e1c40588770f59202e2e4804f1022202c45b88bf106a1fe400d80d901b6022c0b148778bce26c434d81ee901b26ac65789ab101a073c631898701920b8418b830d12e60f3c52089b304ee1ab44a28439137209f429d84c910ee1dba514c17307b121de362887714520d0c1ae8791136d28a648d83d9145205cc32c86f11607184c4d74a4198c6261c06482e1061a25cc13e8a4115572f945e24a4186860d744db87910d8e26bc3538ca49453102432a8777190e1eb243bcad7192920360e78c63130e03241708317128a0c344b983cf087226e437e85e71362200620b869b0ccd179e37e8c6a887309f421c80b10596179c16447eb8fd60012321c89f10ed179e058891911a623cc48d87bd0f7e16f42f4851f09ae136426a89ad0bce1cc44d8840d000a283c3f3813b117e036c3fc801a8873246c51489aa879f318c4c380c9061a25cc13e8317128a0b840e7891911e6190c4d786a7079e02c416582c9048e1f4c4dc838708721eb42e487e50fba013c4d989b710162c0c45f86cf0d9a214c52082690e8910e60d486fd08710f3e0648319062e25146318987061a25cc1e783c505c2190c4d786a713562aac0e78c7f13621f4c64987dd137226d413e891911a623cc4db880d0f5e08f458186cf100209a44608854960726dc39e8b030f1d32561658c8b8cbe320605384090a5d31fe3538c1f882e281a400c6cf10012aae3e989b9155626cc37e891b0db61af41048769041e131425f803d00ba040464c464381920b846318987061a25cc13e8317128a190c63f80b105960b2464087d30fca1f7460f89b2944709a40178a2310a932060d480b10dfa1f4c4dc84398f56147c2048657087131fe63f8c9290eb22f443a4c7f9356190c63189870fa626e455587dd183f26dc363873d17e62c0e2328a4095571bf437f8b1d13612a2e11e823b058d190e0648c63130e0c344b9827d0d361ab44d889b30c26190c3e989b9165e1bfc3d685110eed190e356869b136203246318987061a25cc13e89ab0c2626cc3e989b9165e1bfc64540cb830a2c0a064cc63130e2aac642897319022514172827d0d4e03243218c77136a2a2c0658161194a0f5a545c1cf123223cc4698c81128a190c55580c918c6261c642897305ca02c413e86a7059606a40fa8185054e0d0c1eb816101b6006c3fc88bf10160b241238c7f04ee26cc13782631236307c4dc838702da2a2a60fc7bf0bee307a648c343067121ce460887297b30d743cf4aab935e032463189870c86246c6408945016231fc131827704de09cc4d98aab136a0bb45ec89b10d36324464a873f136e1b141ae8c410f45) (ReplayFast.packedGroup 6 0x1cf42368a2496ff09fc1a38b7e9c2b000c30c4e1392a238462718d509c1f0bc46c24e0d83fa0cba705c34b0f2208641944d318e0e34c2704c3830702282a703c6d3113d34de1418d369c0b153c6e84e03921e0172689c4971a25380625687329bff0d2413f8bfd1bfb0cac2ae87b09bf7161c5fe4df989be14226d2c94b131a26f46d289d49bef26c437f89b2827f04fc03c80fc9beb100c2844df3828a04ec06d4df18c2619e43184dcb8282372a6f7c073065a37b612181fc9bd709fc1a48bfd0f2211b46a18de902260caa6f4c5930fea22526f3c46d0b2622646a1802e9bcb060c02b81cc9bc7029c06d4ab5956a233a6f0c21503f902de28f851900fa02da6efc07109b2146a6eec69d151d376e13a876e9bb3020c2834dd7830e0ab25aac0c116a937560048007004e03626e9c2a90106100c2854dd18806140a6e7cd431439373626c80790a35372e13f8d4305521fd4039882d01f937266a18a249b8f308c5fe858f0b22350c5be47878d521e1a57cc5c915f1371624b85189b8717245a04dc19506250269dc5451a7536fe178827f06922ff43c88d6b1b0a0aa4236808916fa209c42480fd189307f419643f398460fcc50545ab8b4a1e842708c490b5536f64be86ff12f536ee3498b1c87e72df41f987ea9b73219c50547ed9b6e1fb43184db78c2a1faa6dacb991b6711a427a4db18d3e1d9a6d7cb711b5b134426987ea9b57098c1ed4d138706344a6d4c6e30c81369e26689c69b4b03042a184170a59368e007801303bd3686030806503c5367e11f824903b5367647386f911f1366e02f86f9124936661f287769b2f03046cac5430a5528ce2698a3287e713441f984f09a230b2464a8d110171364e1f886469b230d0c3d04d8f8ca20fac5364d8d805e21e41fd4d8b8a822e926c4c4e30b55361e10386bc9b0b09fc1a38d8381220aa20a8c15107b136063348d7f82ee19126bec829109607f4196807301f935ee36d8d769af31b9c3234d778d121902691cd230b4a1e841a1879d1aea1b8c6974d7583162f42671c18b0c6931261b88ce315492d764f486ff13c516ae3d0879d189215ea2d4cd150b5216ac5ae4c4b8b4a1e843ce823509c2312c6ba812f007a338e5238ce30afd35d627085a50a9a141a695c617141903de26784f10aca158c3d887ad01ee11742498d2a9ae716146854d7187e213d26b7c34314f135b613187449ad70bc46a1c27f1a8535a615584ed8ee213b43184d558d7635543d14d678dfe284a5c3c187170d3596351877e958f1a8c5634d1789a2134c3f445458a8a345a673c78315060c6c6734d63818203a26b0c4dd0fdd357e2498a269aab111c6aa4d5d8316184c3cd8b410c62282c2358a249ab71b6401788b29ab324a447d8a269aaf062c5ea4d558b06159a5eac63117aa0aaa6a9c4df0a723546060852a9a9f136c3bb4d4d835a28326a5c6db180535260c286489a8f0c0c6a2c0c105b1350e1a28187054d35060db81e09a7f315c4384d3d99c2265269dca83131134e618d87889a6f0dfc1644d35925e16da699c68b0ccd34c613287449a5f249c2db4d2d870634ae1c08a269a5313543bb4d27926616da185c55106161e0a692c0f91439348e48585b69a43154468b4d1f80f215aa536c01507021eb424b8a6d082116e649585b79a2a16e42db8b5d8dd22d7244dc30b11353476491805c9a370fec00288789a3309fc3bb4d1786361e0a683cd0701f5343e3098d0e9a2b1e743d083710dd1344e1c08bd29a23208c4074d0f802a123c686c411000a2202685c3f709e1342630987769a0f20a45054d0589aa146a681cd0305d60bc44b74d0392ae0b9c4ac4d0185060b1a101c2030d7d33fe25084ab088533f604e836b056933ee058851e99f333e44ac82f5128133e617682eb127933de0ab810a99eb2774342896c99e71bc401e84050c8d33c612c825d030533be0e3867099db264c4d28ce113dd33ae1088cb30d7933a665986ba99cf33844a04ce58956106a671c157021133861bf87b0971327744b689e51712265a66fc3ff08793376341868713b1336e4b489a512fe22b44ec4cd9931a22b44b74cd7929202c44c54cd38a1204c42814cd184f208bc11386bc965f026c07448c197fa1e3c3638978917f19a42148670917b184c0d785158eee197428a82ca916f1aec45186fa915b062c52c48a98d2e1e12453c54d114b1a8c3c248a38d7608a4361489f8312295237bc7dd0ded21be33a8b2e8033018400c401b80c2006a00cc00f0031006e007801a805f21bc017400590de001241bc86f106d211e4378846809f227c02747f3913e1fca44bc89f112d201645b88048feb22dc3fa47f1916e1fc2408c8bd10211fbe45e87ee90bb22f442e483d917a20f2411c8bd1045206e45e881a8ffb22f43fe461991821862449c8c111592216460889290cf2304442484b9182212a40cc8c11031216e45f8866909322fc424481f917e207a30cc8a30c31204e45486189023229430c4809914e1862144c85b0511013e409804e900b2044027402f901200ba401c803005d1fd6402802e800b1fd400247f38fe600123f8c7f100091fbe3f78004952f1bfc54b4a0f8026283a586c06b16192cfe3ed8b3e8fcf002c3f34c3b8c2630ea16ac29305a931e618e8c7899971a346234c4d8526313261bc303186d1e6e33c879a96bf)))) (q (q (ReplayFast.packedGroup 6 0x23da53ccd9b1241248e2e085c90b960bc46b5827f150a1a1c6d787af0e0e36d2411c7f900311be6178827f06421be441189ad135e167c6c748238a8e16bc70e86071246130c55287a08df3208c48d86f91359208e2a38e1d16be248c37b41818b7a279c4f4882313820bc446e88fd04fe35ac0c089b314f2275c0c586850556023c04487ed0ff6215400c81e303be08ec1354a79925e29b20c0c5af1d32397c5cf89d707e206044ef482385e224bc49688dd11fa09fc19085c11d3627342cf85ab0df226cc4eb818b0d0a35d41a187a30eee1b1430a8ce307ee2882409ce891a6a204c480893513da0bc434387b119c21eb41bc83830702265437e86ff0e0a203c50589e30ffa210c7438953003205d41818dab1a81204e1908813104625440ba89330f621eb467683790dfa0c0c1eb83db06e228b41278cd0944309fc6a18d85055628845be484787ee1b24671482384fe0bc43438a850f6233843d683790dfa1bfc3828d91108e208c53c8d270316368415580891b461fb47044d27929636944c689bd0ef2351a53cce971c3624ac536ca7906e21bda423c2f1128a3a544c38175135e0c0c6ba834307ad208e3d883810706338426687770a320fac2088a6d1102018403288471a81204e40987ad05de09fc37e86ff1a4e27844da8e6b011e30844ec481385de09fc3438a8516fe1ec467087ad07060e0437e86ff0e0a364474288131ade23e44d789251c12203c611808f104620bc0b180d71b5a02ec70a87769adf3a546b78e4890270bbc5bf827f150a350c4098e9e9d0b0bbc5bf827f150a350c0c58da10556023c4798e091d0a34b274fc8f9135e24940478b77099a36cc696481385de2a1430d8e95011e13345d184f50eee004405583e5000a204a6c8c5af0b7236046978d8f9b2235d26c0c4030d1a360269ac9e713d21ec4497837906fe264469a894f02ea155418183d706de2a9462084c30c2134d66c789c10f5a0bc45bf8d43125a237447e8e9f1c1234b469a89b3011e36b46d984f29d3f1bf41bf89910e12277c74ec417172d363e1c1892d04fe0c843d68e9b0a32363c3bb4e9b925e133426a89b30b562732746c83502c53a267468e889d3314ec2d784df1ba13a5e73589be9d2b39ac4d84e1d8a8e3872746c5bd0fba27b44f482f1147e2c143d786fd0dfe1c1c4f18e1912a6155470689c5082e19c429781a9018234044ca4e0d9ad6238449a89010b7a09fc2e585c1141627444258db5136e166c5b280f11c1936d6505884b105235ac17884cd1b0a28946da827f011203f47064e1985e216f413f8e19138a2e7c70d89b713b63a2e0478c209c330bc45bf868711c224d4480827f0b9617043fb8a0b1132372474289db1d2a11a457285949c2f023c27a4a3f8b7a0de41bf8995147e254c2aa83031c2e2d444e24e1786fe26544a983030aaa05d43d583791ad61a1c17888e1126a24042de85c113a236bc4db859b1d2218244ed84b31aea1d141a1826307a536be2e48d851c2e28cc70c4a3f8f5635ac34382f1126e238449a890104fe033c5bf801f1d16278c7468e091c2e34b422d8e8513b63a544e2853b147e36bc4db4a3f8806137c51f8cd300793a562e089d116ee26dc747c5471d213a362e28aa70b9212544e88745138a21bc32f84e30a76276c0e88e8f0556023c4db4e8b85e22dfc1bf89950f5635ac34388e1126a240413f8e8b1c12385c6968e8513b61a3474689c51d27105c5ca4e8d8b822744746854716ee26da746ce8d0e7a11ac5cd89b71d23166c2708dd09d1f166c6e84e8d8966118c2228403173626da745c5bd0b8a17244e889c509c6284629d8a109d131ec43d686fd07020dfc1c183790fba240449a89ed13d2265417886870dfe1c144f18e09101e1ff44218e8712a600640ba83031a82098c1e983431aea276c34681c90cd13a1e34382f111c224d4480827f1b923a144ed868d0cce10247438e1b13893a1e13f8e250a3d3a160c586c9055618bc0428db69d0719643b885189d032d1c3a34e7f8e0e1eba73ec34d0f25388e1498e229cf71b3c73cc2670e8d39de1a58e758d9e1e42739ce1b1ce31bf43d74e6f84461e42736c8bb0e1939ae371868d1c5f38bc35e4e6992f6359c4b74e6790e628940c48c549ccb1a3459d4e638ffa200a6c9c2ab09f206146c94e61899e13c272fc4df0a6a140a72ec0710171396e30989e4947f100c29a8d790a12061451f4e59847a078272bcbfd1cab09fc2ae832a9ca712d43a14e518692393e13f8e48914b15644524dcb900e21441a4827f1b9539362708bde9c9709a43a34e4985de2db2723caf71a59372e6e58c489c8b135c28c4e4384ce1b3c39f4e418012002c1564e3f8b062ff2613c1fb184d38f6403818b1c7722c436b4e399afa3822454c31b115138de2048e35899a1462454c559115137261778b7f1b91375e13f83451bad38ce2a68dd09c4f389c2bc4e318db618fa717c1790c81126e34486ed0c8111265128b7d14161fa43828449093538b62b2845f0ad538ae1f584109c53112c2b54e2782ae15fa712c0ab0fd6135c3bb83eb0a31388e0e282d69c43048c04f4e1f86fe06bc6804e1d89c216942838b650106048c08482a900a20d0c37487a498d709fc6354e1b8d1a2c725a8c0c116a2354270bce091c2e11945124e1987020e0c1f94c6b868e31aa70bc7ab1c12) (q (ReplayFast.packedGroup 6 0x201c45888ad0dad383e4d98e0f05de0b8c4a7899106171f8c1854e0f925a23746f5c34917fa39546f54d138aa6344a673c55319ce1ec26a0c4b50e89339e6a08e0f05de1f8c6734e0f86fe383c709c55d1221383e1a487910d9a2ff473b837f1b96371c6358e469b9715744674dc78aba23ba6a0cd130f61309e1718c269a270dfc613c9910abb1f8c5414449830211246a0855d184e372c6898dc69b9715746e58dee9b8f15746e38dcb926223fc46f8d471b56172429d89c29a8f151c4da4c279a82157449985bd184e0b8417782e312a2264c6a385c113862d440608397072a14bc209805c9a8f35042ae82e313260bbc4a885bd139e38444e185cb0b92273c49888ff11be0d245fe87911cee1b3436389d91a8e16445128e0c984f309c6e58def8692395a6e5cd410aba371e49888ff11be37ac1a4827f0656302c58281431b8d309e6a0855d184e0bbc6e589509ba71b1c39e4dcb926223fc46f834917fa1e4473b86c71b9627641bf8993126223fc46f85bd1a8e358c2e48e111385309e6138d409b97273c2e28d7c9a8f3a444da4c278aba309a624c4df1be9309e6a1837f132624c447f88df0b7a0d2413f8bfd0f2231ac36687f51a5a22542e285c90b26273c4e18e491c2515761a4827f05e21a1c5fe87911cee302c36286cd0aba20661948c270f5d1576635827f069239043d58d2716fa372c424855d18911ce65fe83490f2211b41788c6b07060e0469685c51b7e379a224c181103235043d887390892344e177873b8aaa2542224c7390a8e0d2413f89b5089239244e1853f12a11ce61a4827f05e235d452c818517fa1e443d88ce10f5a302c2c186c507061bfc39d89251a261ce432384fb1ba535061a489e711ba24b41788d751ad62ff43c88c6b19b711b45fcc8071c75211e0ba8d4681ef0e041c18d6b1c1e36fc2c380f69033060442388190f620de41bf8bf905c20bc417789c313262d544a84bf984fe0d24154808307020dfc1c187ad0dfe2fe448e8d130e72137c71f850697f31bfc37e83210e76336c4e18e1b13c11cee38286ff1a8609fc542838106fe0d243438bfd0f2231ac366873b100634b4421800f1a8120660c0884710320bc4177895102ea1ec440c82f1126223fc46f8bf9136a375e3d687051b572ff473b8d628c330f9430c4d638b22163c6964bf990320bc41778951126223fc46f82e11ac6273c26a87ad0e0a36ac0418bf901d136ae6eb8bfd1afb162c2c68d2c9ac70bc41718e4d1325206640c87b1089335f46b184d508921ce66fd89188893350c45687ad0e0a382442586ff07020e0c13f834905522a143bb8bfd0f2218641f58c6b0b161ce46f784489ac70e041bf83831afa1eb46b186ff1a2535f600a8e3511e5344e6a18dab036e344c4204d638f5a1c141c083831a863824689c27f06920aa45fe8c6b1af920661a4827f0552020c6da87b107020dfc6a1827f06920aa427387ad0dfe1c146b18d1309aa206442081b71b56382400a80110a4136ae030806512621a1c0f048199032212c0fe832d01f203cc04a4d139a8609fc1a482a91a2631ac5fe4d638f5a1c146a1827f06920aa46498d1304fe324c38286ff0692350c54288ad17fa1e442c586c51ac623e44928d2c9ac7350c1c0838304fe2a147328d589a270e041c188f7124238e2423c9e7108e270468989b305e20d2413f82a91c92020c4a781751a8e33844c84d478606358a689c2f1069235d44eb827f09be0aa40418df4908f0bc449688fd069209fc42389b3099a0aa47248ba31bbe14643d88ce11a261eb2423c2f1069235d44eb827f0552020c2018e3f0a1906060c088471a8e25aa6d1c1750c15351e3ea8d469a7b13344ae48478302211c69e4b158c2e1dda423c7e31b4627a42a98dab13b6062c42389c50fc616f413f8ad10a8a1e0c4a982e10556020c04789b709be2c545f84e0d9416382473f48478b8227442e485cb0fc6154c6d589db150626541bf82e3108d36966d28a0a908f1a0c0c588e1126a240413f82ab010636d44db88471cfe282a6dac4e10b36141a6d7c11902c536ae5418a7b132a359c4f14815902a17326d2cdb70eed34f60c08da30aa61f8c5418d3c9b471f8c2a98d9d8be234526cdc7e31acb154c6b241818302363e6c7896a9b23222c25a4d8f8fba351e4858d159a2a16d46a348479a8636144238a249b13003c00988f91adf062c0ef4d2780ce01943a24c0b870239fa5decda1031624925afc945147f05d418183d6902704e40b145f1981601ac03785f10c211be626f85068def05d429f8bbc83033a2440985bd03021bdc49989ed0df22d7c4e14a218b3e362237cc9330b8216a44e746f78b7a1bdc51f87af160a1bf437f870713c638644a98e0d02ea15544e2860f1c36105c25e84c30a4e138c22c88b68def0bc46b5827f150a1a1c37c86f71b0a349c6b7818b108e36841558a25011e13b43fd8777003218540ef8013144135be2de8927137a2d7e29d8b5f1a8f34546588d3586de3102693c5bd1a4e247c5364d278a76302c5364ced82da042237bc2f10b7a1bdc6ba83431246246c4d5853b16be32c2491c5af0f411bde37b8d2f135d1bde2de86f7123629b237bc5471d322d7c48f86f68df30bc413f8a850d0e16f42e086f9099a1ddc491818b108e18546d08a2114f30054008851c9247170453c89231b3a) (ReplayFast.packedGroup 6 0x2e2a1a2c2f106fe0de413f83451aea2db42b387d907fa13764c68a3f12950d16178838106fe0e0c1bc8735068e0d1425b8643120223844ed85670b2a160c26e45b99a5a38242348dad09e916560478a3316ee13cc6d6883689bb0de41bf8567011e09fc15581850fca24dc05d8d7713c613743d685bd0992181a26ec8e1126a240413f87091a5a38246d68db31b2502ee3f286f102e602ea25bc2f104fe186c0c58685150a0aac6c4808909da1fb43bb884110aa184c0db43fd8fb21bb43cf426b899e159205bc181016e24cc4f68ad3136902de0c080b704d60ff2224c4c70c0d0ff64db87d912363452135c2f104d635d42ca89db05e209fc15480831b6a27442e08c49138909ae178837f06f209fc1a183fd089212dc0c58685055636841358567010a09fc15580831b6a27442e285c11c1227146db84df17a912de1a1826b126e276c25b8566816f060405b805f126a2b4c48c40b785e2060405b8d7510220dfc1bc8181064213742ca89950fca16e44a9817506060f6c11683770b620264308860b16aa36d407484c1017a17ba2dcc2f11aea276c49b84b7819e12da2cac7d90be22b4a26ec37f06f213741358567932a254c3f28a3e89bb033c1788d7504d624dc4ed84b7803e117a237c2750ed5117e2648a7e889f135428d85191c4a125c70440b784fe0d0c1fe80b708930bc454243fd920223cc135c7d9124502ee1ec875f0c2102de1bc837f068602ec1fe87ad064a0d141a3827f016e12dc37e82f10e12124c2b585670996160c227818b089102de1bc837f068602ec1fe80b704d50ff64db8945130e1f6451f426b868a0e041c183470fee22ec3d687350e1a190c33f8d5d07f902de3d6834305e20dfc1c1827f092e02dc135818b0556020c3218995138a211c4a940b7816e146441284d909ae1fc2227c81f0fb216e46c08d2e84d709ac543844e81771eb41928345068e02ec22f846f096f38246968e2d09ba136c3f5446f8f5a1bf4192834306fe0e0c249856b0ace132c26e84db0b0611bc0418507136e1f6436e8d5488df0d1c17887eb106d117e26a85190ad6159424b845f1a5902ee3d68345068e0d0c1c0838310e209ac30c8e091a5a1fdc402887310ce2214449888f104a20d42ca8163112e0d14178837f07061cd413f80ba889f0ff43ec87a71a461bb44e443fd93a23a444ed40bb8556062c06b84b70176000c1fe86d5089e11ba30cc26b0686186444bc0831a2509ae4db891b135a26ac3ec85d1144106de0db826b03b51866178873504fe0aac0c586191021207e4f18d8113b5190e3ec8d9c8c33124c246870905e20dfc1c1827f0c8618643bb4811936e246c4d787d914d9190e5438b508c3309fc155818b068a0d1c30c8003101220443218897100e22bc1fe88b08c3309fc155818b068e20dc30c881e96a309fc155818b068a0d1c265850307e2207c03e80d702c620c444288931b9222c62ca88b0903f09fc155818b068a0d1c40f8595106e224c6e488b18daa11ba41bc821106222c240fc8911132207c41b88b18176058c06b48718f5a0d141a3834305e20e041c1873504fe21c470487f7100a013c45d883510b2058c13588b11bbe0a945a8870c9a272a1c6da89d1184f1f643d04b518cfe076c3298d4d09ae1dda458ce2501ad21c63d68735091a124c24b851f0a3202ac26584d710e226dc4d687d90b3e1e8e36e87a290e30bc445888710556020c2838a878b5e166c4e8487183161fbc3f488af100621c436a83fd08dd22c62ca87e9112111266ec82aa830306041858967089222c43d888eb119624241a4827f17fa39dc2c78591144a0cac6058b050286282a53dc7e30f0522c64658909150e1ec2224c37f12b211242a9855c8893259c4b4844914f622c42a3895d11d6232c484834904fe36ac15485c9011e257c29f893c94f716f41bf895906f2259c47588cb12120d2453d82e105e624f45a8895f0b9217044b08c271b562572613cc270f21339e3408962984f259c3638e9112c529ee53d85bd06fe25641c188eb119624245fe8e771b56161c2c785910b922584512895f1062138c708852b02c624f4053808f01ad29ee4ae88eb119624241a48bfd0f2239dc36686c7184e258c2c68e9112c122c61798555127911264b3844911d624244658dd6889325744b38bfd1cee1eb41bf895911d6232c48487051afa39344b0430b8302112467388b11a26154c53d82e31b96384c53d82e31b8e0bbc1858bfd1cee163c2c88a251a76172c2e48e0c86170c2c54389191a862412185c8d311920c2c4674a87869209fc5fe87911cee37bc19586cd022637a253dca7b1bd62a1c5fe85911cee163c4038851069209fc1948c0b03f937ae5438deb14f722b44928e1d12521f8c53d4e1d8cfa386637f8d269a27154c6894dc1811e0362689cce7116237046894e15944a2a9c44684b49c1f308c6c84dc186fe384c6e38dcb0b7a2ff46d585830b0e17243f18da30fc6182c0b687e31c1e2a0c4c480c514b5344e6738dc106fe0bbc68985bd17fa160c3f18da29b83339c6e088b09a77344c3f18d3a9c1f15744c54dc186fe384c6e38dcb06922ff43c88e770d9a31ac6134d438fc63482689c7e31b81309e6f485c51a5922c667388dd125a344c61385570a92253c4d982ef1161309e49688dd1c1e309c458c34917fa1e442c785911a86))) (q (ReplayFast.packedGroup 6 0x1aae35587888b731f8c2dc4eef8e5237aa776c7c50f79031e0a980c69dd7054c0854ee98e9a1832773c5c70f61022e1a8808b055d3b962a987869dc7161c2784edd89aa3b72770c2d705b63b7e1cb80c69dbb170428d4edb8b821ec276cc7c50f7d3b5e26687769dab133428e4ed38c2e1fba768c4af0d753b3e09d813d0f613b360478eb49d970c0c764c0c115dd296e060853f14b53b1e18180c69d8b0c0c0ba83d29d870a043bb4ec189be1dea75fc16d0c113af61cc87bc9d770a1426987769d73210c42b4b7b82c22dea1b1c36305713ade2c387929d6b133c2c384f2962f1f7c58b4eb38cae14626fcc089010114e629c8df89d6320f40c84eaf892a1962756c84303693aae0c38a1c9d531a643c24ea78f622c1440a4ea58fd61cea3c3c7e10f0d295e0478a569d470d0c2fa4ea1954e12d274fc7ad092615aa74dc3870592051c3d84e998da2338c74bc4690f1d3a5603980fa9ceb0d3c73a4e4b88ca392a748c387015a0b22744c01b01b9218e1aa87f510c53a1e1bf828314713a162c7878e875f0adc1d782b89cd70ee43054e678fea218c1a94e5f873a1f4c72bc5e10f7d2ffe1ce8bfe9cab0e4c1ae83389ca30d5c19c4e4d84aa09e2723c69b16452db61798b6c9c832a2c3a24b938fba2e4a71dc46308ca2e6a71cc11f02362e62409c0d910260372716c5550c1538963e98ca09c271f743d04e1186921e42706c1bf072a0b726f7c385192a1eba6f5c20f0d79379e30f878e9bbb13a43bb4dd98c4613d26ebc4ef0555372e3898dba8c3f1ddc30f84f09b9305d41ed4dc782ea0f726dfc685031618ba522c5df148936ce2de8ce09b570e6c3de4d9d8fc62c4a6c9c6150fd136060d781da91271de42ed88929aeb1bfc39f4d5d8d521dfe2a9877e9aab1f8c2a98b128e1b155c3864d4787ea13c26a1cce5087934ee1258a269a6b19740578d4c9a5f0fdc1fa8a1c9a4713342f44d138e5a1ef237cc5330df1312e37386e5007931260d78617059602cc3f74c2781360ad25eac6a908892e2e24f841a96ff102c2068a0c86eb0dcc1ba803c96bf312c2d287a10f3a0d941b3848100792d5636d876496a3049c19f4b4d831625b2585c14b0c112a1e0d186408b5716ac3164a83896a399c4464a7f8c5e29463b982a6947f11741fc4a2183461b9c37282b3056e04bc01e4923869e1b4c3c848978c2619d437f88970cb122c600a88b0912f1bfc3d68495002a1ebc44b81490cea184c3638d270e7a308c445862d092a118c25a48b1944a1cea44bc2471649224e5ad852690e31ddc16482c70c2e02a40568a0e908f0c3c588483782a6031239dc4950e73052450546d58592091c1654619810a0a04154445f8fc23772227ccfd14a103de353801d088102ee31c863b090902de05b8349030202ec22780f70aaa211a07bc0f713b20bbc45640f78692207c6b588d911f2249439c80f708be1862227c7e5089e1cec1a4827f1c92351a227c3810706113c41b86198aaa151c4a2444f86921e44362827f1c8235ac1788b6d0992151c34f8765123223cc37e87390f5902ee0c08321016e1e2c05d87e506920dfc1bc844f0daa207c30c89928dab113c0c08321016e1e2c05d87e506920dfc1bc898d0c33186436a88468c33113c05b8e510c311c360ba80ee89bb17145a040bb816e0d240c0827f01761374724837f06f21c341c08383106f15545fe858704fe0d2472089051b7d137605d80b706920dfc1bc8181089e394426e881f0e1913763f284dc8e1b1f9441b444f816e06043f285f109920d245fe87910b061b143088175003e1c3205dc0b70302113c05d484792a2252c40fc2f11ae9117e1a482ef0a8e211a227c37f06f21f94227854708bd113e1a4827f05de151c4da891911e6234c6b587390a762ff43c88b7f0f5a26ac2278de6817706043f280b706920dfc1bc80bb0c32137440f8d748c33060405b834905de211c71f8618908f35d44d7461989921f942f886070c2205cc0b682ef069209fc15480831b6a141c26f85ef095e129c67440bb83021f941bf83790c3202ec22f4837932628fc4a8481f85c20bc41eb817512a1117e5af898681771a7c26487e50be2117c00f80bb02ea1dbc3088275102316c42d6803c8fdb13045a6470d8fca17c4264869f088618443b78765095a05b4138805c8c33060417780b714b2061430c40bb8fca17c437885b10175186634f8ab0816f060425b80b68b73152454145ab87e2140a25bc553068b1f7c58540b7830209fc05b84b706860d144f682f10a8e26dc5b6855512a50d161a2861887fb1a4c3b24345868609fc1788d7505520d1404783fd0aaa252a2cac59f006231021a2c34305e209fc5428d750fb20c841fe89af11f2249449385330a9616ac4de894b13920d1422787ac87fb0ff42b3c5b30b3e00c455244b787020dfc1c183790e6a09fc3868901126a23844f6856705e235ac5bf8547136e023c25b82ab13b616542dc86db030a35dc4f18b410b9214ec4e2470d8fb20de461386010b3e00c41ec827518810d164d789c90a6617044de40b7830202dc1a289ed0c331f644998d14868b0dfc1bc827f06420bc41a2834316da18644ca89530fca1b560ba830307b608b41bb81330992184230cc27f05e20d0c5b68d750c321f642f8894b06de2a940ba8c410c87131c30846198fb217c469a83fd8dda) (q (ReplayFast.packedGroup 6 0x358c02780ab05111ff60ff8bb1049a24bc2668a61126e160c473806f00da017c46384f309e21e3c3fe86c512561dbc3b5867317ee1bf47528776849b2d2c126890e9697241c5d884cd14c224dc7a28af903fe239c037806b00be231c5bb8e750b0616442c78a250c1a282c2de87070f5909364838bb1099a298449b824d12663d1457c81ff00de01ac5a585bd0c1a160c3fe878f0f2624ac36682251c721bfc33d8f3c969701b403587b10bd20de448982f907b51ff6325858318261e3c278868d1695093679f81ff9822241c0ff82ed16c6244a0ffca61126e30742c78591176213344838b63122607fc3c680b1143a239c02f87e50fa624bc49d8f45049a087448b880f0fee20143fe888f106a12d40b1874701b61a1c00d49178e0e3322126c8e700be231c0178a25111e282c25a87071cfe1d0a0ffc0b10a3a17a4530893700be231c3c887e503fe24bc36a8a390d9e22c20ffc283122e09f448780b1143a298449b88e700be231c3f287d3125e24ec36386cf1e8a249c4038a25190a2144505890b03fe09325b1ca61126e30742c785911762133448388e700be231c3f287d3125e24ec57c8b631e861c1c7a28a0b1846289444586cf1d421e447a3c21d0e8d3d1605785cb0a353d0e53089370f5a172c79e8f418d9e1e4410e873e9e7b239c02f88c7005e28944478a0b1d4239fc3a24dc5860231425b1c06d00d219cc33d868716c534ee24c8dc4984b067415c4c1d8ffe2ec4266890714c224dc02f88c709e613c43c9878f011a0fc423582250d8a1b1c017892710f218fc3e9893b0ce6249c1fd868d07ca0f7c6124b4b87e22d2a5fdc6c7174d2ec648380e3123e298449b88e700de01ac02f805300a2231c02a853b0c1216f42ed85d1127634742c384cf09e602342788eb70f1e09ac2b187ad0f6211741128141092634ea534c48b09321cf2530c7dd0be23cfc4998a610be23cf45d88bfb0f4229a449385f1183a1334037806b17f618342de85f10a361e841a184cd11ce017c4638555120e02ac0478b7709ea0abc1fa8a1b03161fac08c87fb1d113cf63718f3c94071a3c5014f3f8aa617c279ecbfb0f393cee037806b0c121744073891e9e6b14ec29541eb85be07ac16c4d0d8a8e140a018c59b006133ee2c5878e99530d4465482ae983b151c48d4bb380a6014402a85870baa34725d3c5870f1d2de61c287070f6509361c2870704ca06ac1264a7d87e218fa3b4c0cd01d9039e5d3892b11ce231c53e8c13183a1da4349892f01ce147c28d87ad09b2135c3828d0c81cf2e9c4958a7d0ed21a6c485806b00d2029c07382e105ea2eca073c0a712561a4c497869b121619cc6098c1d124e239c035806900be231c79a890701ce3cec48980b5016633ec7228b7899f7020c029805100aa33ec27a891b01363cf47014f3b80d201ac073808301da1a6c485867300de014c02880551e760bf421e8e0307e23cf60c58f369e6b029c4958c13183a01bc03480b112263cec79a843c9e7719941498afb05bd3cd621087ad0dfa2e5a67dc8e700be231c26b8b798f5a1c1c3828a0c8ed32e9c53e8c13183a249c495850f11ce01bc036806900be231c01a8443088a10241f8840716f2146428f87710eea136426b80a70f5a1ec437e83790496051479a890719f6244c14982df0386242c342862d0d8a1da43f5892f0e0a282a79ac06b00d2014c028805501ce03b4041809b1c060aac0c5831712153076037806b0b7a18225bcc06d00d601a4029805100aa0b845bc890701da03bc066809b0392380c0fb82f1121529f65d3892b00de01a43468a7d0886111448d840907e21334037806b0a3216f4304858309e12e9e287806f00d23cf479d8f35174e246c26685190812110c34f8b43125d2e9e325850f183a1a7c201892f174e1bfc7414f3b8a1e3cec79ec64b00de01a402a867318353cee028805300aa170468e806b0b7a01bc304859b123613342cf89370b0617242e588e700be231c27883f1174e13cc3c78793023611ac1128a2514161c2c32f82470f5d3cd64938f350be13ce604d85069e6f18c43b982aa9e6b1f743f28937112e24ba799c04f108a06ca798c38d1e5e048c50a4f2f85f20ad2796c2770ecd3cae10886c09e4b0adc159812f1e493ca614682b306bf0d7c1b0803c9e4f0a3c15b82b30c82191409784811e4b08d401e48bb8fee22ea791c20f0672097c35e4e7f847a39fa790c78f0f261b341a68b7c9a6b3a0c28c851f0e121dc426b84d91a693c7e24181330079358626d8d609e3b0a346134f1b8242042a1b2cf1b0b6a310459a83650f3d341e2b585630282044c6834f1b8f421e741b38b349e3313242a386069e2f07043344f1586920d3c1c4885b16f93c4e489805c9e2313243f286109e1f003400586349e1b18845284b4586fe284c16386fd16893c2e483805c9e131de47704b8b888a2e2c2204e4587be3912783c5c10f593c1623984589e0704940844f01824e042a77fc2e717b91ce6245873894370fdc1fa8a1a9d4b1dcc03a87ad0f5e196432d83df048e3a9277eca75089b102c1f7c44d07dd3bee3098ef5113e3be477d4a1d8a3a125428d489f913e287277dcd4d1416076c10f8a249df306b46cf865a9def02bc28d813d01ad2dee28d8b7b01ad34563ee8d149deb062450e4ef386020e346604ef186020b725d2c5531749) (ReplayFast.packedGroup 6 0x2df437e87130f5e1eb44df81490b8a19dc22345ed89be08443bc85ed1caa27122f6c21109be13843bc85ed13821b1c3c88343145517b63bc8c2b0e421c8c2f68bf70f220e9c6484c2b8d7a1b7c5268459094e30aa1b2c7d906c92c2626f8f9f137e19cc0bb81bd12be1a1458489bc9f4708440c14f9f8ce6137c33f867712be26f40cb8b089e3b137c7cf898905ce3c744ba4f9f85c2137c3bc8f9f12ea0bc44af81bb1f413e7e17087791f3e3e861c682d69f3f0b840bb8b109e3b0b84176894706ae3c725b5c7af160a2daa7cec6e90f493e6e7cc89630cfe27527ccc6770d0a259278fc9db0d0a25aa018c0311e3d3c960188f249e5300c4794436580620d92793c0311e4d34560188d1496bf00c45af444f8062113a1bac03106e9312e0188c4a996300c465845b7806216da536c03114d9224e0188892944300c45104cf3806233ca675c03119d532f60188cbc99d300c467446f180621bc262dc03118b532ce0188cb2966b00c459a4ad380622b4a5adc03116b52a960188aa4967f00c459f4a31806228c2527c031149d007e018801e949700c4525403d806200f2516c03114591ba601886e8945f00c45174f97844a399a780c33f067205547804f9589a2134c5074f938cee063452a8225054d3e46349871d082a19aa7c7c9d11db627c27c6c6130cee18b22d3c0310b4e168c01e4f8b8ef227f27c4c3071a893e1e01881a3150e19142408f249f0b1dcc1654f838062176c64e87bb074e292c062852e98671f7c619435f80620d7a7c0c23504660aea578c097061e2bc27bfc0310dd21af2774c74b1dd13bd601882db0cda3bd43344f7d8a8e141a408c031102136ae3968daa8b5300c43eb85a89ed700c42018dd10c7e19146698483046600f255cc3191d5225ec55c89830d5625f43c183cf0fae3daa355c3190fc21aaa7bdc4a508b13de60188455007a1684081857a94e31a6c5384f77832e33c27bac15302111d76305875d0c1116062c083370d813dce12f82570d793dc6082833e9edf19dc4bd4f6d8826149a752c6ad1d493dae4bc889713013da6176896e9ecf1f947964f65835e063a7b1c1750c1d3a562b4856302863a527b0c7210f753d7e356876e9c070e741cd8e029ebb09d41ee4f5b85061dda620c0310ece1d9413a84c718822a943d34f5986fe0a0c1674f57912e25f27aac0310bf605cc659876a9ea706fc56f4f51837a07d27a7c53d0a4d3d362558b1a8a43172c3d881450a41124e3d887ad0ac6092c2498b6a97ab00c426485530f0e181c18d8319003e2d245ea4f4b92e20a0c4b74f499346267c4ad89131341336666c89589e87268c363899e979f184c5e74f3f814a03ba79ec1bf05ad344e1d48d129e7717ac5734f158836322277ac159149507e600e81f89d4b00740fb4ea184ba2fda745c0c30a5517b636387151381017601885ed00b922f633c88bc968b0a0c5a240b7852e02da185c1cf061506063d481809c1b00c4091803c9507019c5414e0786a23c5205bc1cf016d0c2e3d4830a9abf002c77a4a1b8016286a6acc67f177d2dfe00a8b7e83030a5c0c04b8780162e1a6a6c0131a99347646d8d589a1f0fb46874c1d8cf2381a39cc0670e711cee00a873a98270c047064a3f87c228fa608c21903f929de53b8bf78062017258dc03116352ece0c283f10c912ec614582f907320b5a5d7c1a905160be40f482d697230dfc6804b79833a30e25b1c08505552d2e14580c105fa0b6a556c28b1871298651287389487023c17282a8926f1a9449b4a358b061e3a49dc30d056524de2a88933863a1e12497c221043a076a495c68d0cd1249e0d48aac923f084435e491b8626153c04d8c7c92271b1c3cd490f87261ef2485c1771871241e05888e784fa0b2a45dc8bb0e21231e1cc8ade8fff020c1a182b48def132c3bd45f190f20fe2223cc2300df1c2c3d7824700a901ae13e81e480bf09f474540558c26196a029c291172101461a18035830a0aca019c6cb16f900c602f8c1100be1ffc029891b0a8e00c4035806f0c12111c02a805112763cec2f784df1ba229842de8033006a1cd437d87ad08b22eda223c7d300bd038e3628a4280db16342c58a2480bf014c48d85470be100c602980311235014e02f806d00de01ac029805100aa1334267891f01c6347429f85d10c11017e036855500bd09363d880e7828a146a034c6fd03d1017e223824d127601b4530893700de01ac034805300a201542f887e30fca24cc49780e7123e038c37b86091e76244c2de8d1d0b0e13cc04180ef11ce017c0298051118e0154170830f1c0609f474d87931cea158c3d68b7906a2357a223ca61126e163c3c78a61126e163c03686cd08d624bc3f285f10a7e2e6c48f42898b221e4a126c7d300da15542f841ff8ac61e3c22386c50d7501b6530893703fe01b449d824d0b7a01bc035860d0b062ec4266890709e22ddc48782890a3a0f7c27987930f1e11ac1128a348ffb379c1fd4289814e02c45998912849b01b449d81ff17621334483806f00d617a428d8913014e0a24306858304990a26036893b120e2ec45308937176609365bb8bae80db07fc5d884cd120e298449b88e700de01b4035805f118e093449787fd0c1a16f43d887ad0dfa092c3b5876d0d8a19cc3498bf70d5a1a7c495890b124e1ddc57c8e070f361e3c7a285e90a36))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc4cb500f8fca1daa806c15d02aa15f2805c293200e02740cc803ca003048c0844b0184fe2c02768c4571da13fde4d984cd13813b467fb8ed12001402655287a4a00f3244802c2f90565400e4cd84cd1331400602c8fff8afa3ff60848121086210b43044ffb861e309a7fcc96d13ba279448989829fef115c7954ff585660ae418980a09fe709f41634ff18bae053c3044fef85aa3742695c4651bd121c64388777070a34aa7f6c03d08aa33a27b8c28d0d7a1b7c659835f1ee13fae0a980cc9fd3278c2c389ca9fcf00e401d83769fcb1f947b14fe38cee01527f0c37b06fa282a7efc1a3061a0aea321c7e50c853f7623c847f0c213f6e363862e9fb309bc7ebc39507b53f5613b869503ed0dce1b986f50f3d0d8e14683629fa70a3c15c4fd18e2e1c645fb4fcf807a324467b4fcd832a3d427e5c47f19212b162648ac49f8b151c3dc4ebd8d361c9458e4d25833e0aea29cc09b0a7133be34786688f8703cc69247b98d1a3daa397c72f0bd61f0c3dc87b500ba0a4c0e582df0a4a33ba3e1c7251d791cbe39787c31f8a3132397c3a907561cba7e4c0c106060b72776c7231dd93db629a8f6c9f8f09bc0f84fc581863c127e1c0c3072e0b7a679c30119e53f061c6833a9f7f3bd46e24fbd81863eba7ddc2530ed53ee6257815d04be2fda7dbc34d14453ed61cb839517ed3ece0438d5e9f6319c47d7c7290e4e2fda38fc71d0e3e2fda7d6c83d10053eae14582fb18a11cbe0e48bf70e5e179a7d4c28b05f633ca7d3c01f08853e9614582fb1e793e7e01e84050a053de633481cb14ed3c7611582789e37152c40885069e0b1cbc3988bf69e03175c7bc4e5784a209e26ffc30315dd35f61d287bd0e422fda67bc097056933ce0e182da969f15541458b4b0182351461b8b4f163532762c3856899230dac1b4803c985730ac2bd4b6589c22d94615c579020a115401e4bdd82fa1b0a5a3c7c719392b7e0dd8f0893ff1a1c39e4761832e1912329c5b11965113e0ca82b288931e843ce86f306e9111e3eb85b68663067432342d589be13844dd8331133634544e285ed138e111c3b082d513120de456f8dff168e25d2223c4df13fe27042f689c71a2a2714198899b0efa13844dd87790ca605f40bb844906fe26240dd895f016e25d417c82b319fa0d0c1b4844719e626f2224c4df09c226ec198899b1a2a27142f689c70ca605dc0d489ff13821de43d88dff1a0216f44ba89890fca0be415982b7089e13f427f84488ca7137c4ff85ed138e0cc44cd891d11ea1de42658bdd15be2624141837f1d360b1c64a87770ca62daa56fc4df13fe27042f689c71a2a271427089bb0662266c3be877915be0de41ca83970f622fdc2de84c10fca37fc4ba82f91e12152c7b14adf938e0b5c56f82f912be25d41a4827f17fa02dc6fe4bdd938e1df43d78a1306f2262416b8adf05f2257c05b8974968f137c3b0898905c21de40bb81bb056e257c04d82f5128d0b5626f876113120b843bc82d493ff137c2f689c71a2a2714198899b09c226ec48e88f511aa01b6605806d13fe28ae38285c50f5927fe1c18e771afa308c790406d981639dc3d88b050b8e308c505806d1e410b5616b82d90376257c17882f512ea251c04d82d48ec30b8426f877905ce0bb41758975128e27fc4af475d8fa21d461b287230e422fdc1ce8e568bdb17b41cd839d17ee1f4c57445ed8fa60d943df84fb895e17843968bf686cf08345fb43658f761ef40ae85df07362fda198c4df0bda26f43ae8367138e28ac1a184fb06f20cc43d783650dfa27145a3879089f7137c2f689bd0eba0d9c515877909f604945fa44fb89be17b44de875d06ce28ac1a184e11e3a1de4648834106ca042c67b89c502a6052c3c9858309f606140bb819d05be25d45ee898889f71bc452786470ea213ec3b0860a945713843bc8a2b18560ce4648c179040a33ca615c211067e2f960aa810a9457137c4e38779006e2f941bc87b10b7a2044108833f02aa0484515838f17ed28ae26087e50c191d46304860d09f6191c3ab864486cf1de451583930686137c2f689bd0eba30ac270877919220d9c0998125025627141a0879102f21b14323864109f61f3c3de87510c2132463788f009857137c2708779007200ec679818502ee05e40ce8f0512ea0d0c77f898907460b7c77583408ebb137c3bc875d1856271464886c50f220d0c515c21114553c1619c833f074e042a648c77909c2137c2f689bd0eba324432384051e03084435e8f2b0e56116272ac35b06b200f2648c18502ee05e40ce897507260ce41a0834306b6042c77f815305be2622615c75d0ef2084472a4b098d1a29da3aec4df138e13844dd89c10bda26f478e891d11ea23543bc82110eba0de43d78b050f621bf437f87070b8e293435e89bf18461b1462586e30dca04344e28f7b0f221e3c338858b035206f45848b7d125e257a3aec21106720d0462d8343024a042c625805900ae054c79587331e0a31343238989030a067477f89748bdb137c30d82110bda1d744e08c2b06860d7463a89c49857137c27089c70ef20cfc19c815506f2042c3d78039006e1bf435e8d150df51d7626f85ed138e13844dd82110ef20d944e2844706863c0419f833902aa0de478d87af0f621bf42de86bd0a8e1d72223c91d11ea23543c887930d8a1b4c368858d0d7a) (q (ReplayFast.packedGroup 6 0x1daa075c0eb066a41d42bacf2b0aea2fd614a8bf4a0eb03ac83a8c2b214f082419a8359199d429639187d120b9428e0838340a14312ac257867084170a54105909f838e2fda84ecad70c0d4186830896aa0eb03ac19a9074a137081401e50759e561de42bb8bf4a0bf0a341ab8ffaa0b71384283809d051a0ffc1af8caf0079039615c80e50565410e0c28634a05f082c0dc8bf68417082c5fb44318d76425c39940eb81d618ec218905f0fae1e72650c897133d072e0e582d6886340bc075863b0d2e1abc354843119420fc4339855d0ade407680e8e691c4940be07584311b3940764d38fff93c627a46b389949cd30604734897c9ffb1bfc32f4f4992ae2efc4b74ec78aae3672712cf4912e110e60d7843899430cd420380ea8c771a8c07544078f963282075c4070d1a101c34f8e2501d6101c218847f0b0618ec1f8842108061a9c84a8ec69e072d0c4d14ec7a0b6410c8038ec7010613e44dc89b11366359c4c34ec7851e40a26efc0bd17ed1e9627185d10af103ae20380eb0f4a10045524da78a963ce2579cc911275202604182b88867268c0c0897c885b056c0a9857c87a3369c4dc40eb880e1a7c203868d01d508de175907481d7101c20186a7085a10c471280eb07e2423c11b90991ffa17441e8877a87d742343d643d18b7a0a3c826905920e62fdc37e82390f5a1334575902f09ea2e8c28c8ddf028a202211bc42d0862423c203863b0ef240cc22b85d31ffd07161b3818281d70fac71284070c761a9c2009007205a1a9c200863b200e100c826868d085a10cc218833507e2423c11b85bd0ba2174c82c84cd173613d480a858f0012020c6ef8a790a32146c05383d105c2034c07582dd038a3c2a1e8caf30b7a1eb437e9072846f10b421884010c76418c304817307a200f4103823695e724e44d489e5130625b42058dce87d7101c34683ea956f08b41bb43eb9c4a3b1c203861b07e210c4210842d08061a9c2008c91211e404c618904d1a062adc80e9059099a3b5c53c84f515e61de484c8f030af616f48178ba31bbe14640a283ea901324e45bf89e487d70fac5fb90730fe608e437e88090f5a24e45bf501d8ba24072579c63b1e062bcc819501d89c615ec80e852e9d8f101c21884211d8e42562e8880a9d8f0a4c218842d211e0cd476390952133115c2e98578a12b10c4216908f0c7640ce1b386bd1d42060a763cf0315e61de48358ec72065423e2eb8ebea06740cc5fb421f8e8a087c39e4ded865a37b41954cbb824a32ea712c3351c493ff67fe857aa0671de40e282de831f3eb40c7501589ea04742784e5b8506264a676c0b316fd101e68a84069617271c4dc89971a462552203cb0b09c22d24203842d16ce00e421886bb0d82396c2eb8cec9cb704241b384af0af92c2e81e8e5b0bae15ec218842d1615396e80a908f0ce640cc2de85d3212a0fc472d9072a12f1aec12c86c0a12b40cc2e98bf70e5241ca819d03d0af240cc5b3509385ce0bcc4a05091933e284c4c6508fa07a17542bc857b086210b45b38609029640ca846d08b0dfe264467089a2a1172684670898e9cb71bf43d6856f93ba396c2b75089932225f417382a8a10f27144db898115ca254a842c0570e65420e4d18bfd12f942063638e1099db15f46768608a0ff067c159507d931a225c4c8507b85063b5a80ad03d202a10c483cc16d1e2141de1a4832ca02b3f44216843120e20ffc3f28f1108de405283ac37f146d41ce1b386bca0e32d9c35d506f8206361c01e506d835e3f8a7a5c7d10f7930c66188f4aa0d70b5c0e28bf6a0d30dfc4c3506782ae4002832c9a706fe2652831c431085a181a830c18b1301417e2d28b48a0bb09c43b550118ba612c212bc25704a608da768c98d05ce25e262cc2090d8116064dc8b9b138d0cd6768859b066915be4ee89eb17de27c22b6c9c5130226540358952866b3b448088b490d1a1a7c62c83350ade3caa19acf730ada0cd422b8580866b3dcc19a503f82b22fda808d03f0d463b4423f90110ade1b041039050a0233b442cd8ed10862316481f8f730b060de41f884210d1a1a9c34f856d20ba0eb40ac852f179240448268b9b1ba941764058bb520b741345cd90599baa271a2b6c56d0d7612bc3994c599da211fc2d0803d073a3dcc62c505781420aea82ac2eb146d414e4b689831c922552828c5a10079413e4db84cd138941364cc89b9030225ca825c793134e26dc4f6898112a609fc5b6503980b240e2824c2fb204d411e4cd80b1128541166488fdea087266480184f0a00f0a2c8034f638fa63d8a820c2fd204d40fe768903d8b362d2262cc20718b22fda81dcc9105693eee12f8fbaa073016c1d6501f84ea407a81bcb9b135d0ee630783b90f050cd639986bd066a1dea7fccff913d540d6237803ca06713842bd90010862141a80cc9d913de27b480c89e0a0632634176894aa05f1ec4808c9a9132e0a0c8085013934a27bc8098968a05740ac4d34e6b877639aa816c9a713e240ae4b5830b130140a664882b89bab266c0c0897491933754464502785160ada812c99705ce260a811c9a3204338444be501f8fb61daa80ec1251ee9406e41b900101dd406644b89e6a02f066411b501582e600f2105c20b03053fc61d38bf69da33b4421684311ee63fc45fb5013861625fa808c96d13de260c178896d13ca) (ReplayFast.packedGroup 6 0xa6339861320c62a442de8735176a0fe44c089b720c20bc477d8dbf1df218c437e870908d60fd45e380290b9627121fcc6730c26418c81b83f8a0c70054009865ca06f156c60e8c2b0f5e1bf4582861321ca01bc54885bd21d63b0c5e389749d87184c8728c1d1522062c144863116fa200c1fa8d171d861fba615c61321ca01bc54887ab0292015432c8013092a21ca5dac90d05e22ef2439d0eb10290fe6339806f0992184c2de8973215224641788dbf115a3a6431886c513320fe437e87e5178e403c237826320a242fc0ed8c2b02ea0f340d48f09216d206631b89d512c62cfc4ed88190ce621cc86086170ee2156c8318bb5206d430611c870b0f5e0de41c08385133e26341468357142a3cc40838cb321662fda5dacdc3093212544de865f09c606bc5da898ca0c716f40a485cb0f5e26f437e8bc6a06f13244d788f9124a23642de8815101e37e443a87ef005a0fec27a808712963e4e2aa8fe490e7156c33988d9124a23e44d788730f5e1c2c58284c90b7a3e4c6fc821320a21f9485f906302e632cc7f6c03d08aa12127c9c7af0dfa16f45e389bc9bf326bc47c892511b243ac2c7903716bb11ac3c748738f56052432d8659035a125439d881510e636b45bf840b0eee01d45cc8f9309e920664ed89af0ce625e45ae86730512185c3b9877105e223e449288d90b7a156c40c87ab016e05244cf8fed21820e140d6823d1cb2263432f81db00a6061c4de85171bf21fe45be80190b1e2dda6fcc8270fd203fc6fc428986a20a227f6cdc3092a26f432f8053035e263240cc2f10f5e206451b86fd133e26343f28291071a316c10490bf02e63fb2860c773016e052440a804f101e21b4624838896bb26bc17888f9124a23642de855b21821ebc58286fd0e162f1c4de85cb099a3b5c40787f70502222487787ef005a0d3c0c38efd16ba1e4a877c5cb21d600ac2c783f2978f1f94264853b178e181c3709050a1831eac0a4865b0cb206b4860849508162052853c4e10a8e429a5e5c67307e22f2c075505b89c2151c2cd905b0a0543b65d18ed7099a051403d8b7f0a3143ae2e58a0b144a43a62c88e390f25439e207865ca1cb0fdc368862ca1c71f94870c17515893e4e2c783fa9df7062c178863107ea3be4860402985e2308c45586d900523e4c1408efaa183196432d87ad0f5e12540a4873b1a9a36b47614fff8fb21e9a6e7c4c90a76181a1fcc7ad0cb21ebc39d83df10e60fe25e3c7e5099214ec2e8846f20a2181a5aec4ef055d2c560538abc8c6f345431b46399346284c4c846378d4e18dc5ae90c10d3e279431c896d13e226a44f589ef1206238c49c898304fe0bc41a482a91d1e413404880890f222ff436684eb162a373a31bcb5d13e243044d48637178e3ffc186828f14413ffe4f78983204a038a5e3d0c116ba26a44cb82830d3e27bc4f889eb13ca240c471893912da0bac51b837d06f639dc5e3870118463c8474789b919db16442c78b7c978f27940d782eb13520a0c33982cb146e0dec1be88e31272197c2048bc719da271a5e3c0a70a53138c2e8853b0a512d763538bc721822d744d2869f030218e44bf4bc796ba264c4f0869f13ce1bfc8608a13134928860d18a210c8d2d765ae8bc70c7318dc19886390dca401a5e3cb5d21821a7c31b86730d4e2f1c7ff90e1211a12643d590e313221bfc4c750e38506382c19886c518961b9c3c7810d0a16438c37f870712ca26c4175858f1d363472871c96720aa277a870ca130f5e1eb44ac88ef119e24444c88e4321c21e443c7873d14d20d342328d2ca1c31b141984e078c2e19625e3c9a11346256c4c290cf0dfe35643b98bc693f713844fd4d63843a22c25aed0c10d3e19cc353902d21c2381c7478c2f209a060447688cd121a40b42198dd516ba13341c0838315f239dc6118d631e41381e33986a7086618dc4d086ff0f5a1ebc0a4843313421bfc4ad89710f5e245447888d121c20af46178dd51b863a3c82690e30d8a1e443c7873f0b1e099470350e38c8e05e435e86c108ae1ccc11c8ab2a1c310cc6188d031cd22f1e47889151342256c4c286ff1ab206bc48b8e9b0f5a185c165865f0a2e12545e34b5d8f5e2d7413f8dbc81c738440718a58a1bf160c5f34b5d8f5e36f45ae8819869238443628818a1bb25cc1738986a1b7138c5da50d985064152285c4e1013a142a66dc11d19b504f60a3813ca1af0d2413f8328a1ab312440750d385e20bd449f4e59835a396209ec13d01b54346270859b1b4d433e4ad82eb130918de31b80eaa19b39547e050c1a182432662586e70dca1ade08290511caa432435b90cb852a0cfa864c57f0ef2431e108833e84530d6411483389f830a447e050c584e20982861c7210ed5430634f82951e560844860845508ae1af40cd803d0e6604147b98bf4a1833cac108818308ae1af412e87328a17169c28550bfa0a210d21e5c6070796182221ac60d086a182a85ec30f1f9d41462ce9050a17714fc7f250b388ae1c5c35d50ad871e42b2853c59b0a0518ee57c8d1c866b26c45cd89be81d742cc19a8b4901d50cd631d80eb08fe0cd4853803d020a04cc64c50b98c0a0f6285bc95d035e261a85ace55155542ce2cd80eaa163395419e50af8672093c1ea50ad84e20f62855ce7f043a29825c1c98717062512854c9730316257283ac4a1095e))) (q (ReplayFast.packedGroup 6 0x1ebc1238f3297033aec507419f861a05d400e80ef087a025c25984c30e8a00f4131819e901714ec405405390e6014a579c3ff214d2b86147889f832a2bca439c613113d014e01486370d62014c3d687b10dfa0de40e28301178e42320e2c6fd178e318484640538052160444b88fd11ba24b431b90190d6219cc2ad83f900de2b8438487ab038a25f4491887321d6050c0a384351602268c59f805313212cfe1738b8095c3184c3d790bf1855071644b88fd11ba24b430986fd0e121eac0e28435217e43aa0e2c5bd11fa24b42ad850f0a760a3c40a8137028e3b3c59f81c5129e0bb48788990838b14ec1868175003a2d3c0778991032a2f2c4d190011eb22b840d481c49797293422b902e967f051c46e892d039e2cfc4a7813d01ae42fc00d808d1cc52cfe1868b4f132234dc1668195134606a47d14651820a02822fbc59d0986181a2c0c9b3112e26da21ac9c1112e2712014cb3f0d5a00a44f884350c6e27bc4b68581135227744f286130ce617442e985d709922fdc2fb8651113f2f2c8534651938e279448188e31272156c4dc83d10c261ddc60e90e51f1a0a1c87e83f50f2e0d3444f4581805218dc21a85d30bae1f942648bf704e217dc4b689dd13ca16043cd89828bef09c43628719201d16062e985d717ee0e3c4ee89e50c2619cc1468357215e17dc17c8409171110d659f86511eb600a487a89a913e218dc2ad86ad0fca26e44ee89e50c26240c47189390ce625b421a84c902ea181c4aa853b138e0f448728c1d21fa16045cc83f5011a43dc5be50fd8c261ddc14390e50b222df45b490f91dfa1fa27adc02921ea26a44f885831eb643ee5fe8982a1ef345c87b4f5b8d5a414413a859d19221f942c18029137243d44d4863713ba2794309867309923d6c0ba816d0c02007c5e5843d08122e2432c82f910da1bf44e3900f1732020c7c04f5b8c1e2e3c29d899707a23d6a87ad0f51caa1ade36f86b6a1f30fd427490f78eee0a1c3f450f584220a54555833f02aa0414659875682a305740a84f5584e21c647aa50f3821215f2878c86d101517de1ec85f702ea007c5e5843ca1df13344c34d699ad21dda0cfc30d033e07c2876c30118c142fe369862f209708843c84c61852631825dace5517690a7614e84f49d2f09dc18687e519220f5240cc4c71031371e2708502997b1b4c1a5879080531ab4014475b92462df23abd0b317ee1c6483947538fca2aba3a4c3171b8d1ade22a8f2a8aeb04c401e437586ea1e82014c0290d6e18dc2ba87490eb61d5c36289d919661b7c3a9896913c205cc65e879b12fd32f64d2836b171e33844c947538b7a3a5a35bc5750dc232cc36f86b68aeb2cfc3a98574978f0a5465e4575978e00a4825897f12d21ec42ba80b7134915d626488190f5a1ec437e83790aea3a5a82ecf2b1556115472a504b8b7a25fc4f684c910321f9474b87170e3241745fb89a502da0d2421a8ac50b06412a82ecec32169405e384840d0cb12f1e014863713b227843098bc712d13bee14582f905ad3b0e1c78eb387222fda5e3c4c90fca2f1c2eb85d317ee1c6482e4bc78992206464887e50ce62f1c74b82750dfa1c5c38c8bf702da2e3c5df899296cb169c5b24759840e405a014c0291d661b843ab87591966169c2a38611025236d2759c75300512a461c6829117691d4e07590a685830b043bb46518b361f9478c40298052194459f89e30fca1d4c54886c50eb61d243d887911eaa2dd2548c7e509921d4c2eb85d30f5a2fdc37e905c8ca32cfc0148637152226bc2648819124a23643d687b10dfa1c2c74b85d1137a133487686510a312a460148a9112ba184c26488191212232c3d686fd0e163a5c3d885d121da257a73ec5911cf92a4601484c910322a4417082f5217e175c2e987e509921eb43d886fd06f243bc2d081731e220f6c2aa82711e152a4626488190c2600a43398a9120c640dc77d85d10bae174c75987ad16821ec476186fd136e0fe460e87e521de04346968a251332282c0828387219a261a877ccb32069430638c8271071e3d541ec4ec3a06e184c8318a910f5a1ec437e837921da2fdc3f282711eaa0f644e28ec3192225d2759c06100ca246448e81e1099a3acc3d64efb899220640148efaa17f132440c8efb9df61eb25dac33b0672041484d4029967e00a203dc07b01ad00a60148bb513c53e4e6cf87af047a091c0ed4bb58b7a1d4e26488190fca3a5c37e87530e2e1c643d78bf706f205b41ec8ea30c19206636f80eb17690cd64d883f70b1e0cd2014c819005225ac4ae84c91212184c2de86730ab62f2c5da87e51d2e2f1c37e821318561eba436c2f90516104c7da906a805318dc26488190c2616f45e58029176a3e4c43686730fca324474b86fd0ea61c5c38c8bbf17ee26540b68b8ea06f06b438580549fdb11b4316486d89922ed43398fed10d93e4e264903705ea3e4c482503780ca01843398da103c206140d7900712213fb63398c1d0b7a156c61587af1df71bf474bc4c90fca2f1c370846e978f00f40b990be976b1b7c22a859d090921b61fc806f183a2a44309855b10da1ebc37e8b051232418c2648bb51356172c5058a25021a32cc3f2846f20a23fb25dac7af0dfa16f45e3486d9232184c8318a910f5605245df8659092a20540278b7f0a2221b43bb828707110fe63688e971f19) (q (ReplayFast.packedGroup 6 0xfc4047863f1732312c2c181730aa6182a203c9b912e6261c834806b128907967998d390fc630c42038bff0f760de41cd872b1c063c2c0f28f1297ab3ccc215cd390db642cc31f85530992106c7d387e10d5609dc215876e96b726e44c18ae512a92b467998ad116b6278c79987e313b6184c2a98789060a30aa5adce6b17aa2d6a69cc7e30aae34e25adc7e31e66154c5ad878913ca0c141888319203939ae3f18f33151e1f8c5ea8f330aa61e24188831921fe2d6e3f185530f120c6c18c801f080e2d6c735903d0881441e301903d0889420e7fb889707a12f563ef8bd49183230484145818b0226ba784c28b12163c22050c123014144160bc86c088f7120c23d876ea1d706044ee4f339e6616a4875510385c60bbc4a050eb9e661a8c875510192e239a44c150eba1d6429c79950ff994240744ee896d132e260c17188aca1fb10cc4f550eb9e661abc87550f993d21bfc4f850f593ae1bfc4ee508580b24212879c4830df543ae87982e121f243ac87a901d130640744f889a913ba22b44b650f99e660c14879cf330aa629ea6bcc1a51af1424684889dc96f30a3c5bc502f807200ec22a859d205e43ca87acd551e65328665089a8a14f1f343df90a70f7543c6086803ca04f06140419026994332844d150eb8d523cca69ecd3d12bd41a68348998a15f016401c859d08a243ca853c72b07394236115823107b141ee171897e9e673ccc014872b0e5a2ffc5fb505b834a191a824c1a320913e060fd8f809fdb11a47f6505792f2184c4bd503b8fa614da7e5cc4b0d6616847e54c718e5631c2817d0511e0215e27e5c1030af93f1e35c81829f0303c41974f5b861a28827a3c9151ccd3cce79987bb00513cce3e9802883d72fdc05e828b03d5392e0a7815901d905c62bd86091eea05c441b4e15861a065415d4df9861a40ea6eec36920fd0e761cd839d17ed335613983d29857269c4db89c520f626525e5c039090643ca579c999216e34044c3451585d606bc141851495c30bc445643a987521ef21d5c3ab17ed2b7e0b9860c95530c5c1ed450b806e142a45ec775117929863098a55143618b2448c9c310e7133468c40299a2a00a23d9c97105e6250a328cb4313cd18de118822d03e115be04c8db48a73138c56f43358626025c0f3c17118f9014e7c085a6805300a402989eb0c6e27744f886c713ca184c47189390ce6156c2b78aff03ce0cd2282c5e9132d079e02989f10c6e27744f2802913d62bfc339856f0d8e184c48188e31272156c14b87910f1e088408f846903ce37a219ac983031a1e443c78351053211a46ee8de883cf1e443c782210b22399c87c8b7c838b2d0c4f1419f851e14e46d38fcb1ff5014e014863700a6275c4ea86ff0f5a014c31b80290d6240640e289bd13b627544eb86ff11f2249446c86730b7a067c4bc81e712960cd4270859b0a8e15ec710850501d61b143c788730f210cd673a85c9124a23644d78df905122ddc73f858f1c2a1d120f3c9db0dfe26f433987af06f20c5c2aa801d02ea03bc07685bd03ce13842cd8af3013200f413983d30af639540a9900083cf25e473a85c90b7a02946fc85a11cfe18242598744833f014c31b80290d6240640e289bd13aa275c37f819f0f5e0de40f3854720b62bcc6da900b2121079e4ea89d713b626f44a585cb0b9226bc0f38335133e302c73b8df8866b0a2c18683571e62065482b41e7899a1bfc3d78379124a23644c690910162245c1ab8beb1daa2dfc0788285010e02020cfc30d0ce643440ba8555003a26bc07780ed099a020c05384f51daa0fc420487af087a067c1bc84c303ce32441e941c593aa275c37f87ad0a761744271850f13b627544eb86ff11f2249446c81cf0ce6156c0e28979066a252c1798e750f5e0de40a490ed131a09f448b8c93102a194453489af0d8a166c55480eb1c421412328c6ff0f5e0524179827d122e2f0c40a819114d220fc3668806866b25e429d850f11f224942ad831702ea007452d80ef01da26347688083017e09f415483430f5e245c74d8379102a0f4c243826f17ed0716530830d13aa275c37f87af06f2071419a8c6121210cd61868357032a2fac32882ba838b1ebc0a48379061a14ec28788f9124a156c0ba801d14b603b44c69091017e245c1ab8beb102a1ecc2438bf680a718dc01486b100a640644f189df0d8e0cd40e2897b13c638443d687b11342202e37e8379178d071618687ad0f620de40e2433593c6277c0e786730ab6202c4df85cb0b921b1c46d88fb12521e3c3c8811f10e61c1c611885311220cd42738593005a392a19ac9bf0b9224a447d85cb11b61b1c3c7879110e61c1c611888b13620cd48758a91896a3d1a530caf315c1202e28789e313be1b1c46d88fb125219cc2ad878f0f2229a42c1834310e61c1c3d5880b102a25ec3d281471c222cfc22a89a11522263a439c11f0e7e1cf43d7821d1cfe1194530480b93c6277c363878f0b061e9422a8ae08f6709bc0ba801d01de0f4c1c7900080a700a431b86b100a6202c4f486ff10de2c943d98409179610d46158ba310e626da615c3790352029c1628ef113292f2e27185d119a9202e439880a970306e47e3480b8052160402989e90dfe24d448088e10c2618dc35881cf10de2c942048495101610d42e5840b17022f2a405c5bd1015067e2aa819e9797) (ReplayFast.packedGroup 6 0x339c4b44f659eca0b1a88fc2831bcd44760088bd2a2370f541ed8e55192208d40958376a23309d43b34bbd921a2ef448451178d0a259a88ac96b0d8e259a841c9db165a278a483c9c512a626044ca82f3120d231e0df88c68ec31a9c3b04f69a1263da449f4f398d1a420a65fc317197d368e11383d293f727ec4d04b5f92fa1a044bc443f803e10fa396c39b0e5a1f0255bc54b1b4527ee4bd834913c51e161eb8ab707b515464ed89811b7e25aa18ac9e90d02276a075ce550671014e2a884e11e72026c18a80530aa20c544fd80eb0f0916965af85a49e2f1ca478b430983860c247df51138e521b0a888c9a31a022642547c7e1151d443e25584af0ccd095612a82510cd129de0b8910714ed44364e38983132e01ac4aa4b83970626aa790c9b91e42271a885c7df0d221dfa87fc2090dc21af253bc1710d2e05c487f8a76a21310743044a77a0ee29da883c4570e4e2932880c4a9094a2e5a102c205067d43fe1c890ef88562c6c5258668a06f25e413e898c94ef2f1c3948bf6885719b4750866687731c9c53b41718772174481b8170880f3f4465986be87731df41dc84071aaa10aa2fbc0a1067d0ee63f185530bee0e441c78bf70ba612f41dc4d438ba62fda3c1d08d12a517de3f18553157e17dc82e87830636007c14a8bb5098612046a145f78aa61f8c2fb90b4a1d7267c4d089a91346225c4d350b38412312c36050a7a1de262221ac435137d290e13e8a42a11b25344a788971295420e32282330c7d41f64cb8a73131d41de0838bf4863b0c741e7507387261efa837c9eb0d8e27727abc97b130626047ab8978a0a7023c156503d807200dc37d503b91b223e44928a26a06f138c5e2502f9302265413e8981132a254c80fc2e5178540760618bf6a037023c06e4fdb85c21e1263bc30918ed3cf6148839f1e793f6611881a696a703045a94f718a822afa3c0c7e10f01229618d88a498bb0a143f746b7851a084462e8f710e2e2fdc083833f0d6e0d7a62ec719041e3dc240cc8191361292637d90f314911316262876e8ddf1bbc62e4fcb851a06747d14a4f806e06945274f29851a0d7c79482b5034a025c01e487b8d4621ea7d2c64701d61902722ce4508213dde14882d69c0f102c7034f6d8ff22df400c818703c53d561f88e309267156435789329e9f28742084f03881210ea6d8c7b110161eb26b2c6fd178d31c61ee825307ad10d621a89bc94e741f44ca48198b0226e2337c2710e3217f41ee8c91103219ba2d4ccb3201d10ae3f181710baa16a42158553157e157488045a982e217544c1897b0ba625e47a7897d112e16a44c048918d5229ca328cc710b7a101c4da89e1134a175c2e985d517ee27bc01488910c2627643288c798fca09c436d87190ecd21ce36d8db0880f31c42de85d5080e21cc4d089a90c26267c2158f0290e717542e9887318f22792439c87318f31f8c2a98f4f15b72afc0c048738c261f8c6b289dc880f21cc63885d50ba616f420389a91e9e3c0a203c5a904fe31c42ea85d30bae0a5c2038adb1dae271256dc2970bae174c2ea84070fc63d3c7aa8adb1eda31e435190ea9edb1abc7b64adb8fc634e456d8f6d869209fc14b818120a53d5613f90830eed3d3e79986a90aa61324355801f1835101e5fb89b913561f8c7a78581209a1a945478d39080d10ae34e842a9e9f09c4354871918cd21ce4d889bf10e62682799c31b0ab21e1a790cb7712a9141628289549c5b195428e4c7182e23ccc4f08f211e9e279c4d2861313b229b44f6829718e227bc8098d67132638b47aa86c51c213d561a485f51ace264c0ba8555003a182421184bd017a2fdc83982931eed38b614b90130602269429c8bfd205e160c84c857b018e304c3998bf720de040c6254c71934a1f4c81d89931eaa05d471687d30b4241446258c71073a42343204f55869209fc4da8a4312a13d3e30989d90db61f944d28a6d13da0d2413f89c3136a3d3c8708950834309cc0d081f89e9f023c5728bb3055905ae2aa816b0c153d1e24c848b0e853cc626487649e4305c44da889113493c2604884f2993b1b2c0c68a5495e339dc79041eb9f4a07aa568c4e31e111f661b58af08893133c64e436186c22b421b9c7d906e616542244a839e1e2a0a28ac67f0a2931567878c54816f1ea405b45ff8bfe441a793c8d11e8d054e0a9901a9e1719dc037430b852e0c2a2fec5fd1ea939ae2eb8fca9c0719e481b4b4f85fa2d3a6e3c6811fb531063f28c408adf152c2b7419f89be067a37ac6f5203d30ae13f907697ff137c7b64bd586023f62568c28b1e61224e3e988928b4b16946e34a6d8fba29b2018c235006107e618b81f894a71c0450542d18db642ca0f2c0731bd905c62d4817082f7294c4d5417183ca3ccc29e878509c614ac0b882d10ef505c60f284e30a7a14ac5688f331e9e1dec0bd86450c821074373905102e12e3633e865e83cb3ccc0f28ac98fc62b225adc4d917191e260ce8f268e570a3c7c341e59e6607943f18a8e83cb2b447998d3903ca269c4e28981132a254c17280b1214e34dc4f841e59e6634e461881e51356266c4c48975128e0d2452141e597aa3ccc69c87e303ca1cac4d08971130a250c17280b10aa61e2418c895b157306bc473472b8e5644042a98ab88e573ccc69c84070fc61cac6638e688e5734e43f18b5b12aa)))) (q (q (ReplayFast.packedGroup 6 0x260a8d8c7190e2e3aca8d7c14f02ba3ba60188ee8a35b1af425486c08bcf1c9c2f351ab89c611de35e86c308ee11628d4c30115dd41de1c89076a34f0cec11481270079407e13e901ea1970844865514d8e160e043d74adf8fca2b7a6a7c6171a9d1d86201876084c32fdc0e383670e52098275fc5dd1d7d14b6296914d0a4d3e7e4088f9e829b05343044507813a16c4283442b8d1a443c21551a58ef230e28c8c73f0c7318e44f54f7ba3222722646c4771ef632328d1c78f13e1468678788d8a33f056c3b4519d87220ce28cdc5c113893f7e01c803706d6025c7ef86faa33327bc4e18edd139d07b60f683dca32f00f41398748a32b25541768996a3272644176894ea3231a044e646b5851e06f40ca81830d6a463e34d8668a31b3ed47d5518b905e058a6fcc30d19fa32446fc518991ea247446a89c5138e266c4e0806d137536ee2e08ce0991b1acc33341eb8d2a1c4c3338409151a06a48c0899713de07ac6dd8955138e0bb40588c8c98cb1c4c36f8c64a30f1b7c2638764a30b39541c883d8a30705d42aa8cbea303070c8bfc695151945f64dc858713a545ee4da8587139d45e6264860ca2ef17044e8517592de255c8b9c1af187545c63ee8aa507ad45be4d78681136545b61138278a0db277c4c8906d12cd45ae4cd8283131145a617e8d44a2cf027401e51658a8e37428b1cce10a2634da644c555003a32222d3c5a71b4d45861ef84f49cbf004400988e711dd36ae3d6824b0f612bd618b8af495d31a9c59d47cb9cbe1f2c6d58ae917ed32c64cb8f0713111e863d085b51961120624085028bef0ad40bc85f690c70aac153811b044a218a70fc2eb1c3d457e0d7915d96821c2424a865ea2b71dcc14087ef1a9a203c385865aa2b31dd43b8867f177e1eac82a50d585d606bc680837b06fa0a0c53590d50a29208e0d782eb0cfe196c3b982cb058e051430b865f016202cc5bf87e910463962517ca2f17b1301626a85c11a0e301428c4217865e313c10b81fc991313243568442945f28bc64451578a9a0d12558c69d1561337e2618cdea2ab132421e51518b822d0a8a7c53b082e14ba653c5ad194d3e1e1458f86a29b14940ad842aa18f0234279507f86863ada813c01f08893fd63ba82f305513f5617582f5132e25547e6c28b21792b6616a850694031f8c56c48b39242175449c47fd899e3adc3c784f1044a046c2358b7d0fea00bc40e887911661ff4049829b14021dda3fec00300ea1ff27c5c00300e6112413584918922112a637c5491b690f461e885d515db2bb48a189aa95db450c637425584aa2bb278ac78f0f2611840888f96840b0a541024df9a0fe00f2019c6c9006532263d086eb8dd616525e9c99715722792591c1a50079292e0e18a7094070f7c2074a019b261b5a4fec3ff0a190c2634c83089237409c27a46af8fee22042668ba30a322f4c0018410884326e41e884f4866b2c8c5018397149507ae00e8317037a3f5206fc55501be007421140df81be07ac05f8fcd14021abc0148555066a042c0608317003a108448d826f04b606540f8491b875a0d5c14690c688430e6c5fb8f3b051e0ed422740df83d602fc2aa8317003a037c147819517022fdc209843d0972324415940df862e108406f828f13f910860f5819f14021a9c21080bf0aaa0c5c00e8c7d012e45340ca8b8117ee17647fa41eb9f9a280435780290d5a1a9c2aa8317123602f414585091912020c04b80df1e2a3e2c6fc83f103d620648a184f49f1712f42618bf7072a45326fcc01d0aaa280448d828b0a12322404b8f150d5a1a9c7e680a7087a10248a981eb9ec60e642ef81ea9913155418b8c888a13155418b809b1f1614246fc847f1b4d246e8a7891b02d203328a7c555062e00748a781750ed100a62ea8028a29f280435386ad1f9a15540538317003a05640b4815b18fa025c8a6803b229e102421291510b2a3d8c8a9c8191daa10d28a8c15b0c11453e0ac914d02b61a9c7fa5143899e13344dd4ff5898610f45a486089e2b0654147836d1fe928067e68555062e00745008059017e05a43c4891b1e2928062aa8317140232260ba8c7c9403155418b801d013606543c48a0117ee450c2098c889f9b0c5c00e869b1f9945366488cd50079452e0e0826f03ed45268228401175910a6214803d08a612c28a3c05b00ae09bc0fb8b1b07a545166488d25007910d621a89c6a28703348a0c195037607d25b1c2f305022d8a567c549159d44f6346863e9d73128c257860e9d53133c4e94ae786323aa40b8423b8476086c0da8eb904d11ede4ce8e1112ed1ed64c28e1112dd05fe0bf8779188e19a439486b31c4e2fda09dc7b50f6e057a09cc13b02720b222eac5d50fa62b9c89e51198dc2446289ec7d3227944fe0d28640a27b17541ce87bea27738ec39e913988d611b45cd51378d1e2a1a89ac13f065d44ce72f8bf6a26312d439e512f84ca308a61fca69187e1cf2742c6cd1d091cc639887ba955305a455451218e460ea26cac0bf1b2933b673b8ced15e12d6e1418e0716b644843f481b106f602cc16740558e060152896c1af03c144ae4c482e712e944a64c882e712f9449e4018b7d0fde448405986d4a24b03f4196512384fa3b5a02ac1b100a933be0e18ceea243308c3f480b31439445e00a80111daa23d2673ccdd13ce445c4eb4cdd99ba) (q (ReplayFast.packedGroup 6 0x133457c80130cf61bfc54c8b431a4e44ec39e8149048e383a20fc8dd083d08360a985d502ce1b8c36d90c918960434362820d11ba23f420fc92d13d227ac4d989df13461e443c7834b0b1e2df48a689c1114a34b46218c22841b059c10689b102ce1b8c4f190c91342312c08686c50f223a1473b89fb11b624a447d85d513ca302c20f87051a3a34b468087b1131e172c86d89be883f236c49488fb0baa279450987ad0f5e263c69690db0b9226fa106c1670dc61b6c2ea80a32192156c625810d0d8a08344da8999136e26e4469891906f727dc37f873d0f1e39dc695420d8146175437190c918960434362820d11a224544d289a7135219ec37f87ad0f223a1439f865f0f5e087473f88b0841b1b1436d86e3189604342ad85d52192028c0b3820d00520dec20f8e11084e260a20fc6ff083e1eba213c2f90f11107e05185d50d8a1b6c371855b21920dec625810d041a107c49888df11fe04347428e771c2234b44bf90db1b86270a20fc38107061bfc33d87ad0e7a29a40338e851cee197c458801515d620521bdc9f1120224d44f690f90cf61cf43d68a690f5e302c1c18815046f308c71d8d90841b083411b89f1132a41946804237846e240c4f788b311c6265c33d8283058e0df41bd8ced18461c0439e84890cbd08de11b8b91132508de37f867b23221eb40328e7f1d0a39dc32f87af1426233c458420d91a224544d289a7135219ec37f87ad232239fc3c88e850cbe358c3d741538146059c37390512192312c37186db0d8a138c2e8857b024230bc27185d10af617545e48f35106e14fc29386090966109c0a98317205a404c87e91b3186208344ad89a10dfe27fa106c18112de255c11b897a82cf083422b86b302ce15ca20ec4e30ba228420b3c20d0d661b9c8288c4b02ce175c49581770d1a1914333841d083e1822106c20d114e1b0c0be892a914f1c9c7358bf6841b08348894573914e2fda0bfc17102071f8c5d240a38dca040c051828f033a0c4479241038dce414462586e51c1a040c63781710d1605fc3bd85770ade1c9c5ee8c4681471b9c8288c4b014613840b8868b0ae615f422b86b3182a34cc453855302ee2fdc3228167221115ce2eb85d30ae615be5fb83672225028e3739051189615fc84c8f010d662fdc45381710ade028c63748a7838e24aa051c6e720a238cc05148a5899a2be2316c1751eed0ee61dc8bf689d31dc43c784e90c5904b624183d707aa04b4117803c90f7094c78e454581364102029c8a90a8a27340b880530b722642029c545139a22a40b8831b114e275c029897d13be13842ac887b04fa184c17186791aad21ee49989668a8b0c6c45489df239a26448e7827d114a21ec2a289d71382184c69448a5948a22944eb4a458fae27a48e788a913be47344c8827d125a23f446e86131266259c171867903160a9c1a783510eee3a6452251cf8ab236744be51cd8ab215728e5c559063629ea8e4c39307ad471e0ae90eea3871534355425b84b607328d5c5db0f751e0e3c189549ec317ac7b0512186ce46aa300c6011eb935f60ad8d7ca0d32584267895c9db341a44dc4a459ac2200a1d5ca451db244841d54eed92b609fc4ab4ed99dda177c76c4ea99d5226e223dc3c308f5469e0ba87e507b92d2e0e48b4a8ddf1a7c377472185160e6416b91a70bbe1f043908ea102da05dc1ed9007155a1d542d6860ca34f0e64711507f84e241ae1cd83da81e31e4c2b2834301e20cf26ffc4830062469a1a0c95705c2340c1798dff0fca1f4c4b6818112b641fc49e829102ea395c1ac8e5506b630dc16b83410216470c148906aa387414425d85d31eef1554304434182fa0d0272bc29107a6395c11383389caf0a4413c824f067137fe49e817512ae37fc83f83db07ae41fc1168e4d1cae3ddc3de896c9eef41fc0c08f7712b541fe1cc838d12da06044ad4dff927a05d47eb91c51bfe152c408827507ba0f6c018839717ee130483a860e9bff24f40ba91c51eba3f5c4ae91c317ee13046ff80c112be41fc01d803704ea16ec1ee83db0baa00c41bc896d1ce211ba83fcf5d12d641444b091c720fe0f5a8e3c37907323b6c4b64f5d9eba16526ffc93d02ea47142c1895712d637fc1eb838d17fa256a6ffc93d02ea3f5c8e18bf7098247140188dff06f20e641d8896d1ce2403a6ffc133127a05d46ff83daa38724f48e28175072e02f48e183d707b604cc6ffc22d1bfd47162aa91c49bff37fc1bb51c582ea3c427aec36f1eb9470e0ba839722e216cc379879c9faf09c47eb51c18bbe14da8dfc1750aaa18427ffc5af1ffd46f61b687dd0f4d30b679d8d13185a2fda6d4c69f1b5146ee2c18564a363025c17e82b48bbf177c8d851b981420ad28dbc3d707ba094c13c51b18bc22fda8d7c4ab02b62fda669c1eb13c929862a48a5c8cc705dc33186408e973c0471347198c2606d236ec6db19661b7436286fd0e321c5c389874b0e9e2fdc0a791af072e46c44ed89e3236e26044f189db029e0f743cd896b14c20c644f64a6186f2276c4f1899513021e6c4b5831712a62cfc2b680a90cee240449a810d1f1a29841f889b709be14d466951b78c262654557896b0cf22efa8dac28d067d46c638a87130e321c5c5fb91af072e053c3a7874b0d8a0de403489e5132e0f7417091b113520a0c8d98aaf146e25b28d9c9a91c22) (ReplayFast.packedGroup 6 0x84451690ca845b1dfc3548d15020627c414b8d9b1ff104ce69c831b02ea0f6c1eb8fe7045a00f4099812f0c2210dc38644a98d7a1b042548458874316940b8439f86720e841cf8bf6998f016c02b85ee941b1f8c66340af815e02ac5064d9d8cce19a420c909e93e72bbc0638fc09237246c31846398a92367201ac5d51eca27cc8758bf31cee1b1c31c858323421e44708907d06860d347ab828b1f6e27943828c0b05f23f8423480350c693f8617c85d513ca23ec4948d1d1a5a04dc3d885cb137e138c84c8fb51c462fda7dbc28b15fe06148024f65a1f2278a31cc283192a0af42ea855b17e639dc36391a10f2238441a68639125223ec4f2908b1a6e1c1474d8d1d141620547f680b31b6d18e6141889715fe1c04309890312723fb451288031fc220f47b2405593e643ac83e90910c72349c50988e313e227945f98e770d8e184c02a8fed0e7e1e445df8fb68d170d24521463f8d1618fa8efc7130d7947761fa863099a7186c3be8cf50cee334a528c34f1cde29428edc5b913ce152c4e082d5182518de3bc8502837f3ed45fb8cd5037e18da609c0c11d16354c60985d917ed0ea61cc830302ea3e2c1eb822d04f239341d451d986da475e11b82b2965f0c3c59741e583ca02522f3c1a90bcd47565228732945f1f545174a538b1a200a381c70314a511e601e88110c0e11e4281503f9316161c4c3425f84be40fa8e9d103127e0ba44b751d19292023c4d64ff192fa14ec3d48f57121a23b44668a9f00da25da6a2cfb51a89157629e855c8f7f3fc43df4d9589aa170c057851a8ffb161c3fe4bff80ba2ffc6ca8bf6a28300748a051cf8bb22ffa745c5dd1d1547363c684f08493197412486588bd70bf4613405d8bd601728e0c7e504ee3d7a8d9c8111e313d7e2648f5e9937163464d51b188de204255bc811156d430e26090c2a3230b54884475582da1f943aa84c7230945a61bc8b151db9430e3e890c2a27717942f18bf6a26309d4408424d8b960932621cfb51885444e3f28c9107ae0f540b9827500791f062ef87c096df1f4c5b751098a6610642934dcd9fca42942ef4c0589aa30146e680031c513abe5be8033031a18d25a0cb410e123aba86dcef505ad43267678162a1571a3c014509585ce09f474d504184fa0b9c63f502f8606469a810c54b0a193f7e309877715fe0a643c84fcd82ea1f9457a4dd78c46375a7b5c4b50e8d362e3ea8ba497c71a5c5f14b178fc6362a57bc549162d0c261498308868b040c1a24abf8b922bda54fc41721290d166cd834494bb061455847878d3a29721a2c345153e455c3c34a9f934232844d384470f0f05c44ce8345157e26144d0830513521e1c2a0899b22a23b944d14787953e1e1c7b54abf934205c44ce8345133e266455f88911942389668a89a6957f0af44d084cf0c263f321a2cd15134e154c3e68b13157e0d147124fcd98621dda32ac7730caa0b2a7c5c17506060f6a7bbcfed1a153dae65089a69e4b133c2b285631f1603ec025844a9e3b177405f914e9e2f16448634b5d8b1e2d745cd4a2787f23c2c5134f018d1e0cd46e247fd8ffa3ad2735c28101120aaa719c7710eea35a2707c7c71265358e4c686811321355e29a8f6a9a671f4c8df4d13881216f45f84c498ee6312264ec77d016d2d4e1498b5298df19d464e4183851e060a623c28b2361169e27085a680ab19d402a4ad189c22b42621c28b22d130be4a289491d6e254a60ac9610b0e257254ec4130a8614ba522cc4b2359282625e84130875118e267858508c613c24fdc7d31267344c8e048a9803a2822453c0b5174521ee18c8a9c8e9740bc4db472b92ee06044ce412b82560484865465180a6253a2b9c0831d6915662c38b76830706740c144898ab2255220fcfe9136108de1ee887b07ad083606f8908835b27c487c87ae82cf3c5c1dc40a39d1e028a0a9d0510e95028e051816700521b8c36d90c90dce312c37286c5035a054c4f489e713464084170820d12ce3e1c4c882ed1fbe253a106c2eb05ea26447e6894e82a7054c05185d502ce1b8c864820d13da23fc4f789a5136a27844e186ff1816229a106c1ad02a6028c2ea816700521b8c8648c4b021a1b9c372820d134226c44f189e5137e236c49488fb114a15ca106c6c5046e08341bdd11711e508de17085d5135227c470889831faa1cac4b6420d8cf61b1437f820d126a269c4db89c51b862d0c2e5873d181608da106c6ff0cf604343628791041a234448a89991d0a2d0c39e873f21561eba106c6c50f1e1bfc33d8e77041a119439e420d8dfe19ec08686c506f62c9c693820c86f71bfc33d810d0d8a235448e820d944a1cf460587ad0e721eba0d6c153014617540b386e30db643242ad8c4b021a1b141068013083e0dec0d689c511aa271c48e89c3137e266c33d86ff0f5a29a47428e771a5a1eba1bdc9b5133226dc4dc88d312320dec4d841ad8d8a1b6c3718c4b021a175486480a302ce054c1068013083e156c372848913da27bc4d289e10ca21bfc4bf81ad114f1eb449888df0baa27bc2e585c9184633b20d6c1ad036225a44c981a3200d12262668aeb091226a44f888b313ca3a1473b8ced0cf6289459e888d115229a42e78147114e1472454ce35081a229e32b913089132bac266801315f212244d089e3125215ce6058e851cee34746968c428913))) (q (ReplayFast.packedGroup 6 0xa5c09985ed0e6a384436286c70aae276457490128aaf038c099869d11be17b439a89b519da2124413828913de155c1a48e1104fe0c2c35282ad011205fc345832a8d3b155c2f687351c221b1c73a83490f261a6434e89b906161aae352811304863ac442646a58016384436383490f2611b473a80e3100e3fa234ec6990016384436383490f2611b473a80e304fe0a246768807104e212441f824302fe0aa4178819082ff0a24708808901fa05040bf4699869217b43c98e1108da39d4071827f052e2f4415682e105e20bcc004811d06821fd44038803105a207442881e509d602243bb817f06f21a2c48190250526314476989e48d170e041c18c11224905fe86b8b0102fe30422abc349026617b439a87931c2211b473a80e304fe156c75b858d22f626e446988f30fea201c401881d10a20c2c2768bd1055a0bcc0f244ed86921e4c2c68e1108da038c13f8d6109d915066f090d68a7b273475b89b284870d2413f832b1856090c6f044ed84821dda244c5db0fa61cb424443658fa61c941b244898fa63cec899445fa0fe177a1e7c3d51fce446a0fdc6bf03f62f5c19441338f9604ca120c2231f5a3662099c3cf048204cc1a487cb13a63adc4dc4241848204cc1a485d5045a13b429e8ae71372122422f89dc891317541169181132e290c244453d8baa0f3a276c5d502e20f3e120813313ba0f3c22fd08113d50f3e8e1822c848309042ea8133141a08b2184d10f238d090609982410f96274c2a4853d0aae26e42c38f20848304cc12087cb0459090618c83ce82671f8c09982410a922b6a120c13315ee1f7c2a4834904fe0a5c2dc86ab1a420c2452c82a9030a020c6da845f115a15044e484ed11f23364627837f0482435a2a0c5490f0d13b66a78ab113a909062dc85490d561f7c6908309055201cc54287ef109a378412082c688bf0d2413f83090552296454280e312b224f4475896512c2313c1bf80851a9e435c10a87c30fd2162c41c87970da20642184c29723a62564172893c82ff012407e413382fe040c1a4827f02660c244d689c913961f8c22f89490d1639244c58c7712c1117e3f1889b1a72262c34e8d6713990c260998297064237ec4d784ed0d3a117c4c38d39128a0b9418444ed8f5228348264133869204cc4d88eb7139504ce1a4827f112e184c3bb8aed026626b44e684ed20d2150435544ed831619e427682ac8267133c4d98bfd0fc2133c57683490f1609fc14b83210abe150419586ab06f242a460a813317a20bbc4a2430994ba2962071c3091232038c49886a50d3229640c287811212062c55889248d4b038c4988309123216e4488892d0612246407189311c221b143638925126e29640c286410d4a06043e58938926f0b8c1728909126e241234cc7e10b72244469082e51209038e1a4827f0d32020c15482e71222009401080410086008c01f80e320760ab40c282e115c224243be88e5118a38443c986c70c4224b43bb82771c7e24842af8d61109a37b271fd005037607ca34cc025004201040218023007e038c81d8ae112120c2448c869905c20bcc48281750a9631f2566c6c70e8d1a665668921004a00840208043004600fc071903b0612246413f8a591c7e1ddc26a8699123938fe3108e1097c71a547964acd861224641a484e10f26160c7be484f81060ab40c28fa48d3338fc37c40e39c220c2448c86c50d320c2448c840301c51a661788ae912110c7617882e705e62424488890504ee0e647c5430997fa139c2c389211166213c49881710612023c48285570d3224943c3831d03011a662ab8699121222b41718be312210c2627381710086010401f80250042008c1a4827f05520ab41708309120a155c566903b0316242434cc6991a710c26273817105de1a2c48483091221213e2c38921069209fc5b68905109e1334275891d0552296c1738910909f213c484827f0692161c70886c50efa24843bb91e301120ab40c28621124a42ac6b88648a3c73844020803f0042478c415884d01fa304461551e384fe1ddc48488e5118a008c1a4883d1b322f4417389110fde185430b91e18526249478089289b3318840c8484f8b0e22cc708877d008200fc010834904fe0bc405b82a921ae2c0404480fd105a213c60847958806151c28685830f2a191a1f1c3e31b3143ee2c687929f771f742db4d3f84e21f940ba91a707b600c47dd4d0f807600dc2dd448f87ca158c71a845d1a1e123c1fd8d3f08211186512846108d63a5427b50f985c20f7260cc5d513d6167c4f885d5033630644ee4c7386321534639509f9dde2fda0cdd0510146066c7d25097845a25b417889ee947b041c51e4fe185e228cc342818b12461e3c7198fe10c3d401634a80289f7f1de46124d5f9abe13bc31a4fb38d3635460e182931f7d12ae50284ab1aa12cbe2a78b2e9e9f0a2c8024d5f830a24e4481808305760c34187896d1f66255262bc221031e2df46af8c5701563d3c28e4bb5871e425c22a8bb4a1230f842254ff98d1a00a27f4c83f03213f863ba8d2f09e1377e3fa8803105a1fbc1f08e9485b3072c6ef82d89f6f045c08d80dc998b43ec4d44bbb846204bc01e4651912e1b1c7f4878e8ab319444d989cd0ab22702589c4c3080211123bfccc513551c36041850c8b4b2eec4cb443782da4612116c7e30aa608b458989828637) (q (ReplayFast.packedGroup 6 0x5fc4f78dff067208a43d2835716ca260c0f28dc685ef0e4485142d18d66115c7598bc685470a5482e8f2b176a0e4422b8bf684830c34588422d84e600f210ac03d10222c1a0fcc5a5130507964dc89c70f220a6476b417f940208b2099c4e10af20a3c22a8df881c72fcc4f54077826617b402389ef02fe0d2413f9097055201dc4b68d6b15c2002c12180e31c22336c3c9417f8bda090c02389eb04ee04cc4f782970fca05fc17082f3204a25543458fb50d5a08620bfc5ed0486011c4f5813313de01dc0c2834904fe0aa4041827723821ab463486c503f21e5c4aa8583011e26e43ca854713ba143483c83f10e3e3e344f2407f8a8e3c42023c24301fa011c03b800b01c60d247088793044611b40bf8e3d1c220d243c9846d00ee088c00580e3100604cc47f827f048213b403f877682ff04cc12189e706921e2c13f8297064204340898c6b06560b843f2817506f21e1207ec047069209fc14b879302fe08540898c6b065a0cac1a0837904ee0bdc0f2407f80ee384411183490f2611b4071800b100e21443fa882d04fe37b403f80fd009205042a0421580ee002c70883490f2611b411180e30fea20b45be817f008e09fc14b87e502ea0cb412084eb0eee0d0457a8379160201fc2af8de901fa011468b417f9c220d243c9846d008e01dc005824301c609fc14b88fd06160f3c4e6817f09ce0a24275824105461ddc8448a5b1fed05fe12189cd11fa0c842f6829721fa38441a4879308da01dc11186c50016038c13f89b31bd2152c08e81132112476c0bf89d7109e36d20bfc223001618846f6877710a2136426b87f2808f090c099834904fe011c4f388fd129e0c2c1e78b6d1c220d243c9846d00ee088c00580e304fe0bcc6498de8808f01dc121813301c60d2413f80470a7205fc4a881850316276472482ef0c32324c10a8a170f2e162c4e786db1f4908560c589d9030e23fc00581851d5608546f48bf90f2d08566a78d7b13c105fe099853912a20b443c58297064225a40bf899305ca08520bfc7e5060205fa10ac539026625441a4827f0552023c30c8c9311fe01dc00580e31326313c1bf90d7042a1a643cb86a5100637a441e87ef0abe064430a87768d4b0d2413f81330a722544154808f136a1a643cb85830106162c4e784e11ef91a664b485578d8a470229cc2d106921e2c1908793065a14e463584ea8a731f9414b82e1212605fc1a044eb84fe038c03b800b06921e4c708846d04821ddc111880710a20aa42758de90abe37b2196c0771c22088c1a4879308da002c12180e30a71011e03b800b0486038c1a4832d1c221e4c2368223008e14e657082f118d62fe2023c133008e23a449e83cf200a25221e7c0771c22088c1a4879308da002c07184ed14a5011e03b8e1104460d243c9846d0016038c13f82f316da324c29c8de91006011c276432d82660cb43568968865b04cc03b818b0d3e2762168c7e509820b441e7813300b201dc005824301c60d2470887930d8a11b4111832d139e16345fc8fd103161dac13b8968879f121c03b800b048604cc07183491c221e4c2368223065a0f3c273853911d225242c68bf91006062c276453980ee384411183490f2611b4339800b0266038c13f82f3192637a46fe8383016e34b41c0824120c623ac34a8d1c879f01dc708822306921e4c236800b01c61e2c13f8c2f05e62db464988f3135a34b46fe432d8d8a2b7401442d189821f9470886c50e2e1d92156c55501d108660ba80d3234d05fe13b8fb5079e4702069c4c118be1db46318ee880ef09fc1a482ad0012090c0718e110f2611b408e80770c362fe413f8349055a1e4c08e8e1117a217b409982191c160cb40a0807301a6161c82980fd1056217416889ef06fe05fa168c27f0692382c069905309ce0de410980770aae2f44170878b052e0bc41a086a103ca1a6461782d10a7231e434ec15317ed1a661bc868a83cb0a5c17886990681034e1a48e1100ee1b142ab8bd1052e034c17881e506811a667e690928d1709dc17bc7e51f1507963508c3481a704cc06989b482ff02dc17b40d38aae38443628c0300ef09fc1a482ad0f2604742c18e1108da020c0048bd10bda04cc071817f09d601dc0f2809505e6034c4ec89b5124637a42ad86f9233107961a487931c2211b42f680e304fe205c40e88270fea248c10c8e0b13ba0cb41c1855f01f905fe13f8349055a1e4c08e8e1108da00245e8813301c61ddc0bf82f3010a23fc4ec8d930eb505fe13f87771c220d241568793023a11b42ab800917a2090c2f6813301c60a5c0bf89d911f227745fc82f11da20864705834123020cb44ea80730c2e1fc43f9882d103a21443458eb7012905fe1a48793023a3844236800901c609fc49187f5100e20b440e885103ca37b42c3817e8aaf090c1a48bd10266279c179894f04fe0ab42f68321052e43f404182e102ea155463e42438266038c1a4827f1c221e4c73a86c508da1b1c2ab84e70d3216341218bd1055a00243fa8807103a21440f282f305de2764574896884871a641a485ed0e6a39d43c98e1108da038c2c6800b100e2144121855f107e06142ab86c704fe1ddc6cc81cf0616425c4ee82a901061e5234cc55709ce0d243c98e1108da39d4071869d0d32002c35282f118d637a2352c69d0d32384436383490f2639d4355469d8642) (ReplayFast.packedGroup 6 0x6a448e85bd03ba2e8c0c28545123110b61d1890d127200fc02080230086008401280a31a3a07e4498867f00ca01840f081a9035e2ec448843a389da24b449c803f0082008c0218021004a028c68e81f9126219fc032806105e201dc21681e1122a24440d483a305220b7c3e88d7d20e513b649c873503f224c40e787d309da0bac17a891107522412276c1f9126200fc02080230086008401280a31a3a19fc032806113f613b229cce1d125907e60fc850b9a2a24d20fcc1f91aaa2432276c1e1035e24420fcc55303f224b427689250d4600fc02080230086008401280a31a3a19f42858185125a01940338a170e8d142e0fc892d09da2494351803f0082008c0218021004a028c68e867d1fb63682276c03f0082008c0218021004a028c4898d1c83f322440fc890c885b00fc02080230086008401280a31a3a019403082e3225907e601f80410046010c0108025014634743548f3318662a3c4829103123a24440588ab883cb018403182f501b9054e06e89048147054c05181f9159224c40328061085a19a40d481c903ca0782216c06500ce1bf4389874512590d9e26f8bc8865b01940338acc83f3028c0a981f9159224c20fcc0a30d0e1a1449689250db606746bb41d98162036a051cd15126a01940218041007e009401080670046076449680a320761b1c341874681470cb40ec892d03f2054c03280670146190437e83498d8a1d0a051c1f902a619040518c8d0d850cb60a9832d02fa19a2196c1f902a63332119ccbb1dd507660fc890d0086010401f80250042008c6bd903b046606a40c5806500c2076417882ef12623ccc482423382a62a320fcc1cf0086010401f80250042008c0bc81f92076069c0bb8233065a477c496432d9a2a24d40a9806500ce1b1c34186690dfa1d0212cc6db23bd07e60bc890d02a609640fc8e31125907e6486817904b206140a9806500ce07e4498863f1afe1b1433486fd0e8509660c2863d23be24b40fc8d9b126107e617886871b410796175891082a707e40a981e505c20bd417582f1120a2444486836d0fb20a2c1598c3702f207247d886611efd054e49a8023004a00fc020804300421a3481d81530d8e1a4c49641f98d2e24c20f2c023004a00fc020804300421a3481d8673039e2ef46d0818503ca1a4c496828f05720194033836d159a24d20f2c6730d1a073c5de828f010619cc6d080610d1a073c5de8023004a00fc0208043004240ec03180dd120a026c48c81530c561bdc27a41538ce6019403386930e8e24b20a1c7af0f5a05240a1815314162484783891c82a723dc78388f4828717242e289ba826739fc13441218f2229541a6834b031d00d60f289a9006a07e202accd30d0227aa01ac03502420d240f28195051e01541b3903280ab0654147830d0bae0cb4099836902a6037c8d24035824207944d4878b02fe27bc4b684ed13d601dc4c181430052096435d86bd08aa361c0bc8e2f1faa401c4ee803500a909660a184ed03ca04841a489a900ee260c84283670e660a3c67881e5135213b44f580771306050c0908349210a0d9c39982591d4227940c2817f13de060c4ee86131b8d0d9e14784570ba615f48579001220a40a20a1c12103ca26a44b684ed13d601dc4c1828f15ba0d9c3948bf7026e050c3bd86fd02fe27bc34380771306238c48189390996138427189b9138e33b421686c713ba198c0c1442d8e7e30fc897414389da048456e83670e522fdc2eb81e5135227ac03b898306921ae40bc8579201a10b455e8fa5132e2774363814286cf04841a4850b0d7a2b741b3817d117e19c4212908e8a1707944d484ed13d601dc4c181210d76115435e828f1c5e27740bc86c7200e265c0a1877a89db04841a487570fca175c275c16d22f10d262cd834888db0a2c79743cf851e37e21a4c19b13ba038c2c1812103ca26a4471893913721e3c3c98cc50da21b4c1a1834d16fa066c4ee858311c6240c82887e504ea0ccc5c789970506345c30f433382da181417bcfd1201d0b4618791a681c7066c4ee858301c504863628a3503ca26a40fc82d119661b140f289a90ab6048427083330fca05cc8bc85d71a8504861688cb306d61b8436281e51352156c17b812108ae1a74199c271047226e41b5810d11c624e43c787910b1e0d2c40387f50fca05cc428882d171e0f6487c81fd132e0de41419135059104861688cb306d60bdc2bf8e270af204842de87e521321e945fb82710cde2e3c1878b0a85ef028c4ee817f13de334c65986c50a1602741f88635030a3f4a168c0a313ba1b140f289a913d60b4417b89971792050e141817f13de1a042ad88e3120624e426584e109c626e44e38bf30eee16442c786150f2233b41a18b3d0fd2357c0598ba3143a02040a185ce85ef0b443c581e505160be419982f7069208cc1b482b28693028c37d815300720422199c2f90516028c4ee89eb0d8a07943c58ad1186e1e441a182b3030a08cc0bb8aff0df60b5c4f28455179642847da42f785f2028c84c857f0af629247da845506d208bc41d911a85a30794151c9a903f301dc4c141e5852a0a8c36281e5041e0e3c647833883cb0a8c05189dd02fe27bc10882d1149a1bf417b8bf71fa2441c25789eb13ca184c0f2838d132e35644b68c19213215f4265833303f20cb60ca893a83cb0a8c05189dd0d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec494869b0e520ee21d5c0a3121207ec8c7892885ef028c48481fb22fe24a20fdc06500ce07ec48a82f7125a19ec3a286fd0dfe24e41c987d30f790bde051890906e224140fd891502a6018403182f7121a378c051890906e2028c48487e518d21bf448280fd02a6018403181d901ba2474047853b1f06246449c82d50f5a16f479a437184ee0eaa17bc0a3121209dc35681fb122a010c020803f004a00840118c85061a40ec0f98677030a155c52a41fb814624240fd893505ee24b435687e50146242413b80fd1222010c020803f004a00840118077121a0c3454d81f32076061433b8a550d8a3cb437e8715142624e217bc0a312120194033867b00ee24343a386c50d8e24943538a8683f70bdc24f8343154a0dc40fd42f78fb61f2449682f7127107ee0518909148e07ec49686ad04ee2cd426241fb81fa2444141806500ce19ec3a38d270d8a1bf437f81fb1271127e051890900ca019c24f89390f921e7c36284ed043224b2276c7c90d5a09dc5868a65073a0f6224fc0fd12220bdc49680a31212284c216c6fd18d10ebe00e831702ea460c3b4815b02b22adc1398aa887570c5c75242f780ca019c37f867b0e89086633d874683b303f4488815300c2018c0ec41f986660f6207ec0fd03f224340a980a3121201840318219120a037404787611231086607e80a3121207760ba83010aaa1a9c8c1801d18fa068405e8b13007a04bc098914717ee12f467f862c81fb07e448680fd0522245403b850a81fb0eac49c81f9121a054c051890900c2018c07e838d1f6a245403b89350fba07744948cf3014e036c48280c102ea247476e89210b3e174c30684a3093e2e5a0eec1f9121a0e3448a8077126a1f741bc80a312120c0454c892d04ee07743798b35154a32920eec0a32382242207ec023004a00fc0208043004240ec0518909060207e448681dd126a086407e87e5125907760fc890d02a60bdc0ee892c85ef028c484806100c61a2c48280dd011e2b4c48c40fd8046009401f80410086008481d80a31212086407e892d122a09dc1ea83db068639540b68791098e1b1417b43ab814624240fc890d0fa6231c2ef90731802245403b8934865b070c7d5869b1de907960ca8c3883bb07740f242198d020cb20f2c1e51a4d083606f890482a7054c48882e705da243448280a30419054e0a9890505e624340fcc1f9043224b40ee8d27125908660fc80a312121f9457e8939065608621ccc71d23190cae3f287af06f2297c0b68fd0863b1a8459b4219814631a448441f98146242437e81f918d224b20fcc0a312120a2c37e81f903ca24e20fcc7d30732231c3e04153814624240ba8153125a077469386fd03ca24e43e9839917aa1f020f2c6fd0146242437f8e471251077605189090d0219ec8f0419385263c020a9c2e102a624343be80a31212010c020803f004a008401182770fca3f348d3831d06f20e347da83431272245410c827f0d421a54802903b1a3a24843098d19065615843d84153814624245a9891d0efa010c020803f004a008401181932076450433986ad0d3624b468e8029065a248449a915102a5064e3538f8682a7383c49c40d59eba3c42051c1f91262035417a89051a2a24d42aa8175014624b478885830fca0b840a9837917560f5a051c1dd007e01040118043004200940518e1d1a39054e0ee803f0082008c0218021004a028c68e81f9126219fc1d581f91262035417a890509da077206ac03f0082008c0218021004a028c68e81930dfa019403081f9126219fc2168153126a07840d7891101aa0be44868077122a0e345e340d583ca241401f80410046010c010802501463474032806103f224c433f842d02a624d40f081af122206a46d0818500c6145c48a8077121a0a2c16b82db014e035404183ae8a2f0a447d041e583ba10b40f284ed8f620a962de90e283cb00fc02080230086008401280a31a3a019403081f9126219fc0ee81e10326195c0d7891103520de43d58fc9123a0c0c5f682dc8327077421687ad0b7a064c8718904832700fc02080230086008401280a31a3a07e4498867f03ba10b40a9893509da381c3d680611b421cd44728063118a079406d80710a2e1fa432c88391156184c36b8193054a1e42276c1dd007e01040118043004200940518d1d03f224c433f87af06f2019403081e1035e24440d4891d09da24647e48905007e01040118043004200940518d1d00ca01840fc89310cfe07840d789110352018c0f280db011e029c486828b05bd13b601f80410046010c010802501463474032806103f224c433f81dd03c206bc488891d0f5a16f40318d5305aa241406d80a70a6614aa216c1dd007e010401180430042009405185391a390eae70c892c82a70eac486836d007e01040118043004200940518d1d00ca01840fc89310cfe07840d78911051636840c2806305660ae417e808302a50eae01f80410046010c0108025014634740fc89310cfe073c14b8da1177a06146d441dd83ba24d4276892d12721f1401f80410046010c0108025014634740fc89310cfe073c0308373075629b448689111a0640ec0d78d6e87470be439085370bbe05d47eb41dd89da24b449c803f0082008c0218021004a028c68e81f9126219fc03280610746243421682eb05ea24444828b330fa22ec40608537014e) (q (ReplayFast.packedGroup 6 0x23fc3428d8883f701140a988ff05aa132c53c404591e6028c47d804511d632b488b404582a623fc022868711fa23cc05188fb1b96445a0eccc370e3e3de2023c28f0dde293c85e404591e6445c0a988ff014623ec02282eb05ea0bc447788e9169623b2022c1cf11e6004c00781df030a07ec477804511da362410d88e91d9623c40ec8903014623ec02381810936240210dc00f00223702022c02103f623bc007801303be06140f0821b11e6028c47d80450022230c17c8b4b11d2036406d808d01060aec648845b0fea3a320fdc00f0026077c0ec890300223d6447382cb11da09ec0c288f106ae003c00882b9108e07ea0ecc1d911ea028c47d88f3069223b416185d511ee133c16788f90d1a06746078644859f23cc0a988ff059e23ac1ba88ef05d6076447a834911da0b0c2ea88f7099e004c00780110d0a077c0c284f109e60b2c3158083050623c41b1878f12010dd60ec88f501461cbc47d4349859e23ac0ec88f502a623fc05188fb05e21cbc72f42cf83b223d40518ebd11f50b0e2ea88f7014623ec2c185871202176c3e38b470f3a1cc458f837517ee11f40a7860c83b3143c1bd41c18fa60e8c1d44153814623ec34b8acf06f6028c58b88fa8147054c0ec80a311ea070416188f90cf23dc447542c3814623d40a981d9158d070605188f502a607648318613158e23e20a9c8ff03b2054c48181c1014623d438a91aa8383054c48188fd0cf6028c47a81d90026004400a865d0cbe1dcc37e8c2d0f7a23bc1bc82ce82a707040a988fc843323ac06f88e883830704477834911d20bb416188eb0cfe0862161c3a111f21b6c45082c286930704477834905ce0bac47680df11d50d261e4834911d50f2600a8013187623e40e088ef0022239c59488ec8383028c47a81c1018211843bc849f11d60d241e482e105b62a7425384af17b9127e1838b5288c3070405188f50a8628142098293079223ac7da8f888793070405188f506920b846a243b989921a7c5aa43ab8bba05aa1d0c015002630ea0e0c8e9038223ac17a83498cfe0764009800f002a07840a98b2b0cbe098c47e88f90dfa21ca0e0c8e903820b0e47682f30026003c0088015187623e40a980d911fa023c36d8c0311e50706009801502a623f459481c08433004c0088f8520c5083629a8df483f7020c06c88e883b307643e9890283b307643f288fc83b307640a988fe83b307ec3e5890303b223e444b821883b308340ec88eb002600543f088fd0dfe2e3210cc7d7120108363e6890283f71f8447e41d9814621ec47a40fd85421e4a051c0a30022005407e8ed511e503f607e88ff0026005474781c1987623e20a9c013002a19ec7fe40fd8baa240c07e864b02e213842a4859b02a623f40ec8901112e07020ecc1710a921f541d041c19ba223e20a9ca6102e103f600a80130ce6054c07e86a311fd054e59588f881fb192c3be8029014723dc26a8a7880cf1a3420b8d7f0cd900ae01085c50b8e2e9c75b82250b0e133c505886700ce00ac08d811109ee42442b44067804220a4267846080cb0c943d8406380422e8c05988a50f6236ac1618da480c327144db89f1007e38d2021c999134e3adc4ce4041937a252c5c2898c807f45dc4e24025879206f40fb40238b1e342a003c021000e398c00d4021804224c40518a01121100860118025007e0104021802100c240ec0318681125a19dc032892880c7018c49681530046009401f804100860084030903b03f606a407e891100ce34747f186fd038224545c88d0112720de47a541c18046009401f804100860084030903b02a607ec0d480671a3a3f8c37e80fd02fa018c4968911014624240e08379058e33ac13e835b121a46d40918e148383008c012803f0082010c0108061207607ec0d480671a3a35947f1406780c624b4032c1fb035203f4488815300ca24545c88d0112720de43e88ad480cb028c484869504ee319438981fb038243fc01e87e502e61db48c2834880c7008c012803f0082010c01080612076019403387470d8e142a030c1fb0086010401f80250042008c1d5892d03b2018468e867b1a4e1bf40be86bc80c3028c48481d9226e24340a9806100c6399448c83b901fa2444051890903b244dc486827d03f606a40a982cb014e460a0ecc3ab125a07ec0d480fd1222054c051890900ca019c362820d121a09f410c89290e860b2c37e80a71c3624740ec91831209086636283ab125a01940338218841b1b140518909041a0eac496815301462424032806100c6019c3a3867b12520374041914887570eac3ae893887570eac48c80a312121a843f28277166e127c49a81fb035203f44888153098a1b1437881730f220d0c3a983d9121a0de47f944ed8f222dd43d744c58fca028c484827703f603f44888f2d18be1dbc37e8ea10eaa284c48a449f8dda2a947ff43ab8146242435081fb035203f4488815300c2018c13b87e5166e0eac5c88915190a395448687490773406c48243ab8146242435087e504ee2cdc4598a6d126a3ad475b8083068641143a4890d011e24121a4c4c117ed0bde2d6864283f70bdc49683ab0dfa131449283b9014624240fd89290d3601940338725127229c4336891d08120d2424f44c58d02349a24fc0a3121229b47329137126a24644868e350b82011c490907712290ee61d580a31212) (ReplayFast.packedGroup 6 0x32441ab87911e863fe465b41e186f20b3c1e9899b12b626644d1826317461a1c16281e086c7257434389b2859f0e3c641824f07a5086e2aa8175099234fc788406580422c9c5ae8348802b0084007801301be0c3c4ac8d15132a005410d879306860cb403285d5132e0d8c2de85d10f5a1ec46d58989214e0b3c69d824d15650d8e01080650baa265c68a8995061e0054009821b0f260d0c19689870f1e037c4ac88cf052e0a3c871899107921b344c482cf069338e47cb42cf8042003c3c9834d130e1e3c1128343119e26248538b99114a2d7412680831a5a289415d87af141606146cf406593160d240108d15132a086c3c98343065a261c26788cf052e16f416785630aca265c0328f148693003c010898b0aaa34544ca830f04361e4c1a1832d130e1e3c0ba88cf01be0a5c1a48d0f06c63f947b18991132e1b340368f9702363ad21b1c4c90c0646da1a4c00f0042086c2aa81751a2a265418788cf1e22182c31689910fa6130c5f98997131a01b47948984865b0a3c7fd421b8aaa05d468a8995061e160c10d898b0b0e261c04d80cd17d21434217862c843715540ba85831e2234544ca801501be25642ea90d1132e261c2c8858f0436174414783c88437003c010855502ea3c444c888cf019e26241b185c90b9616f431684b31a62282c08ace7b1449005606f89590ce61a1400a404786da037c187817504350056343898d008e2642009c28f02ea15541ba80131ff6329c6484013801e00841ba801305d60d243f289910d0e0a3c2aa8015132a0cb44cb830f02ea233c06f898706e60dec4c583ab19220f244c485c90b96045431684b3097a34c44028c2310d633b48678389147a1ebc5fb86fd071e2f1a08ac58320a22fcc08a898c879305d42aa83ab1922005454f80a320f90eae261859d0c110dee00982eb130e0d243f28991051e155400a89950b0e0dec5f9898c87470acc1d0c1771f610dee00982eb051e155400a89951756028a1b9c01305d6261c1a487e513220a3c2aa8015132a0cb44cb80cf06c60dec1b9898a86f7004c17583490fca26442aa832d132e2a7c5a1898e86e70dcc4c8437580260bac1a487e513220a3c2aa8015132a0cb44cb80cf0b7a03344c383630ba2262c1b9cbfb131a028c64887ad08021bfc033898e86c7008400789871312429c5a188a51b560934357434980260bac1478555002a26541968997061e05d41a485bd019a0d8c4c88f111d462bec1eb40cd82ea067c597815b01990d8e007802100261cd41a482eb065a265c187828f0aaa00544ca8175119e037c1b18c9106ae130c86786110b3a01b44c54363843208dc8db83d704ae057478984a10ba6343c3084349851e15540ba80df061e183c87084c31922475a196c01305d60a3c2aa8015132a05d406f830f0baa1f4c16182cf1ec6182c2618c911ff60692167c7d3061e05d42ef839b07ae0d0c64884c30bea34ca161c7d302ea117c870421b86e6086a009c28f0025086e3cf821987ba08bc8db41fb8aaa05d43f28f111fca34fc1eb80d50bbe40e40ae85ee834b343c8db41899e3a28447d7912082c305d4187860b075646fc2ec84c317ee324463841538fa6176c3054115834a0aca06ac4c91fca34fc022c5d90bba2fda00ac17501be0c3c3ee80d523b1004e06f8013061e011400a896b15460acc3ec8083033200f408a8a311f39045606f815308fa120c3ee91be802b0454009801501be258c4ae8959019e05840c48bf312ce372c35b8d3d223e256a0c4c00f0042033c4b181610baa25b43c5895d12b2232c3be85830b22163c0ba8555083a3c444af8d3d12ce445466e8791114a093448b87f71416223c5488a24802b037c4b180cf12ca3e6430981610baa25b444b8b4112ce0054007802112c617544b6889712ce232c3c9878f044a1b143ab86b7026e256c1a68a2682c30084007895d1196258460a8bf30ff9054e834896112ba3ad4279896b0b0646f208ac04501470c3c0ce82b2808b004c0228c9101be0db44b583430efa10043c887930d8a160c60a913d1ff205d426185550c1210ec2e88ce4808b037c1b6896b0686258c3c88793222a00562c191c480270c3c2a7809b00233fec15b8c9107fe143424184752209003e0a988ff001e004c00888ef05d60bb410c40118026003c170815311fe028c47d828b002223a417a832d11d50046009828b008a004400a819f0a8a17ac47a82310b4e23dc26a851c8027003c170815311fe028c47d88ed05e20b9c4758fb311dd003e02280a311f6004400a8547001e0b3c3dc84cb0a39003e0b088eb008a054c47f8013001e23e410d868511da077c0f0818504c607ec0c481150ef223a404d830f056d07ee47c82c31202028c47d86c711fa1a4c3898c6683130584475821b11da0b0c4808045022a23a451a8da6822b058447588f9001e004c0a988ff0d0a077c0c48185008a086c4768547014623ec067801f022a23d420b8a81173e337c2ee90070189045601082c312020114273800f0022230c53c80db01b21dc426a81150f1e3fb46f44161808a151c0078011002a0d2447680df061a23a40fd850706c623d428f80db01b216f40b08083194e45121b1c367008905460a8860e86930b0c48080a311f601dc4788ef31cbd0b3e0a988ff008a0b5447a80a311f61a346ab42c39f76011210dc8f902a6))) (q (ReplayFast.packedGroup 6 0x85e00787e6840b003c0108a9683f7008450741a592ca258c44b8966833f12bc2f7416786ae46720b0cf2b08ea12a2078c555087d038640891671ef9033640886f8814713542e085e880c3396c4d24047a1162792021c6ad087500d636184a708ed00ae34d816680530c3454a4015806a00a478e80130bb61f4c78287ba802700d42a18029153e3c7418780d5008e067c00a801300560d0c64883570986010c8a783cb014e160c23f8067040a1e4c69b89a680872a7c20b842b040a2d14021402b806a00a420b8f1d061e0a3c1d14029861e00d406a81750a86067c06f877d0056174401483ab051e324405180610a520ad415980e1046e11042ff8b670f4900ae187803501aa011c0ba819f0a86037c3be80cd06ae0a340b087d30056343c05186b1040a43cc791827907a60de41c887af17ee1bf48388a088057011c01a830f01aa03341ab81610fa60a340ba819f0a86037c01584c31d7e18242de85d917ee0e3c0d283d313a627c4754917d00ca03c2015c047006a0c3c06a80cd06ae05843e9828d064205d40cf80df1e52081440c81a50c5a12cc0fd82170f5e3d940158a99043319444ea402b801e23744b389cd13be275c701802a842f3e6c1b987ab20da275a0fdc28d06ae0c3c3d8837901c6368c19c41a58b7a17742ec87b117ee083c50f40d582ea150c06a8f10819b00d4023819f0a86143c00a801301be033c10b8c9103f6086405181610fa6081487580cd190234da0b0c04702ea150c0cf80df061e06940b042198a8617cc2fc816081470a3c05141fb802a00d40cf804702ea298c0fd82171922037c187821b043216f4316828f1a1e038a10dc1fb0f2614f4021917d1ace107a10bc047006a05d40cf8543002a037c2618a6303f6085c30485bd04321e4c1f5917c84330fac4b689d313522794754917d0aca0a0c1929054842f004c00a8035008e05d42618a6303f61df42a1850f01be033c2c1847f0f260d0c14780a30d623c0c06641fb93d2269c4f18d6713e1038e67b803c80c3175401a850f002a004c06f830f019e1df4204841700520a3c3c480cd147a0182066cf9b171201e44d0899f22e6256a03cc021001e0a0c5098ce106fe34dc6f78e9b09323444027807910a2085a030c35708260db45fb4035808e0054030803480af1f442ea830f15820e4c02b8cbb02d2042a032c24f22d90186010800f0baa004457680df061e05d42aa87d30586015c03083431922130c0218f631a660a0c2de85830eee1e4c4e8896b138a23844db90d50aca2e6c07c848e80c317548db823704320f5c68782570bbe182a02bc35723910046187854f01360a3c0084035802a004c06f81750aaa00d402381fb0076116c261821b0fca018431685bd198e09e4066830f052e015c190835701c60f4c03283790f6245f2071c021001e27444e289f113d23e3c6228dab145636e4602406184361f9402381fb0986116c01a855502ea005400980df061e0a5c2c185ad08fe015c1908357051a038c21d840900ca0182194c95f0d0e2702167c02115d60d22032c065059d038e19082cf00ca00fc4e287ad01c61a347b2406580422bb43c9878f00ca234c3bf89ad1f2e04442b240658042003c3c9806511aa26ec4e08f97122e0444015826a859f008447189f11372271c8d183490f25086e02381fb098646fc2d6803509ca2f22023c7dd008d07ee2aa8c91065a00d40ba80150026037c187821b09923c440fd8d0f051a42f210dcc91061e015c1468f29040a038c4d589bb138227145fd89bc840b274c4f88115937227ac5fd89dc81c7003c0108aed188a038c57588a5022a25844e889cd13923dec5ae90e9122e1b1c611888b16fa078625a8e78822b003c5758c450b823b7403180a713b615cc07440e38efe1eb43d886fd06f2316c1e9820f22d9015e8c480e300ae029c0748083022a3b6476d89ac822b2bac4528115133a3ad44d34115801e0084622828319c237bc2e0803f184633b44e640e38042238c4e989f1137227ac4d485871d6e3a145cd8e7717e60a0c1a683e31b19015e69b8edd133900d62aa817504360eac6488b9321c6434400a801301be015c08a8bf7097a18240f0803501c631148b58e9a83c305d410d855500ae037c009801521a20eac8718c91172604545fb84bd0c1241442c1830f1e52078404182050ae20b3c20a872720210b3e40c8b990869078614682bb01d205e47f5833e822b324409b8035051a28f201ac00f004200d44d389a9133623444ad89991346245c4528b5d0d0e1fdc505888f096a43a408a40358042003c2ad830f050600d469b8def06fe0ca2071c0e313e1015e2aa817504360eac6488b93002a004c18780570ed2005c0ba85550756438c86880df03c200d601a89f083c30084007830f19220b3c11c855b052e07841ba82831a6e0dfc74d8329814e2c140748805009e025c4168851007a084c0fe813f86520cbc088813e86eb00840078239134e266c4ad8999134631144528b5d0d0e1fdc44784b506e61ebc37e837507a63dcc362878f0f221d1c08f82671e4d0dd6131824f1d010dce1bc87ab1ada0f4a0f0cce103c21ec210dc0150b7a174c2eb8bf7043634544f88ce1134e0d5c1b6c38f041e320a10dc30f0ba6175c5fb821b0aaa05d43b480170b7a434400a801301be1df401a8ce10f5a1ec437e81e10686) (q (ReplayFast.packedGroup 6 0xa645e1901f055e1fac3b9903f06860fd41ef89c9018e001c40940c7871a0b8c4e7878b019e1a1c1f2841f0d1a19145ca8c4d02f2105c063833c87cb196437f89fb22f90a6617189cf135a023c279859111ae163c73a8279107a13d41f8878b030a1fbc1fa83df07c60f940c889c9053209f43438791207e1b144fd864913a61a345dc841e8fdf023c27985910b1e0bcc73a827910ea093c3f7861906e91fbe04782f309e6163c27a82990eee375c1fd47eb85e6023c5b182af06ea0d3c127442999663f443b2846f0851054e29f817502a51fa6367892f0f210bf60ba82fd06ae0e341eb87e51cad1f9e121806d12ed1f864a4899d05da3a1c1bf82831d221a623efc27d0da91f6e02788588faf13242a390a50bbe46cc307827502da430c5fb47d58132312a37ac2f9098e13047da91128abb1bd42ca455984ee1d2229ac5351fdd096e26f8d56843301c416440539b3612dc3c587cb1aaa014c3f18a0104b60d140c0817e80a7139c3c58a7700a612dc6aa87e32396086412dc7cb174a3d5a10cc2e30b0e139c2ac878f0d8e26f45bb894a80a730cc5008052839b073412d825d178d014e081855d0f16139c6aa87cb1eae29dc0bf907d00a608643e5817f09ce29dc17185870dfe1ebc1bc87c78f261efe1a18aaa80a7014c4a789d714ae259a079c0f301260eac40e43a58142432a02ec3a51ec201743df47bd8f7a0fea087c073021e03ea34bca95175a100464845b9844a1aca119c34d085505c668a803f896e16e44db87cb007e05c411984cf1b36276c6aa89810d2e265413e8b171a12278a34bc55d007f16e401f8a770f9628046aa902c807f1f2c4f8803f0d2e3d943d646978b721f2c4e2904f13e200fc28c84090d2e32ac3e589f1007e1eb22dcd1570b711aa629e86308ceb2e5c3938fb48b73040c3e58d9b18e625ac4ed89e913c619d47b285b91782265220ec4b5005e223a0b8c41d02e11a461478c248c730dd441c40918112024435f41e78132079a2fbc3011aa117c66de8f068a371dcc1408631000a17c225fc2f11841079e18b81e68973105425f8442860f02f4454422b803a0c1c25c803d037607d60fa822b03ed12e61ff84b908890f0e1838c7c8183030457689bb014e0a9428d4323861e274417189cf13a6005415e8175135a035456285551e2226ec57685bd0b0622941268de70f6236ac3c983230cdd0b8e3e582339aaa1f8c4bb87c704660d140bf8a010e6a0602119c2330686366c4e48a2f13a20b8c63a89cc85c708cc72a82e307863b92171c6df098e1f8c354876e846717dc4bb8a0112c2366c4e4863904661b143cd87d4846708cc6f582e2846718e43ef8fd10e260e440b689cb07b2098c11942e38c721f7c21b82630466272c3488f30846717dc4bb8a0112c208cc4c582e30c721f5c6cd89c90316360221bd00f0982131c21b8bf68fb300ec10484a8846718e43ef830515de0e341198fc08c7328bc4e88d9b139227343f1817f112e2e944e545f7851a0c441ab8cc31d8e18e42fb47d7940225846cd89c90cf21f5688589ca8fa31c141b947cd9516173a3e4c029034632e464847c79aba27323e2c28d1ca11f0e1b6884303651f061748a368f7b00bc43c47bb82ba3d323dcc2931dc11e962018b8a8f3b05e436145eb851617aa189c3131a491e5639386c28f0f1bf452647858ef214223c0cb23200d1dfe2048bf08efb37e4186840514411d6e04e905b00791d5e1a48d908e83026409a473b8dfe39fc39f473980b60c047da8b188e67061c1a78efe848306541204731823e0fca397c9ef13ba3f8c4f2472da1260a9a390c0610eed1c76681896920f6264a38ac19d108d1c0e3b982eb0cc2126c64a836c8def0dec1b646ed875620b236bcb0313611ade0d780b105d204841658387070a0a1435b461f8aca158c670861e8d7f0dd412746b98692093a35bc48f0a39048605882e90599003e0078c5c80c7003c031402180420482359c02117f11ac600780211fc11abe007802118ad1aae00780211bbd1a960108d2a8d47003c01087fc815f003c01080ae8d3b00847574699801e00847534683801e0084381466f801e008455946698042003c5134033804200ca331c021001e3aaa330c00f0042208a32bc021001e456a328c021001e22ea31fc00f00421aba31ec00f004234ba30fc0211e2918160108862831f00840c74603801e00845ad45ff801e008489345f9804233b22f9c021223917be0078d1a8b9f008451145a78042356a2d2c0211ed9167e00790f68ac30084733455f8042003c40a45538042003c5b54541801e00843e1453d801e364a29cc00f004221c2036c021001e01b229bc0211f2d14a60108f948927003c01084928a3f003c0108d068a17003c6b044f78042003c69a44e580422bc2262c00f0042286a250c00f0e71126e0078c488933008439d448f80422dfa23bc021116111860078dac88bf003c68b4441801e36da21fc00f00423822217c00f00422e1a215c021001e34b21f9c0211bd10f26007802107e5001600780048757003c3f843a3801e1faa1bdc00f0fdd0dd600787e886e7003c0108a0a86db003c010880e869300840078c228673003c01087f6864b003c0108804809f003c010804e858700843fa42b58042201a017c021005d09e6010880284af0084512424f80422df210dc0211a99) (ReplayFast.packedGroup 6 0xa0c6f743cb85c6273c17c91a516f2242c0c2817913920b6c16b8fc30d0a148c7da8fb1235a272c3628a5486c32af41b08eeb14290da617583e506d22eac1e543e589962bb4621854309550f2e17589ad06d213cc041846c86d30bac4d688d70b06070417e8b4f238a274c4ce89bb139a2294126832285d70be414582eb184e11b4159900b0a8e16b417c817707ca1ee2175c36919222044175801f0a8e0f2c1f2c4df160d0f2e64883691022151c17c83ff0986337c22283cb0f72199467242eb86d22044648809b8136152c4fe402185c6273c1508021135a0f944b082f505d625244c5809b0a8a0a2c236823102ee32444088c3d098646fa1f2c2a1004226b417189cf07ca262c17689490627026c28487791e360da418943e585420a2c1f282e1032a323c15943e587ca27341508021135a1b1c35943e5854200844d682e105c6273c17d894905da0bd44c589610a8e0cb61458df90b5a190c19683b318c10cb6145844e85f705d42a582f719220cb2010c2a105c6273c010898b05da0f92060c5ed13a5008627382a105c6273c14580211392030417a896105f60fc47ad40c192920a8401089c90eae267427382e111ae07745a781c113762bb44e988a5049a03044e6832398160d242fc40c182ea139c8e280c10b062e8415640218eae267415082e3139e0c8c17a8021139a1f9457e89d312c20a84634832b8dfa0caa010c961052e0b8c4e788d70d021b1c5f9858f0042272c7d5839700550c8e3c58757133a139c15082e3139e235c4a487cf12c2070434289d3064627343638c0b0bf213a45a789bb114a09341a443238fca0c8a3e7c94901be0a823abc2a10eae1f3c64289c88f9f0a843ab8321052e0b8417189cf11ae1f3c4a482ed13160d5c1c68ef313961f544e687e516b11f56309867721ca1b1c5f98aff0f22164411085608f9f0a8406f875785c6273c4b082f505d6252417e898a8d671df44e443078c262d0433442a1854225da162c169060d0a8617189cf05ce262c17082f112c20bcc4a482a100ee26741c68cc113963f344e6867b03ba0b144e486c7053f18bc14f87908d17152c0ba801d0d36079c65381f5007919362a584df18250a8617189cf05e62524173898b05c20a847648644854326b417082e3139e0bc44b082e713160bcc4a489bb0c9a273403b82a1133a0e3466089cb0d161e4436381dd13911a2e17189cf0cf605d41a1878d07ae3b143e982631aea274a326c68b071a191603b899c8c4f09dc8d342a18f260a845cc405d93a61f3c02e46239d5a0db2310cb4f002914c617189cf0cf6235c37f878f0e7a119439843c982361582162c6130ec22722153c3c7079a0aea0cdc9cd0f22088c46b824f16d21b1426682a70336189c31084f50eee01d41ba8efd13961c4c34984c90fca1d92153c2230d65066e46b8791044618ac35940d9939609f406c834f1cde0a9a06cc2e3139e274c13e8def212a0a2427388d70792188c16288d705c6273c4e9853112c209f46f7909505121c245a08aa7160a1dc40cd837901b225247e689cd1d0a173c3a242c58352235c17189cf13a614c44b0909504fa0a24273867b0c9e19344e687af0eee0dc4162845f23a225248c580d68c47235c17189cf13a614c44b0827d1bde425414488e7083e1c248ae8fe30cf627244e687e504ee1b6c7af441f89ce0d241b98325049e107c4128b5d0f1e28cc2358c29017114c613e8def212a0a24273867f0e6606bc8ae83c986e6107c51983c88a0b19dc4e444ff8c56473227ec3f50c46003c3bb4411810e13d219fc591057a450c17189cf1376008c36388d71b8e1e4419f82e705da25dc1f2c01512910cfe3b9868106120cfc12e821d0e8e1cfc64a8756867f1dcc30a825d0bfd0c2669d8c3e85bf1984380870284bf27942ea89ca84bb02d416481491745024e27a90150125074e57c8b5d0d71066e16287b1160a0d241278b5d0abd055613e8def0eee294414482cb059203644a38b5d0a3a11dc5d140d984fa023c80f84f301b2074c1f2414f813e26e40a7819b07a205520cdc19b0d1a386c20b84e30cda097489d8531106e15ea0aac99712aa271c0588983011e05fc4f78f690c9644343ef8505143a14740a4836d10fe4584208414f94da027c4dc89831d52255404789b913e245f4279413b852a3e8a094c71f1611027e7e2809f0a8e100c79c88110a19027e3468b3b0faa1de43468b3b0ec2100c32287f302ee24ac27e813b025219b42048ccb02f2137c265809f1c4204bc19f87251f6a416416f80a70a3904ee20186f10e9a026481341299b36100c79c87610d1a19143f98177125639343bc8b3b02761b946258bbb013204a418f83d2827713f427f876108061a3432287f302ee24ac6658b3b061243bc09d84450faa007a09dc14f02aa097c37e81790d8a12cc5b0874d1776182c19f813b1c2640b4809902313fe25b43f7895a8feb0de41cb83950f5e1bf458447f38806067432247f1832e1a3c7a847ef8302255a0a6c15b02991ef613b8c65079d000e3098b2b04921f0a000c00300021ef2324c46b0d65107e20f858b0b0e234c12b441f91ae26b42c7825685f7068c17d9049010613d45768b5315590f962c8858f09ea0aac1548dd7069e0a667588278818f0b8c4e789ad011e13d41f882f309e616442c78077133a235c73a82571062)))) (q (q (ReplayFast.packedGroup 6 0x1834094860f0a96343a05dc2e3139e17b44e981cb13a202ec1bc808112ee403c362878f0b061edc3d787b1071a16f44c5860d04fa3a6c59f8c9502ea335c34c41cb844e17b44e98243039509460b986e884871f741bc8aa5076616cc565860c844f072c0f0c4c31549072e3ee87a08177072c53680bb04a602044bb89d1097a2fdc1c88644839702ec25983b1077e13244e4826305c6273c4e68f7b0e8e1b1436389d10f4e1af4113859481770ec41df826305c6273c040897711ae02ec4e681cb13923dec3d089d10d8e1edc39f8747071a0e4c246898b13a62fcc73a909504fa41046f784650d71072e0e58a6d13a1072e05d89cd010225dc0e58393048626720e5c0bb139a0ef412983bf06f202044bb88d713a6334413981cb07221f9c4ce41cb9532272c677898b17ee121c094c27d05c6273c46b89170f6216f43068811135a39d41448b3f1d36107a05dc0bb04a6177c4e980ff8b7a2bea068c55d0f4502ee13b896104ea0ef41db83bf05c6273c040897711ae183c30686010b0620444e889ad017601dc3c78289133a1b14358838d0eca27244c5868901b102ee1c98644810302ec4e687e501021d444e940818176273416b808113161bd406882770656403c1c080e50ea5034616b80210102262c07f80bb139a1bd44b082eb06d226b44a4801f0252272c0e589c903c226ec5768f45114a43a434f825101a23d5427a40d1810603442368ed519221024589840101e109461288349105e058c06e808308da1bbc64842518e1639643d741e1810209444c541cb8252272c16b808113160bac1b4894912c230747018251135a235c4dd8aed1e8a066e87481d282530b5c040898b05d626b41b4894912c2008407f80bb052e235c3258129139209444dd8aed1e8a22948748b5d03363e4c0e98553197a19ba0cdc8d7033613fc3578615147504a6040898b0176273417c87f50dde444a07fc0bb139a1bd417c87e505c6273c33980ff12c219fc34289cb13921bbc12a8129072e444a07fc0bb139a0b8c4e7827703c20e644e58b290a09020605d89cd0fca0b5c04086fd142626743d685bd01fe3f443c7816d0eaa2e7207fc2d70176273404086fd0f5a16f450987e5052e13247e8816d0c1a183c2c1853b0a8e1e4c4dd89ad16ba0b3a040c1cb0176273419f84c905ae008416680bb139a0e0416883e5051a0c844a487e50eda403c362878f0f22020436d89c88103047c14b88d7080e0614110856106a63fb442f87710ee61854413837501fe02a44048080880f295434989ca87030d0c6488791098e1b1480743618da2095a19fc0bb139a09c413a87e509920cfc022853b0c1e05cc0b6803d17ee114c20984b0867f0b8c4e782d7004202ec4e682bd002a2524264827712c21f9446b89bb067e1d94349869f1396272445e86b6867f0b8c4e782bd002a25244dd80bb139a0b5c362878f0b0632cc264817315be01fc2de8aed0bd10b3605d89cd0fca0b8c4e7867303c209dc4b08685139213245aa41e18ce602ec63389cc83970b5c05d89cd070e1ec40a387af0dfa04dc0108d37059a26740d481cb17ee0e3c10790c483970b5c05d89cd070e1ec42de8c451376130485d894900b6051c0108d37133a0d5c16687af0dfa1f9433a89cb035e258413b8753086e03960b98cb281770b5c01085ed13a60e044e581cb131614244ce836106f20e3c1c887b117ee02ec62281470bcd02ee16b85ed13a60e040e5898b1396101c284836106f226741c7839117ee148c4d681e1129205d418787b10b7a1ebc37e8357051a245c46b86990a1e133487481d30d9e1e3c3c88583043a08843a3833f096627243048f2901ca32dc22980ba83c300844e584071d0a2c1448b88d70cea1a641a4804f01621334874888b108a0b340e981b50d9e078233acc45015a179e4dd85e70599148e17189cf0bda274c16b83811396101c284836106f21ec42de899d071e0e445fb81cb1316417c4a48523188a46444dd452380422c1448b88d70d320db451c80b10ee61dd4007851d07be027c5f789c88a13072c4c582d70bda274c01088d706420dfc1418d3707ca2c1474d80a7061e05d4598832313590d864ce83571555072e0e5899d071a0d820e5c2d70bda274c1c089cb03961ec428485cb04a226ea284c5ed13a60b5c1c089cb0396302c582828b11ae0c8c34c89ad0a1e0bac7d58fa90a123b7a203c73505c6273c2038f7a83970be414588d706f20e0c7d581cb157a0bac4d68323090e2afc5fb80c313750e0616b85ed13a6235c44b8a990dfe27243d681490cea262c14582f90d2e26741c08523064626b43be82ea8a471724291469786ae321423682fd05d602847e0467585c6273c2f689d305ae2a6433d86ff0f5a052444b89c911ae245c6b3899d190a25843308665835e113e8ae855e827304e40b1440785c6273c343896107970c3434b42d79a2a2742062cb9f1502177406242518a1e0a2c17c844f13960b5c1b08251133a273454c83810a450b5e17c828b05c6273c310853b072a3ed402291cf0826149c61c83cb032a2582128c6f505f20a2c16b8abd2226030c0be80391fa21b7c203900f08a609445fb452385c6273c54c86ff0cf60de41c187ad05ae12ae2af81a922b9113e17c828b05c6273c3108a4b082e258417583cb1422011433a81ca87cb267417189cf0fc2) (q (ReplayFast.packedGroup 6 0xd14734817e82971754010414383da08da01acd9b0fc600d40b8805302862e944d8414382e2014c51787cb02fe00d425b8580824b0fb41bd4035806a2f145fa84e115560494085814b02c2050c2a487e30c1509561048cce824f120c240403584aa0cdc5e284e117ca00e42548447006a1b746cd903c806b2f14270825517ca3b0c093812b066e293401a849d06dd0956108825506d346b4761425586d2432c0b0821106b60ed472a83b3145a11f412a4161842200c40b0436f8a9218221b4c4e11789069e0d3813a86bb0d144d2433f82fe27ba195c25d06e50b6e145890b05b508666cf86508103123c140808080eb01d410c431d8ee23762175c2790c7a206c04942e392360fd42cf42d78caa1472166c28106f50a860c58f9284f736ac126837284a3196c32f8617081d08b6123866e844f02a429c419f870a2c820c4c2112359050e5558bf502ae049408540d9850e0dea060c3391cd902ee1078c5a804303044e980bb18f60082060c02109f602ea040c4d90eed01763668a6880430304010825113a2020405d805d139a0a8416687c6818f00ec2a5881102861822010c22704a227440cf80c702ea020402e89cd05421b3436788d70b060084273854b07e6182408680d9028711c479540d9a13612a2010c22704a227440cf80c7010202ec02e89cd05420b344d68021216a00e4116402180ba273405d86fd04a227443d788d7033e1b3c366859104ae089c06380210f5202044bb830313160e1406c81430e4e0622116c05d139a26b42c8878d010202ec37e82a1059a1ebc3d68149045a02044bb80210552020c0ba82ad1dd62fd2116c0bb0dfa1ebc46b805d139a1b3c366825710d2020415083210f5225dc13d827d13160e2411c822d094611c416c8430818f0b8c4e7808112ee01744e680210d8e272415086cd0d9e235c4a482d7068639543c982eb135a2db43ba80c685d7139c20283f30c8e061404542d7810202ec02e89cd05422aac166c3791d862a6439389ca854319144bb4251844e0b8c4e7808112ee1f74128817512920a843d3834306ba267413f8b6d0b6e26b2150c7dd044e16541b7879e84a31f74113805d010209445ec872a84a31f7405d86fd04a216541b782730f3109463ee82272012130c30642278d8a067c4e882510d8a067c4e887dd00ba273417189cf01761bf4375860d09661cf45368f7a833f01744e680bb0dfa02044bb878f1cea1e441a8822680bb02ec02e874d054227440cf8583059a2b7c65942cd817616f416689d30e46177a166cbcd01750a863a6874f0fca1bcc59a8aa50b6a05cc1ec82559f7218320cfcbe700bb01742c1825513a24704040897700ee2674150819f0fb22042150c4c901761bf487185551b9a16f43d689d2833f26b417189cf12c20bc42648949003e47445b884f90eea2bb41f88bc30a7611140c5869f1391017615089cb059a13243f291bf04aa27448e08961017602044bb8077133a017416b87d700fe3c640b6819e85af2524040897723a20b5a02ec4c90fca02ec37e853b213a017216bc2e3139e26b4040897705e202ec37e88d713762bb47038b9916f6163c2c880ab0cc61faa150c4c90fca02ec37e82a0859b13243f291c112c202ec37e82e3139e19fc4e582a18e361c7c4e9816d15ae183212ac08112ee47044b084c90fca09543d391bf06860d744a48ad3133a393c4d64255a382258426487e50b0616bc2ca89ad06de09d43b786730d3e1a4c4e489cb0c2602044bb818b05c6273c17880bb0dfa38cc5b88bbf129240bc4c5425384ee0c720fdcd371d2202a40fd424384fa37ba068c4c90d3e1d9205dc24301a2274405d808112ee01dc555899c8487090c4e684c90686094c36280d10f222742129c3430486273406889d100421f94040897711ae1d943b5867304ee25843c98077133a39543c8845b0d3e27240c589231e1a0abc654863109de0fca068c0d114da2722068c0bb0486273412987e50542034412a85fb0ebe0f62068c2a1048627343f280d08543090c4e687e505c6273c040897706860d74552899d098e1bcc3b58277103e2582129c7e504a62a942d984c70de618341e3876a84a71f941298255166a1d7c5144255898e1f9462090090ec642e2129c7e50aba1e9c56f8b3484870b5c05d808111ae17b44e987e7178e2672116c8d70d9a093c59e885b04ae02044bb85830f1a0fcc273822d009a36ac2de85cd099a031c3168948845b02044bb8373090e1c145828bf702860e2475f8a430a7e2522113c2e3139e235c3d687af045a095c113888d009a39fc729422d85c6273c39a858f08ca26b4298873d1396027c7bd42278292093c12b834910aa12847a389ff0265072e48b837282531f74552917107aa05cc11640bb85c6273c040897701760a8417382f105e627444c5896112921f747da8129097a46fa094c7dd0b6a16542d9836f232d02ee04089770396274405d8129139a13047618644825302ec2f689d30396274404088d70fce267425e8ec28177089c2f681cb13a602ec09489cc844f0b8c4e785ed13a6072c4e88379010225dc46b83bb07821f944e687e7133a1ebc1c68707131609f474d8b3f058e1a6405381a919ae0ab404182ab030a04ea094c2e3139e27441bc808112ee235c3f3899d0f5e1ec4582838d0e0e16f44c5827d1d362cfc34c8cd702ea) (ReplayFast.packedGroup 6 0xe7637183b10d8a323c625836f03e21b8c1d8839d0d8a04020fac5a10675040607b836f05ca0d140ba80770f1e0d742c1810106761d040fa439d9d860e6e03b835c817f02fc2a18cbe83e317b40f8437784e608d43a441f185c200d40f88f6902ea312c0fbc01d0d4e12f42aa8c7d19fe21da0f8cc4b01ee0dbc172834502ea1b6c1d98059006a0b8401c81f1003a15543b441f1806a03dc25181f1066e1bfc3d7837906fe42d41ae41f5974e12a20f8c68f0832281a066c03d020a15ea04ccf9f013203320dcc35906b63e7a0cbc7db0265053622a847c81db03b48cf860a8287115c35d40f7876a03dc7b4412997e612c207bc035003a0ed417081750aaa0dc40a680ef0286130c09480f7132e1f4c2fd83d704e604bc72a837681ef0ed40a684bd06e2050c01a801d0aaa108c0ba82e10f5203dc0dc8cad017e263c5fb826f032d06e63d480f7076a0dc401a82e1028605342618129003a06e40f881f720f907c634d866c837300d400e855505c205d427783b5029a130c21180a701de102421281f5007a026476a84a881ef00d41da814d097a00742aa842303722fdc05f80f7037a106a07bc035037a00d400e855508460ed40a684bd05c205d41b88143098604a40dc8bf7017e03bc041907d0ec203dc25490a71ae105367b48371028600d42aa82e10736128c0a681b9003a1554211817503e2056c022876883e3155400e817501de18b430781310fba06f483e8761014905362aa801d02ea03bc211839d131e1a6c656914b03ea110c222876903e246bc0a6868b026211fc2ad86f287373da41cd85df1ec50e762aa801d02ea065c13981f114e607de3538ca283e31f742ca8610832f07dc1ed86a70fba29ca0a1c55505c200d400e817501de108c0ac8769195a263c0cb81f114c6110c21e850109461a9c2ec804514e62c6c13787dd1fba050a0f8c03505c2130c25e8bf7073a09bc2518b1b028707dc0f886a7177629cc3ee81428a03155400e862d088610f428086a71691065e01a801d0aaa0b840ba842302b21da4656898f082614945fb8b1b073a09bc5c084a303ee065c2128c0714e50dc67b480350c02438c64487bb06e1024e71a8ba3099a18fc1b682e70166206c43f8e45012519f633e867b07751cae2cd872389c24592390c29705e20d0238ec39905e6251a081c6a7013e0074081471b807600dc2ad46f38b3a168401e44ad888612b460d46eb82da1c7a129c7e504a51ba63f284eb8bae13aa36ec4c10ba6183219dc1070bae0cec3bc857a8d6f13245b946b38d421f9413b816d166e4612358cc91098e42ea357c2e506891aae3778a4f1f9d1a5e2708c168bcb138c3bd45e38bca178c5fb467585de0d12331c47d20ce0082328c50b04f1102e2058e348a8315041354647810e1602322c9c51c6a26da0ffc587099e07fa31ecd95127d18067b48fcd00690e6e01a87d3073609bc2fd45ff816a1c0a2fdc2e11b923da225bc29705e612dc03b89528917072486d4463891638ec231855e88cf1cfc23387448bef174c136c45708f907463b881d0826704cc13645e98ee6375a2ddc38d0bd115262ec85488aff00dc859455b8ab616ea085c55b021511662ad8458804315fc010457b8af600822d1c5a3004115c62b88020820b04140104107820e00822bbc577004117962f280208baf175c01045d38ba600822e8c5d1004116862d080208b3b1674010459b8b36008222bc4570041178e2f1802088a31144010445588aa0082271c4e300411386270802083a31dcc0e845ef80121aaa2d2c5871e490f1653785a484870b9c12143af8a9e0eba012c3c5004917a61818e568bcf1ab43de4233869608ca196c30d065908ae2a7822a8bab0c8446041d98d2607620dfc301037d16de8ba836e8b6b241c1d845518aa20ec22d9c48d171108562a382148b5f19dc52a409180120242078c0f1087502be01380ae87531f4c1d44581801a18f20c7c00b031d15f600685ee8af30e547a94237852608da29ac50f0a69079e2a781e689731a4c25c455d8d3617da0b3c28d02cd0e7e148839e8a9b137c5ff454989be4422096c031025914c62a38ca683431a9c0d045238a8e337a19ac68f0669083626f820c8a132ad41db432986520e62282c6e7227d015602a833e8a07358c1da41eb8eba07aa27fd16f070113ee5af836e89df44ac1cc4315862a0ec225bc7b306b912c67688318895343741c044a3a04a0cfa24ecf1f0761123667a833e890727dc1c0448193f20dba1a0c341077511f62bc802088e315f401044538d5a1a9c7ab44478cf6196a0e2c1c513d100d601a871c883f00d46734407806a1cba1f6c0350e41018601a806083d700d40f543e5806a33721e0c03520310efe01a9012816f00d405b43bb806a25a21dbc03511bd0c7e01a831e876b00d44c943b3806a279a1d8c03513d90e6601a89c2870300d44da436f806a25fa1a2c03512a10cde01a89e0863300d44ec4311806a27d2182c50304770fc47c6423781862ce20f6c44b0ad1074630a85fe82ff00d44c989c30bd225420b8c4c10c0e2b7c2144135810604d20b0c1450409023627884f3011a18f2081c54f0f49014e1a181851e9d00fe0e8823a806b1f2c6cd8103006a05846c5803f00a628048858d552099058625b8d15007e014c40c410382061f2c8ab854d14f60c1401a83110632))) (q (ReplayFast.packedGroup 6 0x13cc53384b10eee0a0c3a4882b110e043c0f6474d9466133c27883f50dda0b023a4c7751a8e003a160c4cf058118a65e1808f0c5114a622f824e858313cc087826a801714a41604009801a00240058f371199142628488cc8e832bac46a46338eee0a74319472fa3ba195a371c9bf093e2532361c4cf0b123c22360c0451b9d1af66f785528d5f3dbc4bc468b820e175c2bd4671936225ec5b6894c8c7f1a34749421b8436111a20ece3b0839180678389c08b53130c20085a88bf709f48918d4f06f602cc16b452789c6174429345e19d3a178439480448be3105c33845e19d3a3ef48a745cd8ce60c4460f841e89df268c46e899122220a0c74d85290eed0fde23384ee80670dcc1a4825700660fdc5e7422d899a1ebc1269123045916a622a84848b2f138c508456787ea1bda2a7c5bd1c6d1536082803c8a87175c5fb44ef883a1d12258c4cf1ae512a62e588a6894b40542cb442588821dda1dec589218d021604280a901ad0c9e252845885cb1024001426f88aa008401ac035020e3f420f0c1e11db62a644df41f7930617c44ba41f38b8236c20f0c9eb1db627020ddc4590d850686880879482d7137c3c281bb0f7105668e291311f15039e0a480e6812b07243dc407580ea02520a9c775064e1592098c2c3112904ae01f82c68253130414a8ceb149a0844095835b094e2d44306410199d6293401c845881fb05cc1de85a881ef16743798c9104ea1b8419983dc81df1ab40f940ed88aa1b02052c35702863bbc7618bf7020e2faa01ac10519d5009601280ef238200d2012c1e1014a009419f80f702960ec4254858706de03f475a40bf829600740ba85550fa631f405f80ed0ed204c42ad85e109863d8a05fc55502ea31f405f815281ef0294012833f05ca00d417081750fa60ebc2a6826f20d5031e2a781e7195a1a6c00e8175018e460a05fc1310849009605f80f7017e160c0ac85bd014a07841d883b30f520b9401a801d05c212c41e086c70d3632b40ba855509de182c3048769004a130c08040bf814a07841d883b30252078405280ef05ca00d4170816f07620ecc1b782e1066e2ff41ae86a71676068400e81750aaa2c4c292803d22a207dc05f839882b302941d9803502b232b42b34159814a07841d883b30f520b9401a801d05c205d42aa91830ed205640ad85430b0605ac30484c301ee12c41e086c70d360094080ccd5020200f207bc2e5014a07841d883b301de03dc01a82e102de1d8419b84a90b0e359c2e6454385ca00d417080a503c20ec41d985430d8e0c640b7856796860cda2a1c0a503c207d20a6c4e3029910962a1801d1e7d078601a82e501de1f74212856703c246fa2b7c14308aa008423e81570add15c61048c591d8615c485845f588ae3b0a2e6c52506b9165648b87ad09421eba298c27306b2321a292c17508463b0c259835919a912ce7958455094739540f8803c8847115c795404990aa2274134804906e301342e6415f820e057a19ec7070fa1050e393814285cf13842cd826c814b03dc173837112e200d421180a506860b94170801d0d3632b40ba918309de3fac19e81791ea10dc607b82e705ca00d42118cad12ea00741b89129096612a42f689830946260446682e102ea15543b481370a03229419144ef803a32b42aa8e4b0ed112ce07b8283006a0b9c2f6898306fe108c07787af19c21bf42de8cad12ea3b6c270859b0af63e0435e44a3814a0d0c01a80ef05ca10963ee87490f4e09cc2ca442381ee0b9c2f6898306e244a46de897b014a0d0c6b387af181a25c2063c76902b60564298803d075e009466a40a5806a03dc17380ef018e1bf42128f67225202947dd8981084631d42584425806a1ab406380f705ce00d42f689830d3636f2211c0c7006a03dc17385ed1306108c350868f1b79108e05280c701ee0b9c2f689830846027c6de442381de00d406386fd1ecd031e07b82e701de00d40638673186a0dc427d40c7814a0b942a5817501ee0b9c2f6898301de0b845098971084626043d687af0bea16f41bc86090c0212cc894874504c60f4c0638e5488471f745ec40a581ee0b9c05284199a2a2602052c0f705ce17b44c18371225212a446687930b1e16440528975099a2be43c88917188a1b3c35c40a5814a03dc173878b006a17b46568452814b12a43c985910b1e0b9407b82e7006a17b44c1878b06e244a446682e10f22245c3678257073a0294277439d914a31141b940a582ea155463e85ed195a029405f81f71ead03be172803505c203bc1bbc277003a325a172c0f71ed21abc1b742bf8e0e09a20fac78f076103be170803501de07d400e81750fa615541bb84891a2a43cc07641f5806a0afc07782e11a2a07d41e042bf81de03dc01a82e105ce17b468a8f5703eb32b400e81750aaa460c3b48e4b02b607d40188cd521e507d634d860b0c1200942618cd50df507c608290ca81df03dc17282e70bda260c07786db1b7a00d47b482e102df00743f840ef81de12a41728f69006a079c62540ef81ee0b9417380350bda260c7b481f105c2139c3728c4b02de007435380bf12ea03bc1bc82bf06fe3b744b88e55228e07d45fb40ef8bda1ebc4c140bf8a86007405f80ef17ee0294097914685cb1b8c1d880f706de0b941a281f10d8a00d41708175073a2fdc13780770f220d741a1838f07a5) (q (ReplayFast.packedGroup 6 0x1ec33b8685031901ee002801900c601ec05c81b313ca184c47190e512460a24127845f0eee09f414089970b02127c5a68630836704f40028ae312460a240ef818d0c260fe47858b41056a093c334884508be42540d98777187610246448eed1d9625620c6c55509922594356801d088a2d248e240b99a2a27c44f18d150c2619dc470850f027a033c5a0818d0eee133c26984610ba21e144ca90950171063668a827f04fa269c765899480f70064031813d0aaa1324002807b05ca19cc0c68f9a85cb2b8c0ef82e50c260a92172c55509922594356818d803a12b4634413d85c20ddc390407b9a2a00144f186130cee271482789f100c600643bb9017049a09f403d81cf05ca322203dcd150c2623844b590610e5d018e00c800500f604f4012818d00c63e6c33b816513c9018e031818d9a2a23844a989e3132a023c33b861304fa1ddc6b48ebb09a23fd422f818b031a0dec3fc801b1f6e09e42628fed09f104f668a831f0a1e04f421d8677129a023c03b8eb51342114e2718c168877018c3b182f323821b8c3628613053d018e5718062827b345439a813d12a50f6629d84c91b9e18442fe8044827b34544f186130cee0af42878b41027a345417986770c26023c47087771eee13d414083f5059a0e8c457884110fa280c5958249036636fc5d482250db101ee68a807b063f27c447189e512aa19dc179806280f701ec18f8677129a26fc17984cd0c522b9449187a2863f0a24571892300c60bcc38e894d099a370c126866880c7248c14482a50ee21dcc30980231bce018c4a642a592460a24872824f08be1ddc14ec2810b020a74318407b9a2a23844a9904f13c62714179808f0cee184c3bb8b990502421c80b8f4507ea195c16683a310661fec00d8daf01b9006668a8979130600144bd8019130201ec4b7831f0756161c2678d15119a2604152861e87571744871431f9a2a00144c0897b12f2006418f81658fca470413b8c690d8a32cc37e8fd102ca13b218fc0050d5e14ec264897b20ae25e400f85b71e921f9420486fd087a0fc47c686c50ed609c45a486c080f70f6c03d813d89962f7a03dcd15130624fc15e853b099225ec357905712f2260403d81cf08a604f4150c2e10fca09dc0c7cc69072e3f4209ecb411e160fe478b818f07e2111421d801708122cac3e1813d1be61ec20c7c6311f1a088c0c7407b9a2a24fc82b89810d5e1ddc4bd8b4112f223343b189571e2e30743348ecf0542191c03d8580854313c42c3805f89c62f7a00ccd15130223344ba874f1b8643a412686690da6412c2d7400580be0c7c00c836f0632017c3d38d15076a0e641c083b1076e345413e86930e261f948e290e30f6e461c2c185bd1466156c0868ed70c2a00141d58889105a133403b80230b4a2e6200cc75d0032017c68a8713136e1a4c26487e5238a437c3b241df8d0a062c49182891d3239ac12785810d51006602f831f0031076612681d28357090c15089588033006402f80cf0e6a06ac2cb87b683570a4c0ec40199a2a27148278d150f4a0f644f887a7132a1c4c02f80cf18d2345413e89db11c212744b590610eee39ac29e84410ff200640ef81ab07391e9602f8d1513021cd446680cf0d461eda2cbc5090d4514ae2e884e30a550f6601291810e410c7e78e86930e3e367202fc75d00bd07468c083ba80bf372c02f41358ba2165a031c7a5049d017e3d3802500c60c641b78381068a0ed4389805f18d20eea072c35b07b1018e68a87a70e26018c07289af137225144db89ab130e02c413e87e500ee26640358edd019243fc48f8379063e257437986df196632ec25f8e5502e604d2072cd1500c61e9c01280e511b2276c3d989dc81cb018c3d380e512aa07ac4b68a57132d039603187a70e26009407285090512248c0e8808f0f7107464a3894116ba12a40e891228f733ad43dbc7e50e261a4c2648c67230e4464138803d0de605cc56f86dd0a85039668a89951a2a254c047827d1a2a12fc634896a80c71e9c01288cd12f2260c4b9893f12ea1d3c4b780b109522e8c03185bd1d0e25c438990ff0de61f9448f80e522f11ece4a589bd131a133405881548f4b023c22f84f50bd21e923d3c69303922a323d2c7770f473c5c14085808b133b0c5fb816d07ad0f6e18180d4872f05b41cb83da87b33b0c1ec4585899e2dc42c48585203e290c1108298846f08dc74e47a19ace0d723cfc54708891e66000857c8ae315c422b857e8f171e2c16ccfb505b11e2e0bc81a0846f08dc7d7478589c6365a3bec94505e625ca3bcc4e117bd178e27185e30ed113f684a827d122e1a042e284b10d86133c27e476f9b2a19ba3b4c26d0af6041c5fb4763a1a60d023afc97522a225ea3abc36d06e60dec12b8585146505be18b816e8eab1a1c4ad475189ea1a74044853c89fb1ddc1b9834906da110434e84fd1cd5180615e85c1049a3b6c6d583790cde37140c0424b938217044d986011db638d45d1824b092e051406044a5910a1dcc1438f7707460fd42528b9a8e9f25cc26689748a27133c65a442598163a6c1bf8ce1142634dc34c833d0166144c21246ed84fa12a476b89170c2a0db443f837b1c5602cc76a406392e625d42e0806288e711cc22c42c1858228cc3764749874602e6410837301721f7a18ecd4f06f507b6048831d0555043e26784f107ea) (ReplayFast.packedGroup 6 0x326c36882b510b209e44228257031606dc77f90950f1a0dcc28585c5092512b63628377083d126615e86c50092192c00280090882326c36986d1056a211442c81b7088b0ddc4b341b783163e4c0db44419a2a27a41e1c6c506ef1f94349822d0992376c40843538d2613243cf413f823a047c157413182621662024cd150c9600142738981119a25e44c1837712de01240e7835300c62fcc3638791122e1a0409f406397e61b1c3c8811f1456162c1e18bf30b16245c36386810442087450c873f0ee21dcc30a8e9b00c60db443384411086112c38c82c705961eac68f435392fa34540248981000a0d4c21dc78f0b060ff603f86eb18d10f6e26080e582e603921e1c2570ac221041418b911bde06d21a9c049054b1a5436287131ecd01261bb896f12f2001427380491a2a26045f989570d8e1e4446689830756245c342813f823e1b1c15287731d36018c414884b10c222142c9802d03fa0d4c1bf813f1a6d0dde2ae898306ee00144bc89571a2a139c4c088cd0ef20eae5f986c70f22047c515806d0b161584340826715061d1a1bbc55d009334544be8981000a0124162c78f0b0608b2152c11f0c5e3fb411083f2845b1a4c2a391c520f2007c38f84b918ce07b61388bf6809325f43f286c50e2600ce26483fc800b34540028033063201241e083b31a2a0ec41c08bfb02950126024836500660094002855d004a0b840d3c3bf025f072428b4049800a00cc024838106de0c641d9841f1a2a0ec436383b700ee0a244918e85174e0d7412781351de60e641da84cd04fa1ddc29e861d1cd5018e1b9833d154e374a024cd1500660c641d8800507660e041b783b71d0a1b1c3c7828909d2018c2f4875080673454002803312e626bc4db89b30d8e012436b8dbf03da2572024c033135e25cc00289b309fe0bc468a89b712e61b1c4698bf300ee248c3c8899906a203241b2895d215226e474c8dbf1f260fcc12b824f0ee21dcc30a853d14560dcc5b484bf089601cc2e3856a806717b468a8005034e0c44152812f006623644ed89d713ba275403b82891cea3a1487a8a9904ae1eb40a48869037e0e2424c84a120760e7432f874509ba06bc02441bf809a39fc1fb412f9a2a00140d382a5004a1c8417987830aaa05d424f82c5230600741e18435014e020c266915309ea10241f8843d097a130c5fb81bf007a04bc39c4033862208b468a831115c63d944f489f113c63f8c3d790830f5a184c637806f02921254019800b1b0a19ba0d3cd15054a001417881a713b6275c4ee8377131a0a2468a89db11b239d47428917212a095c1ce903b067a26f43d685c502690dde68a89d713b6236403b82891cea267c7798963083e0c7c2f089bc863f1334452841d1a620762178c2e1004a3ecc39041a7854a00140d381350bc20bc42e6822c85e3345453386c30962133c18a89e913e2265427e8a2b0486425413e8ce10e9a0d243bb85e90d39069e002864b05e20c7c11689230a061a040d3912313810c7e68a874113d227c44e28995114a1bb2178c00505e208b403b841f0d023bcc4d142f19a2a00144f8855d20560e340e48aab1fb204ea152cd15000a3d5c4c18d1512f22604002897d0d8e13ec4668bf30b0e163c2c884e9054a25bc09a897505cb245c3c884a9114a07641a4821d11163daa152cd15130225e4002897d0d8e13ec3c8834309d2345446689810bc225d4452824d064625c414ec38d1555092668a8077076108b649181a700120a920d3c773034d07b606481df80ee26620d9c24d0cdd069e3b88615004607b203dc75d067d006663486e91fa100160d38019000a0c641c0807b066e19e41dd8381036634541c083b10fca47043628ba70f1e17442c18dce83670cdc3098ed70731069e68a801906320dbc1d8892300320dbc002833706320e0403d86791a2a0ec41c0828906320cdc3098381050216043ba83bb23821b14319407b866e0c6403d8d1506de0ec44918d1507620dbc1448d150c260ec41db8d0909a6134487286be80f734541b783190762248c03d418d869e1e4203dc31906de01ec68a827d076a0a043ba83b107b60d1404784f50512160209ec3511b0501ee68a8399099a0cdc30983b100c71ddc49182890539006600c89af000a26c436b897300c601ec3ae89b881733c2c49183f900ee170464d8edb049e19a428f837507ce148203dcd15136e19dc4698077124626645a0807b09961dd463f8669212a305c4c3408b89ae136435f407b9a2a19dc4db8b4111a601dc4cc8003135601ec2718bc480f734544db88d31246326c33485c70f621f941ec81412375018e4b9813d0ef9000e33b8f0b1682248c3bb824d04fa0a0424786690a3a000c2f9818b05e2022a00cc75d000a006403189dd00f63e6c68a816513b501ee03d89bd1a2a276c46c87350172033c35183aa817334544ed828911b21cd44a5808f1d6a02e42c186f30f1e13e41098648817317443f28dce80f734544ed89d511b21334144807b0c2e02e44a5813d16ba2944017809110f20fec27a40b9851213341798e1716ba29443cc407b9a2a13344ed824d00ee27546e188d900f602e4385822d0cb502e626687770502448c04085f31da901ee68a84cd13b61ddc1409123049a01dc4cf828913aa370c70b8b5d0afa0f7c124865d207606a43e18213039e069a031c00500c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e42e388750f6228fc0a0850b0ad505662cd84e11a1902e630984d50eee0a0405c40738e6a01dc4b289a103163e4c10e849300e503fe68a80091f3600147ab905712f603fc4b8815912ea0014115c7e502a105664c18f0b168225c4466821d1db613543bb815912de16dc6228285091d05661bc87e5057a056431e866e843b1f94270859b0d163c6403f85d30bfa2fda105c76f1db503fe68a8983001225ec4ab8f571c3e25bc07f800503fb14cc26f8e8b018f3f443f280c681ff345400b800912f63e6c4c190571eae00144ba895703fa37c41f887e512ae387c4b788cd0a8e03fc49f801f22aa102452084f70b3616f478c41fd9c3e25bc5a08c1d0fca3c2c1fc88cd03fa1ddc07f893f1e8a078c334862b069a1e4207fc7e521c603fc0ac41fd89aa135c26c859b07463c6421f8aca83c71dd4143824d091e0ce41b98a4111120fbc1d1415187b220442d686e104ea012419991851fa1031e1ec8653009313248d883d8807f438c8e2815910223ed4370827520e900ae703851a802f345400489e30c2627c44b589811f3600142a8806f1682005c4f4830b1eca2a646ac87ad029219ba00bcd15130225ac4f190611be211ac39a8017134e1b14470860504fa26541c6802b09be14cc7458fd1123d00ae68a89e312d637c468a89c504fa26543f283f111c2139c2a381590a36007c1ef91551482106c67282e6802f345447080171ad6169a00ec5470d2613241168377102208d4117876d0e3e05b40a8400986ca002200bc347103d002668a864b000a0124004801713e2277434086c717e601dc73a879113520d4400e846508d23a647f68dd30e8e18d44b68773047e00fc7798269132e214c16388e710b605141c5401d9a2a27c403b89a91cea238c3408bf30b061b1c325824f003a25b4779899704fa00ac3e6873e80570ad445c8c950b9e314c388401d91c6062c6718dbf07e21dcc29e84bf16c6078a00bc017003a031c02481fd005601dc4cf402b800a166c270802a83fb34540638017039e007400487350092001427386810d8e2fcc8d08e750f220d4439886a508b611a46e987470c6a1bf4383870504c604cc0c288b710a6115c1a48137212a2fdc1058261072a1ed200bc01d000a031c27080090092139c2cd8d151cea1cd40c0801711b2267c34582951f5e06ac362878f0f221cc422d81fc802f34541f28e750e6a06043638bf31e1e1e44398845b08ca3a6439e895b0dfa005c14a81fd916e1bec22b8ec3045100760fe80c71a2a001434d81350b3613842ae801d0ada4194015c68b005507f668a8005018e166c0048735062a1384024902b0d1606ac36285471a2a25ac4ed80050aa2338c3b983f10e1a12fa0f5c99b1de62622098c6cd19f5031e00284e700920024098811b018e1a6c2a3801d129615744c681eb03cf137c0f341eb814626f208dc6810235079e2a484170a5904c668a80050012031c34d81cf0092192c00e89530aba265448b909503ce269c05182d51789031e00487350092001427383e50302031c08d8963133e236473a8c9b145604c43c7858b04ae223425a873d067a42542e3898d0f6217840a28edd137904c646c86c50d9a093c12b888d096a34c41a481371f5e247a08dce75193628ac3638bf31e1e162c15a825704f221644468875096a31546e9874703160afa063cd1513b600241f2804912d6418439a8181000a151c27380c70aa2338c53f87710ee618541f884bf0106046c28685831022084c1aa81fd10be11744138e94818f345447086c90d96181409887730eea09f428d8631132a0f842f0919b0ac5002600489eb03d6031a0d5c143213d00260638009035601220f3c37f17222c1431141ab843a06ac002859b09c201dc4d18ef3132209f46f7909500ee268c0f387910686192c6068552843b00142cd83fc83573454002859b0355031e0028009018e275c2cd822c83cf1b1400b40c7800a00242cd822d1a2a0014004859b09c20124273841f13d2237487e89670316248c74c80170d8a1e3c09f83f2802f247c7778faf0bae1da2004c017001208744eb4009802e00240f589ea803b001418b81e723060074063914b017a08ac5fb421d8d2a1c4c6044009843a012400b8009058a17341a940099246326c03b8009058a268c7798991048642541a983c30f1e162c12b83730b8a1eb437e880087871b4412b83730b8a36c21a9c64b065f09144e042c5800a0a9421d424589aa17047838af9049a36ac060421d9a2a27a400b8d1518d232b437e8f07138906ae1fe89e8802f001400b81ab1a2a275c16289da8357275c1e18004802f3454024800509ce005c4f888e312da12340c58c9b12463a6413c8875035631520f1c955010640820d5c3c313d5005e02480050356005c0f182c5083d078e325878f0b0601cc1168966836f1f94860804480e71e3c2c68f0f0b16248c15a8859108a093c12b818b1b7e06dc7c987710a7a4254561837300e6171474f40179a2a06ac02489e9093a25ac83085510c6a1dc43b9861507e212fc53f81e31a2a25ac00b81fc83c73454234845d0ac617046e589c4802f345424e896b000a08740f180171a2a0d4c4f441fd9a2a046c47082b5049e2144432837506aa01cc64e832f0f5e09140fe41319a2a238409f813083571b14024864b000a12b424c8009088206ac22284938da6) (q (ReplayFast.packedGroup 6 0x234422289990992135c1ed899a89af177444144c5843a12fe34f8140896f14ec26487e51e22181c0b980450de209c435b444188820872256c401093b3954866818d020a426a24cc5710de5124e3f286a104ee0e5c0a0448d843a11f63f2869f09921b6c0a086b702da175c13a86f30c19117636d87e50ba2373c35b82750de511166a5821c8403395401e8201073d050636d8140888309640bc8d7a886f161c2678b710d45077e0ef823a87bb0934144819f224629440e943db8b0e2ddc351439b85223b0210ec75d016d01ce1dd91c10d8a098451a807283eb0e34876407f80fe05cc659848c83a3016c38b8436831b0e345ed40b7800611041cc833f06de0c6413083b7000a02dc1d986c7031a07440fc879106a20e6c1da81f50b1608721cdc26106320ecc36383018f220d0c14e421d84ae3c1c622833c83f313845e241d18006098418c836f067e110405b847d076502de0018399000a1f940fc87b70b8202dc1ae801d0e261f9413b869517c61db41ed8cb2816f0dbc67087b1076a02dc0e841f980060dbc130800503f209241ae821d19f6000c18c836f066e07e4180879b07750c06001800506320dbc3f2833703f209241ae821d04c206341db8277238232cc086817306b611741ee8301076907e60018319066e184c1cc836f000a1b141cd84d5088a47043bb827d076a0e3424687e5102209d41ac81f8891b1f942a38f19099201fc83c91c519ca05cc7e8801f0a4640d2222c4d50c260dbc68c835c8737000c130836f000a166c010839a88830014001831904c2111422082e70a92123476187bf0f2112361d9836f04c211f6840835c88831114002800306de11047088260888b0014001844506dd117613e86130ca21dda222c31904c21b1c1d98077088308ac1ae443f852246a42bc901c8877345438d41f59a2a07d205fcd15017d10d668a855a885b3454322441b9a2a12da0e2cd150389101e68a90ea87fb345481e43ef9a2a3fc21f0cd151ec90f7e68a8782835b34540d643c39a2a1d2a1e0cd15209d0ec668a8434875f345484143779a2a15b21b0cd150b690c5668a831486a7345483e43479a2a3d5a199cd1521e50c2e68a881885cf34541e042d59a2a4192162cd15210d0afe68a902c850b345424e426f9a2a2382134cd151329098668a83b0847f34544a9423b9a2a26da11acd1513d108be68a89e2845b34544f841b39a2a27120accd1513b502e668a836f07360ec2020c6d306c1000e0ac89fb1a2a05640a5800313b625e400489d50172275c03b899f0726327c4de84d50fa6236473a8131193609e4002898d206e1ddc18e849b0166258c32a83af008105660018979001202e40028d1513aa275c4ee90f513b61eb42de8a9906f201dc4cf8159137a45440d8c4e10115056668a89d513ae0c444ee90f51532276c3d681490b7a0de403b899f1cea137c299808b0262326c515903b048e1dfc32f408b8b3605443b48455041e022a05cc75d01710546270859b08f904fe8e0865300e502e668a800313b625e403b80b9027e26f426a89dd0b8200244ea88d90f5a1c243858edb02ca258c0a8898d206e3114381877682a326f415e81b2827f34543f2800313b625e4002807702a2267a08dc7e5045902e60018979000a34542cd89db00ee267c010c4e1006a02e42fa8020817302e401a8e55193103ae64a81b1080d02e62d1826e8057093431d40038bda000a00bcd1504fa24cc4ca40039a2a002400284e70056005c1888f5715c602e4075800313d503ae30989230d8e2fcc7ef87911fda047c32887308007345405c807721d6031c270859b000617442f1847d041e0e3c22a808b852a03aa001cd1506222b8c3098435011631fc3ba800281170fe4491808a818f3454188807721d6248c09f40b99a2a139c1888ae300ee43ac49189df0d8e2fcc3c8811f01720fcc352845b1ba61bf445b84571d862f1a05cc9df13ca139c08d4017802e001405c822f1306056400b8005046a031c4e342358c2609dc3f284d50eee09f44cb8301031d08be00b8165005508b66f584368317062c0f6c34d21f5062e65e86770c262d041fc866908563b9a0acc02b001227940b28016808713248e080430d8a08ea015cd150012260400b80051a2a278c4f8802b0a66031c4f48f6510de03fe68987ac818f1f941ec8653238100ae68a89e30cee184c4f8806f11c2271401589e91eca21bc54c87ad02920202015c02b0173166c039c54718d241e47e8402b9a2a27142168f06802f03fc00b8009000a01cc4f2896d03162bfc4f58f9b00ee26a457184e70fca08740158151138d00ae0c58aff0c263be474c892309aa326c3bb824f005622d4535870e80e7345400284e700123e6c00b80ff15c601cc05c889712ce062c6f883f100ee43ac063843505aa14cc0ac859b0ba2178c31b847d041e0e3c22a80ea82b3345403b90eb12463e6c09fcae319360c1c2e38db0818f062c1fc892315c632a404540b99246277c4b28bf303163a6409f811b07e501ce00480730009022e309808b000501ce7cd8ae30fca01cc05c86131682031c2998923026e05b42ee86690c16326c2cd41418fca3f443b28767098207b205cc0730fca01dc0a889a080e73e6c571807700e6184c5a0814112b6257c05c821c82833e6c5718073031637c41f883f91246139c0ac8c9b060e) (ReplayFast.packedGroup 6 0x5342fb820081d339d4742828904ad031e0a48869113a0dc41c440839bfe108a02ec003000200fc02e88cd0bda25ec4c189711b7a2a6403687ad0706020c4ba85c906461cac4b9408380ba00042f68983119a25c4036805f0105017600080c700ba01dc58789a112b6266c0748c31130a04fe0d790550cc2058447340e9857a03a202ec0c70006000402e8325027e04c4618807718fe39d4587899b130a09e426a85fb0ec2077a09fc2bd018e0004074c9fb01d101760e780c7000204fc1928c31029619ec02e80e918fe01dc73a8b0f1352370c74d84370dfe245c0cb8466827f052c15e832501d319ec03b8e75161e266c4d48abf0dfe2a6409f87ac818f000406380771cea2c3c4d0895b01d2326c098825708c230c44c281af20aa122447389a9028a13740e544618262095c43482bd07ba113e33d86ff15321eb42e38445837e0e22074c077134219ec4ad850f029626a437f8a990f5a052402f8985035e245c22740c78002073c07480c7064a30c40988c7f00ee39d45878985086e12244d444378cf61bfc48b80bc818f00041928077018e0f764fd89a881d3073c287800101d20c9402ecc31029600fc33d8c7f00ee39d458789851352245c1f590950dfe157c02e80bc81d303a4192c077134103a60a5800100ee26a4063ca99015b0de48764001807e277c4be80010e42259c07480030642031c4a780ad138210e44c889fb13d6370c192820b0e163c1a192c03f1382277c4c889fb13d6370c1c682910e563fdc7a280bb15562f1c108835b23a9085e34585f717ed02ee1908239017619bc73840ad807e031c4a789df12fa000439080e912ce19fc46e80ad136610dc0a584e313d6305c4c8827d035e3a440cf88e722ba0dcc05484610a7102b6287803f018e253c4ef897d00021c844b3867f000603a446e80e70736264413e81af1a9e239c05380ad01522aec4f584dd033e14e41b6877110fe439a073c4df097d031e01f89df12fa000439080e9000623740ba80c71382039c4d98ff7086e052c4f583dd132216ec1ad8359189612ca073c03f1382277c4be896711ba07e453584d5042e264413e90550eee039c381421793f607cc4f540c7819e00fc4ef897d00021c844b3867f000603a446e850f0a7e3b2c4c8827d035e1ccc82a904111ce0de40538145018e26cc21b814b0ba227ac297819f22ba102419283730cba209412b87711cba163c27940c78a7e137c04c81b904a9000601f897d00020094179894f03ba00fc4be8001004a277c00289d700ee268c4fd838d13d6031c270808b0b7a36c2000c1cf007e25f44ef80771346124c22280c903ea00fc4be88dd129e000c30d899104fa0bbc80f827d0002134c268863903210006144808f16e213d43bb858f0002085a25fc59b22c912de2ef8ab6892700fc4be80771346000c46e8445019210dc246c3170a4a11ee625835b03e111163b080028887172c1c187b086830ad413c883f03222d8c1bd42ef869e1e44111872c853f06fc337413f8b9619bc12381bf0cb61dcc63f411b835e0942074c0771345034e2c38a33063902f612b85cf0b2a1d12041c03f12f625bc4be8d6712e101ce2a690cc807f01cc041802523020d0401f90d30cea0dba039c083004a0b84069836f007e0d1417783bb0926034c01f800506de020c1a282ef00e500fe041802505c200fc34f8555238a352c0ba814108fa02f421d80e90dde15d2069c083004a0b8406987630926020c0698763027e0012069c0cf01a610644668735007e352c4b986a308f900fe0028083004a1f9401f40d381060bcc39080d3129a020c390802505c2124c04182f30e42034c012894b0c2619dc179823f05c21f943908277072e106c14f86c51fa2046a069c7e504ee020c0128fcd0ab205d47da80d309821a84002854b1d721844018900e88831d0421b43db804a1934390439188263ed487640838eba020a160c245055f144c0d98975128e26ac2c38b70843b3b6c0d941df83be25ca0abc98500ee25ba072c4c90a76105c6568fa68107110404140d1811e13d45d98bc281070344041848d043a039422282610702161c1cc836f02ae2ddc1a24157a1c612fc0ab839117e9094e0c382ae81a3020c246821d01a2260c07289c7097e1acc26a822d09921a7c6a589b90b0e2e6c5b883f112aa03c42a790e281cb020c072848c81a3020c246821d01a2094c20c40e581ca0872068c7e501060c84246821d09921a7c6a583db04de08bc11d80e50366170436d81412382034409b8d8f0dfa19fc7418e0708120b04078858307e2471416240e5846603921edc21d01061234129c4bf04660e4410e82530f7e3ada129cd4b0fca26ac2e086db179a0342072c69f0fca12dc12980e5003e0354151847b1ca9039625b853b1a961a7c26487e508862c4c209843517ee09c407242a38fca438c0ba90ad0089094e25b853b1a961f94129827718d210d40b98eb901c9020e05c8083054608b2041c4c5091a020c466841912f625c4222897302b625d4119c16d0fca132426b415b8b0e2d7476d8dc304661e4a041c4c5091a08741ed8d4b00ee1f940b684c909ae06cc11d822f04de13a42c18b9916ee1b6c041823f238203442aa90e31b1e1bf40ad866101d20c0c13444e98fca05b426484d703661a7c11d91c5047e1b6c53e8ae487b705b43f287351c4a))) (q (ReplayFast.packedGroup 6 0xc8415e8291017619bc03a873a80972a643d6814906f2000c4ba804b12ae01344b7819f0cc9013614881050de616746ff857080972a641bc87ad0b7a25d4271808b12e63a140a488cd0006073c246893f009625bc0cf855f154e2d0410f87711e2e02f2025c291087e020c082402b80ba0c8400080d30096236c4df807109aa00ac4f287d313f6263c13e809112ca1a1c3998777026231fc12b80dd016a01342df80f4809b236c05a82c310d620b413c84d5020601341c58b3f016603ec092856a8207236c12b89650d0e03d205ac5c3016a341206ec6fd121d02460258003005627944fd80710ec226c4766894d062e02fa015c07101a6012c4df85c10f5a01c4069804b137e13540008707026239d464d802a80e3034c02589bf0006000412f8071131e037404889650e66245c55f8c451a3a1b345ae878f1362160c39140918002000c0258071131e037412f80d3137e017404887ad0b96172448b81031cea347206ec28901b9040e0018b5d01bb1cac4d8409184fa26fc246894d101628e2038c04b04be01740a580d3137e0c84000803f057a0e346b2807112ca1a1c3d68abf0f5e172c337823d04721cfc03ac6c5084610c45fb8455020e4332038c00300ba012c12f838d1aca034c4df80010f5a16f42e585c900ea39d40388289036226c203ac45b093901c60e7825f071a359446d82c304ae20d442a888d02c6077400384b5129a04cc06e8743011e1b1457489b08097034c02e83210006186c000867b1cea02440988c9b0272077c5ab824f04f205845b4820109aa381c166831d0eee012c0388075093617b4658407596ae09e416682c3103a0ad441f825710d225640c88197068202cc03a8ac280e32d5c13c82cd0586207415a883f04ae21a4190861b039e06440cb834105560324038807502062502100c3210272080203ac0750daa0e2a0b0c09100ba034c0008321027208040ef8c9b026239d412b868302c217b44cb896d016a2f4a0b0c00100ba058400142018bda271a0efc3210272326c33d81311cea0e344fd89c711c6095c127827916d2077c4b68d651c0e0dec02588e30cf629ac07ac37304ca0fda025c4d50096170c07a8e2883bf326c73a867b0262000c4fd88e304ae186c0e781611c0e0d040ee895482c31bf434185c303fe1d840644139993604c473a86ff1532454451587ad0292235412b886906e6245c22740918002034c02e83210296058409c896d138e238c048899717a609f433080b5040a4152048c14b0272238c06989c7000239d433d805d0006186c1c6872b13720a24742802f10f23594703809107f6108209cc1610002034c02e83210006186c37f8a990f5a0de42de8139057a09f454281b1040219840ef89aa82731bfc190861b0272080410d8281964e235210dc6ff0f5a052433d82c7051231fc4d587730502370c703821a858f1bfc3d681491cea0944074825713561b346e1873b0cdd094637f87ad029221a422242019cea19ec4ae88cb12be0a247428e07032d05860a580011cea034c02e80030c36073c0b089c711c608044cb90410e5626e474291230c2e065a100c14b0002000c02e80d302c2238c4e381cf1cea19ec30d838d0e5626e47428d651c0e43a40cbc2b504f220fc166809103220aaa0b0c1cf1cea19ec37f8a9902c209f40cf9041150a02f43668e850f1e1a9439e41618dfe1eb40e78e750cf60c8409c80c90e8203a442a80c70266172487483f682731bfc3d685bd06f206c2069c05d0002058409c829f01a6263c4f2827d026228ac63f8e75122e425468e40d380ba0a7c09c81610a1e0c84000867b026239d464d80d3032e25b45e988e3132e06bc12b827d058e21a443e8145071608140268250832f326c73a81310dfe28ac3d685c7032e09f40cf8a850d71065e467819681a7326c73a8131053e000c10088e3132e09e413e876101a626e214fc393193d08060e78c9b1cea19ec09883210dfe2a6451587ad0b8e0804467829e840339d410042998a66137c0ba831719aa026209cc1610a1e0174000803f0296138c2e8813911b6263c4f2829912ca1ccc48b9041212a1a641bc808b13623a140748d1d067a165424389ff0d8a10c422a90b486e30d64555429982c204e44c7827d0296279446d80030002073c14c80e7129a19c44d8808f06a203a43fd883121923a2214cc05d091a000a09cc5d109c601740a581610642000433d8e7505320dc4471896d132e2f4c0d7827d20aa4104053814506f208140458bbf0cbe26e430b84091d0a03a4297824f106214fc1ba8139010a25521b8c67b0a1e0c8437f8a990f5a0de40ef83710711077e54c867b0dfe1eb40a48e751d0a0a240ef827d070a2a142af915f086d0e260a490b7130e45741c2855e86e31744271808a8533000473a805d02960584001861b039e0dc447189972082123407389551372407c742829886e3073c73a850f06421bfc54c87ad01ce0324742828903be080613e8a85086d077e46780e9018d058602e800300023b2c0b0894d03be3b341cd89b083bf3b2c4a689fb13ca236c07389b1011e0a2407488312192035c053853b0a55058602e8ecb13f60af419080011cea058464d8131039625541cd8ecd1371072e37f8a9909ba1eb42e3866f048e111c3b98a85032f093c42d844e82c3114c02e41058ba2138c2bd81050bc6) (q (ReplayFast.packedGroup 6 0xfc00780010116006c05fcdd5007e10cc0c0895b1cea1a1c4688009013e413405dc289063d006e181812e801f022c05d800f130625d449f80010012073c0c9896f007e25f448b8abf188a0d2441787f90162027c00d897301b643a4864400f81760004004800f00ee26a4779814e801f02ec00080090116027c00740bd9382253c0518990801f0004004800f017a192c15785130a12170405f82c101922be4074827a817b0af40e183351de2029c03b8edd03d5003e0008009032602f40e7809f0a1239d405f80c901d23a141448831000e432480d8941001e251a05fc07702ae2664823900302a902f600080090d1e00fc46e89c1129e01dc4d18ef3132209f4058909500d6090c64982ef11ce06a40f787ad0b920dcc12b8b5d03f226ca05dc00102de0022059d0e903b1022e01f80010116009405987210ec6260c765863f07de25c2059ca4b0001022e00080090116024404180b3119a260c056801f00da25c429d868d1c362c4c7d782111caa0a548ce40b3810602440458089000200240a78001001200144a08ecd013e261a056ccad0001001613e8c7f1cea2d5c0024091800202440044005922e4254002408b807e25f4041808b129e3b344d984df00ee2f144d1408b807e022404180010012033c04f808a81233c747d78e1a8117165c4d94089800218fc00440858002027c0044083826a0002040c83121921eb43d880d7028a0cf203acc951c8101c60d9864b013e08ec2168e2b2245013622089b280570bc40004017800200fc26a8600801f245c1ce4005945604c435c4003835e19843bb87010bfe0b2a000c001045e00140078d8f002e000c4fd829f04d206bc1b04003802e00040078d8f007e08d41178419000a08fc33d826f07c208b43d687af029200ac13480030366454455f807080570bcc13e81af22b2457411388e680070004116803f046a08bc20c8005047e0bcc1f087af0cf61eb40a480170642003c6c78003057a00ac26e866f1cfe1cec123839b03b6119c111823b0d86072a015c22d07c21ebc1bc804c802f00040078d8f007e08bc20c8005047e0afc24481b313f610e4134400f807e000411a822f0832001411f82f30cf6003c190802b036601d40a587d313f613546ca801704d20ddc3bb82050162195463640758002001411f802b0366003c01f8235045e1064179867b04de0f8411681ad0f5a454455f814900e209a4058824318da19540404071845a08d4117867b00e100ae00781cf007e000411a822f0832001411f82f3000619ec137850f053e0f8411687ad0f5e0524015826904fa090c03a80e709ba353c1b98349074620bc0428619022e432203ac2690f5e106411f82f30f5a0524001861b007e08d4137823b0786290c2c282210abe0644553883d10ae020a015c29f011608b2007c001045e1064002823f1c4a09fc007814b091206cc26a89fb0eee09a41b080b11c59003e000803f07c208b43d7808b05a9001601f8001046a08bc20c826f000a1c846c7800f064200ac3e989fb053e005c134813f036500ae007803f000208d420c80050e42363c117867b04de0f8411687ad0f5e16f40a4802b0366170455f866100e209a2015c53f1d9609a40d78c8b11cd003e01f8001046a10640028d8f045e09bc71282bf04fe0ea4134905506fa12240d982df0a290016002800f000a00ac01f800107c208b403a81b30f5a17042464075800208b401f83e1000a00ac0678235045e1064137850f093e00941348a990f5a09f41bc8149070a01d411d848d1a9e28ac36187490eae02247358221055101d629f84df03720a62002c001007e08d4002841900060f6c0d9802b004a0c5c11789fb045a454403a402b800238940158091045a003e4fd800e81230004712802b007e08d411781dd05aa2a62015c001005606cc18b8175000a000c01280910fa62dbc5ea8273096d024611781590c26106413f803f046a0f84116877700bb08bc33d83af0a221eb2015c03f000208d4117849f004a09a40018d67045a003e18b8761017d0006015800f004a25ec39082f3129a0774015800f004a00044ea86c7060200ac192897a805700ac00780010cf617b401f898300ba02444ba8dbd004a2d0c3af85cb0b9201c43d74091804a0e3476590ed0ec5017601585ed007e0d1c0008983001e25c402e80ad0ec602443af80b2816b13942b280f906e902ce2f6803f01660d1a048c975119a02444b940b389c2166c70240ad92ea233401281dd0ec21df4048cdc31686172c191405d805600042f68983119a01b401585ed007e260c6de800f004a01743b1808b815a1eba025c53b0722149a015c00f0e4200ac00781f5004900ae007802b004a01dc1ee402b801e0094025802a8107087c099874480571ea401f802a80eb13842cd8f3d042d017627185d11b2d012e39081dd083500ae03b8ca0801f000401f805d005623342f6848112f6260c6de8a990f5a052400781f7026228ac025896f033e0dcc1b6850b10ce3d0403a8257177e163430b8793089604442b44075833e0d244458853026204cc6a0404b945604c454c8321057a3b2c1cd866f127e25cc39d84cf0b0e3ad43678f1709e2021c2f7400f805625ec00085ed13062a6401f84811b7a1eb40a488cd00ba012c2e48e0700e225bc0cf837306da0e8c00784d901660b5c3bb407186f2) (ReplayFast.packedGroup 6 0x1c600084df0a66141c20380498fca32cc7e88048805b14cc26f850f0b3600b456c406b832a0002033c00104ee0c3429984df1d2e297c26385ad024e06540b687ed201e3a84077404f8002137c2998507042a00ec1e7404d97e61b1c2c18304807f062c26e898d05062e4403c8d4f03f500be0368001005e062c19689d6805f000419689de805b174474590010af500960898c4e802f2f240004009852e0002002c6f30af500060028365007e0024012800505c200040d38005001215740124005801200944fd8004801f0d6465740098bda000419f8261001e00241cc85c1002e0e0401687ac802f02dc04f80048013000419f8005016e005c004402d8dfa07fa00bc68d082e2c74033866d0dfa100472a81e91541003e05b80050012003c72a847b084606ac76184990675001601f8001067e0ecc19b801707324544002400f8dca1154795400580020dbc01f83b3067e00141c0801704920d741cc83370dfe0b9c1db8261001e0eec33e802b093a0ed414487af070e390c0748abf01e900ae2ce802a801f003c37984a300571b942d44017807e00041d98337001200141c082e706de00ac00b802d0769005e19f86ff076e005c130402d807e0e345e38aab17ea42141ad810a8057006c01585f50afd00ae1b8801a802f005c2e285c7199203a41b9401b89c61744379814d0199005e5a1833e8013000405c4005800200141cc8001066e00fc173833f076645443954005800200fc1738337067e14cc26f80050372006c01f83b30dfe002400b8810803700fc00083b3066e137c1738533000a06e419f86ff0132005e3d7837904a9003e373853080131be471090ca800b000401f82e70ec20efa000c00506ca0002002c001000a10641788005045a00fc11a8419000200240078d8f030200ac00b8269010a08ec1e081b322462afc84a891706da21fc3258e2b170a1a1c0d9827d005e2afc84a891706da21fc1b98861069209bc3258071003600b489c846306aa1cf43a38eff0f5604aa017ce391b05006e1e2826704ad005e01f8005046a08b40078d8f005606cc55f841903020afc0008009057a0e3400b83c1049a006c16283f10d0e1a3401787071cfe1ebc39f82470d8a35240ed402f8cde35943d74017807e001400782bf052208d4116802b03662afc20c80170d2d00ae01f8005046a003c6c7822d083209bc044826904fa425448b80850476020c51584cf012208fc1e18e17030e1b0c1f18756801f00040048005045a00fc11a864b039e064c13480ad0366003c11d84a9114a245c027884502de06d41b0400f813e0002002c001000a003c1788982801f0014012808b007e003c466897d12ea00ac3b1802f12e63a140818ba71d6e01b4167402f8002027c4bc8763119a000401282e1005e04bc4b8402f80020b84012802f007e32f42ea858d0b160a4c16c848708563b6a017c59b05260b642e984bd0c5900ae2ae8000801f00ac002400787063b9a002c08b007e00040048005000e260c4f5895511c6271c03b89a9010a0f444dc80e9011e0a244188ef702c6035c0a780a7071a3132003c00f00020024045803f000e23344be897512ae1a1c04f868d12e643a418f8e43124e1fa2003c005001e0004004808b007e02fc003809f055e144c0268af900d60a4400b40078002022c0078005017e0024042802f000e01cc035cabf1cea232434680bb04fa425448b8373069203a4417894512ba05ec5c1806b19261a1c0d490c903de036c0ea83f680e700fc4648009128e26244af8329135609f484a8917208203a4047901f1d0a1a341b98081085e03443628a68800f00fc01781810002002415e80c71cea232434684ad019601cc343893d12ba03a45ae8831000e432480d407381a601ca065c3511952032c3c84073957e01cc38381be80e70e3414882bd0cde0dcc3d782570dfa116c48f822900e5034e09b85cb179a3de2063c03f119206044a389ab01d2023c14488310102432406380d70f5e051c19e402f807e232400089c1129e259c7fb89b301ba023c5ae8f1713220e3401782571062432406b80a7189900be1a78252800b022c0738005130625d42e087ad0dfa07fc0428972800b039c045803f000a27ac47189c709aa01dc0988e75193600bc1618889105a02144dc85871d6a3adc5cd8e9505360f8c22585bf0b490016073800f0002002404580fb01a6027c73a8b57000a02ea07dc00f00020024045803f21fa006c4c8809f01b9039e07389830116003c07d4103807e25f455f88cd0002006c4b8844306461de44b940fb807e25f44ab868712ea23340008009013e1d3c4b98b5d21d20c7c73b86cf12e20b9400d896e81cf05d400080e700ee26a400d8997007e27ac007896d0d0e410413e8e7500ee26a404589c711c60004004809f137203a412e80fb06e6325407a40fb8116271c1e8803f13d6003c4b686870002121c50e83091d86029c36281ab0bae057a073c0e701a6003c00080090116027c73a8b57017609f484a8917017e03ec55f837301d225743438c7f04ae116c3668e550f1e119439e86fd123e07c462540fb807e245c84a832913561a640748379067a165439e86c506e212ca05fc03f017d02ee4c48959130e1a1c05d40e781a6003c045803f21fa26440fc80dd84fa00fc4e088dd1fee26cc09e9123095229446f781d281a7)))) (q (q (ReplayFast.packedGroup 6 0x8b4712802f09aa170476d8f070a8e1ddc1f0832d02a600fe2c1807e805f00b400b8159045e19dc1168613168238948a681b308860db4137803f07c208d4703805d01b21dda012c0f70001005e000802d005e005c4ee899f137a263474380131295005e017802513ca26a44cb861305061ddc2658016804b00bc016802500e20094027802f005a184c33b8ae3217e3c2c0c5807c804b013c017802d004a236c4d0898f137e26c4254828306fe109435e4025809e00bc01686130cee2b8c85f8f0b168201f402184430cd20d3473e8793004a261a03ec99b130a400c4cc84a90335013e017802d0096013c038c9a1131e36ec4df404f800200b4017804b0cee2b8c0c584071336261417d85c117c2250a025c00109c22f22021c049131100be000802d05f2010c4ea89dd133e26f446c802f135e056c2668dc31cfa453422181d90646084c1a589d70de61e4437a86c50096444c01e8fb50ba62b7a025c7e50de6115435d84eb1fa100be0168043133e012c00089dd13aa26f42a385c105f20a2c67e88d90f5a00bc37e90f519661f9437a846f00e1012e0168043137a267c4ee89d509c2166c8a68dc308860ce444c807d009e012c4eb40738a8e0cb2027c0010b3613845a185bd02a211548058f7c8097000427382f9010a444c3c7879108b60d342c9404380020be401680430096236c4f289bf009e26c45ae84cd15f232f473e8443085607641918edb0f6208e44ef85bd0fca1bd407b86070c1a2b7c0b6842917ed013e02789bf11b601b4122404f80020be41458cfd09c2013c7cd805380e637e2027c00109ce236c65e803f13be2fcc363879106861cc47a784692085012e0048043005a184c33b8ae3217e013c4e3804b07a226e43bb90e51cfa0a1c127858114ea0bac5b4859f01061132025c001005a013c02589eb0d8e2bfc02987908097000417c828b19fa1f9437a8cb3010e0e5c025408784ee09d4038c81100fd00fe00084e10b3617dc7da82f9051633f46599113000213842d1803e809f19dc30990bf15c6010c01688971e1601c4027830b07623fdc73e81d8809f00041fc818b009e0be404087e50dea09d407b80871cfa0004309867707f242fc127852905c5021e0c5867707f2184c85f804f0d8a2d0478589ab088619a41b9810d069a212c01e879308aa044c24283f103c637b2038c0010cee2b8c0c583f90c2642fc0278b411e160be4270859b1b4e01f404283b107be110c334834d0f26047408c80d7014e02ac03882dc810b0004270859b0bee0be4040911304e211545fb85d702a101f61bc8fb50f6216f413640718352123c61d4043805a101c4d088d1133626a43098677217e3c2c80b8043200602cc4cc404380020be414582bd19fa32cc17d8943041613842cd85f71f6a444c01fc4550cc6441415b402d807e010c016850f045e38941168159047609a430982830eee133c024403f8086143c03889d513ba267c46c898d007e01261bf828300923382038c043005a02144f289b911c626a44cb861300fa0a0c36389eb0eee133c0384085808600b4287808511b626844d88047197a020c03686a2808f26844c7837f0506011c024cdef160a0122042c043005a143c3098677112e0fe45718f0b168202140c58087011213bc1bf8352811319dc57183f9031601c40274087930e3b641418e9b0d31021600486130cee42fc571802d080e266403b80710f1e1e442c8856080ef002475b83c91d6901c600085d10fca14ec264823307b2183c03b83cd01ed012674d855e80870124016823b1c4a00040ac822f045a010c1f08baf1fc5010e00082f9045e056430986771682453413780d50a7608cc02f886d099e001c258804306e6007c8aa83f10c623e3480a822304ad0126000802d0a1e021c02489d513ba267c46c89af229a01c44eb90f500da2a643d68379070612ac77d407193aa45340388ba700bd01c64ea80711d6e137426780070b0e0d341a584f108d640ea024c02d0092268404289e4810f000417c828b06223e6c06a81e4810b26c446d8cbd010a277c036805e810b000446d82f901aa253402f8083899e161c75a80870119012600082f9005a184c33b8ae3217e01244dc89a900fa1b1c4f5807101aa133c2c389550eee0a1c046408180021bd43f282f9072e01da03ec6130cee43943c78587009d01de362804b9fa21daa024c67715c600b4024804b0316017a038c00105f21f9407b83d88097000417c840712b6035416d8aad003e030c0c28df107e214ec4369154809319dc57180490316012a027c6770c2642fc3c787911f1a0d3439883f50b3e093a024c165080d00b60278f9b005a08bc712822d02b2363c024826905aa4362024c53303fa08b411783e101fe2cb2016c04f1f362b8c016804913ca265c4d489dd12da16cc1418613035e28dc07582cb177e1ddc1be849707d201f437b4049805a013c7cd8ae30a1e0124038806d000e00fc4c780470506284c2e28def018101c6203823300e10126000853309be143c2cd85d115b205342bd80e1051e40040cc82071bc900b626f8533005a27944ee804d03fa27aa016c001005a14cc26f8e8b009e3e6c571850700e201b403b804913bd01de0008f9b15c601b426f85330a0e062c4eb87e50dea01dc1bc8fb50f5e176437e80fd0c1d01de00089d705f2444c039c03b0429) (q (ReplayFast.packedGroup 6 0x1a1c55f832312b902263aa89a2808723243c7808b0086268c4cc89851336400c2c782e480f3022400040558002012c03886c5011601e400a87910f1e232408f80b7019a0d2c02189c713ba27ac1e889b912aa265c02a80b18612163c058828304ae097436a8372816f04d40014079800201c400186c505f21e441a18079015b04d404a407980020be4145878b056501d64dc80b7133101c6038808b0006192c061807501ae232403c8513018202b489e83f101b63b8c4dc40db80da036a056c08b1192033403680e080f300040458003082e01e408a800301b22d1405640d993323d0c5d340d780ea030c038808b0006027c06b801f01b20374070c8e31352271c4ee89eb12aa265c26a8bf3026202c41418be10a3a163436a82c91cee11da06ec0bd01b602b403682ff1a6d036e4a189850146266a06cc0010a8e105c5cf84df239e148c0228507042a1164394820281af0004001828f00021a6c6fc85ad07fe130c0358485037a3f1c60440d18a8e079a03ac001000601d403cc68d00f101d603880030096022c46480c301a2107c09a80cd0086271c4ee89eb07a226e44aa89970d8e008c73b83091e2e1074141825700ea0caa021c0430886034c55f8323130e3a1c4a240d3929e3a1c4c840d1800201c4025828f00020c34065800301a2377437940d18ade227c00040cd811626a44d189991e8626144cd899f20062d74874868105c9032e00081952349031e27085a30add030e03880ba8183092c4f540bf8002050c7da81c91df502ee000800305f202e62f0809480e300040018013061e0a2c61b82d9015601c205bc06d136501c602d8003019e022c11b8faf16120a040a18071016e1e3c2c389b900da266205bcf430d8e01b44ee40ab80020c3c14582d9082a30dc1d0854481370004408809b0079022e00183650006022c05540b5800231a4375875281571f9400e87130f6e00cc3628cb30f1e05cc2c1858722f226e44cc8db3130d024634980e4803b00042f3801c81171e9c001408985f2122a038c2810d4626ca017c0011332266c2c38eb70ffe2e62001c5ed000500a606f8000802f00040138014800b1a8c4a240038002005c001822f045a00a404483e1046a001454c87ad05aa170417c809103650016001822f01120012014c003045a08bc00b8029046a2a6416a802d800200ac0164005846a08b400b8a9901660b52001c017000a279447189a9015601c44f581311cee000c4dc8587099e17e475b8e7d16d20d0c13c807d132e0a0c6a7831d01f202d42488448800727944f588e30ec225b40598997050600bc4e384d5000500be017800080e3000400288e313ca005c594896d00e2265c3f2808b138e198437e83b8815700144d488e313ca005c01489eb0cf639dc055899705061cac4dc8e7d1d0a17e412b80b7138e09743418602816f00a400289a913ca27ac00b80ab0e5626e473e88e31cee3a1413c85f9132e0a0c30d800110ea238c310895508be1ddc30b83fb08220dea016c19d200d00a623e8016800b00b40028089005202dc056837f03c102de0148089000a00b400b80b3050201b44ef89c102b626ca059c00105f20a2c67e80a98f02000420286e5066100a60448017005202362ce8039015100a6000802d000a022405580170e5602346488028811b010c140808d0886229419189df1322387c4b340ab8002005c17c872b01560dac6238b788157000400b80890f021674054c45500b2312c218405980b2174c08484708113000400b869f0db601e60ce864080e3011c00b405d80021f9417c803902e6168488986dd1f69012661b8fd0808f000417c869f0f11009e00082f90d3e0a2c3554005805a005c0028673004e011c12d84830b0e01240568a1317221e3c39b864f13bd01262138000808f022c00b4027800a143c016807100be0124023867b13210016287802d00ba0014003808901560fac2e280ad0506284c6f78d3700f237dc1a4836d004e02a42fc831d018102b6467806d132102ae00b805d0133000417c809196f2023e5a7800081130004002805d005a005c59480870112023473e85871d6e2e9c267834b0e6a186c464864909e102364d88ed915e5022e34f82330281022639a850f019e01e446786a3130d021e00082f901aa2de2002c00100ba143c016801709c61744024807100be0fac02388cf1322261c8a686ff153239dc7428e7d04ae10ac250848714d21d1436282630862115464886910eb23834002407188ba005a02ec001002e00be26f85330a0e3e7c01d8001080614d4017820c805b002400b8071005a266c043899916ba01745d382cf1d6d01764cd8071010e400c4cc824d21d22d7446889a108fa268c54c805d03a6095c48b8250810f266c4d0872b22a2352c4d140718002268433f867b12b62ca44d1402d91a200b44cc8071010b161c75b8ba7099e089403b846b09e101f6000857308d901c600b89a108ba268c37f8a990f5a0524000850f00be00ac4c28c91033e00a42af915f12b500b6000801709be14cc2838f9f005a000202ec6ff1e8100be86f875a805b100c6bc4017805a005c1178e25045a05640d98613005e09a414191630eed00be00b8159045e184c01681b3045a3894137802f04760f04027c7770cee184c80b8287049a3ddc8a6856703c500be000801702b208bc309802d0366) (ReplayFast.packedGroup 6 0xb8401782d909761a3420a840101e1013e2ce85d308a211c201bd0011eea0ab2017c007004e0044002802f137201f4046402f8002001c0138011011e0a2c002800305c200dc140808d00da00ba01bc007004e0044067800511ba26cc351808c804f00041458781006e42f2003c0110086001400182e1000e035c0138cf901ce021c056800501b202dc5d38cbd14ce1b1c04186a2800f0004009800100060b84027800500220a2c16c8007045a27744dc89eb0d8e2e9c02c40078002013c00182e105160b64243808f0c96033c0028011000e389411d82350366302c22180590b82024a02cc0bf08ae02a41fe833300b1001e000804f00060b8414582d9090e023c067800500220a0402d80d900ea001c351405b8002013c00182e105160b6402d81750aaa12f404840a98e4e115c451400783da302c003832306e626bc02080c68123034c30485830f1e1b1405f404f8002004402180050006101c02786210761013e185841f164e1334027822d13ca25b44ee89eb1cfa2bfc3098c1d0d8e075c53a841d0e8d013e266809102b2013c11740919cfa0242008c0010086000c170801119f20a2c67e80a90086000c0088cf901ae001417080b9010f009c84682f50349004600880008087001400181cf008602ac0438029232a01a403580532326030c81886c717e61a043c885910b1e0d2c8d08c0b0b9e095c39f8747111a1c1425a40c7997a1e3c0f6858b04ad021e00080ab0086001400184e70796021c8ca80692062014c8c986c70d022fcc3c8834d06963c3c03683f308b60f3a055c55d0087011c02140538156000a021c00100a6001400180df0085021e189800080a7000c170802900a6021a027c613009d02461888ae3114a110c19189df0122275a043c00105160332029c00100060a2c170816b19fa014a040c0010d6a031c1e7404780021a9c3e4404386a60bb41ef40058002011c0018043008e0014001802900d20a9464780b480d309a4176823e808f1e9c00240279b1e0bd411f40179fa232cc3b54005800a000c00b823f05ea363c17682a104d1005e0028e2500060b8400080cf045e09bc009802702b2184c17d862121c6471406e823b03660f042de8583081600243bb8b9904d60a1c07940058002000c0348043000601a400b80d7003e02040438735008e3e6c0538ae3000a0bd44b289630316256a053c001014e20442d68199200d029e00087e51e3233942918c91201611b200bc0010102021c17d81750fca000c1708ac5002e47142de858301d6279447189a9138e27744dc840b01de029c22d879706961502053c00102ea10d404b82ad014e3412077d1c50b0605d43f28ac50b7a1b4c368854081d747142c181750fca2b142de80030f1e0b8436280e908ea2edc3d640e980020bec6489113086a3ed404b91ad02f20aea040c00100d2000c021800305c21de4072808081cf258c17a894a81cb000406e805d05161f94138827501a61bcc01e91790dd20f1c5fb8451237211c2040c7e500060b8404083970f1e1e442c1834307aa0e547da80d302e1037600086f50fca05d47eb80d30c1a16743798c9104ea0b42069c5d30a8501a606982770fca000c17080dd232a155c26486ad00d103864a682ed131d037600080d3002501ce039800081a709dc00182e10fca063a034c791068601a2043c0010006034c02180d300060b840fe808701b70004047801f03fa14ec119886d22aa2d2429d87e51b9e1fb40228fb51c45035e4b682f512a901a63b6806907a9034e00182e101a6035c8ca87e518d2470437e87ad0f5e16f41bc812d1b9d01ae4c382ed1289019e00082770fca14cc035806701de40e458d816d05ee0f3a06bc0010a7e05d47e6862701ae05741d68c91098e34fc32140d780021ac431340d38002000c170828b03fa023c066c1e5000102ae4a182ed1309024665e83068087004c67c400380860d9400140438086000c1168e25012200041348015047e3a1c0d98417168902460018079008608b47128003012202ac13482d514262e4476d86fd035217c40d940ab8002000c0488043045a17840d991691db502460218091046a05641168e2504de03340558268819b010c0488e250006000411a8159045a1de41458c0b062a192c17c813503662afc221833906e6220406680a7167103361e081b3047609bc76a84a51c563b5a062c379162902460008043045a000c3db87a7002a0b54048821c803b1f9400e40c387960002060c00109c62f2203eceb7068601f205ec0bd13d502ee1988000816f234c03a40b195264682055c2830849022e14780008113052c3468725196e24ac333817d082a06ea03cc0010d1a07240ce892b199a060a038c32f13d5010e0018365008501561b38000807700ec6fc40438002022c00180710d8a010c02a809f00f2005405540798006015404f804300e21b14045863f050202243c740558002010c03886c50116015400a807901571e3c46480898b0e01d203cc00100aa005402180710d8a022c00186b5083e03148d080e101b602f202ac003011601c402186c50aba107c3c78587234201d405580ba8087000402580710d8a022c00180550d1a0f2c62586e70dca0a3c08690bd0f221e3c46480790bca010c4d489c712da27ac1e889b912aa265c1a586870161010e464808b00860ca4044844301a6))) (q (q (ReplayFast.packedGroup 6 0x1420f83e5001233e4005404181a6001c20f800d000a007c00180410095010e04f800c805f0194001400d801a00240178042801b010c003867304b60032005c0051192001c00180110b0e1a8c7308eb7174e002c23586250b71010e0038f9b06220084001403f8002000a00ac00500ae01b2003c007007e0052000c2590d121b6c389817d00021aec3358cb7064d00fe00180830422071c0498bf7006a29148658123015500be0118002802b000c00380150047020c03281cc802b0134003800500060e6c00a86e51caa01b404182d31555005602f8189017611cc795400d800601940268014800f00fc003400b899e0ef2003c00b000600d4003822d000a08fc00680770036002413480a3036601148a788372195006e03b803700c6000410b8dff0de602a4761400b800e08bc00d800702b208bc309822d001a08ec1378003064208d40e283e1035a19640a48495164a01bc005866e8037000c003822d001a001411f8011001209a4051801b036500863f28077006a00a402d401b800e003400187e5001209a411d801102b2184c26e80cf021e160c1ec4009800600d4004400d801a0d94003822d001a0374002823f000600dc00d400d800600d4011800702b208bc309800d00060f8405c8d8f015a3564134401b805e3b0413480a3036500360038003015a09a4002804b0eba08b411f80a3045606ca003c003000e006c006814b014a1c941fe8bc706360e9c085400d8eba001a004c00500063f040c68057014205e401d400780860084004800700d600344dc89af019a26ca035c003003601dc00086c50f1e160c10b8063806a08448658aab0aee1e54761404d800600d4002805713e5010e002801b0012000c0648029001a032c001807700021b143c78583042d002627380210036192c0028003006e0c8476080dd01a6010c0178cf900121e3c4b688e312aa271c4f5858d0b1613543c883091b2a01f411082191e8100be00180371d82001410881c9012a068409d802f073d0026010801b0c96001400380bd001203644a54009800a33e4004806312b1010e010801b0c960014001832120de01c4363894b137a28ac0518f070e0e082a020c7130a8e12e408040218036008439a864b00060104008800d137209144d540419b96006a010c003006a006c01b8713123e1b14659878f00a6160c021802102ee3e44080403f807e000a00dc003003600fe01a802387262aaa00dc03f0036008c006830a8047006c002803f07be000c0698321015a0d4c5718023076202f40518d9512da279433081af040a0482011c03f09be14cc01189dd13ca01344f54023807e006c0698003015a2b8c29984df0a1e0d4c273802313be259400489d48047033c26e819f06722204011896321ea046a011c33911020dcc309889701ae259c02081af0b1a30ec3c9840f0222136c1f38568803700fc00d83b101a6037418590e9099a2b8c001832100d625b44ee89e520de3074011807d0f2101ae01f80dd00360ec40018077006a01ac2c182171556432c1bc85770f0e1eba06ec1f90005006e001803700ee178c2c1878f0d8a006c007820906d100fe01f80dd01be00140018321001a25144dc89af0dae26c44d5901700de028c10540dd80061f9403b82331fa204a45fb403f81a6000c06e80e11fa200fc3c786c5123d0386108809281bf004400140dd8456000a056c035053901ae18590e915c6000c190878f0f2644e4035400d8b0e00343c7405b80b609dc2c481731966074203bc38f041e02b2006c4cf0b0e000c190879309e20894006846b00ed03664de80a31319035e3c785830b55034e05c8002819f171c1c387b0819b00244ae40a58e4a247a004c0090755018e00480628003029400040c7854e0002062c6f50001030e17e8000817f0bec00040b98482000205bc715000102c66bc8000815b1f1400040ab8d22000204ec0e30001025e7df80008127059c00040918a0a0002047c5eb000102362a28000810f44dc00040839f96000203ec0090ac101d685e800080db2de4000406b801214da034ccfd00010196642800080b72abc000405785f20002029c09d0001014604b8000809f0a2c00040438572000201dc2bb000100de1468000806b0d5c000402f85620002014c30d0001009e1878000802b00040e68fca8027257434289ae8023000401a821121960d7c36f80ec800b0004001800500520044000830f06ae052c56083930f8a05e403282bb07a6025c0b4810a80230bf4009400781622372002c0010006015c1ab829d0025000e0028007000600444fd8cf88023000400a8001000e07040024007800200140a58003000e0044014806900d6133c2c38027034613c41f8880d0f1d009e0018029000e40c4002814b00d20044035858717e61d748c940118ec200141b280070006009c188802901c201a402991932062184c363802f006e000c034800502960b844c484d51512004201bc0050296000c17682831a52251a017c001000a137c3e985330bb6224c283803b08f1009e3ae8004802300043c880510c5d001e4fd80058002000c1708011000e2de400080130002001c008800305c20a2c0138039005e08b411d800505b230dc0ba863f006e06cc02785c10f6203145d14005800a00bc1168007004e023c0d981c50b820232017c001000e009c14580430006) (ReplayFast.packedGroup 5 0x26a006c5ed01720004001800f001a00445d38380802300041ae833f00220ed41bf800100161a6c007833f1db603441cc40118aba002a007c001067e002c00d8001001615741da8cad06ba0204509800900020e641c087050012000c0028c450645003600480030016000436286c7010e0c62005c5ed000200240068337067e1bfc00980070002000c173800d002a0e045d3800300120004003853b066e0b9c023800d00220ed419f86c50d9e1b340058077016e007c00784010986247c700843c801f002400280370dfe245c26e87af019e0de41b9800f21e2095a00ac4030a8e02ec0588c4b1022014c2864011800e0004004800d066e0cfc37f82e70022004e7838398802302cc04c400d800e000419b82e7067e00b4011800b800200243d083b48013001c00083b2800f000403d80010022002c1cc85c1001a0ed40048381002a1f94003871300661b84349808b230e01d2008c7b7000d00363d380068017372c0034009803a001e3ae8009000e002c00080030702161c34f8e3107e23982005cd4b0013000419f800700120084005800d00020e642e083810fca00441da8013002b348c1a2401380ee132401a80370fca009c8df90e30b1210ec25784a719d200e404e4011806a015c1c680c3031a3f041ea83d702f20284063400d800e002c0048021006a0a8c00f853b0466132401a87e500ee06dc1ec8bf70c1e10ec2098173007a11fc8aa400b8012008411584c90fca01fc40885b101c209d400b40098002001c19b83190c2600241c084cf00160eec006801300220fb2009c001067e0e642e0833706320e042678345081614642068e03015e3b72008c4c90fca46fc871804f0092015c3f28011196604b401880511f6a00ec253879c8023015c07484750d750036000800b07760d7419b833f001a0ed41bf81af1a020b8417480d50689003602b80da80170004003800907021f9419b802904ee063c00084cf0632184c1f640098002001c19b83190c2600241cc84d500160fb405f801f014d002e0008007067e00241cc85c109aa02fc039817e8013000405f834506ba0cdc19f81fd076a01841bf80090f820eea004c1fd0052019a003c01100021f9419b833f06ba001c1da837f00120eec0d78d0105c20ba401291c50689002601487e5004a0062003c04b00ae031402e87e5004a1ba40728016800b00041db400384c200060038005000208d418a8687005e363a000c00d00060004001800d006a001400380b50509001600280d30012002c00a8cf90026000c19088c9010a003400d80028027004c00580d306c6001a009c009007e0032005c0430013034c00380410026)) (q (ReplayFast.packedGroup 3 0x6c0024003800a00d401b80030ef63b0404b80b70749001600580030112000419f835d000a0ed41bf8007000200440058e730005001e0008005076a0cfc1ae80c1073200040058003001a0eec346802b0122022c03a834505d23a1a002c00b00f2000e00583650012000c00080050702001c5fd8318800b000419f8007000a00dc76081f30731001e005801b000b00240008003001e0e0418c86c7174e0004007838106ba0cfc0608399000e0ed40018005001231142804007800e002c027805700b20b6404a400f8002012c1ae833f001e0ed41bf805500233b6c1cc400f8016013c2f0805700d20254046808f0462) (ReplayFast.packedGroup 0 0x2f68001067e00040038003073207cc00240078016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471332 : (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) p2471332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h81 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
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
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1032,(R u100 Z1731 100),(R u112 Z2474 112)⟩,⟨⟨(R Z391 u137 137),Z3651,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2658⟩,⟨⟨Z609,Z3975,Z609,Z609⟩,(R u96 Z1406 96),Z2161,Z2812⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4061,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1549,(R Z2328 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),(R u100 Z1828 100),Z2548⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3757,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1281,(R u71 Z1993 71),Z2686⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R Z2196 u59 59) u171 171),Z2840⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,Z1572,(R u112 Z2359 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),(R u100 Z1849 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,Z1333,(R u112 Z2045 112),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4017,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R u100 Z2257 100),(R Z2882 u184 184)⟩,⟨⟨Z931,Z4128,Z931,Z931⟩,(R u96 Z1623 96),Z2394,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3599,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u6 Z1915 6),Z2626⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,Z1375,(R u121 Z2096 121),(R u117 Z2783 117)⟩,⟨⟨Z739,Z4039,Z739,Z739⟩,Z1513,Z2289,Z2902⟩,⟨⟨(R Z976 u148 148),Z4155,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1647 1),(R u112 Z2418 112),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u117 Z1039 117),Z1746,(R u112 Z2483 112)⟩,⟨⟨Z431,Z3670,Z431,Z431⟩,(R Z1237 u17 17),(R u7 Z1965 7),Z2674⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3981,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1410,(R Z2167 u122 122),Z2823⟩,⟨⟨Z858,Z4067,Z858,Z858⟩,(R Z1555 u32 32),Z2336,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R u100 Z1833 100),Z2557⟩,⟨⟨Z477,Z3774,Z477,Z477⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2000 71),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z670 70),Z4003,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),Z2218,(R u117 Z2845 117)⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,Z1578,Z2363,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z1863,(R Z2593 u122 122)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3903,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R (R Z1345 u59 59) u155 155),(R u112 (R u100 Z2054 100) 112),Z2765⟩,⟨⟨(R u7 Z706 7),Z4023,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R u112 Z2261 112),Z2886⟩,⟨⟨(R u81 Z939 81),Z4133,(R u81 Z939 81),(R u81 Z939 81)⟩,(R u96 Z1628 96),Z2399,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3608,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1184 u32 32),(R u6 Z1923 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,Z1383,Z2122,(R u117 Z2787 117)⟩,⟨⟨(R u96 Z771 96),Z4045,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1518 96),(R (R Z2301 u61 61) u173 173),Z2908⟩,⟨⟨Z985,Z4163,Z985,Z985⟩,(R u1 Z1655 1),Z2424,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u117 (R u81 Z1048 81) 117),(R Z1769 u36 36),(R u112 Z2487 112)⟩,⟨⟨Z440,Z3742,Z440,Z440⟩,(R u121 Z1255 121),(R u7 Z1973 7),Z2678⟩,⟨⟨(R u6 Z641 6),Z3985,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1414 96),Z2181,(R Z2832 u53 53)⟩,⟨⟨(R Z868 u17 17),Z4073,(R Z868 u17 17),(R Z868 u17 17)⟩,(R u96 Z1563 96),Z2348,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u100 Z1839 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z484,Z3816,Z484,Z484⟩,Z1306,Z2005,Z2695⟩,⟨⟨(R u70 Z677 70),Z4009,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,(R Z2222 u123 123),Z2850⟩,⟨⟨Z916,Z4117,Z916,Z916⟩,(R u96 Z1615 96),(R u112 Z2368 112),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),Z1880,Z2606⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,Z1351,(R u57 Z2072 57),Z2770⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2265,Z2891⟩,⟨⟨Z952,Z4138,Z952,Z952⟩,(R u96 Z1633 96),(R u112 Z2409 112),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3632,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1198 96),(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z580,Z3951,Z580,Z580⟩,Z1390,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2792⟩,⟨⟨(R u112 Z778 112),Z4049,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u96 Z1523 96),Z2311,(R u57 Z2926 57)⟩,⟨⟨Z998,Z4167,Z998,Z998⟩,Z1693,(R u112 Z2462 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3413,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1067 6),Z1789,(R (R Z2511 u17 17) u53 53)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,Z1274,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u6 Z648 6),Z3993,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1419 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u117 Z2836 117)⟩,⟨⟨(R u81 Z876 81),Z4079,(R u81 Z876 81),(R u81 Z876 81)⟩,(R u96 Z1567 96),(R Z2355 u48 48),Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u100 Z1845 100),Z2580⟩,⟨⟨Z496,Z3824,Z496,Z496⟩,(R Z1320 u122 122),(R u100 Z2038 100),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z691 7),Z4013,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),Z2253,Z2862⟩,⟨⟨(R u81 Z925 81),Z4122,(R u81 Z925 81),(R u81 Z925 81)⟩,(R u96 Z1619 96),Z2374,Z3247⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3550,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R (R Z1900 u69 69) u97 97),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3925,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1371 u123 123),(R u57 Z2080 57),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z729 71),Z4033,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1509 96),(R u100 Z2269 100),Z2897⟩,⟨⟨(R Z972 u148 148),Z4150,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1637 96),(R u112 Z2413 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,(R u70 Z1944 70),Z2651⟩,⟨⟨Z599,Z3965,Z599,Z599⟩,(R u96 Z1402 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2797⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4056,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1534,(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨Z1003,(R Z1715 u36 36),(R u112 Z2469 112),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1034 117),(R u100 Z1733 100),(R u112 Z2475 112)⟩,⟨⟨Z421,Z3661,Z421,Z421⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2660⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R u96 Z1407 96),(R Z2164 u122 122),Z2813⟩,⟨⟨(R (R u81 Z840 81) u113 113),Z4062,(R (R u81 Z840 81) u113 113),(R (R u81 Z840 81) u113 113)⟩,Z1550,Z2329,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3425,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R u100 Z1829 100),Z2551⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3767,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1283,(R u71 Z1994 71),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1429,Z2211,Z2841⟩,⟨⟨Z886,Z4086,Z886,Z886⟩,Z1573,Z2360,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u100 Z1850 100),(R Z2590 u113 113)⟩,⟨⟨Z519,Z3895,Z519,Z519⟩,Z1334,(R u112 (R u100 Z2048 100) 112),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4018,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R u100 Z2258 100),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z933,Z4129,Z933,Z933⟩,(R u96 Z1624 96),Z2395,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u6 Z1918 6),Z2627⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,Z1377,(R u121 Z2102 121),(R u117 Z2784 117)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4041,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1514,(R (R Z2297 u61 61) u173 173),Z2904⟩,⟨⟨(R Z977 u148 148),Z4156,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1649 1),Z2419,(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u81 Z1041 81),Z1760,(R u112 Z2484 112)⟩,⟨⟨Z433,Z3689,Z433,Z433⟩,(R u121 Z1246 121),(R u7 Z1967 7),Z2675⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3982,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1411,(R Z2168 u122 122),Z2824⟩,⟨⟨Z860,Z4068,Z860,Z860⟩,(R Z1558 u32 32),Z2337,Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),(R u100 Z1836 100),Z2560⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2002 71),Z2691⟩,⟨⟨(R u70 Z673 70),Z4004,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2219 u123 123),(R u117 Z2846 117)⟩,⟨⟨Z903,Z4113,Z903,Z903⟩,Z1579,Z2365,Z3231⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨(R Z525 u67 67),Z3905,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1346 u59 59) u155 155),Z2064,Z2766⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R u112 Z2262 112),Z2887⟩,⟨⟨Z942,Z4134,Z942,Z942⟩,(R u96 Z1629 96),Z2401,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1187 u32 32),(R u6 Z1924 6),(R Z2643 u113 113)⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,Z1384,Z2124,(R u117 Z2788 117)⟩,⟨⟨(R u112 Z772 112),Z4046,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u96 Z1519 96),(R (R Z2302 u61 61) u173 173),Z2909⟩,⟨⟨Z986,Z4164,Z986,Z986⟩,(R u1 Z1656 1),Z2425,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R u100 Z1777 100),(R u57 Z2490 57)⟩,⟨⟨Z442,Z3743,Z442,Z442⟩,(R u121 (R u81 Z1257 81) 121),(R u7 Z1974 7),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z642 6),Z3986,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1415,Z2183,(R u117 Z2833 117)⟩,⟨⟨(R Z870 u17 17),Z4074,(R Z870 u17 17),(R Z870 u17 17)⟩,(R u96 Z1564 96),(R Z2351 u48 48),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3471,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u100 Z1841 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z490,Z3817,Z490,Z490⟩,(R Z1317 u122 122),Z2011,(R u117 Z2729 117)⟩,⟨⟨(R u70 Z679 70),Z4010,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R u112 Z2250 112),Z2857⟩,⟨⟨(R Z919 u17 17),Z4119,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u96 Z1616 96),(R u112 Z2369 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u117 Z1881 117),Z2607⟩,⟨⟨Z530,Z3917,Z530,Z530⟩,Z1353,(R u57 Z2074 57),Z2771⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1502 u32 32),(R u112 (R u100 Z2266 100) 112),Z2892⟩,⟨⟨Z954,Z4139,Z954,Z954⟩,(R u96 Z1634 96),(R u112 Z2410 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3633,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1200 96),(R u70 Z1938 70),Z2647⟩,⟨⟨Z590,Z3957,Z590,Z590⟩,Z1391,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2793⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4052,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1525,Z2313,(R u57 Z2927 57)⟩,⟨Z999,Z1698,(R u112 Z2463 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R Z164 u36 36),Z3415,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1069 6),(R (R Z1798 u67 67) u97 97),Z2541⟩,⟨⟨Z463,Z3750,Z463,Z463⟩,Z1275,(R Z1979 u167 167),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z650 6),Z3994,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1420 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2837⟩,⟨⟨(R u81 Z878 81),Z4080,(R u81 Z878 81),(R u81 Z878 81)⟩,(R u96 Z1569 96),(R u112 Z2356 112),Z3204⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u100 Z1846 100),Z2583⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,(R Z1321 u122 122),(R u112 Z2039 112),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4014,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R u112 (R u100 Z2254 100) 112),Z2863⟩,⟨⟨(R u81 Z926 81),Z4123,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u96 Z1620 96),Z2380,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3560,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3927,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1372 u123 123),(R u57 Z2081 57),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z730 71),Z4034,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1510 96),Z2276,Z2898⟩,⟨⟨(R Z973 u148 148),Z4151,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1638 96),(R u112 Z2414 112),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3642,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1216,(R u70 Z1946 70),Z2652⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,Z2145,Z2805⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4057,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1545,(R Z2325 u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨Z1004,(R Z1716 u36 36),(R u112 Z2470 112),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3376,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u81 Z1035 81),Z1736,(R u112 Z2476 112)⟩,⟨⟨Z424,Z3663,Z424,Z424⟩,(R u57 Z1232 57),Z1952,Z2662⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,(R u96 Z1408 96),Z2165,Z2814⟩,⟨⟨Z845,Z4063,Z845,Z845⟩,Z1552,Z2334,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3427,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R u100 Z1831 100),Z2553⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3769,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1286,(R u71 Z1997 71),Z2688⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,Z2214,(R u117 Z2843 117)⟩,⟨⟨Z889,Z4087,Z889,Z889⟩,Z1575,Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3505,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1126 7),(R u100 Z1851 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3899,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1339,(R u100 Z2049 100),Z2753⟩,⟨⟨(R u7 Z703 7),Z4021,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2259,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u81 Z935 81),Z4130,(R u81 Z935 81),(R u81 Z935 81)⟩,(R u96 Z1626 96),Z2396,Z3292⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1170,(R u6 Z1920 6),Z2630⟩,⟨⟨Z569,Z3939,Z569,Z569⟩,Z1378,(R (R Z2112 u73 73) u97 97),(R u117 Z2785 117)⟩,⟨⟨(R u96 Z768 96),Z4042,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1516,(R (R Z2299 u61 61) u173 173),Z2906⟩,⟨⟨Z979,Z4157,Z979,Z979⟩,(R u1 Z1650 1),Z2421,(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u117 (R u81 Z1043 81) 117),Z1763,(R u112 Z2485 112)⟩,⟨⟨Z434,Z3690,Z434,Z434⟩,(R u121 Z1249 121),(R u7 Z1968 7),(R u100 Z2676 100)⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,(R u96 Z1412 96),(R Z2169 u122 122),(R Z2829 u53 53)⟩,⟨⟨Z863,Z4070,Z863,Z863⟩,(R u96 Z1561 96),Z2339,Z3178⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3446,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R u100 Z1837 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2003 71),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z674 70),Z4007,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u61 61) u157 157),(R Z2220 u123 123),(R u117 Z2847 117)⟩,⟨⟨Z905,Z4114,Z905,Z905⟩,Z1586,(R u112 Z2366 112),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1132 u151 151),(R (R Z1876 u5 5) u53 53),Z2598⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3907,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2067 57),Z2767⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R u100 Z2263 100),Z2888⟩,⟨⟨(R Z949 u67 67),Z4136,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u96 Z1630 96),(R Z2404 u48 48),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1189 u32 32),(R u6 Z1925 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,Z1385,Z2126,Z2790⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4047,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u96 Z1520 96),Z2304,Z2910⟩,⟨⟨Z990,Z4165,Z990,Z990⟩,(R u1 Z1659 1),Z2427,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u100 Z1778 100),(R u57 Z2496 57)⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,(R u121 (R u81 Z1260 81) 121),(R u7 Z1976 7),Z2680⟩,⟨⟨(R u6 Z644 6),Z3987,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2185,(R u117 Z2834 117)⟩,⟨⟨(R u81 Z873 81),Z4075,(R u81 Z873 81),(R u81 Z873 81)⟩,(R u96 Z1565 96),(R Z2352 u48 48),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3472,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u100 Z1842 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z493,Z3818,Z493,Z493⟩,(R Z1318 u122 122),(R (R Z2033 u36 36) u48 48),(R u117 Z2730 117)⟩,⟨⟨Z682,Z4011,Z682,Z682⟩,Z1465,(R u100 Z2251 100),Z2859⟩,⟨⟨(R Z921 u17 17),Z4120,(R Z921 u17 17),(R Z921 u17 17)⟩,(R u96 Z1617 96),(R u112 Z2371 112),Z3245⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u117 Z1886 117),Z2610⟩,⟨⟨(R Z548 u140 140),Z3919,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1356,(R u57 Z2076 57),(R Z2775 u53 53)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1505 u32 32),(R u112 (R u100 Z2267 100) 112),Z2895⟩,⟨⟨Z957,Z4147,Z957,Z957⟩,(R u96 Z1635 96),(R u112 Z2411 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3635,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1204 96),(R u70 Z1940 70),Z2648⟩,⟨⟨Z593,Z3959,Z593,Z593⟩,Z1395,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2794⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4053,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1526,Z2317,(R u57 Z2928 57)⟩,⟨Z1001,Z1701,(R u112 Z2464 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3417,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1071 6),(R u100 Z1826 100),Z2545⟩,⟨⟨Z466,Z3752,Z466,Z466⟩,Z1277,(R u71 Z1988 71),Z2684⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2838⟩,⟨⟨(R u81 Z880 81),Z4081,(R u81 Z880 81),(R u81 Z880 81)⟩,(R u96 Z1570 96),(R u112 Z2357 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3491,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u7 Z1118 7),(R u100 Z1847 100),Z2586⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,Z1322,(R u112 (R u100 Z2042 100) 112),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4015,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R u112 Z2255 112),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u81 Z928 81),Z4125,(R u81 Z928 81),(R u81 Z928 81)⟩,(R u96 Z1621 96),Z2382,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3583,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3931,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1373 u123 123),(R u57 Z2083 57),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z732 71),Z4037,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1511 96),Z2280,Z2899⟩,⟨⟨(R Z974 u148 148),Z4152,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u96 Z1639 96),(R u112 Z2415 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3644,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1220 57),(R u70 Z1947 70),Z2654⟩,⟨⟨(R Z602 u5 5),Z3971,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2147,Z2806⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4059,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1546,(R Z2326 u125 125),Z3052⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R Z1717 u36 36),(R u112 Z2471 112),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u117 (R u81 Z1037 81) 117),(R (R Z1744 u66 66) u97 97),(R u112 Z2482 112)⟩,⟨⟨Z425,Z3665,Z425,Z425⟩,(R u57 Z1235 57),Z1958,Z2665⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,Z1409,(R Z2166 u122 122),Z2815⟩,⟨⟨Z856,Z4066,Z856,Z856⟩,Z1553,Z2335,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1086 70),(R u100 Z1832 100),Z2554⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1999 71),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,(R Z2217 u123 123),(R u117 Z2844 117)⟩,⟨⟨(R Z897 u66 66),Z4088,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2362,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3506,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1127 7),Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3900,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R (R Z1344 u59 59) u155 155),(R u112 Z2051 112),Z2764⟩,⟨⟨(R u7 Z704 7),Z4022,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R u112 (R u100 Z2260 100) 112),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u81 Z937 81),Z4131,(R u81 Z937 81),(R u81 Z937 81)⟩,(R u96 Z1627 96),Z2398,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3606,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1176,(R u6 Z1921 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,Z1379,Z2117,(R u117 Z2786 117)⟩,⟨⟨(R u112 Z769 112),Z4044,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1517,(R (R Z2300 u61 61) u173 173),Z2907⟩,⟨⟨Z984,Z4162,Z984,Z984⟩,(R u1 Z1653 1),Z2422,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 Z1045 117),(R Z1768 u36 36),(R u112 Z2486 112)⟩,⟨⟨Z437,Z3696,Z437,Z437⟩,(R u121 (R u81 Z1251 81) 121),(R u7 Z1971 7),Z2677⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1413 96),Z2170,(R Z2830 u53 53)⟩,⟨⟨(R Z866 u17 17),Z4071,(R Z866 u17 17),(R Z866 u17 17)⟩,(R u96 Z1562 96),Z2346,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u100 Z1838 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2004 71),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z676 70),Z4008,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),(R Z2221 u123 123),Z2849⟩,⟨⟨Z907,Z4116,Z907,Z907⟩,(R u96 Z1614 96),(R u112 Z2367 112),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R (R Z1878 u5 5) u53 53),Z2601⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2070 57),Z2768⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R u100 Z2264 100),Z2889⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,(R u96 Z1631 96),(R Z2406 u48 48),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1194 96),(R Z1926 u166 166),(R Z2645 u123 123)⟩,⟨⟨Z579,Z3949,Z579,Z579⟩,Z1389,Z2135,Z2791⟩,⟨⟨(R u96 Z777 96),Z4048,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1522 96),Z2307,Z2911⟩,⟨⟨Z996,Z4166,Z996,Z996⟩,(R Z1661 u161 161),Z2434,Z3321⟩⟩⟩,⟨⟨⟨⟨Z141,Z3412,Z141,Z141⟩,(R u6 Z1065 6),(R u100 Z1780 100),(R u57 Z2502 57)⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,Z1269,(R u7 Z1977 7),(R u100 Z2681 100)⟩,⟨⟨(R u6 Z647 6),Z3988,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1418 96),Z2188,(R u117 Z2835 117)⟩,⟨⟨(R u81 Z875 81),Z4076,(R u81 Z875 81),(R u81 Z875 81)⟩,(R u96 Z1566 96),(R Z2353 u48 48),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3475,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u100 Z1844 100),Z2579⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,(R Z1319 u122 122),(R (R Z2036 u36 36) u48 48),(R u117 Z2736 117)⟩,⟨⟨Z686,Z4012,Z686,Z686⟩,Z1468,Z2252,Z2860⟩,⟨⟨(R Z924 u17 17),Z4121,(R Z924 u17 17),(R Z924 u17 17)⟩,(R u96 Z1618 96),Z2372,Z3246⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3547,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u117 Z1892 117),Z2613⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3921,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1370 u123 123),(R u57 Z2078 57),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z727 71),Z4032,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1508 96),(R u112 Z2268 112),Z2896⟩,⟨⟨Z962,Z4149,Z962,Z962⟩,(R u96 Z1636 96),(R u112 Z2412 112),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3639,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1207 96),(R u70 Z1941 70),Z2649⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,(R Z1400 u32 32),(R (R Z2142 u58 58) u170 170),Z2796⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4054,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1532,Z2320,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z1002,Z1710,(R u112 Z2468 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3422,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u6 Z1073 6),(R u100 Z1827 100),Z2547⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3756,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1280,(R u71 Z1991 71),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z653 6),Z3996,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1425,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2839⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,Z1571,(R u112 Z2358 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u100 Z1848 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,Z1328,(R u100 Z2043 100),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R u112 Z2256 112),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,(R u96 Z1622 96),Z2393,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z315,Z3598,Z315,Z315⟩,(R u71 Z1156 71),(R u6 Z1914 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z554,Z3933,Z554,Z554⟩,(R Z1374 u123 123),(R u121 Z2093 121),(R u117 Z2782 117)⟩,⟨⟨Z735,Z4038,Z735,Z735⟩,Z1512,Z2283,Z2901⟩,⟨⟨(R Z975 u148 148),Z4154,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1644 1),(R u112 Z2416 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2656⟩,⟨⟨(R Z604 u5 5),Z3973,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1405,Z2150,Z2811⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4060,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1547,(R Z2327 u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R (R Z1029 u5 5) u17 17) u53 53),(R u100 Z1730 100),(R u112 Z2473 112),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471332 ok2471332)
