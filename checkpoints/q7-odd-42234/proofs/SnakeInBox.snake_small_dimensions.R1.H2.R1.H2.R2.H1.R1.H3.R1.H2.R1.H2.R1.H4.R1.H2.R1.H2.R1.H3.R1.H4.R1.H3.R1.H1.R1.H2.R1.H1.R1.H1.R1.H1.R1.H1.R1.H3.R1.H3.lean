import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071986469458690250) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3506487) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184567) (lf 16912924726) (lf 136902151184567) (lf 136902151184567)) (lf 5839151123)) (node (node (lf 1433745) (lf 9372022478413690945710) (lf 1433745) (lf 1433745)) (node (lf 31339370061861) (lf 3424613) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971869) (lf 5973401685)) (node (node (lf 47830433718291) (lf 8523833451) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 14362001413) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 6376087639)) (node (node (lf 10404224882845128286226) (lf 3473683) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 14362001425) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 7315726405))) (node (node (node (lf 73733) (lf 139104127639757) (lf 73733) (lf 73733)) (node (lf 8338730055520019054755) (lf 3277119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9150449853405433495704) (lf 15705047146) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 46734814781461)) (node (node (lf 1450129) (lf 132507192107217) (lf 1450129) (lf 1450129)) (node (lf 128105521160357) (lf 3285391) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 136354006204568)) (node (node (lf 100615985488019) (lf 70927023595583) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 139271) (lf 11745452199) (lf 11745452199)) (lf 954875284410613892) (lf 140202699612375)) (node (node (lf 2214830107) (lf 3162395) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 92369177608216) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 108203214782563847118569510))) (node (node (node (lf 1630343) (lf 62129856897071) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 3293515) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 105016045559963) (lf 131955757547606) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701)) (node (node (lf 12013723795) (lf 958547) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548574) (lf 122610245066955)) (node (node (lf 31337759301641) (lf 8658083953) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783085) (lf 14227767303) (lf 106114751783085) (lf 106114751783085)) (lf 1035941177349128326) (lf 8657821777)) (node (node (lf 8117414157133615939732) (lf 3522851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407855654) (lf 102265856147496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449731143) (lf 7584161895))) (node (node (node (lf 1417361) (lf 132507192058063) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3539287) (lf 100617059377319) (lf 100617059377319)) (node (lf 1423171021246398492) (lf 16644915306) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 103367511432038939215052822)) (node (node (lf 83418980840616371454885892) (lf 15168323762) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094042157) (lf 1089553) (lf 4094042157) (lf 4094042157)) (lf 869299194036617376) (lf 6241820749)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959873587) (lf 17046683655) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 811075)) (node (node (lf 14966579355) (lf 3457325) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530070) (lf 119858847760436) (lf 855785096552530070) (lf 855785096552530070)) (lf 7583965263) (lf 136355549880488)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071985919098699946) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 3277113) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703145) (lf 117660227125306) (lf 106115288703145) (lf 106115288703145)) (lf 14698586323)) (node (node (lf 1695879) (lf 62129856946225) (lf 1695879) (lf 1695879)) (node (lf 89464347790445215167578120) (lf 3359079) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1564735) (lf 5973401625)) (node (node (lf 47830836371475) (lf 8255266875) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 6376054863)) (node (node (lf 102814874558611) (lf 3277077) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025198314593337380) (lf 15435874321) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5167996997) (lf 13134604257418583752772))) (node (node (node (lf 1122437) (lf 1135039063399416012) (lf 1122437) (lf 1122437)) (node (lf 3557072931) (lf 3162439) (lf 3557072931) (lf 3557072931)) (node (lf 33539064487963) (lf 17047224446) (lf 33539064487963) (lf 33539064487963)) (lf 102762089264516544363790356)) (node (node (lf 1812111379) (lf 132507057856689) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3441009) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 51133398212635)) (node (node (lf 6715326495144419672198) (lf 115457138711704186634747998) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 10200743943) (lf 16040452263) (lf 16040452263)) (lf 6912794691) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3375389) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571348) (lf 12886147096) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325) (lf 131407277777095))) (node (node (node (lf 6198790635083801870468) (lf 61030076833871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239321546787) (lf 3457359) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (lf 972894631594852500)) (node (node (lf 7748434236364146507923) (lf 974931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 999920078253867210)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030833321) (lf 14630469639) (lf 132503030833321) (lf 132503030833321)) (lf 5973270597) (lf 6241787937)) (node (node (lf 2080595991) (lf 3227943) (lf 2080595991) (lf 2080595991)) (node (lf 93696104730988573316399126) (lf 119858042454056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14027448519) (lf 62129454243881))) (node (node (node (lf 1679493) (lf 140203773485287) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3473755) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472891) (lf 16913399920) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881991)) (node (node (lf 99516339626131) (lf 8523800679) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307651620) (lf 11274616837) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 11274616849) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 6913024035)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 16644472884) (lf 1515577) (lf 1515577)) (lf 7583965261) (lf 61030076801099)))) (node (node (node (node (lf 1204359) (lf 7315742797) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 3440955) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280873) (lf 131953878499386) (lf 136901614280873) (lf 136901614280873)) (lf 14430134467)) (node (node (lf 927837191354318982) (lf 62129722499121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 5973385241)) (node (node (lf 84023517438318590189256710) (lf 16980476092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 16107044869) (lf 4228243495) (lf 4228243495)) (lf 5704818755) (lf 8523603999)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593222676) (lf 16107044881) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315529805) (lf 13134604257418180853796))) (node (node (node (lf 1105927) (lf 1135039063399170220) (lf 1105927) (lf 1105927)) (node (lf 3557138469) (lf 3408201) (lf 3557138469) (lf 3557138469)) (node (lf 67624193450011) (lf 128657088397396) (lf 67624193450011) (lf 67624193450011)) (lf 102762974726248130400518164)) (node (node (lf 3422740499) (lf 1085498367919587504) (lf 3422740499) (lf 3422740499)) (node (lf 32438747504683) (lf 3359091) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309471) (lf 104576584816600607743361050)) (node (node (lf 7896026205551422750854) (lf 115457138711701987074490430) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 26941189365801) (lf 12080021511) (lf 26941189365801) (lf 26941189365801)) (lf 56630687883331) (lf 1144036915530088606)) (node (node (lf 12684861595) (lf 3522847) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (lf 5436465227) (lf 131407143526567))) (node (node (node (lf 368657) (lf 69826438291535) (lf 368657) (lf 368657)) (node (lf 56628540153895) (lf 3473749) (lf 56628540153895) (lf 56628540153895)) (node (lf 855787295844221098) (lf 16913219674) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232641470535)) (node (node (lf 46731190509587) (lf 1007667) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691323553) (lf 990912328639266970)) (node (node (lf 88520954929301) (lf 3293443) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 15704342535) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12101460473105837752328) (lf 12986931216839938277408)) (node (node (lf 6375858207) (lf 3424553) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091751) (lf 16644374568) (lf 105015777091751) (lf 105015777091751)) (lf 14966972619) (lf 860201))) (node (node (node (lf 918828892453732484) (lf 140203773485231) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3375457) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139100906021037) (lf 17047715966) (lf 139100906021037) (lf 139100906021037)) (lf 122609976631447)) (node (node (lf 117110136316053) (lf 7986798647) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 12214255621) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 12214255633) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 15504007363)) (node (node (lf 10625473221738958618640) (lf 3424565) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339638497305) (lf 12886392886) (lf 31339638497305) (lf 31339638497305)) (lf 131955422757008) (lf 131407546245347)))) (node (node (node (node (lf 1597587) (lf 13429734148749316948012) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 3277117) (lf 12013854883) (lf 12013854883)) (node (lf 136902151184537) (lf 14228652116) (lf 136902151184537) (lf 136902151184537)) (lf 8043744303020015894674)) (node (node (lf 401425) (lf 111225898279995991998988336) (lf 401425) (lf 401425)) (node (lf 128105521160359) (lf 3441003) (lf 128105521160359) (lf 128105521160359)) (lf 11732412989545260630046) (lf 136903762043033)) (node (node (lf 118207768879251) (lf 139104060407996) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 2064389) (lf 11879702699) (lf 11879702699)) (lf 5704884293) (lf 69825364451359)) (node (node (lf 981886983952629915) (lf 3424537) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995749) (lf 2064401) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 108203214782563847118798918))) (node (node (node (lf 581639) (lf 62129856929871) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3539273) (lf 99517413499043) (lf 99517413499043)) (node (lf 94905178115550791936065562) (lf 139652204838996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510330785941)) (node (node (lf 10403094675) (lf 1085497268139327664) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 48929945346069) (lf 17114710206) (lf 48929945346069) (lf 48929945346069)) (node (lf 11215841098488869093392) (lf 12482723847) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007486173379) (lf 6376104017)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (node (lf 34638307680279) (lf 16912678936) (lf 34638307680279) (lf 34638307680279)) (lf 5302214727) (lf 1044962122311188646))) (node (node (node (lf 630789) (lf 140203907735787) (lf 630789) (lf 630789)) (node (lf 88859811084653856798556166) (lf 3408215) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855786745484361882) (lf 16644882534) (lf 855786745484361882) (lf 855786745484361882)) (lf 103367511432038939215151174)) (node (node (lf 46732801155093) (lf 111830139851395718072385586) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 1089543) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 6241869901)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421747) (lf 2031623) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 12987084339227268874272)) (node (node (lf 12819112095) (lf 3195179) (lf 12819112095) (lf 12819112095)) (node (lf 105015642841239) (lf 102266661453876) (lf 105015642841239) (lf 105015642841239)) (lf 16040845519) (lf 136904835915945))) (node (node (node (lf 253959) (lf 9372026984762366017710) (lf 253959) (lf 253959)) (node (lf 26940786663461) (lf 3490145) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472885) (lf 972895731106496662)) (node (node (lf 7822230220957683957892) (lf 16712007864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 1572869) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 32437539397651) (lf 3260687) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824099) (lf 1572881) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 1053968771877191842)) (node (node (lf 725166411895472272) (lf 3359031) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 101717107974297) (lf 126456051843126) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 130307900334251))))) (node (node (node (node (node (lf 286725) (lf 1071986469458690218) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 139650191573046) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627)) (node (node (lf 1695889) (lf 1974385) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 3457381) (lf 26940786647049) (lf 26940786647049)) (lf 7084401006900703232156) (lf 5973401685)) (node (node (lf 30238650343447) (lf 8523833435) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 14362386518) (lf 3288719403) (lf 3288719403)) (lf 14161633475) (lf 6376087631)) (node (node (lf 10404368998033204142098) (lf 3522835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286613) (lf 14362484822) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173263995074) (lf 7315726373))) (node (node (node (lf 172037) (lf 139104127639725) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 16107700336) (lf 1531963) (lf 1531963)) (lf 48933972254741)) (node (node (lf 1712273) (lf 132507192107185) (lf 1712273) (lf 1712273)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117051) (lf 1794139)) (node (node (lf 118208171532435) (lf 69827243532351) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 1187847) (lf 12819226795) (lf 12819226795)) (lf 116561924366468) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3195163) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 98966247473176) (lf 101716973625493) (lf 101716973625493)) (lf 14832771277) (lf 131407277777123))) (node (node (node (lf 1122313) (lf 69826572574799) (lf 1122313) (lf 1122313)) (node (lf 810742502202318980) (lf 3342667) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 103916399648939) (lf 16644751446) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253)) (node (node (lf 14161207443) (lf 958515) (lf 14161207443) (lf 14161207443)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751483038) (lf 122610245066907)) (node (node (lf 48932092846103) (lf 3162371) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783081) (lf 14228185172) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575395639430) (lf 6376005665)) (node (node (lf 1302559) (lf 3178789) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 12886278184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449862223) (lf 860263))) (node (node (node (lf 1679505) (lf 132507192058031) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187765) (lf 16913350762) (lf 106115557187765) (lf 106115557187765)) (lf 122610110882003)) (node (node (lf 86321931657363) (lf 958549) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 1187973) (lf 7315267629) (lf 7315267629)) (lf 869298094524989600) (lf 6241820701)) (node (node (lf 119307280490633) (lf 3178761) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405347) (lf 17046757502) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 811043)) (node (node (lf 12819095703) (lf 3440943) (lf 12819095703) (lf 12819095703)) (node (lf 828762948696850582) (lf 126455917625396) (lf 828762948696850582) (lf 828762948696850582)) (lf 7583965263) (lf 1925227)))) (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 3309881) (lf 6644097059) (lf 6644097059)) (node (lf 106115288703129) (lf 119859250413626) (lf 106115288703129) (lf 106115288703129)) (lf 14295916739)) (node (node (lf 1433759) (lf 62129856913457) (lf 1433759) (lf 1433759)) (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148527) (lf 5973401625)) (node (node (lf 47832446984211) (lf 8255135803) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 5704818755) (lf 8523604055)) (node (node (lf 120409073885339) (lf 3162391) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337364) (lf 15436226662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241755211) (lf 13134604257418583752740))) (node (node (node (lf 1220741) (lf 1135039063399415980) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 3211591) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064422427) (lf 117661971955796) (lf 33539064422427) (lf 33539064422427)) (lf 102762974726248130400632852)) (node (node (lf 3422724115) (lf 132507057660081) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3457393) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 104576584825608357357961290)) (node (node (lf 7895918115861830975622) (lf 115457138711704186634747966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 10201653272) (lf 16040583343) (lf 16040583343)) (lf 5839118407) (lf 140202699579551)) (node (node (lf 85837127663781805736280084) (lf 3440925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828761849185206420) (lf 116558433779736) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906611405) (lf 131407277777063))) (node (node (node (lf 684626317392527492) (lf 61030076833839) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56627600613411) (lf 3375445) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015911276699) (lf 128657491050586) (lf 105015911276699) (lf 105015911276699)) (lf 990909030104334484)) (node (node (lf 1220629) (lf 974899) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421873) (lf 8191345281055680184474)) (node (node (lf 84628054252196339615170568) (lf 3227907) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607917) (lf 14630838362) (lf 132504104607917) (lf 132504104607917)) (lf 4765294601) (lf 8657805345)) (node (node (lf 4228112411) (lf 3309863) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091763) (lf 126455112319016) (lf 105015777091763) (lf 105015777091763)) (lf 14966989007) (lf 7047274537))) (node (node (node (lf 1417373) (lf 131407411994831) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3490139) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665325) (lf 139654083887216) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943)) (node (node (lf 117108525670547) (lf 8523800663) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 11275378728) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282405043) (lf 11275477032) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (node (lf 31339772813353) (lf 16912908340) (lf 31339772813353) (lf 31339772813353)) (lf 925777) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1335431) (lf 7315742765) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 3522875) (lf 12013838499) (lf 12013838499)) (node (lf 136901614280857) (lf 16644522042) (lf 136901614280857) (lf 136901614280857)) (lf 14430134419)) (node (node (lf 1187857) (lf 111225898279995991999184976) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 3539303) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 729113)) (node (node (lf 84023517546408279781031942) (lf 16980345020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 16107217008) (lf 7449468967) (lf 7449468967)) (lf 5704884293) (lf 52232909938767)) (node (node (lf 120409073868947) (lf 3293463) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447603) (lf 16107315312) (lf 103916265447603) (lf 103916265447603)) (lf 6241755205) (lf 13134604257418583506980))) (node (node (node (lf 73735) (lf 1957999) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 3424585) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (lf 121510599237843)) (node (node (lf 3422773267) (lf 8892402629997261095088) (lf 3422773267) (lf 3422773267)) (node (lf 32438613270563) (lf 3391859) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866551) (lf 104576584825607806998102042)) (node (node (lf 1253401) (lf 115457101795695841518534718) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 12080701492) (lf 62125695688749) (lf 62125695688749)) (lf 56630687948871) (lf 1144036915530023070)) (node (node (lf 14832345243) (lf 3178785) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930775) (lf 128653061865496) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 131407143297191))) (node (node (node (lf 630801) (lf 69826438291503) (lf 630801) (lf 630801)) (node (lf 56628540137507) (lf 3490133) (lf 56628540137507) (lf 56628540137507)) (node (lf 855787295844221082) (lf 139652607492186) (lf 855787295844221082) (lf 855787295844221082)) (lf 47834326425623)) (node (node (lf 46732801122323) (lf 811091) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 3539327) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 999919527894007962)) (node (node (lf 84122774184073) (lf 3326211) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 15704580202) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12101532535097922191368) (lf 12987084340327049003040)) (node (node (lf 86441664369572614550798358) (lf 3457321) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015777091735) (lf 16912810024) (lf 105015777091735) (lf 105015777091735)) (lf 16040714443) (lf 7584161833))) (node (node (node (lf 253969) (lf 140203773452495) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021021) (lf 122609976533143)) (node (node (lf 117110136348821) (lf 7986667575) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 12214902838) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550856883) (lf 12215001142) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 15504007331)) (node (node (lf 106113677910173) (lf 3473717) (lf 106113677910173) (lf 106113677910173)) (node (lf 1405154423445192728) (lf 116560447045686) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1728595) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 3309885) (lf 15235080355) (lf 15235080355)) (node (lf 136901614182553) (lf 14362869846) (lf 136901614182553) (lf 136901614182553)) (lf 1744981)) (node (node (lf 663569) (lf 111225898279995991730552880) (lf 663569) (lf 663569)) (node (lf 128104447402121) (lf 3457387) (lf 128104447402121) (lf 128104447402121)) (lf 11732696719070832476190) (lf 136903762026649)) (node (node (lf 100615985504407) (lf 2089087) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 2064517) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 981886983818403986) (lf 3473689) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996995733) (lf 2064529) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 108203214782563847118798886))) (node (node (node (lf 1122439) (lf 62129856929839) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124557991190806554) (lf 119861129461846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 117112149942421)) (node (node (lf 12013707411) (lf 974965) (lf 12013707411) (lf 12013707411)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 121510733439179)) (node (node (lf 18143619768329) (lf 17114579134) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124826914795126800) (lf 12483354682) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127008023044291) (lf 8657821789)) (node (node (lf 12684861589) (lf 3359011) (lf 12684861589) (lf 12684861589)) (node (lf 30239992635415) (lf 139648178307096) (lf 30239992635415) (lf 30239992635415)) (lf 6375989323) (lf 1071984270166769830))) (node (node (node (lf 368669) (lf 132507192090831) (lf 368669) (lf 368669)) (node (lf 88859811120685952352403462) (lf 3424599) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 16913317990) (lf 1548349) (lf 1548349)) (lf 103366625961301253300994070)) (node (node (lf 46732801187861) (lf 1859795) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 1106053) (lf 3020251173) (lf 3020251173)) (lf 869299194305118384) (lf 6241869853)) (node (node (lf 119307280507017) (lf 3482023) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 2031751) (lf 3959857203) (lf 3959857203)) (lf 58829174317131) (lf 1859683)) (node (node (lf 14966595743) (lf 3244331) (lf 14966595743) (lf 14966595743)) (node (lf 100617327796375) (lf 12886376500) (lf 100617327796375) (lf 100617327796375)) (lf 8781650092566125297862) (lf 136905372803241))) (node (node (node (lf 647199) (lf 8855513644349823500462) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 3514795) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472877) (lf 999917878962077846)) (node (node (lf 7822230220957885309060) (lf 16711876792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 1572997) (lf 15906218149) (lf 15906218149)) (lf 15235326147) (lf 1135028616763637916)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 1573009) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 7047241797)) (node (node (lf 864779649745649808) (lf 3408183) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297269) (lf 128655075131446) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 130307900137643))))) (node (node (node (node (node (lf 548869) (lf 1071986469458493610) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 3211577) (lf 6644080675) (lf 6644080675)) (node (lf 136901614297257) (lf 12886425658) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579)) (node (node (lf 1302663) (lf 70926084202605) (lf 1302663) (lf 1302663)) (node (lf 89462576903014139050622984) (lf 3506533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298010295745849426076) (lf 48934106603545)) (node (node (lf 47830836387863) (lf 8523833403) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 14630469637) (lf 3288719399) (lf 3288719399)) (lf 15235375299) (lf 8523604059)) (node (node (lf 102815008792731) (lf 3178773) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638464533) (lf 14630469649) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 7315431461))) (node (node (node (lf 303109) (lf 139104396091597) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 3547567) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399019) (lf 2031808) (lf 34638710399019) (lf 34638710399019)) (lf 51132995510293)) (node (node (lf 1204243) (lf 132507192074417) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3375473) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372719) (lf 52233044189259)) (node (node (lf 118209782145171) (lf 69826975227999) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 1105937) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3244315) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (lf 15906513101) (lf 128108608643271))) (node (node (node (lf 2751668233) (lf 69826572574767) (lf 2751668233) (lf 2751668233)) (node (lf 1368103) (lf 3457357) (lf 1368103) (lf 1368103)) (node (lf 103916399648923) (lf 16913186902) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217476)) (node (node (lf 12013756563) (lf 1007735) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 3416479) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588483047582) (lf 122610245001371)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 14362001415) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575865442438) (lf 8657821729)) (node (node (lf 2214846487) (lf 3195173) (lf 2214846487) (lf 2214846487)) (node (lf 93696104703966975552176150) (lf 116559507521576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 100949364644900102929465414) (lf 7047274537))) (node (node (node (lf 1286277) (lf 140203907735759) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3391835) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187757) (lf 139653681234026) (lf 106115557187757) (lf 106115557187757)) (lf 119311441748167)) (node (node (lf 99516071190675) (lf 958517) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 10200743941) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 12839352759550854397980)) (node (node (lf 119309428007061) (lf 3293449) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691405331) (lf 10200743953) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 14966579351) (lf 3457327) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552431766) (lf 128654940913716) (lf 855785096552431766) (lf 855785096552431766)) (lf 663629) (lf 61030211084363)))) (node (node (node (node (lf 1335429) (lf 7584194667) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 3359035) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184565) (lf 126456320278586) (lf 136902151184565) (lf 136902151184565)) (lf 14295916691)) (node (node (lf 1695903) (lf 70926084202545) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 34638576148511) (lf 729173)) (node (node (lf 47832447049751) (lf 139104127525053) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 15704342533) (lf 4228243499) (lf 4228243499)) (lf 565315) (lf 6376054815)) (node (node (lf 102815008776339) (lf 3211543) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 15704342545) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7315497035) (lf 13134568226422138634276))) (node (node (node (lf 1351813) (lf 1080994218401956012) (lf 1351813) (lf 1351813)) (node (lf 3020234789) (lf 3227975) (lf 3020234789) (lf 3020234789)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 102762974708232082422267924)) (node (node (lf 5570207763) (lf 132506789224625) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 104576584825608357357961242)) (node (node (lf 7896026202252887867526) (lf 115457138711704186634616894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 11274616839) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6912860231) (lf 1144036915530088654)) (node (node (lf 10805813403) (lf 3440927) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 117657945423896) (lf 846776247694688404) (lf 846776247694688404)) (lf 8707854109071898132676) (lf 128108608413863))) (node (node (node (lf 756683911430455428) (lf 69826438324303) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 30239724216359) (lf 3391829) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740)) (node (node (lf 29138736029715) (lf 1007715) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421857) (lf 999920078253867162)) (node (node (lf 84628054252200188107210760) (lf 3252619) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 15435874311) (lf 132504104607913) (lf 132504104607913)) (lf 5436399625) (lf 8657707041)) (node (node (lf 6375596059) (lf 3375401) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957927) (lf 128654135607336) (lf 101717107957927) (lf 101717107957927)) (lf 16040730831) (lf 925801))) (node (node (node (lf 1679517) (lf 131407411994799) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3342685) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399665309) (lf 2064632) (lf 103916399665309) (lf 103916399665309)) (lf 119311441649815)) (node (node (lf 117110136283283) (lf 8523800631) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 12080021509) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 12080021521) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 2214846489) (lf 3375413) (lf 2214846489) (lf 2214846489)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (lf 114912791199888) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1597575) (lf 7584194637) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 3178813) (lf 15235063971) (lf 15235063971)) (node (lf 106115288604825) (lf 16912957498) (lf 106115288604825) (lf 106115288604825)) (lf 14698569923)) (node (node (lf 139273) (lf 111225898279995991999184944) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 136903762043093)) (node (node (lf 87421443301523) (lf 139104060407996) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 2031621) (lf 7449600047) (lf 7449600047)) (lf 630853) (lf 69825364451415)) (node (node (lf 837756402579759250) (lf 3375385) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973740197) (lf 2031633) (lf 101716973740197) (lf 101716973740197)) (lf 7315628109) (lf 1892455))) (node (node (node (lf 188423) (lf 62129856929895) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 3457353) (lf 95119098552483) (lf 95119098552483)) (node (lf 94905178124558541550665770) (lf 16644735060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307530437)) (node (node (lf 82814444134824463330082835) (lf 1085498367919390896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831877675) (lf 3424627) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 18143619768341) (lf 140203773386943) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 12214255623) (lf 62125695688745) (lf 62125695688745)) (lf 98531217821735768159698950) (lf 1144036915261587614)) (node (node (lf 10805813397) (lf 3211553) (lf 10805813397) (lf 10805813397)) (node (lf 31339772698647) (lf 131951596797976) (lf 31339772698647) (lf 31339772698647)) (lf 6376005711) (lf 1071984270166999238))) (node (node (node (lf 237573) (lf 110620845065368920025317422) (lf 237573) (lf 237573)) (node (lf 56628540203047) (lf 3539285) (lf 56628540203047) (lf 56628540203047)) (node (lf 855787295844155546) (lf 128658296356966) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641372183)) (node (node (lf 29139004497941) (lf 811059) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 57349) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171361) (lf 1810525)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 16107044871) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12101532535098593296392) (lf 12987084340327048937504)) (node (node (lf 10805829787) (lf 3506473) (lf 10805829787) (lf 10805829787)) (node (lf 101717107859607) (lf 139649252048936) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 136905372803303))) (node (node (node (lf 385041) (lf 140203773452463) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 3440993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557138605) (lf 999917878962176198)) (node (node (lf 6641530511650192507012) (lf 136904835801273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 12482723845) (lf 12685025453) (lf 12685025453)) (lf 97322144410151951708749891) (lf 1135028616763703500)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 12482723857) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 106113677910169) (lf 3506485) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (lf 5839167571) (lf 131407546245291)))) (node (node (node (node (lf 873787397950718084) (lf 132507057873101) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 3162431) (lf 12013887651) (lf 12013887651)) (node (lf 7084382990303170461848) (lf 14631305306) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 51132995625029)) (node (node (lf 1187977) (lf 111225898279994892218925104) (lf 1187977) (lf 1187977)) (node (lf 97318121808009) (lf 3506539) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405495) (lf 119311374647448)) (node (node (lf 118208171548823) (lf 70927023792239) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 17046683653) (lf 12819243183) (lf 12819243183)) (lf 112163408068740) (lf 69825364418591)) (node (node (lf 981886983952621714) (lf 3490073) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 17046683665) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 108202919607636519910162470))) (node (node (node (lf 1237127) (lf 69826572574823) (lf 1237127) (lf 1237127)) (node (lf 774711505958748292) (lf 3195211) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237829)) (node (node (lf 14161191059) (lf 1007733) (lf 14161191059) (lf 14161191059)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 121510733439131)) (node (node (lf 31338296188951) (lf 140203706269886) (lf 31338296188951) (lf 31338296188951)) (node (lf 11216124826914660876304) (lf 1572871) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 127008023109831) (lf 6376103969)) (node (node (lf 14832345237) (lf 3391779) (lf 14832345237) (lf 14832345237)) (node (lf 34638307581975) (lf 98967321215016) (lf 34638307581975) (lf 34638307581975)) (lf 7449731147) (lf 1071983720075411622))) (node (node (node (lf 9887797121271134814212) (lf 132507192090799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3473751) (lf 100616656707747) (lf 100616656707747)) (node (lf 33539064504365) (lf 139653412798566) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038939215151126)) (node (node (lf 83417800140907063963435012) (lf 1859763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009387) (lf 139269) (lf 4094009387) (lf 4094009387)) (lf 869299194305118368) (lf 51133398294605)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 2064391) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 843875)) (node (node (lf 10671579287) (lf 3260715) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 136355549880550))) (node (node (node (lf 9961593105864873607174) (lf 9372026984762365821102) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663433) (lf 3375461) (lf 26940786663433) (lf 26940786663433)) (lf 139101174472861) (lf 999917328870719638)) (node (node (lf 1237015) (lf 136904768684216) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 14227767301) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 1135028616360984732)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 6863008549520194945170) (lf 14227767313) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 981897982156300482) (lf 7315677253)) (node (node (lf 864779649611399312) (lf 3424567) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115288719529) (lf 131953610063926) (lf 106115288719529) (lf 106115288719529)) (lf 6107619411) (lf 131407411765419))))) (node (node (node (node (node (lf 286739) (lf 1062978719843958954) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3227961) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297241) (lf 116560715481146) (lf 136901614297241) (lf 136901614297241)) (lf 14430150867)) (node (node (lf 1433735) (lf 62129856946257) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678582308) (lf 3539301) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808193998979228) (lf 729175)) (node (node (lf 47832447000599) (lf 8255266907) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 14630821978) (lf 4228259887) (lf 4228259887)) (lf 8338874188302428700867) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3227925) (lf 120407194837147) (lf 120407194837147)) (node (lf 93089501971846011145191444) (lf 14630920282) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448843) (lf 7852302373))) (node (node (node (lf 565253) (lf 139104396091565) (lf 565253) (lf 565253)) (node (lf 2751766563) (lf 3490115) (lf 2751766563) (lf 2751766563)) (node (lf 34638710399003) (lf 2064576) (lf 34638710399003) (lf 34638710399003)) (lf 102762974726248130400632900)) (node (node (lf 1543675923) (lf 132507057856721) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3408241) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 51133398278219)) (node (node (lf 118209782210711) (lf 69826438225983) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 1187975) (lf 12819226791) (lf 12819226791)) (lf 5839052867) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571364) (lf 102264782405656) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738501) (lf 128108608643239))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841275035683) (lf 3408207) (lf 25841275035683) (lf 25841275035683)) (node (lf 103916399583387) (lf 139652339056726) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573217428)) (node (node (lf 14161240211) (lf 974947) (lf 14161240211) (lf 14161240211)) (node (lf 129205167038635) (lf 3359103) (lf 129205167038635) (lf 129205167038635)) (lf 9371806279240076607646) (lf 120410684874907)) (node (node (lf 31338296188937) (lf 3195139) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 14362402902) (lf 106114751766697) (lf 106114751766697)) (lf 5436399685) (lf 8657805393)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 93696104730989123407757334) (lf 117659019165736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14027448523) (lf 7584161895))) (node (node (node (lf 1417349) (lf 140203907735727) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557187741) (lf 16644964464) (lf 106115557187741) (lf 106115557187741)) (lf 119311441748119)) (node (node (lf 117108257235091) (lf 7852433461) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 10201636888) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 119307817394313) (lf 3178765) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840803) (lf 10201735192) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 855784546461073558) (lf 131953475846196) (lf 855784546461073558) (lf 855784546461073558)) (lf 7583965261) (lf 61030211084331)))) (node (node (node (node (lf 1597573) (lf 62129722712109) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 3391803) (lf 11208532131) (lf 11208532131)) (node (lf 101716973658265) (lf 128655343566906) (lf 101716973658265) (lf 101716973658265)) (lf 14698602707)) (node (node (lf 1695919) (lf 62129856716849) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705591) (lf 5973385241)) (node (node (lf 84022336846697872777953286) (lf 16980476124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 15704563818) (lf 7449468971) (lf 7449468971)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 120407194820755) (lf 3227927) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025196665124454420) (lf 15704662122) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241787981) (lf 13134604255219157598244))) (node (node (node (lf 1613957) (lf 1135037413930401964) (lf 1613957) (lf 1613957)) (node (lf 3557105701) (lf 3375433) (lf 3557105701) (lf 3557105701)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (lf 102762974726246480931749908)) (node (node (lf 1812127763) (lf 1085498367919587536) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 104576584825608357357895706)) (node (node (lf 7896026205551489900678) (lf 115457138711704186097745982) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 11275395112) (lf 1450033) (lf 1450033)) (lf 6912925767) (lf 1004422578034032798)) (node (node (lf 10537361557) (lf 3473695) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 119856968712216) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 131407143526599))) (node (node (node (lf 237585) (lf 69826438324271) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 3424597) (lf 56628003282983) (lf 56628003282983)) (node (lf 102816351084699) (lf 16644784218) (lf 102816351084699) (lf 102816351084699)) (lf 1761367)) (node (node (lf 46730922074131) (lf 1007699) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 84628054252200188107194376) (lf 3260675) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 15436144742) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12101532535098593296452) (lf 12987084340327049003088)) (node (node (lf 4228112407) (lf 3408169) (lf 4228112407) (lf 4228112407)) (node (lf 101717107957911) (lf 131952670539816) (lf 101717107957911) (lf 101717107957911)) (lf 13893198023) (lf 7584161833))) (node (node (node (lf 1679533) (lf 140203773485263) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3318163) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100906021045) (lf 17047683198) (lf 139100906021045) (lf 139100906021045)) (lf 122609976631495)) (node (node (lf 99516339658901) (lf 7986798679) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 12080685108) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 12080783412) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 15772475619)) (node (node (lf 2214830105) (lf 3391797) (lf 2214830105) (lf 2214830105)) (node (lf 31339772715033) (lf 102266795671606) (lf 31339772715033) (lf 31339772715033)) (lf 131955422773392) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1335443) (lf 7584194605) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 3244349) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184553) (lf 139650460008506) (lf 136902151184553) (lf 136902151184553)) (lf 14698569875)) (node (node (lf 270353) (lf 111225344864161882050265136) (lf 270353) (lf 270353)) (node (lf 128104984289447) (lf 3391851) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 119311441764505)) (node (node (lf 100615582834835) (lf 139104060407996) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 2031749) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 696389) (lf 52232909938719)) (node (node (lf 981871590655615122) (lf 3408153) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740181) (lf 2031761) (lf 101716973740181) (lf 101716973740181)) (lf 100344827939109294114947140) (lf 61029808365607))) (node (node (node (lf 319495) (lf 69826572574827) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 3490121) (lf 99517145063587) (lf 99517145063587)) (node (lf 94905178124558541550665754) (lf 16913170516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311307530389)) (node (node (lf 10134659219) (lf 1085498367650955440) (lf 10134659219) (lf 10134659219)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 13745439023113) (lf 17114710238) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 12214919222) (lf 62125695672361) (lf 62125695672361)) (lf 118211393151171) (lf 6376104025)) (node (node (lf 12684894365) (lf 3244321) (lf 12684894365) (lf 12684894365)) (node (lf 65424767508503) (lf 16644243480) (lf 65424767508503) (lf 65424767508503)) (lf 7449747535) (lf 1071984270166999206))) (node (node (node (lf 368645) (lf 132507192090855) (lf 368645) (lf 368645)) (node (lf 88858040197222780681601030) (lf 3359063) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 846779546229620890) (lf 131956831289446) (lf 846779546229620890) (lf 846779546229620890)) (lf 65426780905495)) (node (node (lf 46731190542357) (lf 679987) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 1105925) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 6241869909)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 16107233392) (lf 1466419) (lf 1466419)) (lf 12101532535098593280008) (lf 12987084340326780502048)) (node (node (lf 10805829783) (lf 3522857) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841255) (lf 100067638165556) (lf 105015642841255) (lf 105015642841255)) (lf 16040714439) (lf 132506789404841))) (node (node (node (lf 647185) (lf 9372026984762366017742) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 3473761) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 999917878962176150)) (node (node (lf 7822122132367603810436) (lf 16712007896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 12483338298) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 32437673631771) (lf 3244303) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 12483436602) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 106113677893785) (lf 3522869) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 119858981978166) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 130307900334283)))) (node (node (node (node (lf 1089541) (lf 132507057873069) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 3244351) (lf 15235113123) (lf 15235113123)) (node (lf 9150449853405433594024) (lf 15436611686) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 51132995624981)) (node (node (lf 1319057) (lf 132507192107241) (lf 1319057) (lf 1319057)) (node (lf 128104984289445) (lf 3342701) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 136354006220952)) (node (node (lf 118209782161559) (lf 70927023726687) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 17046741118) (lf 16040468655) (lf 16040468655)) (lf 116561454579844) (lf 122610245099727)) (node (node (lf 1286173) (lf 3522841) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 17046839422) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 108203214755541699262988326))) (node (node (node (lf 1368199) (lf 62129856897103) (lf 1368199) (lf 1368199)) (node (lf 810740302977712260) (lf 3244363) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 105016045559979) (lf 128657222615126) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237781)) (node (node (lf 10403111059) (lf 958563) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548590) (lf 121510733373595)) (node (node (lf 48930482233367) (lf 140203706269886) (lf 48930482233367) (lf 48930482233367)) (node (lf 97318524526761) (lf 1572999) (lf 97318524526761) (lf 97318524526761)) (lf 963883583311200390) (lf 6376071201)) (node (node (lf 14832607389) (lf 3457315) (lf 14832607389) (lf 14832607389)) (node (lf 65425170161687) (lf 100066832859176) (lf 65425170161687) (lf 65425170161687)) (lf 6375989319) (lf 1908841))) (node (node (node (lf 1286289) (lf 140203907735783) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3490135) (lf 127004935774371) (lf 127004935774371)) (node (lf 33539064504349) (lf 131957099724906) (lf 33539064504349) (lf 33539064504349)) (lf 103367511405016791359471638)) (node (node (lf 83418980732527781374738436) (lf 1728691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 1187845) (lf 3288703013) (lf 3288703013)) (lf 869299194305052832) (lf 51133398294557)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 2064519) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 876643)) (node (node (lf 12819095707) (lf 3309867) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530086) (lf 117659824472116) (lf 855785096552530086) (lf 855785096552530086)) (lf 663631) (lf 131957033582760))) (node (node (node (lf 1302673) (lf 9372026984762097385646) (lf 1302673) (lf 1302673)) (node (lf 57727649128487) (lf 3391845) (lf 57727649128487) (lf 57727649128487)) (lf 139100905971885) (lf 1777753)) (node (node (lf 30238247673875) (lf 136904768684216) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 14228168788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161600707) (lf 1826911)) (node (node (lf 50031738707987) (lf 3358995) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 14228267092) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 6644342821)) (node (node (lf 1335331) (lf 3473719) (lf 1335331) (lf 1335331)) (node (lf 106115288719513) (lf 16644489270) (lf 106115288719513) (lf 106115288719513)) (lf 5839151171) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x116c58c8af911f6244448984e30b560d1c03886f30d39000e02a8add004a008c001800115aa0e1c4f68961141a295c21a830b04ae271c4e48949129a268c4bb81830e2601f26cbc85300f936561c689f792be27da6c4cd8904fe2ba46c88b149b27105c1a682aa9b231efc6b54d8f8e56219c0484d8d88f601c26c5c36b07ee0f8a6c4cb0104fe2ba409f8b151ad61f6c3ec8b111612361e3ae8d809b0b18b46c1c95d14a536060138025004217ac57c8557082e28c44ab8a7f1a1a2bf46bfc69511f535f620888fa9af7009c01280210f1e29f453f896112ae2ac451888d90aa617cc29286789af32bf46bbc78f1aeb18b46b9ca83155a29426b8c38d1adf294c6b6ca7b13e935ae57c8d69882e23e26b3ca311acb2b145264d639ab628ba6b0c41111f9357e1c6878f1abb332c4f94d5b95922b1a6accabf1551355e390867c9aab14b43cc4d538eba1e3a6a8cad7003e353e1bb8375003934f655e89c884ff1f4413f4d2d880223e2516c8f911ee103434a8aed15fa0e46473838c84ff09fc122813d039203f40128021145a041c5788b151a5a0a3c4e7895713de353c57a83731a7a0f8a1c3c38711860e426a7cd1f15da00940118d4986b63482696caf1048a015456e800115aa0c146968d4900fa25d44a489a31a83060448581829a5b09145788d41060a347c576805515ba000456a8d4900fa25d44a489a303020d6c6958d2d1a9b10d46a5c961141935262d78af91a6b2b7c56b840107ca129c2528090945b09fc122813d039203f402a80250042000456a8b01145a2bc4089898d1292268c0c0818312162c5468f8aed1a8e27bc4ab89cf1a6a0a3a6a3c35b004a008c1c688e715fa2be46a2c6951a87100447d4d35848a347c576835b1a5634b44b08d351a83122469e83e49a570cbc0f58d2a9a6b0cbc0f58a0d086a34ae22d8af90802138a694c55308562752516c27f027e04f40e48add004e00840028ad507760ef4128824d1a562c5451688bd119a34d44ab8a311a5134d601380251a2b29fc3c74a2d865e07ac02a8add004e00940118021000a000456a8d1500fa25d44bb8949129a268c51681810a6a154c5178a3112c2255c50689ef1a6a10d268ac32f03d600940118d15145e28c44b08957141a27bc6a08435070e2bd45768af908c610342714d41865e07ac01280231a6b116c57c84e3081a2bb4690c8e5071927762a9842b92ba28da13fc245061609fc69a82510f962bc40e489dd085610cc09e80fd1a4134fe2548b1c8b8714cc32c85c30f3134d613f81c9061627742158433048a04f407e8d3515e234843df8b1511f234f62008af89a7719644998d3994b634de55f8acc9a4300940118021051e273c4ab89ef1a4134d609f813d020e1f446954d3395f234c620688f89a572b7401380250042001456a828f13aa257451b8d299a2a154c03e853512ee346e55e8a2c84ff072418589dd085610cc122813f027a03f401380250046008413f8d1b15e234ac5808d29162a347c576838713de255c5188d2f8a5e154a389c8ef0bfa1c4c29986589a5b009401189ed1a430e1c6908aec9a532bc4185824515ba0094011800315aa096c69489c89a572bc4185824501fa2b74012802300022b543278113131e34a64a6897700fa2c5468f8aed070e27bc4ab8a311a29346e0e4830b04fe04fc09e810704a2346c58a4d278bee18b2692c85f116d346e19789dd085610cc0f58add004e00940118021000a2b54692807d12ee253451685351a36154a692c32f03d600940118d151a3728c44ab89ef070e346c5764d15804e008468a4d2388f2138a690cb151a3f0dac1fd83e29a3b1f5447b4d1b95f210342718d1988f22c6268bc479122134562a985b30aad277602b8055000600040c082bb134e2a844ee4d1386b20fac128838d0f3e34464f68d0f95922a22686c8e31a17145c3c74d098eba1e2a683c9070bee2362674c59d19d1341630386950ced340e09a83c29a030c0c15d4cf78bae33da67fc8750bae024267ec2cd101133ee3af880d0fd933e612f87d90f712a565648a9499ef0cac0484cf58ee60072679c57b059a0072678c75f0fdd33be2cf86d099db2b244e64ceb87ce0f7c203812a99d3167c4874ce791be11143664ce5857e1152671c4b7096a0242670c2f11221337e3b988e099bb219449b4cdb821a042c6694cd987821e6c66bc9ff19ab2ab45474cd384a60954643cc8700113346065862a999f032c1c64ccd83261b32665c95b1505332608383c2998f09441e04cc58a2e1e22661ccb714ad330649c8cbf8fea244265ec7270e4a024265dc76f11c132e63138cb792c2292a65ac7bf11ed325e0048231192d32ce30b8615003932c63768070995f11cc6484cad86f20dec00e4cab9006202417e859f00e132a66488910994f21c44378090994b25d4651c05d12d325244b44ca1906a1e6a4a1c9430011327e3ba857b100d32763ba87770039326e06d8c998012325e02e89431582259a64acac913f1324e54487989923208c4108070991f0db4231845298fb237463e4c8d91da123c4954c8b91de1e62644c5750a0d321e03e8947158625d2642c97500f9320e27d84f9100132063088613003931fe08f867898fb09943dc4c7b846e0eaa63ccc590f82319a63bcc350d02310a63ac195001601c2639c02b017206bc0ca807f00e1) (ReplayFast.packedGroup 6 0x11a430785af08a611541bd82cb19e6024439186d2877f015c5808003027a07ac0ba80fd15be2b5c57c83bf11162c74482890312022bd45828b0d0942127c30780911a671c7c660c5790da5222e56f8ad7094612ac2568af5012224243948b0d194e24da1dfc8c5117a0a1458e890515ea2c64647846915da114c6d4837315e10a166998b051216241c57a8b19161a11a4660845480af07ac445848900ae2c5457c813f9b22103468c84dc80af222c2448b01027e04f40e480fd00aa009c01280230042000456a8b1515f2015c57881130802367c4c683e115da25241ab88df071a268c4f789f50306255c4ae8a3114a6349c57e869511fa19e43df8d9880af2be42448003027e04f40e4817501fa015c02a8add004a008c0108001077e0ee46a88b091b662c74247849515ea060464789a115da25141c689e713de255c4e78d8715d20a1414587d3067536ce0f58025004600846998b051b0e2ba46d98aed071a27bc4fa895712ba273c529828b1a4e36ea6d9cdb3081a23ec4e7869512ae2bf45268d269b0f1f646b44d5195f212240ba805700aa2b7401280230042000456a8d51163a123c24a8af5030226844d189451292279c4ba807d10a21c3c6c38ae9191e2bb41c689ed13de25844ab8ac7139e24a414289410675361e6c38af89aa307ac0128023004234cc5828d8715d23714576838d13de255c4e78d509b8b0094010840d11f61f2c34a828b15fa275c693895f14a9361e0f5841709c20d3458888f90f7e361a6cbc85f127134d6378890e9a672b7c56b860f0e421b34369867d03d224fc27e859d0b9e329c2bf488b9602000c09e80fd162a222c45d88c31a662c2469a83c115e22be46c88adf15ae007c68f8d9f04da09ac2538c81012214f433c86951ad7238c57e4d3593f225844e68d3515d20094010828b0f7e36cc47b8aed0d2a239c57e4d358fb235aa699c88b118622fc45d8b151602000c09f813d039204cc07e805500022b543ca8d3315e2044c6bd898d131e2c744a4894d134625dc0c081831a6a1c1457c84011b82365c57688511a8e24cc6e1cd5b13d934d658087951af62c7445f88bb15be2b5c2028af90e0a365c2d788511a6a24cc1308ac70122258425389ed1b3e36d66a38aec9b2f2b7456a807d10a624cc5668959151a36dc3cd4d9191ca2bb2699c02500420f044fc8961139a34cc5748d518f960a2a699c3c113fe256c54789f912c229f45178027004a00846c8879b15f2105c47c87db1622155c443878c91172c0458a8003027e04f40e4817501fa015401280230042000456a8d3315e2044c4c5898d131e25144a4894d13ce268c4bb81810306222c46388cb1b2e2c246a88ae915f210046da8aed071a27bc4fa895712ba273c529828b1a4e1efc57e8dbd8d2a23f26a8c4051aa1365e3ca88e9163a35ee6bd8dbc9117015c56e8025004600846cb8ae91b862c2457c827f163a1c146e28aed06b60e344f689ef12c2255c56389cf12660a14145888b06120cea6e2c27f163a2b7c56b8add004a008400f8ad51a3e367c136826b094e320404885af0a7a01f433c869515fa349c5258a4d12c2255c56389cf12660c24142427f880212a41f083e511be09b413f4dc395d204cc02b8add004a008c01087951b7a2c743828af91b822bb41ad838d13da27bc4b08957158e273c4998285107a214c19d4dc188022b5c00f836b1a3e367c1938271002e083c1d383ab08ee35fc07b4dbf87f623ea6dec1eb15ae2be420084a907c20f942708375063609c26cbc4051b2e2c246a8c2650fb20f8c6a8853b18f9365e56e802500462b546bd8b1d15f21c146de8aed06b60e344f68961158e24cc4288d969b7b2b7c56b8add003e2b5468f8d9f04c209742538c81012216bc03e885312662b1c4b08a4b1a4e2bf468286950baa19e2693c0270046349a6bdc40503d62be425483e509c20a5c47c4d33804e009401180211a66231c46488cb11e22c246bd8ae915f236d4576838d13de27d44ab895d139e294c145862d1b771efc57e8db98d2a23da6bdc027004a008c3ec8d8115da0e344fa895d14a618b457e869511fa105c57c4d339b522bb46bd8ae91a660f0446a8af91b6b10346da8db78f7e23e26dac027004a008414589cf12ae3452699c025004227e44b089cd1a6536ce01280211a670a2c3df8d329b63181c33c4d7b9b522bb46bd8b091b5f1f646c04da9804a008c1ac838d078232544f64d81882223e26bdcaf9082e36a458e8d7b11aa364447c87db1b022c426bdc02700460f046bd89f913fa1a544b0895915fa292c56686311b5b1d2c39e892c9b532be46d4835906c22bb457a8dab8946323a6d4c02700460f046bd89f90d2a258457e8a4b0c6218b436a86d70be62c146d3c7210d99369653f879b1b47255c5454d7b9b221d746bd4da18dfe19da6cfc36b07ea0f8269fcd3f07c9366e391867c9b130d34271427f95be2b5c13f87290e56024213fcadf15ae19f429e87b3012212b449e400381fa072409e813f04fe362408380030f7e2bc45748b151393101447c400395e2193c574824503d605d40998adf15ae00940118b15080a347c1f183e515da0d5c46f83731aa2122457a89c9070e27bc4ab8a311b362c2400189051212242c58e8b0d160a12e465e8d9d8af61b4a6cdc02700421f6463e8d998a4a154a4e4cadf003e)) (q (ReplayFast.packedGroup 6 0x341456a87290e56256c048899b13e612ac0a783b703d604fa1c8c3bb15da350c5788359004e008c01088ed1bbe37a41c88afd13da27bc4fa896112ae2574563899714a6053c6d6862895ab23dc3df86070cf214940138021146a154a4ebc4f70a81274647488511251268e0c9845892bf11e4489494992be275a002cabf13a1000e6ad8a7c80030014000810715e205d46e98af880032c5434981c9000a35044d18949131a2b5400081131602000c6a988cf119a22f4013802500460fa41f68aed15f20eec47c86950f7e35e26a9c8d1119e22f401380230042053c4cb895713de29343168afd0d2a0edc57c4d218cfe23da002c0051629253601380251aa51e4e4128de080ab12a46cf400580060014345810715e203f402a848919e62bb457c84011b320f9457a842711f225341f8879315d225841328a891c150156002810715e2000c34580fd1a420fa402a8b1d15f212a43c98cf307ca25845768a8907e223e457487d91c17382c4778b0893bb2774548405581fa000c002810715e21a2c69083e915f21e4c4b08a89158e015457683f115d223ac47c8d870f7e1f6c5848b110a5e346641e86558eba1e6202ac8eb01fa0dac68f8cf3048a129447c87bf1c162ba468c8b090faa2c444a088eb0392009c0128021125a015432a8d290511346656b879504e2083c68c83a69c171efc1228265161214bc704c75d0f3d1e4e1f48a2f0f262bb41f88d2f15d1381e6a88afc9a5f373c47c479394fa28bc4e68027004a008468f824511f21efc6e78ae9051234bc58487d51622155c448878d8f1a22fc3c94d2f804e00846974dcf8f7e009c0108dce9ac7358c4954d218042008c0a7899b12b6274c51a8d9115da25344cb895713de009457c84011b322bd42148d209b3312746cc4e0584ca1eda6c8c027004a008468f83fb048a23e43df8d909c070dcc25984529c0325345764dff8e1625d6475892c80ab015456e800115aa23ac496892b0e361c5418489749bfb37944e74dfb8bae22da6fcc729028721cc49b400580aa07240008ad502860ec4089898d1292268c0c181811602000c07e802700422c540028489084e33cc5768693129a0fa41f88ae911f223ec3df87db0d2a2c4457e85eb11c6349c6b385569b1f24a46a3cd5b14e1253601280230042053c1c383b5132d016649c8d8f1275001658a80550392000456a81430762044c4c689491346060c0c0898f129a25dc51e8b01000603f4013802500461a4c6a383e915f223ec34a8afd0dae17dc3148a4b149a294c4b0895712ba298c5638a7313ea001458e84a919e60f841f28aed06ae0fc4473838f11f22ba422d829709b5001602c8add000a2b5438286ab0ea61d444a085b1162201f42b3884f11f224cc3ea88e9161137de19380909beb256453a4df3996e2b1a6a3c027004600840a7899712ae27bc5268d4715da36fc34a8afd0dae18a26f8c7cb0f1d050e580800315e22be40a183b3077a0ee46f88b148b6f16dc4944df195f2009c012802300421a4c0a789971336255c4ad89ef13a628d451687bf1bdf0a2c57485570fb637aa6f6ca1508c10eee20688fa876f0094011838d11f6103457643b5958a27ba0a1c003004600841db8143076a0eec349814f132e266c4ab895b13de28d458a8dd9145b00940118a2c9bb3009c01087bf1bb2155c6f5c5eb16210e4601280231bd223ec57e840d07222bb26f4c027004a008c68286ff11f623dc20687bf1bb22bb458888e5071a27b44f9896112b62b1c541892d126622143c943b7804e009401180211176232446583b7162a1a4c0a7899712ae27bc526838d0c5a2bb457e8de3881a35fa0a1c003004e009401081431bc60fa41f78ae9162a23e447d8d870f7e1f6c34a8b0916222bf42f588e30eba155c3c78de7946237965628a7e9bc7009c0118021029e26544cb896112ae27e452683c11186235c3168afd162a1a546ef41438cfe050c6ef8b149bc3209c0384ddf804a008447d88f7081a105c3df8aed15d20d6414583c11bbb32544e6499d94f626726edc54109ee19124d0cac1134137663ea87db161209445744dc78daa369e22d89128c63183c6d346298c522304318497580fa060c4ba813d9586268a02bc7d51621000e0ba80fd027a000c02b810715e22be46e38dd39ba612a424e8dd7963a37564828af49ba72c6456f8ad71b9a2bd4482890912162c745868b05127224ec4388cbc9b9b0dcc23484529a8301540008d409b8f2be457881eb1b8e1224254849d163a2bd4475870b162a373458c4dd1804e009401088f90f7e0a2c5748dcf8aa614bc6c38b089b9b1004012802311f2372c576835b1a421efc012802113da27bc4b08957158e273c496828b12822ba43ed8b109b97100447c801f08f20dac68f83a709c6083c14a82f30479371e57c8af1162a10041f083e506ea371c58c4dc98af61b426e3cadf15ae137427088f908f60c6c14b83510faa09c26e2c843125136ee23c83f509b936ce1a684e09b5311bc2294d9986e60f826a8c027004635426c8c28b0aa62ba42978265161135462fa862c99e70dac1fd83e0886327cc14583bf92b6274a142c8d913da2b24558405783d607240ba80fd15be2b5c02a8add003e000456a8b0100ae0efc244843115ea06044d1894912ea26340898af9050a2c744818901092a2c645828b0d00fa) (ReplayFast.packedGroup 6 0x259c02e4e4d8ebe028c050880b101a2e4c45c885f0f7e1e645c54e478dfe1c147234e4b8bea392606c862a9c8f1b245c349459aea1e224a1c94512853916244845b09bd390e29786589c8322e45c94e3f8a2e38f63c48d730c4d34ce3078d329c770ad415c86ad0d5605ec0bf85630abe326271cc8c7117608bc71a8e379aba1e2a71ac8cb1176036411783f1071928ee5608a3a9c6713e42cd85209c6318243664d359c5e36344128d349c5f244c48886f30f2538b606081289c5709941554d8d88fa3632714c86304d21eda713cce90af9389649b893b095a33da6ebc53d1bad388e308853b1c421ed433e886310c2049c0484e21803614ec3da87b910c609ba70fc5a70a41382e3e68e0a9c3b1f0461e4e1b9c36219442f8091165e1f2c5a74e1b96d61f4c3e58b9310be2e2a70cc03d008219f45a34e17972625045cf4e159c22209c4128cb100e2384e23e89129c23243c488847b1961383e1f88045029d383662386951871382e3e88bce9c0f1f0c3e88bca9c03183c36986c90cfa02fc377819499631bbc6584df5895224ea6f7c479075136266c489ee9bd71a5c6d84de1837216ac6f04de9869a136a6efc3470559376612e83e2946b2ab451a4dd790c21ed26eac2450f79374e13583e29ba3123c6ff4dcf8eb609143db4dcb922624443778c909ad7104c47c4d278ede1ed23a6cb150e9a349c1f4800115ca35ac47d4d7b848a0f8a693cdad00022b9469387bf004e008433f869b0d322bf45808d7b1aa137064b08a570cb136b61f488f89b231a6447e474d962a1d3457688e500022b946d68b011b22009c01088f90f7e23ec33f8dc11af72934528895712b628c45418d7b0aad370633f869b1c0d36d642c89369b5b0004572869911f600045728d9188322be26c4cac5139d35ee68a8dea9af32b2453e474d80022b943a68d411ad71a6c6b54d638e1637fc6a9cd390cb1352655f8a5a9a5f330c32c499b9592295a3a6cd2f00022b9420980fd1a9223e447d869b15fa35445268a5112ae256c3a6899b15e135260008ae50cfe350620988fa9a7f104c47e4d2f80022b942098b011a571a6447d4d299a1e29f268ac7bf0faa2534584400180022c52510c07d093225e45508a2095ab09143d0497d890211fc4be498b8a5e1e622dbc98b158226ca2dac5b50b6d274e2048d8892fb2094038495586da118c1d3405780fa25544be40018d2603f402b810715e200044e98aed1a2a0fa41f88ad515f1345657889d315da234445e802500460e344f78957139e28c457c84011b32374457a8245120a34fa4e9ccf307f62be46cc84a91bad266e4e98a351b21000602b869300020fa457c899b15da0fc456acae9141b009c01288f91b9e361c3df8a311612255c3ae88e51a29266e07e8057020e2bc400083e915f204cc67984a706d62b7c58c84791b960ea40da81f89117000c494455195120ede5648a2e80030084011869301fa015c0838af100022be42008d9915ea0edc0a7855115da23942008d9915ea0d6c47c87bf004a008c010838d13da27bc4b08957141a273c5188dd11a5e091457483e5051e122469584368aa3015c0838af101fa1a4c57c84010042008c6cc8af5076e053c0f58dcb16310ede0128023132e266c4ab895b13de274c51a8d911a922bb21c8c5fd0e021ab213fc8dd1005015e34980fd1602015c69488d1119e22f40138025004609fc34a8afd0c5a2934529895712ba27d41c68aed15f210341c8855111162bc458e8d991ba909fe46888bd15f20edc4f989f512b6257456a8a5304fe2bf202bcb010d2603f402b8d2995f2349c34a8afd07d2009c01088f90f7e350457683f111ce2ba46c387db16122c442f58d289a830fa447c87bf15f2349c34a8afd0266009c01180211a8218a452689571462155c2f58b110fb61f545748dc107de2bc26a0c6d512be2c62694c94d1bce155a693c3e911f532d65268a2d958a29ca1dec8e9004e00842f587c7107a358c2ab413f9bea28ca02bcb010d26000407e813f0d2a2bf402b848915f20e4613f8a4d14a6255c4ae89f50aa22bc42008d9919e636d457a427f804e009401186290daa2c64489890f08b611e44058aed11ce0e1c31689f311a6256c541879080af1a5457e8057163a2be4013802307220ef43148a4d14a6255c4ae89f50aa22bc413f8d7a8aa31d3447c8a2d081a15423a6ca31139e009c01280210f7e37646f740578d2a2bf457c80270046008402b8391077a1d343148a4d14a6255c4ae8a3113ea155c3df88f9145a10042068af10aa30d6457640578d2a2bf457c8027004600841c883bd0c52292c5268a5312c2255c4ae8ac7146229cc4fa80570dfe1d0c3828551160a1494307867c80af24b43a788cb11d217ac516805716110ef601280230daa2c64489845b08f211a45768af5070e0d6c4f8843712b228421c8c027004600840a7899712ae293431486d51632244c22d84791c0104fe580869301fa009c012802300422be41dd8d4315da2bc41ac813f163a0e441de8d2715fa239c1c689ef13ea255c4ae89971462294c0a786290e9232d42ab4d27804e009401086070cf223ec47b8525082e1efc5748d29051504fe1dd8aed1a862bc41ac8027004a008c09f8afd11ce0e344fa895d14a6349c3168b050be61c8433b413f87762bb46a18af106b22b7c56b80230042))) (q (q (ReplayFast.packedGroup 6 0x18474e8e4d172620b4406878b14fa29fc4b0895714ae2a9c766869b16ce19fc7678ed18c9e020c03f8e6716f62e1c39787011bea19740838b729d9f23cc5b98b7b08023a42766cb93173e385c7494e4d81262e3c3af8e77077239345cf8ecb0f1629f44b08a891d4623e2765cb8f01460284041808110162c8c3ea8881116939361dc8e77012619fc5c780a3014223e43ea8b8b0a5e3ab44b08a7d1a12202c45a8b9b1066243c72686e9151e2e1c4ad870114ba1962756c52f1cee2e3c3af8a57151219643cc86ff106624da1dcce7701262e3c3af867f0146028447a8b23116e1e2c4198a7d12c2295c5448ab1158e0ee45cf8d251d590ee6480870b11b224cc32e83b91d932dec763c40116e53b1620283e29d871d7c7614ea581262e3c3af867f01963a945b38ebf16fe238c5cb869917063b0e2fa85170c5a29444ad8a830f2234343df8b229d832b244f64ebf8d362e5a75ec45b122d3a967528b9a9d771c2c5cf4eb98bea18aa75bc1ed0ead3ab64c58b8a9d4b3a940998ead172e018c030805f15c62444489882d0c7e03ec07b8017003202f41b888e11ce21de2756cea51d5a3ac44894ea38f7e1f547518b8a9d6b09ac3de4eb180c6017c7584ead971e1d7c04981331d4a3ab4065867f010601fc031805f15c6244c36a863f16fe03dc4718019017a02e42bf86d30e6a2e5c73087911d6735cc3144eb18c7e1bda757c57f0da53ab6752880b12222e6a752cb970266032c0498b8f0ebe19fc041806300be2b8c7528b830d2a39845bf80fb01ee238c1cd8017003202f405c857f1d5a1e44541895b14a218b431485f70daa1b445c34ead971e028c050880b101a2e4c45c87d51d553a960998b8f0146028402f8ae317363a94405880d172622e448787d50c7e03ec07b839b002e006405e8eab8ef22382752cb9b1d4a23947368b6e9d4b04cc7524ea7910222da752c45b1736193c0658093171e1d7c33f806300c23a943df878b14fa2a0c4b0895b14ae2a244f9869d0c7e3a9c5c587d51d5320b44874ea78f7e23bc297879f0f3209144198847106a2e7c5c989370fb61bfc5b586590cc2094446b80fd16e60e3c68f8b6e9d4b024c5c7875f1d3a1e2c541895b13e63a7c47c4ea38a5e3a8642387989d3f116c06583e907420e1c5b74e9d8fa21f0c74dcb6b1716361c5bd4e998e1624a2049c09316f53a56022814a996f32dc5584093972e024c20b840d16d608bc5b74e93901a1e7641b8e8c81272e3c111875f0126255c5458b970f3a3a545b5822f16de028404f8e9309c53a5e0838b669d2b028404e82a3055a09143df87db0fb22e4c6508b8a8f3b2e5c11180a1013e02745bd879d16de08bc5b58417055a1f642708b8b11d223c45cf84a916e51e762068e9117061a6434a879d1d2711e45cd4e918142027c47988eb16e62e7c25484e09d1f0fec1b583a69d1b17ac4494e8b8142027420282ac9d1314bc3cf4e878912123c26f846916ed3a16423879a9d07143429385529d0317fc4a1409381262e5a73fc80b122d39f6128879e9ce71b8c735c5f90bf63262732c36f06e2007256fc75f102214643c4479d80be2b8c1d383af06e203da049c79d16d608bc5b78227045a2acc53f8a4d04462e3c3af867f1cd6399456f8b830d321a545b38b7f0fa2238c3c4880b10222e6c48786d50c52189c2fc809295bf19fc5c78adf16fe2e6c737863f1ce639b41d34e7b8faa23e2739c39b122539be1d78e6d88f22dea720cac913292b7e3af88e30bea2b7c31680cb07552c8e05180a1101620347204adf86d639cc4798b7281272c8c56f8093019e035c64c4e6b9cc21e1c284879d16d608bc5b78ab30446145c5bf8e6d172639945c1808300fe018c030805f1cde17cc2fe8e6b170e20bc37489130c9611bc1cd80ed032a1b442bf850511c139be5c18e770d362e3c3af808100fe2c9c03180611cde39cc41783ab074e18dc076846f02562ddc48488d906c22dcc1f188f911c21f5473cc21b04e139de47588ef173e2e2c738c7d51a4939be5c78e731cdd39b63ce8b6b0a2e2dfc7308b830f0e08bc5b78ab304462e3c3af806300c2220c4168e6d1ce22dcc4798e731cca0e9c5cd846f16ee39d6484836111b139ce1ab836d11b224245bb4e7187f60dac737c3ab0c7e39a2736cb831cd717f47338b869cd3243c5cd4e6797361ba44874e65881a2dea6accd5913311e7611180a1013a1e745c58b970fb20ab4731c41716f5398634a851716fd251e56189469cbb20e4652cca500f9396608383c48f3b29fc5c7875f0106020403180610f2a1e745c9882d10f6203441a87c11cba1e2472c8b97010601fc28b8b7f0d2a385c5cd8937121e397e374872e9cbb1f04111867f0142027445d88e511c61e1c5cb8b6f16fe104434a82a31706091429785eb0f3615442a74e598f8229fc3c48b970f82145c5bf8695170614bc2f58893154a2b244778c928f3b088c72c879c9cb71fbc3f6858d0ac93966050809d11ca2e5c5b787db08220ab23cec0a301421f0c3ce880b11721f6c5cb4e578bea2e0a72ac0d507151e7653f8223171e1d7c3c4851716fe1e745cb4e53819a334a3cec0a30142027434a869b0fb62e0c5b388b7054e0ab429788ef106609141f4840508221e745b98b6f151e0d64083895b13fe0f12728c35b16ed349605180a11a49393e37f86cc92cf) (ReplayFast.packedGroup 6 0x23ec1f480a30142020403f8b27116a24e4405848907962dcc25e825112b619e407e83c713f2258453e8f2b16de35041b681291e6b3bf44704f2b91ca08bc684495b9716020c59385250a821e7c2808a8f11c2256c1ab89ff07810f2e0418b2707a60f2c33c88e11e1714042a04eed80c61c8402f86fb1dc22e3c05180a1013e3bb479988b51272202c48684890952128c2718b7316ee3cd41b0875f07d21efc5cb87db081a2dac5b7825111ca08bc1e0878b1af335e44fc4eed8e42017c03186fb1dc22e3c05180a1013e20cc49a885f09c2137c5c5845b121a11a423c876511722ddc5b7835b172e34463df83e90fb610045b58b73045e239412883891a221e6a4aec06300be257477687210ded3bb6776895d16fe028c0508f2b17263c2c40d8f3b0f7e22d45cb8b7b10ae1f6c5c5891116d6116c23484790eba2ddc5b7835b1e1e0fa41f888fb0d322d9a79fc22f0f1d3cf634c8d409e77206c79cc0a3014222e279bc0a3014223b44748b9716e62e2c3ea88f711f222e476c869907f6202c5b58b6716de1f4471c4f0b8daa028c0508b9716f63cdc47c88b9082e202c5b587d11e153cde36a80a30142027c04180810f7e1f6c3ea8b6b110222d4405890d1e16138a79acb8b1e622e5a799c0a3014222da798c0a301421f5445b4f2b80c6017c37b86b7173e2dfc37f86d51e553b364808ecc9e5f0204030801b0eea20244708373059d3cae4a0868d1e4229c4539896112ae2b1c5268a7f11c63cac5c78901106e24a44648edc9e573cac28b87cd0c4e232446989290f1220cc41e880b10021dbc5c54f2d86ea0b3a795c8cf1db93ca640587889e4f343c5254f2581b20e32791c2510f353c863468f1f8bd61d3a78ec8830fbd3c6e12888d90f36368e6d18ab29e330f0478bcacd1e2b2afc4fe4f13959a3c4655f8a8c9e1f238c11783891e1b35746864f0b8a2e103420c8b6f16ce08bc06c86911d661e32784c48912653c0e3b788009ddb018c02f86fc92bb020c03f873500fe020c39786b712ba1bfc7768b9716fe1b5404f809d00fe2c9c02f8ae31b823c0c00b836f06ea03e40988f0782d21a72781c8f917061a0436a88e31c9a3c144348f029e0b237404080611272202422482ce9b8323745bf8b830d02020459388f50d3a35ac203841b16de2dcc47388f31e0a09bc2fa8ec90a2e2e2c31387b9149614946e04f0591ba2e0c5bf8083164e006c10c853f0f723c0e7648b8a9ddb2dfc4718eec9e03297c779ca7b14013bb6779807f01061cbc35c895d0dfe1b547764eff82ca05740644efd802e00643bc4efb94b22b145594e679cce23e406c841916cd3bb64708b8316fe01fc5938b971dda32ec52b8ea51cce032472688f902ba2d9c09780d907f62dba726c7bf1c993bbe1288b6a9ddb2e2c5bf8b830d023b2647785f50a5e145c32c8cc30c4d33d63df87c10f8a23e45c98b6b1dc2106c2088e6716ce03645b74a57964e2b8c3b88cf492bb2e5c47d8eed17062dfc37f86d5013e02741f48eef16de295c5b3816b080e106c0658b7316d60d645bf88e7170608bc1c689f512ba294c3418eb89a5f34bc75c4a579dde2dbc47385f50d0a036475c8a4b12c2295c7758ec89df310045bd4387845e0e1a775c8f31dd53bbe2fa8dbf1dde104c5b98b67020e1a1432e8a5712c2292c77bc8e31db93bb65cb8b7f0daa1bfc7768b6f11ce03f47798b830bea01fc5938ef716ce04bc095868501b20ddc75c8a4b12c2295c32e88eb11de2e7c5c588f711c223ec3d183d312713bde04f809d00be2b8c77b8117080e03e40b94ef7813e027403f8b27026202dc0b98ef588322dea776c09f013a01fc5938eed172e36fc097841302e53bb603f8b27016e3bb40984ef380c6017c35a86f69de3239c7254eef91e62e5c1fd8b729ddb36fc5cb4eeb820e1972772c96101fa3b92774c05f15c602f407c4ee7949623cc08389611dcb295c32e4ed79dae0e2a771c8fb0992020403f846f1b7e12f2770c0a30142216440d88b49da72e3c3af80931c9a2c8c3c58a7d12c22a2476580a3014239dc69288b7171620cc4c54ecb971e1d7c0498e4d173e23ac480870b11162e4c591878b1506256c4f98a7d12c22b1c05180a1013e22dc4198933091223e45bd83e90772103426f88d716de116c1c44e4d81262e3c3af8e4d173e2404475870b11162e4c765878b1a523a8a748c6d5121d39365cd8093171e1d7c748878b101620344878b931cee34345bf8e4d0c663b4c2fe8b869d2319fc53e89611d2239dc3ea8b8b1d5a17cc2fa85fd16fe3b4c5c34ed18bea189a748c06100c620b44878a7d12c2295c47a867f1dc22dfc34d86e916ce2e1c2fe8ed11d222dea770c6d51506256c528867f1dbf17d476ec5170c4d3b6e10a88e09db3028404e84051c553b5e4cd89ec9d9b20dc4944e9d8c2e0652733ce9d1ccd3b0e37486c891171d7c40688371282222c3c54e679d9a17f45c388c90be62e3c33f80931d862dfc7698e6717253b56001878a9da71a6c5b38ea50cfe2e3c03f806300c2017c5718ed3105e1ba432589130a3a13e427d80190da2238422281949da71d7c05180a1117222d43ed87d510662dac5c580450a5e1e645448961145e154c284864b1d9f1ba45cd4e679d9a17f45c38b8f0cfe024c7618b7f00c60184441882d1ccd3b365c7867f01263b0c5bf875f00c6)) (q (ReplayFast.packedGroup 6 0x3e761e98419099204a471689111f321fc447047ff8ffe1b4a79fc75d0f8a3cfa519cabf1465280e5128a029e5b238440088030af608747964f338732183c1e5808100c22b8c593808300c614ec79988e1195a3e34369857f1036215c401821d059d3cce3d287af1e653e6e66a87989f33006405f8eae9f2f24044954f958ffe11627c9c83d106e2e2c3b78b8e9f2323741cc808100c22b8c59384891f222e7c2478b7716f611a422984510326087c64e82d09f2312247c7c3cb12753e3603f805f1f1703140ca4d4f95c62c9c6a74f8980fe017c1b9837703293e1e307867d024a0dcc1ba8e010af600727c2c081010623841ed83d90f7a24ec43e4f8390d224da7c0c36b11c13dfe05f84528733017c03186f707322e5a7becc9d11c13d2e42f89369d8f19643cc8ec199aa2972731c5410032006c2808d3786fa23824fec0a3014220cc42388b510362e3a4aec46f09790e665cd83990796018402f89fd173e24ec47d88f7126e0fa43df8d3710be25743ed889f17162dac488845b09923b8c2418b6f096623941178b7306b223c412883891d82258269bc937127623ec69b88f711f6398c3ef4d3780c2018c434882d122234462648b7a93fb2dec1cc8b9b079627f45c98d1d171623a474b8b870e0a240c48d8e87126634dc6884e878142027c2448e871d8e1382688ca811736348c5b78399014602845c5875d1e96244445c845b08d22ddc1ad8d1111f53d2e6918b6f0142027c0408083121a206c2718881082e3d2c5b54e978146028441988b51e62206c5c58847171d27f65c38705120625045bd8d2316de23ec1f4840116e623b41ac8e87125a2b3455f89fd07863a5c07e8d0517053a1e050809f1d0d3dee20d8b6a9ef32b3c5568aab1d193dde3438f1e9eeb3c4c4944f7384a201141454f71906620027b7c48907bd3db641b8f571d993dae5568aaa9ed31a1c7b3c52f1ecb17ac2a74f2f86da2382796ccad059d3bce1b888e09adb181c33a4a5394a635b41c54ebf901a25da758c83d0a5e3a6e6a989289a47028404f840d1a4539be00b801b0c3129e664a8a4a94b7116c48849778ebe1e2a217c3c319b60f021dcc97700f90e665c3805f00c61bdc37d8eb11d7e18cc33f83cb0daa2d9c5cb8695170617f43808399173e240c52d83b9173e23ac33f80a301422e2c297865914ba297c5568a7b151e2b442178f33116a206c5c7875d1d4510be5cf80a30142027c040808310662204499881b091222e45bd88f509c10ee647589030e0217f433f80a301421b5479887d51066215c47c88b9171e202c486875f07722dcc7758a5914be2b1453d8a65152e2b4435687ed126605d4157842f091211545bb43b98faa3b641fd8b6b16de1f4447283b894b72e7c47589030e0217f4040806115c62c9c5c98e170bd61d3c53a8a7314f22afc5628a7b14b629945688eeb0cb21aac4948ecd16e614bc2ac8833171e2e2c3b78f2f11c220246568f2c87331a545c1867f126e24ec4198f6517263a6c7798399171623bc297865914ba2ab45478654873323e4030806310d21e8c41688e11c9a24444728b6f073239ba779c4890d2a2e0c33f8b7b1eb2128c5b98b771dd60d8452f8ef31d2d3a6e3e387d31d353d96419885f12ba2e2c477852f0cb229745568a8f0f861e627b1c8331169351e6a387529ec329ec53c4f5f8032064c7574f5d901a1e2a7adc8df0af6327c22786d29e9f027c04e84130d363d3a74bc8f307d2106474b83c29eb3028404f84a91cbf10042704ced933629c21e5c3cb1735257642f885917161d945c743cb87962574041807f1cbd2a2646c828b19da2ac21e5c3cb15122e6a7abc8931eab2b1c5648aa49ea721fc4004f5186da114a7a7c0f102e53d3624e8b769e97028c05088f70f7e1f5445a8b8b10163caa7a4c949051d3d1e04f809d023e3d16203817095132574041807f0dd21cca4abca7f1a110f2e1e5805f00c61c8437d895d1512255c5cb4f43906a3d063b2879892af181c0418b2700be2b8c34a88fb11ee255c5b5841b082210143ec8f410cf2275c2a08649003203d27a0c07f164e018c5718129003202dc28e864892af1a544ab82771e0b1f7c47b4eed88b63a7e405891093df122449c49578d2a23dc3df88fb07d22e4c303805f15c617ac5bd8401077610645b98b6f16ce08bc1ac8693008a3a7c4f789571462155c2aa85090a4a192433c80b701e93a7e050809f00c601845718389071a116c065891109be192441689350a3a13e465d801b1e0925665398a7512ae25644f78a33071a155c6f5c0cb1e852a264ae8b970d2a23945b783bb16f525864fc8a8907821e6c244895b906624e2210c11f1bd5107e20f80f108410f2e02f80630e421bec4ae895b12c22e5c34a88fb0c0e1a5447b889f0faa24e45c583cb11e22dca4b0cee10e42181c05180a1010201fc030805f122222d449a885f171623c45b98b970d2a23ec6df840109060dcc4708efd1e89256e02f80630e421bec7708b8f12ba181c040807f00c23bb45cb869511f623dc3df87db0faa2dac5c5876512b620cc49a889f12223d045b7848311ca08bc74f896115121e6c3cc82510a4a2dcc33c8373024a23847a2c19708b2087c1684e9f93da29f43c78e9f1e8714243244f4180c62b8c1c983a111c2192427d851c92b72e3c47b87d517161d943ed8b6b0f7e) (q (ReplayFast.packedGroup 6 0x39046258c0b12120d6c29787c311b2368c3cc4f8791b22adc5598aad158a2a6c52c87eb0fda1c4c2af82b51f113cee419885f12fa243c412889f1016116c284802f0f2611cc7c388ef1e753e2615b8ca492e72b044b94f87805e14241bf8c59181a23dc47c835b0c6a0fa428e8019003613ec470837d080a2f2c703822f0f123e166ae83889ef7376c412880b0be623242fe864b0a1200bc3c98ef903621b446248f3b8a5e1f0c6944ef989f215fa694c7991a521e226edc02b03761e4a4eec8d91df619624bec9dd11ca244c48788c1117e25f44718f0b1bb63be24becb1712fa2fa26edc90f113e244c42f883311ee23e433f8ddb15de2f8c3c9852f0f8606c473686ff0e0238c45f04ddb87421204208879315d600bc58587c50c9614bc3048e6d0e022c1a4eec8c1117e219c432885f10662d7c6368c5b0122238c4728c371bb62fac79d860918a2277433f8e418a5e1f0c3808e6c93bb230c45f88bb11f623dc6df8d4113ba0fa420887bf18022ee42848bd3020e1a2c3268251008a032c4b08e4102953cee4728beb11c630dc79d86450a12277279dc8c1117e19fc29787c31cda1bfc3808c510d9a077c49d49dd917e22ec47d88f71b7e350420887bf18022ee45e9868b04a2011429789dd0f35376e433886510be3c2c5af8c45186e31b404886070d2a1cac6ed86749e17243c4898ef91e16181c79687931e6700ac017864a9e5b181c0dd84810c8e1a545f44f0b960625f45ef4ef997ba2bfc4be4ef790be2e4a767c399172d3b1e03e810f12f22a844c84957958a255a75dc35b07113ace3138d730f1d3ab625983e69cdb23bc7634cb99d821962659ccd7078127e63e085170a9e0f2e6b3862687332e6c1cc86d5076e1ba45bf85f50d020f2c5458ac5149a3bda1e5ccb917260f2c4fc8b8b19660edc477875d0f82262a733cd2316dd32e61cc8b9b0dd22dfc4fc8b8b076e238c7338ee1197233d667a8ed29ccf0e645cd86e916fe238c1db868113f22e2c36a8b9f0e163b2265cc39917361ba45bf88e3076e17d434089f917161b5447b87bf0a2e32e47564dc186b23322675c7c10f1132ce419883d126e2e7a649c6bb11c1295e1b983e6945b2b2464949f993f20f2c7c189f907321dbc5cd8a2d11be2b8c5938cb30d761af46e08b770c2e0edc736864f00fe1b545cf88eb0e163cec5c98e17120a295c6e8892d16e612241358cea9b830b34403890d08ad28b61cc8b9b0dd239b44fc876f076e193c1e586d511c228b42bd86d31f1a112c7c788f711f23aec6e04a2d96fe238c34085f50ede193c59380830a7e145c3da862710ae21a45268a2d1ccd39965718b271cc9293e55f8a4e9cdb2e6c3ea89f9076e0e641e586d50dd22dfc34385f511c6145c3138a4d158a29cc7c18e6797262e7c70b870b1e4127e61db83990daa2e3c4fc87bf0faa2e4c3af880d17361ba45bf86870bea238c71f4e4d9ae61e224fcc9f911ed38061b988e094af2b1c5648a711eed27e61db864f07320f2c4fc8b9b0dd22dfc47188f914ae3b4c3e88f7b0d3927e61db839913f23b3c5bf4a81957e2a026a7c4130d39295e47c8b9300c2018c471882d1222295c5b78e6716f5295e040807f07f611bc6918411097a2dac49d87cf1d9527e64718e4c876f0e641e5807f15c62c9c5c1860f172e2e6c77c8699076e19f44fc88e11c5a0f6c7c38a5717161ee43ea8f8494af0e645cd86e916fe2e0c5cb8ef90d322d9c30789f911c22c9c1e583b70cfa01fc716836b16de03644738ae31f0e2e3c36a8765012619fc73087c31d661e3a4fccb8307962e5c1cc860f076e19f477c869916ce19fc5cd86e916fe01fc02f8ae3164e020c03186d50eb6237452b8b8b13f23e64700812901ee14146a749f987960e645c1860f17362e5c1db867d14ae2e2c46e875b01fa3be434c8b670cfe1ba45bf8ae3164e1b5464e8125016e2dcc4718e610f863e4447889f91a1a088c7368b6f06b203641f683c314f218a2736cb9b1cda0eb24fcca7d15062b2455689f914a218a431380d911ae2dbc1e183e91cda0ea2700c60f0cfa295c5c588dd0eb61a645b3867f16fe01fc02f8ae3164e020c0318f990afe04a407b8d4f9c02238c73087c301261e3c5418aad14a218a406c8b6f07f611bc1d44a578106018c52b876f1f310ede5c18b971df219fc1cc8b9b0dd22dfc59380830a4a0edc3ad85010a823ccc3b78b93171e17ac4718e610f9a20342a78de70f110ede1cc8b830c1e0f2c47083b70da63e3422584450142027c78543b787960e645c1860f17362e5c4708d4f16e63be4050809f010201fc0308ae3164e020c03184fd0afe15046568f3316ee0edc796890d1f06131c785c4df16f50ede5c985eb164e020c27e854100c615fc292867f106621a45cf8e17120a323473087cd158e0edc2a74ef9972e2e6c1cc8b830c1e0f2c040807f15c62c9c04180630cee19d477c893b126e23ec7ce83d3097a3c2c470844b1f4232b2785cb971df20e645c183cb0c1e020c59389370cea23dc3d48f0a9df32e5c7cf8ef911f5266655f89989a9f3e247d08d4e9f3f3e7c5cf4f9b9f362b3a7d0c4fd0da53e7e5b983cb07322e0c3078b9717361ba45bf86770cea14944768b7b16e601fc593808300c6348c47d88f716de106420b87bf11ce2d9c0948e2d16d603647cc88e10eb61dbc5c5822f1a25) (ReplayFast.packedGroup 6 0x32cc3cc4a579f7a0edc32787210c1e24ec49b8db51c32219c04881df03c61b34369867d0dda386a318ccbd1f7a0edc327837f0c621c84307893b126e38646718867012212ec0f18e408c6332f452b8630997b3ef41db885f1e9634743ea89390e5619a43dd8a83807e37da52bcfbd076e206c42c891112723b8c21f8ce3100a005471346319f7a0edc31886951f6e2a0c7dd46319f7a0edc52b880b122218c4541c4691f7e2cfc7294a579f7a0edc5418fbf1ca632f401e803f0966295a7dfc8671f6312d449c4cbd91ca32f47dc8e52950723947dd86311f6219fc34c89130fb61b5447c841715053ef63948cdc9507306454187c3183d2a0e7c785170f122a0c5568a510c4e18a42fb80d9175d3ee67c78b4f16962d4c5a18b370f863e9a7d8cfbb0d321a5431889111036202c48986d5076e3ec442f8f4b0faa24e433488f90f6a1eec3b9803f064e0f441374fb191ca3e3c7038fb91f7e24ec66e8cbd1f7a381c25684bb1f613ee64338fb912713efe39587291c0e3e3c65e8fbd81222d2c5978b5316862cac71c8fa29f7718c4488881b1016244c36a83b71a3a23dc3df87db113e24dc49c87210e521cac7db88e51f7202445a78b4b165e2d4c5a1822f0eca1a342fb8f909f73239425584b91f5a3ec67c78fb09f6f181c7178fb5805600bc3244fb19f5208bc3c58a83155a294460e8a8f18313eae6038c0b151f1a342fb8edc8c633b8c433886510b20edc3278a8f0c621c8430786ed1276386404881df03c61b4c33e8e1b89fa15fa318ca8f037e0edc771886510ce18c4037847b167e0244395893b03c6341437b4631951e06fc36a86311dc6219c432885910be0dfc1db84831c361cac0488adb169e2d2c5978b531a6a1f2c3b28b4311ce1a342fb822f1f23145c7594e1b876e21944338cbd10be116c49d8df5099212b447d80911c361a545a78b37165e2d0c3ae83eb1e1d2a3e1db8ee310ca219c65e890f05fa209444f897d11f223dc1f486991f222a3a7cfc4bb12753e46390860f12761b340ef81b118e918c61db8ee310ca219c65e837f0fb623e447b83e9082e106c4508f9f05fa243424188e5036218c45474cbd86ae0d6c1ac8f90951f2a3c33f885f08b6145c65e8c49176217dc36b80d914a6189a7cfc90f117206fc17a8482914322847cf4ee3876e24dc49c87290e563b8c7d588f911ee1a647d88405097a0c747d9c8b1116e20942f64fb186fe3ec420e4fab876e24e449b87290e563b8c39087bf0faa1f6c7d08fab1f6312e47d7cb3f01213eae22d84bd063a22d4405890d1036376c7d288e51f563eb61ad835917dd3eae7c78fa91f560fac5f84fa99f522efa7d5cf9d1e1e30ba7d4cf8f17962f245e68bc51f4f23c47d14fa58c0e1a543234fa38a2e341c3c48ccb156d3e864538f9f8bda168c4874ee3895611ec23e84cb01222b6c3c98071121e39e62d188b4876f193c02f80610142028c1db8ee1121e244c405845b1f3e2ddc7d0893712723cc445b8b8b0f7e1f6c5b58e7916de120c472835b1eb23e741f58b729cf3193c1db8913010201fc5938d231dc612f447a866b0cc60dac1f18e7911c13e864058b8f0ebe217c44f8b8b11f223dc1f486950d3239840498b7f16ce238c3e1879114fe2a0c5628aad139e27cc75d8b6f08220fec5b58f7316e53e7e32783b7122611a45bd4f919f22394c01e803f1d5a2cda729c09119c6394a7c8cb3b17de02447c3c4bb1ca71cac49d4cbd921e227c47c83e91146202c42f88591f1e239c22d87c30a2e3c3c3c48a7d15062b2455689f307160e2406c822316562b9c5d0804b080a0a9c5d2824511e22582547c97d10ce219442f8cbd1ca6243c44f8ddb1f0e23dc34a8c3d10be21944338cbd12fa394c4878ddb1f0e227c47b869516061e4c2398c0906b62d1c04881c30d362eb442c8c3f16022d145c088f907d2202c7c7845b10663e443e18f9d178e10145fa88f1151e39d27cec22f1f0a3caa7c3cb5b188602443038f870c953e4665e897d1ca6243c6ed8825113e202c42f88591f1e116c43388650be6235c323864b005e1e4c2398f910d2a3e1c7cccb5b01213e46017850906fe310c47c851d0032006c27d87c311c21e241be8a83080a2ab45e389f3045e0fa41c44f87810a1cac4eb893b1cc7078c33e4e5390be21647c7845b06fe219c4328833185630d46188b4315fe2df45a08afd185e024448781c30e56202c44f8793127623e447b84730976078c1f48699180e2fcc5d5835b11e22a3c73a85f31c83398c33e4d378032006c69b4a8f8f8623c455b8ab1155a2b245418a8f13da1e243cc879b071614342968e52997b217c42c8f8f12fa219c43288331c8230d46188b4315fe2df45a08afd185e0244477890f0386202c44f88250f2623dc0cf8473036219fc603835b121232f461685fd1f0d32f665e8f7b8d9a1b3c281857e9c83217c42c8f8f10ca39047bd890e9f1f1d743af8c549ef7376c41286090c9600bc77c87931e7706c43684e419066217c42c886512fa243c7bd8ddb113e0bf440588671e76192c32688db11be182c306867f1c8231645a78b0b18aa312447c869b003a1e4c1f48bb108e61c041698c0d1df62fe42028e071f1d3bee4798e751df63baa7c7cb0b06fe090c5e58221045e0114122878b1f1337f41454e418cfe3e247208b069f1323bc33f879308e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c047bb500786e639d2802c1bf0dfa400e03784869fff15e44034a8d951a30d27e9c53d0f792a366c38fd315193f5640d8910951b2a341a68b7f15fe30dc7e7c4691bc2138a653c1f709c532762ec85cb116d2b1e45885cd11712a367ea84a3187230cc4a08c2f18663f547e787c1094630e441e849d17e623b45a18b7f093e128404885af09122df457e8b4115fe17ac8018abf151a3b8c68c852f0a5230ac4498aa515922b1c4988f97194e1c446188c9d014a334a653c49d17e6128c61c88ed16862dfc24f84a1012212244958f97120630c461b8c2d08d215e46998ca71ffd400e5548fcf112540062bc876f10d620027ffc44d10113ff6307867495372ab454d4ffb83721bda7fcc7fb0da127c655f89f0952f2b1454b4ff7835a13727fac70b1fad3fce0d984529fe307842294fd59faa30d26f0c9111bc2244a7f7c81d103e01c27f6c2c708a13fae29e85da92e725cc03e4fe985e20b427a0c52f1e813f9e18a831307813f9624b8fe38e2224b24b7c05d14de25ba7f0c7151fbf17f432c4fdd91a61e227edc4db09ba0cbc0f5889d0eae2aae5558aad14ed3f660ed84e09faf0d64479810707da0f1478086609fab105c57f8b7f186e11a4488891309b6137417b85ab037201c27e9c41718693e9e7d38674928f251c0044fd1867225a602e896913d109fe13f84509f9f202c61b8fcd88d224427e5c80d18613f2605c81af01f13f1e10c821708a13f1641985250f693f0e7aa88949f83041c5d54fbb9a723baa7dcc2ed08a13ede47882530ed21e6a7d9c84712513ea616684509f4f1bfc4944f7f86f63dfa7d0c721127d3e4630788e09efb07540d681f89e6b15dc2834f2d8bfa30b2785c245195b03f41f2482b88b211440d88caa905320a4037882a818f031c79a4ca7906612245a18b7f15fe329c61c893112561bfc4818c37185a32b464887f303161bbc3674cad96862dfc57f891719620b1c64f870b195a30ac22b860f03263df2653c4b7194d28a65608a289dc71d74474883d0f3539d613283de9ca70d8424784369c8332345f84e3f9c7e23b44798c469c7f2fd44758c029c7b2fbc4798c089c3331744758c3c9bef09ac1f34da380da01ac4164d078c121ba44898e3119c71b2417e81b119d201c2260c1e303ce341225fc4c1011612fa66cc4970e3a24b265ecf57191932de083868b0cbd320637986f100e129fe036806f0905295e0f384c2946f1a04768496187560e9c0dd80f69143129c08d83e08c6316942f643b78eba38fa02cc3b7197a18c452b8059007a00fc042808715b62ccc68f867b1142257448989111c5e202c40d88270f2606f45a18adb002608f447183ad06ae3ee24aec47912b9228602c8631166624e4450889f122211e459f48a1927220cc65e8059169e00f401f86311666347c59b88f10cf62cbc3e5885916a61d94128879b15162b1453f83b71f7a228404388f911ee103434a8df71686202c51b467b8fb6360202ccfbd076e01647de83b70cf6219c18e8fb30fb619ec18e8867076e3ef47d98fa1116a206c40587bf14ae18c465e8f8f12c22c2c5f18c490f2612044898e2f0daa30bc4718517149b17dc5264961876e3ef465e86310cf6219c18e84b91f663e8445a881b1f1e202c3df8961117623244788bd715e61e4c24089131c5e1b545f98517149b1a3471e4961876e3ef465e863114ae19ec433831d09723ecc7d088b510363e3c40587bf12c22f5c5798bfb17ee1e4c24089131c5e1b545f988e30bee1a347d183571b4525861db8fbd197a18c452b8ce30cf6219c18e8fb31f4222d440d87bf149a2bdc5ec8bc10f262584240835711ae244c71786d5180e1a346d14a4d876e3ef465e863114ae19ec433831d09723ecc7d088b506c225845264ab395662362526c81b10162bac70c87931c5e06fc79649618cf612ac4b083e907de23ec34c8ba892c3094465e867b063a219c1db8fbd1f663e8445a881b1f1e202c3df84ab0c62193c4b08ac914fa28dc785890d18321a547db4a3791c633124bec76519b119ee7de83b70122078c3958cbd146e18442a0867b0cfe17cc6828db50976338c52b86311f1e25f43ed88f908222f8c5f28bd917ae2f845ee851711e21b5c4718627196e39d24becfbd076e02443958cbd03c628dc30885410cf61a6433f8d05097612b46718c190c9e0edc65e863114ae3ef4048872b126e36d44be8a4d1c0e09cc7c788df0be6236c45088e31c82227c48881bf0dee01a40378c8105a6341c1104e419c0e23e420e8da31bef244445c847f069d368e4718f8f121a209437b81bd075a341e1118f9092fb381c7c7890f12263c2c4be880b113e23e420e84810f262c2c5878af715e62c1c1b08fa6949b1b5448789131e16227c47c841d09021e4c36b8b06946f1cac49b883303c634146da84bb095a0edc7de8ce30912295c65e8e410cee19f433f86990a4a150428088e106ae37dc488839311f21efc3ed890f0daa3e3c7298a37177e2f245e68bc511e2238c3cc8da31a0d28de5d48c1911c6145c0228553146228dc5628a7b149a2a4431388c90f31394e6178c4917622f2c2fb88e30a2e011470dc6271ace154a6fbc8331016227c47c83e908223e3c7038e191ca637dc6178e1b1761394e5f98ba51c37238c28b80450f12379c2a94df791e237da70cce07178a238c7d44df784a2) (ReplayFast.packedGroup 6 0x30ea82dcc470e02314a82cc3610781415e1608804a0ab192427b8678a0a71ca43958014a0a32f0c3e78c22a09f0b34415504d8bd2178c652504b81e611dc1d45049820e198281ad0351775411e0ed81f8a08b0c941948220a08709a43de504197fe304c8108c6ea07f023c2e8903d90122b6c167503b8baa17442835039810a02243975037808200f433c412f83ca04ba81acba720422e92819cc0f20422fea818c5cb0bdd3a163b288e91d0940b68168c04a05f123c5f8502da0422fc2815d02117fa3b345fd5029906a1faa813c1e103294096041807f0e69408e3af8788a04323b4247892ca03f2eec5ea8693203b17ac02285549cfb2f5462e8c030eba23c473e501b8e5a1764399808b03ca21fc3d48678a033176443f901781161cd280ac02d00560eaa398c77706de2382396c731011a1cb2809c089010a1cd2808c60b0eea2382807c1e50255403646788d10cba3e8e78083c49f3b07940984ec98ee21ed2711c36f11c208541d34e2187520ebc1b7823c809b02740264dcd809a05ca68cc20d13fd2d8e58b8b9700e12d7e005800d06f92d6e5d7810717ed2d5e32481bd0c892d4e1b8860d11c12d3e09283e0966f13e428d8b369667005c1b88b329697310c3448bb6968f0df401e803f07c92d0e0368194967f00b401583ae9677010401f87bc8ca7194c1e24b3790022b6c4184b3381da2cbe1d583a916570be411e4b278a3a1912592c22f07112c6e2bd850695b72004178880895af08b46844ac991c63e8a562c7c51f390ede47183b695871dc47114ac18ee2388255fc6831d912af63e08d1895770e64487401d9626007255bcb03156d2ad657f8ab495672bec5594ab195e62ac2556cb1b15592a8658b8aa094f72c7c53d4a6f961e29ba535caef14d529965738a6494c72c2c5314a5f95d6297a524caf71491291e5838a46957312746e6409195c60242522cae3148929065708a40807700a401d403195b200c2511c01f14450136014804c809300a4024404b8052012a023c0950066011a048cadb0121005600a80908027004c04840118022024200ecb5700392ade5a3801c956b2d0c00e4ab3967e0072558cb3700392ab65af801c95432d6c00e4a7b96c60072537cb53003929ae599801c94cb2cac00e4a63969e007252fcb2f0039292659d801c948f2d2c00e4a45964e0072520cb250039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e4a2395ae0072044c089003900f601e801c80bb288c02e40099446002203eca6f00f925465378950947b29bc520499394de264a4b2ca6f12c925b6550896c92a72a844a9494f9542253a4a5cabd1295281e55e8a06931f2af44c74987957a261a513cac31479276656189d8938b2b0c4e24a1d958228724decabf137928965628ab293572b144d54a13958a2992507cac5141d26ee56489ba93072b244c14979959225e24f2cac914c526a651289a883a728940e940b5944a02d24f1ca251425267e512899e89eb29ec27a49e194f629aa4e0ca7b14bd171655685c48b2f2ab42cb4317955a0c5a174caad05d10836556820c91b32aec46c49bf957223624decab511b126ee55888d893632adc46c45c5949217124d7ca470b89165e522859689eb289c27a431793ca0c5a4d6c9e3062d0ba64f082e8841b26fc10649ab937a08324d4c9c10419260e4dd820c83a726c40e94981935e074a4bfc9ad03a506ae4d481aa92f726ac0d540b5930602d24bcc97f016925c64c080b480fb25ec03e496d92f201f202ec97100b925ae4b5805c92a725b402e400992a600224a8c9510011253e4a780089297252c0044cfd8eee33f2217c8f1085d38ee4848e3a93f3238c4fc4fa38ebe3e8a445c90111153a8e4758ea2941b105c5064d1391e2344a787c7d11e1d3e764728f9c9d67238c7594d298eba34a21dbc7c3076d388e00a8e229c43005471043bd92820ef22e1c8ef0b85336e01a8cda99a700dc6694de1813e3782063c0c5018d3d7e30b8f5e9d93238c7644e25808238927f2c8ed1fc933664768cd8996f23cc65b4d1991d234626e8c9051ba13b8e3e08ee29bef0dd46fb48a187fe22826d4c36d1b513cae3e28f2a9c531dcc7144adf91c62b7a67fc04119fd044601a81108677026419d433d81320cf20f8c09703e1037e01180de81c3008c0704c8d920a323219cc099067108ce0128232822700d4089410f806a043a12cc03704b1095e01b825684b700dc12d4535807214d267cc77319f1011e010804681bb008c06e500b881a2552318c0a30c613d1e34c8f4693af01044eb4ed98fb23b6270fc02f1c3d38b601e8e2c8bdf028c2f7453f808214fa2a1c0410a85151602085448a8301042a0451f805e147a026c03b009917c605185f08bdb028c2f640f5805603d207bc02b01ed03e601580f886a302841a8434f81420d3a1aac0a106a9012601d804883fb027c0fe404b8076012a680c2d91a0107e604f81f899ef010467b4129807a04a2095c03d025504be01e812e825b00f40964273807e09ca137c03f04dd04c601e813081f700ac07d435381420d4a121c02d048507ee04f81fa84eb00fc13a4271807e09c2290c02f0a411476017851c8a4700bc2914241805a090211ec02d047908fe016823e9efb027c7be4fc980563f2277cc59b1df138ce0178e32a013)) (q (ReplayFast.packedGroup 6 0x27b44fd8c1909522fcc1f583c11d76094422d8c2f12263d2c36a9009186541c63ae875f185e21a461842e985d230ec5ef89370bee0d6c36b8edd149626ec3ae875f20e10ba624485f505d22c145a48b8517922f84628822f06b63b7e49b84291376236453e8a4b13da42bc60e8627095214445fb83eb21020924219ca03078110a63ae875f189221a462542e98bea1b5c76f8bbd126e42ec8448b6d16622bb436b85f514b229cc32c865d0e9e1d4c2d981c51dba292c5288d8313ca1ab4355817b02fe13bc2c389bf06ce10a421989471296321451f896b0ace0cc411682e8a1771d743af8be310d22f9276fc6d70bea0d6c8468937217626fc6c18edea1771d743af8bcb10d22f32857c6d5121e244c405845b0f2218941c750a1a0b642bc5a390a118ee31bc4968acd149e313c62185fd20de30d285ac35b144942be82d90b4a143416c5a390a116fe30e457f8bc515fa2d046168c2b17ba30dc496822f0bfa0d6c5668acb18322a046a489bd14261d843b1875f186242ac36a86ad0d5605fc4a58a3f215a42bc32c50a1968e416c85d8c47187624b42fb86d71596306c844867f0d1e428285dcb470bea42ec6298b07170e2f84628892d0d020d6c5668c1d149e26f43af8c4b218342ac85ec6d51db942ee34085f5217a2fb485d892ca17f425456650bda17a24b48468bd4a17b17d485dcacd149e41be36b8edc8a9b41bc49d854ca173279454a8e3b0fd9153682d854d216b301c60b8c0b18121b5c85a8d651f5542d6603868111d6302c2fb90610dae2dd459c8a5914e62b2c32c865d0e9e1d4c49689290b66071418a896d134e42cc3568a67149e3eaa859c1c5015e06840c0454da0b62d1c2a690b5216e42cc5f688eb17bd42de61c88eb185542ce34690b2a16b314c4758c3aa16738fc46488c721662f1c11786d71dba29446658c1b080223e43df8d0ca1670ec446488eb163a2d845ce8bd50dae08bc76e8a4b14a229544f289f70d5a1aac71a8c2908023594858c17b02fa2964539874f0ea607ac2c385b103e216dc4d989b50cb613742708a3b12e6328c277845b065e159c15b82e990260ba2852c40711f115365a3905b0a9a2fb45ee8be117be1b5c2fb868121122f745ef86810bee1b5c5b68b3114b229cc565865d0ea624b481081c509222f5c83690a517b52d1e482890b18a515361ad905b0a9a30e45e28c2b186e08bc60c8b47215f19fc344909f17552d1e61685fd16822df457e8aff16fe2d1c6f28a13144a1d843b1875f186242ac36a86ad0d5605f40bf8947129628fc856865913822b444968929092216f464250ad8b72159c3e885150b1a1e32855c90f122611f46484b47985a17f457f8b7f14b22b2c32c865d2042149407e8b4717e542a62488ec6a14f263c1dc4ffb848a0a322a6d05b0a9a17dc7fd8bd5178e1b5c3409089178e1a0436b8b2d16d217dc52c8a73159619743a9892d204207142488bbf20da2f0c852c40102661a7447d50a386ea09c27fdcffb0cfe1a043478c1b21432eb484fc41911f54276810908b944a2b2a7fdd05b211a422a5a3c40107c2237446f837506ee2d1c84d8d8d12263fec26e509b99d2141c2d485a7121d421e28b9086a127202c487508186b60e3475d80db01a6116c22e894b122625ac36a9080a11b17dc36b908d14b229cc32c865d0e9e1d4c3a681c521260fac1f885b721331ab484bca67212b293c76e45b7838a05ec0bf81f10b6e043a849c09b007208bc2fb90930ec21d8c76e8a4b14aa27944fb86ad0d563aec0bd817f0b0e41ca849c09b045e17dc1ad89bd137e23645338d8313ee1ab43558eb91d7605ec2c380d908ba42460f8908f92a626e2846c6d70bee4222845c22f0bee2c0c6238c4517062e045a286d7183642245398acb204224b45fa84930922100483683f1144d42266b28edc8a9b416c6298b49170a2f246288c3b0d0208bc2fa854d07d20fc447c87bf0a2e422452c8a7315961964496852f0a56124c2488c4912da1f544dc8c4d0bd63c843ab86e303e142266f28d65210f1e34313880b1d21153660e85f5045e1a045c28b49160a42144e78a5914e62b2c32c865d204203f45fb840111f20f943df8245050e0a2c19784e103d615343ab508586b635941da8a25071a3aec3b0876301b6034c22e894312ce420e37090818a32189a837c93b20dd41fe2b3907d929628fa83dcbe10e022f7a83ccc2d0e0230aa83bc75d0ebe1c04838cc3f10d230f2837cc7720b631bc8308c35162a2f445ac8c4f182631b46218be90dae17dc475835b20de2b345658ad1149e26f45098f6120e23ae2837cc13184a0d6c36b822f172a2d645cb8b17162a410483783e907fe2edc06c838d1ade3ae283acb2916ca41b45d7507388ba3262838c7610ec61ab43a980a9034603644a1817d136607c2837c8eb06b617dc36b822f125a24a42498491144e0fc48368a7514e6293c6a489bd142618ac32c87610ec61ab405485c1190d41b62fb86d70e9e1d4c2da896d137207c40d081a50d5a18ac832ca4f14cd289e4968a2714ea29cc4f88a1320ca3aea513c92d0922124c1ad874f0ea616d40f58c8509ba289c22d8d8d1d7616144f689e513761aac3b0875f0acd370e6e1892ca0d73214834ca270acd419e2fe865ca0cb109c3565063a05a418648289031815417e482902ca0b7416c82ec7050e16) (q (ReplayFast.packedGroup 6 0xc5e3438316866323ec200840717510c5e2fe8b47130e122418b8beb16ba2e6458c8bd318e20d6c1178dff184e2b344f88d49137a19743b08763215a1b6c36c9073215e2ee218bc4890bfa3f6c5f68bbd1bfe431c5668acb159e2b446a489bd14263d8432c865d06ae0d9c1b0836917ae0cc4355874f0d5a161c0bd831686631b6c36c831797b603f45b68b3116de2bb45778fab080242bc5f283e31746091408285270a56252c1dc896b0662213c15b83169fb712242fe835b1fb626ec4df8a251362277453e8a7113da27044f08acb0072426c32e892d0e9a2c7c5cf8bd5045e423481986d519021aac3a986ad1c760b5c2b084ef0abe07140bd817f194625ac4a58c85048e0832819cc29045e42bc5dd83f11dd63aec601845b0802246447c880b0f7e1e2a7edcfdb0ebe423411787630ec212242fe84231bfe2b3456890ad13e235247b086db0db2196432e909b00721d348399033097e2ea4866c69b2197101c47d50338ebe42bc81949878bfa2d1c4c38bed17d6431c8658dff159a35244de865d06ae0d8407e8bd707c210045ed50cb96de2bbc2478bd717b610047d588f917ca43245668d49137a19741ab80fd07c143264948ecd108e2f9c3ea8be2a18f2dbc577875f218b2f947d58bdaa16305fc64c49878bfa2d1c1ad898717aa2f4c5b58aeb1fb628945658bc31f562f3469a8ecd179d3f6e5758b6b0ebe26b65e68fab1785261e1ad85fd168e08bc7ed8987135a31c46ff8acd215a26f24d6c35b0bfa42c44dd89bf144a26f44ee8a71138227844fd8acb142200e484d874f0ea6197435686ab125a16cc2c381eb038a30a43a6817b02fe13bc8468e3b086a116c22e84dd09be259c1f48401065e25cc4a18c031fce091c4d650b1845e1d7c856892d211942b63af87630ec217f45668acb1502352450986590cba1ab435580390e9a05fc83ed07d2159261e1ad85fd0c3642c44dd89bf144a29f453889ed13822b2c84d865d125a261a858c6d90db61b5411785fd0ec21d8c8588b5d17322c646388dff159a309c85789f11a922ee432e907387e204048398ebaa1631d7c84687630ec208bc1ad85fd1bfe2b3456589f11a92283c32c865d00721d34489845b071e3aec21b80a707d60fc40be8947131a043a857c69b213d40ce5d98b6715ce3eaa7edc22f06b617f430d8b471fb626ec4df8a251362277453e8a7113da27044f08acb0072426c32e874d206630a48578987930e31c2857d09b045e0d6c2fe86ad0d561d4c213838f1d7604d41f483eb2161261e614874d045e0d6c2fe86d50db61b648578c0307d63bac0858ebb071a037c22e898712d542be20088f90f7e424c3c55033839e426c01c8491125217044b68973131226e481986ad0ea605ec857503386b61b6c36c896708ba0e3c75d80a707e2037a7edc22f06b617f45a3875d0ec21d8c8198b5d17322c646388c5b091e309c600840111f623e434d87bf0faa2ee463485eb07e2011486183b514263aec1c6845b08ba109c0668fdb1286117c356859512cd430e4e78a73051e1d5c840c32f20ef07ac27050338ebe1d8c3b0822f06b617f430d8b4720660ed4509908d20ee1ab40bd817f084e0e3c75d802307d20fc447d80df0d3626145948942a0ef1b543af875d045e17f483b865914ba28d4840891308b63aec1f483f111f61a6c5d45081a1423a1c20088fb11f21a6c8618fab12262b9c22d9080a1871efc62a8bb30faa011462f90bb8bd6155283bc75f2142124424987610eba08bc1ad85fd217641dc32e50a1891e40bc8508bfaa17700e424884930db21b6c4e0899b15a229c4494909b0b8201f402b896d1546290c4dc88550ace17ac3598757215f109c0f8908187e23aea83bc52500721b6436d86d50ebe1d8c3b0822f01fa1d348408929159e2b447b58f61213641dc610890f1226202c40d845b184641441c78895014e0cdc64c5077880241dc47c83e507c20ca43d590a2a1031d3407e852500721d7c3b187611066170483b8b7900ae321452189470ace02bc35950778eba1d6c743907716163eac7c750338ebe1d742fe8b4714b229cc56586590cba073c84d90330e9e16cc840908d963e2e7c6328fab1851420601c8491125201f47bb8aa310a940ce2fe8a590cba1964565875f168e1b5436d9081211a108c2479063206642865798b731f55426e04d80970ead420636a852500722b2c539875f0a564204846cb1f173e31948558c28a1031d8c3b0875d0eb61244494883321022c2c5c58f8f1f56307a840c1cf0e9a03f43da87d520ee2de4611896d190a17ac4dc89470eae04040f850779bee3a1c20083e111be0ddc79989131676426c6c64faba1561bcc3788edf992215366c6891085d3153424490a105d22f646058c090e02301c36b89371dbe241c6078869157e303276fc9371dbe3eac7d68df518093eae6038c0b0bee1b5c4dd8a4b1f553b7e3ae875f181a21a460742e985d241e4840907b06b61a3476f8c3b126e17dc36b9077211326ec5258edc9dbf0d6c24485f50e022c145a48b85179231441178ede85d30ba4840c90b1212312c49b832b10de41c42568c1ca0e32e1c00a80110026291a174c2e918ee30d46218be9189e42345e842e985d219fc3468c2b0d122eac47d841918310ba624482e9178a30b46158bdd186e08bc2fe835b126e41c44dd8a2514e2) (ReplayFast.packedGroup 6 0x3aec22f845d1fb53dce60c822f11ee23ec3df840111162fcc61990e91c931f54617495997a22f243828bc50dae17dc5968ae916d20d6c5e18959149627946ad89bb0d5a1aac496892902fe05f42798491199f16f41dc8763129525664ac88fb08322e844d6c68f1c91256633f86990c5603645d04549860a25ca275c139168e3dcc2758aef16de2fac5f090c5177a15245f445c58c0a252a2a4c70516da2cc457686070d2a23ec6dc90c907d22b345658acf15a22a0478a8f111ec215241138bdb215e10045d18bd706c2123c1e19059225203f408180ff04a209344a5867917c60ee42928d1d0ac221342e285eb17cd15266dc87bf0d2a1d7c303888b0f1e2f9c28487d50c8a2f8c36a85491d4113ae7b9813909d625644d64a9f95f62dec610891112261bcc64848199032017454f4959999e1f444ac4ccf8e0a2c1c5c38c5118963eac60e4959845e0d6c3038b47203e406c6368c2718b61a5468e88fb215e100463483e9177230042f58693008a40844ac874f159a1b544f88ccf1f49406e88e8b47206608bc1ad864f0d2a36e468e88fb218e17ac80d8a31159624b4494849309224284421840106622de459e8693008a0ee42aa85571a36139e2738534a0370fa434a8607076a37ac1c6875b01963e9432486f10a3a006c27b90551ada079480d87330f7a023c1ea826ea03f43a480f8c6d184e3514600501fa23a1d743ca822f06b6181c34a8fb511f60fa46f589cf159624b449489d121a2124c24890a1107a3a5c200833118422de459e8045103625cc147890f13ce320416b833a935b13ac5e98b6b15d626b2275cf7302722d1c2758bc9203e1efc6dc8bd0a03f1c145e8869511f6407c5e58d1d179e3db640685eb1ed9407e1f486950ebe0d6c303884712522b3478a8f110f32149433c80fd21c22efc2008bc293570ae44d544eb9ee604e45a384eb18a21c14749ce930f7e36e46364e93984e08bc4458c6918da1a5468e88fb18b6100487644eb86b6181c27586ff0e0a313c3af822f0d2a36e433a88fb0f7e14941f48deb15162a9c7508c491a3a3a4c62644eb8fa208bc44584eb15962d1c4948847109a24b42488493045e1d7c3f18607203e27cc4f68ccb13ca1e2c3c7881110261f940138509211a1a5432288fb0daa435c87c86af1a3a05ec856cb89169a329280fd0ad168e24a4419835b0c0e0e34065908d0d2a3e947da864911f61bcc37883991902147427b90551ada079439985cb21ae34743c988b50696307a275cb47045e222c3af835b1bca0ed4512878f09d642b41c680ad203d42b61f48d7f211b2c5c5cb90ad1849407e117875f1bca1e3c013878b1026204440583b50fc60d6c30384231bd63aec34a869708b6117c58b8b9716b22e546128c67123225ac3798c8112960d2c0ff82b9135608fc12482ff17fe0b5404584a503f2137a7b9c13918e22fb47b986ff211a0d6c5ea822f0c0e1d7c637869511ee23ec33a87bf07d214946f58a31151623ec47b87bf225e39f468e8c6b185242bc80f512f880230a27b9cbed18e22f54637908d0c0e08bc1ad869511ee1efc47d83e90ebe37ac5398f7318ba1f54635880d0bd61e2c54389f718520e3485780cb17763e9434986d50e9d3dce117835b11ee1efc47d83e90ebe37ac4e78c29080242bc6018f73177515262a485470e9d37ae6f283b50f1e37ac1c6512d8c0e1a5c895c11f0ced44a63b591278c062892892c24f0496321a891c6970c89448636c85e50e9d447e0f584dea23b0c5c612511b823e0f8288cc2511d09445e302860302fa321a88ac5eb18bd444e01180250719434649490d11d9a211c62b5111a042443e8758c00a21b32d4313510b98ce442641b8c60a20f30c47668c32a20b243c881c91119d243da880ca1114ce38ec21a5073a0e6306a87fc83d1b1e3c8287ed02117ae34b45ed50fb88ba259a87cc987183943de0df86f6a1e32ea48788c18a1eb19646768f76a1e734e449450f181b243be36b862aa1db43a460050eb9a5a309a874d021091e0fac12890e8a1cb1a6c87250e99e2e4162873c52f1cd9439620c88fea1c70fac66350e1891e0f0a86fc765108e437651290db959624a286cc5d70a7d435e81590d58802308a869ceeb17f94346819883d218f317c6118b9316263eaa819cb0b1716307c7d58c5485d30cd444d41398e5a108c174813918da310c5f4905b168e40cc8638c4ea19f124c2488ca4a18f31bc1ad85fd144a2b2c6128b97162e0c5c76690ad9a6a319a819cc250ebe0c5e58b8b971f56318209cc61b20b62d1c18b8b03188e31145e38b0117062e045a28c3b17be08bc1ad8c1b1f5630fc3af9073159a2b44540800513e23c544de8f610c0a180c8198bf5091e0fac1e083c31d760e34124845f08ba252c4a1896b130a1b6406f813502721d4a819c75f183608bc5c08b01080242bc47c903317593f6e1458fdb051d41ce81089291d9a2fd44238c41080239ec61e43178c362d1c18b8c53160a2d245838bc9170e2f84628822f06b630747d58c4b0ebe261c5668a81000a27c478a89bd0bfe18048398bf7091e0fac1e083c31d760e34124810708be037c4c4c94f131141ce3af8c1d045e2e145828401215e23e45d790338f7e0fc4022888b0f163aec145828f1022204c22f8fdb860a25a419d4987a04224a47668bf7108e31342008e7b1891)))) (q (q (ReplayFast.packedGroup 6 0x27ec1da8deb071a1d843b1875d019a251c62d8c850faa211463445b586b62b3478a8c27080243846004145986e2f4c0a2858f87d60fc46008bb90d360cc20a2cbd3186e340c6228687184e08bc1ad81451bfe3744888848918021efc20090af177201142c7838d13e627d41df899d05163c2c0a5458f986e309c6818c451ba230048578bb90802011488887bf1bfe124c2448687045e2c645cc8b5d01aa03342c7845b1d7627cc1da83bf146a430c1458e830b6a17ac8928c690faa316a2c7c4dd09b607ac197828f139e27541da8f611d7611742c7414597a630dc6818c450d0e309c117835b159a2b4400289f11e2a3d8475d838d08b6117c22e858f03d60514244848f09ba1004600414581962f4c5cd81eb028a2ee434d84191b99163e58c8b990ea61d5c2c7805d14da1b920a2c35b03d6051409a83c3180243ac20087bf09c60cbc1474d03984e08bc1ad86951b723a4c85788fb0f7e407c5dc83e90802316c60087d52042123c6348acd15a21a4c2f589f11e2a3d843ab8d030719109e2118427173e341e2168c38884f109c5e28d070e1630ac72783e907e223ec34c8baa9c9f2dfc57f8d070dfe1c2c615860f19c632c437786ed1c9e2b3476f82fd19221e4c17b8c31186620dc4958c8d09122fcc60c8f3b8802136a76fcaff16fe24446c68c1899c7244c4878ce30d99393e1178aff16fe2a044f88ebb08b6306448889131c2a202c3778c3319221f3c6e1c9771861341e57f8b7f045e306470a8c330f9e222c61885b1a1561bb43778ede884f0d6c21186090dd2244c48782fd085a018c2d88fa5084e31cc7274ccf8ba23be22d8c6e91226243c17e845b0846017c5c19025090638c474381751bfe3f6c21b442d8dd2244c48782fd0c123ccc683842d037601c467486d109d702e4813442d85fa18243748f330c9616a428e807109f23cea213c2fd08b63ccc34a8fa50c8a23ec06581bb0b520fa4241807107163a1c6e14139968e04e4275842717da2fa45ee868d17ba2f8436b85f70e0a2db459885b10c56292c6b289e51ab629cc35686ab21fa432449689290e9e05f42de8491085a161c02b89bb14861d842b345b18dae17dc38285b1199e24b42169098999f1b5c2fb90be8b631b5c2fb870516da2cc457685b1125a4084494849309222f5c5ed840111f61a645d180cf0a2e189c52589e513761aac3b08cce8b631b5c2fb8acd15962b4452789bd14263d8431387610ec61d7c35686ab0e9e14640bf85b120fd41063b48c86a06b215c3da5033906e32327edc9e315a53a7e31586d51ae3369c1c5442789d604e42138c531ae231ba724c22f210935c661c86d70bee2f541ad822f1b122eec4acc69911f61064614442789d604e45a3842712b12e1e37186e1194522261c6861d91a618843c74427968e187461b8c5118da1c14444892d2042109c6008c271772100469548898e0a1b5c2fb8b1916ba0d6c5668acb15a2293c4de8a131ec240ca30ecb471d3e22243828c2d0c3a313a39bc83d19191876382835b045e187439b8d891ae11cde30e87050e6e1cf46b8822f170a2d2458283f101b242144cb8e0e8c3b1c141ad861d170e35c65d78d5f8d3223ec20c8c1c970f08bc34783f101b235c24c3c5170c511876469822f0e6e1cf430f861d130e2ebc34c88f711f61efc1f48d5e960f35741c64987845e0fc41c689f5133a383a444c35b168e40844448c2d160e2e1c6278bf7183a10044c388fb189619fc34c90ab175e1b541f880d9045e35c628b838d1ade18a2444cb47125a124424984890846222461a8b1716b22e548208c250bee1b5c2138bb7023e0ffc1f083e511be0dd41bb803f1ae219fc724906c9ae319e433b853b0a6e1ccc045827091132d1c496849109260d6c21188890bee1b5c6b844278dae17dc1ad83f101b226b45258a5513ca27dc3568427071535c61178d710cfe1a646c490751c93425453a4d8987e2289a6b8c8fb07d2289c19890350832418a513c0d91ae226b2444c92920422dfc57f8afd16fa2d0460c8bf31a5a10043df88fb0cfe1a645d583f1008a392461890ab0daa24b42448929045e289c469888914ea1d4c0f584e109ba0cbc22d828f1b123aea444c22f150200143c7878b051e14544448fda9c931f8c4238e49220d3a7e5688f611596284c5668a4f06b63a7c61a8b1516b2313c2fb86d70e0a26f4819c9ad0d5a1aac0bd817f02fa13cc3af8763128e00244da8a4303e21d542c385b10acd3a7e74f870520653a7e74f9033a06630b2846c5f90bf6250a819cb87160e2b345278c1d2066234c3af8c4b21561b544d68baf20df1a6484f5033845e2b345408f738fa2343274fcacd149e3dcc74f83e907e223ec33f8699175617dc8374e9f845e2b344f88ebb08b640cc3e88e9ea0672b344f88ebb08ba117c1ad838d22262b447b08a4f1596234c3b18761206619fc34c909b21e2423406c8b292109423684d8b7f15fe2d046188bab2156033436a894b0e9e17944b550338eba234c56689f106b60e348898ad11ec22b2c47d903301b2428420c8b6516524232850c8d316f22cf4846c68d210940ce5bf8aff183230c46178419215634745d586d51866406e2f586930e9d3a7e5668a811d3e1e2a7b9c22f159a2a04565835b0ebe28942fb8afd16fa3dcc34c8bab0fa20114445878b10220fc47edc9f1000a) (ReplayFast.packedGroup 6 0xe647438913125a116c56689f11d75393e2da902d10160d6c84290211c9e244c22d8ebb158a27cc8688ccb1e7642ac58987cf21ad3cee81590e91a59393e2da902d210a24b4244902106b61b544868e4f0d0217d46c490c509ba136c0f582f70ea632c4539801f15b22b847244e4f925a1224810880b1c9e27cc6658f2b21a23cec57984011a5a41fc47d475588be11743aa4f3b921a24b424490751962324417b8f3b2055434670a8b0b15e61f546965085901641d41ad8acd15962b4454089f11ec2444c1c687d10f161e34469875f0c46426c8428ad919222d42816c35b1222243c22d847b0daa0e6475d8cb113e627b44fa83bf1336356c7b0892d2042122457984011a5a23ec3df867f0ea607ac270832f050e09141f280fd1b96430a3bfc5b500f208bc1ad8423214240b437f870b124e43443bf8a1121da244c22d843702ea1b343078c1aa1db1bbc82650d1884620cc1ad8911121e116c53f86ef1d76120c4f682f505de352c21b817521a220cc6118837107a308460f90eb8ede200a868c8b1116a1f542f685c70da620142f98f8f137540b621190a10b6a08bc419902d209a01b437789130362244c22d8ebb13da266c4f98ccb0b6a202c1ad8ac5183e434460d86810bea19644dd85250eb61ed4874c7bf21ad434657d880b0c1e338c368871f21a2414486bc5170f19434640d87d51a3a15fc3348ec8a09b2bec3c98c9102251dfe54089f11d76116c3bf8912a05b20cc2118911121e116c36a86ef1d76120c4f689f505ae0bd46ad8d831ec240b449684930922413476f8c1b2193145c51b504d95f22cf45bc868f0ea61d3c0f785dd209a22d461150a180be01841cc84831225409641e8c1e9d2b019c5da8e931881044e6108837184501e62da80790dfe1c44387870b214240944958c8d0912124474a8e8706b6430c4058e4f13e627b44fa8ccb1ed62674795811315e62c2c69687d50f7e3a345894113a18641d4648811319c617cc30789bb218f1d7c61f41138daa243465882f709b6137c20090c503d62cd45b8868f01b236240a4896d0bf626440894e4f86b63aec1c6845b01b2244c86284db05ee32c45818af31c9e2b9a862c41908022e92861c911121e41b423d86d513ea32c46c18b0315e6100447d867f0d322b9c06c89869d2b24ac2488c8d06b6390457d8b7b16f22cf460d896d0c1e3b7c4c88ce30d1e036436a838d1b1227d42fd899d02263a52812cacd13e23aec22d89111016244c1cc8a810efe1bbc1ad838d1fb6341c8898acf1ed62b2c3e8878b0ebe430c56c8ae12049430e4058e151922317c5a88b8d1b99428611785b4a1331a64573507fa0ea243426e84db05ee22a41a88cb101162c0c34c81f8a0eb1bbc709506d9222243c22d847b07320e2c65880d920c72c0c8378ae689d7183c67140798b6a0d6c4948acd15962a044f891131fb613ac0398079045e3aec1c6845b1222202c812c7d10f161e3446986232109407e0e483c29fb711741158eba9dbf2ea4727c699066113ae2da8929159a27c4727845b09d5393e2da8929159a27c4683835b2226244c48886d5045e0e343e880d910162b447b08acd15021e343118519213642443a94dcd912a224c19a904c8eff202c3778afb19221e4c6108c230ebe08bc3e7878a8ed717e43b589bc8b6b2dac57585b50dfe1c2c5e3860f19c61b54376877f07d223ec47c867f0d321efc5d080d9178638546e68d8d179e244428b85eb101618a44498f6b14a11dfe727877e9d27183c34c86770cea047408c81950da6173c27e857f206e32443bb82c510051dfe5b58aeb0b6a1bfc3858bc70c1e338c65886ed1786363448882f70efe24ac64684891e762efa3bfcaeb16d616d437f870b178e183c6718cb105ae2f0c3768d8d1222208c5e6875f10162b347498a8113e21e2c683877e8b6b16d4727cbc31b9b2bac5b58e15179e20dc72745b595d62dac1ad89291596283c76f84930b6a0b5c22e8cb1086a0ad45e690ab178516d62da83e91b6e37326e5c5f50cb916d65758b6b178638547058b6b15d638545e78929159a27c46838acf1ed60d6c2da8ebb1116116c6e58bcc9dbf24a45678f6b1596283c56689f115d62dac1ad86a31dbe016c16b845d1962243c1188ebb071e034c06c901f056a3f6c5e6881b1c15407e21c84350306123c4d28a0707e53f6e40582d9056a22545e6881b179d3b7e6e68e9395d62dac5e18e151c1537364948ad11ec22bac5b58dcd0dc62f0c70a8f21179d37365758b6b1b9a2f0c70a8bcf1116393e2d88bcc9b9b1dfc4944d0786b6117c06d838a8eff2b3c7b58acd06b62f0c2daca4f165a2bac5748b6b16d238545e782290dca259c4b5908d137a1d843af877f12962f3406990ab0daa18ba0a2c139084605144828b9f1a0e31c20a2c139028a16d46364d0383b6137a3f7c015002200fa3aacc8500fa328c5518855102a17a43c6889d0b260cbc88f87548b1b1fb42c687ee94db01142ab45b598de16d461a46e5902a17a444945b58c121ba47998bd1172e309418b8ce31c2a1bfc633822f0f9e222a2c7c22f0f1913ae1178eba884f11f46c68ce90b521b44275864a828b04e43518427186e2f4c63886090b1e051437f87110e1e1c2c62286951b72341447d80fd0b6a1efc47d858f16322e645ae835b045e309c8578401177230042478c8d0786)) (q (ReplayFast.packedGroup 6 0x43c47d8d2d188a19fc38585f5045e0e3c06d80d31546296456586590cba14ac6ff849321512a8e28b87bf16322e645ae8de51aca2894310878d0ec61d743b086e118b6252c3ea896b102e31a23aacbd3131e31b41f58c01184e0fa41c1838108b6241458c8b9916ba0d6c83788fb1a5a311433f87bf0e1617d428b862d149629446b2899b1ab626ec6658f6b14e6196432e8dff12521d7c3ae852b039e12242488754931f309c5e9822f1546263c75d4aa398da043e4fa8d8313da356c4cd8133120a2e645ae906f188a1c2c34085f51bfe19646e8865d1252124c24885c1021d263e5e9898f18d926464fd8acb078624b407e8da0931f116c4828b1917322d748378c450e161a042fa898f125a3924565498fa0de31142fa8681083204cc4828b1917322d74244848f09b61374600832f066234b40ac87bf07ca0914724877f939e0a1a03cc145027201e4482890918ca16ce5cf8b1f0b6230a203cc35b00f22f5463785b307e230a45dd906f0efe24562fa8c468b672f5463785b3188e17d41ad877f185121565298eb88eff2f545cf8b1f20ea38444058c91045e1f44632875f0c3f26ec53e878a8b670d6c2d98c288b6b1a6486545b3973e2c7c83a906f1c2a38445dd8c6b1016324411780d90f9e31941c6875f1c6d0ace1ba837714f501e603c8bd105660fa403c83eb07e230942d9868d17fe2edc11785b5125a2b343bf861f18851dfe4968acd149e2e5c58b835b0bea26f43af8c610bea430230fca4f1502047c30f804d0a2e1f4468686210f1a234c36a880b0c5a245406584cd02d116d637f870b1886183c08f867d0cee149433f85b5159a1dfc495473984d614f43f745b58fa2145c5408a4f1466188439c854e8b670d6c2448493092216d434685b312521dfe5cb8b1720ea38547088c67192244222d9cad11ec22b346a48a4f15962ffc5db85b5045e2e545ac8b97162e187c62185f50cba1964512875f18c2043c2d9874f0daa42aa087c3b9131e41cc087477b8a2e18b230fcf11149e2a045cb8b17023e2d8c1f083e50e461c7c1ba82450fde38541368c671dc631622dacb97162e1bfc3858c430c1e338c7c68e10856701e42da82b317a113c604a8099051d0ace27884890926123c248868d172e2c5c117877f1d2a24a415988431c2a319a159c22f0efe3a544948b9516b21a8c4b9899113e627b44fa8ccb077e360c7b08d4b172a2d64642813d00fa2a8c4e5897313660ee458a835b0c3e41b402d845d0ef617e42fd818312960acc21c477b8c5a26ec3af87630eba1dec12d8855066e0a1a836cc85170e188230fcb97162e036c06c81f10ea61b5430f89bb215640b63af8c60932326445ff4e9597fe2e545ac86ff0e1e1c2c4b98c43132227cc4fa8ccb1b062d8e3078b97162e338c36a862093232e545cb8b17162a0d6c6838fdb1d760e344b3845b01b216145db83ff09ba136c0fb8b6305ee3842278c68d045e1dfc496892b1bfe1bfc38787111886183c4c884f113e6332c4fa8d830c43145c3e8862711a63432278cc430c1e2e545ac8b1506b6341c7ed838d01a603645db8621139e27ec51884f117fe047c33e85250a2e1f442a785e519463214749c30906260a1a310cb9516b22e5c58b8b151bca18847244991972a2d6458a835b0daa1b8c37086cd02ea26444f68d4b086e10ec22e830f1949264636a8b9516b22c547ed8ebb170e116c6428915109e2114630881b18cd1dfe5ca8b59172e2c5c58a835b159a2b2c54089f11c920e34310c8d30c421e444058e108b6b01e4612450f8bf2143c31344f187863f9c853811080f30d6c21185b500f20fa41f583f10efe41d44c884f10dfe1c2c7a39063045e38547088c911d263a547278ce314fa1d7c2f989ba89e316d41f484f107323a1c47c890f125a1efc4058acd045e2a0486b44f186b616d44c883f107d608bc8168e9514fa2a144cd8d5b1b063d844968493092241b434085f51aa2196484d89bb007217042788763190a251c839c51701a618b2836d07520c638546488e4f106e41cc8378bb4a05b2444487847b0daa32c483185f50d1a145c55f862721a235945898ee594e63c824c8d07507e20fac1f489911dca1bfc3858f47045e3a5453e8d5b125612248318c911c9e1d7c4dd85f319c63e364868cb105ee136a7a3cb7316ce3d1c5c14ee592522b3454083f1132208bc74ac80b0fa2435a727cc3f20de2eca4c8c911121e11ec36a83991962002c006800f15ce41bc55b870b12522b34493ca4f21911dfe8508bf117523b7c19888f9183619fc02687bf0e1617d43bf8a75159a24a41178517124e1b54489890f101641343c681bb036e29f47728168924f2afc7908c1f0faa308a3bfc5f50f7e2a04527822f210d01e62da842300f208bc3bf8e4f0dfe1c44387870b124e264474a83991d2e2e0c5c9860f1f261b347c688e09d2b0d6c2118e951226116c75d89ed1a9610dc0ba86cd0d9e183c6748b031b193a5640586d51d2a2c0c8378ae701b236241c688d31e7727cc66587d10f153a5636a880b20ea385474980d91b120e3446989f31996382c3c54e93992232c437688331d2a20dc61f86ed196232447498bb293230d6c488890f20da116c23d86d5073227b46588c951a96007c56c8ae1086e10d4187896d0772264486183c3078202bc0888249129617e46c44e4f9c9e) (q (ReplayFast.packedGroup 6 0x291c2ac90970d5547ae46f872d0e6a47a62e886d0a3cf00ac01481f5023605a28f2c8df1e66019c032891323c60dac1b984831bea10042548d431272176434e91e502360564048831f09c14796015802907ca05a419481f50121478e48991e115f50e4e5af839323b94786006800b08f211a41be51df91be1a547da51dd96be2cfc23c8afaa3b72b8c007800d001623cc08383c3140227047758dcb0bfa2ad42168a46a3b3076c0fd4e4391de390a645c835191525de1188976a3af03c41d451d580da01ac41751d391de197c8e8cec10f3d473e2a88554a39b11fc2408070a39311c423991c8a397280c46c51c9990201c42d4890ea38f10b43748913121e11c423985a900e1471634487092091470e0d98456a383114c17784589b4b23c41288da4a37f3d4422b83231fd146f66f28aa6a37723943af917b1d7d46e654089f1236f1e2c46a8388a36b12cc22851b391c6145c2fb91b1a2f61e2264bc229192d46be32788ef0f3e09141ef83e3097604aa7b7c8e91dc624ac1228f6ea06b1dbc81a51ad8ec60d7451251ab87f60f7a8d4ce250ce935be1c58d6f0c55469e2058954a34b077409451a38ee21dcc537431187860c441e251a18bfe149c32f519f84ca1014154519d819a0d7c1c54ca18eca328281ec8dd2079466e00980150079466642b87b6a32f19e42ea89d6a32b026c04a85569b87202c40d8dc2a32717dc3565191869622d28c7c20305b60af274dc8430a563a6a889c02300421d348898e9515c946360a6899f14c1462e17a8350a31318b48c3cd83137d461617e8482a30713dc28e477b81b21dea8c0c7cf1d7d459e7888d490d16459a75fc22f1d7d45fe6b7862ca2fb24a4766883d18a945ee66589b0a2f300cc01b822f051545de04d8099113545d6482849122e721144955171845e13c28b7caa7112545b63b28a2496c70d6c22f8b62a2d7146440a858ea2d31a1c8b3c52f22cb1e64469865889cf1a4c273510986ea44228b1c337113904d66a48a4f1b9604d475c516184a241623b4c76904961e6a8afc64522bb13e48adc59b0a394566297854ea2af452c2a751558bee189a8a6c5272299454e30486e90c8d45462cd86d0a29f2ff45da8c4d09d631027cdc6070c12416a4e8c8510a5a3e6c4e8514d8bfe19628a5c99b145d45262038d90a28f17d432c514595a23d847904f45823e1a647a2514393ca29c28a0c3f11caa3f6c651513f906620dc3db876f184144f63ae89bca2771d5c890913983da329288ed11d0d9144de30b837711c144be36d912ea11f1d4c3a781c503e217a484751358baa1cca0d3c6870bd63ddc0d38756a2670dd4898c77711c144be0bd86aca2531ab42c586b2a23f0784064511d83c21b424b6c1f112da26e2888c26d0f79442613383dea20f06bc05c80f489cf01142aa84e70aad42ee01c8033217543f65c38c84a1f314942aa4e5586b6117c72a50f18d4219da876c84505d143a62498491190943862ef852b0aa943461b090e0a18316642f650a996de004400a801314d5429e1ff911a8013159c521805d16420022279c5bd09e6321a850c1c9015e060a6f8c75d1be1421e0098a5ea10b004c5505081908e316283fc6950d362eb2839c023004200040a5506d967a2d048578b289f1b047c0b74f0b909a0af274ac9f5133a052a6dbcebb1fb608961128c989aa71804057865c9a9b35344f64b6381b60e3a275c60f0d3244aa213c5fb01a618aa141ccd5136105163ae8f0e82731c6c6a989d080f3108c09c807917da2dbc5f58145085a2f72140c6e9121e244c304842719c505165f58905177a2fa4275828307d236dc5ed8b6f15de384470a85b110162f9c5f2883712562b345678a811ed605141408894850724143e88283125a2b345408b6317b539263b787bc9b4314646524d898ebe2f925b1cb6f15de38442d8880b17ca1d7c6624283920a0a0c5ed498f97ce20f45f1474397ca20dc5f3428396de2bbc37f870b17be183c6718cb105ae1c445b68b3115da384470a85b120de202c5f38be5174620dc347892b159a2b3c54089991ed605144498dcd112a0a0c3a180d7029d222e56385ec89d724145b68b3116de2bb45778bbd0912124c2478bd717b610046968e111c2a16c447d87bf10162f9c5f2867f106e13ac494888b159e2b441168f6b1ec2373444a86e3065e41dc3a944eb95de2dbc70886ff0e162f7c83f84ea8e7b145c2a9430f8ec61d844a3414596de2bbc70885b1101625dc5f2410f8e16372a03cc139028a01e45e98c71021e2ee4613822f061d143e2fc85fb128d0c3e06c835b07e21a8c636850f071627d44ce89ed1ab6352c4f983bf0d1e24145cc8b5d131e10dc21a892d12560734187870f190a04f470781cd03de1cf40c185fb1b11263e244848f180210041f88d2d0f7e01147079081051d1d264fa899d1b0627cc51a8ccb01b21a3c02285170c42383c3a485568a1f08bc1f880d906b60e344fa899d1b0627b46ad8c9513e60efc22e845f08b61a3c4828b1917322d744c7892d12561c443878b6318020f0c1e08fe701fe09244b98c850772252c4b38b870a1d2d8e1f884011a5a1efc0228e0f051e07ac551c32f09c5263e244848f1802100469684db09ba1efc19781eb050e3c2c0a44755842e0b3a087cbd3131e0fa41f58c6d184e1d546008133120a2e645ae835b20de) (ReplayFast.packedGroup 6 0x1d26117874907190e4e005800d001e2ab41c991df15fe478447b88f90cfe1a641f48a650a2e03648fe920315d6105c57d520386ae45fe11787d122fd4806007800d00160fc48318ab2a3c31efc005800d001e2ab41c991df15fe239c327835715c22b6400f851715f6418c06c869123c20fb41f88ab115d61f6c3ec801d14c61d7490086d50dc61b8448789131016116c3c48a85150e360c4fb862d071e17ec2fc8c96a40317ac348862914a2359451a8a730aae051c3ac875112821bfc6fa8b1ea3c30e4c8ef8aff0c9e2bec831869101b2145c3df800b001a003c55688e706ae2b8c032806923fa45fc1178aeb0fb2298c3ae87891016243c48886f723c20ec4861517f8a2e239c686838d11a645fa8ffc00f001a002c3ea87db14c63cfc52f5099a13223ea8fec8e706ae2a145438d8313ee0e2c6e38628a3f71a648f9c41b11f5477649c872b0e5212ac0484f8d805600a47c6506b8ec21d8c64c4e959d2a0e32799c52f19171d946454ed791ce17d434280d91dae3baa5afc8f319910e4e5af839311f531d60b9816f03ae07ea1c9cb5f16060e4c58f800b001a003c5568c751e661b5483591dd15fd47ae2fa8e4319da3c828eed1e511f141ae33f8b5f07262c7c581800b001a003c5568c751e661b54374869b148e299448185fd20d6298c2978e4314b229746a48a1319aa29d456686ab0ab247ac4a08b1311f223ac46e800f001a002c3df875d1cda3a8441991dca3d723ac46e800f001a002c7bb8929162620cc42391dd94de206c400506b8bfa240c4758c7515c22b64007800d001623e43df87d50fb2007452f89410bd63ddc74d804514ea29cc5388a331a92284c6ad8a6d1d0619743558dff12523b3428a8105062a41aa5afcb0307262c7c475800b001a003c5568c751e660d5c46f88dd23ba1ba47da869b148e19fc47a8a65120617f48fb8a6b11ca47ac52c8a61144a280c3ae875f161629bc5af85250a7e21ac3db8245079a47ca5afc8f507d20d5c46e87b916be091472c8af2a3d719fc007800d00163bac721865915622c2c2928b5ea3bb2bfc2fa83e918ea1b541ab800f001a002c8ee8a6511c647ac8fb8a6b06fa289c202822f14bd47de2068afaa3d7003c006800b06da0dcc5358cc315e5479647186810bea003c006800b157e145c58586270faa359400e8a7312823dda8eec41915f544463e890958a2e08bc75943939606002c006800f155a31d479986d500ca01a48f58393212a2bfc37b87250e4e024425a893910ea2afc5315095a12a0fa4581839306e62bcc4798f33001600340078aad23d631d41ab88df11ba1ba47da869b148e19fc47a8a650bfa041c7758a6114060f141e18245091224e441985d90a7e1ee4531852f0eba1f0c736509596060e4c1b98af311e63ccc005800d001e2ab48f58f9d06da29ac63a835711f223ec3df867f212a298c88886e90d36291c53285fd0a5e390c1f6810714c2280c1e1848912721d744198e6ca2230dcc579800d0016003c1b68a6b0daa0194015802900d22bfc37b88e719861c9439386b915ce02440b484b503f624e4234832508a94256005800d001e2ab447d867f11f21efc5818f3323d60e4c1b98f9d15e60db45358c750daa0d5c01580290faa1f6400e8a5f11ca17ac8888aff0d3a42540b48a7503d61d42888c3eb11ca19fc479800f001a002c374869b148e29942fe81071dd629645308de514063afc1e18a6f09122b56434893887273ccc005800d001e2ab48f588df00ca01a48f289390bb20e4c434887510be024439381e50dee3ed429f8ad516be23e43d583e496bf23741e688f50f712b56033806923ed0e4e005800d001e2ab48f2893910662c0c79991eb18ea0d5c46f806500d2298c47783930e4e079452386f70bfa3ed433f869b14ca390c5308a0315aa2bcc5af91dd020e0fa420883c504a2297a56ac67f1c86297466a852f11de444447c83e50f7e2b52888c52f0cfe003c006800b080a297c3e8875d1cd90e4e581800f0016003453188ef1e662ab48f591e51272176457b8c7506ae024439788710dd22c3c57f89090eca17d4340839306d629ac473852f13b90e4e5af839322222bea8f2c00b001a003c8f28aaca3f314fc3de51f7872620b448851eb927647968fb8afa98eb237c007800d00161bfc3858701163e291c49b893b23ca0cac63a84b7089647e40484c75926e24ec19588df15c6019c032806923d612ec0488c7523f3174c36951eb927647dc49b832b23d6237c25e8393011a077c488887b0fe61b4a8fbc4a309522d7c1c99110a3eb128c49d51f39fae2bca8f2c8df001e01a437f870b163e24dc49d886910e621d48f251ef8f3e041489251eb91be003c03489371b6a24ec433886523cb15fc04881df0da53cce007800d00163ccc5564145801e003400587d50fb6298c0a28a5ea3c714642888c98a12b17d484a5111881a2cfa661c6810bea3bac66189ac9e673ccc8f1509791be07ec0ea91d90d993cce57d88df1e66350c34e890f101634b43df840123ca2c7c1b98af7120a237c7998aff001a002c007836b14d6239c581870b11d61a042fa835711ba2b8c033806500d2479c63a91eb0d9a291c36b909715920edc8f78a6f161614fc048886d222147c63b28e6ca3df023c1ab800f001a002c56483b714de2c2c8f6c86b2079425e005800f001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb48058a6b06b20e4c03280690cfe479455b90630d2a0fb457f86f711ce036430788e11c9a23e420b8a5f23ef1f443a4c0d911ce1d22726c75b10161efc28b8e4d0c51479633f846912261b54006800b001e00b48058a6b0bca2b9c20c869b1d3e2bfa2f2c70b06b223b41c9800f001a002c1f6810723b62ad47da8a47120617f432e8a5914c2280c1e18a130bc9476e47391da9c8b07ac1978e44a3b71c2c66151a98fb647da8c7c26f0f7902a605481809fcf23b424b810307853ed6017802b15c31ba456cc6090c9525463828903125a1796356848902ea114a2adc46112a6286200fc00f001a002c00f8aa0828b149c643401f801600340078aad15ee151c58f8af3244e29ac0a2855b07da179455b801f156a13ce34a82058c0e3ed200fc3ed0e0a2414247836111da2b8456c801f11ce1b5c2fb89ad144e292c6ad8c9513ca26ec49983c30d5608147f3810301fe13ca2adc547163e051457390630832165c34d8aff0dae25420a2caf30a8e2c7c005800d001e2ab49138a6b15ee24141b088ed15c6291c2168aff11ce46a40a283ed07d6418c575870b0bea361c531852f1e150516005800d001e2ab45798547163e2b8c523842d15fe489c53588e715ee2414247836111da156c06c8ae720c610642fa8e9f08b623e40a2801d128201e46ff8d87159a44f45314f0b8eba277274fc9130daa254647c870b23c9179657b848f06c21c2c8ed4597805600a4005841920de05cc0b781f50261156e8d4800d0016003c9138a6b11ce0d8458f855b15ce418c2fa859713f635941da8e9e8b2f17d458f870b083246a4006800b001e489c53588e7120a123c1b088ed005200b41e183c101fa0914910859708b6135c1c582a313da297c03c8d5b133626ec1288941126619643ad8b0b162620cc29281450f69165e2fa870b23520034005800f244e29ac47389130daa3ae4525899b1376390c32c875b161614948f287b88ab746a4006800b001e489c53588e7148e2414247836111da0e4c785838b08b6244c48886d51016156c4d68a4b192a26ec1e1875b020e3e4455b455b86c2239c1c5845d071a341c2ad89fb1aca261a2adc5fb0bf20d845708ad9003e0f0c1e081030402143c846894f12a2259c4d389df0a2617948508629149629446a5859708760c2c8c7855b19093c2e8d4800d0016003c9138a6b11ce291c482848f06c223b41c989ed13ea356c64a8d4b1b060f0c1e08103020e03fc55b860f11c21d6c4dd8f0b08b6244c36a89869e1717e44828ae115b2007c21b8435040e0c2c287894f12a232144d389df0e1e4284499805b1e15151e007800d0016151c55651dd89d21592577ca030789151e2a389392426002c2a391dd1f3a2bcc90f8b17001a003c9138a6b07da2b9c9108aef15d6361c1f48029005a12ac13a84d10545487e5798547242647740058f9d001e0034550800d0016003c9138a6b06b2477458186ff00ca01a449c8489094612ac25680910e4a476c57390af24421bdc2668912a3b71a248ed52138a8e24da8d4c6810d1e418a587c10d0cb9151e579800f001a002c2a391a9154212b4045800f001a002c49d86ff0e5607940ed8b03244229943448eeb14ba298466a8a03020e23cc4198029001e0034005802d243e29ac1ac83ed078a09145878aeb1b0e105c1548a630f7e484c4c54b0f801a002c007921f14d60d6403382511616217c434801d161e0b4491891bb8f9e46ea910c02b005210640b4521f872600ac0169222a353151c8d4921d895a24ea8d4c00f001a002c393872b2441151e57991a910e22c3c007800b001a21d45318867003a01a4194883300ce1de4416922f0a8e487c550454795e646a4433832510ea0ca40078871011e2c3c0068779245e48c490e88330a8d48c61c9800f001a002c4848aad245629222a3c00f00160034531801d15e648c42a38ab50c12181c3974547801e003400588e30a8d48c61c988e08a8f151c550522f872648b62f988e0a457128c914c46908a1489e1c9802b005a489623c83ac95df0e4c1f483eb202a2bba911c40d07554876007800d00160d8490e84a31491488652385fd160546a6048886f161e00344398275001e002c5318865003a174c2eb85d910662bcc033806500d220b458b921f127646a42518194a43f003c006800b1276128c57b83611212151c4728aad1a2e2bba2a3c80d0f8223c43b28029005a48644de8a2523622bac5548a8b082e1e64151832f0a8e225a90ec393001e0034005836106b22924577921b88c611428d4c5f315c6003c006800b0da6291c2fe85f7156e2ad48d4867d0d2e04a21c9c00f001a002c1c98aa0a43320d490bc7651e35485618f83509fc724142498fe2a427003c006800b0ebe1d74537886916154846114894aa41f110c1674e9b8e363a6a906c8750121482e13084a507c90c4e18982e51949482616588028efb3594512877d0c4d47de014802d23ed481e0f381e108a948160f18168a40703f40f58168a3ef0d34156439387262bbc8fb8b3f967e003c006800b156611e455651fd8a2e17ac6468cbd159a205c5408f11137a1e3c7db89c3a11a270c11951f7872647dc5774f638eba0944478905913f627fc6f283bf146a33543c4828d0aae1e6c405832f0bba3d8a8f0ca330aad41ae1178ae115b2007c8b5906b1a19477e3b087631285) (ReplayFast.packedGroup 6 0x5268928c85050e0b8c6514091849e3a4c3cd4069845a019e1138c9880cb0ff424e9006805b002c01f803d06ae0d641ad8ab11d5a2922014c22906ba0e3200fc3fd07c9003e0838148801b250400e400b95f6002c007800d003e2cfc005800f001a00b455a80291ede2a82014c00d0016003c0168ab5154201943278029003e0e4c006806911f22b8c033809107c22c4c3ea9246805b003c006800b1542145c03285f511c600a4102801f001e0034005924314d600b45738407214a1efc0488b1323fe1f5453e8a8514c6266c215852f1c861d042a74091840a003c006800b12822acc0488b1e805b0034005800f248629ac28b80650bea238c01480d90c5a00b452f83f11ae900b65288ccb1496343c00f851711c60194102800f001a002c016840514c623e43ae852f11de1f0c3ed87890f32221400e44f381b235d2032c00f001a002c5568afb0016003c0068aa1001a002c007922714d62adc5818b130052007c279840115fe34b483191a900ca0fc452f4b03803e0814007800d0016250458b8ab3163e10040484aeb8fb623fa014c00f001a002c550802915ce19fc865801e805300a43488afe840b003c006800b15422bac33f88fb040a2bac00f800f001a002c203869114c90816575800f001a002c55a80298cfe08145818f8d00522c5a7c6c67f1f1a2c5a014c67f003e1a2457384070051430e3b7886d241142660ee812a9aeb23943e885171aea45fa835c5fd0e0219627dac7230ced3a7e07e83e695d72bac57d4d718a8219f2575caeb003e003c006800b167f10045504af7824e0f9a048c01f072612a46fa809103ca0f82048c01f072612a46fa83df12720ca40484aeb801e00340058aeb1541165e2fe859695d7496457d8aeb003e0e4c007800d00162cfc53588e500ca2ad42798f6f160601a457180671b320f8457b84a900f223ac58f4067803e019c006800b02560f7404581d704e213843ea835095c7007c1c9800b07be0f8c253812a80d3003c006800b1f690196006800b001e2cfc53588e50f7e145c0328a5f045e42640348a85150e360c4fb86270daa2ab491f891280d3145c47287bf001e003400591ff22fe163c00e80db01a6205c83540658a2e186c006800b001e2cfc53588e5003e0ec4571806500d200b48d48a63003a1d742f58d710f122ab44058fcd15ee0d6c48786d50dee430c2fa852f13f135c628b800d0016003c59f8a6b11ca2a145438d83085627dc2a7852f156e3a7c53280d90c5218b436a88d71ae22ab28bfc22f22fe2354686525991f22c5a84cc7d1001a002c0078b3f14d6235c2fa874921322ada906c50d0ec21e3a900c2450551165e38a865c80571b542cb402980ca00ac0148c74a3cf240c38a892c961717f4380865c95d7003c006800b16162ad455083e9001e00340058b3f14d63dbc53283f115d62acc7dac02d2352298c00e87c109e62c0c477875d1ede0034005800f003e0e4c2978aad1f6a291c2fe87011cda196441e8a5d163e46be66a91ae9f1b350c00f4f6fa19a007a74fcf8d003d2c2e1f4801f0726003c006800b162e2cfc5358e9f15162b2c5858b1f23ce29941f88aeb156600b48d48a63003a3b8c41e82451ede0f7c482849d1491479e5858b1f1d3e2b2c52c8b1707d2007c007800d0016479c2448afb093a2bdc4828dff156e3e3634c8f8ca3cf0fa400f839307c203f408f810f16052c2e5858afaa02b14bc8e94b0b9d3e29641f48b17003e0e4c25483e101fa40548f3811f1606495c6e588ef1616483449c5015803e0fa41c984a907be0f84006800b001e2cfc535806514ca0fc45758dad052e13840eb81f89d3f0034005800f07d22c5c59f8a6b1d3e2c7c80a8a6507e249645755015803e0fa41c9800d001e002c55984a907be479c92c8939001a483492240918bb2024274fcafb1d3e2c5c00f849d15ee246c006800b001e0fa459f8a6b11c623e480a8a5f2402496e47580789d3f246c006800b001e0fa458b8b3f14d6007c471839307c2496c52f83f115662b9c08f8b0311d601e45248aad08d23a7a92dcb1724b30fa480a88f8a4af1bfc49d410f91d6043a80ac00f001600340168a630eba35946f288e307d20e4c3df85171a1a2ab43c4880b202a29ac1c28e910c5100b600f8029005a467e3ec919ea4ab17d432f52538d9249462ec8800a49f21bc392893ea49b0c741a9524b87fe047c6cc524991d201e2923c32704e149161948270a487007c1c9802b005a0fec1d552418d8215f291fc45b08d23aec57b523d895224e291dc3650bf6289291ccd3d13d548de23783aca46b1a14775401f803e2bea919c5eb113548c606980b4a45f3794686522385961162906c873241948863d288e0a43f0b2c4045213865613128f2c2cb096a11628edc2d108ad089611582249dcf1c6c29586589c9b20dc7cb4e4b8dfe24da71bc1d702612bce3ec88fc94a714444a54987920e1d944df45e581b21a145298e4a8b2f424c3c445478d22261a017c5f711ce1a1472587151dcd007e00f800b001a003c5568469162e244c36a8fcd005a402c5358547163e2bcc017802b1c9a165c5328e370c92181c58186890bc938de1f686d510160d641c98065001e0034034800b15fe1bdc47380d923b62adc30788fb11ee238420b87bf0eb6297c1178e370719393623489130daa3f34006800b001e)) (q (ReplayFast.packedGroup 6 0x24dc45b86ff0f7e14bc8d7868723fe19145bf88e30bea145c32c87891bca29628ffc4fb20c546be5cb8b9b1d462e7c02c8b831ce22e2c05080a3116e14bc3df89370dfe24e477e8e770732244c46e875b010201fc33f88f51da6230447188e50cb22dfc5b78a5d1e9e46bc4ae4ea397362e5c5c78399121e202c3ad80631236240474b8ea30ee21dcc68e8f310cfe3a9404987b123fe2dfc47185170f2229f454292c31ab610ac5b587d11d962e0c79b869916ce29b45bd87411d0e24ca961c0610cf609048e651ff91b647fa751cb9b172e3a5c5c7890112360e64487880b1226236c3ad80a30142020403f805f01062e2c77e888111d222dc3df87db16d64b0c5c18ea31516379454b92c51e561fac46088e316de15645bf846f1e9e06545b386d1250a1c5483852c58a5e2e6c5cb8399121e202c46d8ecb1a52142428b864516fd4b0e22d808100fe020c5bd8d2308d241bc8548b7716ce0d6c1f88ac4a58328944fd8cc8a57f028404e824504a22dac20b87db05554af61ac835b1e9a2dca95dcecf2573116c74952b7818604c295ac60911c14ace4cd8d5b1dce210c958c8cf12514abe12287b8a55b1b547bb52ab81e2191a954c49d254e06bc64752a787ea0ea2952c34d11614a8e23e8c90a5431f6c4e4529f88de0db4228529d901a1faa329c8f311ae194a94dcc8322b5491e1f1924707c14a664748f96a52f06f470f9295803203da949c2cd100d4a361d583a703764a32948c36d074e4a3e235846d00e14a3617e8070a5170c1c8b94d618fb235828f7cd0f1336459432c866110a2234c2ff860123dd4596687899b22c94a2620690c517ae3bc63428ef0a50f278456852858d16439a941c80d19894a0630386950c8949fe2d581bf00e1171630185c4a4fb0db48eb527b88e2244293cc913121e11cc3c9527799221204489527584c61eda939ca1d09ba07cc0384a1d8696136a24cc499143a259a938cdf924da49ac937c72b243949b643a84ab127142e648390b8a4d72dcc0098011002a2ac2934c34d1171499e1b8876f06de2cec1b5836d207a167c27e87b50f7a09bc932c7d71061498e01380250f1937562478c8d078220cc6ea51e98c1247a471852618186403a92fcb67002600540088a649e170d6447988e51e1549762f486e106b9496646f83df07c6078c0955243837603d2920cbe717be1f1c2978e6d247f20d45f25227a2c223cc1e083c304a2041c5d85161987a302447891608d8309143ec8b8b0eba1f6c47a87bf0732028404f808100fe018402f808300c620c441689130d8220cc3f987f116f6348c7ac846909c22dbc5b9827516ee3eb449a88e511e2005c10c879b032a238454586cf0be641c44858a248d830e643ed806100c620b44188913052a1f645c5875d11ea1efc0408083126e24e43608c7304ea006c10c8777042e202492088e098e7018402f84a90966120a360c80b0cfe020403f80610106018c237895d04ba0dac16783ab019631cc36088db0eea1fdc3688a4520e203b45bf88e30bee145c4a246c19012238428180bd0c6e1b043318618a41f0eac05e8960a39b028404e82a711ea0a8a8e3c08100fe020c2f986090cb21c04838400b8016471a8e4c00b239146a600591cca337002c8cd4ca9801632a27d5c00b1f55338e0058ce28b63002c2d84e118016384239cc00b0e711fbe00587ee8503002c14050ab801642aa827c00b209d021e0058086a027002c80940858016021201ec00b007902260058088807f002c01f5037801640da020c00b00812cee0058b3a9bc3002c6f04fcf80163f3a640c00b190120ae005882a9fdf002c7f7496180162582717c00b1c5d1e4e00587929a6b002c69a4d8d8016363270ac00b1c2932c60058cb080e3002c0384cab801632aa648c00b192132be0058cae9d27244c5cd4b13837e06cc22a4afb91ba2bea2a6d1a91626153446f8aa10d36418c489864b03763a4a8ffc51d0c9546a6589854d11be1914831c5a90a3940e6481871512513e362cf857e9d270e6c07a4b1380161534522890d1c5e00743748a470daa202c3e68e93156e40e42fe8701162625045598a7b0b7e37d48fa837c9627002c34385eb11ba00fc020874f14ea29dc6a48f6b1c862c4c4494e939d262a822a6c90f0de229142a68ab29d27002c46f8e928a9b002c2a64f6f85de483a756c2f506a53a4e34a9036992f06c40ca4b1394c620cc3de4b0385da0b3a573c00b15cd16fe58185bf08f2257c488839305ee16ac4164b0388f2244c00584791626138c5228c97195216fc04289110b5620b417d83af160607e264bc479167e2c4c2714b3f88f206e44894b1f836a137a58bc1b903f116fe2df8b13881a2a8257fc1b3032d16fe522847915fe0d341a585bf12212c0e0b083bb154116fe00587930b7e388257fc00b08f23784271439387262a8257dc8690f792b9e419883d1676298a1c9c00b148a3244240881b003a208c405803f007a021c0448d1f15620e4c48986f3196206f455a8a471c4e2b8c1ab836d207a2924434890b14c623c43ae87c123652b8e1d483ad082208f256bc3a90b7f06f44894393801629146488ab300161204042803f007a021c5508d1f081a244c0dc81bd09ba0ea41b684c686bb1c2c3a741498a32144464b40678eba01a403380910291081632f85bf0cb9019e6848ad700cd) (ReplayFast.packedGroup 6 0x20c39a83990142027c040806100be018c85480f50c96147400d84f904823bbc2008d9909c22ddc0ca92bd120a1b2c4ee85fd20e13bbe5c5808116e609d47eb91cd1ddd4bae5bd874916fe0e6402f806325d32c9c974851d0c164afc32352e98c9a4afe85783bb01e92c9e00c860d164d3d1e1cc805f00c63e9434a928120de0eec28e8e87803203d2659cd4320de04a24fecf1312611d265cd89fd17162dec040807f0106348c6c390a916d632cc3ea88f90fa21d22659c9fd17162dec6c38b6b0106020403f8d232152238c48d80a1013e2e4c70b87cf0e92138427192bd08b611a45bb84c700f20ec446388eb1e1e0fc47a3474987d2100420c8b7316ce0d643a449fd99662e4c3e0891b1c2e2e6c4fe875d11c60e648498fa69967020c040807f16f62e6c69190a91d0e27f43ae88e911c6246c050809f1966138427192bd08b611a45bb84c711f224141d892a10f7e2dac1178f0f1a1a0fc453e8f470bea26ea659c3e90802105c5b98b6b257e0d643e28cb325cf1d743cd52e584860882971c7b1010201fc041890311c2182483852e186d646aa087c681021d4b7e107823ca5bb239403c52db86e63e4296cc81712cd4b5e5668d491b9527f65cd883d13fa2e4a96ac4fd0a814b4e40d890ea5a31f6413a82a2a59f02ec4704cc991da1c2c3448cc91e024122966c5fd0e2a390a965c87f10054b0e0e7865ca1470f8485183e49e9b032c0b44ed99236028404f8ed9080201e47a684e0a0d7131410b84589e73347c2624f378c2a2382798c3fd1ce9333630b8ccc9d5315ec3644ea78f8e1d949424e8b9ab6325449688d119911ec63d88b969cef0eac05b89609cd307b43a94e578a021502723c245054d34460c984569647059407d482f8496252a3fbc8dd07fa0f823f8c0e70d3d1ec6688839911ba1d6c040807f0106018c72b8b930f622c8c5c587f10d2a4b2c5c180cb1d4a14bc3bb8775148a03b405b90a911ca1fdc79c88f50fb62dac923822f1a262dca3fbc083010201fc3f88063073234449658ea50eee1dd452280ed215202e45918b8b0d2a2e0c29788ef25921ec433f88db0fee3a2c3688a7d20e2266c83547f196fe238c3d88e57172634443ad87f101263b4c6868b8314fa356c54a8ea9171e2c8c5c58e5717260e6473b875b00c2018c405882f00b22e7c4748901108e24a43f585591c8d1fc672b8b93014602843f88f3111691fc672b8b930fe20e6444f8e689a4b17d487347f191c61ec472b8b931a22028c0508d2517063b4c3f880a301423cda692ce571726028c0508d251d4e3cde4598f3190362e6a753ce571726028c05087f18fe222e2692cb231cae2e4c05180a10102020c5cd80591d4d2c8e3d88e57172634441cc8e770eb6020c031876f0ee21f545c78ea501263494798857f16464b2c5cf883316fe24044718ecb0f162e0c53e8d5b1c8e3cdc49447b18f621f0c5c547b19cae2e4c68887731e621ec43e892c316d5395e3e68e56a57720b47344e579cae2dbc1cc8b9b1ebb257c5bd4e579a220e643ad88e51cae3d743b792bb1cc21e244058e689ebb2e3c0498f5ca5772e0c72b806325923a2c754cabb17353a2e5c5852f0eee1dd4522806106fe090447788e51a220e6473b88dd11b61d6c040807f0106202c3fb87891e56145c5b58b7f239a1a6c325824504ea441c05b879f1d1610141f086d119aa1b042449071159e479c5cf4e5780c60e646888e5725962dfc542842b110619fc030851725762d9c34c8b830bd6153c5cd852f17161dbc75452bb80c60e646888e5725962dfc28b8a8713ee2a142158d8314fa343c472837f0cfe020403f808301b218b446b85f50bee2e0c83885eb0a9e29b45cd852516d64b343b792bb01260e3a966c883073201840318ea91716344446d808100c21ddc3ba8a450482473412282751dc604946ab8b9ea597236c964864a9caf2a142158d8314fa343c1bf8d110cfe1d6c0308ea50ede1ddc5c582411cae1a5434d8b8316ce23bc29785eb0f3e15541228045239a2daa72bc05f06fe032c472867f16fe03ec28b86991cae18b2963c4fb0a414a0e47187cd25053e4e3e38e8c9c8f236c7234e9783261b42688c39911b601840318e971736243c41687751a222c9c5bf4d118106020403f8e7711ee23ec74b8b9307322e6c487880b1a222e7c7c9806100c620b43b792c7215223943df875b1f4f17ac28b8893237a1e2274bc39911b6018c964864516fe238c28b8b9b1a222e7c68e8b8b11d223dc3df83991cee236c3ad890f1d2e202c40d8d290f122e3c292852f14fa24045c18d5b1f4d344647b87bf0732236c3ad80631a222e4c68e8b8b259219145bf88e30a2e1a345cd890f00b2202c44f8b830f1224dc2fa8a7d0dfe266c7214d119a222e6a964c4fb0a394b1e44192c588221f7a688c399122623ec48780611106018c41687f11a2224e273bce7717362e5c1cc890f10361dbc5c587f10eee202c489845b01420274040807f00c2020c70b893916f6348c7ac8469099242a41208b7304ea3eb41518b6b07d62b1273bcb9b172e0e64487806100c639dc41651af8f8e4a12751c72f126d39de5cd8b970732243c46d8ea3173e39dc44f88f71d4a33d45bf91ff0c9533d67388b8b00b22e0c4718cf49cef2e6c5cb8ea3173e39c45c58059170639dc1cc890f1016236c3ad80a30142))) (q (q (ReplayFast.packedGroup 6 0x3a863b28ea09db31f1c7994ed38ebe4a0a767c84725313b2e47591e68b2f23ac2cb402991ca00a2213c8e7084d341e4738d069d4b1dcc8214ea3920a4082729c9051ca53a2e3bb92929ce321a47244e6587fa482a69fc37323691d56190875499eb173c96a4c73843a3dba581c21116052e7e05f91a497371dbc8d14b9780be004c008801514c52e2e02f8fae970702fc84c4b7f80be004400a801316752dee5e8826518b12a0e02f8a828fdf004c3f74b73986e31c40878c4496d748b43164b67933e295257dc469122529161fa84a907bd1ec6244892a8f3b0de447047498c0e2382365c66511ed1b0634c8d3e886314fc3dc439b8e163b321ccc37309660f7a051c6611a7237fa050c36b023e0fe41f1409f802e03d204ec8e7008a10c47924093908243f2041c36b12c239dc00b924681031f4c3ce407f81b20fb41c54063843209ba030caef1525017e5cd80a3173e2e5c0498b6700c23b8402f8f4f1a8233d45bf405f972e028c5cf806100b22e0c7388b8b1dc2017c3d888e1148a024c5b3809f013a01fc031808116d61f1476990cb256e05aa031cb9701462e7c03080591dc20e64487805f0f62238403f80831d4a3ba447b8609113e3a8a030cb9700be1ec4470809316ce1b2c0308ee9215e2dea030cb9701262d9c77a86cb010201840518b9f172e0e644878063105a017c3d888e11226024c5b3809f013a01fc47d88f902d21a6406187df026231cc56a408181462e7c5cb8399121e017c3d888e11226024c5b3809f013a01fc20d88fb11f205a434c86c1018604c463983de80bf2e5c1cc874916e60e6c02f880b122e2e6a02fc749172e024c5b38d410e920dbc040805f16e60e74050826f16d6032c0498b67172e3d3c5bf8e6506da29140518b9f0cfe1a647528b830bea1f4428b862d14a2332c3c4875d171621a457d8b7789fa40f25b9c09316ce2e5c3a4841306e2017c04f809d00fe05a40b9869902611d2602f8b7301462e7c5cb8399148a024c5b3808100fe018404190a91736243c489880b08b62dec857841908d22dfc47c8b770f7e145c75f8b6b0e923a2a75fc3eb045e163c749cd5d1d7502865cb809316ce028404e808108364b44156405f972e0e640518b9f00c2017c7ac836b06e6120c7494e67842208f2730c46f122d385e06583ae9aaf0b344014b938c1e355a5c7cd651bca385a5b7c25d07bd2c9e00b80f8957737941da91b68127024c522c8e517362dbc365cecf1eb9024e5cd8b9716f6028c5cf8ecf121e244c733845b1016024c54389f7148a2e2c040807f010611e42348f5921522ddc7d68ebb158a088c5b584171d15024e0498b9a8533128c49c409395760a645c98a4517161d740518b9f010201fc0418ecf1dc2243c489880b0f86398404986cb0f1214245c785f30c0e2c9a365c06311ca2e5c5b786cb074223ea730ca4517160a645c98abb0f86028c5cf8ecf121e202c770875d010201fc041878b0f1a23042848b97171e0164593c609170641c43978701126e20cc9424abb96fe0a645c98b9b148a2e2c3ae8b9701462e7c77088e3157633d440588f70f7e331214ccb9b148a2e2c3e08ecf172e243c7ae880b148a2e2c3ae813301462e7c040807f010642a44728f2b1a121e245b582231d162c9c2028298964f017c03191cd0a2e2dfc3658b2701e90a665b98a4517161d743d88081048a09d414c821911ee238433f8e610be62e0c08390149d17028404e88f911f61b041514e51802e3942733cb7b010201fc0418f5908f22dcc1f690a89ca3083c4b04e179fba189a691c35907892e3e3228ea50c9529165bd8b971d162e4c7338e5101462e7c7ac8b73148a361c5b580451a46361c5b580a3173e028404f808100fe020c56a84e1171e103485488e5045e3e2475f4d2381462e7c2518b771736028c5cf8b971eb22dcc5228e671ca23b3c040807f0106348c6c390a916d62394022822f0862385a745c0a3173e39c45cb4e6781462e7c3e68b971ce22e4a728c0a3173e1ec41228e510f7e1f3477b87b69ca309143d88e670f6e39443ea8b969ca32e5c5c985eb048a1ec40518b9f1cce1ef429287b71ca22dcc52286931d9e020403f80830fb22dac022855514620ed47458ad516f62e6c2518d2316ee42a44728e169d17018403192ba9ccf028c5cf8ecf00c2018c42f8869257539460518b9f172e3d645bd4e17845e4ae475d4a4587de2dec5b58d87172d028e0518b968e93084c12040a396f6028c4728e671735028e3a48b7f07322dec02f806301464ba2365c64d0c8e182c28e40a396f63bbc3a48b7f0d2a2e0c475870b0d362d9c3658b7b12361ec4050809f010201fc04190a9148a14946c38b6b045e1f441f880451d96028c70b8ed916e6041c1ac8ddd048a1ee447a84e109c6122422d8e8b13da0e226eec3c51bba0a2a522c74916fe1a545c188eb0e161a6c5b3867f0d962dec48d8d8716d61f440228ecb01462e4c70b8ed90bd62dcc2aa914b2091028e05180a10faa215c45b46cb8e922dfc1cc8b7b12361ec40318b8b0eba1f0c7a38b8325d63b2c36580190c1a1474967864a8d972e2c4748f4717061c2c343852f010201fc04180631dde42a436585f311be182430591c71cda4b8c522857d138220cc4df8cfd1ca13bbe6918b9a8d971a6c7a3807f02562e2c4748b830e161a1c2978b671236) (ReplayFast.packedGroup 6 0x3f3a640c05f190120ae02f882a9fdf017c7f74ddb80be376a561c05f158538be02f8e2e8f27017c3c94d3580be34d2712c05f1c49363602f8d8c9c2b017c70a4cb180be32c267fc05f19fd012602f80488097017c0254cf780be33da038c05f00e132ae02f8caa9923017c6484caf80be32ba57fc45708a2077c57f533f80be1fbc0088015002601043dd533d9036201299dc05f0dd61b9c03853398bfa1c04721533781e206dc0dc91d711be191a99ac2f904814cce201911aa663017c8d48911265f0bec1d6508580be00548424f9980be1c943938f989543017c550872b0e520042550c05f0e561ca4009905315414cb649c90df07cd4cae2d485ab0c954ca64788f4319ae0f0a947c05f251d4c9e17e82fb075d4c96077840b1c414c8e02f8c9110054c8602f847308e211040388cb10ae61b3a843c05f002a421a87ec05f07c61ee487e87b69fe3174c30786d317261b247c4c1b323cd37b605b81288bbf079c7f845c19f1237c20d4c52d0bbe1552048c3eb04a223c43e2875d11ca08bc3c78a7d150e343c64a894913ee4b9c3cf83c1078a02441438389071a17040e782e1035225cc6f64ec991ba1ee4764931b865209ba8abd1570cbd4c661bb80171a3e0fec05b8b2ea62f1a1c721531191d224c4986cf1325cd27f6474883d13fa3b8a81ec6e70da12b5e638839392063142149c05f260e4c2498c890d1922208c0d981bd207a0db456b8f5108ae0eb41f487f90fea0c8c1668223047a2b8c1fb840f05260a841c98c4f120631ba1c9c4891036202c25b8393261a1edc63c530d919a22f48b5930d0f150e4e02f8011002a0e4a986ca7d192a23445ff8c4316be2eda81ec05f261a4c1c9849061182e4c6440d930b19221bcc0de890d0b56202c46688c5117a40f400d877706de1cc41d68e6f0446084411b916b178215f43e788090f1620cc438886914fa4c546068d0f263612ec3cd825117dd40f602f930d260e4c64648930920c2305c81e887112720c9c41193110b561bcc6039317037a243440586d5119e304c57188dd10124bf47389320a07b017c9869307263232449849061182e06f4411890d264624e449b81e7262a174481e8ae318254c8e02f930d260e4c6464886f3180e4c248308c17262e202c36a88cf10d24c861db8c0ca63f201c4008325059d4c7609681e8a63724ec398872b1cdd4c66986891108de11e460253178cfe1a3c6098d41174d4c5602f801300220054524531390024c4c402530da60e4c24485930d08f230728f5c68123d54c4e3bb931186460b3a986c05f12164c1c9848ca90de630b40de86d5119e2334627930d075e23e447d82230f7e19fc987c5171d654c36485840d18394c2e608890b18994c2602f86ed0dde46a4654530780be49dc4874ad780be11bc56b8ca88b63017c4808905093a418460a85b1181d4c1602f85b0a56333545678a91138220f4475868712821c2c9588e42a60709443e5879e95d7105c57553018a5e1a2c4778ed925ff3b04330511f91ba236c0f2911ea5fb173c27e857c82f3006c2bb82d081a31f643db40b59946251c068817901694bee09283e6a5f3006409552f790ea24fa8f3c1dd23cd4bd60c58456a5e7211c5f245e7897612e485441cd8bce14542a740a98d621aac0e680a8a5e312b425590a8a5df078c06445dd9016177445752ed8b8e4302975c48f06c20f22974c11501094aee3ae8417177a1f3c95d52e390160eda96ac2af0fd94a7628b929ca5a3123c967ca25159624ca95ec40107bd4aee47785f50802106420b8bd717462ef412886851dd63b043cd52b98af614fa95bc5170a5e4a763e18d28a53317d434183b6a5272f641b08bd6a50716742bf523f8d021c043a7522d845e2f0290cc1e30979482e36986c9036606528fbc06b0df9479e05f8194a39b017c49d90fd126d471e3e685170d1a3d928cdc05f0022466a675c75d19d547165f3923f17c546e63e287c1179d326e2fc8229193546de71986d30d9206cc2d386fca36b1c044ee51ad920e0a0e1418f42a34b09841ef51a38bea1a044ee88d90a6614c4501842ea303079486f517f8972459a8b5c72922d321bc49b516790e224e28b2c6810bea1f0429785170bd6455c721512f865621ea892c05f002600540088aaca1fb078c67b50e1845e289a86fc3290fdf017c3f74dd586c237527d3c8e31f4d42663e49098a09309dc82450ad87e247da821c37f20913b5e47490429d430d6476b439b92820e6a6e0c3ed1b8125de4098976969f23948c0487991d23a8243bc377169d1be643b808f10f11bd637a806d0df1423e84d908e9bab23b46ea4deb91ca37aa7d3c7cd1f4d426647892188efb238c3be4ebf91ca3afa82fc7d122fd01a60128068829300940a4505591de45a209ac6850269289e4738a26a093246c03c462191c61882821c90121bd40fe01b9124a05724148154ea7906a3a9a810c8ef22c92e3e4718b8e8bcb239c2f2500d91ca46e27eec8ef22cd330e4738cc29daf0fb476b496d812e25b259bc4fb166d3f5e479900c9f5f182c82a4f6f961242b27aec42320bd39064828e40873723ac1cd4f598ebe4a72792c8e71e4937064798dc09dcf23ac7734f4f8f9e45aa7a3c8f3238925de47289769def23948d6461d91c618724d6c8e713593bd6485912e9ddf1a1c8704ee98bb240fa770c8f32091)) (q (ReplayFast.packedGroup 6 0x1ddca3a5487811650b400d801727fa0654036851ca90b0b241105483896a12dc00954818f1251fe631880d18d151f646d891708821b42a3dcf13223151e64828c14a8ef24b44959447107a5122a3ac32b0646200aa29d45318e151ce47488ed17f151c64718c36a8df079c0ef86cea8db12ec25c8012a8d7305496ed2dd17d551a60d78194a8cb2f8c5ef8bed17ce4ac4a3254678d0e310aa17c08d285e50b400d80170a3a01b40ca91e89d1350f46238e8918b951965f18bdf1db22f92a31c7bd043223820b8c16f02e206d407c54618eca1e6aa2fd4331885517661985f51881516e6188765185d516623a945787ea0e9aa2acc090bea301aa19c8ef18b150bea168609285e0de400d850928661474037859b0b423b6c30486c90faa17643ed91e90882245c2119455093a402ca2654558fb6023c1a788b4a87b50f470c8c46a8a72404631544f899e22d28ebc40b23ad50cea19942ca1034204630542f86f250b43048cdf23d2110448b942f289e1c7c2e88e8b28894d7e208935ea88b5114634545188220e9aa27d42d0c12006c364856b0a3951365ae8b9918b62f4c6008beb01230d64048544b98e21c2c62254498e1630f2a23cc6b0e163102a22cc71188a318c62d92b11db147c66208c6b18ae317ca21884723e1510e2978c5684e709cc1104e1991d23862a20cc6918e231146318c37101a238c3c4800380060e6aa1fcc390d02311aa1ec8ef1c3150ee3858c42a8730d1c17f5433a86647a2a1bc0030f1150d64878c6ca867110448b8c6ca8633984636542f8e4a0de4a1686090d9223842b592c8a85b006c28f5429a85250ae3408689175550a6615868f1759509ea1388f311e230f2a13cbf511de2fe2a12cbff11e6310aa11c47300e12b9e573883d106e2e6c531542186da441aa0fccd3078142160089084a83b16ac400541b86da200c40e8fef25eb4a3c97a541983c6077422c541783ba02fc09852eb91da4baaa0ac6eb1f49504e40694118ebe46c2a07c52f0bea153c21589bea81b01b403784849d531854754540b8916123464253b180264ec2141c765050550261a19407894a1382a02c5171bca359456f8c9b9a1a109c3148c9b0c4d500e658847b0dde2ae424e81912803136c26f83ff03f14ffe23f8827122148de1b69236928b238c4a253fd8c1247a477c86d0a7f7216c42e919aa7f33b4431385f718754dee038847526f54fde2ce8e8aa7eb23841b7837100814fce46e83aaa7e3184c091867ca7df08ec1d750b182f642c29f6c32704dd4fa639593e8a7d7232445d8edca7d31ca43f753e5918e22ec9f253e786ee0dd42a653e5845e1e2a9f1c1e106e611642ef82ef05a14f865dc901d18d14f0e395872927be09b49e188dd06ea4f1c3de53c384da0f9c9e186731d494f7e1bb801104da4bea9eec37501094f6e36b89aca7b3047c1ff83e4a7af219c49c53d580960a8a9e9c4b9097600529e8c64916ae03d29e7c26107c94f3632581570c894f2e25d93c982360f929e3c53b00814f160939388a7872bdc1f392fb27124e4c9de803c95ef12ec57b53c1a1be1ee29dfc127094e0f9a9d5c53d094e12949d54d1b9a3625aa9dec53b0f794eee1fe9376a773127422953b584ca0ff43eb93b4a76f04949c953b5a1fa3cc29d9c31d11694ec6008801514f54ebe09286130cf94eb62538a8306d60fd4252919b07c54eae009939ea75321b4435919aa74f2184431919aa74b22dc45782f7069d414e39581270976022c6fb87b320a619f43098084a74715ec98f53a186d60fdc73a539f8a7614f40088040a73b00540088013156d4e6e1b583f726ed1ce613687390cf915a62b485db0b42141a73fc6d51cfd4e660de80f6a72f0aac15482f306a54e561b583f723494e4e3b9877100794e464b080f7271f01ac11e538d85e60d429c5c5c90a7d4e2643988752335414e82986110cf9156e6618f251d421b8c37082310ab54e1e2fa88eb13b94e162d5938509be136c0dc841900e20bc47be8454a70b16ac17b807103662c4c229831906f20d4440d82d0a707105c26d84dd068e06e40385381900a200410f82cea6ff12b449c537d9f7e24e4432919aa6f324349bc537b81de0ea29bcc3a901de1e4a9bbc26507c511d623b847500e14dd67d2928103764dce2d48070a6e31b34364818b0ae601c29b7cf15137a1d9c217536d91b64dae4048adb0ea94da63ef8d6aa6cf1a546b64fed88e23fb29b2c909120e302a9adce2f26b64d8e488890f247f1bc48d4510d8dae145c886923ea6c30bbc1694f75908e3dd4742535f846e0e9a9aec913121e4d6e41291a8a1b31edc86c87b8a6b31cbc49f535791be08e423f83aca6ab21d449c535388ae077c0cb535191be03cc1d6534f88ce1194038534d88e611c4038534b8abe32929a4c8db19fa200c65782fd0b3e20c29a3c4711901107e1d3841f07594d1624e83dea687065c03881df08e24d0616184509ecb145c7b252a390b62174008405f80be4a8a939c05f24e549fe02f927ea51b017c946529180be4a4293bc05f24ed49e602f92788017017c00551c980be47228d4c05f235132a602f8ca89f57017c7d54ce380be338a826c05f209910b602f842c9c23017c708473980be1ce2140c05f050142ae02f90aaa09f017c827401380be004a008c05f0021005602f8014a0a7017c8294fcf80be) (q (ReplayFast.packedGroup 6 0x6f40df83aca58b0234962552187ee53daa8bcc09020e2e9aa88cc63188a316c76c8c68a9bb0cac49b545986d65162a6bc36121310f5e0a983d72a2e079c35b95112a2a320ca44c5d900293ffe16280130eee3ffa49ac36b29ad0f5e0a985a7230651f430486e9267624d4a8b81e729121cd404785cb0bb2130c2639191259223841eb94dca913547ca8b81e702a624d4a3e933b0c7a190c30485a723061c7c541867923360caca9094892a4612faa92c4750751548e8c192c90a3a1ef4470801900361f7c1be8417047611d41d75521aa2e1c7c0f381530b4e460ca3e86090c7a19e48cd832b29a624d499d919125924ad41ec84bea7670cac9d9551f82a651f4a8ec6e918d9536e13287bca58b023c263493582a651f4374863d0c12169ca8b81e7126a1c8439294db1506534c636912511f60c7425c88b50a3a006400d84fb11c21ef4962837caa3705ac20e55198eb61ef47c75517a8fa18240a99515003213e4a73551582a6169c28e551386ea0ddc04454e79c661b4aa4ac08d03be3be4369548186ea0ddc556547d82a650b62d38522a58f0d848d851519bca5202719c1b303be0652290d28f0759054e2908e330c12054c48b847108e611048a8807082a738cc29092c7285a054ca4a915d2a261764892542d8a42054c195915d2a254b1e71994950a42054ca168ea9199a38c404380890882245c8924e338a42054ca168e3328de3a5c96394e72a26176400a8aad28fa201c21f8916aa27200440288db089a1b42a73c32b1906021a963c6c90d9e236c2268806a537183ca734b4383be021430b86cc8a434b1ca1681530a425254a67929b003200442ec8b42a53750b40a98521292a18248ae86d1032a01b403592c9263d2d0e94d8b430a394b1e0a9832b25365442290ce3328de544429094b90d923ba42ec92c7168701bc98945219c662d0c00a86d10a42236c037931eaa230cac82b9312aa1f064c556550d9e263b3aa85cccd1fba1b22a84c0110ba23a5e30b8e96a94f305c6328c3918d62f545f68c5d188e300c1ad94a6aa0f30dc4738beaa953541ca548bdeaa0f3eb48218c0f28aa2fbc6068bc121323042a54cbe717b22f5c5f28bdd177a52a45f155058cfa19d434c8b9eaa0350fca805503875e51a43685501982e319461c8bed18ba311c1ad8765281d53fea458c6ea9fb17c42ed54fb90fa2dfaa7acc1318de41245e854eb982a410c5f547438e862fb2a72cc0d107a30428b0cbf522c22f1aa6fc725224941ce6098be906b610da73bc36b1cee0f8a572d07315c9531660d8c1f1db2308aa60c8e700f1523e63888e918b550be04784bc82a750b4a178609292a054c9fe81930882112c48b8fdd0d92523c24f84a329d652fea5f9012a91f50bc3048153285a4ff40c98fdd0d92110448b844b292a523ca6294c1098953464238932a98b12d4a62548f8966182463688e109f6404c34a90369fbb3be427c808882a7243ca179495285a53446138fdd29ca131ca6f949529ca182463684c7011e1cd434a8fa529461bfc18e832728fe52ac24485090f7e523ca4f87df13ae105c33c8ded02a60a8c1118c71125a2b34540878ca91f1a54a5186ff28fe52ac3df87d929ea31c4a47948d29e64b7445d88c70f1153d695586471bda03b4a76d3c70cf15396a6786ff292a122428487bf29da53943208c6d080253d4a7cc7d9288953d6a51947f295653c4638892d159a2a043c6822329ea53de1b583aaa9cb5254a7254f5a5ba53ce9168bd8a9e331c44758c449bcf379c53652f3a5e62f8aa74cc6318022fac6228c5b1772211c6e08f171265539630494e49a5314bc69454d787ea2cba7eed4d1285e52547ee94d7098d3f7661394d1295650bca4a84890f7e533c37f94e929da31b43ea869b287a318c6388c4518b62ee442389331fba2b32a77c8e517d553b625294eb8e3e4492a74cd4318d9539e38f8015002240daa72c64728d24ff2a71c69529c3101447d54d7863a0cac04794d6a9bf50bc304808f1df21b22a6ec7bd2889536e27b853ea9b3318c4238c5aa9af534c45a54d1a85e4ff40ef94d10e4a44942558c26a9ab103c1d454d38b4217b2a68d42f299f1824a66d15d0d91532e2fa8e6ca99340dc809518f8fb2463aa17d42f1c66147c30a84fb0da2531e22588e0a98b52ec89254c384a23282a60c087297f13ec47054bd86d637baa17ce3328de50bc71986d10c2a147aa5dc7250d9252e630a861701112d0e00a801116861482a20cc630ebe5102a5bcc37182a311462d8beb06b652d62979386a96752cc4828901181d52ce60b890918c952b6a568c6ea96331644748c6ea95f50bc3685469817251a2a56c8eb188552ae60a890918c552a61b094a78bea4262a52c6150c2e021aa51cc71128231a2a49cacd15025202a44c08b011e524c3358734a90f232c4748c2f17962f8c8568bb0a85f147c2918019168550b6a17942d292a004ca449487285e50b4a4a801327fa110448b849f184d5286a4f8f8f28a61efca2687db18e2318c6348beb125a20344729436a93f51cc60188f118b9527645a85a10a39521ea17942d292a521c009549b98c6316c6228c6917723004a4cc1072601525e334853ea92b079c0ef8e30a9270f4c47d549191ca1e3aa47c78d291b29f46f28d5b154e24b44768bfb17fa02045df548b91da2ffaa43d4872913) (ReplayFast.packedGroup 6 0x576e47095d986f250c2aebc6090a3d57461ac8bfd169e2efaad1cc6b17aa300c1ac9098ab1756ec2a8cf670aa25442abcc29506595256a4a8bd2a863021c044808529f53ee6634883718e13e86ac58bf48c830b3422c443d9c3e054c1b6851f087a169c321933b251e3ee4290443d8a3e182470f836d1cc250c421e864111ea45741d588e11d2e0854556443d9c3e147c3048e6106da191c07695a30a3e182432380ed2556387ca18836d02a6457428e94a1207a10f4abc8fa1202555e638f85412af22e7c33c4fa1a862387c28f8e610c123cbc10a900b184d10f637f8609223a191c07692ab1cc20db47d0872511c255e45568e611d1610f4a4d55a399be2ab2abcccf307f6568caa85485a90a004aa9ec8012afa21faa18d4311c3f387c3d1953d02a6147cabc87d50fb2457428e806d00de169cae8940d2b9a1a6c34a88f52bae136c26e8351011607e2aebd4ef294653c4ae955d591da3002ae9c079180957468ae851d00da169c7c587d90c12573432088f519be2cbaae7d5a3025555e6a9e851f0c121e8cabc851d22ba01b403785a72b9a1a5436486d1223a409c39a8017018e023c42d95cea02f023c80b55c386c2570aabcd53d0a3e1e8c8ae851d00da01bc2d386092b9a1a5436486d1223a40648138735002e55e406355cf859e2012ae6c6092ab6191aae5c0852249572613683deab8f105c47d54e9966653a2ae2cbbd1e462f5aae1c3ef19913d4eabe92531ea51e8e0a995c322ba147428f806d0b4e18247c588e10f4624e2ae1c1530a3e18248ae851d294201b481e87270e4a409c2e69167018d57061b583fb29ee238410a8b2ea93330346088c09174e2fbca4c8c0eab7f08bcadec5f50d023acaaddc6870d1a30aaadcc3ad074e104c07b4f8b91be1b4488e8f8aaa7b54f4a1a554587fe411c6fa4fa1aa8a3e842eb85409ecf316c6228f6718d156de08d919aa7cf4f9c47055b5920a56ceacc8928ab4b305c6328c5d17aa300c48a836104a21d94ad289b0ab5f56bc61055b18fde466c1f255af908e307aad6c6772b4317542a0502ba056568460755ab9822410c5f355a9981e410c5f255a7817e00f2ad2ccd51d11366e3078d9aab4707940ee86ce922b245461c557baaf624a2ad0cecd182106b60d68f8aab3f1cc455652538af2494aacec2c106830d0417f559b807a00fc00f52518af24942accd02518450fde1b583f7074d565e0d88f8aab2b437c1f24ef98d9a1b443928ef8ab2730f47758bb0ab2330fc7758bb284cf237c1f387ef04ce00fa171c89b05c6224aac7cc43186a1a145db42bd887210dc18682bca2b32fd42f591589fef06c47fb558d91c224e47c588a5036206b426f558b9c862fe28acd15917f1099e46f826707cd562661793171855561e46f904529492c7e0dd8b1eab0b0d845ff558396fe3a9459d5581816e00f2abfc409075555f64008325100d55eeabd883d17fa3a8c608557b981a3a8c5fc5579900a023c167557790e2415aabac235044155ce045887eaae3063c04253dd86ee4f72ab7c87504c61ef2ab6c23b074d55ae1a184daaad317d48d854cfa99e4ff4a8f8646aacf533c9fe86470e4e51a2ab2c8e517d150eea1d8c6eaac7137c26d840b162d558633c80b7206d557e3bb82c5100d3a666148c1b28f23a62aaec67911c204943bb803caab71b24a8f86d0aaab31147218c5aa5273eb4949555187c20f7c01e82672335553e2478bf2a2a74ff48a9951f83c251a2a8acc5b188a2ccc4c594c79e2624caa5fc71f0e4619e443b919b221240da71bcbb70d1e30d2599cc15091e30020b7c173166638dc0b754a1a2ba14742d386c8a92b08bc5f54e1f921e1ba470f5489868a22d2a3ec727224917360088194887b1de49eb801287af0f5c41e883718a90f5e62b884718bd054e1eb951529121854a4a84fb09ee13e400d951f02a6169c284947d0c8618f4374933b087a531c2e680152a9a5114700918f11c21764aad45cda946380419583270f7a1f7c2e682a111f5173621184890a425564a5084410dfe1b4a21ec3d72a3e545430a84fb02a651f4700933b0c865224a4a84f709f2006c3ed85cd2a9e1314232843d2a9208fc20683a8887b054ca3e933b07ae547ca8a861509f63804a44949509f213dc2e6954f098a0d2c31e954d0036006421e94bf2aa1553e3ed831d11c2552421e45cd896a553caaa89370b9a0052a63c6152aaa531aaa6c60926ce553433c555b88961b4aaa4c36d2a915566191831d05fd554630a86d3089a110417f88ad2aa1476e257837323b5522627d84f90c2a201ca3a8c83089a1b4c0f39488aaaf1e246f28aa7112a31a2aaac4b50e4a0052a63d4c70da5554e1638806aaa30bfc9d988a50bb60052aa7c4b5096e005439288650bb5553638f919aa92b079ca4a554b91c20dec1bc9036aa930de411f53fba3364fec2bc8804aa8f31145f58c011b822ee2aa2c7211ff914861b68520aa8751d41638803100e15e443f554183c6466a21ec449087a0bfaa9fc6b71002176443f553daa3a387aa9dd47918e154e601d82a2aa6f0e9c1d7837101ed539e30a94e6aa6b238439883710109539e00c857b29cd54ce61495319282308aa60cc17187253045f6552f98de2504633552d83ce1c7c541801506561ef2a95cc370bea3112a94cc071872410c5ee5527875a0e9c1fc80f6aa47))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c39281530d721adc2d385090f7e3e743d180150fbe55dc6be8f8f29de454454595109f3b470446e955323820dec1b98f9d0dfe14743ef8015057e11549a791d92936106c0b6501981ea169c80c95fd8dd2148aae9d5d329d323944718bdca03303d42d38523202e03d42d391832be250d435a8643267657f400d84fb20321f64b0094f9231e53a4aead5c12ba9580607a933b2bfa50d480c87d909f618f4af886ff0daa054c6418c9f24a220cc16382ef05d61cd40ed84df2baa36fc71f8e999d322b447b08c451eee31a280cc0f5267657c480c9601288957f607a86b902a657f2b00c0f50d6e320c40282c71c3d57f670f827323820dec80955f181ea169c0a9851d2bfe03d4a1a85a70a461ba499d863d0fb64b243ea86b90d6a054c28495f12bfa0eec61355f188463804af891c0aacf0c9419087bca95f1c943939355002933962388ce4a86b03d42d38ef90a4550564718c349df3547407a427386f20b0c22c40f581ea006430a84f909f6154413986c8943b56ec60a8c5b188a300461b852f0e160d849c3459babae2faa2a8c9170da244744708445192d09ce50e80f509f213ec13986150032054c2cd94150e4a1c9c00a8ef9204e01b439085090f7e148cab3867f26aa1542a0ac59b143a03d427c84fb04e650d40a99414a883528ca815415a82a510427c8615011652baafdc40d074d57e647d91f3080a04a2a20c5090f7e5054a2095e98e3e1c8c00a541589f2185400c9414abab53bcac6cc1518e2496c622558b8e46553634a954ca9f3176443e54158da24474aad94cf204e325ca0a88f500d63fdca7c94a31c4253c4a7795d28b37287407a84f909f609cca1a861502a614243df86d1223a166ca51958d184d166e07a84f90c2a1b440c5911d143a13ec139943502a614243df859b0e4a1c8400a95d52bd21f64ac555e9a6aa1f7aaebcc3717a642b45dc55d589f613dc28487bf0a3623840388445089e4afc19f87d905fe0a8447d867f0aa15316a628c20a4e749ccaea92caa9d313ec27b801b1c0253a2ac6c7250e4200549aa958b0a3642bc3ef934f1efa575a2cdc0f509f2287427d82730b36540aa4ed47f2939540ea3f8c71293b31a4631949d186d166e07a84f90c2a1b440c5911d143a1bfc27d8273286a13dc00d81530b36380400a85d90e3e53a68c79444a96f30cc6208bfd1d422ed2a49c36d08c6103458f540da87a579a939d47f159a2a04939902317c9166e27d84f70a121efc28d8071257e1f6419f86f90b364a3ca4952bf857e1f7c47084452a920bfc18f831b0f7949ce811858f17992c7e228831909b5287648795f9286a1f543ed80f509f213ec13984f70c2a006c00c81532bfe28742918c7100da01bc11e8f8b184e52ac7c786ff0f7e2c7c2068961165e0eec34c8157287a367caf44b1f80da309ca558f8f281a49cc6a18b1ea4e751c437f867f11ea13748238699296d2c7e61386ff11f61064a748723257d287661384fb09ee13e430a801b0032146c3ed8a1d163e3be4393958c963f49cc58f8c70a4e71004afd4a1d88ea103450e9273047a540a58fc7d50dfe2c7c34d869529d12c7e3ea86ff0c8e23ec20c8b1f068a53a4391954ca9d3527ca5594e8abff1c94393893910ce0052afed4ef182a523c03c55fb8da23fdc81355f9921e57e295fccb30cf12c7e58f92beabf303d4a1a861508461f543ed84fb0a12238470095f186da5132af7c75f18c557a66318c5b108e5452aebc34309bd39665f98e59175556be26f8345002955e6ad78928a99714bc34194caa99b2034a4ec75f106e3e9a9eacbdd045e2f129a0d28f08a10d062328340a59730847668c2286830afc1a052538bea390a2cdc2bf2af20bfa21ec5cb0bb222d2139c615223a494cabe801481eb575ca668e1f2bd2243caeb843d02a64b2c6678e970da244740c580f50e4a24e486f8aad06f2337c00982c91f7e1144470821527a903d62cd890f2946387caeb95e90a1210f448792cb199e3a5c556837919be1b440c5911d0846054c3ed851d0a3e01bc2d08243293a114424380f5011e176413988b50436134c9a0549d884657c22cdd5d72942243c2cd515b98aa319461f8c5f07ae4ac44c5459b9c3e166caeb915b199e1b44222818b223a57a421e95ef19be5274392801311c2085410d8fbf27ab147c28e87df00de121c8578343082e4f52a4ece1f2bae166c8ad8ccf0da2111421e95ef19be1bfc28487bf293a524ea7794531f1e31c41eb9493291e24a2afbcbfb187e3a845d9549da2b6054c70f843d2bae57a42cd95ef199e1b4422384450316447474b84230a121f6c3ea851d0a3e01bc243824301ea023c2ec949d09a609cc10d934187be5132139ce0104e503d685780f51f4a1cd22cdd15b2bae387c0a989172bee542c2cd8379268157deaf7837908a257d610f88e0abdf333caf755f1843e3804a26515babae57c48ad86c8abe3243c965c1531c3e4b2caf855f3900e113c47055f1a2ba57be74b8aaca5973a2c36286409f2b23743628f949f530de47d4444386f6110c04392caabdb111c403464186f21902af5c777155957a670f8c6d0a3e472448b55e787ae24a2af2c8672911166e36486cd0b36062c038482f905e25aaaf1c19108b157861bd88e09f873b3441b8fc2abbf17542ec87bcabbb1dcc3ce548586f21dcca4282690025) (ReplayFast.packedGroup 6 0x1c84b42c1e303be51ac3695683882a1382b40c4b5209e021a3ffc8db03261ffc6884c938eee200c400821d1925555e0359556acff1c8449b567d895a1c9c49e4b1b8c2a2c6ab3dd08f1b9505260698148acf31ba43048913121e11bc8d485a90b3e556c56c562bac561f72b39c75d2ce559de64886ef2ceb32bc48956739a1205243c4567191ae3c92b37c2c71a2159b6376934d122159ae658834709b5436e48290b521b559a67898abcaccf064c04450b5920a42d2b32c2f905ea0a8aa2cc40908f21bb4658823b068e5904a2c83a706de09d419384da9ff3062c7fc92f4acc7102423c86e919621bbca9bc23b2a6d53561b6846f1cc253540778c90a6134c2498345b186d60f7c24485b11255598643b8b6f1559597e166822081bf06d40db83a8815b02b406f50c1916a4304402565d9232138c0fb8792acb72074b195659847a08541089630acaf0de422b4d0383ce340ab2ac35912021d7411783eb2232222454556538646114ab28c35b13753a763648e9d0d9d593e15f8450ac9b1ba471792d3121e1e4c6ed81b127fa2b62b25ca9514f959262fa8bf2ac8f209c23d8918a0af3fbc42e9056ac8b4d3c24f84de911337941da88891449590e00b80f6ac83102411d82a2ac7f3bf4af0563d8dd218246714e73a3ce19f264dc35b0452326c7398a24ac7718243224fb392023ecab15d62b18d937a6244848f184a37a45ff563998120d6c5ef4de99b1a0ff46f44b6f86ea2dba21cc2af087158de04d8095170214bc2aa5621a69e5882b17c2610fdd326e28b8de51aca326a735c6290c4e036c735481f903e58ba70bc2231c2d4e8e00d877527450b1628b8c18846b08d416282feac6b011c2ab56338ae63a2aa87c1bd00e14bbe1bd950f25de0042b18d2f50ae6201a904c7750af650d490487a2a5eb0db497a8070ac5f11ac1a482c704760bfab16d1a9122558ae70a8c24ac53183c0c9837b2a1e34cc22c872305960042827c77706f2413ab13c37b2a1d589642885330f31421e0089086a84758847f69422ac4746a448b562188a611440c5962096371dd458d424f849e214c97345958b2a1e22b10c2c700e1587e01c80370f3d5876658937084e71efc2848f2904e5399e1768e66a3bb16ec8ee561b81fa0f8ab0cd3ad07c1585e6068847181d58560768ad8ac27317c88a8892ac2330446468bfcac1f2a6c567560d822e00f2b05c0ef075d58263b38798aaaf18240799556ac0f033481f471d8e3a24cab02c46505e21142b01ca970fd54ee61b993b8ac034cec71855ff8afe3a5aa84d509199957f63928cdcabf314bc62255f3802a57c622585750da5575625884af002534461bd8d10ab171854abbc57b0a0e20042eb953caaaf4cec32555278c2a1b34364818b0ade01c2a87c193199a470422986d3267606fc2ce86fca6f7102c9bd54f18c2a185c04254d391be1162904c85d241151ae67a867c9ae300548cd8d70a86b15e442d8800a5ff1a0c87352bf895e00428fbc6450c9603c434f4e99a3824cea641c97313ce0cea35ac8471cd9113e2ba801482a701bc8fb409d87d60d64128809c81eb1ad40a9893b04e650d43ec80f50b4e148c375860922ba1ad4369844f0c86147400c819503aa022c04692c90036460c9b386e926761f5436a815329464afc6418c9f10660bbc17584df1d32575471f4e99a946512c74c52bf8faa528c3ec887d29e2463cae0946a889f09cca1a80f50b4e148c30492c911c2457435a86d30a3a006c374933b0c86460c3ec87d502a614243df95f31c024afc97f9549088a113ca3f918f0f4653bc17f883310e60cbca518c630ebe555a3d1c615002a0644369427384e61e8aa57d1a92a4d4d068178c28a2a32f1c61e8c3f17ea0944a304f9d91be1af48e04ef9810e21ea70fcc5911e22ffa659cbc504a22fca139c6b504e6054c49d44f984760eaa139cef90d6a03d42d3918326ce3e7437486eb0c1209cc70f801909f213ec3698195011a54f4a2242739df21ad407a85a723064d9c7ce8cb30dd24cec32181530a121efc97f94ef04e63e3ca298c7122a22b2ca25940c84e74cec13982c7193d3e7677c86b501ea169c28e80190fb64b248ae86e92676190c375860902a614243698f9d26820654046808b29a622048c88c26a683108c700944d25ff14841b682ed26813e768ae86090d6a1b4c07a85a725921474374933b02a6320c64f957d10b62294177801503aa137c61344438eba262a139c6e9267609cc46e87772a1e4702139d553058e1afc2bc82732382110c22a4f418da609cc8e0837b1fb935f64778d7c8d6b03d42d386b50a4532cea518e112a651ad635a943501ea169c0a9863d0c861ba47ce8f410e46309c28e801919663eba7cec7d50a3a52bca514f4181ea1ba431e94350b4e054c7a088fb1f3a309c939c4170fbd3e76aff851c9e8303d4374933b0d6a1adc2d38153184e528c80b834b259210f4a6987352322076c44084df05de201a35ac6b50f4750b407a46b581ea1ba431e94350f461c8c39095f10d6e1ad437f85a70a121efc8c1851d2592562c33c801911c255f47a087d91f3940669a784549f3b23ec65983cf0252104ca77927318e13d06afc87de8f4703d42d395fd0f4535f67a0852f25fd1e8e07a85a70a4640640a980f50b4e1e8ca57851c8f4757c480c80f52676190c375863d286a)) (q (ReplayFast.packedGroup 6 0x59849ee8777155a4ebc67a8e570bae4c4a9eec8e128ea4f74a898d70a35716ac4184d1398662f3c5fe8bb517ce151611780d91a2513e63ba95ea852b0a54b15859128d21044acf854509f25a6c49d44f98b220a548d594692b3e58ac208854509f21b9c99d823b2daa23ec23a863f075d151630494a089f358ac304873108225a1caab84f90a8a2ab2acfd62b28d20a542c8959f2db65112acfd62b082218242c8959f29434574a5080f50d92146c4188643264d567eb1596db08221824aab85452b3e13e6b0a837101da13e499d454596365aec2a256d5927624dca17912eac230f5c41a8c64a3570dacb1583fb052a18242c896112d0e2384b6a88291dfa03d4aab96dd0ef2086c10a8d1f235653dc25d80f102555b761b588e12d7614149e98f8919e55b5649d893722fe21bcae15611ac22511434a8dbeac230dac1fd86090e6235f480894a1155a5854076933b047653daa3dcc5f179e2ff4a3d9610a39f473c3cc50559e223524615870b20a95b4e01e8d1e852b1644a388f672d0e31c461b9469052a47f6a51949c852b09dc3ae859118d25a1c638883d28f22d7458c8c15291e0dfc3df82951802528c1b091fcad0f183c2c8955f9276557c49b968722d60cac6b854698b221f7a2a0d581165d0a56b15860f0e620dac4708775155a4ebc0928cf50a82347c369808d052a51a4a9055c38976437c8cd8d1eaa2b33cc07e96d4a58f145c9634f67a8e216443df8f09986e024e62286810bea23bc3ae8c6917322d7458c85170a5e17ac8b28f6713f21c243868a31145e37946878d0d0f12110c1728092914324ec49b886f2d5520be11185b1819653da2c8cc5b0b6236d463885b12c5636d43ed87bf11d251e460a8b1916ba2e645e9875d11421824b6d944b188a14bc3438c271e1253bc5f5949506b627742ff86010b222ee434d90cd2da630022c8c52f11d201141f891ef14fa27344f68a2f1e560a2c7ed8e550aaa16444174f098c122f4c60a8d7d215e300459995c3177122863ae88e9186e58aca388c1528f21f6c3df8c2711422fac784835b0bea575c622869920413c265f5949506b65452450d62b28e216c4a3c87db1e12228450e416f81e2104c34d816eadb71a5481056d387d64c0cb44cdeb15153b067608ee0aaa327044df5515937629f468654358a2e3d8a70bc5171aee0d5c4dd8a7d1496343470b862c9aef145c1d483a70196088c6bb4d63841e00fa453c8e90a5e358a450c40d0fb6350c1b58d7d0d3a236c30b86151142150ca8a857910b650d445385daaa2b0dac9d69550a043183cb6986769afb0fec6be4f098c1e10343988d7d1e1233d436986c90366054c7f7823d27464c7c02080b927e53c263078731236e19f4a828b1b1f121b34ac0857302a61bf40df8e209afb1cc41b595c111c2491c3ba95808b63316c2d896892c563e3ca5587db0f7e30546388c6316322d745cc948f17a65364784944b188a54542978687131643348108d7d1cda33545dc89ed145e03f44608acf008a24cc2a98eef091243a428a8cf322822faa784cc710d2a34149b388fb01fa14941f488791526280c8688c010802309a2d8cc5b184e5a24b158f8f29561f6c3df8c1518e2318c61b94d90d1a16c4a2587419a4a31122d8cc370d1a145c5e98c7128e216c46008f6320de2ee22d8cbd3186e523c6389471080241bc5dc85b10e822fac1ad95d68e831a3428b836b0106088c6868a7d150a356c687842b1d0a29b412287411e1246aa2d8c40100f2020c1118d0d14fa356c68785b11d093d8e022848f07de3d8a2d8c2450b615b663858abea45f48bc51856d7803204a2b6ad1d30cbe091452c83df06ae2892aa7d54f180d5b4e33a8cf51f115b469798becad1b30c44238c38ad1324ecafe893710ce227c07a96890c125a6c37386eb1d5e12b46135689926e24ecafe968d0f7e5aacb448833188a316ca388f8f29565b4460a836118015b46a1396cf0bea3062b67c9b119aa262ab66d305184902d61b0875d0bea26c446c91b119aa146428887990f363edc299825519b602d4642555faabe24dab3ed6af2cf95b2e1f58be89f131b247c486d2aaeb041c1f783c4aabf3fc4897893a99c30974aba936119c11aee65886bb1046557aab8d5710d99052606d8148ad932a5455256c7895612b484256c598322f6c7928ba8ad87174c2bf56c1987e2d7c5d94ef98c2e1854a5c8ef8ad7f31047ac8c3d106a3102b5cd6b9185d5af66d18916a85f0234a1756bb811a00642ba81950da55ae641a8f58ad6f243c64887f30d9e06c4489459597e62f5c4d68ba48b27164c2ca56b58eba2f8ab59c23b07ed5ac62eb85d30a0e0222b57c08d011621ea7f8c5d71fe140a63b29028ad5b102411b83aeaa4b1024a92541d8ae65072b55c4ab095a4492b54c06d0b563a72b53d64d18d95a9643384ab12795a8e25b80852c4f185cb1356a18b3a1b4ab4fcc07196641645f9569d985e32cc72c569b9c622b640ef9468a4f749e4658882724f55a66191933d0d6e4b4ab4bc6010e1a334ab4acfef286959464849650ac6f58dc5c44e998d723a62b49cc0d181251547215691985e110c6154eaf8b9a0054757540595ea2ce45ec8b75181e5014603568f926e227c487568d8c1e1c84b3f95fd1276219cb438d70ad1357f4b44568b897224e2b44c9371276219c25d9124ad0f) (q (ReplayFast.packedGroup 6 0x2394a028c0d185e315428b890922b150163cd8a8b280a289448483b7186154465f18bdd25322f7a2f3c5e70fbd540649b890f0fe61b3aa40c80d17c948660638eae8bcf4da4060962b008624dc49d832b00b236d470a889f19ba0134b4789110dda1bbc22d85e7097a48640ec81df1d5e03e4a24cf0711ea546a783cf0711f53abe00c86172d861b4a2f3cf8f0bce12ec9e9946d1d5e466c98a8011156a237c923835b14be0fa4787536980860304b15893b126e4924984912f0ba64bcc37682e523524da40b183f72da94da6060962b008649249848937127644bc2e992f305ca4da445096d507f6020a979c93b121e368c74e42e58dda32c48d482fb12210ace092924680870acc02180c12c560b9497987db1f12408436a8cb10cfe23d434c804b28925404611544999621bb47088d8d068e0becb3582a327bb138c96281d915053e3670893051f194bceb1582e50566010c06087df2042385434c9293123e306278ecbed17aa42b45dd491f97862f6c8568ba885cb0acc0219293018258ac3df82e50fb613aca40929309d6527ca2494a1185113ae6088c6b18ae30cc482875d11c64f72172c0c10fbe0b9497942b3ac563c74202891f00860304159860f09d6408433f8ce30daa32c4a609501910654cc6148c1f1832012c41e875d0a2e3e9c40589112cca09147718a8b1aca18a45ed80d91751530665886ef0dda10146c683472cd6138c25381f8856758ac78e8405123e010c06082b3290330bc62e8c1f28df25044418e11260a202c7c78d7b87ae3e9a159d4e92b7650f406087bf0eba5124a508c1717da311c48a8c3906b614bc28b85eb1eca27e4a079157145e1b54a5980fd1a1e3aa474482b31af551263ae94e9287a220c7089305101652cca3296112892305c623891506b65b3aa24d44928d32504a2cc75d1f4d512661592b12d213c7678e891ea7e3303462e9203928201e2001c003169d453e61c89412a51247e021962b24061f6c6198be718ae1d744718c1118d624141ad85172c560ec406087bf0d464f74327860f229e036467186d50a8e2944665891f0f114f763468c6b1882511ca219386a40703049018c5725e7385460f520385ca58ac02180c10fbe38548adcc19180a34a45e18bdb215a3b7a8acd1870c4d34a61ad8bda852b53a43ae8079052a301c5e094f3174e145c85688d71d65247e4058e1118450b9606087df1c2a50f402187bf05ca456c8ac8ce3121e17cc405891f180a52cc60c94e9287a145c69487472a0134a63ae8517183634a48d8835b25e5456670a9158a2b74b4c8acc6d5123d0b96a74875d2b7650f4a6082e500f21b54604945525a614bc38596171cd9247eadd875d29d20b9460c891f145b2fb45ea89152129247e3ae851718363b4455f852f1496247c51642e5a9d2530403c8c092db2301a021c0c12c561efc8ac915b27e21044a3795bb05ca30346178c5d17f230f448288e32892250424785170bd617d46ff8acd15a2293c5198d491ec218b42ab9593021e1d5c065804324050b9613b924906fe058c172515ba2b2030492487bf1822315c61993f111c61d74a379468a2b358ac06093dd22b6307a172d53305c9058e2088e1112be598ca2c8cb11a82058c99342e5a93e30a441e82e529023022172c83d0eba56ec4828e41159a2a04788961f2d221e6c471894d11c628cc54085171a1a45643c482e504020d844e189bca8df58ac20880c11f12408437686ef19621a648d49536a8d349245fe836118d62414a4f945d18825b3c98483d6a2b758ac9f880c124921efc9ee946f28d25444b088f8f287a54cc8ad880d2942544e7d38c38aa234c2406054af9812301c3859164a94320f460d9481a562110aa34d3f128de58ac2089468a8df0dac060860f1f224c246718efd0dda1bbc658823b295d51a63ae962b0182492461988e3182231ac48288e906d61efca2e8c410d06510c6bb9515235212043768ce91d3b51bc74e48a1a4923844206907508f2257c658936905f64c9c45083a6a7e3030492487dea7bb0dac1fd928d9c22257c2d5928d05f632c295bc251262149269ff8cb126b903060608c5a914302ec07b4591a84e454466b9160885f0fac1f88ba4852b2f649248bec818358ac06096db01820a54a7785912c561efc95b8c1517d60d6c9ee8c01184e31145cc8b5d16322284857893b126e51fc8979511177212242d783ed085d4f7695b8df5184d10be3ae8a8b1526379450187890a1a10ba994c3ed26514ade2c88f6798d231c46228f098a5e4ac455e40c18b2203047b38e578c1e557a649c8ef256d030664994690b2251040608f0899271644a208c931cad3c2614a94ef0b2258ac3df8f891e114ebe28b91b09f13183c36686c919ea541272bcea9052a53bc2c887bf29023c24754860f0d92238467a87770cfa4ebc01e4c9399261644a204c93a8d24f74060448598d220f463841958da62b6c062819504270234ab940c1ac560a54a7785910f7e054c784902111ea030461391ab27461ddc55690210d32084c2bc8cf50b3a4fc40388b17224a06fc1a184e28427408434c860f1f121b4c33e81b31efa395c24292c509b903068108699009646ac9d1860f11c2084c556931f018251aa109c21d0426324c10c88070ba60a8c18f887ea7bb58aca34829529de16443df840502a63c248d5860f2746) (ReplayFast.packedGroup 6 0x13ca4c5c8ef131507363e681cca60723c49814ec980363b22918c5fb24612d8e4738b62a0af01ac82b4fb391d23eca929c68324a552864389680a92f0d1cb2054098f2a58428c8c82723214dd6a738ea8a6bf0dbc9af533985fa4dd2954c5f727b53ad63b98eb4a52f0ff4a04527f8d0e4ce281ec6092079434647690d0a4c30dac95451dd8dd258ea810c58923b93ffe46d95869ecb0fd4a5e4e198baa525a0bcc08f02f11116321929683ab1114acb41ad83aa06b26a7c91b1c3119c6338926099370bf493f4ab3aca2212e9828c608bbb2b2c52c870d1fc6372c637810d1bea2ffa2e3c8e701b61b8c42a45b3907e3212275c8e718ce31645ca8b5918f22034b39431390960954a3041959ffe353c9848fff1a9e4c146028fff1a9e4c1460f85b30b8e3ffc6a793050bba54cc18984eb184653a44748079183210143ae883d204219fc7d3880b032a326c244887716de2aca64dc3bd17b5065630787751d5215ec9d18f910dde06521dec83d0eba3e9c40a88170a2e1f04474890512560ef45668acb150228cc68691952176326a2d9c5c71ffe353c98285dd2a660c4c81084eb184653a433f949f1f1201e436a8cb104ee0b5c60f9293120a20f43ae87c11c822b345678a81149e3c444de8f6b129a3b8cb0f91771832145c68687890402205473589c289d717747ff85b31a9d0c4e2e38fff1a9e4c142ee83131eca50f42758c1f0f865282275c4eb17cd3d967ff93091a9d0c4e2ee943d0b8e311c61c8c5d163a2d845ce943f18d6238c3ae87c11ef61b8c370852f22ca145c7b287090e1a28c45178de51a1e34343c48e890626110aac9cc2f18ae54e462a551391ce42d2a54c1af0d99434ea14945d18822ed4a2390d2a94f564c5fc547b8b3e20b29f8cf8f18ba31946359611101a544a275cc1106b613aa7bdcc391ef631aa9eed5391841353e2ee85c70086353c6969529214a23e42028d7baa66574ca438c289a9f35ec7ff804319c623dc47c890f12260bf430785c7105a585c6a78a7e9af73ffc2e385dd008635ec6b5949f29664a4ca7493f120de4f74a5394a9128213aa9f8d49f2a6654dcae94f7b988e317448a8e329af73ffc37685c70bba010c7bd8d81114246a4488880b1f1e54cc60c8e0b27e235ec6144b8f8a2e2e3a9f8cc6b18ae0f5ca3d4f7b8daa1774a4f85c71ffe010c94994e91ef64f7447b867f229e0a5678e950127e2250414a550197ce2ed48568bcea29f453c61953dd9962384417b82fb0dda363420b966b27ba0a927bdd4e91f1e1774a5985c72a66308c7bd8c2907ae54046038c0f2a7320347d355018b8e0f5c30785dd184654cca598e41159a2b2c7888a97183e2af429295050da615647ac8c209ef754cc949949f2852301460c9341183617d451289bb1596292ca3b862b177603645f645c79ffe010c2e3968525a5171e7ff80430b8e183cb428ce28b8f010ca9c8fff00865404b428e15121e338c4898793104a18540d888f90d9e3dec20d96c3011e171c9d256858dda1bbc6588793122258ae17a888aaa033ffc70a92490086540430788f919c6107437686ef19620d243c9888b911622e2a80c0431caf1a7447b45ddaa02010c85288f70bba395c34e55019ffe010c47b85dd1cae19fc49b893b065658ac98284bd03be540436a8c232ccb3064b30cead183d58ae02188f70bba395c47c96d52c2f106434e45dd9ffe24dc49d832b2bfa38542ee84bb171517767ff8e15249236d402c804311ee23e434e94e9083630642ee8b75181a2ce45ec8bef1782145c04845dda526306460f8c1b184224242ee56159e1e2f32af5c9a103053f067e08c2aabaf395ca02c937127657f44339404ab3f437c1554e818c023a0282ac83d0f8e4152ab9d2271741164661e8c41178e1f242c8488186562202aafc80b1125555e07283a8aa7323dc852869caa6f106c47c45dd8d0617d447785dcaa530fec47c551b987a1a0c61e8be31796546c5d845dd8eba1772a8dc5f509e70fc4279520184464802a8ac3ed1751024e63487c10125503e62d8c690f821a6404945dd936233542ee54058c1e5a146b8525985f201c26b1c36b0c2e185492c8d6312c117762fa875d1362332c28b87c30886503c3c488330bb92876a3c8a1c835f02e40d780f699a30d5c46b8cd107514da65d480d90a8d15165ea8bbb18061d743e285449fff3ffc61352f38eba422290ccc032db22fd27ffc0431a5a3ffc206841708323382793cef91e4e1bf277cc5ab1df13ffe02188f89e4f06fc0dc84e29df3168c45c42958f860a52670cbeb2526575a2f3cfc902d10306a259554808703042169369018258ac021893712760cac41987bf0bce1f6c72b92f319c25b5425e81df2a021b5477c8c1f11ca509c79395bb18323ab67568c1a9e4f3104619851708863c9c51b4ef9ab762f8c5f38bdd17be3ab62fa8e338a5e17ac4fc4ce1ac561f6c060893719c2243c4898a7f05fa5adc4164ce1ac561014060893b09761f6c49b832b0dda32c4756912f2432174c71986d311b6237c6708ef89d5b32c4377832b10de539c6488ca91ffe1fbc0088ead05f254e2979d62b0bce1f6c0218e572b764da4060893b126e20cc3df8df51c22105c98284ad2526509c40588fb1f1e44bc34e85d325e65aa436a8cb1121a486416b834705f638cc27186d302ce17cc15182452a22)))) (q (q (ReplayFast.packedGroup 6 0x1d740b38c77182630d462185f511ce3164a2f85c32cf604246378c6d1c2a319c4a0963a82130d6ca2f8c430dfe3e646368e15109631e463383010bea239c62c8b59172a2c544df89bb13ba360c4e08a7d0a6659046e59625190a04340848bff09d645fc63053cf88064f3ab3dc1671849580e3e3898a82cf059c3ae96031c3a307ab01c75d18b554de20c88f8a95f234c4668c711d6231a282acf011b8138769828f8e8c6322dc31888b082cf170c0b38c2f187a303447385f5183e387462e943d216a2b2c62d93051c2a31541cd8c569c3b307c3928727172e12ac49c90df063e3874a1384011a860f9426d84e1036e05640fc4e1d8e4a1c9c5cb8c1f095624e44388c552d0e315c61e8c2f0bea38746064f299016580a70ec8e72ca2255e53e8ed282cf170c79496bb02ce255c6238c2b195b3104a378c4492af059cb5d8957182252bc60b495792ae17d44738167287a1bfc1ad8cad260a52cc5128a5924a532b647386ff2b7654da4abc167287a5aec37f8c07186630e44828941107a415449441678e4a1c9c0b3942711de10042548d43273a24e486f831f07be0f94270837702b2403a0b3c7270e4a5aec37f895702ce30248b28c1082cf5aec392872712ae239c37f837f06b632b420c967b18824e74255893921be0c7c43884e109b630fc0fb8909188a384447c8d8d08f623ec70e880b1936167c0b38f8b0fbe145c15191b1048217cc76d567b8832239cb48967b11f15a462fa84190d025aac47c89390f7e20cc87351678956459a656c7270e4a1bfc1bf8cad260a41d482396cf10f624e4254969127395b3e7089305095624e418f84e109be105c6c6847b1936090c2cf8fff2d871b440638c96ad23497c6e3926a995b50a4622835b11ce17d489296ab177224e486f88712956318c5128efb14b230046e584011959255e6038c332caa0d6c25589391066437c18f8c371c2241d4472880b0f825b0c0fc841911f223ec0b396910fbe0a8c545822312ad5b0e27084df07d2105c22d8ac517895aee70a8c1506fe3854a8386ff2d765a6cadd8c452a6f0d6ca9b56bb9c2a30daa9bd53718e15ade5dd8eeb18055a6e39287272d0e5a3ab4cc401095256c2b47ce1522495a1e25593d6acab004400a96549e533ca4b3fc8ef183500ae3e1802a9e53170c7948c190dfe59fc60d5681906a54e2b3fd165184559ee3df802aace729646e5402b8a2e494c55f802b14b159ae8b28c689b8f3a846e38cc2a0ab4154566565580262ad2ad2c83518613ca62e186ff1e52302460a8c0711ce1a04b498a590a2e1f0c55f802b9bca00aa794c5c30dfe0d6c60c88e71e52306cadd8c292a6f14bc48293869e53170c60d86ff06b6306447387250e4e56ec79485f51716219c9eb852f2d3227744848c209e53311489285f510ce14bc28b87c324a624e44ee8a59063a0c8ca558de51e524302a67c7db2a6d530e00c801b06f9322e2ff853113b92ace1f9838a80ff239c03f45dd953626c22e1c19518b21d740ca8c77188630d42fa88e718263164a2f8b95162a530c2ee94cf110625046368c6f1bea2accad296cd17fe29f45258a59151631e463096410b86322c65084eb0a62336c213873b0cb9590647380db0dc618aa2eecc430bea239c62c945f172a2c546368ab314fa292ca6788832b4a2a2c63c96250bb958ee637943b107a436ab12c8e7210658446518b8701b618aaad2c35b144a212e484884a8bbb17d45ac8b9514b22b2c2ee85c32b4a3212b08c81704623422ad2d175108231bc3cd8df504aa2ffaa67cc6d1c2a319aa61c195184902d647180b4a97f52ccad254778c12533aa31c8e7297d4d0e48d9476a21b1a048864e338bea38ca7fed3431ff9066e00b819aa56723ac959413991de04e26b1c60f1ac50ace00b82b2a7870deca3151538dd2454a94dc72325354e1625c93c2a64b079c9c24f7592023dd2486c90d1f9911de23b9324a4bb250492e44438f86110a127c8e9049d52f629d94c2a8131f24a5e523186be48c299cc88328114bee64d9338a4c30ddc97d446d88da498297ec8692cfe1dbc56a8df9126e1cac54187bd16fe0c8c40494750b3e4bf2a0fc8ef07860434085941e80cf1f1403340b591e602d2aecc6812cf5156e1f6855aa34723cc8d1536f91e64dbaad2ce3f2b4947be47791ee9b9b45dc6e65101920e4402735c8e71cd526464768990aba72394b39488991ca2222ae1d5332ba5533ea678644a577103495d559791de5b3aa5fc8f12ca93fe67fc8070a5df064c9775477a87a51da886c5f5221946b63b291ac9d6323ac7584cd191863342719c68d1c6521564738854914f1a1c453540d923650328a8d42722a14d0e30794be83374d0c0cd558786de337a2e0c7c50b814ace38d92b29d3723ac74d41398a6604e24e8c8e913a132f64828cbc8b8f1a042e342b386ee0aca641cc9b2cd5270e04c8c82804b00944e1546391ba576258fc49f163d454e8a991dca78721d49e153e38ee6518a9a4c2cd26914e1604593e29eeb23a47ba490d921a4e1294ec8e3253902064a08080a66301bc998532580d64c9292ec68124b94a262009288a37f0db48df504986fe4122649c8e3192554b619595c2a9cf23acb125493893e524a221c8ef08853c8e4788f22849f1f14127508391c6420aa61c7712a5952f647894c29687079c5a144f38d22) (ReplayFast.packedGroup 6 0x1a042fa8afb0daa50f4a74870b0056105c20c890d0912351c4a08121026a2b346a494a69a8f2f9c5fe8dc7176904d620c84170e161a042fa943d0242351c5668a4f1a923c4409a92892daa434a015c68115f61b54234943d1f1e136c271848903d6351c4a08c570e1600aa6a3c70b1a8e0482730c115016a4c149788115260a36a661b8c5b289659aa2adc3590bea48d452c83b50ab51d06b43874094a7585c47b481f88020e623ffd24f2249045608a8c1a86cb293c4de862706ca0d8c5294115a48204540b3d249184d045605a9241022a059c61345df906a318a172c3651295059e1b6846f1222244c6d18cb105ca0bc468895b882431c2c1eb8930822b02d492085df2492048408a91e528fa36d2090c36d0eee0b3479b941b10b6004c0c884572cb64a3a08ad2410bbe492405a836d1e7239840b390170bbe02d4920836d24923ce446d81211afa3984a38811502ce1bfca8486d51b5104560b386ff0326236ca1e836d022a079c88f94291f2a032c74b86d5186e17d46978eb90a5e292c4cd94a682cf064c46d87ff2a1e1b4a090cf3911b649042ef9249016a0db440f8e610326048480b82cb0da615cc97a4121816a49041b685df24923ce40908e6102ce1314a8496270daa1bfc6d4cc37157e316a0b3c0b524820db42ef92491e7239840c984110fb623f446d81150d3904863ba88db249202d41b68da9024212bc0b3412182424a8c208877506da0044a8485791ff251449f98c9b2b02201421f8cf29ff30484008819311b615e436985cb25461f6c208877506da3fe468883a90ff2560445982911a3d3fe60908011032615e436985cb2a124a8c3ed836d074a326c06493fb116610fc14892e0824312c40908cf29e73490405a836d1e72185c4704d2f8bea34ba08ac0e5022a032279cc0b52482177c1b692491cc13cde42e82cb283539864538da99e6e021cae545df816a49042ef930925e1177e05a92410bbe236c3ba8777184e0db42378da92cde3fb401f8087010a00f479c4da9996239844108ff88bbf02d492085df184e0b3400b836d08de4a7c9af845703163244adc95432cb1177e05a924106da5b4c6d485df24a20e9c1d68413035e115c7a882c705961314a6a808d010a2d0c43f80e9283a01c2928d28f08d615cca6a8aad0c2e064c67786d324a254f22efc0b506da177c11e8e6705f60be4aa184508bbf02d41b68411047653545568617032633bcb18937124a21cd4a9e85df2a1f15cc9474cef906246ac67753718326185c1b693712c4e1b4c21f85732a1e0ea2a6ac57b0c2a3d4c41891ab0b523aa488e903b0e693d4e30a857b1ea655dcabe953f236d36a61b696d308de535491b83a7082606bc47088a71b52185ca528085098953561b696d329aa08f417d95431fd95356237836d082208ec1d48cb129aa39840d788211ff236a430a94a516861312b69d137114e00fcb6956d98a5e4c0ab6ad59128122e82b67c6bf08a948ce3e39232a8fb57f4a3e56bba3820b42b51c37307bd582647785312c114076297901cad371c9cb3dc4b7127522461838891190a071c3ab56738dc635460f78752929b35446b9894cac4b37946b29624a82b0dcc7625241a82a02d4a5d96771016490460c8c1f1836308c6108835192559b65548e8ca97759b44875415a48253a462d8093186d4bc697891e5224a12dca5d51e5a82a0dec0c991e4a9770644320808b0e4e5a8ca50c57b0f45505643882cb29421dd49ebc57b10114bc6392924f0af221bc67e94b929761b4c0a991ab089a2012946c1532355490605a909da4f6309a79bc57910b6229c67e808896e70f841f3840504e128764968929091220cc82748a78eea3cda0a4c14907111d06afe947d1f7e24ec25b91248603022c0c886cd0da6167480281530dfa115c0de92ef060215fc00d82d0860315ec1668084821324141b0909c816b1d041808c7702122fa4a2f8c43182602d45ff836b07ea4a3463640b598b21d74a0a8c350bea2d645ca8b1506c231b470a895f260a38446338c791962318440582d7121220d405a8a250e1a0434b3948a1855a0aa418d82748e833094180c10927ae0c0470e8c5b27ae04243ae830186022f8c0b18c5a860349040b18c1502c60c043a094a3287a065437f88a118e231a4242890512522b346a48b7301fa33cc68f8489048a27f2450c16306021d04a518c45186e31c459988a68e830c040b181950dfe4bc4b3d8735143a34b46a192a10f7e19fc34e8477114231c4a6c8740943b058c1808a1cacf70c040b1819503ce07946798a1da8e2287463854ab949e18aa978c163186d22866be88db2d290c060b181950dfe1c9439392f1060230520b1c16311410c0618083bb186e3114a1394710bea19fca554301881a12a497083012b6152aeb559125180224e4a078871177252ac42552f1ad360652920c1950dfe2f645ef8bdd0bea1a04b3d8be724822fb448289411d6149060ca8bdf2cf62f7434085f50dfe1c9439392f1215224e44389240ad230d5c95e9292acf738545f553d782124f5cb488be32cf6316ab48c75d27ad59ee9848f8ea7af4f5c60f563b978650245f853d79832065437f8c27183600ae471802aa72b0ddc09548b193824c5a453c5f5120a229a425c3612aa23baa2e1c80b116113ae25c93d686030ca449c4167a72a35f2084c16718b2)) (q (ReplayFast.packedGroup 6 0x756307803d19062c5c094946b0cfa1b4c29b81d52b5d20762a285c1288100f6020803d0cf917062a285c30df2059c015860f28e2228440e921f14d61702531d4c90d3221e22e0ce6120de2ad452f8a631562299443c825107de145c022900b04461702535c7230e3e58a424f801090f32ad452f8ab114ca4944535481d8056183c43c8e61103921e63078d70903b00ac43c8573103a40bc9048040914315140b3802b0c1e30dc450871f0e463c3a450c5450056183c7308da890f300ac3078d8b1f11151637c802b02ce41bc2e18b6f0942183c982963f0252127c0b18e1523721514292867d0e3e57a4009965524d64ec484390a9172e518c537454582ce38542e191b916de12249828545185e30cc61c8c31128221e22a2c1671c2a170c8dc8e111016058c37c9305005641bc70e949f1142151462b946f18b91516a748d13128215145f648a1a7e20f5c94e929a8b87059c01585c31142118c9af8f2728823df46d448a18056059c2e188a11e4e3df4a20505797d630041ac8beb18022ee47fec3ed1e493df601581671e4e1c8c38f85c3151a183c787ce611e1d3c9e20b87db11f13c3e892849f059658a455687750af6327c404880b1066316ca51945918d122860158167082e170c37c8f89114251041a687db1e4d320e046808b032202143d182d10b3a4062450c02b02ce170c37c84171f12054c3078e611906012c6d487db114136a6015860f236e1be40b38f89251a36a45568d71ac52064c250849f1a6635c26d4d2bb2b15362e37e818b0da651ac2bd803c990700ac3078e6102ce170c37c869926e219dc8db8119007a3e2495d928d2b15170e20b8e1108d22bec8378cb119060d1c2e146f982ce127437c8373080200ac88d96a30c1e380410d827106360c8422c8f7d09c12dbe4868afa8df300ac0b384011b32049c24e88772d460dcc88d860f1b163dec5b787ef2b3615d429b86d30d92062ca6086fd0b46169c2d585db16361be41a687db1171141608f84071b52446a130cc5b0eba3ff20b3c26102ce00ac94481950e3e09848ad9293184e415c7c785050dde5a143c987bf0fb6244448f845b0d3223ec1f48c1917b658549cb8f0f17a94e5e60f8bf128c62f0a282c60f1226243c53f879303621b442bf8019003614141be8f90a6e31f6c1ec505780564a240ca87230e3e09849698cb10d6e415c5c5515ba512098401592a122b5247e60c891f1a5334a460252f5aca6115a90fc7750af657a442e921ea5e322e4457831f069d4aee2828501205d4a2684e8260a4a30d64856459b986e2ee42cd8beb17a6469646b84f2a293046433c5131986e145ca26502f8c1e54143694ffd8f863432730c3792261228612088a09b1710147bd91a5080a3dec9284cf58d1a1a4c5d54b9f8c1e19d433b8cf5173d0f6620d8d9084c3309ca9992891cc209849849533185253a46028c19183e308c5ed902f077b1a341de426184c20f626bdc7ef272d0f66a99928884c33984015860f04c235f43ef91491af509ce60b8c3917da0d6c78e4261805639840ca87230e3e1014130866b2c5e0f8c1f288dd06ea0ddc261832306564f5c0434261880a00ac73081950dfe183c8d288fd04c209cc398836b1b16229c092874084e754cca748c291846301460f890511d21efc307883d0eba24a45668a811e2209cc3cc8525163619e4aae83d91ff946e68dc8c570fa62f2a941c6d325061b32944d28927e14a8eaf487789d9f1224767529b9f1e564a944cf8f07ae434c60c52518e3e1c8c33587ef282917c636485db0dda17c2927cc1f1eea30828d2c71f0e46004c94d4f7b86e612bc8d24879aa1a21e2730cc191cc254cc7c78f7b07ae434a920c9170b5a4d32869d3dd18454056a408be69ff32fec4068bfc9ef73e3c62e8c6b2d0231922a8c551122e15bc9a64b9f973e1b4a79cc2f904853cde17d824299df0bf46774dd9823e376278cc5a90a4539866138dc7acee52ea6d4ca8307c51d0601e803f07c50456b679552805702d408a802b0e82351c6224cad89c2253626d881f836e07e23a0c02b022a1d0470a8c448e8300ac6238c2b195a04522e1c4e309422c5a233cf191255024e8c389ac805704540158e1518b604540158e15186e024c08a80b500561a042fa840d06da118c70a947101831d743e18d76812704540158e15016a1d0408a802b1c2a316c08a802b1c2a02d42118093186e51c40604093822a00ac70a8c37016a0dcc08a849d08020f8407e96a3048a024c7c784671a5a0452233c6810bea1efc80a4093822a00ac70a8c5b0056045470a8c370056024c08a8e1528e202d421180c18d0217d4a25875d0182145c3e18a59289a34946f2834d0fb620cc2e18788812702d408a8373093a588440e963308020f84b5192a11a86229c1388087022e1a72015c02b022a058c62d81150056058c61b9471012500ae08a80b51cc200ac251893b2cfa24e439290df10f6207c18f8d47186e128c49d86ff18b6128c49c883329d2108c2338c6908321a0495d87c1129a2e64600855b1771119e25194e911f6136c2708467281e07e26a3c4a308d22bec3768135a7062432015cda9022a02d457d8e1119620bdca018e61005630bc5468c33186230e465987c112821c2c7ba402b822a02d457d8e1119620bdca0186d51cc21a040158f7a82432f548708bba8057) (q (ReplayFast.packedGroup 6 0x4f5c01242bf889e333401286c90d9a064428f94fb2bb60afc57d952709fa119465684512a9220a41a0451f8d9a06442278afb199a4f74012444f804a147c3078ce7089e589c94691b70be23e74800879c9f3b009428f860f089e589c2f891b719ce4a347a0879d8f3a3dfe0a99431278e141c2ce86fd1626559c1684f41ac4e183c0ca90c31b530054009803c889f009428f8ce70c1e1bb49a68da90a7a19f47bf85f1089d36a6376860f1b521dbc7af85f09b5332c4376860f022a38047c88f5f06f24f0c29193c71e824a8c7ff4ce78c1e333436685230be31dc43b9803c8a4723847008379278e541228fc02519ce147c46e87710ee602240c99627199a4704658451f99ce54cc012851f0b4a540c227c0250b4a023c04686ed1962148c7ce88e106f20dec9e196b10a72113c2f845a5a0020454946451f99ce169428f802519ce3f24638953329391696047808d0c2a113c364451f804a339c7e4851f0b4a4e2c2e792411852368ca99904d251116966668ce70112009467c85a508de36a22d2cce7199a00947e493c301124f0467c85a50f56174c367891308e2111c97245a599ce333401280890f7a3f1c9a6856b0bb6169448753f198722fb45ea84f317754f060128ce71f9254cc94787b48a8b23342a24fc9999a21ac754904f0111339ea99802519ce589c90f8fc8a4b3589c0ca90c3002a004c02093c09f93339c7e4928d2a66540cb138025032a425e861801527ad3ffe3dc87b5065221f27e4cfc90a7e13f430a86c89f9317bc67393f11052589c01286c70c2a549c70088e10d9a01ac1b690970322505c7e48015195a0134a248ec8995b1f6413187b88d8f00949e194310a3e238494d887d195a0afc7ff818b0d8e11442d69258a7e3589c012819527bb3aa49eb53c1a782560a9ebc53f2b0621b48924ce7aa66009467393978ede4d7c3768f5f243d4d7e0128ccd243d4a8e6588f9d022a141c35f8ce5221321f48c74ce799ce04546588f9d11c244241ab8e010dda4d346d492a2a57720dc61852b78ebe28b2951ce3f1832306c6148bc317b6308c61085f5120246ea673c02519ce333488485ef19c6237c30a853f0a3e50c494d887d195a0afc7ff86c724824a7c79b529b8f7a560c10b95e2822b1bb49a68cb10dde3244163811499cf339c46f9423104215cc48b95ed0d9d339e470961d19ce208c48b5007880a401a884d533004a44243b7921f1ebe1bb4666521f8ee61dc43ad8b9b14f6007455a88372a71442601287d9243e1bbc6588f9d11c20de41bd91091eb64a6c65884fd0d7e1ed4672887ca53700943ec95330f46098c3db928f90664a2660c90d398421d7c86952358ebe54e27adcc911eb5487e3ec8ccd22b6185436486cd09fa0644904c7b921be1ed28adc7d90a7e33e4884514f8ba6173c3da51318f6e175c3dc51098a7e00fc3dc502f896e12d48924f8d8a5e3c2a7bdc4051ef53e2623789129efb1d943f64f53a5ea34441bc80869ea3306c5f88ba90bea48d2787c08713470dec4d14e1da51e110464d859f0d9d36a61b68f5108a2062c0c98e672b7135c66228c3717d62f4c6b88bb89b17306460f8c93183535c62fa84f29a270bec1204ce1820e2ea2656c2bf29a61b3215fcccd05920afca9380869647105cab54a6b836a138a2e6d1f31e091706692951a8a8b23444808c312c2a2f921dec04b05590a56b248bf483ab3194ad18bec80ff0d6403f419580560644b138641010900ae045808d2941009601580250e4206548fa9405005600943908195184e1c8449b8dc712765a6c259912f19ee174c8174163882e2bac1a687db0d3218c4025959e804b00ac0ea8167004a3854793906f02c6166c69883bb0f7e19fc1de416382ce009470a802b20de07540ca87230e3e100437c9124804b009401581d5032a1c8c0b3860f288238440b1907520de53a48238545293e4a4c2e086d51962326c17b84e3082e453c67a82948b83244c23d947b2d85151683790750e461c7c3078d431a5a19ac3ef8e65298257a42e68f8d0da100960b39305005607540ca87230e3e183c2e09471004a3c9c8378ce1081a1cc469883bb0f7e19fc334854514d623741b880870af62c6c78c957c94d7229c5358b2e8a8b1514b2a4a6b90ba0d1404380e91fde411c860832309c1151698a926b2762421c92f9435172d0ef6a388c3718b631c460a8bd3180250d45dc402582ce4c14a3885c1005607540ca86ff0c1e528c61b83bd0e62151401291b918b631c45e98c01090a2ccc95b454591ba0dc42a28aac804b09dc1bf94a30dfe23843ad949f18b631c460a8b5d180231a42429479166655ec08487c31f4e4c44566881704a62a040128260877b059c98285c103aa2fac61b94a328e2316c6388c1518d22ccc1de4a6581b20e3a2e0c167260a00ac0ea81950e461c7c30784010b823c9c8378d7d0df24c54854835b0b851be61a284a51959170eb2a908724be42b485445c1a24a129443b9109155a229c3ba85458af63d4c9468f8b00da01ac41841d582ce17040ea802b0c1e15141b68463081a524c4708e232545151637c85c30a8a108c89848a186f6064c00880c925ea06ec591481d961a2d445c68ca483ab059c40e854500561be47c481530b82170c211860f2c7e07541bc88e1042a402c89841d5a0de183c01e92bb11c20754250849f2be5) (ReplayFast.packedGroup 6 0x1bf601e81950e4656ec08a8e0103ce06442a88641004a147c64795072946079404586ff0f6a1ee41378a8d0dfa02141bd89a301921ff4065911d0daa31a46228eb9196a3dda37ec57b1e82141a362c04d2b76541c61b8c451ae234bc20c8f4c827f528c5468c69188a471c09f8f768d870bac1684551807a065401281e70f3a04520cac03d004a15440ca86150c2e183c8098cad0e6916967338456832b04542a89305007a00946778195195a004a0cac025007a04542a893050b4a33bc892930519de1f640ca95de8b4b0b2490487350a7619a4aa54551822a00f401294410a3e2bec24e849f0d7253eca7c8c830baa463c164444b922a4fc208ad09d022910c66ce89a2859317542ec87b4822b00f401286fd0862045400d837919be3e4436182c90116079c320887d0a7e4a6a08ac025184e10c42258025184e10c437e803d0dfe3cbc700855101161c8c0c881e7010a54cc71f811510fa1b148c787bf0fb2149427e95bb223a1b54376934d240e0abc2d28c39256e319208ac1151b911b166138e01007a1bf42a887231c7e54cc0128431010a1bfc7ff852509fa56ec88e86d50dda4d3490382af0b4a311c48a90f518d51696add86c5119e240461f85a522961962362d5bb25962b345658a331a922a5c36285a5106e33ea2d2c5a518613d6e3e68c6a8d8b3104a2e86588aa3371c012803d086250c4a7d8735278e52f4ab3855119ca11546588f5b2699154621886b90d8a154478c85069eb715bc36842c980260b2422c832b0a7e3a927a9c57b223a4a3440080f50f522c6a677d0c310da0b2c40486c50af633bc7a94f41a85a447279bc735273e482272cd6bb08b1387618f831b0f6d367619083250f6d1bf601e8025011e577c2ea85d90f6a1f6437e88e11c02018a37ec08f011a237ca5c86c304d641aa2f3c3d111f115ae6238bed180637045dd444d97ce30cca2e8301976a13cc5e742bfa57630ca0cace0104dd04c672c8c2a807b009401e927b0262236c3b9876f09aa064c66681950da6054c047856b0df906560c98301199904c6012803d0faa0654226801700360de471482bf011a21846eb91310f6a097c135820f042e4e2c02684c50262402c45b84d1099e132c47f84570bce1a7235dc06d20051136012803d0faa1aec15f8861229e1ed436985392ccd0afe01e927b032a00943ea844c807b009401e808f057e236c3b887730ede02240c98ccd0da616746ce81530dfb1bf416881bf1a21367601e82bf11b600943b987710112064c3698ccd0b3a1dbc047934d19cf34447f494ba8d7b2f1c5a78c3e857f00f415f86bd004a5104656c57910d633f235ec2bf06f223846568afb0d7a320a656c195057e00941bc88e1007a023c04684c5193e32b422086bd122532b664186ce993f174c2e78eb499070de43768cb1269a1e8e1618456857f065401e94b908622384af88088807b009415f94a3007a236c3b78cad26be064c180d6a11ebd00f60ca803d0602128424f801286030afca519503004a1e8c3ec803d06f2006c00b82bf032a0b34180860f27ae064422b93490f56088417c82431c3a58c2180c379004a3cbc1808013290a3cdc86147a3832a0afc012844d889e0d062508c2686033cbc180403d857e510415f803d0c2a185c3078085068100f601282bf032a1e8c0c88193089a00f4754928d193d1e8e01282bf032a1b4c366859d0af64a3437e9475037a4bbc042803d807a4f5a35dc6150c2e1b1a227d209150633dc3db42bf832a009415f87710ee6113ca9984a1093e4ec4008800c889f00949cb82bf832a009421882bf00360de466f8f91089e17c429f95830f7a064410b8457269a1bb467486ce8be30cac43e4523906e2404406875f0fd6583c7cb444f86f24c8435d82cd122e115c0c58c90857f10c415f844b8c2a371ca1842bf88620afc4708e0108961b3436986ef089e50c427e910906560c9c3de444f88924c147ad9323010a484a218c6172bc10afe363861511c2148c22586ef0da63d6c27e8ffe832b009415f87d524f6589c218860f0be2375caee8195089d10c615f927b2c4e00943ea84d50862218489887b50a7217240448fc7184e22dc26988f889ab1dc43b98aac886349ecb1380250faa10c40ca83791c52004c0c884531a5a23e420c84d52639065693d9627004a1f540ca86c70c2a148c0a98c83002a0d144318630886300943ea844f00360de471480130322116410b8430889f49ecb1380250faa065436386150a46113c27e87a30da6218c0c587b70dfa0c6c2d585a311651b1e01f80410f71148e36486cd0322482427e8040832b589c0ca925910ae3fbc5bf8b3b031652946ce444fa4f6054c01287d50f721ed401f886321be185416881911e5e401422a42bf804a113c28f9627195a0afc3078523011a14f433a867d0d324b6c0944523804a0afc30795dd0a4516968e38c5e8a470094227851f057e589c65685a50c1e46dc7bf85230d9916963079627004a3d0494686c91d521fcc827803c857f0094227851f2c4e32b415f86c70b4a5102644c539191132b6a51921f00491b1e3638025089e1e7628f94408d8f0afc012844f0a3e589c0ca928d212d147e6c38b6e857f113c0128afb29464d7c15f8fc915f6510215fc44f15f6147c41482bf0c2a33342f7853f0d8d147e15f844f15f633340ca83418c2a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9439384d50742010c74b877101ea51dc04387f115b13a5e74b83a10086454c757956f0fc13abe3048e1909ee13f4aad8ae096ff1c943938b7e99131dc464480149d2f010c63643a18086547402183a1027e18243668191126e21cc84243a180860e847cc4e299a0a47349b34d9d8e4a1c9c53144bd8faa217c47b8433126e24e439384bd064e36742274dc98fb223da290c36d0a4211ac17684569b8f1f347464d718dd2309a140c7710a7d010e021828089f31dc447040439ae213e402183a10e4e1c945c54d9d8f761dc470c4d7189f204fc02184332d362e2a6a3c7d911f134be25c935499cf0dd466f4cc18f4e0f8a3ffc1ff193106d60fd81b50372191a19fc75d06b24c0c1179688865b0b0419f832c89f313e4140969b1b8e47943ff84f90502371c6738cc1126d339e392902e998321bc817428180860a02591d15d100a2ade8ae91ff101113e602184f90e4a58f461349a38d3647ca27cc4f9134621ec49b89390e4e2adc591869b001640ba591c0110aea40ba55bc42d2249268e02189a289f3010c27c89a3ac9a309a2e6cc1f1752306c5e1806117e103d68ff80f489f3010c27c8939096a0a0227cc5cd09f1002e00591dc8b9b1a6c2e644f980860cac19284f9184e15d630486e92cf2244c00592430c9513e649d87210dfe268c2168efd226e526a140c42d184d010e021828108671c940a14281808649b41408c83224903166f285eb22dd010e1408ab7215e03143ad84330e4a47d46fa893b126e575c0218489106621bc69888f925260fa420b859118b62f4c6008061177110ce21980c511ba0a0455b8c83215e00442559167127624e437f872121be4af4a4d443399061824219872523ea3302219c433018a0a0455b8c83215e2c8c2ba8ce68503351c1404433818a3eac27c40c59906182447080c5002e0de421980130e4a330649b85d3241510ce64180c5086618244708379085a0dd455b90af0aeb12ac660893a8867459c009872522d1031630488e1190610cc06285751a5e1c948f489370dce3aba697c609190610cc47080c50aea0dec216913700322adc857928319831bfc390949a8aeb459c0088725198110ce641860908661c94044857523ea482a219cc83215e2c8c2198fab22ce4492688c0610a5e234c65b4cad8d121f2480e4b23990637d425484010e4224e4807959488672adc64190af0866105c47d86951646005492f8b9710f649ac9ce801d14de24dc08386ff26012c8e20b84ab16460d0c49d84e1036e411a219c60911c20d5c55b8c83215e10cc255893b0dfe1c843ef8d3106fa351ca4d4433a10e005492f8b9710f649ac00e8a6f281224e4478825107de2a4c2448432956f320c85786092bfa5a1c7938013210e466c00a801124be0104aa68ab70aa22e5c65688e106ae33bc3ae8061156133be25484012145018629788ef04a20fbc0838061260532b6b438551195a339a2a8c7d50aa1339e00a80130ef132b63ad868b2d0e004400a80130ede21646da8b97247a1bfc2978ab11d824c0a641c727243929ee436927494c714fc90448ff84ca101487e8e74914330443e98bc090fb453c27e92088ffb1f644e4479d9e3203d237ed391165d1b166039455181e145ca0846bb9ea230622f3c86d101100fe020803f010e1b1c3dd876f10f9045601e969b0229154642f933e822b045401e80250946351c8fa935529bd135600d80130a7e21d47524115807a0454392802517160e8643a8fb082c7037c0fd4115804a00f409f8115171504fe25a92f6822b00940a1803d804a00f408a87710ee61dbc09f819103ce10c209fc025027e1f540b18d2d02c604fc93d80250faa04543b787730ee2237401e83a10e3e135400884af27bd0e8639a9017202617542e585d9032654243dd8e5902a609941a791db193622ca0b1c025027e1f5408a88db007a058c7938d3111f223dc20c83a10d3a1c7c33588a087431dcc3b888db14c6404a0b1c13f24f600943ea81150ede1dcc3b888dd11b600f426a81930aa2023c431901725ea179c1d087bb1506058a1d0c6730cd203241d088fc8bcf1aec80295fe827f04fc01281150ede00f42f3871f0d8a004424f879c8d8b1dcc3b8921f003a250453d45e7804a04fc08a876f0ee61dc401e90172026510470884691fd2344209fc025022a00f409f87a72a66487c2f386c50e3e4afc93046c5804a0454a99921f007a405ca848115004a1dbca99921f0ee600f480b9441196211c467345e7804a0454a99921f03261dbc3b988dd0aa24bd401281152a66487c613846f269a11c40ca8cb1200915462628e58832b33a474b413f807a04fc2ea87350cd223da09fc025022a1dbc3b9877111ba00f409f808f0bb202243dd81931cb2179c262413f827e2a0c2f887ba827f04fc99f87bb010e058e19089a2827f53e41928f0e822b009408a813f02c600f439181948863022c042837b1cb106563ea8d1d2c2e23e20b1c025007a04fc3ea82c90e6a06543078162832b38a40094163822a009409f87d5007a0b2490487350cd223fc20081630a76113c6988f370862298a09fc03d032a06440f385510c8253c401e819503ce06442a88641004a045428f8723027e23841bd8f53202504fe01e81950e4604547008e3f004a079c28f8191191e076c0f2808d0dfe1bf4292853f09fa447436a813f0d89) (ReplayFast.packedGroup 6 0x4164a8b83c696b72d6c61d54038a2e25129fec0f7037a2462796d27b1e594fee9a0905896cf2d9c0a753f387f639ea4ebd19713ae02346f653dd95ae31c42428928a7af1c145fb53d383ca19d2997c6070cf219d40f2932ea7874cdc6f653c19c8230129a4c695263a4d248cb53a38daa4a029cbc9011206312a3d1c3790f454e46ab68070a6bf23941c551978d2a181c8cb53598d2a181c6dc88fb13461f642088405263a4d248cbd1971a094d2634a8607265e4cde04681e513ae4d9a997cded0252191c00c86f10a394c863ed8db8a63b181c32493d1016e006468295a10cf14c0608388f30d122c2a96cc81525b14bde08f8170a5df28bc4cd927e9aa3083c86c49b58a5214b4643413786b229f45438c95129227dc691828b026e0e32199c6db1aa107162f581a70eae07144b681f1136a328c40b833311392b7e62886d7186d25d62e283b88c3331a46a092ef15be317c1b584070e02193c351869b257e30cc52586d71ab62afc62b876f11c239bc59780e501de055c30c8c9119e6140c68b8489100221a46359533120625d2977cadf18be0dac3808d410d3630cc36b8abf18ae4b6e3b790cb8fb223fa56fc64f15be359495f8d4095bf241c3af836b080e17f4380864f16222d545c88a5918d2432c6b590cd0cfe4afc3df8c331496294493f88e30dae145c56f8d7713ca332c62b95bd08de1aac35687890fb230442b18813179e089c8584e1791c6385a95fc6a30cfe1a6c619851711c61b5c9fc482f905e18b27facc1718122fbc5ec8ff5174d4af60f2872ea5770aac154834704814ae646e88df0a0d4a8e25684dca53703942df47358c2219e2397c72f00861cd2948c5ab0ded32866338c591942318293dc5f70bea30ea93ac47527de01c292ac04326b1490e8d492419902244a91ccced0cb94016206904a82e703cc209869b266e05ca7f8c34f06320c742284f9f8bee314a6e7c36d07524a4407982fb00e1320e100830505be096491c833897272374a6d4a6f808654bc5374b7f848a1eea0e3c1c7038a0f0a537cc61008631bc63394ff0dfe1f347b64957901a3a32484c51718711c9e3af880d286e3b32392cbf117520d84909472185ee0bf426f44bd974e01fc5ec4433802a00440098a6e816b28946e783c08087010c05a8433004a2b54434876f126e40145bf443398da5b3405ac043016a183c390893712760cac5c98da91fe204542518c24816b010c05a84bd004a10cc39291251906309a392d26d184d1ae60fa9682897b31b405ac043097a1c9c05a8025086634bcb4c8b8a816b309470a84bd184a37d439284a91272490443d86b901691c9e3938f9e897b010c9219255004a10cc25e8c831c2a361c936908724d64c54b2a8011002a004c9ce836114de16fc00e85f511e624248dd90a8897b010c92a8025248612f44ab4fc99f9231024abc0432486255c60d88f317e1255e60c8c1b184230145f88c2311c6255a92acc2524aa49d492180b5808602d293ac43324b35b1c49d52558086309492180b524831c9c3929240a487010c08a924323ea1c9439386b92109490e0218115184949069369084a43f548cadc5213983630844798b5f0ebe472a32fc9c10cbd482e0c89282a3cb054c8d593a2a39b471c62b51c9a38e308a5c9c60f03c6077c2e78b929b5300446d441499aca0ed40a48626a2a721048a951b7842e09ba13ac20f04e9461625d93d300221d028b7c773165d45a617682d08e1314cc384515384aa4b9a8a7c93b02865b1a787c36b1e1d2b7e8418d7315bd0ba641d82e89e1f046c787514b807200d492a8b44a213203c19b889492af17d41b0875f12ad1c263849146a1eb3b4c607509d9da6308284bc4b3127541ae3b9825f2261413628b8c34a05f33547044b0fa38e301a386c70d161d409e433893692af24244dd8956a03b24243af89dc9d8f00d476350138ede1f6453d5005808600943b788710e4a1c8419383231ce24ae440450038a4a471a35cc4ab08d21ae44894fe9980a59445ed4f9d86c23e727e4c8f317f93ec63af8efa9f3b23cc4ee4f9991e646ea672c5eb1865325e4898c97121d1ae665886b919c93cce6158c331e6630ba2e7c5cf0da53dfe5b6917116d13d7e54191830f793d4e64d932e9ea3195462d4f4d84ea0a922e7c5cf09fa4a0a7a3c4b52c9d3cde3b88773010d031e2998f468087010c0638f371f5631b2645c76719153d0646b84369e6f010c6124f0f87f20f82760cec118a9031e0218c6d018e58f21a4c34904760ab2760c443187d2b860268168874306b40b440c78742031a459c349055a0bec45940f598aa30fcb6c8bcc818f010ca8e8ec10e4e03d40218ae127fa031c6364c979b464612063c0c7192e5af48134ae1808631b4760860915c2556c4878efd92260bf4a3d4ec1808654740218c6d15f63092757d1c912253a5e2f587eb2d92224a0c7c18f250503d60218c6d01ea1c84b1e40f581ea21a449b80f510d21dbc392872716fe3a5c2bd853f1ce22a0c56a4e978ede179c1918ad49b3b1f3463347f18ee21dcc04244d590ea24da07ac04318da03d4b1e43a180865a9a07ac0432d4e010ca8e80f485030a043dd40f581ea010c7cc40f58e4a0e843b8853f01ea1c9c43a87bb150624e21d0c0f500861c9c39283a10c123674904887d09ee556c5708c6c81eb010ca8e80431f32)) (q (ReplayFast.packedGroup 6 0x10c4198d87101a41c44498d7b1552101420d8d4924d64c0492f40318026004400a8551003a01043e685eb0b7e1cbc9ce94bb1482288c01887ef038a21e49d880431ce241c421985fd0e0220345c591f5149222445338a7515523bd43ab9121112651f417481ed1cb9224602190710b7e4e740098011002a154400e919b150235245a79301215201545584879838a01140098011002a154400e87cd0bd616fc9ce94bb1482288c018870b15ce2e2c43c889114da14545238acf15a23dac7b082e31136069c3ab83352271291e475870b125224c44828489155a147c524489191d61c2c3e685eb145e28d45198d5b14ee2aa449881a705c61b9444d88931946224243cd2b3145e3bba0e2c013002a00440e28ab524be42bc5c545c386b216fc9ce88f3002a004c00880410aa200743f780431ce241c421985fd29a507160098011002a154400e87cd0bd616fc9ce94bb1482288c018861b0bea238c28b910d148e010c01e93b114921c2c4758ae7120a3a6c4948acd159e2b445278a331a923dac7b0908314da071408745bf8026004400a8551003a52ec02087ef29922ad481b869924be17ac2e1926b0b7e540ca8687bf2a1e1f6443c90870a2e379c37e8a6d0866237c1b68a2f1ce236a45248d5b27621bfc751550fa06e170c93580130022005434c925f29922ad4a5d8b97004a41c42fb86d711c6145c1db86271016295455689f712222e2c22d847900fe42a2a86c8f92a07540c5c5550994ea541e52792a8aa0740dc2e186990022004c00a94c9082e103443c45bf8b8640dc34c8013002a0044a648b8b155a16fca81841710f1540e00980150022154400e9037155a25049d8869924be532455a85c324d62e2c2df90a9008641c49548a5513ee01fc22d8913122216ac37b806b10162c5c36b85f7297623e427183510fb20edc5cb54fb88021d0625483e48b87466c3f78d1f206e1a640098015002253242a894fb0e820f9446f83571b522e2c2548733004a00fc3ec85c2a9f710045c55037971600540088013206e183c83894c9156a1b5c2f9906f077623ec6a1925f21520fa420b926b06b2289c1179086a97b533c72b4d758dae45622a8cb8b1aea1544a7d939c8aa335d4a818d31215252f49358551172e23c43f780150026004401d8d93210e3444a9b925eaa071fbc00a8013002200ec6c99087297a49ac6ba8551172e0944478804320e21efca81939d0a5e3824a82ca91138249faa81cd7529f701648924d758fde005400980110076364c6ba94dfa152536e2df91249b271f6c6c94d75a97a49ac9d888ed1aea536c01e90711206537c9ce8715273a004c00a8011156a17dc47394bd24d60d64a5d80410a2e1b5c8ac8abf0ebe2e5c21994f18faa40d2a6fc013002a0044a6d8ab51aea00f483885f7210e0dfc01d919b09e6497c20c869902e1344612883eb06b2041c6888f011a4535d6a5e926b276252ec0098015002229242478d75299242bc9ce925f1b82041c50089c10b2e5a3c52354db9a6a44926bac013002a004452494bd24d6421c1f5837f29b61f5447c84191ae9536e009801500222ad447394bd24d64ec4247908707d60d644768b97004a094483883c10bee27ec3ae90b4a97b466c00a80130fde004468f90a9171610046cc874107ca29241ab84a911ca34b479393b10f7e1f548438905172e08bc3ae88e9297a2ad4686802514fa41c42fb89baa97b10040088015002652f2a64c695299135d684390a924be004c00a8011156a0364a5d8d7511ae170aa6ac6d70e022afaa5dd4bb0cfe0054009801129921a1c9ce54d3920e46eaa64c607206d53062fe91baa97b1d042a69124a977004c00a80110d1a2ad2a5cc06b058e4c8aa52c4111cf5514632490418b4e3e9213ac27505591e7e0858cdb0f421e7c4209040a2ab145c8aa8c50a74b18c4a2893a4a943257c68b949b9b464a42a3ec80f22c53b966d786d711c617dc79e8cf50a2e51f43138bbb1aca25043828ee4a9270dac20692e11b3e521613580b6a8fb1a3c36b88e30bee1f3428b85eb0c4e29446b28a3514e629b45ea8941281f1c147904e1b9cf6503c1fd8e1a9bcf145c3e8868f0bd6379c76953d386d60dbc71693c727a5058e209836b1e8a446c0ec816291ff1f641b5939b276e23fa98dd31b0f7121262b088490fd551de5c28043173951d638587011806010c5fb546f97f2300ca4f8941107a1c144818928a8d71f7c6dc5459a5de32b2a2ac8d31d6151462f6806f069d513603586faa8930adc21a543798e21c1462840a391d6028a99fc7730fe23cdc044933ea847182c470500f83c64b8205bcb2f016e1bf252bc36b07f6405c52b92e119e609ac2a08019201d507646d86150c2e1b1c12f90d8a837267c0a65415959a3c54868540f8daa4d74a0a52498daa010c9ae8ade9c37503ca0a8d1d0cfe169492487d50d8234c45d48bf1178630a460c8c1d180a238c47690610bee0d8428b8e1b22b240d4a0bc75f1841386e29280450fa2145c70d54158faa50466988c268b4b0db493c846f12221e4ca9181b30b4933265d49341180a33244718c1899932d1c5f88c2918361c941b090350a4a3322a07c7d51ad61f5472b4dff8e1637fc69c9146a58f2f1c5fa90c711c61f4496354058e2a451a48ac91500863cb293dd21317513cb6796927b18554d069a08c04878f) (ReplayFast.packedGroup 6 0x22441882910d421cd2148c479011210244af85ab27320ebc1d496ad24ea23749e381b90f720a44271483188f21024074c3711bde0e9c07482fb088a01c239ac479081220c443e83a7046e02149e3873490fb237c1b794ec906311e4204812903c6075c26c829f074e237c9e947a18c2e1854042459f8dae2fda2c0d061125115360f38e6286931dbc009887d23d907ce46e836f06e250c2044c409011207cc2d485ab0b02153423c83a7046e0d2404242a58fae0d34152458181da1834325454d98da0ef63ec8d30810f4eb49d04085810a021a1a4c7712845098e5668dd083e71024825847527210226204808904c607cc1a485a923aa49d4078839d14f50d260f9808904c6237c2048829069a0d242d5864b01e20e741de434983e60224131882923aa102493a807101e2012c1a441f38112098c2048d351b461114416927505f603c40f944458b56257a0f9c7b31059022620487d7011216a42a681f31b4649d4078844512bd07ce3d081f28a9b16a428e87d71052499459b81f30f5603c4025949681131f5c1b8836f11be23742a6806f0b3e16ac32580f1073a012c4af88290b024ae4a9a80878112021c00945818fae20a420487ad0f520a8c1a192668a9b1f643eb837106d60db41b788df081211d441888291b4620b42a69275068e03c402594970f5a1eac95c8ab716061604537966323ee39cc7184b03a58a136a55bc8df11ba010c2c0903b126d20c63ec81f301e6324463646c798de2edc6278bff1826310c38a85fd1f763a8a131c1f3073a0dbc0798c9101e203b43b784090d8e29ec131883094f716a4418c0710f67012c6ef42638ede29ec46f806f0b3e499c28387b300960aa20f9c76f04c62adc53d81f3265620c255bc8df0c1a182cabf82370d8d20c620493272a4a20c442b926683e7098c20493270ede324402f8821190237bc1d796ad1b9e237c1b8854d1606192c27b8ab70f7221ac14890df03e607040ef84d884c73eac13187d708124c9c3b791ab10622cec2d4886b0c96004c5a988df0c1655fc11b808484c71f5c20493270ede023c436826324d646ac41885a90c96182c30391f8a4d74c9c3b78821190237bc46f87bd2306192a59dc7d708124c9c3b791ab1062499c2d4957f0c9608dc306860b1675497e326864b0c0e1a7a0c3c1870da1484e9a784a109bd466e61c8bd517762fb49f883f12ce10aae20c8d9084eb1f6c34d92a1009609d4155519990163f34638516d8eba314c36b85f70c36242434683b722b2202c7e68ad690c7238c979486190c6218400950018e2a314238ed0e90e3a3212699cd330af21c7c30786c9036621ac3b7900115b65a5464891aaa2b71dbc8cc4cc991ca418448d93411f5a50a482d8c1b183233245f8951522262cf45bc8c1f0eba468a664c91b1e5a1f5473d83e9199144e65d68bc709e630aa892c8eb28561962890c15b0095446e3e78bd2a1e7556ca1086d0a15330241b08bf4a10f0fe488d5085983617f490950719d9634e42cb5037920a242c776cc2900863072758c755101139763958729002536ce01a80371a462cd218ac929062a24b26d4c7d9208535ee20a8db2857b27644a3817f057932e62fe95969737128c5b74b978fbe34c25c5c5f70e2a4bfa35ac7150d692bfe03f8bf095cf12ec0094ae3ab4a30ca55ad42f1272176449d4ab1990218e49ab4aad8b52191252fc51d0c91292604784c48183238c0604a4191d224c4520892c948f17f43564a41920620f462647a181e6324205cc46f122602e43d0804314471ba401e40b988de244448985ab06da005c5118ca900e246fc05c9330944701ac0de8ae28f4311bc48889130b560db457f82f1190201c490f81bd04222b8a176c36d08de104c93e83a70752045407780e50f420bb403889110b56244a3d0c36d08de1e824c5c8e30bd64432498c931118a24ba3f7ccb51e41170e2e18f208f434d4c94f46c191c61b5c80d85c3996a2a3a2a8d0d909fe1ee2219ced317f50a6e360816301420a6c026403188fe2442016c90722d900766488916802b1b5c2fb8a2680274214008c015002600442a8801d006200b44a093b0805b004c008801523361fbc2e190a90f4200540098011005a297c21988f9082e2e2a016c015002600444728551003a00345cb87c1005a16fc9ce88ef006209441f5822f155a22446f283b51e563bb41c44891939e2a2c143888d25cd10ce892800d172e16fc9ce852f0f7e010c83885fd0026004400a8551003a52ec448843310f620d43b289370dfe39b2448cb8b008641c40068b970b7e4e740098011002a154400e8fab156a21e638091648b872e2c0098011002a536a006c0150026004400693b110f22e2c44887d9210e170ca6f4891971621e400693b1002600540088d312152170c6c38a5e90f300349d88015002600448cd87ef0f432ac4a7d8b8a801b004c00a80110062154400641c591de32e43d0404191d6165c38a90f2807f17f448187151d6100ee1178dea806316fc9ce8013002200542a8801d297600c45cb87c700764ec4385883d2562262c46694548077004c00880150aa200740188b970f8e17ac2df872f273a52ec02190710e0249fc52e8d491ed629d43a786d5155a24dc48788332abd00c60098011002a154400e85eb0b7e4e74020803b0fde1f340188a5f0fb2456c01f87bb1736))) (q (q (ReplayFast.packedGroup 6 0x30ac9d68bc5185e1f2c460852f0d6a30e43808e6d106648f460c4131975604c45e253ada9d219eca74947127160094a508c18a7174e2c61b413199662fcc1f78bf31756230c45d8c2b02624e9e7809300a73b1374271831d06a14e2e9c594e923524c1c654939d271653a498391a9195206e40de8911104630642068e2109c60a7c6c0539d837a0ebc2068c1887b31f641ec538b986e53a44108d17183139d61bd80849bf714fc9c58dfa916717540f280128cbf197c4df42a984ca1f5c73a937703c643f49d393930ee61eec09281172716012c459824105514e4620193c8a707006c3b990d881c305340a780a701c1217642d885d00254dee30d8eb318de00944ed535583b2075c1f34a49811a29229a9d49f18ba300c5ea8d7987d60d647958d79198d4cae1b68456a3970d848e59058a447200c2e988069fa721ac7e94d638c2618440424d01895e488a63ed34d0de249e252bc3fb1ac602e4ae08a572951130e046808f0985276e36b8c52841331f49bb40b38eba144428c80271e2217dc48188e91dc620f455e89bd2c3e24a41048acb159e284c54b8f6b23261aac8bb80b30b72252c4ed8a3f0ace20347e18cfb1c76340297fc8e30b85475645d91d4a567293c951c6d7151d454e4789152a4fb2f6c8fcc0b9184d475647485c38b86315a262c45708a2077c2624f7b907a40e24c7cc1b17b62fc46618ba88deb39cc5f14399822a1bd405c898f07323ac43ed94bc9d63306402c91fb25422f6c60e8bf1175230a447383590bee4aa448188ed149629544dd89f700fe116c488881b282d0e664c791f9073210145f84399822a1bd493e91fb23aa47e4758898f01721b54a74929f17e23dec1cc529faa664a7a1ccd09727d20e6294fd29f183a1b04611529f976a170c5d7527da4fa1f646a388f708361a7293ec98f183e4754758898f0daa2afc60d51f9a3aa3ac44c781150dea02e436a91f924fa47ecadd8f2d17b647ec473851727f2292c4cd8c1b1c86307a93ed1f923aa263c08a86f501721b546ef927ca537239c1ac88f125e549f65d48bdb076244f44d68a5513ee2bfc22d8911101649ae1db8c1ea4cf1fbc4d64cbf997e481a8fcc7d91a8e23dc20d91f90d3949961bc920f9cde337a902cda3122147e608a86f51a8e106c8ea8eb1131e02e436a91ed2a6630746118bdb1752542479051ed9bf245b425b84b5002545b66fc916ca3ab263c60c516d92764d5439580129ffb21c472e4edd91262aac3a74eb1931e306437f898f022a1bd405c86d51d6224dc84b893b065612dc009887319ba21bc7fe907b11ce45b479695bb1db945b65258d0f29893ff68fd8ffd227b17dc60e4ffd9ffa360c5ed88e7224e261e5d78ba51762261c5d9512791ce307c60e8bf1184223c43b28359120e024a81dcc4d17fa315c62f898786b223c44c34ffd97b63eee4d68ba89d63263c6148115131e398e3828c1c9bbf19fc8f98cf4931f045437a86d5151a105c2348fcd101616ac9c18d870dee122424e84a30372527c271834d1bbe263c6298c4d107a51a2520ccc3175d263e08a86d50dea02e45468d871f9a16ac23493830912128c24e949f082e1bdc0dc84e3069a377c4c787051481263e5468e63022a1b5437a80b91b0e3f342d5846927061224251849d293e105c37b81b909c60d346ef8eb1159a263c520cc0317da0d64473916c931f17dca4f8903148224cc4a094e90eba263c5fe835901253ac652792a917da2f9c4c78903128224bc5688f612035398e54685f7022a1b5437a80b91b0e3f342d5846927061224251849d293e105c37b81b909c60d346ef8e63176a2e8c5d28bbb107a25041ac88e712061c14497913d1599398e54681150daa1bd46c38fcd0b5611a49c1848909461274a4f84170dee06e4271834d1bbe41bcadd905b1cc62b3455f8c47188225045204e638bee527c05c81151a923e843ae8e631ce7494c5ef4e638bee0d6447389bd120645b26efcc4918ba315c3828903128245144964135a69e04d2375c6eb0049373e2299605036601c2666c46915f63f345b78821270503ae0758084805f00946178c49005e1b5457d8c5a96a70d647fe4b3b9d5233340424b03a7ba316a55bcbc5185e1d743e2878a94f70dac1fd92470116078c13892e081bf037c0fc487d859a595a436c767224d20c625684ab002509a63b98269208a1eda39acbbb106e2eca363c01304de577a350c2fb04790fde164920886932eec5d7804117590a7646f920e85231dbc4348eb11ce1057e672874e81df21ac436801281d312840094087881211e4043815f01d22084648882303ee03bc9bd83af2d5a0db41b8808509c613741a1829f053a48141a4415f88f210241a6879313a606e4b2e4151a78e1ef42a68a8281d31024043829108f202240af80e906d609949cd93a11eca0fdc0a890fd088b0a7c271415f8086526c4af40e9810e11e42048da301d20db44af85ab24ea01c41a384e309b6057c0fa92c51506525a074c40908f203a41d3429191ba1dc43b9929b1bdd03a617d84451059021e23c840901d20ef404480872b1e11e42048291075e0ea4b568f6506da257c04285ab2cc649d40dc89d309c6368c1a1829f06924a8c6378c6712821b1a148c0892732257a043c08905220dac132939b27423d949d58087024a4e4c07b87bd10d64ed46d14291877a) (ReplayFast.packedGroup 6 0x32c41ac8ae1043a3be66178d7917890876a13891b122a3e3c09886d5043a24ec25b92f12111087637f81e7043a3be278ecc9d19b93be6a138e071f1e04c49788a250d8a29649639253183d2b866408489127220cc6c5421d83662c4c229821d05a10dee269881b02ba1ec447b867f11f2209c6408793037206cc6588c9b0daa2094405821f293e0dec20c86991e5a4084a888c19272e22dc1ac8880916f48645fc48819f1e1726098908886f70dec7cf93f086f723e420e84df0b924b1424488f70d3a527c33f83e906f64f5c3828be1189235e45e445c9910218c21bdc4df091259149098013193a0dec2f9963f025219f42e48cf7116d0dee9cb949f1f1e4c3c1ab8457055e0dec49996d106b22fe41db8bf286f72b345658a4f152e16541ac8ae0843f134c40d87b111ee23e41f4882719021e4c0d98cb119361b544058d2d214a087c464948727e1087e77c85f311ae0dec1b9845308ae380410f91da9df319fc9f88f1d06e6114c22b8489055e49ac3828ef8a4d731241db8c2c9df349ac6178ef918614c3e9f893971c0e3e3c6fdc1311362332c3c58dfb27a93c7633f813125e23b545ed8c1906b63c7276acc0d076e301a0aec7b111f2134c3c981b3104e320440d8c9b02ba34b48528ed5261e235c5e18bdb29930d6c60384f3174d4d9660b835b17d94c3e269881b104e326c3c981b311f2057476a90a51a5a1ec41f4930ea1c3079c49c50b7a16e04845e188eb17be43845d6412182422fb2987c827190232c440d86d510160dea76ac37308a612c422b91db07a2218410f87b686f72f0c9788ed506f62f6a76ac131118e234c3af8dfb18610dee3e88131045e1e2c54389f72d8905763d888f907d223dc2698793037206cc4138c811962206c64d86d51016057420e84df09121a7402c837b10662184250929325e234ec6eb8d6b02624c3c6168c31178a4f54382875f0fa23b54499530f9bf617dc5f08baf24a22f226fdcf1d17ca2ef46fd8be09e3b3c745e68ba1256f1d7c0494f1d845e289c5d78bb31bf71d7c3e891b29baf3c7461c4d6b919223b49f84d3b97ae2efc86290ad17e50dee318808f0a7a375c3dd877304dd057647b867f11f204c434c815d1e5a37ec46e88df06ae35acaee837b2636021429285390c6220cc42f886120b638fc39681e90912408469d9397259d34ee4668d3b218d40865ea8c3918ca1f4495b4dfb9bf6006c3b888e109fe4c6a6fdcdfb2042236c3b98eff010940864708e6f263535ae46e94c31bf643643da832900c51ec647b88f909a6209c6408cb110361e4c69883fb017219ec6b587b120414bc69b28c0f1216312a810c67f0daa386c89e902106ae548c1118e071f1e4c3c60c513da27a30627cfcf9f18714086a4f8f8f296604c48448c18805f00bc5d84ef99202211c499960f1ef92b865f296d10fd928f624794d0945b2f5461c8c5d0f8a1d7451649df95c21a721e6cc3d0e2a31221becbd7177e08bc472838884330f3410c837c89a7243c48881bf09a658ac03844d391f206fc0378ef90de2168c26992f1073219ec24147199df2222a2ddced317b901f62dd82bb13be28f403e8719204152f65e7894117862f54a54d26d1bf252a48b654bb927652a625680128df3022c37c4dbb86d60f846dd81d701bd373e2d58c9b1b9d525e88c8938a80f0d14a034385870a18b2a49c517175551c60988639122d51a641b8cbca6374c6c3da5455881e582a75ecebd08694a4648992911221481624092048263238c0984f87a2d645fc7c38012a8632f7c83d870b00862fb2a15c10707de3bac78090d0a41f086490753fd9e263c8a8f5c70123d54fd629d93f4a50f4a1c35643a5874a4ff2a11c79b183d44be89789372843079c39753dd881a388623c891114d711e43c98827115229ac71053bf820e3e8e7d19300a1ef243c87b8910a7170dbc1b88084901f22fc45e880f056a1fb21dec0e507f20ea2098d47129d230d409883bd186634743ea867b1ad6386c3d8c0590d390ef660c87b1185630d49c58c3111064efc61c813129d23f2c1de8bc527a70e6c7aa80808f6330d49c58c3111064efc61c8837026222ec45e947129d23f2c05c8f3d077a301c5e285eb1c1625040408cbd154a2fcc6ad87b129254efe61a938b008651c4a5094e8826330d40988c18a7631f7c47c53ad87e205340a581ed2c0d04c69d68131172e53a29ccc93b12725abc88cc5d90e5d0c1e3ef952882630c1c0988dbf29d104c6a7493ad185e44641838025185a35040985119860e4eb45e28c2f271630c445d88fb11ee0fa43df947129d201641fd80b9081a30e45f98cb3180e446466b93fa860f4eb40128c2d185e4ec434c830728e2016461c87052732335456793d318321004a7482b306d6020c10786fca7334ec4183947100b230e49d68bc50d3230bc3e5938b18623a141228c1928e234b420094e905660dac7b28479277e4e6448c80df1152138a9e9d38b2d1a30e445d88bd1266122497094e8860f4ec49d68bc5185e1f2c9c58c3117e60c1c88c8c3900b230da183d3ad178a4ec434c8bab17e60fbc6178cb3008a1f2c33f88831682230c45d8a91152610ac4a48a0303520a341458cc7078a0c1c16f81cf13854f2672e893aa7634eb45e28025185a30bc45f8c2b0a5e4ec45f993b5aa0a4c0a9d8c8bf271630c40128c2d0cfe)) (q (ReplayFast.packedGroup 6 0x2d43ea942711561f6c3df8f2d132630ac5e28c2f17e65624128852f205e29724c9c99324f21b5405a95bb084622ac79681310faa509c3ed87bf0a2e4fe45258a51133628d48a58fa12c6e270c7218e7301222f1a4e1c0b50faa307a4c9c8ab016a1f5460c8f2d252604c4a138c1f1836247e341875d0a5e2afc4ee86d525a64bc2455c0b50faa593401247f197ae2efc5f984f317491ec625e8bf68e4b31f4717458391a6431c2bfc75f027915ae4bb89c28a8b381c0988c5317922ebc6058c2d17ee50d462444bf89a649446c484be89a72f343af84bf8dae422225ecbc917c22ebc9288c2c86172f842fb8bdc82cf44e45ef413d97f6303c5e6942b176504b61178014816b059c47b88f9025a134c3c980b5122611f49ae9279101604f41398699080e30a455a821d06f620cc42f8d8a84e71a7402c8272827b059c47b812d09a61e4c05a891308fa4d7493c813d0d32247a09ec8f907d202d4489845b26ba04b4269881b02ce151448d8793036211f493c882510160c2c2039293282e12f42f9813d1e5912f648d8e3f02622f0c60c87d1275d0c2e0b38e56843f2f041ad8bbc83d32ea45ed84f31831059e47b88f9025a134c3c980b5122611f422d935d24f2206cb26869503d204b405a935d11f2134c3c9891308fa23dc34d841d0d2a0fa4413881b1016593410f816717422f245ea8bc70e0217f4275834f1e3a4e94419885f1c0e4a145e54167ac9a4d740b38bed17c22f7c83d8ba309d617f43e8834f1e3a4e94419885f04674a145f14167ac9a244c22d927911ca08bc0b38f3b1d75059e60b8c091816059c275878b069e29f478e899b274a49fc42f8c0c843f1d6c7c7875f18ca13ac42f8f4b05924e920f4c3e917862f6c60d822f11ca23ac60e8c21180a17f43af8fe913da3aea0dbc9f111ca08bc75d900d02cf1f445e0412da542134c05a89131bb64d7493c8825025a17cc2c194cf016a49e42698793122611f4950935d043e206c41281b1025a17cc09e8cc881930324042415da23e1fc209ec1670da21b342e8857f0ee234da096c4d30f2602d4489847d24f24a8410f881b296623dc33f88f907d2533c9ae827708b6067c405812d0d3a193c6148bf111da505c0f4879502624d0494989bd11b226fc4d88a1113ee280c6c18ccb17e205741e183c1086e10d405781c9040e0c2c12c89c7139604f44e289932142044460c81b725520b6c11941e982624a4ca4f8025183226fc6c185170c4e46c436b87c3189106de28b8790825b134c3c980b5122611f493c92a1043e4d0425f881b296623dc33f88f907d2533c9ae9293036e06c46ed88252c9a4c842c18bdb20b61cb446d860b0c1a021409688e503d215ac7c7865f097a1aea2b5d06b14c512f671f89bd11b226fc8e58acd14062704122856b2d824e0c51e94a6843f23dc33f88f907d2533c05a935d24f24a8494984d30f26244c6ed847d08b6209440d804300b22ad4978821d043e0dec42f8f8f0b0617cc32f86bb17b612f42448ba9127623946108c1b0dfe3bea35dcbd91812303460587011f19197ea138bd717f22fd429788e528ea27722c1c64b20c64b2469b44bda5e21c941a2c8e517b5087e48d8059122a04c402192f1156a4a4c10e837b10be3e3ca1388d9137e27dc4e08c19043e12245d4893b15fe1bfc5ef8eeb17ad087e9788131024505765f784bd180d048e3928c04816b134c4138c8102ba228c05a8059127224dc1bd88f9099e0c74397834f07324a8455a40b582ba134c4138c811962048c05a8399069a4a843d894cf15c102d6269881b104e32c40918c8102ba1e4c0d98c9b101602d410f87b10daa0d1447b943d1f1e3cb432f8c5318ca241c2c1465f9f1e3cb49cb8583826226c4665858327aa2ada2c1c67f21110d161ab92931fe2114c26788f8843f087c05ac4d31036209c658812319023cb40ae88a30f2606f40d986d51cf6347470d95bb07d202d41a7831d06360c6470e87bb16261d6c46d88dd0ee24cfc29292f101923bfc07e8d29026242dc32f8344816b0fa482d8f2d0802133c20c8e3f16de4a4c97883450b0602d40908c388b0710040988bd7218a2fec95b8bf2816b4a4c09885831dd629645308d65144a280c6c48ef12a9e02d22c1cba71766123c3af901d239614945bf434582622f7c6158bad218e024a091c4d302ba22ac4518793037206cc4138c811962206c36a8825101623e447b87b107d21a6435d84011e4e0d142678b6f252634ec6eb8d6b0b062b040918e191d631eec3da821b04dd160e97892930b062b0e5ee954f1df1160e703858317ca2b245f045839c0e3e3c2c185f71bf5160e6258c4928c62f22091cac30b063fac00981e90cda048c9c987b48d771ec42698827190232c475888f70d321ec447c815d09a6209c1a7841d011e022c18e821f27be3cdc70e415d89a6209c6408cb111f21ec40ae94cf0732101479386bb19933ac4570cbdb199230a235dc4d31036209c6588c8102ba0e6497887b111f210149498f27299e0fa409886d51236016478e8915043a0dec42f8f8f284e28944df8a591b06165435d86ff1276122493d437b9272079c49b421d80261cbc813415d86f63c7402c815d0f6223dc33f88f909a6209c640881b19361b543c9880b0d3a1064203863110ce004c10e8bf917e64a645fa421d80b2509c64086d52a22) (q (ReplayFast.packedGroup 6 0x189c8ac90a914961bf4687844318911bf630d81310a2e45643808d2517f20d846064545a7fe4d742098059115602d43ed836b09d64de41a790f70b4622d4432821d2a5a3c3a269d097080e0dcc25983e103ca4df2173c8ab183a186c17380b50faa1f6c269854510320fec6df836b01060acc37e8215041e347c33388e0903330a430d84d319ea0b9c28b80b9026202d43ea87db0f7e2f0c5f88c1f180a3d8c5d4454589a60b9c05c88ab016a1f542a2861b0d3a36fa2a2c61b02622fc460f8c29183630141b0875d20c21c5434194b489a702d43ea82e71e7a22ac82d86d70a8a306a19fcbe3179613cc5d842e7816a1f6c5e182cf0c360b9c19f85b503d10cfe30d82cf115602d43ea87db0f7e134c19f8bed17aa3174a1f8909045e1d749bd44d38c3604c461d8bc918922f8428b822f1be229f482d899b262d0cfe05a87d5059e22ac3ed833f24f2416c36a861b2b7604c428b8627149629444cd8ccb09a6151461e8f3f17bd151655f8c1e867f02d43ea943d059e22ac3ed87bf18361c5413d8c1e8617546c13dc6831c86297466a8a3514b23794297861b0262145c3ae891f1c12154c686827b043d0b9e05a87d51156307416282e70e0a3172173c0b50faa527c3ed87bf167a2de45e18bf117b6145c12883eb13264fec04842cf91560cfc79682e70bee357c17385f7059e02d4455833f1e5a01643ea87db0f62215405c86910a890b9e05a833f0fb6306417393dd27a90b9e19f80b50fb61f5445588b1059e32cc5f98afd11023cb446087bf20de21541f780450516273c6f282e71b86345c18542cf816a1f54455833f0fb63cb42f985b5059e0c2c1fd836b01060acc76d86fc859f22ac19f8f2d0b6a215405a87db1102235c46987bf07e208bc1678d0d1aba3c92167c33f183222ac19f8f2d0b6a215405a87db110201143ea88b100b23e7c46b88c91182233c3df8d43080219fc15986f9074a0c2c26b83f1222608bc4e18b7d185a2584302860305ce273c5188acb13960a2c0d488dd06e60dd481f8c07059e124c49988332d1a206c40142e791560cfc6168b4116fa02d43ed8881045e0fc43ea88b111ae234c46087bf110637941da8f2b0f1e0e241c685151b860b9c06a8fcd180e235c469881912d6171412589aa93970fc40228997139e28c414581a9048a586c9d649c391ae42b24b0c705185922c662485f7185d22065e485f7178921565d585f7175d135e037806b0dee591a1d2cf6506d629ac1d28960867f34d419f84d70d2a17cc05a87d5219a36fc98e872511f619468cb83cf1c5e238453f92c889af22ac4e18c1a867f17cc45580b50fb601343ea87bf1a6a135c34d8155183605bc2fe82c517922f845fb8c490ca20fac19f41558d363cf447d82c50dfe34146b681550c8e1924378918289af02d43ea87db1a6a22ac26b8c1b26b64d2235dc6750cf24cbc0f28ded0c91135e46b88d30bfa2f245d78bf700c231221e0cbf50bfa2fda0a2cc470bfa314a07ac2c51a6a0b141ac80f5016a1f54a4f89cb1162239445587db0f7e1aec1e086d521561d3452c81452b110f0605a87d5115623941ac80f5058a527c4e586bb2b7622c43ed87bf07823b5426b9353168e42ac44046bbab76527c2f286bb188e247c62e46bba0c2123c35d45e5aa9e30e21e0d49f06b20f045e290e3185d0f06add949f06b223940a28d650efa4fe48308908828b56eca4f835914622964b1b84d322960fac663916107820f0c5848c5d0e1a3b9c32c824d0492042c0a244d7816a1efc3ed87d5115623941ac80f5058a527c4e595bb0daa2adc4588ed5168e298c87b85a3145a2b0c24784d707d62f1c94c8bca89af3f5422d8359016a1f6c02687d522c20f0c2f2885501fa032cab9841902d2135c0fa885d1169298ea4f8a62956f527c405881b25e2298ea5f888191022b0a4e5c8ab016a1f543ed8afb1f9a1b54405881b11523f3c1f48419261d22c647282c5016a1f544fd8a011aca27044588afb2b7642f4ac448b191ca02d44fd8de51a2a28044e089ff146a0ed46b287d501ea527c1ac82c511561f6c3df874d21563f54add95890daa116cb1b969309a6109c8a596412106189c51690b507d613b46db40f586b2239416288ab016a1f543ed80591a6a2e6ca138f2d01ea27ec3a6881b10b236d47ea893906f61cbc2e8847b26251d367c792f11449134e5e38e43179503d602c88ab058a34d479680b50faa509c3ed8b9b2d0e0d6447287bf1162122425680130b5e219466e85cb0ba256ec8c889c51f1e4bc451280f514b20facac484d3179103d6add8f2d284e0d646d9916107820f0c3a6810d01ea5a7c61749c590364c4a07ac35911ca3e3c9788a2511b226c44dd86bb139e2a2c4fb8ccb14963dfc07a8d072106468c4bb8f6f049a2f2a458c059115634d479680b50faa509c3ed8b9b11ca24ec49c85d90e5e227c452885903b6243c7c792f109c21b544dd83e90832292c89c90c92d390b1605a87d5183e02d43ed87d511620164a4f89c517b62cf45bc8bc317e209441f593fb180a024439282c4938b2f6c05a87bf0fb6264e47289ff19aa0efc4fd8de50eba2f0c5f88251260608bc1f5828b0a9637c2458cc1b016a1f5460f8bf1016a1f6c45589930e4a22c4297875d26062f245e08bbd0bfa242c3438f8c916322c44e1c5fd183922c64588a909327) (ReplayFast.packedGroup 6 0x350c16787bf11062eac13983f1008a0d6c3ae88e9216a26ec4e78a8b14fa27b4147824f29223f6c72a833b0a2a25a21a7c15500b202d43ed849d121a49e218cc05902aa10046a188ab016a1f6c7b2935b08f23a3c26b92df1a3e4c640ab83a482ab016410f8155063236fc34a8c1886330c6402c81550b6a087c05a87d518321a5430388fb0ca24c72198c693174d0c6610f87251831055602c821f059e22ac05a87d50fb61efc0aa85a524f21c94add8bdd026230b45e28c2f18561c0493f822f0eba14bc7368a59106637946e190f700de33a42d188b5069e0c6427588052d190556602821f183222ac60e80b50faa0554173d67f183d055605a87d5183e02d43ea82cf12164d6c60d80590f7e0554173821d19ba1bfc1988e4313821d745ed83cd91ca0d6c4df43318cfe1a2c19842e78a5e0dec25d883310b224ec7c786ff058b1a1c7364155859e4d6c60d8c290d0e4b3452c875d068a42d45ed40f58a5e4744721405981ea0b9c0aa8c1b01ea22ac60e80f505ce02d43ed804d00b205540b7870105890b9e07a821f183103d607a8059043e22ac05a87db20de42bc6168bc517e630ac3ae852f276903d602c821f016a1f5461790af043e02d43ea8c2f0e4a01643ed804d02aa05bc07a8be318ba239437e415580b2181c0aa40f5843e02d43ea8c2f00b222ac3ed804d02de0f341624059843e02d43ea80f500b24d6c617405981ea4d6c02c427b8d2a1aea02cc0f50172087c16788ab016a1f6c0988c2d178a2fcc5d58c0719661d7447883ef12160d8403091cb185601642f240f5843e0b3c45580b50faa1f6c3df80f50e4a04c46168bc5185e2fcc5d58bdd27aa32cc3ae88f107e201141ac828b1bba273c7e083b5144a0164481919a81eb087c16788ab016a1f5413d8be317f230bc472934901ea0f3462e8d350df909ee949821f059e22ac05a87db0f7e1d7413d8131185a2f145f98bab17ba301c9ea8cb311e20fc4022890b151109ee05a87d526921d7494987db1a6a173210fc4c905ce02d43ea821f293e09ec30d8131059e22ac3ed84d320de106482d95bb09963f3448792930daa28b445b906101ea4bcc5f144d38992087c13d861b059e02d43ea87db19ea0cfc269929315f63f3436a92e289a702d43ed87d5059e132419f875d0c36087c45587b10dae02d416784c905ce1f6c30d93f1043e22ac3d8890319ea1f54a4f85c8899302d413d87db27b912fe83286aa843f02d413d84010996243c6a1861b11561f543ed84bf0b6a1be487b8ce90b46087c851866b024e19b40098b170bb62294270421f816a0b3c25f85b505ce1f6c30d827b08021f5415983a527e222ac2658fcd20c2521c48786d51a8619fc0988489094e1324419885d1f1e134c844821f0e0a53245f044d3a0c2186c09890bf1265132e41288a91b1a378427144bf9156186c13d84d70802350c17380b50e5a1a7425f84cb02ae056408d8f65280e004c26984c9104a22a46c684e289a709ec2009407016a1f54173943d1a8619fc30d8131059e22ac3ed8b6f09ba13846c688ad115233a448793810bb61b547c792f10a86006c13896912111132e25f827b0802186c45580b50faa1f6c265890f21ee13242d194892145132e13d8d430c361a743c981f7016a22a413d84010c361f6c0268f071bb6138a264c27b0c3622ac488890f21ee132c73c44bf84f6350c05a861b0d3a22ac173905b0faa50f433f840102620b3c3ed804d1066227c4528d171f9a244448786d5097e0c2c42d8f8f25e2408426490a3091213344998f07159a032ca5544c98cfe186c09880fd02b2138424492cf12664b5cb1c44bf86560ca4a03815907c90c2e009811b094e428a173c27b016a1f543ed80592d0e0b9c6fa923d19de219495e42e784f602d43ed830b0832388405a87db04f62e6c455968705ce004c43289390c36135c66e85d1138a4bc440c80592b761bfc3ea942702620b3c9498a250cbe296407a86f4861702d43ed827b173622acb4382e70026219449c861b09ae33742e889c525e220642e580590faa509c16787bf0d3a23ec1dd83e90992513c949891310161b546fd42e780b202d43ea94270fb609ec5cd861b02620b3c455837b095a227c4528859127656ec40c8d17121e4bc40ed92930daa138432f9159083212f425f949284f7186c09882cf115602d43ea82e700b209ec269830b284e2ad437e924919ea206410e837b0a2e20cc42c862725e2292c8ac8d0f2152110e2218c1e86170b9c275830b12763374573430b85ce134c13d80590c360b3c45580b50faa1f6c3df86ff0d3a36fc60f816711de0c2a269c27b05ce016430d82cf016a1f543ed87bf0b4a33d434e881902ce23ec20e909709661bfc49c88330b8109ee1738059016a1f6c13d85a509a60b1437f893b19ba12dc10e427b85ce016430d8131059e22ac05a87d50fb6151437e84072b76206460f88b110364bc4b3f827a916322ac440c91114fe43da13dc27b1835206645580b50faa1d6c7c792d310362164881880084f713ac3df8c1f103220cc49b86ff04f5206630d81310f7e3494acb86ff06ae24ec66e946d23091bf602c82cf115602d43ea87bf058a4a4c37f89371b6a20cc7c792f11836565c60f454585ce016430d8131059e22ac05a87d50f7e49242a295bb284e2ad410e837b106621647c792f10a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x48a37ecbf5218e472c60446f5882231ea308c90f00b23bf22bac00b08590656308804328a652cc005c0431446045400589130d364d340ca85748cdb106c6a34613987e2ecc9d396c08c2318442e044d59276050c26a84b7002517062e08c628c23184430992f10ca2308232fc6511839184697886130c22194657d8fcd094616ac09a40bf86e612cc84b89390bb25abc43d932d064a34fc22c8473017e065a309d39718ca241c6294549977a42645f2443997b60d6421c413b813a358c46f840702763764026443997864264610413b8d32181c309840725ed027637a865f013a181c0988d6303fe183c2f988db19ea1bf42a48c3918a62eec58e8b61173a31ac2d292a9149629446a58ccb146a04eca51865118ba1f0c76983b7238e584440a8c6510164664294891121ee305c9b2845b19d22d1c8588439100d04ee04e86070a9230e46b1860f0cbe1bf46298bbb255235945398c6b0bd6169467a86f50eb21c9409d866d18b904ee0f78c392552294451a8f6b14aa31ac2f58b9d16c22c740ff87c311260b8c48491990dca471c96c8557182e14a44a1813b216248c23dbc3351b4229b2392c09d0a922eec30786070b4a33d461c85f30cbe1bf462992a91aca29cc63585eb0eb207bc3a787070e062e745b08b1d0cda3174420897325b20eda336c5490dea027430385f30ca3361c9f845498be6358c3078607013a197c37e8cf50dea237c2a48c331282194441982bf107a30bc33686d521562b7a336cc2d1206258409885f311b6057c53a8a731502284c3558559100233f49b6880b180e1edc06887bf1b524f945e24651985a240c619894112c2339467a865102be29c46ad8929125e23b4474848917e630bc200826b07bd1946619894112c204c436a8adf15f6301c855890f06b630c44058ed7185e361c33687cd0ebe224c2e1d1bd0f1515263078607013a197c37e8cf50dea170c6268baf1282152436a8adf2156533462545498c1e31342f58941170a2d2458286070be626b45258a511aca343c7b58a730e9e1d64388870f03de13cc5e484170e4a312493587c3107a3b8c96c85491135170e2f9860f0c0e027432f86fd0dea1b5c38285c30ca2359453983010f63250479045c38e0a1b5c481860719ea04c42f988db082e19445258d831ab6279435585590e4a170ca51894118ae1d741db88e9079a202c7e68c108e4b358c67c866515e5170e38286d71206170c8ea83b71252579c4058f708dfb2f9c5d18be117ba2fb438289410d811bd632f809d0c0e04c43078c2918323074365c6d70e0a4a7a336d3d5045e2e845e78bc90cc71c14360465f8cbe0164613465f9e4e0164303859a8ca333d409889ad2926189a133cbb904ce30da2e6c8df11b6432a2e4cba906e32f6c1f88bc284cf2fac2798bd2813b183c303809d04ce172402c837109663e1c21944d7a936325a1b8c607013a0dc430785f31ac6099c60c8bdb0b9a135ca41916b1752307436b912689af306426b8c1e8b9b1724303809d183233d41b8860f183e17cc6b182670ca245aca418881101640dc2e64651984218464838c1c8bb73f2c44944d78eba4a4c09884d68b9b302c36b83b689af135c5f845c9813a309a2e0c90718a10a867dd8c1884cf099c394893a84cf24ec133809d1ac6237c46d86630e56004c49c88f711f64114150841c84cf184c308893b0e561ca433882668a8b21bc438801286e30dc48b644c9a8da14f475a4371813a358c6fc946d06e2107447d8663013a4bf48f68f4b0c1e0dc4303859b0867325ca4d888086e3358c3ec86cb19f10276a5485c10c0e183c6b188df0be6236c1b886ff0cc61cac39488f711f6004c3df83e9082e459c2559687127220cc1929045044602742198c3117662f945fd8359002902765d78c49185a2f845fb809d179110ce098890708662f8c5f38bbd17ae42649498b9b17d510ce483843317e60d642a24433920e04c436b8433074a16543b283590b9110ce5258a551b0627944fb898723263c940ba845925250dc630385c10c1e24dc49d84ad0956004c432916b06e22ff45f98bf7174a2f5c9548a51199610ca1b8c5c1127612b4255801322d624dc43291f5091220cc303860f0be60dc462b8c2f18aa0e945288ccb1da50dc69789293026223c42e68277082e3e3c3a688f9137a26ec5458aa70f7e2a6453e8a4b13da1e6c1b88255099216ec2ed8c4d1da630b22ddc5bb17cd176e09892a318662bf45be8fcb2d722eac67289770abe0fb444b8e551fa113262648c308b9b23c409891b90a8a17243b28bcd1766312c5f283f1255229e466345c991e228944dd8a8b14963c8cae28ba125522f222e0cd430cc637d22d2c9db187115160988c33178a30c4617909917e5150e7b589b089af2ea45ed8c1d183e4aa42fb88f1230d134ea8a8bda89971c147d944c99766312c9548be4874b2ec462493db17c50dc66058c07174e4aa45ec434fa7d253e218cc36b06e24f1c98d42cf8ede4272139c5612695087e61488eb183505563b78ad510d23e0c0f3872f156a3ba42ea8eb4816b54cc7d5894118bd01660aa8d35069e0c6402c81551a8619fc10f82cf115602d43ea8131185a30bc5ee875d180e242c1ad82730b6a30ac477852f236909ce455821f185a0d3c603890b063202d43ed93d517ba1f546178bc516fa2bf4098805902aa) (ReplayFast.packedGroup 6 0x1f4452642fb986604c463582fb176a185c06c868f0f7e1f6462b80250eba23a4626851712064aa42fb86cb1b0625141e6880b18223f3463442fb98660bec62685f70dae31ac481869906fe04c45478a4b1b060f6462b875d11d226ec1e6835706b230445fe9333027631fc89584b122690bee01282fb04d234cc80980128c2f23e420b8c228bcb00f40f944d381e231d21a9c7db082e2bac1a68275011e18c2134c26902b200f4a3f803d008631c4a4794a3032a134c1a9944a89a731a462d87c129b23de48be4353807a31a462d87c1008631c4a6c86ff26ce149455e8f112cd909a66c382688483344c120806f11150a061a9808f063e0a0470e41fd8fb210140fe447f89a62fc223ed47517e9063e304818f0da63f749e843bd8d360c6620d8af285f7183c34c811d1f6905660ac8f2704d300f461342198fb21014673804b03fb467c71582f3048107ce0218c70831f185c00c808d031d06b60ed84dc82c31ff40124159807a010ca2040f991ba01261b78318807b00f402480431851012602c8575007a010ca998113251100f607c80490dda32c402c8575004a010c01e81311c22363417b8d8702321004206826882470f1c4a080792b522f048dd8bd88233138c26d81d9162d03e602486ed19621b5402c8575004a010c01e80f90232384483788f911f63634a16880b05e20bec17b866d0f7e138c26d816102b207d4993812303e6237c0d681fd098e4b14a619017250507f646f84a5226e0dd4644808483e7010c47086150c2e021423e822104d64b12091c1952b760864098875b11ba07f49498e3f0d8a01e44a08c33179e31045f385172b7d046607c8049196215d4012811908fe048c46e955701ed048e0248cb1023211fc02c8575004a03e41de8e230086238477981f3285a048c34c93c70cea1adc95c412380b215d401280491962046423f83bd11c20d5c0918043007a065442d8c19008654cc60285e50bea1bf461045e58bca30fa1dec8df0c2a185c90f82390109048e1b58e8f077a08e4091411980921b5402c8575008600f40ca81191032306461095bb043254cca668c228bcb5334620421998723194635891526ca3b4c3928d7327d5046602c8575004a010c01e819502320f6442d80430de90466a9995c3023223b44388bfa823331942f28c6a81f3010c2ba803d00b2106420d84070826570c71f86990826101c20d841900921bbc02c8575004a010c01e88f72b8638fc30780f9022f03dc3d2914881f3010cae18e3f0c1e01347c880f9023202ec08b40f98086570c71f860f009a086407c811723ce1d642e786748eb3570c71f95330ce64a3c3de41178cee47640b54049822e15d402487591032101c02c8025008600f446d88df0c2a185c042826b07c60f7c08d847d193e130caef90751d3911f629f85f12b05045e3ac80490aea009408b88e106d611f208bc40711ba03dc08b83e30f4e23e223ec0590aea2384021803d1226325c6c6847d19d23e2a40cc407004a183c837869907b2047c63f829b1b2201340b887a5226d1d660218575007a01243ac906f00b200941ec8819184617967059533113e3b4c7e585e5180d227e9a0953314fa356c614887111da393240cc0490eb241bc6104759809215d4012866d0eb11bf69a08e3f026220643af908b0df921c65f994cd17f9216e71f8c65182e245460183610e4b31ac0988f5b0e491d660218e3f0aea00f40988059032a1d647088e0b1016244c4af845b25261b1403c885b128224541e3485b9c162f9c6198bfd179e145c75f4759808601642ba803d0eb21bd6602953318321bd440cce3f0262317c5fe944728ba1d7c08446f58dea30823acc0431c7e15d401e813100b206546328c6b182e2f5448a8c030fa60d84392c90928251bf67268c208deb20dc8694611987231943088c6a8b0707a45e142cf880a2bca024c0590aea009402180490b0600f464b8daf0c2e243c48982fd28f6556c77995c119c61bfc40581951c164d043ad81312a660df42f282cf18d6523466242cf9c1654cc1be85e526820b3c63286119776379c5ea42cfa91a0b3a2f2cc33187233945f982bf1979160e024861700b215d40128043007a04c47088d871b46244c4af8d8d19d21b447c591e711c207f4134d2931bae09a41be807909f313e42bfc941186513e64a0950086fb303c6038ba71822379c5e04269919223b43f841fd88023304696404980b215d40128043007a04c40ca861101ee01247088d871016368c4af8f8b1f2223842f981fd0f7e059c9f888eb0d3a350c94986c500b21134098920283fb01642ba802501ee1844021803d009238446d18f8b11c2185404285f3122636347c8847b1b0e257c79c845b0262065469688f911ee09a471f929307d219fc1698221048a07f47ff85251fea01e41e384f90dfa0df40ba86cf0dfe15fc4ee44f982621794247892117ea160c9c343c798ca2fb463591bb17a90df69498437142227c478a83c706f907f604682c92d51012602c8575008600f40248c9681ef1dc43b980848093184402c8575004a010c01e81fd01ee3e2c02486f5024507f60368da32c4501263088575004a010c01e8f8b0092048e042861509f101262ba80f7004a1844021803d1f161dcc7c895cf0aea0094021803d1f16337c2f987731f220124098819503fa295c9a08f0707d2)) (q (ReplayFast.packedGroup 6 0x6026bcc0251816301c6068d3718221a3436b8c070bee0edc4068c0f10f230243958c049aef34dc60880251816301c6068879181241bc6024d299a5230526bac69b11f935ce1bb8c149a7708a469d8ef69ad73b4c28b8683150a360c7684d5d9aba4bc2116c7cd102e08b486b4d5f89520ff426d47118e2239a26aec04329650d7e1af80d3071934ee46788d311ae222269bc059182934a602c8c109a4b1dc43b995809a2b0d844a589470772502ca244d1183ca4ea2680c6950e5d33f62fe884a8f4f1e9c1358cf9832e238267bc75d01e92d9e5b3862a99df17ac63447b78d221eda0d1c02303451e7e086879e8293238c0a4436591c60d92671c7c31ec533263e09624998f238c6bb416382a2058a32fc0430cbd1c76475871c998b186c77248a5914a31c237ac8e50de902fe02180be9983250487f48918f82224209bc3ef026d024e4738092909723cc4254cb38d0237fa07ac8ef01e906de13b81b6996301649cc40a38e16028a35ac7650d693266a39957a88cf23b42334c8b81da557230bc8e30c2d28f64808a3c9913186c67a4c7d80b21f7a63dc3b127f531d64778c8a821323b40844bb580b237a22a0d38b0a812dfe471910c962f23a47bd429190d20a42581c8df21e52bfe4788d7890931d944244af391e2331a575c8eb28092a3e4718a8e95c323c46884ac38c1e5072384c6810e111c36479870c95830dd46ec4a6591ce2992218c18d08612ade347967295131f04b084a7f9ac6558253cc7a12a1504d609a8afa94c723ac81c4a57a94a386a526c7c122a50c4e47883128c2b18546444a2d86e63402511c36b210d18364348f028853010c2144377a60a00f20cbc60b06ed03b61ba8196810b03b40424189831202120c6c18d01090496092808481c7038c04240e781ce0212072c0e50109064e0c98084817702ec04240bd817a02121bbc60d0109065e1bb80848187030c04240a5814a021200cc019032d067600c819c802f005c0cb49db802e0672094c017025104ae00b812a938b271462949cba91e50dc58149c5989a312441e8f92938731a46388c5b18a22ee4622868b007d26ae49495b529c9264e2f985f71c02302a4c3c0af17690e961d28c2e92d330f43e48bc68e57459c497916b0e560042497d167126e24ec43784ad00212486206939c923f2ea45e183ef17e1243634e83ba916f31143808c5091631c5460d48ad98e230546008c4517a650ac5dc463189c618c426e48ab837a05a22f3d5670bcd22a689b91330109229641e94a328963114a5792b12c05227e1bc8e7490ef16ac26e84db03720bdc03847ad8c9e1c043d6944685231dbc56d829090e311e40438910903323741f1821b248d18c618e938c856703c44af840b26c64c9c64040af815e315c40c8c33004a3134318869929aa31020b8c1f10ea1058e08f8407009a0acc0b1817090b71a6c47b481993461a6c0578f048f5b010c626475988261b120b7c04d1e7a05ba392d15d0e491ce62fe8f8c8e4b2cdc83188008c330d643ae83eb0f8a00ea0d1c6ad0d56068c2748c988b1f2b2c496450587ee11c46578c81121d0fde48986f3195102be634858f0a0a31040578619189a0bb6984803c815f163c3368e0b179e14141fb9447219a30cc28b8c410d0651740988c6b01ee2d545888be7045e308c1768c11120a0d6c36587e321564c1436a8c4d1da23acc5258a510ec21d8c4cd89e5199619748a386ab232602bc83e458f97fa308c634850507ee106447d94470cda2f3c33f88f90f7e42bca2e8c33026231ac07b8c4105da3044482872485db145c7e68afb05da002c40586d517ce31345478d730b1d1c9628b8c1106c2123c365876f21564c1436a8c4d151e292c6ad899b13ca24cc32c86ab106614942ac936b0f791b2e62f803d0ebe35d462643f78a0a31040218c4d0bfa31a43368c23083249b48578b9b11f223ec0988c332b76304498585170e021b5c95f8a4b1336279435585590dfa3f245fe865906c214948ac86cb07ed1bf625489390f5621cc9e595b08deb0d64117861e8da71dbc4348ad51f0605541bd84b50d8e1cbc2e88cfc8d971dbc43491671ce220243da8217231d1b1634d88fa8ce71a6447b4631a13e308a282cd2b0832308a1fbc75f18bd03de6338c6b11d223ac4768c5718822ff407b8151880e047c0a888df1ba6358a0a8c4070d3244ac63f853d079e079c0a888dd0a090f3e43b867282a31a6463f853d2256079c2828cf706ea0ddc0a840f781ee0f3a1ead3ab094e1ee41fb863081ef308c07b8c33176a1a441ea463187ba1ce21eacc6718d623ac62088e918ae23b45fe88ff06d60fec07b8c331192231c45d8e0b1aee11e463443cf98ce31ac4758c41013a2f9c07b8c3311da2ff44748c571192086418040f798d623ac62088e918ae319c07b936711da2ff430386310d8a339c9e340f798d623a462b86310d8a03dc63388eb1882181c34a88ed17fa0f3caef853d0cf20f5447d43cf98d623b45fe88eb1882181c4748c570c621b1463386cb0ce61a5433c86d3079e23ea369cc6b11d631044748c570c621b1430380f711c119ce9e386731bed1b2e07b860703ce004c1958ce702a11b1663388e918ae23ac62086070d2a23b45fe81250cf21eb493093ab184518c663588eb1882319c34a88ed17fa435447e444f83ce113a30bc6d70a2e) (q (ReplayFast.packedGroup 6 0x52a53fcc25119207a45d4804504ee41446118bdb045e0dc446588c7013a1a546f58a310d2617ac53685550a1214945ab8a7f0c9108662e682189bff4ad408a4dfb8a5e1a2c7704de99066223c7fd87bc9bb724dc49c84b51cb93766476807899af335c5794dd7989a261c9548be694ff3a1c04f8a7e9ba71e949fa4a5f9bda5b5c52f4841820e463477545b3908216ca6e2ca81137a57441ac8bfa965f0cacaa040bd91c22cbc14e80bd271e4a526e1d5ef17720fb46dbc8f3258136163ae85171b0a0f32217c42f17460fbc5eb4d7380b230026b5c0d928053556a77891b2b1934de3ec8e04981f246c07b95aa9813246c5ed821f208530163b783731c02430c0cb8e8b059a327caea8013283237da5eccf5514c52f0628493a28e2f17f438b81050cb92e9e2d392c896731a5c6b645bfad0e3ef493785be850b23c41ac828500fd2cae0c88c8e961f23ac7f04af59d6a04941ee87710f792a0e3eb82650f75286e54187ba942f1c8c38f8012942b3c5c6e845ed8b4617b24c9c53b01d925be25284a70025249e1b5961891532b7c55f47e98d561fa4512446d88c60db423683f5093a36641ef81dd08aa0c8410b916912a9077645481dd002d22a6ad381dd00311e364b392d904621e32428d0fd07bd15760548c1286fb21446aa42e98fae4a920c0c831279102a60c0855d17de0ba40a880a90b9a0d7647f8218815302a46038d371152305c2ae818117de0ba40a88bc106fa0d743b78c051ae6264a174c8a9182e34dc60880a9180e04c41748c0912821c2c790892714e922a62ae8bef1a6e30440548c0702620ba40c08d2f1142303c4b79315097645b4454496f9a6e30440548c0702620ba40c08df9115335ac60448a1a5fa2b54254815486bb34dc60887cf128215745f780a9180e04c417481810a2e17ac346862714a2359451a8a7314da0d745d381511811157660280a9180e060428b8d37182204c4174855d114230541bb8c0b0bee189c5288ccb146a43d458789410a4a305c148872b125e2b542e89420914302a44508c068abb02a460388a90aba2286348868311422e9a454c0a9180e17dc6b98c0a8abb02a4603851702620ba431381810aba34dc60880a9180e294466590f51aca29cc51a85170fb22f043df82e90bd63c8453686ff174e24bc60b870b114341bc604455d980a15745d380a9180e34c45ec92511ad22f022aed53718090cc63b788a8815330145958ba706622f641748181182a01641bb8fab1822361c6058d5d181e22845e0804507e253cc472880d169e29f45438de513ca25244fb8aa705160a3c12283370152350c34a8081182e37d425494fb257a176449c40a997b20fc457a8b7516722fbc949824907120e3406a80cd08c2285450d8a171342250c4b785c50aba02a26d0c4a915a92cae8578c0487ef116c1fb433183022cac1988d61877a05ba198c331081a3012198cba716562fbc19888fb0d2a545c60281811a8e2f040228b2b17de0fbc47d86951c7a302473d8d610086302c9808a61133e05340a58c1503d6032c23c8631075d358660885eb05d2305c4a0835d0e1630545388fab1ab640aa595c1811b422cac31d8d90965706041fd90cd1b420dac1d494f71ac21a546bc8daf165535861fd94f706d60ea417c8d61047a006c6bc90410a39368686681811b7e1a546d08d79032e36443254da987f60dac1ef8d1f03c64be26bcc3fb06d609ac6bc4da187f60dac31f83a929ee0be46408c149b230dac6738d8b91c21dc40424d7987be347c694c1e302551606398808485d30ba469444998d363a1a174c499182e160417486d91816362c603842d1829160636d8d788933220c6c58c070daa06040218c0b182a243c489845b25f630242fe87010d0e126434d8ba7180a257c6c38fab17b22f044508c0f07e248b40228b4f11ca29f4543899b129227dc775828b07122fbc12284a92d2112666c58c07182a1b54487891325f630140c088f70fb22f040218c0b181217f41dd8d431f562f649498e3d1aba46ec60742e9980a362c6038c15215e2e9c1bb86d52156303c6c88bc11106228419885eb05d229b42849281181220349e942e9906e302c382894115ea2dd45178a351466356c53b8aa90b0224c43ab910905d223b40f684989b2330146c381809b171b5c6bccc1518160ddc6024d779e922a1a676d38b11c11c6e38d8dc482c71a640b14c998dae47aa606c70519810d96676927e830330340c08365193235dc3e184050086302c3ae89a311f62e9c34a8c090bfa1c049428833127212a46024d77980a32641b28043181606048578f27082e23ec34a8c090e0252647d58c14993334dc5e083650086302c0c08c0d18221f7c47b8db90d363024a2c8ba6956f0fdc91f9306934b142498e43659a6e30541b28c0b085a06021b2cc171206303460a8c11107a1f0447481810e0a25044948acf1ed630147d58957181d06066028025181635e460b8705180e1b5c0c0836517de35dc8308c0d11d217dc3ae84010f86145c6608eb31822088c950808329e502ce38286d70bee1f044a08b17159a293c059862686cb35dc5d38691180d06060128c0b1af2305c8308d770262301c5d38181128234a20c0c3b10e0a3034474875d15ea2ce40c08d371931060634787050dae17dc5668acb15a20d94509923b1ec226948c98ab70e22) (ReplayFast.packedGroup 6 0x2f0c717cb4f1841388e472838d045e2f0a710c03d086522160579501083a30cc68088fa8cbf1f640f4805510661e1c49c848906f624dc01e872f110a197c70dc987189a31045f3892197fa41549804885807a02e444289208cbf1e1c419805506f624dc39787d903d200f470d865f017222160b794a11569197e70d87bf00aa1e1c419893906f624dc0f487950fb21cbc04785af147600f40ca888518962f2432f8bf717c220343af8ab511e61bd48578914910b07a43ec8e1b110a2fec7fc8bbf0ebe185c5f98e1da15e2fc2442c7bf00aa1e1c419893906f624dc0f487950fb21cbc04785af147617f40ca803d1c36175470e8bcd17ca22143ad918f27c639bc8578c20910b239447981e900aa20cc3c389370dfe1efc0ca86f51b8a202c4428a75255a243a70ec8f30bfa1a1c41989370dfe20ec406875f1c3a2ba45b48b2d177a23941ac89bf137646c44e08a7d0a1a1c3432e878b0772042c9084e1d8ebe203447985fd0c2e1bd45ee90af17b5386e3df80550f0e20cc49c837b126e07a43ca87d90e5e023c2d78a3b1242381e4198939091200f47038e1997ca2f346258bfb07d60d643094e07906624e4244803d032a1d7c7038bbd17922e845df88e50bfa0fb41ac8db69c0f20cc1bd89370e5e24e4244803d032a10bc70382990cbe2f6c4728ba917e20d648424e07885e20ec2f586870b5e20cc49c8489126e1bfc05492931c0e23941178b4f14fa2a1454389f713ca10ac7b08949071242ec22d845f12261b547bb8751111a0a3c0228baf12da17f40be86ac9c0f2f845d18bd726023c045af495d9902326c7034921811e02e4902895d156a411c4898911124210347034a3b807a2e045808c3f178e30ec8638bf5101a185c6158a3b175a0fbc60d865101522d0c5ef895f26c625742068c811c0f0bdc08c4b438d2617ac4728b4f150a2a1c21589f714da139c7ed8b42947742bc60d41e990661e1c02a8939126e00f4b4584a91cba07a405790cd1b761f6460e8a3b187e2f1c8638c2b101a185a51dcdbb0fb219c4610888518322f0c3af86168ce317ac5bf8c1883d320cc02a837b2d1624e449b8e5d09521bfc01e87bf03d21f642028f8f11f619fc7038671048a384460f8835189628ec61f4e1198ae313451d8c408ce30dac7628da90ce204ac3bc8f809c0f20cc49c84b3126e5a2c72e80a90dfe00f48e2835b11ca381c62f8c57189a3104a2185fd11de4072703c833127212a46ddcc1f0f3b20d461041e980aa20cc49b837b2d16004c2ea8939096602a472e84a9007a06543ef8eb50f3a065c4c18c211786308c60e8c1b17b607a41ad94c08f3b00f434e8dbf08651e1e3c38c6518d629fc3af880d0fb22f5402a803d18a61efc30b8c391b762eec3ce8e0d1b2136ee34d8d919a8630a23cecc6b0bd62f5441d8839173a2c745b08133008a30a4200830917da2d3c11783f1150a2a1c7b08949051e223419b8b3a86130dac6dd8309094e037a3c3cc6518d629fc3af880d0fb22f5402a803d18a61efc0ca8c031b222234a9986171872134c857905b188e051471f8bbb0d0e1bd402283ef26021d0c52e80b91ed60efc51a80a90f3a0a3c3c3884a9b23300c6328c6b14fe1d7c40687d917aa20ec41c8055007a314c5ce8b1d16c21efc0ca85eb0c2e30e4269905b188e051471f86870dea1d0c0b78bbb2d6e29746a48f6b14ea51f459d44d38bd62f54303869509a62fb45a78a85185210ac8378bbb0d76011434990f889a71a541dd8c2880ab015402184d280ab015463145df8d16165a02acc270bbe51fc3ec87950f7e20cc6288c692bde2f4c7dc883910760a6467780a90c2e30dc8578bb9008a1a4c58b8a751552346c4468d91188a22dc2fe8d7700aa30041f793011df629741df8a35051e1e1c5364d7797a62faca4a8b4f07e235da6c8d0af17a6181c34a83bb1a862faca4a9293085e37ac4e7828e9a3742bc5dc869301522f4c5cc8b5d163251f459d8c450c0e1a541dd8d4329de2faca4a9293085e2d3c6f58a87146227dc53684e71687395428a8d1a96771a4c38081a722752c5e8578bb917a62a046a48b4f17d60eec34a8c4500aa2a7e9808c0080ab103425480551af224f40f292f90a81134e7dc8c6282e7104c34d817309a529fe99c8c5c947717f407a45df98b6177c6344a19807a31c24c1cd912b8123161b988a7118912162428c5a918b182470091331676064c51686d123d2004c5a18f948fff1744404479d8bd61f4c0408a6d1775195e8f08a7488c31e74198853b16350fde3b78f91271601242bd853b0f3a4ae21d3c901106e3d62184c4790c620e9a16fc893113a0b7c1848fd086e31c043858eec848f2c5c7898ee2843f052c0a680d503da09ca0f4c27720a2308c5ed822f17520dc44648b3d15f22de40f4804514fe306c10f868b008630742f58657019a03541fb89cf14620a3c5368e83048e0cdc28a87ff032d0fde11788cb117637941da8b4f071230841fb8c26848f2f6c13b8371045e41440228c230bd6195c06a80cd01961c0434588cb1192231c45d88c5167a2be45bc8a6d1d063bbc28485150c961b546138c8105ae259c4a98a3b12862864703838908b6118454f8b4f057229f44c189e5048e1ab40be89729c0f232446289f313da332c4f28b4f0ace1aaa32bc68b119622ec1c689f313ea28d44ce85550cae)))) (q (q (ReplayFast.packedGroup 6 0x57bc6bb883b10720a6458b888d14ea2aa468d41f383e6314213dc0551b7207a413d82fb0832015420b811310660afc30842fb80aa23e213dc05511f209ec61342898c0e1a547d28ba70c9109ee13d8c2103d2045c089805510660a241fd8411057e1f342698610857f23dc49b893906f637e43348a1a851301540f4828911ee47b434a8e2085130154089827b007a308408b8bed177620343af8f5b0d2636e461c8f9f1ad509ee02a867283d3045c089883314fe24dc49c888504f6045c0f48835022629fc41989390912015447c8043051234c469684171c310a2608b879d03d109ee0f4811700aa23e420c879c83d3015447c81e90832307a0f4c113022e29fc02a883311f219bc5d8804318920fa449c8489126e34c414c8d2d0956105c5fc92931cba2f2c61e93a7244d045e0898055106631ac15f89390912010c5f38117124212a46114117927224dc72e84ab1845044e02a891b07ae045c4c380f718d200f40f4828917fa0c0413d8c41020e1c542fe865d14c2280c08988f91a620fa43a190d11b823044244851e84f7045c48d805509e609ec17d8743057f34c4611427b9236045c6348055007a07a427982bf0bee0a245fe856b182202e413d87428ad702bc1b08c231a625402279c0551b710c0602a8d20851301546968112827b292c4cd8596822f20dc08b8c6282471dc43b98084822f044c41b83d71236015447c8d311a5a361c20c874317f62f3439a811724a20afa08bc0551a5a2fec48d83d71a621d0c1ac88f70cfe23e420c83e91b0e00f40f48db920b630fc30985fd09122dbc09e4055822e246c1448123022642bc02a8735130d015608b83d70512048c02a8113215e00f40f4891b0fb213cc41b8301187e23ac38a868b0ad610043658309016a1d0c47295a88ad730fc857803d027a02e428f84891c310c0602a811702260a24091891b07ae1a5430380b51a860eec5fd874311da239418044f3822e0f5c144812300aa044c857803d03d2246c3ec87bf032a317c07b8bcf0ebe0114382869309e61a543038d4307761aec5fe87430a4a239437a83591b8a202c3f28a2514ce2b347e686ab146240ac3a3855489e7045c1eb891b00aa00f40f482890246044c3ec8bcf0d26011462f875f109a213c07b8b55215e1efc62084f308020c243a188e5045e0fc436580a9216a59444e78a5914fa0a3c38b856a8d97127428f44f39882045c1eb891b00aa00f40f4828902261f645e786930e0a2ff4a158c110172147c3a1848912410a2602a803d022e07a41eb88c10be623242fb85fd057e0a2462f8c3f1282044c180c6950fb241bc6a183bb0d7656a429d87a52a950a2608b8055007a07a42fb82bf0bfa235c46985f307ae246c3ec87bf106e213c4268b5516222e444c38bcf1882011434a82890e8608bc1f88deb139e27ec14581131a862ff47f3824912e90a2608b8055007a07a42fb82bf0bfa310434a83bb022507a662688371895048e08b82bf0512048c0f4830109e62eca180c117057e0a24091805512360c043a180b901520d8446a87bf032a20dc4c38bfd0d221b2a3cbcde51aca20bc3c74301822e0afc144812306b60c0405444f3822e246c1eb87d9179a235414480550f7e065434884f30e8602e4054836117f61b2e1fd8e1708f2044a144c11712360f5c02a803d11da03dc49288eb123a20dc61f8c4b17f6054436087348247045c15f813112360f5c3ec8055007a0654091874303d21b2c62f8b51161a2e346258bcd1766145c34882891bca3594512822d0c5a1d843b180cf1296189c06b86dd12d50a2608b83d70fb22f340f48bb3008a1a4428b8055007a312c62f87bf106606544e78a310aae154c44788870a4a46cc3ad95191bd209141f7828917f6044c11184791d1d1b2e08b82bf026201540ca8837130e1a4428b86ca83d3045c0898117015e20dc02a803d189604cc727894103d1048e08b82bf02620f5c3ec837f04f60c0408b83d70fb2246c0ca81228603015401e83010f0f3f34234876d9b464a42180c113022d09ee057830083d344545bf4117822e1e5c62b8dbb022e2b8c3cb8c3d00aa00f462485fd03d22fe43c38c5510660dec49b872f0b5e509c49c84890dfe1efc0ca865118fa02a48e2929304f6296452e8a61142633545018dc1176242bc79981310dae1fa213dc03d189217f462b8c5510762d345c48b09032a4c045d890af0d0e04c413d8b0b0e1a453436b810b12e632144a3876d2ca226f48ac8a4b2202144cb2090fa8f2f2b8c08b81e900aa20cc3c38939091224dc37f803d0cde31f48e289210f2e20d45008c3f13821e7a63ec03d18fa1044a50895f1a2e268c4ae479f807a312c2fe93168f2f1e1c02a81170cde194405481e9106a2fec1b08ae3187e00f462585fd171a2c345a8883306f624dc39785af284e24e424486ff0f7e06546e08bb3215e1a1c098852f24fe277463a8a5d0f2e33543cf83c89243261c626892118812b8e08b8787106624e449b88859cba12ac337cdbb184509ee5718c2e822f01544198787126e197c72e926d0fb207a408b8f3d0cde3a946b1827b0e53308c5e18c211752379c60c466f8a7619bc3d28cec822f01544198787127224dc32f8e5d24da376c39487d903d20dec9498c97110a388430386950de223ec1f4841d022e3d7c32480cb17b6388c4f98ccb1c7b) (ReplayFast.packedGroup 6 0x52c63582fb29460ddc6c38c5310f23172004cc29187204c433f814b163a2d845ce8bbb18e20ddc02c890918a63e7c2d28c6b02423d6c6c38a8f0bd61f8c8558c5d1496294452a8a4f07321d741db89f90a5214b44f28a3513ee305c759880b102a205c2ab8b471a2e24445f6936508b60364114838b2162051c0a089790d6225ec0044241882e0d343ed8d930cf60ab41078240818f14bc08383ed192a266c6918cb7234237ec0639696933b53fca5883fd04ca0a92227cb59162a321a164c2c9089d25d626f8351242a023c045925492d30dfc2178bbf07da2e824acc3ed282a3a8a492c7a114f2333c368491da23a1cbc36448b1acea243a0c3c7a1037e06ec0c3857b0191223eae495b707c122365e48be12092302a180c01b0eee0c02443c0ed11c11e763ce892890732b5c08a953a8f3b22c460e44f38f422382225c89f11c1052e5ea814b10722eec2258bed185210343e8888718ba1d74279879d145e343c74482451a3e4b846d484a7025615023cec44b17da2f540a5883918522eec4438c5d188e32b43ce4887921a103473d8885910a0482225c83902960dfc22588870e860482443cc711f5630a241cc7431852048441c88859f5631c241cc14b107238fc02688850e8630e4623868718d60484a9994a30bd610641bb90ab18a6416c2d28e33151e31745258d650ede266c5398dcb0ea203f40f58f07037a1bdc6548c9100de16742348479164e4c7a442cc290296221241cc14b219a30a441c88858e860bee61c8c4718d617ac638837705f520e6614814b219a245461c83b10266311c3438bd5163a2d843a18c6b29461f4c2f583771a5a2424629905b0b4a1f7c54786cb149629446b280a91336279451a8a73168e3bd48c991c70ea205f42db817f0a4e07c46e589b3118e250c11395bc8eff1dfc613482f905e41bc3bfc0592a65186612883eb045e18643bf482fa0de309a0a5c95917aa2eec349814b187230a4638805906ee31ac62985a50fa617ac4848a8f1ace29b23d2d1a52159052e0a586951b21052e30386950f4a052c9b3867903ca37b4a28414b8f4a2f543e88bbb18060fbc022882f02964a043788c708f3f1a5468e8de32639052e29286070d2a2eec34985090b4e154c7d28a39146a032c4eb899f14ee052c07e867718521bfc68e8c6b0f3e0482417c6950daa4a047d289d71852347409090ab18e11e963f487a50daa460c94047e98c0e1a549b3867903ca297a3d2cbd50fa22eec60183ef0c0e1a5402286930a4a1d0c63581210bd615545178a39146a343c4cf8a771cfa30a429d851d0c92032c0a580fd0cee1bfc3cfd01b1f56528a3cecc6b0e870164638473581ce191a279cc03188e1a2c27988d30e2f235c03044f3988e300c083852f04a232dc8e98a6111aa280c27940bd87f60dac6bc80bc802f077c00b466986e637fa180c803100e174c2be42c5a002311210fcbd91135075622884b1095e004a0a2c96922a104860908c71187231946358113007a075462e8765043e0c045ea9359188e051482d87c705890c066328c5d0eca00f463581130f922564623814520b60b1629782c4843f31940ea8c5d0eca00f461c8c6b02262eec1808bd50cd2383461483bb043d19a60898c6b007a31943b28bbb06022f54a2c8c5286034d64623814520b646ba10fcbed18ba30e46238e0d0c0e350c60194090c322a2a0eac03d18a630e45ce8b1d16c231946358113032a07543df87d917aa17ac4068c29215e2eec349804506022a645548cfb1eb2225c2b18561065e0cd419b85e517da0fc45a7822f150a2a1c4ce842b1292087c2aa828b01fa14941038101188e38346d84101820a040464345e5881a11e426d84e303b22cfc0fc4301987242bc5dd8bd518d62a046a48b4f17da10341dd83091c1a4c0460141d5985200f40ca8d2d1b0e34c46dc8c0306022fb2090c61b0cd217947cf85a518e21c5ca998d2d180607546c38d3111f22fb41f4841906b204820eacf9f026231746b48c0318ca31ac0ca81d517a91c5e6328c6b0e2b044c91a4669943231943af8c6b101a314c38a866883ab0754a6b80b901511c5630d85a51f3e3194635880d0fb231746ef83b68cd3185c5ea46118d2235aa09fc08f01161cbc09f427ba28e29646b28ed083d324dc22789388227045c419805503d209ec0898611184e010c49b89390912079c397808f0baa0b2455a87bb0ee602e4137866d0cd119be4728bde8cd3306c5d48c1d17b619a4530930117e119a65018dc117e10bce1678d3704ca0bcc34e88dd02b63b12308c83300aa07a4089856b926e24e425c81e711f2004c1e885d50f75044e08b811318510f1e2038d7485e7467c69b8265080a38ac46e83df05e6493217dcb7f18a5045e02a827b022e294c47c411780aa35a402a90e5022d07ce2ea8936822f044c02a8117177634c469682fb1771045e0898055022e2f546988d2d05f62f4a08bce0b04f6045c089805503e60f1c6988bec89e7311c6018e3f2ae9134e46e87730ee202148b743c79066065402182991a6234b405488f717be36245f08bd7286219fc70385fd29de212a0f9c0551a5a0dfc13d8113032a07cc01e82fb18060c0671f814506b20f1a17dce0b04f607a43ca81171066381c9368939187e4dfc41c8a3a83e70dfc0228e0b03d2045c08985eb03e61e544198c6318e2)) (q (ReplayFast.packedGroup 6 0x2d943448365051902565ca85510d3602548f98b688aa32e5402c8b9107962e042a1807300ea014403b804f00a613c47b78b7d004a32645c243cb96f201cc03a805100ee013c02984f11ede2e5404a8b69082e1544a3b87c31afe04c45be85170dae17dc34683cb232915465cc809516d22e542a1805926b20ddc8378b9116fa2e143318b648a872e545cc80591722150c4a08b9c8a8702545b48b95173201645bc841709e223e447d87bf0cfe150c5b6847918fa1cac3588a312c6d150e04a8b69172a2e6402c8b9116f2105c47c807300ea014403b804f00a613c47b7875d0ca22dd447d867f0f7e0ddc5c2854326b21a643958b7d16ca20742fb880d0c21150e485807300ea014403b804f00a613c47b7875d170258dc47785fd08560f32278cb95012a2da43ec8d6916f10e2e46d8550857f0624038428d8e02426a0dac4a91bea24e435c85d92232437c9ec416f88f237844e9412d96ee03b204ac0951729026e1b9934481330dac23c9456812f0dac522409596f22e6404a8b7d013600945c285f700b209dc5cb8b6d0dae04b204acb9900b22e4404a947712820afa04ac07300ea014403b804f00a6026c7b78b9900b22e4413b8095012e2d94a2c8b810d2a0eec5bc40978d3636fc0b7409596da025c5b283f10129025e13b804d00e601d40288077009e014c04d8f6f173201645c887c901321a6c04b86871702181c83781b50c322dc20dac6070d3644b47a281db0369025e039807500a201dc027805301363dbc5cc805917221f2404b8b8125de58da04bd06f16f10256039807500a201dc027805301363dbc5cc805917221f2404a809716ca1a4ca2c8b810d2a4c741469197147203f4a0d42bf80e601d40288077009e014c04d8f6f173201645c8883d0f9245dc5528d5b15523c4454088e904ee1d747718f23048a2dc415f8b6d11ca410c7958b7510163f345bc42bf81724b845ba8489120a24aa146d195134a58da0a7c0d90d22383a096c07300ea014403b804f00a6026c7b7875d0f8a0386346909481372e5404d8b6d0e86014403b805300ea013c039812d103a21041c582bf1721026e146835700a201dc0298075009e01cc096881d04ee026404d836d06d635745b880e1172a104c0b78e7b02622df45c881130fa63cf44068b81112e23cc2fa875f0a8503865ca85a516ca2de4096888302260a349c584e506fe1d0c028807700a601d40278073103a2c8404c8095012e2b7404d8d3107761efc33f880d09e2225c1138aa915022664769814f029a038405389888e870a343a18b6d06d62dc443c83ef16c921e6146874316da0dac5b88b79172a0fa473d8b91025a06541ab805100ee014c03a804f00e6207413b816f02622df43e9906f17021d7c406851711e655a23a1cb9507d2014403b805300ea013c039812d103a23e473d8b910226203443c428d972a04b414682230e8613c4420c7cf0b4913c6028807700a601d40278073103a026404d84f1000a2aa45cc80591722044c40688968e87014403b805300ea013c039812d103a1d7c146822304ee026404d83e91b5a1efc3ea8b910226203443c889716da2aa45408d0d17322df43628b6507de2de41848b70851b0a345ca42bfa2e237f45a7428d80a201dc0298075009e01cc096881d173201645c8880d025a2e6402c811317221d0c5b68879173201645c8812d007a2e143a1828d12822de45ce926d11f210644208b8122da0afc72e8df9013a12b45978cff0cf921062fe8701108121e6028807700a601d40278073025a207404c809b0f7e21e444b4841812a025c47c88f71a5a0fa420c867f16e221045b2428d973201645c8812d0e862db4028807700a601d40278073103a0a3443cd1bd169d1d0e5cc8b9516f211e4afd45a597220e2e02c8b98851b014403b805300ea013c039881d1106044c04c809b101a2262096c12d1731055e7fb81dc825b055c5ca8b7911f23eac1bb8d2d1a620fa420c8b7d170a2dc45b68b6506b204b20abcb951732055c1468b6d07162dc49848b79085b11e47d58d171eca4a440de9276871709dc1f78b6516f211dc6488d16851b1f545c88b9902ae026c1f583f116e22d945bc86cb02a23eac1bb8b8116fa2e144508b7f128200220abc15717321a341468b7c82af1efc13b81571efe275421591950a2e2df45cc828d9f562de20abc7bf013202540ab824507160a320abc7bf02ae0e2e4ea842b0715055e5ca87d517221efc13b84f1085a16941118157075916963df85a514622e64358c911156e244c4058b7d0daa2e3a2d2d38b11be1dbc04a809b232a155428485250f7a141c3f98911173110b65bc847917310e2e8ca851716fa2adc5cc41578446055c3b78099012a025c04d80cb071646542aa85170f0a14945be87bd02de20cc5b288971ab2053a1c5c0cb012a025c5188a391aca267c0a78b6501e204c45be851716d5055e04a809701360dac97083fb1a3e078c1d580fd05f614942aa8a39133e05345b28b7902ae350a1a9c76f0a761ef433a8d110cf10bee3b787bd27520f8a156d28b067109d66288b0f1889052e1b592a6828f08d4ace8f4c8283372401240098012052cae38c288013002461441218a0a10b2004c0091b0e052a004c0090d36012c0a58c29082e04841a68d9306a60ca413a412198522214004c0090d3230a43a18c471872) (q (ReplayFast.packedGroup 6 0x16ce019804f0b6528e6019804f1a2909ce027803304e51ede02780330f6d2886019804f1441068e019804f034501f6019804f00f9286e02793ac9433013c96c471d809e00cc38e4225809e00cc11249b58066013c4da4a018066013c8f149f9809e33220a4c04f006605222adc04f0ab5278e027941e93b7013c76349d780663a024eac04f1fa126ce02780332ba5269602780331cd52626019804f216125ee01991de92f300cc027936e8123013c019809092e700cc02790b88b8b00cc2e2496d809e00cc8f740698066013c0344067809e00cc033450f8066143a4b5c0332119259e0278b8692a7013c8a0430f80660c3a4a7c0331b99252e0278033219d251e019896c928700cc4a749098066251a45ac04f0066440244cc033009e445a442c033129521e60198942908300cc0278c84877300cc02783b8903b013c019897280af00cc02780568e87013c4a9405d809e017239ec04f12d51ac60278ca28ccf013c4b34665809e40fa331c033009e38ea32fc04f19b5196e0278cd286e30dc460d461fac261f1c62a40b38d0202ca30ccc372bde342a180ce8b0b3a0c022d2c1df13b50df61f18d2907bd08de6288bb9186e17dc28b86911d650856613837d183e0dbc612877f042a238402c8043046e16947378f3d25fa1ca22d2cc2500b21dfc1b7821511c2186411b804d0f7e17cc02180b90b4a02a448d820f0446006c3a48173156e4d8c32f8d79123e202c55a8bf10a7e0d843de88750026070c6118c1d178630845d48c1b0ebe0114980810711e60dc452c8ddd14262a5c1268ef50fd63794019804f0ebe498c3c5880f04e5186610a820f00361ee447b91310cca14fa1becc2523f20df22a9c1e122310df66128795047208dc2a9837d184d12ee68f92e1097604aa2a9c36f184a1dfc10a88e10086083c11b8e6f0aa6347c3338dbe8aa71dfc02185a501522fc43ae88f10aa516960ca8293051915c66b98bfc8aa73cf409885f30efe010c2a98adf186e322460083612111154e09885f30f2a1dfc021822300b230649d8839f1222202c705855306c2187a2a9cbf70c2e2efa2a8ce1f13760f2eac28c1286fb01646408913073e4ec21b2cc1318f2319c62c8bd118de2ffc41e8251091e4c421b1c04329410c665f98c0712c23a8a146c28d182900d67de8034806311e49ce8037006100e623c8038855711e423b801c807311dc948403789c60bdc9ce403380662d6201ad6a5002500ce0198b450d0e0aac5b08033168a1c2c01c8033168a0aac5b088eb006a198452e8a35006e0df2155c37d00662d1401a803900862d242fe87010d0e196c52e8a35006f1f3485d4033967a0aac5a68d8706322ca41558b4d006600e459687d1006e19fc34a8b410a2e1e942a98b311462103473d8de516aa3b4c5a892fd07ee33145a440378fa20c6459483bb166202741f89179139e379401b8b35080235fc5a0869101b2417a01bc7d106322ca41f89179139a32544e7822f006e00d41ac9251078a2d044638dea86330aac5a68037006600d40a886991e7a2cd4598835906322cb41f587d122f208bc59e89cf1bba42bc6f288c70ae10aae5ac8365168a0aac4748b6111e22cd42da8b2900862d2446588c706c62cb43e283cb07d20fec598822f22f200544e78b410d2a181c6f543cb86c62cb43e28b59055623a45b0804316920d945a28d7f16821b5c5478d670b490d8e5ac82ab11d22d840218b4906ca2d144788b350b6a232401c92a1080a2d546bf8cf50bd62d0436b89f885572d641e5875d16b20d945a2961f15162a4c6f289490aa21864596836322f20fc459e82ab165118662a8961f1526280c548842b16b216941f484051b6516961b28b4516b200cc01c85a48aa3587c548842b06ca2d145ac803300722cc42a884110b4b35fc47d8b410cfe1cf22a8cb591662587c5458de515260d945a28795165a154459a83fb0a8635fc11185719a1a2d022a8c365168a2d6479e8b291406252401b8033006a0fbc1e2828b06c2088c054900b1679150e79e83fb1afe020a278c46306da47d458f8e5c898b100c560436596b20d941e5c7c106f90d965ac83cb169217f41b28037006a00e43ae8d2123a50f2e5ac8b3d06ee2d721b2cb5906ca0df65aa805916b90d9601c80370f7e23bc7048a9108561a1c85d436386c61e543ef43638eba1efc3ed8b2d22f20fc41178d0d20d90b961b182e4857b1b5c615428d921631420c2c2cd058e06340c2857100e10756045808d03aa1312100c2011036244442b881b0ede20046748d8c8403206c48880591f5630d428b8c590eba206c68b8be90262220c2348c131c2a0d6c0f985f712160af4146820129620d344dd8bd114fa3cfa15ecd8d0b4642aa100c04f00b211a460988831b1a38540f9890b1f5630d42fb881b1a2e2fa41ad858508b631643e185170eba04c43f18b1516b20a3445a8c6f296220cca8989bb11b22a2c53e89e306fa1e643cd94910a52080411890b1057a43a421b428d88f63634234881b10b257946749380827b109c085813c83e7313402c8c4e83d31e7408a93c0812b56ec56f8131188a22dc6008c3711e601de28b827a80eb1f64039c8690ede014e3da81f303d101461b992da8043013c01080331949013e5cc8b950aa2013c2ba8b84809f0f2c5c0854300e601d40288077009e014c2788f6f012a) (ReplayFast.packedGroup 6 0x103461342f9809253ba13ec86b1011045e45d88bd0012528c4944049839a249409888c3117601643d98049167a0e2c6dc866f11ee23e433f83e900960be4405812106ee361c7d5811706de2cec3808281049218fc52c8a5d14c235246f28f6b146a280c93187b90bd63a3444b894104fa0cdc00485550aae2e6c277858901522624320848d038e04340e947b991ca2f9a320c5eb05f918fe1b78b3d260223945d142fd924a23045338aa91dea225c182833711ca2bb41398be4850323945de4121826236e433788f900960be41f48b3d00b210743208d130c7e244c17e8281048a2cec090826885030a04153463f967a04c43748c8116760bdc72342f987d22cf4098890f12221bc43748c811b1a2cec17c82f51c8e10721c5c13110b607321b7c8e517c101260e681310092104c6ba4049923a0e2c20f88e100920e2c0e6891d083e23849c587b306de4c6c27b81310c7e192c1cb88f88c7f0e2c0e6841f11c204c43dc83970c7e23f23dcc1310ab207341c587b9123a107c470938b0f660dbc98d84f70a4a34c4324867f0daa02e40548059124a04c446088bf156e4d8c089880b06e230845d48af9184630745e189730bd601145178554967f1eb46204ae78bd63b7220fc13111ba1dcc3b88085083e04c43259063121d1ee605c81310dd200f436487b90ede1cc4774491d9b0207323dcc6e912391ece1c581cd02621ecc6c089828f6707346968344871704c457381310c0e18240e687b30d360e2c12287b911f234c41f4866f16762cf64728bd69677230c45d88e517c24efc5d14a6f928232f23dcc1310c0e07343d98a6f0d36247c1c5824517e204c43038609118622ec5d48c1d277e306a31dc925183a18ec60d47b391ee073231dce8d0c764c020e6c1cd2ac918ee7b58a5c8c732b9c9f34395826202148d48395075907360e6877302621dc404288db18da18e432591ff26c518e609887730ee2021446e841fa66232021ced2251bde10241cad331047907366368131083e18ec31c81cd1886012411d9242839b31b420f863b0c720dbc61281cd2c46021c35041cd98da04c4612841f06d618ec3278639073a0e549c586f324ea3b2429284f7039918ee9c588df0ab204c4378851b0c96191495c80f10a761a7a31cc41f271631b431c87b90a4a13dc29d81cd98860db460988df162a249409888c1117622f459391f728ce196436a86e91902296452e8d49189e0b5c5098a3514ea3bd4356817d184a34d463385eb039a15543a88a5310e201145e8463998da46a431d83af083e2304612840b081218e231dcc25026203cc038841f072e03c446087b30c732edc1b58bff06da304c5e8804900c62d2c6218b2724da50ac637441f98da04c44708197167a18ec8d483ad26a218e4a38807105e2088412f826b12be107a31dcb3d0c7604c4470860718861824627819718da230c45d86f1167e091412f826b17a22ffc59d864d01e22edc08383ef1f452cee098863716752cfe09888e10c0e182c86c4b3d82622384303860b1aa2065a31dc13111c2181c30581971aa204c431d8c6d167748946124b35a6c604c2598c1311ea63202597d5592c9d2cb6397801329ba24ea594c245227d24964928b292aca016447287cd17cd0d2e3c9891919020d2c08c4b29924a2ca409887cd26b6319a595c6ff0e0a3b0c6274b298f7e01646c08e0a95cf065c303826b071529be3208196924b24943e18c5a924b31b4a7787d10f9a2f4ca528c688c83097c9c144b989722b9a2f7c1310b9f243c48886f11b1915be46088bf0b7a16e47364465856e0ae408043418eee201a175c1931249063e41990eb030f044c885416586e60594009406b8bde20a42d6402b811606440c3801b00d600ac0c7836d1cb2079c6b88e30831f00ac0c3801b032218240c786e9007a447471889250ade4c945378b29269a209c48b418f80d6309a015c1870c1200ac2bd8775223a4cec163955305fa481a0b2c4b11cb101ae0c3801b0322022c304804309422cac1a08e5911ba01ac1b98e312c02173c37486e708ca406417882eb02ca07d40eb818f0cfa136c636841711ea222c98d944482cb12840c8806b1c621b9c80c86412c0101ae1a084a11656061c00d81910c12076c596911d124a15bc325864516524d3c80c806b05d63a1c0b284d8965b076c250819126761b9c80c864185d6484a1a0c4a1030e0644304857b223a40f499d82c72031061e0c881871c621ba4b00889f068247020c3c641113e18240f381e51d32061c88e46418c12227c046920b03ce064422c95f50861061e0c88453238215cc320818700e12ca600d808b0c124cec168911d0c96481c2b7934d03764d3c2434ac191d20f8c1f0824515812c9e621943b0e02010c6274b219dea09ca58ecbd12d962ffa586d5eb0ccd2c2641e8d8f20352bbe004905b0efe56cc5668d491e5a306c5688f61015e56ecac48aef0dae4022577ce4318912b8e5ef85fd17c12b863ae8c2e95bb1d7461e4ac18912031a53fc8790ccd23563e588d494f320743334a5f94be2f4a46ac52f04a2041c34583ef196e474c53088d515dd297e6228bb915c22faa172cc3d18922ec4083868b0081031ea6392e6806700cc172404f809e031a227c04f089d294e0279090820300cc027810085bf013c16f478d809e1e32522c04f168528ee019804f1675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f482d8f79281908e64c3869323e1073e6588059225d018e0319564839b0c144ea419d9ef2132a031c13118da4d8c0318c250812257c159895c80c730940988c6d00c6257c078cab1032d018e5e88c6d00c6313c0248c59162a04c446188bb117a03c446e8c251a6a11e48eb8c67176e067436a8c8105ae073463785ef062e257417885630ac220d41f483f524562ffc609825128122a2c5498a0f152e280c67d8af3078a0ae4246842501fe28e20e6cc6d026234d46338063189e012462c8b15124a156446088bf117622f441e8b2b128224a45668acb159e3c445098f6b1e462af43b486ad0dca2ffc277817513124ee4609419d833a31b2078cf81026231b40788c81033903c65ff8bd118da018c627804918b204c40788c251a6a319c0e68a8b15262a5c50182510262230c45d88bd12be17bc59883170566202c993836d0ac6158441a8bb71efa0fa460982b715e60f1415c81cf01fe113a0e6c04918b209444928559117e22ec0e640f1809231645e88bff04a203c461241cd9e4632844198ada81e304c4636935b01e22edc0318c4f0092249445d895f1f5617bc4ae8ca1072e2a443a489c12602310a0e3c06f2899018e0318c6c8333230445f90e680c704c4b3c95648093018c024956480db1dbc700404980c601241a2406b91ca2f92024c063009253bc3ea87d9026242bc0cc806d11f6350c1f4806b0cde181c91086ba80d72cf4a7785ef101604c48578fab06ee0a043dc88c30c9e18fc0358a5d14c22bec6e786511ed6280c244800901025b02036c1990092018c09894ef06ee0dbc3ea87b90fb219fc47a869500da19bc3d383df07c6122425480fd00122504838419980921f5403194ef02623eac2f78da3215e1f6446e88df033223d403693e71d0e257432589130a3636320ccc13129de42bc7d58d430332530c46f813120c6368c324809f017501aea7781311f56044c14087b90bd601aa0ccc13129de42bc7d5837705021ee444f8fcd16de19444058da3091212840048e871c5a3ebc33793d31c3101b6a7781311f56044c85782810f7223d434a866f0bd601ac7e6846915f62dbc01b84d1023101aea778377026242bc31f8d4914c2280c2178b3d16760dbc3808fab118622ec05485ef10160bf40be810d091a071c4bf406380921564098806d033208e447a87d90faa1a541c581cd00d60db4031841f26c606b62f2895f05ee3202031d38b11ea1f64269869524da018c0d687bd26fe24dc29c8d00835b4e2c3d4887325722cb428d84ad08ea06b449d406b82621a541c584d311c233e480286350c6618dc4af83a9075611d42318e67083e01ac4148869195501ae1a085ad00d640c40a141cd826208e402487d9033201b434a838b0faa47e40988695184e247c0989679156e4d8c40581cc847301b40248559026208e43038dd305864e2c95c8c6d0c7a146cb1642c3826208e4303958711c231b4091839d184908e60cc869f00d9066603681310d3631b403681310d3601240cc823905860b5623c8087122d0b0e098806d0d36309211cc2c30261066609880f1047101b6024813105f218ec03680f103324aac11cc6f1190246a411c82c3a6b61f8211cc40f27dd066631d806d026203c40cb860b26ae32043269063166901b617c8049026201b462186071ba619e40cc836b276e23820ccc04905f201b462181310c0e374c35d863a80db0be43278b4b072a18ec17c806d06da11bc0cc82eb189e244c237836d0c9e04c446088bb117a1b543788c81164e2c2c52c8a130d5a05d422b82c30a41066631d806d08de0db432782f9176e04c446088bd17fe066436a86f10dd232046278b272602296450986ad02ea1e8c29081971b15066631d8f8900db0e5417c85590c7616940368199033b257c612419997fe313c6098bb7184a06644388bd083331b543278131164e230445e930114b2284c356817d1dea29845018c2519020b5c58a88c311760fbc1888273062d01b617c863b0c9e0124098836b0f4e01b43788c8123525acc0cc819d07bd01b603693a12736078c1e9406d8c7615642d2836b009204c43d3806d03320f9c1ef83d301164d5416a864111b6065c11083a3073e08e4326891703824dca320c13111c2349432343d3826204ac97c8197010a191a0ccc63b0ab216941b5804902621e9c036819907a6078c269812b19f106661b5804902621e9c31d83e30c820662036c36b17064e6c03683e68b4b04c437495cc872b0be45db8049026203f40838bff06d61e9c1f1819d87ea30920ccc1310332236c0cb8221073e08e49204199826223843b98771010a0322036c1df0b4a06640ce806d072909f63b7827c85d704c430486e923ba380465d87730ee20baa320c63b0262399c19182d508de48dc92082c388de04c417882c328e202143b88e0085ab399c1b581310c820eb4079868b00e20bc4a388cbb11c21dcc16a468b826201bc378801d05a5190655b93608c7731b417cc2f911f5107e62288c11772512c34588ac8717260c6bc819685f301243ea813107d210341fd8413071602e4b3c8ab726c6202c0e686070d76107c9fa41cd822602a45f881cd0efe2ad459681c31752308c61088c3118222ec60e8af906e2306c980810714b229845098a9714063bd4407831104e507365f88113175218ec6114049839a0124a0882f88717) (ReplayFast.packedGroup 6 0x45ca159c4fd05650e768768f5522e90e0602c8c5085ef07cc62842b38a6e54f209ac059095237d46a1893927323974335832929f503163e9880d018a2d3a040cc4f00b207cc3288fcd15f6002440585ab128204d4244849d17ee23b41598c4b1c9a2b3c7b589c50102361c5e442b395f63f342d58135093a2fdc05c846900b23eac6548823073206e49ce8419097907e695c889e81e30db490d408f811e022c39740cf895221dc1fe8974811307e48a7926d0702033c6308913122216ac63380431b4640b4416929105ae0bdc6819119127212a42518c13079649b41c0914f223224e425494250e5e17540218c4f188617f459389070daa202c1ce808901e20acc9f18bb716962ffc363884b11ba048c598439d920e2c545f49565079a26c44f08a9b0d563bd433186ad0fda05f441d8272870337e4550925883f3033c4898911008607e4255839d07022a847128da316724a421c0cb151226244440580cf03f22c9c6308c590eca1b542518c1318ce20d40218c4f188617f44b98a7d073a20c42d784a90796387c5ff8489120e368c63c929105662fa4ab291ad005a26f4684853113f622d41c089e2873b244c48880cf03f2128c25483cb17fe304c2448c6118b21d940218c4f120e319c5db8da3252225741f4823317a21024ab2839d164e310c5a58cfc873b244448980cf03f212b425484ab00862a8471289111b464a44303867d1c5a0d4609496d71d5507e643b8c6118ce316441a87650086313c0fc8be908160fd42048bb717fe2f443e48f23152227049808c43127224ecb578e5d063e558a0fcc8770b5631846338c59106a1d9440587c11b4620b417b87212a8a2ffc1a881f9082a2f446d28f2a86a35abc681893c819f244c36a891110163eac6548823033e06e40678be9052631e41a884a316261fd449c435198b21d740218c4f186a17dc0988c1312160d4425488310aa245ac1ce435186b6010c627890b0bee137426f839f22fe0ff41a8439f98b21d745ff8e1f0dea024c5e88415176d0e7663b8a7d1496109c4d942939f062b5425196c7029717442ea8290819f010c6278fab186a17dc4898ca9036606f40cf86d51222202c6338293029636ac8b380cf18b21dbc438886925fa3e0c9bf86c71cde1cc2067c3cb17fe30d409887950eba1f044788551236229f452585110a32342411183af0816102471b8bb717a218ac0678068872b16749898938868306f424083a884af0ee469e825686673bd48a1833286133634a1c42c38a5e1ad214fc2b7056a09ca0e9c7ad1c2104ae02c83fb0132179414f830881eb041c6a485df1839018e45f88bb19aa508a030d3c3232d015e3498a6d145e356c4e54049924a04c4024806303a60b0c02b94ef18020fec0308d7f17721a4ca7783fb18b6230445f8c450256512c07a82451a3e36a41be867b0a8104ae5dc869329de04c402192a1068204ac12284bb032d01860e982c317721a4ca7780571802018c1fd8049124a018402183950682091404b8c26872b074c03194ef00ae30041fd8d7f02610186634869300c2316a0e6cf111ed63b8c17181cd24650df61ba837c8683230445f8c5b188a22dc07a412b86d60fec09888e12b822064095808514f64be2095c12b0436403a182d337232d015e0e994ef00ae074c61342fd8b4e0bae8c187e880c304c447d86951149015e17583b10586074c0318049026222ec45e840d18d2316c5dc869300ae0024a5188a50d2a01845cf87230dfe2c2436a8fa5250237b48cb406180920bac0e984852946018c0048c690bd60b0c5dc8b1918b6018449288bb117a3144a1b89cb16122b34567858b0db63c447b58a4d24660b8c4ea405783a60b0c5dc869305d631a42f5804918b6018c4928131118222fc45d804318a235fc62295f9116e041c98091d322ae3a9c2b78e6d1a92095427485890ace20cc52182991272015c054848903da05f44bf42eb80c2074c03194ef0cf62f4a030c2c303a6018c0248131118622fc5dc8c2718b601846228de329dd0b0e03181d329de1d6409841d38262074c55b813103a63eac1a241d380c6016402482c305fa32c424481d30262230c34d8d41134602bc36290cd00d60a041f48b3d05d608ce66b940883a7074c024806305860bf40e78cb1007a01640898925046602e4a178dbf00c619fc089804918360dc460f8925033108ce1b7866f0e02239446088bf04662e8a0e9c04900c60b0c17e81cf0b5e32c4244803d00b2044c4928131118222fc45e85ef215e19440d684a9101602a43dc806b06de19bc59e85630abe1c0431f8a5914c237945098a9724c63bd440787ed0cce0adc15c88e5103a26245d1810d03da074a17ec06300b20124098935928d50be69a3890e8587018c02c813105861a5417c83bb01724d6401e8049124a308ca998009022622ec45e82fd19aa2b3c731892885fb22ec60f81310d2a181c08988bf0f321e6c29282451ada19e40f2873309864b84b1d8c2085f3018c09882c30d2a4d64004803d00b2044c0248925117e22ec45e87b906de0a044a087052bce2b3478883451a862cf479182eb91ca2f8a161c063007a416c00480590226249409888bb058617bc40581ad0f7201ac4a08f791d9906b685781ac8587018c01e905b001201640898049124a230445e9533281a2b3478882390586203476042c3924a)) (q (ReplayFast.packedGroup 6 0x29744068043001e1b6436d86d50f9a2ee43498b190092158c2b086a50d521a9c1018a851bca10ac5538a6d112e1424197833706064a041398c4503861c3460084a90802253472f4203901a1d7c58c8b4f20461e2c5f585090446080c034840f081a4a040548c4510960adc1b48101180216c44b842db901a1d7c021800f0db61b543e68bb90d262c646658f6b146a2a6c5a78e8d112e29b467d8f5917d61cec19783370606142402486a7081e103413992810152070c622884b180212a472f836b01bd025e62d83d318d20c145dc8411032a318c089947f2bde132c6658a9b19f63d6461380491b0e1f343498043001e2c64811878b0a2a143416d8203292a34c4207840d015235fc4c488b7188a130c2fe8a6710962c5c60087ab012d132e62d84110226318c0ca83d3060a2ee43498cef18d2010c0078a5d14d229dc6138d87099621cc43a96ab09a222dc6228751260207ac60084011cbe134e8c584dc89a321d46dc8e5d0f524d9a265cc5b1b0e2f4c3e68043001e2c6414c8b1701522a6467d8f5905720ad42af85630ac22624261864f0d2a35fc1dd83e9148a2faa261c8b7148e311225ed26d127224dc2548e5d18024c04622441187a60c145dc8043001e21a40a58a5d184e1cac14c8c4511422a7a0a5c07517a6011463487cd0d2633bc1df8a350aaa149473882450516052c613428b97a62faca4a83f105150f4e63483050f9a2ee43498cef008604c456f8c3722aa145c5288ccb146a3b4c5368c6300ea2f4a182cc690086309c857813115be30dc346830518b645545288ccb146a3b4c8e38c630a4a24bc4348ad505321044b5543058086309c8578c3718d241bc45b91651889047608e82890eea1ddc073411d823a1c941828544823b010c1e9928100de16748d588012afa21bc72e8013023a341225dc08b096e3962255cd070ccd120608a8480894310342698f2e89034794754447593b221020d8c1b103b910a606980db14fd109e01286091af90e061b78c3c831f0dbc5e34153a51a054c3aa818e86df1c2c38080090086003a17bc4d520b5066e25686b8819f145433340818a6e3cd201bc6f119021ba49a6819b0f45003e60e81f318a20e0417b800f1792020420f8be106de3eac855872b22ce30b436a8f2d006e326c23d8d8d19d24e0421480e0806f07cc1b7892f0dfe1cac61d8c5121561b547d58c2d001e0e0420f8be112224a4441181b9019e00dc5fb841914810dbe0078bc903e60e04628841f17c208bc1b78081015231340ca8c4b02262d3c53e8a871a1e2a5464a89f719f6109c8578baf07e23aec22d84251222244c4ae840117ee50246e08c49187649b472e8e28884f31441c08c2d084e116c216c76d1221109e1c08c4d001e07cc628841f17c22f246258b4f150e27dc04080a906b608bc1b7838914ca0fa41f58baf11f22fdc09a8d2f0df9107e68b81ad05be0d8a0a5c92f1a620eec20787df15aa12b40a58d0088231744148440f881a36ac8fa84f10aa60a620abc4011b3212740ab93b885ef003c3e88bc883e70bdc0f98c50875f210c42041f3910607cc6168009001e2f2460e8fab1896044c40683af07761a549e98c3a875f00244a0800f179203145f0425786e602e43b78c0519f2208c13582cd25c907ce0048c510c36003c12b81f3183a0b7e02c840d08f200c498381b9252107ce0f9894100b21c54625429ba006375212bcc5111c6002412b8bf711da003c0f98941111a020460e425798a2095c16f83af20de0a6a1d7c3fb183a04ac47c42df84ae2f8430d800f17921e945d7906f02c5095e4718009001e2f2461d905b11d6145c3e88c5103e6250478487271892312c12b888d0d96307212bc42d1839003e0078c1c80ab173467381fc809f23ac6ad899b12623f148a3400f98a201640f9800f185a095c36a8277160a105c47c8afb2156351c3df80a9032a312c02a8f8f1da6203453e8de5152a2a9c3f58cfb0b160adc15a85eb0dc6275444b400f801e268c5d7400f84ae003c36a8c1d12be3142007c3af1892003c20292a11afe313461d8f090012013c60e8c511f5632c2027c4a91839003e1b78be1075e31243e1875d0d2604cc12b86d504ee2c145fb88f1070231342f580611876013c53e8aa513da26545178a890b263da4284850d001e032c06680d50c96199c0cb81ff10f1003e1f68359001e0e343a581ef0f0a0b7a1d7cd871839018694080611f49095e20787d91892095c6168381189a1f344d18baf075e2f8460e84171afe30ec2978f09001231447d58cb10ca2312c09a84891f5a2fdc5ad9328881f23e420b8c1c87a7181c34a928116ae1bea1d7c257185a10446a388f90cf6314455b8c7d1839095e6288257175e07cc33691fb081e312212bc25717c236bc12b8be118a207cc624875d07a600244a0883d075e3e9a1e9c25717c20f4c37f8c5100b2360460e892f18f90f4e6248c5103e60f4c207ce3318750f4e62483d314ea314402c81f304ae2f847908c1d128234c4004872b18f90f4e62881f304ae2f844718a810a2e33ac1d7c80b1a2e30721d1d30d1255095e3488c1d18a203642a38a5119963c9c6268ed318961f3420b8d6514e628d45258d0f1ab6145c09988e30c3609dc47d8d870d3a0204624872b238e02a43ae80090a5a1e3c4a0871111d220f4771822922ea323412b439f892a) (ReplayFast.packedGroup 6 0x23b4677944b1ba20e745668ad11502293c5198d491ec208b484185570e1a069c01040cf95be0b6c066ccb5151d015e6008bb900ae309a063c845049a119a02bd5c700ad01b604b802b107230dc0988c5b004a1d740f985f72311015e0158c3707762f4c9288bea8057031c207802b00ae01b40308c2705fa1e7a063c02b180201b462d875d012e523c2078bb9188a03345e9871711a900ae04b8c7100ae01b4015840f17721a4c063402b832a51e41c98373118a00ac30488a70dd64cec42e91331fde0b1c0c98805145a15e400940c780da316c04b948f00ae103c5dc8c711632309c9508d431a5a10045e986950f7e57e437c8c45289601144b68995145e3a0c0d480c714ba33541278e09048a092c1be810114362fac68f8da90a81031e04b8c7116322f4c622840f177201b462d896d139a523c32c82750cc2180407e810521461994244828b018e109ca6c406d819a2f4c3e8806c819b015c051cf27184d01b602b87d5221e015c3ea8c271a622fac117835911ca103c5dc83ef012e31c447680570faa2c6468e8db90cfe311402281071bba3a54122824901aa456c0ca8c632bde01b454388d90f1e25dc4eb80ce80db2ee4622810706b20dfc1f783b1133e25244fb8a03029a0a3c1c48e452a8d015e04b94a300ae01b405187d91b71028e613806d1a8a01b402b840f0c0e1a54051840d1b7a374c3038d6d0cf2079409440a397a6103c5dc8c0107de025c63888ed00da31a488d86070d2a015c5f594ef292a53ac1ac80a3005603343f486790dce37b47d240cd97721a4c30385250a764f84aa58a310eb637aa051cbeb06b253bc04b8c7111da53aca4a8bd3081e2ee41f7806d0d26181c34a8057014603f433c86770a7614f439984c12bba552c3b78430814731a488d8bd300da181c34a840f1772025c0228cef1d2a50dc0658fa50c921b542848657203501b602b806d17a6361c613408598021f6404b8c71015254ec5998dd120e2028c5668c510a4a3c5413492eb0ede4aba036cc2704ee025ca258c4500ae103c5dc8c7100da20cc0c3876f010a18240668c0107de041c0e68c150056112c2bd8b3710120b2c30a41cd942a4342066c66907163552042c057012e31c4622944b00da061c3b78c69108621144198277081e2ee434488eb163207cc39680cd18021004677811704ea2c2c29280fd1d6a36640cb8d55126a249c04285770ad253f208bc7cf14ba35247b58a751476205c8b140cd988a025c0f985fd15ae1dbc13b840f17721a24a258c7111d62c641d883ef020e4c04456907114b2122424b83b5209e21040cb8cf91e5e0d5c5f594ef292a28941c680cd061d01b62078bb90d12025c638806d1802041c08b81f315ae010208bc40f177201b4600810707de1a2404b8c7111d62c6408b8acd1e2a3524330865d0ca6235c30085ff049a09247f389090a56210208bc60900da300463487cf04ee103c5dc8689012e31c4475805707363744494811718c6305446688cf0ede00ac77584a1089629645f594951bca52443c585091016430c30a406d98d21f3c2078bb90d12025c63888eb00ae2c6467781cd0c12087c1cd892918c601b4a3c421f99de31a43e78bb9159a2b3c5198f6b14da4f8474685090a4a51fc58d8330839b1a240f98ad714c617f410f8e9b15a20cdc19a8f611475015e0e68bd3012e12f456b8c5b291e31a42078bb918e2270c677943700ad073613b8097097a2b5c0f98c6918b61f04242948f081e2ee46388b1919de50dc4e58b09159a2b3c36d86d9039912f662d80971ece1a5425e94e31e0912f604b8c5b1ece1a542078bb90d2631a42f58c7100c21b5437387e90a4a2af45488f610e9e1bfc5cf4411a25631fc37f85252cd224a2207d0af184d0f4e5dc8c0117d60fb44f88f1520ae480482c4305812e20e461b8c71291e316c0128adf286e330216dcc3715be50dc79040578fa6015c5e08b08851b2a2c7a8420f864246da0a5c20f04e1025e0a58c450d0e010c00785fd116e025c14682db0cf60c1462d95552bf21f0c3ae88f925422984736841b140620cc4f79546860b025c16d867b17d653bc021800f029631142fe8d9700ea12240ca92a10cda30041ac8dc285b70a3404b8c2705b63d2c6cb8e7b2d56133c64e42db9a62052c62d88f91a5a106452f8c00851b052c62286870086003c2fe88b7012e1efc3ed87d517a6316c3ae95f919ee39b41288833180248f4613412982525b5c2a0414b984e16fc04bc043001e0c145dc8693012e1e54613814b0e5651fc1018adf186e17dc1db42039afe49cc6dc414b984e052c18280970eba31a43e68bb90d26010c0078b19116e3114afc85fd250a49fc67b8833107e256c52c8a5d053212a45098a35015230047b48f9d0a1a0124359817d02fe196a0a5c3051772025c63487cd0eba309c021828d0b82233c39584a3116e31144ad9284812f010c62d80970b820a344348299184d025e04b8c5b07a60c146138bb90086003c1018c6310d2052c52e84bc84072ee46c38bd3008a010c00786d90db631a43e68cef16321f8c4068113040633ec54c8a9714662c5c553887310ea134444b8013188a0cdc19a82da840720345dc8d8717a60114021800f0db21b6c3e68b1904063d6454c8a9714662c5c553887310ea134444b8013188a0cdc18182db83863bbc53c420385b6))) (q (q (ReplayFast.packedGroup 6 0x525c6fa428d887a3372145c4b7096a004c432881b19ba1744402843f122109ee7de8fbf00263974b3d4275804231b2133cbc900862f52130c043189230bc13086d707024bfa130d1fb0d323c12126c359062109062af86dd0d5508de20a8ca6843f34e4587421d910a28fa10ac7730ee203948b741fd8a2e1f44811415382a6292a0f9c22f16a5005e00b8456839b2ad4870821c839727948c940678d020fac1ac8c750eba3c2c1178a25136223644dd91590a66273c52c8a8b199627dc52585190e1a0d7cb2080668377483c9f6418da70a39720b0c87310ea4f1425c80131bee414c6b18af7132619f20acc4b9099214f46b18af50cf9055e2e6815106b9054e6ad89e5125a24a418a86ab0d5a072c2de8a2081c31f4407041298012003ca078dd6820b356c4f2895081bb0a642009097013636642ec918081af23c443140d199ea2eac42a86d710c5033e3ef88a1192d03063df89c91c15002e005846902ad02f63e68ac881472fec5d28ea717f1025e4728c3f18822f1c1178b07169d025634885f702622bb45f28d89202a16ec564940314fa0da406b8a9513761fac3f683670ac6157c15a8a7e810b17dc30840839842308c5f88c1f17860d84119406d8d0a50ac2ad40578eba3c6a027c18d08a500ae4198d27022500860108057010616d4036804f005630dc28b8131012e31c462282c511d61a0c56f8abf04f6316c29294f0810700ac04b804f014607ca02bc06d005630dc04b804f03e617dc0108517107204c46388bb900961a4402b8beb04ce03643168a4b1a1e020ca478c5b1b0a305404282451dc631a41208c26810b101404d8c2681074b6c1ba81fc80af00ac04b804f03e6008405e802107f600ac61b8bb90d22025c02781f30bee145c0988c7118b61d743e187971516020c02b8e77048a3b8c33d8c6880af013c0158c5b0f861d7402b4083809e00ac62d80210f860fec3ae8057010501b60158c37012e013c0f985f70042145c0988c7118c657bc0368c1506e602545e987d1010a316c0678bb904ce1a441fd846d0f2e03040418acb08d64b7c11e96a3042a3b3a067c02b186e57bc04b804f03e602545e987d1010a316c63894d917163114010806d182a492c0b14085812a00ac61b8097009e07cc2fb8021010a099c06781511889033e0158c370d0602545e987d12bde025c02781f30bee2fac56f9094812b00840368c1506e610140428095059e17349bb8cdf224207f204ac085004210140368c1506e657bc04b804f03e600ac41c8c3718e2316ca6c87c31716311409d80950d32047c89586ff1581025662d87c3012e31c4a6c948f010a2fac01084052bde00ac61b804f03e617dc28b81311772012c34880d90c2218b4a3f8a4b14a21f6c6878ccb25ce48041304085804201b460a804f08da309a036d5ef009e00ac61b809718e202145e9806d188a0b1404a8daf18b653643e194ca817b4fcc0514095805630dc0368c450d06025c63888eb009e57bc0f985f70a2e20e40988beb06b604a2036c08517a6108c0158c37012e013c0f985f7004204c4638809517d604ec1ad806d02a21a6463f948f18b653643a685250f860a32036c021005630dc28b809717720d7434880d9291e01b204ac021010a2f4c02795ef005623fc62d87c3012a02f402bc22300ad02f61b584052a423a3c0dd829d2c864a547554095812e013c0f9802b26e2028a042c02104ee1f440428223292a0dac1fd83ab019602546228543012a3114af7802b186e025c02781f30bee008428b93f302a251fc5dc869112890256af78c63005630dc04b804f03e617dc0108c710d060b0ca018c5b27e651fa042c7d1012e013c01581f3026218645428d83186e2b7c547405795be08da027c02b004a025c0108161009e04540548c710b36101c0a88c4511d64b7473d94a2809f00841fd836b005600949f98097107230dc63894a3293a4b6c3b783f709e6311405e826b11d60f7c68f8489023632cc29282fa804300ac61b8517012e20e46388c0100ae19fc0278bd3010a1a64622952b012a009408a80a9019e295c63494a31d360082067cc010056025408a80a9004a0214027809718e223b496e8c272946106473d409580ae021404b8699289600aca958c45009e2f4c3e88c71180223b441c8c3703e62b7c04a8abf0a4a316c0518a570faa2faca4a903506b20412042c02b186e30040278bd3177249445f58057012e31c434e8085004a0fdc52b91fc810b00ac61b8c01009e2f4c5dc925117d61f4402b867f0a2e04c404b8c7103e6309c56f840d151e29446658a3514da33bc52b8c5b04c2338c11189551829013e0158097009e012c04281f3184e0904051c0cf18d10216015804f00ae1a7404287d9009605645618d332026004c50b8c27005605643b788e1012e31c408a8b3301521f6460088ed186e3c9c20b94a309024e2c1e98acd191a20cc068825f02a655c2042c02b184e0c147938c68809f015c0158c37012e1a64622944b009e316c01288a8809f015c04b8699289600aca958c45026619fc6008c370a2e04c46388b190fb2028c63494a319de1f34a4e8b7f0ede314408a80a916660214084804f021629f45258a7112f618b484181a7130a1e3406e412995be4562082c1312bde45ec30c40cfa946033c61b405780ae427c6134021988a1a0c63487d118e2) (ReplayFast.packedGroup 6 0x59c47d811b15aa0024178890305f6078c41987ab1d3e010217dcff32521078e9a68caf19d2200208dc1151e5a003c24484b1095e12cc1e8801300120bc482d886b1d96392456685251a924492061d5bb0ede0dcc06184ff0a06078c08d82fb27520f74400888f104253f20f1c0fd1206059c5c192f90082078c4198453195e200221fc05907561f7a0fecdd7186506264748c0c82c71dd43fc818908ad057e0af81fd0881057e1d5800b02c602e402c8115001e065421f80bf00120bc4a4387052bce2b345688a4f1ec20e74094c009001e1c1467a812902bd10fe005843e888302e409d8e010756002c0b1811506e632ec7308775024a244487b847319d203ec0648441088e0f9c922880483fb02e409d8e0100b204541b9880b03fa326c21692910ff2470a0fec8b1001607f421fd1ed084e30620fec059022606541d58e0b0016045400781310862307c00482f111d21c14af38acd1ef22a046198bcf03fa317a1d5c11500420e643fe843111620eaa21ec0b9027638047308775024a56b46454431916202fa1d5c05902260bc40078009086230cc6188c2f1f960eaa218c009001e1c1402c811305e202e448183ef0dae23a44948acd15a2293c7b08128884f008402c811305e2002c869440f8dae2a3a1f7c7050dae008402c92fe85e3002c3bf41d58d0e1f1c0cc401780b2044c0ca803d06e6245c4058017055e1fb430f8c5e802f005c22840c18036182c67c84fb0c8a12643254019817e00f41b9800b01823204379803708e233e4488877905e2115c0ea8018818300f405f905b287a01640ca8393001654ccaf380c10226243c4058f7904ad02fe02c80be84af0164611405180a2095a1e9c113072654cc5318c1a87830e4c02c86d515f654cc458890f1226044c40592fb078200c40608c2318363de453143c18d46044c1c989032a6623b43ce8acf1ed654cc6e38c2287571f040ce439d8dae30621c9c00918dd0de62b1855f14fd0dd6372866686d30dac1f18e51248d0d763bb8d56843b08742b2427f922e09fc1638c80851721641458938828749b40a194ba864b1dbc1328fd312de3cc400f80ed024e4ea49de431588d2128c49d89392232340c4518fcc862311a425191f5127232fc88c4181a2d6459c0c0430588c60db41d683a9081208f201ac0352d0e397201ad21d0069037e1b583f51446367c26c812701bd0c0e23c8fd485b70fd41b583de806f1bcc01b42bf83c212ea14ac4a90e82079414e400f801e313a0c2c32b03ce1764009417985960b1c0c280130ada05e415f40e9893e03a20ebc3f506d625bc26c80df03ae249a0d8c373064a0ca4516845103620f9a148c93b19ba12e2109c3792cbd076640388030426174c86f4153869a136c4e992a503b22182051cbff006300c46004039956a073a018c05917fa0a44601804317ee054c0188bf901462efc01c8ba50fbe51646dc8bf48523054c600805917fa0a5434a8290852b2fc40188c0100b22ff448d829517ee51bc5668a8102a6028c5df8fab07762fec5a78bd6852b30040a986e9180201645fe8153006200e4030829082a72fcc6008059006200945fb85f7014600e43ef87f11a622fc2018cbf11ae600c45fe831101462efc01c8ba502a6378c5f98de718022fec1bb82de82a7028c5df8039174a2f5c3d282db17e500c65f880310ae2054c18288831802010c051841f05b5054e0188c01060638fc23e803917e60a545f8837717ee167c4868c03120604c4051803900f2054c2ca43039802300c2b8829191062fd40518bbf17e23eac5fd8ff927a500c62b88bf10522028c44189411802300c256893b03b60c0c206803086072504601829118022fc49bf886917f620cc3288bef06ee0f045fb847d0386028c5df803915e22f5c21782c592161f3c3af880d11ca2d3c53e8a871bca2a544f2897313ee2a9c67d8f591dea1d1c7ed8897060609ca148c0a3177e00e45788d7317fa0b145f88c01062a0ddc23e83c117ee25046018b2d0ca2050c2e88bef0baa0a445fd81131ff2107c3af8bd7085e2cf41178b4f14fa2a1c4b989f70daa369c75d4315858a2fc46b98bfd062349c44a08c02858b35cc5fe8039174a2fc41628bf318020ddc5fb831124e2300c9eb86c086230b14182cbf100720c144868bd6860b2fd41628bf308fa00e45d28bf118020ddc2cf8d7317fa1fbc77842c597e235cc16282db97ae2ff40518bbf18023eac5fd811301890b165f88d7317fa028c5df8de317ea30047d5837717f63fe420f93d3180508b658182c48147028c6c38bf081472fc4116847d18020ddc1e080a2845b08b434a95c6814708b49ac8bf500b22ff401c8fab014508b65f88bf300722e9434780250b3e300402c8bf70bee2fe420b88fb11f208b434e83b70e563fe2116c7db17fa2fe460183111e124d645fa40399c3a2bc40988bf3180201645fe830511f623e433f86990f7e11f45fa82950a2e45945fc866d177e0b6c4a08bf118060ddc01c865117ee167c9fc8bd717de292c528822f212a242c4f28ccb241a1d8c356822d1e9e262216dcbf3180201645fe85eb17ea2dfc007803d05b64c245eb431198062fcc600805917fa2fe4012949f17ee167c9eb890319810c1620c8bf085b704c40218115180638fc8218bee858b15ec3b78ea915b23ba427b85e700250b0e1b58cba853b)) (q (ReplayFast.packedGroup 6 0x25044968acd15a2293c7b08128805f324445881b3195e016400588df01021fd422a832b002200bc09c808d0bb2175c0b641398fe6227c00b81dd10fd00be00b8115001e020464888b1036632bc3fa84550022002419584890fe6227c272835703720e64411805920b600bc43595bb01d21dfc0ec821f0a4a046a017c11520b63cb40078009120620cc05c80590262002c018942703f621fc9ce84190b5e4b3c49983e928522b74b5a8acd222625e4017401190de0042040c89f09ca0d5c64888b1002e0e640b28caf02c602e402c81150016020409c821303f624e449b84490ffe0042109c89f16de11240748577101107ee3bf80dc8273020444f800b02ca32bc00b88b1073232440d9813902c602e402c81150f7a13f440482cb0892147c49c877f0165020644f800b02ca32bc00b88b1073232440d9813902c6376c9de80808273083c9f684548103227c00b88b1073205946578c9102c602e402c800b2762020427e87df101223dc2248699199a1072040c35711be016400b8115001602040fd854d199a1dfc09c41fb91be1ccc0b64081802e227c46f8165195e32440b18f190101077629d81d99e324ae20b1c8dd02c504e600780090e0a003c481803111da56cc5668c19001e240c47681310bee26f43ae86d725fd02ce2728009001e04c4018905b027203741ac8bdd17be2f8c0598be68273068429295bb043e2c3c52e8c19146a472206ed05b1e5a003c0048903006223b457795b3285211fc5668a4f13323c546a483a515ca306c06e865d0272197a0d0d18f0f6905b633a867d0d3238b20b2c165195e324443e81b31161059600b8115059a0c0448740dd878a338460d40c38b562ab205fc5fd2aa21972008c4b7096a0042028c059004100de7d5802080571a54a2840198172008200bc5050041002e015800b002e23143748020802f002c006c03d0041002e010800b09660034803802b0a0a02fa006c00b096600ac1b98017006e006449c9097190214142ec82bf08e23d1c00680be803300ac01b8197002e002c25980dd06e6071c02881bf00324b8467981dd08b20c841388cbb1cb1014625983731a7e380c0d981dd07ce0c841388cbb05a100de00b802b06e600dc0104019837e121a00bc00b004212cc0158939212e10c428284d110e6446495e8df72649002e010802b003202e40738017001e016402882f10016068406140eb832e1a6c39a40e7877a086200bc02100561bcc36a81a120b6016400c805102260dcc00b8cf90ee20bc4005800f0012240c60d85fd14c62b2c50986ad02ea05940fd80eb080e5834073869b02d903ae01080590172002c178802b0032014408981a11836320416b86d50012003c21181d90b9203aa0d0c02100560dcc00b8cf900321dc402881970d2a06820ecc021001600ac00c805117520dcc00b8cf90ee2065c33f8689183606860928d050cf24c9489a40eb8e0a17f44818a6315a2278435586ad1ec22b344cc804115ca1d4c3a781a12166161c4d086668033008401580eb0d2a141400c802a81d7538401080170056065c178800b01720164007800912060dcc11f87df078e1724109901103b210f464086470196441c0759581145a00745b9845b09124d0c56689f117b60e1c5e1421380560dcc67c80b90ef213ec98e801883b311c441182c705fe2cbc1aa401780560dcc010803705e2002c02c800f002e0144aee86070b9a030e61180591c16424c061401783b200ac010801726b21014866837c802f00840058009001e1c1460f81d900420bc400580b900b2003c004890311d2085c56580171bca3ce41098bc3184638bc5ed42138eee084a00bcacf1ed62b2c54b802b06e600dc05c8917002e208c3bb82430425085e50e95e6802f3e3c0158373006e016448b8da3002d076601082f1001601640078009120600ac1b9824504d6086c10b825d11c217cc7cd8607287a074c1238a1d03b22b2c6578a131f5221f41ee83d102ea1acc2ac880910662b0460f424783a6493c00441d3804201648dc415f8d0e1a4c5d640c382263de41e9402b8042002c60c815f0056030c0ca8115001e1b5c0e980bf00120bc482d943d19820fba0b2c08d011605920e9c02b02be0dcc0d88427096624e484b82bf223106c608a92648187002c12b402b822a057c01582bd0186002c02c8115001e56ec0d8848909660f7c00482f120b6087c08d9025288506c602c83ab1c16002c05c8115001e0dcc49c800905e2416c10f81b103a65a8c20390250899074eadd83ab022a0dcc1228271059620ac3ad902503a506c6007821f120656ec02080fd07c20f9c2038245089a091c60f40c3822a057c15e802b01860eac41981b104e20f7cb5184071cad0f7eadd8059022a3cb4005800f02621224259800905e2416c498821f159a046c6a494432b1202cc60f41b1895e06c215ece6f226500ae061815f00e60024add811500160164007891b05e2416c10f802b073a1d3c2f58c22805723ac481805914ea29c46a48d5b161e24a4292802a843f310461582bd0fde2a3a08dc21f1d95030e08a815f1e5a02e402c83ab001e0dcc21f8cbb0ede39bc02688b10236101c1ef84b1095e12cc009800905e21cb443580c303c64a440dc88aa87bf22c43b7837307be0bec3d581e28237057c21f8373116256ec3b781151e5a02e41d5800f0d3a) (q (ReplayFast.packedGroup 6 0xec4005802100b2044c00b8cb1039e1224a178591215e2e5c217401784ee0164a354011909206a42158a9c8017008408a80c1001600c405c8359002e00bca138011032a016401e8afb0ca22dbc089800f0daa002482d8489124224cc5668acb1e22284c0a285fd0d5601247c792ce822b0304005803101720d6401780170022306c6108c1f178600841f58059184658ec1198cd509122b3c658839b00110306005803101720d6400b802f284e00440608131022a3cb4007812f1842307c016802115160164a62412f81820e6457d802081830084060869b005e005c0088059007a003c090841715f625747e6412198360dc46108c1f18462ea42fe8ea68183005c01780110042016401e800f2b8e306c1b88c21183e308c2fe88fb08363a9c5d440b980a249f4008802f002e030401080b928c903d6108916881d7111431840c1805e005c00884a32731014e23a82ba805f0144029801728d60304029802e8183005c0088021007a11a4101842c80a700640298a8d1831014e010839915f6005c60f802107322bec05c8115002e00447c78195001600c48fd891308b62f6c478800f0bee04c41ac828501a100be08a800f0262005c0088195001600c408991b9004202e45ed8c1f06b223c40178c3318be2f3c2fb9216805f04c460c85f7087100669ac8020802f005c00c880b1222008200bc0191016005c17c80208033014400c8053002e00440ca800b0062044c07a8121004200f4007812f0ca200bc60d8e0b02521a1c47985fd011a17ac5548aaf15ce2a046a48f610daa1b6c9319301229a197432c870d0eae244c4878eaf02161494239847128f607e40608ba901d607fc44289b703e104be0088021007a048407a81130032014c0ca800b0062002471f905b12522b3c7b58129801e382c746808c824304840078011001904868f68021001600c400488ed01ea00440898053032a382c090870512523de46114121802e181caee869500a6002c5b7906f0982127c9cf86ba81eb014c00b80110016048407a86070d2a47b4417953329462dbc35d853d01d10486021803d294503d60298e0b002200640ca800b006203d41c9812117360082046c08d17cd04860078bdb0242023662f8c411f9202345e7412186b230845e18c1b11e6530207ac0190016246ca9994a30a3e122406ec9411c3502362fe875f0de902065d09301178d014e00c8d8700a501de34a860700560bac32440538042004401e801726b20ef4005847f0fb223dc090867f005e01dc26a8c1b17b6005c1de800b00620d6448d93590fb2004401e800f04ee1e540ca842311e62ea40839301017e29843ad8a0300a60f0c1268d232232082c0e182591a7a287c24d4077802200f40078059022606540058031001254cc71f83c10f3a2b345688f611836402407a8986805f1bfc17b4017802e0084017865123da135437f80770cda008405c8115001e002c36b898e80ef00bc00b802109aa1bfc8f695bb036204fc328801100b202e408a800f0bee04c40ca800b006209bc216847323b20204057804d0dae0374065808d02d605a447a80fb11e601dc292931b0f76057488c40778dae01da07dcbdf178e431c070408d8dae1bfc2fb80fd116607949c49519011a2f7c0708bc6811b23cc04680be81bb17dc36b862b01672944665909c8103476420e812f01f6277c47d402f8042016408a80110f0e002c018800911da005c0108059022a003c008953318460e7438291452595005e60c8051002e02040048ce5005d0206251916c805f2a345e28c330fa600440898115032a002c01888ed12c225044948021159e3f347b5955e802f00640058031185623cc08a8f2d151a2f140088c31032a2f741ac91bb00a230ca008c021005e3f3404080110efe02cc00b8115001e020400880091206002c01888ed005e3f3405c8059116224441cc845b01ba56cc494876f1066078a06ec131001600c456689f117b62f0c1ac83eb164900466ed80111ffa24ea059c6ff016604a41c940b3802e0454382800e8103020436a88b08103005c0408399116102060408139005e02e402c8017022a002c01880dd027a02cc882860c827b005c08a800f0012240c0058e3f006205241ac80dd010204e4796802f1f9a05940988c191836307c5e18681027a1dbc861816314b22b2c57581e90a4a20cc0d041638d022be44818de51aca284c5128a372c821aac2768589044a18820a4c02f01723f345ed40dd810204e400b8115005e3f3405c8059001e002c06e8bdd17be32645f340dd9222116c06e4139802e045437f905b025324dc008893a81bb306402c8f2d01ba00c41ac88f102622be44c7813318362f0c340806704a20fac5628d6f1fae171c40b814914e6423a040c017022a3cb40178fcd01720164098800b00623064a998bdb116224441cc845b0da6509c60f808101bb2cfc05794b681030d6460d8bc30d0209441f5822f1ade0524448402f82ca02e402c8017022a002c018880b195e3244411816311621b541cc81b9036600bc47082fb08ae4bd46b184890fea020414c86d317b6307c57f8bc2816730bc61e8be304c2330c5d8408d86b22f6a040c1150016122400781310062002471f905b12060204074877f125a02cc565853f03422f6c1ac8c1f10da0372040c00f0012240c82d8e3f0912386c524939d0832) (ReplayFast.packedGroup 6 0x1eda02acc19005e03040918055183d03060598055183e00bc02880c10efe0034073811317b604fc5548a811c79039e30386950ede32ec443853b06a60f6c33c40cf8172058426b4073880a34aa02ac055080a00bc6bf8c1880ab003400580a900aa00243bf88e900e501563ca802f001a00e2017c051019e02bc0178055004a003c60c86d718361a04b3040cf801602a40178055004a003c4858f2d02920d6c60f8ba918320e74173875d012501560178c19005e56ec0a4813100a200340058155080e039c081800902b21f6413282cf05e601540ad80cf07ca14943d785d70a7e122416485f126ea003c82d811b043d040e02880af0086058c00740e780a202bcadd879500161dfca9880e70086003c08187cd122a0e745e18c210ebe42520aac02f00a2002c34e82cf02ba05543bf415d80a20574021800f1846058e4c58c1a82bb04c40acc00d001602a46048008829300345ed40cf880a1f64104402f801a2f6c067802f0182003400580a906b6309c4d18575001e057c4858c1b05ce0dc41a2875d028b14bc2fe89dc81cf351c60f40cf805e307c060c00d01cd00be0178c1b01820b9c0288c23183e0dbc006800b015200243bf8079107a0752017c02f00ef306c00580a900121dfc00688eb00e70d1403c402f805e002c4508043001e0144006800b0152044c01080cf0daa306c1b785fd15f22f6c6118c210ebe203471e897314f900be00683c70b92010c0078051001602a403988f7022619fc010856b1a5e21cc25c801324ae070c64b8c1b0daa17f457c8bdb1786308c61082c502b100360288145022600340578077005e009400781490dae30bca2d87c71e7a56ec7968c2b20f2439a0a4c077005e00340578c19183e3cf43468eac805f00340b989a300990036017800d003200bc0a2805104d201dc67a800f183e306489e839d1842308c40683b6824335fc0ae400d80a205240a28077024250f40ca8009001a55e45668f1129890036006905c82430514017867b00ee04820a4c02f028a01dc3bf867b0243010c090800e8107010c007402f804205140ca8077001602a402c803d029200c41b08083005e193c60f8017026244f46108bc32132308a041c00b0152052448f814500ee01649a080828293016403b8306828b002c054816300620d8403b8145004a003c485814919ea059436b85f701af035c60f40d1801e2ec447880d082cb051460c416380a20fec03b8145029205740b0c8fb1f0e1a720aec025001e0e74012800f00121c143bf800b0152242c0988c1925fe23a44d592b31599052620986c500ee008402c80af1e7a4c1cadd86d52cc901de03b80b384ae008203bc0b31e7a01dc0108059029236bc3944159827e2aac78f41499b5e01dc05983f7001e4bf46628c18827f382c746880d184101de059813f0c0e1a546bf8dbf00ed02ce0598c1a82731fb414f87ea8167008409c800b00b202cc0a4877f1b5e0556081872882930164611864f027202cca148149001e04c41b78c190dae3c7c53a8a4f0a2e4fe2059c059015e05240078139001605543bf8c190dae040c0598a8e82ab01640578149001e04e4338414f91ba08520a4c2ed004104e60288139008600243bf8609001604fc1b780a9001a1dbc161958711c23d749c58ad11ec2308c956857b0c12447411641398272051655b8020827304fc09c88f3006204fc3278d79032e1ff44c1413fa19a358209cc687027104f69808a591842308c54b812e8273193c09c80fd027a4e6c1c5413d8272338401841399b5e193c1c5800f161629845018a59152e0dbc00580a90062247c1b090d107860e4c6108ba90912365c6118113025f17f4485875f1eb201244254123831a05840ac893e80ef01dc1cb811d82462382081d2fd02a903fe92d80088183010c0078bc3183e306c93f802114ba016451a8c23219a32b45d440b98016220201cc0390086003c60f80512372002c0548af918462f0c5ed85eb06b616d47c3946b1dbe1724089813119ea306489e839d008a4aa406c801524ce2d9c528822b0e061c1c0f78f6b146a1edc91940398086003c60f8051001602a46138bdb06b616d47c385c91752044c349946b0262306488985f72552036436b8a4b14aa35bc4cf845b184224445e187651016053c3a28972806f14948e7402d8e1e274200bc017006e0ec400b8c1b0086002c39586070d2a02e40609359005a01840e38077235606f432186fb263a167439885810eea4c7a016d3590239005e00b80510d2a00849ac8f04802f005c02883b1005a0084017c00b007100b65e38417215e23e45d68021196231f42448bdf07da00b461f8c41101a17ac3e381131602002c0548043001e242c4788361005e0954129812f078603fc0818115136a21242b08a97135d04be61f8c41101a044c580800b0152010c007890b13f627fc1da8a971ed63114b5f8cfb112e31f4024855f056a2f7c72a89d4822b094c12a87c70eca23c407f8103136a196c7a186030ac6143427a8a90805b31043e38113160230fc00580a90086003c48588f106c21c0c3838021196231f42448bdf0cde0fb4017825504a60ee42e2802d050627ec4da80ff078500be478897c802f09dc1d88017005e306c060c6951e0a02e60058db510b207348b589390c0e1a5472e8323063a2c8c8608b571fdd00be01b801784ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2436a88e912822c22008c059186630bc3e1800f1862044c7e58011001225040ce401180b230cc7e58113186200fc006906f1756339461787c315c2002c054835b15fa04c40078135085a00c422d8d8d11e20fb42c28ac5178a105c0088061235a1e643018057151501861f688f10f86002c054835b005614b4294854b00ae46c43c48a8b0c0a332ca308fb7062626d408a889903da12344c0401187da23c43e1800b01520d6c006802b0022473c2948057132e27ec5458aa728c2225c08a832f07860534244907680af37941da8abb12ee467472a822914fd00fe00580a906b630bc098802b1e5a30acadd90791c8623bc52c8ae11449005e007800d0056002c02b803f072642bc0af802100b23eac658813502263e3c24480312526386c03080170f8e0dbc0cc8cb880c300fc1c9800d00423eac09a80311f1e015c857815f001e00ac00580a907022f8c61e8bb10bfa2394425403f8042002c05480610062123c02b800f001a00ac02c8fab215e386c089815f0bd62504172803f0f8e30fc4068a6e80c3003c382891b00ae003401080591f5634b43df8061128231042fe823880c300340108d2d0f7e246c02c80571f5651940898d4f001e1c14015800b0152579c5678f6b1f1e239486d85fd1882255c61f40578d2a00340308d4300ad0186857800c80af1a5498e82fd00c10156006802100b2186c098800f0bee015402b8c5703fa2f9c5258d83133649fc620872b026a40ea02bc02100aa1a3400786d7001a016430d81310bee00ac02b88cb00c61cac8378135085a00c422d88f101a22f8c06c83ed1add018e010800d00b2186ca138401095234b46fa813502c20a5414e87df052e066a02bc5eb00aa003c36b800d00ae018c497872b0dfe01cc5ef8abf17c501ce30d800d2b8e1a74099841711f21a34007800b01520d6c0398add141a01dc6e5807501fa00c43a08297036901de36b8a591aca2a3a03acadd0d1a003c36b85f7001602a48a68dcb0e1a2a3c3b1810b149635944a189e514e626e477a817080e71a3400786d70c3604c42fb802b2111018e02a868d001e1b5c00680210c3604c42fb802b001604d47c792932111015e02a800f0dae003401080590c3604c42fb802b00161f7c69688f72a6e00c4949869d067e034439585491f1e024a02ac00f00121c1434686d70042016430d81310bee00ac00580a9151e359453987b118ae261c5f380d901ee361201ec2df085900e61d895f7007223cc75091bb174100e65d680d9012d00be00580a906b625045f3402586ee008200cc07b0305003601c8ba9005e003400c837118362f6c0128031007a306434e8cc30dae0504007403d8032306c01c8ba90d1200bc018810711e6002c01e877f184e15d40078b0b156a29745968cd506f620cc221802f007200c400c8c1b17521a241b8802500a2002c0548075027900f60288c230032306c01c8ba90d1200bc0188107001a23cc1b88bdb001602a44ac83930086003c0108b0b14ba352455a8f6b14ea2cb478f837b0daa20cc487880b1b8d00e601280391346306201cc02f0062006460d800b015200e43bf80091ba22b447b08051184600345ed8acb0bd60dc43438757034e283c5668d49268204cc57c9293005617d492e870d1d36294c4a3845d056210d201cc043001e006460d8025001a008433689a30172307c60c839d10164a62015c00b0152242c48280c0804b006403b8025001602a4021800f121601440068019005e308c949803117b6306c5e188f30bfa46ec3698c20804b307c01780310f2a002c0548043001e242c006801925262ad40e98b2d06f620cc4788c1b17860d142fe8056803300ac3ca802f00a2003400c93b10fbe19cc20e4019a3f6002c054801900561e54012800f121600340179293006233d460c913d073a035a015cc1f003204c401c803d005600bc018800d001602a46ec800880574bf4015403d80320144006800b0efe309c97e8043086500e600c8131001a002c017803100a202a43ec803907b233d4611847f18322be45ed8ba90a2e036401e8a4b13da4da4316807f00521b844b5845d095500f60178031001223b43bf800b0152356c64a8e41165231ea01cc07500570084021801900a2003400584328033006401e802f006200345ed8bc307d600e460f80511846002c94992fd068a38f4117802b150e032c6ca403d805e00c40068bdb001602a4004877f11da0d14821403980a2308c006864f005e00c400580a90f2a23c43e3801700121dfc01095990e6e4d64567807917860944031402b8c0e1a54017800d00160a2401586490a3a006ca618cf8805f015430d803d004a003c36b800b0152242c017800d00e6307c059818900720e4a039c02f00e60154010802f080a186c01e802500a2003400580cf0241039e49b968b1cb900f6017803d02461dfa01ec00d007a2f6a060c00f00860e4a01ec02f02a22ea4017800d00aa186c09d815102ae0084060803d001e17dc2c1403d88c200f2060c02f001a04ec01080c1001e00f43b783311a6614ec90481271b35030600580a9001a014402a802f02a2055c07385f70dae030493388330e0a15ac1c940e797ce0d6ca8040c18dae17dc00685c90c3633d40988051001602a41ad911317520a845e1905101b200549338a510bd635bc11587030e0e3dac51a889b08be) (ReplayFast.packedGroup 6 0xac057802106ee34c41dd847920de003c79687bf0cfe0044004801720b600943ec943d1c2e1d7436b894125fd00960068005004211e41bb803c802f0044004800b001a0014010906f06ee02bc6158f09185e361c16f8bc51f964f4c6184011801a001401084791a620ddc005840d083e4a440fb80eb28a9002e006800500420eec34e805900161cac1b1400b800a003400580211a6204ac018800911da0ddc00785f707761a743df847900b233d4206802b1c2e1d743af870500221b5c4a08cc525fd0046006837700b2001462b8c5f1b0e0b7a005c051000a00340058393077634c434e872b004252a463e400b99ca30cc002800d001615fc01083771a6217943df812b065e0c645678f6b113a202c68b400580a2005c0988011001a002c0548025001200841bb8d87001e00e48378cf5005e01e460788ed0062100469687bf0bd61c1401d8bdd178a2eac9ea83f1008a001453a8aa90e9e1b5485581130bb500164658a81000a27c49f2828f0712202c197845b00c500ee38286d7019a1ec2017c017001a00e483780111b0e00940048051005e13e201cc00d00420ddc012800900a2002c054803900760184018403b807200440068051002e350c34e8075015d00e600680210022005c1bb802520b6003c6c38051026201cc10f40258042002c0129293006200440068d870086003c0288017005602a4a5481431e5a1bfc705803b07d21064226816711e60154089842d007e116c01c8095174501560068011028652a40128d870086005c3b7886915aa0dec0dd95df165900ee0068011028649b4a5480251b0e010c028801711f61a7401d84ad03762cb42ea8e71001a00440a194a900a2361c936801711f61a7401d84ad165a17540c28025008606ec0578f2d2b76002c9498031001e04c40159519007e1b5c07d88f3211100fe5ee8bc518623e64615403b801a24e404e81f5223100960068011080252a401f4017801a009400690af002e00ac01d88bf009219bca7780591f561ee4089806b00f618fc52c8f290bdd00ee0288011001a00ec6c3800f002e00ac00580a900aa10046a1867f00ee044c03d8c41130e2c445f38bcf167e317c2fe835b0ebe00fc00480f7203a4b3c85a9651137a02fc293852b09222b2c4f68a9908ca1c742c6895280f700ec00b8075002101de0068fab1b42528a03ac00d0802250401f839280ab00ec00b800b015200c402a800900c3123c06e4055801a003c0108fab00164a4c01880110076361c85780170f2a00ac05481430b9e1bfc4058da300aa411c0af806102be044c0188e0b001e00ac00580a912d2444c03a88d3119217f43028bad178e30fc04b86bd045e035453e8a87026e2a544fb82490fd63f6c1bc407592d217ac018800f001a00ac03a8de5076a1af44798077174246ec5d9407791e64c040838a5d14c23dac501889716be348c197848909be116c1c48279190501d60af8969222617ac018800f0056002c0548a3114b20204ac891bb169e0b144798a7d150e01ec0be8bad09ce27944fb912912a628aa01dc011001a361c028803a80c32f7c5718ba31b12212a01dc01700220034005803b17ce239460783930086003c0108fab0b9e202c03b80559c16005c015808d006100ee01d83e91c16005c008800d0bd600841bb8fab215e23ec007815f00aa10bc01f800920b601d43ab81eb00c2122404e808b04da57249ca83e480c3005c00690af02be17ac7d583e911f60ddc007800900ea1d5c08980610daa10bc1d8802b001602a44988acb159e283c7b58e8d1016405448c835b07e2116c21b85b70691027626984e080eb044c53b8a711ed6356c7468a63202a0fc483f406182be17ac3a78ae714e240546ad83f114c62eb201fc075001900ee0108e0b001a3eac089803b117e0124035803f101617ba01fc02b1d2d00ee0068fab02260ddc01f80550d3619fc7058017002201845ef803b00e601de20080759a5a12a40a189390f560a52030c00b01520d6c889800d06ee003c7d58017001602a411780c5187e2ecc2e7880b1d1a2aa4030845d036d01ce00580ff0151018e08c891880c301142f58aa9155e00145198f61051e3bbc19a8a3a80af170c74640558d3619fc7058017001a00ac00580a915d22f1c0c78ba10bd600841bb8fab001e044c5e685fd101a1d7c1998e8d154e2abc54b8f611d6e04e201fc03f0502005c5e3800d0016063c02a800f04ce0ddc6aa40558d0e17f4010800d001602a47d590af1a862f345d08fb1006100fe7058017001a002c054802106ee3eac8578d43001e044c0af8031252617ac01d80c511ca444c61f86131766122c980804514ba045c51a8eee807700c400b802b02be044c007800b01522f7ca408be5174650c409496c9025d005e008800d0056002c05486950c0e34740108fab26b2350c47d811300624a4c1f494a90012123c4768017132201e454b80490f723d640354017801a1a540108d4300620044a54800911da002c054848f11f60fa49498d1d26b2382c7d5811306ee003c303802b297a02d44a0870512662b2c3af803b17cd00460068025001a003c02a801717ba00fc02b80110dfe1c141c9872b00a200847128135126e41bcb57809d02da0d4433e4057802e003433f909f19e9004602a801717ba008401f8c2f001a00ac02c906f18662eac008872b2156)) (q (ReplayFast.packedGroup 6 0x4b3c49985f512d62b340288667149e27c43718b630f0a08bc4d28073025e33d2003c79511c60e4c480881310221d7c035880b0166028c24781cf008a001c0a482b70fce4b3c49985fb0bea143c4b58acd159626344e3866713e23c54507845f1a0e394c03f83eb02ee096408883c88293001c02280a3091e238c480875f00d6018c0a489331066213442782e900e6046c11781c308be35345b141c38d62199c420896b137a23645088a03203e10ea0a4cacd15961dac507923b10f210d422f8666800f0114051848f11c624043af806b000e0ae411481490bee070c0e682e900c5073605180730236092468c9058838720cc430893303862b3456589f1141e2d8c586843a8293123c46c92cf1352018c419824905d201ca09ec80b00c209d401580ab029e0e4c01080b1000a04f40e680a31202238c3af8155159648ec5078acd1e2227c424792cf15a6204c408806b008a05244b5866708be2d8c72984350f0605dc15b89b50ca905263af82b90452094c4d4413d84ea01ac030875f102600ac1c980ab11c6202c40881bf029e02c400281dd004224040e6804500c607ac1e688d92ca226c49678d83138227dc53e8cd5091204f40f481e500e61f141178df125ce2d8c122802727b205241f88042827b186c03580512b7604f4b20894a83d70ec4035875f1026238c0ee89011022202c2fc81e90046143c4b58a050cce1b8c0f5807303ca24cc5668a4f13e22d8c683878507e61a3c31441eb8f8a08bc7868b6283d31d7c15c822903d201cc3e2824b0ed226a454941e9857224040f289331596283c0f141e5976a062448741e394b610d20eec9010bee1b5c4de92cf14ce12442498b210d55053e0ee806281af1bfc089816b11c2561c3b8814f024a035a0eec35b1a2e0112055c1bf015609d20ecc96f280107560d0951f001d074e480884d109e1f94357817d02f629e20d1ca13141e3bd40bd8f40805706fc13a802b0157013c03dcd3500c500ae34680830dae17dc030890704ea06fc03d885f0056008402881bb04f602e406e886280f7392c03d8051011f00d4031407b81061b5c2fb875f1016193c0e78045011e2afc010402b81061b5c34088e300c2241c0df881310221d7c327811300d620cc433885f10ca008403d8013038602ac52c8a8b03a63f7c015871300e614c43e286650f3502ae04185fd00c2241c0358d65142628940e38eb90c4e464c1ab855d0156068c0ba81ff0975074e0df885f00f6020c36b868111c617f4030890704ea204c3af864f0226074c3c08ed122b2292c4f286ab232607540d8806283ab15741b3800883a7217c01080830d02193c089807b14b23f7c29885fd0cba03f43898a8b10ca20cc3af806b0f36091432f80a30972007c031408f81061b5c7a58d9710be023c0f380130b9622bc88887d700e5073e40581cd9a2e018a0e3c9071426071c2b186aa838f284c512919306ce26220dfc061101a01620a7c7730ee20dac1fc960d26ee053a0d4c20f04de200c404801b104217440d441bb852213ac72e41b98ee609ac42841b781420c9c511406d8bea01b20dac2ad0679054e3eb815282c714ec0b14159920e05620d8c035062906b635186f683531a8c2be400f8da2003a0d0c6c9001d0676366800e8327064c00741998d6e003a0cac6ef001d064635f800e8317062c007418f8322003a0c6c6e9001d0626376800e830b1c8c00741838af2003a0bcc71f001d05ce2bd800e82e315cc007416d8f42003a0b5c60f001d05a6304800e82cf2ae413a406d8e1601b209cc907027105964788f1a82a710240a940c7892a031a0b1c77505650586254829c82bb0ffc185415b81da0aa20acc5f70481055e475871a820301bc1844023804610a2000c001020105564788a3c8083240c0204027804e28020a8c91104e9053664d88768293239c1af414186520d3a09fc907109104f6477870882772394544412f880604ba09bc2cd02f104d60128392824f2184093412f823e13146b1812882571b3c007412984ca4ddc1f288dd01da14ec9de81850cf9049e3eb8a831c0a140446e82a882470f5c02c802100c23ecc480960f19f5048608f93ce800b0014840411b800a2c7208ac0052ac9044e0028b26820700145954089800a022207fc00524bd03ee002829281ef00141b240eb800a267206ec0050795035e00290f081ab001422740d1800a40b2067c0051b390336002904c8173001470f40b5800a522a059c00529fd02c600294b0815f0014a5640a9800a41ca04bc0052a5d025600294f4811b0014a124081800a517a03dc005286501de0028b7a80eb001418b4073800a2f42035c0051629018e0028c2480c300146304059800a319a02ac0050d3d01460028c42809f001461a4045800a2fa2021c005176d00fe00287dc807b00143f0403b800a31e201cc2a7082a012a018ce65094a367c03c402f800a519a015d0670bfa02c46a989bf13c21ab2012c00518da2164145881b25a62444012847b072a3632012d2d3004a206c1458859008606fc24182f505de0a3499187751c4e4cf2012c81b051621649ff8911260e0e548d44021800a316200bc00517fe310c609884b176d00460028c430e722fa2006c89f009d002e43380128013001458a8c1318c205fc0bd8378800b00840028009001a06b468b400980a2002c0068005081a) (q (ReplayFast.packedGroup 6 0x21141d74153873e3f941d78928821b1dbc43581ca80b7018c08d807d00b609d4056c34d037d01f605181530089016e08a880b0146018c0228059019e073c1c980b3012e016c0308829030e034448080ad0bd601f202dc05b00c61a340278fab04e9016e02d864f039e0e4c067805902660454405811b04ee018c08688d304ea025c2f581571f56013c06685f91f4e1e2441e8843150a10ac8e385570a6a011c514896282af016403182750bd6028c06781cf072602cc04b80ad021a234c4678045022a202c030818700fb51a4746805715522a9c552822904622a0454b8d5b0f121fb41d3807d1d99043613a805900c6046c05181cf072602cc2f58097019e04cc4058277038202b40868a31154e2b2c7468fe51086061c40e8fab12c60334b1a410d80c6073c1c981c10166033c051804506b204544058a2501a23eac02780cd0219016e0e7809700b504366f28d65070a435a02fc10d0216035202dc063039e0e4c05180b300a209d40e080cf00b2202c1f480ad02ae016c66c8acf1ed6067c0c38c9100be07dc0e98aa31139067e02c80cf1016074c44941578bc2210c7ab8156815b070440588451ef20e7a02dc063039e0e4c08d82770146045402280b300a209d40e080cf06b20164035813310162074420898513ce074c0cf81e30bea17fc300890904521e2c53e8a871bca356c4fb8aa7113a06d4170805b015a0e3a0f1c9b1137a332c7b58acd0f16227411881b4833f04cc420805100d6234c068830f1922042c0cf894703bb0144089802f24721d5a0e9c5eb00b1073e13a8083039e01442fe808d019e028c022835900b201ac08a880b00c6074c7d5807501a2241c04489bd137626c48d88a2508b611a45088a7d19aa14542868a590aba25dc3c58ed9045200844c48143086e1bfc01783b320cd074e03181cf011a020c06780a3008a0d64405804f1592018402f8088839f020c06780a3008a0d644058063039e013ca5480b91592060403041cf8c0e1a5c13a80c38112030c6c641cd8eba20f486e41c19202241448180610aba324402f80e383ee06540c5887d038205b4071800f82e6003a005c34d254a2b1c00541cb830620020e4c1710341071e0fa886083870d3493481bf904a1e4c6c68236837b062c00741858bee01ac50981c7232615740ba845682f3006c3b8853b1ac6141a00fc265003d054e1f68042828302cc01a808c81cf37d425480e702824f620a2c11300a200bc0a2414f9f9e09d209ec02704e900e61a6803905490466054827481e30abc0784053861a014a088c0b3015e0ffc210912d27560f3a07ac607224502ae0ca80aa81d7232c46b88d10e0a4a1c49440d78396292a04dc49d08a2026c58f84db1f8e1b0a055c18900e100ae99592f501e9001e13a80070aba202c7e68062804f11a40e14007805609d4405800707261c1408c401986d6035a003c80b00c220444098275037e00ac055814f11c6186c3af813d000e0064022802700fe018a064c18502f2004a03fc47901323d940548153123206f40d6806f047a4b7c050964280bb0dac24493a11446018c1fa8d9f290a0b6a013c61b0726240402895bb015e17d44df89c11b9603f401384891b3e018a013c901137a299c035880b259e018c05486d703a5006600388e30c360e4c480881310221d7c035802700322134427805d00a256ec05785f5137a0f345088d83138259046e586b1129621040e4843a80bb20cc480875f1016044402e807f00c60ba4039822f019229f47b940c991c61d7c6a59651086a38d422d804312321b540a4407f906624043af89ed1a9610d422d806305d2246403986d501c101762fb81188033009c00383931202204c408875f00d6202c0648111039a03ac46485fb0bf201fc4998229159a2b2c4f88a0f152e2d8c21d805d0e86290c4d380191cb503ae471839312021d7c96781cf0daa077453e8a4b00c6078c075812f1ee601ca0f1c8e30c36010c67a877a83bb352c75e41cf92021d7c0a48043135a292c6a581e2839b238c3af806b0bee1b5c0ee814900864aa452a8a4f13ee22d40318e3508b601cc0e1c9190fae0d3438c41119202204c3af806b1016124424981190bee1b5c0a4804302224aa413984be82231b5c2fb811114ce3bd208cc0a900c50326471861b072624043af806b00a256ec05785f5203a26f41e692cf1532360c67896410b72252a013c8e30726204c3af806b10161f9c031802703ba02a6488890f03123632013c393004e018c21282b9056e001c3af880b119202bc07580a91d220522054c3b10f2a238c30d8813101a01ac405804319ea036453289f313ea070c1df8d830dae259c31681e5138e27a43c0807304b60cec1f88286804f0ae43f380070726240440988110ebe202c03f88c9015e009c22d806301d6246436a81c30292010c71a8f2500e60fa41a68118804f0dfc1d8842311c60e4c480875f00d603240ba80a914222a044f8806301d62d8c75d8a65071e1d0c0698a09004e0fcc3e8878e819302bc46488e3039a018c0758ebb14ca0e3c1f480430196008c08f84e501da0f8c1358d630191073603181c30daa1b5c48c816b1b1a003c0ce85d10b32061443094890025070e4fa8d830ebe26b40bbc043029304bc070807281d7088c11780eb00e5044606d88e3149e27c4317878516c501fe471861b00d6) (ReplayFast.packedGroup 6 0x7646c68c9b013f16a407f809f1d0e02ea009c063028649b404188690ede0dec0d495df002504860318df5095224e42ec814502965abc43d911902420d0c94b881f1abd052e03183fd095237d449c85d91f0e45fc2a290ab257a076c0a683e10fee137463988070b3a36320a2c06307fa37d4a548265052904ae0318143295249b4434876f06220dec00985d502a23ba2079c3f506d603cc0c740ef80c604dc65d84a7094a03bc0964055831a01540a2401fa7762e4c00f84a701dd03a607481950219039618d938c80df399c072823d0eea01bc40381ad02e502860db814b014103ce095896f111d0076031847901e6063400e418f87ea0dac095896f03ae57249c6412b8ede399c911812b0d41062e031849d2451062608f8cd5146a19f4292818882db099448289291066400c3de413780c63cc4132801f11be03b49c893a9025a2e4c19684f719024f32038c06308d2127455c83731f523fb491482cb026e063c0c5819302da004c64880710eea20042ec819a83132af48e68c2e825b237c3b7812c82e33eac031410d9922018c3b7890f021a06240b8807081c7018c23480e281f305ac3b788e1007a03e2082c5f70dae0412078c9011c9a20dc24480f119f50476303811c835f018c2348fa900c60db46478fed035e0c120c1c18d01d1058e0b580630ede021c16a942d11c2058c9c5417ba156018a0b1c16b02e6058c2834023804603a6031846901d200740bd816c8047018c23481950312324403882c7068e08d401140e980c611a448b801d037a05cc0c187fb113e03a4914414582d219140a286468273063409c41ab8c5a1e34069897a834706e435041a18bba1fb20cfc61700e500ae9ae846f06da06443c99523036600aa0ced35d27fe02aa0cdc189039106669838195031246a4654419188de2442007c8df001e03b20bdc18b10f90556b2181af237d04b60968b9282a339c4434825f007a1ed20a7c92d12521224419827e825b44cc09688e0828b45740ea4139827206740d08697220e457407f413d819e0164030811301f504e60b4915f034104ae64f827c82370e4c05780fa823309741be410183a24b0a05dc0bb1d5501f63f1800701aa040415c807d1515040606a87cb0ed1029e02785f70262241c3f1800700d626c44de92cf1536299c24987ed02721b7c33140a58146246c059855d01ba4b4203eca971ef9016e02c87cd0bfa1f8c003890700b201ac07d83930112116c234855d06b659441e6901d237602fc53e89ed13c2149c4bb878b1dea1cf41148a07110a029c0858ab2806b118c1b683ad07521024733932a801b20cc02c8187107a0034010402583ea0d3445c888b1af6168c0f381df0255004602d80110232018a008c0350226018c05282750402018448380a3005e00940088020804b00d408980630236016c052827504020184012890700a217f404680a3008a0d6417480271066217c2ae8393091e0454967402584ea0804068400b869a00940cd800b0fae03440a28020806b018c052803500c6029403e820104e903d624a885304aa0e8a03ec0a500b6046c0318101027a018c08d807d00b6029408082e9038e028c1c9855d091e018c08d807d00b6029408087d700c22404059834d008a0d6417488b9111635ec419886125da16842d181e703be03d40958131009e1c142fb875f259d040608080a500c609d42ae811b069a016c03e83e902a2138c26d81f5029d0546031827500c200841c98005000e028c035805b08b602a4247876512021c140aa8acb141e2a5c0d18e5302fa04e20a7c4cd258a131c48c85ed27650406052806302360d341f4814e817b17dc0e640238046488c0b8402391ba1dd40c984568013158c48380070fda292c2fb806b0aba0ae415a86630012008c383862b02721cfc22f81aa814b09d402d890f04ea02940278059017a0e4c0598063031a1c143e6807501f725047b640a5817a0e4c02c894101f602cc13a8151014a01840c39234814b018c051804511ce054c0ca818900e21b54346861b06b2016c3b7810d02e21574247890502020abc05280cd02f50296031805b01460114473815303120654038876f021a05c42ae8941014a32320bdcacd1596293c5078629070610d2080c9050d1a186c2f58941014601141ac805b0236018c0809323044620cc3e680cd191a32f45668acb1502293c3be861d0c5105c6163955301d2064480c40a58146011447381530236018c0c48d8d032a01c402d8347046a05b4086876f0daa1a3430d85eb12820d64035807d1066200440194b902e60664160855d014a004c4828ea31fc64ba43e680cd0226055c187867d22b21494287854f045248ba0a9c68d1282240c38285f70dae1ec453a8a7314e2293c5098d5b0c4e1aac766892902a6144c28585bd20d1054613a805b121d03ee01080bd01660e4c13a80a300b6018c07d845b1b1a11a42ae858500b220f43e3806b012e17ac39b8acd15962b3c7888a0f1ed6394c1718171015103ee02d8150817b09d402c805b00c602f40108fcd02f502f602d80630b9e013c04194a901f602340308007014601141ac80bc82f7020c2ae890b04ea016c03185cf009e1b5c34685f701464a6c02241718f8e05f40bd817f0d621cf42d98fb7110a1d9c2948798801b430c3b7835d1002060c0b9817101d2004c9a7800c82af)))) (q (q (ReplayFast.packedGroup 6 0x565a01fc06308f20222019c059003e00840168061106a001c051803b00120144035827712362404089809707363dd407a8fc302462b34565825305b23c4454b83392c120e9c4f389eb0092275c0198ed6804b04c4051804500220092016c01f0012008e010805100b2018c7d5804f0226459200fc009004604841c9813d0046048404b839300c601940048051005e00b400f80ef026e237c0b48489277603f4838401f8012018c1fe802f0ede0194132804b023201540cb93e719760b0c95d801f01fa4be4020808b106604b200fc0651cca007c3d4812c805b00240118063005e033c3b78121072601942ae8905012e044c028806b00b204c402780cd0bea00b46b2862d01963d94022835b01fd00b65188acb02d9008e05180090226014402c8063019e00bc011800700c2034408d808310e201142fe8907022a0d648d880bf0a2a041c02d4023814604ac1c98097007e04cc0b880590bd6002401780cf0226014403582770262013c066802d0bea054c08580230aba37440848acd12f628cc4b19634807f04ac03180a30726025c00480510086041c7d5802d8012014402c8131009e054c08780231a92098c2ae402592020144021810706b2013ca1480d90bea289446c8db7034229644fb8101091e0814014935f05ba014a004c0250012018c1a68141011e02c43eb803e804b002446388bb00c60164012802d016202cc1c9809701320c940c38223000e033c02b40258012018c09094a9017100260048025006f05bc031402580c6002469a8025006e021408a800700c200840278063001202b406687c320462a146c1840f01510216004808f0726009401b80851f1e04540358045009e033400380610086008400287c32046184448080d9253a29f454285fb0bf214b46878a951b063a143f687eb0a8e081c2c5821c810b00dc0128f8f008a013c003804300421f0c042403980c611a404d403780120804031402580c6002469a806300120d343eb803f002200dca548115008a0e4c02780cd000e018406880a306b2240404980ad0386009c17492ed0aba218424780390bee0092049c06329520e4c004803700c224041a687d7007e028c1ac804f008600c4026c0a9104e1e4c0558e12807f0ff4097804b1c5500e63eb89b12396332c1228791044600e201bc06310ae206c174400980c6002423c8089012e0e4c01b800700c2061c01f8607009a00ec048c05900f23a340818aa70ab22a5c1d3404d807e00dc0308063001211e40448393009a01e602c80cf01f501360318705031a0b5201fc03701a2018c004847901120e4c0c38007012e01647d3804e806f018c7d58063001211e404480970262013c01b803e808f20f44818705017a1b5c4948df319a100fe010875d00b2018c23c8089072620f401d8409007e1a347d3880b122e011c1b596b3198e17dc055404780c611e448b84090146054c05583470476051a01bc063064a028c0278131001211e4044839300b2054c0b1400980b2018c01694a90042060403088350106241c3b280450242028c1ac8007022a00ec01b804f0bee1b5c0d089bd13760a0c8d882af14ce2a6429285090a3240a4004855903f248aa01bc063005a0604a5485cf0c0e02240618da31b1a326c34b809e805b0e4c007818700c2025c02c802d246a013a018c5f70dae024a016c115001e034413b839300c224040c38007012e01640318607005a23a405a80b100ee0ff409780650252033c02580571d1a088c5548aa705462a0454b83470686408c3f58c8105a614242ac81790c9603b40928d25044100b61c9800f00c2181c02c80cf01f61bfc3828138801f00b404b8045022a00c40b8804f006e02c446488c7009e01cc11780630ede011c1ff811f2496145c01e804d0d1a03847b986d50dae2a140b58d8307aa18b485380cb0742003a023c04f0f4a010a01bc393008a018c04a846906e6492c03881050086292c9544031808a00b4039822f1c16045404b839300b201ac0598011014601e41ac8171009e00c401082510eba02447718a8b15222a4c6f283b511123d84501813b03e60e345798d2301b6188c3128923211d00c61c9802d022a025c059809502e2013c051805902a603a2016c0590726018c0a18325004220f405883b102e2013c0988277012e011401d875d01d605ac038855d120a00b40a58133023e10441f980310cfe282c2f580c912ca19f40238036805b0e4c0a18045012e05c4098804f00c60c94058802101d601c42ae890502d61d7401d8059107a01ac0a5811f00623e9c01680c9102a205c0c489f3159e341c4a5892a829705c40278045008603641c980970262050c031832501620084075816b00b200fc025806307fa05ec89986d52576151c1228a4b1a1e3b8a075c75d00b220f403187050bee1b5c05e90db01d615740ba8ab8828705c40278131008a02cc00880a3028601641c98021107a0d6404b806b00761d7405e80230aba2414247873708ce2b345678253150227c44de8f6b0276341c4b58374817b240c38280bc828700440b880450ede028c1ac80b3009e04c404b839300b201ac28b80cf02a61a34011855d120a050c6f283b51a7603fc68388d312d628643c4414393f628c4565829a81ff37946b28a25210659040d540bb80c612a449c96af1bea446407385d910f60c7c2e786071b46) (ReplayFast.packedGroup 6 0x14400b8021107a4ff439b4017801203e2009c9050dae17dc38281091d462b2c5678a131ed63bd4356817f02fa0c3c4bd81571432225419b894e802300340028199000a0db4031800d040211e404480970726013c09880090dae17dc0828a4b0022032c3158cf5055611dc8d38c91035a4fdc037401180c611e4100808907261c14481804f0dae0db401a8def02ea102c8c981af142612242c7400d809e04c400280010012018c03080d10022020c01f8d17011e00342fb89070f26044cadd8477002d00460688061000e013c00480730002028c0358131000a0e4c480801100b2382c04b81870026007c06e855d091e51a481985230bc617a45668acb00161dac91d82270439007e0048e0b0262018c23c836d003e088c8d383ad240a05540c8401f80161e2cb2580f08027004402c8901009e0024039813100c6001423c80010dae17dc38280a51d9a3f0c393836d15960cdc28c8a9725aa0612008c901009e00240398001014601ac0988005004a004436b85f70e0a03742ae80a5137a26c4427884d14ce056477a86630d561ab42b1817f02fa0354034824904190046031830300550016000800900c600440398045000a004c08a8d35001a01d402c80890aba08bc5a7845b1d25004e1c98005008a00040518359001201cc0088063022a004c10080591c16025c007809500a2044c0c189030bfa031c00f802f0ec21d8c02885fd1206044c03585eb1d36017c2cb907103ba352408b8497128e29d40d3401f8306240c031846906b21bd44de880b159a053a009c045001201cc1c9800500c201ec02c8097030e0312002c04f0d1a0012006c06308d206c40444005809e04c4022800900e60004051806b00c6001404186d70bee003400981810622008402881130aba242c033400d8106011400080a306b200240398063000e0184068890723761bd402c87bf0f8a023c0d8802100a2044c2ae926d10be40742928eb0800b013c0988045001201cc00080a300d6018c1c980050402003c02c8e0b012e014408980950bea01b4021815301c63244086800d004209444fe8ee3038a125424b8a8b0a6627e44204005809e011400080a300120044002839300c22404068800700e608bc1ac806b00b2382c04b8187018e46ec5a7800b11123f9449485fb0bf22a1c553870f01aa27dc884802901b6253a002c0d1000e00940278009033d00060318001000a0dac1fa801d00c606744af8d17068216ac0d6401d80c611e48eb904b0695006e03183f501320dac004807f14d6068a002c11500c60004004807304020114003806101a200141c981bb095237d40288d970036008453e8f2a800b0004031820100c2240400f8705003a00142ae8ab9249634d40ba8043009e4aa436b80d6800b1c14031820100c22404003800900e60d6c002807b009e1b5c2fb803102ed00161ad8061120200840028f2b14fa356c6878a95137624cc127813f0c0a180c249807c803b007c0008063040201844808051003a157455c83731a6a05d402780390dae0ffc1c880432a0e299a00ec01f00a217f4382800100c60804030890107620d6c85a9651079a296452589e11a6a013c053801d0dae00c4087884f109a034c1c8817d13b5007e0128000803b01442fe804f2b7643ba000c00900e6018c7058001010637d401f8115008a08bc001800700c203443c58a7d150a360c00d80512952039c05d80432552013a00dc0830c9e17f40b0965103c2059c2ae400380c637d425489390bb2020c48d800900e645fc7d58ad50302057448a804f0622010c36b855d07e20d6c51340018012382c02c8063012e0e4c00184790132088c0008187000e0184068800b07363e5c028848901be039416d400b959a2b2c5408a970f1601241d340018726000c1b5800900c60264733818b0aba241411183f51eca11e404b8e0b00b203cc010883d000201440b880a106d204c40278cf5016e011c0b5913280031d74065806308f20024039864f0e1624a45668a81149e3524788824f0ed25824a73800b23ae00740af80430002165a005c64f026256ec0278d091cfe3ae2001c393012e00240398059022a011404a837303160abc0018051001e061c0308901169e592c67d4003808a0e4c004807300b2002c00180608017193c08a8097001202541b9805900e200f401185eb0ede2dfc02790110c710026004800b011a02bc0a280808017007c004803700a2045400f801b004e00b409a85fd0012018c1c9811300c2034402280a3036234d448383592b76005c056800a805b006c06040278036002400f8063069a0ff41c98063052212a47ec8160804b0134031401b80c6007c10080d1005a006c019802101460024028804f0bea04c400f80630402018403581132b76009441982e9015a021c02180451df6156a012c009022600cc0108051009e17d4098801f00c608040308901000e02940158025015a009a019c00900a2013c2fa8131003e018c10080611202001c4238113014a3f3401580ad0049006e016804f003e018c1a6827707fa00cc0108077054a21c40ad81270036129c99a84da8067018c0048051003e08040308007108e324a016c07b003f00b400f81210725007e00f8021001201447848058805b007c010875d007600240288059014600b4030883500660e4c04185fd120e00fc0228359022a)) (q (ReplayFast.packedGroup 4 0x2341ff84a902c207d404e400f800201140028059001201cc057800f07250036000800d009e0114004807307e200440578393000a0164007c097001e061c0628060802300240008073045e001402c88cb1176018c044807508b63e145a7400d800201140048073045e00147058e39000e0004022800900e60fc400288cb002a020c00780ae800b00040318141000a0fd41b58013001a02bc00e801a800b0004009800d00c600140888011009d004e00080b1011e0202008c0630002050400280451192231c00680af02921b5c012400d8002018c0a084a91b2d00160218063000a34d40274005800201140048073045e0fc446580150049000600080631f5600140008011001200340128169012e0164705800700c20e4c41b80908023018c69a803e801b01841c9870500f201ec000c04f001201cc00080a300d604c4031800508f2003410080591c1602241c98097002203742ae89050026007c0138021002e044cadd8022804f20f43ae816480470004002804f001a018c10084790112025c008855d026201ac051800900e6016470583930026007c07b8ea3159a2b445278d491ec2008c09982ab0daa02ac315875305ae0694aec801700a1008e03980a3008603e4a158050803f018c23c820101120e4c0048e0b00b201cc05188d30bea) (q (ReplayFast.packedGroup 2 0x240318099015e02c402e8479012e003407980050012382c000800300c600fc059809904460e4c02c88c7000e01840c3800b126100360008005000600fc1c980b301621c1400c4003808a0024039822f001a010c00780050002018c05880b90102000c073400f8002003402180050012018c00794a924da) (ReplayFast.packedGroup 1 0x4ea000c0318001000a00fc0598f6506d602bc058811d00020014001803f0166))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h48 h50 h60 h62 h100 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2747 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3578,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1408,(R Z4075 u62 62),Z1408,Z1408⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z302 71),Z2858,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z962,Z3778,Z962,Z962⟩,Z1526,(R u48 Z2224 48)⟩,⟨⟨Z478,(R u57 Z3116 57),Z478,Z478⟩,⟨Z1110,Z3919,Z1110,Z1110⟩,(R u65 Z1682 65),(R u48 Z2383 48)⟩,⟨⟨(R Z601 u5 5),Z3407,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z3995,Z1280,Z1280⟩,(R Z1902 u69 69),(R u50 Z2553 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z840,Z3610,Z840,Z840⟩,⟨Z1426,(R Z4097 u32 32),Z1426,Z1426⟩,Z2126⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2888,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z992,Z3823,Z992,Z992⟩,Z1563,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z512,Z3221,Z512,Z512⟩,⟨(R u71 Z1148 71),Z3939,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1744 u114 114),Z2420⟩,⟨⟨(R u6 Z635 6),Z3441,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4015,Z1307,Z1307⟩,(R u70 Z1944 70),Z2619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2813,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z896 u114 114),Z3668,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1457,Z4128,Z1457,Z1457⟩,Z2158⟩,⟨⟨(R u65 Z408 65),(R u57 Z2917 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,Z1583,Z2313⟩,⟨⟨Z535,(R u48 Z3272 48),Z535,Z535⟩,⟨Z1191,Z3957,Z1191,Z1191⟩,(R Z1795 u100 100),(R u48 Z2443 48)⟩,⟨⟨Z682,Z3486,Z682,Z682⟩,⟨Z1344,Z4034,Z1344,Z1344⟩,(R u7 Z1977 7),(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2838,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3724,Z929,Z929⟩,⟨(R (R Z1505 u32 32) u62 62),(R Z4159 u60 60),(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩,Z2195⟩,⟨⟨Z446,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z446,Z446⟩,⟨(R u6 Z1071 6),Z3901,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1638 u128 128),(R u48 Z2340 48)⟩,⟨⟨Z566,Z3341,Z566,Z566⟩,⟨(R u57 Z1229 57),Z3977,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z727 71),Z3531,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1371 u123 123),Z4054,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u36 Z2017 36),(R (R Z2699 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2752 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3585,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1412,Z4080,Z1412,Z1412⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z310 71),Z2863,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z974,Z3784,Z974,Z974⟩,Z1534,(R u48 Z2230 48)⟩,⟨⟨Z487,(R u57 Z3123 57),Z487,Z487⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,(R u48 Z2387 48)⟩,⟨⟨Z612,Z3417,Z612,Z612⟩,⟨Z1291,Z4003,Z1291,Z1291⟩,(R u6 Z1912 6),(R u50 Z2562 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2800 u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u50 Z854 50),Z3642,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1434,(R Z4101 u32 32),Z1434,Z1434⟩,Z2139⟩,⟨⟨(R u1 Z373 1),Z2898,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3828,Z1001,Z1001⟩,Z1567,Z2285⟩,⟨⟨Z521,Z3232,Z521,Z521⟩,⟨(R u71 Z1155 71),Z3943,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1749 36),Z2425⟩,⟨⟨(R u6 Z650 6),Z3451,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1318 u122 122),(R Z4019 u32 32),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1950 70),Z2626⟩⟩,⟨⟨⟨Z188,Z2818,Z188,Z188⟩,⟨Z900,Z3684,Z900,Z900⟩,⟨Z1465,Z4134,Z1465,Z1465⟩,(R Z2167 u122 122)⟩,⟨⟨Z417,(R u57 Z2921 57),Z417,Z417⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,Z1614,(R Z2323 u125 125)⟩,⟨⟨Z550,Z3320,Z550,Z550⟩,⟨Z1202,Z3961,Z1202,Z1202⟩,(R u36 Z1801 36),(R u48 Z2450 48)⟩,⟨⟨(R u7 Z697 7),Z3501,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1348,Z4039,Z1348,Z1348⟩,(R u71 Z1991 71),Z2654⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2843,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3738,Z937,Z937⟩,⟨Z1511,(R Z4163 u62 62),Z1511,Z1511⟩,Z2201⟩,⟨⟨Z453,(R u57 Z3010 57),Z453,Z453⟩,⟨Z1079,Z3905,Z1079,Z1079⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨(R u57 Z1235 57),Z3981,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,(R u57 Z2503 57)⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨Z1375,(R Z4060 u60 60),Z1375,Z1375⟩,(R u48 Z2025 48),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u50 Z2759 50),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3593,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1416,Z4086,Z1416,Z1416⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3791,Z978,Z978⟩,Z1549,(R u36 Z2238 36)⟩,⟨⟨Z496,(R (R (R Z3206 u122 122) u125 125) u128 128),Z496,Z496⟩,⟨(R u7 Z1127 7),Z3931,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 Z1701 50),(R u48 Z2392 48)⟩,⟨⟨Z622,Z3427,Z622,Z622⟩,⟨Z1295,Z4007,Z1295,Z1295⟩,(R u6 Z1921 6),(R u50 Z2566 50)⟩⟩,⟨⟨⟨Z88,(R Z2805 u114 114),Z88,Z88⟩,⟨(R u50 Z863 50),Z3653,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1444,Z4118,Z1444,Z1444⟩,Z2143⟩,⟨⟨(R u1 Z382 1),(R Z2907 u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1006,Z3833,Z1006,Z1006⟩,Z1572,Z2301⟩,⟨⟨Z526,Z3236,Z526,Z526⟩,⟨Z1164,Z3947,Z1164,Z1164⟩,Z1760,(R Z2431 u112 112)⟩,⟨⟨(R u70 Z667 70),Z3467,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4026,Z1322,Z1322⟩,(R u7 Z1962 7),Z2633⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2823,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z907,Z3712,Z907,Z907⟩,⟨(R Z1476 u125 125),(R Z4138 u62 62),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2181⟩,⟨⟨Z428,(R u57 Z2925 57),Z428,Z428⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1621,(R Z2327 u125 125)⟩,⟨⟨Z554,Z3325,Z554,Z554⟩,⟨Z1212,Z3969,Z1212,Z1212⟩,(R u36 Z1821 36),(R u48 Z2457 48)⟩,⟨⟨(R u7 Z706 7),Z3510,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1353,(R Z4045 u60 60),Z1353,Z1353⟩,(R u71 Z1999 71),(R u50 (R u36 Z2663 36) 50)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2847,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3758,Z947,Z947⟩,⟨Z1516,(R Z4167 u62 62),Z1516,Z1516⟩,Z2209⟩,⟨⟨Z463,(R u57 Z3014 57),Z463,Z463⟩,⟨(R u70 Z1093 70),Z3909,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨(R u121 Z1252 121),Z3985,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,(R u121 Z2528 121)⟩,⟨⟨(R Z760 u32 32),Z3566,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1389,(R Z4064 u32 32),Z1389,Z1389⟩,(R (R Z2063 u100 100) u112 112),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2777 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z832 65),Z3602,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1420,(R Z4091 u32 32),Z1420,Z1420⟩,Z2112⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z986,Z3805,Z986,Z986⟩,(R Z1555 u32 32),Z2259⟩,⟨⟨Z504,(R (R Z3210 u122 122) u128 128),Z504,Z504⟩,⟨(R u71 Z1139 71),(R Z3935 u62 62),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u50 Z1710 50),Z2398⟩,⟨⟨(R Z630 u69 69),Z3434,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1300,(R Z4011 u62 62),Z1300,Z1300⟩,(R u70 Z1935 70),Z2615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2809,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3660,Z876,Z876⟩,⟨Z1453,Z4122,Z1453,Z1453⟩,Z2150⟩,⟨⟨(R u65 Z399 65),(R Z2911 u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,Z1578,Z2306⟩,⟨⟨Z531,(R (R (R Z3259 u123 123) u125 125) u128 128),Z531,Z531⟩,⟨(R Z1184 u32 32),Z3951,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1784,(R u48 Z2437 48)⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1334,(R Z4030 u62 62),Z1334,Z1334⟩,(R u7 Z1971 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2834,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z921,Z3718,Z921,Z921⟩,⟨(R Z1480 u125 125),(R Z4155 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2191⟩,⟨⟨Z437,(R u57 Z2929 57),Z437,Z437⟩,⟨(R u6 Z1060 6),Z3897,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,(R u48 Z2331 48)⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨(R u57 Z1220 57),(R Z3973 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,(R u48 Z2461 48)⟩,⟨⟨(R u71 Z720 71),Z3519,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1360,Z4049,Z1360,Z1360⟩,(R u71 Z2004 71),Z2682⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2854,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z952,Z3762,Z952,Z952⟩,Z1520,(R Z2220 u123 123)⟩,⟨⟨Z472,(R (R (R Z3100 u122 122) u123 123) u128 128),Z472,Z472⟩,⟨(R u70 Z1100 70),(R Z3913 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨Z586,Z3386,Z586,Z586⟩,⟨(R u121 Z1260 121),(R Z3989 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,(R Z2537 u114 114)⟩,⟨⟨(R Z787 u112 112),Z3572,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1404,Z4071,Z1404,Z1404⟩,(R u57 Z2072 57),Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2748 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,Z4076,Z1409,Z1409⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z303 71),Z2859,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z963,Z3780,Z963,Z963⟩,Z1528,(R u36 Z2225 36)⟩,⟨⟨Z480,(R u57 Z3117 57),Z480,Z480⟩,⟨(R u7 Z1113 7),Z3920,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1684 65),(R u48 Z2384 48)⟩,⟨⟨(R Z602 u5 5),Z3410,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1281,Z3996,Z1281,Z1281⟩,(R Z1903 u69 69),(R u50 Z2554 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2788,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z845,Z3613,Z845,Z845⟩,⟨Z1428,(R Z4098 u32 32),Z1428,Z1428⟩,Z2132⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2889,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z998,Z3824,Z998,Z998⟩,Z1564,Z2276⟩,⟨⟨Z513,Z3227,Z513,Z513⟩,⟨(R u71 Z1150 71),Z3940,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1745 u100 100) u114 114),Z2421⟩,⟨⟨(R u6 Z638 6),Z3443,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1309,Z4016,Z1309,Z1309⟩,(R u70 Z1946 70),Z2621⟩⟩,⟨⟨⟨Z141,Z2814,Z141,Z141⟩,⟨(R Z897 u114 114),Z3670,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1459,(R Z4129 u60 60),Z1459,Z1459⟩,Z2161⟩,⟨⟨(R u65 Z409 65),(R u57 Z2918 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,Z1584,Z2315⟩,⟨⟨Z537,Z3317,Z537,Z537⟩,⟨Z1194,Z3958,Z1194,Z1194⟩,(R Z1796 u100 100),(R u48 Z2444 48)⟩,⟨⟨Z686,Z3488,Z686,Z686⟩,⟨Z1345,(R Z4035 u32 32),Z1345,Z1345⟩,(R u7 Z1978 7),(R u50 (R u36 Z2650 36) 50)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2839,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3733,Z931,Z931⟩,⟨Z1508,(R Z4160 u62 62),Z1508,Z1508⟩,Z2197⟩,⟨⟨Z448,(R u57 (R u50 Z2954 50) 57),Z448,Z448⟩,⟨(R u6 Z1073 6),Z3902,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1639 u128 128),(R u48 Z2342 48)⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,⟨(R u57 Z1231 57),Z3978,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z729 71),Z3539,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1372 u123 123),Z4057,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u48 Z2019 48),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3586,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1413,Z4081,Z1413,Z1413⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z311 71),Z2866,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z975,Z3786,Z975,Z975⟩,Z1545,(R u36 Z2232 36)⟩,⟨⟨Z490,(R u57 Z3124 57),Z490,Z490⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1695 36),(R u48 Z2388 48)⟩,⟨⟨Z616,Z3422,Z616,Z616⟩,⟨Z1292,Z4004,Z1292,Z1292⟩,(R u6 Z1914 6),(R u50 Z2563 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2801 u114 114),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3644,Z856,Z856⟩,⟨Z1436,Z4113,Z1436,Z1436⟩,Z2140⟩,⟨⟨(R u1 Z376 1),Z2901,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3829,Z1002,Z1002⟩,Z1569,Z2297⟩,⟨⟨Z522,Z3233,Z522,Z522⟩,⟨(R u71 Z1156 71),Z3944,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1751 36),Z2427⟩,⟨⟨Z656,Z3454,Z656,Z656⟩,⟨(R Z1319 u122 122),Z4021,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1951 70),Z2627⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2819,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z902,Z3707,Z902,Z902⟩,⟨Z1466,Z4135,Z1466,Z1466⟩,(R Z2168 u122 122)⟩,⟨⟨Z421,(R u57 Z2922 57),Z421,Z421⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,Z1615,Z2324⟩,⟨⟨Z551,Z3321,Z551,Z551⟩,⟨Z1204,Z3962,Z1204,Z1204⟩,(R u36 Z1803 36),(R u48 Z2451 48)⟩,⟨⟨(R u7 Z700 7),Z3505,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1349,Z4042,Z1349,Z1349⟩,(R u71 Z1993 71),(R u36 Z2657 36)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2844,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3739,Z939,Z939⟩,⟨Z1512,Z4164,Z1512,Z1512⟩,Z2203⟩,⟨⟨Z454,(R u57 Z3011 57),Z454,Z454⟩,⟨(R u70 Z1086 70),Z3906,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨(R u121 Z1246 121),Z3982,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,⟨Z1377,(R Z4061 u62 62),Z1377,Z1377⟩,(R u48 (R u36 Z2028 36) 48),Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u50 Z2760 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z826 65),Z3596,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1417,(R Z4087 u60 60),Z1417,Z1417⟩,(R u121 Z2106 121)⟩,⟨⟨Z315,Z2880,Z315,Z315⟩,⟨Z979,Z3792,Z979,Z979⟩,Z1550,(R u48 (R u36 Z2241 36) 48)⟩,⟨⟨Z500,(R (R (R Z3207 u122 122) u125 125) u128 128),Z500,Z500⟩,⟨(R u7 Z1129 7),Z3932,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1704 36),Z2393⟩,⟨⟨Z625,Z3428,Z625,Z625⟩,⟨Z1296,Z4008,Z1296,Z1296⟩,(R u6 Z1923 6),(R u50 Z2567 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z3654,Z866,Z866⟩,⟨Z1445,Z4119,Z1445,Z1445⟩,Z2144⟩,⟨⟨(R u1 Z385 1),Z2908,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1009,Z3835,Z1009,Z1009⟩,Z1573,Z2302⟩,⟨⟨Z527,Z3237,Z527,Z527⟩,⟨Z1167,Z3948,Z1167,Z1167⟩,Z1763,(R Z2432 u112 112)⟩,⟨⟨(R u70 Z668 70),Z3469,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1328,Z4027,Z1328,Z1328⟩,(R u7 Z1965 7),Z2639⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2824,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z913,Z3713,Z913,Z913⟩,⟨(R Z1477 u125 125),Z4139,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2185⟩,⟨⟨Z431,(R u57 Z2926 57),Z431,Z431⟩,⟨(R Z1054 u69 69),Z3886,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,(R Z2328 u125 125)⟩,⟨⟨Z555,Z3327,Z555,Z555⟩,⟨Z1213,Z3970,Z1213,Z1213⟩,(R u36 Z1823 36),(R u48 Z2458 48)⟩,⟨⟨Z709,Z3512,Z709,Z709⟩,⟨Z1354,(R Z4046 u62 62),Z1354,Z1354⟩,(R u71 Z2000 71),(R u36 Z2666 36)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2849,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z949,Z3759,Z949,Z949⟩,Z1517,Z2214⟩,⟨⟨Z466,(R u57 Z3015 57),Z466,Z466⟩,⟨(R u70 Z1095 70),Z3910,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨(R u121 Z1255 121),Z3986,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,(R u121 Z2529 121)⟩,⟨⟨Z768,Z3568,Z768,Z768⟩,⟨(R (R Z1400 u32 32) u60 60),Z4066,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,Z2064,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z834 65),Z3603,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1421,(R Z4092 u32 32),Z1421,Z1421⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z987,Z3806,Z987,Z987⟩,(R Z1558 u32 32),Z2265⟩,⟨⟨Z506,Z3211,Z506,Z506⟩,⟨(R u71 Z1142 71),(R Z3936 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2399⟩,⟨⟨(R Z631 u69 69),Z3436,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1301,(R Z4012 u62 62),Z1301,Z1301⟩,(R u70 Z1938 70),Z2616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2810,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨Z1454,Z4123,Z1454,Z1454⟩,Z2152⟩,⟨⟨(R u65 Z402 65),(R u57 Z2914 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,Z2307⟩,⟨⟨Z532,(R (R (R Z3260 u123 123) u125 125) u128 128),Z532,Z532⟩,⟨(R Z1187 u32 32),Z3952,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1786,(R u48 Z2438 48)⟩,⟨⟨(R u70 Z676 70),Z3477,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1336,Z4031,Z1336,Z1336⟩,(R u7 Z1973 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2835,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z924,Z3719,Z924,Z924⟩,⟨Z1481,(R Z4156 u62 62),Z1481,Z1481⟩,Z2192⟩,⟨⟨Z440,(R u121 Z2942 121),Z440,Z440⟩,⟨(R u6 Z1063 6),Z3898,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1635 u128 128),(R u48 Z2333 48)⟩,⟨⟨Z562,Z3335,Z562,Z562⟩,⟨(R u57 Z1223 57),(R Z3974 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1855,Z2488⟩,⟨⟨(R u71 Z721 71),Z3521,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1362,(R Z4050 u32 32),Z1362,Z1362⟩,Z2005,Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2855,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z3763,Z954,Z954⟩,Z1522,(R Z2221 u123 123)⟩,⟨⟨Z473,(R (R (R Z3101 u122 122) u123 123) u128 128),Z473,Z473⟩,⟨(R u70 Z1102 70),(R Z3914 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1676 65),(R Z2379 u112 112)⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨(R u121 Z1261 121),(R Z3990 u32 32),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,(R u50 Z2544 50)⟩,⟨⟨(R Z789 u112 112),Z3574,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1405,Z4072,Z1405,Z1405⟩,(R u57 Z2074 57),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2750 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3582,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1410,(R Z4077 u32 32),Z1410,Z1410⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z308 71),Z2861,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z972,Z3782,Z972,Z972⟩,Z1532,Z2227⟩,⟨⟨Z481,(R u57 Z3118 57),Z481,Z481⟩,⟨(R u7 Z1116 7),Z3921,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1685 65),(R u48 Z2385 48)⟩,⟨⟨Z609,Z3412,Z609,Z609⟩,⟨Z1283,Z3997,Z1283,Z1283⟩,Z1905,(R u50 Z2560 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2793,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,Z3620,Z847,Z847⟩,⟨Z1430,(R (R Z4099 u32 32) u60 60),Z1430,Z1430⟩,Z2135⟩,⟨⟨Z368,Z2892,Z368,Z368⟩,⟨Z999,Z3826,Z999,Z999⟩,Z1565,Z2278⟩,⟨⟨Z516,Z3228,Z516,Z516⟩,⟨(R u71 Z1152 71),Z3941,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2422⟩,⟨⟨(R u6 Z644 6),Z3445,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4017,Z1312,Z1312⟩,(R u70 Z1947 70),Z2623⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2815,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z898,Z3675,Z898,Z898⟩,⟨Z1460,(R Z4130 u62 62),Z1460,Z1460⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z411 65),(R u57 Z2919 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1037,Z3875,Z1037,Z1037⟩,Z1585,Z2317⟩,⟨⟨Z538,Z3318,Z538,Z538⟩,⟨Z1198,Z3959,Z1198,Z1198⟩,(R Z1797 u100 100),(R u48 Z2445 48)⟩,⟨⟨(R u7 Z691 7),Z3489,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1346,Z4037,Z1346,Z1346⟩,Z1979,(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2840,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3735,Z933,Z933⟩,⟨Z1509,Z4161,Z1509,Z1509⟩,Z2198⟩,⟨⟨Z450,(R u57 (R u50 Z2955 50) 57),Z450,Z450⟩,⟨(R u6 Z1076 6),Z3903,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R Z2354 u62 62)⟩,⟨⟨Z569,Z3357,Z569,Z569⟩,⟨(R u57 Z1232 57),Z3979,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z730 71),Z3540,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1373 u123 123),Z4058,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u48 (R u36 Z2022 36) 48),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u50 Z2754 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z3589,Z814,Z814⟩,⟨Z1414,Z4084,Z1414,Z1414⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z312 71),Z2868,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z976,Z3787,Z976,Z976⟩,Z1546,(R u48 (R u36 Z2234 36) 48)⟩,⟨⟨Z493,Z3204,Z493,Z493⟩,⟨(R u7 Z1124 7),Z3929,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u50 (R u36 Z1696 36) 50),(R u48 Z2389 48)⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,⟨Z1293,Z4005,Z1293,Z1293⟩,(R u6 Z1915 6),(R u50 Z2564 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2802 u114 114),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u50 Z858 50),Z3645,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,Z2141⟩,⟨⟨(R u1 Z377 1),Z2904,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,Z1570,Z2299⟩,⟨⟨Z524,Z3234,Z524,Z524⟩,⟨Z1158,Z3945,Z1158,Z1158⟩,(R u36 Z1752 36),(R Z2429 u112 112)⟩,⟨⟨(R u70 Z661 70),Z3463,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4022,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1952,Z2630⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2820,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z903,Z3708,Z903,Z903⟩,⟨Z1468,Z4136,Z1468,Z1468⟩,(R Z2169 u122 122)⟩,⟨⟨Z424,(R u57 Z2923 57),Z424,Z424⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,Z1616,(R Z2325 u125 125)⟩,⟨⟨Z552,Z3322,Z552,Z552⟩,⟨Z1207,Z3967,Z1207,Z1207⟩,(R u36 Z1806 36),(R u48 Z2455 48)⟩,⟨⟨(R u7 Z701 7),Z3508,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1350,Z4043,Z1350,Z1350⟩,(R u71 Z1994 71),(R u50 (R u36 Z2659 36) 50)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2845,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3749,Z942,Z942⟩,⟨Z1513,(R (R Z4165 u60 60) u62 62),Z1513,Z1513⟩,Z2205⟩,⟨⟨Z457,(R u57 Z3012 57),Z457,Z457⟩,⟨(R u70 Z1089 70),Z3907,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨(R u121 Z1249 121),Z3983,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨(R u48 Z746 48),Z3563,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1378,Z4062,Z1378,Z1378⟩,(R (R Z2059 u100 100) u112 112),Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u50 Z2765 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z828 65),Z3598,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1418,(R Z4088 u62 62),Z1418,Z1418⟩,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3801,Z981,Z981⟩,Z1552,Z2252⟩,⟨⟨Z501,(R (R Z3208 u125 125) u128 128),Z501,Z501⟩,⟨(R u7 Z1130 7),(R Z3933 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 (R u36 Z1705 36) 50),Z2394⟩,⟨⟨(R Z627 u69 69),Z3432,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1297,(R Z4009 u60 60),Z1297,Z1297⟩,(R u6 Z1925 6),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2807,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,Z3656,Z872,Z872⟩,⟨Z1450,(R Z4120 u60 60),Z1450,Z1450⟩,Z2145⟩,⟨⟨Z391,(R Z2909 u128 128),Z391,Z391⟩,⟨Z1013,Z3837,Z1013,Z1013⟩,Z1575,Z2303⟩,⟨⟨Z528,Z3257,Z528,Z528⟩,⟨Z1170,Z3949,Z1170,Z1170⟩,Z1772,(R Z2433 u112 112)⟩,⟨⟨(R u70 Z670 70),Z3470,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1330,Z4028,Z1330,Z1330⟩,(R u7 Z1967 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2829,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z916,Z3715,Z916,Z916⟩,⟨(R Z1478 u125 125),Z4153,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2188⟩,⟨⟨Z433,(R u57 Z2927 57),Z433,Z433⟩,⟨(R Z1056 u69 69),Z3895,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1625,Z2329⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨Z1214,Z3971,Z1214,Z1214⟩,(R u36 Z1824 36),(R u48 Z2459 48)⟩,⟨⟨(R u71 Z714 71),Z3514,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1356,Z4047,Z1356,Z1356⟩,(R u71 Z2002 71),Z2678⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2850,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z3760,Z950,Z950⟩,Z1518,(R Z2217 u123 123)⟩,⟨⟨Z468,Z3098,Z468,Z468⟩,⟨(R u70 Z1097 70),Z3911,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1661,(R Z2376 u112 112)⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨(R u121 Z1257 121),Z3987,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨Z771,Z3569,Z771,Z771⟩,⟨Z1402,Z4067,Z1402,Z1402⟩,(R u57 Z2067 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z835 65),Z3606,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1422,(R Z4093 u32 32),Z1422,Z1422⟩,Z2122⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z989,Z3808,Z989,Z989⟩,Z1561,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z507,Z3216,Z507,Z507⟩,⟨(R u71 Z1144 71),Z3937,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1742 u100 100) u114 114),Z2401⟩,⟨⟨(R Z632 u69 69),Z3437,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1303,Z4013,Z1303,Z1303⟩,(R u70 Z1940 70),Z2617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z894 u114 114),Z3663,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1455,Z4126,Z1455,Z1455⟩,Z2154⟩,⟨⟨(R u65 Z403 65),(R u57 Z2915 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,Z2309⟩,⟨⟨Z533,(R (R Z3262 u123 123) u128 128),Z533,Z533⟩,⟨(R Z1189 u32 32),(R Z3953 u32 32),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1789,(R u48 Z2439 48)⟩,⟨⟨(R u70 Z677 70),Z3479,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1339,Z4032,Z1339,Z1339⟩,(R u7 Z1974 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2836,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3721,Z926,Z926⟩,⟨Z1486,Z4157,Z1486,Z1486⟩,Z2193⟩,⟨⟨Z442,(R u121 Z2943 121),Z442,Z442⟩,⟨(R u6 Z1065 6),Z3899,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1636 u128 128),Z2334⟩,⟨⟨Z563,Z3337,Z563,Z563⟩,⟨(R u57 Z1225 57),(R Z3975 u62 62),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z723 71),Z3522,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,Z4052,Z1365,Z1365⟩,Z2011,(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2856,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z957,Z3775,Z957,Z957⟩,Z1523,(R Z2222 u123 123)⟩,⟨⟨Z474,(R (R Z3102 u122 122) u123 123),Z474,Z474⟩,⟨(R u70 Z1103 70),Z3917,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),(R Z2381 u112 112)⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨Z1263,Z3993,Z1263,Z1263⟩,(R Z1900 u69 69),(R u50 Z2547 50)⟩,⟨⟨(R Z791 u112 112),Z3575,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1406,Z4073,Z1406,Z1406⟩,(R u57 Z2076 57),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2751 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3583,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1411,Z4079,Z1411,Z1411⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z309 71),Z2862,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z973,Z3783,Z973,Z973⟩,Z1533,(R u48 (R u36 Z2228 36) 48)⟩,⟨⟨Z484,(R u57 Z3122 57),Z484,Z484⟩,⟨(R u7 Z1118 7),Z3922,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1687,(R u48 Z2386 48)⟩,⟨⟨Z610,Z3415,Z610,Z610⟩,⟨Z1290,Z3998,Z1290,Z1290⟩,(R u6 Z1909 6),(R u50 Z2561 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2794,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z849 50),Z3629,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1431,(R (R Z4100 u32 32) u62 62),Z1431,Z1431⟩,Z2138⟩,⟨⟨(R u1 Z370 1),Z2897,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3827,Z1000,Z1000⟩,Z1566,Z2281⟩,⟨⟨Z519,Z3231,Z519,Z519⟩,⟨(R u71 Z1153 71),Z3942,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1748 36),Z2424⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1317 u122 122),Z4018,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1949 70),Z2624⟩⟩,⟨⟨⟨Z162,Z2817,Z162,Z162⟩,⟨Z899,Z3682,Z899,Z899⟩,⟨Z1462,Z4131,Z1462,Z1462⟩,(R Z2166 u122 122)⟩,⟨⟨(R u65 Z412 65),(R u57 Z2920 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1039,Z3880,Z1039,Z1039⟩,Z1586,Z2320⟩,⟨⟨Z544,Z3319,Z544,Z544⟩,⟨Z1200,Z3960,Z1200,Z1200⟩,(R u36 Z1800 36),(R u48 Z2449 48)⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1347,Z4038,Z1347,Z1347⟩,(R u71 Z1988 71),(R u36 Z2653 36)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2841,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3737,Z935,Z935⟩,⟨Z1510,(R Z4162 u60 60),Z1510,Z1510⟩,Z2200⟩,⟨⟨Z451,(R u57 Z2956 57),Z451,Z451⟩,⟨(R u6 Z1077 6),Z3904,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z571,Z3372,Z571,Z571⟩,⟨(R u57 Z1234 57),Z3980,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1374 u123 123),Z4059,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u36 Z2023 36),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3591,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1415,Z4085,Z1415,Z1415⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 Z313 71),Z2869,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z977,Z3789,Z977,Z977⟩,Z1547,(R u48 Z2236 48)⟩,⟨⟨Z495,(R (R (R Z3205 u122 122) u125 125) u128 128),Z495,Z495⟩,⟨(R u7 Z1126 7),Z3930,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1698,(R u48 Z2390 48)⟩,⟨⟨Z619,Z3425,Z619,Z619⟩,⟨Z1294,Z4006,Z1294,Z1294⟩,(R u6 Z1920 6),(R u50 Z2565 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2804 u114 114),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u50 Z860 50),Z3652,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1442,Z4117,Z1442,Z1442⟩,Z2142⟩,⟨⟨(R u1 Z379 1),(R Z2906 u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3831,Z1004,Z1004⟩,Z1571,Z2300⟩,⟨⟨Z525,Z3235,Z525,Z525⟩,⟨Z1163,Z3946,Z1163,Z1163⟩,(R u36 Z1754 36),(R Z2430 u112 112)⟩,⟨⟨(R u70 Z664 70),Z3464,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4023,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2632⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2821,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z3710,Z905,Z905⟩,⟨Z1471,(R Z4137 u60 60),Z1471,Z1471⟩,Z2170⟩,⟨⟨Z425,(R u57 Z2924 57),Z425,Z425⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,(R Z2326 u125 125)⟩,⟨⟨Z553,Z3323,Z553,Z553⟩,⟨Z1210,Z3968,Z1210,Z1210⟩,(R u36 Z1820 36),(R u48 Z2456 48)⟩,⟨⟨(R u7 Z703 7),Z3509,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1351,Z4044,Z1351,Z1351⟩,(R u71 Z1997 71),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2846,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3756,Z945,Z945⟩,⟨Z1514,(R Z4166 u60 60),Z1514,Z1514⟩,Z2207⟩,⟨⟨Z459,(R u57 Z3013 57),Z459,Z459⟩,⟨(R u70 Z1091 70),Z3908,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨(R u121 Z1251 121),Z3984,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R u121 Z2525 121)⟩,⟨⟨(R u48 Z752 48),Z3564,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1383,Z4063,Z1383,Z1383⟩,(R (R Z2062 u100 100) u112 112),Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u50 Z2766 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3601,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1419,Z4089,Z1419,Z1419⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2882,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z984,Z3803,Z984,Z984⟩,Z1553,Z2253⟩,⟨⟨Z503,(R (R Z3209 u122 122) u125 125),Z503,Z503⟩,⟨Z1132,(R Z3934 u60 60),Z1132,Z1132⟩,(R u50 (R u36 Z1707 36) 50),Z2395⟩,⟨⟨(R Z628 u69 69),Z3433,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1298,(R Z4010 u60 60),Z1298,Z1298⟩,Z1926,Z2607⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2808,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3658,Z873,Z873⟩,⟨Z1451,(R Z4121 u62 62),Z1451,Z1451⟩,Z2147⟩,⟨⟨(R u65 Z396 65),(R Z2910 u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,Z1576,Z2304⟩,⟨⟨Z529,(R (R (R Z3258 u123 123) u125 125) u128 128),Z529,Z529⟩,⟨Z1176,Z3950,Z1176,Z1176⟩,Z1783,(R u48 Z2436 48)⟩,⟨⟨(R u70 Z673 70),Z3471,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1332,(R Z4029 u60 60),Z1332,Z1332⟩,(R u7 Z1968 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2833,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z919,Z3716,Z919,Z919⟩,⟨(R Z1479 u125 125),Z4154,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2190⟩,⟨⟨Z434,(R u57 Z2928 57),Z434,Z434⟩,⟨Z1057,Z3896,Z1057,Z1057⟩,Z1627,(R u48 Z2330 48)⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1216,Z3972,Z1216,Z1216⟩,(R u36 Z1825 36),(R u48 Z2460 48)⟩,⟨⟨(R u71 Z717 71),Z3515,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1359,Z4048,Z1359,Z1359⟩,(R u71 Z2003 71),Z2680⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2853,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z3761,Z951,Z951⟩,Z1519,(R Z2219 u123 123)⟩,⟨⟨Z469,(R (R (R Z3099 u122 122) u123 123) u128 128),Z469,Z469⟩,⟨(R u70 Z1099 70),Z3912,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨Z583,Z3385,Z583,Z583⟩,⟨(R u121 Z1258 121),Z3988,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨Z777,Z3570,Z777,Z777⟩,⟨Z1403,Z4068,Z1403,Z1403⟩,(R u57 Z2070 57),Z2732⟩⟩⟩,⟨⟨⟨⟨Z35,Z2783,Z35,Z35⟩,⟨(R u65 Z837 65),Z3609,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1423,(R Z4096 u32 32),Z1423,Z1423⟩,Z2124⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z990,Z3817,Z990,Z990⟩,Z1562,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z510,Z3219,Z510,Z510⟩,⟨(R u71 Z1146 71),Z3938,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1743 u100 100) u114 114),Z2419⟩,⟨⟨Z633,Z3439,Z633,Z633⟩,⟨Z1306,Z4014,Z1306,Z1306⟩,(R u70 Z1941 70),Z2618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2812,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z895 u114 114),Z3665,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1456,Z4127,Z1456,Z1456⟩,Z2156⟩,⟨⟨(R u65 Z405 65),(R u57 Z2916 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,Z1582,Z2311⟩,⟨⟨Z534,(R (R Z3263 u123 123) u125 125),Z534,Z534⟩,⟨Z1190,(R Z3954 u32 32),Z1190,Z1190⟩,(R Z1794 u100 100),(R u48 Z2442 48)⟩,⟨⟨(R u70 Z679 70),Z3483,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1341,Z4033,Z1341,Z1341⟩,(R u7 Z1976 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2837,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3722,Z928,Z928⟩,⟨Z1487,Z4158,Z1487,Z1487⟩,Z2194⟩,⟨⟨Z443,(R u121 Z2944 121),Z443,Z443⟩,⟨(R u6 Z1069 6),Z3900,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1637 u128 128),Z2336⟩,⟨⟨Z564,Z3339,Z564,Z564⟩,⟨(R u57 Z1226 57),(R Z3976 u62 62),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z726 71),Z3524,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1370 u123 123),Z4053,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u48 (R u36 Z2016 36) 48),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2857,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z958,Z3776,Z958,Z958⟩,Z1525,Z2223⟩,⟨⟨Z477,(R (R Z3104 u122 122) u128 128),Z477,Z477⟩,⟨Z1105,Z3918,Z1105,Z1105⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z599,Z3401,Z599,Z599⟩,⟨Z1269,Z3994,Z1269,Z1269⟩,(R Z1901 u69 69),(R u50 Z2551 50)⟩,⟨⟨Z792,Z3577,Z792,Z792⟩,⟨Z1407,(R Z4074 u60 60),Z1407,Z1407⟩,(R u57 Z2078 57),Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
