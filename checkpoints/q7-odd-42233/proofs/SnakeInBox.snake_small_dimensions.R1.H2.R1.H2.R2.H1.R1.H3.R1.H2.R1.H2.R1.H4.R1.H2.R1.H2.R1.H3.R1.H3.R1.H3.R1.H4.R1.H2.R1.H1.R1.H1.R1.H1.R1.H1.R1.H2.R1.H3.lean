import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139100906021037) (lf 141302345490641) (lf 3342673)) (node (lf 6641530511650192507012) (lf 7896134315035445444742) (lf 66528037642313) (lf 15435874309)) (node (lf 2617548835) (lf 101553901283135817486237712) (lf 62129856897071) (lf 442408)) (node (lf 12819226791) (lf 8265118743802991411352) (lf 745531) (lf 119860995244116))) (node (node (lf 319495) (lf 1144019321196232862) (lf 15772442819) (lf 3514795)) (node (lf 963857191877664902) (lf 128106595131529) (lf 1080992019110461640) (lf 13422878792)) (node (lf 125906229436579) (lf 120960776315076) (lf 140203773485231) (lf 109963242962996)) (node (lf 12550824083) (lf 105181121531399715726917660) (lf 140754603065534) (lf 138552827412566))) (node (node (lf 1302663) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 3482023)) (node (lf 2214830101) (lf 1053955576194228418) (lf 68727060930667) (lf 1187880)) (node (lf 129204361732267) (lf 122060220711062) (lf 132507192074449) (lf 14630469686)) (node (lf 3691323417) (lf 9298167940976408625308) (lf 1157564759124345056) (lf 131956697071716))) (node (node (lf 12013707411) (lf 1630279) (lf 1908841) (lf 3359103)) (node (lf 10805829783) (lf 7449731143) (lf 139104127639725) (lf 98966247473176)) (node (lf 15906218155) (lf 53332287234073) (lf 206716307046488) (lf 128655343566906)) (node (lf 103916399583387) (lf 122610245099679) (lf 3162383) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 851282596235411612) (lf 9445746397716005191888) (lf 3473749)) (node (lf 7822230220957885309060) (lf 1646665) (lf 132506789404901) (lf 16643981317)) (node (lf 11476983971) (lf 8265082710607389065360) (lf 140203907735787) (lf 14362001448)) (node (lf 1450033) (lf 121510733373595) (lf 141304224653501) (lf 128657088397396))) (node (node (lf 1368199) (lf 13356277955) (lf 1603340847951945796) (lf 3457381)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 130307900137643) (lf 15301927012)) (node (lf 1026919682161262724) (lf 990910679573102740) (lf 9372026984762366017710) (lf 123157382692916)) (node (lf 103915996881045) (lf 123709890977949) (lf 141304359002361) (lf 128657491050586))) (node (node (lf 1695903) (lf 117111747289283) (lf 1612349146718330918) (lf 3408249)) (node (lf 10537361557) (lf 7315628109) (lf 68727060930661) (lf 13422362641)) (node (lf 102816082649251) (lf 66526426882133) (lf 141303419314385) (lf 15704342582)) (node (lf 434201) (lf 53332690001999) (lf 3187075) (lf 128658296356966))) (node (node (lf 801725406134829203) (lf 56630687948871) (lf 57731273498665) (lf 3506559)) (node (lf 12819095707) (lf 16040730831) (lf 139104127590605) (lf 116558433779736)) (node (lf 15906218149) (lf 136903762043081) (lf 17181909208) (lf 139650460008506)) (node (lf 102816351084699) (lf 140202699579551) (lf 3326245) (lf 102816351084699)))) (node (node (node (lf 172037) (lf 1135011022027194524) (lf 9445746396616225063072) (lf 3424599)) (node (lf 47832446984211) (lf 99135754527527676485861384) (lf 132506789404873) (lf 17046683653)) (node (lf 8338730055520019054755) (lf 1744981) (lf 132507192058063) (lf 15435874344)) (node (lf 132503030849709) (lf 999920078253801626) (lf 140754468700348) (lf 139652204838996))) (node (node (lf 684626317392527492) (lf 15235342531) (lf 130307497681093) (lf 3408231)) (node (lf 120407194837147) (lf 129206509478091) (lf 129207851638955) (lf 15704580202)) (node (lf 56628540137507) (lf 1540279456911376406) (lf 9372022478413690945710) (lf 131953475846196)) (node (lf 846776247694688404) (lf 139103053766861) (lf 141304358969569) (lf 126458870415456))) (node (node (lf 270353) (lf 125907840344261) (lf 128108608643271) (lf 3506553)) (node (lf 12684894365) (lf 15906480331) (lf 132507057873125) (lf 15033573472)) (node (lf 837765199746654370) (lf 53332287348761) (lf 9445818464107210014896) (lf 17046683702)) (node (lf 991273) (lf 123710025195735) (lf 3482023) (lf 139653412798566))) (node (node (lf 99516071190675) (lf 118210990497987) (lf 66527500755017) (lf 1089590)) (node (lf 14966841503) (lf 14966972615) (lf 8855504637150434525356) (lf 125354526933016)) (node (lf 7449468967) (lf 136903762026697) (lf 1024107) (lf 123158724870216)) (node (lf 846779546229620890) (lf 1843297) (lf 3195205) (lf 846779546229620890)))) (node (node (node (lf 1220741) (lf 140200551866527) (lf 15369789603) (lf 3375457)) (node (lf 118208171548823) (lf 128107668906183) (lf 136904835899593) (lf 12080701492)) (node (lf 55528357437477) (lf 12544200349672429617172) (lf 140203773485287) (lf 16912449576)) (node (lf 12550840499) (lf 53332555817045) (lf 141304358887615) (lf 126458199326806))) (node (node (lf 1679517) (lf 55531042021443) (lf 130307497435301) (lf 3375473)) (node (lf 120409073901723) (lf 120410416439491) (lf 1062978719843958954) (lf 16912539772)) (node (lf 95668720124038) (lf 122060287959238) (lf 13577312605488242360368) (lf 12482723894)) (node (lf 3691421721) (lf 139103053717709) (lf 141304224686305) (lf 138553498501216))) (node (node (lf 1450129) (lf 8412634141899923931268) (lf 1071984270166999206) (lf 3416479)) (node (lf 14832607389) (lf 14832738501) (lf 139104127639781) (lf 16643981329)) (node (lf 7315234853) (lf 66526963769429) (lf 9445818463007429755056) (lf 119859250413626)) (node (lf 105016045559979) (lf 140202833862871) (lf 3178765) (lf 139653681234026))) (node (node (lf 117110136283283) (lf 118211393151171) (lf 62129454227529) (lf 14362001413)) (node (lf 6509830169) (lf 62128917192783) (lf 62129856929895) (lf 136349643374616)) (node (lf 16040468655) (lf 123709622395033) (lf 1040475) (lf 131954818023496)) (node (lf 8389107757) (lf 12986944727638820388896) (lf 3408201) (lf 8389107757))))) (node (node (node (node (lf 1204359) (lf 139100906021021) (lf 141302345474265) (lf 3375445)) (node (lf 7822122132367603810436) (lf 8486430125394151096454) (lf 66528037642281) (lf 15436128358)) (node (lf 11208532131) (lf 132506252353743) (lf 69826438324327) (lf 12482723880)) (node (lf 16040452263) (lf 1794139) (lf 2072701) (lf 123159530176596))) (node (node (lf 581639) (lf 139650795946142) (lf 15772442787) (lf 3375461)) (node (lf 963857191810515078) (lf 8560262142083443769540) (lf 1117020816129425608) (lf 14228185172)) (node (lf 125906229502117) (lf 120960776315028) (lf 140203773452495) (lf 116560312827956)) (node (lf 837768498751226002) (lf 123709890978005) (lf 140754602934462) (lf 139652339056726))) (node (node (lf 1433735) (lf 112713432342723) (lf 1062977070777794724) (lf 3506545)) (node (lf 6241394717) (lf 1679437) (lf 62129722712109) (lf 12080783412)) (node (lf 102815948431523) (lf 1777753) (lf 132507192074417) (lf 15033172022)) (node (lf 8120623145) (lf 1826911) (lf 1157564758855909600) (lf 136354743648356))) (node (node (lf 10403111059) (lf 47834058006599) (lf 62129454243941) (lf 3383707)) (node (lf 12819112095) (lf 7449862223) (lf 139104396091621) (lf 10200989720)) (node (lf 12685025453) (lf 136903762043093) (lf 141303956185305) (lf 131953878499386)) (node (lf 105015911276715) (lf 140202699612367) (lf 3211535) (lf 139654620758136)))) (node (node (node (lf 1597587) (lf 1135011022429913260) (lf 8302034753247350751392) (lf 3490133)) (node (lf 1237015) (lf 99135754527527676485877828) (lf 136904835916005) (lf 16644087928)) (node (lf 12013854883) (lf 8855378520966094717072) (lf 132507192090831) (lf 14630469672)) (node (lf 7583703087) (lf 122610245001371) (lf 141304224522429) (lf 131955623329876))) (node (node (lf 1630343) (lf 13624713411) (lf 1603340847951945764) (lf 3506533)) (node (lf 972861642219094152) (lf 8560262142083443753096) (lf 131407411962059) (lf 15435874311)) (node (lf 1026919682631049348) (lf 1761367) (lf 8855513644349823500462) (lf 125356405981236)) (node (lf 103366241173668) (lf 121510733455565) (lf 141304359002353) (lf 138553095848026))) (node (node (lf 1695919) (lf 125907840311491) (lf 1612345848116068390) (lf 3424633)) (node (lf 12684861595) (lf 14027432139) (lf 62129722662989) (lf 14227767313)) (node (lf 129204361715875) (lf 48934106603545) (lf 141303419314353) (lf 16107044918)) (node (lf 991285) (lf 69825498701911) (lf 3195139) (lf 131956831289446))) (node (node (lf 1220629) (lf 98530627489893313900199942) (lf 66528037642343) (lf 10201636888)) (node (lf 14966579355) (lf 13893198023) (lf 139104127590573) (lf 117657945423896)) (node (lf 15906349229) (lf 136903762043033) (lf 16712007896) (lf 116561655005256)) (node (lf 855787295844221098) (lf 8265145767599913156766) (lf 3162407) (lf 855787295844221098)))) (node (node (node (lf 303109) (lf 1564735) (lf 15504023779) (lf 3473751)) (node (lf 47832447049751) (lf 119310502125765) (lf 136904835915977) (lf 17046741118)) (node (lf 1351717) (lf 1531274456747122756) (lf 132507192058031) (lf 15704342568)) (node (lf 97318457409680) (lf 120960977551514) (lf 139104060407996) (lf 119861129461846))) (node (node (lf 900799099506311300) (lf 15235375299) (lf 130307766132933) (lf 3424615)) (node (lf 102814874558611) (lf 120410282221763) (lf 1071986469458690250) (lf 16107044871)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 1974385) (lf 136351522422836)) (node (lf 103366241058964) (lf 139103053766813) (lf 141304358904033) (lf 128657893703776))) (node (node (lf 663569) (lf 125908377215173) (lf 131407277777095) (lf 3187075)) (node (lf 14832378013) (lf 14027432133) (lf 139104396091627) (lf 15435874321)) (node (lf 1053937981860438178) (lf 66526426882121) (lf 8892402629997261095088) (lf 109963645616186)) (node (lf 991257) (lf 123710025195727) (lf 3514795) (lf 131957099724906))) (node (node (lf 117108257235091) (lf 127007083520195) (lf 66527500754985) (lf 12483338298)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 9298240007368015970476) (lf 126454038577176)) (node (lf 11879702699) (lf 119311307448473) (lf 1024091) (lf 125357748158536)) (node (lf 855786745484361882) (lf 12986944728738600517712) (lf 3342661) (lf 855786745484361882)))) (node (node (node (lf 1351813) (lf 105015844126878) (lf 15772475619) (lf 3408225)) (node (lf 118208171532435) (lf 119311039013061) (lf 136905372803273) (lf 1105974)) (node (lf 55528894308389) (lf 121510599237829) (lf 131407411994831) (lf 17046683688)) (node (lf 12148170915) (lf 53332555767885) (lf 141304358756543) (lf 128657222615126))) (node (node (lf 1679533) (lf 55531042054213) (lf 1062977070778040516) (lf 3408241)) (node (lf 120409073868947) (lf 129207314800843) (lf 1071985919098699946) (lf 17046683655)) (node (lf 126455045701766) (lf 122060287959190) (lf 13577312604388730732592) (lf 13422362678)) (node (lf 450601) (lf 139103053717661) (lf 141303956250849) (lf 139653010145376))) (node (node (lf 1712273) (lf 8412670170696942895236) (lf 1044962122311188646) (lf 3441021)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 130307900350669) (lf 16912449553)) (node (lf 11879686315) (lf 53332287332377) (lf 1859763) (lf 123157785346106)) (node (lf 105016045559963) (lf 140202833862863) (lf 3195149) (lf 136355548954736))) (node (node (lf 99516339658901) (lf 127007486173379) (lf 62129454227497) (lf 14362386518)) (node (lf 725166411895472272) (lf 53331750395977) (lf 69826572574827) (lf 138548666662936)) (node (lf 11745452199) (lf 136904298930329) (lf 1040443) (lf 138551887888456)) (node (lf 103916399665325) (lf 123710025212113) (lf 3457353) (lf 103916399665325))))) (node (node (node (node (lf 1335431) (lf 139100905971885) (lf 141302345474257) (lf 3391829)) (node (lf 7822230218758660702340) (lf 8486466157489772093574) (lf 62129453998121) (lf 15704563818)) (node (lf 11476967587) (lf 132506252353741) (lf 69826438291503) (lf 13422362664)) (node (lf 16040583343) (lf 122610379350219) (lf 1711436585126035516) (lf 125358553464916))) (node (node (lf 1122439) (lf 1144019321196232862) (lf 8634112179769926238370) (lf 3391845)) (node (lf 88520954929301) (lf 8560226109437932765320) (lf 1117024664621465800) (lf 14362402902)) (node (lf 810742502000967812) (lf 118761551593620) (lf 140203773452463) (lf 117659824472116)) (node (lf 1482805) (lf 123709890977997) (lf 1153061708313116862) (lf 123159932829786))) (node (node (lf 1695879) (lf 117111478853827) (lf 1892455) (lf 3252619)) (node (lf 6241361941) (lf 5436448837) (lf 68726792478821) (lf 1187894)) (node (lf 129204227498147) (lf 53332287348821) (lf 141303419347177) (lf 15301640246)) (node (lf 8120623129) (lf 53332690034775) (lf 1157563659344281824) (lf 138553766936676))) (node (node (lf 12013723795) (lf 56630687899719) (lf 66527500755045) (lf 3441023)) (node (lf 14966595743) (lf 14027448523) (lf 139104396091597) (lf 102264782405656)) (node (lf 15906250925) (lf 119311441764505) (lf 140754200363224) (lf 136351925076026)) (node (lf 105015911276699) (lf 140202699612319) (lf 3244303) (lf 139654889193596)))) (node (node (node (lf 1597603) (lf 1135011022429913244) (lf 9445746397716005126304) (lf 3359063)) (node (lf 47832447000599) (lf 99135754527523827993837576) (lf 128108608659657) (lf 16912449541)) (node (lf 15235080355) (lf 8855446076609906966672) (lf 132507192090799) (lf 15033172008)) (node (lf 7583703085) (lf 122060556427466) (lf 140754468831452) (lf 136353669906516))) (node (node (lf 1122313) (lf 15235326147) (lf 1603338648727093284) (lf 3539301)) (node (lf 972865490711134344) (lf 113813212455107) (lf 131407411962027) (lf 15436144742)) (node (lf 56628540153895) (lf 1540282755513507910) (lf 9372026984762365821102) (lf 126455917625396)) (node (lf 103366241173652) (lf 139103053766869) (lf 141304359002337) (lf 139652607492186))) (node (node (lf 927837191354318982) (lf 125908377182403) (lf 13208364209916567142438) (lf 3449251)) (node (lf 14832345243) (lf 13758980293) (lf 62129722662957) (lf 14362001425)) (node (lf 129205167055019) (lf 53332287348809) (lf 132506789224625) (lf 16643981366)) (node (lf 3557105689) (lf 53332690001951) (lf 3219847) (lf 136354877866086))) (node (node (lf 46732801155093) (lf 98531217785703672605851654) (lf 62129454243913) (lf 1089576)) (node (lf 12819095703) (lf 14966972619) (lf 9298240007368016167116) (lf 119856968712216)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 140754200363224) (lf 117661166649416)) (node (lf 855787295844221082) (lf 9371954918371161129118) (lf 3522869) (lf 855787295844221082)))) (node (node (node (lf 565253) (lf 8523341879) (lf 15772459235) (lf 3490135)) (node (lf 87421443301523) (lf 128106595147973) (lf 136905372803301) (lf 10201653272)) (node (lf 55528088969251) (lf 1531274456747122708) (lf 140203907735759) (lf 16107044904)) (node (lf 131953275027600) (lf 122060489179290) (lf 1720444884026638398) (lf 123159664394326))) (node (node (lf 9887797121271134814212) (lf 1017924579749298371) (lf 130307766132901) (lf 3457383)) (node (lf 120409073885339) (lf 129206375243971) (lf 1071986469458690218) (lf 16107233392)) (node (lf 88858040197222780681601030) (lf 122610110881991) (lf 13577312605488510992464) (lf 138550545711156)) (node (lf 450613) (lf 139103322218701) (lf 141304224751857) (lf 131956428636256))) (node (node (lf 1187977) (lf 125908377247941) (lf 128108608413863) (lf 3219847)) (node (lf 12684861589) (lf 14832771277) (lf 132507057873101) (lf 15704342545)) (node (lf 1053944579064422562) (lf 48934106505241) (lf 9445818464107209818288) (lf 116560715481146)) (node (lf 8120508441) (lf 140202833862875) (lf 3547567) (lf 136355146301546))) (node (node (lf 99516339626131) (lf 118211393167559) (lf 57731273269289) (lf 13422862408)) (node (lf 6509830175) (lf 16040845519) (lf 9298240007367613317292) (lf 128653061865496)) (node (lf 11879702695) (lf 136903762026649) (lf 1024059) (lf 126457259802696)) (node (lf 1548349) (lf 12986944728738600517664) (lf 3227975) (lf 1548349)))) (node (node (node (lf 1613957) (lf 139650796044462) (lf 15504007363) (lf 3440993)) (node (lf 711652314142883974) (lf 128107132035269) (lf 9150666052579048063176) (lf 12482723847)) (node (lf 88253503491431971867082756) (lf 119311307415701) (lf 131407411994799) (lf 12080037940)) (node (lf 12148170899) (lf 68725987057749) (lf 140203773386943) (lf 131955757547606))) (node (node (lf 918828892453732484) (lf 55531042086981) (lf 1062977070778040484) (lf 3441009)) (node (lf 837756402579759250) (lf 129207314768067) (lf 1941613) (lf 17046757502)) (node (lf 126455515504774) (lf 118761685827734) (lf 132507192107241) (lf 14227767350)) (node (lf 450585) (lf 8265136760400524181660) (lf 1157564759124410608) (lf 126459138850916))) (node (node (lf 10134659219) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3473789)) (node (lf 1302559) (lf 15906611405) (lf 130307900350637) (lf 17046683665)) (node (lf 11611234469) (lf 66526426865737) (lf 1851570) (lf 125356808634426)) (node (lf 103916399648939) (lf 122610245099727) (lf 3244301) (lf 138554572243056))) (node (node (lf 117110136316053) (lf 127008023044291) (lf 66527500738601) (lf 15033475168)) (node (lf 1008894837821505680) (lf 62128917192781) (lf 62129856929871) (lf 139648178307096)) (node (lf 12819226795) (lf 136903761928345) (lf 876635) (lf 139651399532616)) (node (lf 103916399665309) (lf 141302345490653) (lf 3490121) (lf 103916399665309))))) (node (node (node (node (lf 1597575) (lf 139100905971869) (lf 141302345474209) (lf 3424597)) (node (lf 7822230220957683957892) (lf 8486466157489704943750) (lf 66527500509225) (lf 16107217008)) (node (lf 15235063971) (lf 132506252353737) (lf 132507192090855) (lf 14227767336)) (node (lf 8781505959783715651750) (lf 122610379350171) (lf 141304224653533) (lf 126458065109076))) (node (node (lf 1237127) (lf 4765294659) (lf 1876069) (lf 3424613)) (node (lf 720660063086346376) (lf 8560262138234951729288) (lf 1117024664621449416) (lf 15033491552)) (node (lf 1026915284114751620) (lf 120960574849172) (lf 9372026984762366017742) (lf 119858847760436)) (node (lf 1387141674136010772) (lf 139103322218715) (lf 140203706269886) (lf 126458467762266))) (node (node (lf 1433759) (lf 125907571876035) (lf 1612349146718330950) (lf 3375481)) (node (lf 10805813403) (lf 6241755205) (lf 59930565189709) (lf 12482723857)) (node (lf 129205167038635) (lf 48934106603593) (lf 132507057856721) (lf 15435874358)) (node (lf 434217) (lf 69825498701915) (lf 3162371) (lf 139653278580836))) (node (node (lf 12013756563) (lf 56630687883331) (lf 57731273498697) (lf 3473791)) (node (lf 10671579287) (lf 14966989007) (lf 139104396091565) (lf 109961363914776)) (node (lf 12684992677) (lf 136904298930391) (lf 17181909224) (lf 138550948364346)) (node (lf 105015911211163) (lf 140202699579599) (lf 3195157) (lf 105015911211163)))) (node (node (node (lf 873787397950718084) (lf 1135011022429847708) (lf 9445746397715736690848) (lf 3408215)) (node (lf 47830836371475) (lf 99135754527527676485877768) (lf 136905372803303) (lf 16912523388)) (node (lf 15235113123) (lf 8855446076609772716176) (lf 140203907735783) (lf 15301640232)) (node (lf 7583703081) (lf 122060556427418) (lf 140754468831420) (lf 138552693194836))) (node (node (lf 40134926082057) (lf 13624729795) (lf 128108474425541) (lf 3359079)) (node (lf 972865490711117960) (lf 120410416455883) (lf 131407411765419) (lf 15704342535)) (node (lf 56628003266595) (lf 1540282755513507862) (lf 9372026984762097385646) (lf 128654940913716)) (node (lf 99517749035156) (lf 121510733455517) (lf 141304358969585) (lf 125359358771296))) (node (node (lf 139273) (lf 117111747322053) (lf 131407277777123) (lf 3473785)) (node (lf 10805813397) (lf 14832738507) (lf 68727060930605) (lf 15033171985)) (node (lf 129205167022243) (lf 66526963769431) (lf 9445818464107210014928) (lf 16912449590)) (node (lf 335897) (lf 69825364451415) (lf 3449251) (lf 138553901154406))) (node (node (lf 83417800140907063963435012) (lf 113812943986883) (lf 62129454243881) (lf 12080685108)) (node (lf 14966579351) (lf 16040714443) (lf 9298240007368016167084) (lf 123155503644696)) (node (lf 1433647) (lf 123709622493337) (lf 1040509) (lf 119860189937736)) (node (lf 855787295844155546) (lf 9371954918370892693662) (lf 3350935) (lf 855787295844155546)))) (node (node (node (lf 1122437) (lf 140200551866543) (lf 15369789635) (lf 3342685)) (node (lf 118207768879251) (lf 119311039013063) (lf 132506789388489) (lf 1105960)) (node (lf 55528357404707) (lf 1531272257522401300) (lf 140203907735727) (lf 16643981352)) (node (lf 131953275011216) (lf 1810525) (lf 141304358887647) (lf 125358687682646))) (node (node (lf 1417373) (lf 1613893) (lf 128108474179749) (lf 3506535)) (node (lf 102815008776339) (lf 129207314784459) (lf 1071986469458493610) (lf 16644104312)) (node (lf 127005338427555) (lf 122610110881943) (lf 13577312605488510992432) (lf 139650057355316)) (node (lf 3691421737) (lf 139103322218653) (lf 141304224751841) (lf 136354475212896))) (node (node (lf 1319057) (lf 7822338331541218279556) (lf 1071984270166999238) (lf 3391869)) (node (lf 14832345237) (lf 15906513101) (lf 132507057873069) (lf 16107044881)) (node (lf 1417261) (lf 53332287332425) (lf 9445818464106941382832) (lf 117660227125306)) (node (lf 105016045559987) (lf 123710025195679) (lf 3383707) (lf 138554169589866))) (node (node (lf 117108525670547) (lf 127007486189767) (lf 66528037642341) (lf 14228168788)) (node (lf 6509830173) (lf 8781650092566125297862) (lf 1957999) (lf 131951596797976)) (node (lf 12819243183) (lf 136904298930377) (lf 1040491) (lf 128656283091016)) (node (lf 8389107765) (lf 12986944728738332016672) (lf 3375433) (lf 8389107765)))) (node (node (node (lf 188423) (lf 139650796044446) (lf 15504007331) (lf 3490145)) (node (lf 963853893275631750) (lf 128107668906181) (lf 1117024664621465828) (lf 12483354682)) (node (lf 99517413499043) (lf 121510330671253) (lf 140203773485263) (lf 102266661453876)) (node (lf 12550824099) (lf 53332555767837) (lf 140754603065566) (lf 136353804124246))) (node (node (lf 9961593105864873607174) (lf 97926090784102505085681668) (lf 1044961022799544484) (lf 3457393)) (node (lf 981871590655615122) (lf 981897982156300482) (lf 62129722712165) (lf 10201735192)) (node (lf 102816082665643) (lf 999917878962077846) (lf 141303419363561) (lf 14362001462)) (node (lf 991287) (lf 9298167940976811278492) (lf 1157564759124410592) (lf 128658162139236))) (node (node (lf 10403094675) (lf 8412670172896167501956) (lf 1071983720075411622) (lf 3506557)) (node (lf 10805829787) (lf 8707854109071898132676) (lf 139104127639757) (lf 10200875032)) (node (lf 12684992683) (lf 66526963769417) (lf 2039929) (lf 126456320278586)) (node (lf 103916399648923) (lf 140202699612375) (lf 3326221) (lf 139654083887216))) (node (node (lf 117110136348821) (lf 127008023109831) (lf 57731139051561) (lf 15301910628)) (node (lf 1008894837821472912) (lf 62128917192777) (lf 69826572574823) (lf 12080021544)) (node (lf 16040452267) (lf 9150593986187843240136) (lf 876603) (lf 117661971955796)) (node (lf 139100906021045) (lf 123710025179345) (lf 3178833) (lf 139100906021045))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x248615d84b2923f0aec20d851b0965247615d82f6923712a41c94919827e061a48bc0eb03d9245626a84d7007917860a381ea807f178401f491382c2054a488c2d908810f661ec85a2921f154416b8556921b195c307485d90ba07aa2f8c6550be1242e02f80c9010d2426085810903d5191632288a4920f05740f54905829e07aa46ac1a111a920e61ef85a6900720e42b046398a6a18be31c862e89df07cc0f580cb100513b6276803b09dd240e23d88a292030eb42c88829871e0e340b580cb103600f210fc0ed01e220a210ec21f008e087247bc3bb077200f21dac3b5076e00f2478c03900760822477c5af0ac9182e17f84f908da130429a4547868a0c4a1f4c1af0356035404143e785ae0c22195c32b0d3606ec34b432b87ce1b042d7860b0b5e1b0447b83e706560fa428b81770b3e0f6447885470aaa134c47787490afa1d0247fc1bb0e0523be2d786c111ee0f9c19583e90a2e05dc2cf83d911e2151c2aa81bb09a623ba47ec74503761c3a1f4c6c107ce0fa402648f58dd2073c38343e987d203b4436832b06760dac47a48fb8de2073c38748f591de21f60e781bb0dc50cae1f386c10b5e0cac1ef85a30b3e21b443e8517009a03a4076838f072a0d041d888f491f312542b348558052215231ac517042e16821f3c3e70c6922861ab88a091ef0da442648f5845e0b02479c495088523c62a8855709ca0c22477c70b0afa1c4a2a3c54706120b542c648ed8d6e0132329c0cb0725178632985e091d708ac1604867888e219c21448e98032007419348e7862618a421648e588c608ec145883d0625238e2d4859e91c3063c29d465f8cbe174c18a464d8b0e159a303c64d0c0d237e31484288c4f193431344b189620e5246ec0790359236e25881f291b3019c05e48d78992172246ac06303d9234e2d5850f0b3d23461968447119f04cc30948ad83461572320c34d115918fe320863e919b0994465c2ff051523262b088710625231e0ce855c918b12fc21545e58bca00fa30fc6210c3d226600580bb1131230e03581ac8cc70af43ff81e90729186607c88a507ea183430c46398cc618e2460c52f096522fe0cc81ec917b01f405745cf89f2111a1afc35f090222f42e78560917b0bfc1af83f2917701e40d848b9823610aa256c4ad03e522de1b58568916b20cc30148b386d215aa3f9c3590fe522c60968448915f0d5c456c2ff07e518ce32686329157106c25948a98012002c212464b84ca08ec19685d70625173e2e7864a90d321a418a48a78b5215a2452c08d065d228e0c78536914308ec189489f90ea10aa44ec3a70b21226e160838c91330b041ca48978b56163a44ac5ab0b19224e16083928d831b040dd86c491230bfc29d488f84ca112a263c4c7047a10a2446c5b50acd1fee25f84770851176e2ed803e8bd700d43fd85ea9117217c14545d98bb200d2444c06d0629172611d84288b8f17242e3488784ca0cb2442c23b085218a4189420d84560b3412e420b841a00dc10548838a2604dc22c487384fe21ca440c2d904ad121616c825c88ff11fc242870508f61dca242c48508f21c3a43fc5130aad21f6013802b06821a9223fc47f0f8121ee209843e88ff1de423f871490f321e43ba847f0e2121e623384690e09201e1d9880686f30de4207487784ee115a43ac5cb0ac117ee32085fa90e7144422b487190761922437c167007921b6284882290d7191419646118c9a1842434c5d706591836331860c90cf20cc311486588d6218e132844690c310542ae485f8c5e198c2fb485d8ab612d232cc0bb07290fe61fc83188c0b181432c861a90b702ec0f94859802a004c216484f89ca213a42bc5230b3d182e2d0860b0b4521560c0804c87f3181c1fc85cf8b9e1872429c48f0ac921462fc86258cb21892427c4e70079213624d856490970af41c9484983fe07b2423c01500220c5a422c2550079210e1ee82bb07292106275803c8caf196432b483f87c20d022f6c2bd072917562ea85ec8c170fa428b804c8ba7174c30546298c521904304483d8bf220ee32c86048cc3198c33048399066191a41bc3df068117f62e985fc906b13642c742e384d20cb417184468c8b184432686648beb19142fa48338cc618ba418c2d9007920be11d842c905b16c4415c37b0ad1206e167881a90530d8c19d482585e62092413c14f097520960c2804c904716bc2cf482185a2058401e481f89f21ec240ec2d10725206e168858c9033077c1c74817827e07ba31ac5150b56167a2e5c6250cb21922098c093012204c2099c6410c6904c609881330003172c000481584320fa42d3481383da2046078838e901f02ec1c7480d901a1d0a2e8c5d10c5120360dd870c8baf175c306480b8e5206d43a145d78bae180a404c1250881201e1d8803c900b080c3fc4803896a12ec0b582d10079178e2d485a28bb7178c2e6c0350b9a176a400c4f90891171e2e380008fff108415e84b88ffb000401a85c70ff7194c2ec47f989c2137c01e47f785761fd61f1838c8fe711ac2b0426f84de1fc615c82348b9700fc2e586550bc51fbe2f1803e8fdb08b411584b28fd701f419247e9837e074438047e7837e072c38e446588ca1f0c3e684630fb5119623287bd08d61f02232c46508ee1f2a3dbc7b70fce1dfc1a787828fcf0d641a487948f6f1e343cf83450f6d) (ReplayFast.packedGroup 6 0x19b40dd867093ab02bc055809901f9102e20685630815274e13285ce93a318141fa49cf8476046c47349cd836e01324e5c04b0435222624982808baf0d1445285d71111272607e80df01ca0e3a4e3c2ed07252716074821a9387029c072c0e501f9270626e84db007926fe03e81ac8003099c1348000937b0814103803c9063163c2c68205040e20c2437c58f0b1a10f406c886e937702d41c949b984520a1a4dbc1ed02be07ca489c8bf03e205f448949b5831e120c29c49a3934610a24d9c47b09f610a44d8c903135f189431d49ad81ca015a368c6d1000a000c33e4965883625924d5c363067126a6073809c934f107420f866e908b0c8c19280d9108926960028007004d268e11b832093430d24197499f852a08a412c499d87460c8a462c47b02362312420c63f0a690cc62748840803f008c00f83308c0300d4300499b897e10a2036c06d062d26661158997859a09624cac98d0515244620a8911082a110421e853f092e1fb40954993875a0c8a4c8c37d0d15263e21e8441093204aa49ec0531279263630685f68d270df4349498b91060e4a4c2c9850719262622086850971030e1a682ff0c82030c1fb428d88461572017c02f0519261e0758068930b03ac1c949838192017c00c498189b2164a361c6c30006001c002865492ff0014026497d800a19d24bdc96d12a525e639784fb0e6125de2c8858f09d6201a4bac415087925ce084815092e30df44b8496d838e25b24b8c4990ac925be0e486de828b108c0a284b492db06d4380496b800e000c0144969882a13742204901805e0a4217ec4cb05fa14d2414c59110521632474c7f90b1d194e1d685910b1a05ac47489010ca61364274803d019603541c9832712cf0bb44754653875a16442c6816b11d2240432980d5007a206c1c9805f1105194e0b583ad11d20c8c193837105b6096401e822b0ca52596283845692c7073437e42fb87360bea444c35b1111258636986ab0bb50bee17d83f292bf10fc21d8169024925763e982ff0eed256e302831292b31c4c0db874892af255c3c183470ee1255e1a2834d0ed5255638d81c70e6d254e37f81bb0e392546209848b08ad253e39a81c70e3125360e3871a80a3014c02883f692971c2c0dd874092931c1c0e38722928f124c2b3423d873608f418949458fce1c5c0e38732928715ec2bc87588f4b250c4a287a5079e1e524a2c3c707961e4a4a1c7bb0f460f143d64141828212da4a0c92b04620cf249fc14f09dd24f617e82f90bb524ee2b8832f0dea02343a449398cea06fc34141d5811a0cca0e2c1c50e02075437141c5838a070c36f49378e9213143a24935826e117a499c915096524c602582ed09761a1c0a8492f8aea15c43b0492d85e20bb411a492b8056009c19e46e78dee1bcc30586e6925303bc05048d785e20a1a45cc5730ae21ea2442c7d9098a1f1a441c0eb01792206262842890fb10a42f746a38d461f4c26287c090cb0bd42978849808e0fba413c4230336157240fc04500820fba35ec53f0a8a12ca35cc5750ade1da235bc4210ab91ad607780a28d63107422b46ad903e1eca354c19b0aba041c0d54055835a06cc0cd81268067015401946a790fa1a9638081bd0dbd1a8e26084c90f7d0d3e33e834f0cf51a8611582490d311a5e004819d0d2d1a7e01c80bc8d3700ac014845e8d3312cc34384f48d0b0414342469780f21a560d781ad02ce049a349c4930ad51a3e15e82348d1712642b546878966058425d468582ba0492325c3470c95003e343800e8cf719ec35246778cee1a8a341c6710d3519fe34786ac8cfb19f435346758d161aa2339c6930d4119be342869e8cd719d434c46558cde1a5a310c66b0d29185634186548bdf19fc310404d8cda1852012c6730bdd005e00b80248067005c0194031802e00c2003c00700990016002804c8007000c026400f8d6a003a352c6a5001d1a8e351800e8d371a6c00746ad8d72003a353c6a7001d1aa635b800e8d431af4007469f8d62003a34cc6a1001d1a5e34c800e8d2b1a5400746558d5a003a310c6a9001d185634b800e8bdf1a7c00740438086003a020c041001d00ae015800e805300a40074025804a003a022c045001d009e013800e806b17bc01a45e98bde17a22f3c6550bcd177e3108614806b177c01a45dd8bba00d2239c4730e2920962118826890b119c4424131803e04c21f3c46d11ad0c3e27c886486030664424426d88d222e209ac41f11050476009811c8043008409a426b804609aa120c02304d9005600a8240847f005411f406f80a60c02008c01100dd0c3624c88b280b7016c1f3401d803a2202185c01d09090a1e0158286850300ac140428580560a12141c02b0505096e00e825a80670094019430980b60c3a0cbc05b0611064e02d830c8103016c185401980320202042c0190109020e00c8082810f0064043405980b2064a0cac059032903ee02c819680af015c07d40ff80ae03fa018c0250061095e0158824813b009c04e40a1804e028204fc027013d04f6014813c827300a409c40a3804e028a095c01d04ad022600c80888037006c09540fd80ae03f209dc0290275097600e825c84b3007412c425f803a097a093c01b024d04a600d8128824b006c092490b8032242a475c2cd11d5083600e820c924f03641e0892580760842491c2bb0719)) (q (ReplayFast.packedGroup 6 0x1b063608a1494431b045104a198d8228621dbc6c1076d28463608a108cdb1b0433649bd8d8226f2198c6c10661270636089c091d31b04474486f8d8221ba422c6c1108920a6360882892ef1b044bb46538d82194a49fc6c1127d24ce3608932800b1b0400240038d82000a003c6c1000d0ed636083b489df1b0427749158d822452427c6c1109d201e360880690431b0441042578d82095a01ec6c100791fe636087f8900b1b0440249f783e207ac07489f695831b044b58003000e0014015845c87571b041d783ab00790d961b28324957f01f40698322957b0d242b04abb882e106433a4ab98d8226f42c78169036125f6360800712f923b636083e307ca23b255bc2db05ba0c9a50fc6c1143d2ad60b58169036500c6360849300612ace36087f909692ac636082030402076c01e8807056e0e424bfc6c1000e25fa557c395106e0e34556c0cd14dd2aae10b81eb02fe169a48bc0f1122d2aa62ad845b0d62060c09c4aa7869a221a552c3ab07252a8e10a859495432a843f285730f592a862b785790f552a7e3ee856f0fbd054625c84b302fe054254ec6c1000a000c0038024941f12cc25b842302fa0542467c6c107620ecc4de88e88c6f1b04507858c8bbf18dc2ef834d0796221a1aac12d08ea112a199c26506aa28f44678332930f156c077898695370bac11782be953306840cf8654952f14942d34a6f81ce29ba54ac0f1152703a41c74a91816a07c2547c0490096088a546c5150b3d2a2e0768068951312bc1ca403185460a941be8030950f0da45024a8586ce0ce2541c2bd0501119e11d826508ce219a242c34709092a0616782c094ff06ec37f43c5868a0f141f94a7d8e0606dc39c4a7b8eba046c3814a7981da086a53bc395071a033405e4a758d8200c2539c037078129c63b184c90eb929be03180bc94631b042d18a310b3d29b638e86e1837a1b82535c47904760d5c4654a6988ce118c3bc4a678e621c8c39683e70e4126963608003134929964ac872e936726cc3964a638e62072437b4469888e11a4231871494c305240f542e585960e541c680cd05aa0f02165c2e50596064a52fc20d072a0e3406682d90781297606a821094b706ec38c4995868a118c132823b05fe26544434a59830a14aa52bc6c1000a001c001867e85530a9c15482d304b928c60768256944f060c4b549fb83921b8a4b5c6c112d526ce0e486f2922312fc4d942ad88420ab2294c46313f5149e36080c900791346293804b0a51045623c8a308027004c08a400180460002238c4d112210ab61568a26861f11c418746a1845a1a824b0c68112c10bee1ab82fa92630bd44984a3d88da274a49ac41f1269288e2118a2293e714644f9497382f625ca502c2eb147910c62188a0493f304144fc49a980c626a24d3c41b134d295636080050006001c30a4a538e3a071c380487790ee29463608003000e001434d48558d8221524b5c00512d5293e1ce8546949b002409083e8949704e422d4a49833e1572523c5a90acd042e0858138948b122c2b54a43820a049a520c1ff0b250406080842a947f11dc25f889e8033002c00c4a3d845e0a0a269c4d30b191a8612686a08bb714bc25a418b8316176a51dc083035928e6089842a90070af41c645cb84620a0a1a9c5610b9610b2187c35310060c3a300c0bb03e10306060860100dd28de1f6833a946b08b412e45c988f21722519c0bb072528c617f823b0a6a26bc2144a2f873a0d5c2424a2d845a0962515c6250c1d28161168a049213242409c4a29815a02bc02e80a2937301f419142ab855226e41554a2789b6092c25982f3046928960ff819903d5265e3f689969447053c25c4a21833206ac50fc1fb03fa00f250ec19f03421a0a50dc2170a42169a06dc0b501b528661c080310549172625f85c8942f0d8c1904a1585ba036401e4a13833226fa1dbca11076e0ed442782010b1d28462c8858d0406213a507c7f9040e1642362c6c5000a000c0038682941b105c20c8682941701e403f80be938f271c1c746bf8d7e001400380030c4103de07b839f07e9282606a801891ef1b0447b4831853e00722edc18d0bb5089e113832c8cdb19b441849bd8cda26f24d2c66d13490cc63368330938319b44e048e98cda23a2437c66d10dd21163368844905319b441449778cda25da4b5c66d12d524fe336893e808719b4021481f8cda207a499c66d126501063368040804f19b401340458cda0112014c66d005124ae336892a805719b4015469b8cda1a6a4a0c66d128123de33688f6876b19b41da44ef8cda13ba48ac66d12290fa633683e8909f19b442748078cda201a410c66d104120263368808807b19b401e47f98cda1fe2402c66d1009281e06c80cd03dd281616d8258908321043274a0386e602a2500c1cf0c4127fe06580bc93fb05540b649fb899210aa4fcc15d02a127de06680be93eb035c0d649f38836117a4f8c3cb07e51ff60fb8584822b046408a87fc90e321c418b49ef883614744eb49ed8a3216824f5c283068127a61ce831293cf0e344f2c2f50965278e28f83e30b4d17ae2d3853f0b4500862f580208a730d2c452418f831e0bfc29c49e1830a088a4efc14d042e07ca4eec0e10145276e264858493b304e422f417187aa168a0acc17102b2176a4ebc14d0969072e0e586748ce303c407581ee8cdb) (q (ReplayFast.packedGroup 6 0x1e424bcc9790e6d2dd6166822b02552dce3da87b10f661d0c5ad870c9107220c10e4b7180f201dc105816d00792dbe3be83470f452db63ec877d0fbe1e8c3e88b6b84ca13e4468402f84ca00ba5acc1b3034523fe47f873891072d6453d842f16d60f8c47583330aba0e4c0338b371106032c0d1843703652dae02488eb16751cce2b8872e8df31f9c37c81c90e652d562ae838f071a019c5824a7b94f60ccc57980bb160a076c2c981e5152a2dac5aa822296d7085c3fa8b69800e2d9e52b8b518ae219ba582c8eb0456011253dcb05152a24bc579858d166e264c14f899916a20e3238fca7b0e3d2146428890090cf09944334b65852a2d7611482808de30a7c191408d8ee61d143df87bd0f2e02343784197853a0b4c0cb4b5995e603a41c689cb939623aa5a3c54b0252082c0b64b05968e08345ae8b050b1a166c5ac8b3b04452d8e306880d0aee2d863bb87c9154e1e6a5aecb59041a2cec1998b5d04452d7e1ab879496bb083459d86ef046e11843fa86c5000e000c4d28a5704b619dc33785ef106e131456d887d0c461744419864f157a25f424d8493001e25fc52a8b5b825a20025accb47041a0ccc1c980bb03ca2d56021822d0ab92d360df873c968f2d1c1068b3b044a08343fa869f8726001c001869f04b92d1e106838d168e2d3410e47698ed215ec2bb87608ed31da42bf87d8969b166c2c64b47841a0e345aa8b46966f017c59b4b47841a0e4c1c6821d008e2d1c14f859b07aa0f7c2b48b4c925f24bc3b3857f0fad2d3611b84610f6e2d5c2b086490c4a24bc5a64b57961e1f825aac177030a2d142aa8b518b3608725a6c7c50fae266c3ee48858f8e1e443be87e50fa2221451787ba86bb1ddc1ae8788968f096c12f800b0d3d2d1614e82d304bd2ce655e8788841f00e401d820e8ddf0a54114825a86671bbc54a8005168a0ccc3778a95000a085c57981db0b262b7a4c5c1c50fc10cce377898b152a00140be8185001a2d1c20c825304aa12d45a688eb15e60e3459c80cb0786164c5a88935066612541ba8363125e2d4e3bd87d70f9e1e843ee86fb011a1d3a5a7c1bb0e250cce002817d0832061425a8b4f04390236046833296a30cd41404b4f82ee0614006859b07aa0f7c0cb82810aaa24d449787e10ef61f5c3e787a1061e1f725a3cb451316011c5a3829f169b00245798b3706452d1e023800d0012096401c80bd15e51a8e3518b470f892d162118b4293171bbc006898b168a106421b8b49169a001405c80f1072223ac15b814f025612d424684970a5d2d360cf8181169705240884b49842e08640024b4593161bbc1068b4507192d1e3eb84bf0fb92d160788005042e2cf45a0c59303b60e4a59eca2315bd2c8e2bb87be96231cf4580c1bb0e0d2b7e5888b22931700340048adf085e0974106803913160e3256fc6ef167a2d0424c8adf11d62d0c00280f116862a4c00246b98d7215ec3b3406d8f6e2c0441d87e70f1a01b437c4b43830a05f425a4adf96720e3456f84b30726032c2c9892f165d2d06006825d041a00e459c4b2396461f923f1cb210fc52cfe38d81d10fc52cf6006812b00720b3459ccb39167703c407483909673002405e8392966f032405e488f8f461f44447877c966b1f143ee87fb0fad182e51e862f0c151bbe3778b338096012410d487190e21582598c1d10e29033e05580ad019e021a597c7e10e32070c3a74b2d853e2cae14a8338960f2c1c3c24b298e321d3c0e086fa964f1c6c3a881c10df922062168881164b1cbc08d8712964715bc2bb87d6964315dc3ea4b1f8b66102258ec5770e5e072437a4b1b8fca1e841e587b89633107c2ae46e78dce1bd258bc7cb04ca1de2377c6ef151d2c56024822296271eec3c883450f452c462b785710fb12c3e2b887d4961b0e744644b0b832a05b2583c39d0f5d2b5e3cf87970f3a1fec3cd46ef833e1bbc20c855c8ddf0f8c583819f0012271c0f381db016a0e342ae82af05de041c56b859e8dd716642b4434b8dd60d2c37483510f050d2e1a2834b0ddd1bae3ca877f06b61baa584c5710f352c1e58282af159a164a582c39103b6164a581c41914912bfe3518afe960319242b0874d03721be257fc62515fb15c421487be85370a6c169812a926700f415b893295f7066425a84d5122a2a4650f8a9081cf039c03180a295f300cc0574af7834207ca57ac413067a0cec17885ca95c3001457044e7840a139c2c74af3938e23ac1c943798a1614344d24307860e0de2578c5190b4d2bbe2ae819b033a00aa576c55b035d026e04d834086cb01f41b24aeb841a0a92462c8c5097e26c2574c27d00552b8e56f8ae295cf289c22d45dd8bea1772572c1770aa927464e8831495c703c417a818515c3000c003867295bf0bd4078818500092b7615e815095b7001c00180050cf52b660ce819b0ce52b5e0258049007a02fc15d8ad5032a13b40b64ad58a9615140b64ad3871e0e3405a82b7007926b62b3856906fa12822f0c2010bc1104620889ad08111d662bf857d0eb10f161cc823b12b60f12272c5910b1a13944de414b82960012568c5250b412b3e0f880e9017d2b36101820100792b2e10088f6876f16e41db4ac9837e1cfa563c14303d5232e11d88ca958b16842d1817f05ea000a561c50b0a1a000a50aca150842108c0264a15896612e40bf850b12fd) (ReplayFast.packedGroup 6 0x166e03b8061044205042cd8253063e0c6c1d68061028210bc5a180331315166e0308141085e01dc00e88310542166c5a1821b14f2038c05686f88b371574413819d1271088600582bd0441151e00e883116550ff638d89630e6d0fee1e080d701b207660d9897a83470f4c1fe83fb15ca001a030c061043901b61d4803c80cb03c41ee8855000e061422f406182820184126800d0016076403b8437085e0b641ea859b0aba068c33683c101ae03640d94061843a01dc030831b0282094c1d181d901e210bc1ef859b0b3a0f8c5b28855032e117c2b4859b094a03c4572821a80c3076403b8141086e10bc16c8461003a20c44c782a1043a03c41cb823707be0f542cd855d0a8e0ecc33680e50dd201940308953014e01b2374c0a312a6033c036454787be0f543db8b570dd21584324883b0aea1e3c3dc85470f4122d63c485770f2107660ec822b168e01da375c0d701b206c2105c7d70ef61e843e78a3d0fb9076603b8141085e076421b83ab075a0ebc54a821b009605f40bb88eb02da0e5410588c7017907660a08437085e01dc230801d10620a8414a848d092e0762374c8c90ea90d262e1866d12890c66088804283b30b644c78397046e0ce40ec8807074e0ecc3db834900d61fa43c687d50e2e1f343a687db063222d45ad4349952a08dc07e821b009605f40bb88eb02da0e544de8a6f12a602a403643339192074c37441d985b2263c0ec8a95166e272c1ca4225869223220ecc2d903b20ea401e8a9504362a54025817d02ee23ac0b68395041602f403381ae83b30b641e08b5701ae033406c87e70362066c0ce8b050729051617a800682830ccc03b8145070a0504078821a828b087403b833303b22dc4122831f05420a7c1128b4117021bac1d583ad075e0e8c0a28b8900821a5c5c5c87514fb254c2ba8a7c971303f410d80af1686050402180a10ab60e240344b81875a0e8c2e2859f030a262e10d8a7901c602a44c54b7b918e209c020498b931615d437281d30ec92dc6106830b168f002c1104b4180ee0ccc0ec829d05420a7c16c85090fda097418f83ad0756051428488231682086c53c80e30152010434b86f8968314240be81771686155421180430d2e2d1a0ecc2d904be266412c83af072a002c0ec422580ee0b644cf822507be2d02112c33300ee2dc40788385028208925b8c07705b2267c5a0cb41053e0ce25a0c2d904be26641d7831b14b52b960c28ae494b70cfc5378394866701dc19983ad125d21d652d874e869f001c00280030cde17bc1a784c510ea10a2110c22107292a5602480e911d60e52199c07705b208341858a35001608841998395043a0034005859b0b1e265e4de88ac91071e1446487c28de318ac2e885d30c9e1584189878c866701dc16c820d0616097c14f82a1043a002c110839501e2166c1ef83d50782028c06b80d3015215a40e28b56844303340ecc0e9017901de1998883044201dc2178b4303b21bc41268a951682265c5c18922926314bc4984b41932e167425a8a0f83c615724cbc38f03ca21820ecc9810402080c0ec803d059a12e2378c88300ee10bc5a186f1132e03c411149978de2220c11083331006203c491c9230ce51bc603b842f0442220c378859d126312d40f188608de3088410c888300ee10bc5a184370666200c407838d008a1a0c15b898f17011a7e50f81b080ef1a7c54a807704451a7e4988a950442265c03b8b8311060ccc2ce83e30d8a1fb43788999053e01340db8a0e80ef24c411088830666061410b817d16861a7c378855b01760adc4cc81f1053e287c1918077007a0804571c94f152715bc4aa4a7b8e9606d43984997952a088444183331006203c1c7838d008601140ed89990b26295c4cb856f0ce528062b78a56932f0ccc4418221101e200c0218045152a0e3c0158027053e0cfc0f28ad3006e005c1c686c50aba12ac2cf81bf0cea16c402680fd14522802498c22111060ccc1068b3b14660e3434f86f10b3a2b8c17a80071682248e2b7867e8fef126c249852e8de312dc0f383928d3f06143f680428443220c199869f085e2d0c378824d152a1fdc110869f0de209341998a95110610bc5a187f71262000c33f86f1152a220c34f842f16860ccc12687f7126215d454e47f796860e3c3fb80bd004a032c2c985750cfd1bc6441869f085e2d0c199823708c2248c0788931000e1bc424c899714ae0886110858c932f03c4112800312fa001c33b83df07aa2dec58686d09247220c34f842f16860ccc40186f109322a4c49c87f79246000a378cb7514f604aa110c59b04411a7e5b88a95044a0ccc441869f152a2dc43fb8007000617bc01589a5106e08dc378859d0b360f544cb829f171215a433a4b89800e000c230834f06a6013408d8a0f8d8626e45004997932e283c12c46f1871a0e3c4cc8b370de12dc619988830d3e2a540c281410fda265c15b8043053e0c8c59b838f043a01e40bb817d0b3616340948b708d3f083459d81410d3e0e3449882f5146a283e01d8a0e8d3f083434f4a7b807605420a0c1850282283a441ca7b110610bc5798b8783ca15725c2c80f160a0e325c1c00305da28ca5c0c1bf12f922ee0ce88ba805f1ddc38987c90f3600bc37a4b7f8fb215c43f24b7d86820ce41b589a896f71edc1e9800700062b6c1a4867696f314b45284b7796de)))) (q (q (ReplayFast.packedGroup 6 0x2c3e58787a097231f741ce87b495cb2b943e748d98726261446c41718b6205c25c7c69f08a620e25c6c5750eaa08943ab4b8b8d3e20e41798282919b1f3c3d087dd0f7223343bd4b898f1e08943d041c38e26070c3a441cf8e26073c37a436f86de26e25aac7d70f6627a43c4464383362d522fec5fd0c85279e3b3875b073a1d5218cc2bb13cd052e0a5831893cb0aec4f24b81819623625bdc96d0ca92dc615d83d307190c6625a8a27063214ba36fc1bb0dbd222e3cc88a50de51136445844c861f1cec3a587470e920c3c39f41bf837e1b12586c97d000a1b4452b8b0d0ced014602886ce966b1fa41a94b0f8f2a0e743bf46f981521be2583ca51126a1a6a57ec5770e912b961ce87b0956312cc0bf84b8952b15ec3b14a0f8af61d7a501ca570ade2b824eec4c91345272e023852e8b2f2bc420d891f13da0f942cb89f3096a05ec528499b8b4e225c1c648ab8d4608dc106838d07aa1edc5ab878d0ac219243128b3508522c1a44bc2ef11d51fb64de897a81d70e3407583928cb3266425185071155072e0e5865483a718840e9867481d703ac59b45c383861c4a2a5c0af0d2e277405545438e8a24dc21442539332096416c838c83af0eb41854197800602f20a2c3a3061501de212810f000a043428b85a10a96061a030c07700c2065c115822d028a0ccc2a1843703ae094c50782228b7f16fc27f84fb0f9116fe3e585030fa5150e0308197028a0ccc116822b00ee075c129854315bd16661e982f68a870804111899b02521572129c80715bd075e2df8ae4832f065c030807705b2068c1298543085e10dc245898f0756075c464454384a601dc16c8197034601844cf825d04b20e8c1d7831f075a0eac150829d0926051c2a188c90ab6108c2cc838903e2287c5714599896e06143fb82f50cb201122a1c2170432247407e8003134a25fc50181cf0d7d094e03b82d9032e068c0308253085e10dc4c783ab0666075c111819700ee0b64129842f086e263c54a83aa83af085c0ca81d684a701dc16c8197034601841cb823708c2097418f83ad0d46272c4a782530ffa1cca129c65b0c4e2bf20e8c5710f7d04a60cc81288347125424d8258832f018403b82d904a608ac11481450666074421b8247032e201c1d3820112ee266c00381a30612170c2df859905ed068e1298061028a0ccc0e8843700ee065c40382011336225c111419784a60744126843700c20514199822b00ee0b640cb81a3075200f42a18b57075200f43f68223133705f40bb816c8fdb287c3f34543842e16fc1ca81e703b62c2a0d1c3c1016a2c3c1ca419783a210dc0308253028a0ccc114822b00ee0b640cb83a9007a068c1ca81e703b605b42a68542832f074403b82d900c2094c1158229028a0ccc1268197042e2ac400382e7060612761ca80cd078107460308253028a0ccc114822b00ee0b640e8899b07460eb41228309093a2dec56f4145845a08ac25c8b430fda079c1ca80f10289266e03b8b4503a2094c114822b00c20ccc5b88807074e2e0424f478d8de2266c3c2878d0f161fec3c4499b8de22b5c44182250faa266c3ed4b8196f608042e1858e96f7085c00383e30a460bda5b8c06104a60ccc5a281d1045208ac5878adf042e001c17b8523093d2d1e3ee85710fa52c3e56f85bf842e0f8c00341d184a608b4115806100ee07441d58b4100ee07441d6806104a608ac11483a3048a0ccc58781978b7e065c1114b0f842e2ac4003854905ce215c25141d184a608b4115806100ee2c3c40381d11683051c25c41d1961e018403b8807074e2d141298229045608dc199820115621184111817d02ee05b408981d106a71c5c0dd874c83a32d045918353116a07441ac870c96831f1c3dd879106b20d4a587c06104a608ac1168b0f15cb2e1c1ca454395aa05b4572854316570bdc0034b0f80c2094c1158229168a2ac411680f115be2d0c3f6850b000d2ac610b8219000e0f8c28a82f6952b10dc2178061141f05dc0ebc1d70ab90cce0788a9484a701dc16c806106660c7c1d58253128a066450f854702ba047c0f880b90176010c11141978096065c5724129833e04a24e5c199143e06b2129c06100ee050419982191396094c01983a3075e03f418f82d9086e283a37dc73503731d3c0dc86fa939701dc19983a300c20ebc10c80fd07560c7c0a082d904b20a8450789cb02ce06640d64a0f8a8e272a48ec3e30a3e24724e5c0af0df11a7e1ef83388a8f066434f433380ee0184185801d085e10dc24684970666151a464cb43028e12d425c82bb0a5d151e1858547119124c61128676919323245a1821d12620aec25c81e7072924c65a18930931703b44d24963900e08042e1897691931f9c3f146e98e9213043a5454785b22882199c0770616007424b82a1086e10bc0a0806105b208dc2308217032a151c3748333075200f40eb88608667085c0ca88c90666201c558814702d90cce3db8219042e0e5c1e080b501a60e5451482bb00060ccc4be46e985b21ba41d38a21165e20c63f38b0e83af078c0eb816c8dd3085c0ca821905b2166c37488070402283c0b646e987821be40698a288a8f0f7c2a3459b8332157210ec38509660bd42974141863620c2030c21d00c205042178b43086e01dc16c88c90442166c4c783ad0dd22e2a464c3850b3a12ca374cb7b0435) (ReplayFast.packedGroup 6 0x184466811b040608042c6803d0b52158c2db82cd1466069e495881e8237018407588cd11b60f0c22581f5040e01dc11b84610c4205c433a83df10be19f430a867b001e195433f812d11be17bc26484290c4618b430685d5154e19ac14f8323009a01ac08d81a68c43018407588cd1272188403080eb119a081c17688ab1332124c0ee855c8c43018407588cd040e10bc245831903ba2182225c20701d601dc030887d120a164c225880f071a0e3c5698655004e010c0208017008a00ac05a814710ba0d043fb81710b4627242b18a29039218823fbc52f0fee122c4cc444b80c203ac43e8077120e217c5bd428b939a2872096c23708c21264430804d0cd6287417f834d04ca04b414585f71066112a483c06101d621f448389399466248a488c4b903d21572483c38b03da0684491490580c203ac43e88db840e1254075849b133228cc03b80450086261432148cd94460e2c04648ab8ab60e2c46d487d833e24120eec1a103ba176e02185da811b067c046485f87ca068405d89df170521463e788810f7920f61c6838f059a02d401e46ef817207ca32cc4910cb11a0e0758ad30402164a33ac91f00c2165c28c829510720a02321c6c3036a1b12251c1a10395113617882f508bd10460cf836f883e2bcc09b800486c3050c088431d833e0752169c043008a010402681b70d890a0e096844c805f1db4017883d16a9094e466885f0415081e03b894483ab010c022804116f1074e5c8878a811b053c0f9407781d601840cc820700ee0b6418f83ab143e241c2a34077840e03ac0cc867500ee0a7c18e8259035e157401d864280ef0b4c075820703a619d45208199046e118419189b900f201dc249848f1632003c026866b0bde19fc33e862109920bfc1b0885110f901de103832300f226e416980eb0cea01841b7899904b2094c552807703aa023440f41d587ba0a0c4d4833c811b03ac1038a410cea0b4c030832306de094c4cc8b3d00ef0f0c4c2832300f226e4520819908c22e2c1f1855d00ee19ac2f7867f0cfa1854310867b084a1a0c1b0826503aa183c3098625026627741aa8a15001d01de5208461144601dc5a986a3011a268c311860d0ae22d84406408d811a1f021b7c07f0cea06641278a1f007a07ac2ae8143028e1092169c0eb040e074c33a819900c208dc1b6899d02e201e4169848f0aba2c6402689a70bde003c488867285a7081c0e9836d133a01e403f806102e20dbc07586751482128c12c82d3082216ec25044a38332093c50f803d158e248a0e9c0eb040e074c14f831d0dde266451984a312ae24e2377c43704aa151a0e9c207064601e44dc80eb00c21bbc4ab81d28ddf19d4251832300f201fc4dc8199049e287c01e81eb0286074a33ac43704aa2882103c0eb0332081c16c830b143e10dc0d5420781d60664103829f1016096a103c0eb00c2081c5198a41046e1184538825b0dde19d424d849311562cbc491869f11bd2cbe5118b2f03ea2c3635181d108521744312865d0c762c3438c87cf0fba1f5c27c8902965f06640f5810503552c362b8858513d320341ce878883a307443e248df8cee17bc007867f0cfa19ec264834511be27a2455ca33148205c45cc467581d601841038a33148219d44558957124522ae538825b0cea12440758a410dde01842308b8f0b2e22aa4abc199163119d60758a4100c2081c519823708c2255c33a8a23173615c459746758cea19dc0218045008219f41ac8b0c92af29c40758a41168a01841038a331696255c5cccb9915bd2e6e0e187d49733288c4914b4b94e2127a58fc0b907ae0e42579cb4b000929c607581991015255e1ea8b1e8fdb288c022852789662ac4297430f861e1d32103c199059a083450f843703d622fc2a380bb0a4e051c0a18b0481d725ec3f6820f03ae164c10389bd059a23642ae80eb14e22bb2424c04b10911fb60cb86b98d72231a321c107024d083e1078957075a164c12a87ec841f2cd424a8197041e190c0a08af2966f25b45364af3874629f2321c64312f523060758af311d6012459b4643966a122c24a842f032e190c34b88c097272d3c3a448c1886e2bcc4c280eb10162e040d9469795620c644604643885e1a5c47582ed0c86202a53ec5c10ad1231e38d81bb0ea1202e217855c8d2f231c4138b5e841f2cd421b842f131e12645ba801d086e00e4107897b11b206aa0cbcb3500c2202c0cb848b0926266412c825b00720b6446c80eb0aba0c8c227869690172cd42d486530b1a163c16c830b100e059c217898e8d2f158c2d041979726018459a880b032e1a5c4a78b3500c2202c5c981970d2e29f20cbc49b034616bc2f5899900722a942d083e507c6145c0cb469790ea08dc2ba869694e3041c34a469788c21d74381875f0ec629c421486250c76240c27c8761104e1a5c0124b978eee2d6c38244af870a169c44b8521095e2c2a5c9c42f0aba2e4c4bd4b958e1206ec39f4b93918e066c5afc04d03761a0a405c061166a08dc23089570616097412d820d0dde0a7c34f817117262d7c38fc80b0eba1c7c3ad8755172a1d5a405c80b0aea1e3a405c80b0aea1f1438c87a10e6a046c5cac34511cd2e4e0b88b5f1292202c1ce894e96bf083c01c88d901d606b24abcb35093210bc00e8b75086e263c01c88d90ab91db64ab876d16be1dfa572cae50f0d)) (q (ReplayFast.packedGroup 6 0x118418c8283053a091414580bb038e1a8c1a6855d084a050c0f581f5129e161432d86270c662204225434d8252067c0ef81e900862c2a0e3c0b90176286c48e897f038e1b0a145c10d136e2a640d0828a850708dc4cc8a2d072a244435182830ae21e843bd87cf10ce1f12141c7bf0eee1f24433879a84a700bc0ec8061166a169c27b85eb005a0e8c18d823708c21264126880b171603ac0cf81a1143a003c33d866b0c2a19f4026834d05fe099414141d9805e00b40ec83ad075e094c075800b045608b41ca80bd0092177a129c02d03b20eb40308adf0756094c0a387fe83b3076401643198a8e06640ae8318869f14542d2854905ed0b4e1a7897c84a70eb41d581dd0ab6108c4db80bb124507765a0814707120aec08689b703ba07ba0fbc13f1655068e0158027067d065e1ca810d136e0684582412d875612e41c4810d094626da069c48b0926097a02ac4950936097a017cb35005a0e1c1c282d900c208dc0d1802f07a20f7c1ee83e100aa04b414f82950932124c19e8a35134a149c3b480d30c46201a069c46107820364069412d80aa00bc1f083dd07be0f4459a81a3005a0e1c1c282d900c2097c095842f086e122c003852707f6201c311876880ab00b41d6831b166a00bc1ef83d10fed00be59a802d05b212ac01788070b52163c1008197001600341168996805f12ac1f283e300c22cd40b881a3005a0e1c1c282d9072e08dc230812d078200dc06b80d9005e28d412f825d0926001c55880d300aa1c7a069c1ed03322c344a781f70e6500be01682d900c22cd42558171025a0f0406c80d707ca0f8c0d18385046e10bc21b848b0932202c4c7800b001a001c5588b5908c21db4129803301a6035c503817f0d6a16842b180a9005d04b625583e316ca0f940308b3502e2068c016838707860b641cb823708c20c6c1d7831f025a0b4c249859704b228b4019800b000e149422f80e502f61ad4054892f0d4607bc0fa85d1085223ea2e8c62b0ba2187c32e85850df10b4e0d184ab025a00b41d58061070e0b4c33ac197048a1282169c9b7033204340d084a1048a0b4c54c412d805a0eac0308b3502e20e1c245880b049a03ac08681a10cfa003c33d867f0c2a04b45a844ab83462cd4016838705b20e5c03082370956201c1d983a7075a1a0c424800b045a19d412f829f0542124c10e876908c20c0404386b50156205e1a5895516462c442bb8b2511cd19d601684ab075a068c59a848b0786126423083a7100e1a0c1168849043a03ec2a1c5770a8512ae0d18b35005a0b6433a84ab1092205c51a825f0926087456f4817895600b459a831b0fef068c53e46f98f721dec3d086410fb91a0e016838700c21a0a255c675005a0e140a2822d0956062233ac1a3166a00b41c2842f091619d443284b315bd1a0e075810d136e068440f4675966a122c21781a3005a0e141e985df8a4e2b7a0d1cb35005a0b6403081a30cea16bc2ef4675805a2cd424a82d90936097c0ecc3ad15be00b459a849505b2126c12f83ab063e068c3ff815f02ba076231dc70503761cea31ac17f02f6117a316c3a712c5188e10088168c431af42c745d597121f82086c19f028607ca016c02d001608ac11684d1021a0e322e9c52d13b113462c98393130a15740ef89fe821b00b4115822d02360434497424981061a52121c3dd07c2001a0dcc2f50a5906261e983d7000d0436310802d04560e4c05a898509a20f0c116811b166a018407285d507c60f7c00382490c461a8c116800b046e11840dc829f0542090c249803d03a22c3409f842903ea07ac3158625033204a42e9863b01ce021c0b680a9136606241a5810d0a6e13e45aa41b988c21db4250803315a2158c2ae8a29033229b40dc8aff0c1e24ec5844623846e118421b82470916092c405876d006600f40ef81e904a605b40bc85a10ac628a4017c571005d1756016822b0ba91886016822b045a046c0308b3502e22b7a124c22d045209341228249007a175e09f84a10aba077c094816d02f205d422f44d1966a175c26845df87c60f942d08517000d1346016822b045a046c4978b3509a2175e2da858c89a32cd4016822b130a13442eac22d02362b7a268c3e306de001a255cab115bd129e25f84fb0229081e103877686bb021c37c42cd859a2b5218cca1f03d50b3609481ea85230914253425b82ba06aa103c7c90f360d74443411b930a0c645588006821b1cc43da879d0f16074c3a585d70ded03ee5bb8b6c805b03ac030811b059a00b441e820113362b7a016c2cd0236081c075807700c20f0c4b38a330726261405a81df03c212ac100858d0b52158c2da85b70aba202c07281a716320434268802d07ba001407d8186805b080401e8461014600b412d8087054202ac58e8954805b08dc4c9824f141228a40168543052215dc406877d0f461f7c1a68b6a85231f2c3e887b10f321dd417f834d16c617dc14845438f921f643bb879b0f6616fc2ef88628957046c03b894f0ae22992225c8510a8622c4387436f8b5e18d2166c11b01d601842c982cd170a20f40cf8ac6859b259c519898515be0f8c166819f14c20012166c66f029715c433f410f821e157208dc20701d60184225811b101e0e341c78ad30d06206405c81670296169c255855c82970b340d182bb01d6248c211836f0295046e225820701d6) (q (ReplayFast.packedGroup 6 0x83605a807683ef09bc02241d98a1a275a036c3a500d9072e5028340838f001c4d289ea832b0aec28584b282ab26dc1d541458a0623420a1c2b9000d050601d8a72805f00bc1a0412d872a0b3c50f80eb917e07c40be815280ef059c108406182462882017c4170832009a016c02d05b2029403b802f01a60eb403080eb025a2bc4497413b8bfa2402096c0a500ee00b416c80d306360e8c1d6848f14f903ae0528077005a0b64069848b092628b44cc802f072a096400683ad0756267c24789110bae2764086852315bd01de052802f005a0b641cb8061046e118403b8af10bd603ac1d383ad025a097c59687b70f1904b603b802f00c202942d180eb005a162c1d6880715e2169c44b85230bd62a5c21b848d003a0654006810d13f903ae03080a5005e01dc57885a7112e148c2298a97005a03ac49782d9046e118444c810d0282051419c839501720b4c52b40eb80c20294017807715e2169c44b852308a62a5c0168397046e118409680eb155e093414a8b56825b0b6444c810d072a202c05c819f16cd043600380b9072901de052802d00ee0eb416c810d04be12441d38348821b00b403b83a7014a12241a44077814a00bc01682d900ee0434075800b04560e5406680bd01be1da432c8291168a097c52f829f0b7a103a086c02d05b200bc030810d063e0eac18c813b04560e244db81970ab604b209dc10d014a00bc01682d900c20eac18f8319072a02ec0e3822d083e072a086c077005a0b644cf802f072e08dc230820d146a097c14f833914be17541d4803d168215bc5bf4077805e00b4030842f021a0eac12680eb00ee04ec1c48197025b051c096413b805a0434052824d01d610bc1d58489005e0e545a080bb063a202a086c0a5091a10bc017802d05b20e5c11b846116ea04ac0058229072a03340ec8a6f017a20fc14540a5805e0184052813b0bc6029409d802f028600b416c810d04ba015410683950766002c51a81550699064659187c682ab00bc0a1802d05b2043412f8b2d014a0e9c10683950766201c150829f146a0e5c11b8461168202e407e80e70aba02b40cc88168277043424f8143021a083401682d904ba00bc052839500160ecc09d80bd008e0e9c4cf825f053e296c4038a35072e05543ff815f0c4105563db825d001a08dc23081550de225ec33689bd15aa044c21688828277043424f8143021a083401682d904ba00bc05283950172201c1008b45133e01842c7853f03ee0b32052c143021a00bc03080a5027605c452f413b8276050c01682d9021a029402a825d001628d4106802f14be0e541d4834c8277050c01682d9021a28d4106802f14be0ea40ec40a58286043401682d9133e00bc1cb8061046e118452f80a507b20a2c030802d05b2050c086825d005e297c4cf80a5041a0e5405c849f069e16cc00385170b49029601682d90286043412e802f14be0ea410683950016097c14f8b45146a267c1cb8237014a02f452d804901be103c09d86bd0a4d04ee2308282814b050c01682d9021a029451a820d005e297c1d4803d16820e5c11b8461167e2c8458882251729029601682d90286043451a820d04ba00bc52f83a9007a2d0412f829f133e018419f849f072a26a40068b3f02762c840c8853f060e029418c87e6821b00bc0308253021a178c1ae410d84a60434107822b028600bc01682d900c20d740b8849c86bb00b416c802f02860434107822b04a60154005842f072a03341a6c0bd00920eba129c34d021a083c123802d005e050c12983b3074e08ac1ca8a6f001602f406f8229155e1294123837f001616ac019866d06b90d36086820f001600b412983b3045600bc1ca80bd009210bc1a683af8a4e1da21a6c143005a094c086820f086e0034115880700160ecc0178395017a011c1a684710ffe057c2c7434d886e10bc0aa82d9115a265c56a866c853b1c243cc88b10e7d0a565c685d484a70434107822b005e0e54016814304520e5c11b846104a60a2e2ea8b8d0aea1d92141c5d5171a1f8a129c0cd14de0d02086c143005e00b416c8061075e043424c81710b462dd42d4849c821b0ebc1298437085e00b4030810d100e080414184af16810a0e030802d021a201c017819707120ebc141824704a600bc03083950176202c0cf85a7008a010c295410d875e10bc0a1802f005a0b64030823708c20a0c14f8295053a091c34f8077069a247408683c1016a281c54485a6821b286c1cb83a9007a2d041c4810d136e0684145434d872e0d321ecc3d908061a7a1d7c253086e10bc0a1802f005a0b6423083af0932263c5ba8229072a033401e8b4115be0e9c5be8543118d0ebe129802d0c5a050c017802d05b20e5c030823708c20ebc01e80b501b2281c0f6819f03420e5458282bd057605340a0892b0517010414543af80c200b421782530506091c0ee8077028600bc1cb823708c22cb41a6c8310ba90a2e4be800512622b6a141c4a504a700bc03085eb086e050c017802d05b2125c5ba812b04520e5406680b9007a094c10089770a9214fc0fb8ad484a7050c01682d9092e2dd40178395019a10bc0ecc03d038f2d0456f4191872a02e40c881c71232001a0e3c3030b3106462a681911655050e017806103b217ac1298675166a00bc01682d904a6267c4d581d900c2169c27b85eb075a0eac18f8397046e) (ReplayFast.packedGroup 6 0x2062db83a70bc622742c688f10ff2032c0688565072210341bb82bb010105660ac8a0f102e17a43788159073607341cf8a950af61d543ad87570ea61b443ae439f882a136421d878d08790e6e0e6876502b2205c1a58a950af61d7c3ad87570dca1ce427f83cb0c8a2a8a0acc8050de2205c2f481cd0f461e443e886910d761b743dd8b130fbe25ec18d87c708c620fc2ac877d073e0e6c13289950476232c1e483cd0bf217dc3128833105e10a4447815910c520fe0e68765107d0c6e20a84d9063610f241fc805164d20f63de87870f621f2c3e484e30ee920c619d8a8706811b7e0de86de903f222c3a344f185a213c23fbcb95068a2032378c8050ed115663c885590fbd16661b5856a84130e9c2f1889d0b1a05ac37882088ab31f1c3d187d10f7616643be44e3897e045214dc5b512ee138c3fb858d082e201c0b3816311e60a6c2ac48178bd2202e364897a900b17a40e68a468fef0314271886e8397167c2d1828b0a2e072a23ac7f708ea11b438a47f78ef211bc38246cf8d9e1a9a063c40d018e0e42370c1b50dc11f8e1c0856a8f1b2dd455889f909711d961be856a8e5717042b345a79666169a392c1bb12fd1b0e35f81c90d851c7e2bd87e48e1316c42b3436786ce0cec54285b114611b3e1bd856c8cf716ec2b341cb86d2071c07480ed03960e52329c7b90ade1eea064c1670079020e02f80c9010518ae325877a8b5b11d438741cd966a17a40e68653075a158c191838f0642032401687f9118107362f48b350d9e07342d48828839b2cd40e684950d9e17a42d48977014a201c0b389690cf507362f486cf0b5a07322ccc26505fe2392242c72d0e461cac39284850e4102f605e87ca839b1c7c59a8599094218ac4a9837d039918ae2f48b35114e1b3a2d5c7970e4a1c24462879a8b331c7c2f48b350d9e238c2d485a3030a126c19585ab006616641d883b3043629e407180e90c56021c053c569014e0e02315c00b0c560e5238fc5e9166a1b3c2d486c9093e19ea37cc3b1100e26f40b4858e8de3032c1c746e392ee03144de46db8e6e1df44e7871a8bc716dc1d3889d0b1a26f416885e28da71df43c881150f751b461e589948d9f23fc366c57b118d1b2e2bd87508d9316d4273880709c907364b781b7039a1b8a35ec9a50006033a346c0030bdd1a1e1c7838d140a2df205ec79d0f161f042428778806b1a3436d87dd0f8a1dec3d080350fba13fc3f24067872a1a1c03380bd0092272a35aca670e551a3e16e84f48cf719ec2d146838b7e13e43ec467b8b3e2ccc52c460b8f121dac3c1860b0efd132e0cd8a4c83831c543a581c10ded00d611d834710c6219c31884cd099600d233ac62f116119762b788c68bd317a443a45978006165a2f4c57511fd152e03e83750a950c5e0818028862717a419d403590760c4c01a83168bd30ce450285e88cb31f242b887ce818b13a41d8858c806b031401a45e9871a2ab41ca411d8bd20472316c8070b0e048c220462b85de0b022d6c3a70b5a20a2310c75d147e1d8a30bc79909f21e72164c2c70591180617982ef046a0112295c049008e14aa148c51f1241074e0e98291161e2b9451e85bc8bfb0aec34345eb84ce04c22f1c2dd0719177e10c837f0081175e16783948bab047c0d545ab8b5614242cf404f8da6013c3644597800a001c2f7429987be0a642cb45b38b661dca0aac38702a917460a0812c8b7b27a43eb42998a860a6414585eb0a2e262a2d9c7bd110e1e5a2d2c75f0eae221c3a945998b3e14f444a459787be150c14585eb0a2e071c1ef80ed01d20e5414c81ca8a9b085c1d180428237108415e811a896302ec25882588a9312d42ad81f28a8f16142ba89e68a870f7c2cf453f84322d2400380030ced14d604b80268a2b1fe41d98503900a1642257c14704b112ae05d8044894b0adc56644a3816a246c1fd449f919e18da1d0cab5075500d601a8617074112762b7878e892f13542174425824e041c082842486c3067c1b0449182fa07b2244c0070da111c6454828f83421572029c807070a0e1c10081471682156c0f8404f80a6013c3668265051d0b7e18282de889700342108adc886f01b4569442f856e288a216c677073a19f2107c1a1041e2a2c001442587f60adc25c440388420af40ca81d902190fee0cc8a9100790f6605d81a1041e210c0f983af87c2053400143a38846067c49f437f8342083a1aec3ab15a50d260cc8a1f0691055e001897e81830e5c403831507ea0fcc0ab80c086b326f42c9434f80a21b2c1ac86ce869307b40f580b506910b7e26a802d05bd0d36210868e85930b242144349828e00f216fc4d5056e0e9416f433f900e2b4a18fc15d1485037e06f80c7818e015a03cc079064d0c6e18d8123100e260218dc16709b2105409089bd056e0542183c8070b250ae63e987b312ba14d20e2c2b903890b4e1eb838e859b2ce43cd42b980f606ca14cc34105320cea052c43301490a8654f856f0f9e1d3c27f8aa2853f0eac1c7429185221dea14ac2c114650a463b5839d0ee1083610681f285170f8c5464283837601320eec41502ce23240ee898084df0804403425d83fe06aa12cc1a10c01094e5208123100d08de15e823509660bcc293412d833202ec096880e844b0e3c1c680b5056600f2107c0bb101e26dc0f68395075601b406c82cf0781))))) (q (q (q (ReplayFast.packedGroup 6 0x77c0f6812f03290e0605d80691252083a04ac071012a01a2150c50d029a2bea11bc7650e9d087635b86d10ce6010c0208a008223022c2af85e312f60444189821d0dbe08dc2ef82918d8a000c3924237862600145a4871e843b16a424f41118116157c2f1897b02221084211812d0ca61704491849d01760d144d6887503520e745768a2100d60adc18a83950c060f0c330860d054215620d4c31f024e059c12c412d833207fc09684af0bc2010c0208222825b201c52084df08910446045855f0bc625ec0cc812d029e06a4088813d0302060c27741a98abe178c4bd808b025a06a42e08653029e044c08f842507f612f434782d1104a21941c880b913c221f40fa856708c221d410e856f0b0a0e743c8421d8cb6189c2b7842b0f8d06a60a7819903fe28940f880b50ff206ac4648424825b157c2f1897b033204b410e81ab143e07ec15b81a9124602ec0e9839513ca149a10ec55f0bc60664093831f02d2059c46481ea84170adc50f41d389ea1a3c40e41a9857a06a427a868f05b6200c4c2892d07dd06a615e8697046e2ac410e8a5e825b06640ff81ab0332049c0b488c90bc1022e27f868309fe157c2f1897b04a6136c428808b035212643b6860b009a10640cc8aed035601ac03881f503f618e409683c316a61ba40e982910f69074e1ce83150c061824306863f0a721b9a045c55f0bc625ec27f84db04a6022c3c3878b0f121cf4402870709f21b8a0d4c55f0bc625ec129804d0832105c2af85e303322bb40d58a210ad601c40fd8381025a094446b844305ae2862045c8510832157c2f1897b09fe136c129804d01162032026c419082e2834007866f0cfe0134426861481170d14091855f0bc6066405d812d01d60f0c1f281a900d2022c050832f1322184c30881330c3a082c0e983f30ae22572428c55f0bc6166c4bd465f8072214231cc80d0cb218e41ce865f0b0918e63ee877b0c721f5a42fc74f0ae21d22428c03709e5213627c84c10dc5182e3c3878b0c161e3a408c39d0c310d56132835489ff13fc2af85e312f6094c56f46e388de18be251862f114513fe4bd855f0bc6136e0cc8860855b105426d82b71562149c34b821d055a0e5405d87ec84a7066437181ff0fea0c1c27f858704a606aa27fc1ff14820cc427484eb016a0fec18083c9029220441114307882a13641298441005a10f214dc38903dd077627b829b0fea0c1c3ef85bf082a13640ee43078fea0a6c27b842709f213fc11085c7082a07760ee84b3096a2dd40a3814f1011077626c84150fea1264065843b048e09440ee8acd060d20fe4db8152905f0f2c55147658fca2c6c5514291897a13043d9841506260a443b284888def1bdc1b785af05161afc40bc3e50432168a402c78f097a13043c4841506260a4429f871f09cd1fd62d489770fcf0314566478d86de16bc145853f09ce0f942d1426d936209b231cc4f905fe28f4236863884df1634137858e8ecb086438f43138626068405d89de8e3f02e404685de8d1b085c5a48219000e1a322efc04707ca177c378c2bd02190c4e290814d06261084372c2bd09751b7e1f189e30576147c3fa839502821a3c0f384b68a7f085c29f423f88c6218c22382fd04ce08fa36ec1410d1d1b4615d850b0d6e209402246cf8342245c4db8a5d00d11b3602380b9071e0e54167892702820f040f880d7041e1b34160800d02a51b3615e814f00811b062b7874e893b12743c845e98bd223fa35dc5bb092a1b3a2fbc3770d1517a62f4802507aa17dc1d385b70c6e1da2348c3770ad117de01283d50bed17a601283d50bd1178e2f183528d0716bc47c46758d8a06f435f45e38bc623fa322c4bf0b99178e4b685e30d9917a62bd87368bc717a42f185a912a6127c37189ad0dbe15fc3a4462d826220022fcc49b0ec917de2ba871e8bd3178c36489528bc715d443a45cd88c619d448145c78f8e13643ec45b98b76213202dc55700b615420e4c1c90d7d156637e88a50ea1139e001800709cd15362d785170b41151e27c84e28a03000c00380050cd5139e002867689cb0e042b4429b8b6a125414d8564878b126c1be88ee863b0d141e2427d83420c72032c27d00c9128e2378b5a844314cc11043b58b72139c1da84e487b714642d8859f07aa106c1ed85a101e2215422f8a5102fa12ec5a182d11535112e56689968893128c01e420f8176083a214c5830a8d0fe601b8436863b156c18e40eb833203aa1fac99115f10f3601d8ab887930664489439b8c5a1b8a0e2c1c50fcd0c6601d831880cb10740324367833e2bca1a3c00d15510c6e1a38886862714842a64221888a1a0a0efcb83101d0736110880283830f441b3415983be2e02097c16b0d81019e2e685d90fde019c2e340d185f20fca065c4d912e902061e680f507e9019e280812f089100960e685e9100a205c378808102b225ec24f831b104e22cc189834306d61a1c1cb858b0b0e019c068880d01961d5437287530eba009407c823b05fe06740e040cb8af6032a0e0c8c307f103462f486f1039a205c040815911660c4c1b581c0819717a4378897b039a205c0408159063622cc189836b0686209c40287910f761f7c3e3877d04760bfc37e80f90196200c1c6838f0ce6018c41840cb893e0e5c2c5858707f2019c0358ad90359019e2108803057a112c2ae83b300cd) (ReplayFast.packedGroup 6 0x1f22116cb230c7620341168a2f098a2d3a0d3c19904421adc121869500e2069a0ecc01d051a076456f428d8b6a09bc50883b3109d076659b801d051a008c1108033054e0f741f0836b044215ac2b486bd0a8a05340ec87ff0b9624ac04b833c854f008c1b5868706720cec0a08a05012e02641bc8027072a108405a8932851b16d4161425396fa0e52121c1990d6e209c2ae806f0da2010c02081c6845b1d143a1873b126e28ba110c19f0519074e19c833b140a074a00ec8c7003a084e2bd88fe831f1ebc3da87710b921eca029c1b50e450076029801d15bd04ee01185d10d0d049e3dc85710f6502560a981ee810b0e54540838e803b014c011801d08e202541a1836b06d202142df883d01122c440c8880d08fe06ec09387150a8e1c12093c7d30eee1bd4389895d047604ec0c74085810a1e42044c0890e7903fe1c682f707620c2206dc2a7045a0aa204ac053003a008c0c880db01fe02543e887df0ea21c6c3ec82210c8902560fd819903fe090c0d58095024e0e1c0b48a4083f716fc0fd819081ff0ce4138892b0486084c07f424383fe1aa2109c5bf03f703940eec1b514fd03fe39b87d10fbe1c6c3ec82211189039638e87490e96231438040db894215aa044c7490e8a1d1c3a1874b0a8e1cea042c7d10f8e1eec3ef877d0a8e1f6200ec0db010a106420b855b04a6014c011836b06d2039404483b10766201c00e8acd066225dc12c856302ba110a044c0bb101e28cc1ee8337058201a401c808881cb19bc06ec5770ce5036e04280230d4e105c20c892b012e0c3457a408584a62524011855d0342067c129805301ca0dac1b4808503ba0f8407f82830486037419883b301b503761e18381072e201c1c3862304260ff406e83af0cd211d430f87b10f9622bc3ba41dd86d21a1c1d8844b12ee158c4af8b0502560e541148b7c81cb008c2ae81a1033e094c029892b03f60f0c1ee824303ba0e5c40383870c460394109868b0ad611841fe83af81ba199433486330c3e2dcc5298a7b115e2e5c3ba40e58046014c129855d033e06840fd83c307ba03940eec55d0342067c4958253084e0e0425e8331016a0e4c475895f08c20ebc3e887df0ea21c6c2e381dd0c5d0ebe2df8afd14f62a8c333863f114606d437f40e5804615740d0819f04a607ec1d9808701ca0fd21c0c4d10b260acc56641fb92560ce419d81fb045e02641c683950766242c07e83f481b7080c06d424b8876164c1258acc83f70ce419d822f03a726a41ca40538046014c0cc882710c2157435b812d12460f6405d806f10860f8400189e1029a096450f81fb056e074c25b40539526014a173c16900350b860b58210854705ac0e94053804621d402982c30ab60b8405d82a3108607c41d784b085c3108c2108b5e80a70b0c2ae8053050706840cf828314390b0e28a826e8547162c56682b714650a1e0cf81a11256014e15e80530ff2161c4dd40538236014c3314237882a1a5c0888392843b0a6c5a041df863e07aa088c0b51381022e1b785af0516205c56d4023972a25ec04586c90046157c2f1811106de16bc1458817000600145b4411192f6022c364802315bd022e04580230abe178c4bd8111029e1a8c0ef87870f0a1e2c3c4870709f2173439e41df8046022c2af85e312f604440a78659168e1a8c0e88237168e1a8c0cc81d103be0d140ca821d03ea06ac0d6811300d614a43148314843b07440ca8463043a1614035865b035e189c51c41958fae06543a741df873a077c3a7421d83a2196410e82378d5a1d0c2e6870c843b0d1442f81df062a180c30388330cb616143eb84a30e31077e2de839d032b13e42e68718829f06640ff85a90b221be40d5411180462b7c0a7808b0046157c2f1897b033207fc0c881951482044425e87d10fbe1d4438d82210b9906562ea88068223022c0a7897b0abe178c0ff880d0796008c5888345032200340cc8a41097a06ac089811f020a0fec2788a2505b60b5c1098b3b044606540258665050e189c308811108561184151837d1431053e0118adf0046022c2af85e312f606640ff81ab063e049c5128169042629041cb88b5029e203434a806b062a180c3308833032a1f443ef87d90ea2128c38d4195879603720a7c345162615dc3d94111865a10ac58b846308f21dd206ec5bf0b2902560cc80eb03e200ec18f8a208047022c2af85e312f6066408885330d92014401183130f1a16bc43685090d6e0a2c2d083c307ca1a34362800314ae122452a842d068a192c30c866b078a1bda028c1990846053c1508afb0a16001405c81f1092e287a011c97b02221b242af85e30332065410e806f109204442af85e312f6066404586c9032a08742998023158601bc1e180bb0446000c0ef89b703da0b9c1cb812f00b2154c24e849b0cba0142011c06f078602ec0cc80dd012a245c07889870696287c455806b058628cc1cb849d004621a418a82650c06183440f406f817612c4105839480a31f3c31587c4804708dc434831500460b84301883b0c1a186c2ac8051103e141401f85ff00de27c4406419592f60444364808b0abe178c21281a903320a840ca8049017602541c0807500d60d2c510803b056e24cc519839509ee0e5c1e18237162110962af85e312f604440cc86c9043908de18a86030cc2183411b856f0ab1065605d82230006)) (q (ReplayFast.packedGroup 6 0x1661058259033e010a028c6a30b7e15bc3e787c50fba1cd41368718809b2b8c026801d0b6e0b0c0fd8954809b007401a83770932049c02c8a750ada0144025804702e60aac2028401101e0132028c059003a049c01a849900ee04f404f867507a60dfc028407780b20074093807681e7105c20c8044813f049c24c837707ae02e41bf809f01e6159420382d280ef041c33a83d300ed041e1eb805280b3007409380350932041c088804b02e6013400581a10176082c4db81f3042200e403682c100b1013602681cb033e05240f581f302b602d4170843c82e7012c20a814d02e6060c0ca81cb03a3068442d4195832a21f20e5c95f048e010a0b9c14d082a13bc0d08172832b067c0ad836682e7053420a83a30976257c1158042822304444b84127874e0652088c13d093216dc083864307a60dfc0288077857604441d4812700d901460268077039601441238251087205cc0224051887e257c3428050839710ec21e82470d0a0a0c0f54077839610fc21d865f00ed072e1238251050601140ad843d02e70d84279415b8d0a0832083c3d70172014c1bf8107009a01b40cb8124806b007401a805681f721e40ad877280b307841c940558f2e1dcc3de874506aa1c3a028c19f03d500d601a801d076e0164028850d15bd014600e80350b7603ec4bd8059076e01540bb817d02e6014456f40df86f6037a028c2a100a20b7c2108a1f04b2010a0b9c90f0aa207f41fd405580960a1400e817300aa2b7a0b9c01d0362287c18281728363066408f81ea82e7012c142801d0b76155c2a7817303622b7a0adc5ad0f7901560a682df036201542a480bb02b506c626a891504be02d457b815b87460d34021405981f600d400e83b70b7607d40e88237033201642a0815b044606c41d28a1f03be28820adc53d005a150402481cb050a14c4071805105be0d342058a1f008212bc0364059803a00d407d8237076e07d40e88059060a0c0c0ad82230006001c0028ae1069215dc337415b943e066405c81f1023f0c7c0d54059833216ec02c811f0446056c0d88555074a01b40fec1691441047e0cc85bb009207f4071840b081e0e941d4806d06f62264510811f049107f605c819902b622fc4db81f30aaa07f40368821163d016602882df0406287c1a485550806088c02c84af008108de00e8035076e2b8a0d8c1b106f61022101c3f9122907d61e981d387ae280a0e8c0350cf600720b1c7a10f1e1f3c3e284670ef5056e02c815b02c607aa0e5c04900a614c20d8c40d01be0e3a07dc01d0d7600d2030c3a500c201b201ac01d006a015e4b685e8806b007402b83c307e20e0c07d83a7006a007407d83a700da015c1d4838515be049e20a8147138212e207dc1b115be015c1e181b101f6049c00e85b70b2207fc0fd41c786f612842b241b180ae0f0c093801d034e0e0c1f88035893a00d42b787d10f462dbc3be87df0f8e221c51583e6834f16dc16140fb8fa21df43ef846d01f5049e00e819515be136c09341958b6e1f9c2c8412790c2088411b81a1057a2dea088c803101e10543f681110721015e00e8023024e2b7c044838307e2127401a8221032a0684407855d072e12c40378056832b248c21082bd10060e9412f8699069a18041424127803a049c0118ade827706d43974127803a008c20a8127075201b44e08b41028e232458182bb07120af42a4837f008614ba093c01d1006203c20a8b71071e2b4c581886103d213742ed4125887e05a421d410781720b4a02bc1f500ad00d63e787c514d200d202bc0570cb6189c0da86b481131b043a840578ade2a7c4ed87c6806b00d43e74053805e02e41bf808d008100be02380490de1008e2db83a7113a09bc1018acd05ae206c2068409163e0dec02b401d804600741ef8025005e0da434f833b04c209d41388a310b5216bc15389a5042e0c4c41c837f09ee009c0cf8b0315561a8c0fa81d10cb211a4318865700a616142b885bc80a706543ee402f804600741ef802f0b5e0a640e58564805f008c00e83df004a00bc09282a7024e1b7c23881a700a606642cc855d013a04ec41b8831004e0bcc1ca81071072076c04181b080a7008c00e83df004a0494093802f0dbe022402981d0834f00bc011801d07be009409281270dbe07440448471054e069c34f81d300a6281413c86a9072a076c5c541a786d6158c04e854305e620da029c053034e06d439641a7834e06d439941a78f721f743bd85470fad049e011801d07be009409282a70d0e00bc0e38217062620e435181d109ee05fc41e8a0714d20f04167825304c2111c319863d024e0ae42b881a70f1d0a9e024881504321c7c295424380921b32092c3df0b52238c16185a3102e296412b82ef04a500be011801d07be00943fa8b030d0e0504121802f054e177c0e3402f804600741ef80250fea1a1c0a08243045a054c092804d005e249c12c42a790c2278c0f2884283a70f7c34f81d3067609e429a42438fea0f7c10b831306fe08b40268125960615740cc8125087a0294404422d85ba13ca013c02b004e0d020d3c7c50fba04543bd401d834e00744bd86c90d71069e00e81a7093622cc011420b892207c209dc2330462094a017c419082e008c09d802b005d069e0d386a683b3082c25b41a78046076400e828d06d615ac24a81a710ea2214588822d0ae2) (q (ReplayFast.packedGroup 6 0x74247808b001a067c09a8005017226dc0f681f3020a042422d8281013a03641c7409d842217e41f4408b851a0dfc00e848f013a03fc052808b045e04341ca8513016a11641e0817505ba0b542a940ff805200ac22d40a5871a0e3c05c8061045e00aa04ec37f01fa141c48a869b016a17b2045c28d02820074247845b08ae144c51381530172166c044c92703dd021e3d987d301121efa037c27b0fe1014e00e841d083e104c0454051803a104c0434025803a0144037837f004a012413f833906820dac04e4025803a0144037837f014e009452f81150dba014c524814103aa2ba411a82cf0782281c31a815280a70dfc02989ef000e0014013406f803a014408a802507622b34037827f06720d041b488d5014e03fa037c3b100de106c44c80a680df201c1d880cb0aba22640cf827d00de2ba40cb80a4822b203c1c7806f014f107420f802680df15740cf8ae916f9014600e806f00a2156c20e841f008a02ec1bf880f136e201a028c06f00960124012801d022a124c13b887705d2029c028837f024e00341858030824f297c0fb4051814e0074037804b022a124c0288034822b01bc012801d014e045407f837f024e09ec015827d1631049e01280ff003a0454025804900aa050c52f823481ff007408a804b00920ec412f855d033e068413e860104f6050c07f4115923e032c36e40a780de00740538055009601240a1838c820f1ca439887230e4225e427140a7901e146c40183a3008901be012801d00de0dfc053841d083e022e05e8a5f05ca022a053c06f004a007405386dd020e124c07e80e704e6015207ec37f00a627bc0038005005603f2083c02500de029c36e8adf06fe007402989ef000e031a053c06f0b8200744a380a681cf116c22b81830a59029e03781070b820454112855d071e00dc0cc89c901ce242c01980a6822b015400e410786fe00740298803018e124c07e802b0746147400240fd95ce2c1a063c281160e02a628e8a0280df009400e806f083a107c20d80870762075c0c98899017a022e0158030810f007420d841f083a203c1c68b85017a00ac165803080df007403780cb0aba09f4043849304e60d1a043c06f01960074403855d04fa067c1d983b11132009456681b1010e00cc12f808b014a1154229822f021a0e54023813f01ce03f40c381650b1e158c0548b36814b201c06582350712188c2e9408b80de032c00e88070aba09f4012812907622b340d880a5068e0434130813f018e116427b817902da12f4045880c818f04fc0ba864d02d9027e36d87c681171db404f879d0fbe022c3a5409f8eda16ac04f808b0da60642037c01d018e041c249806e8223116409b81090dde2b02083c0c70066203c00e855d10520e3c03781990ac602d4073808701562cda07dc3fd09f6298a079c80f071a2e14015801705960a92065c3b1159a201c1d987f9028e0872045c3cb011501be2ae838d071e01bc13e40c78aba0cfc40c84e10b2502f620f841d134e19cc007867d0cee17bc253866a814b201c117838908ae188c296409f8e7a1d0c39d81150e89022e435882e811329ac3bb40778ff2198a037c22f0172018622d8a2708ad009600e841309160094581855d0342009c5748346804b0074245872b003a122c2098025006a015c02580510719015e17782eb08ad01461d88acd121100d622c82f308b5009600e848b0826009401a830700a100d62458413006a201c092824700ab09f42ae4035871e02d4198843b006a164a028c2c309b2032c028858b0d0a0a6c25c405189b2260421d803584a22b32012c01d0916009400e848b08260ec4403855d024a04ac5ae8346804b104c407838f016a0cc421e843b04962d7418b845a803b00d400e85b10d22007401a83d5004a008c2d8859f09ee05c410c82170382014402a878d051621b404585011692001c2cb800314aa295c33784c508cd015600e803507aa009401180510b62167c27b8171043207040e3805700c2147c17782e90d46031c0b18397074a02f4510811301f601bc313863308560152037c63d114615c438940618432085c2808b490a7e001c2cb800314aa295c56d800f0992119a02bc3d50b3e086402b851f05de0ba435180c7072e121437089fa80a3014401a801d07aa00940b88219042e16c42cf882d05220bbc1748061018d014600e803507aa00940b885b10b3e01441bd805705de0e5405d81e501e6157202bc219042e1b0a028c3d502e216c42cf8565014a01441778b03072a02ec079860080a3086410b8642809b00ec1d28ad2806b007401a83d1004a2a14011804d033215741188adf03321574413806f1245013600e803507a200940118ae2806b007402b801d006a0ddc2dc801d009a01dc0288adf0b6e0e9c0ff859080a300740d3808900a2027c0fe84f4813f0e9415b8b1f14662784111882502fa248c21084ba80a3066402884230842248c05d806f07a60f5c50189e102fa07641054089882a0ab402884dd00da0fec0a684a9163e088a03bc04d0332007403b81b103fe287c56f83a510ea022415b8a33013e12f42b787d10fbe1f1c38d85cd09ee0e8c35b8672813f0adc519842f0236248a028cb431192088c03683d715a5013600e804d00ee027c083805112a9041e2db83a70b22163456681db1039027e00e81a715c501de00e85f70069) (ReplayFast.packedGroup 6 0x1464271866e80a3006c00e8523008a01bc4718a5e809b007400d8029001202ec4078003072a148c15d82af11c6014a014c217152d0096026802300360074012841d0836104c4d3800f0cfa00ac01480170cee010c022859708ba13dc271866b01e60c2c15282d50325009607f8025022a2a5c00340258a4609ec22b4023803600741ed85b107aa05c42cf88570046085c27b8b490a7e295c00380030cde003c26080250916124c0ab868d0a02240c4d785c8804b1c2400dc01d0036009420e841f0836014405c80f100a9014602c8051051a007424780250836107c2ad801b011602ec036804b0a262124043845d10aa019201cc039124e0a52045c41f083a248a028c01d00a2124c012841300b202f405d841b083e156c00d806d1092082c00e8493004a104c05e845108362b7c0ff8acd0402022c519881b0ac60cf404b83fd013a2c8c07281cf036a041a04ec0fb039d022e403892680b3006c1e9801d004a156c02c80bb0006082c00e802508362b7c2db83a7159a206c5194059883e107406e89a680a3006c028805905e20fbc043c3350ad5016600e80250836107c20e855b003601640258045017601b611180a880a30074012841b083e107400d83d107a60144140805980b2215404e845c80b30164560845d008601960bd81d080b306e40bf81d1008501560238041034202a201ac31f03e1009600d801d004a123c1468059006a00340cf8135000a0f5c05c80f1122e02342cd89270072224a01ac01d003600942478059051a0f0c2cd80350a0e259403b8261126602d402a83d707c2031c07f82bd04e62614259876d072e12f403287a30e6e1f94196890d0ff901962b7894e80ab04540458ac0806b0074012848f0b360a3400d8035008e0f5c05c80c701fe015411789850282249c0a9867080ab007400d8025006a011c2478a4a806b123c02c8115006a03fc001802703a100d624780590016001c06b851300aa16ec01a855680b30bc417a8456804b0074086801d00b20a3c012801b0786166c032804707ae0f8405c80f10082032c296808713b21184245849304c208bc3b68985072e01b404f87908197032c425408780b20094032801d008e14b409c845880db1db42bb879b00da2634196406d810e1e22032c01d0aba0a3c00d806d00ca069c16183ef0ac60a1a032c01d00360a3c2ae806d03aa2de407383ef15d2019431a80d30c4607bc40380df1599034e00e828f070e0e2c1c0823505b6034a073c5b7074e2274566815901bf0acc1c9406d81fe035c03085b7074e08bc44e81590725016600e810d003a166c012801b00da122c06f8adf00b2280c05c80c700820af44c286dd096600b4229834c81bf0074036848b004a006c56f81d300b327bc28e814d09760e2c15e82a300b1035e1f78ae900c101b6036872a818f03bc07886ce815320fc0f9406d803a009400d83d700c20454036808b15bd0296114895e811714740a684bb03a20af4015406d87ae062400180fe80ab05e40ba8458806b0ffc2008564804f05ec0bf8458804b006c00e804b089a042c2ae401b803a009420d801b0046107c20e8035004e029201ac01b00460074012841f083a0124025804504460dfa012c01b003a009401a848f0b76144418180570aae153c0b2806d081a102406f8390806b013400e80250036022c0118035091613b4016806f00a900d600e8025009604e401a408b8576146c2fe806d0719009600d801d004a123c33d4077828e135c25a40258036008c0128ade80a30ddc2b54025804a01360cf8b190039009600e80510916006c011804d086e009403b880f095e000c09789ee80ef02a434d82bd0d31014600d8023003a013421b8025022a0dfc07e80ff09ba0af4003851d0d310096017828f0081006e00e801b051a009420f841b021202ec4078027072a050402582af00a1009e05d8027101d009600e801b091e009403b8135162a007400d848f00ee067c146802501160452053c927071d00e601c892480ef007400d848f00ee144402b8457072a09ec255407780360a34012801d091e045405c808b072a0684020822f068d014e0a080518782054c06c825880370094547801d00ee006c20d805300a202ec013c5d71131006e03b801d014e122c01380c7033e003400e859b0116104400d803b0282226a063c01d014e122c0138077033e00742cd808b000a104417389ee814f01dc395408b8b361b32013c025170e007401280a7004e02741ca838f059e0b04117808b0ba5009e00e8493091601dc01280c7017202ec0f3802710061b743ff40c7803a124c2458077004a0e541c782cf057a1b741e08b4301ae083c0208027804e031a053c077004a007408a80a701ce02e400e859b04860e54117827c814f02e4053411580c2215412b8458814f00742cd838f072a249c16782bd078203fc06b81a10416083a03bc01d014e124c03b84130836014405e83b11131029e00e80770826106c20f841d00a20ec418581931132005c01582a5017901de012801d021a01da04ec1850a5901de147855d03ca0e3c1ca83b300ee075411785d3030a022e0c0845e80ef078c03b8ab300822782012c01d004a123c146837f013a029c439808b021b067c58c409d804a0a341bf801d091e042404e851108ae09ec52480448213107420f80a58296269a04ec28d06fe)))) (q (q (ReplayFast.packedGroup 6 0x4623584830e2100064a28001084e0f7c00981a500b21edc0b783c3002a1e2416686af0daa1ecc3e486470ca2183430f832f065a2a9c07b826904ce00443a440158002109c1ef8013128a069402c87b702de0f0c00f878b0dae1acc3da87cb157a193c32386510266183430f82e3065e0cb455380f704ce1d2c008cabd0ca2187c323860d114a024c04887ef0bce17c40088871012a005200fc3df0026031c02c87b707862af4323860d0ca2187c1a786491076211c32781330c7e00044a2816f0042007c2bf8739042e0f940cc855d141a00b605d81d10602027200fcabd0c8e1834196832f0c9220ec423864f026600b41448abd0ca2187c327863f034a1ec407b801f05f213f44da8710803f2af4323860d065e024404988a5003e0cb43f785e50bce17d40088241044e21c2010c7b7003e0cb419780a7061e024c010802d85c617ac400402181ee1dd417d82630116130c4b0400187be004c02c87b7078611942b086490c9e1944312863f0266187c1a780010f3219e43bf87950f361e7430b879715ae151c07b85cf010e0bf425f823905f214dc135818d0bb9000602c83c3002611941ef87b70ac2194430f834f0c8e183432781330c9220ec4a281a502de00b4423832d1342007c01087d30f661f243df80f705c608f43a48267012602440338001099a045c44f40218026119402c83df0f6e1584323860d078625140d2802d0c9220ec423816f00420a24328861f069e193c0998625009e1ed43e587c10ae20b8c26387dd0182023c04fc57f0ec5023e3e08a41097a227c021c1130085013e009846500b20f7c3db85610c8e18341e18945034a00b44d0832d0c9220ec42386510c3e0d3c3278133009e1ef41718267017a2002027c01308ca01641ef87b70ac2191c30683c3128a069401689a10c9220ec42386510c3e0d3c32781330c4a28fc3fd81130472023c2bf875f009e1ce2047c01308ca0f7c4a280590f6e15c402187cf0e9e013e171862c8087066412e402d8ac2193c099863f0c9218943c187890f161e1c3c284bf147e1fec27c8801047e228c29b81010be6063408e40218ac2194430f834f0c8e183432781330c7e192431280a50b66013c103885901520cb44d080f7098e0b8c58b8267097e13e440088a30a6e0404098818d0041004e1a9894500260f941f1802d013e1f040658779090e1c52016c3e507c6120424184770e1e032c382401383862cc41ef8ac9128a010c063805907be1edc2b086470c1a0f0c292832d04c2194430f834f07ca0f8c009841300c2117c2ae802d10aa06745688b070b8a08d41cd82b306b226f419884350389022e17f82631122022c1fb40138ac2191c30689a1003e192441d88470ca2187c327863f0c4a033c07b857f02de1d7431084bf0ff6131c11c87030026238408c808f1279033e2bf875a8197104c246806104e62bba063c0591699010e2928217033216842e283010176010a061c46f0e2d022627c88d104ce09a436c86890c1e18c41978089100102f6098874481531dfc3c5876b13a61e1a053c7b10f061dc418d8794814b063c3c140a1808e012c578841b0229025e04b8394813f11f438a409d8b8a2b1204bc2eb045e021204ac2c7058a0fca021c55d083a107c021404f8ac2193c2fd804f0ca2187c31f86490c4a1a0435587750f921e643d887cb0f7a0bfc25f835f0186021c29d83f7059213f4045c0f503150226098874c80b3016459a402d886600b2043c4bf1082158201cc3e307ca00e2037c5230b4d01b6287882280cb0f8c1f28006802f000c003801680b31a9c029897a80af01cc192405386ea26e403e83a106ea1fac016856a80a31484148404d933212dc4cc84310975003610d859d01d20e54042800b001a08cc456403985020182013c5b70411009602b822f00c1008e00e801b00460f9410c881715e205c42d4810d017208641f28047015206641c780a702820252011c01b003a008c24785af06de0a2c2878ac08047006c00e8023004a0f7c1f180270916124c029804d0016068405d80030352082c10b831315a216a401c81af00e201445944053801a001414085251269013600d802507be028c00e8027092600cc245846107c6008c02682170626010c568841d0b52158c2cd80cf0df601462b881ce809b001c244896b09ce165c2808157001e00ac17f89f30cde00a625f85c9135e2382013c01b004a0f8c1ef83c30046007401480270016000c292821706262b440e885a902f6117413082810d2623d405d81a106960284034806b009a15c4594404d8f3616f44344029883e067c0028b490a4a0442013c01b004a0f8c00e8027082603fc030859b0149009e00d802507c6008c00e8029004e16a4026821715a1009e011801b004a0f7c01480a307c600740268525042e010c358841d045e009c2cd803300a601443f1405381120e4a028c0b51216270a026c0070912139c56085970a02003c07f84f709c6269a014c01b004a0f8c1ef83c300460074026800701fe00ac00b80db00520df40a781c90ca90136292804304e61ac2014cadb000e1b1424484e714ae0d1440880ff0056005c35f837d01b50096011801d009a0094086801d0926122c011804d003600a4028841d089e269c02288e30ae2295a028c023009a007400d802900a2001c2448a5109ce165c280800f09ee) (q (ReplayFast.packedGroup 6 0xec0b083bd148100c60cc8030808b00d4003800b008216a42db819903fe22ec1b1821f063e088c0f8804b00c628da00dc00b008216a400d80438f4615e43c9401b808216dc2d4800b0f4a001c00f819903fe011c3dd87ad0dfa0d4446e8791073218643a8400b800e002c00480410b52006c022880f146601e40968966806b001c0cc81ff0602017c0d64007803e06640ff8007008606ac0d68083006900963d2834b101a011c3a887910f5a009437e4047808e013e2bc8740808f06f42bc86ec808706640ff81ad0086290427584d903fe001c00f8083099603aa003c043148207fc02384e9000d011e023819903fe047a023c041008629042d485b7033207fc51281f101d206b40038a0b05a20b6c1c68a171092088a021c0410b52007c0cc81ff008a27dc021825b11ed010e4fa8a3a808307fc2c8804300820004022c3ad0035010e0ff858f0b220b740cc800913ea23a401e83c900be0f32020c1ff0b1e164416e819913ee05844fa803c803f06640ff8a13035606b4011807b00e2010c0ae803d003e163c16e8590803f06640ff81ad00e206ac509802300f6010c0828b5f02ba00f42db85a900ae01043d28045008e054c3fc82b5084212cc27b804f0b2a15e400f404f8b6e20343328607033207fc0d6807b1426008c0388043035604140ae85a9008a011c0a987f914820e5c2db804100ae01ac2bc804e808b066405f820b044622fa020c199035a01c403d8a1300460dac02c804500820fb40d14059833215744a08421013202fc0754043833207fc02140578b52231a027c7810f260d1418a4043959e289201fc19903fe163c2c88835066213ac06686eb024203aa01cc4d9082a262201bc7f90b2500c60ff81ac805b0d8c006807d13a900ae09780d90842110416c822b007a057c25c4029849a0c9c0978440804f06642da8a1103fe163c42786eb019a00d2012c3990c31007e10a8740802f26dc52e81ec802b1d0c1e3874080270dd402b4011937e01f42c589bd049e0ca2007c3eb00020fba006c07f06ea2afc0574007833206b4510807f02d200f2002c41513821104091812102a20b3c01e400380022cfc57e85770b861f52000c001166a0f5402c801d00460f6c013892e800301640008011166a0074011800515e2146420d81cd0006254453c800715de0cec1b58b36800f2cd40018059003a122c002851912a2008c0008af1039a001c140841b08b2004409c810310f60a4c2b54003966a000402c801d000a14642cf841b15e201b400180230022271453c800d071e0cec007856308b1003602c8b3500460044000801d000a2bc428c800300da271420d800d092611641c7800f82821b744b984b4801b016459a8001003a001428c859f00462bc40e6841b0022001c53c821b0502038c4f984570ac627640858033015a002408183e9166d001e02c802300de0072002c059166a000c011892e8007016459a801d000216a447185a30a32000c0748007003e0012003c48b082625dc062838f025e21ba002c001166a16a42d1800301d2009402c801d11c6146427b885711a6008c0088829066600341ca8397100e1be416582050b1e12f40188005001e159c0d9846100d61db418a86090c7e15fc15c40058f1215fc3aa4003804a016459a801d0002238c28c84f70b52215c46980230022000c00280170026001c249801514ed009602c8b35000216a400e88e308a6159a010c0b90109007e07680e9012e20da007c75b0ec21d8c3ae84e30ea5001e2738489000e001428085970cde138c00740118002016459a801d00462a5c292817d1046238c2cf8011003e106c0508b430976122c2b186dd05a213d419d838f006e29ba008c001008e016459a801d0a4a008c54b81810022012c00f80a1111227ca00fc059166a007429280010046238c497401585962baa008c00b083a117c1178a76800301641f183e5000201944b58003000a00ac008801d004627cc54e857f0cdd004e245841300c1004600088ed07ca0f8c0df400187be004c3fb801f00b20f0c1ef83e307ca05bc00083130a422cd400e841b002a15344f685a9002615d43ad869d0d8e1d8c3ab89e700420984196860f0c2220ec32b861d01a20042010c76312a201843ae84930ea608ec4ad8640803f000459a8059003a00544f685a910e9005602c801d083614841f283e307be06040be811513e612ec2498a828023211c3ad87630ece279c07b8a4f01020fcc04a893d0022133c214400187c601640008517166a00742a685af091e06040bb885308ba016c14b887e80230e7407b8081007e07e42ec400180b20004011801f0002016400e8011002a11fc34986a508f623ea00ac001002201640118015003f027c3e9401180b2007429283e307be122c20989510022116409b895f16ba0a4c52240159726000402c801d0046004c00a86930d4d00562bf87530eb61d7438182ff0051004e02c8b108023016400e852500460f941f183df0916104c0658951022a00e45ae8ad1004a10ec09285a90aba197c11688d88003004c00087db0f9a030c00980010bc6085c4a283e5002206642ae802d157500461e187cd00b20f7c3db879f0fb61f542f180890c4a1f0c25f85710856010c3f0400187be004c02c80010efe1e543cd879d0c2e1e643f9864f026611ac14e40018026000400884730f95) (ReplayFast.packedGroup 5 0x6c01782bd084226141d58147168205ac338401b8172006c1c783ad053e000414189b7004203b44638221008600fc2b78b288037008414180f101de055400d898480430a0c05c8049004203c40f9810f008d006e05c81ed136e0adc046801b007901860198392807700ec1b9807d048a0c9202fc2bd050500e602f8acb0071017e281858c8037036406a801b057a010a02ec0330726129402a405b9542008c35c405985061572028c023003a01440074013849a004a014c07d0051015e349800c80ab0154105838f07260bb414840558172204a014c0290246211419281ad049a00ea014c1af0366156c014803a805703540f74005800a00aa028c48b073d012e2d485a0808f010402a404581662d7a020c0b716bd00fe0398b5e806702ec5af403180be2d7a016c82d0d4d004e1418860801b01f41ba8033001a22f401880e1002600b4051854b033a09544df80c9035d00b601688b6802700c41ba88bd01c2004c1b280a2807316441dd88e8805b0dac4dc802d080e22f2013c5b71055003e007800115be1da4003802712b2009c2bb894c804f1cbc2bb8736801f009c45c800f0fad009e01c87a9004e1d0201cc57d0e9200e4003813a804f00e4003857d0089003e2be87aa8017147c028400980160024588400b80961a9a004c80b0b6a002c1958027001225ec1da800e804f009c005832b0622223424d85b5076e1392013c03f004e002c195880b0b6a20b4004800f801e01042848038804f009c4bd400b911a126c405800b0ede15e43be400b901625ec003800b12861eb2005c6a712f6015c003880b111a126c24784610b6a22dc1da87a500161e8c02387d080170c443b680590f621e54132864b00160e5c31b87b280b30e6445086030c1a15ec2d24057807e23f2025c3750b6a15a2023c64b072e134c01c40458e1606dc393404380d22d7a020c5a101e2167a007c291001e145c41140398eb21d842c087a8805700e4015403f8b6a23e201dc19b033a2d7a002c03f09b218dc41a866d01b20012015c41509b220d42c680d9007a059c015898e8073137c2c6881b05b200e201ac19903e100c61ba807d0155009610c82170521007e3a083990e85006e058839280170f3c0a240099666168417a85a2800f07fc0cc800711ba00d40208009088a002c00385a90b6e007c0cc81ff0062020c02e820b0aba006c1118049122e026c19d83690b95006e01280428013002c02085a90332157400484130fa215e43d3400980360664003855d0016002402085a90b6e007c0ff8045006201ac041807503e200ec07587f90836290437987d10f0e1ec43d3839701f20d6c1e389d08077))) (q (ReplayFast.packedGroup 4 0xc9c1b880130099003601e800d00b22acc03b86a1064e0c941b683be801b002401e83190ab610542f08021077e00b45714009801207940f380e90d6e08840198031008a21840068021003e00743fc83b9151e00a200fc00903ce08840f286b700622184074800d00420114019801f151e00b41df82b1156e12da010c323064e0dc4026401f90ea009432e401b803e252a004c0091296006c00e801f8ae621d200ec5a90071006e0048015929600462bc88c6801b002c4f040098002000c111800902fa00d450f82b715490026110800900022b8a004c039075a0024141805c800b00143534009875a00842c4811a800b294c002805300361d0402b800d002215cc3a74005800a1d1400a856906fa0dac39d873d005e1d3c004874b004e1d0c17f873f063a252c007896d093e1c7200ac73d005e1d3c2d4801d0e7a00bc3a785a90ea20014004874b004e1d0c349873b05fe0d5c011801f002a0fcc302803680471cf4017874f0b52008c3658738800b1cf4017874f132200142d4875100a2013a00ec751003a013a002c73d005e1d3c002800e805f00bc0008573129500de39d88a10e8900be2c1831100b5009e43a80270d4d00a615f84b680430eb401b80b51376017c02a401b86ea00a2008c371001226b401d80108007006c00780028037) (q (ReplayFast.packedGroup 3 0x446382130007003c001800710ea00bc5808004800f001c4bd400384420044004803300060104005801480130024001800d00231adc0cc81dd0009003614184ad00b1000e00483a3001a000c4a5801300960042009c0090746003400d8003829a051c001835d07560a4417689c700c207a435b400d80120e8c00680130ab61b9414140138d6e00cc0f9400d80120e8c00680130d6e00c40f9401380260034004855b03320a0c25d822b06420dd400c89830055004e0068009140e007400987f90035004e1d1885d096a287c566855b084200c400b400d8026003400ec2dd059e12da006c0090026281c00640138646) (ReplayFast.packedGroup 0 0x7e9000606ec000871680071d34000c0011296000c2c088fe8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h28 h32 h58 h59 h61 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1516,Z2469,Z3696⟩,⟨Z468,Z1794,Z2664,Z3927⟩,⟨(R u1 Z795 1),Z2034,Z2813,(R (R Z4033 u84 84) u91 91)⟩,⟨(R u71 Z1153 71),Z2271,(R u61 (R u57 Z3124 57) 61),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1584 u96 96),(R u121 Z2531 121),Z3763⟩,⟨(R Z525 u91 91),Z1841,(R Z2696 u84 84),Z3956⟩,⟨Z880,(R (R Z2164 u105 105) u122 122),Z2847,Z4051⟩,⟨(R u121 Z1261 121),Z2353,(R (R Z3259 u123 123) u125 125),Z4130⟩⟩,⟨⟨(R u71 Z308 71),Z1716,(R Z2592 u122 122),Z3830⟩,⟨(R u6 Z644 6),(R Z1901 u69 69),Z2755,(R Z3982 u84 84)⟩,⟨Z1034,(R (R Z2222 u105 105) u123 123),Z2891,(R Z4068 u91 91)⟩,⟨(R u28 Z1383 28),Z2381,(R Z3314 u96 96),Z4149⟩⟩,⟨⟨(R u65 Z402 65),Z1746,Z2647,Z3880⟩,⟨(R u71 Z717 71),(R u7 Z1977 7),Z2788,Z4016⟩,⟨(R u70 Z1093 70),Z2241,(R (R (R Z3073 u58 58) u59 59) u64 64),Z4085⟩,⟨Z1462,Z2421,Z3382,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1528 u96 96),Z2482,Z3712⟩,⟨Z473,Z1799,Z2674,Z3933⟩,⟨(R u65 Z830 65),Z2059,Z2834,(R Z4038 u84 84)⟩,⟨Z1163,Z2311,Z3199,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1670 65),(R (R Z2562 u49 49) u58 58),Z3780⟩,⟨Z575,Z1850,Z2736,Z3966⟩,⟨(R Z895 u84 84),(R Z2169 u122 122),Z2854,Z4055⟩,⟨Z1312,Z2359,Z3291,Z4135⟩⟩,⟨⟨(R u71 Z312 71),Z1724,(R (R Z2616 u49 49) u59 59),Z3859⟩,⟨(R u70 Z664 70),(R u6 Z1925 6),Z2764,Z3991⟩,⟨Z1041,Z2226,Z2902,(R Z4072 u91 91)⟩,⟨(R u32 (R u28 Z1387 28) 32),Z2387,Z3318,Z4153⟩⟩,⟨⟨(R Z417 u105 105),Z1763,Z2651,Z3885⟩,⟨(R u71 Z726 71),(R u71 Z1994 71),Z2796,Z4021⟩,⟨(R u70 Z1102 70),Z2257,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4089⟩,⟨Z1471,Z2427,Z3496,Z1471⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1533 u96 96),Z2487,Z3719⟩,⟨Z490,Z1825,Z2679,Z3937⟩,⟨Z840,Z2117,Z2838,(R Z4042 u84 84)⟩,⟨Z1193,(R Z2326 u125 125),(R (R Z3207 u122 122) u125 125),Z4122⟩⟩,⟨⟨(R Z188 u84 84),(R u65 Z1682 65),Z2573,Z3786⟩,⟨Z610,Z1881,Z2745,Z3970⟩,⟨Z913,(R (R Z2194 u41 41) u59 59),Z2858,Z4059⟩,⟨(R Z1320 u122 122),Z2363,Z3296,Z4141⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1731,Z2623,Z3863⟩,⟨(R u70 Z673 70),(R u70 Z1941 70),Z2780,Z4000⟩,⟨(R Z1051 u69 69),Z2230,Z2907,(R Z4076 u91 91)⟩,⟨(R u32 (R u28 Z1393 28) 32),Z2409,Z3335,Z4157⟩⟩,⟨⟨Z450,Z1774,Z2655,(R Z3910 u91 91)⟩,⟨(R u71 Z732 71),(R u71 Z2002 71),Z2802,Z4025⟩,⟨(R u7 Z1129 7),Z2263,(R u61 (R u57 Z3110 57) 61),Z4105⟩,⟨(R Z1479 u125 125),Z2435,Z3633,(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1576,(R u121 Z2523 121),Z3758⟩,⟨Z507,Z1833,Z2687,Z3948⟩,⟨Z858,(R Z2143 u58 58),Z2843,(R Z4046 u84 84)⟩,⟨(R u121 Z1249 121),Z2330,Z3246,Z4126⟩⟩,⟨⟨(R u70 Z278 70),Z1701,Z2586,Z3826⟩,⟨Z622,Z1889,(R Z2751 u125 125),Z3976⟩,⟨(R (R Z945 u84 84) u91 91),(R (R Z2217 u105 105) u123 123),(R Z2884 u64 64),(R Z4063 u91 91)⟩,⟨(R u28 Z1378 28),Z2372,Z3304,Z4145⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1742,(R Z2642 u123 123),Z3875⟩,⟨(R u70 Z679 70),(R u70 Z1949 70),Z2784,Z4009⟩,⟨(R u6 Z1076 6),Z2235,Z2911,Z4081⟩,⟨Z1456,Z2414,Z3372,Z4161⟩⟩,⟨⟨Z457,Z1783,Z2659,Z3919⟩,⟨(R u32 Z758 32),Z2019,Z2807,Z4029⟩,⟨(R u71 Z1146 71),Z2267,(R u61 (R u57 Z3117 57) 61),Z4109⟩,⟨(R u32 Z1496 32),(R Z2461 u64 64),Z3653,(R u32 Z1496 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1517,Z2473,Z3707⟩,⟨Z469,Z1795,Z2665,Z3928⟩,⟨(R u65 Z821 65),Z2045,Z2817,(R Z4034 u84 84)⟩,⟨(R u71 Z1155 71),Z2276,Z3158,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1585 u91 91) u96 96),(R u121 Z2532 121),Z3775⟩,⟨(R Z526 u91 91),Z1846,(R Z2697 u84 84),Z3958⟩,⟨Z889,(R (R Z2166 u105 105) u122 122),Z2849,Z4052⟩,⟨(R Z1263 u91 91),Z2356,(R (R Z3260 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u71 Z309 71),Z1720,(R Z2593 u122 122),Z3831⟩,⟨(R u6 Z648 6),Z1905,Z2757,Z3984⟩,⟨Z1035,Z2223,Z2892,(R Z4069 u91 91)⟩,⟨(R u28 Z1384 28),Z2382,(R Z3315 u96 96),Z4150⟩⟩,⟨⟨(R u65 Z405 65),Z1751,Z2648,Z3881⟩,⟨(R u71 Z720 71),(R u7 Z1978 7),Z2790,(R Z4017 u91 91)⟩,⟨(R u70 Z1097 70),Z2252,Z3095,Z4086⟩,⟨Z1465,Z2422,Z3384,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1529 u96 96),Z2483,Z3713⟩,⟨Z474,Z1820,Z2675,Z3934⟩,⟨(R u65 Z832 65),Z2060,Z2835,(R Z4039 u84 84)⟩,⟨(R u32 Z1172 32),Z2317,Z3200,Z4119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1673 65),(R (R Z2563 u49 49) u58 58),Z3782⟩,⟨(R Z577 u92 92),Z1851,Z2738,Z3967⟩,⟨(R Z897 u84 84),Z2170,Z2855,Z4056⟩,⟨(R (R Z1317 u92 92) u122 122),Z2360,Z3292,Z4138⟩⟩,⟨⟨(R u71 Z313 71),Z1725,(R (R Z2618 u49 49) u59 59),Z3860⟩,⟨(R u70 Z667 70),(R u70 Z1935 70),Z2765,Z3993⟩,⟨Z1043,Z2227,Z2903,(R Z4073 u91 91)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z2388,Z3319,Z4154⟩⟩,⟨⟨Z421,Z1768,Z2652,Z3904⟩,⟨(R u71 Z727 71),(R u71 Z1997 71),Z2797,Z4022⟩,⟨(R u70 Z1103 70),Z2259,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4102⟩,⟨(R Z1476 u125 125),Z2430,Z3498,(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1534,(R u121 Z2516 121),Z3721⟩,⟨Z493,Z1827,Z2681,Z3938⟩,⟨Z845,(R (R Z2138 u41 41) u58 58),Z2839,(R Z4043 u84 84)⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2327 u105 105) u125 125),(R (R Z3209 u122 122) u125 125),Z4123⟩⟩,⟨⟨(R Z190 u84 84),(R u65 Z1685 65),Z2579,Z3787⟩,⟨Z612,Z1883,(R Z2747 u125 125),Z3971⟩,⟨Z916,(R Z2195 u59 59),Z2859,Z4060⟩,⟨(R (R Z1321 u92 92) u122 122),Z2365,Z3298,Z4142⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1733,Z2626,Z3866⟩,⟨(R u70 Z674 70),(R u70 Z1944 70),Z2781,Z4003⟩,⟨(R Z1053 u69 69),Z2231,Z2908,Z4078⟩,⟨(R u32 (R u28 Z1394 28) 32),Z2410,Z3337,Z4158⟩⟩,⟨⟨Z451,Z1775,Z2656,Z3912⟩,⟨Z735,(R u71 Z2003 71),Z2803,Z4026⟩,⟨(R u71 Z1139 71),Z2264,(R u61 (R u57 Z3111 57) 61),Z4106⟩,⟨(R Z1480 u125 125),(R Z2456 u64 64),Z3641,(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1581 u91 91) u96 96),(R u121 Z2525 121),Z3759⟩,⟨Z513,Z1836,Z2690,(R Z3950 u91 91)⟩,⟨Z860,Z2154,Z2844,(R Z4047 u84 84)⟩,⟨(R u121 Z1251 121),Z2340,Z3247,Z4127⟩⟩,⟨⟨(R u70 Z279 70),Z1707,(R Z2588 u122 122),Z3827⟩,⟨Z625,Z1892,(R Z2752 u125 125),Z3977⟩,⟨(R (R Z948 u84 84) u91 91),(R (R Z2219 u105 105) u123 123),(R Z2885 u64 64),(R Z4065 u91 91)⟩,⟨(R u32 (R u28 Z1380 28) 32),Z2374,Z3307,Z4146⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1743,(R Z2644 u123 123),Z3876⟩,⟨Z682,(R u70 Z1950 70),Z2785,Z4011⟩,⟨(R u70 Z1086 70),Z2236,(R u121 Z2943 121),Z4082⟩,⟨Z1457,Z2416,Z3373,Z4162⟩⟩,⟨⟨Z459,Z1784,Z2660,Z3920⟩,⟨(R Z786 u96 96),Z2022,Z2808,Z4030⟩,⟨(R u71 Z1148 71),Z2268,(R u61 (R u57 Z3118 57) 61),Z4111⟩,⟨Z1512,Z2463,Z3656,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1525,Z2475,Z3708⟩,⟨Z471,Z1797,Z2666,Z3930⟩,⟨(R u65 Z824 65),Z2051,Z2824,(R Z4036 u84 84)⟩,⟨(R u71 Z1156 71),Z2304,(R (R Z3184 u58 58) u64 64),Z4116⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1586 u91 91),Z2537,Z3776⟩,⟨Z554,Z1848,(R Z2698 u84 84),Z3960⟩,⟨(R Z892 u84 84),(R (R Z2167 u105 105) u122 122),Z2850,Z4053⟩,⟨Z1269,Z2357,(R Z3261 u125 125),Z4132⟩⟩,⟨⟨(R u71 Z310 71),Z1721,Z2594,Z3854⟩,⟨(R u6 Z651 6),(R u6 Z1918 6),Z2758,(R Z3986 u91 91)⟩,⟨Z1037,Z2224,Z2896,(R Z4070 u91 91)⟩,⟨(R u28 Z1385 28),Z2383,(R Z3316 u96 96),Z4151⟩⟩,⟨⟨(R u65 Z408 65),Z1754,Z2649,Z3883⟩,⟨(R u71 Z721 71),(R u71 Z1988 71),Z2793,Z4018⟩,⟨(R u70 Z1099 70),Z2253,(R (R Z3099 u122 122) u123 123),Z4087⟩,⟨Z1466,Z2424,Z3385,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1530 u96 96),Z2485,Z3716⟩,⟨Z484,Z1823,Z2676,Z3935⟩,⟨(R u65 Z834 65),Z2061,Z2836,(R Z4040 u84 84)⟩,⟨(R u32 Z1178 32),(R (R Z2323 u105 105) u125 125),(R (R Z3205 u122 122) u125 125),Z4120⟩⟩,⟨⟨Z141,(R u65 Z1676 65),(R (R Z2565 u49 49) u58 58),Z3783⟩,⟨(R Z578 u92 92),Z1879,Z2739,Z3968⟩,⟨Z907,(R (R Z2191 u41 41) u59 59),Z2856,Z4057⟩,⟨(R (R Z1318 u92 92) u122 122),Z2361,Z3293,Z4139⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1727,(R Z2619 u59 59),Z3861⟩,⟨(R u70 Z668 70),(R u70 Z1938 70),Z2766,Z3995⟩,⟨Z1045,Z2228,Z2904,(R Z4074 u91 91)⟩,⟨(R u28 Z1389 28),Z2389,Z3320,Z4155⟩⟩,⟨⟨Z437,Z1769,Z2653,(R Z3906 u84 84)⟩,⟨(R u71 Z729 71),(R u71 Z1999 71),Z2800,Z4023⟩,⟨Z1105,Z2261,(R (R Z3104 u92 92) u122 122),Z4103⟩,⟨(R Z1477 u125 125),Z2432,Z3570,(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1541 32),(R u121 Z2519 121),Z3722⟩,⟨Z501,Z1828,Z2684,Z3944⟩,⟨Z849,(R (R Z2140 u41 41) u58 58),Z2840,(R Z4044 u84 84)⟩,⟨(R (R Z1214 u84 84) u96 96),(R (R Z2328 u105 105) u125 125),(R (R Z3236 u59 59) u64 64),Z4124⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1687 u105 105),Z2580,Z3789⟩,⟨Z616,Z1884,(R Z2748 u125 125),Z3972⟩,⟨Z919,Z2201,(R Z2880 u64 64),Z4061⟩,⟨(R u32 (R u28 Z1376 28) 32),Z2369,Z3301,Z4143⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1736,Z2630,Z3868⟩,⟨(R u70 Z676 70),(R u70 Z1946 70),Z2782,Z4005⟩,⟨(R Z1056 u69 69),Z2232,Z2909,Z4079⟩,⟨(R u28 Z1395 28),Z2411,Z3339,Z4159⟩⟩,⟨⟨Z453,Z1777,Z2657,Z3916⟩,⟨(R u32 Z749 32),(R u71 Z2004 71),Z2805,Z4027⟩,⟨(R u71 Z1142 71),Z2265,(R u61 (R u57 Z3112 57) 61),Z4107⟩,⟨Z1481,(R Z2458 u64 64),Z3645,Z1481⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1582 u91 91) u96 96),(R u121 Z2528 121),Z3760⟩,⟨(R Z521 u91 91),Z1837,Z2694,Z3951⟩,⟨Z866,Z2158,Z2845,(R Z4048 u91 91)⟩,⟨(R u121 Z1252 121),Z2341,Z3257,Z4128⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1710,(R Z2589 u122 122),Z3828⟩,⟨(R Z627 u69 69),Z1895,Z2753,Z3978⟩,⟨(R (R Z949 u84 84) u91 91),(R (R Z2220 u105 105) u123 123),Z2886,(R Z4066 u91 91)⟩,⟨(R u32 (R u28 Z1381 28) 32),Z2377,(R Z3312 u96 96),Z4147⟩⟩,⟨⟨(R u65 Z396 65),Z1744,(R Z2645 u123 123),Z3877⟩,⟨Z686,(R u70 Z1951 70),Z2786,Z4013⟩,⟨(R u70 Z1089 70),Z2237,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4083⟩,⟨Z1459,Z2419,Z3375,Z4163⟩⟩,⟨⟨Z463,Z1786,Z2662,Z3924⟩,⟨(R Z789 u96 96),Z2025,Z2809,Z4031⟩,⟨(R u71 Z1150 71),Z2269,(R u61 (R u57 Z3122 57) 61),Z4112⟩,⟨Z1513,Z2464,Z3658,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1526,Z2477,Z3710⟩,⟨Z472,Z1798,Z2667,Z3932⟩,⟨(R u65 Z828 65),Z2054,Z2833,(R Z4037 u84 84)⟩,⟨Z1158,Z2306,Z3198,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u1 Z1644 1),Z2541,Z3778⟩,⟨(R Z574 u92 92),Z1849,(R Z2699 u84 84),Z3964⟩,⟨(R Z894 u84 84),(R (R Z2168 u105 105) u122 122),Z2853,Z4054⟩,⟨(R (R Z1294 u25 25) u58 58),Z2358,(R (R Z3263 u123 123) u125 125),Z4134⟩⟩,⟨⟨(R u71 Z311 71),Z1722,(R (R Z2615 u49 49) u59 59),Z3858⟩,⟨(R u70 Z661 70),(R u6 Z1923 6),Z2759,Z3987⟩,⟨Z1039,Z2225,Z2897,(R Z4071 u91 91)⟩,⟨(R u32 (R u28 Z1386 28) 32),Z2385,Z3317,Z4152⟩⟩,⟨⟨(R u65 Z411 65),Z1760,Z2650,Z3884⟩,⟨(R u71 Z723 71),(R u71 Z1993 71),Z2794,Z4020⟩,⟨(R u70 Z1100 70),Z2255,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4088⟩,⟨Z1468,Z2425,Z3413,Z1468⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1531 u96 96),Z2486,Z3718⟩,⟨Z487,Z1824,Z2678,Z3936⟩,⟨(R u65 Z837 65),Z2063,Z2837,(R Z4041 u84 84)⟩,⟨(R u32 Z1181 32),(R (R Z2325 u105 105) u125 125),(R (R Z3206 u122 122) u125 125),Z4121⟩⟩,⟨⟨Z161,(R u65 Z1679 65),Z2570,Z3784⟩,⟨(R Z579 u92 92),Z1880,Z2742,Z3969⟩,⟨Z911,(R (R Z2193 u41 41) u59 59),Z2857,Z4058⟩,⟨(R (R Z1319 u92 92) u122 122),Z2362,Z3295,Z4140⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1730,Z2621,Z3862⟩,⟨(R u70 Z670 70),(R u70 Z1940 70),Z2768,Z3999⟩,⟨Z1048,Z2229,Z2906,(R Z4075 u91 91)⟩,⟨(R u32 (R u28 Z1392 28) 32),Z2394,Z3333,Z4156⟩⟩,⟨⟨Z442,Z1773,Z2654,Z3908⟩,⟨(R u71 Z730 71),(R u71 Z2000 71),Z2801,Z4024⟩,⟨Z1110,Z2262,(R u61 (R u57 Z3106 57) 61),Z4104⟩,⟨(R Z1478 u125 125),Z2433,Z3613,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1575,(R u121 Z2522 121),Z3749⟩,⟨Z504,Z1830,Z2685,(R Z3946 u84 84)⟩,⟨Z852,(R (R Z2141 u41 41) u58 58),Z2841,(R Z4045 u84 84)⟩,⟨(R (R Z1215 u84 84) u96 96),Z2329,Z3245,Z4125⟩⟩,⟨⟨(R u70 Z277 70),Z1693,Z2583,Z3791⟩,⟨Z618,Z1886,(R Z2750 u125 125),Z3974⟩,⟨Z937,Z2203,(R Z2881 u64 64),Z4062⟩,⟨(R u28 Z1377 28),Z2371,Z3302,Z4144⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1741,(R Z2641 u123 123),Z3874⟩,⟨(R u70 Z677 70),(R u70 Z1947 70),Z2783,Z4007⟩,⟨Z1057,Z2234,Z2910,Z4080⟩,⟨Z1455,Z2412,Z3341,Z4160⟩⟩,⟨⟨Z454,Z1778,Z2658,Z3918⟩,⟨(R u32 Z755 32),Z2005,Z2806,Z4028⟩,⟨(R u71 Z1144 71),Z2266,(R u61 (R u57 Z3116 57) 61),Z4108⟩,⟨(R u32 Z1494 32),(R Z2460 u64 64),Z3652,(R u32 Z1494 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1583 u91 91) u96 96),(R u121 Z2529 121),Z3762⟩,⟨(R Z524 u91 91),Z1839,(R Z2695 u84 84),Z3952⟩,⟨Z876,Z2161,Z2846,Z4049⟩,⟨(R u121 Z1260 121),Z2342,(R (R Z3258 u123 123) u125 125),Z4129⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1715,(R Z2591 u122 122),Z3829⟩,⟨(R Z628 u69 69),(R Z1900 u69 69),Z2754,Z3980⟩,⟨Z1032,(R Z2221 u123 123),Z2890,(R Z4067 u91 91)⟩,⟨(R u32 (R u28 Z1382 28) 32),Z2379,(R Z3313 u96 96),Z4148⟩⟩,⟨⟨(R u65 Z399 65),Z1745,(R Z2646 u123 123),Z3878⟩,⟨(R u71 Z714 71),Z1952,Z2787,(R Z4015 u84 84)⟩,⟨(R u70 Z1091 70),Z2240,Z3052,Z4084⟩,⟨Z1460,Z2420,Z3380,Z4164⟩⟩,⟨⟨Z466,Z1789,Z2663,Z3926⟩,⟨(R Z790 u96 96),Z2028,Z2811,(R Z4032 u84 84)⟩,⟨(R u71 Z1152 71),Z2270,(R u61 (R u57 Z3123 57) 61),Z4113⟩,⟨Z1514,Z2466,Z3689,Z1514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
