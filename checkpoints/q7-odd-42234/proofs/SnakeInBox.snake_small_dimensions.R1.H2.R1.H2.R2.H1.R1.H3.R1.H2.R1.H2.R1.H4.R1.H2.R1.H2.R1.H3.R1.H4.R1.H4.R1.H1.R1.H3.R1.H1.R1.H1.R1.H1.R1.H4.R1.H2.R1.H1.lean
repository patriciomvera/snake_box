import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811091) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (node (lf 106115557187741) (lf 16912466044) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930329)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 1105992) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 47832446984211) (lf 3457327) (lf 47832446984211) (lf 47832446984211)) (node (lf 11215908654132681342992) (lf 119856968712216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12101532530700077006856) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3408215) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558553) (lf 14362001480) (lf 35737953558553) (lf 35737953558553)) (lf 8781650092566125297862) (lf 59930565189709))) (node (node (node (lf 873787397950718084) (lf 1925307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6778363941) (lf 10201636888) (lf 6778363941) (lf 6778363941)) (lf 9298010295745849426076) (lf 14967087323)) (node (node (lf 1204243) (lf 3522835) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 1966215) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 1008928926708973726)) (node (node (lf 7895918115861830975622) (lf 3506487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3408225) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974297) (lf 16107864148) (lf 101717107974297) (lf 101717107974297)) (lf 5839151171) (lf 139104396091621))) (node (node (node (lf 1237127) (lf 8523604031) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 14630821978) (lf 6912598055) (lf 6912598055)) (lf 96114251527134608588390430) (lf 68725718556749)) (node (node (lf 29139004465171) (lf 3244315) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 12886089792) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996881045) (lf 126456051843126) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 8121032807)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 128657491050586) (lf 34638710399003) (lf 34638710399003)) (lf 121510330671253) (lf 69826438324271))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 7046832167) (lf 1089662) (lf 7046832167) (lf 7046832167)) (lf 4362592289) (lf 123709890928797)) (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 15704662122) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98531217821735768159698950) (lf 6778806307)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579116744491030) (lf 136351925076026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 61030211084387)) (node (node (lf 87046201075363972919820304) (lf 3539315) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738222026797) (lf 138553766936676) (lf 35738222026797) (lf 35738222026797)) (lf 122610110881943) (lf 132507192107241)))) (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3506559) (lf 3422904355) (lf 3422904355)) (lf 139100906021045) (lf 1117015867454554264)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 14362402902) (lf 129204361732267) (lf 129204361732267)) (lf 869299194036617376) (lf 69825364418639)) (node (node (lf 84023517546408279781031942) (lf 3260721) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 128653061865496) (lf 132504104607917) (lf 132504104607917)) (lf 58829979639883) (lf 129757943210180)) (node (node (lf 6241361941) (lf 3539287) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136281) (lf 15435874376) (lf 66524279136281) (lf 66524279136281)) (lf 12396644407632502292496) (lf 68726792429645))) (node (node (node (lf 303109) (lf 8389501021) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 12214902838) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 1810525)) (node (node (lf 5570207763) (lf 3162391) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 16912539772) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 1843297)) (node (node (lf 13745439023113) (lf 3440955) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834773) (lf 16107601972) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398212802) (lf 128108608413863)) (node (node (lf 2214846487) (lf 3375461) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 119861129461846) (lf 136901614297241) (lf 136901614297241)) (lf 102157552558725185994768402) (lf 139104396091565))) (node (node (node (lf 79791760533807327459983364) (lf 8523849825) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 15301910628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 105181121531399715324264476)) (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 123709890961569)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366241058964) (lf 138550679928886) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 7047258185)) (node (node (lf 14966579355) (lf 3506539) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 14630764634) (lf 34638576050203) (lf 34638576050203)) (lf 120960574849172) (lf 13503584176538449985582))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (node (lf 3825508361) (lf 1187975) (lf 3825508361) (lf 3825508361)) (lf 4362477601) (lf 139103053717661)) (node (node (lf 6641530511650192507012) (lf 3424553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 16644186232) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 123705863954585) (lf 3449251) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 136354877866086) (lf 33539064504349) (lf 33539064504349)) (lf 122060287959190) (lf 132507192074417)))) (node (node (node (node (lf 1335429) (lf 16712007864) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 51133398278171)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15033491552) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 123710025195735)) (node (node (lf 100615985504407) (lf 3424565) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 10201579544) (lf 3959857203) (lf 3959857203)) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3490139) (lf 10537361557) (lf 10537361557)) (node (lf 3825639449) (lf 16912449608) (lf 3825639449) (lf 3825639449)) (lf 1008921229322190992) (lf 13429788191944442740780))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 1026915284114751620) (lf 12885991488) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148527) (lf 53332555816989)) (node (node (lf 82814444134824463330082835) (lf 3375385) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 10201735192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505183301) (lf 6510321745)) (node (node (lf 10330428896601853558792) (lf 3178813) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782372) (lf 102266795671606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 4228112411) (lf 3506533) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 128657222615126) (lf 136902151184537) (lf 136902151184537)) (lf 1531274456545771588) (lf 9298240007368016167084))) (node (node (node (lf 630801) (lf 8523620417) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 15704563818) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327662) (lf 123709890977949)) (node (node (lf 83418980732527781374738436) (lf 3293473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772698647) (lf 116560715481146) (lf 31339772698647) (lf 31339772698647)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 16107962464) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232641470487) (lf 132507192090799))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 10920940896786177097736) (lf 12080701492) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 106115691421857) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 1187966) (lf 12819226791) (lf 12819226791)) (lf 57729259987013) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 3342675) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552431766) (lf 125357211287616) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 136355146301546) (lf 68723839311925) (lf 68723839311925)) (lf 136903762043093) (lf 132507057660081)))) (node (node (node (node (lf 1597575) (lf 2072811) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 1187845) (lf 3557072931) (lf 3557072931)) (lf 139100905971885) (lf 12765570287955625000986)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 15436144742) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 123710025162911)) (node (node (lf 118208171532435) (lf 3359031) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 12080185396) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (node (lf 8120705081) (lf 123159530176596) (lf 8120705081) (lf 8120705081)) (lf 6107603027) (lf 132507057873069))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 14228168788) (lf 3154436131) (lf 3154436131)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 84672462880915) (lf 3490073) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 12215001142) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 12986944728738600452128)) (node (node (lf 119307280507029) (lf 3277119) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608667668) (lf 117659958689846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120780440) (lf 14362329174) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1531274456545656852) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 8120967233) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1581121) (lf 139103053766861)) (node (node (lf 117108257235091) (lf 3457315) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 15302008932) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 1013430876934635680)) (node (node (lf 50031738740763) (lf 3457353) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947558) (lf 125356808634426) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 136355080093924)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325083) (lf 126459138850916) (lf 12819325083) (lf 12819325083)) (lf 1540278906820018198) (lf 1080995317913796814))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026571307) (lf 12483354682) (lf 58827026571307) (lf 58827026571307)) (lf 106115557171377) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3309867) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 105563317338136) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 13134568226422340206628)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 136352327729216) (lf 3825655861) (lf 3825655861)) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 8265006124671624773776) (lf 3416479) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919622172) (lf 16913399932) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136903762043033) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286725) (lf 811059) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 1008925627905638552)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 14227767303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305118384) (lf 52232909938719)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 123155503644696) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3424599) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023607) (lf 14630469704) (lf 66524816023607) (lf 66524816023607)) (lf 1712209) (lf 59930565189677))) (node (node (node (lf 1089541) (lf 1794235) (lf 1089541) (lf 1089541)) (node (lf 6778429477) (lf 12080021509) (lf 6778429477) (lf 6778429477)) (lf 1564735) (lf 14832853147)) (node (node (lf 1543675923) (lf 3178773) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 16643981319) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 1008928926708908190)) (node (node (lf 7896026202252887867526) (lf 3522871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638579237) (lf 125356405981236) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3440993) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 136353669906516) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 132507057823949))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 6912663591) (lf 15033171973) (lf 6912663591) (lf 6912663591)) (lf 106115691405495) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3277083) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 589841) (lf 12684992677) (lf 12684992677)) (lf 954875284410613892) (lf 123710025179297)) (node (node (lf 119309428007061) (lf 3457347) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366442524836) (lf 128655075131446) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 7047274569)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 16107913306) (lf 33539064487963) (lf 33539064487963)) (lf 120960776315076) (lf 69826438291535))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 3825524745) (lf 139271) (lf 3825524745) (lf 3825524745)) (lf 35738221944865) (lf 139103322218701)) (node (node (lf 117108525703317) (lf 3260711) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 1966097) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 138550948364346) (lf 105015777091751) (lf 105015777091751)) (lf 7449731147) (lf 61030211084363)) (node (node (lf 106113677910173) (lf 3252619) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026781) (lf 15301853284) (lf 35738222026781) (lf 35738222026781)) (lf 119311441649815) (lf 132507192107217)))) (node (node (node (node (lf 548899) (lf 206716307046456) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3178881) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 1794139)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 14630469639) (lf 102815948431523) (lf 102815948431523)) (lf 869298094524989600) (lf 69825364418591)) (node (node (lf 87421443301523) (lf 3309873) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446912544912) (lf 16107372568) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979607107) (lf 129757943210148)) (node (node (lf 6241624093) (lf 3359067) (lf 6241624093) (lf 6241624093)) (node (lf 4362543157) (lf 15704342600) (lf 4362543157) (lf 4362543157)) (lf 132505178595533) (lf 68726792429613))) (node (node (node (lf 565253) (lf 8389500989) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 53332555817045)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 1032199) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 6510338141)) (node (node (lf 31338296188951) (lf 3473723) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 136351522422836) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 131407143297191)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 123159664394326) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 79174032212100) (lf 8523849793) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617059360931) (lf 15435874309) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 123709890978005)) (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 1026937276964839556) (lf 123709890896033)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 12214845494) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 8121032777)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (lf 990910679573102740) (lf 13503584176538181550126))) (node (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606016802824) (lf 10200743943) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 96716463925156082222497824) (lf 8265136760400524181660)) (node (node (lf 7822122132367603810436) (lf 3457321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 16912449553) (lf 11745452199) (lf 11745452199)) (lf 963883583311200390) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954168998) (lf 117660629778496) (lf 104465954168998) (lf 104465954168998)) (lf 100949364644900102929465414) (lf 59930564976683)) (node (node (lf 123708011454623) (lf 3473785) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (lf 118761685827734) (lf 132507191877809)))) (node (node (node (node (lf 1597573) (lf 16711876792) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 52232909905995)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3473717) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 100067638165556) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 1892455)) (node (node (lf 12684861595) (lf 3539291) (lf 12684861595) (lf 12684861595)) (node (lf 8120639541) (lf 1032264) (lf 8120639541) (lf 8120639541)) (lf 1080978823360118928) (lf 132507057873125))) (node (node (node (lf 1613957) (lf 16980484317) (lf 1613957) (lf 1613957)) (node (lf 1026919682161262724) (lf 589829) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 34638576148511) (lf 51133398294605)) (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 12080021521) (lf 97318390292645) (lf 97318390292645)) (lf 55531042054213) (lf 53332555735073)) (node (node (lf 10330428900450345598984) (lf 3195197) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608782356) (lf 105565330604086) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 6375596059) (lf 3539301) (lf 6375596059) (lf 6375596059)) (node (lf 864792845495992472) (lf 16107880534) (lf 864792845495992472) (lf 864792845495992472)) (lf 1531274456545771540) (lf 8855504637150434525356))) (node (node (node (lf 237573) (lf 8389599329) (lf 237573) (lf 237573)) (node (lf 819750800901554310) (lf 1966085) (lf 819750800901554310) (lf 819750800901554310)) (lf 864796144299327646) (lf 121510733455565)) (node (node (lf 83418980840616371454885892) (lf 3359011) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 1013431976714764448)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 117660227125306) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 136354475212896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 47834326425623) (lf 132507192058063))) (node (node (node (lf 385055) (lf 3326211) (lf 385055) (lf 385055)) (node (lf 10920940896786848202760) (lf 12214255623) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 106115691389105) (lf 1826911)) (node (node (lf 17044108140563) (lf 3195179) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452263) (lf 98966247473176) (lf 16040452263) (lf 16040452263)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465886920854) (lf 126456722931776) (lf 104465886920854) (lf 104465886920854)) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810925) (lf 138554169589866) (lf 68723570810925) (lf 68723570810925)) (lf 119311441764505) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 2072795) (lf 1335443) (lf 1335443)) (node (lf 6778298403) (lf 1089553) (lf 6778298403) (lf 6778298403)) (lf 139100905971869) (lf 12765570287955624935450)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 15704342535) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3408183) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405331) (lf 116560312827956) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 125358553464916) (lf 66524816023577) (lf 66524816023577)) (lf 5704933443) (lf 139104127639781))) (node (node (node (lf 319495) (lf 139104060407996) (lf 319495) (lf 319495)) (node (lf 3691307043) (lf 14362001413) (lf 3691307043) (lf 3691307043)) (lf 69823216672815) (lf 68725718605853)) (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 12482723857) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 123710025212121)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447589) (lf 119858981978166) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 57731273498697)) (node (node (lf 86441664369572614550798358) (lf 3457383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116998273120764056) (lf 123159932829786) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 121510599237829) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 1729451534465105984) (lf 1286289) (lf 1286289)) (node (lf 3825524773) (lf 16912449541) (lf 3825524773) (lf 3825524773)) (lf 35738356260913) (lf 139103053766813)) (node (node (lf 99516339626131) (lf 3522851) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3490121) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947542) (lf 126456320278586) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 136355549880550)) (node (node (lf 53328528777241) (lf 3424627) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755446259734) (lf 1080995317913796782))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 12885426183) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171361) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3457325) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719405) (lf 10201137176) (lf 3288719405) (lf 3288719405)) (lf 99135754491495030974873608) (lf 13134550210374361710628)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813337) (lf 138551351017536) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 1966206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136904298930389) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548869) (lf 679987) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 1117012018962530456)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 14228185172) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305118368) (lf 69825364451407)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 125354526933016) (lf 132503030849709) (lf 132503030849709)) (lf 58829174317131) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3473751) (lf 4093911069) (lf 4093911069)) (node (lf 3825655833) (lf 15033172040) (lf 3825655833) (lf 3825655833)) (lf 53331750412361) (lf 68726792478797))) (node (node (node (lf 73733) (lf 138554170359994) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 14967070923)) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 16644104312) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 1008928926440472734)) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579221) (lf 126455917625396) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 138552693194836) (lf 106115288719513) (lf 106115288719513)) (lf 6107586627) (lf 132507057823917))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 15033475168) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 105180088500219139439820828)) (node (node (lf 46732801122323) (lf 3375389) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 1187912) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 123710025113761)) (node (node (lf 119309428072601) (lf 3490115) (lf 119309428072601) (lf 119309428072601)) (node (lf 103366442524820) (lf 16107618358) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 66527500738633)) (node (node (lf 10671579287) (lf 3441003) (lf 10671579287) (lf 10671579287)) (node (lf 33539064422427) (lf 136354072559706) (lf 33539064422427) (lf 33539064422427)) (lf 120960776315028) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 7046897703) (lf 1187847) (lf 7046897703) (lf 7046897703)) (lf 4362575921) (lf 139103322218653)) (node (node (lf 117110136316053) (lf 3375401) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1966225) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 12483280954) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 123705863954589) (lf 3375481) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 128658296356966) (lf 68723839311931) (lf 68723839311931)) (lf 122609976533143) (lf 132507192107185)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835801273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3211649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021021) (lf 52233044189211)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 14630838362) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 100615582834835) (lf 3375413) (lf 100615582834835) (lf 100615582834835)) (node (lf 1080961229026328720) (lf 136349643374616) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12175256455500821782594) (lf 127558718357668)) (node (node (lf 85837127663781805736280084) (lf 3391835) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953542169) (lf 1966152) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353743) (lf 13429720636300764741676))) (node (node (node (lf 1122437) (lf 8389369917) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 53332555817037)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 1106046) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 6510338129)) (node (node (lf 84626873552489231146975240) (lf 3506491) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (lf 5436448843) (lf 130857454854342)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 125358687682646) (lf 136902151184565) (lf 136902151184565)) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 237585) (lf 8523817057) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 123709890977997)) (node (node (lf 46732801187861) (lf 3244321) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 123709622460577)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 132506789404901)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 126458870415456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1761367) (lf 132507192090855))) (node (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 10920940896786848202788) (lf 10201653272) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 106115691421881) (lf 9298167940976811278492)) (node (node (lf 7822230218758660702340) (lf 3506473) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 16912621692) (lf 12819226795) (lf 12819226795)) (lf 1035941177349128326) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3244369) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168982) (lf 119859653066816) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 61030076801099)) (node (node (lf 106113677893785) (lf 3506553) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 15436071014) (lf 68723570860077) (lf 68723570860077)) (lf 122060220711062) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 136904768684216) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 1089543) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 50033349713947)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 118209782161559) (lf 3506485) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 102266661453876) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 57731273482311)) (node (node (lf 14832345243) (lf 3195229) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 117661971955796) (lf 66524279119897) (lf 66524279119897)) (lf 1080987069898653840) (lf 139104396091627))) (node (node (node (lf 1105927) (lf 16980484285) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049348) (lf 1089608) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705591) (lf 68725718605909)) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12080783412) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 6510321697)) (node (node (lf 10330428900450345582600) (lf 3277117) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363446580124630417428) (lf 12214403126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 130857387475110)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780468) (lf 136353804124246) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1531270608053633044) (lf 9298226494919463764140))) (node (node (node (lf 368645) (lf 8389599297) (lf 368645) (lf 368645)) (node (lf 1035923583015338118) (lf 1966213) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 864796144299262110) (lf 139103053766869)) (node (node (lf 86321931657363) (lf 3391779) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 1013431976714698912)) (node (node (lf 32437539397651) (lf 3408201) (lf 32437539397651) (lf 32437539397651)) (node (lf 30239992635415) (lf 119859250413626) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 1117024664621465828)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834533905444192282) (lf 138553498501216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540282755446358086) (lf 132507192058031))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 10920940896786848186376) (lf 12214919222) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 30238247673875) (lf 3244331) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 100065759117336) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 981886983952629915) (lf 3391829) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 128655746220096) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 7084274890716363292816) (lf 3375485) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810909) (lf 15704506474) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930391) (lf 1085498367919587536)))) (node (node (node (node (lf 1597587) (lf 2072763) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 1187973) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 12765561280206010400794)) (node (node (lf 1450129) (lf 3391763) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 15704580202) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 118209782210711) (lf 3424567) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (node (lf 8120639513) (lf 126458065109076) (lf 8120639513) (lf 8120639513)) (lf 5704933395) (lf 130307900350669))) (node (node (node (lf 581639) (lf 8523735135) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 14362386518) (lf 6912532515) (lf 6912532515)) (lf 69823216672799) (lf 68725987057749)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 123710025212113)) (node (node (lf 119307817394327) (lf 3408193) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 7047274597)) (node (node (lf 10805829787) (lf 3506535) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (lf 121510599237781) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 1729450434685042752) (lf 1417361) (lf 1417361)) (node (lf 2617548809) (lf 16912523388) (lf 2617548809) (lf 2617548809)) (lf 35738356162593) (lf 123709890928845)) (node (node (lf 117108525670547) (lf 3162407) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 15436226662) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3539273) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437233557518980268054) (lf 128655343566906) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 136355549880548)) (node (node (lf 53330676293657) (lf 3473779) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 16107995236) (lf 1548349) (lf 1548349)) (lf 12617996332616565440534) (lf 1080995317913600174))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 12886007872) (lf 58827831894059) (lf 58827831894059)) (lf 106115557105825) (lf 69825498701911)) (node (node (lf 47832447000599) (lf 3506477) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362477615) (lf 116558433779736) (lf 4362477615) (lf 4362477615)) (lf 12101532526851584983048) (lf 13134568224772871192612)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136309) (lf 12885934144) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 1941613)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 138555109113976) (lf 106115557187765) (lf 106115557187765)) (lf 123709622493337) (lf 1085498367650955440))))) (node (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 1117015867454570648)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 14362001415) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305052832) (lf 69825364451359)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 126454038577176) (lf 132504104607919) (lf 132504104607919)) (lf 58829979623499) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3490135) (lf 4093878293) (lf 4093878293)) (node (lf 8120639543) (lf 15301640264) (lf 8120639543) (lf 8120639543)) (lf 53331750395977) (lf 68726792478765))) (node (node (node (lf 172037) (lf 2072701) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 12214255621) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 3277077) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 16912449543) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 1004422578034032798)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 128654940913716) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173263995074) (lf 131407277777063)) (node (node (lf 2214846491) (lf 3342691) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184567) (lf 14228111444) (lf 136902151184567) (lf 136902151184567)) (lf 6107586579) (lf 139104396091597))) (node (node (node (lf 4899151881) (lf 8523849849) (lf 4899151881) (lf 4899151881)) (node (lf 56628540203047) (lf 15301640197) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 105181121531399715726917660)) (node (node (lf 29139004497941) (lf 3522847) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 1026937276495052932) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3342661) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 136351656640566) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 8121032805)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (node (lf 34638576115755) (lf 138553095848026) (lf 34638576115755) (lf 34638576115755)) (lf 118761551593620) (lf 13503516619794991923246))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 3288637449) (lf 1105937) (lf 3288637449) (lf 3288637449)) (lf 4362575905) (lf 139103053717709)) (node (node (lf 117110136348821) (lf 3408169) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 16643981329) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3359055) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 12885491776) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 59930565173323)) (node (node (lf 106113677910169) (lf 3408249) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 16108011622) (lf 33539064504365) (lf 33539064504365)) (lf 122060287959238) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 16712007896) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3309953) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 51133398278219)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15033171975) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 105785658228184424664121374)) (node (node (lf 118207768879251) (lf 3391797) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 129757741613220)) (node (node (lf 10805813403) (lf 3440987) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 16643981384) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353741) (lf 13429788191944845393964))) (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 12885426181) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823350956087) (lf 68725987057755)) (node (node (lf 3422773267) (lf 3277079) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 10200743953) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 6510338081)) (node (node (lf 10330428900450345598996) (lf 3522875) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93089501971846011145191444) (lf 12080627764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 126458199326806) (lf 136901614280857) (lf 136901614280857)) (lf 46734814781461) (lf 9298240007368016167116))) (node (node (node (lf 368657) (lf 8523817025) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 15704342533) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 139103322218715)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 1013431976714764496)) (node (node (lf 7969822190145161576584) (lf 3260743) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930775) (lf 12482838586) (lf 34638441930775) (lf 34638441930775)) (lf 15906480325) (lf 136904835916005)) (node (node (lf 14966841503) (lf 3211631) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 128657893703776) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232641470535) (lf 132507192090831))) (node (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 10920940892388130586632) (lf 12080021511) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 106115691421873) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 1032209) (lf 16040452267) (lf 16040452267)) (lf 1035945575395639430) (lf 1876069)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167352037526) (lf 123158187999296) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 3539321) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 16108044394) (lf 68723570860061) (lf 68723570860061)) (lf 123709622509781) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 12765570287955625001034)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 15435874311) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3522869) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 105565196386356) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (node (lf 4362543129) (lf 119860995244116) (lf 4362543129) (lf 4362543129)) (lf 5839167571) (lf 132507057873101))) (node (node (node (lf 73735) (lf 16980353213) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 10403111059) (lf 3473689) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 12214255633) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 6510223393)) (node (node (lf 101715094462613) (lf 3162431) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464594523139899412) (lf 116560447045686) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 1908841)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (node (lf 1116994424628740248) (lf 138552827412566) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12544200348022960848916) (lf 1957999))) (node (node (node (lf 630789) (lf 8389402689) (lf 630789) (lf 630789)) (node (lf 1035927981531652230) (lf 16643981317) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 860289795624386718) (lf 121510733455517)) (node (node (lf 99516071190675) (lf 3424547) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 1013431976446263456)) (node (node (lf 50031738724379) (lf 3424585) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 131957033582820)) (node (node (lf 53328528793625) (lf 3359091) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325099) (lf 15033417824) (lf 12819325099) (lf 12819325099)) (lf 1540282755446358038) (lf 131407411994799))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 3260715) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 102264782405656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023300) (lf 13134568226422340206660)) (node (node (lf 981886983952621714) (lf 3424597) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558581) (lf 16107700288) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 8264866511433774596240) (lf 3391869) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95507501207548606221221916) (lf 16644964472) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123709622509721) (lf 1085498367919587504)))) (node (node (node (node (lf 1597603) (lf 1925339) (lf 1597603) (lf 1597603)) (node (lf 3557138469) (lf 10200743941) (lf 3557138469) (lf 3557138469)) (lf 9298023808194401632412) (lf 12765570287405265141786)) (node (node (lf 1712273) (lf 3490067) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 1966087) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 1008928926708973774)) (node (node (lf 6715326495144419672198) (lf 3473719) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840787) (lf 119858847760436) (lf 3959840787) (lf 3959840787)) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 128657088397396) (lf 106115288719541) (lf 106115288719541)) (lf 6107619411) (lf 130307900350637))) (node (node (node (lf 1122439) (lf 8523735103) (lf 1122439) (lf 1122439)) (node (lf 3691372583) (lf 14630469637) (lf 3691372583) (lf 3691372583)) (lf 96111964126363120197550110) (lf 68725987057693)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 123710025212065)) (node (node (lf 101715631349909) (lf 3522881) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 125356540198966) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 66527500755017)) (node (node (lf 10805829783) (lf 3539303) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 126458467762266) (lf 34638710399019) (lf 34638710399019)) (lf 119311307415701) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 7046750245) (lf 1032197) (lf 7046750245) (lf 7046750245)) (lf 4362592305) (lf 139103322218709)) (node (node (lf 117110136283283) (lf 3211559) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 15704342545) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3162443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 16107651130) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 1925227)) (node (node (lf 87045020344130017658339344) (lf 3506547) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738222026805) (lf 136354743648356) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881991) (lf 1076488969238724782))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 589831) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 52232909938767)) (node (node (lf 30238650327059) (lf 3522861) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362477613) (lf 117657945423896) (lf 4362477613) (lf 4362477613)) (lf 12101532530700077023240) (lf 13134568226422339960868)) (node (node (lf 4093878299) (lf 3359063) (lf 4093878299) (lf 4093878299)) (node (lf 4362543159) (lf 14227767368) (lf 4362543159) (lf 4362543159)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187757) (lf 16644030584) (lf 106115557187757) (lf 106115557187757)) (lf 136903762026649) (lf 1085497268139327664))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a443688bf112a238c0ae831119a22434440892500ee01e416d83cd07be28bc653c3a7102101de0018a1100ee0f2c1244c89846e327c52b87370256074c50c8a1300ae285c0158029004e0094508835506ae090c11f8a4b1466294c399872f099a13a43db87d514be023465a89ff110224344a984f9194e01e4448886112d216240ee8a2f078b330c408432f84c208dc09581af01e200a40138025065e03f451383c514ae32145118c8904ea239c43b890f06de0e9c5178467067132b66428cd11445328e1888334991308dc5138cc9059e32145118053142e00045088c8900f2224c43288bf02ba0c4464d8cad079a323e4408924991315544a78c891455253e4a78372991315546438a2f08c611746428a23062232b45008cc6990f286450983a706e2112c224808c878b04ac0148025078a32224a7ca191426113c226808c878b0b3c19780fd025606bc50b8a1119460f142348c97059e06bc02a8053142e00044bf8caf02be323c45e43c5859e321a197c261046e04ac0d780f100a600a4012800114220cbc5138109115222ac457886110ca21b445f88e3129e05741e28a57190a288c668890f10ee239c665827499a30c44667c029004e0cd2666c3a71025332e11b8c8514460c4464d8cad1102331c664c42308ba0dc41d38a2e99370be40e98c9a998f0be40e98925079a326e1ee8463145e31ee1d3848a878b00a401283c5048231ec644c275129b326c47543c5805600a40128005000628441248077059e28cc270827509fa23dc476432f84c204ac0d7835506ae090c11f8c89078a295c5198a3b149601540298a1700560094002800114220cbc03c889111262254430886510d2240c45f894d02ba138427e8953110224941e6846306010cbe17c81d30052009c63c895312aa220443b8925121e331c1e6832f1456288c6418a2f07fa0eb42454cc785f2074c014802707ba118c517848b19870eb419a8a2299571d3c40743c5835e04ac11f8243191228cc1e28a171422328a64ec4fd11ef21f44ad43c582563272130c23705aa09846618243078a0f2e3a18a32878b289c0d788f7078a0f2c09580f11955331626d85d50ad21c6a661c261035e0b5447b83c507960f2411b812b01e2014c50b8003000228445258cbb144e092446f88e111c62194434886d117e2254457815f00f2042433f859f19561cdc39787330f6e133452f8cc18baa32fe4228cbd930627a45024cab8052009c012827511ce23ac43b887b121e27ac6554cbb949608dc09581d31432284c02b8a17005600a40138025142203f451d8c890e6e327c52b8a3314a61cbc39987b70faa133452f8cb50fa602344ff8881121a254c19784f91446329c03c889110c225a42c481dd197328bc65bc3ad102132d642286af101e17d45214ca78b06161452185f50d321b5a64fc74b1465322650b802b005200940028a1104ea23b443e895b146631e427e807909c2225463ec9e3129909860d782d511ee0f141e58237025603c402a8053142e000c0008a1104c232240af8c7d144e327c51d859f194e32b4440897f13ae32bc03c889310ca23cc1418cb38dc6201a658ca3309ae13f2657c59f0cfe136c2ea4cad8052009c48689e519570cbc5118c851016295a654c39f1915329e16a8c87800628441248c8711b932962668732993f0b540008a110b9a042464388a898fb014c0d7800105aa32240af82610256285c50880fd048631f452b8c9f194701e46438890994316642da4c9f84c204ac5198c9d98f2256464dc87b193327ac4054c97910232564f2880a9927202c648cc4b121d31f651d8a4b11ee0f141e58055142e28445198c7d00f22244430890319060c0263ec055142e00a4013800318f2255443b890f065e288c63e8c83050623c4647c86112060c0263cc02b004a31e263ec50900a6285c0158025190628bc1d68c7d121221b446781e10b0a19dc28089531102262c35a88130c2e17c4646c599146d322e209848a99130b5445e8c8790c231ea642c3a306dd320e0ee8a4314a632062fa8c7f8ea2203a63ec055142e0c0263dc90300aa285c234830098f313f42ac850091ef015402980030002057414088c313a223da63bc31107d60cc263ac30f06f2090c19a871f18e72434638ca01136931be25986fa98db1b6c37c4c6b8c02204a634c4c10b7e0d242088c67881e01aa632c599100d318e2f885e898c30b341404c5f8e1a1c2c2a787a500d53176386870b0a9e130a62ac57d18a9316e17a87d30119316636e877f0ee5315e50089c098ab0bd40464c538dba1de2628c9b5189f28044724c4d9356312e4fc89e698930d6438e8c47923e31164ea89ba988709141238c17982e0032620c0bb0b6530fe43d89ae987b03f41ad4c3b896616c261cc24306b130ce619897e986f21dc4878332986b21dc4ba85b2986722044b94c318e6e203a32cc65900d530be4f988ca985b224c615c059110f21944434c2990c20314613c85f001930960068c2380b2217c4f88884984300344b489f110bd307e4f28c1d9402246260dcc1b1121257e4af8c1b93e225a260cc4b31709305e03c886313e6224a60ac89300f121e643c89fa9827275c50089e4982304542f54c0f81ca171a606c0e5068d302e1c78b3298130e645994c07980a2ccc1c78b12980b0df41c18b1698072fdc5ee873917cd) (ReplayFast.packedGroup 6 0x4d445888b3110221dc48c897506b220142da8a371a82295c52f8025004e04d4458888112320d6418b8d439456211c6564d418be234f269fc7a900d534f601480251026203c1d6873714460c3c13883591a7730744724d3993da34de4d288b890e321c451d4d339096214452d8a5314861d4432f84ed093a170a698c7b90e45349e4f888bc90e3289c1c08077004e009443881349a3b206c51f48719162220448c88711a3a297c2178359062e349a68eca5b1096297a49bc5f50bd121c652f884f14ae11042fa8851148511a64f988be8883203c159c2430257292c3a88a5280ef06bc078812b00ee0acc07e8469145e289c0e98441148621c4224844314be28ac4268a57126e212452d4cf180520094618cd2f102124de1d38029004e20444688a2306220cd439b8029004a3482468c3a7102228640118413190a0d0c245820f057a0c343a9823090e328bc5138cf11a3a295a38ac75104a911065178a2703a6014c50b80010d52078446488cb11a221844328871112222f449b8995141e05740af859f0882297c340871514ae34c452d8029186234ac63b8a229a6300a4013885b14460c4461883348e2b297c38a884714b51c560e98a5f084600a4013871510b728645098449089602340118413073e122c1a1836f057a083c118830d04aa1e842c6874d18b61fd2220ca2f144e00a4013844114ae0e9c691848514460f7461883388883289c42d8a5b1a62211c5178a270052009422082d11a02288c63b890f10ee239c1354d318b3e34c4517485b8b3e1aa45178a2700ae014c50b8029004e28444138d3514460c446998335121a2454440887d12fe262c4bd8d2d0c92216c34084370c2e17542af807890b7209c42d4d3588260e7c2424d338b3e34c652f86810052009c680871594460c4419a890d121e220443b897f13ae27fc4f385d5100e211440584cd0e2a1edc39b872d149511a60ee8a43056603f45138077025600a40138ccb14ae11a452d8d2b144630c41f88338986300a4012890f122a21dc43e88e712f634b451b85fb186134be39b82709a5b00ac0138d2488d300a401384691a56288c19a83111a4d34ae0158029004e00941d18813102217ec39b8a370b2e16d44ba887711ce09c2694c4c100d5349e40e8a2a9a4b165c2da4469921e21dc4738029004a11a41354d2387460db2690c91304e2347e43d88ea9a33201c4868a0113ad345e25d85c287971eb403542b38796108c0788d171a3228bc1598a271a3b0e9c1b642b3945e108c03b812b03a606bc0a9805500a6285c0148027004a00041a98a5f086a10ec515815d117a218448182b314460cd4487887711ce0c0413542b3875a0ff424083db0686208415982e31a37084414a4d1994be06bc0298001142210ac217815d021222fc4f988aa9a2f01dc0958cff14ad344627385ec9a0b27e44fb4c83908a331c48643cb9476341452b8077025606bc0788053000228441e58a27021222a445588ad10c2219443488c9120622fc44a815d02be01540298a170052009c0128d111496320c51781e114be19e468b8a2306220cd4486890f110221dc4ff88e7108a09ac16983009a2f297c50c8a13142e00a40128a11190a3404128844b011a155427480790bd617c451b8ca112e625d4440887713fe239c42282d304d534460938055142e00a401380250e26297c6888a4303ba19e45178d1514460c4419a890d121e220443b89ff11ce211413587c5060134561d38a130046321468082f104aa006c1078343068e10440758d138be2204a688c029004e00942fa8d0f14460c4419a890f10ee239c618cc3104e1343e1d18812994300ac0138ca09a171a642f44cb98be2203a1e5cd0b14460f2c5258cb906b2200c4028c83145e0eb468787371021343e0158029004e009413888e710ee25d44d585b50df628dc52385f11a1b1d3c40a4cb98052009448c888111ca09c4641873719710f2e1e5802b0052009c012827111ca239c4408877123226d44ba83591006201438f85b5099a28dc2f885ea9a1700a4013830f066a0d64684cc1d1219341e43b89b69a0b01dc0958cfe9a0719cc2f44d01873e0db267fcc9f19f533f63a08cfb8052009467cc94d04e133de34e85ec99eb1edc397491790fe245a679c7a10ffd33c6521884d14bd33be20a806a99db16d4675c87d12f533a643b895509fa13342f54ce78df633962da8ce3935e27544bc4ce1866a337e4bd8cdd934a245266dc95519b327e44ba4cd78df6335661f891299a717d44074ccb909e297a664c7a10e15331e50089fe9987329427e4cb58e36322663889e4990f3134405494f89aa1c6a197c6db0df509864ac89d513d501de11b812b035e03c4130832f0e6e01dc07e8a27193e295c4a78555046e321451181d300a6285c0148027000228446438a2b02ba22fc1b7837310ca0e9c2118893145e297c03c81dd05ba290c64489ff1102243419c83f1195b207452d4c89908a19cc340884b147e294c52d864f0b1a1b52643cc85144632b4188890d110224946538a2f07be32224a7cc851446321c4a78a2f14560f7c6568311121a22044928c8991c20f32471c5fb101d238621183728007285c0018a1100f2092444a89e311c101de197873704c208dc09581af01e2014c50b8001142228ec64f8a571912289c0848c85115622b44578a2310ca)) (q (ReplayFast.packedGroup 6 0x295c51d83fb09f2289c6658a2f072a014c50b8027004a000450888a910ee22cc09a81a9109a0422454c90f19a228ac2218373046e33fa27cc00314ae0e540148027004a0c3c19a890f122a21dc43e88b312aa25ec09a800314ae03e40788ccb14be074c02b8053142e00ac0138847109a296c52181e1119621944ca84f9117e28da27cc02b004a17bc32f85eb0db213e451943fb8006295c1ce800314ae0fec513886d145e03c45118a3b1a02297c0138025108e21344ad8a5b148604d40e9885a821304240f088a913e22322436ca5f0006213c52b43fb94be000c52b8a2301f2332c5178389147601540298a17004e00944ad8135108e21340f088cb119e2194436893312120fec4688c9f19f60d5411f830106ae32ea4adc8b310ee25d4423884d14a6296c521841312b628dc6508d1c92b7286401185ef0cbe171441d80e7195913e6266858309f124961fe834291a3090c67e48bf8b723284323489b933e21a603c887511350f164758c308007000c6a180f1078a03f4513800306ea0e5c5178813024e21a452185fb146e2044438c7371a5a25d443b8955134121a66918a5f0896112450c86a91092296c20988d1068a065c0fb446387d60f3a220c9b51402254a001c025004e03c41e280fd144e001407d8003088228bc1d38d2b1456118c09a886914460e9c6958a2b0622204439b8029004e009419a890d121e220443b892511ce33c411b837104ea108c64d83ce90d30f1407e8a2701e203ec0018441145e0e9c4088737004a00a4642823704e223b443e895b1341118e0148027116622dc43b887b121e23ac6188870888300a4013844103ba290c2fd8a37117e288c696897b10fa245419c83f108c511060138025026a22dc43d88eb1862288c434844108c70f7c64e4003944e000c63c81dd08c6290a674c97d122e0ce2231c1d31a1e288c0158029004e009440787371466118c13a88e711da21dc43e890f12ea256c19c850107e2160c52d86d90c52197c2dc8a3688c71cdc014802708c60ce452989130ea21d4c43d8a4b148e26bc1974003944e000c63ccccd145d000e0128027026a22dc43d895911d600ac014880f0e6e28cc63c84fd04e209d417e84d7000511061f88868878b28ec07883c51a860dd44088397145e049c52987511a2a0e1451343c594760f1422046b791ce0ace01480250e6e0acc13843c58bea290c2f88a371466358c517802b004e00946748d5f0d6e16e44ba897b10ee21f44aa89150a021cdc40883c5074e0eb4513830f144533a60158027004a3582220c029004e33a45178d4d199a288c513830f08820d5c19a890f10ee239c6a84441999a289c2208d3c99d303c451d8d33146e28cc6b18a43101e1cdc6a5802b004a33a44ba4d638056009c01281dd1ac304d4459887712ea16e46afc63d0c56347452d4d3398c617ac2bd8a5f101e284c6994d5d893a13b26adc30f066923be3d1806a91d321fc47748bd93d223a2095cc510e3d01de6728c6e800b01dc0d780f1000a03f4513812b117a295a197c02b00520cba45ec39d117934fe3d187fe917b332c5178027004a04d445988b710ee21ec48788eb18b6288c6688869117a211c52f4c5b873e28645098029004a34041b78449089608dc52f808d04e209ac42687370e820be45218a4b14a6163462d87fc995b1e9c69f4c9d995a28aa095c12b14bd21e664e89bc878721e44bb412b81e201dc00280fd144e0f0c1ba8127072e28bc0958d429ab31b6c38d412b81e232146918d0f089220440958a1300461c4c12a801b041e0d0c1a384130822296c07588490bf6290a6abc4d71aab1b6c38f4d438722288a658cd2d146d2686095802b004a32c21e1ca5f004a009c09a88b710f623ac6188a2310d222cc43b890f0052268451783a71a5628ac1e183349a57110c1b64c318052009464283a3046e30c24d0c84b10a2296c521881d145622fc51183df10d122fe64282371a550d3e6a288e6800b01dc0d780f100a600045088a3b069e0d3408488a9115621844328969117e0574002839d1341328e2be87fc9343009c0128135116622dc43b887b121e25646688a23199628bc52f884d148628645098057142e00ac0128d010892112c04685550d2e16242f684cd09f228ca438cca31445001602981af000228441a7834d021222ac43288bf02ba01dc0788a57000a108c1e08d2314460e44434c029004e009409a83391a8222ca002ca5700a606bc0008a11069e0d3408488ab10ca22fc0af815d115a21a444a8961147601dc015802710e20dd440985f50be2290c51b862b0b3216e44b98975110221dc4c589ff1342297c02b8a17000a284433c86170d72155c03c850f0f822112697c2f1011921c60158027004a04d44598877121e25d46688a231a1e17d42f88a43146e18ac2dc43518d0a1efc422434f947601dc5138871145e0d441a7835706a634bc52b8a5f086a350a697ca2f0052009c0128135116622dc43b887b121e23ac69783c4917b0154029800102ba22f44308d5392620fe26a8c80f005200946974d4d875a204a6a0c9f9121d0d4603b8027004a35041a88355026a22cc45c887710fa243c4f68d511a9a295a6a8c2b3078b00a401383c49a9f1cfc4054d4d993e202a6a5cca1147e352634885e89a8301dc1c28d409a8f25546a2c9f9135535060158027004a) (ReplayFast.packedGroup 6 0xdbc4328237112609cc17e80789847011c3a384fd09fe14d46114de381fa3766212835a9bab088c55a8d9d0b9a21d457486291b8e37446ea8ad49ba3027c04d807f00f61b546e4c81b0d4d36e62d18db89b8f367c5764c23873a088c55a821b0442299450c808f08262b045628047095204d400681d91845050e6ce8223156a25d410b8ac90286371c2598ac482872b8410b89ab04462ad443a8ae91b3a1b744ec8ac90b2e372457685cd028618126e4cac90dba37626dcc31f100d050e0a183a1069236e455c4d9d90ea2ba41118ab5159a37446e485f70756367456a4dc990ea2ba44d58ae10dba378c5648dc915da37663bf8dd89b9326ac1118221043621d45668dd11bc62b245588ae90e8e2ad44ba8ae10dba379419e8ac51b1612cc3be8dc90c5220ea6f2c9ab10ea085c111822104362b346e88de315922ad44ba8de71bca2b526f3cab115d21d1c57086dd0dde027c04e809b00fa01ec5628d8b09661df46e48ae50c521b541a48d810ff6178420984090eb211541dc872706e5379643a8ae9042e088c55a8dd50691378e5668ae90bde37866ed8ad49bbf18a425285c89bbb090c38f4ddb909a2bc26e8c87515d226ac57086dd1ba22bb43bf8ddb0bde214c56a4ddb959237666c58ac49baf166c2ce8c249ba321d45748223156a25d410b8dd10bde2b541a18dd5882636726e8c223156a085c564834308262b046e28dd09ba71b743c084b50ded374604f809b10b22b5456284b30b7216d431485990daa1a445684dc98dba1bdc2dc85b10f02374243ac9ab15c21b7443a8ac50e9237226e8c59b1b81373e3a888109b9b04cc6e5c919140222c26e4c6f71b7b1df46de8ae49b8f165c2da8dc581760d1a6e1c7491589360604f809d1b0135e62048d7890eb21d45624dc194ca286404780bf0192309243acdb3159a1bd41118ab50436270c10b8ae10dba299450c809f013a12cc25884a9159217ec2ff8ad51562011c5728dc106ea20341d183ad0ffa2ae456087b701fa077409988b1110224644bf8dc3100a0c6c3b985d7001a158433a887510e5370e1ad842f15e13706377805f00ba36f43da8835068536fe4248af09b7b027c04e807f00fa1ffc6ddc7fb0ea21f7a6dcc409157a36de18b88069b6b01f403d8409082611526d9c5f1158a12cc5644db190362b426d7c09f013a1df43ff4dad8bb213cc0984dab93e6218a616cc2d00f136a607e85d890eb143443a89649b4f03f41ae4da5861e0d6a6d1c7790eea14cc2864da1818e0cca692c0cb1a49367e4238af08403299450c808f06b20d7c100831b01f2305a6cec8591581366e1c7831107be0cc26ccc7fb15c9365e44280589b2b0dd44054d93844631ba6c8c6731089363e2cb8d8d819616ca6c5c7451b1312cc37b4d8799ca1bda613c861184d361621183dd090d360e26b85d49afb35f44f64d818efa1ffc5724d7f8e6e02746bc4d7d99d616ca6bdc0cb066535e667f8ae49aef12cc6bac6f71ae7338c2d84d7184f609fc30c861702ae056c2858507184935be66a86f88993127c2a084c89adb083c1b383469ad71b6c36e8be90f9a2fc26b4c335066e0dd41ee848a9a7f163c69f4cef882e33ba6b3c54b0a8e1c226b2c7d5049a1cba6b1c1f10cca1b4a50bc4e9142d35860b286269abf15342614d5189ce352c39685ed0faa1f4c08e808c9a97007c273872d0e661f541294d43979617d45d64d3d970a17d45c04d338a9a132268ec7d50ff9345604d809f159a2b542fa86d699ff017402f809f0f6a1ffa67ecb930e922f8a64fcc9f17b933ee39b8031006628d43a4870d149133c61c88cd1808e04d265dcbb90be22e9a658c30f1695327e3a48b8c993b1cf43a48b889937206c5ff86791789196e0df81cb090d196632d86588c2720c44fa88811382275c3b98613100d31e6209834498b717cc2f54c4b9896202a628c6970d9d30c607285fd029530be4ea8958942f1f4c3964a118efa1c224d0c2370e692656527877f148d260e66c89e692b721f44f64939875e204a438c3af1021015652b887100a921e643c871a926722044ff884490e3000c50f88d110e224261ba881290e317fc2fc8a3710e228ea468c37510210f162fc881480ab015452b42b3910226d438f40558006287c1e28a2311a228ec15988111026015448442b38052009c1d48a27061e0cd4487891510ee21f4473897b0566203c484c5ff196123460018a1f0bf2204c0018a1f0bf20f145118029004e0ea4513830f066a243c43b88e70566203a45fca01135122a64f4898290db314413846b79866175227cca0112fd0f1627c8003143e0ebc0788811102617fc51b8d2d12ea25e443b887b0d6e0f14513405592f221ec4d7805489f328ec0018a1f087f0ebc084c5f91025015e63889a880ab294c002c7370ea21d4c02a8a4a8007000c52b839d000901561978a4680a701e421f889713a224e2002c10901fa289c0018a5701f60014078886d14be28bc02a8053142e00a40138025109a211c5218a5b09f2288c02b8a371a5a25d44bd887710fa22cc48a8135067233440f083f91196216e4f9893280af296c02b8053142e009c01285ab1036207451f8a2b0b3e1a04668890d121e220443b898b1166186409a864903c230bc4ca44f9804e0094680885b03a604d445b887b11d6316a1fdc4d70e35042652f80f10006))) (q (q (ReplayFast.packedGroup 6 0x26bc440887b12fe275c4ff8979100e16c4314835315c936062eb884501e203f42118d8086a7027c04e809b0ffa1b543db8673108a175c211835301e236066918ab890c32b8436e8143127e2bc433e8ae51b021be44d7887b122626a444089ff013e027404d87fd0f6e2114211885110222b041ba8861075a121c4028ab51aff0f74198493f82862b8436e8af115ca24fc56286f900ae224a661c5970b61304e27c890c93572b143a48ac50a4a167c5688ae102861b74572893f0df226a444089b51036330a292cae102861494564874915ca17ec56a814315c21b744308af1127e1be44d48881136a224c408493f813e027403f807d0efa36ec6c0486182862b8436e809f013a20346c087fd0df21edc4d4888112fe275c4ff8af10cfa201c42285d710a20d4c5608715874e2ae2292c6dd10c1097e0a18ae10dba02ec12f8ab10a4a2b2438a85f9159a2b14430c597096616d44bc887b135e1bf449f8c6e8e2b2b840a1825f1562149456480bb0dba2ba46d98ad50bee2b3456285970e8a12cc03b45258bfe17f46f08ae884bf02ec0a18ae10dba1bbc38a88610a4a26ac574825f18262b526bcc5970b65330e02f805d0dde1ed457086dd013e027467f87fb0ea21edc1fd8adc98272bb404e809b10ae2b04572848b101a33fa4d5caed0dde2b8436e809d013621546bf8ac10df2122c4d58375189527064f3880a921f313437c48eb900e304c40548938e6e1d444498adc8a4b023c04e809f143229945708143017621845788ae50dba1c544758ad510362b4433c890f103a2af46618ac90b7e20ec03f805f0a4a36bc4d4888112fe27044eb89ff1af22b342f88db39bb62ba26bccae115e229a450e859f0baa201c6db84cd06222ae42518ab501be00846d987e11b6a2b743dc8d790ee936d612787349b67027c04e807f00fa1ff43ef8db1849e1cca6d7cae102861b746e186f89af30f1c4224cc38dba166431585b312e625e4440887b131627044d78d710df21dd439b87b70ff9243e02f805b121d23ae6d8809f013601fc03d860b11d616f42f7893d8d4e1b52475c0bb04be2ba4564859911d62b1212fc5f504be2b32487c5bd0cd5218638a877d15c21dfc5768ae5024e027c04e807f00fa017c02d8a1d1b021fec41d87df103616f43a887250cd603ac30286bb016617b238acae10e2a2ba449e877f15da243c2098860921f24f438a8ae907ba02ec0a18ab5072a0ce4487887713ce202c49fcae50e6e36ba49ec71515d20f7405d814315c21b7449e8ab5072a0ce4489887b135e1be43a28ac4927b2b8436e87470df226ac43b89e71b8e104c560839b101523ae6c584b319c91c5605d814315c21b7438a8acd0bea17c46d98ad5159236f437e89af10f625e42da85b90b3218f4568881b15d91c566de871490ff21fc49f471582862b8436e87150e6e1be44d48881136a2b144758d9d15b923ae39b84d70e361ee45784715958a050c57086dd0e921be44d7887b12261c54408489389ae218e3dc871a8e2b0f7405d8375067a0ce455a42679b7e2b5212fc5fb158a2b242cb84b319ca1bf20a1cae1042e050c43b88b3127a218c57488eb1582097c1118ab504ce0d0c2048aed10962bc21e1c3c31061099e36e821704462ad4560805d00b62af466180bb1af22b341338ab10bfe04e45648ac50b2e12cc2da89731102275c6db8ab906860db46da841e84cf2b0466180bb1af22b3410b807d14d2016c50e8127072e224c07880fd06862ae41ee8c8506da108c408826703ba2b542fd80eb15ca006c38a4267872e04d4133846a9af317d42fc8ad5158a2ac40ee8047072e04d2661c217068d097e4758ac110c62ba40a1887712aa246c1ba880d04462ad41d183af15722ac46bc8abd084a0c5c1ad835901fa08dc12f825d04862b3456e8db319862b126bcc86315d2050c43b8223156a0ebc55883a3157220341ba88b3042e375456680fd112602ec1a486ef013a35e26eac14310ee218c57488eb1582088c55a83af156220341ba88b3042e1bbc04e85f515aa2b140ee8047026a02ec5728349081233fa475c86315d223ac1d68223156923ae4318ae91022218c5748223156a1bbc04e809b00be017424584130f6a23ac6cec75115c923ae04f809d00fe01f457288b98fbe1fea442c3a30685218e0a1887713ce218c430c861158121f626b871e90c7218c6e34875884610d42438403157921963dc871c90c7027404d82230e8e2ad4209880b06ea122a42fc39f0915050e57086dd135627dc1118ab510ea2ba43a3814310c6217c1ee833d10ca2b042098aed0efe1bdc6ef883090cb21d45748861909e2bc242fc14304462ad410b885f156203941a4485f84462ad410b834910ea2ba46ce874710c60dd440589ed10fa22e44f5887b12b2088c55a821b044226ac57086dd14ca286404780bb11d603f407b8ab9073e2b04432813503b22b14611800d10be218444280590f0236e625886f6984712a426784fc981b168461348eb86ea224e0988865808e2b12431c223156a085c1a181431b3a21d457489f713b22b841ee8dd510c62bb43bf883090c71d1c10b8223156a17346068ab1073a202c4f6887d117227ac43d895911d6086c36e8a651432023c03d8a69082610245608abd1b722b1402383470176037c09a8131024206a407e8ab91846133c269800d10c6) (ReplayFast.packedGroup 6 0x248e43a881f124524fe4f48976924736744078d15127e248c67f8ae4935b27a44d64cff90222bb468a8875013a18a467f8af11b7e2b54325860115922ac45628de906ea212c4208ac1074e0eb455c8e2b156937a62cb8e2d156a212c1d68ac09b7f2124576493f8e9e24fc56c4d1590ea206c68a48b593d222d268acde915d204ac5768dbf1a29382636d873d1c11255e4f489569bd32bc44918de89c0b1b8c3dc88389247206c43a48939282248a43ac12b013e026c02d805f112621d436b866a9beb135c6f0c5d50e36325e6228984936b1c6c64b89b490eb21d45748df50cbe378245cc09f013a1edc3dc87fb0f2a2b8243acdf5112620644198ae5013e027403e807f18fe22e238ac09d0136108c43a8715091121d604e809b10e937d6449812b013e026c02d805f0dae19b24acc9eb008e27544ac84fc9b671d3c3974d8198962b9266ec9830b61312e3d0809f013a27fe3a987fe92ff13342f3489395a204ac02d805f0c52224c354897f159a34542f785f715d22b243378ac5156216641cd89ff15b23604625497b92f633741994d99894a16c26c0c09f013a01f403f881910661f743ef874d0ffd312e04f809d106636624ffc745096616c44ddcc4b12e925fe4498ad10c52167c4dd8ae90bf618045648ab1158a36cc56c84b30b6225cc500897f13fe2bc43408c3315ba14946fa8ae48a4b1edc6c08ab5019638142924df781fa0e046d7842f1bcf37bc1ad4db393762ba402f805b112617ec3378ac50c022ac45648ad10b3e18a457886811c5a2ad46458ac11b662ae407e83811b5e10bc4c389a512420d6c18b8df69b672ac431483a31022379c41b8db29c5b032c6bc8de712e625d450089f912fe27fc4598daf0baa2ae426684d715ba20441d3872d15821edc67884611089322e04e809b075a322a715c0fd01960c3c6bc835b1c5330744b949bb95a226ec3408af09c071b7437c435786ae1c8244ac89500f137ce26b85d89377224c568859f15e226ec4238ae515da197c5648629158a37cc4f389e513f228044ba897f0b62175425284b309ae2b6456e87a119531d3438449bb95e2027404d83751bd2213c560848b08260e4c55a439b87360e241ca8ac1157232a455a489395a2016c02f866b0cda2b5404f809d1bc22ba42f88ac5159a167c33a8ae511261d4441987fe91272bc404f809d15ba135c2ea8985130e27544d289bb141238a470187fb0ea61e5456c8ae10db6224a714caf1013e027404d807d00fe1edc3ef88450f2a214421187ff158220342444e278b3e19d46d74e218f6e1fea70cc84d15d1385648e835a9233325c48c4deb8b3e36ba627c77d0e1508064038271189e275a095cdeb04022bc470c8aed1c422ae4424884710962b545748ae5158217ec40787511a9a204c39b875315ba2b1455a837507622b6412186db04462ac470a80470bd609c4266812a9bbb1b6c6ee4e2581ca0542710caf11c322bb4710884715d1388610085f11c42204a711c443157938865788e1915da0e9c4258ac09c3f23a413a4e1d8136026408a8e1b8752053a70cc20100fe01ec32a865f0d45385e371871a9c2b01ec534805f143a047c00e80b3098a171a709c30f0661383605d8e0c9c23037c1a44e0f822a316a706c4a50b8d382e1118c6c917f22fc48c420180be016c10086210cd5382611186fa9c07027c04e87fc9beb027c04e87510ff9377e2f08372935f1df437b48818b6231c44b9487b81960cd241cc2430e3908065788deb159219cc31486bb0d222b442cc883915d2204c4078df515ba080455a8ddf15ba2b6436d873704462b142598c6f135226bc440887b13ae25e440385b7061e032c55c83a9156138061878d078486201c38e8d0713b12476502887793d22472100c3751a1e24e46a68ab915622b041008ddf15b10806121842f0e6e166436d8ac50966011c2d8897312ea280443b8919131626d447386170e3a1c7c13885630f8a13441004dfb940a26e64f489b89beb36744074df184460cc466a8c6e99e7282467585b090732bc46f5869115a22b242cc86bb1be219cc04f809d1bea2ad44278ac110722ae41878dfb13ca22044eb88071c022b747048ae10dba2b647018cf315c9382640c8df09c0f1e545724e058f9a2b92701c74d15c93806371881915c137fe21a88449bf72b246f88af11bd61a4456885991bea2ad433986bb109e2b0441c8ab906fa37ce04f809d10161cdc57287ff0f421d1c56c48398c52027c04e809b1be637ec55880cb1afa16cc39b8973110227fc57287ff0ffa20e43db84871bfb108c4224dfb813602646fcc115074a053a6bec0cb1afa202a6f9c09b01320dd41ca8df29bef207455e4df595e237c441b881d1bea213c5604df5813a026c03e807b1952115c2434df3956204540a74ca9813a026c6544df19bd6017c02d86710d2219ba6f7c987134a24826f6c98113f2276249fc737127d30ce2cb84d70966175461985b09bd701fc03d86210d4d37a64238aec9bcf165c3a78ac515ba135c35bc6b71af1379611183389bbf1d4c5724ddb873a36f26eac4f913c936f63a5880a9b771e845724db38176032c1a28ab49b5f03f42eb495b930e256c4054c1392e603f44d5c88112fe175a430cc1306650d4e49f89ab02862b8436e8af110c22b5430085fb15622b1456480cb0b2e12cc6378ab51352)) (q (ReplayFast.packedGroup 6 0x28d44ce498d944a26424c5ca211319261e526898a92e329244c34967945a25c24b0ca4112cd251650e89609277286c4a2403f805a00fa01aca1500690236011893a809700b40254049812200dc02440198032023200bc0170119005600a808c80432a8401049e1951200824efca850041277653e802093b729d401049d7955200824eaca91004127465528020934f2ab401049a5953a00824ceca81004126465388020931b29b4010498b953200824c3ca95004125c653c802092cf2a34010496194d200824a2ca670041020e0418020810302040104045808a0082021c043004100fe01f8020806b00d4010493b94260082042c08500410106020802080b324ec02c400d9276003203cc99d00f121be4ce886e91172744445487393a221ca435c9d110d5219e4f18866915b278c45648a593c622924a1c9f312c123ce4f988f291e327c447848dd93e2237246cc9e911b1227e4f4889e928327e472748a193f22282058c9f9016124be4fc898c924f27e449348d79402235a2b5ca010ad522665008898920328044c542b192820ac244ec941113906ee4a081ba912f250444b48ff928224ba45dc9411175234e4d288d2911f269444748fd934a264247dc9a5130d126e4ea849a85c3275417048c593aa2312106c9d50419201e4f0880691b7277c40348d993b6201a46bc9d7100d23564ee88068ddb269c37645a992e216a22b5c9670ad5126e4a1849a91a7251424d42e192020b82158c8ff0561231e47e82b0918b23ec158420d91b20832450c8d50419227e46b820c913b236c106489991a608320ddc8c703750636462818c816322740584897914202c2447c89f016101e644c80789117225c03c4059911e0162444c88900b121ce4458058801b21cc006486f90de0032435c86b0019219e433800c8a4b165c2924eb18dba3192634c03318d137c63a48df09c671b6c7194d778e7635da6a8c0191aa1352e00c8d4a988700ec6214d7d872a35f2698c6e31a613abe1d28e569c171cf470541078072041a180c0950601077e04981de83c3024c0f040d1804e0342069c02701a5041601c8104849300ec12444dd807a1372270c03d09c1137e01e84de897300ac25c44b7805612da024c0250091162604b8588819f009c0674ead875a2492729c09f1ca538762fc8e1c9abb01146ae4d5f8066357a699c0331a6513ae02284ea89df011427744ed808a13b2263c033098d012e01f804a8b2b027c2ca4591813e16422c9c09f0b2503a601780e881db00bc07640eb805e03aa077c02f01dd0c3604e830c8617027418541f5813607d2630c29d18c107de04d81f698ab011462a411f8082047a090c0410241048e020812284af010c12b42538086094a092c0410249130e01984c2846b00c411a41f9813607e212cc04304b109560218254898b00cc26244cb8066132a118c031046108ce0188232845f00c41174e6f813639ba71ac5411c693aae72a8bc8899300cc2644cb38daa1b3c0f9860493b327e44ec8cb29d531a5c36b4ea783e2122a752c57f0ae21ff2751c7f70ae61ffa750c37b18793a7e4248b989d3b127439949c793aa271a652c237194924464f48910938727e44e14e9b831e121274cc59f17293a5e2c786d49d2b1e5c3cc806a9d2713a42c04891912201e2477c4d711dd385e26b8e169d230b7c16e83589d1f031c1fa83329d1b0624199488d80b226744464e8b8d023a262cf85d49d0f200437b462f8c5e2e5a742c7f70a961ff2741c30f01fa0dec1ae8def0bb53a060f884869cff1b6c5cd4dab9b560032443c059110e241273ec2d1059e0d6273dc3dd1cf302ec1994e778e5e2e7273ac7b7099a1cb2739c0fd15f939c612286e70e39306e60d80789cdf06f40c781f691df23bc38d4e6d8a3e128a735c59f172d23be40085d88f631e9447747af8f5e01a43d8494993e22522734c317086a0f3a733c24f06e5399603380650f65114e0e581cf18c51146229808708a1398e1ed882105de0a52730c6690cce01aa72fc6630cca01aa72ec06700d2107272dc1cf08a939661a38343033a03aa72bc44b02220db272ac82316c9317662e80330e19394e2a585909aef1b6c6bb4e5186fe0c5c21283589aeb16646ba4e4f93b2201a726c2431c971b8c6244879808e21e266dc5b119b613f2724cd4709f9391e1218c4b0e3534be0218d2e9c8b00bc01985c69877166461d4e43844639062598dc09c7f1d4c3884e3d86220c3c5984e3b8be21712632c4b318ca1bdc61f89dc9c73088c71b8e0a9bdb1b6c36e8be49b6f36dc6f68dae869f0d3c138489193e2224271bccd5066138d624f85229c671c6c02b86f69c63201c6f685d49c5f00bc01985c89c5b13346ce4e2b80f2041444b89d1115d37a618883309b8316c467186fa9b3b03c42ec4d15992e1752104c20915c9312e62383589247336c2d8420990ea082432a8ac918962b6468a864f15aa248c56e862915e219f46198ac4841321d457682090c96099a4fbc9fb106108265768d15124604ac04f809b00b6017c3148ac90ce21b5c3008ab1158a0824572497587ba20c2104cadd0b2e135c6ce8ad9013e02743a987ff0ffa1df43c987b715c21b8c10489f9136e1d0c38d420992ea27dc4e189d90b6216cc4188775100e12bc2538209054237026cec4b30e7616c467fc97513f225544bbc04709f9) (q (ReplayFast.packedGroup 6 0x8f438e504b893e1504262504990362c7a823c6290b89411681884f6a087206c5e450418b3216c281fc6e910cd40f62679034a07702ec2e4503985a209ca7fdc20b1ff540de1c88d7aa06b16842ea50339aba171a818c4f912a540be3c58d96a05b165c2ea4e1b822a17e470d502b872236847908c2aa0531e4c3844e0f899a383a664c74d199140963189024a04f2fc436e8bdea04b055c30c502384a21cd2810c0f10261092e125836aa03f064405a80e89e93011c27f8f490a01407659d8f03177d3a3618883e91d19406e40d8aa6a033086419a4da186220fa46d05017887210dc60a50158b0a134c27f50138f16278a77ec3171df9404607885e8956b2ad400a8019002e2632317c63d0c5d298e287896500b2298c00645638ac6126460b500f835e02ac0af500d903e2fd2805c6db0e7a1bea322c64510e6265a804c5ff1025401e00b89a6a00b011c5bf50038146168c2eb50018f162e6c5d08fff8ea6329a7fec7b917d13fee3b482829ff3009c012800302613fde53d8a831dba29aa7fac11502993fce2e28ba29fe3245469b81309fdf37a47908fed843230927f5c5a30156175a7f4c4bf0b853f9e40f8bf09fcb350473c85c49fc7349c6cb4fe1819a0cda7efc59d018a16ca7eecc4511a93f6e36d8df09fb3159c2ea4fd78f161e246124fd590362cb27e9c6dd164d3f4606481349f9f12cc27e4fcd8db631ba7e5c6e10dbe36aa7e4c67d1f053f1e5e68fc58f722f3a7e1c59b0b3a36aa359c9151a6e33ac4898c2f187e032c02384b31f4e33c435985009f8316d4252870c9f7f3bd42738c5c9f7b084c1494d0381e2340a7ddc4c30e1d3ee62cb8bb89f6f2df42128b4a9f6b25ec6bc4fb391ae26a437c4fb18bf23b8a7d7c24f09d23df27d6c4b30b693eae048809504e93ea61d284829f4f12cc3a485b1100231ba7d2c2d305ba09b27d1c495128112ae2cd84ab0b6122b61ad8e91115a041a7d0c5b11f3f12943874e1d95722ac470e8acc9f3b2ec47aa8b089f3712cc37f4f998ea629527cbc75114a93e5636e8bb09f270ec41d38af49f2312cc2dc4f8f947a3d545104f8d8f422a7a7c5caf90bf23b9a7c4ca490f4229527c3c75310213e162cd86e911b13e0e2cb85d69f030c441f480cd06653dfe0e184869efb006400a80429ef7011c1394f798eea14cc3bc4f298e1a1c241078f289eef1e4c7b84f758f262fe27b9c0470a013dc63a6870a9edf207c5f94eef8dba1f047774f6d84461bfa7b5c0fd161d3da67018b9e9ecf18cc7634f658f9a1cb27b1c3931e430c447904f61866a16be40085af0df53d7e10c821f1bad3d7666a83349eb71db430b4ce1819633846c64f598b3616746134f578ea62f0a7aac5f91d9d3d4e3a48c6e9ea31d4c5d0414b822a052a7a7c0f118c53d362d388668f1f1e3c02c89cc9e9720645ed4f49891e1382450c27f11413d1e56d8a9718593d160fb84869e87088c79f4f418e962e1a79fcd451a821bec70683349e7b02ec2e34f3b8be63ce608a85e89e6f1ba479ac5a512813cce120823d182d3cc62c187fa9e5f17cc2e14f2d83a6121a795c70d0e123ca6162822e9e4f359c2c84f25874a3c8e08a836c9e430f9c10f83309e3f19e45e84f1d8b4e16940ac8c169e372bd41d88b329e332d9c1d38b349e2f0f7441d4f159252263c6b883cc9e27160c27b4f1190d622ba787c2531e1b007c1078c5c9e17032c31585b29e13135c5c64f078ea62fe2782c75317f53c0e21a8c389e030ec440b4eff8ea62eca77ec43506b53bee2be84ea9df320645c54ef790322fba77ac74f0e593bce3a9870a9de315bc2c84eef8df230543c08c2a9ddb10e421b8c2c9dd71b744a04ee9859e24141804ee790260e9c1d48af8918b08841f082ff04f62312772c5ff1dc70ea44094ee181e20db276fc15b18493b762ff8ece9db71d445fc4ed990322fd276bcbcb175a19d45de4ad195a2006400a801712c13b5625c800d128d3b4e44983589da30c444a04ecf8762204a766c1a9015605ec0ae48c58f062312765c3a9102122b6456889492a320645e744df807a157c26f800d12a13b263a88bc29d8f12d42d84ec590ce258a761c93f131d3b062cf85d69d7f0e641c98b169d7b0e1c1c98b1293e30f7c4f84ebb9d763af45dd868117553af633c867d17513aee5eb8bb90cea2f2264dcc9b17a53ae618b83589d6f039c20883449d6b03f42ed4eb3870e0e7457a4e4f96861dfc59f4e39873a011c13a4ddd838607da556c7b100d613043874aa985de0bcc10a4aa5849a1cd2550c57b0aee128a54ec045008217aa432c6e310c92a66215843516652a465488a9597ea1dfc5f14a9197ea2a145f1425f84be2b62546cded15131dfc37b4a858dba1bda540cbef0efe2f7253ecbe317da37745a546a1806200bc1a3469f8d42022434f4a79839a048253acdef06b9012e04c804a94e30e5c1bf8af494db2cfc5098b1294d32c0407e8b3a94cf171c0cf85c294bb046c1b64a0180362802520c06702e1287602280430e69174e2e9835c93d308444f44a13844631da500c0df13f30d1c1a282c3046127ce26285c293e30c441c58223066127a615b822e93c7088463649e18e7a38e2010ca550041277e51e89e093bb28e44ef49db946227724ebca2913b5275652e89d693a329144ea49a794b227424d2ca61134d267652889a49323) (ReplayFast.packedGroup 6 0x275452889dd0ac6291432f8e2e9dd71a0449088fb1b5d2946530800f0022004c4ea89a7071245744c68435062e00c40658a5106b244f48bc8a490f423dc4121898694a3004c008800f123633646a0833307ba21345228a5522aa206c41d896110321e842cc8a511dd629228bcc223066a458e6a08f8993ce31263a3880a8ac7213453041e7801e004400990f913aa28b45308a2922ba26346248a4522f2079c1bd916313be158c4ee8a4d8be239122b1c37b0cf210d418b8a1b142a008c31585991b1a33844b98cc7183a240446b884506b6185c1018e9101f203d42b141e794c228a40078011002643e44ea8c49148a45e433c8063006228847c783b103ce17fc51a8a390c5620447c48a4d1f7629228bcc00f0022004c87c9177a23a27527c4c67d149a3e228b1ca2d086a0c5c33e911e83cf00bc016800f07623d540a8814d03ce0492624c011001e004c8ae898d145a10d418b9163189245dc88e4c498022003c009881914a2203c39b8f97130e1ee43718c48a2ef28b421a83170026004400785f50c0228f44c58681223d435e1d890d6a2db12cc87f51578026004400789dd0bf641c287cca2d145245b487c8a2522ea455c52c5175908e298287cca610026004400790f922e7211c4d350f9a2c60fac5308435062e004c008800f22e617d42fd8601147a28e44c580fd019643e28b9c0130022003c0109163062e203c1f58033005e004c008800f224a45c62e389dca1af00bc01690d6a2df180486b516d94c245ae4248a44a2d30d1c2368348a2cf1244286516591260d726f3c0fd1bce36ba8b1c37d06f629648b08a20a2bf16648af5161876231aa8afc0cb21cd455e017803122ad45662fe8e449893090c8ac8c48a2bb00bc018915b88260d228acc37506f21a845125157875a0d1a8aac0130022003c314864f12c2454e2cc85b2a2a314d429b8cc2a29f16646be514d885e0d628a5c74722951bc666c89410de216c28a5c3930446452636e9147990e1be28a2c5f51a99450e39691418e661f54129513f8db6090c75c891b123e351468f8c2f188a1bdc13985010e3a1df417c85831c4144f60098011001e008289dc6df0dc2309a359c2230d660cd289cc4b318de0cd440090869c13004c008800f0ea238244c3513792f616e271bce371ed93fd6017802d1fe9427e84f8130a26b135c02387370196165c489890d122a30bc27c8ceb1a6e13fc6c185b319e244ce2c186730c52074c36a4ff19fe20cd2898c80f004244963a99125149144be2fd8e44a25b236c47d8da890c3165c06588611b5d44ae3ca8020949b004c008800f18662932894cf891f75449e38f80fb1e65293652687510041337e66f85b0a24b004c008800f0ea2261c7ed8a34a24712d42568c24a2431b8c6f0511f8026004400780fd06b6248447d8daf0b3e447640d8960a23717bc2e24e03844a380a88cc79f0f3a01aa88bc2430dca0d740808866a22b0ebc889c0e50689444603380650f69443e2ec910d992e1c7a885c4d70e86011c38f9109888213fa22ec24301fa135c3a180471b5226144c48d1f1176224c139813308ba0d7a883c4d909b6305a882c419083601aa881c35b2203224c4034f0b8b323c2a87fc597019643f64bd85b4a1f726dc38e50f986b643de61b891aa1eb0b541028280a1e726b448886f921e3200c19841c3838607d2877d07f0ded43b656a8017002a2742875c6e106262502874c3a306d5439e1f5863521cb0ccc66f85b2a1c70eac49250e1838a047a16dc35b05b60d7286fc5a1099e176286ec0bd062a0cca694c5c50b8e06846944c679d6e319a86dc7030e0a154a86cc0170032010286bc1f302a143560ce8420a1a7130c38850d18f9a1cba628c58d18a1433e40f8e350c4d43362f5857b1ab9432e2fd8ccca1930cd4863ccd5201543163f686d8a187129465450c1898232a285fc0970122140456150bd8cbe198c3278875147233bc5b44f698efa1e547b4503b894a40ea85dc681175942e62c786d8a16f07cc1d28150a16b127426150b38612121a858c5990c3142be05980e8a15b1e8441d50ab86121fea854cbb720de2c3a853c65f0c962f1a852cc910665428e0ff829f050501560658130804b009c0128055199e3fc450f50a18266427e45d8988829707cc0a5509d9202185a84dc15b02ae03420a5c3a5029542662da909799d6236a84ac1f30da5424e1c68d7aa12338ec2e3865d211f12742624fad8c96171244dc59701963eb2346c89b0d1942361ee8de8a1171b746f850898da61b642b88592a0af26e44549056a10f337c2da508591960782841c5fb1025420634c86971ef941fe61f88d4a0fb00dc01d8a9320f7088c1385079819633c21e5c7ab079541de7d5822315ad41d640c881b178141ce09888cb03520782835c4af09ed04ae095906aa0e300bc0198a390cbe172a095c09b013e04ac36c506f83e617dc6fc506d8b320c44062815b111d41ae04d809f0dad41a632f85c4910700f401c85d88093220c024506784ea09c41678300a0cb193c34886d2a0c701644b750618c3e185c0ad81570c66309282fc5830db13f8618883e91fc141762cf905b90362f0a4cdc88b182a266c3468599185612bc31985b0a0b30e4c1c58b78a0af135c82ac71b10021752829c75110290b4e16982dd04e5414618f83cea09f090c75c504d8dce))))) (q (q (q (ReplayFast.packedGroup 6 0xcd419c8803100a0c4437c82af14a14666009800f002200b4031916b13b641bc4c585f5074e451440b898d072246ca8b5c0130022003c8cc8063006229240098011001e47444c58a61109e29642fa91571a1e28d4409880f131a12cc1ba80cb1c12088c8b551d180c600bc01680130022003c08a85f7029a0ea48b889a6a2d726cc48b916aa39f25ac8e6c0471ee6289427e51cb838a04828e4c7e30da9471e3a484b319ca44e28e2c4d72387167c33a85d4a38303c41b941bb82b210a40dd51bf85fe088413651bd8e7a135c2598976a377279c6a28c6ea357011c8d551b9862227828b5d16b067146de1fa80c7067146d61728488a35f167c8d7406180c60184008800f02420da404381bf04aa12243a8830ca353018c007836b06de45de22581209feb29140188a490022003c00986a1131a12cc7fa91a9136233ac2d8862b0c7a45da8d4c031149212cc0098011001e46a28d9c0311492004400780130d42263451a80631fae262c8658a390966032c8d989b1136633ac48b85b5100a088c19a51b38026003c00886a1131a018c8658a390062292425991a8a273088c89c880318dd3fd60188a490e92004400780130d42263440285970d66277c7fa8a20a36312a436f86faa35f1a042eb51ad8b1a1fd28d5c4d109f946a67048020a34f03c4211836ca34b17fc7224ff580c617e47fa51a38dba31ba8d0c63d1985467e2cb8940a2eb165c2ec4f998196456251ec3a5022a34aa019c1150bee3522018c0130022003c7cc89a7006245d44ea4031806600c451e8a54a33b0bc412a519b85e609528c8c063005e00c41d18346a31b0e940f98480a23f09541b9511d83d61b4287cc0cb131533ee10381fd066128f63d0870e80c7003c008801300c646444d34a2d9bde1762514c31b0b3a2502512c5590b11079e2538c2480c7004c007801100c628940178031068e0ebc4c58349231a079c5188a2914c210bc8cd89d5081228b418b8cfb147a447488f4cfb83ce28c467d85f521f1466e0f3884b1461462e07e8f82a267011c48d891f124233646178d3711f6330c7b9813322663e0a67dc063144a079c5188a29002600440078cfb062e259c8cc802f006210241a44cfb99f628a40f3918b146133ee0f38a31002600440078cfb233327548cbc84b14c14656522919390a2298267dc013001e0044010919114b24634009800f002228a463f8cfb130e090c1ac891f188a29844328819133946460f39184a31b018c51283750d4145662cc86350b6545562b189a6a25317cc2e3406383ce28c4530806321f321445224f979156041a031d155144228a418781e714620ddc0098011001e018c4ef85f721f227541f8885514b229545268f97147144964038ed384863b4a87cca61001e004c008806313be4554510907103ce28c451485f7061e0ddc40e8a2d07be213c87c8a5880c7018c5304f97a24a203a031c0130022003c0f38a3100c6212c4ea406383ce28c4514842f0026004400791551442463430091591472165c187837700c600c47cb898704860d6448d89410db644a45244f979f2e203a216c30f06ee10b4081835a9fdb087c7f6518f8d12134c2ea518d83ce004c008800f230a269a8c5c42f14c146264f284f913d630bc26b8d8309ee19cc2c186cea2b345548ac8a20a30f06fc0925185946245c64278a60a2ab29840098011001e45544d381e7109e28c28aaca6122aa29140f3885114614556514830f03ce28c41bb80130022003c8aa8a3d01fa45c48ab91851b5a26428c2c1e722d628c28b8ca2922aa28f407e830f03ce28c41bb80130022003c4ea83f122e217ec51c8a351b5b032c2cb90ff0666243448a84f91a6e36b28b8c1e71462003c008801313aa0fc45149155147a0c3c1bb8033005e4614314917112f7032c4bd8d8ea30b079c51883f11452455451e80fd061e0ddc019802f0b9628e40658861066619cc48a8d37025e074c369516b8026004400783f107be286c4ea51558bea0c8409381e722630ecc40950f9802600440079130943720744b341e78026004400781e7143643e2609c5991b1e1a04609512f9ade0cd2359c0cb0d65286e008800f0026455452c8a6114362774897916a9437455452c8a1b1f3229228c1c1311b960d7287dc24321f53e6601980311f321c328c0c24321af135c7414d8583a60be46c24a1b8022003c009803103ce455452c8ead131a2984514830f143626cc48b837904460cd40658a211fae45aa50dc011001e004c01881e722aa2964756898d1452286c51a4fd78c02435a50dc4b3061e286c50a802306f2088c3a48c6f22723db437086df019a03147eb513984461d2489c517f84a61cd28bec7bf112145ee052815ca2f310f407c835aa2ab45d40f380130022003c87cc81d13a929460658a1b004635f42da818b0a7624d61fc88731269079e5148a2d21f2079c528513d8a7e1bfa528ca51144229840098011001e269c4ea915d131a0df489e884d148a455444989ef006600c440587370e1a1d1c524515583e60044007801322ba26341be8435062e286c50a802f005a008c1ad835901e2052451a85f7147a33ec11d823f0b2e040c080880b13ca331c27c9155108a17542b384cf182d45560098011001e4476340911ca27b2984838884d148941c60078013002227742fe907094a3004c008800f134e) (ReplayFast.packedGroup 6 0x1df404f809d00ba017c57087b302860d4c36e86fd0e6e1cec4d487fd15ba331c27c8524957b027c04d88750daa04ac03d807f157a2ba42fa8dc8957b027c04e807d00fe2b943fd87ff157a2b646e8c74d10321f7a55ec07f00fa01ec43a883b15e2213c5608413156a100c55e8311013a027c57287ff0e6e04ac6e8881b103217bc5708ac90dba027c04d88750daa04ac03e807b00fe2b4435385f715620e6c8ab48758c9e21d28ffc347016629128fec77f0df147ee11e8866a3f3165c6fa51f78ce647d627c8d82a3e70de44f051f19a8a26028f7c311072227828f6c5f5025547ae6268d8aa3d312cc31a8dc0a3cf0c5c7ee51e59282478e48d8c3c9c470c3c1888e23157147862668f64a0330c4c80c51df89d61cb28eec4a50e11476e0a8814f016604928ecc0e50b89475e37d88030669346e221839f00ca47540c8819707b6120441082e31a360d0a8eac39f0689474e1f28b309adf1d241118d6f13e1174e40285d2a3a32cc45b28e0516b946ce1b7919d06d946a60cf8d5f234b00740755193868e0d0c0ce9192a3330d0c8cbc405080e01aa8cac34706861c2c386819d0a9e464e163806aa24f31c427c90550baa176c3e188010b42168c893505598e213e482a416b880205ac0d1519185ea115c04487dca30b17c42e151718aa206840354f4d8b4a3d320c7c627104606f40c78170a2bb1f4c34b8580a2af16644755155907617243838348a25726b44889119a1e21bea882c5ef0bcd36e63c48db883c743e424281e300d543e61848482a1b32ae400b80150032275a840c64b223541c68278b7b109e3002827c84710aa2df281ac02b00521bfa7faca1f155e22327d7c059139a1e327bec1cb023d262e5588017003200544c54e95861e0ddc1ac4e618396048272fc19d01d13966722835906b6090c07e8b069c8b2ebc8278b529c5f12cc6c34c67891e40d2007c00f18cd382600791049a53003c8404cef801e43621e5c00f079532b6007911898bf003c6944aad801e3eba54ec00f1ef929860078aac8107003c0414081801e0202020c00f0081021600780848087003c0214a59801e2a72022c00f008928760078a1c94ab003c73047b1801e1ec2526c00f1cbd29260078e94948b003c72c4a35801e32b2518c00f19dd19660078658942b003c62f406b801e01aa4e8c54f098925162a085208de3064c0b8406380c60082350c2b7052505de20984750de1018e00784130102020c40d86a102ee25841d5839f128a01943d48819107627444ce881d0c52121c14c81f705921b2c32f8217045a1ffc4ee89710e6e166403186dd1b81251600786a1073e05dc20980810106251450a883b195a1e8440e823108ae0d24510c197090d285600786a1073e0eac4a28177082602040418e5f1306121c4e8c81d08ad260e0cd81f682ef1a841cf89d7075a269c40d8413061211fc40e800f12c202044a2896702ee0c5c4c1877d225632b43d0899d12e21d1c41981a301ce277475889909307003c4a2883b134a397c42689d08d43003c4a284130102010c020808313060c2450a883b103a269472f8e610d4227441a28485033e03ac0a08d4d109a269a50ac7a1131b08c41a149838826207435084828de3065c1a246a186de115a2b1c2310691018e4b884b3132101862ec85650bad004e63689e3002500c61208fa50e39008e110801384363092008c21d06260cd2007c6a10046003c518917114b2455c8ca400f80c6003c1d383a50061003e00780130022008c4ee86a100c241c48d2915514890186008800f002601842b189a680c329342e68063002220448d4806106da29543a8919c8ac72024018c6a1001e004c008802313ba29342e68e451c5e197c3034023946a00c452480130022003c51089a70e8a293425985970d42018c01183751016279c66c85b522e2276c8ae83a521f22632011c0130022003c51089a7230a004c008800f1442269c2b1803114921d1452684b30b2e1a848ae898d14c2008c4c58395019600be405802d930616d2011c011001e004c350915d131a291451089a7006229243a2802f005a07cc0a380f10726321c0188a49002600440078a21134e1d1452684b30b2e1a844138a150046088c1c98f6d236231bc8e3880b10061b8406280cd13ce279443586f109f2265c29f91af0c8d28860188a49096629342cb8063002600440079191131a3fd45108ecb1dc61cdc3008a4514aa38243a889a91362261c27c88f709ae360c35684f69feb00440078013232226340188a49149a3f5e2cb8f8f81960e448e34a518b2e28e606591c68d430044007801313aa1a848cb8a308d43003c008801313aa29340188a4900c62984423884914b2291486583a71fae28e4350898b0b2e26341c880cb238e2642526c0130022003c4ef8a51148a29344ea884914c1293600780130022277c5288a45149a464c5184a4d801e004c00889df14a229148aa8011001e004c8ae898d13be29440318a4d074e28e46538f8f146a0e447fa4a51802600440078a51004145ae08e836c94a3004c0078011005a018c8b589db20de262c0188a492332269c3a3839d14c2211c52889d5101617bc8ae89e7147228d44c68d45019644e2528c013001e0044016806313b641bc4c5839d006229243a3802f108e2754405915d20d2279c4c68a391a8a33646a082230196)) (q (ReplayFast.packedGroup 6 0x1482061cc2b1b56030c0aa8896a4a70074090520f838a483a8aec4e90b1a4572928c19703e9493e3a6872ea49b1d1425984f6a4971ee4593524983e61b5a478c8f11b2d45ee30e8617036645ea923c6dd11d54916184848aa487073c36a524180b61fdc3fa83090b1e2934518883aa47f0464040523d8efa48ee2c187f4a47310d418b83608217042c040523783d61b4a91ac1cd039e0db2919c05b0d8a07c452487fa815f02bc0ae52318bea179a90bc4b3242d48be128872ea45b10d4915c9412453280c42252278af634ba912c4d724471ee4719522184a20e9c1b5521f8966165c36d8d8324362602544c6dd1511487625985970db6135c39d921b130226dc6c1883d0e35486e6a28cd90dee20a42d8521989ae485e39d8e32a42b165c6bb5213962a0c5c5894dd986ee3762908c22316b1483e05b8170a41b016c00a8cee8c5f18bc5cc86351775482e2638552a413044c2f450f7a1ee30f2903cd1913e1480e02d8017003200544ea51cb839631528afc2f31539439e08e85e8953b016c54e46b387221aca7dfc59921cd050e1c0814290c30c3c4304e038e9e3efa546c75f15191f6e3c18e028fb31f6404587daa0c3166483051398e9244e2359c7490d65008e014802288bb0dfc22e5107807a441a873c31121cd3d7e0148f5e9e6700ec79950e18e7e37d2860c31122bd21861bd88609e8f292c7a350138f4643024f1c73d13c5137e24b84de9c731d2c71c48638dc6218a7fdc73d20253ef62f790689d3b0a8c7fd4e8785d63ef2703c5751c0d1a8610886a09c4702dc870498780b6005c00a8019130d276e02d8017002a00644ed4e1d816e472a70cc05b002a006400b8a1c9c2707341b94d2f80b634ba54ec01715393746117870e95db22ec4be4ae9842e12943884ae593ce35046f44ad9862e0d724ffc4351d71027e1d18810813b006c1158a44811f0fc403fc3771c2501f674e84c280b7023c03e805b15b2027c04e89ff15c901f6574808f15ca2bb402d8ad9013e027403e807f0ff637443ff4dbf99b2330a69dc047072e09d2690c20f0e65023e0478ae499eb083c8d94c8b822a0e841b74c7b803603a2047c05b15b21e840474af1808e348443d4add948a47fc00d91b2811f023c5764ad5803a05c2566c753196d2b26065837b0665174e2178e9484cf174c6d7408f811e099a562c23719e92b061878ab9a2ca26fa558c753101d27ce1bc82231eda33546f44715842208c202fccd91a8a017a1a9c01b01dd016e02d8af08413006c1078a4480bf3a1c2d8405d861e0d7202dc08f15aa386438a8ac90412480c56086ef00b6017c02e89f281370d7403dcd3b04e1017638a8ac90be22b3402e8ac50e920d4c572809f013a1d443e687fc80bb2b1438a8ac90412480c56086ef011e2b5404e809b00fa01ec02e805b00fe017c56e86db0e763874566867d09ae481c2ff83531562322c00e84c50b92037c55a882110322ae42108c7a9917388c0478ad5191636fa711c5ff1c3a01ec0908add159a023c56a867d158a135c558807f0d4a082404e809b00fa016c02f8ab501d21724262849f15720e9c695848902e2388c3138e310b3e2b4255ccadd1572090c7414ea1861e3a82903c6ef24062b0438a8ac90412016c02f89f393e61714902cedd1a9a03a24f9c01d13e53876104805b00be38ec2f891851eaa35342628dc3803a03a245ccccd1eaa047a38ac08f15aa36fc38a8add24062b0403e807b00fe322c55a8ae50ea220446e1808f15aa0dd41d383b115722ac418786b315891c5603f807d00f6480c560920515da322c55a871511721b6c04e809b240e12242458e2307ba100c22b8811069a1cdc56282231be231bc1c889a91c3a165c46b520786ea0e9c55c8243061e1cf46259200a40b023c4248ad49173023c56a88b91b7d480e047885115a9237e46f8248a4031b6c38e51ed841e08c27ecca0511523e0a45cc8b915c9381e25084ec9b8f19f461e8def1d6936ee60e8c3c9b3f0c3c199412b8b3e1a046c14099803605c2047c08f15920264576812b0bf62ba66cf8ae8811f0264576808f15e2211c095860115d136260da85d694cb190425785b08a4b0ea440a425f817603c40a4408f8b56097c2e6812b0c0a04ac12f859715620264576809f013a026c03e807f04121b54562867315e2212c5728ac1011e1ffc3fe877d0a4a2b743ef8d830f26260456c8d450db61cec6c44525813a027c3fe87ff0b2e01f403d807f0f9a14947ff881115720dd41d680fd1b5e011c55a8989019622ec0984a198e9e2042047c73704be2ac4532808f14321d4c3a88ac515b22b748de84d7224e254a4cfc38101960fc418790f702851a3e434899f0d1d3606065833895c303ec34585d68ad315a47ec4abd84560d224d5c79323b9097e566825f23da2ba243ac4a514210e6e10b827084bf02646e34143885e30f204cc875013e026c04c812b0daa19cc55e877d15c22ba46c0837507362ac42fb85fd159a2b14564859715ca1e843ca8ad90286097c2598745028e1bfc07889ab135136065708ae9157a1df40958d8115b2381c56685ef15922b1425987451016279c6a28dba9c0f027c04d88750daa01fc03d85cd1b9136ee37f8e07028536066dd8abc95c304ac2fd8ac90bea2b343008ab1158a2af404f809b10ea1b543398d811c0e149656c84b315e2) (ReplayFast.packedGroup 6 0x207c127821524ee0a5c03281710c4e15d42bc8db4a6ab0224411808b08ae11549ad801f0036129439b84c500ce15042a381710c4e207c40d86730d361a4c2bf9277268a488c21184a50e6e11cc3fd8edd102611bc09085bf06de0d1411b937d17222f845968beb161e088c1c89354a6fb37b49bb937b135231c443e8fc79f8e088c9a6487d97722fb443e8b92a6f72a449a7937990922f2a9bbcb2110922cba231c31108c54dd65f78b5f17ba2fe45a293738efe4dc61f589f2a6b7007c9ad851309854dbe0a6814f032e03ba9b6c6e30e394d865d0859717654d765cf86e317394d6e9ae882326b64d84349881b26d71d4c9b4d32f17f14d9e94f9365873e0d0a9b1cb530b2e2d429b0c08926bf007c00d862702e2019c261535b9046007c26180890036019c0b8935aa6bb007c2635321a6422e6a9adc81b0c4e4d663499345a67e4d129abc38526ab011c1a74fc79f8e37b44d689b90df64d329a9cb9317ea30045f18bb917da2d2c58884d7151a090c07e838524e626a27e3ca05108a21247e35351935a26e49a6934f9bda4d2a9a6cbdb175a2f645c384d710c54d2e37d8a8d2693088c59351f1972630045dc8bed09ae2a448f885da88e711cc3fd533fa6924cfc5fe5349908e21345ea53478756444a92cd04f24b14d165ff8c0110a62f5a9a1cc4d15213ff67fe8bf0a6832f6c3dc8bd8a67f21245e9533d86161fea99dc73724472fe45408bfb17ce2fbc5ee8bb31e12488a99ccbe1154e2bac5f58b49165a00c61878030a66f300499acbb70cfa2f52991d32317594cce5fd8bb30cfa2f42998cbb322432fec5f38bef1e121ee48904f099e122f9a6f6cded17b61b8c5ec532f97f64cb64248bd0a6572fec994c84b16ed4c9e5dc8bd723422e9a992cbb50cfa2f4a991c67d17954c8631e8bcaa63f0c3c1ac5269a4d22fe298ec54709854c6e0e280b702494c6636e90eea62f2fac31a8bbea62b135c2cb84f711ee236a989c06700d21082988c04b02a14c3e111838b04e14c36218843318294c2e1ca8d4ea61309043de871ca5a307cc2fb83ab25a2122c183830926121b4c36b858f009601ac0cf8150a6131a6434b92d2a5a30eac2fb81f3253e103c2c790b90dae45c434c869725a60c1c24492d10ff54b4e00b92d2a60f151c2a686d8a60b112424453038906121c1d281f684cf260448d8266a09f413c980cb7910962ffa97fccc30b6216645d452a380d64a7c95143ef87de20c297ec31f11ad4bee08c85eca5f317cc8ec52f781ca44a276fc1571dbd4bd666c85b0a5e70da439a52f1802a0082977c1150bee17a2976c11525d70e941b852e98b8e299c07452e78bca0dca7dfc0cb169a3efc5bd52d589ce0112968d2d125a94b968af8732a5c704742258372a59713a4225844925954b862738734a5bf1b6434b8592a5bb164c36c52db85f21df479884fea5b322ec8108372a5af28c441d52d5839e15fc17a92d3802a00644d252d18afe073c17a80169fa307647e852cf823617b2966c44b1a5e0e7c224920d06dd4b2e00b92c0a59302fc01152c78ffa1fd4160830aa58b347c617827309fe0be42c187fca5871ec43fc52c189ce13a400a8044a57f06640fa49df8032005400b89dea57b094455685eca57714442c0854709454ae60cf80ea944b13f45128500a56f01ac26085c2a56b29140758065046134e669c8130a5670af418652b18ade13aa957c5fd24be1712956c22b068d4aae1a3834513f2436c94f52a98096053a953c22d23261c3a952c5971c6145f6172830ca2a31f048be506ba2a241aa870c7b90dc64382951c0e106894a8631a861ca53f1044207806aa53b038c035529b8be2179a0e1c6d903861b3a94cccd514254a5e15c8296a52b09441b55083875a420a949c9f10db6346277dc72f1df61cca148c291002d4a4649483cca51f10041ff806a881b1034205806aa51b141c616528b88860daa944c7b9250f1a046fa528589ae38c2941c37f063208ec8a6528186ea0d1c75e527f8e8e1d045ec41e38e8e2f8202dc05b03c545c602d9170a327016c8c9519980b646628cac05b2329003e02d800e9c13016c7044d2980b634a2677c05b19dd0f2e02d83ca995b016c6564c5f80b6317a556c05b1559298602d8a60802f016c00b401580b6005200cc05b0031295602d8a548f63016c3d84a4d80b62932524c05b1491354602d8d50946b016c51a4a3180b628c232cc05b0cb131a602d8c68942b016c50a4c5580b63152035c05b00d549f636d87390ded49ee02d86570ca601aa93cc199222549be1d080e524dd47f636e91fca00f016c00c9006a4ef15ec2bf8db4a4eb2fec2178b76a4e731c460e925510060d72938cb3d04862f322a4c6d30dae15242c9519780b6465a937c05b22260d1c00782c30342107a936c2c7058a0d2a935c0e107560d128e5c05b06de1ccc8e5872ea4d32fdc4298bd0a4cf17a4932c0b3023d354e217843516f63ab45b1434f869e402a22dc4d50b0a13fa018c37904861cf436d82230df626a44d98c71183a23a448b92010e3e0d641ae803104da0cc419a8567036a0a9c22d81871122354a931c2f304a5411682285d8a4c313142e4525f80b61974330806aa4bb006c64283a3016627e292dc05b002e005400c8966a4b341c45fe5257969a213c5b0525584861d0c38f4897992e176a0aac5750942))) (q (q (ReplayFast.packedGroup 6 0x4e0c3aa845701160bd49f684c90e0a129439b939b06860eac2398583275e1b0434891891b2a2fcc6009401974a2edc5f58b910b2e43828c4cbf1171e2fa45a38bb5161a433e37190ce9b2b211c5d38b9317da2ee42cb91891b294ede9c18457011638d4382862726b645a49fe8c0b9c6a189c25287371aba302c9a28cb30b064f249fa884716c62fcc5d28bb717d62e449db8b2ca7eb2e8c5b08bf1171e2fa45da93b716554f265b28bf5174e2e4c5978bed17724ede18886e3262947468e88b5a981717b42f38e230bee4d123aad3ed08924e0c26492690eaa1d4c9fd93b718164daa9dbc74f04aa1d4c3ec83a70c4e4f249b58ccd0c024eda9e4c62727ea4f242fa91b3241e178c03385950b011d563aa9390a3e31f7470c475589924fb43aa926908921d3412a938308924d143498019263a47c29ffc69126891d569f6844927061d549c893451966151c2c6801909854ff63a693908eab4fb493484490eaa4fe49c853fb8a82127c26153c98bd24f242f353f9a7064fb4934844927ea4d142c686d508ee07c423a87fb236615e49fbd20f0c4d4fd690693f39aba17b2967d367073e15041a3935b0c4d1d569c192c1259e17b42f38755241a0da408a818f0e6a18242b986d49c8b391459c53f1a53e0d229f6c81b27d94fbe5b08b2b06220f3a9f6c4c924b24fae3a9938aa7d3036c05c53e789ae25da9f2d1ff06dd3fe67fc8a1ea7c74d8c5a68b5316624f865a78b5b08ba2bda9efd36316a636bc57b5383811238d49c153dd86220f7c1e753d78bea4da2264c82309914f064d487b91265433e121910a9ad31ee442247559c6a127c04244c99036132486793c11ad24f5c22b919101160bc43aa93690d224eec9edc7350ead4f669088b14a7af4da4865875ca79b433c9d8856d9c6a15b436753c7816646ca9d8d3c70c4d35a69e084c9219e108c252873727624f3422b808b05ea0bc417387550ff64ed433986910d8a4ef49eb85c501763b746a6881326a60dd49ea9351140a21149a0934f1366245c9258e3d1ad20ccc1f59210a497492c59253d7a19e4f3422b808b05ea0bc43aa93b10d224ef43ac52258efe48929e2c84716c62fcc5a48b2d176e2fac5c8831706fa1ee426b93c506654f565f98b49165a2edc5f58b0f0f723a8448e8844a7a72d2c1be8b2ea79b4ec49e084c9219e112486593cd0d264b4c00a9203108e401a9e6c4c927824ec48658449219e412c9e68758a79f135c71953cda79a1b540c78477002a1f4c3fd53cd8fce163470c53b9873e27e29d8d0cf2772115c04582f505ce4ec29dcd3c10992433c9348423094a1cdc9dc8673279a16fc9e786a50afe15c423993450ea217fc3fd846f068a3f1c5f98c01176e2fac5c890578f72211482b8a049f8f4dec9bb89a9136631c448b8fc717c62d9458893d18722284a9e7c5f126894f366669344a773433c9a287512096467466686270b7e4ee29e5c5e90bce48349e4c11b09c601129e0d3c127154f1e9ad85c4a783433c22a87550ce60b9c17a808b08a2108c252873727621a449da92590ea2343c9e08b6317c22fcc5bd8c01165a2edc5f58b9113e21ee426b93c5a0aa24329e0d3c127872dc44258be2a78337b49a789a9198e39544258845277f2dd43dc8b729cab39545be8b2f17262a546b753b58d821fea867c089219d1d56264808b010e0bd41788e350c4e4d6c2e293b526d217ec2f78755277b1cd49ddc49d09d54ee671d85ff101a4ede1b780b702414ed6264808726b6171417382f105ea022c9d885fb0ff6151c262849d0e6a1d629d9cbf30f722faa9d8d3af0ff54dd69ba8b28a75f151c2c844c990461322605c69318154eb611982c8a7431ee48fc52f190924e845cc4c0b80324bc2602cc05168e0ddc5bc4c05980a302a9accbfb17ee4cee4268bd08993206c26481c7148147c690687df08e60dba264d33b0992189c0e7845508ae49a49ac8673273a129426384cb003201a434d86930afe4da41d387370ea21fec1188ded236611bc078834323e24eae9d58e9f17494eae9d08b6317222edc5f58b2d27530c449d1c4d725494e864248b85179a2f2c90f8baaa6b3073c8b9d35900320054969917324054d6e05a935aa72f23fc403533b85e20bd40439397094a206c39a93a127464da4348933aa74f204c9d2c4750db14e8e2648a410c4d4e3e9c78bf6a7430bd4173939d0ff54e7e5488c009483131c265801d14814e762a384caa7370b9c17a929f0a8e1fea9ccc06700d2107a9cbc49d098d49a64119268a72b2f8c5978b4b17da2df454a830f06f20fc44f05355844e0b22934d355219e005c1768d2f24d21c1410a539396522f9c5c68b45161646045d9539197ee2fe49c7c84717f54e162ef84eaa19f073c0e390cea4d3207c93482e705ea007c262854727031fec3ab5269a6aa38d417a8087270a007c00d84c500ce01a42a3938102e2189c55284eb0d22177c2e29269046a0cfc4095269903649a49c6c2e705ea1fea9c5d32b17f14e265408bf8a70f37ec7025385a6aa007c26384c30e0a15049c0d3812707073c0e38626a703005c69782ed04294df640d9344a6b706440b8535590464d6c9aa870510364df4349936b26894df6044808b08ae4df422a801b27021d6c8659368a703022c04484550ea64d142c686d5031e11dc9bfc5790ff54df604580890036) (ReplayFast.packedGroup 6 0x27ac5888c2f1ee54c969928bfea8c721245ab4fb9838a189a6b0cfb9174d0ad634a94630c4d05be3138d6102de06f40358081090e0ad410a5463837a1b52957c0e3255d0e3e597838f16f951865e683fb1709517e5d78daf160d51761e983cf05ae0a0aa2dc3f116993a6e0c98e9aa8b327aca2bcc4524a9515626b9254a8a72d4c59c8b6b084a3912a28cb351b062d02a27c3171c6128860ce8a209b77206c6dd4aa5862e2d1a50ece19154a28729efd3df166151360598040a8972edc5d28b2d1a4a2c3aa24c16f0101511e34885e6a88b165c8774dbb9b764e42a21c34706924e6423d86d89b77207c6dd5441969a10bc598543d87d60f4aa1dc5eb01662962909cbb717d6360c5c84e3d9c7a484a6ddc81b1b7550e621a8b36a2e748341b64dbb9b764d14262854722e550ae5c88beb176e50d41fd8dfb9bf621128b9c6930d2a1d6492c939f002e45ca9cfc7d5285532665ff939f169630fc1c38c9899df50e400a8cef153a0dcaa1cc7d504a24ef2125c69b0d3a17ac52e920d04962962a1acb63086a2d22a18d439086a50ea8c3c1511402461c0a64dbb9b7634cc9a24dbb86c6129439b93452096131426394310c4e019c2a3920f286e50d42fe943d287e211c5448b61176a2d1c58689a9062e10d41c28dbaa87f2d8c5fe8b49176e2c3c18b84351d66246461e4a89908e2f7c5448bf0a87b2ffc5a5939f162230fc1c48c98a87750ec5ac5439a8722cfaa1dca8916b950e65a18e4f150950de31386d1037a4ec2a1ac5ef1a9150ce5ac842b16e150c682584c50c4e019c2a3920f06e61d6473387290e4e0944021858102de0052a17cb6308562deaa16c223165950ae18387fa9a67192c6995429803608c21b1c82306c5509e5f387b917dd50961d68344a8471a4c2c0541da53650742f554218ea61312a0fc2ed05ce0b22a0ec69b24193e567ca8baca8372edc5968b491d422c3aa0cc1cb24190d8e40f8362a1af2d5c5988b65162a2d3c5ad8b5315ee090c33e90d688e716ec6af436388e618841b1541797f62f44a00c85116ed4e6e5979037162149a69348bfaa703213c5bb47d98ca201aa1b2cba50b2e2eda1b1c3630e0a11cc2a684230e6e500400e849f093a12fc40d836527f21d3c3ec938127ae4dac9c5939b0892112c66680190d8e16029ebd3d70bcd4e069c08671282e11441d1941195ba3df63008ee286cb5004239801d10360d8c25f849d0e0a153431484a50e6e1d343a993450ca20d9422894172822179c2f685f71ef95046a0a8ebd28222e948c88bb6a82f45a494f80eb28130eac1a14365a68a19440358629280a502436486c706ca503ea0a9411174a2edca078b2ca82b2e8c5b08bf1176a2fa459585971986504e3718311212d50464238bb9165e2e9ca07c39323210d969c680330bda072c1b284550612122c1ee940b09922d8c5d28b2d161e0e4ca06c3111016324481b540b97462d845868b2b01960e4418891368993211c5b28bed16222cbc5c98ba701960e54264930aa813007c92c83090892112c14c80190592163423886d6a80b4d9c92c5381833e4e02a00c47328025014a03c6550c964da2967c089259d501623994010caa0d8c32587532689500e5a980fd15ed50066af8472a7f3206c9c853f5a53e0d0a9edc4750dad4ed610a8082a70306841a451919376330a8c4c3a1068d0d8e40f8362a2ff072c3eec1c701720202236c3eb07ca2c5a1b1c4730c424ed49c084730a9a423c8c485bb0bce195493d864b094a1cdc262801f08da0d8c9118ccd232245fa1b1c45508a2022440987dd06c64f6a236c2990ea246749fa83091026353423693aca7eb37b422a8451039632149f6ce5527cf4f145ea93cd90a22dea9e2c84b10922dba72acbe31caa30029dac47323124ebe32a93a78c964d129c0c4730a9a423c8c4864b01160bd417882e7275e1cd49c053838a9a1312967c08b08ad49a65bb884f17ed4626239854d099532d618b90ee88e7207c23946a5a32e0d22264c311214911ce411881b27da4e0c264926908e612fc2608cb50ea61d3c70884570116020c71a859309da462496786a50bf64e9a967ce3b0be202cc2f55189a762433e2fd936a9c23432c9b54cb5a722132423984c1097e4fb49c1870524d2129439b874d196a115c04582f505ce020c27690cf0ce638449a28691276a1fec2e285830d8a02ec06c9189076e122c1ee93c51b29384694f8e10a19f4e0c22b808b1c6a0b9c17a84a52762189c2df80b722d217b49a285fd0ff6365443c8583108e2fcc5a48bb717d62e448678b0e996b4fb49c19269089245cc65a400f873e003c1a14cb589921d3423993ed27061c14252873727f24b3c9a293cd0bfa365443c884717e62edc5f58b91165a2c3c37187b909ae32d4985487997e22e3c5f48bb5161a1b8c3dc84d710f136565ff8b93165e2fb45dc8b1109ae2564985475597162f945d893e7161111ce9f684c90e0a1cdc3aa84730ea61d3c6ca867326d21a449e4d36126614ede5f98b491c0a2faa6cad38308ae022c6ae8e350846189c9ad91691b2a4e6e5fd8bef16be2ecc5a28be716523c2418886e30f720de47234d958bda179c2fc8e2288e71d549c1845705ce0bd49f684c9094a4edc23993910ce61cdc3a693450d221fec2c193c927ea1d6e423940117e511ce26493ed0eaa4edc9fe875b0ce6)) (q (ReplayFast.packedGroup 6 0x50aaa39d2590e6e1c1425f84bd0e9a1d6ca3893671b291d6e3ad8bf128e62fa2a4ecba30b2e2ed26d3cb371b4e2bf2a4dcc3f150952663498487060e00629c0d38117f5525e42c8bff16f221445e9485990b2213c4268b6e90b32f5c42c8b7ca92b088c58d548ba9162e2aa49c3f11be152466a28a8ca91f2d1c2178b78a91b2e945ca8b7f244a2e72a45cb9f17ca2ec4a44c5971b0530261c38c08a90f0c2ca42c5710afe1fea9bdd48300ae4deaa41c849179e49c44328bcca9032d0c5d88861161151fe5a1842f16e947ee8fd8888a8b715ec2bf8734a86f0a2c10a53f7861e2d129f6caef15562f8c597803116954fae5f68b9317722d2c5be845d16214f565b9842f16814ed6a288b3882df208c0b753b187fa4d1a9abcb710efe2dd288ac80d0c02291286bc63d173d3f1e93a8b449f771a543134d33988a38120b7c81b02dd092e53b8abb16b22d6c0188b3082df05bc699824b0ea24da2737c04709f5371e7dc8120849734cc0b78fbb0c4a0d8c25287372762508482580670a9a092c9898fc70bfe20346e38e6f09093f1e2e280bb103e371c66692051dba38f405a93b51c0e189c3398e119c22435c4248fc7086a2cf26e3c81f1bda4fb2125d42100d2129439b824b075a204c2df85ff0be20d1c10b91ed21d2207c9a9911516c62fac5c88b49286a2edc5878bd509ae0c5c6e3511590922f2c5c28bcd16062cf4938935684971534033904b094a4e6412585bf101a0d12125d1150b8a037c9ea93f70d3a1a6c27685eb023e0e8c12553d5903e445439b8d0f27ce4d4a737cddd1cde189a9d8d3691a6705bc7dd8625094a1cdc6998751103e4d449d890cb26e94ec63a8938aa6a317ec6a6938a9a6705bc7dd85fb1f5a189469984a50e6e4ec4a10904b00ce151c36786d9286e19cc40f88131bda0dd409f81c3075a432c23f93530ff61edca159351140a2114a1889a9136631c448b91d1086a29b29d8c6250ead4d6e4228f3f1405433e79f891a9f7718942634e11a86a4f52312c81b02de3eec312864b26d518967dd84c102de1d3c3a993eb26b6207c8678e1128b618949d8943726d14ed680f93b50c4d50de3489436a8b7433c2e2874f0ea64dac76e901f0ada19cc9c9456d8ada189a703ce0717714fd641c8b129c0f2fb45c98b2f16962c44121804706f203f48c146259c0e189494d53eb9f7613040b7870526b60eb49fa4dc7870a371a9dac69d0d36499427685eaa763164c044857127614d6e9f5816e9f7705bc3a9870506c63eec6af93fb00ce01a42a3881f26b64c4c9f5945b26d24ed4a3ec74f0ea64da471e873727921804a3dcbf90e9e1d4c5af8be7171a2e845d98b29161644d689a83eb206d4f269e486cea8b71d4c1d3836b22fa120a9dac5f50d224fda9adc54700d24fec6af874f0ea61c1439b938b075a0d1c6a693b526b645149b4535ba6b6180a9dac0d70282122418682e305ca4ed29adc2b526b64f2431353f7a7ee17a2a2cc43516894f2633993c8a87f18046a6528197b22dcc4f88b24a18f088c86389f09ca3243460e89b49b770d241a183af01d505be40d816f268a192c6af4aa98bce133443149b58486394243cc46d28b62c5212bc111241905be40d8dbb094a1cdc40f816f27221d34554928104ae4d7c99f935f136a21e492c49b5a6be26d442391d9287d501607e8efca6bf2ffc5fa8bed17262d2c5dc86e3070e135ca025281955236ec9c8874d02de207c382873727f6130c033935f268a1a44313935b241e35242f685f7099a51649408b6117e22fa45a38b0d0f721b8c21a8317070a391a940d281101627ac622946b908e4edaa2ccbff17ea2fb45c98b4b25021b8ca02d45910154d7e6dd939115521d3440f87371b2a4cfc39b881f1b764e443a68aa91b2a4d7c9ffcb6117e22fa45d18b47176a0c5c70286e30b2e3f729afc4c30a8e49643ad905f8ce632ca6cacb6517ea2fb45a58d61062e090c371946b11a92aa66dd93910e9a05bc40f83631552365412bc257268936569ff8d949fcb3c8c56e4d958986019c9fd935f0c4e483c2f6837309da022c12a4aa99b764e4440f8aa9268a13043a68705094a1cdca029259136a2ffc43ccbf117d22ed45c784d710c626f447b887909ee17f40f9905e936b36544238beb176e2e445968bf30f721b8c1c984d7136936565b28c01165e0e4c1f58311101636544f385fd1fc951e63f98488a8ef17f40f986730da551d65a7842b16cd47662fe91d895532aa49a25473971e2e8c5da87b90dc647e2554cdbb2722130c2a393fb0e9a05bc40f870506c62aa4a389259196619cc3ad8b6117e22e3c5f48ba3176a2cac18886e3274551c65b28bff17ea2fb45c98d61165e0c441c989d92887279c6de4aa9a8864d6c313869324b20e7c8b983070ff6457c554944d06e1510e8c48605288551be2f4946d8af613b2a34c2611ee5095e34885ef276238d42ba85e6816f02dc020416f903e36ec38283630112021c71a8fb927221d342768cf728d21304a36825724b24d1434a81eb056a05bc36987f3253e17f41db84889f6f3edc5b2546d811238d4260874d1f721c141b184a50e6e0dcc1b6823706ea49640078eaf268a0ad42c18d9510f2202c4f58c2f188a1d544328b891ee62c1aa35cc4510f951a60448e350986151c15a9344a8cf2d8c5ab863d16a13ee60e68fb8a8cb) (q (ReplayFast.packedGroup 6 0x276481b8597161a00cc5da4ed38c5238f49a2864b18962bbc52f8aab17da2ffc5b28c0117ea2e4c5978b4b27a62e9c37183eb1b7a279c6828d4113b228a44188f810b361e147f74c4b9c7a312c75e946b108e26fc5f58b49286a3b4a625ce3d17d22fc45958b4716c20de47028243086a312aa05d48f17fd501e5c884d7176d4ff63719254a7f3162c3fd53eb848638141878c4722994f6e93d85c8a5470eac9515007802a401a9ebc5971be51f6632687d8a79317dc92452eb88864baa8dcc44523714ef62e185c901ca181a9d7c22d0d494eae448890306014e9e28b89a6a7431ee46f0489984320c4c11e8898a6f72f3c7028b3c9a73211c5d28beb17222c3c1c980472616032c69c53118bee42527dcd0ab00d529064258bf28de3163485546718b1a4f6a312cbe910c62fc21b1c6f10a9a05bc1b18751280e3ee2265c3ad13f10d8e40d816f0de215349fe93a7099505be0b786f10a9a0d8c265462196f20fc4595436390364dec378854d02de29044118625093a007c00e87050c420d8c9eb93a10ce24e2c9d59311253e36ea988c0ef1c7a51ec30081f307624c429d5c3a7199a0dac36491b504a94e863289368a6f7206c9bd539d95323eda9bdd391103e05bc4118625003e1c1431086f10a9a18a41b184a50e6e4dec92c93450ca201ac9ce929f281d4e76184848705921b2c14c82ef21554dee24e854d0c5212942f39259268a194436485f726ea01ac1ee82bf253e1224a0584c906ea2e945b18b0f281a2cb29bac6510d9242ce859806aa6a72ebc5d88b3904864db29a4cd6127d54cd63658486a447090c59b4e118b1a508a0b7d3490de21954310854d094a1cdc708816f211e4a6c40f92229c234d24378864b0caa16ec310854d094a1cdc3a9908f2536207c4118c0b199a3b746a6935326f64cd470853738db60fea9a5c6e30e3d4d269d786f082df12fc0b7522186124a3c1644fb98e9e132a67bc81b26d129063a984ca931b26345ed48979c2e135c44b498da69237023aacb4f17122cd44da8b668c431884378c36302de007424f86f1103e206c3aa898d26d2208c313818f0daa151c2c9808902e24e2c74d880d0da5263624f801f1046189c24e84a50e6e1d4c3a88ded131a29049ce80871f72095467b83731b2a0ad491092f196c62e445f58bb717aa2d245d284d70cfa0c5c9525221a5e2520c4249323136e52445e74cefa5562cb24c6c49f003e189c00e818f097633bc60587531dba263480f85c5101a3a6c2428489057e01aa677c5fb0da51d56411875502de207c378836326d233bc9a5801f003a4dcc2529221099548966f69224a44301a439b875704624e2c9109375222a35329b9c69119de4d2c045849f003e007439b87050e9e12f42c9938b26e651f488a93c8a6e70e9c66691b30c02371a677d3692696022c25d8593010e17ec67786d8a6974da4349869500314aae5c88ba517c22f543598b0ea1af435c5e7529997422ecc5a28861161548964d689b90dee4d3264ccf6d150a2c9a528cb8b17622c9c5cf8a51161122e6143806a8eab206c41187550de21d443a9867302de127c40f849d003e00741b184a50e6e302c64c939d0996019c45c8ba717ea30045c98bd717c62fb4548877f0c7a487c61f8bb913fa1a6c34e8f55106200640fb83dd23730c1c24348b980d208c46058ded0ce61cdc45c83ad148a4aac6a685f902724bc4680949e9173019c6058ded0e6e4c4c8dc8ccd117146e63398737101a12146ee85f9275522e6605867310260ec4708869d11713266605849d003e007425d8753131a46e43a984a50e6e32645b28bf518022f8c5979373169546e666683a71dca17c453c836c931b4a7c1d690f9131932663a887530ce6129439b8c990bfe17c47084c998ea21d4c33984a50e6e171440983b119320c1c708869d2839302e9f38c0117ae215c5be48b9917217aa3aac81b02de1a543498019103e0d8c37887510d221d4c339801f003a1cdc41191b9273a132c03482310eaa203430086c314f229141b693131b2a526460547558996019c6f684a5260e204c3aa81f518160ebc72a47559bda0c1c0f98d4d199a1fec6ca8e3d0f6e1d54a1551b98ea21d4c6f6801d094a1cdc2fd85c519de1b643f98c992372395468791d926a546e682b884b16e22dd45b58b73244a2d9a82bcbf317222fac5db942f20ad433e4258b7116ea2d345b98b170efe11b48dc4cef803a17144098197240a04fc0fa4c9994424812605cded15ca2fcc5c88ba517d64e845db4ae590962dc45b48b6b16e6487c5b347559bda2a249a589a9136231c446b88f70eaa52342cb8baf1c0a2ce2544cb8717362eb49d18bd88de34fe40b7849f1932206c40f88230c4e00740c78363094a1cdc9a292590daa33bc2a387f307ba1bc494f848906ea302c5448bff1802321c5484a8995ca2d845fe8bdf16564a645444ae5908e202c5b18b2d17c250b45724c0b893e12747dc8cf710364d1400e818f0daa16343699259103e208c25f874d0c0a3abc6054cef890e1fcc36a4c999036208c0b786732722207c9a2869128e6496434a869300320c1c1b184a50e6e1d649cf8cef0faa151c9ce86c10d8a32649de9499091208dc1ee929f06ea433c4238b6117e22f7c5a38b2b0efe27ca867ce3d17e650d45a48be1285a2cb436e90cf06b1527e5f98beb0f72) (ReplayFast.packedGroup 6 0x1ee45d84cf599ea3212a81c033259e432c2c687531bda1cdca7d934129fa53faa80d24b165d53fe5c587b9172553f62cb84b3243a53f490d862912aa1b3c8de860116214d069a08be2a9fb485490e8a94a9f72e7c3dc8ba6a9af2d8c5c88b7b29ae2d22a7acded16b62f94a7a8beaa9f30af41618486937726ec6bc54f78312191aa7acbd9173a2ebc5c48b410efe12cc18b9444a9e7163c3268cb2a9e3163c94f54ef86f22caaa76c3171fba4952a75c0fd070a0d72762cfdf1d8953a6116870ea9cf2da458b887b15f153965d88c3d1611538e59186db164953865bb83df1651537e2be857909460212a6ec2bb052d536e0e081cb029d536636d8bdca33f0c5c8cf54cfa6c2533c5a254d789ae53564da94d3988e4952a68cab507d6496a8f9c31707d647caa67c317128153361c98a1295b72b6ca068ac2a997005c00c897093c71e0c4f154c9a98a2e1a93dc5c913f20d1c113927aa98f1c7c1aa88d6a1af435c5f954c597b22e6ca448baca9872d6c5a98b4f26c6360aa60c317079d52fe5b889b5167d52f60f886d4a7b701949ed4999821e010212cc2eb04260962323c0591332191aa5dc37d1b4952e60cb8199068952de05480d0a5fb3d6497e8c26a96b206c92c54b388722112a58c6fb19aa01fa7bfc1cf1efd52be18786db04460de47028f61136d52b618888d6a9570e4458644ad8b2e1b6c4d688a9137223645428cc515c2219418f84ad1e6548ce18387d1246552a6449835ea24b0c5c89250958bfa4252649cc931bd1529e3d494a5882a20ea876c01921d9528e9478445090d00ce01987589ec335146a08f611281527e00d80eaa91b2d4c1888b1ca8e32d5c1888b20a81b025c0488acb09ae13fa926c5670aba4932195c32b0b69146e2c7851a9baf16e42d880cd1bad4e9e367935f8daa07bc302535583e6122a8f7c3eb23dd4c463e184db0e354b4612a8370a54f0e7c1b551d9846e0daa852c28d26a9417e10d82749fdf0afc1854ed38fa20c1c2229233090d146e3cb83630a3530c612087c5240130863be86f88a371e5c28d864d0aa526be01e803b0e3d05be39b84a5135e05ba38ac2b70e2912d625a87890ded269640d8bea8eb7100c41d44b7928e12da312c22323f9132641c8b3e806700cc5fd881f00662fd440d8c0117fe182c7558c4b0e6e4d1492c885309924d7c1cf949f254e1f64312948d1d6e1ec40358a610aa608ac28b89a48c4b0d341cf804b17262ffc5f68aab14be2e9c3128bb91fde358465987bb0d26308496680f11a0118969688625162234dc1ce89ed1b79132640d9259268a00cc6008bff0c163aac411881f18961cdc5978ed307d60c441c984c928e2172440580bb21491326348931109921c0e2f785c28c4b0e7c96886911622027436a839d008e46cc0e9818f81e204ca019c81b1046207c6258737268a4e4492c804b0c4a00cc618949f073e4a9c3ec818f1d6e52343d8806b14c2154c11593a6831f1f640c7905f0eb500ce6258737108e2d8ca06839f293e4a9c3ec80331d6e52343d8806b14c2154c11594a280671f641cf834d0096312c39b91d90d2200cc36a8add013a07c438191b300d6154c08d94a38a2e2752312d3451da618924d3c0f106dd063e3ec839f00661a4404e86d5236607c408d806b134e145c0c754a197ce21945f7549f873e163c3f9858d253e4b342415499a59a0db2953c069254d52462c7806aa91f2d6c3dc8b5ca91b037c2e45483938e281aa3ec10d0081464e381879d2325503e372871a91df0c44594435789ae0d5c47753db81ce4f6a29ac86912de14d22adc55b09fd06de0db940ea8f702f47995473969250d461c546b87d60c441e651178dce445aa11c393073a2bca81cc2412071507609381069843135c3718df3221e26044c288fb047a33644ec8c2f13da299418f880b04c613f427f84a718421622a07c1ad026514d627e84ff0a6a16227f7cbb909ae1b8c5558a5f1c2e26dc4de8c4519b223ec4f5880b073a2c440f98d39174e35844ec8df31bc20c7418f80f1036e3fba9afcbed17ea1b8c5c98bff15562bbc22c935f16964b441c382431622011c40589eb13ca347c6228c1d04e209cc984925526da3ae4152856708664eaa8eccb9117d62fcc3dc8bb71c2e31144f589bd11f626dc66c8bfd0dc62a9c52d880b073a2c3c0f98d39174a1d6c2cb868b1be647644a04fef9fde051aa06cb6317d651ac5a49435137e0e1c12188931d714ffe3458844a3b30c740788147063e3fbe05d81050b6a22ac2538daa98632d845f88be9168e0c5c7028243086a26fc449835906c20dd41c280f1161a07cc618814f0bee4ffa69cc64b23b1312e380816e8c4b312c3128bfd17e62cb41c9880b17d61ee45c889eb188a218c70b84cd176e1a4401985ed0bce03c42f78d388c4b211c3128be917e22e3c5958b610b8617f43dc831107d617242f78b0d01762ed41c88e1718e60cca769c6291da64d143258fef17fe2d946008b2f28e20fac01984c89fdf189452d8aa715d62fac5fe8b6317e62e445968ba506221ee437183931b7a279c4f589e519b225046228cc71fbe166c2cb8863261241346d58bb709aa405c60a8033108a06dc69c4625908e2fa45f88b8f16562d845d187b907d60c447f788b3136e189470b84cd176a1a4401985ed161a03c402393d381960e440984fef9a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f488a8317136e311425884a911aa351468285a3002618fc1f745d1875a2e4c7728b11008e17444db89bd1a8a341447b91fd09fe085c35889750685174643e8237190a45dc874417196ca2e4c6f685f1253613340b88a951caa2cbc66691f3169505c66a68d0f16fa53545a5400f8882544c220932318161ee439b80330ea611046fe94250efe37b4902946310922eaca3093cf136e26fc62284a51a8a270c4498a0723fa382c62c821726ee140c1d68a0127b6003c9388b3d086a0c5c91c85d11089003e772800f0ca6189c6e38171038e348a902cc6325361334a8985f10efe1ee471984a514ce171c0598849240a212c5b74dfd888237f4a8acbcd17da3b864248bea9bfb1104605844100661d4c6f687371dc22d8c6008bf3174a2e449d98dfd266e4aae8fc8bb69bfb2e945c88be1096630046fe8b492a1e3d545874dfd97aa2f845c88ba518020e9c7aa8b0f1bfa2cb418892aa9bfb12cc56e821718de26a44d88cc718e223dc4328f73046e1ab46fe90e89dc300cc3a984411dc250969bc8be29dc31104a85873700661d4c22090d729fa37b425994251dc2544e4248bceaa1f011c21a8385227d3b86259877f0f722a3490b89a9136200f426684d509a231c462b88f70bce219462c8775109217e41028a4316ae3b84581542580661d4c39b8b65152a2a445eb89b1187e18f467589fd0b7220c405d83dd07d6509459750d7a9fa435ca85cb93264721245c250d79bda435c5f18bad26824c8c8fc50d78966542ca878bb1179e435ca88c67d1865543e3bf87b9279e54364248baaaa174c9c6718a90a9fb2e642b6c849174d110601984410c9617ec36785c30fda0d8a220c4410ada53de5f68beb219f212c5b9456d80661d4c2208ded0e6e182c2b694f70bea343c72a881306ea540c8678b6317222f845bd8b2d06220f7c6f854f78d5237b4a8194fd176e30045f98a5b15d62e445f0859709ae4ecc2598e330e361e043c189b719b253dc66154fda6a653f49e1550990962dc2a7ed50329fa2fd490e8bb0a9fb53f4a83cb6b10962ee2a7ec4b3151a26c447b8ded09ae13dc2c194fcaa072e949b8cb6923cf212c5d3456d80661d4c6f68737095a48c4266856d23ce2d8c5c88b7b29aa2d228f3d1e726a72e4c9a7c84b16cd479e9e18ded23ce12cc88a51e796ba2d0ca6a8b74a22b1dfc5468e3313521ee46388a7c8adb2da45a88b7f29aa2cda256d1e726a5110601987530e6e12b4220856d16b62f645f28b9d175e2e245f5877f0bea45142598ccd164a4dc45a0456d888200cc25686a90ea61cdc2b6934f074e33341b585f51a7a350c11b8bb717622e54a8284b3222a48029a7c44100661d4c256873726a617d48a292311a92204c71e84cd01e20dd4a83934f18022fcc5d28b49295e2cb29a7ce3d2a0e4f94a81934f17162e4c59a94af1631541e6f68be3167e2d649a084351c8d4d3e259934eaa0726a44d98c71183a245c8e88a7d1dfa29b29f2cb51173e2cdc5cd8b1b0efe47ca9a9cb81176e2ec45ca8bad2a0a12cc9a9911580ae2a322b6c44100661d4c25686a91bda1cdc2b68ccd0bea180469e8d4317722d4c5db8bb114762a1c5ca95052a122bfc259877f0aaa2a347199225135226c426889c518e223dc62c904d1dc33dcc97e8d6d8a5a25a42c4456d806612b43a98737259e54242fa8f552462352427681cb0997007408f444180661d4c2568ded0e6e173426584412a122d6c5ec8be5173a2e245f594f50b1a12cc3bf8597074e2a348778d8713620c4405d8ceb164a0d1466184710c521b52256c64b0bf63b742e28d4d0b86407c2b644418b9a00cc3a987370996479ca848ccd0c0212b46008bf3174a2e445f08b0f2766385c22091bc895b00cc66686010b1a155421187531bda1cdca818d6d146629fc5618b8b17262dfc5a78b8715f61dfc2cb84ad27ca2714502831f063a31643ba884504fa1a2c44a910710ce12447194d6d999a0e9c3a98ded0e6e135c6b6859707f626dc4de88fb0bb203c48d9836f0036083c88a8ee128632d647688b229dc337b4a7e4d6d973e53eca8380571c2d132e6f68ee116b62f645f28b9d17122faca7a84b30efe165c1d390ef1b0e0c4405d836d06d62c946b684ca9dc337b48f383a71dc22d8c6008bf3174a2e449d98e170b2e135c4db91d91da203c46918b2c9dc30e9c6f68ee117162e4c5bf8b4f170e165c9f2831106da0dac58c943f23fe47b487cc40f21f14f963bf83a711ae27644d489b723fa382c4328217163208dca1f93e49dc30e9c6f684d728620fec4db89bd1a8a23eca8385971dc21762a83c3a7173e2e6c8fe8217292a50fc56e543189ae37b4a7d85971dc247668ec910ea3cf37b48cf8d952a0e479ca1a83fb136e31146a294312872165c259950b11a950e6a1c8b50a9ef53dc2da55099bda54245d78b81176e2ec45ca8bad2a0a1dfc25986f7135231c49a984490896277aa84c4231bda1734a84919f29e95426224844b259a496c9018017002a006455a89dd132225c44ce83110b2e12cc3bf90eea33f17346f68d952a0e479c1fd9509136e2d8c5d2919f1691479e5c58b7f169e2cd42cb91e71c0954261fd89b7137e31144498a07108a54242cb921d1282542e59f831716b154265a88b3724460c5c1b085d18ba22352a83d4fb29fe523c3dc859709ae53b45a155059772) (ReplayFast.packedGroup 6 0x2dd42cb874306221b8c520c7b92a4511b6236884b16c911b68f3859708da554c9f083112126243446b86e314822fd24cfd0fb2a0e267c867523d90962fb24cfce3d1022203c1ba8601103e267c5a68b6915f22d9c5998b1708da54724cfce3d247a2d445b28b151662267c57b523d88da479c91e937190962d2a91ec5972aa6331448d8d4113b2424c5934dad857a1ffa2e8c22b18b915b62b68dad0ba22e945b190fb17f22edc5f08beb17223f7418b83111692027c5964fdd8b2e1b6c7ee516d875e20522e8c5d10ada36b62fa955c8ba317445ee85d11b5a2f9a6f1c6011e0136b66d690fb194e1b6c2b68dad0ba243ec6f18817076250aa6f1c6db0c0250aa6d6c5d12715331618b83811bc517462b690fb2a960dd49b885d1074e0eb41d88cd31c7a33145ac8b3f175a2c8c5828b8701fa0fac6d64cc59c7a524cab0832f8db60cbc5c0953916390cbe36d8c9d0b2e235c4a09555135224344a98981136e4f9425a832f14da2b6c4418cc5247a4c348158b188ba315b487d8cd32a964dc42e883a3075245b45ac9561a6c62c5457b8f8f169d45b6aa585d107520e8c9b8916d2abf2f64a49cbaf164a2c1c2cb8f8f171145b69e1954b0ba20e8c1d4937106ea45b458b93e190962cba2e8d54b26e20dd42e88b5b16b24d8c5a68b310db64f841d78b151c7a524c5a753e1969a4f845a945d18ba2433e8678bec8ba355742b686010d5217429f2c5970db6250448d89b7187a48f459a5371973a4dc41d383ad103e4f92aaed0fb101d556e1f583110e7a47bcaaa955b1772371c69e555b8db6165caacc8d72aaf243481b51ef8e7a2dfc5ca91ef174d396640b85f50c021aa472c85d1aaae1b6c39e90150ba22dfc69e8afb166a165c18b9103886a03f41c291029cb32e745ec8b4117122fb43a4843509663962aabcb9b1a862cfc5828b8717c6165c21a912189ae448280acd6117262ee45888b4b09ae4052aaac6db15f62bfc2cb8fdd9fba48f28b6c31108da55545b58af922da2d9aaaac6db0622554c0658333121a235c4258d60aaa7212c58855518b2e050aaa7cc731071553610b8c6eaa930c5c88089b48adb15b46054143862e250448d8142a62b0b0c035456daa92552c1ba83a7076254542b68bd517962d5c5eb8b21167a49c450984351a123ae22b6ce3d0ad948f62cb86db11aa30fc259873b26e64c5437b87b72479552e87d8810aa9343ec65b4191816a064407555478e7a47f2620c80518820d12aa2c81f16b9550e36d9541896654b2a88cb4b166a2ce4a888b3eaa7f2f2c5cc8bd716422f3c59e953d8e7a52baa9cc3eb1be115b6677856d2a7254ee4248b64aa732124a9b937717c63f6c5c9553787d64dda2b6c56d174905c65e58b57170a1b6c0b85535985e140290acb2516362c8c58e9215163143ee40d90faaa67046c8d95531965e2e4c3598b10aa5f3c24952552da12e16c2a95cb572a5321445a6552797c654965b88851179552a65978b931ac2390aa30cba726d72e644288b68a1f7003c87d8be6a26b0de41c88af4a1f743ec89a8033001e1cdc9b58e3d295248c42fa881f099a204c1ba8b5f17f62d145f79427086a1b8c723536ba26a00cc00793690bea33349c551358066518462591352a2e4daa89ac00f17f243ec019804b001e4da4a929135271618040f983b10a9202248ed5525801e43ec9b480331efa44d65948b5f17662e845c691351615548e7ee83faaa3b03f46d655198622481a87dc0332a3a003c87d8c4b2a31547601990fb001e5472a90c0870896547e12a90e8aa3b207c3d7951b86c654669b495178c9617ec2e154cb89ae165c890c24322ed43eea6590faa213442438d50fb903e00cca30800f0e6e44846ca942716be2fbc37190faa2432fec890942707462ecc5f79361171a3c2470b89bd11f617640788f7d013a46ca890cbb326c24ccc89054eda89a27e2a67c4b31725532e0078033295245149c554a9801e4da2a3cc2bd057e0d22a30c00f0ead50ae5af8bb326c23c245858b451b52533c4c04cb5896632d287dcb45299e43ea9edc0152995371610b8dc4801f207c00753cf97da48164248bcc9cb32d6c18b8baf160e0e1407e91331cb147ee26b80470722449c4d488e5121a254c70582711e42368427f853923f5461e07283af0bfe461a8f9cf3f136d44d618891349b8f1b6c6e391ef89ae487451b8ac715062c6c57e83911426244c4868c45224e20f49b945d18ba21b6c26b921d166e488c57e831724aa0e146238da6a2ef36a407e838529522622896cb6b163a0e2c1888df0a22b212c5b45015862e44b272ac8fb11b537f602583b103e618040a786d723b6072ca3c4dc7972a2bfc58e831107d625d61c88df08c7f088c46b89a918dd17465ca8b3915fe1106259950e80ef12cc1a283430176085c03b417197562e6459e84d70b2e53b2007c4412a2a37f422080330ea637b439b800f16c630045f98a5b154e2bac5c88be117aa4ecc0b89337176e50ac26b83fb1dca415444b8c45161e24344a980f1140e011c42284fd202a108c80b84b11a4640ac5964171980217c4631929b102603c4266837510c626fc4498efd16920e9c605400f9bfa110401987531bda1cdca12800f17262d945fa8a9517ae05c45dc84d7181618fc7728b110ba247bc59745d1874e28042e8463f89ae2bbc5558a5f1696)) (q (ReplayFast.packedGroup 6 0xdb4078874323b1320e5b2881b14432d344258b62821b206c1888fe72a161a4c34a867306424d4c8b6810d2ade2eda086c3210d2a1a4c339935322da0c440868bb30b2e236c47d948917190436190935322da0c44077810d0e6e1d4c510832f175928861f58311064228845dc8dc7170128862cb921f11ae555c57d410d87d60c44086832f17722bfc5d68fff103e2ce4a82843519062b22197c59711b638c447d84d729923e0c57d8fff01fa2cd2086c3110d520c84377955b102e0dd41d3832e81df07cc1d886010096476c0a8814f021a48340778307089228828b6cb95174a558c5d0916d17420c1cac191eea2db2e6c7ff8753103e378c8b6558383e60ec43008489009611248ed5353aa064d4cac0cbb92aff2dac4258bb6a6a7165c9a98b7b180210ac7688a03108a55f640f93b2a6a7165c18888db11f652249a9557ba5a655e642589daaaef2dc48498b04aa17542c40d95150dc6206c40f8bf32a27544c5fa54819ffe207ca4055759bde3a82a40cbf307d65202ab9c7fd1ca7394c3fb550baa163b865e68bed10363b82a85cfe71036542c2b6c56d16c5542e40d86732ae2559c188956f0b2e0c4471884d72a1555c640d94fd174955be95284d7172155b66c78b10aacf2ee45d58849176d55965888daf1695558e00a80192ac5394672889f09323005400c80171321558e00b89dcaa73206c60554f3aa722ee2a0ac851162144b65c083df22593cc617c8f309fcf11b45f48fe7103611b45fe8bf7103e558cab2846d17462d841888bb50b2e25044c0880711fe235c48689732ace2f7c5f48aa315ce295c5f88bff282a55b458681f30daa2e3ca79858d09ae52248c785d910821a2c231946b02a602ac13f827d0c4e2254291848d10cd55b61f5956b862240daa0ad5632aca11b45d18bb521f60c8431486510fb2363c3d88309161a3a8c3fb81f30fbe505417a84a5090e0b0c388556788da2d8487d9566aad3271c46a556786222fa45fb8ba3176a3f745c75565903611b492c442988524f727f3c6e31fcd558e236937caa6703342d940138e7a004a1abc73f06ad487e39d921ea1ef0c3c87b5373803654ca935c41124d54a8639d9372a3f716649504d1b880e346a89fc74923f540d639d913e9ddf1efc77740c39f86030a009d03500252bc61c88af0869f1cf41a74dfd9bfa378a9d5c09527554fae1c593eaa6eb19349ba5273848649ca8d5c743235530c639e8c30a44301a491053098dc64c226ecc30f1bb122663738898aac31ea4855543d862250f2a23c5ef288d4e7639c880a829717dc0a5501987264062556c25115594e161de939c980b0c846024c79873e31e28b3c57b270914be2979166a35317048d44945893e25128b8c2c722e155760d3815eaab30294a2e5555970a21445b3545fa8be2d02aa9cb9516d22bf46628b36aa9f2f745948b0b0d662e32a98d53117c554fea9f8bccaa971ffc7518590aa732dac4288baaaa3b2c84a83cb1710a22cba236c81b08d9532e19994ad121951cea56890d212539ce7398b9488db43ec2368cd321f6203caa58c0b074e11b41d883ad08b20dd42e6939baa2a38f440f939b18022d245f98b910e8651cca2bcc471c094e6ea8a8e3d26ee53f49cd83eb0ad94e6e9bb939b10922c0c69e8bcf167a40dc37187b90e86553a9cdcbd715562bbc5888b9317ea2d2c9cd80cb0dc6090c3a1804712262bc48c18d1f185e311410f80f904e6116c98493aa923b247477e542b8e862e329f2c9b516794f8e13f8da2a32b2d445ce8b95174e2bf459b943916fe488c07e84d7247245dc48f880128ad30362d18c0c8a4b08ac8ca446da1f611b465b8524a02b1534384452588da43ec653846d21f6182c71e85250d52378c80a8b6314b62bac5d28bb7165a2d24587837b01fa3004a1a8efd21ee246c1f383e919b2363ca25853b0c8d45b68b68ba6a02b43ec6f18e3d103e40545ca8b5316722c745dc8aff086a0fac065837b0666243460e8e44a02b43ec6f18e3d202a2d6c9b18b1516622d7457b89d906f603f448d93e18486017280ad0fb1bc6405471e916d27c22c945a08b0707d610d487b53e1a1f6378c80a916d0b2e38f49f08b13164e2bcc4ec80fd1302176426b8b18a7c3165c87d8de307d64f8457a8b430dc655629f0c3eb0b2e43ec6f1843521ee2c2437189d9136e515457d50f781960dec87b516d9c7a2e7451b8ac715062c6c59b9439173e53ec57e83eb1d420dec48d88771a82249c4ec8a0521ba31dca3585a1108a07fc13e86890d16305a80ad01516c914962928c01103e2fac5f986e325e1149640f93cf0a4a15b6a9d8b568a4b14945d588491771149687d856d08da38f4a7e85970a4a45b48f3c3b1102145b64249377167a2f3c581843513b2284648d8ea08a4b2f5c5978bf50c7a0fac371952d11ae12944fa8a11106111b687d8c0b08da2e945db85970a4a2dec5db8beb013e267c867cb9116921174587452588da2dec5b18b2d07be0c445d28bb70b2e2fac60590fb219e14945879037103e24345f986e311ad433e2368bb717d6207c5f986e329ad11b6605846d21f6027c4cf93e31533027c9a48a99219e2dcc5b48b6b16662be4a658b66a19f027c4259348a02b2fb45fa86e32029267e300916c8a4b1804292446d981643ec4cf8ecb103e541c867846d169a2da45b38b1716fa) (ReplayFast.packedGroup 6 0x3a8458855899652561e5d093612b0b2f745858f8f1719560e27492309b4f369c5ca556d974e55b45dc55818d8e203aab7c6dd2ac701dc5c64c5598d634bc62a872e8087010c0228732aaaf2b24581552f8032005ca9754ff9f362e2aa54cb23061e2cfa972cba717262cbc5888f8f17c528769728a1ca4b71b74a544c6b8e66457c39649a58af215d439646c38e5e15f4399451b875e31aa256d28f090911b6a7f8b8881df017c0778691104611b2086c6e30ee903be02f88090d86208c086846d134a03bc33986930d2a0eb456684ad16a62d6c5a88b65169e496c5ac873b0db6146ca4791f8aa7f163434987fd061211dc3ec86d4a95f3274a578b86aa732eb45c38bd928aa2cfa528ca5117b552be3a18bd8a7372dcc58b8b75295e2cca7ebc98b27b6277c4c895631fae2ad28edd21d16d1465600f8f2a8d87017c4048823021a11b44d286930d2a03bc361805f101204344d2846d0d2a19cc8ed9353232a207c5d9859726610c0e18194a2a3b70ec40f986010096476a197c3b103e60cba978c34500d6433e0cb848a95930c3c5644cef976e433c5f54171845a0d2202fc81f02e2208c236869d0d3654e467b881b1eaa4e6c9788cef196e1cdcab8956f059653f4a9f8b6517da2f5c52f8aab15de2d2c5f18a9516222e4c31e8243008e0e146bb84b3069e166c2ce805f206a086c4aa843310ce116c44a553f90922d5c5e68b3d16062e142208bca99df33bcaab953ea5e354e467b81711eaa208c236869d0d360e9c666921f0bc24bc29cdc1712a7233dc7aa881b104611642e68fff0ea62b34408880f06ea4e6aab8d56324b6264486c92d31316261c22093daaadf2e945f58c0116c62d245f08b9108822c3aab3cb5f07d62ca290fc3070892487aaadd4fb1739555e9bb94fd10922d2c1879530aa9f293c54d8adf185955165238a9315ae30b2a97c045008217b2a8acb2d16920c3c5968b49161e542e1bd887aa47b04541d4923d1e454f965ab93e516dd535e5f58be10db6535aa81c7ff0fea0ba418554f7979a1d0c9bd4cef974a2c3c6778b2d17c22e44a7ac8051f1d53663bf8b26a9af1cec63754818f621c22a07c3af07894f0e5b28ba717ae2cbc1889530831f063c2f64da5968a2ca41bbc3771b494df602380cb23054d4ea158be6a5e32a741b752abaa9e2f4291ecd2f06dd48ce020804306dd487e2448483033207da8dad0971b19467e36d873b00ed45ce1d88602a1af0c6c43346b78b2e1ada82bc065045a28527eac3af1dc3465c8cc8345045a03840354e598e1e0d8c38541719012208c0b84dc789b2503a696c7532051320e1c58b3724460c3c8a64a99807a00e401d910e8e2f4fdc46c44ad88da1a5434986c30ce612b45f38bb3168a0c5c5d094d92a5d12b640d846d0d2a1a4c36183ad095a261c5f5851b29ea1cdc72c44ad88da1a5434986c3103612b454c46c3875a3334966836b0d8646d48b944ad88da1a4c40d83ad0d2a1c5c5d689df17021cec256851b860e1f44919848b253e146c742471788da206c33985971906371ca448981131222a466c8893140a34b47708317086a250442286db0dca1b9c38b87c30f8a2b5c54992391edf040c0808c169dc32d2490f8b3e9b8f206c1d6846d0d261a5459a8b91132210d472c83070e6e467c919851b253e122a641cbe317262d2c572c6db29012a661d69563060e2a6466692cd0d86122254ccb9b16fe1cec5d38b952872467c8ca804b24660cbe30091da81df2a6459489a50dde2c6c58e8b2508da1a4c34a86731ffe03bc40f8e3d164e1b8c1974a9988da19cc5918b1b163a2c9440d8b2d243e2c624d2c9a5190529d61bf914c934b29d44d2881b29ee2b94371938b0ea6267c40f8a9917e52b969c58753133e027c54c8dc6934b2b945b9923d13492b9653a881b2b022b9436d935295cb3b8423686731ede027c39b881f1faa2b9482b4fd598022f8c90f8b929edf165c7b78fd516f655245a44fd590962dc490f8b669edf2df4aa48b4a9dc3206ca814a75965e3f54430c84b162d05c69be881b2a2a54e4430817110361b8c7b78cf710c254e40b893c30db62b34a12456d81fa29d20b8cee1278633dc40d856d103611b4339957102e23ffc6538737103e435c6008b9127664aaa0b8c81b2ace206c9788acd2ae2165c236867302e218f4a8883171c62135c4248b92a5e34bc460054b5936e4952a40c31725094f0e40d937716594d4e9e18be0a3df36bc6f78cc4a3b3228c0674fe78efa1fda6e3d4d7176d21867f3810d17462fa45b0950b0d2a1a4c803803310c2371c36d86e317be2fc45fb916d860e1e4c3e887f69b8f2ed45f486730b2e3b444c09489171d2186a5a810d9fce542c086886116b61b8caa248618d261a543398dc7103645b45f583eb17ce261c5d78b9d0ce60c840778307160e21845a083a71ffe11246f69233091145b640d880306421b6c371916d23de2fe41f58bb3171a52244c08d41009640dc58581f3076247628f7c32101de52045f08bad170e2c141f594891302350481b51d98c023b8c8ed4dc7903653dc371900d103e2fcc4258b74821b3f9ca8586930d2a04345f68dc7134a2e745d7859716b60c4446b890d06420fac5f380ef206e2c1a6e3cb7310962692086cfe72a161a4c34a8673021a320c5a8925b26c62d4c1908b4f09ae4a9471e83a70892))) (q (q (ReplayFast.packedGroup 6 0x1cae5ac8b4f16ba107e36e84b30e92361a133c77d003644446dd83dd058e107c1de8823198255fc1338b91161e2d245d28d530e55099e4258af916662db45b486350d02099c4184cc197263004a678ba717ea3aac5f18749150a18d44d88ceb25fd1cae5f0874901fa12cc899835e80871d44021801f0456203c39585fb18b91cae3a8804304563dc43d08cb71815119e3e992c6856b5884735404380861d4465b809f101e1cac24e87090f420ad42fd8c0a856b010c3a8809f0e56204424e870d0e121ec43d0877d06760cfc69684e5094213341ba880f1a9621c482b8cb70c063dac39787d50fc657b40f282b5104a058c0d1862919822e4c6008b7d16962ee46b08b11008e36a407e89811312341445d883108ce04ca660ccc12ba10ad632882b4aba32f1c731c84b16d933063db860b104a058c73184232afe1a042cf8cc09ed7010c3a8809f0e5621c44078d4b0c06204424e870d0e121ec43d0877d06760cfc10b84cd06ea32dc11b82531a3a1b1c36681a302a65744411965b2afe3dac59d8b9716da2c04b10842f22ed3dae340859f0baa26044c4892f11261864b2e8f6b166e18d45a44f6b885e0d7c4258f6aacbb2dec31a8b68acb72e4c6008b7d17922d2c5d38bb91ac22c4402386351b5226044c28d051a3e20c4232826aaba34b045a58bb91ac22c447db9176a58355fc960957396664b0e4258b48a5834b0c4258af9169a2da49c292c0a5872c3c5d2942f2583165c8bb514195ee2d4c9b191769e4f4e1475c40438ea2010c04f872b256213ac68e82530d853476ac88d1c8e574504af24119abca1f4cae840438ea2010c50b92c1023200548af959119a655ca203c40707b504663a88a1720ae32dc043811906161cac49b93e91e4e4b0a960c75100861cbc39987d52582046449b93e90f62596a9f4c16127d124de34c8936acb71d4450b9057196e3c9ca815659a2b24bee57681348e570464395825325f6073c691517f8b7e45fab2bd0cd1aba02249325655967a19e459d564f8bd6179c0e6964eaca35944932565390a22cca7e3c5f12ca536967e38da516ed43362f890ccaca75934b2990cda19a318ab29c5f12c9e594604481cd1aba4a6ab27d265023e171400e8667098959362e392e901660074a36cc6328da17aa75ac5ff1d69592e8e28bc8a7c32d2c9f08becac9308b4035564785d2552c41d8811057a11e41855645a3de2d2ab21c01f2c83083c77d563f90322fd440e8b650b4a169c4028801124e35145778aab14be1bec37b87810f06088c10d8023165e3b7c6a68d0f16fa3edc1f183ceac7b085c19c563b89a2135460b5639861e26a44d98c1d11d2245c02e827102520cd2b1bcb9b177a18ac5e556358c5e2f1c5ea862b174958ce1be830f0e8a455ab18c6eb128158be7a68894aac7558c3549368aac7558c77b562d817627e2ab1cbfb0d524da436e83a90b3e1bbc64f940108264d1cab18ba0ac5720745af4dc59b8a16d2b14c4c309d616fc88d5627894258964d28522ac472e9c6b085b4ac4316642cb8ba8ac3f0074092561d872a0c5405e8334ac3715cc2bf86d6ac33029c0c38c24ac2f0eb475b527981ce0ebc2ff927902a10ba6b0a808b05d23c9c3fa56159d463c9c3ff56138b322f22b08c5e9022654bab07cdcf17f55836162806aac170e341f8863512f5582627c8733099a36a299dd33b17f5581e0d581a906b5533e5d394cf17c55816aea8ba2ac072ccc5b88af9062e57aab00c6dd196957fe16082c7090d57f6116870aabef1df4afb8e4eabf71e143c38888933b006400a8017133957e63b483ccabef08ac38555f5842e34eaaf9c6dd16e157c63a0880aabdf1cdc39855ed80325682af5cb6b16ea30f436e9100945b2e545a88b371ce628b4aa955e991f61762af3c7a50ff157963a6872cabc74f945e6552f802a54baaf0c21304a5577e1218272abb322246cb88672bb2040416d55dd984e219c6cb88c104f60f9c0af83d2abb72dd437195ca856f0adc14a5175807a00e48ba8a86abb32244613810100c1575e5fb8bdd0e8a2e32aeacb8f09662f7a60ccb9918322f2a3e4c9d30f910f861f08c2aaba71b7471855d18e9e31aaae7c0391c5557362418489251e4a7c163819908413cb61ee8f2cab972d34a568b16ab931d145ec512da25a2c72ae3c6dd1b6d57165e68b99170a52245d555c386121fda644cc89273904fe243813f0905570683b8ab29ab352fc5ac4c0797c235645f54c05980a301c59555bf84561c3aab3d56717f156f65f986dd17c10b8e17186a09aaf2e445db8d5717c113d65d592a11795063e26684f5031d56ee5b98b2527ba2d6aadcc2290e1556de39c873f170d51565f28bb128aa2e2aadac70106c556ce5f88bdf0efe2ff2ad8c36310361eba9d6c4a10e590a6614c93aca3e71b6c1879255044647caad7c6db2b593ad606c85c684cf27ec68288a904ce3ad2ad6d5a3100a1172ad5c3172b4556a65b98af916d62d9cad18b32ab4f4a045ad55a5ab46135c4008da8ab47135c121838501fa2ae492a55a189d631aaacfcc5d1e5608bc03484c2a56b4ad44fc559d96be3ae45a241f9a97207e28b9d173102135966b28016ab372e9c35b8bb8ab33358497255978efa3dc2acacb7b085e2d22ac9c57b0afe1cb2ac8c2e905ca1cbaac7c6c1101d563617582ef0e5d562e5dc8b2f1696) (ReplayFast.packedGroup 6 0x1b3c36b819b03e9450632f8fbd1cbe20ea84bc5090f761dca626c747101631348fe50458cfa2d2a818d5b52a2d3dae2fd8fac9d0b01943364e6f84fa0f321f0c3e307c139ae66d82309b7f2d8c4118bc69b7736fc4c04cdb849e472c1b549a5a75a26948ef42678ea2027c13343e593f202cc95a42678c52099c66d83e49b4f007c77d4d21803e12748a14cdb80861d4465b8dcf0ac6106419e88351c12540c2a385c88ac720ec3d48a350f4e039c2e48563003e1312133c751196e099c1f2881b19b62da44288ba699b718ac660cbc9196b21445b642678246010c5e58b99167a2b4c521875104ce0f942e6940f103631fc40e881916062eec69e8b57179e166431986371832011c3a483170dba3ac446d878311ee1ab602c896f1449125e13383e518fe373c1ba8043103a206c3a8940f0b9a048c65b86ad092e2c0c59e8b9917962eec69e8b57183216640238749062e28b4a9689790dba30bc5e791e109f91ab657c8b7116662da45b68b4d16ce166418b84b3196a54b47b286dd16e9125ea0a946103ba21445558aef17c62f2467e8b93299e166402385b112e625e44be8901187e30bc45d8f7309fa04d47e886ad0b0e133405f86171eca125c5fa8023234532d62668b67008e1d242598cda945b2e6460c85b08e572dbc59e91ef16ad119e4288b4a88a32c44581885115f10f963a88cb70246302a133c75110e2048c3a88603101d048e0218751196e267c669809f101e20442fd837504ce007400f9143099a0f94091881d103620647db82b51cd628b43be87a9106a158c05d841f0e561ed422894cf16962fd45f19623062e1b7484b4451a286133434084671152281442287b70e5e08dc12984510b0634723dacbad16722e047ca87491969119e340902c88a326144c48c2f112657b459f8b3515ea1d242598e6e82471d44669809f04ce007c8a184cd101e17ec4cf8cb702461f343978237103e208415a8fb725822d2c5dc91771621048e3a88cd3013e203c2fd804302462d2c7b583bd10463302091c0430ea2203c2fd881106ea027c669899f196e1ed441192c302460d9488a93631f6e119a091c751101e17ec65b809f04ce007c8a184cd0f6a208c4cf8cd3145a010c818845107ca1394250801d024620441ba8d210faa474c00c966302a605946d383dd1b7534867db9143099a1cbc11b846722811ed63a88cd3013e010c40785fb04ce007c8a184cd10220dd44cf8cb7056a40c469080430ea2267c669809f101e17ec133801f228613341f2848d003a1aa465b92c3208a1edc39782532b223a143fb87b522220b1c6dd5045856a40c49cb90451a862dc45de91e9085e4e12822d34f208a2604abf91e99b5240b43408b00a08b12cc6a28cd91452299497f86430c6a2a2c567966100461bf2818cb91161e2d245d28bb717c2596c0238da914d31d2481884fc87cb099c3a8809f003e450c27284cd133e334c00e812310220dd440785fb0d52010c65b821706760cfc1189479058a1fdc3ff87b70faa1f342c1958f0d8e1b3400c883b07ca0ef441182b51982474c5348b91161e2d245d28bb717c2596c07e904494d30ad48f4939714d2350c5b88b05177a1a042178cbf1b514e5e5b4842f272d29a6a208ba9170629a49cc50458e924112a20c635269e12cc98cc7491b8147a659b8b3f166a2cec3a491e8a3a756f4690cd21167e1b745a14d219006474c4258d20a3a751fc21795f299832a546604d2195f257ac5b843e588a23edc0e8815307ca2004ade8a2d25863daca20846790964c621f2cfb708ce34848e983e51ed5474e59991d316910f96a20931907ca2c3caa88bb6a8832d645a78b5326c6500c9ccc749096641121f2c3e5263134869618da71ed5119e5b48ba5166e2e9c5a883e51b4d099e3a88cd3196e119c1338d210ea2027c65b8cd32286119e27592b10116119a133c751013e099c8a15397966e2e545d38e73172e46bc9c2ccbd22654c665b585972c050ad615a962117293dae5c994cf1ac22fd45b28be3152a1d2418b93189b4f369c48d957f1442554c73483170b2e4e5a6d3c9271cd25992133c7511eca20441ba880f0bf6027c669899f196e006c091872d0e661edc3e9915f046e084c1338e6b1b4e1a5441184511ed60d241ee93992c4a598c0a994c11f6f3edc9c29440a9835304961cb3325862d2aa60d5ed1236249ca60966594422d92b31c6950c4e1b240e855f79c9e2d22af6ceb928060d7a7b5c19101d6065c0e84da780861d4440785fb196e267c408801b1cd6334c04f8375104a3dac05d819101d6101c2118da72cc22a548998a05127e21dcafb95ec952b2a546005133a2662112b30cbbd178e1dfc5e055f7ac4216d42d9965b2bee18d41af95d194d22ea26d3c825077a3304ae89133108a281449f88771b4e57b4b2fd1590b6a596e5c884b317c157b659b8e7306bd369e40296211b4d57465d482b5083d44ce340957e883f2ef45cb8bc1083e2e0a7b5c3490d4a10147554e6b9cd60d2420c8e091d57163ca814e6b867a354e075819f1075099e3db875110220dd440785fb013e334c4cf8043196e1df43f18267103a206c51a87a71c1219940f283490daa02ec3398d5316fa2d2c5dc8d61162247bc5b24d539aa62da459b8b9515fa2d4418b82b51bed354eb10872b270a211450288771e4e2cfc5a1841f1669)) (q (ReplayFast.packedGroup 6 0x3bc59d8b4b1026166440e881916622d0c3dc89d5102620645a1880f103a2d2c1ba8737156e29cc1d6843f16663edc57a80470bce17ac3398699023e21140508a05135a22d46378dd31fa2008a4ebc863136e26f476888f7162613f421f804715e927565898f8f02323c6a4cec681274126461d6881692e30f7c4f88970930f2db44f88bbc92e355dc5cd48e18fce5602074c87711b21b6c6ac40638a9e170a022c4b315f500d61d1834480432fb400cc8511799005e9698015806a401c00b8019002a211c426884f13aa43b44ed8063156a0e4c010899d008a25c43a382230dba202c4f38d450df61be4252877d132231bc4ee865f107617242e184170bfa03a2022c8e1130e005c00c8015008a28743a691f0804323844c38019002e00540108e18926b0cd41988187055e24d2010c7cd0041259e023853491c300d480388e113b6213c969493b84864c7a470c0170032005449d89d5143600d48038741002a006400b893b13aa018c55a83931016279460e8cc713d631144f392d3241a2a744ef89d71032267437188631da2238496987b9108a173c4b3493b92764b4a4efc387048627fa1abc44306e501264f28c1d04860e1c4f58c450e821c74401835d06b206d43728721209a13e468f835701fa04048838c27009240e24c5ccd91f41259e339952f13bd2586315859919c100b698580cb005924ee01a8847200d223e188859f02b603dc05e90dd111e245208cc3112525023668a8720807f207cad84035802e005400c802113222584568898b0bfe005400b801928fe277c0228a5927b604644c384d70ea648cc86c803f13b64b4c2178243006a535492a8967137e224c74a8ab5181e13047ea403584861d0c1bf84d70032005c00a893b011a00d440088030dce1b8c372914d133a247c49087931a3e311447d870b0e4217648c782171f4a3dba568c017003200544b0947f15a2277a66fd5ad1002117252cc015002e00644b0947f13be29644c58ad1a5a600fc4ed923321b2006400b801519be275440d8ad10b3e1a048f78a1a99bf4b4c01f957894b325842ff8c7f130e1b6c00a8017003225842ff8a5913be31fc4c384d72466436401f89db25a610bc49c8ab5048649546238e9492c3005c00c801513ba25843a880ef15a2166466f8971130e1b6c91990d9007e276cabd89d5103a55244b349618032005c00a9233008a3dac4b0914301dd3dae01f89db2982005c00c801513ba166466f89710e9248cc7b589d5103a259c7eb8ab50246267cab84fd7a466436418b803f13b60dfc00c8017002a337c4b889dd1f1e0f7c4c58fdb0c0231fc4c34f6b802e006400a89dd0b32337c4b88749007e276c91990d906fe12cc31a85b112f225f461f89171ed62ad411183f122313dae4bc8c2f12e631c400c8017002a337c4b8874913ba12cc01f923321b2048c4cf89871316090c9008f730f6e160c9634cdf802e006400a803f13b648cc86c804502321d4c4c38cdf156a3f5c9018f6b1a5a26743719181133e262cad68cd313bd46064ed885721d93dae00c803f0ea6130c2a3854f1ed53f5e3a987a10e12130c2a38f6b80d2540a66fc01700320054022811901de2b443a989dd007e0c8466f86290c6a27543d0881d10763974261870899bf005c00c801513ba011408c80ef15a2166491990d9130e1d4c66f89d50f42503c18791dd2a59337e00b8019002a2774022811901de2b442cc923321b2261c3a9803f13b60fc47b586e318ba267410b8d2d00fe129466f4f6b807e276c1f8923321b20c3c40389172126215c407898b0c0243b201fc019002e005491990d9007e2ad41d68dcf1ed61d4c4c889711fae277c21f947f25693f5e4c386db0e6e090c9698019002e005426b8d55137a23ec095896101de3b744c595a3100a36a27b5c03f196e2ad201fc32125a6005c00c8f6b2302208c568944113be1a04a3c89df1322005c00c801513ba166491990d9061e0c84022803f0dde12cc7eb832f21da18aca968c330dba261c4ce95518ea23d92a20c991002e006400a92d3230227747b5882315a21664190803f241a51044b88f8f13160ec42fc936ea883005c00c9440a9a3090c1bc830f01fa5694a0acdef00b9460691990d9061e006400b801528fe3b744ef898b1322460487685fb101e31fc3a9898712e21b6cad1518193223b744c58015002e0064a3f89df24664364022867d2302261c3a891429ed748cc86c8379061e0c849698017003200544b38435282a51fc76e89df13163a8407e891b1242350447d91af12c2206c90194d1066602ec7b5884921d9505600b8019002a259ca0a8017003200544ee923321b24b4c21a8379061e0c844c380ef04862b441ac859912363b4436d9478a467006400b80152aa20e9c919555193b64b4caa8881d1096480aaa8d20d153a11541b952858cea4a12a60d0ed10a24b4aa3fc5f114b151e69ed94418ea6567aa0ac017003200540228a9d0ea21ccaa07c6e3103226729d6c0e303de05229ccc5a10dd225029cbc5c70a9a38ea9c2c1a10cdd4b0e2a3854d0da94b062fe8fe8a4c728d40738fbca3d32e9c31e8c00821f044c0878d650081394e68e95910faa394a8f0c5e5039a31aa8efc0c90b65125e6e782670746125a0fcc3af1c363c8c0e081f8a3a73bd48e5d2630e652aa66228aa8a34720141ca8332a2ef) (q (ReplayFast.packedGroup 6 0x2c4402380cb01fa381c0989183116208dcb0454c190362f2435485cd0b5620645fa8b9322e62fb437191c509ae26145fd8c451ffe49545a551738e9e45cc655547f838206fc1b954798c6a2f0a45fc379117d513e39c8918917f0c3c70588bf1871510618b91011d71503e5dd8849179136061f88d80a7ff17fc1d780e502994fa6044808b08a94f6e3158bc8997f2fec2eb9427197d3c467888106997b32f409553a19e162ca206ec0dd01014e06187950aa64f427c7c1531f97da2df45a589b516c94c061d191b3010e072ca8f52e98bf220342f8809d0e9e03bc9b98add2a4246cc040822d0e0a178c25192f125d243a48be8488a5e352e40fb52e988864b34224851f0a224acc4128e0925e1079e2cc91590b62299406480bf03cd4b6e40f81550ef53cd63728f34a5a711c495f47d7a6022ff2126c017049a0a443eb82f6a23b1a6488e52c789ce47862f386970bd647842f352b7a4be4ada949c70b0e1208b4260806aa487039c33085c4a467152c3d9520d858a08c2901d59318d547c65c28679172547765f18bcb0cf22ef28c0cbf917862e841e1d1590c6a0f0a8a1c447002d182630485e8810707ac921848481030204041408591920782041c0850106005a88cd4cf264d43b64108b64a1b3497c36c50c9a51e111c24350718196088c1bc830f10f6335489c43c587620f1265dcf55197540e61bc8df099772d2c5f685cd162240e45d38cbb19723534409875317262cbcb26837517c6011c12184a504460d3a81ccb4b062e2fb45eb85ab00be2f242cc862b20722cbc5668b932a862f8a81cc62b0b320c5c1bd91b521821b8c76c8c00a00f1d448f34fd78c0231fa7eacba30c6a2f127d0c7d50fa6005a7b7c6050da534a669485ec9e2f1a045e34ed5a02e4ffc60a4e7b946212120c0c53b079e0f340c0820b1daa00344338d83111209ec37644999252263c4fd83cf079a185c418820b093214cc1518ede9c33594c59e4d0395fe2e045ca8f8f17592b465a98317167121661d08f22876b039c035407b95a22ccc03d8b17061e2df4838881d1032206c5a68fb716ea2db46818b710dba0ed45b5859f0d02250448d8a031e4e211411b87b70f722dcc39a84cd289d0ed6838881916ea340c5b886dd10362db442c93811c3201ec58b8b33061e2b441da8d41128216645b4865f1f7a02ec0718333146a3c5a1dace1910b217dc838881916ea340c5b886dd10362db49c0881d1f6e2d345be807b162e2b4459988091236280c77e80f10bd217ac33988450f722dcc2738b67076a012cb19814f16d207bc35f8a350b8620ec72e84c49a0741c440c8b7510b24e0440e8fb7169a2df470c807b162e2ccc1878ad11f422dac2fb8e7b12363dbc6818efc9cf71e8440d8b6d10322dd46a08fd516e627642cc8b690cbe3ef473d883a9fab350466c87a110362db43a68f710e12085c2528331066a0f7405d883b1f7a18a48208b689f431e8440d8b6d10322dd45be8b33061e2afc53d8a2f0b3e1a047b78d41125e3cdc4ec894116e61bac7b8821706620f741f3883b0c52185c30c85071dbd3dbe5be8b331236280c7938845046e1edc3dc924f16e53dae4ec8f1b93ce57c274ac4ed1aba00749744e1996ce2be45998ad120e221649c0881d169a2df403d8b17061e3edc40d8b6d1c322dac78d8efd01ea3c9c8bc881916ea213453d8a2f0e96202c4f389ed1a823cdc69b8da11d2a07f443388cd03c23dac83c8b689ed73ef405d8cf09d2b3a5458b4f1b95f22c5c48d88931a8227bc4058b6726161d145b98b710f423dc410b8e95a9ce0cd405d8fbc9c3303f46238ea09ab303f461e8c479bde46ba60fd4b903e901ee6238b6727022164838881916ea20747db8b4d16fa2be45688b3310120ee4023874b143a2dcc03d87d51ab230bc70c83430832382441a92970616163c3ff8727042a202c60f8e949c3320745a68d59185e30fc70c8b3310322dd43a58a1d16e61f4c3ea8017008e0c5c56882171c720be478d8efd187a3a540788b6b04561a645b885e90dba17bc6378b689e37224c4f78dbc9d2b1f4c3ea8017103a2d3418b8efd187a03c45b586990bda133496a872509fe4fa42c18a350ffd35665688d589c332b4468f8d5993d636f268ac20f04a501ee5998b7d10322dd440e8b4d0e9628745b98af9008e20241dc8ad11a2a085c6ac823700f63c9a6acc74b008e493c39a8b71099a1b7440589e713d6351468f8c2f0df24b6c71c4d1590360d1c1a18419033a382441b88350b1e070c3fd830b0116021c17292bf0e6a1b542ef86a69a1708dc9274c47a0e2311c40d8b6c99c30b0c7b84c4795a22ccc5be938110b241c440e8819156a2d345ba8b69062e16645b3874b1b7a28744f389e516e6250460e86dd1e4e3bf45b8823701e21e84927874d0e661b0c38487d52776005c2fb8d0a981f07bc51a4ad1870e2cca55ac0e5153b17f48344a5991f646ba50ece05188e277a50dc0390076017453949dd91e636ac0ad945c93b7167ca9148b58446197c83485c30176129486440a1903a2cc445a881b167620645a180a1166e17ec32f90691026275e19e856281432cd445a8b3f16821cf45a587b90db6166425989d5167217d405089d693ab166494348b5968a1d4c3d090570e162044526833b1075028640780a1167e1d4c5a240a196822cd426884cd0b56) (ReplayFast.packedGroup 6 0x22f448887db0df609c46d084b104763d6e7a688889e3320143db94fb173a1cbc3968237099a0d64962891e9cef0dd478c83a71c7a59548248f5b28722e645cd8b9f16a219e436e922b28821edca7d82371ced3d6e8248f5b15e62c145848b0315f6011411186dd0c564c627adca39086a44b45e58b2317b658dc8ee8f0b236a25cc66389011eb62112896d12d16423f4c58c862b2a8144b6838822312c22e12824cbbd17062c7c5809071172d3c66a9295f326d63c645dd8b83163e2c04b3d86b29e333c645c28b031f1e2c8278cc3b3069a5a2c31587490966370465ac2232a392946315952c8d5b51842cc863f996a2eea0c6cb1f0b322c6a0c0c81b08e60ad4a2992e528a6206c15a881106ea206440e847314a206045798afd160a2becb3d86dd0e9218fa0c0c47310360ad4a298d0310220dd440c8a51103a28e40c08459074e38f40c68f190d5a2cfa78cc1d901fa246c490894111f61b748d78bbc9a07340c58e46ad96263e3c59b41d9886a30f20c6cb8717022e0c78c86dd0d0236da0c0c473103a20441ba881b056a514c51c881914a206045c38b1916ce1b74a8c418188e62074408837510360ad4a298a39031a291c5498ad716462e6c5d6943316e22ef4470831101960f7c4b88fb521fe223c48684a7191e13e40c088d6831b20441ba945308e6206452886dd103a206c15a8a392d0e0634a8c8b1a831b11cc40e881106ea203c40d82b528a628e4b43842b0e92011c40c8a510dba180c7c784b3225a2acc5118b1f2092524cad787b7108a1ab4663815707c6032431b81d9031956be397872d046e13342ea92c513091ab636e86a924562114b448a050f021e0c4ab86aca927524c92591f894732c545a88b5914722d3aa29c81b056a203c301881106ea206440e84730746048c05083ad1f6e37b4a5793492c0629040a18b5316b22d3cad78b5a82870c5c0a189411236514a520caf715fe2c2457d8b07062e2902b47cb4316ba57f4584568d8112021c3ef53c388e617d49e1568b90a23c62af9c6dd2be55a2636e948d0e9259ec5598a6f14462c6c58a8af3209212cc18e831f0dee26a466384f9108a2b848c7903d0f82305ab43caf9162e3e3c5b45685921a37a2879c911044637a487996838e922d3aac5c7492aa902e605c8080a9cb236440388db2882281444988fb046e562ca728da71ad2517ab40cb41167a2ce459a84d7208a38c2b01d60316993f4e7e98b22aa232d04a888b3cacff37b49158a892a5a12cc236567d979e2eec5c28eb1173159ee1888b511f1e2bdab3ccb6506222cba08bc117008154c65eb9531174d59565898b3f167a3e4c59a86b3166d496e5f18ba717ea33f492d5613ac262e9ab0acded1f6e236c4038ceb112628b498f87552c2a19e4b2a967798722efab0acded100e224c98f88d9140a3edc42294612a824d02af9cb7510a22f3a6b4c4351ad142ee5d78681177d238685d8bbc81d338f448880e92b4d11ce3a9880f2c2a23843a987a10e160af438495f3102208bc174801f08f211cc41d561591c21d4c3d0870b057a1c242fd8a4d107657cc4088479045e540c00f931c91c31e843a988190ffe1fdc3db88e1010e1f5417a82f310361c243858d67094a085c40e95f31022203c1ba961519a617ec30086c7056a4c7441d801d07ba28c409083731f6e38f4b3b8331121a24546638c1d191e235c675958b26ba16c42da884501962be45808af70c1a4f72b3bcb2f15e62c5c58f8b15163a2c4cb3ac68123dd23863d087531d461fdc3ff88192be6203c3ef96150bf61b1c47042e585e60b943fb42e9ac2a0ba43855673a60e423a90fc087243d59c61b68d35037e4bc2b37c4bf0e1d4aa60f992a8a48b1054922566d907611bca425305860e4c12196c8d7135225cc637832d0b6959ae41b9245149949ae0f983ab0826122c9358309146a2934b1156698dce2504103871e808b011457e4e61a1d2398464256678cbe20ea8e5d1cb0e59598e11f826aac8f0f54a8f861cac6723f44e45623882620eab04cb1d0cfa2cbaafec0fd070a36bc6f78efca0931a0482445d1803e17426a9c3411aa556b639b874f2661352e2098a350fde433c1a248e19a961d4c3d0870b103a20ec72e88e12c8d352e3a988110f421c2465395ad22e658546a584791abe20ea174c2e928df0af418540b3a5720074059946f287557ce3d08acd0ea6415caf5961505d20c2aaf6c81929f557a607095e8abd72934a81883b0b1e3822af4c3a1068956d64e6879081b7036c04055b18f5a57f2ad6c7510f421c2c6538cb72482334c3ea8d15232923863a887a10e161c247eb8cd30246373c1d99195049e567c117849d05860af4af2883b11c21ffaac0cf2b23a6567c27293baaaf708dc8ca557983220d12a3dc391026604c40eb947a94eb2cdc9118a74aaef1fbc2455571893a474aaa9d649068554be3c98ef2aa43121424582e70619547e47e892c994713ac9588ca2aa1715ec0e68016928b57a446d40d3826604d405180d285c71fd43fb858d128a0b8c3bd51958d861ccc77d93bb23291f463e787d1002d530637d8c3f13d616ac6e0880b17fe03bc5e4862b1efa2f5a782cbd70b5603bc5e4862b17da2ee475d8f0517c630cc5c94f0587523e1c5fd4e0790362f242cc94c117ae3c14658c5cd1726204465b8ca71bc60dd45978b4b1962))))) (q (q (q (ReplayFast.packedGroup 6 0x27c45d58f3f122607744598c3f19e2383437d4467903a200440d818100961d4439b84731e96119c2ff8e4729ca461c2cf8987177a2e0c58f8b3b177e173c1bc91f29c8f17fc239843f1026261c3398c630bce04dc2e285c70cce423a233c1810ea211cc39b8801103a3d2c40d943929ca3f1c40c85f110260dd4a9284cd13ae119c723802180422dca723cfb7100a2004aa0846d1c8d275e239865f13ae3ef2aa0cfb7100a2004a698c38aa4b179c2f5964f039a49942e354e596d62ce45d78b53136a247c6228839103254127a5c81b03021d442398edd1e9650e4a298b1d29270eb46a68413068a158e2de8562a8a73b740c0875108e617c46a68fc6a8732014400859f17062c0459d95a3177d3d2e76e8819103606043a8847306423f1ca0e8f4b28672ce42cf8b3a9e97201440d81810ea21cdc7a5943317022ebc5d88aff04460de4023824310da3812a19c59f17062c04a688bbea83b2ee42cf8bc883b306043a8830f130e1cdc239941d103220746f6939b123626044db8edd23a207645c98bb91b062fb20ecc30f148210d41bd81d91c8950760c08751061e4dac39b8473103a20646f68d95273623544db8a03187e4744a2a8d691712364c5ce53f5a8722e9a9e1c819273737b44a0536b88e62c8ca548b3f17c63d2e23981810ea22f641bc82431e960d6421a925b903a2d627a5c47303021cdc3a88bd9123e31147028f4a930f06043a8873708e6261c5918b3f16e22f64824cbe327d63d2a4c3c47303021cdc3a8898724b6206c8248a4b164a2a5c5df8b4116e62fb4111842f103a2d6cad38913121a214461f8c8f236256ec0ac815b183a0dde21785cd25060ddcaf185f5102621ac1d988af28394126824936b27362ccc12183791e4e20745a6539b930e41249b586db03021cdc3a8925b07164e6c40e8e3d1662119c1ef85f51be222d459b539b83020e2c3a8939b103a4c7a9cdc30f085e30e29b5cb13162e26d498cc81d1629412636d81810ea21cdc48f8c4526322cbc82493f4a633060439b875124b64c64938c91f188a347c48d8d450db62ccc121925504460de49388270a633246c6a081810e6e1d4492d931913e22074598531983021cdc962c91f188a347c48d8d450db6090c92a8223261e49c6279900aa4b72c645b38b3517122e4c9f58ef8930f206c0c0875108e6207471e8987170e2e045c18b890eaa167c36d9100930f20740c0875108e6261c5ac8bad167e2dc45ec8e5189ae481ca6a4987903a06043a8898716a62c745b58b391ca22eba4c3c81d1c7a06043a8881b08e6261c5df95a70b3e484648688d7240f20646f64987903a206c4c38b3316262cc459d859f0231261e239881b103a261c26b86db24a9261e4db8d41240e167c58f898716a9481e4de88fb1b0544b60c08751209320649255035965e2f8c5b28b7d02322fb27c9cbad16a62c745b58119175d33065c38b19169e2d9c08c8b88958b2e6c5a88b9d163604645b448bd96262cdc57a8f8f16691cae8248b3a88cf2ccc0ebc4671679060640d880f030217c42fd8ebb0bfe204440e81d707460eb445e94f30b3e2b143958b02958b167c5628b65162259145be4ac5aca654a42cf95fd08a122f66608bba83af206c40781810be217ec75d85ff1022207423988bd074e40d46db81d716b22eb459f8b05158a2ef26dbcb1f163a2c4c58a8af3158b167cafe41d788e6207440c880f030217c42ff881b0bf63aec40888bd074e40d40eb88011f2a1b74b4741d788e6203c0c085f10bfe206c2fd8ebb102222f41d39035103a38f422c8375103220240eb8f93168629cc59c8b3516622cec1118749008e167c6db968111ae38c44738981158a26a4269827515c210dc777c7db2755075e71e81d724222d4c5ab8b5515ee5a0c6db89811c4d075e71e8ebb086a075c57f8b810e92011c1118db712362b147224db79a8a350437d86f9066a12943be80bb0b92295433383092a952b164738a0304e22b1442241d7886a38f40128ebb03ae2c045848afb0b3e574c3a494e5099a472c52041d7886a36dc0ec80fd0b3e246c490887717822eec5c18a8b159e35146a08d37140a1d2402382230fb63684099884503ae3bba81ac819103a410c5f18bb917ea2d945888b4b1cef167cae348bd901e06042ff85fb0be220441ba84731032207440d88bd20862cbc5f18bb917ea2d94b3c8b7d0b3e1b7490348bd9d7618fc45e95248c7f53cc2cf863e917b57cca95951d29e60c4476888d71c62239c4c0890d099a562caaa8d832b4e1ccc39682370f6e48ac2158af9008e41ea0c0c80f1022206440e881b08e6060430083af076217e41d48ebb2a4e0ad4a308e752a5657cc7db8e3d2a3a53cc76888bd123652bc9cd88512bc539d640c904317ae18ac92d48bdabe648ac73a92a48303203c40883751032207440d8473030217d445e83a3075a518470cc497088238645ac8e77167d386624b84411f6e38645c98b651622533c5a58bed1e33011c81a4e199c3254ac73bc5991bda3edca20831724e218acb0a4441a95e2f245de8b8316022d545cb8b3b08822efa45ec80f030217d44088819103a206c23993c31cee20140c688bd177a2eec5c18b010d662e5a45ec3751012201401288010b322b1c5418b9917362e7c5a88b7f15fa525433c936b0e92011c1d3965528723c644228a05135a) (ReplayFast.packedGroup 6 0x6043a886ad0b9e2c7c7c78b008d5b2c947c78b068b9f11cc01285ab006203a47d892e52d0e173c579950703021cdc01283970d5a088410d8a2314de2acc36d85cd103a2c542158819225a2c9c45a8dd312e226f450488db18621c6c422831f0d0e58ea4b8c397008e12cc6758d3711ee16d47e891ab259122d61cb8047135226c46638c7119d634dc4228c311fa21a14343899a8d5b011c5118a6f0db612cc805834f1b8226a44d8823d0c6618ac47b881d144a46ac58a92fd12d1173e7c78119103a2bda074c0310b56009440d81810ea21cdc239845101d22cbc5f18b7d17da4b94a67822307161b6ca604451977a2ea45df8b1f09663e3c1118b0120163df44d48ebb23e903a640e80e886ef30cc4288b7281d306043a88031004a1cdc2398f930d020ddc7be952701d200645b94377aabe16ac6c189811a8203a45918b5916e2092e188897081d3360c4c28c45185e26046a284d709661b6c6aa84fd04ba31ba018c025103606043a8873708e6261c0c68031103a40d43408f92806311cc0c087370ea2206c0c68987004a209c0188a4b164a2f6454b8b4116e62fb49ea830f0966207411186870cf2092c07495a707be24a448694b1079e307436f815b06ed00c60c0873708e6209c2288b7114f62afc5998b170966090c1bc92711e4e00c2228c47303021cdc2288b2320922cfa228c1810ea20094239882709661144589881d0232092a228c6db004a0dfc2288b2f085e090ca20931888a30604259873708e6209c187837f04864b144da914d27d906365de8b3b177e2f245b68b1f061e090c4d34025903606043a8873708e6201422882b52c2621b445a8957004a173c2cc8b3b04861ab47aa843f16da06344d3c37f258a4532356c5cf0b3200940c0881b08a21d44239881d0881173e01281810ea2206c228895708e621b439b86ad16d2173c10b9495075a104c1a146ad966e584c402880114ea247c62286ac8b9f11440c087511036255c0129223166e22d415a88010e6e3d542e78385008e09c44728c710d5b57b441c40259036114415a9613004a269c0c68d0f0bea1ab2522c8511775269e40d8451056a3ec42e78181116a11cc436880510021cdc1c88223134e31bc51dccd510f5269e0c0881b08a20ad47d880250ea2255c45a847310da584c40288010e6e28dc5638a83172e2da42d2881d16a225c42158d6f1032244c4868b9f29f630fc6228c8f13c61e048268edf27b9009640d8451056a3ec42e78181116a1d444ab847310da201439b8809199a0e9c2fa937308ce06341c88025044628ec5638b97173216944d3881b08a22e5c5418ac7030211cc436822307221d444ab88b5100a200439b88271a8a350470586fb06620cd425882af018e20745a8880510021e3c4448f4d114308f445049a78722011c45988e712aa09c422d8237134e51ea51dc8050b321acc5dd4957977e16645ce48b5970616645bf486d977a16645cd45cf95fa1664580456380d2019433594a688cf31e46a58d5314891146239846708a233342e78c790826158a2e7c81b08a2119c8658ccd0be23aeca0e8819074e3b9440e81810ea21cdc23988b5175a2e045d78aff17622c7402395050722088c2e7844b06d608dc436936c8b9f114423383a721963b940c087510b9e255c5188a3b294e172441d806b0fde433a51dca55130649124abc7a70cce20ec2e48e5f00364f1a45ac59f0b42168c5de8b83147e2c7c5808a8b159e2d545df8223227d173e233845121963b941d3921f002e206c66685f10d3e3aeca0e8819103a201440081810ea21cdc23984a50b76412c2e7883b07ba105c51881f70a5612ec2a384ef0b021edc3f48489084621145028a03135a255c4dc9225124e001456d934d0df64f6415683cf079a07fc45a859f17060fec5df48b597522a1c2d28ede8b9f1fb43d387e1211e1602228c4671dca06043a885cf0be2343cb2690cd02360474228863f8cbe3ef48a092512189114623385cf0be211cc0c087511dca343cb26881d1026433445a85e70ce6206408e80f106ea2014400881b0e6e1a8c228855514761314246863f2a3a54ac7068b71145e2afc7c58b6716e62dbc11180471e7e22cca3d4e0d900a2004428842b17962f345e782230f724d6a31fc4730302119c2e785f11a1e3b943a8964d1026433407884a506ea206c39b863e9477022c03487a7290d22d674a908f011615f42b780690f4e4cf2228c5cf03021d442338ee50be2343cb2690cd01e21294409837510361cdc23984510c7f2e4c5f18bc916fa2c44b1f8bd703ba011c459813288a3547422888b510a22dc45b3863f16e522d65c28bcb179a18fe1118047069d173e233881b0b9e343c2fd863f2839173e2338ee5103a200440d81810ea21cdc23985cf0bf622d45b58a3b175a2ea45658a8717022ebc5a98aff163a2eac1c58047044627c40ee8913122a30fc68f8d370df64c3c69d8135096208f417f80c71eb522d62cf85a10b462ef45c18a3f163e2c045678b5516da2efc5dd838b13e2011c0ee8913122a347c6178d371c19173e2338ee5103a2014400881b03021d4439b847310260dd42e7859f0b42168c5de8b83147e2c7c5808acf16da2efc1118047116a3cfc5dd88b311ce25540ee8e0d82664c3c22d80fb1e65173e402880116d62eb45c08baf16a62bfc58e88b50446)) (q (ReplayFast.packedGroup 6 0x1a04b478e05117900c609e80410062012c7aa83b1065e18046fe81cd255104f606181810ea2010401885ab004a206c39b8473103a206471e8ded1282236c4db8ceb23a204f47aa8cbb088213bc9bd862b26d622d4a96413d8302010440e873710321d442398ded0b5600940618e3d128226dc8e88a031302206c75d8d95276a0764a2a8d691649030e0c08751008200c42d5802510361cdc239881d075a20642098d4b1bda20ec1a286290686353405d89b50b66158c4b9823118e2235c00d91d125720c5c7aa9510808300c42d5881b08e633341d38a450ac60104061841318f20d0ca5c814101d750a407540c3948a206440e85ab004a206c0c0875108e604f473a8297018504f60208a4503021d4423988191bda207401883a70b56009440d87370b9a3ec40a1823706d651fc2118471130625c441d96370d3e1df446d90ef2cfa33ac45a40c3808229140c0875108e620646f6881d006233341d385ab004a206c39b8ebb0c0639d40f6813d146a0db41b7842308e208dc915884510761ab4a468a050c5211448fc893f18762f62020ca4503021d4423988191bda20740188ccd074e16ac012881b0e6e4c1453a84551462104c41b80411eaa092c75d8e750b16030c11b8255003e131c2a98503052e173c35686ab16462d641888a888d5b2e245a78b190e3a3b444db46ab88a218ac61d8ec30c2d173e5c28bbb28e22f344ed8baa852f3aec6f685ab08da492ca478a7908a23b4431589812b89030e1b5836f08de38842e74041903616ac0188a450ac606042398455082608d4518852b103a20641d39305052e1d446f68ccd08b2009439b88271012180c97285cd26e6050c11b803b06d60dbc10a92e3084603c42f085e30082005c4b8848d257658dc3db94df0d3e48ac252894111ae201c8778955135242fc00286fb0d5621749ec81fd055a030c506414389de16ac9728ded028658dc34f8941136e1c74432846d24963e743598bce8d3f16aca38862b1335050e6f685ab14f21c744db8cd9273628b42d888b5028513be5ec86ad171111560c08031074e29d49828a45199a16ac40d875110761214245844b0fe61fa400b8455033e19ac2a184ef0c064dcc07544ef948a00c41d38ccd103606043a88f5502721a7c8d98581003e13ba22ac031074e1214211818114ea20ec3148a45103220742d580251036012c3a8847318f225c47aa81471d7639d4078967f14f211524b8cded0b564b944b88a799bda11b4925948f268212cc188952c94eb20d4abb4a4580620e9c0c08a45146a20d43f78ea6948b00c466683a7136a17d47be881b03021d4441d8a310b1e291498286d51412112cb3686a694130db41b58a0914f1291623e847103d61fec1b6836b02420bcc504c01b04a926d6364966a934f198c518497192e247744d388db2a5a33ac45a8c18934f51c433c899b970659ec58f4971a4562114a388a05140624fc2d89431116b16ac259804517063c2c58c45cf81e204f42448423245611564228fd929190dde09e83708497395c00b414396460c445ac40e9884a5102018c03116ce2e4c074818100622d9c0a18afb072e206c5c18b930ea22e242398b870db62b0c5198a7f004a1cdc354881d169e51d46608819171611b41258d3d1a1e449459a424b8db61a044ce922b108a136c26c831f063a281443388a913722b846188894828706040188751004a11cc0a1881d0a3633020a1c0312aaa2e4a074c851170900c62d5881b006203a40a18bc916da092c28d8a448497206c40e8bc903021d442d584730882343c4d385f51489050e2d5803101d212cc40e802503021d4439b847306ee050c12583a31a1e2b749b985f5042e4ad41078c8521d2047422a88191bda01dc6e086fb106a18ac4d8938d160623dc22ec5831ee5092e0a185cd06ee16ac01880e90966207401281810ea21cdc2398fb7240e092c35485f501422064409837508ba173c583912515ed173e7db84b30b9e2dcc5ad8be5008e0c5ca2089412a5a235411f891b12aa18dc31988c522f23dcc27e85591e8d173e7db84b30486011ca87834f169a2aec53b8a2b291e2d748e88221116a374c4b889bc88bb2fb45b28f191621092e018881d1f6e0ddc2d580e9096606043a8824b16fa2fb45b28b11169629c478c424b8b560ddc01880e9096620740c087510e6e092c5998b73169a543c57c424b8062207440d85ab06ee11cc53888191c31050e1bb85ab006203a440e802503021d4439b84731336269c2e7824b240e0604538881d0ea2009439b80a1103229040a18b5b08ba2d4a4d3c5ab004a06043a8873708e60e8c56e88191bda01dc20c91ed24ba39824cdc5ab17722fb45889349237a1b6c1d1895515ba3514aa643778b5600c4074881d004a206c0c087510e6e10fc1bb85cf0a363aec1258bb916962fb45728b648497214412545cf96662dcc5be8b6b169a0c5c36d868127450dde0c08751006210fc2d580e9004a206c39b8f7d1d763c14125862b10a20ddc5b5424b979a2eac36d84d7133a2542074c81d004a06043a8847316e22f8c1258473103606043a8873701d22384a628985103231149a6424b97b22d6459f94bf062e4f0c48d40e98b9a343c4288d42806316ac01281810ea211cc01880e91f62173c5918b71160a0e2c40e8a390622484412545cf806203a47d880251036) (ReplayFast.packedGroup 6 0x18fe59e90451671173e24584830382260a2b1c00517f513265908bcb170a40e459e4473833a0b0c1a0841c88cf00145bb8b2917de4fac5fd4455800a2f447be8b4482872f5c5d38bc91622050c5a544519f1e2f2a220cb5115ee2d3c7c78b5884032c3c5d2820117210cbe04481eb0d32152217ecbc316162ca48608b5e852f4c4c23d938525b9092e7e88637186a22ca100cb2d1f1e2f820ebc4ed0ade02248bb418d96022bec6328b0483032da457c8b171f7e2db20a1c30f12c104e67148c3881874f6c5d34041a5be1b4a018cbc3161625845944025800a2e82010c00516ed0066284928c800b11cc0c087370ea2206c0128019004211646668041103a00c440c8edd0be217ec6f68ebb000a2f6454b8b89160e2ebc5ad8b2517da2f94111804707220c4409e8ed1295a574c47d88e71352134c570827504e21f6c16793aa800b206c00c8021199a00c42f885fb1d7606043a8881d103211cc6f68edd008211640128737000a29fc5198b8715863be45c08b9315f62c645a7846d295a37841c88311245626a448684db1e42368470587811dd900163a88ded0e6e04640618005175a4d046fa40c381862d4a08ccb1d2a0237d2002c7510e6e0c4409e88d711ee23ec4d48adb1b06001457f8bb904460462018c81d008200640188025103606043a8847317362dfc5cb8b9d16361b6c5a8831102723df47d88b99250a2e5209cc031103a2d44020847317360604a4a8b1b0ea22e745bf8ac7146e008422c80250e6e2bf45d381198722011c18886db1da2235c47389b71352243413a8c310df63c846d083010962221a020c01900420e9c666881b030211cc63c82010826352c41d8885136a158c8f68c8524ba04e42334021803200c401080411a1e17c42fa9460808300640108fb1006206043a88041173a2dcc5f685f12c9a4334428811b023a18fc5e64041903a00640108fb1006200940c087510e6e11cc56285f12c9a1294866811b023a206431f95271bda32d40208b7d165e2d9466b89f0808354ac0208b2102322dba020c6fb13522144aed4021903a00640188025103606043a8873708e601040108b4d16b22d545ad8b5116a61b6c7728af702864f6481a804709ae28ac53b8abb0d0226746fa912716ba1edc47289530f2a34ec79884fe828700640188b5103021d445ad847316b21b6c5a9802510361cdc68785fb10323aec061cb65291e37d2010c0410062009440d81810ea21cdc239802117362e5c5ce86db172a57b49438ba680430104012881b03021d44239802101862ef45df8b6d02322c7a061c04100420064772834d004a06043a8873708e63e4c0618a4b17b22a5c5838b7325022c9402382230722244c48b83df0622347c403888f261e34ec3708fcb05fa237a09ec31111b5030e23981810ea2009402080211f26135c39b90350d0220646f68df5133a4d04a80811916e9008600c8ee5004a206c0c087510e6e11cc1d18d0f140217ec40c8e611d7637b411b802129e6028626b910d1b05010600c8031004a06043a8847316fe2d9c6608d0f0bf62e144288b92803300940c0804b0ea211cc00c80c3027a207405091871982030c09e818108e6028440e80410ea2050c5ac8b3f16e239445d64143818604f40c08473009600640509187130e1d4440e8041004a206c39b86db29ca40d4340818c827b030c02080190062060439b847317362dfc59b8b690db604f45ca843f174e2c6c9628c82827b135ca6a881d16a1030e02080190062009440d81810ea211cc7aa8edd17362dfc5cb8b37172a1b6c26b9255136e26f447d91c51732207440c851b1c7a4e6a020c019006206043a88b9d1dba00c40c08751173a02840208bec8143391c00c4041806206043a88b9d0032206c0258473230e42ec4c340198062009440d81810ea2010440e80a116822e745838b5b04020c5c5b98bed00322ebc85d8df6803302840c08751008200c45ce8bed04022dcc2f8881313ae0062050c04103021d440618201027a2ccc05081d6827b0104061820103021d4440c881d0e6e04f43aa8b9328ae2e2a09ec81d03021d442398819004a1cdc09e8142840311cca4941439bda050c5dc8b652b562c420a1c2431bda29041c2814309ae2d4c0ecc4352881050e6f69255136e26f49cd88fb1b522b4209ec1810ea211cc02080c3103237b440e85f128a6204ca928fb706ea275c26694d3263e4f941218eb92a51030e40e8031004a11cc5cd8b3715fa2d4491186db070a4fd4a204041903a00c4012881b03021d442398041164a2d045ce8fc703b242ec5f640419c7a0104018802503021cdc36d813d16fe2bf458d949524460e44061413d80821b6c71e8025103606043a8873708e63f1c09e8b3516762ce426b88d51c6231143408a7c827b06043a884731f8e010436d8e3d004a090c09e8b8116322bec07e837922020d7209ec1810ea211cc7e380410db638f409e814195e6568c58e413d83021d442398fc700821b6c71e802510361cdc11181d906f204f45808aff0d022c4209ec2430187011c1004041806206043a8847316462e1c5ec8b9b167e2c147e394d1175900c6012881b03021d4439b84730b560104061813d103a206471e8ded2736246c4db91d100624b94277872b028217d4409837502864d0426441438b563c0c45e414189de37b42d58d032a72))) (q (q (ReplayFast.packedGroup 6 0x37de0f586d49bc30c5c4338dab112a4c3473740d9a0d2197c0718fe907964adcadc80d89b2b045c0b080b89b1b17f42e28fe901b1164e2c9856f0d2e179a6c0c65d24be1afc1814d758db6028265ad2fb0b6521c6013887099631ceca87411982322c920fcc73303f1092e064824a958b45149744a1d870a58e249ec5cd1969203601396188f3f1d2496241738e8228720b6c38d1b01037e37190968103037c040416782ce02020b0c1610101046e0b6808081db046c04040d581aa020206cc0d90101035e06b8080816b02d4040401d803a05ca00dc01b01d91e7600d8172823f006c08f4121803604823cdd65d16d90106330911b032e01022b8c68302063e0a292cbc717aa19d45db430daa2a2e9209cc7930f361e74656813926d236349c5413982722b1440f879f195a1e6c3c9877d26d24e2c7be81f1074e54841ee8b2916162e840659180858301d45854297817645620ccc2b5178e2d24a0d8b0f1dd62eda09cc1991aea1e6c40f8ac5195a1e743c982971b1a2f9c5fc807516522c2c5a28ba1178644d4065830f0272456214bc79b0f264da20ccc79b0f264da42928d95084635d4562881f0f361e4c41093f5033245c42b882c083331e4c3cd881f158a36542928d750332334c2118cad03e220849fa82b50f3e1e74406830d09120dd414b8cb11771203604580870b2624f20ccc5251b2a35d4562881f0f3e32b43ce879b0f26208421193f503324da40f895210ae30dd414b82fd18010a5e17e943483334e140cc8de1091220349b482970db215c43694de1861a022c043859326d21b6436a85f50d4d369631a8c129b2b35d43cd8cad0f3a1e4c9b48d8d8cc217ec0f890889aeb1e6c3c9938a9aa756546004d4996da16645b44cd580ea0eca301c0750c05330605d80f1029932fe6778b7a996b517ca2885d71b0603f457d4a7194e22be41c28b32990708ac10a4c6796e62dac57c8b3322422d9a562c79b0f262b148c98810958b0eb49c549a3a8f22e82464d317173906c624581b109091ae68f48bd68a9f18f46c645258f2601d20b4c1690101036e29280db0689077e3cd8f748107077c59493910d722d145fb8c7908260d0c05d88192676232441d82c518ce1ecc4d18ac50a9e152c9a385c3010617bc09091ed06dd319e20987ab079607c473d848b08924aca562cba1100a200c5ee8b8d2bae01da4d1c01b2419232620983430c52197c5268ba1057a08b4113848b17ba07cc36486bf0e8e2c2c1f2839d0bd226ec5d946b9862e58aa160c551090a120c0cd82c100d5119e3a3924686ab0cd42da8c671fd9077e188962a83630b9c959413b870e27ac4f28049188a307427c927324aa040c4008803222e15a4748889480eb049c09d8ac506aa17e43008bb319062f445f3942b08b22e845c680ef178618ac26b91c31302336466184af094e22a44d18985188a24bc33a86b70b322b8c54f8a532162185cb34817d014a309c43388c912c601d4233850f036206bc3af8cbe80eb01d42c281df0d71320e1aa8601282d119e49785992162185cb3480a510ce3ccc4b188950e421ef42874355990604ec5f3880f1dc6204c49c8737168a0ec440c8466815b200c26b8599130226dca448caf0bb20fec38f8683015a0d5416e8e2a83f304541d4804b26e607e49b74c83a7160ec45fd813b158a03bc5e18ba117f218d45c68be726d23d545d984d70d021adc05d8c35809645ba562cac5185b17fc4074ac5958a2fea572c6e313b252d2562cedd16ee29d45948ee5168a04ec9c5873717ce4fac77b4a8989ae29e62cf899d8dc6267253acee5024b03941d7804b24f2049421f91870982444c98a8346824b4ffc1d785ff1c4a06fc75a92f7024929760729188902b0ec42ff881494a30c3c36d83790e7a3d0a522c24306f21cf483d4a018b322e824ebc159185921c630c861702fa1244612445581e246ba216c41b068904ee5fd842d02762fe44248f7d17a104ee21683a914322f741a6813b17661154438956320b521c621683a9143204ec1a6845517ba2e347728ba109664d84594881d16be0c4440c899a885b2fec09d8b4513ae2ddc4388bdd14020dd41d7884b17f22e3464f881d16be294c54f8ae317f62d145bb8b290446212c5fc8bb313e2244c4868c3f183a13e48d88da525063c9c216810110ce08fc44a905d231d29062cf86dd130d28065a289d716ee2fec4098601111d275e09d83b11dba28645d0936117ba275c5c693690c023534594804b06f245bc05d91c693af0ec450c8bdd02763b749b08ba110262e3430084b317a2207440c8b5f062e266a4dacce31ed9266e5f7881b0dba29445e14987861e088c7d949838e9e3b2c4384971861e235c486822300fd21c6655874f0bfe21c446fd5811e1a465245ac5f9101d04ee2fc89390275223e4288bd0827717e47678109171a17e46558c9f17f61ccc5bb85f910962fe40939417111e2f0c832813b1a91223e5298a9f17f62ca45a2830f16ee49d46558bdd0446212c5fc85cd103a2d7ca7089f11226243461f8c1d191e46c49418da5079e05640ad8f10910f007c27391d28e670ea42fc8f3918221ccc2f2ca5d0bc91cce2fc8c1109d23ce40e7923c86d34b2c225873324060da495e45e5a5aa17947334755839e3152395c62b09661d246ba46ad903a4da2355cbcd1f8a2f5a34fcfa10e61) (ReplayFast.packedGroup 6 0x4d12727cbeb27120dd402d8be11e961d645c895b303c656f45f9877d176e135c1348ba514ba039410b8e4f2016129493d96610b3e26746004e4f97222edc26b89a9136231c447b8d5707f6098c3db923b09fd09a65f58b91176e135c5f0965b04d2355c12d82631c92535a134c9b7137a351447b900b04d213f21c5c05b06ea4e247278be116f60e641bf838b2b6657dc5968f4b9b9e2fac5c88ee501de3cc65d2843f0a362edc29296351865393e02d8e4f16e20e641c595b31f8e146c42b8bca9c9f016c3bf8b7507320e2cad98fc70efe393c5ba4e75887e146c5d88e75179d393e42b851b179d016e7ce8f5b072e4d5c7a595f71f3a3d6c1c88fc7073a56cc1ba93890efa329c6668dcf0e6e37b444290e91a4608dc078805b1e62393c8f68f75243e0ff456e877f0be22f945d88f931715016e034840f00b63efa7bacf9d1eb60e74ad9938907223d2cafb8ca7170e0dd46e78bd91f8e1df44428d2301e243a411b8ded199a1cdc7988e4f23da487c1fe8add0be228247ba8bac9f8f536459148858892112c00b84431b9e22146664f9d9e9657dc1ba93890efa2c3c1c88397073a2cb45bd95b31b9e343c7ce92cd0896110c442cfbf1f8a22148b4936715ba11bc2c585bd0b7e4dfc2a94fc5846247b464281210be203bc4124fbf9b9e01a4207830926ce217c11392f12366432c1f24f9d961e0e5c5bd938907222cb41ba90f91e9657dc587839d2b660e445968d2301e243a411b9389072e2dec04f8b911a1e1cdc1ba8dcf17d656f47988e4f23da487c1fe91ff0be22edc7c9ca091eeb135c007910f0b3e59827a5cf4b070a2c3a7a5c3851eb53cc686590e923da2b72727cf4b1eb60e141ce8e4f1e6256ca7adcb090efe2c127a5cb0f073a0e14ad995f71e6343a48f688849e4f4a7c242848303e23c66184806a9e232e4430581e3271220145f08bf30f061e04ade8a5b15d62a9c3be8981130a22a447d892f140a27b44058375070e0e4c1ce95f7165a2c3c0f993051e222fac0e28eaf16c6005c7d0831d063e15542c68a950ff63c641b6836b049e51f42468edf1b56187c80b876310893c6618e8b91100a2f843c18a5b15d62a9c211846f108a444c3b18ba52cb64184267849a9e2320148708c009e0b0c5c1c38466838b0ff468d839f088634ac1b581c507b60bac10982b71249071678281c50f393c1605b81c500393b2e2f784e90bcd3a9e2fb8c109c1b1f0c4a74a398efa20ea510c3a7102d11065af81099d96110430081090ea2479c51044419e0a042475381230bea2c549b1844102123a9c0918b151c1a2bdc7828b510bea2d4c6c7893f13f625f448b800516c628e45a6887902da20c410b959694733a9c2fa8b530212048c3a88f0514722d42786c75111c53c165af810918fe17ec7534ef987460dac64281cb24a53bae1d1824f1dd50a36a8b925f104a089c14682149dd70dac6428ec383960482706c1091c1a2d4476185fb18fe2d7a771c5fb1a9a461492181c30a8e164a765cc7f02113b0e5af8ea796ae0014a9d8b629c43083c1174e0d8b5638843548e0d28cd387e70f89b29c4304245ab8e2102462d7a73dc0f7017e39be2da8aed026138860848e210ea22d7a710cb571c42334c5a94e21901e18047108b4d1473329c58a8af70196165c2e685ab166238f407e8b1506f62d3c0848a391cbf011cabd91829c3330e440188388213042470c4e219c422d9266fd3091cc107e62fc81f882132d3c66f8b5101de2d542cc810916b62d7c00287531ffe2d8c59886351cbe334c6f18b532806135c2ec8981130a33646228cc3094a34b49fe8b5c9cbf2d6c0848b5f1ffe337c0778b5516a200145b186350ea616645ab8e5f15ee2b344088b151c7a39ec1ba89610dc6085ca978b5c99bf042466f8e6f1ffe2d7a737c109144217ec5588b5e94432d345108b569b7303b48664cdf96be2cc40848b5b0ea6203c65c8cdf169e17fc5a98b1529a22bda66fc1090ea62d6c5988cb916a62d3c0928af719be32dc5a64c258e7a1b6c6a28db923623092730c4d70b3e25544c085d9195e03ec29a4c259a8a35047fd91b721ba3092510c8571cc12876252964c82132d945af800516c621245ab8b5b16b21cf40848a21166228745a98b5f000a2d8c5b286db169e135c92a89b7137a351447d812b16aa545c252881f151a2d72510cb5f000a2d8c5b281091442432ca314a2196be0014b324a1d96be00145b281090be228746668a20943b04242f88b5916be00145ad8b650db62cc45108f551a9a52bcb268af7162a4f642528243143a1bea084cb651cde54ac0778b551cde2d5c5a8862b1d4e2cc40848b5b0b322d6436d83a7169e1cec2598dc1042e2b749ec4e6f821203bc5aa8b5b1c322d945a8859916b22d3c7378b53228a110458a4e199c322d92753cb5b01de2d545b281091d4e2bdc5b28b511c422d345af834d0b322d6436d800516c618d473d914516a639bc5a74e7b9cf62c5275ac9730b653a9e5ab88491cc139ee71e91b4821303bc5b28b5116b6042470c4e758cea30ca084cb5516b20ec45b28b4f1cde04245a94e6f8d0230cc31a8e619c1a2d8a72fc3b11f0e2d7a72bc21d1c4a43aa728c1f3074a1222723c9b119d6330a715d13d0b6138a618a80c50669389640088051ec1388622c8e199442495c706c00516bd37f60d981b927dd)) (q (ReplayFast.packedGroup 6 0x23eca8b812b167541ee59e905b90922d2a804cd450c493f1e9b88b3299bf011c4db8cde9eb71ee470b8b349e973b9480483b1075e2ccc4259021272939d62cf868301f6175a6c9c69921cd0b7638f82dd0e3532861d0911295bf54b42d88319063625e46138c2f23552ae611194b0943b019c2c7854d038526561b195169323209c02f907a931b3534b26497b8be2353202fc82700be3282134d25f2129081e2cf88ea80bf081c134805f13210e2e39e830f04460cc4489890d188a307441c883f1871017e2fd8827219657dc1c5897b0efe2f94121805b1eb6420c6c98fc7008e5344111805f143a0d3a134cedd040f20a41c58ded104e3d2c07796610b3209a41038d930efe12cc5f2873b1cea2632134cf4b104e0e2c07796610b3237b47ad8ab90e6e364c1348fc7132225ec8a2877f0966017c5f2921b12aa46f24c8c827132109a66c980471e96209c02d838b01de59842cc8829132a4314065905b1f1e43048ac8cb504d22f6c56b897312fa1abc0ed8787120222ec8588d970262349c7664ab9904e2ae44c8c99104d12ae67a58827071603bcb3085991bda26544bd877f0f162a6c56f8be520b63f1c04f91452bee017c6c984d71571416e1c5897b1e96209c07796610b323e3c6c94a95904611021c5c827152a0e2c84450218bfe31fa540c3b31b9d0e2e413838b2b6640842208a8120b657dc54a8f0d02463d2c4118fc72cc20c3c2cc90cf1eb60dec065915912e625f446b891710f6212c379897b26ad433e413838b2b663f5c54050219502209c1c595b320b657dc54a8435204209a48678fd71eb5433e413838b2b662a040918fc707d63c347a5875120b657dc87b8cd300bd416e4138a9520b6433c5408751194d433e413907aa18b1e243c28bdaa12f1a5c34c8016a1132124134507b952a212c9ab5065ab6e572282ec7f71d461f7a810c82713213b5e1d18dce9323212454a497b950226443a8897a9323209c6f682071eb626447a580ef2cc221b48108fc701963b5ca5488d712e6456276bc991295e3b5a810c99101de21b441396611e96081c7ad8bd91bda2f6c3c38ad7148e2a4c8a2805f1b26135c55c95f71dae1cdc04f4ab98c6a03f46d4894513020c6466c81e69323081c7ad8bd91bda209c86585fb2bee090c55c91451322017c39b80fd1b26568c26b8805221d2ae64138a95040e016c86595f71eb62f645ed8fc729522ae402f94d11b252ae612185fb1972593439b90cd1c0a03c455c4f938cba38ea76bcf4b104e03bcb30863510da081c7ad8bd91bda2a041d38d93152a4d044ea8bad228a3f1c02d80cb2182011c2d9810912fa34ac45d90209c23011c65a4207901238449a08827152a0ea480480ef2cc23d2c5ec8ded295e364c10389d500bd38464138bd92bee090c41395b31c220ec4a848a949c23209cad9900901de21b47088bad1dae081e8048207022a012c8d98e1b029a065c21f83529c23364c5ec8ded09ae38444db94af0e3d38466f68e111e9640241d483af20c9384666c8d9317b2135c1038ded104e16ac07789412cc2456405d804b295e443c078814d12720ea4a54420797b237b45ed87850f0e2b5c54988270c0217e42ff82692642017c7a580ef1b2641742cb84d72cc238447c986b7130226140538cd9125e31148d0861710e21d8c10387229daf209cad9900901de21b45ec8ded2bee090c40986010bf23b5c02f8d93295e0282832d4a91281417633e8a94a08b0c2492f4c299a820fac188939918520cca81acfa1235a40d24bdd0451bc6238c7ad8d931e962a040918fc70196017c413805b008e25ec0848823152a59844708635264e304c07895f7074e34aa4bdc82700b6017c1f58311105225ea822ca81104e1df482284e9206a41742f1838b101e56ca82ec827152a24dc82dc8472b65412608d944910494116413877d150240e49188ca0a0731a5c34c90359f42005c18387f68717209c1c54fd9863258c2087c4e709d2043a134c26917953e7694f846f27f109a63bf8bce80b709a402d8ca1ab660e2e4238a9480bf2ec43bf8bac80b73284134838b00b6049c1ba93891b9e3d546c98ded295e017cafb81251e9603bcb3086350a36373c07782b51f260c5c08483fd00ee31045498ad7175a2f6466c80ac9f270ad4a9688db096623ec708405f9b9e3df4772805f1eeb07144124ca184d20dd49c48fc7072656cc6e7826900b60e2c7e383932b660dd48048f4b1b263d54a5780ef2cc20ad431a916119413d2e5cf877f1735364e5c5877f170d32866f68ca112e625e427c8c3f1b26384676b94c8994345642d88fdf1942299406684b3094e2f6c5498ad7175a3b5c3c3888910ce1bac5ec823d014109a61c5805b06ea56f45f08269165a50b41c995b3172240243a48ba52cb631bc4d88c3f19d63d545d283650b6a0c9446a426980b60dd49c48e112bee0e1cad981251b9e52bc5d2843f04d13c46224844b002d393e96688589c23300402d838b27120dd45f08f4b0096393c7ba8bb71d5e3e84ad995bd0efa3e4c94a8d0106d6005c078824f28fa13947088ba501ca27e2708c597268a56ccade838b06ea4e242c68f270a2238442c096610ce646bc4c08f1112813e4e5c88eaf1f42078c1ba8be11e964b3499f858d0ff611bc8898ba506ca01da727c04b27120dd402d838b17c23d2c7278f75a0de) (q (ReplayFast.packedGroup 6 0x2e843db888f168a58ac160838519a601d418b9401196e00c435892aa99af092465c488f8e2e2fe41608075284e09243db809f194e20445948b77282e0dd44718cd32b0e2e845d9881d1b66110412783df06223cac25290fe8e2f092438b8ba1111e2ca4994883d194e4cbc413807519ae2f0c411956719a64a6266bcb45265e0b0431a8c1319a62eca46ec97309f246ba447c2490f5f32dc99447178492238c99746b1842e380a124c2c117f6509c46e82490f5e223c5bb8edd10362f0c5c6874f17ba1cdc5f786dd008e335c5e886791b8a17c46668d4d2a4a2d1459484cd130e0c3c38b87631282263c30b89550d6213fa6e2cbfb284e2e343d7874f10362f0c46e8249111e2ddc66b804717ba2fbc36e87bf0f822a7c76e8737176637141d388431652088c1c8881d08823b44a5688e7130226a413a8e751ddd37165d98bfb284e1ebc3a7881b17862374124888f16ee335c5e88679168a57f4b154cd7a1960a3440e8b451766110460dc6812bf9223e46e82490f5e206c5fd8bc3284e1d3c5ee8bef0dba0b0444785fb051a20745d984410d0257f45a28cd71a1e2ca2447c88f17f5266e85091ae91bb2fbc5fd87af10362f0c2cc8ba10b3e20144009427171a1d3c5ee87370f821efc54f8a5315c60b045d98047051a17c45e888dd1652088c1c88f3f11ce246c138885116ee33345a29179047658ba46ecbfb0f5e206c5e194270e9e16645d0859f17660a345e885f11a9a5002124cbef17f62e844cd87af18362ca440e8441063a0c5c40194270e9e2f745c684b30e26206c39b87c114a62b8c1608bc3168a011c1d180771c12104c2958b77072e092c67b88e712aa2144512896912de016446e8249237d33de6a28cd91b8a1bea4cdcbef17f62e84a13874f17ba1ebc40d87370dba294c57182c117862e344a08c65008e12cc4aa87830f02266ca968a250c6e418a60dcbfb284e1d3c5d080752b0926561608bc317a22ecc5948b452aea389a0ddc0fb0375210eb38918108964bc23d7cbfb235a1d3c4218bdd17de1ebc9c48737171a265454284b32a362e824cac9b111ee4da44218c1b176646b45c682c1008e1d3c5ee87af0e6e26543489231174213347e74c1ba35a2fbc5c682c1008e2b8c54f87bf0f82210c5fc874f17ba4e243d787370b9a4ca44248cf7238626544d489b117424d8427c8ceb11ee12cc5708a6518362892421cbef17f24e2c8d6874f27121cdc5ee8bfb05822e345e19369238626a461f8c1d09f225e48e886351742432c14691c5168a2ecc4218deaa3a32e3441f91c518762e828e2c2c1219617ec1468b451a9a2ecc7508b28a38718945428b29096635342fd8ba0a35b509c5fd48878e9e221a8d0c3eb1591464e3a78708a3133c4494a8016a303104c0d8834299af17ec6668b7711c6197c39b881d0b86110425289f10446335a62fc39d008e33e224ac347045a317c1a2400781a2001caac4129899e125486f812909f945de33f86831129450652a841914aa08b41a48a55045a19a41e585c10e1d374603487ab1ba143ce1e5883a9f27049c00282c093ef2f0c9d082c0851b01d42fa828d246217ac34c89f7227e49947c949f7851a48c434c8f4b13ee43ca895cdc318f650ea879c0750bea461488d925121231b649838592851b17d403a832f051a3d2c6c9925113ee59cc8c249f78cbe4e2a197c5f521210a362fa881306ea32e439b828d00ea02ec19784a5093a46a4847965713a2019c03493070a8e13a439287292242070c34c93a508fe11ec00b82f7107609dc4fb882127122f7464c89b3122e2ca411193f7066927de2208bfb1c7a2f745a28b292ace10d4111912b25210cbe2fa881306ea32e414680752c9a545c2e18a6709d21c9427386290cba497c32f8c7b07661484a26832f18c6005c6c0882505121dec3be8bf917ba2ca4ab390f313ed0a3603a85f51972204c7718d0f0cba497c32f8757227e423c27387290b8e020419f9437051944fe2fa92310bd61a6489ed265099613142e3512da30a595c88d5125956201d2890c06b24be1b3c2a385c2a22f0bd4a0c510d92d61622880c59f23c905065898141163143e64868a12a1ef07ac00b460f9062183c3b94ced8db612cc676813ca1eb032c58350e7964a2efc5ce90c1160d433e89a8af3070a2c4a787cf0f2329079e31a81e6a18b12cc3bf92ff19c62a127e3cb0101962e5a7e2c24301d13d2e2fa8ccc910b3d6c86594251eb6432ca898f5b194e1d446f68ccd0be21cdc1d38f4b21963f1c5f68b1117722e4c26b8885165e18941c889a9136631c448b871f142608dc9458440910b3d6c65387511e96432c1d3921f199a17c47e38bed17262ee426b8b1117ae37b439b8991104e41ec221888508961fbc7df92f11f8a217c1a383dd218a08dc6428ef902420202862c4d7221635544db8d050d6220c283dcbb917da1cdc1d390e91a46282411b8255041e03c4756910f21f650727e3c737240a37b44c893232a1a1ee426b92191092385c25884a9160626dc4de8047138623ec88487730256155c286895f92be16227adcf4b13222cfc5a18fc716962cd457a907b0bf6011c7868b410e7a11643dc8f5b167225ec4098b132c9a0dd41118625094a26a44d9834f18ae23a448b8241021a09d4509829d21ea0c04844c8f312093d6e7868b410f723d6c90c89bd094a) (ReplayFast.packedGroup 6 0xc845c98047011e2f5c0848bb90ea63b3471f877d0f62302c7ff880f16962944a6880fd123624845f68d051a6e23ec8ca81330262389c79481d301762f242dd816b088254dc35a88309d9b2fec3a98005011e239460e8ecc9c7f158c5fd875301422c441908b93011e042477789bf12ba38fc5f69013232a3dc4107822f057a552a71fcbfb0ea62fd40238bb90e86135c70b90a109fe13f43db8fff0b0612945be87f91c7e0be4afa4eef97f61d4c002808f11263b365288fff181529460508b1107220c840848bb917262d2ca6880fd061e2fb4abd835c8ac73bbc2b1832117260284588804702122ee452888f717f63b343a987932a5e34b44f484a5098213f43a18bed0f9a4b6c7b24a51922a2fec2b180a116220e44a97821718ee2942785c7432141158e0508b1107222e4c0238aef14be2aac5f18cfd0446158c6008bfb1e1626c44768915236209d413891b7046e0fc47058bed0ea243421f8c2cf0f121e2c444888d12160c041f890dd19f6219a785c8fb172604245dc808f17f63b3440f8ebb283a1752766c4cd09ae55445f64dc598fe33348508bec8143023c6e280a09c9308a40354dc597f6001476e8c0a814304247248b4b011e2e4c5dc8ba71ac22fec00286b9181637143a9917317da03bc3a1824309ae3aec0508db30dc612948148bf49b8b00146008bb9172637145eb4e498212023c7728dbb17f62ee45c98bd7000a3ffc6008dc5a23225cc27c900719772fb4077964a82db05b460548759e5246520edc0e50929050e0a18f5502db0014a0b4137826e4332084c109011e158c0a1cf55181504262b1816d174e2e4c5888047011e300435c8e4916960424190830f019654c49978753028611048d083eb122a244467589fb0b7221d4418414398024cbc5d38b1101962d2c1c286b917ae2bbc52f83bd10462f24b0981431e1632d410b821f12e625f40ed86af2a5e240445d90b10c2e2fd40988ecd0a0e3f8a084ce491b7605b45d3808f165e3714b098bfb075a2e4c5668dcf17c633f45f68cbb0db604241fe80769c9305b46dd8e49299e39867ff8bfa9c9336ec1d3816d011e1ae46008ba717ae2e4c588932f1ffe2f8c67e8e490d6753d43594e49974e2cbc6e78dc517da2b74b098fd09b8b03bc24b8bfa9b77023c6e2416d811e05b46dd8dc59b8a2fea6ddc5f1199930960ee839702652946410810882db17c40b68a5114ce2fec3a9948094a305b426084bf0be22feca10880e82db17c40b68a51253617ac0e69265272d29460b6808f14a246143338bfb181626362f88c7f131929462f8854d1c76595c63f8bfa82db05b4522c5f1253617ac0e6913c82db2fec2668cfd17c62d2c2f8816d165e31fc5f68a7d08cb29444db416d800a023c4bd8c0a811f2e4c5fd8005180205b478685fb17da1d0c0478d0f169604941218b11008e42841c2897b15622df49218be30db6242489f84cd225a29f4a6a8629136e26fc08488211a0a23a44c8827308ca20c2484c58f1f9d023e5c98bfb02da3c345f68743000a300459788e30ea62f8c11189091772135c5228b111efa2d2c8d68a7d16fa26dc6a0808e948b2fec7868bed1772135c471875317c61b6c111800518021d0c3548aef14be2aac02390a10722432c5be83f1133e1294a8b8bc91b3a0cc41898c25136e29126cec4d7122635046228a4585ba39824cfc7431c92402a484cb2f17f605b4471875317c6088c0028c011e1a2fb42fd8b9310260dd44848b112c9a011c252834f2016090c4d98c3f1696245c4fe90cb14262df408483f110420ce44c880bb208e20c2484c16d17f63c345f688e30ea62f8c36d822317261d0c2fd800518023b747be8b7d16960fc452894b111ce26dc52284f314f905b65fd816d18fe242459780ef2c262fec5f6816d15622f8ca6792e504461b6c80589a91efa36ec5a54909974e2fec0028c0101de2f2431a961317da05b45c98aef14be2aac6878b4b133e10fc8a28ab112122c445be8be3299e011c36d8d7704962b7c3c4902e933f2fec0b68d0f174e001460080ef179218d4b098b9317da1d0c5dc90a109ae2c444cf8753299e220453e416d974e2fec0028c0117261aa42fa860117723584588816d17da03bc3a190a1179218d46ce8b2f013e0e8c3a98add17c6533c7e8c2170db637026cecbfb000a300431a84d70e86011c5778aab1b3a363c5be897319b2582c6388e6110060b720b6cb930c022c4402385f51ac22ee45d38bfb000a30045778a5f15561d4424b8b2f2b32032c1c8919523863ca44be893f094a22ec48b89fb1cf639bc07e8b4b194e093c5be959f07e23f440b6848d042e3fb47b88641238b1df441851c397722cbc8ca8d25094a3ca28d6cb4b235a2e4a850cb4b1772428440091bf900a568a8d6c5fb1dba353458894d1165d367631a83a7072243046c7844112e634ac27c8d9ca1432ee45a580fd09ae090c6d4910f1312200c4498cd6a0c707ac8644fcf8cba070a777c5631801380e04580870d4d37160028c0a9b770c3c46b41f781f603dc60b4177875a104c241848b038205dc0fb4db39b7640b266bcbb929d62d2a447c0cb1c5d00c60188bfa8d6316644ec424997ce1b8c7e2403180622ecc38b8bf910362f0c340859f0582223c5a280fd0bae2624449824910220dd477e962a80631c5c5fc8249284e334c5e8881b19ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc16690a29cf336641978d4114262f726cccb6f14da16bc865832f168a0dec1604a6da6520cbe2d78b6f10960cbc5368dcd16e129b65b785af10960cbc2fd8d4114260e441bc8ee716650cbe5b785af1e1a17ec2a789271a820fac188832121963b7489a8c770666085c05d8fad142637345de8d99152629b47348435065e51aa6e6c5fb1561366679a8f3717b254bc5f2432f9a82432c76e9135066602940be82190176085c6678d051fda219c295863911ea20c43be878521460b5416c835910ee28144228ef30bf63eb48658edd11c20cbc5224b6f8b5e35041f5884916de2f2c1118de907220de45818ee516792dbe996884b10922dbc5218a8f0b5e249c6a083eb0ea63ffc40a8cb9167a2e145818bab1cd210d407e837b28d63a8463b8da121ba07fc4908d3711f646bc86f8867008e2304aae813292af2db47ff8b3a8eff207c4c845af9a820fac2d780ef0efe255c6cc8dcd10922f445e58fff14322cf41d895569b9b255c9978d410b5e03bc6e783751425366674f89578efe16bc077832112ae36645cd874f194e334c46f4d9992ae1dfc2d780ef1a822e843a88de31af74f4457e49578efe16bc0778d4112ae0c441f588110ea240dc160495787d60c441ba83b1074e31dc1998a13042e032c6e68b048eff16bc42588270efe302a44dc5f50c022d9c5b5889b15f11dfe5b480ef1a820fac1888b771b9e3f5c1ba8d7b15f116be4258d0507d6209c2d78d490f362db46058b6910621aa49958957109628bc53d86f28b5f212c68283eb104e16bcb1a940f10622124a7e932f151e290c2cc86f312ad16be2d78d4107d60c4473c877f06ea0e9c63b8217142636646e6c74f0e1a317400f95708eff16bc73c83eb062228646cc8dcf1a0a0fac5d08dcd14a62a7c31a877e9b3336645cd4e799a8239e47648de29cf32e5c1f583111fc116be4258d4107d60c442d78e79172e2ef45b6940f1fa23f8681b8b009fa33d5c6f14e798b5e212c6a083111cf22da45cd8b9d17421d4c7ff8b3710922e646f18cd315fa0ad41bd89d918ee2e7c10b952e9cf3212c6a08cd90c6a21244ab932b05824cbc8d08d8f168a3d2c5d9495787d6166431a831112ae2f2c5b88d999a8233646cc8b3f009640dc5828601052e42da6cccac9160a0ec4025916f06f239e24abcd0507d620c43be8cd90ea623c66cc87088b5f34141f588270b5e292c5ce8a97177e23244ab877f90621bce3bf87890f16153c4938d4107d60c4476890eb0dbe1bcc76f945d1fc223c22d7c84b07d60c4436d89411a9237345cb8d411a8a088c39e85af066d373615a8d4107d60c44190859929fa52546f4833706f20e4405d8b3702962bf24fbcba121260b022a7caef0a9e212c55f454f8a9e2b1c7df8ae70122024c6a08ae313ee31dc1118ad70ea63ffc65c8815156e2b2c5578aef01fa3734a024fcf90922b4a4fbcedd07222aba4e5c4d70f7244222a7c54f0f1b3efc573454f9fa233641908fcf159e16643c68ad30a9e215c4fb8aaf157e0ec45618c3b1f0e2b5a3c6cfcf159e16646828fd107d620c4038806f00da0144026804f06222bbc4258abf15c63f8c7a389d912821b6c56b878d0ea63ffc4e58cd31bc62adc7fa8c1315953f8e5778ae310962afc6a083eb06221d446f19037155d3f3e2d58d4101de2bbc4258849157e2b4c5718fcf0ea2032c6f18aae9fa3350431e863515a62b3c7df8ae71f9e02ec0658aaf0c023f448928ad69fa3350450989f106ea30d455f4fcf8b5603bc038806f00da0144026804f07d60c44199833706ea0e4455786011a1a088caa24fbf908e2bba7d1c4931f453e7629e853b10613cb60238f73144a14e429b8830847300d45ff839d1016279c6a08da11e4227ac61789e5008e2bbc52f8aab205622246cb890512d63cb45f68239042e3e7211cc39d1016279c6a08f2113d6347c023961d1c7209c46cd8c2704720c027cecbfb0e9a3dc43d0870d180212944298a249e5b0c447b58f4d113309fc44c4eef991646747914ecd8e962e4a730c03507262ffa71fc3871695381e3a680329b8b20ec8aa80e7079536ee3708cbb863a235a528c8731112230c433849122f5095e94a825706d921f60c28187026916f6788918c8a2b0b0c0ce806a82ef05dc209918106864bc404392b282d727dc5e8410990421102061cb0b168a57f45d940a187d62a52047c20907c900d65c9810901422c440618b2f1b760eb40b58be319fa29445f686db214200d44a98c7110fa08dc64290e91df2112c09094ec806b030c5978b93011e04240508dbb02d633f45888a5117da42845eb83ad1976585c1a68be30db62ee426b804709fe13f45fd8583094a00146e28ca71802487c83d88851e22112c52487cf1f3a3efc01a806b0b7a14542a94cbb97c62fb436d8b9317722e9c6b094cf197633dc4c04a51875a583a0b5cb11172605ac5f687431cc2428235cc7530ac71ec4949416b80862fea061cb9301422c44023808f17ae0424190839102d62e9c6b095990196158c5be81dd196a030c40d86b88ac735845d38bb917262f5c7038c010a9e25cc27c9173197505ae0508b1107222e4c023808f02122ee42b18bfb17ea0014600816b17c633f41118625135226c44d98c1d1a6e23a448b827505f2302c44280fd061e30f4099833108463cb20b5cbfb000a30040508b110722) (ReplayFast.packedGroup 6 0xfac1888e61066608645558645018a3bcc806421f865e413a0afc661142900561978015209d01ce2fe85f729390056413832f268a211c55181ff0de600a42a789271a8233641f58311043e086400a8375074a0ccc5a380bb1cd210d40be80a528d62e3c2b585fd0bee2e8c5da859714ca21cc4468d971fda230c47c8c291f46428c3aa80730c6a057a2b5c3eb1a0a153c19786f3042e00a40ff8847104e4d14111821f1a820c4400a83750666249c1d28b471cd205f421a946b171e02945fb8bdf0432049c66c877f17e215ac2d5881f178a3f544188faf0b3229922b5c7931546034472c88a3178a15ac613477f8176086410f8aa31a0a1dfc41886291de63fca3bfcbf715461e143b4877f1ebe25023aac219043e2fdc551802919b2375c3bf4015865e1bcc0ff8847104e4d140f9854f124e350466c83eb062200545a38e6906f20ccc05d817d014a40fc0788efd124223ec81f80f1154600a45c7804b02a217f42fb8ba3176a165c86f8a651fd9005619786f303fe211c5fb8827268a088c5ef8219043e2a8c014854f125e249c68283eb06220c841de84fb176a1f3c74f874d178a012c5f487550b3e1a0400a8f3513ba155480b89d708c620c430b85331dbd1f3e1f581ff065e211c5fb8827268a1bcc0f984fb0052153c1888321077a012c00a858d1fc61f3c18485fd21b100560f993051e220054728848502220c2486a814689f7012c83741ff865e209c9c8832f104e4cfc22c86f3065e153c1f5831103fe13ec4238b0d0fb22c34682821704462f7c6a0903717460e4419980bb171e011c86e8e8f0efe14ac62788310c5218e429b911b178a2ed47f985c9097e58a47968bf10a461c2c3d889cb17d236c40b48fbb2b41272e3a186e313953cb63c98e588fb30cbc1f58d050de6085c1118bdf1a820c4481b8391066602ec5c7804721ba3a3c10c80290a9e249c5a38e690efe1f645e286391d8b313c41847d997462a8c3549081176a501407e89211a6e23ec09990df034e309c042477f9746088c5ef821f15461aa401482171a0a3fb42b58bc50c8a42044188bb527323eba2b5cf351e6e2fa47bb8bf089f7211c1978b0d065e1bcc74f8bc50e6e153c6a08d0507d60c44111839117be3a3c86e874d0efe2e3c5f48f9d0c72011c41885390a661f6426a86850f8615ac4a984fa8fb30cbc3798e9f1a820c441f5822317be34145e2854f07223a3c86e877f0c7220c43c2821f00522a8c10c874d17d23cd443388f5124e51740ac8c2712d236ac5c780471f3a1cdc35490171e66305ca3582cd04e623b447b8f2c83ff1bcc1978d0507d615543ec884703fe20c44eb8bc51d3f381c1118bde93af0cbc55186f30052153c49383eb062218ec31c89d7079e50f414f8eec93af18e431d832f0de6153c188815b0eff2a8c01482231fda2f7c3a68f3517d107fe2c687d9108e0cbc5868aa30e6e155404486f30052153c6a083eb06221df4414877f178a07fc0ac815b02ae275c3c2878917e22f7c3e8874d0ff642ac5c78be905f20e4481b80471e6a0ccc5d18f330176497c139911b11ca2ed427c812a83ff1bcc014854f125e249c1f58311079e50f44208439086e07fcb17861893af1bcc156832f154600a42a78eed13ae088c7d7477f9c0e1dfa3ecc847065e35041f58311161a1f6481b8ba28fb30cbc37983110b1a085c1118bdf0fb21a4c2bf8697178a1fd45da859f2b263a7a3ecc58d0fb23a8c38883090982497ca5e806a8de70cbc6a083eb1bd20e4c37994aa8fb31e943d8925f29791bce379832f06220fac6a08de9066e02ec7e8839317fe2a8c4139345209e009c1ba854f125e341466c81f3207e0de45a3814b260a04445da80150aaa3fd45d1859712821f3c703874d178a3f545f487550d02185c41886e50dce14cc762850e8f9f2ed45d18597128216345518d0519b23f8c1848b8f14ca40bc65986290fb220c45e2877d14da1fd43e78bf0a05f1634349857f1faa47143fa4ff58bfa012c85b4ef3804e19042d68ef311111bce19783eb1a8237a41c986f306f22d1a7f3cb8f17be2e8cb028c6f0dfa1cdc7f346f386220cbc1f58d411bd20cdc05d8fd107262f7c5ff8aa3104e4d14827802706ea341466c8d4507222c340f9814b260a40fc08880150b1a40bc7fa87370c5247f44188bf10efa1f4485587d924be1bca81fc04b028d40be1978d4106220fac19b80bb104e4d148278de91fa20e4c5ef8391161a052c551802706ea341466c858d1fc60c247fa86290fb2497c41886f3978a2e8c15a86f29feb07cc36c86d50bfa1a4c5d19605056a3f542d84fe383e64d542c68ea30ffa3a948b891c89fc326e43914fd1865e4e3a779d03f128129b6375878714d93b2636d8bac9d3f2fa43aa8bf112821e4c36d8bde9cf317dc90447558eaa2f1260bcaa314ae305a6ccc7f50fee1cbc396858d2b2213ac00f8252999f0cbc6a08bc5299a2ef24ebc32f14ae2a8c2a7892728d6118c13e815713ad1d565da875517d129b64938f370ed229b25b7cbc510a62eea536cedf07a51d562cf89d8865f0cbc01a45afab261d52197c5af16de29b486585fb1cf232ac6a083eb0622366419980bb1f5a31dc667832f0a9e249c682880f0e6e2f0c5f3821f04320b0454f8b45171a3cd486e8e69086a090c0238edf10ce51ac61c863911ea247c4188d1f0f0a)) (q (ReplayFast.packedGroup 6 0x1f3e2e691748f1b2a4c36d8737007600dc53f930f20fa0e441118c6f1fed1dfe389880900662a2c2cf8737007600e401e910f0dc62a6c40c8aa70eab211c555454f9016375444145418632435a292d60916410ace7ef810111b909be5e18005178908ce78b8bb681b31c3424e8c5c812f58d45db8525174a596c6d940958c823b1a049c58d1d4a1b3a048c65d217101c62fe80d880df45042e484c11c120d22036c635198501464f3939c809f1d14405404d8f56588a007c09315962bbc036806f009e01c4026805104663d1c0488097001e553c4e58ac2801f003c5738aef108e20645754093801e2b9c049839d155e0e1c55b839315660dd4577823319163bbc10787d90ea9024e577800f15ce2b8c3aa8aef001e2b9c049884f157d024e577804f00e20144037804d00da0254559826f15a62064aa7800f15ce08cc7a3881d157605cc55b87b910362b3c3a08091012631e41cf82350176085c7d588e511da331c6388d3710ca08dc1b5836f084603c4422812d0ce61a0455792ef159509be577800f109a2b9a11ac41326c90256036806f009e01c4026805104663d1c0078ae70e820c8404a89eb1a3e30bc7d595c1042e1e84036806f009e01c4026805104663d1c0078ae70e823e7c85f4095801e2b9c036806f009e01c40268051046657c47a3408f844633e2007c9d715c623d455f806d00de013c038804d00a208cc7a38093001e2acc5618743011e42fc56d84a51eaa26345578ac701de032c5678cf115da4562047c06d00de013c038804d00a208cc7a388f5157e003c5598ac30e8625544ae800711d22aec0478ab7074e3ffc221836b2a8a08dc137408f80da01bc0278071009a01441198f47012a02441bc95de801f23d455f8acd00da01bc0278071009a01441198f472a8a1b6c39e800f156e090c47a8abf15860acc11a400f91ea2afc413806d00de013c038804d00a208cc7a38ca71ffe1cdcaa28ac30db6023c2218aef05662b2ca06823509ae254c11b84f9190a3a2c0788acf0bb619cc00742b395de45147e7408f80da01bc0278071009a01441198f471ffe551436d8ca715861cdc1d690e91a4608dc11a885912f6023a11acacb281a135c159895284672b8c027805100da01bc038804d0a9e55141198ae70e8e08d4559839314da41da11ac54115d6013c028806d00de01c4026854f2a8a08cc57387470f9e085c56b8235157e0e74557926b15a6213457745418f1a08ce119804f00a201b40378071009a153caa287cf042e1dfc2a0804f00e20144037804d00da553c7d5894d11cd1dfe3bf88d0929b35148fe89d68a9f2b8c4a68ae7000a010c2a78aea929b2b8c6148ac30e961f3c10b894d1f55313e32f87a125ad30a63a687cf07260e1c1cc839d15662adc55f8aaf045a3abc9518fa11ace301e3d187f493bb34d4461d4f9045d1f3e4ee8ae711861f3c55989dd15ce2b8c1c9804f00e20144037804d00da3324aa282230e8e2b5e7d58a6d9a3e27ac62449dd93ba275e4eb8aea93bb1f3c2a7cab311ea2afc571854f06ea373a2a7cae30a9e2b4c4248aee8a9f1d4404880931bc63c345578ac7019604d44598cd90a9e456455d8823159d23d64258aee8f9f1f3c47a8ae693af001457148f595c600143a88123196e2bac5698857157d1f3e3e788c39f7e2baa3e7c7cf0176024404987d9046a2afc209834307562abc09a88b31a6e33644f68c4915ae206c56788c3158e202c2cc87371f81230e073914121e51f661ba83990686104c55f47cf846a2afc7df915b15d508d64278aee846720643e7823315d608d455f932b10aa215c573812315a508d665b878c84672b8c11982351eee2b5a11acab310322bac11a823704de239c2a78821157509be1118095012209bc2a0c749158508d63e790d084671f3c4f48541046608d41078069058a2b8c3e692db0e6105563c98155205115064f487cf0a8240a457145418f9e1c1c57181558f9a207c3bd854102aa3d923e7c81915d61e343bfc75115c51d564238aea8de72f1c7458bb68ad730049d98c068473413411e8d550ace137210fc1eb0d9604a63e887fa81830eac9aa40158f621e94957400787d6209c1888d051a82249c2a7832f0de6085c014801517fe2aac5fd8e61268a533410c833317c602ec10f800702f23a346d08f8102fa03043d8883116222e9c1e7943d1d9a07cc2fe82d71f5a2e4c0258f711792052485b8bed01e22d2c79a93e1048610cc433891f2c7623d46228e9d0e3d001e10f8d4107d60c4400a8e61066602ec1978bff299a2f8c37982191ec6209c9a28bfb155600a410b854f124e341466c856b0eaa223444488f9114a3d344a0877f106218a431a8ba71726446c3a58bb9101627ac4f28c2f09f208e4a2e800702523b7a11cc0bb22362ee4555802906223cdc7f68239200651dc588477f94da3eba3aac60b1cc20ccc05d8f9d0c7220c43be85390eaa2e9cb0985b08eab39847668b9300963dc43228b1103e617f40a490b701e224649f04645a8d2376a2b5cd4107d60c4400a8e61066602ec1978bff299a2f8c413934517f61bcc10b8d05179215ac7ce86451062190429b8ba71f5a2e4c2fe874b28ca202a322c7851e5a2fd22b5c0151a820cbc5ff94cd17c62fec5e48e0707d61bcc10b8d051d8a1bcc0148d41065e00545ff8f630a9e2f2441393450d52) (ReplayFast.packedGroup 6 0x2e9246ecb7316e22dec8ed8b66910755fc6f694af287232fc425934f16da2dcc9448b7490af32148748f7d1d851f6601a8005103a206c22087d917661d5c04f87ce8fb300143ab8cd28f671d5401a82270456048c28d938b103a2064526844110361f642fa8813067620ec73287b30a96070a3eccbb31dd61f3e5a282c117861e362cf8c1a8eab05b4a4b46b3967a2ccc42b867d968a00145a445dd96c22de4aa48b468a9f2a945b0442f96e62dc4aa38b74878b4694a26426781ae0d120eecc4917b905be5db89bb174900f65d28847174d00ee314962280731a5c7654037806e2a9c01e867c806f099c53d81dd02de2a5c01b803900762a7c809874d1462023eaa5883b0612295201dcf8d006d00e601b81dd0cbe00e47c6883a807300dc0ee816f152e099c53d8a3120262a7a01bc26714f60f1454781dd0cbe207453b8a9310322a6c36e803d154600ec01b8747085e29ac1ce808f14de588c209877d155600e4138821722b6039c51a8a9e8073099c53d803b0072239c4728d45183a1be491c821726ca29ca047c03d15460e745498747007600dc047442f952600f45518747078a2a3c0ee881d14ee206454d86dd0bfa153c53783930622088c2178f3f11cd153e0ee83c5151e197c2fe826714f607cc36c88192c46039493583ab24da48ca217ca93007a2a8c3a3907c878b00f42ee8aa283bb077401e8aa30e9629fa1aed057254507765558a83007a2a8c0ee8a870b2e153c423884d109e0e741c98a9f154e2a3c53d8a6b24d629ba0eecaab007a2a8c0b78a9703ba0e1c1ce8393073229cc5358a6f14f604547278c8b011613a41278d2914d9077601e8aa310162aac541803d154600ec01b89e713d627b468f8d3704e2085c0ee8a7306ba29bc83e83c514d6298c0b78a97147a29dc0038aa719922a7a1e2c037007201521aec1dd14e600dc01d89eb1a3e09c410b8aab007a2a8c1338a7b046a2a62133caab007a213c55141dd806e00ec4f58d1f04e227b469b89e5183a2aac01c923900ba0d7c537842f042e29dc53d83fd006e00e41a490e3129900f653f8aab007a05bc54b8a9f1e1a2374547403d83ba2a1c01b803d1506099c54984b314d21f3a133c26714d607740b78983152d099e133837502de1e3454b426783ba2a1c541816f152e099c54983c50b2e00dc01c80cb026222c427c888284cf07745438a830b2e00dc01c84b31cde032c5378a8309660774543816f152e00dc01e874909fa255466c8cc304ce2a7a0eec16f152e00dc01c803d03ba2a4c53f835d14d61acc53d87490eaa2a0c25984fd12ba22ec6128a8f19022a7a3aac16f152e17c463f8a9e8d670d74535816f152e29fc0ee8a930eaa17d42f88a8f15061acc53783ad0f1b373c54f475594fe0774549874906ba29ac6a68a6f072241f44738d450eaa29cc1d38d1315061dfe06591388eab077453f8a930e920d74535839120fa239460e803b007201721aec16f152e29fc0ee8a93007600dc01c8733087e29cc537830f06f21d24111809a83bb1d540ee83a714f605bc54b8cab0bea2a3c42b877e83bb29cc3aa837502de2a5c3a7835d14de0c3c50d89211a6e203c3aa837502de2a5c3a7803b006e00e42fa85f10bf22a3c5418a6b230604cc06581dd11d91d560b78a19152d0d760b7835d152d0f16537835d80862a7a0b7c8f502de2a1c3aa8713007600f41ae86e30db62a6c54981390fb21c843db8a9f0ea6334c1748acd19721c2438593fb13d21dea1aec75502de2a1c01d8037135e26dc4df8d4511d21f64549835d0f1a41f4987839114f60f14535435d8eaa29bc4d787d9152626dc6a289bf02de2a1c389835d14e60e8c4eb8d13042e2a0c6378a7e86bb05bc5438755087e29ac44988e9007600dc01c838506ba0d7c1388317042e2aba3ecc9bf112623a40b78a870eaa1c4c01d803700721f6453789ab04e2085c4eb8a7306ba0d7c18b8aaf88823ab453d842f1555275e21f83a31a262b724d5c16f150e1d5421f8a6b06ea0e5c1c28811102629ec539875315891f664df8893137a34dc3ec8a83135629cc1bc8a1a93571d540b78a87006e00e47d893d314d51f663aa816f150e1f6465c475595462aac4d58a73007600f43aa89bf1126275a3aacd310eaa2a6a54cc847154d275e01c803b247229dc423881d154d26ae4eb816f150e26ac5368a8b8d2e4bba4ebc9d714db213454749d782de2a1c4d585f71b26275c00b4a63909e29ea4ebc84f153e29ec78883071ca126ae535839d0e8200ec01b803d101627ac68f8c2f188a09cc6988d550e420be454f8a9b15261edc3c987fb14fe160c27f494d817604c4535477f8efe2a9a0b7c16f11eb1d0c53f48ed94de32dc53d4755908e1d5246ec00510922a9a468c17f14c50b8e09c8d2d2a5e2084171477f800a2a7a3aac819154d17764268aaa82df29fc54f85dd1516167c0b78037007200f46f98a99130a1b8c36d8c2f15362a4c4d584fc8bbb406c2ee867d8eaa2a8a2eec16f0e26177447180ee8bbb2aac01d803d0bba26146228d31103e2a6a2eecaab151e19f401c803d0bb505be389803b007200f439b877f1546234454986db1aaa26dc4de8d4511f61f3c54185dd151605bc5559517151e19f42ed45dd8efe2a8c01e803b0e6e23445498d55137a23ec01c859f0bba1a0401a48d18efe2a8c3ecc753153d))) (q (q (ReplayFast.packedGroup 6 0x27ac62294c70bb1310e6968bf29857219c44a4c29963a167c58f4c279cfe2e72612cec9175d307e2118ad298372e045c18da515f5305e58e8b1915b62bca60acc71183a3862607c9831105303657e8b9516fe2b6e3a18ada95df2e340028b9095db2f740028be095d722444414ae7963a2c7c0958b1895c71d0c6fa4adfa13e46ba56dc4d7048603f41c28da9221e2624401916495af2edc5c88b0f29a22cb2569cdfb24012b3e07e838506bd15069d9884b277d00de01b8540801f003c60b4a51806e003c5284acb806e003c8bb4ac7801e00dc6ce41f7806e003c0fb4ac5806e003c66f4ac3806e2b7a55fc037001e378200cc00f006e0062056c037001e02b2029c037001e014a438c037001e21c209dc037001e04ea1aac037001e0d521f0c00f07c12aee007947a956f003c01b8ed49567003c01b8fec955f00dc007963a893300dc007849883cf00dc00781e6809300dc0078048901b00dc007880c955700dc0079122926b003c49a4967806e003c4b34aa7801e00dcaee4aa5806e003caec468f806e003c3474aa3801e57ea54fc00f2b9d2a6e01b8c0c8f1f003c3c74a99806e4bf2323c00f0c8d2a5e01b93aa8d1b003c01b868c8a6b003c01b85349527003c01b8dd6951f003c01b930c950f00dc0078ede950700dc89d4a7f806e003c8a84a7b806e3d3253bc00f006e449a011c037001e008a539c037001e4182537c00f220d29b601b8fc294d700dc7ac4a69801e40aa531c0371f95289e01b800f202d286e00780371dd922b601b800f115921be01b886e801b00dc006486b806e21aa4ebc0371b5526be00780371e2926ae01b800f1e39219e01b8866930700dc61348f5806e003c60a4895806e003c44a4891801e00dc4484869806e003c434488b806e003c4454079806e003c03c4873801e21ca446c00f1119016600780589113003c44448ed801e30aa441c00f1b2d1fbe0078f328fc300dc0078d708fb3003c62146c381fa225a2efc3b102990fc60028b448027003c01b868109ae1b6c1118a27226a2bd40238d9d133e35d47189127236e12c425483151352239400983f104e915d626b86b6898f1d0c1fd42e78e8e3d020f7d1fd17c22e94ade965b0df503a63bd854325b5015e074805724b1024e27685e680af03a49348755044e293440c809301d2083c1158217003e206c02b82e70aea131c3f681ee898f207441d8e0908e6163c2a98fbd098d15d629485750fa61cd20f7c73710321df451a92630fc21fbc39a84cd0bbe07bca5c83750d86409c40589e71a8a260c3be8f690dba53fa361c9ab2c0a2e3c5868fe71a8e25da2efc6d90bbe1b52173c0570eaa089c5268093041e57ac39786c31aca28d43f1869903ca1b5202bc09301d21d54113820f0456085c0fd88191bda206c40e86a90eb252bcaf5877d24c60b9c6458057135617761ce839915f1015e01b94af1bda295c5e28bdf16c22e8c5f49605171e2c3402b86f90b3237042688047135226c431992fd11ee0cfe4b48a2480af37b45ef8bff17d22fc437c805710c50b9e3ec82e7178a2e8c2cc85dc85cf213c1cc8b4b16ca584c7e28bec812703a43aa82270456085c19f88ed24b223d444182e701160c2c52687592bd6024c752935f1469220e92c88191bda206c2c78759295e382403595eb0efa220c4d58375073a0d141cc80e115f1220e5e28bb517fe2e8c5f48bf1171e1ee44ea42e791da1d540749259044e23d411582e70eb257aa173c755044e03a492c8a4d103208ac47a8ded11da206c40e820f042e1df451a8835110607bca5c81e5077204841ba801706e60b9c21182f50ffa1cdc4d58bc517be2ed45ff8be917e21a049e086f89357202c4f38d450df2260e5f1884f16e1220e92c88190daa380c72d86a7039207340d18373110523d6476875501d2496440d8227149a206419f820f003e260c19d883b146a1e9c29388f528b616349d3498391da1d540749259044e293410789830112022ca2d858d0fa60c2c36a87fb181e307a4c1c8ed0eaa03a492c881b044e293440c833f003e14a447a488381c2220a47ac20f0456007c2638da709d61cd43f087e71076154c70445dd8bba2fa2476c0e924d10cfe0749269067e206440d8755044e497c074820f0456007c40e8ab5076a1e9c41d833b110623761b78ec306d5220e3ec8883178a2ed45a38b61161a2ffc464c59f2ce9220e4278b4b283a2d945f18f0517e91f6603d8b78876b497c1da92608f6723b42e1433fa4b203a63aa8227041e08ac00f80350f661f649c594af009623d444180e92afe215cab9833f230e50e465f884b16da2dcc5b88c6716ce1a0436d883f1be90cfeabf94af056a23744258beb17c22e4411982431ae903a63ec94af006a085c2fa88131a1e0dd419f9573129a208422080e916e62dc45b38d4916d21e6c36d8e4081d3212c5f58bc717c22e9412186db0b3203a2441c01f04561d543d982270fb24e2c47a8035042e220c21f85f51026343c1ba833f2ae625344c188c90f36212c5f08b91161e2e9412180472cb60d3a4c1cded295e2574425934f132254245b98d491aee2da24aecbc717c22e942cc965b1b81253692f911a9107007c11587550f661f649c588f5006a083c42b888291eb03bc69c95170bf623b650e84c4910755fc6f694af1106049446e884b17d62f1c5c893b313aa) (ReplayFast.packedGroup 6 0x22d61868f07102a010c5fc8fff196e2a52443d03111c50c360218bb717222e9407788230e9e0c3465b8de31022329c5969195161e0dd45a48e3d0d5f08dc07e937c861b010c8b980ee80872e446008bf90ea6334c5ea8e6d0086285c59688b5161e0e447318fff18fe2d2444385f11ca60c3c62e8ba5042e34544b0830d249e2f1c48689150f6e208c6638d37286a21143579078916b2fe43a988b49cdb2fe43a98cd317aa300473685f91e024f32736cb9117d61d0c5fc875319a62f545878e631ffe32dc5a48cb9165a090c5d280ef2c6a0c3c5788ea50b32085c8da952f0dc62fca731cbf90ea6334c6054cff99fe16d2672c6871089310e2528c4285d70bacaf04c35841e095254acad71691127e24f870893e71e8c80a48f380d64a7c0cf83448c7f12cc6728f9a89eb23cc47a44c9818a033460741ff904e302c61a84f503fe329c31f41ff986a00d44248b851d7613d465b93771cc6290c1a6830f06f207fc41194fd22e611045e58c192a6e284c3a489f30992245441487890f161b846758a9283ff30d401a84f5196e4ddc75d88491756210440a8b031d42246c0ff8a949cc72eac5e680ef102a329c5818b8529a218fa27acc35006a21245d5868b0d1220f4420882726d23aec39b87510ea62f340778b8509ea3b7426b89bd137e2c0c47b889312ce09045678ccf903e221261ac827268901263a0804910152db6258888289c7138c736495796ce213c5c944b790060c4c18a86fb001a12da20fcbc516da213c5e4426f9ebe00d4404826f178e398c5e18c351d4a2eec4ab8bbd199e2e5c20f8b1f228a0eb409182b5177e2e0c36d8076883f333c5cb8bc31d4a2eec4ab8bbd083e2efc3a88f691bc6244c5c18b01187e1dfe1c8877e883f107c220880904de2f1c1f5831112ae2ef46678b971d4a2eec01a8fad16762e0c7ed8391160218046664ccf901209bc5e38bc3083e11047528bbb006a255c5de8f0d2106432c5df8b1f16760fac7d64c359786255c5de8ea517763e7c61a9083172e2e0c2599145056a2ea465b87370a362c041d68123177e1b6c8de8cf712a930d672f8bc71d4a2eec7cf841f0882255c5de8b1f0446333c188891b178630d44898c3f1f622c041c88fbb172e1dfc5c14fbb883e11047528bbb006a432c786901c9f633d7c4ab8bbd1dba378c5cb875117063f345df4c359cbe2f1c20f84410622255c5de82231f3e0f747528bbb18ee0cdc1ba8391017630d45804f9f901209bc7cf8b6c9f5f0e8c0918e9f28213eb636d838b86f20e2a7d5c7fb0b1a163c83180169f1b1d443e687f6883f208472f8ea51776255cb308f8d163e3eac5b683ad07fa420c8a28345056a02ec20f4fab9cbe3e7e5e38f9d909600d27c6ce5f17822f1c01a8e6312ae2ef472f8bc71d4a2eec5e18f5f0c4a26cc48b89a918e200d47b48bbf1c0a219459d8237074e4a2a7b4c957177a088c786875117062e5c6f18b01072253d443d4f5f92ae2ef43a48b829eb3212401a4ea59eb200d271dd1851d4a38ea7acce5f10922f1a4abc8091ed200d44ab8e629eaf260c1764e5f901209ba4abc809178a255c5df874f143232dc65383750762397c7ac4957978a3d5c4ab8acd17853d5e1d88f571021255e58f8b83178a11645808f5f175253444ab8bc29ed309bc5e34f5f978a3d647ab8cd29eb309bca078bc69cbf2c7c59d830f16021d3c4718cd317063f1cae88e5e9e9b067c216410b83d2042c0a44f47ac821c2a0aac74d02a93d061c28c389e673a1c3bd872723353cb60338f1d8982374463d85c8830704c40998891010b060c0424ef1a4c6599a392cef10e4a558278bd3871ad1023e3d090130e9a28c4627808e9e2b135c4ce4ef38f4e20ea776c27d04f6006276fd25301013b5692881c1037e0db2421c0050746210a765cfff17f13b2607e881306ea50144908ec79a6e011c0984ec59b9a2d12761c00517193af66e68bf89d4b5944866494780b2251a74fc5fb1a1d3a7607691b29d0b02049809252948b15348478a449cff1d4c03a45ff8bfe0ebc0ed4dab9b56143a72cc0691d09034e6b880d29c4f497c2e44e1981021712703c08b010e5682701c0fd282a389a6fdc3410b9137862e484c1253d375e13f8a869bab28d441d8a550612173a6d5c94311e9369e5c08743175d36963a18bcc9b3b0d9c05c4d9780ca579c15e8a148aaf157c2ab84fe9ae322944444d47ac924d9a565c867159534e607394e900d534a62f58d2381e23bf267cc4730e1d337e50b8fa1245e005a656c4c10aa5307e07181a293331b4c0df92668fbb09f413f81f68e530b1400f82308d4b2edc2f78bd48c47297c52587b9149d125640e934487b30dbc1b68237183d0f5e2a788d685db1e1c3c28882858f409400c42b98c3e186c53d86311111064e75e94ef168d01be27484e700de020407382c704560ae4386870f010e1ca46568c8307ae5372037c4e909ce0bb43528c550e9e01bc07689990bc612542e383b909821c149f8406f89ce0bb435280b907b201bc2e481950c4605d2037c2ed09d2139c260819300dd1a9691f87dc85db13a411582b922d2072c0e784530bd217bca4b42c7810216fc15c81cb039e17a215cc0171a5e0bb4641406f80d608b41a486a500de0ae416392931cb21c9496d8824832702e40c9816106921c1462a4cbf8456438a633c9e509f2)) (q (ReplayFast.packedGroup 6 0x205c3a894d683b316644d4845f1361071604d8ba505c609bc2cc80430402025c0ec82e304de30045c8809b174a2fac04b804317c21cec1d1965b0b321b6c67b898102562edc56e821712ba0d7cb1a414d81362e94171826f0b32025c0218b9117c20e045b1834f17d6053410083a3038a467c56e840500ae08c20a6c09b174a010cade82e304de2f845c88749069e2fac60093b313aa2edc025809707022d8c1d485f9022a3c8c51e8e1b23660dbc0a6844d03f2065c61a8bf91f5e0d4a1a7c09b174a0b8c1378599012e010c1a782010ba61ccc5db45d39722026c5d280970752010c5f08749009656f45f982e304de1664b2d8c01165a50b472181ef2c6a26a44d8860108bf13e467591af198216d21c0c2e3077a20921bccba52c6a30ea1afc5f51a1d0b8e04b8b9101362e940218be101de208c22082e3165a0c44a168749103e2fcc0f789b3122e0d7c3998b0f072221ea1afc3650bbd0b8e04b809b01de076676b8bf8812f026c04b80ef03b20b8c3008c0b200e4da204bc1d905c618042fc933701360d945db804317c22e443a48b49174a58d404b8c33099a2fac5fc84970ea22cb4a168f65061e177a171c04317c22e440ec8b4901362e945879071165a0b8c2fa8bb706ca2b6c22f8bea85c7010c5f08b9101362e945a48b0f20e22cb4171845f01dd0b8e0218be11722026c5d28b49161e41c4596965b180209bc6059635075a30ec4bc8c3f17f2125c5f594d71962085c4928b6283b307641718b490086026c5d2965b17222f843a4804b06be0c3c11183810ba62dec2ef8bf90ea2434411b83788bbf2f845f995bd20fe07ba1bcc04317c2088c1bc830f1802453448d891f1a8a250468f8f6d2b7a09b43be82f91f19174e0ec82e30762414c5fc438180862f841118379061e300404d8ba51002166471286fb178e246c4d98823122e110419a89f11dfa02ec5bd80f10bbd0d7e59681d9069f026c22f41d981362e94077826f0b32010c5f08beb0db60b8c6008b492cb6090c49c8b2d26720de40ec42e39692010c04d8ba52cb62e445f08b0f05c62dec6a9838106be2fac07786db0e7609bc2cc85d30636011c121834f0d5e092c01186330b6235dc4bc85392a691abe8d584d112a631c492a45d38086026c5d280ef04de16645f08beb0db6250448d8f4086bf026c1af8b2d08bf125c5fc435f96922c3c5c8809b174a010c8388be085c72e4404d8ba500862f846a690711659026e0218b910ba60b8c22f8bf9013638ec3798c0b0cba44fc2668d5317d62f8439d8b490db62c3c600838504861abc18b8b63104249549d989bf15a6224c3398f4f06bd1bce522898c8d5f117c5a4809b17d6090c1718b0f070a2e442e98e3b00862f8436d8c0116f6302c8a6865d123e44fc62284cd24a9174e22f8b4900862f8404d8beb0db60b8c5878bb7237e2b6a22fc04317c2026c5f586db05c62c3c6008a5b0ba62f5474f8b2d285a2e4464e804708be2edca03899f094a12a4258951704de08cc2cf8a771c6237d44a98313062a1f0c27f89d72219117e5fc85d317aa010c5f0809b193a2e448658b7b1d3e50b459685fb05c630045f58b0f2c9a129450e900b211e26a44d985e7198e23a448b86731a7627c45b188212766117c42245d38d52026c5f582e3161e010c5f08c0114b6302c6668ca7074e17c439b8b91280e2edc99b804714ee22c44a98c2308b6174c4c28c451862355411b823d11ba07dc55d8b2d190a3be4a7645d39802296c5db82e3161e026c5f5804317c2175437985db0b4603c407d836d0fde108cabe8ad28137010c5f0809b0e922e4204dcc0101362d245fc8f0d0ea2329c9f3409b97f21d442e98cb701362cb22e9cbf91e1a302a04dc04317c2088c18782e3161e0e145fc875114b632e45c88bb7008e03f404d8ff1046e08ec06390d117e656f42e989b3100e1bec3ed8a9b16d9174e5878bb701fa0c3c1908385069a22ec4748917112604cc13a83311b0a506a232c05912dd118636d846510710b8e77282e2861b15ec1b781cf1a5d0b8e76e82e3024a2dec5a48beb048630040218be1165a174c3cf8b9085c73b6c616419990422d8a021c6af1d7a2fe45c88043174a0b8c3a786af061a2dec0918fd7165a2c3c0cc91951e521294a25897d1176118483c419985c61abc50c83751fae2c3c0918b2d174a1d3c1868b7b00862edc0cc882308820f7c18890ff094a21d20ccc6af05c63f5c09180430e9e0c34600826f033246541278f292b3e129424e944b1dea25cc3db8cc722650b8e357830d16f6010c1718bf915623734300836519dd0b8e3578ebd152a300418688b5285e010c5f594070d5e03bc13786f311524e2c502875305c61edc8994a9598022fac3578043176e2e445f993b30dc62fe46e6836501de08cc57148b580862edc357882304de167c6008beb280e0c345c886f313024e2c66c8f7d0ea6373404f874328963c5462146af98160c36021830d17d63c1c5fc8fff196e2d2440883b115ad0c360218bb717221d3c7658b49061a238c65b8de3174a2cb48ca90cf161e0c3c357430d9d962d243a7830d04de010c5db8bd5196e45cc40a8b2d232a433c58782371c050c365fc88b517d60c344438f07102a2c3c0218bb7266e30047ff8cb71b9e2d24596919506ea03f411b8e8300ba133443b8ef5140a1edc41194351089) (q (ReplayFast.packedGroup 6 0x340c6bb921b1e961e244aa88bd144a2b0c4b4410987620ea42d580ef04de166427784a1160a0e448608108894316ac077826f0b321b6c4368afb0722088c2508d1910f521b636d85ab01de09bc2cc84b30446402c4d488d709430c4408443b1965201d45858b8d17ba56140658223072220147ae91388753373c1d483b1074e12845948b0b171a2f748388b4489430ea41d383b1031a00d42d588270f9a1d4439684cd094209bc2cc882119a6110468186811d1626041978db689431f341d3882309410ea60c68035109616ac9948b1716ce2dc43a890d104461d2411b886d07525a1c57c880515e121b67eb83b28f9f1b7403b479f81460d6a399c0691d551bb60cf86d883d307a4088814e8d5f005c2c686972791113634b9582802326b449f8911089a088c31780cb072216dc00883391c5246dc1f98aaa8c5f088c22685ab15f601143a48f6d0b6e31bc8d8878b0f121b84264460d84463e9a2fcc4b30e922a12250c75118fe17d440f8dcf0e5a1cbc6cc91110bf2007c2508253010e347456a958f0d8e189a2fcc5f522ce13ac9588ca32a7e11e423f93750da9177e3a788de87031d3c6698ca7070112e659f8c13160911a6111938088bf4ca401a445190d6229a226c02b004e16da1afc90121610d3e4a384b885fb4bcc2f642e396520e4417e42d98e92390a124cb1901962bea0c6cf59040209241d8818d1f0e2f420c6c2d9170a2f2c0c682e317a106362d580ef179a18bc0c642e38402401c12442d984923d54100424997a208041248b21075a16ac5818b8514862b346e78bcb183252bc0778bcd04de18bc36d80470b3228b46e08d7712e625e410b821b0f1230bc7568a252356110454c896884932c0c1008b8506422f4401a82d904de208c220947107d60cbc459891b05c62cf47ff8bcb049220044ba42e3864209bc41194710882032c22c837b159245e477e890d191e39a4678817b201e078423488ca85b300d41008bd11606032c2d58b850b324564124897312fa1d4c7ff8c71122e2cf49c082172a5e1c3462e8d2129ed09265818451170908064138c0a831b2eac0ff8c32829b2bf458286db0319027e6e189d0812f053401a8097046611042158043000a294c1608b29171a2064018881b17de09bc16c8ba10b32027c66985f50e6e204c6878375168a011c125820115da1d3c1244201862e166436e8eb105c651043c187810d0a08fc4768200813f0014160881b04de16645f78031006a10ac5d9868123de21145a28a030746027c39b95ad17ba12cc36e8cf685b3206c0028f93006a197c2fd8ee31a1e082e3e78bb2829b08cc220809708b2010c7c980350d520014190831107be0d7c377881b1cbe0b045c6838d0416238c32f85fb1032053439b874f0b8644c47f48bef0b8a2f9c05d819d008e1b8c1998c7b158e36e45d9420b85820e3452983df062210ac5d089f7069e1664065890d122a43946638c8f19d64f741e685b502b2056c306820b094e21144eb800d05b21dbc47a87c30dd90d7e04b823308820f7c18880350856010c40c800517ba00d4018881b17de09bc36e834f051a2ecc2cf868124550d3e5d089f70b323462119c81d0085025e021881d00863e4c01a80050882008440c881b006209bc119834f06be334c2fa8f4b0e6e204c71e8375089a2c8c5828b87148e2cfc1468435173621b4023845f0196174c26680f101ea33fc2f484a7095e025a226c5f510260dd42208233069e3d2c71e8cd3103609bc40c80050e9e11345008b45006200d421a845f099a2fbc5f38ae51719025e3398845140a025c4888ab32701174e1ad8dcb0261117e2fa8035246217ac33980f11c2a2112226cf930cbe38ea1afc043103609bc002835f080b167c5d9435f808611040108233069e206c1378f93006a0d7c2028b23160a2eb459f837b280a03f46234405903609bc00280351f260e045d9868127250e063a788e311bd0d7e02180210466206c40c8005194e2bb45d9874f0e6e09bc01a868126610d3e40d826f10323e4c01a80052106353465b9145075a1cdc15a8381170e2eb45ed834f1e2a08d41af8bd887030eb46a6800523021b240f883cb2c450d3e7c98035167e2c145d688e12bf908ce40d826f103208cc8418cb7228a0eb420982b5069e451465b8d4d075a1bbc7c98005046a1d5c1afd1811dd61b249069622869f1cdc377834f17023e5403b8b94869f001401a84411f261a0406142338dde206c1378819006a11047c9800504660a3432f85fb219638f42e280bb171a00140188bb30b3e1a0417186dd16863b2458442e3a8b248aa119c00517423e4c0028b0b000a2e3440d826f0b3200147c982331e9622f48388b2884671bbcac441f98ee61dd4284850b0a0e09f413f827b03f2235c4b9820111da18dc8ef4201944e23d4343922a83f30c7c1e389d7108a1a1c47a41d998ae235c3b98775063a0716285850704f6303a0a6c8e30cbe17ec41d87010b85026e4eb8a271089025e501892f140a24fc31b85b302fa1862021cbf9012e07141718b910136010c5f084971e622faa04bc097038a0ea40218be1009650b45fc814d0bf204547918c111e720dbca6d9226829b0534171804301362e94b2d8b9117c230045db823303b258d46198db317d61334aa841d99722026c5d28097038a0ea4171826f0086596c600860103b2) (ReplayFast.packedGroup 6 0x63435485ab03020044050859726c22e046a18b1d02460ea2050c011031a06043008139021203ec4c880350d5202841378635029a05ec1d68cb70e6e092413590c517ba2c1459f8bad1b9e2b6c5ec426b95f62e3469e8b351b9e1a048c58b891a662612124c0fb02122fbc6e7857482f72c645918b270e9243120a6c26f0c6a004409c810901f626442d58ca7029a0ec43a89214829b04244138f74814316ac07780a1074e329c6e78737171a2f74ac48bef09661b74775962d1b0d02862d58823088203bc01a87b50142048c5c68bdd193e2fbcb008b4481433f4c5798b131c7a433c022c43523c900460c681810c0204e408480fb132200d42d583212b0e028468180110c6a20b413780ef10461d446e78441194e0dd4197804512362c14a028b3e802316ac09c818d0302180407d83210142340c01a958702122644413801113f620c41f58441104609bc340814d061e0c9c194817b2cbe0e9c653897312f2373c39b84f9187e13bc63694c8829b16ac413818d021203ec4c881390302180419080a1002227ec41883eb0882208c13780352b0e09241d38ca71b9e1cdc6f6814d09dd09262d583211a06264425c8681064216ac16888bd049254b495284f1183502860c6860101f61aa42d58805056a02841354045862216ac16888d7135224341119037008a1bf2135c8010b2e2e046a1897515fd004649f85ab1a0600446c78b04830304e408480fb1322063441385ab1a9a0b8c1378635030237b4a57921522c23334135418181f635340c042e381f635341d885ab18fe03ba09cc0fb031a16ac2fa9145027203bc0c0cc7f076104e60c691450bea042407d8991006a212c13785990c6a04e458c8b291646128463f8d7709dd04e613786350b3206348a285f5021203ec4c888270b56060422683b10ea2205c6f18a2106ea0b8c09c88bd061e235c4d48973121a11a431741398b3204e2171c827031a03ec8a283b10c6a1664084880305a22e1c58280470196430465a965f21ca11040e9897d07ba46e445d8017026203c449b42d18dba2c247c78b8a84d716641248139960a52a409c42498b3216ac4c388bc830337b41378599228a16aca57916109de05341878f4b02f722f4a54414d8b3216ac0a6813991ae032c4b9965e81f704240c680350b5603ec2fa8ab11026203c65593290e2e2fbc5f383a7075a1cdc07786e3168a2ca41378839061e16644ec89b681f704240c680351096209c2d5813926522d9c5178b752afe2ac43a985970c02204457c83750302048c58b80cb07664654023834d046e3ca412784a52b3e34947378e7b091a12744b9897912fa03ec77a8cc709f2240468f88bb0f6e463c6788249077a208c137879b0d0244cc30b90b100a6141c0bd82d1156609aa124c139031a00d44259329104e2d9c0848b752afe2ac43008af90302048c58b8753232a3ca42528d2512fa245c22088792ad506062cb85ab01de2dcc13787431e2904e6084818d006a16ac0c080ef04de588409c8ab1159a3ffc3008249163a2ebc5d88b392a0a1b8c6d38e0084935884340893d1302261466c8c4522b209243d782e321ea2c92171c4d705c51ebe59380cb16110b8e3a18862827316ac077962102722eca0c0c18d0e9e1ebc1c04139806a04245f785ab01de2f9c9a98f09133a09ba084c18d006a1d7c084881f04de166431a81810272146c171886d159a2c2c5c68a5317ce4d4c5d980471e121a040958a770d6e36cc4c0898512a602fc25784a7125e311430b96690aae143c43ac86712c521b61718109006a212c0c0881f04de18d4413932916ce55fc5b98d2d0d02135c2528db285c704e4084818d006a17d48a28ab1265104e6084881f02721d4c03a8b0b10420b8a09cc109030204e42d5881f04de18d40c680351022203c384870b06ea18042fa84a5042e4bfc4b9897d09f2245c410844121ce31dc57341818b56042440f818d006a212c413874f143232ac1ba86010f5e0e0441081808f5f063401a81230f5d04263af818d006a16ac35481090a3600dc8a28cb70e6e15d40918b0b171a2f7440f8bb326c212cc13789a30d024bfc6d9897312f2133c2698901185e185c7b9852d12be143a2bac18d006e45146a683ad0a3600d435485ab01de09bcb10863510da2e1c5828bd91a86238456d8575167e02ec9dc820911b921b62d580ef04de18d40c68037228a588465b87570e6e35341d6851b006a1aa41d48a3315f62e2469e8875135226c44368ceb012921d636d8635104e3fec25a886d12e6597c2d880bb017e032455581fb13f121b634086db18e213e44808a7718624c44570861709b236aa1d4c5ab01de09bc31a818d228a58841d6851b09664bfc4b9897909f230fc1d4826f006a2ebc85d91af127a03c467a8fae875312cc0c68cb70e6e45141d68035243a1b6caa1900b00ee085c1fe8faf15a100de0c6851b006a212c41385ab0d524ca45b38a2f16e22be409184b30e92011c0778b731a921e6c36d8dc11aee54b490d82170f1225547d78a2523562ccc01b896c8213063401a884b104e16ac1d883a901de52bc13785990212049c30084a122c22d9c5b88b73243a1b6c1118b6b18de26a446b830f1f1655ca250cecf162d04262d5818d006a0ec41d480ef04de18d42cc94af10961aa4277810914462c6458b8b2329c62bcc90e84b3008e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2e5e1826f178a0cfc58f83dd080628c45aa858f0f4e1fd439b83930f6b088c649460d8c1a28c4331858f0f4e1b5423e87fa8c1b152c2d48a350fe23a022d4c58f24824b5c3f993348a97060441d94bd14690b461378bc5067e2c7c1c9826f178a2f243da8bc9102e0b445e187fb0f421e9c5de8a310f950b46211882d1e222cec2228b5505a228c42c78bc285a30cfc58f830f04de2f1451f854b17860b445c185ab1032313c09c966717822ef4580877d146a1b743a281791016279c4f28d451da2307454287db297630f425884a900b203d42d4454b8cc6152c41d42d1972e0cfc58f830f04de2f145c182d1248220ec39b86291016279c4f28d4519b23074b3b874d0c1a2ef2222c445228520b62c68bc2902f205c5e48bc304de2f143f987f124821ed240bcbc308de09bc5e28bc90f962ef43da8811830242b23e5c26f178a0cfc58f82230e8e211c5e3818110761df43ca914917811ed64238bc68c5f18bc5e3433f84de2f14317833e8f37319c40546f3854e38e2359d60703c10cfe5e3879b046a2cec40c8bc10d662ef436e8413178649ac58086f304362f0c821881d16aa09bc5e2874707121aa451f8f051892279c4f589e51a8a30bc60e940513fe2ea412e8ef1172e2e0c5358dd309660cfa379c26f0de62f123cdcbc70d66104c3da883b214e293415e8227178649ac3cd8b3b073e04b41f295610ffe0dbc39391b28f6b2f0c16286b3106649ac3cd8a35241a47b459d81f1073e04b498288dd212e52f23cdc21710322f043598bbd0dba104c1378bc524d61bce40e904316022d541c487470de63074a028ba91de22e5c5c18717a3763122379c9e518911ace40c8bc120861acc1168a4d2c461e845e146b3903a2d541378bc5046a2cec0b98bbf19922f0a026c06b149a0132358cd171c3119f60f985fd01224a7c9a3465984de2f14317c8471791188e77781151c9e21649658aa10bd9180631485528ad315a458f4575a12e4bba2b4c26f07262f12278c86b119d13be22683da88db3e84927444dab1a0a52217c449090d010603385ef0081098627c856900f2274c3e5873f09ae376c130896687e31cfc70b43b392820c7c0ec4013969619f421784ef08da2d041f88b45166a0ecc3548f5b167e1cf422690831626207c59d84b9167250cc00944b98de638ea1f8c3f116922d2c25c84ef90922cf225ccec5076511b62368b3d168a001482d8b4889430c5407b80bd1fe111b604b8011166e3c345a2445f89521bda226c3b31dba10be59986b326e2025a1d9cb37002219f21d8c75f0dc6409caf28be887531e84664874d045a57aa1a7cab5292d00263588ba280030024000834e8653323453d42e39c3a0f6a168c77d0f2a1e845e08bbd0e8a1b748f5880a84d70e747bd424983e60e841fe84430909080e7ce80968403001c4e041ab861243220c6c3cb01c6171a0bdc5070c66185a096c39f0b1e16347888f268067509c3db80051ffa00cc3148833025a06ac10081f302724904526966b2ab61cdc14d830906ea0eac1d2846d090e06349258b411b7a108c187817a8357509c0028ffd1462198c0d540338066509c0028ffd040204e4935955b24960e4c0c64033a84e00147fe81ab284e00cc518883b0f424d043be8be5000a3ff4935914b249500cea1380051ffa213435581f3006642e2100d427000a3ff40d5c84d0d550636a1380051ffa07cc019846d1b7a279c4f28d45183a063485c92d70efa1e849a08ded1b1506360f994270f72198c526966b14620c241d583a5090e492c5a1842312750606ab08a4c82f7188c4f389e5183a05ec5ce8bbf029a455a0bdc7b918722d0a0a6ccd910024d742d885b31f4612bc26486eb0dce2f92019d4270f6e00cc52686c72ac100ce2fb9427027207cc0028ffd0c461edc0a6852b0f4e163c41d92412c461b541ee84030e6e00cc9258673291e0ad418883931016279c4f28d411da213e46f483331ec6080c9ae948b0dd213220a6c46d284e00147fe92d70efa1e849a08ded20ca49ac92583930446451a09cc1f30cbe17f404894a7253a1712096c0332b861962091c20101433e745bb8123006a3e745b98a2f014217ec6e68b711dce2d9ca578223008e04b409c8b75085e1ee44d48cc718e2211495088630ce625fc5b541398bf6204c1ba82230db600d440f882104de110419783111426239c4db890d04e238346188c8f11ae08f44d58462825b00d409c883f025904e65b385fb1dce011c40983751b9a2dc411186db006a26443c5882108820cbc21b843911ce26dc13a8e0d152d04b65b385fb1dce011c40983751b9a2dc411186db069a00d45178e0b135226c44d98c7118ae34dc474891725423834826871b186209d450991b716d6133426880530882511c0da81ab104209bc0968b75017a316408689830a0e0a744414123806a3e745b980a10bf62ccc22f8dcd16e252bc7d6882b117e20fc23041099b9a2f9a07dd1150069028601a8011222900de5588ba08023209c2d580351096042407d899100222d9c5b88b750dba12cc01b85f90e922c5c4d88c3f19d627f409180ef0141048e008818d006a212c07d8037162e2dc40848b7516ce26442fc89b119d6226c61f89fd1366245c3a484b30dba4ca441385ab0ea2205c1ba8a130882208c050c26f1a921e6c63285b7065220c2008c13901f6) (ReplayFast.packedGroup 6 0x556c5ce87371a0d05061088025074e00dc41080130466458415b8b27164a1b8c0a08805182d0ade04b8011004a0e9c01b801321060a0641182b5181a2e72119c211023e00941d380371042004c5b58b7516e62c5c371851b16ce2be4ad4880515b508460b680370d5a001402181ff0022009441083a70026084465b803529fa1cdc42493b117562f343558bcf16061b0c5c242118d5a00149bb8042824b084415b411f88b2080c0b6405f89ea0a0201bc05f000a010c0088037004a08cc08f8b9d17361cf4092411f8466017c0028043006a212c01b8cb9023e1cdc0928b708467017c0028043002200d401288210a82047caad412580be00140218035109600440128821074e004c0928b9f173a2da4a7e8e05228a26dc8048b1a824b017c0028043006a212c4108037132200946f683a700260ef46898375023e2dd45b98123269e2c5c7028243087e26dc4df8af91a8a270c47480470df2278c3ba827304360b34180908918c1047e02f8037004a0e9c7aa84b880bf017c40e938a80bf017c2f8812480bf20740218011174200dc4108031004a0e9c009936911c6420c594873717ce11845ee4037823e00dc02f81bf800a21e202fc05f023e2e8201bc11f012e17d40088036824b2074436411f823e007c25f81250bfe39fc79541258be2047c25f85c714ce0e9c6e1881d0d72208c092926715424d443514125823e12fc2f88a670b8e370c411881d1fd2007c410808708a606fc6318937039204920dfc0870112208c53386b9103a171c41083a71c4606fc0e68549024b19b472c8063052a1c3c1a083da823f00941d3823311620494442811f01120734276929a910b17c4a3642338be208cca2685c5110a19a4330804319721d4c997488584665134442806b275e22c611980f119721cdc3a98d1306ea00941d380351042004c5948be704862b04a5042338be251b4012c8bd11621df411980250e9e0e9c8c984bf1972094e7a391951c0e094a119c8b11042264411948b19162208c46f8025117a0e9c487826f000a010c47080250e9e22c445e83a7002620546e78cb906ea465411b803526ee21245818bab01fa50542ef48e1916222f40128821074e004c47080050ea2010c01a816d26ee212440a882319723aec1878bcf17962c0c5d5826f0dba03f42eb490fa0422a02470c8b111bf207445fd32f008522c61d380251e1a17ec45e88b10702335468648b1904609bc41080251e1a22f41d38013116222fc39b8bb317de2ca45208bdc917f238c01248bd903a009445e8f0d26a122f640e8043117e0eb445e48bf903a302a2efc1ff0aa337ac5d540fb904609ba012c02500bf0044119402580be0094021405f81f62e84002804329fa017c6408ba0892f241c833405f80be125c5d0405f96fe0e9c0098823056a20845cf8b1b0bbe2e6c36e8749130e2e8402f80050085018e2a880628baf167c72a85d6916b15442a1877a913700144ca48858be24e5a1d3c3a7046521866938882874f22d41d388851f0e2182442c8b511360d34430882111092186430932e917b373c99748b5806a4f14430c89b116a432c05080351d3e218245ad0cb104e3c349c548b19e1a0a3244dc821103a010c44d80350022212ca7e8f4b16d1226e01a881d008600445cf882304de0ad45ca884b16d22e8465387370ea22dfc78a8b9c90f3010c00894fc90eb281449f816b82d62e82436c043106700445d0482d88822d82408c03517fd1f662858507181d1ed6156878e8f3f0dbc10491b2814f029c3cf471787423824af495528d43093c4fc8d1101ad143643a850c85a30c54433426f85a209bc5b78bc705a22eec1378bc5109a410a32cc9a106b118be3508f708b5313046fd870e883f44ac88d42d185a209bc20f42d185a22f0a19fc3a504ad0b46168833f0b5215a63f187e50f4e28d4518866503e2121c36a82f5039e15fc00b433f97060cfc58f826f178a18bc5de87450cb22f1c3da8bbf0db615a411187d90cbe1c5c5cb47d9867e2c7c3178bbd044609bc32c8bc70ad22f143a2883b07ba100c6498b548ad30cfc2b447b5867e2c7c1378bc507260b443e68bc10c5e19645e3826f178a2ef43a2833f163e1f6441d83dd08061ed45aa47d984de2f143a28a3f0c52197c5268b97053612cc40589e71a8a336472b8dd315251f2e74b92d68c5f09bc5e2874b0c5e2f041378bc5067e2c7c32c8bc7103a2f245aa87cb177e1f641c9880a8fb31b8c16887b7067e2c7c1378bc513d627944f68c45183a34dc70b936d10c638345d484cd09a21f641be839516763a9c58047d9846e0cfc58f831105a228fc4088b010fb22cec41680f1008e04c405d8fbd1f8d20b62f6837305ea425a3eccefd22f203d43ec48118bee3a9c2f58d2316751f2e19f8b1f103a2d5418882d104de2f143a68cc9011e3e843848217072636f44f38d411bd20cd41ee8fc710763abc6908d5e8c5f09bc5e288190c5d1e5605b837285a30b442d4c659178d0b465e182d10c1a1e545de90750f4220749208b550e9a2e0c2d48a31106e163c3fd847908fa0c1c36c9043212e2ea45df867304de2f140b98b3b141217f415a90e08b531e842d488108f2b0b445e1860d0f961e542d486c50fe2121a3cac7cb17860b441378bc5067e2c7c0c0883b0efa1e5451a8bc103e21b742428375102f31243a38223121d)) (q (ReplayFast.packedGroup 6 0xdc08c881b02d63d541d18ba125561d3c65380130042110421a8819006221d4422416b8232206c01a80ef004211040f7816b002507be01b80ef007e180c666411981de00fc43640ef81de009401b8381007e00140218011006e00943a88de315fa0adc0238b1b07220084220800711ce2e6ca4a8d7b0e9209c44898237187e43440f78b9e81df06fc01fc025006e008422081191dba082c40d80350086212401f8f0d0ea2373c653937717562c0c1ba8013065e246ca02403f8416206c02180ef265e238c01f9516841709bc1058037004a1d446538013000a010c7868edd02320084220803526ee21240038b031302177a105c03702320084220828d2196082c01a428d81de0adc137811900421104101803117660b045298b2917ba4ccc5f7859f06221b7401a95d324563b44a5688d90bae133c2698437140624344e287dd156e3de4534420390324da20b5c4351329050e2e7883a823300dc2f88119008633340098025006a0084220843501de204c1ba8e3d18fe327c40c8031103609bc1468bd11dee19e44228bdd14061b747a18b28823303bc01285f118fe0a3499740ef804a00dc1c0874f102a32e450c8375194e004c0108e3d232a08dc077811902d63aec0a1416b804a00dc3a78cb914320dd465380130042465411b8441101227fc40841438042110448d8877000e28140218005103200c46ff803482332c742928c2915e615b46d740ef806e00943a78ca71972465411b801314320dd41c080210882206c01a804313fe246c0039376804b0adc01b8119103603bc01a804302863b74012816b1b9a3ffc15a801282d704640a1802501de206c021816b11c6203c0ff820282d700dc08c881b028600940778edd008600d415b802121f619cc1018ccd02d6004c32582b5a79e4ddc4248bab29a22c0a101c2b7006e04640778143295e206c0128edd008600d401084410bf64f3c9bb884914862eac5818bcb0722284c26b8a77121905ae08c80ef006e3b7440d85c50b860d8c4e8881f2222370a012c0ef006e3b742f8898d1a2632e46668c4b148a00920a1c119028603bc443875711c5050e08c881b117d046608c8f59008600140b58ba11012204408c82b5004211041018013086a050c08c86a91135080e13781190cf2050c01b8329000a2064653873704050ca615a8118828700dc2f88ccd02321aa40a18119006a004c13786790be2593486680f1056a00842208435000a2064409803106ea2474422411982d6202408c8329173220442f88037075e33341d343af9dba00da1d3c0210882004c21a85f128e22c8415b8b032c9a0dec86680f106b6246c48f8007188a010c40c94f6865305ac19483a717390ca62fa803702d60e9c5d08ab122c252bc0b58afd0042110404b8b1b000e239c1f58311006a00dc13782b708b22e845588c27173635eca4a804707223eb4486827113c2004c46b823d20020ca424b43a7812e00d42fa8037004211046898edd1972432c01283752c9a004c71e865d148a12fc8668435284203c41ad891b000e2ca208cc16b04de0adc1d3842d006a0ebc58e8b1b164a2c9c614868111c61b8c39b8118885b09bc1d3816b006e2e645908bcd17562f3c76e8b03085a0adc010844117a200140218007158910b66d282b6874f05ac1378037004211041d38035075e2c7458d8c2922c21a048658af32bfa004a1d7c035012e05ac1378037004211040038981075e167c340842d173a3b74865893c885b09bc01a816b075e00842208097000e260409582b6875f00842208097000e246c01a8037172a3b748658aff002610d41bd8e44874f09bc15b802108822c845e68bab1032167c02181ff000e26046c1416b8022010c40c80110086001404b85ab04de1664010844117ce05ac594941317dd0ade15b8b7f00222bba1d1c02111de1102166cdcf17410ade01a82b7170a212457742b7856e2e0401b80210882025c86591451dba004c71e8b1915f610d4003891b1e822e247868b8c856f00dc0108441056e2e1404b90cb1dba420c2fd80350026204c57d8e3d163210d41ba800723c50ade76182b6857310d440842b7806a0ad642480428503135c2cf8e3084672a1c09b42119036010a101cbb30b3e4cc20b6c81f04dd0506070842c826f0ae4316861a8247206c137411f8eea3bb43b94037806e05b2084c9f91d0a46ca050c15907a100de0108441012e209c008820327162da47868dcd0bf602845b98b7116ce204c58b86db06ea0ebc1d180131f6e0c5c61c95a9123e38ec622865d24aa133489f40258be217148c281371c750086404881d0086008442488108043008440e8043002204241d3801302820c3c01b802510422eac5e68bcf17321b8c76e8b852b462c0a010c141023e00940918021008504264118025012e050411988e30e6e0e9c01b8821002609bc1088baf0b3e04246f68991130e2f62084c02504220424119421184de050411988e30e6e17ec01b8821074e004c108859f2a0a118477f8bac842300940a0823311c61cdc01a83a700260c3c01b8821042237b446a8c451c0a5152108c26f004a050411988e30e6e084401a83a700260c3c190803710421d4c01893931a0e1a043718bb08467084404b8011004a0e9c0098037050108460a080970022009405083a700260c3c01b88211dba378c41182b526ba) (ReplayFast.packedGroup 6 0x164485546699076295418486ef0cd207fc7514669907629541848669041620744168123085a1b7435182c10b3e22bc1b188b18a9e48b2457cf1126051a8e184873d1e2e0d8c79d8f111e89162e3778549006e0ad442881230efa162c41d8a55061252147bf86a28b171bbc2a4803710a2048c105881d105a10b43be8a3106521cec2c586a3010e07340e7820b10220e8c0ff8f1720ba0d8c23c836c8b17162c2bf889b83fe1fd2443c28d06c618246cf4885903a20b243cc43f051921461d7881110a20e9a43ac92f124e19e43df87c10eca1d8c435863111da23d40ac861f100a0f52436c8050c2a0f52119c7790c2e09fc2d2823290d71efc3e087630c3605640ab8aea81431d940508a7e90af20b418e8020908724bc421850b0c2d210e497894121620c7454348338e962e323ddc6e30f76253a057c92f1fb2276418d87d9015d0ece4f383b313c90dfe1cc837f06c5209615a82c10b3e1a041d7862b198636cca968973099a331c1d887b7108911b6697846c861b0454608830d1e71208e18894ca85e3322c17888588d4f048c22043558b2e0d5224cc803093108e600f823880171cf400540af900a02ba09dc4d7027507562cc965e837707540dd460b8c161a9a40fc60b10491a8e30586a28cdf182c337466b8c1619aa3cec60b0f390076305801c8a4f182c29345218c161482294c60b0a5105d6305817484df5124137416982d209ba28ec51d04dd194e329826e8caf195c137416582ca09ba32ac65504dd145e28b826e8d3b1a7413746958d2a09ba349c69304dd1a46348826e8ca31944137464f8c9e09ba326c64d04dd192e325826e8d371a6c13745138a2609ba40dc01f09ce472a40ac02714a1204e1888aa68c471d0c56242398742188a005c00b04711c9603487248fbb007c7a34049870e0122125c59904950de630583788007000c3ee41bb8d0606ea0b7c16f065d165603389088b27164c2ca480f893a58a2404ccfd14f905ee2cc817a84d71d2c13547d7873a3342264c027099119163a586448f373b3440841f7800607da3aec74b18bd1d660148ab28eaf00ac555433f9e220cfa3a9c39f29311d462fe93ac860701a4181474f92ae0ca2361c6991cf10e3e1c7881083c7078c19746b9893a4c7203dc07b074d07060e092d28d5b332c1d646278c4e09ba336c5ed0ade13b2002c005209d18860028ffc869f00141a743b1800a0ec2004c005001118260028c04832700140c94495800a1252303c00526490f5e00283d68a9f00142a74605800a1822007c005001d01ce00280728c07001493445ff800a409a2fdc0051bf9020e00280828beb00143eb45f1800a3dba2efc0052c0915b600295d48a930014ad94541800a502a292c0050c41146e00293bc89eb001465944b9800a4e4224bc00526891186002935888a7001499f4441800a496221fc00520b110b60028c9a877700146b543b9800a0ee21dbc00507750ebe0028bd2875b001452b43a7800a2de21d1c00517e10e0600283b686c700145a3432f800a2ff2194c005171d0b360028606858300145da42b7800a181215ac00517450a360028b2a84230014586420b800a2fa2104c00517bd080e002875c83ff00143ac41ef800a300a0dfc00517fa212c4084177904220b2057c6170c3a06cc057416b810238649c185c6823321ac457410982ae220a077c00713cd025e26b879a807f219c4834037800a2fda01ac3150fb100c652487f4804b16c42d980c9155500860028a5716c22fc40ad81570fb1004e3148cc2802300146d78bb4800b00dc0088013004a00148418202802700d4009803f004203bc002803104de025c22082c117662fbc73b8bdc807f009401f80370e9e32da01ac031004a00440108a75006a2092018c005004a004401b881b006100fe01f800517cd03be01b802512f6004204bc011006e00941d68d13006e0094008908303fe084475d403f806e00940089083000a1c4c01f875726d20044012803700eb104c021d1411b8900fe01b8cb7004900d601b80250022420c4214031a1064da2002c031002200d40028043006e009453a908300e900c60188097048600fc15b8025006e2b34008802112f600d42208435075a373c1c28adb184a510204bc011006a00140218037004a0eb46e79083240900fe0088035000a010c01b802514ea420c01f807590922c0a01fc8051002004415b8035006200dc012897b2106001402195a32a1900c60188005008600dc0128acd199e0042018c037004a00448418005008625ec13780350062167ca864031806e004401283ad1b9e00d484180050086481401b8011004a25ec01a9083000a010ca868035006e009465b87370022420c002804312f607fc1d68dcf056e29d456680310026042446e82371aea4de2018c2b709ae00dc008802512f600d48418005008607fc566802108820c5c71888490db62f2a008c031037e01d40188037004a0eb401f8011008600140bb403f80622e8400294fd008500c601b8025075a0adc0108441012e4514a1f8011172a2bf4018801327ea0c5c739838506b6248447d95a5059a2e72018c0970022009401b83ad059a00c40128097002200dca1f8cb7075a1e7c7a883e48063009401b943f228a0eb41048856804b03bc01f80251066025a012c119103609bc01a80ef1e3e009401f80ef006a))) (q (q (ReplayFast.packedGroup 6 0x9bc31348dfa39631ac08e875285d31d3417448bd84121df43a68709094a18f421681230b3222f42d847618582165c661952d12e61d9c4808617113918f61d7863d0c56048c19746a38ec21a8a09ec81b027a35423b0c01904120a6420a82b507461a6c1d7877d08c2125c3aa889d0e9a33242cc86790c561c2410b84a50ec20b0466188bdaa5a25cc3b3909c8ec30ebc31586790b3222f41b185b12a5a10d44b98761126522fe25e8dd0917b0da4792861112c20842457c869001e25949f1489d8246125a14cc6a307460ebc34d8415056a082c31082990246114a14cc6e3075a166433c862b11b2201c9158299131e10e421b82ad054642c430b815b0a1614243f7889d001d105620a84528d43351c26086532b7e17243508e9c8cab10d4726461b9f421fd216bd0130e9a16a416b874d0e123dc430d93bb2c86472a30dc08b0fa615be68a872e85af4a3c7b8874d0886381c3ee812507b6046c0b38fa12b4201acaf2856f1b2d017e16b805e8b5312fc3844415903a1d5400c8209117e048c20a8755003208241d1877d0c3616a441d8a31082e3c7230dc83b14620ca42608f2f0e12173e16087371511105641688270eaa006410483a30d360ebc1d686292282295432a828d0536105433c88af042222f4105862108c20c242e7839107020ca402387430c36116e3a180470dc622cc4aa89b71406116c38d8865108a134411b8abb0846470230dc6e31a8224bc4e189d91b421c5c29c85331ef2442430d827d04fe13544d548af915e22fe10588bd811e00da457ca55082a195445e8a05140626e445748bd8f720ebc33c88451ad21184211836306123ea2457c7b90dc6195452a86670efa25042cf82c1006e0c24194954b0e86196438d8e0f06c516a602185a91c11229e07d882c90eb207419748518856221234dc69b0ea91f5618888848e2f0164ada469b8032082434d87d5092a125c2a7882d06220a341d2831d062e0c7c15a8127075e0eb42098c79046a1c5c05d822b04ce123425e89d7047222ac1608607024620143158d7912e613e44808f830c3206bc08247d58d36006410487d5092a20b42a78311074a0a3488980e51bc11f5634d87d50caa194c07d882d0a9e49bc188828c8fab00641048495105a0c441469141103d196639b874d0cb11a6e34d84950a9d1a6e34d84968e4b13046fd8a608d47125441646a1897a469428b8fe90a36404c25185e323651a6e00c82090efa20744168311051a104c41d866b846a08b41158c79073e104c8a08f4d11e6050c8d2854d289a1c243cf836f0e9a45f21afc35f12e5006637785490032221232cce0504150f26a9e8362827b19643ea922e80331bbc2a4842d0efa0e8c3c087830dde152400c813d0791196634e869b002d18561d0885905e2322c08a8e5b0d41067e209823518f2048c41d819f0cd601a411891ed1916527a308c37507223c8c108459185b20ca21e4c8110f061b741d783c90ec6162c46c898f024618ac30b458b8b32048a1e4c3af075a0a6409143c184fe091444e42c78722084214cc5990c562364915898f086e10e41638616827b0e8c37788110dba1d541de854f06220a3440285ab075e0eb420991d5073e08d441d842d024618a40cf88430cd6260403491ed04620dbca4f80f119163f2416040198dde00dc2a483a30efa0ad4428881d105a006441d8a55061204f42a78311051a4d1c1cf8142827b1bbc01b8851056a15243be83a3027a006441d8a55061218a440e882d024610b440887830f021b741d783ad05320a349a3814306ea0e7c1b18435078221145028a03124e24bc4e1823311b21dac43643c1886a0c243be87b710ea1fdc48d87250cb10a6637780370a9221443be83a3003220ec31482b5103a20b4091842d10221e0c3c083ad07920fa444182990f7e1d944358a7f1436264c0ac88ff07a90a661d6881d105a0fa44448321107629541848629024610b41d188110dba0f0414c892b124e271c50187790a12286c42243c1824609fc1df8a7b24550a6641683a30532142462989c9138e23f4503861b0782211214cc3ad1112220c41683a30dde286c1ea815b02b22244165829903f629ec3ec8c532c66185a1e4c77d107629541848629103a20b4091842d10221e0c3c086dd075e0eb413282230b160cc4489890d138e323c48082330a121dac1e4458b86ea120c211866884cb1efc3b2886b2a3e0f2200cc2b5103a20b4091842d10221e0c3c083af075a0f7441b8413051a0c4400c87bf0eca0f2449688fd04c90f261e983cd02ae286a132c2230ec61d943e087bf06221e0c3c086dd10d618c44768883143623d40508159125204dc48883c9113e099467d401986220ad440887830f021b741d68669086e10e419482230e920f2400c8929131e1a8a1e4c9ad12221bec81d833680330c440ab83c910e600644538779138a24446f483370722426a09ec6ef0a9200dc15a8851103a20b4091842d074620443c187810dba0ebc1d6877d041618842c5859107ba104c14683110cd210dc21c8611027a236447e89c5204a00643bc83c90c3d18463c187810dba0eb42d285a706521cec30889b71c1a1fbc9004611925e270c45786150c2208ca457c92f124e1a8e1e9876b04fe04da334c8452456280c2d28927079e375c1e64591902218841d1883b14aa199c33480892d1a) (ReplayFast.packedGroup 6 0x118e28193fb0ef21c3c4e28217113d0dee48d891f000e3114146865920ad0ba62f685e70bee03c4108837b06b50ae64168153241e118c2f489290bee24448d08210854701fc00c854f105a036c15a836307460a8c10485ff02460ae42cc880711fe1e0c3c0882708b21aa41d682e907aa0f340bf88ed141a2172174c82708b21aa440887650c110a8e413807f003200dc22c854f105a036c15a83630d520e8c1d6877d0dde048c4088599086a1a6c34e821103e60a8c212852b0a7e14f496b966b07560a3417487690c1348ac34386850c110ba621a85990d460f540ad83ad0c7a21744e282e914151a8e494892b127e271c2db80c50c790a8e3be829b055e0a8c52683cd0f96249c33992288d3b20b41b1807f0032204421a877d104e048c377854f01b60ad41d183ad0d3a109414d82af054629341e6962312520a344888ac88d3b1df400c807f006e1a6c41683631022036c15a88270246166422c86a9074614fc29e8cf3070a10d42cc83ad108a1a1c342885d1416283c448823f1d72510448d86e90dd6336443780bf0b6d1a6e40887b70c421d34920463d875a3de442e86e90dd6260c505460984fa2244505885c884b166438b863702ae0f3c494898f07aa1dac30e43d38dd613221e7c5991f0a236437587690ece2a1cb2342e99f0a0ba446c41c7925228141e7407f806e110409180db056a166441683a7038e0a341ef8363084a153c1d183d30b76082c664821700fe243464795f9295916ee371954887a70ad42cc882d074e0f7c1b182090bfe25c20e3c363105a0e9c212854f01b60ad41d183ad0efa071c2a482090bfe048c3c087831022166446c88d7125228144d48973079e0f7441d862907a6085c2d1cf5306510f4e2cc8349017615b42db43cf879e0f340ac81570eca09f444188450d0a22420e3c037105a036c15a83a3038e0d8c1d3820b0dc655242cc86a6838f036c00c83d30efa32a43a681c68b431a442f443d38efa1252174c6eb1305071e39984c281b70e8c3be801906c60ba406d80370bea042e1d3865f2cce20744088123105a18242e19069098211cc0ce8e0919922854146820b0e6e4faa06dc03705d2006408580db00ce01a495b40db82161df417480db003232a41d1820b0dc60ca41b181c7042219f43878709051a064c10b873704ca0b0426b8f3d18e90996187821703e63cbc894925f017653e419a8423121a307461c41c79952082c1d185c7017634e4146830f06f620443878709042e1cdc19a8c731c09042e3be82e901b632a4194836300320e8c2f785fd058208440859667065e1e1413281c72cce0cbc402859f0b42168c32585c901760f4c69c828c87a703f4194837b07a63b1c48a43d39d1e1d6419a410b8bfa08442f782c10216167c0918811065e071c947929f105a0a3421a80071421071e40288010bfa08442f782c12026568c105410b8bfa08442f782c10216404c132410b8bfa08442f782c1189e4a3c94f81c7065d036e174836300320e8c3be84c1189e0cbc3c38785021617bc2fe82c10422036c947929f038f20b4146800706f6246ca02881081b70d8c2fe82110bde0b042df84c10652036c7b893f10416534414640db8bfa08442f782c10b7616fc2608363075a1c140e3830900d60e14023817903e2068c47688cb01b62042132cadb0415036e0bc870506c603f422c86a901b640d40d2816503c2266a0e3c0fd1d461fdc3ff8e350d821b34243848b088a0bd41ba8811105a005ca0281c712422964313410b85d200643be826510221304085820b06520d8c1d1862101b61d0c1218e05137e31144498a070e1609b430d806b05920f4c2e093f1051a064c1878c390846121c24181f307010f4e1e981eb03e608441c289ff105a0a1c7d580170fce5214367461b83e219841e9c4870da6108c6c8426d86121fcc92f8a6103e21b6206dc705042e082c26084bf06c60e8c3a182431c0a26fc47480db0fee417417a8487090607c40f992930701036e17c830904da01ac1ba80db0325042e25f874d1ee240d40f583d30cc2497c2e09293061256e4025848b02160e021e9d03503d6021c36986d91efe40e43f592b11a2a1cc2132c3a300320ba42608c4f065e1e143c38363075a1df41ee928f105a153c30d826510021ba437587690ece2a1c1e9892d11fa20a430e461b8982313c197929f051a4a3c416800714060e8c32588110b8a14547b8820b1ad219cc36790950b1a407c71a862684cb20442608c4f065e4a7c146928f105a001c48d854f07ba0d8c1d682650ce61a04160901106c6064c77e4265886a1e143c3866910520992174c36300321df42a485ff006e197cb33881d1022048c416854f086a0ba409c92d7082608442c7828d06f6440416085ef2a4a170c367857b212e4e7c6ae42e9903a20b409188112cce197c1b183a70c120ba42e146098bde17f416088c904210ba640e865f0b8a02ec17480e5082b165470442e9905a0f741b1828d0c1239744438823098a24342cf849d183a34a4160401980322042140c60706520a041604299822e0dca00cc01904121df414c86a3051a0ba41158414892b1d346908708882b3dc401b42e9806e006434d83a3082a0ad414c86a3051a125431e877d04121d3438484a5117a0ba4303876085d31d343848a171c6a207c09e82e911be1ae46af861b0d3a)) (q (ReplayFast.packedGroup 6 0x20b404c817502c620420bac01702ea1634a5e416390760cbc0f58487090a1b54369830906ea0e7c3f9806b051a0ca48608007056a26042f785a905824ac40b0812b1b62082a04cc09903d605948594099802e1634a5e806b241e026485587d3223d006e00d80fa816b163c1b6837308f211ec10981630da9006e3be875b065e01fc40882a30a92006400d928f0b1e1d6c057828d065e08441c880b503f6084c84b86d50d9e074c2f78329056a011c065965884270c1c17987fa83f74a3c2c7844325160dcc23d90b90bc21b5205ad28f0b1e20441d182c10b3e1a0405a8307273e34fc105873702431b8c09240b5815e0a341088391251e163c40883a303f61b540e981eb08f611f405a81211a5507ee947844302c611e46958a09039a07263a6903482c7163c69f87fb290a1d343ef41259bea0ca200dc01900fe1df43ad8549015e0a34408844304220e8c00d8487090607c40f58375024a1e741ed828b051e084c0238328824b110c2418375090e07ac0f881d3016a04943fd858f00d60a1c1ed82f7003a08dc1b386c50fee160c3a6820b06521b8c885866d05810496045915f05de0dcc1ed80b7803a02da05ac75b065e110c7d580170fa615cc2bf8ea304160954367873706e60ca40788a89008e0b0409985ef11660ad466c8f988037006403f877d0eb61524057832f10220a8c22183a3075a0c2418380b502f22a8c00d822f052a1c2c7b883db0fe60954a5e8373212e387200dc0b503e20c1c057844307460eb40fd8a7b0392005c0b183db0346049400d870b0e1e16fc13641c98b1a52f43399277212e15fc2bd820b05821fd41d883290e6e37d205ac0af051a08441c883070612110c035858f0652011c05a821307b61e740e48df684270844092821314c21c3c1b982b5094a03c406585991cdd02d611782951ee21c3c1ed8255097a1e52057c443073e0ff468d8925090a120c1a2822d045607ac183829507b603ec00e80b480ff01fc05780fa84e7011c1c282728783163434986d486c30e0424242ed8dd20f4a15cc74d0d3d02be03f80af10e9036e8dc8016815f036c15a859900fe0ef41b1801907460eb43be8991006e1e1c31a8811000a0ae41768d2706c20f040f59035015d0f061d1836301b601fc1de82b50b32264401b87870c6a204415c83ad05da349c1b0800500321df41e09035034a0f3c66c892f1fb211fc108856505821a0430c861702ba1d9c51445658d8640d223fc2b5075a079c19443cf80321aa415c800508b20e8c3c283ad0f0e23b4465803706c6036c03f83bd056a16644c8863510220bb469383610efa0a8c1e09035034a078422388b31302280c19483cf0582206c81c86c304220e14023907902660a3407885d108c7046c0e843cf8b321a04422918f087622421e0c3a306c60ef42cc863510220eb4057c20b048602bc4db80a510c90d861d6874d0cb2082c05789b68573204400282a3006e006406d82b50c6a0e8c3c38991104e166403f8363075a1df40bc82b904161b8c1b0806b0b1e0f041e787370cb2341c19489b7061e0c644ea8cd9051a0b040f383fd042246e484b93c8879f163c1d1820b0dc620442cc83ad0ffe1fd4183968d002e15fc194874313aa341c70282c1063226dc9e48cd903ce08421e0c3c105690d860bc82b50b3201a4184866f06c20f060e981f304220e14064837b84220ad4708832886c3528c864905d1f56005c3f394850da90ae60bc8037003200144c8807f0efa1d3481a81eb057206ac03542b9800a006401b89910efa1d3481a81eb010e3dc46548d15097a4b0c81c8efa854700dc00c899107460eb43be87b70c421d3481a87f70fea0694184858f14fe01ac0bc82ec8367363c14641919a0e02963a1832880ff0e8c151832f0f0a1e1c2a7882d01b60ad41b183ad102210d403f8635079e20ac0e3407f90220a8c1978549006e01fc2a7882d01b60d8c00c83a3032206cc05286e90dd61da43be874d206a1a540f587850f0e0ad415c8929105224fc1b080bb09920a3482b870925864a7c035865102ca068a1b0c2b5218616da052c80711fe029415cc43510560f32052c80711fe235c4b982b5075a09fc41588291cd20ca4a9685b3094e05f40528f56836706444168363102210d41d182a3065e1e143c3854f01b60064354820b0c421b8c4ec922b11ae201c4158829136e280c4b988ff1cd20f340d9827d05721734346856504861c8a15cc2b5075a0b043448ab711da05f42d9419190220a8c197854900fe006401b854f105a036c15a836307461df42cb82c10d22118c31e820b0c4206442cb859d100210d41d6877d0e1e1c2410b87370486196432a8f17136e26fc1c2882b124e224c1e08e6906c229b40d98f9683232044348863d0c42082c2a7882d06c60e8c9fd81910e6e1c1432a837503260e141a18211253e163c9e4419184161a444168811086a0ad41d1870b0d3a07cc108837b0c9a34fc313847d08fe064415c834505190dee21a806b06f63d0234ed2c300d60c24a7c87f705ea417231ec74d195240d40f592c31036130a231c01901b60ad42cb82c10d222004151832f0a9201fc01b854f105a0e8c1d6877d02f207c432882ed0da629ac2fb84630e9a32a481a93fb0c1305943134463874609fc1b18811086a082c310824508c6189c0a98e2307aa17b449484cd1fc1) (q (ReplayFast.packedGroup 6 0x84410583290e86204431089a7065e18a41ee83a300d61934237847915ba0a3421080cb2516456411b897318e24db223cc599008e1d0c1d68375073e0a34065915921ca32d44b9897d062a0c4c63888bb2612218c09881a9155d11be025906f04220cbc1ee821708de11e41ba839f051a032c674915888f3166423c8443103d11e6194804b20de084402385ab0c461224065839103a632d2237c30708f211bc61a92a72516108224fc019134e15243be849e8acb01fc23f85ab024200643be85650cda178466f844b03d6047436a8d011cce35442c788c321a51786336807f0efa1784224846f20b91786336807f08fe00643be85e10fea1fdc2c6830708f21a268b580168bc31df400c807f0b5611fc2b2862306422044310820b0cda0f74b4685e1060e0bcc7288d3f03f6084496b882d01960e44194832f06220ccc3a18007121a18f45018c8f0bf652ca2f0c47f024201fc00c877d002e3c9400d85e08cdb159423f83dd0b56048400c807f0efa1cdc3a6804b065241bc108801b008e20b42f08f110c460c440658391206e245469b8659a0f204c40d4863d862240dc48989c7188a0e8c10586e3065215fc2cc859d0b361eec98488110c4222ba311c28d073e04b47f292a7042630d22f0c82d04220e8c10586e307ba1634a5e86d5038211ec23e836d0ff6483c2bc86270b3215fc1468413103d15fe06583911045159609080190efa1524104840308261f2c416828d03d607cc0e082110c1a032c7d083290416162c676447f8b56048400c847f0b1a13d43be801908fe02242b28811058206842b9820b0c4215fc1e7cea306120f3c035457f8b2e1cdc19484c713aa26dc326928f253e20b4768828c8ae700642c6877d0fa606043fa874d0a9115961d185ff0dc60724105447f8b56048403f801907461df413685ff0dc6082c23f849f83421d347b889f3262911fe3a6903503d63abc2f8426d858211fc2cb826c88ff006415a847f08264a7c208840f0a921974392447f856a127c416877d00320b04408828d08fe197c92f854919c20f4a23fc28d056a127c416877d003201fc09082c1102211fc96b854907a61d347b885238fba0b0c117447f9e22163c98986d50c1a11fc0f58fa0893f048400c928f07fe1974134801a88ff3c4422c860d146242f43ef858f0f96084c23d836a87a71884105832f000e0ca44db84c684db16ac160812100fe00643be881104da0a34209812d253e152419782a309ea20441d1864d0a9a1a0465480bd1a7e1fd418387de84db204416083dd024201fc00c83a30efa09b4416928f0806152419782a307a6084400d80cb072218a4326854d1b1e1a044be80bd122e58f438843d38b1e0cfc0f9820b0daa0f3e194874313aa1932136c32107ba01fc788812100320ef418894ad121a09b481b821103e60e9472893050612005c21081111d360742136c3dd1462163c33186d503e640dc1084121803201fc3be81210a9217fc13643b1acda3c42145cf11090d09b6136909708920c1c14592d70b1e1ffc9cf81fe84db09b4108881d105a048c10482c10b3e0ec4788860b03d6073469a836d051a0dd418894ad04462434198887b07ba599c15a43b184222074416858d0afe0604b11883b051a0f74a56822307225a12136c81d105a048c339926b03e60e94757828d2cd64c141889097002e0b04b36836d01e2175a090c01900fe1df4090826d016b425c224830705164b5c41d858f016a084c2f0836b08f642e2145c6bf106e121a136c1230582167c34d8673074602f492082870e121c2c788860b277607acb468db113b9048600c832f02421cdc3a6820b04da0a2c348881100fe11241838e5104220ca4339877d079e084c09686bd051a0e441d843cf80fe0cbc09087370e9a082c136828b00321a44408832908920c1c7288211008e19cc953828d07220ec431483cf056a032c2cc85b325b225f21e7c6911b02207a1d8c28d054608441d186e30f0a1e1c00c83ad003620b41f58007062243044db8669056a218c3dd85ef099a286c88d85eb02f242ba145c81105460ca400c807f08920c1c7288211008e021c04583a30dc619cc3be82c10c16131c8fc89cb112e26dc15a858301e2192c109801b06e220b41cf8007051909b61d183290032425c40882c104da005c544869284db2a2434a4121803201fc1d1877d0242082c13687b9102109b603f877d00320a1c78883a3065e048410586e30f0a1e1c33983ad04da005c1838e510ffe084409686bd0d8a0ca4146801b260a121c408882d06ea0f740038743136e280c9b684c710c61eec42282c109a210e450d86910fde031c2d38822850f16342bf87f484db0e8c10586950d3220440bac2c102c70ca43a18a88824340d42d781eb039a340473388c30e1502f639b874d0242082a04cc83b065e20b41d183ad0132108c78888110b1a52f436a8d4700d6074c23b828d21563a8c00387d30e6e22cc4db8a0304164db44318329108a41341208391008e33c40db80bd155d026641683a30132058c3138175002e148c0f584870daa1fcc24f41758b1a15e4a5e8fb882c720ec1978163002e1634a5e86cf1a8e01ac14683092156001c24187d3136e0dd410590c106521b8c26382b50bde0b020b1c6a903d6121c24286d503a20e7c3f5811d06ce0a34194924f0582001c311820a8133) (ReplayFast.packedGroup 6 0x188405e40a1815e0ad413682c10b2e18a400d83a700320e8c1d68549041217fc32787810f06204434082a3103a20b4215884306220c7c18e8a03108a1d943e087bf10d6263c4c9893f11fe033c1e880a10211033e2cb83e307c222243ab88f5114a16dc0dd80ce854723644c786170ec62144915426d815e01fc00c877d04da152440882a30c4217fc1658d932d1a1b1c44d42cb856a193c2cc8629002e0b2c2ef88808597082c10483290e762934182871b099a179c36381ff0ffd0a8e15a864f0b32293410486290652177c97782a30422005c7d085b1060a25e43fd87f7185e160c39b8f728547047419482b50c524bbc2f68211099a16c44bc8c2f05171d244bb426d815e01fc00c877d024209b4145874d195235446af428b802e047452687df05161fec3638d9285170af49f9870e84db01fc00c881100360e8c04380930416188437180870126082c16588110cc629343278629074e2074416842b05360ad42cc88270dde0eb419481b3108a1a143438869139a1e44299853d2a5a16c418f831d12f22abc24d800e83670ad45028a03127e3b442d9828d017605c6704817082cb320c1db4121803617d2057c01b0032026632f844081271d3466f401b80fe00643be8121015e0ad400d865f24be152419783090126394404c81b302ca0a8c40841b38cc219746a385ef0bd244146c990af039240ca0b2c019015e0ad400d925f061201fc32f85490cc2192c1d1877d0582167c4088681017a04d41618a148133006405782b50036497c18483290c9604841d1877d0b1a15cc75188112156082c39b857d220a0682049c0af056a006400d865f0a920ca403f86610cba351c14683a3065e1e1492f83090536192c1d6877d0846110c7888811105a15cc75182a3000e0fac188820b0e6e26dc0e386e30cd21c6c826930911b21a1c2d38aae803702bc15a8121003201fc3be90950422006c0b2809308923c4423884770b1a599c3fd85490f6e15e46568098812700640b281eb03e202bc15a812106520e8c3be809325ae529c41d860d1022048c2c7847d1f4244843ff820b0bde173a0d0ca890581024e00c816503d602bc15a81210efa15240e480930bde179c3678fe90b1a13b2049c09307461df400c854902ca07ac0e4820b0dc602bc15a8121212a006c416807f0582068400b83071022120c1e9839f05190686160809307461df400c854902ca07ac0e4820b0dc602bc15a8121212a006c416807f011620441e9828d073e4d948ea8c3504563b7c1b8409387461df400c854902ca07ac19781c904161b8c0f880af056a048484a801b105a0ca423e80930d9e1ffc3fd85ef0e6e1edc16083fb136e001c146929f081e1c92049c3a30efa00642a4816503d6072410586e3015e0ad4090858d0d9a09b47f4809282cb02bc15a81210032425400d807f07461df436a86d30f9604b42c685ef0a920cbc78888110546059413686e304161d347b887dd1185059636a858d1e22163c84a8211090e0c1c04c40af8242006403f877d0b560684057883b065e06cc36a812d0b1e16341468f11090e1214184830706ea0e9403580170422006c2f8882d023a43040b281d0836706843be8019015e20ec2a4812100fe07c40f581f30422006c41681c903661124788847708ea41742c687fb0e6e15e41e7828d0686436c6a341b38b5606cc146812d0c4613d20d9c1f30422074c41d832f000e22cc83c8328815f06842d58121003201fc1d18629015e193c52686630cca1664184828b03a607cc36582110a9606cc2418375073e0a34065837a836707ac7d0820b0dc607cc10885ab0886112423a882d03660a3463c82351a8e527c61a83e506dd06ce2cc80cb03650a2e00c80af149a0c24327859900fe18a40d083a3090e217c24584431e220a341d2882d0ae6084410580cb0dc606cea568eb4826b1ffc75186cb051502be31481a10b56048400c807f0efa152419780af0ae61d3481a8f11102207ac243848506120dd41d2839f0842084414680cb026a0b043408d8f21821adc4b9882d099a24046d890b102a613ba09ac1eb0e9a04746a88e671abe230c38840af865e15240d08121003201fc3be8329036604d405787ff20ba1b2c21740af90220ca4105862905f20c2402584210e8641bc0578210826b20443148737009641bc108813505f20c2421080af864e0a34057881e864f166419480470746082c371832f01960e441e7882d0886456465a897312f2074c46b8d1f090a09d41938478826b0ca4025906f0422011c2d5873704160e8c0db80cb07220f3c4168443090e074c3648135155222da1e7c39101960ca4023832f000e0fac4598658836f0a341cf885f068608ac8ea86c9016506ce1d1820b0dc618a416083cf036e1cdc23787b70fd2131c4db8cd90366110c408882d1512001c32686511a8e0a320d9ce51090608441cf81b288df42ac4088a8908431934328806a879f163c2c686cb1e22121c184874300d619445448810836f082c16084d70b2e0e8c37186290ffe1fd418387b70e86131c4db89bd19b223ec66185d9094a03c43888c35036e20441e78a890ca106de78883728343006403f877d08fe159424f88110c42082c4d3832f07ba0ca4025874320de084402381a107fe103c416828d000e18f41c888b3140610e40db8844834316ac0d0804b20de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e843f8858d041249ac2de83c90519145609c82b503e6193cb358599074a0eac1b18e010519127e36a849f0db1140609c82b503e61e9c33190b90f96588c3ad85f70ce60a34194882d27520b0224fc6730bee47e4160440b8cce07cc205449b90e6265a1f1c01907460ca410482b50bbe391c2fc4021905a0e8c00c877504fa1dcc1d6811f0a1200841f19051001d11fe41083a310ca204223cc3fd07b61e7407d447780d64a8c1a282b70dd911c63268421253e0c243cc821f091511be0b683a2884b271c64787730eea17ec2b0827d0d191036b0d8faa881717f498385c287f739c412386e510cd091e738871d0e36091c55743d39ce22abc39043b78bee0eda1e7c847165d0ede84b961086f70dec59743978cbe17f42e184c125ad0dee4268b2086ef18d41e04371820604040074367908e2cb21afc3ff08024ada1a5c5f7258d0cee4268b3c8033006401b41d78102490c6418285256d06862f781a082cb219c4b641578c6e055c1af85b0803f007cb1188bf25ad049631491530c9d026694a868880ff4bbc2f7911b1b263fa42f3925109da1634368407d89aa0ca200cc01900fe1df400d809900fa049422080bd8746082c1d3883b103a20444168621024610ac0b281d7056a02f41608681108a281445480a1065102f609183a304161b8c41d881d102218840b281d7056a166441683dd074e4bbc1088327017a1b542c78e09051a0c44a3940bd8d9a4afc043968d01790c9e9778d93257e1b4a0ebc811074e2074416842b04160c9c2f782ef25de3fa40eb432786520b043408cbd1089059640883a7103a20b42158123041619cc4228a05140622a44dc81650652070c182c12b0581070e34b830482cb048c40e882d102220ec15a800906220a34704841b0b1e1ccc1948737014221941608237212e322c9c68ddf038504963be80190036026403e8549024a0c9c146858d1022188441d83dd074608243c1878104161b8c1d383ad103a048c416842b0622059433485990b3e19cc15a82c10bde1b3a193c83b061738240ff8732824b01f400c85490efa026441d801b024a177c104820b074e07fc399840d1c1220b4863828c824b01fc00c8549041201f4105809900361df418281250e760ca2182c83b0bde170c6ae82ef9f7a06742f785eb1d4e105485741258a922044091807d0c420e8c10586e30582167c340812480fb006c03e85f48597022408e86990bda203c36942bf8e9a0a8c043830b0fed0a8e7d0922f002e1634a3787f8837f3e8485a95e482e31d3480985a91ee20b0c28a806b129a590c7038d950616005c7d0858d0ff101f603f8099003600643be883b021201f415a881d024605140b881bf1c1210642c785952026073c136833d0b9212ec9dd8299042a1cca14cc0171f42408a10ac087252e0c2c3fd8727042a45fc14c426d868e3b5436a92350c15073e20c833b23da237411841bf80321df403e82b5024601fc00d80991076042440e81450582167c40883a7105a10ac1ee81650e9a148c6644165851a0c441d183ad041217fc3c0878302c905c600c877d00fa0ad4091807f0036026441d8109103a0514160859f10220e9c416842b07460f741d68a9d01ca038c239828d083a3324188829b041217fc3c0816591b2071a0a2c5ef0b86364c00b8fa10126094481192e10f66423c1788e5c80fb162c04c877d1076006c03e840b058610644168cc9051a08242ff8121aa320e9a03ec5ab0efa026400c801b10760e8c1ee81210b1e0ca42068e09105a0a34188843f211608243a68cc91952388403e41218efa026400c807f02421fec3ff8fa10e4e51fc36a81cf1c2504863be80190036026441d810900fe540c18587e9010e4e3412881211b924b9c81141218daa1b3c95f814506ed0426045858d0fa602f67f787fa8133006c03f80190efa18a404c858d1022048432f864f149a198c33282b50536166408487d3017a1fec10485ff0bbe0ca415f82bd02ca0b04340952d198625cc48090b10c2e207442b4165856a166404590971d2613a429392e1151617b410891a506ce3e3c1a5828c8213006403f80990242082c1d186e31022193c00d83a70c52293432f82b50c42042434082c1103a20b419486870b320a6c41383ad02ca2a2c3a18211072e011c12587170a7214f4491850082cb0ca415a8555075a12cc39d85b12a5a25cc18f8c710e361c7426887ee82131b8c14d83ad110a033e2cc842b108a280c497817b108502f604587d30e9a1fe46cb830a81431a04a4440998036006404c80a081671d346d68f708143006405086bd0d7619cc314801b074e01fc1d183ad0efa0ad405e8691212e1a642cc8811271a0484526866305360c143fd87b71f420bbc179820b0dc60dcc1b58115016608243c08108816705941db80b302e102f61d1801900360e9c0508673037e0ad416085970c520eb4408860b034a033c52680bd053608242ff878105462074416842b063e0c744218981140621143e087bf001e40f419441bf8c9e06fa084c81d105a10ac42192288143028440840af99762a62050c0af04da028405e80cf865e006c42583a6817b1bbc15a82c10b2e18a400d83a700320e8c1d688270c9e2934332881d10220a6c4168681085602f414683df06221094151817b0ed2264c47f83cc817b204415a82c10b2e0e8c11683a9142a) (ReplayFast.packedGroup 6 0x35bc4164197828a37b400187550c06207432f874f20ca09b458b8ebf169a0c440cb9667024601ec1038b6b0bde070c193419784da05140018b170eaa180c40e8b4d06223afc3a790651bda197c51a812300f6081c5b58fbd0bde06ec0cb85c315f21b6425285830c8909b63a7814520ca37b400187550c06207432f884f165e0e3c5fa8b652cf20f7c13696671cba048c1038bb91f7a17bc05d819d0b860ccc262849d121a370c62d82ef183a03c46ec8b4a84db2f8c32f877d0246081c5dc8fbd0bde02ec2e18333094a526c4894145800620743a78145074e0a341048019105a17fc6b7414580061d54301881d0cbe1d3c13696670212048c19e8ebf162e2dc45ba8b4d00f61d1436e8311028a0b4219ec7550c0609b4091966702120f7432f8003103a1d3c4278b2f071e2f8c5fa96790e8a1b741038bb90bde05142e18b4b094a2ae2136c0030eaa180c40e865f0e9e09b475f8b1716e22dd45a687450dba0c44091807b040e2dac2f78d93037600e42e187b3093a0a62168c20716d509b63be8003103a1d3c4278b2f17c62fd45b286dd1add01e644a80790f920fea130c31305a108560ac842883eb061c19841cfa0ca117a021c819008506ee2f7865f0b863ef440e8c111516038c24e84ed146a0514b3341a1964e2c6458e8b250b3e1a04870418d8e02063204fc101157d015e2c68e948087399404f40038eaa0d3c2bf80431032180c3a78123073238242ca800307462044104805704161cec0d04057869e010c3aa8603073238242db857f0b2a163c41a8419082a048c40e865f10320424136833d0b9257ac25d93bb042a0a62001c6030eaa0d3c1cc8e090b1e14ac20a857f106a106c1ee8123103a1d3c021865f0d52206402b8003145e2dc45be8af9169a2dac5ba87450d022a2436e880b16e6081c4f589e5039e042418f831d185e13e4136903d067a219c2e4896d094a4732001c6030d521ab44278be316222d945fa8bb90e8a202c36e859f13ce27ac4f289ef040e36ec49389c309f221fc0dd8003084e09841e3400397ea2c440fa86d50ce63a24760903d09a6000c1e888c5150d07d60e981f508d651fc17c87fb0ffe1c9cb46434f8086206402b86030e9e0d3c40e8123082a01ec2f085fa80871d5432f83b5008517ee1b18811042220b446482c08bc3213c5f18b6517ea2d2c5dc87450dba0c5c1034415869e1d542f784151de10f1e18f83c718a6142c2848c2a8bb3134c33f8e888b9f2f745af8bef16162d145d983170dba44022decb7d16222d2c5b28cc51771164e33a8679177115e62a38592881329ec44a43b59c1210243d584c119f217221ccd66700861ea41a3ca350f4e039c1da8729069103961cc8b7c80af0dd42de8e090832199c072834700ae1724260823081cb180c2de834101ca1d5470486670d4e15e41ba85ce8b7b0dd41a280e70b7a1d522e7c58f0f4e165476a85ef0b7e1b5413685770aa516f632f883b146a180a2dbc7550cbe015c35885ef039e15fe32f8a5d194217f402b86b11c1115f628b80808af30d3c538437f86fe30241d345738c424a841054565908e202c5968395161d15866438a848aab07cc2fe80908a73088c62641b983723622299c24f11b9102e32f88270032293c3be881d25ae20ec5ae852b07ba102c5c58b090a6635044f38dda8a6737a46d087b48a4f19ec47a402f96121ebc1ca802e857b1d7c00c800f09ba09fc15e89b689bb0eb444a800f0fde31f482687230e8613720e2c75f00320eb43b981c50ee9148e15a85990ebe00641d688d511b248ac4e3898f08721dd408f86370fc114561b188b1105902ce15a859901650af64e1810c84530ad46bb83288167177c19482b50ebe082400c80b280431d7c00c86290c9e197c15a85990042082419485df016735cc2fc40218452207441680210416193c32f82b50b3229343d48629075a33243a68ca9042e08b415e82c301661ae414681350d7a1b1c2f38311074e10fc160842b07be1a041988911135d08a6010820b149a1ea432f851519921d34654822901661ae48e54515903a153c327865f056a16643af8019041217fc280c8d713520f262fc8328819f1cdc4c340218e2606cc1d387b90dc6193c32f82b50b32293414d86290ebe00641d683c911b224a44e28773021a142c40e882d0856033c13f86870041127e39d8eb0879329343d4881d06521ee4371864f0cbe0ad42cc8a4d053618a43af8019075a20b42a780cf062219cc340828d058210649778d77041208b40dbc70f23520d220d9c20b0f721d7c00c86e3075a0f241088329093e18a4327865f0cc629344d382b5061216646bb8209103a20b40d9874303f227544e282c111b2153c18881b6893f529c24f8501146a1e9c20b81f10faa0a3440e854f10be04b41cf8307297a3adc84b84768a03588c3ad828d062220b224fc329079208443dc86e30ebe127c40e87a1024620b496b96231076163c14683dd0e860e444ed865505820d8c05a86cf0bde0ad42cc857e893f127c280858b0569140624f832904121cec3dc875f00321b8c1d6881d024620b40d089db0b4e16942e182c1094a38cc54284cd09aa26a42f38cc718e219cc432884508721fba24fc32904121cec3dc875f00321b8ca9190ef0582129438185de87930ca43718501146204e415a81f30f721d0c28a883b093e)) (q (ReplayFast.packedGroup 6 0xad403d81230b3202cc190834f0562039410487a1199232a40df883b05860b2c0f2841c856301dc1d383df0622000c15a8599102210ac301802100f60b0434080e504121e846648ca910760b0c25282bf0f6e148c42286eb0dd22814501893f124e24bc2da83cd02f609ec26440b3903a048c03b882d0746006400182b5074e0eb403d86030d520a341d482090616185405983290ada084431b86330e9217e44d889b311ee47344b588ed07c209ec11082ff05610c2e03b860300f60a341d482090bfe000c15a881d0246166441688110746008400c83ad05821a04185883b1c121ccc39b83290ada3ac42fc8e2f02ae0c7418f89a91362076427c807f0f7e1f048d780af03ee4762185c6810752082400182b50b320e9c21583a300321aa451a88352bd2084409089551302280c7458ae1108a133453f87b712d21cb4194856d07c61cdc31991cc824335141e440e58dba048203bc819000601dc5d381230b3220745fa80e5071e59e41858f6b17d90c2e03b8603074220745b28b7d01ca2cbc1c78cc9042e366c6a0824b93ce3b3440540e5800601dc5d3860307421e840918599103a2d945fa8b7d14be01ec1d4830b17da039439b86e310163dac5c989e713d627944f6831f19b2347c6178c4509f20f1c5dc833d1622011c1e8824b05fe34ec1358217055a1c3c1d984a50e3213f21e8c599008e092c1ec86450b6246ac29b83d087b312bc25383d1815e220a1e3c7bb0dc6166426b807f29124d2c34187ee876b374c3ed8f8114d6220a1d0c07717ea2f8c36e8003174e2df452f807b0d5233f4072880b13ce27ac6a28cd91a8230bc6e9881d16ca23144f88b2f024616645c994cf19ee16c41d08637162223b48e743158efa28d437b81790ead0a8e11185990dba202c23389e706260c546a28cd90fb61bec10a875680ef213c3018077103a048c0018b690b3201ec1518b7316ea0ed45a68b1706223afc7b543b58246000c5b48599103a2d34517830b0e6e2d9c5448b6b0706202c2ee833d8bee0cf21c1c7b913ce27ac4f289d9188a331c18e831f2612218c557843919c90c2e3d08382854720743d0800319921d3465483a9042e0a8c25281231d7e213c5b48b75169a2c5c2cc831106162dac3618af929ce032c843430b962e32a425282170d0207e44f38dbd16cd07e62cc8cd91a8224bc76885b51bd205ec1f382ec8213202c8c889e70c523504846883a80ef01ec3018003021237b4091881d109e2da45b88b73169a166439c80771d7e572c64a407796e62dd40018b690b322dc45178ded01362dac0fc8b7316e24e741ba873900062da46f68b6700ee20d418541f98e721ee42cc8a2f13ce27ac4f2837f1a8a33644e18941188a331c6dd86731ba60c7c43192ef15f207e43c18b67004a31bc26883998c6e008a04dc7390f721a0453c84db09b20dfc9ce837507b203c48d785d711520c7418f8a0501350dfe4f389e5138625046638dbb108a10dc21c83c6867b21641d0830c842b166431b953282831a4c3ef410980062074091814100f60424091881d0d52000c17386150bba202c4f389eb13da351466c8c2f1a6e3fe44278b6916ea2dc45b38af90b32042c25985f90b6a47343c181c781921192084c123103a000c0848141909e2da45ba8b71162e2d3475f85990622119a084c60300f6048c40e8003109e28bc5b48b7516e22d345b585990dba1d1c0e38423042a0dd42ee814104ae28d4084807728e9085621c84370b32312423389e7063a270c41f83c6838f2dc403d87470d021b740018b690b322d34517834d042a0dd41ce833d19ee260450185d5235e211426680f10f6e1efc3e087351b6a0db44fc93e91a5e2d9c05d81a500ee16d46c38a9f07ba24fc3c18781063e071a19ec4b316cd08563a386810dba1664624846713ce27b418f8d451ba62d9c259807f18de055c011407b903201ec1b1854100060ad440883a70c060e8c19e881d06fe20b42a781230b3208542dd820a842b000c15a87a10042048c2cc883b07ba207441683a7075a33241d48217051a37a44868c8f120252b410a8e69079a1bac374815b04f61dc455f868514e50cf603d8003103a153c09185ff07460ad42cc88d71352082400c83c880f72064001881d067a048c03d8b7d174e2d2c5fa8b6517da16642dd4383ab6257aa19ec81d1f6e180c001812300f62df45d38b4b17ea2d942cc8383062e0e645f187a1199232a41d48217094a0cf21ccc31707061b744a089e7009e2e4a1a7ce5d1de50cf659783df1b3643f44868915191e235c67583cd0dd61ba42d8827b065718cc264407b909e01ea193c5991e090bbe34892ee85a31a142af861684db1a442f341c38dbe13220ddcd4519b225041958c6e832f13243238fb482e303e447a41458d2a005a085c5991ecd01fe253850b099e234a001c8190c061d543a7865f028a1e84b3380030746042c1b181710179000e3aa865f0c061e840919667103a000c0cb8b171d7e2dd45a6807b062205c45b9873f0dc6081c03f8b6a832f000c3aa8603103a1e84b3383dd0cbe048c4278b2f071e2fd4b3c819717da1cfc371820717723ef405d8333121a307498f807f838601fa0cbc7550c0620744278b6500062cbc3d0966719921d340b8821708e601c46cd8fbd1a1216f20a2c81d0e9e000c0a28ded032e0e9c14682090032) (ReplayFast.packedGroup 6 0x26cc6638c5711ee23a448b83bf0f7e0fec10881151e4a4b2c62d43fb8722011c7909067120624144a48a690b0e3d221dfc311108a1dd421183bf0c220cc215ec3110746082c3108e0b1352331c6388c5711ae211461880df0b4e169421c82bc87c3221409182c10b3e0e3c00188190446006ca5689a90df20f7e3a4832887a3056c0ac800e87972d0c58484351bcd0f2610482b50bbe51121e3c6810bad08166f683ad04120a3419482b50bbe006c1d182110416188439d8a85111e032c90b89a9136216742cd84d518e2315c67588650eea1dcc7c882050a6214320d9c00303660e8a1d4c1eb089612221d0c84d17950e5e2228486871f010401b437d966e009457a434f96863dac5a041ed875607b40708150867b469474e430d897e05a2185c6eb102501561ca805485e33c4404c42cb85e230d464542579e22095a041cb3d0aa22c0a020c04108c1013653186f680870e941868f2480832fec02188190106048c40e8041059601345d08bef17ce2d7c594859906220e4c7b542ff8d0246bc8d3884485972064041881d16be2d145f7817317cd0b0e0d48a69210902c618b859902b603d405f80b081072fec001804302462074020808305860134025906f10661aa422c8a5317422d7c5948b8d07262c2c2cc880b019635f402389e713da18cc31b8d411a6e29a483990788587020c0208123103a20645d08b4517de2d7c5c68599062e0e1c6de89e713d627944978941185e331c60e8833086a0d4477e80f113fe08fc11b83170b9a1aa416188450f6e1db439a861f099a05640ad896711590b0e35486730d0e17b42f484cd0bee259c58540838086048c40e881900820ac45d08083009a2ca41c98a5317662fbc5af81b113ce20cc40541b186221a0466c8d41124e24bc7689399042a3d8c0bd86eb14e623b454385090ee2289c1ea404d8006104c11a839f045a06c40f8804c81070104021881902462e84158881d14a62d145d98bef16be020c21a868106fa030c40587370586281442287b70e5a1cbc26682371d1637bcace42c390ee22a44ff8ca51d1507763b6876f14e60f9c1e640c386fa1a0421a830f13ce279466c8927125e3f649cc8cc7183a13e410a817b108a15c41018aa50f7e0f9c55f40838006048c40e8bb316522d7c34084130106588c52680c3045a5022041c0030f5a1eac95180c2808720645ee82c3008601045f786dd1742294c354882701062ca41c981dd0b321a449778b0b193e2e34065880b13ce351466c8d411ba61f6c7c882cb2345020e001812318f208d41cf85990176085c04188d7193e26a44b986f9024a1df4b1142cb8316191a162ccd91a8a000c209894118820d0c31482171842588a161cbdd168a2fbc0208ba10246166440e8f0516bd079615f86f880870b1440c8bdd05860104158804303ca07760018ba116522fbc0ee862908ce020c1d28b0b193e35f2161c2c3058b07941c98b2885872f740f280410c9e4d845948ef703bb000c36e846706222d7c64f81dd0806279c111883b1a8a308215fc77d0dea35fc41d42b18b323a62101c101235d07be21d8e9110890796001881908260104021839f193e2e845ee8bef26c255ba0c6ccdb2419010e40c8041103a2f745f78b4516be4d8478240418006197c021818d0bde010495b83cb29490636021807100ea048c40c881d031906fe02387d70262078407b84f0831b20cc5fd8bef16be2ecc5948b0b171a1a042cf83930622081c6ed86e90dd6279466384f9235e463c0fb87c1086e2112021c0430006197c0c68fbd037e07942f785c3008215e436786d90d2e07cc6ae912a83cb17bc7de865f0006588c11a80e700c658320dfc00300723c442f78d93002e094497692a71f7a01048578372831b06340918819103a2f745f78b5f17662ca436e83110b3e235c4f2839303b9063602181230006206432f9623046a0b14173818d17f62fbc5d98b8d15122f9a0c6c003073e08d41018e6a8087197c001818d0bde170c02184c100820f2c96b4043831a06fc32f85ef0b86000c02181f32121010e594865f103a38f40c985ef0b863ef405d8c9f0086202c41d89e707ba30da0dfc65f031a17bc2e184a50006206497c96230efa3acc64f8bdd0ac22fba0c6c123103a06340f28123103220740f78ded037e064c71e880b13ce10144a041e5824620740f2818d80ea064c71e807117f62d145af8bb3161610d46ac407180060e5c2fe818d00e101d603a800283cb048c40e8819037e38f40c98bfb17ba2fbc5a28b5f17662ca436e84350d02167cae994ad288248ac26689e5046e1edcaf7880a837f048c0018819103a104c9a38eb3037d07662cf8466837f2fec5a28b5f086a173a0bed5690ee904662cc8cd90b6616c47ef892f023212ac40a41198b3233644978fdf0b66219c3ec88c122f503fe33b852681cb387c37c40bd8c3a1dc41ea40b38dba279c4f28cd9125e250427c8dbb021616c42d986190c2e0c7c7448843096605f40ac84df0f060ecc3de8a6e80f71f34927402b82320412014c6dd0f06088437c40278056009c01491d7144501de07f889080071d5440c807710220e8c30180210032000c15a83ad00f6207441680b304161884091832901ca08243d080bc81cb1664371873b093e12cc6bb86f7063e18dc0ec89a8816701dc40e882d1022180c1d180210006))) (q (q (ReplayFast.packedGroup 6 0x20640a1828d10220ebc0218193074617fc00c820906c60eb4091881d105a0f7c21a867904460c3c37c8987135226cc6638c1d1202245c1a8884513fe3c8419887c104760fa407f41dd9032050c4088281056a0a340218363061e0ebc1d6819307462074416843508c21e84091862b0b3219e415e8cc91952085c252952d0b6207e437486eb12e6280c647890103ba211215ec3bf07450a0640c81431022082415a828d00860d8c1d783ad03260e8c2ff881d105a048c21a830f0c56166433c952d11b62364a2089af19d608ec1f483e71fbe1d5a0e2cb2f164e2c4c58a81731649050e021804102862064001881d038a023c0ec8e3d0246064c20a884d14be2d2c76c879b16ca2fb45c9880b1ed627ac4f285a70b4a311460e889913ae1eec5478c3883b32cf45e78b5717ae05cc5e641c5838a076420a426796ba3dac5ad41d983b20714020814310321e8440e80431c7a048c0c98405195212945a58ba717ea2d940b1824a83b321340e2c041028620643d0881d008638f40918193167a2c845cc8bcf16ae16647b58bcd195212940b189e71b7a2e120b1c59919b235047ec8f370b6a16c47b1832a8287010c40e8e3d024620640c9823902860af44268bb903b23b620a1c0430326058c40e82391c7a07140a1841484730e845f141438326000c40e8e3d038a213467e8ed916ca088c62486dd13ce27ac79f8d451a82347c2f986f91bd22e4c1c08b110efa0f7471c82f902850716001881d103211645e58b21179e2d5c62487470805058e0b18122833f49fc6f688ea82c7058c0218193033e2f8c5d38c490c5616644f394cf25e9067e42681638086064c5e58b211732254408ac7470545010e001838f0086048c209881918f208d41cf80bb026e045415a842d10220ebc315859902c61e84115822d107619ac47982670a8615344f985b3094632a411c873712e61334105862120aa0b020b1c0030246206400d85ff04121cac1944115871e010c001839f026e31e405d82351032104c091811502c61e84115822d107618a433588f304ce150c2a689f3094632a439b84cd033e164c426959a833f2eac5e78bcd17ae2a245c24163871e000c0218123073e04dc08a82b11032104c1738163109a2f8c5fa8ba70f9e2e4a0c6c003073e08d420992a709060c248f6416397962f3c5cc87cf170904561c7804300060e7c09b8235082604543d0883b0cd60b2c7578092826f000c20993471d6e375208ac003071e010c40c839f046a31e42098123026e37b416581150f3e0f94a4f8f4d10761df44268be3174e1cac5c9413780060e7c11a819f1a96063208ac0030086048c5cc8599179620645e786dd0e8e0e7c40e8b57148608d463c841305961aac3cf8b0307ca0e74a4f880b02f23d3451c83b280870e3c00181150246206409b83a300860b040e2808f1022058c10541c5871e0454091813700860b042cf8607051a1e8440e882d06220ebc40c83a3056a18ac0e28ca9094a2044412952d198636cc21c84370dd21bac4b9890121620b440ad800e838b04dc0918043051a2074416831110320e8c10586e30501010e001838f022a207409b882d051a0ebc40c83a30036048c408837b011e082c3108329008608441d6867908b60e4437181c50b4e3b420e2c6e30cf20eb422d8d41138636843ba827f03890dee09b83af071e045409188110cf20a3440e882d062220641d1837b077f082c31086e30a4504de1c78115026e0efc20a838f022a04dc1df88190006207409183930832023c4268bb917ea59e45f6859f1ed510661c9838f022a04dc1df87a1103a10646648ca9042e12944268bb916ca2e9c766810888330efc40c881d080a048a1dfc81900061e8440e812317562d5c5909471179e0e4c2cf8f6b179a023c6648ca91732085c25281090e962e1209bc3bf026e10564268b2e826f0efc1c78003022a207440c812307261054047884d14be2fd45b2967917da2e4c3cd8f6b1016279c4f589e51a8224bc6228f6326121eec44c80ff1b422c44021c5f3008503fe2d285a713ae26ac3ec80ff026d105640c881d02460dec20243bf877e2c82202c393109a2fd4b3c8ba717da16647b543bf9032000c1c78115103a51c45ab8bd714860e4c0918bcf077e023c3558bcd170a0f8637187411ed6202c2d385a513d627946228cc7209a1c6c98487bb13ae2abc5138ce4877f2074a38839302462e642cc837b1ed62f321bdc00301263324225811d1cce08bc4618eaf00ca37743024115903a04541bd812310320efc08a800308b20e4c1f08be314be2fd467e8b652cf21b741518223174e31244f389eb1a8a350479f8d1f0df200a42f9878117262c445348e391dd21d721f0c115109a2d5c1f08bcb10322f3c08a874728e22d5c1c983bf0006116462484038dba088c52189e713d635146a08f3f1a3e1be40148de90be61e041f48b8516060fee44680471216419a1f0c311072621345e58b990e8e088c62489e71a8a33646a08e2521d6250419a8f631f0238a436f87571c5613221dfc81d0246206408a82bd109a2f8c5dc8bf5165e3984b3c81d8857b2f2c5e78bab164251c41c981d8822b206414682090bfe20441c783af02460f8444285cd0cf2000c40c801b057a045415a862b0b32164208ac7130b9a088c00188190746006c1d6845906521d2437c89a91362) (ReplayFast.packedGroup 6 0x4e4a11881d02123b64b3c846681f3000c32f85ef01f228d441a81f11ac61b6484b87f1085d042611187470086197c40e881902122d7436e8c4913ce35146a086fb0df212943be85c9107602ec1ee8de48213088c0918003008604e440c84590622312423389e713d627945848b8b1a82347c27c8e390eba3d8c1678bb11cea463c54b40f3804e000c02180410272508c0918819103a11645978a231fa62c9c58a8af30e8e03cc5898e3d1632011c6ed814308cd03ce0018043008204e4579881d162a20645938b2f2846048c0848b1d0b3e03ca084c7470006010409c8af30cbe17bc2e184a501f21df451a86f703e226c436c88f708ba2c6207cc65f000617bc2e1911b294e04e441d92d7082e0244890912b08f6070434b85e51ab903ce51186811892119c4f2837f063a13e43e087bf1d123b040fb84cf1631009e1c78819004d029e18889e713ca350460e8de9066a0fa405380d111462a0c76840d38b1a3c42052c21f090d009e01382090bfe048c15a828d0b32221411194ad1352168a013c027024501de36e880b13ce35146a08e57076a3b4203acd451a82079437d402780ea009c5f14075804e2cbc1c98ba717ea1d1c1518b2e804f01d41a68193004e2c8c5ed94a9173601dc92d407f888a005c0f5848480ef291c1738b8722ae1bac37484351016279c4f28cd91a82058c6638c1d042a3d8c257835113fe3bf44448883047e01dc4334027903a01d41a681931c7a009c5cf8b2716ba088c2cc87471892279c66c8d411cae3b440858f6303860cd2013c34d1c7a010c001802703e6064c03f8115014a2d42057c2230dba35146a080290df637a419a84b107d235c4a5b40a58446312423389e713ca0ac46a08c1d0bee0cd477e804b04bd009e052881d004d02961a68193173e2c9c584916308d1009e1a6819300861aa403f8115004e2bf203fcb1b064e2c5203ac043000601d403f8a4716462f6c59f8b9b072616640258b8720de36f45d689e70362496a03fc81d0e8e010c001807500fe2e7c5938b4316ba0e4c111831100962e2c83784b3009e455c7ca810913ce1df46a28c9880ff1d1c021800300ea07cc36e80a506ea064c1c993052cd6288c58d8b150b32012c58c906f09662c74340815700fe3ac41e3877d01e21f2c1d8836c80ff12cc2cc800300861b740f98127063a0c7c75780170b1a1b542bb80d3135226c4675807f0b6a02bc8ec40d38dba000c0148dd30df60c5401192d7091a482a052c0430dba1d1c00181f31892279c6a28d41014a088c15186fb0df22cdc5a883a5062259ac15f40a59892279c66c8d4513da1b743a3800316262c6c58a85991ba6119c18f804b163241bc2598f53163a16c403f839880eb508c40e807517b62e7c5938b5d16121d1c11183111016324443d4075a84601d457e8af3022a2c1203ac043103a508c354800308b201d45238b2317362d6417380018622032c2cc8d7d101618dc31989e713da33646a08f371a6e16d47b1833514d21d64465906d000203cc047c1e120f101d602186a9004f1d1ca118c4913ce27ac6a28cd91a8230bc014802700ea2c6c58c85991ba612cc0238a25038e16d203ac7471892279c6a2802913d6347c6a086dd0006116411182a300ea1bec5bf8da109620fea03ac7471892279c6a2802913d6347c6a086dd0006116441382a304461bec5bf86f90eba38e425884a9059e0c0449a8261120d010e40c808f014a01d409180d3074617fc1048019102200dc0018459011e104c052804306c620742a7882d268e04dc1ba8211075e0f7c19480f90cf243bc46c88d5100e263c61f8893204a1be477e84b1095203d401140f9886a05c41d6832901f200a413d89a918ae323c436877682e31efc284835129061dca07cc04702e2239c48d80f882e3011c2d285a71a8a249c37c8a85042e086c258834913ae2a1c05d83d50ba609f40b84143886a279c4f589e51a8a347c6638c1d00520d4407c40d3814a000c04784130642010c22c8041103a04dc9a3837502862f8c5eb8b4b19fa3b645b28b111e0a202c4f389eb13ca351468f8c1d0052034c0528003011e104c9a38b11103a2d9467e804316962f5c52f8be3026e0dd422c867701f2011c8f840d39016279c6a2802913da34dc4f28c1d13d630bc68f89c3125e3c1436e8a5f0b562e4c02380d301f214242c2864509fe12c42b3823281f316942d3831703b20d641ad823f047603e420441d9886610c45478a9720be275a069c6310c5a1ad40694143909a2f2c5218b3d179e2d5c5818317086a2e146ed8f0513ca331c60e835113fe45e411f823b0811029640c8123014a204401b80a5008620742a7882d075e19e415e81430006023c20987a101fe20ea0a1c819014a17fc1d182091022029415a83af00860d8c1d68123103a18ac2cc86790a9e20b428a88d911aa1f043df898f02f640943f086170c32142c0ad8159001e008c11d820c814b000c020808f082602943d0883b0086207440c812302862d2c5d38bf516ca0e1c2cc83171ed603fc5f64143814a010c047884d0006010420987a11076207440c81d901ff12546af8ca8814b010c40e8819024602945f18b4b174e2fd41938b64814b0cec11c884d17322f3c1938b56811f206407f8143102207741d7804306c60e8c01b8003103a048c047882d0cf2082c0528f1681ff)) (q (ReplayFast.packedGroup 6 0x1065f0803b908e2f8a01bc847174900ce0018440805f000c6008be30a722fd2013c84717c10086597801f86ce000e1c78003003e104c02180270f42588c5268309045a03040db401f8006010c013801f0042313c1c740218086009c00f80710cbe3cb200fc38f0086000c0138819003e0e8c40881b3004233243a694a70076590c117401f804e1e84091881d103200bc0c98e3d003e2d442cc8267092a010407f803a803f00dc013881d005e38f40c987a11032007c07f81c5004e000c02187a101fe20740f989a7149a0c2424392cf0846048c40c80330bee0edc9c682f50d7a49042f4873701e2202c4f28c1d29762cdc2cc834e803f010c001803703e6009c40e802f1c7a064c3d08819003e4b5c85c85f700820714019c00302460ac440c834f00ea293c5fa8bb117ca00cc024407585623dac0848baf17da292c5c480c31b7901063a68252806f000c0218027103a00bc71e81930f42048c40c838100ea20ec96b8037007601045a8859904cd01060178381008201d601387a10006010c40e89a7149a59ac18481eb0d96120c9c684568083000c0218027103a00bc71e81930f42048c40c86ef0d52116441d92d707ba00dc01d81c500822e7c5fa87af16862f941998d0913bd010608485991ed62c1c5258b8900031d2c000403b8086000c01387a125ae163c41d874d273e1ffc84b847d0f9500be013804300061e840258123103a206401781f3074a41bc75793052cd60ac400b87cb2cda0a1c339836d0e6e1d34078803b0726202c4f284f92916530c76083111ed62eba017c0270f42048c40e9423005e2c545a88af7169e1664065874b1b7a35f44f386290c6e18cc66c8d41107616d41ee84a7067243743ac402f804e010c00187a1284620640178629134e293414d8309026a1cdc3a6880b13ce33640208b9f0f5e0492020d423101627b469b8ff90246206402088050b322e9c5bf8b9d2ab60f82020d423101627b469b8ff913ca279c091881900822cbc58c83831649010618894ad1ed605345c4403b824620640d08b2e805f009c02180030f42508c091881910764b5c1ee858f006e02d43e5847b03d6070423e809306d618343ff823705e630d43db87370e1e202c25289e713d63504622803b0e3a4db49ae8b270b1600ba01dcb25173a55ac58340378b1e0adc27a90b903d611f4a42860a804f00ec01b8043004e048c40c803b074617fc00c8209103a01d404d82b50a9e1664280403b8086009c09180031032010440e926b00ea00ec5ed8b9b17c62d6458280b1167e026e07b809a81630e742cc8a47062e10d4173880b13ce27947ec80b11e6e331c60e886706a227fc8bc823f1129026e00196230ad2529c9358235073e02cc90691ed11b901d600184130cbe599ca5383468077000c0218027008249ac04d80751d6600ea03ac00301ee02cc2b496228077010c013804105ce000c40c881d24d6048c03a8b5d16a228ac57b86dd0b3231244f38d4519b20b14014839f16623f645148025062a00ea03ac043004e01041738003103249ac091845900ea18a452680f7053631240798599146e2e7c5d38afd166e40140a14109974e2cdc0b98b9c81e731244f389e513da33646dd8d371ff203cc5cf8b09168602c401240f3989227b469b8ff913ce33642338f05063e0df203ac043004e010404d82e7000649ac091881908b2588c3be85690166312403a89e713ca20042cc8d45183a1be451b8b9f174e2bf459b814304ba27fa03ac043004e010404d80030ad202cc51a81790efa0b9c40c926b024631244f389e51a8a33646dd807508ce25045cf8b0916861b7c5c5810b0162008c7cd40b38006104c0c6812d0892425c2a5409b804e010c020800324d62074091881908260ac405983751d660e741a180f716122c4457b8a1f15fe588c36e809b241a352c66d8b068167010c0138003008249ac40e8123103231244f284f901e618a407b80b316622d9457b8b5301f303f48d740b3989227b469b8ff9056202cc2338bf517621a041e540b385620c5c5688b3716962d0c34080b281ef1994001926b031a31e41cf812d1e22527c8d294ed03021f4c8d940f38086009c001804124d631244f284f913ce1d1c09182b110322074b118a3503e217c433980f316ba2d449ef86dd073e0b12079c0410086009c001926b2c4628d40f885f10ce605e43be8c4913ce35144f2874702460ac440c8dbb00ea067c2338bf517620f2c0c6839f1a9616ba03ac00310060c5c18f86f90dee085c1108757046a2cda013c027103201d414682090bfe00dc00180430cbe207441683110446206400c8139024608441c880f30b3e0b0488d83df017644ba079c311100e52b448b89a9066a40ec37e40758006010c013865f008204e403a8b0505ce03cc2f780f90b8612945c395251bb613344ac40f38086009c02082e7000604e4a11880b004e000c02180410272508c03a8b23103a2d64188881902462eb42cf8be30d022c145ed8a4713ce27946a0892f1e6e3b4427c8f631b421bac76080f70fb2219c30b88890a6e14ec3228b8680eb009c0018043008204e4a11865f103a03cc03a911b0bde03e405d85c31c7a129400188190e8e088c19a8913187e3db437d86dd081501d607980270006010c02081392846197c3a382230212200440280751f11042600180430082) (q (ReplayFast.packedGroup 6 0x2fac70587812016296c68f8c450ad6123c07984b68153000c5f98c0127662fac93f8bb700a2000c52d85ab1a8a35047058781126a322436d84c71b8e12da053c00317e62fac52d805106221b6c6a28d411da2382c80589e31bd20cd4249878107d202a444488a110cd00fe00180410006125c063803f108e2cbc053884721d9029e0038f88807f000c0638005165a50b400181e3097211046008b91009603440cc8003077a17bc22c8a5b0b5631244f389eb1a8a350468f91b11ec602bc40086e1007e2c3c0f98df9169250d4053403f808e587401f906681a3000c5c884590ebe16ac5db8c4913ce27ac4f28d451a82347c27c91b10212048c40190f1066a05b400181871002463c3708a5b0d0246bc8018a83114624c406883f91c720bec0fb41239892279427c89eb1a3e279c6a288170df602bc154816d04ea13cc745410980062e445db8c4913ca13e44f58d1f13ce350422c8a5b0e260c447b183350176042432580af1002048c58785fd03e6155484a90b70b96052434a961f0989048e8c7875d1c722b841678a96815f31244f38d45102e1bec29e80ae821331244f284f9198e27ac68f86810b3e081c801918f14c6289c4e788451f4a1f1a063c075000656f45f9800318022cb422084b9092e0014a1681e3102e000c3c087831722012c40580af8006296c22c86a90b56279c4f589e513da350468f8d37021202bc09a8b490246031a09ac30f03ea356a079c00314b6116418782611692241c51e8b0f008e38e41549066818f000c32580f3018e2c3c6f2804710f904960f991b9076d045676990968213000c52d81150211048e00189ed1a6e279c4978d41018e0ce419a817f030a201430c87d70d0242a2063c0030176031c58785fd216d02be0018d411a8a16ac3c7888d11121b744859067172246c40238261126a02bc46b41158312062c19c410989361922024c1f1009103de0b6899081e70e940f985fd260a0f040f4801681870c1c00b40b584de0742039c003097100160018005097101760018bf8800b000c0028496806f000c24b402786220c3c4168a3d06c5001601b8209004e082c36d82b5051a0ca42ef873b000a204402e8193065a165c2cc82c10d224bbc108838d074e05b4102405d8006082c39d86db065e0eb43548811018616742cd805d00e6087443380f3044a02d4320888881e70fd4321913680e73d74637405d80061aa41d6832f1022030c2cc859705821a442cd859d0e761b6c06585ad042201cc79c836300ba1bdc2208c3f279207cc4fe858d0da620c421083dd07d60c241cb882c80bb032c066878b0f1223b426488ab1cae091448d805d06b206d408340c38e761b6c0dd9543012a235c877909912aa26dc32089a90f1603147068c6f043a0162002c73b0db60ad406180051021030e4028323064a339a002c2b5100a471c001830f06c60ad419780bb01960844002921d02960b0205ac59d14d61d5c44185b919c612d204ac3f50c8603348724037812a2e9c001803680b30164441896f1306162425484d109ed02560018095008102c61ee807e812b0084013927f012a02c402186db108e2e4ca6780b513ce39849ce40b59a8a33640dd84b51b1631bc2cd878b1052087426485b88163000c93f8c0117221104058880b0aca0dd40c980b383e64c142ba40b18006279c6a2822329ad025693f809500861b6c4238bb91ac22e4ca6784d7037625544db89e709fa3554131880a812b000c60083651722596c5f58bb70db606ec4c089b71b0620f49504043908e2fb2017c3a90fa1009e01782b5051a009c02185df0162064c1b1830f00060ca41468209065e02d404a859902d902563a480b30446471c06186e10dbe0252061d07f1ea502d600182090e920a3411185f7065e00641d185ff1d62422c7b0869104da14944aa93c9099a3c4a058c003009641bc220407787d6284c21a89110931010e01782b505820a34104802700ee177c021819306c60c3c00185df06520ad42cb8209065e1d248e380b10dc21b7c059809589921e244da80948167088c3c583f31c6d02c6001832904121d2415a8597065e0b646f8882f0791010e00183290ebe0b042cb8811065e0eb411187490066010c05d85b50c7e25cc4bc897d0f161e2427c8901187e245c0b6918f18de46c431a868110061b8430c8617066e3fac46840438096165c0f983a5260a051c0788111002e026c2d8804312e5026e314837680ef00bc160828d004e000c19485ff00320ad42cb8209065e0f8c3a486290c6a261c1b1800500e307cc1e0833e807b52b487c402f800600f40108393005e0b9c40589e700ee001c038802107260b9c40589e700ee350466c8d45108e533c5c982231eda31bc7d3882f21e101de0018d4119b235145f08b912cb6395c001942d22723db46378fa7236243c429f82af099100be0108393005e000c5f9800317c2296c0f18077054636fa03ac021005f211c0174027804e084415a828d07220ca4146820904463e3c3bf8805147501c64108b58804f000c010803d004e508c173880b13ce2084001807116b2001c5f040719a8a01c400393d915ee2d3c7128f8e80e3000c587877f1721009e001807500e2009a03ace61005d01c6423800314b62fcc5878b91072a032c3a2804f00ee279c5b18cd903aa03ea024c401072d010e27c91af02d9) (ReplayFast.packedGroup 6 0x12fc50a81f101ba05a46ce80a4832f192c3a681f3212a00549608d8d07821a547b884eb041e1a7a09ec03d108e010405a8163007a02d40a480f31b7a03cc34886a913d627946178cc7183a3bf44ff80f1046e16842f6924f0bee13343db8fa1026e21140d2874b008e08fc2ad8534816b1d3450b869101263c4409e81eb023a399c05a410fa3c2043c2d0417d8e9a05543c9916d0c5d015e07d805682df110c0f983a525d64c140a3848504aa06741a94125a97a1ec202bc05717da2cbc5b288110212001c78d405780ae00dc0928143075a0a3410582b5105a0c440038981136e280c019832902de0b042cb84d7231e02540b683a3003618843718d3102fa235c16a827b12e62adc53288ec82df050c146882d000e280c48d83eb06220ad410586a90b9a05b41d1801b0c421b8c0b78845032e084406583331226109448641978d2217dc79c8c3906c505be348814307d60c441d68437086a10e41b192ef0422032c199882312262434488859b0b3a271c64789fb115e1dd43b988310a0a09fc3218812824b015c01b81250d52211c0a68139024604d407980d1033e01040db873f1016279c4f589e519b235044938ed1185e13e48358f810dca1b9ca448841032e0f9c32384c902dd065e7c08311029a37a40cb829f07990496019801f006e05b402b8847029a048c09a80f3008206040a586e30e7e202c4f389eb13ca27b47688c45198e34dc2cd859d0e3a383402581710fde41bc21c8137108a06b483c405780ae00ca083c12301e603440c083f10295015e01b805701f6041c4168143051a204410583290582001c26b89b70e86218c2374107806e015c0838109024603cc0db873f101627ac6228863007d041e07d80ed908e033e5f68b2f01572e4c5b2873f040102961e08f11091102163c980ae80a705544f48f76807f05b40a5403d807a00fc1ef8208807b00cc01f8811006e1aa41468209000a116403981dd00a60294160859f007a20b40558363009602140f9855501ca4a3c03283090606121c86484451f4216347d587fd0efa29242ff80ce810b0ca4111830f0582167c34083ad0422011c07e8de709420f1c4cd8ff1087a2a0c04240e5a4be07cc2aa928f00d61d4498d8c1e815700fc408807303ba014c01e882d014a0b042cf8681006e0a34002807710420ca410482230582050c00c83a30bfe18947d989a913660c4c27c88e9207a075203bc44303e615541d284ac807b00fc05282c10b3e1a0401b828d0412050c1d68005000e246c0558363280a3bf410880f10202155401e804b00ee2a0c3a886390c7601ac14d8882815700fc0a1828d000e2604473803704120014111803d009617fc1dd86e10dbe07542fe81f30aaa42dc1d280e303d24c14524806b0de2005a052c037007e0a341048143000a17bc01c80a5105a1114111832901560d8c187882100320e8c2ff86251366245c19883dd024a08441c0804709060be407240ab888a364c7d08017060e408c12882f709ce0d5c14780ec814b001401b80390bde173401f828d0412050c1d68311000e0fac473891b0446284c1948913121a30fc64791fd23620e8c0528363086a3bf44ff8e69079a02ac11d823f02b2275c43788ab11f2041c1418047053a09d2052cd931e220a6400b84e7155a0c1c1b9824d01d9014e01f881100e6077422c8037051a08240a180050416029400c83a30c42088c31289a91366331c6388c5709f2245c43288631c0a4c2406f810d18ee08dc266836304ee20b40f182c10d02167c42281b900a5078e22185ef1d4e179c84b8d8103f605da053c2bb07fe57fc35f80a682ef0f6c80f911a814b00fc104820b0db6204403981dd028600dc1468005014a0b042cf803d02ed02962f781e3105a01d40ff80af03d61a6422380a50da5078e2f7820904161b6c0a1831107d60e2c4f083630efa364c06341dd807e0a34104814302da0e8c11186251366245c63b88a683ab0ca41608211008e463c570827104ea1284167800e814b497c18483ff0149071e41083a28007000c82441c58006207a0e1c0030cdd070600183788377000c35241b78006501a0dac0030ad505be001816e80b7000c02d41b3800617d20d8c00303a90686001965a833f000c1b24199800657320c6c0032b79062e0018d56830f000ca6b4185800615220c0c003276505e6001921282e3000c9db4163800650d20abc00308a505360018a5a8297000c5f9414980062d220a1c003065d04e60018b2c826f000c587413580062e92091c00317d504560018bd48213000c60040f380062e42068c003176d02a60018be08083000c5b1403f800600fc02040a787b6388c2f440578c9617bc02b403f800600fc24b40758bde292433081f10802045436940578d22014484a80570d9d01462f7826c807f00fc05380750152211c5f68051108e001c87640c783fe02be3e887f50fee163406140a9879e029a03ac075014f000c01f8b2d285a029c0018beb03321d7c028800314b635146a08e0b20163d8c6f4853d07d21e3a053c0031802213c22084b9285a00fc5f58b2d24fe00149d980a716c602a42f780af136e280c2b593b72402133451e82370bce425c6c0830703f6186c20f40af8006029c0548b6317e62fac52d927f0b5635146a08e0b0f0224d41878b49147a2c3c05789eb1bb62e42057c00317e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4466c8d41147a07cc357821514ca3f7c2d88b4b2372129c18783dd0eb20cc2052cbed17261cfc59785ef014a0d7c330925f016a1ec41848bf501561b8c58880cd26161afc36589eb215631143db80cf819e1c6a016c01f00ae00b409e408f83d601dc2aa81ab01c901562fe807703e61554025928f01ca46e43d28309081a005a016c45900e2015c01b86a900aa0694223809101a6211c09b814d024603cc09a930b0e7e16644f68d7d005a34dc31b84a7011e41e2069c69903d617dc08993c90da607442c781950385024634c81eb0bde024436990452191015622c807100ae00dc354803d108e053409180f30e7e034c09a85991a9e279c4f589ed19b2311469b821501da04dc01684a720f2011c02a81a9011f07840478261119903b651e80e9904205c2069c12301e61cfc2e686a903760d7c052882124be052c18480ab026e033498586bf13d6311443180cf899a4412066c48b090e110c1c040ab83e64d548dc8487002e425c33840a58bde0d7c6288fe90b8a005c22284ed060e04fc024912a80e300cc038882d02860a340038981041620440528057006e0ca41828143000e246c188820b1022034c10588110bde364c781836280e300cc03880cf021101c600f80a5006e11640d280570d5201c418880ab108e053409181350b3203cc0668d4f01a2279c66c8215011e1b0c09b408f9a9e27b469b89e71a82032c016887b066612bc15588ed1196023a055c1eb0d5216ac423812301e6033406881bb0d32364c369814924be0c2405583dd0cb617a2055c0f3019a0344025815313be04dc44989ef26150296055882d006600dc02b828d0652050c003898112360c441058811014a0ad405082c101a7034c0258f0320de0d8a069c2b50286430410840a580ae0a341948143000e26041058811060a00dc01e8057051a0ca40a18007140626dc1f58311041620442e680a50c52031439b80b50746006431086e326121eec43186131062134442289fb087223642d384dc816b19843d8925f0bde1f44855858d0d7a005c14480e90bcd02962f7814307d60c44105911b0b863fa462880bb098213b42908333014a244c48689110746006431089c713f61b8c30794ac8157015c055862901da042409c8123008203cc188873f019a034405a81350b32353c8ab89e70dca1b9c66c8d410b6216cc2578f63099102d601e803700ae02ac0768109027200cc92f83090cc21ec4020831101e6048c0a680c50096056c1ee8197026e4c2c4f28c1d13be052405a83090fa2087c85580d3090d065e0f9906f090e052422b941f0e0a09920adc5ef0b560104188810902a604dc98589e71a820ccc05d85c7094a19140e285830fa242aa0a9c311029a049c837814913be246c6a089271e6a37a41998e690432056c228909a818b497c18486610f6216a43ff8ea30d7a13b488240ab80ae031401080ab027b211c087c12301a203cc066c73f12b604aa062c03300420314055cbed01560422062c45900ae00dc354803d108e0534091804101e6031409a85991a9e279c4f289ed19b2350460e8d37042a012c4ef814920de04dc065802d008e1f5c25782c300a9031609180f3062205342f7911b0b863fa46288d5d0982148405280b583020f840a540a58f261f443bd8291287501c6423804080af03ec0528811051a050c01e80570e9a00dc416831107d604f40d2832900e218a43258651056a1ec405a82c11f6a165c06280cd0066050c41683eb06220eb40be801b074620c44fd89f5127e3e1446c8c8f14ca0c2a05ac4210286001c48d810f0d8e212c3ff8309074d01c601b813d0d2a0294408814300ae01c410880b5032e015c0528143051a20b4003891b102201c41088037027a02d4160940506c600f401986950e9a07ac22591950da6093c79588c3097e16fc6ca8a14816b1a540a1828d105a001c48d83eb062200f43a6810f0bde0ad4065884b06660e9c486817d016a07ac64786d506c639a42c7843502a60ba4b138626821f364c2d08d2306c501c601b8057027a00cc01e874d01ba043c04380711e1d065e42583a703d617c209ec0a5105a00f402b874d006e04f432887b1206a00ca09ec0571f4202940a1828d000e246c408803d0e9a00dc09e8211032e0d8c917801702860a34003891b007a1d342c68a170d260b04a0283630e5e2694396824f0c4e13940b48d97045e285209ec0a500ae3e840a1828d000e246c408803d0e9a00dc06e810f027a005c9178363032f342c4ff413d8b1a1a4c27a8032814b03ec05240db8e9a3e8406d81f10279036e3a68fa101b604f63d887f50fee163c78c40db8ca210041e080da814b02940848b2f16ca001c12540a5803e015c01b80a50065043e809864b0bfa00542e28f711b1a038c72440dd8bee043a052c6a9007a11640be813d108e053406880410296029409a819f01e6037409b80cb0622376c3a589e713ca27b46be8d41273213e469b8e8d20322b840df40dd908e00f409e80d102fa0104052813501e6067c188814b029a1aa46de89e713ca33646a093991da2307427c8f811ec61bac8c780dd0c52191c25780710b6a05240628efd13fe275c081823f11e903766bc8cc3095e0bb2052c03d01e6065c09b8ddb007a065c09b80f30c9603443a689eb13ca347c60e94050292465411b824f0eba09ac795821705f2) (ReplayFast.packedGroup 6 0x2c44010939d16960c5c5f68be30db6297c4f389eb13ca351479a89411a3e311460e8ffb0b4e202441c8c3905be159c21981d911ea225402389d718fa002a010c0010bde490c6c980211e22112434b8c512796448432e822726cd0086000812d073e17bc92192a71e4e01a403191210426425a003c5ef0c96170c0398c511aba0142002c321000301cc0008005004221e2002c001000a508c163828c800b00040c98007006e0dd401381f3000a4c142fe8555009605440f480e31f42005c035858d061242ac36c917126a9001e0008021051a0b1c019803500420b041058811051a050c01b86a90002064c1ba81f3260a00f4194804b00920ad40298d05000e20b4221816f090a044441083dd002e006404d883080a7165c3a184d712aa26044db902d231e1a2c41e87210482098c29a404983e64c142fe855503d2054400b80e30b1a586c3d88fb8807b00dc0f9803500420b04408828d028600040c98375000a08242fe8077105a001c4db8329009607fc2b981e902a202bc0718a48804300841c98000806b000401b8035051a10fc146800103260dd405982c6806b00840008375006e3afc0c980b3072a3984423813680371cfc04b40159a9e03ca004c4d701690006019801b02122cbc02b8001002a0ac401a8b4b061e2e9c40880950c6a297c02483bd007a00240298bf517261d2c6de915713ce1bac03887870231006e02483bd006a015c00080150562002401e805300aa050c1d6828d056a0b041b1801b07460c3c31a86810652025415980711236260450191af231e40f4081808f0dd607bc1b8408f8c6a2364a96898f13f612bc30c883102ba0fcc43040718c6a34147ec811907e620c202ac2b1108e053409c80d1026a05240a5830f0d0203cc3a58dbd22ae279c4f589e50dd21bac66c8d41125e307427c821502f615c4101918f06aa0bb44eb88f51d2208fc21d8e7d04f20b82024c0550065007e423801e806b00cc00a8001007a002401b8055004e00d422581eb01121d348ca824f11863dc450a80d900921f943964055807a00240388056806b1d347d0922f2bca0adc00b84e50af64ac436786d70fea066c3d8402783e60e94982802701120cfa013c74d1f42005c39795e50b1a093c27287f528fa1ec406a903e802b00cc004803d2026000402b8037002a07ac013808f006a111c9478360806b00f401b80570012000400a808f004e015401e803700ae00240008015004e00d4047c1eb0112404c3a6919500a6071412790c905ae3cac3f293bb0e59009e013807182fa071200ac037007a002480980010e9a015c042801500e24a3c16b87b10cc207c48dc80cd002e1fc4ac994bc80e300f4004803700ae1d3404281c480ab2044108882d05821e341b140359c7a007c4238b2f17262c445b280ef1bb5007e0848163108e034409b8d59029100567d0874d0e5a00542bd860a802b17f40f9924904d200542c6846d29f100060008032802b1d340af86d2800300f4004874d142e015c01b8015006a021c0f58699003e000415a821102860a3431a90c1019620b48ac8445127e354402989fb00e200641c080b11061000601e803700ae002400a8035003e00040848b2f174e2e4c31a859901562c4200fc08f00a9000600f803d006a1a640f58087002a1d3450b8001088a034c6a880530a5201c41c0807f08024a3c2c792c3018a1ec430040c5908e03cc09a81370b3202ae3a58d7c80e304747338462800300f401a801508b21aa4377817d108e053402080f3026a052c038808f000204da047c7a30d32021c3a68a17069617dc92480d309861f8c788856f0e1901c601e80350e9a005442380f3026a1664020831100aa04dca2180cb19b235042da8ae910f5015634c81eb0e9a285c2fb80d30da63c4407f4035802a1d3450b801718d6359468e86b91e5500563a68a17202600d47d0801701263154397830705ca00541c08198806b17bc3a681eb0d321b4c2f4925f02be072ca7c4009801200ca016c5030c2d002602b802d001201c4194881104160b043a18a89038d009e02a804b011d0026016820b10220a34038805701560ad40048211019620840a1915912e6315c2cc820b075a0e8c00c86210dc60f0c46b877307e60fd418980348013009c0628009038d03164db8329147a0d8c121874308fd02ae01e803700ae01c4016820b10220a341d681430bde02441af88210746006431086e301da18a4330925f018a1ec418487370156033435f813d136e033a09ec29b0dc634146a089c3106204343b983f504ee141c28582c91112098410b87051e7a0cd2076c5ef06be024488d8c510b86005c22284c1060e04fc02488b902ed00b6016803281cb043c08440a5823a113c1b6402d80e2015c01b86a9007a00b45f68a5f165e02945dc859f01ca06943a08b930096135c40589eb13ca04ec68f8c2f188a13e45a58caf1be603c405a8b1100ee05ba072cbb90b3e297c0848bed17261cfc40589e713d6279466c8d1f185e311427c8caf1be6360c078868301ca2e9c31a89bb2ada02ec0f9903f074a04ec5a540e597da2ee45c984d70d52015458880b592ce011c12082d30e4102960168b2f02122fb40388057006e2e4c39f80a5088e02440698ba7162218d48a740a5805a2fb401e803700ae01c45c9873f165e04240528ba70c6a16646a78d7d13ce)) (q (ReplayFast.packedGroup 6 0x1b45dc4061800201dc22c816d015e00dc42988470cfa2d945c98bb916962c446ed859f062e03f402389e513da307427c8d3705b639d40308182815f001c03b8037014700041cf8eb70f9a19f40968533273e42ac9dc829300d6020428c877a80ef01dc0b68847174e2e4ca6785991b7a18d466e4077800201dc524879901ce253401b4077800e01dc01b809b8002026c051865d253d028e00087cd0bde026c92f83092156429435e816b09ce179a04dc0010f9a17bc01c911b0b86412c3bd82eb0e6a4b8484780810a8e44741484077804200da038d0570001019e21086950c1100fe0f586950be100ae08b87528013000450b88de800f00cc015805d0056042402081230e82001c0a4891913bd001e0158009000e00fc01b810900b2043a01fc0010056001c0048123006e012433e809501a203cc09b8149002b167c56d40098056017401581090082048c004814913be224c4f7801480130004003802b0082002401b8123025a01e402b80f31a8e03440cf80668013048c0848009029205cc01f402b908e2fec038884716ca297c5f680070e8201dc5d3863500562d2c01b809b1696090c18b8ba70b322e4c0258d4f13ce27947b58cd9183a2fd42d88ad90f26129438780f1042e025c3ae8b10805701c44238077174e166431a8bed000e1d0452f834d006e1aa402c8bb9172646444dd8d4f09ae129c4f389eb13ca347c6178c4509f259a46578e8927ae1a0c05180b5005501de0008847000e297c5f68077169602ac5dc80370cfa2e4c588813b1bb502ae024803680ef001c04a803680e3211c5fd884716ca297c5f6874100e22d2c01b807701372ee4405813b172501de12183170e82297c22c8b930096353c4f589e51a3e30bc6228c1d18722b64218843301e2025c58880770eb9025e00081f3075617dc0a7407784d603d402382a5152e0f4c2b3855d09fd01c60008847000e2fb4004803700ae04b403c8bb91ac22e4c6a380679a9e19344f291f709e9002603b800900e10196000806700ca07c42088476810f0004096839f09ea154c28c85771e22182c043811725a10256000839f025a3adc3d88d4709821974adf85c90aa60204288870f1e220d04242848303d6030a047c0010c9605b404787b1001a56fc11584c114c231a494f830905920a1404a858d002e1a5491b4095a1560504367400d811e02143d880950002130425f870500190256000864b0e1e172469c80810b1e145c86d408f8002192c0f8841101ce068c2e48abd061902162b1800080f300041cf806703e2194479383c11e2101de000812d073e3adc32587b11a8e1304adf85530afa1722038c001073e3adc6a384c10ca6146a031c7410e962e2202cc001073e04b4059809d0f3e2b7474e811d038a1e4c04287d10e0a1fec27180c280af0004348839f05de04b43cf8add013a3a741168421297a351c90780558a2e189a029c3430001012600085ef24864adc0348d47081e08b43d883092cde0b2412c93f103ae34e484b85c118a243dc3694009800200241cf8eb70f621a8200dc001052e4752006c08127e1002600083ab0be6076a003c0330002001c00481230082042405480d10db61ce4006814900ba00dc02181370cfa067c00d80f280872464a02400d8002002405481230e721b6c00380d1021201040a6839f008604d40cf880b13ce27ac4f28cd9125e270c4a08c45198e13e46dd831f262200dc039812d0092003443389d712ca289c0298681021621143e287b9112a143c0ac861e80a7000409180d10db64c440a689d7001a25940cf805308e200d40bc40538302052c55b827d1b45012626c8dc7107a40b2021c001001202a409187390db6001c0688109008200dc039867d026e202c4f589e5188a13e498880430b3e3a2c8d78dbb09b230c40fb404382da041a004c84717c62fb439c86db000e00246b08ba71016279ca67921a801301cc01b884717c62fb439c8007101627ac4f28d1f185e311427c80090002211c5f18bed0e72001c5dc8073006e19f4588880b13da34dc4f284f913d631144f38d450db6214c325816d13222fd45488c6d094a172405d8b9309ae073c3dd8d5505ba07f40fb812f0bb606b434740358ce613d2004c001177219f45888e75195e000433e8b110d522ee40048b92800f00d40038123008202a49ce8149024604244f28c1d13bd001e4238bed17c64e744238b65006a2d2c18b8bed000e279460e8c3913d631146178be317da1b6c5d389e71452351439c8a5f086610c45c994cf048e2a349268078807b086c8d58165239900ee000869103e60eac2fb84710da500d60038037006a048c02080a9026a1ce401980731016279c6a2803b034249f201dc00113d6311461789e719b235144f2839f016604dc05481230db604240a686a9007616640858dbb12820c7c07981b1030e383406482ad00b100ee000839f016604dc05481230db604240a686a901e606840c3816d030206d40a5920109a21e040fe8a9912d2473201ac0330076010c0008007006e49fc1cf8073108e02cc5d38a5f16ca2c4440589e713ca351466c8ffb006a03dca67927c806b166431a91591b76009e05f802480171df40948990800f00dc003812300820424054800b0292513c4ef400b806600840394007800249fc01b85cd006601cc42a8847000e19f45f68b6517c6) (ReplayFast.packedGroup 6 0x2d2051c001000e00dc33e80430127211c04340899492028a017c0010166008417880890fa613a434b80931b6a02c2016c033000e00b40178087873a04da030c7d114921fea017c02d000e00bc028c387029100be000802d0246001c1ba80f30e7e042401b867d03e604b427d809f026a4c14068819f02562a244c089850296351466c8c4500a2077c0328d4700d2021c81495bf00c20a4c45a87e9005d021e00084a5097a16d405d903f255a51f2030c0012b7e021a028c0f30246061c12d818a805b001c03d800700a2000401b812d019601840038375024e19f40f982b1260a018c07180650f62351c034852b108e2fb452f8b6517722e4c5d38635005a15344f995bf0e1e0a4c10b80ed05f21fa445a8bf50dc602b400d83dd068240fc07880ef27ae1e1c13d88fb118d02b64b98cd9015a235a077c6e309ae03c4a3e93d7221e25142468981048208f418f8acb108503b6000867d174e07cc09683a926aa1fec1a087b70fa240fc5fa80f107e2325c9eb402d89ae1b5433994891b662604252892f005a154a071c06303fe211c5f68bb917c62e4c5d3806d1fba336405640cb800e032c03d40dd800219f418383090132108406694f109e9032e01b800706ea027c028401f8002027c03c830706120264210806b0be200fc23e80170a26007a04fc001025a07cc98280990daa1934210929f0612030204cc69302890186003806100f7211c71f4061806e001c27d8051908e010e1ce8b10808317bc325805118a235742e1401faaf2189a009c2db2c0e038a003c00100c201040a6800700e600cc084803701320344079801300f6052c3a580cb0292058c18b8043003e1a0433e81351016081c4f286eb0dd2331c60e84f906a2211410185711d2230aa021c31701e61d2c025874d00e203440a6800d0842067c405804313ce279409b892727323f6460e84f9019a3bf48c783dd0206027a065c00700e601840208033021200dc04c801300f6071407b40138002001406880f3029a02a43a2880b13ce279466c8c1d0026052418b80431dfa04dc080867d026a067c0d08941198616d4541818923b1004e00080d101e602a43a2880b13ca13e466389eb1a3e279c66c839f0096004c17f859f0d0217648d78dbb207a03c405a8137008e0b4c0fb40b5800219f40f98135028e02ec0d8401380020e7c07980a90e8a202c4f68d3713ce3364009867d0c9604dc299804713f202ec3eb80ed0261004e068813501960684009409980c204244268037006601cc0208007013205240b180b50e9a01ec40d81c5000203cc3a5874d00e2003434880dd0842174462e81371016002410b804713d6133468f8c2f09fe09d42c182f9024a1ffa05ac0f3062e04240a680a90e8a202c4f389eb13ca33646178cc7183a27fc77e80f1016a012c11f8097026e45e407a804701de04d40d08599021625048e68a6312d503be2f785e90bd619cc266884509fe157429a40b5815203cc2e686910b4217b40dd85f7099a04d409b81a10515026600080f3073e1d2c6de89e713d6351466c8c2f016a1d3404c40b589f6008409b813501e602a40d0828b099a02d40d8810b019203ba05ac001016a09b432684210d924a7c184885e81ef1d34038800d109a045421080d481df068407980a9029a04dc05f91cd12d225ac541804d11da0ab47a940ed81e2074c1e0875280c3018401940e39116233c35940bd80020eac2fe81da80c301cc03080b9908e3b32030c00700c201ec3a680b9108e00dc52f8b6517262fd45d38dbd13ce279466c8d05124e24bc27c80e30c6a16642d88a6501b2129c067883107ba0fb400d88ed07b22d2c40186eb150e47ec05e8509151d038e000874d0ba2012c038842101aa030c5dc8d6100ce1ec420881f1019a17c4339956480cf1d3438493fb00cd03663be882911e100ae000839f0056112c24240c38e9a1a4440d80c300ce189c0b487b081ab02d406540d3839a1d4a015c0010e9a1c2494f8d67097a1fd43e9802b1f41026650b83690131019e3a6870900e2072434a81eb00ce4b0c03540b9800e0184405884713ca307427c8001001a404c94f874d00e201ac0738abd23aa00dc5b28b4b0cfa497c4a681f1062e2c442e48bb90346335c25f859f1b52058411b84cd057100360009013253e1d34038806b01ce2af400686570b920d142e284bf075605a416680b9142e178c46f407b8e9a01c40aa8e8700f5033e31d83ee80c3018403940b187ca00041cf836f1a0217b42258aac80c300cc03080b1108e2f8c5c994cf0e8a4d0c02740cd80020eac06081f3060e0c241e08485002e072c34a814709ea0384a4840cb80020e7c09684f50d2a1a4c8c440c5a99e2a42061c81b2c4a163c2a286d503d640d205ac0010d220e7c09686d503d63e8405a80991e4e144c8ae40b5a5960bf2058c061038a000403080b105ce202c4f389ed1a8a34dc423803717262ee4548867d0c96129458885c9008e02ec3eb813103a603c407e83c10ea62d2a058c001006e19f401080778d22192c2f7911b13321682030c03300e605b403b80b1000201843cb929f149201dc00387cd02da039c173934723aa202c01b884713ca19845b28bb916962c4460e84f90b3e37ac6d4831719ae19cc2668237297a1fb4398406180ee05b403080b185ce202c4f38cd9015f211c036cba7299e))) (q (q (ReplayFast.packedGroup 6 0x20b402082c102320844104820b06523274023816d074600643108573243226dc4de8c45138623dc0868c5904fa155c2978943140e2ada00dc16d0309005600183ac8013050c001c00900061d2c07940098172000a003c0b30109000e00d805d009e006c004801500b6202c4f284f913d6347c012801d00661d34038804f029204dc084800700fe208404980f901a2285c40d844518ba03cc080821709de38e4001816705f23e843d887f6803b013c00d801500b6202c4f58c45021203a40034015804a002403780328013006c0128015003a002403d805c8013006c012801500ba001c03f804f0e9a404c410807100d6002405982d7015e1c1c2e385c90cc20b3200ec0330036005401280ad000e03ec08480c5088600740ab9013020d0056019801b024604240278137004a001c0ab8073012a01240a480f301a2005407d401b804a013c0038847006601cc01b8a5f162201fc0218027174e202c4f389eb19b2341468f801b17da01bc3a6882116962fd404986350b32456406c8fd9017620c4057821717261bcc0f3401b908e013c01280070066010c0398037004e202c4f38cd9174e01fc588809322b2006c05d8b4b015e090c10b875d1725009e003804f16222e4c6ed8083001a20840134083972602545f680491e1501be003807f009e03140718111013a0f1469540638f620722013c9e509f2214c037401d80fe031422180e30222042c0138d2b252a018c959944d052a12041ed81bd003901be003807f0e9a404c038806b01c602cc057800905ae020c3838e26801301fc3a68071202601ac059810f01c6002440d844d00de059c07f407b809e001c3a6901300e20ee4073806b0166028a034c111013a0cf2014c5ef0206022a013c06900f60382012c033004e017401380ad029602dc02780a5026a02a40038037012616640438c4908ce279c4f58d4519b230bc6e98029004a052406380c51a5614cc07b4025804e029409a85990d52013c09b80a9029a0c6418d80250c6e1d5c47691cf01e502de003807f014a013c05b803701ca031422180e3020e028c03480eb01d903960138123015a0424054804f00b64e744f58c4502e102de013805c814b009c02e803301260394013804f026e042404380a5029200dc0798ddb13ca27b427c8d37016e03e406840b7808e001c03f85ef012200e400b91b903a604cc3eb80f1017617a46c0911a814b001c05280b681cb00cc0498027015a013c09b8109022a03940b88c4513d6376c07940e5809e021c01080e4822b009c4268114804f013c423803300e600dc5f18a5f162202b45fa8093025a2e9c31a85990086313462482210436279c66c802722b104b65fa800700fe013c5888b930086376c0238c4d13da085c69b810b015e2d2c05d81310fae03f40e98bb92372425c04885ef24cd02de027800700fe031408584431a561c5417140a580fe038c062810b088634ac052871507b604ac05b40c7818a00ba03ac075018d020e027808317561a045eb40c78122031a000c1ed000104ae23c8000825305ac0004127a54e0002092c12d000104761248000823319f4000406f80de000208bcd47000104468ea8000821f2af400040c181820002085d3650001041e79380008103020400040d781ae0002081d243000104062e8800081ff101c00040f787ca000207ad3b9000103be94f8000813b027400040ed95ba0002073d1970001038e68d800081c3466400040d39d6e0002065cd01000103161cf8000816b104400040b381ce0002058c0e10001001600283f6815f0d2400040a3868a000203fc3fd000101ee116800080c708ac000405187560002027c03300c6017400080630212001c02783ab1dc20ff41a28cbf01ae12f43d18ca9012600dc0f98249090a46e402884470d5e043a031c0730002013c1d580071dc20ff41a28cbf01ae12f405d93b10f4632a4031803703e609242c791b9090a01fc22385110d5e154c423862917722e9c71f89ba809f01cc0008007009e01ec051805080f70004003804f006e092403d40ad9042001a027c001000e4ec41d583fd015e0424054804b01e6013c4f38cd9016207cc06091b9090a111c35780d1015a0372058c0f30382024a057c001000e4ec41d583fd00960b9c40589e719b200dc0f980c12372121422386af015e0372051c249006d024e07d8006811717bc95b4007800e01ca036c00103e63c9c035911701c240fa016c74d005a163c603402d80021d341ae4007805a001c71f884700a1016e0a48389026d00b60198001005a001c1ba8037025a00bc051805b0e9a01c4032806b0f6227cc3fa84f50fa6034c7d0405b814600b40038375006e00bc02d81091772010c67e8d61174e095c04f87d300da25cc4bc84f9187e0314045824f1b6a38b41b7408b8002001c1ba82570fa604b404580f128fa3e0c272851f0ce61602045c00104ae1f4c0f9812d06de40fc07080d709ca02c4396405b800e024c00080a3005a001c1ba8037005e04b412b81f3013e012c3e98847015204d406880f30d02022c4c0902d235e1334078872d1b6a1cd405a903f12f2038406b8c3f00b602c6524851f21563cca045c001026a06840038375005e034404f82b104ae1f4c045804b025a336405a85b5198602ec31484f52a1636d49dc405b80b606346c540ad93ce279466c84f908aa) (ReplayFast.packedGroup 6 0xd342cc82090002055c01782c10d0236cc30c861720821d24267817f12e625e427c8c3f185e46bc7f586ff035e013401188ab0a5a3dcc0824013927e00240018007056a002c31a85df208100360048003018a000400382b5001618d42cc877d030a1f3440885df02ae00bc09282c10fea42ac3408cc31b6625cc26684f9120236d439a91af0c2e03c42818d2b1e65002e01980030016084400382b500260b042cb800d06c620440b685ff070a03ec416854f0089002e004800300260b0444e800d0412001c194804b0e920374060807f016a03bc2a7858f0c9a13d434a800b00c217fc1e4401380062274354800d06c611641048007056a1a4419485df002e08441c28749008e05b41d180190bf226a44d88c1d19d634dc47b828b1ee613342c18559031e17b40e980f10daa04c431480c90b62201400940178d2201440f985f727921b4c2c7842101de0c249aa400d8006001c00080c5113a01e401781250582007c1d4806107c618a406a40078066000c000801720261d34038806b000e0034077810f02220d8c4088037017a00a492f81f104220b042e481a30f1a12fc0b3882c802f00cc00480030036204400e8211041201fc1948021002e0b04340859f004a0d8c07e8daf130226246a288bb07be0e140238131017602bc10b91fd038d009603f801d00020314221810b0a66120c1848230802f00dc000801b003a031c01c85ef0122111400b8103004a04a4147812a804b139c26585ea804303ec00dc033000600dc4168811003a084410483df0652011c01083630a9e10d41c28025058203f461e878d0ba6246c00d864b02da02ec6a283a30b9212945424025804200dc00e8077038a17bc08180011492026a010c037003a0004062802f01a614cc07a8081004202240e24021824a0004325802108923c4404c87d309ca14742c040218002031401780cb020e387492981cd00a9007600e80328037000c00d401d823200da000c03300060084408820b004e0e8c0ba80030012204401080270032188442483af04160e8c371801d004a0ad431a859900020ca43a1803106c6341c7028319136e336468289c310621dd43b982a10a0e142c4069158806301fc06280e3023a01a2013c821000300cc0018021102200041608681004a0ad42cc882d0416009c19480a10e86135c454808d140a08dc121884506c6108c09340278012000c34086350b321f0c3e2832901421d0c26b8981130a36cc4978c45094e42c4b3483d08003000c00480150042009415a8599105a0074408820b00020e8c00c86210dc621241d780590a9e0f5c28a88d913ea1a1c4e280cf023d00060048003003a008401282b50c6a1664416881104161e4c018803700b20d8c2a78329009610d412187430002084402383851e82305448d88e50736262a000c00300120ad431a859903e617dc00080270ce61b4c9e4858f038500c60018015001200740108025056a18d42cc882d1022082c01b805906c6153c194804b086a090c41e802704220e147a09441123621dc373849919b20fb40f340278012005421a805103e6025c078811324721abc48d8877060e250424583dd093100960198003003a008410580250582167c01b8003065202f404a821115b60d8a012c0ab0039008607d80030366000c01082c11022082c0b683a30c421b8c01282b50b2e055c01383630a9e0642013c00300420b0415a8597003a082c03c8125022e0ca43268743006a37d2012c0031022007404781568043000c0d980fb0006082c00e881102ae0ca43a1804b004220b402b83630a9e090c21a816d074618847028e4b137e0e144498211247203c404b4021808200da00ec0330012000c00e8021056a166431a820b0412009441080190061008600180090416082400e8037004a1cf41de86db1022046410880210582167c340802706c6090c41083a3003218847028d07136e26fc18c8d451386224c7fd877501be2b3c21e805e8043000c00481190416082439e807f0db601d401085ef0746006431083631c0a26dc6a289c32a8e2a343ba8217094a09dc02985c324be4884053844508ea16347544031800608a2012c0030012007410582091022009415a863500620b043408c33065100c6001801d004a0ad42cc882d006e082c10486db102200c41b1854f086a090c4a0944112360e1491c821101e2012c04b40318006002400a820b04121cf415a85990c6a1aa436d84fb0652177c10880311c8241046bb831f12f21e24617803c8063000c15a954306510096001882d006e007410582090db6204408c8211004a0b042cf8681004e0d8c2a79102804f000c10582090e7a0b0436d80c5024a034c19481ff1bea1edc0188620804b000c01b8119042220b410582090db6204401085ef06c6153c08184350e7a090c7a0891f1a3e3114702883907461edc524832903fe09cc17c87f6803b03ec001801d056a00dc10582090db62044416802506c6153c39e8243004e0b042cb8941136e1c7c26b8328804f000c10582090e7a0ad401383a30032381409089b6804f000c104803b04220ca42ef8cb0804b000c416801d006e082c40880c5013e05b41d180190c42000c004801504121cf410882b50d521b6c19485df242e17e403e84d1135226c46388c5711ee413462c8f73153235b200ec0fb000600dc40880030012)) (q (ReplayFast.packedGroup 4 0x1b43d189f30b1e32a436a84bd039a035c81f4013800600441b18007056a002c1608597006e0004002874d00e2108402580670f6202d40f880cd0be2084401f86732bfa036c4164011801600dc00080050e9a001c0628125020201943d881c903d600aa005c037000200143a68071000e285c063881b0202002c00681c500fe111427781670236018a006c005000220840be400b800e0004002874d006e04040638071084205b406140058066000c4088009000600dc00680050582004c1b18007056a002c31a859904121a0419485df208236cc4b9893f099e13e448089fb00223e0c10186191062084407883dd02fe01440f99355207e0c2405d80b10e9218fc035852b0045001600480030412001c15a800b0c6a000401b85df208225e461f8013065224fc4fd883107ba1d2437b86df07761bfc11085f9074625f445d8c2f12e6240460e85cd08b200341b185990e26204400a8211070a011c145887d099a0b4439a84e1046e252c4ff885b00090056025805126aa07cc04b8821060e121408984568027002400180151056001c0c285df001a204410487890f160d8c15a800b0c6a1664410882d0a9e4104a9689730dbe1b846478a871cd1003600181b3000620440048003002a001c00682b5001618d4194801313f620c44c785df018a) (q (ReplayFast.packedGroup 2 0x44006801907460d8c00382b500160b042cb8001000a1d3440880130c6a1a041948101002a0844023918b01fa57f41c28adf133626044c2882d017602fc66c8d05125e3f6468f807f015e330c53288310c32185c43882170922069c28482a72cc6003a00ac037000200143a6807100a207cc01687d31f42) (ReplayFast.packedGroup 0 0x1cc01980090006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h20 h44 h56 h58 h59 h64 h84 h100 h122 h125 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2926 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1510,(R Z4167 u127 127),Z1510,Z1510⟩,Z2268⟩,⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),(R Z3956 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,Z2394⟩,⟨⟨Z490,Z3540,Z490,Z490⟩,⟨(R Z1187 u56 56),Z4023,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1825 u44 44),Z2579⟩,⟨⟨(R u6 Z642 6),Z3718,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1381,(R Z4103 u100 100),Z1381,Z1381⟩,Z2005,Z2759⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3149 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z858 20),Z3904,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1532,(R u125 Z2305 125)⟩,⟨⟨Z368,Z3410,Z368,Z368⟩,⟨(R u6 Z1065 6),(R Z3972 u56 56),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),(R Z2431 u127 127)⟩,⟨⟨Z522,Z3578,Z522,Z522⟩,⟨Z1269,Z4055,Z1269,Z1269⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3759,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1404,(R Z4119 u56 56),Z1404,Z1404⟩,(R u57 Z2078 57),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3221 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z905 20),Z3922,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1559,Z2346⟩,⟨⟨Z427,Z3445,Z427,Z427⟩,⟨(R u70 Z1099 70),Z3990,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2466⟩,⟨⟨Z566,Z3620,Z566,Z566⟩,⟨Z1312,Z4071,Z1312,Z1312⟩,(R u70 Z1938 70),(R u20 Z2656 20)⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,Z4135,Z1431,Z1431⟩,Z2161,Z2821⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u20 Z958 20),(R Z3938 u127 127),(R u20 Z958 20),(R u20 Z958 20)⟩,(R u64 Z1597 64),Z2368⟩,⟨⟨Z459,Z3501,Z459,Z459⟩,⟨Z1132,Z4006,Z1132,Z1132⟩,Z1772,(R u57 Z2497 57)⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R Z1348 u59 59),Z4087,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),Z2701⟩,⟨⟨Z763,Z3841,Z763,Z763⟩,⟨Z1483,Z4151,Z1483,Z1483⟩,Z2203,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3885,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1514,(R Z2275 u100 100)⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3960,Z1034,Z1034⟩,(R Z1638 u128 128),Z2399⟩,⟨⟨Z500,Z3548,Z500,Z500⟩,⟨Z1204,Z4027,Z1204,Z1204⟩,Z1866,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3724,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1385,(R Z4107 u100 100),Z1385,Z1385⟩,(R Z2035 u56 56),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3172 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3910,Z878,Z878⟩,Z1537,Z2329⟩,⟨⟨(R u1 Z377 1),Z3422,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3976,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2435⟩,⟨⟨Z529,Z3593,Z529,Z529⟩,⟨Z1275,(R Z4059 u56 56),Z1275,Z1275⟩,(R Z1904 u69 69),Z2630⟩,⟨⟨(R u7 Z691 7),Z3775,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4123,Z1411,Z1411⟩,Z2086,Z2794⟩⟩,⟨⟨⟨Z163,(R u64 Z3267 64),Z163,Z163⟩,⟨Z924,Z3926,Z924,Z924⟩,Z1565,Z2355⟩,⟨⟨Z434,Z3469,Z434,Z434⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,Z1744,Z2474⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,⟨(R (R Z1320 u89 89) u122 122),Z4075,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),(R u20 Z2663 20)⟩,⟨⟨(R u71 Z727 71),Z3808,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1442,(R Z4139 u127 127),Z1442,Z1442⟩,(R (R Z2168 u105 105) u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3322,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u20 Z965 20),Z3942,(R u20 Z965 20),(R u20 Z965 20)⟩,(R u64 Z1607 64),Z2374⟩,⟨⟨Z468,Z3510,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4010,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,⟨Z1365,Z4091,Z1365,Z1365⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨Z772,Z3861,Z772,Z772⟩,⟨Z1487,Z4155,Z1487,Z1487⟩,(R (R Z2219 u105 105) u123 123),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3964,Z1043,Z1043⟩,(R u1 Z1647 1),Z2409⟩,⟨⟨Z506,Z3566,Z506,Z506⟩,⟨(R u57 Z1223 57),(R Z4031 u127 127),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1879,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3739,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u20 Z1389 20),(R Z4111 u100 100),(R u20 Z1389 20),(R u20 Z1389 20)⟩,(R Z2059 u100 100),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z894 u84 84),Z3914,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1545,Z2333⟩,⟨⟨Z391,Z3432,Z391,Z391⟩,⟨Z1079,Z3980,Z1079,Z1079⟩,Z1705,(R u64 Z2449 64)⟩,⟨⟨(R Z551 u44 44),Z3598,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1291 u58 58),Z4063,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z700 7),Z3782,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1420,Z4127,Z1420,Z1420⟩,(R (R Z2138 u44 44) u58 58),Z2801⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3274 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3930,Z942,Z942⟩,(R Z1582 u127 127),Z2359⟩,⟨⟨Z443,Z3473,Z443,Z443⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2483⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,⟨Z1330,Z4079,Z1330,Z1330⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,⟨(R Z1452 u61 61),(R Z4143 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2183,Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3326,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u20 Z975 20),Z3948,(R u20 Z975 20),(R u20 Z975 20)⟩,Z1616,Z2381⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨(R u71 Z1153 71),(R Z4014 u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1802,Z2547⟩,⟨⟨(R Z627 u69 69),Z3706,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1373 u123 123),Z4095,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),Z2719⟩,⟨⟨Z781,Z3866,Z781,Z781⟩,⟨Z1494,Z4159,Z1494,Z1494⟩,Z2252,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z847 20),Z3900,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1525,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3968,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),Z2415⟩,⟨⟨Z513,Z3572,Z513,Z513⟩,⟨(R u57 Z1231 57),(R Z4051 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,Z2613⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u20 Z1393 20),Z4115,(R u20 Z1393 20),(R u20 Z1393 20)⟩,(R u57 Z2070 57),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z899 20),Z3918,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1550,Z2337⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3437,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z3986,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,(R Z2457 u44 44)⟩,⟨⟨Z557,Z3610,Z557,Z557⟩,⟨(R Z1295 u58 58),Z4067,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1426 u84 84),(R Z4131 u127 127),(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R (R Z2143 u44 44) u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3283 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1587,Z2363⟩,⟨⟨Z451,Z3483,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4002,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R Z2487 u128 128)⟩,⟨⟨Z596,Z3656,Z596,Z596⟩,⟨(R Z1344 u59 59),Z4083,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,⟨(R u125 Z1470 125),Z4147,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2194 u44 44) u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1008,Z3952,Z1008,Z1008⟩,Z1624,Z2385⟩,⟨⟨Z480,Z3524,Z480,Z480⟩,⟨Z1163,Z4019,Z1163,Z1163⟩,(R Z1821 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨(R u20 Z1377 20),Z4099,(R u20 Z1377 20),(R u20 Z1377 20)⟩,(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨Z789,Z3875,Z789,Z789⟩,⟨Z1505,(R Z4163 u56 56),Z1505,Z1505⟩,Z2259,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2927 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R Z2271 u100 100)⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3957,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1635 u128 128),Z2395⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,⟨Z1191,Z4024,Z1191,Z1191⟩,Z1852,Z2580⟩,⟨⟨(R u6 Z644 6),Z3719,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1382,(R Z4104 u100 100),Z1382,Z1382⟩,Z2011,Z2760⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3150 121) 125),Z35,Z35⟩,⟨(R u20 Z860 20),Z3907,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1534,(R u125 Z2312 125)⟩,⟨⟨(R u1 Z370 1),Z3412,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3973,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2432 u127 127)⟩,⟨⟨Z524,Z3579,Z524,Z524⟩,⟨Z1271,Z4056,Z1271,Z1271⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,⟨Z1405,Z4120,Z1405,Z1405⟩,(R u57 Z2080 57),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z907 20),Z3923,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1561,Z2348⟩,⟨⟨Z428,Z3446,Z428,Z428⟩,⟨(R u70 Z1100 70),(R Z3991 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u100 100),Z2468⟩,⟨⟨Z569,Z3627,Z569,Z569⟩,⟨(R (R Z1317 u89 89) u122 122),Z4072,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),(R u20 Z2657 20)⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,(R Z4136 u56 56),Z1434,Z1434⟩,(R (R Z2164 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u20 Z959 20),Z3939,(R u20 Z959 20),(R u20 Z959 20)⟩,Z1601,Z2369⟩,⟨⟨Z460,Z3503,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z4007 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u57 Z2499 57)⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,⟨Z1353,Z4088,Z1353,Z1353⟩,(R u7 Z1974 7),Z2703⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,⟨Z1484,(R Z4152 u127 127),Z1484,Z1484⟩,Z2205,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3887,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,Z2276⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3961,Z1035,Z1035⟩,(R Z1639 u128 128),Z2401⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,⟨(R Z1210 u84 84),(R Z4028 u56 56),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1869,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3733,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u20 Z1386 20),(R Z4108 u100 100),(R u20 Z1386 20),(R u20 Z1386 20)⟩,Z2040,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3173 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3911,Z880,Z880⟩,Z1538,Z2330⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),(R Z3977 u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R u64 Z2438 64)⟩,⟨⟨Z533,Z3594,Z533,Z533⟩,⟨Z1277,Z4060,Z1277,Z1277⟩,Z1905,Z2639⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4124,Z1413,Z1413⟩,Z2117,Z2796⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R u64 Z3268 64),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z935,Z3927,Z935,Z935⟩,Z1566,Z2356⟩,⟨⟨Z437,Z3470,Z437,Z437⟩,⟨Z1110,Z3995,Z1110,Z1110⟩,(R Z1745 u100 100),Z2476⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,⟨(R Z1321 u122 122),(R Z4076 u127 127),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),(R u20 Z2667 20)⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1445,Z4140,Z1445,Z1445⟩,(R Z2169 u122 122),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u20 Z972 20),Z3943,(R u20 Z972 20),(R u20 Z972 20)⟩,Z1608,Z2377⟩,⟨⟨Z469,Z3512,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4011,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,⟨(R (R Z1370 u89 89) u123 123),Z4092,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1979,Z2710⟩,⟨⟨Z775,Z3862,Z775,Z775⟩,⟨Z1488,Z4156,Z1488,Z1488⟩,(R (R Z2220 u105 105) u123 123),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2287⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2410⟩,⟨⟨Z507,Z3568,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4048,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,Z2594⟩,⟨⟨(R u70 Z667 70),Z3741,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u20 Z1390 20),(R (R Z4112 u100 100) u127 127),(R u20 Z1390 20),(R u20 Z1390 20)⟩,(R Z2060 u100 100),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3192 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z895 u84 84),(R Z3915 u100 100),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1546,Z2334⟩,⟨⟨(R u65 Z396 65),Z3433,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1084,Z3983,Z1084,Z1084⟩,Z1707,Z2450⟩,⟨⟨(R Z552 u44 44),Z3599,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1292 u58 58),Z4064,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3783,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1422 u84 84),(R Z4128 u56 56),(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R (R Z2140 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3276 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z945 u84 84),(R Z3931 u56 56),(R Z945 u84 84),(R Z945 u84 84)⟩,(R Z1583 u127 127),Z2360⟩,⟨⟨Z446,Z3477,Z446,Z446⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R Z2484 u128 128)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨Z1334,Z4080,Z1334,Z1334⟩,Z1952,Z2684⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,⟨(R Z1453 u61 61),Z4144,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2185,Z2838⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3327,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u20 Z976 20),Z3949,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1618,Z2382⟩,⟨⟨Z475,Z3519,Z475,Z475⟩,⟨(R u71 Z1155 71),Z4016,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1803,Z2548⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4096,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨Z784,Z3868,Z784,Z784⟩,⟨Z1499,Z4160,Z1499,Z1499⟩,Z2253,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z849 20),Z3901,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1526,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3969,Z1057,Z1057⟩,Z1661,Z2419⟩,⟨⟨Z516,Z3574,Z516,Z516⟩,⟨(R u57 Z1232 57),Z4052,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4116,Z1394,Z1394⟩,(R u57 Z2072 57),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3210 u122 122) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z900 20),Z3919,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1552,Z2339⟩,⟨⟨Z421,Z3439,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3987,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2462⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,⟨Z1306,Z4068,Z1306,Z1306⟩,(R u6 Z1923 6),Z2650⟩,⟨⟨Z709,Z3789,Z709,Z709⟩,⟨(R Z1427 u84 84),Z4132,(R Z1427 u84 84),(R Z1427 u84 84)⟩,Z2154,Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 (R Z3288 u56 56) 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u20 Z953 20),Z3935,(R u20 Z953 20),(R u20 Z953 20)⟩,Z1589,Z2365⟩,⟨⟨Z453,Z3486,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3658,Z599,Z599⟩,⟨(R Z1345 u59 59),Z4084,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z752,Z3837,Z752,Z752⟩,⟨(R Z1475 u89 89),Z4148,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2195 u44 44) u59 59),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3953,Z1013,Z1013⟩,Z1625,Z2386⟩,⟨⟨Z481,Z3531,Z481,Z481⟩,⟨(R u20 Z1164 20),(R Z4020 u100 100),(R u20 Z1164 20),(R u20 Z1164 20)⟩,Z1822,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1378,Z4100,Z1378,Z1378⟩,(R u71 Z2002 71),(R Z2749 u113 113)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,⟨Z1507,(R (R Z4164 u56 56) u127 127),Z1507,Z1507⟩,Z2261,(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2928 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R Z2273 u100 100)⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3958,Z1031,Z1031⟩,(R Z1636 u128 128),Z2396⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨Z1193,Z4025,Z1193,Z1193⟩,Z1855,Z2583⟩,⟨⟨(R u6 Z647 6),Z3721,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u20 Z1383 20),(R Z4105 u100 100),(R u20 Z1383 20),(R u20 Z1383 20)⟩,Z2016,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u125 Z3155 125) u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3908,Z863,Z863⟩,Z1535,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3974,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2433 u127 127)⟩,⟨⟨Z526,Z3589,Z526,Z526⟩,⟨Z1272,Z4057,Z1272,Z1272⟩,(R Z1902 u69 69),Z2626⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨Z1407,Z4121,Z1407,Z1407⟩,(R u57 Z2081 57),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3924,Z913,Z913⟩,Z1562,Z2351⟩,⟨⟨Z431,Z3451,Z431,Z431⟩,⟨(R u70 Z1102 70),(R Z3992 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u100 100),Z2470⟩,⟨⟨Z572,Z3629,Z572,Z572⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4073 u56 56),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2661⟩,⟨⟨(R u71 Z723 71),Z3805,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1436,Z4137,Z1436,Z1436⟩,(R (R Z2166 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u20 Z960 20),Z3940,(R u20 Z960 20),(R u20 Z960 20)⟩,(R u64 Z1602 64),Z2371⟩,⟨⟨Z463,Z3508,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4008 u56 56),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,⟨Z1354,(R Z4089 u127 127),Z1354,Z1354⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨Z769,Z3858,Z769,Z769⟩,⟨Z1485,Z4153,Z1485,Z1485⟩,Z2214,Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3888,Z814,Z814⟩,Z1517,Z2280⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3962,Z1037,Z1037⟩,Z1640,Z2404⟩,⟨⟨Z503,Z3563,Z503,Z503⟩,⟨(R Z1212 u84 84),Z4029,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R Z1874 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z656,Z3735,Z656,Z656⟩,⟨Z1387,(R (R Z4109 u56 56) u100 100),Z1387,Z1387⟩,Z2045,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3174 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3912,Z889,Z889⟩,Z1540,Z2331⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),(R Z3978 u127 127),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,(R u64 Z2443 64)⟩,⟨⟨Z548,Z3595,Z548,Z548⟩,⟨Z1283,Z4061,Z1283,Z1283⟩,(R u6 Z1909 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4125,Z1414,Z1414⟩,Z2124,Z2797⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3270 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1571,Z2357⟩,⟨⟨Z440,Z3471,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2479⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,⟨Z1322,Z4077,Z1322,Z1322⟩,(R u70 Z1949 70),Z2674⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),Z4141,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2170,Z2833⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3324,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u20 Z973 20),Z3944,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1614,Z2379⟩,⟨⟨Z471,Z3514,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4012,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u100 100),Z2511⟩,⟨⟨Z618,Z3691,Z618,Z618⟩,⟨(R (R Z1371 u89 89) u123 123),Z4093,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2712⟩,⟨⟨Z777,Z3863,Z777,Z777⟩,⟨Z1490,(R Z4157 u127 127),Z1490,Z1490⟩,(R (R Z2222 u105 105) u123 123),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3897,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2294⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨Z510,Z3569,Z510,Z510⟩,⟨(R u57 Z1226 57),Z4049,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,Z2597⟩,⟨⟨(R u70 Z668 70),Z3743,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4113,Z1391,Z1391⟩,(R Z2063 u100 100),Z2781⟩⟩,⟨⟨⟨Z88,(R u125 Z3193 125),Z88,Z88⟩,⟨(R Z897 u84 84),(R Z3916 u100 100),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1547,Z2335⟩,⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3984,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R u64 Z2451 64)⟩,⟨⟨(R Z553 u44 44),Z3602,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1293 u58 58),(R Z4065 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1423 u84 84),Z4129,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R (R Z2141 u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3277 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z947 u84 84),(R Z3932 u56 56),(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1584 u127 127),Z2361⟩,⟨⟨Z448,Z3479,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R Z2485 u128 128)⟩,⟨⟨Z586,Z3653,Z586,Z586⟩,⟨Z1336,Z4081,Z1336,Z1336⟩,Z1958,(R Z2694 u100 100)⟩,⟨⟨Z745,Z3830,Z745,Z745⟩,⟨(R Z1454 u61 61),Z4145,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2191 u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3328,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u20 Z977 20),Z3950,(R u20 Z977 20),(R u20 Z977 20)⟩,Z1619,Z2383⟩,⟨⟨Z477,Z3521,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4017,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2560⟩,⟨⟨(R Z630 u69 69),Z3708,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,Z4097,Z1375,Z1375⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨Z786,Z3873,Z786,Z786⟩,⟨Z1500,(R Z4161 u127 127),Z1500,Z1500⟩,Z2255,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3902,Z854,Z854⟩,Z1528,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3403,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3970,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨Z519,Z3575,Z519,Z519⟩,⟨(R u57 Z1234 57),Z4053,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u20 Z1395 20),Z4117,(R u20 Z1395 20),(R u20 Z1395 20)⟩,(R u57 Z2074 57),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3219 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z902 20),Z3920,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1553,Z2341⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2463⟩,⟨⟨Z560,Z3615,Z560,Z560⟩,⟨Z1307,Z4069,Z1307,Z1307⟩,(R u6 Z1924 6),(R u20 Z2651 20)⟩,⟨⟨(R u71 Z714 71),Z3791,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4133,Z1428,Z1428⟩,Z2156,Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 (R Z3290 u56 56) 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u20 Z954 20),Z3936,(R u20 Z954 20),(R u20 Z954 20)⟩,Z1595,Z2366⟩,⟨⟨Z454,Z3498,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4004,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3660,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1346 u59 59),Z4085,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z758,Z3839,Z758,Z758⟩,⟨Z1481,(R Z4149 u56 56),Z1481,Z1481⟩,(R Z2196 u59 59),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3954,Z1019,Z1019⟩,Z1627,Z2388⟩,⟨⟨Z484,Z3533,Z484,Z484⟩,⟨(R u20 Z1168 20),Z4021,(R u20 Z1168 20),(R u20 Z1168 20)⟩,(R Z1823 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1379,(R Z4101 u127 127),Z1379,Z1379⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1508,Z4165,Z1508,Z1508⟩,Z2262,(R Z2910 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R Z2274 u100 100)⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3959,Z1032,Z1032⟩,(R Z1637 u128 128),Z2398⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,⟨Z1198,Z4026,Z1198,Z1198⟩,Z1860,Z2586⟩,⟨⟨(R u6 Z650 6),Z3722,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u20 Z1384 20),(R Z4106 u100 100),(R u20 Z1384 20),(R u20 Z1384 20)⟩,Z2022,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3158,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3909,Z876,Z876⟩,Z1536,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z376 1),Z3417,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3975,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R Z2434 u127 127)⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,⟨Z1274,Z4058,Z1274,Z1274⟩,(R Z1903 u69 69),Z2627⟩,⟨⟨(R u7 Z688 7),Z3774,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1408,(R Z4122 u127 127),Z1408,Z1408⟩,(R u57 Z2083 57),Z2793⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u64 Z3265 64),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z916,Z3925,Z916,Z916⟩,Z1563,Z2353⟩,⟨⟨Z433,Z3467,Z433,Z433⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u100 100),Z2472⟩,⟨⟨Z574,Z3641,Z574,Z574⟩,⟨(R (R Z1319 u89 89) u122 122),Z4074,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R u20 Z2662 20)⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1439,Z4138,Z1439,Z1439⟩,(R (R Z2167 u105 105) u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u20 Z963 20),Z3941,(R u20 Z963 20),(R u20 Z963 20)⟩,(R u64 Z1603 64),Z2372⟩,⟨⟨Z466,Z3509,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4009,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3680,Z612,Z612⟩,⟨Z1356,(R Z4090 u100 100),Z1356,Z1356⟩,(R u7 Z1977 7),Z2706⟩,⟨⟨Z771,Z3859,Z771,Z771⟩,⟨Z1486,(R Z4154 u56 56),Z1486,Z1486⟩,(R (R Z2217 u105 105) u123 123),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3891,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,Z2281⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨Z1041,Z3963,Z1041,Z1041⟩,(R u1 Z1644 1),Z2406⟩,⟨⟨Z504,Z3564,Z504,Z504⟩,⟨(R u57 Z1220 57),Z4030,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3737,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,(R Z4110 u100 100),Z1388,Z1388⟩,Z2051,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z892 u84 84),Z3913,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1541,Z2332⟩,⟨⟨(R u1 Z385 1),Z3427,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z3979,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,(R u64 Z2445 64)⟩,⟨⟨(R Z550 u44 44),Z3596,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1290,(R Z4062 u127 127),Z1290,Z1290⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,Z4126,Z1417,Z1417⟩,Z2126,Z2800⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3271 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3929,Z939,Z939⟩,Z1572,Z2358⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,(R Z2482 u128 128)⟩,⟨⟨Z578,Z3647,Z578,Z578⟩,⟨Z1328,(R Z4078 u100 100),Z1328,Z1328⟩,(R u70 Z1950 70),Z2675⟩,⟨⟨(R u71 Z732 71),Z3820,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4142,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2181,Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u20 Z974 20),Z3947,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1615,Z2380⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u71 Z1152 71),(R Z4013 u127 127),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1796 u100 100),Z2541⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R (R Z1372 u89 89) u123 123),Z4094,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2713⟩,⟨⟨Z778,Z3864,Z778,Z778⟩,⟨Z1491,(R Z4158 u56 56),Z1491,Z1491⟩,Z2250,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3899,Z845,Z845⟩,Z1523,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3967,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),Z2413⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4050,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,Z2607⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u20 Z1392 20),Z4114,(R u20 Z1392 20),(R u20 Z1392 20)⟩,(R u57 Z2067 57),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3194 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3917,Z898,Z898⟩,Z1549,Z2336⟩,⟨⟨(R u65 Z405 65),Z3436,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3985,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,(R u64 Z2455 64)⟩,⟨⟨Z556,Z3606,Z556,Z556⟩,⟨(R Z1294 u58 58),Z4066,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1425 u84 84),Z4130,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R Z2142 u58 58),Z2806⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3280 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z949 u84 84),Z3933,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1586 u127 127),Z2362⟩,⟨⟨Z450,Z3481,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,(R Z2486 u128 128)⟩,⟨⟨Z590,Z3654,Z590,Z590⟩,⟨Z1339,Z4082,Z1339,Z1339⟩,(R u7 Z1962 7),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z746,Z3833,Z746,Z746⟩,⟨(R u125 Z1469 125),(R Z4146 u127 127),(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2193 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3331,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,Z1621,Z2384⟩,⟨⟨Z478,Z3522,Z478,Z478⟩,⟨Z1158,Z4018,Z1158,Z1158⟩,(R Z1820 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R Z632 u69 69),Z3710,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1376,(R Z4098 u56 56),Z1376,Z1376⟩,(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨Z787,Z3874,Z787,Z787⟩,⟨Z1502,(R Z4162 u56 56),Z1502,Z1502⟩,Z2256,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z856 20),Z3903,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1531,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3408,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z3971 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R Z2429 u127 127)⟩,⟨⟨Z521,Z3577,Z521,Z521⟩,⟨(R u57 Z1235 57),Z4054,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1890,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1402,Z4118,Z1402,Z1402⟩,(R u57 Z2076 57),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3220 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z903 20),Z3921,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1555,Z2345⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2465⟩,⟨⟨Z565,Z3619,Z565,Z565⟩,⟨Z1309,Z4070,Z1309,Z1309⟩,(R u6 Z1925 6),Z2655⟩,⟨⟨(R u71 Z717 71),Z3792,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,Z4134,Z1430,Z1430⟩,Z2158,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u20 Z955 20),(R Z3937 u127 127),(R u20 Z955 20),(R u20 Z955 20)⟩,(R u64 Z1596 64),Z2367⟩,⟨⟨Z457,Z3500,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4005,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3661,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1347 u59 59),(R Z4086 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨Z760,Z3840,Z760,Z760⟩,⟨Z1482,Z4150,Z1482,Z1482⟩,Z2201,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,(R Z3955 u100 100),Z1022,Z1022⟩,Z1630,Z2393⟩,⟨⟨Z486,Z3534,Z486,Z486⟩,⟨(R u20 Z1174 20),Z4022,(R u20 Z1174 20),(R u20 Z1174 20)⟩,(R Z1824 u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3716,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u20 Z1380 20),(R Z4102 u100 100),(R u20 Z1380 20),(R u20 Z1380 20)⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1509,(R Z4166 u127 127),Z1509,Z1509⟩,Z2265,(R Z2911 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
