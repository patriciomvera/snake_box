import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298240007368016167084) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3408225) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738221977629) (lf 1531270608053633044)) (node (node (lf 9961593105864873607174) (lf 2039929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 12885991488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 14698586269)) (node (node (lf 5838675991) (lf 3227913) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 12886089792) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 827491)) (node (node (lf 4093911069) (lf 3473719) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103722518) (lf 119859250413626) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906513101) (lf 136904835899593))) (node (node (node (lf 1597603) (lf 7449960527) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3539303) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 12617996332616565440534)) (node (node (lf 1187977) (lf 1153058409375531192) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 16107217008) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1826911)) (node (node (lf 18143619768329) (lf 3227925) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607919) (lf 16107315312) (lf 132504104607919) (lf 132504104607919)) (lf 12101532530700077023240) (lf 13134550210374361710628)) (node (node (lf 6375612447) (lf 3391811) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 13577312605488242360368) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 3391859) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 136904298930389)) (node (node (lf 84672462880915) (lf 7382745150) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 12483354682) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 101715094446217) (lf 3277089) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 131951596797976) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 7449894951)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192777) (lf 62129722712141))) (node (node (node (lf 630813) (lf 141303419314385) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 3383707) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015844126878) (lf 1558297154224275530)) (node (node (lf 99516339626131) (lf 3162371) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 15704580202) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 193520556703776)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 8121032777)) (node (node (lf 123705863954585) (lf 3473749) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 128657893703776) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 139104396091627)))) (node (node (node (node (lf 286739) (lf 9298240007367613317292) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3514795) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810925) (lf 119311307415701)) (node (node (lf 1302663) (lf 8121024568) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 14228168788) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 16980386005)) (node (node (lf 87421443301523) (lf 3244301) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 14228267092) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 876643)) (node (node (lf 12684861595) (lf 3391803) (lf 12684861595) (lf 12684861595)) (node (lf 3825639465) (lf 131953878499386) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 136905372803241))) (node (node (node (lf 172037) (lf 132507192090831) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3457387) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 999917878962077846)) (node (node (lf 1204243) (lf 25502392380) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 16912523388) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644359235) (lf 6510338135)) (node (node (lf 10330428900450345598996) (lf 3277079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 16912621692) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 123158724870216) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 131407546245323))) (node (node (node (lf 40134926082057) (lf 132507192107185) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3539315) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 136903762026649)) (node (node (lf 29139004465171) (lf 141304224686305) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 13422878792) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3424547) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 102265856147496) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 1612349146718289958)) (node (node (lf 53328528793625) (lf 3178833) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116994424494424216) (lf 125358687682646) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 114912858317001) (lf 68726792478765))) (node (node (node (lf 1679505) (lf 9445818464107210014928) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 1187845) (lf 128104447402149) (lf 128104447402149)) (lf 35738356228129) (lf 12765570287405265141786)) (node (node (lf 117108525703317) (lf 3227907) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 16644104312) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366241058964) (lf 117659824472116) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 62129454227529)) (node (node (lf 123708011454621) (lf 3408215) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366643761306) (lf 128658162139236) (lf 103366643761306) (lf 103366643761306)) (lf 5704933395) (lf 130307900350669)))) (node (node (node (node (lf 1204357) (lf 925807) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3457381) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 52232641470535)) (node (node (lf 1695903) (lf 17249018041) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 14630821978) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 16980287693)) (node (node (lf 711652314142883974) (lf 3162383) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494582086001678942224) (lf 14630920282) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 7181459491)) (node (node (lf 1319069) (lf 3178813) (lf 1319069) (lf 1319069)) (node (lf 4362543129) (lf 116561118134336) (lf 4362543129) (lf 4362543129)) (lf 7449747535) (lf 1117024664621449384))) (node (node (node (lf 1220741) (lf 131957436039342) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 3285391) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 119311441764505)) (node (node (lf 5570207763) (lf 16980484285) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 1187975) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 6376087639)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 105563317338136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013001) (lf 129757943210148)) (node (node (lf 10805829783) (lf 3375433) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 136352864600136) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 130857723322570))) (node (node (node (lf 110512261243017) (lf 141303419363537) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 136903761928345)) (node (node (lf 46731190542357) (lf 141303956250817) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 14362402902) (lf 15906218149) (lf 15906218149)) (lf 97926681115943859833552900) (lf 1008928926440472734)) (node (node (lf 7969822190145161560200) (lf 3227941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 117659019165736) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 1908841)) (node (node (lf 53330676293661) (lf 3342673) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576115755) (lf 138552827412566) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353743) (lf 68727060930637))) (node (node (node (lf 1679533) (lf 9445818464106941382832) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 10201636888) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779502624) (lf 122610245001371)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 10201735192) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 15101272273)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325399) (lf 128654940913716) (lf 4228325399) (lf 4228325399)) (lf 7315529805) (lf 57731139051561)) (node (node (lf 8265006124671624773776) (lf 3539287) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026781) (lf 131957099724906) (lf 35738222026781) (lf 35738222026781)) (lf 6107586627) (lf 139104396091621)))) (node (node (node (node (lf 1335431) (lf 7584210991) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3408231) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 1540282755446358086)) (node (node (lf 139273) (lf 141303956185305) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 15301910628) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 1135030266031145116)) (node (node (lf 1253401) (lf 3293455) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 15302008932) (lf 106114751783085) (lf 106114751783085)) (lf 57729796874309) (lf 57731139018789)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 125357211287616) (lf 8120639513) (lf 8120639513)) (lf 7449731143) (lf 1925227))) (node (node (node (lf 73735) (lf 62129856913489) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3457393) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 136903762043081)) (node (node (lf 82814444134824463330082835) (lf 901182) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 11275395112) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 6376054815)) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 119856968712216) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3490121) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 123159530176596) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192783) (lf 130857655943338))) (node (node (node (lf 237585) (lf 132507057856689) (lf 237585) (lf 237585)) (node (lf 31338833158153) (lf 3441021) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405471) (lf 9150593986187708924056)) (node (node (lf 83418980732527781374738436) (lf 1157563659344281792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 15033491552) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 193520556818512)) (node (node (lf 50031738707987) (lf 3457321) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 128654135607336) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 7047258153)) (node (node (lf 87046201075363972919820304) (lf 3342675) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584825526706189451290) (lf 131956025983066) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132506252353737) (lf 110016382146554406048989228))) (node (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 12080685108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 16980386011)) (node (node (lf 1677910035) (lf 3547567) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 12080783412) (lf 12819226791) (lf 12819226791)) (lf 5839069255) (lf 15101206689)) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (node (lf 4228177943) (lf 105565599039546) (lf 4228177943) (lf 4228177943)) (lf 1679563) (lf 66527500509225)) (node (node (lf 6644080675) (lf 3490139) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 46734814781461) (lf 139104396091565))))) (node (node (node (node (node (lf 155655) (lf 8855504637150434525356) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 186922681532436)) (node (node (lf 1302673) (lf 991336) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 13422362629) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 16980336845)) (node (node (lf 5838659603) (lf 3326217) (lf 5838659603) (lf 5838659603)) (node (lf 35737416622121) (lf 13422362641) (lf 35737416622121) (lf 35737416622121)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 4093878293) (lf 3506487) (lf 4093878293) (lf 4093878293)) (node (lf 1396149972701069334) (lf 123157785346106) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1679557) (lf 136904835899561))) (node (node (node (lf 873787397950718084) (lf 7449960495) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3359083) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 14564384967)) (node (node (lf 1319057) (lf 2072701) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 16643981317) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 53332690034775)) (node (node (lf 31338296188951) (lf 3277077) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751766697) (lf 16643981329) (lf 106114751766697) (lf 106114751766697)) (lf 12101532530700077006856) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 13355938164705535475786))) (node (node (node (lf 1237127) (lf 13577312604388730732592) (lf 1237127) (lf 1237127)) (node (lf 335911) (lf 3424627) (lf 335911) (lf 335911)) (lf 4362592303) (lf 123709622493337)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 12885426183) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3326241) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 136349643374616) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 6644359207)) (node (node (lf 8191210140627843104918) (lf 3260747) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845361676440) (lf 138552693194836) (lf 864792845361676440) (lf 864792845361676440)) (lf 101553310987325458780586000) (lf 68726792478821))) (node (node (node (lf 9887797121271134814212) (lf 141303419314353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 57349) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 1558297154224275482)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 16107044871) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 15101321433)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524836) (lf 105565196386356) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 8121032745)) (node (node (lf 123708011454623) (lf 3490133) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466222637226) (lf 131956428636256) (lf 104466222637226) (lf 104466222637226)) (lf 5839167571) (lf 132507057873101)))) (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3375461) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 14295802005)) (node (node (lf 1433735) (lf 8121024568) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 14362001413) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 15101239453)) (node (node (lf 118207768879251) (lf 3260685) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 14362001425) (lf 62126769446957) (lf 62126769446957)) (lf 963880284776317062) (lf 811075)) (node (node (lf 1286299) (lf 3440955) (lf 1286299) (lf 1286299)) (node (lf 3825639449) (lf 136351925076026) (lf 3825639449) (lf 3825639449)) (lf 5436465227) (lf 132506789159081))) (node (node (node (lf 303109) (lf 132507192090799) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3178861) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 123709622509781)) (node (node (lf 1543675923) (lf 208915598770236) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 139271) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 53332690001951)) (node (node (lf 10330428896601853558792) (lf 3375385) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7084346957107568115856) (lf 92369177608216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3211591) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 125357748158536) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 131407546245291))) (node (node (node (lf 79790579942186610048679940) (lf 141303419363561) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92370185240710) (lf 3252619) (lf 92370185240710) (lf 92370185240710)) (lf 4362592287) (lf 136904298930377)) (node (node (lf 46731190509587) (lf 141304224686273) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 14227767303) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 1008928926708973774)) (node (node (lf 7969822190145161576596) (lf 3457315) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 105564391079976) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 1612345847780524070)) (node (node (lf 53330676293663) (lf 3211601) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116998273120665752) (lf 128657222615126) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132505178595533) (lf 68727060930661))) (node (node (node (lf 1679493) (lf 9445818464107210014896) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 1089553) (lf 101716168335497) (lf 101716168335497)) (lf 35738356162593) (lf 14967070923)) (node (node (lf 117110136316053) (lf 3260675) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 16912449543) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 120407194820755) (lf 3244337) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 123708011454617) (lf 3424599) (lf 123708011454617) (lf 123708011454617)) (node (lf 104466155389082) (lf 131956697071716) (lf 104466155389082) (lf 104466155389082)) (lf 6107619411) (lf 130307900350637)))) (node (node (node (node (lf 1335429) (lf 7584211023) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3506533) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 52232641470487)) (node (node (lf 1695919) (lf 16712016089) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 15033171973) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 16980287645)) (node (node (lf 963853893275631750) (lf 3211535) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 91882494649641645491191824) (lf 15033171985) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 1876069)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (node (lf 8120705081) (lf 117660629778496) (lf 8120705081) (lf 8120705081)) (lf 6375989323) (lf 1080992018976014504))) (node (node (node (lf 1351813) (lf 131407344681134) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3375473) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 123709622509769)) (node (node (lf 1812127763) (lf 140754468831420) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 10200743943) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 6376087631)) (node (node (lf 84122774184073) (lf 3522841) (lf 84122774184073) (lf 84122774184073)) (node (lf 434227) (lf 109961363914776) (lf 434227) (lf 434227)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 138551887888456) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 130857723322538))) (node (node (node (lf 6198790635083801870468) (lf 141303419363505) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (lf 516143) (lf 9150593986187843240136)) (node (node (lf 46732801155093) (lf 141303956119745) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 14630469639) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 119858042454056) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 7584161893)) (node (node (lf 53330676293657) (lf 3195219) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455804051498) (lf 123159932829786) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085556937) (lf 68727060930605))) (node (node (node (lf 918828892453732484) (lf 9445818463007429755056) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 11274616837) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238511067168) (lf 122060489179290)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 11274616849) (lf 11745452199) (lf 11745452199)) (lf 4899528771) (lf 17248821465)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825524759) (lf 131953475846196) (lf 3825524759) (lf 3825524759)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 6107586579) (lf 132507057823949)))) (node (node (node (node (lf 1597575) (lf 909419) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3424615) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 1540282755446358038)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 15704342533) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 1135030266031079580)) (node (node (lf 18143619768341) (lf 3326223) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 15704342545) (lf 132503030849709) (lf 132503030849709)) (lf 57729259970569) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3440961) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 7449862223) (lf 61030211084387))) (node (node (node (lf 188423) (lf 13577312605488510992464) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 119311441666201)) (node (node (lf 10134659219) (lf 770110) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 12080021511) (lf 4094009381) (lf 4094009381)) (lf 46734143692867) (lf 105784551419033653416149022)) (node (node (lf 101715094462601) (lf 3277083) (lf 101715094462601) (lf 101715094462601)) (node (lf 483379) (lf 123155503644696) (lf 483379) (lf 483379)) (lf 8560262138234951729288) (lf 7449944135)) (node (node (lf 14966579355) (lf 3539273) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 125358553464916) (lf 106115288604825) (lf 106115288604825)) (lf 53331750395977) (lf 1941613))) (node (node (node (lf 368657) (lf 141303419347153) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 3473789) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935583406) (lf 1794139)) (node (node (lf 86321931657363) (lf 1157563659344150720) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 15301640199) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 193520556818464)) (node (node (lf 10404224882845128286226) (lf 3522857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 131952670539816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 8121098345)) (node (node (lf 106113677910173) (lf 3375445) (lf 106113677910173) (lf 106113677910173)) (node (lf 11584834533905444192282) (lf 136354072559706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8265082710607389065360) (lf 110016824881924623630434348))) (node (node (node (lf 647175) (lf 203416228479026) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 12482723845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 15101288605)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 12482723857) (lf 16040452263) (lf 16040452263)) (lf 5839052867) (lf 123709622460577)) (node (node (lf 1946378261) (lf 3359031) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820838) (lf 109963645616186) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 186922681647172) (lf 139104127590605))))) (node (node (node (node (node (lf 286727) (lf 9298240007368015970476) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 14564368581)) (node (node (lf 1433745) (lf 8121024568) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 13422862408) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728441) (lf 16980336797)) (node (node (lf 5838725143) (lf 3178765) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 13422960712) (lf 62125695688745) (lf 62125695688745)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 10805813403) (lf 3522871) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 128108474212521))) (node (node (node (lf 1089541) (lf 909391) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3391851) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 14564384919)) (node (node (lf 1450129) (lf 25502392428) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 16644087928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 6510338139)) (node (node (lf 18143619751945) (lf 3211543) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 16644186232) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 117661166649416) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 13355938164705535475754))) (node (node (node (lf 1368199) (lf 132507192107241) (lf 1368199) (lf 1368199)) (node (lf 319523) (lf 3473779) (lf 319523) (lf 319523)) (lf 4362592287) (lf 136903762026697)) (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 12886007872) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 101715631349897) (lf 3359011) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 7449665575)) (node (node (lf 1318945) (lf 3293515) (lf 1318945) (lf 1318945)) (node (lf 1116998273120764072) (lf 119861129461846) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 101553901283135817486237712) (lf 59930565189677))) (node (node (node (lf 1286289) (lf 132506789224625) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 1105925) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356260913) (lf 1558297154224209946)) (node (node (lf 117110136283283) (lf 3195139) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 16107233392) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 15101321425)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524820) (lf 109963242962996) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173263995074) (lf 7047028777)) (node (node (lf 106113677893785) (lf 3539285) (lf 106113677893785) (lf 106113677893785)) (node (lf 104466222637210) (lf 136354475212896) (lf 104466222637210) (lf 104466222637210)) (lf 6107603027) (lf 132507057873069)))) (node (node (node (node (lf 548899) (lf 7584211051) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3391845) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 118761551593620)) (node (node (lf 1695879) (lf 17249018089) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 14362386518) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 16980385997)) (node (node (lf 118208171548823) (lf 3293453) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 14362484822) (lf 62126769446953) (lf 62126769446953)) (lf 963883583378350214) (lf 811043)) (node (node (lf 10805813397) (lf 3506491) (lf 10805813397) (lf 10805813397)) (node (lf 8120639541) (lf 138550948364346) (lf 8120639541) (lf 8120639541)) (lf 5436465223) (lf 136904835670185))) (node (node (node (lf 565253) (lf 131957436268750) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 3309933) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 119311441764553)) (node (node (lf 1812111379) (lf 17249050861) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 1187847) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 6510338127)) (node (node (lf 10330428900450345598984) (lf 3408153) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855234388183685070992) (lf 98966247473176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 128656283091016) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 130307900137643))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074449) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668787273862) (lf 3449251) (lf 95668787273862) (lf 95668787273862)) (lf 516155) (lf 123709622395033)) (node (node (lf 46732801122323) (lf 141304224555201) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 14228185172) (lf 15906250925) (lf 15906250925)) (lf 97926090784102505085681668) (lf 1008928926708973726)) (node (node (lf 7969822186296669536392) (lf 3178789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 109962437656616) (lf 33538930286629) (lf 33538930286629)) (lf 12175328519692063703115) (lf 1612349146718060582)) (node (node (lf 35736342732825) (lf 3244369) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 8892402629997261095088) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 1187973) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568176) (lf 14967070875)) (node (node (lf 117110136348821) (lf 3326211) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 16912539772) (lf 11879702695) (lf 11879702695)) (lf 8412670172896167501956) (lf 123710025113761)) (node (node (lf 120409073901723) (lf 3309873) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825623063) (lf 123157382692916) (lf 3825623063) (lf 3825623063)) (lf 7315497035) (lf 66527500738633)) (node (node (lf 7084274890716363292816) (lf 3473751) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 5839151171) (lf 139104127639757)))) (node (node (node (node (lf 1597573) (lf 7584210991) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3539301) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 47834326425623)) (node (node (lf 927837191354318982) (lf 16712016057) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 15033475168) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 1135030266031145164)) (node (node (lf 963857191877664902) (lf 3244303) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 91882494649641645356941328) (lf 15033573472) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 1286293) (lf 3350935) (lf 1286293) (lf 1286293)) (node (lf 3825541145) (lf 119859653066816) (lf 3825541145) (lf 3825541145)) (lf 7449731147) (lf 1117020815994978472))) (node (node (node (lf 1613957) (lf 1974385) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 3408241) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697948) (lf 136904298930391)) (node (node (lf 5570224147) (lf 7449862207) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 10201653272) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 6376087583)) (node (node (lf 101715094462613) (lf 3162395) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857203) (lf 116558433779736) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 117661971955796) (lf 101716973658265) (lf 101716973658265)) (lf 53331750412361) (lf 1071986469458493610))) (node (node (node (lf 7379382255801213173892) (lf 141303419347177) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 3391869) (lf 31338833174565) (lf 31338833174565)) (lf 516127) (lf 8265118743802991411352)) (node (node (lf 46732801187861) (lf 141303419248833) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 14630838362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 1843297)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 123156577386536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 8121032805)) (node (node (lf 87045020344130017658339344) (lf 3227987) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455804051482) (lf 125358956118106) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178579145) (lf 68726792429645))) (node (node (node (lf 253969) (lf 811091) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 11275378728) (lf 128104984289417) (lf 128104984289417)) (lf 11806208974138999439392) (lf 15101288661)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 11275477032) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 15101272225)) (node (node (lf 981886983952629915) (lf 3473717) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228276263) (lf 136351522422836) (lf 4228276263) (lf 4228276263)) (lf 14027432139) (lf 66528037642281)) (node (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 138554169589866) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402) (lf 132507057823917)))) (node (node (node (node (lf 1335443) (lf 7449960527) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3457383) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 1540278906820018198)) (node (node (lf 401425) (lf 141303956054201) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 15704563818) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1135026967093543068)) (node (node (lf 13745439023113) (lf 3522835) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 15704662122) (lf 106114751783081) (lf 106114751783081)) (lf 12101532530700077023300) (lf 13134568226422340206660)) (node (node (lf 2214846487) (lf 3522881) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 61030211084363))) (node (node (node (lf 319495) (lf 13577312605488510992432) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 3506545) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 136903762043033)) (node (node (lf 10403094675) (lf 7382745150) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 12080701492) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 3178785) (lf 101715631349909) (lf 101715631349909)) (node (lf 417827) (lf 125354526933016) (lf 417827) (lf 417827)) (lf 8560262142083443769480) (lf 7449944103)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 128657088397396) (lf 136902151184553) (lf 136902151184553)) (lf 62127843418185) (lf 62129722712165))) (node (node (node (lf 630801) (lf 141303419347121) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 3506557) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105565935583390) (lf 52232909905995)) (node (node (lf 99516071190675) (lf 1157563658807279808) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 15301927012) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3162411) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 136350717116456) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 7584161865)) (node (node (lf 123705863954589) (lf 3391829) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 110016824868412175078228012))) (node (node (node (lf 385055) (lf 2040023) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 12483338298) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 14698586317)) (node (node (lf 2080579607) (lf 3178761) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 12483436602) (lf 16040583343) (lf 16040583343)) (lf 5839118407) (lf 141302345375905)) (node (node (lf 4093878299) (lf 3408183) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820822) (lf 116560715481146) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14027432133) (lf 132506789388489)) (node (node (lf 3422871587) (lf 3342687) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 186922681647124) (lf 139104127590573))))) (node (node (node (node (node (lf 548871) (lf 9298226494919463764140) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 3490145) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 14564368533)) (node (node (lf 1695889) (lf 991288) (lf 1695889) (lf 1695889)) (node (lf 58827026554915) (lf 14227767301) (lf 58827026554915) (lf 58827026554915)) (lf 106115557105825) (lf 15101239501)) (node (node (lf 84023517438318590189256710) (lf 3195149) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 14227767313) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 10537361557) (lf 3359035) (lf 10537361557) (lf 10537361557)) (node (lf 4362543157) (lf 128655343566906) (lf 4362543157) (lf 4362543157)) (lf 1941709) (lf 136905372803273))) (node (node (node (lf 73733) (lf 909359) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3441003) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 14430036119)) (node (node (lf 1712273) (lf 208915598770236) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 16912449541) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 53332690001999)) (node (node (lf 84626873552489231146975240) (lf 3227927) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607917) (lf 16912449553) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 119860189937736) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 13355938164155175485482))) (node (node (node (lf 1630343) (lf 141303419363565) (lf 1630343) (lf 1630343)) (node (lf 385063) (lf 3506547) (lf 385063) (lf 385063)) (lf 532543) (lf 119311307448473)) (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 13422362631) (lf 15906218155) (lf 15906218155)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3391779) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 1612349146718289990)) (node (node (lf 35736342749209) (lf 3342667) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120764056) (lf 123159664394326) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 101553901350691461298487312) (lf 68726792478797))) (node (node (node (lf 1417361) (lf 141303419117745) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260897) (lf 1558295504352788506)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 16643981319) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 15101321377)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 101167217803412) (lf 116560312827956) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 66528037642341)) (node (node (lf 123705863938201) (lf 3359063) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844155546) (lf 138553498501216) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443) (lf 139104127639781)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584211051) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3424613) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 1761367)) (node (node (lf 1433759) (lf 17249018073) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 14630469637) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 16980385949)) (node (node (lf 118208171532435) (lf 3326221) (lf 118208171532435) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 14630469649) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583311200390) (lf 7181459523)) (node (node (lf 12684894365) (lf 3522875) (lf 12684894365) (lf 12684894365)) (node (lf 4362543145) (lf 109964048269376) (lf 4362543145) (lf 4362543145)) (lf 6376005711) (lf 1117024664621449416))) (node (node (node (lf 1122437) (lf 131957436268718) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3342701) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 136903762043093)) (node (node (lf 3422724115) (lf 17249050813) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 1105937) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 6510338079)) (node (node (lf 10330428900450345582600) (lf 3424537) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497320592) (lf 102264782405656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 129757943210180)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 131954818023496) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 131407411765419))) (node (node (node (lf 79791760605864921497911300) (lf 132507192074417) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668720124038) (lf 3187075) (lf 95668720124038) (lf 95668720124038)) (lf 4228341807) (lf 136904298930329)) (node (node (lf 29139004497941) (lf 141303956250849) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 14362001415) (lf 12684992677) (lf 12684992677)) (lf 97926681079912863791333380) (lf 1008928926708908190)) (node (node (lf 7969822190145161576584) (lf 3195173) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286613) (lf 116559507521576) (lf 33538930286613) (lf 33538930286613)) (lf 113813212455107) (lf 1612349146315407398)) (node (node (lf 53328528777241) (lf 3260753) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638710399019) (lf 136353804124246) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 9445818464107209818288) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 10200743941) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779568160) (lf 14698504347)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 10200743953) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 141302345490593)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325415) (lf 125356405981236) (lf 4228325415) (lf 4228325415)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 8264866511433774596240) (lf 3490135) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222026805) (lf 138553766936676) (lf 35738222026805) (lf 35738222026805)) (lf 5839151123) (lf 139104127639725)))) (node (node (node (node (lf 1204359) (lf 7584211023) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3359079) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 52232641372183)) (node (node (lf 1187857) (lf 16711884985) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 15301640197) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1008926177527169180)) (node (node (lf 963857191810515078) (lf 3260687) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318524526761) (lf 15301640209) (lf 97318524526761) (lf 97318524526761)) (lf 57729796874311) (lf 59930430971941)) (node (node (lf 1548445) (lf 3375425) (lf 1548445) (lf 1548445)) (node (lf 8120639529) (lf 123158187999296) (lf 8120639529) (lf 8120639529)) (lf 6375989319) (lf 1117024664621220008))) (node (node (node (lf 1105927) (lf 62129856946225) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 3441009) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401632412) (lf 123709622509721)) (node (node (lf 3422773267) (lf 901214) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 111063963566275) (lf 6376054863)) (node (node (lf 119307280507029) (lf 3195163) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187619) (lf 117657945423896) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 129757741613220)) (node (node (lf 10671579287) (lf 3457353) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 119860995244116) (lf 136901614280873) (lf 136901614280873)) (lf 62127843434569) (lf 129758144315562))) (node (node (node (lf 7379454313395251101828) (lf 132507057856721) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174537) (lf 3416479) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405487) (lf 9150593986187843141784)) (node (node (lf 83417800140907063963435012) (lf 1157563659344281824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 15033171975) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 50031738740763) (lf 3424553) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 125355600674856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 7047258185)) (node (node (lf 87046200935750735069642768) (lf 3277139) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455803985946) (lf 128657491050586) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 68726792429613))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 12080021509) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 15101288653)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 12080021521) (lf 16040452267) (lf 16040452267)) (lf 5302198343) (lf 17248821457)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (node (lf 3422871575) (lf 138550545711156) (lf 3422871575) (lf 3422871575)) (lf 13758980293) (lf 62129453998121)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 1744981) (lf 139104396091597)))) (node (node (node (node (lf 1597587) (lf 7449960495) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3506535) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 1540282755446259734)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 16107044869) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1135030265628426396)) (node (node (lf 31337759301653) (lf 3178773) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 16107044881) (lf 132503030849705) (lf 132503030849705)) (lf 12101532526851584983048) (lf 13134568226422340206628)) (node (node (lf 4228128799) (lf 3547567) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 59930565173323))) (node (node (node (lf 581639) (lf 13577312605488510795824) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 3359091) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 123709622493385)) (node (node (lf 10403111059) (lf 7382745150) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 12482723847) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 3244321) (lf 119307817394325) (lf 119307817394325)) (node (lf 417811) (lf 128653061865496) (lf 417811) (lf 417811)) (lf 8560262142083443753096) (lf 7449894983)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192781) (lf 68727060930667))) (node (node (node (lf 368669) (lf 132507057660081) (lf 368669) (lf 368669)) (node (lf 89464347790445215167578120) (lf 3539325) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105565935485086) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 1157561459784024256) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 1585320401457250336)) (node (node (lf 10404369013426501156891) (lf 3195179) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 7584161833)) (node (node (lf 106113677910169) (lf 3424597) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 125359358771296) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 132507057873125))) (node (node (node (lf 647199) (lf 2031830) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 12885426181) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 16980336853)) (node (node (lf 47830836387863) (lf 3211529) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 12885426193) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 3424567) (lf 2214830101) (lf 2214830101)) (node (lf 1396146674166186006) (lf 117660227125306) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1712333) (lf 132506789388457)) (node (node (lf 6644129827) (lf 3375457) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 1531270608053633044) (lf 9298240007368016167116))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x336c3a8887d15160dcc1b8836d11e229dc1c48a730f061e346678a9691e321f45458d3b14de338c3a880f714d229940168029004a322c54385e31a1a2a4c2ff8cd113c229fc47a81eb1422053c4788ca31ae6015a686c5e3005a00a435485ff13b623ec4f38a3f0c3221ec39f88c099c71d4401680270c921944327863d150e2a0c5498a8b1a1a23ca66dc3851a7629bc43e88a11ace2a2a669caa310fa2a2c6698d6114fd334e6698a8a999f2a0c38084f9194635543a548f18ea21e046a84837954620dc478497191f6285c3a548f199b629dc69d8a6f005600a443e8a8b199e0ccc1ab897112ea25dc47888f511ee255450889e319c622843a88ca3152e1e043c18a831ad229ca686c9dd13c223c447a89b3142234342914ccf877e0f0453f8a730486111c6674ce38c92345241bcaa319b629dc6718d5f1526234c46288cf14fe2a9c54f8447106d357e6b88a7f11a2357a6b9c783152d35c63548d6c9a1b354c6864d6f94c2282a6b6c447117535a6015802704861d941304d59949a27aa67bc22f04f9336e66d8d3b14de0ee401580271ab235a43a88cf719162a1c47989dd13c223c447a89551422328c54b878314e635ae121826099ef34ec53783b91ad21924328864f150e2a0c5498cf719fd35a64508d678c9219443278a8715062a4c27c85e319fe1aa46b2cc4b0c31358e53089e69ab3356453f8cdb1ac3234c4688a931abf2a7c6aec6a91ab7204445b4d5999b6356c6684cf793ba23c467b4cd19a7629bc1dc8d59088e344c549864f19162a1c47989e111ea28446a98cd09ab322842238d589ab7336c669c44719a535663278d131525322e534802501d6322c1b28d57859e0d9a6aacc8d1415354e3a8877b1aa3328c54b4d4f845e1dfc3984d4d8ff2352e21688b29a9313e43a34d47874a221a6a2c22f0efe350e3ef87308b23163c2c84d418c160da2663c3af198d34fe20883629a7734ec5518d3d8732221a48dc9fd11df0204477891a9a77040466d4d3987f20f5269bca1714c226c269ac9dd14ae280267fc02d0052180a67bc9b312aa00b401580270ea233fc130852314e6170467b4d3389621422698c825116d34be3f9807292b723e44ad4957949a255a696cd21115134ae65b8c86994700b40158ca29a53138c3974d278fee21ca692c7f310e5348e3f888b29a131fdc6844d21983a25ca68fcc1d13bd34764088d1b8e021d1a68cc4f91a2f1c043a54d1591e62a1a669c8bb19a61aa45494d138d5222ea688c2f90129264668789988b23164445b440f9322103a687ca5712e133fe01680270ea233fc2918d0d8b822a7a685c9b3141b295c5064d098ff201ca683cc3112a524c650489309a0b204445c4d0387da0f92680c81b0e9d265e4bd8a61132d24d6527893499ff1e241218a7299fb070422f4cfb9176166c45c4cf981020574489893794a224da67bc789153d33d630c8599116d33ce40b88b699e30ca424c4cef883a0f9241bc02b0052100c1ad8971106e25ca479c02d005233aa41bc8f111e6266452c88b908da20dc4534ced89ca01ca675c5e30bfd33a61f988a899cf25d4130895991ea2562672c87b12de298451f4ce399b62a8a670c6c70ab619ca66fc7fd00e5337647c89e499b721f45454cd9926e29444924cd794ae295266ac8f114aa22a2669c8cf19a322e44088a9e999f00ac014833306ae0dec666cc3112dd332e4788a1899931a9445d4cc78652126a662c3af06c5330e2ae86729983244c413808092f323e44bc4cbf877a32f6194827e997710a40394cb991ee278a65bc5ff196b284451d89e099670d5c658c9e3195f28244bb4cad936632ae52b89dc995331744ba4ca7845e0d8a652c4f70e8d328e3808720930f23ec4c34ca189c614fa64fc8f7137132763f388b2993713f430c859b0e8d26b652589ac9933109c24d4c97884e22ca64ac93b12c728c44b14c93866a0fe41a94c9186660e2412183570e96323e4b78c8d94c2285a645c60d06ca065c644c58300e5321e2648720990b1c0438f4c838fa21f4c0314c818bca21ea63fc9bd149e268a63ec7350e6216143fa807298f71cd4398858509cd31e638187bd0f4931de38187c30f4531d638187c3184e1e8c639ca5318e32984511457b8af60b1c0394c6f94c2254a636c10502063192635c37b0e9231a64c08c6794762872632c245048e3086610800e98c70f843394c61818617f262fc16107c9317647a8a1098b704041be4c59899217ea62bc24306f5315630d8c538bfa312e62589e698a3161c3d84c4f91e225c41aa4c4d91e227742fe4c4b91f6276a624c7370e5e1e0c1194c33801e08646194c478d0601ca622c7b30f720b4c2bd807298870be41044c41922630fe03188e791ce241a61ec80d0e9130ee470800e987315743db4c3781aa30d60078c3380c623845278904986329844bd4c2f9222293c4e447ef858e0f8a3f6c7ef0fda01ca616c41107c930ae22688b898531f2c613c403114d30962648ba8984714042ab84b6984302044728a511225307e4898080983b23cc52c4c1b89661ec260cc75b1109305e3b38884982b03943064c1384420d9a608c0eb0c19303e6068c0b173930361c9888698171d6c4414c0989c608bc39a4c078eb62dca602c75b177d300e1c2836318030e341c98b6297ff2ff45f6875317ed2ff63aa875b17d5) (ReplayFast.packedGroup 6 0x19245868b05164a17ac30d89e913ce295c53089f513fe198c71a86db0db2344c45b8b2102f2066c2c8880b05d2392c0408751122e222c518846912820752740c80b10dd39fe3f8886e9cfb30044444a079412281a73dc7bf114939e600f816f1c0139de29b8b0498e731cc3d24e7583a637e4739ce610db539c61fc88a89cdf30345924e619ac627fa637c87b04c231bc51f43ab9cc20eac04380830da219d43694e6d9c7a2c12735c7511109399e6b68e6716020ecc57c4e69991a294a733c333070a029405188bb1ada10f45808497077a0fb457a88a9042e297c4bc83529cc339847194e6594c228ca731c8310f6139861d58e5f910e397605180a1070a0e341cc8af915e218c472dc0eb02a1396605280a30932395e21e88ba9cab335c5004e53901a1c243a34e5186660d4a726c1530cc538462778e109c4f030c7134e4781ca0da2721c3c501d60f2a713c4b90c1935be10b8c8492f735bc4bd43ab9c4e0eac7218b211c9a391a727c2170e4139367268751110638ca726c7e1014e029405088731186232c5928b011106221c6f18763070a0e7c58c8af515f208bc1404e4b814e029443888ad10d9391e71988830ea2391c724c7551631391e05380a5010e02143f8883310d9390e72183aa9c8b202c45b4e43981638ca720c7bb0e3938fe64689da9c7b1dcc4414e3b81a60d5a71cc7510f021e3458c8af50e0238de12187489c6b170436c4e3390fa2c92665c24310f61d246658a4092ff29344bf4e31949a286a717c21706a632a46434e2d8fc220ca715c80b0f622c72714c0a501460e141c98c9916012bf66778afc9c4f0eac03480650d3e1af434e43ab810e020c1d586d09c3730345804c55871a221a47dc9ef1412260a47bc9e914ae2902371c5e309f2132430c8c4b0bf50eae3718c5511ee23ec59283ab160123ee5848b0d11ee2c9462a86a111f634f45784e199bc62c6247dc5e3014e028c050814f02920eec1c280c315ea38144ed88fb13ce186444484ef0ea21de470c43ab814602841d58af11b8a053a47bcb090142315405188f7029e2bc458685e30d42021c04186d10da637e433c89e7165223ec4ed8a531c0a386c712c3ed11513376208846091ef31545868b090d42028c050838511ee2be47128af102920f041df80c315ea2c041998243088e0dec4c28cdd1c0935966b28e049c4b23dc57c8e218bc6387e0698dfb1c0923de1c285e307720edc1d98af115ea2c04080861b13de23dc4c18243088e0e0262ac0f716122c3435080a30142387c57c8e21164a315406180d315e237140a84e2196121a8470f80831562045457c80f716122c342f180a30142020c5588117066602ec0a8838507822bd471089831c4723dc4f7861a9c43090c1bf4e1f814602840418ab11c3e3884592811507720542710c0f7161a178c05380a30142020c558861b13ce23ec4ed85fb097204540a88385076a222457a87510ef214fc5824e1f81ee2c340618c558bc6315270ec7791111386e06180d306ca2be270cc53d160937ee6fd89da9c1f383c1aa4e17861a20f270ac80b10d9384e2f185fa9c23202c3a34e0f9ac625ba706c80f116d382e6f18b249c131db44414e078ea62c82702c5e30bf937de3a88df69c0701a403286070d2d0eae1d588869c0315843394dff888233226fec87d1619267623788f991f226726fdc8fb13ce37e6080861a9bef13e46fac81b0e8d37ce4368df1901637be35488b69bdb347c4554deb91f628fc6e34de98202379e19d837c983b30745074de58b8220ea6f1c755110537863a888829bbf206c3a44ddd8ede220a6edc4c70e3937660808dd7887e0df26eacb011ba70ea44444dd18bce17a461a4dcf825a37364bd8a611255372e3e188a69b932ab45348097018e034461a4dc7867621ea6e2c385110d370e30e85150255239652888e4988331040404dc1820218726dfc10106fd36f6199837c9b771e9c3d2856d0a9136e640d88369b6f0edc1404db5870a22226d9c0cf06a933ae0698cea9b63220c5924daf91122c92482c90500c536b62f18dab81a617f26d4c4c90e39369e21e83e2987732dc38e48e391c630ea6d2c4f90c31368e24d8b009b43100c4544d9f81a60d526cec4c90e3a32d42fd4d9b850a0a2c331866102aa05642a38543186922f622088bc937b293c4de4435896615dc2754433886a01b42194d999196365c3488cba9b2f22cc3498d089a4b175c6924cbb885632ea6cac5810afa1cba6c9c68d19be22cc3478cba9b2315e42af4d8f8b0e01cc34788069b1b160c2734d8b97be18d45e44d899b122ea431a8ba49b1318e43258bc69b0f1d943af875917d617645d54d858b0613aa6b4cd691b0a2d343b58baa9b0b1ddc3b48b569b07028c0538b0d162a18d437f4d818ea62f226b4cd6917d535fe6ba8d7d8ffa288a6bdc751006600d454287711af31cd454c4d779aea1fe45114d75916610a45114d73874201240974d69975e1dc45ad4d678eae1d645a64d618d4a2f6a623c1b1037a125a511c685188d19764558a5311f6288c51f87a30cba21ea6afc3bb03d6053a6a8c64d0dfd34ee21383649a2b1a8445d4d0d83223422671c2fb04fd336e4398cd385e221a2668c24904f9333e51d89b699171eec3974a73889a344a47aca9b0f862a5a478c2cf00e520de22388b886db2a8c41b8cd3070a)) (q (ReplayFast.packedGroup 6 0x285c52b8a6114aa27fc45489dd0dc20fb444f81d31b4522663ae80a50142227444c89dd14b229344da8a1b0a421d2c024823b1d79277645287bb0f963aba090c0690c8a2c143ae8c9909f2019c33a8b150b82192457886051652277452b8a5502421d7427c881113ce1d1a090ca17143a298451d89ff136227b409049e78e022c6445287bb11261cba4eec9b313d22804090c5210c3a04843704069965232641d580a7014601940348b090d3e178c4f386ff0c9e192c5788b0509f2283c590875d142220443a3870b0e1a277452b89e91b8127764ee8a550bf617f445284c50fa63722508c5e3143a28ec4f68dc0941f178c27c8a0f1632029c0528085010e1dec43988710fbe20ca507c0a7014a1c0426487570bf6276c4ee89e114c2295c51d8a17136628443a3851f1b52202c0248b2115ea1e2443849e79932183c05380a11562021c37988cf1642279c5828ec916321c043e587531d6a22942778a590a6e293425c8a0f0e393b263c0853f0a7a135c28749e79642204464c85e309f21d7475a8b1913ce29844ed8a530bf6229425c87bb111a1cba4f3c9e7142e18743a6837911713b1e3228ca09d8b1f2c2648ec3914a3b0668f85fa93bf29344ef4ebf8d5238d275ec27f15e93aee60e871e9d7329345074c99961a3264719492f949a24ba75bc447066636841c38eb09c9f1c043ac8e4e9d6b1f2c68e8e5d9cd2229270dca4d136932665868c99110e386c1d580a7014601940348e5d07321a7c57886370dfd3ace384881b1c6d3ac652c8e5f92fe0df270dcc0b1642397c46a8e1a9cbf01940348e5f0d3d32666058b21110e0294051838507260e345808af9119632624c2c99f13093abe3978b189d4b08bc13b4da98e021f2c6d44e7f90161eca725c3bb092111a64068b1c80cf0eac05380a300ca01a423480670d2e1a7437f8ea5119a386c5924e2b89f2386630c8747195f319c4f64657814e028455880870a7a14fc26a850e80cf019c59286571c31019e0338689162a2c443528caf1c562c8472488b69c5b029c0528085010e392c71688729c93029c052880b10de1f8440d8b1c9c573ab45884dd58d4a35b2657c0670d122c5458886a51186356c59040678cae11a458883ab014e028c03280690d361bfc6578b2500ce37f2657c657163211a403280690d360eac05380a30dfe32bc6ea8b211c0f1d9c4414dd591aa233c5808393164932be1d580a708d2028c03280690d361bfc32b8caf1c0e37545924e079632233c7034dd5995e195c7244daf914a296452689eb0c3132be1d580a708d2028c03280690d361bfc5888657195e2c346d780678bd62ca458c806700d2233c59088090f961ac44528a5314c227cc33088b71c1a15047154caf910a38ca32bc4690cae0194034869d195e21f45928dd51cba22126eac7510ec23752736c80b117132863c08ca0995f0eac05384690146019403486570d361bfc34e8caf160223544698b21164a220c3a887731bab32845824caf961a2c44624c6b11ad9195e6578c49164a195c7368b211c961dfc46587511baa2bd2736c65718922c9473688cd1c3539b65888ead1629195e6248b25195e11a41d580a70146019403486ff0d2e39fc59086571cda328605380a1194139fe05380a51cfd195e3a886569d5b204475446578cae222a755c4ef0c313aa635288b69d4f28ec51c4ea5918a1bfa751c6b11c193a8625c84e31d422c12624cb1110fa2c343588caf18922c7474a8e0d16413a863ae84f90b821472624c08500ce29b404380690fce1ecc3d8855f004212cc151872f1892107474fc88d116532be6578085010e20c274ec4f91c6a398430c4e998abe1eda657c4690756029c051806500d21fc474a8b251d3232bc34b4e9b8efa34a274cc8c90dfd3a563f880a7014a230c3bd8872995f220c3a887610e5e138c5824afd8746222a234c3ab00ca01a423486d50de62bf45868d830c5618cc31b8b250d3a2c1457883991d222c6474c8e9493c7278c65783549d33021404388310732029c05287f11cd621ca74bc44111713a565928b051d2a1d443b98e4b16413a565788b251d270e644444e918eda2222747c7bd1d093a3608083911bf2111c6fbc8fb06f92bf66fb8b2500d2019423486410d3a193c5788b09162217ac379808501061ac470f8af91d162c0422f8101072237e422389e913de295c50489f51306198c1be815306762bf2745c0a501460ecc64c4e898efa21ca743c3ed11653a16381871e9c530df4636837a922b24540404e038ec2220a6fbc46900ca01a44438df70d3a190c1cc8af09bef1bcc32bc38d1c522be2234cb11014602840328069162a1a5c34d8e0308d2195c0a383850c922c943188b0d0c8e2c146fb8b210ee6222a6fbc6a3116e202c7358e4a8caf2c545788657164a19143178b05161a17ac3518e851186029c05284f90c3227b451d8a1d1c8a392c437877b0fc22c6458e87011bed3a1635185eb1642170436c8e83940629344f58df88caf181458a86570c5a2c1435288b710163a0c71e8b209d0737847254657962a1a944408af1161a195c2f58e85149a280c7414e85814e02844f5861909de378429c4e838d4a1b6c0e98b010db2344c21e88b7014a028c6a38af9084e0e6424b888b119620e4590446981062ac407b84690c4a0452234c6a5155a025c08c86310c8e) (ReplayFast.packedGroup 6 0x37145e0491390222efc19488d11782244c2458ed5110d3c164438bc0922720445df88d1178237147824907943a2084040891314a2241c7a288a49e0b1bd44088bbf11a22f04782876d1e8f2eec76f8c5516cd3d163e487c700c53c165d18f051e87206c5de4f1185260bfa782c811177e23445e088d50652202c37a8751159a2c245448f111e76371424881e51e093d0626b84b69e7f062c1f24f3d83760f92686cd0d11653cee3f187e500e53ce63f688b29e5f0a6c1f14b1d963a020278ec5510f613bf616382a49ddf160c39b44d18a42148c24f84d09dcf0ba4173837a9d27115468ec6af1175320e067840b06a929562298c40921b018c4fd890c943721d438e46f58dea3bba488c7bf114d1bd65848a89077a21f478e8a5512222efc194849309321054209807306522ed41de88a113d6202c6f786f51771285e37d887293d721ac2c0887092232c1c43e8bb515122c241de8f1d1e5e2f0c4088a5511423a4c5d184f91bde2ee43278b35020227ac52688b70d6e2b2c45c84531d7e02044888a4f12ce244c528890714b228dc566805508c609445438a1717763b7c5b38a1b1906287620588a8943720f44538409061d27ae4f58a1b1dcd285e40887cb0e02347450e8a171476298452d8efc947328e451d8a049e6f06d424c4a5595122c241de8f1d1e5e2f0c43e8bb51d262e8c3c1878917762efc27c8d1d1432285c52b8a6114aa3bf65198efc9e3b21f478e8bb49e6b20445df4f33866604041c5837f11f6187a798ccd713d13cbe20b88b3092612541668587032201ca795c1e9092d2396472800e9d273a4c1de8db517813c463d9829b10da0a7c2ea85cf00e6317c04a4efb861e239e03188e712d1269e52589a69df30a7c1f14e939df63c4474987851dbe2d9c7958b3507163be41948bbf1e5a22245e04f2d9142192c78d4ef99d263b7c5b38f2b166a0e2c3c28f1116122a242498499082a104c03984e111122f04450864b0e5e1cd477a81ef0fd2088c1f5808f05493a4e7958b351df23a4a4d2c9cb14a2269277ccf2b1e223bec5668b0915121e34450864b17723be41948d5d177d3c2e78584949df3124c24c8411082a104c77a81ef07d6023c7908ef904f13cae7888f271ddd3ca620b88b29e4f1e34792c65111413c8e05e818701e53c8610282389e3f01440a34f1d91a2234c5df8f1b9aba2ee278cc20707c53c5e0288651029d3c560808b349e270b0c1f14f119e222efc4688eee9e233bec777881111a637bc5dc4f0f848a1c343a44f0d89c21cca749ce9317813c2e77a83e49e13206c45b4c2f985e0202783c2a107c53c161f28ef509213c0e35088b69e030e344424eff89ae1cba50eca39143a20f43a48301047609fa77ec8110f9620f4453830107da124a77dcef71ddd3be6103824e9def21f45da4eed89de3bb277ac1af030a07ba779c1e302da070a778c18507c93b9e77387469ddf220c5e04eed8b6614da732ce65142d3bae2ac84b69dd317ac5db4ee790ea1872772c8d50bb221c2771c80110e53b865b38edf845e34fa76ec83d114e3b6e66b8a349db313843974ed787d60f8c0c48c449dab0e141c68b6708221242769c081163a23f2697c7bb0f6520063fa8d2e8fff1ffc03888009da31c04767c8110e91385e3b58e169d9b0cec22683d49d9701bc03688029bef040422ecdf71b81116e22e808f08b53b2652c8a031152060436d4ebf88aa3af635c88ba9d5f2d545f18b83061a11042364ea185ee0a9274ac6930d2201ca73bc68d0d1e01ca733c06f00e210c272cc5c1101a1d743df883a9c730d9c1b1819301e138b65c383f3173531ee63d8df3806a1cd26e4c5810bb536763808d9c9b8f0e3c6d1c33b087e0dea520ca4110f531ae3848c6a9a23088c3984d0b9a16147a656c0451a21328601880350c1931662f28c588e731dec39c4c818992320438e8c5d14892ab610b8aad1add23de6e388f71bf12c765278910955b32a41a94a6989661582508c7471aaa1c72507c87b11ee18624f3c33506a527762fd8cb50e41025e657861880d31d4c264851d195a17ea033c0971642204403380690cf22c546f78c989373111c45f49b7901a37ba32bc11b1c09025e03380690cfe2c2474a8b191186326433c8b151c5a1aa43c386e3160901a604b8b2100ce32640348675162a195c3bd80a7014a37cc3ef8b1d113b206c6f746578cae2ca244cc7c31149195e58c8d71160223443548e671cb1025e408809682430c344214097993201a40338675162a195c58288991932195c58284f900d2019c33a8b150242183c4dc889d13d2025a32bcc99165201a4090860f13723b1c32b8b190e021f2c4ee89b709721c745058a61142e38e24eec701193201a4090860f13721d1c50c889d94ae295444e49b98ea21d7432b8b04812f2804556809714d21d343a388750e161c0458c8ca1160a277471a49b7814e028427784f91ced26d63a9871c913b3264594806900ce19d458a812110222274556809714d222943e58b1919423a8458289b9136a26dc27c875d1412293451d8a1f140627b43a3874d1c6a21d438589dd8d4e31b430e489d93ba1d4445287cb16321e043c18b0515ea13e444c82430e99226650b8a6113fe3afa090cb2900ce01a433a8b151932029405186050c9219145788b050b8213e43ae812110ea226440887471432))) (q (q (ReplayFast.packedGroup 6 0x2faa6f9c0331be53dee22688ba9ef316bc4188f77811e1b42366c03300620d9a365c6cd01221b2a7bac08d01121b427b3c84b10aa1ec2790c80d17c1364e3b5877517d9015e050805695db0e3c1c88b2a95d31efc3e58be895cb040459c4ae1832a1832560c3ab0cfa2b0256ec32d059a2b6616087b295ab12cc26c8ad0957b007455e46158c2a0dfa568c7b1155e2022566c737155b08145564ac98eea2212562c21719252b063358681155e01ca55ec0e515730d9c1b282cf04692ad619a839b042e0d4a558c55d096d2abe3d882c70f712ab6161823295530cec21f838f04860dec4cb846c94db306c272855f0f61299610a8c8494c31d645564a57919a364a011caa10045293e5468a4e949b2a245264a4b9502292a524caa91491291e54a8a46948b2a945224a43953a290a520ca85148128fe53c8a3e947729c451d4a31953228c2504ca75141127ee53e89fa93f32a444fc49f594da27d24f9ca6b13e501060178040806f299c01b4995804a2652528c0331e4102561758f6680af00bc02b4053805e014a02ac02f00a9013604c804c80970264025404f8132013a026c0390099012e01c804a809f00e4027401b8036025200cc0190129005e00b809480472b940114a4f95a2008a526cacd0045292e562802294932bb40114a4795b2008a522cae90045290e570802294832b240114a3f957a008a51dcab5004528c656e802294132ae401149fb9582008a4fccad5004527d6558802293e72abc011408b8116008a044c0890045011e0238022808b011401140418082008a01bc037004526565328022811b023401140438086008a031c99500c5003e4ca800e928726544a14903932a240a040c9fb010127164fd89c4921728c448548ed946223b2475ca3111d5273e51889ce938728c44e1491d94962472474ca4b11d125465258950924f292c493492194962482480ca4b1201251e5288946937f29444df495f94a2257a4a7ca51129d2576527895c934329344d04917949a245a4f7ca57148112be52b84ae9233295c48c49d994ae27d24c4ca571311252e530894a921f2984487499f94c227ca05cc99f0171263e4cf898e9267267c49949d7941227e24eaca0913dd080651d820090f7292443d49d3948e21ea4d0ca4310f5252e51f887a9293291443d45f593ae17d24a3c9d30be925164ec85f4923b27542fa44af934212ba100c94b040124664a38200922f2524100490f928a080205cc91d0171020648c80809217245c0404063921e018a484c90900c523b64858062801f23b400748eb91d6003a474c8e9001d3dce2c380729ee3178c6fc4eb58ea63ad27b7c703190138be3b88e2e94231c045084d9d8eae3672636c03b18d9319601e8c649edb221c5f24d0d814634326d4c75d1b5135de4658d76843b00ac10e4d018e123402793c3c11e4d3b463a98ed09e2f0f0478b4d6f8eb235ba083c03b020d0c4e04e8312862302741884315813a0c520eac09b03a9076604d81d883af026c0eb40d980520362187c09d061d086e015821a89ff00fc27f44cf805a133a266c02d0999170e04f85c2809b009c026404b804e012a2e3c09f0b8d171604f85c4809f009c02740d78052035a790c2c31e413dae4638f289ed30ecc69f4f67814a3d9a76fc3af1dbd3a2e4638e8a9b93029c6e44d33808e34ca6c6c0351b19361601a8d848a1f011c287450b808e142a286c0470a191426023850880af010402b45e1814e17822edc0a70bb5177e05385de8bbb029c2ee40ef806203ba078c03101e103ce01880f2865b0294196432b814a0caa198c0a5066107b605181ec80a701040294055808201520f7c0a303dd04460218110822b010c08a41138086044a126c0450499045e021811689cf00d427340f5806203d2197c0a5065d07c605181f084970114125424f808a093a275c03509d513a601a84e889db00d42764239806608e211ac033046908de0198236846700cc1194ef581463bd2791c0311e4529a62bb8a68886b00d421a48e1844208ac152421d8e021c2c386800f043a2384527894c9ecf0b041974f6583a60e742374f5f832e1a7c038843a9e9f232c7af4ee180a2053a37ac6f517823d3c7704f639a8e2f027b0c55b0f6d3d762e485368deb1bd45668b0908ae10f454483bd10fa2ed47ae832911a21e244508d131772193c325805504fe0a04101824e9ebf105c686849a9ebb1bd45df8f5b90223d6621e88b89eaf1aa445f4f558d861bfa7a9c7e111653d460f2849a9e9f378c5e04f4d8b5e16844384f2d90d6168c4394ee380a214f276ac55b0b61244e1c58c5a8deb244c5d186f50ea22c24544875d0ec21d5c5df8bc117760ca41de88d1092610542098073100236544394a29947628a2602c05102a1244e37a875116122a244898ed5082a104c0398f2d178230143aa83290baa3b8c5dd4f2d8ea20ef47968bbf065217542c388729e5b21f45da87511e593c2e3f487329dab244c76a83290dea1d445848c0517820ef479388a10c963c2a76ac9131da93b865dd8887070a0e347704f4b86a625ce52689729e8f1ac45db491392262f046e286f50eaa3d1a512ca571449244e4698bb912263cd643e8def1769244e48983291e693d260c284949e8b1aa479949138dea244c40587511e8a10545848a89082601cc4f58f349e8b244c76ac493077a) (ReplayFast.packedGroup 6 0x972234cfed08d23efa854c901047e429e0268260a0df0fbc4c8505b93c638122fcc94b14161c7a234c4690bf2416c7d68b5ca0b70e242fcc46920b641bc44385f8a14b026404e82648bf311342fc50a1964a2a946bb909f90222fda2fcd0a1117622e468986ad0d5e427c2fc897518ba42943dd8d6ea14b2c945528d74a14713243b885fb10ea321a2fccb2315ce0cd41ab80cd01a617e44be8fc49f7b0b74173825c8bf3427c5918ae7164a2a945518a0d0bf23ef2850c217110e427e5528b251afe2fb22fcc8750bf21c8c3dd8d74a1332c7448284cb0c05416e234909920b512fe2f384bf0bf5426632d846921321abc35686a9088222e419a83ef1322221c84ec33515ce2c8c84e896f1862261c1be8fc501660f5284ec33520be0d540668ae716463f1484e897c9f8b0df47738fc5020d42764c483d520aa0f4a84cc8bb0882416a848c5910db1422683f828ea0df221c5ae4469a0de0e242344a618e6e2a62234cc2b08d23dec35490891bfa421c3428d770fda426c407873990fa2f2a234d06f185611a403390970d421aa445a909921221eec19a86850e720fbc5305099879a202c19a88b307da399c34289e7086225bc68782cb058a261c4cc83d502a64264405909d173a203c3d98b9aa13b11b4186909aa13321ac43787870bb61674339508f89921c9239cca811a121fb484744698416085c84c8469116610a40338a23006a2a6439c88111541426610b909700ce1abc84c9091a12a35f484a86851a12424284cc21704160f344598685086242645cc90930e61426645982cb07da22d4354821710164274687899908da421418690992135427645982cb07da084c106821710160cd432d905f06aa0334842909921360c34407881908da26644c483d507a632560ae8c95051d426e43e8bcca1331dec4355097879a3e12849cb990ef639264088b9c88d342548498b191c921f9c2348b20a12b2a643f387f1153a203c55050938d0a35fc6bb90918fda2fac4078be8a11f2e6c4078b9ca11b1c0c5e5508b8992180a844c8b30852019c511908790fa2a32842c87d1791420e43e8b92a10320f441d83050b7141fe2f3907d8e1e2682837d06f20f71aa483cc87d16a126460698f6513220d5283bc2990f6541be45b906f20eb3ed45a5506f94ea2bd46bb8b5b101e41ba839c5e30c3541c62f189a0a0df3f645ac505f866a0fdc828c0d506a93fb67df905120be3fb2836c01b002e0112835c35502f60f52834c93712be0a3c1ec9067815a0572832c7eb0e6d418e0248522a0bf19fc82f8bc0a073085c3808d6f104e40e2830c1d50db9417e7d58b4ea0bb38345fb505b910e2e7a82cc2170e4941467df905120af3dec354887d17a1414633f9050a0ab0b8c67c5051a0a2414e3548ef69ff702b47fd505195122c247da8b911aee2efc7068bbd1fb31a0c3428fd8a09f1c2c3868c20a09b203c615504b8ef641264088be29f7b085c7de43f5866a0fd2823c357208b21d42fc8720a08720446155041841a084c6e84ca999520d5a81fc3a11967034c6598daaa07b179c2f488e29f133e245f2503b8be623a27c4c3a31f1140e63908c1f0ae630fa81bc87d16b940be10b8e269f9f144c36c4e27941a343c3908e2706ad3efe7df902f1ef63efc3528b531f9e2daa81ac5f113dd40ce1209031847e3082817cb5517ca3eac5b6502d8ea240ae7d688848b7716ec36c50298e6a1cbc1688232a04f36542ed5025861a11b21fac3f52047084c1a94fbf90fa3efa6c8ce950ffa22cc16782c50e6e1ecc3db84dd0b523642810c02900560d5a80fcb4716ea40761cb8886a037220c5ba501991062f6a80bc88317e540566ad8bcca02712e41058734a0231f9c459872f0b06403e0cb8696a01b356c5ec500b9ab62f8a804c0c30c19401e7848b70a00b1c2471550039f6a2e5a800c44d18ad3ffe1df88a09ffb0e2462b4ffb82ba036449089389ff311341be4ff79e122d627fac77b0e613fce3ba88829fe33ebc5ae4fef8e122fa27f6cbfb1f562d7a7f5c451089e31027f4cb551f562f92473c8e706253f9e5b18fe58882344a7f1c15918693f8649089089fbf17042904fdd813e026c36f4fdb8d261a447ecc7ed197622ca7e4c9d91f92198a7ebcbdf17921a8c5ea4fd59622006c00b801913f13f4e7d58bc09fa32d4c7e7cfab17b52aa61868aa89f8f133c00789a8895312a42fe85fb019a144c2b78fc69f9b26141bd4fcb866a27ba7e4c61b0e02068c4f7815b066e23a449c4fc7899e268c38688e29f8b249c48a4fc383aa3f0647689409f7f3ea47bd4fbd866a32ac68789ef06ae279c382870701aa03341fa88e3120a3eee26585fa9f731c044f74fb7927a07527dac44111753ece4438fb19f620ea41cf8b469f632d2c1d18b629f5f221c7d6c397071a2d1a7d5c3a3110d2ad61f78ab49f533e9c5e986b1178d3e9e35286a917893e9619d837a9f4716842d5853c9f4310fc1f9846c9f3f0a8476b45b98b7e16e46204f9d97962f3440687a49f3703b421283649f33040430f4f9787320e5c5954f95900201cc27287369f270bdc17d82089f233dec5c54f8f85423cec3d94f8d9e761ec27c5c0930b4e1ee455782a29f131dbc4454f87837e04526efc7091bbd3e167bd8f7e9f0720343d14f818e021f0c38e4f7f9ada2de27bec7030e392ba65748bf10f86)) (q (ReplayFast.packedGroup 6 0x84c64a90569ec7178c30c4c95866a231c4618c951ec640dc22083ef07360c34236899b133225cc4c4835513ce0fd41ea88bb117233ec0bd820d034e1a9440c880f15a62c3c8348c1ea21f26ac27f4c958cb60cd488790970d5e1aa4841844107de0e6c18688b908da2064407899b133225cc4c483f506aa279c1ea83d3015a05ec1068c94a21f2e742208d132135438e4cf89fea1230e846d983f5187d40de1e68b950d4a3e127b1cbd91bfe2e72256c2131ec6228c46d8c5516ba0e242564cf98fbe1cba256cbe516ba0fe419a9037095a2f0467c8e7114a6261c1ea83d31172424445d503796462b9c5518be516ba118c1fc833521c62f6c3528cc91ce211442278a5914a629744b9899f140e324c1aa83f5041a40dc7db509185c64242871c44d20d617dc22690e2a21b1cdc885caad0f6d42865f9870317d93d961f78f649fd3113462d4f639ec63fa23e0c5bd0f8220ea84fc1550cc54276024851e9ec73d8c7bd505583aa242c4a04ac987462b227d7c187017a03ba7b1cf630d4a3ebc5fd867f17b53f7e4b78c3118ad00e601f80391fbe2b1a7b1cf631fd13f4619a835507aa0f4c06681a720a93d8e7b18f7b0d4a3f427e9c95f051d3d8e1098f7b1fe23f4c7b183a11a8e2fec226909f18553f4e7e986a90d5a1abc32d8fab17f611341c48c2b213a0fbc8508b9ea2131f9c39b4db3866a0fdc6d9509fa0de2e7c465909ea0df0cd4837510798ce1d32882c2830f650ace1fd88a705660f4a881c451089e307a87ec5b509ea1482109c213217243f2880c7d714c93fe619d8ff8a1ff110487a50b9a1723dea87ec213203d43ee1d68886a1f322ec22784511152229436c8fbf07f615c462050f78aea176a87ac3f303a611ba879caf9002e006c00c8a3ea17342e45b64f6d8b5a20c2109c21321e60e247b650f396aa2d4c874c44d19913db610990e9089a3db4878c8bb21df21f47d450e984261134664888717b63324689887d17893ede7ee8fbf0db62c740bf8fb6a06f43840629036a16b138c30650378d4a3efc36c8c1f187e23942b485f10cc13c160c881509ac3221c5ed4cf9910e358445d4aab8a96271c0318aab001d12b685a8f04834716542568c208167068c059815c88d31c043ac87208427196c234821316aa11341c487a196262b5c19a83f91ce229645298973130e0d541ea88b9117633ec0bd80ad104e069c67c4213842611a422687a121d240dc45d50ed87162caa875c019141140de3548b511f5a40da874c8bb0d522d4444390368f430e243d050e7803229123d0c65b066a0fe483590e31ce229645298973130e279c1fa835507aa0f4c68988b91176083405682e30d5e057449c893b1242258c06c828f0f42268448e800721be439643e8b0aa0d70cd41fc906aa1c7196c19a83f91ce229645298973130e279c1fa835507aa0f4c68988b91176083405682e30d5e057449c893b1242258c06c828f0f42268448e800721be351c591506b943a29645298973130e41aa829d0531175438650e8d211905437e35686af066a0fe47388a5914a625cc4c3835507aa0f4c45c80c520a93f867f080d8a1bb297450386daa1b730fc7df8c1ea1b325dc498812aa1af221c57350d593ce0fd4869c20d186942ee49d815c9d7b002400685f4842711a422690bb1fd2084c43e8ebd178d084e10990cd904e22e2109cb550cb62b5c5898389219907fe19a8a5914a625cc4d0898707aa0f4c0ff87a1051e017c109815d019a0d62866ccfb07f2242c49d8e71066a29645298973130e43341ea50bb866a0fe47388a53130e0f541e988b911760b8c8488e7114a622ec35686af11720fe419a898707a60b8c1ea8a5d140e29644b989df0cb633fc86590bb15e62adc4858c1f1276057406a83590bfa07dc85850bb871242ea868c0d506b1433e43e8acea177277c86588bb0d5e22e41718d1312e6279c82f83f5041a42ea848c6ad0d5e3fc432d9090a19b0cd482f8355019a0572848ce7114b225cc4ef833507f233fc84883a315ce2c8c60f89372196057406a83590bfa083485850cb8bd203342fe50919ce229644ef8cff14ba281c4b9833507f2221c4f3905f07ea0d545738b23041a033484850c998ce2522863c7011c5d33d635b8cf4a18b1adc69850c38fae1f5461a50bb90fa2b3c5859090a16b39c452e8a0714b225cc4ef844f08a20cd41fc89e720be0fd48108355041a03344438ae7164642467d98fbf8d5a42427d9cb1d216a307a234cfbf08d22db47d98b75089a42ea860c80f117142fe4088b72a17b034409750bba17222ea6becd7d116542e6354887d16d13ece5bb8b471bba2be453c8b6f1afe3eca85ac905097e2392859c7070e0a23927c4c6a920e511a67df846917ce3e2433f8bb89f132d545898ad70cb63e245cb844107de0e6c85990b5156a279c5ef820b1172412c39887e70fe242aa85bc81b17c142d61cd83ef08820cd44b789771a1e261c65c899907aa0f4c45c88bb08de069c171859b02f22c74477893d13fa075c6d686baa1672d547c48b9707363db27c4cb15152a0cd46bf8bdf042e3e246bb8d751fb22f8c3dd8be10ed61c0c38f8a0b1296178c43e8bc69f132c5454a8d7f1f122f7a855cf2117c511a623490aaa163179c2f488e4a15f25dc65c897518ba428a856c207054542ae5af8389110e415c5fd4fed92aa) (ReplayFast.packedGroup 6 0x229a75ac707066e27ba732ceb50f9645f47325177807e45e2732c811116e165c8bb803f117239940d687530e021f2c8a4883b163a23bc4e489af22ea165c24f856f09fe1aa42e1517f90fa2c8a8bbd1770f9645f651a917b99ae22928bccc3f22cd45de40887530e021f2c41d851322eb1c748b9cc5d14b62292732c8110ea61f2c17282db1da2399441e51719862252c1be837b0e1603e407e8c64a2df0fe48b6c35522d732c42fe5169876234fa088c1b70221459e2cb9165835a307a8b1c37d05ca0dfa278c5ed09e218728b0c0c506720d52676c60d032e33b28afc0510a7530f63848c3ca2b7006400d8042a2b307ac0a851578d6634c28aac6b1179143661938496a11317943315083864e21ba83ec0fb20862d6a83cc1f7055e0a3a834c76716ad03ee07d901f208641a283ac0d3025541a67bd844d163e2a7c571906907120fe419a8e7114b2294c4b9898719260d541fa83d307aa22e467d820d019a069c1718915010223a44b29088a0d30e245df8b1f153e2b8c1fc83351ce229645298973130e324c1aa83f507a60f5445c8cfb041a02b40d382e3122a0204474867512ca2f64147865f20f94086014802706da408486c8a6ea04b1c2c4d04ff785960cb26cfc7cb10752c46529899f0cc12b264c78a5e81f7407c56480fb16be367c5884e8f9972274a6cfc67916a61ac483c4d83a09a2d62588cb1120e932561ce8d9e9623231453a8af5228e3fda3e0c5e3169d03ee5648335203e3dec07d87c115d62c9c5fc8ba108820fbc1cd8c948f831f0433c8b11210635a62208d0496230cd435c86b70d622e545698b0f08820fbc1cd9025133626644b9898913ce0d541fa83d5228a22e4106817b183e203c83447c18cf22f64358909a81f703ec8218bf8879f149425884e881f7234c35083350daa45548ad864f0c8218d432591571ad203ec6c18d8b166e2ed454682170742034c8a38357179625d462e8e8e81f7455c8ad864b0c82193c46986b90d6e1ac4588838922b203ec4ba897718ba32e47478b3d1b5a2eea07dc3352042203c8a288b901f6085c74789e714160f3c6388c7881f72b6c58b8b3d17762eac60f909101f628dc3e05157a2b618d44698ff122ae41345e551578d622c448ab515d8ed63a3a8adc8d322b630ac40788d307561ce484391469237246c35d515b87561ac4615880f22b3456433c8bd6a2b32a448a35157a09a44da8aac8d315422c848a38bf122a71134869c81b117103ee02485e301a60e8419a89df125e25cc4d085ff02560d5c6d983f5098a129407d90d29d1f085c7475129996217fa7f8c8d300ce44a26f9c8d30c960eac3c08df30d1e295a564cac91fe1451e3479146a2a3030c2ff4c95992a40928a7cc5d12914536753883aa297085c1305149813e02744205145889e449266fc7fb19bd42968528217162d2c4633c8b10a26f44a45eb8a9d1afd44b6262851ca25344dc3f38033006a1cda1d5c3ab22893eae3448a889c3b0e8c70e4ac9a25a44a419a901f1f562b245528b2517f61a3c8a48bed1b26085c33c8bdb0d122f042f2914717e61c0c3de85f8a2931a3c5928aa514ad451e79c84291ced451605180a70dfd2a4633c8a90a28700fc01d861ca2832c7447e804ca27f099413082d9062544f638489eea277018c4e850d1866a0fdc868513989961f3482c5137993a10ac52b51358e0644ce3de871ca263078c24b5129a03e44a4896512f87460e6c5cf512d9f5644b445c88111f5544b62208ac9173d32564cd899912e626241fa89e707aa32541e9502587de4092895cab517a93eae7d58bf6a25323345fd8ac917f1449e3a388750c3142e61d390fea03f407c0ff90b8a24b206445c512387fa22a2890c3fb223f1f4c45346579ab2277c32b9072a23b12e4709501f83fe407a173c2dd05ce098a88dc2bd114d44661318261056a0c4a88bc34307a944561218fa4a2271c3411f8748a1c312cc2bb84e8a0f7395436e505392022422777d0570a3933667778cd89fa716fc2b9883a99b31cdc398884b0efa306c27347a18bca17ea256c4f120dd084e0e886da83ff07fc10984ad19b22f9c5aa844d071222ec3d0865b21dd3abe3e8883a99b32d545898ad7066a0f3446388c3172e2f8c22083ef07363abc4cd899912e626241fa89e707aa0f4c45d8c9599f622e410681a705c6307c4078fd283ff07fc256844d1a2641e20ffcc95095a33642268cc907f20cd445d86af0d5a1aa48298e7114b225fc45c907b21ca07fa83dc03b007a0e0a0ffc33514a6261c1e982e307aa29644b9907b0102242c60f8965127607fc2f490b102ba083486850df8e621cdc3c084e69a433484738506b8742367a7fdcd2106a9336664a83f9066a17dc66c8f7b0d4a1abc22690df071241ac7388a5914a625cc4c383551ff60f5286fce71066a0e8487086a514be23e487a8aff1586437a837c5ed0c3133662568c9504263dec35486af0d4a0fe419a906f089a0e24738906b14b2294c4b9897f130e0d541be83d5015a041c66c80b2a2230c243e9883ca0f700a40158358a0df1abc35288d107f20cd41d090e120de11347388a5914a625cc4c3835519260fd41ea83d3018a08340ae893b12c622e440c880f051d41be354909a8b73027c2dc50579ac626c281bc39d20dd32562568c9520f6325410984ad16be231c83a4c95895a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c45052238026004400a8033034648845528f69244628fa894c2170ee244a2912cffb114d488e7328aa1244629d41de91e78f12479a911ce6515421c04069838b066600d401780150026004410b82430eb235bc6488c8706ae1f5c3ea84ef148225d44b7897712e61e1c6338c311296281c29d874906f6178c6c4882523d948860d180310066315453c841106d1487e4108b1ca41f232c45951eb88aa0df40d588baa37b1f54452511f8812447a07ec45501fa0df27f8c77f0e652b1635288bb14fb198c21e815307c9068e56281a3002a004c0088a4514fa2922548c035005e1d448f58d7a94fb004c0088015241e315451f41a38022004c00a8ac5149229f49078a3f15222a547f8921f071646f452781a3149a3b9e3178ca083470e2c352844d067629ac53380250bca36ac65989db1862267c4a588c106fa19840fc8ee701fa03e40d1521f8022004c00a8ac514922a4454a8ff10d4a29f419d8a71210e48342f5865124413fc60088013002a2b145248a91152a483c51f88c714fa0cec4fc867f15123fc41c5838914e2421c53a920d0d52178c79392209fe300440098015158a29245488a9513f219fc544920f147e29f419d921f1fe2034c53890870ca21aa42f19221950a00d401988930e6a2a6427c91c98e02283a54ec6a9006a00cc4598a9d0e6a472254ec5e30d521b8c54e521f8026004400a8ac514922a4454a920d1476475c8deca7d089a0cec35491bca41b00c40178011077e21f40a8814d03be045a7f8cff114e2421c328920d15094876626897ca41b483454a521b84862822906c5e30d5238144ed91c59ac636927f8c013002200549078a3f089a0cec8e28dab1fe2276a8e2c015002600442f191d69fe330c49064a918026004400a920f147e29f4226833b24362a447f891c50cf227e27f8c013002200549078a3f2436456451d8ff113de25f4906c37d241704048ebc87d149d3fc60098011002a1c245218ff10e022a628e2ca7d089a0cec00a8013002218d43278a8d14761ac48de5159877e4562548cfab0bca2a42562ca7d241a2b149058a78958b0054009801124362b148cbc88714892b1690d83f9089a0cec00a801300222b1431a86410c9e2a345448a3b0202034c8cb4ac591a6486c1a2844d06760054009801123ae0ef450480fb002a004c00883bd077e28ec90d833b238a005400980111412486c1a2833b006a21f4546810120520df454c897d1a1e2b128e2c3f9006a00c400a8013002247128ebc3f9006a00c400a8013002222848eb91c5a38a47d28ebc345002a004c00891d700454566018802f22b1486e018802f070a0e2c1c68a71154a48663279158a41b29f422680150026004454a8d13149e483443e8aa4a41700c400a8013002200cc90583671b8a291223bc36708ee0da290bc4a10a9148564c2837ea2df17948b74993820a186a206c8ed132610326bcc889006a00cc3a887551af145be069916ea41700c4019920aa4272914906d20d110d484620b83e2a41f00c4019842706d148361c2838d0d9a29e2905c3b306cd482620883e2a40f20343848ccaa40b0bc4196520388a23472900c0150026004433c89f923ff17942fe51fd8ade384a8fdc1831c0947e610890b099e71adc67951f78d4638d2530c035006629828f6ca6b14ce009445a82e91d9247b436d51f58c1a29328f9c29f0f6547c6223837aa3df335c4528715995627bc38a85faa3db067c62051e7805e00cc8f351eb8bb214fa8f4c1c103760f9a8f3c3290501253681e894d04353a0638082431f4a25f44c08a0d12b2333c633871d04c6148c3a487bb060216cc74051e58e0a1c1c47150af842e42bc1ab51298992321c1ab88752251478e4f18602a3c3024428451df90223b728eec0d30bc645aa8e2c77b238a2a628ebd1d720f9476e4e991d993aa37028ebc7831cca2a628eac4f91ca5383e2f180d31c1e37e28e9c3b914e147460a8814d036207c274ec5e31d39473e0e98dad239b34d436d51cb8992085c4ee51c98dc62a6207fc74b01fe40ca8e3ccb10bf5471600a801300221e243c38a09218e2a128e1c4cb098630d2530c7bb0f9629828e0c94b14a540160e286da953b1d4454c90950fce401454e51bf8e1238628dec01500260044080837d130627546fc90730bd6293433f89f8a3771aa47c24f7386ca0d8c45980e705a23dca742c2191d0946e63f587e900e546de121870b06fe040c47451b5877246ce0758364a36301bc0368806a35f187469bccaf0e9511ae69b8520825b090c08084f90eca01246e089ed13e22564499898504c604b42358380a35b1e1c29f505789f201246e090570a4146ae27d84fd184146a6216842f00e53226459842d085e3222478c8b30e62065c478446793b62794618893306fa119c09451a7930a21ea8d2c5e51b55468e2f180d313c617fa8d0c5d90a79467e258850ea33b202c435519b94321d228ccc18b07d1465e1be8c4f989e25f28cac3e507d60b1421d519387ca0b141f54ecf8ea61c046b7824314163234767519187e62aa20fdc2df03f60a328c7c3e507d20bd477e518d845e1cc28c5c4030736085c8c34eb1888e0ccc7588c269c2f385c8c4ca0d1469461e75c89730e3e461643b8352a30715ac266514fa29e1c728c0cb150032005c523517d8e0e0cdc4d04c33842230ca8bcc4090fae) (ReplayFast.packedGroup 6 0x418c012851e94eb1dc42648cb714e92a3627c8a858bd61a8c30c4a818eb213e4264909c94c301245304a798816033c1ad4a678bd6299a53ac217225221dc6434705897a1c143904a6b8a0a14e2533c6b10c3504a60e9812894c313cc28f46cd9f5621e46d54303889631020e3c5eb0d46186a0d1c5e30c3906862d787b0806b067c0d088ba80670c342018edc8063335c4cc402f867e17a44f740258b1a171a00ac6e10b1e1712009c4bb1869004600a80130022484c012802f14f200c4019889706cd00960088013002a00bc53c81c7067627ec3668a490606068c54080310066111c0128a9506ce0da41f688a914be23e46bc846f154a074c8e940258022004c00a802f14f2071c19d89fb0d9a2924018803306ce0da41f68025004600d453088a6806b068c5408447060600bc53c8a5f11f235e42368aa5061a0edc53a4025805e29e4018803306d20fb41b381a31502111c0088013002a071c19d89fb0d9a292419e833f10ee0c0c5358a67004a22a452c8a5f1c6223e46bc8cfb117222ec237846d154a0b7435081a1038a0edc4678035151a307c37f8a0911ca361c2ec874b09e62a12366c0310066119e20e8368838f071c0d184471501071e0e38303805e29e41c286cc838f00bc53c81a3150200c400a8013002200cc233897d130225fc5068cab18ce266c6bc8aa506ce0da41db83b907da282451d846f08da0c0c1868307038e074c0e68aa1152a2a34548803515321c046508a6b14ce00943a587490b32307c61f84cb08d2083c85885fa806b00d4019877b0e69119e00a80130022119c1bd8a8d805e29e40188015002600440198367076e486a017d031151a00bc54a81a31ae22a02811c5c110810ffe1ff9022a3db0ad423640b9819a02e28f3c6310c1940c60088013002a068c54083872061465e829804aa2b3165c3a3503190fa465a650cca114993f364cc8cd71b4129c643d82431f9900be0d18a8100220054009802f149e0e1c43e84679af22912035c2fd08bd00be00a80130022119c53890310c9e0ccc0d18a81070e111c0358a49212a00bc1bd50958806335666a897c805f0054009801108ce29c4307802f0782486a129c97312fe23e41a9837b04a64142544c6b1117501ae0d18a81088e0054009801108ce29c4818860f0c9e00bc1e08a0922b22a242f18333070e01ac019867913f21ac4121837b12fa27bc38088c11532425486f51d7904e2302828c40308d911161998387088a04141be4401880241428d1c6b709ea1862818c01500260044818515988ce29c43218ca0805f00c4017801121fb05340a890c38362045a857c4c311d1421e45d8cfb123541664729166a06331545224467802a004c00884671a8e29127dbc6a31bf1119e0d18a81088e119a7d5c4031dcf034c6fdc35514fb25cc4c8ca591b41119e0d18a810022004c00a8a7d1492100c2338a9503a60ccc1c3899108de29344cd8ee712fe316c5464a7d802a004c0088a7d23ad370e17b83ea94fb068c5408467152a0ccc00a8013002229f4526867f13f217ac3518e8c94fb04040d18a8103a60e1c0698129125a278e6558dac88cf0ccc0d18a81070e21f454689e31f561c1c43e8a8d13c63eac06981010666068c540838708ce48024f1c87d151a040419981a315020e1c00a80130022292420189e30c82192c5448a851263034c2f191a306aa25bc4bb8d631262370a4f1c1a31502004400980151492100c43e8a8d06660e1c01a803123ea1c1e06989e31b59068e00a8013002200cc0d19221154a3da451f8707149229f47d5867920b227e451d91d71af717946d686b11bf529f60d18011002600543838a4924422a940198f69147e00d40188a7d241a28ec3068a95002a004c0088a892186475a53eca9514fa421a54ec0d3215d29f620b88c70026004400a80331ed228fc53e8a710c9219445448a9d150929f63548333002a004c008838b0202430c526867f13f217ac30d89e913e226141be89d914f91c1e0098011002a068c9108aa50e0e35ec5264ec591520fb45624d7b8026004400a80331ed228fc7db8ca10c9228ec1c58a950c5e2a3435481010c8a2a1419988931d8a28246bd9031140629642dd8fbf1152344c6f7840923d940c602486a9020229ac5338025125e25fc70d8d59025603f41bf916321fa186c27880b120613b1601780150026004401983bd23ce09f4011823b1d8a38d27dbc0350062190430647078026004400a8033034648845528f69147e0ccc3838a991f6e28ec1c580d322b22a14915878314120124121920b1b9b04ac6e6837ea45745642fb8015006631ea8cdc2432335488e12191c589f23cca8acc03500661e0439a50c38d5238827dbd221154a118c533811920b22a5486186510c7a2a1454685e30d523a4c6898453238a276c4ff8fb70bf9430e910920d15493b161bf8c3113fd1c1e0098011002a00cc0d19221154a3da451f83330e0e284c50a8cb912f23b145048389042e0d5c0698a7124562a142648e1323ad3b1600a801300220ef48f392288e0f004c00880150066068c9108aa51ed228fc9118a71077e48ac54284c90e0e29d48f380230f961da438e88751d89416632791588e0f13241998a6b14ce00941c482170ee2321c89490590e0e1c1406a80cd218548ae1df801500260044328922724533994011522791a2)) (q (ReplayFast.packedGroup 6 0x178c1998daf13424b7e39f8deea5bb221c71952b187f248926e2c0d307160d526d8ce0b163237145928db1010a1e0c05280a125620ef495ad2b5160136de7058b190f0602940508db69d4b1ab46984dc59c162c646d88dc504463a944434dc59b8a36c405280a11bc20a0296dc0eb25b30ed41b34db7845e36da96bc3f9114d4b561178cc4a5a731548794db195ea4b4c6d84dfd87562c543548dfca5a7382c58c87630eca2c947638b049b63019c6d846158c2a37e2968d21514414b3e4688ffea4e31c0493852cd840a08d2965c2a10f65286e6558a0d14354b2600e80f29bcf10fc6f352c7876a191c0758c049437286c2fd52c586660dfa705c0671c1533761d891b28147029405180850106126466e849a9a0f0dfc683826092270ccc48952c3803e03ba72ace55114936be35485e31b5d4b068d6919f0a794afe2b886e0a57b0adc18852bb8e021d22366c39d0d994ae63e187031b961c7c1f6820b06c51f3e3e78904a56f4a2495ac3ab162a35c46fe52b380ce2c92958c27f049e02940508281040609fa957c28104fe080c11c52ad896a1422955c6a918b623ec7cc52a986660d5269ec5eb0d62369256ac4dd15a90eae69e83ab0c9e19345928c99160939be0d4861a9933029405080850106021c44188870ea21db43bc838516322bd4140822f071a43ca1d5ce6f16020eac4698b2524ca3262953c40711514a9626285fa9cdf019c7374065814602840328151029e02ec07952a38cc222942a087bb0f6147be8f784cea54310f47364d3d95e2019c69e8b24a53f22441b2529d888e341294dc39101a6100c1998c4f25154a6640c929788a622e267acd6319e94a561148368a5271f7c933529195ea220c117875105014a3e1f988a695f32bc41c283a5075a2be46538af4a51b163c2cd883aa517111c62d5289910e2c92943c367017638e2942c1c90db54a0e0b783e8a5031f0c38f4ea5814a0284042824f072e0e4c1c68af516023a9457c527f847e23a289dd13b0b8949f64e585c4a4f71f2c8ba4ec38f7e3b0a93cc5e31c5549de018846ea4eb396451a8cd71cf549ce2e084c91076462438e5271899245d2937ca0d13d149b619d90c8a4d727bc4be8c5aa4d327a46fc526789721cba645c4b919162292932c60f110e028c0508083070a0e645789263829e054405d8116a4c31c8443b8356a4bf14f48cf853ea4bb1fa426d87b10b5a12da92dc32910d5496620e83e2a4af1ef43d1461590f2185292aceb3170d494e0ca8d8d24a3007c078524f85421eda621c36706c6064c621524d86c6106e20c841b00e5492e1b383630e621cd40c9858518870b4c03947a98f520b446218ed6a24b0a7c1f182fd0f650b6e16d9124a493229445487d107fa2412923c3e507d6065c162807281ff32346b191270c32187c41288750bda17bc07f5127991a358c8935245876e0ee402952438b0e065c039503b8be240ea2cac9d90cc2422445d8595034a02b40bd82e91216245460f893b11d242cc0ad834113dd49063478e771a1248fe20f88b2a47b3ae44b9923ba30a1c826edc7d51bb548e62dd86d90db616d40c08c40a46f232c1948872a46b00b40158724a46700bc19e88e8a463018c51787d8a45f039407681729a6b03541098d351c0948b62a589c3127528ee57880190036005c51d51c986664722915c333070e0dea910d11516fd41be2978d8c9913127c8374011802232228d4c0112351456e008915a99bf004466f51b9802246e279cc0111e713f6e0088fda91e300444784ced802233b26bec0111af93f660088fd89aeb00446ba506d802241b27cac0111f2936460088d909f1f00447c74f9f80223e7a045c01101153dd60088f749f1b00447c64ac180222b02044c0110111010e0088042811b0044046404580220112023c011008d34360088d0c9e9f00447a74e9580223a52400c011100139de0088e769daf004476b4f3b80223cea71cc0111c71365e0088d969b1f00446c74d09802234226ccc0111b3135fe0088d7e94af004452b4cbb802232ea6bbc0111aed288e0088a228af700442bd4c7d802231f2039c01100e531160088c448fdb00443f6521b8b0a13a2909c6b1116d48362bb855ea4170b2c19751d385520b527b9c7cb190927d64fa88c723a6008c6058a448c0f065434b860b0c0e14da60bc2c3054527d600891d3084e022c60b89f5075e0cb416688b293eb305c213801113ea0d8c1b282c9032a3a547b980f0982f00442138c1713ea482c79c91d31166337c2c3880305a20d8a60bc011084e27d490591d300460e141d98a451166337c60b520ba3a6008c213819109360ecc1d78a451fe628228a3d1471461474e21388cb23a61fe445951d38022474c1d789f51196109c4598d090fe2065411a8368a40306440f751f5831605ca8e9c8cb084e474c194832711661fc411a8362a3a7004446584271a1a126a752c3af1d4945962c79164a28f381c0114c17982e28c2894c19520b30d941b483b7046940c62f18e8c9b0f06541b24cb7802232da619c4cb098630ca6bcc2e520b12996380821514ca34846bc4ca18c3a165c30d4a65990a29946504d79a066307c12e82b9187d34861208fbd0e9132de4669146842b0854650c20f18692a96108833706ad2a862f18a7581a629d254cc64b244d2a563c488a09523348464940258092) (ReplayFast.packedGroup 6 0x19479d4d9780ca365a6c7c0651b1d34260328d089b3301946cc4d7f80ca35fa52bc06514ad32ee0328cba9aef01946bb4a2380ca288a2bdc0650af531f60328c7c80a70194029405580ca0152039c06500e531160328c448fdb01943f65351857e10328fac3e907c606e48fa534f8bce17a4632534d857e0d4a9a5c0650d0219f40395349831e46ca940c70325014d1e1678238a68b01948d488b326870b441b450e780ca006c873534191ca30fc19b83fea67f019474a8804a67b0194117918d0e6a1614621533b888e2e7299ccc8d18624c5c43b837e8bbb1bfc2bf85dc8837019420d5337859e4cd60cb8436a6670b4c168836aa663039c1d88364a2771b64109913aa65f01943f687b2a1d7019400d90eaa65b3b6c41d4f3d8316495a232c1c11e79103e1c482430eb21c0410b8721141628546468c3112b625e495d874b06f60dfc690825d06a60d5c2cc81a9056e11940c18b1d081d3bbe777861ca6570194343868b00e54ca63548e8ca64f2ffc44142a38f6e1ec417b82a2a64b019400c8017003627ea991c2f505454c8603286830d0a46a479c531f80ca231c7ec531d94061aa46f78e93218a209c36c8ec91152229460f91fd057e30fa98dc0650fe23b64478531980ca138c397873515c2161c1688072a62f090c3b2874a952b0ef44688a94a62b13e45808caf0c3d4c4e2d284b50abd4c46010855905494c3e03285550cf601ca92bc1b724ad4c360b383e8a6170a6c3d9530990362dc2983c78b1f914c160f586fe9ca339444f753038f1621ca980c3270935043e0878088a5ff06f406052fd8f7616cc43452fb90e221ac2d987bb1caa1b62960d2c104e701941398052a5f30f0460250f78b3a43da97bc44d06760e0a97ac10901114bce7328b72a5e321ac160832aa5df019437681e91e7621ba2b4c5690b8902de05b815aa5db1eec6ce52eb85061e92959c4c925654ba622688c0a5cf16ac04252e58d7222ec0d48620a5c713e4970c81b14211ea6032855d0aaa059c0b780730f52022a96ec0650f0e17643259227077e0ef402991ad0a7a4b4e2588d84a56f132495ac4f925671d5c50852ad8bc63672948c7870c9614d2945c33b16c14a262bc8560a4e71a8c36c4dd7870e375a938d1c111493b3e5c48b851d9e2d22932cb85042e2d2292ec06d0d3d495e05f8170a4672d8c5968b61243b0e4487f52078eae1d4c5d74da996e62d9c6d48b64a2b7019400b915a936b1c044da51ab821603cc0a84c378bce084461b5183a2ce19cc0c5916f8afe1a7a8b3c59d0aea177a8b2c4350ce6062c2c1869e9ca74324729513983a647346d5412981a60e7409451018bc6283c43d84fd09f6261471450ad8666178c069838b243a316a627cc4f18b541f603280190036005c524506d8a1e415629d853d0afa13aa820c4b90a7540ce02882809f93014413f4fab85f6020a7c5cb15166d020e0328082895321d42544ecf8f963b3a7b9c75f240d03ee12880fa9d8f1d5c9384a9d87422a72758c463237507fe1a281fe9d0b0e449454b2986662ca2417c7531ee51f163e28e84905b01940c380728d3320b4049882e8d2b1a5403786989d1717ac7e44e5190ee48ca707c76924e508560158214986700ac619412d871e04b2705c03f235537f61a2907c9beb00ac8204cd98fbe33626dbc03d2065153e2a7925c995b0cd48b74c17870e3ac2594c38b1c1d2c9604d905496331c0c92b4b15873a3eaa1ffc39b07fd1dae3b59138961b16bc7c54b098e1237d2582c75922012c063ae91d495eb027c8b24af1807e459a2cfc4a123050eae17990ac8223169495640a7840a305a052c0bf0221028629d859f0a7d021e0328019002e006c525408580ca32b2041c01920d9019e49989e480cb4acc043808501064b4c0538b2500ca4ad4032838500ce2c147058b19014a028411787850501029e7058b1900ce2c141d58b150f0221f45868af116023a2c5948e5113b6358c35480a695e336dc57a838f00c9029e7058b1900ce2c147638b0910fa2c342f18781014e028430c84ef15e101967058b1900ce2c1494492b7160221f45868e8b16521e0472889db1ac63b1c5848dfd00ca1eec39785e3014e0284043919f15e314f43288df915e137f66fe9288a23b11347d24e5180ca1eec0338b051c162c643978e5109c62c22728ce0b163201943dd92671c2538ce00e82291c7136c61c38e509b5f111c121922a95f31aa427c851d224e26c2033c06715f1339e213920e99331a9436c4b219956384a57ccc991649194e55683e2814701246738e3a80cb019459280a318162c82051c3ab162a01945928db116122be45868e0b1632029c05088a51b5e499452c84ef0ca6277c3be911d0a7101969488065076638cc59088d1014538ce57c8b0d0756357458a4af99c6601946d88b091c162c6405380a1114a29644ef888725ba030c30184b91932220c58287510a7e1cd431d836115f14b761c28e0b16320d9c11792b5872e2bd2948d291256a4a22948c065070a2c047058b19014a028496e8b2507524a4296ecb011b6e0e3c57a4065a5ba229452e8a0714b2277c9708385010e021404190f31b622c241d58b1507162bc403286510c7a2c145868e130d523f3c6d752e1810e021404190f3071a2c9296ed2dd14b2229296ec087010a020c8798db116120eac58a92dd161a))) (q (q (ReplayFast.packedGroup 6 0x52be23b94aaa95b2fd47598b5ea95752aca3a8b68a9570ccc6fe8b87283a2d247b98b88a8eb2dcc5b08b7116ce51d45a353a7866a4e9aa54d02b289952765f9949d17f5495692a8b48a94f17842d8544d971651345ae45778aee12cc27340fb971a2d7c07d8b76a44348845a854a5a6fe0da2a51cb8b16ea0cd41ea54a196fe37f45b4549fa06e2d12a4ecbb117ca49d45fb509d89f24272a4dd41d16f22dfc5bd8b49025a2cba98acbbd176a2e8c59a9315177d5266a0e8b7f1bf22cbaa4bcb93171e2c045ce5495866a0fbc1ea5401a1a62e6a7bac6a109721d443688f750b5e168426a84d900e622348419400a927236c437878ea92329a4259808ca91f118404986d110fa5122932d26516c14b8e5f68bf317f62ec45e787c325c552369fc8bf4942313e4508548b970a3ed45cc548990362fd2a43c3b506c95216295857d0bb5520e11b82d4a903005c011547f848630f2a3ecc01070e2e7aa3dc97f1b7951e627c9382a8ef232c437543f817a50fa69ccd39131e21eaa3ac33b28e7178c7b954718e3a453c62e941d14b64a3a761cbc117f62f3c2f18ec2a2672fbc5fa913317f151be7328bf6a8db14ac2be84eca8d701bc0388436a8d32e642018b6ea8cf3004443546597662fd45e88bf9262a2d12911cb5b175e2d049118bcca62b040498a54638f7e4b5aa2fcae928be2fbaa30c29d0411517e5fa87bd17f151769bb8884a89310f4a24545ba1a62fa2a2ccbbd17222efc4078836a8af407c8158b8aa8ab22ec45c881127e5514e5c58d47165d514617e944f85ea1ecaa26c0fb16e9512e46a886ea8931d44a065447a886511680f8b8ca887407ca20cb851cca2e22a1fc18702e150f60498460a8771dec3c19439a03e50de5bf9435970650ce6ae8b88a8632da4a17cb6d1aba2dcaa16cf0917e950ae19a8d38a8532da45b88b0116c9509e0a6814f031a03caa12c7090e91508e5df85e3179950863848bbca83f090c5aa541d96fe178c5be541b9d7238c4a0c94159fde5052a0ccbe917922eaca0bc4f9161150563908f8116e2085c5ac541388fa11e44375411a056503e8698bf2a81b22e4441940b90362fcaa04c81b17d13ec67d8888aa80f3c245f954058e424f6aa01c32b11b621baa00d40127e14da61db9368a7e34fc45fc54019ab64b829ffc3b706c54b865748bf117d62f349f492e0a7f7356c9fd53fd97de2bac5938b5f16ee103e199840ea7f72fc49fcc81b117d4fd69f993f527ef2f443548be6a7eb39949ecd3d917914fce5e686a917c54fc65e88d5d17cd4fbe5e693ed97e24fa48dfc81b237d4fae7848bf0a7d313e45d74fef8e023fba9f3ce6516dd4f9612682089d873b0c5fb53e391062fea761cbf31d862f029f0cbcf0d522f929efc32305a94f763508e56a7b7220c5f653d98d522f7a9ebc36306d20ed407853d592fa220c5a18913179d45c6294857d09cd413e8b8894b08a6413a9e9cc6506f548a69148a30a7a301cc2aa8f8ca79f1ecc3f18f3b279b106c98641b7837a06dc1f553cb85f2117a05fc1b7017e045a28ec4f90bc6147464f89d2a79301bc0388438a78f085c1cd8260a60b235498253c5845e0ebc1b553c38f4a289450c4a578d1e295a9e0c241103e1d22729c7091ca530de64390cb0c0630dc2fd461593d225f430a53bf90de21a417582c10efe0caa9dece130bf617945e253bb89a614e42ba84b6a77301cc9bf9380a76f160c9bf4d518bb235429dac77f26794ece1a1894aa763088c63d53afa75203ac2c18e9523524eb6115836aa32f07440e99196a75705fc5924fe382aa3f8a9d4c0eb23cd457621a85389c2f45743de8e16a74f0fe496b93a595920f52077c60d15c203ba9d1c31d04ed4e862ae87b0a73f034c912539d880611ba9cdc2ef10dd42f60e690bca73321c443482cd06554e5e4a88908a72b157415152eba5d60f8a9c9c01b002e0064527539191fa013a9c7c58700e54e36029853c865f09fc13e82c9065d4e2e71c80f100da08d29c4c2c906594e1e1188c430e6d4e162828628a707178c5074f3f8b0e231c79f849703221fbc0394f3f8b0e0b3479f8072a43f0ef424984950646064403951fd9046487a896d1fd22594e06073836490c7218c42a82d4a6ff10942118072a6fb111c3a088b8a6f725fc4d0870b1c514de620f8f2ea6ef0e641c98b30a6cf365c9b3937591661a448d4537387b60f5c1a0834307fa0fec61a5371884e0d8c45982d10b0e200a9b7c2230e694db64638fdaa6d71a2c79d536984420d8a9b3c7f723514d9655a870119c94d8e0298536a6c30fa40dc8172a6bf10542098072a6bb0ccc89e535b8842107c03953598a863102721c3631c860da2920c8c924814d5e3818dcb0f8631ca8f6c4f90d622e9a15dc2bb23d94d561c283671f594d4e414882b002d490e3aa876316ad01960329242a48b0194922524780ca491a621c06518854936032924ca4830194920524b80ca492a65bc065196d00460328010a35301948d44cdf80ca337a89bc065226d46e603291b89e73019479c4fdb80ca3f6a478c06511e133b60328cec9afb01946be4fd980ca3f626bac0651ae93e560328f949b2301946c84f8f80ca3e3a7cfc0651f3d3e360328f8c8033019400c401780ca005a00dc06500353d3e0328f4e9d2b019474a480180ca200273bc0651ced3b5e0328ed69e77) (ReplayFast.packedGroup 6 0x520c22f887d0cfe1a04010801f1eea0f7aa41c88d29050f8623b94fd297212cc23f8583097213b43c3878d0ea20f8421e8e9f295953fe35f85b0a95b517c7f794c722662864a564e9f883e3a7a1f0c43d07c201caa7ec47f08ee160ca7d94fd2a021caca7f90deaa0353f42c1847f29f611dc27594ffa8864d2aa7ec58308fe53eca7e872b21be10f433a887d28a953f62c1847f29f611dc25c875109d613a4305867f0f1a53f420d889506c953f6a2f83cd087a531c9fe54fb8ef61e1c27454f985ea0bbc16a54d98f7e2e721f0c1671a2a19ca1efc67307c20f7c16a886529b152e625987b728a2306c1f08673038252e289ad4d127b6220c5f9913517ed535e4418bed17e61c0ca6b54f78e3a31745068a5b146a20f45fc889917e153d6a2f94d10e3a4f6aa79c38d16dd53be14d87b6a9cb35dc3a894e19106537e5f98db9173d11fe23b847f09661d449ee867307c230e4a7054db9aaa3acaa6cc86305aa4e6c4278f618b62006a23fc47f0b063d848f0934b08ee10f43a89443281947863bf878b09d13d867b0847f23c2138c3cb54cd88be50460e094d8a3c33d843c8508da11a2f227b0c47f2696182c23b8583087a1d447b0872b29864784209832705aa0a6ca0851e188fe19fc7b084e30cea41bc46d948310fe53348f0845ea907024ca42939a9ec311fc9a5860b20de11dc2c1843d0ea20f3ca6d845708b2104c1938f6129be21fa7b0d41105363d84a4154dfa696104ca618cdd05860fa433680a50c51536e2c184e90a560f3c23f867f0cea41bc46d939b10fe533622f81bd038218a2580c88317e62ec45fb8bcf17f639ec7348b0098c72f445bb8913168911fe83784770b061d446c28d8d0e56149429587850efa318c33d807308fe510ea28829b0f661edc46cc55b106111fe21e94110cf2106c92694cd06d24d5446c847f0795318ea2194a928a24f54a6d855b18c61edaa6dd45110fe18a4a6ac1bd22b552a621e9410a887160c70e924d0d3e004423e88dea037288c20f8d7c806740ac5f98b5d17ee2e7c5ba87bf101a00ca23fc13d0dfd11de2c194430e5611fca2894a920de406c3c1878121be015c33a860b08b611840de81b310fa11dc0a494cba03e47165c18b4916c22dec5bf8b2f04861aa48e254a9804229a458681c10035406e23f9451295219d4a65901aa95311fca2194511b1a1df4a5493d58cd61ec42d78830a0df1814837501b88fe510ca28872b087a1d44a5484e30c16181433f934b08b64f1423081bd036611dca2b877f0646142441888d70c521ecc80d82c509360eec9ea8cd7110651245fd54c99bde2dfaa54cd8d20de149423081bd28c718a443f5449971639c45ba4a69803e1574a64447fa8861cac2c1843d097229a40e0847f09ba51243bd878310fa52a435f867b0cf2006c03982f505de0b54a31937f08b552a60e094d49aff231c6bf548f8cf601ca23fca69038211fc33a948e88ff29a40e094430e56160c3a88d8d21be1e143be94db144619e4a5491a90022237c23f846105ea0b52a6dc7512952533643f86bd1c3a1a7a534d4db14d1518e07d94e52942384c4ef8a5928c6434c5c354639ce250f65b98e7b16e139665e08b8b17e62f3c5ba85e31c261c2419a8e8e9c3b0654a664a69a8861cac534867509c61a0430586051c3a396422d93c508ee1424a6f943a9cb319fc33a860b09c6160c3a887971cb2116a9e2c09128793876534860b2886138c33a872b0efe1dec70e847708b5387680f8b8b16922d8470e8b7a9cb34f144418bf317f62f945d88bf728c63b6c72c54e996fe04045975429a8522dcaa57cbf517662f445808bf8a78b4dfc9e24a69a8861cac2c1843d0ea2363483790df0a4a14ac3c2877d14d219e434294df28a929a62c1845b14d2065434f94df26aa52ac9bf8362a6ab11ec23e86fe94d3116c534867b29be52ba534c58309721a7c0c58a6926aa3b0a534c629037a19cc230809314d153965be8dfd16cd53360cb8368a6ab4d5444254bf86763dcaa5cc5af0035510ea2194b9297d532e0e08460a97f5394a2194cb299a182c26a94ef269652fc048808f29d220c483b54f1858a1eda7b0c2991ec20062a77c78710fd53a60de94e8a28f451c52254ed87f20fcc5b154eb8e0249eaa74c1b901820222a73cb8519d22e6288ac97f110a2e2c88a8b5ca9cb510ca7294b9838219aca5c8460a9cb510c2c183cf29ca14bc31481bd297d53962c184ed21c21a0430294dca8874f74a21539b85fa4e6aa71d37f06c9510ea2194d908c1532e2c190e1299613a2a21c09314d2532ca2154cf91a2420aa21d4cf0cea024c534808f0b060f3c340860529be19fc21e84e928921e1c3c688950ce605c455e944317ce2f44354948ca9c310f4a0654dfa9ba18a453481bd2879537631492570ce5536e00f84b3299144cea2f9132a9b302440dc8a690ce5535e5f68bfb24f62fdaa6ad43d0da1534e2f189dca9a3284c65c88831782384c5e754cf887a3454a66c4351b0a532e00f94c9a98a19caa63cfef114a296475c871d28b544ce5068cd7114a44caa62c18b037205c2a61c41b06d153063c38830a97f514423054bd9106439aa37cbed28de2feaa5dc399167952e617e87b0a96f434c52154b58036005ca59c8831489518e5c58bf317f62fdca318b74a9634dfc723509d975a2d645e5909d167d)) (q (ReplayFast.packedGroup 6 0x343c1a94dbf9b7e2cd2abdd57b116d58265b38217169d581e9af83e2ac0b100c717505da0ba2fcab01c4132ad5580645d95ed1c1a4ceaab5c2932ad557fe2238b9eabfb3dc459855fb94061b6aafcc5e31b4909a6149826905a957de44295f587260e5c5a555f385d60f8aaf8c29307c557be2d085af10dd57b66b68b9aabd739f4a6f55e997922fac6ae8bdeabab57545e555e797962ca459f55e59e12290aaf1c193018157866008c18abbf3ec45224dd39ba63ec45f98dcb17f5575ea2d93fd1b96575aaeecbf317f6372c5f64a3f948a3c0451f4f93a90a3e4aaecc751052e52bc1f1823b07da5762aedc4471735576620995b99cfa2fcc5fb95b917f549fe93f8908abaf2fcc7808b70aa5b0e2402481011a0d52be14b82089c7f52bc71f952cabab2fc46ae8be098e71efc639891084d309a417f54fda9fa2d7aae9c2a107d53fce62383df1fe6160c305934b1e27106c78994c2a8b72e64223945aaba3104466e55cf97321f0c5cd55cda8ba537aa59c29729653fce62383df0b0636146c6841b0f021df41f2816f1fe5572e1b4814306c5372e7c08c1d1b95374e5f68b571ba62e627c9c01928c23e4c176886eab9320cca0155c7972636e45e555c5972236e45de55c3888e52daae0c83717355186a308018ab7f493c04695baab7b1a8435f953d2b771ec4a9c8830ab73244452c95ad9c6230f27f9c72b0f0a138420d94c307c60f944168297148a28247f98022988f566ca738c46a46748cca2d4e17a03e55ccaba8b8516922d845bc880f1c2d311e62395b92b593dde0498f76ab73160ca7d559d86765672adbd51b10365442ad6d59b2b5a5422ad8c08b011a022491455ad988e1e34ad8959b288e311cad6860b2b6b567c9a555b397f24a745d0559f912a567c1678364ab63566ca5655af8d423e12767c0fb2b4a3b3aad6d59b1b0956ae226945aab5329647188c2b24a9569ea088c2aab37311c3c1877b0e56566c30586752b3e21f4a1c4e699cd239eaad2cdfd2b47410c5b955a1a822546aacfc89506cd56761ca92aaab37311c3c08d8ca3bb47741fc906aa95721f4a554ecf9d9e2d82acccc1d0e39565e5ab91911731488e9118b72ab1f0da41b183b901e1311e3a88c472b1e19fc6c6877d11065632ac7c583188e1cac3a8958f0efa1dfc6c6860b0cea220c5c58b5d17f6407ca528b9f2b2b33a4ac9ca592b2325fc6e3558f9bc256365fb958b9022559a6e3c2431b8d562645494ed16c236845bc555ba9da556c5b04e2d9152229471687bf171233a45ce55879d2e2e7aac2c6a11c19560e7da8e49116d56066fe8e9716c555fe4328498aafb206c3849278aaf722ecabcc81b2a0555de3df883c998b4dfc662556d9ef655b45c35575971237f45b95573970e37f45b8557191064f82ab7d533116d55b67068b88aa37546c74b94c9a9922e0aab5c31905a955a6522901d141106862ad81a0aacf30ac5c5556591062e2c5fb8d69173d558e6a48ba8878f01541e38276aac32f2c6fc8b3eaabf3dcc59542b990820ae441d555d97722f1c5b68ceb16750f661ec83d505c20a3aaadc40316f155669a08c1e9e9306247a4555798ce4c5a1e2c3c5028d555627c9316aaa72dfc5c9843f2441554619d8a0eaa9f2ed46d28ba2aa9b3f74589554b8926125c1dd8ef4a8a7514c5b0554992fe262a9cbd3970435551e21f8b9c988f539c62355458bc6550e19d8e8c817702ec0215541887e2e42a9fc6a12a7b504445b553b97764f969f28bc2aa731ec417b87b6aa6f30ac5c24c47988e54d63a8952aaa672044a98cf7b171148a600b907d003248a2a97c29501160924104552d97a22f0c5bb8ceb168954ae441946eaa53023c4185527852a1ecaa92cc1d25ad548e1158362aa3f39945ce54578ea2220c7c853e59cca2efa623d4e7188d41be2238b78988f430c1ef875127ca160c8378d85269652b41e791e1064e515c9bf951f2a46212c24b8c47036a518aa91d45720ee0224a5882c30f65547e2c1937f1b0a4d2c19394ad21860f7ca8f884b092e124c1d89200aa3f160c6c2934b0c161ecc16194a4aa2b0fe41ec53e5a1861d442c18d850c164d2ca5684e923c214aca8a808f2a3e548c33787af2a2e4f9404480c1157204241e553e5844a4f92a91d521011205ac33981bf0181548614c87b6aa3f236ca8f551591b6547c4149514aa3f2b64437551d8d9221faa8dcb932a3337bc5cb5517a03e3ec45c5551590564d4c87590e71ba6021aa89cbd11b4a2eca945c333251554465e58be12a06344aa87d50b117d4b8e44192e2aa1711345c65501889a542a861c7512a012af60a88abd21860532a80c8832a0154365c6915317e9542e5c28f81170d48ce9198b84aa0b220ca8255098b0613a2a83cb8d08822e82a82cb8b173e1104a075503970e11045cd550197161134a0754fd842e2ddaa73c67f1b09531e00b8170a95b19d46c250179f02405a919c43f173111fea7388a9113238b223bd23316d90f7e21e847708fe53f4a5c83df0ef6520a82bcbaf16b62f34a1190571681520e45c94119022206c5f843e19c6a2e3a1efc47729fa52e423f84b907c219d433f83df28be10f43a894c710fa4fc21efc47708fe53f41f0934b0c1619d4a5c941100421e24a41845f08260f7c11b8f7587660d921efc3e1269611dc23f94fd2972504425984b10cea) (ReplayFast.packedGroup 6 0x1bc431b908310de494c1658369281a55e4aec46bba3c20f8a0a1c2c1092500ce0a1872b147e19b42c183df097200cc3c1878121be15dc00f84b10ce6062c0b6807329de218435d841f111a35f2761cbb916aa51cc5f04e3fa7e6488a35dc18b003e03cc34c807300ae1d4434f887d017e1aec9af956b003616c42d986f10df205247bc9057060238fc761941110813b0e51b8a351c36335c73d909c90c3106cac746bb8d320084125801f01e61aec2d8961d00351aee02b86f10df2052471f852b90c2149652c8e31292e04d6a0888368067050c3958a3f0cda160c1ef803314461a1433c841f1afa237cab581350a4a14ac6e986991d86135c3a88e790d7504d62bb84e70bc253bc25886990ce616c40b6801a8067160c1ef803300e6059c9234033828619b41ef81350a4a14ac6e9869900663b0eb0985b080670f7c0a1813509ae374c7f9878500da1cac33685830ea239e49f180332ad61aeea5e816d2c56022209aca3f028612e43a8857729de3b0c1ef866d147e160c036869f0aee139c0a1879729de1a648c9816d2292007c25881350daa196c30786baa29312c4036858326be585c191801b0b621bdc4fec6f9092d1aee3cb89fd28221aea4fecbfb2bc22fe235dc6990ea2218452d8ea72c0222e499d86bb00360a4c18b82ff04d208ec1f695b88d77452445c81ad0b1216c42d9884110761aec16d87bf13fa2b7c477486191522294a1e8f11080653620a1c77b0e5628fc33685830efa15dc273801f096219cc0c5816d00e604d4a6b841f1afa218442591e110c504d639594c3249a03c40a1813528c5535e51f85830efa15dc336867303161a7c03994ef0efe0f7c3a8927b29ae575aaeccfb12b5b57fc45c54d7a9ae53ee50c8cd71f622dd46d08b9ea9af40ac5ae8eb317e552161218b4e9e232dc46d08b9a90cb19cc0b688651ec23c4400d527b91aa0c9c9af8497092607ac1e44f618ba253fa432c86506363d82623c22b06cd28fe51f866d29ae21f433a94850cfe1a0425c875129f6311c00f84b309aa19cc0b880912b763fbc9f892e124f657a2a7dca3f29ae21f433a94850cfe0f7cb1b93f5a7ea54f2a6bca3f0cea521433f934b0d0219b42c183df0ea21cac3c084dd0bc2311c6e98699232605bc337816d10fa142c9f894d70b62022cab5829328c20f8c11d83ed2a7a22a4a0893f314b256b4ae054d78d32142c2d8801923024e4ca59cd5d0045521651f866d0b061dec43e94fb003e1e1c3c490e10cea19fc9a5860b0d020f7c25c87510ce652cca6b81710122023ca428833299e56daa6bc3cd29ae3c4ca2d95c727fa506cb078a590d5222645f054d791a20c9c9af849709260efc77a54b3947e1dec3c390e10cda19cc2c1887d29f619d49a583df183630e4a9c94ef101620a442782c5003606bc7bc951a9f271c046a44a3f8cfe0f7c25c8751147e3e4c3c784d5188e58dca6b4f93947e19fc9a586050cda0f7c3a8872b09c613746238ff31ba657648c9816f25c62c026e9d61329dd28fe33a934b0c161a04302866d0b060f7c3a88a3f1ba60f3c7c984b309aa19cca6e94ef0f2a05b4a5995eb0456530aaebcba11b722fd2ab8c7c3173152ce192935f2a960f8c430884b23c30a4c7b04f93947e19b430285831ba619fc9a583df09721d446238ff323c20f34923816f0cde4b8ca77829707c60fb49af95d69ba728fc33a867f26961814336858307be1cac3bf84dd188e374c339816f02da4b8c14b82092b7a093446d80931f254b8e02380430c51374e3379246947f19fc51f867509721d446e984d525c6306c4059571116d374ea59867f147e4d2c2c183df09721d446238ff323c258dc8c9816f2bbe0a5c1f183ed1ba558de9a5829b2c6d52ce33f8a3f0cea4d2c33683df09721d44a5984b309aa19cc3ca92e3064e30e47b382c52a9552ce9a5858307be1d44623935f07ca0f8c0b794b2ac734d7c14d8f07046e56f251fc67f2696160c1ef87510e56138c3bf84dd188e3fcc51f95bd2c6e4f8c1f183ed115229647188fb1179e2ec4a0b8bf2ac6f4d2c3db96138cde464aadec32726be0b5251fc4dd2696160c3a88297248e05bc51f54578ef61e1c276466da8ae21f4336557ba6be0f9aa22cb7b17063a745be4e179c2e22340084d75918e35d27bcc49711361242336c66d0cd61a84a228f790f6254f2a22c66d0cd656f2336d45710fa515c3bd85830f0e13b433a867f2696182ca7d80210f1219b435083df09721d447bb9637248e0aa4acf957b046e407c19382d5288a0fb4b095637a8ae1dec2c1878709da19d49a594fb0cd60f7c60d8c3903423d9c405884f05360b1436881b5092e546ab1acb7b169a371c5c75003a0062e0ab19c66d248d58be80f9575289a38f45bd53db9106396280bd3db29a2405a761c8831d85515eb1786a128ad58c660e9280abbb2dd45fd8b8b07f25772b17c66d0b060f7c923518ba3162962b16cf67116558ae14b83eaac532e345d98bd117ce2f0c27c86a906764e0ab13c0f1157158961d98362ac471afc360801aa92f525c5cd5621977e2f345948b40ac3f10441d99618ac3b0a4c17f961b85960f8ab0cc3e305d6124a550cbad16b22f2c5b88bbd15422cfab0bc72b09b655ae9af956b00e558561908496ac272e1c6e58b84ac233bd424a560f916e206caf6560d97562eeca3c8bc8ac17))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf94339934b226a065c2bc869e92231d44a5491e10ea20cc48f9823303e62ab4a0883cd07c60fb46f08b2316ba2fdc5fd8bf312221efc3848a591dba31cc7188309060a0a3418b953d1172257c57851f3955a0b3c81586718ce20f8a611cc2301194786019873695fb104c78c94ae8ce310f4a0743318662452482b91e10ce254748734671a3c20cc43bf80330ea219c439b82292a3a452482b94b4959b0ec49dc4671a292415c5668c390f6e19c457e81c107d52bf600c801721e62bf450451e18662452482b877f00663784873816d23c21cdc11882290ce64c3c9a585550aba491c34f8a4523a706f48e951e1a0ae4524873816d0ce6155439b8aad23c201cc0cb83e8a3c30b3c1f450e7802e439a8e9c1950181452641591f2a26b19dca4751338c6e4c1284ec43d07cd415e2ad88290f61405e22b961486631d4419886a1079d3c0620488a8879f220ca034331879e0cc46f08bf3179e22745f244a3904e2c72198c33100663c042514ff38462530a780d34b123b08c439b44a38efa0cc430783cf0bee1dfc3a8865b1e022b9c5918b5d17622fcc5ba8be50e120e2419982431d663c2450c8a1f14421ab435789ef193e2614962837b016a114c48a8927123a041c2518a609e031dfc8164313963a259c1894e9f859e4d2a70cc81b1c310cc619883cf0efe1d4474f8411068a118c1e6865b11062a8c5738b2317822d745fd8bf317ca1c2440d8eb31e12286435686af1956335c51288a51152434c3e3843d08a64d441f18c1f03060a0c4df8603242e1e9a74fc3cf0efe1d446f08a5595462b9c5918b5d17f62fcc5ba8be507120ccc1218eb31e12286451086ad0d5e335c4c28a1d114a0dec3e387c914a938b62ab801a8cdb01c492e462396aa3acc5f04331879e0cc43be87511bc22f045d88bf3179e4f84abe4331879e1df43bf80330ea2015c19887370cda08a470b86232b99385e3398579083633661f283e905ea0a92311c16f031619bc0b6807303e215fc66c8623096e022c04695c899b34b8c25b862702920d7c0a7466d8e6e3d7c3368aad261928fe4c88bf48cdb1cdc556847f07c610f4297ce7d281d11fe167843a87bf05bc61643cf87be21fc3bf80330cee4d7c33d80730e6e089c1188aad24f60fa422b816f0cde55a41e784b687bf1d44019877f0cee19ec1988072879f141c13443318e6e089c1188aad059e0fa41f1816f0cde06e41988fb117f50cc622f94fb011612dc27795d926123c0418bcb0917e50aa61d98ab884d3006c0b6867280670cc41348d750cda28fc2c1803309da13ac3c69457086a19cc33c8685003e0aa40b880912b76385a154c26906623a7c5114269947e00cc21a858309d619b419886730d0a007c276852f079e12e43a8826929ba05c404882a92b7644d2154ca3f006610d42c184eb0cda0cc4339801f0d0a09a40b8808f079e13b429794dd14460aa461c82c52c590aa6275802109721d447f782a929a24f6c00891a910c6082ca024269947e00cc21a858309d619b41988673144651b41e783df083e53bc0b6847f0f221a642d8801b062e09a223fca3f006610d42c184eb0cda0cc4339816d1446107ca3683cf07be11fc45946bb95ce2c8c5ae840f17d911fe42586ba8663336451f8583006613b4198878d28ae13ac00f852f28da10d4336875122ca19cc33d8171012206bcadd86ff11a65434a0895a908fd336651f858300660cc4a2b84eb28da10d41e7866d07be12e43a891650ce619ec0b6807329de1a642d8801b05261a64a2f8fef2266504450c8a350e9208ec17f830129ee20f45f5486584564f5a198c583147e00cc275866d22ca19ec21a8673003e13b4297946d079e12e4198817129ba02440d786ff10ca3d9cadd48658ea23fbca7a875111aa5412198c3310b0628fc01984350cda459433d807329de12e43a8901727c50f165cf840316e90cc62c18a3f006610d4275866d22ca19ec03994ef0ce605b4276852f28da0f3c1ef87510c520cc4a3787910d3216c400d8885062e09a420c935f18010cc633980a500421d44982878b0496537c432884b1aa204c4789902a8067336433c8a3f0066566c26b866d078a1a14259867324ae21f42c194571aea1e0c00f8171011e0cc401081af0122288c39595bb05520b548d480f300ae224c0a495a7238933662c1866d147e00ccacd84b309ae0f14a2b887d0f06007c1ef87510ce6062c0b880730d3e02440d795bb19b2234c2ee889f092a0b2c24c4cd9aa1a38b4a088a591c62525c74b92549113224c44685dc878b21fc2c1872b0066566c01084b309ae2224511801f0d0a19b433981710122023c7f981af24ae19e42588a3f29ba196466c80f307893fce6bb8cbb0f2e56ec19191d2878b1d441e2877f2ac90f1602b83c499b346a4ae54c1b96a22f2c580c24328492226019959b096619b4339801f031605c40488a3f09ae12c43958751111256ec580858303161a7c92b86290c6e494ca088c1b294a22e422694529837504445c844d28ba2e2a444c0332b3612cc3368673003e062c0b881af147e160c03984d70962008439583df0ea21dfc4448cd9183630e4405884f058a125c4418e59ab0e2e2a444c673031605c40d7808f0122160c34f807309720aa44198ff32a0a2354193849905aa0e149bf88891cb13fce2c1818b0d3e01cc92b86290de6) (ReplayFast.packedGroup 6 0x85c380899112e638c491e89a106b65384261833901aa55628e9cb9f14fa36c21ebcde1066200cc3ca83d723a62e2ca018f7aab53209427e8746a80719d435093e10c5a566c306934b01ca4b8c14c822520ee0824415824ca3a719f4a82843d117619f433a91d32c2e202cad643d79bc22fec1988bed16ba1e543a88bc107ae56a4b158b8b2806144441a8d3122e61c045f295d916462b9c55188b71176209ca8e8a5914ba3ae450389c8a80737841988bed16ba2fec5e087950e020f5cad48be522e658ac5c587512bb22c8c5738aa30d5a1abc22695df0aaa500c3d855dfa19a577a8b9cb050fae45cab15c4112c3a541461683e30aaa57340b6829f20ae006ab0ed0572c29585e35093e12b36584cb0a9505185a1554ae6561588ae116487356139052173c2828ed4ab5356a45c594dd2807202c61543d796ba2e7c1eb94032bd73ed45c55403ab52395ca8280710aaa175472288db280556a633b95a8ab734a0c52243d797f600cc35095b90aaa19dc9f0959b0ce6054cae68b8b08820fcc6748e9714a6202c4c387b505060f5aae6d24f02de2912adccbfb2b922f0438087512b9a2f9435686af2bb256e4af0d5051eb22c8c5738aa3104e577e60f8c3f02ee1a7aaecc7d522e652a2ae6d5a92b71572e4be8dc6ab932c1460e94f6ab7356545c555a9883644d414d8c3925060fa4522866f249d566e2ae8edcab0f22ec21e867d2afb4d7ca7d5579813602742395569887a53ea8e9c41b26960a6c8e987b4aacb407c5c250eb802e43aa2c6c58d0e8d272636d86d9006a2c744e485c5099615c438e551da2463faaa8bc9c90b893be69af8ef8a807500c43782eb0f695436415832108ae4bbc24b5505883653ee1f283e302ce535aa7bc7d7080a229aa7ac6ad0d5e307c9538c3ea9c3090441392baa9bb176446a913529b31f9484154d7853601ca0afc03f007a1d2a05cc93511c6057c05c4e418ea212e47208032a9a30b0c9664303a54e0c0a8fdd1fb115152a626587d50e394e1e2c99216a573283466b92b8894f165c30884a709fd430e46a909d83d6354281cc33313dd40ae41290389117335c44c47fb8a06011a394c071270d14be40d8b86866314bc33894a906621ca43f387371bc22fdc408927b1716396465b925d203d1ca619890c2884330ac5c443318a5e1d4419887e719be1fec394816708424934677838511151086297833119be10840b394a90fce1eec3a8902b0f0a50444418bf717622fcc38494df14ae2f942e0883b146a28943d288b905064272815c52f0662337c21081670fce1d448158bf307ca52f621e90d2a95314bc33887f12952497439b54b58d522e4aa54c52f0cf21fc41988d770efe1d44a8b549d8aba47cc88ac673031646e2297cde1222a2fdc408852f2acd525e3238c10a91f1ca43f48c42a8e7039c1b55463872e2d6c3df8b58a51b4a342cb8a371c622c22a2ec7bb28a5515e1c68b64a29b0e345b35115a29a1f7c3be877f0a5e19c43a891150e6e082c1188229054615542ae80731bc22d745d88b8b148a059407080c101ee21fc19d824302162d0c02483951a0d4456297914d0fbe1dfc3a88de1222a2feaa02c8ef13a2501288acb7517160cd41fc844d28a62d741c49114a8a7262c1e988b9287b0a0c73f540d87f20cd41e95407889a48828dbc70d236d501628f85210ade171a9f1c6b91181453629790c2a103159c039502d937e440a7d8c397169119c639380328a5f0cc43948671237238741988671237205dc3f5852f0f761d447d88785205a2a8c5738b2317ee2fec5ae8811226a229445b8be514b61abc753911121013ec63dd87511bc22fdc5fd8bb1102244d44528be514b617048a64db5917622dc408933a8ce319c429783310e521c9c3a88fb10f0a4f8c6da94dea7c7295420882c71cfa4a0c21e845908ae0934a5794b71846006a6daca5500e236d49c34fb18ce214bc3a887971dbe5382445c43d1116503a73ec4130fdd19c629783310ce229562c388048ce329541988413058e37843384a558a5e1d44a0888b91cfa57fa297c3310e521d443ef877f0fea1fcc400885510b214bc9af8e1d032244d424d8385110a2952297c7510a5e530c92680e7079514be2978fb12bfd0f3e3a883cea7b713e46d2874b0bc65212987c5e30259406e5d984f917a124463849316866300cc19889110e6e497480d930f1ba7288ca218dd2a61f1dfc4258aad0f65244619880330e6e244493dc22d144524466f0833100661cdc92e927b0f2e2ab433c8a23059e089c6be928311be29145568233059e4a0c611891108b2115c00d527b866200cc39b925d1aee1dfc3a8927b17e62d745cf8b75225e4c361218eb3066631a48f8527b8efe0cc4019873724ba35dc3a88fb0a4bb08c451151d38cde0fa2488c233059e194a198c0330662244493d8de124ba474a93dd24f0542385c2aa855b0f66089c039883102ce5144ae951d3a3e6474c522525d834219acadd51d382de31cc339944328a215542ad807323a6005a8f9c55d096e1ec42d695ba9c2f493c15082090ab61ecc17d883092230cc4a9f891100661cdc114823106621d446f08bf717f62fcc3df8bfb23e6291470b866f114a12dc52c84ef24af38c418b51f382de385a76ec503096d244648887850662378476e913529393b764888033045a1cda639c16f2326)) (q (ReplayFast.packedGroup 6 0x209c21e830327420f7c5cf44a384220f621e3c329075e23549bf8492839f0cc41eb878b0ea2196c6f08ae716462fb45d88bfb0e02073c5f987c310360f1c5e084a316ea25345c595dd25ae131c25e8a5914b638c451483170f4622e42cb902d0a9125365f98a4510361c045d88b2315ce2a8c1e6888b14320c5c6ef88b90b2e0b940d68081163a25944a64a458f8a30748bc494d8f8607ec9ab87a50816289c4828eb91bb5128e40d88b9269601c41158cc52bfd0f1e5f98bed17f61f0c76341cf9bc22fec1988bed0e020f5c4a681cf078e4d2c5c58b750fca51245298987089a30aca1e940c878f2dd45fd86a10f164d2c3f2832500665564ae683ed08260b3c1998b9f2bfe51f44c8947b12e625fc4d0861306aa48ac5e780c30476479c1e341cf929a4d2c6f083d7129a30dc5c58bfb06622fb4380878b17622c8c5738aa30ea20aac03687e5064a19d4115803317ca4f8435686af27522d0c89d8a5914ba3ae47188a071bb6384425181cf18561b8440585b300e20cc483b949329622912251c9051fd6128a89dd1bd16462b9c551951c986f212c9a5494d9bc22fec1988bed0e020f5c3c58bb10ea22f042648c37129a2dd489d91790fae566289dcaa315ce2c8c5c583350e0242ec52c8eb913be26846ed8c870bd2179c10888e91212035484550bb9ce22e2a4a6cde1186e2e2c5e08bfb07ae1e2c5d8833117da2c8c5738aa304a21d4432d8345129a2f94b098de10cb61d441eb825106622a8c5738b2317da1e2c5d88bfb178230dc5c58345129a2f9485d9134929b132438095d91d8e1f5ca8e8a5914a63ae44ef8e31130e253285dcde1186e2fec33682ab068a2e2c1eb878b17620cc45f68bc109921c045918ae7154609443a8865b227629645298eb913be38c44c38ddb129b321c2fd894d0bce07d40fb92bb116a166c9b981a7217544ee115832500da4d4c5c54c379bc22f045fd83d70f162ec41988bed16462b9c55186a10ea244ec5ba8c3717ca5784b09c7e522695786af09134986f132438086ad0d5e576476396130fae296475c89df186d584e3809179143a241458e88272c262864b15d2bb05ca22e2b09c4c9141a32ac61b55e1aab22dd41eb878b17620cc45f684c90e022c8c5738aa30ea20aac19295cd08262e7c6d08a591d72277c6ed8c369ba3180c2fd80d51ba144ee6f08bc117f60f5c3c58bb106622fb489d87bb1d8d44ee1eb878b1bc22ec41988bed17822fec38087512bb23b1c3eb913a90971f94425551d8d5a1abc891951d120a128e25188b8ab9b0a6c9419613148944ee350955922762f9435686af2bc21554ae68672a6a738946749353173d587620c952287f71f5c1fd88a6a17721e42f4894d03ea07dc95d88b5104e0f6c1e9890b02fa42ea9cac0212729585646a8cc6a6a70ebc46a8cc72bbe0dac9a980f09c23157425b8e111f19584e10f829905a957ae0258522a6a7078c37c93532895577e1dd81eb093556e62ae8aaea5b3037496c55ad8aaa493aac3c5552ad3065403952ff98e64bfc00b55598aba415c8a48268aa4b361c039540382ce19ca9e6d23d0aaa1eda91ed3cd00e544ee89a884b88320c9414d822b05a90f5e42583d70fc25392425cde117f60cc45ae8bed0ea248f46f083d7106a1f9479d934b06621e545f68b5d17f6212c0bb87bb0e022c8c5738aa30a221d445e0913517ca2294aec917314b2297461f8e31140e272ca708d312b59067e0cf86dc909705dc3dd870116462b9c551875126962f0489a8be50d5a1abc45295d922e6296461f8e3129c2307a35dcd77173d0f5e1eb8d771bc2537c1eb867f07ae35dc6f083310f2a0f5ca018b9f2bd637841eb83310f2a1a0c4258b75079a500c4518511106a19e45f28b5d17da2e7c5e08b23154657fc35d8243066620dc91584cb104a25f44c18d0f140e0ffc89d484ba35222cc511884b053641dc61c95b8a80719fc5f68bc11aee19e49f080332b362f9435786ad0d522d745918ae70a221d445cf940317161c041218dc7106e0cec4be8981104e27bc63389150bce345c4d684fea807288c20f829b25062914783907707d205b403543d79bc22d741988bed0ea22fec1eb923d97e6222c8e9ca191d654116a928d6e87af37841988b5d17da1e541eb8b75042e41148e9923d28062e2caac901ea80748f419887951bc20f5c5ae8bed16ea085c82291d32b0d48f61988de107ae48f29d0cf9f274229128e9c67d17f600cc3508675203e4f845c5961323a64d7cb0a8f072c55474e8e98b74a08b37841eb8b7517f60cc40198bed0e022d745918ae715461e5428888350ea22f0482294032ad22f9480f95d922e62e2cb0e95df13be356471894e1225e58ac5e785e31f121864865917d117606a4705562bab362914b0bc16f18e633841f586c9053e005aaefca0314b2287469888b700c630fc41389d12b5b307c2e280350db955a61eb83310f2a378482294032ab322ecaac844d1715556633b94dda6be55a445d54038662378491ecb5d28062fb2822cbc117f600cc5f6870116ba1d4435094dd17ca407c9f095d90d5a1abc5c5959b2c264114b0a8c73148a44be9278f070aaa4d7a822cb75042e2c8c5738aa3173e0f148978991247a3ae44b9904506b553765ae8bed0cee500ca6e9135101620a4ab396152c71500e5ba821717f6474e1e291d2a47b) (ReplayFast.packedGroup 6 0x59d611682d4ace738c43a656718bfa06ae06a81aaacdf262c1ea53a586760fcc947843f274941c68388bceacdb16a42b0566b973a371c5ad5669901a2f32714cacb160e38a45da45578122007c2ab81710ce5599e167818900e559963808b6eacc72e741f78b72acc316b42d484b70119597e3f59134a22b19b42ae9115272959768db89089f071c247c1565b8ab62abab2cc55b15a110de62282c5086d595e0d981bd029d538e1d794e2acab508ca724c518aaa3142b29c323092137ae5c68bc31bd62f42b28cbc317a236b45bb564f8e12590e27c963b9b8e31a498b54c7835e0614a634dbfa90a36faacdc7b3014e1cdaab3ca230ff248faaa5cf3b20ad37ae2f18deaa87b1c044548a591d7252a4529898713be13246438ec70bf6180c3eb88790bce0f541e9817b03ee50f2882c3f319ae262494783d30f764412a72c33b13dd495e25e8b02a3f3006400d8a30a0bb2eac769cbbb2bf22f226bccba3174a2d942f191f8990b2dfc5bd941d1b4930ee5da8f931745286e5ab8dc717311e461dd8498866353b4453431780da4d2a16cc10b0085073e5cb8ce9170506ae0668c3282530cc40948de117d904a63a88331039e1e443c7851129ca37845fb963b16ea41745a1959b0356590c5f28bf30f7a20441288129173e288c16382cd115a22c445c843d2a960f9cab341ab839e37845fb959b20ba2d0cb1d8b7529ca0cc43c785110f221d4433c8be503562fcc33f868314462f0465d832301a63c243548bf30f7a1c045918aa30d5a1abc16c83170e3e282c646934f1da10c5e2f38bf310222b9c551820b04220b548588283135631e427f9257144d0b665f987bd10221c045918ae7154630ec2fe84c313b632344a588b9062e3b4419b83391af106ae6f087510662073c3c7879104a2539482e8bf72c762dd4acd867917ca2fcc3de8b430a222e7c094c1d3073a20445918ae70cfe2f040698a1b125a280450c8a35025204bc36d8ed1107a3efc0d5804f05b23b4a50dc39d141a32ac6878a1b190a36ac8658c3310f21002b26c701190a30cc38e564b8d1e1fb2b24d1670bbe168c3d8564585364a0aa6fc68326b622ca82ed4e50662073c3c894df077637845fb88112b362fcc82e90d3185610f45c584172c7b288c4568323092541760e78de117ee566c5f983310f221e3ca7294df0cf20eec3418a2319760c8c82e80330f7a01443a8863b1dda082c16a8277040f0bcc103824eab373784acd81cf29ca19e49f095cd9ab62fdaacdd4e52c8e0cc40e7878f1bc21e44a7294df0066566c5fb88110d06288c65d83232b9a559a82ed3e120b9537e6f094df29ca073c6f08bf7173e5914b2488112c795926341935aac8b073ca72964311be5914b23c6850fd9591645994e4ac8719e4a7256418d5226e2776c701102232145058a0d191a28d43a38eed107558fe22083ef066a514ab1dd4e50662073c3c8963b1bc2537c0e794e5264219e446f563d9d2e2e2ab1dc3af084e548c51156398c9a0ed407381e7180958de1158072a8f703aca4b947b26950d2e1a58720ac5b548c03956179cca2f8a9dbd3a9276e33729d1c249274557865288276abbb0a8410455ad97f22e846b48b8cab3306340c78364a9cb0cc43a881cf2a5552c65e68e6517a1525620b84572a960f92a49c0b101b151ee9998032a87b24149d9d03d2766238a9d0c7e32b594dce11a820527994d4e1998701042e0e2475986bb14314bbe17a83e4a3f30cd44a55181858a311289dc32110564bba83bc2d11885411e510902d930a0e02538c33b14e1384641587b2931b31c45054863803646023edd35f08ae125a35dca0d1a1e411c4f743d7803a03c2147c3af045609da0e7c1cf29ca073c1478de107ae1f6c35d43d787ae378414781cf10c61aee5c58fb50d75218e7088a228fb71f84511866b29dd0a3e0e78de1051e19e49f0428f866237845f681cf07ae1a845118e11171630ac3508a230cfe2f043c58bb10cf22f9435786ad05561a0c38084c916462b9c55187e10f32228c12888350ea2202c45a882720ee242c4778081183e24ec4918a2f12ca25b41888d77173e0a3c4c5898d1d72277c50387210e3a180c2fd87db016242c403092bf04220a560e980d6851f38445c582ab0f162ec433f8bc109922b9c55187990ea2196c14a8b75066a0fbc43183d313320a3c00483ef292a11c40e8815c90c728344f791f90e410a567088b8b0cb646a46a6822b1aee218c5cf8283052a0cec1ed83d302a60fc4670867302ba439c2ae80a90111384619287e12ab2107cae64cc596fe0cd45b443cf97060cd45b64303974a1aa45d441cf839e0c0c1e74c379e122eb2181cde106062e2c0e78f7a8607378418181cf116e22ec405843d186e05bc8c9934a986f4e843f2934a937b35647188d17095a31b430f494d9c062eaa25ec09f01322c2c27c852086071e640e7833107ae1e2c3a8865b1bc22a8c5738b2317da2ec45fd8bc11a620c0c5ba83df13d222dc45d880b1f2210f45e08bfb17623b1cafc87bb179e585c9d043df89921c045068cd7190e52a48bc8a1d0422241448489bd207a15344f7833911d213cc257430397823e445fd878b17620c0c4f488b71176202c21e95050fc64e84afc9617179d0c0e3a8878b17621c0469884c9141a335c64394a90e3a0af43dd8b2315ce2a8c45b88bb1016))) (q (q (ReplayFast.packedGroup 6 0x25bc4d88d6f04c20fd46d985210ae249fa8ddcb5f171a35e4a85959d168940b65398be691cf04a43bd802b17de1c043c38bb3171a1e243a88bc311ce19dc43e8bd10bc640b4b4f9642a05b2ddca7e83352d45239e094878710fa58a2015c1290ef600ac33a887d11ce40b49ec948aa05b1e243bd8787205a42e65bf9047a3762e0a816c057203e2af44cb902d2a39265e5e38b5117262cdc85c89971b8d40b622684f9205a2d2c5958b5506762bb4955502d89f21134380967b067658ec1ca92ab172d2af607583b90c922af2473c1290f0e00ac43e86750f121dec4738bab170a2d5c5ef8bc909f2407c6bc8b3d089a5672473c1290f0e00ac43e867511ce2ea45bd8a731749239e380812908c600ac33a87890ef620d43a8902d14f62bec5bf8b49157e2e0ca6484f90d52209c8238b6124ca239c5978649251654061c4931723bb389c50c48e78d5213e43808049074203fc5058a5312a6376c5828a1d11ce0992823c4f9169235e45979317195e3e62816c12911a200ac33a87890ea2407c6bc902d178e2d445458b37089a3a041ca84c7244225f44c08a0d19ae319c58291232d3540b68168a7316a940b627c8701205a1134121931702020e54823502d94e62cea6bcc0eb2b690f7e19a91dc805704a4a80802b10fa1dec1ef8b850ef62eec5e485e30f0e2eac27c878916ae113419d824315022cf4abf8b991b8e22e44be880b22092a066e08101072a40b44f843df82521e1ca80802b10fa1dec3c487510e020f7c5408d7916fa50745bd92652d0313244ee4d798e021e243c39681169a2e3c6bc8b6512de2ad2b40c78922a253b438094710bc64a2c4d08a592b1151c65a88b9316d20e6c19a8e2ea2a32d3c5b38b9114fa2ad2540d501025200ac1ef87010f0e21f43c480570ea22a045bf8b4916fa50745bd8b79048604b427c84c9235e1d2c59780f714320ee4327814d19564542540c1290f125404015878710fa0f7c380875115022e8c5d296350bc653944be4a818e022a045a88b0b159e2ed45c984c9067658ec6e3947109e625f43ea8a0d19ae00bc64392a704292a062268701119e13e4b40968d1172202c54096a716560cec8ed56a993aa274ab53c4c909f21c04740967bac762cc2540c3b92cf619ec21b43df8e0204a43c3887d0cee1e643c487510cb62a0453d8afb16fe2d245be941d157e2dec27c90c52d3e2d841ef96a594324c5ab4fc3b326fe34aa540c70102521e1c43e86770f121d44b508a811af22d945298e709503233c3c48751251655fcb4f87010f121d44a9684c90bc65a944a58a8113b633ac5a3552d969e52145b396092a5a2cd2abfc8cf0f0e1e2402b83bf03d6193c0a786ff24c606f4abf4a8189922a0459089b2ad4b2cb45958335042e5a8e4a58a0b190d5a8638088cf00ae0ecc9bf96892d422ccc5a68ba3174a04042f1833b0486469c97b56a1acf65a7e5a88bb5166e5a762648e80ad1307ac327814f24c606f424a567b8e0213e4b3d87c10bc65a3c98b8a2118ce2614b448f7aacf71c04695967b169d34ae264836506c6030c1058d2aad33080c022569397324f647da402b82521e1cb49951b02be1c043c4875100565474a0394d2ad1b178cb40551d971e0c0c7da5407a7b60fcc2208d1315162c2c567943d17694f6e5c8968d172500ae09487872d26546c0af84630055057e5bf8b7d16f65a345c1402b8f0e00ac1818f7a80571c043c4875129a6057ca8e802b14b225fc6ac93db16a20e54a03402b8f121c04a698751005554763c4870129a61e1c3a88a19143e283466b94e5193e281c6a98ddb0f82495c024951cad2f1aa47cc551da2460fecb4c803f2d2d534e5aa8bc7177213e42f1967a82bf1e1c38087890ea2534c52c8a5d1d72386c6ac8e31140e354c6ed925702be480c9ed8b51176a5384582844d21b60ff4a1e54d38f121d44a8e8a1900554f6e35493da8057448c1fd8701114a1f54b4d802d00562a2ca698a86aa3b1e1c38087890ea228346a98ddb22460feca8e969a8f831f045a8569ba4065a6c5398b50ad371c040af94e1262e13e427b8b0b188154768918a1f193e281c92b920311da25040ea86db0d522b3ca8e5699a2460fec290851f013e13245659697aa3a43e2b49c1290ef61e1c54b8adb17562c5c5c28bdf2a364f6476989e91ab2335c5018ec921f1546e43e8128aa035404094951b291221f49fb950ea573352495c8a18aa3704a4a80887d2a362e1c5e58a7317c1546e09487872a0221f4b4a881b2d26546ab4ac303186d5a4e40d875102521dec3c495012d2621f4a64881b203e0ecc95c8a191f26306ab49d5ab17095a4644c8c1d1ef93a06024844d072a3a02b46c6a90dc55a2e7a18deead0f2964453541589925052822cb7d177a2eec5a78b670f864112a80c1290f121dec3c3875110fa19d4936d26d174a2f445e58bb517925a142648f811416323460d526d9fde5a34b43926d2a16352450c8c67141a5404b4785e309925a2c4a4568f889a2df2b46cfef2d0e22e2936cb4d175a2e8c5bd85e324da3acab45c33b17095a265be948506760e0c3098948ad0f3d0cb41852f1036178c27c967b16b15a1640d8bcaad07206c5d65643971a2ecc5af964317415a065c88ba32c862d3ab3fc2c9059e125ab3ec38916e959ee19d9679a1924c5a79ecf3d0ce559de080839506fd) (ReplayFast.packedGroup 6 0x466ca1c867910fa1f02a1cc317118e4f961d99370a3373fbc5c4941110fa466a7abcbbd17963e245f04a6996fe2e0c4db8b8687bf04a401583172a364c8498f88c507be1f063e0929d16f11f063e0929d172d1f066b48b931c9211347ab43df97122fac38095ca862f230c6a68a2282871f045a68b5125722d62015d51b0252050c3c1831700560f7c33a943887bf04a40a18783062e00ac07d83170252050c3c1878100ae00ac53483df26664aceaba8811256637f49b1c83716f10f7e3a883df26c637f45bd8811291d4d8ead28b60a667234c32781eb077e17740489262a5731c248dd43df87be2dca959c55716c10f7e5c48bcd177e2d6c1ef8b40a37743246a44a69a03e55d4a508b830d5251120a1c12910fa050c0158a6917f22f446ae867517cd29a60159441028619d48dd96a28b8f333455a4143825221f409485c70f1a00ac534867702854346a588e6527ca2ebc9f492b2828713b40a1476b971a2a9c5758b2717f22fbc5e18b5f17a253f491983350e02178c7e5887b129628644bc8a0b29c256a4868876b1fd6241446086b91639380673296a28b8f0c5c0158ece8aaf2044ac04143862e00ac09487510286517c94585570f1a21f42e38e009ddb2f345df8beb255a2eba2e3cfef24e2508ca088e652a6d155e18b802b295604a211bcbef17662f4491995aa82870c5c01581290ea208dc3c6887d0b8e0ef411b8eed0ea200ac18b81290f1a21f42e3867b0aae050a6d4c2f9049d171e2e388d90e0248cc732933b1b5148ce4088bf891b320445f545c7a46630aca20421f812254a20a1c67b02521e3443e91350056234c19181430ab619bc44481e303d648a408a80f5018256c410f952e828719ec33b91350ce6171c0a182d311b148ce5f78bc3176656ac5e8513191a6124a776c1290f1a00ac43e8a689c032fe45f78bc317662f4440895aa9b535104ac48a591d7236a419a89a11a0a508a6d4cda916dd311eb288b44988b161c4044a69aa022fbc0348bc2846f04a444a823691b35314898817088432fbca7e8eec846f00ac3c983170252511c89a88d911a6108411b8a5105a20b2416787b32a42124c2d482fd29812366aba80fb1cca48ca210c67b226a04a401588d310fa108446c8a6923e60b34169849291b304a44698677226a00ac3c9864b2b62171c2ad850f188a236416682d30935236646988d90632514424c4c4583d61be49b148d991a61e4ca608add24521ecc0f182c50935171e3398ad102d6050c16682d309260bf42304143ab761edc9e282c50285108614c8209049a0bb417d82f9188a124a18bc1290b8e0c5c33a802b10fa380421083b32b41108618b86710b8e1ca49a54317825210841db878d0b8e00ac3a883170cea21f47f795e92baa4fc4a089695257252c218bc129076e1e3401583172a1200cc26c88090c164cca18bc1290f1a21f41db802b062e155c62395b104424da433e934b26fe310ca97952111b210da623c0e5188e4d2a2abcab10aae1432919d597170910862e3812900561e4cacd87ff00660c5c33a94970cfa4d2c21083b326fe22341b182c90926126c0d981ee884348cca0895b31cca1082acdc02b0f2604a4acd803309be202416888951885566e015951b02521e4c3228675292e1834029867d2696039444a959b06c6310c162964923e61edc29b855b0a1d566e168822523e656c2a64c4f90bc652fe1218a80a93b2d548c88b96a9030064a4045c7825221f42e353eda6fe566424a446b88d61d1a2e3c1290b8e19c401593ed297e4fc29f6d49d0252171c3c187810ce200ac3a893ed297f22543949134a7db4fb4a0895d50e120c0ca64927529a54fb65e6942327e64fb2a4ec1290b8e00ac43e8e00a91f2dfca0e8b49165e13e41218dc1195e1d32700c1290f061e0402b8671112a224ca4e8729291e1cdc11482a30ab615547008073011e022cacc80e102ca498c08a80c086070c0c45b4e019062566a6d9cdb31711171e094887d2b3a171c5e18bd10bc62fbc0158bf9171a04a43a888112b562ecc3c68b5f1c0252fc5fa55ab89923e4c5908a189c0300ac094967b2b65171e01585c7288256ac2e3802b02521d44700878d1cca4f945d784c925c1380601594410b8e3fbcace81292d1a234c1d98677226a4dfc036959f06c60b24249849b278a07ac0f180f1287e007c70045c78b8e00acb51cbeb102254da972cb851d2e2e62617cb89179a508c9f48b411b8259544f445c782525a8c3c687012b3a1b540158751288239945e68ae3163e2efca118baf27d213248629655067627a450c914f0a3a3e4c97287d50b8e209c617532da65a2292b51c1292b3a00acb3d94412d371c04b46ce652b9559ee46983b30cee44d49bf8363044a0b0c16882c918721ecc3db8493093656c417e855b03c6005a034cbe717a2178c5fc8bb309f21704034559dab3a00ac9f8519b96b659548cd51f9802e47e2ae5cb5b2caa572c5ce55b582ee01caacec02b25574aaca205501aa022eac5f58bbb17be4f6474e8bc8aa0352c49f28e65175e4fcc37152aba37649fe9ec8f7aa37739946d9d3f31ef5239e8a789a128b900ae09487890ef61e1c3a8802b171a2a9c5758b2717662fbc5af870111ce19d443e8be727ee2f4427c91bb16ee53f419a8a0f0bda17bc6d98b450c9254026d9c4f900920e8407f8a0b12a6)) (q (ReplayFast.packedGroup 6 0x2eac5ab85e3089a13e4a5f54fd805606bc46788a10c9e192c02a86fb0c6a1b546b394fd2a025424a83928b0cee5a82a84cd892d3a2d4237dc32904fe0a04101824f05f60be443886fb0931541e38085e310f6274c4c289d5089a040461583830e8a1872a80c33b219153f602a8a87160e2cd45d18bb52d1e0cec27c8757020253141c1823b197a5212a62c70112fa26044f78c670bda17bcad48d171d7e3192864c70116662cdc2f1845da1923f9a1a0c1af0056233c450864f0c6a192c36a949f06822e646c58b3d175610fc1c885e302020cec27c845c868306bc01588cf114218d4327949f119e228432786350c961c043788341067653f41c894c4a9fb0ceca7e94c597262e3c2f194c4a9fb33a474b8a5f101623e443883011f410d065988a6f15662bbc1a08b36a9570e1c1c58b30a93f2e4459a9541176a0cec1c88c5b12fa335c674549d8416321a90eca5f11f2487299ad49d17c5361e339866d0af24cd46c3869ea8d71d745d552ab97ce585c5ef41af835e21f495593f0a88b48cc45b52ab835e4aaa773c9a11321375e4c8897f1bad0e761ce8ee6a87f0cec4f7897d1d090d062f1870119d23a5c7da8a59104a209c35c89df134224542fd8341068642ba9edc18706ca0d9ca359666a5fb0b3c03951cf971a4fdc7da8ba0a1eb0fcc6748ac91d99400e6b88b909fcf178c380894918ba13243ab8f930a3a1c7440592fc932f10f46894187817a061c07841af932e234432d81af17ce2b5c5898bdf17722e0c5cb9003039e1c041f984411d2e166c52c8a53104e261c19d83d51342069c2f1891a835f21f40d74f8b8eb24a0279ec87918c20d92137ce0b0c3106be4cb88d1035e52ac87a91ce835f265c4688f8b295606bc1dc83c1203d06be4cb88d10cda00ac8b281af203e4f6c02891ad0a76173c433850f0502008411c41af8cda4cd4015836506c6065434f85870af215fc79e8673287e024404781af014e053c3db883310da09bc1954f8ba9fa52aa519cfe7066a28cc7c54fe79fce2da2a03d51d2d261d5ca0351cfa7722df2816cba12a0e527a7c5cbd127ee2e848e78b449467562452c89a10bc63e2c5c94997805628cc816887d217251144cb8be716aa2e5cac981ce932f407c1dc8996a9fb4ee49ed865121e940b6450887d205a42e4a22d4fd17ce2f7ca228bb8a9fb4ee49ed8f2721eb43d45e893f7168a55145d050f5889a534c7da8ce90d52297c59b88f9072243d2a69ca731725531e38094c58992525a9edd3b9067611349ed8bef0e0258a29edd51d2d261c0426493db0eae525c1f985e315162c2c567943ca9832e5c6dc8be0a05b40b45f38bdf17722e0ca22cbc7039e1c042f19444a05b40b4328899729572dfca47cd7116f1265e9dc8997154e2bac5938bef16be2f449fb8ba10e02542c19d838f2201511619d91c0932f11346898996a7732ed47f28b90a05b40b40afc15f170940b69dc902d17a14ee6b498d67280e54728cdd59128a528ce519838507660ef41df887d23354b365ef8bb916da2d545f0926d8eb24d4a519c02b14660ca481fd037259a1a7a81bc587206d28ce015887d14663fbc9dc928b207e49b46b393d92c194ee60158a331fb21a7c2c385790afe19cc434887305e220cc048943f02e200741544a33805628cc19483bd24fe4b360cb8191093549fe79d869f206f15fc4394a3390fa28ca717c3f91c5d28ce0158a33206e40fc1c283bf23374a2c8cd901f283a2d849328cb3165d40fe45086512516466c80f941d16922d84932903f165d466e80f8b7ca06f28cc0158057206e0efca6550378cda228432a90370d3e552c9e88579105619cc79e94c71e46051a81bc1e5032e065424a849b028e4f1419094d4946700ac33683b310fa22848b28a330ca2014c7ec8f3b0d3e552c9ca85d50a1e14e27ecc4251b0d28ce43e83b30cda19549dc806f0fc615e462882a30f6e202c00e92cd2b1e0fb451990371fb2449e6b38bab0eca2d5a81bcbdf17062ea438094d29fb33f646f7844d16fd3f666f78b7f17a22a2c5858acf179250f45d24d7da7ee544a519cc2b16f900ae015867f060528465b38b6f16d24ab45b245c796b62e245f58b73173a171cb3547c18d06288c8d482d111650c0e0158679005604a4181887d1afe1dec3c187810ea21f04aba8811203e2dfc5a48b7b17062de427c86a90b820c348938a3310811f0644683df9afa1a0c8d44303805619e4094887d07be00ac09487510f821e343c4928b1fb20c0c93f8b84860728441814fd9977e2fac38094aa8f830f7c0158129288a1e1ca4794c1263e1f0278dcb99170a2dbc5dd8bdf167a110481b4af9906a35d44638fd90f763fbca088e0e860720448cd8f1b298a0c0c26485c115f23a5c5bf4a11906a35d44638fd90f7650445088f1aa98b2ea4ad58bc694231c0418184c91c1e28445e34f1b9e362ed2a60c835203e55cc5bf89b7170552ae5e693f327d24e0aa4bce8f0bf5523e1ef802b025251143c38b8917d62dcc5ad94230e020cd44a58a0b12de35bc55a87bb1aea2e72a22c02b0cf20f7cab2901f02bd0f7e015867907be546ca2343df825200ac18b875117122fac1ef87010f1a546ca228baea88f410c5bf8d5d1705511618b833b177e5954a118bcd13d246ecafc941127e62314990519b972635745cb43df825200ac18b875107be) (ReplayFast.packedGroup 6 0x375e4c8897f13424df49154d89a0862efa6c3ce49185528fea088e9682e304840b881ae8ed71f7c39787310aee442a1cec335192a25bc4b9894b0e1228fa0b8c02b0756233c0b8928b176a2dfc5c98b6929da10fc1ce838713222cdc4bf864f24420d061e088a082e34a2c3b58a331e4602fc0b8834116f22e445988b8f16c653b4080838b126105c6467864f11420f0402b814903ce078440081710e5e007c6c64a338ce644d42bb87f50e5d1dae3ef830b0cee1cbc39884e7155a30e2353d4ab07222cb21a0d28b06822df45b0929b165d0d06a7683410bc60f3c6c4897d1a1e44f464a8b70879f2cb459f83cf13210d065b38b3502020d021d5c8cf0c96176445086ff2582079c89a8c7d10020b244394121a39e0eac6c3812116fa2e0c5bf8b7b17121aa474e412180561a9c6c381af02424cd41fac3b7267904860d783ab0d4e361c1fa8a330ed60ee40904d87805606bc1d586a72b6e35463ef872f0e6215dc118822905452aa606e83648d4f2aa41d586a725160fd46a88a9315ae2c4c5e38b9716da2f8c2f18441070e33cc9bd89909aa3534c7588c6da0862f32554c3ab035e00ac29046a797062dfcac486a914b235646424521a172407cadb830b8fbe1cbc3988577045a088c1514121805604845e68b9307e62aa499e8b50824304845ce8a7f15fe2b0c5c784f91d3a17043ae833b0d4e1aac1858a0314b21b844529123224207543e88fc08617178c4ef8d591c622684702861d0e161c340558c6d11ca1d3440a8c1e8243178c6748a5914b629744ef897f1c363a9c5038cff1c2612e439a872f045e1eecb1a966b09f217043ae92a50a42048442186e124ae0c2c8cb4ca38aee326ea9c80a70f6d0eae85c802b035e0eac64d83b9267a361c0a98ca3172e2d541f98ecd2a92371a651d0f529a5326e23b876b14662f1c5cb85e307e6113419d8d89287e25f44bf870919ae2f84a2e928e9467534c90e8ce888ef0fd45be43aba172407c1d588dd1e4e0fd43b5928b194656245198a5914be21d44ef88f91b5611da1d5c1af0056407c19886510782014479395b70fbe445482b87310a1e08b429e885110ce1ecc1d59306879f1c244d0433187ea1dac19883cf19450cc664d8a330fbe21d439784b90661328ea768b97073a2db264dca330e1254423b5cb3b16623f9459b43f5a7722ee2198cec12b1106be43e833117de2f0c5c681af00562f4465188d307ea2ecc3ab8c9b046d0fd64698bef0e022e3496e864b17f222843a9838507660ef46f58b770ed62d7c4b783f499470cc45e18b8d035e00acad68bd117de233c6178bb319370cec22ec5e30e021172617c8cf0c9622846a892c0866321f419843418676375a198c341066238045f548e791a6193c7ff43318e0206bc19888d3068200ac4738c9b11420efc7008c2e99371c043278e2e91cf06bc19888d3068200ac32588a107660ef4767433186620d0446c92e486630d04a2087010662326c1a08e6519462e74aa38baf07e60cec264875711ce4b82717ce65185d0cc619881af0c960d040158e2f2d3601447f3c6f729fa14fa717c331035e192c1a0802b11420f041dc8ece9bef25fc6c44dd987e60cd41ce4d8986760e446ec4ca39cca508a198c34129621c04651870119360d0419883b72d19328e0d7864b19360d0401588a1066200ac9ed86730dee10d429a84b50b4a143a198c5e32516268452c83310f962e745a0929b16e5326e1a0953a8c6b13bc2d98534868306bc01588cf06820e1431a8d8925ba0ecc1de83bf10fa4a2c64d8b8517922dbc59e8bab02020fe44984c9ba516326ca0e8b6116922cbc53a8b7a99371c0464d8ba516d238bc5a84c9b8e02359c2f1894b13de4324505896f136227a450c91512952328c92b914319363f9c8818b4d21222d926c4c87d035e0d0431a8385005636245c2941d16f21c046fb864f07720f046a88b6125162d24b028b7a9bef2de45bf802b165e37dc5bd864b258137de26484f9025a37045a489e9076e32ac6758b609b1306bc1a08635005636245cc843f067637dc1dc83c116de2d5c84a8dc69bef0e145e485e31bee2cf40808c5b1306275430e84f925822eaa6fbc64b0c9e2eac59e84f91bed36260d783410c6a00ac3808d89293a2e4c1f9950107720f046a894711749540619d8b9307e6233c0158b3725822e942648757073a3a045b483b716a152763808635119e00ac2f1949d07720f0494589ef12fa28646a88fe72c69354646785d91aa205148d694fd8a7a12c4a56549d870a233c01592c1293a5402960c8cf0bb21bfc0c8913503da024404792c1293f21cc43887e5106536260d783410c6a233c36a802b0c96193ca80949f172636241f98757067654241ce83b716d1527e467864b0c9e54041c2949d889a0cec8a8c5e30e0249aa31acbbb0c6a4b741d983bd077e4a2c5d18d672a5a3bda31ac87d16fa527c5dd8b7d07720f048a84341835e233c01588a10c9618d4327805506822df45c28b2f16fe50745bd870109f21d5ca4e8b790df62d24a5fc101048646baa4ec8cf1142192c5bd863516fe193c59780550eae13e438081011b8204b48d789e9169208ec506949d04f9362e2f18a75874229d21a0cd8b0681285e194827f0502080c9a3823909360b4450b4d8b805606bc46788a10c9e192c02a86fb0daa53f45dd8d8b167a)))) (q (q (q (ReplayFast.packedGroup 6 0x54265e785e328e22fec6bb8bf6a87b04849c8d391171516562f28594a4931d5ca1e502b8eb240aa483c823120d44868909248989f0ccc62755078daa07fa458c8b11ed54c6e3be931aa66310949984f938eae3e4aa3fc75f28fd4ebe1da93aeaa03179433354fd906a50426a6c8c91a9a39da9e9c68d197543e61be810502064f4a532c75914c93f767ee90f88b2b00a42ca4fd18b363f42137c09b04dd48e67ee9238a9db1da4ad5531d99fe4c72a4ac7572a5938a65438e28942f235450b52ff82de4bfa254c03f09513f9e18e949481470e8405146f38de63f9aa73d57f11cd5386a4d963c86270274189530d87364c32914c4572c313cfe00d9228916322c479f47a98f5a1ea29a2c07126894ce6121933894c31d94530513b8dde44eaa69c4572c3d53263ac94e0a78301c4ade4f1380e23c4a958c7092781404619a92b09b233644808428f86460a3aa4ec3352a294cfe2c3933ea52317649485137919a44da353c4630d4d4e1e2b59386a8fb0d14a3e531181264c4290bc56b242d494e3059252a41b12cc906549b85a60192a38c335238239c2819c3bb206551ae2f18dab0db21b8435581d48daf1f9c398426f83961b5c137545d8d564f6e0e586daa773204c60f51d78892475a9c8cb9f27c23ed27f2c81f048e5092238c31108e1328e3ef905684d7296494589a08243048433c887d04d529a63f3872f19461cc2135c12114d24c7c1358fe520862e0c5bf8b79102259029c6d3f31f693f965f18b89179a3f945ce5335845e4ffa994cb6d165a04047c452f9a8462f345a093f31bf14b863a9946aa33b08c43984a69824219e4135887d2b4e29a45c44e5f8f7a383a135c1210056230c970916102771f8446188b314460b1461c8679265221f41658f2d0a1e21ac41582cf29ce09ac7938651049a228429d813b02821edc104866f01820102135c8c30fc222cc51182c51872539c18b928b0cf24ca443e82cb1e5a143c16783ed0d0a35dc07a919d089a1edc337901f10e630e497c8385112e14ec13582090082030407b8e5f28a54be6450853105014b860908679024235dc18b88c300564b84994916110fa3c9c9668fef0ca222841c2928b25f229ec57d8b7d157e2dfc5bc86a9088e4402994c6830d0a288c68488b305964b9297ccf27203d4b8643e92e0a5cb21cc79685daa5c3048418b928b1aee00ac8ce844d062e230c80f86851446342490ec325239f39b4435519d97062dfca0e8b7926522cba8b0c6830fe223c278acf151769048643e8120a1ff31a43a6403199d200c487f50c9a1921d943ae8b5aa1932ebc3af8b4c92634454117828104fa0c7412741af851636ea090c1af024224c41d990c922c2465e33b937ea2c30d8c8a8c2312269442e5be8bb5166a5a3c5d18b4f290a040427c92f71502260443a9556a193432488590c91ffd4456114924a9fff3ffca1a50c9805606bc090893107663f64400869f2123160c3974df79a3e36b2498c121035e00ac6fb88e721222e345e18bd116ee2d141c5810112623fe2848d0912192442e6368b7ea193424401588e711a64a2c32d90f5219229ec57d8abf16c22e24597838b020202e45bd864b11420ef45a48243258a24c64f1897c817304041c588110bc61d746ad84f9126246ec35c8dc10812102c385870d13d227c405c8cab254a2412864d5a30056239c87a928b07f2410c86450f5977e5a3c68250c9a1ea2d02848c02b11ce4a2c8829091176a2dfc5b48b37089a0fe4069838b06aa25bc6188987244250ac54a81532191441647387df0616415c397864b0bb2467c758938ca12300ac473928b21222bec5be8abf283a2d845c38b2f227a034c1c58101125a25f44f4812b01fa458c962861d19422c7412184f9272143d62268c4ea12300ac47388d31926178c945909116e22cb4226913d020225f44f4837d0c3a0e1427c88a10c962d92848c3f90bc600ac47388d3089a313c59f8709227a21ec4be898f2856054c84890c98c9628ca848c8a1152a0e1481fcc571655313e069838b189d324e9458a87160e2b2c5b3968f177a3d0c59a83f912260e2c4be8d0f131244f48b08c93281a17b446081f705121adc35c8c209bef37dca1b8df718da37dc7ffcfc120862f8a7e0c6a92a6637ba767c65125f137de09081af005637dc760d28b0fbe1cbc398820b06163804758901f165e2df4a0e8b61071632ca758c8d1152a0ca429488729c0319449674df79bee2e0c5bf889d170d37de0158121203e0e76468832902e30ef481f4121835e00ac0908171171a2f0c5e88ba10bc60e746fb92331d2d37de5d08bd1119e0eac6c48bb3168a0fd40968b5e873b05c4ad68121119e05c45bb8bd1178606bc01583ab073a0c2e185876a873b2e845c683ef0bc62fd41ce8709168a590c51fc64f068105c60d7812102e237dc51f8d8796f24a745c44a3f835e04840b88df71b0e00ac0d7812102e237dc51f83f50676113474b880b102244144be966a9bef00ac46783ab1aa236241fa949b07ea11346fb8b9117262cc45c794c9169537de1fa8aed1c5e25fcaa98aed1c0237dc717c44107e6266c52c846d251e22e418087bb2339380659f8b332c9e2caa6c4c64f077222820b8c17125163624a0e8b7916c2111c6eb4d899b0e36246b48bcc9bd71cc41058db09b1336246b48b729b1336242f1928b0882) (ReplayFast.packedGroup 6 0x31b63c2933c89f708bc88a8331850209f4176824e816702cc8b0943682bf4dfc1b18231159902ce0598f7702be40b438081210d4245845bf8b8306622e120afd02d02be50dc0af8c6d0242057c3508f1a82bf0484350916116fe2e0c0af833191a20ecc3bd88a1113a37bc45d8b87101610f43ef8d5125f214a4397415f96fe2df45c1941d218a2bec53d8abf0d422e140af8787272a37bc75f8331165e209c48a8b49020237e41218759235e27a427d8e50a5f31dec46883b310d21fcc9f68800a2c345840905137a72a2d12882d68f117543d66bf931f287141ae7188c1aa08b194459e502d82421a845b0902d2073356c5b9502da03e1e241984f77ab5e0482717cd6d172d33aea3f8b4a99271a846da4477aa862cf2181ccab19ae27bc7128f3c84d71eec43540b3860604ec5e08b8b01661b0435f90e7025244dc13587010e122fb45f9830b20862fda185c8d506421f7c415886a84d704a45e786c10d7e439c35095cd0bc63f2c4f495f917620c84772880b25d102ce09d8b8b179e2f04181865b06161c043848bed17e609ac2318f7701661f9c6bb93d4861704ec5c58bc12a1209ae9c8813b86061a841a2813b0d821afc135830b264a1c043848b85170e11dc87a84af8ef6441223bcb85170e0d1487a84af20890c2e35f86c10d4238bc81c8877068a1c043848c93281e0c2c97c902d07f237f43c188e71ab65882185c34519b633ac3bd830b08ed33ae02a834517de2f245d58b3d07f257e44f48d0f20d633ac5ab540f91a6192c7ff8dfd280f0ef43c688a0a6fb07ac32792629c5f19e471752f98e02356c5f54e2f8d420d1438087091c5e560c822d48b0ef60c2ca8188ba9c5f1a8435f86c12b06192c3848345119e1e1c4508e2f04da1f7c7da8b9a84db192c4678787114217644d188730e620064164826d046538be1c2870110ee2fbc5cc8e2f12fe15369be91f0895f1f7c4d143418f120d02135c30302761afc36086a1208a2dfca0e932504d62df45bf8345095e2dec27c928b270512be7ff90f484d72df432d867916f20b5c57d8a7b157e09ac5bd84f92bf24e0c86289e9066e0ce465592a511763c2422588ef183e271c472854d097612ba135c26b21eb356c5c4426b96f22e341a289a30f7609ac61350b987862282822d161060540b6919950e9fff336c3c38f309f83178c4e98a0f13aa13e48398f3782022cca798c64b0bb22a54760c05324bd336e47381eb077e193c9ca8f30992733345e190f5176a336c5dd877b220a239c6494cdb8e26336c76088e703d60efc3278f318f12015c9314ec18e2601548858ceb8f12285e1de8a171529336e19087870c963b9454a882b2089268e46787870bb2336a41fc31f107d04ee18189a30d420d143808709027633ac5c28b87116e20445c4877b1d8133ae380813b19d61a8480a813b0e0233ac7ff4f1b9f82402a675c34519d61e1c78d4ceb9aee1a841a28ceb0ef63c6e198901e99d72fbc82e83f91e6222a2290c8fb122511de5fa83f92bcd0cc646883bd06523d3436881c11e6d04ee85c86a119d604ec350844d1a26402a09dc701068a0cc485d8fef2aca1e2409d4331868a11dc80f8789066206d42908bef280e2f7a198c3451e360cc481650399afe4c7c7f74dc990e2372443549a386061a8489b9039202a40e4a1a943d20721a844d192f9263e54fa97cc6a1068a407c0da940e93470cd42f189a3263e27bc4f492f929fa22da4d1c9a327e150f681c86a12857356c5df50398d4245845bf941d16fa38845979395190a40e44f4540f866a268ca3c8bb2a72b0efc3289226a2c31a847bd4ccd802e006c8b04ab5956a33346e341b58ca201443c68fa30da206fc0da8f169483005c00d80191481458600c8a4ca26f56bc181502da05a2f9a85dc8c30ef6458284ed0cb2c9933ae7da8b929347178ca38483f8f1221aa254c5ed09f6283a181c121060612a441f89a32b1a1c045f6870917e62f041a288d50fbe42ec4bb8cb9213a2f3c5a1926719d542ee5f98bed0fbe23545c5865b226e2fec1fc833517820d1484e8b4301a641ac1aa835916ba0e1410583290e660a04439852d00a9268e41f84a90242268c5f68a5702422e2c19a8bcf1782178c5fd894b14a642ea969c323045a40ca84ed09d0615268e41f84a902422e2c181867913453ece514894893470cd45e78bc10bc62fec1fc894b14a6268c5fb87cb1155268e5e08bcf0bc6252c4ed88d508ba2ec484e8dad168520fe25486790242268c5fd883f173d3b8e2708072907f04843848bf30e1a1c045c58ee31ad22fda2c7c59b0b1e20fa771c12117da2e2c5e78bc10bc62b9c5918aa30fbe4314b1f89df1dc6544c74b90cb1f6a209c35c8fb29dc71f7c0908b8b060612a4b1f8973178237645a18ca3066a0d1415583ff272a2d74287830b0c9a176477149a38242268c5cf527b8a7a4b4c29f49a382422fec0908b8b07de2f045e785e3066a252c52988a70f7626842209453281d12a60908bc117162f3c18183450cb65454380870917da2fcca1e846301661b5c93d901e81672f945738b2315462fec1fc870d0e161c042f188a914b2294c52e89df1ab2261c5038e132a26432c47188e911ca24f44d1893928d615bc25484cf0c3a16d40599103285554560908bc117165424a1e4d278baa349aa89c0d50bf95426a8493e11ab5)) (q (ReplayFast.packedGroup 6 0x2d444080b3062e2f441ef8bc90e0211c45a887592b9220dc1c795d9104a209c2238e931ada307ca7a8c3f14be0744203899c88e3111c5e48701176a2f1c5678b0b1516094423888a51ada296435786ad12fe22e44138915124e42bc22388790bd24d3c1c191f10722041a857c9df134217ec19f833d215d11c673287d50fae111c45c8cfb1d2635b441394f5183e020452f8c3f12da23e40e8840708e1374e26d94b92a090c5e18b8dd32642374c18b916484d309a493fd4c10d522274af6524d8d5257b282bcd711741400e19f88e8937310f44dc4e17a5561aa46da49b98d524fea134c881016602d470b826906bb0a8462893cf105200640b683e92742106a134c0b51c2e0c5ca1c888101663144801826902de415c825809126e64f5407089b911220d7444a9645065649fa4dccc5120ae02440b7937327aa0384061924d06c601c44dc4d658bc635929ffc8371741400e44080b3016a385c6288317076e212c134816f20ae02449b991f327aa4ffc061819313730fb49e8880b200638144ef8a591371415e0b7845f002e0f94a4d9056a3e705bc048937327aa0d84941846523e54f560b780c11f0e4bfa9b9c0dd02120302134c881016602d470b8c5126e609a42f1900298a320ac14f93ce84d3157405a8e17062e220405993d5012209a4350846507da106c628858310162ac4277861913d2335c4dcc8a913722e829eac01b08be552c0379504a6e7022c046808928390d760b7841b06ba15540608f870ce5412ea688235059e4a0a70bd439110202cc05a904b05424dcc70b820927aa093417c82fb1dad4f56a4d93fea6e7220405980b52872412c8b28221044a31149b951658542007420e925926d20fa40b387ed2b1e510c9b9504b910202cc05a932120964f541b183690772061c1f483e505360a7c22f91650122022441880e12a33314403953d5883610642aa91652b6205bc6228673034256ea825c88101664f5411a94d105a20b3c82553d5910202cc1db822b22ca56c462293cd23e6068436895bb08ca155420d51f382de31cc33983dd0aaa54928b2cc450aba47cca9c93d522c94c8620e93212a32546e4488362aa33546411a82d128864de2a8cc22b144554563f98ed8aa1f01bc0368804aa1308a4aee5439910202cc05a83df28721deca8482291c3a31f2a84d503212253f2a81c06d046231f2a7ec41b00e6059c66c54cd883649341b28231030e3362848c7f3212150e61ef94cd28722e5aa66c6a92c01522ea088dee87bf220405980b507be522c3bd8ca328a61f7c8a48731045208c42c19505083601cca5c845f08ca022407092fea91702d444080b328eb42eca829471887a515297cc3b9212542ee3f485552a7256ec9ea854f0ce605bcadf5093883649341b2823101ce01ca792c7811e4937ae3f4923c87bf0f7c20e8dd3115a1a0c3428a2324ba563c926816f2506226c6778293299a1cca6e9c7e724ba1cfe39b80330e6102d639f8b69172602d46e98bd11b42100c52c8973106e5a144088bcd0ef637aa6e9c73f016a2e4c44080b32176111c6e990d31795412ea7794430cde0f9a811c75d20451cfe05a8881016651c4a3a873f10162044825881b17c62f843ef8ca30e6245243d887b310c60b0c0b6919727a24be423281bf2bc51cfe44080b3016a51c4a3a90031ae22e845b18aff14fe202c2f187130d52209c40d8e4921262e6c3ef8ca328a645243d887b31916021c25c89e90332465c70986190152276c39f8e0b066e252aa3ad0bb1ba65042a38c8372a31374e3f38dd293734fdc4dc546b90ee47c2a29c77b19f150f60b383ea8a9b0ccc1c3854d139137ae3ef8dea816b50f45c980b5172e39246f7527b8f1a0144328927aa87b02d4a1cc44728a949be9378c86a1f30ccc223838721f150de5b792f316ed44ee46c8dee954f157413440b5910202cc05a88c32acd1b366b68b92816b02d4137cb6916da35c45b140b5816a2fbc3808aa6816b44ec1378b0b159e2f1c5c98bc91b421c0452c89df12fe1b341998447070e2724749837d117233ec05a8fc484df44ec2f1826f17322f7c9ec91391b422cf452c8a5d13be35645038e1320ba186436c84b90f0e194431a426f8bc620d4380826f13922e5a8bec8bb116e10f44058f9e93930ccc773426f84de2b0c57f873b9bde344c35486e30bc643143808333239226844a5873b08a6280c50589c884df1aa42f18da114b229744ef8d5922fa281c67f90cb23ae1b6413786daa86b06ac1a95403ad162ee2880c55b2806552a553cbd117862e845538aeb164e4fdc223838706664402a0ec08710c6503e6b89392a5f3023c0b686730af23d7c336869f07d2065497f91970ac2008415251978aba0a84044513b976a400e8018bb89aa3192c3c088a08dd7048436086bf0766234c3bd93ed1142354437586e922760c8424c82fd10e144ee419846125f140e6a588bc89fff0c8489d919709353f060828103184112be09086a1281e40e47bb8b6716d2048435f86c10d42336c7ff84af25162dc43848fc0a81f04845b38b691eee234c36086a116de503c5b990bf1cca53b45bb8b65263e192ca039474a81f59945b38b690bc6336c47b8b2ca7db1e1c9c8c8cf0c961764450924524bd40b61db878326793c6ea8f8b98816702cc5c593e11ef5322e6558cd71916384a728c3af2679) (ReplayFast.packedGroup 6 0x20043974a879172434c78894888bbf14f429d857d0bbd293eb358b88917f425c83788be89f71e0c1db84fa91c34a24339462396c62d2c9a98b9a88e30e1c1c78b46873b0e1c6de40f5832603d218bc2d3087505c62c284ec816b591ca6f406980d22ed405a888101660c5c5e4839d11a235dc5e8847116d23da420883b329a60d940b88bcb11c21f0c1f48ec7030e4e545d241719ed20d740b8904b149e534411a87e5187111c60348bc7016a0e746bb8bd1106a0c5c5e48701176a2b3c231833302e22d4410b875922e60e2412186bb12aa286412e92bb29923a4c4128312873b01a418b8bc9178e2ed405a888101662f34a588d81118e4c7c6ba90f5082e2be45e58b690d06288c5d282cd26a62d441de921f1e4e126c22c9200862f01a405a8881016635fc18b8f6908220ecc1148231073a1dec46894d308e23364a7e816f0fe6293c26d872e88e308c41148ca328a61f7c9c98dd323e602221cec069016a220405983171dbe2d446bf8bd1179a20443af9475179639ec8358a58862f01a45e380b51afe2f445da8463110202cc5b48317106a1dec19984712d0a0e745a883890c461d945d29395166e034c4ce83ed117210f41f183e5155a059c63e499d9ff622a239dce8f1b55188e5a8824307122f2c384968506662b3c5858c1b1e12286451086af0d5a335c4f7895b130a229450e837b0f8e1f246fa845306260972238c77b1946514c3ef899d22921cc43b59393155a545422c816d2af50c5e5e38d7f17a22b3c5858a8b179a0c5c5e587090f7e49d473d8a5914b6294c7188a291f3a3834a2a82e10d5e1ab448a89ad0666252c9a784a71a0109a6a6883e2836b401424a4069836a02d444080b308223da413480690dea188c5dc4069836a02d41d98881016610441b2806911a2534c7b48d7704d21cec5ef8be70e0211c44708be107d2206c3e18187256e26e69ca8ba888e309a45ef88810166178c05a81b51ed201a41ae817108e208d46b38ba900e25a7a39dc1b5016a2204059806904d21cea470c8e129a11cee2088f6902e2188ea68899707c511c61d9841106ca3da49ca818707d205c4a68426b8e021d5c69541b58e7602d40348d7704d2220405983cd28063fbc2f181b516da2a4c5898bdf17c22f9c40d87c306664adc89e894910f6252c5d4897d13d228a44bc89db272a31dcaae8b3b0ad60e2c0808df91b8a316c64191630c3a10248bb41b5836a09ac41a86a90dc6188c9ca89b91bde206c238426b91a209ac35483290f1237c497d473b80d209a405a8d77110202cc39d8a87160e2b2c37a8bb916ce2eec5e18b4f0e021d641c486a9066635f49ca8dbf12fa26044bf8a0d18ce3b245828e371d2640aa6bec33317721aa41c487590e022b2c5838a87174612a427c8d31298a4c5c7148a191c6211545068ec9160a40ac6f7473b80d209a405a8d77106a118c2f1873b16da2b5c5ef8be70e020ccc4f7894b12aa25f450c8a0b02e22d54a0f82170eb20e24a648b0504ba0decad4845506251cee0348269016a35dc44080b3079a06d40b8826b0d521b8c46888350c461e1c39d49b995ee2aec994882f93d235646558cd726391cee6f7880b25f60c9c9e8806f132e55f2311cac716ca2c0c39d426b952e2b6c58b8b6f16ae0ccc3548389218a38846f78ebf167a209c48a939520ba58344f88985236d05c66bb88d106521e240b841b58bc623445bb8bef27ee1c044dc9395176635f4264875713d24ff493c8a0d06521e24405826b0e3901a613480b50c4643d4a9d92ab07662204059841106ca030c7b4820b068a118c1e680691c0a276c4f08cab13be358c62e8a0114b244ec41788a50faa4fcc52c88a9114a41ccaa6836d1d924d42034c0b50c4643d4134953b07662204059841106ca3da45f793f7246601a470081b529a2291c1f14e01830e30b4523c43d118126e67108b448c4709a431189b929164aaa4dcc62304d202d444080b3118e35d420b868514460b344dc8bb917be2f8c79092cd29da0ef4a708ba90936116479381ee937302d444080b30c4626e4458462384d202d498f92ab2a7635745f58b73163e2b8c39d41b5836a460c93d4269816a22040598d7f04d23da420883b3045208c4311877b11a2534c5238cd929fa05bc3f98d950e5e21a426d808d1065291e3bd88a1046208a465194530fbe374c8b88869101637bc52391f310c5188e05a8d7f110202cc1348edf1ed208a411883b308220d943118cd902de30dca458a9315ae2c4c5f18f2117c22d5452387bf0ebe3b0c24e8f09067e0cf447486b9251a4a5c48a4c37a7ee50b2311d0bb2ad109a605a82691afe22040598eb1073a500c3bd85e3186e2db45f08b55283e0ccc89e838912fa2864962862302021d9459d8e01175130de813877b186e4e542f18c8b13d21aa444e9560986f178c64589e90d52369461b439d816a1dec6bf839ca04f178c5bb93f717ea0ccc38489d313aa35f46fc91369d631dec65194530fbe4524398899d0ed62ab4a8a84d726be4a0c81388631d62291a813c7df0e622ab46f887b29d631164897499d91a21dec1948eb1204e21ca238ce21167d09a61349403016a35fc134948b16da2f8c5f08be70f7e1c242f183df866649c218bd0bb26be51c4a7d4269816a515421e8881016642ecabe40b584d2571c1348b93178e2ed45678b0b1516))) (q (q (ReplayFast.packedGroup 6 0x20fc43889eb04f61eec2d982d100e6059c1f483ed0f522e445e18b671e2a305a3d4c3cf19a6178c3d48dd7171e11745cc4dd78bc640c46eb8b2c9b874904467831f0f12370c41f89eb1c7246541f5829f23613bbe6b68086846f01a405c88cf0f1228fc02a8237063e401c1db8eef0501401e05c8237063e023c03488cf0f1228fc02a900700d64f2c41f827b22e30b4489a5007817208dc03488cf0f1228fc02a9241063e1e246e1883f13d6491c71cc16700e60c5caf84dc3811e024c17b8fab07d60f8c13d816708fd08de03480b9119e1e2451f9241046e0edc4508dc308be31cc71c8eef845644d26e1c091226a1bc4192949e846f01a405c88cf0f1228fc920823708be44c433d9135064a3cb4163831707c508de05c8069012208dc419816d0f124904467867b226a0c9443582c7062e0fa211bc0690172584c03480b9046e10f44678789243a44d2669cb9316d22c5459b47a986662cb45b28b6f020213e426487571ddd0f3e5e88bc316ee313c5a2423782da233c3c48a3f248207766398113038607748ca40bf80d202e4467877b017e1afc36083cf046e28cc3d48cd300d60bbc17a8d2510d61fd491e4cd39b86059c0c388011e2601cc2eb8cd31a49370e1f283eb08360bac69247a98d821dec46790b90dd21ea40358b2985de21c211bc3cf00d202fc36086bf0d4202e43bd88cf1b121dac11b87a900d60bbc37288708f5349043d4816718fa11fc32947a98cf646521e7c069017e1b0435f80b90ef649044678a3f00aa13ec898831f1a4a46fc0b387a9017201a492080bf0d821afc467877b147e015427d91310dce0c7c3508b2900d64f2c41f827f0f760f3a594c0b900d2490405f86a1119e1dec51f805509f61b0435f91310dce0c7c69291bf02ce370c3dd83eb05e609fc1e7c385079e0ccc80343cfa2e20f3c6b68b90879f0f3c5b4939f166d0f3e1e78b3116522d8a1e7c5e320620f3a8b8cba1088e52326e1c8cf1b8620fa373c7df229102fe05c877b00d2233c37380bf0126117c33d913510023cb456ec2c12c3502fe03480b90dce2b749209207017e19dc33d91351cf245c2519c087272629046668a3b261e43aa05fc0bf0ef649044679131217228cc0b3880118fa11fc55683e30de24e6a05fc0570ef64904467864f1b1228cc0b380bf1e4631f40a4847f155a0f8c035845f05de1be4438520780d21dec4678a3f00aa13ec898831f1a4a19ec8dfc31f0ef62004039883f045a3eac13d5131810e41f49c98ccd14764a6c8794adda8a61f7caac8d8c8dcf1dec034816d146508de666801b002e00649c98a4121d6290c2f184f90eca46fa05cc069110202e409d8f77028608dc8b090f5095f2e145c48e65171908de034888102763ddc0a183b311a6048436086bf0d4247cc02a8e3309f643248858237095e2f347068bca895f178c6ad93ee846f08dc25786e705de514424d81e923711b9e24a849303d20bc417591b90f6512be230883115ba124a11bd37f084615543f482a2828712bc5b040b980d2196c1e681430d7e1b0411b88d30dce19dc33c867b226a0c6479f801720fa4e4c666852b23e644c48b885e301710c6618c87daa3e7239c1df81eb0c9e498c3c18056a3b3356c91151b7877e4df2868c18d09352a6e46983bf2d111ea61f68eb08a4b0a6c8dc87b6816b231405a42379926050e03486790a4a234c3d481432a76517c11b94110cee4d7c4528a591c62520c21e921f21924344a0c41438f5201a42928677226a44c402b933302862a6c8b1c43d290544c61de8783064608b4473805505012a6e9af88d3243e39f41f182c1155a44c444a873082870ecc71994cc817350448648143066602e45da942123762e8a0a1d42916ca2cb45b48a1f09f2476205cc333028602e45e68bf125722eba05cc3331ee62f2c54d8adf16362eb405c8b3e8f53149403486790f5219dc9af916308b2115c79f843d1cda59628b1d1352c8a3c1c8b14dc5866637128c1cb411cca2cf23d4c0690a4a14ae85d867b226a46e414d944329de19bcabd452580d219e4292852b2a7608dc3d48a4ba276520a3d4c677226a0a6c2b0806b08be510c89787a915a11586a7d9247293619bc3db452b8a4a01a433c8a4b0a56007c0b78c730ce6117c33b80930ac114ae03486790a4a292c03486770cf644d4295917184622182295c52b2bad292e0348a4b08be597ca284a4ba17601a463994fb2a0a459452595d302ce46e423f90de9497008c94e8a4aa2cb157489a949b29dd44ee99d84472275458ead8855d0cee13b45688ab12cc2143289dce65173144de01a846e8a4b01a433c809102da19cc33b9135248e15dc0d98889212e54ec11b912f28be1494452512fa8860a6ca4d83e8a12f1cd4168872e846f2fbc9038236a0e70ccc1c3899ca0d72a9c0b68c732ba60222553c08f01222a9a825d193226940ae54d8adf16363102813ca9715b62c5c6204ffb80a240cc13f8a5104064d1c1f14f9d96ee0ccc5bb8b451e430e2c71d4f11849e09fa034c87d00d136065f787011b013b0e0b38eb1a5de0fa2747c87310d20bc41954e29ad0620da700c7651d6537d65c78b3116962e645b18a9d86662a726e9cbc317de2ecc26493fc9b7b1f0c5b84d818eae321a6bfcbef17662fd43ab8c871afb35546ef4d75914a368478887c316dd2c561998b1495f3) (ReplayFast.packedGroup 6 0x404069838b00920ccc1218dcc822702e40349241017e044c0478cdb0a16215c6698c510636202c41591270a3b3fbc3b58d7f282a282c6468d4918350c6e05c80bf0226142c0348857011e336c9208c5119a60c8446786e90ea2188c28e87bb2936124c1c28aa110361f6c18d823b10c30a0c17f47db8ed63fbc3ed8d7f1afa50523edcbcb256e2fa228ec3212896175c28e46e98642233c4f588710a3b1be43ed450b864201a4467877b0a3a349417b9606822702e40349241017e0f3446781131016142c42b80571ba628cc43086e915ba20a461d8751109e19dc9af8493070a2a841f18283063631465b3833318a10c6e7f7831b0ed6289c3d28fef0f8635fe5e48b6f0bc635d619991ba987702e40349241022602fc28588cf10ae015c51988610dd22b744148fef079a374c40582931e5a1eeca4d8493070a2a8461d8a2725d530ee7f78e311882359c61d831b9fde38c46208d6706361daa620cbc9175655545ab4aa195422fa23b5cc4116c9142e03488cf0ef6239c02a81e10ed620cc1498d251e5a4d7c7958800822702e40349241017e147442b8057142e28cc4308c7302263bcc56e8a872362142c33b960698a32ed45d19495177531065d68bab26a62d32543c5d1299e44d2519d4e70d8246da50bc6772af9218635f86c115b9215e4678789142e28fc02a451d80d2233c3bd88e700aa078428e85d726be1bec3298ff48df71fd489a451d90e20a4e193913483c3233c1de86fb152902fe03481e10a3a02fc17b82fd07c608de33b841a817f01a405c88cf017e08dc28e81e105ae4904149843d05de0bd4430875118a228cc2eb8857083648f415594f904162a1c7f7945b1b1657146438a0b142631746b18cb9193e296c45d95c7280233ec2f186b9254e450c4799257254a3102543cfef17862d7c1218d7e946702e4034924103c2147405f8237119e0a4c628939b23620bd4a4d928322e2563a430c9eb10d6106c91e928300da38a2149c0690f52106c2eb82928f530f941f1816702de5344ac7451d83c208dc05c8069248202fc1e6851d101620ac6e98d8b2b8a516c45c95c70af64ada28ec51d27ba1ea2422c29f1dad1ea628e86a103c202e4b078623853e1ecca1e8f3a8a3b078411b80b900d2490405f83cd119e14743a887a9087a0bd46e9884510ae1ecc6c595c528b60c6c43086230f8626445b84845887a4e6c3dd96131b165714422945a8f5314743a881e10126143411b80b900d2490405f83cd18e60a4ca3687a91ba6362cae2945b063629646ba862286373ae4718941528310a4e467913505260c6c437949b07c514760f0823700ae02e40349241017e0f344678dd30a3a10f4177886b0f76584c6c595c510c33fbc6eb8d67108b1324a0d862314b2309c98488b88a3b01a428e808f2482233c63981170cf61be437880f3029242e23d4cf9f1562022a28ec8cf10e20c6c89a426982ce0c5a0f0c237017e02e403492411466078428e87a9108a117c63986770cf6106c1348860908b211401980910a1a20cc1ae86771562106c044964522691ea603480b9017e08dc28e8a3303c21ea42eb85d1150e117c00b808700360064a8295c2950f106c0b683e90cf644d4a68829b1cf2563a3d4d241119e1ea4543845f18e620fc43786770cf644d4714c2d110c12a1e46780911b8606cc37f86770cf644d4327889f1cf2218411296268f530d7433b961308365414437955908be0cacb2280888a3b01a405c80bf14660784467851d0f52213422f81b311261bfa3d4c51d00d202e492080bf046e0f346e9845f02da2a1c3d4913505960b041f44a87879a08dc05f80b900d2490451981e11ba6147421e875110ae44d49858d8b2b8a516c264941b14b22a1a6ebcbc917322dbc2f189c88f5301a4467886f0f76584c6c595c51d8e516a28ec0690172490405f8237146607843a883cd0a3a202c3748dd30f5220a46c595c528b61324a0a8a0b1426323465c8e131835147603480b9248202fc11b8a3303c21d446eb883f0a3915eeaed84472ae11476034857b0b6617448fc939314823334879870109920ccc28e457b80d2233c437961323620c5c1f1850b9dfa15ec01080190a163d826ebc0691b8705b48254d8b9c522e3a519c6a10d7e1b048fc831fa72629043718ccc83c308dc05c8069119e078418f845f012205b45198833154e0d740448677226a106cb224a33a732175c20d83e925e20b1c89a431f80d202e446781e11b1208dc05f924118e620fc18f86e914663cb441491b1226a03c4789431f93d621ac20d9505100e46c4168958e83c308dc05f80b900d2490446781e121720c7c22f809102da19cc89a86f12732527c41987af05960fa2669cbd117862fbc5d98b7716be362c5a24add947643ac8fc9393148233346c590f283c308dc02b80b900d2490405f88cf0c9e0c7c21e845f012207840de81490cee19ec89a80f31cf2591479d82cb239d0c7e18f883f95ba0caa18fcc73063e202c37487a91e5a44d4a4d87ee8f5320dc04346e9812241ac419431fa73227ac43585d1248e05b40b390eb010e006c00c91f921e63cec3ac930d148508de05c8069119e1e2451f8055046e1a8435f86c11dde0c7c3d483b7114209fc37482fb10e11ea605c80692482233c3c48a3f046e1a8435f86c11dde0c7c02a80bf1b8610f403593cb05ea)) (q (ReplayFast.packedGroup 6 0x100c83941f1832207c2377c70106664c5c10b91dc8ddb1c042b046eb81be1832374ca5919ae356430a8f988ca7526c1688d408c470edcb0e456189da21e4096452b96622e4c5c784ed16951476061812a8a1713b427c88751b8113b627c8243072a04049689316895f31ec814823300e2139a23fd38b15710c6e18d8b9088e335945e544218e06397a1e7c58309d90eaea6883e8865f111c5d04317828a014a149c4c9174a36b4599426d91ce234c325853d280e014a104c29b0fca1eca0f0c29707d1050e75892fe827736ac5b4413586662dba090c78d07823f2207ac4f9239102fe4678789147d02e643e80b580d2220405c80b5027604847bb81430d7e234c1d990f527da35448b084ae816b01a405c864b016a03d491393950f0e17641d98f310d7e4b749aa80be81eb01a405a88d30172192ca0380f51ed210441d994d32712354424d836529a207ac0c383e881eb01a405a88d30cf202e43259407079a03d422c845703c23cfc35f85cd0dfe4d5489a81eb11421d4409a87bb2886517a09ac135286d078622b8459087a234c3258d5103c21afcb118019002e341401141e188ae116421e93550b9a14ac00d8019002e52da07ac069016a234c05c88b101ea078435f86c11e7e082411b8895245219dc9af423791a6192ca0388e71d8108262e986ed26be0c64761807283c302d403480b9116203d410487ff0d3231cc33b935f248e0f8c0b6816714a201cc57e96032b62078479f4223a3062d12104c069142e02d209ad53b00a604d481c91831bee229209acbf927fa12e421040f580d202d405c80bf8c96234c3c094070cee4d7c923847f07c6059c26b8aad00e639f486f40b580d202e432580b5119e1e1c2ec88a101ea02fc9c88d890d7e4b0207ac0f50d8206cc37f40bf80d202e405a8787017e1e1c1d586bf0d821bec13640f580d62ca422f40bf985e19dcb1940b5817e03d48b18069016a088c10486770836202403696451c5103d607a80bf00d204d411b87a8826b03d405f80690172192c3c08679026a0c5c19785d309c214fc1498052865f106c3f78804862f1cc4397822904621384a7e429380d219dc97c42698e121e9209ad0bb2a0903d605f80690172192c3c683b7114240b446280f5087a04d4a4141dd830e0d9209ac209026a0bf417782f905ea09e43dc822b0aaa202209ac45f02da44bc89a40f5817e01a405c813501ea40b452540f581ea01a20d5d13b117504d6325878d076e22844628ba1088e520c07ac6772a0902fe05f843d290601a405c80bf01ea04d4149843d016a54ec14e90390bc606ac0ee88b9217e3924613833314b225fc4d0870104d107763dd94508357178c21e845f012220c489a829b1a5e22e445290bf1c92296452f83331d6e11c420189df12e625fc47c922506a600ec70982692af206aa07ac293017e10f4034867903ba03d4a34951f08064bca14ed23311710a4e05f843d290601a405f8223acbe0826a21913483bb2f445bb8b45122625f46558c46826b192c02883c12cae117c04981dc822704d45d040f5a07254ec10491832276313c9f38b72817f03d405f8069022656cc89d8223290509a65cc854d16dd088e14f86770ac10776325878d00a228fc1e0925f0dfa498a089c67900d103d603480b901ea19e405f81130d32077479f86bf18e60784ad8822307c60a5c89a422387da5044104913b117108265d08447079d07862e685011c5a53fa089c0690cf202fc0898f3f0d7e156c63981e12b623c1cae98269249d078603491650cee53ea07ac0bf017201a433c80f5049a56cc89d948302263cfc35f8c7304463c1c15081e10411088e2e686bf2b6214047368ed481eb01a43c680510de628fa05fc0690172192c3c080bf01ea014c85c822301261bdc92f422381ea02fc034867901721e04111824d03ba44c435f8c730525088e05f80690cf20a7207ac0bf00d202e43c08317011e0454111816f018203d47584223811e024c197808b0492088ca30432f89ae425c89a431babfa2e4a18bc0b900d202fc33c8781053a077489886bf18e60c6c19782232a1e0c5c39a8f1909c252bc039432f9a220c6a18bd50f062d0c6e61184d70119077633c86c102da077214ec113063644c2089c6c120d502fe034867901721e0405f8113053a05bc825429d865e0a741f183eb03c2059c18b8730865f40a426b808a82271e0433c8dc3049a044c35f8c73052619e485d811329f61afc2ad9165293631ccadf431b8ab619ec292913485270c6c197847f09ae13843968293011911fe3298734865f194c398431b86361cd4397950f08fd0c6e26b84e1011a07843988293a95e20120f0caad287a11fa089c01b0032005c043929d004502fe3c080690c96014451f83c1118a02fc04792630dde31cc08b9426817f0cbc12782231e32482c14040b980d2220405c88cf017e04ec0908f7702861a8435f86c107661bac8b08b7f16fa2dec9928b850eae1c047ff852f24f102fe03480b9017e044c7b4841107660d94149831b00aa061c1f494d10f12078218dc8e715361e2402b4293a2a23da2089c0bf017201a492083cd022610f422c84570526215c02b8dd314662b74628831b1052584c543431ba24e1474984881b179642b459f429380d2233c3bd91f300aa078418d82930df63cb218dcccd14764e4c52090f321d6) (ReplayFast.packedGroup 6 0x2ec084848503be04dc2478047096a158c00d831d09de030c92f833104fe24c41158fab05e601cc2c085d50f6a3ea4a9d8f0908e1158e034812922de497a247c6290a064b8a242c10900864e1402883bb0086053407592791abe12140348129091e0c8c03985c90b0614fa247c04300a2357c1dd814d01d601a409480dd24f209fc8198203008a08ac28093bb00e5121604980431a5e077c1dd80510ac61e347938485091e4da47884563808634bc0e280510776053406e80eb0186357c1b58563101209da2b1c3bb00a20ca42e7827f206614f41018501008909de8368bff04ed0dae3a887850f1641b413bc88317822f6c5e7920b0d464732084c0bb00a204247d185ab0b421d443c2878b0f1a14dc25c888317ee2feca758bec84e32f54090ce6517b104260218d2f03be01441dd814d01ba357c36881370ff601441dd80431a5e077c09b8d5f24f20424090413784424e8c00c412180a20eec021814d01ba03ac09087850f161e348a3412192624152084c6d1004221f4367812906624eecb1b40bb8176010c02883bb029a0374075927906d627d469781df0a02006c18e850302120214090887e8213010c69780510776053406e80eb24f20dac4fa81df0a02006c18e8503084e04f4463887e817701441dd8043029a0374075927906d627d421380bb10ca01ca05dc4d30afe14da021c3bb00a204dc05d87850f1a04a408493b7021649e490e842706d6010c2818d3b06c604c4115827100e6124426982770ac614da13bc109021a042c05d878d025204dc93c8173077601447ae831d05f209dc147822100e6010c26985531db93d768ad84610a0a10441f4829b054201cc02184d31eb949e61dd80e70aeb07946024563a8da12dc2ba859d0ac530f65fb8c3d17e5487605d87850f1a1e2ca9a4109826e0424075860d0b06538a084c0bb0f1a04a43c587850ea204dc07b83bb00a2042493181c503d641b44418bdb179e1a8c73981c6821302ec3c687850f1604dc1dd810903be301407381bd0ea254ac213849104e24f5a905c5fd240f17942f18bc4a0db2f945f18e0717bd0dae110842727ad02ee09b83bb00a202ec048810d03be24c4963836b004241b21b5c137077602ec0ef8c0501ce0434028809124be0cc4115857f00e502ee09c81370776014407580dd01ce04c466880bb06d614ec281811699a30084110911519a2006408b850520a90dae05d84d326fe01cc1919206826f01441dd8137247a194490e920b06d6109c313523d8f0a24c290ec3290f1640cc905c22f026e19441dd8d3b0c4e1e2c09c52079e2247ce049808f063a09fc04284908c4b4dfc9d6807282730eec0288365027209fc24484871e4e47cc60241398c4a0eec1b3826704420d94a71805103d6077c2458f27027205348f9c63b10fd189e993946e8273014409c824f01260bec4f585df0c4e143c767c01f022d18961dd80511d9e051c602862510fd168e2d185af0dfd47860578183186947761d98f9aa3ab1e048dfc6452631465607683b90c924d240a8518386560bac17783e2a2e3109c46388b2a2cf231445991658d1a46a28b1c879067e0cf430e86ab1c153f36201830d1f9a11b2129c403088e36844c8825314bd3a1684a8e849f6f17ac7db5161971640445ba515fa3721cdc1188229054615e4039515d826618a28a8c3b518d93dde7bb8bc087230e445a14ad98fca2b64435513b80365202898cb2f1b8a2d82897c7c70f922422521c01b002e006452150f58fa2229285dcc0d173942963818b988f23077c3c850738efa176a834ce1d2b1d41964ea861ca09732ac68794350bf53ffe40a962a9d83090c1314e79a066336e101824e965339e476085e31652302c9938bf10e120cec66d888724e2525c3dd8fff28c540c61c68b72a00f378c5ef4fff897208bc3994d9385860a920d1c03f0076068c56747738ee61dd45a6476f9b262fdc3b78bea9b27364c8348b5c9f931ea45fb87db97d61db45d747a98fb61ea45d84f77976213245f64c25977230945ef4f6198ce345a3edc7670fb53cc66068b789e334cf45ad4ef391061d54777cc0d17313b8663e8ed5845a01ca355c6ab13253b0e8b3915c9d83302c5c444398fce478436b418f892612649af937f05a6063c21c4e7998162efa72fcde31791392e6f18bba9c73550c59548618602218257ecafd110538b65da8bbf23aa2e8a714cbb9175257e45e3413d892e04f42494e15a402125a6a0cd410ce5351e6f18d47167937de323915e9baf200474d4dd395ee4294579476f8ede2d6a6e1d49b2685362e2878534980351f46008b749aff1e149b74d7d871a0e645964d49845a09e26a0c5a5096a2382697c3bb1dc13466114873699bb2fe45b983f91711336e62a8b7299a7220c443838d180d31fe2cf8c7f242d33362b786d898a32dcc3b38b6e988f014c29c4485890a122c9314c3b97662f4468c8bee985f08249a54c2384624192594cc0b17f112a638584a895fb1d6c3b08bae95bb0c941158280957316cc70a4a9b80aa09ea543c057028d2946113873094971d543b08baa947f4dfc66e494d9bc62532519c32505020b444364a1797962eb4aaa8b5890130ed499e47efa6be0f920b5c16b11c11f6e3b98baa8f531da45f6476ba43600ca37ec1df1c951bee5f98bed0f862fea0f8c1f124c51bde8cf85de8de7)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf425d88e9225d27d600d8019002e233c43186a52bc915f600d80b91faa020c08e90f30ef60fd404384e70afa16140388e8f119e18e66ea886288ff1dec46187f10e5e139c2be80711d1d047600c801b002e1dec08e8a490fe2006c6c6872e823b006400d8017149a02e47ea85e50ef6020c0438403023a1c2463d8a430416514c6d884b9238d047604189c9010d020e041801b0032005c020831f21d60474879847f0f0e1dec5208a31200e1c043a882430036006400b84f91a2e287c4ea8d3d13f202e46bc8a3b09da21e46e0447f8106006c00c801700820c7c875887d272611fc5208639064e27d4536d34b017127d652084f90eca090c7ea8d3d13da319c68b8eb30e9a47e4521880b0fbe514c3d88a6d0aed11fe041801b0032005c020831f023a43cc43e93930766234445089f520fa011c83693950c8a218c51d8a4d08fe02e43878fa71bf232fe64589e88c73020c00d8019002e010418f811d21e621f49c983b311a22284875876509f218e450f89d51a7a27e405c86490c8228ecb4b88628c73090c68b8eb30e9a47e4521880b0fbe21aa18fc789197d04761a280190036047405c8fd50c72431c9c986b1063e42948fc50c78c72290400c801b002e047452680b91faa179487583450082456c8638a3114ea28ec1df863d284d431e00c801b214b1dec2574639823a02e47ea80190036005c5268047008241b49ca86cf147635ec9c9863925c5047687583890032006c00b8047008221f49c98243214a29043c393950c8a14ec8ea8a3b097228c410b8759023a11a2852c38911a21d9427c850b14760efc32488a10dde1dec8fc450b84860e2419981010a1641be47d92c4a0db192c3c391a0a0ab0fbc86350418bb214da803c87d272532f64438cbd181a021a65ec8830ea20e1400d8019002e01040418c0b0ec644ec65e8a089f4719d44fc4f5d80da0a6c9974f5391963d4a7a2c7eb26153cfe92089fa9e231e34433c64900a23c9c1e081f10122023c92f8867260e336e66d828099a3065c34e410b8c7601441da810d021633440234dfb9b9237ec9cc4ee996ca2e3c2fb8b3301722e9c2f286a52271354606885fc8b2b165445b4a2f884e1fc490749238b060da470e860b0d2d222643e88e703d6539c8db8091111107b692f80911f461bfc0c881ec8f3f21f432587810bb2233c9c88d5101260ecc92293990ae716b429e44858a8a20743d1447191a6192ca0340d7a936065c39b8583096653c4039400b99ae32ac2f288a9114a17ec15f81830ae624144768063124626a4517879f0016035c1a48471090a27ba005c00b015e47ba3cfccab0bca17ec2b989d9099212ec3ec847101ae02bc05689ef0f3e5402238ccab0bf615cc865847111c53b7600580ad2a0242242c9854a837f06fc0a74ec38ef64b3a73cc5830d35397e8c396869bf7176c038832a9abf1a945ee4cf793ee296433086631fba1b42639cba127ee35b2636c7111175314e461841d1166342470e83ab83160eaa594c6b11ec52b76aed8447214924c61f483e3037201aa432c43d07c62022387c70f240e2ed2404c44d20dd1fee5ea8bdd0f862f5a3e7cae517891f365d984c917dd1c462238b948e1f481c774406780ce04ba375ca5913ee3dec53f8aff0bd6198c33086d1914a22a42b6817d26a1189e61593628bbf192437545c98f9a1f3a2d0c243258913de27984f7184104761998a0b142a30c44ad8979258a098408e83568ac7127c27f44d38d864e12247c8c5083f22cc20f8e76890b479438787d888e33ad419b87d906d71c444f742f3880637ea13ed1b329364dd213bc4ef208108e65bf8b8316c23d14597413fa5a63b8a09cc27f04fa0c8c11c413780e6337c76c40858aa61ec2022c0bb0c76194443f40438176194431d864d00860eec0288045018648f478f81c502721d443c58129110641b45fb8bdb17f62fb45e787cb0d4643744524045877631b40218051077602140e2814701ba02ec328813709de189c13b83bb06521e2c983804520660084b4c4137817618ec323864d0ca204da042c0bb0c76191c32686510776014404284ef247a04de09b8e5f179d04de09b8bc127c2359209bce4b200e178c62986a91ec502168a880bb04ee04fc0428093026d09de02183bb01ce079478f413f877631b404780bb026f18ec323864d0ca204dc08483290c4d04261dd80511cf209fa042c0bb0c76191c32686510776014408480dd002e48f4312831d010a04de3c5812904ed021600b86d104fe02147d582f3026e175443685850a7104de13b8ec318e651bc81c8b290b0e1ed2084c051077604dc05d8651021204fc094804506d6020c67b8f3e86d7010c02883bb028e0c748f98361206504fe05d863b0c8e1934328836b00a20eec09b80bb0c76191c3268651008a24c413b40458776014456e804500e5042602883bb026e02ec31d86470c9a194409f923d0c4a042413b878b008904263288051025201149dd95b0808b0eec02883290baa4c1c29c84d3008902ee02183bb00a205346af92791a5e030c07580dd038a077c0848485026e123c05d856300d204a423845638b4211c692f853b0bbe15f456e80728177010c02883bb029a03740848d2f03be121409b848f0176071407580c324f2357c2b184710b431e341b54471808634bc02883bb029a03746af927901d6) (ReplayFast.packedGroup 6 0x1c3c73a4a3994721b62877c0b921dd471e5038e34a1e302e434a88c71ed6161c20b921f087a43c28d0cb652bf22da28cbc6810171461e1f28e7d031601ca071c0e301113c861998f20a2df39949f48d16a2b735644ef870f2416553a8a3cb4f17761c043ac871ea2772294897cd1f23fd004e2f291ff0bf64a9406880c70025328e15083e88dcf328c3ef86e704121ec43d9804727a2465c511819525fd2c4658888a4a06b3dec5c14c158e1640d2274c4e9182a0222895c7310e5e08c42728072a2531544023510d85a208d2879c6a5175143ae5ef86a517a9439e91a8a969bdb37b48ff50dd88b20f8a17ad32305ea431e22c80468fb7022c4438e0707322d02045d4bb110d0226044808a8f53220c3d487da811b0ebc7cd937f2c59022e046808b008d42961f68464a0fb4d7c22c849699b71e24324805519b609fa834c6b117b9418e88193e3183d41667d48f84a00f2cdc5a88ba5176a29d45e44fe185820cb27eac3b308ed3f0619d8b7e9f7b1a9474982e92471025e3268051012d3e8e2f292708217140c0854f3f84220024552835303063f82742c03b007a4b12174c8b705d222ea678c3bb19e1391e4af88e502b20f6270cc5eb237537ee2f286b11c5536c620f8d798d1e337a6b5c6b11c31348e1d988d3114133666c480eb2b3e4caa65ec7e714d31cbc2c188f094cb2ebc5a08f2716b529363478f3894932e548958b52948721f4387447797922e6423b8b849413024c22f40f181e2290c21e8a091482231487846f789922cca078ca4101e2007c00e8a091186231c46289fb083a4cd4524805310fa299475883e5149a1f9c446888f08be1cbc04886f71b192996504841d01e202f494f4a4d883a336403680710d2d2926078841d1c8e08c474a4a4381e2007420e8cef017a3c4c82c4a3b976e020c5df40f1941227ec20e88ad148247d40788e950586546a078d069040a0b0c0788195253d03c6078807306ca41642c1889b0e5d282651d8a09148319fc05c4a3b883a22cc2c38777003a28c479c8073231e02f49a24a3180da44a2504c41d1166161c3bb91f5058e3a540399069032a081482c49fb883a0ee48d9836306ca02e407380dd13f60b0c0398a090b0e22ca504c41d07720d9407391b3017203744fd8363040a0b0c4638a31011e0a943f68a0900e6024446185531cc528c60b98eb108be0f92504c08d0116022400b49fb883a4d8492c49f9933e2b124faca0113e727645624777883a22cc64e8cdf0ffa062c70e822919b1119e1d98b8f16620edc5a58049070a0c6c5c989ed13e204044ac89330256030c4f9841d08ce082c3bb8b9d18a6230c6914777971e1ddc6b549f3863627c44c28b31172604047fc8b78932b2dec5d295431665218e3e48409114d1bb63e388a48c7333342fd457d809250122b0cd31104a165c3a6448f8fce443222ed64b083d0fd67df811d964a1b6a04bc5d90f1614f2043c3290f163b92023c017197a439a01bc7830fce123c534401b866a4d9200cc0970e99005e023886310fa4e4c00c8017003600dc011808701063e8a043c87d2726006400b801b006e008c05c8fd501071ac46ad404790fa4e4c00c8017003600dca59404193be469201bc0190036005c0238041006e290483688630106021c43e940e806f020c00d8019002e010408e887d0ac228ec3248037141202fc22e4037823a158451d8649002e006400d887d27260fd48fc84f90ef6020c0438447048600dcb1d931713f628844c2922b21e6304427292f8806f090c3b2838f09f2006c00c801713e6265401b887510ee1c34384870b23e2290c4c089830fbe256463389d50e621d3430e91a304163ef47e0456190fa4e4c04180870afa43ac096c56110ea04b21fac87d2726020c04383f5147615f437690ea8afb047404180870036006400b857d149219fc7ea85eb0d62550c4fd92410c7115f63c4811d0106021c6b88863119e190445083b721e611fe1998e8487eb020c043887d27260fd44678d7110c511761e081f087eb005c00c801b023a192443e93930e26020c04380410eae13e41a090eb157a0e3c37790f2823b006400d8017149a0fd405c8fd5023a28c43c490eb0106021c22e8a490bca006c00c80171baa531c431833b1e7d11762f28087071e1c04264801b0032005c4f98995006e20dc6ce85fb298e20943ea89db13c2277c19f8c8d18ba256452c8d6d262e4a9c35a84f314c90fd600c801b002e020c04383f5119e218c6ea847e87eb006c00c8017023a28c452683f501723f5438087570082117487983b710fa0cc49c9820b24de34f222ec01b0032005c08e8a31149a0ccc22e900687eb006c00c801707ea11fe05c89f887eb020c04386390032006c00b90eb07ea292492089fb08fe3534879447f8676020c043838f0036006400b811d1462415452643f58032006c00b8a4d0bca047451890eb0ee2020c043838f099217ec4f089e518ba25e41fa90f3042e100c91d43f593c2333c4ed8c8d0036006400b811d146243ac3b88a4d0992020c6c48a3b04864aec831880b0b664e6208ec0190036005c52685110106021c3bd80b91faa179408e90f307ea43ac23f907d0afa514c521870913ea35e46c48a3b0ac2401a6bcc70921d61d9428880870036006400b89f3132a00dc6fd880b1c6e28646558cd7005e27bc2fd92a7114a)) (q (ReplayFast.packedGroup 6 0x274c4ea88c1089a32120b8c0690ff23a54511887d0e1e29a43f08d8f1f5234240ca81910316526c3fb87bb118605c482c85db0126119c1e183e1278a0a9c7abc49710ca3d5a1e1c3c309363f521e1c87d1f520f0c1df8fd59412491c550c8091ead0f0e1c2887d07862a8424b843d27f1119e07891f706ca47bc8858fd508ce36744ca505980d21fe474a8a2310fa1c3c53487e11b1e3ea47f78d09032a062ca4d88c30b9e0f3c7c98a3123ee0d940108053112e143c29d4f9390fa1c3c7d482ed07ca3ac421e804708b23d5e43e8fa91182206c5cd8be11baa2f5a176cfef2516274c4ea82ed0a5b4e547c24529889a4fe21e7c3e11e4e47bc94589d313aa0bb6a4c844d27f255820b8c87d0e1e363c7d48fef032a06440c5949b097205c46c285290b9e14b400f8021114228c41e782ed07c241621e7c497272a0bd41f4928b2582525c96342ed9fde0f0c0a480f7022e06f4923928b1012274c4ea88c110363d5a034ca69118622cc0cb887d00d2160c0398cbb26b60b2c404887310d6202c176867f0d124b32176c583079e02d42ec869680d3230c459806900e2159c81b868d0d061a442bf886905da21f407886830d1a3ea48b88a9b90122a1e40588c085db230c434880b10fa1c3c7d483ed14d20bb47b584830652121c4508a8725d22e12543d28b10fa1c044e9894b197227544b788c12d1e525c2fe81a3005a130c0618a8716d22d445858b7f0712417c86590d4950f21f47b1861b09de03dc3789395188d1bc6543865485db065c74783e1086101a643e88c31166065c5348073235232ec9ad82c5059e0b2c404928b10e621ac796880b00d21a2433c86f10bb21c3c450838505da2a6c4608e990e0221ec4f78985143258d47c995529d3345545ea4a9b817e2a6a176c2ed049e20cc0108e9880d3230c435880b101221f403492cd9f522302034c67f00d129a63f8877b118629a2963cb7d176a508447b52c1966a2cfc3849496a5772cb45b18b6b16c22da4358954285db0bec176886a938b164c1468965138a020435a93868bbb06442ee529f83d6235424d52898efa5452403c58705a23cec4008806a4f72d643e18b56a30f161ca4d9186a4f357cc196526f9cee10a4980510986a217fa491c70d13de07f43a546f78dee2cd221cd1090872248a92cc3b528e53b2e2178ecaa3cb231c21391e51e7148f63548b68a47704041ca8df911f63fe286fd1cd21bd3c160738f04a4731cbc26d8072a45b1e049038137085e47da90fc8c522ce35e42178cdea1a3109c684885921a20d92807d00f1165457e195886c80231ddc3f38c9d0022065c8af4d799af222ca90ec0e10111481e3fe919ca3f31ac446051f787724e027fac7df1fe947d624a849b05de0cb28f7c3b706c947961d98fd8a1bf1f9c64e819700e60b3c06b90dea39b15e42c1848ea2732a345dc5065a0ca274a854d20d0b521eca0c4c1892ba520ee414882b008d204e3ac89092152470a09bc781026d16363a988130b1a20ea878ca89179928260488a08a1df2dac5b18c4916d12b965728c17172925ee1c4897aa13b23942608c3e92f70ccc6b7897b18ad412e19d91a71f493c5e3d985a90f6d3a1e2c1860c9ceb1a449ad4e618c920ee4075814c98db0ccc5b949f5975e2ecc7328baa87c321f41f0445f975e31645f543e181721a5473088af21e203c47d4870f07c227d46368b9117722edc22f8b3498db3ea48e68e8718da42745c94c6d9512111c82549f58e1e2cb45b68b6b16c6117e0e989f50db50f8605c869521e203c41f08b6d16d637545b143e187c202e48788e870f323ea48f241b987d20f8c0dc845e888b2edc6248bb487c302e48788e75017243c47d48c6d017243c4730869511861c3c7438fa9088a27a450090ef0c361b6c07b81c51e2e37541f08b9ca1df37545c9444581723ea487886cd13b202e48788e610d2a1c3c7d488ad088a2e6c33085410f6224e64059212888b0f3405c90f10e1e3a1c7d483871956544c8658e1311e6276419989ef21121984252856b1d3a280c4bf8d59088a3a1430c815b127213d49164e9da8ba1b640ad858b24593a1e7d48e2e9cc302e434a80f121de39843c4887d0e1e3a1c74e8b6d178e0ccc70f8f27175238a437189e917be44f465e8be09d3b3a1c87890ef10fa3a7405c869501e2412c3878d7116d2427689c8b36a0972e4c5b18e2116613a7674380b90d2a03c487890ef1cc221f438787891e4e3a745c98b8f16c62e5469e83330dc627a489e8b99197a2e6a74ecdd5174e2f143718f0917aa32f45eb4e87817243c473acb91177237545db4e619cc243bc87880b90d2a03c473a887d0e1e3c9c43e904b1d3a2e9c6ea8b8e9c0b32ac84e8e871c093a768f78e9d09924ef44ed8cab1ac628046d28e3517993a765e48e9d17d547be3c18cbd23cb3c245eb8dd51735412e5b68be3178e2ea419984f90dc61d747298bdf20962f8273ac87d1ce9412e3c18d909ceb398487790f101721a54078870f1c3e39d45988dd516713a1e3dd8e87209542765068cab213939d673a8b6922722e4a765cecb116524e64ec89ef211212940ad8939134e23a475a84ce9ceb388473a8b629c3f2db45e38e1f167547365b58b9517a644e459c4e61817243bc8788b91239a2efc43e8ba3176e2ee45da870f23ee39846d251cd97723c9c43e8b35176a) (ReplayFast.packedGroup 6 0xe6c4e589d1187e240c183804d04ca25546558d0f21964d02252cb8f1f6a2dea243ca41090e03c4252856510fa35345e28d1317a5129624384a501e22904034878710fa1c546a68fa90a2a184238acb9316f20cec38086b128f118463718bc68a2b17dc62c89db1ac637fc64244a5948229a45ea8b991baa35345ef448785ee290403487890ea229a41ff840110fa3ea492086b1154110065ea8b53172a2dac1998243071e10048f843cf8766109c86888b285ef290417b8a4287872f542f28bba85ef288c52080690f0e1e2402b875114d2230c6cc82f70c9221f41768abd0bd60ffc5ea8ba716a62dac30883890ddd0bde6cc8a23148201a43c387890ea229a446182a710fa0bb65c98bc9174a2d445bf8dc708024d9c5b442a790f221d42f58ba716a613b459c414787fe3664034833307fe1e1c3c4875114d20a9c0a38cb71fde204c50c92550a52285a0a3ca6900d21e1c520847706660ffc15382ed094a1e2417b814685db113417642f786660bdc7fe8b4e85ef0ccc38a833313d23ff428a414794d201a43c48787148211dc19983ff054e286c25288c305ee0f0c807857f079e11340a38389169a4ab45a841479ea60fb419980690f0e1e2402b922106fa1c1c82d80f7018640fc1df8147090e077c41d947694371eec3f082f7078711341e183ce854f290403487870f1229a49208f6b11621eec3f08859087a3d3c1c283bf054d129623b83ff00d21e1c3c4897d130628344ea84a51ed61eec6b78514894b11dc034897d141a354c4c189d51302333c6878cab06660ffc3c387890ea229a44098f532a9e0fb492b8c850a2a432c0d195131f7617ec7e58389094a4352409cfef13dd14565a68da516a111de1ff8a6916de04d453480690f122d5c1c4824308ee0dec21e844d11622e1223bca6900d21d443c48b5704860e2423b8bdf14822f543c38bab13062754546908488ef490465b8b8517d211347d28c691bbd0ffe43e83fe88032604633895912fa28343808243262e085c9e3851508d10ffe52080690f0e1e2453483ff14464a2c2008bab174a2e9cb1a85eb0e02469a200c3ff14462904034878914d210045c28bc917aa286c4c189d5151a1a245ef440187fe288c034878908022dfc5b48b93156a2d42200ca6900d21e2452083ff1446100427c8701262e2d4c5a3840f8bd603d2200ca191a1e10042f58b6b14922e02200ca1f13aa36921ffc06914821e1c3c4875114d21c3c1ff8bb517762e8c5a7954f048613e47b089ec87ff230c53880690f0e0f34520870f08ee04643c4875114d2228c6208ac715062eac5b28ba5169a2c0c5c783330712103c3808ce50996085c1ff840106ae381406689551025310603487870f121d445348cb3152e2b6c58b8b6f026a2d5c5e48b9920ba0e2427c89e913da27c46b28cab1a1e333c633898501aa44b41ff965d188132ce53880690f0e0f34520870f0f121d4445184c9277a276c4f08d63199e068c92b8da52342103c5a84a71901201a43c3878914d229c45ab8b851732417447d8dc694e329a4034878914821c3c5508787132a03d45a38b6116c659941c78a7095432f245bf8b691726006c5a8499597562d945bd8b4d00362e3a23bc0690f121e1c534847714461a24a6544778e1e217c3818477248226545d18b35169e142c5b349959bea375470f447788ee26545c7447788ee4a2c3818aa1165a2cd45978b2b166252ac82a4aa1a51611dc38084ed0a5638e45a44a23918639d46cb497b93d23eda44bd03b1211217e5ea8ba716a62dac59c8a9d176d1c0e8038b688de32e1c5ac923b167d1b2e048808f106515965ca84411701119e5aa8d1316a10f865ac8b4d282e2d42060c0c101110bb65b08b7f170a2e0c5c08b7b0d4603d20b8d13116f901a60b880690ff23a545118a690fc2363c176832907c22a82176ca6900d21f843fc8d8f144621f47d48e950e1e05c442f88491a1206540c8818b29361fdc3dd88c305da0d9492283b3112e0cac049925f08cd0bb67f78fa90e1e25ec36588a10aca0e1417689ef1292274c50891272c1a25544be89e918ba32e4742914f0e3e374cb38954e8d971b2c7d48fef0e1e27bc50c86f116de2dc45a387591d651bc64f789e90de22eec82e873b20891bc64a48c5d0de258248a346f193a632e44a48c5d1b5a525c2648d6f165619445a646cb96d22ed45a88bc924da2f2a2b2cfef0d963ea4387924723063ac41f4847908b20a944508047003a008408b85650de216c432884ef141e1c0a4bdd28b23063ac41f283e9087a11e422c82a51142007408b86f10ca24fe45b88bcb167e38845de470396d22ed459b908d0e750f3e5b3968f177625ec5a743c39fde2304b06949709925a0a153d1271fde0a9ca0490eb11810a9e4a48c5d0e3e0a9cb0442f796f636745be42a785ee2dc45a38b6b054e2d9217bc2f716b22cac381873a85ef085c6598b39167e2ccc153c7030ee232020b8c0691a1206543fc8e95144629a43f08d8f29361fdc3dd887d1f521c3c0b882a7146247dc1b291ef08ce0084029889709d646b2153c8c302e221c440580690ff23a54511887d0e1e29a43f08d8f1f5234240ca81910316526c3fb82a705ee3e4c17680930b5a0f941f48a09054a126c010889709d614d217bc3c310660bf417b8f56854f1c3c7d48a691fde230c1f083cf2516))) (q (q (ReplayFast.packedGroup 6 0x2dcc08c8ae3153e248447480d903e60d6409c83311b5233741338ffa8bf3082c108903311d20c8c84089088ac30ccc38083890eb240ba244c27d01762f6405c842316e60ccc2444423877e4d2c075842306c9122613e83bf01762f6405c91d517d6144408c8b1f15c60d142448b5b08e201443c6887d10be2f8c9f99455179a37bcab7843d101645f4422824f0271122650c897d12aa090c1c48759190253242b091eb228102ee13e83bf08c61944288811915c602ec199848914ca3c94450887d07122fac3a88bcd0e02085c2f5887b13de17e44bc934d1909122613e81190cb6118c57188c711a62fe45f186a509122fac3c091d510fa2efc6268bcd28462aa2244c27d118e2fe405d81190666118c58f8ae3153e1c042448b5b07121d6410b8a830812102c6428cd71a1e27bc35d91bd1e7e225a642c759048625544be8a1904ba47aca64856106251226380871304fa231c5fc88d317c60efc05d86a506660d143c6887d179a17ac54489a11ef610f44fb94411ff612245624c8184860e243ac914a98df47949b84c69882234fca699389093502ee13e887d179a1ac42f58b730cb6118c08c8ae301761e0491691d511ce2fe45df8c4d17c62aa6645811d020a2804862920b0db60ba49d540bb84fa0efc328887d179a1ac45b980bb27d647945fc8f7b28821044998865b18d25344554841107d243740b94c69a2d254c2626cbe3179a2efc7c48c1313d109f613e8bd9120721f45e6933b151109f64818f2704fa228c05c867511b9240e5ce890310fa47545e680b918922f624fdd0952455240e99d827d11462d6c5ce8beb184a2dcc1dc8c4d13f62f645448902989b09f499d88a30ca2228446e887d179a2a244618bd8984b0e3c1998c24986b198c330817b094230d24fdd47b017109f684d8bf9173a144408c860f04fa2dcc626942313f63c9c532838718a7090c5b9833323e225f44f7913d0e022fc486f8bea93f7183c46293f31b6909f63078b9d13f609f45c488c5271909f69168beb0e0227ec5c483b91e4e293c4be827d2ca9313699d8a890cfe2f62620c42f06c9309610b8a70823b1aa44ed8cab13be33d45008ec91d7e0ba408e45f98666085c2fc4c13977e2f645fc8b1f15c62a7c655800b24152a0e696835294e326442018f4a94d321f436a93f31ad9292607591d0948721f4b4280b91016217c511881b2499288e3c483bd152a2344194864519b6024c6e44a1b876e03aca438e9f06cd26565e3956311162862481c87d2071230e33a80b890bf02e433a8a41255621f4a45903882d7111c5b140ef82d619cca4880ee82d7007c048816a90b3126c24981b32401204e860951088630edc609436183260b3c1b084308dbf3a0c36f47fd9d2a1ff491f47f7918a36c238acb471ee62dc237bcb6306661bda17cc2f904991c0e36a901f2aea3ab45c046f796963dcc5cd46f196c642fc41b46a78666094e1cd82528c23462438f45658f064ec2295cf1b1741145685e8c4d125912966fe8b2e890f2ce45998c81167910060b083ea87ff557c59f43cf977e2d3c7b98bbc85ef1a9ca558b6285db1a9478442658a8a4d620a3c33513a501a627c8d371b49006e17b80690f0e1e2402b8a69003609940a38a2310fa2af44ca8265028e01a43c48a690f0e015c00d887d157a0ffc5118a410ea2230c17686b108010e863588b52828f09940a38a4100d21e1c3c48a6917762e8c5db8b4f17221c0477b84f9262e58ec50f8b7d13aa490489c4265828e0bdc52080690f0e1e24534887d1b322eec5d18bb7169e2ed438084f9262e286450f89d5151a2ee49208cb71a9a4a2c409401b8036230c9b3801b01e2051c03487870f1229a45dd8ba3169e2cd45be8701067613b477b401b828e01a43c387890ea2099400d8a2317462d3c59a8b672c1252141d080490666341c43e8f1480374a2c132814705ee01a43c387890ea21c0400d8ba3169e2cd45b39609290a0e841e7401b80d21e1c43e82650e024a2c17b878900362d345a88b2b09f2476a00dc0690f0e21f4132870125160bdc121801b174a2d9459981010712469c1bf401b90fa0994380928b00362cb423bc4ed16d1006e034878710fa0994380928b05ee1e243a88217071211dc597801b1b3214aa23bc243079f0124637426580d21e1c3c48a6916de2d5c5d58b3d10fa142c5e4414785ee290403487870f121d4453485f704ca0f3c0a39241196e4a2c4098a1908ee217c43e85f70e060f843588eb30de111de0a38265118607ac1df926e828f0f3c034826505ee29043c388c308ee129443e83bf1f52121c7b5928b028e531c5b244a588ee0f3c13282f700d21e1c252928b06663dac9768b64894b11dc38084a488ef0f3c5208a6921d611da252ca6900d21e1c17b83cf0f1217dc520885f13a6525c65c8c25094a1a9423b43cf80d2099446183ce894b17dc26486f7174e46945b244878fee216465d8d0d09350c1e21f904a84cb29040348787090e2e3c5d38265060e2ea477480f11bfe2dea183c0690f121e1c2438a6905ee0c1a132c0690f0e121c17b878914d20994183d2411a9a2652132c11900d21e1c5208487174e29a45d58701171e2c0c3c48b4d15062b1c17b8751106a2ea487984a5079a314c5b2887d042e2e944ee90c51a6a130c26582650b8a49cc5018a0113be35648658e8a84cb) (ReplayFast.packedGroup 6 0x122609491b90fd21f7c2448c432b3240b443e84a526fe02ec46984bb9f5255ba05dc49b01761252252c809075a123e43e845e891321f409487df076620241d6845fa1e22f621d6c8110c4d04a68dc91970251050e21e849482531f7c0a1845f2b1a04a43f587e9110e220c3ad83ac88bf1f7c66987df2cbe050c22f8bf710fa36ca22fd65f0286562c43e9446886311349d344239aba2dfa1d6c3851e320ea41d68b9d159a2d020b2c16501110dde88a921d06c90bbe2528b2c834357d444341438fd629b4b2f81430d421fa40d088bb087a55f4aff41a1828634548dc8167087a340c3ef81a102861a8417787bb114e29745038c5516e62db444188b710721b62177c1a10fce2fec62a8b76828746e40b38143032e328a0a1d1b902ce330c3f587e705de0224a4d8195028506868dc81670fd60ddc3d686732372059c3f4841b1d6211940238ce103423f641d9887e86ef37ac9e641a183421fa4504950485df156c339818b02de01cc2a7808884fb191c98c42758c66134a133c427116606543e08cdf05a21fb42c38d8f267e1a5a109c587092a124c0c882cd00e503d626b808881770bbc9c44023823202ec5d78023177e02e45ec85e501ea18f43278bcd17c613e454286a313d235643718cab14062fac709821318261b64463851904ce1e0c6c893ee84cf2d6c8648463177e2ebc05c8bd909f22a144f48cab1c26131425d8d59140627b463389d90d4635942f28b1f15c62a7c8448661124605ec05688e311d224f44e0827504ce152c0d2879927f509d603f85b520c1084e0118bbf01762ebc07a864f17c618f45e680b917b213e454289e91956384c26284bb0d46356450189d91aca084c5ce426793b217948448661124602b44748db7138224543a6881f0a95084e35185e5211219841098f092b0602b474e40f581ea008c05c8bd904ce231c481426781ea008c5df80b917b2179413388a1070a0f041dc83bf16b6314c5ce4267804602e45ec80f5177e179405d8baf0ea221f45e68d3d0d624fbc4f48cab13b2384c22f866109721e0c0088541091d04e643b84f90bca27a450c861d06ee1d2a07ac02301722f645df8bf901762ebc08c909b163e2b8c54f84f90d622ca46b2800b13d1008e07a8b7304ce008c5ce813917b21a0413a80330ce22fac42f87011c821fb475c899117f109d632480f516e6008c5ce813917b219d499d827517f223744fd88a104860f045ad4275827229045ec41399206008e13380bb175e21f45e6813911ce2f8c01184e504ea2f642f58a8d21d227a413e8b8884eb099c09c802309ba139443e88e727e603d4340807304ea46e4a9e42758e7e2944167822d058602249419574827321f45e6827504ce12e405d8baf02722f6401986710f762fac3ff842310164ad209cc87d179a03d45b9827504ce0ccc32480bb175e17ac09c870117d61e0c02b81bf09ca2f8c546957513d209f69af89f2837f21f41df81be82731d445d7887d179a13e48dd89ef1016504450c8139262e1e0c5ad4275877e03d45b983330c9202ec5d788c710fa3f6c33f88a1179a2fc4a088bd90ea217ac95c426781762ebc13390c904ea2fe433f8bd904fa231c43e8fdb179a2fc41bcc4f90bd60d863848d6a84fb192413a8bf90cfe2f6413380bb00ae177c1bc827d01d210c4450879319be1ff439b8361116510c64628be30d4a36d21bcc26701ea2dcc218897d1a1e0de2218cb9d1b5e2d6a1bcc27517f203d45b9826716b60e24199864915c21834061835506ae598c105821717122fac3fe8cdf11361cca13ac6492012192430680e904e906fe0f591b7037e222213ac0f516e61bcc5ce887d04ce09d45ad83890176015c8648333175e55d41bc899d236e4294444437996b6090c5b98bcd27e613e49f591b90e6e082c5568c910f6621d4405801884fb479c87e427581ea2dcc5ad80bb219219245d78beb071221f45e684f90ddd099e07a8b730c9202ec5d78ae10c1a030c13a8beb10fa09f41338bf884fb2f3427c86890cfe4fcc5ec85eb239109d63c19097271e1cba133c0f516e6008c3798b9c81eb1924075860d017600ac07a80eb07724b6c8d984310456022426c81b1832e01ca07ac649003a007c2ef92d9045e160c274402b81d60ee402b9195005621f455e84e523664bf41b3402b9cc20ee43248e5b0362177c9d481168047192405d83bf01ea008c3c9802b01d207940a8819704ea223424d402381ea2fac05d8baf0c92239c43e8be327e62f346f78d3109f2522c40588270272177c306802301d647245b94023963e2b8c54f85eb0bda17bc5ec934b2b72008c0f988e91d7e245209cd0e1027103d61df8beb0e0202ec5d78757118e21f47ed867f179a50449b88bd918da3862015c0bb0f260efc324802b01d63a1c312402b97f22fac38080bb175e1d5c5b9833310fa2f3427c802b17c619d45ec86b10bd62a244f789e9143218841bc916e80572fac05d8baf04ce1aa46f780f5101617ac5ec827d0cfa4d2c5608ad12b7200ac337808926be0782211c03315aa486a13ec01f0ed6177a133c85f28223aa45ec413995aa486c3d840bb84fa02ec5ec80b90d020efc8ea8beb08462dcc38085f70ca2144408c8b1f15c62a7c199848919ae343c4f7856116b629943c6887d118e2f345fc8a1d0bda17bc8bc85f9027246f4484413980a2)) (q (ReplayFast.packedGroup 6 0x3e1431386b51981273e5c4944110222e3446289cf0c4d250e2f287011285273e65b93e4934b21f41d98b7f1532240c5bd494392862d8244fcb830d4a3e1423185e50e0229ec57d8abf1d26455c174956f122a006c8578b8d14062964764889f19ee250e945873a924721f45bf8b7d01722e043588f7f170217945c2892316f6240c44b4923970a1c041df9395171251043a98811171a231c2da8f272516332c5a449038d621b8a059c6d51102240c00d877b272a2e34967887d16f619245bf80b31f522df465f95f892072e243d4c87d08451d0e50d80b88b8b21dc3a1837e8a97462c61344cf84221ea475a42dd8b360b7458e415b899e26942e2407f8bca198c3308edd02b601fc2a5458b96fa179441a8a5914a629744ef8d59133e281c8ff85fb097213242658b7b1136198c33080ad02f6240c5c193db0db2056c2c585c5139e24ea481c87d25223aac5bf489f88c617941a28a7b15f622a445287d526a2060c0be85fd13b6267c844889b8d62225e43e8b7e91130ca42ec878b10e6219e3f087f10ff2363a42fc22d1ced20e663e842524b1207e33a8b808ffb20643e0c44911711eb601a81d48f571abc942400b9956002c8ff47a990ea21e435d4793a1661c7c38e821121391dae8dc912a8e5b069c0d694a28e074b5c377cac92819144e28985fa8dd71c04034406780ce17f232bc0291869189682f8fd08bc31d5c74045df8d521baa2eed39510cd16d600d8c6e8a2b034428a458d8e0216322b2c02923c1121605f8f10873722043d442ef87363f320c4c0210ac905ce19d8fe882df1c2424240e58ea63ffa044c0e50111058e0b1808882d305a404440db81b6022206fc0df0111037606e808881e705bc04440bd817a0222054c0a90111007e00f80f28277007c0b9401d803a05ca08bc01d022d03d609491b902ee1fa43f387df0f7602ec00b818910fa04ec0c7878301ea008c473829d9022076e41b86ef172903d60b880f511a6177c0ed829c82e328ec5da40f581ea05c45e28b372276034c5b44171887a076c1de81e9092a0fb49af88a714b225cc226817081eb03d41778b370b632a2459c42ef81a644ec8568bc4827704ec070419d97ba2f9c3518bd082771c4c2318fa90b62229480a813b0dea441209dcfa9201629745038a591ab2277c3878e130c32186c09d82ef191233347e7819d099e07544a189a88b633ea4a22413b9f521c3ca2288a528563ea452c82ef13be195c09d44d39abe511225dcf9d1785062643e91b90d1604a43ef818917c62f4c0418bc683131f7c3f38129031e3ea43dd84af114a296452e8d59140e1b6400b818902521f7c3dd9455116e12ec5d78d3d179912ee41c85b4895f2f646ae8bc4894b2f3414ed29d1725076e6da86b115ca2daa0c7cbf917ba020c5e841898f0646fa0c2c023168103ee3878bdd18c62d145e8898302021ac47114017802e04a43ef84a481eb42fc45c401783121f9c09480bb0fd646e43f487df087a0a7407a818f01f61c0c9af8f0724f240a425785770962005c25d88910921005e2f087bb038a06140ed957b053e1eac00b85b10d42134c177ca5d140e1b6c80540fb831e03ec07a829d087a062405d812923721f7c469887d03d20bbc25dc7eb0fd21f7c9af8f07092e40a4196920505d615dc3dc418f81ea0a7421e8189017604a43f591b90fd21f9c3ef818f26be49e47788f78831f10f43968cd10e0607a48fa8f79113e0cb404985dd0d4255ba07dc7df01ea432421e8189017604a43f591b90fd21f9c3dd802303ca0efc25d86250e5a063c24a830107da477c07d472d91a61c0e80f8703170518961df935f111a47d225dc189053a1f9c09488e70d2903d621e8189017604a43ef878101ea1894473887d097518963c0829d087a062405d81290fbe21f407a82efad1e569417794a116c235ec5c040f5a3721fa49af8f0707ca40a40b180f4853b47543ef91b90d1602ec09481770fce1eec14e8bdd24663aa45f3429da19218945aa8b5b053a2d32312d0c90c4a008c43e8e3e8c4b16d456b8a9316262ea44088453114a4cb445b8a5b0b7a2bd47539111187d16d614e8ead174d0a762e088a5265a297445a91c683131f9c3dd87df025202ec0c485b5053a4cec3888811088e3aa43128b968ddf484c5c946258d1646e214ec29d0bf234145b98b5b048627ea2dad0c90bbe16d440888370bf3392445c45b58b6a0cbc408844716962e3c4528243265a2964289967283131f7c3f380bb02521eec8ea81890972177c2fc85b5865e05ac408844717222b0c53f8b4b0b6a22943af84530666090c1c488b724e24cb452c870d0e162bd44ef897f11ca180405592c48bf31f7c3f380bb23aa34142efc5f917f106263ef87e7017646e48ea92b30f0240a439a820503120a742ef85f980462dcc5a08b9d162a2efa2efc7df017646e4959878120521cd41028d05031310f40c488648b6b2e542f28b908a331d7c5a842ff853e0bfa280c61b1b4a3cda274caed16620e545a542f597a22dfc5a89191172502ee05d81290fbe21f417a87111b6a13663588489888e2e4a17acd0508bd03867d48db48177122481687e925f2106c3f381290fd646e43ef87bb23ba0ecc7b495991c660d9439680bb0186038441688d301120fa41f287ad05ea21f425b8fa90a02456c52c84d3914a5112252cd05091d) (ReplayFast.packedGroup 6 0x250c1e186410f861f5c40f8a9515be227c93d81390eb2090c2768ac98666085c2b08c849583228c02186fb0d5218f2021c94d11061d5492188a30086221a045c50309aa37da021c08b008653ca55fc8d5065217649814aa9a1064caa276c911076621f454c84ed0a3d16ee9ca864f017e16ea54bc33319ca3712542cc0d2b9d29ee22c816d07c929963ea87c717d1273e05c88c314451e7636486c7008d195e4358f2d106518f643e851e8787228c7f781fd113e18f423480b90ff60f0c32b891101a604d44a589db23fd195e31e80b90786228c3fd846903fa227c7f78ae917d21f2458b8a9715b621f41d9851f1532096427c81011b8241944f4833d1956004a31ec1fd113e3fbc5748641152a49ec121863d10fa0ecc691851f15321d44276c10104b213b427c8879235d18f60fe8ae90c822a54029927b113e23443dd891110fa147c28582590f0e176483682370b5a21a212bc04900cd07f64408ae9114607f453d8a95017e2e644a18a65017237543fd41fd9fde2fa43e387c9162e2b6c451864f0c7a192432889430a3e11a405c82590d52178c27c87fb04ae273c6b289e913da02bc65589d918ce384c33086570f3a07f43a74a7b91461bec53280b90ff63fbc2348ae9281229ec9ca8259224e37ec8424a7b97d215ec8694a6595d2299440f945a94cb21f428f94091bde250a51dc32726550dae19e836a932715fc2ed4287850e36ea4a1c94317bd095612a8be90fae40aa12ac7c90f86409a09cc25524f604e41cb86fa92871f0c5f0489b8d72264a28fcbcb0f862f2209cc51f04aa250c44d838528be4e5443e805704b23fbc893802b08d202e43fd813913e7193c0df413981721c3c4e7833b016610446958f3d179232ac09c49cf8e1e525c4e984c913aa095a28fc25524f60e244884469977a1f0c5dd4259975a1f0c5d542579fae417212acb5f04aa0e245bb425596be250c44d945f072e1bec9ca802b224e2f0c43e8bb317a213e45f787cd04b230ec12a82571a16360212cca19143e283464f846904b2147a4a1c94316be0e3c5d04943a4f6250c1c78b98937b0c0c4f449a59bde2f224a1d27b0f860e3c5cd49119b7a2dba44dc89b24f60e5444fcb3f0f862cf244dcb5f072a2d12392c32700e5172648285c904321c9244bcd31104a4562417c82519491ea635a844b11751e7e0f588d519e109b60598b8b072609b45bc452d85220802136c0b317160e341cc8fb116c2011459742398ebe315c43b8e36816708e405980b9113e2e02059c0b3047202e45c08b89113614b443e823916fa2cbc1368b8301722e0400d8b8d11362bec55f8b7f105e5262136c23901722e045be826d01661e0432588cf10fa22845bf8d7b16c20edc3cf40b3816608e405c8b8110fa2dfc4048a8881672dec11c8b7d01722e042f2826d0f522e243bd80b310fa239c5bf94e9165e015427c861d13d227b46558c671c2636b425c8b6128a613ec5c38911169102ce1368239170602cc44b887d0ca9225e1368b8301661ea45c488d10ef62a54450887d076647123d4c26d112e2e0c05987a8912f09b43d488e70c9e1e0c2dd47a996f621f45bf84f904722df405c8b810bca09b459780551b821ea44f4878303120ef427d8d0f06622d841058f208f532dec5978b4916fe13e43ae8243075b37044f68811220d08e611c8b49075a2de44d2826d23aa2dec0158b2f025a225a1d6c23916920eb45c4875f048609b44a191d516f61ea443e867516fe20445c082a709f21ac400c47a9875a2e243d48b82934b08e45a483ad17122d8494e8b7912862cbc13691d516f6142c44b4943847209b432480b323aa16ec5c143ad875a2d84136877b04722d24121887d23aa2dfc5bd802b0eca13e459794e9072a012499c895313620984809851e875b006c5c6826d0ef608e45a48243075a21f45bf8423165e142c8ea8b7a8847192496743ad96f220244fd4239912e08e41db8b6107820ef46c38b2f16f2006c23f8b8c847308e443e8b7f075a23444679046875b21f45bf8239171250cc5c188d3075908e613691d516f61e0c450887d205a19043248b7f1706015427c8d7104722de411d8423063e2e22491c6a31ce62a3240fc641152a4e542ddc057037d162e962856112f909b643e8b7f1246006c5c6858b0b762e0c32088cf04da1e2454a80bf11422de459783b708fe2d82136c5bb17062d241368b850b1621f45bf870116f613e498b8a1f13aa34f440f426d924616ec5c1858b0c8221f45bf8b8504da2024544881e84db233c3c388a1070a1764121875916fe29ec57d939504da348ca7484ef16c24a2ca6292c48b7721f45c289230b1616ec5bd8943169226942c5892310fa16ec5bd8943169219145bf86a900362e3441a8b85157e29646b88f85244e0e141d98b61251649942b09179190926965bf86a912fe356471894c90a5a090c5bf8a7b15f62cbca74839522c60dfa4a1c64516fe2a54a4745bb90fa2dfc3548b8514f62bec3ab84f91a6226f4491801b171a2e1443e8b7f0e0237bc413880b0d5234c427c86d50b1629ec57d8abf14063b242dd8f851d26288c60f8b49187e4c5c6aa8b04924751045c6892314822e02491cb89113f204443e921316fd162e05c8b8112462e145be8b2f113e29ec57d8abf1286273c00d89a5171a2de42c588a5254e53dc3ea8c3f22ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee0a080bb0046192c4508d890f7605142e98385110221f40f682ef2b6650dc81c852b184e0ccc0d58447182e399452c86b700760db43098b1726f50bbe424845d26b6200c1638865290507b60a08017162a1bc43fb8dfd016502eea4d8053028a17342e9864b11420e140a090b910fa02ec29d850f096a07b484b80171af229520f6c02129361eec518910d00e60da4163925110ca1a243ff9039155e24c405995ad0a560c3494740bba936174c17781ed0d3202ec52684eb0ca63112177d49b0042135c26a8a31221a49441b441ed83da1a2490f8d8483db17342e981ed23aa005c05c950f0d3907b63ff8c45295a157c55741458c962de40a080231b1207b40a295b3062e03d4a1b852b1cca111c1778b56862f2c543ff41458c9622846c4887d028207b41c2949b1cee19e4344868f1e7235e4163870f2822219418b81b90126023c0dd86d3028a1bfa18bcfef01662a8445f904b04860e820f6c64b11420504232883f0dfe0c5c29f853d096206ec43e85a50b5a07b401184df0d1223c46c244df89be56ca424c0b31bfa1bc241fc1411925137e3d8891088cb192c45081410b0614fc029814519261bfa0ddc64b10fa497a0a0c787119e17640dd814100e216147474141837605043258787119e2dec2ec801b10fa02e4668869d00da079c74786ff08ca1f7c5bf93990b4620ca232c06d1d1e13ac8d8846500422c340498f4d141220fa232c6a10da6023c2328a9b273106ee94888cf0bb2192c3c388a116f646b40a286ff0b561a840a0887d01721b4c04781c103764e644058833117e268c3f1924682832dec3258787119e22842ec84df0c1a05048d644df919e1e1c43e8b7b0c9622842ec84d509be2df483681450cea4cac37f884916ff024c04786d290934e642d1855f293e20cc42482c10f6d2df68cf80930b5a4e625bdc5d9119e1e1c3258b7980a621f40f649a38bb2233c4d1883f10e52ca61298b5096332dac0b58a88962b2c6458a8b290bee1e0447380b910fa2f4c7d3953c96532c642fb8b15282202e4590c83717292c663c08b191642239c8ea9458964347545dc4b19a822475479a4b15962a17940118b1916422ca473d8a531d4621f45b48709165f0ccc4a54b29a8221e045f388e727fd2c8658c80230f020ee48168f2516422f9c4738112964339ec4888a5911a638c4a3f8b54963350443c08be111ce570258ad4111d51146628c8c1a95f70fa40594aed9ec62c844f44ae993b6358c5334ae597b2203c5eb4521830a2f645f1852117992b5610b8b4a8a4314847db4acf91f6316a034cbaf17b201a45e642a981860aa2034c5eb00d11176462845c958342ac6154a85901e2c6253ac40922364612534c0b90cea2e745348be294cb0d9c1188ced06c926964d280b8949313e47cc49a5ac1e3e1445d843d128719f4a82442d9d2a10b474a823106d23a54118869319be182c39b4911a906111caed8e6919d5241e5e58b510e1259a43df93c328fd205640a93b88ddf0fb41fc83e3016510fe17e94d483fb0fcc21f87010676090c62b86ef12fa26041538a0d131225645e28ba516162b3c59b8ddb07aa17c42f9804902aa07f2186c3f314b2297c4bf88f9149e11b41868de9165511de5b28b2d08ee2d1a47ac1e3008d227e5b48cc501a60fbc8b58c948ff72ef45d1875d1c591ce61c4839516591bbe12183068c7b1bbc738462f94b23a4c48345bba81226945ef44ed919e19044504043914613b402186fa84e709cc0f6447588ea0c04437457b876a292228fc44b1a3913b60198a848787112c89b4259a4ee22a20fec21504c104e6a4b85fb067a0cfc4f088e3199e2982021c63d1146010c3fd80332b9e02e46b886751285010e019857b151100ce09c82591146010c37d83c303fa18bc28f84f90c92015444f8033122213b4574850b1e6649ec234c23b063d07f645180430df618f445180430df60f0c5748a9524f604e412c803312223fbc27c850b262e227c50c856103f904e601989111146010c37d83c309da2ba49ca864510fa227c54a851f24f604e40808243258a25f42b08a7480670f0c45180430df62ba41d9803304b20956322922680672ba445180430df60f0c43e851f076613b44688a65006627b46ac8c6708d222843208ebf218a0ba44a18ec904a911a657488a300861bec43e851f09f23fbc3a887890e96090c93d402b88461e24015403395d2228c02186fb078621f428f84ed0f76369423485eb113e1fec211864900663042234c8a300861bec43e851f09f213b47cc43c39146010c37d887d0e7209642dd84691146010c37d83c3076602e43fd85e509da3fbc4de8ed28e73228c02186fb07860ecc23480b90ff617942768ae91fde4e5443e889f0a3e0c0c93445bb8f86228c02186fb08d213b437187388787244423488a300861bec05c87fb0bca13b47f78ae90f760f0c4a185bb24f623d43a8878704b2472c53acf0917d123d645180430df602e43fd846909da2ba446888f5106a1eec45b880b103621a456f8b1b0b6632645018a0113be469400545bb91a21e24722925a8787244445180430df62ba42dd83c308e2215a2ddc8a300861bec2dd8ae8878749ec45180430df60f0c23480b90ff61794574889f14ea4b7412c44ed9146010c37d84ed01721fec358863c89db228c57480430df6118c7f788351582) (ReplayFast.packedGroup 6 0x34c27d8af680b713ac591807501322bcc02d8b0717fa2c7c54a84ed15fe0edc02e407589d62c8c04c8af30f12302202dc05917e22c2c2758b231af62a2457b84471a462bfa02cc4eb164602645798aef00b202e4587805b162602fc604405b97e22c2c2758b2315de016405c8b0f0d622c1c04c8af30136027c939892314062c0c4ef8d590f1a19440288e1304ee3d8a02cc05909d62c8c324809915e6096c02d8bfd163e2a544678aff143601761c38af680b701642758b230c9202645798341181101662758b230c92026457983c104b62c9c03a807700b601e402c805d04be22841a0878317d1097e2758b230c9202645798bf116161d0c54a88d304be2c7a3a1c4eb164602645798b0f0e862bdc57f838784b62c9c201809b070e111c12c425b89d6096c5914c0d9ae22bfa604cbfd163d1b7e58986a90dbd2ff65f8808316152fc6275917e97d3409c7328b1e97c732ec4594bbf9a924caa5c6c32917192e863c28c0897371dfc7284b8d87764c1a5c4c62d13752c6e20b9187116526ee3c2931892e3058c03948c3919a461c20f44eb910e13ac1c98afe89d7230c04c8af309d62c7c7038b17045e0e144418751249513ae27588c3871a2bda3e0cd9525c913ae04c8af307322bbc0228b030f824dfc441876d09d62c5c11792588f8302645798045160601bc44184eb81322bcc3a8876d162e20048c644bd8efe3492235d2db04564caa04cc0991711096e5208b0f00362c7c408921321c9026643e8b0b01322c7c12d825f9aba2c4a12dc8112426230c587409d81a635ca04cc25b15fe097c57b809d0132026c9ca887d15de0e24585810104861f0212fc25b15fe13ac04ecb03048625c43b2809d0132027c43e8b0b097a11ac4dd8b1b12b63fd4105825e89d70ecc04d809f0f0e13ac9ca887d244e2c4c5778b0b0c8a1aa405c870f0dbd25c603a807700b601e402c805d204e1c043ac8243160621f458584bd09f225c44d8425b871e096c223957884b7027404c899b12ae2e343ac8b171736082c121825a973701d403b805b00f2016402e8ff51b7240aa5c6c957013a02647604b89a03a2c8a5c3c4272c49029e36b925d240e1f9c3978c9b014e3a542bb4b8599763d4a5c0c2c51ced2df64628a4c96f71adc3598bc48b330b6c187423fa22608fc68b859909fd005600a86da96f3078c37c883b28952ca61d8929e96432ff44414b158e5e1cc4272822d0d1601ca50dc3c101d646cc50d8b0d8c1a065c73c446b8eca1c242354aa18fea4caa54dd29f29363cb2527c701179128c65738aa31841268e3bf925a89a31704268491189ca4b92478cc57048643fa45fc20b0ef61a2c63e48b1868a1ce4876446b89f2206c235484999ae39c241fc8cd1fb520c619088d503d64a7c24c949b2735204e038806d0d39200e26a92c30c191f066e792c48da7499c2fd465381e60fa21fbc2110e410f661fb83d88c6b0b6406046138042051218dc2cf032601ca17acb9305ea0c6a177ce99167a3dc45e442a9826e0aa46ad887d01720bba154c0bb2a7604dc29580b905522b8c54f8b1f16b62fac0c28bd917f21d64ae48701074e1ad435995d90b6a2c74482933b09ad16d641387c089af07342038258855302ec05c887d20723a643588e6517b904de05d83b3026e21f446980b90b6a06c481c80b31ef6048674c86b102422f7209bc0bb026e21f426b80b92a761c3c15481851f52356a154cfa9207237e44f48cab241655bc8be82a889af02e430941378766231c2da40bb8f0202ec09b84d710fa02e427586139f5254f2275c64b1a45135e05c8137282221f426b8b6b24262da226bc42f0e1e504419984d716a23dcc5e544d78666484c5a98f7317ad10be0c28bbf17b235ec5e64137817202ec09b87810766445400b87310e5e08c427084d726fe13ac03941378f02044a05dc42f0f0202e405d811381ea04da05dc0bb2822044a217c0b910fa10ba089c113122217e699d88b8885f10bca0885f91172136626c87108bf310bcb0045cd8ba6138429f45c79e8e2ed2217c0170f021cc439782310452171c270807309ae2824217841b02c60f92217c0bb085d171e05c920d2b7510be05995ad101217e41f98d6919aa293a09bc7310e5e2ab427084d7028902ee43e80b901763ea43c081370b8e10bcb0045c78dae1f9c556872f21521eda2d4ce1309721b6431a8f628b4b3ea445b442f885e02ec05c8781118e22c465e887d087a5044966445f9c3e2ee2217c0bb026e099e80f80b281771e044628df3017504de5208781240e04dc70e8781240e04dc2178267243e1e0407880a710fa117a133c3b3118e099c1b2445f9012204c22f40a78dae1f9c64d872f241a138426b8093014e05122abc3b901724d2c0758d57236514ee0758a648a1f090c1c482170ac23fb2275d21d1ee9137e892883088cb1cdc26e8088862f4c5c186c30314310b2e0f1907c83630ecc7b4841118d253447ba83e921ba07ac0c38675245d06ae1df81eb093212549e482cb036105163d987b70b52157a05dc141028a174c05d81ab083e459c47880b30aae171a17ac6b1172906ae461814110fa06ac177d33b08bd06ae4088b2110fa06ac9098bd08357050443e80bb028a17342e981ab0de2484c81c82f50e5e106c488920d224a398a0d5c87d035507b67328b568357484c5c983331651)) (q (ReplayFast.packedGroup 6 0x1374536873f045a089c11880f304cd04a643e80b526960224094873f045a08c41618227059e30e43298266811321f405a87b9091221bc414850d14da01c43f285db132a53bc3db95210166326c10382c50582285c02b901f157a0da49298ab10111285e3c48873112209e24cac7b9091221bc41d880b0f5e26540b689cf9eb20faa4cac86f101601e2446cf7b016521be24487b910fa02d49a587e5155e1ecc87b82c110de223443645bb90fa30bc05a4489948221f47f784890b762f9c5d48bdf216e2f843ab899489131ee4520887d016a2f2c5e48bd1174a5a143ab888b1432306c45c89cf091116ee52086a9285a1aa43dc887d016a16ec50b91268b771aa43dc887d016a16ec50bd60f139f1e2454a89cf077a0ca42118cdb00aa338a2ddc87d0b7629cc05986a92c1e010c3548fef10fa22ec45b843d156e296445383ed07c653447b493091576282c6468a169577016400180430e3e439c10b862f16b12ade7188a17913a285a3dcca4110fa40e4955948b14824aac43e90390d5221f405a867d14e602cca6e8db488031edc3dc8f3b2542100441d4ab394462a541de83291056191466d4aab8e5e139426e8aab0e62233c99582cf059224c41f184570cad2aae43e87810289299e104932a94c71dec400912a943702fc9ca8140828723443c383b32512540c9bf807311763dd40c6814293633dd439787f326fd250e5af89431765263e467877b0e9642e24a1d01b0eca23c23e6c385152243ba3a5c64f00ae06fc43e874b0f0319d405a474b90fa202c0ed474396d22d445c986a717a11c865b28bb3169a1a9c5c7425396de04d45cc8b5704a62fba38ac64d188d1b7e19d8b8a807f18ec01f46a383be04340a544fba70201ca212c0dd07eb0b640a543c1882248a21cbc0dd06c90d3e1758fe082fb016445490f5081902e600182e91d920fd201cc887072e00e203dc49b059a47d201fc5d9260a20c401ec6c30d8a011a01dca6706e22a2201cc0450072378c5ab4039808a00e41d8836304622b349448c0b16b500e601c937f008a10445a48425007620048dc8d8316b500ee44187511db100e602292431105001e7138954800b4a24a818acc8007000c5738883000a001c55d800315ce1d443ad87610ec61d545718ac7156e2b6c11783af194e4dfc3f98f0c800b000c0028ac307262b9a003c00315ce0e34002d0d70007433c1e080b915a617ac01c803d007600fc358862113d227b46558cd718ce340456f800315ce1d6c3b087630eaa2b8c5638ab715b61f7c8c68e9b15762b2c0028aeb2636232c443839f1585001644391ff069e22a2001c03f007a02e456985eb00761ac431089ed18ce34044f489d919ae01ec00380050006298c6ad8ae300362bac330866309f6229445487d70faa05f455544fb81722b4c2f5803b007e1ac431089ed18ce356c571801b15d600f468089e913b2335c53182be84e72284139887089d7233c07a945310d2174490687b0878302e456985eb007a00ec531803f07822bac358862113d227b466b89d918ce345c3a5874d0e12204415fc059114a22a43308663057e15b40be92308783220c573801b15c602e40418ad283474a4c70940b981722b9c44180b915ce068c56b803f00761aa430f8de315b600f44f68c671a022b7c09480390ec62adc8c68c551575068e05c8ae70072183c01e803f07822b8c7018ac70cea2b2c44181a3110e1d8c3aa89ed156e2b6c6338d0115be597c55f918d15860e7c55d43c18172302c57340b9817219d405c8039007a00fc56b86a9078227b44f88c67130a340456f8d5b15c613ac5598d13087a00f401d803f1e664bdc55d8943016513ae32492cf1ae22b0a1e0cad70d5200ec01f861e807300f401d803f0ea200e456d8d17143e27541e08acb09d62b4c33a8ad70d52187a275c03f007a1d4401c8adb1a2e287c4ea803b09d500e66f08ae70ea200f401f877b0f022b8c27d8ad7007226c46468d630e9621d48a144fb9bc22b9c3bd8ae30ea200f401d803f10221d3450f89d507822b2c33a8ad309d717ac35886208783183c0d14387867a400a1a0c71516e505960b280c084ef48f45b6425f8ea21cbc5ff425b85420a6c0b481610aa601ca0fac08f037106763f0801b1196325c5ba825b03ea0674459425b8fc2232c64b801b17da327465e8cbb0efe47320fac01b0fc2232c5d888b30036232c7ed8bc109921c043f08c9716ea20d420b8b8b1aee0cd404c85e504b607d4194894b16ba282c727425b8afe32ea0fac0590036105c5c58835197635dc04c88cb1fb62f042f287e1192e2dd419a856707da1d5c26487010f322a8c573947710163f2c4a5887b1432282c4c7882f0e8e1d2439084f303ea08647f18e4722060f520ceccbb11961f8400d85d526362fb40ce8b5d0f1648da0cec2170e02006c4658fdb178220d46bb80990bca105c5c5833507da252c4b7838906a5027e3c5925a8137432c0818ae881332f6400d8bda80f330ac0594077a0d22f4203ac0b903b501765e8819d17861f34576405b8d463cca013c059004e414c027405980b22c3c2758b23017219d42758b2300b22c3c05c8bf1161602645798b131bde202c4088b1f1446303202cc05917e22c2c04d809f0bd61b7c02c811917e22c2c2758b2301322bcc358805b0c82192c5838b0300aa13e43718d65162e) (ReplayFast.packedGroup 6 0x82c55682610dde582c4aa41bf8e6a1cc427280f51cfa20120d8c069077a1a240d88b5716b639945af41b180d21a241d994370c820e1443e9039077e088c080833300f2090c1bf897d0ac22f540418bea80d321f403c868903620484034953c8363190446988a100f221f43c1837510fa01e4344864111a622843a891d50f0601a402b81bf0362090c07f851d070e1c9c5e6890726561834141872905a63ebc1f494a0836301dca32406980d21a2403c887d0b8a1a1c5188ad1036209c45ee41b190fa01e4344812104a240e446984630c8217ac5369233102223640c2892b072a3dec3eb80b3142e06c4a1b4a6d8d1221f403c8121116d28c60908e449257150458845c580d20944469864123aa03d402b81bf0a3b475412888a10ea201e443e824301fe0e1c5458bc5179a2e9459b86b510220e54024892b0a3a1d247878877117210f4229844d09ee02cc07c85c51a0e260410589590e6e098c272830126be124a495c2430e9a147645c8a21087a11344ad80b304c2098c10583010e6e124c1d6c4e526bd0e1e15386b123da2f641d68b3881ff4754128887d116e204454f8bcd030a2ebc91193e902020e5402480ff14ca24ac28e406980f221f4034837596b62d440418b5280d3190446988a100f21a2443e878300d20486090903880d3190446994070d1222843c189f510fa40e427c875100f222dc40888d917b2061438085eb02022a24034837520c90e0608083950701000e001838680b301645184a6980b248c2521c0591f85172602c85c89483000c02c9086942f000c5644139800604e240ac00300b22052317c00300b218ba132c059000609923c9c05900061e4a16ec05900060b724e2c00319090476001811c8017000c02c800a934b000c02c89c4932b016479f491b80063ef248ac0590006418a27bc00300b213da009c00300b2004a2b2c00300b215922cac00300b21652486c00300b2470a368c0590da115f600180590af9242e02c939692130164890490580063f1a477c0591df523b602c90f891d7000c85748e980064eca206c0590819239602c800324910c4e001831291c70164001891a91c3016400194f491bb01640018dd090df000c02c8fe29007000c02c91fc8f73000c02c904e8f1b01649a8478180b24d3a39fc00300b24c72354c003207503fe02c800301fd08560018059042919c60018059186519ae0018af48ca70164578462580b2382a311c05922ed181600190b08bbb000c81e45db80b2000c31245cf80b2000c84c45bb8006016488145b980b2000c7f5459d8006016486d457380062c922abc0030b7114360018fdc8913000c02c8fc4801f000c0074467800623aa218c00311c9100600188e886cf000c47142c78006016460f42c18006016448a426f80b2000c58e426780060164477422b80060164485408180060164040422780b223b210ec0591219018e02c806283e3016448441ef80b230fa0e9c0591209073e02c8db6822b000c10e40ef800601646cd40b580b23192044c07120ed01e643e878110fa01e407781d303e202d48ea8557011219fc08a81ef09d231cc0e78bc7166e00c41138836839f21f403c80ef03a607c405a91d50aae022433f8115039e2cec35488371f6a089e40585bb016507c60f889a4839f040443e80b500f2475407781d30aae022433f811503de13a463984471ae2507c41b8381101625f42dd8cd7039d07be43e80b500f2191404481d30cfe03bc3c683b7114223748cb934b2a963cec3119523045610dc162836710a230e43058d8a83a72904077887d016a01e48ea811510fa02d403c80ef03de09bc3c680890bba31cc17b81d3172e2e4c0f88f7b016637c42dd41d390fa074c5e3847f1675074e201844710fa35c459b81d304b107be077887d016a01e48ea867f04a607bcad98e6514d107be43e80b52696022433f901f01660a6c1048401101620ec33581299eb241aa08ace17207103be044887d016a19f40778115203e02cc9af8a7b29f6115c023843d269639b4b2d4115948221f405a80790cfa02248ea8ab320724aac354934b1ef602cc9af8a7b29f610f422b8047150e596a077c87d016a19f40468a4110fa02d403c91d50c8a0ecc913903925560224354887d28aa55bc6f7843d1ed2202ca688ed6811321f405a80790c8a022408a80ef10fa583c0f894c11ae2571a08ac87d016a01e40448787148204542ee939524fe1d0a08ac07901121e1c43e80b50c8a4d2c0368071022a0c9c4688a9500a6407c059935f14f607bc18c80470b9e15cc438411590fa02d403c91d5022a010c04487871fde19144528a591d72583c35093d90252183425c871d0eb207c422388b908ce290c85b41f1a96a2e5a094d34b00da200c7d7867311c23504305859d0a690456520887d186d03be1d99226811321f452080b500f247549fa407990fa02d40448129148229b407787bb0fea0b4c16382d127e201e41b18369112a182c84b4079a82204541f48078822b21f4a188153022a10c40594115a8220452077ca6d0252022443e873f04620b0c16780ef0e5e1deca08943b022b3d641f140ef94da022439f822d00ae0b3c11382c3059208c4038812910fa02d433884dd0c0a182c13383e9018202cc16092e5112207c47c380ef022907c643e92f5084607c2160cdfd2861099e43e80b50112))) (q (q (ReplayFast.packedGroup 6 0x2f5207fc0bf1a0a008a034c64f002e01e443e80690772052446788a10ef601e443e80ff088e13645c98b8f17221b8c5cc40ff90fa01e400d80ff022e2e4c5448b94822f21f403c811704861dec3a8870f1172209c41281b715162f145da8ba517921c04ae495d903ce345c27987a905820b1c00181ef1342296495341e79432335c95387a902d506de43e8079022e1dec3878a8917aa2e9c5db870109f20c5a0b5c26f03a5052601190c910224a743878b93172a2d2c5c786b1048613e400c406980f221f4034802321921bc41998811025a4a745c98b4b171e13e41c488f0825b111c38880831725045e5a88a8916a501a643e8079002e1c3c00d8069224e03fc08b82530e0204b45c789c916c904b6096829d16d104b6199870f0e02252c50588bb0b8e272456a8c86822f111c0b58b9317322d2c5c78333073903fe5e8832f15122f72034c8cf0036015c327801700f221f43bd88a1070a01a463d8c7d1fea1cc424e87bb025a202408b928b01fd04b60f3864f025a06540a4412d804221f4767808f1dfa06da08bd0ef066602ccaad884912fa33ec9129553280200a447640698c9e233c3bd88a1070a01e400d801710fa2ab403487bb01ea1fcc08b831b01863c8c43283e9251603fcaad922521dd01a63bd88cf002e1cbc03482c91d1e08cc2eb802109cd045e556820b0c9e233c3bd88a1070a006c02b807910fa03d440087f503ce08cc0a48117036e02cc94588090f9a03fea44894280d3233c3bd874b10d5005e3208069119e03fc8ea877b025a005c20180bf15424cac39882c9131e21aa201c017025a01a407f877b119e190485c8aa11629005e09680ff23aa01a4320807910fa207c54a840308ee090c00b8b69165a2d9415384f91501005e43e807901fe47540968069103e190454a801b04e2100c23b877b09da0e141998c5712fa26044248c670166005c3758ba5174e5a0c8fc447796a20e845a38b2b169a244c47d8a4884e309c45af440390fa01e407f91d5025a01a440f8641152a1134059801708ee100c4f88a210b421bac5d28bad054e1c2443d46eb86c22d447008bca8b432da45b58d3d16c911de43b887906662da45b58b65168e4c2435887651c55100e3208069152a11340598017103e04b407f91d510fa100c5b8870908ed100e4c2895b0c8201a454a881f01fe1dec276838523aa21f42018ba516662d3408085a0880719040348a95089a02cc00b881f01fe1dec276838523aa01e443e8361166e2d4402482430eca22fc1304361854e13e41b0850b2cf21c2459f436189f22cac5ac81010e12419200bc12d00d203fc3bd807909d6005c7fa8aad155504b607f80690d16298a07fc06901fe100c4678cd900f2190443e812d1a460ecc3a8878706c2090c3758f7506c6082ca6886ef174a2eac59982a70e020e54390825d0602124c24d843d0366412c9178afa8e4321f45d2895512a6539461880b31b4e0e02377c06901fe100c09683b30dd60d8ca68820b06c2090c3208d230f0e1d444678cd90d16006c43e85c517922f4459b870100920e54130895512a6283464692810e92201c73f8bca8dd71a1c9bf45c5848601e4153858b16722cf435886ea8b1713e41218101072a37048d789f110ee48521b0c06901fe1904201812d1a461e1c3a888cf19b201e443e8b5116a60e845ab8b4d054e1c0427c8e2b2aa20d8440580b314ce2d62201c789076e13b2096c07910fa04b40fecb4b08062d42096c0690282233c07f8cd910fa07f45e48b99167a04b45d541fd80d2050446780ff19b201e40fe858b171e31245d341fd80d2050489388cf01fe3364274801b00f221f45e88b93106e571c4058a6703fa02ca2c5c701054e13e498b8a1f13aa370428ecb3118922ce207fc07900d2006c320887d01fe02fc40f8a1b04a61d0c3908b1909f201e40df8b4b08070e846b641bf8e021584b5240ffa6560aac0348641023603fc2318a95064e06fc02986b10bd606ec89382f716ca59945968b4709f252fa17bc33311620bdc5998b3d16560e7627c87012cf10bde199810105ee1c0443d89ef130a27a41bf8a4904862d3217bcb570a162eaa0ddc7870bb241b477285ad037503fe320806926560aac08d801b01fe1c04b328bef173211fc59e40ff85ee4cac034807910fa03fc0df8b6316621ac42f5833324d6268421e880913ee39348c940ff8036111c07f829d95122daa07fc44701fe2a243e740ff888e3adc07f411b803621f45e48bd116d22cdc1c5829d1726111c0dc8eb70806046c12c429d871621f441a8463152a285c5a841db8c4a46ba0dfc0690c8201e443e8bd5172a2dac40f8a9511621f3c5a982430b1506e65e886f316d103fe5f78bdd16ee1c042f58333234e0e72034c07910fa01a407f8689024236d20d8d125037103fe034807910fa03fc3c18b1501ea50440ed40ff80d201e443e80ff053a2f3207fc06900f2190443e81bf03624754864807910fa0dd428e80fe837f4754864806900f2190443e8891112a06fc3458d890ed60dd4a0888b70a3b090c1c341bf912a224403c887d217206c614e802280d31a240348385112a0ecc1de83bf036221f403c91d506ea06fc40890bf179a06142858bae84e32f445d98b450a162dda0dfc87d00f247541ba82432192063c45b8387174a2cdca508b6900920ccc45c843d037e) (ReplayFast.packedGroup 6 0x36fc4be898313de27543808621177613bc83680ba80ef0efc9ca8f252a7501d6033802310fa01e400b870f00ea2ed42e38bc316ce2d3c23886f5174602cc27c884913d2186203ac067004621f403c80170e1e01d45e28bdd16a62dac1de8471174e13e403b81890f06239c02a8b390662370410589e91a1e3c8203bc47116d62f5442b8e65085d01d6033802311a6005c03c887d00ea11c45a38b5116be35ec59583bf272a3c940f6842e80eb019c03c802308c621f400b870f00ea2da45bb8b6514ee1ac4afc8d59027101d60338023002e21f403a8b51077a01dc0c4878311ce015459b833101a6082c8ff8cb11e4101de42b903880eb008c03a8b4d1af62ccc47380bf0f0627d203ac6b10666019c03c802310fa005c38784f92bf247249c184a913d21c243868d0f00ea2fbc5fa8b5f01ea1e0c39888e7041612ea03accab11e62764358884923fe4a9404d80d5001e119c4e3893b00fd019e00b802300ea045c02b814101fe052443e80790e1e01dc28089e9195623cc4f8898513b205f46b380670eca090c5d38b3323fe198408083950bf6031c1bf84a10ad60cf44824067802e008c03a8117224e1d4402b814101fe052443e80790e1e01dc28089e91956019c5a991ff0bf6030c25c89b082fb005c0118075022e015c0a080ff029221f403c870f00ee14044f68c6713d232ac033817d169a0f8437185fb036e2d5a0bec017004601d408b8057028203fc0a4887d00f21c3c03b850113d232ac47989f1130a27b463380671d6605f45998b3f0b8a17ec0dbc4b928a505f61218101072a0e041bf845508a621dc19e833f03b5052603b8067002e008c03a811700ae050407f807910fa1c3c5458bc5174a2cdc5a8839500921d9412181492d0a06e4105826112aa283465585fb214612e40db41498eca008c43e8079002e1c3c0a489f70cc623040a9843d089a30b4059407780ce005c0118075022e015c0a080ff00f221f4387807703ce2e945a8876502f9079e35883a1174e01a459c417d90fa01e45bd805702822f145a886b502f906e6011887d00f2005c3878ff51ed22f247e094c682fb090c43e8ba5166e01241ca8079178a2a2c41a80230766118c00b817d1016209cb4281b914b2255c1308263056a0c4a0dcc87d00f22e9438788a511521eec1f687b104d615dc0dbd453179105f601180170292296445488b918560fb421e80b31eea061c6164149848601241ca89df12ae38c413082631e1e0ad40094067802e008c03a811700ae050407f834500f2118c43e870f21920dd40a4807704860e1c5458bc5174a2f3459b8811072a012403389df12ae25fc71891ff254a098c11c874d01a20c24182862280cf0e5451b8a59222222a4615817d030203440334149822e008c46983b3117655bc21e8f690822534c9c48492828327cc011413993ee296433186611ef61b4208bd02d01fe005c0118075076601e443e870f022e2a5481c89f5024213e4afc89e919560504059841102710506226955111821c0446c4117a05a03fc00b802300ea0ecc03c887d0e1e224c3278055022e40e44fa81210446140408089e913e232ac4c28139082202cc22688f725ee1d044604139a05a01e48f7826b018647fc5ea41178766234c194831f0502080c6d4824f078e0bec4f540ff802e008c03a807910fa1c3c5da85c7174613e404c902d0dea2eec05987012aa1026600b802310fa01e4387805713e603ea03ac3b308e22a641544023802e01e40118b9110fa1112011c01700f221f444080ff004602644088074804701e45ca802310fa005c3878bdd025a2dac08b8bd9055239948168bd4825b26444bf854c81ff008c00b807910fa03fc22384d910122e4c09684470e1e006c46280f108ba1fdc5ce8b6315ba1bdc19989ef1e4e27a417a412d825a2d8c6bd8b31143636d2096c023002e045c295902d0551045e32588cf0f0e05041db88a081ff008c325807910fa22e44058811091e233c3c385d9143609ca01bc36703a5008e011887d00f2005c3878037022e090c07f8ba5171e2e9c59984470d620e0447d8500822f21f403c81fc81ff21f400b80790e1e008c01b80fb09d21d9407f8a8b166e2e4c0248515253a2f3400d8bd1022e2f2438084c92b9204e4aec81d2822f21f403c8b93088e1dec45c880b09d65a1207fc0690a3903ee5a78b35176a2e8c034c7650b1500de0118079002e01a401b812d088e03ec5448bb681f7111c03c85b1088e21f403c80170e1e03fc1a283332536313c07d8e8d07da006c3588b7d17b22b9408b8ba681ff0404128887d00f21c3c6248a8f17aa2e9c5b587010eae13e41db826b287e37048d780b313d20914078841b141a32ac66b8bdd0ace47ec2648c8701fe1c72096cb95171e2e444818b9881ff0af4485403780d2008c03c8017205a00dc5ca8b31172235ec5b14037a05a01a4011801700f221f4223803701f603fc2d8844725360a7207fcb3508fe2d9a01bd02d00d2008c43e8079002e1c3c00d88c50fee35e401b83ed01fe171c98a40ff888e4aec62785b080d30944011887d00f2005c3878bb5166e2e4c5d28069179240b45b480d303721fdc44f80b280d32e4c5da8a8b0e1e13243808757094a006c5e889c91d8e17ecaec94c713ba1f5c4ef833d14b24a9c485402380d202fc011807910fa04b407f4117a9da)) (q (ReplayFast.packedGroup 6 0x26844eb8a591d8902e62f5887d00f2005c7d480b913d24b7c31040b98bd602ea051c02b10fa01e400b8fa9066600cc2f580a321d202cc05c80bb99ae276476240b992fa27a41bf86210e8a37ba051c02b002e0ccc01985eb006a006405187130e024aac4f78a9512fa507c1bf40a3802e2a4c43e80791f520ccc2f58f0917be47545d484f90c4227a466b8d0f13b227bc45288a914ea1984041856d081629a204dc02b00660ccc03c887d002e3ea4080838b0bd6186c90989e913e227bc4c2874106fd026619985eb1e120e2c08c8fb700ea408490989e90e02204466b89d9057d019e03389e91ab2335c50188a91e02246a033c33300ea17ac25691a3038e1aac08183331a260ba403b8371058225cc490840103f246141ab840b01b100d6015803300f221f400b8067006901de50180b8806b118c7d480770bd6431404c8bb92a9e2e8c6ac89231a263b2401a84530ae5026603f8a931c5227a46ad800a80ff026c2f590c5066612a403a811d19fe1c342008ebf05d20b0203bc5eb023235ec32a80fb152a05c2033c01700f200ac01985eb06660d14231887d1f52019c3c3939508be43a40598f0900ea1c0403b8e2117762ef437a811280ef047459a8b3f03462cf203ac5eb151227bc4d0845513d228047db80b880cf00ac03c887d085e020c019c02b08c601e400c887d002e3ea45e98bdd00661c3c5db8f091c422f5c59c811d1c2612e403393952019019e5d384af0dc6514c5ea403380f2005c5e9802b10fa3ea40198ba7095e13e40338bd50ef6108c59c80550a163ccc2348b5280cf01e40198ba709f2005c5e9887d095e00ac7d491c91bde202c51182a716a619240df40338056006403c8bdd002e118c43e8fa90c8a47545ea8e6517b24e5454a88b116722d4c50b82430dd245e2015c87d00f2005c7d4803316d60ecc03a806723ba298c5ea82550e022f4c5d3802b09f22ce47cc8def13da202c6338a23262e2d4a033c01900f200cc5ee801717a621f47d4870f176e01dc03389e91ab232ac66b873e80ef005c03c8033176e006443e870f16d601d41d98bdd1f524e540a18b3917aa3dc438089bc80eb01e400b8bd310fa12ba019c0170bd601d4019807700fe41247db809880ff005c03c887d1f5227a44ec956f00fe402a04cc811030901de00b807910fa1692019c07910fa005c7d48077006622da03bc017003201dc9ca85eb17ce2d147db8a8913d2542c4ec807f88222b12019c01700f221f47d4803308222232019c099101601dc1d992270c8a23447ba8363018600cc03f913b0f76027ca6887b280ff01dc1d992270c8a4e542f5801717722cd403f897a806700cc89d8f42813301dc1d9878711a24a24a81937f00e6566424a843d151101de03c887d002e3ea403b88b711a20ecc03c887d002e3ea440590b7206a22ec208820922fa10f47ba83e5092a063441680bd0aa63e3203bc07910fa005c7d488b711a20ecc2f58079003221f400b8fa9101601dc5d9968300fe28045398d13016610f420881b480ff01e443e80171f5201ee66b89d9254501de46883b30bd601e443e80171f52369468989e9087a11344ec80b3185a0f0469f841102a63d241f18669040a0b0c15285411f1901d62f5807910fa005c7d48b6d00ea01dc5b28da51a2627a422689d9016619841768def158a15045b8880b082a3e3203bc8350bd614449ca8b2d1f6e27a46ac9213151243144ec8a03104e11541338661193227442b44075802e50ba00cc01b10fa01e400b8fa9003236d2033cda5174d008e43e8079002e038200cc0230036005c03c887d0032019c07890bf10221482033c01710fa01e47d4888c8047231c21e844d163602ca00cc87d00f24b3400bc07910fa005c38780230032006c65b8a5728223fbc0338471026e01dc4a483cf00ea319c0c283ff0a32239c3a8807b118238dc1d0407b8032008c21e844d118602ca03bc0190036005c011806708e204dc65b941100f221f4199928b16d22dac46186b1148d01d608c8fef13a621ec1a089d512f20bbc790821716a20e847b840678046006452b8cb71fde006c469887d00f2005c3878e77085222cc3dd82d1059a3bb45c38a110666274c4a48cb913aa319c3fd807505de019c14980d30c0101d646983bf03d6577c03d4067890e0bbc3b48b32803321f403c80170e1e019c03a825100ee01fc02b814101320ccc05187650031028e5d28ba71af62cca04ccb6916ca01a4596401990fa01e4033807500fe094402b8141002e01dc39c80bb0132090c38780a3166e2ccc17b84f906c21dec00c880b09d5028e121825110fa01e438780d3017e2e9480380a30bfa082c4ed8ff5191a1baa05fcd7b00d22e9a05dc24304a21c3c5bd81e715162f145d28b69166e1ad419980d3009237342fe80f90f72276a04cc25123b101fe03a825100f2008c469887d002e192c03f8119077e239c0f593951e4a06140908811013214cc37f881316fe0cb452384988133008c03f939503d60efc325807504a2019c469801710fa46dc90c96571e4606ac24c834f07d501fe03b8075048609440338023002e01e443e80530e7201fc05d8121286e40e4111810120de3dc203fc64b11a61e1c2ec8a9920da06ec11b85ab091a1bfa03bc07504a2019c03c802311a621f400b870f176a171c5b3809906660e2403b8f1500a6) (ReplayFast.packedGroup 6 0x221a136c34f07cd09ae5018a591d921b6445288a90a1a15c43c642659782179489e4255848e110c1bd4253810225b2125c85f0dad08e62a18660846f0eec7a8401ba82208dc00d920e846f006ca08880b084e32ec20b93090afe1a342979477216e0ca4a8342038652577a0fec49110ba125200dd4110036502c3f88de3281107e622389fa83db1ea48ab826e83cf10044e040ab81560df20edc0470ba21b0c89941d7803e0b620dfc4c90ee23df20ddc24b049a0be417d8f9e83731e8c3d285450a8e150c144828b050a06ec4a589db037235440f741b98b7606e20ddc34307a210c40dcc8c10d6a0b1a0dbc9e91956384c2fe84c30b2906d60b483e48347068c0eb41ab8b2209bca8b41a3845625020c7c5c300c627420c4c753143228d468d8f0f0b1a10c4887417d9fee12520bacedb115105c64af82c6828b033406a803682834a3c9d28a590cbe2682098ca591cf503fe1b98d1681d336649b6883f01fe19fc4418be501d22fda07fd36d1b321d440be8fc881d33ab45ed40b99fb620fc9b68631115a02e474a86910cfe22bc07480ff2c5d03a614d94ef1eba05142ac84de81733f6c31888ad107e03a420b8e950d2219fc0a0829b0172037c16c83e3090211f40a540b98c621354281818523ce592405c915d0a6d03a631880e926da05c45c5826d110903fe1dd867f107e3f6c9b686931d2a1a440a088af064605d430580df030a03fc02386cf28a254e4b299313026218a207fc10d0dfa070407f8628830b141c775417586460eec8f386a302ea18d426e84b30f6e326c3c7820704f103a633f883f030a0eec02880e90fda06220c6c0df05b205320c4c691028259240c491e7029a135416c418981be140c3034185907e407a074c0e9027105c63a8817102fb1f9c36b872f09ca137433f814505863a520b8d36d17fd05263be827c82871a4c68441418d223a5433f82990c2504e61dd8574826f093c1038e10824301441da8f050af5046e0039018822f512c2e885d70596011a07fc4b501fd044e0f7866a81ff141cadd40fb832a310207ad1651e7103c61ca8c5681c332ec9ef40d985120a1413240c7935a0b0205fc091011e1424010824e817b070497340bb843a28b43ee40b9a3d21b3a051c5c11472379204dc0eb290d019e27280668133001c5fd407f81da2474039407980e24caa03ac811251a22da033c7f30e6501765f9838d16e1016e02188a4806b1b7c4a54033821e0302015c7c90f8e074a011cfad2cfa2d7200cc22922d1005e4658d0d198d001e00b8019000e00cc011905717cd008e43e8079002e3ea40038e2f006a04640198017000e01e443e8fa900b629fc5ca85eb00462e4408e807f23fe2d8c09c80c3077235641b28a8d07da2e3c6da88a90ca21e1c52e8a070b51008e03c800700b62e5453f8035023200cc00b887d1f5217dc324802b16c60ccc0338023171e20d48ea848517322d2c10b83890eb2143c2b089c5056e2a0a02dcd71006500ae01a86490032005c03c802a806b005c003887d003231cc01980791f52220402e803500b601d45b6847f172d01d66b8809916c5017600b800700662cc46b88b3a80b70d140198017000e01e4080803500b635c40e38d590bbd016e6248b96806b2f4c6b88b948067005c003807910fa3ea4366402ba36a03ac5864007800e0efc08c887d0056005c03c8fa91ef622ec78488b7016610f45e5880b10220614468803326be10542bc8f8c80673b5c14d884507ca12547a481df1f1a44a4039400790fa00ac00b80791f52001c5b483b3006623447bd88bb016610f4208961107c900ce43e801700f23ea480a4007805621f459b801917a201e45e283450716001c0198cab19ae46947808bb523aa191408d9038806721f403c802b178a005c5e390e901663ea445d8f09116e10f45e5880b102245f44228bcd049e23443c38033152a0c7c194853110e100ce015887d00f200645e88017178e3ea445b8811179a2f1487480b3101622ec21e8f0917963b5c199834508c62d445568ff51792085c54184091389001e43e807900562f1400b8bc721d202cc59b838b06660d147d48ba51ab62f3478488b71796202c8be820900662a541198b511fea01243b28a4f17922a7410b8c81000e2ed2019c87d00f200ac5e28017178e00645e890e901663ea45458b37174a22dc40588bb087a3c245e58ed70506356c5e6820922fa3a4c1748d3105820e2c1998345111e224c32a8ab325f608cc5a883011fea090c024876504c6293c5e4895513de085c48c86a8805701e400c887d002e3ea40158345066600cc01a8be700ea01745a2809b20360154138805b04760c7c0c7405d8c9219445e1901b1ab62bb49c1805d17f212e4384945317e901d600b8019006a2f9c019802b00f221f403a8bb301362d149ca84d28137005c00c8be70bd60ccc7db89e9195646945e191d51f722fba03acbe70bd60d147d4851109f247245f7807504e22a54269407597ce3b0c2694035806600ac231807910fa005c7d48035013601d42fb86450c922ccc59d8a6f00cd01d603c80330bd64314015833310fa005c7d484a90136118c44080a306da041408182e901060b040c284010e1a283c03a84f913722cea051c02b10fa01e400b8fa900663c2401a80a3071202e45f08b551566402a05cc5eb066643a405980b913a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8140fa464f8276162a320c8cb06523f9c32b46118e2611fc32084230c22434c059843d08e2232c58d464b85da110a320c7130c2211fc3dd864108861a9400386470c933a5c217457f8afe1554023464791961916459858b1975190629484228c6b1104312d0d30845188623888ba8c370b0c25e92a88c33227421141cb83a2072c0b5415582ae05540b546138ee62d6c3bc8bae8c23108c20787bd0251181e21187bf081d1806384881d1949177e3458dd6806f27641b5913d067e00dc05b45db8c7e26ea03dc5e500f5171e6be879f0045171644382c28b8717948e088a8871f0e4c1c7844482970eec24d81930295166641e8571108106de35881b6862b166418a423f8eb208fa000c337000102de43c80b681b74b2c06d412188d60482292c06d0a4916fe32d869a8b63196c34e45ab8cb61a5a00ec65b003904ee32d813a8abf196c34a40f38cb6157a002c0f3000916a633e80048b4b1a0400245a18d0a00122cac66f0009059e0b3800482db05b4002458d8cfe00122c5c683000915fe36480048af71b0400245758d7e00122b7c6bd000915b633d80048ad319e400245618cee00122aec6750009156e2ad80048aab1b1c00245518aba00122a6c555000914e641a80ac836f17ac0db423f801a08fa000c0011329041691a879282070414081453591aa2a6a299c7c32d2108e63bf8ee082b715bc0ad41458bca08e2070c07101c100a6014814483eb43740fa45318e2a14d2297c8cd24dd04fe3c2813e805b00b4486452b805a2412109d49b0425148646688888a3b1e14969431980e20c6228cc7eb2339145668488068a1f3144161450da8ae0ee2283d4f3025113b68a6835c89d7301c16144e99f5a111226fc6730009136689a800489ab103c22190230771134e20784450ebe1232264c86d10d20c841ea40c185b20302003c00728150996003826480bb001c02e44bd800e3002011c007004512ee003876e896b001c9f04035800e00d2259c0070dbd01660038058895f001c7c8425f800e097a256c00721411296003872c8943001c72c448f800e3f22246c0071879121e0039160890b001c7bb447f800e1bea23bc00720e111c600395fe878b001c1e24469800e51ba233c0072945117e003944888bb001c721445b800e51321e5c007079511160038b5c8887001c5f2443b800e2a8a217c007173d10a600388de8847001c5f943c9800e0f22207c00717ed101600388d687ab001c46d43b9800e2ec21d9c007179d0ea6003865886bb001c5e042c3800e2dd20f9c0071685065e003887e82cb001c3cb4129800e2fb2087c0070f2902b60038bfe80cb001c5f284631ada1a84352800500ca202c41d81291cb10196003846317ca2fec5e0840d1ada1a9400286af0d5a1a8455183a914b2294c52f89df12e625fc4c388f900ca2e2c72c844107e6065c0b281530ce6043c2aa866d03e601cc0bb80ad058e0b8c36f83d2815b24dc302815d015a17f20b2c00717161b7c1ea410f800e2e2c2208bfb08c633843398cc30aaa19b4039921d02ca043c16c80470722116c1614197800e2fec5c583f308822f94352846316ea30042ed406586ba01941dc83b30cda065c1f24065a5963e3c150820902ce01941f443b3877219b40cb83b286bb0d7433683b90ce61554a82841b07650ee60b383b901e50ece6708eb119860ecc02343a9800e2f9435280050d4210345fd8aa31b4233a44548b75016610141ae86e70cda2fb48de88e105ae0ea4023906b02da2a9c1d9440d800e4f846b644038a3e0ba413740b78cc2199c0d380b687ff378c5b743e18f160144326925e8723001c9bb8391173d0f3e0038bcf17622dd42078bec8783001c718888518790efe0038bfb17e62fb41e28dca877b174c29c425b867200da06dc25b0f65030606d80c0877356e4a8c43b7907608221d9c1c1037a19ccac380c087531e7488043a1800e2a8c5c58bf302b2055401b409ba752160c04d92db275e106c99b43318eaa1d845b7833116c90e7619d91a71bcd05f60be8498871318446f2438789f217ac50740d98f4a03643d14381809244621bec62f1bdd08161028d9282e305c414643758bd65aa430d4197832e10ea1b6cccf0af90d8678e8072869b0cd40ab89a12cdd02ce0598b8a806f151c2a18036868707bc93e40af8fbe1ecc74d87b121ee4efa055c0af01550d0631690b48663191c85a432f801e251218fc3e305363a5218bc33908010c263a4874d0e1613fa17cc0c7094d0bde2df8eae85eb10441b48365075e08d200bc427002d0bbe2138f52859b030c78942cb809610c447f42c386760fcc6d18fa107a608ec43042bf865212f215ecff901fa03e405a42b58bb21df4434425b8f620a7c14d825b008e154498889708553115c86342a786520ebc24942738faa07ba002c00504e50a963438a3e823745141378908800b001c5ed811b16a600146ee8bd4800b001408dc007054a2f6c08d8bd507260e641538b9516722e9c117800717b6220c71e875110722f6208dc2a5000e2f6c08d876d174e0a9e0038bdb07260e645ca804516710486022864702410a960038bdb071a2daa14ec71f069a229a14cc329253d00160038bdb16a643ec59c827307520e8c5ca8b6b11061d443ba877917b200145d34103820618920c1c18308190a4e4b3831084e7001c6b042719f2e) (ReplayFast.packedGroup 6 0x1ac430a43bd8876196c01b8a1881a3193c00386070012235426e844500f20d7421187c90086228c2f2866708761eec0bb87090c2201cc2eb80d104ae1d443be865b19960ee450c8333067a37ec65582c30766004c20881f3202e00f489942578bae108c38488d5088a179421d887310d20c8436580470b5e16b42c1853107721d946fd8ccb1d660ecc19e8a19226632ac00981f281a3175c46a844506ba07140f181eb03e6014c1ca80d104ae1df427082b510e60ef419085ad008d18460bb80710b6118362ec8e8884af07cc1ae82570771137600384dc8c131dfc46a832903c6349483e44dd8c0e010c3bf866700121eec26d88d506522afc692865726be405c26e81e91da9157e9bf85d72265142e32d8444861b0e2c0f94079884601e4186425d884605ce2078471218101e6308800900f2181c52b809880f3002403c825d0f7618440b9855f0012142c39b82cf2655142e211870911aa0ee428581f3054a080c39b872f05861114011820b0ea218241d984f920123242304c333041607ac8f3932b018659fc1ab843d1fbd142e211860d15c2030c03f82c306660e2c39b872f0472082c3a8844506ae323c759425d8c22157c1dc8009084618ac32183b303e6097427c80691b8211144f48b9b26ba0b0a12ec5eb0ab905ce308855f00121eec272868901321a043158643076607cc12e935f26fe02cc1618849071625f40b9425d8c8607cc31583b30c1213941dc825d294a0b0c28584dd08891a0630880090abe1eec34084e511aa0ee4211825d09ba11143b28eb31442261451d860b294a0b0c011833318ae1a0e21e8497092607ac1e444dd91aa080c3bf83291346015432b82fb04f5097627288d50e56097419489a30472195c17e8f2a84bb1cac10584e509ba235421184450eca090c7598a2112b60974435865705fa125c24981e903d644ac1e4425d86020c9c12e8073070a0ddc01146818846002430884e50abe4d7c059855d0d021e6c615468189ca1a2404c937f05864d7c0598849143225f446a83b90f763dec35086b107661a0407b862909de34cc98b85ad13461112340d2f71ff208ec1c280230efe0ca45df46118c2200222afc0090abe1846344847e8abf00242ef86070d12026227ec5e50e750e1e25a83b9070e0eca264ce9b0efe0ca4488872e8953198487186da859b4ea426e93a90b0616fc70e818b04520302102c36506d208bc1e5415b88860d742f283b3096a11dca4b84a91406283c93984f909fa056a070c4b51175002632787bb0c2204a4102855f0cce108c1af800909921a642d0858b00e608b4b0180e10afe0a5ca5e81f7a48e1cc439b816d000a16543c284b1294e011a004c61102520b3400482050abe108c1ae86671dbe0b0c003844301321c2421d90d31d4a3a4c229826704de0b1c4e3802b143a102c06a8a5914b625cc83f89a114520d6430281f71b7519f60f790d31d4a3a4c22982c68ca330ac05941af84ce01644e381ae840b001c10284da8c9722cc2c5935a86bf12d47844205895602cc22284230e12001c004835d059a110c1218625087a1154229820519963c246ef85e50bd2179c2f186ad1432288416382c100b2343c5128985137e249c6dd828303ee48241618023258a3c8408342058c2204a425580b3088a1d941dc875f081e19fc3a882cd0c4a114c22a843d00120d74211844308761eec10282c3099202641af864781aa102c4ce44c98c96191a1afc02b1d4a09ba102c4630166108c384800906ba0b34308812908761eec1a284110ca20d7c94a8369046248241f28a2f040a3a8404c84c90f8e1754039817702ce1e342e1435f86be1cc2328c0b30822002430881291a7e0d9433e86508cff11141c28395004607cc33ed289212500260048667816612ae0038c2a801319dc04c86070c9e184409482cd0886108c003864b001222741d9432f848659da004c0990f8e1f243dd832f088a0024339432f8f761dfc33d8d11000a0a1e869843d00c70f942d4935e8013183c38480990eca2c046338009129100361419208801317dc21d8063001200341434063916e1abc75290d31432289438483cd00c605c425587a680c71c241e6843b1432335c51288b721a63a9435781711b76271c0318667143a0b0a0b8c2e102e10a1e38485f5065e251c4e191131e12286435786ad144a0a1c163467b89ba1cba33cc40f084651fc22246778c9e108c221858d0d4a3664706840e8ceb36e421146739d360ee232cc5a10cb119be20e836506c619460c38654859b0b34327c00709b711c445c430d88e2434a166c4b3059a18440948333058645a420883b10032424c1cb806f061a19443278654861b0ccc161861102520b341d884111dbe1eec00c83972126136c39784450cde0d7443c887708460264186865a8cdf12cc16695d10cd30ccc16142cd8f76184409484b306660b0c166842d0132181c2af86678b521694039823127820a5c23294c28cbf001c45b465b8ea23aca2afc443000e3aa2135c6a504d50b361ae8611025212cc19982c31dbe111420884430f76157c04c8ce7081e0ccc1618879084651fc7848a190d4a32aca41858b0b4217f421e82cd00e5157e308833305860cfc19e81290886108c451855f1e121abc35690d3087a114c1f28059030e127494a80048cb3162c039465587d23ac41024651811e)) (q (ReplayFast.packedGroup 6 0xa7450c8b0883cf35f418640b985a601b40f382130772103c28387bb004612f4218887509d20c742218389017213b44088e0e8713084c0f383b9081e12f4011806d09d20c742218507091e4a64218887505861eec02e9411209a37941c48a37146a084410c8eb9144a1c743d28a85134a383218ed64b063913a6036821308d110c6036821308d2084c0f383b9081e12f4011806d05a613a422185c1091e04643dd8251253210c44d98a351bca3a4c40b941104de02e447e84852bd510c625e821305a601b40f3848f07720b0c19985070f7627bc25680b909da12145068cab2212423a169c2130766103c94c8cf31d7e12f410984630046094403685070586079c1d98581091e0ccc207843b02321eec13782c7123e259c16987010cb6178c2f685ef0862084438f8a15141a25e451a8843062a0adc02f949306b1196e4a48c5d1d4e1c7c421821906290b4e25e821303ce0ee420780230b820b4c2214581881e399404c41e78046084c03684bd03ce13a618e8cb708d10c7616987fe83cf084c20782c300da141c3dd844308d20c74274805d282212b416d81e70a731a9470641e78f7606242c6835c8313144421d85e30bd2179c03a8189141a28944da871f150a08440f3921685b70ccc4f7894b1292453c51a8a0b145220f47068c2b0e3e1f143d28a8505b6143e10889a489d301b41098469081e1fb42d0838b9d5a110a18ec06d042614e4207429d941a335c14e42d3919a0b4c73b4213871a01b4287888280db01b41c68213063a1f7c85f431d842601b41c69308842722e4011831d0a1a1e14109431d80da0e341c284bd1afa10f42268b610cfe20040f2841503f9084e036838d004611345b08d7d097a0e1433380510652200408481e5082a47ca0ebc63b00a210ac2748151008e075c0c991f280db008c25e838505860e2c0f9806d065220043f987df03ca1a44312406d8b020c7420284430132103c161833300da12f41c28e9304261eec21e82a9218222ec45c8cfb0166108c352881904560b1c1fc92d7274e1c0c8dc893b12be296483c817712e6419c1ac431d881e0b0c1c581f300da008c25e838503d6196c023831d29363d6c248465ba93612f4011806d05860e2c0f9840f0b02196c0f583852ca61a4c8dc8a548d2712f41c282c3071607cc036840f0cb61a4c31b81950d45095e12b80b28d270ecc349844d18be02ca349ca890ad9196e1548585a08602ca2c0c7e7097a0b0c1c581f319be0794a0883850d3513a6086842b8c7634ba169c32305a6577a036c693004612f41c2806d0daa13a4161838b03e61af41dc858119be22b40f2842b092a10f40ca80e10c7630122c0c78500a2147436a84050d3a201432d85810b0a29aa34ed1b903ca1a7445d8f7b087a02cc20a84948d3b1b5425a863b0d391af627482c307161a4c207806d0f7612f435e91b90fce026435f86a10d4a156c0c584de8d7f17040bb858908c622dc40c88a514ba281c74985730db91af6036869309d2103c161838b097a0e1402e94110d7a49d404c46bd83e6337c0f2869b9172337c215843d115a1252275c4eb110513a6349866680db0e1425e802300da0e345b68d7d03d61a4c818869b00ba46e427486ab8c9a1a760ca8c048d3701b41c684bd16da295c34990310f3229546be8023097a1474274406d8d26008c25e83850586110c1c581f303d601b466f91b92822295403883230d2222e2036c693081e1eec03684bd0886295c04c82c30666162440888b908a6115426c932b09da17944528a5924e2277c386870b2196016234bc42b046d1a4e40087f30fbe0174011877f097a0ca404986931afa042434ace030a191a4e1c282c3071607cc0f290d30d2310f4226849126be02ca342c6d501c11a0e209932a84a71abc35688b510820ae416d825306291a06704850c8cff38f48184667981640c20ebd2c903ad0bee5c6878b06520bec084463f8f160ca404981088b8f35f401184bd0b8e430c04b80bd171913a671e850c874b1d7c3ad844487470d141d184e8861b0c34161427d8f0a4c645d08b8904fa18fc32d888711060e94275465b8846103c25a8e0c874b0e946058b4084fb1e1413e461585520f92285c4011399137690983b286f30f8c05942bf8d6257e2068c07100da16c203cc3b90eca0de2015c8d5057d002600487bb00f2199c015864f01a2295c04c86070a161372308c5610ada1c9423f426380920e54131450b882223542b0856d00e60c9c1188b29294a55ac0c39251022e59b441995ef09bd137632780090cce00ac0688a570132181c46a800708461eec161833302e615842b6935f00e60c9c23f87510efe1114121868318d511fe46a8f2d10e60aa44fe43bd8efe142a12bc16d07c905ce16188d500460e2c3bf832903e63cb4154879e81a300ac004856908fd00de16b828c8057108c01b81730cce00ac04c9241001100de333802b013200243dd8417119a22ca015c07906ba179433383cd0012108c21d87bb0086181c3e484dd088a193c46a80d1005624d41de825703d2090c01b8a191bbe34043b284ef077217644398531064e3b8a12bc42300f2199c1ae80430c0e1f2426e80d1087600ac49a864f000e00243dd8423079a179422283bd11aa10ec12b8243006e4d7c50c90171bbe34043b283b90cfe0ad441985af0b46430c31981f30766) (ReplayFast.packedGroup 6 0x12f401181e70226110c0e3858d0d4a0cc20e3c1c7097a0b2c65d80b90046079c03680a3022601442078385071616840398323091e0e0c2158811116612049088650891f12f401182cb0b4201cc19181c703ce01b4051811300a202e42078385096a123c257842b061b3c5c07441c7897a0b2c05c802303ce028c0898443081e046423183850a3a01cc0bb81e50b4206543528c051e3e18ec07b83b3038e356418695fa891f383402e442b840e57821c1c63b00a246ac21542cb897a02e401181e70226110c2078ead0b1509de22186a5095d044e9e9827681d30a6ca7782a90b2a55ea051c11301720ee420784bd0706233422180e9014613b205dc55b0551028e2e088110eba228c05c82c30876079c08c802304a212f4231848d03aa028c5018e3504a622e2051c8110eba17040ea82b92046028c4ef8e1b1c6210c48658f0f01aa02ec7e984bf0596148a0eac5c110221d7451b8a3d13be38c42188a072196035471a86e10d5e0752051c5c110221d746f280a3146e28f435789df1c6210c450390cb01aa1b840eac371127e0752246c8110eba10ec3cc87090012356c6f286af146e28d4718802f067503a625e80e900ba122e176858c886338c44ef88110eba432c2fe88751ab61abc19d40bb91de039405d43838172044c25e8383082e0fd6059838da086103a1c1c06d1166044a1b8cf0f06761c2c200433b9e1e1d243a3824709ed0c3e35490250801044e05c840f1022044a0bad299116e19ac45c4113867602e404c83b9081e0b0c21d802304a212f423181750b6e16f4089850725c21f2c45288b914b2296c22984551d723a9c040826f107a25b4187805f055617249958484822702e4207875d116e02e420783710b7a0b0c04c8c2b0166079c25e843b00da008c35883b30c6e0e341c4932b09da08dc1c18a1919ae447c50e9299022622e21c1c5e50d4216f4199874d09de144c31489db13be03dc6188a5907064a6488f8a1d0c450e3605c8099081e017473d88b914b20dbc718848c86e316f42db80b9013230ac05981e7097a07ac36a8023070a0d4402e80091cf6383445c8a5914b60dc422984551ab23a9c514826711c6271c1c6957706021584348438d8a2e13c430e854910ea1e8a0bac0b9058602640f384bd06760ee42078023070a1d7461580b308760944231932d00121f2c0948351253222dc35a86b302e90e261918413053659d21a8c1eb06a20aa426c84132ca50d462ad852509b105d699687d30fa20204163896d03de0c3c205817510810cee05c840f08860cc435786ad06764a64163433b897a01b405c82c30132110c011846306620cec20783b90b8210ec128875d265a1f443e981ef143a22e452d8ea704a50cee352880b282222d43d887b30ab61534141863d0166036c15487ee8663356c207431da0f62872186d2991d2622dc40b857281bf19ec68880df07e909de46695df064639da05cc66701720fb403681e7004612f41c2832911061d443b087550a1a141c02882fb0a3a04248f9886d03ca1754039423786de22e2109c7b10412153403940b991061d4405c8023071a01b40f382130cf6344406f83308427378c28341fd82da20ec06d414385f6027a05cc38d09d6008c1c6806d03ce046425e8463070a0ca405c929f16da050c5bb88a914ba281c4418fbf0ea207f45b082130922071437085b310da0bec34a4213804612f40f382a90c7e1a520fec8a914a63a4c52e8a07130e113419d8c2b1d9a0f4c40582e310da09bc2d9893d0dc205e40ea414386524a7c5b688cb1e9e19148748b6081730e3425e80b916ee32ec6f084bd1196008c1948d270d2902e61c680b916da008c25e832900da079c1c288a914ba281c4418751026609dc701850d05f6042404f80930916075a099c8b715721b6205cc8830b8e1d84286406d8266008c25e81e7017201b428383850652084c3404133826612f401181e701720a0404c806d0586141c3dd814303fa13b20a1c4bd0046079c05c814308860e1419482370fc63cec0f2869111760b4e35285a4846f12f401181e701720a040a18443026602641c2806d0652084c1dc82c30876141c3dd805d046e284c62e8eb9140e296c3179179237a287445c82d188a611542ce42378eae3df20fec8a514b23ae44ef85fb0c0621d41a88722828712f401181e701720e14194814282670e1401181e7017212f419481330287526c94f4133870a12f401181e700da02e41948213090a110c1dc850705a204cc0fe8f3b0eae3f3c0a141fd80de079434888ba826701b41c2802303ce02e425e8329042612140fe823710aa216c423844309720ee428386a10d4a1d5c09984ef0286169479d41338c6218a4570858723ce01cc0998a3285a3008c0f380b9097a0a0404c87bb1ca907f61c284bd0046079c03680b905860ca410984430772141c2638281013210ec1d984b503fa280c5008d5919ae3afc8bc8a1d1a260ba40f78371058e13d430f41fd896a110c80284bd03ce02e41c284b505a2395c0fe42d1896a0ecc1c284bd0046079c03680b90652084c22183b9050202643dd83ed114e22ec52c8a5d06e235645038fcf0c3d08dea4d8385097a008c0f380b90652124c11b843d1e76434c02e4281865234244658696842701443c592af05a20a020a1c1e70172050c04c806d095a017416185070f76))) (q (q (ReplayFast.packedGroup 6 0x206c38485690d120d742f28e7705561e6400480c91342262c51387a304d2151c92080b3088222f414586b500ed037e3ab8f6e819339dc3fc88c9083e39dc05983351a960b0a05ac81b0f320024384843b016a07cc2b4868906ba179492080b30372289c25989a0817347e41d940b59192206c384868d1976080c22280b90772176473b80b5064e1fe43a8887281732324384868d1976080c222881b0eca02d66cc835d03d615a429785e507620b0c1998cca80371a34221801b0d4a162a00dc799003622da051d04d0165028605c888480fb3e3c1508415233101de059842300121e9414487a3087603642a283a107e2445c02c4043808604a42119631114901b62b084d926fe0c9c3f28b790935017606d8c2c8077204420740238172007c03e84b5004612f4050832900da079c01d878b171a042412488b7026e001a01dc0b9003e01f425a8e4501720ee401d801f00fa12d422183b3058610ec25e80a300ba002400384f900ee289c1be8269118202640eb8283087a484203bcd591c6201dc30f40a380fa02e425e80a1033a02641dc803b003e12d422183b3058610ec03681e7004613e40ef87510efe141c17c80a314062964764917905a2344a051cd591c6203fc30f403b8172007c03e84b5014201b40f38023097a00ec17d8b8d040e3c243d984228077028401180a30efe00ec051c7010a0d00ee43a80b900fa110c01d801f0766008c25e80a1065201b40f3811908c61cbc3989091097208b497280731196169404c84ed023a384a03ec03b003e02e41d980a105860ccc03681e7004612f41c28abf05320fb49e9809909b2157416782c509da178c03e8e13292e277c52c88ab00121edc2bb87011fe204a203ec4b91fe2121203bc3730e9d00ee01184bd014202e403681e7070a00ec04c88cb028601dc9e9829880ef02e400f84bd014200ec04c819d00ba1c241618333070d00ee00f84bd0172079c08c846300fa02cc05180b5076601dc6ac803a816b028405c806d03ce008c25e838505321e7c0b983dd05523c5c256407787661ac42218e9300ed028e05c807d016612f40f3806d05860ccc050801f106a028c389817302b605241c340a381720b0c199801f076617ac4d08a59097a008c0f3806d01420ca421d83850a0e028c028878b157e0424957844305ae0aac50e91bd1d4a0a72051c3b30d620f3a03ec0b9003e0ecc3588f7a803f028c01184bd01420ca405c806d03ce0e140c9819d0132032414c879f07da007c28380bf2896175c2e8935f00fa13642b6918080fb0ee43ab8701058602cc4248a19105e25f421e860f066610ec08c80df02da262c4d080b500fa209c19d40b58be2183c08c80b50332513c02340b5816a0b0497b8927020d05b616180b310922864417897d0876119ca06815705060cec3da882701e60b0424e8927016a041c97b40df8be6056469c40bf8c6e1e7c14c8329107620a421f86c508b21a8c314913327920c6c05f884d04f1007e31b879f11aa07ac194877f1346037c1858535107610fc01e86a30c52052c00f8508819302e425e802303ce01b405080a30326067404c879907720b0c21d844302da077c3a8877f0a0e1c0475282f900be03240bb8e93058e07bc8bc87d704323aea198c5510f610326064817788a64332064ca1d1d260ccc3808a59134225cc75c840b02ee3a9430782c704560cc43828359190e03242fa433192be1e6483c82130166113431e405f8e023a9404c833308761a94874833100be287445b8a5914a6209c4d085f30be23a4c02c82c7016a0844487895f05210cc6352870105f23a941988a591e023a4c174816a86631c0417c8eb906621f5c10c871e86630ccc38089a121d208740f88ea912ca1aa441382910422091448b42f9a37a30746ed429d83de095e74982c683bf0ca412b886c81bf1dfc06f416d8886202c41d88291856077c08680b305523c0c0e18ea902d9095e19490f704ae01bc2e5829d016630ac4058f8c853b0ca41548f8d107621443c84257a1ee4b9442887b0832702e400381930ca108de2c9828911c5075e05c81e7004612f404c8113017202cc05c8443014212f404c88cb00ba01b432286a50a51071e46593c508c2264c9cd41938172028425e802306520e140c98f4f0131064e05c8007014212f4004805d01460ee4161806d03ce046423181930252071c0b98442838f3aa43848e931d4a22e41b78453058e09bc4df893d114a296c51487a319ae3a945008a19284a340428b84f30dc21eb4030854883271c243ab829d143208dca1240a3804612f40508329017201b40f383850f160bec5c68109206621b410382491b5218fc2ea80a3268e1ecc0038c2b06f1028e3c5851d029201cc0f281d6814302e40e3846901720284a08800900ba071c04c840f03ce008c05184bd070a09f42768e0d0f0a147402882f9076612d475181eb0c9a1734602926300e6595c0c9904304ad0be628882c3066610ec31d82cb088607ac602819507050b2e3848e7b0d5e1ab452c88b924e21e04718845305f23402050c0b9038e11a416581c7014602e403681e7004612f43c28d290a3a103c0288385102230ac05988b9087a0cc42218405096a1a9431d848103ca04fc03980a1091f1534add4481892a10541c143318f0a147402881eb0c9a17343558072859702e419841c78172) (ReplayFast.packedGroup 6 0x7cc19984fc818f0ccc39d40ad8c8a1fe432c406b8552125a00dc01b02da029403580ad0846081c05280ad095a004400d9411001204a40358443075e103c1ae8e0f077201143378584815b02940a8806b80221a2452b801b015a029400888cd003e12b409485692822108c004840f0c1e0d7400e85e5016601ac28884b3016a453c0798e530d661ad42b18289018d01ae1ae83b90966037a00dc0110036295c00d8011196e0294035835d015a006c21184ad2822002409482c3081e10ec011833303be25f450c80e51da23c3c08981f301fa15a42f280f31342453c54b8a2709860ac40b78f83057a26940b888c080d71a2400dc189014a081421184430586004410f835d0d3208841dc806b003618ec28e8073032a04e2035c0a5081e028c052870906ba0ccc0f984fd081e56140354221814a108c246840e831302942078129040a50442118443043e0d7421083b9095a002416180ad1d5a062416d421f814a08142118207814a122c2214173882e05ca102c0a502a3103c2218ead03421612073c3b103ca039c0a841f580220ec42c59092814b0294008813b007207d40b68613110507de00884270eee19bc23e83e5030e3c4c32c41d18cb208c421c40e981d2156c29240a584e207d40b6813a80d70744008806b014a1e1445686590b1634441919603049e07dc23e8d48814b0ea4456858b0e6e139c2bb84b1014a18a20ffd4d101ba08d403887b70b5615420fac13b0fb6004401c839a83bb17944fc400da182203c21e800d18f106f600884171e0e06f20ebc011082e056c2d0858b00e60a6c9bc83e908fa07720dec011185a4de40c382f4814b029426f41a1802216842c587ed00e60a6c1864185aada1a945608b828227044c008416d8022109c96a4121996e004200ec68f002232dc466801d012903ee52b801081eb2b3c6fc40f39f661e92042c2450522246201dc41d012a342470e818b0ca9007e34780f48023004400f816d0276004400f816d007603cc0428d4503410216008801f01f6021409090e9088504862268887072633245cb40fb827605b2042c011003e02140b640a79baa110a042cf31007603cc3f08095083a004400f8121110e0e140a4839118060d9407d82210b560374042813710a64c1c4a6401181e606f401d801f0242061400880a7058602cc0ff877f0dae07461168658814f048401d80f3037a0614a3380118022029c3be8f670a9a15dc61181d6837b3bcc23881bd117506162c580f3030a00ea0decef3037a0b0c199802308e204a4090835d003e110c217843b01e600ec41a86ad0d5e162c380818501662ad41f781f51316266c1e9846d1d2e0b8c15682dd052506163f081fd26b606120dec1bd070a05242c591a90b4258b20decef308e222ec779803b01e606f405981290e0212cc1a2847102420d7400f8443085e10ec3cc86ad0d5e162c2d08073055607d44c5899b1406074410288271d2d0816380826f058e247c49b895f03a6132ca4b85e90f02057488e83db12fa41e45068cab0e46173c14a92be83eb25fc4d087812239075e2d0807283a307441f8846e811f1ab4357808e837b1f840fe841d030b0fa42d0858b29ad03ce32780f328ce00ec3f88d4f034103ce779864e811f02040e5896d052d00ee01d88b7011e00ec00f8443085e1a9474b80b30b1616849ad80f3003e10a479c403b8076023e079801f0852023c0088cbd097a39aa0adc5a10b1646a479c4147830a011a079cc0f04b9025620e88b280d7192c2d08cde803f007c035847101e6051c04a8568828f3534161833300461f843cc812106ba10bc46481290e02490405983ef156a11142b485e5028e268443d8307073a2a5c1a689d5131625e4123846707a6056c4f38159020e41e44b1892882b71ac415f88c10772202c2ec878b10d103ce035801f00ef01dc21140959a9a1f844649241193a03cc73380951ced03ce4648b811499035e3aa8b6e812b0b3c78b87b701ae03ca035c13b1a9a007e0f3801f012a01acaba8023183101ae0eb81f5049601aa04ac1d703ea007c03580a70ea21e14afb406b82b6007e00f82a1043e01ac13c401f83ae0b1431981f5037a007c04a8148837b3064a0885f8812b1074090878522a208bc102818719de0fa47588a0919fa0254103804704f606f431485271afe463c399424b8f0a092a162c1f503ae0b14011839122a20522162c887076611c4544856885433d7473b429788e64af42374279a6f239da0c7c599031d07d60fa808f09b507d601d808fa176220c3b38eee803b107473b85691b86007404780dd039d079e20781e19022136a0ebc1d708e2075c682840e83af075c5c78e3d1739075e85d81d707361f9c71e8883110e1d44309839f231a2d920c7c18f1081077e132856883af2bf412e41cf87ae061c8c741b9866e0c5a0c9c3350d5221bc4b083d903e105ce45d843d063d04862c68689024205b62218dd5085d056e40494828243048409dc023110d007614b81e103ea0072047c021231e04ec0478efd03e904860ad8121110d056e3448443085e37542c641218722052434493af024210b40ad83930819056e2178b991c122e3a0a4c38f2bea10ba08ec1ad1cdd03fe21d82c100b2073c4d691130e9e1d9427f40c986ba17943cc8009087625244d08a2913ee03bc3d240b5a5d202ca03bc0b5085e)) (q (ReplayFast.packedGroup 6 0x9c05085e50192003421785e50c1e026436a8da114b211c44bf91eb04aa2902064c00d0ade026455f808721861eec40581f309b2034c45288b90fca404452c8a5b084625cc51488b718ee09a455281ad0b2605c2050c00d058602644a58a5312de02841e288a70e2e0d4a050cabf0f7649c2013c00d0132191c288870108760ecc23b85e3218a27bc4a5892d13d228644ed889b1f7607bc0138991058e10bc41382e911721a8417290c30e9e07cc30b9074812b00743344061866e21e40308a1d01aa025405040ad858604a40208669015902f62f485dd005a074c3018cb5295102b600682c3013202b400680990e0257641618647087602f421783c5019217a42f381f10802084453e835281931c0477340bd801a2354319860f0bb214443808099087602f42f285e90bce15bc86186ff03e60714aec80d303de07c447f89ab0802133c4968a19025e08fc02740bd801a1c0404c843b13de252c4be8a191416225c03594a903de47ac1634095881602542fe40ad8fae029620482191cbd028668f88dc813f102c06a916c812b27944ef897914b20d6c38d88aa808300341d985e30e02026421d90c5008227a450c889b00d609bc1998477129629645059179143a52a40e9406b904e58aa020ca0d1956335c26789ef22f2287419c802d069617fa00ec01d1299007e0b38f3b03f900761ff8d47110e12f41d190c3012e2e3405e879e802f003404c8c25085d004620a806a801b00440068a57001a1a2404a809f002200344668041003e504400b84bb0ad2108c2568009025210ec00e835d0166179425980b5129626848a780f30d6a1acc4ed8a2709860a2c14480d900b2032c2fe409f801a35340204095801a01046a680a4808300343448011001a32dc04f403b8552011c0f18494801b00440068d99043d003600880ad084e003401d81d10192110c35284af01920d7422180ad001a004401d819d0d4a179421387e713f210e44ed89ff12a6082c00b8445002217ec2fe86db0972030c12f8d3b070a0ec412181f3024a098201dc0c9084600ec0598041014241342074041807606140068011145e02b201dc0c90846003422180ad0082103c29c81f503ed0036064800d007602cc008819d071900ee00680ad002e004401d815b03ae22b432c85a1076245a411281ff1a7500ee05680c900220034213835d088617940ee89db18c200443528d3b0762395c0de400d819212b42118009025202b401d840f0146005c25d8011084e0034105916906c60da40c38cef08fa3b2c0e78094801b1c7c4c6800c807703241ae8443002e111421d80ad014200ec2f286a5096602cc05a89a11292208c41089f7028a427c07786610cc6151c0ac815700b2085411e8200819302b4052803b0142005c80e8b5521d22d2201dc01105de232c01d40ad815a04ec22180170022037c0ce858d0d4a032422d40df827619dc05640c982e60042056c13b002202b409d80170192407c059407780ee108a064c13b08860b0c06484230082103c1998017088a008c7b9835d0bce17a400b8445084601042079299001219e431283a5048601d41108a191442115402c82c11a1e256c10689011e42429a020c01111961fc402040c98276004404f80ad833a081204fc13b0252108c1ae82c3002e49b42224077800e1c2406440419e52004200dc04113ed005e008801714ae004400d80170fe21dfc91b88cb065203946938be2802f006c0569241003602b400885211a9a008c00b8077013e2f247488ba4813f037c35885eb0202006c00880ad0a42027c9458fef2d52140204fc0111196027a056c01b01f6004419488cb084e0ebc66382a703223d3c0d98d09015a071a080c01100360bbc07dc13b00ed037e050801a815b004419488cb0f16349c0a18cbb10b1028600888cb015901de008801b033a04a425680a100ed027e9e9820280ef005c1d9835d003600440ce84230012232c40d92b700ee0ee425a878b016a190401d8281013d028600d8d990021006e00d8017014a0ecc052840f1aba03ec221401b814a103c0508423002e0ecc00d8689136e110a00dc0a50142108c00b835f014a0284094840f0846203438081130846002400b83b3002207cc080809f075e15a433784b30035027e1618023013d028605280170766103c09084b501060684257409f876607cc080833306ba034c2f189ef10f649ac07989e912f204742268ca1154a0d54158817080371ac41ba40178022006c4658329002e02843f8877f197a48dc06f80e50286027a072c01111961fc43e040df8022232c3bf8cbd0fe203944d14017802e0042050c01b00223664008801b119602841408143129a037c05080110036232c14081430012108c1ae81290022006c14088cb077212143ab8f7d142632e462c864481bf006c008819d02de04e2050c01b02a205b40b7809f0ff2028432c40d78666034c6558d0f06ae1c64301409f80220ca43c588cb1a4e32ec04f86570d960bf470a40a1803605b40b780df1c963fbc05080d70eaa2cf409a84fc81bf006c0b680df02df0044194878b1196349c5c2416d82da04e409482c307720d742428009084607cc3ab8f7d01a6284c65c908a82db006c00881390339054600d80110a42048403b813994960282072c0110652232c4338657246e0bf42eb8cbb13f9037e161835d095a) (ReplayFast.packedGroup 6 0x22e07e889704dd017e44381210116017c084888702520074217840d085e110c28f8ea50eb21d5c380875101320f1416185f70c1e023c0628c2714b23ae40688423000e0bb48698c7526ae112463f82c70e46257c10c8211051903461618443085e183c04780b3088a188435285a9003e169479d807323260c9421e91ce818b026438b816c8117221c221805f0212022a047c51f01320cd44248e9708823ed44be89990b363d9417980ab0911022e4438099078a10bc1618129003a17dc04583cd011e002421180070286309c72f8a4518ea4d5c52c82111c6201ac4d28f08811f02641e282c3106a10bc04c8ea50a3e023c2a58c271cbe296452f82191c6223e4035826f12ce0c442389050811f20d4217809908761f5c3ea80c50d4a16a400f85a51b4201cc52c8a5f232638c447c843d00d6005c04740c58faa1f5c3dd851f1d4a475c45b840303960b1c40581d3018a0c7452f85b311f211d202fc88700be0482062d179237a018e50e81ee80bf0344443805f058600741d984430252186408080b30e020ecc25a8443013210ec0318717117610f4062840b02db0ccc541410182b60262068c8870252034404c8e65081d0346443805f076612d42218129003a0b0c04c85f70e02022c068861900c722ec21e80630bd60f7a068c7010012034452988bb087a018c2f58b2e81a302643ea87d7087628740e981771d4a3afc13740c58202018a045c0b322a6031202fc8870242221c00e81290116017a04ac803252e09ba045c75108860b0c04c85f70e021d5c3ac83b9088a022c06880090846001c0b68ea9079a05bc52c8a5b1d7228a41348c771d4a3c248698c7f0d5e1c8c10c809482df026421d9179237a287433e40d183e61c04161809908761e64068816d079a03ec4528ea922f6296441288270e7a25f44b9833323d60dfc16082c701f20c3c4af8211122e0d4c158829082db0b0c04c80b302b721244be8c2b0e7a4472068c09908761c5c06880b301f6056c52c897314f204020adc09908762874080c6a51d4a0ba408040d18faa1f5c06780ef1d4a480c2dc90cd058d017e443801d00be04a2006c00d01a1056600682cc817f003405f4157801a16fa0a8c00d0b6101960068064828700341df4139801a088a09ac00d086d0496006866c82430034234411d801a3d7a089c00d0809042600683d48133003404c4107801a1a7a05bc00d0865017e00682c301321c0402f80090846001c5228c2b1132296452d8eb91c6228a47c0871f18ee09a4035850f116d017e0068701106a110c16180990bee1e6406280fb0d4a02dc8bd88a51d52280452c8825104e22ec75c871f0e3a084402f800d01322294529899f0ad6130458886650be6069402c40b7801a110c3cc883501321f5405b8a5914ba38c4503806b00bf3a4c02f81ab193104060778256816f003404c87d50fae110c1e68799106a10ec50e88a901de017c113893b03e21a9438080b71402286444b806b11760d0c0cf82c6816f269c3808a0d016e30544f784cd07ee1aa205bc9d91a1e283405b8349068e167c93040fb80c6007c154855501bd031600687010586026421d80b3066a21241fc8a19112e01ac90182c101020b1c4908965018a03ec45384871cbe296452990791342261ca4e817b292503ee1fc83350fae03bc50e8a53133a2a0c4c3817b094503160068099058602cc1fc843b019e03bc45384871cbe296406282191d720412077c7d704e5033e1fc8335019e267206ac8d501a9022e316832901150216199870103e20874354896504220212031c01f00c5039600f83e51d620aa42bf80df8ab6137a045c3bb171a022c02881090492063206bc57f09bd0356a2581170bae3be2065c8d50d06080a064d36b157d031e087802d91aa20ec434886b0ba200b205ec8d5017902b699586870fca0c9c0568b7920fa20ea05ed36b015b1764554406180c221a2050c7b315b221ac175832a812b08440b84061a1ee1ec2026c1b5008d010e46a950d007901060f48010805b0c84023401d801a007409d846880531ff41e182c7102a16446cf401d80460072013c21100b10076013800d027610bc00e80650c9d009e006813b06ba00b41dc8099058604a421d87571d8e01043078333298e17a42f38029004d00b609d835d003a003428884630132110c1618129087620d401684450f160ca402181f300a22e341dd8109206610ac1248da904164d1c54883788087003404c83330c8e04a438084430876034c063899d0bd2179c204802701ae25f450080fd1f7e1e041bd845300b2173c6588aa4804f003404c8333133a10241fc864702521c0421d95d902ee009c05e81d30f320844552824512ba14b44ba402d8e0245cc10b87592bb200b432386bb03e207bc4aa8a01143224044b489cb1a423efc89f8015058e0724026402d90f20cdc19c8061005a2772013c00d013204a40048423095a010c29992710bd219c200ec01d02520d741618027077212141998023001a1d5c38080990876531c04a80a1042202b410c80bc815b102c8f140a19952321a04ac00d08760264a6385e30bce17a43ab8ec70053034c06a87d70faa07bc0148925099e09144be92c506f606a408340278046003400e81290586026404a80270fae102410c835312e65a1a013c095003a04a41ae80ad0eb21114380835d0586)))) (q (q (q (ReplayFast.packedGroup 6 0xfe419a86d50efa177c1ae807b00c3006c2118009000e01dc384865c803b18ac99583270d16200400d887310d63cb432b801d0df23eac17e8055093259fc13d83c8803b4cac00e8a510cf621cc79682d90dca34cc314404d91aa00ac9af8202806700cc443809905860d74026842f00c20ecc2f1812c80c3221c04c804d078a10bc161808b002e1b54000860f0156108c00480070e12309c8bd8a5b133228a41e188b9116e1e8c2248092809b00cc443835d0586022c00b8001013e108c00380950e12111402683b30bc601841dc87651ae901861ae8445009a0ecc05281f313c625f4199832e809b027c004842306ba013404783b903e61d948e980d31956343c5128269050615b426c85fd10024f0443c8060818b1d9405fd17b23a502c62ec83e081571f7c00f856d09b2084c14d880b139d029646a90c303d615d42bd84d90632011a04fc7df0ac203a426c409580561dfc9af856d10021842047c56f11aa07ac89985d70ba213649af82a921b1022e01980170daa0004443809908760b0c1ae80b3066a21244f48a1900f601341dc808b0766178c27c91a3013e023c2118009000e1c2468080f312960b7c14289db122a4a940f7408f80021f7c02688d5089a22e440589a30f661ec455685770e6d022e04c82c30166212450c897d07f20cd41ae86d50002183c04584230012001c384844d1182023c0f980d306aa25d44b78a29130e1e943d184a5046d024e2c988e2811f136462b911d077a0c9c222823b07763522045c35d00020b0c059804d077202644248a1912fa24b41fc833508761c4c41a87990fbe113404581f301a60d544b7897712e6261c65c8a5908ce503414187b309b2202c8b6860311560aac43a85e7098a29a43ec8179145604bc474851b1e1d022e00087df11aa315c222877f24b60eec05f407b813221244cc83f9066a10bc3238dd908823a5c1e1846f19f6209c0d14061841638ea026c04d0ada2002026c8d50c1a0c9c26c40338aba005a016c7630ec22d3200dc7df0059005e000801700c2407c4438099058602cc00d842f00ca36842118009000e296c45c8a29087a09a4141811d07c5006e1ae84430132111400d84230012001c38488a51172296452d89df1c6228a486582691d4a227478482e10d5e03fc199907e803702cc3ef84630886026475283331d26191c00d8033076603840268dee8037179435288b705d2202c3d885410952198400d85728067007c019841526be084c2a6882b01ad00ce0458033064215fa030c017110e018421780650c9d01861ae844301320b0c000806100f6108c00480070e12229445c8ea914b2296c51487a50f463a9478482e10a821a8435782c709be0ccc4df8167024a41fc03985670a9101ee194844301321dfc3ef833300f6023c25a80e1116e013621e880b009901ee35288b70266202c03d8a00811f1f7c04583ed26be2a0c10585830e65022e00f8033194615542bf8137055220ac17f40618886026416180010efe02cc22f833507f22a4452c8a5b133a082c51480cd24063a946a18423000e1c2417690d320fe113c0d7404d803e574c3d987b104260cc414f855b082a0132019c01f0053137c2ad8614802f000444380990586005c22280290d4e10ba014c88700020b0c00b901f032e02cc22180330846002400384430132183c161843b0bee00a2019c00101f61a943ef88b700c222ea00bc443002e10bc04580b3032e04245c4864f0efe1f7c67c867b09ca00ca045c4411a26023a00bc19701160f34221843b013217dc3078b89002e108c004800700533aa438483331d4a3a4c869809508a608ac0148a5914b625cc4d08a291d7a1e940b882af08120d4a014ca1d0dda00a2045c443016612ac3bf8cf909ca3dec1698238810b16940394061a2fa10f4405820901b608cc7ca841507c900ce3bf87df00c208e4688883b02c6038c019401d8c62007200bc3290efe1f7c67c80171a2219ec272813726be08e40b180c107ca015423e827e8053218c0e9401d95c22be200bc7df0991000644380010586026400b842f08e207e439e88b8802f221c04c82c30002056c059805f003a04a43ab83b90eb2111455f80c90846434c21e8e7d2655000644382c302520264000842f078a005c20787cb1852029452c8a5b14be3ae44b9897f1d4e23e401484710c3602ac9ce817f020901ae1048360802f221c04c8129058600041e2883500be00742178099087611c400b833302ee07e4379812d14e2091405882190aba17c4354836712d60c44828899919ae229c50e87d503a5009e0498829022d0006000801d110e0b0c02f81290132002405284ad058610ec04c842311162864004855d000e434c6ef8897161201ac78486b50ca60b044af8333089a3c3c0fd86a901e50006000801d00be221c161855d02520264380833302ee22949388a590be617c475c897f1c621c7c8f58897004d000600e805f110e026409487cb081e15743ea87d70f761e64161843b0bee1c04068833302ee021452c897312fe38c44d088970be617c48f5826f00b2074c1088a790001021646a80ad079a1e6409480990876287445483ed010a07cc065932b021e0c9c23f408583a605dc1998701018a02144be8a19011503461618099087602cc22f83351522296452982111342261c2f88192818b21ec4a4898518ce) (ReplayFast.packedGroup 6 0x27600b804b02760004090840f10220b0c21d80990bb60ee43ae83330aba027430384230e1201d473d88b7117249c452c86b508a617cc718837105810276995805f8fd60e22025c13b00020fd200bc13b0886000420788110052000409d801708b6103c40881130586026402581f300be0d7406983330792267445c83ed087a12542498ef504d9017e02580010276005c22d840f1022044c02f8443058602641e48333117210f404e83b902ca49d421180a502fa3bd4ae983e5075a40a2052c845053e0bc41f58ef50931027609d82c3013200041a080c31f5e26741f683e7069e124a025c60f000204ec00b845b081e0e94222881100be044c22182c308760264231811906664a6445c843d08aa02741ae86470096356c0ea86ad22220bdc0b5404b84862044752804b0582018c4d6809f94b238c4184409d800204ec20783a5013a05948c387310e5e2ab42729606813b04ec16183330002103c21d80990682138c061899d07da102c204813d0aae0d3c99683e70f76181c06d87370592481200bc13b0002103c4088443002e00a66f783b2802f094409d802906ba02740f9813b0586034c22180990002103c21d84630666191c00b875d1ab610c43578a3714b2029200bc0990586110c00080d3066626742048647081e204421d809f21ea22dc45c8a590d5e1ab422989df1c62005c1338dab219604544d784a70f021d3a04fc1ef0095027609d8443013200a41ae82510002103c40882c30876118c08c83330c8e02741dc85c10eba356c99686af0fa21f4c52181ef0dc225a45028ea7013d02761dd813b0052000420788110226017c28e8c2b016602742b380731172079421e8480813b04ec04c843b05860004207844300be00a41ae8333102230ac059851d0f0a144432383bb022622dc45c804b087a07bc24087d3081207941658a8300e604fc211820b1e15012e74992991d4a0b1a014c13b0002103c2218ead02760004207805f17120ee43ae84430b82094440882c308760264231804b03e600a405980cf109228d426a82b905ee451447740298276017c5c4804b03e60264000840f08860ee493a84230eba17041288811058610ec23183331d264a6475288b7117209bc1298a37146a28f44b98cd7140e320c88f802903a5012e09d8001081e2044328813b02320264000840f0886017c5c483b924ea108c3ae85c10bee094440887130876118c74992991d4a22dc45c826704de094c4d488fd146e28d451e804b1c36335c503802909a100ce94c809d0065029694c911f00c643d440a8032813f0ae418a8840813b1f4c41e82b7114d024e14d84d881230b1c182818e80c7447c87a806280fb0eec1a8404d877607ac02640618d72114445d404d8d560e0a014c56726be22943dd857107121b6403986a102ce00a2020c9ad061100ce0f788ef02ea2102000c023000100762818f40802f25cc1ab85c4800300cc00b8001110e0b0c00e842f013201041ae85e50259010604c86a7013e111200ec197002e221c161806100661b54000883500560ee400e835d009a07cc06991ff13b627844f28c8d133e2564667893300fa1f7c8a48041007a06640f1860908b211140068765009204ac07b81c302a60584844950100e61acc2a085830126493c27784b702d101f604c91ff13b631c42f2843b0846002400387091bda252c3d1840908160cdc12d4041933e179421d87df0036010441d877f0b1201f43d884450a82156404e95010152066c19987b8809b0ccc026826508461f7c8a481db08b20242026ca1912fa00ac1dc8333009a111462b87651d6610f421180910fbe45240ed401d8002005c01980610056235444382c308760264315808f0d0602942118009000e1a2c995801d10020c9c0558a19077902ae155870919ae343c51288ab04d21e8c20582830a86151c16a81f10372082c395900906ad02961db932a813f1a1c3458238812b127c68040938afa012412082e70e99024636281e3021a44cc0e185d703160542047c1e311aa1a1c51d907c808320ec46a804705520c84020880101a900ae03d877d11aa00ac0478053007e022c9af8483206d023e31985df0efa176446a853d0b9a14140a8804706420102045c8d5218607ac80b803c805718cc2ef88d500560ca4043815103d2168c0204061806620d44438099058602cc19a884907f225f44cc8061085e3a5c2208a71104e11b415d81ed12ce371c1884061910e02cc04c82c3109227a40308033002e000404583b90126078c46a8099109225f419a86c50122023c31b9133021a02542eb832902960542048c6870d16400411c8444811702cc04c82c3109225f41fc8335012200042ef807b06ba0ecc38381f30162025203dc1e311aa176436286330dfd018600b86d50002221c04c82c301660cd442483f91332018405b842f00f6110474b835d14e211b4003820b06021f7c99582d5050618f2030c001002e00cc1618099109225f41fc8335011602543bf8060812b4004222408f86ba026465681f28117000400b80330586022c1dc8099109227a404780939a7a0eca047c01711aa000401982c301160ee404c884914320fe419a860f003a1d443bf8445011e108c00480070e124ac43008b090cba22ac27988c114b211444d085f301fd023e34588012656235441d90830ba2549c023408b8132)) (q (ReplayFast.packedGroup 6 0x4be04c802d01c204a438095d902ee11349018ea5117609bc13389af01fe296471889a10f02129c68b40ff805a0264070812922460fec0e940b7805a12cc0598443016e111409f81f3025e03fa09fc02d013203840948177089a03c445c897d104a283466b8b05237a448c901816a81ff29cc1d940e1805a10ea04cc02d0131027e04f88a4818f013c26c80e7053624c47a240058a9a1fa4247924f09be153c00240a1822a0f941f1816729ad01f63ef914902e6007c04980a10afe137c2bc811480cf03843bf807d00ce20040768124807318ac09f803901c64caa049c4d901ce024a013c8d502ea039406d8026815b082402e92cb055205bc076806a810b16a400f811507d20a6c042408fa6d6023c06388d50159009e07f8329007607a479d802682eb115c14f816282b31ad422a88ba81a7034c0ac40dda49e0372000cd19000101b6036800080ff01fc000405d80ba00020acc159000105ce6a2800082e30a9c000416f85ea00020b6c2a50001006600c800082d3308c0004163a41200020afc4fb0001056e849800082a70ddc000414f973600020a5c3970001050e28c8000827f2994000413d8ed6000206ec0dd00010116022800081130224000410b8216000209dcdc3000104e67ec8000826f0c0c0004133aa120002098d639000104be9db8000825b0a3c000412b90960002093d61500010496a618000823b1174000411ba6fe000208cd3a90001005e00b878c822b106c0004105a50e0002081cf9b0001040676f800081ff331c00040ed81da0002075c0eb000103f6616800081f7005c10d40f986d20002074c3650001039e20c800081cb104400040e384620002070c22f0001036e1d7800081af0ed400040d587620002050c109003e452405081b10afe1ebc26f40d3800203ac9d4932b09ca3fca060c0010efa454428c81bb01a24a240589509107601cc0b080c081a300043ef91490a32457a049c01f01260fa205dc197013b000420880e480731194000402d910e00b4afa802d110e0e4400080390176454457e402d813a221c0168f96819b00040f58519222a18dc0738425237248e2016c001005a027601c8887013a033457e80cf80021e1472840cd873204e205dc039164102760008039008a2bf201cc887070a00e4afa809d1de502863d887b3014215342ad9073277d026e04d80008073000405d8039110d02ee0008887173603340008b9b017503366f194ba819700049bf83c72c2a4f1417e88f4811b0004343808c819300043cf829901920704230937f0bae20c2064c0010abe0a6201ccf97005b00e401688828187057c00040bb8072253205bc0010b520232058c77d1dfd02ae5668000814b00041d886430a75027e3dd85e50da502769da8000812311ac000408387fa22aa03ecd4f000101d600081eb076218dc0a740718002006c03982311846139c92894a480371df403d801a80c700041148e1c804346e40318021020d018e00091b9020e138468c8071237215341514021800201c42a682a30042363468c406186c6000202fc0010d164cac038823110025294305807e80b3005c135404b80020ec4318853a8067005c454818323fd00961078a610a160092011c00111aa0ec40364017868a000600080170276079a00bc023000204ec20780330766020c09d82c30002103c04e835d0066012c0598121002e026402f806107660ee42078d5b0d7233cc27c875d102210ec04c8059088a090c94c874d058e286466b806280bf04ec1618001013a0d74019809900be018630384230e120ecc2f183df0131017e288813b05860004207809d06ba00cc02580b30766178c4088121002e1b5421d809900b211141d2833304864a643238ccb11721c3422a805f146e2964888806319e6024202fc97f1c624b14081874c80b3017c26c404b876610ec04c833507f201848a28cf3023629644b9847706aa1c2c38680cd00b100ce09d809d06ba00042078121002e0b0c0258033088a0e9403a83b900fa02642f2881108760ccc94c8ccb11721c2c38684551ab61acc163805900c60334897407d800204ec04c804f0c0e03142114075800204ec2078033074a1114025860f0242005c161851100ea204421d809904864a6445c84551ab61acc13382c7135e027c0314075800204ec2078099009e181c211917b143251fa027c4d9009e02ec292404f89b201362098f2e8067012c307813b013a0d74000840f1022048400b86d50586026402681f301a600cc3038423009e0ee43ae913b00ea22dc45c929908aa238a027c70901a6094430788110daa10ec04c8463009e0ccc8bd9297244a25f450c8a35081203f445b88e30b1e165c18a8d0112ce09142ee927080670d740f980d304a2204421d809908c6017c26c85e5009e0ee43ae85fd227627844ef87d11d4e296450e8032809f1794069825110221b5421d809908c6144419986471ab61acc35a929704560b0416389411202018c0ec804f14b2294c49787b901f2049a026c04b0c1e04ec04e835d0002103c4088121002e1b541618099009a0ccc1dc875d014a01f4303842300ea45ec4be8a191fca47ac47188b6814b026421d8d5b0d661ad43ae881125320b04163806314b2277c71890cb06e10276000813b081e02741d28445002e012c341881101324cac12188b9087a3cbc21183c10261) (ReplayFast.packedGroup 6 0x36016809901c2000c21781290e0200540f98027006611143ac95c90b6a0e9c006835d2bb2111c01881ed03a500360168003085e007c00688371016299c0034033805a009c00f8015001a000c01984710c4a04ac9954033805a07cc21781290e020d741c884711ada1ad435990cd0132038401885e505820b1c077803b114900c626b8098804f00b4013801f805a000c21784431baa007a00ac02d01320034001842f0252005401884450eb257242da803306ba00dc41b8825013203842f287012bb235b435a82c1058e07bc953803b91d6296201bc02d002a009e006800308e2009a019c02d085e03ac995868701ce04ec092883729a206c40034031805a00540068003085e09440488471004e35b435a86b3006600c43124033805a02641ae81290e020ee4242875702ee0b04163895122ea038404c87d701de4a9c2038a590b863ae419e80fb190d00c606b80910c6e17643c5809700a204c429f810b0a063cec21a80dd0299009e01680930c490056016800d000610bc221801f0d4a005403280eb0232026c2c1811502ae0eac092401f805a0034001842f003e00960328674803f00b40428674801b00b404c800d088a000c217959501650036016809901c2007c1ae8003085e02cc22083f302521c0400683b30bc612cc01a84af08ee294c35c86b713164a3c95383d30c4e03bc17182c6801b00b404c801f06ba003436a8003085e02cc1f981290e02183c25985c302ee3e142508ce9104a294c4718987034e3b3200fc02d01c2026400f8003085e02cc006809103e611041f981290e0212cc1c881771f0a050435a86b3058e03bc0e68258803f1574006c02d000610bc059800f00ca003401680b3005a0264aca8444801f00b431a400d805a110c006802d013207cc21780b3072200c2006c02d016610bc221844101361a12001c02d0252003c00f88d50066009c2228759007e0d7400183b30d6200342118007004a07cc7598caf1ee1009607280d503d6291c24a400d805a0ecc358835d02521b8c1dc800d03e606dc7b8400d82ea039446a80d5218600ec00685af0b4e3e34037815e800700b4007803f06ba04a400f8033004e11143ac800307720094211800929b606fa012c02d0132038424283b906ba179409484450eb21b543808835006e07cc02280592d021e843ea833f004a278201bc0e5008605d446a80d52266174401d4003805a0264070835d0bca04a4222875901ca0f3438085d900f6022c319805300b6108c00480071d66332c50c833d141a28945828f810f4a12e42618537000614144b08037008d016e319807b0bb2039446a81750086011c37f800d0a0a07a40398583208100fe0168129001e007c0198027032e00b404c8129088a1d6407288d50e02023c31584230012001c7598a19141a28947c587a504160a0c030932b278239f4154847b0ba23d52013c02d01ca23540138127040605c4004800703d210f4154808d06ba1794022803f01710116016804506b900fe06d8abf04ea14540824033805a0264070800f02521c04059803306ba179402d84450eb200fc1d986b1096600d405a84771416209441389f7160a52a40aa9088807f00b402d8445001e00cc1ae85e50166007c09487010966113412189ef209625f41c2839525ee07cc07b803f00ae01d2012cccf0049016e0078033003e00b41ae85e5025212cc02c8087157e161c0654059805a0d74a6383b8808b36741dc4033805a007c0b681f301662354094870109661a2c226808d088a1d6412180f1130225646338eb31c6e108c4058f3b017a0ee40878263060221aa00fc09901c200b400784630252110c3528015003e0f34072804506ba07744ed8a53114a46f43eb8032808b00b422186a5116e202c02240559ab20162022c0ad0d4a3cec3f280ed22fa05ba00fc02d04ee003a00ac02d0cbd003e016809901c204a43808015003e0d7402d8093084600240038045088a1d647598a19141a28940178f8b1f021e8c3d2820f09860a0c0078163138e10f49c388c0808b00b4049842301ca2354101802d013204a402a80db008a2afa02dc02d003e0d7400a88d502521c0405984b3089a016c2228759048602241d985e31996412c003838500d90226016824302521d64226835d0112108c00480071d6631ac50c8385072a28340f981bf007e0ee2044c02d02521d6422688d50e02008c0f980f11302319c71b880b01120ee424285e0811323542ec94d909b1016e01680b3089a12cc00f835d02521c04128805b084600240038089076611dc2f18a27006a03cc46087a314160a1414582890d6e24544a789bf01f6485c3914089805a026402d842301b6007c00a81290192022402ac3b9090a01543ab8f81141632346ef823b025a1362044c0870ac2032a02dc0db002a235403640458112136200fc55d002b00b42218015005a0394022801f013a03f44cb83b2808b00b404c84230012001c02d90d314b610f451483e3050609a200ac02d088604a441a80b3096602dc1ae80450a2200542228759025d0116016809901c20d7422681290e020ee43ab8ec71d4a0be447281770fae0ff414e4015805a110c1ae8511008a07cc097802d089a04a49018ea51172209c39e826704de274407f8a5914ba277c4bf8a07223a4bdc08f81230c06132c00a40ff805a026409491bd01fd))) (q (q (ReplayFast.packedGroup 6 0x4040514005832e00b4000800d0242000c0b281430026002c0278175022615fc1968005020e06440c580df0021004e2d2813c801b001c016800102420026080858480070004016800701320484006800908461c240018445074a003e7348eb28007000401680990c0e040413e84b3000500260168007001a204426e8007000200b404c8121019e111412183a5001a1444408860f0012229445b88b914b21acc35a84531c62010416040098132001c0168001001218cc09080cf001a20443dd87d30fa2002c0ba800f00a622e4009843d09c2174c02e8f6d0a6d004e00380e110224a648ab88b902b210f4163804d2b6a07ba007c0e501aa00640ad814b0aa60072006c001005a0484004802d001a003c21180cf000e00b404c8445074a02fa007c007005a031c2c2400d800e000404c802d1022181c063800c8013001c016881108863aa401684430012003c0038001013200b4408860708461c2400f80b301ca0082007c007005a00044088121116e22e4350843d089a02cc00280a0801b00b4328400b805a16140034009800e00b422188110052000401680990242138c5c485a90c5a0d04222807f15c2090c3dd91b91cba134a003c001005a103a001cfa306b900060168003001a0004007835d000e002400983b30d62197c016809901c21b54217883502e6111400a83b90eca0afc27c8a89218a27a44f6844b08920db4005401582e61df42ec893901a1004e01680070c9e00b40048007001a003c1ae85e50002000c3ef81732292093423881330026005473687b0802b00b404c844507721d941218149085e0d7408885770e6e082c00a81f307960124130895512a604dc618946a802b00f431b8629021a051c16c4013800600043ef81730012001c3be85d9251202c40a180c1022a01cc1e58152801300b4003842f001e0092003c02d001a000c0a784450026108c00483b300f200b4006800907661ac400984230e12000c0a78445001e0d742f287130a22090c00387f30fea02ac0f98f7113d227b465589d906d600bc63385fb028a02542954007805a003400980071d52110c00185d90efa00241d986b111aa053c007835d056a18343658321008e16bc2d690c30a6207cc25c8f7118961e82004c02d013200340098009000e3aa422184230e12000c0a78445001e0d742f2800100560ee43b28ccb1d660cf450c8cab19ae289445587a50f460ac42a185470aca47fa009c003001a0004007801311aa1f7c0728015107611640f180fd092e0584427909102a1005646a817500ba045c1548479027201aa009c02d01320384072846306ba17941e684430d4a07744ed8a5313fe18e445288a90db6060400b400f805a000c0068013000e3aa4221800f0002019c99580e701c60472009c02d001e0004001800d00260ecc35880151c8a299a00ac6b11c8a008a009c02d0002000c03387df001e10bc00680d303760f2c0998039014d003e0168003001a003c0038ea900be110a007c02d0002000c3ef8e9b001a017c22186a51c8a1ec402e90f70552504c081806a800300b404c800301660004217800f19d205cc52c95910889000601680150166003400983b30d6200042598076800300b4006801307661ac4001801506ba17943ef801b07720afc27c89e915da276425c866102d200042a082a2803700b4001800d002a004c3ef83b30d620d742f280b30efa4a2405881430966046c039844d02a602ac1c280f503e5004e016809901c2003400a835d0bca02cc00984230012001c38484b3006a02d44d08a530d6a289c04180d8802700b4001814f088a003400a835d0166009c00d84b30772015c01680e10132090c22685e5006207cc1ca80f1209625f43868cab19ae262415980128063026446a80d503d601d407b810d25ee076c4be832119ae389424d4027805a09dc0064015805a02cc0188649005a00c40068003029e005401384450766108c75484430bbe01e2018c02d000e009c217800302e6202c059800d00624cac34580e3026a0472018c02d1bfe110a013c02d00061f7c74d800d08c600541d985eb004e00b43ef8e9b077205cc22280a500d207ca013c02d013203841d986b10bd60ee422180551b49005601680b30006017c0258443002a07ca011c109015d00360cb802d00060034011807d0c9d008e016800d085e02cc0078099005a003421780b308820fcc00187df02e61114259919a801b00b400680e5013a108c00480070e12008604c88a51172296c21e8a2925d5003601680b3001a12aa00fc02d01c20264384835d114a22e452d8a290f4a3a9414583d10b761814938400d805a02cc615802d00061f7c006814f088a202c41288270f661ec419882830a9a007c011856d00e1007e0168099016611342598443003e07cc078897d1306335c4c48a0722460f6c3d5822b004224ec03180a902b9007e06a80c2801b00b4001855d0096110c00681f2802b00b4001814f088a0e541218463106a11347d288b91302001c412882712b21f7c9018e9b01020ee44b68765070100360168003029e111400680bb0846002404c802d050e059c06288010ce5003604c802d0006053c22283950486118c41a80b3096611347d288b912fa26040038825104e335c4c489590fbe0acc9018e9b06260ee43b28262800700b4001842f001a009c0168c490765) (ReplayFast.packedGroup 2 0x111412180570eba2044006800b1d5a039422180111eb203f2008c01101d203340c34011805a02641ae83b9070a03540f98187009203e4105826112aa32ac66b809e801b00b4003932b07150026003802d001100160168099000e000c1dc875d000a108c006800f801e1112006c001005a001c00284230242)) (q (ReplayFast.packedGroup 1 0xb400380990242000c1dc875d000a108c0048101001d0026016915301650016003802d000a204426e8001000e00b409080030772001400481650286) (ReplayFast.packedGroup 0 0xb400381e10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h123 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3759,Z814,Z814⟩,Z1493,(R (R Z2142 u46 46) u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3914,Z1003,Z1003⟩,Z1623,(R u110 Z2362 110)⟩,⟨⟨(R u27 Z484 27),Z3353,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1163,Z3990,Z1163,Z1163⟩,Z1773,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z647 6),Z3577,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4081,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1947 70),Z2687⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z2820 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3792,Z873,Z873⟩,Z1517,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3932,Z1048,Z1048⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z532,Z3415,Z532,Z532⟩,⟨Z1198,Z4008,Z1198,Z1198⟩,(R Z1824 u44 44),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3623,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,(R u71 Z1993 71),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z905 51),Z3835,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1538 63),Z2261⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3952,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,Z2412⟩,⟨⟨Z567,Z3472,Z567,Z567⟩,⟨(R u57 Z1234 57),Z4028,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,(R u51 Z2607 51)⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,Z2028,Z2756⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2902,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z3881,Z975,Z975⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z453,Z3317,Z453,Z453⟩,⟨(R u7 Z1124 7),Z3970,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,⟨Z1312,Z4049,Z1312,Z1312⟩,(R Z1901 u69 69),(R u51 Z2655 51)⟩,⟨⟨Z772,Z3712,Z772,Z772⟩,⟨Z1468,Z4142,Z1468,Z1468⟩,Z2063,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3763,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1499,Z2158⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3918,Z1019,Z1019⟩,Z1628,(R u110 Z2367 110)⟩,⟨⟨Z501,Z3375,Z501,Z501⟩,⟨Z1176,Z3994,Z1176,Z1176⟩,(R Z1795 u115 115),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u70 Z667 70),Z3591,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1377 27),Z4086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z1958,Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2835,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3806,Z880,Z880⟩,Z1522,(R Z2218 u105 105)⟩,⟨⟨Z368,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z368,Z368⟩,⟨(R Z1056 u69 69),Z3936,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1656 1),(R u63 Z2388 63)⟩,⟨⟨(R Z550 u44 44),Z3427,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1207,Z4012,Z1207,Z1207⟩,Z1836,Z2580⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4105,Z1393,Z1393⟩,(R u71 Z2000 71),Z2729⟩⟩,⟨⟨⟨Z161,Z2889,Z161,Z161⟩,⟨Z925,Z3841,Z925,Z925⟩,(R u63 Z1543 63),Z2265⟩,⟨⟨Z427,Z3304,Z427,Z427⟩,⟨(R u70 Z1095 70),Z3956,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1707,Z2421⟩,⟨⟨Z575,Z3481,Z575,Z575⟩,⟨Z1275,Z4034,Z1275,Z1275⟩,(R Z1874 u5 5),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z746,Z3689,Z746,Z746⟩,⟨(R Z1425 u91 91),Z4125,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2038,Z2762⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2906,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3900,Z981,Z981⟩,Z1593,(R Z2302 u61 61)⟩,⟨⟨Z460,Z3321,Z460,Z460⟩,⟨(R u7 Z1130 7),Z3974,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2466⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨(R (R Z1320 u89 89) u122 122),Z4053,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2659⟩,⟨⟨Z781,Z3718,Z781,Z781⟩,⟨(R (R Z1479 u89 89) u125 125),Z4148,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2074 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u51 Z2811 51) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3780,Z854,Z854⟩,Z1508,Z2181⟩,⟨⟨(R u71 Z312 71),(R u123 Z3085 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3922,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,(R u110 Z2372 110)⟩,⟨⟨(R Z521 u91 91),Z3382,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1186,Z3998,Z1186,Z1186⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3598,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R u27 Z1381 27),Z4091,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1968 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2857 u115 115) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3823,Z889,Z889⟩,Z1528,Z2253⟩,⟨⟨(R u1 Z377 1),(R u110 Z3204 110),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3942,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u63 Z2394 63)⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1214,Z4019,Z1214,Z1214⟩,Z1843,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3652,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4110,Z1413,Z1413⟩,Z2005,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z187,Z2893,Z187,Z187⟩,⟨Z951,Z3868,Z951,Z951⟩,(R u63 Z1550 63),Z2269⟩,⟨⟨Z434,Z3308,Z434,Z434⟩,⟨(R u70 Z1102 70),Z3960,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1718,(R Z2433 u127 127)⟩,⟨⟨Z579,Z3491,Z579,Z579⟩,⟨Z1283,Z4038,Z1283,Z1283⟩,Z1881,Z2647⟩,⟨⟨Z755,Z3696,Z755,Z755⟩,⟨Z1439,Z4130,Z1439,Z1439⟩,Z2045,Z2767⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2910,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3904,Z990,Z990⟩,(R Z1611 u64 64),Z2317⟩,⟨⟨Z469,Z3331,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3980,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,(R u110 Z2472 110)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1328 27),Z4058,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u6 Z1921 6),Z2663⟩,⟨⟨Z789,Z3724,Z789,Z789⟩,⟨Z1484,Z4158,Z1484,Z1484⟩,(R u57 Z2081 57),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2815 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3786,Z863,Z863⟩,Z1512,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3095,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3926,Z1037,Z1037⟩,Z1638,(R u110 Z2378 110)⟩,⟨⟨Z527,Z3388,Z527,Z527⟩,⟨Z1191,Z4002,Z1191,Z1191⟩,Z1811,Z2557⟩,⟨⟨Z686,Z3615,Z686,Z686⟩,⟨(R u27 Z1385 27),Z4095,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1977 7),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2865,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3829,Z896,Z896⟩,Z1532,Z2257⟩,⟨⟨Z391,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z391,Z391⟩,⟨(R u6 Z1073 6),Z3946,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u63 Z2401 63)⟩,⟨⟨Z560,Z3445,Z560,Z560⟩,⟨(R u57 Z1226 57),Z4023,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3658,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,Z4115,Z1417,Z1417⟩,Z2019,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2898,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z965,Z3876,Z965,Z965⟩,Z1563,Z2275⟩,⟨⟨Z443,(R Z3312 u127 127),Z443,Z443⟩,⟨(R u7 Z1116 7),Z3964,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z599,Z3512,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4043,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R u51 Z2651 51)⟩,⟨⟨Z763,Z3706,Z763,Z763⟩,⟨(R Z1453 u61 61),Z4136,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2054,Z2776⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3908,Z999,Z999⟩,Z1618,(R u110 Z2358 110)⟩,⟨⟨(R u27 Z477 27),Z3339,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z3984,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u51 Z1754 51),(R u110 Z2476 110)⟩,⟨⟨(R u6 Z635 6),Z3570,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1339 27),Z4077,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u110 (R u70 Z1940 70) 110),Z2667⟩,⟨⟨(R u1 Z802 1),Z3739,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,Z2126,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2802,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R (R (R Z2143 u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3915,Z1004,Z1004⟩,Z1624,(R u110 Z2363 110)⟩,⟨⟨(R u27 Z490 27),Z3359,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1168,Z3991,Z1168,Z1168⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z650 6),Z3578,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4082,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u110 (R u70 Z1949 70) 110),Z2688⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2821 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3801,Z875,Z875⟩,Z1518,(R u123 Z2204 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3158,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3933,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2383⟩,⟨⟨Z533,Z3417,Z533,Z533⟩,⟨Z1200,Z4009,Z1200,Z1200⟩,(R Z1825 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3837,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u27 Z1539 27),Z2262⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3953,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,Z2413⟩,⟨⟨Z569,Z3475,Z569,Z569⟩,⟨(R u57 Z1235 57),Z4029,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,(R u51 Z2610 51)⟩,⟨⟨Z735,Z3666,Z735,Z735⟩,⟨(R Z1422 u91 91),Z4121,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2033,Z2758⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3895,Z976,Z976⟩,Z1587,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z454,Z3318,Z454,Z454⟩,⟨(R u7 Z1126 7),Z3971,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,(R u110 Z2462 110)⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,⟨(R (R Z1317 u89 89) u122 122),Z4050,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),(R u51 Z2656 51)⟩,⟨⟨Z775,Z3713,Z775,Z775⟩,⟨(R (R Z1476 u89 89) u125 125),Z4143,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2067 57),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3775,Z845,Z845⟩,Z1500,(R u110 Z2161 110)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3919,Z1022,Z1022⟩,Z1629,(R u110 Z2368 110)⟩,⟨⟨Z504,Z3376,Z504,Z504⟩,⟨Z1178,Z3995,Z1178,Z1178⟩,(R Z1796 u115 115),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3593,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R u27 Z1378 27),Z4087,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1962 7),Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2836,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3810,Z882,Z882⟩,Z1523,Z2250⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3939,Z1057,Z1057⟩,(R u1 Z1658 1),Z2389⟩,⟨⟨(R Z551 u44 44),Z3432,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1210,Z4015,Z1210,Z1210⟩,Z1837,Z2583⟩,⟨⟨(R u7 Z704 7),Z3644,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4106,Z1394,Z1394⟩,(R u71 Z2002 71),Z2730⟩⟩,⟨⟨⟨Z162,Z2890,Z162,Z162⟩,⟨(R (R Z948 u91 91) u115 115),Z3854,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 Z1544 63),Z2266⟩,⟨⟨Z428,Z3305,Z428,Z428⟩,⟨(R u70 Z1097 70),Z3957,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,(R Z2429 u127 127)⟩,⟨⟨Z576,Z3483,Z576,Z576⟩,⟨Z1277,Z4035,Z1277,Z1277⟩,(R Z1875 u5 5),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z749,Z3690,Z749,Z749⟩,⟨(R Z1426 u91 91),Z4127,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2040,Z2764⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2907,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3901,Z985,Z985⟩,Z1595,(R u110 Z2304 110)⟩,⟨⟨Z463,Z3323,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3975,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,Z2468⟩,⟨⟨Z619,Z3547,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨Z784,Z3719,Z784,Z784⟩,⟨(R (R Z1480 u89 89) u125 125),Z4149,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2812 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3782,Z856,Z856⟩,Z1509,Z2183⟩,⟨⟨(R u71 Z313 71),(R u123 Z3086 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3923,Z1032,Z1032⟩,Z1635,(R u110 Z2374 110)⟩,⟨⟨(R Z524 u91 91),Z3384,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1187,Z3999,Z1187,Z1187⟩,Z1800,Z2541⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1382 27),Z4092,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1973 7),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2858 u115 115) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3826,Z892,Z892⟩,Z1529,Z2254⟩,⟨⟨(R u1 Z379 1),(R (R Z3206 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3943,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u63 Z2396 63)⟩,⟨⟨Z555,Z3439,Z555,Z555⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4020,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1844,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4111,Z1414,Z1414⟩,Z2011,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z188,Z2894,Z188,Z188⟩,⟨Z952,Z3873,Z952,Z952⟩,(R u63 (R u27 Z1552 27) 63),Z2270⟩,⟨⟨Z437,Z3309,Z437,Z437⟩,⟨(R u70 Z1103 70),Z3961,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R Z2434 u127 127)⟩,⟨⟨Z580,Z3508,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4039,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R u51 Z2648 51)⟩,⟨⟨Z758,Z3699,Z758,Z758⟩,⟨(R Z1450 u61 61),Z4132,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2048,Z2768⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2911,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3905,Z994,Z994⟩,(R Z1612 u64 64),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z472,Z3333,Z472,Z472⟩,⟨(R u71 Z1148 71),Z3981,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u51 Z1749 51),(R u110 Z2473 110)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1330 27),Z4059,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u6 Z1924 6),Z2664⟩,⟨⟨Z792,Z3733,Z792,Z792⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,(R u57 Z2083 57),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R u51 Z2817 51) 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3787,Z866,Z866⟩,Z1513,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3929,Z1039,Z1039⟩,Z1639,(R u110 Z2379 110)⟩,⟨⟨Z528,Z3390,Z528,Z528⟩,⟨Z1193,Z4005,Z1193,Z1193⟩,Z1815,Z2560⟩,⟨⟨(R u7 Z688 7),Z3616,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u7 Z1978 7),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3830,Z898,Z898⟩,Z1533,Z2258⟩,⟨⟨(R u65 Z396 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3947,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1695,Z2404⟩,⟨⟨Z561,Z3446,Z561,Z561⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4024,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1849,(R u51 Z2600 51)⟩,⟨⟨(R u71 Z727 71),Z3660,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4116,Z1418,Z1418⟩,Z2022,Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2899,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3877,Z972,Z972⟩,(R (R Z1582 u91 91) u127 127),Z2276⟩,⟨⟨Z448,(R Z3313 u127 127),Z448,Z448⟩,⟨(R u7 Z1118 7),Z3965,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3515,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4044,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,(R u51 Z2652 51)⟩,⟨⟨Z768,Z3707,Z768,Z768⟩,⟨(R Z1454 u61 61),Z4137,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2059,Z2777⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3911,Z1000,Z1000⟩,Z1619,(R u110 Z2359 110)⟩,⟨⟨Z478,Z3341,Z478,Z478⟩,⟨(R u71 Z1155 71),Z3987,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u51 Z1760 51),Z2479⟩,⟨⟨(R u6 Z638 6),Z3572,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4078,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2803,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R u110 Z2154 110)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3916,Z1013,Z1013⟩,Z1626,(R u110 Z2365 110)⟩,⟨⟨(R u27 Z493 27),Z3372,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1170,Z3992,Z1170,Z1170⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3579,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,(R u70 Z1950 70),Z2689⟩⟩,⟨⟨⟨Z35,(R u63 (R u51 Z2823 51) 63),Z35,Z35⟩,⟨Z876,Z3803,Z876,Z876⟩,Z1519,(R u123 Z2206 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3934,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),(R u63 Z2385 63)⟩,⟨⟨Z538,Z3424,Z538,Z538⟩,⟨Z1202,Z4010,Z1202,Z1202⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4103,Z1391,Z1391⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3839,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u27 Z1540 27),Z2263⟩,⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3954,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1704,Z2415⟩,⟨⟨Z570,Z3477,Z570,Z570⟩,⟨Z1269,Z4030,Z1269,Z1269⟩,Z1866,(R u51 Z2613 51)⟩,⟨⟨Z739,Z3668,Z739,Z739⟩,⟨(R Z1423 u91 91),Z4123,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2034,Z2760⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2904,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3896,Z977,Z977⟩,Z1589,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z457,Z3319,Z457,Z457⟩,⟨(R u7 Z1127 7),Z3972,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,(R u110 Z2463 110)⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,⟨(R (R Z1318 u89 89) u122 122),Z4051,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1903 u69 69),(R u51 Z2657 51)⟩,⟨⟨Z777,Z3715,Z777,Z777⟩,⟨(R (R Z1477 u89 89) u125 125),Z4144,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2070 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u51 Z2807 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3776,Z847,Z847⟩,Z1502,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u123 Z3083 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3920,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,(R u110 Z2369 110)⟩,⟨⟨Z507,Z3378,Z507,Z507⟩,⟨Z1181,Z3996,Z1181,Z1181⟩,(R Z1797 u115 115),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z670 70),Z3595,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1379 27),Z4088,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1965 7),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2853 u115 115) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3816,Z884,Z884⟩,Z1525,Z2251⟩,⟨⟨(R u1 Z373 1),(R u110 Z3198 110),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3940,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),(R u63 Z2390 63)⟩,⟨⟨(R Z552 u44 44),Z3433,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1212,Z4016,Z1212,Z1212⟩,Z1838,Z2586⟩,⟨⟨(R u7 Z706 7),Z3645,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4108,Z1395,Z1395⟩,(R u71 Z2003 71),Z2736⟩⟩,⟨⟨⟨Z163,Z2891,Z163,Z163⟩,⟨(R (R Z949 u91 91) u115 115),Z3861,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u63 (R u27 Z1547 27) 63),Z2267⟩,⟨⟨Z431,Z3306,Z431,Z431⟩,⟨(R u70 Z1099 70),Z3958,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1715,(R Z2431 u127 127)⟩,⟨⟨Z577,Z3488,Z577,Z577⟩,⟨Z1280,Z4036,Z1280,Z1280⟩,(R Z1876 u5 5),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z751,Z3691,Z751,Z751⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,Z2042,Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2908,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z3902,Z988,Z988⟩,(R Z1609 u64 64),(R u110 Z2306 110)⟩,⟨⟨Z466,Z3327,Z466,Z466⟩,⟨(R u71 Z1142 71),Z3976,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1745,Z2470⟩,⟨⟨Z622,Z3550,Z622,Z622⟩,⟨(R u27 Z1325 27),Z4055,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u6 Z1915 6),Z2661⟩,⟨⟨Z786,Z3721,Z786,Z786⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,(R u57 Z2078 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2813 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3783,Z858,Z858⟩,Z1510,Z2185⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3087 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3924,Z1034,Z1034⟩,Z1636,(R u110 Z2376 110)⟩,⟨⟨(R Z525 u91 91),Z3385,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1189,Z4000,Z1189,Z1189⟩,Z1803,Z2547⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3613,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R u27 Z1383 27),Z4093,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1974 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3827,Z894,Z894⟩,Z1530,Z2255⟩,⟨⟨(R u1 Z383 1),(R u63 Z3231 63),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3944,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u63 Z2398 63)⟩,⟨⟨Z556,Z3441,Z556,Z556⟩,⟨(R u57 Z1223 57),Z4021,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4113,Z1415,Z1415⟩,Z2016,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z189,Z2896,Z189,Z189⟩,⟨Z953,Z3874,Z953,Z953⟩,(R u63 (R u27 Z1553 27) 63),Z2271⟩,⟨⟨Z440,Z3310,Z440,Z440⟩,⟨Z1105,Z3962,Z1105,Z1105⟩,Z1721,Z2435⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4040,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R u51 Z2649 51)⟩,⟨⟨Z760,Z3701,Z760,Z760⟩,⟨(R Z1451 u61 61),Z4133,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2049,Z2770⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2926 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z996,Z3906,Z996,Z996⟩,(R Z1613 u64 64),(R u110 Z2356 110)⟩,⟨⟨Z473,Z3335,Z473,Z473⟩,⟨(R u71 Z1150 71),Z3982,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,(R u110 Z2474 110)⟩,⟨⟨(R Z630 u69 69),Z3568,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1333 27),Z4060,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1935 70),Z2665⟩,⟨⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,Z4160,Z1486,Z1486⟩,Z2086,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2818 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3789,Z868,Z868⟩,Z1514,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3930,Z1041,Z1041⟩,Z1640,(R u110 Z2380 110)⟩,⟨⟨Z529,Z3410,Z529,Z529⟩,⟨Z1194,Z4006,Z1194,Z1194⟩,(R Z1820 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3619,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u71 Z1988 71),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2881 u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z3831,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1534,Z2259⟩,⟨⟨(R u65 Z399 65),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3948,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,Z2409⟩,⟨⟨Z565,Z3469,Z565,Z565⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4025,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1850,(R u51 Z2601 51)⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4118,Z1419,Z1419⟩,Z2023,Z2754⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2900,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3878,Z973,Z973⟩,(R (R Z1583 u91 91) u127 127),Z2287⟩,⟨⟨Z450,(R Z3314 u127 127),Z450,Z450⟩,⟨(R u7 Z1120 7),Z3966,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3517,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4045,Z1307,Z1307⟩,Z1895,(R u51 Z2653 51)⟩,⟨⟨Z769,Z3708,Z769,Z769⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,Z2060,Z2778⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 (R u121 Z3028 121) 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3912,Z1001,Z1001⟩,Z1620,(R u110 Z2360 110)⟩,⟨⟨(R u27 Z480 27),Z3351,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z3988,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u51 Z1763 51),Z2481⟩,⟨⟨(R u6 Z641 6),Z3574,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4079,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1944 70),Z2685⟩,⟨⟨(R u1 Z806 1),Z3757,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2804,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3762,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R u110 Z2156 110)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1017,Z3917,Z1017,Z1017⟩,Z1627,(R u110 Z2366 110)⟩,⟨⟨Z496,Z3373,Z496,Z496⟩,⟨Z1174,Z3993,Z1174,Z1174⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3589,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1376 27),Z4085,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u110 (R u70 Z1951 70) 110),Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R u51 Z2824 51) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3805,Z878,Z878⟩,Z1520,(R u123 Z2216 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3935,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),Z2387⟩,⟨⟨Z548,Z3425,Z548,Z548⟩,⟨Z1204,Z4011,Z1204,Z1204⟩,Z1829,Z2579⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4104,Z1392,Z1392⟩,(R u71 Z1999 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2887,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3840,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 (R u27 Z1541 27) 63),Z2264⟩,⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u70 Z1093 70),Z3955,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1705,Z2419⟩,⟨⟨Z574,Z3479,Z574,Z574⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,Z1869,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z745,Z3670,Z745,Z745⟩,⟨(R Z1424 u91 91),Z4124,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2035,Z2761⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2905,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3897,Z978,Z978⟩,Z1590,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z459,Z3320,Z459,Z459⟩,⟨(R u7 Z1129 7),Z3973,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,(R u110 Z2465 110)⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨(R (R Z1319 u89 89) u122 122),Z4052,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,Z2658⟩,⟨⟨Z778,Z3716,Z778,Z778⟩,⟨(R Z1478 u125 125),Z4145,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2072 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2808 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3778,Z849,Z849⟩,Z1505,Z2170⟩,⟨⟨(R u71 Z311 71),(R u123 Z3084 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3921,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,(R u110 Z2371 110)⟩,⟨⟨Z513,Z3380,Z513,Z513⟩,⟨Z1184,Z3997,Z1184,Z1184⟩,(R Z1798 u115 115),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3596,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1380 27),Z4090,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1967 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2854 u115 115) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3817,Z886,Z886⟩,Z1526,Z2252⟩,⟨⟨(R u1 Z376 1),(R u110 Z3200 110),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3941,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,(R u63 Z2392 63)⟩,⟨⟨(R Z553 u44 44),Z3434,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1213,Z4018,Z1213,Z1213⟩,Z1839,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4109,Z1412,Z1412⟩,(R u71 Z2004 71),Z2742⟩⟩,⟨⟨⟨Z164,Z2892,Z164,Z164⟩,⟨(R (R Z950 u91 91) u115 115),Z3866,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u63 Z1549 63),Z2268⟩,⟨⟨Z433,Z3307,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3959,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1716,(R Z2432 u127 127)⟩,⟨⟨Z578,Z3489,Z578,Z578⟩,⟨Z1281,Z4037,Z1281,Z1281⟩,Z1879,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z752,Z3692,Z752,Z752⟩,⟨Z1430,Z4129,Z1430,Z1430⟩,Z2043,Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2909,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3903,Z989,Z989⟩,(R Z1610 u64 64),(R u110 Z2311 110)⟩,⟨⟨Z468,Z3328,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3979,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2471⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,⟨(R u27 Z1327 27),Z4056,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨Z787,Z3722,Z787,Z787⟩,⟨Z1482,Z4151,Z1482,Z1482⟩,(R u57 Z2080 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z2814 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3784,Z860,Z860⟩,Z1511,Z2188⟩,⟨⟨Z315,(R u123 Z3088 123),Z315,Z315⟩,⟨Z1035,Z3925,Z1035,Z1035⟩,Z1637,(R u110 Z2377 110)⟩,⟨⟨(R Z526 u91 91),Z3386,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1190,Z4001,Z1190,Z1190⟩,Z1805,Z2554⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3614,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R u27 Z1384 27),Z4094,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1976 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z88,Z2863,Z88,Z88⟩,⟨Z895,Z3828,Z895,Z895⟩,Z1531,Z2256⟩,⟨⟨(R u1 Z385 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2399 63)⟩,⟨⟨Z557,Z3443,Z557,Z557⟩,⟨(R u57 Z1225 57),Z4022,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3656,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4114,Z1416,Z1416⟩,Z2017,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z190,Z2897,Z190,Z190⟩,⟨Z959,Z3875,Z959,Z959⟩,Z1562,Z2274⟩,⟨⟨Z442,(R Z3311 u127 127),Z442,Z442⟩,⟨Z1110,Z3963,Z1110,Z1110⟩,Z1722,Z2444⟩,⟨⟨Z596,Z3510,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4041,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R u51 Z2650 51)⟩,⟨⟨Z761,Z3703,Z761,Z761⟩,⟨(R Z1452 u61 61),Z4135,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2051,Z2771⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3907,Z998,Z998⟩,Z1614,(R u110 Z2357 110)⟩,⟨⟨Z474,Z3337,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3983,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1752 51),(R u110 Z2475 110)⟩,⟨⟨Z633,Z3569,Z633,Z633⟩,⟨(R u27 Z1336 27),Z4061,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1938 70),Z2666⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,Z2117,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u51 Z2819 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3791,Z872,Z872⟩,Z1516,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3931,Z1045,Z1045⟩,(R u1 Z1644 1),(R u110 Z2381 110)⟩,⟨⟨Z530,Z3412,Z530,Z530⟩,⟨Z1196,Z4007,Z1196,Z1196⟩,(R Z1823 u44 44),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3620,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u71 Z1991 71),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2883 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z902 51),Z3833,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1535 27),Z2260⟩,⟨⟨(R u65 Z405 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3951,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2410⟩,⟨⟨Z566,Z3471,Z566,Z566⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4027,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1851,(R u51 Z2606 51)⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4119,Z1420,Z1420⟩,Z2025,Z2755⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2901,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z974,Z3879,Z974,Z974⟩,(R (R Z1585 u91 91) u127 127),Z2289⟩,⟨⟨Z451,(R Z3315 u127 127),Z451,Z451⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3519,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1309,Z4046,Z1309,Z1309⟩,(R Z1900 u69 69),(R u51 Z2654 51)⟩,⟨⟨Z771,Z3710,Z771,Z771⟩,⟨Z1457,Z4140,Z1457,Z1457⟩,Z2061,Z2780⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3913,Z1002,Z1002⟩,Z1622,(R u110 Z2361 110)⟩,⟨⟨Z481,Z3352,Z481,Z481⟩,⟨Z1158,Z3989,Z1158,Z1158⟩,Z1768,Z2486⟩,⟨⟨(R u6 Z644 6),Z3575,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4080,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u110 (R u70 Z1946 70) 110),Z2686⟩,⟨⟨(R u1 Z811 1),Z3758,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,(R (R Z2141 u44 44) u58 58),Z2800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
