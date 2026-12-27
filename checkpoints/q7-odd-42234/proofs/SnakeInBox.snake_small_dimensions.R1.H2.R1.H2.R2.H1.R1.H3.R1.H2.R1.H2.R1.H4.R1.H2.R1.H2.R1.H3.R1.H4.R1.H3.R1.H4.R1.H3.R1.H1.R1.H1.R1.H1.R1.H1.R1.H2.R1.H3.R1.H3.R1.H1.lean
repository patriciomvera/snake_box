import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2466113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014928) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 3375473) (lf 123708011454623) (lf 123708011454623)) (lf 106115288719541) (lf 114912858317001)) (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (node (lf 100617059360931) (lf 16107217008) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 119311441666201)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 16107315312) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 123709890961617)) (node (node (lf 2080612379) (lf 3342663) (lf 2080612379) (lf 2080612379)) (node (lf 31339638579221) (lf 1015866) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443769540) (lf 61030211084387))) (node (node (node (lf 1335443) (lf 141303956185305) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 3424633) (lf 3422904355) (lf 3422904355)) (lf 106115288604825) (lf 5704933443)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 10920724715757726105608) (lf 12214919222) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1581121) (lf 9150593986187708924056)) (node (node (lf 84023517438318590189256710) (lf 3457327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524820) (lf 136352864600136) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 68726792478797))) (node (node (node (lf 319495) (lf 2105583) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 11584834534455804051498) (lf 119311307415701)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 1106026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3473719) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416605737) (lf 100067638165556) (lf 35737416605737) (lf 35737416605737)) (lf 5839118407) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 15033253984) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465227) (lf 130307430383788))) (node (node (node (lf 368657) (lf 141303956250849) (lf 368657) (lf 368657)) (node (lf 6641602578041397330052) (lf 1089594) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311925) (lf 122610110881943)) (node (node (lf 46730922074131) (lf 3408159) (lf 46730922074131) (lf 46730922074131)) (node (lf 11678351531) (lf 1187898) (lf 11678351531) (lf 11678351531)) (lf 1597507) (lf 1843297)) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 117659958689846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12101424440460528091144) (lf 1612349146315407398)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 66524816023607) (lf 14966972615) (lf 62129722499121)))) (node (node (node (node (lf 286727) (lf 9445818464106941382832) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (lf 106115288719529) (lf 132506252353743)) (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 1089660) (lf 1384489) (lf 1384489)) (lf 34638576148511) (lf 123709622493337)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 1187964) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 123709890896033)) (node (node (lf 3959676955) (lf 3457353) (lf 3959676955) (lf 3959676955)) (node (lf 33538930286629) (lf 123158187999296) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769480) (lf 59930565173291))) (node (node (node (lf 1089541) (lf 140754200363224) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 7084382990303170461848) (lf 5839151123)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 101716168335525) (lf 12886007872) (lf 101716168335525) (lf 101716168335525)) (lf 35738221944865) (lf 5570650139)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 7822338331541218279556) (lf 7181459523)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (lf 12249124497688531386436) (lf 62129722662957))) (node (node (node (lf 1368199) (lf 17248805055) (lf 1368199) (lf 1368199)) (node (lf 88255274414891845003001860) (lf 1187845) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1548349) (lf 118761551593620)) (node (node (lf 5570207763) (lf 3424537) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 53332690001999)) (node (node (lf 31337759301653) (lf 3211577) (lf 31337759301653) (lf 31337759301653)) (node (lf 91880723694654925561987088) (lf 116560312827956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 129757943210148)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168998) (lf 15301689444) (lf 104465954168998) (lf 104465954168998)) (lf 6375989323) (lf 7584211023))) (node (node (node (lf 630789) (lf 1157561459784024256) (lf 630789) (lf 630789)) (node (lf 30239321546787) (lf 13422862408) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 122060287959190)) (node (node (lf 46731190542357) (lf 3211553) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 193520556818464)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 131953610063926) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 53330676293663) (lf 3539303) (lf 53330676293663) (lf 53330676293663)) (lf 35737953542185) (lf 1712209) (lf 13577312605488510795824)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 3391859) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 136901614297257) (lf 132506252353737)) (node (node (lf 647175) (lf 3227913) (lf 647175) (lf 647175)) (node (lf 26940786663433) (lf 1187975) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 10201022488) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 8302034753247350751392)) (node (node (lf 10604478619) (lf 3244363) (lf 10604478619) (lf 10604478619)) (node (lf 11363464596172608782372) (lf 136352327729216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7181295691) (lf 1941613))) (node (node (node (lf 565253) (lf 1153058409375531192) (lf 565253) (lf 565253)) (node (lf 24741763391523) (lf 3391869) (lf 24741763391523) (lf 24741763391523)) (lf 34638710399019) (lf 46734814781461)) (node (node (lf 139273) (lf 3522835) (lf 139273) (lf 139273)) (node (lf 101716168335497) (lf 14228185172) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779502624) (lf 190221015138330)) (node (node (lf 118209782161559) (lf 3391797) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 8412670172896167501956) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 34638307680279) (lf 14228095060) (lf 34638307680279) (lf 34638307680279)) (lf 14027432133) (lf 68726792429613))) (node (node (node (lf 79790579942186610048679940) (lf 16040845503) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311931) (lf 47834326425623)) (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 123710025162959)) (node (node (lf 18143619751945) (lf 3522875) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 12080463924) (lf 132503030849709) (lf 132503030849709)) (lf 963883583378350214) (lf 7449894983)) (node (node (lf 10805829783) (lf 3539297) (lf 10805829783) (lf 10805829783)) (node (lf 104465886920854) (lf 16107044970) (lf 104465886920854) (lf 104465886920854)) (lf 7449862223) (lf 13503521126143666798638))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3691323431) (lf 14362386518) (lf 3691323431) (lf 3691323431)) (lf 106115557138589) (lf 123709622509781)) (node (node (lf 83418980732527781374738436) (lf 3457315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 14362484822) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 123710025212121)) (node (node (lf 119307280490633) (lf 3195205) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405347) (lf 13422362682) (lf 3691405347) (lf 3691405347)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (lf 66524279119913) (lf 62128917192783) (lf 141303419363565)))) (node (node (node (node (lf 1597573) (lf 25233924152) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 3539315) (lf 3422855203) (lf 3422855203)) (lf 136902151184565) (lf 8855446076609906933904)) (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833158153) (lf 11275395112) (lf 31338833158153) (lf 31338833158153)) (lf 12953575583) (lf 8265118743802991411352)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 117657945423896) (lf 4228243499) (lf 4228243499)) (lf 125907571876035) (lf 9445746396616225063072)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13826097355) (lf 62129722712109))) (node (node (node (lf 1613957) (lf 25502392380) (lf 1613957) (lf 1613957)) (node (lf 55528357404707) (lf 3506557) (lf 55528357404707) (lf 55528357404707)) (lf 33539064422427) (lf 1531270608053633044)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 128105521160357) (lf 15033491552) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 123160135106764)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 11275157544) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 1603340847750594596)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 131955757547606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 132507057823917))) (node (node (node (lf 6198790635083801870468) (lf 17249018049) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 1540282755446358038)) (node (node (lf 84672462880915) (lf 3375389) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 15101321375)) (node (node (lf 10330428896601853558792) (lf 3309887) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 12214288438) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 196819964149798)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813337) (lf 16107143280) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 1974385))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 88858040197222780681601030) (lf 15301910628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103915929829532) (lf 123709622509769)) (node (node (lf 117108257235091) (lf 3227941) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 15302008932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1613893) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 3162439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 92484965266054652776169490) (lf 15301640250) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035269) (lf 1117024664621449384)) (node (node (lf 106113677910173) (lf 3162479) (lf 106113677910173) (lf 106113677910173)) (lf 66524816023577) (lf 62128917192777) (lf 132507191877809))))) (node (node (node (node (node (lf 286725) (lf 9445818464107210014896) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 3408241) (lf 106113677893785) (lf 106113677893785)) (lf 101717107974313) (lf 123709085573325)) (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 783718705347707014) (lf 16643981317) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356211759) (lf 136903762043033)) (node (node (lf 117110136316053) (lf 3260711) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 16643981329) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 141302345474265)) (node (node (lf 32437539397651) (lf 3375433) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834789) (lf 109964048269376) (lf 33538661834789) (lf 33538661834789)) (lf 7969930299079227113608) (lf 61030211084363))) (node (node (node (lf 1597587) (lf 141303956185273) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 136902151184553) (lf 5704933395)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 10920724719606218145800) (lf 475143) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356260897) (lf 6376022091)) (node (node (lf 84023517546404981246148614) (lf 3522863) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91277957943850287122169894) (lf 136349643374616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840344261) (lf 876643)) (node (node (lf 10478020867438799962132) (lf 3375445) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101167217803412) (lf 13422788680) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 68726792478765))) (node (node (node (lf 581639) (lf 2105567) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 11584834534455804051482) (lf 121510330671253)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 16107044871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 6510338135)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 12080070708) (lf 62125695672361) (lf 62125695672361)) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 1957999))) (node (node (node (lf 630801) (lf 141303956250817) (lf 630801) (lf 630801)) (node (lf 8412490009117514285188) (lf 12885426181) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311917) (lf 119311441649815)) (node (node (lf 46731190509587) (lf 3440927) (lf 46731190509587) (lf 46731190509587)) (node (lf 11544125602) (lf 12885426193) (lf 11544125602) (lf 11544125602)) (lf 4765294659) (lf 53332689952801)) (node (node (lf 101715094462613) (lf 3473729) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 123157516910646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477220814650114056) (lf 136905372803301)) (node (node (lf 35736342749213) (lf 3424615) (lf 35736342749213) (lf 35736342749213)) (lf 31339772715033) (lf 16040714439) (lf 1657386792662171728)))) (node (node (node (node (lf 548871) (lf 9445818463007429755056) (lf 548871) (lf 548871)) (node (lf 7084274890716363292816) (lf 3506545) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288719513) (lf 123709085556937)) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 139271) (lf 26940786663461) (lf 26940786663461)) (lf 11732417495893935505438) (lf 136903762026697)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 92369177608216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 141302345474209)) (node (node (lf 3959644179) (lf 3490121) (lf 3959644179) (lf 3959644179)) (node (lf 31339638464533) (lf 125357211287616) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 13355938164705535475786))) (node (node (node (lf 73733) (lf 140754200363192) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 9150449853405433594024) (lf 680003)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 13422362631) (lf 128104447402149) (lf 128104447402149)) (lf 96716463925156082222497824) (lf 190221820510282)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 11274764328) (lf 11745452199) (lf 11745452199)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930791) (lf 14227947604) (lf 34638441930791) (lf 34638441930791)) (lf 14027432139) (lf 68727060930637))) (node (node (node (lf 1630343) (lf 1958111) (lf 1630343) (lf 1630343)) (node (lf 88255274414894044026257412) (lf 1089553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738222026805) (lf 120960574849172)) (node (node (lf 1812127763) (lf 3473689) (lf 1812127763) (lf 1812127763)) (node (lf 32438747504683) (lf 1015815) (lf 32438747504683) (lf 32438747504683)) (lf 106115557105825) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3359035) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 117659824472116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393151171) (lf 127558718357668)) (node (node (lf 6375596055) (lf 3473761) (lf 6375596055) (lf 6375596055)) (node (lf 104465954168982) (lf 131956697071716) (lf 104465954168982) (lf 104465954168982)) (lf 7449731147) (lf 7584210991))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 2751782947) (lf 14227767301) (lf 2751782947) (lf 2751782947)) (lf 95507501207548606221221916) (lf 118761685827734)) (node (node (lf 46732801155093) (lf 3277089) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 119309428007063) (lf 3457347) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 35736342732825) (lf 3359083) (lf 35736342732825) (lf 35736342732825)) (lf 35737953542169) (lf 53331750412365) (lf 1657386792661942320)))) (node (node (node (node (lf 9518817198302440767492) (lf 203416228479026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 136901614297241) (lf 8265082710607389065360)) (node (node (lf 385055) (lf 3260681) (lf 385055) (lf 385055)) (node (lf 31338833174537) (lf 10200743943) (lf 31338833174537) (lf 31338833174537)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 97926681115943859833552900) (lf 9445746397716005191840)) (node (node (lf 10470252690) (lf 3260747) (lf 10470252690) (lf 10470252690)) (node (lf 11363464596172608782356) (lf 12885917760) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7181262915) (lf 62129722712165))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 34638710399003) (lf 186922681647172)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 128105521160359) (lf 14362001415) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 1558297153620230170)) (node (node (lf 100615985488019) (lf 3424565) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 110016382146554406048989228))) (node (node (node (lf 79791760533807327459983364) (lf 140753462083774) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 11274616837) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 52232641372183)) (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32438747488291) (lf 11274616849) (lf 32438747488291) (lf 32438747488291)) (lf 141300197630113) (lf 15101321431)) (node (node (lf 84626873552489231146975240) (lf 3277117) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 131953475846196) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 6644359207)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 16643981418) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 16175194319))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 3154436131) (lf 15033171973) (lf 3154436131) (lf 3154436131)) (lf 105565801316524) (lf 119311441764553)) (node (node (lf 83418980840616371454885892) (lf 3522851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 119309428072601) (lf 3227973) (lf 119309428072601) (lf 119309428072601)) (node (lf 3691405331) (lf 14227767354) (lf 3691405331) (lf 3691405331)) (lf 128107668906183) (lf 132506789159081)) (node (node (lf 87045020344130017658339344) (lf 3506539) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 66524279119897) (lf 53331750395977) (lf 132507192107217)))) (node (node (node (node (lf 1204359) (lf 25233924152) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 101716973658265) (lf 8855446076609772716176)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819292335) (lf 9150593986187843240088)) (node (node (lf 47832446984211) (lf 3391789) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 827491)) (node (node (lf 4093878299) (lf 3211601) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 13691871426) (lf 68726792478821))) (node (node (node (lf 1105927) (lf 208915598770236) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 34638576115739) (lf 186922681532436)) (node (node (lf 1319057) (lf 3326229) (lf 1319057) (lf 1319057)) (node (lf 128104447385737) (lf 15301640199) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421857) (lf 123160135106716)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 131952670539816) (lf 35737416622121) (lf 35737416622121)) (lf 5302198343) (lf 1603336999258325028)) (node (node (lf 2214846491) (lf 3359067) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 136353804124246) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 131957302001868))) (node (node (node (lf 7379382255801213173892) (lf 17248952545) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 12214255621) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 1540278906820018198)) (node (node (lf 1220629) (lf 3440925) (lf 1220629) (lf 1220629)) (node (lf 10994520702001000833058) (lf 12214255633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 14967038159)) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453641) (lf 1612349146315407398)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136309) (lf 16644014200) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 62129856946257))) (node (node (node (lf 1417349) (lf 3293443) (lf 1417349) (lf 1417349)) (node (lf 96218610196643) (lf 868357) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 136904298930391)) (node (node (lf 99516339626131) (lf 3309861) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 868369) (lf 12684992683) (lf 12684992683)) (lf 42336097181763) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 868410) (lf 1482805) (lf 1482805)) (lf 128107668906181) (lf 1080992018976014504)) (node (node (lf 123705863954589) (lf 3244399) (lf 123705863954589) (lf 123705863954589)) (lf 66524279021593) (lf 101553310987325458780586000) (lf 141303419347153))))) (node (node (node (node (node (lf 548869) (lf 8892402629997261095088) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 3441009) (lf 123705863938201) (lf 123705863938201)) (lf 101717107974297) (lf 123709085573321)) (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 819747502366670982) (lf 16644087928) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356211743) (lf 123709622493385)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 16644186232) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 123709890961569)) (node (node (lf 3959660571) (lf 3408201) (lf 3959660571) (lf 3959660571)) (node (lf 33538661834773) (lf 116561118134336) (lf 33538661834773) (lf 33538661834773)) (lf 8560226109437932765320) (lf 61030211084331))) (node (node (node (lf 1597603) (lf 141303956054201) (lf 1597603) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184537) (lf 712787)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218129416) (lf 1105978) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738356162593) (lf 6376022043)) (node (node (lf 84023517546408279781031942) (lf 3178801) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 10201563160) (lf 11879702695) (lf 11879702695)) (lf 125908377215173) (lf 811075)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 103366241058964) (lf 117661971955796) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 68727060930661))) (node (node (node (lf 1122439) (lf 2105535) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11584834534455803985946) (lf 120960776315076)) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 6510338127)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3375457) (lf 4228112411) (lf 4228112411)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 7584211051))) (node (node (node (lf 237573) (lf 141303956119745) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 12885991488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 122609976533143)) (node (node (lf 46732801122323) (lf 3522847) (lf 46732801122323) (lf 46732801122323)) (node (lf 11678343330) (lf 12886089792) (lf 11678343330) (lf 11678343330)) (lf 5033730115) (lf 193520556818512)) (node (node (lf 119307280507029) (lf 3506497) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 125356540198966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1477224663142154248) (lf 132506789388489)) (node (node (lf 35736342749209) (lf 3457383) (lf 35736342749209) (lf 35736342749209)) (lf 66524279136297) (lf 16040845519) (lf 1657386792662171696)))) (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 3539313) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136902151184567) (lf 132505178579145)) (node (node (lf 253959) (lf 3178761) (lf 253959) (lf 253959)) (node (lf 31338833174565) (lf 1187847) (lf 31338833174565) (lf 31338833174565)) (lf 11732417495893667069982) (lf 119311307448473)) (node (node (lf 1237015) (lf 3506473) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 98966247473176) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 123709622460577)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 12885770304) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 13355938164705535475754))) (node (node (node (lf 172037) (lf 140754200232120) (lf 172037) (lf 172037)) (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (lf 9150449853405433495704) (lf 679955)) (node (node (lf 927837191354318982) (lf 3391763) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222823) (lf 13422878792) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 190221820510234)) (node (node (lf 100615985504407) (lf 3277107) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 105564391079976) (lf 12819226795) (lf 12819226795)) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930775) (lf 131955623329876) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 68727060930605))) (node (node (node (lf 1122313) (lf 1958079) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044227608580) (lf 1187973) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738222026797) (lf 990910679573102740)) (node (node (lf 3422740499) (lf 3490073) (lf 3422740499) (lf 3422740499)) (node (lf 58827026571307) (lf 1106044) (lf 58827026571307) (lf 58827026571307)) (lf 141300197728433) (lf 6376054863)) (node (node (lf 31338296188951) (lf 3391803) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494649641645491191824) (lf 123157382692916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 927851487757353094) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 101167352037526) (lf 136354743648356) (lf 101167352037526) (lf 101167352037526)) (lf 6375989319) (lf 7449960527))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 30239724216359) (lf 14228168788) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919622172) (lf 999917878962077846)) (node (node (lf 46732801187861) (lf 3359011) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 14228267092) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 1585320401457250336)) (node (node (lf 119307817394325) (lf 3490115) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187603) (lf 12214829110) (lf 3557187603) (lf 3557187603)) (lf 110514274869385) (lf 128108474212521)) (node (node (lf 53328528777241) (lf 3391851) (lf 53328528777241) (lf 53328528777241)) (lf 66524816023605) (lf 53331750412361) (lf 1657386792527724592)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 106115288703145) (lf 8855378520966094717072)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 31339370061861) (lf 10201653272) (lf 31339370061861) (lf 31339370061861)) (lf 12953575607) (lf 136904298930329)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 112713432342723) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 116561655005256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 68727060930667))) (node (node (node (lf 1220741) (lf 25502392428) (lf 1220741) (lf 1220741)) (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 33539064487979) (lf 186922681647124)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 128104447402121) (lf 14362402902) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 3473717) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3473751) (lf 14832345237) (lf 14832345237)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 110016824868412175078228012))) (node (node (node (lf 79791760605864921497911300) (lf 17249018097) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 1540282755446358086)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 58827026554915) (lf 11275477032) (lf 58827026554915) (lf 58827026554915)) (lf 7121298999747529801888) (lf 123710025162911)) (node (node (lf 10330320810210796666888) (lf 3162431) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849705) (lf 136351522422836) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 7449665575)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558581) (lf 1015914) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 16175194287))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 3691307043) (lf 15033475168) (lf 3691307043) (lf 3691307043)) (lf 105565801316508) (lf 136903762043093)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3260741) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 14362001466) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35737953443865) (lf 62127843418185) (lf 132507192074449)))) (node (node (node (node (lf 1335431) (lf 25233924152) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 136901614280873) (lf 5839167571)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145828) (lf 12080701492) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819292319) (lf 9150562459341049888920)) (node (node (lf 47832447049751) (lf 3457325) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 2214830101) (lf 3244369) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 13422641224) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 59930565189709))) (node (node (node (lf 73735) (lf 208915598770236) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 34638576050203) (lf 121510599237829)) (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 6789194545579406164104) (lf 15301927012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 123160135041180)) (node (node (lf 7895918115861830975622) (lf 3408183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 136350717116456) (lf 62125695688745) (lf 62125695688745)) (lf 5839069255) (lf 1603340847750348836)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 14362312790) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 131957302001836))) (node (node (node (lf 7379454313395251101828) (lf 17248952513) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229469349) (lf 12214902838) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 1540282755446259734)) (node (node (lf 15944596496403) (lf 3490077) (lf 15944596496403) (lf 15944596496403)) (node (lf 10994736874783114616866) (lf 12215001142) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 14967038111)) (node (node (lf 10330428900450345582600) (lf 3375425) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607917) (lf 109963377180726) (lf 132504104607917) (lf 132504104607917)) (lf 44535120437257) (lf 196819158614054)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (lf 35737953558569) (lf 14966972619) (lf 62129856946225))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 100616656707747) (lf 1089642) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244535) (lf 123709622509721)) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 1187946) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 123710025113761)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 16107044922) (lf 33538930286643) (lf 33538930286643)) (lf 119310502109321) (lf 1117020815994978472)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (lf 94298575369917379513745432) (lf 101553901283135817486237712) (lf 132507057660081))))) (node (node (node (node (node (lf 155655) (lf 9445818464107209818288) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 3457393) (lf 123708011454621) (lf 123708011454621)) (lf 136901614297269) (lf 132505178595529)) (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 819750800901554310) (lf 1015813) (lf 819750800901554310) (lf 819750800901554310)) (lf 34638576148527) (lf 136904298930389)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 1015825) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 141302345474257)) (node (node (lf 2080595987) (lf 3424585) (lf 2080595987) (lf 2080595987)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (lf 8560262138234951729288) (lf 59930565173323))) (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 5839151171)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 12885426183) (lf 97318121824421) (lf 97318121824421)) (lf 35738222010401) (lf 6375956507)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 811043)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 123159530176596) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 62129722662989))) (node (node (node (lf 1237127) (lf 17248936127) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 139269) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11584825526706189451290) (lf 120960776315028)) (node (node (lf 3422724115) (lf 3408153) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 6510338079)) (node (node (lf 13745439023113) (lf 3178809) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 109963242962996) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 129757943210180)) (node (node (lf 6375596059) (lf 3408225) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 15033401440) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 62129856929839))) (node (node (node (lf 368645) (lf 141303419248833) (lf 368645) (lf 368645)) (node (lf 1368103) (lf 13422362629) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 122060287959238)) (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 1585320401457250336)) (node (node (lf 101715631349911) (lf 3522881) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 12214681654) (lf 3691421747) (lf 3691421747)) (lf 1477224663142137864) (lf 132506789388457)) (node (node (lf 53328528793625) (lf 3506535) (lf 53328528793625) (lf 53328528793625)) (lf 66524279136281) (lf 8781650092566125297862) (lf 13577312605488510795824)))) (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 3359091) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 101717107875993) (lf 132506252353741)) (node (node (lf 385031) (lf 3211529) (lf 385031) (lf 385031)) (node (lf 22542605918217) (lf 1105937) (lf 22542605918217) (lf 22542605918217)) (lf 11732412989545260630046) (lf 136903762026649)) (node (node (lf 30238247673875) (lf 3522857) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 100065759117336) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 9445746397716005191888)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 93089501971846011145191444) (lf 131954281152576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7181279307) (lf 13355929156955920744490))) (node (node (node (lf 303109) (lf 136904768684216) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 9150449853405299277976) (lf 1744981)) (node (node (lf 1187857) (lf 3490067) (lf 1187857) (lf 1187857)) (node (lf 128104984289447) (lf 14227767303) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 190221820444698)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 31339772698647) (lf 136353669906516) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 68726792429645))) (node (node (node (lf 40134926082057) (lf 1827007) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 1761367)) (node (node (lf 3422773267) (lf 3522841) (lf 3422773267) (lf 3422773267)) (node (lf 58826892337187) (lf 10200743953) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728417) (lf 6376054815)) (node (node (lf 31337759301641) (lf 3440955) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783085) (lf 125356405981236) (lf 106114751783085) (lf 106114751783085)) (lf 963880284776317062) (lf 1062977070777794724)) (node (node (lf 86441664369572614550798358) (lf 3514795) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855785096552431766) (lf 15301836900) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 7449960495))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 3154452519) (lf 14362001413) (lf 3154452519) (lf 3154452519)) (lf 106115557138605) (lf 122060220711062)) (node (node (lf 83417800140907063963435012) (lf 3424547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 14362001425) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 193520556703776)) (node (node (lf 101715094446217) (lf 3178821) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 12885426234) (lf 3959873587) (lf 3959873587)) (lf 119311039013063) (lf 136905372803273)) (node (node (lf 53330676293661) (lf 3441003) (lf 53330676293661) (lf 53330676293661)) (lf 31339638497305) (lf 62127843434569) (lf 132507192107241)))) (node (node (node (node (lf 1335429) (lf 3080313) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 106115288703129) (lf 8855446076609906966672)) (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 11274616839) (lf 26940786647049) (lf 26940786647049)) (lf 12953575599) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 3260715) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3457357) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 62129722712141))) (node (node (node (lf 1351813) (lf 208915598770236) (lf 1351813) (lf 1351813)) (node (lf 29140078338083) (lf 3473789) (lf 29140078338083) (lf 29140078338083)) (lf 33539064487963) (lf 1531270608053633044)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 101716168319113) (lf 15033171975) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421881) (lf 123709890928797)) (node (node (lf 118209782145171) (lf 3506485) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4899528771) (lf 1603340847750594628)) (node (node (lf 14832607389) (lf 3490135) (lf 14832607389) (lf 14832607389)) (node (lf 93694038668630720082395158) (lf 14362165334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738501) (lf 132507057823949))) (node (node (node (lf 110512261243017) (lf 17249018081) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229436579) (lf 12080021509) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 12617996332616565440534)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 15101321423)) (node (node (lf 10330428900450345598996) (lf 3277119) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607919) (lf 12080611380) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 196819964149830)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813353) (lf 136355548954736) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 131957436039342))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 3691372583) (lf 15301640197) (lf 3691372583) (lf 3691372583)) (lf 105565801250972) (lf 119311441764505)) (node (node (lf 99516071190675) (lf 3195173) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 111063963566275) (lf 123710025212065)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 15033172026) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 1117024664621449416)) (node (node (lf 87046201075363972919820304) (lf 3342701) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 66524816023593) (lf 62128917192781) (lf 132507192074417)))) (node (node (node (node (lf 1597575) (lf 25233924152) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 3408249) (lf 6644097059) (lf 6644097059)) (lf 136901614280857) (lf 696403)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 10920688686960707141640) (lf 12214255623) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 864796144030826654) (lf 9150593986187843141784)) (node (node (lf 84022336846697872777953286) (lf 3440943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 10201415704) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 4093911069) (lf 3260753) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524836) (lf 131954818023496) (lf 103366442524836) (lf 103366442524836)) (lf 5167996997) (lf 59930565189677))) (node (node (node (lf 188423) (lf 208915598770236) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 32439015923739) (lf 121510599237781)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123428) (lf 868359) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 121510263619740)) (node (node (lf 7896026202252887867526) (lf 3424567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446959) (lf 11275305000) (lf 62126769446959) (lf 62126769446959)) (lf 5839052867) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 131957301805228))) (node (node (node (lf 237585) (lf 17248821441) (lf 237585) (lf 237585)) (node (lf 125906229502117) (lf 475141) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 12617996332616565440534)) (node (node (lf 29138736029715) (lf 3522845) (lf 29138736029715) (lf 29138736029715)) (node (lf 96218878664867) (lf 475153) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 1008928926440472734)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 116560447045686) (lf 132504104607913) (lf 132504104607913)) (lf 1477224663142154308) (lf 196819963920422)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953558553) (lf 16040714443) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 100617059377319) (lf 16107044869) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244527) (lf 136903762043081)) (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 16107044881) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 141302345490593)) (node (node (lf 7969822190145161560200) (lf 3260743) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 16643981370) (lf 31339638579237) (lf 31339638579237)) (lf 128106595131529) (lf 1117024664621220008)) (node (node (lf 123705863954585) (lf 3342703) (lf 123705863954585) (lf 123705863954585)) (lf 94300641405253634983526424) (lf 101553901350691461298487312) (lf 141303419314385))))))
set_option maxRecDepth 524288 in
private def p2466113 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x318c52b836914bd24e6444893899ab33546318a5699af108c1af82c49207269443cc881000b287c40d400380d2294c133814d038604340328003000228fc0028a5b024a22fc461887110f2234c481818d04f20c7418b8c6314ae0da466a8a830822328c1e7892f1116252c220844b092a298a66ac02f005a332e40e8a1f146624c41ca4c6388060f32002ca6f00d2294c0a681c3021a0ecc1da80051506318c3ba876b0ee2299c53b8a7f0e3633446658a7299a7221c4d54cd1806200bc01585f9199f159c4c28881199b275439d4ccb8cf63326018802f00561cec4ea8881130a158c663c5330cd5331639d8cc38c6e33064ec8a09135132fe1ca8cbd935632ee4e7893698c7318c5318423196932e64c28cb79466269265ac859105532be20e882e995b1cec647cc251269318e0f88a7312fb19ec43ac857105100165378143000a07c4539897d14ce00c4015887492fb29bc0f88a730cf2228e369866890eb207c51286d3110a26242b185330cdd10e620a825d057d001652f8a6314a600bc0168005103a287450f888b1102252c4988441072a112452b841503ee019c53b41f78e3632ba033c25d073d00165318a6f14a6099c5248a4100ce01945238029000a000c51f8317087231bc52b8415191e318c04c88a111462294436887110ea239c489897d03ee0b743918caf14ee097465682bf05860d7c02d8a7f0aaa1f142a1881f19671d5c658cc5d143932be018802f0e7630dc40e4cad8eda1d9c5338a7f0bf21f1440f87eb195728845118a0498c7329c6318a7a995314ec3ab4c9d8e361cea64dc989193328245124c8f862e019c5238003147e0d24492886d1142244404c82dd194e318e3e6872313be283c3ab85330a76299c6398c4d14d5240650d8900887f1034415438f905610641ca8a5680d310fc133814d03860434017802b18c6045c52d806915060e3c1528907110224c452f8c671946295a1c7c26714b6326c1888c6714ae01945238001147e323c04c88a310e2234c0c6836919320e3c64bc441192b222c4a54c8f94be16fc6478a63095212946338a5706d20e3c51e8c96991f2924520840d079e124c24880ac80d30534017802b192a297c1888c63022e296c21f814314822924014828900b205340e1810d00d2291c018802f005a00ac51f8c9d013222844368999103e287450f8a250c4a222c4408885129626944ea89891952129425481f1068e11045398a7f0bfe203c2b386370e76299c5358a770c221a146474ca984ce298c24a83d0993b3274653c88b194b287440e4c9d935e31aa631c43f04ce05340e1810d00ca00bc0158001147e09c452d8125117a22fc460886d10e221d446988a5031a318c5418c6714ae328c4988881120e32741524ca386d23286017802d0729327e206882c993b099c6338a5706d232641c7888b192e326e23d84a5079e10345314c9988ae2a1a64bc33903c2252c22084490952298c206885909bd318e5378a47005e00ac51f826f0132318c64ac2a51923242c4428c8898c72494473881f143a287c5108a25111622044418885129626944ea89c91312318c5338c95094a324264ac06700ca291c0fb834d19271b142f886e49923050c5208a4900520a2402c8031005e00b425481f1068e11045398a7f101e204433c86110e7618dc53b8a6b191f1d94646c5250b15322e2b18c8512193226512881c990f158c642c8871315320e34588289903150432a85d10ead31fe20c8c7790c620aa48bca1b12f910fe0e18317122e10e421f8267029a04340338a47000628fc1388a5b18ee29bc312838f111626bc5078c6b0132228c438891305ba31f6391881298f7299c63cc53d0ac531ae31286cd0a8219521c7c02f005a24bc50e838f18d6295a63bca5b062e099c0868a47000228fc3278125118221d445280990b7e292452083d1093a126c0564c758c3e18da639c6730cd531c642f86790da61c5a637c02f005a0e3c636c81d186b30d44984c63806200ac6314c6b98ce31a640f8a8298cf101c1e64c6590c220a2631c5630b86159a48bc06700ca000c000818d05b6235c4fe891698c30da422b839098bf0d9c1eb8271072a1d744978c5d947a277a62dc50b0e75316638d873898af215c62ac6951059314e07e864698a3149c32083a508e2313e2378084989b187c4094c4b8cea19a2624c30f05b5311e4c68a2b12dd31163a587490b721ee40424c438e961d242dc852898831c743c9878c987f1c743cd878a987b28bc61dca3d13d530e64ef8a3d120930de4ea8c359466287a619c11d02362ff2618cb1b01d62d32617c3b90eb230b64a08c2b94122792614c0db0c69309e39b8c25910a2762611c1170775308613883b8983b30744d74c1f9102269431a4c1d9116268a60dc74d0e8e1dac1304c0d8026090c6064c198d0219aa60bc8a3182b01c444bc871112d304e3e28758982321ac0094c0f80263036038886b14562252605c81d07722874604ca3d1275301e4d78c059116287440b4c038f4a3006230883697ff142c5cc4bfd84ea09dc5fdc013013221bc51688a297f3228c04c4bf7906a2fd64418a3497e7204c40c8a0f147a28725f8c1310cd52fbe07e864897db093c1d14beb820619225f4c3e110352f9e12e874a97cb0fb45ad4be396b62f861fb8b2897bf2f745ad83ed16812f761ed83e11689) (ReplayFast.packedGroup 6 0x339a438c02d0056351a032c0650386000451f83ad0752049445f887111a606345378003021a00c40158a83198e11ec2198d1b14ae352c1e983ef07d6294c5318859105620b43ba87710cf619d45338a7f14e629ac2fc8cf11972159a6a5c02f005a00ac0ae8399199e231a663ca8300ca070c0008a3f075a0ea409288bf10e2234c0c68a6f0006043466383d31a96359c66d8a629ad30cc40564d6787a600c401683eb07ea295c5298c69105619ec33a867f0ee229cc5358a671acb29fc31d85f9134e1bbc6afc8831391352e6638859006200b453183eb14ae346c4248a8718961144535863b1a9326ac41c88871471331e016802b02ba231c4648881110624c44b08ca314ae346c24a8a63095e11445434c69880e20b21d8cccf12bd0eb65378003005a00ac52d8cc714c631a41d683b50762352c6af8d489ac723346b0c887144e206a6afca63006200bc016802b02ba231c4658881110a24c44858989071e35741508a6714a6159c2118771105a29fc33d85f914e53576017802b0eea34aa6adc41910593566017802d18e620a441685330eea1da420c8a5314ee295c38d8c5e9a9700b40158d4a9a93351c5414ccf946624c2634c003021a00b40158d49199e0ebc1d9815d118e232c4668881110a221c4988989144e31a4018802b1a6e299c1c78d390ac629cc29986d30cf619b21c7c02f005a0e3a69cc031005634e42b38d578bf229fa6a8c5330ac534de33f8d369a6b20b42118d34999f35240018031005e00ac6a883d307c60f9c5298a83105620b43ba876b0ee219ec5338a7714fe29cc2fc871b199d35564c28d53946627526a8c02d00560574462888b127633741dc4d4f805e00ac41684190846295c529836705420ee46a6cc091209352e0ae88cd110e289c42c8c689a93000c016802b10b22a0c1f38d47903605745138d45939e23326a1cc5d138935063b788289a7f1484322495d927628f44ae4d379a6e20a269ec8831441234651588d09a77288451189609a731dc469a4d378eea34d61388a529a672584698c88314422062682c775195d331e52d83df000600b4015815d150e2324441896118de34142574c6f88a2297a001c10d029a331c08b800314c6296c24a8c6e9a5f00c40158ce5105a29ac696c68b18f534763d28c589a0f1dc453f45978b2e13da637ca6314b631bc68c8a8285370abc14d4c6f94b6298c52f8a8719ce295c22b836918dd32461af84dc8007331c08b8a5b000605340868c91094a128c683429b8536294a683c47b005e00b40158d0710362a0c68d8a57073224c444089070536294c20883ca9a0f11ec017802d0056287c5128881110a24c448583990536341c52b4c9183e229cc663811714b6000c0a6802f005a32445418a871a5231e452b8d1d08c20e62695c2a114a534a642b8a729a4f30ac3ae4ce5806200b468f4c79806200b40158407105a1a1c3488a6b14ce187431b89a51102261463c4c9199ca07c45398cc7022e296c001814d14922904017802d0936127452f80ad150e114440d8a1f144228944408883110a24c4518896113120e6441b84ad14ae1e4419c8c9114fe216c3e98609100d32463c88031005632443f087a514a6159c53b8a671a4b09743b687489a47289461587589a43149c0424c91805e00ac1a38c9105353396663810d029a000c08b8ce514b53476018802d126e221c4d58d1d14a61044416868714d6347e30e86369a3b24c44408907005e00ac1504d1b880e0f2a68bc451107133e6442890a99cb00bc0158ce515060f2c5438a5f080e104452b8a5319f2318268ac813125e28f45074ce587962a1c52f881b143e2204498802f18c2295c2018ce49a0f341c5294cd18a361912663ccc708f629bc0868d151a2e298c6688a5b1a3310341e54cd18006053408683b119a133ee211882a99a3298c23d802f005a00ac66f885914e633445298d1919f6295a68cc859005e00ac20c882d0cea0a84535890f19e222244d64cd183c2108c26e835f14fe20ac3ba876b14ce29dc38d8cd09a2f29bc08681f119be29ca68accc7029a2a0c6868d138866297a685cd0b1039344650f8d0f946628c2686c81b150e342e50f8d09910228c441c4d0788060f2a682c47d14bd340e33d8ceb90ca20a2663ca6f198e2a0c001814d021a33ac67bccf714b5340633a882e99ff1034520802918ce339c19882830042089c1cf83a308e212f40848cfd8cea20b267dc39519f324c44408907054133de66f8a7303e2298c67ac40d19b533c6018802d18e933ae6758cf114a533ce20c882a99e300c4017802d00560a8448289071116220449d89df134a0ee440788110eba18dc2998a6b0cea19aa677c67f105133ae66e8031005a0ee4675893b0cea222c53589a30c7533b644089e099d700bc01683b91276222c497839514ae32bc3ba876b1993299c53b871b1991337e33d88a2998f000c0a6810d19be331c52d4ce98d8219a2673c4010795331e5378ce5198e298c2048cdb892a0f2a663c1f114e6207450e8cdb1116203430f89df14d61d743388cc699cb294c671c02f0056338664882a0993332644854cdf981633761b78a5e99b700c40168a1f1102269431b8a6b19ab19c4451406986be137a001c14d021a01a4001811719a93366636839099ab296c529826719aa2a0c20883cc99ab296c529826719aa)) (q (ReplayFast.packedGroup 6 0xd9c66540038006296c0fb8a63021a3462455c8bd1456239a0fbc38f15060fe4537810d1199000e086838f1506295c455800303ed252e20a8c9083ef00ac01683e7199a298c6b1815d03c2206c50e888b1296338c0fb8a5308f6105426c84491a1901a620a8068999b0f9c53788cd805a00ac40d8a1f144e220444389a5119a05740f88ccd14e522ae53788ab14c60e3c54183e714ae04345248a41005a00ac40d8a1f144a289c4408885110e26944c488cd02ba078442f885d14e629fc6788a6b19ba299c3398c730a9219a442486dd015a338c6868a53089210541a984d499bb00c40158d8e83ef0f9c0fb8a7719c6294c20a825d19ba297c2218d2988920e7a671c27119c533fe20a835f09a922ae1c7810d19fd21fe04c887f115533fe015802d15060f9c40d8a27110e23340ae81f114e6287c44089a514de333666a8cf114d5331e48589891ae512a625987df0dd90e3e1c7811714b6000c08684a907a6331c67f8a5707de294c018802f105635c43b5898514ee220438d8ccc99ff0434001838f022e296c2548cc71b06298c24a8d1a99ef115c2214cc799ee331c68d8c671ade099c543847b14be11446bf8a6b0d16299c29e8cff1116252c4ef8443101e1d7267fc0310056260c2b14cc7998e33de52b83eb1add331e1e9882f1482346c6338331190e294c1fa8a63097a0e7c1138282990f00c40158d05190d31e64ef8a3d130512a6086838f022e296c67b84a918f2298c6638a57081a297c1b4802f005a0e5449889371102221c4c289ab1a5d331e1c7811714b6043467b84a9198e31e6017802d1a5207c4539868714d631e452b8ce51356221c49b8cfe9a5300b4015815d1196221448589891ae634d263dc6250d861ab2254ca5b18f634a46348a57005e00b4015882d1052104452984a9054a241c440893119ff33fc1cc44a9805e00b42548347073229fc49a8763110a29dc4ec8d809a53327c5314c7b805600b40ae88cb110a262452d80311ad631ea67bcd2914b633dc4128d391ade00ac016815d1192220c4b083cb08f635b267bccf71a7307c46b74d3788f60f2a67bcd6f005600b40ae88cb110a242c464888312c2296c67b8d3594ae352c67fc461150d33de017802b1a36319c203847b04ce20bc257844905420e7c1558a529147360453b438f94de04341c7814d114633a433f8a670cf629cc1e98031005620ac67f8a5707de33dc5294cff87a620ac69a8a6319d219fc533867514d619ec5398143006200b4015863b134a22044c285670bf229fc3b88a5319fe0f8c52d4d3599d219fc533867b14e60f4c018802b07ea294c4158cf78ee21dac53f8a770bf236046aa856699d30f4c41648a3914619ec539867514d619fc5338031005a21546b24c8b934a28cc4e348a3806200b44518a6310ca218c5398a7f191629ac31d89a51102271c67486e89917228c53183d3006200ac625866b0d8220bc2998c8b14ce17e42b186ed1abe261a645c1430eea294c1f183ef14b633fc52b48a3949229041ef83eb07ea296c52b8a531a36319c13f866b0cd217840ee80ac871f29bc0868d95114619fc533867514d619ec5398d9d14c600c40168c8b0c7626944d58881110e24dc67b8d0710560e3c20c8d349a0f26144838031005e00ac69c82a10ace294c2fc8d069a6b0d9c52b4c8b806200b40158d9891473654537810d005e00b44518a631ab6327c52b8a5b06ce34d41da8c8b14d60e5449b8887135633c2645cc9f14b600c4017802b1ab219ac4168a670a66108c5298c8b054134d664f8a5b1a6a353a451cd9514de0434018802d005634dc53588a31b3629ca6cec031005a00ac6cdc1f11b3305744638d979102269431d4d37805a00ac69b8885119605740f88cd514e534de414866b0a6600c4015890b1312158c5338d6b1aba34dc52d4d959ade29bc0868031005a00ac42b8a7303e2057446388c91102220c4d289c91b26312c31d8a6a9b271b043744d9186ce0e526c7c5f90acd3636203882e9b1713cc2a64d89875a36026c3c7b70109243e444890e9213288c4844d85873221c669688388537330c62d40659276222c48282a08007000c0868065022e296c14d887115053606018802f193935e629287469a33234c52b4d138f6e202a14dc00300ca045c52d810d053611ec68d8a571a2634645314d2d97ea24ca689c3eb1a26352a14dc065022e296c001810d05360f4c6c08d8314c612546968d1b079e222c52b89df07de20ac6bc8a529b070f4c018802b07d60fd452b8a5318ce20ac3ba8c8794ce35e429e8c8713cd360614d885914c60fac52b88451a3535fe6a48ce49afb2fd44d34d7b8e361d5a6bcc2670eea1dac5338a771aef14f46bac71b0eb934b61e98143130634b452b83ef14a635c44154d2d9306319c68d8c69092220ac6b88a41006200ac01482830042089c1cf83a308e234b40844d71806200ac3ba8c7a98df3394535429b805e00b4015815d1192232c441888512c2242c4c48d711ae6295c6a5844918de298c206849509ae0f3c19c8267053620aa6b9c0310056319c20382671056357463d4d719ada35be42c8a629adb12bc637cc6f150d35ae018802f005620b44148411081a1dbc3b48a5314c629fc53b83470e360a9439d83ad9aa6241a032c003021a0eb4032887190e2359e1f983f914ae331e53188d3892a) (ReplayFast.packedGroup 6 0x2c0440387c30eb212541388adc9c7f1e6c56a871d0f8a1d6414587e49c7b02f405c82bd058e099c3b88c1316012fd65fa89d69c77101c1cf4e398bf21f8a71bc5f90fd935766ae8df89c6b100426f4e338c4a3742718c7c30eb138be28487369c5b045c715c47d077538a608183a29bef37dc57e4e2784e21d72712c6210c46303a711c71d0f3a143439b4e2182b6387e49d8a3d1189387606d83a29c3714f432d4e198f3620da70bca8d149202bc07080e9181d385636186589c2709c41de4e1186de204a707c71d1c1b1e4c39b4e0b8cb615640ac486f945a21ba704c1f10969381e0f78c17982e0262702c2ed0fd9380e08b865a9c030bcc17684b49bff045c1de4dfd86ce0eea6fccdf915f937ee0f48485096537e65188df79b9e2c226fac41d058d37ce3cd8b089be3039c1c94d1f81d6347a602cc0513bd37be22584ae9bdb04343374deb87da0da42258390912b22540384de98482316a6f3c46107da342a6f2c4491bc736cc41c4de19a22206a6efc81b0f2a2fde5fb8a209bbb205c5824ddb9baa2ba26ecc61d1baf03ac31a4dd58a161cda608c3f3103521b64368c109ba7205c50e888b135e374629e86549b9f1e6c41a4dcd9b862b726e5c81701d637166e28a269b931e443ca880b1601371e51c8dc599a618d26e1c49509b9370607583929b7f1c743cd8dbd8a1636ee39b8db997ee275a6dbc7951b6b20d46d9cd5d146136c62858daf8e6e36b6660863298330b4416c86ad0d5606140c585930b1e303a4c6c131183111d6515898c88e711d403f84729b57089c1e283a29a27183c6894da98b6a16c43a34da788120f226d2c5bb0f81368e5df867b1769368633f86911765367e2db852e9b3b01d403b80bf0f82202a6cdc3ef1b33013c0ae4d9586ce0da45ac4d8f8cd215bc33749eb83a2076426d46a3907a28bc44589eb141e1e2c35188129b131f4c30388089b0b1084104817c9b071a4c38b4d7f8cee19aa6b9c6d10e1d35c61f6881a9adf30dc40b41f787b607da6b1cd6314d535b644089c70dd135ae13d82c29acf09f41e64d639ac633926b2c6371ac726946aec8811ab3287c40b4d579a7a205a4c4ca09131134ae4c48885144a205a664c5490cd9321e3c8874693b31b0c374498b8a4a193245eca7b0f3629da37fccb7143d158620f882c871f107c415400195060e3c0008003149e158437f8ce8910f099c1e646ff806200ac34786970d2a1a0c5358a6714e629bc4ec8ce48ac30f4c4154001871e2a0c00085611ade0fa4529876b0ee229dc53f8d8113ae220c51a8c03150d15866b783d30006293c2b08a6f105e1a3c5358a8708c235fa2b0c003149e048e341882e8003295c1c78a83000235bc1e985611042000c527810d14922904017802b005212840918a5b1a36319c13386ff14fe221c5298347053e241c44089a513aa34e402e817b020631ba443c821190d1bfe3b88d2a82470ebc1ee8a530ed6341453b8a670e3614f46c08d0d0eb900065418d6f14de2a0c1c783d314ae15844108003149e04345248a41005e00ac0148001147e12846648a5b0246346c63388bd04ce21b44a383ff051234ac53f8347053e241c4868881110e27544c58d3914ce01740be8d5714e61bfc3344d5799ba29fa69cc769114534ae4108003149e04345248a41005221843b7805d02fa05ec0d681d3041d332608683dd14a61dac6828cc88ac3000c527882f0d061584537438f950634ac1c749319116277c3ae438f8006293c1c78a571aae29bc4988031005620ac41686970d2a35645338a7313b326944d48881110a26144ec8d390acd35663478c6e9aaf000c5278683105a000c527838f14ae24c6017802d0826109c52d8a5306ce0e544988881120e331a695ca831a5635ba6a7ca35106934ae1c78a57150e11846954d4b9466241a69ccce31aad34ae017802d1b09341e2308838998f00bc0158d2a9873288c4d948798eba30e4150438f90f20e3c5318d071ab6000c527841f1056043434786970d2a29ac5338cc714e534d660e86549a5f28f44d74d079ade0e3e43c8003149e107c086838f1056315c539882d0d1e1a5c5358a67198f33944d289a9110222146838cc714b50e3e25088790006293c20f810d1492290401485611042315c42a8a7314fe34bc52d8d1b18ce12741338c87071e01740be817b035a083a697c003149e107c0868a49148200bc01580291a5e294c1a382a5120e22044d28ce514d6040c0bd805d04e20e3a697c76b1a0a29dc5338d811aa6341a2b0c003149e107c018802b18ae21545398a7f105e1a3c34b8a6b14ce33942fc89a5110226144e385610ca61b92695c271054121e65378003149e107c341882d1ade29bc0018a4f083e1a0c417882d021a2924017802b0942215443c8a8714fe29ac67889a5134e22044418907146a20d43d28a770ed6294c68cc3470549343662e89d2871f1da41c78d5c99c71d8c4514879883e315c3418103189605e432386dd0362083a1c7cd8914ed000e086838f1506000c08b8a5b1ace21e24abc8a713fa255a485c25d0ece1d2243cc003022e296c1c78a83021a21e4531881b092a00bc0158a25110a242c1e583d10812099c6954879871e2a0c40d8a1f110228c443c8a5e999b1c8c651c53d0ead21e668b8a8680070e3c541800307e621e449888cd9946297a0fbc02f005a))) (q (q (ReplayFast.packedGroup 6 0x24ec782883915b2112420c8f10927728bc518888b110224ec4e38e45105a1a2c3438ae91d7e2bd2722c3d3084a39141dd4f179daa2bc47518b051dfa2b7442c80bd0176137426d83d30832108c2128ad915aa2b441b381171e1e28bc445893b1c253c563c887489e1f112441c8b089dfb216405e80bb092a3bb620684dc9d472c247518ae51e1e205c5108883146a3bf47768adc9dfb3b545788efd15a2205c50e888b135e1b04789c6251cf93bb605e80bb092a10047764f11817a02ec26a884909bd3bf67878ea315ca21445808ea50d8202ec05c8103082e05fc378868d1df93c3e56c8b091e13205c50f888114622b84782c45710713bb674d84d49d47397c5188881143e3a8c6b88ad89d47397c5188881143e3b54752807700e61af437888191d130f841fc8ea315ba2b4409481031d11397e5848d439a2e2b82428c84310a12fde4408a311a0d21465848ed515e23a94360885115ca3bb456e8bf7160a350c3b18af91e0a20e4517888b13be397a782cea5161211242308ad9080e31a431f83a09a8702fc05e882910121a3c34586870f863c0c5688ae915ea07c429e86e91a861d5a5fbcb09017e02f478487c31e062bf47828bf710153c2605f80bd1e193bb67528ed515e221445728b090d8202fc05e8eed160a3c24786c80717ef205c3c88bf69e132c243e18f0315fa3c24782c817143a287c445888113be28c43ab88350a7a3c12784cb0907c202fc05e8f0110153bb65848f090f863c0c57e8eed15aa1dc4414868f0d161a1c5688ae915ea045c0f8853d0dd21974785cd2f13893bb61388eed10521a3c345868715a22ba457a81f10a7a1ba46a1875c9ddb1d8c3ac8af913be1e6c7764f09961202fc05e8809100e1d8c3b8876f0f222be456a8ae904e21c6c29e875d1e0f277c776c88b145e20d2428cb09017e02f405d8f0715ba3bb478484dd09be21442248809100e1e4441d8a2f1462222c44089df143e205c58287630ee21dbc57c8ad515d209c46bb4f09817a02ec1e98419082e2c145688f09022e20e440d8449143a136c445847b127639045704eed961202fc05e80bb00ea01cc56c8f0b10a220244038ae108f21e4422b84df107a28d47848883160a275c21188271dda2b52785cf0715ba2b641b38b09017a02ec26e84db07a6112441c8a2f1e12222c582893b0846109456a8ad1022e384a784c3d31bc13c1e58480bd0176125426e84db07a610342248d0b16093c163cd8ae90eca2be2781c72315f93c063c88eee9dff220451888349dfb2bd476f8ae89df720643d28bf69df331745174ef79072090477aca3b12720e42779ca3d14013bc6081817e9ddf2fdc40c4eed817e02f441488070ec61e447668af89dd71ba4774c8391dcf343c4e34ee5817602e40988ee3882605f24eac9d518b13b863e287230ead3b7e7638ebe910b281c44289cb0dc93b761b383909cdb14cc7364ecf81b63b3a76dc159021a19aa76cc7c515f93b5e05d80b907a60f841fc8add15a204c433b817c9dab01cc03b86d30d793b4e0988d7e9da310ac081842c9d9f13e43244ecd84823162765c68315a13b2634185609d8f357c40b4ec58cfe20ba761c0eb07293b0613887589d7f17e43724ebd84e2204c3ac8ced99da284249fca23127d278e51189e29d7709041c88c8f18b53ae61ed88189d6f02ec05c8131081605f275ac0eb1b8b371440e4eb3826205f2758c44b08853abe29e85f90caa26bc44589c50dc93ab64db89cf12853aae70883b9142228cc49e4a0f9116283c4094d6d936228cc50849a59ada2692754c61d0a7a142c32a8c1d0c653a9e2c1853d15d13a9603b80730d7d3a8e05d80b907a60fe40be8ad09b9b02f405d83d307ce3732750c3f91d3f07c440d8e9d8dd2357e6af8a209d37112441c4d359a6a399a74cc533017e02e429e8ae90ed2160c57c84f91d2f090464e4e9584e23a4e1a382a29d23045c0f886591d1f26bc44589c50dd13a360f886e89d170fec40e4e89817602e404d8a91027a0504202817e9d0f34bc50e4e85903a2c12741c9031ccd3a0606d80eb07422b6273fc40715b939f608b86589cf719646b0cd61136d39e64d18117111626bc32c4e6b9cd60e4a73bc3470fc939d628586329cbf1dbc72f8ae89ce718743194e718bf239be36186e49cdb1f0c3ab4e6b9a5e24ba6b7cd6f18b539966f98e649cd310744154e678c3a18d2732cafd0e3a37e45848e639b721ce2730c1e70dd9397e03b80750e5a1f0457e871d017e02f44038e5d8f86328a72dcd6f0e71396640f8c370e71395e30e8bf29cab1c7439c4df39be62bf2729c3f91039259e6ea850b1985222644489669ca3319c56e4e4993a61ce271fca351106275c39c4e3d8c3a393c31a4df995fa37e444089e11aba2c1471f8e491c79393e6be883c9c7b1c741178e3d15aa090456c807500e611dc1cf4e499c7e2b946ae8b051bf2220449e83d31c922b6420e840715aa2b74570847d1c9b0dbc6104e4b97ea3862724c82707a608bc05e80b904822b5420882c115ba099c1b383b91c8f11f45704e3f9aba2c1471f842308322b541208ad89c7f35745828cb515fa08bc38e8df9110227846ae8b051c7a1cb405e80bb00ee01d441084dd16121f0471f4e45822e2b42721c1171c830dbc1dd4e3f9aba2c144108ad51bf2220450189e115fa1c7405f80bd1c7e) (ReplayFast.packedGroup 6 0xd8e05e836286c302f41b0420b8176082a108c0bb04210166022805880b7011402d4c4985d23122106c0bb041904ee023813a827b011c09e413f808e04fa0a0c047028114a601c852886cb02f41b2420f8176083a142c04905090a1e024828685070124141452f807214ba295c0390a5514c601c853084cb00dc1324263806e098a130c03704c121ae38d87250e4e004c123886b145623d27f2c80f06e2091439c4fe383e20fac2574fe180ae05f263ec7150e1e082434e4a119466284463e4fdf8bca175c4044fdd900617644054fdb80ae16227ecc3d9184527c650489f09103220440d4fd780ae05fa7eac25b058d24ce511893293db28cc4f641a5834a1362450c8a101313e3629e8f8c9fa71f0c7e8c6c110a53f3e2b2856709c6144a7e6c46910713f2e190831f07713f2607384690725227603889c311393f1e31286549f8b203439b4fc38f221d327e0c795106d281e5038a0913953efe1b3811707b20ef4756865c9f7b343c4d849879446261c2b24fbb8cf620b27dcc76b105d3ede38d8ba890df21bc0094897869201c444b892692e7286c4b94fb586260c441dc4fb3933625c651689709367189451189b30cb13ec63ba882a9f5f1dd47d6c69710613eae02b81749f5315f43a54a31946628c441b4fa78d2e20ba7d2c2750e4e1d624abc7c90f9602644ab848a9f471dd433f88309f431e545d54f9f84ce0af27cdc5331f353e367c687569f3b13e47cdc5e90b053e663b8882a9f2f1dac4154ef38f4a3e224efcef313bd3e563ba8ec49f271dd44184f918eea20ba7c7c72317553e36406865a9f17219c30888089f131f9441b8d0f14053e1e29187469b0f194c1de47bd8f72361a3ddc7bb01061ef24bcca2b12f13e160ec81dd18953e0e51a89c91e5e20e215bc2b9056e162a25ec4c9097a0f227c0c41302623e040be85750cd53e060d6820f03aa19a27bfc5f90f8a1e543f14f7d903232c43ae4f7b87460e7c0d981089ef3124c09683ca9eef2dec2288b8c9887310c01c874a9eeb16d43094db18e3636c27b9c3dd1ee30dbc7b7c47d07713db63b88e689b5f142c30f8dae9ed728444094f698aae1b92617c723185d35a612887489aab35542b14c4d809235a24d5c9ab189a273c50b4f6786aa1f544044f65806a00e43244e758c3e39d27b1c67f1a813d86120850b1e9d3d7e33a8646984f142c6138c4c9eb709047ad8ecc9c2307643374d6d9c2235b473e4f5d875a0a82676c53d102633b43ab48a194562282613cc2714293d6e64783909a1b1d5c68687369eb3204c6b686549eaf00d401c864a93f328ac4fc4f558132047c45389fd1185275651989d49ea71ea41a287ec9ea30da41c84f4f8c66330439d4cb9997218ca7a6c22f18b13d2e3d487389e9305147334f4790aa20a27a2c79110693d0e133875c9e830d1c3f64f3f9e0e1d5a753c0bf017214cc7534c8d8d16323279ec7a50a163cee41a8d7d0c65269e51189a693af288c4eb48c99446232279cc85910593cde4318d5a9e6b28cc5188d429e570d9c68383d51e553cce3b1882e9e63288c4c34f2f833e1ba2796c3a515b13cae51a893f077525164b489449e531c6c3d28dd49e4f108426a4f258bf23c8e0f886ee9daf30ac4da4ca7994e277a510cf1b12c51c0e3d28db480ef1c0c32b80bf017601cc03b8b090d7a1afc38b8a2110ae217c5828ae515c23b5c790cde11a2d3a2625e839e9443195c05f8703017601cc03b86bd0e2e1afc584885710be2c145728ae11a2e28d45118a211d113c7e51189b30ca932363b480bf0172323278ec5330ca93c6e5048a069e2f205c37f86329d13207c6b88e8915b13c363b28d789d331d8c405470380e601dc74c870315e219c435f4cbb935632ec1c94ed58a7a35ea752c7931ca91c0e74c8703160a01dc03986870d7d1c0e03980770e061afa1dac3b50ebd229645280988e073a64381868516122ba405f80bd1daa3a947864f11822e386a76acb011b6e2bf2752c7c31e0614f4659ccb3102d37366e68ae49d4704340ba4e9980e601dc35e4e478a7a279632a89b5141227943ab4d5f8f86201a4e6cd5f103d26be4e789cc92771e5441a488b8f261ce2441cc3d0f192206688883e90a304341dd465781362a443608ea51daa21445808ea3160a24ec5728e4715ba195c2038f1911061bd44248af51a363c5c09e89c701fa22041d08a311e1d220e7238add0cae3a8c5828ea51daa027c04d8f1118d1195e56c8ae1161224ec57284611c8e2b747518b051d4a21445808ed515e21b0468b8369145e28c451a888b1102220c4d7895f138e24cc4eb8f1b15ea1a1c37a8829105a0f4c20984110c4a0e4c5688ad5068e3a6425a81450cad3c6e05d80b90dca1ba42fc81f115d22b443458413105e05fc3ba80db15aa0fa41c94e479086391a78cc0bb0172107c3478ef09e2f02ec05c86e50dd217e40f88ae915a21a2c20f8ef09c8f3b547518b051d4a027c04d8e4710523c4634386de9c8f1b0476a8af116123a8c582893b15ca21445808e4708a22b82723cf1115aa0f741a38839146222044af8e4709593c465468a49015e1dac3ba8af915d21e9429e871b107e28bc44589af13be195432e875d0eae189c3e48c329c8b26bc4458a2f1071352e6a58a3092773a8c5828efd15ba21644288b0116123b545788ea50d823c5c23d8ae106de)) (q (ReplayFast.packedGroup 6 0x3afa833c7231c8d41961a383e90959418e2128832a0c325346ac505f8e462f2282ec1450dd1416e0788877117141065269041125d4166416840d08262c4a81dc23f089a0d04168903aa0af1a3c82ac4131059414e08683caa0a3062c607504f8d1e40fa826c5f90ac9412e05b80b30dd9412620986971059411e5df90458d862ed2821c347145940ce288801312ed13b627686350c6603942ab85a32065410638d8a0ea07f1094416503d924230ec60c878ca0771e7c17c5039882620aa81bc79f145540d62e58bf8a06714444b7872710d922ae0de8185031607cc455811ea06307cc817c87d11d540b64d88dd0a057143431950298e363af2813c8172042287a812c6c31695408e5d386c31749408638d894ca03f189432c501da03a0fdc1f68b26a03b2cb41f88b44a037406c1f283f11681406e59383db165129362258a4ca0330dbc1dc50178c9213cc33550158db61b7400f50138bae17842c4501188fa1144256500f8bee17c460b500d96f62e3423e8442a0172edc5dc87c50f1940266888e18a00f041423883a0a00b045c32e5003a0062ca41fd8b0ea0070f9c1f28b0aa0032d9c3cd8b649fff0fec02782a49ffb07541064ffb8f7a0214293874c8bbb17842ee84f69eaf01f403c86bd1ead3fe602580470cd53fde5908f7f16293fd62f085529fe71f143c54e659cca2be27f8c71b0f361cda7f7c9c1133e3f9638e8736957b2af45e8879b17953eee2fc804f0ac93dae01b803507452b360ed813c95933ab41de4ac58f8a2f0202ec0b900b92b065608b2907be2c2a560c3f507ba2c3a55ec7950f4a2f2255ccb65152a2d0255acaad15631af43224aad8c9206d43224aa9826e0f2a547c021151d2a9678288350f4a2d3a550c4570f4a2a5454ecd2d106d19464a6875d0ca20ef254ccb0d08262d0254ac24118c12a465b2841316392a3e07e8a8987460e841828262949b0da41f482410721291623e83dd095929063458a3d8ed220ba519c1f107ea12d2516c36f08fa0f7413883b912ba12b2515c23f18b1288e3758a070fd9286e1b38fe49433215c7dd40279502009a50bca71142d28565368a14942729945094a0994ba28224feca8913f9273e53a89ce93872a144e149c194fa27024deca69137926ee52c89ba936f29444db499f94f2267a4cbca55132d264e5308992815b2934056498f949a263a4bfca4b12fd011601980448077290c01d495b8052256a02ec03300b90166019805880b700cc02d40538162014a028c0b100a10156058805480a700f40294051807a014202ac03d00a902b652280ac803f007c056401d803a02b200dc01b0159009e5628026942f2ad40134a159562009a509caa9004d2826550802693fb2b3401349cf9572009a4e1cac9004d27065608026937b2ab401349bb953a009a4dbca95004d267e55e8026932f2a640134993954a009a4c7ca91004d25fe54780268147028c01340a18142009a025c04b004d01260248026808b0114013403b8076009a4adca41004d02960528026808f011c013407192b601c2009c95b002522ee4ad88ba8133270c04c487b938621ea44dc9fd113521f64fe887c90ef27f443b497593fa267a4b6c9fd132525ae4fe897e92d327f44ba489393fa224a439ca1b10e523e650d88f89183286c46048b7943622da448ca1b11212556516898e922728b448948f7945a23da45aca2d116925465158954922328ac48848fd945623f2478ca2311e1237e51188de929b28cc7b548e194662382069ca3301a524b651989bc924728cc4a648db947a236a490ca3d137523964b488e491bb25a446e41cf92d2073a457c969115d229e4b488a6923f25a44a848cf92d2233a476c9cf11d922b64e788ac913f273c44f491d939e270248dc9cf136d16a650485a889e32824278432394120c8a17cca0905f1089650482249027286440948f3942e204a478ca13102523be50a88128b53265c2d444f192d613c2476c96d09e10de649683788647248419148e592460c8a471c91f06450be648e82f891c3246c17c422591e2089246fc8ef04492376479822491b723b411241cf91ca073a46cc8e1039d22c647181ce834723640d148af91be068a456c8dd034522a646d81a281a722b406948a79162034a44fc8af01a5026645480989137229c04c4071913e01c244cc89900e121f644d8070802721f4009487b90f6004a43bc877002521ce43980129fdb1c746134c5180723142731c7a51cc5343638d8d0c986700fc6194bfd80822ff2435c02f10d53df638d8f7c9b3b02f46ce4feb8f8a33327d7c4271f5d3fa63b58cfa9ef3102c7bc4121807e04821a6c0b506990d2e05a834a83e702cc0f941f5816607d2078c02d01e103ce01680f2869302d41a4424b805e092a122c02f04890936017824c849300bc1244247805e091a092c03f0249047e01f811e84f3010413c45438086150a288c0310a21143e018850e8a2700c428945fb816e17ea029c02b00a5014601580508bff02dc2ff45fd816e17f202ac02b00a903be01680ee9fcf1da47624f75817e3dd2772c6831dc9362e0258d8a9b3f00e46cf4619817e18622a9c04b0aa5153e025854e8aa3012c2a8454d80961532296c0390a590176022805c8c3702fc30d4613817e184a30bc0bf0c2d185605f8614820f00d40834109806a0422085c0350215) (q (ReplayFast.packedGroup 6 0x491665e8634a487216481f52418b9a48fe0e68bf8a47b0eec18e83bca477189c29a865aa473037c1b68392a46f11841f5893313ae0e641c880e701be203c1b587390e761ebc3d884ff181d44be431912e9a43191c32481b71a41313e8038c4e98271c8c6095235803a007c0235233841205fa918c3f1216535ce3048d72a45f19ac916c5e11b1548ae3438c9ea24302dc0589120a453183c38c52278412102c0bf52258c3e488e5088004a443187c356521f81aa041a90ec0db18d930d60758c11186a0e4a8fed1fd146d086e10d8246a437043473dc61d1cf5486618d8bf8a23f00b401580011942447c527521790ca327a90aca2f12421aaa909c91f1475484639288f0a41f062c0c280f0a41b334c479520b867e12b2904c2090e2537061f58dc0a40f15ac279852aa3b7278c61c91da9d4b09047525205997a18da901c865219f1a4486750218c3e4082900c6d50da242f28ffcc2511dd47f678d87e2a3f700f40208abb23f309041505187816e461a8fbc0bb017e47d603b8714a3e7142c70751f1a1ca090457b4657a3e202ec05f86570e3147c605d80bf0e2d47be021803f0cb547b64468052a3d70a941508311069947a630f8a10a3cf01c44d051e58a1a1e9c85851e3889213628f0c3f10009477e33e908ea3bb0fc41f48b90a3b714f48ecc757101a19528ebc28d095947568e691d1112a474e3d58834a3a3116c41c51cf93923e0c8428894a39b11648e5c7ad106d3d2661c89a71e92431a8e4c9a7187226bc733905d218d471e7738834a38b0c5418f82a2a3870a8c15082ed069947061fa81f1096546fe393826b0eb146f677386eea37744dc78251b983c226bc37551b78ed214943a551b5912222628d9c61d1ba146c644489d0a30346042af51af8dca070437751ad8bee169c3f151ab8c3e18ca8d4c1ef0dd1469e29291a58ce619128d1c0c30241468633b8646a33f1a5c51e519d9a1e24f28cdc5f9165d46663a4874d0ed214a28cbcd2d1e0946561f78dc0a32734b41c951918a4a19228c7c6270ca946366c58648a3170d0c3d687e4a3131eac3f15187816a1faa8c2cf051dce1b928c1c0b7201d46066978982a1e30fac878517f8c3a19528bec97b0a853b8e09886831dc545ee2fc87eaa2f324844e251778a7a2ef28bac3ef1be241ec60a5065889641928b9cc9d179d45c6345911ca2df22dc078516d81da399a8b5cbd30e3a2f32817c6e90dca06f40f985f7205d45a62258fe2a2cf06143565165809e158a44dc1f3113623aa8b1c4f9216d458614083c8a09b010c01e904d1555176e27a85db0a99457e40c8a1d181239328aec233072937c61b484551be143c61b490f0a2b730ac3af4c0b84e2302a8acc45122af07c425751558a0e159a8a9cad90036007c00e89baa20308fc3d88c58a173206c51389af144a33e450f8cb717f222848808c15124a003400887ab0b4a169c1a686ef0c76422485c51519a1e3c128a7c1b102fd45362ca899500e22a2c0094de19bc23c128a5c04f02b5452629e8564a28f0c7418982a2a28b17b429c8564a28707240df815aa28307343648bf898db31b41c9513f8d1e20b289ec01d132d44ee00e89c283ef07dc52d513990362b1a89bca39226b26bc37451338f4a31645fa8836a263030c3148658a25f1d8c21f512d8cea1a3c58c512b8e4623c2894c02d0056000c0ac5127954e2abc8278a92a24b14943a75123826205ea890c56715cd447e49b8d4502b144762928644a2373d4483d91198466303a88bc6290196196288ac51f0c89444e31180e50c69444661588eea21f1c6c75d48318ede20c2886c5cf0ca9442e299875ea1fb228487e8bf8a213143460b510781d20572882c1f11619440e2858562a20322845fc90ff21f2371287fc0e901c243f644a850110dd43ee390871f10dd43e6310862310dd43de49b8cd3126a309487150f581da039444a889910da22441358053054143ce294874ca1e3112c1d850ef8d2e433a876c92f18123082875ccbb1ccd39265078e48a1d31a0c82a50e78e36316a872c0b1016a0a92871c50b0c66203462d50e1862a0c7c14e44e989d2253286fc62301ca3712280c6210a0218ca86ec63321b713e43a64ee595ba2b447728af0a0b329745288a690d2e416286ccbb7207e2c7a86bc3691eb54356285873ca1a71c745db50d1884a103458750cf8ed220a2866ca71207e2942865c67f0b1543263f287e3067a403a1d8c0eb1fc60ec41c950c78c3a1962862c44b03d212ba861c61d11e143061b48455217f03b41c950bd803e006c02450bb809e0a8a85cc151054542de0278566a16b1e9c2fb87e2a16709046368f50a163090439e50af8e4e2fea856c4f90c6d42ae1f8907b86d241ea854c3950c632034318873aa14f309439d50a5997a18ea851c9a70c6532fe0758cbf1bad4286310862310d940fe341903ea13f03ac585509d87762ca284dc62d10e5426680e8818a12f19d4414509584823b3e6a98ccf0e763b3c1ca509381b61922848c677211f04c4334508d8e52422e315894ca11309bc1358bfaa10f19dc32250858be61b92841c74b0e8e0c1c13050819b52184a83fc40b20fb04c41e5507b88a641e611e8390a0ef25e44b75075868e28ca839c62d0c5606245fd5071868e1faa837cb83081a2d72836cbd10bf22e72835c94f137e306422050699e16) (ReplayFast.packedGroup 6 0xd9c22b90cd0e021b4c9858a71136e39ac95f8a148e03005400c801725be26ec4fe8a751eae29b49838a51084a13640f091ba83271c745f9413f827e297400c8017002a27f400b80150032064c4dd92b114ea1c041ed83d9150a4c2c5284701a56229d49848853092e12640568a6108f6005c00a8019032626ec1b3807900fa29f42cd930f13861c0452882092626006400b80150e2a18246db80268e030d9c380930714d91c0601c80350c963d943388a710e02189408b85e7077614cc95e8942a60f187c983530f802a006400b8a61261626dc9878079007200d403e8649105a1afc2608712a61f19ec3438a7114da1894983530b884a315a958d309002e005400c819313764c2c866c3d307b60f641eb8a8514a2433452a882b209e3fa45368a790c3a4ac2985c6e12612214c530847b002e005400c819313760d9c6f08a8514fa3d5c536861f08ae292c5218029249203ac52890cd084a1b0c416906b0d2e30e46e88a68a613005c00a8019032626ec42c930593fa270c9878819143e343c97fcf051325210608e8658896f1e4441f4193806a00dc1d183a5032612dc42947e79d0e39f2235c87d12a611aa0c9c035006e0e8c26483a4827f4bfc3f3849914ba01e400c8017002a210442589fd14c2064c1b793051eae29b409f864f02d62a1486692df13760f64983c0eb24914b7e01a8037261105ae01a8037261e206c6f08a1f14b2343c74d83a4827f005400b801914da29d452e8035006629c4361816b260e077c086813f0cb205fc48d83d3084a289c96f5307806a006400b8015006e07f44db92a914b20e8c26383a482d729c400a8017003229b452e8035006e05ac0fe89b70d364aa4985416b80f601e400a81df027e05ac7b5847909b14c1603c80150326212c42087e7093202a452e807d0402077c982813f260e4c4e35f93118d123d92983c7150e261a4c0b586150ff21372982ca6106de005400c801714fa27f4425884100f200e403e8037260a29b435f87150e2619e453486150fe61d343918a790f36309a97fc019002e0054312861f25fe285a982c6711ec91f9e52e87e726094c0e2248880a60309c41f28d239a4620623f3c019002a005c53e87d5004e0ccc05587c300f600e403e803710961efc3a68a790fce4c0c30f855325ff28549808f648fcf29841b78015002e00643f392ff13854c1603d803900fa00dc05687d3260e4c12987c3d307b64c367b58a58a6172964984c41907454c1e3df874ca60b02b453e8017050e006400a87d3004e178c2f287c314ba29e49828a8526061f9e42c87930e4600cc01b8a6106de4bf4478894d24ae295450289e119f6108c3ab8775057a29a419c85570fcd4c160568a7d0032005c00a87d3004e29e452e82870bc617943e1930314c20dbc97f53038032005c00a86250c3e285c50a8667260319c47ab52ff8f261c8c019803711e2283c97e8a05143a29543f2881906720f4c15e52fd8f8a1c8c75e50c58902431297dcfb50fd54be6259819f09594bde2d18e72a5eb4bcc257819d1ccd4bce0d08e66a5e31a0433452ef88ae2202976c5f90ddd4bae13f8491079d4ba66d98836a55b00e401b92aca5cf090c22e8390a5cb18945f9472f9a1e20d465b894d0e5e18ca971c1ed0ddd4b8641a89fca5bf206c4e152d9806600dc96c52dd8482396296dc1e102e94b661af82c6a5af19ec96ac8651ab54b4e47a82449abf1c6c1389019127a25046a98cf9131230ac39b82a30ace1d643c883390bd2357a960c079006a00cc0bf817b025e083a8f2c2411496290c01491e52582316a968c71f0e4221b287bc24121ee0e52967c07b006600dc16182c7064a0d92902c24124094b361a3827124961d62902c50b18b60e544069204a597006400b80150ee23a5c4cb52c98d064b1e213882ca58b0d1c14e52c39dfe280a891c0350066448a960c71f0e42303a54eca9d0725443e3b1910f14f129161a38a44a57f1a1c7b252bd9236380a735c61d01d639ac73e52bb82fe05ec0e8820ea573187475752b784e2265a95ac7231eb1471e8e38ebea5671e9401352b18032005c00a87710eea009c79e8a68a21f006400b80150ee21dbc4cb910f14d14abe2868505181d4ab63c887a50e9a29e2955ca0f145d4aa630e8c1d9cfa30746eb52a7a36212ba952c54d0cdd4a8e0ea820ea5431ec4231883ea53f19c43234e558486395294ec2710e4a0ef408d8872a537107c94cc10307414a5e040807f0f814a5622483a4a527196c948ced70eb94a3e63c8564894b09c408b853d009e380c4da89b919f2233c4a282a302b612941df528d8ede162a945c53f0a822fea944c9e10eb94a1e23e926f07754a1632d9283929a26c2940c61f1bad49fe30e80eb196e18da93ec8f124f728d441b52798c3a03ac65d8636a4ef18442c4527589e6154a939ca3513ae1cda938c62511e149be4a6893ca3ff47fc766526d86ce1c6c7668f5b04e2274c2308c5d18121d641de83b90392255a935c451208549a612e8748a4cf11841f4824124bd499673b92639aa6280a930c46503d612d292fc9d712661ce492ec80f0721496e0ea820aa4b3167c2875257a3fe1cda92acaf5003a006c4e74c0d84763032929c4670f6220da928c72106d62532927c407079149060219240a49b19d43335241982a4902925c9df0fc9492622b92478726))))) (q (q (q (ReplayFast.packedGroup 6 0x297401a8019002e005401b83a3266e294420d92b6a66f04fc7298a64a33329741dc823723322962999cd0912bd4c8e52e83b926464bd4542532394ba0eec086823714b204fc53280350066006400b8015006e0e9422484af03c205dc40f89b7143e051465b8f6514da4c1630f8634a5eb08dc52c8a5d233300d400c8017002a00dc1d1841d256d41e648d8dd0846f006400b8015046e264a69dc34722f5224e22e9078876f11741c883b185da12b211bca5d076e29c411b8a75076229441b3813f14ca0f545258a430032005c00a847d0896466450a92f50d1e1a344e18a69103634ec50f8a25143a28a40f781e9199e262460488891ea20e4c80c83bb095a030c1458fb501e222cc45c88a1112601448a252f5802a006400b919924f33d9450a519994ba04fc532847d076e0ec4528836707aa00d40198019002e005431792f524f24c145428427132e27f47959199021a4cbc6f75305827e29942258a5d08fa0ec452883d5006a00cc40d8d3b143a07846049322a5eb006400b801525ea4c1449e52f5876229441db8a71027e29949998d71150a1a5c5348a5d08fa0d9c1ea8019002e005480c83bb023627f430e844b1496290c0148f05146a28bc51d89a7126623c464a888925ea39cc7a8821f0882141c27e933585d6303a999c019002e005450f93059a1e3c144fe43b78762294452e8019002e00541db868326090ede09f83b114a208dc1db812f00f200d40198177254619a2998c6770c914cb668389fca36b46d402852c18cee3d921dbc13f046e01e410783b114a229741b38a6507aa00d40198019002e00544fe8a6108c24c446f08d07150a28d451d8683126624fc44492c102ee0e442568427021a265c14583b6846f4c4452e813f14ca0f5400a8017003227f41d88a51046e285c99284610cfa00d4019817703c212bc5fbcbf712bd08de00c8017002a27f411b9311827e299452e8019002e005498f4237827e299423082370032005c00a83b114a2193c34a9279084e265c9888a5d06ce0f5401a8033233212bc0f08177264b0434795519988c2006403e803712c2257c4998d0f072230041208791233108de52e8367027e29941ea8019002e00544e1881d143a302488c823722ab120c13b83b8a2330d9c1ea8485023a0eea11bc13f14ca29741ea931114da006400b801513860ec4528932d0d26207450e8d2f14d218745258a43046e2fe429c86cd0ca942fe11e9118846f04fc5328a5d07aa0d9c9888a6d0032005c00a89c3076229449968693103a287c66790bf143a34bc512898914d218745258a43005245544468891114214e432a865b0b8a046c2af850709fa2264437845d046e0e4285fc45f217d455640e8a1f196e006400b8015264a207450f8a25199e26241c9839101ca292c5218029266221bc119823700a24552998c4fd1ce534ee40d8d3b095d455660a92f722a94cbe0f08176a65b0dec09f83b114a2193c93c842b0032005c00a89c305124cb2991d32302ed37be1ea847d1bdd4cb609f8a6514ba0f549888a6d103628a44448a1d1a5e30245128c2b143e333c687861d076229441b38a4b148600d40198019002e00a400a89fd08c20e4c1c880ed01ca4c8c0bb81e1095e12d47008483090a21ac6408bf911423054492834b0f5620fa991ca5d06ce04fc53283d50032005c00a810d07764c7e23e8992a6230ec49888a50a4f300d4019801502f605fc8a0c1d102812fa62828872876304fc5328a5d002a006400b83b1138627f46838d1117d1433648d872311e50ec652e8367027e29941ea8019002e00544fe8e0b07622852705c46101d64c8a1d8ca5d027e29941d884850906005400b801913fa11847058a7507aa3d9496f868b14e229a4990811706ce292c5218029126624fc61c923907220ef491d821510de45045fc853920090ec609f8a65002a005c00c89fd08c2382c53a81f114ba0d9c1ea83b1095e28544b092df127e308c5384e0b94ba4c7c538811706ce04fc53283d50032005c00a89fd08c24334343869114da29a4075861d24f20e4c49789371a5e351470550cd827e299400a8017003227f42308a5d263e29c41b383d5007200d465d90cca6571dc42144cbb81d632ec6ec531f8cf63d9453680eb028629741b3813f14ca0f541bd932707264c7c53c932990ae20b4414876b08514c9e00c8017002a4c9623089fca63f19ec7b28a6d028604fc5328019002e005449a8933184a28d44fe931f10c2300c0135323872624cc990ca351a0d4c7e09f8a6508c229741b383d506f6006400b8015105a20a4214910f0ed61dd40138a791e5229a287bc0eb21ed387e0ac8e1f07793efe138853d1f7d4c761de8c0913894ac634a92b09063218c418531b8ee24b627f7ca790032005c00a8a7d0f363fba98cc96f111a014c075850ea62f03140c651cb88ce472a98ac4211ead4c4e743865aa61f343c7e1cfc31069254e01c80370ece1d3a236c46d10fa254a984ca1525bf19d47b25199a33229e295ec71b1eb14ac62128f56a467006400b80150cf61a543488a71136e29a42859278a19b192450a4f57806a00cc919416b8d2a48ca09fc13f109e05aa380c3db1bc105ae52e8019002e005409f8701138605ac5304e6b928a0ef20b5c015002e00640b589fc8e03005400b801913fa1b0403d807910b24b7c4dd8a6108f2) (ReplayFast.packedGroup 6 0x1d627a1c017002a00647b58d07137538563128e14873b006400b801507a60e7450a934913863dac4dd8f4307da29927a1c019002e00541ce8a152692270c1e98f6b13760fcc52883f114aa01f453c8033006e1c6c40b8a25144e30ac4d793150d1a19dc9a68a6914e20d7c29e8f4305794c5600a8019002e0e7450a934913860f4c7b589bb07e229541f98a51262a29d409f8035006605fc89181e113b229c29a6c07d14f21c6c01980370d1a19dc534877714e214f47a182c2a62b1a2498a534987a604fc00c8017002a3dac4dd9059136e0fbc1f58a5514264c6c01388592456471e96f8a71002e005400c8f650d1629a44fe8a7500fa29e43d286c3238d41663478f64873b0e7451a8c391a7a205c542934920b20f4c9a68a5526a61dd49a58a68a0b34d3c82c5351a6a204fa9a4c017002a00641e9839d146a34f440b8a851ed626ec4db83eb2692284a9a8c6832245416600b801500320f4c7b589bb027e01e401a803314ca0fa49a88a54873b005c00a801907a60e745428f6b1376416453283e907d62954528935526a64d2c9acc77513794d5609f8079006a00cc9a8c49d26a20f1c0ba935502f54d4603d8033006e0af4161877126814d2e03e8a790e3604fc1e583c9021a04c41338a710c3a14f49495059a0b226c41e9839d150a04fc24a83cb021a4d2c9a4c13f07a612541e483cb10b2005c00a80191ed626ec03c89b707de29549a982af09ba074409e8a190419416600b801500320f4c1ce8a851ed626ec9a88a1310b241644db83ef2692295282cc13f07a6005c00c801526a2284c42c8d531ed626ec03e8a790752050c9ac89970482416453e871d18b54d6600b8019002a4d44509885926934d2467d5351802e005400c83d31ed626ec1f48a5526924d429abc50b1ce54d5634a820ea6a70f4c9a8c82b24f3215493c534d87a604fc1e5810d002e005400c8f6b13760fa41f78a1314a24d2e958813114ea29c436190c6a69301f453c8019002a005c6a987710eea009c53493459e5227f21cec817143e0f4c01a8037268a4d24528934b07a6005c00a8019006e00d41ce89bb196e4d3c9a68811070218d29a7c495027d4d3603e8a79027e0f2c098871b14e218744a6534b8892006400b8015107227f29a4c3d3006a006400b8015006e0fcc52c839d268f3a6c4fe52db827e00d4019847b078e4b6c258534594ca0fb49a1c3a314b14d061938364a647126c24e80aca623082c38b52e18506029c09e52c19dae196a95bc33105053a8e4ef87ea80fb3a8c5428039006e01f49918a8080fb1f6401c803700fa1d32956c34708c23e2203ec07b00fa1efa93cc859259d455e687895e9aaf355c5024ea3902e287c6878019002a005c01c80370e9a1e449704a5d8262336a4a9cea30cb518c600c8017002a188e3e289c0885b12546d3431d8f8a1f92148c403074508de18e8311095904fe01a8019002e005401b823714b249e48ab89c3255a2a0409f8a79074a11241488a5512a61e4444089fc85232974138842c842b0dcc311894c827f006400a8017042a26f493c813f14ca4c4452e91571386206c5148889268212b419c92ad150210b413392b7006600dc3b982c0842b49e400c8017002a455c4e1881b143e354c1488631042a14248ccc71b0e6d18c600c8017002a455c4e19341052249e409f8a652622206c5148889095a287c6a982ed18b118862e185fe852349e409f8a652622006400b801522ae270c40d8a2911124d0425682f1042a1ebc4fe42158032005c00a915713864d04216813f14ca49e4988881b1452222425784ad144a262410a8291142910b652e8019002e00548ab89c324f2206c50e8c09262240644c94291949600a43108c15124e00d401b823714b20e8c9569157233204fc532831106960a242168689052207a453a4621a33204fc53281ef03d629d43448a50852300d401b823714b20e8c9569157027e292c5218029112a305445088e9124e0d2c1448291085a050c96081f5228a29c210ac019002e00548ab89c3027e299493c931114ba206c5148889268212bc50e8c09143e32dc6a98a4b148600a4285863b0c66067440886230c4218c444c83b9042a21ca9a0c237252b296401a803725294cfe37785c50bf94ab600c8017002a455c4e189fd24f208dc52c8035006e0e949569302a67b13f4607531f822e431a8abc13f14ca297400c8017002a4c7c00c8015002e08dc52c8035006e0e8c20f89b7074a11248cc9279027e29948ab8a170cf629d44fe81f126774ccc25751578032005400b823714b200d401b83a3083e26dc20e8997233249e409f8a6514ba455c53a86870d2229b4534861d0949455e00c8015002e297411b8a59006a00dc1d1841d132e09c493c841f136e045c1df893f12c20e94224813f22ae299299bce3110a5466600a8019002e29748cc92f586de264a8ccc019002e00548cc8a5d027e4c7c5325199a33249e611b8a5907a63daa8ccc23714b204fc53280350032005c00a8037233224f44a0893f128a354c65b8c2b12c228a440c8a8507460e9420e841f0892265c4db84af095a0cec1a3834103ca07ac54092f5266e29e438d92792673292c52180290eba1d642e78bf9182a143464e823521f218ca99bc039006e4c8e3b1874aa333297400c8017002a0ee499189611a7a46644e1823714b2)) (q (ReplayFast.packedGroup 6 0x1ee5308a6d14ca01f453c871b073a3fbc03d8a589fdf01f453c8019002e00545268369216624bc5078a850c3e4c2203dca6d00f601e401a803708ee0e927b5c1eb01d222ba6d6c44b21ad31d60759327073130d603e8a79149600a42d38505071a2252536c07d14f21c6c056839d027e006400b8015081a100420489c31376265c53692dc94fb04e41e84a6d80fa29e400c8017002a29f43cd89fc8c630da44c9462388d2039c1cc40ad815a0e7403e8a790032005c00a862314da18c44cb8c351386205c50f8ccf1ed6298454a89ba986b006400b8015132e01f453c8f6b137632d43b780271542264a318c0ad0c4618c4542877524f233ea318c07d14f2006400a8017015a04fc24a8623186a009c38d83c904ce205c5128c2b0c621d6261ac77325b129b600c8017002a27f2528c32509b9188e03e8a7914d2188c536850b073a006400b801514a2270c40f8a1f1aa63fbc4fe4a558c3e3c5a311c39d0c46006400b801514a2270c40f8a1f199e02b409f8c75092a3d943388c351ed604fc03c83cb0272083409f83c9002e005400c8a55137530d661a813e98eb02b409f8c7519b7043466d4c75815a31d46d68a750032005c00a8a51138629c41ce881f1eaf28746978e149b5b1a247ab4c758032005c00a8a5113860e74311881f143e333c056813f216231d409e83c703a2005c00a80191ed626ec056839d14ab01f453c807b00f229844fe8479152a13541578a5498eb02b466d813e94a3188c53480ad073a04fc00c8017002a31d45288a1525be41646d690b119b6005c00a92e0a16304fc00a83c9079a124c09e4dad8032005c00a931b238e009a528c07d14f2005c00a80191ed626ec28590e3132e29446d6807d14f2142c00c8017002a4b2c74b90b1004e03b407287a923c9438e03e8a7914ea005c00a80192636009c2fc934500fa29e42858017002a00647b589bb13b6334c642855f0a7a285c9a889b701d618ea63ac07d14f2005c00a80191ed626ec534813f256221944db922b14da142c07590e313b6334c63a50e38032005400b8f6b137604fc432922b14da01f453c850b25964d140134e97848248144078c5a8c47188c74b8a8494a301f453c8017002a00647b589bb1022187487b8a1726a2294274bccb501592a060e884dc8c4702b41ce807d14f200cc00c8017002a00dc40f8a2518562a0452a82c325b2099c013871b0c452a06986839d103e289467c8a1f1aa602b4540807d14f20904534807d14f204fc74b82671e8712541e44e979efa15641504c358cee448a540c07d1d2e29e222ec4ff0e3e1cea1c6ca4300520db41b5886c815b00d401b80ad14d20e349a140ad94ca006400b801521e2270c22e80ad259e265c1ce881f144a3c6c50e8d2f1e8629b461a8a710c3a2a0400c8017002a009c1a3807d14f200e401990e2986b006400b8015004e0d1c03e8a79007200cc61a90e38b0a17a43f68793138130d603e8a79027e14cc2a48c350792099c7be48878bd21612056ca6114ca005c00a80191ed626ec225836921e2270c03e8a791e8629b41ce813f071a26f444390e3102e0f2c1e48a1f199e29341c98a5501d609fc0568a50a1c729845328017002a00647b589bb0896117487889c300fa29e41ce8033006e11ec40d92311452295444482c7067212b261ad323027d221e22e8019002e005487889c31e8629b41ce80390066181c2c285330a9229c430e881b1d0e221a1c6c45d0032005c00a90f113863d0c5368a65073a01f453c8033006e142c40f8a1f1452354c65b888921c6295416182c706721c6c62d8d9701d60e3452892db26952a062998887873a01f453c813f0cb63df4280c10d110d117601a803708ba4d0a056c12d015911761ce8019002e005487889c3103e28944c48cf9143e333c65b8d5300fa29e47a18a6d14ca290c0148c351502117452a877314d2142c38d873718b60bd411d8d9701ca03ac07692ff0b4a14042b3886d111a014297fca4b148600a460a8895111e21b402892338a6e158a22ec07d14f2292c52180290482438c7668c9d0a1a1414887836d06d621b443990f50732117422f8898a1eb01f453c85050a1a09045258a43005203ac98c90f505e20a92887c07d14f209045258a4300520e5444980eb21e9438e03e8a790482438a61ad0f100fa1f643bc87d9073a006400b801521e2270c40f8a2518563d0c536807d027e1ddc61a83c900fa29e438d8019002e005413386238c461d6261ac7d914522224532813f00f600d4019803708f64d0415e83c714c20da42258c35095e29440f08faaa1e3006400b801513fa43c453a8f4314da29941ce8017002a00647b589bb08c201f453c885714c20da49198833221e009c5508c0314aa28d44eb8f2926b143c600b801500323dac4dd807d14f23d0c53686e121e229449a8935f0d2e29c4534850b13fa39cc4d38a3525fd43c600b801500323dac4dd813f1e8629b4532839d01d607c487883cb021a055c4638cb726ba27f2878c47b21e229829afc079006a00cc95d535d9c1620446eb535b8dd24d567738d06a6a7043469b4f438032005400b8f4320b226dc7b589bb14ca4d344fe8a7525be29c400c8017002a4bfc9a7c1f1147226bc4ec534d8d0e4d2642b882c9e87006400a801714ca27f400c8017002a270c1ce881b143e343c7a153158e36) (ReplayFast.packedGroup 6 0x141c27e82f70e9a385c117825d15aa013c150821f043a283a9b3c22f05414d8e9b193658892378c58453638f222c249af8eeea6c3114441b535f95a20f4c1f983fb15b2019c56a535988c612b29a8c5c50ba21f8a9a5c34709694d1e391878ca68b03ac56853438f2239da9a0c3a301aa3362060c0c1131d4ce617884ac85670f4415983ca986f205c61b873aa65b079425753278f361ce2991c6251ba5350e6a18ae4a3cf479c2fe531b933617f26ddc7a51b753cee3ca8f3a9bf31874723488b95fa37e444553199efe280c687893aa4c717e428587e324c61cda986c79b15f94c2606d815ca5ff0f5c7ad52e19aa626c296fc67b0cad4b6e57886d323ed4b664a6893d18454b3e4d88e7ca2bb0dac8ae437990ee0de2965c17f02fa03540a052bf8206191a95ec58924ea162a958c40107414a562288b58a4f30d7c401526d8ee248fe208882aa46b1e4c3c5413f827e0f32919c023021148ae1d1839f036648aa918c3a3073e1d243a581b30b7248ae1848084a3b3317469791d8a40b107420f8058a40319d432251e58b7606dc042509b8c56426a8e3c61f17e5465e30886850e1d463e3388666a2471ebc71741f990c6448c26c81f90109448e431910f86ba135a884d0850dca1ba42f6819f182d43fe56e801d0036007c5044f6f97262e047b78b6ca1eb184443387188e7b00c4017873ca1e308541b88872a1c701c44fb87b292db16544b688d6936f2b4400e801f003626da85ec3672579419e1b383d5077141663e28b509ff72c9c5a08b53168a410c5a14e4d9c9a2dd27fcc345182d313e271918e802b00546274ff5802a48027cdc0152469348600a8d209ef7005485e4f65802a3fea051c0150145028600a80a0808f005402340a5802a0292024c01500913a5e00a8ff88097005402547bd802a1ef266cc0151ef5311600a8c449837005460d4085802a0212661c3d724d930166028fea98eb1f148334c0d9422287a542ca1f1aa6466253cc4f9233129d6346817694e30c041b24a6d86720b02534c50b1e2d29960d684da94c30f6c1b38cd894b3171491f4a4b8a1a14146064a2b8e3626ec3f98a431495173632d85cd0cb11fce62c8a2b0fe5292e8448bf9053a0bc460a4a4384de43843ac49bb847e1fce11a8c0e873b12541c6c409079d0a3e08b815680531dbc01441518faa0a0a09fd2b7079500ce0758032815b1a44418407d82720f2a03dc41100f31dc4419403990ca48aa01bd19718c100d63f987148067142c6618e9680531a4441440198a7a005e31286c30ca9005600a8019002e02b409f802914da299420889c3102e287c6878403006d00a603d8a710032005c00a899714da299403e8a79007200cc01a8a75005218bc30e815100f2270c40b8a1f144a28745138d53131234bc4d7838d136e1a6c0f88c35137a0a3c32a8f9b0dd90a3e03d8a71006a1b0c53a407980f629c4014861d006a29d400c8017002a265c5368a65015a0e7409f8407082626ec4db80eb03e2298446389b1138e366c4de86c3015a00e401986550dda14cc2f48583104e1612014c07d14f2006400b8015132e29b453280ad027e285403c840713763d94120868b14d227f400c8015002e04fc0568413136e101c4dd807d14f2292c5218029246e4c8203cc0150032005c50a803500f629c453689c3102e28746978019002e00544e18a7514ca18943618dd1137a3d943468ea1136d00d65368a650032005c00a8079142a4afc4e18817143e343c01a8037a65a26ea01ac019002e005401a8037268e0e9203cc07d14f2006400b8015132e29b453280ad073a04fc0a8807913ba309449c8a25103e2a142038413137626dc1208c7482a329b453280ad073a04fc00c8017002a241c67c8a25103e2a142038413137626dc0758a6080f301f453c807b14e2189400c8017002a265c5368a650e3602b41ce813f071a26dc03c8241046a296420389c3102e287c5128a1d144e28a465b8c2b1a5e35144448c8121660a3c7be8759260a292c521802901c24a2c19d832105460544259428f80fa29e411a823f1496290c014826f051e2fe445090ff1fe901e600c8015002e0e344db807d14f201ec5388625132e29b4532871b015a0e7409f8a4b148600a464e8c5b0a0a26f482c8a85080e1a444dd807901d617a43088a61004e26c44f08a03068e3204859829d0fd642243aa81110cb5416603e8a790032005c00a8997193a141438d838d136e01ec538862514da29941ce8817143e289450e8cb7185634bc64090e320b2399a871c07b14e201f453c8817143a34bc85986250032005c00a89970e3628946158c81143e32dc5258a430052422486bc0e1260942ce08a90b2839f062424081cea0b303a4150829d028e4164859c6cf218d0e3603e8a790032005c00a899714da299438d80ad073a04fc2098405138626ec40b92dd0482287c64e8c5b199e0e32858c341047e0a7282cc07d14f2292c521802906820cec8848e729feb01f453c861d0c6e141438d8a4b148600a40ac815d022a04440f5908905420a8c11f833b267130d629e850b22c901e603c8039006600642c585831046154c7fa80a926210e3653085a70a0a43d41c6910e94c301f453c82411aa6333c7668c9d07320e5417b845f186901ee5368a6514c201ec225929480f7006400b801500f6265a7f7c04f2465))) (q (q (ReplayFast.packedGroup 6 0x20bc2098add0c8e0d9c9b94df790c6418a6cec09f013a026c78c915311162be46468ae9043e2bd42fc8d9d15ca37ce42c904e9b3b3d046aeca0314f3343c600488b9bee28d44eb8d5d11163674584885516024eac6f9807714f1222e6ae8d9d1612215458093ab1be6222c5688aed24ce107c417935715aa1dd45748dbd8e3636f29abcb091be64b0c6ae8d9d10b22b9442a8b011be63b6473b52679aba3674584885516024eac42c8ae51be6222c568809d0136027c8a98ff91802109c51a926715a936766f98d5d11162b4404e809b013e4ea48a993ad1b3a1dc43b78ad515d23b344ed8cd3275e1a3c3418aed26ae2bc29d7cd5d275a1c6c6ce876f15d22c246f993af1b7a2bb29d7cdf3013e027404d93a922a64eb46ce8d5d0ee22b5476689dd1272090403b888b15a2415c323882d15ba036c1e98d90a75b027c04e809b2752454c5848df31aba01dc4458ad116024eac9d69057209e20b456e864715ca0f4c1b380db08c22a729d6cb09160235749d5809f013a026c9d491531be6222c5688ff907a610942138ae515aa1184600824124be28d29d5cd5d11162b4434786830d2e2bb45788ae90c3a3cf29d4cdf31aba222c5688f190ac22bb4341869715e22ba49d3c61d1b614e9634b877aa74726a46129198a7431a0c0a0539f9b6a2c129cec13111a535766ae8b04a7371124974527b88c2499c93d5399817a02ec03a807308f2137a7e2ccb71aa63f12986c27d0791403e010810a9eaf3d5c40b4e4188fa39026dcc41b0d1a040c7eb488b96124c346dc888a99871e946614e65895e12d4189834a911701dc4454ddb8aa6160a445cb0915fa1e6c396888b0e361cdc27c8e6491172bb44458b010e362c248078855261a36743b78dda9b3b1cb46ce500f960a205c50f8d0f1b9e2bf2445c71b16121e9439b84f91a3a087c57a8a8d015e29245708afd111601dc3e2864515da20d430f8a35146e28bc81e89a71e3627c436393050fca1f8c62080e905da0b5c8074a2d88a228b29cbc021044e33627e2cfc50c654e56012852ea7270d9c1de4e659cca19129c8c50b1b754e3e54680af1492044c0878bfaa71b1c743c98e5a94f329e432249d5902e275450f4a85950a205a032c06507793f661b38fd8a717008c083538985e20bdc25a53878b4a1bba177c2ef06954e161f5935ca7071e6c38e8e190e724e06224822f073d4dfe1138262a6e30fdc40c4dd38f52225232bc2c7058a089c132421f9612374c570845126e22c1410f88811612195c42d937d96024dee3ca8afca6e7036c1c9810315b14dc642b8656843f087c57680bb01720f4c1fc83ed15a22b643448ef09ba74dcc32bc21f15da195c3388af10c4a02fc05d80770e2a1a1c582868515d21b046e952db839219628fbceff136147d623288389fff141c3194ff9817602e4039817f02fa03540854f2d882620ba6a1c33f1ff10ae63d683450fc9087e10f8f2d1ffe0ae430e8857160a205c50f8d0f1a853cb6578867d1e593ffe15c8857160a373630e8f169a870ae442b8b05043e13e46a18f2d1b9a205a796c0bf01762bc403b935e9b9b28746978a1f196e02ec05c8ea71cce196c06d810d02ed350e15c8857160a216c580885f15ca087c5848a8d017602e40578a490cfa1a4c40b8af115d2287c5128a1d0a7a141c27e8cb7185634bc32a865b0c6a04340e580c301b605d41e98d4319021d748448bfd15aa103c56e4d43902e287c65b8a8d015e2924393883926e221b497988948573087c58480bb0172195c96d86950d2618745828ae91a863c5c40b84f90a16287c50e8af9196e343c697863501b614f432d810d02ea3d143a3874d05721dfa6a1cd43043e195c3498ae90d2a2c1496d8b091b9a3c0c05e80bf100e1e4429e861d1b622be43b3874115fa2b5479689b113c2287c6e8875d103a1b0413883f710a62b7424a8ae49e5b32dc6878a110c6a20f406d838508923cb26e6c21f0cae1a4c57492db0a7a1a54582861d017602e43e18f030eae27844f38c2b196e246c512865b103a18d408683d301b605d26a1d2db043e195c3498ae90c3a02fc05e80bb10121f0c781853d13ca1b048fa421f9ffe2b446a1821f160a394c6e6881a843f3ffc32b821f0c3a2b4458480bf017601dc348871515d21b04816861d196e343c31a8633107220d427c850b08921e4457c8747104e3a026a1cfff1a861b048fb53798e5e14426a1ca1d1a5e287c10f861d15a239f432c8add021a343c65b8ad1043e2c246ec8ad911a6350a9bbc10d1a354dd62fd87eca6e7217c572537188c61eb4440510d8ba244329b7c25707493ffe7ff885b16013ffe5688fff10be215c5728e531609346602783f51a313ffe10f861d15a22c240578a49143e289450e8cb71a1e33e469786350c66376441c883501d213e42d38ad905ee1e443d2807115f225dc3a6822f04ba2b5442f885715ca2c141fa83471ffe0a94288814709c6196a96fc4f90e8d087e578821f160a215c96f536d8c66321e41a84f9190d4dae07593699a0e4d966be9304843f2b4410f8af926ca0fe4572885f25b54d9657886d300ee2bc405f80bb0e2219e4574850b103e287c9b1ccb72355087e03b8af1017e02ec10f867926bf1b4c388421f95d22b449b2935f26c62c2430f881b1b8a287c5128a1d01d632dc6878cf915b218cc41c883509f2) (ReplayFast.packedGroup 6 0x37c1ca470191162be43808ddd0e8d329602783f5054927ee1c786988e03222c57c870115e227ec5828763160214f456c8fc7136a30ac9c74ad9843e1b0c57a49fb8e022bc44fd8b01180a2bf24fdc70115e214f44458af90fb21d9c6ee8ad515b22b741f2874d045e207c1388a8d1492289450e8cf918563024697875d0ebe203440787230e4e443487087d1253a27ea56ccddd11162be43b3809d0136027c56c8ca522a6207450f8ccf0e9a08bc5848c6115c132963808af1043e2bd44458af90ece377456c809d0e9a095c14186c3194a34bc6ee853d017e02f48ec865d0f860434403884507a12b6656a888b15f202741e983f107ee2b64572874d04ae3d0e1418f428e03222c57c8ecb16021d8c3b38b0515aa377438083d307e20fec1f28ad915a22b74098939f0e9a089c09f47019d962c046ee888b15f21d8c582876715aa02743808ad90e9a095c141937b273e2b7413893b3021a207450e8c0927730ef41b78ae0a76720745128c2b1e06377405f80bd0eb21d743e18533100e210c337539f826210141e6537b91162be46ee874d045e2c14568804f19c209c456e8ad1009e2c1410f8af500ee155476d8ae503e2205c5138d4502b6057408680db07a2192c350884f0cd13b6e2008f428e033b2c5808ddd11162be43b187670e022b741bd937b160a20745138d4515aa15544458af900ea027c3a68261004a089c2a68edb02620f44427866e9db72bb410f855515a21a84075804f1db54dee03b888b15f201d4039874d0c8a192c130867726e70084083470191162be45808763160a2c243808ae09bbb1e446ee53658f863c0c3ac51c999b24d04010813e9d9737749bd8b089bbb254c58449878d02162a4a9d39f1bba254c4458af9130e3b9458049879d96261c5744ecb9bba254c20c888b15f23a163b48cb49a9f28d48e48a38930f353c10f8af50bf2254c6fa8ad51d0a2bc46ee8419130e2bb430e8a8d015e29244d38c390c6a3ffc06d83a1089220fc51b8a391e3626bc71b87e31d7e1bbc1a18315221a1b2c0ce8c169d0b37744a9821f15ea261c576888b15f22a3405d80b9015e36d45828df508322b547f38ae91d0a20d451a8a3714723cc478d89af1dca2c042fc8e371d7e1bbc3f18343062a1b049a881c117f23b2c0278ad10d0605fa765c21f15ea02bc52485650ace14cc2838c150cce07b47654ee58ec631fa742c98715da036c740d365106937766ee8835146a34f47428835146a23244d38ddd12a6261c576807500e64ecc56e84071d024dcc5784e8195ba101c6fa8ad515ca222c57c821f15ea01d4039864f1fce3b9457481f1009e057423b8e80a767254c5728ddd106a28ec4448df515aa4ecc57893b7843e2bd44458af915c211f49d0915916022b443b186831e8d4ece4a98987043e2bd45768835146a269c61c861d0c6a036c9d983a1083e2b449dac1171c294ece03a807308ed37764a9898715da20d451a8d3d1bba28d44d383d315ca01d40398df515aa0fd41ee8ee526e7399c06d84770741254e4c38aed017602e404e809b013e454c9d983d326e64ed457283d518020fac51a8ad11dca269c61c8ff90d2e18747338ae901b614f44a953b5a6e6027c04e809b22a63bf456e83d727322b529b9c09f013a026c8a9937316094ece5708eef160a027c04e809b22a6261c5768457107a28d44d389330c3e0da422b839301ca318411790c111162be454680af149218cc27c874b0ed21dac5748ad51ffe13f488d53b188ae2a729d7c0eb07b20e4a9d0c45114893a9e039810b017602e404d8ea6a73337d442c842327313a9e7fc93a102e9261e4458af91b6a2c1403b8ea7130e3d7c5788c8d15d214f404f809d013637d48a9821f15ea2b849d88afc9d4f087c57a888b15f236d45828c8d15d2261c9d7809f013a026c6fa91530ed601dc03981071d4e2bc45708afd0a7a4ec631286c306d24ad29d7c88b15f24eb63b58e7e9beb222c57c876b017a02e46fa53ab82064ea620d83a2a6e7205c50f8d0f26e54e3e7f58afca6e74d5c5704ea79d4e210c84b4df584ba37d29abc457106d3cce12e8415073d3a9e7af80d5189539fe3478d9d884e20ba4c3d39f15aa3a9c33a8af1043e2bd44458af9191a2ba46ce8ad1009e14f473f8b010bf2261c9b94e7f91162be46468ae90cea2bc429e8d9d15a202fc05e809d0136027c3b18e7f15ca218c897882b10122b741e984190f8609c408b91530ebe0d9c78cce6b13d139fe4458af90ec63234574853d1b3a2b44027821f15ea02fc05e81f107ea215441588090f863c0c3ab89e113ce343c6a28c011e3239fc56c4ea791162be456a93571d4e3ccc5804ea7843e2bd44458af9191a2ba46ce8ad1009e01dc2fc93731e6242dc2b284f91d4e48045785373940a087c9d48af4a6af2b546ce8ad111162be46468ae9043e2bd404e809b013e0f4c9b9876316024d5c5728419081a454c56e938f140a4ea67bf8afca71f09c41b3821f15ea17e40278909127e3cc415182a1077a42dc2b2833d0466138c29d938ea6af087c57a85f926ad4dce10f8af511162be46468ae915aa36745688f47160217e49338ae526af07c47a08a0b135e1bba933c85910513c6603b815d02b6036c08b8f5f15e1367603b888b15f2027404d809f1e321a3c8a98d9d16021d8c6fb8ae5180211841f48a351266)) (q (ReplayFast.packedGroup 6 0x1c0425080af01822ba44458af9017e1da43b68765160a2b5480e8b01068e20645128f1b19f23b740398add04e20a74117874d09f214942bd842a80e7087c57a870111162be40608ae9017e1da4582876516021db456a8347013e027404d80af22a6128480e8819145222240398ad11466118458440738e02222c57c80c115d202fc3b48b050eca2c043b68ad5068e02bc250901d1032289478d8edd00ea01cc5768525017a1d34012826080e7222c57c80c115d202fc3b48b050e021d94580876d15aa0d1c04f809d013602bc8a984a1203a20645128f1b1dba287c66780730af61d341178deb15c101ce0398af111162be40608ae9017e1da45828701015e12843b6901d1032287469780bb017201dc06d8177021a2b64863407795e2222c57c80c115d21da45828701015e12843b6901d1d0501ce380888b15f2030457480bf0ed22c143b28b010eda2b541a380af0942407440c8a251e363b7450f80bb017201d4039807702621a04576817701b6042c6cb802109f209843a6442b8e02027c04e809b015e454c56e83d5160a2bb440d8a1f094210ac6cb8ff926890e6646789ac817f2c24380809f013a026c057915311162be44a984610f221d2411780bf15ba21c470340bf92a61e4405f8aed11162be43a4822f07322b4404f809d013602bc8a98701151a379c5824a8d81822ba44458af9131f104c8cf43998e02027c04e809b015e454c23083eb01d60e6465e935c8e032b943808b05013e027404d80af22a6263c5468ad107b23bf456e4a8d931e0f4c4458af901822ba4380919f1609263e04f809d013602bc8a9888b15f203045748701160a3234576876915ca263c206842515ba2b441b380eb1612254c3c887490e8e08bc27c90a51d85263e4c78701160a2a34584809f013a026c057915315ba0d9c4458af901822ba47f38af1191a2bb43b4807512a63a643c889ad0e9224e411782611d8600847538ad0951b2b943808efd1609263e3808b0527322b92380c7011611240e11784f90e9d1c0604f809d013602bc7849152817f0304574888b1af22be205ec0c115d2222c57c80bf0172027c29280770d1a376a057c0af0e022c1405e8ad512060fdc57249038e022c1405780bd15aa0fec56883d311162be44818af115b22a3412b8e2915da263c30e810d180e1962546c701160a02bc05e8ad507ca2b741e9809d1e85263e3808b05015e02f456a83e511a62b7205ec0af07a60304574888b15f202f405c825d0eda0b1a481c701160a02bc0608ae907ca0fec56e8ad10d023ada380c0af07a6222c57c80c115d21da47f38af116123a644d18d2f15b2222c57c80c115d2323457680af07a63f9c578861d1bea1da405f80b9013a19548638533021a162434b8ad114aa39f41418e50815f222c57c80c115d202bc3808ae508323f9c5788b090ed23a644d18d2f191a2bb448190c7021a254c3c8874904ae1d1c30e8df5017e02e404e809f24ea0a0c2c4869715a239f4728490391162be40608ae9015e1c0457284191fce2b6457840af8e022b944458af901822ba405d80b9160a240c3b6876515aa2c0440f8a1f143a343c6048afd00ee2bb4584898f15ba09c40578ad10d02105c0be810d277129261b783bc815f254c3d687ab103e289c4d78a25185602bc8df9301101a1c9470b8dc4815f254c3d6821f15ea2a340578a490f921f2c3ed86e50dde07040f690b895fb240c4458af901822ba43b28b0115e23b643808ae512062c144458af901822ba440f8a1f144a30ac50e8c091a1e1db456a8a8d015e29248df898f15ba09c4980875f101e4a742a083bd07720724452848715c1263e05e80bb0802125478784d492072c144c78af11612240c74c407780ee0304574888b234e2be24c7c88b15f203045748ddd0e8e39e44458af91bba1d2412b80c115d21d1c28c898f24d24d8c56e881d143e2bf4570861f26cb0dbc50853638e022b942008f35826e04fa781c4491d97036c1d0470196121c04582888b15f20304574895310361e4450f8ecb0e8e13e4292936315d93b2e7658add0e022c1440d8a291112222c57c80c115d21db43b28ad516024e845704e9992a61e440608ae911162be43a38e991cf3149457647019d962b744458af901822ba4646876915da3c0c578861d0e02467c5688b0915b239e474c470195e2087c57a841f15a207c44458af901822ba46468aed0ed21c02781c88b15f203045748769017e02e433f858b1d962b7427c8df515aa32345768b0926c6257c9db4ecb96123b2c582881f1e6a287a76ec7911db21f92765c88b15f20304574821f15ea32343b4840715da3f9c8cf8af115a207c4380c7011392269c5848e9991162be44a9879125be39ca52ac02104ae3362380c21f15ea2b6437440c18e0237740608b0510aa2952280c8c91212056c28082a09cbf1184703c3d51db9030640b8a1f1a1e030472f8ae49b9307a47034a5591162be405f80bd1d3103060608859017e02f452a8b0915fa37244a94a558182222c57c87630e033b2c58040c19612254c9be888b15f21c0452a851f1612254c3c88b05151a02fc05e80af013a01d4524885d100e202c3e18f030e861d9c57082e115fa2b543d087a3102e287c5128d0f185647443ab9365237e225429b826710da08b40604a55960a1c0427c8a5515d9476665b8e72a1c3) (q (ReplayFast.packedGroup 6 0x417e38d905ea90f0e7c1d2841b0211521638e8c36a90714f4580548196ba2da45b38f7f16c551fe1b392fca8fb2ff41dc547b8102020c23c547982fe3ee402e547784820fa4150547590ce3e6aa39cca7262951c6243848917f151be12e8415074d51b63c689ed13c151ae0f386e90396056aa34c26f28cf1f3c3ac522990ce48a2580c723160151961a9946389221372a30c4d709b6102c106521da43a192aa2fc5ab09ed517604293f327e9516e05380a90fad51662db93f29b0718446c154578ece4df2a2ac37710e536ce6d98d16a8a70ddc507425184a2310aa28c677257d513e12c83a6a36b07bc0f891b490d321a4429448d839a4d4404c8959091951360819330a0a30614828544b8dba1b6c03a54498f2a4ab2a23cea50f264992a22d15720c9510e027850ea883115c9ab943fa426110aa1ec895287723440c6543988ae3f02a1bc67320b150d613f83d0a867126c24e801e820f19245568106a8634054a17c27f079d1be637c86f50c8950b61a982bca7f3007c2a593f8a85703ac5b78893172550a624e8a7ca84f04e424983d0a84b1c643688614a8470c9c403510783d6441aa10c1370cdd507e249807708021244a0ecd150799506e404880106060d82a0cc8f91131505e2288795282b0d1c7c45413835e082a50bc01f0036007450b541181860492a07c7d315b950362279182a81711c4106533388a24ccc8ac46218ac618842b34365858a0b0c17f836495f3100c57c5409810a149c322540799b2042403f8262a80b0fec0278ce0a8070bfc1b154018d1248d432353ff84ae0e8a9fec05d02f94fee12f922b0e994fe680a866ea7ef0c941b153138c3a4c4c40b53f581fe0e829f9c47108de02129f8c61f1b894fbe7af9201036616e404253a5871e4e942b053ed90c63d8a9f5c413082201629f4c7750d16104441753e7880648aa9f2d3e516260f8458753e587f20f9c5ad53e3963e0fe45c6525b8e32496c38753e18d164f7e3b78f46a7bb3a946478a94a7b707fc24e812d03bd4f6620c934c9bf737ec8c153d7868e47029eac24f073d39365b08e4d16654f4e12b874ca7a31fdc3a453cf80b2160a9e6cdb31f814f2e13e877e8fff1ffc38953c986ce28429e3c58f182d4f1627c864ca7871f145dc53c18e3a38643cd8882a77f2ccc1fb8b86a67314f47ac43b185ee4ce20fcc2f3076101ce03981f8a3cb01cc8f2520580e64812915c073245548c603992309feb01cc7fa4d2180e634827b2c0731ec90076039801c803701cc00d401f80e6007a80ac07320293e060398f808f7b01cc3de4c5180e63142622c07318890166039805880b701cc02d408580e602129dec2f708d54eee1218c5905ee0e42759c40f1d654ee61d1824f008d4ede0d79298802b040c00a53278e3a4c9a9d9c30504c94e861f59238a7330c1c1d2513b80e6007c89d538f80e64e3c36e86db00354e3e03986dd0db6007480a89c2a6fb01cc12e92690e9616e4915537b98ba30247139363901e0ef29aec27116c54d1638987170b66185298bcee1185a0eea983c8611ec50056039929907460054975c30525bb06dc23b528da2ae4d823f8c6670cde1a0409d40358fe200d289ec073003e44f2945c81716d549d6334925981aa04ea7aecf5d1939492629d85ed0ac946068c0865aa46b01cc35a86b7010943de039801d0036007c4c950f1823e03bc76bc8b5117d229e0398525223a1d1c3a58aad0b760c1c04240798846218c03c41838a7a3fac76b865c81c7305443780e30306229a85cc023027942960d6820aa1131e545a850598a92199a570c77315c140be1f38b409ff7127424d91529ff3118c1a284ac9f37082438b4f7b922222527a1cd0f1a2d292e525894c9e1f1ac435581c7262d3c263b9880a86a30d444034efd8932125c8a94135826a028276ec6150e1d3b6627c8dba9d6f09fc6d345db8cfe176a753c67b0ccd3a7e6e78a3713e2310451789211e3628d44eb8a390f361c746dd87390fc61f94282821705d617c4187918317f2244c87c886f1892062c071916708b61b8c4564e9980e61dbc308869110621c3c212842300b24a342c484f31b3d3436285853d1a1939e63b786910b0139561b78e0a9ca32d0c1b78b409c570f547154e298e361e9470bc61d1c174aac41a4cc396fa2de45958adf16b22a8c6614df596f209045954ab995722ca26f3c3d507d22ca26eecb45168611447fd4ddb96fa1e945bc4dad968a2d045868b431b2f0f7c23e91589a2b01cc00d8f9a997b1c6c6dd4c8da0b22d4a626c12b021605fa584c5d30b56185a582c12f0cd12c068888ee095fb07c44d28dd695f309fc1e44211841e08440d6805702f52bd668a8a4c95e301cc00e801f003627f2576c55315d3161c2c485b10a5d2b9602b82c695c3015c1624add866601d256cc1390cd12b565ad80bf161d01d6039807489db20342764ad187de43da449c61f11252a361fb8e9e8d771e7c72a46b98d72020435d4a59a09640ba525c80f21e126ee01789ba92a700bc52544a587ba129244dc0432515224e1b4924891170104844470186d24c1a215c3f125b9087e059889a82ef1c7491a40c187d236b205fc3eb1c1502f61f48892817702dc52c40b988124baa057c4e524b1027e2c385d50b15027679e8b5c813701cc00e801b003e284a03bc073189901d600e8f7a80e7) (ReplayFast.packedGroup 6 0x2ff2affcb391d822d9aafec451282957ee0948046abf303fc1d355f78e4a1d5a1dac53d076a3e32afacb4907b62d7aaf9c36f181557a643f89a12bd157ae0e595eaabe3115c1b48440abdf229494ec727253957b61f883fb161957ae0e0815aabd3158c2b285a30bfd579e0f58c16abcb2cac1f28b58abc70fbc0ac55e19856304aaefcfbd1a0d57763ea8357066d45de8bb8ba2abb71c8c71355d98aa213daaebc7d3100d57563e98852aba714cc77055d197aa3b845ec55cf8e1e133c38855cd882e517289dc01b2275572e30e8e1aab9319f4a3a52a5803e345495255c788ce20e2ae2c6450c96040c34f55c3914224941a655c184660dac13588daab7f106454455bd972211845aa55bb9ef24502adccb33176e2d84adbc271294956d65d385f9172956ce598827116bd56c6a52875f0a7a2e72a94d529170156be391875cab5b012c023866cab5730b47b955a996762f645e58b7d16a62c8412083ef006d569e5b88b2f16ba3dcc5c143518faa0d42568cad116ad569673b8b3e95a32e8c5d88b3f179e2b4459254d5a9aa2e32ad1c35709b5568620183a0ab3f0d7c20484d48fff1ffc388559d87ca2d7a6ffcb5f1bfe2c5aa90d52116f1566e5a4824116612f8e5f183e107ca2cb2accc5d70bca201aacbcb5317722eb45b492a9164156561b08806aa471f5442e9522ab270f5c027811700c9220e3ca88831f815496a928b3e98fb219c63e559188c23f02ac7d55716c14d2e5e88b8d26962ce2ac6cb8b0f362e320b9c16d02e64ffaac5c7c51ced392e7258ff0ab131f14a0a555daaba2daaac3cef9127556165c68b6720862ce2661ccc3168546768ce8d1683072dc40c18b7c9f7f3efc5a95583973a2f94597418396ea2c445ac818316f532b638d8241195a2932ac0c3471de553a6a748b929ee709c47b94c8993123222abfc8392abf53c4aaf8b42aafb20e441a8f770f2a55ee5be8d17171d55e683e91c8aaef1a2495f55758cd255ce2f0854caae31e543f25089a1122d4aab4cb7b16e255a45be556f8dfa136aab6c10128010e360238049071955ae201839eaad33fac5ba5567a5fa2c2aab2cb2116d2522470142f18fd60bc43f15563962e2cc483a8b84aac3111c221831905b9557e2308b6eaabb2d745b48b67180a2d82650cca114ad06960d481a4aab7110c223847d090e122416c8a63154e2feaaaccb7516c22e1c23e8e4caaaf37445ae55558a7a1c8caa9c36f1eb155465d28dd11729553ea528bd4aa9b304c5e04a6583662992aa5c0eb1ac955265bf8b3d17ae2e449358b6aaa8f50641225545971e11f45b4553baa762d7aa5ad4b5166d550e1b78b6aaa830dbc4a6553f8236226aa9ec0d5008d54ee23e8b84aa7310541d1553787b60fcc5874a7594ea05ec210820eaa6b2df47828b52aa6709641cf553184a608b417d83a4aa5f115c223552d8cd6035474b552b977a37445d1552988fa2db2728cd951ca1549e1e583c9008e0a0468a51419a2a0f2a547c17f151e45040bd552584822d5aa91c357100d457e5c08bdb167e2db45c983e508fa457aa90c47d1715547ea7788391b9e3ddaa8ecdad1699546e20c83a0865b0cb4193830aaa332d941ed8b4ea1a7434c5da5517977a2d5c5b68fd9164954565b3879516d1544e3ca87c5255954466ee8b56aa1f2dfc7828b5498170f94605550d972a2e9c75f8bacaa132e5c5d98bb726322ee2a6bd50929ae20d2a85cbb10c3a2ef2a84cf052a0f2d4c49d8b50aa0b0e941cf8405021153e60da94f8aa072dd408b8b10aa032f545d18bbd1fd62f62a7fd3f328dd53f608b9316a9f74fcc1cf44c38982130c38b54f9836e0e927cdc85f1f3553de1b792fca9eb10141d141d783b2075c06c80a0a9d3112ca7454f3a4261102a78c45708a22d128afcb8116da2f6c8af8b3ea9df2de468b8b8aa9db4fcc1d35423866a508aa75d3f3074153a65c08b6d17262f648218b3ea9cf0dbc92b54e596ca0f9c58e524b868e1f143ca924aa8732dfc5e98bdb17ae50e45aa54e38f0a1102a20c3692881536e5e994db17b553865e194df97822d8c5f28b34a9bb4fcc1d254db97422f1498c8bd6a9b34d041e65129a252293aa6bcb7b0f2a2df2a6acb8717063fac5c74eb186d23ac2a69cb53168e2d3498c8b50a9a302ac24f4df59bea2d0aa67c401151153364318c9ea997007c00d8e96a99319a4a63c6671a2a04dc2a5804aa98b106c1d054c38036009a5f2c27118252f765ee8b6b07aa2e425eecbdd17c953065c283e116bd38365e78bd51c1a2f62a5fcabd106d52f65c08b571726293459f45798af216c429854bb8102020c23b452d8ad613cc29654b9971611845a754b797462f545de8bd9164a060c5b654a996b62d645b38b2908a252a27dfcb3b173e2da45908fbf1771060e08b8182a96b0d1c5c554b3957a2f3c5ea879317b152c69f28818a95f127424d801c9c1f2f3c7078bd899ef0da467b4e0f9c1e2f52a56cb4b16a23fac5a354ab86d2488aa54c3470f8a1e547c454a782f605f40d6810aa94b1c8c3ac54a3975a18745dc54a197b62f645ea8b3f16da527e3e2872326014d769ae8b34a93b4fcca4dc401073d52665ba861d16e515ee2bd856b0ccd525e82f94958e763fc45a882411671524e20b9298a92310749ea548f883a0e7aa46c75f173a14f45db548b9fee2c7aa44c53d173d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184aba0c3932c8e24bab9fc44b2c8e24bc6e0573d985a1d7a266c25d2ad61334163573ba462097416382c306a60a1ab9ccb6d1ee62cfab9bcb631ee62cd2b9ac3f5009e1402b99cb8326322e32b98ce9b2df15cbe12e956aa463095c918572d996e343c4a68e6723aa1c9439380e110d95cae2db8746ae53389c5855727884a20aab92c6952e395c8e12e841d24615c8634a841f10655c7e34a8f2cae3b109c419571bae0e0f7c586571984ba4ea2b8bc855084e20aab8ac41f233d5c4eb238a2eae23109c8cf495d92ba38b2831c8650d2a418a99ad361145e3254228847d287e11040629334ae1f101c4154e2d86de0f7c716570d8a6617a42c0570b8cf620a2b84c61d00670fbc01956df8a7a5b7ab83c3d507b22c4ab82cba916922eb45508b30ae0728ec4448d96ae034aac60156ff86de49bc7b956fd96b23b0459541a9a722203479e40d781ae0e841d194bb03515bee1828084834f26742fe40d781ae069c08456f9902230a661483a0adeb1c6cb7a56f78b7616cc40556f58a165bbab73cb3b16fa2d4c5c7969d07d20da4b7356f396f22cac5a18b6f288e2deab78c40723915bbe9068632addb278466654fd8a7a53f2b6bc3d707de2c3a7d0cfa12dad59a659395fd168958066168c209f3f11f4b0048ff8f4a1c6c1449669146a28dc51789d713c60c4464a873d1a3a58747cf83690476090c47886270c5221cc437891511fe09e43ae8759182614f42e782dd15ce2e0c45284812be13e7e51a89d71a3a08bc51b8f1b13c63cc43d2871b169a2d1c2fc8e370a7a159419c875d009a3e7a32ec6cb0cb953a6a748b80add728bc41e568bad162c92b74c0eb18bd5b9e5dc8bad19762c82b72c4191e715b8e05384932dc30a0c92756df84e25902b6ecb3516c649ac5c454c3803a530ab4dd69b16f54a3e9478756adb754f454455abab563b02a73c50b29cd5b668fe8834adaf2cc4afe8b84acef006cb3b56d586de2d72b69c36f16b55b4649e8f729c3b08bc70e56cf92ba3dca547c103083e1a3c54756419c06045c1f1964113715b3634a9054ab272cc45af95b31692566cac98b168537142c1d0839f01b608bc14d4bf597ea3f92b65d1c9045e4c9ab64c9990bfd5b1e2a681d92d8b008c09d568597022e8c59f8b932d0a2db2b61c2ff060a136a071c36f0e361874477881324ae30ac28685050eae1d647d2854104ee30cc0718bf8ad830f5c5aa56bf86de3c62b5ec11707c60ef2b5dc36916015ae66168be492a703b44a956b78fca30ec50056b5892e126489d543f86de11449b0847d287d430e8618bbaad670cfc3e58ef2ad63097c3a656af96fa2cac73b8b6ead5b2e3c5b48f7316755aae5c68b671ee62ce2b54cbc103e22c7ab53c25d0521534605494d083530c140d48084ad4b2d7c5a08dd7161d5a8e38d8b4ead43026c23e90fead3f0964ab5569d971e112c5a9569b9eee56122efc5e30bbe13dc0524c0596fa2dc45ba8c0516f55a6612e8fc29fe71c8c7f95697a96636d2b4ad141025a0acab49c1d303b205f2b48d4ef106a20e46ed87a508a22e3a959c01b003a4acc4cf54eb882a53aaa51d4a32a822da2b47c49709322bc2b46c35909a94e365ec8bcf271a2f52b45cbb1177a37645ab568984e21c8c5089288ad0f1f5424b8852ad0b14f4b41cf73185a389ab40cb732b6640645af567f9c9a2ccc1f28b609bff56cc6ff567da2a6115c87b52ff86de115c97f567b9ee62daa7e9cfd31999194650e8c09144a30ac50f83e504e20dbc3285679a2922b9ab3bc01d003e267ab38d671173559d63ae83b3141d59ce5268b30ace32ea48d98bb4acdf2dd45b894991ba1127e05480ab0fa6127c429566d966e2e2c7b98b64acd7108426e5669a9e220daaeec4972bb9599e37496629427264c68b8a12accb04ac02356639712345c5bb566180ae108434094a6862330ac78d87cb262a0c443f2565f94b2431a8d7c7cb0fb646bc5fc495381ca254ab2ec7a71c49596e38d8c5912a61cdab2ccb4307e62c42195c32b04560a1ab2bc8110c695956182830105790816349841b01fe08147eb5459870e1ceaa16d44d2c9a5164a49427b84f650b2b29c3db1bf959460d681af0741593e5888b131a2e2c92064c0c901e13ade2488eb6ac9b1a3495f5453a142514c436564b8a6635d2b24c73b191e381ab23c369141d59164d18dd8ac87036c7335641928a0efab1fc93d07714f3e37d8209279d495600f9254a153354c66790a9129958f620a8259057958ee1c38d64ac732dd41b48b4aac6f2ddc1b48b4cac6b02dc05986eea29302dc058914915dd58ce1c38636ac6311ec1af841510ce4fcc26b562f8d762fd49294e258c7618cc0768e24ac5b2d4422b8b7aa90f093ca43562b80a2159ab14c4210412137ab12c0f72751266e4cd96249cc301c460a89a117f217f4730562788020f22b12cbf90bfa07a43755623816602d4259513d803644f2b10c5c30ead587e11a82a4a70f289c4d78a1f1aa607c49c386ef0b464662a93c4010a92151ca0f8aa92a4d587602180410eb94d661a09358ac3714343d78736ac3307bc37756179aa6343c9c1561590ce584e1048d82ac230d9c4a6560f84824c9ab06c10d02b5582e08683ccac13151c02553fb81064feab03d3e7297655aab02c3f707f22c2ab01cbd1178241b43f1560186de3ac471581c30196) (ReplayFast.packedGroup 6 0x2e04a248b42a80f501c544585bb0b62e12c38d651041d558e5d39563175961be431843eb0db26c432a46f18de21bd44145447a88e2f3ac35cbcb16422cec0198b9eb0cf4c9cc335869803e00744e75867a1aa2e72c32cb4f06ce2d92ba2cb8b171a1c74ba25863a966417c41f8e3f30955e16b8d9784b0c3107c62b585f8baa1c5ac2ec53d21795c9643087712e496066c0c8a34b0b72e1c5ad931f162561664db8a172f0e454c87f913d022e03ac1ec804f06ce09c470f5709977a2ec45e78ba316ae2cfcb848b24b0af2e145c38b831a1a2e2ac2ac30704c95f0e21282092f85614e34a92c70ef620a29d7c367275d61461b383d52325613e5de8ba3164a2cfc2528b6cb09b109c7dc541596da2d6c5b494151651612ea599589179561265529534b08f218c206980d3012507603a941cb0130d5c2489808b08b29ec55f8afb182d610e53b8abb15ee305a4e7c04b008e19ba4dec027139e26f498c89c0b0830f647614f998846218c7cc583f850e0b12c06c1310826603483e435586aa60f613f82c4ae6f2ddcb9b8b88accf593c0f89666ae732e04b9c8b92a1cf439c5e7583b8ee260aac1cc80b10020ca41b04ad197622c945688b57179e2cfc5d18811006560de3cd8b50b06b1ef43a358338b12161c2d88616adbb5abc3f185f92dba2f1ac18d6ad16f960be20f8122b05b2ddc5d38b8916362d342258dc0b057109c0915829970a2c5c1ef8b5eb04f1dac20e97b2b04b2efc5e18b9923e62f02c11cb851bfa2d22c10cc6700ee346ac0fc4111f2160765c18f7f1719606e2088f96a88f2f545ab8b9317b2511c59f560dac1a19bac0cc9e31af55bc611796f0b02f0f541ee8b26ae8b2e3cba28b8a9bfb0f546fe581593be2f926b3c1311acd604e2dc8530b02319fcc07c7751051603603b83ccb017011c02483ccb013137426b9807835e08328c9d193107148369068dd6b00b1c6c14d5803a8fe2db2c00c425233d5ffe12e948e97d3269c478863306e60dc45f457fd90aa3db2bfdcb9317aa2db459f87c525995fe68ab8a32afef2e34b54934aab132e2c59b8bcf2b122f22bfac37310e556965c995a517b15fce29e8d358c3a34d27c3c7b71f0d5fae3e297eaafe3020403f87beafdf187474857ed80fe097c62257eb97ca5fa64ef8e76afcf2f9458557e5971e1f145c657e3afbe460abf0c46120e95f7e241833f096557de29f95f69f7714f47dd57dd89f2158abedcb2f131e2ca2becc48311355f5e1b388f094f3118425a8a7912bd28863f28a21096935763d585f71aba1f8abeac1ed0dd15866b0c8c14a4cb499476657d3867e1f92be8c043007e010494957cf8d2e36763ba8d9caf9b0d9c95557cb93c624fc1b3911911e2189c314889b10e61d5c3e488a4af93104c7d357c786ce382abe2c4df064e1362a9fc11d2a7d294620c8865242e507c1e486fb14a24502bd3c71b2f4d5f0e34a92caaf831dac93457bf8ed632babdec69114795eee20e97b98ed64df2643ccb71a1e321c739572d84e218741f181172e5a5ede49e83bcaf6b1db49be57b384ba48c4bd8c2c705860c9414357af84e20f8c08b8ac8af5b0dbc5b157ab9ada2c6abd4c9e32b715e9e1b79338af4b1c9c392871b101a114441c8a351472269c61c89af1ce6339473391b323de431c37280c325ee40cabd1cb2d17ca2d6a7d8c41d1f615e8658e8b652f3f39f47568e2caf3b26c4b98ccb71a1e5cc44a6579b8c3a345c51a8a39134e30e447889af19ca39cc73391ef189e0ddc1ba91a90dd221b40f89799916603babcbcee71d7d5e560f891369f4f1dbc7d35793ad0a2ef2bc8c2832f1f09749a0542f881e50ba7c9c4231f255c763b8971caf1b2e2c6e08b1caf173ab47ec4f7590123dd44015789884a1a5c41852638f8a498abc3c01b003e00744de578587d62c3a82dc4271f2d381e1ea8e07072608ec82d57838f8a2eaabc0c775247d5dfe22583691b822934585577d8ede1a5c7a3577b8b6a185abbcc6270a7e3d62bbbd3930ea6196a68fc35904b62b92481c0eb1a3e240c1cb577593e223babb9c69303fe1c4a7edc6930c223f6abb8c895113221b447c80e507260e5c1f48246aedf03b431a576d8f52090c62c5335805e4cd253ac05714e95a5657c96949e6b008479a51b5816646d2bb5c61f0d614fbe8f293eea8fb0eec08e811b28f94cd61b793349cc3412c7305109a09644223f9c73d0fe543268c390c8aab70dbcaad4a758d1a29d2276c04309d93e0634b8f80899b1004266569588365a52a4bc72d292d286e39e8a1aa79f1bf49e755c3816a570a8dac02b236951e68cf94789d33218c74c537b84e24deababc7272ead4ace00f92b2a8d31c8ca3453b186d24ec2715c3671c5558f61ac963cab831c9cae0552f86d254ba9edc6d927b54fbe18493eea8cb1024a3257698da6477abb3c5bb0f7d39e63088e78a2bb0fc48ae571b89425c6ab43c85d2d0d2f761bd8bdca3cb0c248f25765982a22545fc975710d95d8e1b49761a5563c12572c42115c95d7e05980b509695d76986827d09360d92badc6cb2eb307a437457578f9609cc3ac57558f9608dc3ac57538f922fe2ba8c7cf04ee5292ba7d2ab2afd5d362258e06ae97417c4a645db8cd2176c33748878a66221aba4cba5170a2c5c7168b5eae8f059409f574597122e345c192638f26498aba1c80b1fba)) (q (ReplayFast.packedGroup 6 0x4b40fe973b1b7235ac0128aec9ad72ba4c98842103fa3f5c02b80ff015204bc95e812d2f62096404281d90736182c67f822f1b725cec0868d0525c12ba6c98842100ae2ba47eb99271ad634542a490130a8a178cc92802102520a1c16284d3098a214a6b5d931324e108402b835315ca0b14127827f324204ac2a38665139d2ba6c98842100ae040c07b80ff02be2ba4a9e992b0b0e15142a38d1502820d4cc1e4ae9804a093c9188d6b003a64942a48ae8b25754f428a93f3010a0d64c95568da7e65a340425935b26a64f440b8bdab27b20e451a8c39327264ec3818bbb1c2a2f12c9dcbc31c2a2ee2c9ccbbf1c2a2ed2c98c42102ca64c41d052e1b26e5a5c97058bf8d8662fa970cbd7179a2eec5e28d1d25c23852c9bcbdb17622ef45e38817110f1b0c443406990ba01a2c98c05708420594c9681690d021a343498697021a1124c98822f326e64e41af885d1b122b844a5849900ed64e6c9a881717ae2f6c8998bccb26f0aac3b9842d326a205c5eb8baf17b62dfc5b58bcd1776385e3d28e16b26b287c50e8d0f1a5e20e4c99cbbd1c2a2f1a70bc36f0e36385ac98c165325f10841d1592dad4e1db4b9d592bb2520b1426a83c7050d64a605580a706a60b1403b84d4b24f108402b8fd70b12161c10185b1289f4fcca278084b2430a1c05580a73241649602381413247093c13e82c2b243154c0118140b23f0cec23f91c0a1c30fcc1b690e0910f287c50e8a27196e34bc4d78e73002e1b9427c8886b23b17642f28716b237031c0d08c0eb23310648035917a75a01749dbc105083e1a3c9db817e8aef42043a380ab065215dc40050818e8e3f7440585778aee4202c8ac461068e2fdc256591387d6118465d591196fe4ec45aa590f8a66099c3b0590d837e06f41dd590b85b61e3ac6ed8dd175d3e867d08bacb2130f7c59154c3803e530ab1fca112c7d641e50f8c10b20b2c449d78b42b2071e843d188989383007c00d801d1381640659683fb162563fe22590c12ee163f6a788b429d7318741ed8eb9143e28746a98cb7199e34bc9dd916d20561b244208c16acd707f4b3558fb85b21102b82d70516e53e867d08bb0b1f339dc59558adb15a24eac7bc9231d61277e4ef8ec0b1eb2ec45d68703175163ce5d88bab1b6e2eb2c11d82316bd29b61338a6d09654bc609792f0b0d3006cc3454a38e361c0ca5158e78f96639a813c36f204d63c65728227050d63be07b96a6a8671274a19801b301563b613394a4b1d709743a758e9abee2ff2364c5410d911e661a287990fc9639e13b9314b1cb40ac6608e22b1c708bc14e46c98d9245fac70cb7b08fa2d9aa90d52116c96366c6c8b8cb1bf07c458a58dd9742142c5e64bff974e2ffc5df58d580466352c6dcb7716c611f45c458d9970647cc5c558d796b634ec5ae58d58a8e1fc29b2cd0f1a2e2e349b28b5ab1a72ddc5e0936516c56346622825b01092106365884097c30f845f058cf86de5d2ac66c44d182962fe30e88171dbe287c5128a1d144e3c5c65b8c2b1a5e26bc62798a51cce431c8bf8e7d22621ba408e8541033a087cc5f9757206562fe08d85410a7e04745fe8817144a30ac50f8cb70c3a1c6c81598bf31971f2c98a58c9807e3d52a9fc61d143e28744a68d2f0e4e45fca9f90c6b18f135c26e93f3061206bc23c58c5af4a5e6ac61c7232f3563066b68b2291c34e241a08e0111c162fe29f811d02365d9444d87a90472396aadad5b5175962f65d28bad1fd62e52c5dcba7173246cc5d95825b04a2e9ac5ccba71cce2eca691c2c1058e099c1e98d22b16f056c56758b5927a4e4a140c49b05020f421aac40f00ae0d528f8cad723e22b4ac59d66d16f162c63d28b52aa6f2f2c5df8b1d166e52d45198b8a9c132ddc5888e0916dd4e668f293989e7f1e9438d8f3ea97f35ec5e74bdf9df235d25eecbdd17be2d52a1ac49b286940bea9b902f16193f862108fe0987b1e2c61e94beb15f278c5f258ad8f2a28dc4f88ff2b1572f645a9845716f962a60f39182b14f27b49a3456d8ada0b02c52c5a30dc9628e5ea871d179d62863bc80590b09627e3e28bca8993132426792ca9aef2e8c5de8d77179d5de63929778b13b0f441338d74b13747348ab8ff88cbb0dbc391853d08ae20f451a89d71872278c4788ccd0eba189c31487cd18661974c4d52098d1248227c6c53d022e380c91d8f8d101a204431487c90eba308c2428bfcb1374c9c76a823b0f9e1f345fd560d8a66156cb064fd586b23f52c4cc35b04b20b1a12ac2550e91625e20d937cb12b326c2b3542f893650bac49cbc717022e4c8b48b5688572f3c5ab842b167d62465ec8bd502ee2f3aa5ecccf1a1e547ca5e8bce948b2e0c5ae8a45165d623e5b18f7117113c9e0fe8f26b11b2f4c5e6879b17b5622e0f784aeb0f32f64c3c8b8eb1135a8c6dd8b4eb10f0fa458558859efe2ce2c41cb83171a17e43e296d8b0a31184c285881a972612ac3fc9d71a395a86242889b2525083e10781ad0362191a87bd6a121ed61f607c8648b0f71a2c682587996422da45e18bb916fa25764ae8d96a58f1a3c96349df93be34eac3bd87310221292c0ccb13170e2e0c596987316b520fec0c883eb01f1a2cc074c838ed2320ac3ad8730a7a203470158738a7a09c41f181171e32389a841cc43210609840418528a8932dbc5be8b2b16f6) (ReplayFast.packedGroup 6 0x76c6c5924c9f57192408380d500463e3662595730cd53c9e347987c9ba71e9c6e94e9d93c630e449f8f8c9d03260c70ecd2f003136e612f80849b5309043d2925e9ad714dc29d8bfa9a83161c2c585d51b52185a664c36713a62774604890f12724e4c1508147072932c64318d4095db138c2a14ae9909250c24e1c57500b926961ed8367238d1bfe96887290f65194e928836b0f6612f6395894c8577104c94d905702061a3c9d5882f05560aec1e484bd0ca605fa1bccbd106f2343c2098d5327062f621bccbd90e5a52cc4d8871d06f60ea431286c314fe2b0c57f86ff167620d47058a35145e275c49087390e6e440435586ad046a167c2729051019e0de237fd7cf00322e7a329d69330e115e62858d53196e43542b9ce1d0c6d04ae0ed86de82530b14161835904c9049e2cb801e809304a434b86810d26049c21080570092036cc968fab03c2194c2b9835f02562b822b9c04901b6108409381290d2e1a4c346868100ae64b47d581e10ca664dc02b84210092036cc9681290d2e1a4c09386811f5607846b58573102e289c4d785788ca71dcc6b58573102e289c4d785790ba727645de45798dd241143618703177115ce6b58bd717b62f345dd87a50d8615be89b88348a5b27f44e184cf933e1c0c013412b8742012406d992f054e049c2108fab03fa04a434086930976133c67384c901560ccc36f885280931084bda804903c204a4340868d0d2e049c469852d06be1dcc095452d8a5a2f6c5d88569902e1bfc982452d8a5a205c50f8cb7260a2ea4a518b728a5b2f5c5d78bcd0f4a3a0213dcd7d106904ae09584c8809304a4340868d0d261a5c093842100ae01242b9856f0a5a64b413d835f11a621747b384c88a8b205c6588d748a5b04a402485690ae61a0434686930d2e108402b80f702da04ac5f385d3049e0e6c0258545003e15e429682c48af30a9c2bc82868ba71a5c340868d0d2614b4572404980920e363b69896809304a432985d3009202ac340868d0d261a5c093838d0a5a234c264480589760e82329c127084203fc1018faa8ba71084bda812700ae10840fe8175014e04a4340868d0d261a5c1c6852d15ca13241cd857989263c9a296c35f04f51326210805731e20b12024c1290d021a3434986970842015c02480f7003664b4a278353071a0b1456e827b0c1a20142dc85848257049c02b842102ea0d4cc94839b15c9012609486810d1a1a4c34b852d00ae108409581290d021a343498697024e012413d825d2e762b9405c950509724502024c42100ae6264042842100ae0d7c3068ae10b0a14540244129824e108402b817b1b0a174c7f080db020603dc0f081fd0252132409585790ca6269495e8587306616c4c4c80848ca7049c02b842102f603dc0948fe103fa1324095857903c2040c06d8d850ca626963ba852c8ca7049c7f08057084205ec07b8d850ba6040c09484c903fa04ac2bc804b003e02e40f080db257a5ec4b9d8259010a183465a827a8af319b42a395ac899304a40938cc90156049c7f081fd0842015c2bc8775303e3ebc26484d3292260fa2bcc1271fc2078402b842102f603dc08180db1b0a14b42bc989704f515e6210805706be181c1628ae50b12089c2a280488a5b1db41c6c77304f72bb46b5827b102e287c50e8e9d196e34bc9828ba50ca6005a13dcbaf17764c1436189a48253049c7f081e100ae36143608129202617842eb876d0ee61dd42c184f91ad63a7440b8bd717b632f45e64129824e3f840fe8057084205ec07b8d850dbe04acb048057024e3f840fe8d85025104ae127827b003904a633586de824f04a4c988ae9024e1db4a16812f02561dcc21080570f7615e4023838d049e14b413d8d150db6199a2bcd9310ba6049c098942d15d21db402b80250a8e15e42c1851527e6021412c963d065a0a1a2e9c42101fe080c7eb45798af213dc2d585d30b3104a6093812f025664c4210805702520e342a3858328be36e2970d54d17853d5e5eb8c1317a536e6c9884211b723f5c101944e9b73108407f815f2d190e36023824f04f634542a485830c0253ea094c127025e04c4095842100ae04a40af8203071a3454a278515008e093c13d438d81564ee40128515050e58f40424129824e50b4574876d0a5a04c4097812b3262108402b8fd701fe5a3428a953d049e09ec68a86db0fe1049e2108127025a36e407f815f02520e34302860b1a2a1244b46438db2622ba409381291f36125436b9694825336e40af80ff01b6049c7ab812915d21dd43b9876d32620434210805725c212542f4930d071a5a54b4685150a8a160a6dccae90eea1dcc3b69931021a10846dc8fd69eaf64c47ab4127b262049c7abc1030c9259342db94ea824f2ba43ba87730eda64c4086842100ae049c9658db983c20824576cd6b15da2eec3618e8f1c292bb640b8a1f143a343c697993932763d5c5de84f58f4a20d2093cae90eda1dccc98842100ae02a409381fd03b63f5c07f8aed0ad615c42a984f51b723e6c35c4db983b25a343dd85bc95db0764b468aed2a7a1454a2f858295db0764b4681db0eea1db43b9802515da36e2970cd6b25c2205c50f8a1d196e34bc9828e1517494b865dd8e151e1639ba6dcc10d290e1124c9a4d6b978a2f0c5e38703177d2bb630585831b3e1c42574d9310842015c57480a9025e))) (q (q (ReplayFast.packedGroup 6 0x30ac48d829d18d60904b3b90cf2f0e14f47138725215d1bfe138812901360f7400e801b003e2bd401389bd142e0d1c312897f12b61bfc48d865b0cb21b3c67589411856304c4e04ceb877a0efc1b983712fb11bfe13883dd121a250c14e83bd077e0864407837309065a82094cf9d24aa04a4b728ceb22a626f450b86ff0ed21dac90b930b2f0e44f487f980b136d1bfe4de96e522a6007400d801f15ea009c0228d15133e420c37f913d19ea090487f97c307ae09c44db8cc91d4a2702841c01f003a006c4cf96e519d626f450b862522a62bd40228d1500ea5e1c3bd853d1b0a108c1ce89b7269a43fc7018a151362142c93f41298252209c4de8a17003a007c00d8f9d24aa1a1c50a861d0d225e1c34a89b715ea009c68a807524ee43fc29e90831c0504a600e801f00363e7492a8687142a1a4434a88651a2a01d49ef89bd003e007400d804500ea33ccc2c8fe9084604a27cec9bd142e1b0ca6597870dc22bd400e801f0036012c0228d151f3a60cc34b868b256626dc50a809b10b233cc8a992a919ea28227cec9bd142e1b0c31294cb2f0e345400f801d00361da44cf871b1f3a1a5c4db92b30136264c67a8d6d21fd4ace00e801f0036532cbc3868b142a1a5c4db89bd142e1b0c3128d1500ea3a44b854f9d803e007400d94cb2f0e1da44cf871b326a2bd44fe801f003a006c4cf80270096011495996d91f3a36eac9ac01d0036007c57a80270f8a2702b85cafd1412319c8a954cb803a006c00f8af5004e26f450b8019210726d46158feb138126f600e801f003627f400f90830cf6007400d8af50cfe26f29efc40d24ef12541e75083803a532a57ad93b2e165e1c9f08af521fe285c00e801f0036012c022970b2f0e49dc841809b24aa285430e93df0d2e64d29efd70b27be5e1ac9dd70b2f0e64c63b798778cfe3d1ab90d13d094b61dc40684a4ae17006c00e801f2e1664c450b86252106026c57a90ff2e4259dc3b18f470d0e1a3c92a9935936e5c8e3618e90ae43006c00e801f2e1664c450b853d0c4a2bd442a90ff0e5a1c6cb908997258e5ff44db91531c060d9c94157218036007400f970b3262285c29e862515ea420c04d90ff008a0a24c3b8e27136e2784547894d0c62454ab85c01f003a006c50a970b133e187c5788db10f362702b85c01d003e006c50a908301362bd487f87630c3e64d48a99723227a2bc44e0872310aa5c2cb9089b730ee517c50b570b8e4644f42aa809b003e007400d897f12b600ecb8587c31d82278465b8d0f042a253431991f5106a0dc4c9cc4fd10e6640ac9ac01d003e006cc9a89fcb26f4b7cb775935803a007c00d8a150c3e64d439189c0b26b420c04d8af521fe61d61b392f5941e28bc683508395ea43fc00e801f0036011403a886319ae4bd463f915306ce61d450b9097142a187c9f697872dea420cb3b5875a5ea31fc8a98af521fe007400f801b00960114c3a978724ee4f84bc49255142a26dc36192a8b0eb4bd463f915315ea43fc03a801f003a006c0228cd7227a218cc059727136d4bd603a801f003a006c0228cd7227a2bd487f82710ede1d8cbc3899f0e364bd450b853d0c4a35d494989e7022e246c4db80192f86495297ac01f003a006c3b1899f0e361dbcbc38af521fe64c450a861f0a164bd4b774cd78ee2335ac05c27107ae0d9c08b98751d5a4e4aa0ec68b19612bd600f801d00362bd4206980a95eb345403a8c6722a6007400f801b01365074c988a17326a2184343926d105244f43b1899f0e36007c00e801b0c62264c3128af4b26b006c00e801f283a64c450b8d1500ea319c8a992550c624f844e097870e4618943619338b26319d474b541d803a007c00d941d142949de3489276a83b345403a8c6722a6026ca0e89b707d6007c00e801b13261c044fe541d88265072c97c93f12c212ca93bc76f24ed1ca63138729129964ae209904910920f2a629c1db18a604f2857c11b18661d7c3ae87cb215d649e0db86beb24b16c42db87149edf3dbc5c0836f16d95c2e7ba970b283564865c18b47162a4dac5d158f19afa341ac66c0e90c6961c620f8ee320fa074cc38528da51a4042c3ec70f0e2e4de60d8820aa1973f9c90290ca93ef10447dc47b38b221f343c546ff90ca1a447c9400f9a1e32dc30f8839106a18cc17b81a10b4e225443e8071117225dc4fb87b3001e03bc1c2987d0dfe2532007c00f018e4de23d9ccb70c3e18cc2d3892d0a1613f43d9987d01de031c062894d0f0e5daac3eccb70c66169c889865310d93eee00780c52ed648842e485949d033a047dd583f868e17e402781f10dde27244e589091e623c6c74985650eaa45eac1ed5152db15e5634793b7289a4afcb9dc5b70d795c2e309808306c15aa603f86bcad2b4ed458e569385ae1102b46c44f31995906b548b8ca9df2e2c58e979529dd58f61139406ac132e245b18b1b1c5a2ddaa03ca8901aa501aad6c9a10c4154165d38bff0c6553ee5d9861d174d539e5da8b61172e434ca73529596b64a545b654eb8c4a187c5d25001a0022db2a51cba30a162f3aa48cb1917663a345c3548796222dd459594992c81517e430970aa89f0e640ae54318ee232ba9dcc6d30e1d4e0e86a8d8b0152496294dc5cf05e148be138853b0f921d7a8a0c7c517a941168229258a26f54cc04250d58cea48bc62550458152) (ReplayFast.packedGroup 6 0x18c649f88f10e3662ca2e4d783175914b65da8b8b2f422de2269c5b90c8911b62858b14873b322c31a42b5880e0e8204dd013306501d61b78e1280972d9c8f98b64807760bc3419871273e04c415a89c30cd9009e8e98c14803f0e541c881a105ee11b200ec04f2bd1006e00e801f003627f404d913b004e44f400e801f0036012c50a8817143a302450f892d1a1e32dc30f897f12b600ec68a8075260a20e441a8f1703420bdc2d38c151326284c269839d21fe09c480c843328e25dac2e486ac80972bc400f801d0036012c50484d3813644ec40b8a1f1a1e345400f801d003620e450988d32cf9012e00f801b003a264c04d913b102e289c4d78a1d1812287c6878027227a012c4bf895b007634541f282712032122424384cf142e335463992a524aa5e1c360883908b24422267c3e5143a30241389019090e12241b78d2f18d657bc32843b5943a302413883e5144a30ac3ac880f077a0ee40e487250ebe46fc6978cf9076a045c08d889b10da47b48a3439d87a60f9493b8a0885e732dc86e4027804e026c89d801f003a006c5788817143e343c509416d8d62168441a412983d63992022c61f197d009e04d913b102e009c0949787143a34bc50f8d0f196e345403a839d21fe133c92a809b003a007c00d804b008a05b44db93b5142e31cc50a92810c3e454c31a841501b62bc4c9688390a5a1124034416d9a2a01d41ce90ff013644ec00f801d003601140248fe1084205d48a986810d1a036c1ed8a171d062852013c1292f0e28746978a251856287c6678d1500ea0e7487f84cf24aa0a2404d913b003e007400d897f008a256c01d81e10fe226dc024842122a618c41ed802701b605b41ca83931d2e08bc1798a170dbe0af400b8e1518d61314269853f023630cc429886b1c61009e00f801d003604a4bc3804922a618c41018a251856345403a839d21fe133c92a809b227625fc4ad803b139e267c53a89bd2cc228543b98a171d72639c01347f1944e26bc50e8d2f21fe495400e801f0036012c9da8a171b261fc24e7ca1d1a5e287c65b8d1500ea0e7487f84cf24aa007400f801b00961db44de89b7041a4ed40408a1729fe454c6399281142926f668a8075073a43fc26792550942026c89d801f003a006c4bf895b00760124264820314ea59841af8a15142e62fc0134129943a34bc50f8ccf196e133c92a809b2276007400f801b0096345400c8a17137a26dc6bf8a150c3e18cc285967730d21b0476f94c306be1d9c09449c184ba54e24deca1d1a5e133c92a8019142e61a43608a27135e28946158a1f1a1e345403a839d21fe007c00e801b12b600ec4e0975115e220d441c86e905ee265e0f39108899f007c00e801b099e285c36989ce8b0b18443b98588899f026c89d801f003a006c4bf804512b600ec68a8075073a43fc3128585004e133c8a9863107b6207450f8a25143a333c4a68c2b181234bc3928727132e1d141179787137a26dc08b8e7d21c2196c91e86cf113526f63498d84932f007c00e801b0b0a133c8a986310c4a026c89d8d1500ea0e7487f83db103a287c4a689970e36267a4cbc585099e454c04d913b1a2a01d41ce90ff07b6007400d801f004e207450f86310c4a253404d913b07b6207450e8d2f181228946158625003e007400d897f008a256c01d80750e4a1d14bc3876d058610844db81172eed1d1663586251ba214f470d86cf215d133e00e801b003e009c3128d1500ea0e7487f809b227625fc022895b007610545788817144a28746158d2f0e8a0b0c63584cf0eda5e1c6e8853d1c361b3c85787252ce9133e578809b2276007400d801f099d1d1604d913b102e287c6a9801d003e006c117825d1a3a267a2c2c6251a2a01d41ce90ff10be026c89d801f003a006c022835f0b0a1dccbc3853d0e8a454c20a82bd132e26dc1f38d611c05265e20a82092c520e6c0ba47458b0a007c00e801b0ece267c38d809b2276189468a8075073a43fc31883db17e516161af86251a2a01d41ce90ff10be026c89d801d003e006c0258045058a0b0420a842122a626dc08b8585126e5e1a2c2c6110b0a202c3a29854926f386c7438c108dff0d7c3b98f8a8253007c00e801b008a01d416282c107a610542048421045e454c87f89b706ce3b0a04dc12901363e7492a89bd142e007c00e801b0dfe1a1c34a8a15136e24dc318991313f924de7ce92550dfe1a44bc38695136e007400f801b0d0e28544de8a170c4a04a404d8d1522a6608487f9721137a285c68a982121fe045c00e801b003e2bd40138045304e267c38d853d0a16380c8c089b1136a354c61591990fb6328a37fcf9d24aa215c094801f003a006c37f8997126e454c20e882c926f007c00e801b008a34541bd8937136e109c96394a6926f007c00e801b0c62026c4de8a1715ea009c1f5882d105210443ba90ff2f0e43dca7e89c08dff26f450b86251f3a495442b81290136007400d801f15ea009c68a80750dfe2824633899322a60da46759677219e5e1c29e8b01138123660c481e509021b3c08a98f711b1227e1b486250316044406f9239113e24da675c36920811bfe00e801b003e2bd401389bd142e04a404d83471f3a495442b83dd0dfe045c4db856122a633ac7b9899299d726f450b811d04e2007400d801f15ea009c42b897f12b600ec4a0894319f2)) (q (ReplayFast.packedGroup 6 0x5096a128712aacf559c58f59579a3218d4486ccd31219655606d96a69917322c79249ab93564a02ca9d71b2e0e2d1299ec76b3056609c20e933cb2a32c7c9408b50ae9b2c3c586974d1621653e36286aab29b2dcc588928116854f1e2c893c6b29723240ad594986d223ca948c53d25223742ca3d87316955f86b7a8b46959b0f2c1e497e1159952be09e83332fc150cea579432b28b11f475559438d2a1582ca0c61f175164fe30f8b30b27b187c58b593b8c4a2d82c9ac941185633e449e8d530e3609c4713824128ee156464e592d976a2dd45a58b8719d62ccac7bcb9b168e2dc45978ceb1705639e5d48b7316622d246758b84b0bb2dd4312985cb1bf2ed4312852cb17f187c5a458b3a5022c62c54cb2b06d22c9a06cc0d9014161765a18b7516f22ddc5b886c330b9625e5a58b4d204a2d14bcf8b0cb0d32d64c828b72b0b32d2c59980c1170d04ce24c84da808f04cc0235841883a0e82318ce510c6160ce5b98ba516be3e3c6b6580986660c944014577a10215dc3a44edda68a02040d88edca1bb082443384dea03b029cc044f878eca3e1a629c5bb060e1ef43e046fb892a0f2437d96e110a61f4c56e82830402089c26e949d23921fe435a87148df7125446983572d0e518c8b084d70da61bf437d81af0dee548c62987bd21ba4d02455c357092e13720bac175164e0fcc58583db07da407480d83d316561254455907d166522ae59a8b3f0c4a1b0c8dd8f05146a28bc61c89211c2a22ac35658219362414e8298e14b00b2ce43cd8b3682eb2c9c80e83d320360fcc42f8b0b041205d424a84dd27fb136424a830127ee0f220bacb0b0412518c0ba93fd0d1248d41ae84df09ba4794249801b0c12566438b53fd961608240ba93fd2fb3020c03f86bea7fb125426c81b708f105d610494632fb2006c249812d09b20f3c9fe86930d1201740ba81b302165f860108282a7fb082487a93fcafb3082430486d70e29518e1ab94628717283c4e989a318b60e2c31b57c384121a4c38c57b78e4e253410e875c88db11b458b540d88fe1204226940ca54f07c41ef92a6abf3106cafc57b38dd262a437257a185b24142bc6c6c32571453e07f914e8137026c333578796ee2dbc5888b2b16e22b04c1f5585ab0a2deabc1d8df17055dfe3b58e689593045c9da83e304e22b22bbbc27119f230ac1518ec106721f0c7ba86db093d15de2bb82ff06c12396137833b11c95cd607d80a0adc31b5cb7057218bca1b7a2bec76b2f663ee43a5857d00b55c2e0d6836389b2137c1938362adc71b0cbcf52a7a54e3c92b70c6d900355a863438c64acfb1a2c453567782b6057406180f2acc31a1433c94eaac43074c0e883d0abdf1f24b1087e2804f258451a8ff923ea009aa7ec86f0a063052a6fcc2d1d813d6e22b8f5a9d570dbc75554cb86de2e02a61c6250c3e2ef484b8bb0875b34741d692c4a82704040db8646a8131a3c20f810302f54f7e8348018a6f30dbcb7a52c197962e6c58e8bc916ca14f47f5811725813c0e4e489c7134e343c9828f031071129e2fc8483067e09dc3e5917b140a280c505893f1a1e5cc44d78839101e1bbc25383b8a6b7142c31989a7146a107441c844930094cf67ca805aa6232e7c73a8bca92db5d6c372818d0b8225b2959cb87168a2d6c9548b12983b2d345d98c1d16354a965ca8ba71d5f2e94a758eaea4ff2d4c5868b4d168a3c945a352779b62368a92ac3673081485e61c89a7242b53ac9829550a3e707c4b9a8a34a3db101c09f80a703b25b828abc2891212455c41386830cea2c6c02791ed17120fd468c8e93045e47249ae51ed8512278c3ec94df23031a0c413867514aa20848e496e304be45c424a924f27ee13728b8d6510419455e2aa828900ba2424b728b8922ae2d8cc388c69080e2c6c02783f51d26099c42283c8a2af0a2449f83a92e6d454e30f93050c663ffc07480e1267944f690a8834a1171c94845513b8932125c00d4c05980a2dfa25dc4bb28252fbe2958bef014144de91a9408a1ff1d243a3825f0a4e021287bc1050d6e191a86ec30704c51fa650387e88e7b1cf453b4e4f9c9e4c12708c1db259507765b483e71641028e0ee8e108143028405140a5882a401c9f9913681470294051801aa19f08243498fe0a15f10943418832a107216421f5041977a2c645a58b331a0e455cbf04f9d97722d4c5908bc317b21b0c0f8935a8adf32d45c781f1296615bc5ec4f8b977e2f3c82394ee9d872dd41b78b609d73101483e4eb3a772335436986b702724c4274bc6450c8e148408280849d0f206450f8e6d9a1e55f2718c85b0da6214a709c85b0ce21b4c3338e6d10a5161634980570b09041e2a68d8b0046041a68ac6111a29364eb28820a9b0b4de43874d158da634549dc8717014e4de268ac6110cf21b4c24f8cbf8cd21c5c0e8801a99230434bdb4c33893e362a57ac10d19a929d630f8e0a942f4afc32485b7036e1af250ac767312d005695f944d0b6e0052509c10d0cd128264908a2e8423015c84781311d66075410847878f0e1aaa4fec6dd0db6006a4e7c03f00824e4c54f49c3884232424dec76b1969244e489886f031655824dbc5f92db1267e3128cec8e0f1da45208525190648142c5870722e1264e59c841116cd25fe3ee84b492b7127400d47f186f6112c1c887f12efe566a3f8d78d1751) (q (ReplayFast.packedGroup 6 0x38e24c5c61f0b463c5a080c1010d6e262acd8c6cf023a431acd7cbc70d862ef2cd6c03b1f39664631286c32aae30e44e48e71332166ae3129722b35300ec59059a781b64c12cd2d2ad1651668e30f8b84a02b405433359a1978e2e4c0f88b24b33f216464f599d946a2424749599b9c7239dc5c14f9d9f3a2e3accccb35255a2e22ccbc7692cf9664eaaf883ab09f613c5c9599197322c545ae972317055bee4db8b96aaaf555c32c8dd1022e2c52b6fd4031771589623e933295832b045898b2d07c62d6aabdcbd917862df45908b8f2a8a4ccaa01d40316c1529e5bb8b6317122c6cbcf8bb2a8072ef45ba8b3324d62e1a6e3cbbd174a371c41a422d84ae08b29adcb8716262cb45ad96df17054a8e5d88b73162e2e149998ba6a1d7268c4d38c09146a20d4b9c432789be0c9c26c4bed95524c340504beb9aae461a388d2312e6a0e822efc6690cde19e42a644cb84121a4c38840d597d64fcc23783c911a6132c19293f72dc24c341538853324a516c56e85df01aa0e8a5f5c3c909ae0c941cf82a728051c2e2dd84d909ae06c41818084864f0c9ca0146f987ca289450e83b518563024697937b1c4e0474406880f253a44347e588a480771be401d8b9f0e161a545e18683177214f400b89b10286661a385d0eb00762e7c5f589b117da2ee429e80170e152fb6875982f16a6048cc158413084a2da41b38bec97d732dc37c8bad17b2187c0a18aff158629fc5f550eb8df22eb45ec861f00762e7c0a18aff158629fc9ad8bb921d64a8c7aac80f0a7a187c4d889e1236631ac32d8ca30eba1b3c06683b3063e3d52875c6f9175a00ec5cf935b17722f6430f8aff158629fcb7a8bcb0ed62ceca5398612616215c62b8b53171e0f4c23090eb01da55ec49e962520aa2da2b12c3a9306155ee230861f2dea32dc667894d21163ffc05e87272ee1529e37c803b173e4d6c5dc8143178655ec00c535b8df22eb401d8b9f294e2da45ec861f2c4a1dac5e596f506ce4d6c5a95625a94e2da49218bed06de2df25f6ca7f15862bfc01d8b9f0df22eb45ec8b69171e2cecb128b53083e0f74138805d2df64c145f689a2adf71be45d6814315fe2b0c53f80db001e32440bd562587ba187c23083671a0e4da44388a3501da03944d388f11ffe1c9485f54a788262864c958b8f0df22eb45ec861f00762e7c79a89f717964c4438d850b134e3d3c51a822f1072341c2248e3b16a53cd6098841300ba3cd4c3894a6a54732dc5f5c00f0c691be634792a30df21c2e43a8bc28df34a8c3858b530df22da46f98b8f07aa2fac01d8b9f2c4a00645dc982b167609c45ec9409264158964d88d0f1a0e2f62951cdf3171e2fac27c870b16a64a8c3b58bcb17b211847258bd0a54737cc5f5870b16a61be401d92a317a150265cf893f18724e4c00c810d21aa2ee2951cb3b171e2da45ec8fbd84e20f541b38b9f08c22fbc41c8bb9146a435449f8f27821a4e4a778c6d30ccd2fbe29e86252d112fb6604983097d71a3c32480db17b21c2c5a986f916d237ccc288b8e8e171a3c081864900761be40a0870b0206107c34793ab25322fb412c80a10a36504c042470b8d1e00840118f272c4a4afc12e85b717dd0506081841f00ba4edc0a0870b151e149c94c96fb07451c2e3858ec88283502420f868f1de20744793944d02811be634799910df22fac5a946f9b322415c209868f00763ef45dc8131211e2fc437c8aad0bc2153479c8ae9254601747714fbd88261a3c01d8b9f1e72315c7de8bd8b3231a3c209882f00762e7ccc88bb933261d0c5ec999516a63ce462b8fbd971e2f0c6838fbd0031665608194f4b32700ec3478413105e1deccc88bb9173e2f6479c8c57171e2f0c15d80192bbe2d4acc8c13121a91be637c908eb31f1a3c417598d86ce1c6c1eb9094a3f309c41eb91f8b317089c142403b80761a5cc95c4251e7155eecc389b080775f3c01d4ef787ba3bda1bcc6ad0d5606642728c0e807755ec209898f1796662c5a98c5717860de45dc8131325600eacc5cb3b16fa55ec4c78bcb17b22e3c1f48241006d55eec18893d1a1e55ec5ec5989820219328ffc36723fd3bde23083671ded661e5d68bd915fe2b0c53f9985996e003c982470b883e1a0c95f97950e163bc2438c871072131264b7897712222284436807118921b1c3169166b307040c95d59818cea60ec7d5997f8cea50c2c2ac53324990996c2a826501065d0acbed953161e2d041f58b5aaf0b2d8c3618b609deb300423097851de952665888b43293248325f6c41d17d965ee3768f0b1cf965e6be79852b2ef2c9c97e8b50b2e32d141b39970b2eb2e7469d8b38b2e71d8c7a35971965a4bf45c6596f87d2300c2308da9146909463b5825080672cd40198bbe88db375c319846d163965b65928bb132d22e8acb5c0a904021b549a2591d96422d4c3808b7cb1fb659c6c2d91d0bb23612ac0d96703a64d12883cb5331fa2c9cac08b4e983f441c60f88c6b10f65ac5899887161965aecb583ef07d62cb2cb5cb4507ea2c9acb4cb57167e00cc5e75967a68a3b7410559658a9a1754054987ca65720a4995882cb2c749fc5ab98fd1dd165862319152b2bf2e146eb8b12b2bb2f645c98b25178e3c945d1542b970a2c4ca158b44b2b71e544db595996424c6458f5951b2a22eaaa3fcbc317822d3459a947f16c5) (ReplayFast.packedGroup 6 0x275c4d3893313c63c6c444943d2cde2ddcbe7976d08c20dec52f8adf15462c44ca683eb1fc648e49f48b591ca212147e48b0931fe2fe2b37c77510ae1a444198faf301e1044c34543d8e5a2e046ed8b7d180628d44eb919909f228dc78d837b14be2b7c5b88f2916e650f45bb88570d0e4d34c29841116223eac5ac8d3116e950f65c08f7f16f542a611d90a924a14db6104840b09b94c1e3b98f66a4cb17e471c87ed26a20c544504ff5a73e477c13f8ff4a3cf2de45be8289068e479c9328b431702376cc7c8f89140a11244eb8d3d1a3a4dc41178e3b16fd49965be8b7924ca376c5c051e796fa3c763e28b7a9cf319fc4178b432dca2dbc5be8b791a0a2cac5ac827107ba2e046ed83ad143208fc3e58dfb30c25e542bf944c9bf72d641ee834714be2a8c588857b16ee13d451b8a3b0ca73c6c4448f4124c237ea2bdc67f12fa337c36988571d4e15ec2b886490e2e074492c400f94be187c31a8839034218cc41a85a715be0bdc44e89f5112a11d44688aa30d5a1aac06284e506f2063473c81bb0f3624ec3748b7916fa27244e38d3d1e3a2dfc40d8653001e0fe49de4f1d8c5e1d8c78e88552abe5c9cca64f1d8c5e187c319863514be2b7c5c085a116e2142c7ff8b790ec62dec3918f1d2cde60bc63f8b1116de07c437489c9138e278c687892d106a1aac3c188552ffa5c3cb7e4f1d8c3e26c461c8d0f125a27247c18839106a1ab437482f7018a06eca1e45a18dc2187c5c0855516ee1f6452f8adf1e3a268c65b89a71242271c51a8f830d561b9441c88350b42170417b91e69e3b187c5bb86330ede15543ec8f1d260e28bc51c8921135e1aac37298a509ca17047d9c5111f6617f2983cb7925432e0430f936c9e3b2e0430f8b770c664c143178a5f15be670c815850516de25d46e791f52542225446884751cf224b44e3977d2ccd39e630f86ad0d563eec0c680950b2925d65b9861f0fb228d45178a39134e30e449089af260a18cc27c850b0a1a2dc4c9886ad0d5603140cc8e7916ee5d64372818d0b8217f44ba88d69cf34c1c73c8f1d16e964c63b7993116ee1a447a359318d8664c45ba59c396e6187c20c99c1146a269c319850b16e21dbc65a59c19b9e2deaa05c35f10ba125446999bf12960744a054805892a1264338871709863e6c93a8804b37f1254cdec40909ad2fce82f8bf2b37703a46e259b989ea2df2cacd55f1a15084620786810421646e1b680e5072942a64068811215164564be8b7517020ea47a380290d0e1a545b88b7316226454bfe84a5165564565a18e51322563fe87d87390e6e08eca7e58efa6ae484e90995f0b07f19cc453582d8e561e32b49c36f10e621bc45294712d25607634688a6aff7011c09bc13701b15d963448647222a03e2b6fc6150baa1b4433356dd934628bc31a883d176157becd4841d269a20b45e1867517721b0c3128d6ca89f1c6c948544ba89e18d29e5c61f009e28d451c89a7119224244d793050c6651ac06d80e109fa0e8c4459366a59b2f1c2fc8bd8a53b5874bb24379805a0de2931c36931fd47ce3ec96dc9b8f53ac6e34ef586f63bd2691c71b1a45460638d97fa9f431284b6f4c1f81d2307a74ed2d723011fc625087f099930f8c6644d3187be3a7266cc80f25392c2638d95ee955300b4c8d4a198e364b323d9c3e932290946b1b982c831f1c74931413b804a094207ec7230f65028607e80a0826f063c050410b826e028207ac0f5014103e607c80a081ef03dc05040238046042a010c021027504f6010813c8a53656458d410996e617247d040fba1e6295413380fb0da61b7436d944b22e201dc66c83252af20f2c5548059045e198433280a1108631a426e8a190a32161c2c184f70eca2c2207dc26721e603ec66c91c9045e4f2c1e5813900362b741928853021214a442e885b10aa286650c91f32c9e2c4c51a96051a6147ce8f98b3f280a2e8a8f9d1f3166264fc59c8b2d1ca61c8cbc8d731143d47ce1fd94051a162dc42288b8294332e4459e8b7f16462e845ed8bc523e6345a294d0f3079604e429490f32f2260748798a192f2160765918b0b163e2c54590931931dd2866c0e8bd716762e7c50c8859009e2f0cabe8b8f146a07c4280c3f50a016076c0e983f31de536c5bf8bd310be1f143ca95fd172163be50c885916ee2f045629417171160fe59e8a191669607637094db10b255f451a8a371472242478d89af303a3c9459792c587ea4b12bc8cbdb164a2f6459f8ba3143221645e38b9328430fd4c1f4529902a205c50f8a251a1e30ac294885f22e21a8426a8667089214cc41c95d08a53205c5128cf9143e343c294957d1649042607d93cb155243cc52a80a104ce3f9c2a3851909ee16342cc80811f0e04241d084492842205c50f8a251a1e30ac41c943397aa304c5ec542197ae2f6cc568bd2a797127403b4cd984ba09fc9a09433079503ee8798a55015603ec2a494212796336207dc0ab21e62954bc880faa79709741414529aafa2f6459f8b931a322e8a07dd0f3015602a452a93f911a604fc12e839f14aa0284b5380fb297611dc29493faa1e73ae4098939f092a127424d93f900ee512c33499b70d0643cc14198ef014143ce12b93ff24624f2c1cf80ff0f7a52ec87959b78a921a0433659b594222f42cd9c61f0a0e3c5aa12c6b7253e06b4a124d579aae))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac5ac8e099ca225d697e8b7a8ff72dec98c8b808e0f060c4ba8b2b0e0e1fec01c840d225e2ddc5208b7d31f22c447048675333d3826a248b709af31da46bc47fb8ff6215c4ba81830e0e1fec3438c6516fa31a4a1e4c658ec631923fdcb6f0e0e060c70487fb1def1d8c747c8552e1d1fee5be8b770ff625d402e8b7116563bdc5ba979528422c42704c97516de1fec02e870716562d0c1f48e8f16fa0d1c8f38b8116de557c41c8a3b1112382425a81e11dc5479e5be87fb16e2479c5bb4e8f96de1fec5b88b771d1e1a3c33a8b1116ea3c2e0f88cc29d1f65cc0c147fb8e0e25d40c1898f0d16320c292876900b2162c2c385d51bea1fec6bc4df5aef635e2383c97503063a3c5be8f0b265e1c1c6fa868b148214943b492051a811c1e7478b7d12ea2cac9978b6f16b20f74785827103061a1c3838b7102822c4402795699d26241462e8be516f54cbe7858419269a060c785841914822dc46f98b111d1e2df44ba8b2b16ee4cbc33a94499d022dd2997d6e51e1725d45958b5916860f5c7288e8f16fa09c40c18f0b10b2215c5c08b6f2abe0d1c41c887130a228d451d822f01b624fc44491b72726382425a805d021a1a3c9974f0b9e1637cc747897516fa50f65bd87c528913c2e0c18c8316e225d45958b5916860f5c7478b7d04e22c44c058b750cea3eac86a810d16f65ae49c94e8f96b225d459581830ec621549f08f47212e3a3c5b8868f16ea2d0cc058b109d1f060c3b1897516562d6484b8c8316ea2dc40a08b11094a37de63f8b6e951f1a3c6fb497583061dac7858b750cea25d47a38b7c92eb2a3c20e8b431e162dd45c084232abe060c3b5909712ea39442138b1116de0f4c42b8b77107221c451c822f135e46dc7474f0b92ea2a3c2138b1108462dbc5ac81830ed666ac5bb868710e92a3e547885503061dac6808b75151e3c2c42b8b769e171b845be8183148225d44de93ad33212a3e7cb818292eb060c4fb93e90d0e19d45b88b7516ee33245be8e711e1600620c1cb7912ea2a3c0c1841127d24d345b88b7719922df4a1e885916de5c5c5c08b11293313d47738f24a87b33245be93e916e210449a68b77105a19d48f3cb751def18943618c7516f5332642a926c83072a3c4ba8b5903062dbc66488552ffa4f843b89915212e6172664c18316de2a3c4ba8b7916fa5bf45888cc910ae2ddc5c0943d09ea2d0c51c987b135e3a3e7928b709993060c5b78a8f12ea2de46648675287a20b420e8b42999325d4547980f16e2060c5ac96fd16ea540c312853d0cb632c64da8c2b2ad1060e547897510b237cc7cc8423301e3ce49a6867516ee2dd43618182951f25d45bc8b2b151e2ddc3438cb116222e047478b6f00724b546644e8f96f225d45478b7719622e04588934d07a62cac2508b7b2de61e6c5be927b27c22d0c5b8840716b212945ba86d319aa4934086853326f628bca8f4e7984e2540c1de4cb192ea2a3c5bb885716f22cac6f9986120ae2dbc5a18b591dee2e02547cb2b12ea2de46588b6f151e21545c08e790d1e415c2b08b591dee2d0a73cca8f170225d49f08b7119622dbc5958b1107ea07c40278cc316ea19d473c86c10dd22724464815b02ba043406d90d50c9139e6625951f021a37eeca58a3499871b0c7478018951f32c45b786e1165625d45be8a8f23ce2e046618df582825e1a547cdf516222df46588b6f16f22cac4ba91e7170250f45ac84f5198609c41ee8a35083e242473c8e93009a2a3a6facb7d19622dbc5bc8b2b12ea050c1fa91e717022d6427a8ddb04e20eb451a8a37047e30e418893b51bf62dd2658c9751bea2dc43458cb1170137d64ba8df516fa37cc588885916561554740877b212e2dd26facdf3162221645bc8b2b27c22e045b8949916ea19d4ccf8d5b19932dec5ac8b431bea1e6c1388cc91d99526600c89b11a1e6702607c6091b15117638d8d532246117460752398a7a18944c289b10cb631ac08a95e8981f354c66791010c4648e4607534f89f23eaa9a4c6c1189542c65a18f1d9ca248324bad9c516f21c6c5c0897519621a5c33f8f1d0d222dda78ecb7516222e045b98d4f16fa1dbc8418c7f1ca252626a7c6c31a9e13d2658c8591ab6667c7c98cb1198525d65c099c516f22dbc858934916ee25d49a7885516fa376cb488a3714723c6c4d796671a0a3c74b5756678d2e19fc5888b7503e227629a7cb6f105a20ac34b867f0ede2c445ba934f2d214d263489348a16367148588b770d22215c41480290eea5bcc5be50b1b38a2dcc5bc8975083a42c4595497596de2e045a1957f12ea50f2858cb7916de2e04370861f0e36297c56f8aa3083e101c5888b5904e242c44e48a352cce64c4b4856f396de2dec3e28b790f262cacb798a19080e2d62858c3f5134e24245f4902b0c6a42c40748898b38f215cc2959c596f22dcc5c08b710c3e36c43cd8b7ab3871b0c75458f9884a63e463bc76318ed63e65be8df316e6490cc008b752f1a2dc2c34c00f17015c5eb7e87712e2d5bf65c09869146a5bf2c34cc5716ee2e045b789d7134e30e4c348b791bb650f45a197cf23322dc427c80191cea2dd4a268b72b0d31dacb88982b2e4f2dc400c8b74adfb55fc41a969104ba1e443b5874898af109c62b566f901e1d4c1de543d86f62df43968b811bb61184601996f2d6628d451b8a3b1656) (ReplayFast.packedGroup 6 0x2bc442988ab2a461bf40954293a6fe0e9a146cba3177a14f45e794a3053235dc14682931aaa439a14cc9e113ce354c6428c9d0532158a71ac07307a652cc71a8bcf167e2e4c1fb83dd07d262348008b571f4e01745d18e8f10aa432e5d88ec932862ef4cd78ea89c6b01cc1e994b3300a38d45c583f707ba0fa4c46900121623e9c82f805d17363a3c5d4994120c63b24ca18bb5208e5e746e8506390aa52ca71ad80500e60f4ca59879b171a0fdc1ee83e9311a40048588fa700ba2e7471a8bab1d1f040c3479057276e218495d4e358f3652cc42a82539d92650c5db99c3178101ce71a98051d0a0fd4ac68e8f200238d4742980507de42c41fd988d07a652cc431843f299a1dbc82f8495249e346c133810d00e64dfc86591c90f3619d45db9063173901ce041846f00e6094a865ce35300a3a141fd988d29660fbc747900110c610fc3b78b9b07a642c424a8d1b021a493c133905f299a4dfc8e4867520c62ed2858d837169d38d67479001167e2c941fa8b93092a42c2129c863010611bc1ae949d1c6a094c8b8813f0072501a858cb25167e0fd45c994b307f6623443183ef16ae0f4c858846f221d42c67479001167e2c941fd988d07de2d5c68d810d249e099ca5983f51726218cb87876f174631a41e998a326fe4d0433a8bbd20c714f479ac62525253a3e7478b3f07c62c92747d80507c63a1658f879b163939e643393f309b2135c103835d01093826b70885283270dbc1f281929b87217c6e14133840204ca6fbd4751b93548cb704d118dca1ba42d28dc89a071f243ed9619235d336e70a8b748c77142c4068c371baa0904121823b2142223444a85a50c76159c075805098af08641224c55902e34447e649758e36354c687894d0ff734741c1c383106d1c1e10488671385168624281e50965128e19383a6851f101c1e48c6703b242e2130c1d90279060e1138260801f1c1c5b9828f1392269c4e38d0f0306003c3b492a0851f0a3c2d087fb16ee128c5888b6f03e2060c007876914be2a8cb3386e90dde20bc36383d3170225d44d689a7111228d4abf91f51072363423197e316b125d638387fb16ee16845b784a3162207c45b986e90d862dd437785e90306003c3b4861f329a18cc27c90ca8ff7060c00787690d2221d22d0c183001e480c25084a316220a3c3ec8183001e1da43838adf154616841e9840d0832108c5ac8e51329a2cac02c89a304e2317460483bd1cf23084089867f0136255c88545a183063a1400744a38306003c3b484a320c663e45bb44a3801e0a3c3ec81832dfa128cb8a8b4289472cac0078183131e2d64147870716e6187c6ca8974851f003c5be977d0e0e2dcc0c1800f3262187c588828f16ee128c8978b6f15fa16845a144a38306003c3b4987716b21c1c5b98b11051e2ddc0c1800f32621da45ba92a92fde37dc5a1428f801e21840144027a8d248e2007c02716fa003c3fd8b6f16e21c1c5b98183051e2ddcbc68b7509465bf4253c6831e69128e5b9861f16223c94a1089c91656269cca699550c690a3e14784a3094e1124432c8391701129e007828f080e009c5be87fb16de2dc43838b730c3e060c71d83a12ffe08bc06d8b2b32ae618458844a3801e101c0138b7d0ff62dbc5b88707030628d4484885730c25dfc58891c9165608bc68c428f801e1fec5b7870716e6187c5a18b811a0e28d44d38dd71622215cb664027801e1fec5b7870716e6060c3b18b81004e2ddc430945f2e3e5c3c5ba8b11168663c46ec402783061d8c0078e8f16e21c1c5b98b8103061d8c00787fb16de2d0cabf9369146a03ac61c8b110032104c0918b74801f1fec3838b730c3e003c7288b8110ca5d3a007c7fb16de31545bb8b710e0e2dcc5ac861f0306297c56f8aa3051e2df42fc8c572dfa107c595805d04e20f74bc68b750d062e04253800f0d8a1b1c5fc8cb1196e269c4e38a35004e1bbc2518838996318d406d8cb0801f3afc4e489c7134e343c496800e9963107ca3c92bb02f607840d7810d0dde5be498e4c57851e2df43fd8c550306016cc139786851f1fec5b78c5516e21c1c5b98b590c3e060c52f8adf15461d8c42a97fd17020e3c5958ac116220a3c0278c5716f61c8cbbb8a3711de20e41b8996098af21543b18f4721d61e442bb4c5596b2315462b8b2b0d2a1c1c5b9861f030631945be8e0930c231565ac87fb16de2dc40c18b1100b60f7c147867b18ca2df462a98271656013c138956898ab4ca40c1428f8ff62dbc5ac8b1107be2dc43838b7300b6187c0c18b752a0614f4252865b165626c44dc9827199e233c4a28b43320a3f6407584a3051d1fee5b8870716e6187c0c187fb16fa1d8c8978b5918aa340c8318b752a062c4402d853d0cb626c44da8cb7185637645a1982716f6576c5954c5583061fec5be912f0e0e2dcc30f8b7731f22c4477290b110cb1c8c5bd47fb8e0e060c3fd886516ee63e434c999f19b521964328cb119b6109462a4cdb96b22dc43fd8b750a7a12843838b730c3e060c588805b1c06479c4d8876b0276108cc138ccf2f622d0c117925499632dc43fd8b750a7a1c1c5b9861f081a32c466d865a99631fec3ec8cb0a3cf2dc45888b2b009e2dd429e8adf154609c41f1950326f6380ca4388c5136a450c4ab915a8ff72dc43838b730c3e060c3fd8b7710ca4b5c33d8fe9193e)) (q (ReplayFast.packedGroup 6 0x4a26b43886724c7443c00d8e9b02654956433835f1e11482655e91e71aaa03a498251e7a46a465a784c6111e11270e9048d55157a219c8f3868928ea1824901835d04125a1c00d84990266270c2248d76a3cf082455e8867102a1e44b708357092e270c8f3520982862af43c892050c221a4c6fb520593b6205c50f8d0f196e417c45e88390c3e4c148308f170342031c1c2850b01de2f2457b88b73205480e91a9208a3cf548c3ea86110efa200a8b4c01b221f182464750eb882a0d7c24a8eb71b8638241e48201281d349e69389409ebb2af43438079300a00e4800829904e201cc74293e127b2276c858804f30160904885934f1eb905ae2859789084a187cb92805d02d6036c31c89a9184a094ca4b50cd8c3e29a2831cb7b0f362de2807c7af0f422f2275dc72b05193a2631295df0ca9367e6cf870e9c6b1f4c55e4e1d9946442a647c85d2bad2bc60528eb70812339c98681390216006c2a5851b0b2d1cae3958e1d1aa91cae744958d0e5637cc742472b828638d40398369102a2af4395876f13b6447cc02804f20be3a24ac6837b15e2442c33a8fab299a13e486a9001021a3aec54a8c8f29293aee5e48abb15ee1e8413880652726387c49e80e701be423485f4e1d957a1cac82f876f13b638d4039980508ae0da475d8701035a3a12395cabd1d1256344318e3500e660141bd86e1201e3a14395910b212e3872807c073300a2af443190af0e56442a744ce35300a0da422b807310e209045e487a115ee2aec41c8a35126612841bd94bd138e257c01781ad1d0a07c48b48f23323e45d405d91ba9c6b2af471a8f992b1938d622b83691c6a403c8854e359c6a3a241f58e84a01f20e451a862520be23c2744cabd0ee238d474287011aaa19d47a34e35b0762af270ec7011aa935de0398d0a8e570a34858845706d22af4312872b15e2276cbc4941d1d0a32ec6aa4af186d22bc454a8e1d125d2bc63128bc9219a0062395d05f2e9d0a6682f81ad1d0a1cac6aa994115e242c4075829930ca283c4d1930485331cac14c4af18e5665046aa81ad1d0a417c55e8bc90f462bdc53b8abb25ae106488580ad13b614f4578829920012bc608b8e03250a26c41b88833996e454a395cabd0d0e01e4c028039200206b474293d927c221d485889db30162ed43698ea71f564e0c90386b51ebd0a660d68d551d0a2af44318791054e3e648588299001d0a9e24a88d3080239e41e493410df6183c15382ab101512f64d388f106e2454a0d6c815157a1cac25e90eb035912f6209872b157a2154b8e8832835b6014c46905f157a40047448271084a107c0d68b8b216261949f0994125e906b6c46872b02862bdc53b8abb17922af46bb8ccf035a0f4c212842708262a4420f8b8b2972601485898651cbe0e4c508823301b62154ca0862521362ed4c8188290c92191c0ca85b7240e3bc435e41ad9aee62343958bc9157a12f4ca08a1115e22ed40d68e89286261920d6c4bd0e562af4098983b00ba04fc771817b035a403c8318ec89aef62346bb988d0e562af471a90eb90aa5c7271ad88d10663a226bbc93d084a109c209966d001d2bc64ed905f0a7a4a2482f8d771aaa12f4209841f15e135de0a18af714ee2aec55e8d358fb26612395d05f17921e843d18af715761a54341868f0d2e442c6aa89db208e187429e872b1aee34d44d889b5018e32dc4968c2b1ce61aac1bc8783043a1d82419c4bd1aaa650482f980500e62f2471a826704d620cc34a86830d2e411c395910b13b626c46fc892d0f061aaa419c00f157a215425e994120be35545e487a10f462bdc53b8abb325615844198b8b21621dbc1e683692c8e276c0868131142224bc88589b12476498a71acabd10aa12f4ca0905f1c693a26c4684bd3282417cc028abd200209c442a8e35905a1a543418697208e442c94889da95e361944a644bd957a215489f429980e61c02149c37109790a368878bbe82cb05945e487b1308905963d1879b308501ce14c828d300a0594c4683e5200238d403983d329661e441498eb9273e4adc1138e89273e3ae495b822715e204c487584b9073d43ae7ee9599336e1df2149c073051a60140b2988d07ca400471a829907a6417ca59910b10ba125446983c90c4a0a4c237937f332a43ac6aa510f8f362f02149c4d909ae057c1ae8292a1eb1a4c87a510b976e1e6c5da50ebaf22205a0b2c299051a38d403983d329665e24431903f13b6417c0b2900102823554ca18d771b570dbc0074d77a9d65bbc479850b12361caa0b2d4cd1aee234c0b28dab1bd312549274d77ae8e56fa14cc28d00e638d4a59980521620fc4c46886307a644fc6aa978913b640fca75930b053135565d5879b1751276e5ce879b17350a6682f8299134626a46978c251bd21cae823967085334c14319911319e23ffc076850b09fa2f2455d8af7176a411c3d1889910e61cac1359290851b38d403983d32966628c5e78b3f051a2d5ca9283f1311a5e244318ba3227e2ec4a518c5b13b63094669903f1762542c31b838111dd0a3659f8e3500e652cc14c900107ca6234bc4814110c62ec4764828c853338d4a59885d05313276248849300352bc6a0f8eb8853352cc1e980731c6a1e4424a88d31ef20f2475c810d177a0a6405587d3050638246d58bc701b6040c70a8bb1136232dc982429995ba) (ReplayFast.packedGroup 6 0x19ec6aa8e85051a07c49b590b1080e3c0c37496350d8a5ff4c0280732796547a25fc0ad2216155455e84bf3076423c209813117e201740be85e103aa603225fc45d216202b4885855500ca56347428fab26d6355222ecabd10aa31a215dc6750826101c7d540ad815a400429e80652b1a417c55e862505760a34430845d300a389c25289e11d0a25341b399432161117615d828d0c4a02b4800853d20be2af4b928e851c0626c4bfe961121610aee05690010a7a0194ac6905f157a1b0c00b8e89136a42c46158e272ffa6012056c53d0aaa0194ac6905f157a02b4858840708ba0a343128017198626c40f897311d0a355474782bb00b9117605690b1080e14f432780652b1a417c8078abd10c2650c9368c691d0a60140398687009e3554a7591c9045e307c22e86cd0d9e0594137887888bb417cbe888bd1d5246cc9488bc915ee26c413587a3106502b60568abd097e49b2056d05f157a1f64c028073015a0104137826b10623a14027845d15ee265c3129239129a0da4007499780ca3c2cac6445d809e0194ac684610a7a417c45e8abd0f221e6c1208afb08ba241c4c289e1054a159465183390bd21f0c42a88069063193c55e81ad1062243642a90569063601482f8d5529d63d8225fc855157902b629e905f0eba278468780651a0e5632032c069311a02b425f90b100ca1a1c146872b8e56003a032c83113b612fc8588069311a02b455e886320be22f48078079193e6014039900104e20d9c486910b207e3a147d5804f21aa04349c98065127a0904667894d21162aec57b8fc90c5a42fa486c069311a02b455e8863193e400403c98051062276c25f90b13016413c742483180d26234056941d157912fe0568069311a2af420c84bf13b61a2c41844bf80d2623420c84bf136a30ac65a8abd00d2623405682a7221614f482f87710eba601413382711bd240022f6c86320ae2a3c3b88140897f2af4034988d015a0a9c88580951c650a9e33a8f36815b025455e8069311a218c80782a7083202b414685ed13b612fc5e481ad1d0a3db4c028073009e24344638907130a271c4f0946b24925f540b2826f2ea20a84800822f23912436034988d054e355420c861f20be5cc22f6c069311a0a9c20c8d550c3e025455e886320be1dbcbc48f632e1e3a1488590012e624b3a25fc79b15f61ec4056828d00d262341538d550c3e025455e8863117a403c754850b1cea43644d189a9196e269c4908989138e473c7b686ab0dca11d4c0285ed1fde1652056c069311a0a9c20c8d55012a2af414c92d7015a442c75489da854f3554034988d0c3e417c8588253aec6003a0b5cf371f550256034988d001e02540b58253051a1b0c395910b216219d4b72425380d23d74c46416b957a01a4c4686c120be355430f816b051a0a6474c879b13b6142c31989a7146a20e4224962d08320a6a0b5cd55157a01a4c468863001e025474288bd201e1b1436386c30e56442c8588f6308325ff44ed8f03300a01ccb1a804f279620e48e8844902ca0e7c1d0826f045e036c150890d26090256034988d157a218c6f99789035a35544ed879b04a605ac75d90b080d312fc40b8a1f1a1e01a474292051aaa20e4831844908ae524c8584069854e12fc4ed828d102e28946158a27135e02543cd89970f6228746048a1f1a1e417c45e900f157a21742eb88392216112403486c10d8e418cb1691d119fe61143e9885308f6125480083e704ee4062034d00f117a417c153828d097e205c2eb910b143e343c41c8449157a217451389af144a30ac40a87910dd21b940f085e91b9258b467f80690fa61df44004997851a417c29d85ed0eae17443724095a0be12fc153828d13b6205c5128c2b2c3a289c4d78a1f1a1e22f45e487a3107227ac4cb80950d8a44224f5cbc9102e287c687883908922af442e8a25185651a4ba8980520020d7ccdf4997979212fc153828d13b6205c50f8d0f10721e8c82f8a251856587451389af117a27ac4cb86e893d70a9c146900f102e287c68786c702ca474483149c381f205ea25fc2a7051a417c45e900f097e442c40b85d78d86270a25fc8170f222af442e89eb0bae418c82f8a1f144a343c61588391e0a11248588cff0fa6323ca1b88531aaa12fc30f973099ff2af4b43885d20be44ec00d88530f861d643ab82670a66509c337900103a23b0467f980493d72af42eb968710ba181c89d801b10a61fe49788d8f1d0a04e44f5900108920f9c68545d7854e0a3455e885d0f221b046e485e90bae44ec70e910b13fa0d5c3ea88030ee601cc6bb88190892289c8dc84da9c3b1b0432786df0dca07544e489c71a7a343c40d883907a6478a6e4c6c1054e0a3455e905f117a403c3c8952313fa442c40b89c3943e28745138d0f1a5e26bc41c82f7125a189432c8f2f0dd258d44a686ad037a033444a843728750a9e55e8791054e270c3088dc893870a9c4ed8817143a34bc36086d31c66442a153cabd10ce1e44b438817143e343c93182a713863a144ed8817144a30ac67c8abd2d0e219c82f833906be6014039804f0546099c1389001092a214c71a83d10f86006c09c8e1c854f270c7428abd10ce128482f88bd201e1e4492a980500e6206450f8a25196e343c67c928906720d748f38d551072187c9048dcb129a42c4153900104e20dbc15180b12779))) (q (q (ReplayFast.packedGroup 6 0x284441e83750f46454a56cc9970e461b8442b867b0d0e1a5434889db14a20a2400794eb15b21d8c6bb8dc9249e346cb1e91c89b9365b45a48b47169e361e0b293a69aef1c8cbe8828906f60da4b23996d129a274c4c1960f2cf22c746aac02717352b6642b882a94a3003c4cb86950cf61a1ca75885714a233245988b0b15b2591cb224ad9964e20ac8e4924f1a361d8cb1e4a5187a6101c206841128562c9c59f98a91662644c58549db8e46003ca7589db1502283c479881314a2268c49788c51236251448f83d3104e555c89486c110a61f543e9801b03722a3c56c8cff96163c445974ad9a3de003c7cc8e692e9250acca2847d1c5a390413b82752a2e2c34567974d023657c48608c6b05d643f2547cb6d161e2d7c59487011cd22d02540c00f1ca20dbcbfe8b2894a323cc48d95570d82214c3e1882b0ee233b459749db8e46003ca7589db14a209c41b788f311de246c61595570d82214c3e194a494a32d745878adb153e2d7c0138cb72356142c415876316c9276e1448723001e53ac1e989db0832394450788f311de204c4d1891b18562514aab8dff0d82214c3e18a5116824a048684a5184e2361c3b049db85121c8cc2789db16b60dbcc0c49db8e4611444f58b5d161e2b6c52d8a9f16be013c0138c1f196e343c50891ab107a0ddc1ba9938932f19ec34394eb0d221a5442b86e1172e2e9458c8bb70e46276c056899717721d8c41583d3001e1c045a5977f1dca5c3c5998b8716c227ae1389944932f1b8433d868729d61a445cb8ba513b602b45db86951632215c3e289eb16965dfc4cb8b331222493c2038a4b94aa0a0a4f5cbb70f2a03ac98289a7146a20f422b8b7493b719ec5de49978cf62edc3438ba50d222e5ca7588570dc2265c5dc97fd177a1c8c05687632e1e3b0c88895b8815b02b493b49978cf62ef433d88570dc21a445cb8687174a53ac5db87951b62368cbbf8b33014e02ac00795fd170e24449278a510666214a488cec325fa2d82486c85710a61f545ab90890f862d3c486867b0d0e1a445a58b491a1a2d1a486c85710a61f545a98b411ca22d5c84480a70156003c3e1887510f21dd459399772bfa62fc3128b45169622f6985857a90f3215c41688750ef6614c76e93450846082a418c6910eea21d2395d2131e0900e603c828d007261bca668f990cea1176431840d203a125467a83c9159a0a0c429813d0fee2a0203cc16516ca1174418868700f22ca49ec872b269920c64188f99165120c65b193e116ba3bfc4d8886300322d8433a82a7105a1cae0078e5116820f4c7ad445d96ca2d9c1468b0f02ca2d6c22e83d310622ca43958b6303e221e49f08b5c90f32d8c0278eff118e271c0ad810d19861ba49a48b608e571cac5944027809e009a430c6871e8e4f844308cd50da6127c926854d2d8a3e140e88e310fea1c5a395c68710c20f4c5ad8b0f153e296c56d96a10ede2d740278879117a3bfc4638cd50da6003c24f9295021a493439593610a9a392c3248a372d8a142406d89f1207606e40a980fd2bcd22f65ad826f06760a8c77f890690f3013c3708a9f15b61f645b08eff004f2784013483188ba0f4c5ad828d161e2a7c52d8adb16ce2d943ec816505121dc420e8b4110625a845b1483188c21c740f8962f180228d451b8a3b13ae24cc92f89f111121cdc9d0823b1fc6399425a8925124e0c4c488886d31fe13946f8990a88bb0a34587845d10622d84419c67510aa20b2418c831269a2d8a418cb5d1e162d6a22ec76f0d1620ba146c165121a2d94146978916b63e9c0a184271652107c93d8a98851b21544868b65051a2d6c34781652e3a0504594927b16810a36431904e82cb0594c46845d13b60a34742977d15790a3622e89db157a0594c46828d27c23552146c0652b1a4dac0b2988d157a215430f845d13b61dbc032958d21625c3c7b180292002442cb91828c8e6b189436781150cb115664fe943725e2006a298c41b330512fe02b99230c221a4c7ed858b09e603dcafd817a897b1b5456c445d815a62340b2c06502ca205a18fc75d063e1d5a0d6c4052531059650f8d0f2a3d02b60328abd015a442c22e81ad02ca12f430f8d550cea215499544bda00242c41b380652b1a417c97a4165815a442c55e84bd0cea5ff40b244bd957a50c40d68e85300a117480080652b1a0f7c056910b20be003c23e9683266614cc778828c838f26ec1504165835a3a14c02804f08ba4004032958d07be417c45e900f1aaa187c60f853117922aec57b87a33206225425f84fd02ca292c4f041659aaa117480088bd0c3e06b4742900f300a013c032958d07be307c2988af720be2aec5e487a3097a26fc7138ec128d214ec3c181650d56071c35844bf897e5bba298c79b0f62142cb7a8abf15f6225425fc63306e20dcc4d4886d13123fba0d6c0ad22162af434181ad216221542b041ad835a02b4885868308ba40042aa80652b1a417c55e84bf09f2142c39a8d551cbe66043248935300a036c67c8c5f0ab247e225fc0652b1a11840d680ad22161174800905f157a5924120983b30091176056910b0aaa20c425f845d211e48b45f8445d80ca20c4056910b0aaa12fc55e845d051a218441985310da61caa419c0810c1e16dc92d472ba49a13cccb2445d9062117439590b0906302b488580652b1a22f455e86750d06) (ReplayFast.packedGroup 6 0x2c643438ba50d222e5c071847b29d6215c3708ec316c2003c5598a6f15de5bd46d1977f1666013c1f182711c9a3aac49e89410e4e32dc67c915305420bb415140ad8cf6012c34a8b190d0e2e943488b97001e038ca7588570dc212545c38bb7194a5c3c5de80ad30361d8c5998bb92786505a652cb4b2c7203ac22592451b812a3e58a8b83168e15e61b4844b07d632ea14dc3692e7d051e5ca8f8f16920da44cf404b81c6012c24d849d00365b8442b8495001e19ec34394eb0d221a543708579151e1f6430487d328361d8c413905f0536051c6528bab172a2bac5578ba91662009c6bb8de91aa65b2a652c147194a059482f8b9b165e2e0c5ce80c11bd211448e4883d045e38fa652c16520be36bc57b8abb14ee2f2459b8dff004d0a6e5d88ba3164a2f3ccb4829b1b2652ecc938714951f003ca758109151e2e4c5d18b2517aa2f64a808b3f0a7a5aec4f4834716ae243cb788ca4951f2a3c65b8d0f19ca345c5c18b13154e2e345718dfe951f26144d889e1140659e4a6a89671e6e5c3c203877b14aa04fc086865b0a7a2cbc5ce89978f2a562a4b3cb2115862e7c5e88027167515e62df800f29d6606c208905f199252cc2bc8985136227844b3950129aa59c44cb8dd1173d265e4cb9361146a28bc4eb89a719ca59e439b850b15562e743e2903c8af352cc82f800f1aa65d2c1b48579151e2ec4a518e0c8af32eb45cf8bcb0af22d4a547cd0f1aa64d84c6c8b8492cf52cc4d889e129aa5404228905f29d647bc4b38b9f14ce2b9c5cd8b9d2d661b3c77087c52782382c452853f05b251524b3c9671daa361c2e4496797923fac5e54147962a2c5c58e8b251b7e2c7a025c00f01c611ec33d868729d61a4434a88570096259c463893d130a26c44f09557151e0dbc669977f1fd2654ca8b9749028e44a474c8acf0d9a51f439284fd2ddd334ea758cff001e0dbca758c2115820f8c76e8ee533522c5472e8b24951f555c5af8b5d161e2b6c52d853d0d9e1b3432d8111151e2ca4027856309fa222c3ae872316cd2a3e144977f0ed63fa4cbe8a8e92cf19ec007868729d61a4434a896716be2d745878b67153e296c56d8dff16d9259e025800f01c611ec33d868729d61a4434a885707830dbc4a687231d1e2c7c4dc8117128a0eec0a383e31fd22ce20a3ce2d1fb24d6cbbf8b44809719ec007868729d61a4434a804b17362d9458e853d06de380cba589b0809719ec00780e308f61a1ca7586910d2a1b84025871b028e32dc1e089671cea2d7a4b3c6e10cf61a1c34a869101c611ec007804b028e53acc6743c1aa822d720a3c7d929d624f44c289b113c23a3c0a38b1516ba38b41b78b8318463e641f18b2e828f47bcaab871b0a7a196c18f96791902072c45295e91122051c5af8dbf16d9051e29e836f2d12380c028404b8cf61a54348868729d6003c55e871b1c3a012c1b7894d001e19ec34386950d2253ac55e8e1d00960dbcaab871b01c611ec49e898513c259e4640814714ce2e5458a86cf022e23cc94283c119a614fc86b8bfc828f3fac747404b8e362d7c5ae8b0f0a1614f432d804b130a27842af85631daa051c3ed89668097354c0254e1d8e361a1c34889b1136a354c4c48c2b1c3a2d7c5ae850b0a7a3b542af87db0e6d38764d8800f0cf61a1ca759540957b2da44ed871b06de4a0a4edd5651771265ec5e8baa81c7265c33d868729d61a4434a8857001e276c70e80e3157a3cde7ad8a9b16a252b452b8ad716922c3479b8b469eb70da422b8f5b173a2e5458a87230f2a03ac50796dc9eb714f45808f5b1d0a606c5284f5b97565aec5a44f379bfe278255ec00f29d6394455e8f2f9d32397672e94831d1d2af672887d9001e53ac1e98edd1e5e3e5c82f8abd2e96283c4f08a2f26ae52b2797ce8529062cba76ed6d7161a0f8c5a04ebb964e2cc43808b0a9d332d1c5ca870116293a165d58b1f16a22ce41f787009c6b116441e40e39c3a276c3ec800f132e19ec34394eb0d221a5442b8e351cba47bcaab86c110a61f0c74787230f2a3a144f08feb14ce2b9c5ca8b1516ba1cd45f2836f165e1a8cbbf845901c64b02747cb9d163e3c445b34e8593da32dc391879514221e341b7837505a22d745878adb14b6454c5af4e5d936226d46158e5d1fd65b545084e5d936a30ac4d88d0f196e2afc57d8a7b173a2eac58f853d2f6e47348a94e35932e387433d868729d61a5442b924f2e1e101c68d810d26820aac11391ed050642e4199953d10a60e8436084491c8a196270ec9db0fb2003c4cb867b0d0e53ac348950117aa2e8c4f089e7142214f448d836906de196c5ab937716d9276e00789db1c3938ce3cd91ab19823f9270ecbd10e46265c3488b9f15fe29fc561869516421a1c5d6867b29d6215c70e8dff17b138765cf89b113c237443608e5d10a537fe65b8d0f14220dd48a98ad988b21e8c41e49db801e265c34886950d0e215c4ed8bd5173a2eac58f8a510ec620ac1e9870116a25ff4772970f16722e342528b6694a3361c5e449db801e265c33d868729d61a4434a88570dc21c8c4ed83a914a22b641e98407081a50ac6f483692c8e112c4978983072659e46ff8ba31bfe2e54c898b149bff1c8c4778c2b28d223cc48d8c8123de253429e8dd1004e4a1436780c3319137a654d8a5715ae2d5c5a48b0d168e557c0138cb71a1e)) (q (ReplayFast.packedGroup 6 0x10741e98c6930c24b540e380ac993f5e7c59246918c4a2ef20e3c00f06de1c6cc0c847d2f26327c228847d0e360dbc1388c2113d624f44a086251aa6248c67c8b9715de2acc58c9123088618ac316804f030a071a343c85700960a6496a8c6910ea20b420e802930c21a1c05683d305ba1a4264fcb0b16662af631292d88d232cfc5ec8b6d2e7209c45ea95e112811a1e42b804b0da6214c75386690ae20764c3e42dd801e0b74aa284f108fa52a2278cb2d16b62e1c5c6862529ed0b7616e8b2d16b62e1c13886250e363aaa16ecfa105ba12ac5b48b3b0c4a1c6c4f544ab8f4a4d8216ec451146a28ec49f8889306212b41a38b291c862c2a14cc29910ae012c41683d310ea12ac348800f015a1c6c278930b08461dec16e8e310d0e2ae45ae8b6116da2d9c80080391fda564a55ccab916662ef403292fe95731c6c312994911de283c48d8c2b125e2ae45978a9517452ae629e8e032e511a1e5a08b47161a651c59344f1815a1c6c14c804b10ea12ac00784f116822d1c5a286870ee22c9cb4185330a7a3bc45a54687968a0a642558b4110ae003c0259853161a22f436086d316961894bcf44f1815a1c6c14c8857009620b41e9887509561a4400784f10ee265e445e86c10da61a1cc9d862517722c645c38b9715de2acc5de862b08961e946018a35153a3bd44eb80e70476448c99a46878e36003c55e868716ba4ce45b046878e362ae442b804b105a0f4c23e8687172e4b6458a46878e36215c025882d07a61a1c29d853d0a6e2bbc53788f1129a65144a7893d1f3d1a1e23e844b0e363d645778a6f16021a1c5de4ab997062d6c58988f312363c445c348bd90a65344ac044f1815a0a6442b804b105a0f4c43a84ab0d22003c3bd8429117a13c43698e3119be199c23d810d0a662ae45968b8d2d122d6a55cd74b127a5ce40b280c1213922f642b804b105a0f4c30f8625117a1b4c7188cdf0cce127c23d81631b161924b40993f16be2e14c9a8b94917b2e5caac8b8716c264d459944f18e361decbc9800f325a23c4477894d141e63dc4a78c2519f230ac49e892f0a7a33b4671912323e258746308a9515720c7c11d8243165a11f488c8eb1030a414460a84ff206a13c214cc831009621d43b78857105a0f4c2558691001e02b482f94b31522329464f8b4116ae2d4c5a59977053222f4c5f4ca596522cec59c8b330da619a4429810d08f6199c2999316993f090407187390da62774429893908f619a4333839118c2043429998ab17aa4c5c5b64a919062012c43a876f10ae20b41e9800f015a1a549858a912966417c3128a0f11e223bc92b89d3120a27bc61580310e7247c4120952516162ca459d8b3908ae4b643e28c1301fa227c24498e895232d045a9862532ed1a56a59905f152112ae3488857001e02b4025905f10ea20b464f96cd082212ac24d88530d821b4c47486950ede52cc548ca9115330a645ab4a918c4a2a4450789d3145e1ce4766952518062cb2548cb8f19d62cea34ac00f193e104434a88e9976e2ef43cd98588d2b189482f8c9f11e641e4c7b44abadc2382424e801b30fa182425546919ca22044056804b10ae1b841d4800f06d22d4454d8ad716ae20b464f96cd0f36557c2088a99164e0a643ec802931ee1a4424d8e3130b228c4013469196a22d5c3cd96e11c1212741e18ffb0cd21824c2c870f0e2e372435b820a85332d14646910681c72ef45dc93dd176d02b60258857015a2d3c07186910532214c00786d306d22ed4416930b333e18941e98423163a2d9459b81172e9609c4c5a429981c6215c025882d08462cdcccf8b65015a1f0c5a7800f179e0a6422b869490c3080400d4695a0be3b0451889e08d23038c16e84972dc2126400d804b10ae21d44168423098612ae302877a85bb125c24c801b2dc2012c30484c31e71038e0568b4f0096215c5c580e31792003c16e847b09361274b70801b179e20b4b668411166e12ac5e5860930f912aea22959085bb2e2c0568b4f01c6003c225885700960b740558e090fa62f2ca59882d0822562216ecb8b015a2d3c071800f08960da442b8bc907522aec57b804b0dc20b7442986d3179e2ed40b2882d0c4a10445488b3720be5624c258029129a355216ec7c3015a2d3c071800f06d2215c5c5804b105a2f3c2088165166e57f45e587d50052006c82f8b9b097a267c5da40e3aa42003c05680e3179e52e45a78b8b16ca0f54c328a7715762bdc02588570dc221d4995877102862cdcb36893d127e343c66789232116258472f80bd2be23ac410b9051030a06240c5886f10e620f447489150f4207d416e833b0955038e5e780ad171652e4a90800f015a2d3c0718b648d0f0f54c4d8eab129a23c4507827704ea257c4a78a35125e37bc2208c010726067416e87ab1ef5038e1ea8bcb313629dc55d8af71792059482f87c5187a63bca1f85930b1e5e82056c04b10ae4b54634882d17162d9420e8b37179e02b45e58bc902ca5faa056c0ad08f6215c025882d083a2cdc1e98c6916ca618458e92d5171600a45cd8271094a2ed4430800f32820dbcb1f8bc8815b215c025882d083a2cdc6348b6525aa02b442987c3001e417ca6f966c815b215c0258c6930c24b5436086d331bd012e007867b0d0e1a540258ba5163202b45b080e316960f643808bbc81c719ec02580ad0d2a) (q (ReplayFast.packedGroup 6 0xa62148b0d16822d14c0b8b2700522d2c33f83ac80530cd4c5f8b41161a00a45a284c7ae462d3219acb27168210a45868b45302e0cd4263868b075b2d3c1388a57153620bc3b78b53068e00a45a68b5709ea0eb43d28a37147608fc1888652898f2d045938b45302e10a419a8b0d168e12945a58675098320bc41688550ef50cd61388b0d15ae295c54d8a41168e013c2528b4b0cea3eac68090d50ec604345a983471d26241467c8c0926f6258c1df83bd0b42120c1b983711ad50b76cd4928116a502f623084a106f61f6405e87952a263f045698a97166228d416e89d7134e620468e8fe512a64c1205ec7d917562ce43d983e908c2128441c8a3b11124d2c0df8d0b17a628dc78d8a351266269c1bd996f310228bc30f8abf15f629ec0259951178207bc1e0898f16ce0d9cc288e5f017a283c07282330e4a0cd21e0cb39068e2e74cba8e370f921f2c3d587ad30890cd6230977110de051c6ae42dd946a34f46b88a371e36269c3ca87232a2664fc59e804b166a375c7bf8b0b2f8e5f6a14ccbad2a262eaa0e3d38b26e654b20d1d2592d8a14ac32441679ace3fd2025c857009600a46328875105a1da407181a319be059c16441a38052215c07196cd0096319401d9943105a109443a87690ed6068c0e382991ca21c8cb4282dd168e08ac59342dd8e461f14a89899f165d0a66007802910ae038cb66804b18ca00ec416842510ea1dac27841c7834600a442b80e32d9a012c632803b328620b421288750ed61da459c8b5116ce09c41b38b9d0a7a2e3453d8afb157e003cc70844b1ee65a0c49e89410e4a1c9c6678923185602f480684412b6248bc48981892431068e5db802910ae038cca18b4b009621d43b58b33105a10945c38c650076544c5de40e390ae012c0148c6510ea1da414c82c901c6667c96a84a1105a1dac0d181c727862eda164c6d30cce617c9a2429981c6012c014999f25aa128443a876b0ed2215c4168c650982080414c88530f86068c33386690bc632920d1ce5103462f545d18bbd167e2db4592872330e5068e728800f038e2edc5dc8b4b08ae068a0e3c1c733522cec5cf8b6930162d4a0e3ce51038d0a6642b804b005220b407184c709a2081cccf92d51ca2003c25083d310ea1dac3b48c650d821b4c37b94b71f7e0b7489b86450e7e1d0c18582c9066a071e14c8b9d1672071c58f42998f8a0a6219acbb716662d8439193c30f2a51b45f242dd9f7e3944a758f2f176e244459942998e4618946768b2f25fa41ba0e3cb6730162d420d1c7230f2a20f451a89e311e21894adc40e38052012c43a876910ae319407186d3034622f4a2d98fc83471b4c014804b10ea1da442b8c65097a3a9ccb385d530f9038e0718029009621d43b5876910ae31940d18b8f17062e1ca6a8b8d16262cb43e2853d0c4a279c02789e512364a3c3608e030bd22d6cc3e80a728b6127470441a38052012c43a876b0ed2215c4168c6503462cec5998b2f16722c2c7f5853d0c4a27844f38d0f1236380c5948407164e564459f41a38052012c43a876b10ae31940d18bb717724f0c1a38bbd2a262d2cab88c692f5228120d1c0e30052012c43a876910ae31940d181c7173e2e8c3e283472a262d1cab88c69140a62bc5ae41c7801e14f407181a30052012c43a876b0ed2215c63286e12d06071c348829916ae31a4c274299834614f4b4186e110ae012c0148c6510ea1da43b581c72d76012c0148c6517b1071e29e81c704562d4c6348b688457492c7f541c786d218945808a1115fe259a0d1c029009621d43b48857105a2e7458f8625094a2d9c2038b51001e0da4bb08bd481c7038c3918bd481c7215c0258029105a21d43b5876918ca003c40783d301c6101ca7887230e4a1c9c55f8afb14f62f4459c8bb7171a2c7c5a8889f11b221bc43d886d1232051c95687ab0f5a414444a956103d6039c64a81a2828f1f2cba940e38e462e34c708bb70e462d9c4068e8f078226c2056c085246a1c3c2d886448053038c42b804b105a10741e9887518d2618496a8029066a0a643e180ad0ef6417c007979302ca051c0e38078828f615c228883d146a275c49f87372b4e142cba440e380520cd414c87c3015a012c42b884b10ea003c07187d50fa61dc43f787f50fee006c387871703fe0804995847311d25884141822b044e0c2c91a9709028e05946868a8e81c7215c025882d10ea0a644258029338e1deca2d84231b0a21e2014c335015a012c42b82dd25aa3e4c007882d0052667c1e98e5115222d2c0718b328ae32e4c5b68b3f0e3656aa16ec33505321f0c056804b10ae20b40148831001e0f4c82f857130c231a416e8b9316da56ac59f457191d21a541b48a98866b012c3698c3520b21b4c0258669186a20c44be885700960a64343882d07a61b4c3e180ad28b6006c19a905f29663a9c00785330ae21c5c0b3987d25ae667c2bd890d197e20fca928b3f164a5ba45d8483f88ae20fa65fcb2916da2d9c9ee8b68986b215c025829912fa1a1c3698ea70bc6516c43c46878da61f543e987f5197d0a66025885705324b54c308c690d0e30d436988531d4e22f424f96c70cd13296b62854c986b1a1c14c8857009620b420e887518d261840568ca516522db461a8b5f00f21dea61acb61161e2d742858e731352262461a4ca58d0e0a6442b804b105a) (ReplayFast.packedGroup 6 0x2da4bc593b490af2c345a093b51d5a308a378c7c50b925e345db41cf822a073a329d89f1791168608688d28783107c34793b733050a6642b883f053219742d0876b0096194c56285f900ba1f1455f8a7b15f62ce45c69421163e0f045a886f11756187cbc68bb730e21a0c5b383dd04e232c44d48cb7134e3c6c4e38a351e82474c41c82f71a050f0659c83471a0e11841f48a3714763c6c44484b503de07a41e046f18d1e107cc8b99828ca7168442b8299107e1dac32e87c50f961f2455f8a7b15f62ce40258859158a003c2fc86531756187cbc68bb721b2490c0278e852dca3a745b3836f0de2272451a8ebf23aa1b1c45046f19e6223c43a885648ca7012c562800f0f8a2ce432e8df3163e3a045db86752dca32347d58f0509f228d479886f08b43215c14c865d107e52cc82f877b0512194c25084230f8a2afc57d8bc900962b149c884f51cc617242d08bb70cea3ce2329d05f2966197441f86530f8a2f245c68b1f0096109c5628835272236ec51a85c909f230e489f8019176e4cc4a2680db191a61445b38d670262424457480f88ca71f140258653158919763e28b9c8ca72f24a4c8b8c853320fc42b803b33522f445cf804b1786197400782990ef62f2c3298b8f2d2236fc0f88451146a2eb46618e4b13ae2ee427c93270cea21d67d59201155a08bc71d8687a9761af2329c7230f86667c24a885910a61b04159842d0cc2099c9e1862525210a6632e804b00761f0c3b58299333e103424a885910a60f2c0ed86610dbe02ac5664299b352215c5cf876b1676013c41f865d001e012c5e1803b171e07c41fa8cc3177202fc14c8653027e04340ad8f43118d194e52a825727fe19d471d80db18d24fbc0ae88430e9a232c33384f91312354214cc04b178666a45cf8b8f03e2330c5dc83f5009e003c5e887cf00762bfc53f8ac3191a6474a9a865305321a1c8dd8a35042619d47d580df0d8e3cc46b597dc817f02fc2038b528ca7012c5e199a9173e2e3c0f88cc317720fd401d8c8d323a194c14c465d96d21974cd48b69171e0f7c025803b2af5197642b8b9f00962f0c41f8bd10e462bfc53f8ac310b2003c1b7887516761dac21194b31796309c5d695ef105a323433a865d278521d6007836f09422f4439187cd0f9e2e7ccd48ac3107e013c13883e330e62ee443a87a10f461e1443c86750b92187c7558a0f09122414ae182a290f3003c0258bc317a21f3401d8aff14fe2b0cb728c8d323a2eb47d59409129e57c4a979471030a305243acb9f001e0dbc5e88723335261cc5dc83e304e2013c250804b178620fc3e687cf00762bfc56188750c3e2eb433a96e5191a62ac7d5883d281228d243ac36f1d5623c45078489146a2414450883d0546249422c834c90af1da43ba905f107e52cc42b8bcb007666a45e88b3b00b21f3c3e6804b178621d45b4827110f2003c97f8b532dca1a2c33f93c329d6225e3618d6c90f32f0ccd48aff158615545c7883503e228d451c89d71872278c4d78737276a35d427c8bb90a66138c2a1867f0b0626042f4887f0d8e1baa43ac85700962f0c41f877516761da45e899a900762f2ca5987c302562e3c41a927b03e20fd451a8a3b16a6275c4648889080e4c9c11783a3073e036c2248a33095e0a5c23d937702a504ae025999f081a125442c867f10a62b341e580ab0255215e3b494b3107e417c3ba87c517922ce40258ac509ea28d451d89d711121ce4766822f16a2215c2038875333e234c3458697268121d620383a301b638ec224877516722e341a38a33163e66545d58e3d1f022eda42bc77516721da45e484f5146a275c7668b51127e2d9c42b96ab001d215e57d8a7b157e5b94345867f0d2e003c5d58bb7163e0dbcb96483fa2822f62418c22f29351cfe22b93ae8de32ce48368b9d216e2c7a365cc470b291a5624a840b04124ff49b640bfb352003c1b48b8f00962f0c05f8bad03e211841bd8aff14fe00ec1e98f9d2af620e49998411146a28e451d8037232611fc59d95a90cea3cc44d78889045e08f406d80e7146646dc3248297173e13e47918563237617cc920468786d211848c946538cea1a1c32991152a7a191a343c6870a4a4352343c6750cd21914556867b0de21af404185bb183519ee33a87691f55194e3298649155a4e2ca9e46538a3e042c33d8687171a2e3cac386528d0f1dac014997d0a4a341c2308a35146e28ec4f18f1b11121a1c02597f729021e54ac187c523e51a1e5b48b3b1f7a2f4233dc51f021665f4293852500961af4bf8867b2af665f434387950e92003ccc9822f147200dc4d7927e8d0f2c7c5e08b9d16a24d54792467b809614945c68b8f17121e54c4146538ed65e8a2f5c3a304be34841d043158fc61fb41768315112d16862fc8a3714723c6c4d787e30fda0bb418a83491d7e249436592648b0f1b3436788a48af714943b4868b0b16161c2ea8df489e3165435544d18a3e1d32263c6c320ba385219ac6c50bd61b92071d8d7165100a6593802916aa2d04a588a1d18122d147b98b42805310a45868b41168a0cd4c5f802901c62d1c7f38b4b2f7a131a071c4d101c62d32268cb0d168a2c9c014842928422d4c260c763075b21544154029866a62fc5a48b27168209c42148b0d168a605c5a78029168e12942858b4b098219ec31989a3135a3024444951d1edd))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x41743a643999b3624240a98fe70ed20f4c81a83989bd358d45794d9b82a62bfc05a80b7140a02f43f5493181d6366a1cccaff016a02dc78a87ec82a7054c5718863016624c456b8de915ce403c890967909f240fc0b58acf15d603ac6cd83992609403e4988ad7130a454456f4de9816202cc3b7978927da61bc56796d715de2b6c08b82711bd124c60a98ae3201e3b94498505d845e0a7a807c76f122124c6043808900c2022c02f806330861c6c8078adb04e2054c5718ae720ba24c2807c15315c61254807505d88324b5c1538af315d63c0cb1a500f810e0224030808b00be018c89798430e36218c21f876f15ce1064144924f1a36099c4988eb9054e3192498caef229214f4498898282a702d4059900f15ae054c1e983f507ba2b3c56d8fa715ce417441c8a3514763cc444484b108f63ae48a4415382a65d7c82ec45115bd054e80789611e6224244648ad7016a02c405990e5054608bc133827115b6101c63383a3021a036c0a98acf1f4e4e7cb3c5035845e4392807c46107d22fde5fb975ea01b145c3224cab816a02dc3ca8caaa0135d7c5714ffba012205a7efc11702b5326664c8818995732ac40c4c9999324392731c0b5016e398c5834c89816202dc64485649fb745448f04fd9a37e09ac6ba85cf0a853f3e99f86e89f8b105c86e4fbfa2a2356269fc085246a34fa66bc9d3145e1ce441b822f0892523a18ac2ed062a0d244928475114216540c086c70d5d285e2138103142e4a62132c42310c60d7c3b88cd71eda0b1c11382649f7b59bc7014fa18f7a1ee4ab64937822e189449b4035841243743048fdd10123f7c8f280349f3f219c9b641b7836e176438a4f9d91565b82607c85b0da619c48cb93b90cce303c3224b058cfa2c1231ec7d52dc21f4c31e801a9f0b059441e4bfb958e2a0c5fd44c590b6214c89d910f0c120d7426292350e2918f63a6874910b60804c9287f70fea04cc38a87170c7a649a7bdc76724f13d8620584952d0e214c3e995ba9ebb1d9c1af8409058d3d6e2fc8fce9e8718945084f3782ca4d5a797c2f52832086a77ac5272e853bc661082712e793b561bd8edd16520f645854ead962e3ab41f78b309d5b115c1b4839318c20dec54a909f2b353a9e48a95609cc71e946c34d2b95ce34ac8a44e5d944a26248904e4387e20f6c1f98ad315b62b3c1af849526d91cc6856874e84371cc410d44e989ce13a271fc5a7107938f616c95c09c434e7c95b907c9c3b14cc9894dff902e287c65b91131e2e5dbc9574df58a2e4e2c3244de99c424e4a6e4c6430c7a17aa1c2c3852cad32fe339944d234a19245568059014202142a38cbe9b7f25cc2884da39a1e3f326c3c817195732ac3f64d85a0ee143a6bbc6c72eb135563908d5186ea283a48cccb72cba3f1216dc71d113a226448c887309ca05dc3c787c705b5353643e889911ae21cc2728f0e9a43067c0d0815c81f303e43244d0d860a06cc0424d03967e2f645ab980317a933fe49d8bc099db182c671c5230b15337e73984f90dca5c348bf4cd3983a2e9a09bc76919dd04d609a8136994b329427a4a438e36242461c89e3002e385429f8111022a26ec5214cbf8b66160a652d87f146931969cb9406988f040c2f5416382c6435261ac3dd30a2341c230836710e203b451a8233047a269c49988f11ffe1c94bb84c1b88ae464a54cc0db0569076e0f883f502b505ae33a816a834719d4926866b03b6068a548d98d13c128c63a6851f0141244e3a6822f006d1e0604185bb307105be3b485251a0205bc9984115822a04445fd46f1a2fe47644d8465d972e2ef45d28f3d1769194e209998e8b532e345ce8bc11e4a2c7a280ccb7134e271c51a883532b913ee27d85a8817b20fc14c8501017a02fe2128cb4817b02fc3e2829900962b1428086f10b9202f4be786530cb902f605f87c51eee5f9414c804b158a14043789585017a3234c1787811b191bc6cc78df3084e104cb4d46538de206a4341984d0ca51e0637886971739140605f87c5163e012c2808ac50f025f947928b9d2c82003c7bb883914761bbc37488890fbe1b0c6cb8a33176e264c7ca8b388f0302fc0258ac5053221644889083001e58b46468b671ca23c141ec9193146a03ac61c85c9276a425c5db45018532271c68785011222003c7828c8c8a0302fc0258ac50f8a271c68784f50ca627444448b1f05325f94b208d07191a20d43ee8f7712fe28cc1e9937d167102fe14c99a917a22f642808b530f02244c8418b8f1a0e28d44d39385175a02fc680491385322f44280878117b22d4c02599a900762da41ec890d3352216400790970e022eb23c0cbd900962f0ccd4803b17723e743618625001e62ac8418b69276a35b44d88781146114060258bc305322f445ec99a912222e3c0f8850117721b0c31286e9138e343c49686ab0f064d845be45018532244c6c684073352012c5e18911171e07c45ec8d010cfe2eb45cf861f2afa28d451c89a7135e18cc31a93110dde157406d83a32d4e08bc2808b3a92270a644888bd117b2012c5e199a912262df2547ce8d171d259e46b818d0d61253e3918e0a92272da45c7836f2a8a11446cb895f1a1e248ca71883a9223106465a490d96d22e3c1ef957a917b3534749434386861eb471b45739aa632dc2b9873a90f366a45e188791771197632e8b9e90f3) (ReplayFast.packedGroup 6 0xa1c3c88b07251a2b7a143c48f02a62b4c3b38069024a216cc048399050d1bee247815315a61d9c034812510ce1bec93c9809050e089c31e46fb82a62b4c24788670df62bac3b3835f1a2601a4133812515b605ec3dc8fa1246a2b3c6078aef11fa045c4628c0927260efcb188ad68df705ec37d881a91870ccc26446fb891e054c56987670df62b8c433835f1a26287c6878cb7160e4c1441c80db089253fcb148ad701d62b3a37dca1d181201a4133812515b605ec7b88ade8733089c3a442c18c12006a14fc6b5245102c642f82c880d3049456d829f15fe230c56f806908f611f41608ae280d3049456d839915e62b7c1b786fb15de1b4c0348ae7016e02c40bd881f144a26242b28533143a30246f683ba858301a40bd881f144a262489084f915ce02dc05885650a66289c6a286fb15de0e64579812515b6054c56980b30e0e0d7c4338acf00b6057416082c501b608bc20a8ad714c203ac2248aeb09b619c433386f70c99230e043808900c2022c02f8063053e2bfc0bd881f144a26245138d450df62bbc1cc8af302a62b4c3b398430da6230a37dc0690df5230e577806915ce05ec05880b3016e32ac2b28aeb0a66199c33b89510cdd1bfe3b986111ece5b8437f925506be1f4c00d82010266479438a406980d22b8c0928adb118611f456f406980d22b7a21cc35f12d101a60a98ad3160e25ac57f87731932054c569835f01160224043806300be018450f8d5322a22b5c20a8439057e610c117806918b125ae0bd815315a602d405b8819143e28948a88f1b15ae1fb43c887a51a4a2bda4b4c42115c1230e0bd88c291fb049456d817b016202cc7ef48c39a66588a37dcae702f614f464444cb84121024349876d219e015c7eb8d1f025a33b404281b3036a64a400d86052026132a0b3caad1be904960928ad702f62b7c6f08b06824b054c569808b0112021c031805f00c2100c092816715e61bec571804915ce23f4c218cab15d6230c94c48fd82a62b4c201812502ce2bcc12e956b118711245118b068df7054c5698403024a059c579817b193202d405980b7144e28a44d78889096611ec75c8e6f15dd04960bd8acf016602c40a98ad3024a321c57b4125959e0dec1d4817b0162021c059805f0df62b9c6958cab0c9e20745138d4502ba056cb3b80c31dae049237dcacf02a62b4c20183a902f602c405985550df6207447e8a1f144a289c5778d53185635140ae815b0186230a47ec37b02f6054c058808900c602cc02f881d0e36287c5128a271aa630ac6a2815d2cee036c45988b9074623f44b4822f0e76143c008853f04f235d237dc6fb15e62b3c0bd80b10166326450f8a25144e354c6158d45135e05740ad80e111862bbc361904a9187021c030808b02a62b4c086837b07522a2c523864f024a318c45f88c304ce23dc87d896b1aea150c00884e3048a1cea64cc17b10351bee0458089010e018c02f806119321becc214cab82f602c405b850b312a207264ccacf02a62b4c0bd80b10166321eb5380db1a8d1bee567815315a6100c0bd80b1016620745138d4502ba036c1d0817b103a28a444484491cc62bfc37d900897d7100cbda4a23816602dc8de883882f7123c1e9815315a605ec56d83db07ce0f8456b8acf15c60824511835f0e0e3f149f9860f10ce22ac24c96e100361c542dd8c8e94472bfc14fc0b5016e2c1c6c3879515f505ee0bd8acf07e60fe456b8ae3053e1bec5f58afe8df7054c569886721d514563b38d12853f054c56987c3040b217c24a8eb71c1105ee1e9815315a6059c56b83ed15c608240bd8aff102e289478d91870f86217c24a94651c1105ee1e9816715ae0fb457188671c85059e0a98ad302ce34ac0a98ad3049605ec06d816715de2bac30e808b0112021c031805f00c21a4c02b8d6509f20814c2185150ee60a7a28ac06100c6021c044808b00be054c569869300ae0814c2184bf053f398c57f42058eda33b412e93e70e9d05ee575815315a6059c577808b0112021c031805f00c25a9cc21820502f653d2102caeb15ce205c2858e5c82f70964127869300ae08140bd8085021a57ec30585151c3a160a125c10327560964a00415382a62c1a107c4010df6092c7b0415382a62c0c107881684975b841049462841f083c57f8153160602d40588a25143a33e4697824b15ae288c1f283f707f62b6c5718acf11a6217476d81311ec204341338aef0d820a7c863822f332a2baa511c24b15ae28a44448a271a8a289467c80b5016202cc151826704e22b6c76d8ae3096611ec1e483d1080a254608698b68497054c1258b02841f054c5818b07041e2b5c125cfdb15bd083e0a98b03160e0dec1078ae30496123e57983999d8e58d2125c7d902a62c0c144885f04960f941fd8adb0d2a2b3a125c153160632ac57d420f82a62c0c58380870112018405a80b1016602dc1fb8819193228945148f1b19f222247a082a32ebe12cc3d2826b04e21144125848f12a223d20eac68f21223b8c0ea820e82a72c1c0a9839915de366c0258aff15e602d405980b70d86288c37587910f4a271c57b87691af2321c5754d9b87322bbc0598ae70096330c579439980962bcc0a98aff016a02dcb1a89cb1e361fac6cd8f311212054c57f80b5016202dc6f489c71396343c78d84f50fda2bdc3c8839915ce44842b284f90eaa)) (q (ReplayFast.packedGroup 6 0x11245b6808d2926206c50f8d0f100a2da4462c93b16cd2016003805f16be206c50f8a5b028634d2046c805011a0f94a498b5f082e205c50f8cb71d964c12402c08d07ca37945b644df90be08247ce9612891f137c181836287335f641b1434d8412105c38983992f861b44305801b27e65f12143c85f0da61c4a0bdc6110da651d2046c04900825794594836f327e205c50f8a111671010e10490f480831a34081949327e61484324403f84be37243a6403dad0e006a005c85f041e1a52003c48f0016001c0bd8ab3008200f4b0e89e113d2354c487808d157600fc0218a97050e47eca3b83ef154e42bc5494043807e58740468abb13d225144f38c850016001c0bd8ab3069a3e8c0218aaa869b0f4c20889ce808705ec559800b000e00f4021834c807f58740468abb13ce32140bd8ab30016001c01e8043153600fcc08841d15560d3667e9103155d00fe0058a9b2c3a023455d89e11aa627a4003817b15662a5c01f8a9f080e31a437d8cfd0cfe08bc5578c5b155500fe003817b1566002c7648a93128a010401f83e3100902364f48945121e05ec559800b000e010401e803f011a2a6cbbf8a97069a0a8411786fb153e20166d583bc8df73b242038cfd23910d36003817b1566002c7648a932efe2a5c1e983f507c620ac4168aa7153e1d8c74e408d93d225144f38d450016001c0468aaf069a2a7c4e783d307ae3e5c54b434d8016001c0bd8ab3007a00fc874981b15262a5c07595e2811b2514487800b000e05ec5598041007a425c67e87630ed60f4c5618a97139e3a4c2068aa680172b1c0bd8ab30082010c046800b15260d3455f87230df61e6c6938a9f008200fc1de836f15451e6e2058a5c8df705ec55986fb152e0f941f88a9f273a2a6a37dc17b1566001c55f87230df62a7c1ed8a9b0092019c5518aab15962aec0b2836f184e587455789e1289a354c27c8ff08df704c437d8f60869b2b1c5538aa31b662b2a005cac700162a9c003808d0f362a8c7908aca811f1c8c3b0400b800e02343cd817b1566010401f8abf0e46002c3698aa3011e11ec24a913b153e18241df8eab159624f430f9151155e201454d408f82f62acc55186d32d0e001c55f8723008200fc02180911c62006c3e18acb04021d844f089e922a2251454d894b041e292454f400b800e0234250879b008200fc0478a97118a002c54f40918db65752047c08d0fb202440478041007a010c670881d144a33e461582a30eba1d7c176834d0e461f444fc8924918b1254003808d0f36050c01e803f281610241af8a9b09ba07840ad8acb15464544463479b82860f9c1f983f907f62a7c54d8aa7152e43aca05408d9586205c021808c8df702e44fe4545881e359a1ccc6d52ee5001e00380430f3602365128c2b1dc22afa003c00710ba2b0a033c41500ce1d9c12e84711889002678c875c800f2b2c1cc8ac70082010c2a28009154e001c54d8399158e05ec5598abb011a0f4c1fc83e1152643cc54f408d87322b1c5538d0b08a22a8a005c819144a28746158c0926c65872004c399000e2a6c0bd8ab30016002437d400b954e2b1c1fc83e115262a7c75c88492121001e1cc8ac7000e2a9c1f6881900132894615848f2c39001e3cd805f159621745618091001600240468007147e287c5128d0f125a454461588352b8e24ec7e6961d0f56453443e880d12cd1e6e1cc8817158d1bee89c839987322aec020804310aa2b2c5618bdf09e917862f08ae90a990e66020803d07322a5c37d8a9b10aa21645658ac3154e0fa4cce8d068df70e6454b817b1566010401e803f0096215442c8ab715862a9c37d8a9307ea50847498aab120a1da433f8c5d18123634b0e9363153d1bee1cc8a9710aa2b0c42c8aa700962adc0bd8ab3007e010cb8a805d30e22a7c1ee937b130641321ccc17b15661dacc158a93159600f401f897d10b22adc55381f12f762a6c68383eb1bf505ee3128041007e010c0bd8ac70732197c4da8c2b0eba123e3918abe87331b0c0258ab6850f0a1c5618abb152e3b343d28aca850f2aec38d8041007a1dbc3b88aab152e51dc8fd83ef04822a9c62d8863224d05ee3128c0723dd054e1b897f4824b13944b889550a221e6c2ca40b78cfa3e6a05ad025169902ce3b99278813b1754404408b932a1652043c08716d902263a584f31885021e04e8b6480d32f1c5c98b6d164a66ac5de40638f4a2efa030cb891f322f0a015c05f005600f460b405f80c22c1c02f8aef00d22c0c0a98ad3016602dc312817b15e61b0ccbd86eb15b627244e38cc3134e343c57393e915d620e4940930508922a6456b4061959e017c57780691606054c56980b300965f3c5798cc315cd017e583815315a601a4581805f083a2b5c1e9812515c611845fb405f80d22c0c0a98ad3016a022c044808700c6017c030817b15e60a1c6808f950ed61dc45838ae730862bfc3d292c31c6d0a1e0bd8af3024a2b8c0348b0302a62b4c57596351392271c4d38d0f160e4c1441c8d0701b61124c208ad682f701a40258b02824b021c04480610116017c03180691606054c5698423137a2164c218fa315ce33f4575850b0c3e32e4890406982f6206450f806100c6021c044808b00be01a4c2198451a1e373c583406995f6049457f806904ce02d405b87c51d46304a092c12515b605ec05a86fb15c6) (ReplayFast.packedGroup 6 0x32266108582990f117cc454c6f96962d1c18a8b0c98930dc45574c4385420a8c61ac2ed152d309e138804f07c6269c48489e305420a8c7d282ed15a530664368616982f21ac30b43158a7a09c408b83e31c064a4c4dc880f1cd5054e08b83e3077d001e003815280bf001c02f831497f7017c5fd4c1580be3cba5fec05f21c52fe6003805f1bfd2fde02f90309233017c003891885b7017c00382da97d3001c02f8d4c8c77001c02f863a8b0f001c02f858697bf001c02f9984822b001c02f81149487001c02f8a42960f001c02f8d10804f001c02f80269607001c02f8c34828f001c02f814695ff001c02f8c4895f7001c02f969295ef017c00393c695e7001c02f8f5486f3001c02f83788df3001c02f86f895df017c003923895d7017cb464ae7800e5032571c05f1ba52b8602f800729f92b7e00397b295b7017c00390be95af001c02f8d6a95a7001c02f9152876b001c02f83b48e8b017c00387449553001c02f8aa8959f001c02f92ae803f017c00f401d800e017c00e4acb80be34c2563c05f2a7d2b0e02f9546957f017cc814abb80be632255bc0071c0d2ace02f929c955f001c8194aab800e017cbe54aa7800e2fa2551c00700be350a54fc00728a5254e02f800712a52a6e003805f235d2a6602f80072cb511ae02f846a952f001cae1499b800e017c4cd4a93800e3982545c05f000e57a252ec05f000e3892523c05f2ab51236003805f091928fe02f800728e128ae003805f20a1288e00392d093f3017c0038e9e939f017c9de49bb800e017c81e497d800e426a4b5c00700be26ea4b4c05f000e28aa05dc00701751fce02f80070fe5259e003805f246d255e0038cd892ab017c8ea489b80be226a4a8c00721f123f600390a09157017c8ba48a580be001c88d48a1800e432210fc007043d2276003805f21f92266003918290f7001c43d4013800e004a43bc00710ed21be003886e912b017c003906a9117001c02f907290e7001c439486d800e21b243fc00700be2fe243ec00700be2292435c05f000e2282432c00700be21fa04cc00700be0262402c05f10f91de602f889c80e3017c038466d80be2262332c05f1829185e02f88948b57017c4454583800e21aa2c0c00700be255a2b8c00700be3062297c05f17f913a65c486c3170d137e9938bcf1762628ca51873a899f02ac3e986092b290e663ea8e30869f201ca118360869b15c45e742639b4a1c52130c3cd04c20f22114d2350d0a3a5a101cbcf1762187ca518f4e833f48d494f413d98ce493c24e813c82f72d946d78b5c82c3550c5bf415f905620b433f877a811b2e2c9938b8c808348cca9e403d808200f4046868102f50236020803d011a4fcc42f82090d0250b4024841707320d32046c03d008208243058c70807b0104a168805011a01242aa803d08924fcc2ce81610e5a001c40c8d0b143e2a1c5d88b8127e2187c1b7908b129a3c5c0af8727018640ca0b0c4491032287c687883910ca2ec45e7836f2041057e40c8a1f143a343c6048839077a09c459f40ff90ba22aa01ec417073e00f404180410d02012420b80ff04c6148c47e854709ee16ac2c1819f074103fe020808d0092205412b8229044e057c4fe95dd01fd057e12b80410d02023402488150cce4bc42a4801b2d0e03fea5094b31ddd03de3408666807b010401e841702be27f424b80f7040602141a784de81ef27f424b86db0d0250b4024841709b2135442e834f0c2e021407f8179074e19942c081612462146407b4161a72a098a0afc681285a105c33392f131aa19a42a49665003648c4b43852f0c2e162c0b083a0807b01043408049082e2054267820303fa0214274866702be152401e44e98406021420b89fd069e125c26fc84309ad057e0af856b27f61de2267c0410d02105c26785490aea05f40bf812f01fe006c042834f092e1352267c0410d02199c20b89fd092e210c26c432da7ea021207bc0f72cca05e20cfc1610cd5057e340866d00db057c1d04041811a20140208049082e050c1bd84a10aaa0cb440d8a1f196e343c49684e909be133c23d84970932006c0368b7716ea1b0c4a8406d800e017c2df87d91036289c4d78a1d1a5e3024a75855506de40641dd935d1c9a210408d8277114226644aa806d033e3f3a4aac05f000e2284459881b144e26bc10f80ef0dd237144b444cf80be001c0a184df089221743ec8a27135e287c4968d0f196e136426b81e103fa0d5c00d87d310a61b044a884cf0dd22e9c539998491fb03dc1d044e99036287c4968d0f196e1284cc384e912a2017c40d8a1f1a1e53ac1bd84a1335e23f45378ba51b8a20e441a81a123a64ef247ec81b143e343c65b837b094225a441c883523a623f2274c05f143e343c65b94eb06de137c4aa99af106a473422d87ab12ce25a467284e892d31b0c5d3496780be259a4aac05f09be0dbc51389af143a34bc50f8d0f29d6133c41a91cd08b61eac4aa896794de2e94274c07112ee13a24aaccb70cb231bc02f87ab00e229644bb84e9174d137e50f8d0f10ca20e4267c05f000e133a196c05f000e0104024841704121a4c42f84df10320cb450f84491a1e219441c84cf967e2ef454384ce865b0d8c193848f09b25f6419696e10e2513a665b86330e5e13a42d3851092a32dccc348b7691fb017c67292f3277920165b6808d1a16))) (q (q (ReplayFast.packedGroup 6 0x2864bc28d290f4a1c6c41b96b3146a28dc43e886b13ae23c478d88f9000e26648cc8d1d143613fc28182ed26e928663d2837b0e360a2471d829119ae11240d98a0f106e5acc51a887d13ae23e468e8a1918ad09261bd871b0e5a0a24128885509d22ecc5dc86c70d8a270c3d28ca5146e3c6c4f88d2510fa23e412497851c760a440d98a19048a085c8054a1985ce11da124cbb30d8a1b1c128885517721e94274872d138628dc78d8d2510fa23e451a89e3194a0a2418b93c31f4a0914124846305d64f02300c0e501da30621c7d0b92a79094618b84e91cd20944bc28299001e5e141b784e908a2371c1ee87231ee624f449184430d4a27aa14cc47d001d094614c970f016a0a64b87955f001e09444148e6920ae621c1d48dc7071e13a48a888c70c022862577c86b19c12866414868b1732371c82b8b1b009e2ecc4f0895f2e1e621c3ec84e9143211ec256833b15dd28665cc8fd31765180634586c30d8e1b1450c912d172e11fc027860084a30a64b87957f146a269c499903904a21b0c81298b3174939a6007838f24da5e147b6829909d211f441583d3084e28645d98b4d2c1230f68a8893c94331b0c9998b1891d34d84a1f8a350d4a23c21c7c299071e371c91f8299071e371c73483170e4602f400788e909d25e14728847d187a286482d8bb3163665f455e438f862e13a4007845105323a7c1c7970f2f0a410cc3c4e9f89d266b4a8980b49b8f2cd43618b32987b1144823871d287e1a9c61e4acb9596312651a893a9433393436186c714de1c8c50c872d10523a7ca758dc7214a4c64c568e0b018e163c2c98c48943329bc5da8a1913f226dc5998ba5301e2e5a74fcc83225a3a7c5cb50a5974a53ac79d4317862e2f02474c8e921432f0c84fc795178123a67268795062f1b0c5db4299862e13a436186c70d8a003c14c876f0ee21d8c5cb8b3300ba2ed4695910b11d236f451a8a3b174a232449f888907823dcc58c909b809e647c300c60120350a662748317001e1b0c726909b172e17e405e909d0f4a411c3b58298a13b47f49b04299801e2ccc14c9417176d426e00787690eea2ed459987a5053257f270ccbc3166a5fa4a704317801e0c5c3918bc0862f13a470c8bc317661b3c312845114e6345c51a89e311e20ddc1ba8299178255344418757062e226a70cc45117661f643b787710ec62f045cc8b35208e386429e96831c96343c5ff8027051a402283cd737084e582283bd049081a420cbc0845d07920f2ca2d94ae875f4a144f083af1ae941ceba8889aa0df1264b354ccbb33638e4597452187e21482298c0570836453c2984aff8ef224aa4e1cbbd176a13d45dc4601918221f2290c2411995145e057801312ed0b163e28ff3268e42d43f28aff015d0b0e02b840f0a42021404f8517058609f4afd89c285870b0c17f82c48a431484300858a897f1dcc25f4321a0921dec81c40bb87ea3a3483792612382118c3328321017541bebfc8836a0d70d0460b5063ad9e365a7afcf5f2401417633a920120a32ab435e504d88ca19927d4c451001d05c67d48324827704ec12e97bf064a016c0b893a8a097263c34189f700ba07542534a718cca02ea192c25d0ed6107416182c7064a29c471d97b0a08b21b4670490188ae003a191c0ab014e1b7a110c21d04420c8a13cc87d120209e264cc81118ba34bc64c503da94a523281ac3e31841070e0e18af6a067459c8bc97d4a063082c9af50218eca60fa80dc1f107ea076ca08815ca02706140c4900f85ae0b4457b49bd884626f2804c6c316353f7e3ca88849f8b2d7458a8b97173225745c14fa3a14a074c6a1c1d107951b2e272859f0d96350a7afcf5f208a43527ced4e916ad3e5e78d98849eab01c44bb4f2f814247b485c41a38b6e481c0d14c8d9ee6003a424cb51191a6054ab8484792b6211c42485e693eb1a3c20f8c468f6b1de44fa87b49e3358045f24f158d862e62503ca071c713b8e9f5857a9d97038c5b44ec783de07a457b4eb38db650da751c0832d513a7e7bf8e6b940e3c92731d90d1161398612782909cbb02843234e4d8d862ee2442c5f9110a38e245ecac117862e64c478b1b17122cd402788bc9c875a545b24a2195462882712c45917ed0e6e1cd864a9c3b625c5a0487996a6551443c47e98fd21bb20b7c16f0af5381e08197189a6b149c69a44cda75a108c520805b1fd21334c1342b78a4a16ec2d982b7224937fe45b866c9bf7040c20286770bd537d63b38de988064df26dccdb92939256e24d895a9ba719c47594dc998f245926d9d1e50c9536be3bf874e9b57099c76d4da5820a5ac40424d9b84ba1db48924d798eca44924e6c9cd1d7d35ae55184b315ce12d26b3c1e91545353616b82d90229046608c886c9a8f2ef43388bc69a87167c2894d358f6e1d3a530c23d08ce2982698cbd316a20f6c5b34d2b82ca20d2693c131285e4e3a692c7cb2fa5344e42e849510a534460b08a0e99db20d48e88ce18f461e8430b4cd9978a1b0c5dd49138a4a1b045ed8673307e46943338aad0c9219a43b686bd0a8e16eca9e874d04ae2d5490f8b7f122604c465cd01b167a5b045b54957901e287460483e5076a255c7e5887c995728746978a2518563266b3a865a811724b4687893b106a20e435686ab0f5a1eac0cd84eb0b8e01c404548d790e621f243bc87711ad) (ReplayFast.packedGroup 6 0x33244158b9316da109c64f418f809e076a051c15901461f544fe87d300361f0c0c78855109a003c10187710ec60d3487481391896346c5684203801e05640c78bd50e462e4c42a8ba30096080a051c159031e2e4c42a8ba300962f5400787230146080e84b94c3105220ac5d88683164a66841018b3f05323324a518a812ddd080e1e9804f289603ac5ab840713d62db2051c159031e2f5439188550ee21d8c180884f0146127c87483c315a2080c11786fa878733f41e18c4a860305643b88763031e2f54391800f1726215442989fd06022f3c59f90e9104e2d5c5689525149a33f415d893509f2429a413d0e9080e346c67e9161280d0c0636081590ec62f3c3b88b3f031e2f54391800f172621545d1804b178e2db4b9c847d07ba5a0c4a19935135e2d5c7648b25009e3da46af40a382b21d8c5e78771167e063c5ea8723001e2e4c42a8ba3109e256c5b697392d0664d42998b570cce19bc0518ec9104e0084b6296da831f056442a903f031e19d484b816b32e6667c0d18f5e831f2f54391815910aa40fc5928bb10c3e063c8978ee51e3a2d5a0c7cbb10c3e2e8c0ac88551f322f54391903f001e2f3c1018ad1045e1bec9bc8b6c82b32e8c0c78159179e0c0442c888d2966277c5d8861f1b61277e67e909708461dea446c18f02b22f3c38d8ba3009666bc5de86250cf702f472343018096063c0ac8b9317b22e8c5e38b25259a02f4a598e6b0fc5063e0c78b931be62ec45d1804b178e21645ec903f2f1a2ef20c7cba300962f1c5ec830117625e345de84a117aa02f4391818f0cf62f3a180c04b17aa02f43918301335e2ef48bb862513c90c065ea8723017a2e8c5ec84a100964b345e383010cf70a648258b3f13be2db2180cbd5017a012c5e38bd9150e2f3ca5987e3140a280c50589d713c627b44d798911882316417583010d8227f4375830d1d8d0c06ae9924c82b30a6459f8b2502b22e4c0258bc7174650845ec4159964a2f6414c8b3f1746012c5e3885902b22d5c48884192dca003c7408bbd19fa3a745ea8bb116da187ca7b415990b2012c5e38ba3164a0a6459f804f17b24b341bd8e81177a2f540ac909719fa19ec20684f916da42dc63c8be482b32cfc1f7837b10b22ec430f928101d6340c4d6944b092a103446781e102b2137426c810d06024fdc1e742998ed62234c158b2505322ec402589bd17265eec5ab9281135a32dc49c89c732ba33245b6800f08964eba446c2991762187c5d1804b178e66bca9589b1187232dc4e48ebf17b25ff442a905b2d150a6653c8bbd0c4a012ccd78ba30ed639fc4de8b932a5626e461c894513922234c0d977f16da0a64a8b4a7980961dac73f89bd212e2154cae804b0ed6340420e8b5708222db44de8e7f33422e4c4e888891bde2e02446c04b178e21547388bd880ab0fac144855500962f1c5d8861f15fa03ac94099af0d8a1b1ca2589ad1f2a01544448411111a2db4bef886a943359a48a88a0319966662351cb2117862ee45b48b53276a12368a889b0862f2f6c5e98bd70e461f1444141718f6e5caa01cc0390d4612340b8885900721a8c67987690d4d00e618b86a304921e5405e803902e21eec35c9023208e24ec38e8a35146e275c4d389f10f16163450c841923564c14b6c873909f2036c2f4822f0b7a53b250cc6a3001e0c5c12490470e3a00e449d8a2f29d6591c05a46a382e200e418b94eb001e1c8c3518ee5225e02d472897608d4700e48118171062e3e646e390471a5628d44eb89a72c1e4c9c05a822f0832669c1d14039862e05c436086a3083228644318f6d1dca413c6e3803904e2411c007836f2c2e24f44f094a50f86214c23d903520122c6250cc6a302e25b9434586a7862e092405e87951892278c3538feb1e291a9eb7d8bb28d4702d4007836908ae0c5c3538165208e1c7450c80bd0d45286682380b502e2003c1b48df3283a00e47cc83a91daa2ae2353c0b502e21b0442c800f22a2278449e83691be60c5c4de8dc7091a44bcbc28ed50e4609c4610850388f64cda246c0b502e2003c22b831704923f045178c95146e27c43ca80bd137a371c8a88a0313c212847c48be51fe60cf424686a719ed12c605e8e76863315fc326417184a221540b882499c9a2f0a0b8c1711b8e13a418b8795068e094442a80bd1f523e220b8c25110aa092482381710d862f0c18c80b5083a097418b8c49134e278c7f58f150746290406d98b8863313a41bd81710d86189418b8d070e4628bcb1b8a0e82e30c645d986c50d8e094442a8bb914de092482384e9062e1e5441a8a35146e24cc78d89f11efe3fcc5cb858f2f9e2c6425880b504ba05c2258c1f107d629e43118aa282e31dac20e97bf246205c218cc25110aa2ee418b879504920c5c1288855017a2ecc36286c7177213a441a8a6f051228dc51d8f1b13e222247f99347042e3dfc2c782eb172e091cbe788f511f62c64435877903e20cfc18c846509610926144825110aa13a438d8249335a02d43d28c0308c228d451b8a2f2d66275c4f18f1b233234746c093510476140c5d986c710fa21fc4be8a192fae09e43ae4a1989c621bc1b68a0e8a07278c31286cf155623c413c836d11361d72124c25110aa13a4124822f1f52140c36191331785140e6528bb884931074144825110aa13a412486c30c4a1b3c3668a731786)) (q (ReplayFast.packedGroup 6 0x15da3d8cb8908c62e645df87411786187c3178bff14e62154bfe8b351d922c6ca82804f07ea36c44d48c1f0f5e1ec44c480712b591d065d980391d511bc65c48b4d0de22efc6018a3513ae1d02378cb89169a1f64317861f0de2341c51a8c3914861a0c825984d28fd290e01c98ba8e832e647948bbe88c718bc2318bbf17fe32f2231c6f1083e2e243ec8b9914e618bc09d8b350e822ecc01c861f1ba25fcc4d88d0f2e6220e4393846314191d06c179157146a598a378cb1b0e822cd456286f094434dac58d4a0d8c3e32dc687892d1ffe18cc41c893b09fa0684336861710e611d47dd4a0bb0022e6421281430c5e490c65a94eb176600e43b18dd1335226d46158feb178128066698b6293bf11247994619963618643a08b348c3318bc5cc8619119d176e31788592dca176c34c47418c3e18bc5cc8f3d177e1f643a08bc5137a2e2409d936b16991d0630f8f3d177e205c78b8a1f09f2372c687969916991bc65cc8b1b14e61bc45e2881707f6287c5128eef196e30ac3d691bf15a51bc65cc8b1b0c3e1f643a08bb30d4e476c29e97f31bf226fc5028a350de20384393918b23a60de23a0c61f0c5e2e6479e8bbf163629cc467861916c6309c3a048cf8c3e30c431a89a70e8328d467f461985122c6c20380fb23923b6c1178b892cc6352c68c45dba07e106441587d91ab63a7430c89a719e2176a30cd03f083220ac3ec862f0d721da451a8839089216f22edc00f0fb202f430f87690c3228dc78d948106de559c89585da8c331f6441a893b2a2a2c7c2edcb9d184e2ce22dec41910562954a8d839f119e1d0c193825f2e6a54f48b88ffd010a02a42ed86190e8216f2467d23300fe5c2a446cb4d16a62c345a38b49169e322c73a47e9962a2c5c58e993d2de91a4661d8a0f0f161e341ba85d38b26163c1688c188adf2e345c78b5b165a0dbc78c45178a1a39ca180ce75176105ae33a886302d6068c414428f851e5b6a14ac8651341076e2fd8071134107163458f9082b31c6c5488ec0814748d432640698f7a3c3202ac04b178e028c14a830116da0154cd78bbd0c4a01a4b8889bd164a3a445c940698096028c14a805506022db459f81c510aa216428b806880ab0a540ac80a30cfe229c14a80a3026e21645c9885517b219fc180804b03b6367499e8b25334201545ab41db852a028c09b885910aa0c040ed8517ae2a3e720edc295014604dc42c8b9310aa2f6459f834706022db4138804b02b23b141e999a103b50c0614a81590146012c5e3898f21062c945c999a10602145c762867f07a64fac2038b570af62ec430f8afd250203ac36089ad119e284c0ab451781460a540ac967d00962f1c0518295131e2c945de8625335e056484199a117262ec42e98afd13922d5c4d38c39080e4c148638a5501b60434b53813e860305648418b9301460a544c78b2500962f1c42a93e11ec63bdca618bb1335e2bf45ab42998d2e3cb214acbcf0e360564051804b178e2a1c14c8b25060219fc34599af177a2ec4a75829516da420c5c999a11d1a2bf44e48b57134e30e4478970f080e4c1481590c7216631acb7c88550ade03a40a48449017a52cc510430185322c945ea8bcf02b2028c2aa804b178e2a1c7a38829105e2f6405e94b310b20f4c5c999a1060210742088b5716da01541b3862f069a18ac31686910c5e0d9c5e78bd929662f5438d8a870c9e10d46a989ed1d9e38347f98c41042e145a21ac9e1140635ec7d28b09078721bc8be434d8e3625344778b0111e6495c4f08a0313e20c44271891d1f4a2c243cc82c48603056441488591e8e52cc05e8bd9179e511c6c691808533056405186972efa5f3c414882f017a216420f9446852b05640258bc733564aa45c9891116ad07160ac94c30146012c5e38a8704e220a4415867f0d161a5c1e999af177a2ec459292a9276a045c5ab89b1137230e44888cb7125a25144e48b9333424c1431992210d56054c1de86e7018e0714272848306e2170446b415981461da43b794b3179e1c6c3ba8b3f17b205645b68bd517ca27846a989ed1fe61ce42c98ea516ae02f462080fd13c628144f4894504e22a1c8c087e510b2106414a815f274a532c0078bbd164a35341de41db97262db40078f6f08fa64ba0acc0a30ede1dd43b4815910b21034824815f025704ac24a8859009641da0acc0a30ed22f3c38d876f17b21dd459f8b93068e05645de862517aa02f4a5981db2b1628145018a01141a275c4f189ed1112304c9a38267249e283c39c847b001e10d48eb4203844e0a0a0acc1591046028c3b78b930ed22f3c38d8bd90eea2cfc0258bc717aa52cc0ed958b140a28344eb88890e7208bc71d83a3089241d47c08b2482b3028c3b787750ed2056433f8c6903b702f4a234159814641240518bbd00962f1c5928625335e2e4c3ba8b3f07ea66843b78bd9068e1da45e7871b150e2f5405e94b3001e27943f4958b206615042fb8a051402355452140a380962f1c5d1815910aa028ccd78bbd0c4a003c0ed8b3f04061d8c5e798a32a56513c4dc891b04ce09c4467994916da2d5c6348edb18ce2e4c086818f164a1a3c8654203801e2f5402580a3177a1894cd7815910aa080cb878b5706d245dc95a420383b62cfc0078bd51746028c5de8b6d06de2fba0edc00f01462ef4312804b335e056442a877119f6) (q (ReplayFast.packedGroup 6 0x604c3589ad0f4a2224a5c953681af057c412885510b2048c33f805b10425d74231861f0c5e061c24d849d2d220d9451a8a39078e269c4d793f908da18d493f80db01ae03620c3c15f104a216442a867f0246118c019862f0796059469580bd0302140451a8a3714725d14a69931113ae3c6c4d793412c0608bc7fb8f2530ce2e6a0afc67f0246118c16d815f210612543bd82b31b4e04e415799bf300e3bb20afc463024619fc0b282db030202f482f861f00661404cb193110c6a34ac20380db146a057c14889d7136e08bc0c342db801e19fc091864f075200cc66482db0db61b74330884f308e346c14542db9992003c33f812308c6193c1d4803305b65a1c24d882705150b6e231867f1992059482f800f0246193c1d4803304f616fc3e98d130516101c37d822f1a563c0c51a8a3b13ae2324444808d0e7235dc58e8b9b21362cda145d887087d09ee4ad801b14fa04e4141866f004a15320c3c7391735060630f862f04f611b2091c683325604c4209862f21d2048c2538bf10bc2423a091d0e910aa00ec20981230d0664ac09884632f9e215430f8033017a417c6958165146a28dc51796d913ae278c78d89f1124217a42fb8d390fca52d439c8dbb05da0a2c73b8b39268e27e410b86c70d5a15c40c3818105b50a2e42a80bd165a2e34766828b187e2d143ad858d1a3614cc423446388c6490c825446388c612dc30c87691fce420c2038b8f16262d149408b8d134e312230cc4b708c600cc30c89bd0a511866019862f096e118c30c85292106667c74e800f1d0a188498c94d3165e0fbc74c462196a664741f78b3a8a535ccc5c744b788c600cc25b83d31fce14a4bdd8fa9107228e44d7861903e20fd4377919b167514a625b83d31fce1284231996332424dac29444b7896e00cc231862f080e3f9c07d924f001e11ec99986198a522c5225bc0330942118c317957f146a28dc4d38f1b05ba12dc2088f9532423dfcca844b7894200ccabf8a3b111228d44d3862f001e557c75d9075161a544cca844638c9e0ea40198cc910aa3bdc3b1912f1ec620ac87483d3001e10fe3178ebb1d3250acaaf861f2afe28d451c8a3b134e23244d7888906f233c43198fff1aee1b1427e909b161a00dc889976f15b50de61bc91051dd50de61b4861f1a0e118457e9369146a28bc4388b0b162a03944d38921047a08cc7ff83790c650c8630f8a35145e28e44d38921135e18d43568e8d2352031407742f9946a28e44d389af1cea3a345a397c916190a665a284071851099606281990319054e5a08d0716b500ce1328b4d053200cc0a989bd2e2228845c441538c3e09945a6803305321da40a98bc3166a2f04a3f951321062e22132c26502a600cc14c876912222e2417c8bc3178202f43ca8e1884cb00cc14c82f916c65c540a98bc32f7e19fc6d0909f04c90be631780330532101c7f394fb00721da46c68da102a65c5458d872d17861554539891117123ea441c8a35146e28bc51d89a71242222473998b90d561ab4272859f01b603140cc851107465a9c4b78977045e2cd44688071068e0fd43d6935905f212d40df843d03190a660a98bc3006618bc5df82990eea2cd421f846316c60c845c48fa9068e2b147794321880e21644698edb06423192231c43f00660a6430f8bbf0e36054c3ba84b710b25b9420c815f274a368400780392f5510fe01982990c3e2efc38d81530eea2cd45e187a5169a118c8ff8b628533054c5e18bbf0f4a00cc38d861f05322d8c25b891110b22d348ff843f166a3ebc7c98b1b1bb2368225bc15317861c6c3d280330aaa29cc5c488351b76382c51a8a370a0a14341b88373000e275c4f18f1b10da267458488f50bf63d043f6834514350a6630f815317861c6c3d2803314e6118c2038d8d12220a647628da117122c6c41a8dbb00723ea451a850511e25acc4eb8c391a3a31ac86382190229118e0a98bc30f4a00cc5a68463096e28d4480883c896f19fc5a689d71d9a607c59a44638c3e054c5e1871b0f4a00cc5398bb3007210fc6ec8b1b0d2e64ac5c48c0308c2382c6dd8975146a28bcb59836b06da14144f08a0313ae24844398a9916121ab40c0887c887f1c6c3d289a31352269c5078c25146a1fea132cb1b007247dc98f415380661dbcc3b88550c5e00e45d980330ede5df44158b1b04ca0f4c5c48153080e2d34b1b991282a72c6c5d9862f29f629cc5b18c1d022e4c7cbcf97fd136226e459a935d196e24b44a28153317239cc35586ad077a121407080e909ca0dc443b818c84cb53ec4318c7f087e2802019c03308c6282c3a080330d0664ac231403384ca2f0c0198b4d08c618bc30f88592dca1a640078bc1096e18645b194f71fd22cd225bd82519825412132c46300662d343178b1b173229cc3ec8ee51f322efc5ff8b350e36013c30f95051e9e36c44d189a9046a1ebc4c486211fde003c54f89988067118c1328b1b01d6187c9828033135a44bc49c8b630e7e003a132c37b119e2f0a019c05b16362e64132803288c72e242318b4d096e30c49b444b788c61bc45e18b4d171218bc42a84b70f621d8c82d903914862cd45b189b9128a32323d8c62f08c62d343788bc3096e1d065cc8741177d12de42a86832e3a129c0078c3d2e6d118e3d88b8908c62f0c3b18ef710aa5ff4cb9800f2e6e114449e8d0f096e) (ReplayFast.packedGroup 6 0x1aac07084e50b3e063439689bd164e0c541f18271155e0dc41de418d806600e430f80cf00da04945a08b4b263e26c449686ab0c5e32dc319859f0c6a03a40708d0f1aa65fbc9598a572d462d3c4a68d6d09ea0dc4acb8be91f3244045934125819e01b40928ed50e02003a092c0cf00664a044d18d2f007218bc03689a7146a341cc2d89bd024a390c5da4125819e01b430f871b1b2a4832067c06d0072187c3178b0f161a0d9c0678125163a1fa438d8775129a23c44d88a3509ea341cacb985b10aa33ea092c0cf161a01b458c80390e5a26f49598e891a0e14f409240cf963201b401c8033019e035e3918b1e819f187c5878a4f161a2c2c76a80c504e20d9cbbc894d102623c45078f592dde26c44df89a30a7a210435591132ede167c5578adb163e237416a82cf15ed03161b397790e3642f4120894d11de204c50796ef0a82241c4d889e1184a24e44d1850d1082646cbb7896881770de4478406d8752187c019862f01ae00e4067806d0d3204ac05d8855031a065c51a8a37145e28e44d38c39124226bc31a86ad0dd252441108c93018a06ec7a490c715762c743d28310832f063406780bb10aa035c036862f0d3204acb48418d819e02ec412806d01ae18bc0c68a55032e20e422483a12ffe04fc8f6838e832f1cb406780bb10aa035c036862f0d3204ac2aa80390c3e00cc51a8a2f1472269c49089af19e218d431986ab0d5a08840cb80c50b3e13940918727155d063639680cf01ae01b431786990256155401c818c823f4b7c31940bb81ae01b431780cf0d3204ac2aa8039023e101c05d872d031b55fc092c61f0c5e28d451789a71872248467886350c66654435586ad018a167c27285110e460664557896f11e223441b58375161a2d2c859818c8177104420380cf07a6035c036862f0d3204ac01c861f006602ec007942b325a345cbd28f8b2ec60be208fc0d700da18bc067869902565e0441587690ede0b6c05d406d819e104c34b806d023e11247d48b83092a216426c816919e9047e06b80cf0d2e01b45cb814300720ea430f80330c5e094c41c8eeb146a28dc51789a71872485c4908633218e1b2489886ab0b3e13940de811f157622fc4b8812506221442129c0cf0d2e01b453380d7172e050c01c861f0c5e094c5cd800f0e3634244d8917f0a7e20e451a8a2f242e23c44908d5522620da48b38a9f2f3101b6067869701ae00e4019862f05a601b416e82531c8a59c216ecee91d7d01b6067869701ae00e4019862f089201b442a885900763afc4e4921701b60ad4aaf406d85a6033c34b80d70072187c019862f00da00ec75f89c9138e269c4f192171a1e33c441a808b05ee5edc506406d8892104c3ec800f08ae11441298b8b169e1254469806d09b10b4e06b80390c3e39d44d189a7124228d4356800f107210dcb7a412b90b25e0409542538826130401d41238c3e20e47758a35145e28e44d38921135e33c431a86330d561ab464998a51d7e031427281bb0a222abc4b788d108ea21ac13285950f8e0b4c44140cf819e035cccf812304a6557c14cc4491f5238ec117818084a7667c01c80331cda271c1108ebf001e557c2288407147a2e0a0cbc4490072187c01982211d7e065c94084611626263c5c14197832e3a3414c4197887e399c06d82b5168e263c58640cf8246035cccf80390c3e00cc3178839146a28bc51c89a7187224844d786ad04423afc0cb8253141e033c23182dd080e28f490b8b831dd6036c74681e128f22c52231c72d007200cc940836b087e33947398c4f314a2aba129c1970e5a048c06b999f107228e44d780330072088475f8a351872269c12982dd25020de421fcb19131e2e5a1bcd17f19ca13b473742dd96962d1c3b48cde84a700cc06b80390c3e048cccf8839145e248435584ef147226bc1108ebf0d5a28d44d3862f080e28f490b8b83172e1c8c7758633314a03140ce97a512d9065e01980d70072048cccf8839147226bc110905f032d088654799a8832f035c01c861f0066048cccf8839145e24843568a0f019e094c1d482dd080e187c41c8a2f12421ab406786ab147226bc51a89a7146e3bac67886350c66324cc5281970376036c27283a3045e06041908aa31166234423a886b10da09942ca87c708fe088216ec839147226bc51a8c3916962d145a790c71a9e5d6cb5986c91575094e06b80390c3e00cc41c8a39135e28d461c89a704a60a2e869815fa2fe3394737871b09d9048ea6680d710aa31a4aaf800f007200cc3178cc91e8e4154c43876f06f250aa06bc3a90066193c09180d7333e057c66488551e8e1dbc634828b001d057e06b999f0246118c317815f303e02ec20382dba39208bc16d8181971e32945c540bb81762e3c5c58b45165a090465240bbb10e187c0198181146a28dc51c8a3b134e3c6c4d7888905ba02ec23093852a6e36a458540bb961a2c9c52b8b4f03e20d1c3d2902b0dde02ec3f24181906a20e468398b12971057e06b999f0246118c30f862f030e057c0c0888d31e211b20c0c411105e187c7d48839146a269c31a80db052239841558c67249e042c4ad849b0a9640520afc0d7333e048c231877b1b1a060206bc12308c618bc33f815f10aa216441280d703024724117818705b73ea4c314187971e2e2c0d48b82830318bc0c0888d1689060630f862f08da))))) (q (q (q (ReplayFast.packedGroup 6 0x14c01c815f0c3e107c34b919f1b3a5a44a018a351472269c61c89af024502ee043803300da0114029803902be003c1bd862f017604eca0192b9318a2e0a05dc61f0c5e061cc62865c810f00cc036804500a600e40af800f0c3e5b9406b8697017605e404392b906de38a45cd417981760114b7280d70d2e2444019806d00a600e40af800f0c3e1dacbc68b5d165e53dc5ce40bb808a5b9406b869700da014c01c815f0c3e18bc05d865c81af0114b72891110b200cc03680530072057c007862f0d323ec43b480d702f205ee5b28d4f161d05e61b78e29163a2cdcbd78e4282bf003c30f862f17722da401d8b2130f235b448896e50e361a643b48bca8247385431a86e9021a036c0f0817881af2d845378bb521a602fa029c04510aa014c7b180390ede2444bbe97fd06f601b430f8033001e022e0458a351a2e2e1c5ad8b13171a1c8c6b6408b958218bc49f8c392d565564c61985a80a72154022862f00a6022ccb9876313f5022e029806d00720114bfe905f02ca05ec00781650c3e539c1b78f592ef2283c479853d13a6268c48d891d17362cbcb0d8e672262459c3f94053801e01b430f805320be059472a817a80a71d8c0228ee532e62154764800f0c9e5ff43ec806d0c3e00cc2bb879101ae0dbc029822f0e9613e431996ef13461c8c04540d780da2b04007803316b62ca45878b5d252a20d40f893331dd628d451d84810d8a2324444909a80a72b0430f80c5019e014c58a90631705033e5859625165903161b78907120a2844045cc092d55014e13882a1198e013c5898bdf2da10116036861f011603140228b4100a62154cb987631ec620ac3418e51168e0f4c5868b510e462844b77890712be13e4a8e89bd164e09c402793670e95014e0228b5300da2d0452b80c50e5a187c029855516a2541c39198ad1e7628bc507858f0b260dc41b98aae80a7534c022c0c5008a26f4036808b24863b5442c81370c5e187c40a8d95223e003c22b870111263aec74c8e85161e03b407287232c8e5a24b778a2f125e14dc71f88a4808b0314045806d0c5e0114cb98d950d06048ccbe942b01ae4c82022c0c5011601b430f8033032e01140a18683007661340298a5b0246054c5ad8b2916ba0db41b58369146a28dc51789a71e362484bb793690c663ffc1a18be880a7014c1ea83d71659014e327957f06ce187c51a8a37134e2424499893f11e23c6c65087250e4e014c5c18b2d1ffe0d0c300863480a70d9c230985101ca21bc44780cf05ba2cbc0298e94808b065c062806d0c3e00cc317881532fa057c1b3911f008a035c51a40458c5e187c6838fcd106a2e0c5c78b1332be1e443d585f9241a01144d4822f182a26248b1874c832f0314045806d0c3e18bc7f383d3024a10a4144815f06ce035c51a8d071f9a20d45318b13241a01145c787ab1829035e1b3861f134e23c494080d682bf054c6be96a4824b1da401d9711017a04945ad9515334904961b399711a0e118451a8a3710e223c478d822f0e461d249a18b38824701b4062808b15aa2d6c3419973309a2da4594951316cd033e45f86c50d8e21fc090923c818b0314036905f1b2a187c4788a351e6e003a062c08b0c9e01b430f80331682295cb518b4f017e2d4c42a8f631ca25f8205fc61f09ea06a43d28ca5146a28dc6878e0b1b7608644f18f1b06220dcc282850d002621bc5848435132a21fc3e286c70b2a44f2045c06d0c3e00cc01c80cf0286022c05f87d9018a048c5a08a572d462d3c27a87a51c5228d451b8a2f227a30e455383111932171c420887c8247187c0918a35145e28e44d38c39124226bc67886351ce6444c70a86ad0dd2313c0af81bd11e25d8c132836b10ed048e68384f514ee5e3409140c596c22d2c4e190d32f9902fe04580cf00da187c01d80bf018a2d845da8b4b21a62e1c1b38a0f2f12268c73a8b96818b02fc067803b011601b401c861f0066049406280191d5226c4c328a1114a1031642a861f032e3ebcbc48b2d17162d6c53180c4832f187c5cd8b5d14ce2e0c0628f99165d03161eb80c4824b2d3cbbe8ea9168d02fe067803b0116050c036861f006602fc0928a572efa06345a34125806600e430f8d0708c24da47448a35145e28e477589a7187224844d781e91ce61aac3568e6f1ed262942e3828b0bfa5d8c4cc88d104c902fe5b08b4b21a661d2045c0cf00da187c396808b16c229bc5a5812500762154bbe876320b62e5c05f8b3316062e1a092c08b169601b45b08367019e187c05d8b871a0e28d44788723176d02ee3ec98012a11022e0928033019e050c01c808b2fe600b40c6408b80661cb40a1806d0c3e022c01d977d0ec62d7453380bf06ce2e0c6838bdf146a26c44e389a70175022e39681430066022c0918a633002299a091c61f024632dc687892d1b4618cc8e591d30d5613947aa85108247187c4d889c7024618d44d38a351f06472cb2f4123938e1ba44d88e15037a45fc29f80ed01ca597c0f9846711ce048c393886c8117187c9b48e891a0e1184016808b146a048c4d889c7134e0de2092c0cf028601b401c80331682295c0928b45031a2d1cbbe803b2f9e2c9c1a38848831b0064bc68bdf13610496212980118ee2d1c95c803a819f01b401c861f0066033c0928b4114ae2d2cbf7931f022e4acc4d889b9196e24b44a286350c66) (ReplayFast.packedGroup 6 0xa343b18b5b1a0e28dc78d80e2851b155425c868f10524b1c146877a89732d7c0198b6c809b012c2138b29083e2d042128b5b16da12e45b4996f16ca0d1c23083d316c620e451a8a3712123c6c071857b009a46dc11782a481c72da405e80e289732db40198b5f0d1e3d1a25bc7711cfd12c65ae87d90f4a11b605e89b688c7012c5b18b6500662d7c9f08b6909ea28bc4908a3713e23c6c51a89d70f4a15545ad8a5b1a4a32948cc843f165261ec5a0824304762d9c162cff301fa164c162443f80662d7c9f08b6909ea28dc78d87a509622d6a214c271206a0f8c027893d1282248c67c8c2b08861104151946903120b4454b43b795062d5422b883d146a28bc4788c950c5618b422195f103120b6457d438f91e222521a4d1e9175d0c86b02990085f3169c5fe416d937e28d40b642dd9452222450e8c09090a643425742db8fba051c0dfc4ad037e12d2143c67d04120a1a16ac3fb21750b4e1f08367143e333c1c98a291112287460483b72ca63f8c33680c322dd083e875820e859f125c24c801b0972479464742cda4aa1c1c34e42c386ce48f2145c3490133026449542658c221a14a9196e123ce1c5c1ae820122d1094e3b285250d0a184411c858b04b6016211cc685246a4472110c2c306aa006a0ffc58f0d5507ce200860f0c12327473c41bb86be58a20d4c3b103f227520cbc1ef1dd5061e0198b8500be4f840c0c033170a060433a8b8700962e0c5c4801913624544007418180be0604596885532e620b45c583d3048202344ee8939152a003a0c0c05f02f31dc47a3405f94c6012c5c48b8f035205e45c5818109ea1c6c3d28dbb048608ec1208a35146e28bc27c8b2d126630e478d8921030e2e0c2fc89b71c6e142427f8f7f0f961f2402f4187971200cc5c28a63303e0714be78b5b07a62c4c1b38fc9276a382c5c3897d20ba1674336417980962e3c0d48033170a05e40c38ee31481061e0258b8f171206a40bc8033170a0dec5c18197030e412c7d54197832e2e220d4c033170a2e2434586751706065e01c93df170d05e65ad819700962e240c38178832f0f4c1eb8fb91659061e5c78033170a14940bdcb83171a02f4cad417980662e145ad836706f6192406d955f232504a62308a3512664e841f589d71d9a1c6c51d88890e6e259c89184ff048608ec43689250252185a0afcb5101d62c7a077c0c30775026e00d86d130f9022e0ff812d02f9021e00d86090da25722036c50b1fc9014e76e8ed5164d01165a58bb5166665bc5c34033809601b40228053010e00cc01d8b21011619fcb72890c8117014c036803316d2021c022861f01164cf459d8271001e0dbc05e8bd10e464444a52408b8066014c5cf861f179605946d84033811600cc0438053008a01b430f80bd01362e748368b6703522f2499e805d167209c407785291a7650841ee8a05163e269c3418cb081df021c022806d267a022c92185da8137014c045806d127628dc78d94810066187c49d8a35134e04ec4f1808b010e193c022806d26322f9405f8b9b267a2cba045c033010e193c029804500da19fc68296e501162d6c5318b2d017e09c45c597150ed2016404d8533017a2e34ac3875e81170114043867f2dca022c68280330d8e1b14029806d0c3e3ea441c8a35146e28ec4d389e31e36222409d80ef2e2a1da402c8ac1013614cc05e97f70f2a187cc5685930e46562c5948e0b0ec20dcc29740ef8066187c7d48839146a269c51d888912120114043867f2dca022c682864f00a601b431a80db01de54dc5b294b5166e107c1ee827131c60e8a077c61f107228d44d3813b146e3c6c4eb87a501de1b8c0af83d31e9a0e8a0afc839146e3c6c30f8a35134e04ec07787a51476222425a87df017e505209dc031005a18e2077c7a51e8203ba091c5951e1d03be59480bf8e3602fa06bc5c10b965b6205dcd3914cd022e0078033010e014c022837b0c3e02ec0a1924301163afc3728c930bee048c41a913d146a28dc51789d7134e27c44908cf10c6a18cc356916709ca062c0c480ef01ae22cc45c8a2310da201411c8738824700cc37285f71d7e011420f808724861a0c1bd806d0f4a1eb43f081231706299c68b8321235237fa091d19f1b3a2e2c5b28a2d166d02ee0078033010e014c022806d0c3e18bc35c80bb10b25b9405e867f02460b7444284490f220594be085bc82472d745ce836f0f2a253a05dc00f0066014c022837b0c3e022c75f86e5192617dc05d8a35146e28bc4d389f1124233c431986ab0d5a459c0c5818901ae1e9405e861f145e2484356818b0d5628d44d3863309ca459c6788123159e185c390847513761652091c61f145e2484356818b0d5628d44d3863309ca33c422c8123132a16542b893c082471cb430f8a2f12421aac51a89a70c66139467888bb00260c8411c818081af13942888aaf12de25dc23a886b00e216543e382cd0f5a60b205dc0330bee17a4007808700a601140368d17106a4744b4891cd16b6298c5c187db0cca4cf41b7867f0ed228fc02c8ac1165a16242998ef0811739b44e340878072003c04380bb01162e1ca488ee71a2d022e05d8087006601b402280530072057c007861f0116035c2968e1702f5035e022841d017601b412e857c811702ec043803300da011401c800f06f6187c04540bb8176021c019806d008a)) (q (ReplayFast.packedGroup 6 0x23aec868485267523465da8e711735134e2dd84d2919f1894941865891773cac0c348b383a20832453cb45164e2c340c78b46914b2d345df8b3524f62e2244acb8516622eb45d38b9528422c5a446c533291249345dc4885801e2dfa441c5930b1e3062440c3ed25cd21de1ad830a90930f349cb813e81df199498d40c7818e03ba423c66f04ce592a420cd331b2d20ae0f88ea10dde1b04b0648278ce64642412d6651afd208e75c895b02621b6ccdb4733901a1ccc6b248218a92006a3fdc10329891fa6c52850e8fc359bc32d47df86da21ca3eec89917ee1bb23e3ca1d181237b4b2945678eb21d7c392854280a31c6c50f8d5318b609045128989199e32dc285856700a20fccaa58df10c75159e38d8a1f1aa6316c11d82431baa28944c48cb70a16159c2d28a5c8f63142c38d88171ade287c121823b12311ebe10f86ee8f0f6354b32476388ce1eb4974474b8f922a6a3a0c5f723111c863d08eee8df721bc51f46f18f46116444046e388023ae467384d5027245c2368d01d13f917be2f787c90fc51b2e0e481cd218d1986a2c8d648cbb15cc50f46238c2219e4c3e46218ce244da30cc46100d607ac3118fc91cca0dac49388f7048d17fe3448405188d17f68068e5c8a2b0d7c28a45db8c221d9440045c7995620722e0c8670c12183c00d93f32d0e125c1ab956e8b7b0d7c20a84d68b3b206c5138d451a42342a1e7c401193a13548b881d1014e080c1e7458d900a23aa2beccd11cb915de1048689053e4fcca49420f90ce083a298c0db0e9a13e46b2452d82066654a6782271db514a66f2839e8a03012434685312c990886346877304410e2639c8389106d13be242887e88d7068423544ed8eda229a146d1a905191306492834a89731c9c43940078a0a1ccc0038a0e887f00cc02a414f9b660e820a4c0810ce25092071c1490d0a19cc0a78a1d01c5053e5b38b6d16c62d840268b6b12425e14c9d8a5b0d56163c1a1881682932d9c0268b6b16ba01e437086890ce22c3c5b0993b087e1f640a4814f1a5e1cd439187cf096334bc8868c5d0a7a1d74507821d04f23a2c64d801c829f1f64c9d8b6100b62c3c3708b5d009a2dac4e98a1d130614f43918c110f9e1f345a08b6d09823a2c40e8b2907a6019c1af8b65264e08bc15e8267289e4a4c367814f1515052603c867116c22d745b38149136a05366158ccc829301e43388b610d122d745b384ed09de12e4258993b16c22c3c5ae804d16d6287470d8ccd13ce2db440e814d02922d640c2845b115913be5b08b5d0b1e1c8c66689e113da2db43d0878a89db2d845ae8723199a27844f68b6d0f461e341688b58897301e43448b0f009a2dac3388b61087e1f64c9d86e116ba296c03889a1097228744c1853d1c3631ac2ff8565029e2072260c04d29622daa25cc0790ce22d845ae8b6709633174666443f80f219c4026955c80f32d9c0268b6b00f22da46db8b6c80f301e45ae8b6316da10fc42e804d16d62d9c40b8a1f1a1e20d441c8d2b0f2212c43b3835f210112c60268b6b102e289c4d78d45144a30ac4c48b0f14b62ca4801804f28d249246908463a8d62bba21fc04d16d62d6ca588a1f1a1e345c5ac40798cee01e21a1ca1f125a343c41a87870bad0b6e38d8d75063e09e203cc04d16d65e146038078851b226437640e3809a4a2a03cd93b2b1d013625c804d16da038c3458b5d00f20a32071cb6d009a2d9425c80e316520d0cb728b410482329416d434380962d8c5b6804d01c62ca45b284b9087e12c416dc07916d10ade0b58f5e809b12e402680e300b2012c15b8b5d0ed21a2c29293e11a810ade5b6804b16c61cb425c862f01c62ca40268b0f009e0a343b18855212e2d84c9d97850a7a00644d889b5125a2624355914522ca1b2c29e80191362343c39189e50f0620d2146cb6d00962d8c5b485f9017a60f20a9c4ff0e6d038e071804b16c5038e37084b901c6054c33a82b716ba0a3437080e302a60adc5b684b9267a65fc5b284b116d10ade25c867516da07143ba8463223a149415b905c82a7013458780e316b607c416d8b6d0dc212e4bc28b610dd227244e38c391a1e555cc3d815281c70b6c37084b9009a108c7cc80e3038a2da4bc28b6116ba41a4aab42db85b664ec071c4b90cea038a16dcb6d09721b8416d80390cea0d0c5ae86c1249a14cc146933d32fe2d945b480bd1e7d0a365ad8b6d009a2c3c0a9828d14723d1c4d78f2516d10d0e5ad8811068612e216dc62505b62d821a1c1c530f60f4c5a0846108c6464c06d919085b712e40268b0f16b607c45b68eeb0dd211844e38b411a1e4cf4cbf94b310690a363ba877116d21dac16d8b6481c7108c79c404d897201345a0828d1be62d6a026c0e3009a208c25c810313ea2d941a181410ede2da41d18b6d045e32921a1c4b913ea2d94081804d0d1e1dc45b4871b0c9213e46dd8b6c851b038c026882309720a343b58771038a2d945b482db80962d8c2588b6c851b038c026882309720a34520876300962da45ae8b630bf2379c59484a114b62db42308d07146e28ec78d88891d960d0c7a0897f05b61eac0f78664851b2ca45b28b6d200249ea026c4b90d1e013441740e389721a3c82792c70ac220a45ad8b291682038c5ae876f21de2da45b2996f16d9038e5b6855500962d8c25c868f0ac22d04963904f1052) (ReplayFast.packedGroup 6 0x1dbc8cf99a900c6229215ac6530d1e012c1e08103332a017415a92eb063115860258b1b00662e9c3478b89001e343c8a88b4d083e0f044fa882f00ba2efc3b784ab33510a160258033174e1a3c00790570ac20a12419c04b176614f43128b4d2c6e2e240078055006645445d3893d12be26c432f810d10664eb45df88438e364aac255483380962e240078b352e6e41942098d368beb012c29b80c597662e645a6853d04a22f0c062862518ea2f02128c6250096003c42a805504a24544c3645378a6e2d2c58c81f10bea41045dc45f58096003c42a805504a246ea29bc6c30a6e14f47858b0d1d12015229bc6c3001e2d1c58a844b03e23bac02a44a7b10e19d47d590d5021a058c3278009009a0344025817b001e2f0c59d99a9173e2d4c0c788c707af454402a418181a2012c1e998872096129c3bd998e82f705ec068804b094e22520bdc05d0096075400780d1017a01542288a1921121e548a8895f2fed058e5a2818100a9023e068817b171e66a40f88b9f011a2cec203805d009661c40b184af112a11ec67e924f1a36099c086818f1086232c05e8bd1111a30ac047417b81a20f5c0bd805487af0f5c02e804b30e22c2c59780551e4a3e5c4e543d780ba012cc3880d105762c540b18055017a0d1c8bd8d091405058e0b1800e85770d1c0d1c00f1466058e228805481a301540b180d10cea65ca0b1c0330c9e012c0078b85174e2cc45ca8d17146a28e451d88c9127e3cc44d788891ee601342538b1707ea013c924946b2135034602a803300ba012c00780d1170a2e9c5988b951752345c51a88c9126624fc5268f7316920134c38840710922c5c086818e81a320cc068864f080e0502068c0550c9e012caaf80d1169a002442a8839009a33f451a84130576232486a810d114d0346419864f01a20506004804c81a3003c02a9151118e06040258413057613e486a810d01a2050459b8b1d031e2e6a0a0c3a900aa557c0078e4b195a264a068cb35195a2efa046d9a907ea2cea004c009001e0dbc1d4808d01a202f40a08b2f173a299c5cf80550f2a058c42c8b8308fa11449b08a37145e27c464a8ff3268e404c22141638cea33f484b92c9083a058c3b581a31f55050606880bd0cea012c0a08f3908462ce459a8b3b071f656c02a41638cea191c90081631ebd050606880bd0096003c02a82b702822f045398bc30f2a114423e836f213a4d842fa8a35146e28bc4f18f1b192a3e947708799088614dc51542b7817a012c5c68b8f0f2a24620a0c055017a003c0a082b7001e11f402a8675075252cc99e93ad1f56422499290d4856f003c9b08a3714763c6c4448e391b2e66a20a0cb39167617e415b40d18cea003c025836f075218bc42a99731e8e015467e905f12ea05943b883d3165a2ce459a8a53165e2cdc23e84512c4a033c68b933b11d2392ca1f8141071e28d40f784ff01a22c9c4998ab6811b0024025800f172e2ecc599808d1f325ff425b8055170e2d2cb839625163102360258bb3176e003c05e8bb90bf202345c38055056f1e5484e408d977202f4599804b17662edc4de8bb50f2626dc02a40098096023436082b710b20314138800f06de19d4625924d19d2043429983bd0012250405e915a856f023436082710512012c1d4800f018a19d4625924d00aa04342998009017a1d7c4f489e3128a2814b5697372b4e3dfcb55400984e2003c1b7885532e633a482f8008818b00e402a408d80aa0a2402583a9001e02345d980c5163637cc0a08285ae6e05ae61e8b4c818b19d402582710512003c1d48143018a12847b98451117a24f4cb98d0f1f0903160258b99009e0f8c0a1867517820ea45c48285017a65cc15b408d87ae023433a8289075203140b5892510aa25d40c38b1302822d12492c165009602f43bd9267123105ae062872d32e666a40b589e114062f94a458df3171905aecd4800f22a23bfc844879512fd03160078f7308a224f48218eff335265cc0b2408d8cea09c4007814307c6418c45880c5009e02345c696e516a23eac8a890d5127a3c9a062c675001e0dbc5c196e51f562d1c86a9151192102364d683a91ebe19d41388289001e0a1405e87c50f9a65cc435887d02d624945318b8b2386241c0628d5312fa08d4046428580960ea47af8ea30cea09c4144800f06de52944f4890f128a0a8c15083bd18420ce4117810d08f6312c4b490d513fa00947d5905d050a0b8cb7285bb066e13443ea8165123126b6007836f061a1f3c24389fd30aa3bc21ebc2710512003c1d48bb7172e1c8c1eb8b4b02822c641f19063009e2e1c4fd8bb91dca05944f988b1135a0b5c3e7946d28d122c61b781e7022612240c483bd127e22c24d6c86b10fa24944d649f381fa492464289f293f71f147ef49ad970e29bc138800f06de2ee48e18ee5120e2ed46a98a11264e08d44be43d78e4609c4144800f06de0ea48a883d7120e24f44f0939318423dc4aac8e272ea22f940e48df30a7621ac58c8925009e470a4d4c18700a926865c384e9171a2e3c5c1862518e926764d8801892ff2f244fa8b1e92eb40fc15b489580aa00cc44a496d92763be45f249698cea3e324b3cb0b276a2cca49cc0391e262eca493c9c7121924665c18b89136e2e3a486c6e50dd217e4bc149018f26281a47bcb8516920f54c118c87018e3f8c0788ed70241))) (q (q (ReplayFast.packedGroup 6 0x259203dc0290026018c0078b4b16322e1c5998bb9089641d42fa8961332e24cc5268bb4805301ec02a80130096003c9f08855018a19d4347802924da01347e280090c4a14f41288e1c8053004c031808d0a6e061c01440c580aa215403d93e10026557ccb98f47105a1dc41e980d1011a059441e8a35127e18c43129558811b004c031816320ae14da03dc0550066004c025800f16922e1468b8369146a24cc42a808d096e2c5c1f580c532e601ec3f840c580aa00cc5c2804b00262d240078d17146a24cc04683ad096e215433f926d01a10236007805522a226c4019808d0d061a5ca7590232aa1023642a80550066003ccb9971d2ce62ea2009c063001e004c20f80c51f4e01540468033172a2e1468b8a35187200645d2983b01a1031600980c502f210fc00980c52f9e0422062c08d002600ec02580c5305e10fc0b540c5811a031402a8033021103163b58063002600ec046808f817a0154a598033136e2e52046c01300960f043478a1700b9004e031804b001e004c0468289018a02f4047905f01f218bc02a94b3056e11449b08a35146e28bc51c8a3b13ae278c78d89f1124226bc444873d2916580c3c5878d1b2e164416882d905ae04145cf8b9b058a4662082c1f1136e3c8c5e586e91c961b1c2ab82790eb503e60258013018a023c03180f9017a10fc5ca95b517562c5c5d48bad12023c8a07ccb83170a668c5c68b8b171e1e4c6d840c5affa0232047c08d083a004c02d876b24620c92046c04b0026015404680d1011e003c02683ad00720024312955726ca26c2047c055011a3bdc0b2801300c6012c06883ad080e0ad414282271c76112441e8a3513ae1cf451789211a12271c1d1810508ee0b9c1098039001e524437494ef0dca1894b208e4b0b461aac35684e51455023602a80630066004c08480c5080e03e45c799a9173e2cec04681f1009e330c5dc808f0cea34044b0877b11924c242f540f980aa018c00980bd009603e40bb808f12c6259478d89af19961e542d4417793422e5c5999421163103e602a80130c9e0aea062c05500c6012c007804d0012193c3618fc527be61e2009c013018a101c52084a4818b004cccb84b6802710fc82f804b0026031407c868b1b1a1dbc02a94b3053220ec51a8a3b13ae2224a9b87390e6e08bc27c8e3b29762ad207cc40709490316009840730f61292009c04b00261074c3d8f95162e53ac81198328027003c026836f20be15540318ac1018a2cb45298b31166e2c2c59c847d27c202f459d8793185e09d455e834d0c5618b4009843512ee354c4f68737015e05da062c04d04e2003c1b780c508fa5484a9d8b8d27c202f4aa293150ac21e4c4f0862b0c5a248c4f68177188203f43548431148d0316560800f009a0dbc610893d1a1e015407c8319018a345c2b74561971640a459644b780aa03e40199828894b012c007805500662e142288d17147622241d68f951d8a1dbcab143ad809600cc0078b851a2e28e44d78063162e07c401c86e88633012c02a93e130f2500c18c8a352d210c660268063001e24fc61c8967276a3dcc58942bb80c6012c01c828f173e2c545c18b2f121a46c415d428f80c64f7c6618b8f03e266a20bcc1030d1e107ccc7804b078215fc94c83a325d619320b5d023254905160f78d66827b1e34807878a819f01540318ac1009a012c007957b24d6033a07cc0550066012c007953b2545018e0258b8901f22cd40bc804b01f201540198ba700c603169f080d080c7012c02a813d00c6050c5d98039018a189420394a6818b012c02a8033174e4f84062413d80962e2407c8b35051e04f467e885502f104f60258bb3051e051407c8b3500c6050c5c48a7302d629045cc804f094a14f402685f51dee2f0c18c826718ce04f40868f2f0cb60e8c4da822f19f2346218cc3f51d26241462e8d2f0eba1d7c886865b0e4e1c943e5811482d7012c5d9828f001e05140318b8901f22cd41fa8143177e1c6c6758b4d00aa00e44f5804d050a099c18c882d10aa05aa18cc68b25222e6215aca891e5e04fa147c04b087e2e9a142cc67027a0a3a0a2c04b01f22cd40a28b8902f301540b5cbc3001e2f0405e9416828b012c02a8033174e21543128cfd176503e60a2804b02d62efc07c864f00c6050c5c4800f00aa00cc2288ba70cea34040e2877129662f0c004871b106e013451a89d70e6e347427c8874828b015402580f900662e9c33a81790096003c20e8b4d22a2257c49e8411009a0f4c0b58bbf00c62e245e187a51bde05149d8416b81f2018c0258b89001e1dac02a803308a22e9c33a8d0113ee32bc1e9804d2c6e2d348a8893d12be37bc6838a3512660e4c0a2c1451c5503e607c805500962ecc0078411083a05ac83c40f981f21dc41d640f980962ecc5c48bc301f2189402a84111766003c0198039174e4fa45cc8dd11362343c8a884ab169a5ee45df40f980c6050c0258bb32c12250c48d804d12720152031c06300962c6c02a8033174e1a3c25b99a9142e012c0198ba72f9e2e649d68bbf0f4a003c5c484ab146a275c8cc84ff09f21c6c8918d1d145e325496384270d1e29cc5a6976d047628ac758943f08f6636c47f930d176603e4848813115d1018e0258b1b00aa00cc5d382850ac224f4b9b84130ca60ad40318b9900ba075401c8855106666a2031c04b1636) (ReplayFast.packedGroup 6 0x320c7c996e5333e0134a0e80bd00c62cec5e5815916a5018e3458001333e0134a0e96e51ca221647c98c831e720f4c82f80bd1052003c0318a53166e2ce43c9807b09f215ac8cc92570cd6274c316862b021a317461d8c090776529407e80c5891214ba03dc68b000221647c996e5164e320c59b941d1be602f40078aad0c92071c2998d7b07ae2782031c68b0002667c026941d2dca2164641905f017a003c76089e11a1e2a9402a405f802600045cb80458cea00a6ccf81408027004c014804b173100a63458001283a00a420684230832012c312947e80533ce400040138002004c014868b333d00a60008df30052193c00080130dc22c5402f804508ba61ba02fc0550002004c206912f173e12545ce87951dfe6082014c0011f3200a458a89bd008b01545cf8a670d86003c5cd87a50e36189477f84f5227a02f47058f3f136228dc06b84eb06ea38541888114805337cc0004013800237cc009868b00025074026800f06de0154ccb96e50c4a612451a8c3911e21c6c7214013809a004c007836f165e2b2458a40138002108c0e28b15022e38544d88d0f00023e6421181c5173e26f45cd84f500a90006007806300260114026805f00f62d145c380011626045c70a848d00a90006000842700f600a45c181c5020900a6031805f00f600a45c785f9009613a40098b45001e461402a407b8002017c022804d018a01ec213805500662e940e2800880f70314031805f001e011403d844b009a11f458c8fe307ae257a062c00f008a013423e807b07aa031449f90190c4a004c72880cf0ea623c2067c0630d863c7a062c07b001e112c51a883900a902361178f5080f701ec022804d00265c6c00980012f9e2d1c02f80d080f7004c02f8b4b008a0134007847d0002394403188572f9e03e2000c0290026017c0078045009621e403d862f009a018c02a95112806557c01c9151030e18944ae93df12be605c0678001024a291203dc0450052004c02a951100f6061a02fc00f00be0114026864f0026018c02a80332abe20e4a9d8b49170a28d451d83d530a224fc44490c511ed017e02f864f008a0502000c045009a018c0099817001e11f47288029102a557c41c8ddd11764cec8219851146a000406181ef166e24cc318862b156d017e009805f008a0134062808d302e003c23e867f1ca200a40258055019e5444aaf9193007605bc3d980db166e192438d8ed8818b0314082c43f1709031602f805500f70114026800f08fa00a40098033175a2d243d98b3080bf003c3278013008a3944026806300aa00ccaaf8839146a28ec499893f1112017ca9d8b49170a0f541c988eb11ed017e031802900260154aaf88391476222451a893f12661dd433f80451ca2013400781c51cfe0f4c6d68c6100be0e4c117847d20ce38ac80880db04ce043419c86490ada31ca022c43f008a00a4009800f00f603140828b8f33522d4cb4e8a7f175a19d44fb805529662f2c0948838820b031403d801302122d240828b848213011401480630cea27dc02a94b308d90416031807b0bf201142aa80c5020a003c58b805522a2271c7914105882204c43418bf1211e178441640c580f615540228013030200a40b1817b0076129c5d6407b8052004c031800f00f60154aaf80c5020a4fa45a38b83173e299c5cd836922a2300c38d96b3194a1e94ba789e1140628dc5178dbb0476090c584897d13e23254490888b058a3a9a082c013018a0154aaf8029008a19d40258839146a28ec4f18889020a3acc4ad81092a6e56a438d8dbb09f22ab432481c7243e14ccc4e4109808a012c32981d50aea3b4a082c0450052004c5c18b9f030205ea062c029008a19d4009804b13ee412c02c857b094d01ee0228b950cfe607c0148108808b00a4009804b008a53ac03d803b087e2e9481180c5172a263cbe798e6818b4f7c031407b808a01ec02580c5082204144fb84a50d310416007804529d601ec1b4810516262e145c5871b2419041602294eb00f6003c0b58b19174a0fac082416b801e01ec225804529d60da401480630d8610fc5d68a6b162e3edc5d481f107d6236440988ef11e222246128c2b13925d54bb6828c818b10fc00980292dce2e145d28b17018a2cc2082c36916322e1c075844b248d01ee0098045087e2d22022c013008a4fa403d80f9968e034600980291696012c05a828e817714f43128f5880f700a4009804b335a011403d93ad27d210441d480290026018c025800f00aa00e402f91511e0a271c5018a3511a2275c38d88ff1b021e946dd8b971c6e17bc28485f9028a1baa03dc04527d2018c025800f00aa00e48a88926808b01ec3478653011a015402580390026557c00780290076104c68b8a3b111202ecb1c8b4b166601141a383e9096a464c0f080db28f102ee031800f1a2e28bc4908a371e3628d44eb862527be459c35686ab017606240c580d106d223c4392872710e621bc0a38d5d057219b2068c013164e2d1c3b48b4f311232942cf84e512d50236009808c80f7004c03d808d93522d1203dc07b00c6004c0688b0d03e200a45a98b270d8602341a381a300c50346031807b0d86004c00785f501a21894ccb8b0b166e07c438d91353291034603d80130052003c2fa8625332e03440628ceb179503466758b1c818b018c007844b0d8607c483a808da26a)) (q (ReplayFast.packedGroup 6 0x30ac81e407b936628d2032c0f501b1018e3e8886513fd018670a8bbc8083216c38a403b978e6684374403980022f6c5928b9300722f1ccd78ea0807300045ed83a90fb22c945c983f90dc2216c5ea80390ee61844020803b260e1f4c00d404190b6029c24e8e090f861dcc030800110b6029c0228b2517b61bfc5c983f90c221dcc5c086d90e2e1c5433c86852fb2018c5de8bb125ba01945ab956b2b4206d4127804080cb0da42258cba80c712741e583d103be0ab40d596f70d7d01860008bdb03a207ecb1083cb05520ab41588c451a462f3a02acb6d17aa207450f8a25143a354c65b8c2b00aa12747188a7d0f8663b202acba316da012c5ea872317021b843ec80530936256c3e986090076026c3b38671179e2ec426f850b0c3e08bc31b964716ae036c14840539c620244026c7d50035012e369840906be12546e1968701222182022c0570ee6103c30886932dc2022c38b870f0b1606c42db82210d7d00ee5b68bd50e462e045c98b2507f200ec718849b093a256c304809b100219c433c879117622e8c30f881d143e28746a996471baa2d5c5e7825d2c0d00ee5c98b2507f22db45ea872317022ef431280390c224c1c40488012dc238241ad849d23ce2ec401d829b16ad00ee20197b51b26098a01ccbbd0c4a1c8c5d19177103a289450e8c2b1a5e333418f8735096100ce0008a8316fe2f4c0c58185110500a63fd92eb2755004e0008bc517222c8c5aa8bdb07d64cca007c36f250d002622488308003002401d801300aa0004014803327b2106442c8cfd00722ee45d989fb176d002601d80130aaa002402a800f000200a401993d90c9e00e431283151ba201344da8edb1856099c05e903c80130024007c013007666a4000802900664f6420c855510b237ccb728cfd163644b402a86a727bd0026019800100521064004800f10b2189467e8b32801f002400080290066011401d8001005200cc9ec84190026155442c862519fa01545dc8bb313861a9cbcb400982860004014803327b210640098555001e2164488800919fa01345998edb092a0abcc8c8062808b1dac266400f8c9e00ec000802900664f64009885900aa00e4022800f0e36012cbbf93df1675012e000802900664f6432780390076004c9ef8bca801f004c29e8001005200cc9ec864f00aa00e46e889b5185626c449686ab2f6e003c35681891c8e554c948831f0b9609e2022c001005200cc9ec864f00aa00e4009803b166a26f45df871b0cf500ee00080290066004c2aa85ed10c63db463f8ee5054e4f6422e804d008a189401d8b1d062a2cda022c0010066004c2aa80290bda0a9c9ec8c7f10c63db422e81408077015400080330026155401485ed054e4f6463f88631eda11740268039001e5e9c0044033800200a4009804b008a00ec4318ee51eda01547648033007253ac5d48ba5289e099c76d95b28077011401d800110b2012c02a8033174e011401480131d9200e47574045887e00040148045162e004c4318f6d1662013c02580551dca2ea47db87d9174e12840078bab00ca27cc029804d2b660dbc1f180610f9e01ec483893d05420a8cb40808f85da122454b407b80020194009800f1aa6343cba5908b264e448c41e862d08b625aa030c00f06de00042508ec1185e27a42438489121e310a029c0010052218c7b68ee50832234c6328eda808b012c03d8ba68053004c2aa843f008a1b840148b4900a6018436086c5019e02540478bac812b2ea4000800f00aa115c04a92431f3220f46968eac819f00047c78bab10b2003c1b48013094226f49218b31162e01ec3ec912f00aa0134ad9915108ae10a44f0850280f7004c5d58bad017a0e3a030c43f008a00a45a480130002003c0308ba900aa454422b8a03175605947bf883d175a28d44eb8ecd1f322cc2030c43f008a1b840148b4900a601545a48013000212840079151120e26144f08a03248626f47428b1716623dfc02783ef175a4924897804d2b665d4445882a3054208f454b4053801e0da400994eb174a408c6e889b114222eaa014c04500aa00a43708039002600046f9800f00f6033c02985f927be0182067c0012106332422e407b8026155402680090052013402280550dc200e40008df30026155400786252aae26c461c9151139239c463786a31f322c9a030d1851695014e009800f16a62ee48a8899c805319d432780130aaa00a40004045887e004c2aa800100a6193c0258045174d014e0258053087e004c0008ba7169a58dc5d98bc1209e189429e8b1b1602004c00084a1001e018459a805500bf4544013405390b20002009c01300a610fc5ca405380022164029804d20920004ccf867f0255014e067800110b2012c009807b0eea1dbc06b8053274a0154019803900bd014e00980cf00f61dbc3ba800110b203441d480530d2e33a206bc0010cfe3ce400980cf00f61dbc00088590cfe356c3ba83d301a3035c02a407b800221640688cef00f5035e019970481a300042128fac80f753ac0008911009601ea067c00110b2012c00998010ed204dc841891129d6013403dc055001e00cc01c8ba5162e2d242468e7c80c7000420683cb11663bb202fd4eb001e2e9458b8fb71ad9004e009805f0d160004a0e800f10b25b9479c8f9319060f4c0318b4b17722ccc5da8aa100a9018e345800110b2) (q (ReplayFast.packedGroup 6 0x5140f891ad2c5505362fc82f120e215942af91ad236a1bba068c5f90dda42140a240b58e7a02d45a082a714ae287c5128a1d1a1e30ac5a88b431ca22d5c41a8dcf107247443d082f7157e199447c8723142225f416c8fa504ea236c3e6824d147e302a05ac2a7102e034438b8b5316a21bac5a68a1f144a289c6878c2b135e2d5c41a88391a561e4422480b50e46060c360814c83071254b438d1300361f0c09c8a7d321e19ba0a6c85d092a1b9437485e903c2548cacf84db13fa006c1ae8d1314fa060c9e840b5969a295c5a580b5068503463b582cf092a217c37586f90ede029c36c80d1027229f42ef80250505034642f82cf092a1dbc0538e090f861bac37c8b27054e3de4af682010db22d5c2508b51169620740688a25029a2d1a3b7c85f059e125437586f9164e2d0c5a882a714ae014c00d8b4b061a5a1c1ab86250d824db458695ed103a287c50e8d2f0e6a196432a811114220dd444d46f988120d7c75b886109b90b3e15382cf0ed61be481787070a050b3e15382cf205e1be2167c4972dc23bf442f82090ed6182438a82cf0376140c37c47698cfa02c237fca1d0e4a34bc62e87448c0b18143498f9a8df31bfc5a087690df2287c5128a1d185630247288b51164e308423d876f1e862d2a3b7cb511c621f0cadb46ff96a60a9c37f88188ed71c5c5a947699682217c153859f06be2d445a38769169639443b5847b1dfa2134304910f10121e443b38b4f103a3fb450e8b491812214466a476b96a2167c5a3885f054e295c0298e3103721f0c391881d143e28944a68c2b0c5a3e943ab975115ad1da62cf8b4716820a9c312881d143a34bc3b487071e222c323b4c35f10be0a9c77e8e510fa6182497288090ece5a8a3adc2712d7e56ba39ec817054d1c5e15386ff102d1c2e30f8c0c8dff1f645ab8a1f1a1e541a37cc81b054d1bae24a885d16a20a9c52b80ab0fa61b540488e090d822d2c5a68b57102e0d0e3128a1f06861e8477f46d58fa6344a353c9fd0272531a351c37b07e615ac8a88b248d43187c955883887bb2f841a683dd07a91a7e1b497408b4b1f942d287ea866319e43699059003509e69cf83311d7100363ae831f04f2003455d43798d860de206ac40101a91a5e33c86968d3b203c64c469b8a7a1be234cd7691ba5073e0f281ce805b00b45f4401180223f6234bc85b1a29058e0b18318826f04dc18c4695901e3222347c61f183d1a2ec7982a887bf0f7cb1241cf8d9e073a267c85b099d00d643380348c375b7c30d40158cee0052341d8f5055119fe9c68318885710ac18c467bacfe0ad233ac6851a7d19ae3b398d08b47168c7d941ff8c3e07fa329c3fb1b3118060168600822b10147104003800604522d9c5b30f01193642f8694897f101425f4631841e502a2fac03115c100be0178ada8bdb00c456745e1805e2b0a2e5c031155d171e40b831881ef1b6c07b45a990ba3d822cfc85d0dfd04ce42f81328aff100cc91457ba3ca1c2a2a2c5451fe9040634681008aeb1db468f41f783ee0efa10dc2f5043515be36a8b048adb358c1df456bacb222122b0d5190519155eafa82a8897757944424355a7c60e3a0e9c1d3097505d60ba83d4838b071420740458ee60d5442d8044881f2d5c18c83ed17250f3633785d51b1e1532166c131081e0f32032d66500c9000600082cc876f00041db434980020d2229bc0011225142e0008d308a1300045ee4503800232e2274c00119b113960008dae89bf0004688431780020c5a266c0011a4d05860008160896f00045fd44a7800245aa252c001180912360008f5688db0004c88445d8002637221fc001314110d6000988c88630004b3d442f8002430a214c0012d69109e00095bc884b0004ae24423800231f220fc00129b510760009438883300048af44138002543a208c0012a9110360008868880f00048ee43e980023b421ebc001085d0f560008b3c878300045e243bf80022a0a1d7c00117210eb6000869a871f00045e9434d80022daa192c00117ad0c660008bda857700045d042b780021a7a15ac00117750ac6000869c855b000435042a980022eba153c00116a90a6e0008b22853300043bf428f80021dda146c00117990a16000877c84a309445de4163a2ee058a131c52f09060efa128c625335e00e459288170fce2db2110c465032d075680f8625019a445c479891d0d59071e325964d0a5507160bd8d5881ef152407b41a39d4258145928f211621061e0008b7f167a4674b3d416f80022cf459183f502dd060666784a102f62e045e78b3f149a2d5a0bdcd0f2afd05e60008bdb16fe035c5048d1682ef1894705416f80022f145ed8b7f26662c8a0b5c94d21163084316886d25a5058e5e38bbd180e005a014c02928a105662978d74828303bc372413796da409c5e741298e361894972853d025104ae29e85c6825325341d7412580024f945b59909172104260008b6b177663045bf410580022eec5d08baf274e2f3207cc0192ab1035e0008bbb0c4a336435540d18c221c5c342966101ae2dec5a88bab163e034438040d781ae295c5a18b45161a2d2c5a487230dfe2c9c1fd9223103a3a0c1bb8375144a28740748c2b0d2257dc82240d781ae03d65888dcb16e5035ea5580d187e60fc458986ff02e9033e36089fd203e2ef205ec00113c634f440c8f56812b) (ReplayFast.packedGroup 6 0xad4274842f2dde5de44e48f591cde14f42a085a2831b0f04154861f075e0e3c391803f067e0efc3d081a3056a13a4b779779032e08840c68dbf157d068e3c8833f007e118415387d9051a1b94153838f0f421e8c1e082a90c3e0ebc01f833f051a0efc3c88485110a345c51a8a39134e26bc37585c5022a0a6c0f88e8d0c6a1bbc36281a2822b101491881148dd70a9c6f4828c890b1e8c1e082a90c3e0ebc39183bf0f2223cc4a686a1123a24f42328ce1090a09743a784f92ddd12161a682a90c3e0efc1ea83dd04e258fc8aa848510d62bdcca746e587820ebc3b387650576061c2e2c2a907aa193c30f83a9110a345c51a8a391476269c46489af111218cc6bb84f927a6045414d909b1e461714746446185520ebc1c7872308c21a8228ec7671ad10cbe13896bc82f3147c3a3415d92160f52093c143075e04941fa8df507a900fe0b08179007e0ebc1e081270d8e1b140ae831910220e3c0b7888506ee0dd468b847f087612dc517859312421ac20aec33f051a22141b48319054e37d41674127824e14741978179007e0ebc19f828d071e05746fa839d859e0c620aec79107aa05740e1c6730a4a46949e98aad197e020c35e415d853620441e083bf0576013c1fa81f10dd227244e389d11192278c496888902ba063ca3486ad0d564e240cc81c2865f00fc1d783c102f20a6c0f88811067e0a34154839d1d1a036c07589c713a20a9c49688892d4e488435583d507ea4e24197451d82f200fc1e083af053613a40cbc1f106323bac228888482f300fc1d7833f051a0f041c783bf0a3a0aa40b086e509d20c643d1888502f20ddc1ba8451032e220a372cdfb024d1ae6847866925e21e1a28ec51d0c5e0cfc14683190dca1ae415346e59022203c368d76311091ae60b0840521e5147618c84e9056a00fc1d783c1110a203c1b4979a807f204440783c1071e0efc01f851d055222140b08369054e0c643d187a10f360ad427482851362168470a451d807e2044407833f051a22140b0836908160a9c6238dfb0d1a0ad427482bb1b564a4201fc03f02c10e6e3068ce2807f00fc093c425054d00fe0938319059e0cfc146879108021ae401f90070a39049e18c82cf0536204419f828d071e0efc21282a7024e112423793f308e222147c3837706ea0aec1cd82a9107228d44d386350c6603a427e90448737149c1cd8f648a3b1e44485840110ba3b6c80e828304063d9452a442586d22212093c319059e0cfc146840125620e7c12b86d1203a234ca9e81272ca2125426c41279b723e1c28e9233222a109409c8663024d1b4618c885d059d1ace16c84b6873b187c1ce8e8c8cb30b6432c46a58e3a0b6411d865984ea23722efc3ef0535143e46e89e8888b3274a3043cd92fa19b21e3c1ef03d2305a19fc72d08690cbe442837500650a1649682850b261aaa13fc165177a05945e7816520be1e4413f8bd5065e2ec40b28bc70d862e045ea879f0f3a2a1c31288171b9a287c2828284865f06b4cca8103060a08bc19785a91db621747bc937f05565c8493c432fa5ba058ca42868d27890a16496894d24420dd4515427f82ca205c50f8d5311462c945e38817144e26bc50e8d2f144a30ac50f87d91c2a005c0888bd50f3a1e7c36197d50c2e189400c85410a7e284454987cf10da087498a402b805652ca12dcb21171e114412d41a381d203ba015c43502ca2f3c01587c30faa1f4c426801b285204e413383cb262a0f4c653402b82ca10d43c881450752056c5c9802b28524e7c59283f90346216c718895b0936182404d88010cf2015414241a3828a056c01594290fb2059421a8bcf17aa1e745c98bc7273e66845928e53144e35144d7827f003628a44448a251856287c4918a1d03460fe45c0905f1d421bbc2f4832f27e2055c5d8810d286e0f446318845050a506a197c6c70b7e1e743cf864f0752036c1978ba32136583459f8d750eae0b6cad087851aaa087422486a5088d0cbe2df8a870aaa50dc07780e9176109fe9cf8b25061a126c57c83d1167e04340c78a8d0dde3f3c2e286c70529068e5c9939f0d821b4c4fe884f178e2be40d1415b8f36344c200885d041e1b42015c16517aa2f3c3ce879f086a1e445c9802b0d821b4c4fe8bc704fe09e40d1402b9726099c5ea8bcf065e0cfc75c8e31164a2f1ccd08e5307f2289ca398f7d1a8a26bc3e687cf0a66199c3378673021a2ec40ad81571aee03a4015433f92b60f1c2a4866e865f099c5e7832f0936211424e83c727f20f344008807055e0a12197cba317263ae47188b25178e394c1fc8f7d144e35144d7882a85d32ee45db879517790b9658d8e1516310b3e1c787950649096e1fc8d0a8233189447a88f910d6161c32c8c4f0231094e0a389710fd246643ed86e483f3150c4bd898110de5d5c432416b9032287c4a6862d0c3e422c5148889144e26bc50e8c091aa60ee413a886d12de05ac62c873b0f4e2b8c28781ef25d905ae1dc827503f205aa126c819143e343ccc941e38c4a04aa0e0c4810312111422184ad095e0ba416c881106ee078c0e088830d6508de391823728cd08e639187cd195105363b3835b04aa200c0a6825b10ed053619782e4820305340808068829b094c11c87b91af1051615380b5168a07145a18f2116ad03462fc90710fd60cfc0a6853b01a21b1c43e88910dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c23c812d034a077a13dc903232a1d9c1ea405f886a004c43387d902a21b841c7831904f61d9c3b283d505761034053849106ae3e7c14d820f00a6221402f82a6881b5b84009427b8f22004c433840d0db2006c1ab827a881b18242f2880080bf017c15a43df90ce14521eec3570666201a19fc04f07c60a8a0ccc11f055105766ec82a682a30664154834d00260e3c1df8791110a05840ae839d086a0c6430f8723141e23cc497891d02a20cfc1af8067221e0a9c214873f0e0e0a6a19fc2a90c3e3af41ea41518f9a1f3c3c181512ed506ee1ec829a82bb057428482a7110a0ebc0cc82a9071e10d418c861f22a224f43d1872d08960d3423e83bf20ce10c439182752c8e1a7c49780ed0376397a140c7232dfd057621a888503320aa41c78791073a05741a683af0e46088630f96fe833305841c782210f2210d40cc839d06320ebc442845112160d3423e83d507ba10c4138893d185e248ca714221871e1e44009834d086a06641ce83190f421e8c1d7872d077e0a9c213850906ce216c442847308fa454449e82211cbe08bc2188f7107aa09d43b3814d048e34d404288fb032a1de2110c885077e24bc64a8443088206143c482d9157e25f426f41bb848e23e455f4199873a10d4009833f03320204041913683330cfc3c884350442066400981bb0e9a028e1828d0d014506ee1c7872310ce0aec1a68281053615dc0dd874d054e0f54281822f07be0ad429e909318bd0f7e1b3822f0412421c998923501b65b0c1ca847b21d90a060a18281056a19245568da5243e3352140c2bb05020e3a19fc43503320aec1a68013071e19c434482b505360a06312853d062a380c1ea89b100ce4f2415342258e4614f49424221886a066415d834d00260efc3c88527063208843388689056a0a6c08b822508924fcc4428161054e45441ec893d1362308c524923b0912189444f85cd0a5d08961a68689053619c415a81170c82149c15d838f044a537415387230a7a0d9c3129284844b1a2414d8671056a0d343a1822506be0f543128314844b219c7ee880b0e1a10a426d4221886a149c00988670f220884139910f0266089400d874304f71f54401427390ce0d741ab9235010a5b841038712844b219c88781330852006c31e84db10a61bf4a914221871e004c21a819902c2219c15d834d0f22089436996e1056a1f545f78220844b149c18c93f3054e22148a889b10576089414d82730cce0ad43128f1084e7362c3e984c4844b219c6fb92030c120c14214863d10a508867bd83d4833310d400981010739004e009839c8283133484840f38d0204c435c99b705021f5c4ad840c807f187c35592210b2614440cc8f54802703cc1c7833f007e004c3c8828d0e4605020c6cf872fda51720a0c7650552187cc9b4013871e0c643d087a301e60aa430f801310ba0cfc01f8723051a1e4415d818d0f0608941ea8ebd133e0d3415a879b110a0a6c1108140844b2174112418d90ba0634112c76706be1d1c40585b12e85063644282bb077e06341ea422193fa212c80e815b07a6066e38082a6831b187c39188f311de5bbc48e84f909fa5dac3a68a2b045e0b641358224817713a405d416f90ba02440a089fd0dba212ca91835702b6184c040947b088902ee15d80bb056903ce1e08013067e0a3418c838f0f421e8c42e803f0e460efc3c880f30d8213a436386c50a6e22140c383d502820d34138816f28d21d6443587c30f0a33b46708853145e116c23d8c9682df221418c83bf13c227a46878945082647440328665053628fc81a4141ad0e1b5413d40f38782004c19f828d063221741c7803f077e1e440a086250c5618b415a88851e1a0aec0798a35145e28e44f18921135e061c1ea816f28d208e41a6879b05365f543748ce103ce21aa0c3cf0d0ece0d7c77a874682df1c8c13894690eb208e43c186af02a306140c48aee81e71e441468f0d057622141e083190f4218bc39183bf08263c148e88ced00ca019c55f886d05360f5445b89730426013c13580f30a2605441a683e31162387c086816f0a6614ec337886b061a27f20b7cdc91c4d05460ad81511db5050619f828d06320e3c3d087a3007e1c8c3c881411e1a05bc47889be82df004c442838f0f461c8c01f833f051a0efc35586ad0ae2459c3c180330312084c57b830d04e605bc15384130e5628d4517847b11be137cae0907f045e0f5402d8f5c82df019c1ea82831db63af41a6414187820c643ec8723077e0ad450788f3145e271448d891d1072006406b86ad033616440a04013871e1c8c01f83af0632004c15a8625141e28bc68b888480270cfc0c68319071e1e843d1803f0f22004a032d44d0a3e19dca2692bf0b6e1af4a7c81ab04ae0192009c28d06320ebc009816f1e1a19dc0c3876702f235a4b329575104905be1e08319069a0ebc14d83df1109004e1e0828d06320ebc3ec83bf110a345c51a8a39147624cc4d7888902de0a243b38df502f235a4153810b286a27f4848829b002607c41f5861908fe46ec53886ee82df0f0418c83af110a345c51a88c908a20f540b782a7080e21c41178d7909a20aec0d1829b00260f5c9a9818e83473b4cab9909082df0f541e08319110a345c51d8889146a3cc446483a90c9e37ec0e1829b02de0aec02784812492426a0c6c18d0631065e1e082a90c3e) (ReplayFast.packedGroup 6 0xefc18c847b057617a4442883531de510451b82d905a20b5c019818b031221fc25b84fb0cc9013642e835f24f23f7402642ffa41e0e5a170cb6d069a2d0440b8a1f22a22d620bec17d1c221c4a16fc4390ee60d7c4614285878635d20d5c68d188d05ce1bd83f102e905760ae876d0a4a2f9a0aec14d033205140ae81ab050a05cc31282b185d23bba0b9c285035605340a2819902ba0aac0b99222855737845bd4285835605340a2819902ba053415a8625071e1c8c0b992ab083906ae0a68145033205740d58625050a0e3c391856b2e261072142c14507e62c7c59087230f2a15ac0efd71326ad06ae15a83f3163106663b6981c82e70da44428ddf16f9057618c8bbd17aa2c9431283f302a3488c1b48b80829b1db4c1f412d814243dc11682df226d004e009839c808f0a643a3401382a2004c3c88001008e10d409686d323be216c0a686790152256c029813902ba19ba054c85b015202ac30487d30082201c400820b0ece01fc1b0415d92b6362c2a681a507a21d343a3802505560a0a0a6c85b097a4ee4029860912b504b60098151086a0e3c39182b5029a1b0409682a902020aec29e86d70c4a256c0ae878302e61d7413383d1021a197c4d8892d0d5505ce15a89e712363f1a0aec2bb1c8e0ad2096c62f029a0ad4009885b02590536009885b056a0e3c3c8801302a20004023843506321c8c1d78199110a1144312815d029a1d9c48587470e920a9c27c822f06d2591c4d1892f072e0e4406d83eb0536500473982a882bb004c0a887910002011c21a8319071e066444282b50c4a0ebc228872307aa05741538369080e591c409892f123e0e4411787490eca0aec4cf87c30f0a017c23d95f082bb0f5415a83af0fb21b841c7817302e20aa415d81ad0536074c0ae80a90c12133c0d5871483a70fd4027853d0c4a1c8c6518e4713ce27a44f186cf0d9a3214487801d05ae451c19d826f11c506ae03f820a8333221415a838f0e460ebc3ec86e108e6066415481011bea55dc15d83d5053614f4093804f0c4a066c42987c3194627944f389e90d9e1b34642890f15160b5c8a388e48337256c0e98609008106662398173856a1874317838f0e46242c1ea8171057614f40b985e90c120574651928f13ce013c642891b0536157c32d840509f204349e9813e82e71c5438782b1080a05cc0b4813e82e3242c30887652fda60e2023c013008e1824055800102a21e4442d96e10fa610d470488071002176c3b3834f01065f6417f869909a2153c2cd85e6808f004c3c880470dea1bcc0b8923506a25b820b8c013008e1b4c00980470dea0ad4096c38f0e460aa430e86c100260efc3c896e1086a0c6444287d50f461e842ed8285205a0aea023c00102a2004c3c8819b03be10d44ad805f0faa006cbec82e1033216dc2d681711f0e1d343b38551040613dc1e883c9008e04b411683d68333066c0ef84350026054400097d925ba0e3c4ad805f0e461f5400d888506320aa415a861d075e0efc3c880850b3206540d581b519c24f6c14d8579054e4dbcbfd84e104f6268c739819909f21d94aec427b9aa22a7a0efc43502a2004c0ef81a50035077e009879102a2066c053813903be1afc2db895b0e9a1d1c53e82b3040507ee101874c83bf07ec0d5849d03bd066e0a880130f221adc35a9235086a04040cd90910ce2463c0f9c54d1b161344324825f271506964ad83988337040415d8319071e0ad40ae819b0bfe0a9c44291512dd9066e15a82bb06320a6c3ec86e1110a19ac1ea87230a7a013c0138ca322a2279c1538c8504be436c2b1415d8f86256c02fc85b10a500060a8801300be000415481a5246a10d41ae81f31f3e05740cd81010d6e1ad46dc86710cd2463c90f918c83e712540a841a58026219c00082a900be465c21a819b0ce2199c38791150c1215320cdc38f0f22004c00082a900be054415a827b02bb017c206400180be004c4338151034a057418c80010e2a07cc30482a7193a13641e9840b05361c044424001834a1e44009815d086a017c0a88885092a081c317886700020a9c0f985bd1b720f747c3842280030e3c39182090536081c43383190c5e454422b88c703361c3c00083d5088a0ad430e842e80030f7c000419b84120a6c10381e110ce184430782bb010a24c41ae99bd07a9057621a81a500be004c0a8879103360aec222838f0e460ad423083571a261f0c3fb8ca313c232dc24a88671f3e135c14d840102b9118643386090e12327426d87f91a250d5e15a853d0c3a0e3c3918867101620041af83570f86328c4f089e7196e246c739865b09f204343a782030daa32741e8419b863210d40d2805f0026219c0a887910c221d9492a85db2c2a0a6c02c844508c21c1436a8c9d09b2083c1e9819b110911862c485e325790f7e8ef84090ece49541ef805b1faa02120d2c791002605440d2843500be1116433849510a6014cb43804b0c7a080c53e43dd90ce0a9c20081f32af2589c1ee8202885f03ac1f7869e834b017c0d2840d8daa05420d2c38f0e460ad4206861d034910361548791071e004c0a8805f056a09ee64e88670fb21b842d4820f04ca0c64442829b0df20a9c15d9151004e0f520d2c1510026083c44282a706f60ad42248151193a017c00988670f220da4b2389a3125e10d413d829b0412102c9b6946306ba)) (q (ReplayFast.packedGroup 6 0x103630f8d55192632dc319850519e20fb45348d770e362a7c4a6837710de21fc0a3831f085e0f240fc41db8e3606fc8cc873b0f52076c2f0814b20e106fe28285ed10da0d1422681bf0819001e003887c82d70dbc0b54245933217ec12240638ba2018a277c1ef089e12ba222ce8d053506860f781a11f9e12d42578999062621aa1c3cd53088a1aec65b871d215223f44a6836d0bda18dc1c3948489cf28a44448a1f1aa61e7c7008c58899f287c4a68a251856287434e8215052641ca222ce23088907de0fb8a56899b339453744c98c3e013c34784b38c66118628384fd08c10f6e11c87230c3e14f41ed91b32b5e1b3c2d544a9a06e388c30f8633092314144398a2b0b0e4882239c36d0bda58cc39d44458d76185a1efc61f2edd06f61a3814b08e606f414ace7720e2169421183b10bf611fc14a414b8f96206c50e8d2f18d628a44448a2519f23c6c50f8cb7068e11cc0de886b11ce2664222806f089a0f7c25a82f503ea0a94962814b0eaa4c4a222c61703b611147a041dba5ee076a242c3672445120e2e1842285df12cc17784ae88e7113c25a819d1d05118613d8616837b1b2c0de84b28847169421144458b4e39ca122cd871e820d14122440d9332103221ccd53196e2534b198c5a886b2b8c8cc442f95462b8c3f2442383b61faa206cae307bd0fb630f902a87bf17ec55187ec87bb097414c41bd8d9e06f473d43db89fa164c29a88ec85bb0da422a819d07250b4e5bd8b2b293e2d6207cc0f92b4d0b1623e844b10360b1450f8a2705ba0b4c316862b124626bc19a98fb15f5055e06f810f02ad0dae1b587de87b311fc90543c78e3603443e585f907ae0cec12942c58896206c50f8a1d144e0b741698ccf12460a4c8468c09135e0cd41c98dfd01862bea129c3c70ddd07a611d82c4839b206c50e8d2f0caa14fc5148889144e26bc50f8d5304a607340f484a887af1e9c71743c983de27621e1ca27135e07c49c397d501de1bb21d5c1a1072107962ae8fe481e312b425781e501e10e7629c86cd1f8d0e2658893b516e905ae38d847d02d50d4e2d8861a83af16bc2cd419192fa21f2085c57d010903661e58af90272006c986857d01421904331859681030204730864b0a36042c5f680d903ae0642163c05b051e0b1a130c27d04c10a7e1048689053d0cee38d87c9195107360e692da81e307ac55140c7818e03c218dcb0705ff1b1c43f42e1890613ba169c3ed1452222464382d285bf004c25b82df05b2629c4f042dfa37e12da165c013077e1e2c2e9878c857f16b42cd42878ece63aa0ddc569063105de15e82bf0ee6016a05bd3d5014102ceb2887bc8003140c284817706be0b8419d82a706ce0efc05b81bb01660aec42e906f0a16000402688850ece0c642b084a722a2115c4f08239107a0edc51a8a2f147612244788c950d4a18b43158afa8167140c2848177016e06ec16f885d016505de19d82a7063205dc2ab861f050b1b440fec723071d04be0fe812e82fb015c104869310be3f5c142817d259606d435f86d90c163e6a142c69304123f5c165828682ef0bfc0dd85030d1a13b419d83190376140c17f80570aaa0c9417082a706ce0efc28483d30ac21e9427a8a35146e275c4f18f1b02ee193c2ac8353194a1c6c8cc8b09045e08ec70584e7057a18b4133828482ef0c6438d8176859706d43408057189a0b2a17fc33b00260bfa187cfa50eb21d5c13b8ad685ff0cec19282bb06320a9c44291511406115c1708367077e06ec0a193570bde28d41c498ef28820bfc18d830f1f110bfe0c581891266115c43f887d116a0d8439382170d420bfa1c4c33b054e221418c915113c20b841d5848c86c325f490888728197032c35840b7867602dc2b0879106320d842858bf510690d861e98503037602dc1b0850906be0e6427c845d0712219c10490dd0d120c2414f91e5331202121c4c0b707a6140c0dd83610a120d7c1cc845d09f20c6417082a706ce1e44253929702ee19dc1c4417782ee0ad21ccc0570ee6195c18382c68713134c55841bb85c240bc0dd82a686c302dc3dd434f9aa6343c1c4433b86760b8205bc2e1016e0cee1ed8144825f04bc165c6811fc102de28480b70852140c1e982cb06be1edc42e98c685970c941e985090a0602dc17082a707b20a6c21482cb07820c6419d850b0f7e4c642ba82ba86771e4419283d30a12140c05b82e1054e0f6414d842905960f0419d977b063216e4285834f26320aea1a7c0570eda261a19dc319106a28e44d78a351872269c17082a707b20a6c1b3872d0a060ad473886250576382c0cc83790aad0b2e104885f09ba15ec1a9801b2dc25dcc38a85b50c2902de3c882e10a0614242df833b028a0f6c1b383d905360c641a786d70412217c30282bb0612480c2ab861f06c2214c23d888508ae20f451a8a2f134e32542218441031606241cc80b7056a399c3198fff11e213f41118601059612da1ccc6030f7d0d8636b85d92ece1c52184c359061258a21a7c2e1028a0f6c18c832507820d3c1abc2bb06a34c641c7434f85c205141ed83d905360d9c284872d0a061db4c0e85570c3e015c41a8a39135e28dc78d8a351872269c05584c91c160ce41bc87ed056a17a42a486810b110cee17085030a120d7c3b387bd0f6e065428585bf0f220f4c0a2885d0fa60f6cc638d891012) (ReplayFast.packedGroup 6 0x7c0b2824c8183256c3048698803f001442d800d028a2f545c9801f00961b4c3388cd50cce04345c0853306d2112c060893d13c239046ba8b6d04ce12f4166862300a903063388d53199e0e4c06d929f0c92067c35a84f909e60d6c7f2852b0f223c22025c71b177a18942bc401f97262f54543871b028a1b8459f801f102218943158bbd1a8e1b4c3338b810a664254526844b01822784497879d0f3e35ec64a8e3d14561e14223401f8e3605142ba9098800b216c0068145003e0594062859f06be001436986710096199c6ca853304d227846ba8d7b04ce1f0c02f84c522764a5c60784d30f8218246298309098605da134c71b1aa6343c66791511d9e422c4a688a327762dc411d862d224621b430b84691079001600281650e36354c687915118b209a44a6862516e909a60b28382818b05940028d5322a23b34595401f801a051438d801f103a167c5d18bd5150e216c5128a1d0aea30ac60488110c4a18b43158239177a3354025810d17022db4b2980c50779007e0a29525000a2cfc5ea84a10e36354c6678ecd0d761e7440c8bd5150e28742ba88110722007c22a8e3d0799090e57f82ee83bf25f449441b78c4a628c5e38897164906061b383ab1b21048e5438bd5314610ac3ce879f0cda25cc40288b90ef224ac0a29525167e206450f8d530e76289467c8a1d001a18bc0c08b8123d60da4b238521211a510c06440518f563bba006c051001a0a34192831905521c6c3d282a71b7620d451a89d7134e34744a99305055102e6233824324bd0036028868300a2003453b8bcf169e2f2c40b876318aa287c65b8d0f222620e48e983850cda008e30f84b8801b0144011800d0c3e35646a98d0f24a2228c9298bf8801b01440068023150e2f642e387b1143e289c38d8ba31aa632dc68789af2eda048c0e2800102e60fcc59280b91386542c8b69251129a0db42f6858882472f1c5ec8a87215224b46678cb71aa6187c9f883df070e0fb464990df1e2e2fe44a985051e964974439845311aa2644091402396ae1c0c5a9400d8afa00340118bcf29720714685402380a200340a281c51032287c68780231a0e3bec5c740239032287c6a9861f17b22e4cbb68394801b01440068bcf07e2417ca598a74801b187c42f814500a209a41e9800102e60fcc24a905f296600340ef820926da519426c83592dc2382423c81b70fad00361348001028a05cc1e98495261a217c1f98b25001a082486780572bf61a4c26c92270366008a134c051028a15a477d871b028a29fc2b8405180a20c6415482a70026129c2128a7480a315f43ec847300a229dc5e78b4f07e609b2028c47304d20514028881718aa287c5128d53196e45444c488a306fa1cbc31d8b7080a311cc13481450e362e8ca518a87102e287c6a990e704760dfc5c08051071509a613481c507022d3c0b983f30ee60d7c58e839910ba0136837804c870309a40e2800107a605140b983f30ee60d7c42e8495337e4c3422493b315ca2c947fd8b1e86fb0e041be8d492cad09a62398269169111ce0a284730b232f3c6f08b7888e7051482f856902ca29d423985698c3e2f5440e8a1f1aa632dc92886bb07be15a4319458d97ee1bba239c81b143e203c40884728b1320441bf838119890e661af8421073103b623480ed232511ce6a98cb71a1e42a44a692531f9a11ca2becb491762205c50f857ba2a22dca21cc4691a150fc60a2836916f1003682f861f1746528c5ea89a52a9610e45b68b251362278450f97692a5608e440e8bbd22ee1b3c1f8800d1c35077e0ef8b108af320742baca1d2c8e2e022b8c81d143e42a440b8a1f1a1e494c6a98c552c36185c47e906106da17b4b1d8c3684db09b440b456bac8e5baa1dcc81b03ee09b65ef8a1e84d32ec40b292ef16e50646315862d06de15ac1dc83bb04da09a408981908ad712242438a3f152e587c437429d86de09c498a8c2128d222c43e68a3f152e21bc11a829c8ad3444c2f64563903a488c5128a1d0c5a18ac6158c091c7a21bc11c8561947e30822afc62b0c5a21bc445888305fe1aba2abc6cf001901460288951111d124e50f8d530d7628a42ab86a50f3a3062100c201092613722aec8270575155e38d8367143e28945148d53199e248c49689ed129a423461586a5277603f4316975110de222c51f82ff0d5e110c22a88828a9b043491e453bafce2c7a13ccb67276a2eda097c27904064e7a05cc131131a04bc05c88208a732de45b98dd516e114de9118b7a81a70dbc30f818b021e038406944ada4462eaa1a2d7750f1907d623e8def095a07d41a2858c8a6b488c5b3451b8e4e1456437812085871b1cc8686e8824322fc43f81210585144e3d3850d27460fb218ec013063a0e3a1c3ccb707be33c41c343959036287c65b83df1aa60e54928906106da17b433044b9a11612e44a64395901e206c50f8ccf196e0fb444092510e3e1804399839481e70f0430f8db105761c6c19283af077e0e3c3e298e50a2607bc2278515053609e44fe80f28a27187c28989c7138a27b44dd86c70279144e6bb8c930a25145630f8185319a03a44d388a88a2704f455196b685ff1b1417f450b9b620aea283c6d72dc2256c57c44fb96623e3c2e49300899f100c12e80fb273e5362263ca27135e287469786c31c2a0f24263913121e11136cd88723099d))) (q (q (ReplayFast.packedGroup 6 0x2720afc52503d103d609881450422206c50f8ccf02f62e4c5ea8b810e46112c1b48393238e036c5d88677013b405c0d1404d828a02740268384806b0e3c02182bb17de0f543b38034809b02740a28151049a027407a8145009a057c10994eb05de12145af8dcb161d0bbe5d58dcb163d084ea7582130086207450f8a25143a289c5088c2b1a5e0db41b38a5b16c209ce5af8b5d07b62ca2021c20910ba184434980432c2a37dc8f286d72dc244ecad14213975629ec5db8b67050a0d9cb0a881d0d825b841868ac682bf0134126809d01ea051405c8767006a0bbc0af403586be1c1c21080352275013612686e1013a03d40a280b90fb20404026828504261c8c40e8a1f144a287467c8989185634bc139862519022844aab83670d9e2c3c5ae8b29053f14f41374273903a289c6a29129143a30245128c2b143e2e5c5b08b19166608e41b3975104e2488c81a804f211a501431691430466235a109c04d049a02e404e80f5028a39443448fa11bee0a7c139910f04120404142885d0e4644ec26d844928260214b6182fb0c7a017c70486f3066e191cbb2826701b6084c1c98935125e30ac6048a0f0eba40f4312862d0c56173c5378b6116ea1bec33d428594f62edc5b38b9d16721a6c40e404d849a02e4080809d01ea0514026828505df3944911862516ea0dac58c4285976e2d9c5ce8937163d01361af876710ba3e84026424d849a051404e8150849b05141be809d81ea05146ca809d0499081e30883091f0e31c410386be82bf2dec5d5815f1125027604e80f5028a36541428bb1244a2f52142c145013a0e1c0a2809d01ea1f640a18de107722dca04ec0f5028a365404e824d86320e3c009888508ae061e18c883d145e325451b89f1110a0d341df872301fa137c1db862d0c5628fc43780c985b2111c354878e813b061c05c902101ea21740a280c9150e2db45ea8ba3049a1d9c1af8723103a15d4316809d0db6212c7ba409d944a30ac42e9687037211ec89d884d013a1f1a0dcc09110a6006c3e181b9061d09360c380c9017240845d18bd501ea2db45c08a87028a36542b18b3e830f02e4810885d0da619c4b438667010e041c3e98d730d6e1ef426240878ade021a064c0b9204203d40a28d9510ba03240fb8eef10361e4450f8a25144e061c6879151185635144d78b2b1f9a2ddc5b88b5916f62c44ba8823902df013c12640c9828637843178a5f16f63bbc40d8723087241843c88abf143e061c45b897d199e2cac064915c81eb05140b7838329d603d4142831881eb05bc1c194eb028a03d41778b8081eb53ac1be838b01ea0da41c8870109590e469118b1e871716a4205820901fe5b821c1c16f028a1e6c1ac8383070e0da45d88bd5164a1c8c4d543879bc20e0e5b98b110c3e3ad20b7c145017205bc1c1838586320ad4212838f00262214312872308ae49f21c1c0b9028a05bc1c18151977a2f543128150870702e40a2816f07521f641c186e1024604041c2881d143e289450e9151185634bc5b88b7b16222dd45958ccd0e6a1c8c312946909610e1624a885d0d120a7c139936c870702e40a2816f06fb206c50f8ccf22a223345bb8b7b16ea0d0e3618342832b287c50e91511a5e060eb938b7682df125442e8091070205bc3c887bd032a0df418c83bf078210941c788850e46454422b89e1107a060c51a8a37145e27f449988f113e224841868eb718c203f41ea8233047a157a1bec85d092a0e040b787bd032a1e44048879b06fa2a1c5e38b81164a2f546088723143e289450e8575199e24b44f68c2b01fa060c4fe830d1d6e2cfc71e90ab0abd0e06029867109790df6780816e86d74544c83416fa042217424a818702dd0d661ac831884d309a45a44359910a0a9c14d870105510b3616686b50d6e19aa137c01d009e09bc8e2875e8697062c46b43098cf2184443393b885df52ac5ea42cd9f421474bb242c199c220d2134c57b1761093623188348477389c59c42058de21c8433241ef906a0b0c57741e98cee2ab4c1a41df90b619c43698699231e42442ea81068247216c24a86f90fa6081204dc2c1013502e6002804b86320a3400684a71a5628d44eb80130e6e13e418c82a7017210947058625056a0efc442846d08ae036c02593310ce60a6c15d812313ae448c39c87370cda08ec27f897d06d623c2091c45706d2039c8c94005800a16445a7401f92ae2532002c145000a0034317801f02462f1c40c8a1f1aa62f64bb688a3144a3c6c4f6892d0e3652cc41f8e0f17aa0c4472c8d5703d1048e00f8819143e343c27a95348097192406d8a9c803f1f6438d8145000a206450f8a251452354c6678c2b1112228c00f8bc717aa15d435d881100962e4c091845f03de08dc1c884b5048208ec0ef834a8247206438d8575143e354c5ea86bb145222245128c2b13da24b46678b81089637ac11b823b0abe25f407e879d0cd9012e0068005028a206450f801f0e3615d43128bbd199e34f45c0804b032a11546f882dd030a22a459280db26625cec8d0404b800a051440c8a1f1aa6228c00f871b0aea18945de8b8110ba18ac316881117aa2f1c5128c2b0fb2048c2498b6d092a3adc04889fd0305007e6878d2a800b05140028819143e007c0068145000a20645128c2b0096031636986710cce14ccae8401fa2a23bec5be4005800a) (ReplayFast.packedGroup 6 0x932049c28906ce1cb41f98bd9150e024c41f8fa501960cd42d28fb50515032e3bc866d11f6032a046c09716ae007c59283f3000a01345ec8bc7011a2cfc40b8a1f199e0fcc5c0907b102e287c3968a27135e28946158f1b199e0fcc5438df1012604848a088a10f2e2f52090c3f31be20da454388ab0cda051c8df88a112fa488c3da408d812e205c5ab817b012e2d5c00f8b2507e600145e3804d17b2205c50f8cb725022ec420484950512289c4d78a251e36333c5f684e10a3e2e041b48df1011a048417384531ea2487411797670e9902362fb86ef03c245042d287e306721e4426a84d108920232090cbc7164a205c51389af143e024c3968a251856333c54386650ef219b447d8c9310fe5d5c0654093950e024c3638ade8197091c8708872816b5d4411c81ee812f025c05a801f0139025e04b80b51dde1e541554097809a206c50f8d0f2a69007e0658097150e2d5c59f81731032287c50e8c091a5e04845b6836704e2302c1de81c902ea2ef43128c6b003d05d604b8b5702422db41b3804d019605cc40c8a1f21162cfc5128c2b17b22f9450e8c0904e20ef46058a27135e3c6c6678bc70942193c0e48b5716da0d9c002872d009a2f645438143170241ec0ba818108aa324c1198c6d018614520bac487150e22640ba83350f5d05d62438a870f6a19943ee9351147d0486065809716ae05cc40c8a1d1a5e2f1c205849520fe414c5de40978196013425081870a0602d40908a7317862d8c59a935d10320144530836718163f6c50f8a25143a10e48458f1b19f230ac604877900e20ef44ac89810392160424583b50ebe025c7da91470a86156c3f541218942032c0c38143016a05d428188191dde342c0288a25143a289c3d6846908ae3c6c6158c091a5e26bc0ca81f70ef201c4332895913021d2c0908c9316c22ccc1b3827118160b0c2b3848b1f6a45ea0cac0cb030e140c25080b502ea342c22b84691dde1eb4028864f0a06206450e8c09144a30ac78d8a1f1ca22d6452f8b2b21161de40388271181625644c083bd03921604245875f012e3ed48bd854282eb01340ba4187819602d40c38b771fb62cd20c3c0cb016a05cc24a840b0f36206c50f8a1d22a234bc8298b7482eb2df47ed8b3a819712840c38001016a032c5b6804d178e2f6440c8a27135e28746048a1f199e0d9c8458a87028605d45c0864f032a2ec430f90df129a324c161851a832b01340028bc706ce2f640a1867709da2e8c96689cd19261bbc16186c105ba19a42a6821e82431b0c52c8e14819702d40c38001028605d40658de116ed032e3278e51016a000402681f710363bbc50f8a1d144e343c4969151181226bc7e695c72a6a24ec5ac82c319261eac84580710cca265443f81210b2a48f431680ca830f02d40af817582ea2f1c5c08bbd06d2205c361862520c2287c50e8a2726461c6c65b8d2f135e2e8c5e7837903322ec20bac04d02ea06540c38fbf16ed06560ca8816830f1db402b8199102e287c1349151110e2dd20bac817143e343c8a899b916f1057e24a842120f90546af685df054d01360268001028a05440af840f038a0ebc1c78013110a0fac391829b2ed20ad43129647145e30020afc151028a01340008123071605d40b985de82a3013400081450fb2057c0a881c5081e101c1d78427084a0f041c7888507aa0fac3919151053626c40c382bb00320ad40a086a10551061e39682110332065a0a8c15f009a00040a2818702ea05cc1f78319084a0e3c009888505361c8c22b879b02a1061e026800107a6217424a835f337e1374a3d81af0cd5057e0a2804d0002003482f815f038a103c20383af1a5610941ea83eb146a0a6c0a092710569057e0268001028a0f4c42e849502be0c640098885051a115c41e8a3513ae3b341ea835f337e1374a3d81af318e03d46a1820c82bf0134000849510ba05141e983f302e60d7ccdf844928f6631c07a8b25163e3fec58e40f586be21743cd85a920de566436f409d8d463562026c09d063201342138013071e0514212872301ea054615a862524f903d604e838f063201342138013028a10940c380b9028a013404e842500260e3c39180f502a207a41ac415185360c6421383af077e0f0441a86a1153a07c451c8a3b0552036c0738871267626bc4448827096a380415d83131e461ba42f98a7081eb02741c78723063201342138013028a109405c86a1153a0aa406d815f0cee192428f81a3030d027604e814501ea054204ec14501ea2f54391821301ea027442d8b8117aa1b4c02680b90202335433881df0cce04345b6849f0a661d6c08382cd167d07a605c810103bd02760a2809d10360df40bdcbbd17aa18943918574813b01340a280b90fb2027407a8a8717262f54cd08bc7164a1c8c40d85751022187c0f4817b16d90936297875c83d3206c5ea87230aea187c5d88a291112289c6a28a251856287c6678811178e2e4c32783a91702624c22590c51bd611fc1c984b51c02036c4138ba3047221ac84d84c0836b1d9433988270a4a469c0da858b0c1a1af20afc76502bd027604e804d028a03d45c98b6d17aa2f1c39181e904272ec430f857883d30d9c5ea8a870c5e05ee1628b8081eb0134cac409d809a051405c813101ea65645c98bd517022cfc225872306d24dc42ba8c6d0c3e036c5d88677104e)) (q (ReplayFast.packedGroup 6 0x1d32068c4cd14d501a60008401200e01a204fc76501ca0eb402c839b0002039402c876508024fcc6dc949d0e2214642c5809f01a21d1a072c00108021d940c640df8002100403f84712ca25cbc1b140d18ffa0f3a040c0010a4a020441340cb800219c487b9137010636e4237825f10ce1ef41ae84d106160caca6e812d1b4a1b4c62286431ae621843ff40c78002469c2dd81c28173669c95840978002105c33b8c4681033c046d2406386de045c40e8a1f144a28744a68c2b181234bc31486271846292491e848904ea14bc44d8757200a1f3403140098f4a34740048836809b001441c846b2609012e0008259049e48d4085402f8002100c33884bd1d6e0294369801b0d6a020433386030a96573c05b401f8b9e28fa006c001025e6652002c37b000301340008145003e14240028319077e0ebc2138325069a0d9c017800d05521cb468386a1146a28dc51d985110e21c94393893f1e362224072886d10de23d402587270172091c34a8097255902e67fc82b9012f1f24170404b8f561eb4300402f805e00140a2801f063200041d7804d064a0d341b382b50c4a012c146850908222214144915108fa24f44d8989b184637f488c829b0236066415d8019012e28d449988f10b06397a04bc145000a0c648a8895f003e0d3402683250002109c1d783bf0a1230047e687ab03e9012e38d9700805f00bc327862f028a007c002834d06ce013419283190002109c1d78509082222140a6915108fa0aec49e895f095e38acc86810d19aa0f049538c8730a2031c76b91a2805f007c00085090171007e002804b000a22140178001000a0c640a283af003e0aa46838a351266109c1b48dc12ed20a6a017c04d0002001418c8145075e007c1548d07146e3c6c51a89a7064a4a04167838f083e0a6cac5821107a9007e0008005075e051400f840707d60f540a0829a803f00140268325063200042138145003e1b4c442909105360b3c1c78317083a11b439187c505b228dc06f80e713e20b2a00fc005009a0c9418c8001084e05141e080b9071e10948c9931901b61572002c145003e00140178bb11ae2187c5128c2b028a013441f95d12a9e1d4c2ba4005803e0514002802f02f635c2002c001028a0714002801f009a00bc5c08d7108960da46368a2501b630ac4138ba3018a007c0a2804d17b235c451389af144a262478d8a87178e00de41f80d0805f025c0a2801f000207146b88a1f1a1e5644155401f800205145c981c51032287c8a88b6e8003013400f82a706320b3c1c788850e46115c00082b50c4a15aa000c01f06320a9c0178001006e221422b804d059e125407697690536032c15480eb1c9d041e3698671097a5322076c02f0002007c02680ed02a20f5418c82a7110a45444f0838f064a304c133842c81db007c18c82a7005e000401b804d110a115c192838f0f8a217c24a828d0f4a4db419c8f88806f007c025802f000212541e9801f006e0aa483e801f06320a9c14d9281134e28d42094037803e0f0418c804d064a0d5c00f8319006e104c51a8933054e221422b8369104e149433980db234a2ab41cb86bd045e16ec3a64037803e0f0418c804d005e0c94153828d0e361e9427a8ca51b760d3c517837f09f2280c01b82b50c4a283a01bc01f054e0a3402683250632329412083d5045e1e94006802f00020f4c0af80ed057600dc16340ed805e000424a83d317da19cc0b340cb90be1b4c429804d19aa19c433385e3020e1f5c413832914ca487a017c01f005e032c025c2b50c4a012a065c04d003e0c941538319110a0b3c1c7915108ae1c8c4f081730552187c2b5404b854e0c64026817c806f0ce471b402f803e05d4154861f06320f04026804b0e5a0c9415383bf110a104c1b4915108ae00dc0659763146a28bc07689b1138e280c0ab80e50e4a1c8c39389a7192a0de414d836110de0ad448a818107aa08f401795610e8206240a34181803e0efc393872510f623ec4378319054e454450183c1009a0c94144815f0436160c1a682ed05d61fb4af885f1147d05f6167838f084a253a0bac01f06320a9c442841306d228d40ba82b50c4a07f44784175803e0c6402683c1054e221406580db00960c9441383568097007c02541738da619c433395d3071d055e0758839232628d440889a71bad032e1b48c1a80e33d6c4b7897710d64a6c038409d9f964bea049d2e50dfe207200fc09d16ae024c59283f310322e041b4817b009a02745ab8093164a0fcc40c8a251856007c3698bd52ba2488c299861f0cce19c45d84093809a02745ec8b57019605cc40c8a2518562cfc00f864d01262db2065c09d16ae032c0bd88168197007c104804d0cfa5da4000800510be0b24210808d02f902760a280cb0002007c04e81571ab205cc000801f009a454435184cb0949055e0658d59009a45445bc8ddb0e360d3a04ed7690139048643f833d0845032e0268819143e343ca6b4097809a2d4c40b8a1f22a22df2046c68509d9007e026809717b2205c5128c2b011a2db400f8b3f01272f945ea401f812e2d5c0468b6d06ce01345ec801f102e289c4d78d45143a34bc6048a2518563c6c50f8ccf196e2c941f98005178e128494093b521162ec45de8093107e0bc42fc814d1745024e14483f317b22a1c04997d525c607b40c086c70d8a17e40ab858303f2) (q (ReplayFast.packedGroup 6 0x30ac6048d2f2ab2569c312853d18d63744972812b1c360c7c3678377157503e6000825d0ece311493495f90f224c0a044c18701f205140a1801f032a1f64369867d02f602240cb881d143a3024b5581b10e46187c5078f212da506c65988b5f2a7657ca044c00104ba1d9c0448666830f000407c8143003e06543ec85ff2ed2207450f8cb701a2061c40e8a1f196e034413681a59e422e120bec86b058103e600081450286007c0ca8819143e287465b8d0f181234bc0be81a500ca381c07c816c82fb00040a187d9080a05c40be819901a2065c13681a39a2e2e120ccc001080a66540d6810304ae4bac09f864b0a3e57ea0bed457000105c6000840500ca43ca0a2c001003e06543b2838d028a216c08080b302e253ac40e8085143e28746878c092d5628441b79295107105c6349861110b61b4c9dc8d830b6606c435f40b380021a4c3088765080a05c47c397ed016648ac19692eb0e3105160008195071a007c3ec8819143e289450e8d0f125a30ac6048d2f028a05f4b9b9559107220d431286c31c2a4a547bb8a110d560ecc3c194a482fb00043b284051f0e5fb474d832c828b000440c8a1f1a1e050c03281971a2e298c5ef8b8481c7343c65b861f05262b64569401f8002065403384a10fb2038c00f86e1041e07240cc8285103a1c8c5128a1d144e05a467c8989185630246978d452252051411c81a302fa018cba8867b16661224138804f188505f6594817d16c1076639a826e83472c2c58786511631066600081c9003e083c071885d032a019c06586d32d0e207450f8a25143a289c65b8d0f19f230ac6048d45225207640cc81a306de077c3918a110c3e18b45ca968103c711ec0dc41df86de32dc59c8b9d175609c430f863501a63ffc011940505aa03a4176866c83472d7c5b38b5d0c3e18cc31a872309fa03a413d81a308c1066658b861f033107664968cb716b22dec5888b7116562dcc39182710c3e18cc31a82151ffe501416a829301d20bb401641c98002007c10780e3032a019c080820729d6207450f8a25143a32dc6878c2b181234bc06880850332057c3918a111d860dbc1ba837719021cd45af8b291cce51a407481c590d622740d1cce11c690666587836f0721057e5b38b39176e0dbc19740e584da2c5a042ca1f196e0344a75815f16e9007e00080e3032a019c04a80e5010a207450f8a1d1a5e04d400f816d97661894c69401f903a289c6a29129143a34bc6048a1f1a1e47440b68279068619ec5998b6104e2007a0b6cb1f06862c6209acb5907122dda072c00101c620745138d45225226bc50e8c09144a30ac50f8d0f032a025403384a10fb2039409a81a3106a000440e8a1f1a1e20e48e880e3144e35148948d3d032a019c39687d903320bdc406880f0e4614d459c8bfd181610cc0b641a3903a289c6a28a1d181228946158cf917822cd49ae8b9916c61bc4a34804f20320b5411c9143152d066600080e3103a289c6a29129135e28746048a25185633e450f8d0f032a019c25087d923a220e417b8199034605bc07f8b2882df08e4a34816e8347207450f8d0f23a228746048b2f16ba09c400f901883332d9c59c95ff04762e741b782711f96173c1618a9705a904d658d8b15161e068c58f40ff86de02d2072c005103a289c6a29129143e343c5bd8b1116e22cac3908839106a013c2ce89ce810b065440e8a1f1a1e3d1400087652fda3e1c04280670e8e1d2428c82573316166cb9a82e3026a577400d89fd0fa6152430385e6812b000442e80670802125476d8091203a099c5668283103a344c9188a250f861d9404a40e38002065403380e3041e15dc0218087050a20743918a1f144a28745138cb71856034407f40e38002105c0a1819500ce039401e81a5188e025c0718285103a1c8c50f8a25143a289c0b48d0f185630244d7836f129a18945378bb303322e5a0d2c7d9032e207451389af143a30245128c2b143e343c65b81a519e209b20d2ca6b17562d7c5d38b9503470dbc0ccd1d10169065e52f818681cb000420b80671db61e6c2d480e50d820c8c40e82830406287c50e93ff332a32dc69780db242906560b28db4831b188c33c84bc830f09b45b94181a8d212a20bec735053d05ee00081730d12216c369944d1866199a0bac0010c22040c42d94510ab2067c7099399284505ce0008103332a06b4182940082cf059c5ad416996b22dd40f18b708137216c369867119aa199c709996503b2152cb6281a50135059e5c380631625057e50e8d2f16b22dec2268b7281ff0004697820f0086021ca758285141e3b0c07f836f06ee09ca07fcb5902562dc2043c001082e082407f8086804319c40104133800243dc33a846f10ba099418386110266125cb7084c3073d04ce00090f70cea11bc42e82650606136c30886450b161bdc3f7805e8043000487b820f0aee21743698cd5015a11bc1ae81330b82014c93a802109862a220adc001082e0052048c00110ba125476d88d302b604e40488adc82af116c41e41518002217420084951db66654133901d294a1f0c689815b159905165ae8b9700c62c520a0c2d90f1d04be3b98d88825b0594777411b8002234c24a820f10ba18c44a580f5014a05a4269410b86820bd415240ed89024cb2075cbeb0001007e40c8a2518560814ad7801f2949039e00090ff07ba) (ReplayFast.packedGroup 6 0x2c94cd085c7143e289450e8a27145230ac6048d2f1a8a26bc44494692e723dcc053803b174608e400c8d77213500eecd08b25178e2e4c3ec85550eca030cc1f8bbd0d8600ea061ccb7150e2ec430f98cd1d421bbc36282ff131603bc57582d111c1029e0028b3f143a30247b98bd5144a30aca348a291112289c4d78d45143e27b46a98bc70e462a1c3ec8bcf014e40dc9c3864f005603f412980ed031e194c0a9909b0396030cbea87f281db4e1c5148889144e26bc1e180ef0d8e061422781a11159039600e8095178e007c07280ed1746207450e8c091a5e5ce400c8171177903b60728095003e00743b284190002039404a801d178e007c2028171033248c45de8bb1027e1b0c90d40e5812a007c00e8b93179e206420c8a1f196e029c0068099019b0c045d140a78002206451389af143a34bc5e78b3f178e2ef413f86250d8638541e48a8513aa2fcc62798a5019a25aa04cc82300010256000801d178e007c5c980953342026412e8767014e016c40f8a1d14523024444812b2a5229b47b740a78ece2c945c98bd5170203945b6836f014e60fc5de86252dc5029e5d8870b1ca502660028001003a025400f99a1164a0a245e38b9317aa2e043ec8bcf04a2206c50f8a2514524e1c2738d5313da30ac44480a70056100c62c80fd045e0e7c22480ed046e026473240a797022a1c5b695292ea213bc121409f8002100c339839f234a2ab4343409580022854000801d003e2e045e78819143e32dc0478ba302c600a4180408f80022f1c3b9850100ae2ec430f8887026e08445de401f800200745ea87231702007c1078b6d06de023c5928095167e027c0538ba330e602140658bbc814f2f540808084813f00041078b6d06de023c5928bd50e462a1c3ec8063177a008404240958002083c5b6836f011e2c9442e8bd50e462a1c2cf8ba325ca2ef440e86d3143e289450e9687142242346158c090c5a08e40f1802c811f00045ea85770109007e00084a1003a2f545c087d9178e007c5d1809f00ce2cfc0538b25012a023c5b6412fa49251a461a40cf8d8e22c2047c271009e2074a028a25143a33e44c48c2b18120b549249469011e4062053cba317aa1c8c0538b6d06de09c40428097177a18943619290814f00045ea87231db6234c3cd8267021a2ef48bb8f34813f2f1c5ea872317022a1c5e7881d143e289450e8a29196e30ac6048d2f060208e400c8bbd0122056c5b68b2506de2844846862d005a11ec51f886f0cb2022411a8b3e8113000442e8415200e252c1068ffd014e06e2016c36f20320eec089852e803f00045e38bd5003e2c940168067167e01640348b6d06de02140da8ac9177902169128bb080d30004033809100d2027a016c01f164a2f1c42e84a117aa1c8c54387d9179e207450f8a25143a354c67c8c2b181200b459f9037007e2db40c98ec106de3084316862b0f8611ec7e8829c807f000442e84011db64074141820302a24e5a016c00110ba2f541af8631025e2db4b4781b706de16f44a58bbd142211c410681d10c3e3ff433486731761007e000803d11a61e6c2d4810d06463584067401d803e06543ec8089005a021440e8a1d144e30246a29129003a04ac01f81450e463c840b3414596ce2e345db8e2d163d00fe5bd872302d10076044802d010a207450e8d2f144a30ac4c48cf9003e00fc37087d9028a207450e8d2f144a30ac4c48f21171a2cb45c38b83162651a429e8c6b0e6a00720a2cb1116ea2dc4595853d18d60762042c01f011200b401f81950fb21d94080881d143e32dc068814501ca02147908b8d0e46059a0a2c145103a287c65b80d1143a34bc5128c2b1a1e53ac0d286351e422e345968b8716262844a348c6b0e6a03a407083750389051640e8a1f196e034450e8d2f144a30ac68794eb16f62c445ba8b2b16e631ac39a9469337605f2072cde9000100fe40c8a271a8a44a40728f211032287c6878b8d171200fc5c340e59032287c6878b7b16ee2dd401fc8350e421c8c2eb402d8002022400f8195007e216c36980ff005a19c433380c121ee127c3de81f3226d00b60a2801f011200fc07f87d9005a20745138d452252287c65b8a1d01ca3c845c68b8517061c8c378861f337612ca016c81d143e24b46878cb716de2c445b88b2b16e647d430f8635336620e477785370c66038417b802d043a0864a0240c190b603041c04145832a1d9c7809269000103fe369885b031a1a5a01fc089003e065440c8a1f144a289c6878c2b1a8a26bc01f912901fe04ac0a2964f2cc6378c79091d11eee2cb40b78b82828b20645138d45225226bc5128c2b143e343c5b78b7b16ee2c445b88b2b107211940b7412b9bea000207fc819143e343c51389af143a30245128c2b0256598c6f18f2123a24a547bb80ff170504ae40c8a27135e28946158a1f1a1e2dbc5ac8b7b16ee2dc441a97510e421e8c41c8239209a0c6a01fc819144e35145128c2b143e24b46878cb70e5a1f642aa8765307e20d4894879101ca04ac0a281a30c3e18d4cdd88392cc63c8431982f71eee2cb42d3820528d20bfc01f41459032287c6878835144a30ac5b78b7b16ee2cac8fa8ea10e421e8ca34866505fd04ae00084cf050e13e407c91ab170a2d7c4208ba681f346ac5b94089803e06540a28187011203e414281430e4605a440e8a25143a))))) (q (q (q (ReplayFast.packedGroup 6 0x28944c48f1b143e343c096872d106a20e43c8844901de02d405b88350f5624ec5bd948116722e74836948b23a20dbc027809d058601c42b240b7800251bc12e841509a202da05ac003025a018440c8a1f1a1e20d43c88839089203bc01c8a271a8a44a44d78a1d181228946158b7d173e2da48e8836f016a2f42077c0012e5e526c958829904ae05e40504061800204b401c800300c2206c50f8a25143a289c65b8d0f125a30ac6978d45135e20d489480ef17862ddc58d8ba7239a25543d587950c3e66ec41c930508ea19b422480db1f764ac4bd684b881df00044968d0f196e155439684a11072112417b8f33009a474403180951276255464987ab12f211d4332866d12e61d2c07795f70c4a1b0c27840ef99261d2c2b395b30c3e18cc57685110e4a32ca04accb7175a2da430f863306de284417c40638002100476d88d301f604340314061825a000c40c8a1f144a30ac0308bc3012a05b40a680c7010102560008edb04ce5532030c003025a206450f8061000200e40018d0f125a20d441c879105ee366c0e1881b143a289c6048d2f1a8a26bc09a912923a202543d58c930cca03b431286c3002e31ec2eb86ab09d61c9c51540ed96c228fc33d409584922ee45b48f1316410186000840111a62fac803810d1b72031c40d8a1f143a343c69788351c2a0ba2004c00111a604340308bc300122efa030c005106a385401589c28073000c01c8a8717b22f1c0308b93012a03b45d1881f144a289c78d8989135e00da076c001000a2e4c5e3838d00762ec42e384190376289c1d48171135e2ef46bb84c6812b00e40308b9300062f645e38a87179e206450f8a25143a289c6a98f1b131230ac4d7806f17464b347a983c680df34bc5e78b93178e2e04037840d176101be0008bc70206140420c8405013266545448bbd044e582c70a4061800200e40018bd9178e2e040a184a100de2ec42e3861f03763c5c5128a1d144e3c6c6048d2f135e324c04a806116da00f41b78ba305864b34377809d033a087a030c001178e234c0b88060812b000430f94a3026e234c04c8061821a0182037c001000601bc703803b05320152037c03900de056c0b1406f8002040c20b8049007a125476d94cf332a45841014039800600e4743403b8002040c3469190807304b401c81430006128401d82991032287c5128a1d144e32dc68789891856302469789af00de20d43c88095015201443d6804d01ca2e9c30f811e81cb474464980b919ba17e476f80c38dde1b1c5fb40b996ba299c597836f0cca1582054ca7f04da2eb2026ca5f16fa2dcc8e9804c812b000476d88d302e2099c086806325c101be001803b00720a6409680558002105c08183a304be401cae690ff0a4e053a01dc001082e04b401c80030aaa00f44698171021a206c50f8a25143a32dc6878f1b1a5e00ec06894eb00aa018c5e18ba7166a2ecc8e991cd23a24c4c73d973118d619943a886cf0241018e00088391c2a112405c8ba480ab336c5bb403b8356000201cc0010006206450f8cb71a1e007cb48825d1c0e20d43c8874d09f203e48d581a2803f04b40008819143e343c4ef8838803b287c687969080071f6400e8b8117aa1c8c00f8b9300761b8401c8b3f00aa2c9404a8063174601bc00197392f262504615809a80072c945d1804f0dc22e4c5ea87d901822ef48bb81d30f861f3c3e6800313062a2c0e789b90e69000e5de862522ee2c945d18bd50e463174697875d2a56386c133826b0d82043400183d109c2256c2a786090bce0afc0eb80a880df013c3918a8717623a2c30f8a1f144a287465b89ed19f2262461584c9047201bc168834102164d1c16a878f0eaa164c2b2827b2d91018e5928b3f10b62e4c5ea8723150e1f6430880ff0eca04045de94eb010a018c40e837506ee2db45128a1d145230ac69781cf28d2226c3ae87570cb6099c3e1810d07a2126ca0d4095803a01545928039167e00ec370801f17262f543918b81150e1f645e7809517463a2c50f8a25143a28a465b8cf9131230ac81d8c0904721324b9c8bb101822ef48bb81cf04dd02565e78b25167e216c5c98bd50e462a1c3ec861101fe2ef4312806317e620745b6837506ee287c5128a1d1452354c65b892d185634bc0e794690302226c5d88d750cb63f1c3428267021a1b041e8849d30f9015600e8039167e00ec42d801f17aa1c8c5c08055012a030c5b6979306de05ec04240c380022e8c54385ff2ed22ec45de8085103a0ddc5128a1d144e30ac69783da812b2e4c5c0810101662ec41108b6c80ab007401c8b3f0076007c5c98bd50e462e0402a8b6d2e725bfc4a0861f0c4a30ac5d88bbd02ea05ea02acbcf17aa2a1c0b9976917622ef440e8085143e28941ba83771aa632dc4968c2b030100e601d801d003e2e0404a8b2510b62e4c5ea8a87007203fc02a8ba306de11f440e8a1f144a2874508908d185630243168239005900e65928bd50e462a1c3ec8bbd0072018c5b64095800200745ea8723012a381c0958bb116da532c8e340958076007c00e8bd50e462e045e7809516da0dbc0538ba302522ef40bd91c71761029e000841b10b618443b986930b0a015c983858b09e66264b7091e71b3d02560008bcf08362f5439181732ed212fc5d894eb2946197440d403b803a007c5c98bd517022f1c04a8b3f01ca) (ReplayFast.packedGroup 6 0x1d5a038c001107e2f540388075903a0214512836f18562db46d5954e80e3000442f86d30cf233547598667021a5a3c299822910a65744041945b13d20294a938945167e01d45b640518006007c0288071011b207c5128c2b2a0101c6000801f00a22ef40018017170201c45c98bd9150e1b842aa808d1762171c50f8a25143a28a46a98cb7125a3c6c697888918d6027c5e7838d037a2cfa04fc0051a5e31ac312871b0a2e355472b837703b601ac2278f1707b21242046c001002e1a4c001801f170201c401d808d103266540d68a1f045e52ec6a9917309f2028a028c003002e007c5c0807117261b4c33e809f016a2ec440c8a1f143a354c60480b700a22db45098e40816f001430f8bcf294604dc0159198816b000433e86d302063354a2694510cce067c27986b52cca14ac12593990532095204fc001002e000c00f8b8100e202645b6836f011a2ec440c84190c3e287c1c698a312990236000824b083101c65ec8a87011a024c05c8ba316da01c45de40518002151414c8114808f096c5be401f80063a1c000812d003e005c00184a1016a014440e8a1f144a28745138cb71a1e33e46978d452252031c05b809f29d6038c05e9305107218cc41a80db089213e43c8946f008d038e000885f0802125406a8e9b09ad027e0008d0f196e027c3459305107224ec06d8449163e2d9ca3781de813f027c00040c780022df45d68b21173e187c0638bb913b61684ae540c780022eb45e880e316d2027e20080fb1db50136250804d0f5a36d2028c09f0006005c00f812d016a031c072881900a2287c65b8d0f239a03b430f813b23a224ec3368b1f16ce0dbc06984b881db00045af8bab09f6277c7e040e59bbe2dea04fc003002e007c09680b5018e027a06fcc091a5e1f82063c00110be100424a8edb11a6037c06a80fb268236e46e1820104ba080c29190b901560ccc2a993cf10a502d6000801710be1284096801f0006105c104808d012602d440c8a1f196e343c05b80b901a253ac05e8dc51072036c224946f094502f65ca8b5f00e22e9205cc2090ed102de0018819143e343c65b801f009a1eb477740b58006005c049801f013f2df45d68b690c3e206c1b799b5143d027630f937881270004104841710be125406a8dc2811b000401e8049001501c61b7809280bb000412e96a7006e581c5184039800219c466a81390c8a43dc1a99030803f000c00f8e86806f00042018260803f04b400b8003006e017440c8a1f143a302401c8071003e206401b808100c20dbc40c8a1d1a5e0ac431292231d1d0206000801f10be1b4c3388cd5029265ac056925904be11bc1d240718006005c40c8a1f143a302401c8d2f003e2d64588807102d22dd4a81880d1f7901c6000801f10be19c466a996b05a649644e040398002007c42f8b7d16d200e41b7825d082a66d41d1862517721b4c338996b24e901760008017025a000c0468037007a20645128a1d1856302401c82d300ba01c450e8c091a7a31240af407180020204041822880c3287c68788c480bb14ec587403996fa2da45908b3b06de09c41978a4915ea2ee201bc00110be100424a8edb01be03541338db909ae020c29384490cea02f451a88370f22039a00fc0010d12040c20b820902fe092c02e4017800600e400f8a8717022f645e38b25103e287c5138a29196e26bc44480611726668400b8bb10c3e35dcc668c930dde262c6b54017803e00e40018b81164a01845c98bd9103e28a44448a27135e28746978c09144a262478d8bc7150e005c0388b6d2e724ed45de814d006d01c60008bd9150e01c459f8beb006d01c6543907527ae2b9c8a09070802f001400f8003170200e4592806117262f1c5ec8a87179e005c0b58b6c802f000c00f8b8100722c940308b9317b2207c51389af144a262478d8bc7150e005c01bc0371745005e00f8003170200e4592806117262f1c5ec881f179e4e1c3178a27135e28746978a251e36287c6a98a870aaa01c45de86251c2a1b0c00b83c918d614fc39a8d5502220734436842e80e300145e7802b2332316441f84f9045e027cad2406197b2207c51389af143a30245128c2b143e2f1c54380611762187c0dd8c9301c202545b6836f211612e4161802d090e21f2030cbd9103e289c4d78a1d1a5e30245128c2b1e36287c4968bc700c201c45d192cd25c602545b6836f013a0dbc5ec8a87107e2f541788fa5244608e42af409580023b6c133943280e32f1c292807116da4ed45de814d234e19cc063905080e300045e3840111a62fac803810d1b7238540638bbc80c32f6440f8a27135e28746978c09144a30ac78d8a1f1aa62f1c5438bcf0e3601845b68137276a0dbc316862b00e22e8c966833b07ae4bb497181e715661ea47028f4a80e32db45e78bc717b22a1c2aa8c93058607e40ac406180022f6476d8267228251ca00fc0031d0e00e400180611032287c50e8a27196e343c6a2912900e2007c5e18b7716362e645d391cd0c3e66ec78b84610e4e2b4a00fc00300c2206450f8d0f00e220d401c82ad144e351489489af143a34bc6048a25131232dc096872d094220e403182f7009a474404a893b19260144332801f01ca02e475f85f91ce21b0407686670a6615940278b3880e3000c03890a11ddd01c6317803900c2000c40c8a271a8a44a44d78a1d1812)) (q (ReplayFast.packedGroup 6 0xf4072861f0062217c10480511e2e378c27c8449091e0c9c27240518006002400f804d01ca050c02a40318002000c004801f009a039401e80e70c3e12ec0a184a100a2015407188171e2e3b7c2fc8db51bc666cc51380310d8e1eb422d89af0b19015630f87d91e2e00c4136404d80020024005804d005a007c76d8267028602a440b8a1f144a287465b8d0f185634bc031954c809b0004004800b005a05c476d800307a616a419182030a51007e000802d0012000c1e981030076311c011809727fe007c25d805101ce01e41f28b330c4a1b0caaa8b38803f000404b803b0206234c76d807f00aa57ec293801f0b5a13dc14180ab0aa100b60008009000600b406988d30016043409880f4805b002400180731b6900562968000801300040018009002a00b406680710c3e013412e88171e2e287c27c930e809b000c0168009032a0332016c001002a0024024802d00c201345c08bd916da2e8c1b7806d017200045d8861f009245dc5808bd480db00045d8861f17b209745e385c7143e28941798f1b0f2220fc71c404d800200b40248009002a018412e806d0172050c0548817143e32dc687804d00ea13e47e14075902e28746978a251856287ca7580751e2e32dc0688b5f174a0dbc845874480eb2e546e68b9680db000400a8049005a018412e8143094236d405488170f221eac3d68a1f144e1d3465b8d0f135e13e407c88390892116ca3780db260a29ac5d395b501865432030c001009200540308bcf176243345d14061ad2e00b60008049002a0024033819517022f3c5d88b6d013a2e8a00ac0010012000c00a8e0700ce033403681dd02ba00b40408817143e289450e8061185634bc1f3836f149e2c6458a8b1f0e521d12016c003019a07740168817144a018478d83e729150056004800307a6417c00a80cd29ca059400092e92702396a00ac0010012000c1e98049002a06545c08bcf177a2db403a8ba2802b005400040098002000c1e988d301260364bc78001012618c40048817144a30ac04a40d98002024c318800307a612549868edb11a6401c05280ef2d4e2fac6f480df014218fc15780d9056e42e442f820081df0004052808300060f4c8038edb04ce234c08680ef00122f3c5de871b0c4a4a4c8bb867501eb301cc9940098126000431884950012217c06a94b3273666fa004c817143e28746a98d0f1a5e0022077c001092a2bc2049c001000a000c1e98495261a234c08683a9051212840a18049026257ec1fe894901de024c07a8817143e287465b8d0f1a5e03440c19933015220d48e688390f56116c33240f58002234c0988093021a381c40b8a1f143a354c6878d2f001264ca077c0011d6e3de400d80490246046c03380f50b52604c2ee40b5816a2e12076cb8f07ee2cea073cb2f07ca2d72072d59d1661038e5b483e5167501fe0008db900fe5732036c06d0005037e29384d301cd034e59f83e516d903365b683e71649031e0668bce818b2cfc1fd8b24817b092c00040b797260f845b640b587ee2cc2058cb1d07f22e2a04fc00104961a142fe90f704fa093c33a835b02ed02365c983f7167d00960cc800100060c840d6999525d652ec08183d3151200940e34085802e3562014c029000101d61b7812880e32d7c1f38b1680db2c441f38b5880a32cd41f28b62805b2d8c1f38b1a80572cd41fd8b1a8047000420b8689188d007e000864b0c8e1d0c628401782ca354c68788371eee005c2288b83171601b45c2401796f21c7429c40038046007c00b80030119005e000801f00a22c940118bbd0c4a000c5ec8b81150e005c370855500562e4c40f8a1f144a28745148d53196e24b478d8c091a5e22240e78e2d18d62db40168bb10146027c5e78071167e0974b53876d2c0e036c3984071868e052c14a402d964a00ac5c9881f143a30247168a29039e1a145ec881f143a34bc6358a251856287c3128a87005a13b459f883f17aa57dcaa78a1106ee16aa016c0010d0a2db440f8a29111228946158a1d150e2f3c38d8d5520c20ddc0168b3f05b6226c87b867507b21124b4f402d979e1c6c40f8a29111228746978a251856287c6a98a87068e00b432d94bf1aea0c7c086814704ce21ac1e8847b03524be42fa8434805b14fc44d85ab319500ae592862500562db408b836f103a287c50e80df129900ae0008edb04ce20fc653954e8047007c0288b2500062f645c08a87002e00ac5d180711726207c50f8a25143a28a478d8c2b181222240628bb13366028c03a8b6d2a520dbc069908b004600b433683b10bdd01d60008bd91746207c50f8d53176202dc5128f1b196e287454384cf167e20fc5ea87230f321322038c001107e2f5403a800110be2e8c369867119aa199c0a4810d016214cc05681e12ba2020c4f380a51a8a452c59f402b803e0144592800317b22e0400b86e10aaa01c45c980851762394c30f8a1f144a28745148f1b18562224051802b016a2db41b78a1117a902d60008b93164a2f647298a2518563c6c2aa8a870dc2133c59f8347107e2f54ae890710f32120a015c0051aa6187c5438bcf026e1c6c2898d55005625348cc8b0906ee06fa051c185089e3daa042c00117261b4c33c8bd919aa199c87b85330a8e19d40418085029a209c29280a127f636941f483c505fa08b2042cbcf1ca61c6c5128c2b2282) (ReplayFast.packedGroup 6 0x154016403386465a1a00bc00301ca0e3c39180130122058401080030022019c1ea8091069a09c444283c109420e3c00987d9012e408414d82bb07c6033c00b8d0f125a27b400180e501ce03f41a68271110a0f8c0678723002a055c41e813d08b21f3c57b81410abd005e02783e304e2241c4c289e1067e04bc15040158006039c027834d07c609c40b088850e46137c0198eab1d7a5a24482810f090e1f3456b833f054208c454b401180060e3c391801300220ad4312801501860d3400b81050086167c14d83d5022e09c41f1803380060d34442816124de292200bc003002a030c1a68011056a1894146838f0e46004c068829b002e0f5402c831505761a1409984f902c2495a00bc00300220ad400a80c3069a0a6c08b8625071e167c15d8161044900560018011051a0e3c3918015055200fc1ea800301ca039c27482b500260e3c442803300aa018400b810d00f500fe00180110026005408284e9056a18941c78723009202ac084401580060044146838f0e4601d41ea80150067000c1e082b50c4a004c0b088f11c9226fc11f823518f600cc06b4015800601d400884e9056a0e3c0308015007e04344f3891b203d01d6001801109d20ad4312838f0e46046c0b08109009202ea008c0e500060e3c391801301220584008802194ea0aa2008c85d0022008433886d3012a029404180ac8023000c0ad829b012205841a6888509420e3c39180130fb20f0400882bb00ea0f5400180e501ce013c1f1828d106a382c51a89d7121224fc79891012492064203ac00301ce0394049862d06be007c14680110576056c02d8091069a0e3c3918013106a021451a89e113ae02249938499109e08bc03a82bd24b2211a049c00301ca02440b0838f0e46004c705401180060f040ad829b012205841a6888510ba0e3c39180130ce6004404983d504e23b041f18ebd185e2784067862d0c56121c4f680fd05bd024e1af8773012a020cb7b809c8023000c0738eb3085215541e0815b053618bc0488161069a2214327828d10ba0e3c39180130f861f343e788530d821b7404983d504e20f8c067887d12e6245c054897d046a004416c850e8153000c146925711e202bc4df86aa8127007c054809281df03949399360801b000c07283d5001a467421840ed8006142c15440e780060efa072c003063102de33880a50c4100ae33880a5016e00ac01886208003141c00040e3899e000206fc0f300010366093800080cb019400040d5871a0002069c5ff000103462bb8000819b381c00040c79db60002033c0670001031611480008187083c00040b78bd6000205ac57f0001028605080008163035400040ab8c620002054d1710001029687b8000813b3a5c0004095814a0002024c0490001001600285e08127252c000408fb1320002046c0052f350216b0b800080ff549c0004079aa66000203ad539000101ceab5800080e30a44000406faa620002036d3e70001018e57c800080c3234c000405588020002028c1030001013600283fe808f0e8400040458746000201ec46f000100c612f8000804b0964000401f882a0002005c4030001002650a800080070004001800900160c84092801f004a5cbc224835502564f34023402b94620002012c0010012007c001800b01620f4c40b8a1f2c2e0d5200fc00b0012000c5c983f9164900760008eb312b64c3457c86a70795002e001801d0012002c076808d1bc636d43ca8f7680171f640018009003a007c1e9800b17c600949df808d016a050c2b6826c804b43cc000401f8006002400e802517c50076000800b0012000c12e8e07003a02dc5d896a72c0e187c298401d8002002c703825d003e0074000800307a6378c40b8449143e0e9c65b99a6803f00040058de52e5d007600494c10005005e30f8157107a112422c801d06ee0dd400b85ed214626fa00ec0011c92283c11789a32c860e9a00bc45906ee0dd421b88832ed5002e0018009001601cc6da808c8017002c0048003032a02da005c00100161514125801729d60ea4144814300060f4c82f801d179e2ec45d18bbd294614f42b989b113c254ac1ce85570cb500760048084802f0004002800b04961514a7586e1001215540228017150e2e045c98bcf1762171c5ec8bbd0e36144c50f8a25143a354c78d8c2b1a5e355464094b3150a31641888505023209ec12240178012002c022801d102d002e004800b002e007c40b8a1f196e343cb4880c6803f000400b8009332a08bc40b8a1f1a1e5a4433f40178016002400f8817143e32dc00b80c6803f00040049995035a00a4117844920be09fc9748e5b179d002e004800b102e287c5128a1d144e343c78d8c2b135e5a440378bd8801700240058b81011e171a005c001013209fc6da40098002000c1e98009001603148018495003e217c10780d51bca135a00fc001003e0024001800b20063b6c24a80c507a600c401e90071b72020c40b93f7143e28746878d2f107200ac22486e2807b000400183d30012002c801801f1db603ec603802b8002000c004800b0056400c469810d1c2a0b941fd8b328063000476d885d203a292c016c0011db6401c6dc87bd0a4e07ea00fc0030012002c0ca80c4801700040048003005a007c06988d3001605c40868bc7177a385448d8a270b8d007e000802d0012000c1e9801f009a))) (q (q (ReplayFast.packedGroup 6 0x22140598451057620dc51a8d0f15e623c2007c0030032003a00ec0e508a212040c484428033000c0728007000204ac1ea838f02e60a6c3ec81010576003415a8011075e1b8444280271a1e1144009883c8003000c073800d056a18940038011075e0e3c3918013051a000415481050032029c14d801d069a049408b802506e600a451a89a7127e30e45538633263e42cc63585870a0a098a014c83501c90096001802101c9008e71980e4803b000c072800710b6000400680130552041400882b5051a00643b986111ece5b841d7800b110a114472780db00e2011c01292eb08ee06bc020401980060aa41d7838f00260f5444280e501ce18943918451107a28d451b8a2f13ae278c478903b124235547f28e2328d20ddc248400180060004007c34d071e1c8c00682b50c4a00441d78019024a0a6c08b800f11090006072800300320a6c146800d056a189400386e100220ebc1c7872300261f644428451107a28d451b8a2f1476343c4eb89e311e227c46aa81cf06ee03f400083d52076009c7f29469057613e443f86850c9217d406d818503d622ba000c0e50006004c1c78011075e2214228883d146e27c407e80190536003415a8a3b039e0a343128a2f1aaa28d44f183a9000e216c1448001246a1ad4012835b00da3c2415d853d05b5000600188850752006414d800d056a001c00883af00260e3c144800b0002027c15d805b003a08bc03980710366066c7d1847700be01043fa808e803b000c072853d051a189439193271c92274c4ee837518ba073c11c82da8033000c072800d056a18940038011075e0e3c391801302e6137c4428a2f26c1003600180e5000e216c00883af071e1c8c00986d3110a114400c800d055220dc30f8a35146e28bc51d89a7119224244f8892109be04acbb4818d07aa0a6c15d8e4f23560fd402780a31ffe038427e801d031257ac356401d81ce03f4391813d0b561f3c83582a2803303940018011075e001c42d888508a21b4c1c7872300260a3400682a9106e187c51784df2ed20634076400d8006001c4428011075e0e3c3918cd5021a003407f80c1069a049404d8c2d1c810036003885b0da619c405280ad002201442b7817b01ee1ae4037807700a5001e00180e500220ebc009838f0fb20f04003872d001a0ad427486251dfe26c44e380190576005c01d82a9106a44f473786c9146a164c4d385a31ce5005e00184e9088a0f02006c003078200441d7838f0026005c00180e500260e3c00e8011106a28dc4f880fd1476222451c89af145e248464a82a90c3e001c1e083af0e4604ac0b8888507aa0a6c22883f5323e28cc0f88d7726760d04006401d8006001c1e08011075e004c032829b003a0d3444280e52e064d8200ec00301ca039c00883af078207c400380d9071e1c8c009812b110a0f549b08451146e28bc51d89f1192a248444480fd22b2647c51981c110fa0d040068811019225f2006c0e70006003400e859315ee0614457844701ba1aca00ec6b1087a1e3a006c00306ee0dd421d84b70b261ac2003c0e50006039c1e0838f0e46004c3ec828d106a28d451b8a39134e27c44d780fd001a0aa430f8dbd003a0d3400382b50a2e39bc55381a6800f000c07280e7003a0d34009828d0782004400682a91b7a187c1c78835146e27c407e8a3513c6275c51783af0fb2193c01186c7264e5d440038ff080470394073872314ea0dcc1b8861f106a28dc4f880fd147226bc5178921146a278c89e81ff0b2621bc4bd899b0a861f3c13b8760803b000c0728013051a0f04008800d055236f415d83af071e1c8c442801d01320ad4274808c803b000c07280e700260a341e08011001a0aa46de861f071e20d451b89f101fa28e44d78a35134e0ebc39187d9053607c4c66902b1aee3f3c09e89990f9e21aa006c003002200341c78013075e000c1e0801780060394073834d106a28dc4f880fd145e248464a8723110a058426f845108fa50fc220818505a20b6416b855e801b0394073800300260e3c1e08835146e27c407e8a2f12420a343918885001a0ad427480d70c4a31ec4dd85931aaa06240c587cf096d003600180e501ce00441d7888508a20ea4009838f078220d451b89f101fa28ec4448a2f1242325451a88c913ae0a34327801707aa0034993829b07ea647c51981c110fa0a5c460901a802f000c0728011075e22142288013078220d451c89af146a23244eb828d071e00a4005829b03e2005415d805b1e463bac99381e50d8208bc03980450366036c23b8155011e5954086827d056619bc050854b12b50056005867300390046001801701860584001801100ce0f5400b80c3069a005415a862500460e3c1a48035127a00fa011c0030046040414d831505750056001801701860d34008806707aa12841c787230fb2032c1038087110a058415482bb05360d2430f801507c6013c463893d11e212240c495eb0226398a00bc00300221cb42508013071e1f6400b802d0066000c07280e7069a0aa415a862509d20f04391888502c2137caaa8d6d2aa65bbc47888cf2ef228bc4e285410b4626fc08e8157107a1b9c0ff8e248067000c00b82b50c4a13a4008838f0e4601a406382bb04ce4a42016c003002e00cc008806707aa0e3c016834d02c2000c15a86250e46284405d893d007600fe197829a805b) (ReplayFast.packedGroup 5 0x13844f18f1b161212da008c0e50006001c0738009001e0ad4312800d0dc2002c1448555051a1c6c3d283a9000a0ebc0a180bd00ae1a4c44288350552022c22880ef108628dc5178a3b00365acc282850d06ee0dd478d892104f622242df8491128e01ac02681be801f00340058331093a01f2006c49b00c500260728003000e0a3438d87a5075200141d783c109ea28d451b8a391872278c78d89af1a4a002415a84e9002e2c2470a975b03aa050c55d400981ca001c0008003000a0a343d280150552037c44240058002039400182cf071e001400680090006001c15d87c50e460584007899f0569003e0038001000603940738161110a0aec98c83c1069a1f1439180b901020a6c15483490c3e278450783451f4a268c1688ad28013000c00380e5069a0e3c391800912da0f52006c003000203940638267059e3c1c246400580060e3c00682b50c4a003c002800700060d340b092fc800b000400180e5000e003c00682b50c4a0a341c787c50e460b3c442816109be23c41a28e49145e27bc16c82d102ae3fcc2c78004801f001c00080e50006003415a8625071e1f1439182cf018e2214133848d13c2343c4f68a1102ae0ddc1ba82ca801b0394003800100060e3c3e282cf001a0f5400882bb136e0f0442f86d30172221414d800f0ce233540a48667021a02b4299803d00320d341f1875a8033000442f8055092a02c426b4011800203940038003001a0f54146838f0f8a1c8c1678011069a3b044f08d531a1e27b4442932702ae53dc11a862d059500460068061013204e403f8003000e0394000828d071e1f1439182cf2db236ec2f484f9087d00360728007000600041c787c5059e007c00682bb136e0f0442f86d30172003c338802f0292012ccb592750089003e001828d071e0aa422e8022801b001c000800301ca0a24327828d071e1f1439182cf0aaa00341a6800f110a058400882a90692187c4f084df068a392492b8fa5145e0b4428681570009004604a80830189003e00180e701ca001c1e080bf2db23cfc6dd85f10bee2bb42718d84801b000c00080e5000e039c1c782cf00c23adc00a888502720aa4198861f078220d44fc8a2f0d8e26ea004c00100060394167815d02c20082003c00100060c92000c003071e004c008800d056a003c000829b110a03940738003055218941d7872308a220dc7278a35146e28bc51d80e901c2269c61c88f113e21a440e78c6b06ea1f3c44e84b705a2164c3c740018006003415a862500220ebc1c78007069a00041ea8281110900060048000800f000c0728143001e0aa4000800d056a1894003885b00220ebc1c787230026)) (q (ReplayFast.packedGroup 4 0x22140b084ab08a211f4a1f8843146a28dc51796b313ae278c78d8c9518b22c2422082171115002607280070006003c15d8009000a0ebc442800b1a2e28d451b89e31e360e3c7f58997056a038c1ea400b800203940038003110a003c15d8009000a0ebc167838f0f8a4c641e080d300160ad402e822b07a9002e07280070002000c00480d3001e00141d78671007202dc25e80a50d6a00c410595fd05920f54422800b00da4c34015400f800e03940018009000a0ebc07583d5068e003418e8015140500360018012801303940038003000a0a3438d8009001e00341ea87a50021003e00180e5000e0a3422e8dba801b0004072800700060034005800f00120a3c15d828d0f4a00141d780bd00b602d41b28267020e0ad429e8d7513c2005668793611109003e07280070006002415d8351078100260018009001e0f52008c3af110a57f43e2838e801f001c00180e5000a0ebc14687a509ea28dc78d958b071d0026072800700060a3438d87a50012003c15a862500220a6c00a82a914ea20d46dd8a35146e14144eb89a71872278c1888c591cce42cc640821901c212da00ac0e50006001c004800f002200dc14d82b50c4a002c146871b0f4a00141d78685014a19d4025807900e220d47058449110a028451a8a3714760ddc1ba96b3039e) (q (ReplayFast.packedGroup 3 0x50fc00e82230e4a0d2a005c00301ca00241a68005075e22140b0845108fa53cc68b40018002000c072800701ce0044154800b0e5a00241a68005075e1554167838f001e1c8c1ea80d50536049430f8a75106a0dcc1b88a35146e28ec4d389f1111203f47f985930b1e21bc2e582e10c723fe455480f08023000400180e7000e03940058009069a00141d7838f001e0f540ae80cd05760a6c0088acb056900460018007000203941c7800b001e0f540ae82bb26320f0400286710da6199c2998ee11cda2782007c0e50002000c003838f059e00241a680052fd60eba005c00301ca001c073828d0f4a00241a68005075e) (ReplayFast.packedGroup 1 0xe000c07280e700020aec0068005075e00441548835146e3c6c69285ef145e325430f8009069a22140b0800b09be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466113 : (runProg 6 (evenMask 217) (s2466113,get4 s2466113 0) p2466113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h45 h46 h51 h52 h58 h59 h61 h63 h64 h115 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2906,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z3826,Z775,Z775⟩,Z1402,Z2038⟩,⟨⟨(R u70 Z278 70),Z3331,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z935,Z3932,Z935,Z935⟩,Z1537,Z2258⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨(R u70 Z1097 70),Z4008,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2472⟩,⟨⟨(R u45 Z584 45),Z3651,(R u45 Z584 45),(R u45 Z584 45)⟩,⟨Z1272,(R (R Z4088 u93 93) u126 126),Z1272,Z1272⟩,Z1846,Z2701⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3095,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z809 1),Z3860,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1418,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u52 52),Z3950,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1587,Z2275⟩,⟨⟨Z496,Z3540,Z496,Z496⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4110,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 (R u125 Z3239 125) 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z3896,Z860,Z860⟩,(R Z1450 u61 61),Z2158⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨Z1000,(R Z3970 u117 117),Z1000,Z1000⟩,Z1619,Z2382⟩,⟨⟨Z526,Z3577,Z526,Z526⟩,⟨Z1174,Z4048,Z1174,Z1174⟩,(R u51 Z1763 51),Z2580⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),(R Z4142 u117 117),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1962 7),(R (R Z2804 u117 117) u126 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3307,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z892,(R Z3912 u93 93),Z892,Z892⟩,Z1494,Z2203⟩,⟨⟨Z425,Z3462,Z425,Z425⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R Z3988 u93 93),(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,Z1640,Z2435⟩,⟨⟨Z555,Z3616,Z555,Z555⟩,⟨Z1210,Z4067,Z1210,Z1210⟩,(R Z1821 u44 44),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1382,(R u71 Z2002 71),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2910,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,Z3830,Z784,Z784⟩,Z1406,Z2045⟩,⟨⟨(R u7 Z286 7),Z3339,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,(R Z3936 u126 126),Z951,Z951⟩,Z1546,Z2262⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨(R u70 Z1103 70),(R Z4012 u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2476⟩,⟨⟨(R u45 Z596 45),Z3656,(R u45 Z596 45),(R u45 Z596 45)⟩,⟨Z1280,Z4094,Z1280,Z1280⟩,Z1850,Z2707⟩⟩,⟨⟨⟨Z35,(R (R Z3099 u122 122) u123 123),Z35,Z35⟩,⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1422,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z979,Z3954,Z979,Z979⟩,Z1601,(R u45 Z2294 45)⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1741,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4116,Z1322,Z1322⟩,(R Z1926 u46 46),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 Z3247 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,Z3900,Z869,Z869⟩,Z1481,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3434,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,Z1626,Z2387⟩,⟨⟨Z530,Z3582,Z530,Z530⟩,⟨Z1184,Z4052,Z1184,Z1184⟩,Z1777,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4148 u117 117),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1973 7),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3316 u126 126),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z900,Z3916,Z900,Z900⟩,Z1500,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z434,Z3470,Z434,Z434⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z560,Z3620,Z560,Z560⟩,⟨(R u57 Z1223 57),Z4073,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,Z2687⟩,⟨⟨Z749,Z3792,Z749,Z749⟩,Z1386,Z2011,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z790,Z3835,Z790,Z790⟩,Z1410,Z2054⟩,⟨⟨(R u7 Z294 7),Z3353,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z957,Z3942,Z957,Z957⟩,Z1565,Z2266⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨(R u7 Z1116 7),(R Z4018 u93 93),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,Z2483⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3665,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,⟨(R Z1291 u58 58),Z4099,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u45 Z1866 45),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z846,Z3874,Z846,Z846⟩,Z1430,Z2126⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3410,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z985,Z3958,Z985,Z985⟩,(R Z1611 u64 64),(R (R (R u45 Z2301 45) u46 46) u61 61)⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1745,Z2548⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1334,(R Z4121 u126 126),Z1334,Z1334⟩,(R u70 Z1944 70),Z2771⟩⟩,⟨⟨⟨Z162,(R u127 Z3257 127),Z162,Z162⟩,⟨Z875,Z3904,Z875,Z875⟩,Z1485,Z2185⟩,⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,Z1630,Z2413⟩,⟨⟨Z538,Z3596,Z538,Z538⟩,⟨Z1193,(R Z4058 u117 117),Z1193,Z1193⟩,(R Z1797 u115 115),(R u51 Z2606 51)⟩,⟨⟨(R u71 Z717 71),Z3764,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4158 u117 117),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1978 7),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u51 Z907 51),Z3920,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1519,Z2250⟩,⟨⟨Z443,Z3483,Z443,Z443⟩,⟨(R u6 Z1073 6),Z3996,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,Z2462⟩,⟨⟨Z568,Z3633,Z568,Z568⟩,⟨(R u57 Z1231 57),(R Z4078 u93 93),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1831,Z2691⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,Z1390,Z2019,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z800 1),Z3841,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1414,Z2062⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z965,Z3946,Z965,Z965⟩,(R u127 Z1570 127),Z2271⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨(R u7 Z1124 7),Z4022,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1722,Z2487⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4105,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R (R Z1902 u69 69) u109 109) u117 117),Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z852,Z3878,Z852,Z852⟩,Z1436,(R (R Z2142 u46 46) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z992,Z3964,Z992,Z992⟩,Z1615,(R (R Z2376 u109 109) u126 126)⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,⟨Z1163,(R Z4043 u117 117),Z1163,Z1163⟩,Z1751,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨(R Z1344 u59 59),Z4128,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),Z2792⟩⟩,⟨⟨⟨Z188,(R u127 Z3297 127),Z188,Z188⟩,⟨Z882,Z3908,Z882,Z882⟩,Z1490,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3451,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,Z1636,(R u127 Z2418 127)⟩,⟨⟨(R Z551 u44 44),Z3611,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1200,(R Z4063 u93 93),Z1200,Z1200⟩,Z1803,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1378,(R Z4163 u126 126),Z1378,Z1378⟩,(R u71 Z1994 71),Z2859⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z919,Z3926,Z919,Z919⟩,(R (R Z1532 u93 93) u126 126),Z2254⟩,⟨⟨Z451,Z3491,Z451,Z451⟩,⟨Z1079,Z4002,Z1079,Z1079⟩,Z1693,Z2467⟩,⟨⟨Z576,Z3642,Z576,Z576⟩,⟨Z1237,(R Z4083 u93 93),Z1237,Z1237⟩,Z1837,(R Z2695 u115 115)⟩,⟨⟨Z768,Z3818,Z768,Z768⟩,Z1394,Z2028,Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2907,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z3827,Z777,Z777⟩,Z1403,Z2039⟩,⟨⟨(R u70 Z279 70),Z3333,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z947 u115 115),Z3933,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1539,Z2259⟩,⟨⟨Z463,Z3503,Z463,Z463⟩,⟨(R u70 Z1099 70),Z4009,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2473⟩,⟨⟨Z586,Z3652,Z586,Z586⟩,⟨Z1274,Z4090,Z1274,Z1274⟩,Z1847,Z2703⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1419,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u52 52),(R Z3951 u93 93),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1590,(R u45 Z2287 45)⟩,⟨⟨Z498,Z3543,Z498,Z498⟩,⟨Z1132,Z4029,Z1132,Z1132⟩,Z1731,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z656 u46 46),Z3707,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4111 u126 126),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u127 (R u125 Z3240 125) 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z3897,Z863,Z863⟩,(R Z1451 u61 61),Z2161⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z3971,Z1001,Z1001⟩,Z1620,(R u45 Z2383 45)⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨Z1176,(R Z4049 u93 93),Z1176,Z1176⟩,Z1768,Z2583⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1354,Z4143,Z1354,Z1354⟩,(R u7 Z1965 7),Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3308,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z894,Z3913,Z894,Z894⟩,Z1496,Z2205⟩,⟨⟨Z428,Z3463,Z428,Z428⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),Z3989,(R (R (R Z1055 u69 69) u93 93) u117 117),(R (R (R Z1055 u69 69) u93 93) u117 117)⟩,(R u1 Z1644 1),Z2444⟩,⟨⟨Z556,Z3617,Z556,Z556⟩,⟨Z1212,Z4069,Z1212,Z1212⟩,(R (R Z1823 u44 44) u52 52),Z2684⟩,⟨⟨Z742,Z3787,Z742,Z742⟩,Z1383,(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2911,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z786,Z3831,Z786,Z786⟩,Z1407,Z2048⟩,⟨⟨(R u7 Z287 7),Z3341,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3939,Z952,Z952⟩,(R Z1558 u63 63),Z2263⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨Z1105,Z4015,Z1105,Z1105⟩,Z1707,Z2477⟩,⟨⟨(R u45 Z599 45),Z3658,(R u45 Z599 45),(R u45 Z599 45)⟩,⟨Z1283,Z4095,Z1283,Z1283⟩,Z1851,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1423,(R u57 (R u45 Z2081 45) 57)⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3955,Z981,Z981⟩,Z1608,(R (R (R u45 Z2297 45) u46 46) u61 61)⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨(R u71 Z1148 71),(R Z4034 u93 93),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1327,(R Z4118 u117 117),Z1327,Z1327⟩,(R u70 Z1935 70),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u127 (R u125 Z3251 125) 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z870,Z3901,Z870,Z870⟩,Z1482,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3436,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1006,(R Z3975 u126 126),Z1006,Z1006⟩,Z1627,Z2389⟩,⟨⟨Z532,Z3589,Z532,Z532⟩,⟨Z1186,Z4053,Z1186,Z1186⟩,Z1783,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3761,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4149,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1974 7),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z902 51),Z3917,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1502,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z437,Z3472,Z437,Z437⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z563,Z3627,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4074,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,Z2688⟩,⟨⟨Z751,Z3801,Z751,Z751⟩,Z1387,Z2013,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z3837,Z792,Z792⟩,Z1411,Z2059⟩,⟨⟨(R u7 Z295 7),Z3355,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z959,Z3943,Z959,Z959⟩,Z1566,Z2267⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1718,Z2484⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z3666,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,⟨(R Z1292 u58 58),(R Z4100 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u45 Z1869 45),Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z847,Z3875,Z847,Z847⟩,Z1431,(R (R (R Z2138 u44 44) u46 46) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z986,Z3959,Z986,Z986⟩,(R Z1612 u64 64),(R (R u45 Z2302 45) u61 61)⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2551⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1336,Z4124,Z1336,Z1336⟩,(R u70 Z1946 70),Z2776⟩⟩,⟨⟨⟨Z163,(R u127 (R Z3262 u123 123) 127),Z163,Z163⟩,⟨Z876,Z3905,Z876,Z876⟩,Z1486,Z2188⟩,⟨⟨Z391,Z3443,Z391,Z391⟩,⟨Z1015,Z3981,Z1015,Z1015⟩,Z1633,(R u127 Z2414 127)⟩,⟨⟨Z548,Z3602,Z548,Z548⟩,⟨Z1194,Z4059,Z1194,Z1194⟩,(R Z1798 u115 115),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,(R Z4159 u117 117),Z1375,Z1375⟩,(R u71 Z1988 71),(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u51 Z911 51),Z3923,(R u51 Z911 51),(R u51 Z911 51)⟩,(R (R Z1529 u93 93) u126 126),Z2251⟩,⟨⟨Z446,Z3486,Z446,Z446⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨Z572,Z3635,Z572,Z572⟩,⟨(R u57 Z1232 57),(R Z4079 u93 93),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1833,Z2692⟩,⟨⟨Z760,Z3808,Z760,Z760⟩,Z1391,Z2022,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1415,Z2063⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z972,Z3947,Z972,Z972⟩,(R u127 Z1578 127),Z2272⟩,⟨⟨Z490,Z3528,Z490,Z490⟩,⟨(R u7 Z1126 7),Z4024,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z641 6),Z3690,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2758⟩⟩,⟨⟨⟨Z88,(R (R (R Z3182 u46 46) u61 61) u64 64),Z88,Z88⟩,⟨Z854,Z3879,Z854,Z854⟩,Z1440,(R (R (R Z2143 u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3420,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z993,Z3965,Z993,Z993⟩,Z1616,(R (R Z2378 u109 109) u126 126)⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,⟨Z1168,Z4044,Z1168,Z1168⟩,(R u51 Z1752 51),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3733,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z4129,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),(R (R Z2800 u117 117) u126 126)⟩⟩,⟨⟨⟨Z189,(R u127 Z3298 127),Z189,Z189⟩,⟨Z884,Z3909,Z884,Z884⟩,Z1491,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z421,Z3454,Z421,Z421⟩,⟨(R Z1025 u5 5),Z3985,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,(R u127 Z2425 127)⟩,⟨⟨(R Z552 u44 44),Z3613,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,Z1806,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1379,(R Z4165 u126 126),Z1379,Z1379⟩,(R u71 Z1997 71),Z2862⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3325,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z925,(R Z3929 u117 117),Z925,Z925⟩,Z1534,Z2255⟩,⟨⟨Z453,Z3495,Z453,Z453⟩,⟨(R u70 Z1091 70),(R Z4005 u117 117),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1694,Z2468⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,⟨Z1269,(R (R Z4085 u93 93) u117 117),Z1269,Z1269⟩,Z1839,(R Z2696 u115 115)⟩,⟨⟨Z769,Z3821,Z769,Z769⟩,Z1395,Z2033,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2908,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,Z3828,Z778,Z778⟩,Z1404,Z2042⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3335,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z948 u115 115),Z3934,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1540,Z2260⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨(R u70 Z1100 70),Z4010,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,Z2474⟩,⟨⟨(R u45 Z590 45),Z3653,(R u45 Z590 45),(R u45 Z590 45)⟩,⟨Z1275,Z4091,Z1275,Z1275⟩,Z1848,Z2704⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3097,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z814,Z3862,Z814,Z814⟩,Z1420,(R u57 (R u45 Z2076 45) 57)⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u52 52),(R Z3952 u93 93),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1595,(R u45 Z2289 45)⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,⟨(R u71 Z1142 71),(R Z4030 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1733,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4113,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 (R u125 Z3241 125) 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,Z3898,Z866,Z866⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3432,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,Z1621,(R u45 Z2384 45)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨Z1178,Z4050,Z1178,Z1178⟩,Z1773,Z2586⟩,⟨⟨(R u7 Z700 7),Z3758,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1356,Z4144,Z1356,Z1356⟩,(R u7 Z1967 7),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3309,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3914,Z896,Z896⟩,Z1497,Z2214⟩,⟨⟨Z431,Z3467,Z431,Z431⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),Z3990,(R (R (R Z1056 u69 69) u93 93) u117 117),(R (R (R Z1056 u69 69) u93 93) u117 117)⟩,(R u1 Z1647 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z557,Z3618,Z557,Z557⟩,⟨Z1213,Z4070,Z1213,Z1213⟩,(R (R Z1824 u44 44) u52 52),Z2685⟩,⟨⟨Z745,Z3789,Z745,Z745⟩,Z1384,(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z3832,Z787,Z787⟩,Z1408,Z2049⟩,⟨⟨(R u7 Z292 7),Z3351,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z953,Z3940,Z953,Z953⟩,(R Z1559 u63 63),Z2264⟩,⟨⟨Z474,Z3514,Z474,Z474⟩,⟨Z1110,Z4016,Z1110,Z1110⟩,Z1710,Z2479⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,(R Z4097 u117 117),Z1286,Z1286⟩,Z1852,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1426,(R u57 (R u45 Z2083 45) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3403,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z982,Z3956,Z982,Z982⟩,(R Z1609 u64 64),(R (R (R u45 Z2299 45) u46 46) u61 61)⟩,⟨⟨Z506,Z3559,Z506,Z506⟩,⟨(R u71 Z1150 71),Z4035,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1743,Z2541⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1328,Z4119,Z1328,Z1328⟩,(R u70 Z1940 70),Z2768⟩⟩,⟨⟨⟨Z141,(R u127 (R u125 Z3252 125) 127),Z141,Z141⟩,⟨Z871,Z3902,Z871,Z871⟩,Z1483,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z382 1),Z3437,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1008,(R Z3976 u126 126),Z1008,Z1008⟩,Z1628,(R u45 Z2393 45)⟩,⟨⟨Z533,Z3591,Z533,Z533⟩,⟨Z1187,Z4055,Z1187,Z1187⟩,(R Z1795 u115 115),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4150,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1976 7),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z903,Z3918,Z903,Z903⟩,Z1505,(R Z2221 u123 123)⟩,⟨⟨Z440,Z3477,Z440,Z440⟩,⟨(R u6 Z1069 6),Z3994,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z566,Z3629,Z566,Z566⟩,⟨(R u57 Z1226 57),(R Z4075 u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1829,Z2689⟩,⟨⟨Z752,Z3803,Z752,Z752⟩,Z1388,Z2016,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1412,Z2060⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z962,Z3944,Z962,Z962⟩,(R u127 Z1567 127),Z2268⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1720,Z2485⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4102,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z849,Z3876,Z849,Z849⟩,Z1433,(R (R (R Z2140 u44 44) u46 46) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z987,Z3960,Z987,Z987⟩,(R Z1613 u64 64),Z2366⟩,⟨⟨Z513,Z3568,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,Z2560⟩,⟨⟨(R u70 Z677 70),Z3721,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1339,Z4125,Z1339,Z1339⟩,(R u70 Z1947 70),Z2778⟩⟩,⟨⟨⟨Z164,(R u127 Z3295 127),Z164,Z164⟩,⟨Z878,Z3906,Z878,Z878⟩,Z1487,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1017,Z3982,Z1017,Z1017⟩,Z1634,Z2415⟩,⟨⟨(R Z549 u44 44),Z3606,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1196,Z4060,Z1196,Z1196⟩,Z1799,(R u51 Z2613 51)⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1376,(R (R Z4160 u117 117) u126 126),Z1376,Z1376⟩,(R u71 Z1991 71),(R u127 Z2841 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u51 Z913 51),Z3924,(R u51 Z913 51),(R u51 Z913 51)⟩,(R (R Z1530 u93 93) u126 126),Z2252⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2464⟩,⟨⟨Z574,Z3637,Z574,Z574⟩,⟨(R u57 Z1234 57),(R Z4080 u93 93),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,Z2693⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,Z1392,Z2023,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1416,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u52 52),Z3948,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u127 Z1579 127),Z2273⟩,⟨⟨Z493,Z3531,Z493,Z493⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3691,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1316 u89 89),(R Z4108 u117 117),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1905,Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z3881,Z856,Z856⟩,Z1442,Z2154⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z998,Z3966,Z998,Z998⟩,Z1617,(R (R Z2379 u109 109) u126 126)⟩,⟨⟨Z522,Z3574,Z522,Z522⟩,⟨Z1170,Z4045,Z1170,Z1170⟩,(R u51 Z1754 51),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),(R Z4130 u126 126),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,(R (R Z2801 u117 117) u126 126)⟩⟩,⟨⟨⟨Z190,(R u127 Z3299 127),Z190,Z190⟩,⟨Z886,Z3910,Z886,Z886⟩,Z1492,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z422,Z3456,Z422,Z422⟩,⟨(R Z1027 u5 5),Z3986,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,(R u127 Z2427 127)⟩,⟨⟨(R Z553 u44 44),Z3614,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1204,Z4065,Z1204,Z1204⟩,Z1812,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1380,(R u71 Z1999 71),Z2863⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z926,(R Z3930 u117 117),Z926,Z926⟩,Z1535,Z2256⟩,⟨⟨Z457,Z3498,Z457,Z457⟩,⟨(R u70 Z1093 70),(R Z4006 u117 117),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2470⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,⟨Z1270,(R Z4086 u93 93),Z1270,Z1270⟩,Z1840,(R Z2697 u115 115)⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,Z1396,Z2034,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2909,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,Z3829,Z781,Z781⟩,Z1405,Z2043⟩,⟨⟨(R u7 Z285 7),Z3337,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z950 u115 115),(R Z3935 u126 126),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1545,Z2261⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨(R u70 Z1102 70),(R Z4011 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2475⟩,⟨⟨(R u45 Z593 45),Z3654,(R u45 Z593 45),(R u45 Z593 45)⟩,⟨Z1277,Z4092,Z1277,Z1277⟩,Z1849,Z2706⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3953,Z978,Z978⟩,Z1599,(R u45 Z2291 45)⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4115,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 Z3246 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,Z3899,Z868,Z868⟩,(R Z1453 u61 61),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3433,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,Z1625,(R u45 Z2386 45)⟩,⟨⟨Z529,Z3581,Z529,Z529⟩,⟨Z1181,Z4051,Z1181,Z1181⟩,Z1774,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3759,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,(R Z4145 u126 126),Z1365,Z1365⟩,(R u7 Z1971 7),Z2810⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3310,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z898,Z3915,Z898,Z898⟩,Z1499,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z433,Z3469,Z433,Z433⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,(R u1 Z1649 1),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z559,Z3619,Z559,Z559⟩,⟨(R u57 Z1220 57),(R Z4072 u117 117),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1825 u44 44) u52 52),Z2686⟩,⟨⟨Z746,Z3791,Z746,Z746⟩,Z1385,Z2005,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z789,Z3833,Z789,Z789⟩,Z1409,Z2051⟩,⟨⟨(R u7 Z293 7),Z3352,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z954,Z3941,Z954,Z954⟩,(R Z1560 u63 63),Z2265⟩,⟨⟨Z477,Z3515,Z477,Z477⟩,⟨(R u7 Z1113 7),Z4017,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2482⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨Z1290,Z4098,Z1290,Z1290⟩,(R u45 Z1860 45),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3873,Z845,Z845⟩,Z1427,Z2117⟩,⟨⟨Z315,Z3408,Z315,Z315⟩,⟨Z984,Z3957,Z984,Z984⟩,(R Z1610 u64 64),(R (R (R u45 Z2300 45) u46 46) u61 61)⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,Z2547⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1330,Z4120,Z1330,Z1330⟩,(R u70 Z1941 70),Z2770⟩⟩,⟨⟨⟨Z161,(R u127 (R u125 Z3253 125) 127),Z161,Z161⟩,⟨Z873,Z3903,Z873,Z873⟩,Z1484,Z2170⟩,⟨⟨(R u1 Z385 1),Z3439,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1011,Z3979,Z1011,Z1011⟩,Z1629,(R u45 Z2395 45)⟩,⟨⟨Z535,Z3593,Z535,Z535⟩,⟨Z1191,Z4056,Z1191,Z1191⟩,(R Z1796 u115 115),(R Z2593 u122 122)⟩,⟨⟨Z709,Z3763,Z709,Z709⟩,⟨(R Z1373 u123 123),(R Z4151 u126 126),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u51 Z905 51),Z3919,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1518,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z442,Z3481,Z442,Z442⟩,⟨(R u6 Z1071 6),Z3995,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z567,Z3632,Z567,Z567⟩,⟨(R u57 Z1229 57),(R Z4077 u93 93),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1830,Z2690⟩,⟨⟨Z755,Z3805,Z755,Z755⟩,Z1389,Z2017,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1413,Z2061⟩,⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z963,Z3945,Z963,Z963⟩,(R u127 Z1569 127),Z2269⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1721,Z2486⟩,⟨⟨(R u6 Z635 6),Z3675,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4103,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z850,Z3877,Z850,Z850⟩,Z1434,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z991,Z3963,Z991,Z991⟩,Z1614,Z2368⟩,⟨⟨Z516,Z3569,Z516,Z516⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,(R u51 Z1749 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3722,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1343,(R Z4127 u117 117),Z1343,Z1343⟩,(R u70 Z1949 70),Z2791⟩⟩,⟨⟨⟨Z187,(R u127 Z3296 127),Z187,Z187⟩,⟨Z880,Z3907,Z880,Z880⟩,Z1488,(R Z2192 u44 44)⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1635,(R u127 Z2416 127)⟩,⟨⟨(R Z550 u44 44),Z3610,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1198,(R Z4061 u126 126),Z1198,Z1198⟩,Z1800,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1377,Z4162,Z1377,Z1377⟩,(R u71 Z1993 71),(R (R Z2855 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u51 Z916 51),Z3925,(R u51 Z916 51),(R u51 Z916 51)⟩,(R (R Z1531 u93 93) u126 126),Z2253⟩,⟨⟨Z450,Z3489,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1687 u105 105) u113 113),Z2465⟩,⟨⟨Z575,Z3641,Z575,Z575⟩,⟨(R u57 Z1235 57),(R Z4082 u93 93),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,(R Z2694 u115 115)⟩,⟨⟨Z763,Z3817,Z763,Z763⟩,Z1393,Z2025,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z808 1),Z3859,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1417,(R u57 (R u45 Z2070 45) 57)⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z974 u52 52),Z3949,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1581 u93 93),Z2274⟩,⟨⟨Z495,Z3539,Z495,Z495⟩,⟨(R u7 Z1129 7),(R Z4027 u117 117),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3692,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4109,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z3895,Z858,Z858⟩,Z1445,Z2156⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z999,(R Z3969 u117 117),Z999,Z999⟩,Z1618,(R (R Z2380 u109 109) u126 126)⟩,⟨⟨Z524,Z3575,Z524,Z524⟩,⟨Z1172,(R Z4046 u126 126),Z1172,Z1172⟩,(R u51 Z1760 51),Z2579⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,(R (R Z2803 u117 117) u126 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u127 Z3300 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z889,(R Z3911 u93 93),Z889,Z889⟩,Z1493,(R Z2196 u59 59)⟩,⟨⟨Z424,Z3458,Z424,Z424⟩,⟨Z1031,(R Z3987 u93 93),Z1031,Z1031⟩,Z1639,(R Z2430 u109 109)⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,⟨Z1207,Z4066,Z1207,Z1207⟩,(R (R Z1820 u44 44) u52 52),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,Z1381,(R u71 Z2000 71),Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z929,Z3931,Z929,Z929⟩,Z1536,Z2257⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨(R u70 Z1095 70),Z4007,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2471⟩,⟨⟨Z579,Z3647,Z579,Z579⟩,⟨Z1271,(R Z4087 u93 93),Z1271,Z1271⟩,Z1841,(R Z2698 u115 115)⟩,⟨⟨Z772,Z3825,Z772,Z772⟩,Z1399,Z2035,Z2902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466113 ok2466113)
