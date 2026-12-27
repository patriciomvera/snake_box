import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 128653061865496) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 117661971955796) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906183) (lf 136905372803301)) (node (node (lf 84022336846697872777953286) (lf 3195259) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 1712209) (lf 69826572574799)) (node (node (lf 10805813397) (lf 13422878792) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 136904298930391) (lf 17248919741))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 16644374568) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 53332555735073)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 131407546245347)) (node (node (lf 1261025489527685140) (lf 1089553) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447573) (lf 8855446076609906933904) (lf 1080995317913600174)) (node (node (lf 12819095707) (lf 16107233392) (lf 12819095707) (lf 12819095707)) (lf 4094074909) (lf 9150593986187843240088) (lf 1153061708313116862))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 62129722712165)) (node (node (lf 7969714099905612644488) (lf 14362001413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 186922681532436) (lf 132507192107185)) (node (node (lf 123705863938201) (lf 13422960712) (lf 123705863938201) (lf 123705863938201)) (lf 4228309023) (lf 53332555816989) (lf 3227907))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3441003) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 5302214727) (lf 15906726093)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 122610110882003) (lf 141303956185305)) (node (node (lf 15235080355) (lf 16107315312) (lf 15235080355) (lf 15235080355)) (lf 860289795624386718) (lf 69825498701855) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (lf 14161584323) (lf 140202699579599)) (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 14227914836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 136903762043033) (lf 17181802684))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 109963242962996) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 1234000593027235859) (lf 3424599) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 129206509478091) (lf 130307900334251)) (node (node (lf 101715094462613) (lf 11274616837) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 14295916739) (lf 62129856946257)) (node (node (lf 14966841503) (lf 17046757502) (lf 14966841503) (lf 14966841503)) (lf 12685107381) (lf 12765570287955624935450) (lf 17249067233))) (node (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 123157516910646) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670172896167501956) (lf 1053967672365564066)) (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 16107044966) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 59930565189677)) (node (node (lf 1269787) (lf 15033171973) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 119311307415701) (lf 141303419347153)) (node (node (lf 1008894837687255184) (lf 14362484822) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 34638576148527) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 1417349) (lf 3473729) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 16644522042) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 963880284776317062) (lf 130307497435301)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7583703085) (lf 7449862223) (lf 16175177901)) (node (node (lf 981886983818403986) (lf 1187975) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116994424628740248) (lf 122609976631447) (lf 140754200363224)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 1144019320927797406) (lf 69825364418639) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235342531) (lf 9371954918371161194654)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 139652204838996) (lf 3020251173) (lf 3020251173)) (lf 128107132035209) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 169328347742228) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 136903762026697) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 123157382692916) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 123710025113761)) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 125359358771296) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 101715094462601) (lf 12214255621) (lf 101715094462601) (lf 101715094462601)) (lf 170428463505446) (lf 14430134419) (lf 1657386792662171728)) (node (node (lf 53328528793625) (lf 11275477032) (lf 53328528793625) (lf 53328528793625)) (lf 12685058205) (lf 120410684874907) (lf 17249018081))) (node (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 195720318328868)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 16644915306) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 13429720636300764741676)) (node (node (lf 102815008792731) (lf 835589) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 117112082825364) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 15033573472) (lf 2886000675) (lf 2886000675)) (lf 96114251522628260181950494) (lf 53332690034775) (lf 3514795))) (node (node (node (lf 1679533) (lf 3391811) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 119860189937736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 40136939708425) (lf 1062975421309026468)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328720) (lf 16040730831) (lf 1957999)) (node (node (lf 4093911069) (lf 11275395112) (lf 4093911069) (lf 4093911069)) (lf 4094124075) (lf 972895731106496662) (lf 1153058409375531192)) (node (node (lf 55528894275619) (lf 102264782405656) (lf 55528894275619) (lf 55528894275619)) (lf 4094042145) (lf 140202833862875) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 1843297)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 14362132566) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (node (lf 7896026205551422750854) (lf 1089543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101716973740197) (lf 132506252353737) (lf 140203773485263)) (node (node (lf 10805829783) (lf 1106022) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 123709622395033) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 131953475846196) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 16644833376) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 101715631349909) (lf 13422362629) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091763) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 6509830173) (lf 12215001142) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 120410617757850) (lf 3162371))) (node (node (node (lf 368645) (lf 3440955) (lf 368645) (lf 368645)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 130307766132963)) (node (node (lf 117108525670547) (lf 3506535) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 17047683198) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 132507057873069)) (node (node (lf 120409073885339) (lf 16107044869) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 188022797295686) (lf 1859795)) (node (node (lf 12013838499) (lf 1187942) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 53332690001999) (lf 3211529))) (node (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142137864) (lf 196819964190758)) (node (node (lf 47832447000599) (lf 3539313) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 14966972615) (lf 62129856929839)) (node (node (lf 6241624093) (lf 12214919222) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 119311441764553) (lf 876635)) (node (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 175926021586976) (lf 123710025162911) (lf 3424531))))) (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 131951596797976) (lf 99517413499043) (lf 99517413499043)) (lf 1450199766641705027) (lf 122610245099679)) (node (node (lf 1302663) (lf 3375433) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125705) (lf 132506789388489)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 12684894365) (lf 14227767303) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 123709622509721) (lf 2097388))) (node (node (node (lf 172037) (lf 3326245) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 139649252048936) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 1585320401457348688)) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 1261021641035644936) (lf 1187973) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996881045) (lf 8855446076609772716176) (lf 1144046262788145326)) (node (node (lf 14966579355) (lf 2031623) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 9150593986187843141784) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 116560447045686) (lf 26940786663461) (lf 26940786663461)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 16644866148) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 62129722712141)) (node (node (lf 7969822186296669536392) (lf 14362386518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 1531274456545656852) (lf 141303419363561)) (node (node (lf 725166411895472272) (lf 14227767313) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341879) (lf 51133398294605) (lf 3260675))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 12483084346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3506539) (lf 117110136348821) (lf 117110136348821)) (lf 7583703087) (lf 6375989323) (lf 15906726061)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 119311441748119) (lf 141303956185273)) (node (node (lf 12013887651) (lf 2031633) (lf 12013887651) (lf 12013887651)) (lf 1144019321196298414) (lf 52232909938767) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (lf 15235326147) (lf 140202699579551)) (node (node (lf 1695903) (lf 3490121) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 123709622493385) (lf 1933500))) (node (node (node (lf 1220741) (lf 3375401) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 116560312827956) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 1585320401323032608)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 119307280507029) (lf 11275378728) (lf 119307280507029) (lf 119307280507029)) (lf 846776247694688404) (lf 14295916691) (lf 62129856946225)) (node (node (lf 8191210140627843104918) (lf 10200743953) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107373) (lf 122610245066955) (lf 141304358969585))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333088032240467976) (lf 125356540198966) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1630279) (lf 1876069)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 2031718) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 62129722662989)) (node (node (lf 10404224882845128286226) (lf 15033475168) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 118761551708356) (lf 141303419314385)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 12839366271999406604316) (lf 3416479))) (node (node (node (lf 1679493) (lf 3506497) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 963883583378350214) (lf 1062977070778040516)) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703081) (lf 14027448523) (lf 15906676941)) (node (node (lf 1286173) (lf 10200743943) (lf 1286173) (lf 1286173)) (lf 1116994424628641944) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 29139809902627) (lf 92369177608216) (lf 29139809902627) (lf 29139809902627)) (lf 4228358193) (lf 69825364418591) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14161633475) (lf 9371954918371161129118)) (node (node (lf 139273) (lf 3342667) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 119861129461846) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 119311307448473) (lf 141304358887647))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 125356405981236) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 1153045214564909264)) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 15033221216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509461699) (lf 129207851638955)) (node (node (lf 119307280507017) (lf 12214902838) (lf 119307280507017) (lf 119307280507017)) (lf 170428463505430) (lf 14698569923) (lf 1657386792662171696)) (node (node (lf 6509830175) (lf 12080021521) (lf 6509830175) (lf 6509830175)) (lf 851282596235411612) (lf 122060489244874) (lf 17248952545))) (node (node (node (lf 237585) (lf 3506487) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 16644489270) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 195719848296484)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 132507057873125)) (node (node (lf 120407194837147) (lf 1089638) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1306066984232058915) (lf 15301640209) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 105015911309487) (lf 53332690034767) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3424579) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 123158724870216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142154308) (lf 1062977070777794724)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (lf 1080961228892078224) (lf 13893198023) (lf 62129856929895)) (node (node (lf 6241394717) (lf 12080021511) (lf 6241394717) (lf 6241394717)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 1040491)) (node (node (lf 29140078370853) (lf 109961363914776) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 123710025195679) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 11275124776) (lf 30239321546787) (lf 30239321546787)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 128657222615126) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 1117024664621220008)) (node (node (lf 1253401) (lf 1106053) (lf 1253401) (lf 1253401)) (lf 103915996995733) (lf 8265082710607389065360) (lf 140203773485231)) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 136904298930329) (lf 140754603065566))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 819747502366670982) (lf 16644472884) (lf 819747502366670982) (lf 819747502366670982)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 1062978719843958954)) (node (node (lf 101715094446217) (lf 13422862408) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 51132995510293) (lf 132507192107241)) (node (node (lf 6509830169) (lf 12482723857) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 999919527894007962) (lf 3187075))) (node (node (node (lf 630813) (lf 3473723) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 117660227125306) (lf 128104447385737) (lf 128104447385737)) (lf 56630687948871) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 3539303) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 1062963875027697860) (lf 15906726117)) (node (node (lf 102815008776339) (lf 16107217008) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 188022797295638) (lf 1859763)) (node (node (lf 15235063971) (lf 15704342545) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 69825498701911) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 1612349146650951718)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 16040714439) (lf 69826572574823)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 136903762043093) (lf 876603)) (node (node (lf 88253503491431971867082756) (lf 123155503644696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175925887369248) (lf 140202833862863) (lf 3522835))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 16644243480) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 1433735) (lf 3408201) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 123159530176596) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 100615582834835) (lf 3309947) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 62128917192783) (lf 69826438324327)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 136903762043081) (lf 17181802684))) (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 100067638165556) (lf 30239724199971) (lf 30239724199971)) (lf 55530505183301) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 125358956118106) (lf 15906218155) (lf 15906218155)) (lf 12175328519692063703115) (lf 131407546245291)) (node (node (lf 1261025489527685128) (lf 10200743941) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163571364) (lf 14430150867) (lf 1144045712696787118)) (node (node (lf 12819095703) (lf 2031751) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 9150593986187708924056) (lf 17249067257))) (node (node (node (lf 79790579942186610048679940) (lf 3473717) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 117659958689846) (lf 22542605918217) (lf 22542605918217)) (lf 8412670170696942895236) (lf 15772442819)) (node (node (lf 46732801122323) (lf 3375461) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 139653278580836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6241787981) (lf 62129722712109)) (node (node (lf 7969822190145161576584) (lf 14630469637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 119311307530437) (lf 141303419347177)) (node (node (lf 1008894837821505680) (lf 14228267092) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341871) (lf 51133398294557) (lf 3293443))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288703017) (lf 6375989319) (lf 16175177957)) (node (node (lf 981871590655615122) (lf 1187847) (lf 981871590655615122) (lf 981871590655615122)) (lf 833265998702641304) (lf 122610110881943) (lf 141303956054201)) (node (node (lf 15235113123) (lf 2031761) (lf 15235113123) (lf 15235113123)) (lf 1144019321196298398) (lf 69825364451415) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 102265856147496) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 9371954918371161194702)) (node (node (lf 1695919) (lf 3539273) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 131955623329876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (lf 169328817643556) (lf 62128917192777) (lf 110621361574202983892762670)) (node (node (lf 6375612447) (lf 14630838362) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 136904298930389) (lf 2089087))) (node (node (node (lf 1351813) (lf 3408169) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 117659824472116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681079912863791333380) (lf 141302345490649)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 16644784218) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 131407411962059)) (node (node (lf 101715631349911) (lf 12080021509) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 14698602707) (lf 62129856716849)) (node (node (lf 1318945) (lf 10201735192) (lf 1318945) (lf 1318945)) (lf 12685107357) (lf 122610245066907) (lf 141304358969569))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508168) (lf 12214648886) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 17046683750) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 62129722662957)) (node (node (lf 10404368998033204142098) (lf 15301640197) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 118761551708308) (lf 9445818464107210014928)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 12839352759550854397980) (lf 3449251))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 58826892337187) (lf 116561655005256) (lf 58826892337187) (lf 58826892337187)) (lf 963883583311200390) (lf 1062977070778040484)) (node (node (lf 7822230220957885309060) (lf 3375473) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318524526761) (lf 14027448519) (lf 15906676909)) (node (node (lf 2214830107) (lf 10201653272) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 55528088969251) (lf 98966247473176) (lf 55528088969251) (lf 55528088969251)) (lf 4228358177) (lf 123710025195735) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 119858042454056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235375299) (lf 9371954918370892693662)) (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 123159664394326) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 1117024664621449416)) (node (node (lf 6715326495144419672198) (lf 57349) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136010772) (lf 123709085573321) (lf 140203907735759)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 136903762026649) (lf 141304358887615))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 12080431156) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 1013431976446263456)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 119309428007063) (lf 12482723845) (lf 119309428007063) (lf 119309428007063)) (lf 170427993604118) (lf 14698569875) (lf 13577312605488510795824)) (node (node (lf 2214830105) (lf 12080783412) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 122060489244826) (lf 141303956250849))) (node (node (node (lf 368657) (lf 3522871) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 139650191573046) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 1603340847750348836)) (node (node (lf 117108257235091) (lf 3424615) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 16644964464) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 16175177963)) (node (node (lf 102814874558611) (lf 15704342533) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 15302008932) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 253969) (lf 3457347) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 1477220814650114056) (lf 61029808136231)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 14966972619) (lf 69826572574827)) (node (node (lf 4093878293) (lf 12080701492) (lf 4093878293) (lf 4093878293)) (lf 105016045559987) (lf 999917328870719638) (lf 1040475)) (node (node (lf 55528357437477) (lf 116558433779736) (lf 55528357437477) (lf 55528357437477)) (lf 175926021685296) (lf 123710025162959) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3391779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 131955757547606) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 13745439023113) (lf 139269) (lf 13745439023113) (lf 13745439023113)) (lf 99517816152213) (lf 8855378520966094717072) (lf 1144046262788374734)) (node (node (lf 14966595743) (lf 15704580202) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 136903761928345) (lf 140754603065534))) (node (node (node (lf 1368199) (lf 3457327) (lf 1368199) (lf 1368199)) (node (lf 819750800968704134) (lf 139650057355316) (lf 819750800968704134) (lf 819750800968704134)) (lf 125908377215173) (lf 1153045214162190496)) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 15301656676) (lf 3154468903) (lf 3154468903)) (lf 1053962173398221003) (lf 1071985919098699946)) (node (node (lf 119309428007061) (lf 14227767301) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 186923151433796) (lf 141303419363565)) (node (node (lf 87046200935750735069642768) (lf 12483436602) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341883) (lf 53332555817045) (lf 3195139))) (node (node (node (lf 630829) (lf 3277117) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 119859250413626) (lf 128104984289417) (lf 128104984289417)) (lf 98530627489893313900199942) (lf 128108474425509)) (node (node (lf 99516339658901) (lf 3359083) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 1695823) (lf 130307900350669)) (node (node (lf 120407194820755) (lf 2031621) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 188022327394326) (lf 1728691)) (node (node (lf 11476983971) (lf 15704662122) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 53332690001951) (lf 3326217))) (node (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 16644636744) (lf 129205167038635) (lf 129205167038635)) (lf 110514274869385) (lf 196819494158374)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 16040845519) (lf 62129856897103)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 119311441764505) (lf 745531)) (node (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 140202833862815) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 139648178307096) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 1695879) (lf 3424585) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 846764701413228692) (lf 14362001415) (lf 846764701413228692) (lf 846764701413228692)) (lf 102816351084699) (lf 119311441666201) (lf 2097340))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 102266661453876) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 3408215) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 14630568026) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 130307900334283)) (node (node (lf 1261025489527668744) (lf 10201636888) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163571348) (lf 14698586323) (lf 1974385)) (node (node (lf 14966579351) (lf 17046683655) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1794139) (lf 17249067249))) (node (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 15704342630) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 7969822190145161560200) (lf 14630821978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 119311307530389) (lf 132507057856721)) (node (node (lf 1008894837821472912) (lf 14362001425) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341855) (lf 53332555767885) (lf 3326211))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 927851487757353094) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695672361) (lf 7449731143) (lf 16175177933)) (node (node (lf 981886983952629915) (lf 1105937) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116994424628740264) (lf 119311441649815) (lf 136904835801273)) (node (node (lf 8338730055520019054755) (lf 17046683665) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019321196232862) (lf 52232909938719) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (lf 14161600707) (lf 8265145767599913156766)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 16644735060) (lf 1417261) (lf 1417261)) (lf 128107668971721) (lf 136905372803241)) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 169328817643540) (lf 101553310987325458780586000) (lf 140203907735787)) (node (node (lf 2080595991) (lf 15033171975) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 123709622493337) (lf 8523604031))) (node (node (node (lf 1613957) (lf 3424553) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 119858847760436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111478853827) (lf 123710025179297)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 131407411962027)) (node (node (lf 119307817394327) (lf 12080685108) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 14430134467) (lf 62129722499121)) (node (node (lf 2214846489) (lf 11274616849) (lf 2214846489) (lf 2214846489)) (lf 12685058221) (lf 122610245001371) (lf 17249018097))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732491784) (lf 128655075131446) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56629748359235) (lf 195720318328900)) (node (node (lf 83418980732527781374738436) (lf 3539301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 10404369013426501156891) (lf 15301910628) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855784546461073558) (lf 972894631594852500) (lf 9445818464107210014896)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 1826911) (lf 3482023))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 2214830101) (lf 11274616839) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 29140078338083) (lf 100065759117336) (lf 29140078338083) (lf 29140078338083)) (lf 4228259873) (lf 123710025195727) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 123156577386536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8338874188302428700867) (lf 9371950412022486253726)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 125358687682646) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 1117024664621449384)) (node (node (lf 7895918115861830975622) (lf 1105925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447603) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 10805829787) (lf 835591) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 136904298930377) (lf 141304358756543))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 128654940913716) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 1153045214564909216)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 1071986469458690218)) (node (node (lf 88520954912905) (lf 12483338298) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036613654) (lf 8043744303020015894674) (lf 1657386792661942320)) (node (node (lf 53328528777241) (lf 12214255633) (lf 53328528777241) (lf 53328528777241)) (lf 4228341815) (lf 122060489179290) (lf 1157564758855909600))) (node (node (node (lf 630801) (lf 3359035) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (lf 47834057990211) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 120407060603027) (lf 15704563818) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 52232641372183) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 835601) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 53332690034719) (lf 3178761))) (node (node (node (lf 385041) (lf 3490115) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 13422608456) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142154248) (lf 196819964190790)) (node (node (lf 47830836387863) (lf 3506545) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 16040714443) (lf 62129856929871)) (node (node (lf 6241361941) (lf 12214255623) (lf 6241361941) (lf 6241361941)) (lf 105016045559979) (lf 123709622509781) (lf 1040443)) (node (node (lf 55528894308389) (lf 117657945423896) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685280) (lf 140202833862871) (lf 3391763)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 131952670539816) (lf 30239724216359) (lf 30239724216359)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 16644751446) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 13355938164705535279146)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447589) (lf 8855446076609906966672) (lf 1144046262788374702)) (node (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (lf 4094074925) (lf 8265118743802991411352) (lf 140754602934462))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 14228168788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 186923151433748) (lf 132507192107217)) (node (node (lf 123705863954585) (lf 13422362641) (lf 123705863954585) (lf 123705863954585)) (lf 4228309039) (lf 53332555817037) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3309887) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 123157785346106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 130307497681093)) (node (node (lf 117108525703317) (lf 3391851) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 5436465223) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 2031749) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 1540282755446259734) (lf 15168323762)) (node (node (lf 12013854883) (lf 16107044881) (lf 12013854883) (lf 12013854883)) (lf 140200551833759) (lf 69825498701903) (lf 3178765))) (node (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 139651399532616) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035271) (lf 1612349146650951718)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 123709622509769) (lf 1702429935492874298)) (node (node (lf 99517145063587) (lf 10201382936) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 122610245099727) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e25e4c68f12b12f1e1d4838a978b0c8c3384bc3849624a25e0c7ed0cf92efe013802300420d543b6858d0b2e24f449c854111361f2c4428bbd88ea2eee22a895097731fb433c4bb78a8224f25dac2f506aa0d225d9c7cf10612ec62ff84b50b752ebe3768072975b247441f4bab8af61dba5d4c57b0ed911fe2c087ad0bee18ec2b785730a5e13b43b4847f08cd2e9e01380230a812e962bd8ba38a4a15c25d0c5850ed12e7e012802306220cc45cecaff107d2e6e2e7856e9733149c2da4b978fa621225cac60b0e2e023a5c9c90710820c425c8c2f506a20d2a5c7c7d111412e362a08b8b91962e2647a889e970f0c445c2c8a1170723044234b81910a2dfe483889a96fb0d7c3b74b7b8622194c5bccb37108924764858908922b18042ba422f88a619da000c91d0002245403d822f0fde209e47d882690af1f5442b4b77923e245c1ea83d3011d2dd6012802306212dce21e849c96e31f444454b6f8b221da25b6c45b0ab213a433b4b6b915223f448645e38bc6116c2ac4b69889619da5b3c5250af215c25afc02700422d7a5b2c2f506aa0d2a5b1c7b50ed12d86111895096bf11d426f847896bb088c188867d16b720fc5acc90b11a12d462138652969f1eb42cd876c967314942bd856e966719bc33684d908812bd627d8af496370a1435e48dd9216237257ac2d9011d2bce3d5879a8f33134c152807287030e0455a877315762bcc57a879907022ad43b98abb0ef22a8c4e8899112960eb41d58073163616dc2538b450f452c6e1c08ab515ea1e643b98abb06f21e8a57dc27f07212bd61c08ab50ee62aec4e8877915461e644c88b1f07b22bea3ccc381156a1dcc55d8779154627444a58b1b0f261e1c1d683ab00e61e0c26987990eba0df42dc479987022ad43b98abb132227443bc8aa316362c7c5598717156e1e4c3cc82d30f0e0eb44a583ab00e61e0c3758ab109b21afc1d48a310726180454a82d70c0e173c378839102c216b455c8b5114922d5c50b8b390faa229457a8b4f16652ce641f88c5061e193c05f8551150a14ec59c4b5785d6088c0fb867916ab09245a9c8d1121620aa5a8c34f068e0d6c08b4b4f8d261da43b5859d06b2156c4fd80f914912c6e1c08ab50ee62aec3bc8aa313a2264458d8795168a13dc2db8b4d86f21e1a5a5c4d30f052d263ae837d0b692c6e1c08ab50ee62c6c55d4b4784ea0e325a2c3db07b2023a5a1c71516831e9c3cd4b3f81fe03f45754b3991322314327842714e61a4c3b4876b0b3a0d7c29f89fb019628c2589c3310cf22bc642887ed91ea235a1c0c38115e22aea1c0c3810fda0a0c14289d11322252c3ba8b13154612dc25a8b11003a023c0b0830516792bc65788b38967b0e2c0d485b4967705842da4b398fda0e0435886ab0f120ddc589879d15752cde3e788ca966b03e41994b2d884e14f2591c22306612c5659688a48703252c4c887ed050a0e045888b1516462ae21c3c6b509fa16ca1c0c7ed07020e1c58a8b349667115453943818fda2c5459985bb15461dd455d83810f161a943d1438187022cd63c586a90ebd2cce58a85b915461dd455d8b330f2e1e1a599c7ed0b722a8c58a877515762bec35287930f092c7e3038605011d2c5658f8abb13a2252c5958b1496631f2c420830e965f031429f4b2d8faa2262594c6710cd61a241084b278faa2bd2580c00903f22c0258fc7ed06fe0a144c8894b0eea2a8c58ec5b9162314d4299801c8fdb2c4458e8759163e1fb455d87750b722a8a3f6cb1f16222c743ad838f072227444c8894b07b61fb459586b8963f2c4458e875b071e0e444e8899112962c4c55d83db07b2023c2548b26963b2c444e8899112962c7455d8b290fda1af4596838f071a0c0c1828b1f00392cb64c889d1163a2aec59487ed0d6e252c5954b29963a2aec58889d11322252c1ed838d07220c0c182801d16521aec595c3ad15dd2ca64e8894b095a2c9e1d683ab00e52c7658889d11322252c3ba8aa3163a12dc589838f06060c1400e4b13875a2c4a58ec6bb15de0eb41c78b178eba16e2588c9d11322252c58e817f162e057c0b08b05164a1fb455d8b1315de2c42592c6b70d7a0ac42698072962f2c740bf89d112962bbc58b4b1d93a2252c58e815516492c7658e8ab8964b2bbc3c54b1d9296264458e8303003a2c8c4e8894b02b22bbc5834b1d9296264458289d10712068458e86b70d7a134c58f801d1646056425a8073011e0abc16a81e696472a8c3ba8abb16431e943c34b1f93a2264425b84b31546023c3ba83d915752c760d089d11322252c16c808f0e3213dc55d8b110eea2a8c0ac8aee96372ae458cc7a50f3d2c5e551877515762c565788782962727444a5877515460eac2578072962327444c8894b0d761ae43228647003a05840ad8aa30eea2aec3f6c71b0e32023a3f0c7ed0f7f017c3df87e0961f1bcc5594b0d8de619e2585c7bb018a2c263dc8008960f191425b86ba960b1914323801c96070024580c05f0f7223fc3ef4aff9216212a57ec7a50f352bee55c8af98f4a1e7257bc7d508aa2bd6468867695e71e1c578c7a515712bbe37186e100e52bb625a86050b65117e22f84b1082d2bae114822b15d3002403d87bd12061fb2573c7ed00f52b963be8a5e95c7102c20386b495c304342b84adf83fe0ca256ec0e10a9d2b6e0b1800b00e5) (q (ReplayFast.packedGroup 6 0x323e3d78782991b0c94645c3a918a1322617b8c50990f1e943c14c5b98b62762642c5850af6270421389c4990715742388122990306d406381208f7b240c3de4c7f83760fea3f0c7e100f531f607c855c85330a6414983fa98bb03e419a4c5b93ba31744f086c10de6316a63dc88b08e5316e46381e90c9e279420c8c5b1382109c4e2857b0b1a27244e88c7988aa143463bc731164e23b262dc0a1013e026c040807f12d21614349826304d2125c1ac8c5a98e70f0407f833298bb277462e877318e531d60d983c107f131ce3d389e898e30d7c1344c5d98ba31be35f878298db1de44e64c6b818e0c3a62fc0cb0a813176463864f03d2106462e89c1084e271462f89e498d31e6c2e781bb0c51319e0dd8c65872a0fda631c3a90f0d31860dd812498bf028404f809b0af6165434789c9135a1d54131826908aa1bc410c83590cf626e446b80f90f9e214419a4c5d8142027c04d808100fe25a43488263092e09a44f283590b0a316e11f801b08d9316610c867898af1dcc4ee4c558d8230fa629c5bd0a7931463bd89bc989f1c943a94c4d8fbe017a625c5cf0c7131260fb8b50988f1dcc4f44c3d8b9e175461e4c45803612ea621cc3f13813106065853e987f109c3274c3d8b66273261dcb8d0c9d2c263dd8b0898731f5445289d9186f11542ac4c358eae2782619c0cb061d30c6213864f171614f25d8c52d176130be5bc8650911f23fc4474c2d880e1344223434183aa0d041944c2b816a0452614c6eb0f05309e5a584b8984b3094539858114dd30962c285971529302601d803f0aea26225f9c043024d2f7e550857b15212e7e29685b290832e7c4204ba38afa2e8a5e4c7cb117218925c4c233069522264448b890a812f0e47a888897771afc3354bb78ba21892582c2bb07f11f464ae8001124a2c1401280230fa22f7c5bb892d062221043e5876d105a0d6c1b1893117e624a25bbc3610ed91f46013802500462d844968311108e1f443b488a1176d2d861b0876a960b2574013802500462d84582892d062221045bb8844960b25745b08bbb0ec61d843d8894900022494077891f122e009c011801f160a150449e80e1028601445e4825518112eee01380251136227c5bbc7cb0f9e20b44658b770ca625644a68689178624a25b0cb6117752ede2ca8bb6977725740008925004e008c3b785950b3a166c2c4893d127225244a0854111321f544528c2512c2176c5dd8558984b1e944ae4b6192ba0004492836106b60d8c496893116c224a2611c67d184308641a54bdf804e00842ca859d0b3624f449c894917be2e9a60fc7d5114a156260ec5890edd2f7e44d889f0f961f3c44288cb17be11e2579c70f15e52fce012802117e5306e35f8734973f241c4164b618f4a25841e18b61173d2f7e5bb8bde9833242c4624c1791fa22a260acb150ab1304e48588a497931a245e5894d12722ffc5ec8bc8960b2f2c582892912a208641118c0996ca24c25f9cb6104952f0e0128021177f0bac1274bbd96b22312582c687160a2f0a5bbc68118252c762c480e1162314942a64b05981225323e4c3b1075e1f22418c4550ced1fd631f875e800300044ae47c98dce01ca23fc07b0f921fd2000c0ef08fe03e407b8931106224b458280250046008418880011082211c3e587d1101622840938ba7127a16340dd894890632c140118021177e252441887cf101e306a418c83111122ef2582c02500460084582892d062221043e5880b024e06ec60b4b05922e007c5da8b6505ea0d543d289610eee1dd43b98935128a25541d48b77096a0c940ea8b110ebe2c140b08b1c8e5b1e441fc872d0c512d7e2868628911723444858882800324c400081bb129206b45f2892d004e0094010876d0ed22fcc1ac893912522d7c12788330fa2222c23c85010c792d7e012802307e20bac18a8959108a1a043e7894d11962ffa000c0210046049c40787cf111220c44988027004a1db45f98359127224a45af84750496093c16f8455000111fe0778941183230544a4858108fe25843ba894517bb14b45ee4c1b8376049a60ccc15182f1ec44a44c15922e009c01280230042007c0dd812710161f2c420889b118e0c442a0892d127a14942bd85710a96153420280db003a0be43af864318272ffc4a64be797ce150a5e6c89b120e22e25e4c885105a009c0128021179a092c23c89290a1a2f22608c62108f111fe48f89170bee15cc3cf879b15ea066c23f4c0f86aa1dba606c40508cd302e1d4878a98132fc45ff4c0782c20e4241ac7d3106920be47e882e980b06a416a83e698072e345a84c018bbe1e425ffc027004a194a374c6e70dd12ff622a8bfb8df619da5fcc4550cf92fde37d8678977b009c0108b6506aa08643b58bc317792fd617e83d707152fce013802500421db43b483590d1a1a1c4948959129a0bac127865317e32f644164bef923a22da5f6c02500460084093831517d72f844054b958f3a2e543cf4be985aa023a5f3c89d0c561f3445d4be586aa1db25f1cbe110c92f0e01280210d262f0a5f0c90710812f360138021179a11e45efc50d12b12f762f6856e97b722145ecc907118d1ba63748072902323044084bd796b222da5eac68d0ed12f4e21c854a97a3212c5e7c90b10c5205647f8814979b1a3c4a8822312512f2e3498b7c902f240c40b4bbd977a) (ReplayFast.packedGroup 6 0x1ada6d1c92312d232643af4da18de627726cfc7ed11553676050809b12d2020424d849d085e11b26cdc4670032006c20883070ebd3666050809f0de21c143a986d513b9365e1d483e09b2b361c4344d9393621a4c24d4d91935a35544da4d8f88962fec4ec4d8d8446010c1254d8b87860cca5b9c6870142026c5b94d898e6e361e47a88f29b0b1ec431d4d8388aa360628684729af301fc0408d789aff17443ea4d7d85f61d7a6bdc6e50142027c3d786810ead2e0e292856c914322845c1830e9af318fc3904d7781f233ac1e18cff066535d600b801b0a6d35ce57f88989ae30e541874d6f87261e126b6c333167e0cc23f7c7ef00f535ae07c84550ab935a64ec8d6788aa35962ac88ab11ea235c33b4d638eea27a26b0c6f10ea5357e31588bf918222fa6aec07d12d2038406d81149ab712544e047cd8f9a02fc421830e9ab31b043284d5781de0cca6aac09d01360d842ca8d449aa7088c6a8c4550ab22f065e088aa9a9f03bc2ad4d4d982622da6a5c07d12d204a40558114921324246a4c90b11d9351e17b838a9a8b03840a34d43906a093a6a0c09d0136043469fc35b028934f64ee8d3b8de619da58dc647163534e61c986bf0f0934de1da879c9a5702fc6954d35876a34c4399484b9096234419886791a670ed4698c6f10f3934be06d832a9a5b04345d14d2b8832153a694cbc90ebd349e0fb86508f9f235c3e788510661306660c884a9a4b16244d64d238b122dda690c7230d69347e35f864e9a3b16143b74d1b81960c4268cc6931362345e11186789a2b14343114d13921a213e47e884e9a2319e4687c90d1a1b23f446a4d0b83ee0c345bc8b509a131bec4ec4d07821a0512682c0611246043408880e69a0708a433c47d588aa14342ac88a50faa22dc3114d0180c6248c0ec821099ff22b446088529793005c00c864891372f2444d4cfd88aa109c58ac559162a14f2646c0a1013602044b480651246323267dc455182b305429f4cf983ee0c5267bc1f70ca533d634089d913c2088c679c2eb049933c607c81bb0ab622943ea88b70c4933be1aa89b899db02ec0b24ceb81f2156a674c07d12d202dc08b4ce780c2248c05880ea99cb03e4671c7d5114a156a670c0f90196156c66c830e99bb01fc03e83a917ca0f82665c0a1013e1c3c644c6d50ea5313e4ee87b9189e332c32888c50faa234466187df0c96028404f809b00ca248c3d5875513b21bc433b844b08aa27042c8859d092e27144d684470812032c20589b519121d7a665c6c119962782669c2eb0e65313e4ee8c470f72277466986510d82278434689c116a2313c4e24cd3918a1f5466e868d1382334c4ec4cdd8ec2192c032806319b9337e2868ccd8ba2188a3efc64b00ca018c66687df0ec21a3466ec6ef0f051f7e66187a5199a16444e287b913ba192c050809f0136019403187df0ca2231446587d50f9e234444f85410832125c22587830dde1d544ec8cdb8de219da66ccc13107d335e29a8162999b33344e04cd586fa058a666c9dd0f7233344e2864b00ca018c62786ef190e311a627c58d13a21ee466a89e90bb6313c3288c391189313e4ee80a1013e020403f86bf19961d846274cd58f72276466987d5118a194435f8cbc99a711543d588a511a2156433b85cf19a31bc43cd4ccf86b20d2a665c7af0fbd32de3dc80bf196e26b466589c513ca16744e08ccd884e300a665c59513c933261c9878a998f0d7c3b54cc5836218a265bccb719862c844f24cbb8a7e32ec44f4cc3988e2772660c1bb16bd32fe3d38784997b1e9c3c14cbb8f9e232c3284c3f987e109c5c64cb7823632da436c91307ee1f4e3e9886c996f2774040806500c2248c3bd8779137a27341d480ed01ca151c00c80ad097616e264ac9090faa231432847258e4a1d52646c44708da125a636c7050ced1f2e3e688c90ca11ee64ee81e90f721f2c46989e518da32dc4d881f7191a26d2636c9e50f721f2c42689dd18da26d41af8355136226e465d89bd076e32541984cbb93ca27743dc87cb109a31b44da8361135a0d544dc835f1362202c0f482f7197a272407c8cbb0246048402181bb1382165c4e84cbd93ba1ee43e5884d13ca31b44da82f706c226b41af89b1101607a42c0858513a227040dd8043024e32ee05f8cb987520caa636c7670eca07a404f809b03ee26c41ac836304c626e44d68219066a0cc407c83b5078627244f4879f0c0231b265bc09f0136097c13482190d1e278458689d8996b2744659c50d0e6132c62868738995f027c04d8cad86b209a2655c7050cf132a6212864e994f03e4652c3b70665328e3d987828f731ee44f24ca1993a193a64fc4190aa1327635f878a9937088c33e4c9985f20bec00e46c78d8e324e214864e986b109c2a047b9918e1ee461a4c8b8666049462dc84b1216202261ac9dd0c9e1afc3608c8f13c11f7e050809f0d7e1b0461a47bb88aa27623dccc5b136207dc4da81ed03ea226c0f489dd12ca247c04880611246324c4e085910b2e16744e289d1135a10a42108c970a7e172402f87df0f761ee400480a301ce3224645832a992f259448f8091018603245814c93990a272462d89b103ee26d40f48427138a16342ca89d1135a010c6498355137203e40dd812510121f544258335192b088c4ec4c9393ba32366448c8c99230d2c3af81e10471))) (q (ReplayFast.packedGroup 6 0xcc232ac7ab0f3a1bc43a98999007600f43a0897516ca25e46e887c912e21c3c4ce82230cf2234c48388c70caa37cc0428c090ed215ec70089850d7e1b9470289948f931a3c66347539bfa19543d58b951bfa1eac6e8865517b61c5c165879b0bee37d43478bdb05961c5c3d586550f3617dc6fe8dd11bea232c3a987410f92254c51a86e910970ec43c347c98f5619546e88dfd18122f6c38b82cb07ba1e6c2fb8df511961d4c36a87c9149e1de452347c98f5619546e88dfd18122d145ed871705961e6c2fb8df51c06232c3a986d5109629943e48a0c90971eac32a8dd11bfa30245a28bdb0e2e0b2c3cd85f71bea380c46587530daa212c3e48cdd8efa2aa2425c6d519b91f261118bdb05961c5c3d586550f3617dc6fe8dd11bea232c3a986bf18121d042aa884b121623143e48e058ef2193c2138a709c071a04552877d14c1366e100866c97b737f432a808f0c161eac5798b450e822f6c347876b06be28dc3bd8a2697b737f432a808f0c1606943d58dd117b614bc23385730b120f7c6cd4b1384462c4a6cdc6550f5630246fe808f0c161e6c5798d9a9c0332fc3ab83af05dd366e3d58cbd0f0e1cec3b5836507621ba44ab8779128d2f6e3d5860b0f36069459c8af307be19546fe8b45076a30246e88d9b0ade15d42c4844b0f061bc435f86e50e761dac1af8e0119ba380c6138a8914ee2f6c4ff4e03948629044f78bdb884e010c3278bdb08e938065258abd1432309e11187ce981337f432a87ab0aaa1804296879f0f36302438b808f17d306842da47419bfa1eac6e886550aaa0c243a086010a5a1e7c3cd8c09168a1c5c04783df034a366a58fc6e50f051d0658f8740974b00f45f44b1f9bfa19543d586d50e1e32fc3ce8ba506ee2d1435c8015184d1d066fe87ab0caa1d0458f8dff8e2e0f643ce4b1f9bee2c7a6fec609168537ee52c8df98efa2a0a6fbc98d0ef226723a0c7ab1ba21d043c34df1805600bc2a74dd18b0a2f5256dc1f7084e3732424c6810ce51d063d58655174a155465e82b10dca1b9c39d87690b1216043a086010a5a1e7c2da81a102fe2b6a3a0cdd10e1e21246f88393084e1d045538ab313fe16f406588a10a7937ce39f8782974b0e4c32a87ab0f361e742fb86090c162e943b587690af616242c28df306b20f841658df58e9e1d54373851a9be70c241b283dd011e26044c88971130a25b402181bb0196049c6f4cbeb061d2e963d586550f3a1e6c304860b0c020e4c340868d0d1e232c6f483dd011e00ec01f8981132a25c46858ba5130937a61c983e105961d4c35f86d51bd237c655f8779154937a66f68cdc9b1b342c53b4cdd942a1de450e4c918a4a15ec2a648cb8e8e1e0a32ac7ab00c2018c04f80a11af6332c65e878713aa0e4c6f486550f361e743aa868f07661e1c03f807d12d233741f087670aca158417a8c908cab1afc3d5873b13b21dac3b485890b0a32143dc89ad1382195446388cb120e23d44168845061a26d41af8355136236344dc4de98f561e1c1c98cbd0d7e35ec4ea8ccb075226d46f4873b0ed215ec2c48c850f7227144d686550196233c5cb830e9bd335ec4ea80a1013e1eac3aa868f1ba737b44d84b1f811e2d1458f4c2587be2c7e305879e8e831e9c65e873b0ed61da43a086bf072621242138d0b0c9e2314465890b11ea2114187830d019607a44b6892713d6013c1ac826313de08644254849997a1b9c1c987170e2a1c3c49d8c25130227cc37480cb02fe0c3c58f884914e221bc2de88a30a7d374638a87170f4e37446e98cbd1bae37a439d87690af6250c37483ad14b61c3c6f7c77b153537b60fb8de11a4d37a64d28a9f011e14942a68de90aa137ae4d2808e9bd3020c2bc860b181a1e7c0d285749ba71c3c6f44d9b9b3615d26e8c70f1ba637446f4ca8b127e32f437483ad0ef6296258fcb1f1bcf16d42db84130975374638787151ba232f46eb86e70a4e15440178ddd0dd237960bf85b89ba31bc43878cbd1bae37942a98dd112a62b1c37483ad0ef6298a5f8cbf1049537466f585910b1a379c49d894b1ba2251a6f3c58d0b221ba41d68de715521dec52e4de79bce11546b285d10ef22ad26f2c6f10e1e32f4373873b0d7e0e4c3d38419005e1ba41d68de51bbe37a43b48deb95a21de455647eb91fe1faa6f4cddb1bce16443bc8ad09bcf1de453c4de5805e10641848acb0ed21dac2c885450886006400d840b0ebe0c1c1ac8a1b03ee378e3278de196f20c326efc4551bb1377620384ba9bb72ab42c88a709bb319dc5de864e9baf00ac0c286e89ba71c3c4a78abf197a1ba41d6877b14c1374622a85d11ac91f2665e87871ba21f242928dd30dd23756015802f0aa1374e2928185076215342bd8a3a8f93250c3e48a2c9ba328ac49f87c89b9f0ed43d14dcd8a7a2e2c3294dcb87ae0d3a6e4cd9f0ab11f3e3e7867e9703109c2398b810a79371e36686509b8b1a346ce4dc385d61ce26adc0a10136112c22a8d5a9b8334043af4dbf85fa0d3a57bcaf711313266491896919312dce2c88b72913b23f444e4dbd9716193a6ddc7a5188d232647e88c89b731b54391480d91fa20326dbc3f717a20cca6dac6b30b75221e47e88869b671c1468b4db18eee26f242ac86f10a936be35983909b5b01f40308dab8172058a6d4c52d0ebd369e17a875e9b4b0bf43af4cdb99b6) (q (ReplayFast.packedGroup 6 0x156c732ccff0669398e21c84949cc3069c08c4b0f961e2ad2717c2f90ebe076c19249a9864e0cb417c8212934b026c02849a180160034183499d93f203e452349998036078c25c86bc932b1914323801c932304441a44981802e0bec4c0498d80de058a4c4c02d00560cb2491c1d7124526164f6835b1449260606d897d86520c9c156821292f3110c2a5497583ee0c324b8c3b707e925b625b841692d316444b3c6870edd251e35a82a50d79248e150821092370edc111891786622f441fa490b844609346758046920f07d432846278c4e23cc39c401d92b60072482c9431209240e49f8902920324cc48048ff929623fa47ec95f11f923ee4b188fa91eb255c47a48e9927623a2460c92f118122d649388b49163254c45848ad929e22b2448c92b112121de49b887690eb251c43a408f9246023a439c92310e521c64908870807300a401c4861803e2182163c02d1c5d0a7e163829e80a300a4028404d80520132027c029009d011e0498046808b024c022404981260122023c031008d01160188044809300c4024408f9236023a00ac015011d004e009808e80230044047401d93420072482c9890039240e4c2801c920325e400e48ff9322007247ec9a5003923ee4d4801c91eb267400e48e993020072460c975003922d64b6801c9163266400e48ad932a0072448c971003921de4be801c90eb263400e487392d20072438c96700390216042801c8107020c00e403f807e007201ec03d003900e601c801c90c3245c00e4087810e007201dc03b0039017e430805e80132184004482390c2208a3eec8610fb901ee45a807a8f8b22d43e247e591d21f923e3c8e90f8d1f0e47487c28f8323ec3e0481f91f6207a402c8fb10091f6e47d87da8eff240c3bf486f9206224241cc90310711ff648187fc906f23fc41b480191fe20023fbc8fd0fed1fc647e87f08ff3241c3fc41d3920e074a054c907015120f648588b08fd321bc3f4481390de204a3f9c8c10fe5207646088ac880723d420142c591ea0b123bfc9010efd1fee482877e880721d420147f990e2100a3fbc87308051fce43b8402858b20f416241d3903a074a054c7f701511fc63fc80a88fd31fec054407b8fe601ea3f2c7f100f5017e3f4805e8fc71f8c02f47c78fca017a004c7c700111f163e280088f871f0c00447c18f82002259fc033167d2bae01a8aea9a5302e46944dc58b2237121a0c2ff0681397e37988308ee30d8c3b84e2786c6389a5e3c2f7178d040e0198102837b02540de40cf8046033a0fdc02503f507f601281fc820300cc080422d806a08b222ec03708b910b6013842c8857009c215450f8132143a023c021008d011601080448a23026428840498042012268ec6871a3938be1508e2e853f027c14f474181421d026a0c5891a81303601f8c0c99971e9c6654c2b807630aa290c0a10a4111b601f846c88d300fc234446b807e11aa233c03f08cd1116017844480a300e402845238142148a28dc0a10a35147e050851e8a3b028428e40e580560392074c02b01d1039e01580e681d700ac07542ef813e0bba179c09f05e5070e04e81c2838f02740e3404d807201320e4c09d0391013e01c804e95eb00fc57a41158076045208bc03b022d08f601e823c823300ec08c4441805e1102076c02b01d90bc604f82f0842f00b410b41c5813a071211dc03d047508fe01e823e847300f411c4447805e111a221c02f088511260178448842b00b410a4213805a084a108c02d042138c60158e309bbb13446ee4c2d805e30b272ec6890edd396e2c0876c9cb307fc1048288853f0a7c1784e5783760fda72ac4b50b65394e25a86b49ca31b6c3c54e4f8a5a15b2726c04b028d392e35585b8908723f442148df920e237a724c43b0ce51b660d1838a8daf1b5c36c80729c8f09f41c447eb8fd601ea722c2a50511390e2fb879e9c83173c280862885870b0c16083308fcf017c45a87e691ab115447e88d50ced23ce47988f5117938fe3cf86f11c7b173c6b34e3b97761cc271cc0ef06691ef63de800890fb23ec43e4e3785720adc1984e3585060e2243dc90310f538ce349876a8ee31a4c2ce87709c6302b40be80ea9c5f075c10a4e2d809604fa715c44b093538a60ef81dd0711389e025859d0289389607c89f496d72dac6754e238b3a1dba710c6f10f45387e16783909c3b1dcc5454e1b8d2616143b84e19850a0e2270bc4610ae1385617b83889c2710643294e118d261dba707c4610ad9383654187791515382e30087a29c1306b43144e078d121daa454c8fd1152156a6a4c73111a335244684e058eea2a0a701c4b3082d38062ed855a9bfb10ec3354df787220e240bf8b249beb01ec3f587d69be71b6c35b4d29817634a2676c8fd11aa19e265fc06f00da1bba604c5270f0e2e645e7c5b3056205fc5a5807287cb06940d48b3887c70f9404483e2914b06ec67583f7179e22925edc123024206ec50b804314e52e5617e875f07120e3c1ea8cec89bf176431484df0ab12d16037807107652cce0d483e691af1eac3b448cb86520c940c280e68f932ccc3a9c02f0cdd1d0626b851a8cab1d046048753007600f4041808512ea2d9432a8d97197e1b546fb46558ea6266401d803d0e8225d45b289790f561f244b882230f3a1bc433c88d711ea214432a873b197e0ea44be88c7876e) (ReplayFast.packedGroup 6 0x107c3df87bd113e108c2268f689f33288c55d8fbf1f31382651187af15ae0bac1ca8e09158a07dc4ba8845107e2f845d98c1310ca093c124897118fe0fec77483f50082086452a8a07035a0ed47db834d1a9e2a827eec7db0fc5382651187af15ae0bac1ca8e09107e2f84609886512e231fc1fd8ee914aa281c0d68fc7134a29fc7db8aa11ee21562704ca23072a0c340f4830f017e3f745488c33140e1ebc56b82eb0ef62b4c36d863f0cda1d843b1868700a2269453f886b028e143445f8e089fc70c3c05f8fcb1d6d01464f48c7f07f63ba450381ad028e3f1c0284fdd94461ebc56b82eb072a3f7441f8be1182621944b88c7f07f63ba452a8a07035a16547e389a514fe051456680ef021a2a8422a855e9fbb288c3d78ad7072a0c3c18680bf03d23f747f14fe58fa6230a7f1cc911f322a843ac866d0ce21a1c20c8a7f159a3f8628684550ab23f7e7dc84729fbb1b6c7ea4f9985d615442a68595140e31fc43388871f313f6e3bb8ad89fb3188c0c6862a8997142c26587309e4707a47914fd7889a15627eac77b15a53f4e29285790a953f4605281029f33106421e8f9914fd3f3e2be854c9f9b164c2a94fcb8a4e15327e4c5271eb13f1e2ce89669f8b13442dc4fc38a1a283a7e0c66d0ce21a1c2204fbf8a4a149c7554fbd812e1cda7ddc0991d413ee660988829ddf25447774fb7821a16240a24d3f821a162469f4fb58a1a1cda7d9c3bd1f630e547664faf89da147a7d6ce870b713eae1c9830e9f5316447ac4fa789e612ea7c4cf890b651b4e369866a9f4b19c47d1c9230d753e862e48f9f819a14fa7cec50b0c453e6e29a83010ebd3e662868efc9f2f0ef46334f958a121b0c3984f9385fe3e46323875e9f1f0e4c64e4f8d808611d27c5cf830b713e260d185b89f0f18a426286249f0b08dc1a34f8382fa02b40724f818df62a9a7bfcef715cd3df620684f308cd3dee36d867098d70e746354247848e19fa7bcc04508ed3dde2968ee49eeb161c2334f73936a004400a80131181063e292854e814f063c053814c9ee311545664f6f832a17645734f6d83e60e6c14b8841049d3dae00988909ed32f0c2394f67802623f27b2c8bf0c493d8e052855a9ec3140c31440018046008400081229ebf04340a14f5d88f226fa7adc8471022048a7acc43d0a953d5e21b854a9eab14b42c48ee4883f1fac20f8ae69e773cec7a9c77714793d4621487e09e9f03240934f4d87261e1a7a5ca390df628d27a4c42708e9107e626841f0f793d1e3bb8aba9e8b3bdc6204c11908e20445c788451786032c0218427165a30445f94f438c7e19b27a0c7eb15ce1fbc3e08c4d1dee107a79fc1dd050d2e6e0778b9a9e7b20b41244f3b8eee1dec5698a23072a3b3c5628f3998de37b279bc7db043a011c1254f35872a3c3a799c68115ae246c5664f318b3a3c52797c3b714a93cb6450853e9e57162475f4f2985fe0c0447d4f278126025c12742bb85760b041244f258fd62b9c6268ef70852150a20fc41f0a793ace19982c31d66040a791c4190ce13c8606285409e3f26e44d68d4113913c7622a89529e37109c32b4f19929e1b6c37289570dea256a78bc4270a853c5634387689e27161424e4f118e661cc41708ea09e1f032c72b8f0d97c60c3a785c64704f61ada784c3951e0f06cc1fb4f05873a3c0e066830e9e030054008803c9dff18fc36f86709dfb010c23c4efb8d96142c3984de583ee195a5e7c7870f062f3c2da4c098f0e1e0c15885271baa30246f286db0dd601cc0bf81850b72154477cc4f51bb937963c387830562149c6ea8c091bca06140398b4b0b7202b47434de58562149c6ea854d0aa2164426c844300e6101c6f24ef78b92171c3df4ef59026236a5cecb9d12e93bce5bc8310970f032c5c38c408a0f171c28348e78d7e32c2367c6cf00be239a778c57b0ed13bbe4eb89970fc13bb60fb8d2a9dd71a3456b4ee998fe25c4503835b14a934ae5ec8be10ca634ac1884ee78a4a15f4772c10d0add3b8e110821d15d13b862be854a8a0f141c3114edf8cde19ac15782109dbb04341a4439b87363b6e0f9830c9db30bac63f4ed785d61cda76acacf0a1a29e2769cbcd0a793b4645f86229d9f1b6c3c14ecd85d60fd2765c3cd06653b266758a509d8f29fc1758cb08927164c2494ec58d8a1efa761c75b06913b062ca8ebf86b61db275ec0ef06913aee04c80950c5127364e680150022004c43a491b85d6246a004c42d001221fa75cc35b0ed53ade3bb8eb58efa2aba759c8050fdd3ac62e384290a7925d61ca89749d5f1ddc756c77514b93aae7558ead1546179454a4ead8baa176c5494eab95762a842e88aae9d5309dc35c4ea78c12182c00a4ea589de13e424d4ea39d1a10442b84df7850a37da750c50b0a0a1f8274fc0f90abd3a760d181649d37010c1274e99887e19c274bc2d305ae079a36bc2850dae1ada74ac08d09ea3a4e35e8947050d3a4627c84f5082d3a3e04180870c1d3a3601f803b0ae13a2e27785209d1313e42364e878346058a742c08100fa1852741ccb713a93a0632788ac8ea700b43a94e7f8a1a010c23b4e7d89fa184c73dc0890e4539e627e87231cef022430a4e75805a00ac1944e738c8e184617c875e8c1b1844045860c9ce3021c04186149cdf1d0c3a286b49cdb14a4735c6450ebd39a60d381169ccf)))) (q (q (ReplayFast.packedGroup 6 0x2242847c00f001a002c1ac836312660c1c45a907b12c617946bb508d8eea258a845c77d126d0ce63ad802f001e0034035800b005a3f0433786870d121a0436d893b1162224400e895708aa1bcc6b285cf0bca258c3cf83b50672309c4995089828e050c0cc81c4a10f1dd443a5085986e254a841c42721033b4c68a4faf805e00a403584991f5e127283fc1bb1136310283eccfd12a541ee3d2879f15fa0b641da86f10eb601a4017800f001a01ac005802d05fa0f6c1ba8933011e1e1438a871911621bbc33786870d1224ec4488455184d41e62e7879ea0ef003c006800b0d1e1a344488d0b127541d621484211605418617588909bc741844b1800f001a002c83a8de3118141d617b90729bc741844b1894312961d746ea893f20ea24cc2ed8d77124e019c0158029001e0034005877510ea41dc83c813f02821d943c187870d7e0e4c6f150798eba398408c819f0b6941de3ae81c5032e418c2da5075a0c2258c17e90738eee24da838cd67116141be27a85b8a0c301a403387a50f0e418417a906d85fa0eca830c7a50f0e0e4c3c186bf1286252c3ae8dd5127e019c007800d001624cc83789a105ee0dd4460879f1cc2418c6f188b501f206ec675906d115d378e3ad802b0052003c006800b028204fc3b3859d06c61d4c49d8891129e07dc2138de29343019c007800d0016268418b90611b6e22d2837c7a50f0e1d74007800d0016173c2e88afd0f3e21d41ba82d90b6a06841f0506d801e0034005881310aa048419980cb076e24bc835c2f710ed41a62e787a5001e003400586010bee1954305860910ea252c0478fe5127e16f43c387830726003c006800b003a01a4014806b005a06ec31288c30fa60fdc1fd83b505ba0bac3ce892b05ae1c6c13186890ddd3f963ae857b1be136de3d289a1126e24cc007800d001626243b68393076e36dc2e79069120a17dc7f2894aa0d303e41998853103a33aa7f2c1bb0b9e003c006800b0c0215ec2c2865510ea24fc49d801d0b7a345478ecfe507ed36de49989a1131224dc1db83930f4a1db43ae800f001a002c57e879f05b23c741f0894b011606946db89050b0a419e23385749b6f06ec07c8db69e3b16042cb8943127603e41998853103a3c7463e462f8392070c317906583361e7a830c7a50eda00ac014800b169e41842c48e61027e418e0ce81c4a0c32bf43cf82d907c206940cd813e962315dc588505f83f2194236fc6df0dba01ca82ec36120b70384193505987260caa5e0cbc10ab9415e22a80430cfa222e4458476a0ab088c07c8455008631f445588af1766204c42a824d024a0fbc19b50538d1a1272828c40f09da11b2827c45908b62ba2826c3af076201ca825c77915a541266048787208f1e0c1d583ad09b201ca822c3b50715410e2de8c40a0832dfc2a0503f82b216e2450c0cb1142150281ec519093540ee202846ca073146431e5037854a0e3a81ac33316632cc4426503387160a8c1c8503196b219e215ec1970c69074615e81d104dd40be6a3838f05a23912816c20d0cd93d763ac8f5d0c9d40ae37a864f2053334c813cbd911dd4096199901107821faa277c7830f0e0ac4277807309ae408e319863d033a070a277c183030a13ba810c35516ca0d1c05583d5022d407e1eb838895cb0e04572501d8702297a80dc9d10026004447f4b0183e22c0280cc5550cfa08641a3834b07be045a80bc355068d065601b87bf032940564688732a027067c08a419589ca0654573501186660afc19a500f81820c3a806c68b00961262749c75b1d25402e0098015007540262288558a00f00ac0178552a00b15c427c8c0ca00713ec6064f5d8832152a7adc09901263d725bac55115150a463d98786839f073c14882708047008c01087d116ea3d6c4925001902622ba053c815014d3ffe17183f489df1ec42a9863d0c6e13bc26a8769090e14727fec1831ff70ac41d94ff988f610142214ff7819630d27fac1f71ab13c562cb8f149fe7140431d4ff19b0e1cc27dec0991f793fbe04e80a10c712ebe3758bae9e4f3c9c0fb89d29fdb108c2394feb8c7e1b6c016802f0ce13fa6015802f0aa624fa7f3c09d014218f27dbc037006615727ccc5ed0c6d379621486cb1bc9170e2e1853c9f0b25d45524f6d85fe3e1279dc43d0cd501460288f529e6706ec1fc4ee98d9a1cca704c21d0cf125c6203861d89a2110a1cdcf830aa101463bb8a2313ce269c4b08abb1e763f6c3d78ad7072a0bac7048051158a07dc4ba884517c2361c5d98865049e09244b88c7f07f63ba41fa8041057e295450381ad0372187c7db873915421b2c36687bf1edd014655d8e0914461ebc56b82eb072a279c4d3896100a2211441f884717c2361c6098b8f10ca25c463f83fb1dd20fd452a8a07035a06e40c6861d07723f1c4d28a7f1f6e32c47558aa10bb23dbc3f7880507362a44597853d0202108c2ae87bf08e23db21cdc5cf06de3e642ca8b9901aa037c0a2819f02c501465118395061a07ac0f4830f017e0e6c55d8e090f5e2b5c7cc8a911e0a30cc0628a0700a2219c4438fe70ef62b4c36d863f0cda1d8c799868714aa2694086858902853f9e55d8aa10ef62b4c36d863f0cda19c4343841914fe360c5664f6988aa11ca028ca2305d6279c4d3896107f60fd4028818d0c3a187c1dc859d0b1229fc55085d91ede) (q (ReplayFast.packedGroup 6 0x42c6293855090bb1f1c42e444d889a2ba27f4c00b001e0034481858f1fd142be2928df0a15b003c006800b120616347f4440188021282855cc37116142a622d86769e1303fc2ad4d7189e6023a600c3bb1e1113160658d7082f31c04600417187f205c41fa41758f521e6a0b9c4c3098a14f20b7c17507ee05cc0b7853e82eb05e40ba853ea14b161c2b7437b86f60a1a849c2e305861cca834c5f10f3d26864d08890a0cb07e41cf830ca0630b0414d87e09fcb24041de82fd10ed3bce6ea89029d670f0c1984d6186ea0eca650c1b70c552e6e19889a18446254a19cc00f001a002c19c88fc931317ec5a14785a0c641940e247538e2e1c5404743398f0a24bc17a833913120bdc4d0907312c50ce63c2892f05ea24cc17b893706723f9449f875b001e0034005836106be22d444883b7173616142c087671276252c3a9894f084e328400e82eb0a1a3ccc77e8b7110d5328619c8b9b0b0a24ec7f2893f0eb61d9c3a9894f084e003c006800b0f0a24bc1af889106c222d4021876505ea24cc17b8937076e35844a94b9b8f0a24bc17a893305ee24dc1db800f001a002c1af889106c222d419c8fe5127e2e6c3b18ca112b63744340893b129e22c402184271ac3088c198884d10a22f645d98bc30fda193c12684790cf21afc16e85011ac132864a98785125e003c006800b06be22445cd876305ea24cc17b8937076e0d8445a833904460cc442887ed17ee19e44b186f120d21e6a5cdc7690f620ce47f2893f0eb61d4c4a787690f0a24bc17a893305ee24dc1db800f001a002c1af889106c222d43d7894b001e0034005801d1f5e0bac49d8f330a1a010c2138867110e11e23c2c3390f0a1ebc3d88b9b124e162474087631f5e328449d4e8180ce00ac01481470286042c0e24ca186723f9449f800b001a003c3c287b112961ebc00e850d08de2e6c49385890f4a258c2aa875b124224643a9876f129e0d8c1ad889112660bac1e18ca1018a312446288cf17b22bfc3e988ef06660fe439b818b0e023aca650c1f71de6424a5cdc78506723f9449f875b19422e6c2c2876112761d4c213894e9737002c006800f0f0a1ec43d78b9b11d23ebc19c8fe5127e032c005800d001e1e143d287af003a1ec418486870d26253c44888b103ee0bac1888051108a21dc5d982fd0492088c4994b9b9942002c006800f0f0a1ec44a583391fca24fc0dd80cb0f4a258c3d7801d0eb601ac01684270a1a253c5cd8fc111ee1afc78c87309943002c006800f0f0a1ec44a583391fca24fc0dd80cb0f4a258c3d7801d0eb600bc035802d1d0224ec2868ca1129e3f0433786bf1e321d843988b9b11ed328619c8fe5127e002c006800f0f0a1ebc3d880cb1d0224ec4a58ca10eca1d847f88891182307dc60883109fe301a4014802d04ca09a416482f099430ce47f2893f0016003400787850f62252c06581bb0f5e0074740893b0a1a2e6c4668847061e0e4c6504b9b8eba204445f8121173618a2740c00f001a002c2c28faf0d0e1a4c4a7889116f707dc5bd4785867240c43b485811296003c005800d0b1222d43b58fe5127e1d6c3a9894f0b0a032c49d90a5212624ac1848359060e24cc3c2801d1fe21bc43c3839306ea3c3c3ce83c312c51e16818876b06723f9449f875b0ea6253c3b48585001e002c0068589116a032c49d8427214a424c4958359126616044a5865512c60f0c78783930f0a1afc7404ff18a1a1e0c3c386bf1fe140c6007800d001640c44a7868911221a0400e833911621d6c016806b1fca3f0436d89570de61afc184806900ce405448082fd21370ecc3c3501585d6088c80a86789fe30e4c1878ff1108941b6007800d00161a3c67b8890a06341b449d83391fca24fc213800b001a003c84d895b0caa378c347896307260e5445888910f0a21dc0fb86d505fa194c4ab8933118a1c141119030a13741b449d83391fca24fc213800b001a003c84d90a1116a032c85290a798de193a852c8cf172e428e7a6830ea143162484fc3630ed9426e393906d0c961a62836c00b001a003c19c85850d0e1a4c346876d129e2244458801d03ee426c4678d270d7e1e141c9906d061a24cc4228223176642761758248a1370ce47f2893f106a2e5c18880cb124e0d6c49982eb2133088c12450979de6195a84ac89d0a7d3d7e01580291ebd424e624893aa0f7361c65850778c721d8431a4de38d0241dc4a74db788aa326a19ccde312861d74007800d00161ec46ea87830f0e24fc1c983390ed61db42cd8597116a24ec6db890105ea2304065800f001a002c450830f084e21144a787ed0d021b6c458801d1cbe255a6dbc787065e41ec49782f7126e36dc847c77712c541ee19783930eba375449f800f001a002c1848ce1060e173c5a4907b10ea17944b143399bc61ec43c383930f061afc3ae8dd5127e250c007800d00160c5c460906d1266423c2e7909310ea0ce44a78ce1124e0d8c6f68890a127423c2e78de30f621e1c005800d062e41b4183837d12661d7400788c112860e4c3c186bf00d617c42dc85ef12c612ec1e186d50db600744a7909112560d8c6bb88b4a12307dc17587cb10ce0fd2847c00b001a378c3d88787062e41b4183800f211e2d2443a506d862e01a4033906ca11f0034005800f1bc61ec43c3831711820e4c3ae8dd512860ce44a7908f1e72) (ReplayFast.packedGroup 6 0x4fc04682cb21a61d941b3c7cf06ce24ea3e7c195124e003c006800b0b3a23f21b3c631032a249c035846f0a360d9c495836321a50d9e499878512c60f0c6f189430612003c006800b04820d9c3b387551162007422a82230df61f3a3c2cde3128618c44a58195124e00ac014800f001a002c7f4887721a61e14875885110a6361c40e90ab07b604640a0813f0b3a0d8c3b2893b112243b43cd85cf210943b6007800d00161bc43a9801d21770bac7da50aba15618c4005800f001a3fa443b90d30f0a0654493802b005243b40a090bb027d43b60058de31cc2435a85dc7650f3a42ec3cf50aba1d6214c40e86310016003c00690d30f0a378c4a18195124e00ac0148119028204fc2ce876512761e7c2e790aaa1d718c4005800f001a434c3c2802b032a249c01490eb027e05042ce8363112224ec3b289331bc6250c83883b5173541c6007800d00161e743cf86f10b9e41c285dc33900d2003404481a321760e42875d0d30016378c08c8e61034a2c623c2c0670f4a1e12870c9330c6206544938067005600a419980ef21c2050276dc39f1db543a61ec8388a1cf0e7c186829307e943961cf829906191fa606287e8a1c70e4c1c550e1835a07140cd90df832e4182857c59511f93fa6184806900ce0dbc1d990ae9bc70654493800f001a002c7f48de29d0339441444de3832a249c3188de30216019c01580290282418c0cd8e8112c6435e3cf800f001a002c866c7a511f941864998339001e003400583f718ca0e4c8664e81832a249c3188de30216002c007800d00ce00a4015814120c6435c2b7418f8afa063a6f1c195124e003c006800b1bc641844814de39266378c4b183c30c62019c0e28195124e0ce40158029001e003400587750ee621d447a852d21a616243fa8e810282253c1b180ef1162224419981f7109a2c4c5ec86fb16a2256c47487af1ba1432614183909bc7378c1c990af9642257a843cfdd008941862be90ae9bc718c403381c5001e00340058de3219223f26f1c631032a249c499802b0052003c006800b1bc60ccc07781411fd3162447e4de3801e0034005884f10ce0fd447e800f001a002c2c486551d0200741b190608c63002c007800d0c6224146f189631fd217b48434fe98016003c0068fe921bb1ec447e50db88962fec4584fe99266378c4b183c3032a249c005800f001a18c448285831fd203bc19988510fda436c2b6844b116223f4007800d00161db41b18c9b1121436e6f189630016003c0068631120a435e2969086a18f0b3c35b4fe99bc6258c0ca89270016003c0068631120a160c5ee90869e330b641f44de3832a249c005800f001a18c448289330bee1ea486388fd001e00340058b4f06c6435c4484631832a249c499800f001a002c2aa90d30b36432c1b188911e32258c3d690c721ae065449390d3001e002c2aa859b21960d8c78c89630f5a1da47f4893f067200bc01580290be2398429b81410ebe18c474490bf0f0612546f186590d31431e499833900ce003c006800b076a0edc3cf879d10ee17ec2fe85f1218d436614183d90721435e3d6879b0de22c4c4a94f19a1a624cc1e1800f001a002c0ca89270aaa166c865836311222e6c3d887830d7e42fc007800d001621344288be11b0e0c340fb894f1e321b94669801ca1ab0a241c750d3801e003400588fc9e070e8478150098bd24022868c1ad028131961db8c64a19f1ea43c350cd871621da7f4c195124e14e47f450cb805600a40058143028e43160cc8118832b002c007800d032a23f2641cb7f18812fbe2e88cea883f17647b041958016003c0068195120a107c2c2893b2192320c4a590c3127e032c0dd8f0f07261e1c007800d00161ebc3b08765003a3fc444882eb17e60fe4408886a883f24cc641894b0016003c0068195120a430c49f90c921963c3c1d0839f0f4a258c3d7801d019606ec86280ef01ea03c45f7841f0c4a173c2ea856f0a5a21d220fc9331242246400f88bb116e230c44e8843109e24743e98311066205e41fc81cd05c6107a5f7c9211232003c006801f001616f477b88750a5a15c42b784f90b9e180c04782b51d422b9c3148bef02f1432e005800f001a065448290c91906252c861893f1e9a3c3a864c9330672019c007800d00160ed41db83c310ee258c3d2879d0f3e1804304860b218f3a7404782d307214316641894b0016003c0068195120a430c49f80cb037624cc090880b10122f8457f830f06660e4c1e18b2112c5430e2bd90ae832b320c4a58933067201a4033800f001a002c2aa80f9032a240c85988750ba235dc2ad8963115e1e9442a8333076a0edc3cf879d10ee13f474e860f0722022485dc2890d4a1e0a0cac93301f206ec490801f01960484405880916fe2f8457f8c1318820c3c19990110ab615742e385c9073e0652641c933001e003400590bb128603e43d890ad019642fc670830f1906173c42388e91022165c09081ad0c6d320e06588a1061e20fc4238c131022320a85dc581215e24fc065811b061242fc18790bb129e1ec4860c76d0ed21a241b250bf872642f63d88786a1771604857893f01960c244238b8f02361ec43b6876906ca1a4c61a893a8aff1a342bf4c118196304285cc12318b60cd285bc33515fe22da1e7c3cf01ea0cca2bfc02f005214642bf849ca16b421c859c02f0056))) (q (q (ReplayFast.packedGroup 6 0x1e8a035c1c30c7500b6017802d12be01ac4ad86e5109101ae007800b001a22c47f58957005e00b439386f300d619cc35f8df11fe22c126f8c02d005e01ac33986bf1fd6255c007800b001a257c45886f3032a0d64582c89105d62c14399406b92be3fac4ab800f0016003445886f30d122244035876305d62c14637873280d700344af806b0d122f6c343893b001e002c4488feb12ae22c4379819506720d2c0d28df1129614341758b050e6d3ebe6cf855c9be31ec43b685810b36045a582c00d0016003c4af9009118201ac1da819511f21f4c7d8887707ae2c125edc2d5047101ae3938feb12ae257c0ca802f001e0034005802d11621bcc03586730cde1afc3ac8bdb1be20d647f84df18432003c005800d11621bcc448823905d60b5c39988f11a1a32ac57c896297b71c9c006800b001e4024460819506720d1c1a7835b06b203bc45a889105d61ccc478880d20b21da46f887b1127e3ebc0658bdaa0b3003c006800b20b2010c47485970b22252c49f90618376032c09050598246049406581bb1b0b42b44a5406b9fd6255c007800b001a22c4379872712be40244608195067201ac3448687112224ec175905904720d1c1a7876706b61d8c45a804320c2022c0d38113033214746c2894312961154286888b1a754186007800b001a22d40778067022e070c861893f0196048c4078d870e6e14048305059801a002c007900911820bac49d86f30e4e065419c806700d60234044851d20b20d1c1a7876706b61d8c07788b5022e070c02190c3127e032c091880f1b0e1cdc830c50d0c7a252a82cc00d0016003c175819504320b5c830905906b622d4021824d10562d64655879d12c541660ca833920b20d22830c6f30f621e944a589630a1a32ac4688736a0b303bc3b69059128611545e05059801a002c00790091182065479590c30b0222d449f894b0086032c0dd824d17e620444195009832a0ce4015802d06aa0ca27f4c5ab09713dee10c834e9bc70e4c0ca83b507ba0f7c1fb808f037626244a54c4b84720d3a5cdc19506720d1c1a7810d06d92c164b1800f001a002c3b98feb11e92096412822c92670afc49949a1839a0c32499c2b707e91d4e31f8f7a8e5f24bc19c802b005a41620cac00f001a002c0ca88fc8c6318ac19bc72f07f506560ca892f1266003c006800b066e0edc226887686cf3d944354337801e00340058753003a06544978339005600b41948361116a0d7c448832b07260d9c19b8905218616042c2893f129624ec0dd80430a1a0fdc433886b101a221c45f81270c6211e23a9c75312c606544978339005600b419583a920e51d4e1b38339005600b40ca892f06521d944998069001e003400589a1076a0edc43b879d1bfe1e7c3a9870f0512068c1c849a1801e002c00683370caa241219bc00f001600344588195125e0ce4015802d06520d8445a835f11220d9c49983371296165c82a893a866f003c005800d116224cc0ca892f067200ac016832906be22441118361116a03e419b884f10ce0cac1c98e568f0b06b4625444d867200ac0168cb886cf06544978933067200ac007800d001600b41b383b7197221da1b3c195125e0ce4015800f001a002c0168367109a21444278bd916fe1fb4433895f06520cac1af83610726224445a83f707ea0b7c17582e5035e06ec0da895b129611343da88b11342253c33e8b050f0a240a582c9211232007c33e867909ce2b9c3df84290c9e133429e49a18d021da23c2c00f0016003445890c3128611543b4868d11d10d9e007800d001623f44998331032a0d9c49746318a7618aa226c195125e24cc1b3c3390056003c006800b005a0ca41af89a0832b24cc3c28963078611341b3819512261f4c8704195889a06544938029005624cc6f189430f0a258c1e18367066603bc0a081ad18e6432c318894b0bb6248448c800f001a007c00587910eea0b0c870887510ce21ac8598843182e22fc49f895f09be18941b18ae711221f3e76d8ef686cf11341b38de3128618c44a5878512c6176c49983c3032a249c033802b0052214c427881d10ce156c0778b9b028111366f189430c62252c3c289630bb624cc1e18195124e248448c802b0052007c3e7895f0b2a167449f893b089a2134429884f16fe2f8440e88bf10ce24340b7855b2012141c873879101de03fc3df813f15ce06b4582444d926618c40ca89270f9e1e144b183670786019c0158029066603bc09f81ad038a065c22689130fa64182226c63100ce1f3c0158195124e00a44998de312861e144b183c3066603bc09f81c5032e06b407e833118e6252c4af859d12760d9c2ed833912422464007800d003e002c3bb879110ee0b0c1c590610726219c4218c17061a40242ac81cd08992e6e0d690df03891f3e8698de3128618c44a5878512c6176c49983c3032a249c007800d001616741b1893b11222e6c429881d21090d9e7f4819b032a249c014802b034a04fc0448069001e0034005836705de0d8c47e43679fd2066c0ca8927005200ac0d28141027e062404586311bc6250c499878512c60f0c4a585db12422464007800d003e002c3e7893b21a616541b18765127e22441b386f10f2224344888843109e305c45f8edb1e060cc48048507043e1f827f4c6311bc61e140ca892700ce00ac014800b038a04641f48f190282) (ReplayFast.packedGroup 6 0xb96007800d001600ac0ca8dd5127e24ec035c00f001a002c0158195126e01aa0bcc2e503ea0922035c00f0016003445a806912862244015802d129e23041b680cb1c42221404788e90b2e01aa047c455084e3e32035c00f001a002c44888c1116a032c71088ef110a00ac1b680691286023c00e82eb00ce140439b86f10df6258c2f88afc80cf019c0178029001e127424a876308da3a24045806a811f00bc014817920a501a60158195173614b470f896300d2252c2f68957011e1134397408f801e002c00688b5112223041b690c30b0224fc2b7856d019603bc2258e211016234c0918bfb0086256c2bf88e880d3387c4b1872f173614b40ca800f001a002c448802b005e00a404786fb12b61134460895f06b6430c45a893f0376032c710880b117201a45f988e90b0a15bc7209052811f1cbc226872f17360ce42ff808f001e0034005802b032a3d7c49dc35b11f90ce63978b9b0a5a0654016894f001e0034005889100560ce4047833f0aea118c49d895f06aa0d6c86188c1116a304449f43398e5e0654006802b06723dd40468239069e04347bb4f758e5e2e6c0158f751eef11347af4f758a5a0654007810d1eee3dd42ba4f5f801a002c00788c1032a224419c88b506da430c49f80cb1c42202c46980691deb3dec33c4e21805a253c5c9c1f71725387e5cd872f032a0f5c30090d68e5f003c006800b005606544488b9b0e5e24bc49bc35511f91cbe49b802d129e25d44af800f0016003439790c3127e342c4748585005621143f6908f0a5a0654300856d0ade112c19f8e210ced1cbe1ca872e9737003c006800b10ea2e6c8454c4b876a1e7a5cdc00b001e003443a819517360f5c8464b9b8016019c62581651c3e2e6c226892e9737003c006800b112200b44a78b9b16f2349a70fc00b00ce312c0b2800f001a21d401581950d7e11344608b9b108e2e3c4af835b218622d449f80cb0a7e16f43c187b112952e6e007800d00162244015802d129e065419c830903ee2e6c1ad90c3116a24fc06590e306292e6e19c800d1736387c11c4c4b832a0ce400680890226312a73ac113069d378e16b879c925708e416b90c6924f1074329408f832a0f541e9808e82f300b44a785010a3224ec2138f6880d30654007800d001603bc0869061116900ae007800d001623f4016894f1bc624fc0ca8339001e00340058e75118200ac4a587b10eda1dac2cd85970b0222d449d89430196109c2a08899113e2d6459b906d003a22c422a901917f6258a015c6190056258c0bc89271ebe3bd42ce8943127639d403480670f4a426c3d2819507ae41c20bcc02b12c61864006800b001e39d446081951bc624fc19c811b025e0d243d281790eda1e7c2b2859e82f31db42c28e690f3d04be0ca83b507ae3cd449b402b801a002c0078e75118206546f1893f067205e43b6876b005622d4097834906960ed410c892b11d21a4c5ed492b8016003c00681bb01963fc45f9892b0d1e22c400e8bf711b61f4c6b84ff1901a219c6b8cf4d1cad04be0dd80cb005a253c007800d001603bc090880b10122f646098e01120a161449d8427214d00ae005800d001e05e43b5876d0c3239d4460802d129e378c49f8921123200ac014801f1ebe16740978943127604fc2ed842701de41f470085c70b92229c4558c1717b2361c45d906d0f06007435f850d19621cc431482e905c61c040d987e082f3002c006800f0c3239d4460802d129e378c49f802b00521ebc6b8894302f2249c77a859d025e1d8449d813f1fe203bc4488e01114e2f646244ef580ce00ac014908882f335c44a185db1bc624fc007800d00161ebc00e8e751182032c0dd907f0b9205e43148ef5024240047004ef5801e002c0068e751182065419c80ef01ee0d241a583b5043241cc4338d0d1de941ce0dd8919003e395c1fc839f05c63eea0bccde3127e35c44a185db001a002c0078e75118200b44a7907f0b9206ec06587af003a065419c89211232007c45d88b711862274406891d0fa6048407780f706920ed472b83f902f20e7c1718f249ae3003c006800b0f5e007473a88c1032a378c49f83391ebe22d406581bb1ae222ec4068d0d024203bc1a582191deb2fdc4a94d71801e002c0068f5f116a06ec6f1893f1cea230406587af003a00b44a7802f00523bd46b886290a0214344748585093a1254349844b112222c40fb8bfb1726234a6b8c339032a002c006800f1bc624fc2de88750a5a3d7c45a81bb1cea230406587af0b9e186c2da85b320e6203c43481211f2e03bc43b83490aea057c1e98d70a0e7003c005800d1ebe22d400e802d129e2f0c3f690730b0a1d8449d8ff1084e3bf44485073801e003400590db0ad93bd60178029001e003400586250c56173c2ea85010a1a21d4474852d0b0a12542b7844b01de22c40908ef517f5378e007800d0016378c85a89629fd703bc8394de3801e002c00690d31fd622d48618943215a252c0dd87a521661db43b588750b22174449d908510ce22ec314850d0f061e1c4ad8de30e761e72842cc17210942b62c687ad0ed942ae1e283c70fc141ce1da8348a0b31e9c3cf50098ba2156a097c1950672019c09781c503360d227f5c595200d3d7e0ca85891ebd39d619c8e749be31c6430287a297bb1bec4584b058f461d0c3cf4957821a160c5ee484987ae)) (q (ReplayFast.packedGroup 6 0x406601380250cad402e06d80e302c9401e293906f17313fc60668f771fd32f3429f4fe5816e39a27c6c9ad0026005400888b49ef7142c2e387849eef06e42e486249eeb1d741a3834b034a045a7afc49d20a212627a2c18501c93c063798a369de71e7c734834e996b282451a8a251472246c51340b184321a244ea89d90d26270434789e10ece32d43b0868f00c6019434486ef0f0e09444ea869313821d9c03f808115fa1e740588537047e006c0ef864703ba1af47f4875e8a6f018c03083d7076502c635f807f00fa018c1d48d9704660bd41438329017e02c4322887301b630fc4e240b18d7a1d7c20980b10a8e16ac2b08536996b1afc378867911a634345ec88f10c9e109c4e290ad19693a8e04f809b04c61d9c12f4e8f85d21f82746c3ff0ab139c63c5839307f5002e00590489c83002c8234e218016413270fc00b20152ebe0058bae8dbf002c36f44ef801613ba5e7c00b179d37de0058f008daf002c36b4bd7801637da042c00b01092cae0058e708107002c041403b801600ea043c00b010d00f6005803c9653002c746403f801600fa592c00b1d45232e00588ca8dd3002c374479980161e62577c00b165101ce005807292c7002c592495380162bba4a7c00b16551d26048891f0c2f032c0dd802f024e3d143ec80488a93185c2a4859111f91526458861711d215243c388fd12b616542c687af0f4a241445a88ff003a23ec22a850d0376176c5fd8bd70c5115263ae894f0a921d142a88617030a0c6c85780e48e8b13642214617801615244a7875d007e00e4439854d0a96136422187450dd22bbc4b187870c2e126c47e800b010600ec01c87a50f621d8c0e288fb028a1ddc83580e48e8b002c4a7875d0a9613642a484430832153445686bf007e00e406f8185116a1e1c30b849b0e8a007432788cf0fa623f43d287b10d2623ec47f889105d6254c79946178016253c043874921ba147a2a4c00b129e1d7404388730dca1b6c5d786eb003a23d425d88fd12b63ea448288e90a3a15242a68617030216cc31a887511fe22c42e88dd58de6359a2a4c00b0eba23f47d488e912b624144a786db11ea1b9400e8873175e1bb401e80850072163447f850d0a92154420c88b11b0b115463d8d3a8a931d6c2a480e3030a1e1c3b2876105e2099c76f46178016021c4a786db0dd612ec4398baf0eba020c746854d02fa06142dc87871d1e1ea430b4bad89a612ea5cdc59301c92e365ec864e92c70ac43ae86ef197e10e42a585510b260c6c072495b80161d744b1494f8f06256c43a88fd0f4a253a580c4d109710dee151837a92bf0aa4178495b80161e0c3c5895f003a020c4ad85cf16021cfc31688fb1f962f744a98b8d175a1e42580c00b01061e2c4ad878312be43345804b8d872602fc18d830f11812c06005875d0106021c3db861512c715ec746495f8f061ebc47e495b8eba16d45a4895782fe058a4a9c3c31fc9253e3ba88fa92970a84143492f91fa002c4398aef07622c8449749438efa21da49dc32706560d7c109492f801600ec01e8b65120221cc57783b10daa1b8437186db0d7e020c04288fb07d20f0c49d8943064e05f45e3892e9287002c1d8801d007e00e4043836106be22d4448821305d60cac07184470f0e1ec43b288ff0a3e125479988e920f621a249fc5db1aed24ee47d82f7125d24de349859e925f1ddc43b49218ee623d248cc5eb078e1e423c2c5db0c451cfe3d487828e5f10a42108b008aaf0b9419c82bb0aad179e2ae84e50ab5155e7718ae704920a5c3df42bb84420aec33c451981ee156c0c68120889b156c3c2812086731944172c1f503da2c0a0cac1f7062104be0f88310811f03e4090406b8b2e1da2034cbdb0691019e065800c8017002c4a9402b8f4e1e7200fc19f022d003e39f8638801b109c5c68c488017002c007800d032a00ac00f835911f900be1cf81f9062900b622a80298ba2156200fd0d300d63614005800f001a019c03589030a4e21d4016894f112200ac0ca90d306aa23040fb835b116a01a44a18921123200bc014801f0376174404785e32012156461b80f301ee112c22c88e91dc60ce42c888bb093220bc346824905d60072047c00b001e00340358903032a00ac869835511822244016894f114e2f6469386bf200e1d943c1406b801e002c00681950056434c1ad88b506aa23040338069128600b44a788910a72032c29b8e2100d6202c44288a71172234c4a5808f037623a409083390aae173c2ed867712c61bc409787a280cf003c006800b11fa01a44a182e500ce252c007800d00162244015819506aa0d6c46088b5019606ec710880b114e22e45f988e90672176c4b1812f0f4a41e219cc02b005e00a42ac86290896140424a8767092d0b96005800f001a3bca033c00f001a002c17288751de600b44a7800f001a002c448802b032a0ce403388cf172e257c1aa835b118222d40fb80cb217e0c5219cc02b032a003c006800b105a257c1aa835b118222d40658e2080cf00b44a7800f001a002c448806703ee24bc226908a80cf003c005800d067222d4016894f00d2250c448802b032a248448c801f0ca62d4421088e912be0d542cb88c100ce032c28085191c42007445388d311de0bac5b6857f04921cdc771867501e615722bfc0f70bce156a19cc00f001a002c015893b0329) (ReplayFast.packedGroup 6 0x36c7b980ad13b216444e0857b139211542c689d121be1d643538d190b7223144e68c1300511d46050809f126d1a863dd89e10c9621b4050809b00ca438c35089c10b0a1a343ef46a18f76278443686a1189e27244ee87bb13c2195462346a18f762784350886d0ec2028404f8c890f762784350886d0ec21cec3c14725814202742c086391c7a2722350c9d90f76278443680a1013e1c944e48c4f08aa1d44378870f0d4235944f487570bb61ed44e847518142027c3a847258f762784050809f0e4a31a43a8c6d50ea131a63dd89e10142027c35089378f5e1d5a392c7bb13c2028404f807f01021ebc32a87248fbf323420884968f7727643ef87bb136a1c9c325886d0eb61d6404e809b00fe01f4031808100ca31a43c187870d7e1bbc35386a10752191c322892f1ab227a457e879d0b9e0f847f783550c1e1dac2dc80b3015a04fc0348c3d126d35663dd89b518d21e1c1d48db098d31f7c4e489d90c9621b4050809b00ca1d843d887a513a227a468485db217e24346868bfb1062112c4e0859121c6125a3efc9d910da16144e0858113a214342bd89c50b1226b43dd89b51ab2233445f87df21e243bc37886fb18d227a26acc86d190a1eec4da864f0fbf1afc3c1878b0f4a0ea46d889e88f77192c436809f0136018c18487bb1ab2191c3ef8215190a193c32986bf03ee26c43c187650ec209a26acc9dd0f7235623efc9c913b21eec184864b00ca19143ef89c121be115468c806300c21e0c3c587b10f4a27444f483b31a122fec2ed8d0f1ab5346632380630612192c10a886d0eb201fc03e80810d7e1a9c3278d27084e26c44e28ea30b2a154411f8f83195e16e40588c359ac627323efc64b10da164464686930ec226c46378d268f77192c43689650122247c03288cd119e2e3c5cb8c35187a27143dd89c10b0a16742cb89c9135a274462080cb0b9215043ef86470c8a21cc64680a30ec21cbc3c38cf987260c523ddc06510da192c61a8c3d138a23345b8842719f226b42c4859b1392274428687bb08e533e6032886d0c9630d461e89c5084e23345c78c5e987b1d642c890df0aa130d64668b71171e23145ac83090c9621b403180611d06191c4ec8215187a270461a857b0b2a16344e489ad13a21154286867d08ee08640218ea3136130d60308309187a270405f8c35138930f62ce859101d921b6032875910da27142a5840b1a32110c4ea90f313c2153420c8cf90142026c03f807d0102276487a864710e6036c7b987a513d230f485f890d119234343298bfb03ee364a87accf91b7736ec4ee4d938896364a879c7af19f1363e309856e90db33e443687af13c121b668c89d519f221b46c789c113b243c687887b113a143c687786fb21e1363e03285391a32438c67c8d8f21e31e944f44d8f987a363c3f6890f217d438e20584469b1f028404d8d8f092942fe684877313ba1ddc6ad89bc987b1d64050809d00fe01f404080650b9e42fc31a89c913a215b42b785d5187a10444e684bb0b6a191c059887290db34644ea853919f21d6403f807d0102019435f86c113ba1ec43d2878b0c8e19144e889e90726276443984471a1221b45fd87ed121e1ddc4de8d5b0b9e175459d89cc9ab7191c32288730eb61d6403f807d01021e443ba83b5139a05846d785b890db1d642258d5b139215b42b885cf0222041c4dc89ad078606ec4368790987b1d6461e50d382c216e27aec23f04c5346667c87a513d2315e31f8c5699f31da467c86590f0533e686989e90eda1da43ac807f00fa018c040806513aa438c4f08d090f0e1e0c1c986bf0dde191468c8f7321e227142a5854d1eba110c05f88cf0d262e5c67c89b0a1e32754040807f00fa1da43b690e313c21e0c35f90d313d2342403180650dde34647b989d90c8a3f9c4e880a1013614e422390ef13821a4c24a89b10896349c5de8bfaa1df143421390ed8e6243ae813864ea1c7434c4f487830daa315a869c7690eb2019486989e10d021a344ec89d51382437c2a589c5084e1e0c32a86bf0e762724327879b118a173c86150df8816110a68cc9d90e4e0d7c1aa89b10d3226e466988d11a31434e393876d0ed201fc03e806300ca1e1c3c186590dde1a843ce90d306aa365a869c7870eda1e0c031872700ca1da432c86ef0d421e741da89d50d7e0e4c7f389d10eb201fc03e80811ee642444d883630d2626b486d8f0f21a53fbe2c685971fde27144e0845521bd438632a89c91af6313c4ea50df884e156432790dd97b2229a86dc40b0e89435e2f289cca1a7152c4e24fef939217dc7f750cd816e0462865c09d013601f4863c147028a02ac08c50c3982630da85fc5db13a202742e780a10c6942d603f807d010201944e285591ab610642238c2d0a7a10242de85b3139942ce3ba89cca15f03842a6509b893640ec24e4c2f83ee30bc4ba508f8d1e42361ac876a9c2b0ea470a461d95c618726d9ca3f14d636cc532406980d20d2a845c2850d7541ee1948325030a41ea842c2f7064a0e9e1d283a700e541f617c864306520c94336866f030a136483dc2b100e523ae23f88eaa0f30c0c1828900a0e70d7c1b0804ca0e305640c3506f8a4a15ec2a5506d8a6a14cc480506b85ee416a829c17b02c941463c38783075a1ba2425c84b12a541364648652a09326e40098011002a2402823c1a70229))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc46b868d1885321604f809b00fe1a4c6578f5c92f30f3c4f489e50f4a1e0c2b186bf02360f3c4f4807f00fa02047b98d270ca2193c4d881e921ee25e41ac8c8492f3192c04f809b00c201941318ea30d26270421389c51b7225e40724c85937210644ec80a1013601fc0408219047e094c00d8769190a272423680f9092e2f0422a89c0a1ef027c04d876b0eda02c412f45639a7a27440dd83cf13d21e943c1878707261afc393807f00fa0ea44de85631372365c1db879d07ee1bc44338869109e361c59a8cd30e6227244d8850d06be386c4e04563879e27a408d864b0d420bd41aa8be50ebe1dac2b18b6501621a64034859119d3005c87b45638ac633a287bc1d5119543d6298852f10e543ce294842f1d07152c7418550a16b32244e24f618c1e1e6a078c9650122247c07a80f115d123ae0e686508e1b23ac3864dc58d821cca6dcc5530a9a14a42214979803214ac4bc4d0f9a1e1e426abc04303760bac2868629117622f441788871b0e093c77e864d19610f3e6ab83ce9b3b0a5c14e83fa9b23177c7b045578fb2011a1e7c557077a26f41e783b505fa1a846c8875e9a3334644e44d9185fa1e34350807f00fa02043ba8773139a27746a58285072216c435d8db916351d2610b81e68aaf34f44e889d913ca43cc4e485db0f222434488891311922274406882f1086305c68688bf0fa620c433b86790896116c22c8219138234f43c6808100fa18544e489d913a2028404d8557138a37142c889e11b3a125434984191362194c17581f71e6636422abc9c11a7a27442ed83cf0c962594048807f00fa247c04085391c0203bc7bb90b516ca16747b989ad20fe17ac07985c70aae1d22879cd19079d43c617a90169a331a8403f807d01021ddc68c50cb85fa36a285fc1d504250f3e4dc83cf1362355c6cc89d89d1f1b346264d99844619e446d88551d65355e6ab89d89abb352c3af4d578df627846cc87af13c9352e29a853310e53426298875e879f27941e789e10ee6277461cc7af136b1b543c143cf93ca1c9c69e89d10f1a192c350809f013a026c03f80630102352c4e28c39079e26b41b18589028e3f9c5e589c113b21c8c37d90ef0d7e1b044ee86b70f160c8c1d48f3f04bd0f3e61c864b1a9627144dc83c31a7a27444b2809100fe01f448f808103760f3c2e785df0bc217544e68d0910ce22ec1fb83f9052a0b8c5738ef70c56143475089c1074226d2684c52d137234f44e8884f110e3424286842708e6112c6ab85749a13210c406889d1a7a274412089c10e9226d6349858516fa26d21e7cd3d13a206ec1e18d09121a2444489884f117e1f4c7bb862907f2142c28283cf1d1d1cb61e188af182e1f4c45d890d0e5930e64dc8d3d13a227242ed8c391aee26b261cc64b1a9627144e4824113720f0c08d8363219616744e084271aba34f44e885db1871357669e89d10a1a176c4b28091113222dc4768863110605bc3148f7b08f211cc0d9804508a21f5c74787eb0e061cda6a5c9b91a7a274485f89c10a1a352c4e48d5d135a16541b190ca9abb176c1e181bb1a4a22dc3144d4b813e026c03f806300ca41bc292857b1922110c00d84050ae2352c6ae821521af08fc12f50bf93720f0c69e89d10d42028404d80610b222f2c349849b0ede112c1b189ad217e27242928c9101ca02bc3af50bf8bb62cd467f8e9e9fdf0b045734fe7813a026c0308147028a02ac0754e8f92ca024448f8e3d85c63a3a60fc455183e220a6d8cb6507d136b6299875e8bd703dc2f5855a967714d459d4bbf80862efa5ddc4191775364e35085b50ebe0bdc6d64d79860621ca69ecd3d0f6227926b4c3c31669358e25b85b29ab70bac69acd3507e9356617583fa9a7b27943c186bf0142027431c85cf1fce16042cb89c9138235644ec8c3711561fb469e8fef13a934f622a8d7b0db634f44f04317863e0c5c33787c908121d7a6accfe70b1a27142c089c90b3626b42cb89c10f061afc050809d0c72173c3c38d5913aa109c327807f00fa23144668c13171e156c675854101de26e406589b507520f9c5da4d5993d227044e48d7b0db627844ee86f51ad1349657f8b349a130f0c68487909a3326f417e87751b522732350c6a113c9328e19b8628991b0ca405588ca836306c43124c898b7a2732634c41108cd315e35385b298a302cc2da4c3d882211b25aec29707e924de1e189e890db1afc395878b07260fd23efc34f04a60d223ddcfd308d91d5e36a8ca28ea30ed472b472582c20e3a350c75900fa0204032886d0d42275431f86410c86277425d88730e4a27042c285970ea2183c2dc816118a11d4635089d50c7e277432080810eb2019425d807f00fa16cc3bc89cc8e4b1a844ea87511af21d5c4f487250b9e2bf2392c75713d21d444f0872513a2143435089d513b218fc4ee86f310da1e943c186bf0e6223c447b8d0d117e397c31489c9037634923abc6a118ae2752392c6a113aa276431f89dd0ea2278437980650102190425d886d0eb201fc03e858113921c9422a8d650c5a1eb42d990d713d11d463508d7b13a91a86436875b00fe01f404080650c961eec4f089d90d4215ec2c88c3d1392270405f8e8308aa191c322887301b602ac7b987570ea21d9c34789b100d207dc5ae89b88eaf020403f807d0d420194436864b187a3a0c323864510e6) (q (ReplayFast.packedGroup 6 0x2714220831708120ecc3af837d06ea16e43cf89cd0b9e16f48404c4798e2330a332c5450ebd0c7e292875e81e3279435080b113aa03c433582e718e227743378665139201fc04087211996311c35087a515fa1da43c3876b0ac20c7c6e04ccb939202c44ea86a100c601842a3820121ea311c3d2875f0f0e35843ce466593b203c405889d51a7a2744350866b0d7e0b9c63889e113ba091e28686f31a92397a078c0b113aa1a8407889c913ca1a0434489e11362276422a8665199619c41038cdb0ab202c44ea8cdb08aa34f44e8850d00fe01f403180811156305c6098bc30fda22ec23b8e5f048e345402189dd050e26b417b87f51aaa352c85a4cdb9a7a274403f807d0102173c2e889cd1a96364a665cd3d13a2278428686bf18e2277472f8d0d11e2370a332c9e501e2272405889d50d02278434489b113b2332c4f484550d4201fc04086650ce231c44ee87210de62bf42e78d648ccb02c44ea868113c21a244ec84550d4219944918ce716b2397c66d89dc99cf34f44e880b113aa276422a868113c21a244d8808100fe01f4680866500c6084400b89230a1a1a8404e809b00c2220c23b8043135a091c46c881d0ab215742e880ef139a1d7c29380eb027e1d9c0a042479a7a274422a850d110611dc47686a11cbe277435b86f1048e1cda665c4551a7a274428686fb192f2c9c4768ed698e302c436d89d48dcb0bf41eb834688471fb464d40f181e2278405889d50d02279220dc2f5021a0d4c1a5431d802e0392173c0b10dca2752078c0b113aa34f44e886a100c614344f28689136227640788867117623c417382eb1b861cdc35f86f10de62bbc33889dd03ae1ada173d06f13b226c405889d500fe0b9c4dc82f506aa35046468207047201a41a38d05076a0c9c1c98ecc85cf34f44e8906f138a143417389ad1a7a27444b28091123e0bac0dd8dc30e6e31d43158d9d0dfa1bfc7bf42e781622754350809d01360d842c481471b861afc3388207063a31c2078c9e501622754344855520de03c4443884f105e203469e89d1138a27644d8850d199626e478f82f506aa35040218efd0846106c64681e9040e093c125806905ce08740778c970245323617a88cb191a005c0344ccb8162275434489b1199626b40218cf4999702c44ea868913622764111809d01360d842c48e39028903c6427880d138a27644d8855508de027404d807f00fa01840408f731996088c0788335135a03bc2c4814119ce03ac2b8801908cd332e4d8808100fe01f47b98d3d13a23c7c06581bb17e532de3db878298e343d43af4c4f8162275404f809b0402077c131454781622754344809f0136151a61fc0e106ba0ca23ddc3051af1151e1068c70879f32440558b3886371654170c3630edd0ae605f8811024d03c61118d3d13a21434021882f109e221c126824b066a3bf423b82e103d60ffc22980f081630f3c4f489e50f4a0f3c4f489e5057226b40588ccb063643845bb431b93ca0f3c4f480b10caa2724665831b0d421d7c15c89ad013a026c03e8547189e3afc86681408a8f27941e789e901621954665878306361a843af8d3d00fa020465b8ce70ed2149c39d8f60816327941e789e90f0e0e4c18d86a10ebe1eec15c89ad1a7a01fc03e808113c230fc7b980b119ce151c29385250eda183c1b1879f13620ed484840b1810201fc03e89e1187e3dcc1e789e90f0e0e4c3dd80b1136207dc3e5886711e2356a29bc59d0d3102c61e789e913ca1e0c18d86a10ebe1e1c15c89ad013a026c03e83630eda1dac09f8589016202dc08c8537068d30fe18d89e50f760ae44d68d3d13a2024448f83611aaa2ddc4e2859d1382109c2868c3f065207a478d88cd17b22e3c5b888ef0a7a11e46e18cb10b8e172402282e91fb930fe69e89d113ca0ae44d683cf13d22ddc2ce89c10a1a35544e2842706c21e0c3c387bb017e0c8c2a090f7113e26c46c38dc28f771afc3dd87828637374c86b831b193a374c1e789e913ca0ae44d68c3f0f4a2dda61fcdd321ae02fc15c89ad13ca35544e2859d187e270286bc2b9135a27946e9836105f643cc04e809b00fa04fc0a385890231374e4f283cf13d21e943c383930f061afc040807f00fa3dcc879864b00c601841d98303042a374c4f282b9135a027c04d807f06c6435a879c06300c20bd417e83b30f761e1a2a3c54719cd21760eb8212874721741d14b6996d212527aecdf500893a8e2c9854c9d3f0a1435b4e8381c20caa48ac52d122933be5bf853c8ff71f9c3fd4c4384660d1a4bcc0450fb23bdc29e47b98366158e1e083f685730f3c4f487bb0f72233c3e98d3d13a227943c18787072606ec1fb83b50f3a0ae42b183a913c226f439d83b719de1daa15cc7bb079e27a469e89d10f72279446787d303761e0c3c3839307ee0ed43cf85cf07f60ae45cb807f00fa02047b9830d03ee26c43dc88cf172e403c3dd88c5182627641e789e912ca024448f81e903e243dc1ac89b907820c3c05f80cb138a32444e4904f1d3d1eee1e789e90f4a27923dccc4312f227844ec83cf13d2192c69e89d100fe01f40408ccb0f4e1e0c35f87b91382193c20c8e830a4a149c4e489cd0c1e17443cd86f11acd1ee632583cf13d2332c87987a70f061afc050809b0102194432787b908321eec24a4c43938a25e44f089e5079e27a46658c8f21c2) (ReplayFast.packedGroup 6 0x23025cac19f172935b63b98a3c9ac317845734be983522fa26aec159071d356e231856c9aab1dd45174d4b96da35b26a4c77b146d35061ef83dd1ee534f6284842508e5346662690930fd5341638a879a9a0303e44f64cf58a3a18ca673c051144d336e35f8c3099ab06cc7dd4ccb8b0a3df2661c5810ad932be156838899331c146cc4c859b3e19e2638c4271bbd313e53081f714192e960d283e0972b02cc0b149b980c21e7c4dc879a96e7109c6c04b3180c2004470f4b2594723c0451a44cf89d6133c28f4b17846a0d1a4f4c1c5038e0604025814293bb0f744ee49e58c12278638c879a93bb1c6c3ce49d988aa109c28689d59fbe30da4e8c2d90e41272607c80cb03762cd462d8120889b03e40658b3510a6204440e844c938b2cc459a47e98fd21cba4e0c4990936135422349bd8596099a4dcc1a515e926c60fb8b86935b0b5c0324999822615ba032c06100c92646030860b1d4e004c0089049007a00ec1a749658d8240aa364c6c920bd1c7e18089908e3b01840be807285cb1c74046871e804b0094172472f804a1cba4a5c037209d247e01a8ee28d430bf481045478eb626621bdc4fd1d290c5e3ac8b248163191c84540a185fa407a04fc2cf1e7d027632f90da8137078c1bd409183ae252a040c0b3202501fe030801300220054458401f8166007a03ec061174901960098df680c301944e080b113aa018434389e480c708443384061813a01f44f48d1900fa27a403289c11a7a2744050809b00c6304c2ed80611c56156203ec9e50f4a247a031c0b113aa01944e089e516e627142aa808100fe01f418b8f73013a32644d680cb0122028404d8899107e150418a8419013e125c00d846c80c3155469e89d1016227544f2808100fe01f418b8f7300ca27045b989c5013a32644d686a100c60184609891f0f4a1d944f48e850bb61dcc700907f13ba03bc2de8c711ca2273433683b316921fd42a3834a923f34f44e880b113aa27946bd89e1010201fc03e83171ee601944e08b73138a027464c89ad019602443b5878706b20e4c4d8831505cf0bac5f082e68a8f07546a5409f813a020403f807d062e3dcc1ca89bd05fa1a843af83930162275403180611a963a045ca409183d2027c04842e790ca31fa04fc08100fe01f418b8f730162275403289c10d4219bc21e89c5013a10644238b8f13ca326458b4091813a02c44ea806513821a840f4866f087a27143368c7113ba0b9c4f084190d7e2794040807f00fa0c5c7b98f031a7a27440f489650122247c64c8caf135a26c40dd80cb1db60bac820880b10ca23bc0908f3303223c446e186f91d4102764f289b9062e01944e080b113aa1a84050809b16e635ec4f0809d03d219b463889dd013e26b42ce8fe709360d8c22589b105d627642a388d11a75027e35080b113aa26e404e81e90cde1064040807f00fa0c5c7b9806513822dcc4e28d3d13a2032c0dd809f0b0a272407c8541126f0484439c8131145027e35080b113aa26e404e81e90cde01944e080810142026c24d903b02361a8405889d5137202740f4866d1a7a2744040807f00fa0c5c7b9806513822dcc4e2809f013634748608365190a1e943c08263189e07744f483e907120f0c79a89bc813b34f44e880b113aa020403f807d062e3dcc03289c116e6271435080a1013602744338ccb0b7a273449b89ad019606ec68d8c65108e26f4408812101f227242c28da9093a0c14181843110e524de04e88f119850276040807f00fa0c5c7b980b113aa01944e08b73138a027404d8843109e0c341888d1b072602fc4d6859d02821e1c07787a5126e0cca665c0b113aa020403f807d062e3dcc03289c116e627144788cc3170e26b2661c3170162275403289c116e616747f383631362276405889d51af6278417582230a8e0924643882b13d22bfc7594c9980ca270405889d5186b0d6c7e34b1798be26b2396c11100d10c5e4f283170162275403289c1162e272461a8fc70e5930d64e483610e5b26b405889d5137234f44e8807f00fa35ec4f0872d13d21e943c383930752365c4de879f076e173c452472d81f206ec2ed872d1c012c5e05889d500ca270434386a10142026c03f807d010216143b4849d086232646d487a518690c5e18b89e48a8f1afc6388da10e650c5e17a80b113aa01944e08d3d13a22dcc343854706aa27143b589b11a3a3f1c4e489ad03760dd418b88bb1186305c3e98d7b0f4a27844f482eb1c023fac7994375802e081c46543179a7a2744350807f00fa020466d86250b7a35744e64065816227540328d7b13c903c6204852508810196032837513d234f44e889e10a1a03c420c89d90df60c5c2928c4713910c5e4f0837513d2276437d808108de03c46068d3d0162275418b80650f061edc3c5843713a2143420c8c47139215ec58b8c90988f11542398b2711052c5e350806300c215c43af8da3015635e41d947bb86061d7a032c0f100ca11bc22084070812006469e89d1138a0dd44f4831713c2143420c86a100fe01f404087bb139a1e2c3af807d00c2335458b47bb8baa16f4769862286eb0c5c64389e4862f27946388dbb00c602c44ea80f10cc627843508061188e1da43b58787062e10dc2a2875f1b461eec1d9431781e202046388ddd016227543318d3d13a2106423786a100fe01f4031806100ca))) (q (ReplayFast.packedGroup 6 0x45ee0b1917782fe1e2a655c385011a022c61680170036111c037816307ce31b630285b68e2b2afc54b8abd14ea11546364385a31632ac00d83850d1a1a0422243859956006c8bb86830882134405891930d06181438a838522f545de655801b185a02c48bb919395b2463e3b98ad0a2ef181438a91769957462c655510386be440a8c3c35f064946068c38a96a2eb2acc2ed8a989a232b5c54e85db156d32ae8ba91810606006c1da8d110c861a1c3338441231e13442e785ff01621e2c1bb81e70432464c8cc8eeb0df61e444868d0d195619fc53c845515353bae7758aa0a3332b348cbc773158d464e54e8ad715922b3c8c887051ac94646564845514f53bae53f8ad715a637545664d11a2ea4604181801b076a10642238c2d088a01c426a80b10912123423d869305ca46442e791890eb2302c3c5821707260ddc0f382191dd634448c991958ee62afa8c9cd0f143625945634d1195922b3c3828d109dd7111456b8a23158a3bac8488a3ca31345cc2dc5175a30246248ba519181620b9427f518f870a460400d844122f6134405882e4870b199c3218303011a006c2968da50b6616d425383850882079c345823ca31b2a7c2ed8ab8a31745cc80351898bde32da8c3c5db15614616192832b06ba039a8c1ce1d152146063029174a2ff1f4c4675175a2ea45f68b985b6a2f7006c22084d109aa11a427f5179909a294c5028b35153d45de2d98527088e111426a847b09fd45d625390f4a2e70de43c55171875a01ca8b7c5f3033618d28b6caeb066135761d38d5ca2d706940cf8390a2d30b541f45167833e02cc08c5165828e39744d24d6383ee092a1e5c5331ac50f261e483cb15cd13e63ac85710ade13e4634513d802644f265cc2f719713bae35f8ac5185a111c35a84d515a6126c3608eeaa2c7149c8038ddd0b714586890832aa2bf149c3c387830db62ebc0bf8185200e16e46ee8550a2bb02240458720a2b71d6c19448dd91ba20225ddcd8717861cc45dd8472a2b315f4857515784120cb28aac1b90376421a8a9c85f07a14546070818e99ab33541fc514f8f4e44028a6c10506d93fd67fa86c12051452e17f8082a2930e841fd402b8e2e00aa6adc5791ab5451e11a834ea28b0f741ef8014a28708d41a651418c5a152a89fc5fb02e939160f28e449ceb0f7c73a46e78f061b9c148513d8022005447d513b89fa06a416c80129e9f06d47a75139822214c42ba474d8eaa1d3415582ee903f207c3f15137896e37da89ac183038544ce00a801100262412898c3991f7544be3f587d7009144b61338265054e0bc2895c7190f4544a617a8351162d449e039843f0a9544962c7854ca247081c194426383be0764131512185f60be447d4fed82e63fb288fc7051acd37fe6ff879d0e2a2cc288dd11b0b6944762938b99223716cc0ac84af00e5027e3ac86bd128e027a88cc5330a6a22c229bcb610a6e2dda88bc3f517c60c3288ac35b06b201325c1c57b1705391e1d58e46a2271ea472151118d2616441ac876ea21f1dec3bc8a5ca21b3dd4119803ca217164434688d6a21316f42138ed319990a2e151828aa20f31d47dd510585d63cca881c1ff064944063c387830dcf1b9c71050ff809a1252140c281002543ee119869a9d3343ec1d783b11d3143ee87d8baf0f1543f61c781a102c943ee3ae80e3065543e639087a2a1ef0e4c18650f58f1643ce1d690e1875601ca86dc7870f060eb45d74df38eb237ca86bd0d715253a663ac8073175e3a6286bc775154143360458e7aa16b1e9c828508b953a1bcc54c4b5d8f66414214ec29d16b902ee2c9854b0872153438e80bb085e230406f816902c63a1c5e7808b011216cc6ee864712a609ec35b8a3b0f5e1e943914d6d9ada28da05dc0bb20e70354751406180c241ca83dc06120f54216030908490970184425505180c2414283ec06120f9002e030800a9c8301847204e2180c2388270fc0611c3d2ebe0308bae8dbf018436f44ef80c213ba5e7c061179d30260308c088daf018436b4bd780c22f5a009c061002500460308010802b018400a4dd780c2375a374c0610dd11e660308798809b0184026404f80c2013a57ac06115e901ce030807292c701844b1495380c2254a4a7c061129d341e1ab8d06a1031d74294852b065207fc01d504f81c2060c82d875d0a9941061568214a0570e440bf8164a043190432188fca03f0abc1954f6780c200547b34deb80c218143038deaa0273b6c3df4feb8f3a26b41a74fe780c20834816866f09b241ea7efc3c315ad3dae69d8af106653d8603085f71c861e6c1ed8af50ada15cc2988114874f01841d34f3f80c2254c35b4f1f8ada15d42c381148e7b01842998073095616ca007c73d001d3c0603080151ed53ba627b8b9e9dc702ac08a4ed787b20e2416987a28db306a436c4bf197e2194a753c4530a0611da750c22303ee194c46288cf15fe20d45cb833104920fac1864e959fbe1572742c54d0aa2162c2214d119a221e42687c6fb1a1e2fda740c3c30f2138ae0308011002a24ba6fbc6bb0d6a0b4c1434dd385d23ba26e0c0610026004400a88769b771ad435c864705a20a1a6d1ca670efa2aaa6d0c06110961e0a6cbc8d9103a176c61b4d9388aa397c6cf855e9b0319ac339849d0c86012c10844b3803612cc1444d7b82220d3a6bcc3050606) (q (ReplayFast.packedGroup 6 0x1804727517b85ee45ea906d1bf04fa482e35b86bb096a1c8a904c1a51661481e53e8acb15aa2a7c55c850d188d48165e89104a4071d7c73982fb0105480655d8a91147a41fc50351ff85f20bec59451fd8eee295a8fdc32b064a0d4c07351f386a2476a8f4ca5b01f227c2655ccab1471478e16c879aa3af29648ddc777152146ce7398082a2fb02f40414fc58eda0dde1ac8698867b23345c7853d151d02e605c833d1f8a196c72883ab075a0ddc03984d10d7545ee1d3832a9f8b0cf48bd85270f160eac1d683791f8a01ca8bdc33d017230b48d986bb06ee1e2a1bdc68d0e450cf605c837b0cb646fc19e91bb22fa46fc5cc918b22f50cf605c837b0cb646fc19e81a922fb45f43c151b78a5a475a19ec0b906f6196c8df833d07961874343917311fa462e29a8e55002145ce0d080830a6a16d230ed1ed22e611021bdc0b9067a0dec8dd861d0f063aa48bec79707cd3aa629385b30b6a25c48bb918a8c3b0cf405c837b2376149c04682d91d522b8c30e8085091211ec24390730a9a45dc05580d917322d9c8db861523de1ec4811437b985a46c4754898d238616cc1bd84fd21c601c46dd498d985a263400a85b9088e1d648b9c0711bed3aa616c8ea91b7502e619e91730cce478c05c91e90f061e2c1bc83ab075a458c03984d1087610d48be85cf0f2e47cc1f44921924223ea8fccb3b23ef477c2d951e9811a0b441658fad1bba434c2dc808506f2056421a91e8a3eb004427a90d2a3e7196c86591ed23e6434e29a90d2a3e723ec48288f511d2447c4584d2f85f634ba8f8c5750ada16240404db394c636cc50651ef9fb629a28f6c4d1080e11028f5cab715662ad452491c7142d02e605c8fd4a3d30acc03951e78eee296a8c4c001124902e68b9865b067a462429380b90f2e457a8c4d1b72311364e5458a81148629b454489f51b262a328f2ca5b19d627c28f1c08b1bba46c28f0c05114d5462619e918923c214cc29a8fad01060f828f0c5b50b6606846ee91dd811a0f828c4d1730cce196c19e83df01721d742998535007a00e401d91df069616dc8bb816300de05fc0bd84411f820cac244868b02820db205cc75f0b6a16cc05c91dea2e746248b991dca3bf37742038086a3bb46248dd852722c61e0c8bb8fcb091225c42d987971fa9476e17a8328989f313c51351d99bbe2b328ebc5ff002a004459451d594c2474e3bb8ac4a3a302cc08b51c9919a2dc453e8a9f1ed22b2a8deca7514962afc55e8a971b2627f28dcc35d064d462619e8c2d237245f43c18797237a1ec48c451bda37230b48de833d23a245f43c1879723621edc2f791c915b147468dc8c2d22fa1e0c3cb833d0f6646268e885332311466e609877314f2466c56351d1985a111424491cf0a5a14d459551cf8b7205848e6cb291655472e01d8068a39300540088920a38f088c58651bda37230b419e8fad231146e619e91bd1faa30b48d891c5131a46e28e2c6050b66470e2998535010d263600a8011131a111a8decc2d067a3eb42d991b71fa946be0bf8b949fab3f543bb91ab8ee629927eacfd514d545de05691aa9f5b14cc29a80848d23121c26a84488d0711ec2028444867b0cf434191bb00263eb4348868322e745cc8b14691867a1a0c8dd801305a20b6434886430cce1adc6ee916322ee46ba6c9c0f91b2546ee0d481a117311a463488fad8c8e46fa348c0890d06149c00d801722c6058c8d5806f2316110a341c33d00363eb434886430cce1d248dd801302be06a42db8ddd095e0a1422086b70d061c8a8ddc30305aa35de13f81e68e930f641ed80128d233eb4181833d0036111c616844500de01c4244848d22fa06a4009807d04fe1a443498c0b23661d22348c1a900260f4c1ec827f00fa173c1818017181603ac8d981e7042e096434891bb0232050c56c8a9f14a635dc50251bb8a5a17b42dc87b706f21e228d9c759231145be5458a43151a2a2450886f51b313eb600d801722de1d6432d8447185a01bc7d685b2a2df0cf48d9848708f6123424484192376199c345843b0d0e1a0c8de8ddd237e004c8b781a9237e004c0d081a50ae616d465b875d237e004c0cd81a5076a46b411e81e704f601cc3c58e210726061465a8141238345e45bf8a8f18be28128dfc2d905a21ada8ded1af237a06a4009807d05a2079c3ae91770b7146f62db8153002601f416881e70eba16ca8ddc33d2366122400d8447185a46c403791af00e2005c0b185b7237616e42968615237a1a4c10b83e30f622f928dec78b0f061ecc34b81ff168946ee00b8163237316dc8dbc7970f0546d63e99104a367006c22284410c86199c03784d1235f46bc8d8c1a9034216da8d7c017002601f40b182d10b721d740f351ad87be0f7400951ab82fa058a5fcc64305fe1d7a1c2caa1159a2fe453f433d867a0e14045801722f6401a8c5c4890a9936162868d84995728d45168a371cbe28a219ec385011a022c00d8cab0c86199c8c584a7096a3f042208489091a0f9c39f833ca353286c5318fb11469469653483458ef62b4219ec017076a1e2c71083e105fe0a2c0f38345067a469c8d28a8ea34f050c0a2818101d546965348ab9140a468e79a8a3aa343299c51c8ab71e6a280a8cfca8d1472317c501518b870a0234045918b07cd4676244847b0ad9466e61b8a9aa3170e14045801718da) (ReplayFast.packedGroup 6 0x1a1c340865b254a16c47ea52af94d62b3456b8a2312362952956ca091a2e2892955c527246e458c6ee808b22ed4aa65278ac712362872953d261070e3482952cc8701354a8e55e8a1b12ea28d2950c2f506aa476c3af929f83b625f294ec1f71b994a6e195832506c2039a94cc75d0b723e246d550698f5a41a294bc4670ae5231e11188c68137026c8f752958a5a17b42d952938eee297a948c34702520d3a947c58f215d4a360328b3106994a2e5ca85b4a51314d46f85287816600ea942cb7111ed4a0e0288a5e9e5f3cbc5355281877a298a8e0ca6514ae298c8e08a66a4df069c937518da31a2b6293ac77714b149be0cf85b6a4db17cc2db81970c7105ee0bd8daaa4d7037c2a64387896a0e1a92ad25522ed187617a8351064916c68f684410c3a1ad435d926100de005c931808b0e450af65348a21159616c456a40bb896a17bc2d9409b8176196c05c878b197a0af404d92751fc205fc93652078ef62b3a8e0ce5f14b53f862da85b90c0a377204dc2bd01761e2c1c987830e7e32f432d841915da481c2e786070c021e4c3af92410d6a1adc26882a3013638840398085030a060c18080b523822b5453e8ab915963f8454f521b98022b9a8e0c4190912123421e868b2381481e15e8aed01761e2c1c9873f197a196c20c85b50b6605fc2688b9500e6388492982a324363cfc0cb86f10ebe452c9358467122a481a935c4190912123421e868b233a38c48e0ccb5028229a48e0925d247b288456585b19236294a15eccbd0f1616c415e91a4a29b2a6467589fe9be31d741a7806524d600f2452c77b156916ae3d1924b0b6d0af629383930176199c32d80b91be20af4345843b1c42229435a85ab0f45229629a875d114a26b40098dc100fe3c0400e914d24dd16c605d873f0a5a149c29a875d0f160e4c65e865b01721064303927501061e8c2d891ed0d7616dc1358149247a29a453e8ab915962a7c56a8a530a1a11541db847306e6215c44145b18de20224293875d0f160e4c333865b01721064345843b1c421ac435d81e70b62086411e8a2115962a3c56a8a3b05d622845028109035606b41fd8ced99da219a14bc737052e1cc293fc9f51db2284293ecd59143549ee5098d5915391ac6358827b0b6e054c039527994fa2ae45658a9f15aa143422a8c7b98f619fa93bc83114b549d63038089011643e2939c01102ae494c0394f6994822924522850d1ed149c65208c3714993da65208f69149949be48d906ca4db36ac3af526b8eba08dc1a7524995122a0461b8a6c914b1d7474b8fac903f3aec4e742bda3da187493080128177492405d87590a4e30b415e808b0112229435a8723057a022405d87590a4e30b445286bb012214d404181dd04d6111c222848d0f160e4c296875d249202e430385b70d2e2d144af8149247a097c1ae8a69153e281452983b706e62cd4427885883f7207c0fd525d876e294291ac3b71485229615e92491faa022404580b90c0e43e215ec0bb0a4e111c038806f185a14d43ac91a50d6a1aec9318df6817749244528f8912e21224243878301761edc2f982bd0b6902ee4528f89185a25c42448fcb017e022c6ee84af0f160e4c2468e211ff206249248607241e16d491a8697032e067c0ae8f830de2020c05d814503960d5c4ae89e314d22b2c54f8a53061e211441f87ed15fe19e433b8ca5246308ac911c0fd12952296452925d23dd479652a8ceb140d3a1e8f28a3e914b488c92480b90d2a1a5c244848d08f622943c584391f961e0c75483931c4202fc8bb81850f6e0ecc80386010f260a8c9208f3f0eb626343ef8a691476294c47e9073076e0c3c5f091789a033404516498d815600ea452c447185a01bc2d985b9246e36ac0b18b950b9e3a1c00b86050c02263438d92310f160e4c0e2814114d22ae454f8a53140a0edc4525223a446492434a84892452111c616806f0b7234a66948162a4d3338450252678ef62802932c773149d498e0b1828109fa16da930c6b505a61aea92fc77714c149762f8921d0b6616d42448487185a18d40cb8ea8a4b7495c37d92598eee299a92bc77714c53a1e2238c2d00de01c42dc8f89172a3a1c00b85711cf2185435c808d050d49560448723246539ee2d984b50a9a3aa473d9234a4a71c6c13b86b6a4a30574041514b8602452a8e8cf0b00e5387e70f8235068e0d3c1ab91d0a49f1e8c92585b2a49b08241925219a432458c913854ca49713dc6ee5249997a47ba737c7590a4e26d46168e6ea48f0f0c51f52458eee29a2921c57101562ca2920c64705021ada91fc64704f61aea919c15302ba48cc039523d833e05741a781dd010548ee6cc9048a29b0d3c1a3914d007548e62b8875f0222191c01d52378b66489c2dc52358b6a3aa438e80ad24673c2c0415231985a263435c85b9059e2e541a7522f94ae296c61b8a62a45b1d741a7834706a63f92915c349068e00ec11b8b30879b0f345215229a2c63f2c913c1a322ed489622c8558a44716cc90c8c2c9c3f004470f8065069d48862ff86030ae21c7c5988f6d165143160a38981218a050a146c23b051a0b6a90fcc4f0ca548764b885b2a43700440b152198b663aa490bc08b1bb91bd690b86fb0dea2b1a90bcac90e0a2b3a90ac5ef09fd43561e982fd21a9484e13e86baa4232a6c2ed8ab4a2fb1d6c323917ca41f)))) (q (q (ReplayFast.packedGroup 6 0xe4416d815f00251c961828724a5b714cc25b84170d6a13ec1bd52d985ae1c8a96bc461082d4b5629985b50b66056425580729737149c2a88b9b0a95117e22f8086891f18e424786369ecf00447b3507985fa41e2657ccaf04214b4e7be8574a0cf00545989066a5a3152c2a880e10b454b3e2588014a59b4b242ba52cb9a8e0e3c1688288a5931904321803aa50b4a1477e52c78a6600540af85baa58b29fc55d8fb515ad4b0e8ca8ac499ef28845618cf714754b060cc8636a57f0ef479752bd810a1c8295bca850a1a29b2952c3a705ee4a6a94fca110446290a234c2e508d213fc89e801300fe406c89986f520da23a21c3d17b05ee0a841c35299807e00ec2b95279959a288c5698a5514d6471c57888c6a3f728445458a871fea28aa6c4cd891179473e52b8a0f14ee231c52051cd83662b9a5a3c3ab168d45be17a91fa8137026c00c8533080e102c875c78b0b723e243af837d12ad43865468a9d14a2338450150c794f2287451b8a8b00ce280262eca4318ba27d263dca2b03ee2842484c78b0866438223dca3715162ad48308a00870f0e9c1c442578786294a05cc5331f120e1c93080148137095c04d878b01720eac73740b98f1631ec23d825701364a6405c84190b9e3be486985b91f1205641be837f07561e0c3d287610ec61ebc3d8875f253e418c8e681e105ca0d1c86385ff00260b6c16e82f30d260e044848773159a43ac53f490995a6293c76a8acf0dea1cdc4848e80a1d72b1456b850d0d821bcc8758736a18f0eac039839308320464863844501d61234349814323321a448b7877320d228da863c4191f9610e47a290c70082473c93c877314fe2a846ea8ad68e2b2a5c53a8ac50e2a365c558527995922b345598a770a1a466c4418478a39f2b1c5698a7915362ad437a906d9b2e20c2834ca4f153633845004c7b98f61e2c23d8257013602e493c83ad07561e0c03987a50ec21ec426891ce88f71e2c05c809b08f641b493c825720d149e605885af241d41a693c90691b5f1d6c2d78dae9c330c0c70c5279a49e49a626890f2a49f16e490ac37f0d75483e18192a4a3f3181c182816121b247d2836cc7b08f539ee11882da88f711ec8c9466784660d1c12c81e688f732f404d82571fc205640af86670606005c73d929901721a5c34a8489091a11ec907924f0b9e18142f8801304fe0e241c983ab00e6071421c80eb1c3e459c51d8141151e294c9348a9ea0d3434c47e4e7b84ae026c32d87bb0ccd39be2d985b509a205640394e4d8786293a333c09b04ae47e477c90d311ea199c12b809b1fc2058447e4c7b84ae026c88d868387561e2a333c77311f5095e04d9299017210643ac875d0a4e14d412b8667088a30b4349868301624984460803d007622b40438083223222441a78ea120911a0e3338527088e4a6412b84450d261234244806f185a14d4296875d0172106434187830ec61ec4726926f18f5393607581c5028e045c63dc34923321a448ca8773146e28747508a4e8d232b145118a3d1d422952341cc8704ad199e29382570a6a14b43ae8759013602e420c86810d121a1c8f6866701621ad42d8803d11d200ec88c8905003a22443789069069e115447f906d0a1a088c63d46678eb2095c29386671f8201bc296868723da1a2434085350eba4a6405c84190f061e943b087630f621a0c53c8ac715362b4c55a8ed50dea311a341c0eb134a1a4493791a70d051a460e29165022e1a0e1a487730b572b345118a7f1542295482a8a0684af49e412b8cbd1cde464a12bc09b0f161e0c2939279185a14d43ac82570d6a1aec2d88793256d095e93c86970136149c3418c2d0d2214d494c80b911fa16ac65b82e522b648546bb8013058e095c12882da8b57106494c875d0a6a49e404d88fd0d2e1e2c1c98527088e01bc0758445091230b43ac80b90e7e39ec2d581c5257a079c12c8e4ca57b1a5c1298e4d9c9a28ec54788a114094aee7ef8a50926f03e449b52b786fe16da93cc527256e110426a852d08d247b433385350eb2026c93c8b5d0e7e456c34d85b105ca485447e8d778eba1d646bb52798a6a23f4293809b256e47b433380b124f232f48c952b9a4e2291293cc52723da026c058852d0f161d743ac80b9083232dc73d839103ce16b410c87a30de249e295bc09b256b10ec87a4d59959e356450e52a5850a0e428ded1bd15814a7e32d875e9aef004c1188d76a533302c04d45ab82be181c2d552199532284c54d8c991489456e0af85f30b6d39ee1bf827f0b5631b473d4d779aee004a73dc607002516c6058808706f71ad49308722813702e420c809b254a16c43c1878b0ec21d8c3d787b107260dec5a28ff9088e110c2938fcb24321a4c91b81851cf613d4039915b196a0144910ca61141a298c7508a3ea2b7488473c86151e16452c0d3806886f7026c3c187610f16388426892b10b62026c3c583b11c42134494c83af0f061d8c95284450d260dec3af9237253e456a1bdc75906f63f5273bc08d1ced4ace14386b8a563149c91b854ca4c71bec6cc5255931a01a21bdc68d24c24a9c35a8df70d7614d41bd808b24c516c6952809b0cb61a0434485b10a4e457c3c5843f0ebe1d841c9854d25560614057838700e6152492a82ff1e1616d495786f10b9e1ddc5068a63147e088c74083c31a27344c19845b18136) (q (ReplayFast.packedGroup 6 0xec24053a3a62a12bc35a531189924c429d0c6bf09193aa629385b51d520f2c2d98153095e254c919539f86a6045a9cec4fb09ee105c0434e538e32394a87fc5a121fd42665069099147d4e6e1058efea70718fc9c15273a48249cc0424f11941625dc4db8a4f0de63c424a3c4b5128d4e6622c8b3ea72f4a3408482f50fbd4e5629685b5033e12029c9c06f19ad4e46529938b15954de69bc8acaa71f1e9c6eb538d88aa4e2e4638af119354e260cd83e0a70f4a7c1988a42a70b18fc8df93838d6e0244338537f81a242d49bf538187b200aa9bfc0d10f4e29a49bec9b506891c3e3d3870ea6f717745755379918e294a9bbc3df07ba34147b34dff85fa37fa999c9d7266626fa6ffc3d71bfe3faa9b7c013002a22b2582c601160a4dba9bad37514e94b965588a9714964dac4fe52098ef62afa582c52d25ca12046828b050e2e48229bacabd186e2a5a9b9c6f10e2e01fc0098011002a44cc41888e8a6e32a24540883114d91cee3cd873b19794dbe296860125ca3414582871726d2419a9b6c3dd0f394da630081a503424da42dd536b8376023a9b4c48125a54d261ec8bd701093aa675493098a4e16d48bb85508e1f1c3c3cd40b98c8a12dc05c4db58eb205846da872484b70d740a3825b06594b96300879a92db14cc4b652998fda2bfc60984211a95463e083803a9fb318042c39299020e1202751c0df1d450ade3f68d870dfe19e415b87329c570c443268540844f089c33c4cb78dfe1ca47ec8ae6837b031439740d181a22b620c5c18b03791a1629387870f060ea471084d909a648dc85840d181a21a1456140d181a2463a3a5d00f0b921cba068c74b01a232dc3db924516d3253c3c3448d8ca21cbc32740d195961d2c56a86fb1c5628ec06886850d2a4b9435f89530dc64d249b4858b1f964c247c180d9091a10bc5cc88fd16d2173c3bb879114d20ed49075369953e254c0b586bf0c3228144f189a312ba169c54780cb187610a437d9369114e234c47785eb17ee1ccc15b82e9189a33143f5536981962dfc5f08c41005e172a9a4c52d0bda446c92252e58e961a1434a809b26924b929b3c7dd10fd4d967c1854c996f1a143a5869501364b949a48cb6a5cb4b943c553638a5a16d424080b312ad4d86267851f09e21ad29afc27d0e490346068918ea6bb164c2a553558466097a068c6850e961a5406893550f6e49144a78782a6ab4d544a79244a6ab026c9a492e5a1e64912068c74b26aa1e2c4a986e301a249125b4c90d121e23246868d8716d103460e0815925ca061c2f785f301a23d9c141838f0eba0c0c2dc84b701093a8e2938ea2a6b7176c7405359895e43ca9abd0f324b14d563db8786a6a7037c7e54b698e62140437d8d1f16d14d464a9878aa69f1b8c14f82ed1e7e1aec9a6c4f70e454d2e296910c9c57463c3a586850d2a36843db934b1c564912725c1591c963572129c3cb00de4c541d883250656094c06b817d125e16dc32386ab03cd38ae0379315076201b417b815922e2357497282d1050a17bc2f98e2aa697254c04d878b1b4238843c093498a2e4c2a9a2d3450f154d1e17b83a918164d168dc934381ba254a9a0c3b51c29172e02f88b30b9544362998535221947fe14281e6830306040c183269c1f383c8ff474b8e962b62993c593215d4c8e10981db03ae4c8a3a3c303071d1ba63a393270dd137866f08652a67f0b441c54cd78b66335c2db533d84ea0e226ebc787136a1e0c3748dd702fe458c858533b802a406a3a5c74b231d4ce65e483050ebd1d2e92286d501364c74985874b0f054cde1d5827d24261d6c1c75335813202543154c4385fe310a999c0990126271c22a8476a663149c2a5532f846a0192996c35d14094cae1d2820905ee0c92994c087097544de00d8645226d4c9e0c18638a64b12bc05853239aba4c8625786ba9abb0bdc6ae8072a153180c141801097af191c1818bd68a23017c3df88970a21331638490a88a232b9c2888cc4a5af191425b92d6a63f025404b83f8a63b43cc98dc6d50f154c660288a609e030044780531785fa45c69878e4722e14c56710878aa61f0e2c1c48159261d40763bb901c824303bc090496d8c8a25b2989c2210e1619e2988c4cd0c9d4c3e13e8072a61b00dc01a867ca61712bc26d53098a4e162c2a54d1f8832347c04d4f078f7e0e8c7838ae690bb0a8442e53079dee1ece0dc862a8dcf1ecc37344e389c61002982c0cd07420c52981d0b10b263e0a980ca191a2e292a97fc0ef02494bf6531870514c91a163428ad8a5f7036c85852f7a5ee3942342c68524894be64a58676a5ef0ab436d863f040e38842578df6a5eb2b3c55a8ed50e614bce04585f31bcd1a1634286db231d4bae079894a95bb164c56e525585ea19c419486410c86495256ec52715b9482e49592eb046e482a240c575090215ba7bcc7db1ef14bc629380e30aa14bbe0ab85b4a5db14b431f86710ebe248c0ec8301160e23f20c6c19303194bae0ee892a831b063409252e98cc6026a973cb5b061d4b9688d85b70eba1aac1c7425784ae2b628fad1f5167534163028d04a327345c03f46858136464c31f867118161e0c34292db0e8639441d68073095e434c2d84743855a3942342c63f0d0a1d0c971c9230d6d4b861ea83d300254b7e29a875ea4231dcc54d519ba3361dcc90852dd8606) (ReplayFast.packedGroup 6 0x49ce68688311501494601d8b649d530d54754472b99da1d843cf872b0f364da44f282d920cd46764c6897c854f1ddc56b423b884e29fa087c6990a5a027c2c2856d08c2118c7078481233a3ba4739875f0b66043c11d898d0d5a1acc1f182db05e60a9c154832a8ff3109c4188ddf11a61b3436587f8a4170f7c4d68b3116c9405e17a920b16ca405c0d291bf07cd48ce008936ea1ff1c646e050c5a4ae2b3281acbd1118d3f6607083610b2a43127bfca131a1628b2785c59b1d7d300e2138327064a02fc0f48c029e0b075401e4ee986aa39cc17a92a10ebe01a4322898c9d533d546464e53872a342a3fccb7f0ff214f21e6c3cd14b11fe63fc85409a971604676c52d0ada3df42d9470594f21c1453f4b9594da290c9c68a1090b7149c5e7472b8f361cac3cf485996863d9a3fcc1770b95027e04f91a48e573ba44e842b384160aca358c50d15961bcc4f189a312ba2a7c418845511b234346b28b71117e23c42ee85d908ee1cdc7ca829722aa0b8c7bf862a81a32bc48e3409f813e4ba4534937f15aa2b2c068863f0db6394c33892f714760e54358869b1442248c48d8b070d6e1aec529871b095e4bb47b3846d07be452c3cf875f0f52149c29a936111fa43fc0ea8109069d1ac631f86db0ce24e6c100913711fa37dc29a84af2755094e77b8b2e813f469404f8ac326fe1a5434b8a6915aa2b2c06887190e361cac3ac875d0a66149c2968535151e2a7c47e86b11b4207fc3ca8253274a254c8c28a5301364c541c9895f076e12bc98586bb0b6e124413581dd0292097c1b9835d10b228144278b348d6323f40e58a9f0e361c647b381890de229a44f189a312ba28ec1ca866714a60edc5ca833d129619dc46988db17b22f8442a830d1e0a0cc40f4848d04321afc0f3878b168a1ac2395c09f01a21c6c38c8f6719da1fe404f80d10e361c647b38acb15864dfc34b869514d22b543958a9f14760e5438d87191ece062437889e3134625741e585b50b662fa45dc8153033e12bc35181cb10b601cc04d8a53051e4c0c1db8b95151e0cf44a58dd90cee108421488d30f822f8478287e28ff3027c068871b0e323d9c3fc8ced9ce62ee61e592510b691fe604f80d10e361c647b38acb26fe1a5434b8ad50e562a7c5348a3b072a2b0c35f809b0d961b3438d87191ece062437889e3134625741e585b50b662fa40ae819f093e23f40e5885b14a60edc9818a8f067a2e544a5867711a62f841868f050c9a1f8c3fc87c0972b0b8c1158ced07e9251e5ac886290b7452c3ef472ba6fe4e5434a4403876e3cd204fca69013e0d120a6c77b14d1029e06681bc813f4dfc34a86971596034475480a70eb21d74299853511fa027c9d181ff04a6254a04fc7a3076a14cc29a88fd02ea14b454f8759151e2ae45618a6915aa278c4d1895d14760e5479a8a050096027c9d68a53067a0534395895302d6123446288cf17b22d6457f8c13172e1f4c4778b6d18e6100a395c33d0f163c2c9208b4500e606240b5848d118a233c5ec8b5915fe304c5cb87d311de2db4201d093172a439c7bf414d8396169c35f86cd0d961e2c35b86b51e1649045a2826b093e01cc0c4816b0fc6313440a87c10842053219ec0fd018a40d20a6c7c1029a100a04fc759011a12d44a391dd05e21af404f83570122097a053c0d10b6612bc2da8aed07964dfc34b8bcf067a216c4a9878102ae23f4053817d05f207fc19540a781a22bb42da895302a63d9c15a86bf14d24dfc0ba93ad14a60edc2d9849f02920f2c7548a8f15721a745658ac30d2a2b544f189a312ba169c51d83951e6a28143958a9f072a0edc5ca8bb91876378406281f9014d2ee6210853b061e21146a5883e972b3cb406293c890b748cc9398f668e574ebc2408fd9248203bc5ca86bf066605ac4268bd917c2193c32881bd061d0cf653480d126fe05d49d68a53095e127c0a483cb1d522a3c55c869d15962b0c34a8ad513c6268c4ae85a70c8e1a9c3d1917311fa1e2c98a8f670146055c1c99363076628ec15a8a9f051e029e1db80a7279217242e38c4d091a23145ac8aff18262db463987ea839f0cf424640a7876e1b2c05385c90fc6313441b872b1bc207c40e787c108070dcc22c840310b51cae29d84210e5e0c3c3e09117108a08a43958bb8814f0edc7969299019a1cbc62680a7106e073a9d6d3ad27623d9a053c395076e0cf429e864f11321b2c57f8857189a32940538372a7933cb4066848d067a1cbc94cc30d1b9a211494c883e9a971fb457f8c131a954f1e37682050ce14f165318a6714ca1bcc9e1ca6719a628329e0c77b14394efe27b84ba978b42c49788baf178a1e2a9decac9259f29444638a1e851b006c14692cea7772ebc3c58671055a0eca9dccab5037628028f9c20d23e54ede3d4817522ba4ee429a87870f3e255c9db89d0a7731ea45e753b789ee16da95ec5350a66470c95e447b90221dec23d53b5956e2a3451c906114054ece3bd8a4ea3bb022c8ee53b187ba1e8a9d7d3691c154eb61ef87a29b8b28cc5928dc514714eae72885b5055a05fc039509994c6299c50682eb21314ea6351873ea74f12bc66b53a58a5a0d449cb910c8ccf1c6433389530d4616dc0a9817f1c3e1e543c346678e361c643c1878b0f2a2d143ef8b3100761ac43335303a6064cc2087c481274a043c59853a5a5ae))) (q (q (ReplayFast.packedGroup 6 0x4f9e269866aa7cb083430e507d840e41f2939c6fb24e5271606589c4a28b0f7c8d691451b8200449f1c77b11e94f8635f8730a7bf0e540dd80cb1e6a30cc79683bb077220fc4238be1182622fc43284df07f62b9c1748ef6a7bb2db49edcc7315cd4f663bb8aa09bef19ac33691ed041608046fb53d59b864f529ebc6ff15cd4f561749154a7a747b4048d26101221aea9e6c3630ed54f261b08fc6a77f18fc6d353ad9f7618aa969c3b713dd4b3e1b18fc6a5471eb43b4525586aa1daa189c64d062540d681a9104a3fb01241cb8fdca0cf0adc42850178a5a161483381a1034a4b4c2dd4f75855a01ca465c2f50a6a14cc7ba8f05119530a6056817d01cd2f3e4a5855897032aec50b8ab519322922333ca59172a2a0204fc09f021e149c60487610a9a2e642a5817d0136254c955410f813e043c33386810e771e9461487870f3e2bf45e787830a661b6c5d793bf13a205fc63646e994b62a0454a8f3513ed199e04f810f0f4a405c33387870e7e0ac437483b3276e05fc8e54667a02e027c0878afd0f4a1e7c16c873b0d1e199c8fe472b88aa14345c04667813e1a3c349872b0f4a2bf45e787830f0e1d643ae85350a662d1415886670ddd35063bd8ac68e77027c0878afd0f4a1e7c16c873b1a8247f697691e787c206848e5c7a515fa1e0c35185b6a35346a45f192a296b72d6c18651a192360bac5258d7d83ee445a5ceca1f14ce2b245608a39173a4b3a6a0c10f013e2bf43d2873b0d32405c3cf8ebf1a8235f2891ca61141a289c7fa8a64a1ff2a5c5168a131fea2a6a855ccd31411406e8d08a8c9a831e7c1ef82d9076a43fc38c8d41228a46b480d80111f1a3cd4481473b813e043c3d2873aa02f043c04f87a50f3e2bf49ca8da11afb2744275c4f709d5325e1aa8c8c89d71e943cf8783197e4f22087c09f021e325c3d8878718521e0c36d8baf02fe060c6f385b709d618e264bc09f021e1a1c9e6848f8d021a24343848f26d242ac8f086fb00a2296c5068a5714be11542868c968cb32c9c4768736891f1a049748fd509031b6c6be43758f0e30a471042918d124ba41aa82f50cb214d429991cb05ea081c1ba912324aa03745d7410f813e043c14887b10f0e1e0c37482b1168a0ecc377817f030616dc31c84b5091e1472148c481013e0a449e99016a3ab2a3495d91a0a02f027c240810f202e1a348f0907b80a2283451f90ab24c64da280bc09f0522043c67685892759352e51e8a7f1446304450342918902027c14886930d1e4314601d3d926d10a46240810f013e0a443468c0320f642aa601d01715910a4614890c48903027c240869306b2352c04f84810d264f346014c2194c228cc5628a87156227f41de8f349807475404f84810d260d6460190c50b4e311c5508a7f15222aec22a84270a1a2dcc74a88831faa03bc5ac83cb070a3ca46104c478df63ff49b891fd084e143462391e6a6e325244e78a730ff22a527feca6d15022a146cb93708903300c393810f013e1a6424093cf0f621e1c2478ffd0f05120629684810b0a04442d9856d081a13cc01f82ff1b52191c94553cfa3aa475e81390ab80a2298a813c72723ae339c02891e1126a26ec52d897b141a313c52f86fb0bb6359422d90ab07261e2c35f93c3204e349a855c2eb279e17242e390aaa79f0bac2ed8dcd1fe210a4855cded222e1b348554ebf8b3a3afa601c09f18061a3c9b44d4b8f62352c9e74c03821e027c6018a6315922a2455e8a1b146a1a347298a769807027c80b8c03013e3d540878d4b275b4c640288ce714b2283452b8a5f182227c280bc09f0522300e34693688523027c34c87af18060a4437487829807027c34c87af021e47840288a5b14ae297c4da84550bb64bf46b2410f813e49b460193ad021e1a4c9ea90c50e2b405c38a410f821e4312601cc0321894e4e3bb8acca4db1ec43c387831c42134c26b926d27251c569eb8714a02f405c6d087b127b347549ebd3d7154229fc5488abb1e5e109c22a8b73110a220c4468bd916b21f4c327886d0ced4f5e37d877714b6295c8368a5ea7ab027c9e9c69326dd300e6018fd4a79f3c2c8868bce98074eb408793cf23aa027c6d087b106be1a4c601877714b6296452b8a5f0bb62762601cda10f620bd45508a7f15222aec21384550a1a3a5460180ef1c420ec45da84af27914f469859314a79f027c34993cd8a5a33b49e5c761179d4f268d88cd6a51712ec037928a821f043c7ea53af95a61b0466990270ca14eb604f9017a72a4da2087c09f272a043c6d087630f624da480b907ba0f629ac5069263147d41ee83d93a59576285c9318a48a0f74e6c83d91078eee0bac4b089a714aa4abc4638397073221444278d87056e219c8838dc2a7371ddc511507b8d7e41ec664891aa0f71ddc52a50179b424e5417a8ee90eb214d42999017125e1b844a9878120f60c9c0ea80dd1ee94e563d791008cb31a241aa86591b4d4e364788736a1ff1e7c3cd89dd07be43fa9bfcaf116691cae296872b013d4dbe29685b50b663df48f85139879614b42d9875f1efa191c2ba913900754da692c8ad6a6c72b0437d8ac48c23190c30852ed8f3e1e6c8ee89d08cbb1bd43798ad28cb3197432c9254a5b7149c2c6854a9117222c33b529985f20dd26bec63f0ce24b6c10782071bee12d494c8fad1afa021294cc7232705) (ReplayFast.packedGroup 6 0x4a262999288a2b314948ac4ccd8b7a3332936c601173d383e3ae8e0ea4cf1c6c9a451f9a3f22cea92fc53325ad475e3ac92cca2070be488150738a5641ca8d7c5251ab51b5e32386d6a0a70dbc95f44e38c864f1a260c5f102e912ce26084e2880302342594197898210020bdc19702f535e617b8d789fcb065c82945698ad23f92580c4071601089e3df8c4d15ce089c58451458ef61ddc568870f15b144e6265842ca22b187c1fc510d812a025c1fd4f438db63d0a447c957001e027c5478ab914760e5419d888f019a17247965031879623f25e7c1b30c3e2f3a813c5dd180706cc31242278dfe089a447c69d072a2a3c54f8acb13c625742d387f70c7e1b6c336866b03d21064218843b061a21144238be117661fb45c788650a82300406293ab0a6a23f40e5820103ae288435b82bb0de24be23fbcad5072a2a3c54f8acb13c6268c4ae8ac3037a03141878845107e211c5f08b370fda304c5c7886516da150460087f70ca21b340e78f248fef07e432682b71e4906f61ca81bd108a20fc4238be1166e1fb46098b8f10ca12345b68eb118021b3462687eb039f1bfc4998678837b0e54187830d03f207c40de84a50d96171c0e744a5872a31343df888f161211643fb88671802129446c867d0cee24cc3f9c6fd15cd129640e87f30ab2176425247f788b2305c68687f716da12925b5cad513c6268c56186c10919255e007895714d11c2e1e2870b0f21255e00789570e1e3f6a4abc00f067629a2383c70709d708ac33c433b801e0d12098c7a726ee4162007c09f12ae13ac6018b6b001e47f4098936f05ea44e2098c52d0b0a1dbc2d98061099e30b424e400f813e255c2758c0316d614b4007813119da37dc2c48c2106760ef48138a6314b2297c52b86fb21de1afc2d985b50f1646bc6654d619dee3582813c7770677003c04f895709d6300c5b5813119da16245488a6b1576472c79783cb1e5244e2098c52d180616142b7856d0ede16cc23084cf095e0cec6168f13222a04c47e0c0810b690cee31f86db1f8236a405a833b03b20c1a601c7b124da1e1c3c18b4512a605fc0c187690b6e18e42cb84b50a392dae4ab84eb001e300c5b585a7013e37dc9b49257188f311c92f4df78c7e1b6c33593d30cd92dae04f8df724ce37dc601895724b2409c3bb8a6314be296c4f88a3f0df6176c5b58e80a04f13ac1aa82f5119616d42d98c29095e38841934df79806003c2758957013e37dc31f86db0cd619b421d81e926c233e49fd859d26d2248c35b86bb0de213dc81d849b008230d40288a5f14b6283451f85db05d63a0448e882b049d33e631f86db0cd619b40f484190eee29644f88a270196317c4518b9719f239426fbc00f12ae027c6fb93fb2632475c9b44df79806003c4ab809f077a4f8c6fb8a6312a2265c4eb8a8915662a6451a93df13fd37de1de8c210df6409c1ac910d0eee24d44dd8a5912f6297c52d89f1144e176c0dd80cb20fe35942e4844b08b616cc2678c2d092e0104093880b101e20245bf8be10fda24740178bf712321e4415f8f24877b0ef45334c03801e13ac4ab809f15422a445668961134e279c55d8ad7180647f45628df7228a29fc2e485c708aa27642138b730bb21774442888317b22d645a8864f070a40c44184df7813e13ac60191fd08de37dc933c3611c4547f631f86db25ee19b26fbc00f140e13ac601895715ae2aec5488aa1158a308c1aa82f511961d7c2d984cf185a1a9c9e84c238376279c4b08a6b1e5e295465380f9109a214c4278b7f1022219c758812502de0fdc88291fc9807003c2758957013e478493393fb180618fc36d8df69807003c55d895715ae027c27591e124ce4fec53f850d15422b3422a836315222b14601842716e63a5444183cb01de2d647948c22a7f70d8c71153f9957a2a249facab315922b1c6828a769e0b1d7429a853327ea3c14100803b06954fde5508acd134e279c5698abb15ae29fc37984551cbe1434775888b1a1a17642ee88f1258a0bac1718f5ca7eb1d6429987c8999715bc6658574a7e744145044e498f02392471053f1946227b451280f91c013b2654e8a031a223b228a6d14d14994fbe54089f5194e290a9f6d3eb0f1605fc1d953eb89a61bba9f1c77708f54e664ff89ef25db4e6433c52679522479c53551459522451456b43bd877a406a8f3caa112c2269c4f38a07147a2aec9ef8ad6a397281c79a8a3ca28b2b145508acd15761cac53f4d4b958228e45018a7b1822287a685cd4b1589341636090ee92af1ebc4da84ea8e771ebc58f44eb801e3f5223dca5f14b629ac4f8893f147d003e57e87a50f3e0b6423d83df001e1c643c3801112ae472a007c7a50f3e2bf400789d10e7613ac57e447b8f4a2bf43cf82d923ce11ea680cd0114851ba63748a2c9a032a145408a2b13ea32f66338bd1166911ee3d292ed001f2bf43d2879f05b21c3c682914507c211ec0cd800f1979199e9f18dc088f74e543878655013e1e943b4876b0f3e0ed458f847b06c616743338d0114c629845138a3f141a3a842138a569a03199c6a483950ef62afc53c8d0b1439199e3338a8888f711ec52c8a5f14b6289c4f889c9147d11ee9338d01066611ec4295267948628945248f3513dd34067128d0124ce0e5479a89c5152938967128a80a02f1e6c3cf8d050e2e405a9f4d2931575)) (q (ReplayFast.packedGroup 6 0x29ac73b8359269610746e083e709ea310c2dc801f06923a4c8d5441d8352069c7c48349229612dc8d541cf94be299c52c85cf13e2296c30286070f4a370490d87830f0e28fc35f83931efe277450682eb278a365463f402383123a9c20e85cf0612008c02881cf19b24f640e7811b0eee2aec56b8a7f27ee2764562848f1bed33662ce804b0d263a9430a81a7033a389a0e7c3090eee479a011c1891d4e10742e786050c0e008c0e78a9d22661e941ca8cd9266e284c48d8a4513ba37ba66cc7a522662a5454b8cd9148a277475f8a9b10da29ba66cc3950f4a44cc54a891b14260d8c3b88a6f0a1a109c6f081e910da2a6c38d879d00fa0b2c12f804108f24be4442486d8de634120e7c5a7039e336461a87a51d724cdc97491a110da115461b8d65115e1bc43e9879d076a0f747d88f00a34346446b286f10ef61e7456786db270933661ca87a51e624cdc66c91a108aa359437886f30f3a4aa436d83e10c7e46fa8d0ca411236283a66cca51143e46449c541cf839e1e9475f84a510da11546b286f10f3a0f7499d8b95986e305c45d88ab1786361c22a89d90a1a1f544e985c70f0611dc31486bf259a32c2436c6e913ba3402374c011002a004c47444a5958229ec2138c3725f2229a0e7c3950f4a1ba40e7886d1236129450b486d872a41245258a0b234230bc1da86c10f3a1c6c95444a59fe20e541db891b067a26bc494896f1e02286415a877b172a129466c8558839f09043b881cf156229245399371076e109c61b88a7115e2f643e9886d0c9d073e92e83b724121a740e7937514ea229c45588af182e115428687d517c22f0c3e988bb08ee18a42e390e722a9073e1db8395067a3fc44ec8939137e25fc2528845107e211c5f08b370fda2bfc6098b8f10ca223c0e793dc894b49ec1ca830f061a029c0f881f9094949ee3658eb11716123292eca4b13b22902904d20913b234063bd8a788dd30e54184899f14a22adc4ef8ac124ba2e7419e8ff10ee229ec61b88a717b24e843c140238312181c3028ea7083a173c18487a50f0e0e4c0118a950dd227dc0dd83b7186629145f08f7f10ca49ea011cd010f4a4b5c98f92d31866008c41f884718261dec45f87831f6e207c36d93df15694b4e3bd92d2a63f1e0c36d9206a5af1dec76790689a031e941848d01153a1ba489983b5076e1e7452286f10e363dfc87f521b9e9a3382680c7a51a023dfc90d92d713262ac44a689d327be27f296bd31f108a211c59b87ed0ef622fc5ff930d103e4b4c9ef8ab513ba4cea969cf8d13ba280290dcac125ae287a680c39521c2008c90d8d0113f9486e1ca8ce1136e29244bb93de9a0327ec4d5896b1f1a4b4c4f782b5172a35942ac86fd114e22bc5ec8b7f10aa223c9ed4b9588b6116480c884d109e2f645bf8867111e486a20eca8d23762a043d28d01083a3cc495b8a6d08aa4cdc5088b9505d63ae497486590de21bcc3ce8a8b07ba1b6c9c1533786c6381a20ec5cf1a021e94303860515022a1c99b92b714da11ac22a8c7715161e0c35f86e1089225b420e89dd00224d260098902883b2a045368455127a270c91a8a432492359445388af0dfa2f6442a864f083a406263bc6f30d8231da99bcebf0ee248d48d08a109a031e941ca8a85061234047bf8a1124fe2f8c4348a871b0e1e0c35f86db19a642363798a8a9eff0d6479c859f0ed92f8e1ca8a1124fe2f8c4ba4f398d264232753c1891d4e296c52c8a5f0e763dfc79c52f997b2429a7bfca610c0a181c6e0802b076a0f7451f89c913e245149228a57084e4882753cea71e7330e47ea4ea78e76062479c830925f245149228ea7152e29bc1ca8f7e9d4f173c79c8395266e264c558937514ea25344e98a191fe2229c45588af08aa2dfc5f08bc30fda1f4c1868edb1fda19f46008c4d1266091475387eaa66f1eac99b52f98b9e4be2861d0c3107d4be63d592f9266e1dec4da8abea66f1e0c4da86bf185e4f0298fc395186625d44f552f98f560e5484789b50ef641a279cc73b0f5e2a1c79c924514224b5e6378c2ea48b1ebc34793cca28b1a342ce88d69e731ebc1ca83091a02423c79c8a109a0348d4680505f965e12320dfc4d70a3d06f67dd8628831306f40078a6903122b0c0a68ad10db61cfc7ed4189837a003c53483950c322a7c5478acb13c625742d3914515aa0534568924515b213043d486f10e361c643fc8f6714fa06244ab81cb037e28140658c33108a211c5f08f2d166e1fb4408886526220cec33b81cf0b964bac64041bf8b3206fc31b4957879623f429a8bb8911f3ac419d87bf1dee3e7a19dc6cd20bd06f60078acb153e29a4184888f14fa11542d38ab9151e268c4f1895d021e255c56a833b0d3a4b5c2138b730e5622145bf8541018a05dc0de52d79bee2b0a8d0c39523414b2e89492ca89df1ec427748cb8a5a232a396c0170e5946de30191b6a2ab02548aa517d8dc64cda8b6c64522f91976393865c9af70c046bd5019866603fc07e916c9a33406468c4f07a63e3c1a288cebb0a212f3e04a8bcea59b00849ea4339a0320ce2485cc371215392e7258072a5970d749cb44ef8b1a13ba396c3010e594afe17b92caa45348a49985155804245528b2cfc722c9264630489909fe317247f8502f85ee40ba905c2d92415117e8e1845e870f01c41c35173835245ca8bec75922f9) (ReplayFast.packedGroup 6 0x2e447e413f80960d7409f934506520ec471081ff20c612bc7d68e2d22ce16e209fc75d05f60be473088fd027e12dc0bd85b886e329a45478b61140a0d74565810f11950b1652983b71596268c4f182eb26f2246c3fb822310a20dc437f82c4919729a45b08a0515aa276453e86d3009603744a988a58f160c8c45282690112257a223c10f138211b404584f309da335c24e806f088d1d064be874122ee22942da878b2686232a4becda105ea476c4be832710ba191c710878126411b4e36982fb05f240c24abc7970c0a181c6f591290d2e255c1a985a1009a2c3c7cd875f1cd24a22587c645187a27024abd12905ea0d247b6919d1f5a39aa452c3b1274e38823a0c2f512ae0f7c73983490212232a38ac3cb05ea1b4c38a91770b6a16dc29a84b511fa46b4915471592ae0f7c62146d386520c9c0ff83b11c42255c9d3447b8c7e1b4a1a0ca551446281c8f2822301f2399216bc18905ae298c9c98a63146a1e946d08d4085af003c0c4834114b6289c52f847b272a299c16b8e7714d62ccc37d90f1176a08640778c851c010b5e00786050c0e37041ee90f105ae2be223dca5b14be26ec49a800f0b9e28fc9ca8a6708f629ac37d83c30f22243460b8d0d1c02156422d92ec88f74e545338a3f001e173c23d8a0d0e2a29843d283748e2b1e946d08a650de6123e360901488f7297c1af847b0f4a381a23dca6714b6296453089d914ae108e3d28c4686830624211847b091e4f64007847b1cee2ccc3a08e790e2a01448788bb50472005c0f081dd068239a406e8f3f1fa91c5623d800f1cee2ccc1ac8c431ea643c45da8219034e2cc48e180ef0b9e156c45587ed0eee0e140d38e77166213d466c801f0b71123e0c4842308f64f640c4842308f63d1c0c4842308f63d4c38a848f23fa3f5238ac7150312003c211874108f63d4c73c85cf23a60a9c4ec939b114a2c3c1b091070d7e4e8c3ad86470c8a25f40698b2a961f1ddc6118a06914b49e432e87731b32293a38ac18908461d0423d8f53114a1c547a348a586be003c73b848f041a41f411f826112be0bc419282ab0eb640b238ac189001e108c3a0847b1ea60a9c38a846f19b21ddc5038c23158911ee3a0800f0b9e181430387a5114a11ec3d28a2d226631dc4a4c3dd225111ee2e786050c0e1e9445285a717fa36841ba8c771e7211ec53984a51292273c58787f9156131de1ba8da105ea0d5429b88cb0ebe4a843c38bc9030a039a23dc7a524aa3ce47bf84a525960f7423d4bfd8b9e181430387a5114a3dcc4ee8d48914b22945168a95153a29146d0837515362a5c379886d0d8229bc80a8c47142522965fe8a311b422292623c35f1c652ff65fe8da106ea311c29b920727662d844d5896b13d63e3415a87f6988f0d7c3b58693094a2e546804bfd936625cc51c8f73144a0ad43fb8a0916c227b43b89337145227645194b6199d6242e67f8ca68fef0bac463885110a6213c5d987ed103a219c5b6890b18ea37d23a0c741272a3d4a3a0c7ab272a26d46a44423831228ac8dd8a85001e18143038423272a1e945468da106ea2a2c54386f30d821fdc3a083dd1bc643c23a0ca430e8240543498a108fef2a0453692b708aa31da3a0d23516c21dac4fa93ef06be213c5088867220906260c4802314d21d042f88fda8e83008c54f8a691596278c4ae81890b9e3f6c1ca86050c0e37ac15a87410ef62b4438d863f0db64904929913711fa028c7cd8a53076e1fdc41f830d03d23d0c581c09b0ce11fde57f8c1318e60cc42ac822912951d561ab91428e83008c5478ab914d206242d38fdb0e82173c7f8877b0fed1d063d3937c867b2b1436d8ad282af055c0c340238312008c2f890c50312008c2f885ef0be6173c19e8a5b1b820ad45358a5906121ec43c1878705620ecc0b581830e82295c61b88ab0fda1d545fe8a668eab1afc52c873b0daa298497e8c708e831afc3d88a6b137624d44bd85970e8218f453385010df63f5436d8a610e6223c447688c91a1a2474327833b198a24647a8433d8312008c2f885ef0b9e1ec43c1878705620e4c1848b450766060c3aa91bb1606147431e859b27b21ddc53f90c306792c0e3d885970d7e1ddc7ea86db158a30bc511877f8d261da23aac7b10f061d3e36a8fd48e83165c81c433d9866281a0e7c7550e821d3a011c1890046298c9c98a990c0e181403f8a63072a2a2455985cf039e1e94564833d0ef63b3c563433d93ae298c4a8899727be27fc7f887a500fe0e541848abd0ef62b1c4ee871b149a1e741db833d00fa0b2c8d483630ee229dc28684271bc207a40f881f904be010423c888511062dfc6098eb11fae2c0a0e7ca89039e0ed41ee8a4d139227fc39d9245228a2af46c68a1a88f7004400a80130dd227644564423802200549a441cf8f561c5c3ce40238312173c1848ea70046296c5338a5f039e108c535847b06b61dfc2478fc71bee3f523bfca6b14ce169c6238cd9279d11ee37d89bb126a28fc1e18e81121a213c60b8c7306620ccc2ac822b0452488a211ca670b9e169c3c686050c0e1e946e082b5084628fc75f89dd245e367c8e0442394b6296423d8a611e624cdc9178a57141a22ac22a842288f726ec4bd89d914ae1dc4506822316ae399c37986fd01fe10763bf8ae6839f299c18481cf1cf229ac23d841d279e123c67c91aa883b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3040878a81151224f44e18983150a2a1c5488a8d0bb61bec7fe846f0df2284463d82eb0f721b343fb886711e2243439b89190e163eec0dc91488fef1bec3dc86cd0d960bac464882f1a1a194c15d8bfb198a0ffc215887910fe1fac02f83c70742445a3dcd0291a4d1be654686fb0bb6270c49e86930ee62a2c0e8890d101a213c6868bfb198a2fdc22c8219048a290c17e83590ede0d1c1a5859d07a603bc4fa912d037601040924245878640620e8ce810f22290c1da82fd06b245c41a28349188612bc869803a8183168408787a50f061afc5b480c1157e2af45438a97156228cc56086f3048e29d41228a1919a623c4686867903a24c02122c7a51e721dc4525875113f9030608787a50f062da435f85a106de030451b8b25136624b451a8a2d145628c451c8c7114521be450490ab05d6405447888f9144a23244068d0d0fa63afc32886c7120e19e44f6824518fe3d3c1d146f9946a2c946388a29147224b44b989b3146e3ce43b88a2513da06ec2b18867117623c46e28efb0e620ba417185050dee172478383c11f751bde0dd90271f76032449b853e8ac703e4464880d182e3434327808f19d6179c33c842101864dea060c10f0f4a1e0c5b486bf0b42169c06041d184320bf41eb8ebf1de62f247cd40c1870203043d281d11282271c4c38a99153a2a6c436908b14de43fc7fa8f390ee229144fb81bb0942219c45d88f10e661cc417482e30a0a12942e487871f760e4c2b144a58376032c6418625101641840938193225d128644e880d1086185a0e8c0c10f4a0dbc44488671176238447884a503a22b1c2508a1b05d63d3469a44a18f4a12842e385c90f7229dc2868d05084e315439c86f10df21bdc46288cd05d21e7457f8b711dde0f5c6398f688f731e9479c8771149a27fc3a8c9c9114a486a250c7a5094229dc682897d1a29128679c8771149a27fc4658cf083a31e9457587b903a21d445078a790de63fd20e8c9570a0a142c04c8b030c42186c2e48787072635643798ff50e66359449482e908b2017c3f388931076128434f81d10cf2234c5ec82e304de000c246475192ae2c0c81387511d7e1fdc1cf83a112623c447dd9067212524c601389311d4224a24abcdc30e621bcc50e47f7a21a34d417482e305d624a45878a1c8f732c0c3d289570b8e17243c383930f7224e453c87f70de60b8c3994aeb8f4a2bac5ca497d8b9e25f23fbc5c90b8e2c0c4df8a790de61ccc39882e90a0a186c3fb47b9848211bc79c87711a6a0ba417187b8960700dc019803517811ee688687b9019606ec72b8bed0f7e1f647b780490c5241a409384b3101203dc67147b993de24943dc8bbc92af1cac81387510ee224e44bf89bf12ae29e23a8d0271606226444f8b59166e0adc9868bff06762ef40dd87510c552ef64d58a01161f1bcc259873096072e9c62089ab140225ac4abc6f30e661cc417482e3096512963d28ac90f0e0e4c25289571bda287a252c7a5094a29ec575c5cf18e225f63788afc92af3ce43b88a5114064384465c9c9114b173c6254889919222744218887182e3e843d28d270c9e3edc32888890a76428a444cc41165e1cbc99989af0ee226aa060c7a515022a2449e8983150a2a3454586f3018247ec43388bb11e21ccc39882e905c64adc79c8771148627d471287510f0e0e4c72b83c11f7605dc6f48c808ea306ec81386251f76173c1d087510f3d0306686884f101a2a0454289c3127a2a2c72f86f31a762c3453691fb08b6116479c8771148627d46398aeb0376030404748398e661cc417482e30a0a12cc2ee8ff10fef35943f3805f08b220ec44984a10d3e09bc0e880030cf22ef424644b38a0a1bcc5738fbb107221bc0668ff11f4230ec25988990d3e2d640e88b0c8e831d04182816121b10b862ce869305c11dee25b92c68e831c6c14192670c8a1c5625b86bc8da7359422d88bb11e224347bd870b12321fac6e98c4c8b43043c1bac7af20a10dc64278c1718e60cc419992310ab10d163228dac85af1a3471142c9814e0c32132c2650592289a132c2650593003c2f887b1058b36847ea4265801e17c47a9410f85ae29a40878fda8313083483e817a827f1b6c97b8b0323f9043e16b8189147629a409f8375021e1e4c3bd8ad10c7e1b6c9d1410f85ae062451d8a69027e043c8fe834484431ac453e417b84d20994164823e827f0b5c0c48a3b151e29a48a78ad515722b2c4d189e312ba2a7c561877b15a204fc2e785d90bba043c2d0837102f60b1453e8a2106a61434213872b140a415c8e4822116a22b9c0fa8ef68b432b545348acb1346278c4ae8a530b4228849bc891b109a21441cc839716fe1fb47588d170f7e4f5a2d0ca6914a60edc56a8acb1346278c4ae85a106ba28140dd8ca701f2111c426885110a6213c06180c916fe1fb440e88671d6215741fc845905d2089a2d0ca5315aa29a456586d3017e111c50280dd12a622940258a7d08aa109c4448b72888f06ec6538c5b011d04fe16b8189147629a43bd8ad11b422b0c547914f15aa2ae45658a9f13b229f409f82f512ae0dc616b8189147605ec16283530b4201341e58446858b1d040bdc3510e2904fe16b8a8f15862a7c0c48a3b14d2453c56a8ab91596276453e877b15a236845298b61140a0b1451083710c0a181c6f58793027e034c06e89532482) (q (ReplayFast.packedGroup 6 0x274c54b8ab123024d8c560829d14320bac25288f1121a1ccc3b98e810f221afc55f8a4b076a0bf48b88345095e4c9486988ac894b0bac7f8889d1086305c68685591c12129448789111b0e22fc3998f7b1db61f9c47287730da1129622d89190e16252c57387cf165d0a7614e890d0ee63a043c88abf14960ed417e835922e2310c1a28349068e12bc456926f11950a7654b8ff113a6264c4a68abd109e305c9ba8e010ab21a4c077845b08b2091452582fd06b21dbc1a4859d076a27f43c881bb20fe17ac48985c71c7a1f4c1fc40fb8bb6359422c845b1192227460b8d0d067637944478fa11c024c4c70487e315ce03ec3e041b7836e18920cac6f90b4203040ca8941138e261c54c8a9515422a7437d829d0a1a43bc35f86cb0d9a10744648c49066d107645d88f10e6e0b8c1f785e10bbe2b9c9838e3c87df243447888bb07de18a219bc4270a1a232444e8843110e2d445b9847903e2113c29e85c91dee1e2c62687d907262c248078044853b16840ca8a9d1532030455086fb152a1be4087829d10ce23c4486833721fe284c1758d990f721cdc52286bf05fa0d1420e83b5222a1e4220ed171070b12bc9928384866f2a545508a6f053a243420e85df048223c445d8867153a2a6437d8987138e13340dc85c9074218ac17089f7066e1292266ca951542177c2f08a9d15321bec77d8987138e250471e87370e66187c3668fbb078a0fe220eca9d15322a8437d810f0ee63a043c88a9b148a0ed417e835922e2310c1a284af070b434c482429d953a271c4a088c9105e210c19d829d142607dc1758de5049e4c143df87d91a36011a14eca6f04821a4c9fd8a95138e250425089f6832b1be4060829d070a25444cb8ab3159a176c7f8841d14360bac0ca8519117623c42668f7b19621c0c38085568a33109c0fb904c832b286c17581f7159a176c7f889d7132e25440ca886711763dec26687030e02155c32888c5119a233c6098b8f102220d45cb824f0d9e011c0658519005e3c92367c9d7132e25443eb87d90fd61efc0d9839f24f9155e36687291dde06cc31444cd921a23c417585db12321e4439b8cd3078a1b347dd419585d607dc464882f108637940ca824f0196011c80987d8883b2acc56685db1fe2265c4a88241083a143426688bb11e224347bd862903660fbc38187011dde0ba43668cb087df1e441f78736899b109c464889d110e305c62f854108f23f5c06280450fae2c240f88b50883b2acc56685db021e29dc3b98ac705c227fc38480f901de23845264385821e0e0414e86f90182043c58184cd0d9e0e142ed86fb1fe227642ab88bb103e1b4a1c2c38508de1072367cba717162ffa2abc8c9105e2ffc2ab86319e4e26ba2abcd0d17ee086460b8e0101de213c2ed86fb1aca116422d82450aae128450589eb05fa0d6c1a5455785d6155a20ecb0306de169c4b089e714460bac2ab886711e21b3c34e86310bb217743fd86ff08391ece3d987be8ff70bac3dc87370d7e187c738463185d6155c45d81f716063fc431886ff0dfa1fec6938de506761ca43df91cd0c511fee46288cf182620d42ac8675049118c67f882eb0aae23c43dc8efb0d9a1fea2abc1f7119222744178843032a223c12780cb0aad133637c829d1606030408784cd124a22ec1c285db0df63fc44ec881f12721b4a1c2cb0312c2279c53f89d90c6217642ee888511062f645bf8b59111e0e147f78830924b23244438c171a1a2ffc9998b6d0c6229fc7008bfb17ee03bc22c8219167e1444520463188aa2dca266c6f9053a2c0c060810f06de169c23784cd10ce22ec47886cf05c218c42ed86fb1fe2207c36987d10e122492318c241160625844f38a07019606ec49485d90bba18c437f8ae70fd61f5c0248127101624c65ec8b7f111d18c62ec81bb16063bec25286cd126217241d08630926317742ec81bb019631343df87eb0fb20b8c0248737024e186c641880a894b1cc4399861b05c61292494ca070e1203bc07c8a5511c30bf41ac8511068a0d2416a8233007a20e61ea91f48e134184800855a8d9f23c4581865d1f7a1b3c2ed87731fe2255436946cf91e219747de8efb11c22c0c4b08ad30d8220e2266c46f0482043c4648c1717fe0b8426685db1c021bec0778c171a1a2db412086770cf2086428886cf1d7623cc7de46cf9a1a12849cc451185fa333a266c9e70942281a14ec6f9018216840878ac91a22144450f81f7053a30dc86e8b50853b2adc6888ff113be256456b8ac90e12219c45d890d0ee62b3c444879112520a7436784c7099a1e12494c1f71a4e37b446288cd119e0e7c6098b8f106a2e5c2ac8eb11a3619d43df85571ac522261da92bb05fa45c41a286e1095e4c94869801c8e1307dc4ef8959119222744178843109e305c68686531d6206547008cc50842032c07782452026280c52887d906b60bf4023834b0432358a288c5a101821be455b8d111fe22b244ef895915ae09044448867117624343b98acf0a22464453d8559084e141c45388ab17b22dfc5e1864f16a2317c23a829b210d14462d080c11a222b2456b870b133e256455b810f08de24a43c8870905c2280c0dd8e571f0e0e7c28849298d260ed495d82fd06b21dbc8b88349068e1674257926f022e232e11a91f4911309044ef8959182e30dc53d84a10d264fec50146f98b42) (ReplayFast.packedGroup 6 0x31c00488bb11e22434000829d06c60a5c2d085db0f220ed421688ab0fda19e410c847f259e290223fc2fd068d10b6087829d0b42176c38589190236192c7db847f11b22dc429d8e010ab2116c22c87e50fde201c43e8101018a2cbc2a085c70859132e9678a7e88ff3edc08d8241052e16842ed8e011232156475d870b08b60dc603d87e50cf220a4403822d0006040214bd2cf26b629fa0e8ce3d0e6d0006120829d03fa032c0dd81d11132228c5ac8c1310262e5c3808fb70002418409380f300921f5c5848679039a346a0e8c1fd0376032c120864b03a222ac45787ed10261c043c241fd940e176c3b9879114020f0c31f851913dd07465d382410c96074406581bb1882317c2e3873b09be07f446c8811024e024c02488e10fb23a3477b861b052e34420fec1bb01960904325870111c210b4093887f1016208c5f081fd06e20bf41ac85190cf20864288834725920f4c41c43719f6e29544db85db0bd61c2c23f41fd9a0630cc68d839f03f9074650385db1d02132a004c0c70182043c36781d106e228f460b8a310bb630dc514892d12e626cc3938d0d0c96179c5048009116627b2004cd0d1c120bac60b85db0ab2116422d8c371c0220bc44e81bb01e617ac2e6891f0012093408e85408bcf305c51885db186e28a43438559089638040778d0d0bce1be49f847859882317c09385c711c1179e1b1804b0b3a389c806849b13d210ec045851e8b4329fc61a8a548997281c4f78e0105fa0d6428c80ef0692190432183d307aa47d445a437186e212961c0810e86e3343406386cf03a20304087836f0b4e1684418864b0fe2129460b8fb7113a2e9c7d08d0d0e02221c41783710e06132c29d82eb1c12171c2f381f3161615020f9c7d7189a011c0f9824e8bcf3434421864b0e0210b443f8edb00bd14ee9998c35136d132e68687031c120bac60b8fb7113a2e9c417864b0a7a2cbc38087fb10422c243e1805703661f5c4038047020209342f3891e86e3305c7db889d174e3e84686884f0c9631cc68184cb0b8e14ec2a080c506e21f3c1118eb313cd0dc651189af06e1132e32587f1094a305c7db889d174e343429e8b2f0e021fec02b850b09961f3c47b8a23117e1e123f8cc171f6e22745d38d0d101a032c0dd8c4120c2317c09385c701e61c043f88c3717e6176c51147f191c2382400444a5913a305c7db8ba7140e26ac4f585db094916866868831021e030406381d11196343460b87f1186a29fc2d08e008fe3030406381d1021e232c3f882e114811fc644e8ba71a1a221c68192cf266629fc1b8c5db07860dc229dcd0d1a061c0429d842d001221e407e87f1102a053a465c2411a1a203444e864b1196032c0dd8c4118be049c2e387011062238602493670859232e44e8ba71a1a305c4278a071356176c700855901de116c22c82450df227ba459cc352559223e22a8e7e90432c2443c80092272142c6af88f68fff106423a47fb8c9600247048d030e07283c61a8a0a8e03116433b46cf81821c0c0878381018e074460b884f113a03045d387010d9d11ee340847a8d9f031c60b8fb7113a2e9c0e886cf1a1a2034060864b0e76280c8cf93b51a22287c62080f3186e3a3470485c700111f3e6868e09109e088c639867f06620efc4a547038e7628e2367c1d10182031c3678c17109e22745d387018e76277c56b8d11186e156453d845b08b230d41228a508d9f0744060810f0e76343460b880d1d924ed42d0c0ef0df10746060829d021d065630383db0f3d031e060810f15120654063886711e224342d081d0899b177431441d1950a06540e88a1105d61cdc95b84cd186a290c14e935b152113365428a1105d61cdc2858cd31456192c93f829d073e0e843678a9083a32a140e884cc818f03040ca80c7021e2a242d0c6fb099b0a7454841d18bb61dcc0e88a8a818f03040878a89032a210c14e8a9124e629b43438a850bb634344278a2b0c96031c50882eb1c1213343808c350b411c06521929f1d65168654285db138624f44fa81bb0b420e7c2e683a10d9d17362858d891f0d168680783fb10c6247459389190e16252a266ccd30ee623b4545891d0c7e1b6c74087910cd6290c1da843b262d031e060810f1512065414e8a9124e629b451585a1150a27d40dd85db1a1a203432580c7099a17343678c8101de03e452186f998b21442367c9c3127a1f9c47286d10d3a38722e6c6c31f0e1be454544cd8d8a367454586cf10c5031e54289f5037649cc53686871086203426683a11902031c2ab80f9062a049c16e8a4303d2010465645a1952234344278a89138624f461a8a43198a19dc22c8244899b2a142ed89c3127a169c4fa81bb0b4213341cf805f116617343128e1d0df322dc367c91d03a1133654285db13ea06ec2d0855705d213322d0c50b1f0e23cc39844cd84822a142ed864b099a0bf41ac934b0fea38722abc7331b2a0fea28ccda506b24d2a266c9c3127a1f1c3ff87e71042305c427884314860c3418781fd1ec608a4067811b18b90a763d290da832b1cec54640c1821e16840608195136625cc4968a35145a28ac5188a33147228f47a585db1aca0a7445d8f770da50a7622c845b125a26cc60b8d0d1c022fdc0778219167e289417e8511069628244c293131c1217ac97541958b42030408786f9032a2b1455e894d1326))) (q (ReplayFast.packedGroup 6 0x5845d885210e3e1c946da838b058e0a7c301916904bd1c7e879878126151c0e594803d010a1d8489646f98dee14b43af830309c61d843b28585009e05ec163821500da1b8c909934f1e7e12d496c82668def0bf48658359068a191c367871f02c204441ea8bb10dbb01f41a546cf807600f41a545b1884e143487786cb0d9a107444e888712f211e22d0c3630b1214b43b7869309c636a41a286471652041c0b085711762119a271c52d06060c145948469896e02e481f895287ff16242968f55021a432c2ff8c690ae1031e06382918db643d2101ca231362281a063c0c70c7e1b74257829123860dea063c6dd26490006087800107fe080c5509211040600040879395018e1684271864508d1168606393950c8e16c2234c9050a6a1732101c001272a043c000820307ff0ea4590420387fe168408780010752440c1018c0b08d21afc26fcacd15ae2954511865d202911a626f83ff0002043c1d491030406179c2d092c3002e0bdc60586bf197e4a6c0f481d71c2a0ed464a86f684070ffc000810f0752168417282f706aa38bc192820303ae07546ae8e15071e2d9460584d3076a4b842d680ef09ae13fc225855d1156305c3f6890d08d22b3456b8d3b15a511a637a853b0cee45d21ffc5a109be043c00082f707520ffc5e486cf08d11bde2ed853a8d9f168426f83ff0c92043c00083a905ee0d7c8c3832703d2082495f8c0b25aa30a435f85cf1cee336408d8e5927ee385437a83b50f22466c48688c5182e19449ba43ff821e000417b92df021e00041d485a109be0bdc1ff846988d2056494d862184260abc60545e795664e9455b453b8dea1e42234c2f7257e0e3c038806d10ba4a921ffc10f07520bdc1af9187064e08241ff92bf18161364269815f1852135c23485b30a762caa234c10f02be14cc7d685ad05c211a22d0c001272a00042d087a51b41168608780010b421d6432286470b9b0bdc1d485cd26be391c01e8085010600ec6d845cd98161b8472545a189be043c00085a10b630a1400b82f707523854881838f02b2254c94d920d2645168608784e3000114ee748861489c70bdc27183a90b4232e4192836118521d7c1a2853b178d168617b84e30b42084c157920d1c8d16861d482f706be08241939347181630a43708e4b178e14cc29dcfad22e60fa2271cf9b068a00f492844df821e0894000445799a6283a1ffc3a700e6056495f43f1a1a623ea1c2d1c711a2334a148c63f0dba12bc9534225853a031c11283a918162ebc37586ed02b235745e3902f04fe0fa40d4808b1bcd089606383a906aa0a4483e8c0b175e056481740c78db6302a060c671013619b2000c10f01820a740008aa10182043c90886db1ca202e41c290f28003030408780c7000228d414e810f159a0894378873b0dea18fc36d83f10d6908965598acd0e762b241128a4d09c60bf4172863f0db60d147cd85b107e312bc87a42258bb63fc44eb899712a24d6c1e1890d121e2444489889d1086213c60b8d87117e1f4c6398331066615647bd90e701fa1f8c1f8822505c61f0428c83ff0a790fc64eb89510fc615644cb8eef1f76115c26f86230f8214641f889a089c7293417e84e3232d14661fa83f90726188460d878a89c718fc36d87f50d6e0a1488c4001821e03040fe8000894b019400a8b31209241e46e5434197863de43f741fd8de21cec14e834115ae1bd431f86db03f90d0614e86f10c961bcc37d865d067a18fc0fec1fd0d6a1adc8f6827d050a2bba0fec6db0c7e1a1c02cd2b50cd5000600084a4801340cc1444001821e030414e8009121a03040878001147a176c3b9879126b628dc1da8a250c7e1b6c17e8f9b22e20d1499288c0800303040008009121a23c4087805903fa1434836873705d6288a02cc0010012243406380c1021e07f402c890d26b6288c17589a712c229fc19788f11176219c669873709c6281c1a081bb0c36132c6ce86f689c723c417587370a02334c35f86870b3a4ad46c0866b0ce6127415682a109c619043928038899b1afc45d88670c420a5e3c583931945016648688f11176219c02c8297099a176c5118a0719a60bac7c78c7e899b23c47de88bb10ce3fc426681bb0e1218a47c380330fa203dc2828e3d0e663e3c1fd44cd921a23c44f58a0713de334c3b9879107de0bf435f8a01076a14048b8843b26150a5e49c897f141e29fc4f98cd305d6176c48c870b03761cdc7f88d9d1f7501667de864b02361c0c2d08cd305d6176c3b989190e163dec39b8ff10a0a2c0c03d87eb11ca1b4402c8edb108207ca000c0c1021e000414b829d145241b451e42978182043c14e829689970efc17183f8852f0004004890d0182043c51e85db0ee61e4451b83c30c7e0b8428c8a2483fb1cec56b8d110ee61e444448ace800303040638009121a23c445d810f00020a5c14e906d03fa2bdc0dd841f08de3e8462085c70e762b5c1b8850d09990a5e087829d052d10b628681d0852f2bdc7d0906d08aa11bc14b8a551062236446d8b71103a21547f68c3718e6176439d837193ce269c4b08ad71c7a4b1214bc363023611bc344810f05fa3c143fa873b27ed000606380c10482002448688f11176043c000811b053a0a5c44c8b5918260dc4265414f9032053a1b8cfb70bb6380448c85591d761c2c3c8845b07860dc214bc10f0182) (q (ReplayFast.packedGroup 6 0x2ad4213896488af115c2478a7b1406287c0dd8043024a202c5ec8b5103d207dc7548a38891f1b044368415141e23c47fa88c9145219440f48ea888af2b3c53c8a01143a3b54213928521751056360886d08ad10465588ac1143227f453a80430376143485d888b11e2112c40692ff0ae9102e3b98385956a4ee476a8628862f0e1400041fd83fa2a420f2c52d1b4a0d64310831703ca17fc301856500ca144218bc5850ace31a420885110466021a0f2c3590c4214b46d285890b0a013c2ba8113166216cc20a808704664f2c89640ed818e03a4000852d01da079418b85cf0c0604542b8844b08164b0c247847f8dea1114486890f1a1a361c33b873d158d102e120840b159a2a445628abb12c2279c56b8a0715a607f432e886d179619dc51e88d311b22dfc5f088110c2d102e12086f5088a243444e880d108634342058b7d08fe2a245fd8a8c88ff1bd423f856b08de1f0c5fd8ab713be256451c861714051f0e4a889d7156627fc30b8a348ad719dc9fa447f8cee2af2205c6930cee4fe218bc52d1f8215ba0f2c0ed01d2031c17280010a5a0bf46d287c303ca19241e983170ad6102c5668ac515ae288c569865d1fea4ebc51e81e9192d102e00086490bfe01342968da505e611fc20587630f0606fc24a84d921c50c5e18b81e1069d102e24c840b138111fe1e982fd08fe0864167838907261dcc37a8ac7277219e44a38d5885e7173c8ca8773156a2b3c53c8a011aae28720f2c52d1b4a0bf47278411165207840f28ced08c64b8496e838905520bca3e1c00106b21dbc349862119da19262ff8603002646da310c2fd07a62c5a076c0c72306031c074800101da1f0c9618621091f2b3456b8a5514462b4c32e848e8c431f0c29687e507fe0bdc1d486490c420c923f2c36107fd1cf65648a1b0d82334a1ffd2c30dea0ffc3b98ac71b322872324c3a91c5d0ffe5128a4f14a23fd45054225902a293a076c0c701d200042968363183a1a4c1ff81fd01da0bdc1d48e2f2372461c59480dd04121cf460585cf044903b606380e900020d8c60e869303fa1bd41ff852d0fca03b400d84150816104418b856d01de173c7458445121a243c4278d8704ba1afc97a8d8b102909763c584db21e503b63ad81fd0dea0b94296864903ca33b42e785ff0c0611140098c69121a243c2b8884f1b0e03bc07685b91c6205640e2814704ba39ec1da83790f161afc97a8333102b292c5268a4914a221b452040ed8b9e1114486884f0b5e03b41c887f1076a0cca3f8ca4b149e1b0452847e580020d8c60e869307fe14b43af8303165233b42e787e5044b1afc07641fd959a2b1455d8ad714fe21b456940ed8dea11144878d870ee64bd2074c0c701d207f48c140e981d2190c320875b044a031c0008589124205842968b3b21a617fc2b284bb017a01bc07641fd81d2190c320875b044a031c000852d165207f42e785ff0c0600443f8881510320d944b384f901de208451e8acd14aa288c53f8a070446010c06590b890431114486880d109e1c0e6c58702903319042968643165205840fe85ff0eb6041c27c80bd1a3a1a1c09d90d31bba133c789481582c214b43e1811107a602f41c5818501d91fc600080c701d219042968643165207f42ff85cf0eb608943448e5d06b20d8c8698bad02c2434c3c58ddd07260eb433980ed03d202f407787f1147a2aec503830d0fa32fac8304703944a292483089ee888b14ec3b98e4c83fb14b4628856e81d3031c8c180010a5a1d7c1828da5044a031c22281fd0b1203a41c28603038e1c0c3e887e48e070c1418188f520f2224447d8c9911610e162c2936e83fb1114000852d0ebe0c1418180c70e06173c296875f060a0c0c5948da5044a192c3f286bf175e05642dc840d0ae203bc3f88acd15ae2954511833d03fa0e12403c8d1238d1fc637a87f124c91fee64c8ace8fe33a041e1890d109e0cca3f2d0eb0f161e1625590f28e0714b4594856d081a16ca222c0010a5a1d7c1828da5044a1a2422285890b0a03a4381936f0c06071c3c287d1975e0eb483847858cd61e2c21a90f28e07013c3448305060635e483c88ff007a23ec04288b5078644b478787651e991116344852d0ebe0c141818da51cba1da4594836301d2111430181c7022a15c4202866b175e1e0483844458a5a15b42b7840d010216ea063c0010a5a031c17b8e73068a1732063c0010a5a031c5448a8d15221bec3c2844514221c0c6cc8da514851f3e15682168b430b341334469821a2e22224c4d90891031e06380010b4211a23e1c2fd1eaa04341ad8edd0bfe4b8403444698a5a1c0c3af84690b0a138a381c6f70a5a1d6c3e081610e062ec41c790a91b691f0632386450eb62654594803d112223ec4588087007602140418bdd0eca0d2c91d44698f0a14b43af8da50bce352c6858469060a0c0c83c889111622f746cc47858b1214b42718da9068a191c594810702c21c0c2b78bb121521c922d0c0010b42111238fc5850efd1be628690ef0d961b3420e889d108638aa222c4450def2da43c1444580021bdc063852d0df21d6c3228647088a161459481610e061c946da838b0506180c1f44703a1e612bc86944458002031c37c86470c8a14b402784450e061d94594816117621484634871f0ae215b439281a705062cc2381c6470c8a1d6c37b852d0e06) (ReplayFast.packedGroup 6 0xde61d485cf1dd60bf400085f30bde17fc2dc83791c3e46543b990c68c930004308c7b10ded17fe29985350ad24a2497089208bcf00042d8c7b121b515ae06380008acf0224045877a828b0d8c72e40c78f621e1c3c183ad21e6135c5a586390c66456c2cd81c2800300040638601028a1eac58290170ed1051600080c70c02003c30087a515fa1bdc3cf819507ae274457a84f7028915964aa899b13b61f82283c94d1326274c3f044d5807e00ec2ba44cd8b0a3842262c10d06b61b7476e448f87ce4a32208c68f04b5031e06384111fa9031e61c80c68903190c3dd4457a67e0e3a208c375018d102e53b8705141e366452042e59652045470b41458a5a47c42dd413f8726378207ac3031f2103b63d7908e818f031c07680f5027e179c0a28a6b1e5e2b3456b8a55144640d4503414581ea03b409f80c7001e173c1b8890d1226213c3e983bd05ca05121e6c49b0932135428f414595664a0450d910513fd04fe07a80ed018e00042968589027e051453591e1159a2b5c52a8a23255e49e41b093c9118e0bac11183931ce61dbc562884d10a22f645d987ed1a3e19f4124925f089607a49219160828b04fc000858901ea03b4063800f0b9e0dc4486884f20f60d843b78145077b4ef4533414586e2244c3e9890d109e14b40a282e58df61ddc1464145a502286c5268a6305d63b2c1fc80ef035a15c42428144851b28346cc8a3e827f00042c480f501da031c14691e115ae49e41b0876f0d3218fc09f428d81ea03b4063800f0b9e0004146869905ca0bce1b08c1c85cb0dc4486884f239e23241de9319084e014490f428d81da031c07a800f0b9e0dc4486884f239e243c6c38d0d134a3a2c000858907c6180c29682f306c21dbc974861109024da417286f523d6143439887370d7e0b743c5931507620ebc26d81c5051a051c4c6814485e703b406380f5001e173c1b8890d109e473c48888bf1a1a269400085ff26d24a0c1e6858905e61b6c6fb87630f050f360288db2877b2a241e6938685e714342968629035a051c0a29237020e4b240758da900de06141838e51188903d607680c7001e173c000852d01ea16145e5833723aa10441b8890d12262034421884f1a1a1f4c20583bd05e62fec225857101de1c0a208ca6b1e5e2a448e58aba8817297c54289fb098a28c21dec3cd13ea28ac6338a5886e3496c3bb92470f210cde349825b86c630720c4c68906be062207ac0c71faa031c9f480c7066e096c007824101da173c1b88a6b1e5e2b345488961134e279c56b8a55140e29fc56281bb084e143431488bb1186232442788870fa6193c1998b7307ee0fe436580f508a60e6471e43378d1237da12dc0c7001e3a2c07685cf000216241b18c1d213e39747ea811b048214b419b8e73077a2a4455d8ad714fe2b1412d88bb1192221c68f8b73089615c44b6810711f5096e2868629035a102c4a9878101ba096a205c09b27a10ef69498371a4ae49d492c87770df6295c5308a3f084e143474083ef21de244444386cb0d9a22fc2058478866f0ef45358f2f159a2a4455d8961134e279c56b8a5514fe28f456283370dfa0dc44278887066219d45b94371872a219c45d8c0107ea141c7bb8e3c866f0e5453f84271bc207e456b8abb0a1a279c4d3896121de1afc365833710ce22ec4788c6518023ddc1b8915508a6222a1ded01d24ea495c92c87770779102e8aa8628877b1bec49a897b1376295c2d88a6086f74fcc4f64317862e2d921a6ca572176283218bc07d176907f6032912c81db031c7ea8001018e003c2ff852d01da16140f2834d1dd247841bd80010a5a03b42c281e5018e003c2ff834d1dd2180c32481fd18420ef49418411062e0bcc3b18c6f08150c5e063800101da16140f2852d001e17fc1a68ee90c0619240fe83bd18420c5c208ca2b17c6296218bc00101da16143b480c7001e180c32481e503fa14b42ff834d1dd20ef4610804d0b9e0bcc37d840b00a21afc4f881bb062e00644e0844b0cee236468688bf07de133431243178a5a1f0418b8da886f7000429680ed0b0a0794063800f0bfe0d3477486030c9207f4610872d0eda1f046d482ff165212dc1bd86bf082229ac5118c2f147910461de927508160bcc559440b8df6339c02887b9141907f62c2852d021a0d6c2b881fd0e5a118411b803c869b14b431f86db1b523e6c18bc37b05fe12dc59441e586b23842076c0c7001e173c000852d01da07947748699062e0d6c60e4317862e2a446858aba862f30841de805114be295c5068d5713e1079600080c7001e180c2ff835903ca159499781fd86960d343ad82ff06020f9c16882d90e2a02120f2c3590002031c076800f0bfe173c2968649046a07940fe8e7305ea2e441a281110d9d07f661081fd14d62a4455d8ad7140e29fc51e8395037614346198629117e211a0fec3bd24ea07f480e42f3a50227fc51a8f3514c507f63bb893512f626ec5318a57144e27c437d80cb0df1079608687550ae20b4416c8f7d18d21af2076c52d277e18fc36d8df71b524ba417f86710e862bba074c3591c0d031e06380010a5a03a499c80ed0b0a07f40f280010b0a162418b85cf088a244445f840a83cb031c07480010a5a4ce4076858503fa16240f2918305e6000429686f527f2104422b80ef199616ca22bc6f50002115c55b8a1714e6)))) (q (q (ReplayFast.packedGroup 6 0x1a7a01ec77b15a20534270803d0ef637ac1ec8ab915aa2b4400484e1087a149c7ac90b10f76164c05f8f8304d60b3c50285b9093e232c18280ab08ae2b2c1c986f30ef6180454f85cf03760d3c529808f1016203446f88671176328c34f48cb8a4e00247ac8593087a42c47c185b9093e1dec5028deb07b21eec13580bf0c022a7c55c8ad515a23d145fa8a5315961bcc3c586bf03761a7c46e808e807b180400485271eb2164c21e92fb1cd24bc485880bf0c0e18148af8bc5175e1e5c3ad86430c821c0c605803d069e232a3ddc56b0f75138649b84e0929b4c5465f86ef1b5622ca270c4e10ef62b4455c814d0ef642c405f860100122b7497d8e69140a0bdc3bd8deb07b2180454f85cf1c2a0b3c1a781bb14a6023c672880889c3138449bcef9001210e4217877b15a20534303860521a623f4879878489c313843bd91a489c31dec55c877b1bd60f6451d8601153e0024293933121624c0c2c980bf0b722d1c50293eb03761e2c1c98f450ad60c1405582cf069e294c6f4808e832f13840cb47bb8a4e152c85885931f061eea333c0130ccd22ce98a8e21203d13262068e888987132426186228dbf2d143c543138d2e013424b415d80de10e45cd4009801222cc38789650ef62534459809f0012149c49b8313079616cc2da84af02a6057403986df040a23f2189c77b15962b0c49b808b14fa2b5455c850d1166002429385b312a2487454f92d108aa28ec4bc86f10d4631e441888d311b22f845b890b10f1611cc05f8393062525e6459852712be16d249bc94d1166027c49b800892db49dc52b4967982635aa4b2c8b3123d257e0d087a2841f083c77f495982ba16ea4a8c3cb0b6a119c0cf891491ff149c47f85b4929b00244598947a23a1a0e3718682926f149c984921d087e4eac7a148b3a71e1dec30085f10c0a11ac2e7800914fa37ac55c8acb153e2b543a0871b08aa143460f84730832149c858933112da48dc2d184af01aa037c042895323a1216e1a9834886ff1e4c3cb86070a4e1d048fa80f5116615243af91711b5e1b8435c85b906fe1e2a004c009123e216a490ccd11061222e5299379194e4cb4510485b80121dec293885b0f4e16d42d98f7d111633b42ba857d0102067c0598905261225c45fc91de920b149c2d985b502b21e6442483d71c2a492c47fcf832161222e53e8acb15aa2b443798ab90a1a278c4d18527153e248422a8e5f0d8a1b0c44588d91a1a2dc445f88f108e63ed485d841905c6455496890b10c52107c7c185dd02363d72102c643040a19b2474cbaf00e61e2c156866c8f330dfc3cc878a91630f643d14009a71e00223c2c303002609fc3a483888013002449b877b0c0217c491485a30f0a106453e8a9f15a22ae456a8d8515951e1629392d1216248dc06f80d527762ebc32086430f162d149944009926e17c474586010ef6149c8af87970902002420c8ef9086e434c47a801d11fe24144748d851161002629390b10a96168c06f80d5175e1e1412e88fb010a16bc0044941997e3fea49bc77b0be21804496cad115aa2b0c3608920925339043c349258d7e248653e8a9f15a22ae456a82471595247e3d4885a9223036c1d248fb860615223c2cbaf0f161e1412e48ed85d623b44788cb114f923b6464865103ee28ea468d28b0b65232e824913326763e342238dc0918306e41fb43a585ee45ec1d282a1071d1dee3d2877a916b40ec1e6401f803e0d3a459c6050c0e00522d0c52726ca2e621f0cf012092246c6e043078032006c1838e6c85db07f44d685a080fb47741f0807d137909de13b82ed05b5222606a854e9073165429390ae905316445e548239a9a18a23bdc77b10431bdc604481988aa143432c409d92e21ae44b8809d0d791dee3bd860510b520562ca909e8fcb0d7c99547c398f2280c567824714a2415450f47c191a242ea3bdc77b1bae1c843cd86070f820044342477b8ef61e741ec8c088ef71dec3e0c5950017002c998477b85a60b643bd86848f773d141c646858a4e1a143c3800b1e8a15423bdc56b18111d562c8877e8e871a1c5b744418f923b7c108807108811cf63d88768830306040e247159696434a310c2cf0ad5002600483908bff09e41c745e79d9a288a1ffca9114fe28f45118a0700ce2b1202cc0590eba45c437084af0f1648542db40598ebe446c5a486e30f15008e0118159175e0162011c5b71bce13449f3400f804600042f8800e870716ec0b083830c921d7a132c0c7166217fa063c3590c41008e00080230bda003e063800e80470004011800104ca165c1ff87b517a90ffe00083ff0f62318a1ffc26500021c5439e85e7000209943d887870f061bdc3b883930d7e0ffc5628a3d1bda288a39ec00104ca1c1438ac5970f621e1c1d690f30a2e408a382c7b11e151c0e3208643010919263208643010d117e6cd845f0862021a2b5c305180d08fe896823f040238a44af826884cb0004011826516ba000213acb3b04fe09d496a808486f344f400a8011002644cc374807f223e23d2132c00106f2008e011826486f315ac2e786491dd60de42f380010f621e1c1c983a90df246f4381890d08891c0e6c988c91a1a32ac83490e118aa29bc5208ce113e51be62cd909f0dbb1a643b443798c9215ac2f380010f621e1c3c18f0b21e6134c1bc45ff85fa0d64288807d0691) (q (ReplayFast.packedGroup 6 0x15ac381815d14761d0456886f313c6268c4ae836f056a02343c68d651ace065c7f8845b14fa2f840118a2105d6034403d8ae710be09dc52983d105fa02841a7839301de09841fa4277a38e3b6c46c8fbb1dee3b42068c2eb0366034452982fd01420d3c1c980ef04ed03460688c7280072b2c56a86f313c6268c4ae836f15861b0400185dd0bb22b9c49888ef1df61cc439982e91c7a12cc7d08b8f11c5000e5658ad50de60dbc6b28003032d057617b83a902b9000e5bf8fa100050f867ca842c86ff1c5c5a040238d16008a137c009151d09b61cb87be82ff4bbc79f40ab8012003c6f580ab0e821804004810e827b1e9c4da40ab8c02002408793810012003c3008009021e0f641bf80ab027a0bdc3af817f204104f62e78acb0012180454f8ad515a21bcc6b2844b021e0f640cb8bd91ace29f456186c10c9e194420c813c82ff05845e3413d83d20f641bf82f70c0a00241d48bc719724ce4192878b02b2039c09e813b037e1252055c0090c0205fc5688ab91476043c1ec837f06de2b5456586f300122a3c2e78601153e3fc44f189a312ba11bc15a85a71aca112c0cb8b7f11be000c325826d0e12156c50288ab115e361c3f68855161a09bc52980ab07c21d7c082870284df116422d9025045231cc43c894b22723c82136c64b16fe1bcc6b2845908b6278c4d1895d056a03bc1f08a53167e03fc07e8b0d12962b9c46c88db1a1a21ec45f885511e244e4218853d04da3bda0cbc6f31aca116422d89e312ba229c469855b161a03bc10c8b3f1b7e294a001cad515861b0456586f313c625745ec88df16d61b24363800300be1f9c449883b04de065a1f0c2fd07c21d7a218c45b16fe3fc463980fd12962b9c0e981ef1dee1efc0b9862287c31c0c310834e86fb07a40bd40ab86fe1d6c83c8431082e127c2d784ab21e643d41c686bf015505fe004860102fe043a16dd2b715190af63c389410f05065e34f81970c9d05fe1ec837f0012180430282bd05b600640b0856b21a612ec7f084d3267219cc0bf892285b70f641bf837d05b50dfe3ae85ad15f63eb21bec6010e0624b216dc2db0b721d7c3008303010a12ac49290f485b71804302846b001216bc0ac875f06060df4042878b082e2ebc22442bd8012180434d817f848229f45688ad515721ac45474157956629cc61b8a9480134e3c004415387b61e8a0a6c3dd046e0bfc1a7403d8c6226ca004c14d007a0024264843902a60af40bf80170a4e2ee40ab42bd82a600242648439007a181c0bf815781b6002498a8e2120e6071c0ab895282ff054c00484c9087210bc01e8527262a39cc4974153857a054c00b8009007a1dec29385b5177247e483980ad23163f2c38d8579276205fa15ec03d0c0a054c30380110e821804004877b20e605fc3bd8601007a13240a986050c0e0044004843d20e61d042e784190a4e0c047cd8ab9147629a45618a9f140a0e540dd82bd144233dc5bc8974857b0f7438d87bb1c3e08d407785b90d660b6c16e827787f60986454886683bf297c63f89f082ff2ae451d8a69153e281452983b71979054e01e827702a6149c72a41538ef60024264843d04ee10e42178419007a149c2da817f02be054c041819f013e01cc4a986471f261e2c1c982a9055a1d7c0ef82bd06d209845ce8cb5247a488215ec09f0a4e164c2b788b500960af20bfc52704ee16cc2da84c9001210e4217843d083200f43bd81631d4605fc2d0878b0d7e1a8c2bc88dd1586373c244416380e61a0c0b142778ef61804004803d099210bc21e86070c0a149c1bf84e104ee23741b486a70a9a122c46587930e360bb43c3807f173a0e4c1f046a7817e1a9a465c42f087a106446548dd9f2623f2465ca69158623f45299241076e1afc244cb8d22f109de3bd86010992138401e837f001210f421786070c0a149c24486971f964ac405f827689c3002401e842f0c0e181430085931d46254c3c1809b0f2622d492080388993132401e852715da0f2c2da84e125e24bec46588dd23664c2246ec77b02be3d9a465c0890e82058a270c4c909c200223ddc3dd228d132630386050c0200f4004877b0a4e4cc4858859306fe48dc25b84af09924bc44a993148993132431f93bb030a3942264c4c9099e02fc189827784ee1a9e55c8a6914a62a7c2238a0484ef3e4c057875f0d5a1a9c3c58783030a3d141d98797002208d413b40af815e15221bfc37f0ded00f601e814d8be2247a01ec0090f7610f401e814d119610e495585270b6a16cc90b894c8f77053401e85270b6a1eec98448cb8012232c21e814d007a149c2da85b31bba4fb4045806d1a51232e004803d09c11eee8ae895e89c3149c9ae88fe829b00240a684e1087a4bc43cccbaf181513860a6803d09c2002421c84190ef62b445618ad50d822ae429382f70b664c9c7378ddd140a24144598d5b14a602fc54f936b171a202a270c14d007a1dec0048add140a2ae417b85270752302c7e990b1120a16cc9f582a5153e02fc529936b071220241da8d2484eb0f6499e415d84ea43a20a6c03d0012053421e815c829b00f40a6415d8a4e16d459d8159173505363bd8ac315a22b5436089e312ba002429385b5260616cc59d815d02b210642178ddd24961e6487988fb09ba356c4248389153e294c1da8acb0c9e1bcc4628dd915fe116480c40ab84d6) (ReplayFast.packedGroup 6 0x29f20f9c15f0b69074629684fb09e60e0c7054197872a0dca0cad3391e3d05fe27b85b282e714b49018e730d5a256426a410f82164292001c0090006043a0a9cb7f17c20b2429e41318dfe13aa054c2230499016662790988007000c01180ab000b00147b3856707b601640a940058e32001202cc15f241e016404186af0ad5001625a8b1b2389000e0048023000a043c0558849026245741eb80a91476098427884f70de22b5417e8a8f153e2b2c55c85a7000603443ac92bd0b6e05645d7825d0f16106497490f30cda10ec0ea8a7d069e115428680ef1d29000e56a83d715962b4454f8ab913c625744968ac3000611bc3608ff505c60adc5108733113e203c42288f10c2e34345028b0d06ae0864372414f90920f5c82c8720829305c466a40d18ebe05242dd40a9875238545e3815902c203448b781dd05420a22002c009021e001485a8ad4800f065442c40058156008c004810f0e4e098426e8a9f1596294c5688ab913c6268c4ae8007109a229c46988ef032e471c510800514760ea417b86f31a761c1c68187010152252c0b580a3230a406472c9340800b2b445658ab900122a3c0cb80ab00461c9c13084dd13c6268c4ae800511462e5c78180a88293058432440a98de608843838fbb15ce1cc436187be800b13747d081970de605cc002400789ba00240878acb153e2f645bf80a9029222ac4578c170fda1f4c45d836f00122a3c55c89a312ba001c38385dd03660f047bb81f282932b2c55c8197000f28ec3798009151e2ae44f189a312ba001c4288d870fda088472f87070e021fbc573887d1dee052489c853c800f28ec0048a8f1572278c4d1895d02922b0c0a783b5000a05ac3cc40058de640641988005000e1c041158f411a1a23c4110414f978e05643cc414987520bdc37989e31346257436090150ca228840f48cb9064a02fc1ae853f140a17240dd856311e20532054cb7f09ba2b2c3798a9f00122a3c55c89e31346257405488ab115e361c3f68855044234ec3838d0318e6252c1298ae681532a7c0048a8f16fe2ae47d084dd15961bcc087836f13c6268c4ae80ab0b4e065c054864b029e2884358826f14fa05241da817f10a2361c3f68221029a1c1c7dd86c303a105fe5f08b7f0de6406438088db1a1a1f4c478817e829f088c8e38af1029d09be51086b10d1629f20a7cfa10de62c341988d0d11e205ca054cbd90e4e278c4ae8ac316d60cec36380fd018a1f1c0a780a884c31c840a98f66844b08ac1df833084430ba4362873283e73e1c1fc82e91e0d05263d184f7167616dc324814882ff05bc7de8ba7032e0f840a690e70d8638f402f873707f2146443f861f0a7a3a3489c41739f7a2e9c0cb83bf15ce05343618ec4829b3ef45d387330e6205cc71e414988be05645d7410985ea042442d412b80220054333407d94fa109c56140238012003c0a48a6901560dfc0118a9f0a5a00245478ab90112023403e93b107ba1c6c4d6809f1af616cc0a684cf1bba103448a856d01de043450285a5092e01348948a3b072a1f44619407d80462a7c0f9871b1c1601f431f86db237d01f60118a9f03e602ac0a48a6914a60edc2968009151e2ae4044807d02562e7c2b68f1f095e161c0bf8a0518ae3cd498a8a3a825701f4055837f1572008c54f814914d2294c1db809f0a5a0024225812b0ade03bc2d984cf185a127402093911442012c50281bb191504ae03e814901562ae40118a9f06fe2b545348a53076e07cc04f871b1c160f2c16882cb05aa14b40048a8f0b0e281479a8a3b1ce623f40bf8c570d7212bc1308a21240a4de203ecac301562ae40118a9f06fe2b540a481f3013e002438d8e0b07961e6c044808d19da119c2d289150266041c0958135007601f49208a210d7e1b8c3c089a911d907ce0a491a482bb00640f9414981560dfc56a8023153e00245478ab913c6268c044808d0e820f6459d815d15a21e8c51d89ad05a6052417e80a1069e0e4c077810d2196281481090611586202c3608bd917c2320c327874b0ca105260048a8f0156057451d8023153e14b459d837f1572088444f880f108a3c0c0a48481044a23f20a4c009151e2b54565874115a21bcc296808d1676278c4d1895d01122b0c360886d1fea29f430b81f31e3e28142da80850896161c0a487851a7637642b7839311b603bc3f4830c844302ac529802307b21e8c16682d315961d045688a9f0a5a2cec1bf8ad500122a3c55c8d870fda08848e38a21090223f496a83ab0dda0aca0a6c08d11a2053404242618b0e120c133931506d105fe38d87a305a205fa112d2d500e21bb487a422187b2382c378808d01561d042968b3b011219dc22589150ada3c7c08a82250d2a04cc09a8d1705da28749808415143d07ce2308f1e832f1774784402381560dfc2aa80090046043a068c2f5068e4e7c1a7402384de0ad4044808d0156169c3a083d915722b54568815d1476000c45889ad05a60f642b5870302ba2b2c3a08ad10de6278c4d1836f0aaa0ad4046878d01a217742ec807b0fd6217c0118a2105d6065c43288d311de471c39b83d12229065e51d8a2105d61bcc4f189a312ba0dbc3c68b7f17c23e840cb8a5307a21b94050836d072643cc08d83f5097e219c4178d0d106207ca0cbc2eb0de6471c76d8d0d1f764e32011cad10482008c11040d187b2))) (q (q (ReplayFast.packedGroup 6 0x1e9459c87b10896098c30981a307ca10e421780cf06e343cc1f0838a819f2ce42e7848516ce112c1b88b390346149456b8abb147a29ac79780cf072a100c8b687cd10cd098e2e7848508721ec43d2857b0a4a3f2c24b8603017e3e0c77c826306e22b5c55d8a3d14d63cbc1ca8f0d08050dc61b8890d1a1a1ddc178ca6717f6298a131c4e321e64c3c22b83e881cb085412d857b16fa1dbc1ac8485085e11ac2928483170611f4072806d19220f3c7a2898d1dc6022417882630f161d7c3238cbe81cb120c1e780e4890715ec29281a7090512ce56b8abb147a29545358f2f194a2f4420144858af6117c222c48509110856245846b0af614943448693042a4564222849f821a12242a544458f621e942bd8525088a41bc648841901be035403984d90866026c594849f09562b5c55d8ac514fe2b34569850d0cba1b04876449f81ea1b7a222c7a50f6215ec29284b30ae215b407781070216173c24f84bb0dea1114486890f109e361c26a84e109d613246c58a4a89d7362c52444e1a5760ccc52844c9899232ca26acd8b1481132636087f11c9a0cca25dcad715762b1453f84bb1599127e0368953093e130604d9330893f01b44a98e9d0c2613d48be849e89771434569865d0d821cc447888c90c9e106483744b380e23fe483744ab8ee61dd455444a7860617fa24fc525060e48fc59443439d6a29aa10ad06f0d26122424282150af6149424587a50d121a4c3b184890222044c1a1856d05ea1ec464880e3093e38849268072893f0bd426c84330136302c36786131886023459943439ff21014606803f09b202346218c0b07cd085634984890d121214088821517063fe403780e581ca324210ac5250af61a243498971092e1224242811309161d8c3d887a508d6184c046854d0222013c072806f00da110c86f82f10036085412f83430ebd125e7c58fca891315ec2928488891715ec29287550eda20541ac845f090a12268028b38890b15ec29284830116069c6068b8289073b8c2a6446b8d1e1ebc778445f8a4a152a224c5950a56222220bc41715b110c63658e8e882f11bc0038431082e2aea218ca91113a003c6298aae882f2324562846f000e1ec4853430b8726227446485410616327478d4415982e35aa1cec02d155d0c4608691a68527220c609802c819f10bc3af9121147a3ca452a8a6b087a2b1420c846f0a72164420a869314462b340fb82230ca62fc41498d2b119e011c4268b970fb20cd418683110ffa02941ce80ce882b1644217875f224228f47948a6b0ed21cf43d78abb1e5e2b5c1ca840310ce210c7f14403872a319c2f382e1140d0f8618288fa87a31d647d44293918a233c57f8835172e0cd4125811d062106de2e081b68487194439988eb0526090c0fd438395ca2a8a1bfca87154a16f455843738eea2aaa176ca33154a2ac42de907e85bf12144d242d1966a316c9b542cda0ba038471084390aa50b2e3d282c98eea2b5a15bc073175e37f215ac75b0eba105a159c60f0006185213bc019023109be16f83b91e6509860f4865284a71e0c26b863c847f13c427e863a828f038c1b08595209e051a11dc22316aa345a0f9c61915423aac3ea41d1913e2dfc5e188b908f2455431541ab8f621e0a0cac00f06be0d6452a8363155e065439e8aba832b1da451e8a071522269c4b08619037616f48219201170e228c5bf87af0bae2e5c3e988b915ae3c0c2658299275905fe0f291110b2e16140078a9115762a846668aae82e70bdc193908501c60abc039414f8c7e1b6c0a784fb0e463df4930414f8c7e3df435a41358006297201dc7930f2a06aa011c56d0ae2182430580b500762cc438d854680131c642334007952208ec56240038012003c0018023000e1c642604007800e000c2f880230f361e7c38d8f67000613049d491b082671c6c9d8412b87ae1e7a055c0150022004c47a4023800e02ac01180030be204cc9db8989025504ce00184c1026642d43904133800617c43cf84c109ee2d3463640ab800617c43cf81a123622d2c979409fa3c6390a011c023000617c41bf93b68047001c00185f107b21e7a003c7a90005001638b936c8007002400780030a5a001c5768007000a2ae4001802301563d9c04f83df1c161bc4089891508962b2c5348009151e14b4099810f08c228148a581731cea28ec10c839501964b9c33d41338a5a254204fcf6714d200245478a53013e2454936810b034a12dc5028e0b02e6100c51d409f94d2294c04f8f6700122a3c29683b7026647f46fb8a3b021e3cd4502413394a629a41db844b15963d9c3878ad500122a3c2968ac302661bc433b88d916e22dcc53e810f08c228140b991a282673d9c2968be91c15034643380bf2129001e8d280058006008c0558007109214b4002817f029d001e5298009151e2ae4001852d004602ac0028ad1000e2b540ca848103e6074448a8acb01de1bcc06884a7096213dc8799329131a382c3928161020e0ed41448a05074a28ec1998c5b20c103462968481159607442b6891501162b5452985bb070603440b080811c161d6c78f8133026a4e7453e92e9047e2884110c7c11a2d07ce0558023000e001413040078f4e001a0cac00515a22b0c0048a8f0a5a2b5411081f3159621b40ca8a7c83e714b40f9422195aa00145688009151e2b2c130886d08c6) (ReplayFast.packedGroup 6 0x54006801d01d644cc175803f26761eb4032881d0ab6173c19a8851109e361c433879f0f360ed437883f90e6e06b47f940658446214c19a403f82c61ba430c800d00260054008803f00720de41e683750006273400980150022058c3748591120616f42ce8f8d01d644cc2e88b3100ca33c40e74379802a004c00881630dd21a1c45686931e020dd40758619056600343d28afd0f3e1c841da801300220054006801d0f061e1c6d086bf072642447b941cfa0fe073a1bac0eb227a18641598015002600443ba87730eee21d40558877128e003a0e7c90116ca3dca0b1c0eb2266004c0088015001a007403f81630b4244f20b1c01300220054006801d00fe14340758619056644cc00189cd005a22ac6c387a515fa1e0c37893e081d703ac0e785812676004c0088015001a00742c286e90a1a0de4481800f139a16f40b188910d1222b42138367986207f629e86cd0d9607420e7c0eb0b024cec2c48f8d0b0a1ba4009801500220de4481800d003a01fc00789cd0b7a073c26a8f00839f004c00a8011039e003401c81fc839f03ac2c0933b0026004400a800d003a1614374850d0b123e341bc89030ece1d940dd800f02c6273444885bd198e18ac7b9817d91762274821416381d6160499d85891f1a16143748013002a00441bc8903001a007403f800f19121352075c013002a00441bc8903007e2cc40328b290ae61d740b185f7267605f40758901132212945b284c5076a21dc7b98f351f1905f60b187a50ed903ae0b187a500260054008803f166215cc0b185f726762ca429689cd06f2240c2de85cf01d6427c1af8f8d20fe3dca075c32f00260054008803f166215cc0b185f72676003400e8b290a5a27341bc89030b7a173c3ae80391e020bac0be8f7306ca03ac0a081ad06ce073a075c0eb030a1e1a0e7c1ad038a3f9463283f90306411443b417d8026004400a800d003a0bac01f8b310ae6058c2fb933b165214b44e68379120616f42e78d231f1a06ec31288c30fa63d341fd4163802a00440098b290a5a179a006c015002600440068379088100360098015002200fc01c81cf0dd2176434682b3001a164424c843906ea21d429391f70a4e00445cc854d02fa058a1bac00d039e1ba488585ae801b0034824913300260054008803f0072073c37485d92676240c247859d1f1a24fc89e8003139a16f41ba448f839e1ba4346800f11ae179a220c1cf0dd21a340098015002200fc01c85d916621614007857311ae184a1e7c4411e01073e247913d079e073a247c1cf001a412400a801300221eac1bc807f226611543c3910107263dcc24788ad0a923e3440a8f01193607dc5ad454988de31f407c88ab115e1fb442a93731a6e0cca247c7ab163d0dd62e88cf0839f123c00a80130022073c03f868f1e0200348248655226611549c5837510ed123e00785e6839f004c00a8011039e1eac89e87750a91073e00980150022073c00789cd0bca44f4247846f0aaa1df443b8b5d248a167c3b445e5801e42ca0e7c015002600440e78549801e21d20e7c0150026004439d88ad1e02240c213846f001a41242a4933b039e16f4378853d11322d648c94549802600540088f0116ba21dc2a486e71ee5152600a801300221cec4568e531205123e32a91328883415403f400d801a11043da848f16ba00540098011166201941f38549069d123e00a80130022000c30044418022004c00a800d06f20acc2208af300061eac6ff910f01551106006913d079f1ebc6eb90b286f315ec2f8400d8f5e004c00a80111206180c2478359166201945b28f730bfe3e3406583792266003c6e88013002a00444818f01166201945b28f73007e1ba400692330d020f3c220861323ad0de630185ff1f1a2cc40328b651ee6155489e8013002a0044481807f001e27342f283790196004c00a8011007e00e460a84550dd2176483f933a86f3003c4e68013002a0044481803f007216f499d89b506f217662cb85d88c070054009801100061eac300cdff128627322ffc015002600441ad848f00061eac8a28b4f139a01fc3b58ec11e561ba499d8681120644cc2de85d119fa22b2247c0150026004436782fd091d17c62928b288bcf16bc4e645d98d1a40f22ddd0cf05621cfa2dbc5171cc516be3ba913c8b5b162c7ac42959b220f0c1fb83f9052a132c28686291ac218aa2d0c4551b2e2fea163c2c7053e097a177c2f51fcd073e0e782ef0e9915ae53f8a290a7227cc0078a710b7a175483f4567819214fa0c0c36105ea34fc76e819b0301158e28684271da618aa2a3c75b074e45ec38e838f08ae1aa4722451b955e2aec5508eab104600b228cc3591cb90fc605c83f089d7272c00189e689c71dd452a44e18526223a26ac2eb0a1a010c0dd862b117622f441788871b0e33cc23b86751f6913262c68fca85df146c03882ee87331dd4552426d873209b225dc8130249125e7028a90890716f4678447d871e0e240d08f1888d73cbc8299246888b267454944038786291a1e7c7b50b021da2131c873024d08562448c0d01163b8a0d1ca490baa291a067c57b042a1dbc1ac825b019e41bc21e8444819f033c83740e5872a3c3463240cf842a096c2bd8b7d0ede0d64242848b0f4a1ec4235842f087203945b38b390896118c131861307ca068c06783711fa9033e2428b6708c6)) (q (ReplayFast.packedGroup 6 0x406229dcbd916fe417a29aca2f154641fc4fc453387b60f6400a45238c16005226fcaab0ef22b3a262ca3913da28c40558a28894b2aec56b80ab8a1a02aa247c58d224e15347ab80d981b2020a1e5c3cb1676020a241cacd14aa288c4638a6a88ff0a143a3447d81c61532220c8f30e69103e2ea8a84810f2b1455885d51549021629a85330107020c04380850029102e2a985510a4a168a1f2c7770efa2a840018a92879f36ec3d1438780963b940868d07033a27a21bac033006a0c9619a897685bf1a2c79d429f802a17ec4f0409fa1b6444c2fb809f271218da132c2650f621e1c1c986f71866211c5c7829e8543160439e429f8a72003c7fb8a5705131df453842658f62165c3bf811b06120d943b6425587be00520edcf85142905fe8468a8c81cf47743ce84fd0f3d035e26c854a815b0ea417b8c630f621e943d780e7002e006413280ad01ae14ac06d817f064e24ec1aa80610ec61d94038854f1222110c0ad88b5011a0fa206bc26501ce005c06381db1852035c12a8953181509fe0dd856284cb039c00b83a904ca394412a426581ce05543cc425585ee0ea41c792bf054a302a0edc0e7002e0bdc1d4893b00e222ca0bfc0ad01ce14c40bf8c630f4a1ec417b83a901b634bc2bd80cf07ca4a8442e83e9071e02340598d8e83af0d54193417f81ce006400b8c630f4a003c2938b3b21a64bec2e68ef8815b039c00b82f707522f1c05683871275055e5008cf1149d039e63187af0f4a1ec406382f70752302c0eb800f0512055c1928327017e039c614806f197e0e3c6a386a90d4a0a14355885d076a0dd40ed83d504ca3694297840f0d42183427f82190a02148c12a8eab04fe2a4455d8aaf02fe16f47f4427f9a1e0dca0edc00f0ebe14bc86b8eab0706076c52a8a91155e120c50341db83b61dd452341db927e1dd44fc415798c60a240eb800f18161afc3d787a50f62031c17b83a906120d7c1aa80610ec61d940ed832b253602fc614806f02d601b465f838f1a8e151c14283b50ebe0dd429784091ebe16ac0ab89ff1532293449f8ab282af3aac0ab82438f221dd437d8aaa82af243448788c9113a20344438c171b0e4b948c493331d92055c9248d0f1d621bec12141db85ee0ea4157885d042638541c7847d04fe006c0ed81a100de32fc1f486bd011a12e2144cc0b0db6075c0078c630f4a099e255904b155d09565668775154d075e6058c630752075c5d786eb01c605cc65c87650cd2154a0ebc2a11816318c3d782f707520f3c0eb826704aa01cc37780e3050a24ea12acc63018e136426b933104aa013416f87630939099e6318c0b0d7e1ebc3d287b1018e099c37784d920de4cc412a8eab05be1d8c6078eeb23321bd490c840b0f862e02133c9530dc2038c6dc41d798c61ebc14f80c705ee0ea43b287610b220c940b9804f03ae21743708289059e099a1e7cc630542302c35f87af0f4a1ec406382f7075238541c783b503420f3c193817320161b8426984d90a4e16cc83793310b9e39dc2c883e90d4208642208abb15ae2b4c5668aa1048e29fa220c6f50a76466c48688b71a1a19e44ff8ac91566330453b43cf85ee0e3c0d0835500c21d8c3b283e9011a06fc1bc85290a4a149c84d900b0e8a154a1bcc54b0a9a136438e42a198161afc63187af0f4a1ec406382f7075201c403686e3054a1bb43f281731c2a0e3c13f804d06aa1d8c3b2815f0102149c99883e90ebe437c04688b5079a4b0c59c844b0b9e11fc26f40c787521e1c17b83a906c20c9c06e906b001e034c13f832503ae0a843d280c706f20224144895306ea1914039808b0f5e12b4690437985ee059422b83e91a8d0dd604380850106003213fc2f7075209fa18bc50d2211031e17b83a906c20c9c06e832520d6003c06983750542075c18b885d018e4d14144437585ee0ea470a838f07aa059218bc2f707520d8419380dd0f310b7e17b83a9064a0c9c4c0885d01c609fe87e8e1484ab0bdc1d4835f22064934193817301b6038c370902f02ca02240d082891c2907ae2de908282c727e43be89f081d73a6c7918efc815706ec315407f85e616240c0841b021a095416f8572807f0054181803f0f0901962fb809e807f000c13f83d9205500560068f6680271b6c31f8fa4802316f45c3400d801a44f401f933b002a004c00887730eee02ac3088876801b00fc99d80030f5a2734032858d0b36165c7c6800d00260054008890301961ba43bc80ab007222b421388a11a7230ea01cc6db0355003601f933b00ca165c374859b1f1a004c00a80110b1a240c075913316623dcc18b9049079e03ac8998b31062e412407c801300220054006801d0072062403f88ad08aa109c63e8e95114e22ac5ec87ed0c9e1ca44184065807e4cec3d6801500260044032889102c63dcc1af876c82c70054009801100722cc418481631f1a0d8c40a91a6839f11547b5416381d644cc3b6876906b21a4c82486e900fe03e422a855d115622bc3f68855106234cc1994065800627340098011002a0194252894280cb004c0088015001a007403f80eb22660bac01f933b0f5a21c4430822300ca03e407e80ff1f1a2ddc7b9816306620ed41df879d0f3e1bc42e781cf129607ac11d41cf9b9219fa0b1c0eb2266088c3d6885117661fb412481f724663c546db86e880cb01fc11180130022) (ReplayFast.packedGroup 6 0x180c35b84b90e4601bc04482d902ca483c9dd40138bfe1b6c00980b101e22d1472841d98db618fc7be801320061ad20c9c56d0ae2069c73e861309ea1ad20a7c0b5015e18fc3468da10f4a1d8c3b0814f253217fc3fa8da70ada15c417d9046816b1b6c34685251d9e1fd43d2906f0c7e10dc24480b512b60bfc0f181150d761adc044934c815f1b6c0bf8f4303260b6c2bd85250ede1fd418c81d9015e0f847e5860e85b718fc36d866b1e8637dc8f680ad1f45064e31f82da82ff1a2412d84ab0c82064c0bf82db8db63d0c3358435080e18820c9c52f00360064266858508c20d642b68571034e0b920bfc4ab0c82033c346800f0d12096c150804f05de17340c9817f05b62a2a0c9c68904b6033c150868d001e12ac320804f05de1aac2e681930d5e1314238877913f1131651c8b25145e28a42de850d098a14f445e84191b0e38ea238c1bb2086032c5558a710a821bcc28684190cd61afc39888f1101a343409384711a75064e06786890542003c1c18b7f1172228c409889f1b0e1a2412d80cf05421a3400784ab0c82013c17786ab0b9a1a9c55589451316272c4fc8a71145e1bcc83081bb0a1a02ac7da86291f2a2eec2e484e5032638f2353c4ab0c821a2412d804f05de0a84067800f0ef21aaa2e6c9ff154e2b245448ab314ee1a9c2de85cc85df1a240c4835f05dd1ac605f91f28d5f033c007868905420e0a2e6cbcd015512ae34484ab019e003c2e68df70d05173606786ad001e3aba255c0cf001e1a2412d82a10b9a18fc86d87a5092e033c00780ad0d561e943bc84ab155d16ae51785bd0b551ab638f87a503791aae34693b9156a28045548a370b7a410c83f8b7f0baa22e4569862b0f4a1c7c76a45cd819e003c34485af010608047a187c90e3e13343d284ab0b991a9e4ff8aa71566410c51a46a394ba29644f89043144d13be34684ee881f103c54146a18eea285234fc77d154d0bb61768fd480572624015800504a902f605e80828d1b323c3d790510e9e1ebc8288c8f0daa0bb60018682805700ac2fe905883531e740d4879a810f021c1768a868407080c51e4683a21e337453243bb80de33d21cbc3b907760e5c898461f8376187a0bac9e513ba309400a409f8f4a16040ba809e8cf71e9479840eb905e221c6c380ea8ccf1604951466194be27c450684d514ad19763448cc68cab190c10842f985f20bec041463ba19e0ec45d7873e81bb037431d464985d608ea31dc353064d17f62fd85fc8c631e943cf879d22ba13f415941758f5a390c2c085f707be1db40ba833f15ea15ca16dca6d001e2a0c16d877315221e944fa8a8503762a3449e89c3130618c405586290b8216fc2eb85d30f061e1c71e86bf0726155a318ca8d117a361c63787308c4318fc14880908c3f3c7405545fd8bfa0052182c3050105185633085508c1f18fc335866d0122248c27bcb0109ee1ada306c7110e260052303c7e31e6e41d203fc2f506b63b7420d8c0500fd181617b838e8c071d64300c6b709ee1aea269c7590a5e14b435b86bd09a612e22ffc5310a5e020a2f3c3d3219117662ca836101c2050a28dc08b011a0f9a075c2eb1b861afc075437195ae2aec0de8a7f159a0dc454881f3801e07cc259c5bd155d0dc655081bd14fe2b3422a8ad7157614341b189e7134e25842ca876f028a2b141b89331155e3aac28d802d036606e46b288a711561bfc37e8bd917862b9c19d8d3d0f7d0dc65668455083211cc442888317b2304c68f8029155d0b4695384d111d225c20dec6930bb22a442c8876f0bce28f42ec8a912222295434985910ed21ebc56b80cf154201ac55d8363140e03e425981bd26623f2c21c842f017e3e0c16883b506e106f655d81bb154203e44d38961155e3aac5f78cf1114e22bc60b85c117c221543e988bb202231cc87281bc8bb31a4c2f38a3d00d62aec29c85d906b20d8c0ca8a55140e161455080f90e12003c75545d98a72003c26686930bce01ac75585d88be316442f245e78bce20a454845e7815a29ac29c85e5801e3ada2ecc539001e1a4c03582e10bb10f362ce804b0d26469c713801913d2022c23683cc8bb32abc55d85bd0a724802035c7b100d517363b28194858b407455d41638d1e1a243b082c51b42166c0b18ac114ea2af44fe8abf1496115472f80f91f5d058e2aa858d001e166c3b080ad0b9a3f5439f87870d7e32fc71081630c5e135c83b85cf1b26109c32788c5182633ac95c45cd8b9a29c2162c6890ec2176405682c48bb31a3c2ec85fb0bfa252400645d98356166c0ba879f24161c642788cbf0c5e41da2e6c0ad0efa295a2d5c5cd0b5628cc51e87a50e3e1e0c66d8a288b9b16ac056829d147916be1828d088b57003c0568d548a8743541c541fd8df6143421381fd21dd0fa61c7838903420fa20f5c2ed03d615aa176c2ed13f907ae2a18a3903d628ba2a1c4270a86420c5014543819606ec44d85428a931dc485085ab06c616bc4df897f127229dc53d8a7114de1dd453f8ff1266e29d42a4884d117231cc66686250a16141471e886511a623bc2a3813107da3eec3668d348b5f381c2d784270a7a22645bf8c131172173461b8aa719be2b222e6cd15153916be54b8ac10faa2af22d5caa315662a545398cfd0ef22ac47678ab48ac7151c2a4cb7f0a7614fc35f8d6f02a5151e42688a7244a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac54580ad146e137c55f817d143a055c0d5823d197e00fc50083b507b60f640e18015227e08fc2788581089a2a6a0abc06704ce2b1c34686830f4a02cc527812b15162aa4056815715364284355412b8d0602b451b826715521a3426f87a502560e0486d8abf02fa287440a848b0eaa280454d8a79082a174445d838482fb0bac111823082571a0c0568a3704ce1e943c384ef0b6206ac1c98815157e1afc6f68a1c80cf099c34686830f4a02cc26f80ad0ef22a9c5178a470de604ac03384ef0b6220545528b571429019e0958683015a1de451782670d1a1e940598a4709be2a9c379838102fa28540338b570e862a920beca47154e1e9434688150916073a095c68304ce1de434687a50166291c0568a2f154e137c0958a830346436c552817d07021e1c436839314e21c7c3b88a930c6227e41da89c482fb1a343d280b3148e02b451781ab047a32fc4fc817d0f3e1e7488985cf0bfa3a7454982d319c20e4c1c6417d93f202b451787a5076a0f6c1ec81c3002a44fc278823f089a029e2c08a92807f1afc34180ad146e1a3413387a5158e276c4cd812b0f3e1e7427e86f122ba005401f82d30106436c3c38abf197e0e4c8798165169613641c8875d056a112c33b8dd911a62f645f08651061e029c05f8b74825705f4346868304ce1e9405984df15522a9c52386f3025505f634182670f4a05f434680b30ef22b1c5278a8b03d6436c5e48abf0b5e2a6c11d86f102ae06ac35f8c7114f21a4c035423d85c21be20abc779149e1a0c0568a370d1a099c3d283810b7a17442a4815684771a0c0568779146e25544ed899b04ce1e940d48afd0f3a173c1da83d90bfa00541c084dd0b7a3fc42b141eb8d0602b451b868d09be099c3d28a1d04460bac0f58abf046307dc5ab82490de220ac3ce8aff076a2c8a0f5c683053a099a0bec52b21b64ce2095c68304ce1e9405684df0ef22a9c517812b02fa2852095c6830ef22a9c13387a50166137c0958a83102a122c27781cf8eaa1114549863114e20ed40e7412b8d0602b43bc8a2f154e099c3d284df21b62f2455285af0d822a4c6388a710d261dc403589f9070218c41da89c881670bf41eb812b0f3a13f48ae87211fd60b4c0508391075a02cc0b241a38ef2285437980ad145e05f65ab90db154903ae34684de810f23c46c3884f1c7203aa033c7790de629c450a88072175004e292852d0f4a125c29680650f4a17fc29280670e4e021c30c817d0eea138c3bc8a23159a478456982eb00260a148f68df30ea61bc40f4823a82fb2abc0a7caa7142a291c20186fb1625045616a823c81d7227c45e853f0c5602fc8684087810e186407585bd06fe2aac5388a2f142a100c21381f705d6445c1c9830b0f1623c447340eb87321a846aa8adb0eea29c2043ca3d05b6288c5488007253a2b12032c0650b1204540438411213e1ec455b4087829e045404380650b121a3455b8a1f0f6203ac07887fb15ad053e08a814f00c9019e03285ff0eba0d6c03384691349053e3468ab70e0a294208ac0650b1214b408a909f0f620e0a08ac72700ca162429683830f621be407890db0d0503c63b48ecf0d31021e0328589010e427c3d88ab2810f2acc3468ac900ca26940338a4d1436021c075c2a10d1a027c34c4087946a14943d8808721b64312043c087000e2b140fb8f4d1bc1021e1e187771e9a0bac88b81f7189e1bdc8ca40678b121494298835b06210196346811500ca1494296875900ce28e44f68a2f146228ac5148a3d0a1a16f40f580ab02fe22ec45e80eb1411019e346811500ca149429685ff029e03c40be8231010e019c70281eb084e2aac4a2898b139627e428681bb019615044518b7f10261f4c45c90611f2e0a5431480ef14ba068c119851082fb2a445578a0705b605f4252406781e20ffc043806713ea103c5088d571519019e0f589f900ce28520f5c5bd0baa07aa118c0b500ca14b4133414f822a01941624115854204542fa85f9002a16042ff875d0eb2053c344868f04621ec43b6825903ce35dc14082bc829f1a34032814e822b0cfc2c085310a5e1ec41778573258204521bdc37b0337066c31b433f8f62160429782ef0ae6044c19f437b8c6e0eec0e1433f8b0218dc89a8786829f053c34c42ef88ce13b431940658a5e17fc17787a506f616042fb80650f360f848d684fb067d0f862fb8f61174a477494b437b8bfe14b429282ef0f4a0ed434685cd07c246b41eb81750c121e0c3cd86bf0de20af40bf901b080e11c447888f9113a1f4c351843506f511c66698fc312ad10d66338fb113d5101e5188a1714be334c6ca8fb0867f15cc19f876c87c3149429685ff05de1e941f0874913ca101c1da8381086a16ac35587870ef20e4c78789f8886b1a343d283e106ca1dac86d8698880f14942968e0c87c3149429682ef0f4a0ed48ee87830d7e101c6fd83e10efa27e45518f35145d101e34682ef0f4a02d486089d10ac21e6a1f0ca5d14be298452b85bd18610bbe177860916310bbe58c82ef0bfe1d743ac85610c1600543d2879d0ed21db474b825906c90c662ff828109a50bbe298852f1632182c30485691be10b9638c871b00290b6e2598a90829f14b405a826681e315ac53640b582fe1a3431f86db015e02d4007814f1d9e1e943b087b103b2064c2ff852f0a62004c8f687531246) (q (ReplayFast.packedGroup 6 0x6ae4f88a59084e30c429e86bf16fe22e40d580ab14bd09a63468a6714ae003c52e8a5914c2298c1798a5f0552296c2c4826885e71eb437c42a98b7a1caa134ca590d1a298452b8427040a1a6433382f3020a4884513423b8b2a1dba102c26514be026c52e836314ce08ec3d282e1214208147038a5714b6296418b8a60847729ac757809b801e0e042ca935306c600fc11d93311f964ac44a981570766026c1548f4304d2012c4b843819072003a1bfc00f0d1a299c5318a2706e21e940748ecf14ca09943798a5f0f061afc9e188f1113a1a8c0008f2b14ae31e452d43739d5e05f601f86db0a4e02e406d87f48003299c30c8a63000205f41b8ceaf14d505f63d28ebf147e19ec530877102fa2832132c2ed04ca06ac534426584ca0c045358eaf14d21ec4604800e84cb29a44a986db0daa1afc3d88787030a09940c08a6b1d5e13240074265876a0f8c1808a610f0e0e4c5338da1144e42445068a69047a27c4277826514b10cfe06d875e826b177c2e9813514d50cde21386cd05d233bc4778cb08663142423c41c5a62a4f4403784af03890ca617c832a83eb1b340fa8f1a86471dd453543119dd200fa185c6090c163702103ce99040e05920d8c5e103610c161ab8587070d0c063d481e113ba17f43cf414985d631d40b881490fd610c46e142fb8b063b92131c2630a7d089e98682268167000c05941e38aaa078a177c68d0c610b5600183f085a7036c91c42d182ca123a0aec52f02b90b2e17f846881bb0bd406e42c98a4e4c9a162c2fd0bcd05a62948f5682cb14a40b440db85fe0592041c0db010505560aa808282b7056c04141118222020a06ac0d50105034e069808282c3058404141698a56020a0b2c301010502de05b80828147028c04140198032059200bc01702d10a9e00b8164822f005c08b4119802e046214fc4630b0e15ca14ec77d14d10a5628d83e705b20c62140c5bd180504ce0468089056604ca123c43d0aa508fe3bb8a5c803b007450141e3a29a49c42ad8c3701f227ca0f0c9dd07be0a7a0d1c7ad03020f6c1ec829e83031eb43cf879d0e3617f2083c7f501d70c0c18240c78eb60d2c0f08068803b00740638a7b01d6166c2c4800f15562b243ba8ad70f4a2a3455b8a9d155616f42e88cfd158203c6767803e81d700740078aab0592007400780c70f4a427c07880ea820b04341ad89a50e5a06048d3401d8b2a068c00e8aab0a4e49ac082809b12a600fa082c595003a2aac293926b0006068c0638fcb007e254c06a899505a1007600e85950eea2b5c011c7a50ed100762ca877515ae00743d2909e803b1dd456b85a70346041c5288595018e29ec5648a1f0d3210fc21b86630cb6007455b8779159e08fc429881d005a2a74292810516520c7c01181e300121ada11fcac9044629ec19a80ef09122a742e88d50803b1eb40d18437087e16543b685a70346031c104813903821534039852b003a1de4567827b0c062c0491f42098c6e18f42fd851c834708240838595018e08fc4268be1034508fe5288a1f1592088c1de83311fbe1e9486d86dc8347165499881a3147203ac2a980bf01be0c3c1c993508413165484f85952662091a0d1c1070b2a031c0708199047e08242a7875d0a52068c00e4209818e041c0cc823f0b2a08243ae90ae841303842ca8c3f034608240418409086649ac039423f8b2a14ac857419981c20d842ca89a5028e35142ec8199047e2c7408c8fd905f610fc82d8f75065108fe2ec83610b2a35140cc844922a20462083c231020e165456b933106e508c63d28ec0820f16541ad876f1d821e9456b8775155608ec3c0809a820b041c2448448818f041454e82311472348c063823e846308c43d2936904621e9456b83730b3a003c998823b087243ca118c105153a0cdc1848ebf1e6208c20f2cedb108205e2082c1e5147204140078aab04ce1dc475f877515ae19ec118c2311739099e0f28a39020a003c123c2cb155508fe11f8a6683cb031c53381e5047f1e9415341e58b3a2dda082c5550b3a08fc560824706b63b040f287050f4a287c56b8d1103ee496417e8105007e0bf43d28ad7159239b44ca808304ce1d7c14286bf0f02149c3288389118a0ed448e8242820b005c082806884cf0bf44ca80830ebe0a1430186b70e464b847b642478aaa08fc184859d048e1dc40058b9d0dee03aa123c59d0f4a2b5c3ba8aab266208ec21c9356847f16745648687028a30d47e4867b0e7a287c52892bb15ae34441118d13048508ee2ca803f1f96037c9a842318dee00fa102c5950ed907ae0709088839f2aec7638a22838b1484745808b19ad068e1af8ade82af06141568323076500fe01f80031faa1a34056800f0a72149c0ab87b10702068c2bd85950ec216440e2877315ae2f7c5668eeb14fe173c12385b3167623fc35f91df12e2081473741c5959e2b4c54d8ac714f23b5437a85db038723541f741a3807e000c7ea80ad1ada055c3d88381001e149c346854b1f9610648b180bf02b205840af8f83038a068c0e180cf06e21dcc5678a9b158e168453c8e2703ca04620e1cd6d03862afc5bd8a1c838735b43b98a2315ae2b1436081f7212d068e21f8baf21e9055e007800b0f0e165487987150d0904ae3148d4d19d5019e3d28750807f099c34187a521b6019c1338ac70d1a1a0c3d280b3149e) (ReplayFast.packedGroup 6 0x4db400a42bd80062a94144c03f0efa068c13241e3857a00042c083e50f5a078c09a803e83c7078c3d680f083c70af400085970b36078c53a8abd149627f422a890b18f9078e34682bd0002000c34f80030b36165c2c682bd0002368c3d6861905a6078c2e7828917b22ffc3be879b139629c454186f10ff10a2615e800100061eb42cd85971b460b4c0f185cf11a6248414442d38b1a165c45388ab17b22f0c3f682d3148629042138455106211cc394864e85a722bc42a82bd0002166c001877d194e27e215ec1a3007d0ae671f8af8855327e40658a828463165c34992a2842317e44cc42058cfa0b0433b41f986a6416a0f0c6090a4506ae0658262834b06940cf82a6834b4a1c0cf801883131bf439487b3196d045e626843103f2195a04fc1a5022d021e739808280c3075410840598ca2011c011cd43119d000602c806114b2003c52e80870d0e00042de8a5f0b2e4a8c191400180b2021c3438061001e2974000826514be3abc535809f1176227460b86a30046161452d85d11d0e1e9492a402380c2003c7578a6b00b2021c3438022813f01840078a5d04ca297c7578a6b00b2021c34381ab00450006043805904ca297c00093c9144d000604381e10e4e01840004087810e01840078a5d14b201640c485bd14be027c1bf41898d1a299c0438a5700c2003c52e8a5900b2298c1328a5f051a296c0c48205020b1624082418994b227c405584d51176283444e86a30d6214fa04fc63b0645021e0f08a3f0312099452f8a5700c229640078a5d0b7a298c02c87270a1a3abc1468a6b14b608c4351853d040a162420c8a0d134a027c11182eb0db618fc04387370ce21bc4971423180c229640078a5d14ae099452f8eaf14d61c9c2de889f16fe361c45c80ab1a2a27c42e7820515fa1bc41a6418984ca297c52b806114b2003c52e8a63046229ac3468a6703120a3452d87a51a4509a629f80bf04d10a362de8d7e84d30d848b28143035a03bc85b862a83131a34533826514be018452c800f14ba16f402c8a63009e0624330423180c2003c75641e18d1a299a030c26500c104d60f0818081d31a045b14061826a018402c868d01d214942bd8bf908be10dc0df40e994ce04d452b8a5f00c203a4506805914c6296c118837314d508c60018a5d09c208c44f841bf8222122209ac06101d2016461a8591087a1a1c0268c0f093a1264276868d025710f40df851f1e7619cc038865480c303a402c8a630d1a299c0958265026a16444b4843d0d0e018424e849909da06fc1e88f3a826b297c5068a3f0446295c0cc89f1008641540dd8cf314b620cc15c8c908257298c0748a0d147e1a34533812b24c629aa095c7a501d2283451f8a630d1a299c02c874314ae04ac52d84551d9e29943798c27076a0994177412b8256165402c874314ae1a3451f80e90a4a027c36d89e5060e119c2b685710616182c8c7871b2481027e5318a0d14ce016453286f30442027c52f412b80b21d0c52b80e9141a28fc53189f120aa296c2bd90c081d303a40678a5a81d303a409a836313e228fc02c868d14ce0aa449f81bb14d6000c52e85d10256143452b87a50e8504d634680590d122eac52d82a9026a03a451f87a514d6081449f89f0826b381c02c40e980b21a2428c80e914d604d43ad80db086e19ac36d91aa826b29ac02c877314ca1b6c31f86650cd50476320808281d301643d280e881373534016405994c604d404d8059023a1e948888a5706b242b452f800314ba20543b689f10af6296c2e8802d1ace22bc37887d30f3a077e1da8d70823b1a3404d87a500b204d40678135013601643aa8a57147e08144f88a6314b647a422a855d115622bc3f6885512da1bc43ce83b516690166154868d141a026c0018a5d026a298c533805914ae1a643d287691de2165452d84e113e1016609a8591023a27c40ef8ec116ee289c6278059105a1e1c5f090f683bf1e9404d411d81361e94506811b026a164453382eb0c32298c04d800314ba1db4134828d17ca05d45138c4f14b617443c3839303be219c4178843182e093c18a811d0ab50a3653385910eda09a408d8da106c9087620c845e81371a34535813514c6298453386fb06462974293803f0136087452d80cf0af641bc18892b10832313c25b865305a623142258b5905e1087653186fb013604d4293803f1f2630243d88a5f0a72298449a89bb12f6168452b859122224cc47e58a0d062210bc06c82eb144e313c06a93510fee27c41c9886718fd026e09a8c090f62297c5318a3f051a026c06789f1127e296a09ac00f026a0dc20d5c59d0b0a27c452d81bb176d04d60d58a59001e29745308a630d1a1e94533826514be16f409a8a650d821bcc10e8269188e0af2134ca650de629843608a0d224640541aa8a3e843b1db43b5859d0b0a1a4c4f88a5b278606ec2e88f6511ed04d653081ab043a289c52c800f14ba099452f85bd0d1a299c3d28935137625ec3c180010d7e254c4f886a302d6032c0dd907f113a30ec2eb813504d210a471e421d94b2003c52e8a6314c206ac1328a5f0b7a1a3453387a5126a26ec4bd8c470a6e28344f881bb05d609a4464889d105e3ac429f853d0192030c210802506724274366821d20e909a643388bb07f2229431241ab801e297452c8a6114ae1a345338269035616f4154c26514bd))) (q (q (ReplayFast.packedGroup 6 0x220461587dd02360d8402382d719e62b5a012c06500722aec511802500fe281c056848308d6213c43380a58d1a441456b407f80fe02b4178407f8592003a012c07f158a0194056803f00023ba42f88a230d1a2b5c17580ad000200e45508acd00ca2aec4f38961134e029416685271f7e05945038aaf039606ec05781b70c523e1c282802510ce44141cb8c7e804b20bc60b8d0d0052402422c80f30476009415d40af9176230c60b87d3005215fc804826f25d5029605685e5000101fe1aa8039015a00fc03f8ee90a4a17fc6748b6521e2044c14a4065816a28f40528a0700722aec53f806514461a340568ad7007e05045628d571d5602bc53f8a2315762b5c5628d570b9e3efc0e785b30d7e25c40e241418d1a00fc01c8ad7016a28f405680a5140e019453f8abb144618fc0a0820703c6214c6d3848282831a340c640b5944629fc0528a07008600e455d80b51522032c0dd818b04c502d601f81f30c7e288c0528a07061229fc0328aa100722aec05a888318262b34016814123c22abc2938da4816b02945038039157629fc0328aa1144602d45118a7f014a281c021806515423dc43ff847a83e7288c0528a0714fe00e456281f703e5073e53f8abb144608540e741f395761a3456b8bbf1aae06664198fbf03c502d656b888f159902963468039014a295405a8199147a288c2ca8065157629fc5508ad7007e14341758acd044611540f98ac50c7e1b6c0fa86710182106475589d483eb288c17581e91246092435b882f0de223c485d41f38446064c7df8d5083b314a42a6854b01be065e4a98908831b29fc56b80af815e2a420a3cacd001e0e72052c0a5016b2a440328a7f00722aec3468ad7015f07cc56640a58d1a269401c814703ae2aec53f80651542288c56b803f0a1a0bac56686990db611540be863f155e00b432c88ab0de22f0c35b8473124610643a9406580ca16240528a910a4a127c52a8065014a2a4458e8a3d0a4a162401c8a230d1a2b5c01f82eb0d3a2b340c686f703262b1419e80af098202d20c9c22303ee3bb479e418d80020e5495740a58a7200e455d80a50317003c16d40a580ca288c01c8539020a295455d8a7f0d1a2b5c286803f0b1226940528ecf159a003c11180b5015a09a46b98482816b18fc36d868d03b2004c0c940a58a72001c29e868d15ae00e455d8a7f158a0cdc51189e712c2269c44f8b7f1b0e22e485d81cf0d960624566406580ca00e4511868d140e2aec0dd8a9114fe010c4f38961134e2b5c01f850d016a2b140038d571dfa2214446888717b22dfc40988350fa623c40fa8f4f18c2049c0c68cf3177e441485d80a5057e07b42748f4080cb288c53f8a07008600e455d857b0a4a01942b88b8301de173c0dd8c61101a22ec346816d95762d7c56b4065944629fc503804300722aec225906f083212240778475111a204c630403980721a3456b4039807e019401c8ac482832a8482a8a5480cb1c9c01f869d05de29fc51189a50c3225844d387b10c221e1c6d08001072628f417581f712ea211441f8be1166e2ecc57f885710ca249c5df8249140e1c142cd806514aa11ac5508ca50436087c1f980ef01fa06b40a08b090f8a061440d883b0766062c147816d04e2065a151c2a30d71027620c864b14fe0a0c04e86f123b10bbe3d882ee85e33adc00042ef807e18442cb800b068501ae343806a858b00fc0748eb70c22099215ece970e45002e005800e855b1ddc000429f8db600fa144c38907aa0f4c00a4277809a04aa09dc687087a2eac09d818e847703dc0798ae8842b078c47b41eb9bb633044fc41e3808606ec286881116e2049c77e80bf193d075e1ad823a828f0d842ca814703d506fe2938f93000625c4221921d037e01c473c8e772565043617e83450a4e36947c983cb02c20b142dc9007002a45cc6d740c785fa043476e8069018e0a14970829f227613d435e41c1894a29fa0d1c1a308ae16d42dc84f50029068e0af8b3c83371d742a5412b887a1a1c2c8849d093213b4095418185ea075a08ec643023904d617b820718162ebc37580e322f618543af406380e21bac031412d8f361e741ec81e082331ec429280650b02046466185710bf204b47718c90825b16047e28ef0823316043b68ef119220ddc03282150b02117a032c0650b021ec45bb406580ca1ec437c40658f62160430c8065023215bc2b884f90bea3034233801b025a18f40e08baf0ce22bbc1568788825b147426b807115dd04662c0876d025a16c4074858100023e6475b40e9807e04643d680e91e16078c0d181810db618fc07391bf033503a608c81e325461a1c3d680e9007e068c0c081350db618fc8ee91bf0bfa0dea11ec6ff0fe5066e2fe819b0029046608c823d0232078c3d6879f05b2066c00a8719007d08f62fe871b007d046608c87ad0463368401f411982321eb40f192a305e20bbc118868f047a09dc2e785f70002000c15e8289148d0af61f280030efa2d844fc42778f4247741bd42318232078c951868d0d31046601f87ad03c61db411882f115f206a41b2879b0bee0ed495182ef00020af400187870e7e0e4c35f895302d607040c2863d090e12442a981411bf203bc13b811901460bcc0018ded051228ba179ca09141626bc4b7833318321232178c7ad05a50bbe3ce879b07b217f2169d13f0352) (ReplayFast.packedGroup 6 0x744596416d8aa210fc21b8e210651051e08e8550828b05540394141939e174440f4129854a0de2086c5d10bb613aa049c8bd1b0e024a079cc3f03fe0592054ce890b6d025e06d842f0335024e03a807700aa01e402980571dde025c04c86fb0e6d002e00589e280731de42b2400b80ea01dc02a807900a6015c77782410d1a277c01c89bf0016270c00789cb0126279c07489cf0b7a0a3426a9335138e26ac45d8105105e02a44db40ed8efa26ea060c0ad1d5d024e005800f01d9002e04989cf0f62163400580bb939603a405d40938126272c275803f0a4e05143bb89d31376394431f814121e5024e0608039137e01d403b805500f2014c02b8eef0126271c14993328127165401c89bf00ea01dc02a807900a6015c777868d13be024c04c852501e63d6c23b84190896063c2b88d2d025226dc3b692630f4a279a079c095013222345e18835117a02a431489b70b9e3b9a060c039137e01d403b805500f2014c02b8eef0d1a277c0498095135613844e3857b08be0304244888d01de12ea01ec093012a270c2de81aa807300e44f387a509d604344e7868d13be025c04a8099007a1bc457e85cf01e6270c2de8c6f0c4d03ce01c89e7007a1bc457c83b5007e1e9404b807900ee01d402b805300aa1d0c6d087870a0e26cc1c98d7c807b00e44f387a509d604344e7807500ee015403c805300ae3bbc34689df04823ef447888f7105e343445f80f31a2e26dc0a389c30b222f9401e4147812a02642de862a81e702643a180f3138633344e3403984821e340a289d3014a00e401f414580ea01dc02a807900a6015c777868d13be1bec7de88f1105e0904325803d015a1ddc4dd410d8b2e03a44f387b1001603b63ba89ca81833d6c10e9332815301d403b805500f2014c02b8eef012e024c05440bb8eea279a05ac42f0a950276217854e804b1064130401d97a601ca003c025037a001a006c7b10ed5001e006800f000e00fc3088342801b001c162800d158a0a7c0128007003a030401f401d8402082c168400d800e4b6c293858d0c9600fc4b880bb25623e2494a800d1542027435f80b105a9001e003803f003a00940768ac50d121b6c31f866d0cd608041058437087e059405a807281db03b456680070d1a00fc00e80250482192c0de8a7f021a149c99889710b6616e49588e7902b22c6c0cb8160821b2a8422a8ad7157614344d389e7155e3aac0bc802d1aca06cc0dd88ab0dfe1bf41a040ed800e033c01240078d1a2b5c00e8abb004a0904548800f05b603b40a28ac5037a29fc003850d06cd03b65038abb021a062c076410d803a00940ca876e81db1a3401286890d2629fc20b88bb03810076012801d0b2a281c0a38a3d03c603b401f857b0a722f7c2c88a7f159a2aec0dd8179021a29ac293817d158a05b42e7921d11fd05b61ca8ad7157606ec22a896113ce05b445d88c31192210c4438c171a1a23543e9833b18d6403c69e8fd70dfa3004113417982f22aea0a3cabb003a165450381bb159a164453f853917be15ec346814702f32abc755802d1a9a05b20a3c01d0d1a00fc6d087610b2202b42ca804f0a722f7c55d852723fa39cc0a382f51cda020c0c090b10f0206fa0a3c03f015a47f45628a6b004a0d7c5038a5502f6111c65381e9017e21348588bd91c25007601281bd1576007445d889d028e167c012817f000e062c0bc4147803a22ec60b8a7f157616240a38aa0803b29fc55d81e502361624550800f155e0b6c66f868d0039079653f8a071576003c16d868d0949078e5668a0714aa2aec29c857b0b222f7c53f8967116e218c0dd8c6514d61a3401f816d0b9e251c75541cf896e03aa0e2d2870ae9030631f80c0834f268c4ae8ae883270bd420d8bdb1db9063628285d30c4505e629e8a908293175c1404141895e1b849274101810a05842dc93590345029634380a5001e00fc31f8f430db6248c33584f70d7503ce3438ba0814b0094032c0ad0559009603280250d0e00fc31f80a50cda03cc05692f705e103ce03280250d0e00fc31f80a50cd610ec01c8291001e183a052c29f004900e631f86870db63cea012c68d00ca02942c88ac5159a288c0128a3d03ee2b5c01f82eb01e6233c46d8d270ca61afc20c80390002014452a8d1703261bc43ac8e9f02c9014617e878b0a961f3c1d6875902ca0a144b18603057900e6012803900a103ce5118ac5004a28f456680a500ca00fc56b81f7106a2e5c84e89750432088c0008a550b2203cc1c990f3062a10e405f855281e70bf4736878b26a21b8c10b80f30eb247fc0b240f39f2602d606c854c814b003c01c8abb05b62abc5488ac5159a288c0128a3d03ee019423789e712c2269c3468ad7007e47841018011014a0cbc1ad80c715423aac6e68ff1085202d46938ded0a7623341cf882d171e2cbc30340b585d607dc36684310f7e20043ec8047049e20b4415883316fe304c45f8b2f2012409c08040a594460bac5628a3d03ee279c4b089a714aa1a441118b57085209240f2882d10662f6445f81891a4d01fe075875e804b2b1403280391576288c4f38961134e2b3401282f505ee2954241846b044621444278d8717661fb443381790cfa345c273807f154202d40528a06816b16741b08b7705ae099c098814880ff112c17a82f907fa1d7423785550b0a383c2b8845d034e)) (q (ReplayFast.packedGroup 6 0x100c265862b042e0392009c0f1002602963d28006809b248c6574013818203c43d88aa3007a1e34517812702fe28540ca804d14e2004c85d88f90fa63ecc0008481154e498c5238da50c8201a4088876509f101360bf804d014906567c0803c824f2a9c3c680f10f622a4c5178aa30d1a00f437d8127142a0bac9318819148e29c40528c3504ed049e01e86fb15261e3407887b11d562a8c346864b0482065452383590a3206a44fc8127117624340f582431d5e2a0c1da82fd1d7a1c22093c9f9037622744068c1711aa376c54182a920fe317c09385c71d1a23820d4c195148e00f437d8a930f1a03c43d88eab154630d4538850d0385065601e86fb0f1a03c43d88eab15262a8c49f8e8113f224349678c1704350256579809481cf2ab401f86f7155a06a40738a47007a2a8c01f8ecf1b4228bc3468eaf0002001c0ba8a93154e06545418ec113f206ec04a85cf03b61d54538850d0495076e1ca8a1505ce076a04ac9dd0f3602543cf424b904630da0cac03d155a00fc0d48ecf154a039c5238eaf000e2a9c0ba8a9313ba00045518da1145e1a344a2819513f23afc53889d90572173c04a879a835300fc07486f705e1039e556803f0dee2ab41978eaf0002001c1db80e718de2ab401f8da1145e0e547678aa5007a2a8c8488a15154e0a045418f3513f242843b88a93049629c40d486f118e10a065568aa7154600f406787551526092c53881a90de231e2138c2b501d509be001829d155908b604d8827045904ee05f8314812b025438c823c806f0bfc01b406981b604440344121992241bc05f8121091104ae1518dba812b43341f3406b812a2394368404d819e1a34035812b02760132136c609235d09a62928fce84cf0bd40fc426186ba455a00fc3d7003e2fd2041c0830a990956935895284970acc00a91e30f3d09162208628827704ec095414381c20d742c9804b264e42040a140f38eba03ca11ec3dd04a9024631f80910ce1055e0ab8670847710e47e942279b4e3b0c1a783510471087655c8a9f231a17440018aac8347149c0d1421b954e30dc5384217874223020e8c775000d069e2138b510c9e0a6c0e8418b928a062c5524189813201d2005c00b034d02be00580ae8063002c0188188822f002c08b42158062002c11e420b801609b2101c031072d07ee005843083eb00c4005853a83e7002c2a341e5801600c438641e38062002c83a41d1801607ea0a9c00b0062054a0a6c03102990706018800b085906fe0058226837b002c018841c835700c400586d28337002c1224197801612820cac00b00624f7a07dc031001603ea0c7c031001638f20c5c00b0ff1060600585ca82fb002c30b4179801600c41e4415b801600c468c414180160e8a091c03100161cba086c00b00624092076c00b129503960188fba817700c43de409f80622c2204ec03100162b9a04dc03100161fba04cc00b00621faa03dc031001601ea04ac00b0fcd017e005805e8127002c3f1408b80161efa03ac00b1899015e0058b3e806f0d2c04f8346806b06942b8403385f21d742c980e1013900c64cb803500624c3446d88350116264c0198057261a022c4c988db10aa23645b889a300ea2c0c4c380931c3600dc4bf409386b20dd201bcb03130e268c03a8031006e024a019d30d0116264c46c8b711606261c4d18075006200dc4b980330e3e0d7c4bf809397523d244c14033934625cc986808b1326234c5ec88db00ea2c0c4c3803312ee0d545f28093175216140f4898316a225fa019c855006a00cc19a408b91b6215441a8b03130e268c03a8035006200cc04589730cba25bc12581e9064a024e691835517523232045c8db10aa2364408808b13060dd44d180751606261c01880331e5625ac0658122811720d44d180751606261c01a80311de21a04344899f19e625ba002c00503c101e62fa82fa80ef0d5c165407593462c0c4c38035006200dc03a89930f4a269c03b868d133e2fdc46c88db0f622dc441a8855131e358c759896f12ee033c1ac8983099a2dcc4bf407780ee25ca03ac0750f4a269a03ac07512de00d401880370d1a267c37d867f16a633ca03bc7a5015a269c3bb897a80eb2c0c0bf898680af358c4b7405587b60e2c0a8935080a70a1413e815b02a212b403940498112022c14483e8807b2aac3468aac8043002c0108fdd009100e6005802100621f82005c039138e278c00589cb007a00fc41087b1139e0434275868d13be024c40f400b807a00e44e3807500ee015403c805300ae3bbc4f1800b135e1dd44f380e90f4a273c3aa89bf0136050201ec9e3001e272c01e89b3015a03b201ec9e3001e272c4e1868d13be01d403b805500f2014c02b8eef0072271c00589af01320c2404a80cb135600f41b189cf021a333414688bb137e305c6a783cc812b278c00789cb0072270c4e38099007a273c2de8fe9199900f64f1800f017500e603a807700aa01e4029805713c6002c4d7809502f20d7c1b18359136626ac4db80cf1386003c06589cb01ca00f44dd89cf0c2200e20bcc9e3001626bc067817d139e278c00589af1386003c4e58181137e05e40bf89d28303278c00584cd135d05f60be87b113c505f64f1807500ee015403c805300ae002c4d78e1b1c0e2ea44df85071386003c4e581791cb6273a0bcc42700aa015c00580990b7a) (ReplayFast.packedGroup 6 0x53e8c78ba2828f1d6421f8146828b0bdc1a983d701ba2fd40d28348824f03848dc4125898610aa090c68b056d046e0ae918e8233164c05a41058c8e191435984f509e6071430241018bfe0a1430140fb8726394207bc6cb192502e639f90cf017203c61d482ec818301bc2c780df0aa6076422140b582ca02d4060408382ca02d404140ed86a62f1c074cc291971039e943834e80a70a0c13e8053002a12a4200814481b303f407640cf87820272059c7a9060202ca064d059168608f2006c00d1559031e18191fe818305942a5854d08720364039408382ca020a01ec6f7007a03ac080407b80f6454a05cc7a9109502b63d48da0807b00f43c080b8815305a42a6854b01aa037c21f864311d1029e85a826e814b1c6c0f04077860a01dc2ff4095800e1dd400640678b7a09fa032c4290b85017e287805f112d01460ea8238808b0f5c5eb4031866e2dfc36588b9006100f6293935102b240fc0e781a2805f119470140138f020614158807304a6135c319819d09b2152c29491350c66061403981370151003601f802f0f4a1e1c3468aab001a2854175802f0f4a004c5528393007a1afc3708e21145e07dc3e5886711e234d201ecc87005f00bc5518007007e1844757402f800e003450a8013154a00bc541803f1d5e00f434680ad145e07dc55392630df6291c3dc86bf00ca27e40228a711bb60142032c0ad0d1a16540eb869900a3014421c90f4808b0bac30c8d5703323a6a01cc09903f6370a017c007007a00340a7800700ca001c01e8013001a00bc5528539142a2514517803914e201144fc82a9154e0bac37d8b930f72202c43288d311de1b348308ed9220a4c4c39b819107420392022c007001a0d6c11f8773018e2aa201cc5390c32003450a8013154a11bc608810513f100be30c8eab1526001c553803d001a28540098aa5128a029c37d8ff101f606aa006c03d005e2a0c0098aa7008a003430c80e90e7a165c2c08007007229c2006c045154e00bc5418aa3012a29c417089f9001a1e343d286ad198e3ce45498a2f00ce291a006ca7105c227e4551802f150609040098aa5128a001c00688cd119e2e3c4088b970eee05f400080ad145d003601e8007154600bc5418a7105c227e40068013154a1a341208945014a029e0608a2e814b1bec2e385c9032e0cec48681bd00ea141430d82430e160f1c04c4095807a00bc541800d0b8e17240228013154a2a9c12089450a1a039c3d280070b421bec54990ef04b61afc36681fb13f21e2c0de83931192210c4438d0d16a22dcc5fb81cd089e0252022c03d00262a94553802f1506003412089450d2629c421382c5154614342e485c701ce1e9400386fb21de1afc36681fb0f1606f404983931192210c4438d0d0fb62d445b9847917ee07342278045012b069c807809e80732a4c37d818a805f00e44fc8815005e1ec4551402f807227e418d868f15562a9c1b1802f012a001c2d080cf1525025601c89f90f4a2052047c50d08aa18a460f8477036601143ed809a807302941188aa7014a1d54538808f001a28bc0538359211e2ea43b68aab1526025400380391a6231bc63c403988aa14340098aa502360ed411e83d709ba0004633886710d6232442188871a1a22fc19d931118d611dc102803903d5029e0098a2f154a02943aa8a71154e023c08d800d0d1a2aac2428a9303761434523811b133a259c46288b710c6202419d9311083e18a42658c81024a00e62ee8038814b2a9c0678a930d1a2aac0528095811e16845389111127e291a047c2c515450036009800d1506023c3aa881514e227e43468aab154e025455180e90b1a0464003876d15261bec1ac8831148e100c9bf4095801a2a0c047881513f21d545388aa70d1a2aac05581bb117620340538a930b42025400340a78eaa048204acaab0156230c3e988bb1a1a20c437881df15f1023e346800d15062aac3d880cf0f4a2a8c5498007012a27e41b1808e812b0034541893f148e0d64047c02f0b422a9a017ca711bb63842006c02f154600344fc8241007a0b84538808f0f4a001c553801303fa2a92047c00d13f20b84538803d005e2a8c0098aa521422a9c3958a92805f00344fc859b0f62427a006c02f145e0d7c0478aa30f620034623876d02c6029a047c02f145e02b4000808f005e28bc1af80f71526133453880f10b9e02b401e82410f4a2bf4378850d00262a942138aa7128a06ec0558be710da43bc45d80c915521b2c4648d0d012a069c33c8229148d03de0788aa70c3200f40178a2f00262a942aa872b1d56108c53840f1954e00bc51780ad000200f40098aa501e22a4c3958a71188e1e9404740f1954e03c445d803d005e28bc1af84cd1a2a29c2078c03d00262a940178a2f015a00041af89451192227444380f115261334538842716a23c5c5b9864f03d202fc06484530d961b3419691db01160e4c52381790c3d03c66868c17113a23244a2853d0a7e33ac2ad8eb116da108405f80c30192291c07b91db037e07a46e3402f8196004c552802f14e23c5c4518b7f172e22e401e80ab15463eac85e408f8eee001a017c0cb0612046c0098aa5188222644518b7f15fe204c5cb87d3117200bc0788a93011e291c79c87a50f623aac29a408f8196023c59a83ed186503c601e8693128a0a8435684cd154606c41ac81bb148e)))) (q (q (ReplayFast.packedGroup 6 0x6a2069ce210a4a15dc06b873f01a5050e71083a9040e1bac21f814702ae1542093d0cf0255044e31488f31b8503ce1da922d0f461bc42ab8203048903c607880f2806f0d4401b40f3811a020c13040958a4a0662041d14f025500ce0c98da100661ea40038083047a4a3a041c1931b4200cc3d48007012a162c04180f3075e0ec411e801c81e7006c17c935101c60cac19381ff048102560c98da100661ea4003811d00ae038c9a883a91c421dd40a9829d0225015e3d480070eea054c2a685510c5a25c4140403384ea064c6d0811d040a0254070821b03b6077c13481cf00660e4c1d48e2102fa0b840eb805703b603cc118891b0351015e01e8551083206a40168fb91b0500ce070878d0436076c34e81a503be1e2c35f80570066164c0a18e830aa608c40f4841905d6195c4678bd9106a1f4c477909d18ea370c669821f044614140f240578f161afc0708269039e087410d81db03be085c0eb850d02e605f4093875d05f215441fe8419035231e422a8d510dfa015c74a41278d7e038413481cf03b6049c82d82311b8623c4427825682e7075c0708269039e0bdc09381a91aa608c204ac27503263684102809502ab0b3401e409587520bdc605805526a21b8c3708173038e038c120818722f607fc0b2809502aa0de42a8831f085e074213ad14f000e064c36a8c0b04dd05a62b789b90ad904d613682750a66078487c411d840e05a408e813501c62ebc98a878b087e055a170c4391f9900de292816501e608cc01b42cf8bd20b3a117c6fd045d06d60da818e85b7054c16b8f83001a0acc268914085af054c2a685510c5a134414042d58bae0272067c3bf019d0b4e37780730a9a06143c542a185420a02168c15905a21b5c0b042d1853e191435a428385061c6c35b42ada4c202c400a8085055a0a02164c2a101620b22165c2cb03b50b3e228855e81fb03fc07e800a859b1df40be42cb8df606a2164c08505420b1615482808523078c140428b82b20032130c2050f0d09360b082b2847b1dd40a942278bfe073a0bbc1770301010e021824c83f310347d341dd887a076c0d482df0ce208c40f4864883ab20f441f411181b604443dd81e10ae907261ca817c838b1de40fe41b9810a0a020d0c5251dc1046e0ea8201047e0b12087c5ff1dca15bc087811a832707f404680d283130ea470a8bc718520c9c195835110b9059e2e48566825709fc00341138502489c0064109861e06f2076c59317a5034e3b9800681870bf41d481f8817b06e40d98188811b0a440fe406f88b2108458a4017800a06f403780168113030c013406f8d7e0a2c034c3dd2252022404682f5007a1c6c92083190ebe19140888069069e0b3c70a86b9056a01bc0b3878b064202f200bc005037a1afc145800f83c20bd401e8175001e14947368f93010e044405e82270aea068411e83d70f2a13cc0b3806d079d003e180817505ea00f4069871905ca1e5473a810902260d241a88051047203b400d864703ba1aec15a806f0392005c00740d3860207843d1823d01a61d6435a84a92629034e3d1823d10920bd47c9875f0c8a04442ba856f08c613cc0e2812b079e064c0698260851707f40ed86c10349079e14581e6858b00dc05b834a819316fc16240058f4e001406441018bfe04042998e18858f19ac338868b12450b162e0818e857f1ccc2638736857b16640258495201a145c28a82c721e60a22009c0130e7d00fe0b1803e82d3081c0b440178b4e005a153c5a7054d00662d380188577169c6ba42b98b4e12f215ac5a70971059e2d38166801b16e400642b38b6a00320b0c16100190ac6258800c82b30564006415f82be0032156c5f300190aa62f7800c854717b400642a1896a003214fc4b700190a76257800c810b021400641e38a5a00320a9c527001905160a98f2c8027004c86740d981fe036200fc2fd003d00762c5801c8007000c0a2419386a6064a013c02703c50a6e03883a4833b18240ce40b396ba02ca017c645005d0a2617e8288852b16f45964053850a014a149c7a905a500ae3d3802a8523000c3bc800c850316cc006427f8ee607f213bc1db04363ed40eb426f8eee05f2053c777000d000600080a6843b000410e425b8002102a005c001001501f6000807c84b3000418942578002222a129c00104ad094600091ee8487000487d424180020daa11fc00106d908c60008a208437000455c421780022572102c0010f6d07f60008ad083d700041b441df8002294a0edc00115a9075e0008a7c83a300042d141cf80022a7a0e2c0010b49070e0008a8e837b000451d41b1800228120d5c0010d3506a60008aca834f000434a41a580022b0a0d1c0010d2d067623185870ad906662a685510af21d120cbc1e10f2e38d20cac641081219c20c5c25104b21b9201fc6b700a61ad201ec0030019003e01d82e48003003c0008777000e000c006800f0efa0002007c03f0dee00f400740958eb6062a01ac27d07120e343ad80eb24262c1c2068034807b00f43d286f6807b025429380f50079031e32380c68323149417e8e6d01ea04420b9c3a702e5003e007800d0f4a07420c5c6450d5205541c7417f831e0fec265839f031105f60008a68823b04740b44007800e2b620bcc1e90ea505b67c3862500ea05dc1d0830e82d315440b6843f0cd24c520b1c6471d3d) (q (ReplayFast.packedGroup 6 0x231446688cf16b222fc3e9822f015600ac31485bf0bae05fa019c1df034a06a4019833b00f21afc02b88bb105e01a4118822305d6010a034c17b20821e2a02bc1bb0a1a085c01580690116015c66480cf04560b8c48b40799a4e19441be823080e3023400e4057805618a404582d4806f08ec879826d0af242d401e82d3057204d4075842f08c209c2015c5c1194100261eb8da505fa03d40c88e6d1d860d3c11f82350222078400488488053006410e801d216a076c0e7821b034a085c016836f002606f401e878d035202340148865114e22e4469855b0bc603bc01581df05fa0f5c0998f93069e0d2410c823906ae19e40d886ff037615fc01b86248057229c2ac84590bc6156c45c884d042e11bc29c81f3044a2fbc06c80cf036207c443d859304aa049409f878a80530064009801d037a42d4016846f039e02340d281a9043a076c10d8217007a2f645f0802903be0bf41eb8f931cda391c05181190362015c09781f1017e020a014c013037a42d40ed8bd90676006410d803d042e00ac0148d65115e305c37f86fd10aa22ec6398049013a16fc2e0808a8057004c0de90b503b62f6419d821b042e00f422d8071005606c2038ccf119d603e42df85c1115e01d442a810c80af06ec29c833b00e211640148d65115622bc60b86ff0fda1f4c45d867d00ae06dc7c38d2701162092038c09f017601c445d8c171a1a156c2bf80ef042a3bd2038c879024a06dc7c3811680af1afc14b40498c4a188c0c6850b017900de064807b07f100b600e90b5002606f401e8019042e075c0d2821b039e076c10e81a90a1a00b422a8d7f0496229c6b285bf17b21bfc37e833b017900ce3658ca8803b001c1378007047a0074003402b8b26038200ec01904fe1dd437b82050daa1e2c879800d853a0034168815f0c1900660098057003200ac86780b30b761cfc14987a9060203b45a280730dde06140c1801d0066162c123403382ca006c3ae8759168a08242c78545023619bc74b824303cd00762a884370cbe0cfa00cc0af00ae006400e85770a4a152c570840501b6084403c80151622035411b929107a6303406082ec803b004c00c80d3010d006600c80d302a5006602b8019002609442c5854b085e10e42a685ad012e43cc3c5801d01c2037c06a80d705a6012401982af0556145415482810c6a07e409c813709364d540d1401d8a9610bc21c80c31f06035a00cc007047a004c003805704de001c00c80710eea00da00cc1cf03b6001c0eb81a50032163c892854b01be106449481a90df6377c35f81930eea1e2c48480a921e500660038775011e00743c58cbf003101c62c780a6806f436c0478e510f1600dc0ac8bae80931e2c0948288803b1bdc047809526a1006617e801900e213642a88f83063a150a00cc2fd00e60a941c7828900923e0c7428019003903b629285770bee05a202bc05701c71cfc867803d011a253c16640c184d23f4c21780d501be08ec03985250b1e03844a9864704f61aec35b8601056a0a8c15990cd22ed015e0958007047a001c06080570b1e09bc070c0ed04aa43d2060c057000e09fc137858f018208f405340c18b1e03040ec86f726a2254c879877501530a7416b80b101a9029e2a580a9087e198c87a405780ae004c0ef800701c2029c0e740e1837a06c42c58d69109a2f843b9877503fa054c2a680bf0186072418740d7a1e603ac16990370f15030e7c180c3030a0eac18e80b481874d4423f806d0169015e02b80af8eae2d7417640578026094c0038057014f1dd404340578026077c0d881d7039e2cd407c884d10a2214c427877517c22f0c40e8867059e1dcc0fe80571ca2023c1374057802606f40ed81d7042e069402b839307ee0c3c01c811f084a0cc202bc013037a4d443c3809500ae05f405f8395021102560a9828b02b225c48a082b2806f054c15980372281023e0a990f305b62d2c720839b0019021e0a98b1105463e0c15940839c261542034c5030ba618a201cc3f507ee06bc0da4037801a3be4159403384f2129c02482a6803b0ac4162401380660bd40098da1003a0e4c1d48e2102861e040be8039047610e40e78069010600f48a783011cda086c10e808702ca072c01b81a9036206ec0ed821704623b6405788670c52305c280855908960962043c0870aa1020e1d4825080d303841704039834a085c0eb8251007a453c18081db0436143400781cf043a06a46bf8455005a354412585c11aca22ac60b82c1037606cc37e8d87117600e4047401d802600cc00e80690602162c9a88007047a11f2034c01d0066004c041811d0129003e034800e812b069417a8e6d229e076c01e82670362086c0dd82170f164d4435f86e30dc2038c1958327012a07a41a8821d046242fc42e821302260bac00f86471ce614040be80f3220a219c43488c91b0e195c66984190de21af415a84f304b1020e0098da12636081200ec03300260bd400e83010f164d4472880070dc61b84071832b064e0d44109801b047a3a1200ec26705ea0474736878b26a21d14071825a802700cc078801301c2030c133858f02fa38842a984d90e7e029a009c0f1024e38841d783b10106162c11d8439003a154c0a9801301a71dd4003408381e2020c09383a902fa0ec471081db03fa075c06981cf014e1ea439f84d7204618bc31c85cf1baa) (ReplayFast.packedGroup 6 0xcec597853d072a07ec0138123106e08a413981d2801f03341d08f2c801b038c0034005883205e2001c007007a0b3401a8003000e00f400481c3042e0c240d2800d043616f400c8005002e00b40ed81a902fa02340ba800f12a61e040b580dd003e06c41188023117622e4464889d19de241c328853f03da004a011c2eb037616f40a4862b0046334c2ab88f9040646d2011c50b0dfe0854072820b120e45fc76c401f86a20bd419380330c390066003803d059a001c0c9813d03b606940d481df007a00240e1800d043616f4001821707520bdc02a82e5025a065c76b87a3002a0ed400c823103460454175801f03ae0574231802f0b0e067408789c10202031c02081e90d7e008a017c2310362090488280d1064d007e2de8295186200c41104019800e064c17b83a900aa000c172812d032e3b5c00a84dd0f460ed41b7813d03b6069401e80090386003410d85bd042e0c249a381b10376019c0eb815d08c600642ff807f0aea0414040898d09fe0a6c65c85010a2607a431580731b9a22ec461816b119210a43e9865100721b340a04019875211fc0ff80e8800700240e18007007a073c01782f5006e086c10e85bd008600640d48193027a1b6c6d087f50266076c15d828d0472075c001801e803347cc00c80bf03ae33ec0d44043800e00f4017802d059900de003802f015a02cc176402f800e00f401782cd006b0ea47288192805f003410d8007007a00240e181df043a069401780350462064c09e81db0352088c2de8217005600dc366804911762274417853d0c9a427201bc1a90056073c2de806f04460bac67890150dfa399c07f80fd013207b43eb80588047008c3284035839e003410d8007007a00240e185bd03be087467881b103264d1c1664033817e07a465d402f8436001c01e8009038616f40e7821d19fa06a200fc01f08763884728401f85ea1fd431f8091041e104c14380b70d6e1e541a740038752000c00f402d85ea001c00483a907ae000c0c4401382ce0222006c0b9000f034c003826f002604ac36a800d02564c74009400d853a00340588084802709440958013040a1bda012cf7700ea171c7ce4013804a1d5c00940298b8a3e7a012c2ed16ba004a00ec63f21e60eb421d8063054e483a00cc68b23e608349f281851c922ebc3c14013800e00bc0038013005a04aa009c007005e004c014812a8027001c017801d034a073c16580130066243448789131b0e1f4c10b81cf1a1a06a438081bd109e33140cd81df03b62fdc10c86770896232419d8c17108600240e1846f0c3200dc7818045006a0b74175823100320d5c02582bd004a097a00cc019039d00de1e282e302e21ccc3668034806706f400481c3034a076c095801d035200cc2f4845b1ac900ce10b81a908de1864027884d10ca234c4778bf70e02066c0ef82fd00660f14171893302e20e7c01a403392321dd42378619013200cc3c883b51c8e00dc4678b971e0607ec6698733008608b201bc099112a11bc30c833b008a016c0b5850f12a601cc39b8517053a136c1758419045a0734329403381321e3c0288033006e017444f8b37008901467818b8502dd013e48c877517b22dfc5f0833b1e060114171803511e2343438080f703022cbc0df4035857e00d2022c09d0132022c0fd8c92802704ac3ba83a91816004c9a886a502b21812009c3a905ee302c9a886e302b2004c22b86d905520052021c3eb134100ce44a8032803b001c017812b000e00b4027800702561dd43bb817d008a078c00e804305460acc150829f075609f40af801502c203ac1c482d9248101163718044809f00240e181d7039e069403e81db000e085c30c81a90df61dd44188c7111a61b343658b7f0a7a05dc2a040458eea010e15181e3003a0acc14e815900e500de0fd814c806b017c39b403383f6143c0c78738805f1ddc1324013805e0a7414f90f300e6004c0ac847e805f2c6c0dc402d8eea18fc36d82c90f160ab414e90f280531dd415181e3003a0acc14e815921e64d4200ec2a3052100662f581b0802702141264009803a00f400480130002006404686db0c7e10f416386b705ca3b3c16f87530e3601443ca86f103ba077c01482cc80330024038801d0026006400081550c7e1b6c016852500fe10dc017852104ba394425690f2805b06a40eb81db043606f40e7821d186e229c4558be1178633246c184190cd619c40d581e90402059409d855080530bf48b5834e8013007401e80090599006e1dc8ffe8013004c00e81bd007a006485a80090eb21d742928165005201c410b81a50436073c0ed821d0352006c0ef802b050a072c01685591aca229c45588af182e1bc437e8bd91b0e215445d8f3f02c60cec639816b0d7e01242df815a805b00ac22d80d92012399c45388ab115e305c33a8bd917c2361c42a88bb1df60cec08680bd02d9006e142801b216a004c1eb80450142483c172871921e6253c0cf846d087202c41a78349099e08cc11f81a3092500a600485250059002600e8029001208ec2bc826d006e43cc29980f5016a01b4371803480130074014807101ea00242be8255034200cc60684050c12463c2b740338afa053c2b680a515c500ae0988af10449002600e90b5005201c40d381a901ea006410d81db03ae143410b8013037a00f402781b1001207ac0dd81df0066))) (q (q (ReplayFast.packedGroup 4 0x12fc04d90f3100a002c08182290669001600481c30002000c0de8b7f17c214f4002830c8017001c01e8009038616f40c6814900021b6c34e8003037a003c3258021020206a4083822507fa002a010c5bd0c32085c0e7821d199a01242858e37058601ac399401f800203ec0c9401980023d0c3a9863f0db6001c17e83d70ebe065400c8e1924d202c200cc0b7069e1f7c4954017800e00f40068ae48027200c04e81032021004609e81c48003001c0008009000e00f400181bd034a003410d81db0026070c2de8019105a219445388b911de007c007821b03b600f42de818d029206a40108217031e005c0088093011606c43ed8215038209dc0238077046207dc12740218d9610a46de8064802316f40dd80cb0022019c131829903ee008200fc21b007a16f40c68149042e073c10e877d20fe3fc48048ccd02fa06c4077850b05fa0f5c1a4834f031e0d5c10c823103ee092200cc007001200f400181bd034a003410d81db0026070c2de8bd916fe2f8419d8029165e14f40fa8123004e1afc0c9830d03960e4c1ca817d05fa0f5c5fa80a100aa014c13582e50d6a074c322821901cd004e0d481c30b7a085c0ef802b001e004c45c8149031a026400b8075008a2e2c032401786762de483240138386003c015821717b22dfc3bc814503ea) (ReplayFast.packedGroup 3 0x5f41ca83b71e5a0014787884d10ca22e46528c0100360fd40c6809b01320ba440280250ba23f42005c193000218fc36d8007000606f401e80090386077c00b85bd001e076c30c821706de0a0c00f8f2d019603140d88005109a219445388b911de05240c6800b00ba0a3c174817f07ea06b41da83bf019e026c40b886f100a052c009855503c2040c0d4912b0f3e1e8c19a80150de2088c085803b04ee08c40a881208027017401e85bd031a1a7430c8217039e0874666855903522f3c22c81ef09460c340ea85a88017001c01e8009038616f40c681490d3a000c0de800f042e000432580210aaa004c0d4808b044a)) (q (ReplayFast.packedGroup 2 0x6a4000863f0db6001c0ed8009038600f417e83d70fea391c00583ad000619ac15b91ed03ae02c414682268007001c00086db0c7e002c1eb82fd1c8e1fd400c8003007a00240c581ab009a00740308e750575002e17e8bf500aa0b9401f400583b6001c01e80090386085c00181bd03be005c2de81930016) (ReplayFast.packedGroup 0 0x7007a0044003803d000a003410d8193059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z4027,Z875,Z875⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4113,Z1043,Z1043⟩,Z1833,Z2684⟩,⟨⟨Z495,Z3867,Z495,Z495⟩,(R u121 Z1258 121),Z2011,Z2814⟩,⟨⟨(R u70 Z670 70),Z3956,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,Z2255,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,(R Z4045 u60 60),Z905,Z905⟩,Z1701,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4131,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2727⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3901,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1307,Z2062,(R Z2855 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3972,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1493 32),Z2272,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z951,Z4065,Z951,Z951⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨Z424,Z3763,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2754⟩,⟨⟨Z575,Z3919,Z575,Z575⟩,Z1356,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2889⟩,⟨⟨Z778,Z3992,Z778,Z778⟩,(R u32 Z1540 32),Z2333,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4083,Z999,Z999⟩,Z1774,Z2577⟩,⟨⟨Z463,Z3805,Z463,Z463⟩,Z1170,(R u7 Z1971 7),(R u126 Z2787 126)⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,Z1417,Z2197,Z3095⟩,⟨⟨(R u65 Z834 65),Z4008,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1581 u96 96),Z2392,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4032,Z882,Z882⟩,(R u65 Z1675 65),Z2425⟩,⟨⟨(R u71 Z311 71),Z3656,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),(R Z4117 u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1839,Z2688⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,Z1269,Z2023,Z2823⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,(R Z1476 u125 125),Z2259,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z4051,Z913,Z913⟩,Z1710,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3719,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1881,Z2733⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,(R Z1319 u122 122),(R u121 Z2098 121),Z2862⟩,⟨⟨(R u71 Z732 71),Z3978,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1514 126),(R Z2298 u41 41),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z164,Z3570,Z164,Z164⟩,⟨(R (R Z973 u28 28) u52 52),Z4069,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1745,(R Z2537 u115 115)⟩,⟨⟨Z434,Z3778,Z434,Z434⟩,⟨(R u71 Z1142 71),(R Z4154 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2760⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,(R Z1371 u123 123),Z2158,Z2899⟩,⟨⟨(R Z791 u96 96),Z3996,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1545,Z2342,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3617,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,(R Z4087 u60 60),Z1003,Z1003⟩,(R Z1796 u115 115),Z2586⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,(R u32 Z1178 32),(R u7 Z1978 7),(R u126 Z2794 126)⟩,⟨⟨(R Z631 u69 69),Z3942,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1424 u96 96),Z2209,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,(R Z1585 u96 96),Z2399,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4037,Z892,Z892⟩,(R u65 Z1682 65),Z2431⟩,⟨⟨Z315,Z3663,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4122,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1844,Z2692⟩,⟨⟨Z516,Z3885,Z516,Z516⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2034,Z2835⟩,⟨⟨(R u7 Z703 7),Z3964,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2263,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4055,Z925,Z925⟩,Z1722,Z2470⟩,⟨⟨(R u65 Z403 65),Z3733,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1103 70),Z4140,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2742⟩,⟨⟨Z561,Z3909,Z561,Z561⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R u121 Z2106 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z746,Z3982,Z746,Z746⟩,(R u126 Z1526 126),Z2320,(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z190,Z3577,Z190,Z190⟩,⟨Z981,Z4073,Z981,Z981⟩,Z1751,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z448,Z3784,Z448,Z448⟩,⟨(R u71 Z1150 71),(R Z4159 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),(R Z2778 u62 62)⟩,⟨⟨Z609,(R Z3927 u115 115),Z609,Z609⟩,Z1403,(R (R Z2168 u110 110) u122 122),Z2908⟩,⟨⟨(R u1 Z804 1),Z4000,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1560,Z2383,Z3337⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3623,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4104,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1803,(R Z2592 u122 122)⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,(R Z1213 u96 96),(R u71 Z1994 71),Z2806⟩,⟨⟨(R u6 Z647 6),Z3946,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u61 Z1437 61),(R Z2220 u123 123),(R Z3103 u123 123)⟩,⟨⟨Z854,Z4018,Z854,Z854⟩,(R u32 Z1601 32),Z2411,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4041,Z898,Z898⟩,Z1693,Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4126 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,(R Z2696 u115 115)⟩,⟨⟨Z526,Z3897,Z526,Z526⟩,Z1297,Z2054,Z2846⟩,⟨⟨(R u71 Z717 71),(R Z3968 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2267,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u115 115),Z4059,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1730,(R Z2485 u110 110)⟩,⟨⟨(R u65 Z411 65),Z3759,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),(R Z4144 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z565,Z3915,Z565,Z565⟩,Z1349,Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u32 Z755 32),Z3986,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1536 32),(R (R Z2327 u110 110) u125 125),Z3317⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3593,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1760,Z2568⟩,⟨⟨Z454,Z3791,Z454,Z454⟩,⟨(R u71 Z1156 71),(R Z4166 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2783⟩,⟨⟨Z616,Z3931,Z616,Z616⟩,Z1410,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z826 65),(R Z4004 u115 115),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,Z2387,Z3352⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3632,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z484,Z3832,Z484,Z484⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2810⟩,⟨⟨(R u6 Z653 6),Z3950,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,Z2251,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z863,Z4023,Z863,Z863⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2415,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4028,Z876,Z876⟩,(R (R Z1661 u41 41) u49 49),Z2421⟩,⟨⟨(R u71 Z308 71),Z3652,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z4114,Z1045,Z1045⟩,Z1834,Z2685⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,(R u121 Z1260 121),Z2016,Z2815⟩,⟨⟨(R u70 Z673 70),Z3957,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2256,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3496,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4047,Z907,Z907⟩,Z1704,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z368,Z3715,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),Z2729⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3902,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1312,Z2063,(R Z2857 u115 115)⟩,⟨⟨(R u71 Z727 71),(R Z3973 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1506 u62 62),Z2274,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z952,Z4066,Z952,Z952⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z425,Z3764,Z425,Z425⟩,⟨(R u7 Z1130 7),(R Z4150 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),Z2756⟩,⟨⟨Z577,Z3920,Z577,Z577⟩,Z1362,(R (R Z2143 u44 44) u58 58),Z2890⟩,⟨⟨(R Z786 u96 96),Z3993,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1541 32),Z2334,Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,(R Z4084 u115 115),Z1000,Z1000⟩,Z1777,Z2579⟩,⟨⟨Z466,Z3808,Z466,Z466⟩,(R u32 Z1172 32),(R u7 Z1973 7),(R u126 Z2788 126)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,Z2200,Z3096⟩,⟨⟨(R u65 Z835 65),(R Z4009 u60 60),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1582 u96 96),Z2393,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4033,Z884,Z884⟩,(R u65 Z1676 65),Z2427⟩,⟨⟨(R u71 Z312 71),Z3658,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4118,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1840,Z2689⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,Z1286,Z2025,Z2824⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),Z2260,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3508,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4052,Z916,Z916⟩,Z1715,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,Z2736⟩,⟨⟨Z557,Z3906,Z557,Z557⟩,(R Z1320 u122 122),(R u121 Z2100 121),Z2863⟩,⟨⟨Z735,Z3979,Z735,Z735⟩,(R u126 Z1516 126),Z2313,Z3295⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R (R Z975 u28 28) u52 52),Z4070,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1746,Z2541⟩,⟨⟨Z437,Z3780,Z437,Z437⟩,⟨(R u71 Z1144 71),(R (R Z4155 u60 60) u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2765⟩,⟨⟨(R Z601 u5 5),Z3924,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),(R (R Z2164 u110 110) u122 122),Z2902⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,Z1546,(R Z2353 u62 62),Z3331⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3618,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,(R Z1797 u115 115),(R Z2588 u122 122)⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,(R u32 Z1181 32),(R u71 Z1988 71),(R u126 Z2796 126)⟩,⟨⟨Z633,Z3943,Z633,Z633⟩,(R Z1426 u96 96),Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z847,Z4015,Z847,Z847⟩,(R u32 Z1589 32),Z2401,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4038,Z894,Z894⟩,(R u65 Z1684 65),Z2432⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3670,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4123,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1846,Z2693⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,(R (R Z1294 u25 25) u58 58),Z2038,Z2836⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2264,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4056,Z926,Z926⟩,Z1724,(R Z2482 u110 110)⟩,⟨⟨(R u65 Z405 65),Z3749,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,(R Z4141 u115 115),Z1105,Z1105⟩,Z1890,Z2745⟩,⟨⟨Z562,Z3910,Z562,Z562⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R u121 Z2107 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u32 Z749 32),Z3983,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1528 u96 96),(R (R Z2323 u110 110) u125 125),(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3578,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,(R Z4074 u60 60),Z986,Z986⟩,Z1752,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z450,Z3786,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2780⟩,⟨⟨Z610,(R Z3928 u115 115),Z610,Z610⟩,Z1404,(R (R Z2169 u110 110) u122 122),Z2909⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4001,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1571,Z2384,Z3339⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3625,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4105,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,(R Z1215 u96 96),(R u71 Z1997 71),Z2807⟩,⟨⟨(R u6 Z648 6),Z3947,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1449 u25 25),(R Z2221 u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z856,Z4020,Z856,Z856⟩,(R u32 (R Z1608 u28 28) 32),Z2412,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,(R Z4042 u115 115),Z900,Z900⟩,Z1695,Z2437⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4127,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,(R Z2698 u115 115)⟩,⟨⟨Z527,Z3898,Z527,Z527⟩,Z1301,Z2059,Z2847⟩,⟨⟨(R u71 Z720 71),Z3969,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2268,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u115 115),(R Z4060 u60 60),(R Z948 u115 115),(R Z948 u115 115)⟩,Z1731,Z2486⟩,⟨⟨(R u65 Z412 65),Z3760,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),(R Z2751 u125 125)⟩,⟨⟨Z567,Z3916,Z567,Z567⟩,Z1351,Z2135,Z2886⟩,⟨⟨(R u32 Z758 32),Z3987,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1537 32),(R Z2328 u125 125),Z3318⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3594,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z4080,Z993,Z993⟩,Z1763,Z2570⟩,⟨⟨Z457,Z3792,Z457,Z457⟩,Z1158,(R Z1952 u110 110),(R u126 Z2784 126)⟩,⟨⟨Z618,Z3932,Z618,Z618⟩,Z1411,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z828 65),Z4005,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2388,Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4109,Z1037,Z1037⟩,Z1828,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2811⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,Z2252,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z866,Z4024,Z866,Z866⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2416,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,(R Z4029 u60 60),Z878,Z878⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u71 Z309 71),Z3653,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z4115,Z1048,Z1048⟩,Z1835,Z2686⟩,⟨⟨Z503,Z3871,Z503,Z503⟩,(R u121 Z1261 121),Z2019,Z2817⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2257,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z4048,Z909,Z909⟩,Z1705,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3716,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4133,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1876 u5 5),Z2730⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3903,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1317 u122 122),(R u121 Z2093 121),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z729 71),(R Z3974 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2275,(R u126 Z3291 126)⟩⟩,⟨⟨⟨Z162,Z3568,Z162,Z162⟩,⟨Z954,Z4067,Z954,Z954⟩,Z1743,(R u121 Z2531 121)⟩,⟨⟨Z431,Z3775,Z431,Z431⟩,⟨Z1132,Z4152,Z1132,Z1132⟩,(R u6 Z1920 6),Z2757⟩,⟨⟨Z578,Z3921,Z578,Z578⟩,Z1365,Z2145,Z2896⟩,⟨⟨(R Z789 u96 96),Z3994,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1543 32),Z2336,Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1783,Z2580⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,(R u32 Z1174 32),(R u7 Z1976 7),(R u126 Z2790 126)⟩,⟨⟨(R Z628 u69 69),Z3940,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u96 96),Z2203,Z3097⟩,⟨⟨(R u65 Z837 65),(R Z4010 u60 60),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1583 u96 96),Z2394,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4034,Z886,Z886⟩,(R u65 Z1679 65),Z2429⟩,⟨⟨(R u71 Z313 71),Z3660,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4119,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1841,Z2690⟩,⟨⟨Z510,Z3883,Z510,Z510⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2028,Z2832⟩,⟨⟨(R u7 Z695 7),Z3962,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),Z2261,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3509,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4053,Z919,Z919⟩,Z1716,Z2467⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),(R Z4137 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,Z2738⟩,⟨⟨Z559,Z3907,Z559,Z559⟩,(R Z1321 u122 122),(R u121 Z2102 121),Z2869⟩,⟨⟨Z739,Z3980,Z739,Z739⟩,(R u126 Z1517 126),Z2315,Z3296⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4071 u115 115),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1748,Z2560⟩,⟨⟨Z440,Z3782,Z440,Z440⟩,⟨(R u71 Z1146 71),(R Z4157 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),Z2766⟩,⟨⟨(R Z602 u5 5),Z3925,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R (R Z2166 u110 110) u122 122),Z2906⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,(R Z2354 u62 62),Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1011,Z4102,Z1011,Z1011⟩,(R Z1798 u115 115),(R Z2589 u122 122)⟩,⟨⟨Z473,Z3826,Z473,Z473⟩,Z1190,(R u71 Z1991 71),(R u126 Z2797 126)⟩,⟨⟨(R u6 Z635 6),Z3944,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1427 u96 96),(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z849,Z4016,Z849,Z849⟩,(R u32 Z1590 32),Z2409,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4039,Z896,Z896⟩,(R u65 Z1685 65),Z2433⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4124,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,(R Z2694 u115 115)⟩,⟨⟨Z521,Z3895,Z521,Z521⟩,(R (R Z1295 u28 28) u58 58),Z2042,Z2840⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2265,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,(R Z4057 u115 115),Z929,Z929⟩,Z1725,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z408 65),Z3756,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,Z1892,(R Z2747 u125 125)⟩,⟨⟨Z563,Z3911,Z563,Z563⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R u121 Z2109 121),(R Z2883 u64 64)⟩,⟨⟨(R u32 Z751 32),Z3984,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1534,(R (R Z2325 u110 110) u125 125),Z3307⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3579,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,Z4076,Z987,Z987⟩,Z1754,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z451,Z3787,Z451,Z451⟩,⟨(R u71 Z1153 71),(R Z4162 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),(R u126 Z2781 126)⟩,⟨⟨Z612,Z3929,Z612,Z612⟩,Z1405,Z2170,Z2910⟩,⟨⟨(R u65 Z821 65),Z4002,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2385,Z3341⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3627,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4106,Z1032,Z1032⟩,(R (R Z1823 u44 44) u52 52),Z2613⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,(R u121 Z1246 121),(R u71 Z1999 71),Z2808⟩,⟨⟨(R u6 Z650 6),Z3948,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1455,(R Z2222 u123 123),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z858,Z4021,Z858,Z858⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2413,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3479,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4043,Z902,Z902⟩,Z1696,Z2439⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4128,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2700⟩,⟨⟨Z529,Z3899,Z529,Z529⟩,Z1303,Z2060,(R Z2853 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3970,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2269,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u115 115),Z4062,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1733,(R Z2487 u110 110)⟩,⟨⟨Z417,Z3761,Z417,Z417⟩,⟨(R u7 Z1122 7),(R Z4147 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1902 u69 69),(R Z2752 u125 125)⟩,⟨⟨Z569,Z3917,Z569,Z569⟩,Z1353,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2887⟩,⟨⟨Z761,Z3988,Z761,Z761⟩,(R u32 Z1538 32),Z2330,Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3602,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,Z4081,Z996,Z996⟩,Z1768,Z2571⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,Z1163,Z1958,Z2785⟩,⟨⟨Z619,(R Z3933 u60 60),Z619,Z619⟩,Z1415,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),Z4006,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,Z2389,Z3359⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,(R Z4110 u60 60),Z1039,Z1039⟩,Z1829,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z490,Z3861,Z490,Z490⟩,(R u121 Z1255 121),(R u71 Z2004 71),Z2812⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2253,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z868,Z4025,Z868,Z868⟩,Z1640,Z2418,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4031,Z880,Z880⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u71 Z310 71),Z3654,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1837,Z2687⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,Z1263,Z2022,Z2819⟩,⟨⟨(R Z682 u110 110),Z3959,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1471,Z2258,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z4049,Z911,Z911⟩,Z1707,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3718,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),(R Z4134 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2732⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3904,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1318 u122 122),(R u121 Z2096 121),Z2859⟩,⟨⟨(R u71 Z730 71),Z3977,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2276,(R u126 Z3292 126)⟩⟩,⟨⟨⟨Z163,Z3569,Z163,Z163⟩,⟨Z957,Z4068,Z957,Z957⟩,Z1744,(R u121 Z2532 121)⟩,⟨⟨Z433,Z3776,Z433,Z433⟩,⟨(R u71 Z1139 71),(R Z4153 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨Z579,Z3922,Z579,Z579⟩,(R Z1370 u123 123),Z2147,Z2897⟩,⟨⟨(R Z790 u96 96),Z3995,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1544 32),Z2340,Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,(R Z1795 u115 115),Z2583⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,Z1176,(R u7 Z1977 7),(R u126 Z2793 126)⟩,⟨⟨(R Z630 u69 69),Z3941,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1423 u96 96),Z2205,Z3098⟩,⟨⟨Z840,Z4013,Z840,Z840⟩,(R Z1584 u96 96),Z2395,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4036,Z889,Z889⟩,(R u65 Z1681 65),Z2430⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z4120 u60 60),Z1057,Z1057⟩,Z1842,Z2691⟩,⟨⟨Z513,Z3884,Z513,Z513⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2033,Z2834⟩,⟨⟨(R u7 Z697 7),Z3963,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),Z2262,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3510,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z4054,Z924,Z924⟩,Z1721,Z2468⟩,⟨⟨(R u65 Z402 65),Z3724,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,Z2739⟩,⟨⟨Z560,Z3908,Z560,Z560⟩,Z1322,(R u121 Z2104 121),Z2875⟩,⟨⟨(R u32 Z745 32),Z3981,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u126 Z1525 126),Z2317,(R u126 Z3301 126)⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R (R Z977 u28 28) u52 52),Z4072,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1749,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z443,Z3783,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4158,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),(R Z2777 u62 62)⟩,⟨⟨(R Z604 u5 5),Z3926,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1374 u123 123),(R Z2167 u122 122),Z2907⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1553,Z2382,Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,(R Z1210 u96 96),(R u71 Z1993 71),Z2802⟩,⟨⟨(R u6 Z644 6),Z3945,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z850,Z4017,Z850,Z850⟩,(R u32 Z1595 32),Z2410,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4040,Z897,Z897⟩,Z1687,Z2434⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4125,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,(R Z2695 u115 115)⟩,⟨⟨Z522,Z3896,Z522,Z522⟩,Z1296,Z2048,Z2841⟩,⟨⟨(R u71 Z714 71),(R Z3967 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2266,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4058,Z935,Z935⟩,Z1727,(R Z2484 u110 110)⟩,⟨⟨(R u65 Z409 65),Z3758,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z4143,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,(R Z2748 u125 125)⟩,⟨⟨Z564,Z3912,Z564,Z564⟩,(R (R Z1347 u28 28) u59 59),Z2112,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z752,Z3985,Z752,Z752⟩,(R u32 Z1535 32),(R (R Z2326 u110 110) u125 125),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3589,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4078,Z990,Z990⟩,Z1757,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨Z613,Z3930,Z613,Z613⟩,Z1409,Z2188,Z2911⟩,⟨⟨(R u65 Z824 65),(R Z4003 u115 115),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,Z2386,Z3351⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3629,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,(R Z4107 u115 115),Z1034,Z1034⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z481,Z3831,Z481,Z481⟩,(R u121 Z1249 121),(R u71 Z2000 71),Z2809⟩,⟨⟨(R u6 Z651 6),Z3949,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1456,Z2250,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z860,Z4022,Z860,Z860⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2414,Z3403⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z903,Z4044,Z903,Z903⟩,Z1698,Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4129 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,(R Z2723 u49 49)⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1306,Z2061,(R Z2854 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3971,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1492 32),Z2271,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u115 115),Z4063,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2753⟩,⟨⟨Z574,Z3918,Z574,Z574⟩,Z1354,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2888⟩,⟨⟨Z772,Z3991,Z772,Z772⟩,(R u32 Z1539 32),Z2331,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3611,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4082,Z998,Z998⟩,Z1773,Z2573⟩,⟨⟨Z460,Z3803,Z460,Z460⟩,(R u32 Z1168 32),(R u7 Z1965 7),Z2786⟩,⟨⟨Z622,(R Z3934 u60 60),Z622,Z622⟩,Z1416,(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4007,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1579,Z2390,Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4112,Z1041,Z1041⟩,Z1831,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u121 Z1257 121),Z2005,Z2813⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2254,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z873,(R Z4026 u115 115),Z873,Z873⟩,(R u1 Z1644 1),Z2419,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
