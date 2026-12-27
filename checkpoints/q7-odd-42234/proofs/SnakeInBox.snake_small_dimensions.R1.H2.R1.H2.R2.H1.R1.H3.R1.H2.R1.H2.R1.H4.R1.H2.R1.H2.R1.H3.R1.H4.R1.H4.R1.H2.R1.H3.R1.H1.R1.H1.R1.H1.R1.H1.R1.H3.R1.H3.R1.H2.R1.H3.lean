import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 7315267629) (lf 8486430125394151096454) (lf 1071985919098699946)) (node (node (lf 1712273) (lf 17046757502) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 132505178595529) (lf 9372022478413690945710)) (node (node (lf 1946378261) (lf 136351522422836) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 16980336845) (lf 141304358904001)) (node (node (lf 99517413499043) (lf 16913301604) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689374) (lf 1603340847750348836) (lf 3473717))) (node (node (node (lf 303109) (lf 14362386518) (lf 303109) (lf 303109)) (lf 4228259887) (lf 1044949476249747592) (lf 139104127639725)) (node (node (lf 1220629) (lf 15704342545) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 17114587355) (lf 3219847)) (node (node (lf 6912532515) (lf 17047715966) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595480224) (lf 1612345298024710182) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 1187975) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 13758980293) (lf 62129856929871)) (node (node (lf 5838675991) (lf 14630977560) (lf 5838675991) (lf 5838675991)) (lf 4362543129) (lf 122060220809414) (lf 141303956185273)) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 2105567) (lf 3293453)) (node (lf 10920724719606218129416) (lf 55531042054213) (lf 132506789404873) (lf 3359079))) (node (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 14027448519) (lf 132507192058063)) (node (node (lf 101715631349911) (lf 126455112319016) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 14967070875) (lf 141304358887647)) (node (node (lf 12013854883) (lf 128657222615126) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 6913024035) (lf 3375401)) (node (lf 129204361732267) (lf 56630151028807) (lf 9150666052579048063144) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 1089543) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 40136939708425) (lf 59930565189677)) (node (node (lf 1812127763) (lf 12080783412) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 16174948553) (lf 1657386792661942320)) (node (node (lf 10537361557) (lf 109963645616186) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 1745053) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 136354877866086) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 1351813) (lf 15301910628) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 120410282221763) (lf 139104396091565)) (node (node (lf 99516071190675) (lf 16644186232) (lf 99516071190675) (lf 99516071190675)) (lf 4228276263) (lf 14698569923) (lf 9445818464106941382832)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 11658630518499585654812) (lf 14967038111) (lf 3326211)) (node (lf 127005338443943) (lf 5033730115) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 368669) (lf 11275395112) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 1712333) (lf 69826572574799)) (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 8120639513) (lf 999917328870719638) (lf 16712007864)) (node (node (lf 12953329821) (lf 117661971955796) (lf 12953329821) (lf 12953329821)) (lf 139100905971885) (lf 2105553) (lf 3260687)) (node (lf 101716705222821) (lf 125907571876035) (lf 128108608430249) (lf 3539303))) (node (node (node (lf 1695879) (lf 15301927012) (lf 1695879) (lf 1695879)) (lf 7084346957107568115856) (lf 14966972619) (lf 140203773485287)) (node (node (lf 828746454143238280) (lf 16912810024) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184553) (lf 122610245066955) (lf 140754603065534)) (node (node (lf 24741763391523) (lf 139652339056726) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705567) (lf 15369789635) (lf 3522857)) (node (lf 102816082649251) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 11275378728) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 110514274869385) (lf 132507057873125)) (node (node (lf 12013707411) (lf 12886089792) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 5704933443) (lf 141303419363561)) (node (node (lf 1319069) (lf 125356808634426) (lf 1319069) (lf 1319069)) (lf 855787295844221082) (lf 16980287645) (lf 17249018097)) (node (node (lf 8412490009117514285188) (lf 136355146301546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238511067168) (lf 1062977070778040516) (lf 3391803))) (node (node (node (lf 319495) (lf 15704563818) (lf 319495) (lf 319495)) (lf 11879702699) (lf 129207314800843) (lf 9298240007368016167084)) (node (node (lf 117110136316053) (lf 17046839422) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103722518) (lf 46734814781461) (lf 679987)) (node (node (lf 12819112095) (lf 16913006656) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 140202699612375) (lf 3514795)) (node (lf 1035923583082487942) (lf 15235326147) (lf 1044962122311188646) (lf 3490135))) (node (node (node (lf 1417361) (lf 12483354682) (lf 1417361) (lf 1417361)) (lf 91882494649641645491191824) (lf 5436465223) (lf 61030076833839)) (node (node (lf 711652314142883974) (lf 98967321215016) (lf 711652314142883974) (lf 711652314142883974)) (lf 31339638497305) (lf 8120885321) (lf 140754468831420)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 140752388227232) (lf 3277079)) (node (lf 8560081976655523119240) (lf 125908377215173) (lf 136904835899593) (lf 3309933))) (node (node (node (lf 927837191354318982) (lf 15704580202) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 16040845519) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120764072) (lf 999919527894007962) (lf 141304359002361)) (node (node (lf 29140078370853) (lf 16107913328) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 15504007331) (lf 3178801)) (node (lf 837765199746654370) (lf 118211393167559) (lf 13355938164705535475754) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 12885426181) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 128107132035209) (lf 139104127639781)) (node (node (lf 14161207443) (lf 1785873) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 12470386349580669698066) (lf 132507057660081)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 69825364418591) (lf 9482770506747171700928)) (node (node (lf 2751782947) (lf 16913399920) (lf 2751782947) (lf 2751782947)) (lf 141300197744825) (lf 1892455) (lf 3350935))) (node (node (node (lf 1368199) (lf 2064389) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1053962173398221003) (lf 9298240007367613317292)) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3825639465) (lf 47834326425623) (lf 1728691)) (node (node (lf 14966579351) (lf 14631370824) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 140202699579599) (lf 3211529)) (node (lf 31338833174565) (lf 8338874188302428700867) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 1679533) (lf 13422878792) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 6375989319) (lf 140203907735787)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 5704851481) (lf 210015244632126)) (node (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 4362592287) (lf 6778806339) (lf 3277089)) (node (lf 58827831861283) (lf 8412670172895966150788) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 663569) (lf 16644104312) (lf 663569) (lf 663569)) (lf 3557187603) (lf 12396576851988690042896) (lf 9372026984762366017710)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 1794205) (lf 141304358969585)) (node (node (lf 88253503491431971867082756) (lf 126459138850916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 1876069) (lf 3309873)) (node (lf 3288703019) (lf 127007486173379) (lf 1071986469458690250) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 4094009381) (lf 8486466157489772093574) (lf 1941613)) (node (node (lf 1204243) (lf 10201735192) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 16174948559) (lf 1974385)) (node (node (lf 2214830101) (lf 16912908340) (lf 2214830101) (lf 2214830101)) (lf 105016045559987) (lf 16980336797) (lf 17249067201)) (node (node (lf 125905692565667) (lf 139653278580836) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 130307766132963) (lf 3522869))) (node (node (node (lf 565253) (lf 1785861) (lf 565253) (lf 565253)) (lf 7449485359) (lf 1044949476249731208) (lf 132507057823949)) (node (node (lf 46732801122323) (lf 16107044881) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 14967070879) (lf 3227907)) (node (lf 6912598055) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 10200743943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 1679563) (lf 69826572574823)) (node (node (lf 5838659603) (lf 125354526933016) (lf 5838659603) (lf 5838659603)) (lf 8120705081) (lf 122060220809366) (lf 17181909224)) (node (node (lf 10805829785) (lf 136352864600136) (lf 10805829785) (lf 10805829785)) (lf 139101174472885) (lf 1826977) (lf 3162383)) (node (lf 92919941079177) (lf 55531042086981) (lf 132506789404841) (lf 3408231))) (node (node (node (lf 1695889) (lf 1785863) (lf 1695889) (lf 1695889)) (lf 132503030833321) (lf 14966989007) (lf 132507192058031)) (node (node (lf 101715631349897) (lf 128654135607336) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280873) (lf 14698569931) (lf 141304358756543)) (node (node (lf 15235113123) (lf 131955757547606) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 7181459523) (lf 3408169)) (node (lf 102815948431523) (lf 56630687899719) (lf 8855486620552901755048) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 1089553) (lf 1597573) (lf 1597573)) (lf 12684992683) (lf 5436416071) (lf 62129722662989)) (node (node (lf 5570224147) (lf 12482723857) (lf 5570224147) (lf 5570224147)) (lf 12550824099) (lf 8855378520966094717072) (lf 1657386792527724592)) (node (node (lf 12684861595) (lf 116560715481146) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 2072781) (lf 17249050865)) (node (node (lf 125906229469349) (lf 16913317990) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 130307766132901) (lf 3473719))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 129206375243971) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 2064401) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973103820838) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 6375858207) (lf 128655746220096) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 17114587343) (lf 3416479)) (node (lf 127005338427555) (lf 13356277955) (lf 131407277777063) (lf 3293515))) (node (node (node (lf 630829) (lf 12080021511) (lf 630829) (lf 630829)) (lf 62126769446953) (lf 1679557) (lf 69826572574767)) (node (node (lf 118207768879251) (lf 136349643374616) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542185) (lf 5839167561) (lf 140754200363192)) (node (node (lf 12953329817) (lf 14631469140) (lf 12953329817) (lf 12953329817)) (lf 139100905971869) (lf 1712289) (lf 3293455)) (node (lf 101716168319113) (lf 125907840311491) (lf 136905372803301) (lf 3359083))) (node (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 16040714443) (lf 131407411994831)) (node (node (lf 828750302635278472) (lf 139649252048936) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184537) (lf 122610245066907) (lf 140754602934462)) (node (node (lf 29139809902627) (lf 15302606948) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 15369789603) (lf 3195179)) (node (lf 129204361715875) (lf 113812943986883) (lf 1925227) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 12080021509) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 128107132035271) (lf 139104396091627)) (node (node (lf 14161191059) (lf 13422960712) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608782372) (lf 5704933395) (lf 132507192074449)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 1135026967093543068) (lf 141303956250817)) (node (node (lf 8412526037914533249156) (lf 16913350762) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421881) (lf 1062977070778040484) (lf 3440955))) (node (node (node (lf 581639) (lf 16107044869) (lf 581639) (lf 581639)) (lf 11879702695) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149972701069334) (lf 117112082825364) (lf 203416228479026)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 122610245099679) (lf 3547567)) (node (lf 1035923583015338118) (lf 13624729795) (lf 1071984270166769830) (lf 3277151))) (node (node (node (lf 1679505) (lf 12885426183) (lf 1679505) (lf 1679505)) (lf 91882494649641645356941328) (lf 6376005711) (lf 69826438291535)) (node (node (lf 963853893275631750) (lf 102265856147496) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279119913) (lf 5839069209) (lf 2089087)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 4362592315) (lf 1859683) (lf 3195163)) (node (lf 8560118005452542083208) (lf 7822338331541218279556) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 139273) (lf 16107044871) (lf 139273) (lf 139273)) (lf 434227) (lf 8781650092566125297862) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424494424216) (lf 1794261) (lf 141304359002353)) (node (node (lf 55528357437477) (lf 16644784248) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 15772442819) (lf 3211569)) (node (lf 1053937981860438178) (lf 127007486189767) (lf 13355938164155175485482) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 12885991488) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 1044949476249747652) (lf 130307900350669)) (node (node (lf 12013756563) (lf 1786001) (lf 12013756563) (lf 12013756563)) (lf 103916265447573) (lf 14430150867) (lf 141303419314385)) (node (node (lf 2214846491) (lf 16912957498) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 1576312102153994270) (lf 3162371)) (node (node (lf 56627600613411) (lf 139654083887216) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 61029808365607) (lf 3375425))) (node (node (node (lf 1630343) (lf 2064517) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 5167996997) (lf 1957999)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 3825639449) (lf 52232641372183) (lf 15168323762)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 140202699579551) (lf 3178765)) (node (lf 10920724719606218145828) (lf 1613893) (lf 128108608659657) (lf 3424613))) (node (node (node (lf 918828892453732484) (lf 14227767303) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783081) (lf 7449731143) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 106115288703145) (lf 8120868889) (lf 210015244501054)) (node (node (lf 12013838499) (lf 14631485526) (lf 12013838499) (lf 12013838499)) (lf 8523358271) (lf 6778806307) (lf 3359011)) (node (lf 10994520702001000833058) (lf 8412670172896167501956) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 1187977) (lf 2064391) (lf 1187977) (lf 1187977)) (lf 483379) (lf 114912858317001) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 14698586317) (lf 17249067257)) (node (node (lf 88255274378863047984037892) (lf 128658162139236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 1603340847750594628) (lf 3375413)) (node (lf 4094009387) (lf 127008023044291) (lf 1071986469458690218) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 8486466157489704943750) (lf 62129722712165)) (node (node (lf 1543675923) (lf 11275477032) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 14027432137) (lf 1657386792662171728)) (node (node (lf 4093911069) (lf 139650057355316) (lf 4093911069) (lf 4093911069)) (lf 103916399648923) (lf 1745101) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 128108474425541) (lf 3359031))) (node (node (node (lf 1122437) (lf 1785989) (lf 1122437) (lf 1122437)) (lf 3154468903) (lf 1486230763086635074) (lf 132507057823917)) (node (node (lf 46732801155093) (lf 16107315312) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 14430134467) (lf 8892402629997261095088)) (node (node (lf 6375596059) (lf 14631305280) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 14967038159) (lf 3260675)) (node (lf 96218610196643) (lf 9445602263833815416992) (lf 13208364209366475784230) (lf 3227975))) (node (node (node (lf 7379382255801213173892) (lf 10201653272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8781505959783715651750) (lf 15906480331) (lf 62129856897103)) (node (node (lf 5838725143) (lf 126454038577176) (lf 5838725143) (lf 5838725143)) (lf 3825541145) (lf 118211594469526) (lf 140754200363192)) (node (node (lf 106113677893785) (lf 16913072200) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 17248805073) (lf 3211535)) (node (lf 128104447402149) (lf 112713432342723) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 1302663) (lf 1785991) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 16040730831) (lf 140203907735759)) (node (node (lf 720660063086346376) (lf 131952670539816) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614280857) (lf 14698569883) (lf 140203773386943)) (node (node (lf 8338730055520019054755) (lf 136353804124246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 15504023779) (lf 3424553)) (node (lf 129204227498147) (lf 56630687883331) (lf 9150634525732254580904) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 12101424440460528091144) (lf 62129722662957)) (node (node (lf 10134659219) (lf 12483436602) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 1728595) (lf 132507192107241)) (node (node (lf 1286299) (lf 117660227125306) (lf 1286299) (lf 1286299)) (lf 102816351084699) (lf 2072733) (lf 141304224686273)) (node (node (lf 125906229502117) (lf 139653412798566) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 128108474179749) (lf 3506487))) (node (node (node (lf 73735) (lf 15436128358) (lf 73735) (lf 73735)) (lf 7449468967) (lf 129207314784459) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 2064529) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103820822) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 17114587295) (lf 3449251)) (node (lf 783718705347707014) (lf 13624713411) (lf 1071984270166999238) (lf 3211601))) (node (node (node (lf 9887797121271134814212) (lf 12080701492) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91880723694654925561987088) (lf 15906480325) (lf 69826438324327)) (node (node (lf 118208171548823) (lf 16912678936) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 8120885333) (lf 140754200363192)) (node (node (lf 7084274890716363292816) (lf 125358553464916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 2105505) (lf 3211543)) (node (lf 101716705222793) (lf 125908377182403) (lf 132506789388489) (lf 3391851))) (node (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 8855301943827497320592) (lf 14966972615) (lf 131407411994799)) (node (node (lf 828750302635262088) (lf 102266661453876) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614182553) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 55528088969251) (lf 15436824678) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 15772475619) (lf 3260715)) (node (lf 129205167055019) (lf 118210990497987) (lf 61030076801067) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 12080685108) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 128107132035269) (lf 132507057873101)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 5839151171) (lf 141303419347177)) (node (node (lf 1286293) (lf 128655343566906) (lf 1286293) (lf 1286293)) (lf 846779546229620890) (lf 1826911) (lf 17249018049)) (node (node (lf 8412526040113757855876) (lf 139653681234026) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744829) (lf 1044961022799544484) (lf 3178813))) (node (node (node (lf 1122439) (lf 16107217008) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 981897982156300482) (lf 9298240007368015970476)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 1761367) (lf 1859795)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 140202699612367) (lf 3383707)) (node (lf 1384489) (lf 15235342531) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 1417373) (lf 12886007872) (lf 1417373) (lf 1417373)) (lf 97318524526761) (lf 7449747535) (lf 69826438291503)) (node (node (lf 963857191877664902) (lf 105564391079976) (lf 963857191877664902) (lf 963857191877664902)) (lf 66524279119897) (lf 8120885273) (lf 69826438225983)) (node (node (lf 87650737709102135901454371) (lf 136353669906516) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956091) (lf 6913040483) (lf 3244315)) (node (lf 8560118009301034123400) (lf 8412634141899923931268) (lf 128108474212521) (lf 3375473))) (node (node (node (lf 270353) (lf 16107233392) (lf 270353) (lf 270353)) (lf 3959857203) (lf 1712209) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120665752) (lf 1794253) (lf 17249067261)) (node (node (lf 55528894308389) (lf 2064602) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 15772442787) (lf 3244337)) (node (lf 1053944579064422562) (lf 127008023060679) (lf 131407546245323) (lf 3539321)))) (node (node (node (node (lf 73733) (lf 13422862408) (lf 73733) (lf 73733)) (lf 3288719403) (lf 936859236700815496) (lf 130307900350637)) (node (node (lf 14161240211) (lf 15301640209) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 14698586323) (lf 141303419314353)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 14967070935) (lf 3187075)) (node (node (lf 56628003282983) (lf 16913465464) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545776) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 17046683653) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 7315497029) (lf 62129856929895)) (node (node (lf 1677910035) (lf 116558433779736) (lf 1677910035) (lf 1677910035)) (lf 8120639541) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 9371950412022486253726) (lf 3195149)) (node (lf 10920724715757726105608) (lf 55531042021443) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 7449862223) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 14631108648) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 8120770585) (lf 1720444884026638398)) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 69823350956079) (lf 7181492323) (lf 3178789)) (node (lf 10994736874783114616866) (lf 1630279) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 1319057) (lf 2064519) (lf 1319057) (lf 1319057)) (lf 417827) (lf 14027448525) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 16980336853) (lf 141304358969537)) (node (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 1603340847750594596) (lf 3391797)) (node (lf 3288703013) (lf 127008023109831) (lf 1071986469458493610) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 1646665) (lf 59930565189709)) (node (node (lf 1812111379) (lf 12080021521) (lf 1812111379) (lf 1812111379)) (lf 12148170915) (lf 16174948557) (lf 1657386792662171696)) (node (node (lf 4093878293) (lf 105565599039546) (lf 4093878293) (lf 4093878293)) (lf 105015911276715) (lf 2072789) (lf 17249050873)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 128108474425509) (lf 3408183))) (node (node (node (lf 1220741) (lf 15301640197) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 113813212455107) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 16643981329) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 14430134419) (lf 9445818464107209818288)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 17114587351) (lf 3285391)) (node (lf 127004935774371) (lf 4765294659) (lf 128108608643271) (lf 3457353))) (node (node (node (lf 7379454313395251101828) (lf 11274616839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 14027432133) (lf 62129856897071)) (node (node (lf 84023517438318590189256710) (lf 128653061865496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639529) (lf 122060220711062) (lf 17181909176)) (node (node (lf 10805813401) (lf 139651399532616) (lf 10805813401) (lf 10805813401)) (lf 139101174472861) (lf 17248805025) (lf 3244303)) (node (lf 101716168335497) (lf 117111478853827) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 1433735) (lf 15301640199) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 13893198023) (lf 140203907735727)) (node (node (lf 828750302635278484) (lf 136350717116456) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288604825) (lf 14698504347) (lf 140754603065566)) (node (node (lf 1351717) (lf 16913186902) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 15772459235) (lf 3457321)) (node (lf 129205167038635) (lf 56630687948871) (lf 9150666052579047833768) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 128106595147973) (lf 13429734148749316948012)) (node (node (lf 10403094675) (lf 12885426193) (lf 10403094675) (lf 10403094675)) (lf 837768498751226002) (lf 5839167571) (lf 132507192107217)) (node (node (lf 10805813397) (lf 14631256122) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 16980287693) (lf 17249050817)) (node (node (lf 6641602578041397330052) (lf 131957099724906) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779568160) (lf 130307497435301) (lf 3522871))) (node (node (node (lf 188423) (lf 15704342533) (lf 188423) (lf 188423)) (lf 7449600047) (lf 120410416439491) (lf 9298240007368016167116)) (node (node (lf 99516339658901) (lf 17046683665) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674166186006) (lf 1744981) (lf 811059)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 122610245099727) (lf 3482023)) (node (lf 1035920284480454790) (lf 14161584323) (lf 1071984270166999206) (lf 3342675))) (node (node (node (lf 1286289) (lf 12482723847) (lf 1286289) (lf 1286289)) (lf 91882494582086001678942224) (lf 1941709) (lf 61030076833871)) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023605) (lf 5839167513) (lf 16980484285)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 17248690337) (lf 3227927)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 132506789388457) (lf 3178861))) (node (node (node (lf 1695919) (lf 15704342535) (lf 1695919) (lf 1695919)) (lf 8855301943827497287824) (lf 16040714439) (lf 140203773485263)) (node (node (lf 1270031589472165906) (lf 105565196386356) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 864792845361676440) (lf 120410684874907) (lf 140203706269886)) (node (node (lf 55528894275619) (lf 15705260138) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 15504007363) (lf 3309867)) (node (lf 129205167022243) (lf 127007083520195) (lf 13355938164705535475786) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 12483338298) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 128106595131529) (lf 132507057873069)) (node (node (lf 12013723795) (lf 14362484822) (lf 12013723795) (lf 12013723795)) (lf 11363446580124630417428) (lf 5839151123) (lf 132507057856721)) (node (node (lf 1548445) (lf 131953878499386) (lf 1548445) (lf 1548445)) (lf 855786745484361882) (lf 69825364418639) (lf 17248952513)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 1062975421309026468) (lf 3277117))) (node (node (node (lf 1237127) (lf 16644087928) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1053955576194228418) (lf 9298226494919463764140)) (node (node (lf 7822230220957683957892) (lf 102264782405656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362543157) (lf 52232641470487) (lf 1859763)) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 140202699612319) (lf 3178761)) (node (lf 26940786663461) (lf 15235375299) (lf 132506789404901) (lf 3375461))) (node (node (node (lf 1679517) (lf 13422362631) (lf 1679517) (lf 1679517)) (lf 106114751783085) (lf 6375989323) (lf 132507192090855)) (node (node (lf 963857191810515078) (lf 109962437656616) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524816023593) (lf 8120868937) (lf 210015244632158)) (node (node (lf 11208532131) (lf 16913170516) (lf 11208532131) (lf 11208532131)) (lf 4362592303) (lf 7181475939) (lf 3277083)) (node (lf 8560118009301034107016) (lf 8412670170696942895236) (lf 136905372803273) (lf 3408241))) (node (node (node (lf 401425) (lf 16643981319) (lf 401425) (lf 401425)) (lf 3557187619) (lf 62127843434573) (lf 9372026984762366017742)) (node (node (lf 120409073901723) (lf 14631206964) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 2072795) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 17047437438) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 8634112179769926238370) (lf 3260721)) (node (lf 1417261) (lf 118211393151171) (lf 129207851638955) (lf 3187075)))) (node (node (node (node (lf 172037) (lf 14228168788) (lf 172037) (lf 172037)) (lf 3288719399) (lf 1044945627757707400) (lf 139104127639757)) (node (node (lf 7748434236364146507923) (lf 15436226662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 14295916739) (lf 132506789224625)) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (lf 35738222026781) (lf 14967070927) (lf 3195139)) (node (node (lf 6912548903) (lf 139654620758136) (lf 6912548903) (lf 6912548903)) (lf 9445602264933595545760) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 79791760533807327459983364) (lf 17046741118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 14027432139) (lf 69826572574827)) (node (node (lf 2080579607) (lf 117657945423896) (lf 2080579607) (lf 2080579607)) (lf 4362543145) (lf 122609976533143) (lf 25233924152)) (node (node (lf 10625473221738958618640) (lf 128656283091016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557138605) (lf 1827025) (lf 3260685)) (node (lf 10920724719606218145800) (lf 55530505183301) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 14027448523) (lf 140203907735783)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184565) (lf 14967070923) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 6913024067) (lf 3227941)) (node (lf 102816082665643) (lf 56629748359235) (lf 9150666052579048063176) (lf 3359091))) (node (node (node (lf 1450129) (lf 17046683655) (lf 1450129) (lf 1450129)) (lf 417811) (lf 14027448521) (lf 9372026984762097385646)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455803985946) (lf 14698586269) (lf 17249067249)) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 1603336999258325028) (lf 3424565)) (node (lf 4094042157) (lf 7896134315035445444742) (lf 1062978719843958954) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ea44bc3e914220172449c3f50b8a1082446c0a5052d22160cf859e809f2bd40274841833e1acc2cf880d947e1f823d8c2ab0f1b200c3c4c7f10f111cc640185778fe21f12030c175052628ac5034053802600542bb40518aca1aea027c895112e2c8c44a807b00a201f402780eb1106133c44b404f80a2225c44a807d00f6013c406854100c2133c44180e5016e00543618895112e020403d80631082014c406873107b2132c44985c5080a1072398c5d10996224a030c2e500c112f612581be80a3225444b8b23112a14542a08b25112e0144030c4cf1105014644480bb112a225c247808100fa01ec02f884100a6203406b8273002600540468095012e03b415a82ed05d6221444880510f1a1cc43d884bd09960f7444984210ba20f6420e405180c2014415782ad033e0d441ad8353113e22c444686e9062e19a40f94b2580fa01ec02f8841164a2c9c45480d505ca03b2593c4cd112d2c9602f8841011a035a591c4cd11512c861258686963f0c641494b1d8c7e1b5a58dc2e30d892c664f4857c962f155c2be4b15886e13c23d0c6f30da11cce39987a0962719342ce4b1184f60ab2587c64d0b3d2c360608b0b86a60ab2584c19f0b412c1e4dd82ac960b155c30383c30af52c0e1ad8b01855628543c449d38aae18142bd471f8ff21c7a390c721077a274a4e5c9cb00b92bfe13982ac95fb193455c4afb86360e3a57cc2cf04ea0c6c149473b8e76013257bc2790e39270e290889a8e3b1c744e14af58a3a226a579c0a5052914be251852e95e30eb422083d895df1c34576850f14612bb6368851114e11cd639a87fd13612a3e2438a8e95d7128c24d851295d3198c0d585ae95cf142c5278ae58da228c62868a3095c71b9c375837713e92b8622583d295bf005c1fd85ad0b62198c0d64add88960f6256dc6630d512b6603e80810aa12b5e01b803b09922182567cacf15ab18b44e84ad38aca1652568cacf0c522742567c6d1068a274628189d0959b0b9c0a580ea95970d0c1504ac987e616b251bc14b146d2b1e35582370d412b1616186be958706940e947a78fba1e9a3bec52507e2131a395c77d0e562b063f686be957f18ec53a4abd832e16d255dc54701d52ae61ad86d8956f298c5554ab58ada16b2559c7b70c861cd43fe86de95630ad43634a338c8628ca557c65913e52ab63ff87b695570d6c36d4aa985ca1b1a553c2e50d912a9650487b695471574550c3e30b392a7e2b386ba8f2b114c3ca4a9d85b628da54dc285065a0a7a393c7490e4e1ecc28d4a73894629ca415c82b0046209a54cc3ab08012a5e07c83168c47188c02d47698e661da254ac6530dad1d963f88764952728943db40238046008450e4a9187a21642547c6230d5529c63138a70951b190c545c5550b392a262aa85a0950f1554321859e950b14e4541c6730dcd2a061fa85ac946b1ba451a86ea94ff08fc0384a7d8b7e1b0a53dca770f391e5622a86d686531e541944a7985be1b1a53bc7fb0ef929d653186d694e7147426147b98ff61ee2538c62900b528a635f86431451285650a86d894df149c3754a6d8bae1b0a535c3f5098d169632685a494d31e143ff879a8fdf1edc50e472d8e5a1fba533ca630db5299636c8a638ffa1cd4530c7eb0d7d297e3f787f10f3d29762ee8a2c94b71b6c22e86d894b30a1418847538ff21d4a52bc2670745295633284830d4d1d9e3f987c70b3d1cbe397876694a71acc3bd87ff0fbd14be2978a51886213c2527c62d00b529362e38a4b85d21b12524c65f0dd1291e38a86c2948b14a42614a398f0a1cd451c4a4385be1b12520c9b90ef528fe39587c2947b14542614a3b8a4e130a51cc761037928de13383a48f071ccc3c14a358a76199c0384a338e6a1ff436c4a31868a016a517c7090d8d28b617186c894571ef43c04a298db2289e3f58a258ffe1ff2511ca090fd528863f787f10fb1287e29884c8943b15542bf401f8042007c14b474580ba285c3a24a1b8b721b0a50cc6190da1285e390875301dd28563f88802942714a42a84a118e8e1e963f487a4941f1c0c293855093cf279c3be4a0d8b7e282e38886c28edb1d5c3e9876c94131ffc3e04a07878215fa502c5550af9280e37d86c69403126c26149ff84e61ff440187350e5a1dec3cd8789052a0e3c06d82ac93fb16542c9844d0c4a016a4fdc5950b2611341e949f588de27d24fcc1ef0c0117c62ab86050be127de0d385c70b611f2e3ff87ca93eb090c03849f38df21b9a2f9c5570be527c62cf81bb0f821ffc3b049ef83be0c4a4f6c5710d7527ae33286f30dcd27a63dc89e78ff61fb2062c0c50186068a4f2c78b0f8f1f743e341a38342068c4d6c9ad0009278e2ee86c293c3059c2cb49df812e1aea4eec37b0a761bba4edc37106211ef639787bc93b3030415649d7833e0aaa4eac72b0efa0a524e9c71f00092746280805a939f0cf430f49cd8bf6180410c844500b5272e3a289c9809a1cf6390873c938f18f42cf49c58e3a028c4e1c71b000927062b984330bfd26fe002804d0e361fdc39d49bd855626ee3f589b98ffe1e124dbc6f10dcd26d637886e88c3f188430f805a93670a14196831093630d9436c49af87ea13021f5c3eb085f10bc1dc49ad80ba1c7c3fc874493571d1402e49a987620eb42fc49a7834e16c24d2c0b10965268e15e82c311dd) (q (ReplayFast.packedGroup 6 0x15540cf87910b4212e415748598bf220ec31c48558bf6165c410c1591041214615182a1042a0642426c5c50d91212613a82cb02ea0a4a422c353057e0e3241fc433077120ee2fc820d0c012086104818e902f09ec1a982bf033e0aac534838c902b05cc50248118e1e2b9a3ffc56f15bd006641a80188ff7208442247f9903e1ffa3f8c81b0ff51fa641d87f88fcf20dc3f847e5907e1fa23f1c8310fcd1f8640e87e48fbf20543f147d3901e1f823dac82d0fbd1ebe41487d28f3320443da407f902e1eba01ac8250f310096012803480e308c403f4047804a011a021c025008501160128044803b01cc016801c80230044038400f801e01c2006c00d00e1006643a8018908b218400c47ff90ba00623fdc85500311fe643e80188fe321e400c47e9910200623f3c87100311f9642c80188fc7213400c47e1908a00623efc86d00311f4e43480188f6b212400c47af90a200623ccc8650031019e033801880cb019400c403b8076006201cc039003100d601a801880d301a400c4037806e0062002c799000901763da805c8f571ed43d547298fa61ca2026c7d300991c963e987248eef1f4c3bb47238fd21c8a3afc7e90ebd1d3e3f4874e8f531fe43d4476b8ff21daa3a5c7f10e951e463fd87e08eb71fec3c847498ffe1d220aac7ff02a91ace3f386b28e971f8c35947498fbe1aca39fc7e50d6512663d7849882ab1d6c0aa405d8e960172394c74900b9013639f804c800b1ca400247258e4a0012391c723000927e62ba89f893ff0aec4ff4aa58aaa2a9256fc01115bd068e01881a2967312ac59c430d89560c32571c03b15c52b463868ad08e37008438d4ae98aaa2d62551c63d154516962ae85a494970bb436549f78ba6292a23cc2ed1705094e2b88ae8818f00bc063425180ee0942127c077049d04fe03b825280eb01d409f424d80ee09320bcc02102f105ee010817a87d300cc1f4407980f211e201fc57113ed007600e803e96e717443644ae18e122e2256ec2df153501fe03f8bb495330b6c5b9448b80762a62202c02b15c1100e0158adc880300ec20243ff80760ffa1ebc03b080509be01d8400816700ac1eb4047806a011a040c0810915009e01380b2816b009c05a40b7804e02da135c07f04d509a603f8268829b01fc137407d80fa0532021c0350085011601a804493eb00ec4fa40d1806e034206ac03701a9034e01b80d2836300e40d841ad807206b206bc03701ad0f4e01583d28173009c05c426d80fe09b20cac029032906be01c81ae836700e40d943d980560f621eac02b07a90f6e01583da832300a40c841938052064a0c7c029031d2d160138b8695e311045a247f780562bc238dc5550abe1584002817b0e361fdc3ae4bb5840e09b25d9c4310bfd2ec623d841c96471c4c5914baf87fa16d25d6c7fd0db12eae35184650d552ea64ab8ba789ee252a5c9cb9312692e96218856d0cd617e25d1c5c70d912e8625184c0973f0fd420d4b9d808203b23bfc7f10efd1f363fd87cc9737077c1224b998c2a185c02d4b978c3e1b423a1c74300b92e5610681f2845f08bc11682aa8e4f1c9c02e4741809a1ed43a04b9389a225225c8c5d30d912e3e0a483a08e3f1c7c0024b8d8b462e2e05d83dd098d1cf6026873d0ee52ad61fa8ab497130ccc3684b87811e042405b4b8582c2057c1874b83808203aa5c0c6690ddd2dfe31d86ee96fb065c15741a1834215842cf4b7b83de0c3a5bcc3ed09892dde142830e96eb1c0c5374b7383162a6a5b8c3ed09812dbe25186ba96db0af44794b6787ba2d9a5b5c04115992da64a484d511792d9e23a841c9647176436247c196461f02365c5dd0d9518c618b830f02162732311c6250c4518be31780590c611f163f887c50b3d18ce13d836505f90e0602b80550c650dfe1c0806b06fd2d961b68b638a321b6a592cb2513612d862d18a15942a1f125afc23d03e5279e4f3829296bb1444287805a96b7142c286805a96b31afc51185a0955f0a8c14f8113016927ee4fd802b0b2927ae557886513d52d5e15f8b4d84f628d61a982aa93d727ac45686f9146a1be45a6866716a7149c37347e18fc21aca5a6c8ad13d62d4c37c8a6d00e214ec09b8b4d094a10042634b5582fe164a5a6c53b15af04dc2614aaf93d622b437c84b50a62128c37586e7155e2b5c3338071026a04dc27884c90a022d325a9c6f914f929fe01c8a7e96a3199c1bc86e893d714e44f54b4f84ba199c3544b4d876610da5a5c5cb0d852d264328070968f15542ab8984901b0f8c359880d0b391d0e3fb8742968b0eb421b4aa58b3a2a942bd4b43893a25d25a0c2c305592cfe13a82928d17092c34547bb8fe21eea59ec6fd0d8d2cee3898a7c8bef17dc278404f809e2b623d1c55d0c9a22123c7c7a30f1d2ce600a80951629026e04d80fa915b22b427b889a966f05d414b4b358de6197c3734b338e621b5a598c5b90b5d1f7640286890fb71f743ed4b2f85121aea596c49b09812cae1aa86d89653181458b44ad8026005c2564af58b9a1aaa062c2ad018a0aaa3a3c74700b9270e24d89ae861b005407c8b1480c71ae421989c1061a13c202fc2cf0d7d013e4e18af5009e018c02f84f30a792c9e2aa8b08964b1a143fec7fd16471ffc3ea4aad816203b251fc63d0aba1672508c273052522c60ba8a048f0b2ab43c2489f8c06) (ReplayFast.packedGroup 6 0x6f40188580983713dc4b54ad9972e0d145ad48958a2a2b0456c8894958313dc41248958a1a20423b9c2d30d7e1fb43dc877302ea2fdc18c8507112a207c2868b97165225423b9c7730a0e253239bc73700391dce3b98895103e2b3c4a5477389fa1434412889b102107064cb899905a62b04169883310e60e1c20382750f7229dc5f8850712a6306c4be8175052e1afc05284b101461fcc3f582810e5e1ce43b9801d038206f410f82509837143441a88a51021302e2ae879097972f945e58be789ee25ca4e2c57917cd0a6613a83230531160613a817117fe0a5c4e2873a87870f0c3058580868f28641a3881097cf302c4b94bcb85a62f9a453c565186922462478c56833309d45e5819918a61d164488745183621dc453892f06aa318260dc2750d7e1fac3fa89b9144a1ccc1b28c5f14b61b644478853123e192c2688c1b0e4d1d166298275132e21cc451892d06aa0c6c35f87ed0fd629dc3ad8a25052a0bf417d8a5b0db204943a2489198a60bdc4488bd9125e1afc3f58a2510f92f661aa8c5f17b21b6a448c997045b2244496419984ea1c3c43d88ab133a266461f894505a61fb43f58a770eb626e4512817117ca137462a8365055a2e1c4d8819914b604a4116863f00ba2efc3b7808918653156268894497cb2f9461f4bcb9796315438c836518a631345eec78314ee1fd43ce8bdc98a70b4c165892e989b31341b28c5918c618ec31f864318ca1fac3fa89b90e66317c4958929124615b46294c5986ca3164631c6d91006201c396873317bb1afc5ee4c59989a0d9431d863f0c86316427e8c6318cb1afc49789911312212461d897e98c71fd43998bdd18be13344904c5998b23172630cbdd063605ae3cf879d0f361dfc3ad8a2502e22cfc17e816b05f5317e18d8bda98bb249462dc84912d531664b78c3b12d9313613a899710e6228c49682d306aa0c6c62686bf0fda1fac3fa8a770eb62894399829505fa0bec52d86d9071e040c092822903b931364cb82d3125a0c6c13a86bf0fda29dc6268c578a0e254a62ac70f133a266461f82d30fd626e451283650db218ec31f86431326262c2b68c5112ce314e1fa85b5032e2e1a628c9751883133459bc4f312ad270e169851504ea13544b389c3186a255c4c080a5166d2f2e1b286db1006201c3968733187e1c3c5e58bdd925e0c6c5ee47dd97721afa124c64b04921f7436c4561833e2e1a0cdc5610336167a61dc56d0c3216ec62085fa952316ec54841dd987601d20b5ca5b0db205ac0928229135618fc0ee4c4f8b26165c2e883d2989b0b445794c4b8b721b22624c5c51501311e1aa8bd186362f42622c3550db5310e2cb88210bfd31064108592987f2f2c4ce4c3d8aea1aea61dc7290eb130e653b8a3c986f067c35f89bb170d30d62dd8a8083bb1dac0ee4c3383ba0c02618c16b052d2f363f987c70b450bfe13d8bcc85070bec17f828301dd26f60cf89bd0d7d2226444800d0022003c3ef4a918aca2a42617c49b096530b6091808901dd30ae11081be8f271dfc3c9472b8e560a52614c00f0f31309e00787e6984b159c2cb4c238ada16ba2f6c5ed03b90a66053829898431f1c39f4c1f91fe190c47d4ad595aa1b42390c5c115010a0660e87490afe0a043904c1d8ab6156438f4c1b82520ab260cc49109261c7a60bc5cb0b7226644c58bd58c86067c5ea86d8982b057c0f84a3d8f0e200415686db017628f2609c48f12d130461a98932981f0fd4262407380e601dc0e04c0d844608b40dd4c0b906e22a4567897e977f0ab41178bbf018d30265e088c6980f190c494476d81de1db40ee4c0592fa18fc4bd480f814a2f044074c039782230a600c57503ca17ea5ffc2750646029c14a4bfd8022003401c4bfb807a06fa5efc5950b22055c5ef4bf98ace18742cb4bf782ea1cac59f458182ea16023a2c087020208a43a24ae58a02140c5724bf58abe15844d64bf38c7e26c25f8c2d302e309d40b84bef852e12c635684b10afd2fb632189b0948329044244beb8922124c38e47658d861b1c39e82eb118616e45eb88c48e7b2f5c49385b912510c863bf8765167e0c8c190873c97d3145405d8a0091230d5416b8a668a23206c448892b0da2144430f4be78d7e2f96513887897c706740cd89ac97c316542c88bdf842e063a5eec8e717a2265a5edc24b071905c6190817105252f66399880697af21e41b282b9033e2f563c68b8697a717443614bd184960b2c1c64bcf85d61b325e6c3650559272e2b285b90b590da61b4836713952f2e16986be9793155c3c8473d837a070410f873d04a12f1e2e286c295cb187c5724b4991362d2240bc24b102d2f162aa855712da19a44b74bc384ea1e425e0c2eb0d8d2efe3a78746977b21e43c888009777110c22583b897732ee416b82cf11a12ee646a82d311dd2ede401872d176b1afc5c4c2c7057a2342424c31b10912e1e13d82aa83c307842fe4b8389660eac262463183de18c25acc2c9058e22ca593c23d04820592587c1ab0b692b9e0f78b990bf511a603784690c0220ec0f84adf807600dc2624a6982720352440c55d161d21f643c8aab120d21e61b286da90eb260c4758b27131921c62ba82870d7521b62b785ac90d30a1c35d815d053d01ee15082a7050e0642023c07b008d219615f82c11165218608a84b290bb00ec01c85b48973))) (q (ReplayFast.packedGroup 6 0x8bc36c4be783da17ea5f2ca5b0e4d2f761ad82aa9633052c1d247b382ea1d7658c86be8a371ca43d984cd0a3505e65f5875d02f11f06125819f0f82167a5ecc2ed0d8d2f5e01a87e897ab092c4224bcb8e2a29e201ac4f700692e9e1b986fd0dd52c5e0bb8b16972b187430d805a970702c41504b298bae108a4d6c3e507ce26b2579c3490696016a56cc2ad15831e3c3594a9389a6233a52fc4890841293e1d5840094671f0c2cf49d5855a271e4ea8786938b0c441058316844b1a1451086be82a708940a981da9387296418a823b172925fe0c585929283155c31f857b11532c843dc87d68ee7155c3b98808914b1abc14948a38ee615ea44dc55b04ee1e423e0c7c10d0d22564dc8749055a0aac2af80bd017e068a448c2dd153520de37e8bc0906b04cc068483388b204ac4d54831855a08ac157482d8aba271a414c00f002200da412c14b01d9207e26c89428caf195c2d7481d898a11b4245481b89ba24d240cc345101f13dc44d882516b5202e13283a08f030234013476584ca1a9a191c507059b13cc4ba42818e2a2f02116c4a312e10706266885a82d71afc4b9401b80361f2a014c2cd15e5007624788d88037007413a801b0052070443d88ab133224c41aa831b059605aa0e0c3230e0e13dc55881c114ee1e74492835518bd0706383892518ba0d5462f8a1b0f3628cc4b640298e2a00a44cc81c1130205d41168967130220e4455887b0e2a145413a8a4717821b1c46682b506ca1d9414b87810ef629dc3de89b9144a28f4156836714b6123424d8129017a26ac14089568ecb0284052895709362cb439ec4b30ab31414190c40f04930eac1ea422d92ea145c28c87150382260441c88ab10f6145413a8365057208b43bd89b9144a0ab41b3873c845b05d441c88ab10f609d414b84f312ae123c0528819119a26ac0a5881f0491070650d898b06ca0ae45ea402980520702027c7810f7a2022014c2b904ea00a402788030f761dfc11688091835013e38a804f064108b638a804f045a05d43b282970e8a203c2ac4321936218fc190473d935612dc0618c1d0e910c8619084f712dd0c865608744845b20a43a2897a80530ae438a8a1b0a1a013c01488030f120d945c3819f105a2042014c715009e00a20e0c715106a22943a2898f057207044be81750aae1c541b282750d8e0bac464822d0ef629dc3a4848d112228f44b1422d84ea0a5c0528c5683831c540e0401b803a006c11689990e7a24c2116c22d0e7a206c38382f7009e0c84493817510fa200c15c87bb0efe202459f892b063214345cb43218e7a1c1c2bc83208e7b0b2c5ec43218e7a1b0a116c92d06aa0c6c16586db1006201c3bf87890e662cfc1c681b7170d006e00e8321003608b44c081750e2a09d41b282b910f22f5c401898b0efe1e245e38297055a1b1c05080bb05d6233405280c112ae259c24d84b3170614141ea422d8e2a0d9415c8c170d85006e419887910061eec3bf878900361c5413a822d0eca20244ae8c0305a20d9415680bb14e625aa3b2c71512f630240ba82b9052e02942838950845b0e1c13a822d10120d9415c82ad01821d92404c175165108b613a836505720ab436380c105d6231a00dc8310e2a21e4401801b009e1d1200dc81d105205d4405880900361dfc3dd85590786281c15c822c906713dc4198bd712d920ce38a8a1a90631c545e3804f077e20cc0ba88370e8a20c45a388030f7615f43028bd7130920de5eb882c90672f5c4bc48318dae2c743218984877f1c545e943218e2a0e1c4cc88331146229441a883112821d144c78a4717822324168803d10f2200c5eb87bb130e16e44be81750aae0c841df857e90631c545e38bd7130d007600e87cb91d213dc46e47458a1a2b62258c5290a4a2ff217cc9d315262c720ccc4cd11b1007600e819918a609d43a2416b82d6317a0ccc01d033209d428882f9133a30fc4a28be505a61fac28a89b909ba233462a814b12ce15442248365055a020405d8461098d0be613a84b112860ae42838955138a25fc0ba8831132218fc2ab8a0700c21edc3e58a250be20be436c4831915220dc5728972903f11d42a8481982ea09d40b88bff052e272405183c3183a1dce3de873e89630b4c35f87f30e5e1dcc03987ed0a0e206425847358d7e1cd43f548198a0e135c5d344b184ea29dc00f87b910ae24ec49a817507860a5c258822d0f211dce45682d30d7e1fac512802997e600a239cc4d712950d9e1b3862b8c961b622c0c62b149d0d1e1e089d280e701cc0ba889c8057134449c4029805225bc4188ace80530d1c2b38619005200ac2cb45598a0e207a288c999064713dc4b8422d8ab2156c2c041c1906a22945678970803b066400e8c53038226644988c3f06aa297c62f41c198a60704626836517b9070662981c1132e2f6449741c198a608b45ec86bf1032223c42987ed0fd61ee453b8a2517e21b6c36b8b1d0c76190c324892b125230ec4938bf706320c8c28883690786248200ec1991796070400e8be71339007628a82d30d7e1fb43f58a77144a00741b286d90c7618fc3218993131615b44e188cd18a2052c4b38551114e0fd423f84850982128c252843510b1007616986bf0fda29dc5f88275003e1fcc39787b9080e1dcc5ff8895183605d41e18073052e272405284b10e721e4400e85590ab6) (q (ReplayFast.packedGroup 6 0x85c153407b815e0b7403d4c298b8a106a22dc8ad002230a21c4c46b094613c450f810d19ed0ca60ff84c30936129c05a41ff811a0342083c2b9033e15540ba857f0f6e1efc50489b90ed21e0c65e85a105560abc4df81bb05260a5c22d812703fe0e240838743065134b635b85b110da34ae12081ac9a5322b4282850900b507c62ff85f9047a07c25adc8ad1a4a0d245ad4d278bf2349c2fe40c586a60b0c0624d278aea08ec0f84d25915a14345cb4ae5915a1c245724d23915a0f442c8859510c2113c10b805a96470ba45914d2188ce0ecc21a4d1f8b8e16ba68ec28d05161f7a68dc6750ddd33de0998cf69a33043c03e4d178b7616ba68ac0f50629344e32688fc99cf176c6734d1182961542687c52b1a1b19943734d0b80821072351c8ad0d4609945ad4a4f826e027a0e6ca4f115a07340214d0986ca09ec1594d0781920192682c1a703a52a961e08aa49a0711b453f4d01915a175c244871305d60ba40218b2908420eac2014cff84f623b2585c2b7161533f6488817511a533ee09b837c99f313c408680fa99ef025407d4ce9915a1bac67486e6905322b400688289843308451f4cf58a7233ce33786e699e319c437449d9848619ea4e3c9c713b133be456800f002200343f44ced880233ae20f8421088e0f62674c13713e9339e02081d4995309045fec8ad17f92af613d8abc803706d400d49418c0a250264bc6d3192d109e2b98426962f0b0465446098c122c5a33cc8ad0212016a33bc67700de19e200dc6d3003526b601989ac992f0a4400d4be380622f8a213c427192d1ece16987b29927155c649446988e211a2589c55d162520ce0198832961f15c45874c8f8aea323a3a2c6690e89305611c8c14996b119c65a4c6782b2319a41ac0951069339620f84610845338e456800f001a00443da4ce1915a003c00680110fe12b265648cdf915a0034008800f10b929fe4568a7e97fb003c5fe4cdd86ca2e1a66dc2e516e52abe0098185155d284615b8a1093cf0c644f34cd985161aea66bc821061d3356009802699a7029415d829499a3174c6654ccf8162333617082a299970bb43644c7186b631c2664c16103592fde5fb87c88f2f05640c8432b8f2e0caa50fc4a3143d331e00980b696230d4c5884cc585c202c45ce4cc385c61b1a660c273055d156e2ad814f0af928e651c82ae997f2f040684a4f9652293c2104cbd8aaa167a65dc4a3169132e60ab8190996f0b5c35f4a1586b615540cf8a150b3d2eb631f8bad16411f160cf87c4996b0ecc1374cb3850a1aea658c2c3056132be1c1815f062d32b63258cab86d61b62229c45308ba1a12654c35b13b12996161835b14c9329e151808d155d32961da826e994708041c64ca181f20c5264fc51d169130c61d883d893bf1e443c389d8813302644ef427784ee30c264ec0ed01d6023406b4c9b8842293c2114c9986b61b7264bc61b079617e423783b8992b0ce45bb4c938c0a17ba648c0150169323e0f785fe990f0a8c14f8113190d3236142829f19170cd419b805a99130a1c2b582a3053e164c2ca8113089a321e10c805a990b0de433886ee990707b418782430bf518ae110862a9903171c5164c7f85c60b940214a2184961afc510868698fb113c08b805a98f714942394c798a1a2d6c538833b0da122963dd877f114a15fa63bc3770dd531d633a83750dd120561438289102931ce36c8a5b18ae088c4d54a35926228d448d49e98d7e27a44e94abd86ca26c4155863b1579220e441800f002200343e94c7184e60adc1554c6f8ac20aac156819f018223122b0c95f0ac22432579c2a301262aba003c00715e512c600384b09053001c4144581800e16025cac00717292e5e0038b9695ab001c56a4ae5800e2b925fec00717f92b9e0038ae68c63001c3184067800e019a032c00700c900de003803680d3001c0344039800e00e256fc00715bd00ee003803a90bb001c42e4b5d800e2d72311c0070c452d6e0038b5a9733001c5cc4aaf800e2aba576c00715d929c60038a7095df001c5774acf800e2b3a408c007102128c60038a3095a3001c56849d1800e27424fec00713f9016e003805a939b001c4e6461f800e187a4e7c007139d31b608b810d06252056003881498d7110421a4c69842209b2633c20903e1319608680fc93cf0af413989e70d7d303615082a505c6064240ac6b915bd1d162b685b482e7001c3a2416d8aaa05cc0b689bf181905b6502881502d930365f189ab037608044e449bf833a30342cf47458e1e1d120b9c17302db05b44df4c638ada19b45f34c6184de132262fc64d0db1317623885f898b319bc29a86ee98af047c09086da98ab1bbc34886ea98a71c1c3614c5182960e6a626c2790f2130fe115821f071930ee19c82a4864b0c9414981fd83fa0e3261ac4590b3930ce0f68600983b090c1c14c1b83da0de418b4afb856e0d4c57d4c178c7e1b625f2cbe50db5302636386c30ba60bba519c19f14651c4e38985d70d99300e0d685b486db0db415681290db502fe1b680bf05591e5e026879697ff0a8c1c982a487530ea42124bf78f1e0aba5f9c3770e062fc629686ea90831afc3a487ea8ecf067c16387670d7d041631e855d108100d611b826a80170e44082838c80131bd43734007801600240038035000e002c00487e897d71484375422f86d6) (ReplayFast.packedGroup 6 0x349e12181e11a4d389e3f287e300321e643da8e25905a388e3988c5e9bdb37b43fd4e218fce387e3fc84cd0ff538764c9898b0f4623a270dc8f51bcf23fc47688fd11e623446f388fa9b8f247413d8dc69c3319f466f4ded89a21f825c9cded1725381e7038958888311041d683d29c2f24644cf8c97120115862b088da9c2b37b44904e139236268464b89029c23243464b88f49c1f255c706c9671c17132c4a24e09927e132c4b04e07928e132c4b44e05929224d426988bc9c0709d418d82fc9c0301bc1be4dff95e20eb40344dfd92d2251c268899e99fb33f44764d139a2623ea6fdc9930c9a262a6fcc2e1054137de28f80109807171c6014df586121aea6f9c2d708b537c62668d6a905b067c4164def93460adc4974ded899a135c49b4deb93421b6c401872d0d7e26726f4c4a9095601a2386c70d0d4d274e4c1899513a6266a6f3c27b1bcb123c0824de3895212ac0334dd19ba226026f0c9571bbf13344b34ddd882a111c1ed434d80ae01641a640b3881e0eac0594ddb8d8221a26ecc9a30d7d373e6e789809baf0a2c11f8dd583d205926e9c37906f6003a6e5c515168e26846e586db10061eec6e8c57b1b9f264c30289989b9b259426788ca9a9f353c35f4dcb91be25e44bd8c5f0e621e8a4a0c987130a25044944dc9848608ec2fd4dc791d6267c48282d311d626344de899e9b3714542bf87b7144a1b6c6cd89589b8b26044cc89d31325370e07480eb021e02da6e0c55d0b3d36fe4a9848f12c536f64ce8dbb9332264c474898b1b7318f42ae87669b6f0f8c5894db58ae233625c1c2dd170536ce4c0887b1156262c4748903020f09cc0834a93952625a26d8c94512ce134c4664a939526251a5a3cb4712f615744bc4daf92ce255c6d6c4cf119936ae14f82a505c202d217cc9991342264c17c89809b530b3c5fac2731379225644a874906d62fd268acc8b1a29369e09b8133062d3696099809501ad368e0768b91008d36860ba82cb0379367e38b8d109b3b32f451186be9b37133428e89689b330d841b189aa902314344084d978d6a159426284c308da3292328c19d0ca2167a6b8c00f1ae130862ae8c209aab0d2431486d098770a1461d42078d4e1a8411882070b9e09a2682c05b1aa63552575c17d1a0903fe25184a7021a2bac07f844f0886323a6cac44b1aa5364e24485509b231adc15145bd8aca069c2de4d8f82fe27ea6c6cc2f0162112c5ae80071b17061c1534d898982130c1fe80cd105130be0588c2e97b70b5c5ed4d6187ea35826c3c23f035936162b285bb1a45360e4048605115136064fa84c6804f12cc43080269aff14ac0044d7d84b6073a6bdc3fb007535e626d84d7117535de65485b08b7b16f42d84d7587f616d26b9c2350d4d35c600680110fc935be336866b105135b63308663105135ae008800d001e1fea68ccd190aa135a608a80b49acf07540e9820f04d935962b8856f006d358e107826a9ac317242d94d5f8ce619d44144d5d831a321c2cb46a5894625b212ec25d0d49356e22787091ab60e84088805b041a0c4c187812d051a13dc07e4d5b889e084c02d810d18da0c44118828b04d6184c0f94d5985d20e741cf8d5784c2044402d4d55815e0a82566c6bf099a135c4ae893b159a0b1c46f4acd856a2b341618926959b0104566814b019a2e740578d5504b60984414805b07e211fc225841c9aab010456680cb02962e740578d5701761b4c0e781971aaa0e6c1968d091221355e0c3817d00b61ebc24283ed078a10726aac041159a033453f823f07e211fc1c28421038a224234ec69d0d2a086a6a9c341067e016a04ec33b0d721b441068c65013a0c5260ac6b50c0220ec60a4a7b895212ac3da4293871a29ec1494d518dea29ba6a7c2c9058622e2313caed0c4e1b4428780069667193459988809a9b05f414f46278c4e001a529c8490aaa294a5f8c7011a96199c332800f06ee2fc20f5c1eb001d352e37386e9027614ac1ba800e908315744204d498cea1ba2651c315026a03f2198c331065e016a19ec33d0676016a4e7c6b513f217ec4e78219088a18e263cc70b18f108161028ca283fb080c0fe4c7d8d6a26ba456c8ad18f931fe4568c7e990f22b46434c8d915a323263cc8ad18f132264568c8882e722b40b94007915a001a258c8ad096116064568580972b22b45ca4b97915a2e5a56ac8ad15a92b9e4568ae68c6322b4318400f915a003a006c8ad00190046456801096bb22b45ae4623915a188a5ccc8ad17312bb64568aec94e322b45384aef915a2bba567c8ad159d2046456881095c722b45714a31915a28c2568c8ad15a1274645689d093fb22b44fe4043915a010a022c8ad008927d645689f480b722b402d49cd915a273230fc8ad0c3d273e45689ce98cb0c54187813518c91246248849303452ff60bb8a05040a0a4a27fc8ad17fa0034008800f007616ca27dc8ad09fe13ec02d4d478d72127c2508d45854605f401b4d438ad215ac3f34d41915a001c3688d3f842e0a92613c8ad0022309a4bfc8ad031625fc2ca844d190d34f64cd835b125934ee25f8a689a731abc1574d378aa211240404cfb947e279415644138a4e29bc373824306fa33ec09884c70826154269ac8ad0a4e29bc373837b13ea130426384a701a134ce3888a6c991722b46454d31842a045c1a64d2f8432)))) (q (q (ReplayFast.packedGroup 6 0x7141224303860623a2747c06700d2019470c4e8d86b624a2745c7f90fc2132c3fd4e8983de0c5a5d9c28517653a1e142832d17053a162688d6a9d0713344af4e81929a13344ae4dd59baa003a73fcc8f00d239f62fc8e4f0cfd39ee4ce8e7992ae39de26b89449ceb18fc48a4e73931626044cc88e91262190c50a4817923a26344cd88eb102e24ca202c4f308091ec667f891b131626644748903186e067c32189b105721ec2738c6430b452d864698913120e067c1ad8b609ccb397c4d044059cca17442024de593162664474899312ce37944ab4e6f92f22384494884911f539b60ad86ba9cd71dec4dc8b569cd30a9414f82e501692fae37d8bea9ccb13dc4ce8b331cca13cc2024e678c862caa714c63b1c51399620783d116d237820ccc6bf05ae06625abc19f16ad398e68888128333066446d4e619362389436c410b988a042c36b4e5f9c3a1cc45784e5d81820bfa6f6c00d1bd9396e236826e9c4321e471089149b73266c4cf8995131a36e44754e59922e325c47f4e33922a325c47e4c1198222472609cc1312b1388658e89169b9b095c10d4c5d84f60b1c7104c0788623172085cc071259026e085809a96d314745d042018d12080434248139b9a38cc5b4401f803e204a72bc3e30fe61f1c5844e55921a248c1a985609ca7337c587885c9ca3023401b42a385b60a8a727c5f9047a17fa717c9b1122138a648d89b1134138961ad89069c430d944de4df5833e36726e5c731165533fe1398cfe986f0d9448d4af19236262c4c9864d136126a648d835512610c2e2908c54860705d448141e5801a03ea0dcc91b133a23a449882c706a630da04bc44b012e079425483ad07620c2c57881b90b1a0c0a178c2f10c8618fc4c242f1930e19344c741b989e6025c0f2830b09522bc41d883ad0372112c1dd83db0bae17742e284a913520bc46e58df49bef147c2394df593422d1c71687c31c39372e570833b0706349c18486ba85e30d444e8805b01ea372c27841e58372025c22582f11bea2ccc2c2858d0b72174c627849d09f607944a04df5889606e4178809706a22ccc2c2858d0b72174c627849d09f6079435d828d0516389a599c44b09e60f62184c28516650bc62e585d707a906e617881b90b1a025c254830b15e20ec41d6844b060713e402d86bb06120c0c2788df71a4f08ec11a821a935312a47108df48373025c178830b09e606e2185c3b1075a12a42ff8dc913520c2c278813b1a4d06e627b809705e212a4578844b07b60ec41d683bb037212a46fa457b8af61ee43eb8687133106e60dc8e2186f214d40084e1783ce17fa6facdf509e13846239801085e313cc1784af182762bc26e3c6bb051a0a2c56f4bb38b0a1aea599c28b03252b3e2988a5113ea1b9a0f2c37306f205340f286ba94a314c45d04307850a38a2178c0970896100c20285850b7617542e6830709f2016c17889419b92079c2fd85ff086219fa234c1371051105e4cf899111ce26247128996860f100c20285cd0baa16ec2c68585012e112c1bc8373029a0bc427c805b03ce07942ff84e3153d0bc627b8dbc83cb0c1c181821a812f112c4a085850b1a2b3c6e481e505e2025a0f2c017166611a409d8010812f025c56789410b0a37242258417093a138c20285f90bfe16ec2e6867f1bd20794723441789e6025c56789410b0a37241a88405081e16ec2ea85cd051e0e1409b84c710e2371c71a8e17099a384220ace1112d10a3e26f85f908e219fa04bcacf128216142c6844b051e2ccc04b82f189e6313a147c4df0dca17e204bcacf128216342c2844b012e2ccc27c84f309ee016c2028417082a16ec2ea828f0956138c2ff81e51c410a3e02d8dc906a22944147813702620ddc17880eb1c5e30da147cdc917660a3c35d4e4d801a220c26787f894a321c41be8d111aa60e6414f82a7051202d2147c28f013629440064b3389522cca725c2c7137921c635d88710512019204bcacf128216146e484a30d762ccc72584fb098604dc04b8bb3006d2cce00a84331665392e2028d9b881e2e82567c941159e0f341e48d9b1c9313dc7074d9b8a3a366a723c4f900b539164ab848f12cd390e143828915bd366e56780150952366a720c4cb11e12ffe5ff8d53016a0b7414f4e3f92162424265890c9c7b132c4b34e3b822a045c1524acf89e62b3a6f5c06d1bd538e64c9894512ce262c551899899f7030467d4e3784861b9a567c9410b1a161420285bb0baa17345674399872e0e642a84e359216256464b88f29c67136c26688be959f13dc71946f78dee2b3a719c44b189e36f2688c7031a2137366e689549a4f11c40084941928238cc26f8d27027613cc22584031862005c23480109c6713cc7194bb383ca003c2ba8bb29c5f2ee4432892e986f246c4c5899d186e23a24a0c4f3128138ae6a982a09ae7090c6b94deb80de0e126e8c4c719ee13c26cdc3ad166738ac2784af180da04d457884f0928313dc4a04ab38e122f02386c2650e19250622583db08061fdc1dd8e2f1c6614541a881b90bae17144d08b4713323744559898a85f323844a08978837314541a88981132626844ce82f90aae17042ed898b11d22ccc6f581b91b3538ce3fb8403002a38ac25484f09c63255c4b384cd133938be00a8e2b095214842784e2d8f723742715c10d026a03ea714cc8b0549) (q (ReplayFast.packedGroup 6 0x279c6a1c1ef1d1217ec6e4867e93cf12a42558e7f09de1ae40b387df0f6a006432186d906a2279c1884a9b838a0bcc2648c250ace265c5f38e7f153610b421881ef030617ec02d867f1b9231b25f3c28d01f2391c27889411b9210b4218805b17ce003254dc1c5132e01a4033867f0bf6079c40b499788660ee42fc846f1cf9161e64781ef02ca10c42fd82410cfd13264d082f3132e36a4264899d0a2a161c1788a75056a323402c8816899326742c3856b0ad21ad41428d43056a2a6c6468059081e1324034806500ce1fc42ea8df29a870bc435f8d430fd6175451284c90db20d447234d438d7e1fac51286d906a2350a6d4c997038a36a26f6c4a9093a128c2558e1e881f0a1407c840e95470fb41dc499785e637b42ea8e2d1546145475288030aee265c2798eb29547267435b86b505e2132407c8e4709e20d4465a86d9100615dc2608e38899315ac2b486b503ea01a401d806500ce1f842648e84932f26244a1899713222a8c28e89649d6714745c94e2d9c5a205a73dc993147e2662716cded038a06242cb4ded85e60bc45db8ded0d6e350e7238e2d1a85391e07c89c5102d38b62b585690aa61ed43b387989bdb0bcc5db81c51c5a03dc2cb882104aa0a2c18b4bb785e22edc6f64e2d9c5a071417985e7102e20841788677041e08540c1899d0a972edc18786b9051a06bc5da82450fe61f1c1f5801108b6152c67143eb87d601a2716c1c50b2d37b61a88416976f0d445db86d884ab208412a818e9a0b0b746824be7826e2f9a6e8c00d184d36a62cb8c61831a205a5f3c115013d2e6e00780111bd92d7e0cf85a292fb19745f3481789ea391a348c35106251636008882918c11616218865b0bf115ee2798b9285e713cc179454b8f461f8a103cb5f040d103e27884431916101652c8315047607ca1e5c98b11d226744988da912050be610a834e85e7173473d4259894613c407c81e303be00ec1fb814c84ab085418941f58ad215ac01b41c5812e2e6c22584f31d990536254801101ee13c2096c4cd1299025e27b8097029a2fac0e284f3089604b41ed814d0bba3b2c1ec84a9002a30c43fb8eb709e213e407d806d1cfa39920e2c4f3089604b41ed814d0bba3b2c1ec84a91bba30c43fb83211d6e025c1dd84f109f203dc02d8e170cee11cc00881df038a1c5475a83ca838b19dc6e78b47134238b417882f90f861f5c2cf8197048a091c2bd868712f9053622584f3025a0c842a5844b09e604b41ec84a91d6e13e43fb8321029a3744718414d89e638c422584f3025a30c43fb83d909523adc27c805b1c2e2d1c27880f707b6377419080970776131c0a6899d0bc219dc71684730fda004435f8255038a0cd419889a2829b12a4278883505ee005c2ed81af04b21a446c980dd1d6636ca096c4f7081e025c5f5812c825f04bc69b412d88963adc279858d05e6101425483ad0792103c76585d3002e00542c284f1021a03ec02d806d00d604b473e81f5029a1c5469b414d829a086c18c8e5f102d103e27b840e9da70d946084ecf922a24744898afd120d384646d895f12c2067c6e0440f85e610141d684a91d6e13cc1d584f11c62043467b84c685e7025c1798beb081d37de35c84e51389103e27b82f309e637dc207854a9bef0bcc279844b07a60eac2a5ca511c610bce179858d0b0a13cc75b844b012e2e6c2e985d1189e110400a84a9075613c408680f700b6385c6f284f7021a016c2608da50a95379664582851cd1152e33b8017035e005405b854b08e600440ef824504220c3c1388de48a97011c2a580e51b37255c70a896697670bc455c4b9b89ee1a742798eb71b3638c234ec4f31cf51a6e2a583a085e73adc04b85cb18aa16342798eb70896173422083d309520eac278810d01ee016c5d982f306762b5434d86911d9e1a72179c4f3089617342208eb707a612a4278810d0b0a016c70b85cf012e0bcc4d08e1d0e623b4212cc4a909e203dc12c8df717360042179c71704ca0cc41d0839d02960bca6fbc4831bed096634f82591c213ace183828504123aca768c93113162bf44c94ecf83be384275ec03b006e131a6ffc4f11d7a27141468dfe9d9b16e42e283da9d97172c2eb83da9d93082c2ff4eb78a3a3ada763c98d11d62654499891d105a3b164f28b569d7f0cc41894eb79d7e025c5f584f71d6d3b0e1d086c107353ade75b8ec31d7e137c28a844b07762ccc27983b11b9a0f6c72785c513422d1c7528e2d10013ade75f85d10b72161476184df0a2a13cc28f8e7d1c0e3adc7524ec39d7e112c2e585d709e60f6a760c90911ae24f45ab891e93df0cec4f74ebf89ee14742798e309d7b0a2c0f183169d772c844744eb988e219f26e6c51f0a4600421e5c3cb002e064c2f183c51b993ad6142832d05be3ad275bc8030aee38e275ac30f04620e721e5c58d079637361988dcd00b50c2618283090435385626584cf117506660cc8e149d67322c1874eb1865e37360ef8dcc9d5f0d6c49741c583be071410d4ead85860b1c46a4eab8df22d42754c961099e231a5bdc28b16f53a261458e889d4f09a43534ea585e21b5a751c96109a224fa750cbb914e93a7e07b83169d3b0a3435d4e9b88da11c42da4e99851615c46ea8e978356003a74ac1e302c91f4e3e987f9099e1fea749c28b1d1d3a46457887f130623ac0838904838b) (ReplayFast.packedGroup 6 0x1b54095859f0b3a067422c851a864f11645af4297893a185c40b400380060a5a04bc3bb113e025a14bc4f713250826104879684f31fac4dc87f30f8e067c2d08b8b056109de05d84c68007000c102c4f7131507de16386be814f115c1d440038006029c4748ad111aa3ab435f81538fd6289457e40a7858e19346fa4003800a237c05385e509e6101c4a6800305b2230c3d187c90f8e1e3c3f98acc8007219c44e88270c9a2d1c35f8a750fe61fac3e38a25162619440cd8c5f08b204ac3a387a5000626b43934003929a000c26683e8814f00145a386830976054c450886f105e25ec47e88e30f6605d416986bf0fda1ee453b857f09fa10f44a883bd014e07dc4e840a785a6183c3e787d10e82029c13b8af7052d05b60ba82d30d7e1fb43dc857f077a1ecc21e87f30f8e1cbc4df87f50e661fac5128a7705e6194c0b6835f040905b616987430f9e183c0248bfd04f205b2102c2050c1e1f3c3e887430e82315c193838e85e705d416986bf0fda1ee42bf83bd0fe61f1c39789bf05a61afc3f987c7033616742cf87eb144a1fb453a86d908b204ac4198be3183231320a9c0050976054c56888fb11c20b4c35f87ed14ee39bc63c891282a712ec56884bb000a13f43ee87f30f8e22043f58a2518be19347508b130e5e1fb43e687b917722d1c26e82f302a60d6c46a41538c1208ac22c807306ca1ecc0ba815289bb1f743f987c716260f743268ea10a2a2e8474044bb800a262c4c088e91bf6240c1698df4893b1c5c2448765102d109622c812b0e4d0e9e2448d9e82a720cc2bf86070ed61ea41d38153084a17ca24ccd79103622f21b1c501000d048e13d8e031616048c04481a284a326c448b408193623b3a002c4f7134200144ce401f89461312002c081003e001420385d504a20d8c35f82c711d1102e2c5861b190d0d8e3f58a2513162fb44cc43618abe1672128c913122e234c2a586430ece1afc35787f30fd61f1c51289b906c1020e24e89a4800b0944040801f0892179c0c5800503162fe440b400585e20d8c20586030b2e154c2b4856b107221ec4c5894515e21fa4268880304f6020c2bb874b0342167426b83df000a1262205c36305e2262c4c9894513322bc459288030aee102c58943639212134448684d709ba242c61788b684a3020400f8251080e175472c8cff17122ed43f987eb0f8e28944dc8361192e307c4d84361909e222c48988d30c861d9c0cf8cad06da1b5c2af82af0b4612ec22c889684a302042bd851d03b3128c5d084c3196a055627884f919ed01fe15e88f0803f26840aa86110ace0204224801f0b2e06340c281f1086601fc0ec87e680ff112400f81550c22159c2cb818d010206142e781f1086601fc1288c5d03b21e62128ca7b165e1ed203fc07f03b312ac597401f933a02040aa86110b9e112400f4169833a30aa00fcbb50fd628940b4801f122505a62b381d91361007e67f8b89176a1fb453b801f0fd626e43f987c70ace213c44588d311da067c4de82af06d605a40ecc63b10a905a653a859f0336168c419855f0e3e02144f0829682ab02042e685cf0d06160c48e898d132a15744a388eb133e21fc41e88af1bfa12d413d82c7033e26f435f836306c20d4c3f687f30fd6302c39787c71372370458482af0c9e0f7c0458d9900ba1d1c38f87790e9e07640aa8169018e09445fd45838102173c72f454b858e234a224c589012d0bce3d188d081030bcc04084178c3a205a122c35b126106be36d86d71a7a190c7464081835e161c179858b0b12160c04085d5048a152c2248416848b1f7c196828500b20154106824509920d445ff837106de12740d88e951c4e0fac008454b8fbe0a1402c8d5d066a083415a830f06a236e435f8a270a9502060d7858705e6162c2c485830bce1f7c54c828500b2357419a820d060e0b84187831501ee0e0c037808109c21c6468c454b85e21b620d7c58705e616242c187fb0d3a17540d74245865e083418741af8cee36e45db82f10fbe01641978213041a13241878ebf0d720a2c07b83eb035e152c1228dd08ff726744d186bf1342289c76847df889e18d22c3c2f30c4a205a224ceaf133d09a60088ce3184e116c4148ce10fc61f8401d855d143e2b1472b87fa84ab14d4686420785e61bfc0e285970b9e0bcc2c38255031a06144f38c8b065a112410387df06f20dec1348dd10cca1a9a3efc7df05e5095640b85cf10420bcc10782150306295412a84c906f20dec6134587838a165c63085868fbf0a143ef831693cf0a1420284e50d75161e2c382f284ab09543efc4e118a9161e2e788210a42205c107821509922e2462a835106f20dec52a845b19c62fd444442f389ee0bca26fc19f0f4609cc4f28bdc89930a3465042f3838a0bcc26485670b0e279c3ef89970fca12ac26f8be6932f12a44cb49e789be279a2c3c5670516323c0f78587085a10c42fd818300b619fc07a8dc91d11279e4f384a909561f9a4f3c99717ce1f9a3efc4c90ace07143ef82850b2e06146f68a9e8fbf13242b382f30fbe137e60384df1cf91f7e4f384c90ace0bcc35f8c25095212ac73f843109de350c3ef4c2585e61afc2648567038a265c5f38e7f086230943ef8a9b8306205a3efc7df00ca019c75e82d3173617543cc49e78992159c17981c50fd628946128a9b095212ac73f843109de))) (q (q (ReplayFast.packedGroup 6 0x13c427a84368bcf01b470042978e0631da067c3890d2a000c2b38199052e179c34e8671089213cc0678de08d2b000c1c484490dde13e434a469d8cde17d634e8816852f0e242248701102d056e04a87dd1671033e2b384a3052e130c35d88290266033c01b84f102b617d42cb470183122fe237bc5670f651bce0c280648d3b10c441d4695972a1f3a1c4c0030d2a13cc34e83891bc11a763a08de087131bac12184a30ed6130c4fa838910511a56001870312622b144c589810aaa000c381893109e6246c34a8de0818b09ec06246958fd626e43f987c71316128c52884c307ba02ec2ce863b0dde0d4413d8b408d1b153c64e4625826204dc07545858d3a093216dc2db1c5514c66df879688b70dd41bb8cee84d309841cd42079a16204a0dcc91b12ae259c247827b0e9106660018521000606e413481990e9e161410385670cb21844642845b0bf637440f7858c84d3000c2908199123206e42e689430b9e239c4c4800304d21bcc3b286f70a62264449789650aba0c2e1f181e484d306644ce41e596ae27945844199800614840dc8199000617340f285850c4a081e13482070d1a1b9a134c625000617342e785690ad60c2c5a8858d06e609a2312c0030b9a173c34a8701040e15a42b5830b0b1a0de4134c00d04d116163d2800283cb159c32c8611190a116c2fd81e503de16145cd858d86f60bcc0324585894627742c641e58ace16120ccc0030a42000c62a8003037211243a787d109e614c40cc837706ea079425484ab17e2387a0f2c81709f213d4312826514aa07920ccc53106a217342e781990fd626e476084d10fad1f7622184f08faf158416388da8fa3196430887cf8ace37243d9c5fb18ce165a3d2c74f04a906e627b81b88ecb1bcc3b247a1973216120dcc99d000606e4380852109e614c45c984891cc51e5e13d87908373000c3a781b90f2e13cc2988de08f2f35544e841b980061d3c29881b90f2e176c3d9800313a218a419d87a08a6314c43d247b38fba1fac4dc87f30f8e1fb45dc89811316240c4b388e904e612e20dcc4f703711e9625187a483cb07940088b1483731e5c2ed81b88f2f000c3a784f31726128c3cb8a6e8f4b31543cbcacf0ed714c456b476786f20ef403347658cb21b9a2fbc6b501f217dc264474f8dfe000a3a0c5310dcd04b6254812c8c8f032c01b421f8f8e1f6c3238cbd043e1a1a38fc11d00e91a763d587788a07140c30f46518a1a187a327c1e709911936280833d0da1177e07c806889f715543218a050f6e1ee450487d70b3a2d9c342443d85c202bc0a38b9c800713dc00140ed887a254a040cd2f09f5000e00189a0800b30bc00283c71c8500166178d951705000e00180051301000e4c58081000600144ce85df0bc2193435f860f01da233426d8b3681db147415a80ec8c9b26643f987c7151a0f745b4860f9882259a076c14b008203b4075808d019a0af44818ba107e20fb401d860f105218c60d28d7c89bb0af457f443d89b62322115c1ef02c90206279899d010214746f0408193160204002898112ae000c4ce8ddf133a376425a85550fe61fac3e38a25056626644558643151a2a1c36c822b0dad02064c58005010226021f4c9991262399c48d408192ae26746ef895707d2267426d8080812f2dc472140818aaa26740408ac51261020640b80050006177c27a85e10fda1fac3dc8a25012e233421e82f1010110f6170818709460a5c72184dd190e38a460043e9800600144ce85e1087a253430784f5191a0b841f4443d800a000c4ce85e112ae10f435f82b509ea3234307c187102d10f626689670aaa1fcc3e3843d05e216741ee8ba0887b0a1427c84f5102e322c0c381e7099236aa0aec19102ba056421e400389ee000c4d0460785163a522f9c28b062915fe2bf8a2b142117ae11d83108bcb09d43a4459b86620dbc1d045898f7229dc5f787908b0f0b6c0c381ce80a7014c74e400389ee000a2c1c31b059e0e32039c33100e5000e001899c880f185c2034425866a061c142829e845708ac212457b878224822a5c2e71631146e2b984331075137675e8e430152333225dc42d191d000e2798002893b0a347238a4f001910f621e842d0bfd116e2b984330b0a25f40a6443d850a345402d40038006176c73c4407866a098c0f381870435000e27b8002877b15d41458630864f323c5bd842d06610bce1468e4685b3194c1f3859c8007000c4ce42978ae610cc551400389e613dc0014279801a116a011c4510b39000e47482c7000a000c2f28023156e0b6453a41f799160a14039c311061e03d4039402389ee262c01188e8825b15cc41f402383ee00142f2812d0aaa000c3f987c7004613d414b893105e60b5c13c4297852e18ec442419d833a195465e42f386a226a41428c8b061e2dec18881e7032219e415242798aaa145413c8de082db136c466407383ce016a011c5550fe61f1c15987ed0f72008c39785eb0d0601cc481895705e605b416cc63b052e24c2159c03300621682039c88705a601ca096c0050bca25e446f81f70fd628943f987eb0f8e26e409683bd05660c9c16c43bd8caa32aa193c45d064d0ace357812b02521b642cd82b285b32534433889d0a3504b628a8489025a0b5c16c89271b3e230a096c89d10ce25341de812d0a2a09e44ae43e989b6230a1dec7f30f8e) (ReplayFast.packedGroup 6 0xb2c26f4021804205e24c8c6b71d2510161428404931307bc4e7498796e6368a367c6cf1ab5261602c8d4080f7015403d497d850a270a4bcc36f1d690fae6f483ea925f0a2c6ea4919802e34b2351c7170d451d9e1398b0a812f1ae404b400589360012386c6710ecd161e13085868c5318a438649158e06352a485c5651a2d22b62ba8ae68e770bdc7694681870e1a0221dc51d0e75029e21d80a687530a446f7430588760ea204dc30501350f5e1428d1c83b30eb46354171843222b200dc01b0e0e0f5a00ec7050d85006e00e81710036128c260873b148e0f7436186c909861c4415a80bb12160b8c48a856703b2025c35d491593420bc45b088fd1361242e00d801d0d861c443648a470e76242c1768e129217246c4c58931120626844d488cd025a0fa247ec78d05fd2386406818b03ae074c12d81b291672d5c474487185be1b22406c1851911006e00d801d148d1c6e58488b2814b029415d89c68037007448d898b1262006c47089a11416227459588030f12028e5ab8a2d11d1006e4b388711262246c481831b04ea255c247898b10f623841a982b7014626841f4801b1006201c3bf874b0e662cfc192871a8d031ec416088b483e3159c30885910b2611040c6818503e114c67278c670bfd0a5e17686c4839b0bb45b94171803a05c4523873b094613041ee89811316246c00e8a0b033b24c44d08999113a372c546417192ae262c00e8967091e073414b8e0d0e2a26042aa891b1a021b3415a82df05d206e4481819d11d21dec0b842978e2a26042aa86e7052e290c31d894519fe20320e6c95712ce123c4c589810aaa246c00e88e1134207341f488011786240c29886c8839b259c70587110d9a1a040e648e1803a22ba46fc715179d0a5e38a86cd05d60ba40218beb15c60a5c1ba8399083e11fc0088b328c2f152430b8422916f09ec1608b0c915f1bec36146818e2212246c980e31652185e21083ab1665073638884890aa2044440b807d00da01ac0e686ab0d52185c34048718e220f5a413c0c1058a2b6216cc5550f0e1e2c3c487910f8e200c24a849705b22a245b281a28f630adc15d88b88ac3248c26788b88a630b8c7394415891e31145e18800816b023c08480b487af007436143c39222234c47689071b0624521b1c8f90c0a23f20aac36315a904b618d89fe803b13dc00e40cf84960a4a00ec98b09e6209c06783c30ba210540ec81550ba633fc5f586fb0dce18ec1a8812d10e214c400e88371c360ae41eb8e1113ca15821ebc2b907ae133c45788ba87af24d445e895107c633ea096c0cf0ba2076437d86e7089219bc1eb812d17d61bec373866f048617441b48297106e35ac0078e4c803b007446b88db0f62238a457c48f099e0f8c61088c6914320a40068dc2882b033c20a83c30ba2076220ac4f308291f9e38a814b05d634dc0368c9c882b209c0aa80cf082a0f0a3d8c55d101910562e885d31c6a105472087e70ba6174464b8e06878713cc1e1412386a6048a1e1c0cf0f620f0c39dc4a308b7130c26086fb19d10f0e0aa8cff0f62209c0678e0f0bba246c4cc898112ae23a44b38903091e0ae40cf83c308b624c45208a3487871dcc4c9436986fa0a660988d36833b246c41c887b115626644c0895711d226844b38303113a09d42aa848f17861acc3a487c310021e0c3db819d05b20a641e183690e761b7c28c8742913f0f0445147b18f62033c2ee81d91c1d22764cc86431341225e073854d0d8d222e227863889f726044d0830309f51ec641381550f622682438c6eb0dce1bce2f389d8869b38bc4c1415589e60d34067882702aa2fac37d86e713b22f2c2f34155869a033c0aa85d10892159c0ec8beb0df61b9c338866f07ae04b4445837d082e21c42cb84ab0de5222e41b8297001e00346b5888309a61f821a6c0cf02aa174c1a68e648a63245c4c7855d0a610d3641381550892105c1a6483d850e2aba3efc2e5015e051c6d146f781aa027a1a6c5670b2e265c0c6818503e210c41a68de3165e019a1a6c67f0ded055641e8155069a033a0aac981104e266441e81551342190c48d84a311d2130c26080bb07ba2a2c3e4878f0fbd05560678155069b17740ec41558946033c41385e30986130404b815507e20fb467486bb0dfa1b044408575069a376a440ce5110a121561e08946907b033c48d898112ae259c2aa883d0df61b9c31d84cb128a17744748bcb126220fe7628884907b033c26589450bba209c4d080cf179639ca22dc6fd0dd61b9c337845a8a6323942988a32904f13cc06788270bae24f44a781d90996257a413c4f312ae033c2e589810aaa175c4a2891b0bb207644b3848f104e2f2c185482792060c0c13a8826906724ec4a684cb12b920be46d892311ea0b2c13a8060904f1d243db8a06903713e405b47fb82ae00e23f3c4cb1211007600e88da8fbf067c68447d7802a03423e8ce0b12ad0c2e48d894511d20c2c49847cf826215423d9c73f0d661f1c3c78aa11d811e9615c89008f2f13dc4ce40cf89ee033a051c0c301462752067c0cf13391db64c3892d16ae23923b5c98512562d5c471476586a62c1a067c4f7019d1d3e1c6838f043a046c3b64389806e130a0ccc8f90aaa23ea067c199019e0e246de434d869a10da1c4c38909e6175473c474188de11ac1dc80688d3b01b4035867a8d2b)) (q (ReplayFast.packedGroup 6 0x1a364d08981133224c447489bd132506960bc8a5d1c9105e60bc835109ee069431a43eb8ace0faa31ac98b134224c448188e9113a1ed41398625833e2c020d2c4f71c9205e40d28dae899317ac264828b00cd0fae20b82f99282205a0d2c04105da18941c1806f03490a5e6e782f1131626044cc8931120622a447441a58bba010414b82ed0d1a326a0bcc17909ee36ba0bcc1791c9213dc3868a3482f339242e88635034a010c361817900de152464d4179834a18d427b8e490ba20be40d88b2f19de0bcc0bc42f989ee0be20d2c6351c9217441f5806b01aa0694255828d01f2027c1ebc3d70bd506960d285690ad6019a0d2c06b00de284403381a502fe24ba508c3c915e2205a1f5ce490c6a13dc2e882f9165e33bc1798b3707d62ccc0bf8a11069e16545c283cf0c0e016a59bc5690ad601a2599cb5507d50d3e508834e87d70fac1e48068965f174429180f705e6034c09e854d0d850be64f382f919dd279e2918ad88c6b13dc72485d1166618d41798a2b165e0a2c0f4830f062e279c07a834f0b252a5e1468a96965f2f841e480668c6b2f4c0d885d10e0e2cdc5a082f302f20be621884f9160e205a0bcca2b05f205e459783c9079e163c31a8068965f16545f08821165d05e62c88593079220840bc830e85f32d442ca859114220be25a8c3c9079e05e403489e70b2618d6303863493cf20844f382f89683004400788891ae2338c006827919c20adc00c835b04e62ce60cf864316012cde29180f715b20bcc51588171bee37fc5784b338ba201041768b3300d60bcc06b8dc29667359c0d9817f170a31a40eb4b2f85160c3a594c28514b20c3c07a80f9041239a2592c2171bc92c8e27c807d0aa12c664ab8945162b13644664b1391061f8426c89ce8b3701ac037823d19520c5c18781d101ea0be20e4c0a51199042e2e58a0a814707240518bcb0215095e12b859a961b0bac585c14b19392c1e2b381e7172a17fa57fcbd90bc61b0a281c7070a05083e107895095fb09cc6694af798ae0e3a578c595042e1642573c28d153d2b6610280f705e63a24032420580d601b41024ad78946130426183f107da29a42518ebd1ca20bcc1b7849c95ab240c1398903119a223615d888c95a3067c46a48b3923622cc49845338bb2332a14dc4a3050a1aec534803b01f217dc2998d3b001a027c14d85ea959b15ac66c45eb8bd60c52563c4c30982032c1f681f519b22b7a55bc3b5174128ce51985fc955f032c2624aa392ae26044a283c11b6529ee56f80d116f129a61458c3c8fe3128c26084c314f60fc43f84917894613042618cb514d11f8e1ee87e28edb1db448b4aa1855a0bfc71247f1906a1a523f2c41f076233aa3f1ce2316251ed615b82bf11a10d8e1b188fe8f330adc57f43d7822602e20bcc28d05161f8c1eb87990fca1fc40bc87b4953305e44c74a7b8946130426183b314d320d42784195842a06521a7c219069d193610c888a87b711341ed45038a061932527cd5906810a3e52785670c3610b41478de91cf929561758b72949f186c25d427f84fe1c8a521c9311d7626622fbc0f90d6a17dc51984f08b1b07c40078dd30b1929061048191042a132251ace73134128ce2168c8a945715ac2b487e89423015c5084a218b2616542268de51423015431a4a05895612a43f4422b8ace0a140c2822a881f0a1420780f914d2101414d809e884f0b94502428f8ace186c2168e4f1cfa0a3c21384f101f239fa504c5d305c625fa502c28519163234150818d015e016a0f9c9c503e50d861f2836093cf03d418b49e186f61baa454c8a911611c4e1bd858c83e307c414680f91835163607b8e8900d614dc102858c8e1b17746654205886605320f8c67103da1c342b984330c0105562e886cc8217006c47988f501461c5428f85230216132c48188f115ca1b2c6f3410b91e623d438989e71c29028e5028a11040a042c051898a82171c1c0aa40a3941215740f8801b13c2255c4b385150216200c3c484cb1442028c4984a218ba2174c76041f18036147c2e58a2103e2264a504c01b0a2a27844ab8a0912cd288638884890d9a31fc64d49e1803614844d04205840a13dc4b38a071442123c00d85210a2a27844d04a2189ee255a508c4f71205282624789e184f62ef24e1c18b101a074e0eb81d3046606ca20ac2e3172107264e1841503922812365c2e90d95072627b898b12ae0724706420f899624fa0e4c52112ae147c29181c91342325c2a08a4b1b5a259a0e4c55d0aa60a4450381c90c22264a0e4c7110bae1b3424489e10d56164c007820f0392063a503c555130110561028415140b13dc48d441589ee09d44e185210a3e148c28a841512ae259c4d0848f0f222004265894513ce227461b86de93cf1c4c2eb84891646010c64d471391be052c17587130bb2011c64e4415882a255a4f0c7110bae122456349dd86ea33c2389c2eb0e25273e0068011139d275673588488fc30034008800f0fc1273e00787f8882b24c44b38415134120be49b831b105d271e3828b4a938713dc00d899c937f18340bb8a04937b18145d6499185ae2882052c27301491b3e146899086831b3c570407b868201ea4d2c2e11b19265e3858d55101d137e33486fb0dce14842b6852b0dd204ec53f85b519be08ec3008dc9088a348224ec0f9093901de03b8c7282f3) (ReplayFast.packedGroup 6 0xa2c27a881709ca0cc40f1419582c600fc037806d102e0e0c6fb41638d02026a0aac25912a5033e23f842e8137006c01f8de9013613dc06785b90c5e07141fc8154819f13dc00d803f1bd232cc037806d02c605e427880f9168a12740d680d7064d026e33585f4807f006c506801b007e026c00b821b0946033c38a8a4d0d8616e42e283ff03ee003c74c8979032a06920fbc28b002e004c03583710cfa07da0d2c28b02ae05640d285b4819f006c067803f09ee0572067c09b051600fc00d80cf04aa3a6403580f70cfa0c540af85ae84ab0a2c0ab81590b5e06962b0830e819f006c04d803f0d9213dc0d2840f06320ad414582f9032a3a64035867d04aa0d4406742f98516069c68f867d046e2c9c2b081cb0b35069600b801309ee006c0d2834f1536164a10dc681013700fc00d863909ee00fc00d809b0b7218bc2e38cb303260be440b8eb1065e386407b821a85f313dc00d803f02ba026a10dc30d1d1e171c2dc8cb3032613dc31784f10766205c17c81df1a4e0c4a0aec5b90b8e05360ae89a0813700fc27b801b0c0e0fac659830d1af600ec1d583b309f2205c0a684f1016e0c0c57884f70c5e006c2d78237102e077c3038cb30136086c0c98da5064f36bc1768896813701ac04d430383be01ac659823303522f8431781930436026e04d86ba840b30144c1415d92620d6c346403f803608140098017060617146da84a307fe00fc007866d1ca500fe00d8205060636d425185c50b72171c27b869703de0a2c00b801301ee0c544c485ab007e05940b8833502b90c0e00d84f7040a1a5c0f7828b064e128c2fb837101ee0c5418c84e3060605c425d8c8a8607006c2fb8131026e0d4400b8013007e1b2415a8479019f26644748903130224c41818273019d11e623c8dae807f04c409b801b007e011c58c881b01c9138e20b84e3191d1a5e56c83b4864f1a04102c01b064e171410284a90956128c745464f961a2c4a102c01b064e16e427b84f5102e081434b864f001a05c463146978d2e19b4677469790ba10cc42c432789ee006c27a88170d2e17dc17983270072187421980110cda216234bc01b0c0e08161028e9d00c90c3607c830c8d030a2c4f6801a8a030a2c28089d1067a078e0f18314861b1f741864639895212ac7474607895212ac01c45f780a629fc4fa85ae8ac3090c33e4039807200ec2d8442f87e630a21fcc3f9085d0d061a0870914990e26008800f0711140e1fe84c089f715bc2b88388893b35ec26044498d022c0a193c2f315b2318c008800f00760c9a1f5c5b10b5a090433e43b5877a19b400743279aee394a184c3ef12310be633e8c02852f254c4ac82598c7e254212ac5af0356057c74f84fe83ef16d4729815f1d3d07d62b0892080a716c465485ac807f171c1ff803f00a506962dc856514420614747417988d6119c2d641638b5e11bc2d841558d9e1aea029c3ff007216c200dc0530a42006c5f5837b0df61b9c4fa8ba709ee055436186c70ba2175c051847f0cde154431784f9038a01f4071841c82ab014c290801b09ee1bec5f5837b06f2055412a8cee82ab014c290801b09ee055437d8beb174e2bfc29086e706f6028c2328b2282b70b94501415580a6148400d852109ee2fac1bc86fb0dce1b0c2e984490362028c40b81550d6a37a40c1860682ab11ac56684f101f22cdc3a040a386f601ce1bc8cee80c711842a8405380c6147400d80530e2a2f0448b8ad70fe1014e031851d0036128c26184c109ee01cc02982850d760ed405183f114ba28d435d8a9f02b628aa051c51d00360a1425184c1196a13d427c881709e2322c07c8e69030200ea039c51d0946130c26087111a661b0c3638cb50b96176440b84f104b2245c070855109061a5c34f8ca506121aea029c0630a3a006c27b84a30986130403989571206028c1f883ed02aa014c01d828b0d76058c6d380d10e1a0a5c4d041558176128c53487e91ca20bcc14680f9019612743d8827306a217ac15683190f0e29dc57e88cc8147018c28e801b09ee128c26083dd00e605546e78957134237ec051415580c6147400d84a3098232d427880f9102e096427b807312ae0f7453487e9156e270430086030c76028e4a2898b154a2602039c4a30a3a13045668073158e0fb43f88ae7007501ce2518acd0a3a13dc26084c3196a13e440b8b0709e203e475e81f507562bc42e9828e80c71af40518e4902f2018c1df8d0080c705e438a8e490d96018c1428add065a0b7c4bc8d6302aa0e941508209029602d418a406382f21c5427b8e4900c60dc41b78cef0a3e11fc1cc86c680c705e472487150d960d040d280631b9e07da031c1790e2a39243658341034a279c031851f19de07b4039860303ef0bdc36382eb03ed01ce54b832713821fa2031ce4902f21c543658341034a0bdc17984f5066201cc5bd87e90d8e018c175860303ef010c4c589991b660eec27d41a582f21c545e98e4882f339246998179034a07dc17c84f7051d0be628183eb05f213d4645863900aa193c59242f9850a0be42ba85730fd203e42fb851f0a4633bc60e823b146617aa0fbc1a502f207dc594840f89ea322a0fbc1791c9207dc2e8828519b62dcc3988013095603e44e2840e8e6313dc1428a2b0d7628140c28a20851f262c4d08999126223a44c98bb30e6220b20fbc28f03ed))))) (q (q (q (ReplayFast.packedGroup 6 0x5f4318882907e2107423d8d53053d050606b80cd019601941738041028203740a282db105213841e2803702fa18c216dc06f05b6005c1e281b30b0e016a16dc8151a89050606b80050192175405982e700822e7405781d5078a074a06bc2e7091e33140588d47028212cc06b844b05b5123e1738041091e2c2a001c0fb0005123e06485dd05ce04dc0a08b9d015e075402c880f1c61111e247895a83a71214201841c835305f414383431b55032603282e70082032403680cd0282238466281a9002e33b20d4c2e7019205045ce80af019a0194020806d1936074c0c3848500b5032617380c902962e72064c06505ce010405880a9015e03740d48e510192107c1f680d68353005c0be880d1586003c06b83f119d5032672883c51aa6016c13084e480cb0b9c02085c915d606a4032882907e6138c210841f016202a4728846507921f9454080d680cb1724173804115d6032409b814100ca2e741f780af0842107c22381d59aa609a402d41a98352096c0ea42db85120b6a272c4e503660752272c06f00d6096c0ea8a7f0735138e1738041173a108420f8145088e13866a98d8b00b511e600a80d688b71194238855088770afc0cf89f0886f1c1c1c4c6d103e3142c003402985d225dc01f8c1112660b8c482895905da233c48e831b014a25a448282731266233c4ac803f123a0c6c014877b137211e43b341e38d72149c22d41c5947633a4260411f8cde19a4137411d823e047415641b992b221544c14195958a289c64c40fb837207c429086fb0dce13cc00d81e30976137c033819515c603ec65486b50b6220dc2e28b12837307c429086fb09e6006c03386e70c76137c27b81c5087624c450d891b04f6259c4ab848f1332264c6e78259130206e435987b70faa1e3c1a38b21116e25144748a4b11990bce4ab85b90b8a373c12c8981113e25120f8c79705e614840f88cf307111096109821907410e260f884f309ee378429084a314de13241c4813714e507c617981f10e0601bc212806d06fa3162212c4310cde14844fc8de9102e13c428d85de83e30bcc38186f5126213cc37a81f11bc229cc05d82c312361afc13d876483e313cc0f8858d0e26273c0088829001a00ec50f8df085e70bcc3cb40fb8a42004400780fa85e71484212842914de0bcc567442989ee183a212c6ff0e061bd421284290c1d109637a84f312ae148421284a3086d132671b8a6e897719d4373449d82da255a23cc0bb14e510de4d78e76885329441ee8428885f16745118ac48853264c4c5893113322b145118a3e884b1bd44b384f30dea13344ab440f9c7639a207dc00d0d2a33e400680fb086d0bce2518137026a0bcc50f4389801a0e221ffc2bd11e90fe62b8885087af133442f43b593fa062402d431d863a27221d9c82f11e90ea609b86ee86830a5446842f385e613c20e8c04103a10c9e0b88d3e86272604545898a861b0ea44d1890086070af416488b485f316ec2b28af085e7119c1d9869481f7015c214806501f509664c98557130109561ba86710dd9075e131818703ad094e170897e809f013c42441c58cbe27ca041c4d3127d020605882e501020b9404181c50d9108e6171842483ef24a445c8923123e069446a41f39cde244a0f1c535150506961f1819f058a03045fb8b08832b1bf429b8c76831f27ec5f0818f00b20f4a0c9c967116e23320b1c63f1c11057600d81f30389019e01f806706f62faa06ac2e5109901ce1bc8d4880d30de468d4067807e006c37d852117d62a0c27b8072807f006c01f80670ade15c42b6806901ee04ec0ae406980362834034801b00ce15942b886b70d6a00fc28e851f0e2a29340b185c5008e2c3406a819301f22904006809f15ba0f5a0c9c5710ade1f4a0b1ca4700d1026e3c4879880d3006c03485c70036019c2b2856d09ee0532033c01b00ce2cec04d415d80d6019414681e28173094c007409b807e148c033809b007e006c572851d0a3e02e42e385b90b8a07dc023864e8173147c2fb8053076a147c0d281948137019c01f801b01360d041b784e11c323ae4280846d180608da04dc03f0036026c35c84a90956128c2758e8f0a3e057204dc01b1b6a006c04d85c70b7232cc0c9862f00ce00fc28f8e191d62205a04dca4700cf00fc00d80670b7e08dc04d82530a46003a04dc01b00ce00fc29185bf046e17dc05c8039001a026c54b40b98b7e08dc008866302c61c4405c86a8846f11b423885ac80cf13dc033421b8c7e17c20f9c44d1d99057600781e9062e17dc12185c507fe2c3a033c01b00d216e4033803f02ba07cc0fbcc630cda07b430084ed0866193426441f38a4633ba0aec01b02ba01a20f1c1f3062d069633681ed0c022a5c219803a832b148c6e6800d0071058e11b82330b5d02e62a286c2813708e411e85ae80d300fc2a086c280cf00fc00d806f1d3611b423885ad0b8e019c66486ba80cf01bc03686b91bd213ac657403f8036283400d803f0ada15942b8856f0d6e1ad404d8715149a01a418684fb00ce01943fc8d6b0cfa13fc2e284cb0fc101a600d806d0a0601a407c8a4109f2100c56e80cf008e1f9c05c86f68137006c01f856d09ee15c42b786b501360c343f4409b803600fc2b8856f00da01bc034838305e500fe00d803f013616fc388866109061aa43508213102d026e04d8163032a) (q (ReplayFast.packedGroup 6 0x1474293800701a1025635f87eb144a230426d86d712b1001e0038972811b100c0e140078932001c2e488130cd213145ac84c10272005404685b3012a0a2400986bf0fd6289405984c50086130409c8015011a0a240098695054a064402c83d9038714fc20e40b38982131409c86950a2a1aec440856d05ea0e4c4d983431c422682003c6691026126426084c50272005404685b3012a0a2434a851500a633ac2a9856d0086071c0b381cb03860a846b084711abe00342b0823d062e25cc0598007093902ce2428b9f077619445658dcf0166200c3dd8dc4838f005433488130932130426281390d2a33ac02180530ada02342d980950512145465382a50546071c6b084711abe00342b0823d062e194400388cd12e61a5e26d89568ca312145cf83bb0ca2353c4b945b38d2a1704327805319d616cc02181c70386364234ac5650b76014a340c2170321014e11b80528cef1ae4579466990260fd424cc4991196207c4aa425184a2266a331c4d7127119861b8830e8caf0dc400644ab80b609842a544a9895612a45eb40b3816638844cf88cf05921d72328c7ed0fd61ee45128e2113a5193e3318661001919360cf8ae88a5f1c3c518839e821b14bc218810d0cd615b45d2883b0f42187c44546398ada195a318c913125222dc462462f917e24dc316c4d91291183e07d89708bab1c0c63a42538dfe149c37640258082009201cc2e1008217540c58253101a270c5698289079200e2303c53b0a72003201fc4f3007d17de0178031198117d62df85c7192d177e1738a568b3f2fcc37d89dd0b3b00342958cf28b3714a406844c98b1a354429384c91022179c1b4458d81ba161e28685808ac717445b983d117a631fc2a484228abf136449c4537924a316c46e43b78bfa273435383b7090610d229ac5fb0bfa142c2b984348a43179c37484710dd5101638384048a3701bc1c1440f8dba190c4b84405880a103c281c0fb09fa00fa202c3390da2113c20282850026140c5cb805b12fa023c4c2450380aa0454606440f86721b442278405050a31941068b5d00b6103c08a81591819140614280fd0bd60e0c52c44ff850a0ce46518c94880b0a1419c86d114321604316810d1c76061420244b1926e22ec2678934892b26341c4c0fb12d90d2629384c884f30d24368426d952a194c22c85a283371ac435688850daa392a0b4c6f50711049e30c8567188503063f589b9033e0b1c3f987c70b3e1abc15782ab024e157c2d1819b0e5e134406080c3135a1c7439b81688377084c136403b8ca20372012c4890bb6108200cc19f0db22c0440186af0f89004613a8a52801f2dcc2e885010d85003625884ff001e004400680250ff212546b584cb099e1f8444180191142035428d4019801e00340088025007613fc3fc84951ad6132c3f085030032133c44182b505d60b941768ce1111209e4139824b0a4217442e287af19c605d40cf8555037616243b1452189fe003c008800d0ff212546b584cf11060bb4012803b09961f8467584fb0a37006c5a445038bae297a280c6c10a8a108224ac011001a003c24a44ff8a0232ec27f4501801e00340088adf09ff3744007800d002235ac26687f9096313cc5a44495993e3af2236c4950ac61e421d7c46d07e2245a04dc0bb0a2a026a120c1170a2502e61fa8ceb0fca005c1d7886d0b6226bc12084b0806f033406580b9006d12fe25f813900a511966b1839a87d70fd44498c4908ca0faa27dc565139613c669585b089db062c2c78043084513ae6078721019a35b2272c55109c7044403e44e18e2a1b2a1d6c171022e15cc2cb844b075a3b2402d448f8ada32ca18ec31f0639122e0448bbe88f7304c07d83b088c70c5418781351839117e1a8830f088f304439d8e24887f1e244018e60885725141e089808763111c4a5439592b60e1649c84d311810d3639d8b8685b73984401878905623424712425b8352122c03681fe81372aac1ad809b100508163cd8a250f3e1e2443e8be9154105f6013817d035107561ad89248353126c40e8a0082fb05f4036813909162cb20bec0d1002a143c1ea4027893612cc013808d002a280472d84c482831c1c06ec6d10676203a06bc5c70d89032659087fd136102ce102834c815f1adc35c83b880cb2dac06b8005019602bc05981a9006e0fb425284c100ca035c00280af0166032c0d4803707da0d0c0668041019220a412d870f0a9503260378463036610742c383c500b502ce06e80b301ae033406580650192177400180af01fa0b9c02081d505b60e1412d823f039e161c0be805b006e0f1421583ed02820ee21c2c829070a0fc41968285062a079c0f7805b006e0f145d842db819a032c17384a5006e05f43188891070907561ba882907e214e41d88cf5012e12941ca8d4d006d02ce06e80c900ca035c2ea8005019a032c2ed82e7008218bc0ea803705b605f46ee80b30fee18c4414843f0a72344221fc67718f50ec629c84c083ab02bc06b800500ca03242ee80030baa010400b83ed094a05040ea841d078a354c02d81870b0e349c0d940af85ce02bc0a28b9c83ab37741dc843f08be10e20a0c0d7094a0fb406680410d6e0ec45b8841d08c629fc2c384851a09037606b80cd01960b9c020814105b60fb420e848505ce03745ce814509c1037617380af01ba075216dc815006e) (ReplayFast.packedGroup 6 0x360209cc4a5002e00541f684c1098a04e453d417d8ad6363a083c5d318a500f61448d7b09e1007601e83a9003900f608384fd15de252a00ec01d007a1c14313403d820e13f44a5401d820e13f400e82f51295007627e801d0b7e25b408384fd1296007427e85d911ba00742eb84fd127200742eb85bf138e05f41d9855519fe00f445a81a511e900f61d9855519fe0e4c27e8175057223040cf803d037a1da435943b3820e00742eb85bf138e24ec4a688c302fa134c4ae4107820e2acc00e85d7095e13f40f941078766041c20489eb095e00742eb84cb0c5d041e083815b0765102627e801d0bae24e21dbc35303c10ece27e801d0bae24e438283b7155213f41d943b789fa00742df85d9138e25ac46e896d12ee249447b8273033e10221c9c4fd003a175c2df85d9138e1c143588393076227ac4bb88dd12d624e44b6819f076e2acc554892511ee102615f865117b90ede00e85d709fa0e4c0f943b389b223021c9caef07260ea63828aa9020d0e4e382801d0bae16fc4e385d905ea2bbc27e834d0726189c0be43939246257449b88db12be24345ab86510c4e23d21a6c6b10d5a24e446e88c1034a25b2108cb470f21041e27e89c7020e25aa0d3c20b04220eda083c01d0b7e13f44b68705138e00742ec85bf0bae0ecc4f583a90812196c0d38853111e23540cf82b9069a241c08382f50af5069e204865b003a176415b85bf076627ac2eb89c7072623ac0d38b5705ea06e4748439384e613f400e85d906b60e4a32dc4fd11ed102627e88f70e0a271c00e85d90b7e175c1d989eb0752196c3c587c70e5e1e1c3dc855511aa067c5848175057210240de465b89fa00742ec88dd0ca31e2c3e3872f0f0e1ee42aa819f161205d46d08409881228721d4c93b11e2235c48f893d128e09cc0ba82b9033e0d6c5ee83a90f0e180c53b8b1f0da10ece27e801d0bae24e427e89c712d60ecc17a801d0b7e1764328890d11ea248c46d89d512bd194600e85bf09fa25b44e3801d0bb213f41d982f50ca20f8c2aa8b0911b919463e18a7711ee14dc48743b398f213f400e85bf0bae17644e38e3f129624e4419896d0aaa132c1d98922802324ec478890911ae247c008893c89fb00742df84fd00350bd638282f515d9157e4928355121d13fe47188d71b6e236a04fc09f17ad0d06374813b0dcd07ce4a5855f1181042667f81f313ae0d0204ac5c507ea26bc2388094811f0a1419c8c3b062a023c08484fe807f181459087d90e5a32dc6c1890111da23dc369803e83b7076c3b787ab014d17ce37d85270dce16a42634111822234da2dec377001916ee0a58717074916ce07d88dc89e313c42d6434b858a18920e9c34b03a516ae6928171086d132607d896a824f1bc462985d10991045e09381168b0f03ec47b453b8ba62c6a28dc28705122f5a25fc1f10dea12fa21dc24b087512fe2c386d0815702ac5eb43698a5612fa0e5cbc71aa2149c1a481cb150a0da2287c4ad159914061728c4a875b0e046594215873e0e9411a826a822f159c30c8a19022e016c10a83ad189d049e221844b024d12fe296800c851b0a345eb449d8c3a34a2233c01700261fec2d58592888b196c32e800c88070e0402840238c8a008c34243d980da146a1d7c38109850ea613988b10f0a275a1c9c9d711b9078613d8ac1170d04d635a85fb08d617fa086c66b175d02d609a810d050a01bc0f685eb061e090c41a80b5054a0a840f083118d6a1294251829b8bf61804222843483c301bc1428a690d7613140c886810ae60a6c02c843503c102d614285eb03da0c3c41a837900d6023c08480b50a0214745004135821a0a1409a820903de0a941c086bb0ae62f5c728808f06220e4c006813b09850e4e03683830a72130a09ac30f062a0a8c09a8835001a14e433784c3098e1ad42338600821b0a1456e832d05be0824150830f0cc20c541b7800d011e042405a883501fa126c262810d075d0e0625384a517ad0cf609d800c85eb143c19e42a3862a0c3c09a8382852f0bb45d14251895a27b20e9c3810da1072e54281cb06f60de400641cb950a1bac6a4853b0019071e1988709149d070e139888c834f263449988eb16ae24720afc1ef0be504ce37f8d0e81db15c40d58b270b5d03462b783fb016713042928095898a12fc2604007902619a424c80070d6a12942538bd7038e02542dd8185107a16f44538593056a010c31d8603084211d4347822501d9025640986690932001c0e384a7094a2f5c25186b5034e17240e180b3098e1df428a85291ca618ec5ac80948167204c3348499000e071c35a84a5094e2f5c0d385c101da070c2e4804309461ae4099815f02ae16ac0688b590cee01b417a81d301660f6421a841d0c0211d46e782250396136c14b41cb919e18fc4634133800e204c3348499038e1ad425284a717ae069c2e081c30b92128c35c85b501a218ec0218bd7093201b40358137026619f40e98e8907b210d420e8475039602cc24e41cb96b20bd435f8ca70fe61fac29887db144a180c3428250838712643348813000e1ad425284a717ae069c2e480430b82071c2938a6b03861d142da863b1abe04dc5ac81d31aa20f646e7841d08ea1a5c11288c8838f128c4b941c38b560ea406841a799d616c40d3804281670d0c38786d11ad20c9c4074007902619a426284c10272))) (q (q (ReplayFast.packedGroup 6 0x2b60568bd681e703cc5eb40a981522f5a07cc0f917ad02460488bd68127024c5eb40b789422f5a00ac015016d03f600a80fc8027004c07e4135972a04d20b2c47f07e2106a09cc89d0a4e2dfa096c94b02662302064c0f10ba622ba014c0f10ba6332c24e80c90c3218442b388af148e1b24014812d0d720e040bf89031316227449888cd028e09cc22486d9032e27fc0b2831b03de246a096c0f10ba622bc24e86190c22291c364802919960324118813905be111c48d83e9120624c409688cc85bf0a2c54f423181e2174c24e88af0c32291c3648029056a332c064861b0ace08c42ca81671206255c0a38ad504e630e2122cad512ad08c61e98015075613042cd84c4828b23dc64b890e8227237459c896c81e3044c0788619019218444d08903131623a444e82448227051408982df093a0d440dc80f101922e5430c86110e2a05241a5861d0c3618442b3833116f60e845f0826b006a08c42208600828b044c1a881b901e218745ca861b0c3218441a5833102923b0c135823118d9044e16f804706a206e45ca814505d61c541cf811310490b7e1df81b98c32105c07880c90c2206e2122c273057218920f1c01911f506e64cc8977078624943da896d037200620a3c2451341044630389e10019034e37e89dd0dce1bac33785bc8133026406940f1854e043c2cf86fb082e2e5430d86110ace1484078814717a6011c088852706d214b43728115047618040728479086903c6064859f0df63022064cb950c320324078815b03c6142445785d11b3508ae43288b9058a23520d8c567030a08ac1de8dd703610a9e37d810f06f60de42ce40f1972a03c42c58e3a821f1bec37586e90ce20da2078c8af0193043c2b380c9050a282430d84270086322c20b861d172a184430182a3075a0a9c1a8845f14b207b433c80f1001a0c1c2c7858b19ca075454942a792e225dc4b686430db220143ed88dd16422492151c2850ace07bc0c28b7b1bae0a8a087c0c9050a0b7c20540c98c32105c3088603021e1054064410f8c36354c16f861d172a184443885d30b160a9c08787150429102e20586c88697268448d898b11d2233461b827b113a0d2a064c9a112da25c446e890f124a190c06443c38c8625b215bc3a5056e0e7a1e0c98b11661e341f4428d8c861cd2145c28b05190c46006866b15910ade11a8d628527183c4cd422d8ba2314a04ac5c5181e0254065c0cb1ac9071e0e385a7155d0786279801a839723bc1ad8904812b0254540403d850e00f20e3c56f0ae22f5a06bc2ed01ad06661bc836882fb1bac54184bb02b30dec0064133899e256a093cae106e6113c0e341058e1a2bfa07fc7070b19004617a828105ea03fc008853317b21c1c4cc401181fe05642cc849b0022007447f892d11ca1c1c09381171532266a008c15901fe128c4b882f514161c442e586c711d2126c24680111242247c477892704e60f042aa81750e921fba008c19f0946166408282b5094a0e042468011120a23e40cc835b142a078431d8d1311da22b41de89f900ae0f6421a401189361234139817d00221114349814314250046246849b0b3209cc0be84a5002209bc0f580cd0a52131a008c48d09361664082827302fa0e0429283d902660ef4008417d8b322d1c3c8878716ae2a8a099c5990936128c2528133098e09bc230806f08de15440a3851300b2113c7534133833e0ad405d8cc10ca22602082c4a50266149c1a4826f001a033426340ff85ea03fc082811f8e0e2f62082c0ff09361a0c0ac859905ea123438381270d8e2bfc08b82b50b1a33fc7638105023e0062082c8d5020a24aa08fc683023e325c0cf88d2822f1b0c08b85e2823f190c58140ff82b21a0c2cc82f5093612941c0848d02fa072c36382b501fe149c37586e7023e276422d846f0459047e2938cf5023e34dc116c0e1098d03fe1c086830946123400c82731342190c64b81b911aa241c0cf8105160224ac1a880ff1d1100662cc88ef11a2241460f8018839712341c084a509360bd40be86830b321bec0e588ef11a2241460f87b500330d6c00c41cb89461bec2468381094a126c17a817d1342190c49881b984e60adc1ad8b01033e23720becbd902fa1bec48189a104e624c4321835b0db2200c503874a82b30bd42518159052e25b20acc4a309e2056400e89710946237409384a303722492093c70718a600740e581270bc506e611687070d8e0ad4629849b09461c1c00e81b90b1a16e427141b9849609cc18881b9130605d41e182930afe111c2ab803b13290f0e18d891d013a203a188c27306b6325c18883191a4a203c04e8e7507850c461258293071a05d467e879b0076289460b897a845b128c47b415989e2128c47b84a311ba0bd42bd822d094614e44b684a3124a1b4c15c849b094e12941c086b90d6a092c1ad8e130bae13f418c81590d1a2dec0f783d908c60c420acc5b913f61fec0ac84631661175e0b38175130216e44fd453989461a9429c89768af7128c506896c8a73283445785270df6280c2f98a8501c234da27ec27306b60a4a278c28105e905f62e9817c89c7263464b891287d30fa44c5407d80fa1026271845a87670a6403ecd37022201f21d4c5391a1907ae1c081eb06210e4e337867100190bd6251849b03e50a262ae896e834b1bf4253838117e62dd42938915197e) (ReplayFast.packedGroup 6 0xecc3754073811a1bec36382e3056a22bc0ad8bcb010601cc02784c901f6178c33386650d260da4006855102620e7c0fb8388811b020c02786fb011a197c33a867302fa02761b4800d00da0a62046c04f0df622bc04686eb0486027433286930f9e003204ec6fb0d8e22bc041804f0892178c17483b300da1022046c083009e0da4333844900e614b43728db1009e19c411e8667010601cc26480fb0a0e1434407820f011a110419d89ef061e03f4145408d9c0a2d1c17b8cff12e21cfc3de84b1068e3aa2041c0fb014623dc06984410df61b1c20f809d009e020c1b486710cea2d1c333852b00e618ec26480fb02b631fc107812f0a0e10dc0e98603101e142c21c808d19220c9c35b86b904e21cfc3c888a30f8e1e1c1dd8e110eda1dac1dc863107ba3082069c6fb0d8e013c0418369047a19d4372852b0a5a01cc07d80e301a631fc142830f062e0cdc07e808d88020232069c04f01060da433a80a3083e027433886670c76132407d88d106c6034a071c0a3009e020c1b4823d0dca14cc142830f066a34a2069c96d12e208c449240a38992028c0ba809d009e020c1b486710cea2d1c333863b01f625b44b8843b1249028e20f85b2813b1bec3658bcb009e020c1b486710cea2d1c03984c901f615bc093820f19fe23dc04e860301432064368409d8e7e1ef42be817511b9020e02786fb0106034c3638a6d178e1bac1cc847f13b1020e027810504860d4404180730df61b4c45786c714da2f1c20f82b5014614e404e86f31a4a0df41778319026215442868507083211ec07280a1002a331c04880930d76154c67f87910e921e1c3bd8108813b04140278243014614e420f86fb178e29b43638073099203ec36982a706f6050428389d9168e0bbc4fa860308f611fc22d80e3101e142c20e809d18620eec35d82711145028e20f86fb178e1b1c082804f02660bdc051837b08fe116c23784e501c62aa420e83bb1b6504ce37d841f178e013c31d84c9088204be498898b11d2155441f41058df61baa041c04f0df6020c375824308d1020e02786fb00da11fc22d84e501c21b1a039c04f0df6149c363808300e601b41f8847f0efa116c26080e1034a1392039c0830a4e22bc37d807314760ebc37581a51ba6104a039c083115e171437d804f00e604141a4800c820b1a7409b810e81071bec02788af00e6149c04186750ce617cc097800c81071bec02788af00e61b1c29385e305c600440e240738a4e199c3328693001a15440988a6e809f1bec5a9804f179603ec49284c90df601cc0278bcb02b61b1c171810501f60ad40fb838909be11041a98083117e259c28381330a69020e027815b041e1bec0398441020a2f2c26486c705c603ec15a81f70712137c04188c0841f03ec1d8820b8a0e25d2041c35304f6277c2ab808283ef110413d85990aaa07dc46e85550b320edc1a6895a820b013c37d86c705c60ad4457815b179601cc2208a6d0b8a0414107810f136a24c44c588e913320d4c105420f809e22bc2e280fb12da1bec53680fb12e21bec0398bcb115e1b1c17185c502b6041415a835101f6083c2d58974841f03ec46e820b888209ec07d8c6f03331e2c3e3882d12dd041637d80730825013e07d804f12da082c37d86c7115e066402784c901f6041441b82e90bc600742a2825312ce15541a6873f0f8e25141f184d30e35041607d88f704161bec457804f00e603ec10785d9020a0d04293839486831bb42f383b2841f132410586fb00e6110407d893911ba24943288b5684171bec0cc804f00e6110407d86d3083e15bc4da8d7f0dce0d04006852706ea082c5a3850708f61d243bd853711ed082e37d856f1a4a05c410541998df633fc039c6e903321b9a027c0730882013c13a8586809f013c45785c70b65013e264820f08c601cc22084df0df628342bd896112ce258c6bf8341009e00342ea89228af71bec5a9446391ea149c4db8902841f03ec47b84b509be1324369856f003a118c307850708f61dcc107456f81f625d22a2c37506ee00341b4848307322cf229cc4050df62f2c2908437003a056c1b486e70766203c23186210cf504ce07d81328a6b1b4c23d8951129222f446c894d0aae09ec4134287850e09421c2c0fb070905f637d817c876f067c1db439f8df63aac1cf417d9a920e7a039c6fb02fa01cc1b4453389e623da1d4c4d711e1076e11381da86bf0d7c57b41118df23aac1d4811089fb03ec4b742a985521e42278c3690dcd120663e872088431494294800c81971204210405389c6131426080cd0196014a271c6b5134e0e0201bc3fb07fa00da25dc33f1a51129e132805a89432a543298c34893f0af4139836c893b052c38b85de891b1c1c5ad44638b8a314a220c4411235118628d86ba88bf0fd45b4444f93ae1abc44242cb8c860b2a224c6fb15fd110627b890e85970b2c139835b0c49107e37d89e2877b05bc1de889a8837176c5a7420b9a4a03ec407820b1afe14d20d3c0fb0c261964286880f0a16069c692441588ba088c3a140b994ba010c5e388930b8a0fd420f80b90a8a2cb2205c529019a29aa1aec65506b90f4e1af8b628787192c1aec35d0db10ef635686b10b110e7e1b486ea869715bc2b88e50860f169c6524117803a045a011c555004508c62aa87c081a31294068417f81f62f1205bc49f016d)) (q (ReplayFast.packedGroup 6 0xf3c1e480ae819b12a435d40c98612146a05bc5bf0c7102d6119839a815f17ec2ff846b086902b605684af12ea006c03380d50e1a384a056c0910a2202542e888df1262051c4ab856316e60f4436c890305da201c474807d0e662a446c280ad15a6033c6238441069e1ae42b08cd6815b02b44854091812225da056cd8507a202dc0ab8ad2813f02a404f4095812a314c04e804f1341028e35a83810b5a16bc1fe8e96813b028c04e8998814718fc4c9809d89ee026e4b8863f12dd025604d8091012a18fc2884095813603ec04a898f132a13cc0aa809d118e00440b1409d89b224fa04dc971009e25bc31f8976812b171417882930b8a0bc404a84fd132902562e282f10c7a1252048c0fb09ee2682041c89d131501c6383803a807b15b45b7851b007a10cc1fd815d015d01ae31f8c9280c7171454086b50129015e0338440808b27944eb40198da6006200bc49b0022005c02285410a0a14245008b2d0f02092425940458022015c282804480af1b0c02b849b0e79015e36180170936004403583ab0642096c02b85a700c501b64cc821b132501ae36180170936004401388610b4e0fec031ccd501221aea00bc49b0022005c36186c705c614142f180450b4e018a022c49b0982131429481ff0fae0f5425940178936005c2a084c0802f1c1c5e58011009e005c51680450a0a02340358c8b016901ae0278707145a2f2c0a64045802e034428d849b0a0a0f5425989ed0159005e24d80110ab2150425984f30a0a34842848a01017634a4383804f0d822f2c022832900da01ac18380830bc623341378239030e005c22081b3039e026c33f81bb00e217f204dc9a105e224c4160843f05fd020e24d806387f61182008c01115520b945538063185e02c42a685410a0a261c1908b2c80c7004455487070502013c0318cd10a021f7c041808d87822682041c50119a22aa4383804f051e0a142b38a9f070206140f781b1164e04d433f406380c6019c00880731551018e03180111552006c039c70712e9018e0088aa90e0e2a9c02789a100c61ad40e3406380222a9c554870705ca0a0449885c7008e1c1c03182bf11d1018e2e384410e0e14440278063049623a2031c44701b212d4031831f10f622ac34680730f121e7c401839114b60d9c62b81dc80e709ec5ee82ff032e02ec086807301d6151c0a184c70b5207aa031c38d0f3e1e743cd87890eb6289443d88ab04f60bfc319836d019226c2008c2810a22036425a804f0022018c041808d0e0e1b1c57f8bd9056a071c283809b013a110467f8447014623e447788d11096221c1258a3d137a1d6c7198d250632211417e879f0f361e245128aa106da2cac064ca5b0915028e2fa8440813b1c1c06e850307b600ec6e383fb09822eec1dc85250871026e02784f712ed023602789a10502018c041808d0b8e24c4008809b06b6240c288809d0982130c1ee8cb5017603343cc878b0f121f1c4018c17132629a4323857307ee00340f686010c760c4a04ec04f0a2214540d788030aee1e24498898113162a341ee84c50176051c3cc409b80c6013c0418281011a171c4818511088226844c08931107222ac4a2898b07d20674401880107c20f7c3c485770eb6048c543408d809e384c027808300c6178c00881c71342240c4988dc707f6130404d84c48107018c008804f148e314c6658e131342051c739868d01a215b46e34063802214440278cd100c6291c62986c90d860ad40418565016603441fe808d0a8234a426180cd0c8e00340c180ed1d3209c4481893111d2111c2208bd1040a2682046c06319a2020c2b280d10022063c73689fa8107314c523808280c7334403187070e2a16e4041c04f00f9006647788fb0f6a006203ec1470c6901ce55d84c280c716e4668804700221b1c5e082b500c629cc2618a45098a365c2928cb504de00342a185b9009e039408a80fd002a141c694807303be01f40dc834f0d2218d203ec5b900f901ce039844080fb385c14740638d8e0044070807d0a2a018a03ec6c7056a2f042dc8cd1009e078c0278bc10a2233442dc80bb0d8e01f407f82b504e626840d788030f120abc156835b15a23a3203ec04f0d8e0ad4220844700e6141c08b8ec705e223f436f40739342325c0f1404f8df6013c08588af0d8e17440398aa90106004451d80e100f9020e02786fb00e6042c2888aa90d8e0bac45785d10ba6286c07d8083011a02744b68cff0da618f42ae80a30a0e0c2a051c47b0f65027602780ff0add023604684fc810702340418960811b013c37d80730d8e0bac45785d11436042c153810f0192159c2908dc90139020e02786fb00e622bc2e988db1436257c36382eb0216144415a882d12ce1f2407f878f1ca901f629380638982018c69b407380e601f40278527115e174407d838512b501f62cf86fb009e1b1c50d810b0dce1bac4ec839708b501ce02788af0ba21bec50d810b00e60a9c08780c90ace179c6e48369076501ce02788af0ba21bec50d810b00e6149c04183410d3a01f2041c6fb1a6901ce37d804f143603ec4b680fb124a013c45785d301f6237403988bf009e22bc2e8893712ce141c3164073809e22bc2e880fb1272013c45785d100e6110407f8db080e70f8c0f286fb009e286c07d828912d9013e37d804f010602345e5815b00e6283433a867306d2) (ReplayFast.packedGroup 6 0x246c0008b8b05fd0266019814b000a019416e809881af025c06b40e7805a04140a58a0f12e2243c4bb828d12d9022e01681050066052c2428a0f1332246c4c5828d1341018e07d8105096a00b403282dd01b21af41ee83f507da000c28d808b101a00040318116811702a432380e6811313ac1fa87ff098a15c4323400181a2001c35f87ed0fe61fac3e38a25137221d4045827b136221e41b2808906da11740008bbe8117244c488864d11a5022606880070eb609ec4d8887906ca0bfc117836d08ba2efc02e808b01121dbc3c88633060207ec2f64117850a0cb41f683f1001a0dbc2f58b7703d203e2088c06f1bd61192087c561073504261a18215019a09e2082c1090852141408240338e1e00ca084cd53013a10a4082c95b099a252a04ec09d170500ce1a1806505ba052c01940d785ba0a7c150818d030a02a468283810ad20f141f68443077100b6163802c8067265c06b402d806600b206bc6d1019b0e941098214813b146c35c80b10199026604682148067019427b88e880631ad414f8ac710d20642017c4891b3e0264210402d80ca2372014c34b07f1001e082803310ee216c00384db1085001e003884710b600cc43b802910d6135c42b805307ad001e0198877058e00cc43b86bf005a00c43f9872f037e091c3f589b9013a21fc019802910d600bc6848cc10562213c425835106b6214c196800705ba3142040c3f50b92138c4d740538b920fd40294033805221ac04088570b8a00ca040c0d710be00a44358031005a0444269884305020a5c429884701021d84087408181ae217c269884302120a04429809d10fe00c44dc8863010231c4425410981ae217c265885a81af00a44358123178e215c06b8843022e00a44358123178e042453e8016822f136442d40d7805221ac091810910ce00c4016802f1552212c13980d7108e0ae40ba8a38822321cc0148a0d10d50426014886b0b7200ce629887a8053042442f81170262166401880330222154c2ae855510de219c014812d0b4618ec093887f0c862d2c43941278dd21b9c6e486068223044409382b28223045c098884b1986212c15987c9108e04c4084885f022e2aa4421878f0ed200c4016802f058a0442096c7c90f1e1da4084885f022e04c4018802d005e049c425853b108e04b4088c1bd02ce0abc158827b08822b7442984bd06b621cc088887e825b04c45588116824f1f243c7811702621b1c15a85f6822f21dc08b8031005e04bc439812d024e1f2415e82c3058e0b243c7884b10a6211c4218d0900ca213c42b8e8709ae216a097c13310860b240974133826604c4018802f026a1e2c3f98d09109e1afc15a82bd05860b1c4258853108e0cb451b4135826200c401680330e5e1f1c2d28a890b4621bc433863b0c221a9c35082470b9e211c16381be8267042442f8131006200b40198475090e122442b81330e5e1e9c3e3840d0b4a2a242d084d7077621bc433855310b618446178d290b2e212c3808167057a06f44234133806200bc3c587f31a12213c56286bf10a60af4163814b0662212c54e8846826304c4387887a8263214c09188770586048c43b812f806200bc35f87f30fd61f1c4dc8d39056504b601880331ce1049e01880330c862f3435f41238e0e21ea08bc09d10fd043e15f84bc8213218c084887709e60702084c59903c10416279886281d302c466280d500820b840a1851b08f203a207fc27d04fd03f62e08adb046a2922079c971003a25ca078c6071b1103b628684aa81d7181411240e384ce0b9c67340e18b9e2a3a06acccf030e34a2069c14b1559034645584f71131033e3838d24819b0f1c25940c98c56093205cc5270e0609543818cf517e60032057c4cd12b502b6374837509e102ae268895a813b03ec431409984be1c5c0a585bb074605c46b9408d80b20154289406381ee276a021c063001e035405c8043179617145e380c90122023431d809d0ada16bc0558067019a0dfc35d80990356305418887f709de13a4211854f027902ae031800f01aa02e4096408d80c6003c06a80b91796024402bc931119a051c4b386d910061e244ba88b700ad018e00d8974801f0efc007806305de2dca007c063008608b4048800f013a023400d8067015611044d888030f12064c0fa40ab8ba215941f5408d845a25d2007c5d1011a159c031822b0086024405680ab015e16c44e580d1001e131c0cb863b01760b6a057c5d10ace06142c9841707ea0a1a055c5d1045a02b40318043012602345b986c30192159c06684fb07de348412080af0ace0a740558b950b2502be0648567054a14c42a484ec815b17440318043012608b42b38c8b05460eb46d74093890a0f3c211408d8ace03c42e885930b2206340c28093079e016c1e483d9011a322c0798a58811b08b404640938036076473e4063845a1744056856700c60354078801b0b2616441e783c9084e02bc2988c6700de0762031c22d015a159c2e880cf00c611fc11b817907e619ac2394063819e08b403180ad0ace17440498b3117be384c2b380670a1e076461981ac8127033c2e8822d015a018c06883ef0ace19b400681431c26019c16f84ad01262f84683841101c903462b384fb0b62272c0b08467082e0942031c0ad0ace174403183f5081619ac6bb40cf845a02b42b385d101e2006c2c985911042)))) (q (q (ReplayFast.packedGroup 6 0x1fac512875b070e25dc2af8519071a0e3c701810300ba021c50b40b5921e25d438585150fd626e400e8973059e2cd40d3896d12de2c442ae84b70bc900d648787ed12ea00744b982cf04ea0c6c53b829515f21fd439987eb137228944118c4512ee1c2c0d3896f08da2d345888afb116e053c06181030e3e00d43ac40a5818e093c3bb8750812f00741618972800300744b984d709b624e400088c0812b136c460407d902225d2033c3d105f234a2030c7f50e661fac4dc8359023a0e3a02bc2d7033e1afc4dd8cb0809f230448782c91cba0d9413d80bf0189010e06f8d90807b09cc418402980521de200dc629101d005600a8646803303bc00bc753006100461b380c4801f003c02784f7002d003e0078a0d0035003e0078011009e006402b80168023006400e8067009e259c00780110086384a008c01900ce013c4d08c37001e11044ab84e114ba24c4386890306360722007c0970036003c14b88e8801f013c00c807d0022006c04b804f13421104007893105d6110438a85f50d99003e007898102ea0ae41398945009e268400c895708560c6c4248061114a1dec12c879f1372311c66e8999032e02da008c01b012e006448182e5141a1b244ba803d0022391201ec01900ce110413d8a0d036a255c4a282f3007a38f203ac09500e9025e04b88cc8037013c00c801a812f251400c84d912ad02560168758811f0f6414d407d80ce005a007c04f002e13cc03e8967001e1f4203ec10b0032255c007894500222c5200dc01b002d006602784f3002d003e2e8800f17a6006424d83d11a4612cc2a085690ad639445004019801e006402bc45f0035003e085804f00fa015c2e8800f039a291c4668957009e259c49881471902240c4ba80a500ce0c6c220407d81fe015e02780570e1a336c52a8d3300f9015e1df804f1342042c04182cd00ad01e61f980ca80e325dc1ad801d12e60b5c038870b12e2092c35f87eb0fea2894399839102422ae43258649011501ce321844e80e325dc1ad8515003a25cc16b83870e3201c44b6819f0d7e1fac51289b914b60d746588129011501c64bb835b003a25cc16b8a6312b625dc00e89730db218ec2408662807f00fc492897505ba052c084403f92e2237400e897312d6252c16b86bf0fda1fcc3fa87b90fb61ccc4ba81f1004f208c3688d25101e180c4b78217041a2c843458347160a19040478079121e1eb405a8bd4803b013c00bc6bd002e03cc4ba40178d06005c5e58026802f007404880170289009e013801d0122005c46e801912d624942af89bd12de033c4ba402792ea009c18c801d0882005c46e801912d61af4079834302e623dc4b7817510121efc3c18b3f056a28ba013c319003a1104048801711ba00644b586bd124a157c4ba80f317aa26f43cf896f0efe123442488f6803b25d417b8091002e237400c896b0d7a03cc00e8707080a141c06e807111ee252c4b7817510121efc3c18027124a0ccc4078213019a070c46040278d06005c46e801912d625bc04a803e802f005c013894a802f041c039804f012200644b5882313c61b1c361893905d20b8c2ec85c7124a23dc00b896d04e6256c58b83e3012d009e01381079182047c4ba402789b224e42ee8c5312e900664ba8707004e013c0488a1b12da25d40838599124a237415f86bd01e6007408982cb0882101400c4027809e009c5a58970804f29e447b89f717a62f04091809111ba0ae409388f713ee237446082d1024625b40cf86bd127204b4269895b004e0bd40d483cd01760b7c0cc8cc082471af4091412d92e62f040f941278882044e13d83650225048e50d8972822f07c45cb40e58286341c07241118276340a022c0451059043e1708d8a820b1ea401840ff96863612073c8f7192a243a06fc5690ad602a206bc0091aa219c4337815881a32e243d288e6819b1c54175814b0a960332003c00701fd031600380d117c903060688007082902d6068831c8133001c06880c0812f034416c408d81a2001c0624021800e0082045c0d1000e1c9a03dc00701a2225203bc0d10921018e068832a80bb001c03b404d800e306201ac0070e4900ce00387228063001c06889aa805f001c0688746805b001c06887288053001c068805c803f0344026401381a22722002c0d10345000608280010816000c293870314d6357c3734003820a000422f840b05ba00cc016806500060cb40028a6b017625dc35f87eb123626e417f400588be0fd42928695001a25dc00984c5000a1adc01440058d7e1fac51289b9157a243a001c1050002117c1fa840b005a000c28a8525001a25dc00984c50176001435b82710d7e29d43f5863b13722df42da4005800204141fa84c505ba0194016814b05420d2c00240138a2a0e0455f8b0e800b29d431d85b5161e361c05a400387ea102c22f82dd005e052c0328097098229ac63e80d707020a7c03d81810026082465c83150b6a044401a8d6f021d000616e8105005e052c03286bd0002147400184f5012e354c06b8063003e0a8414f80df0c2e0ada000c2dd020a00bc019814b000a00b403286bd00020cb414280990e0602342a080d7006217844bb888b0d7e1fac5128dbb190609ac1cd835106e21b64006863b02ca1fdc2fc4001820a00cc25a802d00ca03640458d5301ce1afc3f589b90a7e035c04c870312ee) (q (ReplayFast.packedGroup 6 0x25d400e8973002e0004492802111ba0b5c01186bf0fea1ccc3f987db0fda1ee419c80278dea12fc013896a808b00744b98001124a008c341809b14c900b601f802111ba12d400e8973002e001400089250ada25d419c80d70076123c4bb8071070212940ca81ef16f618ec0474011921e00744b98001124a0b5c01186bf0fea1ccc3f58a25049600fc25a89770abe004462b83908043008c021896d12ea008425f8977000200d2010c975008625b400e8973000224940118045121e00843018ac50fd628945f6816912ed00864b58045121e010c4b6855512ea06d4148801d12e600044928023002e0b0c1a98ac504f61d743f687eb0fea1ee451289b90e662fb401681fd12ee008437a8b5b042101164ba801d12e6005c1428339008a0a7c1708094808b061c4074043807e00744b98017000a0204331403f803a25cc057801680470004492897112ea31e4487801f004500d600e8973124a0b0c0ea8a28805318ec611809a802f082c4a54005805225dc00280170a821ba2014c01d12e6010c35f80010a2a1fac51281d50db5008e4cb88f6802f001428a8001124a00744b983510276005c037823f0476008c01489770a7a0b0c531802b9932103c04d896d0ada35d414d4029803a25cc01180170a4e1b8c1bc895b121e00d446e802912d600fc0154029805225d201fc01d12e60004492890f003e23dc13d82c312b61afc4ba87ed0fd626e445b88c1087a045c074896f07622f2201ac01d12e60004492801f11ee0b0c0da897500521afc3f589b9116e2304283803e8047005c1a8801d12e6008c3718379121e09ec01a89390912106c07e88dd1c9625b201ac01d12e6008c29380aa804714540008925003a25cc4bb8351058600745338972802f04ec00083690705001623880050c76005c01189770a4e0da43338675047a19c44b6896f12ea25c400e89730aba0004492895b005225ac30284d1132224e446e803501ce0b3c4f480eb085e0eec23a83dd0a0e081a01ac01d12e6157441182c3158a10bc07587eb08a20f944dc808c8053000449284bf0b1a23dc00f890e8047000431d851503aa1b74401872d0149005e0008925003a25cc16186e112ee18ec28a8084800b090c19e4001800223dc00e8973057a013c4b8801d12e600d44b6802912ee005c31d800111ee0e1c41186bf0fda1fcc3e3807d12d605fc6ce8a8b004625bc05c839312b604641b083e704e6001424b879080471afc3f687b9137e1fcc3e387db0f9a202430289e90bde1a1c011821f0b0a0c1201ac087005325d438780a1003a25cc00088f712ea00a402280348053180c4ba804f12e2005c31d800111ee0e1c3f687f30fd6025c3dc87db144a052430f858112de25ac4048b1d182e182434384530256088401480c8812f25d43f58a250e1e013c4b8850d101e187c212896f06a2305a042c01d14ea25ca027c975003a25cc04289390e2e005c283880f12960d1413284db099a23044ad814b074e013c1d04085803a25cc4ba85070e71017e13380e0809f090c210401b84e608ba00bc975002e013c4b888190e2e006c02f8a710d322e3a02fc7170d461a7c34d404f803a25cc00088f70d0625d438780b712de013c17b8333102202b44b589770aae181404d805f0eba27a435f8a7502de05dc3f687eb0f9a021464981db0be1013e027805f92ea000447b801d12e6011616982d511ba0114460404f816e25bc4ba801d12e6000447b804f11ba1afc3f688110f7220244b5404f92ea005c00e8973012e0b9c460804f12ee354402f404f809e025e4ba80170a16025a05bc17312e9013e00e8973056a0b9c02740a5808600d204bc70f146214bc6ab839c802f00744b9800111ee0af400b40458e1e1434407850b068a12aa00bc975002e011400d8970808b01144bb8351103200744b98a61010b1c3c0524017808a25dc1a8801d12e6000447b808504e602d44878097063228c424389710e561afc3f687eb0eb628944dc863306da0d9c52d84dd0202005c6164097812e25c4577894b003a25cc2448662816b0dbc32b4097803a25cc23a80970c7e03ac408896a812f1c3c04b40858e1e00744b9848308fa25c451880b4808b0d4400088f706ee0dd4139800d12ea05cc042896f12da02dc4b8804511ba1c0c5a9895b0a0e203c285894b099e0d1407688c0816f120c00d40b58d7e1fac052ca25182e025e692896e810f25dc042c703015a17545f98673001900064ba80010a0e252a027ca61121e26e4512801d12e6013c13d822e80bf13544ad4043803a25cc02182c711b9010e021805f1296025c492801d12e60b2446080b11a520cfc087405f8086000404b8924808723dc00e82bd12e500e60c58043007100d600e816a805b156c13e82aa803f0d4c18d801d12e60b3c02f87f50e660e3c13a87ed14ee0a54081803517a20e341928af90eb6208c17d8e0302a2046c043821d0e9e03bc3aa87570ebe007c016817b08ee19040754019863609d43cf879d0efe1d6c14a82fb1c0608a4092808702020062030c2cf14c500d64b8831b04ea0bdc00e8973059e02d41a9805f0fda1fac3fa803500c229dc4dc873315f20a545a68b11064a0e3461f81b7010a036c052405f803a017c4b940b5803a25cc16786bf0fea1ccc57d4035806a02d400e8973059e243c13a831b0fda29dc14a87f50e66) (ReplayFast.packedGroup 6 0x6d4000804f00e6005403082d50d7e1fac4dc8a250fe61f1c3ed87ed14ee0e1c25a8045002e024400d81a106461b64039806105aa29d409580310af200042888ba901722bf4101808b02f61e543af8775009500be26d8ba880471354024401580260004039801500761afc3f589b90fe61f1c3e5804f00f2005c0488a750a2a008c04c80488047067c5c68cc0802b004c018805900021444027807300f2005c048805b0092005435f8a2914ea09cc3f9812b06d6145c3e3802f00460d840d0803300da125c420405b8122000400b803100b2144402784b5002a1afc5148a750fe604ac1b587c70046022c22c80a680b300740008511009e00540478a288097080404b8688808b0dcc5ba402385ce008a021c04f001328a42884001802a004c01f8009000100de03384d10095002601885650b6e0c8c037802d008a00dc0594001814a0244000832311e600c402180091a261afc3f58a2503961b62021c03101060ea2000c04f008600041918ba9014201b4026806b0062173402c84db196e01843e58085008202dc049827300b60304580405982a601aa021c0310002002201fc323003d00262b3807f010a01a4021400180120c8c0188001129e02b4741400180620024000805f016a00fc35f87f30f8e13fc3d18ea2807f0c8c00480b5007e1c5c1d3814b01120234057805900190006308807f000202ba05ac009064600c4056c083016a011202fc05f0b9e0cc40428623015902d604387170296367c2438483015e0cc405a880a8013002404840c18312098c0cb81d08013029434180c100e600240da8042818300c404180b1864602aa041c083010a188a055c04d1751020e38b80b10155010e05b8042802f005c04140bf802e04e205cc017048902de00b8146814f005c73d40a3802e290a021c0170085028600b8dfa8137005c70e4095802e373a047c017186d01f600b8e1280f3005c41c406d802e264a035c0171261018600b88cc809f005c4c5404b802e2512024c01712cd00d600b86368033005c4c0868313263714036806b163a305c1138457014e04ac0824009802e24c441c891b135209d418d80611656311452d80190b060d7c1c7822301821dc4127804900960c943c9800880630c8c00b80351752004c00b803100f200544c080170d7e1fb43dc882b0fd628943f987c7010626844c58d9d0db20c4c36b8555025611640274079809a00b400f4077802e377a018c017006a2ea40098030802302545cc8010806300c402ac017130100c6018804d802e39da018c05500e601dc00f80171342262c00b8555107212d403c80d90d7e1fb43f987eb077a1f1c51289b9094209cc3c88493009a127c0184079801e00ec1d3802501c6044424e4077802e05b2039c01712050156052801712ae005c02a84d7003e014c4a2401f802e007a01bc037010e01bc261405388161704029864f0145015601f802d008900062b3800100fa015201ec5c9156900c63a68031018e00f2027c077055100b61fa806f010e1302003c007005d00ae26084c307f6026c32340118022023c222402980e617fa008c095004e22b4008402780f215cc2fc4015802a003c01380a08003079c70b80b500023afa00ac0150069008e0a58023016a02bc1978268804701f402a80ae802b0c8c011800f0296013c01482b509ae00b45b58b9d099a00ac05b8014804f02e4011c3030046009a05cc0bf017200d205fc2bd120602e6027800f0e1e203c13082190a9502de08a8b9c802b331c00a403b85220b4c01d40b184ca02be03f808500b5017e38b805e815b01fc04284a70e2e2eac35580b50d3502ae2448af480470aec01140a5802e00d2050c70f01410146037805080a71704029409b8ae2371a04bc0c9027d015602a8b068003139c000409581ea0002047c0f70001023629180008113147c00040878a3a0002042c4f9000101fe27a800080fb10c4000407988660002039c42d000101c6254800080df128c000401b857a006a029c053011101a62e783b480bb170403c405980b2095a01cc2e1007100ae1ff802a805b01fc016402996da00a201dcb890075003e007830c809f003c0684045801e1262021c00f079500fe00788128077003c4734035801e2672016c00f128500ae00789648053003c4aa4027801e2402011c00f119500861b48b80803f003c7184005985e112c0028ccf134a322c698401d8026024200bc4f70001004e07d8000802303e4000400986aa01741c58753002607e41414005816237e2000c001124a004447b801f121e0084002800900d200fc00b88c101e20e044ba86f51aa22a0c6e94009802223dc0008925003a25cc16780230d7e0014341803f003e243c3f589b9004225d406b8d5100121a741a889f504ee1e6200bc01d12e6136c00b402192ee0004011802111ba010c01a896c8043001401f801d12e60004492801111ee0b3c4bb835b0046005c35f87eb137209cc15680bb059625b453580450ada31c40cb810d036a007c4878975144a12d4341803b00e2065431d80291aea00ac2f4828b03de100a008c01d12e6000449280230042237416b86bf0fe61fac3e389b9002200b44b6802712ee07540394027809e004600e8973002e0004492802111ba0b5c01186bf0fea1ccc3f987db0fda1ee4487801117aa25d418c8026805b00b40228977009f))) (q (q (ReplayFast.packedGroup 4 0x2e640088027017601c404f400d8002005c14280d5003a2ea4036804d0122000c0068025016e1f8c027401d8002101c057401b800200440f7815f0aea322c30a80288007000400b8e8700262ea400080030099005e00980170046005c00e801b16b10076000801d0036005c001802b09ae0b1c46b402b858e236200ec01b002e2d6400b82b50036007402380d30001007600084bb0139006e0008323002e00745d480650099003600085c3087a00345cc801a80470b0c0354005800a000200ec2c900c1006e000848900720b8402081d70846113401a400d800212242e082e100820094575805d07de003405480e4801b193c12e800c802f004c01f84b50882024435f87eb06ca09ec51289b910f208bc52d836d01150056148800180020292007c6db0722315c045400186462ea403b801d002a01ac1ad800106462ea400780310d7e1fac51286d90c76229c0264001802602940488015001e005400080b7008500560528013007e0c8c5d48001003601f400a802d002e35e200dc0310036007c02480370029006e00a8031016202041fa85290d29005e043806f00550056009801b0f9600040278073002a018416a86bf0fd628943f987c700f2005c0488a750db204ac4dc8a2505aa09cc0cf819b04da330405e807a80370054030802300b2) (ReplayFast.packedGroup 3 0xc00680230d7e1fd439987eb13721fcc3e387ed00aa14440358079002e180c04a860b0c1a00141a880b706ae0d6400c804f0aaa067c00a88851512012432283e5000e12e200ccc63004100562aa80bf11090016001806b001a14441258079002e0bdc5ed800b0029000600b8011000a000400f4005802e003400180230d7e1fb43e685110fd628943dc80130122006405b8a29009e1b6431d8011007a0014055400181aa000200ac01500c500461428000801b004c19180ab0646000c0068091016e000c75686bf0fd6289436c863b0fe61f1c042801100a6007a008c0010f96000c0358017050a013c04d80570036)) (q (ReplayFast.packedGroup 2 0x400b80110026000c0278051007d000e00180b70122008c00680088003000c011800d0a2201ac06c86bf0fe61fac3fa87db144a1ccc00087cb04960014051868b08aa001c024801300d6024405b83c307a6002c03a8390800f000c035800d0a22092c01184b500d6004c04880b70786003a002c0010f96) (ReplayFast.packedGroup 0 0xa500020184191802e8003))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h62 h64 h91 h110 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1795,(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3978,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2043,Z2858⟩,⟨⟨(R u6 Z638 6),Z4060,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),(R u110 Z2363 110),Z3299⟩,⟨⟨Z876,(R Z4151 u62 62),Z876,Z876⟩,(R Z1583 u91 91),(R (R Z2567 u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3920,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R Z1850 u108 108),Z2788⟩,⟨⟨Z421,Z4005,Z421,Z421⟩,(R Z1318 u122 122),(R u121 Z2100 121),Z2906⟩,⟨⟨(R u7 Z695 7),Z4091,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R u112 Z2411 112),Z3320⟩,⟨⟨(R u27 Z913 27),(R Z4167 u62 62),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1637,(R (R Z2618 u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2809⟩,⟨⟨(R u27 Z484 27),(R Z4023 u45 45),(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1381 27),(R (R Z2217 u108 108) u123 123),Z3096⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1519,(R u112 (R u110 Z2464 110) 112),Z3378⟩,⟨(R Z977 u52 52),Z1707,Z2679,Z3784⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3960,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,(R u71 Z1991 71),Z2838⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,Z1415,(R u110 Z2306 110),Z3245⟩,⟨⟨(R u65 Z832 65),Z4127,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R u57 Z2503 57),Z3508⟩,⟨Z1034,Z1752,Z2695,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),Z1803,Z2760⟩,⟨⟨(R u1 Z379 1),Z3984,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1252 121),(R u112 Z2054 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4078,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,(R u112 (R u110 Z2368 110) 112),Z3303⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,Z1589,Z2579,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3926,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1126 7),Z1883,Z2794⟩,⟨⟨Z450,Z4010,Z450,Z450⟩,(R u27 Z1333 27),(R u121 Z2107 121),Z2910⟩,⟨⟨(R u7 Z704 7),Z4096,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u62 62),(R u112 Z2415 112),Z3327⟩,⟨Z931,(R u1 Z1647 1),Z2626,Z3663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3946,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,(R u110 (R u70 Z1946 70) 110),Z2814⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,(R u27 Z1385 27),(R Z2222 u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u112 Z781 112),Z4113,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1525,(R u112 (R u110 Z2475 110) 112),Z3386⟩,⟨Z988,Z1722,Z2683,Z3792⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3966,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1210,(R u71 Z1999 71),Z2843⟩,⟨⟨(R Z577 u108 108),(R Z4046 u62 62),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1419,Z2313,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z846,Z4131,Z846,Z846⟩,Z1550,(R u121 Z2522 121),Z3515⟩,⟨Z1041,Z1768,Z2699,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1097 70),Z1829,Z2780⟩,⟨⟨(R u65 Z402 65),Z3990,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1269,(R u57 Z2072 57),Z2890⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4083,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1477 u125 125),(R u110 Z2374 110),(R u112 Z3307 112)⟩,⟨⟨Z894,Z4159,Z894,Z894⟩,(R Z1612 u64 64),(R Z2588 u122 122),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),Z1892,Z2801⟩,⟨⟨Z463,Z4014,Z463,Z463⟩,(R (R u27 Z1347 27) u59 59),Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z720 71),(R Z4100 u62 62),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2420,Z3337⟩,⟨(R Z949 u91 91),(R u65 Z1676 65),(R Z2644 u123 123),Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3952,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1187,(R u7 Z1965 7),Z2819⟩,⟨⟨(R Z521 u91 91),Z4032,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1389,(R u44 Z2231 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u112 (R Z2486 u108 108) 112),Z3427⟩,⟨Z1000,Z1733,Z2687,Z3816⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3970,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1216,(R u71 Z2004 71),Z2847⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,(R Z1423 u91 91),(R Z2328 u125 125),Z3291⟩,⟨⟨Z856,(R Z4136 u45 45),Z856,Z856⟩,Z1563,(R u121 Z2529 121),Z3545⟩,⟨(R Z1051 u69 69),Z1777,(R Z2722 u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),Z1844,Z2784⟩,⟨⟨(R u65 Z409 65),(R Z3997 u45 45),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1294 u58 58),(R Z2086 u45 45),Z2901⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,Z1481,Z2401,Z3312⟩,⟨⟨(R u27 Z900 27),(R Z4163 u62 62),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1620,Z2594,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3935 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R Z1902 u69 69),Z2805⟩,⟨⟨Z473,Z4019,Z473,Z473⟩,(R u27 Z1377 27),Z2185,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z730 71),(R Z4104 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2425,Z3352⟩,⟨Z953,Z1687,Z2675,Z3776⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3956,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,(R u7 Z1976 7),Z2834⟩,⟨⟨Z527,Z4037,Z527,Z527⟩,Z1395,(R u44 Z2238 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4122,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1540 27),(R u57 Z2496 57),Z3472⟩,⟨Z1022,Z1744,Z2691,Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3974,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R Z2033 u48 48),Z2854⟩,⟨⟨Z625,Z4056,Z625,Z625⟩,Z1430,(R u112 (R u110 Z2359 110) 112),Z3295⟩,⟨⟨Z866,Z4147,Z866,Z866⟩,Z1575,Z2541,Z3550⟩,⟨(R u6 Z1060 6),Z1784,(R Z2747 u125 125),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1797,Z2753⟩,⟨⟨Z368,Z3980,Z368,Z368⟩,(R u57 Z1235 57),(R u112 Z2045 112),Z2859⟩,⟨⟨(R u6 Z644 6),(R Z4061 u62 62),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1455,(R u110 Z2365 110),(R u112 Z3300 112)⟩,⟨⟨Z878,Z4152,Z878,Z878⟩,(R Z1585 u91 91),Z2568,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3921 u45 45),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R Z1851 u108 108),Z2791⟩,⟨⟨Z431,Z4007,Z431,Z431⟩,(R Z1319 u122 122),(R u121 Z2102 121),Z2907⟩,⟨⟨(R u7 Z697 7),Z4092,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R u112 Z2412 112),Z3321⟩,⟨(R u27 Z916 27),Z1638,(R (R Z2619 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨Z188,Z3943,Z188,Z188⟩,(R u71 Z1156 71),(R u110 (R u70 Z1940 70) 110),Z2811⟩,⟨⟨(R u27 Z490 27),Z4025,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1382 27),(R (R Z2219 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u112 Z772 112),Z4110,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1520,(R u112 (R u110 Z2465 110) 112),Z3382⟩,⟨Z980,Z1710,Z2680,Z3786⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3961 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1202,(R u71 Z1993 71),Z2839⟩,⟨⟨Z570,Z4043,Z570,Z570⟩,Z1416,(R u110 Z2307 110),Z3247⟩,⟨⟨(R u65 Z837 65),Z4128,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1546 27),(R u57 Z2505 57),Z3509⟩,⟨Z1035,Z1754,Z2696,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1091 70),(R u44 Z1804 44),Z2765⟩,⟨⟨(R u1 Z383 1),Z3987,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1260 121),Z2060,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4079,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R u112 (R u110 Z2369 110) 112),(R u112 Z3304 112)⟩,⟨⟨Z886,(R Z4156 u62 62),Z886,Z886⟩,Z1601,Z2580,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1127 7),Z1884,Z2796⟩,⟨⟨Z453,(R Z4011 u62 62),Z453,Z453⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2109 121),Z2911⟩,⟨⟨(R u7 Z706 7),Z4097,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1506 u62 62),(R u112 Z2416 112),Z3331⟩,⟨Z937,(R u65 Z1670 65),Z2627,Z3668⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3947,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1181,(R u110 (R u70 Z1949 70) 110),Z2815⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,Z1386,(R u44 Z2225 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u112 Z784 112),(R Z4114 u45 45),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1526,(R u112 (R u110 Z2476 110) 112),Z3388⟩,⟨Z991,Z1725,Z2684,Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3967,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1212,(R u71 Z2000 71),Z2844⟩,⟨⟨(R Z578 u108 108),Z4047,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1420,Z2315,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4133 u45 45),Z847,Z847⟩,(R u27 Z1552 27),(R u121 Z2523 121),Z3519⟩,⟨Z1043,Z1773,Z2700,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),Z1831,Z2781⟩,⟨⟨(R u65 Z403 65),Z3992,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1291 u58 58),(R u57 Z2074 57),Z2891⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R u110 Z2380 110),Z3308⟩,⟨⟨Z895,(R Z4160 u62 62),Z895,Z895⟩,Z1614,(R Z2589 u122 122),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),Z1895,Z2802⟩,⟨⟨Z468,Z4015,Z468,Z468⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2167 u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4101,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2421,Z3339⟩,⟨(R Z950 u91 91),(R u65 Z1679 65),(R Z2645 u123 123),Z3754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3953,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1189,(R u7 Z1967 7),Z2823⟩,⟨⟨(R Z524 u91 91),Z4034,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1390,(R u44 Z2232 44),Z3211⟩,⟨⟨(R u1 Z804 1),Z4119,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1535 27),Z2488,Z3443⟩,⟨Z1001,Z1741,Z2688,Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3971,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u27 Z1220 27) 57),Z2005,Z2849⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,(R Z1425 u91 91),(R u112 (R u110 Z2356 110) 112),Z3292⟩,⟨⟨Z858,(R Z4137 u45 45),Z858,Z858⟩,Z1564,(R u121 Z2531 121),Z3546⟩,⟨(R Z1053 u69 69),Z1778,(R Z2726 u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,Z1105,(R Z1846 u108 108),Z2785⟩,⟨⟨(R u65 Z411 65),(R Z3998 u45 45),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1307,(R u121 Z2093 121),Z2902⟩,⟨⟨(R u7 Z688 7),(R Z4088 u62 62),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,(R (R Z2404 u45 45) u48 48),Z3317⟩,⟨⟨Z902,Z4164,Z902,Z902⟩,Z1634,Z2607,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3936 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2806⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,(R u27 Z1378 27),Z2188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4106,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2427,Z3372⟩,⟨(R Z973 u52 52),Z1693,Z2676,Z3778⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3957,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1194,(R u7 Z1977 7),Z2835⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1412,(R u44 Z2239 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z4123 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1541 27),(R u57 Z2497 57),Z3477⟩,⟨(R Z1025 u5 5),Z1745,Z2692,Z3829⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3975 u62 62),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2038,Z2855⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R u110 Z2360 110),(R u112 Z3296 112)⟩,⟨⟨Z868,Z4148,Z868,Z868⟩,Z1576,(R (R Z2562 u52 52) u58 58),Z3563⟩,⟨(R u6 Z1065 6),Z1786,(R Z2748 u125 125),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),Z1798,Z2754⟩,⟨⟨(R u1 Z370 1),Z3982,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1249 121),(R u112 Z2048 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4062,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1460,(R u112 (R u110 Z2366 110) 112),Z3301⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R Z1586 u91 91),Z2570,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3922 u45 45),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1122 7),(R (R Z1874 u5 5) u45 45),Z2792⟩,⟨⟨Z437,Z4008,Z437,Z437⟩,(R Z1320 u122 122),(R u121 Z2104 121),Z2908⟩,⟨⟨(R u7 Z701 7),(R Z4093 u45 45),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1492,(R u112 Z2413 112),Z3323⟩,⟨Z925,Z1639,(R Z2620 u59 59),Z3645⟩⟩,⟨⟨⟨Z189,Z3944,Z189,Z189⟩,Z1158,(R u70 Z1941 70),Z2812⟩,⟨⟨(R u27 Z493 27),Z4026,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1383 27),(R (R Z2220 u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z777,(R Z4111 u62 62),Z777,Z777⟩,Z1522,(R u112 Z2469 112),Z3384⟩,⟨Z981,Z1720,Z2681,Z3787⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3962 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1204,(R u71 Z1994 71),Z2840⟩,⟨⟨(R Z575 u108 108),Z4044,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1417,(R u110 Z2309 110),Z3257⟩,⟨⟨Z840,Z4129,Z840,Z840⟩,(R u27 Z1547 27),(R u121 Z2516 121),Z3510⟩,⟨Z1037,Z1760,Z2697,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1093 70),(R Z1822 u52 52),Z2766⟩,⟨⟨(R u65 Z396 65),Z3988,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1261 121),Z2064,Z2886⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4080,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1471,(R u112 (R u110 Z2371 110) 112),Z3305⟩,⟨⟨Z889,Z4157,Z889,Z889⟩,(R Z1609 u64 64),Z2583,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),Z1886,Z2797⟩,⟨⟨Z457,(R Z4012 u62 62),Z457,Z457⟩,(R (R u27 Z1345 27) u59 59),Z2112,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4098,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,(R u112 Z2418 112),Z3333⟩,⟨(R Z945 u91 91),(R u65 Z1673 65),(R Z2641 u123 123),Z3690⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3948,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1184,(R u70 Z1950 70),Z2817⟩,⟨⟨Z507,(R Z4030 u62 62),Z507,Z507⟩,Z1387,(R u44 Z2226 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z786,Z4116,Z786,Z786⟩,Z1531,(R u112 (R u110 Z2477 110) 112),Z3424⟩,⟨Z994,Z1727,Z2685,Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3968,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1213,(R u71 Z2002 71),Z2845⟩,⟨⟨(R Z579 u108 108),Z4049,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1421,Z2317,(R Z3261 u125 125)⟩,⟨⟨Z849,(R Z4134 u45 45),Z849,Z849⟩,(R u27 Z1553 27),(R u121 Z2525 121),Z3522⟩,⟨Z1045,Z1774,Z2713,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z1837,Z2782⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R u57 Z2078 57),Z2896⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4085,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1479 u125 125),Z2382,(R u112 Z3309 112)⟩,⟨⟨Z897,Z4161,Z897,Z897⟩,Z1617,(R Z2591 u122 122),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2803⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,Z1375,Z2170,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z726 71),Z4102,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2422,Z3341⟩,⟨Z951,(R u65 Z1682 65),(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3954,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1190,(R u7 Z1968 7),Z2824⟩,⟨⟨(R Z525 u91 91),Z4035,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1391,(R u44 Z2233 44),Z3231⟩,⟨⟨Z814,Z4120,Z814,Z814⟩,Z1538,(R u57 Z2490 57),Z3445⟩,⟨Z1002,Z1742,Z2689,Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3972,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),Z2011,Z2850⟩,⟨⟨Z616,Z4053,Z616,Z616⟩,(R Z1426 u91 91),(R u112 (R u110 Z2357 110) 112),(R u112 Z3293 112)⟩,⟨⟨Z860,(R (R Z4138 u45 45) u62 62),Z860,Z860⟩,Z1569,(R u121 Z2532 121),Z3547⟩,⟨(R Z1056 u69 69),Z1780,Z2729,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3916,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),(R Z1847 u108 108),Z2786⟩,⟨⟨(R u65 Z412 65),Z4001,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1309,(R u121 Z2096 121),Z2903⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,(R u112 Z2409 112),Z3318⟩,⟨⟨Z905,(R Z4165 u62 62),Z905,Z905⟩,Z1635,(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2807⟩,⟨⟨(R u27 Z477 27),Z4021,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1379 27),(R Z2196 u59 59),Z3052⟩,⟨⟨Z735,Z4107,Z735,Z735⟩,Z1517,Z2434,Z3373⟩,⟨(R Z975 u52 52),Z1701,Z2677,Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3958,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u7 Z1978 7),Z2836⟩,⟨⟨Z554,(R Z4039 u45 45),Z554,Z554⟩,Z1413,(R u44 Z2243 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4125,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1543,(R u57 Z2499 57),Z3488⟩,⟨(R Z1027 u5 5),Z1746,Z2693,Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3976 u62 62),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u112 Z2039 112),Z2856⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R u110 Z2361 110),Z3297⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,(R Z1581 u91 91),(R (R Z2563 u52 52) u58 58),Z3564⟩,⟨(R u6 Z1069 6),Z1789,(R Z2750 u125 125),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),Z1799,Z2759⟩,⟨⟨(R u1 Z373 1),Z3983,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1251 121),(R u112 Z2051 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4077,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1465,(R u112 (R u110 Z2367 110) 112),(R u112 Z3302 112)⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,Z1587,Z2571,Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3925,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1124 7),Z1879,Z2793⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,(R Z1321 u122 122),(R u121 Z2106 121),Z2909⟩,⟨⟨(R u7 Z703 7),Z4095,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,(R u112 Z2414 112),Z3324⟩,⟨Z928,(R u1 Z1644 1),Z2623,Z3656⟩⟩,⟨⟨⟨Z190,Z3945,Z190,Z190⟩,Z1163,(R u70 Z1944 70),Z2813⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,(R u27 Z1384 27),(R (R Z2221 u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u112 Z778 112),Z4112,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1523,(R u112 Z2471 112),Z3385⟩,⟨Z985,Z1721,Z2682,Z3789⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3965,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1207,(R u71 Z1997 71),Z2841⟩,⟨⟨(R Z576 u108 108),Z4045,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1418,(R u110 Z2311 110),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,(R Z4130 u62 62),Z845,Z845⟩,Z1549,(R u121 Z2519 121),Z3512⟩,⟨Z1039,Z1763,Z2698,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1095 70),Z1828,(R Z2777 u62 62)⟩,⟨⟨(R u65 Z399 65),Z3989,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1263 u91 91),(R u57 Z2067 57),Z2888⟩,⟨⟨(R u70 Z670 70),(R Z4081 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),(R u110 Z2372 110),(R u112 Z3306 112)⟩,⟨⟨Z892,Z4158,Z892,Z892⟩,(R Z1610 u64 64),Z2586,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),Z1889,Z2800⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R (R u27 Z1346 27) u59 59),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),Z4099,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2419,Z3335⟩,⟨(R Z948 u91 91),(R u65 Z1675 65),(R Z2642 u123 123),Z3706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3951,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1186,(R u110 (R u70 Z1951 70) 110),Z2818⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,Z1388,(R u44 Z2227 44),(R u110 Z3204 110)⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,(R u112 Z2481 112),Z3425⟩,⟨Z998,Z1731,Z2686,Z3810⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3969,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1214,(R u71 Z2003 71),Z2846⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4050,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1422 u91 91),Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z854,(R Z4135 u45 45),Z854,Z854⟩,Z1562,(R u121 Z2528 121),Z3524⟩,⟨Z1048,Z1775,(R Z2721 u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3912,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),Z1841,Z2783⟩,⟨⟨(R u65 Z408 65),Z3996,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1293 u58 58),(R u57 Z2080 57),Z2897⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4086,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1480 u125 125),Z2399,(R u112 Z3310 112)⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,Z1619,(R Z2592 u122 122),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3934,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2804⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,(R u27 Z1376 27),Z2183,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z729 71),Z4103,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2424,Z3351⟩,⟨Z952,(R u65 Z1685 65),Z2674,Z3775⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3955,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1191,(R u7 Z1973 7),Z2833⟩,⟨⟨(R Z526 u91 91),Z4036,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1393,(R u44 Z2237 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z4121 u62 62),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1539 27),(R u57 Z2493 57),Z3446⟩,⟨Z1003,Z1743,Z2690,Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3973,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z2014,Z2853⟩,⟨⟨Z622,(R Z4054 u45 45),Z622,Z622⟩,Z1428,(R u112 (R u110 Z2358 110) 112),Z3294⟩,⟨⟨Z863,(R Z4139 u45 45),Z863,Z863⟩,Z1570,Z2537,Z3548⟩,⟨Z1057,Z1783,Z2745,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3918,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R Z1849 u108 108),Z2787⟩,⟨⟨Z417,Z4004,Z417,Z417⟩,(R Z1317 u122 122),(R u121 Z2098 121),Z2904⟩,⟨⟨(R u7 Z694 7),Z4090,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1484,(R u112 Z2410 112),Z3319⟩,⟨⟨(R u27 Z907 27),Z4166,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1636,(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2808⟩,⟨⟨(R u27 Z480 27),Z4022,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1380 27),Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4108,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1518,(R u112 (R u110 Z2463 110) 112),Z3376⟩,⟨(R Z976 u52 52),Z1705,Z2678,Z3783⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3959,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1198,(R u71 Z1988 71),Z2837⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,Z1414,(R u110 Z2304 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R u57 Z2502 57),Z3491⟩,⟨Z1032,Z1749,Z2694,Z3833⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3977,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u27 Z1232 27) 57),(R u112 Z2042 112),Z2857⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1452 u61 61),(R u110 Z2362 110),(R u112 Z3298 112)⟩,⟨⟨Z875,Z4150,Z875,Z875⟩,(R Z1582 u91 91),(R (R Z2565 u52 52) u58 58),Z3566⟩,⟨(R u6 Z1071 6),Z1794,(R Z2751 u125 125),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
