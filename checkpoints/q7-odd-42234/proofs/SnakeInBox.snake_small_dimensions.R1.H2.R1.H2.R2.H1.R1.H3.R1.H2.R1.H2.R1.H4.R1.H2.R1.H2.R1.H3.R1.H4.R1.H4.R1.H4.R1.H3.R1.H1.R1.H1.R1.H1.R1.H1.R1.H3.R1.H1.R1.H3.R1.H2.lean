import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 1572970) (lf 56628003266595) (lf 56628003266595)) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 100949364644900102929465414) (lf 1024045)) (node (node (lf 5838659603) (lf 1089638) (lf 5838659603) (lf 5838659603)) (lf 66524279119913) (lf 122609976533143) (lf 140754468700348)) (node (node (lf 10805813397) (lf 868369) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 68725718556701) (lf 3326229))) (node (node (node (lf 303109) (lf 3539273) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 14227914836) (lf 97318121808009) (lf 97318121808009)) (lf 12101532526851584983048) (lf 123710025179297)) (node (node (lf 401425) (lf 3473785) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 53331750395977) (lf 69826438291535)) (node (node (lf 10330428900450345598984) (lf 12080021511) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1116994424494424216) (lf 123709622493385) (lf 141304359002361)) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (lf 140200686117039) (lf 139103322218701) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 138553095848026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979607107) (lf 61029808136231)) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (lf 93089501971846011145191444) (lf 5839151171) (lf 206716307046456)) (node (node (lf 1269787) (lf 835591) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 52233044189211) (lf 3195139)) (node (node (lf 53328528777241) (lf 136350717116456) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728441) (lf 69825498701911) (lf 3457321))) (node (node (node (lf 1286289) (lf 3440993) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 14027432139) (lf 66527500509225)) (node (node (lf 117108525670547) (lf 12080685108) (lf 117108525670547) (lf 117108525670547)) (lf 4228276247) (lf 120960776315076) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 12482723857) (lf 981886983952629915) (lf 981886983952629915)) (lf 11658900734477227884572) (lf 1810525) (lf 3227913)) (node (node (lf 10699336765825203077155) (lf 109963645616186) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 5570617411) (lf 123710025195679) (lf 3506485)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 11678310534) (lf 116561655005256) (lf 11678310534) (lf 11678310534)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 1433745) (lf 3506545) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 16040730831) (lf 8523735147)) (node (node (lf 118208171532435) (lf 16644087928) (lf 118208171532435) (lf 118208171532435)) (lf 106115288703129) (lf 999917878962077846) (lf 1720444884832075870)) (node (node (lf 14832345237) (lf 16912449553) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 123709890978005) (lf 3277079))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (lf 864788446912544912) (lf 101553310987325458780586000) (lf 16040706222)) (node (node (lf 101715631349911) (lf 1572871) (lf 101715631349911) (lf 101715631349911)) (lf 34638710399003) (lf 119311307448473) (lf 141304358969537)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 864796144299262110) (lf 9298167940976811344076) (lf 3277089))) (node (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483674283) (lf 136354475212896) (lf 12483674283) (lf 12483674283)) (lf 13826097355) (lf 13208364209916567142438)) (node (node (lf 29138736029715) (lf 1105925) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 102157552558725185994768402) (lf 141303956185305)) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 104575551798932480008470554) (lf 3260675)) (node (node (lf 123708011454623) (lf 12886376500) (lf 123708011454623) (lf 123708011454623)) (lf 141300197695665) (lf 52232909938767) (lf 3244331))) (node (node (node (lf 1417349) (lf 3359079) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 14832771277) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 1572997) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103820822) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 4093878299) (lf 13422362641) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 53332555816989) (lf 3260685)) (node (node (lf 10773096719422698307588) (lf 123157785346106) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 46734412128323) (lf 140202833862863) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 13422608456) (lf 26940786663433) (lf 26940786663433)) (lf 113263121064070) (lf 1585320401457348640)) (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 14966972615) (lf 7449927727)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 136903762043093) (lf 14093884496544365527102)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 121510733455565) (lf 3473689))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 14362165334) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 941365585509941392) (lf 7449944145)) (node (node (lf 119307280490633) (lf 14227767303) (lf 119307280490633) (lf 119307280490633)) (lf 34638576115755) (lf 136904298930329) (lf 141304224555201)) (node (node (lf 14966579355) (lf 12886278184) (lf 14966579355) (lf 14966579355)) (lf 106115691421873) (lf 9298154428528259072156) (lf 3195173))) (node (node (node (lf 237585) (lf 3277149) (lf 237585) (lf 237585)) (node (lf 368683) (lf 16643981414) (lf 368683) (lf 368683)) (lf 5167996997) (lf 7047274569)) (node (node (lf 46731190542357) (lf 1187845) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524836) (lf 1531274456545771588) (lf 140754200363224)) (node (node (lf 102814874558611) (lf 17046683655) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 104576584825607806998102042) (lf 3350935)) (node (node (lf 7084274890716363292816) (lf 119858847760436) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595545760) (lf 69825364451359) (lf 3178801))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 5436465223) (lf 7181262891)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1515577) (lf 47834326425623) (lf 2072701)) (node (node (lf 6241394717) (lf 14362001425) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 68725718605901) (lf 3211535)) (node (node (lf 12148121765) (lf 138550948364346) (lf 12148121765) (lf 12148121765)) (lf 117111747322053) (lf 122610245099679) (lf 3359035)))) (node (node (node (node (lf 9798992004) (lf 3408201) (lf 9798992004) (lf 9798992004)) (node (lf 89464347826474012186542088) (lf 139651399532616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 57729259987013) (lf 123710025212121)) (node (node (lf 927837191354318982) (lf 3375481) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 53331750412365) (lf 61030076833871)) (node (node (lf 18143619751945) (lf 10200743943) (lf 18143619751945) (lf 18143619751945)) (lf 136901614182553) (lf 123709622509721) (lf 140754603065534)) (node (node (lf 4228112411) (lf 109961363914776) (lf 4228112411) (lf 4228112411)) (lf 11732696719070832476190) (lf 139103053766813) (lf 3195163))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 123159932829786) (lf 58827831877675) (lf 58827831877675)) (lf 1663051) (lf 1613989)) (node (node (lf 3422740499) (lf 3359103) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 6107603027) (lf 679987)) (node (node (lf 7969822190145161576596) (lf 14630469639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550600218) (lf 9150593986187843141784) (lf 1157564758855778496)) (node (node (lf 8191210140627843104918) (lf 119858042454056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744825) (lf 53332690034767) (lf 3227943))) (node (node (node (lf 368645) (lf 3318163) (lf 368645) (lf 368645)) (node (lf 4094009381) (lf 16912449642) (lf 4094009381) (lf 4094009381)) (lf 663629) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 10201636888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 1531274456545656852) (lf 1153058409375531192)) (node (node (lf 120409073901723) (lf 11274616849) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 122060556427466) (lf 3514795)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 105785658223678075989245982) (lf 3375413))) (node (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (lf 7449468971) (lf 6375989323) (lf 876589)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 3825541145) (lf 1540278906820018198) (lf 17181941948)) (node (node (lf 10805813403) (lf 15033171985) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 53332555767837) (lf 3326223)) (node (node (lf 56627600613411) (lf 14362869846) (lf 56627600613411) (lf 56627600613411)) (lf 954875284611965060) (lf 140202699579551) (lf 3178813))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 6912532515) (lf 16644571256) (lf 6912532515) (lf 6912532515)) (lf 56630151028807) (lf 1843297)) (node (node (lf 647215) (lf 3441009) (lf 647215) (lf 647215)) (lf 11879702699) (lf 14027448523) (lf 1639378441197944876)) (node (node (lf 5838725143) (lf 868357) (lf 5838725143) (lf 5838725143)) (lf 66524279119897) (lf 122060287959238) (lf 2089087)) (node (node (lf 12684894365) (lf 1187946) (lf 12684894365) (lf 12684894365)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3162391))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 14227947604) (lf 101716168319113) (lf 101716168319113)) (lf 12101532530700077023240) (lf 123710025113761)) (node (node (lf 663569) (lf 3506553) (lf 663569) (lf 663569)) (lf 106114751783081) (lf 5436448841) (lf 69826438291503)) (node (node (lf 10330428900450345582600) (lf 12080701492) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1116998273120665752) (lf 136904298930389) (lf 141304359002337)) (node (node (lf 86441664369572614550798358) (lf 10201382936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117023) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 139652607492186) (lf 102816082665643) (lf 102816082665643)) (lf 12175256455500821782594) (lf 1612349146718330950)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782372) (lf 5839151123) (lf 25233924152)) (node (node (lf 32437673631771) (lf 1106022) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 51133398278171) (lf 3219847)) (node (node (lf 10625473221738958618640) (lf 138549740404776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557105825) (lf 53332690001951) (lf 3522857))) (node (node (node (lf 1417361) (lf 3473761) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 13758980293) (lf 16712016073)) (node (node (lf 117110136283283) (lf 12482723845) (lf 117110136283283) (lf 117110136283283)) (lf 3422871575) (lf 120960776315028) (lf 8389615675)) (node (node (lf 1286173) (lf 12483436602) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 53332555817045) (lf 3178765)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 11880072519325024026691) (lf 123710025162959) (lf 3522869)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 117661166649416) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 13893198023) (lf 7449960495)) (node (node (lf 711652314142883974) (lf 16912449541) (lf 711652314142883974) (lf 711652314142883974)) (lf 136902151184565) (lf 122060220711062) (lf 1720444884832075838)) (node (node (lf 14832607389) (lf 16912621692) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 123709890977997) (lf 3375385))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 119861129461846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3375485) (lf 1712273) (lf 1712273)) (lf 434227) (lf 114912858317001) (lf 139654017433774)) (node (node (lf 119309428007063) (lf 1572999) (lf 119309428007063) (lf 119309428007063)) (lf 67624193466427) (lf 136903762026649) (lf 141304358772929)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 1144019871287591070) (lf 8265136760400524181660) (lf 3457315))) (node (node (node (lf 6198790635083801870468) (lf 3440987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (lf 14631420107) (lf 1612349146650951718)) (node (node (lf 46730922074131) (lf 1089543) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 1744981) (lf 141303956185273)) (node (node (lf 50031738707987) (lf 16644104312) (lf 50031738707987) (lf 50031738707987)) (lf 103366643761306) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 106113677893785) (lf 109963242962996) (lf 106113677893785) (lf 106113677893785)) (lf 141300197630113) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 1679493) (lf 3408231) (lf 1679493) (lf 1679493)) (lf 846773498580123812) (lf 14832738501) (lf 136355079848104)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674166186006) (lf 1761367) (lf 8255266907)) (node (node (lf 6241361947) (lf 13422960712) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 51133398294605) (lf 3293453)) (node (node (lf 99517413531813) (lf 12483084346) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 140202833862815) (lf 3473719)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786647049) (lf 13422641224) (lf 26940786647049) (lf 26940786647049)) (lf 117661570228358) (lf 12986944728738600452128)) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 16040714439) (lf 8523735119)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (lf 483379) (lf 1008921229322190992) (lf 1657385142991847472)) (node (node (lf 119309428007061) (lf 14228185172) (lf 119309428007061) (lf 119309428007061)) (lf 34638576115739) (lf 136903761928345) (lf 141303956119745)) (node (node (lf 12819095703) (lf 109962437656616) (lf 12819095703) (lf 12819095703)) (lf 106115691421857) (lf 9298167940976408625308) (lf 3227941))) (node (node (node (lf 368657) (lf 3342685) (lf 368657) (lf 368657)) (node (lf 3288703013) (lf 16912449638) (lf 3288703013) (lf 3288703013)) (lf 630859) (lf 7047274537)) (node (node (lf 46732801155093) (lf 1089553) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 1531274456545771540) (lf 140754200363192)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 122610379350171) (lf 3416479)) (node (node (lf 8264866511433774596240) (lf 123157382692916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933595480224) (lf 69825364418639) (lf 3211569))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 6376005711) (lf 13355992209000575352874)) (node (node (lf 7822230220957885309060) (lf 14362001413) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3825639465) (lf 52232641372183) (lf 1711436586065559612)) (node (node (lf 4093878293) (lf 14362484822) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 68725718605853) (lf 3244303)) (node (node (lf 810742502202318980) (lf 139650460008506) (lf 810742502202318980) (lf 810742502202318980)) (lf 13758963909) (lf 140202699612367) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 117661971955796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12101532530700077023300) (lf 141302345490653)) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 53331750412361) (lf 61030076833839)) (node (node (lf 10330320810210796666888) (lf 10201653272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864792845361676440) (lf 136903762043081) (lf 140754602934462)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 123709890928845) (lf 3244315))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 58827026554915) (lf 14630568026) (lf 58827026554915) (lf 58827026554915)) (lf 50032947060803) (lf 15637979301)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 5704933443) (lf 203417839091762)) (node (node (lf 7969822186296669536392) (lf 14630838362) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178115550791936065562) (lf 9150593986187708924056) (lf 1157563659344150720)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 106115691323553) (lf 69825498701915) (lf 3375401))) (node (node (node (lf 368669) (lf 3342687) (lf 368669) (lf 368669)) (node (lf 368677) (lf 17046683754) (lf 368677) (lf 368677)) (lf 6241755205) (lf 8121032777)) (node (node (lf 99516071190675) (lf 11274616837) (lf 99516071190675) (lf 99516071190675)) (lf 4228325415) (lf 121510599237829) (lf 1153058409375531192)) (node (node (lf 120409073868947) (lf 11275477032) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810925) (lf 122060556427418) (lf 3547567)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 5033730115) (lf 123710025195735) (lf 3391797))) (node (node (node (lf 385031) (lf 3178861) (lf 385031) (lf 385031)) (lf 4228243495) (lf 6375989319) (lf 8389484621)) (node (node (lf 2080579607) (lf 15033171973) (lf 2080579607) (lf 2080579607)) (lf 8120639529) (lf 1540282755446259734) (lf 140754468700348)) (node (node (lf 10537361557) (lf 15033573472) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 68725987057741) (lf 3178773)) (node (node (lf 3154452519) (lf 14631305306) (lf 3154452519) (lf 3154452519)) (lf 1630279) (lf 8265145767599913156766) (lf 3277117))))) (node (node (node (node (node (lf 548869) (lf 3490115) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 16913006716) (lf 6912598055) (lf 6912598055)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 9961593105864873607174) (lf 3457393) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 14027448519) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 1089642) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279021593) (lf 122060287959190) (lf 69827243532351)) (node (node (lf 14832378013) (lf 16643981329) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3211543))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 136353669906516) (lf 128105521160357) (lf 128105521160357)) (lf 12101532530700077006856) (lf 141302345474265)) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (lf 106114751766697) (lf 6510223437) (lf 17047609550)) (node (node (lf 101715094462613) (lf 12482723847) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 123709622493337) (lf 141304359002305)) (node (node (lf 10805829787) (lf 10201415704) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 139103053717709) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11678351531) (lf 15033221216) (lf 11678351531) (lf 11678351531)) (lf 12175328513094859710530) (lf 1612349146718330918)) (node (node (lf 84672462880915) (lf 3539327) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608782356) (lf 6107586627) (lf 206716307046456)) (node (node (lf 50031738724379) (lf 868359) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637226) (lf 50033349713947) (lf 3227907)) (node (node (lf 10625756950164884652048) (lf 139649252048936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 141300197728433) (lf 69825498701903) (lf 3162411))) (node (node (node (lf 1679505) (lf 3490145) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 14832738507) (lf 16712016041)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 4228177943) (lf 118761551593620) (lf 8523833451)) (node (node (lf 2214830107) (lf 1572881) (lf 2214830107) (lf 2214830107)) (lf 106115557187757) (lf 53332555817037) (lf 3195149)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 140202833862871) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (lf 98531217785703672605851654) (lf 1585320401457348688)) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 14966972619) (lf 8523735143)) (node (node (lf 963857191877664902) (lf 16912523388) (lf 963857191877664902) (lf 963857191877664902)) (lf 101716973658265) (lf 123709622509781) (lf 1720444884831944766)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 139103322218715) (lf 3408153))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 123159664394326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 123709085573321) (lf 909417)) (node (node (lf 119307817394325) (lf 13422362631) (lf 119307817394325) (lf 119307817394325)) (lf 33539064487963) (lf 136904298930377) (lf 141304224751841)) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (lf 1144019321196232862) (lf 9298167940976811344028) (lf 3522851))) (node (node (node (lf 7379382255801213173892) (lf 3490139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 139653010145376) (lf 3020251173) (lf 3020251173)) (lf 1679437) (lf 1908841)) (node (node (lf 46732801122323) (lf 1106053) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 51132995625029) (lf 141303956054201)) (node (node (lf 10404224882845128286226) (lf 16912449543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466155389082) (lf 104576584825608357357895706) (lf 3293443)) (node (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (lf 7121298999747529801888) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 990906280989769924) (lf 7449960523)) (node (node (lf 6641530511650192507012) (lf 13422862408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973103722518) (lf 52232641470535) (lf 8255266875)) (node (node (lf 2214830101) (lf 14227767313) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 68725718605909) (lf 3326221)) (node (node (lf 11611218085) (lf 12483117114) (lf 11611218085) (lf 11611218085)) (lf 11953832472922519257092) (lf 122610245099727) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 136352864600136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1646665) (lf 1585320401457250336)) (node (node (lf 1695903) (lf 3539315) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 16040845519) (lf 8523735087)) (node (node (lf 18143619768329) (lf 1105937) (lf 18143619768329) (lf 18143619768329)) (lf 136902151184553) (lf 123709622509769) (lf 141304358756543)) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (lf 8523341871) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 138552827412566) (lf 32438613270563) (lf 32438613270563)) (lf 8560262142083443769480) (lf 1908933)) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (lf 417827) (lf 1008921229322158224) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 14362001415) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665770) (lf 8265118743802991411352) (lf 1157564759124410592)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 141300197744829) (lf 1826911) (lf 3309861))) (node (node (node (lf 630801) (lf 3162463) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 17046683750) (lf 4094042157) (lf 4094042157)) (lf 5436448837) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 1187973) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 1531270608053633044) (lf 140754200232120)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 121510733373595) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 12080431156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933327044768) (lf 69825364418591) (lf 3244337))) (node (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (lf 3154468903) (lf 7449747535) (lf 1024107)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (lf 3825639449) (lf 1540282755446358086) (lf 141304224522429)) (node (node (lf 6241361941) (lf 14630469649) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 53332555767885) (lf 3260687)) (node (node (lf 1368103) (lf 13423345736) (lf 1368103) (lf 1368103)) (lf 14295834821) (lf 140202699612319) (lf 3440955)))) (node (node (node (node (lf 73733) (lf 3457353) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 119860995244116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12101424440460528091144) (lf 123710025212065)) (node (node (lf 139273) (lf 3424633) (lf 139273) (lf 139273)) (lf 3288703017) (lf 5436465225) (lf 69826438324303)) (node (node (lf 10330428900450345598996) (lf 11274616839) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1116998273120764072) (lf 119311441666201) (lf 1153061708313116862)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 139103322218709) (lf 3277083))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 14630600794) (lf 58827831894059) (lf 58827831894059)) (lf 58829979623499) (lf 15570862244)) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 5704933395) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 15033171975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124557991190806554) (lf 1794139) (lf 3162371)) (node (node (lf 53328528793629) (lf 11275124776) (lf 53328528793629) (lf 53328528793629)) (lf 141300197744817) (lf 53332690034719) (lf 3408169))) (node (node (node (lf 630813) (lf 3375457) (lf 630813) (lf 630813)) (node (lf 499757) (lf 138555109113976) (lf 499757) (lf 499757)) (lf 630853) (lf 8121032745)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (lf 4228325399) (lf 121510599237781) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 12080021521) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 120960977551514) (lf 3383707)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (lf 5570601027) (lf 123710025195727) (lf 3424565))) (node (node (node (lf 647175) (lf 3309933) (lf 647175) (lf 647175)) (lf 7449468967) (lf 7449731143) (lf 8389484589)) (node (node (lf 47830836387863) (lf 15033475168) (lf 47830836387863) (lf 47830836387863)) (lf 8120639513) (lf 12617996332616565440534) (lf 140754468700348)) (node (node (lf 12684861595) (lf 835601) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 68725987057693) (lf 3227925)) (node (node (lf 56628003282983) (lf 15033958496) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 9371954918371161129118) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 17047224446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883331) (lf 53332690051105)) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 14966989007) (lf 7449960551)) (node (node (lf 118207768879251) (lf 16643981317) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703145) (lf 118761685827734) (lf 69826438225983)) (node (node (lf 12684861589) (lf 16644186232) (lf 12684861589) (lf 12684861589)) (lf 9298023808193998979228) (lf 105181121517887267174711324) (lf 3227927))) (node (node (node (lf 1220741) (lf 3342667) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (lf 797232803100295312) (lf 6510223433) (lf 17047609518)) (node (node (lf 88520954929289) (lf 12483354682) (lf 88520954929289) (lf 88520954929289)) (lf 34638710399019) (lf 136903762026697) (lf 141304358969569)) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 139103053717661) (lf 3244321))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12483657899) (lf 15033253984) (lf 12483657899) (lf 12483657899)) (lf 120410416455883) (lf 1612345848116068390)) (node (node (lf 1220629) (lf 57349) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 6107586579) (lf 206716307046456)) (node (node (lf 32437673615379) (lf 1106026) (lf 32437673615379) (lf 32437673615379)) (lf 104466222637210) (lf 104576584825608357357961290) (lf 3252619)) (node (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (lf 141300197728417) (lf 69825498701855) (lf 3195179))) (node (node (node (lf 1286277) (lf 3514795) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 14027432133) (lf 15638012073)) (node (node (lf 117108525703317) (lf 1572869) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103820838) (lf 120960574849172) (lf 8523833435)) (node (node (lf 1946378261) (lf 1573009) (lf 1946378261) (lf 1946378261)) (lf 106115557187741) (lf 68725987057755) (lf 3244301)) (node (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692867) (lf 123710025162911) (lf 3408183)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 12986944728738600452128)) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 16040714443) (lf 7449927759)) (node (node (lf 963857191810515078) (lf 17046683653) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280873) (lf 119311441764553) (lf 1720444884026638398)) (node (node (lf 2214846491) (lf 17046839422) (lf 2214846491) (lf 2214846491)) (lf 8523341883) (lf 123709890977949) (lf 3424537))) (node (node (node (lf 73735) (lf 3227987) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 14362132566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 123709085556937) (lf 909393)) (node (node (lf 101715094446217) (lf 13422878792) (lf 101715094446217) (lf 101715094446217)) (lf 33539064422427) (lf 123709622395033) (lf 141304224751809)) (node (node (lf 12819095707) (lf 102265856147496) (lf 12819095707) (lf 12819095707)) (lf 106115691421881) (lf 9298167940976811278492) (lf 3178789))) (node (node (node (lf 7379454313395251101828) (lf 3178845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009387) (lf 868454) (lf 4094009387) (lf 4094009387)) (lf 5436448843) (lf 8121032807)) (node (node (lf 29139004497941) (lf 139269) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 51132995624981) (lf 136904835801273)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 104576584816600607743361050) (lf 3326211)) (node (node (lf 123708011454617) (lf 117659824472116) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595545776) (lf 69825364451407) (lf 3359023))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 1695823) (lf 7449960491)) (node (node (lf 7822122132367603810436) (lf 14227767301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149972701069334) (lf 52232641470487) (lf 8255135803)) (node (node (lf 4093911069) (lf 14228267092) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 51133398294557) (lf 3162383)) (node (node (lf 12148088997) (lf 136351925076026) (lf 12148088997) (lf 12148088997)) (lf 11953868503918561476612) (lf 140202699612375) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 138551887888456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 44535120453701) (lf 1585320401323032608)) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 1712209) (lf 69826438324327)) (node (node (lf 31338296188951) (lf 1187975) (lf 31338296188951) (lf 31338296188951)) (lf 136902151184537) (lf 136904298930391) (lf 140754603065566)) (node (node (lf 2080595991) (lf 12886147096) (lf 2080595991) (lf 2080595991)) (lf 8523341855) (lf 139103053766861) (lf 3162395))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 139652339056726) (lf 58826892337187) (lf 58826892337187)) (lf 8560262142083443753096) (lf 1908901)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 5839167571) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 14362402902) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665754) (lf 9150593986187843240088) (lf 1157564759124213952)) (node (node (lf 14966841503) (lf 117659019165736) (lf 14966841503) (lf 14966841503)) (lf 106115691389089) (lf 53332690034775) (lf 3162407))) (node (node (node (lf 237573) (lf 3277151) (lf 237573) (lf 237573)) (node (lf 401453) (lf 16643981418) (lf 401453) (lf 401453)) (lf 6241787981) (lf 66527500754985)) (node (node (lf 83417800140907063963435012) (lf 10200743941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 12544200348022960848916) (lf 136904768684216)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 122610245001371) (lf 3482023)) (node (node (lf 8265006124671624741008) (lf 12080463924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9445602263833815416992) (lf 105784551419033653416149022) (lf 3309873))) (node (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (lf 4228243499) (lf 5302214727) (lf 876621)) (node (node (lf 1677910035) (lf 14630469637) (lf 1677910035) (lf 1677910035)) (lf 8120639541) (lf 1540282755446358038) (lf 17181941980)) (node (node (lf 6241624093) (lf 14630920282) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 68725987057749) (lf 3293455)) (node (node (lf 2751782947) (lf 14228652116) (lf 2751782947) (lf 2751782947)) (lf 14295867589) (lf 140202699579599) (lf 3522875)))) (node (node (node (node (lf 172037) (lf 3490121) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 123159530176596) (lf 92919941079177) (lf 92919941079177)) (lf 99135754491495030974873608) (lf 141302345490649)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (lf 11215841098488869093392) (lf 6510223439) (lf 69826438324271)) (node (node (lf 10330428896601853558792) (lf 11275395112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1116998273120764056) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 123709890928797) (lf 3440927))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 136354072559706) (lf 58827831861283) (lf 58827831861283)) (lf 58829979639883) (lf 57731273252903)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 6107619411) (lf 25233924200)) (node (node (lf 7969822190145161560200) (lf 15033491552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 52233044189267) (lf 3187075)) (node (node (lf 53328528793625) (lf 11275157544) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744801) (lf 53332690001999) (lf 3424553))) (node (node (node (lf 9887797121271134814212) (lf 3408225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 139654620758136) (lf 11879686315) (lf 11879686315)) (lf 761933) (lf 7047028777)) (node (node (lf 99516339626131) (lf 12080021509) (lf 99516339626131) (lf 99516339626131)) (lf 3825524759) (lf 121510330671253) (lf 8389615723)) (node (node (lf 981871590655615122) (lf 12080783412) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658617006051033448476) (lf 122060489179290) (lf 3178761)) (node (node (lf 3422871587) (lf 12886425658) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 140202833862875) (lf 3473717))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 7449600047) (lf 7449862223) (lf 1024077)) (node (node (lf 5838675991) (lf 835589) (lf 5838675991) (lf 5838675991)) (lf 31339638497305) (lf 122610110881943) (lf 16980345020)) (node (node (lf 14832345243) (lf 1187942) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 68725718556749) (lf 3277077)) (node (node (lf 6912548903) (lf 1572966) (lf 6912548903) (lf 6912548903)) (lf 56629748359235) (lf 9371954918370892693662) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446388fb038a1e8c39f876f0f2e05341c7838b121e02142f2872b08de06e41ea82a301312dc628b8b5b8e661b425a4c8f31692241c0018117028203d45ad4b6f8a221b5a5b6c5110da92d4628b8b5095db008c00f8aec96cf14443684b5b96b6236c5b388fe96d71ca45b4c30b0da52d9e32980230042007c00e82190f761ef43ae87530fca21a441982e70d72191c26a83fb11de14442834b658a361b425b0c021003e0aac16382e716bb2a143ec4b5b91ce0c545b0890f16b60aac15988df0582238a5adcb5b11f6008c00f82e716ba1f943f485110eba1d544778831117e1364303870c96c3239c5b082ab0566237c4718b63873e2a0a5b0cb5b11f6008c00f82e716ba1f94288875d11de20c426c85610ac623dc2f7855a96b7145c5ae82ab16b52d7e3a9886a96bb008400f82e70fca1d743ec82c716b7237c5acc6650f952d26001811716912d5e2dd870c96ab16d42824b538a1a2d462f2850495d3195c5744b4996922d3e46d865d15d3008400e8ae904312d265a482ab0566237c5a6c8e3065e239a5a5c36f0df12d261738b4796261f92001c0ff00052d1639786f8967f16242ad4add8eb61f8a001c00311e62b7446d8b3f120e23fc32688e7062a1b5c28d865111d52d0e2f7871a96832cd44194b3f8c9e23fa59ec75d11721c2a59dc8df16730b1c59bc7db166b1d4c599c89b0d852cc61bd8072964322bc3ed82c6800723cc56e88db022e065c07a82e305ca000c483866516412cbe3ac8836965b1cbc36a4b219642239c18a86d316331ca43978b1896570b1c594c837164f219c3f04b2191ce0c5459088fe964b22bc4194b218046007436b86d30a2e146c39488fb11d6243c253868d084a1c2c3a388168f970c3c36b400391e6236c0fa80230042007c00e80030d6a1b1444d88a10ea61d5c3ed8833103a0b1c26a88df11de2c8433388eb084a129c3e588fa964307bc08888d11192006c4738307045a0134409c3f50c791f2e28685050bca176c48786e711ed000e08880028f730c1c0f782288f6f1c2c3a5c8990e8f22ec45c400391ce236c010801f0006238c362889b0ea61f6c16388df065f0c1c160c36300b1000e47388db0042007c00186c51132226c3ae87530fe21f6c19a82c7069e237c103c30700b307bc1684005894e1092001c8e711e6236c0fa88d11192016402b88cf0036001400188c704ea0cbc16088df060e1edc3a580850ede1dc43b9873f0e861d1c3d187c70f72204c0e28241040e07bc3e5822d009a1054343840b15cf1b1c567c64315ae22623e5c66711d6129c34386c70d66227444f88828e972b9c13a88e700b2015c4678003000221a445c87cb0d8e226c3a988ad11fe2b3c39f87a3038a2c843a54b238bde142a590c5b90e1a243c3928b208f9722e443488e70582237c13a805900ae233c001800111fe2b3c39f87a3038a1b1444d8753115a2c8c3a5c8f7029e1e743a587cb04821a6432183fb08f6142c38885ef121d2c8e56f8b2192162c7e2b386f2963b100c3214acf80b2015c00180010f2e1f140a78acf04812c6e40e888711411ede13a805900ae233c0018001118e0a7c3e8873f0ede1e5c3db87c5010a053c103824115ce2b3e34c88691116190c1fd840311d62bac56788ee9633243c36e890a962f1c2c58ac8b916271d74588c8990d852c3e58086d2961b0cd4585c75d0fe12c2639286f6960f0ab4582c021003e0b1a574cae90f812c0e1fa843696030c2c16388de95ff1a4c3854afd8842207e3ac881e95f7149c3684af98b3a1bda57bc40909ea11fc3214af5907e227c45f4af3912e204a578c4bf0b92102427a4aef87f6190a576c4b909a92bae287850695d31d5c45086c495cf1d7444c86c48583008400f82c10d8a2b0e56187da95cb0de41eb4ae392162b863928adf86f21be256ec1ff11fd2b6e43f87ca95b30ab41aa82c295af22ec4344ad58a621b52569c67f0d02017a568c37500e52b3e37584b90d752b3628885049597044c1744ac99046229c4034a7f89260a5404c4555948e1b7c52586e5149a155453f86f6958f1a1c5224aa589ee03fc4d04a9784860d2249fc3a7074a02622aaca470dbe292c3758a390b2e25ec47e859900e60dc449f8555068e056c00c45558aaa291c36f8a4b0dd628e42cb897b11fa166403983710dca293449f83a5154a2a5c1a5815b158b24fc47e8018958722bc44d4ac18206040453e4abf9342034c4e94abd8fd62aee443886e952f0d0c2af4555948e1b7c52586eb1472165c4bd88fd0b3201cc1b886e5149a155454b83469573031c2694ab7874e17e438f4ab5818e0b1a559c15b0ab52ac61ce8346955f03fc1744aad83fe0b9a555c4f709a62aa654f883a954f1c4c37c4aa58bea17cc04c4aa38ea61f6c1624aa1819a134a54fc75d10612a763ae883b09e92a6e32686d09533165c0394a97873e27f254ac7711527017c548c7430ec92a3e3438644951b1cf40094a8b8026017c39e88a70ec52a261738a8791322a1645d87e490571dbc453882a95070d8c1a34a81871e1c2a53fc72513f929f6101820514f7004c042874111521dc253cc74314ef1dc40424a758eaa22c2539c88b11762262538c64f0d8129be07484e494db27fc535c64f0d7d29a632789d494cb29945314a678c9e2882532ca6505f607bc4d84a6585e20b44531c2f71391) (q (ReplayFast.packedGroup 6 0x1f845ea86d3161e0c2c5f34bd590322f525f3c2ab11bd2ee63ee83370eaa1fd25cdcba111e603d45cd88e68c17182c54dca9b08492e6e5e188df05562c065cd87570fbe2c025a1cb4311ed2e6e368864d0a0e0fec011801d0f82207421088eb17722e6a5d0c8f301ea008c00f801d1742145c288851b11f623bc47588e70e5e2f9c4854ba197420e2447980f50046008400f801d11ce1ccc39788fb12161eec477857709b220cc41a88370ea61d543ac878d0f7a22c43f081230de606ec1a78bef0dae0f3432686650532087446d4bef8042007c18588df05c20b1a3ddc729121e2324566850709221044566850707f616d43dd88fe97db1a843844ba191e603d4011801f003a239c399872f0e5223ec485890f1742144428d88ef11d62f9e2bb84a709b220cc3a9881910be107430683fb0b6a142a5d0c023003e00745f388eb094e2e84477857709b220cc3a9881910be107430683fb0b6a14225d0c4a70046007456685070b6a0fec20e8ba1102d2f9e0118021003e2f9c477857709b220dc3ac87e10cc61b5c18588df17d70aac1634be7959a16d447f868d0e1a22fc3aa886d17cd2ed61b786fe8f87056c1a6475b8eb61f0a3ddc68d0e1222e445f875d0eaa1eec4368bb50c922e6c32986d7062a236a5f3caeb07f62ed432547bf913e1efa5e2c2cb000729d4379400181fe000c00f801d178a0004479800317ce2fa617882f911b6239c58c8b7297cf1adc35a8023003e0074091878d0ea61f6c41984d511de14444738b191601000607f800094eb29d43ee4be5973223ba5f1c5c10e192f8620e88ea97bf1c245eec74710b92f6e3a1878c97930a4404c4ba589b2129c41a8617153f1d5443042df8d261a5404242dd953e22e2000c8f30006065c00f801d11ce0b7c16e82e505c200045e48ba48f971e4c3ac87ca97b3171430a847588ea1c225ebc01901c603125e4c8e70046008400f801d02461e343c887530eae1f6c3e0881d161e19345cd821911d6236c21283150daa145c25388fa9737008400e864d0cd22e6a5e1c30b0da92eae33186d08003007c00e8001174b2f0c48347cb91461b0a3a1c8af0fb5000602b88cf003e007400088c70e661ca447d890f072a0e3c0a687990e861dc404285c5171222e43ae878b02450b7e001819701ea007c00e87cb17560b7c17181230f161e343c887930eba1d4c3ab875911721f6c40e88a31792243c5d28023003a2ee44758b0f0c9a2f5421088fb07f6179428b8508961f008400f8b0e97ab008c00e864d00092f265e48ba497a719543624bd195da2f3e47b8bcd8bb614125e4cbb9179223aa580c021003e2c0436a4bc9804600745e4870d11f616d428b8b710a1219341fd84209773146c5dc4bab8f96000c0a080f517560bc417c82fd11b62dcc4834bab803e0074091878b0eba1f9417382ab0566237c4718bab16c6243a5e5c3790e012f1e54287ba8f97000c0cb801f003a1f2c16f81230f161e4c3ae87591172228c5e388fb1792243c3948ba49793015c4678001118e1c3438585c50b7609f45d44bc78e662e925dac8ff03fe236c5da83150dad1f2e00180f5003e00743e5890f0e522f1648382fd17871b0c0918bc191462bf643387928f97008c00f8bab05f20bd417e88db11be241c399872f11f6242c3e588ef0aee136441888330eba1d4c45c885f0e161abc30b47cb804600742888acd0f96141c2da864d0cd20fec38688eb15fa230a5d5c023003e0074091878b0f1a1e4c3ae87530eb21f9445c883311462eaa5dfca710d1a1eda5dec6970c952eee1f884e097732ed43684bb78eaa22723cbc8a70f2d2ed647f866903fe236a5d9c6690f952ec60db83aa975f15845d6c34f0df52eae38682e70d8616d435c890709aa2b344774ba9810a053c3b88ba791521e625d2c6c3120d000e07f8002974713d423e870897431d7445c870c973f085446d4b9d86de0d1a5cdc21911b52e66011801f17212e5e4508b95957619125c9c3f700e52e4625b84d4971f13544774b818fbe08645b0c7570f812a9e39186f683731aec3ec88bb1115000e0a080f511e606e4001838911ce2a9c5c74003837223cc0018117028203d44738b6117022e3e4878b8d8dca240a5c0c39f11c61bb44814b61954e243c37488e315062d8446f4aa7970223dc37786e111c6242c1b487250e362a9c38c4b8586d21be25a4c7250df106e65a488f30372000c08b819701ea0b845c288fe971715dc26c4b898d261c225c2c8e70712050402b88cf0042007c00088c7170a243c1c7839511c605343cb87990e7e1d0c3d18771038a021435085c51506237c16387d90eba22e43844b858042007c00e8729170223dc5c188db170a237c16387db0ea61ef43298218970b1ca4010801d06161b543298511043223bc3e18aed0eb620e25c1c31516e719943694b4f8f3222a43c241b9969223cc0018117120e065c07a82e103722d3a59dc5b50e1106e64838021003e2cec48388e7071206ec0a0830703722e0c1c48141170223dc5c2830716ea0f441bc8b72970f169437b4b83921e0e3c5c14b8586522e0e54188e2970317bc2ad855f0a161194245844896ff0c1c0dd8b7507a20de4485864f0ace2df63628b7b8de62de644d8b77915e22b25bac72516e71b0c485889b0ace1d4c45686f28373239c1c481bb028223444648057119e) (ReplayFast.packedGroup 6 0x141428a8410847308e411f854b0a8e05140a58441087a2a2a411c8a710452e1e37c8b871661303636e86f311561d7445c8a8096630df45984c099812168437b4c0b839a168c3164c098dee1be42d18b30980f1c5c38d83a314fd301623583f89807029c055897312f6145c3184c01980226cc32889bc9803197c3298a1097ff23b432c890097fb1bdc37c837b15312fee17f804102452fe651b851114512fde2dd8a3e97eb157c2ac850b018616640ae4a998b322a625f9c1cf02792fc61bc82d28f7b1ef43ed4bef8042007c5f54be9852608ba5eac8bf179f2edc35f4bcb910e20725bfc7b70d7d2dd63ac8b9895c70e3c5f14819964a226a3acc8370d821d6445147bb8002235c48387bb05e22b8c3698b7f0da91eee3dd89070002235c571881916fe2dd436a4b8f86221b5240cc6b70d6a008c010801f1632237c16387e10eb21b4441b881896330c443694ae38f762c6448348198a562e3a3ddc9070f7620645714ba5964a1362571c00111ae2b8c5f38b7f8c9a008c00e852b0a6614c428f88ef11d623ec4798bef17312b8e17886d290331eec483881915c60bcc5f84ae385e2000446b88e70e661cbc39488fb1216243c5bf88f30b822b8c36b4b7f85e22dfa5c6c74711552dfe00088d715d3147c36b4819920e1eec17888df1032239c39988fb0d920bc400088d701ea2344464801b15d1206600088d70dae14c428f88fb11e6239c39787291216243c2e08ae28f77241c3dd881896430d3c37c48198002235c40c88f316ea008c00e86d30c9a1b542998531164223ac5f788fa964314ac5f248198002235c28f8b7f0da91eee4838819171a2dfc3dd88df0002235c473872f0e52242c48785c115c61b5c3318b2111d52e7e3ae88b917c51ef645787bc9033241c3dd88df0002235c07a88f30a3e2dfc40c4b8d91f61ccc4734b218042007c1558b2117a920660118021003e007428386d707f6193433188eb084220643a987db17d52dfe00088d716eb0c5c4734b4d8b822f8c59ccaf509e9231e44f883e8f771eec4738b391786000446b83110da614ac299853111de23ac46388fa968722ec41d4b3991ce1eec00088d7062203d446888c900361ccc397872911f6242c48785c115c61b5c574c6650cc623ac027813d027606ec0748ba511dd2b8e295853311de23ac5cc8577094e20d4467ca9f0c19231e5cc88330ea62f523ddc8f30002235c188851f0daa1b5c07a88e70e661cbc47d890b0f7623bc5c588330cc61d4c5ea88ea800303fc00047ff8eea21fc3ff47f186fe1be23e0c64f022f10143214001822e241c17e8001022e241c3e086c28f97163437e47c191ce1adc010801f11361d4c3ed82c711be2e3448788ff15d2236c18381ef17a2238c3718ae28eaf0dbc23ac5930dfd00060008117120e0c0c16fc021003e0aac59c405788e611d2000c0f5022e241c46f88c70002015c48782fd11e6007c00e87cb024606ec16f88fb0d862d4c47785e50046007c00e889b11421d4c3ab8833103a2dd45e542df803a007c17e88f311ce1f2c09181bb0d8622643ae87f111fe2ba45a688db07120c1c1e8834f16fe2d0a02bc8df118e007400f8117120e0bf447980f501f6239c3e581230376015c46786c31132226c450875d0ea61d5c45c88330f8220745cf870b0e1a2f3c0e287a30e7e1dbc16f4b9f804200741c482e5071e238c1b183d307a20a641838b9e97c316743804855914e21525bac51509b223ac2b0850b0c5e0fec24b841c918f045c48388f301ea239c463890b0e4a1cc448788fb05fa1b0c00f801d1132226c45088a30eba1d4c3ab8759117220cc40e879302462f3c384868d11fd231e4738117120e0bf446f80f511a2232400f801d0d86226c45088a30ea61d5c3ac8833103a1e4c09181bb118e243c39588fb171623bc00288eb0a1e2bac20785050e2a17bc2fc88ff11ee02645748b7511b60d3c18382a307990016011801d0cb600125c5c023003e2e2a5a6c2fd15d2236c18381ef169a2f444718337069e0b425e8c36305a12d3617e8ae911b60acc5a64ae983fe2ba2463c01d003e045c48382fd0d86228c3ac8793024622843ab881d11321d7445c80fb01ea015c4678023118e2f4447d81c50f461cfc3b782df0e161c241ca808516aa11ec239851517c10b7e46788c705bd2f4638181170de2180c39a4bcf8046007c00e85b50c12181c26c88ef0a0a142c28783fb17c1216e42d8751810a1d443bc4bcb96a62f44477411781fe045a5d0c355066d2e6e2538614961f21a445d8816960312fc2db854a822f03d4479811717d22c0447d851716a2243c3738bce96032c6458085110a362c3a580cb190d6e2c044734b199632239a08bc8f301ea2e6c08b8ba105e21b4c5e588df05fe2fc633288da97970bc4369864d11ce2f9c28d88eb0a2223bc28b88fb0046007c00e8bcb09b22fbe4198753103200125e5c5610aee2f2c4854be785e21b525d0cba10a2e144428d88fb11de23ac4738ba58046007c397890b0aee2e925d0c023003e239c399872f11f6242c5d088ef0aee1364419875310be2d543084ba185e2008c00e8acd0a0e16d436b83fb0c9a2e8447584a70842185454f881a974319a417c88da973723cc5d08b9b0a2e144428d88fb161f23bc47588e7161e008c00f84d90ac215dc37b890a961f20cc41b87530eb2))) (q (ReplayFast.packedGroup 6 0x4ac04580870b2616742fe416180c201942f285ef0b5e25ec09585b50ac202a40538b13130e32d44b581610642255c17e89670e4a0f5c1ea834f06f20e244af86c30556226444d889d0eba1d4c3aa87e50fb621843088acb05890c86095850f0156029c052813d027e140426f842e82c304ac2b085b50bca25ec03080650bde16bc5898987196a25ac0b08320997b1a1c3214321825602ac052850f16050c76357860c82c30bc42f2897b0ac204ac03080650bde16bc58989870b6a1934360889d0eaa2184653896b0a1e15842da85e512f604ac03080650bde16bc589898705e21934360889d0eaa2184653896b063a32f4280866702c20c8265ec0ab014a32f218ec5610b6a17944bd812b00c201942f785af1626261c178864d0d8222743aa8861194e25ac05580a5063a32f61fa842e863b261c178864d0d82226c3a987db11321d743f280a9014e0294280813712fe031c074895f05560b141a7866712b60c740ff872507a60e241734b138e4214443688b130cca256a589c7210a221b4432686d505e217944bd806111aa25fc3318b1312d6257c2538967062e255c0ff82ab008233043ae881719793306434897e997f0e2438c4cbd884a108c1f283fb09ca141c05f80ec9623217c43087530eaa1f6c40d82c7084a031c58848698fca21a41738645071232ee342871897af038c16b416180c201942f285ef0b5e04ac2f7808700c22f5c0b0836f19761c5437c4bd7922e23545eb4cbb8112018c65cc245068932be15884c70d750c7618e80e906452c461f284e482570194030812b162217942f785aa98ab02a4053870f0e120e243748c54966b147c5c74b11962204ac4bd8b350ac232ba635c6e518d532be4c785b5195e32de3728982995f32bc4bf4cb58cb6329c54f86be995f1a3438488b90eba217444c8ca712d632bc53589871967198c658c51b0dad32be346870911721d7442e8ca712d60bc4346870911721d7444c8a71130e198c28d86d1195b1cbc4b34cab81a60b1a654c1ff0c89329e253860c9623263c095896f0ac2186430d85db12ee2c444c386d50da225fc5898ca712bd2d7e0ff86bb0c8a2d7c4464ca78c9a19944ad868d097207fc4b3831712ae034c26988310eba21a43224ca585ce328e45f87e9913e1fa2650c8bf193f227c4364b139786259a588c98f1622257c17b82ab0256176c4bb8b1312dd327617b86c29937034c5a0cb4109a532660698c130d892c4e25c8b130dce222e44586ba962304ac2ed89770c362cd44c786e7192e16d405480a716221d7445c870d12ce0e241bc83d2992f02a405382f115ca259a647cb9d12c52cd6095806500c216cc2ed85b08257022c043812b191e17fa095c06500c204ac2d985df0b612aae1a3836912cd04ce42188670fd904ae043808b191e17ec2a9896f12e62aac25b80a9014e245c46a89670e4a25fc00c8983192e261c29b812b07aa0f5c1cf837912c6257c61e82f7166a2232095c1330256031264bc97312de12dc043891700c2235464b83170616043407980c4992f1c9405480a707aa0f5c3698389073e0de4332896312be256c0ff82f3055a30f4173888d115e1f9a64ac83d115e2232649c1ff12b5323e30c8aaa990331a44ab4c7b85fa1b0a555c96f12e6323c4c38aab096e16d42b089671902255c17e86c318f62262640c4b70156029c052813d026e0c4c17880c712b6318c41888330eba1d4c41d889b09ea1b141fd864d0cc2320254fca9f1139323e045808700ca0184647861b0bfe1c842d94c8f991e1b52648c34f0de5323e4b9896f0b6a15846488c8f12ad32466488c4f12bd32461858966991b20ec3ae885d0c21322e59082c4989f12dc63f4aab81ea25bc4b984b70b6a158405380a5191a257c555898709ee322c41d80c701a61d744ab8899189e04fa555c96f0ac216d4646895f01ea25cc25b8c9112ae034c5554c91814e02940438917021e02fc09f8c8f862e259a646c0a7014a021c48b8c8d191e261c0868311027d323e07a8973096e02ac05380a5010e245c27b883b0eba20c444c84d107ca043409f82f1061a1b144ad864d0cc210dc4b54c8d81ea25cc0638c8b896e2aaa644cb431131321e1ea8966990b12dc6344c8385560b12640c43512d531fe0698c6318fb20c463dc0ff0eba20ec27b4c6d98da0b1263cc36f075131de2b0862e98eb12dc2684c73894e31c62db860c98df2d741744c6d96861f62635c6890e1131a607f84f698cf0d3c37f4c65861e1b4a631c4b709a529ce35d8a730d893186032806109ba16aa62fc4490abd317634b864298b717043844c5985660ba262bc4050c8d31561e9836912c5314e32686be98a31a5c3224c4f85e21b0a626c6850c89312e260873e989319d44c54c4781fe047a622c5610dfd310e25d84bd151531063628a87950e0ba261fc7e511761e2a61ec6ed05661aea61dc7210ded30e62c986f6986f22a43a04a95952a021261ac0ff09f130ce07f82ea98632c3c20d4c2f85560ba2616c67308a6110a615c86918531d7444c86be984f033c1624b9181a62e42612c76300bd2a362da85bb1519308e5bc86c29843146c299897312ae307e25b8c1d81a6134a53cca790ec9306e18186c2951b15644bb473f8e7e2a3260cc389069e0f4a60bc40509e9305635f80d31827228c59784d29823034c1624c0f8a16) (q (ReplayFast.packedGroup 6 0x31e2358cc7919be1ac463c86f512ee15844328c0312f521964c786e7130e180c2dd88650e7131e6358898719aa04544bb812b0156029c03080650ac218c44bd85ab18f22c0c4b58717131e16ec65a4b03815602945814c798c9a25fc05580a70c6225ec38b898f10db1a3405580a50dce16ec38488bf1172227c45d886d10ba329c4b583f515de10ba358ccd5022a25dc09580ab014e260c37586b112fe1a1c63c897b195a1c5c4bf898f0b761c2445f889f10da321a64bc8c10d66324e443888498f31cb431846b1930604544bb812b00c201942b086d10e421cb44c7897b0b5616ec35883f5122e022c4bf84110a0631ac63c89728d631b44396897b0156029446a8917011610dc4b584e50822006428180dd12e61ac44ab4c8f8ca2045a643c64d0cca324c3224c79917e0f941fa889f12d6206c3288c0f880a129c20d4c038e62259a5bcc65b164f1afc355c81909a10eb62028ca70667316427a411592ee04ac0308065022a180c312833312e6300c28685150a32261c4b785b1075a18942b0850d12de04ac25c86ab0e3614544b5865b0a32255c17e850d12de2de464c895e906f20dc59382c496f31be4044808706f231e2355c08901161aaa1d6c98712d6196c095871712ae12e44c3856105fa1b1444d88af111a32644af898f0dce04ac46a891701161aec607801901860eb45bc4c8191361b12630c68d080a2ce43844ae582660ba2199c333130e019403081150a4616c4298895712de25dc25f86250ac22b944c785cb18fe257c567896696f30acc6474ae5822a0ccc4c3853112ae019403085230b6225bc312812b0ac21c6c1c48967159e257c419c2f510652b3e05480a706162b92419c0ff01a60aac63182e9150a20c2199c1150c4a04ac03080650ac20ccc567896f0b6225dc2e5898f0b9a172425f8c610d86226c4508899115e221c45d883310de1f9441d8c6309a225fc630864f16f20e2438e8685190213cc17286489903244c04d88d109f21014203896b0a5e255c0658a7d0c892de6489809b11a22de427c82ed05d2101c15b8a7c96f3244c04d88d109e603fc4ab852f12d60f9c56086468ee71dcc0424acf822a16746654aab880a13e241fc40518691e6656786be88332de435f4333822a25dc25f8913013623442b08aab131e1b9c20c86c31136227444c88af113e22ec41988ad1092223445f883b0a961c2438684f509ee09fc23e819d016e02143b888a90f321d94199896f0b3a262c379816915a50cce6318167029a0ccc35d44199556263c08a862512ee1584640859d12de0bf44ab852f12d60bc437384bf0152029c20c889f117e321c3864419906a20fc44e84d109ea106435f4c8185e204543128561198a262a555c11500c201945558c810b62149417e895699031894630c2f7192e257a555c11512ee12fc312812b014e02942b086c31136226445788bb106620ec27b80f5155616744b78c63018e318409a871b0df20ebc4b34c61913222ec41d8c80955725dc25f8899117620ec08a806100ca16c42928c80822b25dc05380a500c201942b0897b0b5616bc6308aab022a04d428985290a560bc44b9896b130e16dc664c65b19d6329a08ac97b155615844ab8115130e149c288896b0d6225ca40ec6cf07a91ac62db84bf19a10586430889f107e31a208ac6b1131e255c4bd812b0152029c2b081151836257c4b3872505fa0de436383d70cba0c1c4ad41159142227444c8ce9110e227c45d8973103a21843f2850f12d6142c664865b094e0fec66f861708461c6c08a838912ce0e7c0b04ce9913222ec41d8c41897e16dc63446b189b625ec2b086b10a1e25ac2dd856119691ac64bd85bb0d7a255c4b98539097e310444f8861117e1ac2620c0ab014a20fc44e84f507f6314c21846b18dce2f8c2dd870904fe12fc489809b0c2218340df8057010a1dc445488250d62226c44c88af1176212441d854709ea113c1ef8c6b08891ac6306870905fa1ac43634aab81ea31044c78aab0dce16ec489809b0ac204442898973097e13dc41e883b108622bc45d886710922174461854b0c2218345f1870902ca063c02b827f19b702143ba887f0f52070a555cc41131e1b9c2dd8087122e04344c785610a1e14444b5898715561bd44b388658152029c32d8ca710c2219444f8867113a230c363870d05e20e241e64aab930e263c07a8087122e042c66480c3075a2aac4b1838f05661c3465182e8875b022404383ab170a0eb2620c12b0ac2336c4b18ce90a1e14444b589871992196c07a89670e4a1c6c1598389188133ae54f86c699d325cc2db84bf01ea021c48b810d0a5213dc467896a99cf21746534c878712321a672c86710c9336e66d839f12cd338e217896a99c3226c5384cdf8e4a259a66ec0f505d1336e0958cd999aa1c7a66bc15b18bd335604580890d51334e35a84f699a331a4467c4a7119e20fa095c12b1995333e37183550de531665a1885c82c331644b1412b82c204ac04580870b2616742fd4cc5998a259a3aac68d064307fc38488bf0eaa21b4322416182c20c846654ccd917222ec4404ccb8eba262a664c0a7014a0bc417b82fd12be255c2898cc781d204fa662c6dd0152029c1ea83d707120d3c3868cc3971a1bca660c65b0d812c4e346864f15972f54384475d8cea260a3a9cc6b130514065bb885e8643) (ReplayFast.packedGroup 6 0x1a546854d0d944a343435f889b113222bc45d87db0fca0b0c69281e303ea08c417580491a7b03fc4cd4d3b95ea31a269cc03f0092266c07f82fd024133b649988f11a720f1467680189a73049c49984eb1a7234aa68ac0bf1a2934e61b483cd19da069c0874d1f84c20d12658ca25143e17045f4ccd30d7d049e0938a20956b07d417541279436082c499896d11de24c44b788f1024e199c1608cb1139a289415582f7156a2fa451486c11136228445788870fb6221469883cf07a20a64152868d0d66125c68f899b1a661be45134d3385ee1b04450888710de1a3469b889d113e22fc442889b115e1f6c15586dd0e160e5c1ca8d329a6f080c3224d1f8cce147402481cb1a3e10da698c96f11e20d3c1b38365058601cc0f18cf187e618f25f4c7190e3634c42fb8049127e0a8c5f44ab58cce32c451282c1139a0bdc20a896f11e21b04450889d110e227c44288bf156a0a6415283c51a5a28a434686b308b233c4415ca2912da24c451387350dba180c384870b00ae12a40d0839510552ad633382c1139a0aac6588a2505ee1b0444d88af0fb634dc44e889f117e34e4658896f1a760da43988ab49a7728a43468a270e6a1b7438485b50a2a141269cc99b0cce32c451282c1139a0bdc360889911761f94450888710de226c45787db05560c944b6893112de1c0c3958ab51a4a07d417582e701f619143ffc68f0d2202143ff83989a6f1474024813b027a031c1e582c703c608c269acb85144d06960d283469a631c6438d84950bf2179449f82a3079e0f541b381d29a4f1a5c384482b90560212678c731143e1bfc54c8a1d159716ec5654ab5868e06941e641279436082c499896d11de24c447880f50cce0b044e682ab024e28a46588a25156a0bdc360889b1142227444c88af110e227c45d87db110a22fc3f282e905d60e5c1ca81f5040633c44cd8d27144e34c414c8d338dba1a34359868100ae02143b888a90f631d943d88ad303d2033c1634d31879e08a4697c34f03c60b0a55ac6671962289416089cd055603d455a899b05ea1b0444d8899115e22ec3ed87e505d607d4692893319da042c0d68346956b0b044e686670a3a012436b8a2505ee1b04155889b113222bc45d87db0fca0bac0fa822f045a0f2c0f18ab5027d049e333893312de34b438c871b0bf217942fb893f05460a4c1e783d5045e0d9c09381d29a5b1c94695cd1b144d34961a783c51a4934a614c81f5045d349e1b483d119da069c0854d258586078c1144d238b6a140a690c5ef0e3d06960d2817903a5347e1f980729a3b01240e7852f0279346e33a8a229a3319a46584d178cd21b5a68ac36306ce03c2689c7190e3612540da80989a2312fc50e4d0f892e10d2669c899117620ec44e889f117e334c3844d0d85e20bdc4e683630799342e0428c210ebd203e453880e9a130acc1c783369a0f195420286bf191213ea67dc8b110c215f467d86f29a030e5c2ea870c99970a3c12245a795860b0a2d1c5a70b4a01ca112c5a10b4601ca111c225044610da1c1c06f00e20e0a64cc88d0d752f2601d8bc8992b009c01584e498ab1444271493f813224fc2fc871a987b252c04c4c29987a32546344c21914e1dba567ca3f0a4e28324b1c6bb192a13d248bc0270056139a45cc71f0e2e0e7c39d4865985220ea41ac2ad058520ce66284f4866720cc03081151996164c4b784b70b1a25ec4bf84eb0156029448b808b0ac232644b58405106a263c43285c1066520d6665812b0112022c3548d049067018408a8ccb0b2625bc4bf812b0ac220d4390871b1a020e244b38acf073e257c4b182ad1066255c299831712d61b4c20286510cca256c0ff82f30c922af41734835999632b44bf898f0d1a0454665858d12f601842e085610b2625bc4b38acf18aa257c45f88b9113e22ec41a885d184221944b54d058e421c5a62dc6dd18b5338e05580a507f610146714d0383fe1922680c6850d1a1c5c4c74cff90de221c4208c349933198c64c4cef913e20d2432c98f0b82329a031c4f3084501864b9812b00c6261c08a886500c2142c28f8087122e022c0328cee90cb25cc031898700c2146c48b808b08211e3e44f878e80c304ac08a897300c6261c030850510ca259a679ccf31181219604389170116019439786d5062e33ba030c86500c6261c4b9806100ca144428b85b290db1ca436a486580c6261c095897310ca140c48b808b10da1042432c12b00c6261c05580a700c2019443285b299fb1ae4269481b913e206a67dc16f0c2133e634b8ca899ef1fa41744cf590061fba677c10b196f030c62f4063822a332c0958089010e022c032806319be227444f88bf196e260c677898f19d6335c1d487250d521c5a677ccef19b31b943854cb79996337c44e889f117e018c0958cb719b2263a65bccef196e1c2a66fca6b12fd018e04480630712337c4c7838f12c6259c1b48cb899bf0e240958cdf0e3533ce443886f0c8533c6083801899df1a244c14ced81860d1a675c8d5122e0062674ccdf0e2d2b2e3738aca99bb1014668c4f50c86331655d88409933104c21a4c878e961c2263cccdd0a092c0e6508708822b0454665486590ca18c2436c663160521963998966822b31e460181148d631d2c36041158d6225ac432898f022a25dc03080650ac225ec2d58b030c9a21b44bf486599be)))) (q (q (ReplayFast.packedGroup 6 0x218435986150d0a16d438e4c37884610941ec83ee96bb15f453cc35d0de524fe13f827d05cd22361cb88698b8e1c323f7ca7915a51dbe4348399144a049c50487ef0626266c18389cd1836227444f88bf1142221c442889b115e1f6c15583c105e2082c4b688ef126222343988a270dba342c3b1c70b072a0e5c34080cf15a61d8c3b288a711521dbc3e98085053e127435940cf819e0d74162488d8e06289460d889d113e22fc43088a1110e22144b688ef1262287c39a84a71a161acc12b86ff0ac2329c30b81950b8a07045118cd90cee0e5454a48699a5a28a2415c35d0de61ff60ba82c48fdf34b45148399144a049c5048d1b144e0da43988a1f094e1afc450889d110e227c44288611a161acc14c83cd0376311430b476b80be21643b547b18b9612fc27a47938de60b0c162868102ea2b4c3b38a21112e34dc3d981e88ef3159c50e474185822732320c885110e218a255c2ab01fe0bd4175813309f50e6618a8b73063b1cbc69541a58cca1b5a093c127062a2894189899b060e2734155831d0416105417883991452069407f86c5113222ec3f282e9126223bc4b688a310ce1e4c1ca83970956342c5f444ab8b82174c04287750ede21fc45387a90ebe011c08f8121019e07120d2ca21143612ac1058415024e0bc418a8a250626266c18389cd063a0e6451482ab0d82226c450889d115e221c44f87db10de22fc3a081a50a2a190432147418cce34c20d2c99b073228a450f8acb143a25b4477893112de23c45fe8a271a660a640d2473d8cea289a320c3fb0c82348c38446418dca288a255c20b082a049c1788315144a0c4c4cd8307139a0c745488399855632ec1cc80ff0d8a228444c88a3110e22ec433886f0fca20ec3c982eb09560ba229bcc37002506960d283d2895703fc4b688ef12621c6c2da8c6909f613042618a211a6e10240098a7d0e7a064c45381210ebe011a1ccc2ab197624cc4b688ef126225bc50d871b0bca17dc2f78a1f127e2874511826d0d8a1bac510889b114222644578887117621a4446888510de080c35d8caf0c86131400987450e82225c45487d51022102c24f86b304ae0a7a18ec127060e27341558315144a0c4c4cd82f1082a082c4b689310d82228444e8899110e227c45d8885117e1f9441d831d01fe0bac174827b073228a41cb84ab19a632c42e98731010a289c3b788a70d0219fc3e8882b053e1aca1ccc12705e20c545128307139a0aac360889911761f94189899b063a03fc17482eb09d620ec19287250e56289c50f85370c82288415586c1113222ec3f280ff05d20bac13d86671076227444f88611142221c437889b115e1f6c105896d11de24c469b864307f6101c204839918d2130c53e81930fde343c30a43998e0625b447785c307321ff445487b08c831c0c4b689310c82288218ec127062a2894189899b060e273417886c1113a227c4308a1b063a082c5108d2d14522894360889d113e22fc450888710de226c457888d055610544b6893116ba1cc450f8645040a288c3728c6b0d76171c2e28643010a0f843bc840b100220525aeca29144a1b04450888710de34dc44e889f117e226c45787db055625b44778931144e1b74699870b04e21a043d8829f11521f4a3d8c6810f610c7618e8a919a1628a218ec6850e4a1cac38f8a27143e16d42f78a1d0ace0c72405c29f00be2a443e944ab8e0e33b427d4221912e202a10fc27104de0b9a093cb5d054a0b044e684ab13360bd4333821f024e25bc4788b73144a32e411087ef03760f441b38cf100e532e6255899b024e087c5b98a250582273417a86c501fe0aac44d88af0fb6199c44c88bb0fca0bac0fa822d03c60b0c1a78b5d054a0a8c65c4b5d85822734255899b05ea049c07f8667043e0f3c1ea834f03762d743f78b7314491fbe3628bc11a7112ae478821f1a2a287c02482c1139a0aac3338127126625bc5b98a2505ee1b1444d889d113222bc44f88bb0fb622fc41d8d1d05460a946868d250396071c039809907e612ac21883fb0926288438c8a290d1a17043f74d2587a234941a780c7058934761e78d2f0461202645488089a2b012468a8d1c9a27289c1b482250df9343610f86d90092049c499896f11e203d46898a291a1a345629781cf027e34541e846d98cd214cc36c4d3f818205ec0784d25809204d210fc21f05460a941e28cb88c831ffc32081a109f534366858cb08fdf1c2435a84f48fc70124299813c843f049c4b788f10cce0b044e682ab0fde0d3c1b48367078e0d94513807307e6343433387290e661b5c5148a1f0a66266c07f82f516ba1f8c10f863c8fc71704155822903c60b0c3f187db100622bc42288c50fce13ec62d82eb19db19045104b5d855608c411781e303ea0b0c5ae82ea8fdf0b044e682ab0cce33b4093896d11de25bc47883cd03761fbc51282f70d7e226c44e8899114622bc44f88bb10ce1f6c43087e50f2634e4118822f03c607b40fa82c3058e0bac0b980ff0202266c06c8d1d03961df450f8073112e11343b3805f06b6289c3928a290dfe17042b086108fdf0aac3338415041625b447789310e521cbc39986d71452289c50f8533133603fc17a87ef05d607d4117803f02421e4c43388c318b6342e3468a208fdf03fc2e086dd0fca1fbc45d880310ba1e2c46286150242316c680849f008e) (q (ReplayFast.packedGroup 6 0x34365268567148533b60d581d2958f1b8c36f89ec92a700f401c8506929f06d4086494b890e12d24a3c4910825250e37086df147924ee5238567147924de4ef8933871e1c32497c9ab149a271450c892b894e01042114927812617fa491c029004e0b5248fc6e30dba27ca48dc6b50d6e13dc09982ea922b06d4087490d958e291a027c0a5009d233607f899e919328ac2b38a2c917713940c484e0915f1b8437189e6915320bc2b38ac489e30c7432384f105d5229e32e86c0913f149c44bc6630dad22563988c08803323d400c489391e2224a448c8e91121223e486888e9117242444548879222221a43fc90510fd219e476886690b3238442c484d91b22132424c9011091211e46e884690872394421482f91f220ba04cc8d5013120a64698828806f009401b402d919600b2400c01b100122161418884809f0094027404b804a012a026c0250099011604e8044808702740214047813a011a022c02f0089010e0178042808f00bc0234099919a026200bc0170131006649b8018912724cc00c489192560062447c94f0031222e4a58018910f254c00c487f928e0062433c92f003121664918018909b246c00c484992860062423c91f0031210e4938018905f24ec00c4829922a0062047c08f003102360468018807b00f400c403b8076006201bc037003100b601680189003232400c40918122006201cc0390031017e400805e80272004009478190021e02042c85901091d3642c874c8ed321fc3b4474f90fe1d3a3a4c87f0e91132644b84c88e8b225c3a247b3912e1eca3c3c8970f0d1df644b877c8ec3225c3b04825915220923e3c8a90f8d1f1645387c48f07229c3c1479f913e1e7a402c8af10911fce45787f2900722ec445428191760a023fbc8bb108d1dd640187748f9f200c3fb479590061e521f1c86707c5068e43381a28f5b219c42647ab90ce210a240c8870901078644381e08d77225435d47a191261aea3cfc88f0d751dde44886ba899320bc2644481905212021f1c80507c50a063e7828083c31eac0f047758f5a07820d1c7a103451db63cf81a2810b1ddc04247698eea021202fc76d00bd1d9e3b3805e8e9f1da402f40138e9e004a3a6c74d00251d263a480128e8b1d1400942398dda08e23ffc68d0ffd2b060188ac094fb00cc53e4cbb8d862922603c03d180d2b8e3748ae2995f1a1c3e046d986321b623f1c3190fc5302e3988c0a85bf0bdc16f4105806204120e1c09f0385071604f81c481b3007c06c4c998dd22a0214fc0a1053d07a601081e8881700d4205440d806a10321f6c02307d90fbe01183ee8953028c2544045803a0112021c01d0085011e00e804681af007c06b4c218dba1c2a602c72f17092b4e1858bd0910b02a44424ab58056301225ac0ab0969104e01e8412882300f4208404f806e013a259c0ab096512c605584b081db009c07640ef804e03ba078c02701e10a9e05482a683a3029c0e841d7814e075a025c0370095013601b804c83a7029c0e94a7f807a29fa085c0390215043601c810c821f00e408743f980560fe2079c02701e50aa605482a883ab029c0ea4209807608220f9c02903e522b60138d3e913b118c224488584be0aa21c3c18b0b6601c41c34879809204f243ac6650db521be083853a8e833334385431d915e3262093c31d144a049c1cf8a2907121d0218ecb83024e0e7c5148389063a28943a0c7411442299c34686c1113a227c45f8cd9144520ee17a8aae9057221c43c47e5976e1b0a3eec049027d1f6e0f682308ecb2c5462d41278eca049c5338b8314491e4e44c874718d51d0617882f70e811dc644f87dc8edf172c50e4765863a289453381268ec722bc43a43998dba2d7434e80850ee222a43b2867d0cf6017a160c4bf1435049e1cc8a25024e2824160831313360c1c4e682f110761dbc105896d11de24c46578d351836227444f88bf1142221c442889b115e1f6c15586dd0ec50b063f28a1f0732289441d876f024e28244b688ef126225bc47882c1139a0bdc360889b114222744578887113e22b43ed8885117e32bc3c98299054a1acc24e8d1305ee0aac36e870b072a0e5c042877111521d944158ad28f2732bc1cc8a2510760b044e682f70d822284443886f113622bc3ed88ad05561dbc105896d11de0f3c1a78369144e1b743c947ef984202123f2c399144a049c50486bf113222ec3f2889d113e22fc43088a1110e221444d88af115a20ec3b7896d11de24c42538ab5139a0aac17b8caf0d660a6410f83cf07aa0da40dd8a270c2a17143f74caf9a1620ea3f7c6dd111a2d743f74ab590761dbc1b183cf0532342c359483b94521dbc1cc8a25156a0c4c183899b139a306c44c88bb107632bc50f8cb1143632ec25f8a1d19a7177c38d4cbb98d232e62da871a995f0e645128127141228a455a831313360c1c4e68c1b113222ec3f288a1110e221444d88af0fb60bc43b78cbb04160aac4cd896d11de129c3598257043e0a7c3e988a90eca34d40678ad2956b1dbc1cc8a25024e0b044e682f70d82226c44c88af11761f6c3f28caf143e32c450d8ab5054a25bc4788d1b1a252ad6155893312de23c41e783d5069e073c161899b009a078c07f8ab5044d32c62f2871a995f049c5048399144a1dbc65783691a5532be1e783d1053206ec25386bf11422274443889f110a) (ReplayFast.packedGroup 6 0xab45828a090f3e24c44618ce51aee22f43f988bf193e218c5104dd7855a1b546eb84b90ac6369c60e89ff062e268a6ebcdad1441375645f87711ba72c8441a4dd198d626fa6d9c9b90b7636cc4da4dcf8b6a03d45664da19b1a0c746cec4c70e8908464be8941152908366af8211041a3684526893d11f625e44dd8a391492274c18085cf0ba2291c6ce8a449b9b22643a38dcb8d1232626d0c20d042236842dd89b913a228fc1808a3d1476195c34b86c11b9322643a38c989b8f1a5c64c4da1841a08446af8a5f121e25444c689c51486277418085b90b7a296c52a8d9d8cae1b0444d81e111413636262831c8b4b070c30b41e195760ab418e84c7098a0a74322869b0ee61d1411f81e503c10a760fe81f914f5083610884171abe36344888a5f149a263c4e28a611486277418082ad14b6295432b86c111360c7426384c5041a28642d28a06841b27744c683010cae1b044508abb1926226c3a18cb5094e1a1c2b286b30c8a0a741064d978a261382643cc870d8136361088d8d13b6270c52e83011abe24cc45f8bb7114d36366af8d8d13b224cc45f8bb70d8636746a14d8d9abe365c6d088bf176e29ac6c645a587ea143c2d284e090c713142638697055a1964628864303fa07e4201874510c61cfc3b98393066e0d4c1a88c251b8b15946e1c4a10c19365e6cc88bf176e29446c789bc8e03138438083f7166136061a881e70585084620b8d5f0422290452589db1386298452985bb1b59084628886d10cc6193436a82110b6a140c1fd8d8114aa296c343864310e2207c6db892e9b03365c2dd8d811489365e51d8d818d1a190c6a0cabb11823262588c5a30ded08462888c950422257c6c04863898e13140a48a7a841b00cc1568b0503f208343a2883506a61d9a108c2ad0a221b5417886d10cc619346a08a4d138a295450c84a70dee1584306886110c6296c64f8c930d0e1914359820d04222c426a0c2ad0a221b4433186d51abe368445f88c30ee233946a085611b8618346cb84a71419370e4dd8dad1489365e17882ad193e1fa4331864d0a2213ac6bb860d1b2e1e7c2628db50d2e314432183fb0a0e03d4174847100660e4c1c88751102a129c2054db5894e284a6cbc4a71b45350628886d505e231540638bad975a0b1220bcd5f1a5e350420b8a2713b628d453082ad1266357625b8d56882f357c20b8d5d14be271451b8a291ae227726aec4171a5e357c6cb8a1b146626dc4b889351456273c51684b90ac60c04361889b1132228c59288050e8e3394269854b0e1a034c0a48d5c9b2f105c6978d5f1b2e26b44ec8933117e2edc17d86c29b2f357c69784171b6a365c4dc4d87897e355a54eca9d1131105e6978d5f082e293451b8a291486277425b8d87055a28dc51484b7149a158c3698db71356034c6318dbf900620c26dbc317140d08e63fa884b04720cd220bcd2f1abe105c50d8a2b139e36ce25c8db28f031a345ef8ca6882f34bc6af8db713ae27344e989d1096e158c49988bf117a230c67788c7100a339426984d109ea13dc2a3854b0c1a184405783d9087a051420b811307da035c3c0880c9b6f34bc6af8db71b7d37061a88c249b7f0ab450e8a3d096e36f66d38a3a9b770c5c4fd4db9831616aa6dbcd2f1b6b357c25f8db3855a355c4994daf95ea1c226bcc0d30ac6134a6a0cd2f1abe35046bc8a41146a298425f8dae9b6336b45294daf9b0624cc45f88c718d21b4429589a89b5b24cc1c782f303fe36aa6c1c66314a6318450b4d799b0635e26c3c66314aa286420284f5168621746aa8ca69b07361c6c14dab994634b26d1c6631421362e18b86da9b0f34bc6c58d5f1b46361a6d4c38f05d1369e34b831d1b4b22f43844da3897e0ab418e88bd1b431c24346890112fe2e1c4ff4d419abe350452089db14ba28d44e184bf055a367e1808d6c9a8335046c14d9d92be23845c34d419a8235e26cdc3f5143135066978d5f1b3635044e04d9b9a5e366445f8bb71b1e36366c68a029b33357c4994d97947e365618086c31ab7356c44c4d9385361aca6c5c8f51b1536461c983911529363e18086c29b0f23e44bb8d86973f2e7c44c4d8d9212261c5c34d8b92e62e1c4fc4d89822618426c3cb8713f5361645f82b30f3d360e4af88e11b032e1c4e44d7f82962a2a6bec2f10589358e2958d629af7129c2114d799222263c5c38a069aef028c04f86148b4b169459886f89aeb21ac6544d7392ee005c4174d7186020ab46b7c4b71adb1b0c6b5c31d1135004e1f68013101935a667a82e69acf0acc18e4d65855a0c726b1c3170da935166a2814c9ac3064405b81650299357e37486ef148535761c88d469ab71d1c4994d598f0e1dca6abc31d117935562b086f69aa7070c6a8c74f0f51353e01a8477081a004c40a4d4d93a216dc4e74d4b943e28742db8a1a9a931e8c0e14d478972158c306861100ae1da43d481c302ca05b42a584d319de212a6a2cba714ed2f663088bd90aea2a526a1c9b1060227226a0c9331a7f22fc69ccbb71a6b1b0c699c2fb05ee26b2698c6e90dce279a697cd2f1a6228e42e58a2c9a6316ec2e08a2a9a5f293451b85b7148534b615982e69a4b29242b38a3e890f121c24884349a47241c5248949130a269c308860d038206fc68ec4a5093e2a5268ac0eb06ee0b4a689c0ff09f5343e17e82fb1321))) (q (q (ReplayFast.packedGroup 6 0x386c71686c311361d0c6e942179c46070c5ec4215855a1b0c44d8743058e034c0668d811bf22c144518ce511321d1c4508b610fe61c2c38685c70b8a08543f78a770f4630946f881c31bd50856139827904fa085419e8217029e19843cd8761008938d60a0855a9c6709e454a4e1b855a14f401081e503ce38b4361889b1132228c3a1874719ca37e47178e351c5238ac38383930722386c02b8e330c19386e361889b164a386a71ac8cb12262ff2715c6c311321d1c38685c50b8e1c2c44d87431bf21fcc0f28021055a38ac01082ad1c6715d4718cddd063938be469809b17f938ae7138e2b09760c72715c7490e8a1e743b9814f1c5538b6484898717f938ae13c833c9c531b0c44d87431bf222643a38b250e121c2c2e385c50722386e3f7877314ee30946f883e91c4e1d12709cdd50a7a26c47098e1b0b8e1714501896512522a0438386c311361d0c6fc87f3055a1be437b834f0ac20cdc19a8df51c4f12f40668b4087d312ec1f484d09c4b0ab44a489851c4a1f645428b0b05d2356405b83369c4b0ab46fc82c5019a25244c28d591c4a1f9a6acc2e9127e35640824e258fe60cdc6fa83349c37384c156870d07260e4450189651252239c361889b11461d0c6728df91b022f647118e1b0385388e3d187a50fde37c470fc0570c19386e473892912ca034c16381e51c35384e45f8bb70d86280a6eace1305e6387c6ea4e218e8e24da70fce0f0df21bdc1bd833315321a344804e1b8df21bdc1a7856101a60b143f08b2f19ca307426c86110c1a37840e084551849383e3448a009bab383c6ea8c989c1f32647098e0f0b8217142e382ad117e1dc470d86f90dee0d3c1bd8333058a2a640698e1d91ea378c46c4e1b917e1dc40f28021055a38741c8896512521dcc37c834f058a033470d4e1d917e1dc46fc88bd0fe61fa4156853d0df20d3c1628337019a034c0a7879b0f0e04141744e0f9c261c2445f87711b0238747074de3862e378a70ec3930e1222f43f988bf0fd20ab437c834f066e38660cb82e89c1f0e3c29e8e130e1222fc45e87f30ee237e41568b050df20d3c41a82c5066e0334069814f0f361e743cb87a3038638641bd8e0f06661bda707ce0f03ca22fc3b882ad160a232c70dce150e8938664618ce512ca1d3c2ba86109c2f146c21b4e1589761e7a709cdf71361384625b84f69c1f2a6437b4e0d81fe2642702c4b70f3d37e6156835301aa0b126fbc8dd12b62ff26f9c20d1be61ba46fb8a609be708346fc8df31c0a2982704c1ab07a500ee00b803a9c0b3814703c9c314ba0c043618899150a0ab470387071c11382e1628167066d38264e18a5d06020b9c0ff8a529c0f270c52e83011b921b0a702ca5d1b2a270a701cba70f8e090419d80b1029d380602084249bf7070c3094df9841a37cc51389c314c20bcc6fc85b50b8228d456680f51bf637fe6f28a529bfb1a5453b4dfb855a22fc3f48da89bf336c44e1458780be214c2c34df7987228a26f9cc391be537d613c8ba89be723c44b78bfd13ed37a6246889c882f37cc19b420d9abe083420b89dd139a274425c8d850d3f274c4e885bb1265105e106869f082e29246af8a39143e26ec18084b9055a35b220bc20d0d3e287c51c84b91376292c20b8de91bda26840698df50fc22cbc6aa84d29beb0ab46454df38f9e23126f6c51f0daa0c5c4fe4de985e20bfc36a851f13412eb626985611759367e3468a448d3f0ab410684171abe1a7c4e28a29148612e46f48d9f14bd37a651488631b6626aa6dbc2990d6536ce2b184b9055a379a431c51f1b6e1b5234fc20d082e357c6d98863060237a42dd85c70b8a287447b893912ea1b0c44d889911462c943a1874719ca1a7c53b87730fde1e8c6f68def1be2307426884d301aa2a4c22a85a49be315e42ba8a929bdf0c046c0c2ad1b0137b650e8975127223dc18082ad097612f43a281e5058e20d406a80d3099e0d440e18a931bd7129430b4de99b2a36ca6ccc5651525218e6af8863144e290452e85bb1b3224ca6f1c51f0da936662dd8563097222fc6778c1d1352147c6ed48639abe218c6cc85bb1bc5379e6df8c1c9bcb1a3464c4de394761a34540469f87221c2c34f8a3c9bbb07940f38c429bb32f2c3c84dbb9b761b526dec56309720ab417f80d3183a20c441c87f715ba152c19482c496570bfc43dc0d316563072431c8bf055a218c5128dd9147d218e4608c93117e0ab443185bb0b8e171450e893912ea23e44bb8ddd0c9a198c6de8a3b141a1a3425386b304ae0a6c37c89fb0fde2cc443d844d0d0537764ba893911ee1dc43c78cef055a1b44369851f0a360bc44cf8a0d01a60b1c1628bfb03ca079c1a98607183a13646f083eb184936f64ba893911ee22fc64f88bd0c9a198c51d8a0d18ba314418e83ff097a0a72431c863143a28f44ba893911ee230c67288bf0ee20ab46ee851f0a36267c50682ff01a60b1c16281e503ce0d4c6ef8c251b7a378625d84bd0e7d377e2ba8dc29bbb230c67288bf10360ab436886d50c9a198c6dd8a3b141a267c6d384a7194e0104266842490c7230c67288bf19de218c51184b90ac630746ed851f0a36183425389989bb71b546eb83171b5a268a6ebcdad13fd218e4618ce5117e33bc6eb851f0a36218c17f899b1332158c6534863917e0ab44318dd989721e7a431c8bf0ee2) (ReplayFast.packedGroup 6 0xd542e385c50f3622c4455877116161d1c1628337066a1c2c0588df48f3717044db85c50b8e16d4705891d11b625641568355199e15842bd860509921b0c4e0851118aa2d9c2708503018e19341f283fb084e0b144d987df1796106a264c2ad113622643a187f30e8e20d419a870b04b638ca005c325123e0bcc73c853d055a0d547058e631cfa22c4455877116161d1c58288351b020b1419b833517c61c2c38681e5016209e42e3814f0f361e743be8adb01b2090434b879f0992002c4be8e749cfb382c1568355199e15ec58680070e1a22fc45e88c30ee21fcc6728b05106a0cdc19a81e51aee39ce3b58e7e800f333c2b086bd055a0d542e08c6f000e25c42888c5516aa031c5514c6f8f7631bc58240078b8e0d545868ccf0af6382c1568e730e9e001c018879d05d2053c3f387f3066d382e15683551c15398e29e82ad06aa398c45888ab0ee22edc5858747160a0b1419b8be30e1a02c42e3814f0f361df406c879f0992002c73a8c1b1309398e29e82ad06aa333c2b0857b161a398c73e8e809cff39543e68e7e9cfb39f416f89069d031c3445f88bd0ee21fcc5828835066e0cd461281e51caa1f1473fc07f0cea090273ece6f1ce639ee36189489cf339c45ecc2f3055a0d545ec8e0b96ba22c445587711616382a5ecc96d11de14f4156835517b21c3445f88bd0ee21fa45bb87f305d2333c19b81970af639525ecc93112da23bc29e82ad0b8239cc73a8a1b16ee2f644cd4e7796ba29d40674e758b8a171c15683551ce622c4455877116161d1c1628337066a1c2c0648df49ce717142e382ad06aa333c2bd8b0d152629dc34a870b117e22f43b887f31caa0cda586c2ad161939c64b688ef0a7a289418086c31cdf0ab41aa889b11322ddc3a187f30e8e333c5ae83370e1a15ec2e38e549cdb22d467286109b8715ec6e14e6b815e130c27b4e679526399c53b4e698a2214ac4ce4e678b8a0fa402b8e658af6354c30a4001803e0074000811e8d3b1a741204e63855a0d544c2896d013a028c361889b11421d0c5e582c5018e139c1f283f512d219842124e618fc22bf408f4e5f917e1fd4667857b16ba0e441c982ad06aa20d46c08e5503ca2a4c3b5833b14ee1f342e2824107321c22723c3910726391a72ec3f509c1396e41a8d811cb307945454e57898602dc27b4e478d86226c3a18d81152629dc2e28e469cab0ab46c082c50e9e02c43ce814e9c8f22fc43087a51c8e29da729cb371bdd391e02b81c30c2937b61068ded149a27146f9c2f31be539160c986109be715dc66788b1176e1dc41568355064a247c36182c514be034c4d588631c0a28da6f6c2ad041a0c9448f838f1be626ec7238e451bda0bfc4fe89a11bc628b425b85d51aae1c326f6c2ad06aa394c38688bf117a1dc44638b770fe60b14667833701a6133c0cb89a109ee37b45164e53855a0d540cd85d5066e28b43fa8771058a034c728cded134139164dd853d1ca20bcc4bc88fb055a0d5434a8e450e1539464dd853d127a23ec4bc82f31c95393e1568e4d8f3e22c2725c2ad06aa392457f8e45917e22f43b88b770fe637e46c08ccf066e15fc72287971849392615683550ed21fbc3ce8e49199e15fc2c08c25161b36041288b0d0fb1392615688b111561dc45858e45066d391e4dd8a49060232ec44c8e3d8e8e367c3854df3855a0d542bb8ccf11562c2c3a38337066a1c2c38682791a6a15dc66788ab0e8e1c342e285c70e160d541568b0b066a09e419b88b519ca22c43b88cef16ee14f45c58aa11be6256448e876914ee1e740a780d50592134c0ed8e229be70bcc6f94e3b81aa0b226f9ccef15421c342e3870b04f22f8c3b882ad106a37e46c082c503ca034c71d8bd91c7934d62e285c70aee333c4588bb71be634d44e04df38a7a37ca722c2ad1bf20b14066814e9be715dc66788b10ee233bc1568355171637cc1808949130a29dc5d38aa1029e035416484d303ca388a550c4bd154137ce2bb8ccf116233bc5c588b519ca22ac3a38bb70ee20ab41aa86c3106a37e46c082c5129226140f280cd1be5390e55d87769c831b5471fc6630a692e8e2e98ba29673174c59c8bec9c7b24d44b88df29c77255448c8df29c730c041568355113622645bb8743199e0b1426788029c3f090419d4df384e60fa62e28e1e84e71fbc1f48a76841b08341398df29c6f1a244eb4df393b637cc4e44e2d8fde29dc6f88e2d1c462d02716c0d101960fa661283e90a6d386e4128a769be7257c4708bfc84fb17047084273841a09cc52589fd12f623f45fe4273841a37cc13989c314c209f470d89a89c5337c460e8e23897612f429b4e1b85fe0e3c6fb4e1394a61a5c52c4df78dd2294c3468dab83fe36ac3854d838fde29dc3b98745184a37c41f4427d93860bcc13e8a0497b3147c5aa427d8a7a270c13e8a5d0dd20c5c6f18a350b8212dc6c186d296ab1f9c45e82e90e1a03d45aa427d92162624374894d0222085c1c78214842f1b0c44d87431b0237e44518ce511321d1c37481e51c5638a41c983910e0e085a139cdf3041a09f4139404581aa033461287670e7e1d840fc8045043109f63748a070dd22f62139c27304f937562998baa9ba712dc51b4bd9931e24445fe427d931e24445fe8a0684e73754139827d138237dc6a1427d84e637541808e2d140509ce6ea8e131bee)) (q (ReplayFast.packedGroup 6 0x33bc3f48ce50c22183422c8c2505660ba4696811303ee3784269495f92be005c42c4df393a626b443189d9175215dc379835906ae0e3c4ae892111be171c2e282b3125e1c2c45f8cef0fd20ba469680f703ee07ec139492f93a617142e3895d1242237c4974ba9932615dc379835906ae0e3c4ae88df1752273c2e084b717c622fc4618cef118e33946c3cc7509ee184422e874f0f5206440e14ba99bc62722431c9d30aee257449088df0d86226c44c88a316ee1d1c67286f307d20d5c1ac88630e161c342e3892f8d2a182a431c95d1242237c1c983910c1729dc33f8a9288770a74322400b841a002c5d489c505e627141aa8d0d199e22ac5858325123e0ab43058a43066e05140a58d87145222d467287f711622edc40d87e90ee2293441a8d81058a07943618a5f125e10ec6c482e8887726344a8890f13560364431877b0efe28dc39f874f097e10ec2a3460b938a0bcc4e28d871452343466788b519ca22c45db881b0ee229341568325123e36043618a5f125e182c4d58e7707160e344c68951121e3474306492f8b6a34bc431851116ce140c326866307f624ba6c3cdf314992ea60058325041a247c6c382f3175138665bb8cce8ef315dc3bc4ba980160834192891f1752361e4dd89b9071e12825d4c00b055a08341aa8325123e2ea451c838f1b0e1f6456e8b0b0e8e22dc19b870d0a82333a6c3c38f1bda38f450f82ad06aa0c9448f82c5018e386451c82ad064a247c667856118aa34bc5168d870e1938f651c82ad06aa0c9448f856d199e22c445587710e8e0b1438680d31ca234ba6f6ca39064a247c5248ded1c3338f44554ded86aa0ab466786c31b77226c44c87f30e8e0cdc2a0870c914b29246dd8add114a37b26ddca491b7622c45db8ded8d82195c5224dbb9b02292451c8391072625e447d893d199e117c2b98a9314ee173c32e8693190d2ea60058325041a247c1c784a111ee25d473786c3147e12844ba893911ee382c5d48dbb133e39d438688bd16ee39f26ddc52b094236ea6a4cd7707d218443f7816d1a91113e73b80c90b760fa43068a77152614dc22784c50a8d2fde51f8c2312ea24e447b8b370fca397a5d4c2ad06aa0e3c25088f7127225d450e8577199e22ac5858747066a1c2c3868aff04f2171c72444a18ace16ec6678b8d0e190f8e2bb8ccf116222ac5db87470d862fdc386400b801627141798ded001627144c6890f149a14f4156820d06aa0c9448f83e31c1612843ec8add150a2c2c45b8337066a333c128857b0e9e1e741748661832e02dc0a744a19452198452f8325123e382c4c6890f055a0d541628ba9116222ac3f4881b16160cdc73c84a11c32395273cc0b101b21dec3cb82e9032e053a5d4c355055a0b140638325123e382c4c68951121e333c2b0857b18aa138c2738a370a56149c1f289ab143203240208e5b09820ff45d482ad066e39540cd89628cc32cdc3308a9b9846333a330c355055a0b140638d8114520c9448f8e0b131a243c2b0857b0fca139c3b387f507ea1df419b86c31432395405888a3032e063c06c8afd008204821f1cded001628a44e28a4d055a08341aa8325123e198452f83e311621dc440d82c50c1626ac2508e77055a1dc416289ab0192271440d898d12a2243c72d879f09820f8451b8b670c9a198c49744a1818e28a454d8bf90a4e286402084a11cf2108c2028a549cf3196452a4a9b89ca0f941fa8a190082128454d460b9ac6281a1f1ca29138a198452f853d06aa0c9448f8ccf16ba15ec1f187df0fb21f845e58b4315fa1a042b08a29131a25444878a930ece088473c89ab0c162fe42938a1900823a141c58e7f14ee100474084f507ba0fba742c19d03260482740c49b0802107273fc1a10b7e29da305c56109c6138472e80c707ca2864020860b17f539e64c689510a5613841f28e5d14320e3450383171bc61b6c51b838b14ee1934200849b08350f8e2b0898d12a2243c15688351b020b140f2876b018e1f3462a84e309ce28dc295852707ca26ac50c80c90082396c26083fd07c62c3419d8ba98fea206c463841d0c0a13d2586c1991ca90f8e13b82410ce20f8c3d0466198460c9448f8ccf16ba15842bd8b3706aa28a4156898d12a2243c192891f1b020b143b380c70efa139c1f283f50d86286444d88a10cc22f2c58680d91cb6010421083e106392c3605a831c801737b429e8325041a247c00589bb071e0bcc428c97911f624f415683550f7a22c4455877116161d1c16283370e161c3457f816701621a540cd8ba88f7b0ab41aa8ccf08be2c342c1816b02ea0cdc10ec2c50ee21fd2067c2ad199e117c10e858302e205d40678bdb0245160e2c1874f10a108760f38d8104ae1ef410e479b98460d544bc88fb055a333c3f287f50f3605d4427cb3705891e6e22f82ad06aa160c42788530f2e017c6c082510fb20cec0a780bd1005002e6f6853d055a08341aa8325123e0e3c00589b512b2236c3cd82f11cf21c3445f88bd0ee22ddc3f98ccf16ba0cdc19a857b04a21d9c3be87b31cfe27047408e8385ea2642740c52b0da939fe18182511cfe036416481db03d139fe00680b103d20b2273cc2f10b8226dc6998b6d13811e6e46d8959055a0d54705879b0e1a22fc45e877116ee1fcc41a8ccf066a09340ed857b0ece38ce3d981e88f37382c48e8959055a) (ReplayFast.packedGroup 6 0x17042da82ad1a8e270c4d48a350602363c2898899150a0e3c63c4d478b6a164c69cc55b028234e210bc0a3013e085c4ac4d398dd234cc361889b0fe6319c684486398ce0cda03dc07b042b085452446079682136422e8ddc8b4b319c11ac2ad058a0cdc19a80cd033637d210ac9bb06021ba41c78bbf148901ee37482ad0b4a01ec3868393072208544ac891d137227044da84b90ac6181c1818c9a842b1ba4386839107261c2410a82ff046a23bc4b68931144a287460d820d1136228c3a18ce50d26309c6c38a931a3a159430642358dd21c346de8235147e15e42ba8862842b1ba43868709042a23bc4b68931144a2874180865d0d261b046c3889b11461d0c6728def1a7215a46cc4d39926225b447786e90e1a0e441c987090d261da43d482ad178235241a982c4842b1ba438682150ac615e42ba88f7127225d451f83011b1e2edc72342158dd21c341c88393055a085451f8949130a181e25c8d47084f1e7c43042159b1e109c4518ce51aed01ee2dd85c70b8a23dc49c89751372287451f807b041a363c19c821511460e446c38ce50ed237c43d481248b4b16943038bb890c7034c17f86e90e1a0e441c982ad1836226c451874319ca2c1c1638d7710c601f47184d2386a61ff25e0c1c31a3a18525dcc6e91265181e2b082ad0b6a181c4e089b50ab6050448e88db12b217142e386e9071e1c2c1278d390fe9093e19e8337049e09e46f88a768c0f17143748d2305fe181c477896d126228941068d8f11361d0c6138bb9177e28825dccd8708be2a4a303c2ff0c0e034c5dc809d130a048c5e08d8e97730bfc2e285c70b6a158429e86e9055a01ec48389490ab605041c7870b0d2a29dc6f8835117723602691c5c50b8e16d42b086e9055a348c4b68931144a0c041068d8f113622642ad87f3150a05041c78c991a5a24fc19e868903ee29dc3e3c7c70481348e29e8d23130a0c046c7838f11322a1469681ff12f9348e2e085c50b8e1ba4691890712920e3c1798c991c4a0d446f88dfc8b4b1ba449982ad0b8e17142e085a512b2236c48e89c1136a34cc361838f1932389c44d8899164a1d0c5428d591a5a24fc0698c1d14ee0b1c0ec8e228b4b17142e3853d0dd20ab42d282ff1be625b44988a25183608341c78c99113622643a187f3150a309c1748d2d127e03dc0fb8a77174e1f1c344814f04820cf26f9c38f1be6326203dc5c50b8e218c1c8807a8b4b17042e285c70dd20ab42d2896d1262289405dc301071e3264361889b11322a146ac82e901760c722d2c5a50b8217142e3853d0dd20ab4691890712920e3c1798c991c4a0d4c1a886950fde34743d181c30c2e218467787e915423562691c2ad1b1e2264542838f042a2cae018803305dd08561808d8f11361d0c5838214846b0bfc374870d07220e4c38482ad01a624bc715890712921a4c6c38ba71a460d440f38d8116561f6425e8e23161608d419d805b029d348e4a4890705fe034c49781111a46218467787711c5238b60f282c69c570bfc069892f0dd2306c43188a319ca0fa2613c2ad06a6309a6f9c53d05fe034c497807b1b531a34528407b81a60bfc2e285c70dd20ab460d8863113601ec3a18e2b058d24be051809f013a185c091878f10c1218e06982ff055a306c106889b11462c943a18afd160e0b1c0f28e2d006200bc08f469f95761922213c6e90e1a0e4c180820d0672363c44d88a30e86339458384268c17070c3d284a515251696051809f130a085e30b8a9f1b1d085618086e9042e085219cc3010d862b0c6fc420d8602394a092cd1d0b49002e192820d123e002c4ee89ad10c627340928339125e1a7a19cc9ad13b21a7c45f8bb70c150496005820d064a247c4ee8863139a26b419c8125125f22fc3f4892e84a30d5c12883349b271a546c94d8787260e4453b4d5189361004211492f925e35444e7838f05660be45574d518a221b54178838f1a5a07fc4ea492f9392358c4c944278c2218340e184591aa10496005820d064a247c4ee8863139a0ce44e9892f126615842da85c10c0e18144e78511159a2d9c62a85030daa138407a864d018e0fec178812507ca109c4c989cb023a376420d492f90c627344e9892f11621fa449985b50b82273c2888acd0daa03d41788ba9856636a2497c933125e326219cc00b067222fc5db89d9135a182e5d486be8673002c4ec820d064a247c4ee89d31b0e24cc4d683050d86226c3f9853d12ba248446f85c70b8a182c2bd857d071e1c2c6f98a77174e2a4c1ab8251066a0ce415d814e8c1717142e389ad060a1b0c44d8b7712ba248446f86f306ae0d641c7870b0c1637ce35189d49b0f264c4ec8863139a274c49985b50b82273c2898d3305660e3c3618899150a31e25d4c65713a92a2632b81ff15121b02431c9ad10c60be45d489d913a615dc4ae88df132627246f988bf117a230c67788c716ee3394379835706b2378c4e785c1096e361a6f9c9d3175227241c7899313b22f8c6f189ce925f1bcc1ab8359125d2ea6699886393a615dc4ae892111be26b443189d9071e2ea445888ab16ee33bc3f4874717c61c2c3868aff139e171c6f9899305660ba46968b55127e03dc0fb851b14ee1dcc711874513960f9c2684df38a3e0acc5aa4ba993a626b443189d9071e15dc4ae892111be1bcc1ab8359175237cc38688bf1186))))) (q (q (q (ReplayFast.packedGroup 6 0x191452a47e5869e311453047c78996263448787e480f7001c005807b0f8e391e71d8a4a843b0ab42b0854118aa0cdc063821c9c7719d45234e0b81aa0fac6c84e038a66225a1f1c76b0f9a0d5415683e2978315fc2c08bc097b30e441c986e91b0e364433b8e028f8f1cbc4fe412594ee1a243e34007800e24bc0924b2b96ee1f9a497c675137d001e092807b000e0e3c37484a106aa0ab44978e0b0b8e17142e08bd90aee333c45888ab16ee1fa43a3870b165638e44aa89710a3e0bcc5aa4e39855a22ac585833504f20cdc45887711b621da453b879d1c9e12f4711814f03ca38ea5ecc6e909422f6450e4e0b8dd21c3445e8b77199e37de2bb8d1a925f1ba42508355055a37dc386892f0aee304453a8cce925f0bfc49786e9055a39dc25088ef126239d26fbc2ff125e0ab473b8355117e22f43b88b770fe636c456c8d81199e0cdc19a81e50af639ca608c2ff18212c3653a82c4925f25b42bb80d3125d0f8e56c8b0d07c533ce350840319e62fb25a7c3f509c9232626084f4800f01ec092800711912b6e33f8d34800f17042e385bb06aa1ba41568adb071e0bcc0038e0b116222ac3b887e916160b141748337016204145a786609b63007c01082c895b7171c2dd83550dd20ab417f8e77071e001c45888ab0ee22c2c1628ad91b020cdc19a80c903ca053c3ce8adb0e8e1c2c34a868904812f063408d90919304941aa807b0dd20ab46fb88c9177222fc45e88c30fd22ddc3f98ce5199e2d742bd85670d0223dc4ba8c250f2e2f0419b86611b612f062bd856712ea23dc54987a512720e4c1c88bc091930d5437482ad05fe39dc5dc88bf117a1dc45bb82c5160a333c06380c90ac215ec2b38c55127225d44648e5b09821e7a714c5670a03333c280860c9bef01ec0928bb9117a2ddc374853d071e0bcc73e4d3f8d2a09043e689810ed534760518d1c87c70cec0f28240824b01ec005812513861cbc4d8412580f6002c1f18125144e242c4c4894d1bfe22fc69f82f31ca1375e07a8e109a8f12dc27a444f871e113a092c72f1a8e049445f87e9055a265c54085b50b8227e428f8505071e03d46d8c2f305d12a063748dd6824b2ee42da85c70b8a170437482ad13ee239c4b28929132e27e428f838f1502141434a82f301ea1fbc53b8b5505d21e8c3a187ed1b0237e46728df10249351e15682ff1a8e22fc46088c319de1dc46498ce51b02309c58289f712ca24a406982c703c607944318e2907ca36c42e385c514ee1a5414d8ded13ea129c32f86b29bdb198c31e4db181a60bfc3b88b05125225946778e469a8f1ba41c78d259c1e1c2a1f1c3e31a4a13261c784c89a7f1ba46d84d3585fe309c6c08a929a4b01ec005872f0dd227ec2dd8dd697ef16ec49b48a5837e2a52428c5bb13f50f8e1c783e309911e6e2538e0089930bcc6fb444f9c261c2a1f1c38f00f61ba4156800b0e5e164c1f1870b117e230c3b88ce5089e2594473853d09960ab417f8c271b021324288852713f227d42e087e5194d132617f8d98889f265c29582f31a8d0f8e005807b0e5e383a10ac5271cb901ee03d84c913820bcc52483550dd20ab410a838f144a0f8c2bb8ccf11562c2c3a38337066a1c2c5fb870c842b26144a48907149227041aa86e9055a085451f8d250b7612846678393072222c445588b50ee21fdc3a38ce515b20b146c081e5089e3522264c07b0dd213244dd830110a21e6c50f8e391975214637488a51bd91e6e26583010dd214f442883930f352fde13c8d34899334cc58a807b17ee247446d89590dd20e3c3868aff0b8e1b0c3748e0b06aa226c5bb8ccf0af613225fbc07b15361ba45fb838f094239c450e4a9b8aee2a6a5fbc07b0dd22ee42dd821517ee1b0c47b89751cdd0856374838f1c16132c374838f1cc501ee03d88bf176e08544dd8d8f1491085603d8d3f13820bcc10a487d89720c7210ac07b042a34fc4e08a25117e21f44c28949120e39462e285c70ee237e46c087e919de0ab41c782e703ee07ec53b8df1154209ca43ec9c10dd221f2723c2c5058e0d3c4318e3d188a307271ecddd099a12943064e3183220ba2431c4d909aa15d46ee421580f622fc40d87710dd20ab471885b50b76170410a89c114ba28fc519838f0b26218c2ad811105fe36f46cc84e70a1e0f9450a84a71be9085603d88bf176e38f403d88bf176e306c71885c10b761dc415682151a6626444dc89b70a263662718c6e91c62270443ecdad14a11a0e3b5887d0d0537f62b48dfc8c17184430681910c15371602084a71b8a1d9c1108c369c7b363c4e14e3180f622fc5db82151c5729ac4de4215842a01ea712cd8f14b91f9622f8586842b22fc18087e480f701ec10a4e0781ea142a6fec1450a9537ee22285509beb197c700407b8dd201ec4994df39a3a37ea69ccd3909cd36f60bd80c101d901ee374807b071e36a438548638b7628fc2e08a33134e0bcc2898d990e862d5203dc07b1c0d02ee3598257053d01ee05d83030d86226c2dd807b0dd20e3c38588630d1a28ea431c7f30b6a1ba415685930ab605044314d7b806a00bc6bd892c9b33164c6a3c4e31a73031c10bcc67058902ee03d800b0e6a085c2e085c50b8e16ec37482ad1a7224e44ba80ba9a7315842da8d389a470ab469142178b8217142e385bb0dd20ab410b8d47127202ee05d89b89a8f) (q (ReplayFast.packedGroup 6 0x31e26ccc76914ee215c2eb84b915260fac2b584d08b4b24a44b282ad0dd2172c4fd858d1b3227dc6fc85a49b3314946cc477d9a72280c37482ad0c061974453889b11422264451874317961d1c57e8d81160a309c6cd8aff0e161a544b2892913ea018c4fc877d1b8a27da6cdc65d0dd2259449489f5008236846cd4e219a721ba41928a03114e388444c4df39c4a22643a38dfe9b8b034c5fd81950ed21ea40e2477d808216d428685030a0a0fec07a84230242128c0ca877c9b43015c23d842280c7309c0208d810dd217542e98d9b0e161a543b48a770f5234d40e284a300c604826cdcd910946117470047e58f361f94692cd251a730c045014d25871e34e469286c11405349637488990e8e34926c7c5151b13167472e4d398cba280a42ac5211b311f9637487311c4a22643a3844e8f8f14842c48e5c8f371e6c42a804513ba1ba44ae892111be274c4d68d390b6a171c2e285c1139e1f1c4e5865f094e0e3c3f287ef1ab222ac3a38e370e151f9634a829b0fc93566340857d0cfe30922bec57d06b21bca3e3c6e90a36140c1fd89d50ca61a341c787c69a7301144ee8d39135922962538ca71b8618542be88a49a731ba41c7870d117e327c71b8d391952275269cc65313a9218e45f88c319de231c6728c631b12384242ac0450016276c3cd872f13911f9664b870a8f8f1c2c45f8c9f1a05093e15982e91ab212f405780b7049e2d023cdc04513b234cc3cd47a783fe34b23cdc04513b2277436188990e8e1e6a0fcc1f90c891e6e6f289d48c0f36f4273404580f6011423fc67514b511d67368cce8837149c5a7404580f6002c5308045042f1cbc503420d880a106a0f0c7610ecd046630681950c2d011603d8a610232078452689c514be363c4518ce51132228455d8b6111361d0c5928a29067208344c6890f055a002c39c82170ac2011435a86ed08e901164e2865d060211fc022880288ff0c044c68951121e181c163447589a21174341404581a626344a8890f096e12e425d847508fe129c252804514a911fe30b819503861e8c42a85d908f611fc3218a5488eb07946ee8de1094a1e8c23a4217938a0ce41068a61131e26344878911042e1bb437f8b31089a1a0a10bc9c506720c041568a5b042e033440189c5131a254448784bb0dfe0d3c33b8e5a88eb185c0ca81c283c301ec52689c514be28a46c7889911362c943a188a319ca07845428339041a0c044c68951121e0ab423a85610aea1bfc1a782c31bba200c3c4c6ed14b511d64c6890f0c16184430684a50e9e1ea40e1819305d1115e25b820f855a1bb440141e186720c044c68951121e0ab40698c11058e0d3c431865d1c7a311460a41a387fa232208cc07b14c204640d185b500f6297c4e283010cba1b0444c8a8500161ce4156820f13560784697851318f1083e03d8a5f149a002c10785930dea357c52185bd08ad083e03d8a4d138a197418086c111422f2c3cd889b0e860ab469c41a3823201ec52f800b0e7229840d1807b138a0c0432e86c111361d0c6f788a319ca29340f08d5f1486083c2b08cb514320fd44d585290ac21d0c4c68951121e0ab430684a509ca031c16282c706a607946d08766841f01ec4e281e106021974360889b0e8622845e5820f1131084e1fa832a841f01ec5218d5f13562a144e28a4d055a084c51b851309c6138472e80c707ca286416384a7084a083c1734213855a11d20f0c3010cba1b0444d8743131e244415685930dfe164c1a78b31058a0fdc0f041a380f6293452f89c50602197436088a11796226c3a18a61055a002c3cd81a3069e1bd416281e1818e139a0d1c07b149a271452f865d06021b044508bcb0f36226c3a18c27023237bc4518ce514c2132c4c6890f0426371450c81e1029206fc0d1861101fa15841958a3683c3243c4c688a11146339444d86ef12a21bfc2b0860d093e078452d4475897e200a195c50f09c1084e53084751485046603d8a5f138a0c0432e86c111322a144508bcb1926226c3a18a61131a254452682ad0232068419582c3058a078c06387a707ca0fd450c84a7084a106c3cd8213041e11ec359827f0ed21e2417584f3015e04123d3c4e709ca164c697863d0a1e19aa3cdc3e507ea1e6c50c432b80f6297c08c81a114c20d3c19584568efb34d453b445780f6293452f8475148616e452d89c50602197436088a1113626344a8890f03c3078452a411980f62714180865d0d82228c67288a116c2226c3a18951121e293415687a7058a031c22b8cb514320fd408c89ab0a52139208ccdef0cba0c0461386110c1a06fc08c8d1d04f609c410d445780f62714180865d0d82226c3a182ad0f4e0b146f7889911422f2c265898d121e293469184570f8e1bbc2b287670efa0364263880288af1d0c4e283011a460ab416280c71bde19744c68951121e293406484570dde159472d84c51005115e2b084cb131a243c2c3845b08ae139c7008d9a8f4f01ec4e283010cba1b0444d87431bde228c672880514c226344a8890f149a0ab41a9832b0652393c4d587e5196a286429483f51ca6290c2a584c7098a139406382c703ca0e2c1c687450f4e37ca72fc59309c5394e2c98e5c8fcb01ec3f24e51871a29da727c353138a0c0432e86c111361d0c6f788a319ca228455d8951121e29343f286110c1a06fc68e827f04f6) (ReplayFast.packedGroup 6 0xd5437482ad0c06169410e8541916222ac3b887e916161d1c56c8d81066a0cdc4bb870b03ca066c34482410f9a021401882e8843b0d543748ccf0f7a172c2a08931043a24d22d2c6e90b9e2bfc5c687bc89931ccc6b144a38dd21fd445f866e87c7007c00e87bb160a398446b43398f2a2112092c3550dd20ab41c7870d117e22f43b88b770fe636c46678681066a0cdc33f867502d60ce4179812486731ba403a807700f236b410841258ee20ab41aa8ad903ca05ac6d887e90ed61f3412082751a59033e03183550dd21e6c2d283e3120e25244c28125019e128c19c82ff134e14642928a33144a17542e984c9115638e459e44c9896e1ba41568ccf0d0216042bf8a9314ee355c4bb44a387c6033c4c28949120e0d5415685cb0a8228cc45885190a1a1dc44d38c1114490ce61f180cf130a252448383550dd20ab419c88b111561dc4585874715b60cdc4bb8aff144a066c2648a7686730f8c06789851292241c1aa86e9055a180c66787bd0b0215fc56d87d91822105c4d385d50a3228ca067c9851292241c19c80cf05fe269c29785190a4a28545198a250ba6128c4588cef0d022f0463a8e0b18c50ce61c88393130a252448386030b9e172c6c387ef14661e8c28a85190a1a28544d38a25067229d425140cf930a25244838355055a033c45888ab0ee22c2c56c82c51b0207943808a25182237e44d385191466174c5ec47018a1a1c042e98a32819f0e4c4c28949120e0d541568603199e1a0433f80cf094616042e9874f14661ea428a8519038a28544d380d318222f6c5fd40cf930a241c3018a250a42149450a89a70cbe0104067412585e60e3c1f189851292241c1aa86e9055a33dc2e785d10a8222c4455877116161d1c56c8d81066a25dc38581e5024915062e885cf06aa1ba41568ccf0d0215042b88573066e2a4c3e78a77118a25da67bc3e3130a25244838355055a28fc67b88b111561dc456d82c5144a031c24e4cf787c626144a4890706aa1ba41568603199e1ef433f858115b61f6420b8bab8336067c19b8cf70fe9105e1aa86e9055a392c72a841712ed2b6e1aa86e9055a2c2c3a3833712ee2bfc0cd8e48950319d452b43e386aa1ba415683010cba229c44d88a111322ddc3a187f319261d1c66786811b620b0c4bb8d230cfe19d40f283e3066a34fc38543e39a460ab41aa8db10dd21c1c69c8c2507c61f142a08e1e8cdf0cd4337870a8e0326144a48d870993261448385250991169603186e9071e1c3445f8bb70cea0bcc4538a5689932b6c4d344a39782333a095c5710ae63642031c79b00c604ac4e189b10e5a1692200c4b7136904ae031879b080204ac17986e913fe1a341c78daa825704ac264449d8b12138a19cc65f01a60bfc6fc8d35038a128c1f58bfb1bb23802095c12b0a2e14c439986bd055a2a0417f838f18de12744b889351b1e28c42e785d10d12326445f87710fd20ce40fd8d2c893b16d42e58701093a2eac45f4a8192ae267446c85cb17fa267a42dc85b0bad04ae179873302562a0445f87e9071e34b40ff890111292eae3f486e9071e0ba4277879e9503372c5d58c98893b372c24e440188022a02604cc9f022d1006031879b09922ee43998d71117e1fa43b888bd0e661ba415684011812148c28b8a1b1b1e28c451784b91b4d30263748d5b0cf236b437482ad12fa23fc4a08a3b0cee36341c782f305d234b46ed80f703ee309c5454401917e22f446087e918121af437482ad1ab61a241c782f31b5a0ba46968c6f142225f44a08a3b0202040c2004d5b8dd23652200c1fb03ee36342008a7a98131ccc296812b1ab630226cacdad149d356e3748dad120131e63848c6b17571a3452747e58e661df62968baa889f148c36a406380c626c403189c3089e1e6a2d2c8dd12b63022227c8dd12b62252031c79b089e018c2d28a0480c7113c3f28df30f361df40318c78867329dc33b8d3480c7018c2da8c0b0602229c44c874712ee226c3a18def164a372c19c4d39814602843594c0b814e02ac030862e867316d419c82ad160a180c24e8a13128a260451185cf0ba237e46cc43398b3a0ce405380ab0c5d0ce65188905067125de374839109031a5438543398a1a1202031cd710602229c44c87470dd2172c2da8701093a1a243858d950ba6226c3a18def055a2c144518afd11422f2c32e8603141a24e433b8d9100c60ce44cf8a1d039e14942ce862c8e03029c05589770b1a18ba24eca3d120a2ff2240c59d0e01100624e8401087e1202095c12b181513a6013802b11e21674274412b814e02ac09586329a4b1674271444f889e349242acc6b1401113e3f2879b1ab6113c484898718122972227c6e90602229c44c8747089e1e6c42a8d389ae3163437b4d398602229c44d879b1ae20ab42da86e9064a21f46c7851511f22254605c0a7015618c247ccc0b002a23e42c68d390ab607240ae4d8f91ea25cc5fe8a2a9ae335c44b788f1112935c66c788f512e6225242ac5cb1ae221526cdc035006213e26b8c6e91ae13656717897490ab0c04453889b0e860ab442a896f11e22ff450e485590aa23e44bb88949ab71ba43be8d5b1c4934e62c685db0c591df63cd877d18f3261c48488948efb1ba46ca45a59a7238843be8a030b6a1ba415688a7113622643a187f3150a1d1c1c78aff0e16265c2d289f90a32))) (q (ReplayFast.packedGroup 6 0x3602221c733057a244400a8443062a002442344438db60af472489108767009c0128740875f009c01282f105ea0bdc46c890904f314c43a040458132244447286e9071e0acc46988cb002a23f41d9885909420d540228e6f199e303445888ab0ee21fa43a38b0b111a2f8c57f8337066a006413c8a77174e0ebc484831508860bd446c851f0349110e16282e902ce19821d7c923075d0ece04c891111ca1ba41c782b311a6232c013801b002a00a46d082d505ae222c178834f0d86226c44c8b770fe61d1c54286f30afa094419a888d15fe0b9c2bd8c2504ea1fba1d8c3db0885026600a80991d51065e67a82ea81330ec43928719032e00541d887e1122a026449189091d42216417a88d91cee3a7c46e82f1004a00a41d082090776089a04cc3b1032e1f8400a8915013232fc4454099802a3a8442c82ab0fc223d439285b500ce01ac38c838907420e8c04c85f30bd2371446c8d631cee16ac1d986fa8fc31c943f04cbf8e4a065c1d88cbf002a3a8442c82ab0e4a16d438c839f07420e8c47280990bee17cc47a882f0dde12fc35d831d12c633d444d82e70d8a18fc48041978762065c38b4e1f8972387a54dc3b70c590ebe3018c231535065e00a83af10b21ca444589231d4e1b0444d889916ee1d0c3f98a85032e1c7a722c5c31c89395608184f6953723f400a8a9b199e224c2b08916832f0054392888f0e5623f415588d3004a006c0148389073e0ee41de82e705d223940fa83550dc6333c2be8227066e15ec2b38847032e39521d7c02700520b5416b8eab075e1c721afc74f0ff60d7a755c02700520b541e082d69d53106c4474ea78c9e2402751c88f1d3b19d443f4e9b87461cac2f5871a9ab31b8c6ac4e979706237273bc027004a0c5c09a4e1f81a62f6a6d0c02700523a721d8c3b111ab024c04a86a8883719d448243b18d0a0ec404b828f07420a241498e97002a212420d888b0c9e01ac22489231b4223541fd8ae69b43248c327802b004e009400a80290b6a39dc4498c9509ce18642b086c511fa228465a8abb1d4a219c32288dd1c3e08aa20dc02b004e00543948b830e36211c73b81ff11263254273841b1ac6186428888ed109a23f447a84a71b413a5e4828e9b1d463a5c00a8849005600a431e864d1d4e19344918a729d4f24245c18e93108d3a8e00a86df0dda223c75188429cef005425c84b71ced3a960ff82fb172e229a1d8c099092a082400a8849120a1a1474d83b09d470e7c1b483449d43009c014837905ad248e17882f712453a7e17882f31247248c47043b18056009400a80290c7a193433a888f0df20da41bc871b11ca21641c483b1075e089c42381ff05e6191455e8d2c9d3b0c2c16a4e97802a0acc74b839f10853a6e48280151d352356482801511aa3a6e3928675111d2356033801511aa057474cc39f0e353a5e00a82b30556210c4708c6f86c60d1246ac8d5002a157c41784bf097200644498c6f0a16144c0854e9585e2089a749c68716bd3a4614482a690d31ba41c988689d1f00542b0858d105e3a3625c84d29d171c946034e89843e1aca743c027004a073c29781369d031cc43e54e7f8032143c4334e7d82ee05cc6314e798972305273bc0190bde20ba73ac39f0e56334a70fc0150cce387c4244e73988a2d02738c395127e1c2a731c6dd11a6232c00d870704fe33ec73186109cdf00542b08577122e224a736c1c10c2d398e0c98a949cc306dc0d883489cb7145c727c7331785392e18c86d48fc31c642fc85f7074202623efc66511b90ce619c811e8c5f1014020864d01a612dc3ef87d90fc22f2c5a18b2f15fa108c60b84d317f6125c2da8561037618bc364862a9c9319940314e3d8f4238e63d58c349c5f101465e4c6d896e034c6368c68875b12dc1d64e2597ba329a710c31d107a31a270fc1ff108d382e04b83a89be70e7c394871a9bb712342ae4dd98b561bda6e2c01501fe0ba43f687ab18d2384425f8893187220ba6d8c50d09c536b607482d29b5713e466286469b43101432c80410c8e366658784229b2b101c2048a7a87030dfc1c0807296230dc45884d8f99ea1aea6bcc4b91af1361e25b80d3106e13526c0c2e915472a8c3f34d5b862a281a131c34704c60d3269fc5550dde27a269ac55513d134564bd8017158933de01a8a93171931be603850297b70d542b68b29858a2ca42694bd986122f425e0c7291bc52eae3958cb0972706b40854b8d88f62cf60d08a7695b70ba413d82ea95a313041fe84f89587032415882c494eb138c272818b1725231668a8ad08f7b199c02484328f7718ec2364741839e04fa380c5cf17d919be28385d789221042210c42112591696051809d084a25a22a0c5cf0e11105e25c854a849b02fc076406380c60024497421d81a6306c092cac30589033e0ed824d0481020e32d86be80fb12dc27b8c890d850026031879b019e04941c782f30b4a087433783550dd20ab403e8541043a19bc00487d90105002666785810dd21a042bf876b0f9a0d5433a856d055a2c2c3a38adb066a25dc00482408107087466785810dd21a04337857f0e9e215c1aa856d00fa0ab430182c5099e020c72a84170bae0cdc01a80310fea231c27c40838dd22eaa03ec6e9010201f404185cf1c95087633785a5043919be35e82ad18dd1696374897d0ca61a343a08d38843b) (q (ReplayFast.packedGroup 6 0x2c484801b180a223a012c4b9183e172c63e401b802a001c0058909013224440338893122e00540148ad310b2009c64a852b109a0bd447e851111ea170407f852711da1b741558561005600944238bff0036218445888bf1b860fa43798be318b60d6c731401b8082170407f88d31196006c3c787e91036231c08f824f05d62b6c6a884f715a202d40fb8a7a804b00940148315045a07d42518ca6805717043ef801507662122013c02b004e148c2724067802a00a4003800b12122b4c42c809912221b7415581c7109a0bd4069806711fa1ccc3be88ed073216d42558665108e212402081ff09d203d407f80190a2e1412274c11f187e0baa255c7330efa00545b8884911ea2e0c48284b7108e1a5c18e8bff1ae90e66399877d11da00545c1884717fe0e621d9c1ff080a12aa1ccc0151706211c02082f50dba0aac424868d03fe1c2445f878f0f7e1dc43f48bfb04360b1417381bb05323062035c52d0da1019e00a8029000e002c4848ad310b2071c42682f509961bc404c891100ce00ac03586030aee16cc1d9801909d20e646f6886689d30264488806b002a16d42dd882f0ab2156c2248b930916142a1ccc577002a00a456988590dba0aac46988cb003613a43a38a85111a1c2449f8ca710be2ddc1cc887e89d315dc67343b38b82313a0e3c0150052001c005890915a6216404c89110dba0aac4658111076623f42bb81c70a3e23d425b85c11aba22345f18395100620c442e8d4909a5071e0058909076623f418b80150052001c56988590556009c012813b027e03d40dd81c7021e32cc0d288ed108e212425382f303fe185c251c2eb150a21721d9c5310765002e00380270052002c470836305ad106e326863c8017026448880150016211c48082f708361b044508abb002a07fc628887e8837195c48043fd872e0ba40cf870c875f02c40a6424f872e03ec17442358d86011664484f88017106c10580070132244400a888f0016213400a888f06d20bdc192802b004e3a9c360889b1132228c402874719ca011447e82351126093c1d7882f04a2158427343af8056009c140c59309cd09462dd86e70e1a152c1c48141068d093e0158027002a245c27285610b2620bc2dd84bf194e39fa11ac2f71d4e1b044518ce515fa226c3a18b2511320aac469801b01a608741638259046a093c2bc857500d1093e3a386b5111a09641f4824f0ebe1fe412881c106c1094630b8123094e011a127ca8511a6232c00d8de10fde07640ed8395043e24fc1404045802a223c3988044846b034c469801b182a13540bb845b00d30d843a787fa808b00543e586fb105e15842ce8e7911e1002e17b800b1d4e1b02005c313000e0da417b82ab004e009444c8a85001604d402283cb0df10116003836900d20094014822703ea0b9c1c4834505160912005c899150a0c4c003836905ee0aac0348025005203d417482eb071207d41a2822705060912003c09911ca0114005823511b2244400a888b111e3a8442c82f7000e093c47e8b47039e1cc400a8ea110b20bdc374838f0566234c4658027004a006c17482e701ea04d47438137062623b428c884711ea2ffc0fb81fb096e040c08086c511321d1c5a182510e2213d423e83fd14f5094600a85cb1ae220ba127c6e9071e234c465801b0d86226c44c87f30e8e2a145f188690e162bfc1274007802a3a8442c82f712221ba41c782b3004e0094449825111fa001c1898b4705d203d409d85130d862e7c47a4251802a224c29284e8846b005444582fd12221ba41c78bbf1201002e00a8045111e239404c89110e5e3a8442c823511fa002c12882f5075e006425188930a223252251c6e91b65110e2b184b91bcd094604c8911002a01144478235001614f4397806700d62364128852b1bb1002e00a8045111e3a8442c872f00160bcc74b400b802a0114447872f0132244411a882f187223c4750885911ca002c06988d9062e1b4c1e1c6650f350ebe472838f056617046e24251804e009400a83171bc604fc09d81c7021d002e39788fd002a3a8442c82b31222094446c8e1d096e002c3f38b250e862eb2005c911062e1cbc750838f0566009401482e905ce03d40fa8e77168a0f0c113800a84a31cbc00a8ea110b20acc645872f0dd20e3c15987d90e8e2a1458582e905ce03ec07b8803164212ec37488d31196006c19b833503ba09d471187490e9a29dc3ce87cd0b8a1984388805b0d3908d600a8ea110b21cbc47286e9071e0acc1d7823504a2128c28b8531088623d4426882f01fe034c3e582e9069e2a8a251c0151d42216411a83af0e5e0ecc42680d30f42200c59787d9058a0d3c74786fa888723941c782b3002a145c29888f5109a172c6e243b3862e0eca128c2350e5e005425b84b9003220bc28b85db11f108d600a88930a4613a2022c8e50132011411a88e104a236844844251813208d4470891112461ba41c782b311a6232c361889b11322edc3f98747150a30844998aff05d20b9c49f819f010a1f3437482b3071e0944013801500520b5416b8307069e211c19a81f70946090211ac603122200541d7844311160d54374838f0566234c465801b0d86226c44c8b770e861fcc3a38ccf04a230844998aff1b76348c22f82350b05110e1d7835512220e3c15980150886145c291853111ea23c442680ff01a6) (ReplayFast.packedGroup 6 0x19d45274ded80c2005c4244deb80c2005c4484bc980c22f226edca2714c209f451a4dd98f2a20e26c0c3690df9352632e8ea499d70fd42734ce9856612aa66fc0c705a532be32d8caf080a30c266ac5bb0ace1832633c0c9058d302e2e08c6a980713ec57a8be2970301045c08caa978f147421b4ba381a60bd41624b898b8a2fb2546c0e9131f0c3416a498b860e0b424c3c6490556065e0cb887293071ca46b1497f873e1c624bdc2ab05d525ce1b486fe92df17145c4496b85d62f1c10c483b855620ea4b3c45f1bd5256e2b186109227319c2d348d1897e172c60b45718ae615c4549475d85ee257a199c4b7164d04562c086f2815715fc1f584d08153017c40683ec814b1a541ca8c2081371a04549408b96861d1c5d140898d463082043c0ef05ad01961bc86fe80c301940458449130625fc3ae898b0666261c05580a50112021c66f88bf00c2158408a85591ae602a46ec88d112e6104c3a9896b08620fd44b786f70ac6026c4bd48d18eba262c66a80610ac2045466f88bf09d623444bd891319d2263a054c0610ac202a23a9cc2b195d04562da896700c2158466f88bf0eba262c37b87250ea5018666f88bf0eba262c08a806111a225ec489898f1612259a489c065011611244c18a8d18d523463ae898b1806302c6c08dda81370ccc4c38065011611244c1875d131602240438723131e31ac04d85b50b9618946a44115811613ac20981151bb20ccc4c3897f130602ac05286bf113622845928abb1c5e25ac21883e507ea31d44b741158666261c4bf864d0d7e228455d889b164a33ac05689830eba262c48988d10d0e190c0548061022a38bc203859312d625bc63a866708ba0fb44ad880703f21cfa054c64d12fe0ccc4c386bf11422aec4c186870c8a07d431b875d131602a405286f70dfe37b44ad82270782259a6f6c64d12fe0ccc4c389830d0e3a926edc5b50ea71d4c4c74cdf976e0ccc66f89869bb325fc199864f130d37160ad834a9033206435f4dc389722c9a6ddcabb1182316a6d9c4b719b931261a782ca8667260c1998c48995b056c2ae4333995a0ccc4c186f7189136863288cdc9b3b0acc7214d8192e617946054d758fce2aba671c4bf1aae232a63ec2af1c59026e04d897e88771ad4384434186821bfa053c13d027e02fc087409b89d6244c05580a5013623446ba80a71b02226c4508899164a2aec3a38b4318fa25ac6ce896f096e384427a83fb080e1024671843507ca199c26a895b1cd61a34387819d087531f62028c7c9b3b0fd46718c7d8d1a31f26c0c4eb1aea1afa053c4eb1aea1afc05388989aeb02ac052808b0c9a1954673896a814f2b5c3a385c112f6021c044808b0b9635cc05385b5015618ac2c4896f096e16344c586dd0ac2174c2ea89130136234435f8b2711360f945928b7719c6134c379817308ba09745498a770d46192413d8c209a9315646b94d4581d2138a673c413086932fe1b78344992b27cc67c89ec99170b441b6c36b06da01ca138c27109013226379867f06b2309263ecad70c8530fe18783110095306628884e097ff13146ce4bfd8dee08945fdc3710df12eb62a88547033205ac6a24b9f9b861834308849b02de2a525c3c741056a1d124abcddb0ab521364ab8017109923f6252857511f92d1e0c380ec967b272c4e78651080a3344598c68713ad2c463d382e705d207fc07f89a28f4f28bc3d389e491930f644644007800e2c42462c00711890e0600383809617001c5c34a75800e29d201dc0070075023e003808e811b001c0464039800e00e2048c007012100f6003803c92a7001c4a945a3800e168a112c00704492b460038bfc9533001c5984933800e2a62039c00700e5248e37385cb0e110aa629480ec826f14a409b426784ce0aa248ac17d02b924461fb84e6921319740f78846905f001c4848adf0e4a221c3988ac506f2023401c803d0122244442186ff0ac2248c43f8689193222fc67788c7122a20bc2fe85bb0a160b4c00c80c7097e318c634889301d22132491c37912120b4248bc64f179d24464848adf0e4a221c3988ac506f22f441698911117e33bc37f8007018e0234675856103122454417815f069609842d18e8d112524560038ceb03e22a62488c6ff10fe001c675868918d633642dd8389105e0d141308a9892132b7c3988ac50e4a221c397888b06f20bc418383090772211c32e86c711321d1c48888430dfe001c5ce808d19d624240bf815f068a2a6413082d692231ba41c78bbf10912426003808d031203bc2c9882f02be1b9c2dd8b9d1266210a482c18107a524060c281d28b4f0bdc15585a70d8111ce2398b3c912b001c44a48fd8b82183247cc0fd09ee065408e48f590321352478c5cb18d523b620288e9897e16dc27a48e58822142a46cc4bf11b1238634b8cd891bb125c21848d98b9613da469c5230e4e1b52465c6e70b961c3241bc4bf0b6e13da3fcc64d17a91f862bb8c748fbf14b421947cb896e13e23a6c193032a1c323a4c6df0de51d0615b84bd06391bee1f38a8a8d3b0dbc16b44ab8dbe0c72251c56d0dc21bca1d9c4b90ada134a003c00711d10e6625386b2838f144c27240b588f6190a04cc72d1ae1019e0f38e5880571c8c6b840298d123362013c70d15fe216a00dc6eb0f4100560698837183d002e36a86d10cca0c6a003c015000e)))) (q (q (ReplayFast.packedGroup 6 0x27c43768a589f6b0acc7d9c4b718d90e16037807107093ec645f8bb71f013ebe7c88fad942e29645298a3513523eae07f8ea09f531d4c51a4fa79e261b027bfc8e1194233e236fc6df1efd3e9648f86e913e13e8e386870b0d1a3dd27d0c9ef13c608744ca4f7f9efe29827cfc17b02b93e763cd89e113e627944f589ed13d2101421d8c5c9f3727544e789d313ba272c21d8f929f331e6c4f84c57946e295462b8a189f2f0ab45d04caf894e32ba7cac9e113ca27ac71789ec9f2727544e789d71c5e272a7c8c67514013e3e52b8f8d8cea297247ac8f50d7d03c609d813d030203c27c5ca5d14b2270c5298f898d0e3522774cee913753e1e33a84b714613dbe7b78a369f0b279425b89e29f07305c5184f819a661b027bfc6dd0dca29627bec3091b593dee2bb84d09ef30c3c1684f7794c228d42e08a4a9eeb29142e08a2e9ed33da451b4f73942e298451a8a591496294c7b8c43b1c5d3dbe5268a19145229542bb83ac9edb13dc07f8f6b8cea26927b4ca1914b6398c52a4b038dca2c0a36fc6dd0dbe296a7b3ca330b8229227b2c2a504d53d8e5ea870c9ec31bfc37b83690e710cfe19f86fe9ebf28d450b8a530ea629627aec9f913ea27fc3a98a009eb727544e789d913ae1d4c4e54f59875e276a7abc2ab15113d5634688489ea719d473f4f5183fe30ca7a7ca7d05cd3d3612e8a949e97294c2b68a3a9e933cbc2f88cd69ca30e2c72842d983de0c1c16c4bd386062f4a2ebc5070bae14120fec1fd0d3619127a3c957113a1572427c4e7018e213a78dc07306ee3c6a7a2c46b06ed0aee15d88029e871f4414f4f4182da336a6bfc0e9038d05160a28d7e9e7f26a44958a4a9e7b19744dd4f3b8cea27b279cc6811e6f19fc1084f358f2e0532799c67514a53b0e2878ec281db139445d80ec8c37187c30d84e097b719d44ed463381a6277c5ed8a048bc719d453044b18c66178c2584f318c321bda797c017110d3cb600b80189e5719d451a4f298cba26f2793c75f008d38d62b08e349e4b38745294f2380e60fdc2704f218cea284a78fc265054d3c767838a3497bf149476984e28c272f7c3094045896e011435f4f1b81ca0b4a78cc56d0a9d0dde1bb837500e53c5e25c856316813c5628885029e270bf44cb4f118dda1bac4f34b038d2e2c0c6284af98e5a2be22b8c063139d15063978b0a87271ccc36a412b8dde226c44c8b770e8e25dc2b8812b0d261502095c3930d021bbc0958aff8fde32222b8c8990e8e25dc44d8b770d021bbc3868aff0ba21fbc53b857119113c3e3928b0a9e1b1be4392879a9e170dfc16b4f09869606bc0af4f078cea28c2782c36706ca01ca781c6ff06e70dcc1b880729e0310f454a4eff8df20dc42d14efd8e321c6c1478495002d30fe17882d51a652c7e29e88af163d01860308c3e991701846454bfd80c22ff2745c0611d15001e0308006870301841c04b0b80c22c2a53ac06114e9005e03080168b4701842d1422580c20892568c06115a122560308894980f01846034a9980c22a62499c0611265012e030804a809b01840264a7f80c229fa039c06100e53bee12e835e9df312ec25e8a7c9def1c945c24ef59482232c5304ef380c216542c880729de3060c6d64eef9ad629c2462c0e911893bb63b381430ee530f603085f30bea30f2775cad71d8d3ba60ff8a449dcf18b4318846909613b9665e8abd05d13b8e03085e519621c5c1d38a7f0a050db6030836c918b01846d682d5118a09a4770c18b07093b7e281850b0a3a042a76ec5b5194d3b6e2478ed98abe2c8c2ac817f82fe06b276bc0bf02153b561d28345051e1c7a24dc4030936108a769c0610b36167c0394b878d6e2e1a768ced114c21b845214ed18dba1b9c5204ecf9d9e1be41b7837913bd3b3e37b8ecd0dde1be41bc89fa9d9b01842cb83810df13b2e030872f15a13b2618a81a488772aec46088710f561a342e0843b182d3b1e0ff86590c8d3a862028e2f198a13ea0d6c1ad1d413b160db8ec09d87103c2814ec1835e156a75fc04908613af60e78630875f19d44eb419b8a9e151c0cd83ae9d7712dc75cc2b31ad53ade45e8c989d6b0e3c15982ee9d6712c43144eb18f36271a757c51b1c593ab628b850297e714c418b8bf29d570acc4e34ea988ca1122753c55f0ab205fc0ae4ea580da16ca750c0c302b939e6030871b1cf21c5a74fc061002e00e2598cb3113a91de63bc8a1f0ada28e274bc10701e204fa14ec5c30539120e230855f0ab205fc23485b288c3120c23084b29d271bac747ce431979075e0ea81d70302012409d4e87852a1aa2551caa3155d39fe0308017111d39e60d98a7e9cef0f942194e6f809208c201dc061007531b63298e928013082c0044bdb89722f6a10ec3030439018e381806280f70af403d46a7855631b2352c06102f601ca2d6c6a5012e1a9a2d4c5a900de16b2733c6dd1ccd182e6bb860a80131c0c0044d95806a36525edc2ad17b5018e15e80629bbb00846ee44a18dc6128203dc70300f5369e3728da6853b00cc14e4cdd8caa3372731c6871b411d4e32a87529c3f0ab470f4c6d85ea31b266dc09f19b5084647f82108afb1b8c2be4dfd8dde37f26a7c3df1a9d39663758d8c9c5f19447174473814611ca380c6e70e012e3601a8b8c9a131ba46844e498a1a3492716c48b08212e4e0618b929c3b) (q (ReplayFast.packedGroup 6 0x162c809512d9c5a142a895ce9f11c944a64608708a24f0d6c379512589c2139c0748538a247056c55980e322361644890c1f11fe5447e0ad83469d4b01c4752511d8072142a88dc55f08ca0db488cc34706960a34122511794a2317452b511594320e645265113871e281a888c9b7195228ba887ca1f094e2822886ccb10c4a405a7d9ca1f13763ecc523510b86da42c2884c8b1220f327c7e5510583fe26d2881ca13148e293c1d68a22a19b27844f489e3075a27aa80ac6bf11321d1c63c9014952f0dc454b500d9f1e433480651018aa6098c7794e918e520f4c7488718a1ff19d47f450d1a1a2291a87ec363061643ce1a28283079d2f567c78bd518f130ce619899aa127424c5004cdd9406298c3608899168643cc8498a1914aa28dc6e98cdca1e743cc50950938dca424c64350fb81fe25ea87cc34f04d541ce1b2824320e543de4fc89f721eb32144cb50f39446293c51890f1896e305a877c2fb136130265198c09117d325e64b8708a1db293c52d8a131462291c875d02d0876045a874c67514621a9c4d250e79bd232b475150e5896e369a871ca8512f5438634390df8dca321a86ec9c521b70aac6364c0f981e43665879006a1af0aac7474b7596ea23ba68fc36d1a3e3fca86ac3f71fe5434e3a9887ea1a315dc51150cf993e19d4803408786c62f6404350cd8d7e226c59286752129432e7c38d1a924f025c49350c983fe26c27eacfd51451431e03189d5135a264c0ff868d05f20e3c6528c98a18b3264861c8bf0fd22ea2860cf911ee542fe65489aca17b328453050bba0763d1c44e90b9812a3e7a85bc5311c9d42d665390b394263f044d9504da09a288282ad055146941368268a52a1630b5c168831101dd334e3938cd2a15f247c37950ad923e42ae85386f2a153405c69084930821303e5298a351496303c50b50a79ff6277a852c6f30dc627844f5811713c9428e7c88a04a1431cc4501508fa11e1afa84fc6e9213b383c384509b940e277c84cc063139132867f48ca11bfd350607f8ba898af350467c477793e629544e28dd3056607fc62b8776a12f14946a2509594b228c452387e11445424e34b89fea1231afc8168fb711321d1c6ff870b071e3cea847c8990e8e423664c89dea11716d45ea9089977231ac4f6508793de0e3c7bf508594be420e52d8a551f122712840c3031ed541fe4f6806313ad41f60618038a0f719d45024c579576315a83cc9f113d215dc4f14f95a05a1afc450889915761d1c64c8f949ecf3d9c52f50779fda297a6e9cdd3145141268248708a0eb144c5c9850aa0e70a84135507193d241be2e089e4a0db023c6f5505793ee415c5024199866a06640a7506b87fe29f2834ca45022e283a833ca2f18d2268a832ca3118d2269247ac9a5134631b44c8425784ae1aca341cd3911ea2c9c2ba8682a0c7287c51689d317222682120c33b066e09dc120503f8dc640fa830c9e520aa333a7e6cfcd0d7d417e58288dea0bb3f044da505b948e2a3c5224905830e241282ccd7712f1415e4fe87e113f1415651685771435414e44e90430be61c727d0cfa1138d23d647a8175164d41466b586be824b0494360504f817e00e2826c5771489412e18382d4a0931a345dc89ea83ab28d451389db172226a209bc13702760c4c0ea50478bb6140a822c2a3079d410e247889ca0831e6c4ef503f86aa0cea81ec507017e254a81dc5592066157281ccf9f05ad40de51a8a53182e285a755c2ab1d5540d67a38e5f206706c47cf5031871e27c26ffcdff13e140be00b815ca05b1a343448a4ea057329c4fa502986160b4a813c28d050e09aa812c58d0e721be2811ca310b82291a810c3ab1fef06dc7fb4f57949e3d5c4df501f9726142280ecf91200d406e2f7901714fe1c5a80cca3513b620ec4d450178bde140a7bfca5f14ae27047bf8a5097f72fec49945718ae228da5e1c72917852dee5bd86be95130bec5444c11938a277460889aa9c4b297c50a8a491c4a1c3280aca19196a2932809c58f00e5404679d900f999e0eba806ca27066628d2805c9ed0cea27c2804c9e501fe2652803ca59142e28d47178a529dcb03fc7725005852a1c5a801c9e31452018c4e650018e4a2b4275ec72b1d793ffe39587169ffb0acc6364ffb86aa27227fcca89135d3fde04a81af113a157a7fac72f1bc53fce1b682d69fe33a7473f4fc595663f142ac4fef94be3f0c3604fed94b6286452a8753146d3fae1bb8bd69fd329645298cf9138537de6fb86f29fcf27cc52d8a29138a277452a8a37055a3eca7dacfb5139d3f964f68f8513d631b44d74fb5938e275c4e689ad1f6a27527f1c50b0a06147c5c94fe188fe298264ac9eb192a26ba54dc3b915353f7e23183f88f4f1e9c4db4fdd948a291c7e089ba9fb70ddc16b4fd993de276415683369faf27c4530806313b515c62b889e49fab296c50c8a3714aa101425b868719a13f4e00088d69fa3288c50d8a0914423eac4cd4fcf8d8e3f364508abb1f9728044fc89f51c5e27fa7cccf991f920ebc0318f3a9f931e6c4f94b07960e238a7e3ca0111c227fa7e2c09111393f0e17b89dc9f071d1c5a1870d0d6a1b945098f83149d3f060ff8a8e9f7f298c5014a8794be1afc1558a869f7b17cc2ac47898f123eee37486e513d91e263c489f29f7306b40be86fe9f3f03047cf4fb7958e) (ReplayFast.packedGroup 6 0x45be1d091511d3d453e4f88a27229e28d28b6ca27146a307c4ed516ba002280a1d3c3a7226602328b3c899150a226c75d9167096e12aa8b4c4650abd459e4f191051a5945963d382fb136d30ce5109105186540e631b90390ab5458e2ad84e7035e3e7a8b0c6ed1acd3aee5118a310d7e3aec4f644f191322a144508abb11360bec0ff82b309e1341e34c864705660c7426084c3158229f42e18d06a2bf1304850c4c321413f664be8fd912d145760818d94a2b73a945ea42e38c8e0b8c4015159a1a229628abc6ed1ade27da8aac3a90e3940be8178c5ea2a70acc19b51518bde06cc0d7912d0abd453e25b82b310054536156884ea25b10ac896514b8ab63e7c2735149874a0e9c6f54e2580da38928a3c5ef0e2d45161d185f50e39450e0838038a28312dc4fc40f180920c4c28e80f08d5f182c70841198d221abc08c8a76a27f0aac777513d896e369289dcdbd1e8d44e63988d70922b156c21580c31229447e14582089b4b1ba488b8da4a237101c56051178dd23592837d06f13f93d16259842e9d9b3b3437b4235846a101c53e82ea90a735fc6a28f451ef9161602f88530b0930be17b8c2ea22b06040c182d2a143080c39f4d458a52351284bcc250577378415d873e9c1306dc704428d851a0d1a849ccf505d94246782839b07a52e965d2889aa11727fc35f88990e8e349c50050879422284c693c6e51a4d421649b86e913bd41ae4f482ad13a54096051809f0c2d408e56086469fb3028c04e8971080a108a7eac4051a25310e26c84d101aa310a7cac9d706aa27b26e4c091089134d6449857715893126155879e97eb2ee44f44ad1802e211a4c5c3810dfd21663748d348fa707fc10d46b1806a00cc323411586ba0452276c5811cfa1bca1d8c47907610f2623d84ed07c2102a1b8c59309ce1bfc0638c48837b139c2948dbc828f27ac34b89ec828721641e4814306f2081c0a390848287051c42c83c914aa296c3438ad10e62293452f8951121e263432689dd06e227cc3c48fc9055a082c3338a19094e1afc44d88a111461fcc6498abb19ca19dc88a8257197a2a3c201826f053e1f443e987ef15260d4c0a181bd066e068430a43c9828e281a1bec0e309cd051e81683710f122164326837d14a227bc8438a5705660e3c10586671932285445f88bd1182327c3f98c93222e191469b867707fe100c102814703de26144a48907111602b43a286791dda0cdc1a7898b0791051e10289ef130a252448389d914062b443988a49094e1acc12b829f0fa21f4c3f7873f1526051c1a98fd88793409437f437d86fa0dc442c864d205a0f2437f8379211d0f262cb89330b1a0e040f886f90e723f6c168882f05e20f24060826b0492025c224855f0b6a1ac4844437d90b20dc46e48667205a19345fa86ff1faa0df47ca501585fa264a7cac64d2116156c0d686670c9a3e5489685589fab298c358908c97eb1e242b085971266163480a81ed0b6a3e5435f88990e8e221c7ea8a99054a09ac1248097012610442248bf49fab0e3c4ef4dc9a05a19347c08dc91e91216642c8fe09f6316042bf8c2490b321647c7492f85f624ba7bfd02d1b913d264f58d49135d10ae285842b0a0921661b8864d2121181e42c8ef30c0d38960758fb099bb40c45564c098b12425a5fdc2fb135d2dfe1aa8c0c950f427436e8a04910f40b438548599de6156a3fcca17141215dc507468397f61bda1b8c7f90c6a19343418637110e216433383710dee3d8455985b50bb6186c7ea43719432056c0568a5b14aa1a1c52f890f131a15842cb89330b1a0dc41318a4d1fda1be41c4902701063d2439c8cb5114211bc1978abb13ba3f0c5438a8f0c86067c8354859a10a1a0e3fc864d205a1a0c5288a5711161b940ad88590cce28545bf8f610ac224cc1b882631b8a0e241198cd91c4a22f42da87630abe10e43394b7f8b1a2acc2da85db181231aa42cc15b21423d844998f7f04c51a0e81687f90de219345bf866719ba3d84499859304960dc437c8739065e049c35f88a11132324c55d874710b20e2466c870b0e1e26044818a4f148e21fc35a85c50b8e1a0c3218645015a0f6453e4859868e056c42c4cdd96fe1fe431a858d0dee2ed43988667205a193442c8ab30b6a176c30d8cdc90b3216417b90230b6a44da5bfc6370ff219348498f6112660dc437c873916fe20bc5e8815b0772098a5bfd02d22360e246998f8111321d1c66c8b7ea237447c8985093a05a163437b8bb50e62424c5599130a143163485086f6a1c302541d550938b6a350c849502390fe43844244f838e8e3e0c7ba88e120453d5e5da81f112652dfe7ab89d68ff33f8436f8b7f22363e3c36f85b50ff231e288dcf8f0c6e446c1788bd1191601c45ea8890a23740b432686c1223622643338747226e1c2c1c49132a2371b0444c87470e160e2489991309f633bcc2734bd582b6446c5594b7f8c9a3ec43338bd51f1e40b436f913722660e245bf513780720244424887f007a023404788670a1644da5eac6df0b6a2f5289bc7531e5944d665e8a589f6340b436f864d1f6244c489985b518f222fc5db8f811f1d44c6898888aa267056c5598263068e157c7799013031611942d95131909235244234fb1a05a1b7c7d88f8e9eff0e247bf4fb187123ec43854f1b86123c6a897c0171115340e55d8d02a027))) (q (q (ReplayFast.packedGroup 6 0xcc61248e8682bb057452b83311f1905fe2ac817f0abd189607f82f905d50cc60ae916b028507f664f864882c73814519415d82ba050c800863502c61a1446a891503fa19ac472855b131e18942ac84391f3e05043268637187e3d2462f86c713ee226c4508a010ec62aec376867322220cc46b7498f82c623540a188e502ba07f43358635122a1a14800864d18a6235431248e583fa19ac0a1815d0c6a058c46a89150d0a400432689330b2e16644728c5303e20dfc4c74c539e92350c7c08eab11422aec88891571401263e16b8e0b1f3e157a22bc9b5136e26fc22b89ac925f27dc4e48cab132d07f60a1815d02c62354800864d0cce07f42ad8f9f125e314c0f7898e83fb050c0ae866702c62354800864d1266165c0f681fd1c16157c7cf8f0b18a5382e247844883fb09247a1416382ba050c0b181fd1c16156c0a090010e3e0e247628f9f18bf193431b9039187e0d3c363889b0fe6277c62f8a009c1719347c0889b0fe6156c0a090010e3e0e2437f834f1402277c3768337055a27220fec14302c605742ad81fd0e3e199c32681432002314c0f78ec51f3e263a65bca31155e26924c7c98f1e263f3a62fc6ed22a5314e5318fce82c705740a181fd200224cc6298c5f06fe07c48c1871f05ae0c8c0b180db0119317e0a1815d03fa314c800864d1f02228455d89ff13623f045004c53a00219343338fcc83fb07f4497c55b0ab23ee489641fd8286348480085970b3207f4335849318bd07f638b86f5126640040f681fc922b164c8a548e58492317a437c687145d07f64998d2103fa058a312c9150dfd07f68a88d2082fb09a40be807282c7409c1d4415d82c63e2c629814302c619ac0fe815d0f8e3e4439591791f6e193438d8389125d10ae3958f9083fb050c0ae8fff1f2106b61568b770fe6404471a8ba082c7050c31a815d03fa235421586850cce3edc3268625121625344c48a5313e2285c52c8a270ea6020c51a889b11422264124876315763a1c33b8cbd07f60ffc2858ed9221a10e42ad8673035a19e411f8163212d18960fe88d50cce050c0fe91370c4a3edc0ae86350c9a10ac75d462584922bfc47241fd8cce05740a1864d03fa294c52c8687142e1c5c3a98083146a228455d864307f6142c80b86250a322e4c2ad442b8b12452a0fec66702ba050c38b871f0e5621bc0ae83891f6e193489b841115fe142c147842b03fa06bc760855f0b1611220fecfb703fa11242c58385207107f688481fc90df050c0ae872b09270254705442b979e3d6c7fd87f511621bcc71a8f96851f27ac4f089e50ea627b2124c4931db50576326828f02ba09247c58fb71d750926124886f051e19ac342842b22622bfe0618cb70abe11942ad415d849221bc3548093051e19ac3428635229616448ba844902b921be14782490c9a1afc44d8f8b05272ddc24780951f6e07f631b855f0ab23e7c2b086f3069e0b5c808415d8c6a19348a5855f0ac216540a08f9f02ba139405685290d7e226c45088a3176e2ddc55d8ce50526242c4c48a531496270c52c8a35135232f40fe81f91b2a170c72280fd037e1db2149c5910ac23e4431b8feb20210a3e12481430c9a199c57f8e87051e1afc4508abb052646048034293a26e1044854886f0a150a3e1248aff0d520a24149828f0126199c7db86350c9a452c2b08ef303da3ea47fc8a531496285c51a9007094e10144388abb103e228421186c7007e3a527fcc1ed0c9a1afc44d8b7721f21bca7d4c1430c6a452c2c886671e8710442248ed895ff199c12481430c9a124c2478ed915fe1afc44d88a116ee2aec80387f91f2218dc89b855f0182412c8084aff8492124c0a1848f1db2025c04a86670c6a19348a586bf11422aec80e917d200d06f672e81bd0ab5106683089ce8493092420c86671f1510661248a5314b21a1c7db89f10566292c4a6890b0c9a19ac50b820b094e106451386bf1136228444c831d19262aec25d82570d662a3c69b82bb04de3d0a20cc249142e19ac52c8a531f5218d40a187171a421cec1de83b522c60e848bd8ef2849319341248fb7083245bc75d44198c9a10640a1915508de45fc3338f491f6e09243268ff90d7e228455d8fdd1bee0d5c826900d125e008c1c6838b0cea26044a28afea09b3f7482691590aee4172497c899150a45947a4892f0566459c70e4f499e9227ac34389eca30718dc1684ff9812a1c5c690842b081e0ed41dc8389202e3b7c28e80c3017e343c2ad82d30ac23fe28bfc24922fe45bc8c0517f849245fc8c047f98ff241548268e2f22b146067db864d1d7719d475d517f8286455404b87171a420e241de83b507723edc32686bf11361fcc3358637226e082416882271eb23aac0268107225a157c0a08ba11e75455604b80950e7645528b7c1430e2e45bc39d42498286092439d8716849309240a186350e3e458c1d183a10b2a1644817517d8ac245f4779516f9a4245bc8a883a1085644aa124c1430e2e050c31a809522963bcc2b080970c9a1cec8be86670832025c38f8389077a0ed4497824903e23fe68078eab1ff227aa8bec64d0cd607b415286bf11363edc5bb86f3069e09228bdc1ed049309241355179a2f21c6a88dc409223545e614a9151085629fc76d8e9ea2ef1cac50251758b22165462fc42b035a317a8b9c3a1074639fa8b8c2a50799) (ReplayFast.packedGroup 6 0x29141598d5715c53e2e0ae90a3002a0c2c7f18ee1180e3dd408884b70d1a326445f88bd118633bc4638b7719ca3e2c15984ab148d3b861858fe314523b8450d4c4b8986312a7c5c6810aee17045c5857d0d5d3dd625b891f1eea27ac4f489950b821a3469d87089eeb12dc7c58a451eea419c57a8ae29f17247c346906e9dc3278c51088ef12da287c71a8ae30b820acc45f88bd0fd2231c5bb8d591dc23cfc7018a089e7f1a343288f8a9dc324c4477899b1a2603fc634840721420bba603c15d214600541858fe308fd2cae33a90d09547268484989a4802b428c0ae853d1d562cac3018d8b002a27c4529890b1312289c51a89db135212dc17a80ff180e29848188ba915461f9c1a88353164a307c0ea845b0b0900560ae8d8b1d5600545178a1b13ca273c4ce835501a60bd416287d90e8e2a14770873319a62e0c1c487a69dcb1a3471ec4b70ca2390a5e6c91f144228a44e68e3513361a3441d8ca30e15005679d8015123e05745e6815d1b161ccc7558c779706431a5e6cd8b0e663f9c71e83150a5a1b6a00ac15d1b161ccc66987170da21b4c5c183b70a5a0bc46008685179a1b8c1c48eab1d0e3ed42448c7700292f367cc89ea802b0d545e680151f52268a5e6cbcd14412a8e06982f515452cae75590a3165627c45298a27146a276c25b8c071b0f3b6c79f4c078e522e0c7db8a5918da270a595cb2b180d317e3469060980f3aac603909b13d5301e6038c5f145d301e68d84b708fe40b464c88bd16ee12ac8ac900e9657428c0ae87290e361c5c36886d31706301c1c483a1062e14d418b804b05e21a147558fb70d523ed4244843107ca30cc59583551fc930ce51789b70ca63b92595c31705e22cac25b8d8711e92cae50f8c33165637da84dc9e913ca3e144f9909793da424e2e08da698bf41544e78a3718be2dfa71ece3d14a941be25b90619b0a3262770cde5146d16ce1888e0282fb05f42ad855f1d4a11942d98ee103120b4a82ec3191c053aa62ad8ea90abd413628b85051d5a1c9c73c4d8b8e6614c46c5503987f6125c2164777880a1dda71ecdd3143228dc4d584051c7940be17a89969fc71ca43694f3f94c228d47bb913c981b36143844385a22e22f20bec0ef05a60b541c2817c82f709a403940ef818205ec0774ab98d722ae41694293944e278c6068a2882bb057479f82931faf1c848008ff89f530ab425b8015133226943768e429f3b27944d789e1132a101425380411b313cfe0ae829301320a4c0ae8ecb0cca198c6df8e0b0d923b348204dbf8cc63b2c332864d140e27fc629d02d18a622fc42a8c9920dd2e863cd89ea916f36fc268462f8dd212dc5a6429b8cca018a149cf2502ba193431a86630cca18bc6ce829b1f9a0a4c50b89c3146a1014502898321b23cfa3e7c35517421fd43e78c9f116e42927cccfa913c13b968888abd0f4d2f36504899b144610147724401880226cc72189b685370a6c0ae86630c5e36743268eab0526289c50b8a35096e10145e6429382ba198c149862e979b3edc7478a588c5f18bc0ae8663179a0a6c0ae86651f3118be0ae86650cc618d414d864d0c5e3f347ce462f82ba199414d8fd7053605743328663009e3f8c317900d213518be755864d203a40bc801862f0ae140be4f989e10d1a3ea280eceab138e431c4ee500d8e6614c40e783171dce0254053462f86aa018c6088a19138a18bc4d54e439c86045a7f1cfc90f3615c44f490790b8243327adc55b0ab238b47f142918522082276dc68d14c138968b689a88537057414d86351db6403476d815d1c4a1b2c1858ff89c4b0a6c77986350b22389480e80e31ffd314e64f8c5322213b6e0ae829b0c6a3f343318edb1eb60c2c8604f5b853618d47ad837d011a452a7adc15d053618d47e685911de6407426e86d51eb61cda80ec1f105a9403627091630d921c6a7ffc08d0122023c8174ff98e361c5c2498e869e8b00f40488f449f9f40b43438a5a9f9b162429184e08537057414d8fcd140a1ca4185898f0e361c5c8b9848f0c6e157c7cf82d49f9b0a6c0ae8663052736741494f5b86ee460a6cecf5b02b90a4e0ae82930e523e42149c15d0cc6193433287170d0a1c6c7438f07052621ac32281ff216638bc4df477783fe3b0214dc15d0cca193485e877702ba1994331864d033f3f840cf8e5b1f21067e790902d0cea27b44a289bf22b2291c6068db5071e0acc64c81ff06b222fc46088c30fd2327c6498ce505de34b432486b3194e185c0cf82f908060a6c66d4d999b32190a3bbc15d0cc61ddc5138a35142e401c7b984b7080a21c43d58a05186a42dc4d447779f6e057433286630c9a3f343bb8fcf1b3a282a7e7cf3b0cea26fc5118a3114020e3c0ff84b7080a42dc76089a49f9b19d48764fa993ca3e144d78995080a07fc61a8cc50c913e5e08680c49f17327c08b8a1a9eb7382c36483309e87393c5024f0b98d21aba76dc5111c153b0661a80ff05f2424c4224e3d856638f275dc7ab0f413a564358ec6969b10145a648e5937628b450f8405096e2392200c401136d382e70585049c8b1624291863509c138d61c789e2979b145c5e68e0b8a0638b40bf4d9d9366284c50489e1096e367467c4c5f946e1a5c5184c53993e30fe08b89f48eb31d6463143318e2e0cc438d498f91aa451248ac2f313b123961598e431d8d)) (q (ReplayFast.packedGroup 6 0x2a946be8d87062e3b2c7c5d0791f15361e4ca8ecb20f2313a6becaa508ea16d476584b71b0e41047da8a4c954b11d42da82bd13c628a4374868d0e1222fc79f8a09200606ac76582bd179a289a23ac4751d96402a23ac5f3209a16d423a8aa519a33b2c78e4aa59d96391c25b83170e5241048b98fe310da1c6432685330d0a33442028a1688eb17d42f985b51d960ab43948aa5145a28d482a8f2d133a0d541d080d3199e11d438c88b103760a243b88d7d07a92a9625b8aa5135230a452c4aa5896e0ab4371831d107a4104552504d9d9634aa823cc1f1355410625b8cdca06b31a44d54fe7802e224a1fcc9df13ee3f9c1fc4385870a281a0d5c533009219a424385ff036a06ac3f14385870a427a1fcca070d1a0fe27f3c98713ee3f9c2da903513f228144fe87211baa27d46aa83aca07f005c4335035930e3f9c4fb85b5140a27e43908997175f1a9c5d78c4ea01f0c645b94ffb8d0e288a7f3c9df13ee450466e89fc9faf13042038962930f261c7eb9139002a3e3a629c2a503da314a134c2690c793f961f980729faf005451289ef1fae261a7efc0d50af2134a7ebca49146612dc5288fb999ba29748008a5f1ece3ed63468da49f4b03542694c898d02322209bc049026d338e3738ce29e33164c78c4f4f8ca63f02757c4b91d5d1fc63f882250ded35de174810302023d3a5cfcd77173d08e6375823899131b8c64444f18cae13c209bc529026d3d1601b8f449673102459c4fa3873643ca78cd0351bb9002615e80089db30e6c87e4d1f80e2347a26fc4df21752d5e3738b569d5f1b8478c4c718ac631c2737c5ef1db13936156903e9c0b14348234c7d860231f26eec59309c10ec622883b09a7b1c0c7d24d3b9526309453b82010e7d337615685770dc639346674c53862639ba551c45d07d9261e00a8a0284031a44100864490571a3c53b469b8d36081432244838b82349a120c0b104810fe64fe89f90b8244f20cfcecb140d005655180150a3e1414281882b1c15005600a89870e5e27fc55184830b66057400a819f130e1cbc3968483140e0fe466e81ef1bfe314a66ec5591fbe18f2241c015130e1cb4397819f1d56281c2418987002a1cbc4fc8987002a1cbc0cf8a07205a326445f8eab13ee1e247024aa387f20054551855b0ab23ee45bfc5051d5e142a46ec3fb11b92a8e00a89870e5a067c5518b7f13e52a8e00a89870e5e27e40cf8015130e1cb43c4872f2226281c7d188bf118e27dc25b82b319ba2a8c4d14cdd81fe09f44fe4b8199e20e025bfc9e913ca3e144ca89ed0b8234ec605448393d627a44f28f85212d0fe600a898712661bd424183f9062207c416843f98906261c00a86f51266165c396815d03e218f47bc82d105ae0fe402586cd01de157c230889d091610d2241c0151266261c2cb872d0e5e067c0ae848320820c640f6863d1c060fe2241c19f130e005449985610e5a1cbc3c4815d09062dfc0f6904096ff18f45bf8ab4930f00546b880150dee067c3c4801502ba15844998ecb0df23b34134863d0da22ad428d853309073aac4ef89f7222627e425b831d100622f44188fa309a626ac06989dc833f3f5c00a417d9a7a286a0a3ca07205a43144ef4015802a051c28b850501ea057436b8b71209a0bc4502847f1f523cea0a3c01502fa0bc40cf830b062a0a4c5d081470a0a140c07a83fb1d623f243cd868d135e07fc3298986828f05f40cf801505260c5c18a830b05e2146c5d08eab028e29844e18a59142e196466e8abd19f1051e7db8ba11d563ac47e4879b12c2278c49289e920f226544f689e1028e26bc06981ff0cb22e04654886b164a2ddc25584d916ba0fac6ee42938e520cc20cfc17d002a05741498061033e1b3428285030906382c0bf8e17081e22727d4c38f21863f1a0cfc17d05260c3c00a815d0da2146c198819f14a637fc85e419f852600540ae86d10a360cc40be830f033e27fa149c17d002a3ea450282930d9a382a149cfb50a7a0a4a7dac33100293ea600a8b7f8a361414281882b881e00e657f8038852720ac4fb417d802a057436b8cb30a3e0134149817d16fe3ea45298a170ca2301c85e4fa99c3a05f400a815d16fe0a4c36b851f19660134603819f833e37fe32886531365301e0f78231045a0a8c1044b7f82ba1b4c39b817d852600540ae86d70a3e1b4c394817c852700540ae86d70a3e32cc6038fe31fc240b41498a53144e276c4d48a170ca2294c52c89f1055a26244a6890b1f6e37fc17a88bf117a19dc33c8771193e38543a08df91a6e2a2a149c15d180e3f8c1498e3b11673cec2bb8fe1075e40b45bf429382ba301c7f180151966278c51089cd14520d543468f5b0ac20a4a415c9ff13fa281c7db8577215a22c445988ab116a33bc415874719ca2e2c1f4909d1402171c34b89c913be1d1c66c820f0722259449484bb14ee2094711823f1859301e502801502ba27dc36b851f19663d6c2b089df1d561b8c7fd90ab11621dc44e4902f058a034c7b5401582ba428c00a8c071f331ccc5b44c0782ba0054851830b1fc6301c5298a27146a29847bb8edb096e3e943848c61117e285c4638a27096e31a470189a8980f301c7834d578ca626ea603cc0702ba428c00a8ee106163f8c7ba8d5713d241e42e08f8b9c0643326abcc0702ba428c00a8ee1096e0c2c7f1891f1f16) (ReplayFast.packedGroup 6 0x7fc5814e219726157a668c5031c5a156248dc6690da109f648d8cd104f93296652870a961b2c343794d5d8556357248dc27d12360c2c35e81ab06c60b4c56981f1065e39043948bc3073e3a440968e209c8309f47658d2b04fa3b2c35e81ab12362b4c0f8830b06c60b4c88c815b111e1b7c0638e3b0aee318c418874708fe170463c4c8ba0ca120c81a491b84fa3b2c695827d1d963c9435e81ab04fa322c3948b831236274c2aa82ab1f65246e13e8ecb19161ca435e81ab073e1c6c2da87190d0a246c2bb867513ae440c3fc8c4f1349246e25b8b8313b629644e186531b66285c3fc89a905e603fc15581ff123631b2645c27d1d961af40d58f251916049c50f8a23136a28a432985c11b4b44145814c8b84fa3b2c645827d1d96391a645c6df1fc240b42e08709117e22f46778b77191615dc6fb83af18c60afc6ae4c8b8b8212dc4ed8a5918b70aac6d3494f8d1a316a3fcc3171c0512360f78f7884fb09f44fc42cf956621fa166d02d0e1d09f635e81ab04fa361c167848d0cc634ac75182cd1d460b5416880c701b60dac5ea85b51f5a38ec25b857718c620c45a18f6c859f1af40d5827d1b0e0b3c695448d8d7a06ac13e8d871d461fe4166c311059a01c47528cad1566123422447f98d7a06ac16a8c8b0dae036c6788534859f1af40d5827d1b4a361c7518e4703e21af40d5815b17aa44642da85f5069e0b3c06280f5021a38442d9883d1082231c5bb8abb10c2401c3fc860d0e9236d2166cbd502b6253c88c82cd01890db61b68c8b05a607c407791189b4b1af40d5827d1b0e3f846958da513f936fe7a789909b4b170442a88bf118e36946df4e219c821b4a6dfc5c121e9369639b831118923dcc7f08d1b13fa17042bb8675220536461b68c8b05a607c407280729b0f3b341b78b39176a165c2cc89331eae42c4645815b1b8a1b2c5ce8243204218f213ec27d13f10e66328839884fb09f44ff4c3f91920abc009427d84fa1ef63438a0084fb1af40d5827d117e428c4fe8b39140e302c500429d84c6091213ec9f70d7a06ac67787e9118e327c13e829d0ca626c214ec651139227d482e89fd096e265c60f8577140a2ce450385c118d109f64fe896511ce272425b829d140e170413e8c1709ea0fec3de89b103f20aac179810303fe040417383951b291ef64fa866301ea03fc3de8996853b36144fe89c912ca24a44738b39140a415c2bb8c1f1542265c61f89b103f21cfc4038d87080a43c432485bf0539361e6c28aa2987f417461f47bd8632012429987e30f7a10d40eb83f3012a12ca6c2c4070c8524ae202892a9afb284c32c89be982315e4606c1c10c212ce63908682954b14b460848e588ea1ccc00a85df0b6a27544e789cd13ba1ba471b8709117e231c87889cb0a5a198c20c8d8b203911d64ef80150b6a23944fb847513f1239600a85df140d0a1637186e914c106ae0d5828514be27bc7b38a33144a11d625b86e915490a1614281ab08e91c463f382ea88eb40047c7438583de099a142c1ab1405099e118822d050a08220d5c26708ea06ac7658f24835700542da838506163b2c47281ab13ca278c4f88f8b1eea27ca0d5cecb11ca00542da8711146a289c525890b1312298476d9031096e1ba43848b4d167222fc50b88c7193e376c63484f5020604044d4840714fa06ac322865313851c4678388e5002a16d46be84b70dc61c446068f6e8e2312dc3718711181b1a346064711896e1b8c2d987109afb287c5148ee115c6198c45f8f3f14111c4638889aa91cb3b2c00a85b50be6402c1858fe31a563c743268729096e2dcc3318d850dc635f44728a0e9b0b45cc4e19037142e1c640ff8841080a1a1434f4d7d896e1b8c2bb83ad13660acc6369102870b275c7658bda84cf27fc4ef826708ea00544fb83850b6a1e24503909d192322fc64f8987940218be7a789b084cf11d44fb8385139218bc1878015124e36fc0f782090452099c168462f870a00542da87371392261c3178311189314cc608c6630db50e161c287211d9a27225e6cac1151d0e1600a85b507092f265928b77063a324455c4385940a0e144e489f90b6612dc3718711132d2a966c28bb88c5f444c1c28a35149629843178a16870b1b8c4fc82b30709261e50286e3132e27e425b87118566388223ac987037228944f78475146629442ef8a5f096e16d47da4475837229244f78a25146612dc5288fb90372280a20cc3150cd21b6a1fcc1cf0a62029a0dcc98707f2177c2da81b913fe10645108a2f096e27ac1aa8a550dd20ab440188ab222e22f44be88ff1282369485781150d021c3422f86931b2106e64c383f90bbe16d40dc89f313be3b2c69e8f850d1a1c2462488be83730fe404c81b8870b12dc3d087ab21e227d20dcc2ad130e0fe42ef85b5057a0e1423a81b9146a298425b86e9063a22f476d90310e2115c607f899883731b8c15e85e10bba177c2da838508ea06e43318aa50cca15c20dcc6e30e6616d46c581b9062a1b6c310852d009a2a9479682a307aa2f241174aa5855a12dc4b184051f6a28620dcc6e306aa0ab415e80631ba606e46084475944e286c80186651b162f321c2c9f713f212dc1c243f987f227fc5178a2113d6291482084199d96294a1fcc9870b6a0af41fc8475154a279451b86e90d1a1c2445e8b7708323b2c51a4aa58b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a2144ceab051227ac3e789d485133aac1d787cf1f3a27a20c1cd3d19ae2a6c66189830e52005c1d081830e361c6477e85b50bde0a243e186cf103b198c57d46cf9f5a1b3c5b48eab1c3a3c8433a8a31137e065c4d246cf9f5a3edc31a881d018e241407181d31d560f541e982f10d9e0d3c2708561161a0eba69eccc30e5235a42f98df31a7935a66618983011e334a66bc7291871334e39486a90e322e0c1cf8cd70566210a54dc5890a46177c6698a9b11a534f638b848f1d4d207631a84e709ca240440e492b8ca624aa0c1c3150e520e8477082a30e360f540c18cec99af2b444268ded0d5221fc7a7871903fe0be443983891ad1065e20281ff05f203fc0cb8ec699871ca44c74ba38e5a1b421c3c933070d0eae1d5829c896b024c14e446d8dba330c384434d896a11b214ec29d06992ce62988f56952b28dc4ee883b135523965149047146d22ce3448a128b1f056c2c78ab28efb025c870458fa2d2335a23aca0b141e302c50944018e5e360213ecd9f149906e655985591f8a00f401b84610861005607981b90bbe00542ef8cd31be61c9c38b9149091e08c62af815b012107f62428630837303cc0dc85db0a2e07f43998de31baa261a0fec0f30372176c13e8014837303cc35e81fd080206e423a82310e660c2c552440181e622cc399877d03f90fe60ff868d194907f60fe80f308ea00542f085b51d9634f43c48fad1e0e384c63c88bf0cea231c71c423191ca271a0fec0f303fa17742f088b30e660fe430e858b0b1a163c8098401002e39fc7968fe71bda3cbc69e823116721b7425b8ba288030a8484843f981e622cc3998d8103fa17842da8d3d1c7a3b641cd8d3d1fa2384c81686df0e662a541fc8ee1180231e445f88c7193e3e4c88884b70802419a770c315208938f62f085dd0b6a005c796903f1bda21347d5887e9a7b362c18b81cf0a62029c332804e87f3384c1a783f9024e19946c58c79117e327c8748f9287f3013c1fc8fd11f0e34f21fcc31707f138e65118a4f21e2284a709cdd31ed108c618a8665054a07b46c5804d04610db618b81cf0a6204e20fec0f311661ccc0fe8b83009e38e42c5900d1c260c2c1b64e13952a432c7094e39956603cc0fe8ea29c271b7c54a8d3d9a7a29546d2ca5b21ba277269ece1d174740b46008ba30556100450d8e4314112e8e7c989cb1326273c43884051c7110061558401055631b45188ee514252a564ed82ab0dbe294c5308e1315292e861558ba2967307c48854ab7a20e22fa54aca35144e38f450b48b381e609f685181fd8e5a1a0a079c27d01e617bc00a81fd0a36405c282840f1cf21c842328e9f074a1b268998f7483fb09f407985ef002a37cc0fe446591aa2ada0fec27d01e617bc00a8b391eb63a940fe82451d463b841c38dc483fb2ce42f783a5021744cc75140f38d9209f40fe80f3002a17b42da8ecb021507f6079827d002a16d43648ecb1fc22a548448315034a199445f851f0ee201341c28d2b03fa078c13341fd9d563ea41d788b313d226841aa8ba28217146c65987f90cc60c2c18a8ba11f921e6c025868d1a7a41244d78435117e07fc32983fb03f903ce13e810b0be217b407986c90a3632cc33189530da2056c00b83c10519042e13e80f30a361b243fc8dd481e703cc08584650b6a2a5636f8c011fc231e445f88c3193e33947ee8f3f1442369451144ff920625144c08a9488cb042c13e8f5b1d4a1b247ba815b2266157c1cd8465048a3c146e2410b980a1b22079c6c9065e09f43648ecb062a049c68c810b0b6a17b42f886df1fc231e40d28665117e147c27f8771009a099c0f18fa91d3a056c00b828d018a0d9c0794fa993b60aac4ed89a91f170bd4655410b8d9209f418a8d191d962e0c0d286650a3e0134085839b077a0824117410b84fa44cc046810b007a142a49bcca3126d0a36146834a9ef3450c2824ee184fa3b847bac03d223937562818505081e37524c3c5030a0a38b471046c98d92281a21ac4350866119c259492f930e27fa364c9ff0d9224bc00a85b519224212694c31115d124be364827d1a52146c5d98f73140e00542da8cb305e2421445f820b0f1240b44fb89ff0f1e3f4c3b88eab132e277c49489c91f5224bc1c78ca51c2a2e8c07b82030e7e0d443d781e89ee719a47b7c31915d134a636480150b6a3dbc33289fd140e34a450043858cca0c3c1c24d29a1122304649902d009a082c7b989ff13ea0bc432883991a522c0a7b9ca0713ee42244618ce51182324c45f878f205a27fc4cb80011822416450089f50ca2129c33b83991606095c137880a9edf09f47b6c51f1eaf0c640d24f3f9fd215dc7664ee184fa456c7ad46c98d92428a6eacb931d51361e37f846d06e51b266ea8d8704fa147c28d88911dc2165c4998ab506e61be46e286c904c218f2770c15b156632b42f684ff0892031403780f29d2307b431e4dd59b0e09f44a9815b1dc216d479f8dd506361b5c3268e91140d385e06984e89bab254c0ad8ee10bda17c400b81070bae031465986631baa04bc7ab8cad113a118470b4f3f84fa254c0ad8ee10bda17c400b85b51b0e19940d286d105e20c6479f8f5792661bd41218dc49e7f32b444e863d03c6281c42a88bf1e7e0aac4e44f3f8ee224ba770c5030a0a2bfc245855e9d9b329c8598a109d2327fc4d88a011c83) (q (ReplayFast.packedGroup 6 0xfd42fa85f30bde3974273852905160df414a82a9207611844a383a70862023c14943a79f6e193433386bf1a1e226454283a7146227b452789a5137e0acc7a843a78d7e19d4193ca3514a6270c27889f085530a2c2fa801907ea0df42f982a9065e023c6f68ad11f1221fa154c28b21460a5600c83f506fa17d42f9900120d90a2e00c83f509ce031c72e85290bde36f42ae843905160a5415489d714b227b44d282ad06aa0c0c42742a99f6e0aa41b88eab14d61a1c44d88990ec62a143398675146a276c4d489f105ee0c9c5574371986227aa14ac01907ea139c72e85291b7a157414a828b018e0a341a782a98552226c18fc6bf0d860bdc53442a98e863d6417b8c82852b17d42f98019002e0aa4224428b80320fd42738e5d0a5236f42ae85f305160e9c224428b98721c5400c83f509ce39742948dbd053a4004500801918721c541fa829505060a2c11985ef09ce39742948dbd0aba251c8008461087216d40c1831f1b02226c450889906e21d8c55d8b43009610c432685570d92444433986b518d10dc6333822903c6298c1fa84e7018e3974294889b0a161d0c3b186b706e21cee59886728e272d1c37f46c98d0e27fa2abc9a31f822642285c8a315fa226c3a18a630cce08a411781e3007e0b1c4e78c4713250a563e1829489b7183430881c108ab06fc68e429589c2139c2948dbd0529109622d84550c190e9e6f983830dfd0aa603783f1051f138415484e682a7170c3f740198032054c2c485591c5a38140a98019051e1cac2c48559131e39d48a590430e2d0a3e0c18f5d140509ae0f8863c82a7054c0c18f8f02a608360c18df31405054e00c81531de61644135828f041a07c47f58f74851f09ac0a98ef30496164c2b08019051e0e9c705815d0a260134212901111622edc35f86c318020bc4232c2a50fb51096529890b131225345258a1714b2276c4f889a917a60c0c44d88a111461d0c6498abb19ca309c32a84a70d0e32d433b8399197a2a3c30b8a9304de100c0ca8a76874f0a3c0a9859304d600641cf86c8851f054c2c9826b0ac200641478e0b02ba3edc26d8513140a42ac4588bb70d86330c6a1428f82a6164c135801903061cec45c84650e363a1c53f901b091e142c2898e2084d709ac0a98591074e164c1478ef2874f09ac00c83a702a6164c2c884250aae22c45db86c305e223146c045578b263edc2c88ef30b2a158437981f1069e2f5c7ff442582a6164c1d38fb714a6285c52c8655146a10144f88a4b1312242c35f889b11422aec683811684d7054c2c983a70ac209ac7af43a98cd618f21d3c01902a608342c9839f021508360a985932145054e00c85591c5a156c1d3820d1be60ea41f28152875300641068df30aae0cfe8a588d51a79083621280190ab2060c19f873b0e2608348298ff7075108360c1820c8e270cfc00c855795663a8a19fc183084a00642ac833f041a410c44e809507521c7a1a0c64f12950cfe00c84250ab61564559815906820cfc1a28373088e155a212c0190ab2025c44e8093229600641e3c0970b1e023a1d3d07519a1083627384e10a72037444840198306177c2da80190ac23bcc2c885931f1e083466b8f8f214609ac147c37703e22f5c751426b875e40444588bb7193908362f980190b2617d475183a7002d054e79284250c9e29ac4868687114228c45098db51796083200cc5ef0306177c00c886709be138c29c8f4702820fdc1f2888b1f1e17d42f98ea302a6030c00b80730c722b141d08fdb05420a3c13583c70e321a14212cf250c9e29ac60788a1157619d451887c114250f1e1d08f8f0e260a5c1e383c103ea04d401f87f5149e284c5238db50c9e29ac58d84248feb3ccc3278a6b0d0e2e5a147c28f1f6e08cc7558caf1b0e0cec52789170fe9361e657833b219e1fd2657cc310c9e303c1aa83ae986327541aa8a52958b428c445c019030617bc2ef8f19200214e444583e5158a28545198a57149229442028651094e30c47174ac58bde40047ae494b8cb62842445d12509ce40ec06e86ff0706372200cc01921ce219e27385ef0306177c270853901ba222c4338c3c9117139c2f781830bbe1384482853890cf17d42f985ef0aaf37b46ea8f2c8033177c4a585ef030630e438a855707ca37a4656887f158a00644458867195e21222abc4e709c214e406e8d87011e155c14e4df38e4a30e26ead0d3207d360678986c29ad31c5c1d0873a9a7b458c38f4cd7949632d450b43a7874a44021b5cff306d609841a5410d82b60e9c0868ab309ba0312661ce910c0d2ece2958f5695f7312c7934293802e00da0c1c2930e42060c50281831f212a6e06e84e494df14ac1888a6f0c6a1b5a3e7c52717650a4e14985f30e2e123c11887ce923714ac72547cf852617cc0c18ff885270a4c35487170bea005c43f8c391ea50a4e0c182930e2e1c648a383a518723edc48d852b0daa2e3c3e782f11d56272406384df140a13842b090a71619246e2da8c39030620747d74293852614ac3e7890581ba023a3e7c6d1069318d42724295968e0d22149c29505251b3e293891a852720740c18c390e3617bc2da8fae8513005c7f8418399ae2a6c4c18729030617cc6f9871b0e2e0a4c0ae83890d0a123c5b48fe30da23edc7de855f1d560bc418a85270ac205046198c010512294c4e18a17032e) (ReplayFast.packedGroup 6 0x2aec5428b4319ca1adc5c58c631e4a0ebc26e8183204a0354066864f0dfa0bdc147823509e6190c323869104061a046c145bf896e3c941d7864f05ee0aac5394557929a292c52c8a530c9e0a52285c2f70a1515560f7863c8527428c022d001008906ae1308244808b280c0228a00830710240d5404580320a4c4fc89f705521afc022889b030627fc14ac6bf1142324c3438d39096e22645a18abb15ee3614547875311362c945cc85be852727e4154829306de006453286c716ea226c45088991146324c55d8b4315fa27dc25b80450aaa27fc4b28687022e36145478af7040a17bc14a4555896e0dbc52289790aaa24347ee905b1b0a2bdc3a081ef14fa1a7416880c7061a23e44d0429394c61b0c44d88a111322c946498abb16860a4c25b8b9909ba155c4ff89650c9e1d4c3438d85151e2bdc2dfc20515821cf22abc55513a6142e1558d6e89bb00d401887cb12690f1e0638e72835716fc6a34183945a27a425b9160808b00d401880451269054e32d865d1365044e063869c8073006400a80391f1e0a8408983a10be9044e501803980720a840898f1d0306025c3428f250c9e29ac4508abb011e2bfc5778b228073054c0d582a106621c9450082a102a606ac198872514da054c0d582a106621c9415488a115760a841988725012e27fc65e83fb00722c8a0d5c113200227e20a9c2a1078d044e0d58f8f00320a840d5811302a63c9413681830d0a142c535889b164a2e6444c8b4316ee12dc2758675148e42544f6857d051e117434085c309b9142e52c89891216253452587530c9e29ac450855719262aec2df8d850bdd0e9e44d8a6a85df3edc1d38a6a82a7287c51389e3144224c44b688ef04da29ac44d8b771ab20bbc2df8152822706ac089864f1e490b3e3278a44822706ac285826d1e4a391c16781128b8716fc27f411380321afc44d8b25130212dc44c8b431b362e644508abb19260a841368af70b861a146c281170bde044a2e1c3a50e3d0b3e79284b70d7e22645a188a115762bdc3438753197a361425b86bf11322d0c6cd889b164a2e644508abb192634e42f782cf09ed142e0d580191a550a3e2e18e5483570064275850b096e0a3c0d5900113fe277c5008a6b0dda3ae2147c2a10a1612dc136871513fe27f44b2892911ce280c5008a6b0c9e1a1c3a988a11132324c55d8b4315ee32f46c2828f0e7b17bc7084715874a17d6392871a8be72af47a745ef8b861d4453b880d15460ccc30282571be1142e00c900113ed0a8619f85f50be60a8400b8d150bde3cb400c85b5187a142c73f8d351bda00647f38017100200b437ec4b714d6193c65a889b114222644518b27164a2aec5a18ce5119210946318e111a8e31a47358611020610240b68cdb0402004a2cac0171d3916463948a048b1f29ac4f544db896e35aa177c2b30dc629ac44d889911462edc5bb8a851686339467d86811ab2136c20487ef02060e3427b915f05dd13763718577096e22644518bb71686339467d86811e15136e27d8d130206182c68e8e648543006400a82a10bde006426d81ab09ba3e3a26dc5ef09b628c415090011e55136e00c82a104da16d426d850b0227163c4a28a47149e4564535889b1132228c5928b4319ca318c7088d470c22044c20481911e81163e2ab864f1e65155e35f889b114222644518abb168633947088d4720b20b3e5928b99096e19d41678a528a17400415044dd8e4a0e841b4828b0df9136e00c8a2320021cf2224c9df041e2722217ca450caa283a1d3d14f11310a86150833f80320052193c4bd09763784711874510220c9c205849f0c1a095c2ba8766864f129c6ef825718490a5614a86be859f2bdc2038bcc8543280c15082a98c9e27fa150ca010bde27e42da82930d7e228c6729059052b22645a188a11576226c5928b991a8e3844147c28f13fd0a4e00c89f6851f446c547428b9266154c54b4289948a287c50790f1145909ae50f8c631459090e121855e841b28d44d489db060643ea0c1cd690e3d043617b9014803304343e38018821b00641fa8183021a08340ae833f04d63bca0c1c01907ea083400c8183037a164c7c7820d003206f42c88ef3021a05742ca8fff0b260a242af82431d52118421680951d8614a426e8f968513158406084e50a1e3a447db8d33052a1b0a114c1ed0451090e2458ea883730c4c43c410d841a060c08691230eae090c0dc8f8e848700641fa8ef30b2207c47f984dd1e8906e6106810d00320fd489185590ab6139c0dc80711b9106e60ac86a5088e0b3c047884903721a1c3338d4915a10436106801907ea043427282430122056c06e855f08c2122c216842f0cce012a121c01907ea043410682430b22163c7a2410d841a00641fa82430b263a8c00c850f0a520432134cd491385090e2ad8ab302aa0a3a106c1830486295c1068f8c84870a2c77985910b26090c0f88ea31fd6428a121c28b1de6092c2c9856100320fd42fa85f30b6a090c144829312020aa400b826d07420a8419386bf0d861934178826907990c9e44d88a316ee3394808890b129a292c26d89a8855317d42f9808f1fe10a5644d8b7720220c9a144c2430516164c2b082931b02226c5bb90111409090e14585931de617d42f98289074a090c3e1808e85270a2c2c985f50be60a2400c83f50a522414272428b8032))) (q (ReplayFast.packedGroup 6 0x72c3ee431f94a22a3c52b41438032050a177c4b9096e28aa166c5b70df908d62b185b704690a5602483130517199c603424986060ac46334235913622644518b251686339463a88e90c1a0f9446e423189121254318422f816605cc54541af81d60c442958ef1027d063e3018a371a5e0eb20bfc4b91485041e1bc8b4480cb1cb43f8405d8b420e0202dc01913cd00ae015810714ba019402d864d144a006452f85b514ae31ac45f8c9f02fe017400c8a5f0b6a295c63588c319ca22fc64f87e90ee244e452486890dca252448382ab14a23d3c0b189c10be217b4897826d0546063c4d382f51742093c655834f04b2304468e8c450c19063e28e8049062610d411783fb03ea192a0bfca150ca2294202dca250032297c2da8a5718d622fc64f805b00bb27641bc8a511e9e081c4e0405b803216d452f8a570d1244e463588bf0ee222f43f988c11926230c672817f193e33bc52486e5130a252448382ab1c2a29446d38c5d1a6e1d0425b832700b601742bc8013188505fe5248a5f130a241c2538ca70c2a095c2b085791be21bfc7b087a5069e0de44f789d91a122e840c781c280cb006452f85b514ae31ac45f88c70fd21dc452e9139099601944ec82ab02fe06bc28785291466269c17a824f18d203fc68984c315b625ec1fa8281018e261448382c703b2365452841af8032297c2da8a5718d6230c6728a49130a241c29e8a15094e06ba0bfc593003205fa0d7c2350c19041e01585b50032041c89c8248820f16d400c8249020e00ac0d7865d0c9e08c41bc8207137908c60d7864f046216d45278793063d08c600c8a54835f06bc11885b50d7e22643a3908918d60cbc4df902d1a92293a118c1af0032254452d8a4d14521afc4508abb0462050c52a8d490c8a0a544e281f5146e1ee42f885ed05463cba118c019055106be11885b500321afc44c88a30e8e33948448c6b20b2240c81682cd149e0e240d78a310be217b40aa828b1ec108c62da8019121e25444c68a5b149a28a47e189dd1fde0aac45088991146324c55d8a8519ca0aa452a86451a6e190c34d829504621834308849f05420bbc77c8c14846300642b08579064e08c477742ef85560a8466d80d502de0492154cfcf14a90a860c98e30820f16d400c81070493298452c8c6b117e2edc35f864f14a5041e12485b5020e193c32d8a4f142231ac72988bf0a522edc63d89a2820f40b42c98019020e1afc450889919261d1c69c8c6b210e240c5278e53035e143c5184107820e020a124c5b50032293400c8a551f9e193c52d898d121e164c6a48a6b114222644518c9315761d1c5a18afd19ca190c34d86450542092450c8fc305fa35144d542498032296c52a8fcf1a92193c4c6890f04920a8450c850f1ca50a863278cb5094e0e6433b861504ae05c440542498032295469b898d12a2243c7f68a37082a394c1fa8d85081214a41408ac11356322c0638afb023d08d630a8171046901962c98064846b19dc33c858684633d843c441af94d61e645f488a10812101c5608b9482ff3d8478c410791321d1c7b09088805700ac5014039922e22fa015c2a90b6a422c5038019867e006401582311f1d00ae00c8a5700721c8c7c640198072177c083823502fe00641248716803308d401586f11f6e00640d782ee852703fc175863f09f105fe0bf8039035e055474d8a00846b041c01c85df035e3a6450041af8cea00aa0aac01710fd041e015842b007100ae0bf80390bbe041c0158cb10e2e06bc0c18a7f091e406c591855f0a322e4a015c02b00320554083802b0072177c74c8a0482ff00e42ef817f05420a4c11a8a80854340146584235852608d4563801905420bbe51189ed1462293c15984db14d50a8633a829382fe08d40158a5d14a600e42ef801906620bba015c02b007108d60bf80390bbe0e9438d42319ae200e20d6c3e5083505fe01c872b140200e4395872320f5041e01c872322ed00e619f803914ae3e3401c916a808b056475440398542011411a838704921c5c2ab8d21076a0ee400c8231012a00e4591850302ba041c28e8b931dae156c2b08d2b05a60c7c44d8b2516ee1d0c80884f2820f0a840228235070e00e4737844716460a4c0838dc880730e1c1188fb70542011411a82490e2e155c69083bd077e0ee41c4809500720fec207848b1b3a402c149855f02fe3e7c1048135009e1ee47ac831f113622840d68abb0b7f3c943279134870f08d41508231070e0e7c8998090870f08c411a8039054200640488ab31d4a09145ea83871b8908c68008235008a0a8411885578492124c6904231a00208d402282a1012a00e434182311646140c07a85570a3a3b7c8278f1317262acc2af829d1266165c37a843907120dac6e28d810466226c44c8763150a28041748c2f0d6e1cea2abc045054208d41188b230aae041c0484231891608c22abc0190a76261a279c9a91f52276c0f180d30c7a0f9426c4293803214ec7054235808a0a8401c8183035e1aa469041af836606bc1218b228307005c7ba40878d023ec46444045810e01147c74087808a3c740438045003234ac0aa84b720163edc33a8a4f056635ac535415585de294a043c0451e3a00640228293054234ac2ab839f226600e4723818306c62a0c1a28155010e07c412241838aee12dc18f889b1142226445185bf164a) (q (ReplayFast.packedGroup 6 0xeaa176c091011e02341c9428b86de0a2a166c721140d0a2e7848cbe8397231c6204183890e10d20aac0171bd901a616382c302e60974034405d884a134201bc6b90cae32a43838a88802f0e4c897803715a2195c35f88a11576055400b8f2f006e2b441c9912f007b195c67c402d8e462a9c02e86f8802f005c016888f007a20bc6f5403d802e00f444980191ae612e401b8ad1072644bc32b86bf1136257c1558155025b1bac18e41098972359a016c393225e00dc5688657002e00f444986bf11322a1444d880516ee2c9400c8d73097220a4400802d0dc215b41d984a3164e05cc12e845d1526042442182fb03fe34b41948e511d5e11e42a54109802e00f444980191ae60e4c897803715a2195c35f889b16ee128c59283b302e61b842b6825d100220a425c8b2708ba309441187970ece08844508abb100a00b4192819b07b62e1c1f684ab0212111201ec0191ae600dc5688393225e005c414802d025a39fc3ae88a111322aec5a1803d064a072c6f5872b1a2a22a47a7818311d220dc25f8af1026e040c2db84070d22152201ec01710860e4c897875d1146339444c8a8511362ddc00c8d730dc200dc568803d100200b474f82fb03fe34b41c6838b09e23cb45a98aeb22563454454903f0b6a2c7c1ab8b9e83970e4c897812d1cfe1d7444c8a8511422aec00c8d730dc200dc5688657002e20a440082fb03fe060c25f81370d0a1a4438c838915120bb415a82b722ba0b8a0c1c393225e1d744518ce50032005c01e8e9f1e5a2d4c575912b1a2a22a476e903e826f07fc4508abb0cae1912096cf0f1bd503c625f85cb175a13d41ef8444806f37ac1c9912f006e3cbc00b875d11321d1c0788843025a0552078c32f01e104b664c86971bd903c61c9912f12be0bdc0aa80f10b2a345401b8f2f072644bc36188990e8e1b9438485b50b82060c79640f1806e3cbc00b8f5480770fa466d8610806f1f2c1c9912f0d7e37b401d87f1207e22645a1889b164a3a7c00c8d730b2a345400b803d006e03c44268c411e5a2bac4498d7912be0c1c14540f19d3e00646b985951a2a0e4c8978017006e0a540dc8313026a257c28e8529018e0bdc79688930ac61d6201dc7f1207e22645a188a11576226c3a1803b003235cc2ca8d15072644bc00b8829006e20040dd8137109a0a54189895f05560bdc07880c7025a0b1c4a981e31e5a0cc411388e9106e2bc41dd83cb080e2b04626871c81e31fc4078903e826f228c6728899168600646b98d15002e00f474f8c411e5a3b7c57585b512b6224a078ce9f003235cc2ca8d15072644bc00b8801005a0a540e5813701e2224c7968563059920ce0f7904a8fe322645a180191ae6165468a88ed1e5a228c6728017030616d4653856111522c2444747cb872644bc3278dec8ef32bc432784bf080a408c5554595802e16543f84393872637aa2fec8330c910e4e3bc87cb1a2a1ccc36885fd1e5a1de43e58d151c9e0e4c4af8315062e2b444268663207e1f6c6f6484791b2172c6d747f5897e1fd23bcc779108e3cba3bcc5fd1e5a005c3e58d150a46224c25b852d207e14c44268829100200b400c8d731bda101461a883d164a225473f86e10ada02ac63a83e70ef1211e2fe8f2d002e1f2c68a8523112612dc296903f1bda00546b987f58dce172c63047cb8bfa3cb43fa80191ae616dc3e5903f0c06005c01e8037108e10d42998527109a224c6f585630e522da4627895e908f1f2c331903e8feb3cbc6f6868d1e5e1f2c81f8603108e1fd42fe8f2d002e00f401b84b71126149c3318434908f1b940aa47f58bfa3cb42e087cb0e1222fc463903f0c0617f47968017007a00dc33184350a6631a442647cb8bfa3cb46f686510f9643ac79747cb802e37b425385fd0c063cb400c8d730b6e23b446388610c1a15844548c3b111d17f66f587f50a2e147c00b87cb007a005488e8cd30bf91fd600b89528fe3225444747db8556065a3e5c51112a51d7636186bf0c9a0bc400b803700760bec423822d12121d723e1c6e70b961a3464b47b98a423622241c74b090515264518ce50c1a184444d880514ee12945d388251ac211142a4479389ca11ac62a477996ee2c9425b86f30d0239f43b38b8706391d5e0c281d08ea7031c07484d314511cf65218e5f09be377220cc7330a5a106239dc97500322632058c6e1001e02c4757841708f2111238fcc5509ca0fdc2d7471589b624aa08bc68d0ca236ec08b46fd8a46127237ac06d0b5d1bb653085bb148119b633685468d5334345304683945a28d42b38a2a8cdf1e54090463f940a159c4fd45fb945a12dc50f45df9ba60064177c5df05de286a2fad11313bd17be4668a2a8bbf0bbc68845a1932a27944d78f851d81048e6ec812288fb3b445308edb0e11051e23e8256821307fc201868f0c9103b628886650dae0bc47b785a10e5e1c842ef83f50b0e042462a80ed1dad04265c980f50dea254c084814707570a341d545df8cca306474885a28b871b943738a3c8b0f14442c345a18cca2d9a076c095036a104478a40bf89ca03b405f85878cde2b322abc52b153513ce52a81ff12f5136e40b8b4311d9123e2918ba28917078c165444787fe100c53d442b8ad2303220dc3d908150efe3bc8a411496158c51343bd8e5a2ff21c3c3fb1ced0cfe6298fe4866317ec00c85fe864f) (ReplayFast.packedGroup 6 0x3064140c52713f22adc60542458b260914560872d0c2a0a744938ddd050214ac38949278b26249a30ac593124e306214ec5930539057e30a80190dbe1e240af84010bfd249e1fb8f028bff28043728a06853b00640ad8ab312ae249c2ff8ec505392b0661c8014955728c44d28891196d1856560894282c3058430a494392862aac52c4ac192b63014500895b180a1bac4fd4abd9dfe1bda2e1c5c314b61bac52145e793920aac24644a18cea28f2246c9b118da2802244c38f0941072604a81c90bce3b9a0c2c1850462122424641a9830a06a477341d1932e272417f89b0830b3b9c0c281d095571bac5204a9b9536291a319c88b13ee265c4e4863313f52aa64dd90db148d2a7e1558a9e95372a6c5114a9f863a200c4358831195242fc4c88d79137110d621a8a28896312c43164443936a288c6368a20859b27544d68c6d13ad02ae4498665051227f43328f6f112620a405582cd1d5603b400a895b132e272422189fa911740bc4e448298cca3dbc1c2830f10510b36076889313ed02ae07688930cca3dbc14487f10dee0b3405589f6859b1994144889313f902ae07680150186280405582cd13f635e44cb40ab93a2158c05542cd81da00544fd86eb059a16ec4454a9b934a28f46bc89d6952f279c4f189951af2271a21fc43f1e0123364dc85cb13890e0e37c838311992a2e51d84b9144129fe50684b91411298e4dc84b91369263e4cd84b9133d065e35c84bf141a26e44cf81971475261e51b84bf148525fe71a8a28818b0314046495f8e3206dc38b495b9e2227b43778a3c82ff05fc5144953945e172c51d494b8e5225fa0c2cee700de0614759492b81062a7c5cd41df863a077c32349178c7a2ad437f466d90be201433644558c22115430649098c9a194c31e81ef138124164e78d4d0b8200644ee490181fe0be46348133175123e607f8846875b16dc1d641838306140a474c5bb0f0104c609882d491bb1c8459a48cf8cca3192466c6f71b721be2462cabd155921fe2dd8c6a81bf037c04645e98bd221fa45cc72111531c6c38c88d5092b125419848938e5e2e0a448c1331881223e1e883d7050e0a9a43fc5eb02a91c46388889514991c4627584cb1d96290c39785630b6e1c4450c8b4506d227cc1bc89dd055a3b2c52184b914aa23b441e812d14b51c4633187f916d21c444ee48518566363c696413b8a560c44074813a908714ac18b86d68fc70c5c596418f831e10d62b18a42842f233c476419f833e28a43348527042e1b420cfcd5b033e132c68c8669086a27744008a4d148634bc2b18a070e5e1b6438844358cd20c3c10b86d283af14cc02486690fc6075c04a841308692006396806a815702ac18a830f139102ae3328f6f015634640268801070a2722400c32f06fa2772055c7f1002a0c94400831508023464332832f15d2237c4ae89d113b6272c4c984b90b76329c430885f19de2ddc26980ab0946034477d48018e062724061830f0e6e2dca3f8c0150b52030c3f88801139120a668c804c900320043f889fc900300543f889fb002a15842d487f11052210c43f8721140e214425c86e71002222e4188747213921fe7b680150b5220a439087f10186158443f89f71a5e213243fc0150b5220a439087f10ac227dc82e8d2f13f227f443cc9f5075a27fa433c68d124521364fc89c9189e265a424c9d3145a31fc4d048438fe227da2fcc5f902a920be5048a1d143e286c1778c7318b2305a414c7f113ee1fc400a85a9018615848078829097227ea414c829165e2724417801b933e006c4d2482f93f6280415586eb1bcd006e155801a90532724400cc1d132d1fc600a8c050b510386070808c8f9700545108a3b004a15842008f4a8ebb0aac7c54339867238423acc6df18f111f623e8a528df728a450f8a1d221e3352351c65f0416327c7ee41d3a22a074a1d1c4b90766134405580d101961bea1c8c6a307221c2a00bc3a30742005a3abced31e4503ae075859f09c50e764d58689134906d60da80a681230e740aa408f8e5e2da2046c08d0122023c0aa412b926a25c44798a35146e27940958a2a8e47073c29781b88e23177c51b88e5155240d236dca290ada290a366ca250ada28fa365c5cb1481189e37486ef146e0064515425f84be0a9a2d5cb151771165615989e48a93148472e44ef825a226a255c747150a2ee42778ba8891b1d5c314448781ea1c4223cc8cb15ea2362203cef31a890f2e37486ef0777281c00c89fa875714dc71183d909a90e4e018803312f509fe384827f0e190df63328fe286af12fc721421586161ccc36d40618cc6227c1fa881d00c210dc313821485db1c9c368428b92aa25644c286d912d10a2628b8ba284c3124c38c84950e3503961858b2c818709145a5872d04c20a2c122826101862d2c39680e50e4234bc1b7848d00960bb4397815101820b4c5da86cb0d9a15842d5846908d610dc5038c0110aa22fc46188c7193e33947668288818703941b7848d0096098412282ed16961cb4145815101860304169869d176a1b2c36686390b5611a421b85d685170dbc88c806d00e216ac5da426185da2d2c1b780e317ae0b4c0f886cd0b46138a122c2ed002a057c5598cad1bd20df20afc593002903961b786f906de0c4416980e51b5a005406d828b05a20984397872102be024c122415f82be)))) (q (q (ReplayFast.packedGroup 6 0x15cc53c47fd897e29ca3f5c5f10bda05523f2c3171fc51d366a086a199462b8a34fc2b5063903c644c8b431136201425f80f11cae003c6fd40b597da1a8405a41c58e9a07122f9c2f705560ff22d0c2ab05ee0d743fe8b7c84cf148c5ad41838a622e3a02dc05b13c600544f382670cc6060c2b6856313e220044f441838306277a274cc1f05ba219a0c1c2670fca13a44ca82670cc6016c00a89eb12c224944f485a105e20c2c18a8eab152e26bc02588310ca607fc56b8a8505d62e5455680fb0a36060c3ff83fb0c91168602d89e309d226544f482670cc600544f389eb1fc632cc4f989e51a5e218c43344e984ce198c4ef8d8b168a27a2133c26713bd0eb62b183ac84cf13a44f48b4504cd13a6399826709670c5c56a426793d6278425989e5080a016c4f1801513ce12e44ca804d186a13a441e8665062a0e143a18267138e078c3ae44e993c226544d7804113ca10143288961124a07fc17c8eeb186a16843c588411d0a1ffc34f44b393d6278402d89e3096627a43998e5b0a2e2e0c6f189c7135e265417f80d31d5601040ff84e901ea175a259c9eb0ca2016c4f1801513ce12e45a284b313e61ca43c489ed0cea1a1c4f88b83020e2a7c4e344b38ac634c4474419787ea12cc31e807103e5016e4ef85f313d62b1c4d7865303fe0c2c5c3889f13c2016c29188d3042a396c4f98e4513ca1a344f38197080a172c2fe405b8be60c2c44f89e1170e265456389af13d627a43f5851113ca247c38a805a8fd717cc185889f13c227a42538bc313e62cb408589f1165e279c2dd8cd517ba41222f9c9df0be62074397900a8be71fac4f489eb158e26bc4e385f313be2e1c4ca82f30ca607fc4f0891f094e144405f83e50b0e380407a90e3102d1fae4f58ac7135e271c2f989f313be2e1c4ca868d05e63aac32981ff11c62584492895b0e6620744f087db008227945b38e450b0e279c07a80ad12f625ac3f387eb0fd207946c68b61157622fc29b8ca504361924824827117192e1e5a284c913d117ce2f9872913bd17ce5c3881d13c22b1c4d789c705e627ac0ff89950fb627942c380f513da17cc4bd4ac7958e0c544ef4ac78cca2dbc4f28b73158e27a439989de958f2dcc44f84eb175a00641be872113ce2ecc5634bad89d627ac48f89de973f159c5ba4b9798b223b25cac1ff20120baa5c3c98313bd2dd62db8c8d11d92d1e1f280be8fc714cc3f14b4593d62d144f1801513ce158c5a389f317821fe44f283ad13c12d1e4f38563062e1a3469885bb0f021c244f088bf117a31246778b77100a1cbc058c0b113e12d1618b811113d6238c4b089830a562d1444f89f3135e278448f868d094e3fd453789f1165e271c08589e70b76159c384861308da19fc34088bf02de2a4c3f487a51d56070c17982a0923f27cc4f0860313ca247c4f887f51d96279a5a2c52b062e0692591c9e111da27924adcb23165d1e263c4895a965f27c41428019115d2c8e44a89de829b2d0c3a3828f0d6a2232058c8e30972158c26986e10de605cc268845d12c2097461288230f2e151c1ed867509721b842a585470162053404084449637160457fc0d1168115fe2bf845d0d552bee2e3874d0c211e2600c878895ef0ac406682c6919323241f64af581ba3492578c52515df03742714aeb8e421c62091c12309a524262538a4a8eb31ac469d443b887629822b8c4eb0ae11ba63818758845f007c11744b58b82300a1c8c64f1211055e374839081c7055c25a408d81c602320a8c1510119055e0ab808c81bb037404640db81b602320adc15b01190306060808c815b02b4046498f94c629fc700898e8b3f26e42b689b4896312e42b583eb164d06062cf8db1030212c2278c6ef09e12ba65208a4b0b6e28d223ec6ed08f92b467d48a26958f12fc2db8571118e21844fa8c730ace2812562ca431476283408b8a2a87f326e41fc8a3a958327ec25c89f6956f28bc32989b68ae3419c27b8c170ae12ace4cb82f913611dde4ff89f9132e26c43bb89f4953b26ec2dd89b887af3d2c51041af87ae06bc1e847b794c23b6c3db8a6a88771a345258a35142e10ec647491f93e627844f4811713c92066477881917310a16142891f13e1249e25b8a9d0d851ea625b808a8d5712dc35586c28e270c246c8448b8dfe18f41a7848a8e1f073c297862a8aaf0e5449f870e89ab0b1c26a88c900cd11c66a38c750c22183446481c308e21e8c407840c835f0a1c78f41a79dd622620bbc16f02ee18420bdc7331bc504ee20284bf025a3a52087c0e90622013c0d7810f07ee36b40bd82d4821f04ec188852b198e069c2ab8d7f021d0b0e1cf83d08007000c16146a581da0a72085c24500323f8400a86d71c8a227c0d286a5048a391c81680150c6a1384779824b09ca031c2b0824502be042c4c0890314b2293c4df8db51426275c08b82f303fe0aac5188b0d194a02fc1ae8397072a19fc08884ff0e9e17143d481c30c25042e816864d048a057c3898abb118231e438585b50712042c0ae4713848a43fa352c0150dae18d42708ef3048a006436a86a50e6e0dd48c146a59c8a005230acef309c2138c7a383f10d490a762888b670dae0c5439b42819f9a162489d4245802a091461c872d0e5e164c00c8a01140e27f414e84df1cbe3154140429d98721cbc00c8a070e5a27f450085931bba) (q (ReplayFast.packedGroup 6 0x189c10787190e421b44005890d0032147c29585330f1a1dda213d02d05521a1431387191a0a16d410787210da2002c486801902be28ec3368b190a5614cc598885115161ddc1558563084e329a336d02d0552189c10787190e421a14369800b121a1b244d1801914760bc457583891a0a023c4a583a1062a3aac0bb89bd145e224458846279c3a40b4154820f0c4e1f943de46278d0e2694364902d0552006451e800b121a189c107868502be252c3948b6b00b63e545988eab199e0bd458688b101a6231c4288c4116ce28c2313c90d1276159c3438a3a847320c45a188d8841f40b431382450d0a0aa400587211a0a2bac4af88d506621fb451d8a2f097e083c2498abd0cc619b2107c8d50fda28bc3138245147612fc154800b148a1a14390895f1a0a0cc42378aeb071216d40af8c05020e016c5988eab1d76091451d84bf149e1a2c4a0897d11fe057c62089a30fc6358c3bb8851051e158c3f7820f0f3e22dc418823907d63f7c6e047ed91aa189c34282a91a0a16d400586c9020e2cc448f890d0d0e1fb451887ab048a28f425f8c171882284c3f189a4923f0aa431386c9180a016c34382b311aa28c41228a3d097e1a146828aeb071216d40af883b134a1f8c3bb840512c52356313868505522bac68288d382ee0e84364c6c9140121467fd8a20907f260c500482b93ae26fc51e82f305562aaa336c6270d0a34142da800b048a057c3bb890d094e1e345278a3b145e288463885630cd91e363438ffb147a0eb451846918a46393a313d02d0e320aa400c86270f7a3872313c6630e32387433287770d0a057c34386910d1e3f3c4a28903130228f4005894b121a24ec02d8627144612e4159879f10c222c46538c890b7a1fba313cfcf00162434342894b00b61a1c4df87771306269438a8a310a222f0c59880bf199e0f94458881b0c4d1dde508868714251c9e04683488e33294c3438a588e2f3b6c529463186aa2e82314ca4d04fa3262313c9bf1b6a284c6fa89a48c332b2422245ef8a22145c59544998a22198c05f43bb85aa07c453a82d2876f16dc2e083ba848303640068240832f0fd43318527086e10cc242819686ff1b9c34985cf190d0cb617682cb8b460dfc16542ed811a139c1fb898a8597168c0f8808d05ad08c659b82ca83fb159c893417b8b72159424c860c825304a428b8b8f0e5a05ec851413b894215b468d412982521cb439990a28253145c2eb85170daa04a409d85b51dce18c42428eac8277378c4e4800b1bc6145c7ab80f50daa006c1de82f10556281c54388bf0fd20bac86489fe8037002c02d9099140d002e393801b05da1b54331800b02762d440948184827704ec02d815f0e4e002c00d86d5062e0bb43328019065a27fa09dc3bd04623ccc1de823100161c9c0c18bdb046207f400d815f05da1994331864d003204ec4d989b9080a12fc86b413b8462006c1de81fd05da198c00c8675142e2904155813a84631c9c005801b0daa0c5c50041fd8e4e002c00d86d5062e27e20d4ca3110de30ca0c2c5e50a0607f4773400b80160614393801b0daa1c5c38d8e87076e08c20c2c01b0016393c44a82ed0cca198c2da85e51f5a387433a8a13137e269451887db13ad002e00d82ed0cc61c9c00585e50bde06a446a81848bdf006c3938ee280171c9c00d85ef149e002c016907a8bdf006c1768663003227d44fd89f91f96265c20284bf19fd119e348882a874b01cc769862908ce1382196c9b113f627e450084bf1ff906a638e84930351077e38c8717074a17a200dc32d00b6145c29185310e4e00640ef8a2b1436267400d89cf05ea387c51a8f310eed006e28b81df065a14c44ce852300360e2438185df0e4e016c3138a2f119e26dc17c81ff10a1077e196805b00360e2438185170a46177c29685310e4e006430c878d0fce20f42b885b50eee0acc0ef88cf1706222c80c89ff13ee17bc7e988af123e25544cf85c90ada35dc1f388b683bf1c0c2ef81df1366264441f89bc83bf016c15987030bbe006458882f105f21b4c4d1899f133226a4326815f03bd1dde196801b0e4e1c5c44a82611d0d1866196805b0e06145c29185df0566057c18e45ef90761ddc46789c88b9b034c4d1432d865a006c1cf83bd14090cb638185170a46177c2968531065a21c43d58f0711a63872196c01b073e14b428b8fca8037145c291852d0a621c9c2e6832d0e321c6c34285b50c323f4400d80c31f5a233c6008f211b66387200dc7030bbe1c6c2da857110822aec00d86f7200d006e38185df0ae220f459287ab1fa2006470e8b3d0036307c2b685ef147a3a8450641df83be17e42028e92924b0bcc17c899291d319d4474491f941a272c5048e1f133123a651e8a23134a275c4df82ff1c3d0cb64748e1d065923a6196805b0b9a057c38185170a46177c29685310032077c469c6750bf3284c41f89a4874715b41d141df907a33a44208abb107a2c944a28981120628f45098a23134a15b4202865103be1a041d1432d80b61c0c28b85230bbe14b400c832d200e2964520886b0bef0acc096432d8e4e0cb22e6c5171e0e145c3938a35065b3cc438d4191999a248a07ec4bf0b9a03f427b40b98b6e159c44d889911462ddc5a18ce50de6097405c41778bee17e205cc805097e13dc0bb8611204a0c742a58191017230941968f3490c7) (ReplayFast.packedGroup 6 0x348c31846839292241c53d46318ece13d618e854317fe076c726429d894e30da09dc29d0de204ec00c8fe082772ddc667863106aa0a7409d84f500161af437883bf0a2214ac5678683133e27ec3948b8313721f6c51d463186aa1b8c14e813b09ea002c37882ad1c320efc2b38511145a12fc18e44f596ee2c943788a4309ea148c28b8531145215b4472413b8e862ddc3718355055a18c436b82f10de60b142b080c709c6005409d46318c620a745bb86e306aa1bc40bf87cb0de6002c31f89fc8c631d0c1aa82ad053a05fc43682f1058a031c005801916ee1b8c37886f30ac2138c1df429d8c620a747c88733055a0af46b18c7691a70af44928e8290ab0bd48618bb8853b38ec3188b770dc60d5437887030de615841928b1f031e01ec332829d158a0ab43a1885509ce1fcc68481411e8d18c600a874316ee234c50e8a3b13f623544868631133d243639986e31bc60bbc62f48d58de20efc66748d396ee1b8c1aa82bd064a234c4fb87030de21bcc801819f077d234e5bb83550945224633a898090ab031c16481e309be18f2428c4cb002921266c58964899f133c18e43dd87ba0c723f6c73116151f7e038806d0b61154e549845308ba066c26b42639de644041318b9315990cce00c8a550f96154c530858d0b2624cc199801503e207b452f89dd138a0aac5448fc90712056c13147cb803205fc0a14553803211fa199c3330c790e0617d89c4866711ac1f28561003216342c98a290c7229540798a5f070227742a98a370c9e0cca1c0c38105a20b5c17880c7174a1b0a2a9c58d0032164c0798a5f145229541f285610aa6136459283a68aa700642c98a29018e034c4d58ab52286147406285530a091ef67e28de90ab90afe15f8cfc82b305645584759893e16e430640f9885603e43ac476f83ee0baa364c50f0d530234272468b964a2ddc08a86b51fbd0ae615c880289eb3b4435486f314c1085606e84e4838f0054768406382fe198c0e382dd02be1b24031830b1966005410a8d2f05de13d463c88bf118e19d483242158a5a085227ac9c3144e29644d48a41146a294c2e58c85198a3d3a031c015038e057c0318a271482294c0eac4b909e9018e0e382dd00c61ccc364817f1a363d64816815f03aa1c2434585bb0941075645f8cef0cea2a6a031c1c70d92012c0bf82dd0cc620040ea83af00c6016c177902d02be0aac47a876f136e28bc6368a308edf0aac0af87cb01fe211c4dc8c6d147913d64e189db21b6296226ac05b08633aac86341d5948228d452c88f1117e33bc4638e2503aa1ec41df83e507f61f7a16ec1c7214507463b78a1a838f05fc3de80150fca1fb40e882dd1392071c4de8a9d14c6316c4df41c7882a27dc0e38a0085bb0c6c65941d182fe198c3de8015205a057c3f287ed082a0bbc697843103a20b7427a897911f624f451c89bb143e268451689d3157e248c423856b0ade22fc07c8cef0ee2231c26a8c3f172113d64fb856313f510c600a87e50f7a1fb420a843109ea27dc2b189b9147a071c4e844f5948e26ec27a8a1e88631f943f687bd02fe40b420a843113ee291c4dd84f5838e274a218c533002a1f9469787ed0cc605fc42a88bf118633bc4638c9f19ca27dc2f18c7507ca183481c8d4685bb34bc177804b086228e450f89a1145a274c49182dd183d10c638482dd0e1222fc46188c719ca27e430684f5092e0fec21883e509a227da3f6cc050fd920ae4248a1e9003198c5b247ed8f7a016c3cd87e58cc620023dec0c30cc6023c3c6c17f205a423464889fe877703a41dd477781fe10140ff8daa832306443594711a132016a300c09701261802364c71109961b243bb801514811c4633187110f1a362c50286630e221e346c58f908f1b063c50f47118c06063c69546c982fe12e438885bb0d921ddc52c8c5b14a51dde3fc8f908e231c4433186751496362c50247118cc6291c6c58a008d9316cc7ac41c7848a071c39789fb038e1cbc4fe817f0b76215445f8c9f1e9e27fa0e3c20b048a057c0e3868b947212e4336caa91489071e122817f038e19343318da3141a16ec72041c7838e1b422f1cab72221071e0bf815f0a66147c23a8d5d1415067e3998b82831f20740cf87f90e6d05fe0bf8a29031e2be47f0418f82fe296c0c785e2833f207444f873706160c540258196831f28a4107824514aa19b40c7819f1389063e52a82450e22261c105818e825f198c1fa8b6f025e071a336ca5b14aa0914514820f033e27143458bf9140e0394336468b841e09144d5819f138a290c52687151432281c397881c833f067c0768a19146e261c6978da08cdb26ac4ee82ff0e5e29545148a371e9e21cc67a84f3103a109e07a858682ff296c33686c9084e05fc2f1418f94b6057c34589c482ff063c265817f033e1ddc52a418f94aa132c0bf8a4d1432063c0558777940e057c3978b691b491c467fa8a068d171a2c6d246c98996057c3328a55002a05fc6d2801502fe19944e28fe114aa296c0af868b81863ff402d466d88fe19b453084cb02fe281c3458b710e2228da345c7110cca28dc52a815f1cb63692336c019048a2982313c4a11481109e1228fe0841f40b434282a90c4e1c646828aeb11a619b42138687205a0aa434286270e322bac1c4820f0e421b4c005890d00321b240478315105519b6213902d0552))) (q (q (ReplayFast.packedGroup 6 0x28d2029c82708890076028801d03c2011a028c355130a03944ba801502c201443e3896880a303944ba8355130a00540b08fcd07ca1bf406380a1033225c403a807700a601e402880550422027404f80a3080a1074410879501fe046a0b0c0e50322262439d819912e201d403b805300f2014402a821112f2117c82c885d0e8e253a072c0a1033225c404f80a3097e05840eb896481430d544c28955066e00544ba81a5131a03944bc80a10c9a2122072c19912e20d544c28955066e00544ba81a5131a172c4b68191131215b403a807700a601e40288055042203944ac809f014631c45ba886112d233bc46386690a6601243f083871a8d06964aa833712da06444c48355130a00544ba856d01ca256418c807500ee014c03c805100aa08440cc8971013e028c005897908be31c45ba886112d20a2c463872903490cde0c88989033225c403a807700a601e4028805504220d544c280e512b2027c2678337131a002c82e8979173e25a219bc4cf06aa26140728959063201d403b805300f2014402a821106aa26140508651066d133e1aa89850a5603944ac831910ea1cec1aa898501ca256418c8191131206644b8807500ee014c03c805100aa08444b2873312f2045c19bc89f12d106461aa8985066e06440cc897100ea01dc029807900a201541088355130a03944ac85a5131a002c39089790d9e25a45cb84ce8b4b06441aa8985033225c403a807700a601e40288055042203944ac87f512d2149c2d240a1833225c403a807700a601e402880550422028405187c283230d544c2819912e201d403b805300f2014402a821101ca25b400a897512ca1cbc2f7828b075a19440c889788bdf0d544c28965002a25d40cc82ef12e2027c05181d702c325e422f816083af06644b8807500ee014c03c805100aa08441aa898501ca25640058419131a1fd44b441a59bae075a0ccc96506aa26140728959062a06641be898c83330d544c280e512b2067c2f7898901ca25641aa8985062a25e43818355130a01d403b805300f2014402a821101ca2564050868d196606944b481990c820e622f7c0e512b20d5405589848b4b3b244b245838a1e0fd445d4555801a2d5227fc72b030913d62928af486ab25f41aa864f14e222846498d390d0e260226dc00d1665133e4bc85b720b1117e2db85c10e750d564b288911312117c392898d05ee0bf44ae835512a9117e37c837905ee25721aac3550d1226021aac0e512b20a544b4865b0142028c3598bcf11050b26333855483d703a454681eb17bd0396072898500ea01dc029807900a2015410886570d7e03944c282fb11422d8403a807700a601e40288055042203944c28657059103964b28891131203944b6801512ea12e403a807700a601e40288055042230144b086ef1ffa13fa072c8911312039457c897881cb22444c480e5066f25d4765896481cb0d544b4807500ee014c03c805100aa0844448898904160cdc08789550e2a25c428880e512c90cde4ae845f12aa0bfc19b445f86aa25a403a807700a601e402880550422194c22f897109b63f6222fc89113123fd44b2433786aa25a403a807700a601e402880550422194c04e809f12aa1c544b88511066e161c41080f50cdd0d5610788911312117c4c687210e760d544bc807500ee014c03c805100aa08443298d3911123394051881d100225b4638897088bf0d544bc807500ee014c03c805100aa084444889890ca6082c381868d1a7222043a380630a4e394c4ba815f083f16ec63c4355912226241aa806512b90d5644889890416006e15e83bd112a006a0c8c07500ee014c03c805100aa084420280a1013a028c005898d0d1a34e40c8888312ea206c00a8fcd07ca107a19bc5a5168e3f62164c0a1013a1f4a13bc6bf0ac612e460942418cea13fa0ccc979131a416481285c10bde25c20b5c939124624d2067c271053d02f600683011901003609d88910fe61d0c5bb86e306aa1bc415686f30cea1a0422f800d099602f42b980cf106a0b2400f874f0ed61dfc3e6824106063e3a067c0bd0fe62ddc1aa86750dc61a04379845f112215cc010876b0f9a033c2a18d64817b00342658b770dc60d5431886f308be1a044488743057a02f419b802102d6082c180879b1a46180c2c1416b817a0cdc5bb86e306aa1bcc34086750fe605aa05ec6f102763e3a006cb77027600343188a250dc6045452f827706aa1bcc3a182ad001202f426782c8801b09dc5bb86310dc61a041aa86750de61fcc19b800d145200240b5c0bd02d6393406781db1c661f2205ec02116ee1b8c1aa86f308be1a0433a88910fe60ab43a7876b0f3a1ed43e6831d03d2033c05e8198801b0cdc0108b770dc60d54379845f0d0219d444887f30e860ab408a80870ed61e5c3e287b5019e13d4162830103d200340ccc1db033113d65bb86e306aa1bcc15684ce866f2ddc37183550de6117c340867511221fcc3a182ad106a0b24181801f02ea1d3c3b5877f0f9a133c120427796ee1b8c1aa813b0de6117c340867511221fcc3a182ad0a7a128c2b986cd11de24c43a7876b0ece1dfc3e68277106a0b24181824084ef2ddc37183550de61fcc15684f4819f1b8c1aa82ad066e393413b80ce8c6319d409d8a570e860d5415686e316ee19d417b8ad9160a006444887f3147a2514379868108be) (ReplayFast.packedGroup 6 0x27c36188990e8e226c59283090142031c5f840a1968209ac6058a1a813f1b0c4508abb14b60a54049c9c500fb3d3c52a403b805e09fc67d803a8063279c4f180b113d100ae01380a3052a105401583751efa0c24088807d006209945e8402b804e028c14a8111082a00ac03e803106c60a9c1cd8283068900c6697830902220bbc361889b11322c945bb88050e8e00c41bc807d17e2031c04986ff0ac209ac5a082511439024e52684350ea501f636188a319ca22645a1889b100a2c941778d2f00fa27145268a43086a28a451b89f3010f37f414784f108e101f601780511146339444c87471a6216ac386870904fe2fd44f389e513c60e5c34986890ea223f441380f080631af476887351fc216ac3868389079e0d3c1b1809c805714a407480311e35009e0518295082a073c2978027010e01f4038844d095e027c38785b50c020a9c0d28ed106120af4361889900561d1c192836301420f3404983890e1a1b6a050c051005e1b0c44c87471da229044e18a3514c23bd4680827f0cba0dfc4788e1b01e1024e36188990e8e226c4028b77164a3b44049409f810e01f4257844d004e3b4429781cf01460a5418482bd082a1af42b0859b08d61b0c44d889900562c945bb88050e8e0c94050842d07f6027c049c6f3012602a404d8306815319744db409b80a22e640f040939da2026c04940a1864a1b0c44c8747113620145928ed10c9a024c04d80550e2e1c2204dc05105de2df404d88ef03a2287477d81690a95026e028802f16fa08e44798a2b1df602940b480a1082d024e028890f14c228a451b81e116f9021e3988ade80fb14bc1bb8f7d004e073c051841506121b0c6c8802b91321d1c44d8b77164a3b44095807d005603d409c80c7010e25fc4658a1c810f2a143a38b990f52021c4f383b313e1021e01780511a020acc5dc8e7100aa1fbc043407d80a22ddc768890f1486298451489f30ada128c33f86ab0d020acc1ac83dd015100ae5a18a85175223644f340278a5e073c01581d706ee3a04604860301461b0c44c8747150a01f40498155095a18ac04d8285004e0ccc680859507f9026e0e7802b0a5e075c389409386ee06340ac8027805e014436188990e8e226c5bb8b25050a009c4f889f313ca238c4f180a50f5215fc53b84ed0135009e028802f150a1d1c29e82b31fc239c41c7802680fb14bc0e7802b03ae0ddc74080a30612024c053803f0612073c29781d706ee0a2c6048603052a1054142807d145228dc4f982b31add01f6028802f06120ddc145826d0d86226454287470a7a01f419482b3071e0ff4013c0270956200a19bc335067a05a4330432980a200bc13686c311321d1c4508c9313e227944d789e31a021ea42bf865d0ea220b42548329177e27aa194c3890e0e36dc1e6407d8d8622643a38bb900fa1c32015c6bd00560c242ee85e102aa14bc0e780a7007e16d460480a3052a11fc36e86c311321d1c5dc870d00fa0d8c844407d87121b0c4508b6105160f344f289af13c60a6403e865d05ca086a183c65d13690a2e1cd834505060f3211cc0510d86226c59288190afe078673e8efa81470bec05141d7895e162c31541a581d23df41ba8bde83231cac2f2862c8147028c0a1c30901cb036c16940a3806600d61bb829506f2270c1b189af0dc60d3c35e803511622edc715403587e626d437985610aee167c4dd8143039e12bc297862b085a176c4a340338a5203a47be837700630fc4272402f928200d449a80e5014606443268b67126200cc017803110021b4c368892d05e2147c32c8919123a233c49082ab1c2d0646358887319ea1d6c07280a3006600bc01881911242233c48e81a50432078c17582b300b62b4c49441a5814600d449a80e5166a246446782f9123906464398cf501ca028c1c982f105e62dcc48e40e59292193c0728a6a82370d8c74c8fa302ed028e051811b01cb228455d86b0814724a407289210146252432686550cae24b448e81ef060e0164678837682d7143c5a7416187ea1aa208dc0a314d62522072c0a312920bdc0728899150a0e4a072ce7b0147028c4a686751289028e3978928806b05ac4a88191006a1ca4494403581ca24e425f8031006a06440b084fd108a33d408d80a3034a194c48e41a58da60bc46328393124106460c8811a8333204c0f685a28323193c4a4416b806a039449c84bf0062172c27e88c7117e13ac346816a82c3172c2db817f001624f208dc0e5127212fc0198031006a36aa072c0e5129200644a88033006a193c3468c2b0c91039600c8951006600bc01a801501ca148c7e6858907ca1a3408d864910e2207c72e84208237194472e892c81cb00644a880e510822aec01980350d1a192a072c01912a224f42e08031006a13ea051c0a31292193401980350cc6039449e8d7b102e2b5c32340e5814625243268033006200d4005817f0d1a192443887ab01ca24c47228939097e172c27e40e589d61372051c6bd028624e425f864d10ca366a050c0510b9e1744360889b16ee128c12e856d11321d1c40286e114ee028c08a80a0814701445d384b9100a2c942a940a180a2097425c8b27168211740b98a9306be02842e885cf14ed02862a583290e19027e52e8a35144e298402a8926813b278c4f884a313cd01e64ad8077915e1bbc52040759542040411c40558d96)) (q (ReplayFast.packedGroup 6 0x358a0fbc1f703f6094a242caf3021110de5dc8dcf175110ce02f880c88270fd42198437090a104a254c8c51e9d11f60978511017e18d4235412f81da1f940cb812f0095119e00588b90e42119c743895e88ef07e409c41998cce0662239c6670332084a238c0710de911ae5b380ed16de1cbc18d446786620554802871a825f04bc0cb445f8b3a1bfa22ac0e9061a07bc16a444797660c5444f843f809a0e1221ac1ed1025088e1fa84690446204a216c1ef0cce204a1f7c45107dd10860ad87bc883b083c6d4424383ce0d6c2d341b78fd6090c78a40e394ae0bdc4eb404581c606dc04a8044883300ac40143df949228cc7b385b7003228fa1ebc5510a9a0a0c2b480a086db34cc48a89c085c722645a188a115760b8c27c4345918e22fc23e403b8a5626841558567097e338c18e879f072e20f442f88bd188200ea029c80516ee0efc33a86f30a96151c340867f02d20f7c23b805f00a509e60c7806284a70534084421b939e12fc4e842199da208640bf412384160bbc0918a2b139e26742b682ab1bcd08661058c010ea901d6179820b147605fc5108a2f07ae00944d181cf062e14c44a988ff1da20bbc03a8219106220e45a187f715ba23643d8854701ea0db409e80c7009e0b1c20a81e51a9d0866105831714a6288451d87330766031c13c8aa5009d048e2e588cd141a0f3c4cf40d183fe010417c8cef0f7e327c10c821b1a6e094c1a2408b85f222c445f86810de63264045816f01a2048a203c755145d0fc620c806287d304e404e43d1936a266c50d8a09079f19643bb43c781e202721dbcc0113fe1a3417789f913f626c44fa85cb03fe10142fe4133936e23344d68991136620ec0998fd4875726dc4dc89bd0fea26ca1d1ca2f147623e44d1429985323c141e7405180a21a0a07cc05101f10e4e0288d52805f00bc0288466870f0144017843e86bf00bc22a406780a200bc0334355805e01442234345805e01441d1433380a21de2117c02f00a208ba034c05100d10ca60178c4a802700bc009430780a2202a15dc02f05750466017805102310b860288584858701441af42b780a200bc42d42a780a200bc7284145805e01440a2429580a200bc776428b80a23bea142c0511df10a0e0178bfe84ff01446444273805e11ca135c0511ab109960288d9484bf014467b4251805e01444524239805e388a0f0c02f1bc1075e01780511ccd07460178cda836300bc0288272831b00bc68e4159805e14da0a6c02f0e8904e6017873e825700bc0288a76821300bc028877281e3014401787ee81af00bc0288750816300bc0288768810b00bc0288084815301443a740a380a21daa02fc05100bd02860288766813f0144549409d80a23092043c02f00a21ffa03cc05114f901de4fe83b713f100d67698db0806706c424a40319d9e01da015c2b313dd009e013802b039e00ca015c02710a6028c015803102860d3c1b18077006a01e203bc077165d00d601388530286197401a4079877e1b045be889b1482289c08489f08067147418480db228604e2018c027006214747bc4031804e1fac2da801900561af439a80a3061200c400c8fe1050a2c54824403186c63e8a015c30901b62fc2013c02715c2028c0138033052a0c24088841500f21b0c4518ce5113620145bb8b2500320efc043802b00620d8c5b1839f02820d1404d83cd0376184450f8a391a7e105a04dc28304bd00ae02886c311362ddc00c83bf05de0af4574802b11e6286c5158b41094605cc33f8efa80571b0c44d8b77164a00641df82bd01422d04063802b0de619fc04d402b80562cba045c0510de619fc1af408780a2226c59283bf05de0c94159808b010e2ba4457868106b219fc04e80a11732027a050ca1d0b6e287a04ec0510141021e028832501160acc4518ce511322d0c44d83bf05de021c457868106b219fc04e80a191e6286c04fc05f101a02c204ecb2509ee2f94028867f00be182c40680b1143d022e44d8b77077e02740458ae9010d022e45786f2810f228c67288991686226c4028b25077e0bbc52089c3146a289c0438a4a80f3006401982ef052a0c240e7852f0e56022c361809f00f2226c1a78b771ace027204fc019111e06bc1e887df204e17a4316408b86c60b0a015c36305a5009e0158027080e0dd47be4027804e028c14a83090222105404f80a10d86226c44c8b250e8e1b7c054905522b2022c6b78c0b143d022e8ac90550dbe2d0c3a386b9011603c450f80d7149503c635c85c117c60b8427b40d780a200bc15b82b50d72340408882bd17321604014839505c21fbc53b84f90ef6035c1d540a98dbe1b0c4518ce51132226c5bb8bb7015203c4159812b069e0d8c37989f082571b0c44d8b25157203c435a8cdf168103c601780510d862264542874711362ddc59283fd1ce203c45168a4b11f61ea42bf86f309da3d32078c051005e1b0c44c8747150a39c41fe88a319ca226c1f487ef0ee629dc40387871ade23cc4db80b1097a388c082876e81632c9426883dd154502a63a38a1b143e289c0a685c10dba00ea050c0a306f20c240508a31144612dc1e38bf08143028c01580270d862264542874711361d8c1bc809f0152311405040a980a200bc372853d0d7217ec1fe8e71181625bc34480291b96286c3a883891f0a12ec4138345046630b2050c0a3004e) (ReplayFast.packedGroup 6 0x19e009818317862dac2658e3e8067019c00981830066032e27e8e3b0aee21e44fc40678026060c019832509fa0af400c83850dc212e471d8577099616cc0338b8b09a2032c41e88c716ee218467d8df7084a0a2a065c4cb21ed019e26584fd04f1014e4fc899718522802009c3af0026060c00c83851c7615dc70e8f910e522f041be880111a63dac6008e1f1af2016c4188b25073e2b5c42f8cb92169004e783801309fa060c00c83850dc212e471d857709961bc403388ff13fe1fe45088ca710c2217c46380531a8d019e1d78e3b002613f40c18019070a0eb4088818300320e1471d806711ce1fe447540678dc212e42bb8067164a201434584d10d0219fc2a383db08660fb2033c6e1097215dc41e885f00ce134c6778cfb0d021aba033c57710be20f406a86af06b6074a009c4fd030600641c286e1097238ec2bb8067046e275446f89cf190a03fc426883d108a2c944028cf509a613442a380cb07b611441be89ad079e0be40ff8013056a0baa11bc067099613f40c18019070a38ec6bc883110722d0c56e90f70e5208dc4698e1f00b6252c74c849517420d3c704809b1cc108de0c18019070a019c71d8d7910622d0c27e84cb06fa43da033c06709fa060c71d857706fa2132033c99d09fa060c00c83850dc238ec2bb8019070a12e44d188d7132626440ff82ab1fae0c7435d879f1006258c45b883d109620c4202828f0a8e2a847ef84510026019c4d28775047608dc1c3427990622d0c87b41d38dc212e42bb84a3116222ac45a8cef0fee339426885470eb2109465383db07da201c41186750889060e2658183002a0e120c1ce3b0aee05fc0c188bd16ee1bc426581c70b7612e4402854708a61bcc12e854b02d2230c67281d300460f6c02f880d194e0fb20e9c183117e33bc71d84b91ef5060e71d817f0b761bc4374817e81bf0d3c103401b89961ca45e185351bc60c2c36984cb002a0e1400d8cef15da037a00dcde306161b4c26580150de216a41c286631162128c1a7801a81bf083c2658015070a198c3268098812b23d433a8a13012a293a04cc6f10cea3c944d28a13012b03444df401b86161b4c81482d10c7606bc0f880df209e074c6768073012a2dfc1a6400980620ef4018801b112a0022032c8c70ae1002604c8065070a27d450080091402016c005838502fe060c5608279051227e42e58e6313fd09e64e4800b053605fa0c1c72d17c1002602d89c90306265c005817f069e09e44fb848f0cca00244d84279939212e45d084490fb1060e39685310daa0c5c0058e4b030605fc5fe8710803700c4396852d17461b54334827903060c5c00d89c884f300c444a872d0a5a1b545d1866900ca0c6a10cca0113fe26c415984a883f71a540fd8ca4823f1a845d440558a4e345a018ca05023e09e40188a530876294c0188a61023e0d2402a8279033e08644e1434994a600541a4811f04f200c421d43499c8a099a08fc279142e0d2408f8a4b0062071c5308a53002a0efc3768780823f145c08f8ec91409047e28b8f4304f204a44d48a171386010401887170692289c0e38a6113b60bfc069849901ea047c3c5874707820fec59d8eac87830d245138279025226a44ed80d313860bfc50b8041093203d408f83c10f2112661a4851700621c5c0e38a610a0a141c2da83fb22520f064e18279142e294c32880310e2e340a1a4c03104f2285c2888a051d92270c32f8a6106922dbc5b383c10772175c650907d068d0d2628882790bae413c1a4434587ea085213cc03104f2146c0ea8a0484f315fc51a8663006226a407f8a0500d6292c0ea8527002a0d146ed41d58cc601ac764827880d71ccc03540318062002c00c858b135212640ea85848b17075401885330b0b164436844998a36149c5748a35077e289c0ea8c4f0b16276a0eac663006300c45298019070a28144c18a27142e002c52587291bc60eb451a4031940a26a42c289c3142e002c5258019070a1ca40ea89db00660c2c0188a5300b61c5451a8b6d14b2289c25c8ffc83ab1ca40058a4b142e26a42c289c30cbe242400c8385057a294c38a8a3514b207545b3849907ca38045878f4e83ab057c15e8019070a0754513458b96d628122c2c37d140915fe3fc8a048aa72e0c3cd455186c60234814453782ba18dc569451f8d0219fc04f44fd8cea13b227dc0cd01aa0fa227cca4509ba28ba278c9bb09ba26da276ca47146213762e085b702fe00641c244cf9abe34c44f9432786260c9a198c9570661046e1c286bf147d00ce185872900162d8c74c811b0066252a240c39509010fe66c98ccd12ed0e161fc89fb0e5e189a098c30f03de2d641c2813100991336055812f05b90fe64fd8a3d07f22744083847c87f328f41fc847d8cea29021fcc4cd07f22e0c35e847c899b0fe45c189b9103a200433182ef16d62744155815f147a31b451d43f98d7a2e0c1fc881d00c50fe651d8a0d147e05fc5c189b9099a267c17c84cf00b634c41fc44cf899e189a1fcc2b3071e0fe2266cb83137219640bf83171bc61b54515853121d628e223eca3b1372283432f82bd147e002c6028a3900b6129c0af8a3d055a0bcc7fe8f4f095221c41c4881f19ca1c6c45485b51fea11f44c78a1d099a329a267cc05147d12b654c8f6489572024095437d862a0df21f7c3db08a218641f742538e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x24009800b02fe01b41db81b7139e275c4ea89cd0a46099c764864d135a07fc58185b50b9601a424e8dbd167d06de0048013001601b43488015024e0bbc51083f107a105864638fd48187058450089c901860ef20b0c20f00da03840bf8161048a030c03489cf13a63e6c49187e3117e072c4c9416181c2058401880130aa20efa0c5c3ab0746300419041618062004c03689cd031e3e6a070c06d0e520e7c45440dd8a4e198c20940c594de2692057c237006101b6057806d00260f02036c0af00da0efa057c0af00da0054034815f0036030c4ff89f70972179a057c06d015702ac00dc01b006101b61e48511015e413c27180c500da062c88c40c5815e413c14d8073224202bc827829b00e6031428884e52286037431a851116de11ac18d82670e3d037628880ed1d920ac2062c0af2286413c0b5804d0a22138c272829b079218d40858263036e0dac5b3829107720a1c31c822b063502be1e48511159a141c0628491011a038406e8411103a227c1fa8663025e186c05780190c2a0b8c0b040af9cba11c405785ae8793030483e816b0b0d0b4607f82d0866336f4198403b806213f410780691e0e057c01d43c1980a00c21dfca23180a0ef633a8030876f1ccc259438593ee158c4fe403b908e1b8429180ff0076264a168c4bf1d7613da158cf9100610a6e288879284cb41a451642378026346a0fcc05b13dd07ce0bf8a5e832b110421e83e881670994158829a80eb02cc03a4157811a18e486a411b8dfe0d3c42740bb85620532034c9fb00d228ea058c16d0589021644c8a851c0e30ba034c385147e046c4e884a1148202c477b85c3147a290c346864f064a07cc51c88f705560bdc6a48a7121be2efc44d88a10b8e17141ca87431576021469b87b50cee19e40f4806881630b442508a4101762c242b08157141a28f41c28a3f03e628e450e86550d7e228c67288a11576324c381811b13a2279c1568f1120a212dc2538687197a2a3c65383990c2e100c13781950bb202c442b415781760b444f38a3d0f120e1451f8a1d046e1afc4508abb11361d0c44c84a114822c24392811b13a20ab447b905109761a1c0ab89b9060237bc0fc8df905760e6e33b809c82af0e1451f86bf11422aec65e83fb0942290408d89d1055a1be4333811b13a20e1451f834f153208741f984691d7e267a05dc11b13a2279c1568385147e07cc51c8a43099e02ec51e864f0d2e1afc828879911321d1c693815710d22e2424283c88177046c1c28a3f03e6279c3cd820b099e290c51c86550d7e228444c8c930e8e055c4348b89010a1a3425387d701750a7e12b829e85a3279c2508a411e1e0b445068a3d070a28fc32a86bf11321d1c6e38a4285a3279c2508a41070a28fc08d81f305a2084c5848a43099e34bc58942d18b4606641bd8f0c82331a3c08c4089872a022208dca3d05a20e6c08d88a111322aec3a38dcb13ce0cbc4dc8f4f14750e6e23e83791692290a1c3c00d19c107ce0f989fa86b7031c68f434d8a1a1d5a1a4ced305c7199c21a42d58ec619ca168c385147e193c51d429b89860c72144c00d1d6d09e61558e7081230e6c048426185c61b120f9c4a103e5096e17880cb83de032a120c173058508ee359825b08b2027a11bc3850c9e28fa0f9c8951481071e52a8019147506f60098030830316d46978ef3037901be037850d0301067e21084e6832f159c65a419184c2119a0b0c89f0a4e07540b0831a83071bc400481970a4e0fd416584e08263034c5908b2882531a041284123944a12e409640db9c660282068c519039e0642065c0db05a902be11181f3102502661558ada812b0a7c045c0850fad019e27380c7091501964518ce511321d1c57d40258b1210847e6401b93ee004e0098025003642dc03340258036004c2658015070a009445884a3069e019c18591831f310096012801b0262019464f80251802004c005817f205a006c0338e5b222101962658015070a12e4009800b02fe40b401285cb1246019445f4075815e0ba2033c01b004a132c0988013001605fc00a8c0100ce04a41db4067899600541c2856d09721bc400d802502620af4009800b038e05fc4d8899713ea27fc4738e0f00820344045401b8026006c0cf8f908037009400d8013025221441c286f10996002c0e3817f205a019c2e885cf00ea22c445f84a3075e221c12e835d072a19fc12040758026009400d800b02fe1bc426581c710a20e14094902d0ada12e4677805318020ebc155809480cf30042b684b918f222fc67780530131006e0128851070a006c0338c0100e9006e009800b02fe067c59c801a80cf21440334075804a1bc426580130016071c0bf89b713f21ccc2598a2f0996048c2034067804a013c1c2856d0de2132c009800b038e05fc06580750d1a13a43fa884700ce27d407a8bf280eb004c00584cb0de226f4155807513fd032e4e587f513a9019e4ce89990fea268a019c9f513f21fd44ff40258de2004c296800b03aa3e4200dc9c9132e15b401289f880273e4401980131052019c0c18bc10035019e01980130306146c5e18f9080a7008c00f84d68067032c033818300320e1427e803300b612e402940cb819616cc00940cb8196019e783801303062f0c033853316d638ec00c83850dc200cc02d84b90cca074c1d68e1c83a728444d98ffd1425) (q (ReplayFast.packedGroup 6 0x6c0af800100b6002472d84c91d56272c4cc838f05ea1552019c01b0002016c0198055141e002c004873309921a44291817f0daa266475589cb071e0bc40068d7480ab149c00d84eb112e0c5418b804b01b900ce26e801b02be000402d80331306094c0bf8031071e1c3445e800d00aa272c22a810e80ab1fe400d403380aa00cc02584eb01b900ce02a800100b60acc4d9899901fe0be40198069106e211467a82eb03fe2842019c0010066016a02ac00100b60acc26e801b02be0c5402a899911d603fc030806900323b2c0bf8031071e1c3425a88bf117a1fa44638b770fe63ad427b84c3098209ac2be8797101e0ca410181dd081a0cf4040814e80c3000402d8837118e22fc0308ae302fd01861be801a80b3041c01840338032047c0bf401d801a1504018401b8002016c35e806d031e00cc0558059041627244fc80770036222c4cb80ff00c227d400e89f70d9e21540f9801900d21c8441b8031018b003441e401d81fe1a9c62780d30aea0d441a9801d067101860c784a7082a02ac4fc801b132e03fc019806d00ee2724000805b0d7a21540f9801900d203140978837118e21846aa902a803702ac4fc8033139201640c7800100b6006c0bf8ae3117a0034018905d13ea09144ff87f500d1006e02c831900c227d436c80550035018600c805900660184097c18f0156129c036807700662724000805b006218fc28040ed809a28ba030c7211236052202cc05905620184055c03300da000402d80ab025e1e6a055c0ed0155006e390801a825f03b400d8019029603b64ff812f006613ac036800100b601347c8803101da1e6a097c03303163e4409780308317065400c803313ee004c0c58030832b00cc036800100b61e6c0ca806d0cd21a920cac00100da00cc02d879b1ee600542668632829700cc0c5414582960652070c405097e258a062c00100b6006403487211c5200c2057c14503210166000878c806701641888e03031e031400a80690066158c4fb4033818a0054034805900da02bc6948b19033e004c0188721006605fa057c0c5015e1994062801502be000402d80e114fe074a070c0c5002a01a402c818f0d7a27fc4fb80e1075a07cc46e89f8818b29bc02cc0c500b210fa0c1c01900d103160db8031002601b4000805b1a5606f439b80c516da0bc40c140c5836e06f40628030837b27fc0db8031002601646958031031e00640348567009a137410b89f4836f01640af800100b6091415981b700c213ac4ff804d158212320dbc00100b62acc0c1c5f5043101660c18663061e1f3c02c81ef1702006a0c1c04b0562060c16e872110020182062c06d09fa000402d86e302fe00042fa8ab3126e03120cfca211a9620ba0c8c3d70aca15320c7c06d13f9062e390814980da00041c140e18002016c1e589f7002a01a42dd85630f010316000805b05662c445d48e0d13f1030e2918001093a137c7e6406d9f220022026c045009a1444036886d062a3c3c1de89be80db0ac407689b0809b0114518804d077a01860008721032101361be89b6808b082c0058001009a00c410780451172119c1c484931866260c0838924808b083c10587210a222f9c6008044809b07fc783806d05f2013432c806080db01b44358f4f107e3daa036c00100b600341d786750189013617c804c80c31444000805b056627d45e189cb0b0e0034243404d841e01160ff800100b60acc322887319ea109c175403b856606fc07d838d02920bac3f4876c800301b4030804d006213f4022803b02be083c070817f18f222fc64f85e3000200965228d571fb90006030804d00620114070815f00da05fc27e8c79117a2ddc0128b5d046e22fc34080c30ac215ec2b38069031e067c06380011ed60c5c295810a8003231c3f487710f1e0aac08880ff05ea0004689857105d60b1c05083e1098607640a640c380c20134018815f00da0114070817f09fa31e411b88c319ca329c33a818f1425013660280458076018401282ab00da27e450089ff1f2227f44d8803105e618bc2548abb0712230445c8c0b02fd00ee030802505560af4036803b002a0bbc034804500ee28044fb8385025a2134435905d1f950116030803b0fe2049c20081bc8077018401282bd00da030c2958527009a062c0188f91062a03840bf803b008a19942328ef308423bcc27383310c0d062e061852700c201b41228069180a27e403b8a0113fe27d425f8e628187018401282ab00da057c0618031048a01a40c589f900ee06dc18c82d1132d06de122806900da062c4fc84bf13fe28040308077004a0aac36a87211b4e05fa0c5c3151659030e7648f9080c300247c880130e6601840938315089d01860308025057a030c291818b050212720c5c00b02fe01b40db895300123e4406180610e66057c40e820f031506de034800900da06dc25f8f06836f00240128f910186099c3268733001605fc155806d02be20741078b5f0755030e0048013004a0aac036815f002a0bbc2214061804a00240098f9100160aac036815f0992362c00a812705de2a4451089b50c9a2d7a012c0c30012004c0db89c913ee0184537802480c3030c0048013036e27dc2918b59139100960db89970186002400989f70a4627244ff806d13f226c40128069097e0f3c03089f4804b030c0048013036e00944fb41b78186) (ReplayFast.packedGroup 6 0x15601d80410cb2057c000805b11e628b434684a70e120fe445f88c31036339424d812880770054019803b02fe006c004800b0d2201544d08031022e01344ce4055801629bc004401d8012002c00e8a6f0016002400d844713210136005806d001100ee019801b0012002c348830b003201a43948983178600545b689a11cd200c427e8567042d0076005801b00120c2c00e804d007600640348729097e2db44db403b8066006c004800b0d2201344dd84a711b610546ff815f02fe00ec346870919e622fc46088c3193e324c6728645002a1acc12b803104de0942026c01b0012111c005401d803a0024005806d0016002400d8447136d00ee00d800900161a44185803b1d961cbc5b68d2e807716d40bf801b0012002c348830b000200c427e851116de05745ac8a9c803b00ec00e817e807700640348015006200ec2b3801b0012002c34884eb09fa085c019403b80360024005869106fa26ea00ec03309d6006c004800b0d22057c3fa8c6100d213f4765803080270be43a6400b8016004c01880158036041c004400b8012006c68d80588013002400c817f002a002c026801d0075013606180148077002400c800b00363b2c018817f0002016c4e984fd027622f4374400b803600247658031003205fc019841502be000402d86030076002c63c8f9b027622f2005c009002a00cc20a801b0a22002c0858635062e02fa005c009003205fc00d8603002a0004005403b801200640bf801b1d9600c43018015000216d427e815d0017210c35284d480131af403480550012180c00589cd009a00ec2da85bb03e6006c000805b055a0df45e089b513360bfc5108a2300361ca438d8389095100ee02a80090c06002c4e6804d144201a401984150036018c0188ff51126443c1078c01133626d40208d99136a0bfc5118033082a3004107800100b60ab451088ef02be110c8828ca90952131c01d887307160d5411f81e50ee9018e4e6801b0002016c0318bc106fa23a2031c00100b6003442f86030066105437d404d8002016c1568a2100d200cc1778a1b1a96305c41e812d1445002e35e804d03e6006c78786bd009a07cc0058033082a03b40058069001200c42b3860309fa006c35e804d03e6260c0198415097e15c4463886118e50136005800900d200cc0af800100b60e3c03b80310912273c4ea821b1699002e00080090c06002c0bf80690a22006c02d8ec900ee00c42448eb0801713ac01984150036013478783bd149d002602a8033082a1af400484eb0016287c522801d009a07ca00ec01d0e06006c000805b0786210a00ec00100b60e3c83589d30066105400d89a105ea161c07a82e9003a1f9a005c05500c6002c00d873300022e0c8014063801605fc00d87330002016c5b68d63062a10c2004c0690012006c000805b0e5e1ccc394803113a62914516817f001a22f4433400980aa01a401984150036000402d8063001605fc00489cf139a275410d83b70b96148c4c98ec9071e24040994009801605fc004805500d200cc20a801b0002016c006883d00d612fc2e5807b1442358c2b8407b80d2002c0bf805500d6000402d8009001a20f4468803280d7000402d8009001a1f9c005817f0036286c6b18523133a1b541c782f5062a1e9a031c05500d200cc00d800100b6287c4e98a45145a150425f803109fa003441e8c1680ab004c004803100aa274c00d872f00d212e40af8b830cd9015601984a7002600c402a801b001201a425c841502be00041be8c01041e3aac166806b08ce018c45c846f071201ec04082f3136e0d5c4de408180360c5c26584b900023aac0af82cd00661054027856300b606a40408aed09a6134455080c707ce02ac42e860f037604d407a8ae51c2102ae5428b4308ae34b414781f6810300cc000805b106220e45428b4308ae2b741748d2d03460a3c582810103ed01ee00d801300621cbc0af800111a623d45d781a880d7004c018801b00aa0df4397806909720004755815f059a158c5e088d3026223d202ac01b002600c439780090002154c02d40338036000402d803300aa28240098031001201ac03d88930f3501ee00d803300aa2824009805880d700cc02a8a09002600c400d8ecb0002016c53f815f06fa074a031c00100b60acc03540558036015439487030066000402d837d0ff2198c4008b6b0bbe3aac0358063139e264c61489d680d7002c0af84f109da31b427c406380363f8c178800116d63aac00586bd07c601ac38185df00c600c4584856106fa0064034815f00b620ac03d899d136e28c40698d7910f62ca441881e503ce0d4c3fb8547028a105a03dc00b00362dac38185df00c600c40008eab00d60df4394815f175e23d2035c01b16d61c0c2ef80011d560df40af844280c7000402d801309fa286c4cd89cd018a31a202ac03302fe018c000805b071e006c331806b0ff20c544498cb30062004c50d817d08f203cc034403380660154293807703aa006a03bc5410035015600d8729103900ce00d803314263c3c1de40338066282c0bf805500db144400d830b0e4e2dba030c01b0b6a16ec29b806880ab01540198a0b139601845b7800100b6199403d40618002016c4e5801b00c21cbc018800d117a1f9c0198a0b05e210da030c00100b6272c02a80331416006c5b6831500f501560198a0b0a22))) (q (q (ReplayFast.packedGroup 6 0x5940478045083a016c372810f020e0da437f820f03fa01cc0f69073032a077411982c707120d0c470813b117a10e416a4165805602bc02881fb083a011402d808f03f200ec08386e5193222f43a087f3117e1e7c70a87e9071e030c05f86790cee05a46848335047a08fc0f0814d00620a542bc816504f105a61c786e5069e1bfc10781fd00e607b40ca8233067a05a4018879703c20cdc1018eb484f3171424f861283f7023c02281fb00b50146028803a848f1bdc37c81fd06e5043e035812f21c9014612381f9018a023c022841d015e016c372802b018607fc0878389072e0e5413c8b5f1606314425c84bd097612dc2e2886b10e604ac08480510e861d8c67a88250f0e30b411981db18de0164098897b0eba041213cc0450ca60312087c0c5008a07fc04788e1117e327c0874247818a023c022841d0ca6315a057c0af020d06460ff8624815f00ec04786e5018602bc1b486ff0ac208342dd8c79117e230c64f8ce5032206646538076832301140478f4f018902be02280af00761c0c01580c3011e064414886ff0b5a0de41bd8a99076a0f141fb84e7048e01541408d9700ee3dc4035424780b2023c34b81f90dca04446de8217048e16d469388bf0fd209e20c8c0c30b76023c34b80af03f21b9401580bf0dfe31e41a786790cee369c0c888bc84f30e3c17a8ca5155e07d4035829703b902be0fc808f00560114061820d0b76168c12585610dca02fc34b867718d622f43f988050ec602bc18e8671071e09e215ac0ab0ded0ac610782b0845f03bc14d422387ea1b22015c02b007500c633c839a805700ac01882ab00b2050e1b1814280630aac02c803104460b2c083422380560aac111805880630aac02c802b0062088e5da81068063016c02a802b0556016419780c505f20d8c061822300f62b840f985610556016435c86b7011e01140ff86531e9e00c4581886b117e16ec592888703fa083c269838906b601ca111c56100b60ad404786f10cfa19ec111818303e601140ff822f11c20b361c482c782b60d1a117c6b9117e22f46778c9f16ee134c2688bbd0e920f6411742b183fa01ca14dc34b051a06aa0fdc0c30b7612e46d341dd83f607740aa42918df21bdc0fe8a98832320143b181910a8a150c0574191900a1fcc19d8671047e0642147c219206601a2143cde9113a42e410b42818a522eea13cc6b90a8a0cf2057c6730a8e08fc26280ae8403102c408881502b2080406b4267894e2e6c29f861684cb09444e442638d322c72128c05904a229ac4ea425184a23d62130cef71d550946392825304a2275a129cb851d5509460c186eb1e1e273425c8d6a848b116435941d38032074a0d3c405034d06de33381b6847714f42d742378a7a16c2111c53d0b51086e29e844a80d3157403442198ab201a210bc55b00d1056e0ad8068841f1664034420d8b2601a20fec59700d107ee2f8806883ef176c03441e78b1a01a20f2c58900d107762f6806883b31bc400c8b5c83ab1bc400c86f281731b8405c41d38f6e01ea0b1c16304c9072e17b82788043008411d41bd872a07ea0dbc2231cb906a637081fc8347083403d419fa2ca01aa0cac0710959007e00f84fa831f199c19f418b83061cf20bfc58f03f105f63338c5281970c340654163885e030a0b0c2cf0185057e5fd81f882bb3cf4061414f85be02fa002c005017d052e533805a829329a402c41459a66031209dc55f00d1043e02280c50ca6043a09ac01900f62c4c529412385fa268a000c0010245038e00080e2826700047df413180020db2097c00107bd04a600083a8823f000420c402b800200aa028c00100a1045e0008390821f000418f410b8002058a083c0011f1d04060008fa081e7000483b40ed80023d8206ec0010645031600089c08187000452440bf8002241a055c0010e71023e0008a568103000439a407b8002297203bc001142901b6000853880d700045194063800214ea030c0011975016e0008a2480b300044ec40558002269a026c0010cd501160008a50807700045014039880a0982019c0011e26280a018c001193e2edc360831e803b0004540401b885218f200cc94300321b7a00ac0010d7e2972009c19d010d002e0008a071c1e27fc5018a0500723082004c52908250006004800100d1002600e804d145e12fc00d800900161a445228033094e00ec265841502be29bc2238015134630044de80310082159c639886110be206c4028e011aa2151c33a83ee800300740268a2f003600240058691148a000402d801914de05fc4d18447002626f201dc00b0036002418580010b6a00ec022851116de2f0c0bf85bb02ba01a2022c01d00360024005869109f100ee005800900361a44522801d8036002400586910066000402d801d00b2011401d80610d4622fc6f2403b801600240368033003a005400d800900161a44022803b00aa00c2022c03b0066105400e800b0d7a01140f9403b8066007402c803b00c61f2c03484bf079d018e00d800900161a442758015006213f40af800100d600cc00a803100360024005869109d6018a02cc01b0012002c348808f00620c2c5b784fd16d605fc0af800100b201ae45f904880b300cc02c801b0012002c348808f00620c2c5b7806389fa058401d4059803600240058691011e00c41858b6f09fa2dac0bf801d0066) (ReplayFast.packedGroup 6 0x2a840668af70ade0b140108255013900760f3801c803f27d407b801f010503de00389f6803f007c44d40318cb627d200fcb25176a089400f81f10225001e01d832d0266001c4ff8a7111422aec50080030c5d001e500800713fa27d407b8183065a099409986c3113227fc2538655114633944508abb1926226c3a188e70236277c22484c7098a1a1c5478267073219dc12b826f016200c423b830681630ab41a980b0823727fc19680f704ca001c09989fd13ea1b0c4508abb0caa098c0c18899168623b44fc88a319ca324c47384a70d0e2a3c65e83990cee095c1fd826f0236158465a86170b6a16f4281812b0a26027c0e0899682cb2c8c4f5414590de444208ec1e3122503de003832d140e05144ef83cb13fa04cc36188990e8e2fdc10681648193032407b811c81770abc05d411b8dfe0dcc1fb811a830f15a4736411b8556046a034c06d1b7a01a42704165800e0ad20a2c00701562af2003c59d154e001a083c50d0bca0512003c4f50f7200ec003832d020e3924286845f030e09342eb4107865a038c36188990e8e0592003c32d01c61b0c44c845f000e17d43a38fc7140d001e2ce8373020e001a0b3c16709c506064ca8c4113c905ae58a816992461c242dd8a2c80d301a46f4821682cb05945034167851e0a1c2704165940223c44fc41458a0a39e4281413da1de00ea083c1071b7a01a410b84630c35041e27184e70c3e118c10c40d98fda00043818a47149e40b432780d1041a1bfc076834f153227b41fb914c81a31b9c2dd8c8680eb01d406c40af96ae02bc06883691f76221a068cb57020d03160148a30815f083438182b480f701ec13b8a4a814f060c02481cf0a5e1cac3ee80c5015e029c0c482370bd612bc75e40c58a5e073c3ee80d1031214740248e97018904e62bc857506c202a43fd412f8aea117426c411f9a6e1914321820506a9045e240870904e61c2a071c0e30001043e64987470115042e2898aee81c7038c17b826513ba38dc0a489d50d7e228444c8abb0e8e191416d8cd8820f083437f40f9894e0a7c1cc40e7a2861c8a070c395072e075a062c51d0371030e0248667178d00d63ab80e7006902fe1b283670ead022e2e385c50e0a1c1c359825704e2022c06740af827a06d4316408f8a520d1203bc68d0c9e29ac3cc90511626228425d84b7097a11ec2e38abb040101ae329864f0189005e15e80030002011400b879b0d86228444c88a315761d1c5a18afd19ca3f4c03580771fc21ba433a8f7680ef01dc7e48a4d138a295451b89ab055203b432b8679197a19dc6c2820d081220dc07e85b701f101de81686e518f241c4076820d1246178a035c6c311321d1c52d8a31148e41fc81689230b821d9409a8059841a03b200bc003000201140258521112a104c78e864d0d8222643a3801714b640b4491805583ca152200bcf33002e19d41344045857a0c040a240178d2e0aa2001c0170332000c00482ed008a043402c82f500a9011600b819919d61bfc1a7866707ea18f40f182ed018e000c3dc804504620994033c14913aa275c4ee89cf13a6120c3634045802e0664176800300121ee433383f5011e016402a806b018604bc03387d90e8e2d0c63581f31882060a00bc003001210b400b80450a9233ac6de807700023f8481680190d8622643a38c790b6a3ddc10b8675124628c203bc10d020d011608380770692000c2168017020e0fd436182e3008901de001842d00120432022cfe111321d1c0c086e8802f060c001800904ca005c70e8045097e3c72022c001008a099400c913e80b70e1c4f64051825a2cca022c00304ca002400b810721020992004c6670092002200bc183003201ec51a8a53135212fc181913e800711cc1fa832b0ac205ac04680c10a1e40f41fd840f209e14142da805100b6085403b8003015e2cc41548e1d05ee143c0b58667209e141481e840f08e60fd410a832b0ac2031c00c85830306005c5a98177047633b415181b70c7a0f340f1834f1789000e287816b0cce413c282903d081e0fd410a808d0656158423980190b06011402c805503e6060c00b8b5302ee08ec67682a3036e18f41e682ab05ea000a057c47302d6023428783f5042a40f41fd80ae8007078c1a78002815f01dc70e864f0c862aec45083af05ee29c203bc07b14a6276c4d487190c9e0c0c573405b803240b438488bf117a327c5bb805b0b7e01ea02dc46d20220d3c048834680a311cc851402b827200c200fc5611d1a079a00ec15b042d004615c82ba801f079c5da40018076000400e889500f5000602881f3003a01ec057808f0cee19e400e807b00a207cc0c1802b0186016c2b1800f00ee00ec02286510306016c25c808f0d0e1bac5a48ae106d2016408f80011d1e20c443583ff09a634dc00f400f882a01440f9802b0306023c37580450cf219dc07084eb0186016c000886b0dd612e43cf88770f421eb440188310ac61a1c05f88b709a6042c2de85b9021e003c008844107b2153c339864b02ce09d40d8410f87ca02fc1f68807101a203c02f840b01aa32f408b8058821712e43758547082e110408740e18186016c2b184b9008a02fc035812f021622dc7eb884b1006038420b8831082a134c087c3ed02ce10ca070c12f00ee038403540dd85a60b5c0f780dc815f3c3c01d4051807600ac057805103f6)) (q (ReplayFast.packedGroup 6 0x16ec373815300da0342034c03b02ba01a47c040ad9982283a033c0e300ce16ec00186e7002e0444036834101a101b634a86931166196c4958cc91ec6064c0b881d080cf038c00186e7007623ec13e8a0f0cb61b0464388a10ba22aec0568021823e291200bc03b0042343c00b86c31142226455d874700ce01b4057902d19323d22057c00706f22d2c10783b9068e03bc0768d1f056101b609e802480cf00ec00b80211a1e1b0c4518afd1fa6339444c8a850e8e226c3a1879b00da02bc2e385c500ce17040628905133a26dc50d82ab072a1c140698c7d025608e418e406780da00ec00b80211a1e1b0c44d874311321d1c54288a319ca1e6c05785c50b8e16d40338f4903f6158409d84150062087468786c311321d1c4508abb11361d0c59280d701a61d7405a84d903c606b206bc9a51b7e268a05ac0d3182a136409786b509760fb424084aa815f31ac10a8a2280db00ec0108d0f0d8601a64508abb0049019e01d80170042343c36188990e8e226c592811300d2287c00e806680d3343c36188990e8e07bc2dd865d1ba1019e3738d0f0d86228c57e8fd311322a143a3889b0e862c9452389a11376287c0ae82ab049e1204069867906fe396463e81b2802f0cb40108d0f0076001c05780170d861d2c0344017802e019a034c0af0076008468786c300da22645a180b5041a01a427140b58dce05a413e8689073a310451840af8042343c057820d0426054c36188a111322aec3a380d903f6372c64a40af8042343c01d8b15205a04f44dd8d49148900860db820b00761bc407180af015602d4361889b11322c943a187630e8e008411585bb0b82171c2e289051462267450d80c5072a372c372868901a62e843ae80f101ae09643d78827027207a426c81db076219ca010c0e30d86226c3a18b25015621644d0827d13a628b48318a1f02d6034c5d0875d18c639f412c8020816b00ec05780e30416000c36188a11132324c55d874708ea196c8168f8301b2058c1128c6a815f038c01d80b5205a02bc36188990e8e04f411585b5031206c408d864f193227aa0c4c1fb041207b4158411b816a02bc07186c311321d1c09e889b0e8640b408d81e303da0ac40fd8eab031232ac64c8994823700ec05a80af045616d407186c311321d1c09e88a11926226c59280ab0416082475581890f12046c04584a70c0a08a4333863d07ca01dc2e684d8845328446f289e08413001c1b482470276199c0fd82b1054a41cc10482c7077208a209dc063027508ae07186c31146339444c8a850e8e226c3a1822b000d02be05a84eb01c6082c01d847306821b0c05588a11132228c6498abb0e8e2bf405780d90dca31ac4b785c70116129c3048a11139626640648cbd055608041f0880281b3001c06c89d6845742245dc8215024d07be07186c31146339444c8a850e8e226c3a185bb15962ee410a8d0a816b13ac071803b11f6216413e89d30556058452286c1190e2efc77788a1113206841ca8abb0e8e34dc05a810905060ada0b3c1ef041a144c0b34225894e022a10ec9ad1c6e35244ea42158156038c3788c6b134a275c1558557043a32ac608825902720d7a107c00706f22f441178bf08277140c2828e2d172604ea0fec219042e38b480f41fb92e6001a0f7c03b211207740f7907083f342242dd81dc83e728bc25f906683df0e3c05741e7807603b20eec62913d106e64df8ca9149d06de00381b586f2081a0d9c1090256053404f856b154106c607189d7138e373436141999462372c4f24189944625fc014413389720b0201dc895000d00b67778a20801f1bac50f8a4509723bba003c03b000e00b4007826502661b0c44d818313ee12e4155812d140105560ac809881ef16f4150861081331e140958105013100b6016803a806328844da8ffb1a9100b601686c300623602016c02d001e060c07b889b140212e42fb89de829f291c2fb89e8805b003c0c180f7097200b41b78a650d862d0445080c715761a740f7892e805b00b40078183000e0e12016c02d001d01762ba805c8157053c46f400f800229b40078a07205a02ac44c874713fa04f4123908c827b1b9c20f411393ae21fc4e9401187d60f9c008809c803b12e42b78fa4801f003c01d401b9442275410e89a2801f006c2fa8113001e281c071801c822717d4503813d003b1e24816870b117e2edc53889fe801f0074007801b0f1217d400380cb0066044c08d8a2914aa27cc25c82b31ddd046e8168b16822707bc0658667000e079c0fb821701de2e0406e401b803a003c28a811301c6006c09e4113940e044c00784eb003a1054003902d11ce27dc2ff89ff13922efc538864f05560e5c44d88a111323bbc3a08abb0e8e12ec05a82010c85044e00e800f0a2a006c841902d13fe35244d8401b86de001c33380cb03de03740778b9d06960a343be8bb1110a447c0aa822b0366006c284400f801e038c0198031819604f2007c03b000e27dc5038e0f0bfe28044fc84b70d8622643a388f1211a003c4e482ab1dde27fa010c45b05c10076500801d140d007e2b78afe803b0004018801d0d12423a00ec0011402281c018801f000e27dc4fa808311321d1c63585b5003a038c041889b164a2bb444c874718d6173c25c802903421a244508c930cee2a143a186e513920aac0e5869f1cb204ac08480f1029a) (ReplayFast.packedGroup 6 0xd3c25189f683bb308c0ea41a7834e1b120edc6c30e9603b20e9c13901b507360f2850d03ee07f201ec03d132101ee060800d13c500662b3807a8023006400841178032045a03bc01900ed01ee00c8b00800f001c03d40a7800e029a0e5c01910c507160038f1c826b001c09a4039803200e2005c007001502ce00c80b2837b00640de41c380320f720ddc0071fc1033e00c80ce836f00645c441b580321ff20d6c0070e2d068e0038718833700645bd4199803216820cac00703a5064e0038908831f001c568418d803236320c5c01920a1062600c8b7c82fb00645894177800e44d20bac00706e105c60038f2482d7001c0d14169800e402a0b3c019110d058e00c8bc8822b006408a415d803231e200ac007002905160038fe8827700646434139800e40c2097c0191ddd047e00c819a823b00644b7411b803235ba089c01914e5041600c88028203006418e40f9803233ea02bc01900ad03d600c8bbe81e7001c48540ed80321c2206dc0190e15036600c854681ab00642a740d3800e2962040c0070101034600389da818b001c4d440c1800e289a05ac00714a502be0038a4a815b001c5304093800e285a048c0071469021600389c280fb001c4f8406d80322232034c0190be500860e6802080cf006443e40618032071202ec007140901661c9861680a300641ae858101aa2c32026c01906ba2df40ba8124807f00640e5403b8032142a010c367004100660038018805b0a9c5564007800e0002010c09107a5003e25c86c5182a226c2b7856b0e861d745d0825901b5001e003800f15c20082015cdc3006100a60a28a308043001c007872504ca00840228b090ac222547878183007600a40188f170972035406980cd0d86226c44c88a3164a2a145a18ce5005a16d4015402d9d321e2418e402b8eb212e42688cb500ba00b2014c9bb148a34fc50f8a47097231b2010c00f000e2c2444a803b1e1e1c0c01485df01c6158413281830d86226c44c88a3164a2a145a18ce5004200ac2db8051146100ee1308006805718342528cb50eb200ac6bc801d09a22a84016c61101ee07440e18adb0f461e943c1880911920412015c1270f1200b2010c2ab004100a6003800f0e4a038c13286c300523a2c38d8389010900a6003800f0e4a225458481770742094c151826d0b6a13ac07185611e1e09940c1889b11422264451874315762a14672905f005212e426384c5143e288c510814b196a03dc65e8759040100a64518ce511322a1444d880501c6001c01087590c2206ec1ea83d306260d3c1b4810100361e2407b8dfd0c9e00b460a81d0804304b4523400f801e420c00381b5001e038c52d803f005200840078a5b01c6277401d8a4d121e001c1058313005628a4361889b11422c946498abb14aa0aa4327869b151e34dc0fa804d143205f4333804905620474116404d894e0e6433b80f904ae1f4418381e11fbd00ae0108029001e00ec00180590316144c0794029801e296c4ee80e3005600a401fc9c5114e228455d807c80571bac1558a29097235b2014c00f14b6277415580e30076293448780031432196c041889b114222644518abb150a339452a82a9025a1a6c65e8d3704ce131c15083548043003c52d89dd1356306c4508abb012600ec0078a4d13ba26ac60d88a11576226c3a18b25121e082c0108a291742034c3ae825914aa0aa43278d37025e07a43d787b503c23f7c05140218416008401d800f149a27744d58c1b11422aec649889b0e86296c071890f041a000c50c865b094e2954154869b0732095c33b830701da309c4f94021801e27744d58c1b11422aec52d8093001e00ec52689dd1836226c5928d7914520aac52d8e59114633944508abb121e000c50c865b094e061c52a82a9025a34dc263802a802f03d456d400f802e003c01d8007004e00840a986bf11321d1c014832d000e0de402686ff122e07c41584029800e0c241bc81f917b20a6c0608bf08043001c0da800f81c62c5401d80210f363d2401f80670042003c00b81e70ac20ac412580e301561b0c4508abb00d200c4030802900cb197432789bc80c326b47a789d480531b0c372806512de302c44c8a8511422aec649889b0e862c9408880291c4e01844b784810132063406a8fdf18fa08e2014c02918d61b944da808b090206347ef89bd050a2a3a034c0e30d86228455d89bf0cba40b40dc4061914633944508c9311361d0c1558d930c2e074406a816f058900fe034802181c6019c00780170076001c010803f02fa0ac40308b15211216d42e081990a3a085c10c88ad08c20c9c0c780c280c3003c00b8007007e05f415881e6807f008410580e30d86228444c8c930e8e00fc8448789068208a41128886807f038c03386c311321d1c0558021000e005c189800f06d2049c0f38561056207b41528195223e089c01f806d13ae389c030406d859a00a2030c341205a1b0c44c8a8511422aec5e58c93142636d452782ab196a1acc2118d370b8e087c1aa402181c6003c00b803b000e00840be82b100c222643a380ed03b9008601d89d30556019c50f827d10b223ec0718a0f015a196c450889915761d1c54281dd07fa03b42b08e270041019e007803b002e01640718b1502cd003e071800f162a04f2007c0e300ce00ec52389d30556003a033c06701c601a400b8111011e)))) (q (q (ReplayFast.packedGroup 6 0xc03d40178416005c023401b8036012444d800d1e9101264538a711379006e0048eab009227ac0ba800d11361b041a0800301ce006a02dc64f0d1a029408b40498cea016a00bceab0306193c538804d1136228444c8743001a324c3a38681160e27cc052868d002d011e26d89ea808707942a481cc8013010c05a8a6b11422aec00480770109002602180d1055602d40048a6b1146339457e889916862a144508abb1926226c3a18b25018a193c057820b008e060c6bc8c41031a030402481a304ae129c04040498122060c18180b50c9e03cc024842b030e07042de85b9094e032410080788093060c10582ab060602d432780f30092068c69b806b02f6091410f809480d7028c05087b50139011e05a8a6b11462bf444c874711422aec64980d10606193c05781bb035a0654087817d072e0e540db808b021218243b0804701621912024c0f300fe16f40df835f17361584109809280870024086806d0086274c522816113763ba44d08a71055602f454488a111322aec54282eb01f6021c654404380da010c132821d13b9010e70e800900da010c0c18567021a01ac538867f0312226c450889911461a0433a835d100a2aec5428ce501561d6402f80a1013e209c08c82ab1a6e063407b828300920532021c10d0376010c035817d01ea02ac15585c70b8a0e54026851f025501b6004810d041601b40c18251013223ec5228161134229c433f82ab1136228444c818d009a1d0c55d8a850d02028c050809f0f6a00bc04ec1e904920532017c2031a6e0bac07d802e81333874055806d0306159c1288009021a193c538867f0312228444c88a30d020d7455d8a8519ca1d6404f8099013901b61058009021a06ec0368e370292274c4ea899302761b0407a8397072a17144508899114603c46498abb0e8e2bf43af82250116011c322860901630b94090406d8376082c004810d00da23ec6cf8a4502c229c407a82ab114222641ca804d19261d1c058406d8376082c004810d01561b0c44d889916ee1d1c0ec8681023a02dc052806d1e6d02de36188990e8e2284649864f0d1a03d433f8395022d02c634080178cfe045a004c01700120344022c045010a02d453888a1157601de7a780d2802f00240888131002e094403b8a4502c226ec7748a7105562a2405e8899150a0bac0ce8087026d01de70e80090222005c12881830ace04c40358a71031219fc450889911461a041ae8abb1686339403b80ab013e046408f806b195226da03bc009026229c44518ce511322a144508abb11362014088801704a2060c2b3806b03120d7434086750cfe13ac055875900be028404f882702320aac69b818d01ee0a0c0aa8049888a04ac06a80b715b5005e09881bb002e274c47d8d9f148a05844dd8ee9027629c407a82ab048622841ca804d1576192433f825e802f08740988017008726f415588a70cba06f4026889904861d1c036811d1e6d005e098806b14e21a3407a889b11422264451813b16ee2aec3a38ce50b8e0764340867f0156075c13d86448013038c03b818304a2010c05780b514e20aac44d88a111322aec5a180170012019c093400983060124048800911da024a024c64f0a26000c08580930ac233242da850307f605da00bc0b514e2228c6728899150a226c3a1818305561c0c024807d002e019c0604017815e0aac0c181110a26000c0498193018633243ac861701ee16d40588505002e0742061c561021502060018092808738ec040832500ee09440c180e3041604442b380ab0d86226c450889911462ddc5e58abb150a33940e581a903aa19d43ac867f00be02a4050809f013a2034413879d0ec2010c07080c3024d047e2db860b106d0386361889b100a2c9425c8f17057e134408f81c30889030e3ac84cb00060d0414e8a110133046432282ab01ee0814078408180ee09440c1870301c604440248081148a0e1c4f4408189d63aac128818301c6159c05586c3113622644518b77100a2a1467281cb035219d407b87590cfe063402f809f104e04ac04c844515b6131c05b80d480ef082c08881bb026a020407980d1015e02d408780930556023c03b81268103044409a83250376038c105808111be38dc0a489d313aa1d9409d86c101ea273c44d88a111322c9464987470cfe022c11284970c0a272c06181dd00060f94145817309b22732040c111026a02040dd80e30626082c07088fb1b3e29140b080f50d820aac1ca8389114222640268c930e8e1a0408b844d0532091208bc09f060e045c35940e18376038c05581110d86226c5bb81d91146339444c87470d02047407080a500da07444b3821081c31b0c4518ce511321d1c07a867f01c104d60dd80e3036204d409c80f5016904d60dd81351b3e0a244f441359d5606ec07184db01561b0c4f588991146193c07a874719ca013433f868101c1012602480b500fa0244156864f097e062a024c135009229144f4800d074d04d61a081e70d7d012633380490012177c09a86bf029633740bf4135913601ec006823513c9043e05a864f015e06ec0418193032a04d4450810f113100e632a803880f301e432341f58ace287a0f7c655036907b65278a31142635f40d389be825b04b43f3883d11361b1432a8a0b052626620f3c89b113200345a1816582ca27a20f1c56d193501ee03d89cc83c3) (q (ReplayFast.packedGroup 6 0x19fc4078823013e028411080450c9e046401f8d85097e16dc22280d8808b2c9451082b3097213440e183ec807f1d6408c8645220a12e4268841b0f3100e600d81830d86226c01c801d007d00e6361889b0012006c0c18567000e2ddc58f825d085a088c361889911462a145a18afd19ca00e47e9857d0cfe1d6404f80b9002b0a9c0cf4007808a01740048045016a193c057807d0222006c0c18051018200542b18007114222644518c93150a33943ac80270566024c07b81930c2e00340b681d080a3002402280b50c9e1154017808f010a02440d38092808b3e4402681110036060c02283410d82226c450889911462c945bb8bcb15762a1467280510cfe1a0400b8025000b159c2be8759005a001425381970c2e16f41c9402d942223ac4d982b3013e00b200bc8e313c619fc00b4051801201141a086c111322d0c44d8b770612006c0c1802f02ca0acc0288a45141e07bc516405180122c7c1a780e4809b032c004404781821b1425c84ee808b009c0044043937e28c41598190807f28b425f814e807306044f4403793ca278425f8038801717d4005401b803600dc0dd403b87e60b2400440379e7600dc36188990e8e1ab464c40378d8200d67bf8f3a805f00241848513077500761118008802f004c25182410765004e15e800980123e4402e400980120002007c29d100e2034078814700bd003649f8e888013003405a80d10012005c062830314e22264542800f010a0074009806d03fe05aa009c00d001e021405a80d1002e03141818a711132228455d864f035a02b409d82ab006e0412007c00d016a034400b80c5060629c444c800f0122004c0c184bf05560412009c00d002e03140078091016a03441818a7111322a143a388a11576226c32780f3035a02b40ca813b034200fc69b80b30c85003e00e820b001a02d40688017018a0c0c53888a315fa2264542874711422aec649889b0e86193c07980090c0613ac03681ad015a04ec06d81a1055600fc69b800f00861c040c6812b01e205643d180c9158605bc030400f81b6034406283030276068407980c1031e2e840078259056e07a402b87b30faa004a00ec00d016a034400b80c5060629c444c807d055a00740c1802f012212fc082402f8306003405a80d1002e03141818a7111422aec32780090bca05dc09783fb0972140c28680c0803b00340688017018a0c0c00dc0b514e222643a381ad03a602b200bc00d01a2011400680b501a203cc004801b003a060c03682ab01c6005c01d8090803b003405a864f01a203cc0d680ad003a02440718a7101ea04ec15588a103420e542e98abb0212361469b814d098604ba00ec00d015a06b400d8111016a193c06880f3001213ac0718a7101ea04ec155889b114222641c481a1072a2c943a18abb150a34dc01780c1006a06341bf801d02aa06cc0668af704b2049201ac603056e11ec0bb402f8a3202fc01a401b801a02d406880f3001201f4156801b012200bc056818301c6005c01dca710126226c4508899031a2aec5a18332805f003405a80e3027203d200dc009039e003405a851901c629c444c87471bca02b43958185002f0c4c00180a6801b038c006401384ae033c359400d875e006c0068a2f002e12fc15580130092040444d4013801a00240178a55002e006c01d83410006288400989a30626029a01dc2ab036a28ba017c0170036003451785cb205a076a00bc009001a0aac01d81c7003628bc00b81db0baa174c0178f38807701440268a2100aa0d02017cb150149005e81681c6801b005c0068a7111362ddc340864f0cfe072c3a18bef0142228455d82ab1a6e0a0c097400d8d0a00340048fcf0e56077a00bca7111322a1400d800d064a060c00b802f138a28dc27982ab026e040c0438a88805f005c53888a11576226c5bb801b001219d4346803b026e00ba01dc1e50a9207b2017c6810c9e26d446d89b7022a19fc6c2802e802f060c538889916862a144508abb003600340048017146e011c01d8a28808f060c51b832503ca15245788a19152a26ac7ea87c10342021a017c0a10176046a00dc00d0012011c036801b14aa00bc7948009008e006c006806d14aa00bc1a080031442039c00989a2805f0aac360867f06fe013444c8747150a1a0405280690421006e004800d00da011c192864f14e2228444c8abb150a006c01789c509e607fc15582e7033a021c322402f94e2226c5bb81cb0d0222643a387430c9e19fc346837f01da17441558089160a0f1a00dca7111362ddc0e5868111322a144508abb0e8619fc036820b0036243c155818d005e26ac02d80671451016e28c80bf00b500be155809f0c9e00bc035406d873e2eaa02dc50d0006132c1058111039e00d427f8389121e028c05482ab0f6a1dfc1738075040607a45f5401b841629c444d8b77039619fc538889b0d0222643a388a119261d0c00d40358a1a073c18991710069011e0b8805b008e29c44508abb0c9e19d434681b880b7005c023c18308fd005e538889b11321d1c4508c930e86005a00dc2ab160a016a00bc67504161a043278903033219fc02d40138972078a006c00d04ca06c44ee400d802e012444d8899001a2a144f589af1d5607fc5448137002625ea00bc01b002e011c538889b114222647558743001a2aec5a1818d160e279419989e10076) (ReplayFast.packedGroup 5 0x5c004800f0016060c00182f1000e009c0168035097215b4006872b039e054c5bc819b07ca0d3c0d78128801b0024001800f000e00b401380350016060c2b684b902be0444006815301062de40cb84a7033612c445180230b7a1a041ac8ce500b1001e007800b0306000c0478007005e003401a82fb003626da007c0090016060c00182f1003a00dc008800f097215b40918a6b02c6226a01bc00904b6000a00ec00908aa000c00882fd1ed5006e2db81968017002c001801b003a343a01ac2fb136500b617d89b4803b002400d80270006005c1c08341006a1afa00dc1bb003a0d0400d86be803b0024103803b06ed006e7bf8168802f0bec0424015810a0c14062401185fa0312007c2fd1335003617d89ba800f069400440058ada07d2001c003000a024400d807d030612fc05a864f0566044a002c00300fa001400d805d016a193c0c180d3000e0acc02340078e56041a001c01b0006060c79d80070c9e3872003c6c11136011468d40039f22001400d818300060d0400386c1113622644518b77150a2d0c57e867f001a1a040078fd30022268c51781f3056603f407f85c915b60844078857304fd00460038341001e060c15986c111322d0c0e284bf025a17e2007c009000e1cac2f2850d16a601bc0e483a51dae07c41ba82d6801b006c002818313d600dc00480070e5614345a981c91e923b5c41940038012001401380030a42012c006864d003a104a006c0090036001400180270e561b044508abb1e92035c0838e1d11322a1433a8042800f002429280e90612073c09f81eb009d001600d8007000a01f406280b50c9e1b1c44d8183001a0114060400d816a193c36388a319ca22645a18a8511422aec64980af01e6060c00780930326061c159800d0346034c12b83991e9e19dc183400f815e060c620801d012100167c880070036060c01c83410d8222644518afd1fa6003c00289e91342283c50f86810ada12e458d801116f1001601c83410d82226c5bb801b0306003c003806311462bf47e98ce511322a144508bcb164a159c58f825d002e15f433a87590cfe027c01f8005005a329c2538c730b6a005428183fb084601044df403f801200e41a086c111362ddc00d818301be2c7a007ce3b0996001c01c83410d82228c57e8fd319ca226454288a11796324c44d8b770036060c58f834f007e19fc33a856713da26fc5098db51ed615f41598041001a03dc0078422807f002404682d88073001c00d818300721b0c44d88a111462aec57e8ce51fa600fc4f48a1f008b12e41598100807f00244028b77164a10540c18567163e0d3c12e8207002e15f433a826b0eb2))) (q (q (ReplayFast.packedGroup 4 0xa2002c0030016004c00880170306001c192800500623dac33f8189005612e458d80230035004e001801700160e7c01b809b006a0034009872b07a605e401780271da6244403940138026001c00180170016343c01a814103061b0444d88a1100a2aec01480190049004e0038003002e002c1cf80371a1e00d4006832500da00e4017815109ce003c01386c100e615840d588a3176e11340c48ed515fa38ec12e85b51fa603e4009400b801601740058003002e02b461581448017002c0088007006500460018007002e343a005c6c111321d1c001847f02ce057400583891f223c1c2e5801080171b0444c874711362ddc5928003064a059c1c48f91002e00fc01d800b1a3615b425c84a3003e014c33f801a8017000c36088990e8e059c7c8801711422aec1c4803f027a00940168071001600bc00e403f800600460ad8010805b1434016834c807b0d3c0c4403b91422aec00389ab134600f44d2401f8972007a003c00700ba001c7c8400981ba002201cc157001100de6378008806b2d8c004402f811a0022016c0eb0011004e00982c2804f347c004401d9fb6002200dc0130515005e197800880232a0c004400f85ae0022006c3630011002e0f88008800f00240a180038006001c01980070006013487740078006003c687800f0006) (ReplayFast.packedGroup 2 0xecc4fb400f800a002c0038fa711362ddc00681e10305003600280070066000c01c802f09ce00242b0803c800b000c0058183000e003401a839f002e00dc025809b00260044077800f004e06ac6658097000a01b4395802102660f4c38e80730d8a16d431186210c3a086c45088990f76339c55d8b430ae2)) (q (ReplayFast.packedGroup 1 0x3e440028003002e0192002c00500ba001405a80070006005c0428015034632a455d88a10091001600680050016060c0038fa711362c940078009018e) (ReplayFast.packedGroup 0 0x1000a000c00380b50cae021400b805c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R (R Z4097 u32 32) u117 117),Z911,Z911⟩,Z1751,Z2434⟩,⟨⟨(R u7 Z296 7),Z3826,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1132,Z1979,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u27 Z490 27),(R Z3928 u115 115),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1390,Z2214,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u70 Z670 70),(R Z4005 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,Z2348,Z3420⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3660,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z989,(R Z4117 u115 115),Z989,Z989⟩,(R Z1823 u44 44),Z2468⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3862,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,Z2022,Z2823⟩,⟨⟨(R Z552 u44 44),Z3947,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1425 u91 91),Z2260,Z3291⟩,⟨⟨(R u7 Z706 7),Z4024,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1569,Z2369,Z3465⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4138,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1869,Z2613⟩,⟨⟨(R u65 Z399 65),Z3884,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1290,(R u57 Z2078 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z580,(R Z3967 u115 115),Z580,Z580⟩,Z1462,Z2280,Z3319⟩,⟨⟨Z752,Z4045,Z752,Z752⟩,Z1626,Z2388,Z3512⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3760,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1935 70),Z2667⟩,⟨⟨Z454,Z3908,Z454,Z454⟩,(R u27 Z1334 27),(R (R Z2164 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R Z630 u69 69),Z3987,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1505 u32 32),Z2329,Z3353⟩,⟨⟨(R Z814 u49 49),Z4078,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u1 Z1655 1),Z2412,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z950 u81 81) u91 91) u115 115),Z4102,(R (R (R Z950 u81 81) u91 91) u115 115),(R (R (R Z950 u81 81) u91 91) u115 115)⟩,Z1763,Z2444⟩,⟨⟨(R u71 Z302 71),Z3831,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R u71 Z1994 71),(R u56 Z2808 56)⟩,⟨⟨Z513,Z3934,Z513,Z513⟩,Z1413,(R Z2221 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4011,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2356,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3684,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z4122,Z999,Z999⟩,Z1829,Z2482⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3868,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1213 u120 120),Z2033,(R (R (R Z2855 u115 115) u117 117) u120 120)⟩,⟨⟨Z559,(R Z3953 u32 32),Z559,Z559⟩,Z1431,Z2264,Z3297⟩,⟨⟨(R u71 Z720 71),Z4030,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1581 u91 91),Z2376,Z3472⟩⟩,⟨⟨⟨Z187,Z3735,Z187,Z187⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z4144,(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),(R Z2619 u59 59)⟩,⟨⟨Z424,Z3896,Z424,Z424⟩,(R Z1294 u58 58),Z2086,Z3095⟩,⟨⟨Z596,Z3973,Z596,Z596⟩,(R Z1478 u125 125),Z2298,Z3323⟩,⟨⟨Z775,(R Z4050 u32 32),Z775,Z775⟩,Z1631,Z2393,Z3521⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3784,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u70 Z1946 70),Z2693⟩,⟨⟨Z463,(R Z3914 u32 32),Z463,Z463⟩,(R (R u27 Z1345 27) u59 59),(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u6 Z641 6),Z3991,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,Z2333,Z3376⟩,⟨⟨(R Z868 u50 50),Z4082,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1698,Z2416,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,(R Z4107 u115 115),Z957,Z957⟩,(R (R Z1795 u97 97) u115 115),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3839,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R u56 Z2813 56)⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1417,Z2252,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1549,Z2360,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z4127 u117 117),Z1003,Z1003⟩,Z1848,Z2486⟩,⟨⟨(R u1 Z373 1),Z3876,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R Z2060 u120 120),(R u56 Z2865 56)⟩,⟨⟨Z568,Z3957,Z568,Z568⟩,Z1439,Z2268,Z3306⟩,⟨⟨(R u71 Z727 71),(R Z4035 u32 32),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1615,Z2380,Z3489⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3746,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4155 u115 115),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u6 Z1912 6),(R u56 Z2653 56)⟩,⟨⟨Z434,Z3900,Z434,Z434⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z612,Z3977,Z612,Z612⟩,Z1486,Z2302,Z3328⟩,⟨⟨Z786,Z4054,Z786,Z786⟩,Z1636,Z2398,Z3545⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u7 Z1965 7),(R u54 Z2710 54)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,Z1375,Z2185,Z3158⟩,⟨⟨(R u6 Z648 6),Z3995,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,Z2337,Z3384⟩,⟨⟨(R u114 Z889 114),Z4088,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1730,Z2421,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3653,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z975,Z4112,Z975,Z975⟩,Z1802,Z2462⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3858,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z2013,Z2818⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,Z1421,Z2256,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4020,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1558 u32 32),Z2365,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1013,Z4132,Z1013,Z1013⟩,Z1852,(R u114 (R u113 Z2577 113) 114)⟩,⟨⟨(R u1 Z382 1),Z3880,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z576,Z3961,Z576,Z576⟩,Z1452,Z2274,(R Z3315 u120 120)⟩,⟨⟨Z735,Z4039,Z735,Z735⟩,Z1620,Z2384,Z3501⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3756,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1074 6),(R Z4160 u117 117),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u54 (R u6 Z1921 6) 54),Z2657⟩,⟨⟨Z443,Z3904,Z443,Z443⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,Z1491,(R (R Z2323 u105 105) u125 125),Z3337⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),Z2408,Z3563⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3806,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u7 Z1973 7),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u27 Z1383 27),(R (R Z2194 u44 44) u59 59),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3999,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,Z2342,Z3390⟩,⟨⟨Z902,(R Z4092 u32 32),Z902,Z902⟩,(R Z1741 u97 97),Z2427,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z913 27),(R Z4099 u32 32),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1752,Z2435⟩,⟨⟨(R u7 Z297 7),Z3828,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),(R u71 Z1988 71),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u27 Z493 27),(R Z3929 u117 117),(R u27 Z493 27),(R u27 Z493 27)⟩,Z1391,(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨(R u70 Z673 70),(R Z4006 u117 117),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1528,Z2351,Z3422⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3661,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z991,(R Z4118 u117 117),Z991,Z991⟩,(R Z1824 u44 44),Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3863,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1194,(R u56 Z2023 56),Z2824⟩,⟨⟨(R Z553 u44 44),Z3948,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1426 u91 91),Z2261,Z3293⟩,⟨⟨Z709,(R Z4026 u115 115),Z709,Z709⟩,Z1570,Z2371,Z3469⟩⟩,⟨⟨⟨Z162,Z3722,Z162,Z162⟩,⟨Z1032,Z4139,Z1032,Z1032⟩,(R Z1874 u5 5),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3885,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1291 u58 58),(R u57 Z2080 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z583,(R Z3968 u115 115),Z583,Z583⟩,Z1468,Z2283,Z3320⟩,⟨⟨(R Z760 u32 32),Z4046,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1627,Z2389,Z3515⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3761,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R u114 Z2687 114)⟩,⟨⟨Z457,Z3911,Z457,Z457⟩,(R u27 Z1336 27),(R (R Z2166 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z633,Z3988,Z633,Z633⟩,Z1508,Z2330,Z3372⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,(R Z1661 u49 49),Z2413,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z951,Z4103,Z951,Z951⟩,Z1768,Z2450⟩,⟨⟨(R u71 Z303 71),Z3833,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R u71 Z1997 71),(R u56 Z2810 56)⟩,⟨⟨(R Z521 u91 91),Z3935,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1414,(R (R Z2222 u105 105) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4012,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1545 27),Z2357,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3689,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z4123,Z1000,Z1000⟩,Z1833,Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3873,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u27 Z1220 27) 57),Z2038,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z563,(R Z3954 u32 32),Z563,Z563⟩,Z1432,Z2265,Z3300⟩,⟨⟨(R u71 Z721 71),Z4031,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1585 u91 91),Z2377,Z3483⟩⟩,⟨⟨⟨Z188,Z3737,Z188,Z188⟩,⟨Z1057,Z4145,Z1057,Z1057⟩,(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z425,Z3897,Z425,Z425⟩,(R Z1295 u58 58),Z2117,Z3096⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,(R (R Z1479 u89 89) u125 125),Z2299,Z3324⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1633,Z2394,Z3522⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3786,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1105 u118 118),(R u70 Z1949 70),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,(R (R u27 Z1346 27) u59 59),Z2170,(R u57 Z3122 57)⟩,⟨⟨(R u6 Z642 6),Z3992,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2334,Z3378⟩,⟨⟨Z882,(R Z4084 u115 115),Z882,Z882⟩,Z1704,Z2418,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z963,(R Z4108 u117 117),Z963,Z963⟩,(R (R Z1798 u97 97) u115 115),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z311 71),Z3840,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u71 Z2003 71),(R u56 Z2814 56)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1418,Z2253,Z3245⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1550,Z2361,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4129,Z1004,Z1004⟩,Z1849,Z2487⟩,⟨⟨(R u1 Z376 1),Z3877,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2061 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z569,Z3958,Z569,Z569⟩,Z1440,Z2269,Z3309⟩,⟨⟨(R u71 Z729 71),Z4036,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1616,Z2381,Z3491⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3749,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1069 6),(R Z4156 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u54 (R u6 Z1915 6) 54),(R u56 Z2654 56)⟩,⟨⟨Z437,Z3901,Z437,Z437⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,Z1487,Z2306,Z3331⟩,⟨⟨Z787,Z4055,Z787,Z787⟩,Z1637,Z2399,Z3546⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R u7 Z1967 7),(R Z2726 u49 49)⟩,⟨⟨Z473,Z3919,Z473,Z473⟩,(R u27 Z1377 27),Z2188,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3996,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2339,Z3385⟩,⟨⟨(R Z892 u81 81),Z4089,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u114 Z1731 114),Z2422,Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z976,Z4113,Z976,Z976⟩,(R Z1820 u44 44),Z2464⟩,⟨⟨Z315,Z3859,Z315,Z315⟩,(R u56 Z1170 56),Z2016,Z2819⟩,⟨⟨(R Z549 u44 44),Z3944,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1422 u91 91),Z2257,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1562,Z2366,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1017,(R Z4134 u115 115),Z1017,Z1017⟩,Z1857,(R u114 Z2583 114)⟩,⟨⟨(R u1 Z383 1),Z3881,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z577,Z3962,Z577,Z577⟩,Z1453,Z2275,(R Z3316 u120 120)⟩,⟨⟨Z739,Z4040,Z739,Z739⟩,Z1621,Z2385,Z3508⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3757,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4161 u117 117),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u6 Z1923 6),(R u56 Z2664 56)⟩,⟨⟨Z450,Z3905,Z450,Z450⟩,(R u27 Z1327 27),Z2154,(R Z3104 u122 122)⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,Z1499,(R (R Z2325 u105 105) u125 125),Z3339⟩,⟨⟨(R u1 Z798 1),Z4061,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1647 1),Z2409,Z3564⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3810,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1127 7),(R u7 Z1976 7),(R u54 Z2761 54)⟩,⟨⟨(R u27 Z480 27),Z3923,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1384 27),(R (R Z2195 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4000,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,Z2343,Z3412⟩,⟨⟨(R u27 Z903 27),(R Z4093 u32 32),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1746,Z2430,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3629,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z916 27),(R Z4100 u32 32),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1754,Z2437⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3829,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u71 Z1991 71),Z2806⟩,⟨⟨Z496,(R Z3930 u117 117),Z496,Z496⟩,Z1395,(R (R Z2219 u105 105) u123 123),Z3227⟩,⟨⟨(R u70 Z674 70),Z4009,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1531,Z2353,Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z4120,Z992,Z992⟩,(R Z1825 u44 44),Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3864,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1200,(R u56 Z2025 56),(R (R (R Z2853 u115 115) u117 117) u120 120)⟩,⟨⟨Z556,Z3951,Z556,Z556⟩,Z1428,Z2262,Z3294⟩,⟨⟨(R u71 Z714 71),(R Z4027 u117 117),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,Z2372,Z3470⟩⟩,⟨⟨⟨Z163,Z3724,Z163,Z163⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R Z4141 u115 115),(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,(R Z1875 u5 5),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3886,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z590,(R Z3969 u117 117),Z590,Z590⟩,(R (R Z1476 u89 89) u125 125),Z2294,Z3321⟩,⟨⟨(R Z763 u32 32),Z4047,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1628,Z2390,Z3517⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3762,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R u114 Z2688 114)⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,(R u27 Z1339 27),(R (R Z2167 u105 105) u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u6 Z635 6),(R Z3989 u32 32),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1509,Z2331,Z3373⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,Z1693,Z2414,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4104,Z952,Z952⟩,Z1769,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3835,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R u56 Z2811 56)⟩,⟨⟨(R Z525 u91 91),Z3936,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1415,Z2250,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,(R u27 Z1546 27),Z2358,Z3433⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,Z1846,Z2484⟩,⟨⟨Z368,Z3874,Z368,Z368⟩,(R u57 Z1223 57),Z2042,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨Z566,Z3955,Z566,Z566⟩,Z1434,Z2266,Z3302⟩,⟨⟨(R u71 Z723 71),Z4032,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1586 u91 91),Z2378,Z3486⟩⟩,⟨⟨⟨Z189,Z3739,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4146,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1905,Z2647⟩,⟨⟨Z431,Z3898,Z431,Z431⟩,Z1307,Z2122,Z3097⟩,⟨⟨(R Z601 u5 5),Z3975,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2300,Z3325⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,Z1634,Z2395,Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R Z1952 u118 118),(R u54 Z2703 54)⟩,⟨⟨Z468,Z3916,Z468,Z468⟩,(R (R u27 Z1347 27) u59 59),Z2181,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z644 6),Z3993,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,Z2335,Z3380⟩,⟨⟨(R u114 Z884 114),(R Z4085 u117 117),(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1716 u50 50),Z2419,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4110,Z972,Z972⟩,Z1799,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3841,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u71 Z2004 71),(R u56 Z2815 56)⟩,⟨⟨Z532,Z3941,Z532,Z532⟩,Z1419,Z2254,Z3247⟩,⟨⟨(R u7 Z695 7),Z4018,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1552 27),Z2362,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1009,Z4130,Z1009,Z1009⟩,Z1850,(R u114 (R u113 Z2570 113) 114)⟩,⟨⟨(R u1 Z377 1),Z3878,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2062 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z574,Z3959,Z574,Z574⟩,Z1450,Z2271,(R Z3311 u120 120)⟩,⟨⟨(R u71 Z730 71),Z4037,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1617,Z2382,Z3495⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3750,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),(R Z4157 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1918 6),Z2655⟩,⟨⟨Z440,Z3902,Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,Z1488,Z2311,Z3333⟩,⟨⟨Z789,(R Z4057 u115 115),Z789,Z789⟩,Z1638,Z2401,Z3547⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3803,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u7 Z1968 7),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨Z474,Z3920,Z474,Z474⟩,(R u27 Z1378 27),(R (R Z2191 u44 44) u59 59),Z3200⟩,⟨⟨(R u6 Z651 6),Z3997,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1518,Z2340,Z3386⟩,⟨⟨Z898,(R Z4090 u32 32),Z898,Z898⟩,(R u114 Z1733 114),Z2424,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3656,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z4114,Z977,Z977⟩,(R Z1821 u44 44),Z2465⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3860,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u56 Z1176 56),(R u56 Z2017 56),Z2820⟩,⟨⟨(R Z550 u44 44),Z3945,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1423 u91 91),Z2258,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1563,Z2367,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,(R Z4135 u117 117),Z1019,Z1019⟩,Z1860,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u1 Z386 1),Z3882,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,(R u57 Z2074 57),Z3052⟩,⟨⟨Z578,Z3963,Z578,Z578⟩,Z1454,Z2276,Z3317⟩,⟨⟨Z743,(R Z4042 u115 115),Z743,Z743⟩,Z1622,Z2386,Z3509⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3758,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4165,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u54 (R u6 Z1924 6) 54),(R u56 Z2665 56)⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,(R u27 Z1328 27),Z2156,(R u57 Z3106 57)⟩,⟨⟨(R Z627 u69 69),Z3983,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1500,(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨⟨(R u1 Z804 1),Z4062,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1649 1),Z2410,Z3566⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3816,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1129 7),(R u7 Z1977 7),(R u54 Z2762 54)⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,(R u27 Z1385 27),(R Z2196 u59 59),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4003 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,Z2345,Z3415⟩,⟨⟨Z905,(R Z4094 u32 32),Z905,Z905⟩,Z1748,Z2432,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,(R Z4101 u32 32),Z921,Z921⟩,Z1760,Z2439⟩,⟨⟨(R u71 Z301 71),Z3830,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u71 Z1993 71),(R u56 Z2807 56)⟩,⟨⟨Z504,Z3933,Z504,Z504⟩,Z1412,(R (R Z2220 u105 105) u123 123),Z3231⟩,⟨⟨(R u70 Z676 70),Z4010,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1533,Z2354,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3670,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4121,Z998,Z998⟩,Z1828,Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3866,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1212 u120 120),(R u56 Z2028 56),(R (R (R Z2854 u115 115) u117 117) u120 120)⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,Z1430,Z2263,Z3296⟩,⟨⟨(R u71 Z717 71),Z4029,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2374,Z3471⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R Z4142 u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,Z1880,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z421,Z3895,Z421,Z421⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z592,(R Z3970 u117 117),Z592,Z592⟩,(R (R Z1477 u89 89) u125 125),Z2297,Z3322⟩,⟨⟨Z771,Z4049,Z771,Z771⟩,Z1629,Z2392,Z3519⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3763,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),(R u114 Z2689 114)⟩,⟨⟨Z460,(R Z3913 u32 32),Z460,Z460⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2168 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u6 Z638 6),(R Z3990 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1510,Z2332,Z3375⟩,⟨⟨Z856,Z4081,Z856,Z856⟩,Z1695,Z2415,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z4105,Z954,Z954⟩,Z1777,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z309 71),Z3837,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R u71 Z2000 71),(R u56 Z2812 56)⟩,⟨⟨(R Z526 u91 91),Z3937,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1416,Z2251,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4014,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1547 27),Z2359,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3701,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z4126 u115 115),Z1002,Z1002⟩,Z1847,Z2485⟩,⟨⟨(R u1 Z370 1),Z3875,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),Z2048,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,Z1436,Z2267,Z3303⟩,⟨⟨(R u71 Z726 71),Z4034,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1614,Z2379,Z3488⟩⟩,⟨⟨⟨Z190,Z3742,Z190,Z190⟩,⟨(R u6 Z1065 6),(R (R Z4153 u115 115) u117 117),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1909 6),(R u56 Z2652 56)⟩,⟨⟨Z433,Z3899,Z433,Z433⟩,Z1312,Z2124,Z3098⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2301,Z3327⟩,⟨⟨Z784,Z4053,Z784,Z784⟩,Z1635,Z2396,Z3536⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),Z1958,(R u54 Z2704 54)⟩,⟨⟨Z469,Z3917,Z469,Z469⟩,(R (R u27 Z1348 27) u59 59),Z2183,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z647 6),Z3994,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,Z2336,Z3382⟩,⟨⟨(R u114 Z886 114),Z4087,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1718 u50 50),Z2420,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z4111,Z973,Z973⟩,Z1800,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2011,Z2817⟩,⟨⟨Z533,Z3942,Z533,Z533⟩,Z1420,Z2255,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),(R Z4019 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1553 27),Z2363,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1011,Z4131,Z1011,Z1011⟩,Z1851,(R u114 (R u113 Z2571 113) 114)⟩,⟨⟨(R u1 Z379 1),Z3879,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z575,Z3960,Z575,Z575⟩,Z1451,Z2272,(R Z3314 u120 120)⟩,⟨⟨(R u71 Z732 71),Z4038,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1619,Z2383,Z3498⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3754,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4159 u117 117),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u6 Z1920 6),Z2656⟩,⟨⟨Z442,Z3903,Z442,Z442⟩,(R (R Z1320 u89 89) u122 122),(R Z2142 u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,Z1490,Z2317,Z3335⟩,⟨⟨Z790,(R Z4058 u117 117),Z790,Z790⟩,Z1639,Z2404,Z3550⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3805,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u27 Z477 27),Z3921,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1379 27),(R (R Z2193 u44 44) u59 59),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3998,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1519,Z2341,Z3388⟩,⟨⟨(R u27 Z900 27),(R Z4091 u32 32),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u114 Z1736 114),Z2425,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3658,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z980,Z4115,Z980,Z980⟩,Z1822,Z2467⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3861,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1184 u32 32),(R u56 Z2019 56),Z2821⟩,⟨⟨(R Z551 u44 44),Z3946,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1424 u91 91),Z2259,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1564,Z2368,Z3463⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1022,Z4137,Z1022,Z1022⟩,Z1866,Z2604⟩,⟨⟨(R u65 Z396 65),Z3883,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1275,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z3964,Z579,Z579⟩,Z1457,Z2277,Z3318⟩,⟨⟨Z746,(R Z4043 u117 117),Z746,Z746⟩,Z1623,Z2387,Z3510⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3759,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4166,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u54 (R u6 Z1925 6) 54),(R u56 Z2666 56)⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,(R u27 Z1330 27),Z2161,(R u57 Z3110 57)⟩,⟨⟨(R Z628 u69 69),Z3984,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1502 u32 32),(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨(R u1 Z806 1),(R Z4077 u32 32),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),Z2411,Z3568⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u27 Z484 27),(R Z3927 u115 115),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1389,Z2203,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),(R Z4004 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,Z2346,Z3417⟩,⟨⟨(R u27 Z907 27),(R (R Z4096 u32 32) u115 115),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1749,Z2433,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
