import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358904033) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 17046683653) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 1745101)) (node (node (lf 1695889) (lf 3391779) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 17046839422) (lf 101716168319113) (lf 101716168319113)) (lf 5302181955) (lf 15369789603)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (lf 6376005711) (lf 62129722712141)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 105015642841239) (lf 1540282755446259734) (lf 1657386792527724592))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 13422878792) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 69825364418639)) (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 100066832859176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142137864) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 125358687682646) (lf 7583703081) (lf 7583703081)) (lf 16040845519) (lf 15906726061)) (node (node (lf 2214846491) (lf 3162491) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 136903762043093) (lf 15168323762))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 16644104312) (lf 3154452519) (lf 3154452519)) (lf 1441185969645944864) (lf 140202699612319)) (node (node (lf 1220629) (lf 3506485) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 117659824472116) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 101715094446217) (lf 3277151) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 123709085556937) (lf 7584210991)) (node (node (lf 12819095703) (lf 1106053) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 136904298930329) (lf 1040491))) (node (node (node (lf 1679505) (lf 3375385) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 14228267092) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 193520556703776)) (node (node (lf 117108525703317) (lf 3375425) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 131407546245323)) (node (node (lf 10404369013426501156891) (lf 3359079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163571364) (lf 22817710100) (lf 140203773485263)) (node (node (lf 725166411895472272) (lf 14227767301) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 14698504347) (lf 69826438225983)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 53332690034775)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 136352864600136) (lf 12819226795) (lf 12819226795)) (lf 6375989319) (lf 62129722662989)) (node (node (lf 10478020867438799962132) (lf 3457393) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 828762948696850582) (lf 119311441649815) (lf 132507192074449))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 14362402902) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196298414) (lf 105785658223678075989245982)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 117659019165736) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 18143619751945) (lf 3473749) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (lf 62127843434569) (lf 16175177933)) (node (node (lf 2080595991) (lf 3277179) (lf 2080595991) (lf 2080595991)) (lf 1116994424628641944) (lf 123709622509721) (lf 3080313))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691307043) (lf 10201735192) (lf 3691307043) (lf 3691307043)) (lf 5033730115) (lf 8265145767599913156766)) (node (node (lf 46732801122323) (lf 3424567) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 12175328513094859710530) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 131957099724906) (lf 33538661720085) (lf 33538661720085)) (lf 8855378520966094717072) (lf 7449960527)) (node (node (lf 1318945) (lf 10200743941) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 9150593986187843240088) (lf 876603))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 1333091880732508196) (lf 14630920282) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125907840344261) (lf 15101321377)) (node (node (lf 7822122132367603810436) (lf 3506497) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 120407060603027) (lf 3506535) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 119311307530437) (lf 1080995317913600174)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 15101288661) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 11275395112) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 53332690001999)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 119856968712216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 100615985488019) (lf 3539273) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (lf 14027448519) (lf 132507057873125)) (node (node (lf 1286299) (lf 3252619) (lf 1286299) (lf 1286299)) (lf 101717107974297) (lf 999917878962176198) (lf 9445818464107210014896))) (node (node (node (lf 581639) (lf 3260681) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 140202833862871)) (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 196819963920422)) (node (node (lf 1261025489527668744) (lf 3408215) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1080961228892078224) (lf 131956025983066) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 86441664369572614550798358) (lf 3359103) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124075) (lf 123709622493385) (lf 141303956185273))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 12080783412) (lf 100616656707747) (lf 100616656707747)) (lf 46734143692867) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 102266795671606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314784459) (lf 1117020815994978472)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674136010772) (lf 139654083887216) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14698586323) (lf 8523735119)) (node (node (lf 6509830175) (lf 12080021509) (lf 6509830175) (lf 6509830175)) (lf 855787295844155546) (lf 1794139) (lf 17248919741))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 15302008932) (lf 101716168335525) (lf 101716168335525)) (lf 1026932878649892996) (lf 15101272273)) (node (node (lf 30238247673875) (lf 3391811) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 1712333) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 3506539) (lf 120409073901723) (lf 120409073901723)) (lf 170428463505430) (lf 14564368533) (lf 62129856946257)) (node (node (lf 1306066984232058915) (lf 15301640197) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12685107357) (lf 14698586269) (lf 140754602934462)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 12214919222) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 69825498701855)) (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 1477224663142154308) (lf 125909316706469)) (node (node (lf 6715326495144419672198) (lf 3342667) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (lf 14966972619) (lf 15906726117)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 999917878962077846) (lf 9445818463007429755056))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 15704580202) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4094042145) (lf 122610245099727)) (node (node (lf 14161207443) (lf 3375413) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 132506789388489)) (node (node (lf 119307817394327) (lf 3539287) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 128657893703776) (lf 12148170899) (lf 12148170899)) (lf 114912858317001) (lf 62129856929871)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 119311307448473) (lf 140754200363192))) (node (node (node (lf 630829) (lf 3162391) (lf 630829) (lf 630829)) (node (lf 819747502366670982) (lf 12483436602) (lf 819747502366670982) (lf 819747502366670982)) (lf 55531042021443) (lf 1585320401457250336)) (node (node (lf 117108257235091) (lf 3277119) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 128657491853515) (lf 61030211084363)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447573) (lf 14698569875) (lf 132507192090831)) (node (node (lf 6509830169) (lf 12482723845) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 14967070923) (lf 2089087))) (node (node (node (lf 647215) (lf 3490079) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 16107315312) (lf 101716168335497) (lf 101716168335497)) (lf 4899528771) (lf 141302345441489)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 1941709) (lf 1062978719843958954)) (node (node (lf 981886983952629915) (lf 3342701) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107957927) (lf 52232641372183) (lf 1657386792662171728)) (node (node (lf 15235063971) (lf 16107044869) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 1843413) (lf 17249067249))))) (node (node (node (node (node (lf 286739) (lf 17249018097) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 17046741118) (lf 15235113123) (lf 15235113123)) (lf 4228309039) (lf 1745053)) (node (node (lf 1302663) (lf 3522851) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 5839052867) (lf 15772442787)) (node (node (lf 84022336846697872777953286) (lf 3293511) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 125357748158536) (lf 12819243183) (lf 12819243183)) (lf 7449747535) (lf 62129722712109)) (node (node (lf 2214830101) (lf 3375473) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 122610110882003) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 14227767303) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 102265856147496) (lf 96218878664867) (lf 96218878664867)) (lf 119310502125765) (lf 1062977070778040484)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8781650092566125297862) (lf 16175177957)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (lf 833265998702641304) (lf 119311441764505) (lf 2039929))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691323431) (lf 17046683655) (lf 3691323431) (lf 3691323431)) (lf 175926021586976) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 119307280490633) (lf 3318163) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 14966579351) (lf 1187845) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 136903761928345) (lf 1040475))) (node (node (node (lf 1286277) (lf 3408153) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 14362001425) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 15101321433)) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 136351656640566) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 131407546245291)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 186922681532436) (lf 140203773485231)) (node (node (lf 1008894837821505680) (lf 14228168788) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094074925) (lf 122610245066907) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 1157564758855909600) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 53332690034767)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 128105521160329) (lf 109961363914776) (lf 128105521160329) (lf 128105521160329)) (lf 113263121064070) (lf 195720318328900)) (node (node (lf 100615985504407) (lf 3424585) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (lf 7449731143) (lf 62129722662957)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 122609976631447) (lf 141303419347177))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196298398) (lf 123710025195735)) (node (node (lf 1234000593027235859) (lf 3391789) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906183) (lf 7449665575)) (node (node (lf 1261025489527685140) (lf 3490133) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 797232803100295312) (lf 123159932829786) (lf 797232803100295312) (lf 797232803100295312)) (lf 62128917192783) (lf 16175177901)) (node (node (lf 4228112407) (lf 3309947) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 136903762043081) (lf 3080313))) (node (node (node (lf 7379454313395251101828) (lf 3391763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3691372583) (lf 11274616849) (lf 3691372583) (lf 3691372583)) (lf 5033746499) (lf 9371954918371161194654)) (node (node (lf 29139004497941) (lf 3473719) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 131953475846196) (lf 4094009381) (lf 4094009381)) (lf 12175328519692063703115) (lf 1117024664621449416)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 169328817643556) (lf 136355146301546) (lf 169328817643556) (lf 169328817643556)) (lf 8855446076609906966672) (lf 7449960495)) (node (node (lf 53328528793629) (lf 10201636888) (lf 53328528793629) (lf 53328528793629)) (lf 102816351084699) (lf 9150562459341049888920) (lf 745531))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 1333088032240467976) (lf 15033171985) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (lf 1679563) (lf 131407411962059)) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 14295916741) (lf 1144046262788145326)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 1843419) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 69825498701911)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 123155503644696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 130307766132963)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966989007) (lf 16175177963)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 8191327264458147414166) (lf 8892402629997261095088))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 15301640199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228358193) (lf 123710025162911)) (node (node (lf 14161191059) (lf 3211569) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906181) (lf 24025546790)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 136354072559706) (lf 12282405043) (lf 12282405043)) (lf 62128917192777) (lf 1957999)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 4228341803) (lf 136904298930389) (lf 141303956054201))) (node (node (node (lf 368645) (lf 3227925) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 12214255633) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715075) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 109963377180726) (lf 11879686315) (lf 11879686315)) (lf 129207314800843) (lf 1117024664621220008)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 139654620758136) (lf 103916265447603) (lf 103916265447603)) (lf 14295916691) (lf 8523735087)) (node (node (lf 2214830105) (lf 12080685108) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 6376087579) (lf 2105533))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 15704342545) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 17248821465)) (node (node (lf 47830433718291) (lf 3424579) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 3178861) (lf 120409073868947) (lf 120409073868947)) (lf 170427993604118) (lf 14295802005) (lf 62129856946225)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 12685058221) (lf 1794253) (lf 1153061708313116862)))) (node (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309471) (lf 52232909938767)) (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 25841543503907) (lf 136349643374616) (lf 25841543503907) (lf 25841543503907)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3178833) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703087) (lf 139652204838996) (lf 7583703087) (lf 7583703087)) (lf 16040714443) (lf 130307900350669)) (node (node (lf 1286293) (lf 3473785) (lf 1286293) (lf 1286293)) (lf 101716973658265) (lf 999917328870719638) (lf 1859795))) (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 1441185969645944864) (lf 140202699612375)) (node (node (lf 12013756563) (lf 3391797) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 101715094462601) (lf 3359067) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550856883) (lf 131956428636256) (lf 12550856883) (lf 12550856883)) (lf 123709085573321) (lf 62129856929839)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 136903762026649) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800968704134) (lf 13422362641) (lf 819750800968704134) (lf 819750800968704134)) (lf 46734412161093) (lf 193520556818464)) (node (node (lf 99516339626131) (lf 3309887) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 7449960523)) (node (node (lf 50029725442067) (lf 3457381) (lf 50029725442067) (lf 50029725442067)) (lf 101716973625493) (lf 981902380739747986) (lf 132507192090799)) (node (node (lf 87046200935750735069642768) (lf 12483338298) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124077) (lf 14967070875) (lf 8523735135))) (node (node (node (lf 9961593105864873607174) (lf 3178785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 16643981329) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 141302345441441)) (node (node (lf 30238650327059) (lf 3342661) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 1071985919098699946)) (node (node (lf 981886983818403986) (lf 3211631) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107957911) (lf 188022797295686) (lf 1657386792662171696)) (node (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 15101239453) (lf 17249067233))))) (node (node (node (node (node (lf 548883) (lf 17249018081) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228309023) (lf 1008926177527169180)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (lf 5839118407) (lf 128658163130530)) (node (node (lf 84023517438318590189256710) (lf 3342663) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 4093911069) (lf 3408241) (lf 4093911069) (lf 4093911069)) (lf 855785096552530086) (lf 119311441748119) (lf 132507192107185))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 14228185172) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 105784551419033653416149022)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 13745439023113) (lf 3391829) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (lf 1712209) (lf 132507057823949)) (node (node (lf 4228128799) (lf 3195259) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740264) (lf 123709622509769) (lf 3080313))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724199971) (lf 17046757502) (lf 30239724199971) (lf 30239724199971)) (lf 175925887369248) (lf 140202699579551)) (node (node (lf 46730922074131) (lf 3359031) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 123157382692916) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 136905372803241)) (node (node (lf 119309428007061) (lf 3342687) (lf 119309428007061) (lf 119309428007061)) (node (lf 6863008549520194945170) (lf 136354743648356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 14966841503) (lf 1089553) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 9150593986187843240136) (lf 1040443))) (node (node (node (lf 1417349) (lf 3424537) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 14362484822) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 15101321425)) (node (node (lf 117110136348821) (lf 3440961) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 7315497029) (lf 130307900334283)) (node (node (lf 120407194837147) (lf 3424615) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 186922681532436) (lf 1144046262788374734)) (node (node (lf 1008894837821472912) (lf 14362001413) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094074909) (lf 122610245001371) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 10201653272) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148527) (lf 69825498701915)) (node (node (lf 1695919) (lf 3326245) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117661570228358) (lf 195720318328868)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (lf 7449862223) (lf 13429734148749316948012)) (node (node (lf 10537361557) (lf 3506545) (lf 10537361557) (lf 10537361557)) (lf 855784546461073558) (lf 118211661586583) (lf 141303419314385))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 140202833862875)) (node (node (lf 10134659219) (lf 3440941) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125705) (lf 24025874502)) (node (node (lf 1261021641035644936) (lf 3539285) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1080961229026328720) (lf 125358956118106) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53331750395977) (lf 15906676941)) (node (node (lf 6375596055) (lf 3342715) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 119311441666201) (lf 3080313))) (node (node (node (lf 237585) (lf 3522835) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1450199766641705027) (lf 9371954918371161129118)) (node (node (lf 46731190542357) (lf 3506487) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 120410416455883) (lf 1117024664621449384)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 169328817643540) (lf 139653681234026) (lf 169328817643540) (lf 169328817643540)) (lf 8855446076609772716176) (lf 69826438324303)) (node (node (lf 2214846489) (lf 11274616837) (lf 2214846489) (lf 2214846489)) (lf 855787295844221098) (lf 9150593986187843141784) (lf 1702429935492874298))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 1333091880732508168) (lf 15033573472) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 131407411962027)) (node (node (lf 102815008776339) (lf 3391851) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 14295916693) (lf 1144045712696787118)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 12685107381) (lf 14698586317) (lf 140754603065566)))) (node (node (node (node (lf 89070240841860) (lf 3227907) (lf 89070240841860) (lf 89070240841860)) (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672799) (lf 53332690001951)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 125354526933016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 128108474425541)) (node (node (lf 118209782145171) (lf 3195211) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 16040730831) (lf 132507057873101)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 999917878962176150) (lf 9445818464107209818288))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 15301927012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228358177) (lf 140202833862863)) (node (node (lf 10403111059) (lf 3260721) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 128106595131529) (lf 196819963920422)) (node (node (lf 119307280507029) (lf 3473751) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 139652607492186) (lf 12550840499) (lf 12550840499)) (lf 101553310987325458780586000) (lf 7584211051)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 4228341787) (lf 123709622493337) (lf 136904835801273))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 12215001142) (lf 100617059360931) (lf 100617059360931)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (lf 119860593524939) (lf 1925227)) (node (node (lf 17044376608787) (lf 3375461) (lf 17044376608787) (lf 17044376608787)) (lf 101716973740197) (lf 14698602707) (lf 110621361578709332567638062)) (node (node (lf 53328528777241) (lf 12214255621) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 1558297154224209946) (lf 1941693))) (node (node (node (lf 647185) (lf 3326235) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 15704662122) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 15101272225)) (node (node (lf 30238650343447) (lf 3490115) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 1679557) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973036613654) (lf 972894631594852500) (lf 62129856716849)) (node (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 12685058205) (lf 1794205) (lf 140203706269886)))) (node (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 69825364451415)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477220814650114056) (lf 130307766132901)) (node (node (lf 7896026205551489900678) (lf 3211601) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3288703017) (lf 119861129461846) (lf 3288703017) (lf 3288703017)) (lf 14966972615) (lf 130307900350637)) (node (node (lf 1548445) (lf 3506553) (lf 1548445) (lf 1548445)) (lf 136901614280873) (lf 123709622509781) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 16107233392) (lf 2751782947) (lf 2751782947)) (lf 175926021685296) (lf 122610245099679)) (node (node (lf 14161240211) (lf 3424565) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 119307280507017) (lf 3391835) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (lf 132505178595529) (lf 8523751535)) (node (node (lf 12819095707) (lf 1105925) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 136904298930377) (lf 136904768684216))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (node (lf 819750800901554310) (lf 13422960712) (lf 819750800901554310) (lf 819750800901554310)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 117110136283283) (lf 3326271) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 5167996997) (lf 7449960491)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 1744981) (lf 140203907735759)) (node (node (lf 123705863954585) (lf 13422362629) (lf 123705863954585) (lf 123705863954585)) (lf 4094124061) (lf 14698569931) (lf 8523735103))) (node (node (node (lf 1302673) (lf 3211553) (lf 1302673) (lf 1302673)) (node (lf 128104447402121) (lf 16644186232) (lf 128104447402121) (lf 128104447402121)) (lf 5302198343) (lf 9445746397715736690848)) (node (node (lf 47830836371475) (lf 3162439) (lf 47830836371475) (lf 47830836371475)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436465227) (lf 1941613)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 188022797295638) (lf 13577312605488510795824)) (node (node (lf 12013854883) (lf 16643981317) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 1843405) (lf 141304358969585))))) (node (node (node (node (node (lf 548899) (lf 17248952545) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 1826911)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 100065759117336) (lf 101716705222793) (lf 101716705222793)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 4093878293) (lf 3441009) (lf 4093878293) (lf 4093878293)) (lf 855785096552530070) (lf 122610110881943) (lf 141303419363561))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 14362001415) (lf 125905692565667) (lf 125905692565667)) (lf 860289795624386718) (lf 105785658228184424664121374)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013063) (lf 1062975421309026468)) (node (node (lf 18143619768329) (lf 3424597) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740248) (lf 136904298930391) (lf 3080313))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 10200743953) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 9371954918371161194702)) (node (node (lf 46731190509587) (lf 3408183) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 125356405981236) (lf 4094042157) (lf 4094042157)) (lf 12175256455500821782594) (lf 132506789159081)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 8265082710607389065360) (lf 8523735147)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 8265118743802991411352) (lf 876635))) (node (node (node (lf 1679493) (lf 3473689) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 14630469649) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 17248821471)) (node (node (lf 6641530511650192507012) (lf 3473729) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432139) (lf 130307900334251)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 14564368595) (lf 1144046262788374702)) (node (node (lf 1008894837687255184) (lf 14362386518) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 11658617006051033448476) (lf 999919527894007962) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 11274616839) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148511) (lf 53332690034719)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 117657945423896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 195719848296484)) (node (node (lf 118209782161559) (lf 3490121) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 14027448523) (lf 13429720636300764741676)) (node (node (lf 12684861595) (lf 3539313) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 122609976533143) (lf 9445818464107210014928))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (lf 1144019320927797406) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3457327) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147913) (lf 24025874470)) (node (node (lf 1261025489527685128) (lf 3359063) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1080961229026295952) (lf 128657491050586) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 62127843418185) (lf 15906676909)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 4228358203) (lf 136903762043033) (lf 141303956185305))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 12080021521) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 9371954918370892693662)) (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 129206509478091) (lf 1080992018976014504)) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 169328347742228) (lf 136355548954736) (lf 169328347742228) (lf 169328347742228)) (lf 14430150867) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 11275378728) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221082) (lf 9150593986187708924056) (lf 2105581))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1333091880732491784) (lf 15301640209) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 954875284611965060) (lf 141302345490593)) (node (node (lf 1237015) (lf 3359043) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 3441003) (lf 120407194820755) (lf 120407194820755)) (lf 170428463505446) (lf 14564368581) (lf 1974385)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 1794261) (lf 140754603065534)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 12214255623) (lf 55528894308389) (lf 55528894308389)) (lf 96114251522628260181950494) (lf 69825498701903)) (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 128108474425509)) (node (node (lf 118209782210711) (lf 3293515) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719401) (lf 131955623329876) (lf 3288719401) (lf 3288719401)) (lf 13893198023) (lf 132507057873069)) (node (node (lf 1319069) (lf 3424633) (lf 1319069) (lf 1319069)) (lf 136901614297257) (lf 972895731106496662) (lf 9445818464106941382832))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 15704342535) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228259873) (lf 140202833862815)) (node (node (lf 12013723795) (lf 3309873) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906121) (lf 136905372803301)) (node (node (lf 101715631349911) (lf 3490135) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 125359358771296) (lf 12148170915) (lf 12148170915)) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 136903762026697) (lf 140754200363224))) (node (node (node (lf 630813) (lf 3326229) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 12482723857) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505150531) (lf 193520556818512)) (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 117659958689846) (lf 12684992683) (lf 12684992683)) (lf 128656686547147) (lf 7449976939)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995749) (lf 14430134419) (lf 140203907735787)) (node (node (lf 6509830173) (lf 12214902838) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 14967070931) (lf 17181802684))) (node (node (node (lf 385055) (lf 3490077) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 17248821409)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091763) (lf 1761367) (lf 62129722499121)) (node (node (lf 12013838499) (lf 15704563818) (lf 12013838499) (lf 12013838499)) (lf 851282596235411612) (lf 15101239501) (lf 17249067257)))) (node (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 13422362631) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 52232909938719)) (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154248) (lf 128108474179749)) (node (node (lf 7896026205551422750854) (lf 3260753) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703085) (lf 123159664394326) (lf 7583703085) (lf 7583703085)) (lf 16040714439) (lf 15906726093)) (node (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 119311441764553) (lf 1728691))) (node (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 16643981319) (lf 30239724216359) (lf 30239724216359)) (lf 175926021685280) (lf 140202699612367)) (node (node (lf 7748434236364146507923) (lf 3473717) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 119309428007063) (lf 3211615) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (lf 132506252353743) (lf 7584211023)) (node (node (lf 14966579355) (lf 1089543) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 123709622395033) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14227767313) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 1585320401457250336)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 128655075131446) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 13355938164705535279146)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6936804533563976614036) (lf 22817710148) (lf 140203907735727)) (node (node (lf 123705863938201) (lf 13422862408) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 14698569883) (lf 8523604031))) (node (node (node (lf 1433745) (lf 3359011) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 17046683665) (lf 101716705222821) (lf 101716705222821)) (lf 5839069255) (lf 15772459235)) (node (node (lf 47832446984211) (lf 3211591) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 5436465223) (lf 62129722712165)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 101717107859607) (lf 188022327394326) (lf 1657386792661942320)) (node (node (lf 15235080355) (lf 16644087928) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 1843357) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b451889ef16e209e43cd879f16ba2e7459587c3167e0f2c37986fd0e322cdc5b283cf084210740478adb002a02cc2a98b11179a2c045edc45f0d16256c411892917ad2f361fc87c3167e1bf43e78b1109f62cdc58f87ed0c0e2f3459e8b690f5611644cd868b17ab208c4ad4bcd966e27bc5e68bd50d921a345568235042e0d9c5624bd592aa256c4148823118a24a45eb8bd516012f6607c837097af117c2af4bd58d922ab45e9c24306dd2f363db8bcd12aa20a4462892f06e215ec07c847f1526170c5804bcd8d161a3422f820716020d9c2e18ac5178f2a4c5dfc0f9175f033c5d3c57d0ac22e665df892e96d32c7c5358a2f13da2cf43d58993132a20a440f88c512ae0dc41b7868d01fe04040f58b6896cb27bc51888ef056a09e45ce879b07961bcc5368b6f017a058c5d443cb93de28c447782b504f22e7459587c3167e1e7c5b88a6d173210841e780bd002909e647782ad14da27bc5d38279167e1f0c595816b175d09e64778ba7079609e437687a084f323bc1568a6d13de064403783c916de13d427883cb16e20acc15a8a310de62e3c3eb87f5016a05b43fb808f167a14743218b65163e2db456d8993071a0e1c414823b04ae09ec13c89610d6612f423f8b00974f2e9c5e385e716561f0c59f8bcd17a31f3c3f64bcd974e28c453688ef16e22f1c2f38b2b0f862cfc15689ef0de61f5c3ce8b8f0fee1fd459e83f9083a2b6c3d38993132a20a440f88c5124a0dc407780bf0182066c03786010ac22c425d3ca3114da23bc5b88bc70bce2cac3e18b3f056a27bc5cc8421174e0f3a5e5c6e70f412f1e5b888ef055a2f1c59587c3167e2f345e58bcf8dc61f943eb4bcd8f3a1b9c3eb87e9079d2f2e37987cf0fde2f261e287a0978f29b44f78bbd8be62ec62fa806e974b190431f808e96e32e9459f88ef07760f0c1df83d705660ad41568a6d13de0fc41f68bb300de2b145b88bb0976b207c45d834c97632ec43fb87a10dda1fba5d8cb3d07ae1e9c4c989951052207c49788bb069a03045368a3113de1e843768b8f0fea02fc30380ef0386023c321857d163d2dc626d8ac514da28c44f7879b16ba1bcc58f87331732067c5da87f10c0213d430381c316222dc459e87a9176226545ddc0c9176f207c492856096e32b144f78a2f13da2ef459b8bc316022eec45c88c1105220944b08b7112561abc241823b071a2b6c124824b176e00245e2c0c90ac12f0e23f845f16e22f062af8bbf9052248a5dec6a70d421afc1194bbb86960d3410380cf0d4e2a4c59b85c3042e1eec1d08aac976f29ac517880d1022203c4098833108201ec2428bb7069622e45dcc82916e12ede53589ed040e1a9c59b82190d5a016c4b080d1105222e41a64bb1963e29ac51789ed0f52264c4ca8829103e24bc4b088bb0af61abc1a58485090608ec0f58bb0976b27bc5188b5d163e29ac51789ed0fee2cf43d28993132a20a440f896111761abc356834b0476121424181eb002a028c05c8bb180120e344088adb1026092c5b14b8b801208645c54ba591de0ab453689ef0f862cac1f88bae973b156400a48ef94da27bc4778ba50f3a0f4c5ce8b3f0f862cac1f883ef175f17cc0374b9d973a23bc5d2879d07a60f545368a3113de10845cc8bb30ded2e764778ba50f3a0f4c1ea8a6d146227bc5ce8b3f0842107c04784cf17612e964778a3113de2ebc5188a6d174a2cfc5da8b990dea27bc5d94bb5974a2cfc4778a3113de10845d583d497670fc45b74bb187e20fbc0374ba591de29b451889ef0f862cac5d28b9d175f0f4c5d5c341174f0d0c00a4b9d87e22e725d2c6f90bea2dba5cdc6f50df60b94276806e91df23bc0c78a6d13de2dbc5d248ef82a629b451889ef14d628bc4f68bab014605cc05a8343017a059c057816d16560f343e183f9174e2cfc20e841f16de2b6c0478b9b0dea13ec26785170a32131433f859b0fae2cdc58f86050fee2cf43d2899310522314477893b06de0dc42ea82490496040407c857900f62a4c4208813102200242268453089e2c042dc8574975727bc5188bab175b0d0400a4bab93de28c45c78a6d079a06f45d386f50df613b400a8ba902d6134c037808f05c60c341024ba9832205da5d3c1bd14da28c44f78311011e1d8428d8b3f17361f0c595816b16dd2e965cd8a6d13de063c1f78ba389d601ba5d0c7f70fe12e7e11d820704092e7653689ef0f862cac1f784d100dd2e6e5368a3113de1be437b8683002a05cc0b68b2b0f862cfc5ccc7630ec2023a5cbc841172b016c409883497271cd43574b91901a00225c7c68300292e360048b8b80b620345c4c9a310652e1e3d5836f170b264c5c1c9b311892e063fb87ec96ff01ec29a8b7596ea20fa5bec7f70fdd2dee4978b7990522dde4c987a496eb268c48d4b73905211fc5b8c9610d592dbe390871f00dd2db63d38b3c96cb13ec3798a3113de1a0c00a86f7053219fc3ce86070c8618fc58f8b2b166e028c5358a2f13da1e944c9882910fe231449789610afa15ec07c810109062a4c3e58aef16ca2dae1248b6984962d9e004807b1022269c4204b65814629ac51789ed06de1abc17d807b1082204c408800903e2081c1088ac507da035c1b34b63908201ea5b0c7cb15dd2d7e2cd84750d652d762ab801496b7043c2cb4b5981ba15d25abc22106c92d560ba800b00dd) (ReplayFast.packedGroup 6 0x32fc44c4cd396f226c2668ccc510c531ae3f78c6b0fe1333e186808e999b249c3308ccb9042252a664c3930f75331e66288e29937007400c86c9193533164d788ba994f007c00c8ca70942330e29989f8998318ac2ca4cbf935e255a65ec72b00dd32ee1b78b83112d32e63d48131133a32de4a88868996b300c4a34cb38d861eda658c46b0d4932be4628cad93662382655c821132d21b64d1886c9953265c4cc88e4994f1b1412189cc994b2394651c821132e1e9a650c6c9189521be4d3886e9927324c4ee4c9f8d8a27e264ec3ed079d326e13589cc99332dc43594c97900a325600f801b00320e4c3dd85b30b7a27844ee8563124a207c4848c9388fe1272648c99b191f2dc43574c8d8ac62782645c33307260e1a644c823113931ce1c78c72990f18e426985e6990b1cbc0374c838b421ef2640c5a10f7512a62d387ff0c6219f42cc85110f6e12a42454c7f803e006c2b14c7d8b4231ee2a7859698f3007400d834f06de31de5c188b898eb181c2ca4c73939a007400c8c71983e09aa616cc2d113931be31e859a98db2db41a548c3904e230a635c6450ebe023a634cc651249319e63089d098cb207c631c9950f5131863d5899518bf26bc45d834e98bb0ccc1c7838898b720944954c598ac6315e4ad8c55931624a2629c34f18a324ac4a888c0989f2424626c9af1249312e1ce87bc98930d3c3478c4797aa22fa622c54f0b3a1654318862b14021f0c4f44c43932631064d989b0987f1eb461ec6ad1877300c4c94c39803e007461bc68f186b2f7c3d54c33932e26644c34c318c76166a617c47d0d5930b64c5899a98570cfc614c33d0029224e4c88892984f308c4e84c2590522342611c01d00360d3a60fc89d1046307a610c46b0985307e4cd87aa921f20944874c1d8e321f5a60dc5b70f6d3066242857b0a1a1ab260bc933133226d260ac843120326444804c138c363046242857a981f11d43564c0d8a9e167c2cb4b6d8f562db445d4c0b86660e4c1c44c0990121eda603c243069e1acc602c8b9180726cc4b04c0189ea01ba5ffc45f0d1d2ff63ff85c10f752fee2a785a10b292fe635286a309ee1c9c0374bf78d4a1a8c27b846e97e7147c5f94bf5856a1bea5f9c311011d2fc63fe87ec97df0abc1ea4bed8642090c10b86af17d709a45f4c961175b26cc44b4ba58d0200525b2c2a507a123be210841f011d09e613c8343146227bc5d648ab889e157a13cc27916721f1c59585f314da27bc2fa806f07de28c445583cd079e0aa40b98014915722ac13c8b390f8e2cac2f98a6d13de17d403783ef0f822cfc5188421083a107c0478adb174a23bc1e985df02e60fe451889ef002a2f9c5b28b3697cf1a043d04b658f822cfc5f28b3b0dfe2d925f2c75d17c71fe43f64b658f8e2cac2f98a6d13de17d403787c1167e2d943e787f70ff22cf459d87a10f4e1cd40fc899705ce208418a89870ef52d9627d87c7165617cc53689ef0bea01bc2f78b110f822cfc3f687330a3e1d7459d8b6508b21a2c4aa8829118a25841b886ad01de120c2cd8b1e97bf255c5b6c9af13292d963eb86fd0e5e2cdc5b28b6d14d628bc4f68bdd04862ab45ef8829118a0dc4077859b163e2f8608080ff16d52f7e49189550d16117c58086c90f6e1ee42e1839d0ac22a4c0678ac497bb0dbc3578bb191962dc64c5896696cb264c4ca89971052207c41088c512c2255c4c386af0d16092c22f846114d628bc1b8877901de14d42cd891b163e203c080883f00f523be15483c9173a179a455c27916721f1c59585f314da27bc2fa806f07de17bc58887c1167e28c42ee85d90bc20f4c1e782a505520fe4210841d011e2b6c28d87ed002a1fdc5b28b3d0f4e264c41488c506e203bc374c0bf079703042b0427996e22cfc5368a3111de0acc1e5808f084209e437787f50c0e2ec45ee87ef0fee2c7c59e87a5132620a4497857d16ca070c0dc81bf162222ac59b86f10dd20ad415689ef0fa6157c2b083cf089e030419d83350d4e1a8456d823301f20a0c142814715250f2e5d88b1116e22cfc477827917ba2c7c4558b370de21ba415a82ad14da28c44f784cf00de00541f8816706861f5c1e787a10796065c0cd87f707f2107405c8b3d15b6157c3d2844f13261a9c3508829118a0dc41b780f91526090c5568283050a051a5eec6ef0de20acc15a8a6d146227bc5ae8bcd011e145c28c859b002a02dc3d04bcd884219143fa4bb184f223bc1568a6d13de13ac301806e9747154c3d04b7184f223bc1568a6d13de1f0c59584d1176122ae53688ef04f20ab44f788ab07e22e8a5b4c0c1069d22ae2bb88ef04f21bbc15982b5055a29b451889ef14d628bc4f684eb079601bc0be88ab07f2108420e808f15b613ec28c80150fda028c3fb87f9167a2cec2af87a508b211844c98b6910521c2c462805b06de20cc407880d04920022455c8ef04f20ab453689ef09d601bc0c885f5165605f41e586ef098a0acc14c83ad146229ac4f687ef079e1fd43fb87f9066a181c28c8b3d16762b1404785610abe1e940cf80c908c2264c4ca8829103e24ec45585d502ba21b4407883300b61c2c1f18219063e0b421e5c8ef04f21bbc15982ad14da28c44f784eb00de17d459587c3167e2d943f787ed08420f2a5b2c925103e26543d287f716790f2e28c808e84f323bc15982b5055a)) (q (ReplayFast.packedGroup 6 0x21a44cb8821129623944c9882912c223142298d970e661d1c5408d830d6611fc532859d0b4629b452487ef07f20dbc52a838f083a29446ceca591b3707646ccc3d9087d360e3a38a810e921ccc1038d991b361d1c6c18a809b3701fc03e83f9084e366c52883ed066a15c41b34d9b94aa28144e18091068e0e9c1b885a317c229926ccc7ef083a35f26cbc6ad08ea11fc248849314ca153c2ce85a314da29240ec865f025e181c6cac0ef0b35364e0ec812e9b23028404f809b0b4216ec3628a6514921e5c148829708fe1ccc11d83970d6229544b380f91046232c1b94d8f8142027c04d808114121b1c3cb8291097a1ccc11d84750d62258441489930f5629f42d5848c9b1b1ccc6c5c23b0d5d36261ec834a9b0f1bf43464d8597c229526c1c7330e6a1fbc3fc8a789b031f0453a4d7f8dfe35ba6bec7c914b135ee3b687949af320cc02d4d77842e2ffa6bac7c1150135ce2e18a491ae3033c2b04d6f88be1a2a6b6cc350d1535ae62c868a9723203c5c84d699326359e414892f1a5535963d28d63819e35866ae899c9abf1e6453c4d5d98b615826adc0cf0699356625e8a5c9aaf1a2c6aacc570abd321e2aa8c869aa7166c2ca85a5091535463d085dd1a8d353e623868c9227268c4894d4d89d211ca1bfc1f306fe0d926a5c7d70c0632f26a4c0b70231351e27584d49a8b13e46a1c5ff00dd350627a846e9a7f34fc58085a715f934fe2d585bd163d34f627a84729a7702740508a6514da169c33e4d39806a00e42cd8a289a6f1cbc5de4d35807a04c2699cb290b422c6a698c5550bce166c05a85f502e9129e2ca84a70b35346e68d88ba98f7168c63d4d2f903e252432d4d2984a20e22661ccc313c131566348562921b243462a85629a23262c4864d0f8c12196a686c2f10885330e3d48c7f193f31344ca4c8d85c201ba633c82512b927b64fe8867139227b400e801b18ce330c63c89d1069e22ec40f87bb11320e641d089d51a1e273263cc39f0f75319e00f801d003631144e8834f118220943db892b191931161cf87b893db27f400f801d003631e44f689d1069e22ec63388be93db27f463c8d0d0f621ebc40289ed10ce272407789c3137a007c00d8017188a158c4f080e3029a012c64f827d1a21343600f801d124a24a4633c81f104622644ad8c670d1e27e44f886bf1a1a273263ccc791a5132362dd8c8c9a5327f443389c9003e006c3de85bb0b8617042d789e113ba27b44f28563124620a44978d29140234b63098d2b88fe15ea694c7f713f931e64fe886713920e7c1cc83a113a2275463c89cc9a4f31342b24d2584760e22661c01f003216ec2e185c113c227744f68cc318fd348e414892f0af534862d787bc9a3f1af467d4cc3924a24a440f88231212256c66184a09a3b1d5c5f84d0f803a00646874d1b935e226263cc7f71402101c1218c789987319c6614d199366255268bc999126534565cc857a9a2726cc4974c9f8d7e32844f889dd19c632fc64f4c45994231144e6823b0486344660589d49a1f090c1354d0d803a006464d4cf385c20d9264dc32104dd31ce6018954988b1af46228c9a98cf1adc67d4c4599e627c2433cc4501f2275443389fd01de007400d8c670f52343450089c3137a006c00c899d104a21a409881d913da31cc212841d0846023c4ec87fb0c6a1f243f6876113e934363e189e90f52265440f892518fe17bc4f048d9908a25f446c4d0b84761ad264bc3f507e6325a681c47f0d5931ce1998c7299ff19fc3d04c4581de219c4fe8c4513c933e60b980be988b1ea400f801b003226544ce881f104a24944348563026227840ec8c4513d933de00e801b18c1336e11786bb0cfe1c443514c73871a0e1c11d8c72992f1ca40374c9596ba1e82649c01f003233da424c945103b01ec40e884890cf03bc67c80f913aa219c4e88c97003a006c00c834f192622ec460881f104a218c495813118fe27842d981d913d9219e64b801b003232544f68cdb1046219c6814cdb913a243466d4c97803a006c00c8c9713a20d3c45d881f10c604c40ec8cfe992f200c3fb89f91402322c1fc801b0032325c4f681d90c2604c44308865105220844d888e512961f8c684c4431a0f1dd432f4d058a66197a66bc9611366241a649c9d5192607644f68cc913a2007c00e801b00321eec3db8397139a335c1378899103e24942fc8c8c99af007400d843906420d444fc88bf0d6e208c4f8895b19c5324e00c801b0262219c411890d13aa007c66b8c929a031e7437a4cf981de33e44f24cfd82e6179a67ccd0119fa27b42d38cf914021f0c4f48cc18aaa3302681c1d90261340667e8cff900a27b267ec01f003600640ec813110c6219440f8821124a252c2b189e117f6181c32d4cfb99c627c2666cccd0ac9329e49289af1291327e4848899003e007400c8ca704d612844e68533193d33e64e189bd0c6216643f887ed17e606dc2544cf78a66128267ac3930f7933ce66a8ce299e305cc1ea4cef8e4a01ba450c8271141226e4cc889a99db0714186842c99d731645ff4ce98c2e1f8a673c8c519cb20a444b826a99c7007c00e868e997b1ca465e4ce18e7a1ab266fc47f0d65337639e86ae99b7007c00c8c0b072608ec3dc8c9b1925336619d841d079d335e00f801d00321eec3db83970d861af44e689f913e20c84137868f19ab) (q (ReplayFast.packedGroup 6 0x29f471ccb7b0af938de532809d013601f45048e370292054405c8391023d38de04e809b018238da714ca6114ca181c04e809b1c52292471a80c11c6638de2b083591246053c716c82901de38b271ac09d013601f4504814902a20df405c811e9c6701744e380b301d538a602f805d1c5229f470f8a5107ee033c20e856114aa38c649180f91c5f20a4716c92f0af938a61eb83f91c5138ae07c80cf0afa384c1a64e298f52264c4ca89971052207c410892f124a23942be8561024610fa713c0130bae018402e86050c62156a711c08100fe017c3f787ed0fae388c1dd82b70402080c712cd510de5388e04080610dee38862ec84d49c3f01fc03e83ed1992109a70ec0a1013e1d5c38987949abf157c22f8a5d1ae6386c52848eb94ea05144758d5f0d1a255441489611bfe1a1c050809f013601844e387fd0f2e1ccc356847508fe29742db84730979357e37f8d5f14f1386e1ce8a4d1af70c843bd48eb94ea35d40a28a7511d61a3437f8a790d8629745ff8d7b14c123ae4aa882911d61b0c7068a5c91d7256c411892911d629b42de85b314ba2f5c53048eb94f2255c40f89490ca623ac53085b70bde29745348e198a66385e304865691d7256c41189290f6a1ebc4758a750d0e020403f806100be01744e3855d0abe181422f8a5d0d9235cc3b48a510fda37041b285d7046a07e43d04e158e661ab2709cd131171384623a84bc9c1f15f407c8a549af716cc53681451c1e2a043098d7b0d1a359c4aa4d7b94ea028404f808100fe1bf46af87af1af5383e2d98a6d028a028404f87fd08fe383441489550d1a1bf43ca87330d5a17bc4b38a691046182449a857a9c1b11fc3fe892f12c215ec35686071c171ccc3f64e05872e0e226afc8031abd23ae0a280c111d629242b88a611c0a170c52e845f19d5382661a8bfe9c0b381453e4e07936622e2702c571018229846b0cd610f49380e1ce87b89c031ccc6814d7d8f5a2f7c34648eb824223ac53a807f00be01744e3857101da03a40098339015e0ae41e98d7c9be715846f989289bff35d453a4dfd83b234126fdc4d70bcd37e63fc87d69be7208c4ad868c9bdf1a143d048eb824237ba413c82711d537be53a805d138e1f2452c83ed0ae203b26d3c4731b4d37163a386ac9b4320844ac868c828b29d41038145103e258c6f38a7d1b4237bc52682171b8a294221dca4d14b237cc0608df914ca081c03f8a0900ba271c0908df71bc203bc07c836114aa0f5c605838707f210ec0ec8a6d0b6603a40098256887704c4133843a9bf3169c2d585af14da297452481d91a6937ce103809d01360d941b4833307ae29541fd837106de03bc1308147087629240ec8de114da169c5324da19bce29f40a2881f118e29d46d08a51073a0e4c5268a551be629646fac3fb17a537ce6f38a7d14ea051440f88c71b4229441cf8a49072629541ce8a4d10c6081c19a8df514ca03e46f98df7825a04ac01e81d914ba16f45364df594ea051440f88c71bce29f46d08a51066a0e7c524839d149a218c10385a70b5629b452e81d9007a04c46f9c0c11be30fb41b34da18f6a1ecc103809f0136085c526839707420a4452a8a4904760dcc1b780f907f2101c5328a810fe218ec6d04def813e026c146829704761b145c98a789bdb14cc3bc4deb8a661e026f4c09f01360e5c14b4de798ca05126e1c7470d5d204e39986ae828b29d44098a4d1b8605126efc261087905164098a4d042e29441038a75028a377a6f2c45d0d15378e2298477093905162b881449bc30ccc52a8dcd81f2372e1fd8370828b204c526821714a224941038a7514c237040a283cb06c9051653a89251026293410a820b042e29444ab8a611b82081c0a28a491bb237342af4dc3842e370c5284145828a372a6efcdc106cd377612186b29bb703042b14b858f562e141b84dd98e0a375e230868a9bab117c2b14dd380ba271c1b08369067203a26e8c371025e373e46289b310c1357e050809f0dfa1bfc6af4dcd88b237242b04dcb9b860d9a6e4ca051386024406280cd1719371e12183729b8b37041b08dc387da35f26e0c3351af936fe3e087c91502107452c4dbd8b56168452e845f14c136ee37f868a9b73074c065812a9b6f00244488811934e20426dac1d9088936ce0eb8b97972e01ea5c4c05b1712223a6d8c0f90afd360e16582c50889204e53a8d8314f21bfc39a89570d1636a453e87a51326265c414882112c2261c357877b03d60b144094daf818a04b26d4c44f1b52297422f8a610b4216cc5328a6d1b5b11fc2998dab8ef22ee44c14da98142026c0408a090b561b246d3c48d0979204e12f8925140a270c04887a51326265c4148821118a25844c386af0d5a1de43bd844709c2124427f8da71026204441a88f90012016c23180c70ac1369e1768a050122210444888ff00f609342438da3880a04041b84d8394ea360c3e08da29b4b074420284429b471fe45404d8394ea360c34489251b2217bc6d0c7c714d1367e065834c9b23157c5304d8f819e158a6c1c9571b061a2a5bccb7912c1360e53a8207089e363c52e845f14c2364453e809f01361eac4c98997105220844b0894b1b060a3411d86af0d661ccc3a3847f09222a04532859d0b4629b452487ed0c0e365e0ec865e9b0729d4103844f1b1e297422f8a611b2229f43d5899d104a) (ReplayFast.packedGroup 6 0x90c3574e778a66195a73aca810ca218ac739c7c314d139c64da88c9933223226aec9b5174f26644b248d1842e0d2c6238bfe904b1c4c3b64817821e053a407c05d138e043c08a80e88ca3020403e865100fa02046ae86490bb217445308a65174e181c50489c7101e20942e285c911a2205c19c8014902f28244e3881714aa0cfc00a48178f3a027404d8a09138e2eac00a8817016e02c40a3481794fa0dac303807f00be296415b87a91326205c41489610f9229d437d8e6d8e6639ae12486ae91a335745d385c914c229f42e2807d010219242e88a650c0e027404d8a0900ba271c00981e906820cdc19e80eb14b2047c0a387a9102f29545288a051386028404d8993132a265c414881f10422314468892f124a23942be857b0abe1584052810108ea111c22780d1001212f440a881710e2229c0af8a5514a20e941fd83d90d8e0dbc21e83b714f2092c3e4831f053d20965308a6514da027404d807d141201744e387f7104a39b40098337067a03ac5288a55023e051c5248e6b0b8d39b63fb87b914ca28244e38e7114e2399c52e85c3149239b400a4e7194ca1af435b8a5d14f239be23f85330af637864978829128e195a412c79d14c2299453687b51bc2170c62283a114ba29347288e6714e21a943518723089e1bf453c855f064224ac6f588251319394602f89c703ee08ca6f0ca6114ca29242e38e5114a20ccc19a8a5514b2390444e8de09ca335cc0678923125620a4412892f118239041a68a5506763942736c339067e294452a8e6b9c6235ca44ec93712a22332407c89d00fa02046ae86490bb62e9c303880e9cd3004c342480f8f42203c53e87f714c2299453680811412271c6d38681091a00547348a5d0b8e11fc2bd892f126a20a4411892312ce158406080bf027e041c3dc8a550d7e1acc1218a4c9cd3028404d85c30d7a292425e81d9089e157c697cd2f1249369e5308a6514e2399c52e85c31b4e29243da86c90d8607645268a790642196c4a4894f103e209449288e90ac211141eb8e289ccf11fc22f8e658af62e642af4da78142026c0408a0900c2271c6d3480f94c2299453687a51412271c4c98995132e20a440f8821125e24944ab894b0afa15ec2b0855f0cae196c07780a50182111c27081d7017e2e3c00a8a75140a270c04881e90d020024538880d1bce203c34688330e0e016a6aeca6114ca181c050809b0cc6357453e87a913262654414881f125e24942bd855f08ea113c731c4bb1cbf11fc52e4ba794c2357453e8ba70c0e29b404e809b1c4e29240a48e4d81823582713c1d90f52196c665cccb132d3576040807d1aba199c3fb864e9abb35743dd46518c9e17ac3284d5d974e29945308607013a026c71386671c9a294472f8a4902920e840608a4d0f6e29845328e6314e2085c1a78d5d1181398e35e8a5d1cc311fc68acd150ac1397e7268a51019e158449189291052208c497895b1c8229541cb8a4d0f6e15ec72ec4750142026c23f8a5d0d7a12ec538844f1caf085c3474e4d99920e7c1ce8a551492293407c857d125e24d44148823112e248c4b387b71c9a297401e8e5717ae29c272bc6b714f2090c729c32104d93936050809b0486157c359844f1c9711d425d4e27974e22745328607010201f4536864f0fee389c5288cc9073e29545248e3f81f2076471ec57d1c6f24bc41489470cb5389e3db8a61013a026c02e89c7068e383c52481490742030407580b1149a15843d0892b104a23041a7834d042e0f5c53886930fad383e0678561124a207c4a48baf83b2196a5d3ca610c0e020403e80ef175e29b43278e0f14fa1fdc5d38a511c4e2924719c0cf0ac224940ec881f10c604aa5d7c0ef14ca181c71d8a610c0e199c5d38a5101de29947138baf1491389e04e809b00ba271c7138107073203ac0a84e2781de299404e809b00fa282452a811f015a05441d08a4d1b8e233441289370af92e9e04e809b00fa28245d38e0f14fa332408e839f02a1383e0778e3914c92e9e0778ba714c922765308a650c0e027404d808100fa2824030805d0bae19443028e270ff6198c7228e0f113a03bc05c811f1c7e38cc1c88151174f03045d34e33813a026c7198e3d02a131966898992913b298404e809b113a29240a480c11c66158463c892518ca29f244eca610f3e38dc3eb86071ca6158406080cf14a20d9c1038e4b079e29647268993133620a4411892f113a15f407c812514aa0e341c7823b04d62932726ce571c9a295472dc93701f20fec41288cd06e1392e3eb860707f2392c4978937105220944c988cd1cae2f6452a4e59840e1bf438c868d14e1395e6648e558f5629f2729c923105224bc3038e4a9ca30f6452c4e4b8142026c03089c70af611d423f8a5d0976130434d84729c6f027404d87bb029e29f45248d611c530304067836314a1383e2eb806100ba1814331807d010219443fd8e2714d21e7c5308a650c0e38a471b8a491c7e392c3dd8e0f16f629f2725ce4b125e20a44918e511ae22942728c3ed1c9f1f2c52c4e4b87ae01fc5048e491c962942726c07f1412392e2be80f914aa0e341c782569c93033c723c56118a331441a64e4580fa0174721c0bd02ed383e1c38e0e9c8303e42be4e3f80fa282405c811a9c6f2984532809d013601f45048e371c6605240a880ef0172047c71ec3991c77)))) (q (q (ReplayFast.packedGroup 6 0x76433045678f862a04524856714da10543fc87a51336262c4b38ed714ca166c75287ec9daf265c4cc894b1dab18245d7411d823a3b4e3e18a809da31ccc3ca411d9c9e105408e8e3b9c8a1fc208ec0ef00fa282420e8ed114ca047430485bb1c753b4620e8a5507f203bc2d08b8514f93b363308e3592a2253a414ca5507f210543d38993105223144978e351d9a2994767cec70b293b36050809d01361824713857d0af6332c52480ef08ea208452e4e358ada153c71a8a6514923b2e3048e269d9305cc6fd4ba5974a29c2722c7f91c89379e6f38ec18dfe1a32722c7d3082a01fc03e805f00ba1fd476483cd079e3b0c0bb8e4500263b043d04ec38bbe05cc76187a09d9328244e38baa9d8f03bc1b84ec5810201fc3b44ec3810201fc50489c7171e1da2760c6ed05713afe103868c9d7b11fc75dc57b1933326449a48219042052275cc0ef0af93ade20e87ee9d6b344c4a3481f8d8e293220ac81f082a020403e85ef0bf21922756c9b313053a1e19a83ce9047038c0a8481f903e208a73ac8a104dd386e1cc814e90471054040807d0bde17e4326481f9cea29e43188a6d082a181c4118a7d1996297440f8ead082a167c050809d0136053c0a8858f104315cc25d481f882a181c3188a6d1cea29e431d882314fa332c52e859f0a9e028404d881f1c361e9c4c9882912c2208474384bb08d61b32743ca790102018423a84d50d9a3a1c759ca751d631cd43564821872a3ab240fc63114da39d453c8415104629f430380a10136167c26184c1089e11ac23a8a710f4e264c4ca89971052207c410896112ae252c3568eaf8d161dc432b4e1b8c6229b473a8a79082a208c53e86070f4e265c410894b1cee29742cf86070c6229b473a8415104629f470d8ead9c4e292270dc6070c6229b473a8a79082a208c53e87a7132e20844a58e7714ba265440f8957132620a44628a550a9e028404d8a09138e386c60684bb01de0424227846b002a29c46dd8a750d061e845d58e5986e2388e1fd8a589c3729f43d38995103e22ec4c9882912c218ec04e809b0102282403089c708ea163c0a484d50182038c06c8a51002a0d3453c86ad0e661cd41ec8a7514b22fd63418bf49047153c0408a090fee16843dd87b7104629341d086c90d7e0e5c70d848b0b2d386e03e8a0900c2271c08c80ad175b11c42ba48238fee16843db8a790c6229b42a78607175a29c435e8a5d0a660c8475089891046253432b4bad84be1fdc3db87bb14f21a1c3678e231c36294410b8e590fde0c845d68a55083a362452c4e5994f2020403f87eb0ed2097c3fb83211cb229241cc8a55175b090c1348bad1d3d3966528812107460d2c1eb83d90fae2964371833b0799386e34387f70f7629e463c8393149229540ec8243064239643f787330d5e258441488e11306111470d8eab87ae3aa637e87d69cb31fdc3dd839300fe01f4504806100be271c1fc8e1f084e110c3eb833511c61cc43d0881f171e255c72c8e989c471fdc45c88bb1052207c4b088e31c46294463c8393149229540ec8e7b06423a742214ea787f21fba711c8bf1046256c45c882912c21fdc050809b042e3a3c34786fd0dfe113c53a84bb1c463a9623a8e149d2703047494ea387f23a6c3bd4ea18fee1e043bf86fd0e661cd47118a749d3f23144b0836f0d5e3a761fc8e9b8e661fba74cc0dd06cd3a5e0878c7a9d2b0e9407183a89d27113c2ba4e919cd21e82747c2170d193a2e4b3882311960dba68cc243042e0dbc3468d19118939d631d8a690ff21ba670e86518f8e29d220ac06100ba194420a86310c76181220ac65114c2181c030805d150239d453686050aaa17642ed841514f237fc374809f01421c4c3ca87331d163a3c41489b10fc60fe4200840714b2295419d87a10dda0f52747c94712aa264c3d28a7d0d861b1435b8a5d149a29c422f865b0d1e076410b8a4914a23a362d78c788dd33a2c3898a09138e1e1c40186f314fa1e745c787a51c4e2654524881f021224943744e8b8e26028404f8e830e661e643e9880314fa334c744c7e30f8a0fe42038a5914aa0cec1e74e838142027c3cb87cf0f251056030805d1cea18142ed85d90ca215545368a81082a29547418e871b013a0e54086511cea29b4030805d0c0a15542ec85db082a29543038a611d0629747448a7d0f4a264c414896113622a0430380a1013601844e3873d0d5e1f8c356823b08e61f141fc847514b212ec19d858707193a2654086070142026c03f8a0900c2271c2d5873d0f8229d47438473097611d42c786ad12ca20844da87e30f8a0fe452c833b0f420e1c1c68683072e095a741ce771292207c4928e831b013a1e03f805f0e3219fc37c87a106760cf415b4e838f8a157c52c845f067633fc538441595021dbc5308607010201fc3e08a75082a29f47418a5d1cee252440f89250abe117c53887190cfe1dac3794e8395021f1452c87c114ea298439e8e829d0b1bf43454e838b56028404d8e85097613042278e7b1d06157a742ca09138e11d42c78bab0f422e3c05f80c10ac21ab4741cc03124510563d28ccb0aee28140488993132a265c414881f104225844d889251296157c32b852b0e7a1f8c35786ad05ee10542238487182b305403d4ccb9cee332c3d24e818b561ef273fc39f175e292273ec0cf069d39ee3648a4d1cf3) (ReplayFast.packedGroup 6 0x110a615c9c7141230aa614c5550b3604546144f178aaa1e82769c3330f41391619d87a08dd31ba45408415023a15543d2899b1316259c78585909aa702d41e746e9882a04742aa85eb14da17bc53087a5132e26644a5899d12a221a44c989b3118a23944cd898b12ce16442ca80ef0dd2043c52a837107f20fec3f888299c8a2962410c7a106ce07e400a46e98aaa01f4504808100c2292437481191a9202d42f384d708ea076433087a10dd61ab43fa877507f2110a374c0ef08ea271c504811503b204ac0678a5106661e845c78eb288771cd453a411d882a028404e805d00c229a408e843b0c0a354c769443b823a29a4050809d013617e4536843b14fa1ba453c882914ca182466587a51dae29744c98a49136624bc2bd857d08ea03bc4104829882a047453485f914da10ec53e86e914f21f0c540854f0b2211d42ca89c714121e9c4cd898b12ce1ab439987350fea29d44148381022a2e3c3d04f1596e224d2786c0a1013628240408ec5891a1302374ca691d8a1f0c3748a809d8b3b145344e73868a1e82703c0a1013e1ccc3a387950e2629d25d6c3ed084d10ee2fc8a6d087629c408e841500be01747868e7315021fc43db87ed175a1b143c18a4d0fae0f5c70f83f714a2107410b8a5504860d2c7038e9e975b01fc04087ed0fe21eec3db876914f21ccc1fc805f00ba271c0308f130dfa1f5c6a883d71c3e1e6c1fb8a511e1e10744728a55133222f44b2834d1cf603045d64f1394f21edc3dd8a711e261b245268f151332261c6bd4f158d9229344ac89651d1e29446648e7b14a93c4e53c8a5d0d9e14cc1d08779149226240ec898b129a1982788cf0311cd2096050809f00fe020474188250f313c3e21f843d03b20c8452483a114993c3653487f71da53c2e23a8ce09e1303bc0a48a489e0f1a5c3d04ec58ff23b4a610cb7b0af51946050809b184110ee21d8a691d8a1942782c77f1e07262c4c44f01900a19f277fc47f1dfb14cc24c4ec58102018438c867f09aa1bca45dc3350f4110ee08e841500fe020421d8ef9117629f47798ec51aa21daa77dcbab056d354602f805d01021fdc3eb87f11c3e0fdc1dd83b91aa21be2779c07f01023bca45dc43b1df201fc0408ef311753be603f80811df1327e64f855e917710ec08e84150142027403f805d010201843b588bb0c0a354e3fd867c9177020421d807f0ed229e408e8a69082a28242fc8a6d1aa6297445d848b0ad616445328e018c1239ba5b4ceb50af522ee52e8a790f461a8435386d3040e08bc52887a51996265430489af14ca22ec2a78b690ae9354e050809b00be271c23586a10d4e12ec3608d530466271c5048081091a00542a78dc186721e826a9c08100c207d469dc4d50df110ee534843b0eae3b4a64ac7230142027c40186b70f3110ee3918733023a1054050809f013a01fc02e808100c21db43fc867d0f32181435b86b914fa29743d5899b1316259c70086ad14ca11d41abc54f0b21047653484150142027c03f807d1412020408e86530ce610ec5328d3b0b3a16942d48a7d14c229745248c6914e2325476987f11df6387439187991bf229d43d58d65132a29444d783ed124a109c2af85611b82113c06083570f361a5c6a9837d06c93bee339859d14c2169452e8c6914e201fc0408ef30b5229242ce8a611df635945284efb8b3a298403f80810f5a26544d789250abe113c1ab8ef98cfe1da264ac4150fda3b4a1abc9c714121f5c353835704523252634c45f0b9731a42af443b823a19cc53484150b9629f42d985bd14c2297421d8a7108be157c49189b312c23bdc540861d1ccd3bde70087ec9deb03e47208407113a0dc221dca691da6047433985cb14fa16cc20a87f107f21fb42de8a5d0b822924530807f010210ec52c841d14aa3bac52883ed0fae1c8c779c7190ed13bc6009855a9dd703e4067856106e2186e5c18922887710543f8807f00fa0eb4213861b0ac2248c492892b136626bc4a888c510c6226447188c108762944727c3d9069910ee1c987b90d6e1afc53c8a4d064200f421d826e8c3710543f6807f00be020406080cf14a20e4c199836306ca1ee43ea82290d6e1a5c6a882b70df21da22e5ca69023a19cc20a85cb0c3a2a047758a610c3629543f8841d1c9d3bbe1eb87d69bcf379c53a461b94d21874540861f0c361ea44ca899b132626bc4c589b3124a259c462892f0ac2157c77783f90fe61ccc778857906da1ad2778ca050122270c2bf847f090629742df8a49018a2dac1b94eef86e2281404889c30af203e452485bf14ba11445f086b29ddb0dc45f0836e9087210c03d4eeb8bf20472774c0f91dcf11fc2bf45cb94d2172c7694e5f81de051a2e5c11d0ce610543d48995132626bc4d98925125e15ec2fc8a610ac2157c22785cb0b7e397a2e5c0c114c2264c4d9892f0afa15ec23a8997133223943d185770142026c52485cb1c82048c06784bd14aa294419987ed0fe20fe421f844307ae1f5c1b38e290f060a0c53c832114990476534805d00c229b4302811d0b4616e42dd8a6514ba29f46b4c6090acf35a43d5411d94da047420a856714fa168453286091da6168453285b714ba1fdc3f687331dcb11fc771c57b126a3b864c58edf92ce1ab276ec7231bf1159e5248a6d0ace29e43d689971dae2664532894b0b3e297476dc5331db3)) (q (ReplayFast.packedGroup 6 0x170c6b984bd149229443da8e7b136229541eb83331c512e964c388e50fee1c643eb83d71e1e1ee435e86bf14ba293429983211d41219608e85ef14c2157c227811d0bd629b420a835b0bde29844128a79101e1fdc7118ba514ba170c52481d910ca2564050809b178211d42418579097a1af43648a71149a11846fb86af025e08f41318dc917971c2c3464bc1882a209453c87f71cb12e963fb8ef69363076421f480f882a0d6c08e85eb14da17bc530882511d629e403f89c701020184540876b0c26203c3e987cf0f5e2e944da89b11aaa26644d9844f08de249c49989470aca170c2be865b024629225d2c82514f21cf408e85eb14da0d6c30989c714123a243e285e114b21bcc0b98b8e901f0d6c08e85ef14c210542f58a6d104a23ac5408ba514a22f2c5e0880e979726d44d889991366249c4a38d73185229725e0c35b023a17bc20a85eb14da20944758a81010201fc3b5861314f21cf42bb87e3080e295419d8bc11c4a19fc6d34bc19502209408e85eb14da0d6c30984150bde23ac2bb87191b4d2e961ad811d0bde298454088250bd629b43098a790e7a2e943f187c507f2101c52c8a5507da0cec1e787d7079a177c5e54ba5813a026c4da89b1133226cc4938933128e15842be865b1cfe030409180ef028e2922475c07f010229d43b48b811ae920961ad8c95100629c44128e1d11d62e92412c11d0bde298464a8a7110060d6c2f58a6d1502209430986c31cce29725d2ca75023a17bc5308c9514e20d6c5d286c314ba117c5e08e0c9d070c843c04e638142026c23a8e629cb31ab4711c7330e7a1fb45404dff8d7a3b126dec5dd0f41356619d838c96e72dcc4914d558142026c4da89b1133226cc49989470af639dc23a8d58985726644934c2994f22a043098e769757315c3454ba58f6e1fdc6ba4b9d93322562410cb9d0f410d6e50489c700fa105408e8a6506b629f42aa8ba50f422eac2cd88210b5e30a46a44ba594ca10541ad8a7d023a2eac41085ef174a105408e8a650aaa0d6c53e8bab0b361e7407788210b5629742d78a490bde29844e38a09171e19fc08a80ad14e229546de8e231aaa2ffc1038c2b14a2033c1b8861b0ac930ae532841506b629f408e85551756166c07788210b5e29242f58a6d06ce0d941eb839d149a076421f8caf1b8d2e962aa859b0f3a16bc5248a6100fa01744e38a090102018437484d7023203a46988ba514e236f40a2868f12b6262c4948565019e29441c983ed06c52eae532835b14fa20842d58a090102122a410c35b14fa04745328555082a01fc03e89c71412165441087f70fe21eec1be842718562eac3d04c2b80fe0d6c53e88210fee047453284150fe215542ca87bb06fa01f40408a090fda109c2c887b70f3a122c3618ec30ed21bac2f34821938e28245328415023a15542ca8821022a30ac3d08b8f1bfd36064cc886490432a0420a811d14ca0d6c53e807f00fa10bc72c87cf10062a042aa807f00be271c50480811e461dac4108d809cb3295420a811d14ca15541ad8a7d0b2a164420387b714aa11d40778a090102122c3618a7906e22ec46704d95887e32bc1b8490b8de2179a467c9991215203e3e28a5886b729944078d951502047452a8555082a0d6c2cd80ef1e3a2e1240fc8ed119d0d6e1ad8a79103e381e399886988ea30fa40fce830f4a266c4c5896708ea282404086b30916090c40f48218f421bd41008efa901f04745328555082a203c2cd85951412020441085ad091520861ad8a7908ea04742f585ef0f46173c3d584ab13363a0c4c587331dbd203e08e85eb14da17bc5308a651b2a0d6c53c8555138e28240778115101e043c5248e5908ea381c3e987ab03b226744a888690256033c52883331041381e5408e07187d39665328d951bfe04742aa8415022a271c5048b8f1e3d36561ad8a79023a155420a807d010201843fc8e1d0fe21fb41fc87330f4a266c4c9898b1366259c46286ad08ea166c6ca841d09ae34c26cac0ef06e2295267cc4751b292e964e38a09002a30ac5f346e9816a37ea1adcf1b023a1ba42aa841500fe01f404080611cb21e944ca89af12ae3c941ad8ba51d92109a5d2c9c714122e921adcf250dd23c6c72c87a51336262c4b3807f00fa10bc3418a0900fe09744e38b8f0f3a29543d1811d0aaa105404f809b00fa0204793859b08ea122c35985ad0956090c526829505220e9c1ad8cf9084d3c9e4e38a09171e1e7408e841500fe01f405a85e7084e1bac37887ed0fa60f4a792c6e9023a39643d2899b1316259c4ca89af12ae1dbc2aa841500fa3c8c54087f51c761ccc77c8a711bce1bac6078d309e471e744e38a090f8a1f0452c8a75171e05cc2f38f218de20f52711cf2107f238ec7114f1d880e295272ccf1d082a04742aa859b01de3c6c52a87a5132626cc4628e5906e20fe471d8f21880e2a0271dc4151c75396652a85550b3603bc72c4f1d9e36047437485550f4a266c4c589670f4211d43d18a090102122c2d684ab14aa027c04d86b30476090c526829505220d541d34f1b823a17ac53686e90aaa10543d289951336265c4d7898b1332255c4b388e512963c6c78e4f1f98521e8278ecc2b0f413c6e4e38a091e36166c08a8b8f174b379c5d24f1b8f3a282404084750b121acc356848b047616b41c68a4907f207643308f198eea) (q (ReplayFast.packedGroup 6 0x387463387fd18d630a44ad8e1d0ffa32cc63388ef1ae637e43918d5498fb00dc6674c299c3a1ff438987571bf21fbc66883bb1a8e1bda4adce1d0ffa32cc6338d570b421edc6f3895b0d8a0f5c7118c7d1851355e70e87fd1966319c6ab86fd1bf2387c6b94d579c3a1ff46338d571c3f388c70f4e25883a3562711c75f083e1fba70fcd5f1851355e3fe8cb31aad38763218be49aaf355c706cae91bff1f2c5874d579aae117c4208afe9bef0c9c3af87969abf28b43e38a3892b71ff46598d731bf21c8c38986fd18ce1edc36287830fda18ec6f3895b1abd379e2a78d4b1aa3008c013857492b733546a882170d1a256c4c5892907b2374e5748bd715cd357e57883d91abd32ce2d58cb29ae733443af875d0eae319c3fe85771ae618ec2aa85f30fe234e40478dc9837a37ea6b9c7d5033a35cc3fe8c6719a21d743af83d71b9201b403282e11ba631f451a86b71b4e1edc2b78d409ba7023c32287f1036e07042548bfb0c0931f601a803918fa28826e4c19d068e0fda6dfc2171b53117c4954da78d6e1aa26b9c7fd18ce33443ae83470d8a1edc2d585a7192e1f546b94d858f8e2d02628cc510abd35ce3cc819d05ba0fda668c3d718ce1ff43f687ef0c62190c3228d730f721edc2d085af0b5633441cb8427060635d63c887970e52151a668c3470746108c0478a21146228445128a0d007a0764067813119a20d326b9c7fd18ce1fbc3f686430c8a18c431d83d70d6e1b0c3628c971ae6108c04780350072288451a8c7d9422234463e8a249ae70f5c21383030f2a1bf43898d5f9aa235565a087c7165935465d28cd595561f1c5584c9789e2151a633c57706b530a604788ef1851313e2128c298c8a1fc25e0c7c916452e9610b88351d1d2e3e520808e96d3122c2cd49978f922ba2492ccd504d523163e48aec907f268c41f48418f8e2c1241acc47069520ce23f882490532ccc2db8afe904b1ab4639868a90431f24578480d93e6325c563414586b604742f78a610aee01842f58a6d14fa29c45028091138620942e48121028a1e942e589951336264c22c89af131626cc4928967125e15843568c190d6615fc2bd82f917c2029430a829b80f6040c422897d10bd05160308a7d16f60d6c23a811d0bde01842bb85eb082a29f453688250b8a17245388a610142027c04d87a50b9626544cd844f08c226bc4c584bd12ae24944b3856105362a0440687f91c3a1b1c53a8145149a1a3437e87950e661abc1218a551b7e1fc2406c35b00c204742f58a6d0bde15dc530841514fa20942e485c508ea29c42e584610136028422784bd0f4a26544d789250ac20a6c5408993136623144cb8999129623944cd898b12ce26244ab8483090a281404f8091138629e43668de7101a15f430a88290d5e08ec4108841051a081c346870b00b620cc4d1883f00f60c6c3bf865510692106502809113860e541cd8a5514a203245b548358476281404f809b0122270c14682070d1a1c2c3bb805b1066268c41f807b05ee110a410c23b0182281404f809d013602444e38a09138603440638a5116d60e6c52a8147051a0ccc0838221171e2082414c7a5132e26644a588e51336262c4c48995135e255c502809113861ccc3a0807b1082269c41a88290cc21dc43ba868d16d2016c0c3844496d30b2c220895987f21fd2414c091138619540eb805b0e160c7c3c0480d818204742f58a6d06b6120c2428415140a027404d8091138603bc2bc80a5028e196c1ca81d114aa2dac357836f0e660fe41fd88290fe50a6e0608a7d14e21e944cb89991296266c4c58967132a26bc4408483090a0484502809d013602444e186130afa195c32d80ef014a07440eb8147053629e4366873d072a3614357429b891e281404889c30ede1b1c29b8a4d123624744d189a7101a20fc41a8851001201ec02d80d3047a084414d81f09257157c62b868e904b29c44128a60924f03bc2bf48258aee028404d8a090102172c227845f14ba123425d480f883a0e32030c82514f2249c407835b023a17bc2f58a6d082a271c030892b14a2256454086130e7a3b8c2398e6292b329e43fb87f11c46387c3eb86fd1e2524ae5388a61013a026c4e3806112562a043fb8e2308e6398c356896312ce26bc4c58925126a15842bf80c1019e3c22495c0a10136184c39e8e6714ba3b8c23a8e630982113c364855f149a24ac6338e5c929f3c542bd4927901e20941ad811d0bd629b42bb80a1013628240408dff14ba11fc4938a811852184c5b44927901e209420a807f01022e043b48ef91de63542475ce8b0d69219622f8499189e157a407c80f0fee047420a87f107f2209453c8e230bd629b42f78a6111d621944b1896112ca26bc4d9899912ae24944c188e1174a29c42af845f14ba170c6b98a4914a226c41eb87d70dfa357c34682071ba521964128a79023a17ac536880f0fee10543f883f91c460d6c4758865124a249c49489af1332262c4718985174a256c5388ef714ba170c52489b107ae1f5c37e868b0ef60c846d48a4c90cb209453c811d0bd629b440787f7082a1fc41fc8e2306b617bc53088eb178226644ac893310ca15ec23f8a5d0b86292472081d914aa196c20e894f14b2254447489b107ae0f643eb8a510dfa1c641c98dd31d7e29c25e0c0a101362394356855f0ac211d423f844f14ba) (ReplayFast.packedGroup 6 0xb4081424d805e0932243c031090d119600f846488c7007c2314535813214d2020c019008100fe00c803e8a6f026429b40438032010a069c01b01a53a0635e8e809e6b0b5479a42d3813e0b4a4abc0a112ad35060138d409a7b009c69e4d49806a3522246c0390919122e01c848a809700cc025454d814215322a3c0a10a8d152e050854a8a9302842a440e78046039a074c02301d103ae01180ea8657027c195432f813e0cba198c09f0661078604e81e083cb02740f240478066011a0f3c09d03cd0126019804897e700e45f94119806a046208dc0350235096e01b825a823f00d408f446f804e11ba076c02301d90cb604f832c8473009411c41e3813a078a12cc03704b1097601b825c84af00dc12b4473804e11ca238c02708e108de0128236846b009411a4233804a08ca79bc0231e6d3df627484d69a9b009c6a64f7b8d7e1ef27bcc5a70f753dde110822b05710b4e169832c9eeb134c37c4f738e261f5a7b8c4d30de53dbe29085130f2d3db63c885150f313dae2aa85909ed301140a848bd933222f24b6c9af12d93d9e23486a89ecb06441e74f63837e0f3a38bc0c302551c5638a871700dd3d865b787d69ebf0ab41e6483f907e01ea7aec2d905713d6e27a86a69eb318c43f84f578c0e3d56292865e9ea71aac1b74f5185f60be41b74f0f9e1e1aa27a7c1c90cc120ee02d894310753d3637e86a69e9711fc4b2c99912ca1ab24c4c989131625327a4c7f10e66181c7724f4781f20dcc44e85809e8b03bc1b948d991b201ea408c81100113d0e23a8598992332443d34d019a020f327a0c2ef05da0dba79fc2b307993cf6060834c91f3269c47c4f3b8d921ee279cc6ff16291efe36485c30f7d3cde057818d01d53cd60fa82369e6701140a34f3183fa07ec1e64f2f85720f32796c0450b86053a795c0f91519305e60b8e409e53170c3de4f278e661fd2792c30707a93c8e3e08b149e3f1b242d587be96eb14dc5ba807a9e3b0ad41e64f1b866a0f32789c6c90f793c3e103834a9e13081c1474d538686354a77dcb0f1df31f1c58a4ef78c761fd276fc4751dbd3bce0e4865e9dbf149425d4ec58d7e1ee2499c999126615f2756c77912c33ab44b04ec38f862c3a75fc8130fe93a86303857c9d3f184c2be4e2f9c5e264a748c4690d412e6e1ea83cd031e2e6a745c07b107e20aa744c7190de933be3938cee9cff02f47484e4380f620fc45848fd934623f270fc99912ca1aba656c06b00d21cc2215c1c1038a2fea214c42b011210a2497c1d91c8210fc656892e9c3b04b409581d9155a00f45804de786761e841e683d30836390a6bac6030c0201ba6a1c5fd1a85357e3068e2685030a0c14084c29aaf184432f8d3989fe15ea66ac06b00da0fda64bc1c5085930ee3fe87b697ef1e9c61d86b2975b0d941b0819901d1259e5fb895b804e1a924abc4f30a8d12a64ad8d39095200d401b8083010a28546058957175a37e43898d5e92af12a401a803712b628546058a190ffa23bc50882430fde1ccc35789671316232c4ab87831bf20fb450e8c6b87f60dba4abc7fd0fde1ccc2548035006e256c50a8c0b143232cc4778a110eae28e412186af12c626bc4ab8c671c3a1fc43188c97010a34e43db85a11c3e289437e87231aae28d2477c6c51c0512a670e8c670ffa31ac70e87fd1966319c254875f06061fb43188d750d8a1ff46338cb31c3a34e4254875f0606108c3f68631192e1e5438988ef16d32b7c3e38ad891df1ff46338cb31c3a34e447784a90ebe0c0c3f686311aea2da464b87950e2633545798de7154533563fe8c671966387469c88ef09521d7c18187ed0c6235d45b48c970f2a1c4c66a8de71cf71f2c5974cd58e2633526f3c24309520c0c3af87fd18ce1fb43188e1d196635d464b87950dfa181c211808907f234e44ad836f1d3e232c4d9898b12aa251c4b386b31aae1f546f389e31cf5379e2d08de69cf71bf465e819d08ea32cc6a5819b157e2bec5888e5d0d22081c1b483670f6a0e7c3cf8d490b2d397624886569aaf1f1c3458ce588be2bfa5b4c6b7165a2d763e58af08953319c70e88ef07f2256c3fe8cb3011e191421281b703821fb42548733192e2da424585990b5e355c72e8b5d0d6e2b745ee8aae96bb1ff44ad8e5d04b61e7c3cd8e1d18ce023c3228d1d19661ee41d18e1f0e461cac4f98add16062a5455782bb16ba090c01e82051d3e081c6724e5d8f361b143dc839d13a62b1c5ae87231cb3088c3514d579c3a319c04786450ffa3474477895b1aae1b143dc839d1c532b246b9c7c91575355e70e8c67011e19140e087fd19662da424585990b5e1fb43998bfb036e12a421288ef07f2355c56a8aa717bb090c5ee4d5798ce1ff46598d391c3a023c32287ed1a3a096c3cf879b192e35cc3c18df9033a1814033806d16ba0aec6ab82049ae71ff43dc83a31ae6387e6fc879907e60caa6b9c7d50e5218140cd83671aaf081c495845f160a1f245734b698ffa19140e08e1d19662da26aac24311d534e670e8c670ffa15dc31d85550fe21fb468e8d390ebe023c668c1bd199f179c614c5f309ad256e70e87fd1966319c2bb895b0c7615543f887ed1a721d7c04781c116d1256e1a387fd196630a44ad8ccf0022270451a86b70e461ee43db8df90b42169c0ce8d411ae60fbc3028da709e208cc13f8798999f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3455b87a9132a33147dd8d89168e081c38c867f0d4e417e22785caa0bb0f64819505b8d6e3f2c5a850598b8640da82bc3fb15c941562d78fd4a0a70cf419f898aa0a3024c04b826ea09f0bc417c8268a0971ea44ca8c4d2095413641f8d7908c21592825c83f108635e48238815209303246b0504788aa157a822c3711ea23f040825043889e1a9a820c0c90ac538b67168146a07f117c348503d93e61c6439189f70e6e27ea81dc9cb12ea40e60678dd4a06f1af43db50358b56130a18cc77b0ef20c647d75033819e26c4818ccc7069940be34182ab0de940b61ec902b83a210fa814c3e1204f03441a650259f8a1f14811c5ef163540860078036a03f19fc38e86a6a03b00f4250501b8e1214c43bc5019842e31b280bc2170d214056435896a98ef31dc7dd5013988e0d3a808c0cf18a635c2807c70d00b625e2806c5a10f6d402e10b8e92a01336d45068a9d07322b92749ccbf198a1a3c749834ea00f153c2d19005821e1652801c241047a2d9a800c5250f293ffe1038d889ffb14b432b4ffb8d4a1a8417182329ff31c8c3c74ff7821e0e1a1efc3df1feb084c1a54ff3864236d27f6cfed1ae93fc6190877e9fdf2d242998b049fdb1cbc33f87d705ae1bd437c851b1a8d3fae653855e9fd338d432b485788ca034c42b88fa9fcf19fc38c87d70d4213d47f2c19d0c093f8e190843c9fc31c643504fdf96160c846f54fdd8e062e527edc74716813f663ce83869faf16ec7eac3990f753f4e07783869fa3214c41b4fcf8132025432f4fcd966e2c843048b2c94d329a40078011123d3f2e19089b28013119400488fa9f930e643dc4fc78e0e26aa7e2c7c51f871f2c59a4fc190ba210a7dfc4610abd3ef6561860915813eee1ec8a109f731f147dbc7c315d93ed67da8fb71656187458f4fb78c1a184c58e4fb5967e2ca43048b349f670a9c37b4fb18a2614742604b9b856a2e6a7d7c5310a562e5a7d6c1bf02ed33be677806f1f5711b43534fa986160c3c1024fa7856a1c5437a4fa58e2a1bca7d1c6fb13820ada7d0c039006a165a7cfca991d062a0a7cec51d09193e6e345893c92b700944ad4f998a6600f424f4f97956e37745724f958a4219347c9c0890ed53e46290876b1f1f02243274f8d804a008c1b2464b8d060cdc3d046478c96022c3234f8b810e020c3274f898f0e1e2c3794f878386046a7c2c57d113a0dca7c1c1c3023d3e0639a8b389e6b0cdc3d081f906c139fe1b18369066e08d25d1c09b00952916005800d0689290654880f915b128f610084d50df528e63418014946b066c2ba4a3186722e8a516c115070d28660098339143128a6012802306d12896571899103f60e12510c6f50d4e26f60fa89bc943b2a141cc8ab89433037450ac36506c60b8411a4a11842e0d2a506c3fb08792826569833d067e25d2503c5b713d71af43de49c18de60b6437d49bd85aa08ca4d9c3fb048626be1b78caf087926b6121826d1c8201024d5c2150d1926a632e89890f0100564fd8014934b279c4d249a393c6268a4d0c9d7134126664f78998932327fc4c8498b9406262a4bec9f712f925d64ef897492a3274c4a849439396250a49ec9f3127924ee4e7893a926f276c49b491f93d6247a047c9c7011d245e4e38916922b271448a4033804200ca014c9bf0051237e00b88de934f009479a42d385fe0b4a025c0210095011e01080468093008402440418126010201fc093007d010e0498042808300ac020403f805600fa021c02b0085023e4e0808e80230044047400f801e023a00aca3d0029269651480149347289400a49a1943200524ccca310029264652080149317291400a497d947200524baca210029254650a80149287283400a493d946a005249dca11002924de50e8014923f28b400a49179412005248aca070029021604280148107020c00a40398072005201bc037002900ce0198014805300a400a48df937a0052043c087002900d601a801480b7237c02d400991be002246ec8df11b9223646f888c90af237c42b487591be21d203dc94300f5240e4a1891691eb250c481483992fa20e240dc97d103520664be881891e725f448f48b592fa22d2418c97d106120564c8881491132644444485d93222172429c99110a520be4c8882e9103269c44048f1934e25d2476c9a7122922964d388a4910f269c4434851934e214243fc9a310fd228e4d188a2911f268c447485993462162426c999109911364d7844c83e326bc0f840ab935e02aa469c9af127922be4d788d2908b26cc42248ad936624ea423c8ed108d20f6476883c90d723b4435484b92a2212a0d8c951036106264a881889107254449b42fd93160bf23e6c9a90f9922064d287cc90ff26843e64879935a1f3243bc9ab0f991136478844c909b23cc226484b91ea113217ec8af05f90b4645682d083e322040f84847910607c2422c87f03e106c643c81b0831321dc0c440ab909602aa41ec84d015501ee423807a9073211403d405b907a016a41bc83700b5206e41c805a8013206c00448199032002240ac81500112f860168be096d700bc5b540bb817639fa374c5590dd13b262ac8ec8901b1c8c406437f867a0dfa7bfc7351a051efe1d087be9e5b0e847964c9d866a3272082c02d02090c8e04b832283b702540ed40d58036035210dc01d0435087600e821c8207) (ReplayFast.packedGroup 6 0x3224435881f04da04bc21b8374a2e71b0c26151718a2212328b7c483090a2d9a8b6c3f307ea01ba600c7d707e60fd46004c8d8fae1a8c0ce8c8ca2d7248c4968b8310d60dc421a812aa2d31f1c5a6516787f20f3a8b2c0cf18a1458e2a284c0a2c306441e9515f86e22ed65da88c6a2bb0f3c16b83d4a2b71de48accc330f4d0bce60186ae83df0bcc0f7829c9ebb3a1c1e983091eb9455e11786a2a2ab1cdc34591539af6454665f8984a29f0dc489d8405107d453620e83cc96c309e45b0514b84f22bba8a4ca6d0022003c4cc4b8b84222e2a8a3c5770d6608ec1c28389084a046a8a2c3930709450e0188b95227945064b0877aa27f06ec08c513d8a1206bc5b1513b86e20bdc1b9513981860d3289bc6c1008a12fa7d1c79d1f4544d60088034a26711ec2bd51318b2e44be28e848aa25b147c245508d8132024c846512b819e4282161c1ed05860a7a894c0c91029422e00d801913da308c84589c8a24f21ac49c40a990da02a2892c31b0879448e2ba85f7224312942384849917e2f5488f46259092189288fc2171d8140de2de90369bb7113c6ed511d8a4a19f2876c09921d932163968c84a237414410b8a6ea233116c24c51178cfe1c6401280270d4d44562fc89e2a20f00c4016857ea1cf016c490501788c21c2480b50bf9f762cb2851c33d217d416e23586a08097012c840502583b2110a804c70b0ef53bfe11e86ae9de710044d8404b8f8a2adc53f8a4314022cfc812910710062d441ec83211de6012c5a382171f7622fc6628f031912238c1378269141a36d42229009087a00ec17b8ae5153a07240eb865521ce1e0459487090e162e54852404b967e3bcc55b880316a20c841ec8a7f1486280402588bf117223046628f031a26316c4718a0d1b6a1114804843d15ca2a740e481d7034e0ff487b8ba31616439c6f58fb516521844852884310ba17bc58d8bc50abe040c22d857f172a124c851404b956e0f641a58209040e0d3406083df167e3bcc4018b51222a2c6c8148d5b01922a7402588e5119e3bfc3e48b4d0e3219fc35187b120b61af45728ba3021e16bc0a64eff967e2ca43e48b4d0e3219fc35186a70d7a113c77f8b0aa13b11fc24c404b956e0c8453f8a431402111421e804b034e19541fe85c30b5e2c2c5948611214a41b45ca88111252116c23b909ca22b181c55b8321167e43c42f78fb50b420d5c025857508ea2394227846b119e3bf45854ef3956e200c5a8832107b23bcc5a382171f7622fc45c8cc51912344c471826f04d228346da8445201210f401d823b15ca2a740e483f921ce0e2c75c8b28a22720bc41b4ef3956e200c5a8832107b23bcc45c8cc51a26238c5068db5088a40245728a9d039243dc5d18b0b21ce44466958b289de72adc1ec834b040e0d3406090fb1636356c54e880316a20c843e48b4d0e3219fc35187af0f621af40258ba3161623a40a885331c6a3bca025ca811b6a11148048a9d0392054487b804aa21f209c4a9510d8a5614c40e883fd172d43a68748498a20f1f1455b8b530f4e265466291071f762d1a885c657034e1982882c1530bcd3d6e33f8f5b2209441e87d9106a21314c42728778a087081c82151078f8a2d4c3d38995198a409440587231b12081c3e48fc5169a17cc882c67f0d4e1a8c881c6b908dd440623b857aa1ff075c32d50fd8f922d3287dc7c50f9617bc59a50f9814a041287bc5c313d543d62998aa4a1e71a8c35386bd08dd43c62a785511f6943be2358574a1db025c3bf50eb81323eba874cd13120d439e08785af029d386e08785af1c354396299877ea1c71f3c37950e18802437e1ec8fe2a1bb14442a550db87ae0d3286cc7110d41435e42980d4a1ab1a9c869c9bd0df143460688560a19f14c432b50cd8ab20cfc3d050cb8802366a864c52f0e021de2863c33d218b1a0c3d050c3807a1272860c1bf017d42fe12a8384a17b063405780e6a177137426450b98a2e122a6cfc7190d4d0f861f08d9ea16f00fc24f50b58aaa4012859c5ad091542c61218b86a15f116c2504a5194a2003c0088950a15b400c35750ab8a9e15d20d4c19702a102a60d480a902bd42a6293847b093d429e0d581a5025d42960d7861116c5428e10983df0592346c13750a196da0d3284fc011127542766888498a13700444c84fd19fa2035284cce350cb5425e052857ca12b149c32f486780360064433812ca1271e9c53d509188d61aa2847c10f029942362508a5aa117230465b812ca11308245c65087815215f2842c5550b5e4012841c50b0af5409681290818f8a2b3a83fc461172d41f60668130a0f71cf45654d379a6e1f5a83cc83f16c635842af846108b235e40638810a0ef117c24e50758f8a2cfa839c1ad06e141c64608c5b17ad41be33f86a2a0db20fc4218815208e35e2832c1fb056d31d60778c74a0c703fc5c85061913209a2812d0251f8a1f143e48ab7169a418454e80cf20c6230462d8d70a0c70d341a783d7042e30745a350618f8a1f245a68ab720c22d4c5018a8107b2048453f8a4314020eb4831848f20ca2d1c10b8fbb117e23045ea8c8918b61a3c5de846108b20afc2b0906b81a203246bc8837172241a6417823d20cf01041355065983a1c6433f86bd0d460b845de506394062a042ae8b0b11a22d1c60e87190cfe33545de82e108de1a9a830c7c50f92)) (q (ReplayFast.packedGroup 6 0xc841e0879d004a019c8c390f30e3227dc39a86fd12523c0c3bd51cd8f92276a72bc00d00161b1472b893aa38b19944ef83c1230e278c22f800b001a47144fd84a9234a1b1450183d707b224ec3eb8937042e1c4c19d868f13ee275c4aa874705e7090c17951c58cca277c1e0918713c6117c005800d238a472c4a180cf18a3316434586fd0fae0f5c62851cb8b5e47261d087baa38b1dbc33286870d9d1996005800d078216ac35e86c90d861eec4f9893b002a085c8e2895f1d1e1bf43eb83d70cca0d2c4eb88bf048632248e3c32104d147161e0918713c62284461834f019e272c1cc89d723870c848e0c24304d146fe6158560a11f008c010908ea37b35dc4ef51a58d6e46944f951ad88fe3772506c3211419443e3f88a028e631f1450146e1842e0c846d088e5087919961a9806500c60cec1fb43c1878220144f3800d001617ac48f86e1221e25d42de8731004e00843328f9d09751cc68d68731236f0cec8d447318e6246263e18a028e63275c3f8873107f229148c4839f139546b630e8a030e6246a63e589daa21f279c1e085f913c62014005800d0bd6247c370910f13e646a43038e66a3531b844f383c10bf2278c402800b001a17ac48f910f13e6117c2af8923180611fc73386ad0c3a46a2887c79d004e0034033800b004a43cc35286bd0d7e1adc38c89df127600544fb847f0e6a3b8c303861d14061fc41fc83771aaa275a370c9e7078217e44f1800b001a17ac48f88050f3a019c01287bb0b8216f4331894313be1b844f990f30e322d563e389f68dc30034005845f1cce1874501873113b6443c199895107b245921e0c9e70f3e018c01380230042003400589ef16aa0f0437087bb0aea1f4c4f18a2912a2383c4e5919582a205340da81e28dc30f044f386e1140627bc8de919513de0034005801513c62d5473789750b86250c8d69196a32b278c5aa879d10061ee48ca86c3236d46f63708a032377002c00691b88783279c3708a03001600341e091b98bde46d63e1891e878327bc5aa879d004e0034005802513c60f0440187cf0f661ec400a86a713e645f44ef91b388be3fac73b517d804e008403390dd897e437426143c193de278c03380630c0a2d543ce800d001645f44a183c10f6a256c4f991ad236625441a29011072e085c49d51b386663bd44eb51ad801a002c19a833b12a22efc4eb43c193de278c5aa879f0f3a018c0138021001a019c00587b7232a27cc73389750d86005439e8ee308ea12ec292854b0a1e195c0458513129a3c0c2f3877902ea0f04754519580ce009434390f30d7a46544ef517d93c61e74032800d00ce002c012839922fa0e844eb895112761f044be91ad0f6e46cc4f9871921e546ce006800b042e24ac22f89750d86005439e8beca35b003400583a112761e743da85c312b6277c6df89f28dc3279c4f7800b001a2d543ce80630046008437091ad066a0cec4a889d71f0646cc8da89e3177e272c8c181490f6a170c4ad91b793be399c4f951b593ce46b419d89d7001600343fb89ef16aa1e7c8da8d50a367279c8d6833b13ae002c00686e11f061fdc4f78b550f7646cc8dac5b70b76277c4a1847f1a5603e449c881f06e20fe43f787331dc546ce19d89d7001a002c19a895100c6008c010806713c618145df8641236346044e551ad8fee46b43f7873313ce1b844f78b550f3e018c03391b10c8218146a885b71dca277a8d8c9e70dc21fdc8d687ef0a42276c0478763235f1f244fb51ad93ce002c00686e10fee27bc5aa806507f207148d6808f0c92108c4eb8a4522fa46244a151ad93b60034005863f23551b8639889db001a002c37091ab8f96247a398c7f70fe22e0418883f90e661e740328027001a019c0058025067610841dc89d7011e1f5c3ae87610e621a9435e86bf13be24ec23f8d5496ab1e7c006800b0c0e184c3048a03123e1fdc5c087f106221b8421083c72356023a370cb810fee1fc4188879f138e019403180670dc210940478b552357146c2f346e18fee1fc45c0831123561e7c2139193011606f43eb87690dc2179a8d5c7fd0f3e019c5f88d1d0fe21d7c3ae84d7011e06f42f351a98e661fb450151a78c0e1fc28d2c00d00161b14361893b11a2277a8d1cbc50432084406891a188c211645c6519f864224ea8cec6a713e5466e19a9196a3330cec8cbc7c513b5465681e8ee4a327018c006800b148a0d4c8bf910f128546460de8426a31f274c19a8936a31b018c033863b0c6218148c3c79f0b423542887c7f7148a276c4eb800d001628a43dd83d707f6461c3039189134a18c488789eea31303e41b888cd11063902887c1d90c0e003400585ab0952277c00a8e77221e10fa8c3c9d7148a28a44ed83fb07ae1fdc3dd879f001a002c5c087f10622461c21389ef011607048c489a50b56462e245859aa313076407c8d94a30f169c2de89e713be03e41b888cd11063ba28c2c1b70fe145fe3fb87bb004600840058bfd22fe16bc7c18147230706e40f1517d873e45f41fa83ed0be601842f5806f001600840118f8d13b60ccc3dd85af0f8a280c8bf8f830c8246060f18146a2ff2e043f88311084e07040db8146a2fb28a40308bbc8e3b0864346471b8e3a1c6c037517b873e45e60718362a2ef0f5c1b34c99993215fa66bccd7093d45d612180f908fe00f46d889351272) (q (ReplayFast.packedGroup 6 0xcec4a889db23760f647dd89e3139e44ac1ca89ca86f3003400591990016003433191cf13262e0c1bc899f104e008401284070f820dbc4be8243139e0a4418a843d07ae3dca1bcc23b06f2275c716c40706dd3856006800b078226443d3800d001638b450187331336264c5b887c5126e0cec4eb8e15232711d45c18c41001a002c3cf840706e21f8c07786070af2166c4d24e2d8e66198c006800b078226443cf89c5137e005c3af875d0eae023c4fb819f0f4e266c4c98b7117061abc35684751c5a1fc41fc83770382275c2cd8e6b04960dc44f380ff22dd38b6006800b23ad28a639186a68cd70d3c34485648cc70034005866b1346198c332d1b91405198e33291d91452464c011879f0016003433589a31aa20f044c8806300421d743f686070cc6190c4f7918313ce1ea471389931c5a272a8ecc00b001a1fbc3f8875f0eba1d5c04789f723af19043e3891ea3ab27cc353871123a71f044fb51d19dde0d2a8e7c00d00160f048d7c7a5132119ae2ae800d001619944a8866b07ae0f6449b87d70e2627dc8d787c11405471610b8d7ca37b07148de51af8fae1c4c032800d1c460ae48d7808f08421fc48dec1bf07a146be031806717ca3a8431f8604a327023c711842314893a8631a8be4945310842128a448cd70034005866512a20f044c8866b2256250a335c00d001619944a891931406018c0118021145219ac4d285a91d42051c8c2d183230a078a750c587021a31643f6466b9452003400583c11322018c01180210f52264c4cf8b831a26209c335814701de15f430387f107f20e041b889d68cd7072421f83f90cd61fc2514c00d00160f044c88063004600840a8814d036a03bc0f18a2913ce047c3d4838113261fc46898ea094533d6484783f91452275a8c9c00d00160f044c8912b1396464c8ccd1991341464e006800b078226440118021080e1ea44c9899f1706209c1b8843f1b2b03bc624c1c9028d28a6011802102a205340e480ef1b291996332919b1405256e2be89e68ccb256c51483d700c6008c0108665189218c44f791832326272c0a385872079464e006800b078226448c6c1d9230f329421f4c498cca256c19989d7001a002c3cf8021004a1fc43f687330ebe1d7412e808f038216542cd8475091612ac1498d551275199619a89db189219943f64c4993ce256c19989d700c6008c010800b1f0631244e5814d028e19ae335918298b31d7c3ae808e9893003400583c1132203e45c2495b8666275c19a89db07f2104450187ef0ccb1d5c8d743c18cca274c19983c114520cd48c9919714050f0633289d30666275c19a89db0782461c4f1879d001a002c1cf839d128624ec1fd8c490b56169c3da89df13de256c4f9845f18b200541908533204a407448788e898b30f0462485ab13be461c4f1879d0f6a256c4f9845f001a002c33289d3073a24ec1cf8943007a1ecc19989d7066a276c1fd8ed0989319944e9833313ae0cd44ed83fb001a002c1ce893b073e250c1e0918713c631243d88c5913f632cc35b89df13e600f422f8ed184860dbc46388cb197e32246888b710d1609b425086af0dfa0c542928ed098b319944e9800d00160e7449d8c490f620ccc4eb833513b60fec1e0824306de232c5b88cdd0d5e280c399918d0fd931263db88050782461c4f1879d12b627cc3db866513a60ccc4eb833513b60fec006800b073a24ec1cf8943100627bc006800b002a45f419089df204a14cc01e845f11ca233c25046658782199440188051892272c2d7903d0f6245f462c89dea07b018c0118021202705440a6810d03c531661e0918713c6002c0068665100a27bc40180150a66123c62489cb0b5e1fdc50185770f3a27144df895b0f7a27cc1d083991276275c190840718b203246bb895512be32fc5c18827130a0dc4221877f03461d0c8224c59842e404c8de4c498cca0f048c389e30f3a312462c85ab0f5e277c4ad845f13e53166005800d0cca20144018c5912ea45f41e0918713c6033c005800d0cca1fdc4018015100a0d1c35e86c913e624ec10b8321069e012c45f893719120cec134824313ad3166624800b001a199440289ef0782461c4f181d9019e1fdc5018803002a1e74033802508be14cc4f98c5921e6263437e903d0ef141c610b9071069d3f060328021004a0a4c14b8301065931261e0918713c6002c0068665100a27bc06781d910060054624877d13bd31663cf8cb71c6a04ac63a865e9893003400585ab22fa1af436489f31276085c6244665878219943db85a713de002c00685af1286461c4f1879d12b627cc2d580cf13be117c0ec8c591f371df400a4c598cca1ee41e0918713c61e744ad89f30f6e16ac005800d0b5e250c06789df08be31648de89cf072e275c2d389ef0952280c203903307ae1f5c37e8f9a8efb14cc6664665a39e003400591c513e61afc49d86b7002a0c841e085770f3a0094033918721e61c644fb87350dfa19944ef89e3138a26fc06780c9139616bc7ea89d704861abc4b58ba7103e261c1b9836f0efa06ac08284030a523f028e7c00d001647144f986bf12761adc00a832107821e740128067230e43cc38c89f70e6a1bf433289df13c6473c8a089a10676276c1ec834d117e15947818b710efa124435651418642090c8a086aea39f003400591c513e61afc49d86b7002a) (ReplayFast.packedGroup 6 0x473c4ce8e351c2a278c8ee8993170647941b880ef06de26546628c4d0cde0de400a879d138a26fc01380230042005c01286610cae07240d381d903ae272c0a391e91e820c8421c89cf073625441a581eb20da1434308915b020a1bf48f3885aa3d3003400591cf13262e0c4cd8f0306f200543ce89c5137e009c00b80250efe1e047a8850d0dfa2d8c8f3c6a7172a1c244f951dda3ca003400591cf133e209c1bc8015063e477421e4e158f3e00340058d510bde247c330865703b2182470a51e5948a003400591cf06f200541fc840714061fc43fa87fb0e6627bc8ef8407140629141fc87f10ff627bc006800b06f200541e089910f3e14cc4ba91e5134635442f7859f0b72247c4f38ecb128547962038a03148a0fe43f88403138a26fc202800d00160de400a87fb13de0fec49b833512a21fd439983c11322473c4cd8f03132a33143ce8027002e00948f0877b0dfa1a9c4f9870b1f5e03446b051e1801a002c1bc8015138a26fc00b831f0866409c7d751df933a38d44cd8f030efe10dc3304e218a5641e2522c00d00160f044c8860706f200548e789931882291450187c112fa388438c89f30dfa267471a8b8313363c0c4ca8c4d197e27144df8017080e2eec3e287c306e20dbc3f1868d126e247c3a181eb066a17ac2f789ef12a2278c32d8219034641e2710c00d0016181c8e789931882291450187c112fa1e7471086f3080e1ccc3f14a45801a002c1bc80150f3a01940138025148a1bf435389f30dfe25f48878e210de61be43b191db877e0ada710c0671c41443e3ce80670fae1f943798e218a323882522c00d00160de400a89c5137e005c8e7899b1326267c7818b83104e476c1fc8371148a2eec3bd8781088610f428181a3030a477441f90eb10f6477c0ed4a4580420094006800b239e264c5c183f906de08ec18a8379002a0c844e7828d063e3d041b881c5133a38d4303836b23be272c1cd8a45083e023c31a89ef0cb6195c0eb910ea3bf181c006800b0782264407c8e27134a18c44f751dba3b6003400591cf133a38d44c98d131706266c5b88f030c0e0de400a87ef0e661dec3bc8f4123be27bc87f91e0a3c7072432d51e1801a002c8e7899317063d041bc8015063e443a8efc7330c0e19bc4e289bf002e18c44f3857d0af60404735916ea3b7473c4ce8e350c0e1fec4f790ff001a002c1bc8015239e266c781899317062eec3fd89ef00c6460c4cf88271a2626544698cc5189a181c33789c5137e005c8ed831f1bd61e0429591dd087a11141fd8937066a477c20281d912a2247c5b18843069a0d2c437885101aa08340ae88150baa11242af51df801600344ba80590c0e0dac33789c5137e008c01080170c8218ec4f3811f1c8215f42bd89cb020205245b188430b72214447c89e30ac2157c0698447069620541078464a3bb003400583db07c6463a8edc00d00160de400a91cf13363c0c4c98b8317761fec4f7899d1c6a181c32b910f801a002c8e7899d1c6a181c1bc8015137e005c8758c6383a2196a5ddc31b1ea21dea337c00d00160f044c88bbb13de0de400a87ad133a38d44ca8cc50cde268419989510676276c3cf83d922720d344e580c9134635442dc85ef0b46277c48f8e1913cd2eee006800b07822644631910f13c6002c006866f13420ccc5dd8950a21f002c006866f13420cec4ed85e923551c5e29986608cdf1e7c006800b0cde03fc07889a513961c5c4d185a31aa11c5e006800b0782264433780a51ac119be38b89ef0cde443c8e751d9848624ea887c00d0016264c5c1837107f2344c4ca8c4d0e2e27bc2fc89e3221e280c2088937066a2f144a8510f8fe23d64303895a8e2f0034005879f0e2e473c4c98b831a260dc41fc91db12ea47644d18d510b3e279c2be86070c26443a8ecc00d00160f044c891cf13262e0c8ec8370a3b700340058379002a14cc1fc91cf133a38d432b86070fe21f7c501466f8cde1fec50147178e2e473c4c98b8306e2278c006800b078226448ecd04913a60cd41fd89da8e2f003400583c11322473c4c98b8306e2267465b8d130f3e354433989ef0bde247c1fd8937066a25448ec8609134a168c4a181d90e2d4766006800b1c4e15f470ac9cb0b462692337ce1513de101c33791d906e119be3cf80230042003400580ef01fe03c44d289cb0b5216543378148a3b3207c4cf91cea3af26944e591998b5216528c9cb95035a2d8a70ac7d906f20f04329880a86f3464c4f1800d00160f044c883790f5226546628c4d0f3a27144df8027002e00943e786a713e6466449b833512a22f146b0855f01a2118422c8e15102a20dc8eac21923770f8c1a54e15801600341e089910f5238545019199126e0cec4eb840713262e0c8cdc24906dd466670a8730a32700340058e150cc93dce4d08401067624da70ac7f906f1198e15986f486f3473c4c98e1506f2280c3f68607001a002c1e089910f3e018c03386630c6218ec4f786051c4e35442d189ca8cc7198c70a837914061fbc1bb89d707f22e0c1b783711a261fb430389c5137e005c4f380ff020215ec125824922dd0de63ce8027004a475433191cf13262e0c4cd8d11132a331465f83791ee6275c203836f2336275c70a866307820e948dd82890d8e278c4ef845f0d161bf43ca852509321aac8c94f73801a002c1e089910666)))) (q (q (ReplayFast.packedGroup 6 0xfec901c3cf126d48062ae9114a3ff008c010800b029a05448fdc1b5023d40b63158cc10b36169423a907713bd1df6005800d0efa26448c7902d0bf227ba8ccc515011d40b6006800b0efa26444eb834702420e9c010802503b21ea44c9899f1706209c8cc836f088608ec18a902ca333002c006877d1322275c3d4899d1c6a07641fc84071406389c33086072332268c2f7891f0c1226942a78d510fe2167c3fc89df0a6600528ccc00d00161df46b289909c7b18247204c518c2242523becc5113de04844e38063001a019c0058e3d134a47dc4f191ff0efa280c3fb905d126e18142aa863b0fda1fc42108bf30232166a3bec00b001a38f44d2877d0b56277c8ff8c5113de47dc4f180cf03b2275c8fd903301ea03c41eb83e307ca480c3eb9201233227ea900c53324021982901c00d0016200c3d787b3002a3f0449d83211a6a110c65b88e88efb275c62889ef0016003471e89a523ee278c8ff877d20660f941f187f71406200c00a80cf03b247ec07780f501e2480432d86070c1a16542aa891ea403275c4e289bf002e252c4a38953185622f44648c41104e0d3c1b78529088607ac18d906c8efb002c0068e3d134a31444f791f713c6033c0ec8121068e47cc3dd87b713e60e8c36286c9002a277c22f877ca3ff275c1a98063001a002c1fc83fb080e24dc50187f70fde1fc431d86430c8a47f67d6808f06160f528fdcc5113de002c0068e3d134a47dc4f180cf03b2275c1a9806300ce04ac4318861198a2e0c1a6837107ae0f641fc8407126e280c1e787f70fe2176c30251f78b42443271ecc5113de07644eb800d001603e48fb89a30bde247c3048e3ca3f3252c32d51f793ae03e471951f590c645ae6268d7098a344547248c5113ce445406789d701f245ac2b051f38f761edc35f83a2a3e31b0c8db4c518b4e04841a38805222a1eec3db80cf07461afc36489f313be117c62851e58bd646d28f0c0cf20e147760968dcf06e53d1e23f8f46a3af0dcc5c189468e9b1d3441f51d3860e0ae28e7cc650afd46de01380210a8a1694261519d804e009435d86a8a3331c4c8e948d79036235a8c7cd6513c546065f0857c970b03bc5c2510f88ee2d9a886c54f1aa140b614691d89c2b11242634743890a1ab2337c1010af90f065c1837286f3166c2cf848a86ef090c6484353801a002c1bc80150f3a009c012866f13de473c4cd8f0306ee0f044e7835313e61a9435386c10dfa37b44ef4353801a002c33789ef239e2654662835313420cec4ed833312a236241ec8377133e209c4cd8f0306f200543cf89bf002e08643a1831b1c2a1de429989751e9a10fc1ff91e121d6268c1f08d510b72272a7a6c9c5137e005c0eb81d11f5d3856006800b06a6268419989510cde27bc8e78995198a0cec4ed8d8904321d0c1bc8015133a38d462686890eee38542af89e28e870034005835313420ccc4a8833b13b60f641bb866f13de473c4cf882713363c0c1bc8015138a26fc00b84450efe10f40eb910c87830ddc8e7899b1e062654662800d00160d4c4d0833312a20cec4ed8379002a1e74013802506423eec3bd8f4d13e50dde006800b06a6268419d89db0e62003400583c1132219bc4f791cf132a33141a989a10676276c19989511b120f64032806307ee1ccc4cf8827133a38d41bc80150f3a26fc0138017004a40b44e583770fea1fbc30387cf21fe195c32d86a7221e07444f989f704321cec8754377801600341a989a106ee1d0a816c9b11c4e0fe4674c6070fe929161ff902c92b703bc087895a8e8719bc005800d06a626840318023004210941c091808cdf002c0068353134217ac8db891e8a531d0c67443b98e8618843f14353a39e47944cf8827132a31348c789ef0bf2278c1dc91eb06a50616221818508790ee6006800b06f200548e7899b1e0614a48c789ef0bf2278c4ca8cbf0f3a009c01283b90ef219bc4f986a70e321cd44fb466f9bae0ee6006800b06f200543ce8027004a1bf4384919c86a700340058379002a0f044c891cf13363c0c4c98b830a5234e452291e506e2463c4f791d723ba0dbc11d836b138a26fc0108017004a206c6bc885f107e466418a8321139e0a348f8915b0dfa19bc50187fb0fe21f5c1dc8353068919be52289ef23e2003400583c11322473c4c98b8323ca0dc48eb85f913c6310433787e30f8a188449b8105066a35944a851f1801a002c1bc80150e661d0c50191ef8ff61fb28ccc529231e27bc8f2800d0016473c4cf882713363c0c1bc80150efe1e0421e87430dfa0f5c50187fb0fad34e618d8f510efd14a68e78993170647941b7824b148a003400591cf13262e0c8f28371231e27bc8eb85f913c64774077899d196e26546268379002a1e7c4e289bf002e34e44d28595233216944a189df0a5e14a45b18b9503a6033409884970ac934e652291cf13262e0c8f28371231e27bc8eb85f913c647744cf88271a26265462689c5137e005c8f591ed1af220fc2808d38a3db13842af51eba3ce10fc0c18560a3cf061c2b051998f3e46628ebc0ef0f3e0034005810101ea475a8c7d1dd001a002c8e78993170647941b880ef06de29141bc80150f3e26fc00b91e70a6625d4125918f21d6040407a89a5139647a62d68594a31f4794006800b239e267c41381d7087e0f741f2918ea3cf003400583c11322) (ReplayFast.packedGroup 6 0x272c334921913c600340058c3d0b5e26443d48995198a409c4cf882713262e0c626819f0aee341c1fc81b706e20dbc8248b8507c64852683c66913ae0d4c1e783d71a72101c50186451a0e1fc269cc77d1396275c006800b187a16bc4c887a9133e209c4c98b83207a0dc40e48b849a0f1df44e581370cd2043490c89e313ae00340058c3d0b5e26444f787a9132a3314813899f104e264c5c1899b16e23c0c2d689df033e19143fa87f9038e1ccc00a81c90a6640f42228e6b1a72482261ec77d139604dc334810d00c6008c0108149230606dc2cc84751a0e280c3f887f50e6630f4855c00d00161fdc8d7503d93ae0d4c006800b087e36641eb92029a0f1df44e581370cd20434005800d00c600840118149230647f42ca4b558b4642aa334c77d1396003400586692432268a334c9d70cd2280c203813700c6078c3be89cb06a6008c010800d00161f0c3e0891f12fa15545aa85af19fe40f40a489f3074203bc49d8371042e231c5ee8cbf0e7a2ffc4fd8975100632ca5aac9d70cd2280c203813713de018c0f185770efa00340058991209235843d480d1132a264c4ce899f189a2e0c71a882706e20dbc5c283e3242e10e432d8619242919a61a9877d139604dc03181e30cd2341c3d0800b001a19a431d891f0c86023c0318fad06a62d543e5893724261a12908c2b307a92d56005800d0cd218ec5aa891e9a0f008c01085830b1605225aac67f16a919a63be89cb243204dc03181e3138e019c90883d70cd2341c4ff85af0fee2e043f88bf31ed61812683c3e507c61df44e5921913c615dc09b89ef13ae008c010800d0016485c3d4843913262e0c1b8836f01de05242d6921b123e1554683521da22600fa90dc7a9133a38d44ca8c4d2092196c30792149a0f03bc3d4899317063d044ce8e3513362dc44e289bf001a005c005859b08ea122c27d8be504921ab48258015035a341a90cc5a32219485e2bb813713de1df44eb87a9132a264c4cf8c4d1706209c1b8836f088607448249215938a26fc00b810510b62e5482382491021484609b806303c6467c1fc8669241f1f4c3f852098f4e267471a899b16e227144df8017086e0c7c7d7904b0cbe46d628486aca33f04dc3be89cb13ae008c010800d0016467c1b880ef029216bc4c887a9133e209c5c2519f801a002c464881f11ca267c21e91af001a002c2d784a9207a00541d0919e970b04dc4f789d7087e074421e85770efa272c1a380230042003400580ef0292051c2d785ad0b460e944c889df13c6097c3d49049132a264c0828cc51706216c1a5836f110e0b140f58c69043919a64eb835300ca003400583f907f624dc1e692090fe904de005800d0cd2269409b8a03170a18ac8da4b8593ae04dc50184070efa272c005800d0cd226942d48b85100a201c4c880150f4e266c4c98b7117060dc407791fd1e16164a5c2c9d7026e280c203877d1396002c0068669134a16a45c280ef06e2232c40f8b71133e483c2c88475235e003400587bb0742377449d520f826e280c005800d0cd226948fec5552369466618386f4970b04dc501877d1396002c0068669134a16a466091b48cdb0c4421741378efa272c005800d0cd226942d489d70c621fec3f687f123fa0c443368991170a483c09b810d233219f2907c5a9138e008c01081490b3207745f94b8593ae1df44e5800b001a19a44d285a9004600845c2814c8cdb00340058bfd0742484449d46698efa272c4eb800d001615dc33685c123fe0e8449d920f14061ffc8fe92110efa272c336800b0aee170401180211f0619a40a451fd93ae0d4c031800d00160fe41fd87f10fde24dc31a86370c5a47f2909c2b3083e0f52908c7ff0fda1ccc5ee520f801a002c8f2520b8292047c7c181c10fe119b64eb800d001626443d589931706368c33690af880619d6125836e8cdb003400589910efa272c33685bf0f56264c689899b1a22277c1a389c5137e008c01090af105a2d8c23d857b0afe1404077849f007e097c1d28675028d48064e289bf002e42261099088a15f275c90089e3001a002c4c8877d139619b42df87ab132a331481389931a26266c68889df138a26fc00b90af105620bc41f847b0af615fc28080ff0932116c228883710220f8c106834aa04f0f9481350af8f56265462689c5002e42bc1f1920aa41b20043f650af8f5626544cd8cc51a220d341a580c9138a26fc00b920d10220824106803f215d4836228855ea4172e5422d855ea267188489950af972a47b4857520783920522336c00d0016264490089e313ae15dc3be89cb138a26fc0118021002e002c3d489951326267c6268cc51706344c413866d029203bc08f920522760dcc2bf819f07ae0d341a580c903d645ba336c9d7001a002c0e48d990cda24da6ccc3fb1b3119b63be89cb03ba07244eb835300ca018c006800b240e0f5c21f83f9080e280c3fd85eb02ee0f5433687f324130c2c0478761057119b601380210c0e19b42bd8475097611fc4ef52078efa272c0ee81c92402278c4eb835300c6002c905843f06e20dbc8f5844307c603fc0808f41241a48241a98063001610bc184920707a548361a989c5137e018c00b800b0bd605dc1e7841f011e13ec124906ca4170d4c031800b07f248261e792078bd605da902c9d70aee0d4c006800b01de047c0dd83710382)) (q (ReplayFast.packedGroup 6 0x341c12287b311d7341c47589de848b277c4eb847b1406101c33481370489341e33489e7026e27bc23d8a030c26275c203877d1396003400585c3182326443d4899318822e0c68987e306de1aac2bd48eb93ae11ec50184070cd204dc3be89cb00ce123c2a388eb139e0e84122c2450b8923ae4eb847b1406101c33489e7068e0034005825f074a1ed43cb801508fe090c39e88ea88f719a44f3813713de1df44e58023004200340058c11126e11ec69c8e431196233478188831a0e3e0c210811f0292051c2e183a10f66277c49d91a5233e1fb28d2c00d00161ccc62c80151feb0c848724d0788f61df44e585bb1a0d3e0e8d2813708f634e43be89cb004600847c181491fea051a7c1ce43103e267c00586691f0642ac3f84ff58f663fd43f851a59c8623344418137001611ec69c866913ce1df44e580230042047c0a481470b861ecc4ef87f1233f181c6954e43826e002c006847b1a72008c3be89cb0042390c0a381490b860e8449d89df0f66275c33489e7217646161fc8bd2a1773d243f74ff580c6019c32086049c8711ec0058669023e3e0c0e08ba09a73018c3fb918488f7002c006866913ce04dc4f7877d1396008c01089910f52267471a847b1a72268c7218149039247fc32d4e4388f6002c00689910cd2279c3d489931706267c4138c3d07f23e0c90792049a73002c0068c1113221ea44c98b83133e209c23d8c3d1fea34e433489e70016003409b89ef1322275c3d489931706267c413847b187a267471a877d1396008c01080ef06da052472191e2987b275c09b877d1396018c011802106e203bc61e81489feb275c3be89cb004600842018f412276110c077920690f30f8c7fa447b93ae003400589910f52264c5c190af13ae19a44f3813713de003400589910f522654662847b13c6409c4c98b831b46267c413887906e20dbc07f8ee704921ea44c98d13138a26fc00b904b0c2245bc2bd4ee787c60d2c736c2c5087921e6334847b13ae279c006800b13221ea44ca8cc513c6409c4c98b831b46344c4cd8b71182227144df801707f234e407f836d1c8615ec8b7848516c6207443788ed02ba21e473687ee90f3003400589910f5226544c98d130af6120c242899b16e2234c62687d9001a002c3fc80150d5e1cd443c85d52176157a721c7a913362dc46cac5790d6534e64eb866913ce04dc4f787a9132a331481389931706368c4cf8d13189a27144df801706e615f42bf8609214a1844437816118a2157c2238b6a98a3032441e447b93ae19a44f3813713de003400589910f52264c5c18da31a261df44e585b913be0914201847b18a203fc7734c518f52267c413899d1c6a266c6888995198a27144df8c51105a34e45b14c518aba27144df8851233e31447218d94a33f075c21a80d506993656428855d138a003400b800b0b0203541a683e3172a17bc296891f0c12197a2c0c05507ca111438b832288f7275c005800d048a100c33489e7026e27bc4c887a913262e0c6d1899d1c6a344c3be89cb068e27144df80230042097c1d2919f214a2d8c23d8c511b2a16028cfc34704be0e94005800d048a0fe42ae866913ce04dc4f789910f52267471a8851234a467c87f91ff8c1247f62f7891ea34b002c00689d713221ea44c98b831b8d467e4eb866913ce04dc3d48995198a002c0068c11126e1df44e5835300c6008c01080ef01fe051c06a81e303660d348bfc3d7079d09164eb813713de003400589910f52267c413899317061df44e5834700c6008c010837101de11dc122825f074a051c61ec1c903c606dc418c1b3207911de1f281d7230d091633489e713ae04dc4f787a913262e0c1b880ff06de15746d1899d1c6a344c4e289bf001a005c005883107c617bc48f86091ffa15ec5ca883708f611dc5b18245102920c633489e713ae04dc4f787a913262e0c1b880ff1b46267c413899b1a222654662877d138a26fc1a68831087930464eb866913ce04dc4f7877d139627144df800d00160fec1ec8c11134630f42dd85b91322277c3d49187132a266c4c9899f03ae07446628d111706209c1a5834d06de0dc421e80a504c220c67a080d5109e215441f88311a7300fc8544c3d801600346838c3d1321341e33481370efa272c03180230042002c3fb918524153046006800b0efa272c3348c1123fe30f44ff83a112760f644eb87f70f6e46947e58014987b0d1c0328063075a0fdc1ec89d707f619a44f3877d1396008c01087a9230e264c0e48b83240a0522608c063075a0f643be89cb001a002c60887a913fe170c4ef8c3d118e3134662902706960d34064917f074224ec2af845b08a2480261ec77d139630443d489ff13ae0fec1d68063001a002c1b7917f07424762608c9d707f619a44f3877d139626544cd8993189a33146888b831b460dbc60885c313be275c1ec834b03d60d340649027026e27bc33489e700c60eb43be89cb138a26fc0068017001645fc1d0893b07be08fc13190a920d930464eb83d9132a33141a5866913ce0fec4c98b8306de07ac6d19027133e209c689813713de27144df800d002e002c4c8843d058a3d048258b858c223042334c77d1396275c006800b187a16bc4c887a9133e209c33489db07f60f643e28d99140607248cf46698efa272c09b86692432018c0338b8502e218125c2c9d70efa) (q (ReplayFast.packedGroup 6 0x27dc39a877a847f002c0068353004600943d48995133633145b8880d07ae0d9c4a883e307b2445c4fb823f002a1cd4357823b001600344fb89370d0e343460881eb069e04dc1a9800d00161f043e38b889823097c09b836b182222441264d0d93ee04dc1a98065001a0ba415c87c1229a280a608c23b0016003449b825f026e0d4c443821d0f821f1c1a78b899406247c20e85ef070a278c1ca80cf128522ce17b88b293af07ac1a549c797120932459c2ed087920363d4899b16e208fc88b89f7001a002c00a813706a61f243e087c7126e280c48f841d048a17bc4a889e32256272c1ca83871f82043c36089e71efe277a334c67f1b3d08fe391919c826f0d4c4e38023004a04dc4e98d0d13f608fc4f983670cd2273c406919c8cd3002c0068c1113ae19a48588990847f002c006823f12ea30444eb866913221ea44cf8827207a10f418a8d0d13f622cc11d91d9004200943638290847f0034005866913221ea44ca8cbf215244cc6f2823ea26700340058669132240f48548c110f52267c413843d132a32fc162868ca15330444eb800d001619a44c887a9133e209c81e843d059210fc4c98b831336344409b89d306a6008c01288b3047e117427184a104ca273c1b2839b1286049c1b8423f801a002c3348991207a22cc60887a9133e209c21f843d13363444899823f134522ce4eb800d001619a44c887a913262e0c608836e847f271400b9177172a22cc1a98023004a04dc4e983651a1a19a411f82ed0646097c1d485b5215207444f75177847e075c0e989ef0b6a272a854c3530046009409b89d306ca343433489c5137e005c6bc8b95107e21f4459832304be09941d481212432076c85489e6a2670034005866918d22642887cc4d17ad40f609b8f8393a60d4c011802522ed390e33085010a6d34e60528b8c9a1b08fc006800b0cd226443d68d0d13de275c09b89d31822264c5c1837106a6008c012836506ce0f5c4cf8827087a0c844e7839b128603e44d2859d13c610fc091800d001619a46b089909a1b00340058669132230444eb813713a6008c01080250f52264c4cf8b83104e34341eb843d087e0c5419081c903b2273c4e5839b028e0a34077823b06e9343609b89d306a6008c01283669823003400589d7026e30444e94d078cc230f63bb84448cd304dc4e989d7001a002c3348c1187f6091449b4669801a002c6088015026e274c1a98023004a0d941cf894306ce0f5c11f8669134a169c2d589ef13be23a60ec8533087e3b344744c119822280c09b89d306a6008c012836707da465a608c23f06a6008c012813713a60d943d989d700ca00340058c1107f20fec49b87ef1c461fc462c8757057206fc1ea4c118016003433484a9134919a6005800d026e274c1a98023004a0d941cf8943073a24ec11f89d70cd227bc2de917513bd19a6005800d13ae04dc4e98353004600941b2839d1276090c1cf894301f20dd446488e506ce11ee1eb89b0848b0d4c01180251be108fe09b89d313ae0d4c011800d0016009411f83fb1be224da11fc13713a60d4c011800d0016009411f88c71196232440f8c4d16e223944cf87a713fe0d941b3839d073e0f5c49d8943087e10f418b8321063a07340ec81d313f627bc12288090cd227cc359877d08f6268a3bec9c5137e005c35986af0a162d8c7df8b948cd31adc3db447b801600348fb89e708fe1edc3618974847f0034005847b11ca32ac8d789d706de04dc11f89d288f7275c1b880ef026e274c1a9802300420034005802506ce0f5c21f81c90292250c07c81d9134a27bc1f689db001a002c66091aa848b04dc4e989d7047f0d4c011800d001600941b2839d23b104de122877d1396008401189d70cd2279c23d8a03080e08fc1b880ef0292072409b89ef0c2630f4418d09911d108fe122823f0cd2279c09b89ef08f6280c30989d7080e1df44e580630046008446688c9110623942be80ef10620522122c66913ce04dc4f7847b1406184c4eb84070efa272c4e289bf0046008400b824518221ea44ff85bb0b86278c4ef8d07118e23344648c4d198a220c71a88e5136a47ac2be91331ffa3b9c3f180ef02022e540a38b6303923432683c9d7026e1df44e5824508f6280c11f840700c6008c010837101de051c0e481e30366341c4dd88272079341e09b8063048a008c3be89cb0042275c33489e708f6280c203837101de051c0f181b3039203fc1b78da313de30443d489ff0b86277c11f861306a627144df800d002e002c3e287e3126e3d441e7903d07ae239445e8d17069644cc2bd81eb221d304611f89d708f6280c20381370efa272c03180230042264c4cf8b83104e0dc407781471063072441881e2848b30446838244982319a44f3813713de11ec501861313ae101c3be89cb001a002c2e183a113be24ec5e988cd11d7220c695423f9a7206dc3be89cb0042008c0e08147011204dc33489e713ae11ec501840713de184c032800d001608fc19583a1182108fe69c81b70efa272c0108023038205240a3819f011604dc33489e713ae11ec501840713de184c4e289bf001a005c0058d0713be09142dd83a10f66278c49d88eb0e661f8c4da89b9117a232468b8e3510f2409c1b791331ffa08fc5cb4d39826e19a423d877d1396018c01180210016078c08f842f0cda05240a3808d0606) (ReplayFast.packedGroup 6 0x267c413899b16e204dc0328023004200941fc9117051a08ec1c18cdd140610744ed83d9225610fc4e581c91e65218611f89f30cca278c09b8353001a002c7c6895110c227bc40287bb0f7217042de85a71286277c4f380cf08be158c491892918062f5472b801508fe451c6708a0290c31994329886114063e6c4e5908f2412170c4f389df13c63e3411f89f300ca018c3fb920b07ee1f5c37e8bdaa4171fdc09b90bb883a42ea7cdc8611406194c006800b1f1a254409b866513c60d4c0908c11070e1fdc7cd87bb0fe2161c2e34f9b8f7616ac7c387f0982304dc1fc841d20ba276a430c00d00163e344a881370cca278c1a98c110f761ee4905894310c20e1c1c48f9b12ea1b246e14f9b8016003411f89f303b2033c22f920f1a6a273c3628f9aa41f033c4318c4d1ba921860ec80cf047e27cc006800b01de04ac4318861189a344c74f89a50b5637544ef520b98221eec11f89f30cca278c84785c313ce277c8fcc6131ccd3046005800d0ca63e344a8823f13e619944f180230042200c60889e723f2272c90485c302721ebc4ef81471f8203bc49d8e9f126232fc6bb520980c6008c0109194a3f330444f386130cca278c006800b1f1a383c4a851af87c6405618d90ea982300340058803002a3e344a881370cca278c1a9908f1286033c0ec8c11129636045d3812b01de0e2411d8cdc9823002c006908f1286076433289e31f1a25440678803002a009c010800d0016196c33086070c1a1494299891f12ea15542d584bb0b2a11d4077812b202a3382332c00d00161994005800d182246bc4a191f713ce47644f781d90fee17bc3dd891f0b6e18244ef91f9240b345c69551d98b661ffc3dd4c118bf2002c00689911822250c4f791d9001a002c7c68951026e0d4c9018386a3b327bc005800d1822250c7c6895123b2480e1fc8137001a002c2f7891f0f5a389c4cf860d104e280c6cd9201883a24da8ecc00b001a30444f791d9134a153c4a181d90f4a267471a85ef1aa2247c2cf858713be196c33091ff8c1a14cc50189fb23c71fe43f851d981de003400587a91326344c8fe91cd8c1215f209cc13706a6018c09c81e3036e0e1a608c55d00c6008c0108c1102a205340da911503c530463d289931a26008c01085b50b72168c4ef89e708fe2fdc11d8c11026e018c09c81e3036e0e2a8d7c13700c6008c0108fd70b7605440a681b50cee078a847c1370b5e423a6efc13706a60e1c1c280ef021e08ec6ef51a5801a2dfa8cfc4d30eb21bca7c6c3531f19312609b8353070d110609b802300420fe41c18c49088146761b289d2a32f1d8431f87f4a2fb0c843d38ca90879445e181832c9e9b1fd43c387f09b3f043c2d48cc0971310743fa4a298846109404749f783c219f211fc027004a08fc4ff89f713f61c8c6d349f78016003488b89f7004e00943b7873514521aa437e8d9f1f822e226cfc025004e28a435486fd222e27dc005800d047e27fc39a8137072e2e2649d83211b3e1dea514c23f13fe2e241fc911713ee002c00687351452254409b86bf0d7a24ec4ef8f4d07321ec44a183211b3e1dec3bf86fd0a6627bc88a87d7019e0f5c2b09177887a44ce413892c9e9b003411f89ff17121afc6e186bd13be002c49d911713ee1cd409b8353071207047a689ef0a660c846cf877e9e9b20143dd85a70b82046a6cfc00d001608fc4ff8a2912a22e241fc8137131e209c86f8937083a367a6e1c30d04ad2e263b7911713ee08fc4ff8137004e009439a8b890d521a9437e879b1e9a370c1cb8fc09b8708ec005800d0e6a24ec12b8321061e1dec4c38ba71b862df45014f4d8ede00340058a2912a204dc1a98385071a0e641cb80ef128624ec190877b130e36047a687b71aa220144f1917d019e38727a6c00d00163d3401e89750b7a16dc4f789e3207b0764067812a9e9b04b409780cf03b23c0688a89ee9713445c4fb800b001a1dbc11f89ff1452254409b835300ce1afc35e893b13be2e2412b8385071a1ed41cc8943007a3d3404581c3022e06d42a48f0113ce27bc23f853319ae3ac27a6c00b001a250c0778f4d02352e26006800b145225444ef813706a602245c48385071a0e640778943023600f47a6d1f713c6033c0968bb710c52e26006800b064204dc11d830f1e9a2e241cc8943007a09b444b8c031b861fbc5014b89826e0d4c5c483869e9b1cd440287f713de280c2998dc312c21dfa5c4c0ef0f762e246efc9e708fe32625c4c00d001628a44a8813720aa47dc2d3894313c627bc01e80cf03b209b469a8cb7113d2dfe1878256945304dc1a98023004a0e4c1b2480d84760e3211fc00d001608fc49d87a3026e0d4c013802300420094514801506421e9c4cd899f1e062dc4413880d0dfa1a9c354867f0da627dc24787350e021c0c3bf86ad0d5e149427f84750476090425d8b7f07ae0d9c4a88ddf070a0e3409f83aa96ff27144df8445087a3d340d28b7e901b0034005823f127628a400a83210f4e266c88b8f03101928a60138025145208fc33f89f7026e2e24501903d0ff204dc1a9800d0fde1fc462c875f038642a612b838ca07b10748e64e5f826e0d4c1c2838d021e0eaa6efc99f104e2654662813707f21f04501841d13b60f646ef8d889b3f280c5c4c00d00161f045c44d0d9ae2250a608ce5f0afd2e2688b897c901b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf44fd91f112e920360328a030e6221842aa8137001a002c49d8067004e0084406873d13f609144a88d2513fe0e648fb894313c6076406789db10c625248478d3512ea16ac2ca8f5722e5349611f89f3001a002c49d8731048a254410b80670f461e948e283ab132a266c90c8cbf198a32244f18c5f8d1e35dc62cc4e51cad203639882450e62218462c86391bbe018c3299183047e27cc006800b1276019c09b80230042254440682170732043c90c81491322278c2d687a513be265465f8bfe98b31cc44308555026e08fc4f9800d001624ec0338c591bbe0df42cd847509121ab44ef8b7113361eb44ff8393073247dc4a8894323c2278a62cc731026e0034033835318b2023412b838d021e317a62cc73110c2019c62c8c5f848a203262cc555026e043c85a90b30b352036006800b12a204dc49d835312860eac8fb89e3019e276c4318963211e203435749db847e27cc047c21718bd01964308731026e0034005835300ca107431d8d250fe21fd48d2838d021e250c3fd89ef13b631641eb914d0616023c8cb82b893b7239465590aa8e63276c3e28a0313b63c94006800b00ce04dc49d88610e62274c1c989910722250c11f89f30f4a267c4138ef313c6266c5b88d110aaa18ec7938c5913de16944ef803d205a0df433987f098b30034005893b03b236d421f832107f227ec6928c590fe91cc64ed823f13e63eec66289950f5a27fc005800d1e4a47dc4f188d112ea16ac03388bf16e21cc4793c555026e18ec2c8859508ea0df479386ac9e4b0f647c14861801a002c48f886123513c2e25d84bf0a8a1b32779c9db06a6008c012910d06ce16744f787d31c4e07647798607087e280c72fc3f90fe12186005800d123e04dc430841d2311218600580631a4a05dc0068067026e09144a88e5f1182331462d89950f5a27fc1cc91f710c2250a72fc00d001624ec033823f13e604dc1a98347042e397c1cc91f71286278c067917f06a1397e1a9800d1cbe3c9412b4d25826e0d4c0068089022e42a2632c117071931261748256945303dc079916e939f1bf48e8495b861e1fba33cc67904ad25662cf910c90c335c44f14679861e4662332cc5b0abd110629283150f2504e6229868e80cf0d4c011802500ce277c220919c80cf003400588611322312409c8fc112761eb44cd8f03133e209c4c98d130cca280c4ac89e712b600340058015064208fc4f980270042019c25e84bf0a4a1e047f886fd0dfe1ccc4be89cf1452152c33c87ee939f04dc032800d011a144c28787f50dee107415b4959801a002c00a8321004e008403389cf097a12fc29285a50b5a3fc44f7854b12861ccc812851312b1273e09b835308ea1224514838504762fda332c00d001621844c88c49027200547e0893b0f5a266c7818b711e16009c01084bd0a4a1cf47f8435f8a4a12f209cc13913b600340058f8d12a20f644308991047e27cc33289e3026e0d4c220897506be31943d28387070a26546628fbb069a273c06782531f36272a632c9db001a002c7c6895107b231244308991047e27cc010802507f21ea480c899f139e209c14b8315087928a6514813686bf3124006800b10c2264401380210a7a12f423a848913ce1ea46328d24827331241a9802700460084006800b004a40ec1af8951027226942208975236e27bc8d88ddf0a7a122425e51b1801a002c43089910cca278c09b83530f4a0e1c4ce8cb7211d377e09b841b0832023a220cc49001a002c43089910cca278c11f89f30042009422f87ad132a267c65f88271aee273c1498297062a2ffc69380cf0692272c2208dde82730034005886113221ea44c98d130272277c23f8d2482731994006800b10c226443d489931a26312409c895b88ea349209cc577026e009c0118021097a12fc2a2853d0b9204e44f7814701de042c4ad8e9f011e181c501875f08321fd2692c13706a615fc5fb80ef1a49451e11d8292a13b08fc4f985250a8a277c22f909ca0770f5c09b83532076280c20e87f9070e1fbc3f881c318b140ee006800b048a25448a3823f13e619944f1886113221ea44ca8cbf1892009c010802520761bf46b791c512ea273c2a28293097a08ec23a8bf6a0770034005824512a2451c403866513c621844c887a9133e209c4c98d13132a3134624813706a640ec1c383f90836106421e808f062a3db281dc00d001640ec2f5891ea07703bc81d89e70c3a15f281dc23f13e604dc006800b236e043c81d51478cca278c006800b10c226443d4899f104e267465b89931a2627bc8a380ef211e3a7c4f3514793de04dc1a98063004600841c383f9083626c48d8508f826e003400580ef021e40f44a1506b83b204aa7cdc10b011d3126012835300464674006800b10c226443d6899b1a2232244ca8cc5189a32fc11f89f30cca278c4df8017189227ec7cd89cf0d8e277c22f868b17fe0b341088d270192033c068906b09c6411c2508b91105600fa835c9c5137e005c5ca8d79105a2e4401f847909393e6e11f89f3042e35dc34784611caf116411f89f3042e27144df8017069e21e4067906a9aef08fc6bb89f29893218411f876f0d9a1dbc006800b10c226443d689931a26266c5b8866513c608fc09b83530d96395c6248385026e002c11d82530d5e33743998a030fea181c0e1895b011e190c7c34e578ede) (ReplayFast.packedGroup 6 0x226c361826906420052122c00b001a018c01289a30aa2247c03289e70c1204dc03380230732250c0ec8e36804b002c006813700ce008c1cc894307262544031806513ce08fc4f9893b0aba033c2ad89db0db2218c48489311292258c4f7880d03b225d409589d30af2181c30986ad14061ccc60887f48047018c03289e7001a002c4c887a51326344c12289ef004a250c011857b1a5611d426f4025848a27bc006800b13221e944cd8c89132a32fc3be9114804709144f7800d00162644031806513ce019c1a98023004a04841d5836707ae09940e681d3063a11d423f84df92ea21842d889e30db2156a18ec23f13e60034005893b00ca279c3d2899b16e2264c6898c19133e209c4ca8cbf026e0d4c4e289bf002e2fdc2bf823b048203bc0798b63071a400c1fc843d063a09845ca84570d1d09961a98023004a019c09083ab06ce0f5c006800b13221e944cf88271326344c03289e7026e10fc1fc826517ee15fc11d826781de0e32132c00d001626443d2899f104e0d4c011802500ce04841d5836707ae10fc0d78445048a27bc49d806513ce266c5b889931a2630644ce8cb71912265465f847508fe15e44ba812f10c209942d886af1aee278a122c063001a002c49d806513ce26443d2899b16e2264c6898c19133e209c4ce8cb71912265465f806706a6008c01282450c12185448f855113c61df44a183ab03b2137c1b3857907ae04ac0978db5019a099a122c00d001601944f389910f4a264c689899d1c6a009c01180210af634ac2be847512ea03bc12289a30e62272c2dc84bb029214947a74731801a002c7138990848b002c00689910f4a264c689806513ce34ac4ba857b08ea194c4ce8e35133632244ca8cbf004e00842ae877d128617240ec8f550975018e03289e7001a002c49d823f13e6009c010806313de1cc42ae824513ee26443d289951336264c4ce8cbf1a22344c71a877d128617240ec880d12ea1e242bd8edf0cbd1e26005800d047e27cc49d806513ce1cc44fb89910f4a266c6888245132a32fc3be8943101a25d42ae80630b9227bc01380210c0e184c3048a0309be11d425d84bf0d9a1e343c487ec93ef01944f3873100c627bc006800b1276019c09b8393073225444a180cf03b2276c4318931129234d44ba89d30c26280c60887f7234d274e0338027004215ec32f84750a4a12ec3da84bc8e63018c4f7806513ce00340058067026e268c3988399128635440ec85b713be11fc2f7891f0c1238dc2bd4731801600344d1806300ca279c4c887a51326344c39891fc91b3236420b4731801a002c4c889ef0c1234ac4ba8d510b72389c4a14063801a002c398891f00c617e44d14063801a002c49d8067026e0914031895d17aa316c4cd87ad13fe0e4c1cc8d0d12a109160338137001a002c44c8c8913361eb44ff8393073225444a180cf13b5018e11f89f3001a002c49d8063042e274c12291a880c7002c006877d128608fc4f9806513ce24ec0338137138a26fc00b868f17fe11644ba89f713fe0e4c2de895100c6033c292854513b600544988963130a0c8460c89fb04d21dfc80186ab01e615fa4fbc23f13e60034005893b0d1e11643be894300ca279c3d289951336264c6268b711a2630644fb8a290ac127de03289e70f4a264c68989fb001a002c49d899b16e230644ca8c4d138a26fc00b89f7200527ee07b89fa945303341358269024a099c4fdc61f0af91df611f89f3001a002c49d8067026e0e641c8899112a21e948e28217132a1a3c5ff8cc518b11cc611f89f3001a002c49d8067026e17a44f186d907320e444c889510f4a471410b8995133632fc6628c8918bd1b6603289e7047e27cc2e8800d001624ec033813712861cc41c989910f4a26544cd8cbf191234445b884df14521abc399877d1a4a1b64105868d04d21bf418a832113f6427440387949a4b1ccc3a98741140627ec316920c8efb08fc4f9800d001624ec03381370e620e4c4c887a5133632242e889431452367c03289e716e21abc39984df1326344c60c899f104e267465b8995189a32fc2be86071a4a35dc0e9877d0ea61d04501920d13f5367e18e821504d135de03289e7047e27cc006800b127627144df8017025604bc06680c504ce110c13482fb041645ba133c23f13e627144df8017063a0c5c133907f0d1d34963038137001a002c0e68623035e280c21f87f51e4a4802514c4df00ca279c006800b12761e944c98d13133e209c4ce8cb7132a3134120823d0db215f451481cd035e04bc13284429453090411e89c5137e005c8b789f7818a158236cc9c5137e005c51444df80ca279c11f89f3001a002c49d87a513362dc44c98d131832265465f899d138a26fc00b857f17ee1ab407b80f30482400c5b18459109623b434584df0db2132a430c23f004e00847854731801600344a1806513ce24ec033823f13e625441d580cf13b6242440689750b7a1cc2406c47f08be430a398c00d001624ec4a88943019e276c4c2890900ce0eac03289e70e62005419080630a4a1dfc399873d140618b45c0406380c6009c01084c309761ec42468f9d011627da398c027004242748b9406580ce04dc430855500ca280c40689ef0c56367c69282450e613496005800d128624ec4a883ab23ee169c4f185950b22033c077847513b6218c4b1812d19c2)) (q (ReplayFast.packedGroup 6 0x3aa6efc31b1bbd482606981db034e425a902c23b06dd480e4c98d13132a313404e809b1cc615842bf80c101de0522900c1fb07a947fe605842ea3ef20744a28626a3e303dc311857ca107143484151db84520d9a64dc03d193546de3cf855701d20d9a8d8c5010a1a1de2751cea3087946ae1908444a3531dac37a51a79efe29728d2c0cf1491468e2f5811c8d271a4c0a2519d86ca02b45d65199839e196a8c7c2c9087909ee1c6827b070d2f7e5ef868ea3130fe44d8517f8bde047272ac0a1013611ac25e469386b602042bb848d0cfe1a4c72a8a7900c229f453a80a101361e944ca899b189a2dc47bf8a5d097a3646227846b1b213956050809f00fe020439187930f321fe43b6469380c229f433f8a750142027c34987a513362dc472a8a790d7229741ad847f0d5a37143998a810ff21e5272ac06114fa39543d2899b16e2265462689870d02245c051867f14ea1a1c50289c30e6a1ab41ad811d0bd63dfc24185ef14da2974530855f0d8244242328a4d11ee3bfc5c84e559956018472a517382e60f4a8b6c18321cf439c29b5135923a14da88ac7c714d144363268594a187097414850b58a66117c3bc91510d1542b665f89309e1b2814050809b0122270c85a87a5132a266c4c98c4d16e2310468981451ace29747868a610afa15ec23a8483090a398c260844f0d821ae42b18a4d14f2425c39e87e3035642b2786c5771e1a1ae42358a791cc61cf45dc50b58c2629b403e807f010218742f58a68a1671f0c5344d4f842e353c7dd50ab8d8a42a61cb87b89e370fb478d506793262e0c1b980ff01f20dbc0d5899b16e23224357847f1ea245bc41f820b1056419a010c0210711427615a86f8a09f0d941b08199209d423e19a836107d70fa41f5806ea0ff0cdc340836506c21a8c352819909ee413e172806ea0770d041a189a0a05b1d8c3fa5021873a0e7c0234fed86421e9c619877a9f831a043534fa78ab226827d2c4f9033a01ba7d0c33522f13e760c581769f3717fc62c8bf91f1b0fbc3eb4f8b94aa004400789a09f071a044d04f7383860462348c01f003a1a427b0c0dd01ca05da7abc0d121fe3d5665385609e9f02e47c349439492004400789429e4f14c43984f258f3e0e141c481c102353c2e39a8ac89e031fc47c3838c9deb2a7c55c8acb1f962aea779c4b31a813b7e02f805d083a0fda72bc36501662eb271bc2910f6a0a326efc31f172d35de223857a980301fc03e80810aa215ec3048a688017002c6004d75801645b26a8c00b226932160058c848e37002c38d4d4b80163d82646c00b191934de0058d369a8b002c8104cef801633ba6a1c00b1fd934d60058fa69737002c5cd408580160212692c00b1f1534360058fa48107002c0414035801600d2043c00b010d00de00580368073002c01c4cbd80163e8262fc00b1ae931660058d428e2b002c38a4bad80162eb261ac00b1a9530460058d4497f3002c65e4bbd80162ef25d9c00b17f101be005806e96df002c5b74b8b80162eca5bcc19d03220f42514d1a30ac1278e5bc8f7e93bf30d46dd49db8e6a3b924e5c00b13b6245c3e787d50bde180c7b089cb123d276e005879f006a00e44ef80150bf226644f189910f4a267471a89db134a166c60686071cee25d24edc00b13c626444ef80150bf226643d2899d1c6a021c300854b0bde247c01a80390066182473b865b12ea07244ed8a0303b2250a501c5b90291278e4f389e31349279e005879f13cd278e0058603010617e430081e31332021c4ef854b0bde247c00a8035007200cc3048a0312ea276c2db84c10d9224ec19081491286076432d8953104e111481283d713c61f5c3fb898a940717bc48f85f9133218244ef8e6f002927fe902894a93ef13a426a49f385ae476a4f7c2dd0659279e2d08fa093c7101c7b949df8bde247c4ef800b0bde247c48b8d7507de26fa4efcdf90f86262a4edc19b0c0a15cc2b884ba93a70b5415b49cb8f8e25f24e2c9c513221eb400589cb0e3224f448b8b6f07ea1c7c3908713007200cc0438995189a180c6a1819b134611cc2a5836306ce08d4141855f097a117c4ba49cb866a002c49b89170e422ef48d549c58016245c5b783f50e321c845de819b123e256419a89bf8f9624da4acc36306ce0e7411a48618c263bd23c6c7c5126d1e263e0897c8efb188c20587e28e63184c32b46d988c211645c545b19832120c265884a86a70914132831d06a5137e2bf85090af90d4e8018b6304d20b245ca431d8482413c35742658d1a091610a820b171908fe10b834e826f08441a7406781f204aa032c6c300c716f43db40219b860e1a00bc7f90fdd00360dd811a8017002c006813700ce005c1c78951072e26441ca89430042463a013c3e304320d42012c47f004718242bd40218042277c005800d0bde247c0338137002e0e544a185f913de07641cb89910f4a267471a80231c4e198430391fe804717e44f7800d001604dc0338017072e26441c78951072a480c4a14021801a002c010895913490086005800d0bde247c0338137002e0e544a185f913de0e5c7658990802f0094780800b001a018c01289a30aa2247c11f89f31276019c09b80230726254410b8399128601944f389c5137e009c010801703b218241228c13239a15ec69580f301ee11d424189752006274c2db894b097e) (q (ReplayFast.packedGroup 6 0x4fc74f91cd150229a493387a103e64862030c20701220182050c8e31b690246040807f00fa099c528814514e2047452e86930d4a11ac530805d089e23046628c5b132a1ea453e927b24e5018602e814514e2047452e8693040e1a942358a610d461a7453a926914f2113c37e809100c229f2048c08100fe01f41338a51204e468c5368207140a02444e1927b1bd2292452681d9019e21e41908d2710c6238c4c2812b204a06ac04fc3191d061cec7d74061828a29c408e8a5d0d26081c352846b20be298202ec06114fa1ea44ca8c4d22fe2984455826700c229f402e87a9023a29748bf8a61013e16b45328cab028a29c434986a10dfa469a04fc26700c22924040807f00fa294453e87a9132a33140a28a710d26033c73e82070d4a113c693405d80c20514538811d14ba1944050809b0986113c8d2808100fe01f41338a5114fa1ea44ca8cc50982027c04e805d091a485c1d3858d02920304075834f0026081c861458d8d2604242c6891724c61e828d2c08100fe01f41338a5114fa29843d48995074a349c90591a4a4ff04ac93ec86b125949ee08e8a5d028a29c493cc39921ed323e3d2899b0e7a323a939cd8f1491491e22786a8a42f0514538811d14ba1b0404f809b00fe485a921c20718d93c36103927086b71dac1ad814514e2047452e82670d261f047868a7509661a745104e4b823a29740a28a710142026c040846b18ce16e49234e0b822a00826edc0c106c5099e133835a9b23101c5e9426784ce45fc530426784ce018453e814514e2047452e86930142026c3d4899b13263c0c6898d910d421a9425e86fd24d21a74117847514f229d4526857b0f820c843038a810ef61f3c7054d9180c2417c53e426780c229f41338a55028a29c408e8a5d0d261b0435c87ad149a29e44ca899b0642090c6268f03191209a421d82071b221a9a133d17f00c229f4530814514e2047452e869324e61b0435c87ad149a29e44ca899b133e0c846268f03104e10ec921826724f2376c353443b8dfa1a7421d877a84cf29940308a7d0f5a267c41389931a260514538811d14ba1b0452686b914f20c84199807f0d3e08a412b826707220084725927a84cf29948d18a6d149217248128e6307f2099c2bf527b86660d8c1c283d707f210f2921c06114fa05145388d61018249e41149242a4f30ccc8d18a6d06ca0d9c1c883d71b6a2922921c69324863b4a939c06114fa2984759c14514e2047452e86930142026c3d48995133631345b8855f089e1a8425e92690d3a11d47598a78992b004c1148bac823b49cc08e844f028a29c464a8a7d22fe172c530527788fe12645dc8906a4eb0d043d05273a44a29e48d18a6d0a66047422787a51336344424c847f06b536ce0e88db28ad315a43d0526f8a9e1e82936c0c3069d047608e835a9d5b00f4137411d823a051453891a314da1a4c35086fd24d21a7453c8a7516ef14cc39a8ead1efd047608e9224882b181c771411d98ce29940a28a710d26105453c811d16ee300c7bf8a750d4e1a760a2871914e104768d18a6d18ce299423f841514f214cc0a28a710f46123c369822f0f4a266c688849f0d3a081c08e5267867610741c2411d810201fc03e8a510f4a267471a8995198a1e8c1a791a314da04742f7866124ce04a4524441598ce299423f814514e21aec20a8a55149a1eac4cd8edf96e2377220ad26918ce29949368a8124de1fe46fc84151dbe1fc2938c3d718d949be6338a65234629b40a28a7124d21a4c03f807d01021a9c114926f1ad229a2937c69324323b4a936d1a314da184c2b3526b8666043c1c88388a4d305143918a70a4070ccc5d6919d002600828d3c08100fe01f45288995189a35c4524920314f2157c2278987234e05145388a4d06421dec9348719087549a6399814514e21a4c35389bd0dea10ea901c995189a468c2af844f0aee15743d1814514e21a4c39186a10d72171490151a7932a31342af844f010201fc03e8a511ae229242bb855d0f46051453892670e321c8c53a91a714f1499e0a28a7123461a4c35086a70d820a0c2e2920aa34f266c5b891a7132a31348d1855f089e15dc4cd8b710aba1e8c050809b24063ac470885c4a34f051453886c1234d49966158d70a4c70514538809f0136088c0fe8290a4c3038c92fc39b06c949761d087bca4b7170c3674e4b8142026c07781351c9615fa46bc1f504690f9e46b83e6981f303c25d525989021ab292bce8b007d495615a86f4a4a7038c1b3525181de30c62aa8c30a49f31342af524d907621da925c2510709492621f844505de0c8a923c48d0975491600981f31759490e2ab8916a4830f5c66c523f9b061a32600d1a314da153c6008a64a47b07ac3464db79b6e09326ced1a314da0fe420e8d9ca4771bfc3bd52398dfe35f291bc2071af9339e67383729abb35743f15235807a076419085330cbe252c4a6889b119e3c0c137901d0d1237aa919c4610b9548c616482cf088948be2718660a45b13941f2900ea4570b1c1915229842e30da84ac6172129489e4168040a44b018453e522386664512910c33b1e2d487e3858d78a437090c357896b103e38b290bc295242e097290cc559122d485e04f809b052e07cc14a52158aae1e820a2c6870289483e88789948e8b1d143bf520d85f22d8a905c09d013601740a8814f015a) (ReplayFast.packedGroup 6 0x3145b54d0d80ba026c93487d707e635d41f68c5f09d63ee45748af91a1a49ec941879d0fe21fbc49b86070a421d8c00790c103861914060835901ae0e1c5758561151238c456852838df21bcc18582b6a4f70174686809b0fae0fb49348fb915f235d427583f318be1a0c37c86f306161d840a191338fe2192c3228ef09a730e441cf839b25062b42686c05d01361f5c1f692691f722be41f98c5915de317c5748d7509d6136c0ce83d700160fe488b8d0d0e660c443b087eb24e6050c21281c1037a2b4469c801303d21a0c19b864b0df23bc404086a715e244cc50d89d914ae157c2b0845901820d9493d8a89073e0e6c941caf706ee2a8a93dc1d9019a031421f881511ce20dc7819009863e4022899c923189a300c4ca86af0d5a1e94121847515ee2a8c2cc839d0b5e2eb269cc3f925021be43cd879d126e02fc06080d7151207642b09133087d050e02e8011001e24da04dc05d24d20d1c1d68fc50f96299c4f48a2b24f60f5c1f98d75033a1f5462f8c5909b613ac5878b2b01362ccc0a183f91a1a49cc88b873306221d8453484250f4a2b644cd8993133e172c5b88b83104e358421f843d0d5a39ac1b881d7063e111c69c51178de64a0c37b41439f8a1fbc3e58fc5075a1ccc3ab87630ec249cc53487a5132a266c4c9899d0b9631345b88d131c6a158435786ad088e050c3f8492f98320d761fd8eec8287067c4f48a670c0e191471390ff0cae2c74295857d212e2dac08180d310a2216a04dc05d24d20eb47e287cb24f60fcc0ce87d51aea13ac62c8b2b18be0f5c686927301361fc43f786070a421d8c53481c30c8a322c58e8ad91cde0fec7e58aff125e2aac3df8a90813701741eb83ad222e0d7437c86f30616024404d92810ec202040098011084a2b647e58aab073a0a341b287bb02862eb21aec05d07ae0eb43cd879d0d06247c94086f706221d840078425038206f456c825d017e3f2c1ae835901ae2aac3dc828d0d920122686c05d0eae343437b87ef25071a0c940c309056d49ee02e87cb24d2352c2ff8b2b0c062c3c1d687d70e2649cc0cd817d183a2cb439086fd24f62b649418b3325020da473f87b9040e1b24672892aa5031f2c1cf839d15222aac1fd8321204a23944718b9d18562324927868d0ac211642309280a5071f2c51589e914ce35f43d285cb040e26544cd8993133e11642308369197e31347818b83104e15849408aab07362a441fd8bbb1c4e0764062836f06e246c46c1923d035a41b2940c7cb1456299c12280a51b9549ee199836706c6081c1c98d7d166549ce57a87cb166149a602e85f30bea35d46a5526380ba0fb46a5819b06c534b64b488831a5943063ce879b03864302912c6a10d52130c3408045046520f628b84d482b32e5440880c702b220f290cc1150719485e1a1834112a129f60dd8a7ca4171f0456751b78f862b3a8d3c16b07a546962448590a3471f04564517f8f862b0a8b7c7c7159145563e58abaa29b3064776513f8a561de289ec21b049a223c44250c38f922b2284ec42508462942832c7cb1585400e1218249043514be297845d09313ebe6bc8bbb107d3d6e25c84bd1e1701142e44efd8eba1fb2759c1130105398e615855e850f017414380469cab03e45424e5180962aea725c1d121d538ee2d590b89bd3169c2c84d9d85c20f326a2c7c51575349e3a3921a98fb3c54357483388be20ca633c4eb09ad3006578821715452ed60e084269503179c0c8817494fb02d40ba4a7988be3bf253ac05d001e3542538cf0b1595139e28784e70a9529b6129838483cb078c0f2819314cb01140a64a61872e0f540fd825694ab108c52a4a5d8c8629663b087ec94ab1d8c3f74a4d88fe117c2998a49a1d234aa51ec3110ed128b607c80cf03b22f646e7812a940b2ed45ec49f398a216324e9c4bf098213bc23949c386060a5248bc21720211d9e187805f80ba017a3b2c05d0c8a00440078f8b006e00d41c647118dfe455236cc54f236d1a76383871c8d270cfc51646518eca02343b34245803a09122c6c01d0db112ce018916e88771c447ad435b805e400a133c79d147905163cd8cbc823b00c489e40a18d06427204ec33b2299026e1839064812308044f9408183ea274a03fc0b5227d003605a800c80fb017463e405f8022351202ec11d14ba0514538869300ba1af436086b914fa293453c83210f4e266c7818c890876017c52a824304d2081c353844f08d612cc8d2405f81422a048d18a6d028a29c408e8a5d00ba1af453e86b914f21b045268321010201fc03e826714a21e9c4cf882700be29246da8d9d07b238ec52c405f80be392c530405f828a29c408e8a5d00ba1af453e8c6714ca028454086b914f21b045268321010201fc03e826714a21e9c4cd8f030876264c6898995198a1a4c02f809b09661a9c1038e51046636240f98a59083a02441c6409b98ce29940a28a71023a297402e86bd14fa1e9c4c98d13132a313404e809b06b603040a480ef0afe22ac731435b828a29c408e8a5d0d7a358453e431984661a9a050c14514e2047452e805d0d7a29f435c86c1010201fc3ec835a80bb0174912406186423314050405d80c20174040807f00fa099c528811d14ba051453886931d66298472a84750f5226544c98cc51a2636246008e4514b102468d18a6d0d2601fc03e808101de)))) (q (q (ReplayFast.packedGroup 6 0xccc1c78a6ca5f32eb40748069046919ee2448598831705340a3818b03c619ec3f641fd83fa07dc14852f786720cdc4c5474d8e9e1d3288cd1ed22314bd63a38ee4a39f473c3d252f39c461fbc3ae8a74a5e31f541b180df17f1496e622925b18f1331e21e8cc706954bbe1cc8397008d4bb62d083569ebf0fbc7af52eb8ff63d62974c6c90b6e0e5c3de52e78f921f1c57652e59e4a094401b4729986a1ca497052e38b6e1b0c61d52e18fae4b7e3008d74a5bb117c7f58e1685770b5c15d52db9b4a43aa96cc2230d494b5e1909024a5ab08841b047298e5235d2969cad725a32f4c55452cf808e12ea158c2b100214b2e16c87d6a587072421f52bb96da362295cc79f044a4ac61f98366973f153c2a88b1d173e1f2c5754fab84a21b4a677ccef07e60fd47d54cef8f3e15b41b34b9f8a9e154458e8b9f258532c61e981bd02ed2e7e2a78553134a154458e879f173e32c495c83cc9963153c3cf85510aa626945cf87a713260fe420e8ad725622e0c2a78553134a154458e879f0f364ae49028204973f153c95d8b21196233bc3d38993170626546628553134a1e7c3cd83d707d62b0496583f9083a0eec56b8b9f06954b2e2a792bb164232c467787a713362dc42a985510f3e1e6c1f889a500de089c16b820507aa08ec7d68ebe99df153c2a989a50aa21e7c3cd806b00da33bc10381f504524b2c9388ac0a59b1da43fa52cb879a0f4c21081769963153c59292bb16421e9c4cd8f030aa62694658822718bd32c62a785f9163e32c4964c79b0ad61a9a963c3f107de01ba658c54f0dfa1c64658873516453a263cd8e889963153c3cd87790ef614cc1908afd15521b0465852c5a5862c727d5c79b00de32147d552bb8a9e154458e92bb25871f0c5944f9381163e4a95dd2bb25831fe495ed2bf18694aee2a792bb0aa626942a8879b164a4af437e86ff16461bd405087611a8d4af695d879f257a0f3495fc3ef18bd4af695d87a713262e0c2a78553134a107456b83f90f3e1e6c6be8b9f973e0dba95dc54f0aa626942a88b1d25730ad495bc7c716453a561b08e9506cd4ad639a8b249f37201c7cd518f859e463a736c2cb1cd94ace0bb806f037a0fbc15483cca417482c5644fa59f4a1a0c49d4fa58de61be41858759213d017602e8fa4a0430174810504f80ba413a847c05d211d3e6e02e8f9aa0ff017483f400b80ba002a6bac05d1ae9354602e8d50990b0174642471b80ba1c6a6a5c05d1a95323602e8c8c9a6f017469b4cef80ba33ba6a1c05d1a8534d602e8d34973701745cd401180ba0042007c05d001d316602e8c588e2b017438a4c3580ba30d2608c05d18212fe602e8bf8976701745d9404780ba011a024c05d00912fce02e8bf280df01740374b6f80ba2dba5c5c05d17154abe1e992af07994ac600981f507a64abe0de8ba8a55b0d2c1a7868f030e139441b52ab84321a34167834a902f0e5440b45f18e261bda2f6c05d0be217b40374157906e055c42152a985c208da953c3d5254b063c0bb52a3872a3fda950c05d1aea1f5c94fc2e306cd426e02e909a971f017431f8641171d4a7643c8b94a5371fbc94cc7670719317e02e8c5ea52f017411791570d4a13dc8275295880e2d422a4c67d09e21522949ceb117620dc2948c05d0c623d643f6842117e616442cc855702310fae02e83eaa51f0b941718368a1cf195c87f90e6a51b01745b786f4a51716442cd85ad02312ef602e8bbca51301741f78bbca13f017484f52878a364a162aa85e7186249ee0c88a7ca4c748dc2ca854f0aae03a291bc0ad023144ce20f83cd06161fd27b1c1c51ec543a623e8527093d38c612182170d1e25544af8b831142230c1b7826908660d2a6afd0e90afd17ee02e85f70bf601ba6aec73d1aba3372686c4070fc5026e02e92691a1a1bf438c87d516de1c840c8819b0bfe026c19a92631d0e0f4c13c83670dc60c2415a8207046a25641c7839b1c62357c6be8b330f862d4a6afcb45165a2d1c6af8a949c630fe413c87190dfa10847d187ed14ba181c718868d168a389c54a4fa380ba003c4e24e3197aa266c4aa8b8304e31eac5718b2717b22a6a04dc05d013649a47dc8af91a1a1c645788b6f0c06066c3ea84f90dfa09c434183370c960d9c778820703ea088452e8aa309aa1bec34687330ec625540a18c0322661094357824315a109c602e809b1a1a2dbc2ff8aef0e2649a49398fb915f209c43b187ef011202343f686490c0e1c8494084f90a96180c574871915e2066c3ea86fd1f462bdc4ac879d0df6353441e8bdb15ce38c42d5902109753e8e6658d7d1c4e2b9c1038a8906ce16b43cf8d39867232f2138c05d013634345b792691f722be438c8af103361c843ea86fd04e21fbc3f681c5028614647d1895906ce48dc57b427180ba026c6868b6f0c062ba42ff8aef24d23ee457c871915e22bb44ec8a57032e066c39087d50dfa1ccc3b08143033e2f6c573827115d619143f8842503822b447188d39151249ec57b89590b561e7c2ca527b8f4a172c7138d611336116430580c516e243065b586ae9c632bc41b48e7f040e3c7c6be8af684e3067c4ec8a570c1209c421281c11c6109c60cf89d914ae1fc40e182711c632b447188a891a723ccc73f427186660e341b3836304e2095a718cee3090612147208931126a31345b885610d5e) (ReplayFast.packedGroup 6 0x9c627a93fb0d2a1a7c13893a5193e3bcca0b86bf0d7a43cc5d185510bd215cc2f6878d086207040db842b27a605247a3c04b15de2b445518af915ce2bac54482430c263d1a3c6c5510d6e4e94a0387a11eea414c19f878ca82f50c42f49416a863327c22794110b964f82a17c5d90de614843b54ef38ade3bcaa0bcc9f04e24fec2f79416a85b00cc1465417889e350436086b9282e202c9344c9fa7f61a5434f84f5193e50ae2f790f2a84f32bc96b4c9f8bd6327aa09c9a30b962642a01c36106d20ce40744c9f8bde09c49fd8695274a1a7c27a844f1a823bcc25a86c10d72509ca0185590bba1bcc3b08c9f084a4e7ca155403a74a113ca168c9f87f2113c1d28427176a06dc0a7940311ca327c5748aa7162e437c55f4c9fa80623949c68c9f0f4e2bdca098ab4a85b10943d093f7067a0cfca15d09b2853172c4d1542787f2509c3cf85dd283e1bcc37c806f0fce0b5c60e54279da61e84325833927eb264449d90b113414f4e3d0864b0672020a252cd411de612947b55183967e2c6c5678e0f153909c62f793f527f61a7c34a84f51a823bcc87984b50d821ae413893b09a730cdc69c4271838a175c1fc844f0c7618b43f4863f0f4217d469b800b23060f5c9e9833f016e02c41d28ef5028e09c29e9c3f901d64f4c08f83a51dea4e4413853d388464e7c9e9909d26ca426aa12c7c515cd508e1b38361072203a2a10cb1915364594566541f833606741b3541d871e4f2aa0dcaeb01f22a229ccd3991595506618887eca7eb17bc9fd869f0d2a350477984b50d821ae49fa93b0a82f4f8402594158b962ba2a09d0df15995046574940f8f8a2c6a9fac4f521e64fd42279395281b1e942e5899b162a2c5c5538ad516e24eda9fac5eb0bea2ef427a844f084a108c0f193f50f3e1564a0680eb01d235d41c88360a81b0fe49e9940b16322bdc59e899115364ae49c7540b8b962c5c5888aa726022a32a04c39127954fd69fa93f70f41501e0458089280e1dac8174f75855600443418f74a80f07040de8083067e02faa02c0bf0105500e4648cab0f4e2ad45e98ae2a6270c4498954018f764ffe1cb86cea7fb29f42f353fb8bde34f29fcc14907454fde19e833f010d4fd69f98f7d001e4fb42f353f3811606f47be85e69ce735d473953f19626172c5a253ef92ba2f5462d899b0f4a157c58c53ed832206f40ba53eb87d60d9a9e4c55527914fa61888fb3222d4f9e3c4898aa5eb262c4d2897d25ea25d274cc3391d314f962cd85910b5e01fa9f1d3110f8a050a9f0caf727bf1f145a953dd89d211ba9edc595278e3daa9ecc7c515d54f5e43389c8a7ab2bac7208a88a7a705241be8150a7a3012c57c53cf811a109a9e6c0871ef94f2e19983649803300455d53c98c72003c65e53c7822a00e29e2caf127871f145a353c1816a046a9dfc39b06c54ef668987c127174e2c58253bb801e00529dcc00f0f114ede1218b92a76b409c80753b38ab2021a9d8d3b10f8a1f0457953b1a1fa2be29d7cb47169a36ec5a8539d815e4e729d6c55901094eae20f842100214e9e3e08b488e6f2c5456a8b17154e1cdc90d427184e2313466293a71632363c54d53a7869a4e9c0678ad5275342c455353a7950642c454353a586220c2437a53a3956e2d4c8588ae4a743209c96b539f884a108c008539d831a05d29cdc681067a1e8266fcb2919be2c2a9cccac115923dfc55e539797822baa9cacaf727271f245a55391829a053c0c980eaa71f4174566538d95ea2b2c59d905d15314e2e6958b229b8b2d045908b0308fe37129c4c7c1169548a69148acea70f30dc5a3522996a62adc9148b46a5ab0e7496a5385873a0d829bad37516414e0e5a88b250c262cea9bdd37b16514e065928b5116924df49bfc7471dc54df623f8b06a6f72c2c5a889db16994de63e08b40a6ef2c9c3098b3ca6eb184c59b537386c20d9c1cd80e8a6e33c8c58d536f96422c946dd8b22a6db209c4af4271918e2654138536b87e201ba9b4c4b109de11ba9b3cb6b06dd4d964d1912b1285469e1f591a6a6c707040dd83d4a6c30c34217535f837602d408f535d82a23dec5d1535b842e09aa9acc6b920b5103e206840f16c54d5e3cd8597225f44bc2ca535584824d4e3a586aea6a318cc317931180224c42833c3f30e561f5a6f8c3351be13056121899b16e21abc28589931706419c1b9836f1ea2121c0d58c14a69f4bdc1b3534d8eb21d6c53a534b8112022c3b453498aae044c2cd533d86424cf29a3d33f01c613d462f8d75268b08ac1b4534383ae076490e534191b6105a99fc0e316a9392e7258442a67b45646f5533b9a9a12f299bc645266d4ce63fc8728a66f190c02f5335820e0eaa999d11f0dfe454a998cb1f15fa14cc3d68c331fe14cbe0df833b07aa3d8c16b82b8a65b0cf4041532b87ca1112994c75f002d46962cf91a4a64f22dc924532584a60e32073c575146a039a991c25307154c8631a91eea6374c34322931aa63f1094088838ca63b042c1c5531ba61a190c0074c65884a319298cc3951746052298bce9313294c564808836a6270c0c3ca5311801e262a987c521038a0c44008507d83a641f2986c1150aae166a985c7970f1e0b7c1955309911220da983c00f00222692982c3dd21d54c0e41f882b00854c0665292d6a5ff0a5414982db06594bf63b087f4a5f7)) (q (ReplayFast.packedGroup 6 0x5476187876aa137003c84d503b867640ea331c75b0cc5546e9d28f3e9b3b36741195519a172166aa8bca75231533f6910868119fa54569869510908b082411e8844a5eb1a0497a89a50c262662a89d41f28455446a82859aaa1b3a1c1e98309057110c6798843099fb42e467e8038aa0b1a0401a549fa93e4072a7ecb0b167e43945a854fba6f22d1a138c5ef04e234f2a61cab529862d12a7cc7c129f9537e04581b50a9110c6a6f825684e309c4218547b9aea508aa25c40120ad4f365d1947aa2072aa473c8ad684e35414881869f0d2a09c45de83ef29f21b049e6944b28694f361388bbd2a1e53ec9e685e12a19543e3cf85df22b95436a82910329f609c42f3817329920d043fa80872a1702143b45509962214cc57d55058d3e1a542f784f521e65412a83c3eb066a249aa82d10328172ef42f5940aa853426c0089428a20717bc27a9102aa072a9c1218ad4aa032d2c2e58b14a9bb129419a82d529b90efea1a82ad0bc2134ca74915d077e0f42a7fc039006a1662a7ec61316454f362f394e922ba0d0c9e654fb8bae13d42f794f90d7a11caa7cc5ef1a8153de55b8b4d15ca2be49db8bb11be953d65538b1516264ccc55f54f395662c5c5a18ef3159553c655e8e0f15153c16782894c9da300f476854ef95ce2a946fa8ad2a9bf0c1ca6f54ed83a22d8a5b2c3ef16c953ae1999422a98738c45715413855a2ef22ebc5db0bae09c422794c327f62ef42f794c929d20d0ca0954e986820aa41ea540d8b425032a73cb17164a2b847158a98a9cb0fec57854e3957e085c55354e195922c5459c903d152d537e18082e6a9bb0fac1e654db880e2b8aa6cc5130a421e526e2cb2116062d1c6e28d2d166d46a66968d029e432b7c5918e2b152d17963ce85e51e413c761a08f1c877f0d0c1df80852351535e27492c6a9970d04a6554d5880e2b7aa69cb47156e2b3c7188ae4a9a32adc5858b2915ca45d454e4b8d89062e32a67d29515c149fe07c927ea99b51dc56b51ab969246ac55854cb856a0f52a64c6950f41531e39a8d7aa98b1bcca2c876aa8fb51f457154c388624feaa60caf1154638c45684f8f811a3e3aa5fc73d243552f6a308020886317bc2184e719ce20dba218c4310d7a3502a5dcaf916a22adc7e58ae4a9732a7c73c8ab8a96f37d455c54b595be3f2c55854b386660e4c9e587a103f22852a56cb05276e2a92a25c5d90fea512c3b186ef065e0b9aa10c8b9170637d2779c2171255249e1b38361073e03a2218c43127c217bc22785cb282110c69fd85ef1a821ae436084b50bd617d45de8ef30d3e1a542278431296627f453d8af7169e2ad459e8b19164e0c84a5a8ae3295a2b341ec94210abe248c4968d131186209c1a5834d088a437c5228209018203240e483fd0966249c0a454ad87e652b2a5acdf5249e231aa59cbbd0bde50543d28995189a52cca5a85cb154e2b54a3590b0a96b1e8419e833f0abe268aa59c5590bba172c4d1943d29631f2458a54af89161662a56c3331da61564a1154ab95460ddc56854a98f8a2bbaa53c40115cd529602f8a750715528e2ac9474a94302d401a549f921e2632a4ec04b15dd415e82b8af898df1554637549195e62b9ca488af4a6ef4ddc5a9549b8f8a2ba2a4ccaef0c262baaa4bc333071e0d82a4acaf529271f245a454919efe2baaa47ca4516c552363e48aeaa8eb1e7c1c6805f28ea00daa45caef29131f2459c5487876e3094483548595de2b6c1fd83b69c3f387c47254838efe0b243bc5481951a3fcc553547f9a062baaa3ecad315c22b7c4f18ad6a8f70e940a3547995d62b5c1fd92d2a8ef34ac56954758f3e09541c65473961a34ac57d547197262ce2a37cfcf14d54c26984821aa8db0fec570546b87f62b52a34c321155d519e125946581fe12caa31cae51c822a729ead3d515a1395672a8ac0a8c302b401a545f87522852a2ec7c9152d516e3e08adea8b31bcc18586f8a8af1f1457854558e7a514e3e28af4a8a31d8c7d9544f843e0812501c1e314050a9e3b182a70de94f060b78082a65b0cfc9964a199432094c1c2838d072a4f02a26c22b06c1512e28d8f7ca893101c56854478f8a2bdaa22c597015a32f2a21c68305621bd2a1ec68305561be20b2c16502de50f40375441a4363e2a99ac38d070a4cd401a543f8b2e1e8408a8683006950f68178082a3f72b9c6958aea8823104456a4d51890615ea50cc00f1aa2017c1c6415182a228648fd814ca87710045785439801e05d2a15c73d0e8e2d22138c4f504e24fec34a869f285550362a892ed281a165aa1bc30906060b9a9f8d3ef27e22c4c58b8dbb16294fc69f793f10b962d2c6dd8b4ea86b0ab437c42718bde09c2a19cb230c262ce2a06c63914e94fce21781c527e550163ce868328094d3653a934d09a61bda9f5c63b1ed5129619a93ea84e309c469e8d410d7212942f5940ca8634e9415694178dea1be4269876aa81b34f45de940b87de501e4058d36a0a70f242f34c9f838229d25e4c5cb26e11e365de83ef1a6d129669e8d410d721b0425a869f0d2a3bcc1388431094a107c1978bbd25120ab417344a58bd6107420f832f08420fe422784a50ab2177c08f878d074a4e445de940b07de0b9c15489908f1b1e7c27a844f07d6507c1e9806f055250344c844a5883e0cbc5de83ef17920b9a218c63b0949) (q (ReplayFast.packedGroup 6 0x123c3b79557159a414c7cd8b3d21ce0cec25581c50832426c2698759282617c2829c2c908ee1b442f99557159a5584247876f0bd62cf4873833b0956414c20c841b0f36467c84d50e7956a2d1458c8a7b13fa2b8ca0394c30486486c1b784610ea2231c4668cc51c6a21e487355579aea1f5c5de8787055a40bcaab55618c0e17ac9bb8555288e2ef41f782ad22e6264478e8341205e414c1e981710cd9557e066812aa0a7106c20c909b09a61d6482986f6aabb18f4159800e97371a0c1a08b9a8e871d443a1555b96c614dcaacc1d10cb9555e8b98990859317bc164554f808209ba916c2bf00dd2f2604a809708850b26164847717921b44247876f245a27c45378b130bd62cdc3d2899d1c6a266c5b88995189a172c32b84e12a9e45b2aa9c04b15e148b62f985eb245a2a9c55687a5132a31343e28fbf1546554caab8a9ea13f003c84f55578f4a267471a8995198a32fc5258a0f139a1b543b790ff255620ec4bb870d2aab1a2c3469551a0921632916c5eb0be61b54247876f0f8a554452f89e115d2554c55f94e3238a1e9c4ca8cbf198a0d2c43c922d0d1d554e6ba833501362ef43c382ad269a17c2aa8d14b0ede1e944ca899b133a32fc6268b711c6a338c7df946f22da195caa7c7512a9b13fc356516d977a158432d8657057e45b29b5c4ff0cad4d362f083d2895712ac7af936a89570f3c1e6816b2a890b2623b8bc90da212ac164934d0f8a2a8a9a6c713177a0ab41f7917312761a0c1a0919f2a360f4c0b8909e85931e9c2f582c91622184c586899b16e255342aa87130c0e1f143ed90b115d21ab456a833b177a0ab423a83ef1ebe0f4c2cd8419037a4d32aa6c3f90802101c5748ad5255b0cecaa5522f933a38d44ca8cbf03b248bc33084e10d150b264ce8e350bd60b2404c80952253198453542c98bd6123c3b792ad132a32fc4d5899b16e2550c671899f104e322462686d52252463c164954d15894ab62f5848f255a452e3e2914aaa9b0fe42008aef066a552e7af8bbcaa9314dc33052ad93362dc4aa39543132a32fc6718c4d0c26185c30c953f255a210aaa3c2410ea61abaaa2c2ad00dd550e018802f0d6512ae303847717921b4455787a513262e0c2f593750aaa198c578804b1bea2b74325893d022a12ac98646638e262ef415683ef22e624f434183411e3a467c33183d3037a0042a11c16118a14ab6480953c979311dc95687c12a8a17bc5e44e85889e3a141384bc995622d044fa8a3714e60d1c58a87a5132a264c4ce899f197e310471a88270bd62ce43e290ff15e6508c3f187510ea62f24aa1902a979311845e4502b972a0f9c8158b62a8470cd41f683f929aa3c6c64e816b02e6508c46bc2d511ad55163e08ab108ee2d044fa8a3714e61b4424787a5133626744cf8c8916e22f5462d88270bd62ce430b86190bde2c5416487db0d5e3bfc12090792a87463c4d542c98c32185c3f084091dfe54fc42189ab042a0b24167882f04de36d4020554181de1662a9fc61920f154f6003823d090e1acaa9dc1d70cc1141e2838e148897112c26352ad88ee1dbc3e08a7313ea2d045648ab1238a085c3d38995197e331434785ef09ca2c5495693b5857e2ef2956c70d12ee54e441d5129842e1e9c4ca8cbf0d1e4714272899b16e2322418e899f104e33148948751255a102c8c793b4a55b20fc4b992ab0e1944a610b87a7132a32fc347845913362dc466291c51dfe21e49569129069d54e606883e506a154de5578e7915b94ee6077812ea5eb17cc6ba4477a9b611dc38c867f0d4e4ee497a447788ee4ec2a9ad51f06c154ce5a48b391fde1de223bc4772a6317d464253b9a9b61c8c9dc95310cfe547c35355318e4611dc9d853b98e4611dca6d93b10e4619fc35393b91a6e0b845de45938aaa18ac2d28592aa5f03cc2595527820e00d2a0bc6792a4e0954a0b552d8b3612ae2558594a16f20bc85b552b8aaa3b4aa94c5550cfe1a9c3d081f7067e2642a91c1ad2a45549e0fd8678aa47069c09754db8d3609c2a19cc050699502e5b88b92a80f536c5a953bd8c7e3bf223bc27108ee19fc353951f0f1a4ee41dfcbbd0cfe50c41df53b98cfe1aec3c393a3937a1bd297ac5eb177a0b84a03447788ee502a8e9c41b08320042888c5590f4133f63e08b228f1317ac40544778d761ae47cd87890f361e74340869725ea2d4c59f84771be217bc0608d61163511de55b8b4d16a62c2c3d6899b16e24d544c98d13131605cc56784770c0e33f41fc81c5274610649888639222133f65678ab7169a4d544c580a31486280453f83d522ba0a648e9884515ca4e8c1218ddd080a1abc285847916cd11de68981731616290c5008a7f0bce17cc5de85ef09ae0afc1f7915d286e2c6c04584fb22e60fe4217829919fa2114594847f0afe11dc69581ad20954bd69c487890d2e1a043ce8f9b0d724bd49de93b8a3a70f548e99334a7732ef42ed83ef22ba3d8ca1b93b8a77b18e4a1952f58d021e743cd93bd09161e6c2f98ec92a224bd29dec08b011a021c0b985e7177a42e48ae842f0f4e4c349de478984e21a9c3c495230d7609c4353951f137a08cc1709525a2e6262a3c4c2710d4e1e24a91c227177950ce3d393bd93264ef43e09432aa430d041ea831302e200423c4c6bb04e21a9ca8f89bd04660b843c49173868645caa8fc2311779) (ReplayFast.packedGroup 6 0x49a2ac4c4212756561600789a2a75f042401a510b8b9212ea2d8c63b0b5a53fc084952c85db2dc478187410d5e0bb43bd45418b622e4223bc2470d5d0b263a0877122162d8a0d8d289131505562a085eb167e11dc5a382c916a22d4c365848f0d9a097c4059585169a1bfc39a8155159e1ea44ef8d7d1922456c4ca899b1326113c1038211043208ec292852b189a3c0c5b88b830ef63ac418a831b08ea06c481141cb911e20fc6d1824c8363290c5008a7f20f235c454e8045051a12ec1ca85ad15ca368c594415596a22d3439a8b470dfe2d4c5218a0114fe0d1c2f78b1b0f4a26544cd899d247232fc7818b71275e37643bd87791d622e4c22c831b063e14ac0f5821b110a222c44788fd172220fc41d824d090e05540e584050c2a04040d85585ab065612ac3c0c90b1956168118b4724d22b3c3d48995198a31345218a7f1d0a412457c90291b1216342af53898346076a2a0c4770a824de42a08477059217ac40587c515e2468eac18e848a8315049c49583234554fe346858d0d15511e2aa833f022a54b42ed80bea34717ac164854110163a14a2347898f4e26546268cbf1afa561434545418f1215048d1953eab0b2f142c651a38bde2ef439091a32b0a359479155858f822a5aa9fc5410f120b24a9f557d957635c4544553f8bd61e944cf8827132a17bc4058e85221e35148b58b1121962ba2a92c4e70a9614543795289855a45ca742c5f3258e1f5a607c7c116711506944938905921504a9284770d9a1b2c944804528564e9c3e285f31d0a4b1c37f8af28a8311dc16486cb0b7e54943669289274e0114a9f86ff0f5226544cd8cbf16e2303c3e28541258e2bcaa92c47705921b343659289274e17ac40587d70dfa50ac0228e85977a0afc3d48993133a3a146488d7d188238d42d6802f003a1f0459c8b230c261cc43be90ff0fc610248755289aa4a55f49449446ab0717d45b7558185c20b74146557f8c263432a9fc47705921b2c2df86cd008a1e94742c73d132a266c65f8f0316e21de42928c0f8e7a3a1460755258f1211dc16486cb0d9a17bc5de85eb057e54fcabe83ef05ba514cabf83950f4e26544cd8993189a33147818b711882309ca2a9524aaff01141469453191f08ec647557d859217ac40585f51a95549687687c514362bbc5748ad10d5e101c7358d0d04965492ab2c72105a60c9494686f92a93146c3b5553f859217ac4058bbd0bea0b846a555258a5254fa914c55524511e26164952527121e2493454038456500a0efc5bf0736037c0ef8f68aa4b17ac2f782c9101649a49d887c1066a2c542f98bbd1ac20304950551387f23c6a9c3c54b09752eb678b838f1cd21a140fc8baca5cb08ac03752298ab24b928d3c2b50409467e8138b968327064c0ca8362a21f1f145444b7582d64dca368c23503f207d48d342c9859211dc5a386d116ea2d4c2f785f31aea4e1a5bad2890da317ac36882c915f22cfc23b8b4716a617bc5de8b1b057e1e944ca8cbf270e443c6ec92290f4a267c413899d1c6a266c5b88a43140229fc3b7848f0d8e2adc9aa919f2a26075c1ee866116ea10faa89cd79172a20fc48e81d12a914e1e58d8af9159e0f64abe510f96a62c6c15f8af9168e443c914cc691615443e59f8b1b0f4a267c413899d1c6a264c5c18995189a2d1c5218a0114fe1dbc24786c7156e37d4572910f08c248bc9c38565153a081c0609408a21f443c87f81d707ba198421f850107fa2dd61ff8b74a21f0ccc65f883b12ee1c34927868d08b2081c12280a32a251b46164952505922d3423b8b4716a6290c5008a7f0ede17bc2f98bbd0bea17ac58d82bf167e1e944ca899b133a32fc6628c8916e238d46ec86d1159e41248878b0b0d8e2adc914821726aa11648cf95392a7b35e45ca835311fa2e4448e955b0c2a54f2368c2c916362d4c3d28995189a0cd436883d305aa0f2c25246d1859211dc5a383ad16360afc5a987a5132a313465f8dd9068e55fc19a815302e65604ab286d0ab030d1c3d2899f104e267471a899b16e20afc1d68a43140229fc3b7848f0d8e2adc9aa919f2b02075c0c4843f01820fe4a6e55819af22e54815883f123a06bcaad519f8e921ab4284919eaaff280453f91e707cd54963898bbd2a4a1e1c3eb557d959e1e9c4ca8c4d198a2f5c1a58b0b042e1b1c55b557b86820f4aa92c2ad205e549241ac8350d1d55e618483ce9f67315c7474715854a0f32331c7150eb63eca164c66305924e22abbce6906861e82164c47705921b1c33185ef0f4a4de44ca8c4d2aee1f045eb8b14aaef1f04582556988b2172a331c2c90cc655a2abac7132ae72ef42ec85db280f0fbc15694350f3a0f4a331c2c908ee198c2f786c7280d55a65de944706521c4c1f795688cc7198ca2b557187b210f2a03c7a5132a3134a0387c51ba555be04c80950cc1501e3898bbd07de0ca4156821f280e45cc4d1524b867a492aab6c0990126298c23f849eaad7094c02f5569855a45cc10f8990aacf0fa4115833506c155961159372aac7021c26b421f843e0aac1735561807e128292fc0d724bd555e26880a0a34f469ca61c4d10df1469e19a91a700dd501e1739173040e087c7048974a0a708ac17342c98592414c3899388a0a70b248299388a33f43fc873c657172a13fc48e955aa0a717bc164944708ee1b4416495610be6))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc60c8156a3371e944cf88271cda2f2485080a7233557c63cd8bbd0bba2702af6d5f924d136f66de87a4a2170fec7c54dbd82aa17bc2f286cb2bda36f4372c6e524d205545de85f30f9e1f4c1158271205e57c4045854b091a020c19c836706c2035c145910aabe308ac3fa9599a86e109a372d2692a5a3bdc3258bb5006a0ce405a8f170bce1b945de87d3045650da6dec993170626546628cbf02aa17bc2f286cb0daa1f642e895eb2be236f2444c3d92ae2222417583b69f5f566455c83fb1f5d56664ca8cc51f5e3624a3583fb204e172c56e8a1714a61632ac5c00f14a24c1c7c5893d122a00a44d1958b285136f64ca8cc50ba21f6436a95eb133e209c4c98d131706266c5b887ed0fea0fe4acc8427033e2ef43e78dbd0fa6020c0518faf857e26546628c27133e209c4c98d131706266c5b88f03189a2f248a682072bf62b1c5658a13157e2b0455c855f1f7e30648f586891f5d57ee4cf882717920afc4ca88af2ae20f6418a843f21420b9c0c18299076e466e0af887110e6214c40d89931706266c5b88995189a550cafd85cb208e118440c919b15b957ee5898b11245e0352acccc272bf522266138bc9229a39b44448ac714262afc5608ab91f7e30648f5959906e122267368bc92ae20f6421f90a1076e060c0f6829f1152229c451883b111222c410e83230e121a2c230845714462c344978ad4abf70fe45de87cf0fa650dc103914cab173064ac5514d979236245638a13157e2b0455c914d186d57c6a968ef72b2603bc5da83f9011a0dc456d8add15aa285c5298ab920ba409c1ec8a87214216c406494430dfa54faaf6c1550bde179436587ed0fea108c21295ed2be257e65de87d32bef08aca4b55f1932a1b543ec85d12bd61fd4212842307f21fb44ca8cc5189a2ef43e78dbd057e57c484e800f2beb3624a14893d122a00a446f95f39452268aaf8c995115e13ec26980870bce1bdc051815305320edcaf7899f104e265462683d907ba2b1c5278a13158a2afc4e88ac11f7e158441b8b9510a6034c0ec8e270886185418d8b62abdf0f6456555edaa5a045453a8381010e1a0c78b55eb998a313465f8af113b2295c5748abb0f9a3efc9559027103557a61c8811aa66b1e743409334abcf2d247f18ab0abcb2bd45738aeb13c62bcaaf1c87d03b557862f3943d27813dc63b08f70a50f147c94346e9816a56f437455df8916135c94252cf8b924b3aaeecaa323822b42aedc22d203d4fae24493eaa95752ac57a873515e557663ce869706c156de33f95b6813f2a8450b8a53013e2b7aaebc4d313810af680f86a7057a0b9aaead5d10fe1574e2418be0aba30c442aa95932a5a2fcc9438a74ab9f5294085833304f557160db81c1029d562e22c8a2918da0ebc7764dc9aa5a29f46fd45e582aa1794ae395c50bca1ae40aa8dc90c7e18b45c7875f0e461fe46fc8bbd0be60b74ac555cdab922b8aae5c47f2b9337d45d88ddcab8b17940aa95c52b8f1fe43c655c58bca1ae40aa8dc90c7e190431d862d0e461fe46fc8bbd0be60b742a387a50f2a266cae1cb712b3d37262f286b929b6055439185eb0ff24fd46fc8be5177a17cc2fa82dd05c2151c35387950f361d7c7a68dc9287152dea5b8a9eab8306b48fb55bf836e109aadec4eb0bcd56eea81836f15a90f7e6c483df148a40a4104904a857b1a0415e55b98cfe4e94adbc6f501021a9a2f2c1551f4a1792adac41f265156c65de872b1f1917962f2815515ee56c4ada9329171d56d69fa9392ab6317940aa8af72b622e3c3f593932b670c242ec85f0ab6305549ca93f58ff24fd2ad7c61516d556b66fa8ae2ab57109421193bd2135055e4448156ab4f1f240a1558f8676563aad2c3f90fe555b6ab68a5aab3304045cb558f883a4bcc94d553d802224f22f2c1550bca3e965de872b07de37e264fc63b193e56626e9d5a5160517962f581551f4a17946e9848f0d8e563c303863b0f4a265466285ef0ede2ef415f90672b4e54f2ad4c7c9168154f63d2899d1c6a51bc4c98d1313362dc46448995189a32fc57889d914362bcc5778aeb282a2ba45518abb21fe118422c8bc518324d54a9e558f82aa3e945f28dd3193e17945de9067057e1b1c2f787a5132a33143f68f4d0e661d7c1fc958f2b4f1f245648ab11f762d02ac7c7a5133e209c4c98d1313362dc44ca8c4d13b2286c52b8af315d6050c5748aa3157647ac0cf8c1926aa3bfc8254c9f8aaa563ca9693bd1e9a1d7c64f55a1ab424e2aad2cd2b1641568e5148d88ab431f248fd559f8e661d7c008800f260e340c4ba4dd38bde1e944ca8c4d0bca374aacecb031a062c82acdcb0d1a062beaa1cd4391bf5374e6e987c916822c545eb8b049ba7374c57855998aaa18ecac793bd1e9a1d7cac99516ab2f108c3f755938c7607040de95930bcd56560ec8066ab2754b4a8c45e58e261792ac8c41f173602122f2c5e50d8e05543ab8fa50bd64ef45de85f30652562e2a38794a7eb1d5c3f64fa58ff20552485c79b02e6242c8b945e5ab161e9c4ca8cc50bca2ef26dec6830dea1bcc1008dbc8bcb05543ab902f0bca1fe49de87ed0fde19042ec93e914a2003c0a18fa51f7624f22f2c1550eae40bc15686f50dee134c2f283f9083e1074210800f27e917962f28f4cab1f18ec3f6558d96e22e0c689914d88b24532ac5c1550ff2) (ReplayFast.packedGroup 6 0x5542f281570bd624bca6d8277070228a42f785f50be60e9436994db02aa1fd48a6854b03164fb46fd418b82aa1fd437484d7091a179c9678f37037a062c0f184b7029528a65de872f0bea17cca5b94290fda50e419787d3057a4fdc7834381977a1cbca6d86c1045a1a9c3f687f50fa60fe4a1b82bd062a0a24aec87a51946266caf288e516e255c49cc427782aa3bdc2f985f504ee1b4ca968381229a37221c0cef7022a0e045f3803484ef1fb43e987cf177a3bdca6d822d0d4e5214a1b879d0d02545415e93db051209dc2c48388925f17943668157125e15642a8879f14512f462ac93b32a1528a612f8bbd0bea28a411583f326e528a69f88a2906d636da497d5a30bca055c5e886cb02aa17bc5de85f30bea0afcaf9892e94531e944ca8c4d27e24f3c51455f3a50e3722ad1c36b0bca1b3412f81570bde2ef49f88db707e657da6dbc7a5132a33146268db70f92007c5a08a73146e2b24ad18b14abd732dc3e494e0abbb2cec58b8acb207a2a62ad2caf124722bd25e8cbd10bca1b345de83f30456525c15f85ef02ae0554a42892f925e4fc2a72c56115d124bea7287c90f4a264c6898b8313362dc400f8b4114e628dc58a8b2315be116449754e58f4a264c689899b16e22654626801f15e2286c57a8a5715de2ba45798ad115d61bfc22c87351cd60bb45c98c1920f22f8430a857ca90b2ef43f68ef72b161f3cacc53cfa79e0fec7d7c7c915bd2f460aa8bd11f5d4ff65118a5f161a3bb456a53cfa7e2430c1ec93fca29b022c9e74faf8bea17cc5de85ef0bca055c36581550ba2453404694291b924fc43d38995197e313466294e521863ebc1ec87d32b4a4ff63d3899f104e10fc5e48995198a36249fe90a0a853108c3fa514d8bea17cc2f785e50d9a097c0ab8155229a50e4a5b958b27e217bc3d38995197e313466294e5177a17447d783d70fa61fcc86187c90f4e26546628d8916820844a424faf8f4e266c5b88faf28522b245658ac1090a3ac2ac5d5931ded53965788a1b15ea295c5748af315761bfc5e290272a7d52de21287f4a29b2ef42f785e502ae05542e8808b09f6453421387f31dee1f4c9f894298f4e26546268a29003e264c5c18faf158e293c5098abf15722b0422c835c9f5f1e9c4ca8c4d1452267c4138cc507b24284a14946b07fe3ebaa14cd8907b22f2421f93fd8f92060c5a08a372b0e2c52514c01f15e2286c57a8a5715d22bcc55d8a29247145362f281570d9a097c2f7836b1b6e05543fa83f90fda1f4c5de93f70f421a1410181f905ce0c543d2899f104e1f248a6523b958e29c491d8acaa29b55c45644db795e2276450d8af515d22bcc55d87350f521bfc91c899513360bb492782111922412422c8db682af17940ab86cd0e3219fca6d86a72a3e26f437c85dd0bca055c36681550cfe1c647b894db0d4e081ca8f89bd0dea1d8c3d38995198a22244cd8c890f424cb47108993170626546628d89296d388657a8dbd95460c84aee488994a236240a1415782ae536c1d7d5db1779055e2f581551b7a1d8c3b081570aa21e944ca8cc50ab21e7c3cd8bbd0bea177439086f9287a020416b89370106237c9b98a511c4236220abc1551b7a1d8c3b085e50bde2ef415f872102ae49a4afc83af0f4a264c6898b8313362dc42f286cb02aa1d843b1864b081a1ccc4449105a7a61bacaf04889801e442ca1493071f1624f44d1891511be1abc1b8845918322f82206d52d081a044c53a43af8e662bc44ec8a1b15ea295c5778ae902862b443d2819f132a266c4ce8c91189a2dc471a824904961ab483c852b0a12195a0abcbbd0e4217d42f781551b7a1d8c3b087330bca1b2c12f86d50fb217441d795d51a961e941eb8995220a57ac3d28995198a309c4c98d1313362dc462682bf0daa1744a72819f02ae2b1c5278a13157e2b0455c86af183239ac8a641578f4a26546628c2713362dc47818c4d1b124ff40ab946b28da0fec2e590ed15ba285c5144157a1421e944cf88271326344c5c1899b16e226544578cc5189a32fc21f8157111153963d289931a262e0c4cd8b71132a31347ba958aa90b42843d2899f104e264c6898b8313362dc44ca88af198a313465f83f9084e10fc444819f02af060c0ab53fd93ae1aba882c7a5132a331462687f1084a42749cf800f2bea050a206c0352a590ebe3e98bbd0e4217bc0aa8dbd0ec61d8436a85e50fb217441d787a5132a3134af59105081a51ac1fd83ff15723ebe5e28fae881b1e944ca8cc5184e267c41389931a26266c5b88f03115e313415f8733081a2f245638acb14262b1455f8ac114a22ae4357901b183247ac0cf824b172d44162f787a5132a33140aa87e70bea1d8c3b083b50f420cf419f89511b124cb400e8e218f4a26546269429127a245401495f2881b55c41ec8d89062a081c17382990dde44141db43b58f3a1bac9fe827a875f1f4c6de8155177a1c8415f85ef0ec61d8439985e50d961b543ec85d12a5a03bc53a819f0226045c08680350f4e07a410f89951336264c18a8c4d198a22bcaf58f031706309c8cd8371081a0dcca35946d075e0ed41d994e5005e43b43bf8e212909466e56a8ab91ae22a1a6ded5f11b794536125907882af1e944ca8cc5184e267c41389931a262e0c4cd8b71189a45345e4843d1cda466c5638acb14262afc560821b0636)) (q (ReplayFast.packedGroup 6 0x4b6c74151458f8a2ada68fd3c30e161c2482782431bea3f2c1fd88c71196233446483dd197e2dc471a88e51a3e3374aa18f971cf22f245ca850b0591413e3e28ae4938b49a4aec83331fb61e6c2ac9145138a1c7c5b787d1209e0d8c0f980df1e49576640195d1a0ce2ef2ad1c321198d566605880e8ab27261c3bf52b18fe21fb452a8425256156365d88bd8a79f15549e780a8ab17003c49e530d8b364c3401a553da8a62d42a94cb1716862f6c583550b861a0972a72cb430e7a2d1aa5bcb1b1c922a72a55cb171c922a62a1cc083010e0214a1c5485866e3cd43d081ff2b01513e3f887ed229a28f29c3c039010e4e1aa0bd42b0e6a2d32a0ac0112775335e66b86ac992b0cdc64a4dc18cfe1a9c11882292506134ca0a93ad1b820212a0ac76b2b6d4fc65d38d0316194fbe01a8c0a9e7b0e4c79e53cf9c3e1ebc3f88c250fda564c52e83112a2d4e66a308a14a66b1f145a8440d88be2c2a12cc6cf0aaa02a42d58591091234e4a968fdb0c961e845f3840d04b2518437586f108520c4c19882db05ba0d9a967c4250ece29d460551458666505c605914503824e9421652cb801e54f2958c761028549ee6578df482a3038c1cf85bb02a145de55488d11581457e2e08fd499d7117c1b183610182081c675510583e600da70fc5551c3e16527edc3930c960ccca5e94b29e7b42149014f3787b22342783cc031f2d10462088ae89983169c2aa8cc11c3f164485c8be69bf73f6c5a34dc9962a1d1c58d4db795f62b54ae58aa6984b1fb461287f082af2f9484d40a982ae02a49ca4c25a50e28f25f3d27b0bcd1a5e11682e6876b14cc39a8a7b13fa2c9c681847f12d22e9c4878e35130e127c8649483268619821d7cbb1276d02a605494db02ae2bdc2f28b4f02aa19fc38c8f710d4e547c56683d9075e1b4c55a89bd1f961bd437c8ae30ec61344a94909b091a109499687f10f421fec2a885592a4a264496781f302160e3215dc251289e0aec96540a982ae4e540ab80a90ab226440b2cbbd0bba1c84a1e40a982ae059405492690f9e3092054c0a902ae05940aa87630ec2426c2f286cd159a2f9c5938af7159a0f645a28a7b147e27f42f78b19076a2b8c1fd86968153055c0b286fd015230960aa87610ec6426c8828bbc8153055c0b281550ec61d8484d85e50d9a2d3c5668be70151238618d824b1c3e10f21d2cc0311c102a65938af7159a0f645a287090e161b5453d8a3f13fa17442f78b19076a2b8c1fd86e5074a02a4344831b22ee157a1dac5f50ec61d8484d8425076a4cb43d04be782ca1794365815715ee0554ae8952d021a4bac2f7811715362cf458c8ae314530fec82e416582ae2bdc0b29392925f1584446c0d12b0d2226446821a82cb57c40b246e581fe03248af46979c8e032444445b18d161a34ac3834c82eb4fbca9f40a987f6391c1d280d10b1a35e405488a3058505965de8721205e0afc2fa815702aa17bc58c8b4515ee17945a78a7b147e27f42e881652bae4a34153829921362644a5b958b01462b8c34b8b2707f62b341ec8e4701a21b94054c3d907f64fbc2af868b12461c245c18c251af2372c05483b682cb2ef4390902f0bea17cc0ab81550bde2c648f78b3d168a179436586cd15ee29ec51f89fd0fda1fd44c887d307f2028c0ba8ae30d2e2b341ec905d153616c459381651113391c068953f27de1b962c683a48d2f05542f791ef0d961b94366416595c60fe48178b19167a2bdc53d8a3f13fa2b341ec905d153616c459383a5040e1a24a1b95990abe2ed40b2892d280a230c79e43a5869624ac45f958d117105d68f78b3d15ee57b4a5b9429159a426c0f1905d09a62a6c2f38395020e4e7479941578bca055c2f5892f29b605d43cd83a517a22ef425bc72f044e1a9a1d2c1750f3605542f5892f29b61fb41d28bbd0f9e08c435343a582aa05d43f685eb125e536c3d28995198a15643cd8bbd0f9e1a9c103822727664eb40418888857b2bd46bd8aa284ef53840c5c7c905d505d62f2827702ae05d4a5587a713262e0c25b41758be62ef42f2815703164d2c2f5892f02ea0ccc11883f306ce29f49ce85e682eb05542f281570bd624bca6d818b0bde09dc36985f30bea2ef415f872f2be61ccc3d38995133631346628f0316e205d43538207057a1f24197cd8915910af65748abb178a28a20bac27702aa17940ab85eb125e536c0c5934b0bde1b4c2f985f5177a0afc39795f30f4e267c413899b16e23c0c4ca8c4d0e661a5c53e85e702ea028c51482bd06220c3c99a42bd8d020cbc12b82bd266a0f5c1fc83a4971b1f245584a2993b2286c57a8a5715462bbc5748af315762baca0a94e51d623bfc88480d117190bae5778ae9157640f4544427782aa17940ab85eb125e1b0412f94db03164d2c3438bbd0be617d4397822d0d4e1e745148a7d0bce054c9ce827725620baa13bd41d04ed29f628d84d684ef097c0a98a7d04ee0fe413d4a29a50e577a25bc7c9096d23565708df5156512de56f8df515610e963e495e687032ce40ec8a9685d75794a3e83fb04ed0a7e117941c84ef1e9465189951336579446a88e5198a2dc49cc83d91b1255c473683b70f9207b4175821d053e228c442418b8bca055c0aa85eb125e09dca6d8bbd0e5e0e04514818b07e608c4353879d0d0257643fa83670752566406b80828317) (q (ReplayFast.packedGroup 6 0x587ea2c80810df158761d087b8ac370e7c87b56198cfe3b4a958d2b10fd9585e8758660ac2b0fec5435613874243dab08c7ff0f6d583e1c987b8ac0f11d429284b8a28f081c8a355f3a4f64b5aaeac20717fd568e02183db2225546617688caa7db15542d59517037a0704a8c85e6a5eb1094983520585c201ba8cfc0af031a03a27bac4b30af5238602593d11ca22bac5748aef15121f563098e0e8f072ba46db8b0c857713e4278879884b317bc054c5eb01520aec35e86b704b24f3c3fb8d3707ae330435f94db0fe22e043998bbd0faa0b8480f8fc10d4e28f4a278bd10f3a146c1b58be700420e64a55878311c121965758b0d233e2c7a3c1c78310ca3dd457748659eea21928cfd05d151d3dd6724945c90cb2bac5518ae710ca2a223c1cafb154e2c34a848a8d08fe1e0a470ca9f15822af45628a1d10cb11fc2998783807a335a15dc5eb25ea02a412c8b810fee1fc418883f90e661e0c36486c5279e0aeca278427176a067c0db85f5177a352c7ba93ed07ae0afc47083a110ca2bc45898b3720ba2a52432c86515d22c44acd8a8d12d6209c6cd48e187ae23845818b13166e2c8423f85331c8e0304af9803b19ad23861eb82bf240a2196b02958113ca298c5138afd15ae117c85a85330abe1c2443288e1125a11f4461919eab0357f44ee8a1f14b65844569542d91c2583a902cafb161a542456a959b08fe335c4b5803b103e4814ac053ed964a2c1c58b8bc316853dd65658abf158e2b0455e95fd15890aee05483970fee1fc421286c517020c442f98bbd1eea28f4b03851b27da179c3cd879f05762f427bacbbd0bea0c443b08b6f1a963dd402f800f13de0b84a164f259c922a4a3c1c0a904b21fdc97a87831e4a2e0436795d518ee1fc41888427033e513c1fc87330bea2ef46a582bf07ae3bd4b098aa31802568ab09cef518ee58344e68a0f14962a9c5578aad15422aa4b08c6e511c2391cb07c0d12c1e08447358c05980a0d2ab07c4b30d5a3b8c4b18611189a41b2b06cfcb06422b74b05c217198d4feeaf0879b0df131de5598af516862b2c63b88d49e4b09640548b810fee1e0c36792f50fe210947ea8bf3008e4ac451e851527f63c943da84baa9572bd456595ef29553c9612c80a90fee1fc43c18b8125ea1b3c7ea92b1147a146c2f996072baa0fe439993c51e4a58065788aa315764ccc57955ff96422b04554933316453c96a7a93ed0bce3c9411d96010d5e258c62695ff2c132b1c37f8ac8ac0f02eca1c5601a9ea4fb42f38f2504761abc4b18ba7189a261c9fc95ff8ac2033ca2e53f99af62a7a9e2d38d162d4ac63f8842506220fe49588761213a4e7c8a4800f128641744d14783a5ea02a412c8b810fee1fc418886c309524fd43c18be5174637e42f985f507ae4f142138bb5036e06f4a1c80eb2be61ed49fc55f38f76051c2e354398ab229f42f353c5a13a10949cf800f134624f44ba88d112754bd612c80a90fee576493485f31a8a35d497a9497289d4bd605482590fee57649348d4524b6513c6e0c393240535162f98bbd1aea0b8c3eb42598bd602a412c86bf0d7a1adca6d8d1f0aaa387c3da87af1a6e17cc66083d70bea2ef43ea82e1203e3f04353879d2872382ca5d804b15462b446938af29a3f1adc35f86bd1a3e54f49e8873d00962bac5518ae715de11fc299832113072ee44c1877e9a3f1adca6d93b10e323702660d2f51a6d09662f58cc104b202a468f93c50d921b1470f8bbd0f6a1ebc2d78d452b332c5ca67938ca78b02a46608259278a1b0c9e8804b15462b44a96d4bf2a794f160548d1f04b2387c2d79600a3f32b3c5858ab723c22a7268fc0a91a3e1b2436295ff2a79347e66080a923f21b0c68f95f2998317ac054952d072e1b246608259278a421470f87af177a35166a294a795e22b1c5a38b13166e2a54200905c9a8b3514a12cacf16162c6c59f8a9d27b3117c887c533019e07646664d45a93652a40248d4515ce2af4a53905d1515351639e845f216a1bf43eb9581047633744b18c4d0aca3514067910ea78b4f14054952d0d92566466052778e7a580cb02942508be14cc93b93d8ac0b2c045e18b1eac072bec5868b111a5a566aa96ccc10ede0dac12c80a90d9e123ca9685eb2bcd54b62aa952d0b5604545f385910a2e00e419e8f170d0630a2af3d3c528235044728804b27a2276452b8aeb15463004577873d0642184c5de892b1c1e3d5c15f8461106e20bc42e804104de226444b8c4d1882344c5e2877d02063a7a7eac5c31fa933060548cc10d8a54f2660c0a92be6579c054908504b23304b00d553009639445748aa315ce478454455f3815247e4af3c6c32a7947e62f5825923f2554aa01cacf161636fc55b51f9a7a2012c5758ae915ce47e45774259815217acaf982590d92500c6e2d5e72b323712af3d5e724d22014affd3c52b3356645948b0b16362cfcafec47f2bf714cc43255998e7a1f145758ae723522bbaa01c0a9073a1b2470f85f30bea2ef42d78d7528054a3e171928f2b320d8212cc259276157d65918e9f167145465a686ff1af6454434655f38152579eaec953c84b302a4aec825924d21ec4402953d138a347e68f8af9154652fc5684d1f9a3e577e59f8aad297e2b6a68fc6cf228a347c96dc7c5064228045218ae5297637d41ed83dd1196232478182ed11ca) (ReplayFast.packedGroup 6 0x2ba45778aeb15762be43d48613132a264c4ce8cbf189a33146208d131c6a3a7c2bd90ff090a40d450d8a5713b21b541408af10cfe22ac350428185024aac00180fd209540d620487530fc5238610f87d527ea1c4c3b7825927be503c84086d507b21ea44ca8cbf189a33146c48c23069a40a410380c920de1f145218a7f05022d1a3eac21f04b21f544ec8a5715ee2ba450d8aeb15e62aec3d489951336264c65f8c4d198a2dc45c18d130f822be43fc88e115a2409c6d18f2915e21c8c69b8bbd0abe0b849234f299f7e4aac60c8d79107e376e3a58a0584961aba470c7f917ca1fb48f1875f084a050a3ead4b121861e0c1ec87a9132a33146c4834d204e0324103825917821ea44ca8cc51846264c6898c4d197e1dbc88387c914e60a045a0872311561aa23c1c21f27250a1e3fc95ab23c50a067df92ab201e54fa10fc2590f06238450285eb0faa155410f92692c7a192c1408e1f0b5e1ecc7948bbd0fa640d493b828715d22a245738af1126e076422f85330672376a143c7c5050d49deaef899904560ce41b04ddb9bb6333281ac8e128a60a1a794d2690aaa57e47ed4287940a087c934825911c217ac3ea963d0502387c3d985af0f062c6c59f8b51168e2c2c22f8533153a076493487d3199a030497b8362850315542d585950f7a2f9c81084e71a9a130a10fc25911c228142f587d50f06087c70f89c50b5e529c140942d050e2ba45778a8915764f64573437b83b20d16067845f19990a1e3e282818f0609644708a050bd61f5410f89c51c3e16bca53942516a1087e2aa85eb0b5616543de87b717ce139c26883451a9a40d4977813b07460a1c1408bbd0fa61f3c10f82e729fe1bc405b8f16868b19fc38c90f31e2e02dc1bd81f706891f564708a050f064da43ea8259138a54f460bd27728ad271633f87190d42588435147d584b21f5479487d526d22384a2989c50f8a2bbc5758a8915a21cf43098c171a19271612c8a052c7a49a43c189c48fab4da43c18a0511c20964a08867f0e321a843518469040e54943ea963b0b8654f44de86f50df21ccc28d848d098200ec93c804b15de2bac5518ad10c260c846868c41112e09baa08c48f26d21e0c4708259289e58ecaa9953d00962a8ca969410a89f4da43eac7c515d22bbc5758a890faa2aeaa16d42d15e94da63c18a0511c20964a27963d26d20964502944f2c7a123cb128f29873e3ca2b1ec67f0e32547c35156258f062a74502944f24d223845a88b3f16362ca45a395a3138b0e4cafc89c4ab47076453f8a0115f2415c5728dcd01f2231c46688c9189a32dc4728fbf025e47ac21f92d72b45513e3c18a0504b24f44a27963b2c7a19fc38c9624ac7b1e0c470825927a2513c9b4963b87423ca29bdc79f0ab258ec8828223006a0e2292bcb29148629fc5a68b3f16a22c2c39a847f1efe14cc9bd8cd7174e184430a898729fa0c8418d9256ac771e6c4b34e3b8b2a38ec2cd435f88ea0d7ab1cd2d7153d3d9e3e88f671ae956065628a85157203e474f54b7961a2a346e68ad4a9572a1ca2ed5d30d5d4f1e2d58595278e1642a27cb1b27f62be29b4cb1b26d22d42a16c40127894fee54e962d159d4fb654e905d159d4da65a38b29167e57f458547378e6e2c6a958cb4315962a6458391e1156547e68fc8b469edb1bfc85a48e18f06096440195d9140a17ac72a8cb311a242ac7e488e091a3200c2f58e5511a2170c3db48d190061c4c3eb95d90bd6395465983d711a242043e294b69deb200c69b8723177a0b8416e8da726d21e6272ac5f30bea2ef45fc87d705ba38463cc8f6d0a8d28163c193b091a32bbc5758af915122184568478384b21fdc3dc88d10f0649a41c9944e8f071fdc12c87831f9228142f592b0940b1fdc3f88b810f0610945f982590f724bbc1cb8fc90f6e23449f683f90bd628f42e38515097a113c69e8d3707ae52ac5028ae915de2aec8198a88940b1fdc3f883f9296228145628a85153e4b5c73188e4940b4594a2e478384b21fdc3db88d127da1ee45c087f106220fe439987a31caa1d84213819f0be617d45de85eb0a96352c5b782bf07ae0b5c9fd86eb191a28141d085c318ee3bd43c18e1115e22bbcac08aea9c233844b068aa89c2358345579581155928162e393c51c2221945748abb140a2b42708d3c510ca4ef4b1d8a05158a38445424a05a11628143728e471526291c505942d15294ef69de8ad490cb219456053bd96222c3455f8a8d1b3632bc5ec4e558fee513c468cb810fee1fc418893f5277a58bc2f595d927ea12a412c87f70f6e1ee45c087f106220fe421381bd2c721e6caf58e550742170c3c188d115e22aec5688aa31c62117c57355eb8be61c8c64648d18f06430c1ec87c916822c144688ab09cab39545748aef15d62aec5448a2d15a13956b1d8e5506e257ac466563b95aa2ae456d905d150d39567958e5528ba0f6482e8a05163d3cae7958b0cac734ef49fa8ccea7db1fb461287f114ba1d8c9f656378fda1fc49de875f27d958d6a548b3eac672b6c6fa8aacac6308bca4b507f845241fa9f8c73d27e128160678a04ac5f10949cf8143001e1f244be4e1183b203e46e688c7119a313465b88830abe04bc2bf844f00763842b16c3d91c9158ae60c96299b462d8ab13c7c51651589635086a327ba08b41119282ac471d045b15621a7ba)))) (q (q (ReplayFast.packedGroup 6 0x2a92724cae115664df4ae446e58dca1fdc7ea884d1c2611fc77187330fde108c73791489c2725d452a908a92eb003c0088974909b39245a146e587b21fdc7909177109a3f2c3728aac909b0f647c58add154254546a783f90dfe1fbc3b194b48dcb3d5c1ec83fb1f961b9452589cd141e427c55782e90f9243a44268e130af545de3df9177291f2cdc7338b00a2ef523c8bb86d52b2239bc581559187f60f643728f57149a277452d8a1f109a22fc45c88c1198a2f545b88b831a26316c471955324ee58aa426d59107b20d341a5888d0422086442655918e123efc62b953ea91f2b745268ad2a2ef56a4526908b8f922c12790c347168631dc3df8e499cce2c1a432c6650c8218fc4688db70c0e1fdc4328d370be60f5c43287f71e4239243e491769e430d1c8f985c70d7a1f2479087190cfe3232432c7f7068e422c5928865260e0fe41fd87ef15ae1ccc3b190a92bfd422e3fb908b0f9258b48bbc94314aa2a5a845c3d929ce422cb168a951526291c50589432c2a2a1c17490e91dc615ec39f8931127232fc626881f2aa658a2874c48509064d9c46388c9197e31344729553291d36de58b940f161a181c3fb90e922ee4164a848afb08fe52045538db706423f24a6d89830e661cd43f78b1508461c64adb548187423b128bbc60721d21fdc5868b1322ee542457d847f277a520458a55858022268aa40c6410c7e17d42ec8bbd16de5144a1e9584a77b1cd46d5c6ff1b5545de7ea87bf28d6545455350e98fee0f645888347151a4ef40ec90a910625202854c3971e4a171c3dd4f258d9242a2468c6650c0e3c945758ae915de200c77a8af121d245dc54488d11cce2b9a8bbcaef1c1e2ba2874caf10c7e19040a1932907f2108c5688a2d151256acae78ae708be5302468c6c31faa2342792cf25068e012c40190ab0d8a234646893b09e4b3bd43329591068e3c94ad595cf21d22c8457e83d922ed43a630395910c7e19041ec95c314662cdc6e98b0313e229bc5578f57126224d449c847f189a33146888b71104e0d2c43c91190d6629146bc88b304c643a441f55c38ffa17cc2fa8bbd1cce151c5fc8aa51bf23eec16e88bf2b861e52792c6410c7e181c1ec96252c1a171c61d86c521163c946e98a95126233146ad4f25ac3a3c946b388b8ac4b2c7c9838a8f26520fe4819560d8d86422c247960d1e4a2cdcb10ce0f15293c961ec876f2c3a22e44608d1318b638d42bd946f090a3c947df916cac3b0f646ad8fbb150558363fe83d9215658343898757177a0ca43c8560d8f923c82800c31520015646ac8940e9deb200c35b8ef50f6d5646ac886b71dea30eaac8c6410c7e181c58995912b56573c5538fbb1a9e22fc37e8b711bf2567c2ec8bbd05ae1f242f88b14ab9f200c362961cab571b0c2e18c3aab23200c5888347151a07649de90ab154e3eec84c88c0a77b51ac9de5587978a54fa279c4f30a9519962f58664aaa73efc38e90d117291c76385871c8ccb087c57b83470cc954f64e28b44aa2b0f64b064a03808a280aa86d2fb2a1951ee199947aa567004c9594e0b8026382a9e4c63d27914d0e04a9342a65f071499754078e42501a9a3c39b268d505e3b79416a63f0cfc98f5219867e48626a1c5ef1a855446403906718b14d9e1b8810101fe4d9a815cbc9205516060eb8580a5ef025497b42658d2209924d6cd2b13594ff64f093fc9ce74b1c739538780664e1aa86c39b2b9d4ace959817a9cab17ac72a4e0b867e382aa6ec3352a194f6e9d993daa68700649a1532f81124cba9aed0f726b94a8603692a08ecb190c3b24f5d866a3d72967c311259d512e03694dca80b1e6ca025319a632052a7d1c0111f454a1631d92849fcf350c7f34d398f3e34e2331c0690cc54d463b19590a5ab1e6ca8a52178f3654428d2c33725a93e762a791a49a6b1a0c69a4507875a512a25bc681096d137626e85069e9f18c49a84e1589ba38522c5c335242d06ce0d98f9c85cb162c7a7405d85ca0172a98cb951af22d8ca96c477172154968848464a0f31c2c00187a5133e209c4ce8e351326344c4cd8f03132a313484b8615059241e41fe831b29ff1dfca2bc6550885513e16282cd1b0619543c05425a09a210c1078814a30f0ffc0e89186a8231e944ca8cc51b12081c4cf8827148a266c5b88cbf07b2428406880c9144e298c4f2927724b22c843c18bc0a4b34aaca9f82110e12412c6bc873f24b22e42837c095012e11123ead5310d511e0e38c906e8ccb1f5410f825916322cf456683d90f0619949b4c0d11c8d4bde0e886551ee94bbe30a8c6288ef1d0423b46658daa0f6458c85d102ea19fc38c86a30d42081c227834b0cca23020bacb4f07b22c645938a7b147e27f45a2817501920d3445f88b9118233145ea8b711a26316c4718c190ac62914977868d0e1649dc82652ef84321a24176904c82eb0f640ba88bf117223046628bd516e2344c62d88e32a7e30647df8a450e1635e441f92778e8222cc357417587b20d341a582190422561c426870902e921361ec8d79172a244c5c88483109a239452284cb12d21acc35688b310971cfc5b144cb9106212c2bd8611099521362418d17174e213460c84ca91c32d3c53d8a3f168a1bfca9f48ab9dce412a2a0c0c91f7e4aac108958700b635e448c85408fab087c12c876f0faa4fd438988e115ee) (ReplayFast.packedGroup 6 0x220c4728fbf0afe110c241831f2a610c965718b4f15ee27bc060884d15360c940228b0908fe117c4868a78864b2ef43e9822b06c20a5c1498337064a0972426c1d91b9a373c03342fd85be05d45668af70f922d2c04d8b45163219945a78b3d164e293458482fd109a0ec616f8175159a19945a795ed07620e444ad43b1abda2f0217ec2df168a2c9c0ba8acd15ee19945a78b3d0f922d2c04d8ae305fa2ad41d88b8f0dcb17645de87cf28a10ec657b8b1911a22a6c1cd80a918f90bf657183fb147e29ec19095ad1f961b9412188cb07621d0417e4c7d95ee234454d8b4f149a2c2451f8a7b13fa27bc02280c10ac2248c6268c031a2625242be857b183243fc977865701fe11d424185250a6254c425e870b089e35aa4adc2df0b9202a45a28b3d02ea2b345938b192bfa2c249348047066617d43e98c7d06ce53ac8cf85590bce134c4ad4c7d840e24ac22789d322e2130a5e0cbc124d20ccc5de87d306c20894a5e4bc1a4d20ccc9e58a1506c6235c3418d750fa2530a4f7d269177a1f4c9a2484d8fd218fc5c792fb0d9a21341c885c9008e256e24689d2909b4bec199838721464e62332c7f92ba10dfe33f90d885bf087c0ba82df15d62aec577837f2bb22bd43328f8f15f2325c39e9223191608ec0778c7d1d3d199610f863f0c82050c2119223061e2df21bfcaeb15de295c4ec821f0c0e2b44aec8af506fe2be439e84070fc626d468b8ba71d3e15ec242945c86ff576457a8ad1043e181c1bf8aa30cca2bc43fb8cc08ccb1fdc9348af30e6a175e37f914086ff2bbc1ce837f0fee3b121bfcaf515d62ba45788a4d15ce0cb63fb8e8a85bf05d42eb884d05be589c10f884d1f1e325c3328f91065a012c9118c8b04ae004c0ff81fb06fe3e1c06f928d27610cb6426821f1f1e325c8409223191608ec07786070afa24d45b887c519be57e474542df82ea175c426962702ea175c426907502ea175c426908105be347cb1e93b085bf0b7c0ba821f0bae199442690811f1e181c9e19335149a4514196895b073e4b6c37e942f0f3a1a0c50a80d71a49256e3e295a315390cb6a7b94170f82486c56f42df82ea175c332884d21020b7c4ad907485bf0e7410f8f8f1a3e08bc83f825d051e27bc196836105be1e748ab495b82ea087c2eb8665109a420499a8dc5091e2f043e28a9d2b462d1a426c665043e181c31f86410fee256c42687f715824c1c6a2842325f52136303863f0c821fdc4ad8f3b24d233046a28f251e2a2c044268f8117862cda6a2ccc10726496c6a292029e2b1fdcb078f2521522134a8684231e293cee303863f0c821fdc4ad8a5114aa430a4adc95b15822c7c5928ad724d233045918b210e6a384c37f8afd22823a2c554495b92b62b1493494889d170e7479d495b92b649a46608e8b24b63eba845ca9511a22b727d7d4931f5e23445238a0b1506250c17486e49d170e743dc86c9109a39bc8454c4597c22e4a4adca4f14262b2c5288ab905d21b9454f88d1150a1efca408abd149a2b1a468ce5b1c811b961908df5119623344648c8916e2220c4728c19135a369474546658cca57648404665843e18fc32095d914a223443af95b3218518b621188d08baf05d455f940f1622087c31f8641182e57643fb8b1724d2330458a8b130e6a1bfc31685d70846256c91145d795aa175c8a086c9154d18b65868afb2a1211fc9de45d7a8d631143dc8a8d296e0e744648aa711ca4b5a0bac6650dca2bdc0ba862d27bd05d63728b2715ee29ec4fe86650c0e4f7c1ec863f0c822e3c17481750f922d2c3b1867f0e32510c4c880a3219a2b8c1fd932311720d2c10387830bae1a9a991cb831a26368c1b7857b049212ca8bbc395264505d63728b19167a2bdc33285d127be45dc3038f570f9205d28bbcb8f0ebe1f245a590f7ab664ca2372c5eb0dc943a636487b692af356c54a489d913a2f623cbc7190f06020437a47918f2e255c3c84f15801e00444ba8a4d127936de6b88a9c982f003cac248d18ffa1d7c3f746e58cca181c1a388d10dca2bac57a8aef1b6e3c5457c90e906d60e6460b8d1f21ee27149d84c1795f22bbc57a8ae915d6181c5788c17149a2f04af350e98e7a295c4ec8ad1080e34344da88c91a2e368c1b783710af6092c12494649e2b2bd430385d10fb218fc32087f702860ba48748ad11faa29548fd8f15292143a65758ae921d22bc482c948123f62b9c5518edf926a11fc76f50e994ae286c5268ae70f7e2a8c1218bed1f0a1cd439f8f6d820239264408b629b6f2bbc57486071c1e2a22432d4211f751b9633288d11b6e181c1a386e5009621945e0962710ca04843e28b3f16a22c2c92b8a4d168e347c4e24bc18b8601143648fb10c9e070c0dc8f2c90cb0d1c3e293fa8dcb19944688db70c0e18fc32088650dca2c9498387f707b23924a408aa91f962b5c52a8bc09c931fdc9838b1f1642392456b8a551faa2c8c7098afc9c930f643fb9307163e3f2c55483a10f7e2bf4299845f106a081c7098b230ec61fbc03e8303051a00ec2508d11129a39da709c7351ed91b962e886e51c9249e43fb8fc92902536c8748e1308fe34ac77189390e66209c3f783f90846437c84f50e9a6fa3b8c39987c90fde2d24790c7192b7139261ec87f720b252047248f2108fe3b8c39987350fde52d438c84270cfe4e92790cad31f96)) (q (ReplayFast.packedGroup 6 0x24244838cbf189a300caa98cdf241a340a683cb9d119e345c5d38ce32ada30644f68b0b1d3e338466e80ef090608ec5f08e0515a527b623f8a7893133e1c6c78c99013e1e8c247898911ca252c4c38d1f1a0e184c39e8f5728de29844f6896f1391341e12f8c99140229fc54e80cf03b2460c30886151a0e1d045b1883f1056010c09888631f5f32fc62695529a0f18440ec8c9920363cec3858faf07ca341a7d7c1d9019e2e54416804323ea04c279dc77b06363cea4b7d03d224e15f2263c9871932505c87684c70c261f047ab89f514c1131e4c3941721da406c4b78c9914022d3437f84c693131e8c0548b9d1a2e338c68f8faf0c263a7c39e80ef1a2e2e9c60c86ad0d5e08ec70290811f9e26248765081974e4994a554e05867638127d7d2651539363e7c3809f13de1e8c05493831b1e2acc10b8faf1a5642b45ff4faf96764e0c7ab8a7713f22d447d788e5129626d43e08b4920121f8c840918f201e138c3985081842e3a3c5d2895512ba257c1f18d1318b62284461857b1f7e39f43558b95244e4d6a7d7c21714ee27e45ce8c2b113622f44648d17174e1a3c7df823f1d3e1d0c22c80cf01de3c0494e8a9915c220b41cc833b00820e2411d935a9b1f27bc04f8f8716764e0c7ab8a7713f2097c7d7894b21024df4583857b08be3ff44988935197e3134688868b17fe363c24e82cd243942064f7809f27062cec68f907f975e2a62804c3f9255a533a7d7cd171a562c1c93286c92c762a627c3c9ef013e1e8c0548b0d13c2297c5118b1116262c6c58b86130e7a580c2478f87154e538c1908f910e163ebc4728987136a1dfc3be903521d6075c9954faf8e7a3e44385870906422e7444d8ba70d1e0c746708743088e118c47b88fb107e016c20583e5198d3e468a98e8e9f0f2c5c39e861314be278436487c1162a2ddc4da8d8111922e9c670874319ba120c11d8f0115aa0cec1cb87bd070a0e242e1841901de2a3497f8f1583b200ec0974f01880e4d9a5bbcd0d0fc62b54131c3f92559027e4f787a301521fdc74286fd2b06027c5a08b1316422cdc5638b430e6a2ddc5818263155e35ec4c38ba70d5e3c04a9b42638fee3c943df8add1e2a2a5204fc7a301521fdc74295830dfa27bc1d6809f159229c452789d115822afc5628acb10662af47c38a9f27f20c848a08987131e2ae45ce8d81174e209c7ea868d1bb226ac3578a8504c636d483e83e69f0f29c44198abd159627445098a4f15923c943df8ab9150a07647c3894b130e48ec3bc831f06363e3e0ec92ef21d6033493f85609f0f03e45ce8d811a2e2e9c34580671c82137c3578459018a56ba04fc7a301521fdc74295830dfa27bc2e8809e9e0308ec19d841d1faa3c04639ce692199027e13c8c730fee027c5318a27164a2c8c70992b515fa57fc99987bf151e49944a589870ef61de418d852b1e770764067916b0cb6218c81e8131035a4c0a04fcc73075a3e1c472894b12de261c04f8f3a9e2b3e3c71f409f8fee3e447d7809f154a2c1439a9332813f41d464c92ef1e2a3f5480483e307ca41fc04f90eb2a322eea83fc01f13aa38c44e650759d061de439a8ab0a01341bc751831f06360c844e6900915613ebe3fb8fae9f970c6c3bd4f919f2239ba64cc031005a00bc64c4fafabfa4bbc78a87bf13ba287c52d8faf16093c569778fcb124624a46018bd505da550c671871d20ea076478a8660a0eb291c54b90098e6a37143bc4fcb98fe35c45238a9714163ebe39a877b0ef20c7c18d8dc49e771fdc79d8b489f23181c419873317013e3e5168e5f8c0e397a79dcbdb1e762acc747895512ba257c6018d1318b6230c8688ab314ee28ec4fc94f308c230649aa929d16c624740e886150a6e196279dd5291e763c943df892d15c22a6443580f920793e1e5ce8c2b119e345c86887f71d1e1a2c883868d1ae22f142c6956d14961efc5234f3b9ae254a43df8a9898e71fdc58689e114462c4458b8b150e6a31cca7a88e51296261c3bd8779063e0c6ca8487bf151a3c560ec92ef0cb643ac30383e523121fc2639cba7119236045868b1114be278458a8f7f0e6a3ac45c98afb29ea12142418f250f7e2b545468da316d607640618066898f1dec3bc831f063614ac6e286151eae3b8c41d805b090622a448c84c70dbe0a740f780030d5e31cca9f4dc58a561cd45b190eb114a23b40688f5721a235ac26e89230dbe300c0f78b929a8b4d441a181732425349620f93ab0842562a68fc5c30d9249721e4c3c90ded072e35686af178212140e588f698fb107cac44bc19a061ab480d848308c5298677184851296261c4da8f27206a1df441f90091af127be3d180a912b7200cad8490d86760e1c530838c909b232468b8da306de0dc4a33857a876b22341a542df8b7a27aa054c2df15ee02a49ef43b1845e41fc18042fd8e32547cb1e8175a9b61a9a054c2df02ea2b3457b82fd198202a45c787c90dca2d2a054c2df02ea2b3457b82fd015258f49c94325876a2c22180c29705260c0412e42fd85be05d45668b1915ee199459e8b27168a1f245a5809b05fa181c308861501520ec45a78af7147e29ec4fe8ae3064a2ad4ad68fcb118e232c1ee83db189a2dc47df8e79172a588a192caf715c60fec5a78a3f14f627f4192839b153607646e680f9109a231c46588cd119203140668c4d16e2) (q (ReplayFast.packedGroup 6 0x3bd4766ca7f148628045a88ddf29f93a7e1d08121091e1afc3d180a906764dec67f8ef524ad219e0d8809f04be158c4da894b0f4602a4433812104c63b344918c031a263a7c89b4f0590e6058274fd1070c263a7c3be857b1f9e40d43f18485080e4362766c7a30152027c0d88563129626d4433826307423c1478086130fc60fe4766893516e21abc11d91452c262b4a8a2c33b0709449e68f8b069d9b1e8c05482631e02184c81a877d0242441c8938969121e3b3474f857b090a20e442f8bc5020544deb098b0aa24f441c090825f1e0a3c043098e9f0efa15ec7e79035090a436603d88390d5e225442f824d0006040a782d6132afe2c2a6c5cddf0efd219e12f82631032033c0ec8d8b124624b46018d1310d6230c8ab910710ce40f409880f3008620ac5c886af03d639f26c5cd7110332a7430987c10fc62a5c203867f13de2a1a2b1c1b1013e1e8c0549153224e20645678d17158a184c6958abd13a2284c527876f174e1a1c6c58a9f0ac648745424563974e3bfc1908d170c2615ec24184851a563a7c44d8c2b03b203cc8f88f0506b6002413681250ac5362e68b8ac50c2634ac55e86bd0af611d474f80ef174e43646c59580a1b30e8402285c31e5a44dc26081e508d2022c2a54f01961649e45724819903221363d18279015120665d381b122a6449c04f884d1a061a1c9328f0121b22062109c82b1af20104109826e9d9b55b493c8a5290332e9c8c48eff0642345c8838c2b18fe226c343855f178a455c9068ecd1722206402881d11056217c020810304da137c1ad50d98d0e49947808d17220e30ac63f8ba70abe2f148ab920d00a214c48849171131a2adc71a87309e0330ac63f8a9d148e2a0c30990d8909b2e9c68187a30152027c0d891271e022e9c68b884d24f22c2c8a28e9e909b027c0d891270f4602a4780884d1a3e2b4a426cc2b18fe2e9c4678e6b2c2655b45858613080e2132780cc2b1ae230ac63f8ba71a2e232454e8a470c263a7c2bd80ef090a120c7808d8b150d487693c94b89f3311fc7cc4ecd972223dc00495250a623b344c65213889e1272906c68700123bfc7359189954a49e4550515789061ab28a9c09f22ae06c48938d17119230ac04f8c7f22a646228fac6b706fd46260d88c2b013e3bd46b88a98a2e32e9c77f88c90486368c35a836f080612ca8abcef51595454e77a8a7716a24e0c695857b160e121424192791e022b828a2c0ef1b15449e04f87a304c602a27c3c64116ef10843f841b1813e1e8c05481b11f0e26d48a28b1116ee449a7c3c09f03623e1c3d180a9228b1cf4893c26316352dde30987c116ee2c5288dcad52a0638b2782c5311e0a196a7c3c09f0f4602a40d8826316364fc457d911b1f0d362e6c58e04a2372c6c5d388c914be278493c8ad50e861ab42418f009f0f2c443098a8d03b2196c791894718822dda50ec77b1e2211124f7ce45072e48a2131c7f70f1906c677a8b16813f1e8c05489ef013e06c45278a1313a22b045628ac715962b3c83d86131dc6098c4a590ff14c1098e241848513a2293c68b8ba71d3e3374077823b17c22ae419d8e0507122a7c50e95471dfe47c4a9741b193de027c3d180a91f0e06c45a389f1146629bc5908b3726ea53945a18f5704c62abc86c89b5047e1df481a93b521d543661908f57185622f468b8ba70af63bfc86c89b713723c0c71a877b1e4e21e441d89770f821c3a86cc77d206a430e5e284b284c7430c4da87c11a1a1f8c5a0826315b9430e5908a6f13e2232468b8dd30af61b2424284831e022b741cb87bd0b865882856cddf104e110a4c4c6131dc6120c2428b9d1856345c5d3871d202e554c8688e9f2a8e3bfc41b8b6301fa20520eac1d50cb506c67c389ef013e06c44f28a63144e2c7c5948b250e7a2624854c533216a1c246838f3b9296261c3bf823f0c32185ca9d8dde847f26d44c3894b047e197a683c45f1cc526264f781b1164a027c594873d163e3e1c3d180a9131223944c389b51a0e57fc554832124361dfc56b833b2a960fe4a2b87e29a0f2c7c5948afd1312341c30b825f130e252c4728b250e7a289c53190a903ae0f943308d1f151e30f479d50a9963e2ca430b8619164a1cf480d8a2714c627946ef877f0ef6195438590eb1b1f10242214d07963e347c66fce0f151d26265928a6313ca2e7444d88bd0e3a262455482170642405c1379539172a20b473e804093132bf4364963b24ca2a3a11fc7e3086e1dfa0d8c7a3015209e46c78f87013e1e8c0548c991312341c0d886130e7a3d5c526823f129651bc53041b199be123c0d84d0798fe315c671423f973a226c671823f098f446c525423f974e337411d8d171d3e03bc46486130e7a3b8c24184851e0208fc9328aa115060cec1cc8388847f0c8411f41b199320eb42e88a0114fe2adc190823f11ca261c26386d51a0e184430a81b10e823922840d53b172906c6190877f0caa111422183d707f23c740d88bbc9a0f0c8411f894b042e32647ab8d070e821cfc8408e8f202e1c743b88b9529da197a840c95512be344c450857b0d5609a2683cf57064208fc4c38f9120361c2c926423f842e2e74615889b117a08fcaa9826f019e489a4c4cf871b1e326404f87a301522624683894b19be184c39e8f57149a51bc4ee8a6099bf32645008a7f161629344f686110c2a) (ReplayFast.packedGroup 6 0x3b8446551dda43a2b7a85bc84d04c6027c1d08d210d9242dc8e491dd0f3a1a140fc820323e218e431e8011177a176c3e987cf286e457290ecadd15b62b847098ad2a41b2b7456f86ff15c147c62aa85910b2a122c08687d3011a10bc1e651dd813e1554739d1f10f4134de5a38b3f16a22c2c7098b4c84c7213469b826326e134de7398681109a027c2d593e70be617d45de8d41258e321469b91730f5e0b5435450d98bea2ef46a08c85054b08b435442639ce61a043ce8263109a027c2aa8cbd02e6436430386390c7a003c906921d054a0e8c4f5935701de48a45678ae5156e2c2c54e8243007a033c8ee5229a01226d46c088c9244f47fc912c40706e10a962aa8681197a05cc86c86390c7a003c0849357054a416290ec1730aaa421408a8419017e0f3c0cc80eca41b027c4268e730aaa1a0465e817321b218e431e800f0d7e1edc152cbbd0fa60a948b951ff95722b6c81e8a86a01340248b8c7c129a943662aa85910b2a1ba428b85e69ce7027c2aa87a106860d04722826322e243642d585550be639cc69b87af08de3fea86cc09f0aaa43643d051f1868232f28d4ce77295946964b093b69a4f349c5a451718d7e44662fa8bbd190a08b43514e9f80fe179a426c09f0aaa21343258e9e909b027c2aa884d162e2c6c39e91a522e22a9c8f8921b1c8a2b52888c305052934a60878d28909b213404f91192221421619d9085021e0e647fb863923a60082888c55523e21e848d485ab222147c68d185550f3a47c40b987d3190e0f4caae890aa3e31a0c3ce8a39197a00dc49d898b010e00d404280830e7a1ecc1c49440a35346942aa87a1256247e41a18341207652fc49d51a5a34616bc2aa91111e2e1a0c65e810902e61f4c2ca8c872aba45ca88cc09f223245c28c4c5ab21d13cee29990b50e123cec61588bd0cd545c68d1809f22e221342aa91890f3a1a0c8d285ab197a05cc3e9917312160f3c159863d085d469604f884d23121a0c2aa8049234a1ecc65e8173190e122c3e985970b2245cc0e182b314e94696341879d22e215548d281730fa645cc48583cf134e0b4c31e93610519469665e8037010a1ebc97f5189a2e215543d0834122221ebc3d985ab00920c044d3823700d21c84a1a9565251a134ca8e8294a2e30cec91083970d0644dc3498173022a106c643915380fa0e2289bc035006e0e2288cc3a10b5e15543de86c922223c5c3418cbd021205cc2cb8c87091544462aa90d986820d0c65e50b78b5e1554842810f0c723c9e24585968bc31784a1a49ef956e245c54e46d1845e4e1204fc6d10f4602a404f833507da004c2fa8bbd044a249a368c6d113de1a143d180a9013e0cd488887a30152027c1f686d113de3c9c7c785df1175418eaef8b3aa01350ac3f14f8f866a53741e9806d00d2235ca834f278f4602a41f683351dea4e12368c09f2bb21b42088c41b0222322a368c09f0da21fdc93446d18f4602a404f86d10d063a7e19a83ed177a4a247af8037010a020c01a91fe8da327bc3d180a9013e3a7c15a8013066a0fb478d91a507a605ac5b7892728621b4274fc7a30152027c19a8e9f07da3c9c6f88361073e467c3d08c9d0ab24eb4041842e9e4f0cd477a823505c650c47af4ef584562ef274fd0cd006e4fba4f7c7a30152098c04f47258e4a3a424a8cd7b15490f061e0889690cf0cd41f5908f06c608c406f806e84c70cd466083ed04c6219c4a887cf0be617d45de951f124e423c2ac817322e61ec464e82a527e61aa24a8c3ed066a0e4ca9a48678cfe0bf20d8c6a704e21a8a04fc7a30152027c13181b11652027c3d180a91dea33f4426c67f0e321e343e98bbd055a50d4a1885e18bc20f4240cc67f0e32504c37a43bf888e157a0d8c7a30152027c1df81b0901f017c53a8f8b2076203a2b1c3e321d512ae68890b710850efe77a826309562d441df942a8957098c77a9417077f1c6413183be836306c44264431a2ba0ae20d8c7a30152027c1318563136a027c3d180a903622b3c30987c10fc655fc56483f9157219fc38c833b219a12acaab89508363027c40c8563136a261c3d180a90362219c29991a90efe0c8455b41b19032158c4da81b1013e1e8c0548867086226d4abf8ab70642290c5008b0b130e252c4728d7b0efe27bc54e81d916e648c47c749ef930e0c843bf85251af61bf44728da50d7a04842e189ef089e2ef474f82bf0caa2dcc2228f0187ca43aa74fc98706421dfc29890ed04863d5c2af89231252300c5c18c8922ae39ac1b99063042527be91286a909860b8416a84b722e600ca218c9b5130e252c47289ef1d3e184c55b8ae5153a4b5c6bd83211b6a0cec1fc86fd07ae0f3c1e6800d137a2ef4218838c9d3f383c4da8a9d150e1f043f1833b152e0fe4aa549efa1da1a1c09091891e0235ec19086130f821df481a8f270efe3d5c2958c9900f620fc4bb870f00a621e468d82129033027c3d180a9103227bc1318abd23522b3a4f7c09f0f4602a413189ee96e7100c18d844293df20642b189b5013e1e8c0548acf0c261f043f18ac9080e19fc68f89ef1571219e77a8b5127061f043f190091691206604f81b10ac626d44c387a30152219c74f826310322dcc6b84e9f8f4602a41318e9e9f9f14cc6c54e9f96e643448d4847f091e3a7c5728d0312d225ac4878883103e44646958da30c22))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ce34092749ca355e41e94e3b8b2a0424a828e7292b7256c01b4e378f321e3c182832a9c0b1a044d14dc18aaa4f942f34d3787ae20d2690c3412189341e40190aa882308ec1038290828b15542c8859521723a7a01bc145006e104469090631a0e2be482b8b5115ca2adcaf98a9c89df130425f84ef0a9534862088037028a027c2aa85af1a0e2be49e88b5115ca2adca5d94f71bea0c8412183d70c96232c6448b710d6609a423a8207288a4d3a683c411006e051410f860718ce26d44648d0711ab235457a4d078e7a1f1465acaa324362b424b2c39f1a41104601b8145043e181c04f855512ca16ac6508bad2b3232d463389b51376360445e88c9174e209c645841119c211d42cb80ef244d32d657c905716364fb459f4c8b95de2c445498ac507b2356a208c411151a2afc6cd8ae8843b221410e4c67a8aa1f14a2487e2975b1b24536c3a11a41269e35f839d076125960a293b1028a58d40a28a6d12ca087c12f80370c0e269c57c9057163628045218a7f16a22b9454e8b0b168e076422f85330cbe252c4a98b9d1192233c413868b06e229e421f84430e1203d423e83dd1bbd29b635f89c492cb051410f80370c0e027c2d783a11ef625949d8498b966e2cec5808d7f1671259612f855512ca192c5368b1b167e2d445858b471cee252c4678a7908ea165c084898a94db52a44d3d49b28a61f1439e8ae715e22b4422f85331a1a08fc85a89b9119e1c243858e35134e12824b2c96515f2415c58d8b3f1402290c53f8b5115ca2c2c5678b4714da1cfc5d688c9119e0dbc3558a78975b0f64472894b148a10f47fe90ff1bbd29b61ec8b0b08be20d410c8b51167e14cc85a87091a0e23944a589871b32291487f8ecd268611f466b4965a296526ca2987c512c9269e9a1865e92cb1cf44ec8a1b14ae2b9c8548af0909b58e454246518ca2302a388cae71fea2a8a328c07d19150d1602f92fe806f05149d8809f028a15541a285ab08e61c447ed93d1013e15541a285ab08e6051410f87111fb618f479a8037294e50b4a4e884d0ca21bf42fa8bbd0bb203b4a1e94471979213604f83450b56051410f863d1e6a11cc01b85550e223f6ca1680470c0e1cf40258a8903b2274c23a86ad213225a2328c73d1ca2012c7c88aa2806f043c1cc86511c16095401b47118aaa19fc78b90cd067a32f2239c3971e250d160a2821f0c0e027c2aa834508e63f6c367871107323482388c7110e6f47e458d4711a94e50b40258aef15ce2a8c91a8a8888e7027c0a2821f0c7a18e41cb84730b0e55ac328c38907160cf419f8085085911ce1cb809f028a0d1410f86390c0e155479a825308e61944325833318ba045489b4651a94e194457c8b1b167e2d4454e8b0b159e0f640ec85331ab6197c71a88c08ca350b4a4d914b0f8a276450d8a5715ce2aec544873d019e3cea239c10f1e4d0d1610f86390cfe1c642ec94c485a7066c0764263872e3b120a2c84d013e15541319577028a16bc2d5896528560d142eb82d30e6e53ec831921b175a2acc7098aa485a7027c2d585af05a6181c80489b91c6a269a1a2c84d04c6027c2aa9577028a16ac4b285af0ca211cc9b88f8f013e1554722942b2aee29b438880ef0b3638ec24585e7010e05ac2f981f92a0e0d12388d42b013e319c59d8aad16022ce422f871098cf2eb46338b0715322acc0ec803d025e218c65f8bff040e085c79e8aca98cf1bfc7098951154a261c9998b9d157a1a341038f3c975b2d245828a9715623fbc22f949f1fe9254637f8e1312a129b659b8b43155e2a54581803d03b214cc7fa8cd7130e11d46c093b90b35269e3e084f796720e047f7865e85a7027c2d585af0aaa55dc2f985f5177a13dc96380e908ea0b4a4b2cd37163513dea1586ad196a1f0427b45d7a3ba2b5227bcb3907023fbc33042d38b5e16ac02493e50b36046404481c107a253a4a2589a705a6097471b4473872e29b427b84730c7218f42c3805f1c0913de2d5858909163814128808688e70e5c53685551c8a0cec2d5859b022e29d423984cd258e021c101934c88e7148c2f9854c828b2134131809f0aaa3b840a284730c0e18f408c859708ea2594a7d84f70bad259627b8b1b16a22a7469b941719421ab4567916b12c513dea15900912ca26d2239c5550b2a01fc08c85e70116319a0a2cee104c62134328809f0aaa0cec7228bad1ed63cd420c81450b1e11cc5a38b51156e2d34a0b933322a22b3c1038dc088e7027c79a8639008e3e3c84289d30f623a1427984bb09ee11ca0a2c14503fe0e32842c4190676451411d8307079a0f5c3e0942b07021abc1d291aa9f1f181c9bc87c116722d245828a97246a2ac27b5c5551c8a0cec7b58cbd03fe080c7c7848923a654841e682dd06613e3e2aa859506761b3c3db87bd0fa60df41e64bad813e0cec7708263109a0e5c3de86c926e22eb469b4f358c7218f400893c894db0cec20c8a6c975b2eb49bc83458f822ce45648b0507022a5c7f783449dc32134131809f0aaa42dc84294fb1dc23cd42ebcb5115ca2adc5a694170bad3cd68428555243a47c41f68f350bb63e3a90ec39f23e353eca1591f10f82486c5584ee1997a48747708f3587da3cd290ec39f1dc33b845678b51156e2d34a0b93329dc350ac77091f195722b7c570933315413b8620385910b2a11d407783712856) (ReplayFast.packedGroup 6 0x2e4c5e08d7b0ef648f447d831f11114e2e3d2899d1c6a51bc4c98d1313362dc47818995197e262c6e9938b19c6511c2bd857d21fe376460c937d09061bfc39a8b931af61dec91e8be1138f0c7c4e3537ba6f6197a714c5ef0c7638a4820cb65015135662418485229e09246d188f70966549482049198e6a3b8c241848514f627f449889630afa2e4c077823b17c235645714505969e2d1437f873514f627f465f896d11c21a746ec800300b620ec48c88a9053a1412714c63b275a123c2f786070ba220847148b3b164a2d2456587a9132a266c4c9899d16e22e0c68987c91c6a15ec2be8af5083e178c077863b164a120c24285ef13f228ec53b8b1705d2181c90e8ae117c2527c36e86aea43b0cec90e87a0a93f12146268f571b4603fc2598b6303e20834a4ecb95292747b432b4e298c762d949cb8b650bde5224a4586070f4a26544cd8993133a31345b88d131c6a31fc2bd910728de38a43038d130afa2e0c174949315e60f6424284832c5a461c850835d01920a6aa49c6071a2615f40778b93090a120c3e4823b17c22b44211838d285e0cfc49b5489a9622ba290ecf6b243a0e32a33c87725de01ea727c2070601208617490e7292a38a43d2899d1c6a51bc4c98d1313362dc44ca8cc5189a32fc4108b1513ea28dc5918b4115e60cbc86883d90a83150485048218f4a267471a946f13262e0c4cd8b711e06265465f945d10421e944ca8cc5189a32fc4c992391b76519c5138aeb111a393aa33cd13220e24ba873c7a5133a38d4a3789931a2626546268cbf05d2107c91d8b17147627e459d8b4915962d0c8d590d11f7e1a74873523b8f4a267471a946f1326344c4cd8b711e06265465f94671592284c4e88ac514e258245638ac124761abc80d9157177243fc242857d063e377c91e8d7901fa2e42a33c3ad0f4a267471a946f132a313465f87d928ce2c544fa8b4128ff4344926c71d1f7e4932a33c7a5133a38d4a3789931a262e0c4cd8b711e06265465f945d28ce27c4590857b0afa2e4c242848301de2f8411d8d5915b9519e3d2899d1c6a266c5b88995197e1bfc6dd869d1bb21a4422c904d163e4ad475893b521fe14ac6bc88fd090d413691c82110f4a265465f86ff0d22376434e8dbb075a264c689896d189a441c2bd857d111a43442c68d7901fa228c489904d053a1ce4282545d94462c445868b130dfe3a3c91c89df0e6a08440e5545587ae0d2a9d6c5ef0c76181c5b280a90f4a264c68995a097df542458b45058dbe14143454b65883e2ef42ed8b648bc71e7c2f18bef2759511e5868b171efe2beaa20cb011a562c7a4c5c98b162150de148823b19214fee9fd85e6a86310843fa4313808a0a4212ac42304aa0c4aa17c42304aa0cf41c644c7898e293aa16c445126724cc472542195de36d4544529f80ba4a7aa09c08b09a62a02a07c3a7051d4b6636092d8a807108c99253fb8a2e333a9e4d34b27913f061148fc08e2b107c38a53f98d4e081c63053f39dda1cd48ab53f188460e329f7c775088914162828e14a7db138432b53e78d9a011c25e53e58e6a2e4c3bd82c520054f7ea3f8ae6a79306f43fa501f8462407a0b7c16f0bcd4f0e33f821ea77b0e441c352478462491a113c681044e1a8a9dcc41f0fe94dee0e88dde855f0d0400882af27560f3288fd37b223e1e9c5a58b45156a4ccc566511f932a266c65f8f03223d4ed637f915aa73303741f453938682272a9c2d33d15614dd61909375130e37ac58491c515794dee5a78b43159647145595375973a32ac34687a7042e2b32424c8491f7530a66148be6a6c3075c21f43e9866a12941f482d507a5447ea9987790ef64fe4a34911f21ea2ab29a8c48d09dd4d3e006838ca69b003c019532b832e078a888d10b0285270e1a28767222101f68a6842700fa270a981c0d90ae932862db8ca0a5f33ad432f52db88fe14cc4c152b18b76472294ec39d2acd49fe4b08ff499a3109c3f58cd0a4eb16dc8744c1b8d7a306a7fdc9671ff608cc036846ea4bb20143db5257a5f228520c9c19303c548a6278854aa44f10bc218521d860e33c28fcc8d707a547c62bd8ad6a16f42dc58a51ab8af62c92218c43107a945ae5948ae517b22a726dbcdb716353b260b98ec8a2a71bfc5595151868217cc5de92c7228b0aa41e94ec9ab7a3b22866cfe3156d42de59c8b49216e2d02862c0111d0917862f992c7177a17d45b782ad0bc142de53c8b04a1530e7c5fe43c78bce05cc1e38f3d0f41421628d90639ce6179c0b980869f1f20148af4f6b8d02021279ec681010d33c61a18cf09e772c845818add235a2aba79acb1b28062d1a793c943213e4b2c4ba8c1723c2294278bc5eb006d37062e091c9193f1b3c3db421f8d4a0b8c350409f87423dea01bc09f006e18ec10f87fd193e58dc3db421f813e00dc31d821f0c761fdc5c091a30fe23e1c20e8a3d17e6146c6e04ee18aaa33fc8cb83c7190d3b364fa8a3714e62e5a74fc9f1146629bc5cb4e85807200d42cd4e558b563c4a65ac10f0732454c7fb495b885a52922ecd63315dd00de01b95d9013e256c10f8639006e17644018cb30be617d45de8e550a8e2fe436287d705ba1e5439993d1009632d2331c6c514d917662ec895b2761176604f895b043e18f431c803710061c4c3eb8bbd0bb20b5c33186f9085a017c53a879d0719)) (q (ReplayFast.packedGroup 6 0x49667ab87a907b226544c9899d133e461c8958c4d198a344c71a8827069a15f42bd80c9090a0a6c08183fd10b63b9ca4e46e5882218fc3209149171e17bc31f8641182e43dc1b5880f028600440078915005229d402f863b260e181c3e4897d0dca294493483330fd20e32372c7a51326344c2bd8485133e209c4cd8b7107b249dc37251f194a2317484f50f78c7e190431d93070022003c48a88df0052181c7c590f7002a1ea44c98d130afa15ec24284830bde305c7c5866514a21ea44c98b8326ce04044ca8c4d21a2267471a8d1313362dc46628cbf0fb217441ae84032222571ca338f29259543de320863f001e00442f78c170f4a266c5b8891511be18ec98386071326344c2be80ff0af61214241810116d62e4c4be899d1c6a2e0c01490ff06ba050c87b92cb0e3255ca87bc0ff090a120c0808b6b0f4a266c5b88995189a3efca5287410d5d41061eb8fe29eeb00b414d4b8d8f4a264c689857b0906266c5b88c190afa529442845e3961a35cc574441188222e342f146e58f4a264c689857d133e209c1ec962d148a47c485041758e3205d43c145e388223dd437290f70ba21f642f786070c760ba420886d51a8a02a43d289931a26267471a946f1eda2e0c2f189f9164a2b84a36848509064d9a2f1c0310ba21f642f786070c760ba420886d51a8a02a43d289931a26267471a946f1eda267c4138b8313362dc47818995198a32fc2f189e5163e2b5c87f83fb06de0dc4a3c86ab20fe410457e89e507b20d2c1a68a452822029492c86c11641178e01885d10fb217bc303863b05d2104436a8d4501521e944c98d13133a38d4a378f6d133e209c5c18995198a313463f91ab090a120c1ae85e30afa2ae41ec912b069a29148f8d0970535142e285915aa35700c456d848509060d7287bc5d10fb217bc303863b05d2104436a8d4501521e944c98d13133a38d4a378f6d133e209c5c1899b16e2265466291ab0af647c44f28a27163e0fec1b790ff04924064820c5e3158140661fd8a451dce412c39f86ac9edb286c5758ad10af615f42428f6c9eeb10446a2863b0bde02a42f7860705d218ec5868d4515d235cc372c6e514a935ce52f89e115aa51ac3d689931706344c1b78371049203fc0808f74971b1d8c87b45e38dca49a2208c5ef1e2e178c31d85ef0bca410480c80a91ae617bc5868aeb0ebe1fe4332959715822b5c1ec87a907f644ac4ca899321622a3c6628b83171a01146c4836f064e10426b9c63b0bde406405485e30ebe0ba430387f92b2e1ea44c98d731a2627d45398af315be15f41fd80ff264535ce2f786070bc61d7c2f290190ff21994a449041091e1dbc4ca8993133a38d4a3793ad26f6344c2bd8485220e313463f8cbf05d235cc87f87c9262a2bc29d6c7c915dd4dee7fc85250cad4c566ec869d00b62e54490955aa083178c2f2875f0c7e1fe43c8830326514066ada85e29c532c645748b13157e2a9c1ec90188bc717bc78b85e296cb2a0c4688aa090932b7455c88491541178e2f185ef0c7641022f1c63b1c5217bc3038b650bc627945318a27161a2c7c5918b25256a1e944cd899d1e062dc471a8b931d6208ec83f8cc10fd24c5419983850722389c547531595fa1e944ce8e3513362dc45918a2713ca1a1c56b91031cd608bc3609315089e4fb422386a50012028c7b5531598aa03046f8948ca0ff43fc2998ffd21ca11f49bd45e39c522d9434383470bde0ba430385e3162a1e9451b8a731672264c4ce8d131c6a15f42bd8d2b21fe03bc242848310a22b7c1998423070e0e441c0865a8bc72d943438e29068e17bc17486070bc62c5c53b8a3b16761e944cd8993133a2dc46898e35183215f42bd8d2b21fe03bc241885115c20ccc2118387072241fa428c7a5133a38d44c98d131c82040407f8b6310a223e40698c5527da11922f1ce290c0e178c7c1c7a51326344c2be80ef13362dc41998423071a08ec5c945e3a62a181c3d2899d1c6a51bc5b28e29275a1f24568841f066a178c3d08f8302e632729d6c7a51326344c2bd857d132a313463f899b16e24eb2a3ec57b0afa51f49d6cc192ba62e4a98ace290bde181c39a8c3f090a120c3d28a5f13c2266c4c98b711a262e4c11d857d01de2f849d68ad496cb18ec2f786070f4a26544cd899d197e3c0c5b88e3528de2d944f28b0d163e2c8c59292b516424dbc70990ff1d624ed480d86ff08b214ac3bd8487063e4c525b2c5ef0c0e18ec3d2899d1c6a51bc4c98d1313362dc44ca8c4d1c520d1c174863f2716222463f857b0afa441c23a80ef16ca2d2459c8b4121fe30647df94a515be0ccc211838725f60e4436685c9008e13baa52c483020203fca9884b30e16083e1078d7c96cb17bc31d87a51326344c3038e29068e22244ca8c4d18fe0ba49c5848f133a38d4a37899b16e232fc5b28b3b168630646ec916ca7e31f2457a4b658bde1e944c98d130c0e38a41a388890afa03bc2bd8995189a31fc4ce8e3528de266c5b88b651832120c5c98be104762b749d6c33327e12d962f7863b0f4a264c68986071c520d1c444857d01de15ec23a8995189a31fc174938b133a38d4a37899b16e232fc6dd844f08b22d94622833308460e1ca0183910d9a172402384be988b1f245e0cad118323112444c7a513362dc47818995197e2c4458a8b1716261bfc91c8dbb0e6a) (q (ReplayFast.packedGroup 6 0x2e0c4cd8f03197e09642bd90ff1eda11d4241848506ba2b74a3b8fbf25de2d8c6ef8b950e161a2c4d58781089e2a842928f5a8c8331fc3208b62875f1e944c98d13220e26546268c7f1706266c5b88a6b15de46ac2bd91cf18325702192c213292a17bc2bb8de3042602a43d289931a26441c4cd8b711a22265462682e90112023420885d118320c945398b3915e62d047df89ed075e208430a8b6311b650a463987670846246619983852bd20e3246dc995189a31fc56f83fb21ed20861a38a731326344c8838995189a31fc4ce8e3505d20224046857d21fe2e340778adf2852108c1999298875f15dc3d2899b16e2264c6898c19220e26546268c7f197e0ba4a538820864b378c2f78577042602a43d2899b16e2264c68985d11832441c4ca8f03197e0ba439a8b9321da522c1928347075e185403d888b112a1f2457895a50dfe48f47f693e504990ebe3d2899b1e061cd48768b711d62120c4ca8c4d18fe264c689857d1f063112192c5770f4a266c781873521da2dc47bf89931a2630648838995189a31fc17488210c2a2d8c3e48af11f5e2aea109cde305d2022404684110ba2351420f8a19167a2d3c5a590e7159a14149dc87670616107c6788f6b21ce35145a5873514f628fc1d6857705d21f641d786150c2201ec41f88db064a2ad4190821311c6258c4c293b70efe105ca2b4213959a2ad4190873514f628fc4fe83ad0fb2313466290d112322b8c20b9267013a0eac1eb92c7024210f426d88e511362e9c681821292330c8439a93b710f22e9c8759592864b2d2c12f911906490ebe20f8cf11ed6439c5668d4516961cd453d8a3f13fa0eb417487d91dc63b9448c8f57090a2c246629119156a0c841d7807b11b625c45718417067602741c683d701de24cc21e4971a76e21e44b490eb1fd10ebe19081d1075e2b8c19d809d071a0f5c077942c875f0ebc6d14505969e1cd453d8a3f13fa0eb45a286ff0a0a18543088b631f5e261480d87790ef60c7c6ef8dc521a2316c4b84505969e1cd41d68ee30a0a2462873c33507da519a282cc4d21a2141250cca19083e10449dc830b19e23dac78d87331bc60eb417485d10f4a26544cd8993133e31345b88d1318fe441c873915728fa29dc59d8acb0c2a18443578d0321a220e43568b0710e615e488c816118a20d6c559547d8f4a266c78190ed16e2455c4c98d13220e1a1c1748d03183209e4a32c615103a23eca9285caa43b43247e750e79bc61e944c98d13132a313463f899d1c6a2e0c4cd8b711432107c20893b90e663514174857d0af651bc07790e728ca1abc90e918115c1519656f8da31cd6519290ec5771bc61e944ce8e351a8a107c4ca899b16e2313463f89931a2615f42bd946f04f243fc2088a1927721ccc1858cf11ed6441c07790e71e060ba4357947d230244645508d7b1fe21c0c97790eaa1cf022404694a3243928666f1841f1a8a15dc2f782e9011202342e887a5132a266c4c98cbf189a3c0c5b88d1318fe441ca4e87330ece0c2c78d8cf121ce30643568475294e09e49c5833b24ce0e341ea811b143204fc09d86cd09de4df44a8959ca94f29cc59c8b4916822b2430a955316c54e2e3d2899b16e2265465f8c4d18fe264c68991070d5e340c3568c19198a09e430a94a714ee4e2aa53c6150f4a264c6899107132a313463f899b1e0632fc876807b16c6222ca538add2aa62ae2a53c7a513363c0c876857916e2264c6899107132a313463f8b83276e39aca528d59158d52963d2899f104e266c7818995189a32fc91c9553289e086aa4ec41f28db10443fa538b95c22d0c565937ba1a23ca2873c57705d24e2c24790e69bc710446f190418ebe2f8a6f1c5ef2082104412c8b191bc64dec2f78ae92c7a1e0c55f820725754dee2f79488a6771eb44cd899316e22e0c8ab835c9bc717bc58c904115d2104412c8b1126f6184452f82e914461854421882f13c215dc044808d16261e940e5899b13261d8c6888b8328522b54a5b946b1bea37341ae8c6b2b7600fc6f1823b091a2bec02293150fea0c0c184807d27d20a4437d839b0e4207e411b531589ce4cea820c2e90bde288c52f8b1126f6184430a807b11b62c642088d45083e4c5482081caa8cf1c545de50418bde351458a841f262a2c5c39a83ad05d21f643d289e31336267c57d8b71104e1abc9dc830b19e23dac88c8aa72a064edc04e841720814466360911883972c5458b873516322c445118a5f16261e9444492390dfe266c4c99333042235b47818b711706072a9bdd37b0bde2c642bb82e90822178ca14876329114dee2f78b190822107c98a8b171a8a2c5439a8c3f083e4c5458b8a5f13c22c643d2899b13262dc46898b930476460456a833b1d720e328c0c483090a460298ac75f0ff21fca87bc995133e31344138fbf0c8347ac37242c18c2218543d489951326267c62688af1706344c4138c7f220e47ac5e4883916c620fc439815f0c820dbc1608dcd171e35e2160c3db087a0b041db4b8f907221543d48995198a313402c8d6120da034c0f58d888dcb2f246ef8b9507b610f2320c7a9133e209c4cd8f03132a313457a8af11f7e2e54a27870b1af918fe1ed8b948c770c84aa744118bde3c5c208863f0c822e3c008800f122a237c01491490c764c1c2f78c170c0e43dc1b5880f02861b9400a866514a2) (ReplayFast.packedGroup 6 0x2c645a78d4516961cd42aa808d1d9229ec51f8089168a1bfc7098b091ae24a2c54d8ccf010a11d42d68153055e3ac4412859507ae25ac07789f306950a9e20880bb15c6084c20f87f5060a0c2c6a28b4b164e41045a785ef16322cf47818b7112a24edc55a8bbd07de1cbc34b41fd811a30a4a178084817716040468411208202ec3b1942904b225fc2aa8ef707f20c341818bc103fa2b843d290b113262acc5c1837101de30c42ca848b095a16b41488ef5271907f60fe8411011a160482080bb0ec650a4153897f1dee0fe4186830317820c243f685ef0b6202144e1879d0f9e4fa427384d11a9a311420882590f4a264c5c186e90f4a267465b8993170626546628c4d0aaa2ecc6e285ad150e4c0482e8aa11572378e6ba9053177937162ca84c301de042401d8d93150d31162f7848b1c3e173c0848c30976715546fa837101de30c42ca848b171a16b4557961d07522a7c1e58a148dd3155412c8adb176617622d8c4110ec63bdc1848303061a0fe42aa8259054e50a4044808d03d21a0ca21928d0dfa05f43d0864b03ee1ba43d38995198a309c4cf882713262e0c4cd8b71197e2f246228a1715722b741ec85b0988b2f242aa82e9011a37d41b78371005e03bc618859508ea122c80c84ad05222a7a374ca6b0dd107f6208808d0b02410405d876328520964153897f1dee0fe4186830317821fb42aa85ef15de1e944ca899b133a32fc5b88cb703fa02144e1879d0f9e4fa42738d4d188a30c42c880ef28c204242e793e705d61f4c5de822b06cd3116568855504b211d424586b304862a8c5c68595098603bc084803b1b262a220fecaf10112023434194430dfa35f46b787a10c96081c6008ae703fa0a3c02283a6978315542f7825915aa1ea48588993154e2e0c5d9c37101de30c42ca848b171b16b4256829505223bd41d3497f8822160482080bb04261d8c2f78259054e2c3458f8b2515d650a456b8b210f4a266c1fd899317060dbc4bf90b11552344481683030fda1f3c9f48a1915fa14cc53c845f09423824355803b040e50da50ccd4d09ce4c5478584b893871d8c3fa87ed0f9e4e924bfc08d091922c655e8a79158d1ba65178b370f122b120c5cae915de2bc453c8ae68177023404484110b0222c42aa80bb084650a43b3921915023df427382590f4a26544cd899d031633145b88cb715e61ba43ea8f6b2a56081c19746e9a8521ccc21185550bde1ab423a8c310b2203bc08794e10b9e4bec9f3418b811a022420885811162155405d842328521d9c90c8a811efa139c39982590bde266c4ce8b71196e1ab423a8c310b2203bc08785cf097a011c97d818a81771604a4a85811162104412c8555011a17bc3748b1516722bcc56f87a507f642c44c9899f15622e0c413836f06e208ec0778c310b2a333c24585ad095a2a5c1c0905d08862b2418a8291045e088405d80848dd31e942c088b108221ba43e4897f15a11ba64cd8b7107f21fd43e4873304b21554044808d15a23ac41bb8475154630c42c886e9023204f409f89c2938f2bbc1fd8ada92ff266c4c98b7117063ac41b8847524a122c62c08213272d160620f84110b020cec3f887d328cd16062c084112082351404682790f52266c7818b7112fe155476488b112a3107c77b8733011a10446a285551d920224356847518621644945811923ba1b2c09e813f1cf2270c558953712a22aca4bfc41121ce1604109904104f21ea44ce8e3513262e0c4cd8b711e062654662841f1a8a0ba44f28a63144e2c8c5608b2515ae4ad43569103204e4ee41858cf112fe2c847b5911915fa14cc83f90c908fa520c8a19073243925fe3d48995197e1bfcaaa48b19ce602122c0c5ef0822439c820841f1a8a084c1748089011a278452f8b11161a2c5455f8b170aaa3bdc3d487351d921d9c1858995133626744cf8cc516e232dc41386ad0d5e11d461880ef0b020dac0879267013a2a341d583d7258e07646dc825f13ae136c4e384448b031cd43d4899b16e21ab423a899f104e267471a899317063c0c5118a5f13c20ba40448ad525160ddc1b88afb080a11f441f921d116216024b8d1cf0d560dca167c97f0ea90b2e3d28995189a31fc8f38d79059e0b2c6be4933a8ca460246dcbb3045a01ba410c6150cdd084e208904104250c96443821a8427084c19282a710425252153c67f0e320a9c5de48218bde15dc10980a9064a208420882590f4a265466288db0f9224cc103951f065d24ce6f1905f0fa9236e2f785771bc602a43d289931a26441c4ca8c4d18fe266c5b88f030d0e0ba452b949115e6123c39a8b931832455c11d94650afa03bc5e08423285e0e3419f8084904315dc2f780a90822096457787a5132a3314a45963d0f063ffc56243259bc615dc2f7821301520ba420887d90ba21e944ca8993189a2e0c6898c7f220e0c943b19429075e208453b8af515c231ac16091810af520862e887d905d217bc2bb8de3042602a420883250ec650a41d787a5133a38d4ab785d105d217bc2bb8de30426104405483250ec650a43ec83af0daa1e944c98d13220e26546268c7f133e209c5c188210c2a184403d887705822b747df87f507f21902160c61107f60d7400282c08997116426548218ba21f6417485ef0aee378c05484110ec650a41d786d50f4a264c6899107132a313463f899d1c6a)))) (q (q (ReplayFast.packedGroup 6 0x1ea44cd8b711bb61ea44c98d13170a20844ca8c4d18fe267c5c1899b16e217bc18286af22ae39e47d28c4d075a174453b8ab316c62f845b5886f06e2028c1fc86db15960cd41f68f1b193a3ddc5ba46dba1a2508a182cfa514ee0c14565833507da29dc1828acb0f52264c6898b85104226546268c7f133a38d45c1899b16e2267c4b886dd0db603e454c884704861aac5f08ab3089a0e6c22c8361045e2d0a423c0ff01f220fc4278c7f0d66120c23f8579096643fc42380d3284a2142182c7a91326344c5c28821132a313463f899f104e267471a8b8313362dc466290d112e21b74182824906da22aa182cc4d18fe1acc2bc949e839717bc58b8fa5132d01e62f78079162a27d451b8a7316722c8c56f87a9132a264c4cf8c4d1706344c4138821170a072c57983fb267637341b7835d1ea247ac3748005171d072e1d687a913262e0c59c87d90ba242bc4c98d13104229cc51b8e4880f317bc0e5948d00f216049d683050d2f1f2456843058f4a266c781873521da264c6898b711832455c5c989e3132a313463f882104962f845b1857d110e519437f92391f5e4f9203cc9e114be288c5888ae915aa1cd499d80790c2235ca0e5c76f0bde01f420881cb161a2b5c95a87a5132a266c1bb8cbf1e062dc45548b9304961a5c27d8305158222241178bb291133ac43b78b2126de1bfc91c8d7f08b24f9424388f511150c163b792b5163e17bc58687a513363c0c0fe8b711cd626546628a2714c62794813830520951a5e3b49431260d0c163d2899d1c6a264c5c181d1080a0dc40d6865a83fb0c7c381877a8397072c34b85810bde330c3d6899513362dc44c98d13133a32dc0fe8279133e209c7818c4d0d0e0d1c1d687d90e6a340c8ab8c1921da351446c91eb111201dc93b8305185122263d68995189a267c41391eb13363c0c876899d1c6a519432d81d1188907f61f6833516222b545c99503045e07f234bc1cb0b0217bc1a3876f11121a5c27d87a5132a313463f89931a26266c5b88f03197e1dbc13c834713c61cd45c98d45241a2b746be82ed1af61dec91e831f2279351639a90ed1726455c7588821276e39ac125918116c624cca324bb39c9a37c234bc7a5132a313463f89931a26266c5b88f030ba21dbc13c807d08221da4a1887351d622e4c60c8f8b259643b48c08e791cd6092c34b90a51267221ca5245b18fea2ef4a879084839710443d4899b16e2264c5c181cb0b6209e46898825132a313463f86871e060eb403e87d9176613ec39a90ed1a8a381455c89e31d62455c5c9824b126538163d48995189a267c41391eb13363c0c87684fb18fe2dc48ab8dd118521c043818de3a09254c26e8c7a91b8b267471a92ee9ab347ac8768c7f104248746148ee70e02377c02d877f088623ec32a855f1aee54926a2d0ed18fe23644108ccf0ac2031c8ab8b6b1725236687689e322ae2e4c17b94650afa06ac46c4ccfa1da31fc4108403188b2d8c61487011fb930a68768c7f0ef61de48f68dde976731fc3b7876928623e2c008800f14a224544f187351d62455c5c98c19049631122d8c76f0bde278452f8ad50e6a3ac48ab93b71726368ca238485154e2dac0518e052231072e2f787a913362dc40e585ef0f52264c68988250ba209e46618b8313362dc47818995189a32fc03e84110b6213ec5d983f90e6a43b46148add158e278c75891571726100c622cbe11ab130a63d4899b1e06265465f876f0dfe35fc3bd831b271648ea5d9c7a9133e209c4c98b8313362dc45e4869727e62b7234bc7a9133e209c5e48995189a47ac65f83ad2472376434b8e6d00ee1854826902a8b631dbc3b494311f164b2c52888210d3a1cd486885b083971dbc56a81cb0e6a28124f9c425273e4eea372c1850dc9254619989509387267471a89931a2618542be81a30cbd25fe103826892a3042c9de4825806200b42bf8a2689bf20fc5c880ff09bd1ba61fd8f512106190234bc7a9133e209c91c8e6d132a32fc37f86911bb22f244c98d1313363c0c62691eb0b622e5439d908316c516c637f93b5202a1dea2c0c031005a473c513430983b22a2a182c7010e060f9a157d1eb20550a9e22f8e0918aa081c109c0c11be107f66f8836101820e6caca8a8c81772c6458a9509276a2c4a03ec5ef1e2e02ec153841104262c9c2aa8089011a01f4a1484230ec61d9c90c81fc80fb084c05d8b27055e1d8c77b807d0cfe1c649d2407d842602ec59382af0ec63bdc184830308221fb41538af715c60fec82085550bde2c6459e808900fa0c14698859109ce13446a685ad15364f9c3e7905d1bc62b32182c07d0822410405d8b3d04262c9c1538af715c60fec12c85550bde11d4182859501de2f9c2738d4d098600ecae68ab5008a2a6c0ec8dd0860b01f4153841101762cf41098b2720822d3c57b8ae307f60abc12c87631dee0c0c18685ad15362e3455a94272b5901f605d8b4508222cf41098b2720822d3c15382af04b217bc3b18ef70fda02240468e1f0916173c618813d021204d409f803500fa510c55a86fd0e421f4473f9374855f02ec9ca82a7817610441098b270bde2c6459e8089011a107c87387f5159a1d9c153833b071a03bc0878e3315350a9e2f780bb163210448738acd042635145938555011a3b248208b3d054e24a445f9027055e39cc4c842af8bde) (ReplayFast.packedGroup 6 0xa1c265c3c92136108426f9430850f01e403e841109960f241439307084214121e4c76107921fb2282d1970fea4c1c26fc1712996178404186ed19e1132e20e92ac850f01e414387610e6601f41d686d50fb217443d285811336264c5b88d130996108426f44cb882201f41d686d50fb217443f884cb09bf45247c5800f00222e1441089150d5e092c72444cb82e2532c0418bbd0fa64a22143c07910321044a188079050e01f43d28995189a31fc4c98d13170626742c083ad0daa1f642e887f50fda0fe41e48d2522923e2c9d5800f1f7e2e1448a88771dda240c24184ca8793134c5de87cf055a1bda143c07d082217bc143876118fa305c0b894cb2346020c3e9890b0bc10a1e208807d0bde50c43fa87ed182e134c5fa93b30bce1f3c1e4413b906e35e440a84df01fe44ea074caef1b122b1203cc0e90bde01f403c80a908222e24143934b083a179456681cb0a361ccc19d8b190ba2177c5a7841d16962c9c59e8b450a0a1bfc999831b05da2ad43bd8929130e35c45d38a9b17260e5411d926681d301e403e841101d21b6c09d8b2523c62f9497a46db9692478c5f28425273e003c4be413b80f203a420886db17ca5254074807908221b6c5f2808b0bde01f45c4841d0e66147c28a85e50f52266c4ce8b71196e0cec20e85ef1a061abc583823b24ce0e3407795dd072a04ec09f84c10976536c36646db882201f433286db23c61094ad346db93e64b32332cb89083a16c68f1876882372c5c8f18be5084a305a074c11b01d24e5a157c1851c9503a62f7807902360dac208807d04b2211c27d948b110e03a457982af0cca01e42f7841106d6046c12c807d108e13eca45888701d22bcc15783330f4a266c5b88995189a16040458b4118e63efc36d83f90b621abc3d28995189a3efc5398c7f133e209c8f58dc51bbe1904221843d04820e042b083d7156203049df45b194e61e9427d87410b611b6e3fa8d8d12310abe53987a5132a313463f899f104e266c5b88cc5197e1604564832f07b2496410382af0faa113ca8042af8ede49dca5340e989f6522c3d28995189a31fc4cf882713362dc47818cbf0b02104412c876f0e6a3ac45c981fd08ea08ec3e495e511120d1c0748cc110a21b6c3fa8aa3057a0fe49aa8701055d03a63b785ef15e2569463986ff1b764ed410382bd089e1494a4b941d18ba12e41fa813501d122263e48abb09f6522c3d2899b16e21cd48ab8f0303fa43b44ca8c4d18fe16048688dc518521c046f148878bde046ca44485199820ccc2f78bbd0bea17cc3e9823128f60d9c0579438908f1dbc3b4962f0fe91b6e1178f67292d19966608bbd0f9e491c2e545b1933e209c4ca8c4d0c82267c41381d11e32270a08dc76f00f201f420885ef1712107419d873326961da428f85150bca046c5608b0d163e1ea44cd899d16e232dc357823b24ce0e34077903d151e0e5409d813f2bfe2aa43329330823717bc03c807d083a1dbc2088b892696179439987a513363c0c87687690a360cec1d687d90ba2046c58a8ac90b62177e36e8bd10bbe45422d8c7a5132a313486889f5197e49345a0411b8bde01e403e841d0ede10445c4934b0bca09e439987a513362dc478190ed1326344c3b484fb0a2a147c28d833b075a17445c9823b24ce0e340778cc3023637442be86db0b621e944cd8b712a862e4c78190ed132a32fcb048ac71af60bb491e893316c51b6e3d2899b16e2550c78181fd22ae43b44ca8c4d133e434461487012a6235e443686da823717bc3d289931706266c5b88995197e1dbc2089447157e214436e8559108e046a36ec7a10dba179a428cb711e06517458986ff05d9211e09d813f0ccb1304a6d84ba8bcb0fb478d8c9d02d605cc48c94eb03f60a0616a82b880f317bc03c80a905023e945a741579f0e055a140c41100fa01e42f780a90ede072c27d8b2715c62d2c59e8a7b147e27f414088c71262258c4c28821276e2ad42f28acd07da0cd439a8eb11bb639ac8ab8665096605f4051937326ce3ddca8945e596962cf42f78b191042104403e876f039613ec53d8a3f13fa179449688c3204e199236ec1731e79199639a81fd1bb643ac5b187790e022e522f2c4fb21a2208439a8ccf0cc90a062f780a9197e313414085e48d2f08bc1cd83608bcb2b342f78b190bca2d142b080c1177a08c46f846658e6a4d9c1b78005000e455c125906d174e261c0fe45e58dfe1a341038305879637c2140cc4d0e6a2c9c2f78b1914f627f4140893512722dc440f8eb11bb639ac6d190c285032c9c2f78b19189a2cf486884fb0e6a02a41d68a7b147e27f420885d110420a0434385b107f20c144658f0316e207f46148ddb21d61c046c54305998a313439a936722ae25ac5d38827130e3562140ccbf0ede29ec4fe8b4511c21c746ec80ff0192206c78280aa83971da4a18909a80f317bc03e841100f2072c58a89f5146e29cc59c8b2315be2d2433285e50f522b244ca8993197e31346628b831a2643445c28fa515e61b746358dcb1682092c14041cb80f2072c5928fa52919072e03c83050d2e104412c81cb00fa4eb43d489951336264c65f8c4d198a2dc46898c7f104a20849f886650f92295c55d86dd204e3ca457846dd97ca1fe4af5879b23c633443f6430580f20c147d28ae0860b01f403c81cb04f21ea44c98d13104a)) (q (ReplayFast.packedGroup 6 0x2cdc5eb8b008317062c57a40a980f2104403e8555076a02a42aa81c1037a4fec61843b5801e4312143c555177a0ab41f79173050e3c747424287a7563a12054c07900fa10442d88ef680f317bc143807901510a3e6268cc5076a157a085c741140901e603c810b051e19fc38c8f70851f104403e8079050e042c17e87610fea45349fa85ef04b20a3c2268b1f15d62c94a088ac0889b1604208807d05fa4fd436a87d90ba211343d28995189a31fc4c98d1313362dc46628cbf133a104403e82fd27ea1b542e884b909be29dc5a18acb2bde43442a08d8889bf13ec3b087f507f20bf43d28995189a267c4138c7f115e33142e884df149e2b1c4ca8c4d1f7e31fc4cf8827133a38d44cd8b710ec21fd41fc84fb23d6171437e870b1ee21e6ca0980a30abe4bbc22c95308b8b26546268fbf133e209c4cd82ed1b8a190226fd0d107b2362452295711dce2f24850831b0192412c5b181ed10de057c1db44b994d62cdc0748ac520521e2434485ca889b1e944ca8c4d18fe32fc52b8af515e251fc55d42fd8ec2134c3fa914d0fda4fdc04582fd0f361f3c2f386f70fa64e74040836685fb1d84aeb8bbc851f2ba43d2899f104e265466283f9157e38a416582c107b255c41038395069a10fc18a828f052e03040e48383008a171498c42c196222afc6cd8a8c821701e4208828705822bac12c87a5132a3314085867f05f9042e2f782c1161a01e420893f5164a01f422687a5133a32dc4cd8b71260e10943fa8733050e096458f86af0d5a08ec23a931f265a26941c6838501de042c31385c9151e139c6a6903d09722b04998838f15511136160828715d601e4208844d0cfe1ea44ca8cc504b20bf617e87831ffe2b02226c2c11642104403c8287163e01f49838ad70bde4fd459287a513262e0c12c8aeb161a0fec969848d18d22bf4a088a19158249a426f879b0899137e9e9855902ca2692160c07908220a1c16085ef0cfe0bf412c8783040e0b2c38c83afa0be1a82165cae925762afa160c079050e0b041658733082201f49fa87a5132a266c4c9899f189a3c0c6898827075e160463f84df07f227cc3f3842521da49a40a19149259642745c28fbf148a43446ef957089bf01e420893f505821e944ca83af133a32dc4cd8b711a22331414382cb04b2137c24685df265a1ccc9fa85ef1a061abc11d931f071a0e1404180ef02161a0c2e485e10c4e139c3778d4d040a12e41038d89157a17749e9462782ca2f9a2f0d3df05d6274c1c780468bbf0dac03e84110bde29d4007805f00224b2ca51838d269a00544f68a81262a282226fc5ef00f2104403e82c10f4a266c5b8828705961ccc4ca8c4d075e160463f9157133a32dc4c98d1304b21f642e88b3722925814357819f0d5a306411d8475263e266499681e9071a03bc085857d0b922a4c31389d3127e00ec6d78810889b1f3caf08bbc875f17bc03c841100fa0b043d2899d196e266c5b8828705961ccc12c8b11182e1094357959b04761ab423a932d071a03bc08585c9151a3c544e942cb882201f412c93f50bde1fd44f9939f084a123400787a51336344416586db2292003c60b934d127a4c544f6897485972a043cd86fb13824a02160c07908224fd414385ef00fa11343998259058219fc38c87830d420204227848d0f521be426f89951336067c6268b710abe2b5473585de858301e420893f5089a01f414386750b021e944c98d1313362dc412c87330daa1f642e882c115b6294c5708ad11f162b745c28d030d5e067c56986ad08ea0b2c1fe82ed133e209c3858995189a3efc4cd8b7122ae264c6898b8518fe43dc8f5953120f21582165c41115b61e944ca8c4d15ba3efc0cf8ae114a631fc2c0899f104e2d8c421883f11260b2c1d785ef1542093450c81e901063e9c0b743af86423fb4222870b03ae2e52160c7a5132a313463f83af0bc2264c6898821133e209c1fd8bc9058117863d289931a2620845c1899b16e2295c5c291570bc23bb233ac5ef0f4a266c5b8873313c2297c5118ae915aa1ab4242933a889b0a1c03c807d082251b42268259091a19d436dc67f0f2d19d6143841104b201e403e8427232219d40cf83f927ea17bc3d28581132a266c4c9899f189a32246888d13104e1b6c56d8a5315c22b4456e8b8513da3efc5698a19262a2a8401d86410642090413646db8ba21f642f7828700f210449fa83af00fa109c8c887a5132a313463f899f104e264c689899b1a2232242c082590cea067c1fc86d523d62f2416086da875f1e944c98b83075d1b6e5778af515e22e144f68fbf1bbe2b9c50c9315154600ec2f1c24304d9141632a877e889b104403c946d00fa0a1c21391910cea13140cf83f927ea17bc4f08a5f16222ba456a8259091a1eb44ca8993170631ac1b895bb0496092407f85e3096618445f0844d089e3c842824675abe2179a160c7a51326344c5c28995189a31fc5c185e106de4cec12586ab058215ea2f2cc011c4117861fd84031c910ebe4e38675075d177e26289e114be2c445748ad507f61eb44ca899317060dbcadd8371049603fc2f184b30c224ff4226844f1fc214165898a1908a62bea26fd1111f16050c60b800f0022452400a88df005224543d289951326267c6268b831a26209c8f58dcd18d60dc45c28821049603fc99d8b8f0dd10a1e03c807d0822) (q (ReplayFast.packedGroup 6 0x12864948c4d1a22252425084cba6861982226c805084f1f5c208c5fd1ae9103678b839d072e2b941d08b35081a497459f440d8f6e0f265678a9d1636290c500865303b235c48c19011125a3134401860f1186209c4a48b51204e2dcc6c19616878f19fc38c83c70a3e1dac85c9458878f19fc1d8d0b90de5099e03c8aec838f1f943f381c6806b16442cb86430c8a02dc01a8a750ec6099a197c76109150bf633f871b0d4e08c41149283059713ac0374287808a1b041d84277834a068c1b84259963610345a341cb8f52310c68641c184621a8a0c5ca7500be47c20b7c7632851055e5448d5b1575054e20e87f0827f003c008897c823750647ac40798bd601e2074c7ab132a264c65f8c4d198a344c95590d11f7e2e144108b9681531d7cacb40798bde3c5c03c407da83e249a03cc0a901d22bdc2f78b19167a01e403e841102364fd45a7813f232e1d842698a5d190e0bf41fc928502a61f3c566847509121bdc1ec93cf2a7a2c2414c948714f104fe08d80e901522cf403c855500fa10442f7909b027e045c2128c310b2a09643f887cf02ae19fc4e284a30d41055e2128ef70e66045c618847515ee17bc58c8555168a055c25c8a9b265a05bc6328acd04760f6406794330d61055e08b8c3108ea2cf42f78b1927ea2d3cafd8b08827f426c57b85ef16322b8c09f8c31021a070454d8ef702de28a4566413f95ee2b8c12c909b0bde2c642aa83fb027e58f44e28acd0972417454d413f95c62bdc1fd847521364fd45a785ef163215545a2813f0e661ab44b4890f14f22c2425c8a9b02de4e3a09fcaf727ea2b8c23a95cd156a17bc1fd825921362c642aa8ef70fda07042ca8bbd0f9e1f4c24585ad205e12b454d899104ba4bfc0ec8b8d074e0c5416d833908860d9c09ac8e5018246fa08dc0a9272a03a60548b3d00f201f420880e9083a2e242f78b190aaa132c332851b0a3e179c6188bbd01de043c54d919f289638cc56640e981522b8c2f78b19167a01e42aa807d0822132c09a80e91ce604fc08d8c3101de055c266851b258e558ca308ef722e605cc08483f905722a6c1f48acd06e2373c81e41578aaa418a0a2d27f1cf104fe208807d015204d426581ca826b1fe40ab40e989962d2c5a285ef163215545a786ff01d230c409a8e13027e2c2209ac0ef0bde2c642aa8421179a05c47c3810d0e66179c64e8a9b098a1f4c56683d1207a0a64431896d0dbd03a65a784cb169617bc58c81cb1c26122458440bb8e4e1e4a054c0a900f2104405d8135028a4a1c3f680e909a619fc87140e9882201e405480bb026a05142aa939b011601f40748d3126361334ab140e9882201e405480bb026a051412c92870fda15549cd93db17ca13ec2f784750912162414393f721b21f3c6a080210d520e443d28207132a266c4ce899f059633145b88e35104e550c61f86b301d20be4538956f03163ac457a89f907be2aca0c5c32f15e505162aa8b890676146c36e4135817602a403c8411028a3b8409a4145a50e453477b4135817602a403c84110116155403e85ef1ce6046c618859101de04d42d6946100fe35242188bbd0be60fe41f487a7132626745c18cb705820dc48ff413580f210442aa80a90176046c6188e73026a0424043411b8aaa147c28b83c71ded02ee054807908222f9403e85ef01761d842698a5d190e465c1e4928502a62ef43e783f923220bf423a8489057e1bdc14c87a5132a266c4ce8c4d115e344471a818b023611340a288b1159505161ec83b682372c4408d8b1317de2bec7148661093e14bc12f9342817717bc054807908222f9404585550176051461284270a2e143c6a68c310b2203bc08785cf27ce1e94afc899d196e09da213cc731501051620880bb00f210743f88bbd0fa6027491082a90d0902ee05480790822022c03e80bb250e109c77b40bb8152022c03c8555082202ec09a8489027f55dc94541358bde173c0a240bb815201e405d85ad27d502ee20880a900f22f942f785d70f4a26544cd8993189a34445b88b83017604d41fc813f1d8e30c209fc5ef08222f9423a90b71d6204f65838bd7168504d6054807908222f943d2899b16e21b2c2aa807d1dee1ccc28f86af1862164473c823b177a04f409f813528964bfc88f8ab122a62aba05dcb15162e1cd405d42c186e22b52143c5ef0b9e387a054c0a9082201f403c8555076a0a1c12c82c1038230c42ca8bbd0916128c9e1841100f2155403e83b505820704618847509be1ccc61f44df882201f403c8555076a0b0421280a9177a1c84817825d09be0a1c0e08c31091612e40de85d10fb217bc2bb819f27ea0fe423a82bf0a824f4c72694048a831e9c4ce8cb727ae267c4138e3513362dc44ca8cc5278a30fc645873f0e8255bcaa1881d128a18a432b8775055d137e03c84110aaa01f41da82c10382109405482871862122c25c85ef0f4e267465b93d7133e209c4c98b8313362dc49fa847507f2067c52f8a2316222ba456a8b1716261ab45e08a8d1ea21cfc91783150dca2d8a175cd0b07190b06208807d00f23bdc3998555076a0b0408b886918610b0605484110bde01e42aa8ef700fa0a1c1da84df18de03bc086816f0f4e264c4ce899f170632dc41382eb0582372c8ff42c1a8d60b0226fc0791c0e3bda0b7c55527a6192c375816f1d0912e608691e8889b) (ReplayFast.packedGroup 6 0x310e008800f00f2310a60bc00f00220a344ad85b1182e347403c87fd2b1e4b9c09f4c17851a4c445fec5ef2165256e2d08c16851b200c008800f134631144ad839714ea017c6058a5117fa250c0678c5d260e3c5c6598011001e268c84f8a7500be302c528803912ea41c496586b7051a3fec326921698bb31145fe894314ea017c6058a512622004400789a31e2e29a430e80cf0022003c01c80331a2a11fc4ba8beb1c1e45225f5c5bd17d53116008800f00f21ff4621d58f186326fc5344bfd8022003c1cc895b00f21ff4ad58bfd14d21ee47eb905512ea452435b89a3260e1824733893c92b7004400791370676256a612c7c7027d305e2a78cbc97eb087c5344beb8d86458a5f3ca690f863d3a0e7c5f9039d087e3e19310839f11ac01c8083010e02140199149039e1ae425f85b70b3e16e484d9307128617bc7658a68839f021c0428083039e19fc09f85ef2229073e0438083010a11ac5f39307002a452448a88df005217bc62f860114d20afc10f872f270e182435e86a70b72426c10382311286294465187ad129626544cd89930cb6075432b8cc516e2344c0e7853124da008c8758d79090654b25f3c59f0c024e1a5f0c4c90ba92f4603482ad25192f062aa8e849767194c2d8800f002200e45d9940d1e2d2ece03c93111f16101c303909b0f52264c62093e30fc61cf403c93110f8204fc5c7d5752829158e6d28b730ac611125c6c40706e21f8c07786071e8630fa5bac47f1a5a3382540c4f50ae929b619992968a8f1e442a3930a94531fdc50ccb0b157a15745458f1715fe18347074a15995a1622504c0cd0ac128162d0839f01ca038c8094193873e0ccc70d8ff7036e064a4f9c53308be3fac33049ed89ea0d9ca0f85730c09278e33e89c7832e07824e1c3971ef52706533807914fd26ee309860915ca01e456c418183ae060422249b78f862b924d2c6ef1f3126661908533007a0764330894b129a226c4678f031ca6127c35590e48a8f151c036832a93231f0c596463f87ba18fa4becadb1526373457749719c3a2a4a4a2ca15015a495a481c86b025d22267618b1a907b0cd440183ed0fae2fe4a0f819123f11ba61e983cd037a19b2283d0570a0e5122372ca411639119e2038ad8854b141c1b7428d9012169c3db4227a4fa04c2089c8690916022c91b40e795b6183456c40b18b420a343de839714da23643fb80b101ce11ac434807f0a9e317c3e987cf045a089c3518783197a1e7408993b11ca2489a073c28d11b2317c3e782a48163168414687bd072e312c53688d9100a1fdc444854f08ce15d42f780e70c02317c06090bd002602b4058944517f61e8423a883d0c0e1a14a038903167e2a745678ae515f207641ec90311b31119e1468a6d0b42312c3de839711b2222437288b1181a12243fb8bfb100a17bc32681bf0856119c374893fa58e1b741e746e997f6181c4588c0d08ea1ba4481cc67136a2e9c3e28ce115e91b962f7828d14da168462587bd072e236444486031162119c48192ed107a3e7403f87f700de24fc08980b7001e1b943e98e51085124fe03f87f70b42153c65e87d30f9e50f449393b08dcb03bc3fb8805016e45747dc86e4920703bc3fb88050c0e070c08c864d011a1f4c2178d530dca319c4da89bb1192209c4c8922515722a1c8658ad08dcb2d4459f8acf15ca2be482b8dcb195e1b92458c5a111610a3646c88890d7e1b2414689031217043c434490398be1fdc40285a10a9e240c2cb859101de04240868607121624fca159009136a26dc4648f0312e225f44c88945244a2b724c8d22515b525f6a67837115c125164a28dec92e3489456949458dfe4834a6a8370927f2d4459f8b47127e2c2a485c5ef00d22dbc3268519121524fe2998b4d282e1bfc3bc8987131a2e745d38e350d163974356490380da1fdc40285a10a9e11d485c912110a217bc3e7890312662d4459f8b4716162d3429994171b5524ce3e087c3165d249e1a0914492333ee4470490b8a9e240ea1e8cbc91c33f0c57c428d91b21ec436488050fee22242d0854f11c2221c2f78c5f0fa61f3c94e944d0f3a0a345fd85971f2a42e437993b0851b238462f85a10d92221c46c87b10fa651343ce822b292e153c0249485253a28d43fb88891a92022412e828d2aca4ec247ac6012241238635f86c9111521a62d0854f10d123662d09275201a1eec95886bf073a22c644588869157022c0e1848b25d9222e300847091131b14401900c910f153c2ba80e7015a21a68988bfa90a316ec2a99302908f1c2490f48199636123c12c8e628fcb1c8462c47d59a2e3ba23cbc02516691e2608793908e4f371c57246ef920e344c01246eb91a22b92374d0fb15f11b961ec8d9b219a347c54e46dd86864e4a23cc47908fa2d9a36dc447090d0b16346877b247a0b1413093088d632d84595467b8f862cc233acac71c1e2cda257c4af17451996317867a8c9f2014324c7d707de3162320c05d25c1189e3048e67224d17863e9917a8bbf1fdc2eec7c316a1175e0e185b08b8b01bc6428e908b63192403c864e8b1313e43024581a8e22cea2a0c4f109750d7e304835e8a2b0c5c1fe902486bf26544c9899d189a344c71a855f0046195c227835e83531454290867c81cb03941cf85bb0351137e1218beb1cf1134e3298b291f6a39ba266c23118bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2454014834b051e081c96582f30d4a1a9c33f8c248d4b3214397871907e23cba179c011001e1e743cf86a70d4a0ed439186c10c0e0bcc00a421f81220fe412f909b14ea004402f800f126e44441c5818b071a0e541ec821e851b0fe40aa931100f2097c146855b031644422adca51001e2ea2146c15526220044007807914d215dc1fc80912136245446f828d126e203c3e3813f0f52266c4c98b711a26156c3fd91490b62008c30491811d7d156e0aa93110122426c3d489931a26266c5b8880f088215dc0aa931100f229a4008800f122a237c8a485b1004618243f99181102511063f28648851b0044007809121360fe453a805f22160f641c5838d072a087e4e5936482ab0044007815523ca45220aac09121361e944c98b83051a1f740aa836f06d6003c00887c3123e156c68986ab176615ec10f41558f8204fc00780110f86247c14687dd01221f642ad93e3133e209c4ce8e350e66268481d81550e7a50543899137072a250c0ec84430882197a146c55b051a164e3ec8a750022017c00793e30fc60fe420389a120760e322adc011001e181c309860d260e247c2aa83b4851b0244669909a843f2f0498341959ac2268a075c011001e00e453a85a50b262f9c2cc409192b606548a480eb001e01e43ff8a69051a16cc2e085bd0ab6250c10f83471a8e0244008800f1346033c4ba87c7027e202449e845f22ca3aac6b548098d7e1c6432789c481233c9c3e3813f0cfe307438c87a101221be210fc19522920a342de89750b82250c008800f0b66268c075930714ea29443288f8b101203ac9838a750ca23e2c07c8011001e087c00a8033134e24f423f845f1b62357c4988935197e2dc434587711a050a360ca91490ffe0044007828d12762fac528839d0f752fae008800f006629d41a38beb12860e84958939097eb11fc9494beb81d64c1c3dd87b7072e1b247c5897501f211fc2bf893512722dc440f8d031d3a0dc2146c07914d20044007828d0a83203c4df428d8022003c10f801501d64c1c190819522921ffc48a88df04860a3407c80ff0202250c63c8a510a820dbc1fc84030fde1fc43998607129e12cc10484de929f253c35a454181d64c1c12187ff119632245b88269042e4b2c81b91ad12e90a361218011001e087c00a80eb260e0c840ca91490ffe0a34441857d0c0e0dcc46588c91e0623943f887ed07f21ccc221877f03924472146c243119a0dca0cac19512ea194c10f8011001e00e40198541051a13ba2a0c541051b256c03c8a690022003c0ca89750b6e268c2e1894301d64c1c3048a7500be38fc14645418022003c0ca89750d7a24f4364909f12b603ac32985b1043e00543fb8b810fe21da41fc85411a7a15ac2b986031396317c6a592a107ae0c8421e8a512016238a2a0c039006615049c3428d9c1e0a324add3110022003c3e1891f106317bc78b428d9342302c528419581d64c1c008800f043e00540ca8b7526210656008800f043e005429980eb260e01e453486091bc20092075c0eb051a169c8a48011001e087c00a85ab12ea14cc4ad89a3032a24ec35f893d08be1ed65ed87658abe1c2c1a2c70909410a3607585a7229216bc4a185ab12ea0044007821f002a0a344cc909e851b0044007828d043e00cc1a2428d81d6169c8a48011001e087c00a85ab12ea14cc2d7894312b6268c3da87b303b2065449d8e030cc229440d9d2651295065607585a7229216bc4a185ab12ea0044007821f13320052075c011001e256c4d1803914ea017c65e85990f3e0a343189149032a03ac4d08765101e302c65a83f9126e294482e8942832b0a343fb87ba81d70a343fb8011001e00e453a8599051a18c48a4895b1346181c07591c9073a250c7078a5081d70dac008800f007229d42cc828d0c62452410f8015197a15544ad86070f3e00cc84f832117d629441d180eb02920724418819481d7066c07541958392078c0d98d99088606548b3893697d70044007821f002a00e453a8599051a18c48a48cbd0aaa181c746894303b2196c4a9882725ae0fe48888ba997523272179ce7712e90a360078011197a15545fa421f8022003c10f895b17f9087e008800f051a47f414682f312ea4b8c10f428d851a3e2c9838011001e00e401982f312ea2fac8a48c050b86250c430931100f2151c5344c0585e625d43618f1718762fd25fec2f312ea1b0c008800f007200cc5f58a750b563c5c2cc8c3b0c9920268ba909e85e720249888bfd05e52026179848f051a3e2c008800f0ffa256c983847f186a1ca41eb8a51101224f460b89432562427c6ee82171809305e2478db101f224d449c8b71103e567c753837090131ff439486b70e4630ec3dc85b30b76317c30083a3065238422a3c6091c7d0bce2a38011001e305c49e82f30d8a427c4d1845f051a3e2c254930708fe572449b8e31107a29422a3cf1717e90bce008800f05e61ff498887c30a8d0bce008800f05e63c5c5348c432622202424785770f9624dc7cd95cf0b8e1eda621cf172165151e78b891e85e700440078c17127a427c4d1845f091e0a347c58c430a8e1ccc2af82f31245310e008800f213e3e6c49b8c432a222942621c011001e305c49e8f371345305e2478f1714d21f1c09f8d4123e920262549306851b0a3460b880918863e6c008800f14ea017c21689cb0719) (ReplayFast.packedGroup 6 0x164c34c8e511d0e156c38c867f19fe004c3688257016602e41b18c0b0f621ecc21786a101164d446a04699906213342c98433100a109c3fb8fb507da0cd4368804700fa200c0b380af017a0d8c1c987b10f66181427884f5098633fca689009270226d44dc8d17174e38d4a2091a92999164e21383ed066a1b4402384cd106201f40098433100a155c3d08cff0ab6059c05a80af06c637c43d887b30d32181427884c326ad156e1f6855b29b9162e03686048ac720c403e80130866201419a83ed12b2156e03680690c0910ae277807d0aae20c421987f7100a0cd41f680dd1d321684058842b2966235c21783d3011a02d4886454187260d8a266c07d07da133474c44ef80fa004c19a83ed193a02bca258958895f2a5c71f8ade876b3ed435883b515ca38fc54e43b5876a1f0c56c43b590c21f0c54842f38fc61f0c39e8b30855324cc8b48b3480fb0cd41f68831255e01f462f82a905e501f61da807c886712bc4188432895f0fb43eb84f9039e0cd400984af1a9601bc7ae80af254112be034819b12b110ce1f687d709f2073c19a92af05b2317c037807d033607d44ac4427866a0fb41cf836301be3e8478b80d704fa0d841dac1f505e7021c0428083012109f619a83ed04f90a3629992dc84fb32c478d421f9f6213ba0e7c33507da1f5c60e8c850e5e0644a0f822929b9069e54887cb151106565738afd1516234456941559d5a410c80e413f92ca16bc0c9926b021e09f4257859881d718c408d403987e61f5a019cb030dfe2c12008cf391625003e0199311001e1f7c0088091213600cc98887ad132631042c94011801e00cc3ee9310801f003c0088091213600cc98887ad132631043e0813f0f861f1448f893700724c1c2aa83b50c0e1f8c39e8b8e8073024484d803326221eb44c98d1313362dc401c8d2b0fb6340a01cc011001e00e44d18091213600cc98887ad13362dc43a187c3123e264c620899d1c6a2654626891511be03ac8a486130fc61cf4a49916c81d700cc007801123ca4c4201cc00f002200cc8dc93108053024484d8029213e00cc98887ad13262e0c6c840338122426c3d58995198a004400780eb127a024484d807914d200a484f803314a21eac10b834b1336264c3e58c89170624dc407824306de10cc1344033997e01e453480331f463092019c09121361e9c4cf882713262e0c01981550072452402fc7fb084d00e61998011005229d401083911286017c1c683f90072505423d8df882ab024484d8029213e003c0088f8b1bea24dc1f683351be23a540608194807300a484f8091213629d4008805f06660e3401083f907224c044a140338022003c075893d0052427c048909b0f4e266c7818079007200cc10388d7046a1a3c346806d07e6113c26a8df90fae005436687fb0dfe45242a5813f097a1bdc4ba87331fe903ae014909f0122426c008800f01d6268c3d28995133631346448155101e090c2b080c1034e0fb46f8820704d20c8476e9414834f004400780eb134601e453480290122426c2e5844f0f8e04fc38c867f03161a9c26a806d0465062e38c867f21a90556008800f00f230c2075c029213e024484d8011001e1eb44cd899316e22e0c0758df5126e05546a1813f276e4af4a0a4155801e0044014909f0122426c3d6899301d6344c4cd8b71039e25d44e5807914d21fec3fc9149002a00949db8b9f19fe04fa075c09121361eb44c98d130022003c0e78975139601e45348a7500be2684407838d126e03ac3fd87e9229200949838b9f2a2d03ae6a187c9027d00a6008800f02aa4c4403c8a69137e05549888011001e01e401489a30c021354301817718be29a4a038c2480530554988807914d200440078541001e0044014893702aa4c4403c87cb14d100a6014858b14a2024484d818b0022003c6b087a9018226544c98c4d1a26157c0d3893d08be25d41f693bf1286390471380ea834f29441178df08053024484d818b02aa4c4403c8a690aba087c008800f122a00cc46f802914ea0d1c3e3813f034e00543d48d61209226544c9899f0b9635940688cc51706209c227894306de3b9c125824926464c1c8d092cb0e3219fc35086a70d820a0c4ba9391199616a48a441a78ff21d5c03c87130fde351c6fc83bb0be1062e0aa93110122426c10f825f0022003c0198a75034e2684407893703160f648958d610f52250c060899f072a209c9618146834f00440078155262201e453489bf051a024484d87a9133e209c10f843d087e069c6b081830392264c5c18995198a31340608011001e245401988df005229d41b783711e8202940918943028e09241cd8a511dce0bca146c09121361ea44cf882713262e0c4ca8c4d1ac20304008800f043e245446f8029030e0a341b78371035a0294125824905e741b4284850d187d03ae98380eb22910a361eb821f057e0f8c1638a510b16110c9df894303b231648a4421f82aa4c44146930707f2024484d8011001e00e453a92eb2292087c4d18b9f18f60ed44a186071c4d087e048909b02aa4c4410f880f051a4c1c1fc92eb00f2156c3d4899f104e267471a8995198a0044007914911be00a481382f3086a10cc32d86610c0e158c8f1941485e70554988807914d2024484d821f051a4c1c1fc92eb0ab61ea44ca8c4d2292157c2278561133a38d46628011001e)) (q (ReplayFast.packedGroup 6 0x1c7407790eb070e1d0481a841d29f90a6e70b852b25de14c46ef8bc50abe11642c682d10e3a2e7414d42d1972a54c442d89690206220c8e6429b930e1c7438583e305a225543bd82f51a260a6c8e64b5996b2399c7378c0504c62b825accad7182e252c1318c2b17ae2c824e4c02906f63c5c03e89c90f7e472c5ac8c2515962af47378ac0984b1efc8e58b590742309452d8a1f13ba2c1c57f8afd0f862c2c7ab948116062ff446389491b46385c32d85310a56377c4718963130a2fac085843521d61c2c7514c259d8a301422f855f1246313468989491a56305e73b8b24980b2c847378b42978f1f0c5a64b5996562c7c5808e670f8e2cdc5e38b38939300a41bd8f1700fa27248c486b116b2383c50989d1149e2b2c55e8b9903b214cc8d9894b129a254c33a8d81174e3c0c41386bf0d4a29c456487790d5e3ac437e847d0fae0f5c21f840506da557c90e4bcf9d622cba5acca9315322a2c73b894b18562d645eb8a95178f1afc7f349c986d600a41bd8f1700fa2e3c5e38a85151e2a645488f570f8639bc4ad8a8b0d923c5c03e8a851416291c4e48a91151e2f3c1fc8421083e003c27d87c7152e1a9454a8c0397d62ff66268be70ac21bf4777828e97d7231c4988d5126cd2f9e65f8c4d2b0d2f3e5058a4713922a3c03e8a850fe21fbc29087330b62067c9a586a5152a3b8c242848317ce0f5c5e791bc97cf391c064828f12c643025e3ce3f1c1e2b025e0ccad0fad2e3e5628bc7163d27fe5618b2b1c1e2a42412c421083e003a349c645001d00a678b837b104a2fbc57d8b1716222e3c3498ad50052251e57d8b0f16222c344ff8e1880533c5c58787c31636297463e87f10fde1d8c01446939e2e2c3c1cb86571296251c68b8c41004a2c3434983f9083a0bcc58d4693a4961a4c0414b8f9e2e3bea412cb110f7e3c948c48a8d15aa38fc586437b9e2e01f4303837b14462afc52f89e116222c3c305860d0c1e182458d8b0d0fda1fc463e9189239612a452e873307f22bec5468b17162a3b6c4a689531e06209c90e83e513610dee3038f1700fa0dec3f681530fe21ccc18883f90842003c27d8be50ec22e3c3588fbd178220945f38a910c122a3a5f3c7bf29023f342af845f15fe182457e4825924624a44968c031706344c5ea8f031a22230c5d98b590f7e52047e688252ada406c8ee83710e3a338c085902723252f0609080cf1ae2248c4968c4d03b22e0c435882712922ecc095891f27ae06b44d8866108860f948d74b8fa312472c5c7892d189a21ac413894917322ecc5ac86b1207a076476d93d7005a06b45698443136219845b982c71e012ece5988ba98f8e2d225cccacb150a2b1476d8abc971f2e3c50989d1149e2b2c5428ac515862af456485330c1e3b644a5894d1b022e9c7818eb1243a41f406684930ac92e3e6b88b59952229663e38a9686f73c5c03e8fb506f62b3c8e58a9d1ae231344a4892d118646245858a9d14ea356c1eb8a590fad29d659f8edb16a1296637e918916161c8c5ed8b4686f73c5c03e87c31f6a46245618b2b15fe0dec855905504c62cc454893d90ab10dee59586190c2e119c1bd8b312b9e2a4481983d70fae1c4c528c7c1165d0dee233918915fe28ac53389e90a660dec1d08a91019e07648198ed9199a0f944a9845b21590dee57f87bb1d8a16bc4c8837b152127ce55e8d2b1581272e5728ab71bea2be24dfc2b52af526e62a980830f3611ac96c49a388e22d6404149a18f3e395a4bacb010c1a2c2a2accb47166e183459640878ab2020a042cb2d165e48e459840838106021c042800e92b72ca46db8b9928c525663e287cb165201e458e4957951e2aa457e8b0d23c22c82189c313281d250e88b87f4927b0e447fb493b8422000c09b834b030e3f4249bc38f2ace317a143c39b050d205e0229005021e205c0dc81e4805319143218028923f00b4017891586e6285a46fc6c120b5234600788138c6a296208dc80f25d618c408d914d2b7e1522407c6490fe717fc64246d18c3a4dfa352c67f0e321a8427a8c8c8ca32c1c54c87bf1565162e2c588050ac60f5c2208d5b1182316c32846998b4e4972328c55d1e2e40e42c9cae70f962bfa2c5c8050b7a43a4090834707461eea2b6c425001d158e2ff8d4a899b0d1c1ec834b099a5874a7144efa17e2aaa266c957162510ce37b87950a7e1352215c6f70bfa13521dacb2121162bc2088d14d0fde14843f840ad98be15b495c407d87da0cd421988050fee200c03e8013099a13bc056855301ba10ac1b18959072640843d887b300da15d49cc847102da4d4406dc08d085d02b626684ef086620c403e80130fee2014213833507da158c8cf80b301b602b41e98e510ab6162c03784eb09e21e843768111076a10bc0458f63269216542d5848a876b0fb42138433100a1fdc401807d1062133427783f90ac6030405980ad0026467c2ad80db066a0f4c2c5806f09d613c43d086ed022215dc1c98c0b1fb60d8411d8275189639541038593076a2d1c699825912550ed61da860d16622a445878b2d15fe191e0ec89f28b272cdc5888ceb1a7d0ed617989b5137230ac71a83b51aba2cea1dac6570cb62fbc0ec8565152a117c54541119f6a191c96283b50222302c328823b0a4611d475d44cd906201f4009843310061fdc4028427066a0fb436884cd008e) (q (ReplayFast.packedGroup 6 0xa433841c58fde07143f646758f32200c3dc82bb0cea1e44ad589ee9423003c2d8875f17e127be395871317f206445de805d074633643384791900619d450882bb0e561c4c608805d17f21e443af800f177a200c4f787f1084219c24f7c1c513dd28467b78be493df19c40c88b79079e080415c467585761c4c13f87990e56317c5de867512663cd233ac71304fe200c3db872b18be2ef437e85c312662b3c55b8b471f6636da2acc5590cea2c4a477c9ef159d1e6615d872b177a1c4c03e8671a5ce39ec57944b195722b745088aa08577200c3eb819d0f6e0aec03782dd0f3219c470885b7006e337a15dc803033a01b42fe860109e238dc01488ef07ed09fe40186b70e460aec3dc87d7033a0b7403784f509e2369c13f8e3685771c8c35b88030f321edc3eb867105760674708806f09620b846d34d31866a0fb46f883d3015e063413e4d2f832e1522392c6b90e4934b63e58aa29a4b1f045584d159556342e3e18ab699170ff41ff83db260905d633f866902ea27b236cc6d91c892f06a1a8bd10a3627da2c4c5890fad0fd61fa8bc0989f297452a8c4f001d046e3fb86990b4e322c35e811a9a0f2b047de861300f22b3a639cc73190d33c63fb905882ab226c4678f0302a933b62d3961099d72bbc5448aa313322b9a671c6bf1c05337e7f287d699a71a041194cd1866e0ce40414ccf87f24c0265ac4111969330601d84ba996b1fec31b4cb181be32c2659c32109bd32c61c883628fe701e43fd860485fb073c38c8c1d0016067417e46378fe61f5a0e0c72f038118d631a8636995f3bc47394ca38fee1fc43f7934b191b14842d84c8b8ffe3d642d38631084a1eec8f7837d17e61662643c67f0e3230740ce806f05c243ca63ecc7d0cfe3c5c26a851b00524e8a63ec67f0df2587c01489bc98e713ac27a818a8c6f18dc0074c6f804a2c42633c3952639317633f86a10d46587c4de8c4593ee146c37a4c43856a19fc3508b5913ee028261dcd2119fe1d6e1a180828eb31d643ad800e986320dc83491a0827f0ccc1cc8ff724d633b409f4c178e7e55343bc40db8116036a5dfc81108ae2e52189c6c706252e3e19a83d296b31e6c540c6f50a361be252cc79b0aaa13b637a86fb09da1352515c55701050fae0e2800e86b31e6c1f58359150128a620c9210939316ec1cf80e30299251e045808d085905561908e830dfa0552269cf1709a5189e3648627163616dc3de862716364ba457286c90162018c1d08a9d0bde2cfc5948fb51c7d189e3648947159e018c59f855d0c4e0e5c1d0840d15ca2a742d58b2901f225bc78b8fb48c4f157478b8e550d92251c0318fb50c4d256e2db8764928f251c6508b1a928f01f457c855d0ecb3c5c7e246278d92018c68f862683cb170c02286c91e5a079404593508c4f15748c14063900a018a162c71d0e160b1227ed14b167d00e61ce8038879310442b140398b6617043d78c590bfe0fcc9478038868b08ac62c42d18f962b9a073c343242900a678b807d00521fdc2178f170d620b4414d8f1700521fdc401807d068a0f2407389ff1e2e01f4014880305360b441a287f70f860f2659a8b51153a35c41e48c4d15ca25241cb8edb1caa28a2073c60d16622a44067860d03b228ac4f4861909fa2bfc2d5847301ce119c81983e507c615844968c4d104e25245b9961689fb06cc76d434585a20a6c78b80290fee200c12f83a1175a16bc7bd84fd0ab20d143068b3115fe150e39e853308be1d9485a434596a22c2c12c8bd70a6624ac5ed8219068913f678b84fd16a22c2c40c894b1ced13f63e18b3115fe2cb439e853308be398c11f42d19e2e00a43fb888885373c5c01487f700fa3ed416891831d863ed414d442fa36e2b0a17ac2f515fd0dee1e983cd037a10ba168c2d11e2e00a43fb88031a3e3ed427e837b0f822d4227ec7c716390dee3588e6f0f822c2a168cf1700521fdc7da88031a3e0b441bd8f171a3e00a43e7880316622cec5928b490c4e2d0c35f867f1a821a821bdcfb5258a0dec5958e6f15fd0dee5b08e6f05eb1f0c58542d1928e2c5a014cf1700fa0dec0148d070d8a0bd427e82d116562b6c58f8b8f0f7e2c047338b370f8e1a9459c42d189fa3c5c03e837b00520bd43628d0713920b4403e854319be2b022a1cf1700fa256c5428ac310c22b3c61d85c70a8645ba4adcf17177e2a443e1895b0f6e171c52c85438e261d5c3eb878f0a864b1a4e4d5cf005119664db8ad889fb3c5c03e837b00520bd43628d0704be0eb455f8b0f15aa573c5868b1114be288c5468f2b1c82076449889391a2e1edc469886b103e252c2e39595025e36e46d1913b0cb2123c0618043105621b441f815d09fa175217ac4a9111212a48e5918305371f0c4ff402986f601f401489c90536472c17a8b59072e0b425acc2f50536472c014918906f601f4762867516b253c2602c67516b2286233ac67515292d665ac91b315952d6622f8b5923662a625acc0cf03b234bc2b242f59e2e1ac214dc9c900520dec14d8adb163e3c94131948e85372724014837b00fa0a6c3df8f2505a32a1c7078ab885373c5c4e4802906f601f45ac8a5b143e27745838aff15a62af457e833b072e098c581829b1296345c8e680ef0f860e1c20e8b0a85373d5c707833b25de385c298852b1bbe0a6c49189291882344c5ea8f03239a) (ReplayFast.packedGroup 6 0x32fc662886b027244e45fd4593807a11fc30e86d11dca348c5798733112e241c3898ead2002127a20ac80303f21ca4574430383f220c46ff82f510620aec362827f0e6e1f2c5618b1d09de22e46898fc50ce234ac3038d1c85a311fc0e284250e6610548f141a79d4215b4181419590620aec361879912ae164c3cc82bb0d8a09fc3618ba3034e0b440a881950c0e255c41888031a7a203468187331702238430e8d44901b1e6415d86c504fe1b0c5d181a705a205444ab883112c625ac662881f11d61e6415d86c504fe1b0c5d181a705a205440ca89570c1217e42ec4799834e07e441882bb0d861b1413f880316262bec5878aa715aa1e6458684a91d1a2c6c55f886522351e6623f8ddd2b9225a457488831f3631ba168c1a70a9e23d20d3c1a710061ca4168473790061ca2168c1a700fa07e44188e0c834f07e441882bb0d861b1413f82d1034e255c57d8b0f154e2b5454694e32a0600f46738f2b095235420d3c1f91062069c70644cd8f962ba20d3c831034e2ff21dac7cb15a1069e15d88310d8a277415d86c31062164c15d86c304fe22c441881a722ea256457542d183f20aec36186c504fe2abc5818b1315ba2a544589175164107e6418880303f212a439b82d10222245ca8889ee85a307e415d880301520b447a68be50ad90b460fc880301521cdc1da82d10952157415d86c30d8a09fc30386350b8e332426687988e6f0ed416881f90952157415d86c30d8a09fc4018f9b107a171c3cc87bb21760e8a1dac1f909520aec362827f10060ed47cd883d101a06543038f4d17ca108450843b583f2157441888030e6e245c8af83b51062200c552c7d719aa337a48bc831032a181c68e86708e6f07e4254855d1062200c8548aa517e10b460fc883105761b0c57f8737122e0b42552c80320ce0e7c85484a910620aec362833301524bc41958cdf09e21e543ae8a11259e254248bc2bb0d8612a457e883115fe1b1413f88031f3620f45808609032a20360a98399067610741c381c325e51cde15d86c304fe2c0c3628aa515160bd441e8917157912c60678c5285eb0aec36188310b2507e615d86c310620bd42ae84b105761b1413f88031a16203439b839319920ccc9018e0b24ae07e40f98c0b0b0a1e8239bc4b100fa141c685873708be0aec36288031aa62adc54e8ed115c9354e2588d2d80fa30464188fb8901b342c258873700fa20c415d86c30d8a2034a888fb5182120362ae8b29156e2a74a68880d072624249018cbf2ba9342e258873700fa20c415d86c310063a34a888fb51a5a30465eb89231a261f148fd4737906209fc60844b18aba20c415d86c30d8a09fc40184b11a16415439b8991100612c4685905510620aec3628d5315562b0c8f08a909aa709fc15d86c30d8a157440184b11a1641546a8c7c30e6d342e258855d10620aec36186c504fe200c68587c3159e2d1c55b82591de5342e5968b1d15562b0c22f91e1042e2a44347915f12aa3ed46b344cd8aba34ac4988cc51cce2b1c2668af0896309fc15d86c51062351425889b7236e0aec362845f04fe342c12188651c5a534a6a2cb2d15562b6459a8ac3048621947164d3f986a33542384bfb825e03dc1ad48f58b760aec13f88031d1a1eec0ca860717f60d5c09988f50ae9222e2c885971116070c91b85749a7b2c8457e8ad715522bac6fa88650e522b02696ce6716510ed63898670832b20c413f819509520ed4608cb2d09631f0c5a3443385ae0b7421943b5832a12a42588c11100609fc15d86c50d860ed46968ae51a7a413c5684d3d85761b14550821712ae36a488d4d2d85761b140ca84a90d8609fc69689cb12ae0964a694d2d90620aec362840717a634563e18aaa982320c421744b1832a12a4418842f118e331465f880304fe0aec36286c3032a12a41da8c11154212c47558e8e982312a441882bb0d8a3454432c8cb16e232244638cbf0486377410b935b09261a3a1dacb03157a2a945698b0b042e090c2038e2d1a32231c37e8cc523a1065641882bb0d8606544ab8593032a255c15d86c504fe0ed45578af11642572c56e43b5832a255c15d86c5076a2bac5608ad710ca2aa21dac19512ae20c41da8bfd95a21f2c56c43b585761b14418819512ae0ed423f8ddd13bb34b455548eb958613bc57643b591d625a20cac2bb0d861b140ca8b0d15f62a9c56a8edf28e5065640182bb0d8620c40ca81210d8a09fc3b783b5143e27745818abd154a296c56982431c6211844f988bf11822f546448b7118b63a3c6cf86af0dae2d96868900e93e7118410b8879204e0d3c5fe80c9113230c21dac2bb0d861b1413f83b51ba624d45b88f3a876b0aec36186c508be157c4918d13299a34ac4f98e311551065615d86c50746200c3dd82bb0d861b1413f8c110b8e3e6c0ca83b51a7a1e645b28a85151a2a2479b8a8296cb45d45b28aa29a7b2ae45508ad5150e47845694c1185761b0c36288030b66255c7a38bf1822227be50881c50eae19c24abc80325791bae57c86eb15391e664ab8ac08f2319d49d847859d420c0c054856c8e57100457640bf817e020a33ac0790ce10c0e994863523c5055e0ab8ae885770aec39588031822317c33a87850f2212a43f787ed038a0c0c2d8832b005242ac088479185761c4c3958bbd055119d615d872b18be2ef43898c110cea)))) (q (q (ReplayFast.packedGroup 6 0x39e07381390ce20aa43fb80b517662cbc56c87350b05039e33882a90fee1e2409c80b50f8e2b7c58a82b9053639a45a080e716461cbc39984af0c9e1bf44198b050d92018a3cccd1f1b8112be3e38adf0ce201f4564813905521fdc13c8609184a12ba397c67100fa1f1c56489f514e628dc15487f7038a2e043f7860707f2107c31a800f04f213ec7ab8c02857319c403e8ac902722ecc15487f71562090c19082b916820d0e10b8bed04d21ccc44b87ef1706461215cc6710686004c3cc872f190a01740b383d31ca20ae23ccc67105521fdc407827902722ecc5588321048601f43eb8cdf07ae0fbc27a89af04660fe435487ef0d7a1ccc0a28b048f13154cabb86c598be1cbc7c645838ce20aa43fb807d17661f1c5618583155615645f68b0f165a203c60d824f04f1160e33887c705521fdc05a8bb30b062c3c95888d90bf2198e93a86e5163a328c57f83f917e9160e338807d0f8e2b0c15487f71766157414d8e69165a039c37f8b1d10662bfc36487bf00c62a4413c8ca307f228b214dc2bb101e0a6a05ac33b083a054c3f7852126961da494d830b013a0f541f880b502ed15663e38aab0e6a01f45618bed276e2cb44b1880f189a09e41278d7120b22a4227ec13917463c5c338893317660dac2ac8b15160a2ac45a6832104861fdc3dd87b707461b3c40786b10a66051418184fd20e9156678b87c70e6a093c5618aab17da1ac42548b2c8a7f04e45d944fd8e661bf43f787d707f20f5c4d74303930e3c0c4648f45060512a6402880e849f1f1c39a8aff155646947fa40eb8a9e15543fb88890aaa03ac3fb8a2b0a9e0554127865309fa1f0c4db87c7156e4f445a6832109520ad49ee8e890cd21ccc10384de89fb2cd41aacaab15b2119c39e8bdc84b70c3412d4303925225342b086610182481a127cf35132234548bf8dbf0f862bfa075c0eb0b5e0c0c12786632392201459d424f86aa0c0c07585af0a9e04e459d8ab3100a093c1518d2716a10d56181835501d505560758a2b0f3e0e640aa8d2917450d5609c8b3b1f1e2b82181c0eb0b5e155418191c9100a1ac2181c54f0ede03ac2d785550d6220146e082a3101e19c2151c7b718e61b3a127c6990272046c36741b38c621fb20aac5af0a9e155c1cc87888233101c66340eb82720464075854f0aaa1e6c0d98acb150a2b0c5628abf157a2b3c29983551db60aec4a5894d02aa2a7a0d9c139023203ac2a78555049e0c0c0d982a30ab23b0c1aa845f1662443c54841b396362a740d98a7486ab183460242a385fe03ac2aa82a8849f046407584fc840b0f5495283cc82331a6408c862f0c66003c2d38a2b0f3e1e6c1aa824f100a1eec1418205054631621aac13901d60d5208cc5a70a7e04641d188050f75046634c853f0b4e155c36288050b061664a6f81188dbb271c0d4467d8cfa06de0db85488a7f20142d387bb072e160c2cc81170a7e04e433ec5491a5e078229fc5a70f6e03ac2ff81e10cfa14fc1aac3550d9d160e24585110116278a075ca2b0dba1fdc2c185a70c6203ac3f687af273e147c3cc47af8c624a445da914d295d160e51585550a9e1b743fb83f90272160c9cf841d189e190c55287ed0dfa1ccc50a82bb278a1ebc4068987131e30ac413819510062132406cd7b21ea41d2401cd9b21be2a0a3d7cac5155a2bbc6bd8f1121bd1e662cc837d0f75160e2a785830052155409c8a2b0dba1fdc2c193ab14ba2ecc13c87378e6e1f1c5488aff13322aaa39bcab1152e266458245838a9e155436e87f707f2453455286fd0b06383439b87cb15222cac82e8ac28b0704e436e87f705fe47cc51e85830fd91cde5788bdb15cd1ca63218efc8dbb1b743218ba08dbb2e8436e8a2b0f3e1e6c2c18645001e1fdc3f787b70f763ea414183a2856328ac1588a588dbb155c5d086450c860b94a3a46d18ec21d8c007462d966e2ce437f8b3a8c3b285455245939afe2bfa0d3c1a716290d562aa82ff05510c0e50c8afa85ff0aec09c867f0e320bfc1818f1706aa31cc3fb87af100a10541e384a927ba19a44de8b591a8d12a66a0818a882b1c6433f90b9225a1bca1e3c5910b2e070c7ca864d0a321bca1aac30305fe19fc09c82fd0fee1ec43d783c7192a28ac67f8ed30b22165c19c8f7286071c6409c854f1a8633fc3fb867f10d202dc4f3833d0402046437c86f50112552217fc71905761e0c17f85a10a9e1ef467f83550dba17bc62e42ff8cfe1c643508783138a4f7403e90d285eb030414f42d1994e3b6a15dc6bf057602c478b82d1138a19c2168c0b104fe3c5c7dc42bb81621afc34c802884ff46243fb862683f304e41c08b39152e2cbc5648d711c1e31343068949169a19843fb91891fdd069e54b8d7115910656abe8ae8827306540fc8831100604e42bb84a9034e33242d08ec31a65069e0d38803032a04e482a81f910620aec361827f1c1a168469f8886834f04e425481f91062255c4444139832a07e441882bb0d861b1413f880302723e6c41e895716222afc5898afb161e2a9c5868609004a085c23f8ee312621ccc65f8d8719be01b427584f10f2a0cac17f862d0dee372209cc19503f220c415d86c504fe200c17a830315e2295c4ec8aa315da2ba45758fd7151200f420a8abb1802164c47080a905a230d40d38a1107ae2bbc27d860903b2009475e89311272) (ReplayFast.packedGroup 6 0x81624485ad0b31069e515879f040a0e240fd8387273e069c1288365883a19d2128c71b16b1069e3cf8205070e155c20e8389145650bc99b939f07f244140fd823b0a9e1e6c035825106c21b741b282a3091216642d68be50d364f141d287a9132a266c6268b711726069a1d2cb19159a1cbc57b436592ce11bc7d586a70f161ca2128c79f040a0e24515942f266e0e1c9cf841d07f2155c88281fb04a208ec2a7879b07ae06641b28be50d360e9436e8b19159a2bdc3978fab12cd1cbe1518489167a166482e85ad15351b767408154874b1b745388a9f15961abc1d28fe28dbb01e45d985850f4e266c4cf8b71104e2e4c86f8ab08d371c645ac4585954645f457a42059456155c3cf8079022e081420e926703f64a9c7984205840a28ac2a7810f192a16145448abb1aca2ba22c2c10f0a9e01e42c287cb1521161603c85851aca419233dc7fb0dba47ba2c2c0791bfd08162c28a2b0a9e043c64a867b022e155c3cf80791666081434ac7cb15ed081603c836b083a2894102467b93d60552158c947085a0c44158467788b6172a337c4e10b95199604680890b6205ba2efc61f0cdd17763e28aec8a93005454c44af895e2ae207cd4770afa34ac07c8a8a884b295421288d08a7f1ffc2788421083e2342278c7ff0fe21fbc3b1863488db28c4041416982d2020a209c5950b361694245433986821d6a151c5a50cc909f60cd8c5f0bde037416a827c836b15dc3298609036a4e0a0c9c4131ea21f8a083c79d071207fc0104015802a2c5c0838b070326170459d85af164a3c5c59886091cce2d0c3e18b510fee520458b8b3b164a2cc43048e6716860a1607381dd813631ca0c9c0151e2e2cc42ee80151e2e041c3fb91c918f20a8c29f4151821e0e645d18e0b03264e4200ac72f002a16ec3e18b5102131fdc3db40158b761f0c5a880150fee472200ac7c316a2174400a84f115c216ec0838b0715661b3c236869b0d2a054459d87c7169207744668883004a2c942a78109197a49bc01a8201065e1bd20eec243160e0dcc0778869164a182475e41518ffe00542e885bb020e17ec5d4881313ee514431a800f03ba152200ac5bb0bde2cc400a85df0f75005614284f10b76041c0a888c7198a00520a8cae11566090c46a836f252a1fdc3628c9e802b05445658285156616ec00a8a350aea03041a6834f2bde081c10b8af516861b1464287b10d5100562f788510a7e005414dc60118be1c84a1e82ab16b21352142c5bb0e6e47220dac0791661054627885bb020e038c08f8151036a15d43cf829b002906d608384f1023e038c1cf85bb0f76312c27a81b50fa60da20dac22b050a039403741518b76004c19c855310a2497c11784f51345047e071839f0b762e8c0728823139206d433b8583023e054419c846d22f248141b245838b063a3233bc9c9073e16ec41181b510a24cfc08f46518fee3f5a278c7371fad04260848868884f1f2c57a4107820e2c942788acb1d1a109c33b44f189e21fdc5a888310cf513c60838b25175a2acc1a385c302423f5482c8ae1168631dc418853f048611cc718844f042e123c36a87af162e1184328817d204e03446a588bf180e4b1c644847509e233049ad465194ee27e441b900f105e1a34020892488e721e468d8d9e820f123c0908a77147627e42398acb020e2c5c78b8b31100619447ea8ae104861f0c5a88cf1168614fc36a8e3108c227cc45f88c117aa322462d8e8f1b3e2d92401c4731596041c78b85df166119de33b8af488e7109c57a84730cef1fdc99a44738b8631e2083c5770b8619dc5a1880307323f5c2398f8f0fee2acc5a89383042e514c19d810701ce0cec3fb8b511472020c40687a1056a1bf43e885510d1a0f344aa83f9107b310417941078026041c010480d867628e404187a1056a2d6437a876b23a6428a401c5770cee0d1c39b87bf0bde31dc29f87afa57e1e263018d4a8e6f1fdc5a887c30e5f17bc59846778b861af404f92790bde33c492e8ab315c2533c5a89383048639c41794663870e053c0a695c501c2078a327c5bb0f75160e1cf85af140a19dc411455981c6465227ec1d70cbd12be2038ace86872b6c4dd8ad685732cfc7ef8ab685370e745ab40e79062039a0fccf4b047d0786210800e8353197c75a8e4081cf0aa4338813900fa1fdc5d980b501ce2cbc56f83430352203c14d827903c233c427e8b050b5e380459141e187461ee435e87368353039c15481390ce21fdc05a8adf06862c5403e8ac917662d041278ab103f2193c3cc8cad05722a5c1fc8421083e078400793210352169c7758b2283f3039c15481390ce21fdc05a8adf06862c54597807d095e2c8c8e581f8868719c403e8ac905522cbc09c8bb30fee17e413c86c51682093c55892b111b249d454b8b23160a1f54304894b09ed093e19082430685039e07385f901ce19c403e87c715860aa409c87f7016a2b645d9873504f21564555824f17da306c596455995b21fdc09c92b111b2198a073c67105521f1c09c87f7016a2b645d980e7161e156414d802902721fdc05a8ad900fa2b0c3278799195a2a442c187f10fde4bac30386351f5a2c741858e2b07ae0f422c1ca9100fa2b0c3fb83f90842107c0f0800f264206a477585a716390ae6338813905521fdc07387f10fde14849a5800f061601745bc817707a1)) (q (ReplayFast.packedGroup 6 0x158208dc42515a213cc0a18aef15ce06a45748f1715da04943b785331f72380457c8aeb0aae06542af828d0b5e113c5518ba30236090c19087190cfe0c0c3bf86a70e664e8a2abc1a91e2e2b9c0a18aef1f722be43b78929189a3c0c4a48edb1cee2a24303828d17021ccc38844f382862bbc57381a91e2e2bb42798af902722bd42ab8e0115d61fdc74645698ac203041cf935d029a072407791d70cc1155e09c8af50286049402489a719d513ce0d48f171f6d109609c8af48353050c0d44267884a13c2131c6b7181106a62798263024a04e40d4854f2736155a0d4caf509e62b9c577826303522a8c575826700f22bb44d286511511155e08a886889e7098c0d4812524f216dc23586bd008e33d426184bf0a2204e415ec46b09e6152c82d86a900da334a131c1a9024a04e457a826302860af42db8a0708d61af48108351898612fc2889228857b047c675426383522a8c568813915ea098ca5f8af884c71fdc0d48aa315a204e457a812518362b9c1318aeb08fe350c57987351aaa0fe40a1855684c7098c2dd812518362b9c09c8ad10352153c08d871914ba122c2c88597104619149d787632885046e5518af5024a2bcc39a814502362bba131c12518362b9c0d48aa315a22a248ba8aeb0b4247ca0d4c1a901622baa0d4c263057a0e845448ad1024a04e457a88d110c2076457c807915da18240d4853315ce1fdc60d42bd8272049435f8c8315d6234415e826315a21fdc57c828d10c22a2215ecec50249098e09286bf1386098c06e8af9024a1f0457987190cfe15a43504263824a1fdc13141579d6a0092092c1570c3a049415e87f706a22bd49748ae7072e4764577807915da4ac43dd8a890b422bac30480251dca276c49c873315e6209c3f7847b87f211ec3c443518ffa42aa15ec1390c3a1fdc09281570162055c30e812524ea2b9c568828d15122baca0d847f0afe24d449c8b71103e4f7c39987ef07f22f62092c8d102722a8c30e807915da055c57a812515ce1b3c3fb87b7201a16ec57589a51511049657a81570b6e049454483510f763f5c63c82bd157630042f288990f123314a2a43518fee1872092c61d0fee2a8c09081570b6e2bd419086530c3a01e457687bb057a1f946648c4f1576300457586090f120f5ca1088e5113622f468b826f06a204942be47e595ea16dc3dd82bd02420e8c320c6410f111e6622788868c3b055c133c84d0bde2bb20abcf1702ae1f92132c5c30b562a2476a8aea82af055c78b8aed15e204e43fb8af502862bbc1328af30dfe1cd413382bd1d16187215ecaf30e6a2bc437f8aa32c0245041c98ad084cf1eec3dc85c30b561b245448aeb057a0764304909913190996578815704ca2aec5748f1715da050c577813915ea1fdc4ec8a5714362a9401b86fd16de2a240ca817d019e07647078c2b1ad6183c133879908c2377a132cae915e2055c0a18aef02722bd43fb89d914ae286c745925b15462a240ec83210f322e74615889b1f7e15842af80cd018a11641228265238e1c2c11e91a08f3323944a584431cbe196a0abcaf115ce04e457a879902ad23460a18aee82af2a243fb8ae908be2f6c2af86fd125a31343eb88c312920f5c0ab8edb15dd055e22681568f3304e457a8ae715d22bc44688aef2bfa2bac2d7879891a31ffc6e0479995d204e45788ae708be0a343678ced12ca0544a608aba8c9f16ec3de428d82862bbc4188aed07422bd43cc87f71a3e472c3278ec515ce2bac574828d15e122c6573802515d51e666088af8806f2bd432980370f321f967dc8af88f331fdc7ea8ad119e22bc43df824f1545162e3638df682871e444448af90ff610cc397809b15ea2b4455d814315ee1e642fe85f90e66321c5748af10b162fb45448aa30b8247220a1c88915f21fec03c87e518b217f40a18af10cfe30743cc82d70ec234ea0a1c5f915d2222457c87fb08662bd404d8abb13b2295c50d87a7132a266c4cf8cbf198a2dc441390270ac61e641eb87330ec61d8463690a10286084406486ad2a7e49dc0cf8847107e12045c848898bd63ee23ccc43308561bf438c8b6f02fa1fb43f7863107f22bac3978ad115e2158c1eb8af501362aec3708aa311122bdc3cc8a890bf2162c574488993b2295c50d86530f4e35f44ca8993133e086465f8b83104e368c5ec8371087e03fc0ed871b10f910ae2b1807918b20b5c990842a886701e4389875718b217f4219856290cb1cf45c642678c2e182c1338af890a3117c385831f249e26146f542158e16085481f484d8f862be2411c6430c8a050a40bc22d18b1204e677822904a1203630c91989007061c2b2475b872a16b440b473781920d3a397c7fb084a295431a87f08e371a343458211177d1b761908da5030a0abc41f88471d051a6e2d49004844f089c2b04675aa8654c2162c059058902d603c80b4806b01e401a45578272328a2a9c0dd287d0a961b582a4867b06fc9e4411b8272046a14dc33d1a5105960b2829a88df0ccc65843a594564f1a19fc33b145105ee199893c82cb059404340dd867a05ea041c0dd0105059e0b3808282db05b40414115822a020a06cc0d90105035e06b808282e705cc04140bd817a020a05bc0b7010502ce059808284a3154c04140af815e020a0bdc33f010502e605c80828147028c0414013802605ea0bbc01302ed) (q (ReplayFast.packedGroup 6 0x19a210ac21505722c6c4858ae51746085415c8b1b0b062b3c2a785af10962adc09c8b5101ce0c8420a87af093a2d1c2f783c6893b090c10b900b20c1105601b83d929750ae610a8ab7109615740a88ae5167e2c2c09c8b510a66039c2d78ba30572077478b8243078e01f42b4861b13950f1e33f87190272105407583c68573157412c855f02722d444258b3f16162d1c4288ab714fe28045218929189a3c0c4a48ff505721c241814215893a212c55b8139153a2cfc0ec8b1b161600f453f8a0114862d44073853305fe2d1c12c9235203a242448888cf197e313443588a1104e261c10a907d1b2604c4a918e5319364b5c7fa80a505ee082c286906c893b2adc5858a9d007a212c59f85a10a9e12742cb92ed01de181c0ec8d931b02252c09c84a9967e34145a8449d956e2c2c54e803d10962cfc23a84a9089e21a4077849d122221ac6c944a98b4212a42f2888711ea16842f2854f0d6e12da254c4a905fe039a254c6011272070e2a785a125da165c0e184a892732adc54e8b0b007a212c59f847502722d44299849f1e0e241a492cb2922ea2b9248bc2d70ded22767e280369097039c29f883111c1018e35e806290931bd437c851b09a9208e07381b71f8a050c40287ae90131c6407347ff879a106c20c800e8ffb011c15e41418d7a11ac641814116a91e2e4148dfd15211cb671a8eda8c9f0e64327469381060d8a33ecb0516723b6c54b467b9db62a52328c84915bd17de2a48b3116762c94570889d1c7916f62dd932b01b205222accb410e6a2d0a072c39f0b7603942ac45a7a82e2d42083c33b021e3fdc0108107056a474c102930f0a83146437d453f900a1102278ca751615130e03c84f109862b3a278c0790ede1e8c57c83350bd62ef440587a5254226540608bb6898701e437f8a7f14860f94aa88d7c857b11ac35e85b7098612fc28882bc896f33d4367961901cd113619985408633317c1f98c5f04620c64217ccd106cd0c6662f857306310f0619a8c5f0bde08c44f68367063312dc04142718c124734091865a84cf01b4396831880cb2a7c0328acd09e22a7c0328acd150a2ae4138826685bf1fb43f7841f0afd09c63998a9f159a1eac4c98b831bea2aec13887fb1f3611045384271959a2a7c5628e270c0e2f8c3fa8ccf1595099e1bb8ab884c718d4328406587462a1455c82711e2e2b0c0328263157a3a0456082df085d098e0328a85153e2ae48ba8ac107822b142d3826704c62b3c83d844c87832a1454f827100ca3c5c56183a313322b2c35b87b90ffa46da032ca9f15720e8c5428065157a45d456083c10b4e2b144cc813915950f0647a87bc80cb0e8c55c8a9f00ca2b042d583c080cb09c478b8ac315722a142178065236d10be2a38ac484e32a7c55c83a304e216dc1e0c7bd0f761b0c56594bf0fee2b3a138cab9153e0e8c1e08a85157a45d456085a1110e1ef43dd86cf0f161ff4138842e8783090c5428a07157a00f48ba8ac1190621a435b80ef15960f0472944f1895e42c455c444d95721f642578a9f29722ec45e94113900a1134089853f0bee13c229fc5a728024032089c5a70f76403429f93ff022514fe2a785a72245044e226811289e3153c2d38de90b2e18cc254d23708e215d2226c44d100a3702226c4a9036e00dc2f58fc4836f039c03287ff04ce457c2de96110d7a098c29f84f10e3219fc08893a5036d099e03285bd2c221af43ff826301ce14fc27882670e3219fc8a693a50c6a19f2215c741109506de31a81b7001d0196215844d00ca10ac2de87ff0fe20c4433d81b7001e1d8407341b7811606da33dcd1d01cd01962158065089b18d43b180e680cb10ac48b831110121ffc03c80650d26113441180370cf6099c63b87cb15b22aac1278ac28cf716f43ff8a3d269645348af867a922f1ffc3f848f582721b3a215c0e70ffe158c02e842a91d71fbc3f6841f0c69234699081c52b2e003a404c079165a039c3e5853f0285113603e87ff0b7a3324088844d027218d43f68c590e421da22dec823006e169c4ac87ff0b7a099c07345bd91a216cc2de87ff01ce20240ee48d1904600dc2de85c111a22c0c56e8a9508fe396c6d848d1827201e42e085bd0b66208c01b92730ffe234407c86070f961fb457f8b0f0e662f0a468c5b30b7a24c449a8cbf1a222dc44688ad515a6236622f847f1a0612643b8868a91a324e440f8823006e170403c87cb1b9a2a42411c53f01cd1f967a48b7c8e232a440678b0e8d2716f436496108ca307843f844b98afe3e7425c800e8c8b1acc17c86ac8c3b0e448bc45e58b421ef467a8399110d15fe32186928aaf200471186350fd913ce0678226837752840dd8176884b195c32d84e31b650c0e39f877121020b2217ac1a102b90a3627a847084cb16a45ad42338ea230ba0d4c64b010506560f98232824b1864aac411b8d1a0104084ce7512bd00de092811b0d7a06a478b8aed006e050c5778fb915f209944a58c2b1a2e065408485ab15d618249ea87f72c1d04260d48f171f722be4092811b0d7a0422132c1a91e2e2bb40a18aef1f722be4092811b0d7a09940844037823604940a18aef006e586c55d4037823610943b781a9006d046e09c8af502362b9c0d48f1715da04940a18aef1c022bac17a828d02a316bc0a842f595d22a2476d899912962a8c615819505ea) (ReplayFast.packedGroup 6 0x13ac37b83bb222d208e10a8a7f10321ccc5be83f901ce1fdc04b807500e601c4028804d009e306c32087891d3e293c1eb960a903317a4535813914ee43b44c687bd9c6a55ba10ac25f0fb21ef453782b1042a039a3dec13914ee1cf487689871136097c34384c700fa1ed63e28a568bd306dc53f87c314ce17a478b47998486294a352c7c314cd1a8e84687992ad9178e04b80930bc5189e3e18a7e83831e9c6169050827f1e0ca8f81c10e321a84b0f813f18be4f722e3c2d718b11526402856289e30f5c25bc7a7195241ba255ce430cb512a66b28a9c881b1a94073422d900a1ee204fc22d1e2e027c073853f11c108b604f88230bd2027a08fc22d18bd027e04f8139023e097c3138b0b10622ca423f8b51167e14cc5218a7f166a3ed425480251dc607440ec89350e821cfc255409f813e02c408f409f82722d4425b8b3f023e097c58d840d013e2d1c3138b0b04b214cc3da440d953a13c425b811f081a1ef2278c139023e1afc3648b0b1032252c27844a989522cfa25bcb3f096e16ec54e81d90b6e2c2c2ae8d330b4204e441884a9966a3ed40128eb5095112de08f86270a92252c61584b70b8e047c15d82590d4512de2a4894b1a2e2c2c59f85af096e2ca22a4cb0b167e233409085af16523c5c59a8e1902721522466cb0b153a04e453a46338c66003a464d4a10b35227e51f89fd16cd105614c8414912f266c688908c90970ccc9358dc31fed1d963d28995189a2f143b285ca801b0e5400648138e9239e2404c33907a51e5e295860b0cad03ce0ea80f30ce91d9686891a08d47157c58d45e58f4a30cc3c044c389862be42f28fc48c77183c63145e58bca130c40592690f21186e2958739276917962618af910162b3c9e885e521f62c6a2f2caf907b22d4c2ae87a9132a33146c4834d040e03242f28b4721fa17b635286690d8235022f2caf916a61ea44ca8cc52052362453f8a430b1a493a261cb530bca2d1c2618b4d101629fc52187af1636172c3d28995189a158404d8acf051e22341eb8ea91af917962618b4d10162d4c60e82fd07ae4b1c56784f5248619a2261c80b16a61b542618b470f1a0aa2261c6d516a21a1c2f28acf066a0fb41fa87d709f201bc171929f05b2423c6988f1b07a617bc1fc87a713be467c4cf84c30736209c86645e58dfe1b5453f8a430f4e277c6be8995198a0aa4261834d0bde223458d44c3875a130c81145e1842e2f2c2dec837105e18ea2c1c0d90ae915a634188488a2b0b840cc806e893b1af438c867f0939134e54c8ae11b9a2c9224ec6a30d4226f4234884885631af41588f1701ce11ce33f87830e3226f43508415988a1be2158cd2d023d04fe33f87830e32587c35089f708d202340408848823f047c09f86bd01ce19fc15886a3082a01f4a8f889c882b047c09f86bd01ce19fc15886a30d4211a4425821518fa3c5c62e42b1901204fa10ac67f0d7a1c6482d413f8272047c10a85b7168e2adc09f8acf042e2d4407383210bde0ac44af896b1d1e1a3c37e844f082a00dc1e38ae51cf21274399879b24aa09421e3c60318be0fbc1e34415827e212c02543c786760ab43ff8de707a62d6434180af0ae90ac655b8b47027e2b3c10a80e716a20c842f7821710962cfc45088c3104e471c1378fbb048600ec01b8ae50f5e0cec3018c5f0fa60ab47af8de707a60fe420d868329424b5c2de8a9c842b3c5c4258b3f166a2c6c5a38ab7027e2b3c10b811f091e29fc5008a4302722d4407393d111de404410a836b0732041c5948fb512563d5c23082b11d1e2e945f3895d07c6226462d8bc518610ac619082170e16211c5ca8859105a01041378899112e227c6268d131c6a2f148e692ef0205085655b8321168e2b3c10b8a7f1402290c57294d304862fb4230826908e6226444f8cbf1c6a0c0c74741b186721e8209fccd110962cfc55b813f03622a7403e89cb0a0e2324472813925ae2d420d8c1b100fa22720d8c39f1e2e17b40718cf322f104fe09f811f00fa039c01b8fdb12b62adc03e803710962ca41c98b3f14fe28043dd81b10bc215448788251153a2cd40f481d90cb6252c4a98d17104e008c4fd91cd0a2a54ba0d8c07d0eca00da09fc393109601f4073813f1fb6153c51592451816488c08b82b0823f047c54e884b167e2c2c10a8ab702722d440d88b47246a3ed42f784d2836304e4073884b16a206c4567807d023e2a7410a8b0b167e19fc1e388130e5a233476989ca878f04e41e341b1956e2c2c08f8a9d007a212c59f81b11636033c0ec82268363039c20a867f156e047c54e834716160854594884b167e06c44838d13004a24949e88b350aa239120d8c11f153a212c59f8b0b042a2ca455b81b1156e2c2c08f8a9d007a0854594847f242647d220acab7023e2a74585884b168e085c59f813916a20ae664d872d113d06c67cc8b50823f04e442582b915ca105408f8acf156e16ec10a8b3f16162ca45a880e70a660c84121847f0ad22d1c33f87190b061a9c0d8844f1f6a29222c1cab70642081c4de82690dea226c39989871fe915a6121849d21e23af21e3c3c7161512de78b879685730ae420ac2151616212c59f8139078f134c5a842b982722e8c42580e50c9e2cfc585821516522adc5a880e70a660c84367871908fe17bc33f8b35004a260c49a87331a221bd424c89bd089e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcaa135c6eb1651079604d80e683830fb48b08588825b1bec28c84ec8063026c499402f8f962be2016c62f0c6500ae017802b2a8625ac450812d146600b40e09543025a28cc4b5881f12d2243c0f284a11932289c1358f1f0062287a135c397123d00c664c8a2703ca1284015803104d500b6aa1812d146625a44878c99144e0794250802b0062284c0169189073a287c135cc8120ee288a016c1e51426550c0968a3312c632fc4b584a11932289c0168a17072633242798c810b56081c5118bff143d00b640f802f005a0dca096c96b103e228464c8a2703ca1284017802b005a04b45098ce3141e09ac103891509e73a341c98c81240504b64b5881f12d232dc2798a23123e07942508c99144e00ac01690551416033c09644f3914207942508c99144e00bc015900d0d6e1afc51d8e53141d02a6054857e85370e5414d44c7983e394a250c1e51932289c017802b0062128451987f71486131c09c8a3b19ba25a44b58805121e228440f8a2f26b638b45078a1701620e5c5118e5514f2287a263c4c71425128625087f7148512862508a0f005e00ac018813914761cf435a8be91ca5131e3fb807d14861f1450d44a199320aec513400b845e002c354411f823e42420f2ca3f005e00c45fb41c1a6b6283a0abc79b02671a042c140e587261e7c4a28020813327fc587407588420f3c78e816c80e7341c5624071856a05b2028c08901161ffc1bd404f966204e45994019801a00648898042809b003400c802b172d00360068a670bde013a006c04f009a298c0068a7b01ca292c3e18a7f036e1fdc535927514b6055c0e0404f801a29ec78b8a67009e293c03e86a2809f003453d8f1714ce297c09c8a77009a298c0728a4b013201440678a47009e0e8453585e91c2e38044a58a5b1a2e3ae40f24051801a29ec78b8a67009a297c5318099009e29ac7aa8e16809f003453d8f17026501360068a7b01ca292c026839d0742293c52380b109e501360068a7b01ca292c058804d14d6003453d80e51496297c0278a5b09420aec537404f801a29ec0728e5514950136026800d100a29ea026c00d14f601c4039804f00ea013402880e514963c7c7628c8114b63a7c52f84a11ef229aa250c45f009e0144072809909422f5a20bc73522b5098e2cf846b137228d204bc7c51f36050a04acf530fc500363d48263001a29fc2f18097012a26744cf8e35104e110c1fc946f0c0e478a006c00d082e294a131c00d14a6098c53f8417880e131a131c5e3100e01d4039807100a20134027826314ae10cc20b42639002155c711875d04c5178e53b85e3001a294c04b8099098e1e9c1fd84071336295c53f8f030ff61dfc39988ea8bc729dc0068a53012e026426387a707f2101c4cd899d14fe3c0c71a877f0e661fd4303946e898f32945e4421582ce01ba0e0ca6b0c1251ba049c4eb258d00360728a4b012e02540498a4f042a1ea44cd899f104e41bc22183d707b20fe452b833b079e131c0068a7f1f36070453b400da5d60032263c5e3098e29da2f1c093149e1ea44cf882720de0f6452b8f9b0429131e11d87a913362dc410a81c11726131a006c385001a0e3220bc7c91d99024e0728a4b071e024c20b8a6b0f52025c04a8099133a267c71a88270cbe110c1fc817b14c6385c2f145e98c12178e30989c089e312248ce8591044228aa049ca4706660394525838f012602543d5899d196e04c406084f106c5070678181c0896f1b04536441781ca292c1998417096e03046b08a5e898f29fc3978a72896f0394525807500e601c4028804d009e0a7c74f84c7096e5022263ca5f14b61e9422f8896896f08842df80452a4e053220bd261045617ea0e0c09701321cf43bf40e5882e07040728a7b14ee1cf48ac90ec882f039453d8c1f01ca29ec20b8a4f09e2025c04980e514f609b41218a5306664144103809506c20d9c1c880c11972291a20bc25f012a02641a38417133626746448e35098e12dc4039128896f070425b8a6b0f8a295c3c68a670c1a51ba25bc1c11f361ed220bc0e5212507060728a7b0f4e105c53f81c114ee097c4cd899f1912209c26387231bf20f5c837441781ca29ec0e08a772a22085653587a70f7a26720e0c0970126070420b826d042a1e6220bc0e5183e29ea10aca4f20a2081c19980e514f6024c04a87a7096e26741eb8cb706ce0d8406083910262291a0e0c0e514f601c4039804f00a2025c04a80990f52266c4cf81c11e06322441382170efe3a0c2f1906f08861cd41ec870f082e23744bc40e584be04e453b821514b6039478b8a670bd229fc0db8a6b1c022664ab78a63148e252c0a8889b0bc6294a351c7cb14ad189e03e8fb88bd3039478b86a481cb03942f48a6a8267299c0db862681cb03942f78a6681cb194c10a8a5b027229dc12f813301ca266452340e597460392099c1330d4506e68038e1b03724caa099c21514b604cc53186ef2ad904ce2dd821514b604e453b80930132153c40c908d093e113c23a8b550b2e3a5c0998a530f7652fc3fb8a7e9033025404c89111a2222844a685e30cbe294c30390068d47085452d813914ee024c04a8a47134a298c2d086a310d22444077890289e7024c04a84f314bd085610a8a7f0fee01e42f48a6b027229dc04b80950132206439980e716fa2e04303882313521bf43eb8cdf00da) (ReplayFast.packedGroup 6 0x375453c868b040e0304066847d0e121c2c1b493cb09e60f5c56c840f11d103de5d38d1718562e744f4855f0ac239042be8fbf1832116406080c5019a2b6407b93cb0cea081c5e54027819e018c59687a3004e2bfc6ea8929125a31345ea88c31292013c6bf8edb165e2cac86d854880cf1f1404f4027819e0d1c0908063165a35c4491892d189a2e0c43588c3104e25240138111163a019c56c8f250fee20147da89fe80cf033c0338bd9086a356a088c7a3009e1b244f4869904fe3954595880d072e076456c846716e61984492879880c7044403182bb8fee027a0fcc73319d106e693c85af13862e8c0dc815081d726f46ce40638c4e04444028b2b0f46013c3ec8ac303f20aec555842d00c62bfc0758ff5131e209c87080371ce652fc56c8e4513de04543d9935680c70aec03182b0885b1e8c39e804e83f31f640888805163a2b0c59581390f46013c39e81f915560c84a5f92db15b22bfc15892790ff907e63d1804f0e7a2c743ec8111100a3ed45958139085a2b641cb89c303f22a44370894b136a1e2c1798fb9161e0fe419d8fd312dd1b865488f4b1052383c58741f9885a2b643d1804f0e7a2c743ec8111100a3ed4595927915fe14cc0fc442d8f46013c39e87d9022220147da8b1d165621846868a91136a584c68b893482231e8c08841199a3a10b2088cb3301ce04640ee8b2d01362b0c0888ad90dc21ebc58780291556085c8088a911faa36fc57f46e1966604640888ad9009e2cac07381dd01362b0c09c8fb9006e027c6278b1d0dc22c3c7eb8a9103b210b4303806124ea2bfc29987be80c30f64555806109dd10b652a87ed085a1fc23dfd2f91a551b860278b3301ce04640ee8b2d02222b647dc809f189e2c7452a80371656026c56181392c5a2a447ea8aff149a1f94303842d0fd9046607381b708822272088cb3301ce026c561804f13d22cac0ee8111165a1ebc0148aab042e0c8408c83d707c60f943eb86fd0d1a25544af8cbf1706209c4c28da517761e6474141198642085c08c824f013d044659980e703ba2cb4595836b01362b0c0278fb9006e027c1ec83fb02221b8437e87d719aa337c1278aab256249d454888e915fd1b8659980e701362b0c1ec81dd165a013c59586e11556283c587905d1522472c3df8b1d13722bfc0e287331065283e5998b2b009e02c493a8b1d13722bfc0e287331b59282e3eb819d19aa0fdc16b884883bb350c0ee4a07811a02242d8469580f21a5459944118822352a449c6a311260932502cb7f0ded27ce28e9262885b10b43b0856c93df037408a8020838713d489081c293d7463c15749c18e661cf45be809e922f245c88b442d9f2610b2455c5e312ee1c3a434c9fb01e5050603185a10a9e221c4e094c910d222ac6a44063816204e403182bd0282011a466c1d703a223324f3c0dd0719047e3608603023d098e3608263023f321408f49e381c6317c3e989c8815b02b412849dd8c863e724edc3330c3927261cd9344938f10749a78cd8938302c41d18c8293770b9c62f41b5836a2c924dcc5b1001e50643f8414182820af249ccb371272151c04f8079165926a603d88b7064515b6211856c934f19fcb0f86a693471ae48484991930e252c682897d1bd5263659b8baf152926262218983858e0f9a4bec1d11045259e31980fd0d6d25967698fd9071a0e3c12b495b95863c6c57649598d02035a218c33b0862003a3a3ca010e8e27d2218c41b0861255e6488b52929b1d047e541e1a3de4bac3b1876103c1251606e822504560e44a938020927b2cf459393770c1201e4599493b9cd612cc356493990c22cda49acd2b15fd24ce4be8b1e925f3b6c547492587ca4d820eecfe70d7e077248fc7c3013d245635b84ec9223117c5ff868b059a23ba44fc63309d91d96801868e801b003444f402b805600343b240f3801a03ca2f0c00d0bc116f600685bc860700340158302884b00ac0068424885700ac006842a8e370034015871a8dbb003401586dc858b0034162463f801a18fa487c02b1915211e0068846921700ac0068be69213003449d4907801a2faa481c00d0056422223cc02b001a11e247ac02b001a4682477c00d261123ae0069180827700ac006813a91c300ac00691f6851f0034015828e855f00ac15740e98056003407448dd805630a2466c02b001a487244bc00d1ee922360069552908700ac0068fce8ceb003433a40098056002241fc00d201d20ee015800d14c120e6015800d26f520de015800d1311208e015800d1bbd207e006802b11190b26015800d05912076006802b2a7d0d76006802b06b90f7e015800d07bd206e015800d1dd91896006802b0c492066015800d1829103e006802b081d1d36015800d0e990566015800d02b10f9e00683e6848b00ac00682448b1b00ac006858c902b0034015892e86a70034015835290230034015914e823b003408e44b3801a12ca3dec02b001a412a3dac02b001a41b23ccc02b21d51e56015800d20891e36015800d21491bbe01588108dd700ac40a46b780562e42352c02b001a2d8a351c02b001a210a319c00d005620fa317c02b001a20722fdc02b001a20e203dc02b001a01ea2f4c00d1035178e006883a80b7003402d4557801a20da279c00d172913b60068d7886b700341ad44a1801a2daa1c9c0a109d615a2195c7952626)) (q (ReplayFast.packedGroup 6 0x11843f2889911c609bc020882b105e1adc39b80c9117e23045ea871d0aae06040eb83e503111f962308459197e023c38e83968fab085c11e91c711321efe65f8cc5139e1a323dccf170cb1103609c8ae1020e2b6c29987b70b7616bc56a8ad71e2e2b6496e840d15b9055e2dc81568f1753645f24695a57e1a523c4c421083e003c3ae871317ca146437b83bb0fad1d6e997920107191ca63948e23001e15fc5bb41c580f21c4c3ab81c5001e351c9f4455b8e461fbc7fc86bb065507061f683350b120704a0f819103ea156a38fc079039e0fb419a8df90b124bc40e0941f0736235a370c99f104e264c5c1840504ee10fa358c7730856069621e81a508891a6627995e28cc72654662834d133e209c4c98b831dce0dc44d88557014a435a327c7630afd189e6a180e68b83205c3c145bd8eb616ce14d8a2a8b43463c7368d7c8ad72b240678a968a93152404f4569814a0dc22a4c7c3004d05fe053817f02b9150e5698bd715b9127603c849c820f06dc4188106896b05b41e7447b8c5e2482226c53500b62482010c29f004110b635280ef1b7213ca07bc96912d6220c4508827135a369407b41f383e6095a207c41d17350f8601e8d92878f2144626870912920c0a19bc33723b50e7632a8444873324bc57e41b5836a2cea0c7c18f03750e5e06480d112290da63d2899d1c6a266c6b682ed27da118c4b388f686ab17bc48c432d9782576a171ca9107c22bb216dc60118be17bc96392b3124d055e235815726b10aee347844f0b050ae63008c5f0bde0aac2b4429580f21ac2149c9df167508b687c885d0d45070e10b8c6082a74c5c3d3411985260b6c14a4111872a3da2072c33502f60e4493583611b8608a40884099965627a43eb856318b21bf459782e305b235ec7418d7f1bb21ce469887330a6a2bb4468891d0c7e283456c406195562cb4030809b165d018e2158ff080c3009c5998b310f4e266c781804f8dfe531a013c0e702722cc40138aab0642013c0db8b2b0fee018c59680990c821ebc3c48ac3006e0f5c10b8061198e2a441fd8fd715b1026609c8b31004e2aac190804f036e2cac3fb806301321f5c2c4872103360394561807d089a39fc01b8ad9073e0fec548927b2049039602787f7013206dc2c4817d0fae1bf458781391662009c555832100c62cb44f4821701ca0f8c08c8b9d113622f480b903f1cfa16f208cc04f0fee02640db85890322018c596813916622cac0138aab06421f5c37e821701ca0f6401b8cd915b20f8c0be89e911ca261c6d28d7b1d061d043cc409982722cc40138aab0642013c3fb8063165a0f5c04c86fd0e3e35d4561821701cb368447289871d4502661eb81391662009c5558321009e1fdc0318099158601f492d803713662b647ed8c4f1de2039204cc063165a013c3fb81b719be0f5c09c8b31004e2aac1a3821719aa046456c8153031a181c04c418d9faa1b3c7e441198642137c66383f91381044e3eb8cad0b11013e02781071655044619a836306c2235c5c78051233e06340bb80d6820f027c073853f1f71013e04f80271556018c59687a30ca6041c58780e71f72013c09c807d1586085ca5f873d15b23e4419d86fd02262a4415c8aff105204441e3844f0d1e25546208c5f05e60fe47af4113867604e42dd864f07321b3c1e384b50cc6549c2b58d208223041c58786530c0e43c47da8e45074a1a0c0734107813e1e8c027802706aa027c696809f0f46013c031802702222cb42ae8aab13d22b0c0898aff020e2a4438883210e7a023c7c8886311c6258c4c2870b207a3fcc96b95470efe06ac1f28798820f027c01383990bba1f040838b2e8227157432980271556018c596848f23c2054454841118ca63ed458e809f0f46013c0138aab00c62cb44f481110e7a3d5c41b883a8223189c56140f7905e1a8a013c063004e2c3c088927525622bfc5488139166203dc59581b70b66044c04f87bb163a1cf41cb8d0315b2119cac640f7804e2c3c08892b1152249d457f811902722cc407b806303862c745ba822d013d070e95892750b4232044438397038508b65988edb12a6209c4a58ba71a061ccc073847b16f904660138b0f022249d457f813916624ac4548900d0f6e1ee458e85b3072e2cac56c8edb0faa252a088c139004e2c3c598880501621fdc5958b1d013e046454883a1022104660138b0f10c22b641cb811196ea1e8c57f88291e2503de0138b0f016204e407b8805163a2cc40138b0f19422bfc59580f716ea0aea07bc027161e019e32080e68073181c49a402780722cac0138a9104be1e8c0278d1f15fe019c3fb809f00c6150c5964067804e2a4468f8aff0f46013c01c8b2b00c62cb48e595fd163900e60138a910b8220148e44027804e2b0c1ce80671656201411680390f75019e0138ac300fa00dc033802715860e740888b1d1caa2bfc07b860700fa1e8c027825f0fee2e04399853300c62cb422f89e903b23b6c6668e13216a252c0668b2f0e122e745d3811912221abc1248ad8822303dc32987a3009e009c5618063165a15dcafe8fb5065a2bfa07bc027158601f401b87a3009e018c59680f7163a57f457f8e8b0fee019a07bc0f712961e8c027802715860e7472a8e7715fd03de3d1804f00c62cb40138ac300fa00dc1ce89e9173a30ac46780f7163a395457f845f17fe) (q (ReplayFast.packedGroup 6 0x856a50838c80e30acc1568071001e133c10a42d1889e3152161c7231bf213d4963426181fe12ca0d0c4050d49063e91e836e83030f341ea83f1037505be19d830b061e0cfc1e6818f071903563fd872f0169029e1d680a70e562cd41fd8ad9050a26541fe83ff07f233146c4820707b2267c413899d1c6a266c5b88f0304c227a43c8872f165603542228d8306422aac0d08b2d042205bc30390ff030105be5558ad913d21fd40b792fd0e66003c357823b112609346338c17111e0b8c42341a196561e0c360871715fd03560538437004e2ccc1ec8285132a33141a68183075a1cac59a83fb15b21e443978b2b07fa0ffc1fc8d89040e267c413899d1c6a266c781826113d2068457f80d5155613bc43c86690f3211ac3bf8b0f0e7e0f7a06ac285132a0eb4053872b166a0fec56c87910e5e2cac0ec8a9103920f64662834d0182264c68983950b7a3ccc58e80ef01aa15f20d0c5330efe1ccc3fa815f8c0e39da053c285132a33146c4820707b20d344cf882713262e0c4cd8b71115e32fc13083ad1dce10fc21e90df15560c6c3e4879105862cb433f87830e3219a43608aff014e10541db40a783060684053815f10e621bc2fd842b185d0b0e0e4818307b227a410882d105860edc0d080a702be21c4439886d0dd617a442384570d150b4606089e91152229c45185e3108e1a2c230845708ba2c3c3758aff014a030c6e58a9115b216e40884261875a246459883ad004e2ccc130860706262cac31883a11639098659883d9075a0e8c15e8ad907f60a144ca8993133e0b443708cc51706209c6c4834d18d6372c773843d116609840528123073d0e8e0138b330f4e267c4138d99057a2b621d0c2d10f4d0cae397879083db1dfc3bd82cd09c613ca06ac5770c0e2bb41ec802716662cac7da87a9230e18444ca899f05a233144578827166203541fc87f50e6607b4222865523bd07b657683fb15b20ff40138b3307b22cac3d48995198a0d3406082d11662267471a8c4d230e0c8418f8437155607b40be90d105c62c3c33083950a662bfc02285b9232907b659889e90f32198206ac3d9069a36244928ee7087a366c18d807b1152035405383b70f920b0a06ac5fb10e618cc4278027166627a406a815f0f7a07b41db42d195da26544cf882713262e0c66283d9004e2ccc3b7832b0c0e246415e82d115b22cac1fd86e1215e42c43088ee7135210f2168caed100e10cc168432b95da0c4c3e28b2b166a201c219879086272bb41d083130f8a0cac59a43a1804e2ccc2bb87a715da0f643b789951326267c6628b83104e36241a687c5148a2cd41958ad907f631ac6e58ee7087a366c13088b3014a0e7e0828323116a217a189c02716660f641a38ad907f62c743d489951326267c6628b831a26209c6c48c6b087a081c11d8261062a2aac189893486571fe419587ef0eae1e42195c02716661fe43c28b2b057a15b43f58513073e2b0c99c906706662c3c2ad8b2d1c4e2a441c892f10f1e0cac3638ce50b950e7e2b683f9004e2ccc3fc8aed07b21ea44cf8827087a0c543c5871305a31f2459742bda3c62f942b64017883a005c20e865323c60aee20e833b0eba32342eb81bf0eb50ac60ec8a90850b009c3d28b3284ff04041b881af1c7109ae5f087cc83cb0d048d341c5a17a14541e941b780f64d02058c0b1028301e45b440b180ce2b8c05885b50b72168c0db40b180ce2a1c0e280b115a605042e640b7a4de153c37a86f3040242e405b859a8283019c5718adb0f4a267471a81411db62b82058c1c50b3e01e456b8adb150e2b6476b80b0838b01e456c87fb08820ed20dbc34316f653320c0c7990cbd05063ab87f90f5e29740e287ee8163019c3d28ae280cf09ac57280b103ca06043fb81410b6e1eec03383a2828304e4570826b15ca1fdc0db8adb00f22b640a081e501622a840c08a8715a61b3c4d2900d15ad09ae3ec86590bde07920a0c1e5030202c40238aa1150e04e40838ae115b609fc569826b00f22b644d28ad70632050213fc10702720c6415e426b820e2b6c09c8ae115a614cc0c08a8701622a8401e8ae50e7a039c66b82ff08fe2b5a0f2c1e503022a1c0838adb02722b840588aa113322b4c15887f70509079678b8ad915ba1f0c57287f703ca02c40c08aa115aa2a1c55c919b042e12c207cc4530d1502c6058810715b502c60c08a8704d602c456b86530686076432d894b1a2e03e415d927484d706045438ad51e2e2b640838adb073e2b4c1358ab91c1e183413f834284d70e7c5698ad51e2e041c16881811896380c03e85ab0fee3ee41a1826a873f2b5408382d102722b8456d8181150e1ee476d87f71296380c615919a85a304e4570810715b6060454386bf0d922b4c168854285771fdc1cf418185761fdc0c0839f936e17bc01342bb8302039c3d781810b7617bc1cf8ad320b22b7463c8ab925622a8410b87b70d862b8456886511a9e3eec37e88bf14162f5415c879b05750e7e0c085bb25621edc09c848f0c4e1b3a0c0cad5020e04e456d8ae103020e7c56e83a10f76170c2d78ad30686293456b439f873e0e863fb87b8873f5204142418187421ee43fb8181050a2b720c0c6870f721fdc1d0813903022b4c367840c83032b5409c8ae107422a841cf8ab9042e1ee43fb810715b604844ea848f0faa24ac10b832108b2) (ReplayFast.packedGroup 6 0x2bfc0138b33067e013c56180a715da026456c833b02222cd4030876f0f822cbc6348b2d0e3233fc51582b518862d647d591d303020e3204ccb35004e2ccc19f87a713262e0c620899b16e204442bb876f0ca60dac203837103be42bc17985a5035a2bfc1198624809f009c599832515561e9c4c98b83009e2b6404c8b3508ce2f4a04cc32d004e2ccc030832515560cfc3d3899f104e266c7818995197e194c1f687fb196a0264596404f804e2ccc03083250f4e266c5b881110aba013c48c83ed01ca0c4c59681cf0bfe31643398231048a1b62189c3251556013c48c83ed166a0ccc0138b33067e1e9c4cd8b711e06044439e8ce11af611d437e86ff0626192459787ff16b219cc2a9404f804e2ccc1928aab067e1e9c4cd8f030e5e32d4597804f16590c9608880610aba00e4192822f196a0e7c199838f0746525c8ce89a107da0e1c4a38412873f0cfc1928cb5166a077c3398030864b2cb4192832d95da1f1459a87fb013619c2192c25f068e009c599833f00c2157419a83ed050a26544cd8993133a267c65f8f0316e22e0c65b8827068a37c4698949706c2030456c839b02162a448cf8129193a0fe42d083130d1a305c0c783250d490c4e19f86ff165e0b8e1568c58848b044419f80390f3619fc18985908253073407a812a82230444561812905c62cb2094c129004e2ccc030833f0e1211846b64129804e2ccc0308b1d067e0cb43d2899f104e264c689899b191226546268b2d02220edc32989e923d631642e58561057e1164279855710fa214c1cf8aab0642110c90480c502520914137439f932a31340308b1d0ac203040888ac318b20fcc2fe899317060e7c1159497094a2b645208dcb15d90e7e62c856107e603044e4432d82222b0c171ccb5166a009c59980610f822cbc62c85cb089e407a0a6cbd118b104460888b2d0bfa0b8a088c39f065a2b640138b3300c20edc19f8b1d0f522654626899f104e47ac4c98d131882266c6448cbf014e15744f4871d09da172c2b08d71102a117c060871124722bfc2f0887f0b7e2aac1dc8395022201140a681c901de110c2be862310450e7e0138b3300c20cfc3d48995197e136c1718b2d0e12375a171c0a715da4b1c31b87fb166a1f0459787190cfe17fc171432d804e2ccc03083b7067e2c743d48995189a267c41391eb13262e0c620899b1e06331465f80a715da194c1b88da317b203fc773841109b647b4963832d271221ec43e84150c6e1fec59a83b90c660c6c3a2432d804e2ccc19f80a715da10440308b1d0f522654662899f104e0edc773899317060dc407f8da3189a47ac6208cbf08862dcc1908aab073e2cd41dc87c10d4a2cbc20a87190cfe0cb462c441593d22cb4384871a873f01840138b33067e2c743d48995189a10444c98b83076e0dc407f899f104e47ac65f87fb073e2cb4384881c882301840138b33067e2c743d48995198a267c41383b71dce264c5c1837101fe2f646d18c4d23d6344c4cd8b710ca627a4279887d03b6110c5b98823210624ea206c20723810f7e0d581af0af90ede1ef83f90ff62cd4233872b06760edc62c43df87f200e462c87f107f22cd4233872b06760ede7af82a8874716cc34d435b998a409c62692330b96158440a828f1afa0f8c41f433f96620cfca888ac2867f0edc598431388ea2f3a091c99317060dc44cf8827132a33141eb92c7087e0d3437084db0246060c34c41df804e2ccc56c87a713262e0c62084670e7a072c61f837110ca15e458e40618bf22c3a01cc039067e2cd201cc02716661eac4c98d1303be2c7401c831315b2018440086350a8a162c5558243050a264c5c18c6b07450c4e03088010c6a0c4cacb406186b6018459a863506261fecacb8b3486b72b640138b3300c22cd459881df163a181c4f487fb0f4e266c4c98b711706344c6108c19090623ac1ae8b9315da110459740619662181c0138b330e7a072c56c80271666077c58e860716621cf403085f9161e1e944ca899b13262ee47178cc516e2310468980ef0d5e40d43be823b07160d6c84b8d6086b71214241836b13d2225c259835b03d62aac73e838f15850f561c88c9d0743467c6f841df83be0e8456183b7814e0e8e7cd8aec8743077c403863100622cd20efc631166a17745988631166a00b403081df15b20cec1d0838d03020acc52843a1804e323c59941df8c622cd4203860707420a12030c607004e2ccc1fc83d50746009c59983d516620edc30389e90c621fa4211841f163a2b64576806115561e9c0ef899315fe344c88087a713262e0c4cd8b711a061cfc1ae41df804e2ccc57680a715862c743d389931706373454881df08221e42030c0a71586097c1cf806087ab0edc1fc802716660f543f4842315b20f7c57f85450b160fae8588aaa87bf009c59983d50c622c74303848f0f56264c689893487ab0edc59a83d51f3610a21eac4190bb90ede1fc8635192e0edc7cd8b30876f181c3b7802716660e8e59a87a7074320f44c943138a420c4c39986070cce0cfc59a86310c6a1d7c3b18b2f1662009c5998b1d13d20e7c59683a115da03541428ad91326324461f8d1311d50e860138b330dfe3fb455589e9014e2b0c97d8ad90f5230fc9da899309fe120c5c1835c873f32d44078ac3014e2bb219fcfb90cce1104528431386220faa171d5451091)))) (q (q (ReplayFast.packedGroup 6 0x704598832104fa009c59987a913363224018831d06660564596829115da1e440fc867f034e2a42148c33307da37c420e8cd9066e081c2098268838300c413e80390ff2026c0e0879082b30564548868700722cac0138b33010a2aac3d4899f104e00c418e81f91fe62bb41eb8df111ae02720acc027166600c4199827d161e1ea44cf88271326344c4cd8b71132a313418e839128120d8c10383d7074635f2042c031063a009c599827d161e27a40428333283a0e3c14f820706c62cb41f687a5186e11845768791132a266c4cf8459013632fc5b887f916622f2c14883f907660ffc1c3838501de08ec35781f102b210aa148c027166600e45958031010a09f4587831d053e2cb43d2899f104e264c689899b16e226546268333071e0d8c1eb941d040e35f41d182b1087d02160138b3304fa2c3c56c87a9132a313404282910abd0216018831d004e2ccc01c827d068e0fe41fd8403080a256c576833507da37c4103822f065a02143fc81c0865b2bb43ec86d500ea0acc4408a6909f61a92148c027166609f4587803916562b643d4899f104e264c5c1899b1a2200c418e89e906e203bc14883d707da35d4370843f087a1e4497384db039207640eb809b15221fe41cd8f33028e2cc457f803b063e208c22f8533093e22ac285429199a209f458780310fb22b641968aed05222cb43c8809b0ff22cc40138b3300722cac3d4899317060dc41b7899f104e265465f831d13d20d9c9df820715222f2c0ec80f1087e0f7412488f4865b009c599827d161e00e459587a9133e209c4ca8c4d063a0d1c4f483ad066a37c49df822f15222cb40ec8fbf087e110c16383e7030e3582018c31d004e2ccc01c8b2b04fa2c3c4f48b35123200c419a83ed1be2202c3b787a9132a26744cf8d61189a38d4413832d08ce0fac9df822f15222cb40ec80cd1c4e2f5c7df8661087e110c30b82c70a010fae59a846715b2009c1f58b32865b009c5998039165609f45878919166a0c741f6833506c61ea44ca8c4d0abe267c413899d1c6a35847e2834713d20e4454881d9019a389c33087df09c240944c1843e863b030418e43258a66105a18ec027166609f46b08b0e84fb009c59980391656013c18c831d01c615c45488e270f52181c4ce8cb7064a03bc13e85950dca0cb4289427d863a317c48c82a904fa0ab4698431d98be0afc3008d7506322cb4301804f004e2ccc01c8b2b13d210bc59a8919055200c46f8944b07d20ab45b7880b040e08ac0de884915561d643d385f1132a266c4c9899d09aa32fc6448b711a2638d4088868d063a2c747da84ee885f317c18c8027166610bc5768df128960cb411583f907d62b62217d339166218046ba8c5f0a2a2c741428993170610bc54881f91b9a2aacafb8ad8885f009c599803916564ce4142899d1c6a266c78183191662317c15f86011aea2cb402789e913922aac217844f0aea16e457f845d1fea0c0c99e442f8c0235d40138b33063210bc5964515804e2ccc18c86011aea2cb4142899d1c6a1454548933f089e10be61b8207085d145699c8b310c0235d462f803916563b6c0fc8aff1556167c1158d3906cd144e0d487908a0313cc89a44ff8e7e44fa277c6570af613fc21244b18d064952229c211247a4aac87f8c3709ca20fa219c08b23150be617c884f0ad2034c0c3936085f3216431990f905f20dd2214c59f21dd10569d78c7a80431a044ac9527072200820d3c3911da6069c77880b901ae0082148ccd1004e2ccc3d68b3505222a4434b8aab13262e0c20a8df515b110560138b330c3a0e445878e4d06c50a4676e8b3100722cac4f481d903f22aac1178367292e05d40608ad9165e0fec142899b132626744cf8b71170632dc4138c6b1b9604c40948b73088608ec078803b062a0a443608aff049211e475841f9804e2ccc3d6899f104e267471a899b1e0600e459581d9004e2ccc4f493011fe60fe4487865f03f23fc2209c23b0429104628081de87731fe438f43b7866a0e4420e846f19b206ec1c343a380722cac0138b331f7e27a41c883a3163a49ac0bd823b07f215b4648843f087a463c27d81d103ae0bc444f43a380722cac0138b331f7e27a460c839f07460fe41c3838501de08ec2be81f919210e8e21e918f23d613b431988b305e232421cfc1d107be10fa19fcbd70956010421c826e867b038c9df404f809e0942196c33326720fb404e8cd9126e235c6f88f6100ea0cf2192c03916560304071906b15210c4e9f6846285e7281ca1442eb9a020ab462f42dba1fe2072164c7570ff21e243f742458d821712119cf5f18bd0786303835683bf18a42fd8940839f1cfc16441118d061bc428c851711922e3a072ca2b056a2d6204cc09d17120acc2bf404f809e2cbc462879f00c3180c16d404f82ca1a0c3258ac3014e06c45764039804e2ccc19f804f1586029c576809902221e9c4c98b830ede00e40728ad900c22a442d481e125d647bc9a583f917e655041b84061809e2b0c0138b33067e029c5768099022201843d38995198a32fc01c81211ab60f5c0f087fb165e18dc9488b2d0b4a164a072c099067e013c56180a715da1dbc06a40998222039459a809915b2009c599833f00c2013c56187a713362dc40538aed00721cf40e78d651521073e2d2833b0d36043c51582a30b32474c23a82ea81cb) (ReplayFast.packedGroup 6 0x11145b983e3113d027e01b8af6809f027c5a9403987de00c615681a6804f005c154803115860a144ca8cc5004e00e40538aed009e2cb40a9880b035e30720ddc2070cd106be1eb92c70696081c27a866882a7005c15480311586029c576804f165a054c15687190cfe0a144ca8c4d18be2c3c21d855f137a113c35d86a082a7005c15487190cfe00c45618285132a331401380390df21bd428d89f70cd21a84103834b07ae30743c3880a809f00e40138b3300622b0c1428995198a005c15480a715da27a48ea804f1016054c0d787af161d06be108802a82a7009c00b8039101600c456182850f7e2652042d51b0df21bd41bd851b0ffd013e0188ac3050a265466291d5010a2bfc62680a715da06ec26d8fbf258e2c3c62f81af009e005c01c8b2b004e2ccc2cf85b91f6a389c548404f80622b0c0138b33009e054a0d7c017055200c456180a715da0ab43898207042e06ba0ddc76f010a2bfc01c8b2b004e2ccc0188ac3050a267471a899f104e005c59a81a50f82264c68989e9107e13b42f1805b238a22dc4908aab037607ac54881cf03c2102c23384350c6616f46ab8b1c83d7076425541e180722cac0188ac3050a267471a899f104e005c59a81a513d213b43b78aff039e078428081250c65078600b8b35050a264c62080391656185c3a887e2839f005c59a82851326310401c81cf15b216f47da9034839f0a144c98b83215d06ee55586c70ede00c45618285133e209c4c98b83132a331401c8b2b0696492410381d9152201140dd843d062a0c8c14b8f41072a2b620ddc0391656076454881d1002e2cd4142899b16e2119c20485bd0c661d0c58e41a5924a1f7c87f4085802e2cd43e082a900622b0c142899f104e267471a8995189a009c01c8b2b014e2bb44f48bd7161e1ebc405876f034a117462f81bb057e02120ddc0170552009c599803900622b0c0538aed050a26546268bd7161e1ebc405871318be0ab43e98d7d238a081c0d7caab034f0ca417341a5802e00e401382a913d22cac0188ac3050a265465f8c4d1336344459a87c117ae2c3c0538aed0f5e202c3b7899f104e267471a868f0d160864042852d1db21cc432b849915222c7423a85a303c1021641f870d124a075c4bb840b0812425403d401780722cac0188ac3014e2bb40d28b310ff21ca458e92c1161e0b245978085165a0a144c98d131706266c5b88995198a313465f89e9002e2b646d18838834b0214596803115860a144cd8f03132a25b465f8027166600e459580a713d21c740d389df0dfe1a3410881bb034a073c0f584ed0c361cd40d741eb850a00e4595899b1e061cd480d41cf850a267471a803921fe2caa0d7c8a312260a7470a86de834b009c599803115860a144cd8f03010a2cb40d386ff0376265465f868d0422277c38e896d014e073c0d281af0e66228c489829d09ba1b7a0e7c085165a009c599803115860a144cd8f03034e1bfc8d881bb132a32fc346821113be1c744b680a70d4a2294476829d09ba1cd436f41bb8e763f2a0d7c085165a00c45618285132a32fc38e899f104e266c7818039165627a40d781a5124a1ccc80d84ec834f021459687d900622b0c142899f104e267471a899b16e200e459580a713d221fc44081a7108e0f9449281d724ee111435887770d5a047432e41a780722cac0188ac3050a1f640538881165e267471a899b1e060bb427f86a5033e0744368865b034b00c4561828513262e0c0538aed0c0e06b40d78b8906e22b620acc217238a070c1a58187108d02163ec80311586029c57680850daa0b2443f888116621c6433f8027166600e45958159155606942998aff11be1b041d78b0e834b0a144ce8e3513362dc401c8b2b034a195c330831b03a21a9421591b4834b0a144ce8e3513363c0c01c8b2b0f02073c3bf415980622b0c142899f104e267471a899b16e23c0c4ca8cc500722cac4f4887900c60f9427685311d06073c7f84063864249dc22281a503ae1e64031408580622b0c142899f104e264c689899b16e226546628c4d00722cac0538aed13d22cbc0428159034e2aac43c935503762cc496087f91dba2c3c39483d721a22c741a58bc5170a0e7c10487b4837700c4561828513362dc49aa8995198a21e43ec899f104e3c0c01c8b2b014e2bb44f493b70e6a2e4c1908ad91fe208ec157833b083a14ac0db838d034a06ec92041a7965e02140188ac3050a265466280a715da07040d38b3083833b7416186bb07ae3c3a0d3cb2f00622b0c142899b16e23c0c4ca8c4d004e2ccc01c8b2b13d23ac439a8b9303fa069c58781c103d61c04298841683d7434482484ed077e1ada0e0c23b00622b0c1428995198a029c57681eb04920d3c56c8711072a499a0d3c735050a266c5b88eb1133a38d47818039165627a408f8aff0a6611f4466866082b300c4561828513362dc47818027166600e459580a715da27a403483f11bf22cc462f81911d621cd45878cd903fa172c56c8d61088e44247358396810b00c4561828513362dc4781899512da009c59980391656029c4f486fd190a1c8c0be8b311d621cd427f8417172607f429884ed1146244c0f7844b0dbd00c60138b33063a021455587a9133632240e08b31064200c456c8159081a37c20acc085155600c456c802716661ea44c98b831bea2bb2018c0851556)) (q (ReplayFast.packedGroup 6 0x73e32181ce8043334401040d59f36035209fc67f027d0e961c784b687470cec3ff43938a9e12e21c2c68125b10e0e2a78428868333dc1464061868201820b2c16504a10dee661828c86f330e4146401780f21f1c00b43598bce009a14dc29b14561a6c016825301ba0d3a188c51f0ece1db4188838c86a7166c28884a709150d3e087839507110cde3e08282865b09d414890e5049d0c76340811486131f1404f42ff821e45da00ac0150d290b7600a895685a7005449e42c9802a517a161c0150985003600a800c856b00549f342b1802a4f82154c01507510a7600a83aa852f005455a4291802a2cf2146c01513f90a2e00a880a850b00542e44283802a2d2a140c015074d09f600a8ae284eb00545a7424f802a2c2211cc0150b99086600a8b2683ff00542e741fd802a2c620fcc015159907d600a8a9a83df005436941eb802a1b2a0f2c0151689078600a86cc83bb0944041828d0ae9073e24485ad0b21069e244856d13cd066e2bf87e91e7d05b63898df90ff205b438982c90eae01e40ce83f705ba0b5c3c58d470be105b638987f905921d5c83387d71aea1fbc275911682b72f3425882b3001e28ac2bf8517275e166a0aaccd9233e0cda0a5c2750506499a099c339096902ae65f824b049203dc1308485090618bc31988fb1242221429a87792906211c3b2815b08c6031c05540f7821624ea038c6f500e21bca070c7550c5e260206cc54f1c8a0cec07080bf02e605b40078419070e0e3499283070ffe03641bc859481b30054326859d06b20eaa01cc54f153a03dc5a88f9b00722b9419d90071d2e043c722851d01c2036405f85ef02da1932070c33b03fe474c1c6403981ee2d4454e804f02662d1c0a58acf02de26546628155018203840e1834f17f22adc10385ef18be00e4154416f8f4e013a0aac339153a01845aa844f0c06180407b8b51029604cc1b58f9b0a9e4ebc23880bf02da280ca69414b82662d1c7cd804f066a4cfc1f685ef089e27b43d3820717bd04ce7cd813302730fb41e04133809e0dac2d1854f159e041c00a872302ae3e6c2d1854f0c02180c19c8061275e4d5c05f816d2656052c0a493cd0516236a07bc0150ede03da096c5ef0f8e009a083c0c101c232142b9813327f103de2fc84c281db01e4939403380662c1a073c079002d019e0e386d0806f075c4be4015802a00dc3d187c500ce013a048caaf152a0f84581407d80f21f2c00b406780f2005c00a87cb006d01760fa82808053195c32d853306110056073853f02de3c5c0138015123e1fdc16f81e10c9e1fc200ac16f005203b40b78f17012201f409c802700ba019c3d18015157e2b045628acb22fe38040278abd0fee12743eb8cdf158e03dc3998e9b0776063207bca9f064252e48a084df12c61a2492740158a921fdc3eb8cdf07ae136c00a40ed82de3c5c3038fb517021fdc0f087f0802b04e400a80670a921fdc0ee80ed1626093c55340ed8272009c0ee8549002a019c07689f116422cdc55794690486391c4d780c907f210142018e9b129e121425980f71dfd03b603380ed049e2aa49b48e47051e231c4718931130a42bc6d18c130c66208c4238ea2802b06d400a94e681db007c00e883481230174033816f027201f40aa812d17162dbc07681cf0f4228ac38c8029032e064478b810707a61b8c0d38b810c0e024427d83f90bee066c0be86fd004e028c05c8b6103ca2c8455789391c02090c54a8bd31606170c4658149191200ec72941e583ca2afc4e88ac1153e090c190914117a6241c7c28741119632fc626924f020203dc6448fbf08b20d4a0f2cd19139a2a9c554881d197e241a0e7c16f039e2dbc0c88b8b0dc60f440d381e18ec202420e7cb6f02aa05bc0968b8b01da3c5c2a487ef17020f142a0809082ab05bc0aa40ed8f3a03b2096c12d17162dbc0c889be825b05bc78b812c83732c8470c8b02835f0ab419c83cc831b13e427586f683032af47fa8a9e8123108420f809082df05bc3fb87ae82df17bc2a440b58da219b202ec05d0bde152402e87f70f5e02d20b3caa915fa3fd459241518d060792089c54f1a42045202ec05d01cd041e7b2858880bb3c5c013815100ba3c5c0dc802680bb041c78b81cf00ba1e6c341807d022604e40c682d302ce009c19d81810dda1fbc48f4167867602fc0c88b6f1a9618141de83c309d60e3437b816f04ad01760e78f1700ba009c19d87a11de2059c0d781b9883a247a0d7c33b071a19e412b8b6f05662de20b3cf1700ba3bc405c41559e2e009c0a8c7f7123d044e02e810700fa073c78b833b195e07742398cff0cfe1c643d8867901720e2202ec10700fa073c78b805d0372039c23986bd05fd0176073805d0b56041c03e8139039e3c5c08981511a420e9408a855309120554044841b02da24320aac107012219343fb8a5482a328ac096c2b50725044e3908b8b0472044c3cd8a2b056a079478e91d3013a0e0c24485991f2a04b2089cb8b16de0cec7228d2101db1b9c0b383d280bb039c02e807d02aa073c08381511e2e0cec0d78d2103c21ecc08a87d719be0fc427580ed017e0ef41e18a050719017603e81551c8a041c09c8f1706761f3c02e81130b121b9c8b041e19a4227ba0e7c107005106be03e81551a4204548978552834f3c5c2a4415383a2102c21f40b582721fdc05a40a79046) (q (ReplayFast.packedGroup 6 0xdc3a0873f0a66123c11184750a5e127c17686070b2a168c5cc42ed8a6634140d384fd03a237ac385804c845b11f407782ed0e6608b2176c0e70f962aec0fb8ac503f21e9c4c98d1313362dc44e88c910d5a08ec176860911d6389455c422d957a039c3e58abb03ee2b14253816d1596019456381f90f4e264c5c1899b16e2274439f8741045a181c3078d070c122e24351835f05da2ae455f86b306da09246b085cb08b215a4375422d957a039c3e58abb03ee2b14253816d1596019456381f90f4e267c413899d1c6a264c6898995197e274411680230906083c24e81a30356342224ec42b11f20c4c757420f8f4e264c689802309061d044ce8e351ac2385c31d90ff212e1dc43cc842b041e1bba116c4a702da2b2c3a0873f03ee2b140fc87a7133a38d40738ac106be2afc6b0863b175e08b223ecabd01ce1f2c55d81f7158a129c0b68acb00ca2b1c0fc87a7133a38d44c98d1313362dc44ca88d30daa1f648e68ac105da1ab432287330e7e0d7c55f8d610762172c22c84610c76181c21585fb10de23b40bf826a8763039c0fc87a713261f2c55d8b830fea2e241fc837115710bb607387cb15762af423e847503ee2b14253816d1596019456381f913a22b040638abf13ba209462f87210761031e3d3899d1c6a266c5b88d610b96116431d8487070a241447e80c70c5e211c176447d83ee2b14253816d159607e43d3899d1c6a1e5c07343b18c02167c96383570c9e0baa1c2c48711fe241437784770c5d0d7e4ee8601104a4b1c62f872105d50a164238dea8447166c6068c7b0c0e2af46fe8a8483ef039c8aa87fb0882129a054c7f901520af2032c0e7093a01920c0c8b326a5057e3a48c2e82b728ac07288251e3901960328ac501ce1fec407915480e71a8435386c1137901960fc8acb13a2039c3298065157a1eb44cd8993133a3c0c6888d131c6a00945608073006e1ccc538871902be19fc37a86f3016e1fd40ff93dd02b656e201bc5331fe21dfc18d818108fa069c30786a3105e198401b81d9221255820c0c53329063fc424f8223093101ce0fc8acb00ca2af43d6899d1c6a266c6888f030a66060412f81f7093e1264039948304474424265407383f22b2c03287ad13362dc40fb8eb115921c6433f8733076201ca0fbc0e700ca2af40fc8acb0f5a264c68980251582267471a899b1e0611d423e81f714e21c6403941f78a6607e44e8877f034e181c1ab8abf0cee00dc33041a78a66197c7fe803680e706040738065157a07e456587ad1326344c0128ac1133a38d43998a710cfe01cc35382231456057c2c8418181ce019455e81f915961eb44c98d13004a2b044cd8d111e0614cc54f84b703024cf4227873314e21bf424c867f08ea01ce37993dd09d22e7c01a87a080cb07e43298acb13a2039c0fb803b00ca0a1454f8321034e2b0403987ad1336264c4ce8f031912344c71a826d04de008c12086ab1af60b3427741a783ee07e45658065050a011c54f803b098e08ec1218ab9021e069c2cb8599145650bc2bf42858076039c25981f9008a1b0454281d90f5a264c4ce8d13196e38d409780ef06be389c30382850b290d7e3298ac100e6008cb03865e80cb07dc01d80e703f212cc25680650f5a01144ce8a85196e38d40ec812f01de0d7c6878ac086bf07e471386070b360a161c28a2a83ef039c0fc8acb096627440fb87ad133626744cf8b711c6a209c03286c1050a16b42cf8a85157e07646b0863b1c4e1e5c33080cd0c0e149429884bd104611d422184451d620fe448783d715921fd455d86d11e3a04ca142c99d1c6a264c6898653158201cc011835f08ea2afc25e85b90a4a365c542406583f2194c3d6899d1c6a264c689848f0d0e039c0328ac100e6008c24182850b722ebc54242859582194c03981f90f5a267471a89931a262afc1428d611c2e172c87f866f02420d4684b885680cb2b2c54f832103f21eb44cf8827133a38d44cd8f0301ce12cc4e887d90b5a12dc0328a85053a14ac1b593011b6a18ec1fc890f07ae2aec0db92671e6231220fbc1f909660d4425a87a71596266c7818c8916e212dc29284bb08ea12247588ac90e322b2c54f83210cfe2a7c07386690316081c4de842f04d21bd4133823b04861b440fb8c65157112de54f8acb1d063fc437e873314e219fc51044b581ce07e42598ac10f4e264c4ce8d131c6a008c23a84bb0a4a385a1a8c6530d820d42259c1f9089e11ac2e58abe894f005c564449d82da45ba239c77b09c61dfa186c5a5005a13c400742c5a4d60c340bd40558c260b12029c05500a5119e2a7888a80e312c403844638ba21812009c5d1002505de2e8817688971744778443b8ba21362217c5d109a905e62e88178804f4f04013417382e6009a0b4c169004d10a62fa8026883f176c013416b82d6009a0b8c171004d10362f7802687df17cc01343eb8c7a009a1f4c62b004d0f862f5802687a318e401343cd89a2009a043c087004d0f162aa80268787154401343c186f220e2162c73d1075014e02982c480030004484428f851e391a0f6c5ad1c75007600e81ec877f1a4438d43bd8b0a027a01ac79f006909860808260876f0cec4e343978d76236a03cc079076d006e00d8396877709442c143b38722212a1d7c01d12050eae00f88f48753007447743a780da0fa2004c01f0011) (ReplayFast.packedGroup 6 0x5947cf8a8b0a662a620b2ce2718ea3872034c491005215c40448319267217e43d6899d1c6a264c5c1899b16e2317c24a846708ea01a446a8eb10cf900a6044831909224ce42fc87ad13362dc462f840d068e00a403595f703521f1c149406198be01841db871504ad00a604493390bf21eb44ce8e3513262e0c206849502ca24cc014860907311256030808289231034164c7c322d108ae1648790844b0d9c112822a85930c643008c5f00c20b2223cc7a9133a32dc9eb8e350c1a183c3058975153a2b940ec8ed9025604c4078849509422fda115c22b06cd0b2619a84a5045708ac16444178c1218345944293960a4e145a441a985262ce45808b3b1d62124420b416589a62bd2044c2830c821f4c23c8283066612cc073831918be0594afb84c311ae02741e140138112004a06cc3330b3e06a42a981150912036405f81bf0b290a0e096828289731f0c02744798bf212e413a81470c820c640f2827d051a0a4414580e708f2317c30087d30f9e278c15f829706423344929820705aa137c12187330e821cfc13486f71912226c21788e7130e146497e83f90db9131e238933e88f312e40a386410516039c148827d03ea317c0b287d30a8e0864668926f098611e411582a8898706a41b344bd8786039a25cd339096512de4ee8715104a15fc96644b58eb217c2259c36d009d0fce1f989c8895b1cfc61741d383a6208a253c60f0d49068620181a0893f267c41389250cc5022e689860911d500ce07382930f5a265465f803301160232019cb0300661a2a149cb3905262cda045c7ad133634444ce8cb727ae38d478180370e6a19f2034c069268e119c245808b13e5121e2bf945118bd10ee275843a88fb07f46be8b1288f31e74341869282d705ac69a817288630acc3b186f4884739ac35786ad049611e21f5c36d159d0f4624384470b95003608080ff00190f0e3e5809e87631adc423436d8f8610321b2c7c307850d66515821884db0e44433403d807a09b21abc46b04ea237c3538297040e32ca198c8ad11710c2e235854f06324e6c185829d13dd0c2e2cf83ba85e7037408a94030afe166a176c7c705050b961b18367045e0aa200ac0151db90af635d828502e602ee35d835908520fbc26b8a7d00de143c19480ba85770f1419d8e451ce605cc728843103ce4b541ac848921710aae3eb83ef258d0a163408e5884e710a40fd413982720fb41b18361233e07e212ac41d04aa1e84128c06104a109563409527070e0e341ca8257061e0bca116ca2b043f4ebc2ca42058ff20af415d8eb6828f0a0c00b8146840706440bb822503f70fbc03741f9971e394402e41f787da3c6c64e919f06c60d9c1c788d683cf0fac1e8800e837f06fc0bc41ab866e013a0a3c7c1009d04f621f811783ae074444f4017802e0a0a079c48308b23992062c391066626544c98c4d1a2615842be80c101de50241c4814704e607ca035c0110dfa019419980e703f2017c316808d03ee182408b813d1336264c4ce80c516e2344c65b8e35071e473401193d703f61bfc385870900d6079c54b81ab1aae120c07941fb80464734304855916822a548ab87030e021214434413d8f5a07e208bc6fd00be18b40fc833307221e94062c0e71326344c8e680ef06ca0e1a046cba901cd004605486fd00ca00442118089011a0c2c78d8790812303141d5408d8dfa02240fc805f058a108c97d804703c20ba419987f50c0e02341c680ef0b0e0b942c7821f0f4200cc3d689951336267465f8c4d16e232dc71a93d709ee04f40af809108e21a14036820306620952048c57518be030415f842512e1023630382c5047607e43d6899b133a2dc471a898d03ce196c2c0408988460224046833301ce1d8ca218115071a0c1c37b84eb085d004605480650afe15dc37e80e70026045c399876909f6147c102805f0022153c7ce83570b3603bc62f803303f20ccc1f981fb0ae21eb41b38995133626741038cbf16e232dc71a86ad045a024459b422d83ce1a3c24884930cc204bc5494011802207e43d28995133a267c65f8c4d1c6a209c67d813d091e36140f39231045a2d2454c8b3b0e0a19846b080cd0a0108b637f8b39018e30fa09ec0110066262c5eb867b027908160fc810f24d6401c102823b002200cc3d28c6913362d0ca058b40822f15fc37e8013022d07ee1999497044228ac6f741e787021bfc0deca9903b22cea08bcb890f2101ae37f8b39152e4c0455840138afe0ccc0738c4f0026153c86381a9022a02fc4b2859b037a15b420e87e70a2e05e4034894280271cbc627833301ce08b43b086d10fce31944a88117070e0e3c0f9825707aa1a0c0fd86f9085e01ac0f3801300cd08b6397857f06661fd45c4856d045a1e6c5ac8a2b0de6020415584cf283e01ba116c7f50ada2e2486381150b361654244851703fe245c4a183b301ae2722111c4890b3507e614182750dfe07920fbcb230dfe2c82008c011162d069e29984fd13221ce46f6406583ee2b14253816d1596019456381f90f4e267471a89931a262e0c4cd8d111e06265462689d101ce1f2c55d822d006e2f5c01285330e661cfc55f8ac1044603bc08983b11572181c40881a709fa0a12111c4a702da2b2c0328ac703f21e9c4c98d1301ce07dc562822d004a2b044ca8c4d17ae2afc5cf89d113363444781899d1c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x209c4ce8e35132a32fc24e83df03a23422058c0310bf2053c1128171052a00a43d489931a2600c4073857b0906304c4ca8cc5184e1f1c8e6899d1c6a2e0c4cd8b7111a632fc24783ad00ca1f642ae80510e3a074c0588e9304220da438488470bd2244c35b908704d5053e2fc80290f52264c689803101ce08942bd847500ca05c414a91cd01de267471a8995198a123c96089f916861f1c8ea8b490f5e304c0b58a990b721f3c8058e9318be1f4c55982071a1e195c1568045039214944dd814f05121302112c5f900521ea44cf882713362dc40b88031258201940738607036a0a54304860f0c162c843e38b23044a042c93b8ad707ae0cec5c480750da108963d48995197e1c744f2899f104e267471a899b16e2123c31986a50d4624040ee8d7d0d16081c10886db0d5a2fdc11d8151044a001422b83bf022e0f949f78660844b279405186ea83c72f4462f41dd933e209c4ce8e35108e1c24181892503ae0f9461e91de83ab0f94423417180624b0407385f902e2093c14882191c0209d20b8c1710bf200c496080e716c207545818ccb168507560b880290bf200c496087a7132a331461380e716c21f1c0ea8afd19962c920eac7a7132a267471a89931a262e0c4cd8b71197e4b04073855d00464734077937d19962c1424181d315a60cec20e838d0cca0e1c863823b04ae1abc1ca849d13f62a2a0e9cda301fe127407b4171805217e401892c10f4e26546628c2701ce2d844ce8e35133634447818cbf00ca06d4304860f03722bf48ea85330cc2075c01b842b09e6050e3848de481f3304c24183b106d101460eb8d0e80630d5412880f90bf20db402782c3167e00c43008039258e103462f8e270c0e1f1c19c8b4d055a050c0288758806300a42fc836d168e05bc4c98d13132a3314161876f167e280456780f9091e2ca420684170f8e2d343d78713182647540b58a9d0b723a4c8058c5f0fa6081c0188ab682d7267471a81d9245e0754280865e82870ab430085f11f3a10ba07cc5f901f2153c8788143009e2c2c2b38b2882870d9407cc355028600a42fc840d06da2b3c027803905862cfc58587a903b21dbc4cd899d16e238d4041812d169a03e40898e2702cb181c307859b08ea1ab432280e081f3013c59f8b0b03b21ea44ce8e350106264c5c18995198a0b0c3b78b4714022b948ea90af245e196c3d48995197e048430786a511e213cc38680cb01f211e20a4c2f705b9050e2fc840d06da013c59f8b0b1ad22ca2071d0bd127d036e0b581710eb103663e58142815b3e6c3c84029a5be00a2044cb3f08022bba041c5270c16197a035c43d087e07340e94029811200a403586410106038c4ed85b919a20c641b3833d040e235c06c80e7267217e462f86030c0202b43e78575089e036c0e78393085e514206dc0e701b61f2c61b8af081b71eb44cd8c8900ea2e3c0f1935f029230dc01d8b43155e51a413740d98106334419e806b13b6190404485f9081a317c300828b01b61eb44c98b830f86272a041c06b0c8200a42fc8c5f0c0202b418c87cf01060cccafb804701b24ce400981e109860b540bc8165056a15bc2604165891a145c0b241798a96139c0b2c7610ded036604485f900d6020c05686410f9e0ae4301840d005203640bc40838632317c112808300d5050619a80750da22f42035c02901121244073831900d6038c2dc8cd124a6081c0568575089e30dc6c2406b89220c6499c816502820ccc1b1838f06ce081c1a3806b01121eb44cd8f031afa07720b2c2390283124418c93390052317c30085730ae205940a08cd1096e1e420b2c5f9267257dc023816483bb2d0c55785591af5050624885f90112050406080e70f5a267465b8b610f8e2a5caca8b22837f0fe478d850682f31f0c0b3cb3f153a105c713416583c24372014c0890bf2103462f86010632059499c817901c6276c1f984c70f5a264c4ce8b831c6a00a419a81668053022418c8165267217e462f860102f2131c3d6899d1c6a264c5c180e307e6276c206802902cf53bc46a94791c321762014cc5f02f2494c10381650052022418c93390bf21c8430084c70f5a267471a89931706266c5b88f0301c60fcc5d189db02420ae415f8603081a01d47af8715074e078c00783f926be13ec0a480a301623cec6be8c37003e2d841b7824b084a1824307879502cd05e60b2802918be1c8415c83190bf20a4c00981dc82cb317c01486410c0210342fc828b02ca276c06d87c3005d036e19a8f5f055a014406d842f0969059601486410bf20a2c62f8721057202b4301840d02ca08ac149833306ce11b416a8115017e0e640df843302f10e6619980510746044425a429382ca08e618c8c5f044b3344112422b98be1c8415c83190bf2077611c81dc82cb00a4041cc5f0e420ae404140298632180401484c70632124499c802901c6317c1f989db0c0217e42a6840d01121eb44ca8993133a32fc5c18d131c6a2d840b288d528f23864a774165866a1294a2592a1040e20943f387e90876148c23a802316462c847608b2480530c6424893390bf202241a387ad133a38d40148165066601ac1b382071afa06a654a8b03166e3b6c5a14165805208aa034c62d035100a6044831909224ce42fc87ad13362dc40568c5f068e03042b8802900d201acafb81a90f5a267465b899b1e06) (ReplayFast.packedGroup 6 0x1e9c39986d1132a266c4cf819f198a3c0c6448827184636245778af515460c846bd8ff104d214ac1208243036e27aa024cedd0e46317c17089a2806700d4014803100ca000401c80330092018c03e867f0f4e26546628c23133a38d44cd8d111e061c640738ae7006e1ccc05b86071995018e3d389931a26039c3e588b0809300e4018816d006a03b201cc791006b00a40188065000200d42358049007219a4368820718761e7c938807480c30cec9b1838c80930944024800100624b0401a811f0d8a00a407385f90d0e317c30087d3057e018c3d4899b16e201a459192b522060cec12a806080d31ea44ce8e351326344c4cd8f030c1201449778c130cae2ea429887c713ea2ac476688ab0e8235ea031c0650706167c4ee8825020e038a024c00100624b0401a811f005217e459d8f8116722ab43d4837713362b6c5b8833b172608ec185926704aa0a7201ac001005200c403280350e3200e43688c3b0f3e4b247868074807319fc0f1403584a200c407388410bf200c401987a918be0afc960899b1e06264c689899d1c6a00d45c18d1101ce00e40248c93006e332c39987350c0e2e243fa8adf0cfa0fe42d18ece807300e44f28b2516461c04181803680934b040464039964a0c945914035804a039a019c5f9052a00c61aa800100621c8c01486c5081a00cc9ac815713461e7434080350f52264c5c18c5f023e1f4c16a829d01d60f4c1fc8dc329421f0c1c4916a806b0e0c3008263137a0712019c40d006600c43b78001006a01242a787a71336264c4ce8b71170632dc71a836d14022c2c01c81d9010604b45a6867f1c8a2b94857806300d2101407a837080d301ec167842280c7030c078812a80931ea44c98d130f862c2c0128b28806b10342fc8b60806700a41f540318bf200041458d430d8a1e42000c03101ce00cc00083c2800f0ff48924001806600c4073800116b9001637786b700c60872000c03101ce1f2c01485f90062039c03280330f221b540b687a7132a32fc67d8b61133e209c4ce8e35196e264c689899b16e2344478188d3198a1f642ae8af50e3a032c573803515d600143048051182605ac0018007042211dc80d8eff0d1a00640bc80010cea429c3bb82ae800b157457580490c1247340288025182600148438369108e1c2448985e904d50126575860900464734028802501f100d62a780e70c02167c4ee8035085e317c390848728a21654759800e806b27740738601085e167c2a786830f42080401a8ea50df500ce1288031016201a401880b10266348401985a3082a122c321821e807b042c5d890ae806700c496080b1026607ac0198d210bf20a4413a824f0052019402481f502260a0401e872d12b900f613e81e502861bf476d894b1136046414b8243064200f208cc301255208dc08c825d2a160c3c17541439d1e1a347278296826700cc00b8030806700c4058803300d318044ee92c7104a01a41af8d2102661b42034c601258e4b0462f8339096d00ce0198031258217e43d38995197e33ec4ce8e351336344478180b101ce2c0c59b8b43006e15640a181a8806700a42fc80b100624b0403280e70066050c03488408287168c690860108e20eea034c7a7132a32fc67d899d1c6a266c5b88d111e0601a45d4871d0197050c2998037095a1d040bc4033806200a405880e7019600cc089c41d1c8a0cec69081131fb20e3414e825305e615fc1978b88819700c496080290bf21e9c4ca8cbf19f6267c413899d1c6a266c5b880b100ca039c0b886d502ca2c045838ad315161c740ec922f0216053c307860b014e0f9406585d3031105963d38995197e33ec4ce8e3501ce1f640b28b61034e3b6c54341a78a661e9c4ca8cbf0e3a267471a899b16e212b4085814302f3045c33041658f4e267471a8cb713262e0c4cd8b71132a331465f8b3b15c206f454c90af010648bc955865b0c1e10b40b241718062039c019c841005200c403285f925821e9c4ca8cc501ce32fc67d91d50066267c413899d1c6a266c6888f03195611745d48b6102e2181c307860b006e1ccc39a87f507f224943a08ecc82e313dc37f81a6816317e405882d300624b0413a8219052207940b8802900ca039c00b8179126225242be80ef03a609f419d841d0cca431c1c6838704ae0e545d781f483a724c42bd8483182615f44b18949118e1ebc146848f0aba241c6d190af01fe09841fc81a101ee084447c87330f9e0c4c69b82ea82f317e401881710162086400b81e505a605e4115827c82f300a403292c104ea32fc38e85f90522039c146817900463b8c68b87411296053a0bcc02900ca4b043d7829108ea38fc0fa85b90f9e402c749829718be180c30087d3040e011415681791376130425d82890ae64652058c031258200a403280e70bf21ea44ca8993133a32fc5c18e35044a0a540588b21164a1c7495b81d315ae08ae19d841d0465074e4f290af029f196c32b87970a62045a058c5f9005200c411282950f52267471a89931a262e0c4cd8b71132a331407391cd01de1f1c61380b11682053c56e833b083a0e3433290c7070e095c1ca898c829f1ebc2bd8483182623ac40d86af07f21ccc3e787d305d502c601885f90f52053c0b88225052a039c4c98d13239a03bc247855d01620cec20e838d047632440b5c7a91326344c2bd8483133e)) (q (ReplayFast.packedGroup 6 0x458d8a010daa1dbc3d58995189a33140168af92052475448580f9107d020e8ea883e80d30f7c0db82fb0291018604b802880930004a4d40478d3a13b2019c3e12a221c4c4038f9b0cfe30740238cd50065011e40385c70ac500ce540842f0df100b67cd8029816e00a41f08889005d00a6014802d011a00cc38c867f010a023c7c98047016a4e9472280e50ed5011e07d83e1006a06bc62c40358cfe4b1c1f8846904ce05dca654033805a00a404685a500660b241e283e91c8a0c742ca4033805202340198b4d0b4e30fc23a87c70b4a011a019d3a7011a00a42d287a7132631045c1886528b5002e360829f045e58c40cc8f67190a002a014c0b7010600b4046848f0ca6000401a8a0116362d4459487a9132a266c4c9899f198a3c0c689882700522be401983e1182602c455b832100c2030c0248d7b1fe211cc034918f0a6a0ff423d40b18cfe1b041d2811880c31d043d489931a26304c4cf8827133632247818995189a0c8406180490c6621ec48d80b100b20f6c0308445059a076c13791c7024e1aac8e740b189da02c407c8e8280671e44014c001006a2c6c59487a91326344c4cd8f03132a33146268b51005a1a1c046848f0ca60f8401986d50052023c5678c130e6603ec55b83211af63fc42398535123a23c443c870e81f71b042e040b1a3da1132041c0b7005a023404180b101f61ea44ca8993198a2e0c09186c11395048e57c813f02331e0c7ff8ace81f72224058c02d010619fc38c86d50d0e0234247865300020f84042803516362d445948ae5159e1e9c4ca899b132631346628f031706344c813827f215e304c319891b12e6023c39988dd01f21c3c29a9482811f19fc0a64083810600ce0198b4c81070004a1587a71336264c5b88c41170633f4804837b22ae18843e087df10362b7a016c02d016d011e1e283e90b2100b601680b1111200b6046808300021e9c4cd8b71025a00d458d80fb011e0b74356823b08ea00b456784a90676043c13282a3071a474c515402d8b4a00c408c802d24d610640f080470ed614ec260408f968e2c6c50087a7133a32dc4cd8c891e0626546628c4d197e123c32987330e7e1d040168acf0e3a409c0318123156e023c80b80cf0bc1048e12f829b153a073406781311f7e0062016c0310266106401640fb806a2d1c01c808300022c6c500808d0f4e264c5c1899b16e23c0c4ca8cc5197e04b4247865315ca042c09b82dd1cf239ac0298ab702762b3c813814300d2018c18a819f080a0dc409180ef01f60a8c1d5881d001e1a3c37e82b3040e0b9c62c41438f4e266c5b886ad1cd63c0c4ca8cc5189a305c2408709003619aa09dc001163631341a28304826f00d45a3808d0072020c00087a713362dc40968ae502162c6c500899f104e264c5c18f03132a331465f848f0ca61ccc39f813700c6101413b86e1170e0dc422182c7049203ec3b983ab0d1504de0008b1b0b4a05f48138b6f159e12c41f6809b145631643338595055a08b403f8b8e82670cec018841b0832003c151853b0912043c1be8523061a353415a412d806a2d4208fc443245610fa041c035010602c2061c3dd088a060c6b040638c66044c02c806281570f641474083875a00d40278001168e2d445948b1b0f4a267c41389931a26266c5b88f03132a313465f8a0100721b54046848f0ca6020c05582dd1832014c0968ab70642090403480c3023d04b60278b2916361e944cd8f03132a32fc02989931a262dc460c8ae5075a267c4138cc5189a2804247865304be0464567812d023e48cc86884f309da224443f824d0c3e27ec09b8e39153a030407785bf072a2992096c31b11660f94034411f836e47ac08940ab8002023401c803516a22d1c041804f16522c6c3d289931a262e0c4cd8b711e0626546268cbf1402123c32982dd0d5a455c0858e6b183223ac029923304fe04ec47090d10155020e1d6804f16522c6c3d2899f104e264c689899b1e0626546268a010daa123c329908301062b943a0811f159e0f8408c8fbf156e0c840248633036e47ac031411f8e82013c5948b1b0f4a264c6899083133e209c4ca8c4d197e280438e90d12466044c276887f0c3e012471c877301fa207208cc3ed068a525a024c3df0092110a041cb83189a013c50086530e8248cc13f863300c643448f58acf07f20cd4041406988e601a2089c6a50c6613cc4238dd6820f102418d9277030a11cc1f340f989ca157a078c7a7132a331465f863302b2224c91e81d513ad03b61ad899481c700041fc94d500630cd401840c387be47aa031c91b00c5021619a83ed05c60212046c08d016f00d4027408d800200d458d808d0b9502c657c87cb07c1023601c808d0cfe1c6422786a103de576c62c408d806a000412c85cb1635020e7af8c5880fb18cc41188470ef501a6226877e80c7211c030c53510461e02024c61f034638e201cc033169a00d63e183e080671f1c1f0403182f607da014cc590ac200561188212800300cc0738031000200a400a8035002e1c6433f846b00e61bd43688d4311be19a43b181f30fce1ccc1ab827d00c20f0a01ac001006a00cc2fc8031002a12f433f80390a9e06c201cc24f04ea039c1488e01043100d60188282806712cc018c029006201943ec85f9000200d4019846b009200e438c867f0cd2237c03982070dea) (q (ReplayFast.packedGroup 6 0x334007856502560964077822281872d1c0ec80b5132a32fc6ec899f104e266c5b8899d14022b946ed80c3016e13cc12f90b1023a3e5a05ac99f104e265465f80b48187076471a8cb7019a19840948410816f0f9c2f1932681370d1c1d6803107f2026a05ac707247d02164ca8c4d1f7e267471a899b191243440e1821700b6155c0678c6d124220bc19f407d83b226248c640538f861e949bc80010052014c7918c0f133a38d487f8995198a313465f801d0ede01f43e089f5010a48cc05a8ac917ae4754582883f1d1e34946b885bd152d02d6014800100a63c8c00e876f00fa1e4460787c1246602141e289f5133a38d487f87c5133e209c4cd8b71068e038c018841903ce023c1c0809b8b420f9c21f40858052264c6208053000200743b78f23181e1f0481a89f5133a38d487f8d13132a33146268cbf164657d45c28fbf010a2b248ea883f1d9a03f416d4085800200a400e876f00a601f44ca89931882267471a8c0f1e461e443e090351a2657d45918c4d1f7e03bc87f833b0f8a267c413899b16e202143f186af07f208ec0fb8391071502161a387dd170a27d42d08ecd07ce0e7a03ecf230f4a26544c9899d133e31346208b831c6a209c3c882790f8243fc4fa8b4129aa2b7c7df87e30b42064c3a890b10bc601f2029c7c326f2000400e876f009a014c79187a9133e209c4ce8e35132a184c3ed87c113ea04645644053a6f2013430b8619000200a43038085078a3c8c00e876f00a6026c3ef83470f8227d43d28c3f133626744cf847516e232dc413859b011e1f140778a97070248cc09585a1087e03341f3409b803a1dbc8b893790f4a26544c9899f189a2e0c41387c113ea2b7c2d0921b215e3efc046c07b00fb045c45b811e80a70d1c30c86170c0e1d1c6fd87e1011a014c3a987a513362dc403e808fa4d6043c11d8b5e80fb1e944cf88270b42267471a8995189a18bc4908a97070248bc21f84ab00fa3b32046c7e10c32185c309808d15be1ea43a98993133e2e0c413808f02420be46b0408f8f52267c41385a10c2e1864317892100f625dc4ce8e35152e0e0491784ab0e1a2f6a046c7e10c32185c029c74f0e9a1ea44ca899d133e32fc6268e35104e014a023cdd9008d0216a7c804c80a7246c6ec805309da05e408b8537087e01f622f880280a71c1c736868c809b00a48a54039a0ce09ca00ec02905861f0c00e82b1007200a414580f8803b00a41458039003a0134399800105fa1e9c4cf8827132a313438c8c1d033a0f5c33f82c32296054c3e187c5005a526c57a89d915760fdc86882bf05ae0b8454085ed0ed60ef4174879923bd013638c8c1d033a19fc37a86f305ae0b2a00ec0390daa00a414582c30002026c3d389951336264c6558cbf189a3c0c6208cfb229603ec042804d00a62b1c868807d0fc608fc81a840b011a14ac3528799104600741f18c6c80fb1e9c4ca8c4d198a43444cf882713363c0c30b86190fbe3b9c03e831b129a11cc455407d80fa44242af408d8a62477a03ece9f1046520c1f1839c80a7000401482c300721b5404d914b051603ec042804d0f4e265465f8cfb133a38d44c98c4113363c0c655901b016e15dc03e87a713363c0c80d8995197e33ec4cf8827133a38d430b86190186186430b87a713363c0c80d87c5132a32fc67d899f104e267471a8b711922338402981070c5e05e4482853307a101363e187a7132a32fc67d899f104e267465b89931882266c5b88f0319562c4c55f808f011a406c38e8c9119c20f1456a8475009a40d43f1840b016a03c2026c6070c2e18642cd80ef021e2a340ec8db9025e208c6c7804c810b452c3d38995197e33ec4cf8827133a38d44c98c41198a2c5c5a18acb192202142bb811921fe40d43f184532466101c95585e3107e2254093d1c50499046661f8cc5189a32fc30b923317ae069495584f3107e23fc36d868a810b2c5c3d389931882266c5b881b5164a40d43a1808481f700a4161873d00520b0c01c828b0f861f1457a80f988520fbc9638d4a810b1e9c4ce8e351326344c4ca8cc5189a32fc0da8b251a5643fc7df92ab0a02021204dc03900520a2c04d40e58e321bd437989bd27ba19a203ec7e3047e43fc20584090a5601f205bc03900520a2c16187a50f8632ac04b80b70f4a266c781901b132a313463f899d1c6a03943f190ff0816102403e40e58f4a266c781901b132a313463f899f104e267471a86191a0e030e0d287df104653fa05bc617016b14ac11f40b18682274204bc42907de35d46a5408f93c22c343d286130efa26544cd899d133e32ac3f18cbf1e0638d4413823f0136102480d852b157e1a9438e81a509e502364f0840703961ea429486191336267c04d8f03104e2afc80d8925014e208c2824085822e197a01cc029058600e419b4061a1fe433c2764039807200a4161828b0f8600b43c840398f4a1e4401482c32856265465f8cfb274e00e42bb914b1326310402a87c11682266c7818b710d5e014c61f8cc5189a32ac0308ac9204e31a444688ff010a102c20487df0f3208fa042c5290db6157a030c02905160cd401983f509f201bc6b080c1253d01560009370807300a416193a7132a32fc67d899d1c6a32ac60787c116462d0430990ff00a900ce1f687d6805b0aac2148c84805302dc01c8061005200cc5a39511159e) (ReplayFast.packedGroup 6 0x2e0c41380210a0e2be42d082a51bea092401680ab00573efc015402d83ae0f7421f402b875220fc6be40218f5226546628c4d197e280436a83ad00422b3c86892ab10ee48cc2f14027800200b4013850729361ea44cf882713262e0c05887c515a22bc455d836f0b4209240154027800200a401687a9133a38d44ca8cc5189a32fc05880030daa00743b78279004e1f743ef8409080e12bc56a8add21a24aaca498c9109e620fc91e80399122049a013c02904f2000c00e802d0f52267c4138995189a02c436a876f004e00e456e8ab91f7e16848688055907e242a01cc003003a1c4c06d87a9133e209c4c98b8318821dbc00a8bd306e242bc07780310fc61ccc2588339010e393405f40318c2e18642fd807b10be22dc08f81d921f23582013c02904f2000c00e871301b6000401687a9133e209c4ce8e351326344c5c18c4101621dbc5898ad505822f4c2d090af004e196c04a87e303a207642bd87330ea21e5425880a2804f267c41386170c26186401385fb09b648bc42f92c7020a26fc051402d803a000c0108507000200a43b7949b068e452c3e28ad115e227643d490b1132626744cf8b87188238d4413824b2466168401387e321fe1d4408b80b6804f185c30c808c8043036c1f68b8f08520fbcaa240038356000c5e387c700071e440108031005a0eb4010802900062ce40008b15169a27d400e80311646184c0138ac90f5230847ab899513262674242847f198a310471a8b05206a4bbc03486a51562229443c82a1108a1ef2013c3ef1c4e09b454b40218f22000c014801d169a2ce4a6a8adf0f52264c6208b83002a2c8c01880b521622ac200ac613012a3082001c0550062007401480030f8200540168af900422b3c9e880270f520f6435d81e7132a44ac1938253198a2a746c483951e1100863e080310006005400e83c5273600a459f8001004200e41d986071c4e2a7200ac0150f2100e601c87d32c6100563e0805500062ca40148b3f140200740188015159e1ea44ca899b132626746268cc516e2344c71a90d1170a01f46958b0b00d22adc9aa92ef0d4a21e427993ed0b9501a635c8723050a01a499785b1191a14f43c9832904e501f63d489931a262e144ca8cc5189a43444cd8b711402181c30a8069156e4d5435286a3105e21e427987bd0b96359422d823d04120104638401588520fbc6b0801500dd009e06e802680a710a41cb4027878a0074018872301761aec9cd87a1063a4b541a98169004e0c443c9832903f500b601687d3057500861e28ed3063a0084391859b0b2a07fc35c84a30d5208c4139400380aa00c400e80290f822cfc3d48995189a014c56790d100fa1e442bb8ae50f52264c5c190af13362dc44ca8cc51402021405a8ab70e4e42c443c8e79080a1d2435187bd10ba389c0018104816b00b41e28723057a079c20f87d31ca210a41f7879d072d0216572860700d22adc3938e79035a14340ef407d95ca2cfc3d48993170642bc689899b16e228045948b850f2200b403e857d1842120c130881b03d20fe419c81730fa60f3a03ecae50c0e01a455b82431b2a1c9a034c723057a1aec142808680a71ea44ca8c4d003a00c4391855f0f22113c7e0842907de05cc2b0806f01820e9a023c8f30a6d00c60d587a500a62d343e38030808b075c0c384ab088a10fc48d82ef0c6500c64ce8e35132a32fc0008053163600a459f8b47169a280400e876f006243fc0348acf1bb21a742f184f3116e011c3c88085156e358c54e804515ca0cec2de834f161608ec6b786d705b9011655b899f104e266c5b8876f1bb60c8c6d286a50e92057c61f8e6b161611d424086c70b5a011400d82d1097d011e58d8995197e28044ce8e3521fe011c42c8dd90d3a264c689899b16e23314626876f165238e46958b851616140432f81d103b2045c04283c1153a1d2c55b8ae50206011464886c7072a451c39b40698062266c5b88995189a32fc0008053163600a459f8b47169a280400e876f0f221f247df82a700d22ca405a81d9153a030c0478ab715ca3f1c9aa8e790e92045a034cb47132a31347df8347133a38d487f899f104e264c689899b16e232fc5008b8500d22a740618ab71f8e4d5427683e7073e18ca034c9931a262e145a38995189a3efc4ce8e3521fe267c4138a011c8201a403e408f878a023c16281e6816b0eb44ca8cbf16362d1c6ec8347133a38d487f899f104e266c5b88a010cbe02d404d80b70a02204c5724031933e209c4cd8b71132a313465f800100a62c6c0148b3f168e2d34500801d0ede37643c887c90062482c868869d008e178c04288b7156e483c5858d71153a033459485bd15ca376c1918da50c661d242848c3e819b265465f8c4d21a2011c436869d1bb2155c4cd8b71133e185406681610e96191464891570af2091c62886ea806300a459f801d00022c6c5a382a70f92265465f8dd90c0e266c5b88a010ede00c454e80c3156e3f1c9aa80cd16520f140478ae51f2e55a440c40cd933a38d44c98d130c2a2e143178117124212aa018c347132a32fc58d8b471bb2267c413899b16e2313450081d9141200c405a83e709e62ca40c0878d2319030e19a83ed07364efc1b080df07de4b92018c3ad068e0f142bb8995197e2c6c5a38dd90c0e267c413899d196e313450081d9018600c404d841b0832)))) (q (q (ReplayFast.packedGroup 6 0x1acc1ba815b19f100ae0138015000600840b680e7068e00a43d289951336264c4ce8cbf189a2dc46898e351f7e31fc2af85610c7611640608df1040e00ac570834315ae1e5c87f9097179619d2015c56118fe3efc634868d00562c943cb870b018e00be1818c3e8057344c3048e3d0046385c0288c19212e022c0698c9110aa1dc40234029802a0a5400140278006008400a800115aa009c00a80011622000c010816d162e1e944ce8e3501ce1e5c4cf882713262e0c4cd8b711e06265465f89e107da0cd403a86d1068e0b7c0cd87f507f2042c2d0814f0dba183c319888500521c2442381790eee0612014c47d031e086a013c16d0f4a267471a89931a26266c5b88ad5162e2c444f080e7161a18244108e77239a03fc0b580f6804300843c880258666000c00083ed083a01e40fb4021800600843fc879107da0cd40198bf9283e06440fc40218006039c6c280150006039c0008ba90f4a26544ce899f197e313471a882716c21e443e383ed066a2c5456f863b1f7e358406087971be2081c0fc8d7d17961bf401981910fe601b401093bf152e0e045048b731d99008611a88d70406108478d401d9412024200ac0030ff60f2400195110ff60fd43c8805f01ce0fb419a8c5905b24a7c78d8b8f084205dc0574003802a12e40128029004e0074001871300021ea44ca8c4d00422c6c2af844f005619fc35086690d7626f49e8818b1502024c1d1402b8f5226546268b1b159e157c6b090d11402331436a876f168e3efc40f80831af9009600a84b9002a00040108b1b00522cfc0138333003a000c38987a9132a264c6268d130abe113c017867f0d423f0435c8b0b004a00ac594402f802a008401780010052008400a8b1b167e1ea44ca8c4d168e3efc4cf88271ac20304500802706660fb41b1839102ce2a740ec8a09013500ae5158cfe804f005425c802b0006009c33f801d0002008458d8acf0f5226546268cc50abe113c334837f040e1ae435d834b01ca0f5c018402b802a12e400e8003004e336c00a86d50ede00a4000802116362cfc5728ab70f5226544cd899d189a32245b88e350abe18ec227866906fe081c35c8243161631c41348493092e0c5c35a802d0cad009e00a801d0006000401587cb004d00ae25c86d50ede1f0c5008b1b168e2b3c076816e804f005425c8015109a0054001802900020fb419a802700422c6c59f8e271ac22a740608df1277e235c1e986e9032206342314027803a000c19a83ed002a1b543b78029000200845008b1b167e2d1c305860f0f52172c6b08c69133a267c23080c11c6a209c6f88363008a081c6be883f0b4248c40df81d911ae0e6c54e40218f860056001801d00520004010801500d2009c01c804b0056027a01cc0690cfe1aec4e2872500a500ae000801d0006008400a8069004e00a406e80390f52267471a89931a2631044ca8cc5189a2be45778abb29322bac9779035005500e61e28cfe80631e1c60e402b95d243444ec8aeb23f6524c5c286b90d4a1e0c27982072375005601582b10002007400180210056009c014801500961aec3e28b6d024500560148507000600743b7800115f22b444ec8ae915de2aec3d48995132626744cf8c4d198a31045c18e35104e3b9c8138e2d06e2005485890af04922a8c01886bb0fc627143a8848f29261ef4280812480631ea44cf88270061009e33f82fd027e1ae47c483cd27ba407c01340218042013c184802b87de000c00e80db258e09cc156880880430074001802100d21b543b780010072280458d8b4715f21e944ca8cbf189a33140158acf23aa409c1ec834d019220747df883e805700a401c8b3f00022c6c0018b470f4a267471a899b16e20074010806915f200ac1ff83fd009243fc03e80550cae140c356404980d22be41fe83ff168e1e944ce8e3513362dc44ca8cbf0daa1dbc21483ef00de0afc01686ad0a120474319805511e2246c02b81d70e1a35bc255402d8a1a0382015c333012e2c6c3d2899d1c6a2654626802b0fa62ebc54e839107960d8a015cb470f4a267c41385a100d22be4016834713362dc44ca8c4d14021b543b7804905ba1ab423a8509009a0154120824700550136303861516520f1403d40498666025c3d2899f104e1b5421483ef0fa601bc02482f10886076454e8391128a0d82024c50d0f4a266c5b88a01010a1d5430a897b165213cc047922f153900e600e8003004201a41b586d50ede00a4000804908020224a1d840913b22ba40268abb0f5226544ce899f197e31346628e35104e434404387dd2466475464884f3107e114c01c40878c261f8408c404d80d21004574840100d21e944cd8b710816102402687dd0d5a01f63d2899d1c6a43fc9b5805588520fbc9168084809b0ccc1fc87e1293232441e2823b0c9604541c64049803a000c01080690daa1dbc024804d00fa1f143d2899f104e26545788abb13b21684492923300a901f6024804d003a000c010802900d21ea43e2807c810b18cc1bc923309d901f64cf8827133a38d44c98c4113362dc41a38af113b21684919807d206a1f8c87f875107ce04f203ec6070fb6526435683c508ea01ee325930c809300740018021009201a606d83ef06764b1c1e982ad004f10a4037402180061b5400e876f005200040138a0116362cfc5a38ae50f5226544c9899f189a) (q (ReplayFast.packedGroup 6 0x1f1c56f8b41164642bc07440138006039c00a8003002e000c00980d50655004e00180e70026005606c87fb0881004e3c8800300264bac1fc87fb036618c4005806501ce0004013882509f6147c3d589951336264c65f8c4d16e22e0c67d8ef921a21f1c5a48adf16821c741b8810b022603bc07a85990b522a5a009c00b0006019432980e7000202b43d589951336264c65f8c4d1e0634445b88d1319f63be486887c716922b7c5a08b2311b2177c0858c1300c5004622781ba8017007c00180e707860044001800b07da0cd4022871902b633fa008c00b0006039c000801f03fa0a341a381e5002a0a4401480a90022009413a809f002e313c0098b6f0fa205f4237802b03ea0a5c017894b12922e74615924f13561a342b0820b003900be19081d90c7619840178d7b143a263c48793a0805f14c43a0842b0f3218fc4d5936d1fe500ae1c7833306c600e4a4b40298006039c00f83c3000601140b6801f04ea079413e800103fa0054148800b051a0fb419a80750da20b7c0cd91330fea003c1fc8029052e078412d83210056093c244802f0b5a073c11689d302b6054401d82070dfa012a017c29703ea0aa496b813506c500ae5eb8bdb078e0512014c003008a0cd41f6807500161b4416f819b2266003c27d87f507f20eb40b6801f04ea079400081fd002a0a441468347008e07d40ec8647049e12240148a2b0362166c088807f28c2148c1d38df10a4a14e4103866100de24ac4a5895302fa2e7423088270d1a01ac38583e680530fb44df82210741009e3fc8728801b182c253400b8002007c0fe800301ce08640068333004e0a441698029001601140b6871905fa33fc33282750896380412b824f005e00c409f400b853e002c0608e61049d00a600180e7003e003401283c2804f000c006802901aa1e42006c01f0006039c015800d0786007c148800304fa08641698e3f03ea0fb419a80270d2e09d414b8321008a1c6433f807502ea1b4410380710486327413483f91975003600f802b0522000c073800103fa09f416981e50066012414b804502da09d4121828d007a0034385814f129630ac44d855f0d12471a006c03d043203cc12183211c7e450439f8f8502020034319820b1056046a025c1090d19012600f821900560a4400180e704fa0b4c71f81f50786011e1cd83ed066a4efc1b0822101ad011600f8146807303041038df28067007c00081fd04320b4c733402b803e000c07382ed00531fec1e44027800600041dc401f8006039c000801f196a009c199802902da1c6433f82fd19fe004c2258665005619e4017813f03de00c6018869f08d235d40ba4031866633fc33f901f056e02e437a87e7071900be1f68079076d00ae059829e8053007c01387910666000c65a800107da107403c809d19b2055409c83d500ba0c1c10a40278006007c073802702da1c6433f8029005e00ac3d2899b132632245c185cb089e19a4103822f11aa1f2c6de402f8006039c014801f004e1c6465a816d0d0e00bc09f87a5132a264c4ce88d31706344c71a8b611ac2172c22789a70cd2131411781ef28f2123c01191cd1c2e182468784470346029433785d5030611943e5815d10ea23ea017c00301ce00a400f80270e3232d433f8347075a0fb419a8431028201d40ba86d1001e1ea4114822f1ac21bcc03884cf132a264c4ce80a30182131464e806f11a62e0c71a82e507f205f409080d3109e21b45b0802f0cb60bd42ea402f8c124b441a140298002000c00f80270e3232d40b6867f01ce27845888ad5162e1e9c4cd8993133a3c0c6888b831c6a00a4015813f15d251ac63595bb045e1b043348bef15f6113c24c86ab006d00ae1f6815b117500a60008003003e009c65a816d15aa2c5c3d389931a262e0c4cd8c89162227840738b0d004647343048c130906022c795947306ba0a1c5748aa707da0cd4190897f02e9009e3c88021003e000c07383ed1dba35843d480c1133637c46448207045e1f1c5a48adf23862ac2010c00301ce000477c401f803e000c0108027189e1f3c00940278052009c00180e70042007c00a87a5004a19943e58995189a15844ce8e351326344c57586091a1e09c40e480c51511009e000800301ce007c01284cc803f000c073801f16ba007c00a800300420d1c00080270006039c1da800301ce05b45b087a5132a31342af8459133a38d431d856118fe3efc4cf882713262e0c4cd8b7111a631a436a87d9005e15dc21387970216031c35285fb0d5a00ac3e5886f11da1ccc1fc817f0fea181c135402f8f4a267471a863b132a313463f89931a26266c5b884270f962bac30491cd01fe083c07b4027899a039a00fc015000600840b6834701ce00041f6833500ea1b4400f89f1166e2d0c5898add0f4a26544cd8993133a267c6b08c4d16e22e0c6898e35104e157c31d8797004e15dc16f819b0fea0fe42b4802b088e0e1476d82f9084500ae2b48c3f0d660be425081d9141211544118442804f157c6b081b91642123c3048e3d00a235dca498350803f009c00a8003004205b40738c6907da0cd403a86d1005615dc16f819b22661fd400783f90f4a172c27d89951336264c4ce899f003e118422c8c4d16e22e0c71a88270ac203046f8820716c218ec0188ae1018e35f42d0802e80630cd427d82df033615a46be84a10dfa) (ReplayFast.packedGroup 6 0x19a435082071b120d2c1eb8c1d004a00240158aeb134e2a2408784eb08c606440cb80672b721bd44de82ff010100ae19d841d02963c740754025804a0cec57a4029800600841b5800b00ca007c3d48995189a039c006855f1ac203244ce8e350c7635c46628c271326344c4cd8b71191200143438ba90f2e1f1c004856b16461e44087833b083a0e34951823b15621acc729844709260e12010c00b0006019400f87a9132a3134073800d0abe113c6b080c9133a38d431d8d71198a434461389931a262e0c4cd8b71000a1a1c01087190cd2081c6c4834b07ae00a4015800915a22b5c016c15b187500ae3cb83e31ac2032431d90af0f321ef470b86611cd610d43ca40298006002c032801f0f5226546628005189a039c006855f089e309c0108669040e0d2c1f183d71b121c6433f86d51ac203244ce8e350c7643444c98b8313362dc43ec8ae115ea42bc21880291cd61ed427d800f067201d2014c02d2926196c32b8503022d00863d48995189a157c6b080c9133a38d431d8d7121a2267c41389931706266c78188d317521e5c3e38adf215e1f2c352863310de05fc01580610f323b343048661221213943ca84370bc900360058001000601943d48995198a039c006802100520d2c10384cd005f00143c186690cfe1c64001833b083a1e840178f1d29ae0282017c0b9071a09ec33c4029800a19fc001800b00ca00041eb83d915d20cec20e8cd90f423c7405e400d800a000400180e70016019400f87a9132a266c7818b71133a38d46628c2715aa1f1c58a867f0e322c5c68887cb15d2003463682070cd21e0c01487330de601c49ee84e906721b0496383cf07f24ea2014c6af006e540c3608afa801b0014000800301ce002c032801f0f5226544cd8f03133a38d46628c2713262e0c85787c7162a1c6458b8d1107ae0f941f18797029e181c304860f161a1e6400686a302b6198441781d9087210d454684730bca42c41b781ed09ca00fc355849b15f5009600180050016039c0008af516922a6420e87190cfe33fc33484310d42052c0f980eb071a043c225401f8006039c5b0801d800a000c3fd80e70033203c06c401790b61a94082913a802705b41764005800a000c009816d002d004e000800301ce002c032800503ca004c1488275003a07f4012889911c624c44a4898500520054148827501ce1e5c31d802f051a208c00f80190aae13cc0fa882f0856210c19680410b7a0a5c10b826e805f1c242308bab1f7d00660ec80cf2022191c1138d83042e0062014c29101ce1e5c31d828d04320b4c3e58e0f1eae473470b809f03ea03bc298833b083a0e1c1c68823072a08ec14b821704d10096001800101ce002c032800503ca004c1488275003a07f465f8c4d198a1c748688bc50abe16341d5834b03d20f5c1ec809f0676107466c809d0532104c0f8401d83fa0a3413e803d002a00744a4863b0f2e18cc00f84ed0226315c7df401f8e3a311c8ea401d83fa005401e828d197e31343e3828f12161c745e2855f07b2211c1d5858d1146092415081f0802b03441f28e46800b000c07380130016007c00a8065003a00140b68d84800b039c3d48995189a2cdc6b88a950abe41244ce8e350c76358463f899f104e264c689899b16e232247818cc506d62d0c3e58af1067610740048b21021e4a8c1c68aaf28d208ec43c86b304d2111c1048349000900263cb855f0c1247346958d772926225c23b8008803b007c009800b0006019407387a9132a31347df90d118fe267471a899b16e233145b0863b2092157c2c684590f8e47546be801d107d007e0008013002a000c00f816d01522c541028996803f00040098b1100161ea44cf8827133a38d44cd8b71002a0dac001806501ce1f6458b801f03ae24941f2865b0f2e49dc30787cb036d007e00080030016019400980150f5226544cd8f0316e2264c689899d1c6a2c4458b8b1301ce32fc68889e10e3a032c00f8b0d1df232dc266833b005213cc012819f0da22e2420780990afe0f5c63694e3022a500a014c4db20364b1c3998098804b107419d882d08561abc11d9267071a03bc0878a8d053a0764097825f0085007e58980e70c1247340b580ef0d5e08ec71284cc802b002c00980030002009400a400d8f32267471a899b1e0613cc006842b0cba007c3bf402582da1b5403280e70f5202c44ca899b132626744cf8c4d11a63c0c5b88b831c6a209c01290d100522cdc56e8b431ac218ec3cb90af2092157c2fd86a510e61f2c0bf802b1d3e1ef40a790470cee092430483850d6500ae1f18c6d041a513c37784490ba900a601287a9132a31347df90d1133a38d44cd8b71198a2d848ea8d610c76016c824855f103e25e422c8d7d003a1c32012c7a9133a38d44cd8b711a223c0c4ca8cc5197e2c4456a8b13162e475406580250f52264c5c190af133e209c4ce8e35132a32fc0eb8051124a0f9433084450f2e10143ba87770d4630fc34589010db500963d48993170642bc4ca8cc523aa267471a8cbf0f2e053c307800d0c661e640ee86610bca0efc21b84390ad20d3200fc4370872127a00ac00b0026000c03280e700021ea44ca899b133a31346628b711c6a00540108c7f21a22d843c887c7004e2d04824855f169218ec8ea8fbf08b200763cb8674802b1ea44c98b83132a313477c8c7f16c2))) (q (ReplayFast.packedGroup 4 0x1a8c43788ed10ba057400d85770afe041497e87f10fea0dcc0078733048604340e3832d052e058c122401b80b2039c3cb86d50ca60a3410c82d31c2e15ec97b8483041a13241a583310ba9005e004800301ce00040fe87970c761b540058065002a0a340028687003615dc00b84f309b64b1c01040118006000400481fd000a002c0328c4d198a157c008834a8033003400f800904fa09d400c88c712922614001800b00ca0f8c1eb80218012000c073800103fa001438c86d50016019400a8687005a006e329828d04320b4c70b814f0a623d047a888ab0ef50066002800300160194004800d07c60eb436a800103fa09f400f801504ea194c1468687189a2f142af8561089e0d2400c824f08b6114427985e31156006c454824903e20a8403b842b1bda25842114019800a19fc38c86a10016000c07380010d8201cc0c58a8109d620945bc8462801b051c004c009000a000c76e819d07ae1c8c0b6800b00ca039c000800d0ca6118c3d484db19aa26544c98027189a33146898ef921a241243e3834b03822c8c558802309060eba006c0090006039c002816d0ff21f1c00c8b3880130004005800300ca007c32987a9133a38d44c98d1313362dc44ca8cc5189a001434380e7001a35846b8863b0192157c227802106d600a436a87190cfe) (q (ReplayFast.packedGroup 3 0x341e180050cfe1c6400182750002039c19d841d19fe3d7c00783f100161a842e293dd049e028470083588017000c00287190cfe003c20e833b1ebe33fc017800b01ce00040a581ef01d600d40ca8c650895003e19d8cd900ea1b440384007801209d400180e7000207f4146800b00ca09f400f800d001e027c1ec83fb1c8e004481988c711c625246e58a45000e10f43cb86a30c660c7c42e80610c1243e2007c00d000a19fc38c8003001601940738001001207f413e801f002a09d4329828d075a10c400c8e47019e03240fa8011118e238c4988949130a18ec3cb801700b20afc18f80a7087a07241fc84030342) (ReplayFast.packedGroup 0 0x301ce002400980090006039c003801d0522))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h51 h52 h58 h59 h61 h64 h97 h110 h115 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3298,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3937,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1538 32),(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨(R u71 Z303 71),Z3479,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z4014,Z991,Z991⟩,(R u51 Z1758 51),(R u121 Z2523 121)⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,⟨(R u71 Z1142 71),Z4105,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1967 7),Z2756⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1360,(R (R Z2195 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3956,Z873,Z873⟩,Z1576,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),Z4033,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1825 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨(R u32 Z1181 32),Z4125,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2004 71),(R u126 Z2788 126)⟩,⟨⟨(R u7 Z688 7),Z3865,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2252,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨(R u51 Z905 51),Z3974,(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R u32 Z1611 32) u64 64),Z2424⟩,⟨⟨Z421,Z3569,Z421,Z421⟩,⟨(R u6 Z1060 6),Z4053,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2689⟩,⟨⟨Z567,Z3754,Z567,Z567⟩,⟨(R u121 Z1260 121),Z4148,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2048,(R u51 Z2813 51)⟩,⟨⟨(R u71 Z729 71),Z3898,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2268,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3432,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3994,Z952,Z952⟩,Z1710,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z460,Z3614,Z460,Z460⟩,⟨(R u70 Z1100 70),Z4073,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),Z2729⟩,⟨⟨(R Z604 u5 5),Z3784,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1317 u122 122),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2846⟩,⟨⟨(R Z786 u96 96),Z3917,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,(R u110 Z2311 110),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3942,Z847,Z847⟩,(R u32 Z1543 32),Z2383⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4018,Z995,Z995⟩,Z1777,Z2560⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4110,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1976 7),Z2765⟩,⟨⟨(R Z656 u46 46),Z3829,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1372 u123 123),Z2205,Z2891⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z880,Z3960,Z880,Z880⟩,(R Z1582 u96 96),Z2408⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4038,Z1035,Z1035⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨Z538,Z3712,Z538,Z538⟩,⟨Z1202,Z4131,Z1202,Z1202⟩,Z2017,(R u126 Z2793 126)⟩,⟨⟨(R u7 Z697 7),Z3870,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1426 u96 96),Z2256,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨(R u51 Z913 51),Z3980,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u1 Z1647 1),Z2430⟩,⟨⟨Z431,Z3575,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1875 u5 5),Z2693⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,⟨Z1286,Z4158,Z1286,Z1286⟩,Z2060,(R u51 Z2818 51)⟩,⟨⟨Z739,Z3903,Z739,Z739⟩,Z1468,Z2272,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3998,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1731,(R u110 Z2465 110)⟩,⟨⟨Z469,Z3618,Z469,Z469⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨Z613,Z3791,Z613,Z613⟩,(R Z1321 u122 122),Z2145,(R Z2855 u115 115)⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1512,(R u110 Z2356 110),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3946,Z854,Z854⟩,Z1547,Z2387⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨Z1000,Z4023,Z1000,Z1000⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z512,Z3660,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4115,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1991 71),Z2780⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3854,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1404,(R Z2217 u123 123),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3355,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3964,Z889,Z889⟩,Z1586,Z2414⟩,⟨⟨(R u65 Z402 65),Z3545,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,Z1836,(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3718,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R Z1215 u96 96),Z4136,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2025,Z2802⟩,⟨⟨Z709,Z3880,Z709,Z709⟩,(R u61 Z1437 61),Z2260,Z3096⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3984,Z926,Z926⟩,Z1695,Z2434⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨Z1079,Z4063,Z1079,Z1079⟩,Z1886,(R Z2697 u115 115)⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,⟨(R (R Z1295 u28 28) u58 58),Z4164,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u121 Z2096 121),(R u51 Z2823 51)⟩,⟨⟨(R u32 Z749 32),Z3907,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1478 u125 125),Z2276,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4002,Z979,Z979⟩,(R Z1742 u97 97),(R u110 Z2472 110)⟩,⟨⟨Z477,Z3623,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u110 (R u70 Z1946 70) 110),Z2745⟩,⟨⟨Z622,Z3808,Z622,Z622⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R u110 Z2156 110),Z2862⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3925,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u126 Z1517 126),(R u110 Z2362 110),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3950,Z863,Z863⟩,Z1571,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,(R (R Z1820 u44 44) u52 52),Z2577⟩,⟨⟨Z521,Z3670,Z521,Z521⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,(R u71 Z1999 71),(R u126 Z2784 126)⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R Z2221 u123 123),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3970,Z897,Z897⟩,(R u32 Z1601 32),Z2419⟩,⟨⟨(R u65 Z409 65),Z3563,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,Z2685⟩,⟨⟨Z560,Z3724,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4142,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2038,Z2809⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1455,Z2264,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3422,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u115 115),Z3988,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1701,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z451,Z3610,Z451,Z451⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1903 u69 69) u97 97),Z2703⟩,⟨⟨Z586,Z3778,Z586,Z586⟩,Z1307,(R u121 Z2109 121),Z2835⟩,⟨⟨(R u32 Z758 32),Z3911,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),(R u110 Z2304 110),Z3211⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3465,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,Z4008,Z985,Z985⟩,(R u51 Z1749 51),Z2478⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u110 (R u70 Z1951 70) 110),(R Z2751 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3817,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1350,Z2188,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z828 65),Z3931,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,(R u126 (R u110 Z2367 110) 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3301 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3938,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1539 32),(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨(R u71 Z308 71),Z3486,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z4015,Z992,Z992⟩,(R u51 Z1760 51),(R u121 Z2532 121)⟩,⟨⟨Z495,Z3649,Z495,Z495⟩,⟨(R u71 Z1144 71),Z4106,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1968 7),Z2757⟩,⟨⟨(R u6 Z644 6),Z3826,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,Z2197,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3957,Z875,Z875⟩,Z1578,Z2401⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨Z1031,Z4034,Z1031,Z1031⟩,Z1827,(R Z2589 u122 122)⟩,⟨⟨Z528,Z3707,Z528,Z528⟩,⟨Z1186,Z4127,Z1186,Z1186⟩,Z2005,(R u126 Z2790 126)⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1422 u96 96),Z2253,Z3052⟩⟩,⟨⟨⟨Z164,Z3385,Z164,Z164⟩,⟨(R u51 Z907 51),Z3977,(R u51 Z907 51),(R u51 Z907 51)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2425⟩,⟨⟨Z424,Z3570,Z424,Z424⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2690⟩,⟨⟨Z568,Z3756,Z568,Z568⟩,⟨(R u121 Z1261 121),Z4149,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2049,Z2814⟩,⟨⟨(R u71 Z730 71),Z3900,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2269,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3433,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,Z3995,Z954,Z954⟩,Z1715,(R u110 Z2462 110)⟩,⟨⟨Z463,Z3615,Z463,Z463⟩,⟨(R u70 Z1102 70),Z4074,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1921 6),Z2730⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,(R Z1318 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2847⟩,⟨⟨(R Z789 u96 96),Z3918,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1492 32),Z2315,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3943,Z849,Z849⟩,(R u32 Z1544 32),Z2384⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z997,Z4020,Z997,Z997⟩,(R (R Z1795 u97 97) u115 115),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z506,Z3654,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4112,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1977 7),Z2766⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),Z2209,Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3961,Z882,Z882⟩,(R Z1583 u96 96),Z2409⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3528,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1833,(R u51 Z2613 51)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3713,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1210 u96 96),Z4132,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2019,(R u126 Z2794 126)⟩,⟨⟨(R u7 Z703 7),Z3871,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1427 u96 96),Z2257,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z190,Z3403,Z190,Z190⟩,⟨(R u51 Z916 51),Z3981,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u1 Z1653 1),Z2431⟩,⟨⟨Z433,Z3577,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4059,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1876 u5 5),(R Z2694 u115 115)⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4159,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,Z2061,(R u51 Z2819 51)⟩,⟨⟨Z743,Z3904,Z743,Z743⟩,Z1471,Z2273,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3999,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1733,Z2468⟩,⟨⟨Z472,Z3619,Z472,Z472⟩,⟨(R u7 Z1113 7),Z4080,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u110 (R u70 Z1940 70) 110),Z2738⟩,⟨⟨Z616,Z3792,Z616,Z616⟩,Z1322,(R u110 Z2148 110),(R Z2857 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R u126 (R u110 Z2358 110) 126),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3947,Z856,Z856⟩,Z1552,Z2388⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4024,Z1001,Z1001⟩,Z1803,Z2568⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,⟨Z1158,Z4116,Z1158,Z1158⟩,(R u71 Z1993 71),(R u126 Z2781 126)⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2218,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3965,Z892,Z892⟩,(R u32 Z1589 32),Z2415⟩,⟨⟨(R u65 Z403 65),Z3546,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,Z1839,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,⟨(R u121 Z1246 121),Z4137,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2028,Z2806⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u61 Z1443 61),Z2261,Z3097⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3415,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3985,Z929,Z929⟩,Z1696,Z2435⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨(R u70 Z1086 70),Z4065,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1892,(R Z2698 u115 115)⟩,⟨⟨Z580,Z3764,Z580,Z580⟩,⟨Z1296,Z4166,Z1296,Z1296⟩,(R u121 Z2100 121),(R u51 Z2824 51)⟩,⟨⟨(R u32 Z751 32),Z3908,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),(R u61 Z2292 61),(R u126 (R u110 Z3200 110) 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4005,Z980,Z980⟩,(R Z1744 u97 97),(R u110 Z2473 110)⟩,⟨⟨Z478,Z3625,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4085,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨Z625,Z3810,Z625,Z625⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R u110 Z2161 110),Z2863⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u126 Z1525 126),(R u126 (R u110 Z2363 110) 126),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3951,Z866,Z866⟩,Z1572,Z2393⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1005,Z4029,Z1005,Z1005⟩,(R Z1821 u44 44),Z2579⟩,⟨⟨Z522,Z3689,Z522,Z522⟩,⟨(R u32 Z1172 32),Z4122,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2000 71),Z2785⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3862,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1415,(R Z2222 u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z898,Z3971,Z898,Z898⟩,(R u32 (R Z1608 u28 28) 32),Z2420⟩,⟨⟨(R u65 Z411 65),Z3564,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1847,Z2686⟩,⟨⟨Z561,Z3733,Z561,Z561⟩,⟨(R u121 Z1255 121),Z4143,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2042,Z2810⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,Z2265,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u115 115),Z3991,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1704,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z453,Z3611,Z453,Z453⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,(R u61 Z2714 61)⟩,⟨⟨Z587,Z3780,Z587,Z587⟩,Z1309,(R Z2112 u97 97),Z2836⟩,⟨⟨Z761,Z3912,Z761,Z761⟩,(R u32 Z1483 32),(R u110 Z2306 110),(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3469,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z4009,Z986,Z986⟩,Z1751,Z2480⟩,⟨⟨Z486,Z3641,Z486,Z486⟩,⟨(R u7 Z1130 7),Z4102,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,(R Z2752 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3820,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1351,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3932,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1535 32),(R u110 Z2368 110),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3302 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3940,Z840,Z840⟩,(R u32 Z1540 32),(R u110 Z2377 110)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z993,Z4016,Z993,Z993⟩,(R u51 Z1763 51),(R (R Z2537 u97 97) u115 115)⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨(R u6 Z647 6),Z3827,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1370 u123 123),Z2200,Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3958,Z876,Z876⟩,Z1579,Z2404⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z529,Z3708,Z529,Z529⟩,⟨Z1190,Z4128,Z1190,Z1190⟩,Z2011,Z2791⟩,⟨⟨(R u7 Z694 7),Z3867,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u96 96),Z2254,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨Z909,Z3978,Z909,Z909⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2427⟩,⟨⟨Z425,Z3572,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4055,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,Z2691⟩,⟨⟨Z569,Z3757,Z569,Z569⟩,⟨Z1263,Z4150,Z1263,Z1263⟩,Z2054,Z2815⟩,⟨⟨(R u71 Z732 71),Z3901,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2270,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3434,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z3996,Z957,Z957⟩,Z1716,(R u110 Z2463 110)⟩,⟨⟨Z466,Z3616,Z466,Z466⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1924 6),Z2732⟩,⟨⟨Z610,Z3787,Z610,Z610⟩,(R Z1319 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2853 u115 115)⟩,⟨⟨(R Z790 u96 96),Z3919,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1493 32),Z2317,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3944,Z850,Z850⟩,Z1545,Z2385⟩,⟨⟨(R u71 Z313 71),Z3496,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4021,Z998,Z998⟩,(R (R Z1798 u97 97) u115 115),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4113,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1978 7),(R Z2777 u62 62)⟩,⟨⟨(R u70 Z664 70),Z3831,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1374 u123 123),Z2211,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z3962,Z884,Z884⟩,(R Z1584 u96 96),Z2411⟩,⟨⟨(R u65 Z396 65),Z3530,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4040,Z1039,Z1039⟩,Z1834,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3715,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1213 u96 96),Z4133,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2022,(R u126 Z2796 126)⟩,⟨⟨(R u7 Z704 7),Z3872,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2258,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3410,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3982,Z919,Z919⟩,(R (R Z1661 u41 41) u49 49),Z2432⟩,⟨⟨Z434,Z3578,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1880,(R Z2695 u115 115)⟩,⟨⟨Z577,Z3761,Z577,Z577⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4161,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,Z2063,Z2820⟩,⟨⟨(R u32 Z745 32),Z3905,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1476 u125 125),Z2274,(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4000,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1736,Z2470⟩,⟨⟨Z473,Z3620,Z473,Z473⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2739⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,Z1339,(R u110 Z2150 110),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1514 126),(R u110 Z2360 110),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3321,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z858,Z3948,Z858,Z858⟩,Z1553,Z2389⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4025,Z1002,Z1002⟩,Z1806,Z2570⟩,⟨⟨Z516,Z3663,Z516,Z516⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,(R u71 Z1994 71),Z2782⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R Z2219 u123 123),Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3966,Z894,Z894⟩,(R u32 Z1590 32),Z2416⟩,⟨⟨(R u65 Z405 65),Z3548,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,Z1841,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z557,Z3721,Z557,Z557⟩,⟨(R u121 Z1249 121),Z4139,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2033,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u61 Z1444 61),Z2262,Z3098⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3986,Z935,Z935⟩,Z1698,Z2444⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨(R u70 Z1089 70),Z4066,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1900 u69 69) u97 97),Z2700⟩,⟨⟨Z581,Z3775,Z581,Z581⟩,Z1297,(R u121 Z2102 121),Z2830⟩,⟨⟨Z752,Z3909,Z752,Z752⟩,(R Z1480 u125 125),(R (R Z2298 u41 41) u46 46),(R u126 (R u110 Z3204 110) 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3449,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4006,Z981,Z981⟩,Z1746,(R u110 Z2474 110)⟩,⟨⟨Z480,Z3629,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u110 (R u70 Z1949 70) 110),(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3811,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u28 28) u59 59),(R Z2167 u122 122),Z2869⟩,⟨⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u126 Z1526 126),(R u126 (R u110 Z2365 110) 126),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3952,Z868,Z868⟩,Z1573,Z2394⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2580⟩,⟨⟨Z525,Z3690,Z525,Z525⟩,⟨(R u32 Z1174 32),Z4123,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z2002 71),Z2786⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3863,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1416,Z2250,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨(R u51 Z902 51),Z3972,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2421⟩,⟨⟨(R u65 Z412 65),Z3566,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1848,Z2687⟩,⟨⟨Z562,Z3735,Z562,Z562⟩,⟨(R u121 Z1257 121),Z4144,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2043,(R u51 Z2811 51)⟩,⟨⟨(R u71 Z726 71),Z3896,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2266,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u115 115),Z3992,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1705,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z457,Z3612,Z457,Z457⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1912 6),(R u61 Z2715 61)⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,Z2117,Z2840⟩,⟨⟨Z772,Z3915,Z772,Z772⟩,(R u32 Z1484 32),(R u110 Z2307 110),(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3470,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z987,Z4010,Z987,Z987⟩,(R u51 Z1752 51),Z2486⟩,⟨⟨Z487,Z3642,Z487,Z487⟩,⟨Z1132,Z4103,Z1132,Z1132⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,Z1354,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z832 65),Z3933,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1536 32),(R u126 (R u110 Z2369 110) 126),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3304 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3941,Z845,Z845⟩,(R u32 Z1541 32),Z2382⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,Z4017,Z994,Z994⟩,Z1768,Z2541⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨(R u6 Z650 6),Z3828,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1371 u123 123),Z2203,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3959,Z878,Z878⟩,(R Z1581 u96 96),Z2406⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1830,(R Z2592 u122 122)⟩,⟨⟨Z532,Z3710,Z532,Z532⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,Z2016,Z2792⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1424 u96 96),Z2255,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨(R u51 Z911 51),Z3979,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u1 Z1644 1),Z2429⟩,⟨⟨Z428,Z3574,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4056,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1874 u5 5),Z2692⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,Z2059,(R u51 Z2817 51)⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,Z1466,Z2271,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3436,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3997,Z963,Z963⟩,Z1730,(R u110 Z2464 110)⟩,⟨⟨Z468,Z3617,Z468,Z468⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,(R u70 Z1935 70),Z2733⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,(R Z1320 u122 122),(R u110 Z2144 110),(R Z2854 u115 115)⟩,⟨⟨(R Z791 u96 96),Z3920,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1506 u62 62),(R Z2328 u125 125),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3945,Z852,Z852⟩,Z1546,Z2386⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4022,Z999,Z999⟩,Z1799,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z510,Z3658,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1988 71),(R Z2778 u62 62)⟩,⟨⟨(R u70 Z667 70),Z3832,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2214,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z3963,Z886,Z886⟩,(R Z1585 u96 96),Z2413⟩,⟨⟨(R u65 Z399 65),Z3540,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1835,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3716,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1214 u96 96),Z4135,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2023,(R u126 Z2797 126)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u61 Z1432 61),Z2259,Z3095⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3983,Z925,Z925⟩,Z1693,Z2433⟩,⟨⟨Z437,Z3579,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1881,(R Z2696 u115 115)⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4162,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R u121 Z2093 121),Z2821⟩,⟨⟨Z746,Z3906,Z746,Z746⟩,(R Z1477 u125 125),Z2275,(R u126 (R u110 Z3198 110) 126)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4001,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1741 u97 97),Z2471⟩,⟨⟨Z474,Z3621,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨Z619,Z3805,Z619,Z619⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R u110 Z2154 110),Z2859⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1516 126),(R u126 (R u110 Z2361 110) 126),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z860,Z3949,Z860,Z860⟩,Z1560,Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,Z1812,Z2571⟩,⟨⟨Z519,Z3668,Z519,Z519⟩,⟨(R u32 Z1168 32),Z4119,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1997 71),Z2783⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3860,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1410,(R Z2220 u123 123),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3969,Z896,Z896⟩,(R u32 Z1595 32),Z2418⟩,⟨⟨(R u65 Z408 65),Z3550,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1845,Z2684⟩,⟨⟨Z559,Z3722,Z559,Z559⟩,⟨(R u121 Z1251 121),Z4140,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2034,Z2808⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1449 u25 25),Z2263,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3420,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z947 u115 115),Z3987,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1699,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z450,Z3602,Z450,Z450⟩,⟨(R u70 Z1091 70),Z4067,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1901 u69 69) u97 97),(R u61 Z2702 61)⟩,⟨⟨Z583,Z3776,Z583,Z583⟩,Z1300,(R u121 Z2106 121),Z2834⟩,⟨⟨(R u32 Z755 32),Z3910,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,(R u110 Z2303 110),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3456,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4007,Z984,Z984⟩,Z1748,(R u110 Z2477 110)⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1349,Z2170,Z2875⟩,⟨⟨(R u65 Z826 65),Z3930,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1528 u96 96),(R u110 Z2366 110),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3955,Z872,Z872⟩,Z1575,Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2583⟩,⟨⟨Z526,Z3692,Z526,Z526⟩,⟨(R u32 Z1178 32),Z4124,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2003 71),(R u126 Z2787 126)⟩,⟨⟨Z686,Z3864,Z686,Z686⟩,Z1417,Z2251,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z162,Z3382,Z162,Z162⟩,⟨Z903,Z3973,Z903,Z903⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2422⟩,⟨⟨Z417,Z3568,Z417,Z417⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1849,Z2688⟩,⟨⟨Z563,Z3752,Z563,Z563⟩,⟨(R u121 Z1258 121),Z4146,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2045,(R u51 Z2812 51)⟩,⟨⟨(R u71 Z727 71),Z3897,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2267,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3993,Z951,Z951⟩,Z1707,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨(R u70 Z1099 70),Z4072,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),(R Z2723 u49 49)⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1316,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2841⟩,⟨⟨Z778,Z3916,Z778,Z778⟩,Z1486,(R u110 Z2309 110),(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3477,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z4013,Z988,Z988⟩,(R u51 Z1754 51),(R u121 Z2519 121)⟩,⟨⟨Z490,Z3644,Z490,Z490⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1965 7),Z2754⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1356,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3934,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1537 32),(R u126 (R u110 Z2371 110) 126),Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
