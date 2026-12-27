import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132506789224625) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 1884305) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 414381199000682522)) (node (node (lf 385031) (lf 141303956250849) (lf 385031) (lf 385031)) (node (lf 128104447402121) (lf 139650460008506) (lf 128104447402121) (lf 128104447402121)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 630853) (lf 55531981545509)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 136351858360472) (lf 1744981) (lf 15973834922))) (node (node (node (lf 873787397950718084) (lf 2089175) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 117657945423896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4161142816) (lf 51133398294605)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 15436775508) (lf 58827831877675) (lf 58827831877675)) (lf 468414498119122952) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3195229) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 12080021511) (lf 14832378013) (lf 14832378013)) (lf 104466222637210) (lf 118761551593620) (lf 8389533773))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 123156577386536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443769540) (lf 53332622835744)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 1712209) (lf 136905372803303)) (node (node (lf 10805829787) (lf 1884167) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 999917878962077846) (lf 13503584176538449985582))) (node (node (node (lf 368669) (lf 17249067199) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 128654940913716) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3227941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 129206375243971) (lf 141302345375905)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 132505178579145) (lf 9150666052579048063176)) (node (node (lf 6509830173) (lf 12080783412) (lf 6509830173) (lf 6509830173)) (lf 1135011022429847708) (lf 9150593986187843240136) (lf 9372026984762366017710)))) (node (node (node (node (lf 548883) (lf 1085498367650955440) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 16107315312) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 9961593105864873607174) (lf 1157563659344281824) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 123158724870216) (lf 128105521160357) (lf 128105521160357)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 5838675991) (lf 3162439) (lf 5838675991) (lf 5838675991)) (lf 16040452267) (lf 14832738507) (lf 468429893160960036)) (node (node (lf 2214830101) (lf 16644087928) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 50583239802948) (lf 7584178277))) (node (node (node (lf 303109) (lf 17249018089) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 15436283928) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 9371954918371161194702)) (node (node (lf 17593863946260) (lf 3211615) (lf 17593863946260) (lf 17593863946260)) (lf 132503030833321) (lf 4058707078566841499718) (lf 62129454227497)) (node (node (lf 8117414157133615939732) (lf 13422362631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 52232641470487) (lf 13429734147099646853164))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 131952670539816) (lf 2751782947) (lf 2751782947)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769480) (lf 123710025179345)) (node (node (lf 119309428072601) (lf 1105925) (lf 119309428072601) (lf 119309428072601)) (lf 29140480991253) (lf 62128917192783) (lf 136904835915945)) (node (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 123709622509769) (lf 132507192090799))) (node (node (node (lf 1286289) (lf 17114718431) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 139650057355316) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 15705358442) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 8855378520966094717072) (lf 9150666052578913616040)) (node (node (lf 123705863954585) (lf 13422960712) (lf 123705863954585) (lf 123705863954585)) (lf 4228341807) (lf 9150593986187708924056) (lf 1974385)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 16912621692) (lf 29139809902627) (lf 29139809902627)) (lf 139650795946142) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 128105521160329) (lf 131954818023496) (lf 128105521160329) (lf 128105521160329)) (lf 8486466154191170060422) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 990906280989769924) (lf 127558718357668)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 279256166205571098) (lf 50583239688212) (lf 8389484645))) (node (node (node (lf 1351813) (lf 141303956185305) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 138548666662936) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 68725987057741)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035269) (lf 9371950412022486253726)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 1080961228892078224) (lf 16040730831) (lf 66528037642313)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 51682885648406) (lf 69826572574827))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3244315) (lf 29139004465171) (lf 29139004465171)) (node (lf 401453) (lf 15436873824) (lf 401453) (lf 401453)) (lf 58829979639883) (lf 123709890961617)) (node (node (lf 7969822186296669536392) (lf 1187973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140413874196) (lf 101553310987325458780586000) (lf 132506789388457)) (node (node (lf 14966579351) (lf 16912449543) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 123709622493385) (lf 140203907735759))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 468400752277372936) (lf 119859250413626) (lf 468400752277372936) (lf 468400752277372936)) (lf 1630279) (lf 53332690034719)) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 17047535742) (lf 3154468903) (lf 3154468903)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 4161060886) (lf 6107603027) (lf 7449960491)) (node (node (lf 1008894837821472912) (lf 14362484822) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 516127) (lf 52233044189211) (lf 62129856716849)))) (node (node (node (node (lf 1597575) (lf 2089209) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 53332555817045)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453701) (lf 123710025162959)) (node (node (lf 963853893275631750) (lf 3178833) (lf 963853893275631750) (lf 963853893275631750)) (lf 7583703087) (lf 6376005711) (lf 15638257831)) (node (node (lf 12684861595) (lf 10200743943) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 121510330671253) (lf 8389484589))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 109962437656616) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 105180088500219139439820828)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 128106595131529) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3162479) (lf 119309428007063) (lf 119309428007063)) (lf 3557187603) (lf 14966972615) (lf 132506789404901)) (node (node (lf 6375596059) (lf 15033171975) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 14967054551) (lf 69826572574767))) (node (node (node (lf 237585) (lf 69826371108926) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 119858847760436) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747289283) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3244321) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 113813212455107) (lf 123709890896033)) (node (node (lf 50031738724379) (lf 11275378728) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 123709085573321) (lf 136905372803273)) (node (node (lf 2214846489) (lf 10201735192) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 136904298930377) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 141304358904033) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 12027628456416746422278) (lf 69825498701903)) (node (node (lf 6641530511650192507012) (lf 3260721) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 13060772240729089523746)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 5839151171) (lf 61030076801067)) (node (node (lf 2885984291) (lf 15033573472) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 423388948615282762) (lf 132507192074449))))) (node (node (node (node (node (lf 548869) (lf 141303419117745) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 15704342545) (lf 3422904355) (lf 3422904355)) (lf 8523341871) (lf 423388398255423514)) (node (node (lf 385055) (lf 1157564759124410608) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 116561655005256) (lf 101716705222821) (lf 101716705222821)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 1677910035) (lf 3195205) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 761933) (lf 7047258181)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 51132995624981) (lf 130857655943338))) (node (node (node (lf 1089541) (lf 1892567) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 119856968712216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4026925088) (lf 68725718605909)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 468418346611163144) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 3277149) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 6375989319) (lf 1908841)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 120960574849172) (lf 8389533741))) (node (node (node (lf 1368199) (lf 17181941980) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 125355600674856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3326229) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 15436824666) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7969930299079227113608) (lf 53332488618016)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 53331750412365) (lf 132506789404873)) (node (node (lf 10805829783) (lf 1884295) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 123709622509781) (lf 132507192090855))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 9298167940976811278492)) (node (node (lf 83418980840616371454885892) (lf 3309861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 9445746397716005191888)) (node (node (lf 87421711769747) (lf 13422362629) (lf 87421711769747) (lf 87421711769747)) (lf 103366241058964) (lf 132506252353741) (lf 9150666052579048063144)) (node (node (lf 6509830169) (lf 12482723857) (lf 6509830169) (lf 6509830169)) (lf 1135011022027194524) (lf 9150593986187843240088) (lf 9372026984762365821102)))) (node (node (node (node (lf 548899) (lf 1153054011731607728) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 16643981329) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 122610245001371)) (node (node (lf 1302673) (lf 3162371) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 125357748158536) (lf 101716705222793) (lf 101716705222793)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 5838659603) (lf 3211591) (lf 5838659603) (lf 5838659603)) (lf 12819226791) (lf 14027432133) (lf 128108474179749)) (node (node (lf 4093911069) (lf 16912449541) (lf 4093911069) (lf 4093911069)) (lf 2287666513556575436826) (lf 50583239802900) (lf 8389533803))) (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 8265145767599913156766)) (node (node (lf 13745371906056) (lf 3277151) (lf 13745371906056) (lf 13745371906056)) (lf 797232803100295312) (lf 14027448523) (lf 66527500738633)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 47834326425623) (lf 13429788193594112835628))) (node (node (node (lf 79790579942186610048679940) (lf 16980345020) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 136350717116456) (lf 3154452519) (lf 3154452519)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 138553095848026) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443753096) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 53331750395977) (lf 128108608430249)) (node (node (lf 12819095707) (lf 16107233392) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 136904298930391) (lf 140203907735783))) (node (node (node (lf 1417361) (lf 17114718399) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3309863) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 16108011632) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 4161159206) (lf 8855446076609906966672) (lf 1925227)) (node (node (lf 123705863938201) (lf 14227767313) (lf 123705863938201) (lf 123705863938201)) (lf 4228341791) (lf 1794139) (lf 7584211049)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 17046683665) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 120960977551514)) (node (node (lf 1433735) (lf 3227907) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489772093574) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 1695823) (lf 15369535652)) (node (node (lf 6241624093) (lf 1187847) (lf 6241624093) (lf 6241624093)) (lf 270248416591036442) (lf 121510599237829) (lf 7181475917))) (node (node (node (lf 1613957) (lf 141303956185273) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 139648178307096) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 68725987057693)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 15436791894) (lf 102816082649251) (lf 102816082649251)) (lf 114912455598217) (lf 1843297)) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (lf 434227) (lf 13893198023) (lf 66528037642281)) (node (node (lf 6375612447) (lf 14362402902) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 47834259308566) (lf 62129856929871))) (node (node (node (lf 6198790635083801870468) (lf 8523726942) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 109963242962996) (lf 127004935774371) (lf 127004935774371)) (lf 112713432342723) (lf 123709890928845)) (node (node (lf 46731190509587) (lf 3277083) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 128657893703776) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 141302345474265)) (node (node (lf 7969822190145161576584) (lf 10200743941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988905898004) (lf 101553901283135817486237712) (lf 136904835899593)) (node (node (lf 14966841503) (lf 16912539772) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 136904298930389) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 141304359002361) (lf 1417373) (lf 1417373)) (node (lf 468400752277356552) (lf 123157785346106) (lf 468400752277356552) (lf 468400752277356552)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 6778806307)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 5704933443) (lf 7181459531)) (node (node (lf 1008894837687255184) (lf 14630469649) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1040447) (lf 51133398278219) (lf 7583965233)))) (node (node (node (node (lf 1335443) (lf 2040039) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 53332555817037)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 140202833862863)) (node (node (lf 963857191877664902) (lf 3211601) (lf 963857191877664902) (lf 963857191877664902)) (lf 3288703017) (lf 7449747535) (lf 128108608413863)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 120960776315076) (lf 8389533797))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 116559507521576) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668971721) (lf 53332555735073)) (node (node (lf 88520954912905) (lf 3211631) (lf 88520954912905) (lf 88520954912905)) (lf 483379) (lf 16040714439) (lf 136904835916005)) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 14564384967) (lf 69826438324303))) (node (node (node (lf 368657) (lf 69826371108926) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 123157382692916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840311491) (lf 139103322218653)) (node (node (lf 46732801155093) (lf 3277089) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 139653010145376) (lf 11611234469) (lf 11611234469)) (lf 120410416455883) (lf 141302345474209)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 6509830175) (lf 11274616849) (lf 6509830175) (lf 6509830175)) (lf 851282596235411612) (lf 123709622395033) (lf 140203773485263))) (node (node (node (lf 253969) (lf 141304224751857) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 131953878499386) (lf 97318121824393) (lf 97318121824393)) (lf 12027664488512367419398) (lf 69825498701855)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 1876069)) (node (node (lf 981886983952629915) (lf 1884165) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716906541208) (lf 5839151123) (lf 58830516477995)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 3468402267056396386330) (lf 132507192074417))))) (node (node (node (node (node (lf 286727) (lf 1153054011731804368) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 15704662122) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 647199) (lf 1157564759124410592) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 117661166649416) (lf 97318121808009) (lf 97318121808009)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 47830433718291) (lf 3227973) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 7047258149)) (node (node (lf 4093878299) (lf 16107217008) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 46734814781461) (lf 15772237994))) (node (node (node (lf 73733) (lf 139654621610198) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1597507) (lf 51133398294557)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 468418346611146760) (lf 140202699612367)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849709) (lf 7449731143) (lf 66528037642341)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 990910679573102740) (lf 8389435469))) (node (node (node (lf 1630343) (lf 17181941948) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 15436415016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 123710025212113)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 119311441764553) (lf 140203907735787))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3162407) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580123812) (lf 138553766936676) (lf 846773498580123812) (lf 846773498580123812)) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 13422862408) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 132506252353737) (lf 9150634525732254580904)) (node (node (lf 87046200935750735069642768) (lf 12483436602) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 9150562459341049888920) (lf 9372026984762097385646)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 16644186232) (lf 93469629776035) (lf 93469629776035)) (lf 139650796044462) (lf 122060556427466)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 15436677192) (lf 128105521225897) (lf 128105521225897)) (lf 7896134315035445444742) (lf 105785658228184424664121374)) (node (node (lf 5838725143) (lf 3227975) (lf 5838725143) (lf 5838725143)) (lf 16040452263) (lf 14832771277) (lf 15571132612)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 279256166205636650) (lf 46734747664404) (lf 7584178253))) (node (node (node (lf 1122437) (lf 16712016089) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 131951596797976) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035271) (lf 9371954918371161194654)) (node (node (lf 17593863946248) (lf 3318163) (lf 17593863946248) (lf 17593863946248)) (lf 1080961229026328720) (lf 14027448519) (lf 66527500738601)) (node (node (lf 2214846491) (lf 14227767303) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 52232641372183) (lf 13429788190295175299116))) (node (node (node (lf 79791760533807327459983364) (lf 140754468700348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 138549740404776) (lf 3154436131) (lf 3154436131)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 368683) (lf 139652607492186) (lf 368683) (lf 368683)) (lf 1663051) (lf 141302345490641)) (node (node (lf 7969714099905612644488) (lf 1187845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012708) (lf 62128917192781) (lf 136905372803301)) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 123709622509721) (lf 132507192058063))) (node (node (node (lf 1679505) (lf 17114587327) (lf 1679505) (lf 1679505)) (node (lf 468400752277372964) (lf 116560715481146) (lf 468400752277372964) (lf 468400752277372964)) (lf 8412670172895966150788) (lf 53332690034767)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 16644882552) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 4161159190) (lf 8855446076609772716176) (lf 7449960547)) (node (node (lf 725166411895472272) (lf 14228267092) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341883) (lf 52233044189267) (lf 7584211025)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 17046839422) (lf 29140078338083) (lf 29140078338083)) (lf 4228358193) (lf 122060489179290)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 138551887888456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3244363) (lf 118208171532435) (lf 118208171532435)) (lf 3288719401) (lf 5436465227) (lf 127558718357668)) (node (node (lf 10805813403) (lf 1105937) (lf 10805813403) (lf 10805813403)) (lf 279255615845777434) (lf 121510599237781) (lf 7181475885))) (node (node (node (lf 1105927) (lf 141303956054201) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (lf 3615931174303144902723) (lf 68725718556749)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906181) (lf 53332690051153)) (node (node (lf 101715631349911) (lf 3309933) (lf 101715631349911) (lf 101715631349911)) (lf 3959857203) (lf 14966972619) (lf 62129453998121)) (node (node (lf 2080595991) (lf 14630469639) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 51682885550102) (lf 62129856929839))) (node (node (node (lf 7379382255801213173892) (lf 8523726910) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853827) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3178785) (lf 46732801122323) (lf 46732801122323)) (node (lf 368677) (lf 131956428636256) (lf 368677) (lf 368677)) (lf 12175328513094859710530) (lf 123709890961569)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 101553901350691461298487312) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 17046683655) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 123709622493337) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 141304359002353) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 125356808634426) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 117110136316053) (lf 3178801) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 7181459523)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 5704933395) (lf 7181459499)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 51133398278171) (lf 508967238012370992)))) (node (node (node (node (lf 1597587) (lf 2040023) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 109961363914776) (lf 55528894308389) (lf 55528894308389)) (lf 4161241136) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 140202833862815)) (node (node (lf 963857191810515078) (lf 3244369) (lf 963857191810515078) (lf 963857191810515078)) (lf 7583703085) (lf 5302214727) (lf 16040911015)) (node (node (lf 10805813397) (lf 11274616839) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 990910679573102740) (lf 7584129101))) (node (node (node (lf 581639) (lf 8389369917) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 111063963566275) (lf 105181121517887267174711324)) (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013001) (lf 53332622934096)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (lf 417827) (lf 16040845519) (lf 128108608659657)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 14967038103) (lf 69826438324271))) (node (node (node (lf 630801) (lf 17249067247) (lf 630801) (lf 630801)) (node (lf 1035920284480454790) (lf 125356405981236) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 15436906596) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 141302345441489)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524836) (lf 132506252353743) (lf 132506789159081)) (node (node (lf 2214830105) (lf 11275477032) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 136904298930329) (lf 140203773485231))) (node (node (node (lf 385041) (lf 141304224751841) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (lf 12027664488512300269574) (lf 52232909938767)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 663629) (lf 6778806341)) (node (node (lf 981886983818403986) (lf 1884293) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858458792) (lf 6107586627) (lf 131407411765419)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 8523341883) (lf 423388948615282714) (lf 141303419314385))))) (node (node (node (node (node (lf 286739) (lf 1153054011731804336) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 16107044881) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 647215) (lf 1157564758855909600) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 119860189937736) (lf 128104984289445) (lf 128104984289445)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 2080579607) (lf 3342661) (lf 2080579607) (lf 2080579607)) (lf 12819226795) (lf 13758980293) (lf 6778560549)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 51132995510293) (lf 130857655943338))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 88255274414894044227608580) (lf 125354526933016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614661) (lf 140202699612319)) (node (node (lf 18143619751945) (lf 3162463) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849705) (lf 7449862223) (lf 62129454227529)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 104466155389082) (lf 1761367) (lf 8389435437))) (node (node (node (lf 1122313) (lf 140754468700348) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 131956025983066) (lf 3288703019) (lf 3288703019)) (lf 8560262138234951729288) (lf 141302345490653)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834773) (lf 62127843434569) (lf 136904835915977)) (node (node (lf 14966595743) (lf 15704580202) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 119311441764505) (lf 132507192090831))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 138550545711156) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 8265082710607389065360) (lf 9150666052579047833768)) (node (node (lf 123705863954589) (lf 13422362641) (lf 123705863954589) (lf 123705863954589)) (lf 516155) (lf 9150593986187843141784) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204357) (lf 1153054011328954544) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 122060556427418)) (node (node (lf 1695889) (lf 3195139) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 128656283091016) (lf 128104984289417) (lf 128104984289417)) (lf 8486430125394151096454) (lf 105785658223678075989245982)) (node (node (lf 84023517438318590189256710) (lf 3342663) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 14832738501) (lf 15571132580)) (node (node (lf 4093878293) (lf 17046683653) (lf 4093878293) (lf 4093878293)) (lf 279256166205636634) (lf 414377900465750036) (lf 7584178221))) (node (node (node (lf 1220741) (lf 16712016057) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 136349643374616) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 119311039013061) (lf 9371954918370892693662)) (node (node (lf 17593863929864) (lf 3342687) (lf 17593863929864) (lf 17593863929864)) (lf 1080961229026295952) (lf 14966989007) (lf 57731139051561)) (node (node (lf 2214846487) (lf 14228185172) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 51682885648454) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 139649252048936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 141302345490593)) (node (node (lf 7969822190145161576596) (lf 1089553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32988906012692) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 119311441666201) (lf 132507192058031))) (node (node (node (lf 1286277) (lf 140203773386943) (lf 1286277) (lf 1286277)) (node (lf 468396903785332744) (lf 117660227125306) (lf 468396903785332744) (lf 468396903785332744)) (lf 8412670172896167501956) (lf 69825498701915)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 16913318012) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 3355754518) (lf 5839167571) (lf 7449960523)) (node (node (lf 1008894837821505680) (lf 14362001425) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 516143) (lf 52233044189259) (lf 7584210993)))) (node (node (node (node (lf 1335431) (lf 6577340466) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 92369177608216) (lf 55528894275619) (lf 55528894275619)) (lf 4228358177) (lf 1810525)) (node (node (lf 1433759) (lf 3293443) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 139651399532616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 3342667) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695688745) (lf 5436465223) (lf 16040927463)) (node (node (lf 10537361557) (lf 1187975) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 119311307415701) (lf 8389484621))) (node (node (node (lf 73735) (lf 136904835801273) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 119310502109321) (lf 53332690051105)) (node (node (lf 119307280507017) (lf 3342701) (lf 119307280507017) (lf 119307280507017)) (lf 3557187619) (lf 16040714443) (lf 66527500509225)) (node (node (lf 4228112411) (lf 14630838362) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 122610110881991) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 8523595838) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3211553) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 136354475212896) (lf 499757) (lf 499757)) (lf 12175328519692063703115) (lf 141302345474257)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 132505178595533) (lf 128108474212521)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 119311307448473) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 141304359002337) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 15436562490) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3211569) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 630859) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 6107619411) (lf 61030076801099)) (node (node (lf 2617548835) (lf 15033171985) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 52232909905947) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 2089191) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (lf 4161241120) (lf 53332555816989)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 468418346611163204) (lf 122610245099727)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (lf 7583703081) (lf 6375989323) (lf 15503777959)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 120960776315028) (lf 7584129069))) (node (node (node (lf 1122439) (lf 8389361724) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 119858042454056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 105181121531399715324264476)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 123159932829786) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906121) (lf 53332622934048)) (node (node (lf 119307817394325) (lf 3309935) (lf 119307817394325) (lf 119307817394325)) (lf 417811) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 14430036119) (lf 13503521126143666798638))) (node (node (node (lf 237573) (lf 17249067231) (lf 237573) (lf 237573)) (node (lf 1035923583082487942) (lf 15436513332) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117111747322053) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3195173) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 120410282221763) (lf 141302345441441)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524820) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 53328528777241) (lf 12080021521) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913244) (lf 136903761928345) (lf 9372026984762366017742))) (node (node (node (lf 647185) (lf 141304224686305) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 138550948364346) (lf 128105521160359) (lf 128105521160359)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 6778806309)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 136351858458776) (lf 6107586579) (lf 15973834954)) (node (node (lf 3422871587) (lf 1884177) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 423388948615217178) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f92627c845075230444f083d1189e2792652c9d90ae2185c2c4843f1822278441180af015a202c3868ca50e2532ce39f870c968f22cc044491393ea244c33f8cc8922730744fa85770da6264c04f894d0c2e320c50a85f90bfa214c42b85af0b620bec29281bb085e02ec04488b1128e233c4528913199a27b432a8a11196620fc5048185168d333662a8589030613d40af84d507121ddc40b4ccb8e721c32663cbe3083d30764fa806900da27e43308c1d198e33266418a14998f171c4f8866b17b533062a781e30d8530766608a1513b227e460e8cc58aee19ac62e4cc18c2e3302661c61718e533064fc89d9197b19bc6394bc990c22f22634c01d02ea314a5e4ccbd00da01a4634887510f22844331866717921f1466183a097930e7c5028617011a01ac15e8209181e1e444f08bc913f931a665e8617011a01ac504885d10420e7c1d089f11982331450282bd04121e2c508864b13da15bc2c4843f0e2631a2662ccbd074221741cf8cc1198718243bf4cc1811e0234045806d00d601a40bc801b003a0af465fc4ed0efd32f64208a110752185c41f4cbb8aee3172656ccad029932e61db883e996f21a43bf4cb582020322659c0af015a214c3d7880a99631f943bf4caf8f122812656c599098532ae199834c995303bc1b14ca787020d82652c2390ecd105e20b86be99470df407a8380994302bc056880a993f08743844c9d8fee1dfa64dc3f310b1326605780ad1011325e3a6880e992b0e844f24c9381b60d42648c54f0d79323e1998816991b08741a64c8b8bf2205c42984cd0eee1ebc3bf8a0499132fdc50a4c878cd2320c642cbdb1429320e40f8a0099030eac1c74c7f88e216ba63ec1450272032263dc3a9107d31e61f9836a98ef08741a94c7598ba2762639c1e30d7d31c640d8a0098df15bc2d84c6d8e1a27f2635c56f18b931a63c489fc98cf0ccc1a74c658ade1622631c54f18c319ac35e4c5f8f62214a62ec1090b61316e3958b4898b30d4c62bc3a9109531562b7858a98a713bc30a4c5190ea2112627c0af015a0fb442a841f0f5e078c405887f13f1313643a8842989719d44294c4982122762623c33b06d931161f38c4386d6099420e4c4181ea0d8a61fc6690c1930f60848c3b87ce0db261cc87f109930de2b9857516452fe60f18bf8986b264c4a6809f019e03645914c3390f6210a618c33b102d30be3258842985b0fcc1b84c2b83ba035c0944c29801a239c613c947111d2cae5958088984b04242d94c2385a60b3c2114c2186660db260fc0d7069d307641089f09703036c5c04c1b83c61b0260cc3ab083d305e19a83ab06992d4e05780ad10ea2d4a60ac8a300cd304e3c58a08911b15bc608488b911a222a608c0db0b15303e1e0883e981b036c1a7493f81121efc45b892d127d24464a2891087bf10e4283846c87bb0f7c03983dc9817158c4074c098a161c32603cb4509d9301628784669807143c23645cb815602bc4f889f90b961baa600c71112f12ffe024812e965b19445964bfd8bb61baa5fdc7cb10092fe61f3841e97ef19a45ed4bf5901e2fce181880497e308b43874bef8cd61afa5f6c2330e1d2fae1fe8b98975f2ebc4bf4be985de10825f3c2e300f12f961f9885497c70ea44224be196e6256a5efc67517b52f7618f83f308392f6e1f9885697b32e344b34bd7863e09ca5e2c10917892f561eb884497a71dc41c84bd18c8a21225e7c3d1179b192c4254b6784722d9a5e5c3b1071d2eae28c8baa97931c4c2cc8362978f19544264927928a249a45cc92f1137022444d88b8978b25ac411897a97870edc1c74bc18a9e1b025dfc5770cd617f25dec1750c292eee0f1812e977320542c64bb787a2212a5dac079176711943894bb18fe612925d7c79112ed2eb6185809c9757146c4294ba98fda1b0a5d3c653174b117c2cd48cd928a23325d1c7ef08412e860e98410973f215c2938854973b02240b088b11737251c4674b998cea215a5cbc5af0a4a214a5cac7b710a52e4e1e883a097230d6c3894b8f8052009c1e08352971b00ac0138b8097171f445c4c55d10152e1e11c87570e1d2e1643f88429707119403c4b818ade16325bfc3b1107d2df632a8b7b90ee210a5bcc69f09d218525bbc4590b352dd632e884296ab00ac0138b5496e700a40138b4c96e319bc42b4b6f87a221125b6c2390e1d2dae1d5838c96d319043074b678ea21c3a5b2c4630e292d8e4c1879b12ed2d8630e883e91d3250c4744b5f866a2d76014802706a12d6e23184ca96b3250c4864b578c2e17e25aac5710b192d4e3e5880c96a3234c478c93d11e12d3e19a83b706992d3619983509697143c03c4b49889a1c225a3c7a10f46019a5a2c50910852d0e15483a2968310fc2c44b3f8196162a59ac8a316692cf60d383a0967705d43074b3982120db259bc44d0b112cd63cf8066966721744224b3181aa162a597c7130e1a1d5411e4b21801a087c5904b2d8c9e01e2595c8b11123019c44888a496531e24569488b91160032593c4eb0f092c9606e8b23801a2c86033888b128a228a58fc3d310952c762748b1b8d4a183258cc3fd10a911fe23f84e508792c5e0068089111e251c4584b1591620222589c79b15a92c4621c877e961f083c3894b0d88c61c32585c0f50b412c265768add0e4a2baa583c02f018a065c0bb808b00f1) (q (ReplayFast.packedGroup 6 0x466020811884bf010c12f42598086096208ec0410239119e019846681ff00bc07f432d815a0cb2122c031048907be05581ee84bb010c12e42618086098212dc04304b511b6019846c88d300cc234446f806611ba121c031048508fe018823e848300c4120423d806208f269fc02f1a7d33be2838cee87bf00cc1ef4d8985b20cb26c3c1a70cce361603b83e29b0713a43064d8189d21e126bfc69f0c1935f6274877e9af7201c298880e9af31ebc4034d7789d21f5c3bf4d7589d214fa691cd23154935ce20188549ae301440aa48b1846e1c3a452cd5f0f7602244588947114a1e643cb80669adf0aa41884d6d8efe141c3864d6b839a0e826b4c5771531359e158839e915f22bc0444d6589ba1dfa6b1c50f0e25358616a834c9abf18cc6aec3c9107d356e17d82f906d535662028d578cf6215a06bc0d707920d3a6aac191069d22ae033892d1155354e33f8d518aee16ba6a7c61d1535346668c8a9e9a9b0ccc084836e9a9710ec3bf4c27984e0032482c9431209352617682eb06d5351e15b839e9a8b0ea41cf4d4381960d3a6a0c81518b9240e48d8947120534f63d788511a7934fe062819701f934f62da8d3b88e21c8269cc209048534de028814a9a6b082c1cf45df80a2177c0a94d338212287a698c2db073d34be3c88aa29a5b157c3724d2b85720e7a694c20f0699349e22b870c9a4b1e245514d238f162a8a68dcaa51a362aa2690c5771535347e230870c9a3b0c143c04909928a242268dc79b153d34663cd8aa4881f0cec1fe838e881b103c04b840c96a718cc5a9883e9a2f101434488569a2b290456a8adb14e6344e18f83ed08393446246852d0a762022687c3090579343632f865d00f1196e32c865b00f132f630c8cbc9a1719cc36085170b5d342603a807707b5341e1b0835d034603ea682c3b114f1340e19d8d0187ce0daa67fc4990d792eb60218bac99fb0c9c3e9880c99f700bc01985a099f315c459b4cf785c20f6a67ac301100d33ce180880a99e31bbc57448af928a22ba677c43909dd228e01780330b45223e5008ced1402223c50889fd192a01a430b88a313f219044f6856f0b1211344f4879b14121d0c66d48a3911e28444fe8c95013e253430b8675107e1af435f8c4b1732062c16b879b0f221e945d582fb00ce1efc4518939928a24e2447c9fd18e201a43228c950c9627b42b785a7015e02a430b8589111e10fc22689d90bc627a426184711849223e5008c9500d2192c4f6856f0c8a27e430b8589087e113c22684470b16223c33a8ced903e2852447c9e9023e28044c980af0152027c4a685af0b621af435f84710166145c0c484c508f21d2c48589dd128e229445e888f00ce037c0068219077a0cdc1a64ceb866a0d32674c44d093d339e0f1841e99cb20243d78c4a99c70c7c3fa4ce185721e12668c0af015a330e3e18808995b13ac3bf4c998cea3242645c8150b152d4e0c586be965f1ebc5f2490d803a031c62948cf84721c4a459c3c1069d172e3d7878087130f942104069990e02bc055806900da185c4fa85cb1166198433286eb19a2210450a8389192922ce2e589f5015e02ac0548617191619544fc88cf141222cc4f885770cd6324466289e913b216bc2d88471020232b2459cc8b0c2e27d432a89f9119e28244598821142922ce500882313e215dc3378c911326027c42987b90f6e1afc42b81b1011222cc4a1890d0b5e17e42178478919f2804467882313e1233e645865513f2280440f8a1513ea2cbc4fe85cb132602ac054809f0c2e15dc3358b530e8a27744298cc30bf217f435f885713b216c429080bb036a060417d81010112053445880f5128e2784467821d182e057a5a9cc8b0caa27e44fa866b140232645a987af10a6285266fc77f195d33760a689d899b702bc056879110121f0c5024c8b990e02bc2e580ab00d201b433186eb13ea284459789fd0c2e322c4f8879b141221e450a883f07520e22597cc8b165d33663d7877e994b1ebc42a4bc9848e0dc2597cc87015e172c055806900da2cbc33186eb1422185c6528a1517922dfc4f24ca593e227d460ec67f17b52cbe2e589f5190e02bc0558c1d165e2824652887513f2285466bc66f17b50e2633f8577071132862bb866b0b5d2cbe6418b2f0fd2307442089f50c2e285465089f90caa27b42b883890cfe32564f88c8b904628021c4cc8b0bfa215c0ab83e507123252650c6b3110d307660e85cb13ea321c05780ab00d201b430b86eb13f219846508a0919b22d6c66b89e896b702bc0548b5a99b3280439e89e9015e02ac37589f919af320c50a866f1921325e33f8c5e965f206450a89f5103a27c433f8c1d165e281464b8c5f14112cbe046806b12a2023c03687810efe13b400f843905761c3459783d119ab20a44224c4f90361f9260ecc4f14121ebc4fa86171402320c50a8c1d13da15c45a0870d0e261c8c39e873f041e27a44ee831f0b121fd424e8272983b195460e4cd38e7a2c32668c8770dd5333e3a78b0c994b21fc3754c97815e02b443d8c96989f1ebc4fa80af015a280439c87cb101e285443f8c1d93f2244e3378c9a8b9727d4643806900da185c60e86b30da6244c4f885cb0b8617242e689ed0cca27a42b88b3713fa329436986170b8627b42e689d91042313a666c2390e7e1c42627c571011a023c50a8c4f1046) (ReplayFast.packedGroup 6 0x397e40885850e1139761088219186d338e2a78ce29cb7185c6484e598ae615d44454e578c5638c272ac5710c322cda729ce2d100939461c68855053e172a727c57f112539363d58067126d392e4ff89c1165539264118adc9c8f1cdc5454e3d8c2e1af218bc3171c7a39164118ad09c831ec458c4e3d9c7a0c5c720866f1c87208c5614e419c760c5a71fc6f50afa205a71ec3171b3e38ee4118af09c73150435e4e378b8e166a71ac20f182d38ce30d8e318a961af2717c43f0e1938b660485669c570ecc714c2190699301e6038e279a1a210a603c84505c60b7438987810f0a117429b8c069c4b244460a4e238ee617e2710cc911509387e22880df1186241a70ec3fd1b91386e06d8e198c32162a70bc20f0e1d38561078e0d8e9a1c3a700c31f0839374e1fe836c8eef164c42143179c020c5c5348a5b17d6295a18bc6fb1b960cd46e98adb131e27545278abd159a15dc40b85af0b6210c41d58c17069e083c10880b3112e1c3c37c8af1086215dc50989d5131e1c8c39c873d15fe2a5c23a8c910a9e187c30d86c1035e1ddc3fa878f062e2caa3bbc6f70eee1ed47064e138e7a1c32708c45d0879383e3c788909c1b180c5a3815d112538066e58e011b3e2b9a705c3170fe938265338e079b9a2932700ce011bfd381658a8793112138067008a6917d6296a701c40107fe2caa700ce0117d637b2700cdcd148137fe51e8dcd14ad37f60ae8b229bf722fc4534df98a0630526fbc54f094537d605380a30d8127d64fa8019002a005c4904df3903e2a826f8c81f15a137be19a88169bdb37345274deb8f122bf26e8cdd102bd37a644988d09bcf06bc05d818102bd37962238478801b1bcc0064de38a3a240622889011213242423c48c991922d1a6f0c6171085003601e851d08f200344874ddf8c56377622785889bb719ac5374dd994b219ac52b4dd7953a2a6c3358a989bab207c5614dd39b96367a6e8cb9b1629373e2bb85b09b9b0eac4d94dcb9b96373455f867f155d373633786751559372e56d8abd0cd62b326e4c33b06d5371e15587829b8b2b5c30e8ac89b8714bc29c84c89b830f9c6dfc3b1083936f62a68549165536ee53c8db987ce0e3a6dbc4af096a20226dac93d0f2225426d9c04904e536c656d861d159936be573872d149d36b6184830d041936ae15c87809b531e2c5164da783a2046a6d2c5390929368e0e681769b432be43c88ae69b1f363c579879115c1367e1fe88569b3b29dc19d8d9b87fa0e326ccc53d0fca1ab604b86ae8d531ab404c86a89b2f025404886ae9b2b117c2614d9388aa130a6c8c1d102391ca6394873315c5015e05480569b1f1e2c3cd8ade9b1b2b3c30e8ac09b1704245114d899a72198c2cd4d398b4206942cd4cbf85b21e024dfc01b137d323665c89d78f3629724e9c07502ed16ae2d5836e939f1e044e5c713134708244d149c7843a2d3a4e1c6050efd26fe07789bb86c20d7c171823e936f13ac271860508d2166a4d9c335191926ae1f3841c934f13ac21e49a385b608f24cfcb1108ca32fa010c9850041266e4b689aa932f25a44d3498d931a268a4cac975133d26064c4899a92e326444cb4951930226524a4c9651291251e4ae8946928b25544a2494392fa250a49ec979127924c64ac8930925b2584496492192e2248247fc95111fd23e64a788f8807f00b401f4035929600d2477c02311dd26be0188d38813b0bf46c44057805a015a029c02d00a501560168054809b0284026404b8142012a027c0a1009d013601b804c809700dc025404f806e013a00cc0190139005e00b809c802b005404e4021939600824d5c9b30041269e4d780209347274c010499f937600824cdc9cf0041265e4eb8020932b271c0104949935600824a3c9a3004125164cd80209287270c010493d937e0082498c99f004124b64d38020924326dc01048ff932e008247cc9950041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d401048ef9292008204ac09500410106020802080cf23fc033400d91fe0032461c8ff118502264968088912f24b444b48a9927a22a244cc93d1131225649e889491db24f447c48939286224a470c94311c123264a188c8917f250c45f48a192862282472c9471241237e4a388ee918b251c46f48bd928e22f245bc94511d922d64a288e4915b251446246f992621be2044c8b7011122a645a808880cf22b403348a7914e019a44cc8a900cd003644c800c912f225c0064895912a0032449c893001934460228d108bbf0de42ef410f8072043a190c0a50641079605181e481c3009c07040e3804e038a112c029044908860148220844f00a411342238052088a127c03b049d11f601e847c88f700f423d4479807a11e2228c02b08a115460538550809b0094026404b804a012a2aac0a70aa9154e0538552809f009402740df804e037a69cc2db1a7136260568d8899a31ce46684c0580663012601c033180512560228494891b01142464491808a1242249c0450925123e022848e88d700cc2354057807e015a2b6c0af0ad9159e05785668ad702bc2b54569815e15a207cc02f01f103ee01780fa81fb00bc07e432b815a0caa197c0ad065d0cc6056833083db02ac0f641f1815607c2029c03f00a507ce05581f280ab00fc02a41178082045a08dc0410235))) (q (q (ReplayFast.packedGroup 6 0x3e272ece7d0cde19a41c283351cba28fc325860f02ae17c61f685f09cbb19e433d866f070a16041fe8e5d136a27cc73a4e5d8cd20cd43258df78c1e055c2f849db807a00dc6fb89a8933b167c0658c57069d0ed619a83b48be3315c1c74385933a2b646cf8a9d148227dc4b989b9066a276c55f86830d0a39ac5678e8b1c560e1431085f111223c1c58a8ea310a90e162b889f712e626e419a8b31102e1624738843f15a61c4c10789a319d61e143c084cd0f5e18041c2885493b72a744fb89b90bd63a2c4ed861707fa21545cf8c57173b0cd41a7838f071a03540dc8b9c93b7290454e89f712e626e45988e2b1d160cd41f683ab182e21545cf838d071e084417a81b91d8126764ce8d9f0cde26d44f98a3f1cf62a6a4cecef1133a2f6a1dac3b51aa9267630b83350cd2397451d860f02ae26744ab89db0cf219ec1fe88551e230e541c782cb05ea398c58a4f0f8a06224272ec6790cf63c3c35b85eb1cba02941fe84209de3367c19a867b0cf219d477889db12ae267451d83fd16322cc44648dc91ab6036c6088b1506a207dc75c4ef18cf219ec7788f0f93d626b473a4ef19e1217ac72ec33507fa3bc472e4c1f866a0ed460f4f0d871a3c2e14f87809e13029c05186c287730ee4166838c9c171ee47054f0788020ffc58a4f058a8a11d42514f038202374e19d8dd2862f0c5c7644f0189fa2caa77fc38d07220d0c0b04efd8a0a159a77dc3b119cd3bbe22484a49dab278400a8019002e251a505c62d16fd0c5e18b8a0b1daa36c465c4d4f8c5a353a76aca0b062e3bbc5208ed5147d3bbe50583171dde0ff455f83b7066a32e41c785f110ad3bbe505831707fa3b544b789f31ddd3b6e0d081549dab187465c4a0b9daa282c5278adb0bd60c5c1f38eda836b06d405d81609db732e41db8335069e032c7158aab13662b9c6af8a13131e185c31885a3114e118c45f838f152e3b6c05a81b5035a0384024812c9df306ec0d8812c9deb06fc3398b1494173b542f58317141629041fe89f712e63bd277bcb9b02c13bd619a83b71972140c7158ea5030e0e3a752c6391132248a505ced5062e0ff45058ea49de7005c4984ea590ae19e433d8d5f133a255c4ed83b7197218c419a8ceb071a215416a8ea49417282c76bc857066a19d45ae8ed7103a27ba76bcd5f066a3b5c778c03906d9282e2f58cb90c2e282c5b98eee9daf19e433d8cb90c6238ac4488ed7162937ee6fd80e09ddf0cd41db8cb91abe0e3c42b86310cf63b6a718c6311c613bb60708eeb816615ec2d84ee98eea0a9a5e2c027004a2f140954ee789c6159a505c335076e282c4f589b313f60284053834f0196168c21f846313ce1cdc2524ee588c6166a771cceb1c563b861088b229dbf15ec05d85b09dbb11742cd4edb866a38ac1a78899016a234c0b04ed5862e3b547698ada9db306c435f4ed5862e0ff47698ed49daf215419a83b705ea0e3276ac335076e0e3442a8771053e1ebc3c08ad29da718b465c4ed18ef20a9a5cbc687172d3b3e29285ae9d3b19e474e4ec1915e3b0458a4317862e3b267648a689d9b29843d88a629d9703640974e3d9086150471e4ec994b60fb45cc8ec79d8e295a069c8af162a398c75c858b0b12113c2238c1501a6309a763c82314bd3b160808c469d8722bc58a8e631d863ae42c54ec381b2033c760cc15088a309a75fc6f30de2309a74dc6171091310e33a8c6e862f0c5c6218ad91d3630bc54e4e9b95b60fb442b885513ee26e429383ab1d3606cc20f4ebd95aa1ec45694ebb9cc6304475cc5730aea309a75bc8af162a2d1c4498c151cc61112757c20b057539ee1f68e5d9cba305a621ce7b062e310c7574eb58756339a757ceaf149d3ace40d8af09d6315bc55e4eaf942627544c783350bd63a2c71583ab182e0d3c10880d51d5e0f9c7478161071d3abe46888d31126226431584449d5b055c3074eab889a1cbc2c4881116913aa617782f904d93a9617a8b2a9cbb215c33c867b10aa3a2c1088029066a3a9410c8211043a00a419a862b1cc639744558b15102e1ef417a86f9085a0e341a5858c9d3717ac74d4ea596623a942b985891d4f10b440b4ea5912a224c4698b4702c23a8e17a83949d4322bc5a38b15182a398c2228b3111253a6e7458335108a210c1d48617071e0e345ce8b318aea2cc2222c573088a1622621c3ab19d63a6c1f683350756310a464c36d1ab623240874e9f8b1210fc3894e9d97561af274dc3350bd6276c4ce83ed0756215442b867b0cf23a2c1a7838f071a03545ce4b5182c22d441534e99903a2ada74bcae10f622b7a74ac6ef15693a4e6cf8675103a28f2748c2af0f013a3e1d58e8d83b6107a745c335076a3a1e06e834e9cf70c5c73d8e8716093a2600c801500853a1e6cf8e7d8cea39f455d4e85809209c2741c9a30f013a0602484a49cff1ce43874e7d90462bba73dce77185e39ea702c7bd1c0939ee51d89ad13d6367c33d86791ceb0cd41f683ab1ce939e66cf8675103a2aea73bcc2f15552e7617a8b9c9ceb0d3c1c7841d19ce107c05a8181062a038445f8b469ce714d46774e718d0a1a0c71f86f7184e2c54737c3ff1cdb1ef442a4e6b8ae227dc4b989b9066a087440b8e2b06a21bc437980dd01aa222c60a8e698c423772733c73b15a1399621f8b0e9cc718bc31588909c570cd47154e6186a2) (ReplayFast.packedGroup 6 0x1464454892b07e6417460885710d1d3c06007801100260fcc4c88617114625a482e8c239042266a06bc1e30d660ccc1e080d7069a339c61183ef07e240740f1894f1296008c63986c30a323c02830c3c1181921260078011002641844c68849181e407680e8974a0c3003c009801120c220744cd5061909225d40098011001e042482e8997209e248482fc5770cd616c282ec1091edf078c06d812890930ccc82e8f6f01b60d3c82e8f6f01b640fc424505d8666004c008800f131a0f0482f85d320b9417e00780110026263440e896d006600bc82f8617111a16844cb505f87820ccc019802f0b4a417660689689093004c008800f07520f044c6887d1091416e10e8350a0b3086444850578f7622ba82ac40506da06f442b5053816a057a828c405020e0db2827c033005e413632585a291fb226447e4f6f8026004400789970ba63dba825c78b0041412608685b0a08f1c8c01980310e4a3002822c0130022003c821c81f12854106353860c9d1f0fac7474d578802355a81fc0130022003c30b8645207b248481dc5710b1540e63db868710b140de210818b083940d627c84fb18c940ce818841f031a062462a50318326063c62a502f98ae1072816cc57083d10663fa84190d8540ae1f987af10b140a62028b14a04f1a1c5ca4ffd806600c47fe5025843e0ef41a6502385aa2caa810c4031ab6215280fc2b70f0140760098011001e185c316901b9146265a80cc7010b19405e2c383508dfb205c37e8588a02b21144c650139cb2237411050118de21bcc445500f8132123a806c6e910621b92805c15502a2070c0f750098f120082803c09b081540163cd8020a0070374800c44f088e2c8a7ffcc0f128d3ff63cd871312f13fee29a86129ff3072c2054ff7838e07ba7fac5c30b3d3fce07a835e9fe30ea41b14fef8eb2132a7f6c3d707b201e25a5c84510860f5c1ec8b4a97cf2114421870f034e2f9a713c3d31c4d386e2b88e1a9fc7083c7f14feb81b616327f4c56509913f9e21b84949fcb15943764fe3878232aa6bcc3131af13f860848a329fbf3f645824fdd87ce2a027edc3a1074e0b741f14fd9866622ca7ebc3a105ba0e9a7eac1c10dc93f4e18f87330fe93f461e281dd08453f3e1b68fbb07e222ba7e6c813069926de7c186411cd6183c4db86129f97071c0f64fc993f2005c00a89949643085c5904fc78de63f1619b88169f8700f44488fbe9f830edc1a741178392045a7dfc5231f7b06fc58a4fbb86da0bdc1b74fb98af211cc2d94fb7819a0ce41a74b838b3e16840d38b829f6b01442634fb38e1614427d8c45f1ccd3ebe00b801900813eb601780330b493eae3a6870c9f53203c7d3c2df0e1d3e962328cca8143029c05084a513cd3e8e34188529f4315c42fe4f9f818603e27cec82315752f1e43f8bc69f3721fc7b44bd190fe2f427ccc6550c822b2a7cbc38d1f2b07e416482a69f271c945214f9183f6088a7c7c0d511253e363c58af49f170e343b888549f13185c65c4e038c4e18a47014f87863210727c2c4a9086e11a27bfcf7f16293e0e320859e9f031e2455a48b991721a2a7bfcebf102d3df621d853309193dee62f8ae89ef30cd45038a4907da0eac42a87af0f623c345234f7781aa3afa7bac0a7014a1fd21ffc3ff1ee71ee442a4f71833a1bb27b3c449093d321e6438f669edf00bc01989690caa16927b6c6550b3d3dae37788169ed319144214f67815602bc3754f65807a00e42d94f638c8a1a443734f1d80ce247a503cd9f1e3a281a7b0c8a9162a24ac345857111223d7e22486210b11281e19a89c91306281c1f683ab1c56305c1a7838f071a2e7c42a8211037202d40c182f5011222a458a8c2711e6234c1538e3f02c13d7632a8ee49eb737345604f598c8a212a7abc5d10c823b927aac6331ea70eec41f4f51887e31927a7c2ef05f209c2788c1e308413b2619d836d119215d405980bb1e22162a622cc451d913d362cd8f4b88723d2628384689e8f1e7c4484f458c1e3d0e73585a29e830fb46734f3f8c2e315a79ec6f50f513cee18f89aa9e7322844534d639ac61c4c38787f70e9e3cde58884669e6b15c42c44c45862e293c19a83ab188a305a799c4731e513cc60f081910d7d3cbe2318e669e5b032c2d14e798f122be2733c5c50b353856059810e9a2b171c2cf43fb8c96167a1c2c3fb16290c5e18b83851cf2290468a8ad91c2a399a789ce7b03c938566e68b4f1c2a2b3a733ce79062e0e1468a8ad915aa0ff442a87b115a61ebc3cd8acf0f02399c7894ee9866a3032102c2051dd13a4e3cd8ace9a2b0e0c43d83ab1a2939e673c8e9307093b5e38787130ea6119a73cce79070a0ff476b4f2b88c61682794c5790b5d3c9e3cd8a269b7b029c6de4f258f362b7273cc3851cf23a4a74cc577102d39e61c283171d3239e2791c56f0b5d3a6643d8e989e43091c6e44f1f886211e274ccf1d07da2e6474c4f1d87da3c6e1d58e009cfb39f43064385862e0e1441d88849e3322fc0704f1785ba1e0278ac71313461e12789c9a30e1d3c1e31780dd18a93bc62a686bc9d4706bc1b64e5d916e0a9a3d6c9350f5917c630f8ea2870b0e1472e8bdb1de219a456c864b0c1e055c19a85f09de339146e54ea382b217f272ece5d1b3d39f60e686129cf722a446d4e758d8213ec35f4e718a061af2735c197018a)) (q (ReplayFast.packedGroup 6 0x224445788d711ee0c8413182690702047c77081e51e0a25b25d8c0130022003c34789810e5640744c8841f129e252c011844d0b2216240c488150aea15cc72f88a706d607dc449499180de257401780311fe125f636185190aa525960098011001e3ff44c8897500260044007868f13024074256806f12ba00cc01780311ec6411c1b0836312c20ea419d836d083a107c18f895906e6251408481251336170c2e4896912ca25f46668979089a2ec24c8d01d00de2574017803106c20d8c1d4841d083e0c7c0f1895906e625523f9c7f3084512b6037895d005e00c41b183a9001e004400984ad067624b47b1898d107e01bc4ae802f00620d8c1d4800f0022004c037895d095a0cec4968f63131a185c7d689690c6a18dc822899107e6253c4a5802310aa2e7c42b841f083a0bbc0d982d116553ff67fe898c9ec700bc0188f0187a20d8a74dc9451a9304241b84cfb888e1622256c0130022003c80d84ac9313188c41f44ad895a1a3c4c444ad904e0db41b58247020201bc4ae802f005a004c008800f00620d841b183a9083e10740eb81af062635240a689450702042409081e304c60a5c4cd897519f625a4780898d207e33ec4b480130022003c25689210ae23a6c80a44ad806600c43488f630b821b94411887f095a1c4c3b04f01801e004c008899b01ae2084780899081af15c4311858a80df01bc06b896d208a26445ef8974a0c7153c3fa4e29877a38a282ec407073d30a623b8c29049d41661de834d059f0b3c20e504f877e408e0f0841ea02b20844c84f698b8e168206bc0d712aa004c008800f1ed23b844cb4f69904226441f9806f12ea035c199894f1296008c7b48d5910ae21545cf86b71ab6107c58a83bd1cc53da62d38333129e252c5988d5910aa2e7c4644f399e72012a770c5c719f5331e4708222984718b4607406f80de308c4c8406f801e00440098cc7131a0f0406b895500de266c2e68333005e00b41f9836d020205340eb841e998f308c4c883f301ae25540078013002201bc4cd85cd066600bc0168cc706da04040a681d70db640b2663cc2313220fcc06b8955001e004c008806f13361734199802f005a0db4080814d03ae331a74dc94f1296205c5cf836b20aa2d1c743c201208539ee18784109847003c009801100de308a46cc2b7080e0e9a36ac6170dcd1a3e40d897c89f7188c607406f80260044007806f042b206c4a141c390fa3da2038c3c1083901be34789690d66035c4aa833300260044007898100de176c4b281c3132213ec45184a3042a0fbc6a4842103ca235c46c88a100e1128e19983f1021a0db210ac3330d1e25a40098011001e260406b895500de176c27d88a312ca15bc1a2894f129600bc0168215113e2c5423a85af0b661464080810b093e128c22484410096098c1be814b0dbe1b5473d834d07520f04423898c9cf7253c4a5802318030864770421586661a3c4b480130022003c4c080d712aa01bc2ed81c3132213ec45189650ade253c4a5802300e2227445088af08ea16bc2d985190216127c2248441114e309c1de82150699228e1df8e8680e3253c00980110046003c03883a907820ef44c6889110ee3a6a27dc965006600c4391872b180101c61a7834d01aa253c4a5802309f6309c1088215009601c227dc94f004611042398c65093e128427d90590095070e06b895500de176c4b2868f12d215bc3598333129e252c1f9836d206604340e18eef1146107c20e81e51a9239ea74dc4491d363192777c68708ea16ba451c3a9001e004400983f320660ccc1b6810d114640520e1c00f0022004c347896907e640cc199836d021a228c0e1898c91470fcc199894f1296008c1e08855181e0d345cf8d5b0c6a408a0e1c34506660fcc347896900260044007898106da040401780d712aa00b403786df02960df413186d3021a176c4b286b310fe0084823903903860c6481741c3a066253c4a58023162a22bc44e88d50096079420f83bd00e3224481a8eee80df0d1406b89550b4e070c1be82630d1e25a42b785a701ae2554199894f129600bc016800f00e201bc0a68101023a228c7dd836f0b6216cc0d583a90a460d345a381f7208723a4127406f8026004400781d7183201bc4964c1987ce3062037c1d700de0ea420f901d87e641144c84f5990ee3da2037c0d712aa07a4037800f208a40747ac83a0a07b1ec442a501d80de003c2088307074a3d667ac817880e3035c4aa834500e201bc017802d00260044007898d07c60f04451814d03ae107c80dc3f320862642451c5a70666004c008800f020204740e4836d039e0f9c1d0892c8d1f035c4aa85d519f5070e017802d001e05440aa81c30239035e06b800f00260044199868f131a41844cb861711451a3e06b861718ae1a3a780c94f129624ae42b8b9f11711a3e19980130022003c606901a81af004c008800f0d1e25a406d903d01ae25d4007801100260ccc347896920c226343228c5718191a3e00780130022035c4ba868f1093303c4c6468f8caa228a06bc0130022003c4248345023e0dfc199802d0062078c06b898d0d1e0dac210824706260a4c4988269025e25f406d8997209e228c490861718e619bc40f89908d1f003c008801301ae26341f989911e0231cc3478997209e24843358c228d1f0fbc4a7894b07e23c0463981e30d86) (ReplayFast.packedGroup 6 0x36c66e488f8e1e1c3421f8101015602a4119888f13da15bc2c680cb029a3122447c45d11fe03bc2d5c59f07f601a224cc5ab13da12642b785b1211e185c44785b59c5e16222d5c49916b627a405780ad0b5601a43208c9913f2339450445ab8932280484785b10b6a214c42b8d3d048e16aa24ccb5b13d2280484987391412396c24c89ed1932166a24cca0121261ce4504873f13ba1c8c5ad89e91326027c046808b129a023c2b785b1095a16cc2918c430d12423c4fa89f90c2e19142c48a110892126441f82d7206222447058b149cb710fc72d909b13da162430b9096a137396c8498a010e7228245ad89e91932425e84785b09933185c0348641193227e272dc08d0116023c2b7857713da27d472d8675211e19044fc4e5b9402424c2b789ed08ba022c046808f0aee27d439c8a090e7e2d6c4f4885318be1ebc5028781212e3e0c2cf8e5b13f1425e4ee80cb212e276484cc0490255425e046808b011e03d40748ed51ef223fc15c89e4a1271c8c5ad89e9140201b4447908f10a61ebc7dc85b50b6231bc408857b13da215c17d909313ba1d1450487b1140a166c84acb1108d1424e447859b13d211d44fe8993013e253421f87090426309c68b8b1496b72d6c848c88f17b6423e05780ab0cd219d437289f8a11b054c0aa80c302392d6e50080af01521cf45ad84c9099627b4238843f211715bc05780ab0b5e19a433a89f90dca2c1e30b858880d701ac036884b0c1e2c1c1e88e6aa11303d42cf50878e12204c1a8508589923f9c2654d4b9a961252841c45b0efe14ec21e508187a20e7a2d5c8150b553d265888f48a0ff0694602801d01f541f61ae907b879a0f3c03c50799136250283bc2b70fba1e0283ac2ed1ee541ce41f87a107763052838c3a1074e069c16e8078a0df0dd41bb80529c9f15f4727506d8682205a835c8430cb641a61e988449ba3180c2fc81b7030e3742833c5650ba21b8a2a2ce310d7a1afc2a2818b165541963208ff4a0c320fc82dc6b7083d411e42a8b9f00460bbc58a50459a0229fa81fc44b067a224a80ec067126e1ea280dc6ff1f993fee7fd860ea02b276400b8019002a25127fec33306d53fc60f0862f0d7d3fb60d180f89f7b2acc1b6810914513ebe25a8c049e530c745954b4b884e3ca2007c00f1695389e0078e269f5b003c7f64f63801e3eba5f3c00f17cd2e0e0078b829d13003c7444bb5801e2ed2603c00f180d024e00780929b2f003c6cb4091801e0242020c00f0081025600780948087003c0214045801e0112686c00f1a19196e007865a9a0f003c6834b2d801e2cb203cc00f00f13aee06d81e312b2252c0978ebb113e013a770c1a703360e8a74dc4690b4539c633f88529bf3175c07c4d1d8bae0532653c50709d92ec6170832c975706640bb4b218caa2e124c8c2db0575261616d83629303066c0bc49798a323ef24bac35f06c60dd411f496d8d120fdc42c4969889e111c590496583da1ba24b0c7c30e41148e2d985230b61257610d82131645256610b833706a1255608481288d77036c35d494f8fb2407a397c67f1b3d1aee39786ba92970ef410f83528e230f14314883e84b7096c1868d1c895b15dc25646bb843a416c4098b488d1f110c37887088b9f19ac77545558a821312256c67f0b610bae2ae880484d72eac2aa42698c5a418440a8c1083ff0fdc595406f8cfe215a019c62d18c900c62b785b2805f1834016c53d0efd008e0d881b310ad004617b8010802707fc0fb834c80230bac20e400f8026003c0088943004625e44b28985006600c439c87108047004c008800f12ca261480e806f12ba00b40188991083a107c18982691292173c4b680230eba09ac14e824706e63a6a011d01d0026004400784ad1322107c13489490b9e25b44ac841d05a2253c4a58023126200bc18a89690d7625844aa85db12ea076c3478b47114e19cc27e8e708d1f004c008800f0d1e260480e8991083e10741688269129225642e7896d12620c5401789690d7625842b7872d00de252c01188a1117e013406f858d0e0e111c1378249112525862b7901d129e252c011810903b231741b885b30a4609244578df91d81173e25680130022003c2e785c9128a078c4ba4959a03a004c008800f095a0cfc1b68103021625542e7899a8d77004c008800f095a40740f0903312ea17244cd444b867e15d440b402f8d1e12b4037895d005e00c42eb8ca684d700b4018875d052d09a60098011001e1a3c4c0872b203a264420f841d00de253c4a5802305a2112c0c68503114e3054470826906e20dac0d78813067e0cf444984430e1208841358315094a128428b88ae84d3253c2258503004640740098011001e1a3c4c08991083a0b4420f818d1122246c47b872b12ca0bac770832112d209a422684a509421aec28b8554889740740098011001e1a3c4c08991083a0b44395841f00de257401780311f5a2ec422584fd0f4a12944c682691ec625641b0896106e60cec4a2812506d92ec60098011001e1a3c4c089911f5a1cac80e841f083a2ec477089969f5b004c008800f203a01bc4ae8dc9125a20fc7b1898c9dc3253c0118fad112223dc017803100de25741b089650d1e12b4175832104c60e042ea8ee103b625d27d6c4ad03c207744ba85d512a93b86017803100de25741b089650d1e253c4a58023182a)))) (q (q (ReplayFast.packedGroup 6 0x19a44cf885291cb267c034812313da02bc05588e513e2170c37288ff8cd2326a472cc87109e01ac41388830fd228444cf8069024627b43598993013e0234045808f015a175436589d910a621544b686870cfe0f941fa89e1115e27d447288f50c1a2cec47f883f0a0618e40308fd1032206345ff832091ff027c4a683a9078a0f0c1cf88910f2e23fc502499f933e28146388c9500d6284464380ad182531c60358a11133e28146438c711827285443c8c1298e3048c4f685d513b2170c4f8899f140a1ef43dd8993013e0fcc68b9090933f1ebc4cf812313da125c3bf8f4918e2170c81489f098e301a4091859b13d9267e6438c7110f2285409189ed0f5e01a4047902913e2170c845899f0b3540a66438c7110f2285409189ed1326027c05685d513b20fcc68b8109173e40a41b882f9162931c66388cc89e5b3cb41a74c71990e01ac4278c711105424e31486271121424658a9029932625340848fb906da0cf419f8c26990f02bc05580690dd2321c34a8c88990f048c4f68c870b8627c42ea89d9015e02ac03486e90cd20234045808f197627d2034c12313da19040344f2990ae320e0dd85b0824701ac50881231e5217342ed89f113d215bc7678f6119053b3e1e28cd18c6e20fa641c1231e5217344f8856f190628540358a11172e3b3c08f86b31326027c4a6902919a2226444888af11b62784847c1e517d22152668c7a70f321e8c4fe8a0514123344500502982463b3c0358a11023e1acc04f894d11aa30540f283c305a2108a7b0c63508921622794cc83142a02b464a4ecf990628541fb8857190628543448c949d3707942104c7586323ca261ac0df03ca06cc775412398e201ac508812318ea19a405780ab0dd2185c64a856f13b2162408485b3084e162c06c8c870b4e160404f894d0bca125c41f850105ae019c61a8907067a336e37e845098eb32542b78c74995f24bc76a4c8590560d7a497c3332141048e0358a11024618d43118637192a15bc4ec883d125d31b63dc8d72925f04242918c5d0d66027c4a68c6d05a2019c448892f190a1a340ec83f1083d32164c9809f07e6411c20f4c6d9326027c20e83ef07e60fc444d892f0d192f5e2938ece93c3264c04f83f5205127761198362824732542b785a700d628442c081231412220443c8a15015a17942c4843f14021d0c66d8c6c911b1cd40248bd6824732542b789d900d6284404f894d0b161624446883f01b210fc28089e105ae1e6c03389fd120e1c4c386820f04721c8c4ee831f1b6609cc2288123084e16ca47fc4eb11fd04161e1841c80d71acc05780ab011a022c047908f213a21fc43b8a09190a285433486e500d627c42e685c30b9227644f689e9195e27f484989f50d061a144258993013e25341d4909113c20f444f283ed07fe107c082841c995f427443f8a0910ee2854055908f015e321433486e500d627c42e689d90b9227a42e189ed0d66264c04f894d089a426c1d48bb913c20f444f283ed07fe2e7c20f841d036604160ee831d1ec101ae055908f015e427443b887f190a19a43728a1514120234045808f0cfe27d484989fd195e04144f685d50c1a13ac0354105a13a21dc43f8c85142a282434386890d66426c1d48105023e0fcc84b4105a13a21f4047808d011621fc43b8c85142a19fc4fa9093213602ac84780af0cd21b944fe8a091d362c644f283d11daa0ea42c085a71326027c4a689d90bca3edc06d8bb9092e0d4c0828968a1430fcc59c4105820a30aa84fc4eb0c1904162b78993013e25344f485db13b2041406d888d0b1a0d4c4ac844712d20874613818d113e013c097509da11e210a84dd08f10953a6e428908f1c1501ae055908f015e1b9403685d100d63a6a849c0ab211e02bc64286690dca285484989ed0baa183c0ab909b10960ea484e87af10a21e0414f839b0722279284ecbe51429426e306808f19de01ac2d15093990a28242f5908f142a1acc4c9809f011a022c047884b07520fcc20e841f06320c7c0d989dd17ca149c44d8a01125e1cfc3458b6d2126424476a50979326027c20e841f20660c6478950938d0e1a244c9809f10a21ee420f90331e25422e05780ab21161b92848c0db177239941a9508f8c8a01a2845c691015a27c247fc2b911fd1fce0f187f30d813cde19d8c3a9773303406d8bb89e3b0b4420e4e5b90ee211a705c7ef205d34f642583a918cd33960ba83a499bb15dc6474c998bf21dbc4294c599e3a154a624c91b0aa5310e1d4835296b705d43094b1784c20a5a24ccd3504b102b650080ad21221ce4504873f13ba12645ad89e91326027c4a6810d0216223c6248f33172a310c58b4c49815a28048488499020202a4055810913b20534065873914122d6c4f4908f0c2e326462a89ec9887100c3dc8858911f0cf41248c78815b02b484845ab8736212a056cb5b140212642d5908f10a61ebc84785a7015e02b404788091412317c502888f0e1a1c3c22e848d0e42081c47f859f01d23122447c06d1e6e1c322d5c5ab14222d6c4f48499132602bc056809f129a185c41f82d7111e215c42981bb0f5e0bec4048a090f6e32643d08b1513da40c4448488f893201a433a85ad13f219044f68e2f211516ae24c8101011a022c047870d0e1e10fc107888f1daa310c4f685ab0196166462c4c43815602a42b7858d0196) (q (ReplayFast.packedGroup 6 0x187463951678e6629128b2cb7f071e185c75651638f122b728b0c79b15dd0cb614d829905be0cb28afc07908ca166a8aec791151d448e8918ab0a2b7452c55d51598baa43f42cf514ba2962ad28abc0570bc205428aac23b0e25121624285c0999b2bc45278a69199a2b9a874c69721d13c3e3e482f1864e2022164c1f705e20b2478750578f7a415a7b3d0351ecd105e33a862d107e105c5cc51538c4618028a8c7ff05c938662b88e18a1b7183c306816d09c601e2787c24f21b6088a038c3c100e2107c60782d1208e063478746d58782107c60781d70da9453e1e98d669cb7195472d4fcb8dda3f2c371514d908a210c32e8faca2971e2c55b514985ba0afa8a3c31f1e214516115835ca1271e445584e0387fe424c70191438f6e3e8a701c4010f46380c4579072a1270ffc3d18857173e1a144578b15212641ca8a0c3e707190ad615a8016a27f0f9c790513d853e0f9c19d838ca277382c42a51398ffa1b9a89bc3a5039605e289ac3a9195544ce425913187aa44be1e98078a25b1ec45f2512b8f362aea894c875189a449e42283d31a1944961ae8ca306c5448e3c48ab69e3b21fc835493f90aa2e7c49f42d385ae3c72167c2d3059d44860bc807903960f4c88fc2ad073d44763e387c90029446e074899ea2332b743968a44a0df2b943968a4c80d301a4837507180d241c283ec06920f941ae034906a801f01a40074e2780d2389a7d6c0691f592f9e0348be6970701a45c14bb580d22ed2603c069180d005e0348016802b01a400a401980d20062686c0691a19196e034865a965b01a4596405380d2014a02ac06900a901e6034807893030e941cf81cb1301445e3a187cd090e1c8288ac0691912005400c8017008a1c82889c0690c9a192403c424385c6090a888c3f315fd443e1f9836ca21b1b9c375850d0ad141ee034907aa2170b8c884c1a707c1316635e8f3118b139761f38e5ca20f01a403c8b2d09be1832882c06907aa0f4c1cc8079165a138c3084ef380d2006477951038f162ba2880c19b214935ae0e98d6aa1ff167c2d185d108d143f603486530cae01e287dc6490c2543e633a8c5ca1ef1e143bf8309057543d60348017002a006449650f390d61dfa878c307057543be034864f1f5a2112876c533087613b2875c01f09ce0af2874c06909c601e432390e782ce183a852c1c9214943960ce81eca1c7074c86e4ce98e5633a2870c16d0749437e1588780a17b298c85e8a5ca1bb072c30750db916a237286cc5710df9435e3c48a5ca1ab0f0c18e841ca0a71e2c5304e5d87620cec5bf87a31b920e3c1c68503030e1e2c60a801103fa39724bcc97906d60db440b80b30402222a0dcc6010bf206e482950d3853e0b92868c3251015433e2b78c30a19b045404850cb839e0322047c08f00d20a2c02950c9900a431e2958efca18b044404850c3900e430616c832aa17f094c14c50bd8f36299a85dc2e3073d148642b88530bf20bec290893ea1731e4452e50b78f22298285ac33b14a142ce28484eea16329d410e8a36a15f073c20550ad8c2a18340cd8176a15701cc33350a994f6429e3cd8a74a14b031c0bb50a394322394528509d8f36298a7b1c069002a3d8a84dc21d195509a65508a5f15a209a45144b259a9e2a743118abe8ae715cc10b8b24a12f0acc1cf50918a5614142b5508b87be1854306819b0a1e199a841c56f102d41e61838780a07f01a400b8019002a2632814c4c70992142c2364fbf80a20a72725c30d191301a46444cdf99be2b9218bc345062d1f86034819700f11f7e3ef809b0fc125e6409903e92bb00a44ae4969805225a218bc84f062d136626c9082886725ec725400d88660032053c0a712f13abe01e8fbe9d13170c7b642cd90323aca102c2cd040938be1828eae811714cc04549918412264208bc0c7022d37ae5748d938f162baa6b8c79b15d533b60348017002a00644a149d793ae298a66fcdeb15ed33263ea8780992b03a40644bad80d22eb2644c0171d11321e316883e98e308f43894c1387ca21525cac62d1c5e319250ac01b0466341a508c66f0d7d283641f86bf05ae2826011854480d741d40354a05841e32aa500c9a3073d27f633a8c5e93f3006c07c49f18cf22e524f6c3b11e7527a607a89e586e60d824f0c5c701f127661f98ffc91fb082411f43cb91fa0f2a4cfc5d70b3d264e07a85a2929b0dcc2eb80f51ae123961f38efa8f83107c21182ed064101a60348a0082470ccc1b740afa0f21f02034c06919d902b61998b388157007407c40a983c62f02047cfef1fce1322046c2d105ae108a036c50309fa1b0a034ca0100d201b44fc408b8876123a036c82317be27c2035c7b90fe901a609189ed00d627a42e88069015602bc3728c89015601a4057812313da01ac4f485d10dca19a4046808b011e325434a89f50aee31fc6438879141202ac03480af024627b403589e90ba21b9434a88630152023c03684c31b26118c2768cdf13f9027e0c6841e80d7264c50a88e513ca01a409189ed015e02ac03589f10b861b943348d9e80d701ac50888e513ca264c50a83ed0762048c4f686b3013e253405685d5083e27640ee8b7f00de107428182d11d49264e47289e5190e01a409189ed015e02ac64a885f0dca0f9c19d85d516722762472ccc9015601a4057812313da239450685d30dca) (ReplayFast.packedGroup 6 0x1842935c3df247e104c1ef8b1b13a64854934c019002a499e6da903ea4cb1e4449e49d3803200544e9846ca4b30f7c306925924ba1032931cbab109549860cc90a4a4bf0664425525d90ce210a92cc3df0c1a496466f525b818a48e292cc301061e494c405925790ce1032704ce0914fd494e258850b08dd48f603a807707c11c6e38d90e3002e48f4185907924a50c2e385830aa4ab0f0452e5253a47a46bc1cc884b0e3633bc30690e3002e101c928c3e523a548f638d90e3002e0c1c5d6923d0e1608322dbc5b7091948be9178aeea47b41e404b923d003e006c8d78177247201d4920d23308d148f638d801f247a4904385924d0616005c0b981d30c2233bc27182b908ce1e0439e874f0fc90c2e185924f85660832926c4070812005a920d23d0e360f9421f83df19c218340e98017175a101c15986690e460834107885715ce477c57c51fba3f62baa91ec71b24821c2c91e8cef20f2005c0e9907921ba005a925d1ff10ad490e5368c0d143541e61879078a47b48f492581d32485492e30881672487005c5d683070419490638d92410962007c23683df247e01d400b830f0efe490c2065249960a49169228ae6a48f2c14922c79b15fd490e00d81770c22005c180830f10ce202c4218cdea483007c23380750a0e48f691e923f83a6072c308523d803605dc309523b94ea1e4453c5235a46a31148545239832e05da91bcc4514ed48d66228a7ea46712d42cf5231866a2f0a917ca5f178629da38dc71b245b026c04c840aa4571e2c580522982a2054c0ce80fca44f2a942b78ab6a44b1e2c5695223954a298c5c08a2ca4431e2c2b78ab4a43f29bc2b78a6ca3c7478c54f52158d4a18428e9c66924391c6e04d91d31ff60e7438d870b0ea21ce48fb471ba3a6007c38d875908d2141c58d860d0cd233847fd839910960f9490e51f199e21c243c88a61043a291a38dc71b1ff60e6442591d307ca47c490a86690a6a338490ec857241d48568e98ffb073a007c391860d09b613a423487430eba10fc90a521ba42e2b740148791140627140388a60a4332bd4571879116014856678809b04be08341079214a42f33c490ac70915b947c67fd816d0132007c3528b1b09b614ac23484b509721d7441091f1242721e437151f180f207bc2cf8ca3211a39ac117907c8e37474c04d8099242610443a786a50fa247c438d521387be2c6c8fc4c9f993e29a2908c09b23ed483e6d08b04a41b1c24572520b8e122b9a64fca4f193e2b9a904c32b240f221440552058eaa47da901cd8f15dd45161ba9144a4032c1455d867515b147968f28ab0a3ff2b4433a8ab2a3fb2bfc55b867515a9474e8e991f89b5336a451551fb8f122ba2678ccf115b947e604d8099082147de12f820ca3eb47d455e4f8d9f1a2bea8facadb00662aaa8f9c62d0b1147c6385809b003e1834307882309b60e7423391ef841a1d5c12f51ed8e3208328f5c69323d3337c8f3c8871085479633a8acea3c718b456751e186ba0d8c1b980faa3bf1bbc38451dd953e2a8c3c48aa49f032ac47c08ab6a3b728ac3c48a26a3a71a948ed881923a5476e8ec84db2265476630891d78732212a8e9d1d30e16475c7fd846308ca0e741cc816d103e1d9c106807904fa0b928ebd1d30e161a9404d881f23ae1d5c12f820d073a183a8ebc01f08ce141c30651d594ce414e8298a628e371c2c00f84670a0e142c308853f073a124438d820ca3a7474c1cc8ffaa3a7207c3b1876123a63fec22f839d02da01e411482e504fa08328e9c3df23a3338466fcd8f19bd473e57b878915c9435e53190d714c147365718afb0f362c028e5c3d500f147262858466a38f024c04a883b109e1fa43f184970f5e190442986690c1a138c2b488830dc5471604a8093057a254416e884b0f1640fa4bcc617002a00644bc91c396fe24b2612c01500322ce48e14979803200540d3819b0c2e01cc0bf8075006a23e44779071074a0f9415e91c522fa20844cd91c70c9a265c6328c550ade20fc60783c30a02229c60a88bf12f200242138c2501bd471e27690f2a38b01cc0d3819b074a0af403a907107ca006442a88570f5e19a43bf84ed109e01d40b6860f082241c28e1c943104645aa8e0c411074146fe802893ca37b01e48ddc4e30efd46e683d90e0a36f0c2c20851b58392031c08e43f995de188c561438587f20e128bec01722f946ce22687930ae72d2459885910ae616228d8c3d1150146be7fd8cef0c2546b661787e90752221c60c834f1876032c0908f830baa28ca8d5c80b100a0bf416c875106553d267a4877ea35331942c48571155942fe11590bea34f0abc3c24bfd8aca2ff28d2c23923471cfc38751a18b8e42228cfc5c7233603d42cf850f1a1a3eb48cec23506c93ce60f081e31e71466e07a8f689bfb05646fe519990ea45328cbd0931569465653c878b14f5464e0b98ceca32323340af518f8f1e10ca8c6c45d0e19462e0f183c10f361f0207cc5a11a7203e28c4c6cb0d8e166a8c3cf81156146163c48ab09a5f2aa46978a9ea2572adc8958ab0a01324f48048950a3070f0420f518195ce1e6c582517ba2f62bfa8bfc6cb0d92202a8bec015003225c2765c1dd1d9545ee57c91798f122b9a8bbc56322eb3eb4426517391c2229a8b8c79115b945be27590f6a2db412c4a8516b8032005400b899aa2d3))) (q (q (ReplayFast.packedGroup 6 0x405238dc413200e401496a871aa5e30b741b1471b90421c6c38584130a1e301439e87570e9e4bbc97852f398ca265a978c61707ca10fc9728a6d14762a9478d8a54a5df21848e990ef0ccd401600e84eb20094bb634986c70d8a33cc00c52eb8c8e01e2972cc6515654b1e9729194a00f4b1c80352e9a59a2092973caa90ade2aea966c69123a6199a95ac0932569401e20992cd200d4b9665c9052a5c331ec57751d3834a069c1b15007881a474c8038819103e104c889864b0b321c6c23186410e16185c9708766a5c729bc0848a1aa5c34b241f2840b060e0c0417283a907ba0d841b992caa00f104c8e992c90c824b848039258a5c34b24205830f0602218440551d38e361c2c2098c051f5e12e439e91d308194b7e622927994da487c2c45243841a024a8e9c50f24f22cb4322865123a64b241f281ef0816026c183830119de0b9430a83a91f5a055c8528a5f029a0ccc1c79242a28f16245528a9d1476451c50f51d3a592496c8e98614a4f3143c41092790c8e01e430b92c915de102c183830118f60b9293cc50f0c2e10fc33381a5034e2bbc41f83631566319452f83b714d9476629e80188e371c6c20992790c0a47640e9840aa4f349e420652dd94fe2b6455d8beb160936061578d81002d4b066228af114de2e64539527988261c6c93c92c108aa4b562cc92d4a5b7005c96952d5a22621ac96a52d9a5b22f1653f8ad9178a299a96ccb7f14e6286c52892d78782339a96ace9121e641e4304840b215e4b42969d03f002a46fa968c0c901214a9e5bf8a74a4f3143c93c4cf3861e33ca93ccf4b254e11a2749ce9315b11c6e38d840ca4ef170485286148e37104c38d864b0c8249dc35292590d4a21bc43381d324f24b3e81f8db58032005c00a8db4a4ef104c93b92cd803a10e48025277a592104c287846924ee102a965c83f15b2339c51852c98132072c6778614a4ef104c38d84b10c960c3c180886124ed1c6e20983df1806007438d8615258f21b420652c598ca2a7a961d1fb15b94b0660183df254f0074802c71b0c29274e5548c6515751c6e0cd81cb02ed104e1f2871b13a6104c802870b20f24a9c22e90e3257e4b049558095256d4b0695f90791676436c307809505620e643c082e50ff61c5c3f252bf90da436c95ec2b110d61e0295dc5070f094a9e4e9900520f2104c38d83e5254e4aec0e992ab257a115c95852bda576074c4e99079254e1c6c1f2929b0efe14f400c92b6a577274c802907908261c6c84f8b3b0c1a437404a929b0e7a33b2953c86d082610244e990790e36427c59d8095247d43c683d8362a00b4aec87890e30826401495392ab13a61c6c1f292bd08aa4ac295ecf4b0c260e743c252bba1c6401495386a5247f207c67650058826274c38d909f1676436c49e82b1200a1e044b883e51949401638d89d308262cec84f8093012a438c3078399109640fc86d82b1213e1e043e29004a1e3104c4e9871b07ca0f7c91f8b5b0c1a43c43bf886f0a7a006495852b98eb21d1c3f250f1861e2c440494413a1c6274c83c90f108254ade00a92b0a1e3438c4e9871b10da41e43078d8302ee01cc878878110d6104a95ac0150032265c3508695133600cc7e44d839b060052940d29b2502119a94cd09f132e02548b5856f087e1834307929b02ee12d425881950dca4a62959c60d0c1e3d2c92d9232a54f41e44e9529790ae4a3e5408a69066a0d3a940c07721ed4766187877e93a71c6c4e9870b251e4a0494b92a71086212c1e983d500f2141c8ec886708214a9e38d89d325020f94953845d235e4a940ba886d256325c4957c66910ad45b600c916d207d4a9e38d89d30e164a0494b92a6a55b215c4b852a7a54e4a3c208529781360c1c1808cef16b6184c049839902da116c94b52ab802a14d45ad52a9a3ea2c12953d28f087e101c95286a50d2a1a8400c8015207e45ac7e48033132d4a9659d92410c194a8e53b8335076e3e2a910d221244d348e41f862d1a454a8652f929f9ef229da94ed289160904de09b82929d9b3b34534529b8a0e10e42335299a3e63f22940d28108194a5e1728078a52b29fc5828f7914cd2f1675a8a3092a72f144a9528190da4a02949d16d13194a4690f8a6f18ba286a947c09919de48fa4d2caf114be32044af89a513c601c453f4c81866a3202946d0531ef24652945cc4515014a2657c92878f162bfa942c3ab18192d7e5af895ea503183c30681cb23a7401c67749d393a61c6c8d78175248218341cc884b21c60f9494091d2a50722144058760a503101c58d92578032499a920ccef087202524e9c9d321c649048d7884324b60fec25a8f4b24ae1832858d0b114a149fe308925b0b3d49f62cf927ba4b646ba8b8d17115d149a621b848ca48349042064831a4b2202c4188884a4831c6c8d781cb24821a9443788670d2a49649349279860249de4058cdea4d70dcc1af52598962142c2b3524193a646bc0e5925b0c1a141c21c924093a7274c1ef926b23b2210c4339259247e104264fcae715f21bbc64f5275802a0082939d1bf131949ae38d925924d549c6195880aa4d749ac1f291d307be1832937cdb5131949ae1ef923f163649a292cc9d307be0f9420386130c1a0e6442591d293a70f7c91f871b24b249ac4e98412a4db311492eca7914ea1e2453d49d387be48fc58d89d324ba) (ReplayFast.packedGroup 6 0x476413484130a1e11bc3ac87470ff6219466f4c258d2614fa432c3d319a91fee5969202861709a438d84130a1e1b5418587fb0e161cec76b911310324ba23fdc30b0826143c13486d50e363e1423684690c96444c258874725d2101c2048d751b010c2e13492c91032104438d82690826143c3fd870b1dae20642cc864106164c5a3fdc4130a1e09a436a932308d91b563a6875908d109a638d84130a1e09a421c843723b24b24807870b08ae1b54596864507a6211498f80190ff615b4443931910ca14fa3fdc2690e364764964900f0e16104c36a8b2d07a64c7c62884108dab09a4807845d0e161c6c8ec92c9086e10e4209850f087e1fec612864700f21b54976864700f24c6c208931f860e0c04172531b8c2e0f941cc86150cd2215c9815223a4462ada976c6910c2a0e741cc82e50602104236ac647003a0f942039319003218541ce839905ca207c197886110d6478429f8a5f0da21b545774c2587ca199c0b686150cd24c6442b929c8ff7403c385871b04d2476496484370872104c2878c250c8e01e49768615073a0e6417288010ff5309680784130a1e1c6c1348439086e4764964845d2636101c61280190a5e157430a819b0ccd403e38d826923b2104c807931f2647192c66f51d988721e1483c8b11073a18540e991d8a63f104c929900f04d210dc21c871b25924c7c59683d326464c9e59683d3264b191497e5323880e0064352853f10ca2112990d1dd18ca3e0298fd00f19bd4c6620386a50031403e13484390e36104c807911324a2104c807864b087e185c38d8269087210dc320911308aa4b2498c931aa63b291c5478e8114554c6e442930b08214c663918407184a0064400852f103e18543b28cf1073a0e64172820f046a48369068709242f303c52e500f84d210e438d8413201e2cb490b925185621e1290bd00f0e36104c596850f08de1d0c9298269086e10e421f92c907a630943918411060e0c04172820f242d403e209850f08de1d0c38d8269087210dc9298c25096a10fc391900f21161854323839d00f22c9c92853039556319455e47fba2a20b9467987fb25ab14fc00c525187320e744128cf125aa2b7418082e5041e1c22807c71b04d210e421b9253184a074c928907916221f1c00c4c25880e102400c86a50fa214fa134c71b0826143c1f28faf04d219042cc864b2226309498192d32632118c39f92e92636403c185c71b0826143c04d830b012605d406485bd18d14c6e925929ca633104c1348c250a1e4c0c969871b08d21d2c3259113262b4ba466f52d38ea21d742344d819b024b4a981d303184a104c13491130c821c6c287931508c61d9c4119313262e1044964c1d325914c5e04d809706161abc6348092a62b104c38d82692226192c981876319be4c4e15887170f013a5674a8ab0a6232bbc42a8857173e20fc52f83c915d24c3c33d8ad0a61f1e5c986c7bd08654c0e20982690c964c0c39c84630c8230947d7888526162094807d2d5201e1042985c09b24b233ca984c70912794c1e08b85c0a607104c28784690e8612c47c28c2504d2192c3208faf110a33cc41292d58822073c0e985c0984b104c134864b0b321c6c287861725aa1c2c8788c250e7e4bfe5778c0f14bd309613492d508c6309440f8766984b1c6c2098faf04d2102496a846300ae190432681ef0b32143c38590f106fa05543258c2522254b5e55d8a67015a28c2612c71b080e1ce412f870b0826185c1f292cb075230944369259100214ac98282e4984b102420383e510c221ac8d5820d074a05d404a8947066630944a252d5882609a4320871b0c9a10240f784072226192c2cc8faf0a1e0f9421f8f8508d212e4258882125aa0b8c16d92ff26064c1c1448cdf02aa35d480a8fc91daa4b5c81f5307903e1d8a981c2db05c608d498152ff8eba4bfc981c35f074a0e048da8d1ca5ab43c496a4d758d4a1f6c6ba52ff8e461d0c3ae8aef220a0ac43e2878309d233b296ac409080e0f9497f8cdf05621e043ed8fc91ec63b5481f83c1029a4b5297fc7230e861d74577910525ef0ac495ec7c50f0144168f88adc84d3104c7d7871b0a1e300c602870b095212c439e87570e9e09a4882864700f24af4974d07905621e043c284e90fc94af63228617257a191483d907d25d20d8c44192f70701441688292ff20f2401c98184e90f0a4c161ce8614a60741e441285c1039e3d8a980c979207d4bfe9778b2d07a64bf64438844a5df185c95ecaef228f303c82951058a1e474c3339069910e003a437d069165909a62098c03180a1d3c3ab873d096212e43858faf0e36143c21f882104d221bc32392bd00f121be203832f10de4414977837d228d4416596910505620b928a3c409080e185c1f2866702da068430a908d09d2493400a916b132e15bc8a342698a1e09a434a864507ca4bf443086eb03ae2bbc8c19052a5fb41ec83e83630702218497bc13d0dd509a6204850f25ee09a459683d310c22112134c37d0cce09a40d0908c84d309a457752f78a1e474c3338861001d401e302877f0a7a1f927d7c5931f5d1c6e38d840ca00b312c537471ba00e104c38d886f8c0a21bc3bf471ba00e104c802871b0c8230147d784b120f24bda97dcb7f24f14be683c840aa5ef102c0e288610dd54b661f2840b215e4b640e292f5829a0a440a752d599ce)) (q (ReplayFast.packedGroup 6 0x221c1ed88631e2d4e8e0618040a71f4ca41ef938f0c194dd69a481c9265235dc9ba92b3273f208c40f86aea6930724994931b273e1a54349869119de184c9a99349274620929a4d3490d96210a9d1c46d08d601d403b84b509721d2c0bb90a50036210c42586cf07b605349d0c38113754e7e0e49329263620c49ce91e69a4b349454f539d90be210a646c62d15a12fe60bb82b50a7a18420e4c1c926162fe434b933b0c1e12d42588fd497f320c40e48985191a19a45fc5357a72a138c851878105564d5a9cac77f06121e129b9c7d921461e0415593570b3d32360e4930b0c1a4acc1ef4985a6161a5499d860d0c1e12d425883df0dca070495941c990620724334898517f32f6c924498590624dcc4c290fb0ec212d40e484a9096235d49c7845f0d4e2fe49ca8617222618149cb8c8d207d4e5e3ee8dc6a72b20c49b9898521f61d8425a84a9096235d40e486a7271e117c5fc859f01964e549cb8078a7370944106539784d24b6c3ee832305560c4413b82e5216a0ea49cb93990f360d3c5335399869e29729cbc34f14c54e560769379a6f24e4e3ee9391a146024a5fcd3910c2e16645fc9112a723167c07780f700f24de43ee8e9101254e3e601846d07be01d403b86131b46006c87b538d95762aa45338b8114614e2e114820ca71329fc58c8b04a70f07bc68e5385812e1f949a2537b8c1a13a42cf92b32696429e04b87e4839320c49b9898521f6422c0e486170b32444c9bd8bf9846a0d8c1b083a906e620fc53f8ad917f228c2646d385191a429a9c2ca7b1972298a9c1c7dd27030aac3c0537fa65a4df60b88090a6f72bbc6b88a75191a2b829bcd03f237f005c8df41c9a6e6183c306898521f620c43b084b52116117c25c859f25664d2c3f080c5038207243be80910452083413f815326ef254c57790a91ae227ec72e8ae0a1f71d2c6bb93751e9611a499d877f21f601d43ec81cd265926169b988310ec64dd49bb85992226207c3b192350e2e1e0416e8984a6ef4dcc41887690ec612d49ba882308be4ddc40f92350b3e03bc07b87171b2e3a4403c5377a6e620c43b48763096a4dd422f859f0e2e4d2a9bacd77180611b41ef80770f0a39f415a90f6a6e720c466f5371846a0d729b7c8830dd207040f6536d86be0a241b14b1396262b3a9b0c53719dd49f634b8693002d20c693e883126524d84969875d00ea141c99d86131cfa368c88e877ea6d72a049b4c33b07254d8693e9351096a20c4994884310961fdc9ae845f07f63eb40d1935b9e2e0f6a960c3f32581469e1db8392a1470ad43c04831a14649f4418850f18061664889930b08d24b4c258874326b6025c9b091a70c121df491b9367012203244dd811107014d9e11791f6a34f469c04881710c2a4d960e880c8a6c322149aa535b910a4d543e4911d0f8e005c4b8898d125a26549ad83b107da41829aaccbf101520c6851927d26aa4b4c3ae807500ee141c235933b0c264d4c73e8da3003644743c182bb0b3e026c193917f10614d160b38171268a01e29aad0a324fa4d443a184a9096a4d5473e83df0b3e4d849b1c6a310494d863078197214a4d7e2e08824a6ab49f49a8874326aa1f243e38ceca6ab49f49a890a3096a4d7422f859f25664d4c33484e926a94d761ef877ea6b71f248be8d9f21e94d563c09355056a4d5c1559359a69e40fa9abc079057603b4049535581ee03bc03c8e9112e2367c49653538c1a4d1c30953519e961d949a6c7c30efd428e93e90a3103e1f1457789c324fa143c7c28469096235d4134881f0f8a300c8898e9125a616644388c9d0f02182415582db05ba0d8c9a78091019204049a6534f802a3bcc87a8ed5138e24f29a6d0b5187629da851d0a30eba12c425a927d0f8a1dfc3c084e307be167c9a5885f10160bf4860534b8c1e4acc3f080c5268b3a44048532ba4b60d8a85ac33321694c6655a8ad3266a2e6293ed32b26524c6c9a284b5269211b403b83df0c2601d46d1801b05821d0c93e875d04d2097441281cd0d3e4cb442187f726314d268d783fb268f073492d5345a6564ca498d866924fa3d2c309884b02ae0ea45ed8a81067636e2995d27d24764caa9a1c79115dd48ee9078669243a4cdc1fe923aa68316a440b533f896a12c4371532ba6564c2c98dc60d26360f7a99ec3ed14e94cae845933b0e864cac577533b9e9611a4287860ca67347fc5ed533787da29fa99ac3ed14f14cce1c0835ea6630874533527da4fa3134994c64b180549f685184b509624ca4410927ca65f1a9435392cea65b00540bb53298d2a21e4371930b8c82300a93ec81f265a1a9c577930b265249f2985caef087e4c2a996caef21164cae98d93298c2e104a98dc60d2566026467753198ffe0c42985d30b0f224c5e54f8ab123c63192985cd0523b32a8c6438ad2a147207c7a5846908d61d9403a850b0a1e43ec58d90410c1a05dc00a87d3064e403e42f880a8ff72bbc3fd8cd587ce29da3fdc30b246248ea38dc21d23bd104e953883f0f223412185d0a314b509a6209850f0e3609a4185843923b24b243fd870b0e9a1cec40c8cd5201e1042976caeb0f622ba2807c617263e0ea41e98d81907e2bba66ac3e5165a01e40b68615255e4a723fdc71b0616476420987fb0c96337c38d82690616104c3fd864123b24b2440c841110524c2a3fdc71b0616) (ReplayFast.packedGroup 6 0x4e1435793730b7200542cf939501da4d5c03c877d06060b929c2cdb90c1e4dcc00a816b27754dce9e193b8a6df4eac2b493b324854cfe03c80f322b1490e441936f0baa1b8a6dcc09927624edc9c29372805f13a40174d7f8392118c04e843f267e36e492184e91afd490e04e81c908c210fc2318757267e36e49db849f0e1648dc1ae8363070203c4073807925320aac92153c3856a490a99fc09d11064cfa9e0cbdb14263aba016c4e900594efe539867514dd4ef69c2925aa77701e4155832305c94ed65ed917ca6df220c30786e9032a4dba9d3c85315e149861da8ea4990f1a442e1926097f34a6c23392810efe1e149ca807500362fe404c87e4893f02740e4870b087e1c8c91e83dd093e1cf439f8467190e208c38b878105ba01e40cc93738c1e19a47fdc0a125ba3abe5ed898f1502397457f4c878e2e1e0416e807901ee0d844edd1590701127e91e809d03921c2c37d843f0e46321c3b38467276a0f7491e83a90ed620949db8ffb01de27942cf85b90c1e360c0cc82e707c20b1416e87810f5e254c9c480a126e620fc28186331156224449a87a9093e2f6c72e8a80893f276c05086b520c23abc0df849f162a27c454b4ffb97563fec9d353b587ba48f49d593b127694ee60499298a76b4e9c41280ef20c9321e91e809d11060724385843f096a12a42318aef276a36e49db92610d3e19a41d493a70b7a00549ca860b0192068c1f08c8705ba172a643d34b10a6321c56d52618c1e49842e053b781324e14351860ea76b027499fd33f27671a4441253b1a7561a5c9c2860ea75713a4349860ca74f490c15a82dd274d490e3c08e4b24861f926dcd2a924960fb453f8a7314da105c537409d813a210c42593ab275e217c30685071f5a207c85a8157075236e29d7c60f0c261a9467753ab813a210c42f93aaa75b0e4c1c681b702c14eae04e884b1086183c30681990a0e01e416e937590ba1e0245bc8b7057d4da6559922f98ba28a2910d36914e5410654e8aaf14b62e0451242bf87260e3c17982a684fb059c03c409d813a1a9c0e48137057e207c3b5809701321c2c37d843f0e464104307850702ce07040b8934500f202443be82c510ba08348fb827f04fa1d5c17284670ad20ea41ee86e906c203d4577937312a629dc0508f55107e140c03389371cba1ea25e1ca5714aa00cc52d42bf8d4e0264677860c826f1a9c04c90410c1e141c67787c5268902760e4870b04d22f0c232809d0d2a183c3068137057e2c749ba8c7d802a05ac5e5d38300f10afe34a860d026e496c0ab881f24420d8c1d48aef057e1e2c53c833b1b750afe53d833b07ce2f2a09bc69510f24d243e28870813b07245e184630e1609a415f922f103e208465b8767163a22249ba80150fba4e0c9ab878110e238bc2cf809d0c16179c63e813701914dd69c99299802e43d481f802111de23e472e529796ba256a917cbc3057e2c7492c81c90e161f143c0922f0c1e217c8d5522f8f8a1e0485193a927562ed215fc1c91786118c38591af02ae496c2cf82bf103e20843b385e713ca0f741b19221a16a48bc57783e723290afe0e48bc308c61d4402b91af24b6167c3858269057e1a8435285e724b2217c43491b5101648845da8325265948860cc819506c620c61be814a857f1d4439c91af02ae1c2c3068cef2692026c12f82bf176a05dc00d82c322a20ea441888151b7336e453b4831906229da5e1cbc30d2a0724385843f1042207c306860f0a0e4a6c92d84b5097212c43ab874f0dca06540f6807902ee429408f8151058a02c494c8aef06fa0d141b183a9269620fc31a86372442163401380df118222640528dc113c547ce00b8fc9207e47cc4cb4bc3839210fc410881f17862c7494b9374a5332c7495a84610c1e4a6442e90a30f024ea403c93aba7064cb29d4c07302d64e9e04982baa74b37d44fb537595de4d2c9b9862d25f54dce56a8a7313ee25cc72e534b93d6259c5528e5d14d94bd6557862d15314a6658e882104d221c43ee8015002e4a6481f4cb7996e183295ad29b25024e5400b52978e9e1f148519280a5231a9495a898c978709a40e48bc325210afe677809b00e605ac15f820d24814a4640f8889269220843859291252e12d425c875725ea2bba9a4ccef26c21a9443852f58c1a184c9a9866902ae46d41b1837d02a20c2a94bd29b08ce178457787670c1a184c9a980750cd23fdc0ab90a506c64bd4185529187522bbc6918ad0978720840e4870b0e9e1ce43a8929b08ce178402b860d0c264d4c03a866902ae429491e81ef06c60534577830ba16a4a4418583e717853f568b98220936716340c8858890630cec4184985863e290a418c81707261dd46dd41c983924ca441889851cfa3d2c25a84b1108626cc44386971faa183a4d9c1c92652261473e83df1e9612d41fd8843013233bc27186a710ba4d2a4c2c1c926524d249ba8985274a212c42192b307521b2c3348f8301964d4c2718fad13664a5c94790fb87fa29da4d9c1c926524e94425934926ea4acc42186cb1f064d4c2718fad0d260ea487d9373002a005c87a8ed51de626cc49e53a5a6ea26140e4932908da11ac1ef8075096a12e4306861326a64294334869110861b3c0a68bdb271f2af45558c6b14654dd69a481c9265220c49ba8761096a4e3c425845f07f6210c9598fad0346))))) (q (q (q (ReplayFast.packedGroup 6 0x4c342e98f83253e4c2c9e6875927ad4f3604e930d0ba63e0c94f930b279a4f5e7a59352a79b4f2c04e875f279a4f5c9e5929f013a4924986845f0ba64c2c5fb937aa79b027498685d31f0603dc94f930b211212c44148fcaa61b4c3404e929f08d61d1c3af875907be300c9e58cb127ad4c3604e929f08d61d7c3ac846d18060f7c03b923d261a4f3294fc09d253e4f6c4148c2ea7b74a7c04e8753180a4f3e4148842a77b4bb458c529f813a1c2c9e593cf277a16649ec874d0c821d5439d8a5f253e4a2a9ecc82f06c14ef69de809d0eaa1cec3a693cb093d4f5e5778af1232a4f567bc8a5ea7a74d4c8d78cef27a3026492d53bda79e027439d874d27964ef46588e7d27a132c69ca802f19614ef604e93cb0e161d3439d8753279e11949de8cef01324f468d7925b105a167a9dec4e90ad220b440e8829105e167c844835d01ee4ef41f08fcb0c1e0b746cc8780a79f027438593cb279e3b5a8a5c56f22954f3e3a9929b180a1c2c3aa873b0e9a48f424f93cda6a60d8a9e5c81901394dce56e8a451b9a297a9b5cf2515d53a4e7498ad4a61b08fc104878519bd4a560e48aa0a46f4bd455d4c8d95fa18b456a41c9991a2bba061c36306ba0ddc07d409d83920274061864b180a1cf43ab874f252a191491b864520d14a560e4809d0186192c602873d087e20843258617134b2acc09acc651541030e09a81c90186027439e8c050e161ce439f8617252a190439f861710464b7463d9124826b207c061c9a5013a072438580c30e9e1d44602859902694bee53e8b7f160104d63208617026a4b3662292a314fd04d630b92e106c5030e4d2809d0c2e072438580c3180a166488981351f5f4a8c577413582920d8c16e931d0f0231ec3d793888187185c385843f08c61d5c4f184b109523ebc287861711064a5496681350b820694061866701f604c43755295a5464a5209ac4b109523ebc28792cd0b82474c1b08667070204d437549e3a5f6274a4d2c09d039226944f185990c2e1c2c5778c7b25694b9657792b586c64a8e41f927987620f0452850658a962bba61ec83f14fe2aec5188bf9867630f24f1c50f0e1610fc33388210c2e49e44e98cb923a62f0a4d2c09d0392190460288210e9e190430b843f13a64b949a5454b907e34143c5848f96fe29ea09fc091253102760e489e30e7e1ce404e848f027e212c2a583a917f21cfc39c83a9253641949518a7914f61ec44d252a3a0ca2f6c33486112543055c207506595022bfc79d8a4e93c702740e4813f1086212c4f1906508ca3eb444391ad8ea248da832c54b253630fc57849e3813a123c09f884310fe4dca247c48f03921cfc39c809d027e210c425854b110e212c1d489e317f311947d68c8717f1344e3d78b18990f4edc6438bdd146d321e7bc8d1314692fe65408aff14d20cd48d649e39aee4a6c95a877f0f0a1a5c3d7829f0c22055c9b589a5963228dc5ee8a7a891f072404e813f1096152c4d2875117f2210c4258887005e123c6438824934b210c425854b0ece21fc64e85071f5a48da2a5c73d0eae11843a78fad093f4a84578413f813a0724391849f13c604fc3a787390ea2269421f92a320ca2bc491b91a114ee2bbc5748a8d148a2b4451483fd06763d541dc8e81163241545cf854b26194a8e578933915e24f2c9e28a7715de2ba452f83fd25454f2e5788a77156628a49e4c1091ba530fe61f8bda934b072409f8739013a1d3c94d93c915e229dc5fb83fd0c22055c4d253c9813a072409f874f0e722bc44f1846725361c2c91e8eaea78f0fb453553c58baa42229e0c18d08454eee5778ab3154200cc568528d95ee2ad45698033154547668ec8af6a4f743ec42b413f93c6127c04e81c927764a3409f5065a4f64192946d28d0e7e052498ed2ed17c94a364118766a4ff348c3c58ad4a4871a443064eaf97b619a499586109aff032c1b1413fa7761c2c391813f0e7e4dca09fc13f08ca35fc0a48bf7029210fc92185410ad214ac93f85d526390526509898f15022bfc72e8b04827f10fc233850b1d5e4a744418bf7027e4a3494a413f8dc61ba42f2813f02920d829ddc73d26e5439687286e6a7734bb4429526192a649829dbca7b1ef2298a9d8ca791ef2298298ed31d27621ec442a878b266d4ec65488a491d0228b29d3ca7f14e618b453649e3893e278a9b9caf126af4bb4802cb1914ed35fe7fd91fd1afe4a727fdcbdb25393ac67588aaa9d5f4a747fd91fd1aff4c643d88db893c702646778e7c893f35fc0e489e3005e027424f870b26ae49648024d7f8392278c0178465013a127c3858d7f24b21d4439c809704be35fc73e88851d5e1ebc3be93730c1e4e1633493a6a6e705c41068090a00b40149b7c8851d5d4d5e01790050f02428c9b793730c1e4e142cf935721ea0fb495b53858d961b247575373a7522ed4155932ca6df00bc851878122fa25c49ab82fd0556167c8bf8bb5250305ac30750058f5e1f2487a8b1922f93abe8d587809b732c648028a729aff1a5c307934503821fdc3fc86e893c7072424f874f25364a043bf87850f8e39f415a449f813a0724385849f1afe1cf439f8d771b7211942b49125252a278c92186692781278e62289e314e629445408eaf07820fcc8304db9a53639f495a4d7f813a127c0e4870b087e1c8c6bf876717f211940178db926de) (q (ReplayFast.packedGroup 6 0x11a48d78b5b00ee091438d840510960e6c8f64405928a0274804874326763d2c73e872318061d145ad881f0e3611a403b824518d61a4c289866909e610fc907921d23d2298450189c512fe2bdc8e3840508060f241e38b2aa3d3214c05091eb080a47a28f5d1df0f2240aa8f4c7bd12ee26f452e8acf114a2b928e3cadf14c2426c523471b887e1c6a804c945013a09a48e391af02e605d440f900923d61d2c99d91e904a61a4c00b8c6b05660a1c9f551eba35e05b43b4845f00f24746156839f07a6337a8e3c945013a300c236846b07be01dc3a58b5b1cfa1834122881f201247ac635d24f04ae005a4a2c09d0e161ce44a291af08ca05cc0ba816d00f2207c38c8c6b1a630ab41064c6b812a4a9433491c6928b1cf439f8057013a1ce43858c03087e119c94d807516b6184c73e860d01fa19a440f88230e3234c4421884b23ce1b2c367839b06fa05541068945132e31ac4cd4d319046047433491c70d2634c41be9156a38f1c6492793d90042317c4a8471b928e24f4498871b12a1471613b8310a0574cc45264d9799c249ca698d38d1a622a8c5308ab5170228aa698c78b244532366468aa499b32a840e48588987f0ae41d34c03813a09a46018c3f0a1e16648898ca3a0f634c48784c3f987e20b461f881b1806167c077902b013a30fc6518bb704d2336499d8819103a365c61f809d18062edc65182690b3e33647a58ce127c1336607780f719463362815cc03187e174c7c180ef01ee09a49e2809d19462edc66c8f4b08d2142c815927311023f2a815cbb719c23f2c4408cde99b3117c3ac91c499471c2c232882f20f930fe04e8bb7180610fc61f84b50b2e328c7a5846926762d6c03b850b19b240ac8e3926f1cfa2edc9f8881f0bce1c5c357809b23a208ac4f251d1a4121da28e3ce7d1aee207c9f886aea0571c8c3b291d119e240ac107822b261140ae3b2866906c2279414685e70d424a0c815920e9b6b1ebc429897099b3300c61f84b5013a165c651933b0cd23d2c73e8b5b176e1a4c6da869519b21d149a8920f0d2a19a49864cd98ed24fe449e802112e21e244298cd912a136d6601809d187e12d42cb8ca30b863d2c9e5882499471c2c23290f0987f300c2cf80f7187e09a404e8bb7238e328c0778db5267619a47a58e7d265202549cf532999c2207c9f6530d87e648726dac45f20f601e41cf83a1055a0ac41548173131a02546da4ca38e16119439f8ca320f9471e601859f01de250c04e8c0304d22edc844859f01ee03bc98693290a0e1834334845f00aa1d9473e91c727ee338458d93ed97b6483a994d07b00f20e7c15682b124dd4c363858465176a41ec98651c7a652119483d8079073e0ac41569292987f300c2cf80ef01ee032c844809d176e09a461f93f3238e1d0c3a28f4b08d24cec73e92430a164fb44a489451262266c9fac10921314fb634993ed0ffe3f2a8e3c269013a300c5db93f30b3e30fc07793f51e961da499d8e7d0d2a1a4c9fc8949127a26340108971238e1e243bf8950a7f308ac129924ea7eb167c61f80ef01ee117c83d8079073e0ac41569008a7e7167c61f80ef21124fcc9fa8f4b0eca015499d8e7d0d26250c9fbc22b002e0acc1288327073e0d5c14953f58b3e03bc07b845f20f601e4986d30d073d4fce61f80ef01ee4ca63b0845f238b41ec03c839f055a49ca61fc0ef01ee119483d8079073e0e8415882ad02e6471401087391285300e04e8269187e143c6018c0520f61cf41d0817526514fc62dc860ca7df0d8c0a2835ca7c7026c12f523584a2493a6bac62d154530fe61f846b013a09a491a8b5b176e4f8c3a18d74a7db005c12b82b327d71c5c18853e9802e493c6d682ff10154f9e3f39208a7cb1c2498bd31715c94f8e61f809d176e09a491a8b5b23a24f8656e93df95de4f763c88ae8a3a333844a14d75a3a249ca61fc09d04d248d461f874d0e762d6c5db881924fe4c7494e4c3f8e1602741349235176e35d473f93dd246a207c61f929ca7bb1c5c3bf524fa49e005a9ecc971249e45f2948c7af10a645f26bac70b013a09a491a8b5b176e10fc6ba874f0ea2119c03a80770a164a449ef93d92776183434f93dd0fce36b404953dd910a46ac904880b27ba024a9eccb5b237a33843d793d912e14f7e04e8269246a2edc6ba929124862092948c1370e9e119c285870b013a2d6c21f860d10d21a9442f9291101646ac00b93dd85fe0832909c69524254f6e3e291bc9aeb02745db8269246a2d6c6ba927f253a4bb49ecc8ff0c194f5e3c5928ca4ff338404a91f38efe4e543f24d75813a09a491a8b5b176e4ca43b3870b08ce01d48f083a90a1610fc410849127ae35d4946927f15dd35d66ba939519c2265c4cd80910ade47ca9ebc269246a4f2e34a860ca6531c2c230907b21e20e7c1d087e1261b0ab44a152358a0e0f7c83d870b073e0e8487881750fc20ac41569240813b48d494f9329279e027291ac09d10360274986929f246a1d6436a8f4b27951ab604d86aca79b4ce49075235813a4c3494f92351e9611a49e5c50f105a4dee9a9859ea46b02743af93cb279a4a7c91a809d261a4dec2cc9113105e4f64171835ea6f712d4986859f27a64c3422f809d096a167c07b807901de4f3494f93cb26f620746cb8d991d214f3604e930d253e4c2c2e98f83279a1d1c9eb53cd813a) (ReplayFast.packedGroup 6 0x3f473e86930d2200643b0876904aa2edc42186cb0d9e1c5c188828f1771327e09b84390c2605b40aa900f176e00bc21f872323a21d145fb8c9ea25f295410e8a3a88b3212c22c912ea3a304dc21c861302da05548078bb7005e109421f87231b6a13cc22c91d107523c74678866917b6284c4c789d515f22aac5738a6915b6482c7f88795042e0ccc7c7c8a71f1e0d3a8e8c84b02a936d609b84390c2605b46da8154a01f116c6da4155826e10e4017861302da39f40aa86a50d421a5400c925923a2337c09b84390c2605b401781550d421a5473e86a50032496440f900ea3b747ac5588a271a9a2972807d1d1087e403c57793dd262d403e8e887d308aa11643b280790646403a8e8c43f08ba116c03c911f103e33669468cd915de1e2c913511f8fa647420aac137087200bc0aa904b97ee4a722decaa5191a319455b4155826e10e40178e7d0c2605542de8739212d16f60b682690b7a0e6c82590978cd24fb2825c7ff0fee007c21f845d0ea24824820c01904ba0c422dec5bd27c1402652f83c115dd31ae52e90b714cd251615491c505c916f621f870b08ba116c904807900320aa48a842458f22478a0aac1370872184c73e81550cd204dc21c802f27d905560b68669003a10fc385845708ba1ce43a8845b00ae01e4904801905520c9417283a920f603f49d992590d5e3fdc40585b90b7a05343d7885325a100be73e802f272a006209bc137013a055412289450c1a183c95291ed0a0e33bc1cd881b07a60b8c36a809b240a337a4a2c137279e04dc40c813702aa251466f86690e7641024a2c155013a300c09b82451ce6184c0b68d850da909160aa8137013a300c134884b048a4a9488f91ec848b39cc5ad8e7d048a1a944a29097002d25164a8898d20961d3493242458cd2091438dc81b2081091621f87230e9a1d6c3a0910482ab04dc04e824502aa2cec306860f21b605cc1cd82e31032141c36a84e9013a1c6c63593c28e37141c36a84e901261c6c3c04155826e4f3c134809d252205541228269013a4a444a29331128a09a404e8c030c160f7c7a584b50b3e359e0d18fda928b09a404e813718061d4c804929b0c160e9c158882d1fb6068c5c14155848a04dc04e874d0eb23d2c309839b0f061f140aa4245813a09a442582451ace436a38dc7e525721cec7a54245826e20641228269013a34ac38d91db26611c6e1228269013a04dc39d91db19610916134809d1a5604dc40c8155826e1d3404e87591e962d6c04a8093267639f44a24137826e091404e826902aa4ca438d533196b649ca948cce10c1630fa38dc137013a09a4695871aa4474f6c94891bc8e3709140aa8137013a09a4911871aa65340242839313a012182c61f83a705620adc03c81a312864d949555223976a250a38dc66923b61c6a908d1f323b7182c1d050098c260e6c3c24bb58d4e05d446c92aa82ab04dc04e90db0562183c0b9860d09d20914134839f16760b8c4a18dab1b5a005a09bcbb50fd2091409b900902aa0274134843f0e46476c3348e730c2639f4908922304c61d74969846b09e6212c71383a907363c743fb87ff261a005c2898af119e2215c0508add0e120b5442982fb13822b441fb88af086623d40f087c0a61b09441885223848a05546018723087e33c456e8a5f0e1208745225211848a05549f051db976a091404e900902aa300c134933b23da1d74156839f07520f4c6915105a20a2bba691cadd15de1e448e34bb582aa337c425809d04d2300c1228155201204dc5da8e730c2605b43b08e7d19be0f4c03c845f07360ea425c84b50fbe1d8c21f91e7003603f43498691002e09448da8311051a48a40f68bb8826f40240aa809d04d24ebc0b98d23026e1d747a58b1b002e1f4c1598251064e0c4209bcd23013a40240aa8245180609a43b284b1026e31349d7816d265e1f4c159839f07c64746192900e826f027413491ed055a42ec09b4d23813a4ebc0b681732012006c0aa8245180609a421f8761096a12e44108bb50d4a1a5400b82b3073e0ea466f83d300f207bc22f80fd177346d486b814d244634945dc91da976b47448f64155848a0274601870b2012006c69187510e9e015c09b92111e3a212c1d483d307aa2ed48f68ff7253603f43098e7d073608349f186690d5e0df49f8815517b64b42908c2450e1640246918751026e02749088e731cfa2094921869f24b222149f4530982da0f8a968ca69155628cc1998c0c826f027409b92110d4a1a5442f926fa4b24fa2908c60d23da33bc15692109a47091469191e8a4131a7c34993baa3db1834307850702da01e27bdcaeb1ef62bc28f4d31d15e141069dc929c9a470274804870b048a300c134843f275e20840b9816d23d21834352869510be493c00b88431a6a09441d48767096a12e42318d3f15de07bc1be81551a4641028f4d3af02da07d438586fb087e1c8c2838cef00f2026c28982c5055a34c48fb839f048e098c3ab83a914be048c1998cab00720dac11181bb11ba02841f788aea013091404e92a51ce62d6c4a14db5963e01e2202c7430e8a4d42122c245013a101438b8daa880b091404e894f103e35dc13484050cd21c6c283860b07420e9c16e8079034625140e892d0928b19a49da471b96b636d43bf4405848a027498990da848b02746018723128a40243a187451e96))) (q (q (ReplayFast.packedGroup 6 0x471c106824723b52d0e8898b4324a11d261568748941704dc32582691416368c3b08455013a1cee39d8cde9c4309449c54da3941604dc889826908ba02748f48d238e364942505c1370c96444c2cc864d0b2602a4287843f0e46282c6d18f851a4610e422a927724a21d94710823521e138869078aef07e6486a6dac2a925a9348e50580a9026e164c2878da30c96444c134809d18064b4c83881750c12366492882ad073e0ea46914da3941604dc320864b2226164c054850f04d21c2c3a8845d013a2d0c30a817502e63664156820d04be221404d926e9b33011402085c0968718248384a0b826e192c3568641222616642878617087e1c8c5058b4319e22bbc2098add0e12083c60790f114bd2d0e21c8b1124a21ebc9c48db9212d2ca61d88a80941704dc32586ad0a1e09a421f8723013a300c96991050e77444c158873a8d5b04dc325861704d2117404e86ad0e932bbc3a3cc7b073d1cee88987850e3718247eb46ad88ba444c28782ad20e205d44a143658e9a1d64237427f85ba1e12054c27f103a09fc40c80a8838f494466f40a986ca09fc09b86070a1e09a40548b2d0c8a192c35681c708de1d7c3a390071fae16f69368829001d071e09b80a906ca09fc39d86690c8a1ab48038f7a81530d9413f81370cd2143c2de8b290d5a02a42378747200e1c6a054c5bd06ca337c59481372226282c22a827f16861d2402b85990b260d943348b11164e00b43d782b10d5e07440e3814d1b722bfc56d8a97015228ca5a1cb29026e444c2de83651b322d0c9f04a0b826e181c1348a0a968704dc3028b110f060ac404e4b298b7a0d9409b86052616368c9ca8cde8b7b0d9413f81370c0a19a439d85bd1b321dfc38d4a0b9fae02722dec27f0e760d9409b86050cd21a4c8f98f7a86cb09fc40c881d026e09fc3a6850f0eb211bc320864b0e824f3409b827f0e9a143c3ac846f0c82444c36a874116222c9c3d782b11b722bc2140cb7f14e509fe80782810d4209a409b860704fe2cb45058db50d8a0d9432286690c2e16f43348bdb22f51b1e5678b2915a916f622b85bd0e7e41a49458c45276e29ac6488a728b7b16f49dc8adb19222a5a2ded3b915fd0a0609b911f06ca403c30b843f26420d9409b827f0c8a447c50586690c2e10fc22b8281103e2a846328ab71c422aba140c13704fe191488f83650cd2185c21f9327110e003c96f873f05010d962de8269026e181c13f8b2d14160d946da86c5223e143c363846f0e8619a414046c78cd22f6c2de873915e11b161e98b4286cb16f409b827f165a447c303850f0c2e09a41b245bd826e09fc3228b2d14161a94353887524b200643e990d086cb19a421f85bd08de1d0c1b2927b260516f6334873905020d961e983a084ff447c80781370cd2185c21f86c504fe0d943508ffa86cb274c9eb85bc84ff1b1413f869f24b21a845058db5026e143c88f8667034e181c334861704d20d945ed8a8116fe2c121b2c6a107460bf4184920684ff04dc287911f0d8a199c0d381a1034a403c50586070c2e09a421f836513a64c5c1d0827e86cb007421f870b08ae1d442f0805713a61b1c95183651b222f0e0a683808d8f274c8788c0f17851b16362900f0d2a412a362c1370a1e191c03c8a0b1b460c9436386c510161f3c3d786952709447e8078a0b026e11743258cdf201e04dc32591d114161174320911323b21a949979259223d476622e923aa3a309a409b91398c0e3f5c889500f9416007c09b86050a1e10fc5888b27005a4e543d78da31b6a0064353900f227243dc03982dd0cce327497e515da0d24b7a64ecc9d108944e6353866905622cb442992a8a01f282c09b8605272a00b400c86a70c962c9c88982b116221ebc3348617201e2f6c84bcb7f1501403e4298b04941704dc303850f04d241c404e4155855a0e9a09bc137087205549e78a0b0c193abe3c88ad29b77174c13b49bb81f626ea6dac69f0d4600626d1c6930d2e0062505c155103204dc21c8a0b005e0554334871a9aeb45745454d059aea2b4a66cc2e1073d30ce5478a4714c22a8c35d8a2a9417055461981370872055440c802f0e9a425a4e8c7911529055609b843902aa1832185d2dd26320c2c90e879123c91fee5d5932a86174cf43c8933684ef44e43724155826e10e400e815504ee184c73e9262850349ec5784277826e10e40178a0b0d421a5413b881f19be10fc22e8cd884ef282c34a86a5026e10e473e80190d42007c0178155003a184c6d18073058206540bf8bab26a619a42128269087e1c8c185827708aa1d0c3ae8cf127ca4c5c014827f14fe27445078aa9149a2b6455d89d30436084c3158c1511160d0c841427f8f2234148ec42778fa6055c6da8745064e0c4413b827f05020d948da814b0ff536d640f8764993f20f43c88dba97730f9c53a430b8e16115c22e87390ea2015c2f0815706c646d4577837d02a60c2a505c13702aa10e4017923b003a10e43098e7d175619a43858a0b17721cfc94e8e7d1d5e4edc62f93b0977319a493d929c94171ce422947699556282c56d44538cd20a3e5ed8af082ab04dc21c861302da05548078e7d04d20a3c3528019103e31343b0876308a601e41e98323109a218c4a2428f82aa327c8f3815504d204dc21c802f1b6a184c0b6900f08a6327c425839b075210fc22c8bb7003a) (ReplayFast.packedGroup 6 0x2a409881370a1e04d4411864104d2444c2cc8ca30c2e10fc39184050e8a483c16191eb06471cec57b42c3a3ca2f6a054c135026e143c09880a907be11bc3a184a8826b04dc13481352226117404e871b026e04d4098845d013a444c39c870b0152185492881750e3234c4949413582621ce439e80a9026e143c30b843f253618540cd81351046278a09ac07924a2208c4e987470f16368a098c2c3103204c416180a9097204dc287813508de11b43af836507be18543228651003a0c8c0bb809923e616f2191c137058604c44328b2c858712e409a81370a1e11b40988b2d0c2e10fc1618821064617a4990432388de11b421f87231ff621d43ae800f10610b0e25c813507be04dc287846d015204c430a8651003a11bc25a8f850c2e10fc191927702ee026416191f326410b0e25c813507be04dc287846d015204c430a801d0ca20c8c0bb80970c8a3e1423784b524ee2cb430b82c3164e0b7464e42c388de1d74236801f087e1c8c67882c325be003c7d69151041e1c241974323897204d41ef81370a1e11b405481310c2a2cb49298f8504d20f4c92881730d5a1d8c3ef853f00320c8c4a246ad897204d41ef81370a1e11b405481310c2a05cc59683d324a63e1413486ad108920c66788ab3258a319489787088d5b1fdc60144a9a116191c0e3807889331f4c4384131826e143c25c81350152422c32383df08de12d47c28617087e04c493b89e2865f4b145584131897204dc0988617095104c609b850f097204d41ef846d0152422c323807924a211bc25a8f8504d210fc2e08cdf0c2a045c00f87230eba097456e86ad0fee2ff40988ca323e22bba09ac499103204dc4188645097204d494f80a90932194421c86150a1e0d943aa801d02ee025c197801f01322cb438591f305860b947d69357251520c624c8819026e143c05484b9026a4a7c21c849906ca007430b8615033605dc04c91f320c920a64168829221917a65888b2705ba2cca24cc499026e185c25c8821095310fc4d24499904a04dc287870b026a4a7c21c84570932007432880a90c2a05dc0e090a502ae191421b84b924ee17a425480fd216a12c43a88887108a0ea43a4ca77071e15b61fe8fdc8963015c41844a99f5a4fba24cc135097204dc30b8499104210fc4f14499826a4a7c21c80a90c2a007409b84b908ae1c2c24c87670336185c7d792e123c1126609a929f087202a430a801d026e066c0bb81c10972143c333807908ae10dc3858617087e12646b18b11164e1fe416e86eb13c6143c0cd86670c2e173483f92e4893318540cd8177012e026430b843f0fce278c287819b0cce01e485286170b821b4c36885cd101641fc57782e1256904d63a48819026e09a409a8b2d229e09a409b8135165a3f5c30487490ada04d425c84b1095204dc59683d30152143c30b826916660e7c29f82a9093115b609a8137165a1d243228d6f097202a428782692536119c2b684370c2a05cc6124da3954a489c2c44c2587a62ccc601cdb5073d04d63a48d6f097204dc2878269087e04d422b8821180630947bd8da30ccd3dee3238d2300f1309630b8f7a826b1d246b7870b097202a409b850f0c2e10fc94d84670ece007430a819b104204d483d91e08e8f1d1c55a47498e1612e405481370a1e1d243a98ed72536007430a819b00f2403c4328c24a01f41ec06147499ade04dc99387488933115c21f8c69201e1d5c22b84b50e16366424c8d308e9304dc28782690e9201e46d1c16d20e11d266b780a9026e09a46d184a90962348c3ef87490e3614fa3a4c269026e35bc6d184571a46300c25c80a90a1e185c21f8c690e923dea807d00f02e60554048500f802e4bcc8b5474988ae12d43a48d989ef7451c4e94da3826e02a425c850f00e64a6c2338d6f24a2007421b900f25dd35be25c80a9026e143c134874d0ea21d3c7bd929b08ce007c21b90711b4609740cd8173003201e43e983251add3dee38584b9015204dc287874f2536119c00e84370c2a066c0b98079201e3dec1e988450ffa1fdc6da9150a01f1c2c878907d01f60514099935e9ef704dc612c61725fd1cee6078a608d5b18540b986ad0e7635bc00c413593a604d45a1cc0f14ad1d1e6328aa28e77157461246ad90020c9496a44b98972206405481370e8e1ab4325864d0e76027400e84390c2a05dc04c91f324051cee09b87470d5a192c134873a94170b841884747897204dc32086ad0c96444c054850f0c2e09a43a9845d0ada02746918fd70c1205cc40e8aef14160aa43a34a0b8fbe1b56248853f19d91ab625c81370e9a2074320864b279a12e43a687591e9604dc287875b0daa190432591130b32185c593925105ba0b6c1b192cc897304dc325850f04d21ab425c876108aa02745a18cde8973282c09b86ad0c96190488985990c9a02a430b84b9003a007c21c84550c2a1d947bd8177012e3fec161900f046a27941b183a92596104c1f38a7ea01f33c43b28329087e1c8c1ee82e5041e4832757ceaf159d3fee3e28b109ef709a40548a0b026e143c3568f85097210e46d1911308aa1d9419486150c96185c0b980190fa64b844a24da38fa221c43fe853e8973282c13481370b26143c35688210c96190488985990c9a10fc391809d180611a49699071097205d43048173236a49440f7814d12860ab41cf83a905c6)) (q (ReplayFast.packedGroup 6 0x268c12d84031542122c2ddc6090749122e1f28615087a270409a817309260b9c0f785bf0b760df40a78953173e297c4ff8a4515a228a419990551ffa09247614403847a0b7c4d181c702e6410212dc4e50a7e122c99c4137a0f60e82016ca0d026e027464e8713047208ec119825b184a100c334802d23e6138c302860b20f61ab46b583a125560f949564403984a100c68790db24fe025404880930b72444c27189790ccd32765068137193a00b48f984eb1a8e0f9483c81d3002e4ada6a3c02d23e613ac30284e326264842687cc25080649fc4c684e309d20ae4687820c993b2bbc04e8137141a1c4c612840324fe327427184e90572343e118878121b601e43f290791dc1100e0ba894516761854974907909c613a403c84030029327604e8c25128e025404987e50f020ac486d8617181d3096275843d0efe14ec8f94c0399c20ae410684e90f020c343f24a0d941a04dc94e4bbda226168a506c13726392826307860d02da137c03c49e39956251a4e5c2370e2525160ba8b3b1fae0e8430a91130b72069c284866691ff05b418544bb8b4637e42cd447f88fe02521acc6e909761b9a09bc13715e1071e4d181c7047904de1ac81370ea2027447f8713047608cc9b186690e360d9400c801525620f94911816d079e0e8247fc9cb0f021ebc47f4403839e25121acc1370e9e02741ac8713047608cc2018aee928b0694064435986b204da499c781056221962dc90da8e371f2480f4403a1b616e430b83650df620fc16b83a90d5a100c0b98615074a138c3be856726dd1ab683c8d46880716e488986170ed61fa400c80151f9225e447c80351d3a356433391bd09e61ebc3d488551266100c45745b98c864baa1acc751013a0d621d1d0bb04790d9627487c70efd0d6638989a3165e1e0209bcaf1026e1d3c3a8809d07460d94334835913fe27044bd8aef148a2a3455985b915a21ab43a345b98c824f1443285a286b30d1433483590d261a5c4ff89c115de2a345748aa1156633b42b782e7172e3d84429885718de06ec82b88bb0b72047c38d8c55107e063c05980de8b732acc2b7936886cb0e8c09b874f0ea2027433485b915de27fc4e0897b148a2a345748a5f1566214c42b82fb128a0d9456849458c82166c2d185d510cb032c9fa8a28906319042cd45b990a6215c5748aef151a2a8452f8ab305f61eec2b78c6f1ec206ec2dc871b8c6e12a22dccc55107e03741e38432874704dc334874f0ea20274348869f0d460e8c38d919b0d2219a4429885705f616e43dd8aef148a2a345688a2916a638c40248ef9095116e63488669274a27144bf8af7151e2b4c35685b90b351c6e3a781370cd21a441acc85310ae0d6417d87bb15de2a345508ad116a6072472b86bf0f32076c21943a3874627fc4e0897b15de29145468ae914be2b4467682e710a6229442b86ad0376166c2d185c70196426451446ad90ae214c17d8617222620fc35f82c514110e8e4298857274a0bec52f8359138225ec5778aa115a222940e48ed886b3215c42982fb274a27144bf8af7151e2a8c569862d141904de57886ad026e1d3c04e83590e360e8c3a3c59b0b4603d42f3471b95de27fc4e0897b15d2297c8ff8ad110ae214c3de836587ee22921acc137013a0d641b284b9803605d459d80ef0972192438cc23b21e10d961d1860f0c1a168c389823b04660d943f043a3a2aa444a1acc1370d5a1d4404e83a30c1e0d6438c43a395a235645778a5f1abe2ba430b91131d3a0b143cb83a326211c66577809d1cd6168c30b9009107d0d662e3859b0c2e0d62356c137013a19042cd85c3104917a627280948b7b139400c446d80ee42aa1d1c40308650d6638989a315de20fc1d482d7073e0f949884137826e2bc2197c675132904de3a7813708d909a668791aa826f09a43a8809d026e2cec306860f02da0cbc389823b046601e426d84df0a0a024c9f3432f880a2aac56d8b05184629a209bc2690e9e1d4404e8057026e1c4c197823309720d641d144b98c2a142483d84b587420e9418382bc86b305d40cd860902e601e40f7850d06b216ec21e8093012a4f9a1accd99087a16fc0a6835902a50e8e30b838115de20fc1d4835f034a01e407d850917790cbe3898d87065e268c870426984d21d4404e83a289531e64219446d87e62bbc5468ae915422acc2b78ecf17b62e5c3448f6110aa1ef41698432880b0fcc20243a396761c4c306860f02da0e8c4d1830b073e0f94578840594be27fc4e0897b00e22bba1d1c23b046601e41b2c4df12850cbe38989a306160e7c1f28aef05a62bc442a8aa1173e297c767918315d2008c987430b85c60f8a134c09d0c86191c09b8078838f0b8c1d141378e26083c11d8a5f201232aa04ec131103604c440f809c826b00640b98614813b04c409b809d0c96143c0e3846f0e961d0c32281351046185c21f915c838f04dc04e864b0c8a04c409a88230c2e10fc39c873f22b904d609b809d0c962cb4098850f0c2e10fc09a83df08de49443a18823264104d609b809d165a0f4c32281310e724bf2054ca9715b6418c57f409d826204dc30b81350152027441181c7162210143d782690c8236e40a44269887e274c6d1879b065d071e28788230c2e071c320830b241d071e21f846f0e864c82054c13704d202a4889871b015204dc09a9113038e) (ReplayFast.packedGroup 6 0xac41e983650d5a464c1d249a58cf624fc42a83151d520be481b84211e22084c13886b7009a227444f8e591bba2242494cdb5005a034c3b284970fd21c8c4ff89c112f629145508aef12522b440e486790cf620fc3d287a7134a310c6f2cea910aa0bb417b826c9887084c38385910b12063c61b49a5938227fc4578ec9086524ee04e8df892531acc550897b13fe1dac24b87e90e4617ac76787a7134a169c1f98855173e24ec041868b188624a249dc7bf1276310e3d28890934b1e9c5508ecf12f627044ff8ab30d0e1a242b789a51122310c46b890b062a0fd4210885503ca0be41388127024a16346f28030934b2a84227863513493b2648c818b0aa61b0a761c6790cf62c544488633078a20fa741caa9089e140c4e94e11856201e2702c2b11d222c9c4cd4df989c6190c288409f878a027c41f4db5805a2b726cccb2d21b50c6e2718510820b0c6c0824cd187923342418c5d11061358e16d88fc83ff3b3c0ff40d381a62ba2621c689162a22445e8c637206220fa069c0d3005a1d945ed8add12f627044ff84970fd21e4457783f310aa2e7c3de8bd115421e4c7cd8ad10cf6415c58a89190aa61e542198e6303c21b0a5e8c64b229a21fc04e8e6723fd034e574802d1ac61d945228a5f15ba08743ca8793013a2f445508a5f148a2b7410e937301a629da5e8c64b0b46212c0658c4281a725ec4e089ff1b321eec069885707ee381406e83bf06a5034e3dd87bd12f627044ff85eb10a22f44702903301a52f46011867b083e2b441d48bd09b33214c42a81bf07ea366478e91fe9b4707046cfc19503d9366633485eb0b4e034c33c8ad10c8a21fc2b285c90dc5034e4bd89c113fe22e421980d3066e228a6c0c5a30bae39aa6b1caef005a45c2643c64120cd04ee5b485650ba2190413b81c1032a02740f684c3027616722dfcdeb15dd0eee26f8092829303bc2d1402d95e204c40a48d630e260eec01685bf045a08dc87b8b2d1096210c44384e300f2066459693b30c1d16fe09881491ac61c4c1dd802d0b7e0ea464382e304663eb427190f69adf2c645364d63877600b49ab47498d2e183a1ddc149026200b41dd87490e26351e11d8233165a43dc4e7c84b09c63eb23a4c149005a3e6c3a88a7707fa27fc4e0897b148a2ba4568833b1b3e2c6433486750cf619e43de888f139e212c30783a902ae1d224e7cb2d0c960b145508ec31d910eee0a48f9b005a46b20a4c02d0776273c0a44cb58c6e18d460a4b0b8bae2c2a1ddc3bb005a273c0988a7726ae2c645ed88510f5e0cec61287130f021dfc11d8233053e26442718395012601e40ab80eb1e0603225c5c7a111210eee1dd802d171642d41fe8a5f15de0edc7284b8b805a29da4e7caf10262273c5c58713047600b411990f709c601e42758a771286374c0b580eb19692ef607b8bbc9a472c3c5a749cf805a2e2c3a88131139d343e1db83350719273e53b8b190f5e273a64ecb0f06a12e2e1dd8af09637077459543bb87762bba506c64127890eee0168a7715d20cec1fe8f8b06760ff41dc83bb13fe27044bd8ae90f2e0cec82a8b1920ae3052296d2ed10a90e661f98b0284d3444c307425b84b600b404e8713073208cc1348407081214b42abd2ab167514b62968cec84d302743898399046608ec12d874f005a155c83d82690ffa1444506885f0c1d283683d84db046605d40b9839b141909a60168b1b074e09a42828612963705d40b9839b0a5a28363a8825d19da1f4c049831109be20047d94557896a0e7c0ba816d057a14b403c809309be10f4410849287330274389825b0ea200b44d18a0d047a155c1cc830b02da21841d34399934625e420383990bd20cac90a87d10a56202a4bcc8ff074d155e4bc8556941b1d444d1802d05c608c4672852d13c70e7c2f4c407081233b2296c5e91635096e3a7802d013a1c4c12d852d047608cc4f183a90c2e36024f1c4b502ea18244108861073e0af404d8093092610f2296c8790ea2268c29691131b0e25e6430839e8a5b1d4417188611401096e04e87130ea200b412d823b046614b483d850d04d2278c2038409065625e440549e3874e181c0b988710fa625e63e88cec8a5b12d40b6860700f21434296840710d649c2296c39f10e21f4c15e425b8ea200b44d1825b0a5a08f48898d870aaf0e941cf816d080e493403c832b0fa2155c405452d8ea2268c01682df05c608c42368ce51402101c204894300321f44272880b0a5a384212dc751134616e416f82e3073e101c2048b8b19d900b604e802d04b61c4c20187df12f230944f18b2d10960f5403c84e316b649fa4f1c2e325d2348c42549798ea21fdc74147df90de210a12dcaf1005a02743898403041e096c3ef822d046e2cb442191e710960ea41ea807912f2278c9d98b3a92f3282426f86cd1f651f7e016809d0e26100c12d92ed0fbe1d9c4d189790462081c59691e710960f5419880790abe144426d8c13091525e63898403047a0b8c2dfd3251095096e5788751013a00b438984031346096c1188207165a210c42587fd0fee1ffc1ea80790a22136c24583e507324abc307448b874e0c440b9801684b71d44016809d0e26100c4d1823d05c633945fb825a88072edc11d8b2c84b7027401687131e3a1d3c3a8823d00e60b8c42588450c961ff43fb80fd128608f41718073058a)))) (q (q (q (ReplayFast.packedGroup 6 0x18ee03389250c7546b615c820ca307034c0169160a2ff0fcc038516195d6458456e516f833a067c1af515d94362dfc5184efd90163bf43c15147981e185c2ce512f8bae4222069c0d315e1447e003834103f24eb2809c39307d60582756c2b10749398617e880a98f30c1c1d04bd385520e7a4f0c21d04051ad62b283590dc607042ed81ec8ae700647e442f58f92371a101ce61102d034e5768bf7005a2b74391802d01a61d7410182f518f215cc53b8ae91d5a0fcc425885507522f4a2b9c723005a034c3ae820305ea31e4678826315d22f6c5468b3b0e4615cc307860d1e3a05b47a591ff0b36168c5db89e08ae725ec4e089ff1542113462d87930f2a2edc52f82170ae63c74568862f0d6a398c60a84a5113e39647f5804a98f333c430b8b2d0c960b1456e826313fe27044bd8a8d15d22a843c9844d18b615cc2c49013102a07dc63c50ab965a18149284f77a262213217acbdb15da00b410180d305ea2b72674c3ab0839310e04e864b0c1e1834425909f1086168c27187f70fc24d141e9925a85eb1d7404e82f51f3647fa485ca6f066a295a23eca73066a296a17ac66905ea192c307860d0b36168c27185c71db239aa17ac6690b4e27044bd8a8d154211347cd8ad10cf20bd440886f10b1a162430b86b50c1a33a4271847d1db2242c7bb8a5e85eb19ec2268669188629dc3f48c5b17ca27044ff86690ed61ebc428893f05ce0bd4855909f0c1e183427184e9268a33b2855c20f0c2e16242c8881501960e341d490aaa20b055c64050e78c82166c2d180f700f23814194917e8a37149428d8ce89ea718dc7a9420384062f6a49dc5631275080e1018aec8ae711342b94c378b22162406e8c3698f707a492d4b79879a4dc2101c02d15ba4f7c5bc8669005a31ec2f2820321ce444c8828268a1cf080c5bc8c7b0cd2439a882c60d09c601e40b3816b21c224f2873c02d15ca179487391e3254d439e04e8df90b7201e487392811279080e63d809d0cd241841018aeea0c3444c134860d09c61f842d1420396f231ec101911f20c24414568511f8bca02743348df90b7201e494086691286439e87390e0840731ec5bc80d30406447653b8ad116fe44163168aa0a1c30d948708016851306948e9828906bd179600f916e840702743348df90b7201e453b92810cd216e484f809d1bf201e43ae8203128644143fb87f90dc61ba40f585e4a20b0d94115875d2146079c13b85e501e22792101c17f0b72427c3b592432756183c874815707da0ec43d38b190f4a0e441c787af05ea080c15390a311e623e447788aaa1c31f248514c7b95de19a45bc8c7b013a034c870860f220a447406285a2a23b427c1948073225e0f7488f510580ee441470250e196f23eca830ca771972297a7d9c6171f1531ee5bc86691f662bbc236909f01a60ca403b802d0eba31ec307860d02e213a488e906098f731ec9d390971a263a4263dcc7b223e470a7d9cfb316f24382897c09102ee183a88fc229055e0b92870c669213e43844a1910d9d2244163d79004a1c3183c9d58171002a44749c04fb38c2e3eca86ecaef2197185c95150bb925a32e44a34fb396f22bbc7c5cb7f14ed397e5bf8a6c96f319a401680d320d2397c5728b7902763e1452e8c0f0c2e2cec307860d1f6624f25bcc02d1cbe2b94069866916f229747c59063a3c6303a804c4e319c13e2e5729069181e185c59d860f275624f40b9900896f32b9433490691f0a3e2c8f191e5107e0ea486d906305720adc49e81750c2a2de484584e3034a01e272fc66920d2034c72f813b1f0a2bbc52f8c0f0c2e2cec307860d12863ece0b984e92011397e069875d0e463ecc5468aa115de0724226883f0b1216441d480cb1cbe083c855c34b06c6297a84bc9970c5a2652424c849128d422e4a290cb002941a627583650e3604d2831d04b073e138c1f28ca50f0541862b39282a09746e403c4fb38cd2034c3ae886515422a34577844d05620ca45938fb31676250c820cb2f1d213ece1588b270c2e16244088fb2a0131c6c00b4fb398f60b94672820f0452316c4a44f8b813a3e2c6fcc5631bf13e2e7c58287051a41f27c2c3cd06523e127c5c9a520f63e1403c85b902da0e9418390dd08213e16158823505c9086e03881ff87ea07fa069c02d01a62b7209dd11321b5034e016876501a6086c7bd813b0c96210c04e884b1db2399c2d1887f034601e41e992c0865f444c5de80f7246504ee5ed802d0eca034c10d8aef0cd204ec568832f14ee43ec1d89060865f00b43b280d304363dec57787a70cd204ec568897b138227fc19783f50f4a3b0a7bdc4e30ac2117c32485109ec3028c05284209c0b183c84f81490b464d1491c432f813a00b43b280d3043619a409d88550f5e0cbc2dd909f1676436c748894700e226322ddd0df22250cbe334907b0b76427c59d90db1cce3a441978e048b7716ec889413b8ba219045b4906704ee4eac84f87f7032a070404e813b03da428c2ce80e900893bce00a8ef28b770ac42dd87829e23138c2b0864f0a213c0e27185610a213b86494914f23953b667d6884a9d931ff42614db5818a0d8a10dc21b17b5269683d892987420e7c0b68e10843700b40698765092e1fa439186691b6a24a47cd8a4515422b446218a770cf625ec4e089ff0ed60fcc58c89a5127e086c7544c439b32) (ReplayFast.packedGroup 6 0x1f1404e87fd0eba4d6487083dd005e024c2ab8ebb27b51ff63b2856710160c9c67645bb8f8a270a18dc02d048221b43e2839d0512310c438907921e61e0427590dd23b509061ce809d051200b43e288750ffa16ec1ee82410eca361c35286a710ce43846da802f063633b404987ff00f203b42d147ff8ffe38e415591c49b6b1a9c3528617222618149cb8e049b0f16ec3fe839d013a00b43e28d87213e183c18d8db49c0b005400c91c2848300b443a82890b760f7443c839d013a1f143ae8e050d4a1a9c8708241138600bc9ac8f7b012638e403c8ebb82d603b42ce81a90bae07c271cc2ab22a138161ce8f7b0b76027401687c51b0e427c3078db5a68a366e92d85a29b0f00b443a828921ba16ee016839d0f8a32dc35390e10b762ed40178942996f1f145a1d0df027524c61ce8289005a3aec88990db176a00bc35390e1128e24f4498898d10df0f0484d45e98bd21a942b3486d80ea439a2f4c7c510e243cc1b28ee6873b00b41ce846d9b6a21ba1cec02d0f8a21b42f4846d0eba0a241ce8b430d4a1a9c57790e12546185c0179183002a0c9c4058efd0ace0aac03a93da96871f14410875d0bc221c4879878120f2138c27591db0c2e366c0d292d8873b0a2401687c510da20842f48695127621c4879878120f213ac1ce840b215e476c87486171d22470c06480cb15de2d0c62a8e5e90db17a4144802d10ea21e442f886c805f13ac017486d8f8a0d943bf84e309d64374307934518fa43848c145e9805a1f142f4887510da21c48558c4c90db36d44368d988bd30a2401687c5196e361c6d588710d4a1a9c34a871b003217a26c3c4070812438497b886d06ca4f6c98090da996f1f1443c92f710c236ac6c38781056e436c35286a7176a006465b903e9b0f1f146d586171b0e0e7c15b8e050d4a1a9c00c8015109138163e28dab20d225144244cb7a12e3ffa2f4ced5002a40fc84b8c0e88db0a24016846d0bd221be5968c4c8bd30a2423685e90eca02740168cb71e0601e4702869510f2159443786e89c0b3ebc9b993a6996f185c1448faf0bd30a242368765013a00b42f488751e222cb47bb45e9851211b401685e927b605b43e28cb706ca1e0438d860f09d60ae419586690d4e1a545da885f101640fc7e490971c7117a601685b91b0e1f141b2877f0bd21424494446d805a11b46dac7c50f020b74628446d805a1d946da8ebb08da38142abc7c51d2201dc65b83650f024e0c57784eb23b6155c9a74e05805a1d946da846d1d760f743e28e91048201dc8a882ab0f8a217c1b28aef213e183c9a2934e9b6b1f1443c856526a90a26144809d1b6a38145dec073177938163ae809d005a3814873c07727b538163e280791f0a439c90a87470d42381290acf850f8a23f430b8f17046a3a443bf836309d603bc8e14db585121d947bd8db5065f0cbc03c4db5805a0a243e28f171b69470e8e1898c9b6b1e0416d9124906303c493545578d4e21c2144c289106200b447e87c50aae36d403a80730bca1e0490d918301d6485290dd0e10d4e4d14307521580e60aec9d480930c1e19a435080c902022bbc90a8c6f1541485691b920d96fe29ba6dac557051220c4016920d27b623f43e28e91046a0d943c0877f27060b746da520d805a1f1404e82890eca3c0c03c8e910aae20c447e83650f021dfc9c182dd05b636d627591831b6a0054353860ea3b721b41ce860ea3072634496909716fd155e144802d0f8a460c03a807302da269482588d908121dfc15c855709d6250a8c1c02d27b63e14144809d0eca3c0c03c8ebba5ee00b2144c02d051223f643a91ca851320c401688fd0eca366c0d382888227044c02044c38bc6130a47ec75d106200b423687c51b3606940d3878111fa0d8a6cdc46d27b520c6016893b106121be0ca860e906321e43e28695104221c47cd90f320f21e04275839d0c1e185c2dc88310562397c554439da68a0e742054831853e0f947cd86170b720b7415882db06c6032c2c588150ade487c1c683b11575034e079899e805b366c418802d01a6460c3b08763110e04c44374e7781aa25a2437d1cb14d22b6c57389d5131e284c24b826310de28cc75d8e7690df21bc555864b23d521be573884315fe472c53489d5131e284c30b8b2d10de2cc41628a811d16305c4b482171cf31e7461b4831805a366c57380d315fe39e46cd802d01a6460c3b08645013a20c48ed8aab1db229a490a8a33241a036c54083ab251d485657f8645013a476c76c8a6910622aac3598ae7131e284c08f920d15020cd474590250f3a224446b8c19187648460d781e49b3700b46cd8adca41b191404e91db2265482e40a88a2a4130ac46725207860a082c1305205963229ba8f5c5d70b35366e0698d9b23f5401632788429b37034c80288871b36210c8c15005805a034c3b090050752366c8f591830bd602748ed9131106227fc4e08a5f154243ec53b8335069e037458c8857173e2e72802d1831096366e8f59183165a48141e98d9b2009481606993252305366e3d78a5f0f0229dc14f83ab066a366a901c3ed07560cd472851eba306034c8ec91830c8a034c8f592ed15d6212c1e888550f124cd28f5c02d01a61d848f59182a3ff136c26f8494a3d7191404e884b0c8a3eb48edc55f0635476644391caa3a315ac26151cba1de210a8dcc3490e11)) (q (ReplayFast.packedGroup 6 0x3ddc2cd85a3225e025c25f80cb1bee212c1ad8357176244fc1494f1799ce28b26fbca7314de1ff450d4b5184820cbc3258291005a2084436ccf124ba21b4879833b102e2a842b791848b0b0904148832f0b0a183c0ab8c5724ba42d45a84585865e192c30b8241052200b4410932119e242d492e8df7075616126fbca552106295a2c2ccf1069e37bc2c28aa090db33c44364d818132007427281770c29352e425860f05c6066403c4291865e0904148876302621c4c1078d4714ee273e60b8a5e85230cbc148813113961c4c596823910960f6c0cc860e85230cbc0168f59005a0a4419789cf19ab21744214b5199aa0e3a507cd810b35273e0168291065e273c42e91ca939f0cbc59682c50ed617ac4e78845075242d453b8cd5071e0e3452f834d069e07e405a818305d3107420f82e9035a2d424e7c02d10ba0a42261d1bb1db10aee16e82ba852300b41978a0f04821d84148832f216a29dc66a8df7165a3c5c52f8335182e0eac674820f071a0c4c86942919042273c8e5802d165a193c3288841046a02747489061013215ac6a589a701220d8c1ae80e70522130a830c235270635f400a91e09f673c5c42249cf939e1832507c64b215d0cbe5778241065e37aa4f0c53b0a6e10f404a49d18c822782486c8d703c90cbe577802d121a1f741979183236604c467685e90e260b6c1188b27012205c47d9860e921b460c486813123892436016832f230646cc09887130efe1e0449884e309d60b6c85d85b90c1d17a62dc90e90c190cbe19782410b7d031e063890d0c2a1424307432f95de0cbc8c185e90eae274401687dd0fb604c4676871313222c9c3c284e3141e08cc11d809100f205c4075860f0192069c0889332941f4a8c9d38d23141d0cbe577802d230604c44e887dd0bd21c4c4c8878509c6418411d832ea0c34a8c30b8ee51b02183a2f4d18313a22bbc098802d0fb61f74120876720c217a424989a7212e1c4c11c822d012205c4865860ea12f233c84b5061939641824e8caef238609044e8929520c927468c18131005a09044e851c5812e24c285dd0a318fa024a84bc017002a425c85d49d19112274443851c3805a09048c18131111221c44f086170a9646fe889871305b61e028d9c7db1af9460e577824126d50f863c082dd07c145464bb89fb15c2397453a511d907e0ec485450f3a44e30c2857c60d09c6183c84f93451eed426e27193449eef4acc14449d3803200548df425b90ea30ba120c241005a274c7888f770d4a1a9c12d871b19d93dde016824113a6096c3e2907720d21e041b282b919da310e20489450121274e120874f005a274c35286a70d2a3ddc43a8c4d18a22cb432782e10ace310c4054fc99f922bba7bbc02d13a61a545778f771f932a840e48f8a9eef090401681310e9e274c34a86a12135274e1208131005a274c6268c51165a0b8c38949d384821d3c098802d13a620847e488710ff242bc57788710fa21f4c7bb8fb321df183c37490e78382065499650afa15e2bbc84dd09b0e2542be3208b690b461ba4855c1c124b5426e107909b216a4a8c30b85a301960d4452f4fc9805a21e47e48aef1eef3ddc8558f8a9eef3ddc7c550ab87ce4e9a7e4caef005a0904098874f104221e4389909b216a083c9518fc90c2e168c065835107ce294284dc23b22261d1a7e4d2a31eef185c84d49d395de09044e98f7702620f947e4909b8c1e055c4aaca77076225527e4d1550b713dde0988a5f1a4629da4e9c9d322393bf628486149d073b541db90f496471f144e84a0f94aa18b452d49d395de090409889d313c3183c2d181cb24b5274e30b911322aa4a8a4e8d07912631e044c8871290db2a8c55a90cf14f10c8e3c8903e84832b74120802d12622ba4191934321de31321acc017003224f2191c02d126221b412089d113a62c8c1ac86170645274e788802c93a33bf40168821048217ac59186b315d2278456e89d113a61e444c58a0f15522aec741844d0ade1e544d9863a964700b44368b231e23313459683d318a12c8e1208ae915de3bf45914f0387823b9a77ec931185e09045748efd26862b9277ec79114ba303c1e08617013a3b9e1998f2c96471e448f18b229d7700742774e398782471a1b4c369102d37366828af693a71e445548a95089a274a6dac0cb0ffe361c3c88d9b959e2ac43fe8a269b0f2b6455d87fd14611ffe3ff8ab486470c8c9a18b23a42e2b924f0c645189921b6591875d005a24c44368c2f0e4609046788c4d165a2f5441090b5156627848418c53953e29546e68a3a93c342d453a8a6d146e27845284c438fa633b2591c02d126220844368c2f0e4609046788c4d0c2e2cb41628bd5216a2b7494b8aa1210627bc4d88ab514ae46cc5424995a65a006462946b58b7a13ba1acc69506b2183c0ca86b492ab0cec1c74931805a21d4436caef048245c22c3c5870e11219e20991e30f2234123ffcad314561ff60f189548bd3208401645bb94fe299c2abc3ab073b0cd4796431b9b56024a144cd9b0c1d09061ce8289005a1f141208821185e0c6c498875d0aae00bc5a186690d4e1a545da90e1129223e44a38995006a24f4477899b131a0f04199834d069e40943d28f33042e3cc47758b228aaf1f1432091130c9217a4194880a863700b4144839d04820c6c2dd802f0d4e438434a86a510da) (ReplayFast.packedGroup 6 0x26f44fd8b2aa6a3030c0b68c7998f20e926e6c80f100a0c0c1954245907e09146e650b9864e0a6a39dcc0f21721cea9a1c4c9098e142c2b552d98346212a3aac75506ea4b62999ca6b19c628da985c81d261542ce30a90b30c1d03fe0d180fea66322c4596532f9ac60e7a996c61502da199a995c01724ad4ca619f8892a64f0ae438d87810f8e005c0b983a5201241ea992c10d18dd4c6e073811101914bce18d8017249a4bca98cc82b06b94c5e11991aca4ff41ec03c816d0969401e271939523e632c480384d90c2a05d493f5313a0f641f41af823b01e201e2201c40326231c4c04e870ea61f48dc6078abaa6172acc40c8ad117be2bc2981c617205d49de5a59276a6030fbc18c8420a5ff153c63a87f48433227460a804d043209ca0efc1df0d7d4bf60ed86c0a13b427453352f7a07e236620492f286370c6c0ba88d8a5e705cc61f80970d4e310c09ac4eb02690c6e3ee82b7063613ac3c352efa46e303a975c973137227dc8bf52e590a61ebc6d5486d90da0d32970cabb15524b7e1999082a5bb13ac15c809080d322042ec8565107201a484252c58eaa2db20e1d2c503854b6611c92d597da0a62261d2d509850bfe596860e85330a7414c82ff04c14b56302939716594b460f181e101bd4b360da840e98b3145c62c52a7a54e2bb2965c5d911021d6441c856517ea203c387801705be0a0c11e52c58d2a114a1bdc37b10713f962ec8fe4a58330345194bf591021d642b28bf4a5630c9c95852b98e1e26443c052a7a54e19a440c828ea56f31745194949802a006400b8948a56b2f6c93252b38652201a958c75b100d4abe2ed81e90dcd4ab646981b4a5570374317858aa55303742c552a783862bb262cc02718b122963de88a4a0e71e8c839529f80a24e1a63ec17118f9448600d9120a0c30cbc8304f3981463ce294ac6b3062d467e1b9919ea2a715c48a94c07985e301a948c87f23e32f5432d8842973b149c5ce4c599bea31622a2cdf50a89422e0ba908aa08f029482351c5807e471263ed1b318f94486890817c8da71bec8f845df8da6177a507c64b141d4a3e00c92da9e73009479c4ca380ee328a941c59927a5318630c8c6081a71934069431b8fba0c6a5dacbb516754a060b693a8a34f0cd48d3456d870615b22dbc64b0b3514e629c85b6a1d7026c875507f8b3241fa653c439194d49de28084509d1b0fac74652758cee492e0ed86be9a5334a4387510198ca185c6a54293816a0afa0e1c29303862074880881914ee15b4925527197f22a02937ccf1102d15562388554a4db489c55b8a2d23fa3172932cabd15022fe4519526384761c3a774caab150228cc7748a68a4b3203c6bd8566a1f315bc87c5005a00a2f9a921c8cd02c134ce6998a98a477489456a52398a1e1c32911ccef0e190a4e1498aee9af31774911429394ee3f2440c8d7924722bc419d83fd052548e69de929c9af32064098888114ee2bc41f683b1083a35e442a52338bba0ddc41c4d9f8dd2367c308522386f220e290ed2170c293ea644085d90aca1b8c7d485b8a4372c149008bda9dd30eac7745217a5361c3290ac23913c94786387870d2536476e9ca91d193221e12869c1a9038a07c25fec8810bb220e45fe808e8bbf1b5c86984ca87bf183430783df236a176402885df0dc2132a35dca5f148a28a435d8a8ca20320645784bfd910215945fe86e3028e3fbc869c4c9086e4c2a047c8810aca1bac37181a103da0264047880e9ca303140cb80fa967f205459f835e8a1b29bc8808a8085270ec472842918a1a203a098c291103204c20a8c01d05261852098c2910262070c53b8af107fa434c9258af082630a4440c813114be05445788a770522474456e87551ef1474657781511ae104c60a88aef15d6440c0a88291026205448b04dbb9b762bfa8e3d3b715fd429e04c90a6a38b011404a91d0a38719042e9859aa2df08cc3894c25802e49d2498c6e3105f14ac28285688263207414887550ea6015c098882f105a30948aa8713046643dc27484e3126201e404b809322de03ac0b5908d02360322498c7e5126146162268a96a3070b7c170836286b300541ac4dbba3fa2f6a0a8c29110322bc40a88dbb103a4ce20a8c15105221d343ad8fbda6e629da0a8c2910e9a2b743ac8a8d1542113440c8af10eb629dc02b91831102207455983fd1f7a0ddc2ee8c650c2e183c37391b503d2496c0a84fbd94ee0cec7de518395de0a4440e8aa105221d645468ad10e9a2b742268033156544fe537910197be29ca879c2070085434e40e8290a15f2ad45ef8ad2a15719042e9809d0b35425e22691f09b7719045b485d31b7642ac2cf4f6f87fa29b273bc53319a927464e8887099ab18348808614919f427c9be860e90db037473b44bf82160db2197d15516590a46197802d052212fc66a42c194e629b45288f6f14350a4e29b84ee85230cbc016824105223d641498131097e210c307860d10da233c430884b03320f5c7d687130662441c26d823304ba0b04188937ea0c3168c5a8cb911095233e307813124be212c38982e307b521b601684bf065e183c0ab8f59052604c44678a770b0b0f9c53b8c8114bd12fe197802d1eb20a4c0988b2d22aa00b41978f59052604c453b8713041e273a1abc64b05110a4e120876305221d84197802d0b0a2d44410886d2636))) (q (q (ReplayFast.packedGroup 6 0x114c440846f11fe03f409a8f1d04ee0c0418388070e461c6c249856320f6412c98f820f19e22b745468b491541124e229930b1e3a04d407e846f11fe22046798277a616086c83d856304ee19a480f846b95de2f6c6d0421b87420e7c0b681751ac6030a07ec8ff08a64c2c78e846f01fa1ebc5778be510dd03f607e866911fe114c9858f1d08de2bbc5ed886e81fb04d447f845326163c7423780fd07ca0c1c577886f0f022a8456e87a70f221e947b08b9f12fe271410d8a6081fb03f409a809b092623fc229930b1e3a11bc4a282771002158c929846b15de1b4430b873a8da3026c7d5831104ba007c277860c84ef22043aa90d10b7103f609a88ff00ae114c985888119ea4c2c13b8563012e3c744408945023a203432386d90da203f40a6837a901b183c0b686bb80f20c94403446b9b56269c04942779102203419285b90ea904d647f846f08a64c2c78e888108d604d413b86bb0ff220b420889450eaa190c323907b265e403a416c09d0ff202644b284930fce0714993893b134e403483d8091241216e235dd30b08a611bc47f827708d604d435d85630aba33b483d817326c60e9432385b91ac60ac463480c28d77220435d8837082220b241bc881013220b40e2900d0dd6190c32385b90bba20dc634900f045e26ea416ccd910151aee993893b20f62694405906908220cac904809084ef4c2c229846b026a220413b86bb0ff210440e2882d0dd51aee13b930b08a611ac09a841102e6071435d900d128e16e417082d907491aee47f846f08a64c2c2358277082207140e7809900ae158c9b186470b721b4486f8c6915422b7407e814d0d7509de98584531e3a11bc47f846b026a1c8c13b896515de33b43e38a8d1542425c56e427788a623fc13b8cd9181521be5738a6910de293a605d30b128e15746764947a61622044054755928e1774371427788a64c2c78e846b128a04d40b98755261605cc2ee81e904ee3f5c2dc446b8d261a5c676413591fe11bc229930b1102302c6578411013205cc68387e7026a4c9c23590e3012237e42dc907b2411341e402856320f6430c1d24cafa616114c44088ff1e3a32ba605c8ff08a64c2c78e888118160dec6578411013205cc30786150b721b44402880f0fce1df417083a4981723fc02b845326163c7444085dd195e0f94208809902e607a40e7860f029a190c32385b901fa31a490482e1181532be6578cd999b20caa657c80712ca35ec676496581324d7c3f348ff88a64c2c440875b1af201544b286690d261a5c9da832711fe0dd441c829b0d920c3440648ff88a64c2c440875b1af2259433486930d2e4ed402a8caf1e3a220447f4965a616114c440875b1af2015478e8965012e0c9c683837505360a748db8251046a25140498d3f8b722822683c45312ca025c9858881195e114c4b2930b11021d6c6bc80551e3a23fe193875b11fe4ac25f9d0710c1d23fe04b809b0612392c1d3839f11fe0a5a4b2d30b08a622043ad8d791e3a25941ba883917e610444a28d07046a08ac2dc89439412250a5f9c1730c1e16e43688329101d2596985845311021d6c6bc8bf3180615744b24bf388a64c2c04c8bf30fce1d6c4409363256616e25f9d30b08a62fcc1f288810eb617a41948c0b900e1ebc42a82cc97e705cc440875b1af23c74494c9450eab04640ea81e71fb511be985845311021d3423786930d2e1d546cf8ced125234fc793816d1ca2328c03c856317e6302a793c3a1074e41ec17e8c0a92531a5c3a6888106f61b244948e7b1daf0c044064d9f8eaa4c2c23786970d26114c3a68881246633b44948d3f9cf633d2494cf1d125205b4387830b140124a67ed8647242e184a3aac453261611bc34b869311021d346bc80550eaa300c4948caf9cf64ac2494c453261611bc440874d1af201543aa86970d26300c1938c0b195e05b444092b106120e9a237c4530e9a4c2c440846f1252026c2ae84111b3e34fc4a385b91af6336616c8cd89b3f15743a688811af225964a385b9065235ea4a3c6e91b46183a494d30b08a611bc4948d9f1a7e3b5c67689650c86191c2dc8c69128d25964408b3b12ca4d44119823b1e4d3eae59d82b305523c9e504809292cb41ec1e7856312c93b5e69f874d1e3a2204601837b243a05b4387870d0616268c94d839f0c1a1b446794d3f80ae1d3478e88810bba48cc90e816d236a34fc387814d0e1a0c2c4d1929b073e183473d841106021b644064d9fa6161d344408d7900aa1d546018327181632bc323816d0c1d32be193874d00f24ac411b8e4b052d300e8b5917d195e4052494c8811f564a6c8348c0508ce158c37185dd1b3d11be3a681732439114e985845303850c0e18182fd0f01114e229846e90533c9c516446fa6164d64414892919be11bc32185b905624ba44b8d0710c121e12237cb3b2756436c23780170d5a0b8c6014929a6164d64414892923d1251e11d900e92534d94803930b128a24a44d2936f128e30fc0b6830b1dad251e4a3898d11de00d447c917f12e14dbe27589e1a13e49442dc446fa4e613ac84f864308de1dfc4d389e109254d9683c8410a62b008c20f4829a6164d6404c81730c1e185432185b920e24a6c0e288290e1a4c529b1c1730e914d7e09a8173128a30fc0484135812e026409a535990fa1f7a595c97f138a280c595535592ee) (ReplayFast.packedGroup 6 0x206457645bb9042263440f8869109204c42dd8ce51a8b444c30b92630825339640f85bb1787192c577498d8b76192c424881f21b921262dd86492226193440c8e390b261664424907b1946300c878835f081246d411a81ef00ae2f0a424c5bb1c72206432586492226185c434881f1a8a090442483e527c21174781898d1ffe05460ba873b02a21854295880905b20b84672498d9576299c4c680ad184205d451881011929212640f8819048221a44a293e108ba3c0c4244e398b76192c6a2881f1032090438693e09a8b16ec325881f0b7d16ee410881f103238e41208d4510d218342dd8f4b26c233bc2958e5324c62db44064e5390323bf42dd928310d2167c2f3811f1c72096c40f860f02ae16046bd92a315d22b4452f8a771dda1adc60c4d7b94ce29fc1f38d7a8b77206471c825b0e8e207c1208efd0e1a168c06585bb216a104c41e8e529dfb207c40c8e39048221a43068efd1e964a9478191ec9dfb207c40c8e3904821c348068e389d2f207c9f04e3990423514434860d103238e44448e971dfa4d24964840a9dfb207c4348e97026238e43868cde9d2f207c71c88191a8a21a4306860f167605b40b985bd2526005c26d80791dfa3d2c04e8f029c732064434860f0c1a207c71c81311d2e1c34283925f200f01e442582e30e1d3a5e7a58e969c7321a46a2860f0c1a207c0b985ab23ae0e7c89884db19d9351641088191a8a21a4306809b19de207c77e4d45813621a43068cef012e207c82682890196101c7d59081080e351471c4eed92f627fc5598ad114be29dc79383350f321e5c5a98899069e23047764e53995e0d3c85b4869a00e207c40c8241201e21a442f90070d2a1a94729500fa00e403640f825b27c1402600b82b3249a0e7a803c81f1dae16fa7edd10315dd3ea64bd89ff1cba2bba793ca5f076e2bba781c2310e1d3bf63a38aef1e06297a76bc85f185d3af6991939d19bd3a5e3a38e4b94ee155c52f4e3998ce297a704c73115151c9e3938ae29bf32bf43928ae49b3f2fe455d4d9799be361643b8c2e9b03104c7048ae49af7320453f4d7981de300a69ad25519b3336485b4d07907e2b94533902b195533ce203913899b31e4471c4cd586522022191c32306b132be5729255273131a6395872d1471310e1f38a1a9867120c2604c0b99aa13bc85980752149300e87883cd05b60e925fec1e3144d23964728afc976300740ba8c4302362cec500c59501911b3e20481730d9d03e62db859b01f244e44a249e183c6286a4ebcfe72685271635286a7003126ee00a8019007d269e0f7819d0342167a4bcc3e721e925c607485a092cb29fc1f38bc491cb28b456a88e514f5251e35286a7251d24ee7a587829253005c93348ff944e29d45fc8ab090df005400b916c906f13ac856482d8fb21e1a414c6150c1a066c6c0480d86562022400cab1015a289a235c46b15491d7e74b8ae68e7705d439d8b3a8eab01d46c24753855a0e9239dcefd18d11b6640d80fe8d9f04640f981d48bbf347c03c4493813602642de860c88df0ccc52e446b8f622a8a229cebd15b50f7e196884a86f74cc4425870d065b118489840ff903203fa145c8810eb635e210dc5330981070e03b864321b503fe40e806881fb122c1cf83a705c24c22034d30b00d2070a047c829146101a698580fd0bb203fc44087590aca20e4145821b00d248cc349808e85170cb434b81c50dd5086e98580fd0bb203fc3ac8881107215941bd8bfd0d26421410d87590516203a1bdc7591f521a4c34b92ca865b39ec76b841084370dec0a38fe50c86181c83840ff84360cb496180ff04360cb407e875308d50cb6196930a84370f7c07f930b08a6086c1e8907b15de363c32184e316b64024017927288a703fc07e875308a611ae387870d046608ec230927e88a7401c4d243df81fe4c2c07e85d90ebe0dd441c92c510fa0f7c1968cde87bf03fc98580fd0bb24b143af8375107221f466f930b134a190c27193ab23e503fe07f83e526162bc4296832da0f20cb21bccabd14d202b4519432d88224ba42dc936284c30f7c58240ff81fe098498580fd08a6492489583df10520fcc05689d684c3098404b809b01fe03f4985832d06f22bbc9228bdb0cd2337c15b839f056e11ac321897088d7251484f809308d636b46d543798bb21d7c0288d7906f24214370908c865b4d649854261a61603f4130845301fe0cb466f43df87e64b5a196d30b01fa098422980ff09264a3c34984e9128a365c274930b0d262782130c0ff01fa4c2c9ac826104be337c249928f0d2625141968d2b057211ac106432d8d264dbc9394261a6161d7c0288d7906f2177c19683df24fa0982229c5d910fa191442383d52262157c7e540ff81fe4c2c9ac80fd0ea611ba07fc45301fa1d4c367809702361b640ba80c901fe31e236cc0970136349c0498251045a493a367c0fd2616114c9ac87530d9e300c34989450da32fc423f845701291b3e9ac869702e624a2249c69726bd114e98580fd08a61d4c9ac846f88de2804387446f8e1e11ae4d1897888a71d4c98585d900a235e41bc887d08a6025c84686cf128a04749144453865a09841168d3517620a7207ed30b01fa070a13bc29f062104d66198ade81fb114c9858f1d110211bc09a80fd04ee1f24184830f073e41ec2b186430eaa19a42354277a616)) (q (ReplayFast.packedGroup 6 0x11fa2dbc6a108fe126432585b7209a175c4a1935309c63b6406585579bee155c434494390be1f7a23fc47f09323d5c6cb447f893211fc231894308be337c437c64b1db111fe23f886f141e207c4f14c9d931a444a507ccdf0932250c585847f0c96399c82680cb20c2364a4a1ca0f0932250c2318cde941f12644a1846308fe4a0c32583fb133e171440f90d723f620024a1c86f0932250c23f8e1313c704c43864943a646250a4e9c533087642ca4a1c86f0932183c5078cde8d6b01d426f809102ed12e68f58f4488ff21bc4e989e309723b5c35a849908c6444c324823b079a35e45e7847f21e2402400c859523891ad643789e313a612642318ed7097218343078173128601dc1e68bcf08fe1ad24a1d16f12852f3e2038bd293c7278c66f4bc39f5641724f1cbcf13a712644e9846313c61684065886f1d7a2f0c82983331939278e43789d31dae12642318ebd0c96444c5d8847f161a1c4c3ab89a305c6278a5d8c4990b8a175c00d8bb088ff026c24c846308fe1c3411882ad23dd2f0e5e18ed799a6126275ec60f167605b425d4d79881205cc7eb49d3a64621bc66f84991676274c899486f89323af423186691dae185c325886f161635e42a5915d201f31cc56c4d798c0e19248898499180635e41e68c790b2a403a793cda7019121be4378ed70c96185c24c8f271d79403e35386a5138a005c8e24f2799a64b1c577486f9dae192c35386a519e621ba76bcebd1dae1a8479384991dca175c23185a30196403a825c57322d61ff480a500f8ffe361c3c58ad5156e1ff45164f278932118c8304ed79d7a126423185a301963b5c40f900f20ca3c9c53b500f9d7a126423185a31dca175c735861320963b5c807506598ce4752825c6a70d4a12644e2801513a613ba807c49908c6168c77285d71cd6101c6b3cd6707413ffe83d90089b27366c3ff8df71b26448a7a1c43b1b49364e3c48d9289ff13fc27c86bc9a972bdc3778ae499cb1af456c4b43890610f2593c81f19e120065dc88008ec71d8c02984c493a701d422f84ba911303a42cec5d70b3921a652d8a570ffa286224cc8690932207c40c88890c822da458e909f0c1a138c4e987c50482392c5a1904b21764ae24e9c49910d22224320909f16d2207c4e98b271a9604c467286411a961264434860d09c6427c58e8b691e861f7485d4f438932190458e8869213e361400a92989a971264434860d09c64afc4d24ce58bd205c47818090964f22244348b27103e04c46c28d4a964f21a444484990c822c745b4881f0636464a4e9c4991112190458e88690c1a138c2b4909f1b0a2da44e9809711b217a40b890ef01220abc9ba49d390d2222432089d3209612624e9c8890932190458e831b13a63ffa444c8690932207c40c88890f8a09048078ce5164e3d0c1b2870d24c635b438787811ff609a485d8990964f026472591130c923a442b3880905b20b8416f8b27195202427a1cce51112403c24c87c510d2412c889906510533a4404d84e9105202543c180ef1c5b26449784ce5893222243e2881f103209048078e2d10d2339404c8e4b222619242b38f430f0138b61b28e2d0e1e1e044048991064e268a672cce509322224807906521962c72832c889201e1264434846d0f8a412c30b91131d2238149c18498a097427c99d828899cb1264444846d19c9403e24c8869196d3ffe434849902760c6c8d98b1f25ed392e3bf909f2136183a6a5caeb14be29dc5778f271956083c3cd870f15b9222640f888913a2207c43481310932192c617860f213e18346a584e31afb21749a24889893221a409d8b1f1c962064444849910d204ec58f881f1afa1f6c776c8d919d935f624c8869103e21c42048d7d19d92c7e3258b1e9c97206440f886909320c6c09887dd012e352c444907910e1352e3258357213e4cec2328d4b0e1d38e630293969c630a7c9d64955902a0e3a434ce3904b6207c577849910321a8434a86a50f8a09047ff8e4b10d21a9c6768ad1201e38c4334876b0bd62d4c8708093016203bc2cf85e71dda291453b83b107ce0cec6e4824912aa0ee4174838ca01f207c24c88190d2a38e435287c504823ffc0174e3189321a9434a8e390f8a207c40c82411ffe096c35086a70cd221a40178e30a01b0c4c2114e318bd625ec4e089ff151a2acc5688a5f15de29dc7938ced16a643840498c171e6638c405882d5182a233488f888a9c97126435286951c721f1440f881904823ffc35086a70e8e16ec7254fffa226192430285671f531e0c7a1c2d910113bf688986051b8d3bb607a926b13ca48f411c84689c733b5c40f849910d22742501d0f50aae3b524e8caeb1f5229da434c6a70d4a16ee18d8cec8933208443485bb0c8218346c2881f093204c44e88a0d140638e42b1855d19de2ef403c926327c1280e5778a771dda25fc5018e5d15e53bb65778a770f16394e55b8d9397f228b24e8c49910d216ec320860d16d2364c43c8e390aba33bc4e887d321ce1b9c2ea8f429b2716ec6c284990d66207c2c085eb1ca617546c98a7715de280c5798a610f4641943d092609ca719047c192830b35126640f8ae9103e21a42dd8d850932364e6c98aee89332da40b986410c1a21e471c85630aba13bc2de8407093138e643c8b690c82484c37485d51b45339640f8aee931b08ec38a4849903e) (ReplayFast.packedGroup 6 0xc9414a880882ab0554069811b0d4a1a9c00a9113064a12643e988190646217c40344b384aa11be028829686471d0c12042b3896620220aac0d30d4a1a9c08d8015093208f422f91af02d601e419281551ce61f4c6db937a847b046c069849905661d3c11e8c9d029108f624c811b0566034c3a786a50d4e00543e9866904b608f430b911319e60c9440485412546339211ec0d309321d3c3e9801d003605542d1935309de1c5403b856105e208f2159c11b0d421264159814901de2c2c3038f268567034c35286a7023600541598cf30c2e19a412d8499073a09f2159c6a502361a9c00a81550d42126408d888901a6096c2d180cb0229055600e80d304b605d45ad840707421d54277411b8d4e1a94069825b0932055423192cf0932055422f845508c6046c35386a50d4219a4069825b0fa6024c7ff92830566185c3269113064a02744048ff71b2212cc68e827c85671a94353849908be11540498fff250620648d7912f17561fec1af822b0701055608d86a70d4a034c24c8819177a05544e28c89002e01144dd895105660904262856100f2263435286a701a6096c19142b38f961d0c390415581a61264667811b09322c2c33480d304b6055430b8cf304f90a562a0841319c909f68ae8413201d055608d85a309322c2c35080d304b636d208ac11511fd046e35386a501a6096c24c811b08c64b3c24c811b08aa118c40c80d304b61a84049827d0c2e193488986070b3205547fb82b306fe3604128c3250eba0944114829482ab101c0aa427d823646bc0ab849908aa024c069846304b61a8413e846f08ff42d46bd8413193e2002237d1af1cd6034c3e984990d4e1a9412d900902da0f8c19283fb9b6e167a13ec11b235e126422a80931ce6175c13e937a8567175c6c8814f1a3a01441be427d8932175c06987d30d4e1a94350825b1032101c804816d05660f8c7fb80fd013a0c94128880906fa12cc846411b8d4e1a9433480d304b6126408d89c50ae640fc00b8951008a26ec3c883590e9e13142a0856109de1af430b86130976065c2d1411b81a61264667849901a6046c40f881904821a84889825b08de207c19287d30c2e360423f837f07f6091c13e841307ca2f122abd29f06fa053a23fd0b50bae168406593df195d11be679811a87f745c42b5427d852a26bc188426988de32ba08dc6a10932166c25d85a30bae032c7f6819718f2155a08acd870f221ffa069c0d30d2a12645b485d1022a03147c1411588fe034c34a86410c1a138c24c8f571b0a2da484f8b1d0ba24de40e08d7d0dcd034e23f84990236117c06988e5103e2364077886f07f604c41348829013205c413e860f2636032430b8593022a275c41b8052905300546c187db1052444a134c4990236117c46c847f11ca09a246cc4990236118c472881f01a6117c22a847f236621bc4b2897111b2024413e82af045e47dc4f4937692e3046c06989650932118c23f845f10de46cc947496588fe126422a91b3012e4e4a472c0d30932046c22f847f0d421a9435388e501de00543ee8efd2236369c064860b02d6371c03c48e58d4e1a9406984990236117c231886f251e11fc24c811b08aa1a9c352939281a7046c40f849908c6034c8b0486382223252134cc7d270609a21fdc31b0b75034e06988630036126408d846308fe2064325860f119e2ed488d8f77018a207c1fd85c5096e25c23f9c72d1491034e08d849908c611fc35288630d4e005418d87f30d42034c47288010f362592069c499023611fc35288630d4e005422f80d3223638e403c47f388fe1a9443186a7002a0c6c35086690036046c24c88190c96446c40f90b508c6192c425809d075225c43f984b7069e032c1fd47f394c6296c3f98a1892e30dfc42583a904860a6452f89c314ed218e24c811b10c6207c4b8427d84fa09a24b8c46322c1218e24c811b10c6117c22a847f0c9630bc3078d7d12e1270e6758801156608745fc8a1692e3218c325860f0236126422f925f12e120064008a5c92e301e458f8176928f1a9c35280170fba270a431c47f02361264231845510c61a9c3529393128d218e350849908fe046c40f86a70d4a250c43189710fba33b24b8c455216a4e448b5901512f22ce2431c64b093211fc22a881f0d4e1a9435085d71086027443189d7214600fa41bc23519520ea461e47639b3e29fa2ddd1b311b200521cec5d712e1046e1ce881f023604c438685bb103e192c8b0456b957628c46a68a66823711fc1ce85bb103e046c32591b31dd9046e23f881f0c92126404d809706361f742b581310ec620dc00e88210efe046c24a86091402130241bc47f0136025c18d87dd106e4e42507c37f05291d8e09884990bae168426080e9106e208424a45bb873a11fc24c8b1d0c1a183c27185bb225e2ef40a48e670b46032c3b189e3103e3b644e849e382e6412a3b1c097063605da2ddc39d0b6f12e424c439d88fe16ec1ce86050b6e46fc38987dd23a116de2db839d0c0a444c23f9397128d0e762dd85b70d4211fc24c881f073a44bc5de81490b464d4c27584e321223d0c03c91550d4e1a9423f849910321d8c96d8093055638821cec5bb0b6e1a9c35289e3207e43d476a8e830739278e23f87dd0b76168c9a984e309d61a9c352939101da2f2a434d0b510d237dc7e08d868b771a9c352881f0b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40fc00b89bb1b4a052480a80f50bae269c0a64149802e26ec88a8c7303c61b042a084c5210a20f48068db68237010406981490082031c40c849901a60c8c7bd87c510be1aec07b8bbd0b3e12bc40240c78082034c08d80c70293444c30282f48237126440c80d30d4e1a9419180410f8a046a063c6a70932034c02080c708aa05540f8825b02a21a840a4849901a601047bd8bca82ab446c08a415189321a9c352881901a60c8c02087c50636046e88a8cec818f1a9c35288190932034c19180410f8a096c063811b2226251c8df8605195a0bd43c18c89207e26ec4c882d9052e4d3a08dc0c70d4e1a9450180d3093201047bd811b179505261ee8869019606a430593948237010406386a701a6168c9a980ed09d604568708092818f1a9c35286691032126406983230082096c18d92f30b7627142b989bb008a131426385410bae306c80a4041818e045432691130c9212640a484550b3200fc069825b08c6185c25d80c7022a193488986490932052422a8599007e2064069825b064601043e58d4515dd01060638115222612640a485991032034c19180410ab6460c40440418236031c08a864d2226192424c814908aa166401f881901a60c8c8598041012e207c0b881c101222534117936722920d8a020c4551816166432491130c9a07bc4ca8d1d064a0aca01fc499103241ec8788c031af20d7c11a822f02ea07bc1c0803f008234720a4c1152226031c40c849901a60c8c4c680d304b6052424c80c71616045430b84ba829312640638b0b022a1924889811b1032034c191825b20f635e45e7856b131a05243e8907b179e05242ad815121e20b7c40441518b2a09f426541499ffe495a08ac0c70236206424c80d306461834307912f022a0524941859f096e207c9418cef0132126422f846301a620640a8838106be26fc5d5415199de026c04c815102d6490411587fa82a301e40bb82350652006c58b41499032031c24c811b0c1a045467780d30ab64d8422f8323254a47b483d822f19aa449208ac0c7093244bc08d860f1032034c191825b0b46399c06581490fa61f444f181148293031c2d180cb0932399c897881901a60c8c12d8149022b1c3408a41498236031c24c8bbd029244bc306881901a60c8c0a8855b0926136c2998095098a01e483d822f055a014c19482e482a3183c0b985a301961264733912f02a2101c82541518c1e05cc2d180cb0932399c0a4912f0c1a034c40f904b1786054483d80530ac247fc26241519f562f0c193930d077641ea08ec55b100903e60288d1c818f047424c80c708c6054430b80f902a2031c2c9864d0c2e0474941849908aa118c08d881901a60c8c12d8d8100a2055404c855b0aae39dc2644155a166302c2ab81c11a3905460a884990236031c410860f02ae0474231847f01a5054624c80c7023a4a0c4cf411d8932031c22a84630236034c12d811d26c21f4c3e886150e7605cc494411d8932031c22f84631032034c12d811b0646055432691130b3212f408e8557104205441f2881f0479054640c849908be12f4889861708aa118c069832304b6251440f81512656156c66a85bc82a30dfc04982510b790476069882102a204720aac11b0932031c231843f1032034c12d83230c1a183c6778533103e05cc0b6855b104246d40aa8e6b04360f9411ed17125ad086e8f692a5055a034c24c839f05c20fea0aac5d70aae1324065805115de486488c86d304d1031e40c849901a60c8c38680c702aa185c10d80f981a6096c25d40c79032126406983230e1a12640aa86490c9a185c10d80c702362064069832304b603e404c881f1b0208f4069815504b6185c10d811b1042125421d861502ae104c6bd40f98932175c069899501f20e74856447f84b611fa10dc21b1032034c24c83231619086e063811b10321264069832304b6086c2db864d104215ac3aa87d10d9e4caa3aac8190932034c191811b0b6e15ac10d8649018e096c25e87548ad7034c12d8499176215aa3aad1130c2e0c8c995855b19aa014c26284870b7b341c69a8aee8b6f031c08d80d304b618343078b3b02e616dc29b932a8b6f126406988190646046c063860f02da05cc59d860d0436096c995855b09b614cc03c84c504fb3354029421b818e046c40c849901a60c8c2eb821b0c9215ac25e827c8ad71cec0ba80f90c2909f608d80d30932206419180c70bae086c326825b04f912f60b9840920e109f62eb81ef2656156c265805104fa20841be80cb023a053a13ec26919b2299c8158b4c843718343078b3b02e616f407c801709de01144dd85611b2903e62ad821a818f2064069825b0236126404d809702aa185c32680f9097a007406390b324b6155c410827d1c263eba2abc1ef0bae155a25ec8190932034c191870d10321264069832302aa025c08d80f9215a19340bb89d30c2e096c6c0823d0977208413ed15d08261d8a11ec5d71f6903e6069815522260c9432686170fa6206424c832304b6207c203870d179e0ea41858809047a0dfc07c84bd053a341a11ec5d70b42032c9ef826882ab16dc08dc49901a6046c35286a7002a08f43e98e73097633cc30b84630cd2096c0aa827c8977117c8d78b5b26f605ac14ac079064a36da0aac11b02aa2064069825b093208f423186a50d4e00543e98669064644bc30b911319e6) (q (ReplayFast.packedGroup 6 0x420a257cced02e610245f9864f0c1d1266457888b0216148a164cf1b05920e3224ac03d007200c44d8449382c223443c48cc689171cc43998a3888ff113462d858d041e10ee0658f00882711342c643fb8dde4b7a1eec3bb15f61fcc57043bb8e523e4c525439d8f122a3a17fc2ff15f62b843958a9085ff0bfc3938a9287172a4c2268ae2840f2064103437b86760cc61d8916486130f9c53942ff8e4a382217ac81f1565081e40f820705672084559429b86761bf2103c81f053600fc1038fc88537207c01f8207013600cc18d829b04820acc17a870d19de143c99642f58136488c30642b386364f8214dc207103e0c6c2df42898e1e08dc03c427d8cee4122103c033103e081c3e9824104f9081e40f8033040e04c414482b305362baa159c09701361f746b693830bca42ec17f429b807e207c0f88207254e2b442b782e712f627fc4e08ae914ee034e1f3833b1a020db440b810b021a1bd437b8c2711ce2c54127854901a50a2640f8aeb0bd60b9c01f881f03e2081c0198131254e2c245688289039315bc7b289ff14ee2b746ef83e706762fe4680836d1452091c086810b039216bc159854908ea14947e987f5151a2914189805106e60a6a159cb8d04d22c52144cb8d0275086e3f78ce8827742d42b789ff15a229dc52f83e71a02128c74584bf039204ec2d74207903e2bb440f82b3040e2bac3988733151a0a2452242078566101c0198207061242043d781f1063615bc40f8b8d1eca086c17389ff15d22b445758a5f0cee19cc7838295151a0a245228fd30f1e36f214ac78d25fd086e40f81f10ade3d9415984070066081c18490810f5e0c6c2d78ad115d6297c19984a31fe22ba45c682e704360a245228e291b7a3f4a103c7df080e0c6c04d873b052a21041ea83d31f5647b488387130126081c245822d06610ace40f831b258509f643a8cf504f90a565e18bcf16590a263ab837a84fb1f4c43a887084d340cc12841c98ce619dc2b78b8d1eca40cc7b088a9162a22bc469816103920cec6e4827717f209a460a4277875a1074163838a84d322a446080650c56162c76080df03ee305a128cf6118ea22441d6841c839329ec53a8ddf1e8d01061d68890806700cc35286a7247d00ce01f881f008200cc18d8fc8808300cc23681f1103e010457586a1156619a4019831b274a29dc56886691fe231bc5c687dd05ce0f9c19d8dc90216043409d84c314bd04ee01e83ab20b23c6c0098c291d41010633486a11e462aca019c8190d42207c559881f007e00cc7e4803f0cd204ec3e9881f048200cc43a88fd008215bc09aca5f14ee0cd4802926e80832a7471e8804806700fc09d80410066207c12086a104a22ad491b8abb181e295c84986a70d4a347c9318fff24fd00ce01f813b026a23f435082e70cd200cc4b589b1155e2a1491b8abb107e1afc1e181db0a8900ce0f88135027623f440f87e90cd22ba45688f2315de18b401986bd18aa13fc67f879918b104d640f803f04d22a8409a81c91f5d04d6134813b103e09043e98875100e0c9c802813484d300fc09d80410d4209a4128c13b04a200fc020881f1542090412dc25b15a109a69878a5684b72e54577425182763a5c020c4070082313211eccff1e4505de3779082826b00fc0bb823d0d4242d41be8251026a096c52e9285144d096e37790cf1bfd094602b86a1007e178435386a5211a07bc0ca819d00ea06848ab86131d76364211eca7d14f229d453590b10dde316a0bbcc5314d904ee40c881f007e04ec9538afb15ea217c3ef922a82771a8440f8ab302ee1a8440f813b007e19a411e8aa10ade2bac39187310e662a34522823926d20dcc02892d4847b207c574881f15d61a8440f81f10cd24e940bb813b05ce08f424b856f068a2b449b48ff104a215243d98fd30fea291418982390eae0dcc7df42518ade16c4085810d18ba3d947918b15168e22f45ac80df08f22d2c2c6423d8ade3c8c2d88ad1021a086e7f88a8d1cae11d48c741f1903e046a0bbc81f2585055640f916282a3340c53941498dde30c209dc81f15d61a8440f8ab30276207c01f8aa10ade2b443348b8d1e463d9452f8f0715d219a463785eb0ade29dc1d583351bde0d3c21886f701aa224c46881b50b0904ee40f8ae9103e1e2c4a18aee823700fc5504115862609da069c7b31fa5031e546873115d5010659686070d8900fe24c80d3007e1a5443c8c86807f00fc88980d300821f143268e91195a045412d80c702a204ec04883e10f02264465440c7807e034c0208617018e096c08d881f1f5d04ee02088190932034c19180c7022a00fc08d825b0f8a444c09d8e910c2e381209dc55b09d23ea201fc041018e034c3e28e4b022a2c7424c8155225e40546c18017213e2064022882122d6096c81f88f9006a23bc2b983230292078c01f90f51c0a3d5477d8631011a22441f48ef4807f12640aa912f0082031c0698115163a427c410860f1ef604ec0b689e3019600fa0aac041163a045406380d30f8a392c76a825b207e183c0ab815121ea25e491841518082031c08dccb701a5045624c80d300823dec08a864d1795045624c811b01a6031c3078041213e1f1418d809724b63dec2cf829502d6045208dc0410636025c14480c78d4e1a94350866910321264069832300821f1412d80c70236271488a8f630ae6) (ReplayFast.packedGroup 6 0x1322437c74512c121b603b8dcc90d317643ac8fe890bf1cf4390485d8ba23d722bcc5790dea205a41bc7af21bd20a63e190de8913172424485c09003175476e47ff8ca634b23fdcaab0c5a2c123f9d045067629fa3e9c0d90b151f46287836323a6166433041a1a10a02646e186e30dd606840f64787982a3f3c1f78333067a0dc41258fd484ff069c13f4773834e1c4c13fc50f087209fc03c458593e600cc50943478ae226242c482d7031e140460a889900ce230448389370ee61e1c06f83470b0a16dc40b4787801202dc66d47738ae21624280844d08821ea42c280df016e02d440b877322a516162c48501166216144454763801202d48a98fa10a3f147c26a475583c20614211473b8ba63e0a394c2a3071901061d7804086f72b342bb837a8e4f28945fc8a728da736c458246d1955e2aec30e8aac8d9f2abc30b8abb0c3a2ab45048b3b13351b166a090a08d772abc2b78a9c8d733ac401986948d6b0e941cf81cb1cf51a5634a851315311abe1f98fdc8d57372497183708d4f362c55646a5952a113457246a18ac6373234cc2331cfd1a562898d208cef28846398aae8c1715b46e4460781360caa0f7c19f038207ba2f4cfdf14d117968888c2114c516fe80885bd8f3a2cd20efc61f03bd16ee5928acb15b2186455444858d3212122dbd0111e7916167e383370f5215ae37b88168aaf107420f8315163515560e885328a8b2aac758858c8a83120c22b84c48a671aac01986ae805b00cc01645138ae215bc55644d7a3962b32261cc6519421af421f8554897f14c429e86ea897b118c69c44bb86560bf4180839e896f206c98544998ae22b3224ac6591f5911b61e88bcd0db10dee35985a71b96317218dc24f11ce23ac61380890af219cc23b85ae84831c4c11d823321ee142403c420790fe419a0fac1b11d4504c6555918515cd03f632591e68067206407e91b301fa07d410380330d2a207c120813115d61f14438827d0bd24be213eccbf100d081e07e82070482207c13e4241840e09020fac0fd236607d2150c019184907d6019887710f203f4120881f054207d457e42a1806621dc120827d8bd61dac577827d067629da13eca7707620f9c3d18d011876027c1c6838f03fa02ec17442598a02140c63242418636207c776420b835a060478940fd841603f440f80330d2a29dc1f3837a81fb03f440f8ae881fb03f410582a10f16207c12c8ced15d600cc120827c88171e5c3cc88a68767006400a801712a10b063ba838c8543207c574881f006621e4575878b041509f62ae87d1100909660198695081205cc5f986430c1d093618f824b1e26108207ec0330d2a03f4105824d103e04c441d89d10fa633d4438424d81fa00cc34a840710e21f4c105881f1bd5082e40f8aef040f3d6401941f594f60f9c019869506f629ea07ec81f006621dc43c89d110ba081c20380330d2a21dc4a280fd262200cc34a90f3041634fa07ec40700661a5443b8945013607d41058d3f0b72024c7d5823301f9082e1718bce840f00cc43c887719bd07d620380330d2a025c04d924f012634fc5e782a9141507c6152838c83931d3c2b34033903200ca061d1d3018505c600a90b3215a005435a84ee80672084019403f86664092019c2a1007e00cc40f92a6827721b42c440d38f4632d48394033807e00cc150881f1f91021e10582588067034c8d982f501a600cc150803f02e21f5409880870e1e4784386843f08c24404550408781a600cc23681710faa2c2415081f1092a04c43b585eb171a2b4453b833b0ade09f41f38d011ec240cc5758add1bbe04ec043824d03ea0b0209dcaeb039204ea0facb8d09ae1e7c71241f1807e1f5455041718542034c103803302e207c440f813125720a840698033040e3fe424a8615099a0f9453b8dc908da2bac5c68207081606ac2f588610582472c126813a82e317ac01f82a101a600cc40f846d0efe04c4275820719da06ac438817103ea2a8495c84cd092a0b065c689ff15a229dc57583e715ba40cc2b78ddf05821bc42238c65086a4c0c23b8c7485830cec1b6810b112a096c469816104ed05c604888cf02e2185c420878113222a8462a80cb01920d8c0808111216a30ec16042a181a600cc150886b076613a4982878687670a8420483b28543034c8d982a10066034c9af83b3840e48fa150c03301a61f7c6cc8861229d096e4538c15112612640858fba8237222c4498c1511a20a841d981610725034e40f8ab301a612dc40f8aeb0482046c12d93e0896f034c40f8fda895f1fa466f432f819649aa0aac2db0579034e40f80d315d904d611c837306b9034e40f8ab301a6207c0aa80330262046c2b78aeb10ea23f409a4155903e034c7888aea81a7207c574881f007e17ac0aa8ab3154215bc568897b13fe270453b83e70676420c37a86f701a6020c1518fbb20660e540858de902c1055640f8ab3095e207c0aa803f15422edc30b8f51065d12be40f803302aa081c25b87310e662a3452284bb095d12de40f803302aa046c56884950df6081c2578513096e12f452f851320663dd45c6856f04fa0ccc7fe829520b21e344488c7500ce2c543fa84212606241c12686b924ee30da25ec56f097a4aac52f44bd9eea2e342b7827d07de2c543c68e0e896f207c08d8a5f066612da25dc75726622cec36844b78eda))) (q (q (ReplayFast.packedGroup 6 0x2af456d86171a1a2cb45558acd1b96130a0f3c0751f5a20c20cac1231109052e282877e82471d143e1814b024606542b18808832b052c43f8b050e8a1f0c41181950dae1b3436e855d0aca1e043bf81e71c96427c851860f25020054155807883cf2b34653870d0b362aac0988623235106560a581230e8a330a091c87f160a200c194832702461b6c36f827500f2079c0f5819f032a10445198823157a042479b83a1150109d619383290e8a1f0c50989d5131e01d48de8acd104635b43bf8abd15ce141c26e85770b36005455581e90c46162c51987a721b2036405b91a9067a4002091c32706521f0c47780790246359400a412386521f0c47791bd159a01e43a28099024621bc23888230efe2af428384e10aee123447c85b300a23f82091c3290f8623bc8de8acd00f2094c13c827504f61dfc2708123008523e62388abd091a15dc26585db1fc216ca091c247160a208c55e812306c2032c07780d7155523be1948b050f8601d447c8099120e05943bf88ef048e09e413a907d21d229a45668ca706660f047fe83e520e2303c7968623155523be477886e920f0c4c47f48f986262c1447c88ff9b822a0247cc327002a35dc566841100ea2c143e18dab0efe43b4273886f008609e413a816920fa39fc8388d6714d243fc175c4fb1555052e3a287c311f20c9c0a582eb0029052e47c83290f861d1447e814b10de23bc3bf48fd8ac620120a5c8f906521d143e1827904ea052c32d87810efe20144268e2f0a0a44c20a5c313160a370447e8a80824729a42f4812301960404084814b146523f658281ab01321f0c50989d5131e1dfc402850500f205fc411907d1cfe43a455e8a6915ce2b3427685770666303c3d38fc7084a189c12d48f98e8a1f0c40348efa1d243b2473c21d11cb0ccc64948d99556188c56648bd8f9e1f3400a488994ee2fe45144873953e1c94552486588de283a41ac33b14dd20ce07b807890571744772457397b616a46e9446d8bb6014444444279ee23f2a1d9c74317f50e7607a83598baa3db21abc217000e25641a6818f1bf50aee6138eb9084e1632150c85305f6215a10ac7571619070e421870d01f7143c5f340c39eb628fa022c81d008a206c559404581f601140618b6f07a203bc654835f047620d4686859e808b0f440228b6f10fa21cc2368dcb054208541af8e5107420f940e1421590562dba07dcb6f10fa21cc2368dcb018621ec02283d1042a0f9407d82a1959a32ec51942158186006c1e88b93018a328c4ba40fb9b9603ec0e1c6950386317451241c380de288c87c8a9a81f7007400d80ef195225d403b82db18061ad40b78411013613b43c186c701f627f45638171997628b209fc5770bf903ee5158cbb1589030e5db8b6f008a0f4409f89810186343416d93188187030c10482db01f6069464240fb81f601e41af89750a1e20cc386413f8c961b62022c3d1108a0f441bb835f01e23fcc36c80e700420d7410482db10e6011404b82bd042a01e404c887b09c2313c3bf404582f231e48e0402187a2008201ac617176d008689b9080803336cc7328e80802f0e74545401590ca213c67680170032005447c88ef006a008481f83f300e2215c0b888bd1daa19a4411857322d619fc4908045076610440e14045804240fc00a8c89002e006467683f310ae2f943d7882322d61a240228721027e3bcc04f810511f223bc01a903d20ae0a8460a87390f4a24f20b8c019002a005c4968021207e33b402288f911de00d46448855173e215c3d786690e42208c8b586750cfe1a242b9892105763b540b8876b0676356c59c88af127e40540698a0d132d0aee00c8015002e24b4010903f19da04fc1a28f790e724d3a010c84f19da005c00c801507e62364010835917ca1ebc4118781082245ac0378921262246ec770899080432f9400b8019002a0d5c4cb82bb129233b446c8c8907e604fc779884f008a23e401a87af0e42208c208874322d6008403790330f6e24848dd93b51dc219d4344892d0c162fe412643578df6236467680151912005c00c83f3109e01145f288230f5e45ac390806f082224848dd864b276a3b843348f7685771bec46c8ced002a005c00c83f3109e125c15d899717ca1ebc411841122d601bc3bf892109c63d2c9da8ee10cd20d5a15dc44d165e23646768015002e00641f9884f104610448b5806f18ca1e043bf89210c2e138c4258ee10575236600a8017003233b41f983b317ca1ec4150882322d601bc5cc89211f3615ca27fc4ff0b11125643b8b7b092a2112467c87720d504fe09f8865a47e45f23f1c2171c9e205a134c10b063504fe1f98865076609a481f88bd0ae6213c00b8019002a23e4477803510ae19a40388ed50fc633b4411916b082201bc09f89210387070c4d2486587e640f415087e3919e33b2134cced109e10441f988bd0ae6006400b8015119e00843f1874b0e7e25245978269207a0eca134c019002e0054391884f08220fcc47c88ef006a208c8b5902700de248432288650f7246ec9da8ee10cd21a244968f77162a374c4cb85ad1ece09a2432c019002e005458c8c9b125a19a449947e3909e005c00c8015008a322439087af0fc6208c58c8c9b22d624b4334867f229e219449048cf802e006400a804519121d146528720917b2f6c33a916b104633b2444c5650eba) (ReplayFast.packedGroup 6 0x35d4214872b09492f2e1f98b9f178a2ec468b8bca979b20ec40f920f17be2f2e4119196978b1e943cb8ade978720f420e4bbd917a2eb4390453b8a7620121a3c623068d15ae19e856a976b22f44044bb197622b7c3d38b2a97631e643c8935497571a24794469b8d3621c208ec7430239012e226872b10221c2410e821f042e396444e8c150a0613f42c884a501b6012a5ceca51216a0d3a4d7c9af0f012e2e199905487930f246aa883e96eb1a141fb88568e031c0480b4b6998aa1624598900296b71c3c088823b046609e25a6c67b25f92cee40d8a768a5f15a404c852f21c9080e10b82031f8d2ce63e288431f66196a59ac5031bb92cb629382ef115d240e22889030aa52c962b885fd0bf21d8c0af808509a92c7e11b865a963b18dc3e94b1b8c6a14046324b179d9e1e5c60a81ff20ae2152586c67b00461afa585c18f0b210d1e1a380d694730b5c80d4a17867203541a8420390222054101472991d6093a1c2c33b1126309c5a383850e51283e5a58450941b17542cf8edd01d116de7458b9c8007000c2db4207806632c20bec655040d01a6019806881df1f543bf407581de01d20b4c16900e9058e0b1807482df05bc03a40e581ca01d2074c0e900e9039e073807482eb05d403a40c5818a01d2058c0b100e9007600e817c82f300740bc4119803a046200dc01b02f1282e50f8a23131228c2504ca371c0229ea501c619249528062b88f5e93cf1a0499249e395962b643358aba93af032c06b49d387e62c124e2ca451e7629da4e1cad903c628c213cc65704f126fe119820c87f30fe455046df8ff62b6a2dcc5b90dbd05ae0b5807493772fb4075835e934f08b49cd49a58ade2e5a4cfc457186512162e4848480430694686864b01de0b6c01049978b4e1acc335899723f9266e0c581930d7d265e0198ac6932b032c7ec498d956e2bfc888806e9303025c260497990362baa4bac0f5201525960f086c090f722f439047dd87e629a23edc1a305c60d6c1ed474d8b36119489944c5a24e210a1bdc7db0fba0052188c4c51555011640c8965062201141bd8acd12a220749488741955a2e6455f437b86220dec3a0929115e21a5666b8ad08b4b2af42bb8acc86cb3dbc5554311903a0c442d2837b0e821d6c3a68fbc86230dec3a08aa110f6210c30b837b0eb2259434a874d06ca26a45458a53150a279c199831086cb0dec3a0874d15ba21ec421861712ca0d924b8ca6915ce37b4540496586f61d0443d8961985e03fa2d2c87b0b4a21124a8c3ed14e125360378a568193032403a494b95020cd4534449989322aaa1bdc87b1086252c32c865d06f5252e40e881b103221ec4218845034e01e489882e10d5e201c3d784b70c8a0b3442d8ab30cfe2b0a3a6c74d10f6070a07dc0fb108525263a78d1e928f292451b8e41148d25165488a8f278e40f24a1c7132622090249ec03323b124ce92890df0a6e329a496ca571bb219d40198a6892530424256492181e23b6a483c45b00f123fe43f865b22ee373247cc65b16f509063e8884a801f2dbc4218845001e069c12040eb81d601d2477cc091b991a7625391c88d371a6c34e48638a7a14ca418cb450a1e3c5234ec69d0029038e096812f0166038a401c7c70f92005236fd0e91cf91b764a5835112b20d4c19c83bf20011b6e379824e8db343547678b8a8c1701bc55b45ab8f0214dc3c245a5a26221ec5ba4019863e1cd400c44c58c322b32261c3490b1d13061d2839f03961042237ca99183a2aaa1bdc37b10362b421bdc6d9103620645788cd715850c461888c5486cb11348d4431197c604ea141c409080e005213dcadb19822bfa13cc5d30246167c76e80ed81da01d213ac2b9074909a61b2871b21be1dfc3c08015237a4b7459d8d99034a422a12bc48303cf11542604195802a095c15a87d90621048e87e915e82231c3c386823b08ca01e204ac0f70cae167a048cac10e4a2b1a03ac09100e9024e0378d8b0b6501d604a80930029010e02187450f862014403831300ea2c1447f814b0f861d140218807065201e403a8b05064e0c4c402812315b61e043bf852b218e00540b2811107420ea41e781a3034e108c53481e3184628cc55585d710c6169496e8ca682230f940e781c5083a10841e081e314d228cc1b980f11a6d01d63e187450086201c194880502461dfc28290c700f2208c0f34043832a1f0c3bf81230e8a09a454b90c710123c3c1898329008601d413c8a6904ea44c4425819b20e2104404c811084f301d47d68ed923a60694141835e822301d413a91311ad604446cc8ae7194e1c3213aca810d5e33a2088c075226235ac4258d990c2e197c5668cf91555010e0ca87c30e8a048c3bf8269218e202419483131e1e208c55e878100f246f428484e109ba2b346e586a91096123400a8577075221bc1298e2f008616ac1cb842303ae075408892b684d3048c4118abd032a1f0c3c08adb0e8a079c1348a3300a209d419490df05b62a043578f2108dd09d655e877f00f246f42838505159a372c262857718fd09a63c0826910960b748de837a84d31dfc284807921be49c20f3cabd00e6079c519810904d2212c6868b2d1556372c637426980ea0f6489886af06f1079e0398075157a2b6c1318a1313aa263c02881e714d2128c13a884b075244c4540860b1e6e0044009826884eb)) (q (ReplayFast.packedGroup 6 0x1c140508df50b8a19d44f7442b9f123fd21a0c20513d62d3c691820f087e118c3878723014108161028cb886231bfc7c842058c46161403e807b00b20edc19a83fd069e343c91880d50b06058440b88d311e2081213dc4630ba2168201ec3b7066a0d3c0658c0d1f6e271c60f8263068a3b8c4d689bd04f626e401e81b31352118c2e8914684f71acc6228b61006626d20d9c737094103f62158ea681f310b42fc8f2309ea00346f140a98e662bfa04ec94f002900b62a4866d0d79006600c80a915fe2c143cd8ae70f461e8454b809d01f200b4386843f1c7647d2016c73d005903e636f8aab160a284c4c78acd093220fc2c483b1078a305445380d7119a24140dc842908a10276582879b15ce334c578401981522c145818aff15b6125c07c8ae7251203f4534801926221c4c56686d3181610fc648827b075216fc6e58a3315561f448d04019960a1e2c56d87310a9e284c4ea820f047208ec527831f19c6006413687af05f228cc1238311013a1b7c64886c30366149c0574311960a1e2c56d8a1313aa2b343698c910ce219b4057409d81ea125c3bf911309d2168c8d09269013a1c8457840fd960a0f045028b0507824c4460540f9a48e02a64438b0315fe2b6c05480f901fa2a5c18886fb06822aac09885bf09ad0d06443914d01f10c465408ae7001e472c57c87df159a2b9c2a783451426263c4ea8ccd0f1a1e3c7e980190eda1dbc519893d15560c4424c85bf102e180422083411bf924f64ef89928fbf472c566843f0b7e2aac4ef846522e916fe30c8f3481fb03e44438adb01fa16fc57387df15560c4424c8b4115e2384c57347df88c6277c2d18b91109916fe07c88870b7e453455545bf81522a0419d85be8eef19c450145bf81fa2b6c566861921b109fe379906c81fb24f407cc0a91502221c57f8a692516252c3ef8aab182e083c4b48845180e3424573877701fa2b6c1d5834f01f238ec6e540f9959a032c509898f13aa3cc42df8abd0b8a167c2d0861704fe343435f8c7305ba075c5198bf5022603e22dfc5771dd616fc40b4777952e221c56d80a914d24a2c4a587df15562a0457f8c17041e25a460388451a120eac1a780cb180a1ddc2d1904d0c2e09ec6488a330b8e372a602c59f0b4209fc234496995f202a49458aff22f2468c57847df95020eac60b834f01aa1f7c573896915e12f8e42281c30e26210c3b98757180925a610791a28fbf2a047458c1715fe284c4c789d50f3e085c4b48de11cf102a644387df098a12645558de101522bfc573858b184a2f8c05b86fc984b131455580dd18492f8e3ef84c515ce2f8c24c8aab0b16284c4c789d5184a1e7c09d8815066e40042c440a998522be44438de107062bfc509898f13aa210c3ef8c07108a070c0078acd155612641d491310e4629a42798b450a1e1624598858b0efe3c5438980dd0f5e1d5c10780a9069a0c7419b8c1a9853221c6f08aff098a2aac3ef849916de1624534858b01ba2cc456683831426263c4ea8845226213cc3c78c1b0dee3f12612cb6f14d1306e44c88a711a6224c21481b898171b4c41f8b04831719049b1412f8316063c0974bf5803e14da4fdc2e3034601e2436c9910136329a255c4ab029920e638791db0e1a329c23084570136264429b4231846201e2407c59f0b3603cc22c47e78e1e3f8c53447598e26117403a4665981e29a229bc7810f0a14dc27645d993f626f44bb917e8a7736b43f244bf90362b0c1f981a180de2aca0a3d3d5167505063ac88810aca21b40d085d90eb2220441c856502823f94371814703d2370c5fa8014828305043ac88810aca011440d80ff0cca01cc6e64141834217643ac88811072159425f85a102823fba25fc8810eb2207440d81a10bb220e42b2881908aa117c29d88690282051c39d91590dd612fc04d80970d6112fe40284bf09da203c3f382d90f0914ee29d8fe68343159444087590bb2014c40d881d0341302604d926897f734ec2d94bf3958e1ec45624017802e2a424ffc9c113fe25ec8bf4be788a62c6213dc27b152d2f3e3e18780979b111c3844bcb81d60322413c6fb104e36bc0218af0978b026c91a4baf878e0b547e64b8396ea22bc82b8fa286c339ac6b3429386c208ec5c1835e81c30384003829296a32d444efcd0d07ae277a5a8cbb1175e2d425d8c5a3175f119476c49df9a1a08ec1b18d0d047616643894241976e3434325823b04821c4a2a1c66d0c36150c35e49a180ee31c2191ca5f0646208c52b881f14d21f740374323976228d452c8bc5143204240198a69175e1ebc3ee89df12b62684850888f06e2205419f824705f22e5c68b85b3162a22bc2388c270e423ee452983230e7a298c52e831f206e16f25e2c82314ad2ec640d8a5e975f213c3ee8854933718a445349759102174c41c468b86e625d20f3c48103cd16c61fb9314870f19ac30e883f05ae15dc2d8899b0d7e3c2440b85fd035e02f460a8387232112963148d5c810345c441d808110364862040c83b0102207c907408187e6027c040426b86421082040c3f3178a2e7c040807b00fa2ec2040c3f305a62f146c787e9179a2ebc448891b04d6235c60a8927119a2f6c33483f3173e21547578bcb0106020481087bd05f20bbc40a833b067e0cf456f8371083a1084445815f020220f40f281250212465c34584890c02) (ReplayFast.packedGroup 6 0x43f47fa440b867629f205fc05900720cec58c8bdb07fa374c81090550a4e232404480bf017623cc40b840f072a0b2c7684403921e11e21f5ca3d0e662ada1dbcabb18aa2aa20dac38d072a06140da403b94761ccc5524039876e275401d803918590ede40f89c0876b1714795439390fa258207fc88101fe190439d85d30aca3f940ce8fca86830cf4994433180b231bc08589a510ae0a841b38f7e862310241cf83a102ca2ccc3bf416f925a296a0b2c2b9056205bc0b284e100f10bce864877e85e318d46ee42cd8b8a12f213cc9df0b4611947d68362814722f4178801480ff0404244407d82d201e203dcb45226101762ea915901e6048a02dc0f513d208d48ac405980f601f402d807f00b201740518432836f2d143bf41b388aa166a051c0a3103e284a052c70f014a498c38691db1072141c94d8d0d1db102962018d468147029405183f30841061e3e181618f02201c13e82fd0655030e413872515fd03069be8748817325f435f40a1814218a431388aa814320fc1e287a51155020e2e88ba6807b01e487e8ba4806f1c343878465045a08dc13c8078800700a44558935182a084472c80d5102e000c6004005868a02e401b8005188a1acc1db8335069e2d3c52782111c56271c4ea80290662028441f85030322226480e8923007a030431c86f51f1d001605c80c3006e2c0c1318161000a058413180b9006e2d3c01480a1076e0cd456d8b61107e0b542818899040a234c40b81870106001c0fc901282c30edc1da883e806f06cc0b083b7107e4a5418b82f3006d06ce1db883f04c60ed41db883f0a062d3c01480a1066a081440b83ed030f0edc41f8b4f1a1e48c40fc85f50105058606183b7107e140c5a782d500520cc40508335139a0fb4687923103f2061c4558899182a24d44918161102e17d472c808304c60d020b0c2d50dfe1dd43d440c1969e00a41db883f0a060b540508c1501720cd41a2803d102e311472c82cc81072d3c16a83b7107e140c0508029115623cc45388e11132234c19a82230f220afc0608161010606dc2054037876a001619a80a1169e00a41db883f0a06081440b82d5115623cc359834f0b063a940d985f5000a26b401b82be85e72d3c16a83b7107e140c014833101420cd44e383fd24620d3c1da901d05e6160c18841b3969e0b541db883f0a0600a405081b313350c462fa8ea485e70cd440b83fd0eea343a166c6b31d4906ce1db883f0c52140c050833507260c4205cc0a1076e0cd41c18033036620fc2818b5d169e0d3c1da82d5113222ac46988f301720b343c582f3016a0fac0b0898926950fae04183eb08173e5468742cd958e262455240b9866a02e40d98b5d076e20fc1da80a10a062d3c16a8067126e229c35985811d4a0cc44e4803d059a1ea2179c3b7066a0e3c8d382f31f290cc619a8b5d01423972188c205102d00f605083b7107e18a4188840a806f16043cc83b70f2220fc30b85030d66028419a8b5d169e0d3c1da8f2d1d4a032c205843f1c7e167c47085d50622001401b8999007a088a188c50301420edc19a83110726205a0d9c1b3076e20fc28187e901420cd440b8b5d076a2ebc80d901d0eea4502188c6f70f320cc20d9c3b7107e140c05c86b301420cd40d98c1716ba0d3c1da82d50b063a9445389ad072506ce2c0882101721acc1db883f0a06028419a8c1716ba0ed416a8ea5114e15dc4d8839281730c4401983b7107e36340d980b90f162b1c5a7820f01c339fc56140b9806606cc55f8d5f076e20fc1888d8d107616ec56280e112de0edc41f850301420cd45a7834f1a460b5405c846508ba305429b88cd1c6103861888033076e20fc6c681b3157e357c4b7883b0b76160428180a1066a205c5a7834f1a462ebc102843f08c622ac453901d150e23cc45f87350a9e3a0407041b38066030c1db883f1b8a0c446c6883b0b760edc5b08973137220fc31485810a06028419a8b4f069e0b5445588a711e622fc1c98817040a07ec691843f08c62a2419880e1057e01240d98dfc866338fc3ba8330872717d472781f9234d06ce21881b2862300cc05083b7066a0c444b78abf138e357c41f87a70f22140c31688911156229c47b88f3117e0d3c8c580e0866337f41c9431181420edc41f87a716c2140c31489b912e6229c166c3b7066a305c80d87e2840b0b548b9831081870b341f68d0f053e081421586fb0102030c5e78aa107da10b419a8bf7066111466a1859e885b0cd460783ed1a1e0a7c102842b0df6020430b83b70f021e143e38ca71e59030e1db83350b023b4c606898901862f3c07f40c3876e20ec0618abf0516282a215c2050fd2303c1f69231030e140c19a83b9014220ec5ae8b4f1156083c49a87a90ed6020473f842b0b0203fc1fc442b840a1fa419a83ed0772303c28180a12462061c5ae88ab126a1ea45a78d0f0eea238c0fc822304c6019c4928341981e0fb491881870a060cd418b88170d6617d431c4205981e0fb491881870a06343c19a83b901420edc1a780271156238c4bc879b19d607e4503822281430edc19a8d43076e02844f98b6113ee017402c807d00fe016c03d834126aa08144f58335169e1bfc40b8577085627ba050c05d00b201f403f805b00f60d049aa820513d60edc2f58585107e185c2cf85a3087e2d3c216870513ee1744050442d969e)))) (q (q (q (ReplayFast.packedGroup 6 0x2364113820504460cdc4598583102d06c620e81b108451c0654d86370c6a25bc1028816878f18dc31a858d06a20d3c38081fb078e331c06049c783fe011403488551072235c74d48d9863e2f0c18f8b330e661e840128d4f138e1e8c7e98069107a235c21181b103ca236448d80a70a320bdc742855091b30c7c59989c71076214c46c4b33878a4f024e3c7330f420c7c01289c7036220f42114025804a00a413949c785f6271c41d87b711b30fe440f88d8921b01a44864b2d83ca108a58fca2314e24f241fe833b20a2220258bc333069e41646108ce7018202cc78c4b1587e62bb682d8bda951300bc57649a987e626a2509c3331f7523ee04488fa941744c4503c84b163e1c3a501ce1d049202fa1b0c3610b3e280c2d049958c2e26542cf4a038a1e198c0cd8b3c93f702cc1b646a180ee1a82186c7812182202a12fcb9b02bd097612e825f061a36aa4fbc0df091223022c7c02b004e163a005c00b09aa06e240cc81902bd14be08183ad075e1f8a0cec19d03e5109e213850b0a5d27ce227862118c927be5ba82a1040d27ae103879d00d127560f2814711b50c162a88067123d021e1828086939b4c040cb443988721c324e5c3ef032d27263d08068938f065c3d1804492bb257456a49c181aa03743fc472989321ca2499c933139526fe32e8d0d0c9644c4890875292431974686864b055e2fd22b0c75d0ac2132a345c05106e6248434544c9890e156c26449bd87820d4c7e680cb0e1210fc8a349b99c862ab24dbc839084126d680f869a936340dc2de49ad8f6e081a4d4c31f205d266e0cb85bc9333210c56543a393460e8a4cbc197114d05360f490c50299264e41c80448f5b03fc3d6429583c2076c14a497d86e646724bcc655176d25d603a859e92d309441034961a18a03224aec997156d24fe98f8bd2927b1954425460781ea48522b3cdcd24b2181c2b34937846e2d92496cfa7101124ae089814c924b03dc8aa807891ef476c38948f18fb61c4a464ccd7149d22e65678c73144d22be0ed8774915741ec63c48a9a19a0322453c7990f2e0112452c6030bfe18e430f80c0860f00545d68307137d226e0f081db2486011244cc10b112f0dd40e8488989c21dfa393c727155d20764448ab29033122446947f98516011225fcb4905aa1fe2017c81d005e206425f8eb2912b065c022489392d62aec3d48a5686830ac4198c6ad098100e601c8340814300e4198405980b20282001c03900b2000a102c0590409224602c901c911700e402c8c1a809700e402c804a868f00e402c8346910300e402c892a90fb00e402c8b8290d3016401c8b68870b00e402c83849073016401c8b2c906700e402c8b16857700e415d404180b201022dec0590b790d5e02c83568db3016436c482780b200e460046dd80b200e436e40af80b200e40574787807201643c3481b80720164800431b8072016418d4557807201642ab411b80b200e408d420b8072016410547f980b23f5212dc03900b2096a128c03904a11f8e01c80591d6d093602c8039049904ee02c80390275034e02c80d2852b00e402c82948fbf00e402c8f8e8fa300e402c92fe8f8f0164726421980b208623d4c059007245fa3bac03900b231d231dc0590c751dbe02c8039117107fe01c805903fd1d6e02c80391d851d2602c8039127d1cee01c80591bf901c602c803900e11cd601c90108e0b00e402c90568dff016401c8e028dd7016472e45218072016429043cb80b20f2a369c03900b2374231cc0391c9d177601c90468ba700e402c895c814f00e405345bf80b23f0a2dcc0391d7116de01c8e588b0b0164731454980723afa293c059007216da27ac03900b23a8226bc0591d4912f601c80591d8112de01c8dbc894300e402c88c8893300e444b4489807222521c9c039184d0dd601c8892851700e444542078072016458a41d1807201645a3419780b200e4457418b8072016444d414780720164454408980720164044414180b2226207fc0591155019e02c806681830164453406980b22242022c059182900de02c8039114900be40e881b00d212dc8e181d1005e46bc2e9873b072642ac9f081971dba048c78180c4805f206c25b839310323acc022803701fe00bc85e80c124062cea017c375103a206c03485d3012a01140e893ab0e760e4c40c802f040e01d4271822b228a41f429d83e081ff12dc022881b103a07449d580690ba61cec40c80ff012a00bc103807509c601e4117853b1d2103fe01b84b7008a206c1c988191d6642f47bc8b3b0183206c40e81d1275601a40c58015056e011439d8393103200bc10390790d5a1e042718d6713f614ec0624037896e011440d881d03a24eac03491c30e76206475990ab08ca00dc9888b5b134627ec3c087e50d5a051a022c81d103601a42e991c303a201148558edd08ca383401b8b5b13460302022c81d103601a42e9804505161d6c4ba80ff06ea26da022c81d103601a48e18489028201147a44489903a206c03491c303a24eac7f3805310d23d2c73e840590061dfa1bbca5717be296a0a9cc1326bd030640e881b0a6e1e040e8880301823c0c2dc404590360114401414185160502022c05702a601120e8c64100d101160228819080a3aca0a9c1e9110217741bb923302a61fe40e886ea886331a47238a42885b43f441990fe8857) (ReplayFast.packedGroup 6 0xbc6ea8882844f029c43b83f31599029e0538acb044e0ee432d83d307ae2c7a1dcc0a713310ece4d980dd0e0e1b72113c0a7108a2b2a053c09300062ab42c083b307520f141e183b1078210545388a59044e024c00183e518ca1e2c62a8ac5019634ac1d0839f00fa10fc001896f0f361e8456080690182241438687130efe1c8c9b6820f0f5e28fc13687f504e60bdc053849d141d0ece41f80030126160411342e9a37216320e2c7950f260112001cac7000629640e29291159507165fa83f301261604359896f1d9e21545ed8b9f038a0f0c4dc85a71a2e2c6c28989c705f235220e2c41f083a20fc16988d90bb9000e56381ad14e2000c78e8aca80070f0419980930b02303c31b86351fb232ac2c182d500061c02049c09317e9048683d84650e260d6c2d140e18b86048a049ca9b12de0fcc070809315821e6c5658f99024229644258bb71db20ea453884f3083e1074207833b173e41540c0877482430fcc070809315822a6c3cd8acb1f321acc4b781ad0f3e29c44258c2106660ea4898841f069e07d4279812103122432049c3f3153625bc0498a59035a0ccc538807115963e6442583a922620d342328b0e812703843f483f312de07143758a7107722b0c1d488550f5e2fcc0498a87005e2b243988a9b234a1e0451f912505620c7c10790fd1b660ba20e2ca9b0d662b2c7cc839d176e232a070cac701c22b2c78e8a71035a4a4452c40e1958e0fcc0178ac901262a1c54d896f00e229640e2872b0d4e038456041c59536024c5438ac7076643f40e283f3013e25bc0388a5910aa1ebc1dc83c307522e7c3a58ac101021e9402280c10f0e3fd41b18aad041e345c34781970072356a3c3d0fd01ee01e46d5856300ea138458885108e972b1c01786e101ee01e47d28ac28dc30d8c1af823913b51a9e0178ac90e5625445608239147d0ee61f986b312de20fc16986a6838b0fcc359896f14e2071419d83b90d4d0ece1d982c507e61acc4b786a7813e157e28184d68ab31e9426b43b3805e213c54d81c5107e0ea41e08a5907660d0404043b384762d9c89241c596fe29c2049c093158506ce2e88dab0f020ac487e819583662d6a0bec757126d024e54d8cd31582024c3a1874b158e28fc3cd81951595024e54d809302fa2b1c6698ac10f362b2c7cc83e50ba230045bd8acd081a40f4562884b129e44c420881c50ffd05f60498c01153605f456583e519a6075c566840d10aa02043d78b5d024b437c87e40939536334c5608823155a1acc4b78093147e25440ca8acb0f362b1c2b281d7159a0fcc68b88550f4e027c5cf87af0f4a1e4440481410e920c4c46d8ea91e9e10840f281250f0d075e2b2887907650656600817d158e065440f8acc832b19544d4409399a62b0441180930aca2b1c3cd8acb16fa2b341f98195020246d479b8c2114e22e4c52c419599a62b040498565158e1e6c5658195098a2eb20cac02f0126159456383f319a62b0481e8ac50f362b2c7cc855f0ab230042e886e118ae107418981d713ea065412a87d9180a26bc43241d783aa055c207913314e1024e2e88c0101262b2c7cc86e50dc6075c43b8acd07e640b2049ccd315821e6c5638093159a21e43e58cfd0d35024e4118aad12de0fcc3d4885514b21ebc02d8a230d4e42841b88815048e34ec0494513955a25bc2898ecf078d30160d98974822b0f9c08a4c0197ee2fd66ea8acc97a72b345bbc87716ed203e40780e897870c9c366c8070d9a202208ac33b0762340c6e0838d048e04525d6ca71035a29643cd91f115952dde24a906b163f29640d68a708a6f384429b41658666408203ec2b70562059400a84dd21d601f255fc7a1112925460178ac90e6e1cb45438ac319a62b02476c7a500d1232e5388b1f06764082345c6532576166a249cb7712e9034e1ff819701a50c6e2eb868b225d0ba69e28a2284cb0fc410341f9a08607420d6c3e70756107c19a834f0312099478d9059182e0e3464081f9035a02d424982e884cb2b1c1d58335070630641f3831b03ea305c1a78d031e6e416420e801104ca02cc09088ca86370c6c6ea8a71066a0eac1a78acd12a21a2420e841f190206242ee80b51ded0c6e538800515960cd41d5834f182e25bc18d8bdb157e2b3443f8b39158a15e46818f3718322fe40fb810b0312484424488da863729c418d85a714e20eac19a87e9182e0d3c74783e71a063cdc82c841d1d6a099400880b31197043c19088ed11950c6e1d583e7067625bc5568e8d182e0d3c681841d1dd607dc132801106352e9e578803315852e46560803315cd2e0e086836d16d306fc63745bf8b1a26cc06f43c7972e2c6c44a42678666408440b8baf19a20dbc1b6826714422c6c2d985bf18dd099e19980db11ca162c0958267078d2d8642b8378897319a46e5911309712d762b287430f86174412b90df0f020ae45adc59b0b3e117c07680788967014414b84b304a600545a7c0e9029909e613c85970e251ed63da8206969318747118386968f1e7439d407b80f61dfa5a0c3d118a123fe73f8739047623fa59eca3f0066293a599c83f1d9e0b5c280889091b32364313862312ce01a246cc96f153618d403441f587e207d420f4227907620f41fc82270f362b040178ac911b228fc39f8b6d19562962113ca9b0c6e25bc31a87a3018223843cd802f1592)) (q (ReplayFast.packedGroup 6 0xbc2f14765805e2bd21bfc02f06fd0df6017837c8ec300bc57d46d1805e2212364c02f16011a6e0178a928bcf00bc2f345e1805e2ae229bc02f154d101e0178a6487f300bc5174397805e20921c3c02f0ecd0d86017876084d300bc5714153805e1d9208ac02f161101f60178ad716022a9c3168033119201f4334866f000604543d7880302a64bea08ac07d005e2b5c01988c90cde000c3348b01154e18b45bf8269120901f60198bdb119101ee015896718ca25aa019c821103e01ec08a807d0066000c568897b15de2b74559861d0aee19ac41f87a70f4a0f1402283870bfa3b7c39a426b85a609aa143cad115de18747c541b794fe381c572407b98a221d442181b700f61f140d3935a836f21d43e28845036e3eb2140c9f5234104563e28287050226d440f88790d362bbc08a8a76850f21e459c42818066000c3e2887910420a0440f8ab30aee437c141855d00fa2b74577897b080e1e9c3d28dab0f021dfc405830d100a0e5c27384dd051a0a1c058807906ba05fc52f804506661cd440b42818066000c410922d103e2acc2bb8a77067601f456e8aef12f60f9483c80150356027c3d387a5102e071e37886f304b501f603e88790f8a1dfc95e80332356157465381c720f200542048b22838f01f443c87c5257a46ac2ae877f0066158c2768821103e1334438869b167219a436482ab1332213c35c803300060fe42fc407d85024af415b87c50efe01f420480150a5621848d5407d805e0a041b092bd0f8a36ac3bf807d104214dc38687130e9e1d4402b81c707420d5483d83cf06b61424805889b0bc114de140836100f64af43e28dab0efe01f4410803300063fec28385370742039440f83a901920404368883f13f62b62368c28100f6208401980030da2373c2ddc66b15a10d86140807b10421f143bf84cd0df600cc001884f0ed61fa41b086b90b7617e44a989e31bae2ccc2c44361805e4af43e282811b561dfc03e807b104200cc66787cb0bce21844b783a106c2141c83d42818f8a1dfc95e803305021d3c387886d0e190a063e2877f1042207c86384cd257a46ac43a82810066000c53885f90aee483455d4a718066000c52c8aee850300cc00189e314b20a045bf8dda94b318745684a3f805e4862511c02f1f1904a60948780941f03940644941831625024fdd05f157526d643c89b481b316242c580d9103527d68cd850f0ba627a48cf907b221509061e8824093b700bc44184268bff1cec2ff48af8066000a452c1e1115d17fe452861b0bfd271e81b8421173e2dd44ea49bf82b60e420aac20902a926e602b900a935f334c040453d99762aba298c53d0a621b924d4cab118c62a2a4ccc77f1622138469c807892df166c6c485090efd25a6284878292a30dec73d421184220e4a49bc1db07ee107a499c77508464c041de8894920b2cec53e48c99d662c0a267c4d3099e1fe235bc6030d6e18022d2c5eb0676205c41185a4843f00a410f8217043a232448286af16e22a0402183ab19022be4747815d1c7e0e142a1873a920b2bc446ed0fb16e106566868194901f203c2cf48d99cea1afc0228191077e0d3a465cf3f0b11226e6d5878102421dfc03e83a090cb01a462447ff981e18cc3188799006f01c40348d5907ea00da3e5c781199e1dfc86391aa8f0f2d4c73a80448e831d0445d874b01be063c811474b816e27ea3a0c8ad032e385417c83708aeb162c64585750941000e5fa83f31c86000a20dc3ed0bba106c5cd8069058e3bfa003cb9f067602fc00384a08e030fb457646dd8bae3caa05dc33b07ce3cdc1c6838f083e107416380bb113509ce39982728d4f204480c46598182206c45f85be8c6f3aac05c804d083609ca2e9c0f524d5160e42583a91e59144e1cf82b11a1901ee3e2887500f6314220ac33906e900de01b8679040d00de01b885287731e3402241ada18e2022094c07d0efd049e32f89be8007000c3a04107924208cc5d98ed8814f315c1c6409380c20efc45180dd06a6205419b83390b1a162c2268441031a0a2c21188dd063e088a025c79f0095000e0018ac28097113402585890a0618ea048c1d9020e04a2001c823035a29641dc8acb00062b0404884f31f5a024c2078aac800702443ce8002812300bc5648093155a000c3f4841501222b040d683b91596029c359896f2066160c30b865b18ca3154162844700d2030446b88bf0a2628fc18f8421186a033c09385d304e5144e0498aad0c2e315406583b9159606b452c865b0cb2144c11a90f11b163cdc538458381262ab400180a720660ee456581ad14b225bc5bd8bb7159a29c481c83ff1a2e25a2289c6170cb631541eb80cb12f910560d68a5907722b2c24a8acd014e024c556800312de40e48198d170eea10741d4840f9096185c32d8c65087e45520d6c093014e000c556903307722b2c0d68a710d66308425180ad1ffa103c27990352262144c90888d5082a211443b8acd207209340cb8a3f06321ee450587230fe9144e00181ad14e20ee4565840f09e644c40538421063e28fc2898acd207a2b1420a884b1266196a289c3b916ee2b2a20ac79d1581103e0498003155a029c1999059015a128c81983b915961acc4b7806911ae0794210877520722f4a1dccdd50006029c0498aad21aa2b3468b8c6d0a25089e0dd8b68814f089c00180a70fd2) (ReplayFast.packedGroup 6 0x183242dc16d000520ae320882a8d530a2c1dc46a38c8a183234dc61720761912187c1750c1d0c06180830f0d990db6150887c860f1b5c40342a38c86191c03c410d860e0a8c45783990eca23240868b3306da1b2478e8af486db101c3e28070860f0a8c0868b3305b228fc3648a23060e190c323836d00f10c1e1838b33021a0a8c16c86c9144628fc83d8afb0a0e116c001817504661a6a233c73910f50c1e599810d05460b643648a23147e22bc23386a3073e26041d291f9060e05b40ba807909be158c22d85108d47119c599810d05460b643648a23147e2a2473f8ccb04120554350c16d0937241c0ba44679666043415182d90d92288c51f836d84761a6a16cc645176d0a8e0868b330eca0a8c36482d90ec2233c59f42d9821a0a8c3648f1d16650b0616c832509810a8e42488c9167614dc3b287c505460b0476788a685831ef443e42a395da23220adc6690c1d0436482876507ce04343b0884906d904360868407120a056c00286c882b72ccc43f86a9167614dc2b88905021a101c6f78905021a101c1d583e708160b043b2410d9666043451f9291093505661c7838d02b605643b882a3008a216c3418196821b0434233869b9cfe2a22233c90507ce2ccc3b28a230ec21b2424a836c821b24141f38b330eca08ec0868a230ec21b2447c836da07a2322086ca89047208cc11d8905167614dc599876511fe1b241d8810d06da1a6c4a4807901d63cdc08080c9107e188c0b5436d8eca2cec482823904762ccc47f810d0d920ec466587390466125c1b6846701ce1a8443c88c91e6e040495080c8821b1b2466583e70f8a116c41180790bc2207c0bf88c9114e3cdc08686a2959b2fe42f0436d87f224141f3840b06da04245664b3b96662cec5a48b5d15123e9439c8e7f231a498c119807508561b848ac85e120f60fe40848905081630ea5aecb3316922c843648407161e21244644b5b887e332a5a4cb330eca288c3b086c916fa2cfe464839920792cee5998a3f1642126a10fd19b08ba171c8cd90890a1e198c8e9819b0466087a59cc35f06c608e41c04b3395121f3c592c81f11912c8e1e88bb702aa48e40cd866095731d9c588476d902e1db442947cf9512213c1cc8ab8864f1cfc3e78255064e1c84404869d0e192c7e3a88bf09623210c422864f226122c639f88b08bff0a942ff4b0f8f8a1ea2584c17501912c0e1af835d1ca20552580c46521e21c2c11d856695f7332c5444af5a07a1d82576c39910a92b8e2f08bdf10150ee63c783b895af10941454acd90461782565c8550f7a2b2a0aac3a518f20552565cd5915932e7c1034ac7812e05544c04ac59ab21a8e38288548d3f1a8c34f8014958721147d6884319ae193a560c1cd02f52ae64058aad90462e642f04aa78c1a4d1c0014a9b9ce633bc9e8860e952739cc2838f4b26c2183c76c8db7033233da543c5d7174929f616d898094e307840ed8894945f0e341ca804102b6081a4dfc771137e1c124aac5f102b22552071ca2d12ba1b1c639861901c5259630b8841167d122e2458a490e6e2a4224dc7650ec21e2413441dfa2920832071c95315e62adc56a8ae112ba28b42bb8ca10f2a1e4c0f181df02821b0468588c110ca126c071490f944a417c51047b58c3628ba14ac78f0f1a078414a80690f691f463988bc103b6324430b854f12ca22bc719884f194211d43e880af05f6382a23cc47901be230c4874a65903e297a525c70d0e261d5c4d14a2f8c3e1dd2507ceeb1c3d27ee085839293eb431400a44b38aee1e5c5a4422988da121c028856504ae0ca42598229101203a40a688bc911700cc04046b183d6191c37246a98c8a210a0e3c811038d000619b8000825336ac09445eb8bd61ac2331c5eb0cc519862f58660803b17ac00e401b8bd6006a0bcc5eb02f113c62f584f089db17ac276417b8bd605ea309c5eb0d51000e30980028c1b1834001460f8c1e000a3b1d37d000505d60ba800282d705ac00146058c0a000a272c4e50005192632480028c9b193400146518ca2000a304c6090005059e0b3800282db05b4001417382e6000a325c64b0005137e26f80028c9f193c00146a38d46000a34bc69700051a4e34980028d231a4400146478c8e000a322c6450005190e32180028c83190400144e989d2000a34fc69f0005136e26d800289d713ac00144e389c6000a0e3c813038d0d5e013888a8433188c592411b866a046a012c025043100060008356827704ec1a74427a0fe109a122c6230ec5024e41d824480bf017c049403d8ba200f2144c7510511240e4ef8bb089f313e448149e38e6e3a124e0c0271381209e0148826903700ac40d49b580ee300a264c7430991081601482048f9b025c5e241e78b8a079a08ec7cd0239267e39e899e8a831cf42a049878cba3ec21f5c3eb0bc1030e06188c8808700cc021487390e614da4b7cdf90d91226e83786c8910f36bc464469d886e1a72308c6110005185630a8002900b1b44402421f8226283a017c02f043d1b8601786e087bb00bc1ee4885805e4e8200cc02f0031102e017840a808700bc02142ff805e0bfa1c5c02f07150eee01783ba896300bc2584399805e0e623a3c02f0e8d220e01791cc90e300bc892486d805e479a1c0c02f070121860178882904b00bc525480b805e2b5a3e2c02f130d1d9e01788868bc7))) (q (q (ReplayFast.packedGroup 6 0x7c2e9802101ea240c1b18d630bae4534242884b0caa192c686865f0cba1d9c11785a103e611545e781ad02260324560817b0b82070425541ad97d62bc200ec84b13be343400e81ac81c7286c6628a6e803b00844258d0d003a207c2d2882110390076010884b229a248403a85950b32032c4ef864b0caa007c3b3801d10462b1c24080e3008e3b2426340e38d5e2b445b88bbb1465008600f8021115e46641208e5b01c603d42eb831b1882083c42586171a1a0b141178b270b4210fc22a80b110421b1c1ee870912ee2b7c5588ae1148626142bb8bbf0cd609b43aa85f90492133a071c0e30042090423440e3804220840108e5b019609048cc88af068a207c6cd8ad1087a1e24071443d94561ff455a4021803e008407a85d7127a174c6208b511ac6083c425864b0b4210fc242843d10462b445b88af0887b2fac21e448587ca420435740218042172a234c469109510f657c8ae7110e477a0f3ce7110a619bc5574117800639cc3074021803e045c4bc884b0c962174411802115e2208c24240218b32192c4c38127004221c403a875d0902079c2ad84f10879217600c882325da244c568448591ba2b4208bc0f7003e25e44c380790b8a19546028117090a2f1c00f885d22f6280e4119356890b0ab43a989810035045e32a8e67130e01e42e286910be21d4c3068117090a33ba4bcc9791096185c3258a030e4e1abc38f8beb1835280e4bc884b0c96304c2ca865d003e049c010807510e21d74501839697672ecc00c4a9b8e3e1af2501c2571686156c2784979803e21745e3801f0caa17444bc85f10f67233c8bd45f1954e2a6c2cd401f9096007c8cc86551042192c30b881f151a2bac5598c6315a11696188837b21bd046640a8600803f212c686801f229a0b144ef865d0cbe192c32a86170ece046407a81f30b4a466c7a591db188116963578beb15b6263c54b8ae7157a2a0438f857724ea0cec71985f1038e3a620f9d14f056226d44c091f902f213b43c1411990961694425801f023219548a6876713be192c30b8ac710461abc5688c1916e2306a08cc92100ea007632a864b0c26343432f914d0ece1ecc0f989df158e0464206801d03a91ece401877f0f02139c1558014803f007c410884b13be007c8cc86550c96185c363881f15d62acc6318a8c8b97212c2d2c9df08d306b4686413f881205e200fc84b13be197432f8d0d0c96195430b801f023e03d42e5813f0b4e466c23487b314061abc5b88af915ce2a0457886ef0b49280e56d8a41140629ca3d9d0f10f6626d209fc13f0d5e23c65f58af915ce2af45408577029104fe4da8ca302ae0f945f58adb157a1c7c09f467790ae2b6a00fc84b13be343400f85990359007e42589df1a1a007c0d6c363045e305200fc84b0caa192c00f81ad104623c20d6c84b0caa192c4ef867700aa185c0d68ad118322f6c60dcc73146530663378af08cef00645ed866f0d8d007e42589df0cba343433b859908d2007c60acc1506c50a961528ada982b08d444246779096185c32a864b0cee304c2f380550b4206b414b467795a21c7c33b8577245d1c7e335866f15790a5e3578beb12fa2b6c6628abc835b343432a81270582008403a88710e8a0a5c38f871d035a10f2609cc0b00312f9e5f38a72919f307455a8ab71c8229ba272c4e5119d302e60e8c009807394c53d4c01956a44b455b4beb96e201bc55742a58d5e2fac4b98acf15a629cc377833b17b62f9440b86850d0617dc3de839503a20a9431c4beb8d5e2dc2478caf10b3b1abc5b88ad08a7703d42ce42799f5a0f4423288f10b45041e5f5839d17d61954083884b07ae0f6401e4107821a45345f588770732232432a8279020e300407b884b07a23eb43ed81ed0bc201bc298c4e3154d07b62e1859b09263d2c3bf88230a76429c0f68530980321dc46486551d1217840378f6d0b461b2c7a5860c97d709e48a688490ecd09e659091991016232413c8c0101ea202c5db8d15120a2fac2f04279a3322324590880b07f209e4600ccd70c952b1e490914d108234347c288710042221213ccbb7109624141d48f40820f277c086884b1206041c1e88fad0fb609e4249424193be125448182411db2212c23288f092fb28945b88a328f07200c3c1459d88be1672423c847168a0f4455347b3958e05e22e5c3d712f9151e1ce8767229914a64648a4f1346172c7e940d195fe2a5c57c857707de0ee406887b309a219f423a85470a510ee60df8c8281a315dc4c78207032e0ccc2b58e3f07260ee41df80d1069d2fd60ee87748a0f2fcc73580030c1e141c8c44bf38b3e168c36585070c1909961f78264962f413c58b4bd380f2343496c859e9217242c1c78a6e97672dc45d94b4388aa2d0a5e2cf4b0b4518f631e89238282248a5d9c64b109e21b25d8c4e90c192eb62718784974b2df46d58174972700cc0864b7d89d61dfa5bbc4e323e50ad651184e321ee000c30681cd05692da65768b5da42e1832116c22d1693094c8d64b3fa72a005434b860c91ff13a492888fe935b1ee44d64a238fae288a59dcaf50efd2bee3bf90df15eb138c03c4aeda31a2fc4187482d934a345c10342b5802a0ad441640e582da09d40d480e509d6000a51fc1670c1d288e274877e920f01e40b6860e91ff0a8c47cc4e9119f1a4c3064123824603cc215487b89c6) (ReplayFast.packedGroup 6 0x11a221ec01310960ea400880cb087a3d2c306866908a110f6065843d08a111a6129872088a3215c63387dc887b3b9c0b7440582da045c2d1859b01e6179a1acc01300320d64325836983ce2fac4288bda86b3004c43642c7a4f619fc55942a58bc21cbc482420b8cfe29bc74a83ab07da37bc2fb890a8347068c0cc81ad8b463d2c001419594ae29a45308c9714c5004e32a8b7b0caa2e140d680130416065432a8d151cce115407480f3130e01e413c82af0f0a1e042d584ed0d22208c30790a724b5065632a820b032a06b2105c01300220b1c0d68013002219541058279216a0a92105c013035a047c00886550d66298c3ee8a5720720d6454380cb10960ea4898841f173a42d4636820b071d09e65439132835b2c8400985d50caa00440d68d151c6e03cc1b4884b04f234241ed82dd073a20043c285ab09da15a434886e518f6183a1cecf4b0f090da60d683619c760a66411931c835b004c2ea80110caa0a6442583a90e9a42d40d6845114d106b632a80130baa06b414c874d002219544258d09100217541ac8bd3208203a214cc01300220a64163ca6906660a962ea865513390a660d680130baa047c32a82790d5e2f6c42a8669052e01bc342800714dd0a5e7a6860c84f3195442591310baa203c15c868a84931f744a641ad802617540088655035a0924534898f15fe2be455e833309461d34357811315023a642bc8c2100420eac37b810b070909263a68c0b022506b68bd80130baa1954605859b01df3d2c068cbf70c19004e32a80130ba2034443f85651f961bb40cf8c3881a3004c2e880110caa03bc74480cb01a206b2121c823022906b685a882314be0d3c1d58a76832b3cbc4c3917b2266280a077c0130ba2004432a819501de49920cac0110026174432a80ef0d5e44ec60140ef8b3e034642581a307a627e40ca401d9cd6045a009c655170a195400e80d100263a242e1859b01de212c76e8465034601e416e87850b5613b2077c0cb00aa00441bf884b0752068c4fc824310460d8414c8c670645004e068801d002219544a9884b075203bc5348a33152e2bfc55e83791f6e0424199802106de3ee41328013072503be1d4801101de42d43578be500de1ebc7868a6e81df254c1d4913109e60fcc0d6801f173e038a068c01d0022195407780d11d12170c065859b08ca24f41d49131216a1abc1a78a69020f208c29640d18022302c5348abd01a20de2077c01d002219540778e89019634f486b40ef981629a45738af9157a1bbc66e401d80221954077801d1096041c9328bdb17ca19a43d7860f0f02066416e83da839b39ac5e2401d802203bc32a893d0752041c3578843039a055c48586af24ca300c81e801c83bf068c0cc81170b45073630781172311041e32a91310a0e389a077c6551d121a44735860e803b2984515892f15f10046083801d1f5a197413c80110a7607348cc91a1092a0f440ef876b01de0c2412483e714dd09261f381f281df00741d48fad0cba09e4008853b039a466424a83d103be090470091a101ea1d1c7a591db01de27945224241903e2baa0f9c8af0cd6257c53d87d114d5077e8d08f8124ba22bc2bb81db86762c9c40b4149959e29cc0a48ad2839b00747d6865d002246840ef827909e60f441d486af03b645343b381cd03db2fac20e898f15ce2a0455e8adb067607d41c685770e3e255440b82c7038d073632e84e30c1a000c0e6840483b700741e886af1f5a197400891a103be09e4478801d1f5a197400881df01ea09e427983d10752151c0ed85a31526183433486af0cee2f6c4c780bb1501077e1ce801083b7197408985310b3d070657f83ed14f5038e20e80e3083d06b6510806f1465038e0ec8bf48043450c54b8abd08ea19f46a8401f8c162bfa008c01d1f5a197413c84f307a20ea400888af2332007c0108987035a038c18441ad835a1c9c4a9841d083e0c740f181db03c22ff4510890f038e1aac2bb8368835b3c5c56a4021803a0f44008919907523eb432e8279003e06b40108c430612254c45781e308460fc41f38a6b19822f0433687b4835b0bfc279882112a61c9c6018e01083a107c18e81e3114a3ce450e8f051441038e1f380e280430f9c53d401f892a0046010914d003e1d9c3f4876b003a0f4435783a9035a00440e08ada80231abc5b88bdb02a21a140088748835b007c010914d0ece00747d683d10d5e19741d484e30c1a000c33481cd02ae1e0c14f922117b607020bdc9e1083d007e00e83d907ae00f400e8021003e2c847d6865d04f213cc1ec83d102f63a243ed81ec82f71abc601895324ca21545cf806f0f5e1ee453788350f020a7c517401f9f5a19741e884e3154e007a010c01d07a21abc7d683a9004205ec4c3872703822e646738a2082f7008400e83d10d5e3eb432e8279075205ec1528ce712f905ee00e83d11f5a1974010817b09e60ea441189530d5e2b440d681c199ce28ca0d6cbdb0cf629dc20e841f03c2106a0bdc5e7052e044e2f8859e80434a4400e83d10d5e3eb432e8279004214b48bd4021904600747d6865d04f20f4435787b3003e17c455388470fb61b2c26f860f00ea1aac92d8247012e077a00fc65d17e6453200ec01f003a03d42eb83630042396c42586171a1a08bc2d0881f08aa20844578ad102032acc82f81010192055c5df4021803a)) (q (ReplayFast.packedGroup 6 0x7340fa8b170afe15f42a181f1070903a63988143115d00be53983ab06120b240a8402581de000400e9129005e085466984970706004453288af01d2185c4108aeb148a2acc18f87330cd6417c0898bef177e1af46398de70a9a233401240e98002118c008801d01d22992077c001005e334c17a402f81562a3400e80ab005e44a415980c7115e19ac82f8ca112f603bc57540ab903e0072017c0131be20076000801d199e09e40938001003a0044009802f01560044009800119ae11f453983ab062e1d44694402f84f2049c000801d0022004c01780ab95024a2c60b87511c2d00be0088013005e09e43258001003a212c1e980ab17ee34241d4860f0c1a066404590a50b82171c14486af188a05ea1e9c01104f2000400e864b10963424093801315b611f45398583062e11749698bdb200e19a4190c1990c1d09e60178af10642335c13c4359866e1052190c02f05eb004c56842bfa0b20c8213cc1270002192c425913108ca03a2093c01114be00be0098001003a39fc107802f024e09e460b829d9502335c539412780021ce48c68e7f1f4a334c00891311096343409388b105be0b6c41183a3130234448fc8bbc805f000400e8ccb1f4a00440098a6914b600bc52883ed16e209e639c918d1cfe3e94669864b1096401c17181df03322f4c5e787c30c1e14e47178720805f00046698013002244c44258d0d0cbe164c2cc88b106460df44dc401d8026000400c8767180e131400e83ed17662f9a00eca7314f229ec3d889130c96210a000c001003a2a22006c3e91f0d000600e8add000220840178011216a0074009800114ca22bc14e803315a22bac13c8a7707560d3c457800d0b9e2aca14ec011000200bc85a801d115e33c440b82798aee2aca0f9c4990df1003640b86f11f8e40945b9876b115e1264479800d07562d1c15f400d902e1bc45b98fc70912234c39a902500661dac4578a6f03e619ac65081130946125c46c800d02be1ada0e6c3ab03ea2c5c2b58e3f0a860d3c61080b30709050e33581cc805f0004410800105ea007456e8001003a004c008897b028600bc6f888af20be15dc2d788af0aee125c14a881726d2042c0068b5704f10a561998a64828700044248013000244a417f802f1be2050c4bb8a8b1562073457041438022004c0009129005e37c4532801d12f6050a0e6c8af20be03bc6504143956622bc2bb8aeb06663dac3e88a8c8227078430f8bee81df2f043e88475035e0a52017c001115e00bc33582f4805f004c568801d903e0006000801d02262b9c008894b14d22a041d58013069e032c60b801915b603bc2e2859f005e192a077c011129629a454083ab00260d3c0659025182e00643f4928b04c62b6c55e802f1d1e0eac4c785811076192c2cf85d71466078c75a8c1f01de1f041f4867311f5044e00981cd0226050c5ed411397ee00040e6864b1cce11542e2859f003a044c4c388230c1e031488687e0839b004c1b480110026007432580aa834713ac5a140ab97b619a40b793bf0c1e0fb4882401d803a38ec0088013003a2b9c00c87e915b629a400080ab0e3e2af46508577131e125c95b833304f2409430b8bef1536078428b84fd10c902ae55e801315b6263c0088a690b0220ec32580ab04f228cc0f183330212409461580ee803b007466b80131c8a10f400e4009801210bc369401d8002004c008864b034609e40e685c51cce00742cf41cd8002004c0558bda8347192c26287671096116489840ab8c96004442583d32262117c25c4001815638ec00041818cde1a1452d83f3028b05943a440ab97b6004c0558001028719bc72240ab800202ac71d411b89c644ca077c6bf1cea18f2055c0010022192c5fb80aa81d30ccc2c140ab852e183c30685c703990006008801306b2000405580e914d2252c5408ae715b60eac0178cea81d302ac00080130d5e2faa055c0010026004432580e9015629a44c7894b15022be45738adb157a0eac3778e8d1e5a205c1a785791e9615ec60b860d042e1e4c3348f31023503a6325800106b2004c008884310960ea40d183db19ee0b74171839d0b46166c06585e7028605143c087f7053a3114858835314a102ae000864b015603bc2d140ab8022004c32581130b2e2f6c325816f277e0cd42c1400186b2000468680ab01d220a457840e98c9634341e9801317d60f9428940ab80023434162864b0c2e004c00880ab14d2263c57c8ae715b62af4377871f0aee3a6419b8339177e17e435f8181099d02ae000843d0c9500061ac801300220004425913107aa116430980ab15b62af438f857715e21f0c9a68dab11124adc7a580e90b4502ae22c8beb03ce0f943d78dab111202ac2cf85a30bce3d2c285893b269a0adc1cd8491019214fc4fa40ab9b5603a42f3819d1cd602ac7cf859b03aa3d2c285893b269a0adc36a445989c6000c0f7cba502e6200a000c013002207bc534898f15f22b9c56d8a97157a1bbc3ca80010e3e38cc82f85771d323ccc05e8fc706ea03041df8f3118cd00060f78af9002229a40098ae7152e1e5455e8adb131e160442583a9226213cc63380cb0b3e168c2f38f4b023e183400086691e663cc477587f883df07bc21ec01306d107be008801306b21014425843d0b3e168c2f38f4b022e116430681ef02e605d429c8863236a12c499c84518e8a) (ReplayFast.packedGroup 6 0x840a087350eea236c62d81e50696108a159c00102622b9c54b82b300022aac0df857100022aac59b86171366104c2d3898f0e962edc5348c21066616f47f588ad0e6a043c62d834b03e906fe34881be856700040988ae715562a5c4c786b30d722af42a28b371366185c578811b05ea2edc534879f170216f406a81410e6a236c62d834b083e041c0f2411b82360aca164c56f01410826131838681cb0fcc072411b8fb21f5c08d81bd8d2e0052072c1bd0022000407288550f5e1dfc3c0929b0e261c3410782db0cb6212c10482c9104629dc1c38239139d0b261d48bb7104632ac52f42098f5e1e043bf929b0e260b6c32d884b0752082470088570cd20b240378ab3196628f2164cb7d167605ac30740e581ca215213cc7750f3e0c143fa41bf8c8a046c86f827882371f643eb801502e6046c30840e5837a000400882c901ca39240df802317450e16359888085ff15c417a804104a2107c31281890b150bd62b88e68837f1edc3dc81970d66169c0df8823151906fe22688810ae22d541c240e5800200440de82c905fe00043db86b301ca0e6c4d682f512ee29d45458ab106762f6c0df910e87370f4c41a905485eb1ee43db81d111d20bd45358a8506762fe468190832066093436d40e58f5e0e6c558806f21be191413c8b3b0cd20f5436280e5144d0e6e3d7839b16ea06ac86f827916761a4c1ea816d002a0adc1d243d38d124c921cdc7b90f6e1acc0cb82f512c60b5454242f5832e0bd4226819712d622042b88385936616f217acbd905ab40cc2de42c995422a7c4118aa112ce1ebc54c806f056629b419d8dd30ae6345c40b810b0a9226b2159d0df04f21a5c349809c81cb07ac07242798c8a1a8c27184eb226201e4187816d04e906f6008800105aa29ec0e081bd23c22c643d787810efe4a6c389820f05b6305c32d8a6304723b641c384e31046007a0dec2d5038229ec00080110ed61acc41d8a91154a2e7c58c88571ba60acc13c81bd0b4e0b2216ad1110022000416a88550f5e0bd21a4c8ff0c8a06bc59f84e322610bd686f877f0cb64a6c4258bb70e260ea45028a6285ab2a943b5883b056621542d38ae115221dac359883b04f20b5428d82c885ab2dd4167c6450236004a13ccae115220bbc6ad90371026205413c8b368593022449a82d30f56280444042b395222a94570844d156e489c777903318ca09e4409824110a909e65708a911306316c28182cf0f8d09065c181cd9ab6017a0bdc81306660cf428184be80bf25043df40118d660004008805f15f22a3c5798a7915464cd43b28b9f18da2154398885712fe374c19d9055040e06fc0bd80070892010407141bfa06616b47b3825082f72e7c6368881040e15c450089b304a103a62a4881680bf017c0748e3a80bf03a4008805f00022aac35c8abd0f1e1e340bd41af8c8a212a0ccc70f1c6a29a20bdca81131e1abc19d856b170640cc2bc825a820f1a040d78c6e81df18943e940e9802244b402fcaff0382041c0008aa503822bfc55b922710aa1ef400bc82d14f6260c19d910f0ad615e44fd401180220432009c6910d45004600986b30002005c008897f15f22a3c55180e915be03bc2b88a0116ea31b40558a6100be450c0a381d10eea2cac46d83bd084607947f58c0d08820d62074c00100222a8c00b8a8f15f225fc359883b01d2298402f879f009628045ba914300d231b410340e9800200445518a8f05b215c401a8b368023005c009800101d200440bd8a6915562a5c0778a010ae2017c4c783330ad638fc3c789c10fbe1a6c62b40ef8d2203ba0bdd12d002d03be322884b0c1a183c898839b253605cc26d84df1046005418789a7070e1c32074c0170002004489680e88023005c3c48010802f004c4118aea802704340098001002e03bc53441438666279c2b58e3f20b2096a077cabd152e2bfc55586b915f2263c02f8333170615ac2bc878d0f1e096a00bc0ef002e1cc48968a8e81df302c00080130d66005c09380ef14c22a3c55a8d1718da409c0a388db1a2e017c4bf83f317b6308405685ad24223d9c49940ef9802000400b8bd90c8a212c1d48013024e409c2b78c5f207a06fc3ee833302ca15ac2bc80ef069d049e2358be4802f00040098af3156e2a9491389a5002d03be10380d50725005e68b898314c6179419981650ad6042c2bc88968027005c000801301d302ac5554013802e0b64000801301572edc017c65b0d36009611d843a802f1acc000883b004a043486b917b015600bc0098b550ae2005c4098e9513e619fc4d289ef204a228c0344017902e005c62d8349082500be86b802f10261bbc94b8a8f15e62a8c02f804a8157435c8bd897715be2a2c5588ae1153e1e3468b89a518da017c3c78894805f005c8ee8c5b089a00a416a8f81264215bc28183b30c7500960008bb70c2e196c32293210262004c34d80cb19460f9400f801d80de461a009caa3154a325c54c401195be2b9c8968ae080030004424801c8003004400e8a6500020094009846319a61c4c1078c1714ed004e0128011003a2994009802f015620845af8a8d01d22aca017c0ef003a00cc120401381de0074012801114ca004c23e8a7307560d340008013003a00cc56a8011004a11f453286fb005d03be0128011003a299445780130b0202ac5688a7716be0cd457483e70756))))) (q (q (q (ReplayFast.packedGroup 6 0x13b2055c7810efe19140d784e305ba0c8403c4065802e01fc0328af0810b437c3c0865b07be292a032c017069201fc1c18011092e00040df898d00ca2aca03fc01d0236004439e8e130e1e11848988a0b13460cc2032c5710cfe3c8c4d28d1710ae31b40c5404b983a2a6200bc01d00221acc000807f0d5e005c4c78af915562bfc35c8abd15020cec2bc856b20663cdc08586a8802f233c5f280010d5e049c00b92ed0f621edc3dc804b0e7a25fc55a8a7924c615bc1e9833b0bbe26b440b817f1736237c1288f371a0606d40328201054d005e5798ab7244e29ec19d9021002d01fe0428af1000202145558abd0d722bfc57c898f0706004424b807f13ce15ac0558a6906664b7c4518e3f015e02b4268867d0a46180c0858818815b0fbc0568264815f0ccc451878d028502b60e8839316b2042c78f85b28157000455580ab0039021698e8c0b00ff007400881af065a384a025c46b0f621edc3dc8ecd156a0fcc96f833307a6074447488a3015a2764126824e803b012c71d801d0022012c00080af0d5e2f6c5f28669010a29d456e807f1e6d02165cf8c6d0b4e1acc4118a7712f62a8419d905511020bfc4d6401d803a0214578401d803a012c1678011048602bc24b86b3010a169c56e800117b62f944bd914318da2dd40e88b59040e2a84428847b01ca297c19982030262228c61089d9020e1524081824c81cb21444bd8c6d22862dd40cb83d101ca291418f89b081cb450c6368b7503a22284131804f0ae2266c3128ecb0b160cbc51440af95d60216411804b809603940008ae715fe2af455580af010a1e7c3ce815e83f3145c28c8f2282bf2a044c786af20660cec0e39082815f0394573804b015e000457f8abd1556004424b86b315022324392898f0d5e40cc19d8b830f3a09e2057c00115fe2af455586b917ae2a044c786af20660cec5c18d5b1335012e000801d01ca2bfc57380af157a1ae457883831192000457f87251556263c00884970d66012c4f382f503f209e433e85231e461e7c2de810b0a3a11dc08d81c7119a0a2c534815f042e25642c385fa83f3012c0008aab0c4a315408d80dd14d102be55e8aab0d722f5c4c78af107061dac41d804b13ce0bd4057831907de0be420e90371ffa1e7c1e540e597ca039400081f9153e2ac457087b714ea4cf468b89ad12ee09648198250849f080412742278d0e1ee40cb885105a907e6072800103f22adc54c8a6f07da1ee43db896b073626b417f838483f3307400e81f90c8a1abc70541f99a2e1dac53d81c10e920be468140e581ca178400e8a8900960e6403740e581ca2f92098c571102e0d6422384350e1217bc26140e581ca0e0c00e8011092e1edc3dc813103f2089c5588add0ade012c33f8f2316ea01bc0c5c18b0012100a113c7b90f6e089c559897b14be15bc68b8197076616f2113c7250f721edc025857116ea26b404488eb183a25ac52b8fc7044e28f410e8a170a922f341c9422784c6093c4ec41f9800206fe54c8aa1183a012a098c11b0039039600e8001156e489c0728e7100962baa072cab717ae345c575876b0096017c1fa801e803b007414c917a803b45ec00e80e51f0200048ee8bd9134a31b468b819702622b7c99e903c82631e242de93352065039600e8af315c21bbc53d8ab70002433c552401da2f60a647c0917b003a20ec00086b30022435c8ee849701ca04c40868adf0ebe1e3c3c6896d134a31b49aa8207032e40c445180dd118a24641a983370aa23f4c1114131971a15bc3c4879f0f3a0ecc4d28c6d1a2e2caa072cb8d0ade2bcc57087950f263f1c43483b3005f011431d867f06d900765db82d90c2e45ec1f9801d00022bcc55b92270cfe3262008c02f1512208c00880e5005e00041cc85e10ec2232409891e10e7e209418f806f120a06bc1d489aa826301bc1a440e5805e0394544411b87a22edc1a0865a81cb208c0724107973e31b45ba81f913b103960178399005e2a2401785e11192004407282a5005e000400888c90ec214dc1c58269020e1e743cf80010a6e1784203856f0f8a1acc41d858d01ba18ec2c441078bc2039448281af07b20f5c6898b3a81cb01bc025c645023500be01780e51c7500be02580e515fe0044578802f0d5e2af40008aab152e00bc11386b9131e1acc1a48a01020e16244d9861710962edc1d48a69170200843ba842303ca272c46a4107957a00045558a97044e1cc43b5843f0e2632cc1078a4f00420c7c136827305ee127405787f4805f2af40008aab005e4784540873f149e380478d83a9081e29a2017cabd00021ae45558a97131e0d24500802f0b1226cc30b884b0752107c20e8021020e1dd2017c001155610fc3898cb3041e293c18f8e0104e60ea424e884b005e14a2025c1bf0d5e03940258af08027191400984e31db1012e07281bf0d66208c540800102622b9c5558aff152e263c41d86b9157a15144d9833b17f21d2c5c1804b05ea00843ba827f19d21e7c32c404b9366012c40b85bf0e6a22ea0dfc00101ca04c45738aab15fe2a5c0088af105660c140df857100022aac59b86171366104c2d3898f176e0fbc1f88a69066616f47f580d5115a22d439a810f18b60dbc0fb821d049d0c16159800102622b9c5558a97131e1acc35c8abd0a8a2cdc4d982270c2e046c17a8bb714d21e7c5c085bd01aa) (q (ReplayFast.packedGroup 6 0x1ef40838a5b25be2e2c3b74107820e208c35d41078b12205c30b833b176e29ca081c0011556001c05eca9d15422f7c023c823153101060038b3300020104555800715b62b9c57c86ef001e011c2b886191caa0bd440b858b017a0ccc53440bd816e2b6c30c85710fd20d1405e8ff118e617e408186bc817b2b6c71d871e809f07840c780b90846107c48c82ed032d011e0208af1104601040238a6900022aac57c8abd07f62b9a023c04115e2011c0008041000e2b6c4118aab15f22b9c37786b9157a31bc00e8ae70dde205c05e83451556263c41d83830ad60d9c083404780822bc4411800100822aac5738af90dde112c0038adb131e003c41d86b9157a205c2b592df0ce6007419d8a6907a2046c23f8a970e86011c083836704ca12142d982bb1ac635fa023ca97157a1ae456d8aab131e098c0938a330bc6078c084812d0b66011c027847120522b5c44e412786e625945db4107a066377c3ca83cb19ce1962081c4d10aa6037c461891e80832f6c0838041001e1fa40008aa117ca25ec56e8ae910a219ec33c87bd0e0a040c10341079046010433a8ab50cea2ac45f286790cf61ef4382820710a219d44b580011532003c3f4810392321e4c3ca8585008a06545388553083e11345854041800e2b44411800715a6001c5678be5000e2abc344870510a2001c5578001153a40cc4b981c4801f003c02080070032040c1cc885882070104003801910aa001c007880b003219bc3b383ed16222412020c127000e00643b3800f0082001c5ed80188083101c3b0880b0cde2144588821b1209003e00387670082040c0cc87af03861c8c000800f1086185c42281a70752041c00c8ad1126e244c58c8b111ade29ec4af8a5107b6050c16282dd05c616ac5f187e514120b9c25b84188333210c42281a70f021dfc16e8b4500f1050e90592aa820700040038019020e049c568897b1542297c0a1810315b9050e0838aea824f001c3b380191586001c56881078082001c3b380190002041c093800f03861c8c39e873f188a050c3d7891316224ccc53d41438f021dfc4d1929b0e25049e0038019024e2f92014c02b004e00a4843895a824f208c09380070032041c0a1819917be2ac20ccc15f000e00643dc87b7020e1e7c3ce87ed169a26b40caca7103171614361415f971a25aa0a1c00700322f940008a9f024e00040038019020e208c3dc87b712ce2a6433a879f0f3a1fb453886c0824f208c0038dba820f010400387670032041c00788450386210c52d873f062e29cc4189130820f001c00c8be5000e2b5400c8acf00022f6c4118a9d12e61aec5578bab044d03ee7f880450c563bc2020c00700324c7409380fb000e00645f3912d008203ec003876700324cd40838a78826311ac6b74127808203ec003876700322b540e08a7b020f2dc4421864f0ca201e44588bd518890106000800701f60104003801917ce27c46ac8c6d040e237c3b38107266a29e40428b7114c2046e42288430c9e3eb2020c01923ba2b544c18af315c2070453d87930f2a2c645628acb0ee201140208585071a0e440c18c8a820f1ec458c925c81f7208c07d41038e4a1e7c6368d5913e2080c10384f50b724aaa07dc383000e1d9c00c80fb020615c44218b6f0c2e162c0f3819517d6114c4288b3101ba0fdc74e89ef04be3e82081c007157103ee003801900022a8c54e8aa513fa2a62042c33507563e5c60b407f8672206c17440178ae2189495440118ae22dd417a827f173e215437787bd0e0a205c0e8820706860dd40208447083a26cc1688044800f0214578801100fe001c948876b0fd23c7435790b500272dd48108748800f021457880110026021403f80170b4e000435780fb10262dd45f28b9f221e0dac8108a7712f6001c10081d115d2040c37a837481f72a842b88c3114ed02164118013802221fc0099291010a3c7442288431a12196c32282dd05c616ac3c2877309d902160089291000203ec00b86af216a02145558ae70d722af4534905917062cd40af4085810a004207dc01100264a443b587e900021f0c3c0829f01f61abc083804312e1041e5f28b9f216a041c1cd902100bd041e5368b6b14a903ee3e1887f129e437c32d884d2262158c47e80e58e8a0c32009c01315e2004c0088f1d010b1abc0008aa110ae2f9453b9291058e021452f40138022004c43f873901f6332a009c0110002004c5558ae7157a2be43778f1d003b433c54040138026004400b801d00fd02be37480ad9b46183a00ec01d17b502960b986970c1d02161d5852680ff19145c2401d8416092200bcf1d0021004e948801180fe005c4118013093e004c03f90b50022007400b88230b9200043ab8bf1140e1c3c0e1870d0752342442087db08ae401c0cf80851542297c6068a28810b014449540138022007400b807f015e208c35785a700020294009875715e22bac5f2914317b627143dc8aa10d0a29dc4bd8a45075e0eb4219888f000e374c3108103097901fe00e8011015e01fc08d8085214e2544056834901ca212c8a7865a81cb44c41ea84611342006c61f40af86c2005a056c7571a3e282a055ce71156d01965fb860e802f0074008801700ca02ac056873d15e102b654080a5033102ae03286af003a005c0088be517b61ebc334877f0f0202ac0d0873d0e1e35b421c89910136) (ReplayFast.packedGroup 6 0x15ac06e401d803a001c012876b115e000401a80b312ee2b3c54f8bb914ea15c430c833b1c32205c3a585891b9203f410081f2816700d400e8007004a0d1400080fb1be6001c45785710066040c2c4858b16aa046c4118aeb088e15c453b8d031e6e0f9c05f827f001a02cc1d6881a823715c42c484470b162d5459b80f9005a041c41a86fc820f3314650905f0226042c23c40f98ae229ec4ae8ab706763bac07c9082820715c44b98ad514e60c2419d85890b16205c22784470de6340c3a5800d0e6a0ebc1d6804481f700d400e8007004a00cc45780010c2e37cc2b8861912e62b5453983090676205c37986f11a06037662b800c806b0074003802500660d144578001006a2b3c5708a9f104218642b885891c3226a455884970cd633140898b4b0082283a01ac007104202340038025006622bc01a80bb017215c42c4844716aa15c459b8aeb156600b43cf866b1942242407d40bb803a2b4405cc81f000d023600380011be5013e4108006804b001c4578001009e21d45b7802514ea023454f4025800e013c43a8b6f115e00040128aa314f202362b881da804b007400388751086185c1a2808d000e22bc2b886ef0fd230c42b88b370dde257c53980250b15023600388af0dde21d40008967153a023453683e7067602fc40b87950f26211406083a903e218e2046cb41000d013e00e8007115e00040278977159e2b8454f8adf0ae218642c5856b011a2ee453a80bf0e960cec71f86a8811b22bc30c85710b16032c1e88f0102aa055c5df88211561013e00e8007115e02342b8804f0706052430c829a809f000400388af003a0d14027808d16aa0bd42b880b915a629e470c861907a2032c2c4802d1e02111c0aa81570c02135448a81070df902e60008007115e00741a28789009d0236000801d000e22bc1a28d25009f2b544c18aa515e615c430c86ef1c322cdc012c56b0896205c17a8589020e111c48e848901722304968401d892a001a006c33b001a3cec1c7815d0e51003e30c866f0ae22c342904007801e007401280070002040c012800707e6335c7228bea803b0094007801d000e000441d80bb009e15b41c1808d15562b6c57385710c32162c2c4827f089e1d2c05f8af11036208c1d681ec811b1dac3f4833b011902ee3b587e90176263c5558adb15ce29a42b88e190c320ccc06e813b0b120ef422787c681772f6c3b587e9030102361f98012809f0094003829d004a0074003800107a22edc30b804f011a2aac56d857118e6162c51980cb1e0249ac6b183a50d6a066c4b48660811b2f6c027c00f003a2edc30b83d1004a1dac3f48007000220ec05d898f15562b6c57385710cda19c42c4858b166e113c0658f0106be013c3e382d3011a12140f18d6306e628ca05dc025000e19bc33f8e45155d009601280bb15e102fe0f083af083d02ee00e800f000e010c05d811b2515009600e876b001e1fa400380bf024e1abc0128ad0824f00741f9885510ae1ebc3348b7d1b560c3c3288afa817f001c05f800f003a1dac3f487c30f020a7c08d86af216a2f940938d591ab61d22093ca7316d6296a08dc01d001e1f0c3bf84e316fa07bc4a78dab15f644c41d08ba10ca20c3a05fc007001e1fa405d801d017e1abc568876b0049041e40a8cfb007100960128a76817f07bc1e88bb7074a19443278e108177003c00e80070f86288c3bf8b7d0f02138c7d68ed90ca218143048b3b15f60abc16d82ab081a0d8c00a80e7274606740ea40418c5613fa00ec01d001e01040038001017602fc081caab15b615c430c8af116b6162205fc6af0b3a2dc40378823155d02ee00e8001017e2aac05d8af0817f00740038001014e1a5405dc571001e010400380011cfe1ce4665820f164610fc2c486170c32212c89a8a5a814f335c54e402597ca2e7c6ac833b0399007600e800715f22b4c1f98b99156a208c574401d814e38ec01280a7003a040c35785a70dee204c0038be5173e1ef43bc882315a225ec6ce8a771ab202fc297910e804b00744088103001e010401280bb15e2041c53440bb800e0104081801d102200945f080a70dee204c4118ad117b6297c1f98d590cf24084827905909e9029e00e8103001e010400380a7131e2b6c5788abd1cfe332c107843f18ca185c315884b07523f3405d91b114d1029e00e8103001e01040039339199610fc08d86af10262044003858917ca2f6c30b8779014e4efa08dc811001e001c0128377020f204473f8ccb041e10fc4658fcc804b2edc30b86510c9e162c0128078803b040c0838af1001e01040008e7f1996083c21f801d14d232ac1d4884b0c2e31944118abc803b208c35c8abd0b1200d400e4107800e041c568811b17b619ec33c8be102064ce42d383f30896215452f87bd06663ff4827905909421f8c0fb88e482372f6c003810715a2040c99c85a7001e1fa433d867907e6112c42a8ac5159625ec3de88f5023620542dc84a1111e078c135411b8f7a25ec225867b0cf215ac40b8393067629dc5db86170ca2193c2c58589088a01e4220804f058a10ca083c103001e01040038e7f041e041c08d882317b6356433a867902de0fcc225833311ca128442a411b820e003c665843f234a208c5ed815f0cea28f41f9888f159616e42c488170c2e2edc41a4107801e332c21f800700020fcc5ed8855173e))) (q (q (ReplayFast.packedGroup 6 0x2d600089d305a5018e03185010a0613dc384908710221bcc37881b90c02234405a8374816f00045ba898b02ae06041df901b18ee0d3438480b70306062440a83370232107c2fe842907ea1a0c44b418180022dd44c587c7008a05be3828d7310f9055e000898b02ae05960c8819306a5055e491863e828717442b2874500a208a4265845f267d049e0008a5d14ce1e6c0008a5d14d2256c53381270fba1e9c5ed8855173e027c33487af004a02043c887a5008a24e43df82e7204242d457d864d01a9049e53488230491013601a87051ce100d62bb806f1ce22eac77782fb00bd0096000804d110600040268d1b004a29740008ae502ae13ec5c84025809a00944578a6509f60004457857112de00d457e4025809a049c0a180250e4a260c3d48afe82870004093804d13162bf4582879f18da274c1998b8b173e228c4f541278002013484e40a18ade013e6368102804b1e9c0128029009d00964098024809b00040268aa914aa259c09380330f522aaa026c001009a050c050906315c90286000804d0286028445780330ae202046a58c8e814301340a180a10292308c56840a1800201340a180a10f4e02044118165004a420c97741659046057c409804f0f52030a050c001009a262c41180a0804b204437980248143000456c8b052402028455d40258de20bc40124143800229945338a5b14d2105c763413b800204ea026c143009a2a820a1c1430066013467888af0ae2323c532415d95ce055e00085d915c902b605686e4809f080c0274143828601340a8c14913fe2bc20a4c00115dd013e3d38cd10f4a01142db804e8287013452f413b9192101c36487c5073201c2026c81f000201345548aab01b729544b387a8809b208c0a1804d01b62b9c5588b1b25be0f4c4d28bd1175e05949aa40db809a050c5f087a719a21ea455e86b905e2036a081cbab078d036e251813a809b00040a18abb15ca4b9c199804d0d4a31947e388170b1a1bc42818a3913810136000810302862c143e180db023e125c3a185db0aca0134028935d09950136000833315ca262c44d8a4d2056205c50b87350a922274026826f049620b20a1ca5d0206036c41180010fd2256c08f8a6714d20d1c52b80b317a22eac17882c90cd2050c529844d0f4e03040e388bf089616fa0a1ca690f861dac3f485db0aca1ac43ee8afb10aa1d2485a8d5a8207208c081412d97c20d1a081c0810002040c55d8d4b25bd036e40f80da824f0004697411b8c1a043e275830e81b7208c09380db1556287c4978a9881b7000409380db12ee2b9408d8ae681b7049c08780db1466010c4738a4e81b70004093812d17c233443d3814301b60ccc47288930d4e420a0a1ca2116360f4c09dc1c725bd04b60008abb146204244e98c20824f043c50c8a57016604242d9847106461f745e4886e821f040c040810e8237289c558856f0212099a087c0011a964b82085c0c10d1e0dd2083c001241d040e0008c6a81ff2a0407eca1b125229ba07dc6790f76214a07cc4490b2103a634f80d4814315bc6ac80a081bb14f451240d59762183c0b9801481171834307808b260d02fe559857726d102ee4ae8bda81730bdc4f140ab956e19fc55280ab00de3c8c63782fb0a4a06ec02f40b394aa15bc52b408d8ae235a2020c3ff20aa0ff45ed8b191ba622044d6810b0b5203a2006cf7d0c19001e03480ff04ca081c471836b0496088a000c041011a001c45785710002313430b8c51075200345328cab041e3a7a020c00d000e299405d88af011a15c430c8589087e1ddc0a180bf252e000437d8713041e0d341de80b90c3200b42b885891c32035470d80410166140403440b981722baa05fc00d052a001a05dc0b915a2023400388af0ae2000443b8845075241ac00690b514ca0d34107871316f610fc58340b3918e081c0878a1280ff096403f87ac802f15c42b583331c7e2d5400b86a9066615c406a8b31069e18841de825a80ff0ef46b040358f3e005c01a8fc7009f01fc40b4001801a001c0008a65115e207c56e8aa10ae2013a020c619005a16243358ca118c62d2c0208900809f323c01ac81305ea40947e386f1004b27043538350803b0e04581400d800e208400388af011a15c400e800d103e12540128ad10c32162421f88f7099a2acc33585f8804b001c457808d0ae200740068495068a0e0c1e88bb720ee169418889430c2e0dec00a82330b161dfc27384dd0162032c2668079167205fc08f80df117623340dc400d809e02cc05d80b9000e22bc01a8571004a007424a86fb068a162400687e9156619ac6508c6119fe2d2c0fc84f8816702ec05c8035004a001c45783d11c32032c780815502ae2efc559400d8ae2162c2c48b5501660f9c19d8d030e96205c05f80fd040200340f940bf92ba2adc11e80f8816729bc53d866b005a318c5a58106806b00940038495115e213c0008aa3153a013c01a400d867638fc2b58817001a0eb4059878d0e7502ce300877b072900d64b386b9153215ac3358ca120be044c35e85f90216145c26984cf072609941694025800e12544578617006a15c430c8ad3000e12546268ad512e62edc5398309004a054201ac0011546000400388af092a2a7430d8617189a2a944b38bb714da0f9c19d8d031c7e00942f685f50be609dc2ff8394804b001c457833b1c7e) (ReplayFast.packedGroup 6 0x29a40218cb3000a0aac5404065827600dc7d282890c9a098c3f48169039a06540b6806482d304ec01b8fa505121934669882302d205f4202416982d2001489f42918ad627ea142cbcf134639fa0e9c6230ae230441a3407d80fa043201bc03703a606dc56d826184c219920e9c0ed006e2a840a48c2314bd00de01b8af082fb076c0e94037806e03b652d92eb037500de0768c4502fa04ec0ed81d302922f8401b8a5e84db1ea453041d38f961ebc3e48c9b10aa19a433783e501aa01ac0f7907082fb051493c8a73162a20fa0a8c64d00f100de6af8ae90f321e5c01b40ed94be03b409d875102a206dc56d8005181e2a0430b861d15da2fc48c68175000614d4299855503a609b4064415181da02dc0c940ed83b604ec3a8815114d2296c076816994b6073452892790e024a8a076c70d02fa119422e80ed0ea24964194807919ae0aaa076c75105e60a245f8880302d203b4454417d8ea2118c2e28f2f059a05f45b280790ac20a1414842ab82da193408b42a58c9a192403c413b804a2e4c09d429f853e101a09dc02502750a7e58781d481cb1f0c4a7877f05e6431c072429d8f221d9210fc7051ae6065a000c001043d0a6e0008662853300048ad42978002201203ec00100f90a1e0008286852b00044ed427980020eda13bc0010dbd023e000808e84e700044e1426f8002274a136c0011acd09ae00085e884cf0004352426580024b9a130c0010ff5097e00086ce84b700046a54251800244aa127c00113a1092e000896e847b000488442298002346a113c0011d25088e00083e0843b0004185421b8002480210bc0011919082e000929c84070004946420180024cda0fcc001113507ce00087f283e300044c541ed800221820f3c00115ed076e00086d083ab000436441cd8002299a0e2c0011461070e0008aa8837f000457e41bb80022b620dbc001160906c60008a94835f000455d41a78002199a0cfc00107c506660008ae482cb00045264145800229fa014c7a711d90096012802915b904660d88b2c810b1904306406b8c921162014c025005200045778d710002222c577402980520094578802513fe297a014c00115de009640f8001005246040148127004a059404281450232067c567806b10462ac43f58c4a80d72b3c00287a31abe29d44f881a71516153c03581ae828b067c0cc802502ca19040428127000a05120d7c7a1035d069e56781a3034e0a8442b92e507ca05d41d083a9107e18c40d7d355035602720d3c82323c9067e014879b0109066600084af005105160a28a74810b0004014898b15ca021456c89f118da35640cb89d313621fbc42a4085800200940b286410052049c4118abb204e06243b58c6d1a2e02244798145000229fc99b8084831300048e74181863e31b41f989c682cb00a40ab879b104625dc0148127156219fc25287a3204e27244f7415780023e7408ec00113a601ba08cc001095d00a6000811d15fe2c1408c8001023a00a457f819f160900a60008029023a2b9c57f8b050312049a08ec0010052049c012811d15ca2b8492a8157159e0b0c60780810e02066453a415780022b94093818100490476093811d02ae000456a8afd07822c54607415780022bf40938025005219040028d8f14f60516052809d944602720a1c00119bd047600081650052049c0128745028a050c368811d01021f0c17940718d5e2f84038411d9046001489f808103461f0c08e8afb025236ac326860f01da15540644143804a19040a181570101050e3a28025024e49e40a180810f8642d40d386970d262f0c00a41a78c8218347a58f2c82871d140a185d10aca02b434b8693002a3c3c04040ad8c8202b20a2c14502dd064e000921a82df0004411921a828b049c0148165004a069c0c98001157605bc68b89d30dde05120d3c143104606860008260832b000453f9337066a0eac58c8bdb19d216c4177883911ea0afa0b7c00102de2aea0b2c029024e00940b28ae100022b940ca819f8da206720cac00115ca0606040864102ae001453a4165800200a409380250b0206041ee8afd1306471c524821d078220fc04087a70f4a185c0b2894f1f9a0d346f284d7018203a438483590eb62d2c55b4181800200a40c086d1032a067604087c30f021dfc0b08743218e39841864195904606520ccc7c3129e2bec32680e8832b0004014921b0303208c0c041938d22170c32082968303049c0c08189804a1904359858101021e9c3d2815724f242d441f834f0792009c26b41838f861e043a1856510120c0c860418180022aec0008127036e009432081571a9605be4e9833317b64d0461041578f86288c5be894f1b5606f418740298052055c573415d8c3a303a0abc823007f30745584029800200a401f8b0515fe04660218080807f00fc09380b7971e1ea205acab700bf15dc33f8e71172e2eac150805e807f049c0008b75007e02d405b8f9c816b140c05a40b78aee19fc64c8520816b00040c083bf031a274c20f4029824e00a40ae404d8aee01341dc806e8053049c0128029110e00045828a4f0f4e263c3d284a5018208741e089bd181e406c1a6861d0e120d6456d84430ba22a5a031cb7502dd00a6093806300521cb44ab87a8805300a43d440638002049c01285811316226c526902b036e0e0c03180b5030202dc0f081651421)) (q (ReplayFast.packedGroup 6 0x6fc19992df0946228c00b902707e642845ef89d9049a02da00bc00700ca070c0028191035e0ccc45184a3037e07c401286fb036e22bc00b807e816f128c8138c6d13b23a1c0e84065800e064401280db19a6019440f81b680cb06bc002884f07e62f6c0f681a100de19a410d80850c821754498400781b6207c00283c1107e185c0b4800701b607b400c806515560bac9448333013a288c960869703d22cfc957882f0dd1001e06d881f041202dc0c8802501b6334c2c083c10df600144c78019157a1acc199883f079232ac0fa87a30f42135c74c802103f6001a104c0b701b60014102c81f15fd077e57f898f0dd62a020c8c82301b503ce63680ec81b72a2406d826114be03cc45740db8292098452f833303220f0401288af000a1e8441f8cab11660f2430b861d041e032c5688ff504f62acc74c870f0412036a0c8c00515d506363138629008a1cec45b412f8c86138c47f8b3e825b1a44151887b120d02e63d18049017204bc41f818d03222ffa05cd02700921e840968069135a081c42a9075017104b6344812c82fb1e8c081415d956e24a4516414b97a2040a09dc51f043103e631a80f8825b3be442b411d93e22afa076d143157d036e1028caa819b0ac415140bf814a23e400a40998d12100442b4055977e417c6f38bee806f192423284e302961442002c005103e052402a800514ca22bc3f48099011a00dc5504099800a22bc5328055027602640198ae90df62f8425283c1181e189c3cc8ab3017e15dc2518333195619f42b58006813302640028a650baa26546074099800a207c0028a65115e052452c8c0e80ab2084002404d8c3a2a7201bc623182204b2004c66b0965001602a8005001206dc1758a68801300dc1c1800502fa01543f48057009a002202bc11d035d013608f87e9025a036a004c08d009a2f8433f8b9700be2eac03782a1095a354c0048291040d00de002817d00aa1fa404c811f0d5e057402b803681333ba485a808d009a19fc3b6805e80af04b404c8a54809b02340d78a5714422a643118c10806f01bc0d7400582fa04ec026873900aa00dc7d28cd3000a03b4142837d00ae03340bf870f00f2087453e81de819b0c8c11b81b7157a2a5c5278a3315f2303c1e08109066642643138e3f069a033441341df917a334c7d287390e1e01e48c68f0305be24b4688855d177a0e8a02bccd300ae077a076c13b009a3e940be8055006e1bec144817f0cae03b45f08237036e29a455e8a330086303c1e0857702120ccc57c86270ad607d41a687990a46001a11bcbe104921ea40d0423180c6229a002c13b009a334c0be8055006e08c402b837d000a077e0ef8fa50e7222f411b40058d5e0de41918b610cfe06bc0028a6e846f175484681eb0e1e01e478182df125a0c1c50642318d5e04ec0268fa502fa015401b82890cae03b41bc8b610cfe06bc537800514ad0846738920483bf1754669873900ae01748c68f03169d067e03785e082fb208c026c05502fa077c0a48a5f15e21fa44bd8ab3151a303c314804d00bd05f602a803702fa067a0efc0550276333c0798a5e83a714041e18890833f06dc53483c1107e185c3118aab0b86167c065826a81e7052427d8aa0809b01344534099800a257c0e98a6c80e306bc100806e80cb01940db400d8e72003439040558276098439c803700e203cc02a869702e6026405286150c82485a04cc1730d2e026409d8565014a190c1518615033e014c0c1854109dd067e39c8329046e330c677871480ab03cc39c88bd0422015432082a3057e0b0400a40558422015445e873904620054155837f04da0a1415d819f02da077c63c42bba4461832136c255217108c639c855d0d262d743078fa502da24b403c4211917a1ce42b282bb0aca22f439c821100a615044a48285125a01e40b6885b04da183a108ccd30422445c34984e504a60c3a079c73901e608c434b8173058a485c30a42c583d205cc34b80990e7215942ed899f0dca190c15182b3198613bc30a423181e61ce445e8231057e005415582a305830c9440386d710110aae45e8739002a0aac4118b5d033e05b442d8f7d0e422ef404383a6833f1ce43668301064a0bf40cf839e857f1ce42ae869316ba0aee49682a285670b8416042ab917a084439c855d0d260aac66a82a285571ce45b44231917a03cc39c85650bb6267c1188949125a0a1415180790d62216c136c69309dd08c6236848704230c9c00a41958f862bea038c15d04c200dc359813b0df61fa4038895b039a294441183ed032a160404f92a305a6157a0cac3ed14ae07344ad8a551636027c0ca82d3112106560e6879914ae256c52a80b317a22eac73783c680e3098401b813b0fd209b403881f1035e0514100819507562f6c58c8d17066a33a420f8315107217743a488d5046207142bc8ceb1f6e0842118c6b3023e03cc0f288a3038503ce7d286410baa167c73f8a0d01e608c2136c82304c32bc40beca5f13fe05220aec1b700ca29a2045c6410b861a4404540ed963e2832032c005150100de01b80ed15b500de01b8065036e0574534406599ae00de09d80370e7205bc3f3813b006e019414282ab17c20ddc3ff826c80cb01940be8261036d05f6032803702fa064c155c823006d05f6411816914aa105c52b416997c21ea2032c13b006e3e941448065036e) (ReplayFast.packedGroup 6 0xcec0204085800a019405681630f86288c3c08b7d1ac6059c042860f23a60a8c11182af06ba0d8c0738380810b001c45786af00ca1f0c5be8a23015a0214130815f02c619a434b8bdb21462a045738aab271e1ae4058809f05a61e9408f827f0cb1059e0028b7d0efe138c3c0816700f2088c15780c506c5059e5be8167214605aa0b1c8af02b7076c0ce4085800a02b403287c3115e208c1358641010a4f1433492b4815b0194457801f0e8a010c056882304da2f6c33487c30e8a288c3bf878116fa3df4228886f04aa38bc00a832904fa1d8c66186d70c1d02b600288230f861dfc3c08b7d1efa1144437807504aa38b4717404f86760ff481090550e91007e032881f00ca007c669804f04c2023410f8e13087e053a029d1a50009013e0028065003e1cf49318cd310461abc0af800500ca007c39e8e130e1e118422b823300f203ac0b5817f01923b14032801f19a6014c540804f14f5007e00f881f00c901fe88e90a9107a44f43c0401f8102007c130805302be45443cd807e803f1abc02980ad04c245443cd801e815b001403280530159013e5368a6f243e1e8c027407f80a629ec0298aff15c22adc0e0807e81771e6c10b40b5816a2bfa04dcaab013629b2056c1a3104602ac05685d1085a190460282af045e1e0438e820c815b006405d879b058502ae03b86490569028e0558afe81371bfc5524069a1521e6c37f8ae680a7019403481d700ca028c05680690306014c0408ccb087e208c046821f029d014e00280650136028c0298069030615943a18823010249944a4814d0a822fb45ed8079054605ac0ad409b80ca01a405181830e86026c040814da4c6001204dc00500d2176c03288230146060c05685650e8602044a48ccb1cfe267c03c843f04660534046809b0c2e053e2c48e5e813700140f580e70dca026c1958809117a43140b1814f06aa06a204dc09b012e17aa0a6c2a3021f05ac08b40a3800a01948d2810f0101014600285650e86176c1b9805108da42fc26484830146039c0a6410f815a01a42b280650e861fa43b588230086330c1948bdb0cd2093c151810e849f017c10f920c821f330c19487c314461dfc05184e3147e01e2056c06500d2093c0c189ae807b00142b287430ba2190404a810f278a00f411780ad10e21a5c1708bb4849f01940348cd301060202101c0050aca1d0c2e8805b015a025434b803d117a0ca43664083800a15943a185d104ae080c0028cd304a608ac041820d055e10b210fc62308dd080e087807521fa460c661406980ca207c00280650e861abc034826102be143413691a51996498c4a4824f087e01e48fa820302fe2e7c1d888a70b62087a136c50d0d5e076c03288670f86201c1898dbe80d301946698081000a0984286806519a61abc135831b00861c9c4a98b9900d109ae0ed819d00c909864118064849f1d0c3e18bcf0e1a021c42f84a7052d01a655e8aaf156220d43d38d570f4a3d541fe902100d22b22126c0071312188c16b85711d9e162c0a080671182245c12280de84932db4002420982be0822032c065049d09069e28004846f2e1c002417192ba05c455b422d800a03d436e421d8c4615c42da4219930608261a38aa483f7447430e8b1280cb01940a441f592f6049e1a38aa080cb01940fd881c80cb0194019811f024e1acc5748065115e25ec53b83e70f322dfc1d8833b013e107c31381f5121907ee4108064824f019414388ae816f2d541a34065829202dc0ef80b700ca25ec53b86ff15d502de57880650d5e29dc19d83b112f602dc574883f0f32189c0ac40b78fd21dac009406580ca093a045cda30dd10196578808b14ee2a840fd8ae900ca2acc5f28b1b07a61eec3de81270951019603286b30b4e02da0fdca770676022c55086af00ca1acc3f4876b016e2f945cf824080cb022c0328769150105a65b38004811700140b481fb105619049e2808b24ca00140fd8641278a05a42c08b6712a61acc53b90fb148a3e2c09381050abd07ee578806580ca29da0d0c0050b86025408881e903420e1a0f4c46500ee00f400281110e2608e41c3415f82be259a0e6ca8d0e6e29120d0c00508c624941da419198da0f1a012c00508c60ed4012892482d305a40a44085800a190404284eb09c610b487f8e9100e905a60b48af082fb0d0c145416995ba25ec53b90fb0762107c09380290bba107203fc3b116fe01fc09387010f4e01bc2ac414b94de487c0a58a6c824f0fb404f410f800a174460240db955e2a7435d814a81670ff419d80b317b502de53b83fd06760a3c059d021173e41543b7407f87622dfc04f86350f4e2f6c58c85b113261072032c3b115a21c045bf40258c923ec2011c6490d3e21ea00bc75b032e1e1a003c345000b036c0028b25053e001600380db000a29940938a6914c607344ad8c6d004a28d418f801714ae345c813814711b6008c6698a530fba02e404f8b991d35008e003801714ae00145318a6514d231b40e6895b14aa02cc767817c802f001c0028a63004a28d418f8a6514d231b40e6895b0b4e1f7404f90d5173e215c2108023002d0096002800714c629945348c6d01b6049c0e6895b0322295c68b9027040e1f741bb824910aa215c36c86eb0f5e3b343348a5514a2437c116808521fa043a00bc11d01da1dba003c00700ca070c0028191035e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc0ed800d022603940404113800a014403981530166076c0068a59107e0ea46208d63073e130435a8cf48167014403984310fd202cc05c811f15ce052c52740b3800a003402881db01ea044c0ce80b2822700143268649010201e40f789b4816700148d0839680e701443f4811f001a125c059898f15ce221c5278adb0f4a052c04d80730c3a2af438f87a7153615dc08985f90a2a21920a5cadb0f4a263c13b8aab0f4e20fc7678029008a227c48d86370e0e084c2db85888167076c02887e90166052c0a78743030e02020a7c11f12f60d1c053414b801a0da4039c00501ea34548cd845f010241ec14d90f100e6066c13a823e8167003404d80b880c3018451e409b800a03d42eb912f0b421934324845500f243c4117817513690146002811f04c602cc04d81f1033206dc0a5805b038615c402881b104ce1cac59b89b30b1a2dd4137806f10aa2e7c3a5817b094101460a5809b00a1052e04d81bb036e02cc1378b708137001405987e9023e026c02d8107000a016c3f4811f026202dc002805b028f0fcc03780468263047c0fa409b800a02cc1b987e9023e026c56d861d107e01c41d48ff31555026e04d80b3026201340ed87e9023e00340a2c08100e203945504131800a0dcc006803513d23fcc5bc861304560ea4006883f183a097a04dc00501661fa408f831b0136041e4c783471555026e3f480050636013408f809b00e315c403840b3800a003405981f1033206dc08386b300b603fc0e181e700a206c413387930f2a05244118265035e2cdc4d9802e80a301440a44107800e06dc0f8811f001a0e0c0dd8d5904de215c5cc8855173e086c3a08035038615d428182d30c5e0f2c58a40b38166003404080ff800a3e140f782a301a3000c05f84e3115502f6348860c816702cc05c810700862bc205cc0810163003404980ad800a07bc0564093801a07bc0498c7907420f945d0841110aa18540e787af016102ce0028373001a3fcc83d806b010102c6275806515f502b615c8275175a41ea04dc005063602f2049c005001a0ea483d883f0126185c22c40898eb20012038c58900560d1a032cbcb0009018652084171475013e3bf878102c2138c27481c9235500d61408004803f1a4c0de40118e9e349a006c065103e007c00681bf036e051403283ff04020cec7208e1d1ba641545cf81470112234c4798085067606d40fe82a705960184966400d803e06dc0328071003e019400880350e7205340db814517b619a458c81f310461ebc123821b0546003201ac01f0022019466981c30fd206dc0a281f10676208c0d783d321062f6c343804f2042374c2bc86f7113100463f4801f036e05140f88199040200d40e1809b0022013a04dc065003e05140db8199006a070c0b786b30fd20cec0278177016500d600f81b700ca05bc01a8071904601c201ac0050d66007c0a28641278a00d2042c06f00ff208c0d74035838a4f24059401f80ca207c042801f00fe026c4c48b29000a019401a8085003e01fc04d8623234a123c3d0854b0ed6262416b85710b1e02e4126407f800a019401a8085003e469403f854b041605648ca883d02623d4c1f68947083a16c420f8e011306106a03fc065010a007c3b581df015a208c5f287a302be1ee4375814a803f019400f8035010a01040588ccb087e01fc0a78823011902c60028035003e02140328739008205348d28ccb2536026415186af01a2263c5408af915561e641d887970676311c1c78f5302824ab204cc1db11de159a042c167010a026400f9289232a03fc3c5848f0c2e18745f3872f01620a620b3c76b01ff021404c86af03be02b442b88550f4631b434287ef083a0ec44af903701d902e637f8a3718da0c7c7e88b7501d902160028065006a3e9439c814d00f203dc0bf8099003e1fa48d288230d5e02ac8ac86e124ca02144a980ff075208444df88a68157076c2b34099815605ac94491950a9620f404c8701247502660028065006a05ac055801f234a152c30b883d232a4a245ed8945278a02c46d489530532026434381670f1602e4523416782b22bcc52487990382155a055c16b0d5e077c0028065006a007c8d280ab144603f422e882310aa2f6c24687af0cd21e0404387210e1621c40b382dd047a183a0b5c00500ca00d400f8739029a01047d2807901ee19342d1845d0d32043a0b1c9270d19040e2b7810282bb057457f41598f421e5c57940fd800a455449281510b45034e5418737147502be5278737152d01fe2818623107a2a8c555896714da0d943cc833b02b101a6123847108cd010639c814d0f862f3c73f870d1c5e26444118c090e4100d6040803500ca1f54057807e806b02bc92280af003e1dac02081fb223a185c311809b016201a45488035156d026e4b3809a816300142e191a11fea0a542cd40af84c200cc020876b003e02bc4c78a8115ce2a5c55e8b7f076215dc3d3827f01621bc422184731e6617bc21a40b18c52189c022817d031902be019804104c21fa43b586af00de013c53740698f3625dc03440ad95fe013c53d4085809e03f2026c6230099010604288af003e447430b876b00ca208c8a880ad02be02ec35990a90082077a056c005144622bc0f680ab0ad202b49e2926517b619a405740ad800a00646dc87470f5e4252020c0b30132013c81380d3153e) (ReplayFast.packedGroup 6 0x105c55b403580020034003882325ea002410b88af0032140c3c587a31a0a02740d58bd918da409c0cb80db0c660112013c0bb23c500060048027006a0004003881f06d20062028c81f0031009e0068009000e009c01a81431626253c30e883f0752086c6b18cc9098100d607a800d006a0144039c6490c9a0654098807880a303d42cf85a3024211740be81f502722c2201ac009001a026c07a8007006a05cc00e403583820a940d64027800e0024006805304220ea40bf883f02862c4c30b861d003a138c0b98002803b02740a140078012047c003801d004e0134046820902be20fc3d0878b0f462a84017c11f0b16063c03380c1122e22fc12280de804f001c0048026803b001c004801d004e00bc5688009045a0e1c07a861d107e0ea48c681f5020100be0048007004e2d8c5898009001a0e0c30e8251177e015441f866b0aee061446982d70bf213dc0a04027915e4ce400c401d801207f49b540078012001c4108018800f1a5400488af00324c74006801d005e09740de8009115e006401385a717b619a408d861715422b446ac8679000d00be013801d0012003404c8135020e08dc0f583a9033620fc10b87130f164a6c22d8d0519c2039a013c01d001207f407a822d000234541c3864d0221007600e802f10420134004811f003208a4113866f1c32215c5a98219161a009c1fa87a301d900be00e80090b4e22bc00c8229044e18b45868e9d000f047c1f98855000e15d200ec009001a03d401a8d151ed2143c0a1817f032a20846b1833080130024038802e801300bc0068009104201cc40f88af0fd201ea004c02f103e00bc0198051115e2ba4559897b00122b42002c01d000908868b78004843f2ce400240018002001210dcc410009001e0038740826b04d40024213800e1962108c5d3000904860908004841f124c002420d980a0012105c97500090806370800483fb181c00241fb910a00120fac9dd000907ce18d800483d74c4c00241df9376001202dc05b0009075e149800481d703ac002407580ea0012073c0e70009025604a8004822304440024137826e00120e4d183000907064da8004837b4c5c00241b59f0a00120d4c7470009068e6518004833727940024195a1e200120c6c8710009060e50a800482ff41ec002417d9fe600120bdd07d000905de5f6800481ef03dc00240f581ea00120b5c0070449059e003822082c30d8c002415986be001206fc00701bd054e1e68004829f0f3c002414b86b60012098c23b0009048e1198004822f08d4002410784720012068c22b000902661b9800480e7001443c80f522b2328c8c1828310d62e22038c81f02910146410802f80a206dc017815700e100be0028073005e0034068807080e70144039814902ae06da039c00d005e05a4039809900e30524028c00d005e1fa408f8071131e014408383471556048c5784107800a0144038802f001a2bc4068c739029a2fb40684051805e05a4028810701331ce404c410780e22bc2027c1db03de1c6c02783310d3e1df430a40d18546332c06686a1022d02de3918099829a0262038c00d005e1fa408f80d100e2041c0918823016e012a091c0050e72498c07a8fa520f61b82083c005005e01c439c926300a205a404c407181a2003401787e900e204c41cb80f9800a173407a919b0246119438c4071800a034401787e900e2000499c4071823e013403840d1800a0144006802f02d2034439c92631cfe332c04c8233024e0a8c94d80cd022e216c24d40d1872e001c0068051005e05a408f80d1024e0fcc5cf88550f5e03e45508a4512f62a34767810515d2223c3cb88330182011482a88bf0b6e0cfc01c84410b7d03e686f812c81a3001c01781690b4e014437d87e9023e076c06883f3173e21545508ad1148a25ec5468ecf1ab2041441988910e8203e2068c005001a05a407a8b012335014601787e9023e08b402880d1020d05163cc8832814f001438d926310190146053800d005e1d3c0a6805101e30a8c06640d1800a003401780a70aca2e1c3a783f310aa1ebc4048313056610741d484ba814f00bc006822d0fd2047c0398107005e08b40068073009a1fa408f807180e2029a039c00503b62e1c02880ad03de004402780e712c2200a028c0050e9e2524931907b00f205b407889dd096900be039814b033201440db814504de00bc0688056805f001c0b2888f038607c408f8149104606bc819802f04f231943a5844713ed00be35981f1001a185c06681e70f261e54017414b800a01cc0cc8051036e07e400680f5028a1754093826f00de21540d7859f0f5e466c2158653087e43c410790df04b61c220a2c073036e06ec1378b99035e0346411814880e71fa408f800d00e6052c068898f155636841a380cd0c8e065457840d1829601cc35987e9023e00340688145107e02041d4814f0f8604a41d083e500de208c0388a98829f047c0388aa0828b047c31186290c4e259c54f87a716ea050402283f317b6236c42a81e5136d034600680d1028a20fa0a5c073001a090400290fd01020f341a04127800a19049e2407b823e052c03d81268297188c550414581020ea4059c1ef01660332068c0d1001903360668004822728ec3968a9e81a3001430b8081019b07bc06840b3819a0e92039c7e9023e00340ed80730166044c02681448227)) (q (ReplayFast.packedGroup 6 0x253c0b980030c9219340bf834100f1000e06a80031742138c09b401380260202015c0630089004e3f4802f0ed6004c033802b1556017c023406780ce00bc00687c321be03c40ad4067805e004c3b5804300ba00ac0a3405d805e010c00680ff0161004e006802f0f86437c0098001070200343bf8dab03f608fc03a84e102f501663e181b280a31d0c0c34013800e00bc411876b0fd200041318043007e0da4041805f12a62a143d383f300b2027c00988e3067a0cfc3d281670215001e006800700a100be56e8d710013222c0048080805300ac114400980124daa00bc06d002d00263b5800900ba00a4000802b143e2aac4948a98805300340f78029019a00bc151405d80121dac02e802b1541017600681ef005204b4017c1531d5900a657880b900131fa4006876b001200a4017805180d607bc0bf805d074900a6006800900a2170c04a825d00ce185c7fa859b005246b415c871b02961302028c00d00a22964033c009001a20fc1d486ad098201766b1818c80a301ac0f7817f18f20e9407482b102a1013600080dd155e19fc56d4029841e083403c82b1073900260408029115e1dac004802b8ae2188c0068383107e16241e283c30056035c28080670282245c46981b9085204ea004c009005200cc68c402981020024000804d12f600a40478251045215bc02886350212148c000808f248a20f41f980e315d501461148bd10ade25ec41f924504b20b5c5cb81ff02063dcc575404d8ed60024000800d070600a4047822912f60134311857101ae262479a8b1d019e0f0c922850100ce05041f98357122e234c5cf800a809b00a40048001011e0034922804d07e6089c013885503c62ea457540298ed600243f4802912f62a84311857113120b5c1a380d71e6a3b3c06785011122036419e86fc8053003400480ff015a024c57840099e4a0204004803315d50026575800901021dac014802f9566017c5784029810200340da800915e20fcc66b885515a21ebc2e190fd1b562664105400981022bac003c00d000203fc0da806b03de05fc03c83a101ee19348694001800201c40008029000e05940048057036d00a6000800702ca00bc004c001001206fc18f811f115e052441181af04de06dc5cf8028800f001c000800d0132041c11b81fd03d61c4c0cd81c3087e4a6c22d850f0196039c2c687cd0ae2099434f860c805306dc1378c6d1a2e2f7c81b89d50841001e003800100e200a2017c8210053000400481bf023e06dc1378c6d19ae21543f789c6800f002400081bf001a22bc0db826f031221540a487af003a2df46d58129218a039c0644001805e001c000800d00ba023404d80a100a6031c5ec881f0052001c017809b0aee1e8c3d0878b1556014403d40c781ea02f403b8131032902f610090fd02410286004802f011a207c922409b903e2af2046c029183a01743cd8029005e001c00086b3023e2ac4029818114790176014802f000e002455b8c1d040900a604680070002049c004802902be0034457802f0d66047c3d087a30136017459e92891d9e0c7c097809d028205fc0d5817311b60e840f2838880bb001c4578001024e023404d87a302be017404680090002001c01786b3001a0a641f98c6d013a06ac440409b8f461e840af8a9915560fcc63690271a2e027c44a408d811a1bec0038001024e00240af88af15fe2a948888ab716360b4c7678d17173e20cc448408d8136001c00081270012057c4578d19248a1e6c3d1808c8137001c0008127001200a40af88af023e2bfc5528a4922222adc9138ae116362eac1698ecf111e071c2258212805300bc0298001024e22bc00380091a324914014879b0f4625dc046cab100bb0fcc04f80a080530034004802f00a600740d588af248a00040938d19000e1acc08f898322222adc9138ae1013e1e9c01483c711ae423a017c007018e01740af80df011a02f404d878b0f421e8c41f802f00ba2a8206fc05d01be1e8c5d3800702be2f6c5508ab317a21a242b7819081bf002457540bd8012047c10c405d818e02f40008009045a0e1c0a6805c818f02f40038009001a02640fe8107046e07ac0cd8713019610fc22d929b01ce3384550914b0b1902f6004936a802b031c11b8014800f208c00340518c4620f451d8bdd155500568b38aea800f047c00680090002001c00a80f904321e843c58051013620fc16b8aa10ae2163c01740bb96ea03ca04dc0010d66002408f86230c4e18a441e8967154a28ec3d1831f0282236c08c4051801a00240008007002a03e408f8099020e04d411b81eb03360ea410c87130f16116c94d80e719c2262455140158b9a22bc34881ed002a190c151817f03d604c449f8195098204cc15685c10e2610dc07340158d22173405e860f014a1b9c371816d0a0a14ac0bf81eb00f2005409e813105520724172400780a2001c0048d190c4615c40a1876b023e08643cd87a10f4625dc03dc02f107d01460068009000201364578143006b04b415881530661001e0008009001a03d402d8d150856194c0ca8d63028607040d181cb12a21e02000c001006a01ec046804d000e002408f820902be20fc3c587a10f4600bc025805080f7208c003403580f600d40038823001222bc00c8001107e0b5c0af8c6d01b62c341e2811c80f7001c4118009115e00640008aa515aa) (ReplayFast.packedGroup 6 0x1c440248aab0c462d6c79a4049846201d4551402f800a002c000800f0046254c37d8cd30042014c388801d1466293c57f8a97063e22343d087a3009209c40fb80c111c205aa00ec7110002254c017823115e5001600580052512001400e8aab1d9e008c00788230d722af40058af9000228cc4a98739172a01bc95b81090a461a3449388a6803b00140058af9001e008c0109286800b008c0078823001600044a9801d000a2f6c6008d170d0e00dc023912d0002254c888809f132d00de5798aa307e631b436c882c800b003c411800112a61fa439c80050d6600a4023802b1a2e00dc76789a5132d00de0008a1f07e634cc8508be506e2205401ac7af048e2fea015c001144201bc1f98880805300045158ab507e60424037885506e20be43a440058002254c8578047000a2abc5ed8a9d0d121a1c7678996800b011c000800f12a600346ac80fb032e014c00283a9107e18cc453401d90460004669802117b619a40148641003900a65ed895d225a42ba010c001001a1ce40b480199f4a05341c0817f00f203dc0ac400b8002003c01189530df600341c1876b104600ac5198abd003215dc38880291556188c4c480d71e6a0f0c12c80cf087e011444883571c2623344888021001500a64118abd000228cc0068cd300a62a5c1c08a4f00923314084806b0256013406580bc8033003c011882300562af40008a3312a60034012802900322bfc55586b9256e1e8c03786b31d9e1e8408480450a46058a015c00f0046208c3b5800d004e00ac01780a3179e1ce40b487c3010e1c34053869d0e4100be0008953009d00ae0078023004e208c0008953001a014c1c0871100d600bc015815c805f003439c802f022203dc05e40279046000400680250052014c1c0806b002e04bc151817f00f205b401340178002254c9368c6d0f46036c4f88d59002e078408e4029801a0004029838100d600a40a780f7043d00a608880790e2e00da012c73902d200f40ed8186804700a4011931d004600a49444023872e00a40118019001e00040068035004a019c5554025805207b40118019001e000400681a10b8601b4083821502a61c4c213816080470e5c3b58029001e1bec0118bdb0d0a1a0c012807313062a9476780758c4626240e98f34804b008c0148bdb0d061a14337800f004a01ce3d0871118da0fcc86a8432804b00348888ad510aa20dc03640238052003c000800d00462f6c3348aeb12a6009403883e50db22e7c6368a2900de081a012c4e316ee338430a84d902e9008e550800d00460adc5d6817f0d59008e00680e9001e0004012802300e641fc07e407182fe01c200ec60f0c1a20bc00e407187420e7c0b68e10809f1c44015c7a3017500a61cb8029001e013c0158af080df00040ec83f1012201c420f402b8b4e1fa40078001005601bc4a98ae9008e0fcc5cf8075008e35640f18799002d01d644085b1012201c61d480cb043d01be0008a288057003c37d86230ae226242c782d71d9e3cd4280802b1121013e000800d009e019e4c483a913ae087a027c71b02d207bc01e804f01d21a7c30a850902fd00a61cb8029001e00040068aa102d20e04035806d00ce2bc2036c5c3012a0382035c077026205ea033c00f02d200044a98bdb15a2356433c8a2907e6291457481e3020a011c00b4029872e2a840078169000200341c0825d037a00a40178af08053170c04a802903ad00be0ed8b2f0f9500a6044813101c1004e2b880ee801f004c03880130332003c0f3879303e21e540178029008900be0338013036e003c0f3870504de2152014c013005e00a40e18823035e09bc8194067802600bc0db8d1700fd011e1fa8e6c801f004c01481c3000207140db819903e2003c0df8c6d008e2dd42b89143032e03bc2de4047802600040e281990052070c0078149008e06dc0df8c6d03e201940b2831f104606bc4d28d17032e16f40ee90310845019600681b704de018c42a88570f5e19a408d82a302a60ac43bf86090749011e00981b70052070c000800f037e07c40dd827304de31b44f88d59040e2154210831d0fe2062a007c013001e003401e81490ed61fa40db805f00fd00f607881530165003e3f4800d0ed6004c01481c3000206dc0dd8273001e35640f78149007a0f941d0817f09c64d3201ec85517d21d22014c02f103e00a40a18013036e00bc014800d104609bc0d7806f000500a6017881f002600a40db8057104600ba014c02f002600a40f38001038a07c44578823036e06bc68b804702ca0194137803d17ca042444790a1173e06c43de833f1f72225a032c8af0325011e0008013038a00bc0148823035e22bc0db81e703e2098c137819317ca0424850837104061ef419e833f03623ee439440298002004c0e28033036e001c0178823005100be0098148805324a40d740138026207c017401380260202013cc79003e183a00ec1ed0115004e00980470ed600a403280010026011c1c0802f001a00744a78173004e20fc1d484c11ad609d4158811b02b218540d28af480cb004c6c78013008e1dac014800d005e018c0098047003a253c0b98027107e0ea42608d6b07420ac408d8615039e0a8c27184eb00ca069a013c617017e009a031c0d11691011e0408047005e208c3b580130002491405a879b144e24a45584047801a00bc0098003803a))) (q (q (ReplayFast.packedGroup 5 0x2dc002400d8016000c00480050e4600040068cd30032122a005c003000a0f7444580810006001444383bb07ba002400088230016044c00780610e5a478c8f288b88017000c00283dd08620024006805903b60142001c003000f207c00440038012014c0408007000a000c439800b002a188c79a8703048600fa00ac009001a018c0038823002e2f6c334811b0c860a8c0bf80710562045c98f84c08017030c57340038012001c00280011046000c0ae87250015000e00680090006001e00480531116020400a8009000e010c411876b0fd2000402f804b144232f4007801a802b020402e8007800e005404080091046007200ac007010200244118014803b1fa400480050ed6010c02f803f0e562a1200dc36915b50056004804301060da2003c007010100260048005002a0024002801b039a00460028723000200340a68949002205fc03c838103bd006e0b48008802703dc0884009800a04540048148801f00044a98005001a1dac01e8623068e3cd44c480130a021c0c16b8890801700fc5734005800a207c0a4800b000a22bc00780010036087c06580d71541006e002800b115e0ea44c48aa08017002c0068005005a0004457800f003a087c01980f7020e00bc204808900361d4c011402f805a00340078001001600740198107043e03dc1cf9207011234c4011c07908ca088200ec03902fd002e002802d000200c401788af02e2254c38887a30f4200740a088d30016008c3359224806300340078169006605fc01880398ca60482018c02f006100ce006800f000a00041c0806b115e087c0c680f7024600cc0aa813f018900ce457839f07420af4062809702f100c6007800d075205fc41f84651292185c0d4402f90420012016c005001e00040068033005a00bc10f80f703d2044403c8131056201ac172828d031900be0bf814f03d100b60028033104222bc000817112a61e8c3d087110282234c005801d0b76008e00288af000245a406e401d800a22bc00087a10e221e8c4a9814111a6002c022800f155e01bc30e81e3005a2732005c001001a0e0c5108a250c3a0152002c00f0002003400281f1038a06dc00e800b004606fc636826f00de215481e8b9f0f5e079c0e890df104606bc0c98057214201940978039070205fc03c8425030603ac0ac4023800a002c0db8157001e001400e800b000207140e1826f0e7205340068823035e064c08482a306e200c40528068803b00140db8001038a07c4007800b19a606c4010826f037e31b45cf806f03a2208c0d7810921423ee401c400b829200160058005004600749444023805e00140058001001e008c4a986fb0fd2) (ReplayFast.packedGroup 4 0x1c0058739029a003c87e8fa500f2004c45780110b4611740bb810e801f002c40f800e8023002c0038cd3004a0102007c00700161ce40a68fa519a6014c055400780022e4c00088c9000e0e64006819e800f000c000800f000e09a401e829c801f00043e788c8800f000400383f9120a2b34006c8230015001e0008b9300020434007800d00161f0c003400f8002003409388c9001624141f68823033d0036001800d03b60674005400d80b6000400581f303b60034072810c801b0004464890507da202c556800b80022a22004cc1d0bc1001e0928240800b0004086400383aa00060028723000600040df824b0e6609240b24001800e0004004800b000606dc0e280050e46208c0d7826f00420032005c003036e002413780850016000c004800503f2066439581b104de06dc00081c50e46080c41181af001b09940848855006a0dc2005c00902de000e00287230016004410e88af0002000c004800b001e254c008800d000a208c00a83eb134a009c2b78bab028a00da00ac00f000600140548b3c8023003c006800300760012007c009103e004400b80010016019c0088005000602bc00080170012002c3f48015001e1acc4a9882300523b3c0238799020600aa00ac0030016004400a4017801a000c06980048023002c0018010802b)) (q (ReplayFast.packedGroup 2 0xe00380030002241400489ed1049003e151811a8013001c001800b00021e6c0298268800f001c0008760800f00045c98001000e23240068008800f000400388af00160e6400287c3007a3c2c0018001120a0ec4205838c800f000403e800b103e0004003800b0e720534007806d0bc2004460e88c88023) (ReplayFast.packedGroup 1 0x2800b103e0004464800d0bc23074005800100060034464809d129e05cc003812f003e05fc26082750562003a003c00115c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h27 h28 h32 h44 h51 h54 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2904,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),(R Z4004 u51 51),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 Z293 7),Z3307,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z987,Z4089,Z987,Z987⟩,Z1774,Z2395⟩,⟨⟨Z474,Z3632,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u54 (R u6 Z1924 6) 54),Z2551⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1426 u91 91) u96 96),Z2117,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3037 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z4022,Z866,Z866⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,(R Z4117 u51 51),Z1013,Z1013⟩,(R (R Z1823 u44 44) u164 164),Z2420⟩,⟨⟨Z528,Z3743,Z528,Z528⟩,Z1186,(R u7 Z1974 7),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3947,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z4040,Z895,Z895⟩,Z1695,Z2356⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4133,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1846,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,(R u57 Z1234 57),Z2011,Z2678⟩,⟨⟨(R u71 Z714 71),(R Z3967 u51 51),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),(R Z2218 u105 105),(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3244 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u91 91),Z4058,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1731,Z2377⟩,⟨⟨Z443,Z3491,Z443,Z443⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1884,Z2481⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),Z2049,Z2694⟩,⟨⟨(R u32 Z755 32),Z3984,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1531 u96 96),Z2270,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2908 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z4008,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2311⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3316 u96 96),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4105,Z992,Z992⟩,Z1780,Z2401⟩,⟨⟨(R u27 Z484 27),Z3642,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3934,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,(R Z4026 u51 51),Z872,Z872⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1828,Z2429⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3752,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1202,(R Z1979 u167 167),Z2660⟩,⟨⟨Z682,Z3955,Z682,Z682⟩,Z1481,Z2183,(R u54 Z2776 54)⟩⟩,⟨⟨⟨Z161,(R (R Z3208 u118 118) u125 125),Z161,Z161⟩,⟨(R u27 Z900 27),Z4044,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1704,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1850,Z2466⟩,⟨⟨Z572,Z3896,Z572,Z572⟩,Z1277,Z2019,Z2682⟩,⟨⟨(R u71 Z723 71),Z3971,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2254,Z2836⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3254 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4062,Z957,Z957⟩,Z1742,Z2382⟩,⟨⟨Z451,Z3501,Z451,Z451⟩,⟨(R u7 Z1113 7),(R Z4153 u51 51),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,Z2485⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R u27 Z1336 27),Z2060,Z2699⟩,⟨⟨Z772,Z3992,Z772,Z772⟩,(R u32 Z1536 32),Z2275,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z4012,Z847,Z847⟩,(R (R Z1585 u91 91) u96 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3320,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z997,Z4109,Z997,Z997⟩,Z1796,Z2409⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,Z1158,(R Z1952 u118 118),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3095,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z4030,Z878,Z878⟩,(R u1 Z1656 1),Z2343⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,Z1837,Z2434⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,(R Z1215 u96 96),(R u71 Z1994 71),Z2664⟩,⟨⟨(R u7 Z694 7),Z3959,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1485 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2808⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z925,Z4049,Z925,Z925⟩,Z1716,Z2365⟩,⟨⟨Z427,Z3445,Z427,Z427⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4141 u51 51),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1866,Z2472⟩,⟨⟨Z577,Z3902,Z577,Z577⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2033,Z2686⟩,⟨⟨(R u71 Z730 71),Z3975,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2260,Z2840⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z976 u28 28) u148 148),Z4081,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,Z1746,Z2386⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,⟨(R u7 Z1122 7),(R Z4157 u51 51),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u57 Z2070 57),(R u54 Z2704 54)⟩,⟨⟨(R Z790 u96 96),Z3996,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),Z2280,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z4016,Z856,Z856⟩,(R u32 Z1595 32),Z2330⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,Z1800,Z2413⟩,⟨⟨(R Z524 u91 91),Z3689,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 Z1172 32),(R u7 Z1967 7),(R u123 Z2629 123)⟩,⟨⟨(R u70 Z667 70),Z3943,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2161,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z4036,Z886,Z886⟩,(R u65 Z1673 65),Z2351⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,Z1841,Z2444⟩,⟨⟨Z563,Z3818,Z563,Z563⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2674⟩,⟨⟨(R u7 Z701 7),Z3963,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R u123 Z2202 123),Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),Z4054,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1724,Z2369⟩,⟨⟨Z434,Z3471,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1879,Z2476⟩,⟨⟨Z590,Z3906,Z590,Z590⟩,Z1309,Z2042,Z2690⟩,⟨⟨(R u32 Z745 32),Z3980,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1526,Z2266,Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3298,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4085,Z982,Z982⟩,(R Z1769 u51 51),Z2390⟩,⟨⟨Z468,Z3548,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),(R Z2511 u51 51)⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R u57 Z2078 57),Z2713⟩,⟨⟨(R u1 Z798 1),Z4000,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),(R (R Z2297 u61 61) u173 173),Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2905,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z809 1),Z4005,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1552 27),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 Z295 7),(R Z3312 u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4102,Z988,Z988⟩,Z1775,Z2396⟩,⟨⟨(R u27 Z477 27),Z3633,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2553 54)⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2124,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z35,(R u123 (R u121 Z3039 121) 123),Z35,Z35⟩,⟨Z868,Z4023,Z868,Z868⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,(R (R Z1824 u44 44) u164 164),Z2421⟩,⟨⟨Z529,Z3746,Z529,Z529⟩,Z1190,(R u7 Z1976 7),Z2647⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R (R Z2168 u105 105) u122 122),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z4041,Z896,Z896⟩,Z1696,Z2357⟩,⟨⟨(R u65 Z396 65),Z3420,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),(R Z4134 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1847,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,(R u57 Z1235 57),Z2013,Z2679⟩,⟨⟨(R u71 Z717 71),(R Z3968 u51 51),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),Z2250,Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4059,Z951,Z951⟩,Z1733,Z2379⟩,⟨⟨Z446,Z3495,Z446,Z446⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2482⟩,⟨⟨Z607,Z3915,Z607,Z607⟩,(R (R Z1320 u89 89) u122 122),Z2051,Z2695⟩,⟨⟨(R u32 Z758 32),Z3987,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1533 u96 96),Z2272,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2909 u118 118),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z4009,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1581 u91 91) u96 96),Z2317⟩,⟨⟨(R u71 Z301 71),Z3317,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z4106,Z994,Z994⟩,Z1783,Z2404⟩,⟨⟨(R u27 Z490 27),Z3644,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2583⟩,⟨⟨(R u6 Z647 6),Z3935,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1449 u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z4027,Z873,Z873⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,Z1829,Z2430⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3754,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R Z1210 u96 96),(R u71 Z1988 71),Z2661⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,(R u32 Z1482 32),Z2185,(R u54 Z2777 54)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3209 u118 118) u122 122) u125 125),Z162,Z162⟩,⟨(R u27 Z903 27),Z4045,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1705,Z2361⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4138,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1851,Z2467⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,Z1286,Z2022,Z2683⟩,⟨⟨(R u71 Z726 71),Z3972,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2255,Z2837⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3255 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4078,Z963,Z963⟩,Z1743,Z2383⟩,⟨⟨Z453,Z3505,Z453,Z453⟩,⟨(R u7 Z1116 7),(R Z4154 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,Z2486⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2061,Z2700⟩,⟨⟨Z778,Z3993,Z778,Z778⟩,(R u32 Z1537 32),Z2276,(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z4013,Z849,Z849⟩,(R Z1586 u91 91),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3321,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4110,Z998,Z998⟩,Z1797,Z2410⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,Z1163,Z1958,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3940,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1453 u61 61) u157 157),Z2154,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3096,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z4031,Z880,Z880⟩,(R u1 Z1659 1),Z2345⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,(R Z4126 u51 51),Z1041,Z1041⟩,Z1838,Z2435⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1997 71),Z2665⟩,⟨⟨(R u7 Z695 7),Z3960,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2809⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z928,Z4051,Z928,Z928⟩,Z1720,Z2366⟩,⟨⟨Z428,Z3446,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4142,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,Z2473⟩,⟨⟨Z578,Z3903,Z578,Z578⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2034,Z2687⟩,⟨⟨(R u71 Z732 71),Z3976,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2261,Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3291,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z4082,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,Z1748,Z2387⟩,⟨⟨Z460,Z3524,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,Z1415,(R u57 Z2072 57),(R u54 Z2706 54)⟩,⟨⟨(R Z791 u96 96),Z3997,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),Z2281,(R u54 Z2875 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z4018,Z858,Z858⟩,(R u32 Z1601 32),Z2331⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,Z1806,Z2416⟩,⟨⟨(R Z525 u91 91),Z3690,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1174 32),(R u7 Z1968 7),Z2630⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R (R Z2164 u105 105) u122 122),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z4037,Z889,Z889⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1842,Z2450⟩,⟨⟨Z564,Z3820,Z564,Z564⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),Z2675⟩,⟨⟨(R u7 Z703 7),Z3964,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,(R u123 Z2204 123),Z2820⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z4055,Z947,Z947⟩,Z1725,Z2371⟩,⟨⟨Z437,Z3472,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4146,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1880,Z2477⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,Z1312,Z2043,Z2691⟩,⟨⟨(R u32 Z749 32),Z3981,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1528 u96 96),Z2267,Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3301,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z4086,Z983,Z983⟩,(R Z1771 u51 51),Z2392⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨(R Z630 u69 69),(R Z3927 u51 51),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2080 57),Z2719⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1546 27),(R Z2298 u173 173),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2906 u118 118),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z4006,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1553 27),Z2304⟩,⟨⟨(R u7 Z296 7),(R Z3313 u96 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z4103,Z989,Z989⟩,Z1777,Z2398⟩,⟨⟨Z478,Z3635,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),(R u54 Z2554 54)⟩,⟨⟨(R u6 Z641 6),Z3932,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,Z2126,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R Z3050 u91 91) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z4024,Z870,Z870⟩,Z1640,Z2336⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4119,Z1022,Z1022⟩,(R (R Z1825 u44 44) u164 164),Z2422⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,Z1193,(R u7 Z1977 7),Z2658⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),(R Z2169 u122 122),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z4042 u51 51),Z897,Z897⟩,Z1698,Z2358⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,Z1848,Z2463⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,Z1269,Z2016,Z2680⟩,⟨⟨(R u71 Z720 71),Z3969,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2251,Z2834⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4060,Z952,Z952⟩,Z1736,Z2380⟩,⟨⟨Z448,Z3498,Z448,Z448⟩,⟨(R Z1105 u118 118),Z4151,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1889,Z2483⟩,⟨⟨Z609,Z3916,Z609,Z609⟩,(R Z1321 u122 122),Z2054,Z2697⟩,⟨⟨Z761,Z3988,Z761,Z761⟩,Z1534,Z2273,Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z4010,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3318,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,(R Z4107 u51 51),Z995,Z995⟩,Z1794,Z2406⟩,⟨⟨(R u27 Z493 27),Z3645,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1155 71),(R u70 Z1946 70),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3086 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z4028,Z875,Z875⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4123,Z1035,Z1035⟩,Z1831,Z2431⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3756,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R Z1213 u96 96),(R u71 Z1991 71),Z2662⟩,⟨⟨(R u7 Z688 7),Z3957,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),Z2188,(R u54 Z2778 54)⟩⟩,⟨⟨⟨Z163,(R (R Z3210 u118 118) u122 122),Z163,Z163⟩,⟨(R u27 Z909 27),Z4046,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1707,Z2362⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4139,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1852,Z2469⟩,⟨⟨Z575,Z3900,Z575,Z575⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2025,Z2684⟩,⟨⟨(R u71 Z727 71),Z3973,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2256,Z2838⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3256 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z973 u28 28) u148 148),Z4079,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1744,Z2384⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u7 Z1118 7),(R Z4155 u51 51),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2063,(R u54 Z2701 54)⟩,⟨⟨(R Z786 u96 96),Z3994,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1538 32),Z2277,(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z4014,Z850,Z850⟩,(R u32 Z1589 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z4111,Z999,Z999⟩,Z1798,Z2411⟩,⟨⟨Z513,Z3665,Z513,Z513⟩,(R u32 Z1168 32),(R u7 Z1962 7),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3941,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1454 u61 61) u157 157),Z2156,(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z88,Z3097,Z88,Z88⟩,⟨Z882,Z4032,Z882,Z882⟩,(R Z1661 u161 161),Z2346⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,Z1839,Z2437⟩,⟨⟨Z559,Z3816,Z559,Z559⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2666⟩,⟨⟨(R u7 Z697 7),Z3961,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2810⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z189,Z189⟩,⟨Z931,Z4052,Z931,Z931⟩,Z1721,Z2367⟩,⟨⟨Z431,Z3469,Z431,Z431⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4143,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1875 u5 5),Z2474⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,Z1306,Z2035,Z2688⟩,⟨⟨Z735,Z3977,Z735,Z735⟩,Z1517,Z2262,Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3292,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4083,Z978,Z978⟩,Z1751,Z2388⟩,⟨⟨Z463,Z3545,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,Z1416,(R u57 Z2074 57),(R u54 Z2707 54)⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R u32 Z1543 32),Z2283,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z4020,Z860,Z860⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,Z1812,Z2418⟩,⟨⟨(R Z526 u91 91),Z3691,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1178 32),(R u7 Z1971 7),(R u123 Z2638 123)⟩,⟨⟨(R u70 Z670 70),Z3945,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R Z2165 u105 105),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z3178 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z4038,Z892,Z892⟩,(R (R Z1687 u105 105) u113 113),Z2354⟩,⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1843,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),Z2676⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),(R u123 Z2215 123),Z2821⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3242 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u91 91),Z4056,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1727,Z2372⟩,⟨⟨Z440,Z3488,Z440,Z440⟩,⟨(R u70 Z1091 70),(R Z4147 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,Z2478⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R (R Z1317 u89 89) u122 122),Z2045,Z2692⟩,⟨⟨(R u32 Z751 32),Z3982,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1529 u96 96),Z2268,Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3302,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z4087,Z984,Z984⟩,(R Z1772 u51 51),Z2393⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2547 54)⟩,⟨⟨(R Z631 u69 69),(R Z3928 u51 51),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2081 57),Z2742⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1547 27),(R (R Z2299 u61 61) u173 173),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2907 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z4007,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2306⟩,⟨⟨(R u7 Z297 7),(R Z3315 u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4104,Z990,Z990⟩,Z1778,Z2399⟩,⟨⟨(R u27 Z480 27),Z3641,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R u54 Z2560 54)⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,Z2135,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z871,Z4025,Z871,Z871⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4120,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1826,Z2424⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,Z1196,(R u7 Z1978 7),Z2659⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1480 u89 89) u125 125),Z2170,(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z141,(R (R Z3207 u122 122) u125 125),Z141,Z141⟩,⟨Z898,Z4043,Z898,Z898⟩,Z1701,Z2359⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4136,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1849,Z2464⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,Z1275,Z2017,Z2681⟩,⟨⟨(R u71 Z721 71),Z3970,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2253,Z2835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4061,Z954,Z954⟩,Z1741,Z2381⟩,⟨⟨Z450,Z3500,Z450,Z450⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,Z1890,Z2484⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,(R u27 Z1334 27),Z2059,Z2698⟩,⟨⟨Z769,Z3991,Z769,Z769⟩,(R u32 (R u27 Z1535 27) 32),Z2274,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2911 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z4011,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3319,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z4108,Z996,Z996⟩,Z1795,Z2408⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,(R u71 Z1156 71),(R u70 Z1949 70),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3937,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z4029,Z876,Z876⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,Z1836,Z2433⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3757,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R Z1214 u96 96),(R u71 Z1993 71),Z2663⟩,⟨⟨(R u7 Z691 7),Z3958,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1484 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2806⟩⟩,⟨⟨⟨Z164,Z3211,Z164,Z164⟩,⟨(R Z921 u51 51),Z4047,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1710,Z2363⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,Z2471⟩,⟨⟨Z576,Z3901,Z576,Z576⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2028,Z2685⟩,⟨⟨(R u71 Z729 71),Z3974,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2258,Z2839⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3257,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z975 u28 28) u148 148),Z4080,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1745,Z2385⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨(R u7 Z1120 7),(R Z4156 u51 51),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u57 Z2067 57),(R u54 Z2703 54)⟩,⟨⟨(R Z789 u96 96),Z3995,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),Z2278,(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z4015,Z854,Z854⟩,(R u32 Z1590 32),Z2329⟩,⟨⟨(R u71 Z311 71),Z3325,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4112,Z1000,Z1000⟩,Z1799,Z2412⟩,⟨⟨(R Z521 u91 91),Z3670,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1170,(R u7 Z1965 7),(R u123 Z2625 123)⟩,⟨⟨(R u70 Z664 70),Z3942,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2158,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z4034,Z884,Z884⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,Z1840,Z2439⟩,⟨⟨Z562,Z3817,Z562,Z562⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2667⟩,⟨⟨(R u7 Z700 7),Z3962,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2201,Z2814⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z190,Z190⟩,⟨Z937,Z4053,Z937,Z937⟩,Z1722,Z2368⟩,⟨⟨Z433,Z3470,Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4144,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1876 u5 5),Z2475⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,Z1307,Z2040,Z2689⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,Z1525,Z2264,Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3293,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,(R Z4084 u51 51),Z981,Z981⟩,Z1757,Z2389⟩,⟨⟨Z466,Z3546,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,(R u57 Z2076 57),Z2712⟩,⟨⟨(R u1 Z795 1),Z3999,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1544 32),Z2289,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z4021,Z863,Z863⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2333⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,(R (R Z1820 u44 44) u164 164),Z2419⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,(R u32 Z1181 32),(R u7 Z1973 7),(R u123 Z2640 123)⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z4039,Z894,Z894⟩,Z1693,Z2355⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z4132,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1845,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3824,Z566,Z566⟩,(R u57 (R u27 Z1232 27) 57),Z2005,Z2677⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),(R u123 Z2216 123),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u123 Z3243 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z949 u91 91),(R Z4057 u51 51),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1730,Z2374⟩,⟨⟨Z442,Z3489,Z442,Z442⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1883,Z2480⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1318 u89 89) u122 122),Z2048,Z2693⟩,⟨⟨Z752,Z3983,Z752,Z752⟩,(R Z1530 u96 96),Z2269,Z2853⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3304,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4088,Z986,Z986⟩,Z1773,Z2394⟩,⟨⟨Z473,Z3613,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),(R u54 Z2548 54)⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,(R (R Z1424 u91 91) u96 96),(R u57 Z2083 57),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u1 Z806 1),(R Z4003 u51 51),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,(R (R Z2300 u61 61) u173 173),Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
