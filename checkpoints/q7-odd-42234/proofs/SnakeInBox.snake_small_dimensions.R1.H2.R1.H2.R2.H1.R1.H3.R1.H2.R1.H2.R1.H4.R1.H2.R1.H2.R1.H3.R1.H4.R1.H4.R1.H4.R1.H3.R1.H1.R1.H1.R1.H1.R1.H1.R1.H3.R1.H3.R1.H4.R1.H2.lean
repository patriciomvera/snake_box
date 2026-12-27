import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 136350717116456) (lf 56628003266595) (lf 56628003266595)) (lf 44535120453701) (lf 62129454227529)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 16040714443) (lf 69826572574827)) (node (node (lf 10330320810210796666888) (lf 1105925) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136351858458776) (lf 9150593986187843240088) (lf 3080313)) (node (node (lf 12819112095) (lf 16107233392) (lf 12819112095) (lf 12819112095)) (lf 175926021685296) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 10920940888539839889416) (lf 109963645616186) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 132505178595529) (lf 140203907735787)) (node (node (lf 7969822190145161560200) (lf 14227767301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124085) (lf 14698586269) (lf 1024059)) (node (node (lf 6509830169) (lf 14227767313) (lf 6509830169) (lf 6509830169)) (lf 55531042021443) (lf 15101321425) (lf 3195149))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 125357748158536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 129207314768067) (lf 9150634525732254580904)) (node (node (lf 86321931657363) (lf 3195245) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 14564368533) (lf 9372026984762365821102)) (node (node (lf 120409073868947) (lf 16643981317) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 1826911) (lf 69826438225983)) (node (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 125908377247941) (lf 6778560549) (lf 3277077))) (node (node (node (lf 1417349) (lf 3375433) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 1695823) (lf 8389484645)) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (lf 103366442524836) (lf 123709622509769) (lf 1153054011731804368)) (node (node (lf 12684894365) (lf 13422878792) (lf 12684894365) (lf 12684894365)) (lf 8523341871) (lf 105785658228184424664121374) (lf 141304358969585)) (node (node (lf 125905692565667) (lf 128653061865496) (lf 125905692565667) (lf 125905692565667)) (lf 98531217785703672605851654) (lf 16040927463) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 109963242962996) (lf 96218610196643) (lf 96218610196643)) (lf 12101532530700077023300) (lf 57731139051561)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 1261025489527668744) (lf 1089553) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124075) (lf 1558297154224209946) (lf 17249018073)) (node (node (lf 14966579355) (lf 16912539772) (lf 14966579355) (lf 14966579355)) (lf 1597507) (lf 9371954918371161194654) (lf 3350935))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 50029725442067) (lf 14630469637) (lf 50029725442067) (lf 50029725442067)) (lf 33539064504349) (lf 16980386005) (lf 876635)) (node (node (lf 725166411895472272) (lf 14630469649) (lf 725166411895472272) (lf 725166411895472272)) (lf 55531042086981) (lf 141302345490593) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 3391811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 1053962173263995074) (lf 7449960523)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 797232803100295312) (lf 52232641372183) (lf 7584211049)) (node (node (lf 981886983818403986) (lf 17046683653) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429913260) (lf 53332690034719) (lf 17249067199)) (node (node (lf 55528357404707) (lf 17046683665) (lf 55528357404707) (lf 55528357404707)) (lf 8412670172896167501956) (lf 15571132580) (lf 3277079))) (node (node (node (lf 1679533) (lf 3490121) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5302214727) (lf 8389533797)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 123709622493385) (lf 9445818464106941382832)) (node (node (lf 1548445) (lf 14362402902) (lf 1548445) (lf 1548445)) (lf 8523341855) (lf 140202833862875) (lf 141304224751841)) (node (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520195) (lf 1908841) (lf 3359011)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 1035923583082487942) (lf 123157382692916) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12101532530700077006856) (lf 66527500509225)) (node (node (lf 1319057) (lf 3359067) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 62128917192783) (lf 61030076833871)) (node (node (lf 119309428007061) (lf 11274616837) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 122610245001371) (lf 16711884985)) (node (node (lf 8191210140627843104918) (lf 11274616849) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13356277955) (lf 1843297) (lf 3514795))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 131953878499386) (lf 128105521160357) (lf 128105521160357)) (lf 12175328519692063703115) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8855446076609772716176) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 15301640197) (lf 102815008792731) (lf 102815008792731)) (lf 8389107757) (lf 16980287693) (lf 2072701)) (node (node (lf 1335331) (lf 15301640209) (lf 1335331) (lf 1335331)) (lf 117111478853827) (lf 17248821457) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736881380318609451) (lf 119860995244116) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 663629) (lf 15973834922)) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 1540282755446259734) (lf 7583965233)) (node (node (lf 4093911069) (lf 1187975) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 69825498701903) (lf 17114718431)) (node (node (lf 55528894308389) (lf 102264782405656) (lf 55528894308389) (lf 55528894308389)) (lf 47834058006599) (lf 1892455) (lf 3490073))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 138552827412566) (lf 3020251173) (lf 3020251173)) (lf 7449731143) (lf 8389533741)) (node (node (lf 118208171532435) (lf 3309947) (lf 118208171532435) (lf 118208171532435)) (lf 20804059158) (lf 119311307448473) (lf 2040023)) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (lf 139650796044462) (lf 123710025162911) (lf 1157564759124410592)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211393151171) (lf 57731273498665) (lf 3195173)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 131953475846196) (lf 22542605918217) (lf 22542605918217)) (lf 128107668906181) (lf 128108608659625)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 62128917192777) (lf 110620845065368920025317422)) (node (node (lf 7969714099905612644488) (lf 12482723845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 16980386011) (lf 1153058409375531192)) (node (node (lf 6509830175) (lf 12482723857) (lf 6509830175) (lf 6509830175)) (lf 1613893) (lf 1585320401457250336) (lf 3211529))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 116561655005256) (lf 128104984289417) (lf 128104984289417)) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (lf 186922681532436) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 15704342533) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665325) (lf 1135030266031145116) (lf 2089087)) (node (node (lf 11208532131) (lf 15704342545) (lf 11208532131) (lf 11208532131)) (lf 125908377182403) (lf 141302345375905) (lf 3522835))) (node (node (node (lf 1286289) (lf 3211591) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 1679563) (lf 7584178277)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 8523341883) (lf 52232909938719) (lf 1153061708313116862)) (node (node (lf 95119098552483) (lf 119856968712216) (lf 95119098552483) (lf 95119098552483)) (lf 56630151012419) (lf 1612349146718330918) (lf 3244315))) (node (node (node (lf 1433735) (lf 3375445) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 126458467762266) (lf 4094009381) (lf 4094009381)) (lf 14966989007) (lf 13429788193594112835628)) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 136904298930329) (lf 139654621610198)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 4228358177) (lf 140202699612375) (lf 3162371)) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 8486466154191170060422) (lf 66527500755017) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3506473) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 138549740404776) (lf 6912532515) (lf 6912532515)) (lf 40136939708425) (lf 62129454227497)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 14966972615) (lf 62129856929871)) (node (node (lf 1261025489527685140) (lf 1089543) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136351858360472) (lf 9150593986187843141784) (lf 25233924200)) (node (node (lf 14966595743) (lf 16643981319) (lf 14966595743) (lf 14966595743)) (lf 175926021685280) (lf 140202699579551) (lf 3260675))) (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 10920940892388331929608) (lf 116560715481146) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 132506252353743) (lf 132507192090831)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 16980336845) (lf 1040491)) (node (node (lf 87046200935750735069642768) (lf 14228267092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 46734412161093) (lf 17248821471) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 126457259802696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 981897982156300482) (lf 9150666052579047833768)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 14295802005) (lf 9372026984762097385646)) (node (node (lf 837756402579759250) (lf 16644087928) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 53332690034775) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 16644186232) (lf 29139809902627) (lf 29139809902627)) (lf 7822338331541218279556) (lf 1603338648727093284) (lf 3326229))) (node (node (node (lf 1679493) (lf 3408201) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (lf 5436465223) (lf 7181475917)) (node (node (lf 2080563219) (lf 3506553) (lf 2080563219) (lf 2080563219)) (lf 103366442524820) (lf 123709622509721) (lf 1153054011731804336)) (node (node (lf 1319069) (lf 14227767303) (lf 1319069) (lf 1319069)) (lf 8523341855) (lf 105785658223678075989245982) (lf 141304358969569)) (node (node (lf 125906229436579) (lf 131951596797976) (lf 125906229436579) (lf 125906229436579)) (lf 98531217821735768159698950) (lf 15638257831) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 116560312827956) (lf 127004935774371) (lf 127004935774371)) (lf 12101424440460528091144) (lf 66528037642313)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 846773498580123812) (lf 131956428636256) (lf 846773498580123812) (lf 846773498580123812)) (lf 1712209) (lf 69826572574799)) (node (node (lf 101715094462601) (lf 1187973) (lf 101715094462601) (lf 101715094462601)) (lf 11584834534455803985946) (lf 14967070923) (lf 17249018041)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 4765294659) (lf 9371954918371161129118) (lf 3416479))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 125356808634426) (lf 128105521160359) (lf 128105521160359)) (lf 1663051) (lf 132506789388457)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 10404224882845128286226) (lf 14630821978) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074925) (lf 15101239453) (lf 876603)) (node (node (lf 1008894837821505680) (lf 14630920282) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 97926090784102505085681668) (lf 15101272273) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 3424579) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841543503907) (lf 138551887888456) (lf 25841543503907) (lf 25841543503907)) (lf 1679437) (lf 7449960491)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328720) (lf 188022797295686) (lf 7584211025)) (node (node (lf 1286173) (lf 17046741118) (lf 1286173) (lf 1286173)) (lf 1135011022429913244) (lf 53332690001999) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 17046839422) (lf 55528894275619) (lf 55528894275619)) (lf 1630279) (lf 127558718357668) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6375989323) (lf 7584129101)) (node (node (lf 87421443301523) (lf 3195259) (lf 87421443301523) (lf 87421443301523)) (lf 4228177943) (lf 136904298930389) (lf 1153054011328954544)) (node (node (lf 1302559) (lf 14630469639) (lf 1302559) (lf 1302559)) (lf 140200551866543) (lf 123710025195679) (lf 141304224686305)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 118211393167559) (lf 62129454243941) (lf 3391779)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 125356405981236) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 101715631349897) (lf 11275378728) (lf 101715631349897) (lf 101715631349897)) (lf 105015911211163) (lf 122060489179290) (lf 141303956185305)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 13624713411) (lf 53332689952801) (lf 3547567))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 136351925076026) (lf 128104447385737) (lf 128104447385737)) (lf 113813212455107) (lf 136905372803273)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 1744981) (lf 131407411994831)) (node (node (lf 120407194837147) (lf 15301910628) (lf 120407194837147) (lf 120407194837147)) (lf 8389107741) (lf 16980287645) (lf 1024061)) (node (node (lf 2617548835) (lf 15302008932) (lf 2617548835) (lf 2617548835)) (lf 125907571876035) (lf 15101206689) (lf 3293455))) (node (node (node (lf 368669) (lf 3195205) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 123159530176596) (lf 96218878664867) (lf 96218878664867)) (lf 630853) (lf 130857655943338)) (node (node (lf 7822122132367603810436) (lf 3457393) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328817643556) (lf 1540282755446259734) (lf 13577312605488242360368)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 516155) (lf 69825498701855) (lf 17114718399)) (node (node (lf 55528894341157) (lf 109961363914776) (lf 55528894341157) (lf 55528894341157)) (lf 56630151028807) (lf 57731273252903) (lf 3522841))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (lf 7449862223) (lf 8389435469)) (node (node (lf 963853893275631750) (lf 3416479) (lf 963853893275631750) (lf 963853893275631750)) (lf 170428463366166) (lf 136903762026649) (lf 2089191)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 139650796044446) (lf 140202833862863) (lf 1157564759124345056)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 127008023044291) (lf 66528037642343) (lf 3227941)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 128106595131529) (lf 136905372803303)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 101553310987325458780586000) (lf 110621361578709332567638062)) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643761306) (lf 15101288605) (lf 1040509)) (node (node (lf 2214830105) (lf 12483436602) (lf 2214830105) (lf 2214830105)) (lf 46734143692867) (lf 1585320401457250336) (lf 3227913))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 128105521160329) (lf 117661166649416) (lf 128105521160329) (lf 128105521160329)) (lf 120410416439491) (lf 9150666052579048063176)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 139654889193596) (lf 7583703085) (lf 7583703085)) (lf 186922681532436) (lf 9372026984762366017742)) (node (node (lf 102815008776339) (lf 15704563818) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 1135030266031079580) (lf 8523735135)) (node (node (lf 11476967587) (lf 15704662122) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 9445746397715736690848) (lf 3178773))) (node (node (node (lf 1417361) (lf 3227975) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 14027432133) (lf 8389533803)) (node (node (lf 1677910035) (lf 3408249) (lf 1677910035) (lf 1677910035)) (lf 103916265447589) (lf 119311441764553) (lf 141303419314353)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 516143) (lf 69825364418639) (lf 141304359002361)) (node (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (lf 56630687883331) (lf 1612345848116068390) (lf 3277083))) (node (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (node (lf 368677) (lf 128657491050586) (lf 368677) (lf 368677)) (lf 16040730831) (lf 13429788190295175299116)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 136903761928345) (lf 2039929)) (node (node (lf 6375858207) (lf 15704342535) (lf 6375858207) (lf 6375858207)) (lf 4228259873) (lf 122610245099679) (lf 3187075)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 8486466157489772093574) (lf 66527500754985) (lf 3375401))))) (node (node (node (node (node (lf 548899) (lf 3522857) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 139649252048936) (lf 6912598055) (lf 6912598055)) (lf 44535120453641) (lf 66527500738633)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 1261021641035644936) (lf 1106053) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1531963) (lf 9150593986187708924056) (lf 25233924200)) (node (node (lf 10671579287) (lf 16644104312) (lf 10671579287) (lf 10671579287)) (lf 175926021586976) (lf 9371954918371161194702) (lf 3293443))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 10920940892388331913224) (lf 117660227125306) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 32437673631771) (lf 14362001413) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 16980336797) (lf 1040475)) (node (node (lf 123705863954589) (lf 14362001425) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 123710025179345) (lf 3260685))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 128656283091016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 118761551593620) (lf 9372022478413690945710)) (node (node (lf 981871590655615122) (lf 16912449541) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 53332690034767) (lf 17249067247)) (node (node (lf 55528088969251) (lf 16912449553) (lf 55528088969251) (lf 55528088969251)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3211543))) (node (node (node (lf 1417373) (lf 3424585) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 123159664394326) (lf 129205167022243) (lf 129205167022243)) (lf 6376005711) (lf 7181475885)) (node (node (lf 5838659603) (lf 3539321) (lf 5838659603) (lf 5838659603)) (lf 101167217803412) (lf 119311441666201) (lf 1085498367650955440)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 8523341883) (lf 123710025195735) (lf 141304358904033)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 113812943986883) (lf 16040911015) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 117659824472116) (lf 783718705347707014) (lf 783718705347707014)) (lf 12101532526851584983048) (lf 66528037642281)) (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 101715094446217) (lf 10200743941) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559979) (lf 14967070875) (lf 16712016089)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 5033730115) (lf 9371954918370892693662) (lf 3449251))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 128104447402121) (lf 126456320278586) (lf 128104447402121) (lf 128104447402121)) (lf 58829040083011) (lf 136904835899593)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 15033171973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094074909) (lf 16980385997) (lf 745531)) (node (node (lf 1008894837821472912) (lf 15033171985) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 97926681079912863791333380) (lf 17248821465) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 3457347) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58826892337187) (lf 139651399532616) (lf 58826892337187) (lf 58826892337187)) (lf 5167996997) (lf 131407411765419)) (node (node (lf 117110136316053) (lf 3375473) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026295952) (lf 188022797295638) (lf 7584210993)) (node (node (lf 2214830107) (lf 1187847) (lf 2214830107) (lf 2214830107)) (lf 1135011022429847708) (lf 69825498701911) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (lf 47833655337027) (lf 15369535652) (lf 3408153))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 7449731147) (lf 7584129069)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 20804255782) (lf 123709622493337) (lf 2089209)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 140200551866527) (lf 123710025162959) (lf 141303956250849)) (node (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007486189767) (lf 66527500755045) (lf 3522851)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 1712273) (lf 3277151) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 119309428007049) (lf 12080021509) (lf 119309428007049) (lf 119309428007049)) (lf 104466222637226) (lf 15101288661) (lf 141303956185273)) (node (node (lf 2214846489) (lf 12080021521) (lf 2214846489) (lf 2214846489)) (lf 13624729795) (lf 193520556818512) (lf 3383707))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 139654083887216) (lf 3288719401) (lf 3288719401)) (lf 22817710148) (lf 131407411994799)) (node (node (lf 102814874558611) (lf 15435874309) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 1135030266031145164) (lf 17249050813)) (node (node (lf 2885984291) (lf 15435874321) (lf 2885984291) (lf 2885984291)) (lf 117111747289283) (lf 17248821409) (lf 3326223))) (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 14027432139) (lf 15772237994)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 169328817643540) (lf 14967038103) (lf 141303419363561)) (node (node (lf 10478020867438799962132) (lf 11275395112) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228341807) (lf 52232909938767) (lf 17114587327)) (node (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 56630687899719) (lf 61029808136231) (lf 3162395))) (node (node (node (lf 1695889) (lf 3260753) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 123159932829786) (lf 4094042157) (lf 4094042157)) (lf 14027448523) (lf 8389435437)) (node (node (lf 963857191877664902) (lf 3359103) (lf 963857191877664902) (lf 963857191877664902)) (lf 101716973658265) (lf 136904298930377) (lf 2089175)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 139650795946142) (lf 140202833862815) (lf 1157564758855909600)) (node (node (lf 2751782947) (lf 119858042454056) (lf 2751782947) (lf 2751782947)) (lf 7896134315035445444742) (lf 62129454243913) (lf 3211559)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 138550545711156) (lf 57727649128487) (lf 57727649128487)) (lf 119311039013001) (lf 132506789404873)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 139653278580836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 101553901283135817486237712) (lf 110621361574202983892762670)) (node (node (lf 7969822186296669536392) (lf 13422362629) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466155389082) (lf 14698586317) (lf 1024107)) (node (node (lf 53328528777241) (lf 13422362641) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715075) (lf 193520556703776) (lf 3260681))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 119860189937736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 129206509461699) (lf 9150666052579048063144)) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 186922681532436) (lf 9372026984762366017710)) (node (node (lf 120407194820755) (lf 16107044869) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 1135026967093543068) (lf 8523735103)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 1876069) (lf 3195157))) (node (node (node (lf 1679505) (lf 3260743) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (lf 1712333) (lf 7584178253)) (node (node (lf 47830433718291) (lf 3424633) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 136903762043093) (lf 132506789224625)) (node (node (lf 1286299) (lf 12483354682) (lf 1286299) (lf 1286299)) (lf 516127) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 56630687948871) (lf 13208364209916567142438) (lf 3326235))) (node (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (node (lf 499757) (lf 131956025983066) (lf 499757) (lf 499757)) (lf 13893198023) (lf 1957999)) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (lf 101716906541208) (lf 9150593986187843240136) (lf 25233924200)) (node (node (lf 10805829787) (lf 15704580202) (lf 10805829787) (lf 10805829787)) (lf 4094042145) (lf 140202699612367) (lf 3195139)) (node (node (lf 6912548903) (lf 128654135607336) (lf 6912548903) (lf 6912548903)) (lf 8486466157489704943750) (lf 57731273269289) (lf 3408169))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 102266661453876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120437257) (lf 66527500738601)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 1261025489527685128) (lf 1187845) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228358203) (lf 1794139) (lf 17249018089)) (node (node (lf 12819095707) (lf 16912449543) (lf 12819095707) (lf 12819095707)) (lf 175925887369248) (lf 8265145767599913156766) (lf 3326211))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 84672462880915) (lf 3375461) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 32437539397651) (lf 14362386518) (lf 32437539397651) (lf 32437539397651)) (lf 8389107771) (lf 15101239501) (lf 1040443)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 123710025113761) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1053962173398221003) (lf 909419)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 1761367) (lf 1974385)) (node (node (lf 981886983952629915) (lf 16912523388) (lf 981886983952629915) (lf 981886983952629915)) (lf 851282596235411612) (lf 69825498701915) (lf 17249067231)) (node (node (lf 29140078338083) (lf 16912621692) (lf 29140078338083) (lf 29140078338083)) (lf 8412670172895966150788) (lf 15571132612) (lf 3227927))) (node (node (node (lf 1679517) (lf 3457353) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 7449747535) (lf 8389484589)) (node (node (lf 5838725143) (lf 3162491) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 136903762043033) (lf 1153054011731607728)) (node (node (lf 1286293) (lf 14362001415) (lf 1286293) (lf 1286293)) (lf 8523341871) (lf 123710025195727) (lf 141304224751857)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 118210990497987) (lf 1071984270166769830) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 119858847760436) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12101532530700077023240) (lf 62129453998121)) (node (node (lf 1187977) (lf 3539287) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 138553498501216) (lf 3288719403) (lf 3288719403)) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 119307280490633) (lf 10201636888) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559963) (lf 14698504347) (lf 16712016057)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 1450199766641705027) (lf 9371950412022486253726) (lf 3482023))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 10404369013426501156891) (lf 15033475168) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107765) (lf 16980385949) (lf 13946306041454304903226)) (node (node (lf 1008894837687255184) (lf 15033573472) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 112713432342723) (lf 15101272225) (lf 3244303))) (node (node (node (lf 7379382255801213173892) (lf 3490115) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 117661971955796) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5436448837) (lf 15973834954)) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 188022327394326) (lf 7584161873)) (node (node (lf 2214830101) (lf 1105937) (lf 2214830101) (lf 2214830101)) (lf 1135011022027194524) (lf 53332690001951) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 56629748359235) (lf 127558718357668) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 6375989319) (lf 8389533773)) (node (node (lf 118208171548823) (lf 3277179) (lf 118208171548823) (lf 118208171548823)) (lf 20804255766) (lf 136903762026697) (lf 2040039)) (node (node (lf 2214846487) (lf 15033171975) (lf 2214846487) (lf 2214846487)) (lf 105015844126878) (lf 140202833862871) (lf 1157564759124410608)) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023060679) (lf 57731273498697) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 128654940913716) (lf 26940786663461) (lf 26940786663461)) (lf 114912455598217) (lf 128108608659657)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637210) (lf 15101288653) (lf 136904835801273)) (node (node (lf 53328528793625) (lf 12080783412) (lf 53328528793625) (lf 53328528793625)) (lf 111063963566275) (lf 193520556818464) (lf 3178761))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 139650460008506) (lf 128105521225897) (lf 128105521225897)) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703087) (lf 138555109113976) (lf 7583703087) (lf 7583703087)) (lf 22817710100) (lf 140203773485263)) (node (node (lf 120407060603027) (lf 15436128358) (lf 120407060603027) (lf 120407060603027)) (lf 95509714816837451367415836) (lf 1008926177527169180) (lf 17181941948)) (node (node (lf 1306066984232058915) (lf 15436226662) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 125907840311491) (lf 141302345441441) (lf 3391763))) (node (node (node (lf 9887797121271134814212) (lf 3162439) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 126458065109076) (lf 129204361732267) (lf 129204361732267)) (lf 13758980293) (lf 130857655943338)) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 169328347742228) (lf 999917878962077846) (lf 132507192074417)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 4228341791) (lf 69825364451415) (lf 140203773386943)) (node (node (lf 88255274378863047984037892) (lf 117657945423896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47834057990211) (lf 1612349146718330950) (lf 3195163))) (node (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (node (lf 401453) (lf 125358956118106) (lf 401453) (lf 401453)) (lf 14027448519) (lf 13429734147099646853164)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280873) (lf 123709622395033) (lf 1892567)) (node (node (lf 4228112407) (lf 15435874311) (lf 4228112407) (lf 4228112407)) (lf 4228358193) (lf 122610245099727) (lf 1157563659344281824)) (node (node (lf 56627600613411) (lf 123156577386536) (lf 56627600613411) (lf 56627600613411)) (lf 8486430125394151096454) (lf 62129454243881) (lf 3227943)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 10920940892388331929636) (lf 139650057355316) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 1234000593027235859) (lf 3440993) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 132505178595533) (lf 132507192090855)) (node (node (lf 7969822190145161576584) (lf 13422862408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 16980336853) (lf 1024091)) (node (node (lf 6509830173) (lf 13422960712) (lf 6509830173) (lf 6509830173)) (lf 46734412128323) (lf 15101321433) (lf 3178765))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 123158724870216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 129207314800843) (lf 8855486620552901755048)) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 14564368581) (lf 8855513644349823500462)) (node (node (lf 120409073901723) (lf 16107217008) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021037) (lf 1135030265628426396) (lf 8523604031)) (node (node (lf 93469629776035) (lf 16107315312) (lf 93469629776035) (lf 93469629776035)) (lf 125908377215173) (lf 7047258149) (lf 3227925))) (node (node (node (lf 1286277) (lf 3342663) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 1679557) (lf 7584178221)) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (lf 103915996881045) (lf 119311441764505) (lf 141303419117745)) (node (node (lf 10805813397) (lf 13422362631) (lf 10805813397) (lf 10805813397)) (lf 1040447) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 98530627489893313900199942) (lf 1612349146650951718) (lf 3490077))) (node (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 14966972619) (lf 62129856929895)) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (lf 136351858458792) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 10805829783) (lf 16107044871) (lf 10805829783) (lf 10805829783)) (lf 1441185969645944864) (lf 140202699612319) (lf 3219847)) (node (node (lf 3154436131) (lf 131952670539816) (lf 3154436131) (lf 3154436131)) (lf 1646665) (lf 66528037642341) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c3c5887b0972147c4904b8b804600845c54b8d83d22e323dac8990f1301bc3c487b497bb03845ee4be18932166a5efc8b311ee21825eec6f112492f6e0a0851297b306840844bd790f623cc44e4bd58bd21baa402c79310091ffe46f87fe97a715443a14bd1804a008c2e14bcf8d0a175a5e6c3d50bb52f2e5ce892097931a142f585d8978f0aac0414bc58b3a2f0e3c6889e97832ef441f4bbf91c61c025dec8f3103922a647988a897772b643fd4bb9914a1f425dbc6cb0b392ed65d786fe907b209c47b883c97671e3446e47d591d21f525d8c31f07052ebe46e88df10812eb636683848faf23b43eb4bab867a0c5a5d4c6ad09461b9a5d3c1e90c6217225d2c8e117472c6c2ec4ba189722482400c78f10012e7e2bb843f0a252e76012802109712e6e011802105ae0bb456c881a969b2d341104b99867a1cda5cbc2ed172b2d6c4134b9383d217225c8cb8905a52e3e2208512904b1e4c4124b8d8c5617225c3cb8710f52e2e16b8b89903a2e1e3c588db0e012e1638188db11e6207416b4b838f2222025c0c78b1152170a5bfc4b916fb22b446a887e96f722944114b7990c62dde479887a96eb2c544104b73877e173a5b8c8d916df23dc47a4b6d8e0a175c5b5cb4311b12da6012802316cf170c5b2cb290e052d8e1e985d696c3219c46a88e096bf1d8c3b489490e3625125aec8f516b71e5446c87008fef235c3fb48338f2a20ca5acc02300420b5a5a6cb4d10012d5e1df842890d31e444344b5587ba132c23985d696a7222446f88fa96a31ebc42dc8d710b52d3e2aa83dd09952d363c788e10e052d2e3ca88d90e052d2635386e8968f1c0c593cb2710392d160fe82d70bb6206c5a1c8f711652d0626282e302d22cfe22f806a967b0e9c2e14b39890a2ce259dc2650cad2ce61578082966f1104132801a966b19fc5434b338bd60af40fe81d11663176410f88b311ee1fea596c25506312bee1cc84b48e971d2c544871d151e1ca453a8523135e24bc292806b067e147c3918a9112e22bec5968315062e09640a0801b0e6e1d6c3ae8a8b151a294c3798a870e0219fc2f988d911b61e543c588b310f6175c597c4b507960e641cb4b2d8e962a2438e8a8f0e5229d429189af125e1494035833f0e462a44595c7490e6d2ca64548b2791e6236a592c0e701ca2b4a591c2ed0bb22c7e4168b1b91aa22e258bc7ab00dd2c26189851295f71d2c544871d151e1ca453a8523135e24bc292806b067e1c8c548850f162d2bc605484b68e972c24548874b15f6294a3a5cb1b151e1d2c578825d135e24bc22c853300d52c2658d8a8f0e962bc412e89af125e1c9453a843916112bee58d8a8f15e21d2c131826504ba26bc4b8892f163e0c7c57d831106820cf400d806b142210d404186ed151a1c0446d878b103a0b5405480b9014e03ac4ed4b2186b601ba58fcb1b151e2bc43a5825d135e24bc22c806b02ba2c5a58ec79f15dd2c6e3a58af104c6099412e89af12e224bc38d871f152229d4220843f0872006c041806b02820db458cc169062d2c5e39b8749062d2c563c788ac962703841774b05874e12d257ec1fd05d92bd6582888495df19b402b474b95e209744d7892f0e962bbc548871b0e4a2a3c53a813915e92bbe3a589af12e22bf4547871f14ea04fc577864e95fb2bf4588c64f161b1d1439b474b8c9e25c44d78afd0e96144c53a872515222bbc1b683168e972bf4578826304ba2c3453a87250e3e2a44547864f0e961cda586c9af12e224bc5868a910e362a3c587c523161314940354afd95e2098c4d7897106222bf45488b09151e1c7c53a8513161b15fc2be808296132bf45488af104ba26bc4978341067a01ac5848a1096171e2c40e82d496132c2c54586f3150e1bb45844b0b8d42193a584ca8d063e17cc37f88d911b61e543c588b3103a0b4c16a8b090cfa193a584c9af12e226b44b7892d0bb2175c0d986f50c9e299457783dd07b608140b5806f0a621eb4529877f01661df40034b07816612da57fc3d5074e2bfc25a8b058f2a21e2581c5cd0b8e18bc0f64b018f2a2bfe44284ca95bf001c0e98ade95fb2bc412e89af125e1c6c3928a8f14ea0d0457ac52300d52bc64b889af15e22a4457a8aef0ca12bd65788a9115ea0db418e4afb935e24bc220843714ea1c7c5478341067e01aa578caf50caa0c6c38d8a8f06822bc257ac9af12e22bec0ad8af5027e19445778a9115e2195257acaf515f70c543288187135e25c4157808315f3120432a4af594ea1c7c5478725152219544d78971125e0c7c0ad833f067a01ac5088437086a2bd409d801b0ca219f435086b115162a1c57c86ed15192be62f986ff11b2236c3ca878b116620742ec82d315ef07cc0e081be95eb29d43928a91135e25c40418af38d721942578c9af125e1c6c3928a8f14ea0cfc21c806a95df1ae435b808295db1eb4575c0570efe1e82574c67f0bb12b9e32c8a8895cb1de40034ae388821952570c00715bf015c3bc88e90f3d2b761768adb91b22b6647b882695af1eac474887095ab0f9421d839695a7080c1028ad1800e01bc3be88ed0f592b3e3d6806e959b0e4c3274acb83821732564c5ff0dfd2b1e1df85c6958b03342624ac38be61bf2560ca150be6286255fca570be6296a55ecabd15322a8c2f58ab0957b2af454985f3152d2af62f685ff1541) (q (ReplayFast.packedGroup 6 0x1ddc2c780a9019a263c0d0870111c61e443e8810301c21e5637a89a68b1f25344838095012602144a8890b19ca1bd437989a7136e1c0446c8795104e2214459871d1376193c37286510a1e17a459b8b55012e029c06c82ef099e1334178817b07b62b4a2c5c58b0b1e337e37689c28f1f222c3c788b90bb5336e27984eb131e32644d74ccf999e04622c7c58b19be271c390899b19b626fc2c785410e3a1c7c4dd89ab0ad2142c4d78cbb194a267c4c784f1012a023c02d890b0cd226cc1df8655098a17342148265019a18c40f64cdb8b161d1c66d4ce1812a024c63386e499b7336c4d3858b19be025404986ed13861b9c4e3867d0d4e1a844db89bb185617a463388d90f2a22cc2eb83d519c133a65f8889a99cf07f41784c7f98fe26ea672c6a119c71c744dd4ce18cc2267c31489b299bf336c2c7807500e2147c294858699bb19f43734cdb8dea162e2c58cd9938e335e38d89ca99ab03340904cd38e02270a668c60b0dfd162e2c7807500e2147c294858a999f130c2104b178cfe175a3bdc77b040a2c5a2cfc0a90b3d33365fe82d2999303241734cb186060b9263ac1e90c851e3617f80cd0605167e1cc84c48b1f017402c858f0b3e15bc2bc85368b3f167c2c7854100ba01644e58cb10a6e142c3c689bf18ea333404980950dce19f46648ccf0f2a23d46624ccf8bd2236437e8cbe999b3324665c6d50c9d332604a8093198619f437587671386331e5ae8cc586be1d0a661c09501261b92660c6270dd51e36658858f135e272c4d185410f1a32fe37889c28f1b1e343804cbd87de26da3c6ccbb098e253404288d911b623743ca878b0f1a22cc47a887b113e12d42ca84910dee26dc34285f30e8617642eb829706d20e2c1ef8b5196a201ba65dc60b197332cc5e1cbc30df932de05c82d6996b07f42ec4cb389321652658c9cb0b1e1594597c725135520ae46f882a964323ec45bc8df116d1dfe0e882d316ea2cf23bec0b9194d167e2c7805d00b214fc2b2853c8b1f01d4038858f1346269c03a80710b3e161c285850d0dda1bcc4db89c30a822534483808512a2242c38088d911b62cbc3ca878b104e221443d84cd099612d425b80d90132039c1c583dd01522b4c05382ed003606c4003877d0efe1eb45904b2f91b2236c3ca878b110a21ec59784ca995f0f2c5804cad98e63174651c88d114a20ba601cc0310f5323e3cf866500ad167e4d189a70a820244047859f191e328c4e1870111b2236c3ca878b110a21ec25b80a9023232ae639898e995302a4653cc1d0e0132960d087010b2e2f0e5e188dc994701d403886ed0b1f272c2c6858f1943146464fc71b138d2fce5f984b6993b07442e14c9b857a088a64cc0e10342325e26688850f2a226c2cb4c9597fa0b52649c1a10b2d323e2a0807112a2324c4e18c8f01e9324e4d38c9181b22d6e2668b5b1109323e06c89a70122023c038895101ee028409082fb1326323c4178791111a1332647c2f103fa1bbc4db4c8d97e22362645c6110e05322639489ba990f19644d94b4196822232642c0b9096e21e40708c838f2a22142664c81812a024c63fc6a10dcd31f639189ba98f7126463cc5430b2931de33e85d698eb31444dd4c7381c213325b2c60516ca2cf2638cbe3136d31be2228512908b1d7439b47938f262112636c68f0bad31ae070898e98d317b437e4c678bd21bf2632c67d0bb1318e30386fc98c30bb410b838098bf0e741e6840c98bb038462dc35305dd31662e084b498af07f42ed4adb8e062b6c1774c55820e314e41388f70f95314639189ca989f001c3fa8c4d91da1df2625c1a1070d31260cf8aed95da01ba623c0e1099d311613c8273070d310e07082f098832f7c2044c3f83320d741c24c3d8bb230ee5a588b2987302d416a4c37817212e261ac1a10b3530ce190838298630c841694b49812a024c3ae8b48985f26dc35386e6985b1e7c02b4c2b812a024c3754c298d4e1b92613c4fb131e309605c84b695cb1dec5724c2387aa132a610c6fd183f02e460ec8e3170612da60dc423133d21ae474886a86970e4c22b83c686930d2c03283489833129c3754c1788b6171a60ac4590885304e22f83c29823117c1e34c0f8bd200ac016891f0c1230362e589329817302c521860913f5302e2f785f113dd302627b85ba97f32fe440e4c07854a1b82602c1dd0b91300e3c5889d0b2d300647d8bb30df9219e46a886697d72d7c5ce4bcb8a86165a5d0c29507092e6e5bb88da96bf22045a0c6ff0f22238a496c28900d522b64a08bdd121a008c010892d0de21bbc3768925126a2524393871b123225145cc891505ae206c41088230f2a1e3c3c888b3115a22045e58b410e3217a45f58bff127a24743428be296830bec5cd8910925b25045ee890d004a008c0108b5f125a1bc437786ed0e121c2c492893512921c6c1af854d128a1d9c49e86850e8623d43ca881b10f20b5c48a8b4117412ffe2f4862d17d12ff618f8736973707f41af8b9a979713cc5e54bfb89521a7c3704bf991e61ff25fbc2bd06be0e025a9cb5309952fd646f888897e72bd42654bf191ee22125a0c907003a03345a082e317df0a241724bed857a08925f5c5e90c4e2fa25eec0e117b92fa65e8893097cf0d0c39b4be58be62f8e1ea85d697bb24945ee8941004a008437a89490e361c944a289290e02) (ReplayFast.packedGroup 6 0x2bfc4cf4d29938e349e38d8d1c8f17025404783cb07aa1e2a692cb25099d23364668d23857a1b4a660c9b3012a024c6604d0f8c5a10a421383b307f9306e04a808f11f623d446f88f71112226c2658cb30796306a67fc2650ca933be34f86e499cb237c43e4ccf8882193a65fc9bf1396153465948ab91be22aa440c4b51102229441182d28a77269c29d8cbe8f9f237c3e74c9d8be23272432c8df10c914ee4d3853b0b1d31c61e58c70997b1a3c65a453b934e1bd44e5853b137e016c03980710a32147c4d789a30dee26dc38088db11ba236447988df11ee21ec47d882706ea0d7c39189bb197a1cd4177805b199e19f4327850f062e1c9c4cd4ccf929a02144858951120e1d0c39385530aa212dc176899b01320c5c18a8ad3028209941c4801a997b272c1af805b0a3226bc28f89a30e02237446f88fb11c2235445c88db11e621ec4db894d010a241c6158d1b197a17a43a185530aa2175c2ec84b7096a0e2c04c8ad2997b30ac2f48ada9063211c4184c298bd22db25e2cc29136d14ee02d8cbd0a2a26bc29d84db133e126430584df131e1bf45e288dc997b016c4a68085120e268c2c78519135e1bdc37a89b7139617cc561868511b6238446e88d911e6235446f88f710f622e447d882706be1d0c2a985510bae176425a84b707162b4c643c09905dd2d865b084088b1f163c4e34c8191e6207405c8c77865e0b52638cc770c9d2cbe33e86508b1f1bd466b453b8a76162c37e88e111aa22e437a89cb0b1e135c1e586f7179e26da2c7c6f5139614ec37e88d911ee209c06c8ce48a7b163c4cd453b8c1632f44cf405b8b160254048805900ba26ac29d805b0a6e14f46878c8680b7016c4d9853b13560254048808f18e214a44d78b2f138632044df85ff19fe269c2a18cbb0dfa33bc4cf88d9131e23dc44284cb099a0f2c06c8cce99ff33fc4d54d2183a20b5a68fc3d519f7132c2eb8b1b1115322604a808f12a201d4213842907620ff2640c9ab19f61c944e58c81191133ee638875d19f52cbe5978d1d8dda272a68dc0950126337202dc05b18e331c44d54ce586be0bba02dc9ab19ca267c02d8c869a330e645af4cbd812a023c2f485f3197a109a02dc05b138614ec4d5858b012a0244047805900ba343c4d78537077e2d5c21085e907961bd44d385431682132a672c05b138614ec4d5858b19f61bd46724cfb990e26aa5abc095011e2d5a02dccfb1356016c6444d1791aa234a68ac3d51a271264204405b80e6016c485807500ba1944327844300320e4c13385c716060cf4688c7070e6d33ee4d58cfb190d341e3058b5e99f733ec66d4ce59692024404a8d0f135e269c2a18ce499f733ec29d858b012a0244039805900ea01742e886c31a0e14dc687c75f0b75341e03a8cfb00e6174436186bf137e14ec4d58529135e341c4cf86f5134e34362a18d0b87aa32cc684cce90995341e02d890b077e171c2e686311a0e07b426282df1619341e03a805d003206ec221865499f726ac67d86a1190d34163148ac69a07025404987671981340646f88dd0e0114ee4d5853b134e33fe37a8c8696f722045bd82d499eb1814655c3a716bf2d7c25a4bd581c231cc1af8ca305dd14ee4d58c870a76337a2d6c2ef15b221e229dc53b0b5a162c6558cf5134626ac2ab89cb0ab2155438088db11c2236447988d511ee21ec45c8827110a12dc25a8bd519b533f65cc899a99f732244d54cf98c32171a5eacbd519f20d443ac867d19f6132417585dc99f725340428907099e0f541ed899f09ee263c0568ad305e133e6177894d010a241c26480e1131e13dc4cf839b164a176a5eacbd50be626fa67bc2ef164a0bb23d7c7af00dd33d64d5853b0a5231c638f89c68d4f19f43538c7099e70f542674ceb87aa311a655c9ab1956321a671c6130b8d32ae29d870111b223dc44284cb195613dc671899e9957236447b888519551e565fe83828a7726ac02c805d135e14dc29d879509be13c427989a7133e270c2a1872513962d24672c70311b223dc44284cb19c70f5466dc6f3136d1e564d78795138613744d3854309ba336c4d34bd5812a024c5ea47958e4a272c4c784bf135e1e544df8cf319d6136c4d3854319c6237c6724cf391ba33bc46f89a7113e136c4cf8cf1893233860d0859c8f2b1c944e5898f135e33843ca8cef91b223dc4428ced8a8631ca670c75d012a024c6758ce10d4e26dc63489b30c521baa675c99f16921c12672c89f1925338e04a808f1112237426583cb18ce108a643c72513952f160d08bc496972d2c4134bc383422f0c2cb4b498bd217e430589b7169226fa63ac8850bf22d2a637cb9505dd228e45288a2966f1d242c747d1802e0504637478b8842267a2c7c6ed0b1e017402c878b0eba1d944e3853b19c61a8445983168f17270c2c7807300b626fc3a286f3062a0c5c4db87d1166e26ec13481bb0cb6271c28f89a31586236c3c5887b096a0e642e68c86966f163c18b8745062a1f44459c50f0c9d1f4603a807300e2017402d8059028a005400b82690886193a3c8c0d905dd163e39a805b00b20d3c39a89c7012a023c03a89510b1e16b43b18765138626fc3a286f50de626dc56188db0f1621ec38e871f0cd226ec4d589b30c9e145422089a307fa12d41cc85cd0b8e108463a458f8dda016402e87350a7e14ec4d789c71386))) (q (ReplayFast.packedGroup 6 0x1dfe304877e964b00cc5924ad3806a2b4a1fac03f07e92f9633f8be49a970bec6a54d4385f6350a074c03301d10afe04582be834702240d140bf804202fa0eac02303a9075e01181d6840f00d410343df806e0f7a1f1c03707c50f8601b83e0875b00941d643ab804a0eaa24dc08d0935011e00f8046808b007c022449d811a1272024c01f009102f601080bc9a8f0a046a34d79812635e2609c02d182530460168c1087fb00fc1fe43f9807e0fe21fdc03f07f50fde01f83f680a300e402844b1812a12c2255c095095512be04a84ae895b025425640d180520342069c02901a5035601480d48593024c16442cd81260b320d4c091035106b604881ac809b00e402641af812206ba027c039009d2ce601f8b3881eb00ec07a40f3807603ca108c03d0421083601e820c81ef00ec07b43c3805a0f0a06bc02901ad0b2e04982ca835702440d5420f807a083a109c03d04250f1e01683c6878b00b41e243c9805a0f220f8c02b03e107be01581ee83db00ac0f64d49805235223d0c4570f410d2e016834a9af7076c0f282689af309fc1654d7782d214fc034834e9aeb10fc32a4d73887e193a6b8c6e308f61baa6b7c67d0dc535b60f98b969ad7012c2134d69887e12226b3c04b024135964728700903f237c40f4d6383ce17226b0c2550561357e32784570b8d35760c483169ab7097418a47ab8f5601ba6acc45f0b99355e2ea82ec85370a6c14c82ec9aab02d419a82d49aa734dc2e747a780ae225c3d348d391a623544504ca381c20bc465184d0872b0e543274d518cb6297a626cc4d000d353e149829105d93536131831490a723b44294d4b8c7213ec38c4d498146056406a4d47837607c26a2c04b022d06f60de83149a87012c27d811e9a8303844ea4d3f85020c5269ec2030bb134ee24e8ad795ae01ba69cc265062934de0e082d29a6b0ecc2e34d2f9a5e296a699c48b0dc934c632c8a589a5f19a452f437394b60dcc52f48b991aa19f445c85dc9a570ef42e34d2980de1eac3cb4d2580de1eac408485791d2215a1b9c66914a90dc61b9807d06e1343e2fc83d50dfa323426843f587ea11dc24286e499870aa41344cbf8a6614c4035452f8a5a14bc0354c7d8a8e3292628c54b0b36118c2654c1b80ce01a41a34bc78bda1bfc5dbcb6b0bb52c8e1a982ec880310042ca4aef83fa2c8a4a8c8f50bad237601e8bc6910b00a401684c490f70a8c371482785461b9a40ec98501051eb637686f514dd1eae47487aa8f430e4c222479f936e1e7c3bdcc9f04971c4c4e189b3049626dc3bd85e90bfe26fc3798cc313961a7c63e477b8e26270c02d85190a76147c4d184c7012a023c37e8b5f0ef623641cc83a7131e140447b899f084222141e58c468ef726dc29d805b0a3e268c3898519135e270c37e8b5f11b6237446c839907520e9c1d088f311be23dc43d881d113e221425b877b0a9a1e7e37989ca8ef7267c07c89b7129a02540478085120e132c26685950b2e0f2c04c8463029e108c1f0862510b2264c47687a10f7a015c05e8779839a14f619582d2849714ec02d851f13461c4c4e189b3129a021448385ed049631a45af88e111b20e8446a88f712a1092e38989c3136617b45a0853b0796016c28f8713098e14644e189af183613f428089b30bda268c04a8093011e31a45af88db11c20e641d488f311aa108c43d88b9096e092c4e5853d0eba18dc4c986e70cfa32d229ec53b0e26016c28c89af0a3e131c4d189c31836140427e83cb136617b45af83a9011e02541cc842318d2236c479887b096e092c4e588d911ee209c46e88df113e238446a88b907b60f744df853d099a153c3bc85d90f5a253404289070cda015c3bd879e8f5b2534042890701622b4a3bccc6911ba237c44f894d010a1a2403787ad11da1e845db8085120e067c577453d80b614644d7853b07b60f742c5894d010a241c26480990b2e066456985d905da19f41a883530a7a1d62125c9c3136631a446e88df113e238446a88b911b623cc3f583db07ba03e42f6894d010a241c2a684cd0b2a165c04c8199033e092c4df8685164a1762125c3ff129a021448386c70c6e12744c9887110e623a447687790f561e843de800700de015c05e81f70396092c0db4c27896a2df42e14c1b9366268c2f6894d010a241c6348b5f11c223641cc83a111aa23dc3c58951917222145aa8d250bb51c4e69589bf0dde26dc4a889b30bd61c4c29d805b1a52147c28c89af00e6242c03a805d0dda272c361854d0d0a33ec3c58723078e2b344dd49518e2634ac29d805b1a5214644d786ef136e131c04a808f12a201d4687899f07aa1bb44e58cbf0a9a342247acb1f05d922262f583a708122de425a47138dda1c4a43ec1a107051c4e29d86ef1a52016c28c89af0a3e268c6958c51137e01cc485807500ba272c361854d184e1c4c69788fb11ea306c46f88f707322b341e1887d1112226c25e84fb099a165c07d898e9a5f1bbc4db8d2b137e1a1402d8d290a3226bc29d8cfd8a9a3312613c53b1a52016c28f89a30a3226bc6958cfd132e34bc47d88f511be23dc43e889b184e32fc4cf4d2f8a761bbc4db8d2900b614644d78d2b139615344df8d2d8d0a331267ecd2913961c9c67e4c5193761bb46284d2b8dda016c694851f1346340c4d987670a7614644d786ef136e272c615854d0c66) (q (ReplayFast.packedGroup 6 0x5c42cb4e2988e2132a6f5cdeb1c4f1c9c50f4e2594321a1450a4e2389161652710c7ab159e329c25a83a9074230b40588c4c9c3f212c5674e1d8a9a133270dc727152138660bc82ee9bd737ac70bc727157538463d587af0f020e7c6164e0f81ca2b92706c7fd043d37ae6f58d930e4e38344f480b9192a208c5c18c249c1b1c9c3958aaf140a383455c894b13960c8407c89c9131625241828e0f07fe1bbc5538e11153a074449d85f11042208c58a88011706170c58783a9074209b425b80bb016630b43d18ae51c2b1e6c0fb8e1380620882708c7370c5a17241448b0e9c1f252c4e584b3149a1dfc54e873718362c3c141828915c60f0c2e64e0d8e4e281438088db177a24ec6188a9d038217242e685e91a31382e1908df89c1317243138615156a24045534e0796f612da10cc2190bb53816043808b04490a5614a8299043d380638088db16ee3802701c7ab185a0ea425e4e018f561ebc616839f0f0237fe0598ca6873f0e7c25a4c6191b2239456c879318c1363e177829b1b1e03a26fec3990b9937ee05984b89bf302e443e8bc105a937de12d86509beb0c846f9c199070537c60eb866b057d37be1948ded81760b526f5cd930e4e377455d403d8026003c01e4de9920a19426f3c0430821379630985c89ba3074434b8dd09bc719645584de183a2181c6efcb4705a5377628f8a609bb702fc3df87ae9bb318542e34dd78c2a189c5438685151537561cc8aca9a4712646914dd39b7a1b826e8c5c3159e114c5754dcf8cf2015c4624dcd8cb229f26e5c9b512ee2bb26e4c1d10b3f22a45de85c30b3e0b5a6e3c1fb03ee2b426e2c7ab10a1370e0e08c309b83124c2ca4dbf8732171a6decc17095536ee42b88509b6f36dc65f4db9955212645224db78e6e0a2414185cd0ca219541dc8481182932be657870096032c0446c4db591461652657ccaf11b11f0e1d680bd0f8621526d9c7370b8e117c0b485369b63172439b8289197d36be0e085c89b5b189c2e44dab857a0e026d4c7bb017d369e1df862d0b8d369630b85c69b470ee41cb4da18cbe2baa6cfcb891275367605f82d49b370234044859a999b2ef466649ab9356004c007801110e9240615e8900800f0eb400388549b331c0453f4d978cb22aca6cac16f013a05340954d938e4e36463968a829b1f1f1c3d74d8d875212d25d1c1fd1745362e5078543141924ee190893a9b131c9c3928a269b0f361c6c48a750aae29926c4c5470a9a298a6c3ca9114e6150c5414d8584ae194a241c4790906109a6c1c49709222bb26c0c8930cc223526bfc0e109a106260c481449afb2a743038a049af30aa415681be9a8f19845554c5784ca19425e7c7210e3a28ba5b4c48308fe0e5a59ac18d01e9263638f871d14f526265578661153925b64b68aa90cc22a5a4c2ca0518ae2a9a4c0c4870d86162603e858c8b0b162403f858492fb1c8438d8a3692f3063407b4975966a2a224b8c6030c1a2a62027c08f009d25b632d8669152925a607089d892cb059c26249618e3e1c84513495d84fe19424a7c015129d25663348a12920b06ec48249558c1a1bfa4a9c50b0c9d253e064894785ca0b8c14481ee92770744169492b86a60e02485c441072d241614081ec92030d4c0fe82ed107a0e0247bc1fd044631cc01848f38bd62f3a478c5ed16d1006e49f801a91db249c47648eb924623aa474c94711d1239e49788e691bf250c46f48d79296235a46ac93b11a9231e48f88c69183245c46048a5921e229244bc937112d224e49988929123244c448488d9236223243ac92b10e9020e485808290db24244364039804e00e2017c903005d20ee00e883a91df00ac6a34051853e35e2027c02700a10136013804c8093009c0274031810e00c2022c0870089011e0438048806300c4023404580620112024c0310091020e48280828027004c04140118022020a007c00f0105006e4c0801a91db25a400d48eb92ca006a474c9890035239e4b8801a91bf261400d48d7931a006a46ac97d0035231e4b0801a9183256400d48a592a6006a44bc9790035224e4ba801a9123255400d488d92ba006a43ac96d003521b64a7801a80f301e400d407780ee006a01fc03f003500f601e801a807300e400d402f805e006a41dc901003501ee03d801a807700ec00d40579076015a003c83b000d1f0e41d87c28fbb20ec3ee406f912e01ba3c2c8970f091e9646387a48f0f231c3c34783918e1e0a42ec8c710e9213e463885c902f231c40b479d918e1e723c0c8d70f011fce46b87f28f8f235c3e347bf91ae1efa3cdc8d70f351fb647687ec909b23b4460484b91da21b2404c8ed10111fc647687f08f7b23b43de47eb91d21faa403c8e9100d1ee646f87b88fbf23cc3ef41b791e606da04fc8f3013d21264798892906b23cc41a47b191ee1ec2423c8f711211ece42387b28f53211c3d447d3908e1f4a3dbc8a50f6d05564528154901f2294446438f91aa0e3a14ec8d505391cbe477872e8fdb23ac39747eb91ce1cba3f4c8f10e5d0e3e426838e8fbf21241c747b990960e3a3dbc84f071d0a76407829c836f1fac0db47b38fda06da3d8c7e9036d05563ef8154813f1edc04f47a98f72027a037c7b300dd1e963d8806e80af1ea402b47a38f46015a3c3c7a500ad001e3c380068f0b1e1400347838f06001a3c0c781000d) (ReplayFast.packedGroup 6 0x3bbe2f68eee9e2b1c0446f4f138e4a21d2788c4a908513c3e2ba80829e1b03640c981169e170684784c3831e0f34044204cdd83fa0bb4416880110ce2c6c11184110bb20acc2458cdc9e0b0af4781c1fd043d0fde03f83f69e031c844744eff87aa2c5a77ec32102093bee090811d02fe06aa739c4251ce610a2601c1a11806309277cc66900353bde58381d303963bd605d8ef387520e845704ef18cd23bbe2e689329ddb061c1b74ee9905e203c6394ee7830606aa770c2f91dbf03341714edb863e0b9a74cc78f099d38be5ef840e9adf07f407083d50bfa010c623888b111e20043e988310446041c1bd82f299d718cc2144c9587b60f745684b3f86860d14035415b8e6e0d0c1a28b3e816b1bbc55386f114e61c3c38589cb129632541cc80b502b627a417d8a0503fa33ac6b78a9d1c5e29341de892d8e6e17240b4892c9c5f29841cc83d50bfa176c6d8c8b51aff2ddc25a4ceb8732272c4a58d6f1b622a7240ac729155d056e05a8c950de229cc38580e10732056c53080b9020a12e42dfc87911062b643e982ef06f2040a0adc9cb1296147c6c98a370e6e0cfc65f40b5992a1bbc55386f114e61c3c55d80b5153a17240ad89e903820e64197810505a6298440d83bf17e216fa0adc0b5153a1c3c2e481c115760b3c3778aa705f6281448281fd065e0b4c40d8ad905da0d441a98a37063a0c54144815a820b02e45bd84b8820312a421340b5957619a437786f114e632541cc8d6f05f627a4070832f154e040405a82d510362b647658bbd107e2fc40e98215139225243398815020a16fe6758a4c820b1bbc3788a73192a0e646b7821507fe011c082446d87220ff2082c6ef0de229cc64a83991ade0bec4f480e1065e38bc16a40b583a6072c07089c91316252405a80ab020a20bc45d8ecb05de19cc2df835d0f462bac3c08acf07b6175c2368473071e222c269410581c227244c58949020911ae2a58d7e820b203c330867300ae1e8c437878107b6134c3db846b0e3e10c2080ca7301c22aec1978215154e0e644e4898b12920b4c410881b10462ef458a8ad917e22ee441f85c305e23b2c17786690cea19cc2f785d304060d7440a804702022bac6168acf020a02ac572838f08d6134a080c0b50336040240ac32f0f321e6c575881503360afc1c34d6f954e27244c58a0503fa07442f88e41114e22c45a18ad9100a26142ec82f104420f541ee829b01ce038474c4c958dde2a9c387870b192a2aec77382fb140a07f476d832f05a620844008b1b0b8e2a742f88669043e176455a82b31add056e0ad834e992b1bbc3788a730e1e1c2c3888c95140a3b6c55381fd0e6e171c18f8a9d05a617c441088011636088476f8984992b1bbc55386f114e61c3c385871105f6325276dc1c103a23ba264ac9e901c23b6c64a87cd10520bbc770810306f20b5264ac9e91db62ef464a4eeb85de2c2e58588289dd3172c54e4ee78e2227a476d86f114e603843778aa70e1e2aec7708c769dcb0d4c51b4ee3862e0c74141834e9dc3206c4118bf11772133c0828edf87960f54020842514993b7618b828306393b6e05480b9098a298276cc2bd0c1a1b4a199c33303360e1a76bc2ef1d960d743d54ed58e961cb45144ed38e423b463a58a2891cf26bc008800f11cd2b7e0e58ade9d9f00dc5758ecd88de05ec5674ecb85de0a5c1784ec9879a133a763c63100961092762c011002600ea761c62916e53b0631385c69d7f1bac14285c89d7b0f046714ebb8a5214545404e3d817238f275ccb2705a909c60da8271049d3ade0eb82d29d6b17fc4fc4eb381661e02758c7d3111d3abe32d8aaa9d5b1f5404e4eab856e0e02754c41307220f12753c65914d5157e3da855e9d4b07441104ea3811a022c3694e059c0a07444d84e9d874610222c5c58b1d393a8629489229d3f00ac01685cc9d3b024404a85ba9d3700dc01984ce9d331eac3cb80309d2f126c74ac05710ed3a4e32c8a98925724ac7134df39be62b3a748c1a1070938fe0fb85d89c130e4c22b83c49bd719b45754c618c2e2b1a495ce3f0e4e28146f58abb18c21d9c55a8321057a3a445028767156a0af4190892b140a0c8416981c11c113a4654e892b12753a3e3cd87a292572ef441f892a9cf339e42044e8d8b2a05cc2ce4e8b9ab217342e486d50c522b341e14c618e4e281455c83210e02236c5de8c3106a63182744c3cd09953a1e0cf85969d0b19645574e83813203a272dce5b03453a063348a849cff17242e6862d078539f61df84c49cf719a44ee4d83811a360a73ccbf110c139de3348a409ceb0c846d54e7388ee12ba738c3cb072d39be14186509cdb1734735c9050ca939a605d84b69ccf125c2ca4e6582de0bba731c8c30cf5398632c8aaa9cbf0c8443e4e5d8086103272dc7a50fcd30e60ac80a301a10ca61948c389cb301142074deb860a25f46f54e57891a0f442074e5588a22bb2729c5fb1ca307f456ecadd0dfd393e22a84aa9c9b0c9c43e4e4b874610424cbc997001e004c00888c09c93371c2ec4e47949a32cc55a417582c6048204ec175013a04b2722c0d919cd390e0bd854b159d39062f885c29c7f0c144be4e3d97120b5271dc011112138e600888de9c6f1c044c14e3581321332719c48d0b352f76010801f17ba0412718c439095538be4118bb9020938b60e18ae09c57)))) (q (q (ReplayFast.packedGroup 6 0x102e37d84c7031224bc26e890f059e00a4013870111b6238446c88e311ca2ddc4338ad911461e4c17782ed070a03640cc8119022e139417f891f042a37fc1f1c9091206007407487c50f922bac3ce884f092637041d1839f008a3134205820308de0f8a3cac46f0bad16d626e890f0052009c006800b001216d417780d90232139c46f870111ca1e4c0d345b5801a002c004883111ca1bc478a41a7831224bc1c181990702131c26e890f059e00a4013800d0016002406c8119022e139c27284df05fe237c48f8923042a1c046ff88db11b203a45de8ad90f8a0b4c17687f104e606cc10e8cab03ad06260c481a712950626004800b001a1f940d3894b06be13744878009001a002c0c488ed09c600a401387950ed21dac46f801b1e5a1bfc46c8ad905de03642da81188f2b069c4a5835f09ba243c004800d0016062447684e30052009c37886f711be225c77786ff11b2239456c879305de036408c81930f291fde3fb82069d431e4c2d345af855e0dd20d3c009001a002c7a48189834e16bc7a3408380be003400580090ae615d42b48189010621d4394872d11aa2234622c26306d60c72606c569031116be006800b001216bc3f2c71b11d116be006800b0012146478941a79d42248c2c884dd121e0034005800911be069c27b891f181a1c0c46d88d911ca2ef456c87931bda3d3c2d7835b1a9e0e140d187e30fca1e6c6224f4f86ba039c17745af801a002c00488df09ba243c0d384f7181a1c0c46c8bf111c2219c48f82cf1212240c01480271e9e1e6456783d10996133c23280d9081e011410a82ff0b5e045a716c1cd1c593d3e7508923001a002c00488df09ba243c0d384f7181a1c0c46d8bbd1bda23645f888e110ce247c4848903003a31143cb879b0f560f4426584cf08ca039420483a307361e8c626832b038e0b4a6f6c32d1bd9311638188db16ee242400e8c4506563d345754c0d923e00b401585e90c0a3032622c70311b623845de886705aa0b4c0598909120600747a78c4d0386071c0228c449e9f0e6c25a477d9206007417581b30ef9087615981f3004e00ac2f4821d0482244a7a6c3a309693b262ad8e4b87a2132a622caeb1e4e392a619c1930231069e16784dd121e131c76482ff001a002c00488df042a3a8449184c709ba243c48489030052009c00e80090e02236c46c88e516ee2ef456c8bf10f2631140d3811901b203dc7a58ecb05e21334267816b063e11bc16a82d30f5e02cc0d987f7192a081a0d3c00d001600240c985a7034e22322d3c3531865069e26e890f034e064c030805f001600247a6831f07060d441af894b0ebe14640a2831d0b4e1d6415480830d6e09a22d3c02d004e003400580090a82169c26583cb08421bcc48f83d5112d3d3626e890f034e064c750892300be00247a8838305de0bb47928385065603940738d4f1ea63d3c02f800906ea0a9c7a6831a9ea72424481805f001a002c00e80090a32051418b836b010611843798e110406225a7a8c05f00120d447a7c3171e9b14640a24c459d42248c38088e50f2623645f88ad911c22c6c46d8bbd09ba243c16789091206018402f8029004e0034005801d001223a41a7832f05aa0b4c05d8f4b0232064c1c18387188a0d7c1ad835d12961bcc795889716aa2b3c3d58aeb102219bc15f4f4b898e0034005800901b203dc0c282ef03160d4c78cc31711193a86006800b001212cc7508f1911d13b260148027001204740908e5582fe03da3becec918991376006800b0012137446f8e550efa248a72ace55125e003400580091e96145443a4f4b9caa24bc006800b001214a438f88e89cab0034005800909ba237c16780f90602009c01581a10e02236447188e515b22ee43c98e5511d23d2c176838503e60acc11e8891043607f40848937017223ac28f8875194a151c379894a9e970024005800d1caa23a426e88df06be252c6528f4b11d6147c43a85431e913d2e006800b001213743be88de9e931bd44764e55801a002c00484dd11be1c04472879311c6228c46d8bbd03420cbc6aa82d310fa31141ad835d03422424481801d194a16742328e5489bb13741af8f478dda252a64bc32f16f516fe2a58e3289bb0024005800d192e23a419785bf125e06846fc838311d6210426e882b1626249a64bc009001a002c64b86f111d9325e2df892f03420034005800901c23d1c475851f10ea150c64b4f4781c2068405c81031e8b1f345bb8c249e870cac76745bf9e863a845bd86f1124e3d0c75080b901c216fc25b4f438012002c00688e9065e2dec4758f198a2a3c625bdc0b916f63092651c3d51945226e56c889a9e8307443048b3c9e7f00b401585e90b953cf606f82ee9e771c04646cc8d099d3ce631885ce9e2300b4015862b0b9d20e63c38838981f00b401385e91e22303a79bc3cd15a13ba62ab8ee889bb13744424f3590620bc2799c85b07c13cc632d801a9c57153c7154f2f81ce1332796c5e9005a00ac2ff8c0c9e57003400580090de6225c777c02d00563bba5d2c1fd174a25526fac3571be92f4e3458bd29e531a2c2ad874282a30e140a883809e4f113c25a4f259e460e0c0a784b69e47054c25b4f2191c6228c4708d170da60dec2ce4f1f8932167278ec0b305a93bc6016802b1de114f60e9853c9e37098c3284f198e3e21d278bc35f05d9) (q (ReplayFast.packedGroup 6 0x132a1e6c3cd09f9014e376805287c71264369405380a60024006800b07c61df644288ea87c70024006800b07c6062449788df034e249c38088d915b223943c980530f3a1ec45f888db177a2ddc4848903003a37b448d82f1099a133c3fb8e43096e02cc25a877d07463d0c169491b834e249c004800d0016062449788df0e02236456c88e50f26014c3ce88e3114613744878029004e036417581191236064c2cb479d83121374487805f0052009c17780d90f3a04623d8c4dd121e00a4013835b1a9e3b2c1c280d91865014e0d38927031224bc006800b0012237c38088e3114623645f88ad909ba243c167805312461ec410a82ff176234941ad81f905d934960d38927031224bc38088db177a1de46f688d915b23d3c47188a316ee2424481801d159e380457581f51e4e0bc448d8594976300a4013854b18a23c3426647b1801a002c00488df0e02236456c87b106b60bb41028bb08f63244c0d38927031224bc006800b0012237c38088db177a014c4918ded11b22b647a788e50f261ec417782ed01ca202469282031761349638088d917e22424481801d1c02152c2658c95189f0f5c627820690130cac169827384e60e023d8c1a70312014c27e83ff124e0034005800911be1c0449188d915b23d3c5f888e1163623941f187391212240c016801d00561fdc07282eb1236132c3798897192a0f74567806f1012232479585d90f62006c33f8d2503963ce44994d2597221ecc19582508f6300b401586c70c6e1a6c2e5864b1266072c3d8491b8e02238458d84c917623cac2ed47f7834e249c0c4892f0e02236c5de8ded11b22b647a788e517e22ddc4848903003a0bc426684cf0a86390c2a587d70f5e04bc42d85bf096a0e2c56983e08b7f02cc3d44053834e249c0c4892f001a002c00488df0e02236456c8f4f17e213744878909120613c448f83cd06b6246c029800101ca0bc426684cf0a960f543fb87ae80a71c04472879311c6228c46c8bf111b62ef4484890300a6390c7258ace80a712cc48489030f7a36742df8d2500a536760cf83791b39014e3de84b312120034005801d0012014c05f82d5065e0cac4748aeb0a3e124c43a85430b35014e029832d070e3c7c15f491b8012003400583cd06b6069c4938189125e237c38088d915b23d3c47188a317e2137448782cf1212240c0148027042a0bfc48d8e43159e0f442df8f0d09a1246e167821505fe0024006800b07c622341e683510966069c4938189125e237c38088e311461374487806100be00a401387bd1e02036448d8117035605f418b8e87069e150c28f88749e030024006800b11be1c0446c8ad905e207f45d8c6f3126d246e0d3892703121c0446d8bbd0012003400583e3111a1374487805f0052009c06c80e5022e02fc0d5817d05aa0c7c18b43cd831224bc006800b0012237c38088e50f26236456c84dd121e0b3c02f8029004e0bbc06c840b079a085417f81170f3b064c0d581810b6b05f478c440b865a067c78443cd834e249c0c4892f0e02236456c82ef01ca0bb42598f4f11c6228c5f8890912060034005801d0012102c197832b11d2147c43a85431b82132c57587a307a20f3456781ff0f01102e0d38927031224bc38088d915b20bbc07282ed1e9e23943c988e110ce236c5de84dd1212240c16a85b507010f8e0d38927031224bc26e890f1212240c006800b00120d4c19083e311d6102c27984f111be247c3808f0911b6238446c88e5033e06645de886715b21e4c16982d505da0bbc1c08099042e16d610e8d4f017e1eec3e087ab0f3a011472b440b8012003400586ed0816237a1f1c00d0016002478083e30816250c167806100be0c141a384e78eb61cda205c2cf00c2017c182834706420d4c0d3892709ba243c01480270e023c2446c819315b23d2c08c43e387c61c04376894287c71bb419088db177a0b4c0d3892706a6236456c82ed036607cc7a78ded11ca1e4c5f88189125e12cc4848903004e0034005801d001200ac46f84fd07020acc1398d4f042e3804489854b0482132c31283dd112d069e26e890f001a002c0048bb109ce237c38088e50f26069c48d83530642169c0c985b4834f102c1f1817d1e920034005800909ba243c5d884e711be062420580ef109e248c4978dff059e00a4013811705fe085438088db177a37b4472879311c6228c46c8ad911c2219c5bb84e5123e05ac26382ef034e0bb21f1c4dd121e062420580ef109e248c006800b00122ec427388df125e1c0446d8bbd1bda23943c988e31146236456c88e110ce2ddc272891f02d6131c1678029004e3d1c1a8818105de0bb408b82ff042a37fc0d3c1a706560f8a7a3c317063e3d1c7a4c35f0dea252a7a3c4dd121e003400580091762139c46f870111ca1e4c46c8ad91e320bbc0c981a69e33003400580090706169c18f8f1897631374487840b01de009c014811902fa06040c9800d0016002437a86f11296237c1af87270e02223447283170f262ec2789c4df0989102e26e890f001a002c004840b109e23aa205c6f10dea252c1af8189125e017c0d584c709ba243c1678029004e0034005800911be37fc65387010176236c47088d911c623945bb886715b2228c3c982ef05da069c06c832b0232045c20584e505fe0df448f82150b2e154c1f14eef9d1e0112427c4df1109) (ReplayFast.packedGroup 6 0x7602f800d0016002410e88df00c21c044728793041a0e0c07e88c70b6a249c46c8ad909da0e0413b88e311462fc446d8b771212240c00e889100520ad4491821b0e22243c27b892f03321df43d787a30a9611442ca477d801a002c004821d11be1c0446d8b7711b22b645f8805f11ca1e4c1068383070209dc07e88c709da16d44938891056a00a4491821b0e22181c470880100a6240c00e879b0f7e00c405e84b90b820e8411081f50f011c4602f890912060074070819518e60bcc267846f03ea38422dac061001a002c00484e509c222940d0892e89db017c006800b0012018417780db01ca243c27288ec843700340058009043a237c38088e50f26236c5bb805f1e4900a610e806100a6245c014802b09e232c20cdc027005618dc12040fd80be00340058009043a237c38088e50f2608341c082770c0a0e0c46c8ad911c2219c0298917005200ac276819b074a1144208821b12260b9417a88a501fa0bba0cdc00d0016002410e88df041a13b4302805f0e0223943c983830702238443385b5033623aa276c00d0016002410e88df0e02236456c805f05d9066e484801d03362bac40980290056014c48b82e5031208740308291057e085418184ed0e220664497419b80c2067c0cd892f09da243a388c0290056014c48b82e5031208744848903003a30b457587ab0fc6204c15f821504360c0c07c884f0346395c49345b5801a002c004821d19ea237a26ccb77160908360298917005200ac76d41a78b3a119424e418980c200340058009043a237c7968705031224bc029891700be236456c82ef005200ac17282e7063e23943c98381057a244c17a88a501c223b426c8923070603ec006800b0012087465388de831300340058009043a237c02f8053122e00a40158f2d05ca0b9c382831f11ca1e4c1c08383057a068448982f5121d017e004800b001a014c48b8353111a069c474835f12960d4402f820d127e16d435087110eca06243ac8c0d18891c46006800900160d7c4a586f3112e0834029891706a622340d388e90b6a3a7c49986450dea249c10e88df1e561c0447188a311b22fc44708b1b06ba0d6c4848903003a24bc33a867316aa1eac0378871185a23240cf869b0b3a175c1ea849c83131d940c487588b6b00340058009005a00ac2e68d80841b0034005800900a6245c1a9820c89bb16741e6c6d1070d08760308053122e00a4015871105c9083644681a71de223a20d3c0290056020e19e82e680c7229407082f280c3014c48b805f005200340058063001200ac0308353111a020c173833d110a14fa041c06106be252c004800d0016020c3af8765034e23a2041c00d001600240308353111a0d7c4a5835100a6245c014802b05ce0cf447480830eb21c7446a86a1034f3bc400d41898ae63c3a030c053122e00a4006800b001200ac0c48829105a20ac4188b7716362104472870112860b9417382f705f20c7c44888a507060e0415a82bd057206540d0819b127e24bc0308c0f0dde225c0d389330efa2424481801d0bb617642388acf1b1a2baa0d3c02d0056189c2e54189801a002c004818910822ecc78a806105d90626176818900c2250a0c4c2ef05da036402989170052009c006800b001200ac173831f07060e040c9821d02321c1445288db01f62ddc44284b712450186029891700520034005800900560b9417b889103fa1bbc49b4053841a137448780270052069c493805312960d7c03082ef01b204640c98189125e15343ce88431146165a030c20d00c2069c4938189125e014c4a5854d06be1374487805f0052009c417882b101e210426680d9079a0462106c1a7124e06244978053129615341af84dd121e24244818029004e007410685b50e02250c27984fb1246247c3d88829105e20ac5bb8bbd101e228c42088fb1e4a13347648dc110121d0c06c80e715d6045c567819317411ec60c484dd121e0834029894b00c20d7c02f8029004e0bbc06c8117032606ac0be87b111fe1e4c78c47b18312017c106802909ba243c01381a7124e014c4a5835f05de036408b81ab02fa064c07282ed1e9e24bc2da8701128613ec48f80610a9a2424481800d0016007400487270e86223414d83171e320c7c420881f17ea0b4c76484cb03663cda2dac06100a6252c1af818909ba243c02f8029004e23644728ad90f260bbc06c8117079b064c2da81aa841b069c4938189125e014c4a5854d06be0b3c006800b0012083438888df05fe1c0446c8b6f15b22fc43a182ed0cfa132c1e683cb0baa1ec449b82370bcd1fde45585c2841b014c4a5835f03e60bb441888e50e021c444a1406180a6252c1af84dd121e00a4013800d0016002448d807d0316060408b806103e6083417682fb1062359446f40619236060426e890f004e00a40c5811700fa06240d3892700a6252c1af892f0a9a0184006800b00121fdc16482fb046e237c38088d916de2b645f8874305da132c33e85d50796179c49b47f79236060426e890f004e00a40c581190fee045a48dc189034e014c26e890f00be00a40138009035603dc1ba8119022e0a8c15587f78f621c441e6c91f00a6252c1af81a703120f323d8c1a7124e06244978053129615341af84dd121e0b3c013800d0016002401584fb11be0bfc380824111b218945b78ad917e2225c3a182ed0baa))) (q (ReplayFast.packedGroup 6 0x26fc37989cb00a63b2427e405b8bc2194202cc0911366173404289af1e6a269c2f489b707aa2edc4df8499012226cc37d83ff0c8607a437e88e110ce103c0e0807500e601c44cb86fd11c6228c46d8bbd0df6377c16b8059065e271a02cc085135e016c28f859d00b203fc4c74bb79e6a269c4db83d50bd202444d9862b13261c140fe8bb69db71c1476d88d89e7f00540684f35898e14ea02cc091136602142e385cd0c6208c427e805896af033417a82e490733cd445e424b837607ba048c24b01210cde41c8336966f0f642eb499b9a520112048c0911396271c5ab8721166e266a5abc24b16ad3cde06682e69e5b1e9c3f44b57938e02444e5866916ae26fa795c3531c993c7e1978dde9e231eac1ee846a9c670e0c1c38293057d2eee05b8ca68d3b30cc34e422185e22eec1104de78c12010c0d082bd0932166c44f87ff10ca08942e08de69a3733ac236842699b70ea45af4cd384ee09f41c34c2f88a21672615c37b043d250e2a88e32920f1e64018478b86be17c4577477b8d0a26fc3b38d1a849716f4125476395b20bb2048c5bd0ef5023e14c8ace810b02144d1851500b5021678889c7010a335a02cc091011e0164090811f014203522c5c2b7128502162c5808519b5163e05e81a302e638d22c5c58b0ec639244e140858b161d8c4e18765137e17cc2c78399010a14ec37e88d917e2236c5bb8091011e1e2c25b84cf0152036408c40858b161d8c4e18765137e17cc2c78085120e138c27b86fd134e267c46d88e111b20f541cd8b7716362fc426584cf096e05e404c8b55129b2b4c2ed458b8b1e0244047858b0a7613e427b89c3133e25344df860b1a0e1bf41cc83a711b623644d98b7717e212dc05486f3136e0f5426780d9022e171c2e682310c85253604a8093185e025404986e70b1e162c27b899f0a760f5461585e909f2270c33e8b6c8b1f163c3898cd28b1f016c2c7898f11b22fc42838ad90b222532714c997113302e41978b0b1e2915863c488990ac136762398e28929b253404280e118e63b2c58986b50f6b05ec3da8d9c97db183c0218bec8b1f269c788858e9e330af41c34f1586be2c4a788c51900b53c3e6f58ace9e1b09dc1c04f0187ba176477bcb2509993bc661d8be49d2b050418d4c9f842608f2644c14f18ff3a5424e4c6b90e612725abc0950126198463f479f8e3e26aa029cc6b0bd232244db879f0e0a236c5bb805301b2023c04880e1131e04640548613137e2d5c4cf8ec9096e268a3cfcc890f3d31ae644879f193e014c38088db16ee31aa728c51f1ca131ae2e3839901b202440478ca1134612e4054811918d5328628f805a80a732844d1805319121c0446d8b770f3e36fe6df84b49943016c28a89af0a9a2d6a029c5e900e601c403a86fd11b22fc40298e1d135632844d74ec980b614544d7854d19752d5e6448b570f3d2c0658087009d8b047c09080a101ed2d5e64489b7012a023c30b8b570852268c74fc3991c932e1c25a4c89898e253404a808f010a241c7628e9f1d92236c47088d916ee2c6c5b78bf10ef63b6c4cf8c891346133426583cb07b60f743c58427073218c431484b9132626fc71a86850e8605dc7244edb97e2308a644c5d1098e322431483bf137e1e2c3428c0c9d93131c37e8ec58ba2025404780750bd217e4725899e9d3f15344d7807100e601d42ab8ca11355394639289aa9c97109c2368428872b0e541fe4e13876e193c24283969b6f0cf418a41c591b22b6417880e501c20bb40bb88e1163620042ec83d5053632543d581c50f2e384a6cec73f0ac119de38e8b77096a2c1c05d86769acb28dc65e8a2e9a4b0b8465fc339067601aa658c5e90b9130ce3c488ca95e7098c5794c0f862e0c740b4828300d530365a185d697af0bdc17c804c976314bc5d0c33f0e6d2e6e5918a3496ff2ef45bb832f160e1c745c88b5f1bda19de13d879d08a6015c4628676967f02ec7438bd7096d2c3e4c780110026003c4524b03892e1ec2570c67f142d2b7e57e8a6892971064609494385762bb20adc38b09950026004815a927f002459f493780123b12496c009125900f6004803c926700246db4079801201e203bc00900ed00ee004803a80f7002403d403f801200fa497c009197d14be004852e924f0024587492380122c0a035c00900d5247e0b4815d0631246e77b84b6922f19fc68f491389e20462487c4570885242614382ca92071cb444648858502099a427c28105cd210e0ae8144902715741b187428f6315342ca479d87520e8456f477d8d3e179a388cb5507b610c43db45b5857213b42da46b5899e11bc26645b59b8e2b3c10f827715d513b60fd82950bb10ae60e781c515c10876070810284372e6c25c419b8172066a106c6b51e35066e1d38b7f1e8106261ea80fd8a86132a031c2b9039e087a030c39d0b85017e245842280a7155c266402d8342040a015cae5008a0f3c20640298a861332013c4870c9d00761c087931105002e14b800a801b06cc169400b85220e02004c189127e007449980091e22244a004c00d0012002c0138897003a24cc02f821d11be3cfc7284027803a24cc0c4893f005a00ac30985ca803b00340058009043a237c0c4893f00be014c48b802700561c0446c88e515b21e4c106838107060acc07e88c70b6a249c00e86370336091c0f982f500c5) (q (ReplayFast.packedGroup 6 0x1b6c1454fa7887201aa5e0c38117820b4a6adc33f1ab53e963958729144d3e8e39b8fa18a6224fa7cfc2bd1d213e760ed82e084c309840084b47968e30c27cdc72714e53e6618d818702893e5e32d8a6a9f2b0d0419f806a9f271c8c5354f918e4a298a7c7c72514e53e363348a709f171d747c4c7371f0f0cfc4974af795ee0bb27c2c2e10f1a0b9a7c1c76b17613c361ea8557147909e613e8f0c84e709e41394f81828a01ac0c3833f04b20c525ebcbd713f217ec5494bd78bda181c4fd405380a62f5a607c053181d34960298d249763014c5d8400980a6002249fc053127d24b6029892c9267014c499401180a60042007c053001d004e0298012925f014c497452f80a614ba026c0530099012602980489673014c59c406b80a601aa421c31b062a061c4214f7f85a60b5c2e1815308a61e8a7bec0530a4214740354f7b82c23b7a092c7a3024a1eba0f8c28903e138e602980131c712076029857d0afe20727bcc77915d53dde1af8ab4895b16ec22e84ac997f014c65f4c7f8b2a3a1c63f492780a6249a7bac053067e249a71dc053002638ea6aec1e905c922c60c78d5c900b07f42f881d10b86229c4588ad9100a2094176821f06ee0b4a7b9c0530a4e14ac03547638ec61fea7b8c8e90e36235a7b7c54d17a93db67b58abb0e3e2a0a7b5c71b0e4a2a027b3cab31ecb1c6c55a4f5980a61cdc1a1893f067a11647ac8f5b8caa193c15482669eb3014c7b38f5b0e6e0cf47ab8d89146e24fc22c83430a5e05a400a81490caa193c15486b71ec23d640d786f50ea203cc0c84f5980a63d6c39b833d06863d5c6c48a37127e116432786a11eb219f432a82a9110a24bc51186f3145a3d9417280a9096e2ddc46d8ac31ed31bb45194f6780a63d6c39b833d1eae362451b893f08b23d8a7b2c2f905ea28cc02e89ec9ec3014c008800f002622327adc0531eae1cb439b8343127e24bc22c8a511eb63d8453f4f638ea6193a7b0c64f0e5a364c3798a7912d624a44d483050cfa1a847ac8ac30be6238446c8b5f16362b645f885d707161bd45318f5f96aa3d761a98cf69eb73d5c3768d929eb328c43968a7c9eaf014c291893f0e6d3d560b382e29a57014c695892c9ea722ec407854d18453d460fe85fd0bb53d2e00c843d04d11ea602984390a3601aa093caeb189a02c409387a89af307746bc4cd7830a335a7a4c13906353d1e12e86509e87378c50c49b78c6e26da6f1cde314253d065aa8cf69e6b19645094f2b83fa080c0ea433186620aec1c04495892a0e942044ef18cb6285a766c04b0a013b2616186e69a37062c05342359a36014c11a804c9acf0bec6b34e7988ea393a709c6e304fe0b22105c20b0485378e3348a1c9b970a2418a4dc78d1e1e2a6cbc661142d349e22c84449a3b28ac0e889ec9a27062c1b74d038a2605740a14cdf80ca14fa66cca310cd228aa66bc0a5028533064e78f2b140d328630083a71a2532562f785eb148d24de029800f126d2b8650c8ae114292f1623a8455095d2e961a5851302ba117c29f4b61817200b20d6c1ab035a057c025811c96930a9c3284b0b8bd60f541d38499139739e461149c781c202e40d08b1318a6040a4e1cb0b162526fe02980110026003c47449bb8096091a4dbc04b04891dee156803d80a600f235ec77b15351aee029815900d514e635d80810d7914d629a80670a7119de01086768573008c15c479d80461e724d9c037192926be01a8dc6886710cc70949a78bf23bc24d1c9351b95267e2fa8efe932700dc76640b58dda02d2442c1bb1109256654f865b154123760298011001e004c44b488192b228623bdcd9715591d866f18aaa8e27031405346a780a6237201ec011007914ee6bf88da812b2aec70e8a708127040c3e98882812307041cc8880810b0e642e7405d8c1a2e92029c0530e26270a029cb5d010a270c049805313461c0446d8b7700b9014e04980911366014c563899e812702144e180911366014c4cf85e90c6218a430b8705132626fc4db88db11c20af40fe8b771002087c0e085cd07320efc25a89a2810b1bc44d38085135e1bb469386ef1396271c4db854d06be1dec3a1405d812236fc4d94059865e0b4a029c053138e017402c89c319821d8466b405980b2269c37a805319b1016602989c719ae017404889b3012a024c02c86fd11c22c6c29d86e50c2626dc1ea85db00b21bf44708b1b012226cc02e8093012a14ec372862b1326184c0fe89b68a771a9c02e405980ba025404985e90bf22f12029c05d00b20e6404889b31a06270c02989cb169232845af89a280e70d7c57e40538a7602444d9805d1a06270c042805907fe131c02984bf09f9017602e8ca100e501d61ea8409181a2182039cb6119b101761ff8b61139601744dd8cdf136e1c4c4df8085135e126402c839913862f9429d405d80e601d402c8b61139601741ff83c3159a1b0c66fc0850dde1bdc4e189a709fa014a5b0cb6119bd31261e98ace96c31bcc4db89bf0c1602144d7849900b20e6437a89a707aa2d843804c41833231225f2c60b17ca0f546204cc1812233025dbc0ab05ad263e1978b90919b241418a405980b202442e389b280b302444d985e91e6a269c02c89c30c4e18bc30a89bf132626dc68e83d5010a26bc038c4990d0a30344664059810a3cd44d383ff012226cc37d80590c26) (ReplayFast.packedGroup 6 0x443c51a8a8f156e28744f383211e15443e3908a2913a228cc503832f1e1544366fb8f631692143c1b78d13014e01da885cd691bee415e4df800f1fd5273687d884120ae442437f89cd11b22b645898adea2131c8451951078e4228aa87dc82b17661bfc5008afd154543ce22f90f2904f0abc41350f39c1243ec1e24e819d022a3a856d0ad06e142be26b8cd70a2542b6879851f0a2a42b42be90a90afa1d5c3a7818f215e36064df80130022003c6c050ada15a441600b839321f142b6881845f078a42b41b7510380fe061c3d08512a15b43cc20a851f055e0a8c3a490aca1e70d2c608801721e6144c3aa8370a20329545af8a98915f22bc58a8b8321ff238437e84b514b941ce8398a92a1fb30441a590fb802e43e68798512a1ef297c5af8ab6a1eb19844fe50f382ba061c0a150f184ba1d4c32850ef91ba38e4876ce53112143ae65f82e6a1d31c6c83250e78e362ae27feca990b8622a47fe50e596ce438e515872115354386157864ea1bf436447450dd8e46235286dc0131e6226fa86cc71d11a9397652289fd153e29ac72e89e0a1af1c9c51650d5955a2a9465e8a02a193432455b4d65945a35944f650d388ae0e4c1e150d19466433e3938ab895bf2b7c4f950cd9c2e28d2865c7271449245e5578a4d156a29cc48b8aa69c17382c4f350c98cb62ac272ec3d51cb9431e5ee890ca18b3cc447450c3944a31cc4e850c1925628da85fc7710dce18ea85ec013212542ee3d0839300f542e668e8a06a16f28ac85ac727153942ce7dd8a9ea1632ab43478aa4a15f0a8c856c6e70d7942ae17a82e2a153105422d84aaa14f2fc439190a5948a41368268a9ea147003c00d50a19fd623a284fc2c90dcd42760fe8ae8a13737b46e750999256425e51790959456196451850939b0226fa848d0910e4e1c8c5175091946e423e3958aaea11b2f3c51a872b1559422e7578ab6a11328d450e893b1405421e20a845b079142165b39078855717141555083865e284a840ca4b155a2a9453889a715650aae155907f84be06fa83ec36b06da004283dcab11cc22a6283bd03920f241dc80850798e462a5283bc66920eb1c8c5545073a0362a8280aca5914aa296c52b89f10d021e2a809d015202541c66318a04a0df25f43938a34a0db394c4f849cd9ca627325a4c2af169141ae5028aa71ca62ae2834cabb20cb419454e5067957641963348ab4a0c341844958cd8a0c728545068a11143e28645048f5320b941864958a34a0bf29cc5538bcd14992f9624c8be4a0bb28545068a17133e28226a8ca591aa2296a7cbcf9714e1416e32d8ab68437086c37e5059823a047c0af80d4a0af2a1c5168a151cbe277a82aca3114322a2c70589e2a0a72adc5598aad14062a94828c67f00b9413e32d8a88a09b308c5354c6d952a299c5498a4107aa31b2825c5c30cc2412650b81d113f9411e38d9010a08b40e480a9010a0872aac54c8661156d3a465448e9113c1410655c8b5f14c140fe1978f08a07b1c8c5555033a066287a81dc71b154940e64c48abaa06f2d9c54d503596ce2a72819cab9140a2a740e88b66a06325b48104f9d85ee3e72810ca4b20422aca817c2f705c140b654d8aa51406201450e502b957629c42a68a8ea01340245335029956a29b42a68a8aa04f0f545355025954e408e3918a9ea0432aec5388aad151e2a947a9899ea03f1a3c67d501d95420f54523501b8cb22a7a80cc08100fe0dd280bc211037d405638d871d155d3abe7578ab0a0272aec808c7231559403e25a8a60a01b06fc3188210a01729bc2a68a8ca0131534542500785c20b9c17a80d2a00b295452c865914b53a9e5338ea714d9400e50a8a0d1436286450b89a714113bc67788a18a0032adc5528e5314053ffe38e8aaa9ffb20a446d86fd13ca2c4c53746bd92da1af279acf35142d3fee54c8ff9956219a455b4341868201aa452c00f002622947fac72111192296009800f02ce05a438088e50f2623645f88ad911b62ef45bb815d02c601940a58067005e21b441d8039126e303c18d835104d21c6c5a886f30dea23744768ff50a42146c47588e705de0bb45898e5301ca039c1018205114a38ec4d9811709960bd42a589971fef20247084ff588863d8a7f9cad305d93fc61ba83169fdf2d447f6c71b137d3fae77c88929fd301ac7f3c4390c9d3d2665f8f48830b062c0c2831c814b061405280f6987b17b461e4fe583f63f0e34985d88ae315c42b68b5180223f0a0e2c1fd11c22c6c2ec847111b22b640e282f105da0a6c1ef817716a13f8e37386e1053e09fc31582c88417076c1054fe184b61952604c4a918113f7e0f486190b910ba60f282e89fbb067c0d08eee9fb703347894fd98696108a7ebc75d1f453f5609f88dc9fa7197c4d14fd18772171a719c8191c650346262896501a13f3e7538a669f9b29b47c68a669b9b29dc6e68a7a9f970cbc1c14fc98b3e236a7e3c85b0f453f163348aba9f7f3efc55a4fc3801e004c46b4fc1890e063c15780109f7f2abc32c8a9c9f7b1fcc3d14fbb8cc22a4a7dcc4411eb53cc679888d49f6f004c007801111d93ed63cb8046976b18345da8f9e9f6719645494fb18cd22a92165c24504860a141654faf80862d327d6c1eb0b990fae1f584d68b6f013c08e81170b6e13f27d5c6a5058a1b9274ecf271d39323664686fc9f53))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac2d0851306260c3c14586dd0dad11e6119845f0a76016c1c98391206e440c1dc88a706d6135400984790946144c0ae853e846714ec02d903704663ff4870c51f0d7940de1c9865516922b341898513031e43827fed0870466016c1c883930a76440c7fe8927067e40dc86ac927067e421628c8eaea06f0dac009857d09121d3439b4761a00a44045af87609ffb08cc35e475786d615f4009423380b60e4c29d87571efa40d43ab851f073214ec02d83930722145429084c3097e3df41d891030466229e3b890fb06e908ce00b83510bd20dac37a84d5002606ac07b86dd08f21bcc289864106260c3c14581c10466079408c8ffd206e2d9c4c78a128eaf016c1c9853b0eae249c453903584ba1952453c7570a76249c22f83c90c6e1874843805b07220e4c1cc9103067e13542f488a706e93ffe5af912a914f0a9c151828b0382229c54c8ab9155628046e38aa2914f421481a475788be0f2430e853b00b60e4c1c8908709aa18dc20c83990bd21d5c5d285130a360c4c0358ae3114d1b5e7d4828b104e1b5c748c4890025229e187831320861be481c8fff20f20a8c14581c10b86229c58a8b4311c2435463190f48eaf14ec02d83930722421c26a818f20262d2456686a3002513561b5836d002615f4356848880b714ec22f87570a3e3df4748805b226e44f430c913520250aae29d845f01020aac03c8141014e13543e8513d8eae3a4422f805b226e14ec1e286250a3e3df489dd1350d7944de31586370789415e535854d15111d566ba905680b71d5474887571efa145429d845f226e0efc32186f700b644e41ba9103831e440a89cc08100fa0aac2c687d100f144de29d87571efa147c3aa863d0d7a016e12e805aa1df44c454f47558eae147c8778613077e145474887550ee243ec37c83f79ffe0fdc1ba50fb810242a441350ef88be0f1430e84151d523a443ab851f0a2a1d543b888270df23ffe1ba818b031e135a748c7571efa147c26185210a2a1d5429d845f06a20dac1b681ab1ffe17141df90eb21de186431584b10dea0fe47488d751ad2003c4738937132e26fc46f803921f53a462f4908b0dfa23647488ad9009208ec3c8811a9d23238446c88e516362b643c9912105de0bb406c81f302320c0411e82b30e3a3a42877c7571ffe0efc87786f30c8543be3ab853b1efa412c29d87550eae0db47ff83bf009e145429081ab0986117c2e290eb05fe048437a851f21de43ce555871d156d43be3098351073217a438288e111b2219c56c8e5d0e3a40fe5388b1313cd3ffe3ab85150a7614841b681ab06d63df428f84c30eaa117c1a883991d520f1420d84150dea43bc14482811ffe43cc89b81d904621af40908d69161e003c4738997137e068481f88dea26f1bcc31e50f385020a240f290f29fff18dc7ff90f385c60c6c18180a5122543be87590f29ad315f435b8d689fff17a430e8637205a3ffc12e8d750d42194c21f800f21dd43ce1b6836b06a243cc35e825d1aea194435b800f11ce24dc4cb89bf11be43ee197811921f543ce2f4861d0c6e40b47ff904b84ba1a843284fff9ffe1bf446d88a920962a4c72989f88eaf1d5429d845f1822304c20986170c521d5c879851b00d644cc89acb4904ba194432a843f0d8544ce28c9012a25f01ec36150f3a1e62d244a5912f087e2c2432a512f96921be426b912d831624da87ec8a5137d43ce80990f1924e0cfc757c7750e6d2e863ba800896572e8449347579822304c31486310c2e106c2e287550a76117c1cc85e90dea2cac3ab851b21e201aa3abc36b059a1d5c879912d05fe3aba879c9271eea09741454eaf86da0dac1a8853f0272058c2898ec5087e003c8798e3896570e64595851920a643f47574b2b86da117c1a88399225e44cc493833f165544ce17f853f2266058c7625133a1e6422a898ce5313f944be22f91250a7e1d240044ca3925628a44f68a37144228b451289d103fa1534651510fa19629ca4a5c50b0c9e121c3614755897e252a29dc3710eaa1d5c376853a8eaf142c3ab864e8a771d5487c853b0a2a304c4a584151692443a88dc7212239443e1b781810e9216ea886c35106de344c8878181023208ec08d50fb9e162c3a29dc75521f2443429d50ad85060b9a29dc755215a171422f85e91826252c20d86170c6218a4896853aa0ab2d7c475453b96920d441cc82ff06de344c0c0811f21f6210429d8a2313e2296c73a8a0a8a7743ec42090550a761c14519911b140143b644b90ed11bd44b63a491251eae14fa87cc017088243e22d1ca9114c2287c60189e88b43159c2d185a1104e004a3aac75506e1441628d806a8eab1d548825117a23a1bf446d8b770e4212d452f5105a20a445a895ca5922531c8c530410594ba27940828a1aa24f2d7c52f512582ce05a41735117a22e448e28f908ca0bb417450c5121955a292c5388aa5133e2aca88bd0ad0b8a17a460986170c6218a488b511fa1a224ac88ecb5f1445446e73a8a1aa2331c9c530511788be39fc1cc90fd222b28cc889c72b155543f63808b5f11c2296452d8a5713e22c6c84e50f396be296c52989f1176a2752870c487002542b685690f30a1643840c7836ea1e743cc1b84d7584b635d400850f3a15a43cc87e83b1221b130c886510ba2161adc888c01120ad33663908cd8a21b3df43a9910ca21f) (q (ReplayFast.packedGroup 6 0x1e2a10cd19d0a3e08643168c12a21f28dc5538ab512022812038d0c1221e24ac51089ed145228b451883d500e1468665a89eaa33b4674866519f942a45bc4f5519d8dda08628cdc81b23332b648b7518f83a2309a740ce8115150c9e17382e105f2034a10cc3270432147c60986310c2e0e642f4918f14662a8c5008a5d232f45bc6bf8828a31f147c88e8b5f14ae44ac4f84219a19a1bcc8668219220545be0fe8b2284330c9c8c883bf0dea3df426185c5073217a48c7862b0b421bf44708b1b10ce45bc1738721144227b45168a07144a0f544c782190819463e02d8327231e46441df86f5073217a48cb516f850645bc33e8651179d465e3bb86fd11c2219c58d908d232a465c3a88952a32f1d6433e916ea32b2a945388ab3151e34545255193946a29c462e89e6a3230e642f49117a22e440a8c7c5e9220614541cc9116a31b1c848c5c9ed145a01745184bf78dfa23943c9872713da2fdc5184b6b92562dac382518787aa461a8c4c7271465461e8b48702a30b12d452c518381520b9a6b2ca370e422aea5b5cb6b1ac9402e8058ab8a3031c9c38d8a34804f10fc01350cd92fa4332813ca310e562aa26dcca9f148a36e48138408a2ff2d0c5f1517d950e2f8c51f517b80920c0411e517994d231cc4ef517784ee1b4a8baca53142230dc4ed517394e22f8c52551718e4228928b7c721144228b48b6cbe3144945ae5ac8914a2d3238458d8f50a2cf0bfc08b516587aa3d428b1ca2506a62b7a133ca57149e308c51c413780ca04dc03c8266a2c3366c4d6515f8e4228a26f0c721144520de6f08a3314de27941a9830b162620ac41b4de19bc244727decb670cda3ef40ea515d857a27e2193c757064d456e07289b29d733ae437f515998e627a2050c0a10075453618189469a6334c452a43278dae0c9a8a2c64f05521952235c72714550c9e193846b22993ff686b8685109f1c9c518446b864e45144278ffd0c7611ac20984151ad230442bf8f7d0a16455c66c89bea2af1ae46c2515585aa284a7f5cfeb22a71ae48a8c26100f111ae193846b2299453e0ec81bea29b3364866510b8356244a872c07d0d8511ae1939145109e3ff431d8ba50776105420983990bd21bd42618f7d1ff64524885816b08d619f48728cd9153625144e28a71154a28746348b6711c230f40e081cb163607cc10285d71366025c03b825b037d43960f282e705ca0c7c17a8cd9146a2a3c4f383531e1511ae0b58ffb04da19446fb813305060a0403b80a705ce025c06c80eb0dfe439446d88d900462ef456c8bf119b228d454d8987138a2acc5388aa5151e28744f38ecb03960ca433589b3185a11ac3d5514b8e4228c28a4c6b904ae19427f5c9bf00223faa8a3c1bf03e63fec66c9061953630f45524ffd8c4a3ff2427d145064e18f460884c31efa1bcc31e90610bc21944141884ea28b0c9c35e513d83ca0b8280bc4810f410c9e3ab83269bc31bf41a988db106a0c2a453ce6f068d09861308650864f0c9c45383990bd2117c60884c31efa1b5c1e29137082a18746f0807d228a451c287864d227a405c03b80a7128e03ac181501783be405a8a3cfe100ee04f4289818d014d45163b891429bc31dc48a186a31bc1450e4ae86e6826704cc09e913900d545060fe8c3ca27f25f451a513d925628cc51589ed217228b437f8b29965239026f0c6a520de2d424e6ce090c821a7c3274327914e117c37986a1226e16844a988a708be3aa41e284151ad2016c37986f50d4230447be8df7226e1b5c26183990bd21d6466586510a1e095c140828305ce0c9c03b80a701b203ac89e89cd06a628ca193c00f1c763d8471c899711260c9c6f0513d8e0a236c46c88a915b2316c51589ed2172390451651399bee01da895c3531ca5440e51990fb8e422ada87aca21144a308c516507794e22a946118a4aa0070f6c2654e558cc22a924a7c121129e395408e4ffd88be0f12688c359146933060e88a1c914f42343abc51f18211d562be857f1b011b5e28a8c108b4328d41a990008a772d7c52c430f9536292c5528ab714e20f545e342ab9982284202dc53b00b60aac81b9103061e171437685a10dae0dd2340c7550d0a1a0454f475595421a3c55446d78dae0cfc80945a1924e404a187c53b055640dc187851f0b421af236ec5410a25168629d805b05560c3c28a903722061bb41ba870721f50c3e29d82ab206e016c22f83c90c661bb418786bd08f30cfc688430f924e41da155c05b0a76117c11982ab061e171430a8e7f1efa1bb489a430f8556117c02d82330a763aa41e383c50a3e3df420a8621226a0dac1b68d690ea90aae02d91030dda0dd429d805b08be0c3c2e28e7f0dda130c28a82ab22710c3e22f805b046643841e342338c4e18cc1e2405b8a76117c02d8393072240dc88182330b8a0ecc18789270a320cfc39b86d7002611e425887750eae1d34244447980b614ec81b9103046617141878927067e1b5c4228374861f016c11983b90766171429d903722060e441c9845f08f2168428d806b061e404a36bc2a705460a2a187c51b002e17a41b587570026144c189830f05161bcc16682390ea61bd4803848901ee400c06a85ab0b66046484586ff11c22c6c890871d14b230844f045a18a7e04e42898757202511e611985c50a76016c81b910307220e4c22f84790a36) (ReplayFast.packedGroup 6 0x8cc22f862921a60f0c1c8851302ba04fc03588ed067e1cdc36c86d51d223ea2476c22b08be18a486982330a2605740358897a06a404a187c1fd13e108b611688b516362ddc87f422d97c629245af8a38845708ac376822b046640843788515045a147c290830f233a005c1c983b10a26050c03f91a720610c3e810822d0a3e016c7c6422d8a3e404c11586270c66382428f90251ef908ae28f845f00b6225c115863b0762467447686bc8457337428f8b29045642343508acc8457016c1198cdd08be225c7548b2907262f7c7be83b10c820b1c25f86f50a26029428f84c30bd240d409f80130d5e095415881f3045608b4821811d0dfa0c3c46c8ad90e3a0bc453580e113c12f7e35687590db21222594ccdd00b612fc22f88970dea147c28a8f7d098614841cc85e9233a30441e29137181e106c0a0850f027e029481a81ab02322ca412c8315063e0a2482191b9037e07cc8e0489799ba145428f845f00b60e642f483bf07721bd48ce889711da2f7c84586fd11c2219c38e8db90e9523b67be90350a1e303a44bc51f07720efc28a805b19ba12fc37a919d0b8a3df4261852108be0e642f4862b181e013c05281410a1e04fc81a81ab0232225c12c81bf03e623b438290f291db23844338b1b1cba1c745388a4b179a2a9244bc89111da231c46f88970e020f548b44f8d9f1a1af2824c209229d411680990419bce40d2748c2551d21337628f8f7d19ba404c1c99025a06a433266ec51f00b633727c6cf7d04ba3e32810c51f00b60ee466ed19d19ba404c7c6cf7d0caa379e2878edc99bb147c8288f7c9303189c31983c88c470a0c32a423396f21bc41194621954e28145578a37213a2c7c8b74615a2962aca119cb790dda08ca166d0350d7908ce1198b790a1a117c02d83990bd2188c49385190a3e41042c480190c2a0f2431c86211296260413582cd213224fc14581c1204a33745308a05232e28da66ed079184e40524c0c5e9175640948de9079202a1c8c8248c268c2b188c1198b790c2a150431685e90a3216244a589170e464732311c23316f2117c66e90450b12188c1e486211296404a311ccdd04661af48228f7d20820ec45bc89810c46013c26184bf19ba08cc2a08ae3004e09742c6818d030604648c08ab515222a745268a051bce27a2636cf8d14d926068228f7d20820ec466e82330bd226048549021239a19846368a92a083143402d9040a153142c566865304ba4672822ccdd0466142c36b91dd228a1af266ec23316f2142c30a8cdd1302193c80950419dba467266ecb790c2a08cc28591a884672de437686f116f2189c22f86330792147c8228b790c4e117c31983c90a2a147c7be84c3097e18d402782330c36142c1cc85e915c6009c665825d0b1a06340c18119230229345538a051dca27a40218cdc9d9328844f7916f14852de68208ec90af2016c2868b79124e46b48f34ae7950a2b9c5454ec9a3da3b2482083990bd21d847648b790a3247b482091e70a820e642f483b321521bcc5f28a8d14de2a8c5588d0b14912f965af8a5b14b228e45298a4f17ca295a6e3ca991b8e28028d6d1df165a42428ccc6fd23322362596c33f16593b2676490a996f2249c820850d00b646b2764cb790a32249c8f3857d0afe1d7485480130d5e3b228d6d091067e0c5a5bcd1ed20820e642f48b79224f422c89391d1235a1bf25bcd041236a117c8f691b30a7e059c82091e7073217a45bc90f723ae44025bcc017073217a42e283b30c56184c5bc908ca3df04641814b79a1ee013c27e90eb12f20bfc08e871d16f146ce82091b2a3db410428f908d00b647a6286911f9dba3df2820d1e70032142c22f83990bd22b8c013914523ba004c2bf91e920823d6c03282830a7e47ac7574ba19742447a8f5cccb0e6d41062bf825d124e410438d90f6a3d3479c2859145004e004c2bf851f15c63df412e90cca3cf143422f805b181e46728f2c2590639478e3308a88a3c3034c4a351df8aee15ec00951dd8ace15ac00951db948a27f450b8a59033627828ecca4513fa3ebc4f051d78cc214ea8eaca0b03a227c23bfc32f0efd470637e88d915b247045338c4313b9474e46c8bf120ed47465af8a5aa09b004c10782b0968329145a0904c844f0954113828aa39f45140094c6d94ce290454e8c6d1ea62a128e6ca9f155e29145358a890d02472e7a98be2a393059477151c79122461c46351c582ca029a594c8df1182224c44b88910e0a074459451c386b61eaa4e6c61d0c3e27325c0cb8111b547065b38661198146e65558a95142e46e44fe51bf84b206fa8deca9d140a201450f51bb954e28145268a731ade27a25bcce5d16f246125efd19517be4482113c2270561406e80d8a929983330450151b983a2377a5f5cbeb1241024e07080929e332aa478c89fca36f099418e4c11a33a016c608845f09863df469fccbf1a7e43aa8dac579202546ce2b49012a0a309748094c11a33a016c22f8c11182632fc30b862d0c520c5c0a0905082230b9c08882e08a7714ec55551b194ae27c46e38a58a0ff41fc00851af8d423fa28d6c8db16ee196c8c251ab99fe01ec8d351a98ace404c8d3c64f228a1b0a828c5c50c620ef465f90eb062a0c5c35d825d04b2237c44888d5112e414400d519da33a08643ab4589810216228d2caa515362acc50191a38d0a))) (q (ReplayFast.packedGroup 6 0x10fc32882ad0d852c365d98c6695ab0f9c1cb49cd82823b7418b85131efa14140b489c788b214fa4c0c139044d189656a807a81df016c2f4862b0c52404c20d85ad01de2d445538ab9149a18942a0857b115f3b6c5394625883616b45a8813f0c4a17340f581e30a2610e4220806b181e178c46b4625883616b45a8813f106e46dc312483786a241aa312c5cd0433241410c81ec81df03bc80986250af61be2077d0130b5a106c315805b01de12b409f88370b9a07ac0f185130f523df421c8441181e14fc46f85e38316178a41bc41b0b5a12b42e6813f120a195421c8905106e01ac0b4831a906f0a2418d44ad801e38e2077d0130c5218ac02d85e9095a17340e081eb03c603bc37c46258b5a106c7f640ef8b5a106c38d8aa51406292c4df813f03fa144c7d784390882279c035807701de178e0b380a6895b12b480945c58ca2097428245ad8d4a3c6a29ccb491a99141628b9104895b12b450a8aa500b617a42e681c11e3d12b62f486fd11b22b64315805b083617340e089050e3619445018a1d0d4a07f46ef89bf05da0c7c09f8351063111e66e581ec883710fc351864e883300540a080c9059a14740f590ea882b0a247be43c980d2337a1e3ccc31fc50b362898459197e08e618b831b054e09a2119c9fd03fa4762116c723226108ae472879304f1089e144834e84330a2418c405b81aa1bbc06a86f300b5083e009813f0a25016e06a805b0a3e117c10c83c90c4a187428c820f073217a45d0421980b6147c28c80d5041e0e642f486130c322e82107c05b0a3e249c06a845f073217a4107834b079240d430e8760841f016c493833f0a3203543098eae820b293454883e31569016e866805b19ba3df46f38cdd020a3df416680d5020a2734809417d8e362ada082c05b020a3df41dc919d1bce041406a83b9233a3df430985c50466144c81a81410bc646fc862410581aa184c30b823308be0e642f490d30a26057488b806b206a449a06ac0d50dda083c06a82330456117c08283c713020d2c2898525002e08b406a820f08f2249a06ac22b020a0d2c22f83c70466083c2898123124e09b428c85250032005c1e4841b08320e642f482190dea089c66b814300fa05f411c863d0ec22b34571824904fe0a0433e82151d2203541678213047a0bd420a8a5d14de27945198353096a03842d64415a2023a44457867d223a1bfc20988e117a230f468b85c30cd606cc7518fbd064a20da06ad101115e035408c841514ba286c4f28efd1465105688e86fd11b623844728b77177a345c58d879322ea3a8c335841317a2175c2ec8b5f141627541908bc310fa0ca40058ece88272d7c52b423987920e642f4875d0c6e002411c42278bd20cfc81a88450ec1086611581050696117c1e38233041e144c2928017073217a410c814300fe089c8d38760844f08ac082834b08be0f1c1078219124e4244571828323d5086611581050696117c1e38233041e144c49390871d52016c19f9035027e086431e85390912004c1608226843308ac082834b08be0f1c119820f0a2604fc493833f210e3aa402d82190e6d09ae5518a01100a2a6211cc8af047244045af91d50b8508e65518a011532327450d42198daa36e2107c20f0dda0864115845f020a083c4c083c7002e0d2c1198ba50a26146c11642198456117c082820f13020d2c1198ba50a360b34035420f8456041422f83c7002e0f2420c9087069608cc1cc85e9174a144c28d820f1ac2050c0be85bb0eca43dc88d8ffa841f117c1158105078e08cc5d2851b0696144c00b83c90832421c1cc820f028601fc0be85bb0432332c8d342198bd21054821420f88be08ac0828233174a146c035834b206a1af4115845f020a0f2431b834b04662e9428d806b206a0e642f49039208641e45af91b0820b0414376845f046608ac1078219072604144c080170a260574116c14300fe3972088c70d0e0e12b2082c1110826249c1078219020a2b34571828316190416088820f04320ecc02d82330456104c29285190726144c66b8017028605f437a81050c8613f403e807f124e00642e283990bd209ac35f87590e6a401c14580d5047204645f28a5d0f5a28cc4f28a1b151a0d4c4e34105876613f400b83990bd218ac3ae8845009e1d64004831f0cfa035408c81050e0a238458d8b2916be08b452b41118df2117c2e2820f04320e4c1d98413002e14941198513028601fc0be8cd70a320e4411590af0a0a044406a8bdf0c5639768d3909097bf013c8b34111927e0442594c9f3196a29a220ad11b21ed104e107822b2321083e5ef86ed00b635844938d5b00b635844938edd0a1e2f7c1078d61045610542098927067e08cc22f805b161a0c5424482551651083e6b0892717be1464107822b0466117c02d90d3078612c41c88513027e3972748d1d11561397619f8b0d1b733a4418a4d618456337622f805b073217a466e8d610a7e04e46074d618a3641040354cdda1ee1c7429d4bdf845608cc22f8bdf0c5a434c289815d00d640d423c9012982332fc1934bdf841e43545ef4b2987660e642f487d116512f7e22f805b17be01ac09c8b1897bf016c8224b2991da04fc8f2807691db38e40089054841f08ac119845f00b618ac31488ed21a60f0c00c8391181e2f7c107815d027e004c03586af05863582476c5c50456) (q (ReplayFast.packedGroup 6 0x17a437f85e90a320d6452989a10e621914363835f04561d04529854d149e150442689d509ca2ea2426c8e31146068461747418aa6238458d81fb1b721544567884d0cf10d6647188a30a320d6404680890b3a26b21acc5e90a320ffc5fb88db1152238458d8db917a223943c9880116ee09e43a0835897ef14642f483ff17ee38e63938ed086b30d441ac8a291ac3356c49341cfa076073c661c71b1405073e2f486fd1986353407781cf0c8109de24e859c839f17a4470880107fe1c6c4e28a5f151e2fdc0e782771e052fde4708b1b03f636e446d88a917a22ddc2a685510aa62dac5fb87ae998717a437e80ef0c82353419a85e911c2200458d8d610a2e374438d81fb1be6330a0fdc1fb0d2e17626f9c3511a2232fc18a8d39062e09740f786bb05cd330e4708b1b1b72236c4548bd111ca1e4c5bb85410456330c538855b14be29c46f3855d1e4a2bb26f3ca5f075243da6e8c08b010e17a4111c1fd0445372e12e806a9ac317a44708b1b1b72236c4548bd1100219143638d610e3628741b48a5e9b7300dc01a85da9ac338144ca4d4d81de0cd42f48a9313f21bf446c8ad919ae33748b78a2a99bb249c12e833f15c63a544498d39083616b418d81870021335e38d8a9a998713845d44bf790b607da19ac0ef0bd20cd43918bf71986147c8094cc3953e2a5449c897b13720b3c52c86fd11b2238c4728b6f11461e4c80987310a322a243938e8706be1d0c34a8697198609e465e4cc387523ffa65ecaeb066e37ca625c28104952fde39189fd153e03bc54a893912f626e432083ff0bd21bf447088e311ca200458d901317061e4c28c8a890aa2154c28f8a590e821cec2ec8e3f03f609e471047418aa615443a083611c7e2dac3d781cf04ee09f43cd8225189600c25d4c8d915b2238458d81fd0bb60bcc1e580d909ad2dae2a98e2083ef00140fb83df0bb513b60cf859c866b03bc36385e9066a1cc439189b912f624e454a8a9f142e27f428f836914b1127e33c88c305b21e9a1b4c1d10dfe236c45485c308a6238458d880109da23943c98bbd06d21a5424f836304f2426a24fc7ab117e14f433c436983a21bfc46d88a90b860e844708b1b177a38fc3bc8f7f1d660b5a16cc0bb065a0b6219ac0ef066a2a9454d8a032162450219ac0ef0bd2127c4fe8a170dfe238458d88db11522a5433a8a9f127225ec4dc91b921de0cd465a83690d2a374224fcfbb0e0a238458d868f0cc232d44fc436592b22a92077c36515722a9c24f80d516d62ad407785cd146e07042f18a1f15862c9e5938c3096d70d9455c80ef154e18ac5028a370bd246621b2c0ef2312035424f85cd07e2127c1b280ef0bd2421418f8bf696d31c9c5114365893e03541b28b398bc617321b2c49f01de18ac06a85e906ca173441b87370512249a1b2cb6b06c9127e077849f1ac92b162b284e109ad23d6338866f0b9a2bac0ee81e702963e9c7ad45b789e22b1226ac79b1cb1127e077906e86cb2a8c5558a01146632f40fe836511e90f1e7b3871b1a5a2a9216dc35f157108ce1b6836b001e08ca166c981063908ce1a8836b06da237471c8e531c750866314862b01de016c2f485cd038208641e381eb03c63df424f82df05b60b343a4831d0dea02942db82331546280452487ad1ade2792119c6fd04661c7426a8aa51123292c1ea8a70846708cc54f44d591c22c6c38e8aa514063d4452542cd86221d1c166449f8472050428786f50e920c54134808100f20fec1cb43c78eca18ac48283c71efa35dc3a48314878f18ac144874911990866879805b0b9a18ac07785e9043207ac0f1849f197e117422c83c70dfa238458d8b6906d60db416486e70cfa2ce435684d511ba003c65a889096d318ac2f4831d0282143409f87590cfa1abc3568e3b196a237224fc23902721434035845d093e0dac3a9909e893f0c543ac86af04d1086631580ef120a08645b481ed1efa35dc18d831502720dac83e806b05921ab424f86e696d318ac48280ef050a0a240f083c91d2a23341a8836b06da43b400986ad08761b9c23b8da2843318ac4828505050a0a2474a831506a20dac1b68ba91c76394c46e40ef80b603bc10c85cd0bc62cac41b89af924e44d482048378c561b546f4421981de016c2e6821907e3079c493421981de016c2e6821907e217342f181ed05124212116cca714c10866077805b0b9a08b410c83f183c2249a10cc5e901de3e0c55c862b00b617342f18a1f0e0a23645f888e1163618a45268a91140a2a9c48281ed05121cdc74a851f0db21b5446b8a611bfe08645b483f0843324140f682891d2a235c41b821887e30e244a489c908c210ec24483cb07e2176c53989af0a9e308a116c62b0bd208b45518aab140207f465e8b1f1e2d3276853872320ad178e0f58926845b18ac116421983da0a144828219027e4132116d02306be08b2077c05b01de404c66e8cd7193a2f9446b8cc30bc5335e6618cd699bf32fc18b4cdd99fe09945d08439087e19440f0806b0d8604e45a491b699af2f942f188de993b404c0778c9d1987009c28591a6993b404c077805b0bd2319c4708b1b1ece1c6c55286850bb207cc5f285e3235623a421c843f04ca06fc0f0865100d61b0c5a4891e8bc705044e68513226a2d2421c843f00d6178c0074be588820e5c3278485234d2e8667f8265037e) (ReplayFast.packedGroup 6 0x17a40be8a6115721bf446d8b770e62055418d8281197b2bc4875415582fa2a9c0778a9d060a29841368ab90bd21bf446d8b770cc60b3c79181230282055477e864082ab0b3c2f486fd11ca1e4c47188a311c22c6c1368305131625244e486c707fe18dc5028fe504d632f40cf8155070602a41a88d3e997b30b45758cbd0f5621cc0bd849e84d71a442eb846f04d53c8e4a489c91e460cda7a4c9271e922f6e36a8736938f05f40778a9d154e271c7d3831f17b63df414482870672287c55c85e90dfe236c5de8abb0cc22abc7be8e3f00d214543b88eb905a602a40e88a050c6e3ee4289843f09561b9c33e86a5187a2d4468d81f3237e01da7dcc50f02823f8446b4bdb9572298455d831f0cc22abc71f8faf197e116467f8bdb11ad3ebe2f48a1f0dfe236c5bb8bbd160a0b4c52681d10c6e28127d3c17d1ac9271e077817d157640e439089c7146d2c360be8b0d1571271e7d38e3f138e3abc7d788d7087e2f6a4e3c13f138e3df412e831a938f04fc18b831b0316099446b80a70a26059c4e34faf9d5e2d4446b82631d293e9e2828f4904ba1a8c3528b51027e0c6a7a4c25d1c7e37dc74a88d696eb170c5ba82d2854f0a9c18b48e784aa0c5216dc01311cd073e3528d8482fb0b6c81e817d0bd203bc0e7863705b6147c37e907911b62ddc7a48723160a29627a4c723148930be1d08b5e85b705f416d8c2f1f4e4622617c1cf05b63d240be42db82fa073c07782db185e11ac7d3c92719bb142c81a4c2f8c6e17a4493851f0a161bf446d8b77206a30ba16dc17d039e03bc66e85e90c6e147c39382db144232ac51142db8c6e147c16d4f8d9846231a7a4c92723120b1c71f833f1e91337666e846a9eff0c841c04c2f8e4e1d065108b051445023604680890b390b6e71f8927067e0b1c12e8ea905b63a54475417da0261d040be4c01964a176a3a0d06f0bd230043a081cf0c6e17a438d8aa50dfa238446c8b1b17e2035463890771efe30bc47491b7027e3aba7bfcf8d0e361d042f486fd039e3dfc47188a306a21d0c33e8a8f0c6e03bc7be8595058e122c85f4f8d8a2a3dfa043c08d010e26941ea840e9eff05f407781cf0c6e17a438d8335866a2a6a7aac2050bb11d063a0817c9e93097474a8ea911bd1d063a090129e3f0ce489e4efd83ca401a757c41b1d5e0042768c167224a08c41714eb380323ee2757c6a504c11d063a0906e98e3110463883969d53076412d828a9d2301142084e5d8e4228b272cc72114411d06077874119ad371e21c8cfe8fcb10e40b3806a8e83073c31b87410a2a40ec7be825d1b8e15047be827d058e09740348e3f0fca05044e68e950a260a2421f87710956209c68d80c5042645ea68dc9cd1a36003a6f9cdf31ba138fe220841b0b5a083a71dcf5500d537ce21c86549ba33d240354741839e18dc2f487409b8f07646fb81bf0cfa07cc61e4d4d8b5a00423a0c71b066b292c6558a5e85b70a2c74a81c103b22d94463427d86720b1c12e81e5051509ae743859515d6118c439849e839f03bc0e78aa304d6371c555426b8e82147c0e79189039e1d0407786410a4609f450d833507fe1b1c28c8a8d14022a6452e8aa31382250416d826b03fa1e2c17683a90d2a20a44178bbd11461de463f427d927e1cdc49386d504ba37dc571827c866b1464805805b066a4624493833f04ba3a5446f8d391bee0c6c09f85ae9a77315c66788de985f05044e68b9f063a15ec131800e95ab1a541ee85d68e83073c0be473d8836004a24fcacf093a0d660cc859884fb3a5446f41cf839e147c077827d19ad0cd62208ad484fb073c28f903b066a073c28a805b04fa03bc32086c70c8a1c6c71c8945138a280c1ac8a1d198230ba1acc5b7194a279a13ed03b0e361cec3c58a0283f702240458384839f0cd432280ef0d8e17a40e789b5126a27ec5498a5720761cc429186fd11b62ddc5de87271b1a28b439e8a1503a22e4413e849e839f073c07783350c820ffc36385e906b207ec49889b114aa146454286fd11c6228c4708b1b11b62ddc5af8595089e1d041154911925628aa0fdc5230bd214640fd89f113ee1bf446d8b770e4e36344f6873d122227aa661c00f1c75244637e88e31146236c5de899112221cc432286c71d0e322629e8dce83f7146429187310c8a1b1c2f4872703f626844908a230e7a282c8ea8c2f98c6236c4548bbd05a61de4720832d08a6373a39ec93f1eb2249c36a825d0e7a194a0fdce390d8e1bf447188a322c207ea3a0c69506d3118c2eb422b924e12dc2cb859504da32220fdc6fd11c22c6c0fd8db911b62ddc6c688a917a2238c45187310c8a0da4743835f04551cf6287831a86832ea46ad834086b303bc66b835919851b6636c842086b30d640e780ef066a19042f48c6311c6228c8b0874118c6238458d81fb1b72236c4548bd111c6228c5bb864507fe1b1c38d8e3906d23a1c6c6822b06c61cf42eb859508c634ea115c8d916de1c9c47287930e8608ac34a8cbc86b303bc2f486ff11c2200419a8dd106b12fde65f8ba9862e0c5409c8dca86b30d643a0c71b14bd0d662f486ff11c22c6c6dc88db11522f4428b86450d8e1c6c1b48a1d1be6394a0e7c0ef066a19046a681cf06b2435c493825d067e106c29c8fd506350d661ac87410e4e27b23a0c92704ba0cfc74a841b0a720c6c09f8e3a86b3)))) (q (q (ReplayFast.packedGroup 6 0x92c2f486fd11b22fc41898fb11eea0cd42a0903c866b1a8437a863709fa1d645a48efd02ce4432189c5e91faa18dc01586a11d5e1bf446d88c10ad2145c3ac8f630ca22d2422083131a261ea46fb8faf014e02a419a8b77096e3782757c8c11faa18dc01585e90eba1d9437e88d917e23dd47fe8eaf0a8215e47d8903da06240ce6118aa4a063308c72e4eaf8d421bd43278fb1088210e4287853f02ce058c81880d9014e06447578faea06340946798aa4a04b33cc72e4ffd8e9200aa460c02b11823fd67fa89269183092c01586a10d8e17a47fe86fd11b6409462b87590afa15fc2d688c0a04b0dac1b68eaf2096106c87e91ae9ffb17a43b286fd11b61d243508c570d8e17a46bb831504c63ff42be857f1183004c00788c09ffb1a8462b86c70bd238fc4e688c191d221b446088eb005e20ec5bf4fd59faa249c1258ffd2043168439090b91fff263c5034ffd9faa249c1258fd5005614146bb86a10836193c119845917513f560158fd51feb1a84328828310893f5601586411faa0f227dec0131f793f5635087650952450a7dcd04b0055092e1258fb91faa01947be4fd580563f547f0c069235d3f56035827d0d423d2473781e51bee193c173844101923eba7dcc24b1efa00ac12586a11cde3ee27dec00f1f5d3ee632882811f093e360078fb71f1a23727d8d17114e13ebe7fa88e89f4f2c6c56c8bf11e830e847a0424b8056092c7a4c75d1ead37461b6907d0026003c475424b9ba200ac1258f490c813dd672c8a4a9e933bf4768c1691da103b6076803a9e471404210424b8c6e374401583c90d423bf40b381690ca2092c1734efd879246ba6e8c02b0d42146432885051ba20974746cde114bd0c4e099831306dd37462828283050232a41734329865230b24e3c71115c9262634486cb1d1a2b3a0aac25d16d603be57188d68057271c4c480ef00562ae40aa87751ba13776059879c9ba3377454e8ab5154e3d5c50f8ac311b62ef45bb898b13922cac6ff8a371bde30c43ce84b49a5f05bc0d149c781de00ac0aa89c70a321dd43938b2b145531b63918a5888f72f14257847b0c9d2dae12e8e94961b0f6c59249c782aa271c5b58f752311271e4e38155005617a428f89270a3209b45b5833f109e1bfc46d88e111b22ddc5de8d1716362dbc8b58ffd16192dae015908502a92c36751872712b628b45148a230bb20d7c69e8cc5040a2c32160c0510582194432a84810d852c365e98b6a938f055401588af131314640aa48af8eea3d5a3c8c3511b6d159625784208a230794035415581de00ac0aa906884d73cec1ed8ad305e1055601580ef1ff618ec0aa826b19ae14447d88aa08a231c6c5598ac311c2236458d8b6f15b223cc1e583c70a8240ac39f84db06d31e4426b426b81de00ac31d8ffb02aa07dc66b85e91a5e1c6c55986fd151e236c47088d916ee2c6c5b788f3179209ac81583c684d72acc342866b138a261c4a283ff098e0d7c3a18bd30aa612dc5af83a107be216442f88570f120804626866d016230b20aac515005603bc0fb80ef19ae055401580ef0c7617a46978ffb0a0a09b41358c6d0dfa2d7c46d88e111b200941d483a116ee345c58d8b6f096e36e456a8f670e361a147518bc9143a204c58380bb185a2b9410087aa84d73fec37e88e111b22c6c5b78ad91ece23cc1e58ac5078e036439f82ee83ef2a847d88a9282ab055483741cf93a21c844f3415581de335c07785e900563fec31e86fd11b62ddc0aa8d2e82fb04e480341558a2e141425b8cbf03ca460a015c1cf0a3e05f41358637149a08540e781f70a8203bc54e8aa71572262c4a489c90bd229841d3851915222d9437e88e111c6219c4518e871b8209ec61687a30f36055450f81cb043602cc05c802a82ab03bc0be8a9d04d618dc5268ab914c217a40fb81cf0a322a4437e86c70e62150447188a31b822d9413d894913923a1c3d388c30cf219140aa909084d7073c28f836904d6073a1b4c17d01de2ae432085e90dfe29841ff8155138e287a0aac1cf03ee0cf4493850b206a05520e7c17d157625f42f4817d01de2a740fb8541039e18dc526836915721bf455d8aa70ee223645f88511184629ca288c661155e15dc2bd8b51058a1a9413186e71c9e194a1b4c17d039e18dc52681f70a822ae455385e90aca22ba0e7c17d1aca03bc32083ff02fa2aec0fb8a9d154e2ae436385e9161a41c444f88e1163619d40e78a910a8225244e486731d0e16545758873093a119c1b441cf95722a7483888db157614542b3856b16a21b1c2f48a611312145c2888cbf039d144655c898b129227245bf8a1e839f145c131831b1ba214440e749c7953a28140e88aa711b622a42e183a111c22c6c4c58949139207144c2449f83de06ec6f941f782fa03bc54e89c703ee3bf455c851f0a4624fc24f4efd938e3dd40fbc9c703ee09ae0be80ef0a3e09aa2dacc2d15d61eac439819904ed127e5308a37143e0c847d7426b8bd22ae45308a37153a2a9c1358cab149909ae2f486fd11b22b6431b916f140907de4e3817d1e9205560be8aaf01de2a745538ab9131625244e486c70bd2147c29189270a4a1464530826d15221bf446d88e111c62ef44008b1b1146198c0aa8a1f1bfe13645268637140a40cc0e88fe5074209ac16c8c2d15d616d442b8ae510e6127c2a781f682ab) (q (ReplayFast.packedGroup 6 0xc1c67b42198a2a1ddc09bc02b049604dc6a68d131f1a20742d682189f1b00ac1258d4d1a2604dc7c682191a261a847d74f8d849600ac7c68d4c9f5f2bcc71f8651095a099426c4f8d9a26106c10c4d4d826e28cc1258629149218ac5008aa31a9a00aa7b1d16f1545353637a8a6f07aa351e8b78b1f1ea104de125802b0bd204dc6898d470a8215f42bf85790dfa23645f882190c5216b46a680131f19351e2f4802b049618ac314813704321a845798e3f0ca2106c13286f509b23edc00791c711b913661b689cd00ed04de1258629005617a409b857d0afe15e42b484d90eba21144938523050e12ac37e86e711c22c6c7d744d9805604dc12586290af2150431585e909b21bf446c8bf11eea40c47d844d9954a280c525918714e104de12580d5005604dc42289270512173209bc02b09b204dc3ac86a1211904de09b908c906f07ac7be41378496035401585cd0daa1bd4314862b0bd219443278837110a0a040dd8441235e01e409b80c7014e168437e80d911b22fc47ba90251f61136612580d5005613648464d3b82f21582460c4590a2521ce18782ec89b31a84199cb490ca222142e6424b80560ccc689824b00560ccc26c881d0b5a410a3a0c81d0db70dac8f444d9849600ac1998ab715321b6c4e684d90daa34ec6a346db8056092c199836b06da12b455b8a990836351a320cff522250cce125833300563fd488a44d98eb21a846a343338496440a092c7f30249092e7b184d91eae092c7fe824b1ec613647ab83330bd21b6c32083ff0dfa238458d8661128a261c4e28aa514be280c83590f68db7092c7b184d91eae0ccc2f486372095021e4da8087133914ee0738aec849714ec31b83ff066617a437e824b210914ee19985e91ec61364125853b0db63d5c7fe46db8bd2092c7b183330a7613647ab904a86671454199802b0a3e1d0426c86f510e618dc7fe85e90dfa238c5dc80d50b6e0c0c82b86610db521ce2f486410dfa238c5dc8ffd1efa147433081e51e3e43ac17a86db81524102199c02b0a3e136437a874104961b1c2f48a95137225ec49c8a8914d62ab437e88e31772035436d83ff0c6e16dc4fe88c113c2153c2a581a10cea23943c988e3114621342ce849d10e221cc3d58aeb056a0cca36dca6b0c823df428e81e51e3e43ac17a80a90db52d060088013112513665a0874104961b1c2f484d90c6e1c1446d8fe11faa41327f0cd1300551366015874109b2344e493833f108914ee54a8a59148a0e9c29d44d98bd22d0437e88db04961b1c26c4b418bd22d0431b851f049641425a0c51500561bd428f824b0bd21bf4689854116821c748e94d138bd200ac7b1851f0dea092c7f086fd11ca1e4c46c8ad911c22c6c54a8a9f155a2a245228a6b17c619f433a875906a240f42a58d129f733ee452050558d22300281ec8d917e242927b1c02b0eba092c2f48f6307fe18dc82a903d18ce1bd48428ffd0056238458d863707fe1d742f48661128a261c4e28aa514e2280c0fe85db07b60712842c8e116362a5454f89b912f624e452c89fd0a7641ae1d081fd038a176a81ec63700b61d943ae8c670b6e238c1818bb90dea40f482bc94705ca077c7be50559ec618dc015875d049617a4828d0511fab1c144708b1b1ffa19845528fd5140541465568a1720430cbc8dc4fe19ffa408437f4f6380561d7412585e91fc2319c46d8b771ec63ff4825c66114be292c1d390f689b3412c26c904d955a285c4dc897b12722dfc52c504b926226c44b98a9b14aa2dfc50944d98cc2297c26c8a4a9fc3190401587650eba1d041258f7d0a3a09b477e8c6711c62ee47f081e51e3e43ac17a903d815240f48208661208b2a14533834913b941065478a710692279a81ec6db14d53f86472879311b22fc456c88e116361d943ae85e91fc23ff4810c661154a292c5388fff91c22c6c3238be29fc32a7c5358a451fc20f542ed82eb19e53ff638e8a9a9fc32a7c5358b551a253bf637a802a9a272a5454f8aad142e26e44bd893915123f2c33982ed040a31023a0c7410c6e00ac6898efd0bd21bf44708b1b0496249c5f38845063e46e43958a2d13da3f563238cb49f732a4c6118a669f5f19f435788dd0022003c0098fb717c6231a3a0cefd0a3e17a437e88db16ee092c3a04fa994ae293c5f18a388e831d043958f63952a29645828a448e831d045154efd84964232689c24b00561d7484648c1951232944f048a5a2de27e236dca8913c20d260d0821c866b0044452431398ae01e2125cd1300560d2446086a10626092c28f86510a2a3df413f86e71dfa0cd21a4c5e91a263d8c125802b0dfa238458d88db177a19043ae86db0626016c3508f7d0a3a37dc1a48fb91f522a9451a8a1d064230c463882d503823ebc0998fd49f5317a4015824b00b60c4c3ae8d131ec6190428e86a11efa37dc1a48fb90dfa236c4708b1b177a1b6c72e87211f52281c63881c1065e3ebc09982d51fab02a4053821301d645ea7dcc41b1f793ea63908ffe86930c4c7be85e91a26092c01586fd11b62ef43ae83491f5207047dc8a35186228727dcc7210e66377c5034fa984ae3ea27b1c02b0eba092c6898efd8c6e4082757c6a11c633d1c7be4d1386263ee47be4335866a15f425548c180ce3f8219ac6a10eb23d8c20d8e30862700ac7fa802b1d5e1bd44608fd50c6e) (ReplayFast.packedGroup 6 0xc8454c866b0cda19144e08983128217a4283851f14ba0d4c6338c2718b2170415b801d09690e5605f8a99026e2ac41ca8e609a9b02ec6ee4c6781ca02cc7754c5986a6381c61380bb0f3a30b462c880704e10e564a689271bee09b405f802b0a3e29745518a99146604dc55889c1130625042f485070c9e1944220824911be1bd404b839514de0d4c50d83211c0e02ec62c879d184d31661908353096a21e43358ad9106630b462d8ead06150e56015851f0a3218ec1ca863c984f0b4c61388211f4e206a4a6c0bf153204dc7fc48ed9862285a408c72b13f91fce5148a23140e2d844e847d989021112388caa122de27fa29dca9f22de27f2147ca6b16262782125ca8903422782093ca2d146228845178eff144902fe093853b01aa249c7d68137024e02fc29d80d5049617a438287110b9a0704147415782ae06aa3b0ca690cfe29b2397ca29144a0d244e8453b826e049c28f80bf005617a437a8761212e1cac37e88d917e22b644708b1b004a2a5454f89b912f6296453583a11ebd10ee52b8963134233dc52744138e56285a0a1c07f002e10ec0a18512817f049c09b80bf0c7a03542e681c10bc617a438288e1100209cc147c8d915b2236c5de8c31233d09ce5168a3113da0af44a640bf824e02fc125c0d503ab23d449340bf824e1464015828f024e02fc0dac7451ead0496248846f0b2902fe09389270a3e00ac14786b90d6e19f409b82150c8a1cc439c85e90a0e075437a87370dfa0c7c14188db15c61cbc37e88db177a45ac46c8bf111c22c6c5bb826d0c8a141c125816b017e284c50a899512ae282c50685d916aa34f409240bf8dfa236c5de88e1163630c413983531d721bf4472879311b22fc456c88e11636236c41a8bbd16ee0e0c05f81b484971bf446c8bf115b2238458d88db16ee35d412540bf829e02fa139c00d0396176454941d5851e1d140154125840a388205fc6fd11b62ef48b588e50f2623645f88ad911c22c6c5bb8d4d03f60e0413980bf1426285450c8957141628340ea82b71b1a2d5409240bf8dfa23943c9827303f63ae404d812d0fb21f6c3df87f30f0e075c05f897714ae3774209428f98ce00ac093851f026e18ec14783958dea3d5c01589270a46149439a81e500b637dc29d807f095e0e54485807705ce0b84061823b1e4514ee0f291491ae6003c803428f91b600ac093851f0c8a1cc439c85e90a0e1cbc37a88110c9e10fc220853a836b0c847bf81b5051e0c2a29dc8db177a45ac46c8bf115b2238458d8b770a0e249c39a91491bee092c0b58077012e0d4c29d424b801e23744cb8fb7112621b401788eb049623b2408c927101739bc39b453b91b62ef48b588e50f2623645f88ad911c22c6c5bb8d4d038214ec5098c59141514ee472879303f609b446d883516ee3dfc19082b307063ae4145814f04920c2c09687d90fb61efc3c380bf1526363452b40bf91b22b644708b1b11b62ddc6dc80bf073e1e0c10182ec817f294c42680be836b45ac0fd8d4d04e606d45098a1512ae282c5068d8d16aa3c9429d82ee836b09cc0fd8f7f06420e0c75c830b029e06d4127880d1016201c3d387f3102237c2125cb55049535360fd8c31142628544ab8a0b141a3d045b3472f977a2ddc51589191332288c503872f1b1a14f46f6878697471214240839700f5049e093908c85231f8c0d1412797461684093867d026e2e8c8c641278522049c06a85cd0ca20a042824ba38522049c06a88f50a090c1e02e8a028523423409382910c620c1c33e85e91a9a2a945018705174623826a6c127060e0a44318867d026e46324a6cf0313d90a4609380d5026e190c62485e9060e3bf44a680d500561adc35c81370c8617a433e8721052205ac7b04c499efa23d60f385cc85231c84769891912b628b4518899914421bf424c88e11a2e2c6c36985d70bb20a4447a8c48929b292c5528a7107aa2a3c4e2894514be1bf464688e111b2039c072886716362fc48ca90330736152c4a64711a31628b4518867f145d0c1e846812701aa00ac09b877706661d6210ccf7d0b9a0a043284127826e00ac39c85e90a0e086409385910a2a35344a28987138a2a94183867d0dea1bf453888e111b22c6c5f88b550bb2175c76883db040a2c9484684cd0d7226fc0b58560860f2a6c52f8a35138a261c4a285070dea1d6437e8a7106a2238446c88e316362b645f88b550e56379c7ae82ed05de0e84388820501ce387a093c1370c7a00ac2f48d4d156625144c389c5154a2a6c51a8a8f1faa297c37e88e111b2239458d8bf1060e19f433585d90bae34f410286f514e20f741ed8b25099a153c0938ace860f28d437a830721193f566a68a35005617a47ea867d0dfa2a944e28987128a17a447088d916362b642eb86f514e23f861ee83db1eb93f566a68a35043204dc31d802b0bd21bd43ac8a7106a21bf446c8ad901aa2c4c4f384f10b6e131450e80a906423ae27d7c6b71ae53e361ee8b0c9da31adc35e42198bd21bf46a68aa5153600ac10c8a5f146a27144c389450bd2238446c8b1b15b22fc437a8a7116aa30bc7ae434d8ca20a0c1a64d4d826e336256dc1810316047a48dc0d915b5049e336812684970e8412543078bd21bf44708b1b14be29c446c8bf116aa2b6446d8b77138a261c4a283c91fce43dc03583a11da22874125c91b1722))) (q (q (ReplayFast.packedGroup 6 0x236c4718b77177a228c74389991232191439880ef1b7e28aa34bc3610d2e1d0a209c07508d602147fa86c7003a433c88c8e270c8a1cc438088db16ee2ef46188b591bde07042e48727139203bc54e408588d601d400e8413123226645168a331446256c5128a2f140e1c0446d88e111b22ddc5de8b1b15b22fc43918a370eba37b47a7891114561cdc49384b505120212488c5ed1b1a14f45aa8c2d0f561a4e3498f54882711ac3ab84130ff61c0446d8bbd186237b40e0801d0e02236c5de8b5916ee1cc4363872b137203bc54a884f95f6173a3fdc07522251d5e3958a5888d71b1c03a875708d642323abc9991466288c51a895b140e329c38088db08f719dc4c7446b80ea40c470586450d8e007487d87010e42236c4a289c516ee2ef46188ded038203bc2e48a9a81df363464440759dfa1464378875721461bb4077847b003a33ac42790d708d6325403a447ba1461d5c3768efd08f63d5c4cd82f9124e1cd417182e101860a040ef8ae30ca201e4897447b81de1bb477e90a30eae007448885c70b920ef40e0847b193e0b0427d884f120a194432a867d090211b42138041125628a451289ed0a9a0af46628b6f204a17dc3fd8224993f1c9c5118a29144a2744503854d1805244607786ed1dfa428c3ab801d13360b046b28910933703bc3768727213d03be37687571dfa00744cd8e211112007477e90a3133638847ab86ed07fe327c17c89270e6a0b8c17080c30502077c0774e218bc6172264fc6ed13d21d5c55a8a9114c229cc613ca9d034227244a48a371dca31740708829105e20ac5bb8bb9108236340838f2507063e7c747499b8dda3bf48518757003a430480a82c120a21bb43ab8ab5003a3bf485190c1202a0b045268aa70bea309a160c2c107e30fc42e442c185f613ec0258d4b0a46249c39a82c11d5211ec64f84290696195248bca73154e262c4e48aaf15222ad4526867f0bea0f544cf8499122e388445b854b0a9e234408282bd056e266a02fc3cb00bd42fe50889cf01c2387285bca4f18ba2752857c9df13ba17ac58685d8a02b29845bd8a36911329844448ab496f727a45bd8a1e91132a745398aa7152222245264621953a17ac3104e61a02a29823abc6ed1dfa00743b390a3213204363b38737124e0a0c571851921521bc41438d7107fa1b8c35282890eae39846a584fb04221c64212810b021a19540df850f014e00e2730c7670e6e3c8c28c86f1063e427c71387271cc142a629189270e6e0a1c853c6eb1ae212aa851c6ed2121427e5148a25146e3dbc4e8509b907a2c4a84cc523125935066a08a4ea12f17f45015087a10e17f42fa89fea10f291c2fb89eea10b45bc4fb507b83c617224e1c0b91385359e27d8d66a0af13e482b506f8bee32d2835c4f905f21c626d7cdaf05a539ae2e385c921a639aa4bec6ed12f9415e17d8718a09b41342894ebf8eda12a475f850496f70c845bd50518b8e172486981e703ba3d6a826d0d30b8d39363448ace99d717242e390d31813451436bc8850ca908d6726883d18b906a63b684f50e3208d40d443918796122c20f42358eda12a4604811319d6109c1c886d683531db425485bb02c606a403f82350dd5412e0f988a90486070459e4e8f808e0c8c7475041851201aa81ec4750dc1034e051815901a540ce4d984ca9c171c8450e4d11957634447054bd597aa279a818c72114bd3f56516872115493ea63908e169f4f2a443918a8898b314fc22e86ea8c7f17f44fc401d98b2147c00e86ed0c7d3d4e00b87d90a2537c63ad8f568c7f316428c8c59003a18fc37880718c4e18bc31685e900e21c1c7ab463f98b2146400e86f10c7d359649589ed204a468c427463f803a17a431f86390c6a3594613cfd5109d18fe6f8801d184e18cc7a9863f20493d4e7d38aa0984f309c6b240758d0a3d4c8188fa9074e126403a90caa06328fc6d88a649f531c9c5104f539472293c5298f531f5140964958a2c9f4f00746138633109d309e62c85191be22444860892b144a288c5108c27145137c662c801d0bd23e9c31c8df11f7635927d3cfa71ac93fe63938aa69f773eec7ab87691fab42dc7ea8a73149a2984548888987aa12644444fd58d0a1c9c5128a21239628a27ddcf2314623c8c7a04fa7803a31647918f570ed2213c31fc63f146e28ac8d189ec8c7f18fc5ffca851522468c4fb463f8c7e2ffc7afc72714092ffe85a85e90cda19ac0fe916f12020d4c414882d105e20ac19288a91636228c4208bff179236e44c28cb503f62bac23889889e831c9c55a4f238ece3d5a77ec6ed21993bae0078892909f213c55a4ed195661a1455d4ead952e1a1454e4c9f91de095c0288c9e9cdf01fc8724e6194c22dec4f44565807e01ec2b24e558d0219fc5574e2f8022428a710ce2f0bad387e07a80a69be31bc400e4db1874e36c45f14de7a34a2aea5a0c00f1681359686b8aa698b300743768c591ac935d63908a36929f033417c84f3129d316600e86ed20dd309e2a68afe929b395454f4395953e3eec55241d5a3c62a3a05fc499154619fc4e0894114de2f8c1ea88bb116e21a445188d1081e19748bb8fdd0b39007600e80d5017e28cc09b8ab115460e542e685e314360c840ea890114010e5605f9102803b02fc09b907b129a0e5401581b5129a02fc551813715623bf45378a331436) (ReplayFast.packedGroup 6 0x2fd45838f4f05da132c1028640984f1bb438d86c7154e2a745308a91192e27a419789c9131625245398e071bba309c44f8c9f0cea314c3398c2d0a961eac102835b05da20a45de86778cee0b4a629c0a915fe29342ca859708a2064c63f8d6708ce118c50285f119f5309e5308e071392262c672881f201e2de66a682d292fb01f409f851308b235dc1e4853f0636059c68d8901088a006413449018882099403b48f794be0c2638d8a6080eb0c2403a856921d916263178b928613146486b8074810b2ddc6df407180e228cc04290ce853b07a4130d07b0541021603880851436098455b829d01ab388406a8b388543091c12182a104250a760388085143629745198261156e3d245468a6f15322af43958aab1eb20a742a5854f156228cc5518983138225041848a011ec62404414882d064a0c8c5bb8b1b1b1a32d45758e4c861328cc1a98ab11546260c4e089410b120bd44f281a118ba03841848829105a20bc41580ad016e2ddc58d880f10823634267838507b60aec7054589924e1cd489e430983423174629821c853b01c454c8a6f010a286c5198261156e3d245588a8d157a0a741848a0088d7142c8ab8926861328cc52e8cad13ca0bd42c48aa2853b0d4c551898313820af47b1890108d607f441683090d120a722c4cab1130627044a088f7015212dc43c8b7716862fc444e84cd09962d547438c9f0b2a03941ed84970b1123de7ab873505c5188607380e50b1319b4705426180e24422086c46318fd01c60428071145a3fe45168a150e4237c45524071810a01c45038a251452266448c80750a82043451886ed146e1a141af874311f62fd445b8e1d18e643d426589d107ba0f6c0c18b2513da17dc2ec410d9e4625f451a40718dda3e6c04286ed1c4e23dc08680711c410436086808500ea09843768589216a3d047af894b0c4215c43c5410d810a09843768e2711ee2de40868e1a96f30bdc03a858900e207a483d8213047e2424170410d810a01d408682610dda389c47b8f4116f23eec2fa872714992de61ff81830e4e309c4f448f78dda3ea246fcb2515d111ae2fb82bd22de20b4417882b10022c6c407884116aa23dc61f8d2884c31bb47d48f231c4d04360428a0b22321c846f88a5e810b043404282610ad24342130c10d14de28cc55189c1128202142a090cf064215f42bf881d051a11ac3958aab0d7209848a48eb311be025c1a990e510360b4c0e085c916f21732872cad917e23d3c17684cb0c83080c4d9446b821a29745468a33010a141c8678721156e19042a08b3f0e5611aa086c085021a15a487290ed946e14648c050e5821a146487242fd85fa1c62872c085021a435e2b48fa8a1ab02d438c5051858a4142865c68513c5428e2e488850ca13aa63388d82821b043451686ed1ff1344661289e88907003c0098d10821b02142a0810d0906289451886ed146e1a144cc891906be331447d882b17ea3d3c17682ef09960814101915a9c2f039c5bdc7ed159d245e8cd893a8907021408690a312fa150416786ed1c2e24ac5bd81831f362dec07c872715222ad4526891716162a740388cea830713ec0258639090616340c681831a852dee167872716f5231e00780130022231a688c01111d50436042897d0a8234445128a351446427c51586ed021a2bfc510410da13e18cc0864d11a14625f416786ed125618d46888e170ece352c7544d11859e344484f892b0c6a043608690909a23344454750a9858e1b8a851c6ed2231427e3b386272131414631a86e2810b021428c90509ad713dc2548d6a9e3b30b478e8ae4a13b1d9435087590dc2193c19984a921a5414603a9102a06336343368e6915d5021603a8a33059e02120e2c5f1038931fe0108c7ea04b17e45f150158096442a77ec0151df9007e044801e9a5718a46954ff38bde2f8a7eec5f7213915c636385709267147c4994f818ed63d2e5f3852e9e130bbc07380e51fe535960448d6498ff366c63f4db18c0236c247bcc2311ed10ee490843a9a37050468d45658072159277ecf81029132c60f48cb09d5314648544e558026444200fc01f1fb934fe0348d3e892b180424a4db3926636ca189c6b9062515c62e88e548adf15bc2b84e8f81023d2a487c393121d382e5758c2d159e380e1008ae4966f114c1d649c78da6164c1c241c99c061ebc0e4878086af0d5c0cc8f088ff72b0c46d8bbd1862070447287931bea238458d85f306423ae405d80b312ce269449287b90ff6172453347fb8be614f40e5866b1c0230b43438b3715c9022e044808b070d02160428075003a29745468a1b06421fec4e38ddd8176381a6b2c1990b2640ca64fc54f191306642cb42018d1208042ec49c78c8a0c8452e850708d6266e2e480910b8d11ae558832114ba29bc55189c11306250455e8a9908d602cc16a88211036208c5de8b1b17e22e0c41f8b551bea19b43dc8e0288d70c8423588211036208c5de8b1b17e22e0c41f8b551b1a37d43368c2d0f561ee6344800b0bb111ae19082d505a6074c0e58ddd0cd60c846168aeb10d62b941ed846b108237d421888bb0bb6175c00587b78d0e2b3a218c80f0f6e132c2a5843088d70f6c5fa88b70f722d5421844138166363429e81cb1bba015c616886f138d021603a801d0d8e11ac0428ff5082628cc5118a29144a281c51b87010a9a)) (q (ReplayFast.packedGroup 6 0xbec02584fb1a863b1c21381ad077a01fc25747cf8bd233943e78a4d09f62bec23bc04b1d8e10a423b8c17095d041e1bd86cf0bea17dc3768bf51d361f3c4e4810713d11f3e5fa882b0a9a3c5c2e984ca8f331bec3a58070839b1e5c6168031039a0892367c8b717c6023c04a88b71a7a2fd474d8ce5173a16f425a8b07081a13b2320c54d1e1d041e0d08bf510561f3c0708c73099e1ad4083854f0ba6011c17991c30f2d13b65728851166d13767da81068823196c54483131f5e353416d440d87b6175a1bdc0950dda2fd44158ce5011e2e74208840d17ea20ac1bd441199ca1cc425a83991d823d9a206d09f137a2ad48148f0e86f7271455d902b1e1d0c2631785c6812b023c37d807114ae02541bd88fb081a294c04a8cfd06110dee047809506f61bec0388a57081b1a14184c30914c10dee37d8071011e02541bd840d14a6298467e88fd11461b3c3d8440d811e1bec038837b14c222dc4158a571342248456a8e4d0bad0dee04a83099be2297c32d8a5906263ebc64b8d670905025652d909f14be1bb4184408f8c82386c047899512ae245450a8a0d1422284c50c8a1f0bd638942a68cfb012a227c7438c52812b0f6c1ee8915132a0252047c6411c36023c54e8a9320123ab41bd88fb19890dee53389b112623d045494243833a165a04acbf5116e35dc70e408f9d66190470d808f124a26944b38a6914ca29cc53685eb0d0a025424c866b0486227c46886d305b2154c2a884ed0b150b6647d88d1113e0dec2cd4243874e339425a40958c82023c70d8eb3012a299412188fb05b2234444f884114da10340cf84dc881b299453985510aa629b453485eb0d0a19ac4b389a5124a162c36985930cda360c1b0838485b329b45348d2d14e5090e5368a690bd6269449287ff103e19b412189f303a20af4335822505b22bac3cc8cb70061090e5348a7314da22dc5e481f3147618e4206804b05f6090c1228285124d10366e889d6811f3acc3208e1b012a1034047893512ee2a1c553854d167e10444fd860310c2204c1d381d10fed21864fd8aa70a9a2cfc4da8977126a2184409c89f1606204c346868b0cda1b2c1ac89a2902723ec4688603057a153440987430da60d843368d8290c3180c15e81d10ffe207c3358d21044a02e40188f790f3110465438aa70a9a2cfc4bb8935042a218424c86010822227c46888fb1606166c0cc837b0d1a1a2c33689a286f71d0c1bd86d288230e9c4558ce510ca2fd461b84b908223a2405980450f2e2b940e58b3c90c32a1c553854d14861c8c54f82c11d0a277a047c6fb00e21d2c20685eb1d66386c04a86fb00e236fc4308907011e15343428b3f115a227c8b08c52811f023c1ff8862920f2e745be8bd0915b17ac45587ff17a222b47028990915b20ac2f5854d0d0a3bac67d48638bd636fc39883050a0e25244e48a05057a218c420889f11a2324c32288ad0a96153c4838689159e19ac33686cb121b13b45754907857a17ac3698593070e0e1418f83511a72055449348ad967e19ac3368f2c90c707442f58ce50ffe207c6909031044a02e448348619d6610342f58dbf1c3622b4486889f011e15343428b3f1616458448e8c52811f17ac6df89491392293458588d30a96153c431886116ee2d0c818905f011e3fca486c5eb115621945fa88b717a2021c5aa88d3149a38744798b0d1791234e1ea8ca0915b3acc20685eb1b7e190470d80950df60ffc4698841113e324c1608eb10a9a1a1459f916118a622b464a890c9d6308544a489c913d20684335866d1d62137619684dc9d63068405c8aeb0f32011c7a281089d0b038464acb611d621332649c8d10bd636fc2b88ea31d0a15343918b3f1272314a469c5eb11562fd45e88c93058232542a68e1d0d0a2fd42f588b716aa175c7778d9b11a63a8a777c8b71ba242ba64acdd113d1324e2b88e850a9a324c32c89b899272fd426688b70bd6175c1ed85d916aa22ac5e88b24881b3acc70d80950c8210344ff8a8b20522cfc4de893d156a2a843988c931082227c3918f7704f2373c22887b0992717c40e889bd127a22ac41588b70b862b541d08e26881b190470d8eb3151640a459f8aa1137a24f455a82151e86227c3918aa91926407464a8a4709960e9c6e08887111622a45bb8867167a30dc206827b1ddd324e3208e1b20522a2c04a82c11926278a160c63905813d0e4de893d1e8320ac5fa8f0f89963bae1ee8e4c9d67190470d8a4f14ae294c52a8a6114b61a142a685eb1342248466288fb105622dc4798ad51c9b0f6c713c35f1e11386e04a86fb00e237c63ad8b2a8127068464f8d83016e024c25b4dd199ca30926dfc037006600d474c40958c823d0c32086ed1d0243a45388aa514be25144c389c51da22a6c5598abb205617ac59f8cfb18a60f741ed8bf5116e02546bbcb25179135361b68d66988b35346b38b4106270c4c0a08c449acf04fc8db8d289a9b0dac83e836d00263baa694c07d0afe1364656c441041d0c4e35c82630626110432b4c9786d63742629c5eb19f60f7444f88fb16061a5c4098f0e8c831bec03886410ece2caa320c6ed0c822874613c71b143d19063768c2714e22aec5478aa514be2a6c81589c5130e2514363835f15fe190444f88fb0b2a327c34b87430d2a1eac438849d1e4e21e456c90e500063c22320cce51056) (ReplayFast.packedGroup 6 0x10e47f485130cfa150447b8813896e21e45b78bf101ba1c6c8ac47f78836003a3ccc14100fe1f3c3e982df1d2a22c43cc47d38282029c59a8d1a8f9f030c07580a683071bec0388047004e16b47918f710882011c0138f230df601c439e807f041e15044588cbf1fce117c33e890b07960fec0c184cb17ea227c47d80dd1da6165c38d87cb834227a2013c6ed004d1b3e189801120fa359a16ec141197e0b7421c80a7166a144a24fcc4b03de0a2474a402787c61bec038802717421bec038804707c6009c0ed81df093d02561328015067a36dc7ce831b02720c9c89a849e804f1bec03880470d1e025401382e105ce0be4069831b062e097413183750d9e01fc03b86c3018e3fa2013ccbf08721b3c85081410a26009c8d340958df601c43e581ef18960a2404a47cb8df601c417b81e50d9e42846f98799004e16348d388b1087232fa3ccc141139a144c18684391c751b3e2208be5228a252c5d2468f867a3d5c34786c98e160b82347c67703de44d46ad467783ca249a1f1c6ed07c515c62088a8a89ab07ac2e4442d997e01ac09c823887c70f8c02383c320250f8e37d8071008e0f0c1f1862708363b042d685c903c607ac22f8bf7197e01ac81b8375116201dc0638d1a87c7011c37d80710b1211dc5fb835107c61d2c2168a5b13e2275484d8f9e885b10b45538f6f13bd10b626a854d085a326486544d5956a27a450280e103fa3e7c41e82f2885b15342168c9913c50f8e17c83e288ef10e48a291a7129610cc2898141235510b62a68cfd1932342c47c89d30c5a02121f1ccbf1a4a0b8c0f580cb00d50f0e2f1808f8b9a016c2e440478dda011c539808f06331c6c538408f808e29cc04786fb00e2427c4d78f92812b40d489a850f0631024e2fa83e2808f023c04a8047142a1bb437d8071154e024c81d867d213e1a04328825d124d024e5538a8720762a9c84f8aa10a9a2cfc4da8977126a33f41af88fb11fa23fc672881f10562fd445187931e9e0bb417784cb1606202407287a3012607fc3c08105871612d2049c93512ee360c2ca4047811e1bec0388047012604141e186ed152110462088a8e878719f43428dd70d1e2a2c544841b0b9216b4327865105b60a0409f89011fd225f4458818d238904163768104871f366c2ca846706f730cc34d42c182b62cda0e6c32f0d12210444f808b0d9a1b2c36486710cde0e042ca8aeb1b7e390a083c86709aa1eba082c0950df601c4047804701260414083871b143e2ad43138308820f1bec038808f008e024c33e8ed1157640ac31390b11abe3b0420d85ad0b922b3432889bf078624144be818317a9041636386890d0e1a147688a1f1292262c4e4832f020a339440f882b1cd212d41cc82d31e9e070456785cb0c5a18bc5268a051e9a3de2082c32f1392262c4a4889f193e2b3c338866f1bba2baa049d09f1be2041455a80930d0104166f8909f0ae2024e6f889ae808f011c3cc40919dba09a2023c6ed020e23ec048808f008e025408388fb11a2227c04983ff07aa07341608abb140a0cbc2fe81fd193e17746ee88b51a3e2ddc184854b1e9a189c08242c18e36425c8e541cd87fe427c16090870932472c36982bd1409024e04a810711f6023c04980dd19fa293431683088127011c08388fb012a023c1608cfd140a17dc47d8cfd140a0af44c58949149a234444f88410da607344f481a1043a334c04941cd91a20af43698841187e18b407c85c70732249c0e6826d0b2608741c3832d1b05073646882bd0da6125c75181fd167e12d443c887f16862b64400840d1a7a0bc470781cc808f1bb4023421d86b60adc1c24047808e041c47d809199fa287a023c08f020e23ec04a8047043a1bb40484309865e266a048c5f50c5e0b0406e832f0e362ad476080910b910b0684f8ab520523ddc3a1421d8dda011c08388fb012a0b041bd81a10172038410e8c950f962b645f886cf099d0b0604a808f0c5e041c47d8309110620943e9808f020e02541848883104a37b45ac887917e23a6c56c8f4f168621fc023862f113e210484f86770a96153452689c909f60b04557847707321b3c2ef84cf040a0bac5928acf10120e3c2168aea8d9f174c26482f08cef18bc6cd84cb099a0f2c1ee83db01b2389c3fb8a4c808f023c04a810711f6234402386ed0ced190624c86408cef19dc8bf88788cef39a48e589c913160f541ff8be3116a22ec45e8bbd10d2203c4188e9d18463d3c2a581050d8e427c06e832f0cee381a082c9c91316252455a858b0209011e04a808f0c5e041c47d80470dda1b3c43c888316862b645f88825081a33f45268f4f1bda1f3c3e9c0dd065e36ba3e7c9c912923a6c37d8071060a141c84f82c1156a2abc5748b55164a081456987a50b7e1f6c09746cf811e0254184c4b507320c22320c58b0da5037655d902b1989011e10a86ed06f602e40d0864110f2220c5a18bf10fa620942068e9b17ba2d8408480dd008e1e5c57285d9036632da320cc2506f733f44f4410797ea023c1bd86c70dda041c5088a1f0a9a387461184cb01b228241e5862d0d9e17dc32089ea8d9f1b1c45b91a117ea28442a68c23141218b426583cb1c3a0364320c7f7217d041e37d80710e960dec36785f7012a1bb45fa882b19ca2e740838a0513221902083c09506f61b3c2fa86c70dda023c3e781068fef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c7c180d30d1e127c08880d31f06060a154c317062a04e40a08c4b064d0a7e31f8a9283073c6c80940d3853e034c088849f1f060ab415482fd0592060c1ba89cd0a2e146c65f83e31821060e02d807f07f61b140c18517121632fc03b8b6b0a090b2624f811101a60a7c17e8f83055a0aa416484a709461ba41ba800f002600445a88bf721b91ba665f813f0636146c2828c4b04ba1f4419342c98eda0b2438b83750dd11c5e3b6807f0dd206042dd85170a36141427c87170fa230440ef91e08dd3169437342c98306145c65f8bf70dce38fc1ba82c916d601da17ec49f02223e0c069829f0f321c6c5308a4d153a287c3bf8a04855b159c2b58fee85530a7c088849f0eda0ab4154837500fe04fc17e86c510c6060c03b85170a0a32fc5b542fd8dc2129c65f8e1306350aa624f81110eda0ab4835829f1f06169437182a91ae2209a156c29f01a6044424f8f830eda1ba417e91bb055a0dd403f813f0a2614142d586e10dd61b14326828706350ab62d286e30cfa0aa46b882ac8dd30a7c088849f1f06034c3b684f90e321e6438d80b48b4b23dc16442ad99862d043c588dc855301fc43286c4853f044424f8f830eda18d482b8049053e159c2b58fef058a0aa417b8719048a169415686e88553044424f8f830eda18d482b829f0ace15ac7f78049120e3e0c3b682a8853f044414f849f1f06127c3b690510d1f1a9480942a9858a18d4828807d01020aa43bd831d062a2604120429f893e04443b68635053e0bdc38c85050b560b1c375429f893e04443b6863520ae3e0c14f88ad12010a7e088849f00fe0a7c36286350eda42a4282429f893e044414f8351027e1db431a90571f061414163825d0dd60c6c2d5831f0e321a3c05ac0b5143d1a3e38d85b394e2297c50e89c313cd0a7e09f876d0c6a415c7c181a5939a03cc0c881a51dc5034e24f81110eda189c2d985670ad61a3c44b8827117a24d414f813901a634fc03584a7180e306214fc317063a32fc14f8c18917b15ac313876d05fa169445e85af05470a8c37448978d1e127c2d9856b0ace150408886270eda41ac7358897117a24d62d7887a917b3e0c45e81390b92089c46648bd8a363b8a347c111093e3e0c2d9856b0ace1db4313905700921a3c48088bd120f16bc82848bd8222127c7c185b30eda189c82b80490d1e15ac2b38901058a306448381390eda4144154831c8b670444313849f0eda22f42d9808106ea14146b888f784fe0a1c18a48ad8a0a0b1c6b845b3893e044445e88f71f0624d42d985170a3614143e888ac904f3edc46388dd161e35bc66145b38b66189c7c1876d12020bf482681390b92089c48283150b56209a2d9c04f0c4e3e0c3b684f920d6413409c80a51a92172408c8227120a0c542d78375054616cc3744935893e189c3b6905700921a3c48082c51832146c483c2c50c4e01ac82881e70ef60902480c9bf1f6e120c5a88e29161d23de7608e3f182522f6313813f2099225e5a88013001e00447db88c711ba330c46a83d50bfa407a088c49f00ea127c28c85050222142c44b48699cf6278a088c49f10c2044435e85170a0a097489a8c0f0a1e1952088c49f10c204444349012915b07ac608486990d211dc24f89cd17522fdc4558f71236e04e41138e7e9157110443fd0350a0921a65a483748223127c430807f027e144c28b8505181e434c0c081110b8e44ea432c863027e27348db807690c701f403f8cac90c31da4595481f927225ec4dc8aec902724c44b989b115d91fde57190a08fa7421451442a7854e0c6a152c6eb0dc20a94164479994be2a6c52583a720591cf618f8b748e2321dc24e470b83e60704120445b884e109422d84ae8d931c44518468f8c5e0bdc14e46819442348c4f64677a10e2a844fd860f14850f0e1e18a8a89cf349c28940d782ca035a24fc6f1004d0f8e62583148787413c54742dd8a2604e429f40478d9e34a47db40278dda009c53980471f2502560f4902e808f009c53980470df601c418c8f2307861a3c1e18f230129009e3768026818f004485e4027808e031c7918027202507560ea8a84818f0f8c01386fb00e2011c06386bd067a139a063c02707c61af406386fb00e2011c19e80150a4a249c0ef8326818f009c1f186bd0df601c4023833d004e031c0a08e9504720a04107c6c90e6d031e37d8071008e0cf401383e3018e3984107813f02720c9c0e08c4b1b6e0d441ba873700f2143c24f870b128e02a416e84b70a9a40a443c8aa7155e28145a18fdc893f2a1c5ff8a8a85bb12dc5f9887910fe0f2c5b78b15072e0e6416e8aa7153a390450242dd8d021d0a107c239063601a40328c4b1821031e37d8071067a19dc81740278df601c4023802703061bb4063418384ca16b432886a3002204fc18d8dc7197d037638d80dc818f011c0138f2307c61bec03885ad0306083c0a087f7093e01fc3e787d3018e1cf438582dd0e1e2dac1648c588e7b16b43fb807f02821f3c3e980c70152349403484391fd2144c33e854110261e62107c1830df601c402380270b5a3c8c1f18f7108821cf403f83c9041e07bc16485411162449465f8fe908be19f448583cb07f618cc62c870b128e02a45f9879994ae2954530878b13e1060e37d8071008e009c2d68f2305ee09f40c181410fee01fc3e787990fa640bc69280a902ca) (q (ReplayFast.packedGroup 6 0x21c7ea89470dfa238458d867d17c629c2043cb350a3e1bb43bb87410de61d6437a83510e02236c4708bb3177a2c6c8b58f751faa251c043915f22961c845128a0717c6102c0e640879faa021c44b4b35834a147c58586ed0eee2cd44a38b430cfa1adc6a686f5118e1bf44708b1b17c63eda5a1ce3103492cd60d2851f0de62cd435b8d4d11b92cd60d287410de61d641b68d7311b92c368a48f7c96171bb43a081a50d72147c3bb8b490eb1021e4a386fd11c2219c04388d915b2261c5478a71232a16842a58399189233dc1ce8a9a9337142c8ab47418dda266c3a089b093370694379851f0af215044cd8fd5161639644c091709617292c4c08a7095ab194c566c27f0dc926c6519851f21f526be7be850b1b09266e2bf857d0af2150418988c711ba26047db49918be6377a4c0c5f91db5251e2f985f9148d24d65368c5d13c5069628a81a4878707ac2e741a5834a1bb428f90f2834b1bd40d2429f858e079412341a58a3e423428e8f7d0a421bb41e184bf0986069465f8d3f0fa243ac171836d014a07940d5804f23dd06961e186ed0a3e14747be829f0de61ce40d286c7026e24d41a8894b0e020ee446c890715b2251c86c897d82820b247a9851308ea1b9413f82871d29251e53888e916260bbc0a089e701b21c4a49ac6f30dda04dc363829f0e7227344a583b9120e437a0d2c51f0de612cc49a835106d60db40d249358de6147c376877707863df414f89cd0eb219f4380894700b60ee449a43c38a3e25f41e14837906e173a4a5c70111c2219c4a5497d8de61bb409b870111c2219c36387390b8e252e4a3894b21661d54043870111c22c6c6dc88d917e22b6438e8a6b1e9e2d5414d837a92af232c34d494b954a29c45258aad0eaa3ffa4a3c8e11636251c859871d14d629147f98a94928f2a945388a4b0eaa2f8a1e1c6ed1efa147c28e86f309661ddc4a3835106d60db40d28fad0d7906965cb8701006a236c47088d911ca2ef458d8ad90f260f0c890905d03f625641978fcb05de069410282d510fa053c0cc809908c2376a4a3c29f0de61d644e68947197e0c5412a825917461afa4a3c70111c22c6c890905d131e2b2c35e47558bda17e452047518be6251a1fdc1990b150a7e28f86ed053e410c37683fb0de604dc3a8429f87f61bcc3768137053e1d463a8874707f615a42be8dd2853f0fec37986ed026e1d1c3a886e30a3e15e42a0829f058a1d5214fc29f0dfa2384433808711b22fc458d818312962a944a28a7114962ab41ea85f91a1e2f8c74490549297198454f8a6b148a45944fe425f8022097c83e831487f7147c846850d1efa15f41fd907d23c90fee37985790afa0fec870850b1b46147c2bf90c50db6003a4a3c60b148524d6862890783c21722155c2ab0e421ccc68e8b90920304f427348f78c162902300c6011531233655985ff1535230662e8a70917b2f3c55b48ad977a2f3c8448a9a912f2acc5478cbb14952206841886390c6365a43fd1b90e3a2a6c434ca1d1982377a431c6612041218616386e4907b2a6c8419154904f0cbc75c47f7833e0e0a3e8d0eb06720a0418d44d9802e050426c80f50f33130405342a986da04fc154477f82c63b123bdc51f01a247a44e6471788da116a374c57d0afe004a347c68f06263ebc4cb46c5801e004c01c416382c606aa347c07f1a5118fe0078013003516ee1a98f608b73031426245b38afa15fc72a45a985ee3c7a2c4c0112125146e177883d1f9512a61a98234894f003c00890da88fb110468141438a2605740a14091827e0db404844778cb22d021f1c45d095d024603e809106390dce5338b1313b90c9e5398b1313d10bf66888a608593050416442cd84b20c6a164c8c10fa10ab637780d2855303cc0d7819085473be45a041dd8a9a2d4c67e40d38dda034a0dec76d0c6a415a0d4c47d083d034e3788075893e034c03a40d790d2279a069c49f01a613d406b876d0c6612a40d481dd0ad606042dd41a9893e034c06b8633054606f40d442a38c663afa0eec5af05460dd20dec5170a1a303a06bc49f01ae44cc0de849e81af077406b849f055a0aa428b8cbe855b035c069862d055a17242e381e303d60ef421642ad88ee2fda0eec0d7093e034c27a863905ee1c642c4876903ba06f435e41dd81ae127c06984f50b1218e417b87190ed21af424f851717ed035e24f88612026127c06b81bda26a14120d2c0130022003c79840d781ae127c28c9069208e035c0ee849f0a3241a40de831f034a098c69c8e950fed06f67e68373037a21a41af89c3110107760d2807d0102035c069849f03ba0ab46f390650e36379a156c4f50c72012c82b82fb1c9616e476241dd90c2127a0d2c49f0a32035c0d286bc837b0d7c2d941a5893e146406b82c91caa10fc43f849e81af035c24f886101a618b415640d7837a034c31681a500fa03d40ee8141014e035c15341dd80fa020469a80790412077483f41a581a6127c0de88610c5a06944808567059727346028625076601ea0d2c8610ad604fc0d242c98ad621920dec49f01a606f43168861055b0ab446685c8855b172448282cc837b18b424f84f50096415c17d8769037a01f476285a9139a03dc82c41bd8596084c0ee81bd1212091a069c49f01a601d214fcc0b053e29020c1ca6714822a4c8b289f88223476c54a40d38222) (ReplayFast.packedGroup 6 0x1b5e07587128d1f2c34119462586262df22d9c60713fd0ca604380f5046615f4114857f001e0eec290899b00d508a61198faf0dda021c07a83bf0de60ec4119851f0452353403b8ffb0b661bd419445b38466021c07a82290a3e35340d286f30dda1bd42d943299efa09b40b583bf157a1bf446d88e111b22ef458d8ad917e207dc6fb867d0bb200d419445b3803a0efc55e839909e21c5c0258ffb094f1c1446d88a921c6170c85c8721198108a628f808701ea0efc1d88feb0465069611980f5010e0efc1d8851f0afe15f48a985b281eb08cc04386ed094e147c37980f50b6e069406484c509b608a400e85c7157a0a8e15186fd19b22ada151c8d915b233648c9425f918228d2114c3131f5e346a0d2c6f5010e03d42db8233094e1bcc28f851d1efa1bb412f801d16b2171c25782a316862dac33e8229083e13040d24229957a0f2c59a41a58b8e242c21181a500ee079412d82e5045206fa23ec5d715490a8e03e847d07fa18940d2425f8a3e08cc1898faf0d9e353412f82a281eb129c07a82330de6147c3478b7d003a171c37a8ba10dda08cc25386f3157a021c34786d70a3e03d45be8f7d04da19f435b8799001e00dc0b58b9697431bb411984a70de6021c34786d70a3e03d45be88b39ff62af45d0835111652e8637e88d915b240fc3908a25162627425becfaf1a9a003a36bc4f10b711a3e25386f3010e1b5c06884db0d1e00742e38233094e1b5c068808709b61a3c5ac86ed0de603d428f8f7d04da2af45a1816b16fa19f43cc8037172f3fec24ac6fd11b623645de8ad917e207dc194ccd9156625144e28a8f153628d453889e7143a125433583288f332af43cc86fd22052df628f84a701ea1a3c1198b5916862dae7be8ccf22712d8637e88d915b22d843908a25188627425b0ca711886279a5a1c011054726fc00982a28d1f1bb411984a70de603d47be826d0a3e3ebc3678d4d161e1a3c25689bf05b623740098fb70e0220ec017801b01c2236c46c88e30be62ef456c88a31aaa2c4c76583511c5622cc6c1867d1e411b5e25380f504661bcc28f851d010e1bb427886d7003a2b1c5ac86f516852d6603f843f1a052d0e55e801d095e107c1e583fd0882193c33e8b359ff61bf43ccc8e11636175c0fb46d78466021c7d786cf1a9a2d0a07ac2330de61474043808100fa0c4c35c84af003a1b5c59a80170dea193c07a83fd0a1e1e6420f4b358466020403e83130d7211f48a84acd860208fa36bc01d010e13c4262841f018a11f437a83fc894f08cc253850b159a08642e686b90dad2b3628f850b1efa08cc8ab85b28c4b01e412b9048894f08cc66e8f7c88331d1c59542338a2a448c253823321c21064566825f810e0efc7be851d03d60ce44d888e70c4a43ac12f801309821592473c36b11cd08ce376851f2116021c87083bf046613140548b351de22d4e2e385cd0bd207045c24b4380261592119c4a721c22b3404383bf0a3e3df437684d90c4a2b1c2e68631120a0a24119831489b3021c26d84f1002a1362312c081010e0efc31285c703c209648064b35959a147c7be8087077e2ab45598aa50cfe0c1c585c1e71e712b36630808693630db409f8edc91671ddc3ac48979bbe287241bccf70cfe1032253d1230a3e15fc2be86db094d1d568e483168e8332fc12f44ab889e165220dc595151d0fe61f48396834b18f40268422810f1bb404389b1010e069437683131f5e147c0e6cd4d0959021e28a8086833b292c5e68a70810f069437986ed010e1a8409b81cd033a01fc7be851d1bee12ac372827f050e0a145718cc900ed06760e68087033a069435087411efa225c0a1cdf7010210fc0a1807b0ca6032444290ac839b1bd40d280870d421bcc3768137033a0fe40e6807f1efa14742558acd0ca10fe620d8dbd0b9219443728885058a24120e6c1cd034a1d040438ff5033a1bcc41b87550dfa23844338897087e050c1fc8d6909163dd48838721140e28941ea898f0b82102244bc087033a06947fa86a11efa37dc7de9149034920de0e68087033a1bcc72e41cd834a021c7fa86f3154a292c53885f907aa1bf44708b1b039a06940438ff50de62a9452585f90dda04dc2ed889700fe06943a08ff50de62a94350883703fa280a44bc087034a1a8445948378a263df47278860839b1bb40d280871fea1bcc5528a4b0bf21bf447188a311b22b644708b1b10ce236c5de819d146a2a3c09b86a1039a2a6c20d8dbd0b9219444df8fab120907367fa8a4b07aa17e44c389c50d8e191439c8ff30bb607cc14c81cd137e118434d88c90817327c03741cd949617e44c389c5128a287461881c119820b14120804118be395c7ae419d9d5e0692043c6f50de6021c376819d0cee32c455e419d810e1d0459a86f3003a06740e6840b1cb112560708ecb1e21102e66c840b073220da205d14b0dfa238443387211452345451241cd8de62cd428f8fd4833b069459a86f30a3e07345858aa5137e25144e28987151e292c5388ab3128e05ac24c83d51586238447188671636102c4519195081e19f4343868907321ebc3d5879b1efa08642ce826d153612547a88c2d033a0112205cb1b22e507363a081a50de610fc0a1851d07f212c46b440878dea2cd428f8f750de62cd428f80871faa251c33e81cd0e421bf44708b1b22d907363798b350a3e))) (q (ReplayFast.packedGroup 6 0x8cc0e782a994d60a8e3958a24839f1bcc11981cf0be6094e1478a9e839f08cc379803b04a6150437e88db11c223644718b7716362fc44518b9d09963a6c8b08ad9039e2a7c7f08a2e839f15045f884cd039e0a3e3958a2c84a71d5c51142338de608cc2f9895904a508ce2bc86f30a821bf447088d911c62c6c5f888a322c208cc48a8ae1142a28342068f01181909661ee8ef6846700ec2a085790dfa238c451916111b22fc446d8b770de60a341198a59151229ac54f8e6909960f7412c8a8912f624e4556825f8b2a327c75442598af229ac4bd8305051a1ce4283873108161fa2119c5790466196c20c8a7084671bcc11986fd11b62ddc46c8bf10a8213342658b9d11c6228c8b088e11636073c32d825388322a92119c03b0a821bf447188a322c223645f888e1163615e44908a4f0466295a0d4cabd04a6409c79a86fd11c6228c8b088d917e2238458d88db177a2ddc0d48a59127225ec5358a95153e28bc4768e690642104c75c41a98cb206a2129c6fd11c6228c8b088d917e22b644708b1b11b62ddc146825314b625fc49e8a6d1552286454b8aa11cd236345aa8665185a3d3c3d542539e6a0c1437e88e31146458446d8b770e72094c52c8939152a19a4734866d1b1a3cb2129c6fd11c6228c8b088d917e2238458d86591262299c54982338996082626681cf9f1a2ba20d4c72b145506963958a308287290c3058aa08267249c2868b2c81e342947dc90730cb2308c52340c7949e296c51c8eff14ad021e5438a3f1846299201dc5151efa03c401d86a10a4237dc66780c70a3e021c0d281a900ee0d3432888851991021e7be80f100761a846fb8ccf018e1bb404382a30a3a147c0a181a900ee04cc3799103158e1944109888504fe1c0447287930dae0c0411f82ab0b4106a601d86ed010e03c415180c70286147c3508f7d035237dc7de41a9894210fc56a41a58076050e75780f0818f2c3401dc0c70a423df428e808702860ec42619123010e1bb465f90eb0fa226c417181e503be05040d58303007200ec48941439efa031c376808701e20a8c1e186ed0a3e050c04380c70b6e073a0a1c087018e16dc28e8f7d02861bb407882a30a3e32fc4d888e703520f0c0d286ad197e239c0d284a1041243ac14286e4841313041618428834b1d0485e40f5858e0a2a063d123010e03d41d883bf028603c428f80c7202e1abc3568513059204fc2c440c7810e03d41dd83bf0dda03c428f8143054614847be84c305620a3c11986f5018e0d4412f90f2818f1bb404383bb05623df41d883bf01e20a8c28f89cd0de6082406384a100f6096443081a484130c0403c820904a60692147c0f10dea25f407b425f8e02236456c8373207e198414741cf8dea073a07ac51f211a03d437680f1010e0a8c56340f581ea050c376808701e20a8c28f825f0a421bd40d483290d5a0aa406343298dda021c07882a3028606a412f851d01ea147c1588328835303c428f808709b206a2194cf7d0546031c2508861009a108c1f683e5007e09640d2d04317ae069418f8881062a0d4480042c390c2013212fc1430dda021c07882a309e214740d482b104bd06a616481410352144a12fc0f1010e1bb415180f50a42147c12f42b1827e0db4607425f89e206ac06384a10852107c02583cb07da097c37a82ff015203dc08d425fa0861c0446d8bbd107a2f5c4318a1d154a33045a28a02835312840d440f58a3e03d48464233835613c411941cfa0861c0446c8ad9039e2f3c12f40f581e23df416185210d5e1bb404382a30a3e1bcc1b58255056207cc2e388e7063e089c37280f506021dec20e8247208606965eb887e81eb13c426280a920861c0407a88db00962ef4212883d079606920a1c0f10a3e050c2be857f001e1b6c7be80870d5e150437682a30652440a20bc04b04810ca616187011a66106a151c61d026d050e2bf857d0a3e021c15183bf1b02021c15183bb0762050c2bf857d0af21504078851f0dda1abc03c8741098614847be82c300b61b947738979082e244c194441b91c6228c5e7841a865322f40e78bcf194a2a3a0a1c57f0afa147c04382a3077e360404382a307620efc37680f10a3e15e403c85211efa143426184951dce0ca41808209115a20a446d87011466050c5374209858618dc10481d9047d12561b591e4865313c44bc811b1226012c17f42a38afe15f42a080f10a3e021c37682a3103a1ba416d89bf0022235401f86c50cc22d04314842309161c046da88e28547147c36d908c8467405417f811a84533ff454a41a5978e25320a1cc5d13c903d65eb870511b62ef48dc883d0cc221a2078c5150466021c37680f5077e08a40d286f3157a0ca4064851f0c4a1a3c0a1813d0f9e029c07882a28287003c35b81431ef90ca6376808701ea0efc3798229076208cc7d7851f092a19f41948d4d00ee3df412d81df228d0ca607a8329010e0efc119851f1f5e395224ac0f5065208cc04383b10a3e3ebc1df8e5500ee37dc7be43298466021c1d88faf00fa454a0d2c2330afa15fc0d2800f0d7226ba114c6f50d1e1bb407a83290de60e6404383bf0a3e08cc11486251ff6007455e87130d6e003c0b58f7d04da12fc38b84a700962d8401a84948e271a3c28f82290e261bb407a8087077e0ca43798233045218944594713846635cc327800f0a1e) (q (ReplayFast.packedGroup 6 0x19fc1f6836b0816296c4d0892114ba1bf447088d916362fc4104425987b60962205c6af0eba1d62191c8db11ca2ddc3c98d8d04bf3c9412f422b8a96153c38088db11b223945bb883515b22fc43c98b9d1d363c940fd87a5159e1eac3ed812d04560bb41378c5d078630b2137c323070209bc18543c38f4a1f0438088db177a2ddc02a8ca71c2202f40d98c3084bf07ec2c58aeb06460e02115c70111b62ddc5188a2b1b1a37aa043c6ed0afe15f404386e905b615e47db8541103a1bcc003c03b09062374008800f007e21b441d802f00721c0465388db11c223644718b7716362fc445184b5099a308c2658e351d0e165464f839902b612ac46383dd0916108c2f48137003608ac00383ad04023712115c3dd1586238458d88db16ee17cc1e141cf958623645f884cb07b6238458d85f316aa133411583fa810f00ec2bc86f308161504043831300e2097c099ce8d1f621b1c14681cf1faa04cc01b83dd07b61c0446d88d911c62ddc56c88a3173a45847ae41cf9452256c4cc8a2d0e02236c47181cf16ee228c1ee83d5096a327c2ca878909561c4212fc28d1faa0eec12f85f30c29097e37e88db11b2238c0e78b7715b2228c01b8fb107ba0f6c5ce91611eba2e745148a31146a3a1c12f43bb8776293a20dd149124d106601b8321101239d40068c4f1c01104e01b8fe1150d102e23580868803256c5168a25099613341ee8e1687772afc5118261934224841a9870511b22b645f882ed05de080c07280e7206504ce0e7870081e32ddc5ce865b07762a92043c6ed01e215e401d86f3026e021c099807104c23ec401d8a4f144a29a47a48a0d06421c041a98e3d11b6236472989d7177a2b64408804b18620bb4162870a84c30984099908c84c31bcc2bc803b026601c414685410e0223641308bf1127226e454f8a2f099a0d4c07290e484c3150407886af0de604dc099875d11c6228c13082c28653294c38088e31146098671186e0826704cc87981330af20434380803b0a8203c43638133049a021c1ff828d11b623644718b7717e2228c26584cd1d3645843a584b50b2a165c2558463093a05bc56b424d94b21c7452f4111950e17e451f408781e204447a490f301e204447a48579010e0436535871d14e1021e126811101e23d242bc86f30d8e150438088db11b2238c5bb8bf11146429404384cb20ee12d42ca84b709561004333810c849b00ec2bc86f30a820932088c261211a098407886f3026e1abc3ae86e3058a426408842a18e56288a130c13321e61c040788261007615042bc86f3049a04dc042c08511b50986099904301e204cc37985790d8e1ce44a5413386d604ca126ca5d149e295c4c08a38839f23645f884cb1f61044601d81cf049a0bfc130872b022109860278579007613f42bf877e849b28cc5158a2121722d920e7ca5d144629545058d9f13e103c637686f30af200ec078807115622aac3a38b2b20b503c62bc86f3039e00ec2a080f1049a29a449289a512ce293c5328a6b14da1d8456185f311c2238c68b8b1b11462c5c0498a3b14d22b0c4708b1b11b62ddc2f98b2903d218c442740939d0e12646e0809307a60ca2126c0f10af21bcc0e7828d0a8209342f482611542251c2fd89ff03d22a8449e89bd0e0223645f884cd099631cc07380e513c626cc17a804b03620a82130c5e90be6182c3068a4313f607a438088d917e245e417a804b04c109360e780f10b7a1bcc167803b051a15041268a590dfa25ec4dc8a8908162a7a126c0f10b7a1bcc0e782cf00760a342a0824d14b626f44bf8a8b15421bf4205c8e111b2238c58d8bf111462d5426684cb18463a1c1ed83fb8dfa238c45188d917e231cc07380e5159e1ef442980bd043612ac1d6424d8af21bcc12685410dfa23645f888e31146458446d8b77173a238458d80f1039e0a341fd86fd11b22fc426584cd11b62ddc5ce88e116360eec1ff86fd11c6228c46c8bf111c2345c1678a8722f23a1c20584910d063b6436989fb056607a431882f51375102e37e88d917e2133407280e718e63a6c2658acf0f5e1ef442d80bd07c2056c10d43fb8996133404380e707763a1c5218dc107a23f4a126c6f30076150452b867f07da0f741ed8ac31342248447088d916362fc412643ed981a236456140f18af23a9c01d85410de62af437e88e31146458446c8bf111c22c6c46d8b77200a2e7426584cd1d3603c45548a89153e2a547438b5507873634115c3db0c4103c63798abd007615e437e88d917e2150480288db16ee2e7407883ff11c6228c8b088e116360f0c5458aa1152e19845aa866304562aca1e1c6f3157a00ec37e88d917e2150480284cd0996236c5bb8b9d11c6228c8b088e11636196454983bb96aa0f6c46f4373945a2d5446f40f18dfa23645f880f086530fec2cd43018e564252161c72b1451073e37981cf15562ac432d8ab70af200ec20c807085570f6c1ee8ed704063d3c42889b3166e37ea126c8df0999073e2bc86f300760a342a081cf14b626f44bf893d151629b45548a1915422cfc38088db11c223644718b7716362b645f888a3099613341ee82c30ba63d3c07282b113662b3c12682aa858715e453683db07ba00ec49e897f137a296c1468541164a0ac432585d885630f745bb8b3f1e9e03944d98acf036e071c155caeb04673c9c2ca41cf8af2) (ReplayFast.packedGroup 6 0x17fc47b4133811201141544089808a0c4c04486f50219022637a8088812734642e34089810e107409980450de6022413b874b0e02238c45188d915b2238458d8d1711b62ef4189828d124a26944b38a6b141a29b43b085f30bae2ca46f6865914ce0ca451d8499012619741e991771d9e386426c42778de6011437a8a68826700ec02280f18dea293a022c03b098e011437980f100e2297455b8313211604dc82185c90612171c1e48a1b08be078c21640f18de600ec022808701e200740998085810a3a32114c04b053902160428700813b027413741f7991a175417841338de603c4263803b008a0a3439c8507045207dc363908d0c8a04cc7ea827704d709ac2f6910684d73b4c88386fd11b62ddc25a83a9074e12dc46c8bf11d36153c2a58b9d11c6228c56c88e116361c8433a89990b6a1e24058886f022b04541354277938a25144c38a8f146a2a6c2a5854f0bda0dec104425391921a6a0fbc2290de603c4022828d19b22af437e88d917e23a6c0fb88e116362acc4e28a8f146a2a6c0938b55094d08a6078803b008a3a32078c6f30076011404080870626094c07881370452171c3d0845f05b908a61898277072a17b411444198e3a2a5213bc3130d8e0a3401d86fd11b6238446c88e316ee2c6c5f888a3072a36e45aa841913722a248c28aad152a0e9c1d48c9f0cea1e2440f8877033e09da20cc313072a1c7437e88d917e2238458d8b551b721b1c14689c5151e049c3c487ab10ee104e37e88db1536198c4e28b77173a238c4518b5f074e12742ce819f191d03c602286f3062603c41b285f306e70dcc554440b950e17cc54540f1808a1bcc18982530dfa236c1b288d917e23a6c5bb8b9d11c22c6c043836b0d7a16f414687770eb219f4206857101e226e45aa8be30bb2175c200c4fd04b103c637e88e116360d9420688d917e22f8c5aa85d701e20dce38e8ab281e31bf446c8bf11d36236c4708b1b1a2e3a8c27e80f10999094e0228313049b00ec12641a98b92079c03541278a9e3cba022c0870de6022402241158a9e132407285db08262b4a044c6af026e102a022c4950836409c01d84c70de612540388089022a021c00e8253158617cc46d88d9177a2b64093872b008a070447681e90a7501160228d190b9d049e01d84c70de601140388ac311b22fc474d88db16ee2e744708b1b0be616f41468999024e28bc1ff867f16aa103427e837309990456263803b00e2021c00e8a8714522a2c56188db177a38842e48dc31421022602286f3098e00ec24a8071051a1ce42838abd0dfa236c46c8b7715b22fc45ce8e9b060202244de8aa114622c8c1158259099502262838739051a00ec26386f3008a12540388abd06021bf447188a3011a141c146803b098e1bcc0228495010e00740388abd03521ce418087310c8a022419186fd11b22fc474d88db16ee2e7456c84010a9e152c037822b0fd1043e01d864f178a0d2c220843907fa24fc235841f0a02043c08a82e28457152c1a98f5d000608aa209c3a1086110062838739051a00ec26386f3008a01c432286fd11b22fc474d88db16ee2e7456c873108010c8e37e88d917e23a6c472879315b2238468b88db16ee26d45168a931b1a0d4c62e8b2305de277c0f980e701ca08ac265825f09220f442388ed90da6290c4fd82b300960bd4122425f973a097c56743018dfa23645f88e9b11b62ddc5ce8ad911c22c6c54389ad1452104c2658c8d16aa34ea044c6fd11b62ddc5ce88e50f26238c45188d917e22b645de81cf060210641918089132a169c4cc43238a96153c37e88d917e23a6c46d8b77173a01bc56787e90b120c8c50945898dfa236456c88db177a37bc618827b1c02080c59144199d36131c8b0840189963f8420043018dfa236446d8b77173a23943c98ad911c22c6c4d68a291422104c1a985d70d9a3dfa0e7c9b5150e28b450a835316463d3c1908def18ce08ac20c84ca8353125481386f30076131c022849500e22af437e88d917e23a6c4708b1b10ce236c5bb828d0a0e406c5aa830113722a245178a951b1a234c0d481cf0a9e129e56788db16ee2e74191c3530645073e16789b911b22fc474d88db16ee2e7447188a3051a3a1c0e741a9898e2af437e88e1163623645f88b551d36236c5bb8b9d051a129c0d44301892a0c022bfca490652280205fc329017e292220ec33d083915f62be89470be617ec19489fe8afb2a842bcc60b0c1a290c19489fa89fb153c3c48855166e2d7a26cc65d0c81125624a8b2a894f26e45448aa9152a285c2a79031159d125639a841c87db39a448840458de6021c1f6801d008a1abc205c75d10f6102a022c03b07da1bcc043801d14ba2afc022803b144638842e48a0b03822d1a104c70511c2236458d8ad9081a3d72022c03b14ba1bcc55f83ed1446021c00e8a530412152c4d0828d12c6153c3d7879b14ae2484263808114aa1bf480288e111b21ae44338ad9216e0d4c8b78c5d1eba21cc022838918be0ff451c804b0c9e11ae5e28fd887db00ec3798a5714ba021c189836b08162afc1f69004883b239c49343ed80760c4c52c836b0816296c33f86fd134e238451c8b1b0bb200ec18783298c620fc2104c2090de600ec52b8a5d098e0a341dd8087003a00ec357875d06510826379803b14ae2974043836b08162afc52d831314b2)))) (q (q (ReplayFast.packedGroup 6 0x207c42580b1022905f638088d917e2133c4708b1b072a27145478aad15360aac09385ed0d261eac4388a9b0bda104c556412f96ee363433a87870f820bbc58980e5017903be05f86f3025e03bc846412f8d8e17cc1b240ef817e3e5c01d80bf0dfa23943c988e3114623645f88ad911c22c6c46d8b770de61b1c3bb80ef1aa20d942168b9d025e26e45448aad230a0aac64f839902fa0d44792833103921a2440f839f19ed07262068cf682fb2ab40228087139a1d6435f8ba30b9a07040f1898f142d04be13b841081df1b1c35e40c7850209a205fc6f30076031c03880bf1a262ac205fc0450de6031c01d80710d8e03bc2308a6f15462aac54689c11306250405f87cd1052221c45a88cf024e3f74500812f14360cf40e4833d0cfe2c5c3498d3d081a07dc4d9814b012e401c7848d7b0f2104be5558aa3133e29247ee8a01151a00ec52e8127008a1b1c07784611382260c4a0812f110620946f6817d03ef197c349837a825f1184363812f02fb0ca455e412f9cd2049c33f85b302f902fe5bb80bf025d072655e81e901060b8405482f5069227920d2c1e905ea0b82097ca1b0cb204bc54c417d9e120bb40018005040a197c708412f8076100452e40bf8d8e2a8c05f85f70bea15fc55e40bf96ee2a8c33f8a6f007629744e08941017e222c4478b1b10622c5c3498d3d1e9e2c1c4d940bf94de00ec52e8b77151a118455189831d2604bc05f8a00825f07f47ee8b1f1cd219fc57482ed116e23442d940ef8ae212b2063c6f30e6200ec063812f14b224e44dc8aa91e9204dc3808a1711b62ddc5de8e6902fa03bc54a412f818e04bc5368d13054504be06386f3025e021c00e826105860a3c38088db11c223645bb8bbd16362fc45ce84cf024e06947a4872b1332281c0be8ded122228aa0bec75d213104be02286f3018e0a84130874b0e0223645f884cf025e344c2be8abc825f1c044708b1b0d261c0446c8bf10556049c46d8b77173a239456c88e1163600ec0e485d9081a32d46898b77060a141c4de89ff159e2c9456987d705de025c1a8812f14320cf46db8bab1af605f2097ce69025e16fa0e4cd13137a0ac450c833d137a0ac450c870111b22fc4155812711b62ddc5ce88e311462b644708b1b11ca07dc325864901c2278c0e481fd0baa2c944ff87df05ea0e8417081e9152d072607280e10f561eec5ce85db07b60f5426489b31d0e1ecc05e81c907f50ac638088d917e20aac09388db16ee2e74472879311c6228c56c88e116362ef473481f70c960ac410182eb10123802158cb77173a176c26482b08543344c55042618076296c68982a0818f1bcc01d80c714b224e44bd89b9151229ac54f87010be6236c46c88e516ee2b645f88793024e0aac1308a2f06a6082462e82ed1eba0a6c792825f00060f0a155c3dd08610986182870111b22b6454f8a890e621ce42838261055308141ad82ec84c323645f88127137225ec5bd40c78de600ec06382a304c20aa421682c3051e09de37e88e11a2e19fc75188d917e22c6c5aa840d15d2269c46d8b77173a081459282c10999098636389211342258c5298a5714462afc33f820900da152c13040c78d8e1bcc01d8045018e293c3b08a690be62b0c470805d163627cc57482050556118413b8a0d1f9e07a4654808284ef1b1c3b08a690be6299401d8a4f1586238432f8b1b1a7a236c5de8967134a24946f682771c010aae2b88fb684ef2b0c47188a311b22b640cc835d05de05e42cb40c78d8e1bcc063833d04ee2af42f9860d081627ec38081e911c6020c1708bb901520bd41a489de84ef031c37982ab00761c144708b1b11c62ee413b870511b62ddc200cafb167109de19e8a5314ae2ba418781e904ed0aae379842d00761b1c80282ab08c21bf446d8b77173a23645f888e11636345c3638ae71f66269c33f8ea315d2103458b820504b20b0632c84fc8557011423b40c78de6162406385f30af1031e379870111c22c6c46c8ad90b12031c3a58bf1099e236c5bb8b9d0b7a345c02282ab08c2191c75185b5058228544d38b17081a2ba4102840085831c0446d8b7711ca1e4c4708d1708c223645f88bbd1e4a3a8c5ce812709b2202432e858b00ae1b4c1c288550b260b0425a45b59d462e7409385b31cd212dc50a80b1081a2b4c57445b39d462e74093835b159e19746d042ab973a15c4008800f002623744cb886d134e19fc58b840d15d22d5410282aa818f1b1c01d8a57157e3f74063832913e1162601d86c70de62af4698803b0e0223645f884cf17d62b644708b1b1a2e236c5bb804508ee11842c485b31d4619645498a13134e2c5c2068ae906b60aae59282aa8b6719fc80d45898e0223943c988d915b2238458d81fb0cb220dc549447788ee15c609f836d0a46303a29dc1c1043d133e01b8033099e259a253c7ab15ca039435a44959bfa086a218c54b0995097e1a9829b1b3a097a216c037006632344b3441d893206844e9441b87462d7a1bdc65d15d90d2e1b6907d0c7d0c261d3860516ca086c0e080a9010509de04182e101520bd41a489d4826704cc55885b3152d04ce4b88eb5140102260448ab1152e1814523408984ee180452440458dda022402287ac811304cc04480450dea3ec2099c41b02650b761a58bc508d63b3420f42a98be60a3a14ec353145104ce37a813284ef) (q (ReplayFast.packedGroup 6 0x1464001408d80061d7c846808d011e000c04ec5050512239a046c0030eca1d7c35e408798d2236c46c8b77177a2fc429e8e691b1a0aac0938aec80071bb40014085827e139a038c3210615001e3e98a8680071bd4001803b000e1bcc038404596ee2ef45bc84b4800f02347d78045000e000c379803b010e007404240458076001c001808d0c8a011439c85070de6027206ac6891ea902767d88fd51d1a03ac74680d50e02236c46c88e516ee20d456c8bf10f262e7426782ab024e0d4c59181fb1e4a0bbc1028203159e03943eb809d1c2103ae54285ed025d0356514891912b6266451a8f6114561c040b585ed194e236c46c88e316be2fc445183a90cea0aac07580d506b62b3c5758e870cd209aa075c66908f5035648c8999146a28ac38088db11b223946538b7715b21e4c0fb4007811a3ebc0038003144a021c075870111b62ef4379801d01aa17246e18a0c81d7001c5338087011a000c532803b1fea29b42ff86fd11c2236456c86f314d2007458d8a25149e0d4c56f80eb07fa043451d87fb05ba28340da864e821b17fc65540eb8882193c33e85d7079604f2023cb270e01001e04680871fea000c01d8045008e19f4358801d01d6172467585c7110a0e6423683b30e02195400388db11c205ac5bb8b1b096a295c55f8d3d021903ae04680871fea011c3588abd000603ac216801d0cfa191439c8507022904f668c890a822b1cc437e88db16ee2e74097813d11b22fc409388e50f262b645de8353164607ec0be81b103fe04520d8caa10646073a09ec6fd11b22fc40938ad911c22c6c4cc8a2d0556103409e8cf681d700ec37e88e116361ac433e89211342258c5118a570bae0f741044047800602340228087008e43e407586f3003a0ff485185070e7200ec001808d010e3fd455e812f008a0dbc77686fd11b62ddc5ce88e50f2623645f88ad911c2219c400842d003a144c0b583510e62191479281fb03620bb40be8ff515422ddc5ce8bbd008a0dbc0b585070e9204547ab81ff039d04be37e88d915b204bc54341b1957a28a45168a3114560aac4698d8d0b16288416e846b13da0104111410f8b261b4a075c087011a011c022800306de3bb4289842b02d643e41a88ff5007624844d08a5314461bcc00e83fd14ae2afc38288db11b22b6459182ef10e6081410180e5077626cc2a58b250fbe0e6419980ea808f141c39c803b0006023404386f31fea193c00e844107fa0114003816b0eb2011c0d8810d21462af437e88d915b210b446d88e117e223943c98115025e219c40087310c8a043c0be835303f505f637e88d917e20aac46d8b77173a2b6409e82ed041208142ea822b0995043e7fa86f3157a193c22083fd003a00ec5188a2b11a6288408782dd217209ca09ec35306b62dea097c29d02fa0c0208acb77173a26d4516835315262ddc79288351b1a044c1d084b482270bbc072878301221f6c096826e821b10ac49089a114a6295c5118abf06a61c1446d88d915b20bb443982ef040a03941dd89b30a9610ec3ef83990b8e03ae52a82dd073a28e2023c01d042601dc09e87350ca21c04442805111b623644718b7715b22ee402384b70152029c17380d901d6316c3f9404794ae288c1a990b710e603ac11f824102260642003c5bb1ec2120c007801105b6237400d883b005e21b438085f311b623644728b7715b22fc43c98f2518ba2c8c17782ab024e081407282090786097a001c08d008a021c01d8003021a001c0e64003811a0114043803b022a000c02380078d6e10fc28983c902723fa2001c08d010e06e43a98003087e2c2432b400383720db41a8803b022a011404686f3192e003c009801105b62374003883b005e21b409787010a960d2c47088d9194e17cc58d8ad903921a24001412f86da26fc01d8c970e02236c5bb84b507320d4447287931e4a236456c8ca7001e0044009886d005e20ec363813708f604bc2e38c44837302347d78115010e273404688650076011437984830026004416d88dd107600bc4368007037219f4350801b1caa16f42f98ac311c22c6c69e840d11b62ddc25b8b5f03aa02c481284ec83ab17cc56188e11636103468b845311b22b642a5854f0c8207241ad84fc837321944df83351fce14fa08ac08d021b2cac49387491ab503be2f985d8817f06e410940918f4630b43c084a701ca3b2a046c0bf21e602fc84680bf021a02fc07786f306e604dc12681150e721c0446d88d911c62ddc5f888a3099e02443a584b5024e329c1cc808d0e3a2a7c15581d50bf627f423d8a1703d2173a0eacca701521c0446d8b77173a236456c88e116362dfc50b82a90b7a2b3c3d7878910a6232c34d840d1a7a1e04072902505e20eb40fe844b13fa07a48754091810e2a9404880930bf617e45018a4b05960d4438088d917e2133c4e28a8f0e02236456c8ca7000605f610282ec80071c0446d8b7711ca1e4c79288d917e2049c1558b9d15b22ef456787bd19ee2c4c00180051fee02f2048c045137e024409f836d063a06ec2e44115872a141c38088d917e2133c0be81150bda106208ac70111b62ddc5ce88e50f26238c45188d917e22b644708b1b16aa075425a8ca70e3a26e454a8b7f1b1a19d41d38c7f022a07de792812e822b1c0446d8b770cea36344dc8ca711b22fc40938ad911c22c6c471835b1c86) (ReplayFast.packedGroup 6 0x3c01f803d08d6133e3918222894f129c25cc67d08231ce40098011001e1c94391887504463f9c20844a7894610c466384ac89471ce40098011001e151c43a83750e3623a43938723111a358411144838022004c007803f126e138456284d713561c942b74477886212b42f986f311b911b663a8cf288d7187c3be443b88621c0425644318dda2d4437780130022003c38d872511d221d4216c51f01a510662a18c988827000c3cf410189ea18cc08044118026003c0088b510e4e22341ba871b0e4a23a41a08874832f14a4682807b00ee01e41df84111f6e006c16d886d107600bc28f892f0a6226ac13685c71b4a15942a185e90c5a173446e84f1095a07040f58b0f132e3404382889f11b6238446c8597048616545de8b1b17e2065c24b8bb701fa360c61683db1c05104626d85310ac9102e38f89be88033054327438f91c6228c2ca859711b621241c78acf092e1f5c4258d95085e14221fdcf8311190fbe1af82ef0e8603642a08b6d0796135a05fc4f30096352c17d877f00fe01f472586df136e02fc12343eb9eda404c7be869f1e8d0cd619a8a70879f13841f784d687931ca454a43c38e4a2a721ddc0b7096d0e763928a4c872b117c1739125098614da1b9c16906e50dee0b485cd06e7117c1c9862300d50dbe4d4800313910d961568f6c866b0cd44f3434b93b63174514423586262a4455d8a73046a27a219acf6f157508d611a8a3686671c944ec432994c20c9e3928a5086470c6c18a81870b5d0c4e1af8ee4860325a453142dd94960e9c54d42cb943e31dc55d42c98e461c9453d42c39b120b066c88a36856313cc2dc42a38cd62c72150cce7154d0a761e783d315a10a3e1c583de84ef3b5453a426f8ada0faa135c769176109860c6824c84bf12e4530424d8b0e000c2c6422b875e1174210402b800600aa090c54300bf236c46c88e316ee2fc445184b501fa16541cc805e819f033c17c84f31ef60482104c6ef0de246ea103c1fd166107de59c8aa70c5a189c5268ab50de2073e2c88a731b0e342a0e6c7691e95072617b80b4804f16448788591098e147c013413d946e287c263832106a604f20dcc51f055906d66c38c988363081c3fa87f9189a01bc2a583d7099504f619389e91056210443e41138b9a07ac0f18f5b01d71164035409d824e29ca046c1711cc900ee0019090803b1bfc5b88cc480071bb40468faf000603ac55b91090006023418981cc800702347d7808d027a044c01d80030ad21bcc04e801d22961a84282895d0dc500ee0018569011a04f4379803b01d6027400e81130dea164439c8507156627144c38aa5146a29c42d086a10eb21c0487c88e111b242741fe8b1b15b22fc454d8c5d18b62e6c2f689e701ce08145aa8d6b0ac241da04ec0eb0006027435085c48227023437a80eb0362000c379803b0a0e044a0d8c6c701d6027209ec08d1f5e04f20bec0131c5d04f6001875f0eca023404e86f30c2a00ec00187650ebe027428386f50227164439c81130e421c0446c8bf115b2238458d85910e7224644ad8999144a28b42f98b55027a0bb41778f09040a039c1ed8561099504f65168de10e02238458d85f3144a23645f8899912b62d5440085910e720d741ad87ab0ac21e5c2668c23099643d48618c7300620bac1e584f70cd2441c64d89ed1a323b1a089caa514e2297c4e28945130e28d42f98ac306a6236c47088d911ca2ddc41a8b1b15b22fc43c98f2517360bbc102820301ce03944d984cb0ac236742068113026f114c5af409d80760c4c37986cf1a9a26fc2418013001e2374436883b005e006c2f986f50dfe3edc47088d911ca2c6c56c8bf10f262d54334866f16be1ccc3dc812f06ba0274567867d10a62f8c104412f9e120e04366840c813b1714001408d826e04f404e8ab1011a1ab400184a3039206c40759042813b04dc04e8aaa811b04dc04684ad037204ba09ec1371556000c3b2875f219104de0be8731211a1bd40da813d011a06e411186f302fa04dc5548671153e2aa42f9803b14b229ac38088e50f26236456c88e11636236c5de8b7708c225b43378733039e329c3dc835d03ee207a0e7cf2505da08140e741c98a0a000a09bc003026e072209ec6f50279088e009800f0022235209ec17d179e05f409e86f3036a2a7c01d8a5914d6000c3b28aa9158623943c988d915b2238458d88db177a17cc23087310d7a19c43378733194e1ee40fb81ce841310341d641f781522eec6f6814f13c2285c78c81d585ea35720e7c9b912f624e4616881f01ce3b5a0dac71d02f904f60018765011a164428386f3036a3edc00780130022237400d886d107600bc46a87010be619fc47088d916da2c6c56c8bf1027905f637a817c8363023c14286e682fb03ac846808d036203ac379800302fa04dc0dc89bf0393128c35686e08373000c0dac36d027e145c607417d8de605f20d8c0030eca1d7c37986f502fb2acc5568aa50cfe17cc37e88e1163623645f88ad914e22db44c38945138a000c2c88507027b17641ed83dd0d2609643da8cf6822b0af40fc8e5b07090276075905a811b04545e7808d022a000c2b4836b0eb21abc39886bd013a023a08ac115025f03ac8464115811a000c2b4836b0de61d6437a86af01d6414c55b86f30d5e420435e80030ad202041648d7900f214141d98b0a81d7))) (q (q (ReplayFast.packedGroup 6 0x1aa400741f78e4e1cb4539800314c507b68738ab6832f29542ff8a5a828f105c5664137806600d417840958c622b1a039c5c708be24b2029ca210e5a28f201fcd89016900be01785d1125e01a477084af007e44f402687370e0e392a01fc5d1125e01a425780530e1e392a017c5d1007e24bc0648073005e077c10740739dc20ec41f2892f00e644f402687370e0e1092039c3b100a6109438a8736807f3b8400982e305ce147c2628053125e14cc1d88be703be1c54017871700fe051c70f401b80361d0a009c6f1002500f655380398e4a29e2009c1b917321d6c0098f9114e5004e5cc87690eb606e46c3801300722a4464c89e8807300e43928a7480733dbc199401b8e4a1a1453e4013867a1cdc19e82f905c6030c1708edf055a032c00881bb005e0a0403587690eb6006c3788d87007201f413484370c9e19f466288fb19ca0cf417c82e31dbe0ab400d80a9002500e60a282a71fe100be03d807900ee10c200dc6f10035004619e801080371da43ad82f9067a3b7c1568a610ece0b8c06180cb01520b846c38a73003602547ce81e511ae01ac377870911122fcc02583cb0455006e3ad876915220cf417c82e30186032c76f82ad05c2210c29b845f1896171c6ec81f680271c9425b8a5080233e646db400f8072237400786f316a1003e7f687390022004c00784cf00362d04017867d0ca20dd43928875011e3f9c1a08884805f10ec46c8b6f002600440078cc50e4a128c43a851905b5006e267800f0022004c49b803911ba0d7c21884ad005e330c21d88e50f2623645b788e11a2e236c5bb886d1076181c01e88c71ca223ac25c8cc50e4a1504251887505b60f3c7db8f250ab600fc34f801b1db204dc13c8e96807f331425184e705b500f60078011002600f472888ea807b0e9c21884ad005e330c3038b5e807310c4256802f198617ec01c8b510e0a236456c8072807310c4256802f198617ec38188db000626ac2058bbd00260044007803d112610c4256802f198617ec01c89970e06074416988e111b2200456c81fd05da0ddc10f40399152004c008800f007a224c0178cc3086212b463188d915b200e401f417d8ebe3d2a01fc431095a00bc661800f002600448b7888d067a020c7c280a9194e23aa01cc0130022003c01e8893005e330c21884ad18c6238468b80030bf6174401f80390382312c0f78e4100d20d0c1cc8443108a1cdc00d863d0ebe196416d84af0446108c32988c70cfa348a01ec02f198610c425685fb00260044007803d11d61bf446d88e116ee200420988e9032e07f425b80a903da0cf404181c1043e0af4422817c83db0044009800f007a23ac00189ab005e330c21884ad0bf62d7c1cc8729044639b42e6844300d207b2118c75f1761065e009800f0022223421884ad005e44ac661403d807a104c4df411783fa238458d85fb0bb100f60178cc3086212b42fd80130022003c38288d915b245bc4468f890026003c008802f198610c425685fb0e0a23645f88197118e000c4d5875f05b60624253402f805e10444df402f8022004c00783fb16a2000c4d5890307f62d440098011001e000c01788eb0a62110c49789ab206a11aa017c013001e0044017888d07f62d44001872d135500be009802f132e10c4256803d07f62d4400189ab0022003c65387010152236c46c8b7717e212d408b8893074e231c38f88e9067a42ac5878c73194a13b208bc99707f62d4400189ab03d2020c205402f886212b401e83fb16a2000c4d584b3071e0044009800f10da00e441d802f126e0b3c39482230de6045c46e801b158611dc6538dff11b623644728b5f184202ec5de8ad90f260e6458782ed1012081410190e51f6e3bcc5a085c70b9a18c411888c720b232ec27182da822f1a840018400807b120c21884ad0e0223943c9838f07020acc1c1817307f62d44653814f0326236456c88db177a2ddc05480110026003c4368039107600bc49b803d05da0bbc6a7809901f61bcc58788dd022e080c17a899710120b4c70881c108de11cc6148240890710c4256870111ca1e4c46c8ad911b62ddc1fd8b51000626ac65380a90022004c007841111d20e3c436883b005e054c26b82ed05de05e404c86f311ba08141018e110aaa11bc23985451f6e2db416d85f90906231a276cfb709060b6a26bc31f071e09b41958275132e0e148558b0f034214bc16d438f87f62d441c784a78dea3eda235c72904450e3e1fd8b510022004c007841111d2000c4d584c706a210c4256886d107600bc1a9888d06b60d7439482230de6237438088e111b22c6c5f88b4f08d6006c23b84a70ebe0b6c07e80290a8609641ed838f0bb1129e1fd8b510022003c00984c708d6006c23b8431095a1c0446c8bf111c22c6c37988dd1762131c1fd8b51000626ac0098011001e21b441d82db049a03f42a1875904b23192235c75d0d421d647c1824c88230fec2098b5087f73fb421d88d915b22dbc4708b1b094e0b6c20888dd08d605f40098011001e1c9c1fd446b86be10c425680130022003c436802f0d0a17cc66282ef0e4a05e45b685d908de1324102855e882310ec46c8b6f094e0b6c23584d70821139e0098011001e1c9c2e2888c89af1ce41ba85e10e720044009800f007e00f42f3867d0d821bdc3938cc51f6e22342ab8d5b0a0a21d2235c0110026) (ReplayFast.packedGroup 6 0x148c6c4403d8ece05a4152803d068d00fe37687670e6e05a4035893f1f2a0a1c37584830a3216ac01f449f94d2155c53c44838ece1bb485384830a6e13bc01fc03f0e31120e377851f093d0566313876700e5028e19e80830636028c0ac801088d71734047839488b7000c4574455a06a3d1c240890e889b28346c5854d0006287a1fec76920ad0f961f283fc82eb032c0ba4413857a081a089c0030ebe14da004cb990e6e00240b4811287c715cc1f144118c1e348a205c48704990ff639b816900d60a241bd8e7e87d30fa41568443090200f46f443e98caa302401e890487cb116422f8e6c87c715d400743cf8312294a1cec4eb0eda43521c6c90f090219421bac6a30d4a003a1a0c5f10f46385477942778c6e051a0e7caf90ca106b615e8603043d047627982f9019a0472091cab51522009c5268aa7024604f606981ce8247009c5268aa7156a2a44539851f1506361c1f440278c720d0450f8277035a298437884ef21aa1d9c1ba86ef004e012c3bf807f0245009e0d68a6109de18e43778341143e43543b386f114e609dc54889e9036a009c09e4375868202d20daca91036a29ca0d6c1c909660ab437886390682287c13b8d8703590d0631c82f7002628dc1ba86ef0e3213bc1a043758de21da43b3837514c21bbc2778aa70e6a00ba1bac013146e1bbc259834181a6364a0d6c4b30dde1bc45398639143e09dc54883751a961d9c0d680d9099a221c4478bf51062227c177859706f20d020d6c4fb009618e482c8d43002e06b403f83fd08b50dd625985a284ef1da427a90d4844719a453b4157948e39dc525403d8de20ab429a82230eb6004c6c3803d0b46055c1e78a5282af361c205403d855a14d4111875b002600f450780658e4a287a01ec6ef00ca0ab429a82230e6a1d6c3b3827702ae191401e8329873a28f217dc31b062a061c1ba415785f618e402584fb024601fc04083751d8a055c18b412387c6392a032c2ad0a6a088c3ad8329055a088c29a87670eb609dc6c38065125226a453e8a6315062cfc1af838d16ee2ef425a812311f623f447f882b17ea228c3c984cb02b632cc58185951012118c7138fc707c1048e1af8122871b23e4091c01b0dde29e2032c2ad044614d43b3875b04ee361c0328887113a3e3c266859701b2064c6a187251c8d0196156853504461d6c7c78305055a088c29a87670eb609dc5bb84b5073239a45838b9d1092361c39a80130e4a272455a8aaf06820cac1c68509024608ac1f2812b0fb61e1c2258d8d0a6e2a74032892287cb02746748c9e871b11341c68c2d10d610bc24884691a1231e21a0c9c913162ddc25b8bbd008a0b4c54e81c10c5e1722111c2ad0a6a004c1a083e50c6a1bc4209822314ca10446a586ef147e2a1c57f80731509088e209834107ca1bc431a8455055a14d40098223141a300c4eb4223855a14d40098223139e3dbc3768a1e86ef1ca450b4223855a14d464289d90e4a088c86a84ff06ee1a8439b86e1094a3e5222ac413055a14d41a083e50de218d46a586ef0dda11545268a73154e2bfc0398a9c88ab1c9451e8a6314f22bfc0398a7688270ab452886ed0e4a29821f2c3e506820ab429a86ef0826352c378845508d628f439286ed149911ae2358483074e12d443c8b7717e222742518c2314f231ec55044a3996629b2241ca67152e342c549403d807a120c391847714f5120e0e78ab488ef1c94557445594ea2a1c5328a3f15fe1ca454284551511104e378841288d718bc03944558c5e36ca209c3e506820ab429a80130822104c4e789d90e4a1bb4111443b96ee12dc218cbfd0089107e414888720063c22209cc9918062832208ca1114ca32144ed440b8e4a283c53a8c0313b110061b6836b001d0f9637783e487f7160c00743e5855a0d041f28a5b14ae1bc451c8a5114a6293c1f4cc7b19d2308a1f2ca531a961bc41e7c9d51932293a1a0c6ed06810e3e3948aa886ef1ca44f04341855a1bc46c342db9412308c50642c58e4a2a9a134c52101a508be5538a0522de28da115c265063503ae1f4807b8762107a03bc07714ed01e651f8547149901de2ff8a7c80cf01dc03d8079001d017e033861f0d3e1b8402f8abb1aea09a434f861f00ce1b8c163806b00be2aec55c82c505661b841158a910c9e11d473c800f02621c04472879316320d440c5818107020e1419781a1143e27a417a80cb1a89017e34f861f00ce1b8c16386e104562ae432784551cf201ac37b805e80cf0b6c34f864f0456187c55c8341149a39e43728fab05660b1c0758067045e287c38088e50f260e3c0ae8c0f06ea01fc1bb422f80ce24fc8928167045e0b8a1bbc70111b62ddc1bb8927153a243c2e3438f946e0c4c7bf43778a662c1453040eb8d3e187c115864f068239e437282c701d50d0611586f714e62ae416d869f0ca22a4430f805f068227a40258377058e3d1c14083131ada105a1bbca730c9e2ae40358fe908ae11546c38caf08450d060d0864f08b201ac1638f470dca28dc2458c5d05fb226c2ce405f94e6019402f89e901c2249c6c38b5a80bf0194025870114e62a44497892714c22a0c6c3805e85b708ac3b8426988aa193a115c22b0b6208ac134861f19dd09a63b582c704d108ae11582c70a5e09a634f864f0f523db2115c61f0d3e1b8a111ca7305fa2bd48ac420f8d56)) (q (ReplayFast.packedGroup 6 0xd042d08a1d020201942d189ce8b571bd450645a393d6286c50a85fb0e06236456c916f140e08c450886f50b450d061a08e528b431c7c5078003184d01962d086f300c9168e506844d193116860808a1b141e16845ca89cf00063c5450f45a18dee2832080c6ef0202034c50786ed00c904064f58a1503fa01344e785a3142617c42d086ed0de2287c1a08a0d01c23dbc1798a11105a2c6c2ed85d90796040471245a193d628542d089ce8b4728544e78da70b4328246b786f11419163628a8f6c8b13034c7b645878d121eda2c1c2af2259160632c8a7a8aff31744ec457d8e4e145a1e7c2f5079d01ee1f3807a87f716041fd4579857e0e122bac7310e3640e40018158841f083c35385e68ae715ec2bb800e8ae324ac28b456f87c61d622b6c5950b2e114462045698d0e1b2c48689888acb05b4095455b8c3200aa2acc69516c5153e25b84b5160e3bd21acc55306b1145e377851689f71a142fb84fa8a7f1c9451b45178dda145a29aca210312289228bca371b12000c069851f227d13ee1af8aee807f13f427d803b807600fa27eca35219a000c4b044fb8a2e28dc7b48517146e1d7c001852f0a5a13ec515873709fa0a0c14486b70caa0dec22144fb8a52288c28b8a370ebe13fc5188f59140e24644cc895b09f62b2446d88e111ca2ef458d87931bda1cdc27e831f0cfa1ac435c86b71bbe3ae45168f61039602cc2eb87b902d60a8c3d583d915c9145e28c8d8889fb000c4b084fd146913fe35084fd901614ba27dc5e90bfe17b43028a31145a28843b58bfa87df1a141f744f797e2049a276c1e70a5d0fde05480a6825f114c724408b811604ba1f5cdb91c15048e01e812282ab000c1fb40dd8e7203720a4c00302a903561f590cc819317ac06a4075800601d2033c0c900cd04d609a8066827704ec03340c18182019a062c0c500cd030e0618066828305040334097812e019a00bc0170291051600b814481e7005c0794015802a0512273ca2d13da28c46d58baf1585113e2278b5e89c7156479744d794be1c7c52844cf95022a3c2a18a70897318bc563443b950240fc4f38ee914e110561af8aba87cb46dc7e08b3a84df1384137401182ce24bc28f80c90502004207bc4c70b22150c07b902886cf0d9c14d87428783215c1f042b19eb20f920bfc6ef08761bb420a811d95661c7c7b380f7800629f2067c0cd05f2013c06780f70de2253c1e08edf20820b9207bc11d05f213cc66a817f05623f6c07b44ad8be23722253c1fd0be23a9224fc0031ec9120e03e82fa80c71de45fc80628877034c53e87250dda2ad220acab50e4a147c53e43cf819a3bea17bc2f7019a42ac20a82e4866b0cd4547434186be287a068c3410a2642ec0684341802e01fc48042db85b6000c0dc90128653285c3918a1e82b326340ac8aac85b71bb4021c2c900850a963928a3c844300f47b6419b8e5229620acc7291501014e35b86b9001d010e40a8a82807b120c01e863304420a940298221007a18d40ac8633009e010c378894f0336186c15284830bd21d9c25c86ed0582155c267422184420b6c241803d0c6618d451c8a5113e20ca43788a4e86530f547a88d471176288c4078f83079d088601e861b0de2129c16d803d0c36295c02184830c6618d40278159129e127c0cd4043808608843b38fa28443010c00982db090610ea021c2db007a18cc30d86350bd20ca41a082a5147227c452b89d523aa0c3c02182210de235021a0c483007a186c1a086f10336127c253c6ed154d10ee528872d14450d0601e84830c6a0d0401e86330906014c37884830876276439689d0887735bc0fb8a24865300f4319861b0c6a05644fc8a41152627743788d6f14cd0b6e376803d0c66120c19482db0876004c241803d0c66186c3788f811b0e12b4582887917e21c9c87a443b8906056425342db82b200f42f486350c36120c26782c502b200f42f486350c36120c26783c300ca00f431a83a70bd2056421d81fd05b63c5c8de44cf94ee27d453c8a83141e07f416d8f168973299c51d89f314d228948b782db1f462832256ca7315fe2a9a253c3c314ed128e39289f483371bc40cd443b8e4a281216dc82d1636200441488a903fa3d440e88ea5080639020cdc483007a18cc0cd82a500a6066c1528483007a186c31a815905b628ac5338a7715262294417880f031214a454242db83360a9401e861b0c6a0b6c5128a0d13e6245c53442db83360a9401e861b09060b6c2518a2c85b700f431a848303360a9416d83d51ea20d064fa872d13d90b6e45d880f1845066e01e861b0c6618d42f4819b149e28e44f88a5704ce07f41ea878e83371d9c01e86330906066c07c861b0c6a17a40ac86c70e620b6c4af891d148228244f7899d148607f440283a906822084411880116362e0c03185d90c8e39a46e74341875207443bc8ded05ae10ec05987fd06810b6e01e86330c3618d40ac82db1f72222c58d818285b700f43198635074e12d443c8bf1094e308c16d880513e5129e01e83a70c3618d42f48a15231e27ea251c72d14f1120e01e861b0859066e01e86350c3618cc0ac86ed0412066c15285291945066e392819a854b1d9c7c4419b94ee28f44fa8a0f13b2066c52840a7814e019a01fcfa5145e1cb453d403d8dda1d9c39b803f00d214b4291853108ba00f400982c10026) (ReplayFast.packedGroup 6 0x2a9c0098f7d058e147401e8abb0c6a293437885ef14e60724127824509e619846ba8aaf1e8e097433e832317c6059445a80a9177a0b2a122ca7313d20124070824503e620e482f424f8c6a0bdc024829e8393072400942098a3e3f120a4c1410635035600180d5049e05241048aba849f000c015824f002509563488cb482930a6406a81490562034c12a8f7c8563000c158414980062ad400980810a0a196c557808f120e0a240a48d748533000c06a8aa705e62ae414c8a1f09aa3df45308b8d0b8e28141cc85fb16bd0bce001801305e6034a14cc003059e1b1c39880d50a0e0dbc197829914c2034c17c8ab88533000c06a8aa71a0a0bcc2e48a4d002628140e08ab90bfa377a06ac0030a0e0dbc1bd8ab905320204363861304120bf417c80d514c10be650f8abb13161c0446d8bbd08f60b2a104c2090b8d0a66001837b157225244c5850706de141428c851505f209b455d8a61143e0a64502837f149a3a7c6d2437f865e322c30888db104e377c5bb8bbd16fe02ec0e18f4d1a0e0e6c78e437b8006004c31782f305590bf60018ab905f2020430984d51efa1c0446d8b770b8e0e6480742f98a0a07ac04742f39ac63df2158c0810533141412ac1e7011d093e317802a846b24fc17380a9170e12f2104c05b124e241c001808f07e21354144828121820c6c0a083b900060ab455c808f02720edc03581e7140a29841d98a4d0c2234620b9c0032025033e24885450b2902060678081156a2aec3348a9d149a2ae40b98a611eda08240498617005508262f4860d140a2e4c50f832f0e022e4446d81c116ee213a0b9cabb0cd22a746308ac700563db2067c08115722ad430580cf153a08d450f8209157619c432d866f1522182c37e88e3114623844008d17093227244a4898b038207a450282bd1a46087c14c8cbb0b3a15a40b984730d3908d655c86fd11b62ef455d832f1a6e08260478f6c819f419c040c081146e033c6c941b58a923222067c45b010228dc3ba8a1f2182033c530851f1b25059626283730789033e51b8321157212cc38088db177a30c416a81c10166033c54e908f027b1cdc03985cd06f618c460940cf946e2ae438088db177a37bc61889c913161e746bf408195722ad40678a9d0bfe020455787751392262c7c48a610dfa236c5bb84b71eb210c450f40cf81022abc3ba8ab90e6e002418f8f95143e117c2e681c1172102063ba8b2b0c8a010a031c0190b6501861c68654805f172460485c7121e0ef41d98081110a16ca009c0cf005e18b42e4806300c2004c2f1813c80c328140da8ab5019e00bc31682db057a17240e085c707660ef40308da7143e0fa40b241b5807a018e01780cf1b4e0d92017c0cf005e287c377806309de06d401e8633157601661978a9d154e28142f881d100b22dd4410839910022c6c253898500820f2c21241b5819e018c2778a9d0dde2a9c50285f1005e287c55a82bd049d018e377806115222984553802f036a2aec01e8ab5140a0af454e85f1143e07444e48949131646f40fe8b330752087c0318803114615a20dac73106c900be37786f1005d053628b80131ed900be017804d1eda004c09ecd930a2d013617c80d31efa03345f78ede805f29cc5028aa703fa2a740678061152201344f481a101c204f4069802f157608d43348ab5029a122c25284a1197e06d41a882fd05e506d618a83171efa095409f800e829b18cc06984ef1c96109c0409019090a1694372402f819e13bc5538061007a004c017831f221d04f60da89e8819f08243788a4d140a04f40678a1f056200f455d814d0c12074402c88211636035455381fd20bd053616d813d05622a740678a1f140a1bc401e8abb14e629343778dad154e070448285fd03fa0f540a680588563018409e80cf143e281427986f1152229345398ab505b6183c24c82bd0dde2a9c0fe83d5049e2a7415885cd011e0e646c389ca8563281415e860f0382241410f86510ffe19f44688d22829b194445c8820827b1bc4030814d1522293455a86ef027a2a9a127c1fd03a212b470641658a2e0c4c2d1414d807a0d9205aca9117c22ad2030ca05016a29340a686ef154e17f403080cf13d21bc40b24061943e05340308ab50dde2a9c1ce8627153a28140e880b5149a17f4275803d15760cbc2568b750ffa22d42538403130905363778061156a00f42c440718a2a0ab2030c061153a053416d80710b19059653980e107aa07f474c414d85b6018454e836500e31da449982b080c30b6c32280b5149a2814307804f0b2225244c5866915761da41358737039a145c18f8a1f057a074449d882110362ef458a880115b220cc41f806117da087c4f484f90de20c4c5398c5b03ea07e41bf80d901ca064c08c8ae50f0a05943f0880d068e34bc136814d049e01c205ac0b50eda2ad42da8a9d0ed23f1205ac6ef0b6a02d4319906904d610b416045b58c5a02d431686ef154e28143b68ab5057a17dc2e38da70b920e6453081c103fa087c6bf87fc8b67194432a8481088513d63768d931eda00fc3b48f88816b13d437687190b622ec40e685170e4e02d22d8c6ef0b62145406945b18dda3db22d1c3211781168634f865080bf16f437d8d7d0bda017c5534341925e0d0c49781eb05ce24bc0f584c30b990406497851f03d60e542e6406593d6040450d8065142a))))) (q (q (q (ReplayFast.packedGroup 6 0x9a405f414d82fe013409186ed002606f419386ed0026013419986ed00260d7c378804d029a22644e1843b020f0c7c083414d809a1bb40098725141e1c9c0a641bd8de21bb4009831904d607dc28b417f8de2013437680131f221bb4009804d02460c9c3768013009a0a941108039037a05fc37680130d0a01341fe87251b6229da1fec6ed009a18bc1fe8f6c8073013437680130dde00e2110c04d0dda004c37886ef0442128a25cc1e1017d128e0bf867700720d7c7c884a30d0a07f44a88f0d198a23ec45b906e84431bb40268220895b174c79585c283b314e417d41238a521bb40268f6c806700cc09181d88953048c0198568894f00cc091856c894b048c019854e893f00cc09185868547048c151441f8246107a23dc123006638b214ec03302460a7222dc12300661a72218c123180110b601981231de506c60198123036109660918258812300cc091809087e300cc0918560822b048c0198114808b048c0198044810f00cc091808687db00cc09184d887d7048c1f543e98246373a1e3c03302460fb21e2c0330246162a1d9c033024626221cec12300663d721cdc033024633da1c6c1230066157a0e2c0330246071219bc123066d0ae6019812305710dfe01981230f390dee09180331dad0dbe091899286cb048c4d9434d8066048c70042fd8066048c70842f98066360a179c0330246363a16dc0330246390a164c033189909a60198ae4842300cc0918ace83cf00cc09187ae83c3048c01987aa837300cc0918788830b00cc09187a480df00cc091806e82af048c3c3414982461e9a02bc12300ad037609187a281af048c57540bf824630b2047c123164901c60918ad2809b01c4026407586ea193a026c6f10dde01d404786ed0a3e004c02680dc811f06e40a486f10dde01d40478da70dda004c05f8e810ee63f346a580d6817f1bbc37886ed00ea023c0a48639017e0cd4376871b0025052637886ef00ea023c6d386ed0026147c66b8149234a19a424f41498de21bbc03a8f7d05b61bb428f892b0a2e097413480131e8e19542d68ae306ea0c8c2878211030a089c8df80a7018a037638d8334811f055c0a480dd0de21bbc03a86ed0026023c0e081eb03c2171c313870d20c613140548c9d10360b5a0f0c15701ba023c14482810dda004c0f0831b0af9078637886ef00ea03741dc8157011e079c0f081eb0dda05042b841578de21bbc7be807482931bc437780751efa037404786ed03ce07ac14081e105122b8c0a4857081bb055c33e81b90dda004c37886ef0e362a945388a9b149603745908ff282af0b2432782c902ae0bcc7f486f10dde01d473c8e0912ca1c2438686e085e7193c3288e7904fe1b9c38386e4859306e437680130aea40420abc1b91d021bc47e682c902ad035e7b780d685931bb4009854d0dde0f1c47e88a3196605fa163c2c709f907e60fc820513f509967ac82c8806f27cc3068a6c806700dc01986ef12ed04de64d880111c22552069c4db1cf900ce01988d915b204da019c0331c6d00de4c18b95026d00d63288265069900ce01986f112cd00ce01a896b006600dc17980d309a6223c418813685e7260c01a896b05e61c7c4c342f39b7e17b44b985f912be17cc4bf82f313161d7469542f796e6079c49742f3806a1c944b540d38aae1bb40094035806a260c01980371e7500d62e880d30a2a000c4c582f311162c6c01a897f007a1c6c4c34035806a00dc34285de85e7000c4c5896f0a9a00cc01b84d0859700fc163c9610e5a2a02160c71f0bae29e2158c36d062a0c5c0e48b10855b113450841fb8bd2171c55e41c984ca097409d8131086e01aa0b2ca7d007a29fa091c1fb138207240b28123055a147c4d442ad83f60ab44e0412383f6270409180d313520ab637687251391048e0fd81228533355c3a141fb83f60a641b7872d13310a660fd8727133107ee14c8f0703f50a6614c8bbe826b04d4035429991460d7c4e4836f0dea269414c82310e3e271214cc9ad0a864582127cb5703ca3dca123c4590c9d072637689c8834f307437e41658e362712017c5c90bc613542e38c09005e24bc86941238dde2702083c7690e6d02d6327865108b20a0c035405f80be17fc55a4027834e165a009c013016a009c12740b58246041c1b280130c5e02d43b480728247041c54e80b500261bbc06981230c6a2ad43348abb04d60b02091ca9d0dde2a9c08386f114e6072453080b50026048c0de83fd20d1048e52685ef07aa27a402480e1188e3a648258886820f041c27a80b4820f145405ac6ef02460a6455a8a9100262a9c3788a73016a2a7431784b90b8e29341cc85f51a2a219c45080d5048d02d63788aa705322ad400982150bd60ab40138a4d02ca29cc1ea8ab5152212644c589c91506361c05a818919f606640d0888b0d121a1c08342ad8532419a091c6f102450a6601e824f82ca3db205aca911506361c0c48ce90169048e1b280130dde048a123ca9118f62a0a122c7311ed90186124806084130eb46dd83e083b31bf446d8b77160e2d7c7348ef282cb000c06a8a9d02ca2ad410482ac82cb0ab4377852102ca000c7be85150392000c01e801309de2a441638abb0c6a1bc453980bf13d2038425481a1146e16a450f851b06a23b8c61c84c5076205040ec91bf048e07cc0208c5505e1059600180d5153a) (q (ReplayFast.packedGroup 6 0x149c7b9852b1f5a0ee411440fb91b22b6417788e50f26236c5de831f1f2a0e0c16a84bd089603ec0a7829089a31c6c75d8a50886329f42368a811f06289c02d8f81141d093e52884d114f2093c53e85290861093e01c8a7f09d22b0c46c8ad909922a0c27a86f514c613ec513805b18ba45bc50789d9049e27d227dc67d0cfe29ec27cc65104ba3dca27ac03914fe17cc56188e1163632d44fa8529150219a4279c09514ed13be37a8a62899300e453f8ac311b22b645b785f306be1a1400e8b6d05de02bc2648a6289a31344528447988f22a02268cebb18c229dc23cc66908db11e453e443188f22a0220bcbf11d120f5460684d10d0e10c21f7ca8306171d7c18543579e8e14ba0d8c1b114790c2e0be8bb1055f283c02d8a2684e300e453f85f30dee29e2114cdcb0b650726157818f090e003a09ac26304ba072400784351d1e04d210bc6f314f106ce01c8a7f0c2217ec3038a3d14f2318453b41b194f2318403b415782ae1f9a0bac4f102e905b6422845f1f2904b6072836481ef0d7410840af8be60fba04dc2f50c6208a2030c2b7007229fc56188d915b2238458d85f3038224a40308099015e02ac23689d9147a0af44fa82b311b22b644708b1b007229fc2f989290bb2175c0f983dd082e18c407b8a7680c317642eb81b31e9e0d9202dc35309da236c5de8c3103820c8416a88e50f26238458d883500b60c141c183811cea27d415b872b007606c453b85c90b9a17a430c863114f228f404d80610615026e0a7816d013604b43ed87d7030a127c5b141b1829e0c8449481b104e20c2c0b6809b025a1f5415141b19252201c151405b94fa0c84182835706a613b446d88d911ca016c25e8bbd15b21e4c61882d51646316c40483810016085c04c80fb03610d5e01c8a7f0e023a8447242778da609ec22880d682cb000405782a303ad016e51388db11ca1e4c46c8ad9177a0c8401c8a7f0d8e059416186f304ee29e453a8353097a0aa4729854b1012016c1c04277944e1c84540876b09fe1cac53d4165944e1c8454081650e4e29d4541876b09fe00ea0b2ca2702ca00e453f84c70e02289c19086c711b623644728bbd15b21e4c61882d51bea0d4c5918c5b10120e0472f8217001602640d8c0e9057e205c3e44165807229fc19082cf06a624a4531870106ae236c46c88e5177a2b645f8879318620b545918381038238d40f981b3042e002c15989f5036209dc0b2447988f22582276c0391b3113ae22984b485cb00e453f81e919520b9226ec0e705de05ec5ad44d98e022ada26acf871466000c3968a7e89a70cf442244bf81ae1c7c49444bd91ca1e4c46c8ad906ba02341c144a38d9a127c0b8c38102e20e1a23cc7311eda26343b286a105fd10ee6408a508523035c14843fd89da17220afc15f035d0fb609d8316879f19ac06b437b837221da1b5c49b00ae21da1a5c3930b8d0d161ad81e08673164c1c34123824628ea042c085151505fe05980bb02fd0cd623a88608667115447a42cd8a6224bc28f8f951dfa0b32031c531125e147c12d806282eb012c17a8175079d0c9e7e486fe8633181c0e88b8485ff3db40ac807d1e3615ba17bc49f1db10ba60f082a2854b241423c42879fbe29e2135cf8914a101f63988f6d02b225841b6836b001e1adc230871f06a224a438e8f6b00721bcc37a874914fe29e45318e5313ea09ac53b8287023a2b0c03e88db11b2239426b8b7715b21e4c17782ed06623c9407280e70406081417e42878c5640f4327407d8e3e1cc47b5871d12520d447b6896106da0dac0078461007229fc3798a790dea298c1358a771ca627d456188db11b223945de8ad90f260bbc17683310602039c101820500fa084450787f1065e3ada135c5ed0dfe238446c8b1b15b20bbc176839b01ce081420681b9119619a434d416782ce0d1417142218292398a10cc19f03320fb20eac63105ed0606066892f0e6a055617a82e881ef0dec15140d1851624ba042c0f714d901fe1bd84dc80fb03340ea405b80de206415f405998121732027c199078901365078db7144d00ae28f817300b6147c0278f7d000601fc12e848305120134328867d005606fc0f985e500b21c6c8308ab680b32ae454e8c3d154d00ae03f813f1efa09740018edd09061944026851f009e0ce414382890a2a062c1a8807d014e130406280850dee055401582131cde09dc03290010e360162042c0030df20cd42d0871b010101fe03f8085031e47a2027c13f009a013c88f405b95c609747be404f809e016c2e3802b027e3df4027805b0b8e156c26282210316060428a86f71b4a2f7c068405b827e3df40c5805b0772241c05340d1897e3694281404f827e063c7be82210982130c2e3802b0c2e03442ad804f05fe2b6a068c13f0986171c26085211e7e03442f08218844314743e881eb1a4a1e34261855b0b9507de5468a6f2016150c0018a7e839b34f41b285d680731bb402680391ed900f621b864e807300f402686ed00261c9453e86f114c61bbc53c80391c72361c342892906be33140ee88fb07b60f74415839a837b29e40b2cc23147905361a58a64824733c44eb4107865a1fda01cc6ed0026048c02683270072053402686ed00261bc437d81bd14c60d7c2d8876902ca073450784fb13ea352c4ec8107138507360e685b0837b1bb4392801282ff) (ReplayFast.packedGroup 6 0x10442a584a90b820a5422d4031801a2a047eb8531127e00e453f834100ee29dc5b381c105cd00360928a79001a283c01c8a7f006201f42fd85ed03ae27d203ec0310d8e1cc47b686f514c6006c53a803914fe1c0446c8bf1024e049453c8ad90552238458d88db11520034507871d0e362d540f0806f0fde2144464869b022e2db42ec840d17c627d45c68a770cea04bc256830b075500c616087311eda1bd4531801b14ea00e453f870111b22fc4093812514f22b6415488e11636200403e800d141e24a453e87770be619a43ac8b5514ee15040f08ca5197206f426582590f2e00c45d38c9b13e90b063988f6d0dea298c01c8a7f0e02238458d812514f20034507898d0cfa1a8408b8a7d13ea17cc3348be314ee2e9c51e422381ae31aa0ebcb8d14ed04be0f088710422006c53a803914fe1c0447188a311b62ddc58286751b1a009c0cf84be824b1cc43798f6c801b00e453f801b14ea1c0447188a311b22b644708b1b065e2e443988f6d0e3a1c6c494827b001a04bc51e812503ae12f410b85f90552061403788951192158c5f1869b0cde12a20ebc00d007229fc00d8a750e0204bc51e8125065e2e4413d88e31146236456c871b1252129c1548222824b00e453f801b14ea1c0447188a30e623db424685950dea152c531400d865e00e453f801b14ea2e4438088db04f623943c988e31146238458d8bbd0e623db44c6867d0d621a840298a7914fa05ac33485f30f720b042ec800d024a07843f781fd03ad04be197803914fe006c53a8b910e02236c13d8bbd05aa23943c988d915b22ddc3988f6d12c224a41be812f06a20db47e58107070221f44d581991a9e0bb46438461001a0bf40f08da8825f1cc47b684ef131a258401c8a7f003629d43808c57059e19443278135065e2e4413d88e3114623645f88ad903821cc47b68929193e1bcc7718a7902960aa41c685410a961d640f08777017e04bc3398a511d8629da1c6c5950996118c253437d931a3c6c4b043339506211453e803914fe0ccc4ec81a513ea18343828a83066627640d289f511b22b641b4d16f042d0cce4228a7d00360ccc4fa81e908d50cce00d8a75007229fc1a98bb4844b1834112433188ca068a185c44b0ce619ac5408a7d127e211217fc42d16bd0b960cc817707050b36582802700620df411242af819a42aa016c01b14ea02a4066802d13b10a1e25583aa84e30c5412e892e848b1a8442282471f29088e10b8a82836700e453f81b30bda13cc4fa41b18a821cfc1b441a38ac6061444a41958d0e0eca08ac1350c9d02b629982cc80c300e453f8a7d19a21bf456181b08037065454180ad007229fc21886ff11b22b645b788e11636018426386c70b220d7c177811514f21324154801b09c205e451e85590719065637a806082f70974297415783ca14ba06fc19501be040a08ac6f700c102b6030827108610186218803914fe045450780ad14ee018430685f3050e27d2030c115141e055c54080ad14ee00e453f806101ff14bc0bd8b5e815b02b43358430815b00e453f806114c610c436381a300ee1bf4472879311b22fc4470880111b62ddc53b811502ae2a04111859112523c942978e49096e09b41d080d701ba1f8c3df824513ea0af41c2858f015a03fc15c8224848b236c5bb806114c612dc054815715020454507852f0a5a236456c824503ca43ac4b48c5b144d091629784b7068602a40aa421b8732086a0d1c115141e055c540803914fe01842978e4902f70e647d64115807229fc03082230862298c38088db16ee23943c98f2511b22b645b788e11a2e055c540805b144e16441778f4f16260bb40bd844b1e4e3e541228d2f0fc2068c39b875f15063ca408a81e113ea0adc34683fd0bd21b4a122c03914fe10c402d8a2702ae2a040bd870111ca1e4c1118385057a27d41228a830e4629ec0d183330a5d09160ab830b1501068e3358a7682f7018401c8a7f0862298c38088db177a23943c982231012236456c8b131e9e2ddc7928b6f02ae2a042c8892901ae1f8c0d18385078a3ca41f74157844600e453f8061086212cc2c889290e02236c46c88e516ee2b643c98f25066205ec50782ef025e10ec7e581571a5d05ee0bd803914fe01842188701048a23943c988e11002236c5bb8223055e27d415e8dab096e0c7c05482e70597070410f81fd042d0abe01c8a7f00c210c4531870111b22b643348a7704460b9417a8b1313b105ee122803914fe05ec218422388620b2c5408223055e10c4363803905961dbc53f82ff02f717cc10b417782ee05ec26642ff85962a0421882af0d8e00e43b78a7f00c21c04724839905fe283c3798a7911c220042e681c103d23c144fa42ff9596263a165c2af0ebe0d7c54142af85962a0417f852f067e0d0c15742ff85961cdc54042cb8e62018401c8a7f0862298c38088d917e2238458d86c70b2224a432d8a7b1c9225841cc8f6d0e360bfc379867d00a607ec53c8b6d02d60d6c2ec8b5507e20962148cb7719b612dc022832b07d1093e3328663017d01861658a8108da134454186f514c6085c01c8a7f049e28f41488a0f05962a04197860b0dfe12f446d8bbd18ee377c46c8ad911c22c6c68b84d10b2224a420b82a907e2123c34380610da50b2e2948a50852329441488a770a5211e2148c4d1150605f4165815914a2))) (q (ReplayFast.packedGroup 6 0x34147c184df1e2614c429983b9015a03b4053813b02c6046c08c8bdf047606a20cac0a909862d4a0c3c0390d8e2aec29480808063000c018404f833e013a063c1bb018d05c62ca841d0b2d05b61e581dc825f299c63d8a40824b1164329410580a616ba07ac169069d028e4f98a3b082229b203ed17d14c901de0cc83630705016e1e28387043a0cac25c402d8a2e28ca009c0131571006e19f825d01e90036018800d150200b450784ed11b62ef401c801b00b6289c03b8a7700fa1dd4051873680fb00b4507805b144e01dc53b800d150213b446d8bbd00fa028e18f8f9505a607046ac407d8062010c0168a0f00b6289c03b8a7700fa09740068a8109da236c5bb8737125e294474584b5120a0e6431585c680fb00345408031008600b450784ed11b62ef401c801b0caa1944240890f0b9a171c0e082d3063e1cdc36a877480ef006c01c8a7f005a283c0068a8109da236c5de803100b6289c49485bd0a7a01f43ba8077014609ac0e58032814700e4018801b0eea00b4507800d150213b466688da80fb00b4507800d150213b446d8bbd0a7a01f451e803100862ddc02d8a27020a112c6c68f9514a224bc12e80a3024a00c400d8a75007229fc26d84f11b0e32944ec4125805a283c01c8a7f0062010c19385a1036629e2051c031008600b4507805b144e09740e081d101450416363801b14ea00b4507800d09da238c45188e50f2600c454180930e4624a41f44093820e1cfc743407d80622a0c391800d150200b450784ed11ca1e4c47188a311b62ddc01c801b14ea016c5138929160a29447c487750d8e024c1d2892f04da01f2051c0f513e9024e018801b00720034540892914fe29d40168a0f09da236c4548b7711c2219c5418723160a294402d8a271f121dd4363860511ca1e4c47188a311b22b642e181d300fa124c67087b10b2a10244ec8a630796137c0d8407d87d219e4083819f11860d8c1b0894300dd00c601c8a7f005a283c02d8a2700fa29f40068a810dea298c7c58a51048a29ec0188a7709da23645f88ad911c22c6c46d8bbd16ee24a47a783c7042d01f60188a770cb200c453b803914fe17fc39c800d005a283c27688e50f26238c45188e11636006c53a805b12521fac3f686f314f20a8c1968107033e1ee41c384a30da2175c1b7859880631ce40168a0f00b6289c0068a810062191412287eb0fda29f410b803914fe006c53a85f300fa27d40518499147a0254318809314a1028e01c8a7f0be613b447188a311c22c6c00d8a75014616542ce82b70332084424f8794814700e453f85f309da238c45188e11a2e006c53a81950da501f60168a0f09da23943c988e31146238458d8d1711b62ef401c8a7f003629d4494877900fa0cb405f8497032a3b6203ec2bd0be61ee41c38171033e0be417b4031801a2a040168a0f09da23943c988d917e2238458d88db177a2ddc01c8a7f003629d402d8a27125229ec3798a79006227d43bc85fb1fca01f453e8f8b108a294437a831f1cd2298c1698b0705560b940e182fc80fb13b44708b1b1fb900c63798a79001a2a040168a0f09da236c5de803914fe016c513806114fa17cc0184061908a05b4315831f1aa500c653d86f314f200b450784ed11c22c6c46d8b77007229fc4948b1715d2197c0188a51040619747348dff017e041413440318cfe003454084ed11c22c6c58b88e31146345c00d8a751252075451e849907a608642ce402d801a2a0401c8a7f0062018401689f50e022384400807d14fa0af430680a30596020a051c061005a27d401c8a7f0e02236456c8369144d01f6030800d15021d747ac804d973200ea016c03914fe00b4528870111b62ddc026807d096901360308031001a2a04167835106a60d6c1ae804d144e0cf404181e90146134c6e640a3944e1ce40068a810c8a0ac413187ed13561184108407d807229fc0168a51003629d438088e50f26236456c806100620034540892905de036403e831f067a24fc1c1838100763e9422581930342067c7ac89d90eba0bd46a28a7d147a0aec1d3822080fb00b452880610e720034540807d144e0ccc53b803b1eb21d7453e803914fe006c53a870111b22b6417782ed11ca1e4c018892921562764180866d0342036c37b838314f20c94101842c80fb00e453f802d14a2006c53a870111ca1e4c46d8b770062003454082cf12520c1404190ab03d2276453b81a11b1a0e0c1c28275066e054c6534061806200e453f801b14ea00b4528800d150224a454182c304ca0cf404187750d8e1c0446d88e311ca329c5bb88a30f2612d41cc835f00c242ac0f489d914ee068405b8ca5160a36342ce8383070a154413a822280c32a0c1af8043058600e453f89f51ca629e410682fb19c6312a018c0a9007229fc0168ca714a100b601c8a7f0062033438088e3177200b403086f506010186018800d150224bc1618043002209740514031801a2a0449785310a6600c416180431a7e1f4412e8187028a16ca018c00d15020d0453b8fd714fa16040068a81125e00e453f8031144e020c69f86f303ca0d4453c8e5313e900c6322800d15023f5c37a8a6300c2236456c857f007229fc00d8a75001a2a047eb806111c6228c64f88e11002345c1a0807714fa1ce4497826d0a6224fc53b892902aa27d40188399098a13c451e83a51966) (q (ReplayFast.packedGroup 6 0x23c01c8003001a1c7c55b8f6d00561ac4552867d0d420474163805100ba280c35c8019042616f448480d5197e23bc0a3823f0482042c8bd40d5872e00e4001800d0e3e3db401586b1154a2adc350811d0be60e641da80c196be135a047c38900063db4163802b00a60db437a808f03220584060408f8072000c006871f14e23db401586b1154a2adc350811d0be619f44a2854118d233ec61e88d907ba023c64140c580063db401582c700a60db418b81310dea03060358003001a1c7c7b6802b0d622a940608891075e0e5a060c0390006003438f8f6d00561ac45528ab70d4204742f9867d187611f2028c0031eda00ac163805306da193418a8039086e00ac00c85bd0006003438f8f6d0d622a9455b86a1023a17cc35c867d058e0c7c65f8909143a07c45618c3d11b623840f98bbd16360b4c23e8cc10dea051c448402b8072000c006871f156e3db40628a9b005617b43798aa4805700e4001800d0e3e2adc37e80031eda0b1c02880c10ca2098c1fd83e30c9e11fc126836d02d6003438f8a710e9610dc0158541018a2a6c4a288db11b22ef456c8bf101fa13343798cdf11622a9450e831f05a6072c154812c8183193c001805108fe3052045c00301a900ae001802b058e01d608a865080a300e4001800d0e3e031454d8f6d01821bd43ac80d511b22fc456c88e116360b1c328802b0c9e04d418b831f156e1bcc55285ed14e225147b58645097a0aa4028874b099e1ddc07e8b550d8e09640dc89571879014601c8003001a1c7c7b680c10de62a940628a9b0dea1d6406a88d915b20b1c15486510056193c09a8317063e12f453888e116362fc447287930116236c5bb8ab70bda098c1098249128a1d9408e805100ea0bc410184f909ae3634646836507b612dc058866d012101d601c88e5156e2a6c2f68a71128a039403a82eb178e1ecc1b2408b8072003438f8ab70bda25147b682ed05de080c10280e701ca04b40e680fd1daa1d9408e86870115030601c865100060b1c015864f026a098c006871f1eda031454d8ab706a20db4007843d086a08a437a86f314e22a942f68b4b05de2c4c06c80c113cd035601c800d0e3e1362062c0031eda1bd400182c70ca200ac3278135018a115c60780030c9e031422b82c7072608a4487847501aa1942062c0030c9e0b1c32882631eda03141b6800f086a10f4114847501ab00ac09a803906a2003438f8ab71eda1bcc3a48aa51fc6047456188d915b20bbc81f80d90183030405340c58072000c006871f156e3db416386510056193c09a86f3154a17342e38317038217a418f8ddf0dfe287446c8cbf03d20b7c56c84371406391405340758072238458d81c114e22a6c55b894501ce03844f382eb178e06741ed83d5025a07140e58a03143a012c17a823c80871a6c01ac1b9119500ae0018c57058d000e0768039006a000c01580750e36004c22080d5153a017c5c78541219a0c7418b8edd04c60dcc2828573072e193c0408a73079619f434f8cfb154d00d60158b8f0392254a015c003219a00ac01a8317063608ac12e80f50086031207ac18f0316144c3f280a6808700e400190cd006a0c6c12e822b0a0a1d2c7be8317054e1c6c00980d50102298454e86c700be1bf45af88db11c60e9c1d48b77114612dc33a80a9014e062c0078461087e1b7463f40358056000c86680351fce32fa01ac003219a00ac62b8003006a1c6c8668013063e03d406a811b1dba2a74054835100be246c05340358072000c55b802b219a010c65f833b0872147401a8a5f0a260314653818d07ed010e0158003219a10540218c5700722adc05380d918dd010e3aa830d0ca100ae00190cd008610e421f864d063a0c6c5a483510b060c7c65f800f005605a407a82270202029c054811b0e3628747038a5e8237000c00980d5143e2a7402f8eb88203000c86691bf020200e40f98ab715762e5478b41018e36004c50f870111b22e4456c8af68087144c01c8003219a40d424383e50a0a3df40e4831d04c615cc0f68261014e02a4021871b045903b6287864f0006433407681410a1e04fc8e78003219a03b40a0850f0272121408040ed8a1e000c67f90cc818b01d400190cd018a05042878b3a818b000c8668c57007201d455b80ed087e2e7c2898a710a82159c5478ca513ce031464880a6818b031402140ed8006433478d800e80eb000c866844102da04fc03a8039000643340b6811b0a1a03b42208ab7119a1bf44708b1b030e145452f8b5f07320b7463883f91549061e01c8003156e233437e88d917e22acc5388a8f205632ec2658a4b0796242c1d88ba482db03b453884410006433455d8b8f030e063c2b58a8f062e0dcc32783970cfa05b20c3cb8f0006433466788ab081503b622080ed171e45142b940ed8882000c8668139027e046c03a80ec823704fc09c8441206a45140358433001d03b601c8ab3000611048668abb156e2a6c46686fd11c22c6c07681019216117c81a806a81db0f2c1f988f31549010e01c8a5f19522ada00dcabb030e2ad44f4801301da2a740808a1f02c6236c5de811b01520c6416b8a050382147c497801b0085058e380801282372aec4f4892f0a3e3c4c22a8042820303b454e8f8300263f6c19e82af0a3e0e641ca8d7d20e207045c040ed9f0603b419e810081db004c50f81950072) (ReplayFast.packedGroup 6 0x3d4564823d91c6228c11dc6cb0b2902c656488e31146238458d85ed194e2d7c1d081b507be080442b80b1054508061ef885910be0b2410081b8823b00c408e8231031e006450c80651bc5063e1bb803080cb00c4032801906ed04de0058fc282431a445b140658006019450880310ebe2ec408ec72d140d013e2e385cd0c62241200fc4991db21b4c15b801f07a604742a481e70f36167402781a108a63a4200fc49922ee3b64207840908a6007c2ce411d8932166c6e0804e80cb00c40328a09142a063c07a870511b22fc40c485aa80cb04740c780f51432019409089eb008228540fe8136824300c411d80f5009618c44e781a10e0a23644718bf111461bd42c88a0d055a03f41c8859a80cb0474018818f01ea0194382804b11c6273c45181a10dea2f2c506411d8062063c07a823b047a1c1403286310dea238c45188d917e2164450682ad01fa04841e58a0b084613c42458c35139d01960c780f50b221c1446c8bf107fe16f450a803100ca283415680fd07b604742788bc3139d04765068591055a03d438288e3114623645f88a0b023a329c63c8b5f1d0e113c07c823f9c6a1f0a032c4e500c908f60c780f5047608f437f818f142a23844008a1913d60af44f585cd03823c0a11ec5910c6239cc22e8428847703d41cc83bf16be282a116c4510da501d662b80748453141c29b40178a0e005a00ac507002905162838144844f141c22442198a0e111a10bc507088505062838584801b0504006420d8a1600320fdc525001907de287800c83e7143400641398272003209fc13f001907c628f800c83db148c00641dd8af600320ebc5190019075621f800c83a715dc00641cd888200320d8c439001904460d883c6808b0114703407d822201f2011c02304ed0726273802c825b039c09641a9837626120bfc62b03510086010817e8387008c23d41bf804a10b20dec0690fa101ee26d807a806f00dc085405f80be004a0cbc197020104460888134837735f400941b3971604c20d8c8f10261067655f8100831f2b0407a418d9eb2000a0c5c5130019061e393802c807300e426a4133807204ca0b9c03903ed05b601c914c810300e40404165807207ea044c0390111058601c8f8482b300e4868414780720c0a09dc039140104d601c8a8c826300e44a0412980721dd208ec0390a01046e01c8aaa822f00e4558411580722922085c03914dd040601c8a5c81eb00e450d40ed8072279206ac0390df1031601c8642818300e4551409f807218ea045c0391531014601c8abc80330064001402b84f215e200cc845003209143508169114d00663ae86a10e6e091c49f4003800605cc0ac40038072027c001800d0e3e3db401586b1058e014c1b6805115361a8408e8aa50cfa2adc00c808b062e0c54098825d00d60edc2e681e9060d022e01c8003001a1c7c04f8f6d00561ac40288a9b154a2adc350811d0be6022c1cc83b90181022e001800d0e3e3db40288a9b0dea173401c8003001a1c7c50e8f6d00561ac4552867d156e03145018117011503160e080390006003438f8ab700563db43588aa50d4204742f987030072000c006871f14e22adc7b6802b0d62014c0288a9b154a1a8408e85f302d619f44a288db11c22ef458d82d70bae031444880b3012a297a00cc0390006003438f831f1eda00ac35c809f00321ac4109805115362a9455b86a1023a17cc33e80d5143a03b4484805d1bbe280c0e08631028d03b601c8003001a1c7c7b6802b0d622a9455b86a1023a17cc33e8b6d0dea224206ac039013e000c006871f058e00ac7b6805115361ac45528ab70d4204742f9867d197e0edc21b8e7116d903162ec85d71a7a08141b2409f8072000c1638f6d0056014c1b6809f236e025c006871f0d622a9455b86a1023a17cc0b5867d128a1bd453880c501b21c0c47088d916362b642eb8d3d1d960d92062c03900060b1c006871f1eda00ac029836d013e0c5c18f91b70d62014454d8aa5156e1a8408e85f3014e02a475c8a1d00ce0b7c24a84d6813f000c1638f6d0056014c09d803900063db401586b7058e003438f86b100a60db40288a9b19fe243c69c831f154a2adc350811d0be617340e081e3112d01460288003058e3db4015805306da34e41f680d5062a097432680c480a300e406a805100063db401586a10d6216f431d83ff001a1c7c5528ab7023a17cc029816b0cfa251416386f514e22b2461e8b6d11b6238446c8203040a04b41ee8d1716362fc40e681e101da287465f844b0052027a076c0390fde000c7b6802b0d420474006871f156e2b2446d8bbd0d622a9418f85bd0c7a08542f9894505a614f40b28eb8813f22a41028203011e04b41ee83db0372078442a88770fde126c8bb82a3095a04a41d580b1013d035601c80031eda00ac006871f0d622a9455b86a1023a17cc33e83cb08fa2c6c47080390dfa2ada028c0031eda0b1c015805306da014406a8d3907d9035618f805100060b1c7b6802b00a6035409d83110072000c7b6802b0d420474006871f0d622a9433e8ab718d2017461e88db140607cc5de81bf0382076c1698a1c81ab000c1638f6d0056014c1b691b7012e1bd401c8003001a1c7c7b6802b0d622a9455b86a1023a17cc029816b0cfa25145388c6911c22c6c047c0c90399014600182c700a2195481a80c50622)))) (q (q (ReplayFast.packedGroup 6 0x34408f8237084d048e29480070e02238458d80eb1f160194018808501ea150c2a4854514ce1bcc53480c90bfe1c04336892502130784472879311c6228c151866b0952041c0cf832d079a3c8207aced5006102260758f8b006214a40448115026a042c08b8d0d05ed022607a852901d63e2c0188ed50112290465d8a96811303d4003852901d63e2c04486ff11b62ef48b580311daa1ca40328109147632ec53641098dfe236c5de853d11c6228c46c8bf115b2238458d8f8b00621cc401480f3021232ec3798a4302333d3c072823b011d04265238dc107d103d6003852901d63e2c04486ff11b62ef48b580311daa238c45188e110ce345c03280850a8615240978a3b0a7a12642ce819f0de629a400f83cf093d03ce0cf8bca81d7027c29482c3010214c47ca81f1125e1ca4557825d1e8e120c1ba40cd91c6228c0d0884d0486088c2cd40a58e5207c2051c73504e1027e0f882c3059501e63928012801b003409f837480e314a403840678e5a00fa020c0d701ed001e7d08006802f12342a2859a80231c1446c8bf10e4a293453983d10aaa132a003c181000e004400b80cd09e20d0417382af0382312c0338fd70a5214cc26283990dea04cc01880410e5a2d9c515404182661c14470880105620c6c0d580a502322d9c0208a9713f245741124067802e0abc00880cd06820b9c6258fa3030214a40f8892f0a6614c409481410b422f5c38288d915b21c941174063895e2f1435b8652802f0d044978109002214a41a0892f03e2060405480171fae1bcc02486f500a21c144718bb90e5a1cba024c2b100a63d1a00bc0111f46018c03384c1098602a41a081f10a52001c0c08129002e1bdc1f383c300f2012402086d9084901e602f85ed150e31f44ef40498dfe238c5dc8ed50e4a2f644f44011800e060400880311fae0d042948049019a13c40ba8f37038213141cc813316ce0f22024c07900221bd4008852901520d047eb803103021bcc028870511c62ee48228ed50092196407a404993c20d245354011800e060400880cd09e20abc79b8341038207c426283990e4a012203dc3511b6e0c4a008c01101e5012654e81bb16cd00460038529009207c416e803b098607c429880ad00220584033863707ce01ec2508219072d01260c087010a5223644718ad9114607c4024814d05e2048a024c52903e20b742608531000e02b4008806702c218dc02480d480e30b0c040404981d60b042508218804b1c947df400783020d040388fd7011214a449780490dea1c1447188a311b22b64066815503e21bcc0128ec90d92458c63d8006804b24bc0248f37038201c404f86f303020d047eb80890a521bd438288e31146236456c88e11636345c066815501f2018c136853303e20ac46ad88e7037a003c1a8814508c2025c0c18b67004a3b5417681f9094e150c2a482f30145012607980710dea0122038c92f013e3e8c298853303e214a40948071019a050439282ca8283356c12e81bd090640640a2821705a901c603880f3868204244974071813e03cc0318067071202a4294834103e2060437b870111c6228c76a807102471c943e5859681e7018c03380178a5207c40a0892f0a663e8c0948123035e0d0413e80f306e2005c0c8412386ea193c328843d04ae003a04fc16d0dea0d040b68fd7013e033449785310a5212c4044853303e2060438288d917e22b9c01d81bd1a7e2f9c200836d0e9a1d3c0a2822709120f2c07e8ea6813f01e40b686f502da01260c083411fae0224294870511c6228c46c8ad9009207c404f8207029a05c42a18122813f3f5c1a08533125e07c405688e70022019c3798161013e084c120827f063636dc1b6814482db07c4392881480f301e401d410985ce077c0b64079868214c449780ad03c901c638088e31772431c45185470a92151403c8a9d13d22a9c0d08ce10206042406d840500e22f1a0b6c16d05cd0796875816d83ca05b2178c5430a8e29ca16ec7250101081e49a8a30830314a416e811702363e8c1a0812905e224bc39a8181027604cc15e8f370de6070414080c1165e081a17bc6f301810bc616e8fa3025200c409a80ed08321eb2172c03105bf1cb401642dd9fae0b0c009427d80c63e8c39a892f04fa0584008816c85ab0dd4329415586860552165c72d146d0b260098a05120a2cbc76c40f786b603da123cbf1048d0b1e37b805085871c940f842c187620fe2113c459044d003614a8c5700190a7600c811a852b073432742779a7a17642eb82050539075635981d484d709ac32742758c9e3d1c135c1b100d507560ea864e84d317dc2f9813a84cb14bc29681eb197909861df8117018202542e68165027607042094259908e206a0a3c2e305ce07a40a340398eba00e2126c729006105fe0948248827318ac12681390b8e117c0bf424d8c56062c0fd81ed069611143ec833500d5092639b81ed1f29077630c8d62802b057400a81df03da01aa063c31b054e031a0e9c1dd03a6003a122c19f033212e208dc18f00261c8c08d403980721cda0c7c031023b1ca408d40f593c602145738bc30236045c32c808a80cb1bcc1228031023a28440c780191432019450980f5159223645f888e1163628542f68915187a175c2d582478a860962122c031023a284412285430b55091608e8a11031e006450c80651426) (q (ReplayFast.packedGroup 6 0xba41ae808d175903ae0038a611bda029450f40db8dee025204fc0171569025604f80170026001c54e8ab50bfe29cc53086fd11ca1e4c46c8bf115b2236c5bb8591012a1ad4336866b01b5039e23184651601036e51b894906263c9462e80e501ae03743f187bf1a5e169c05e84b6812b005c54e809f01b6004c0038ab50bfe29cc53086fd11ca1e4c46c8ad911c2345c46d8b7700220ffc2c880130bfe25241898f2509ba19ac04a40db8026001c55a85ff14e6298437e88e50f2623645f88ad911b62ddc6ce801312920c4c79284dd05360ba204fc007004a005c55a8a9d013e29cc1828013000e2ad42ff8a610dfa23645f888e11a2e236c4248b77129200441ff859103ae138c6c680db012a155435a8b010546039423487d50256142206dc00714c212dc05280bb143d027e00985ff14e6298437e88e50f2623645f888db1b3a2fc456c8b770026252404f8aa70d1213740f082a31e4a0d44069cd5b0a5d027e32285d1013e075a03ec22d00f902b61b082b70f720544116833681570cac13d8b90804b00940eb40a5867a05ec0ec40118022028e00b80128023001c00b8a61156a29343058b5f0022028c1cc85c70dee0292038ca370e5a075a008c01714e6001c55a8a4d19a2182c4708039014600445538b1b0156434c038864e8157005c55a8039014600442e380a5818a23d42974011800e298452680a503ae341c5398a4d19a223645f881770ba223844008d170c1619141cc85cd19f207045028011057a087c1128297080e116c36940a5800e29845268cd111ca1e4c30580a519d628dc30c8a051cea03fc50f40a5800e29845268cd111c2200468b88db16ee341c0038a610732173467c81c1140a0af4112840704ca0b22051c017000e2a745308ab5021a293204fc4e30536116a04ac3c50cda01f61b586d2807f1c9c01f40638aba039c5ad405d89ba0a6c01ac0350d31011e6e18a1e8073006c00b8aae80371ca40eb40178e4a075a003c00700c6005c075803900360efc08d804f0ca219f463082608037005c29480eb00721bcc37a80c1022a045c01881351a1a042a00bc007002e0194031801b008e0efc630805d0b9a02540b281c10dfe236c4708bbd100230c4139405d908a24bc1448ec2808f006c00b805d008e01f437a87510dfe23645f880310e5a14d45164047808e005c00c801b027e00c202ec017015a00c2023c03b0037005c023801a806f125c110401b80ba018c00b8f8b003602546308007006216f4398892f04da027c38088e11636028c53580370ec22ca2051c70111c6228c2a180f30b2a0e3c24b87291272088204fc065032a034a02ec063002e3e2c00d809518c214a45458a8712ea01744fb401b802e011c00b8031024601f400b8f8b003617e40a1401b802e01f400d8701125e09b47c588e11a2e23645f888e31146027c43380310dea24945348a6d14d61974254801e813f00c42a1818919762a8203ec6f3002d006e00b8047003501c633e8be2808f3e2449787451e8d006e29480170de628fc7c58a8b0c161bfc4708b1b12ea1bd403e4017813e018c0388d0503e204b403886c7008e1cc409981410e02238446c88e316362b645dc88a3058625245268aa7003617e40d08017014a0aa405580a300de094c13b40ab8156036c08141418e0223645f882c50e4a29340c48a72826707c4056c5291da9011e03180711bca070409680ad03e2011c29f40ad80c6184c7e88de51d7a31840038f95125e02b40ee828505021bdc152848307ea4064107412d800e0b0c50f411986aa3aaa031c0eb0232018c172411981d600c403181190e5a28aa08cc0eb0dea018c00381330a5203ac03280310e0206cc47088d911c62c6c451812d0032014476a813f0e5a2fc456c8031144a28b42a18119005104fe3968a30825b018c01d41238e522912031c0eb0dea018a068c0c9163e0aa2051c35d1e7902263948a9e80c714a4051817301d63e2c085813501160224003806500621bcc06080510236018c44384cb07b62d3c266889d105204c41ff84b3083e0aa4096835101ee072c42982870e7a09c2031c52901d63e2c04480a302161bcc08d808b018201440b98f8b022e19b42948135006204c403180fd19f62fd4344889f0199018e00380651f163e2409a83cb193203b42788dc90b3e04ec49785330a621cd40e0804b04ba018c0688427084208dc2618efa814703ac7c580310a521c0446c88e315b2228c09180f50146299c536866d0de629a449282a9019b165c2ca80cf092e0912051c00701d6048c38088d917e22b6446d8bbd00621ca48b58133019a2a4c54a8f8909960f6c5a7839b06a2028a08fc23d0e01033609f80eb1f1604cc02880070a521c0446d80cd11b22fc4018812300ca022407a88e31146047c003870111b22fc4075803111b62ef48b5802911c6228c56c88e11636046208fcf8909960f2c01480d922f213c46e4859f125e1cd408f89fa827f03ac7c5813300a2001c294870111b62ef48b580310e52033409180f511b22fc401488e311462b644708b1b02322a7a099c6f301d5033629480070e0223645f880eb0062048c26583cb00ca022407a802901b2238c45188db177a0ffc7c5893d152e1ca429e8aa91f121bcc0288aa1169e03344f184f11b92167c497873513fe047e0e08bcb0b2a097402581930916) (ReplayFast.packedGroup 6 0x30bc0e24071859e236c5308a9d154e17b433188e50f26238458d8b7712921cc41dd80710cca0cdc06b8a73026e0b6c7854073867a0bd485582e1019607b42884071860a0b3c2638a610e622a7455385ed0342199433188e50f26238458d88e312921a4c038805d01ae0854729836f035101c60d088a3177202dc2ce80df0661017619b81491c65010646d8b771b1a238c45188e1100239a418c81d100ae037405c8b9110ee1e6c166403f8dee006c0038a6100222a4454e88db16ee363401d88d917e22b645de894914e602742a5801d055a39a429e80bf01ae078407b82ed03fe129200ec01b000e29840088a91153a236c5bb8d8d11ca1e4c47188a3155e252400b86c7061200740dd8a05007e067c792802706b60dea01fc6650082008e46c8ad905de0bb433280e503ea0bfa00eca4d0c3a085400e89e900960bd414f820b007d00764718bb911b22b640d080e100fd006e00e801b002e1b1c008800718da1c0446d88d911c623945bb8b6f15b2228c3c9803b0e961c8c7438939152a0d7c54f8d8d0e8609e41b386951ca60524011401d80361bdc2e880170d8e0074380403f867a08e40f686bb05c5007646c8b6f15b22fc43918a6b06be132c3a1847100b9006e00e801b002e1b1c0038c6d0aa6154439d835f20f21c0446d88d911ca2ddc56c87930e4624e454f82790f160aa46c6802580de008e12288190055007637b801b0a9a3e4a00dc0111f4d005e00880810e4a006c0088081002e061a00dc0110252006c00e80230cfa01cc2f4800700121bfc472879311b62ddc39b8169063e00fc0408e3900ee1c94393824916d228c448c8a07068e39a413682830512073c09e86c303920a3417c8f2080471cdc0b480b4803b00fc028801b0c8a00440948081000e1cc403e86ff11b6238446c8bb311522ddc68b8b6f17d238e404f8071003a00945498a131cd202143a182d90d2e0d8c049849104220be41e2802306562642042c6ff11b62ddc5de8e6911ca1e4c4708d170aa2154c39f8809010a0adc1168220810b13ac0424093892e3c82042c813078a45dc1958338804b1cc400380110102006c322803f00fa38e40948051013e01c400e86ff11b622a45f488e3114623645b78bb3004a131c04286ff11c2345c33588db11522fa4472879311c6228c2a885530192154c2a886ff11c2345c335872711b622a45f488e50f26238c4518b1b142a23cc33680ad0372025442f8499051e2d7a00ec6ff11b22dbc00e8a5480e338e402886ff11b622a45f488e50f26238c4518a5b152e28645de8cdb012601c204fc011010200fc094809f0d0a1c9439382491459027e008808102521c943938249146101f60088129031a006a01fc01b002204a40408007007e01f400480730bd2185c30c86ff1256238468b808d0cfa1c94124868114610236328864f120a434c2e6407d96ba1bdc03e40858e860b64743836306c219b417c407d813e00fc042808d00f900960088129010217fc37e87251766009405785ff0dfa236c5bb8b9d11c6228c05285ff0dfa238468b866b11b62ddc5ce88e50f26238c4518553089a0326049873f078a271a046c01101021c0446d88e111c623945d98b771a2e228c3c9808d20123312046c011025202042ff8725004a0234057c55109220b62046c66b173a0234052c7431d0e0d8c1b082e8811b154c226835f0119027e38086f7013d028e0d98914813f01f400880810d1a1a2c01f80850252236c46c88e311ca2ddc5de88a30f26027c533835f0e4a13dc5818f25004a204c4048a12813f236c5bb8b9d11c6228c00880810d1a1a2c01f866d0cd61b2c04ac2450b39021603e803f003600440948081000e29540cb8085003b24841af801d0dfe2f4c2a988e111ca063468b8793141619ac046c10700b60f140874085800e065c52a807d000e0044040803f0dee1a343458921149e1bf42a688e3114619b433586cb048a166a03ec03f000e2a5c00d80110e621bdc52d893d0c8a04a4042818d14321c0459f88db16ee2ef46c680718a7a0fa201fc0111c72020201cce871cce02fa00dc01b0075009639b81ed127d006e00880810e4a005e0bf80118022075c00b8f830595005e01f8f830023028c00d801706261bdc008803f154e394c5024011802200e4012401b803601c41ab8e6f020a034a00dc01b20ea01f4008801709c2408c56188d916de2b64057407d8dee005a01cc63107f9005e0518025002200e400b807d0e02236c46c8bbd15b2011c30b8631045d011e51b802f008e172203ec03f002f009401c86450b7a00441ff8591000e1cc40eb8071002e2a9c5308ab514e617cc56188db11c223645bb8d1715b22fc426e82a9169e078443888bf06ae19f4275867b093645da038c025014a004430b8da50b920ef47ca83fd120a076200dc01b155d0096051802500e200fc012c017153a036c5538025012a001c530894900220b1c37f88d915b2238458d8d1711b62ef4454809f07fe1644064808d196a34f43368a0501d6287c6f680ff00fa0ba4159816b06ba0bbc07d80d901c609bc0df800f0b86098c0e0828b0a5d03fe37f88e11636175c69e88db177a2ddc1ec866b00420b5c2e084ba81d7001c5308b7702ae2bc4041408d802e2a740128095058e1bfc4708b1b013e036c55380c9129223943c988d915b2236c5de868701d6))) (q (q (ReplayFast.packedGroup 6 0xcf452c81b51b1a069c05480cf0106031c3368b9902ba044c03480092156278412583bb043a207a004c1ef189600541b68db6800b05f4000c00500f20034000800b002e001c0048a61143e1c0446d8b77177a12d41cc85cd0b8e0704314862b05a6023418f8bda801b001403c80170002002c5c680050c8a1b1c0088007001229845488a050e02236c47088e316ee200458d88a3096a06d41cc85cd19c6171c0e08aa70bd218a40fe8a4d169a087c2018407056a177401285948017001400b8001000e1cc4006872d0015003603c86450d8e1c944a48a61153a287c0b18ca700be236c05d82908017001403c80050a7e00140008011000e0cf4005800914c22a446528ca713d202a404190ab18960c6c191815d024a08a2005c01700020cf400286450d8e00440038731001225245308a91153a15142a4805f0e022d7c6538cf511c623941d480a911461e4c04182e300160fa413c8cd300f6068462582f513d100263928005801a05640038017000200140068009002624ac31587271712011a009c0110626000432280170d8e001c51b8919144628a4503870111b6236447188e516ee2ef45b78ad917e2228c3c988091bda3c5c177801d144a1bdc5168e530552080c4f680130c561d0c675869507fe08cc1a6822306b1004e38088e50f2600aa004c009005e18a466581b121a63eb40114005800a004c0c3800d83da000400b800d1f2a0082012c4730085008e0fd806a800b000432280170d8e00440038731000a25245308a91153a1c0446d88e516ee1e4c0118313146e09e40128d8d07d100960cf83250705008e38088db177a2ddc02f89490c8a1cc41828023143e39a429e87e919b60522002c0010c8a005c36380070e620014012831316d21c04472879311b62ddc051872714560104503402586be00443a58001002e009c00286450d8e1cc4012803f006901066c682791cd20fa201fc001002e003438088e50f2623645f88ad916de1914363801d15fa0bbc15480d900561d0c33e829518ae32a4053402b8aa2154c0c2806f0f92206401581a11d06329a01ac70111ca1e4c46d8bbd16ee028c5498a151b1a39a440483e8804b00443a58001002e00340138007000a1c04472879311c6228c46c8bf115b22dbc05186c714ae0bbc57e8279055200942cb82990e8606640d084cb0cfa1a54179829518ae025a012c8e50f2615042a8854d0aa600940c2844b109a1f247ca80e9031608ac0e68096804f004438088d917e22b645b780170002009c18986450d8e38e4393801d0dee2892013c001002e1a7c0fd8274800b005c00080230626001c00886c7000a2da416787311c721c9c5158919145a1c0472985ed11b2238c4728add16de228c3c9820519b609e401287431d0e1a54122805c804b15442a980248047003419e8021863607ec0f68dca800b005c00080110d3e075432782950ca206c449f81fb041a07dc135827504b60a0412b837105ce003c06180a102be0642000c11b000211dc39480018076000400880170d8e2abc544835f0e0223645b78ad917e2007453580050dee2a7c01f9130803b153403187431602367414d82990069000600e8005002e00443918a910e02236c5bb80210046287c73480d50076131c553870111b22b6415488e11636236c5de8949004e00fc50285fb0542394c3bc8cb506ba1a440f3834d0f8e329400080e8807f092409c81d303e61cd41534027954e150409c8a050bf60a8465a817908e6068a011c00503f607b403581eb1bfa08d2010c70111b62ddc00b800515f6338a00ec00722510016002811a8037217424e40058e02006c55787290009002e0cf8153004e0e1c1c1887105260782002c8e31146001c00d8a6100222a4454e8aaf1292005c363803f1d0e007450f8005154e17b433186650292035c40c800b0082307c4f48a0511ca1e4c4708b1b0d8e1a4c15f8c3f04221a440908b6d1a7a29341e583d90c6e1394025802104361092005ca6111b6252447188a31d0e198c33288d917e2238458d8bbd16ee1b1c5398c230556088c2cd81990221001637b85d10036007450f8011000e298454888e3114600fc74388db177a2ddc54e894914e63634580853d017e215c0058605004600141f080e70b29008e46d8bbd0a7a2ddc252400b94c22a7446d8b771b1a238c4518e8712922ef4539853d017e215c5808b5b0ba223645f888a9013a002c00281cb167a0f84036838c801729cc072894911b62ef429e80d7017e23943c988d917e22b645bb8a61012206fc1eb825f16ce08441a282d100160bb200ec03f11c22c6c46d8b77000e006c530801115222a745578949002e1b1c01d8d8d0612007455385ed00e206844f48073140a19947f28cb50d22091200ec007003629840088a91153a236c5bb8aaf007e363401d88e311463a1c46c8bf111c220044a486f714e62d6c580915901ca0274039801d037628141eb8c510572008c1758c2a80e30c1454e85ed0cc60b3c47188a31d0e23943c988e116362524398859b0cca017412a8222807f23943c988e11636236c5bb8007003629840088a91153a2abc4a480170d8e00fc55385ed0cc600ec03883291cd2199412781490082206434982bf187e0784348846f16d901c60088a91002e001c5308a9d06121cac55385ed11c22c6c4a486c700e227a40398a050352) (ReplayFast.packedGroup 6 0x150c741400f801e000400280650062001c00681010012005408b8131060a004470380b3001620fc443889d036a033c00980550576016c1c0835b01ee1f5c425812b0dea015401880cf0c8a1644098810b02e631e426586f3018235941ed81c7085e0b4c12c850880170004003800d0202002c002806516ee2ef425a8dd505a500460078009001a045c008889d00020014032832b002700340008031000e04040058645000a019400a85bd0e621bd4098810b006e31e2008c00b00020014032800d001e0cac32280070202002400a8591026216f43988b77096a0e64008811507460882008c00b0b8e00140008031000e18c40278e6d039e1164200891f0451003e08d800d801a002c000884502d20c7c00c8013000a01940188007001e164411487010896306c46d88d90dea2ddc5de8bf1033639a46ff80890e520b4c0308a6b13fa03f41ed81c2801f0034000803100321d74394801b15110036002800100ca002438088db16ee00c400684b50732238c45181b5184a2ef4734916b11b22b644708b1b0026002c2de85cd02ca0704169832b001e0044067832b194e02cc0da82a905f20d3463c859d1a7a0de417940118e02238c45180cf11b62ddc25a8ca70166309446c8bf115b2004400b845301ad003e000800500ca002438088db177a002c5bb8031001a12d41cc801322d600742e681c105a60cac18f8c3102ca191465380b311c6228c0da8e6911b22b644708b1b0e722a8451882a915e6007c69e82fd08c20ac4007401f804a08cc2cb859508ce091200ec70111b62ddc25a88e3114606d473488d915b20e3c06780890e520aa40558453103d00360058007000200c400280650026002438088db11c2345c58d88e311462ef48b58a570e5229640ce8a5b10ce1cb4511801d172207042e685c9003e19f4327807521a6115c3188f95062e0d44006401f81de007c187863114710076003800100620014032801300121c0446d88e311462ef48b588d915b2295c1548a5b065603342a180f08013000401880091da9006e5d88066802f1f1410880e91d95002e0058001053a002c0458013000200c40048135000e001403281170182040409880d1002a005c44e81b5019e0ba200bc101002a03440988b770e5201143368b07096a0c8415181bf06fe201c1018251036d005605d832d1c0d002e00280090002001c398800b0032191403280310e02028c46d88e111b2238c5bb8b1b15b2228c3798051002a39a400b8a85152e2a4c0da80cf055237fc0558813069a03341cf841b0406150c10085da802f005438088db16ee3634734805111c6228c4708b1b177a3b5429e81b500ae37fc25a8033118a0e8433c80cf07d6268c1ad81ff15b900560288a5314aa295c52d870111b22b6415488db177a14f447188a3019e03342a481088023033c25a854301fa31ec0ad82330411002e00280090002019401880070dea1c0446c8ad911b62ddc0cd8b9d1daa1ca40058a9514d60aa4043400b9daa1ca449c8a9514d633d46538e491bfe1c042a180bb07520e841bf88e316022e44451832b18f203740738f3280130004018823100cd001600086f5001200040188005002a0b7c00481350002042c0b98c9901da0cf400581a5022e04ec15e8011056211ac37980530382030403a81fd04d22eac10f83510ec500560048005026a00040188007020205cc04580150276004400c8117002603040fe813101a219b4066889f19ca1ffc25a85c103590056004810b000a04d4000803102e63264076801105be0bd40008031000e0cf415890ab05c2014c0b3822903b600f406140118012063c000400da0da295a004c0010dea0004018801100120034379817d003216f400a802f0bd21bf446d88d911c6212456c8bf111463b540d38b5f073201642e6842b03d203148b183ff01fa00a463c854317960e2c0b78099089e14240a783ad0e5a04ac3ee8854802b0004018801100120034379817d059e0c1419e8af300920ac42358053001e1c040f181e9194e193c03a843d086a236c46c88e3012e02a42158bab00d6212456c88a3028e0d440a580f9017a1eec3ea8ed5002a165c2b28508802b150c56f401180021bd40038001001200343798a5702fa006452d8ac311b22fc456c88e11002067452989210062293c07e80290a862d3c1ed82471a82099c1ce809b144627c419e82bd0a7611aa006c03b00260034004800100620cf44228ca70e0202a44708083100207040f480890e522aa44fe85f31e0900360038a59049a0002004c0050002002400c82cf0062001c0068a85152e295438088db11b2238c5bb8bf111461bd425a8ca7025e299c1ff854319da03cc0ad8233047d003600086f5001a0004004801900620b3c008870111b6238446c88e316ee2c6c451801300a212d41d084b7173a36345f88cf5002a005c53680cf0cda02c42548b6c802f2fc42a18ced01fa31e40798b551c6a091c05e8c3d0f821b2c00d401599ea2a8453480cf0cda150c07e83c10071004e37980008023001407a8000801b00040048005000e003437a8000801b00640cb86fd11b22fc44708b1b14b6294c4908031149e150c093802901ca1bcc52b811f011d002600080090eba0132005c4d3000100260008031079200140008031000e0e3c2ff86fd11b6238c4728b7711461e4c76a803b0e52)) (q (ReplayFast.packedGroup 1 0x472002c00d022e00040188007020204c400280650012003c016832106a6381c0058df9105220fc44e8c5b1bea04641c080cf03ce078415d87c70072) (ReplayFast.packedGroup 0 0x3000200c400680050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h61 h64 h91 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4045,Z911,Z911⟩,Z1800,Z2659⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u71 Z2000 71),Z2808⟩,⟨⟨(R Z548 u28 28),Z3896,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1424 u91 91) u96 96),Z2272,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3972,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2425,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u28 28),Z4078,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1847,Z2681⟩,⟨⟨(R u65 Z396 65),Z3761,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4154,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2043,Z2834⟩,⟨⟨Z579,Z3917,Z579,Z579⟩,(R u32 Z1482 32),(R u110 Z2362 110),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u32 Z758 32),Z3993,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1701,(R u110 Z2463 110),Z3373⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1000,Z4106,Z1000,Z1000⟩,Z1895,Z2697⟩,⟨⟨Z448,Z3811,Z448,Z448⟩,Z1190,(R u110 Z2156 110),Z2856⟩,⟨⟨Z625,Z3933,Z625,Z625⟩,Z1517,Z2382,Z3231⟩,⟨⟨Z845,Z4009,Z845,Z845⟩,Z1736,(R u54 Z2560 54),Z3417⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3652,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,Z1958,(R u54 Z2758 54)⟩,⟨⟨(R u27 Z484 27),Z3862,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1317 u89 89) u122 122),Z2254,(R Z2906 u118 118)⟩,⟨⟨(R u70 Z673 70),Z3956,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1543 32),Z2406,Z3295⟩,⟨⟨Z878,Z4027,Z878,Z878⟩,Z1769,(R u123 Z2625 123),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4051,Z925,Z925⟩,(R Z1820 u44 44),Z2663⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z2005,Z2813⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3901,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u61 Z1437 61),(R (R Z2298 u41 41) u46 46),(R u123 Z3084 123)⟩,⟨⟨(R u71 Z727 71),Z3976,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1640,Z2431,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z985,Z4082,Z985,Z985⟩,Z1851,Z2685⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2054,Z2838⟩,⟨⟨Z587,Z3921,Z587,Z587⟩,Z1487,(R u110 Z2367 110),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z786 u96 96),Z3997,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1710,Z2471,Z3380⟩⟩,⟨⟨⟨Z164,Z3623,Z164,Z164⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,(R Z1903 u69 69),(R u61 Z2714 61)⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,(R Z1210 u96 96),Z2188,(R u54 Z2860 54)⟩,⟨⟨(R Z631 u69 69),Z3937,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1529 u96 96),Z2386,(R u123 Z3244 123)⟩,⟨⟨Z852,Z4013,Z852,Z852⟩,Z1745,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3658,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4126,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u7 Z1971 7),(R u54 Z2764 54)⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,(R Z1321 u122 122),Z2260,Z2910⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3960,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u27 Z1553 27),Z2411,Z3302⟩,⟨⟨Z886,Z4031,Z886,Z886⟩,Z1775,Z2647,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u91 91),Z4055,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1825 u44 44),Z2667⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3733,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4146,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2019,Z2818⟩,⟨⟨Z569,Z3905,Z569,Z569⟩,Z1462,Z2317,(R u123 Z3088 123)⟩,⟨⟨Z735,Z3981,Z735,Z735⟩,(R u65 Z1670 65),Z2435,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4086,Z992,Z992⟩,(R Z1876 u5 5),Z2689⟩,⟨⟨Z428,Z3783,Z428,Z428⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,Z2063,Z2843⟩,⟨⟨Z609,Z3925,Z609,Z609⟩,(R u32 Z1496 32),(R u110 Z2372 110),Z3158⟩,⟨⟨Z792,Z4001,Z792,Z792⟩,Z1721,(R u110 Z2475 110),Z3386⟩⟩,⟨⟨⟨Z190,Z3632,Z190,Z190⟩,⟨(R Z1028 u5 5),Z4114,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u54 (R u6 Z1921 6) 54),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z468,Z3828,Z468,Z468⟩,Z1286,(R (R Z2195 u44 44) u59 59),(R u54 Z2875 54)⟩,⟨⟨(R u6 Z647 6),Z3942,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1534,Z2390,(R u123 Z3254 123)⟩,⟨⟨Z860,Z4018,Z860,Z860⟩,Z1751,Z2594,Z3437⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4130,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1977 7),(R u54 Z2768 54)⟩,⟨⟨Z513,Z3871,Z513,Z513⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2264,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z694 7),Z3964,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1582 u91 91) u96 96),Z2415,(R Z3313 u96 96)⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,Z1783,Z2651,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z4059,Z954,Z954⟩,Z1839,Z2677⟩,⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2028,Z2829⟩,⟨⟨Z575,Z3911,Z575,Z575⟩,(R Z1478 u125 125),(R u110 Z2358 110),(R Z3104 u122 122)⟩,⟨⟨(R u32 Z749 32),Z3987,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1693,(R (R Z2459 u46 46) u64 64),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z4102,Z996,Z996⟩,Z1886,Z2693⟩,⟨⟨Z437,Z3789,Z437,Z437⟩,⟨(R u32 Z1174 32),Z4166,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2847⟩,⟨⟨Z616,Z3929,Z616,Z616⟩,Z1512,(R u110 Z2378 110),Z3211⟩,⟨⟨(R u65 Z821 65),Z4005,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1727,Z2481,Z3410⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3644,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R u110 (R u70 Z1940 70) 110),(R u54 Z2754 54)⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,(R (R Z1295 u28 28) u58 58),Z2250,Z2902⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1538 32),Z2395,(R Z3261 u125 125)⟩,⟨⟨Z872,Z4023,Z872,Z872⟩,Z1758,(R (R Z2616 u49 49) u59 59),Z3445⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3707,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4134,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u71 Z1993 71),(R u54 Z2777 54)⟩,⟨⟨Z527,Z3882,Z527,Z527⟩,Z1417,Z2268,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1590 32),Z2420,Z3317⟩,⟨⟨(R u27 Z903 27),Z4041,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1796,Z2655,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3514,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z913 27),Z4046,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1803,Z2660⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u71 Z2002 71),Z2809⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3897,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1426 u91 91) u96 96),Z2274,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3973,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2427,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u28 28),Z4079,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1848,Z2682⟩,⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2045,Z2835⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,(R u32 Z1483 32),(R u110 Z2363 110),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z761,Z3994,Z761,Z761⟩,Z1704,(R u110 Z2464 110),Z3375⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨Z1001,Z4107,Z1001,Z1001⟩,(R Z1900 u69 69),Z2698⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,Z1193,(R u110 Z2161 110),Z2857⟩,⟨⟨(R Z627 u69 69),Z3934,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1525,Z2383,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z847,Z4010,Z847,Z847⟩,Z1741,(R (R Z2565 u49 49) u58 58),Z3420⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3653,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4123,Z1045,Z1045⟩,(R u7 Z1965 7),(R u54 Z2759 54)⟩,⟨⟨(R u27 Z486 27),Z3863,(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1318 u89 89) u122 122),Z2256,(R Z2907 u118 118)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3957,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u32 Z1544 32),Z2408,Z3296⟩,⟨⟨Z880,Z4028,Z880,Z880⟩,Z1772,(R u123 Z2629 123),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4052,Z928,Z928⟩,(R Z1821 u44 44),Z2664⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1105 u118 118),Z4143,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z2011,Z2814⟩,⟨⟨Z561,Z3902,Z561,Z561⟩,(R Z1449 u25 25),(R u110 Z2304 110),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1644 1),Z2432,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z986,Z4083,Z986,Z986⟩,Z1852,Z2686⟩,⟨⟨Z424,Z3778,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2059,Z2839⟩,⟨⟨(R Z601 u5 5),Z3922,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1492 32),(R u110 Z2368 110),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z789 u96 96),Z3998,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1715,(R u110 Z2472 110),Z3382⟩⟩,⟨⟨⟨Z187,Z3625,Z187,Z187⟩,⟨Z1005,Z4111,Z1005,Z1005⟩,Z1905,(R u61 Z2715 61)⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,(R Z1213 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u54 Z2862 54)⟩,⟨⟨Z633,Z3938,Z633,Z633⟩,(R Z1530 u96 96),Z2387,Z3245⟩,⟨⟨Z854,Z4014,Z854,Z854⟩,Z1746,(R (R Z2591 u113 113) u122 122),Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u7 Z1973 7),(R u54 Z2765 54)⟩,⟨⟨Z501,Z3867,Z501,Z501⟩,(R u27 Z1339 27),Z2261,(R Z2911 u118 118)⟩,⟨⟨Z686,Z3961,Z686,Z686⟩,Z1575,Z2412,Z3304⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,Z1777,Z2648,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u91 91),Z4056,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1828,Z2674⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2022,Z2819⟩,⟨⟨Z570,Z3906,Z570,Z570⟩,Z1468,(R (R Z2328 u105 105) u125 125),Z3095⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,(R u65 Z1673 65),Z2444,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z993,Z4087,Z993,Z993⟩,Z1879,Z2690⟩,⟨⟨Z431,Z3784,Z431,Z431⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,Z2117,Z2844⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,(R u32 Z1497 32),(R u110 Z2374 110),(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨(R u1 Z795 1),Z4002,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1722,(R u110 Z2476 110),Z3388⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3633,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z4115,Z1031,Z1031⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R Z2196 u41 41) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u27 Z1535 27) 32),Z2392,(R u123 Z3255 123)⟩,⟨⟨Z863,Z4020,Z863,Z863⟩,Z1752,Z2604,Z3439⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4131,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1978 7),(R u54 Z2770 54)⟩,⟨⟨(R Z524 u91 91),Z3875,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2265,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1583 u91 91) u96 96),Z2416,(R Z3314 u96 96)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1786,Z2652,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4060,Z957,Z957⟩,Z1841,Z2678⟩,⟨⟨(R u1 Z373 1),Z3758,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2033,Z2830⟩,⟨⟨Z576,Z3912,Z576,Z576⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2359 110),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u32 Z751 32),Z3988,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1695,(R (R Z2460 u44 44) u64 64),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,Z4103,Z997,Z997⟩,Z1889,Z2694⟩,⟨⟨Z440,Z3791,Z440,Z440⟩,⟨(R u32 Z1178 32),Z4167,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R (R (R Z2142 u41 41) u46 46) u58 58),Z2853⟩,⟨⟨Z618,Z3930,Z618,Z618⟩,Z1513,(R u110 Z2379 110),(R u61 Z3225 61)⟩,⟨⟨(R u65 Z824 65),Z4006,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,Z2486,Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3645,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,(R u70 Z1944 70),(R u54 Z2755 54)⟩,⟨⟨(R u27 Z477 27),Z3859,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1306,Z2251,Z2903⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u27 Z1539 27) 32),Z2399,Z3291⟩,⟨⟨Z873,Z4024,Z873,Z873⟩,Z1760,(R (R Z2618 u49 49) u59 59),Z3446⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3708,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4135,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u71 Z1994 71),(R u54 Z2778 54)⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,Z1421,Z2269,Z3052⟩,⟨⟨(R u7 Z706 7),Z3969,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1595 32),Z2421,Z3318⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1797,Z2656,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3515,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z916 27),Z4047,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1806,Z2661⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R u70 Z1095 70),Z4140,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3898,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1428,Z2275,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3974,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2429,Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u28 28),Z4080,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1849,Z2683⟩,⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2049,Z2836⟩,⟨⟨Z583,Z3919,Z583,Z583⟩,(R u32 Z1484 32),(R u110 Z2365 110),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z769,Z3995,Z769,Z769⟩,Z1705,Z2466,Z3376⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨Z1002,Z4108,Z1002,Z1002⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,Z1196,(R (R Z2167 u105 105) u122 122),Z2858⟩,⟨⟨(R Z628 u69 69),Z3935,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1526,Z2384,(R u123 Z3242 123)⟩,⟨⟨Z849,Z4011,Z849,Z849⟩,Z1742,Z2583,Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3654,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4124,Z1048,Z1048⟩,(R u7 Z1967 7),(R u54 Z2760 54)⟩,⟨⟨(R u27 Z490 27),Z3864,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1319 u89 89) u122 122),Z2258,(R Z2908 u118 118)⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1547 27),Z2409,Z3298⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,Z1773,(R u123 Z2638 123),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u91 91),Z4053,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1823 u44 44),Z2665⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,Z2016,Z2815⟩,⟨⟨Z567,Z3903,Z567,Z567⟩,Z1456,(R u110 Z2306 110),(R u123 Z3086 123)⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1647 1),Z2433,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z987,Z4084,Z987,Z987⟩,Z1858,Z2687⟩,⟨⟨Z425,Z3780,Z425,Z425⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2060,Z2840⟩,⟨⟨(R Z602 u5 5),Z3923,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1493 32),(R u110 Z2369 110),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z790 u96 96),Z3999,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1716,(R u110 Z2473 110),Z3384⟩⟩,⟨⟨⟨Z188,Z3627,Z188,Z188⟩,⟨Z1011,Z4112,Z1011,Z1011⟩,(R u6 Z1912 6),Z2742⟩,⟨⟨Z463,Z3826,Z463,Z463⟩,(R Z1214 u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u54 Z2863 54)⟩,⟨⟨(R u6 Z635 6),Z3940,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1531 u96 96),Z2388,Z3246⟩,⟨⟨Z856,Z4015,Z856,Z856⟩,Z1748,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3433⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z4128,Z1057,Z1057⟩,(R u7 Z1974 7),(R u54 Z2766 54)⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2262,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1576,Z2413,Z3307⟩,⟨⟨Z892,Z4034,Z892,Z892⟩,Z1778,Z2649,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4057,Z951,Z951⟩,Z1837,Z2675⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3754,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2023,Z2823⟩,⟨⟨Z573,Z3907,Z573,Z573⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2356 110),Z3096⟩,⟨⟨(R u32 Z745 32),Z3983,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u65 Z1679 65),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4088,Z994,Z994⟩,Z1881,Z2691⟩,⟨⟨Z433,Z3786,Z433,Z433⟩,⟨(R u32 Z1168 32),Z4164,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2845⟩,⟨⟨Z612,Z3927,Z612,Z612⟩,Z1500,(R u110 Z2376 110),(R u110 Z3200 110)⟩,⟨⟨(R u1 Z798 1),Z4003,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1724,(R u110 Z2477 110),Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,(R u70 Z1935 70),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u123 Z2215 123),Z2890⟩,⟨⟨(R Z656 u46 46),Z3946,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1536 32),Z2393,(R u123 Z3256 123)⟩,⟨⟨Z866,Z4021,Z866,Z866⟩,Z1754,Z2613,Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3692,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4132,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1988 71),(R u54 Z2771 54)⟩,⟨⟨(R Z525 u91 91),Z3880,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1415,Z2266,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1585 u91 91) u96 96),Z2418,(R Z3315 u96 96)⟩,⟨⟨(R u27 Z900 27),Z4039,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1794,Z2653,Z3500⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z958,Z4061,Z958,Z958⟩,Z1843,Z2679⟩,⟨⟨(R u1 Z379 1),Z3759,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z4152,Z1132,Z1132⟩,Z2034,Z2832⟩,⟨⟨Z577,Z3915,Z577,Z577⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2360 110),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z752,Z3991,Z752,Z752⟩,Z1696,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4104,Z998,Z998⟩,Z1890,Z2695⟩,⟨⟨Z442,Z3792,Z442,Z442⟩,(R u32 Z1181 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2854⟩,⟨⟨Z619,Z3931,Z619,Z619⟩,Z1514,(R u110 Z2380 110),(R u61 Z3226 61)⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1731,Z2541,Z3413⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3647,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4120,Z1039,Z1039⟩,(R u110 (R u70 Z1946 70) 110),(R u54 Z2756 54)⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,Z1307,Z2252,Z2904⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3952,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u32 (R u27 Z1540 27) 32),Z2401,Z3292⟩,⟨⟨Z875,Z4025,Z875,Z875⟩,Z1763,(R Z2619 u59 59),Z3449⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4136,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u71 Z1997 71),Z2806⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,(R (R Z1422 u91 91) u96 96),Z2270,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3970,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1601 32),Z2422,Z3319⟩,⟨⟨(R u27 Z907 27),Z4043,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1798,Z2657,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4049,Z921,Z921⟩,Z1812,Z2662⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3900,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u61 Z1432 61),Z2276,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z726 71),Z3975,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2430,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z4081,Z981,Z981⟩,Z1850,Z2684⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3775,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2051,Z2837⟩,⟨⟨Z586,Z3920,Z586,Z586⟩,(R u32 Z1485 32),(R u110 Z2366 110),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1707,Z2470,Z3378⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨Z1003,Z4109,Z1003,Z1003⟩,(R Z1902 u69 69),(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,Z1202,Z2170,Z2859⟩,⟨⟨(R Z630 u69 69),Z3936,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1528 u96 96),Z2385,(R u123 Z3243 123)⟩,⟨⟨Z850,Z4012,Z850,Z850⟩,Z1744,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3656,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u7 Z1968 7),(R u54 Z2762 54)⟩,⟨⟨(R u27 Z493 27),Z3865,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1320 u89 89) u122 122),Z2259,(R Z2909 u118 118)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3959,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u27 Z1552 27),Z2410,Z3301⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,Z1774,(R Z2643 u113 113),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u91 91),Z4054,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1824 u44 44),Z2666⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3724,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4145,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2017,Z2817⟩,⟨⟨Z568,Z3904,Z568,Z568⟩,Z1457,(R u110 Z2311 110),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1661 u41 41) u49 49),Z2434,Z3335⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z988,Z4085,Z988,Z988⟩,(R Z1875 u5 5),Z2688⟩,⟨⟨Z427,Z3782,Z427,Z427⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2061,Z2841⟩,⟨⟨(R Z604 u5 5),Z3924,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1494 32),(R u110 Z2371 110),(R u61 Z3129 61)⟩,⟨⟨(R Z791 u96 96),Z4000,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1720,(R u110 Z2474 110),Z3385⟩⟩,⟨⟨⟨Z189,Z3629,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4113,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1918 6),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z466,Z3827,Z466,Z466⟩,Z1269,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u54 Z2871 54)⟩,⟨⟨(R u6 Z644 6),Z3941,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1533 u96 96),Z2389,Z3247⟩,⟨⟨Z858,Z4016,Z858,Z858⟩,Z1749,(R (R Z2593 u118 118) u122 122),Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u7 Z1976 7),(R u54 Z2767 54)⟩,⟨⟨Z507,Z3870,Z507,Z507⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2263,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z691 7),Z3963,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1581 u91 91) u96 96),Z2414,(R Z3312 u96 96)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1780,Z2650,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4058,Z952,Z952⟩,Z1838,Z2676⟩,⟨⟨Z368,Z3756,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2025,Z2824⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2357 110),Z3098⟩,⟨⟨Z746,Z3984,Z746,Z746⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4089,Z995,Z995⟩,Z1884,Z2692⟩,⟨⟨Z434,Z3787,Z434,Z434⟩,⟨(R u32 Z1172 32),Z4165,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2846⟩,⟨⟨Z613,Z3928,Z613,Z613⟩,Z1506,(R u110 Z2377 110),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4004,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1725,Z2480,Z3403⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3642,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4117,Z1034,Z1034⟩,(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z473,Z3854,Z473,Z473⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2218 u105 105),Z2892⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1537 32),Z2394,Z3257⟩,⟨⟨Z868,Z4022,Z868,Z868⟩,Z1757,(R (R Z2615 u49 49) u59 59),Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3696,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4133,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u71 Z1991 71),(R u54 Z2776 54)⟩,⟨⟨(R Z526 u91 91),Z3881,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1416,Z2267,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z703 7),Z3967,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1589 32),Z2419,(R Z3316 u96 96)⟩,⟨⟨Z902,Z4040,Z902,Z902⟩,Z1795,Z2654,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u28 28),Z4062,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1846,Z2680⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3760,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2040,Z2833⟩,⟨⟨Z578,Z3916,Z578,Z578⟩,Z1481,(R u110 Z2361 110),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u32 Z755 32),Z3992,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1698,(R u110 Z2462 110),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4105,Z999,Z999⟩,Z1892,Z2696⟩,⟨⟨Z443,Z3810,Z443,Z443⟩,Z1186,(R u110 Z2154 110),Z2855⟩,⟨⟨Z622,Z3932,Z622,Z622⟩,Z1516,(R u110 Z2381 110),(R u61 Z3227 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4008,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1733,(R u54 Z2554 54),Z3415⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3651,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,(R u110 (R u70 Z1949 70) 110),(R u54 Z2757 54)⟩,⟨⟨(R u27 Z480 27),Z3861,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1312,Z2253,Z2905⟩,⟨⟨(R u70 Z670 70),Z3955,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u27 Z1541 27) 32),Z2404,Z3293⟩,⟨⟨Z876,Z4026,Z876,Z876⟩,Z1768,(R (R Z2620 u49 49) u59 59),Z3456⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z1999 71),Z2807⟩,⟨⟨Z538,Z3886,Z538,Z538⟩,(R (R Z1423 u91 91) u96 96),Z2271,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3971,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R Z1608 u28 28) 32),Z2424,Z3320⟩,⟨⟨(R u27 Z909 27),Z4044,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1799,Z2658,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
