import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856946225) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 3408225) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 121510733439131)) (node (node (lf 954848893111279762) (lf 141304224653501) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 109961363914776) (lf 16040452267) (lf 16040452267)) (lf 5302198343) (lf 15101321423)) (node (node (lf 14832378013) (lf 3326211) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163571364) (lf 125357211287616) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 29139809902627) (lf 3309873) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 1794259) (lf 68726792478797))) (node (node (node (lf 630813) (lf 132507057856689) (lf 630813) (lf 630813)) (node (lf 129204361715875) (lf 3441003) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 141304358953199) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124826914795126824) (lf 119858042454056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 110514274869385) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3326221) (lf 10671579287) (lf 10671579287)) (node (lf 11511308769138242289688) (lf 123159530176596) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 6375989323) (lf 132506789388489)) (node (node (lf 99517413531813) (lf 3277117) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 121510330785989) (lf 139104127639781))) (node (node (node (lf 1812111379) (lf 203416228479026) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 3424627) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 141304359002353) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1080969475564863656) (lf 128654940913716) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 58829979623499) (lf 9445746397716005126304)) (node (node (lf 106113677910169) (lf 3277083) (lf 106113677910169) (lf 106113677910169)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 62127843434569) (lf 61030211084331)) (node (node (lf 11275657378) (lf 3162439) (lf 11275657378) (lf 11275657378)) (lf 9298023808193998979228) (lf 135254830006422) (lf 9298226494919463764140))) (node (node (node (lf 29139004497941) (lf 141303956185273) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 3441021) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 2214830107) (lf 141303956250817) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834789) (lf 2080894) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 15772442819)) (node (node (lf 2886000675) (lf 3375401) (lf 2886000675) (lf 2886000675)) (node (lf 105015911276715) (lf 138555109113976) (lf 105015911276715) (lf 105015911276715)) (lf 1008921229322191048) (lf 131407411962027)) (node (node (lf 128104447402121) (lf 3424597) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866543) (lf 1794139) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 13577312605488510795824) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 3375461) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744825) (lf 120410684874907)) (node (node (lf 1237015) (lf 140754468831420) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 125354526933016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893181639) (lf 140202833862815)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163456660) (lf 138551351017536) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 1062977070778040484)) (node (node (lf 29140078370853) (lf 3277107) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977629) (lf 14698569875) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 3309933) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 53332555767885)) (node (node (lf 88520954912905) (lf 141304358887615) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 14966579351) (lf 3260687) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 128108474212521)) (node (node (lf 810742502202319010) (lf 3350935) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138605) (lf 990909030104334484) (lf 139104127639725))) (node (node (node (lf 10134659219) (lf 1859795) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 3375481) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 141304358969569) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 827491)) (node (node (lf 123705863938201) (lf 3277089) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576115755) (lf 128658162139236) (lf 34638576115755) (lf 34638576115755)) (lf 62128917192777) (lf 61030076801067)) (node (node (lf 26940786663461) (lf 3162443) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956091) (lf 6510256153) (lf 69826572574827))) (node (node (node (lf 10182981046451145187346) (lf 136905708339384) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3154468903) (lf 3359103) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 2214830101) (lf 9482770506747171700928) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782356) (lf 119859250413626) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 59930162520101)) (node (node (lf 87650737709102135901454371) (lf 3522857) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 1080987069898653896) (lf 1071986469458690218)) (node (node (lf 101716168319113) (lf 3277145) (lf 101716168319113) (lf 101716168319113)) (lf 1144019871287689374) (lf 51133398278171) (lf 132507192090831)))) (node (node (node (node (lf 1122313) (lf 141303419363565) (lf 1122313) (lf 1122313)) (node (lf 10994736881380318609451) (lf 3506533) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171361) (lf 990912328639266970)) (node (node (lf 10671546515) (lf 2089087) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 138548666662936) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 6375612447) (lf 3178761) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 15906611405) (lf 7449894951)) (node (node (lf 10773132750418941878306) (lf 3473717) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570810925) (lf 51132995625029) (lf 68726792429613))) (node (node (node (lf 647199) (lf 9445818464107210014896) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 3408241) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 68725987057693)) (node (node (lf 828750302635278484) (lf 140204310257855) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 1474612) (lf 106114751766697) (lf 106114751766697)) (lf 936859236700815496) (lf 123710025113761)) (node (node (lf 35736342749209) (lf 3195157) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 125358956118106) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 136904835670185)) (node (node (lf 1026919682631073957) (lf 3473729) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472861) (lf 120960574849172) (lf 139104396091597))) (node (node (node (lf 10403111059) (lf 17114800375) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 3473785) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 141304358772929) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550840499) (lf 1736788) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 876643)) (node (node (lf 1008894837821505688) (lf 3195173) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11584834534455803985946) (lf 139653278580836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595533) (lf 13355929156955920744490)) (node (node (lf 10920724719606218145828) (lf 3342667) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705567) (lf 8120967241) (lf 7584211023))) (node (node (node (lf 99516339626131) (lf 68726792364093) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 3473791) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 6241624093) (lf 9482761497348356702400) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 15235063971) (lf 3260715) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 5704933395) (lf 1941613)) (node (node (lf 128105521225897) (lf 3440987) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 12765570287955625000986) (lf 140203773485263)))) (node (node (node (node (lf 11275534473) (lf 132507192074417) (lf 11275534473) (lf 11275534473)) (node (lf 102815948431523) (lf 3424615) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 3825410069) (lf 210015244501054) (lf 3825410069) (lf 3825410069)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (lf 5436416069) (lf 9371954918371161129118)) (node (node (lf 10805829787) (lf 3195149) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 196819158614054)) (node (node (lf 125905424130211) (lf 3359035) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 6241820693) (lf 132507057873125))) (node (node (node (lf 1695903) (lf 9445818463007429755056) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 3506545) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 123709890978005)) (node (node (lf 1269787) (lf 1153061708849987774) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 116560312827956) (lf 864788446912544936) (lf 864788446912544936)) (lf 1044949476249731208) (lf 141302345474209)) (node (node (lf 53330676293657) (lf 3408153) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116998273120764072) (lf 138553095848026) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16040714439) (lf 1117020815994978472)) (node (node (lf 3154436131) (lf 3195205) (lf 3154436131) (lf 3154436131)) (lf 9298023808194401697964) (lf 135254830104774) (lf 9298240007368016167116))) (node (node (node (lf 7748434236364146507923) (lf 25233924152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 3219847) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 981871590655615122) (lf 141304224686305) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 1917034) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 2617548835) (lf 3211559) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 139653681234026) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 130307900334283)) (node (node (lf 128104447402149) (lf 3342673) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 1549304248956256328) (lf 8523735147))) (node (node (node (lf 117108525703317) (lf 1711436585126035516) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839618) (lf 15101321435)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447589) (lf 109964048269376) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 12013887651) (lf 3522861) (lf 12013887651) (lf 12013887651)) (lf 35738222026781) (lf 1745107) (lf 62129722712109)) (node (node (lf 8560118009301034123428) (lf 3211615) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568160) (lf 122610379350227) (lf 1080995317913600174))))) (node (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 3473761) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 121510733373595)) (node (node (lf 954862087250813074) (lf 141304224522429) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226791) (lf 116558433779736) (lf 12819226791) (lf 12819226791)) (lf 1468216364308684866) (lf 17114603743)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571348) (lf 128655746220096) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 55528088969251) (lf 3326257) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 1728707) (lf 68726792478765))) (node (node (node (lf 630829) (lf 141303419347153) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 3457387) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 51133398294557)) (node (node (lf 88520954929289) (lf 141304358953183) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 123156577386536) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035271) (lf 6510338129)) (node (node (lf 12819095707) (lf 3162383) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 125358553464916) (lf 106115288703145) (lf 106115288703145)) (lf 7449731147) (lf 132506789388457)) (node (node (lf 125905692598437) (lf 3211583) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 121510330785941) (lf 130307900350669))) (node (node (node (lf 5570207763) (lf 2023651) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 3473779) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 10404368998033204142098) (lf 141304359002337) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 1153045214564843680)) (node (node (lf 123705863954585) (lf 3490077) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638710399019) (lf 136354475212896) (lf 34638710399019) (lf 34638710399019)) (lf 62128917192783) (lf 59930565173323)) (node (node (lf 11678318759) (lf 3211591) (lf 11678318759) (lf 11678318759)) (lf 1564735) (lf 1108007568218308758) (lf 9298240007367613317292))) (node (node (node (lf 46732801155093) (lf 140754200477928) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 3473789) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 1946378261) (lf 141303956119745) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 15772442787)) (node (node (lf 3422871587) (lf 3408169) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (lf 1080978823360118984) (lf 131407411765419)) (node (node (lf 101716705222821) (lf 3473749) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866527) (lf 52233044189267) (lf 8523735119)))) (node (node (node (node (lf 1597587) (lf 1657386792661942320) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 3391845) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 999920078253867210)) (node (node (lf 87421443301523) (lf 140754468700348) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 128653061865496) (lf 1450033) (lf 1450033)) (lf 13893165251) (lf 14967070927)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 1044961022799544484)) (node (node (lf 55528357437477) (lf 3375413) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311925) (lf 1744981) (lf 68727060930637))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 3342701) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 68725987057749)) (node (node (lf 101715631349909) (lf 141304358756543) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 141302345490653)) (node (node (lf 14966841503) (lf 3293455) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 1026915284316102818) (lf 3375425) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557138589) (lf 120960574963860) (lf 139104396091621))) (node (node (node (lf 10403094675) (lf 1859763) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 3408249) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 123709890928845)) (node (node (lf 120407060603027) (lf 141304358969537) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 1523770) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 123708011454621) (lf 3359011) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638576050203) (lf 131956697071716) (lf 34638576050203) (lf 34638576050203)) (lf 12396644407632502292552) (lf 13355938164705535475786)) (node (node (lf 31338833174565) (lf 3195211) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956079) (lf 8120868937) (lf 62129856929871))) (node (node (node (lf 86321931657363) (lf 1153058410315186360) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 3383707) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 6241394717) (lf 9482770506747171569856) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 123157785346106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 1603340847750594628)) (node (node (lf 11208532131) (lf 3162411) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 128105521160357) (lf 3293529) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 52232909905995) (lf 132507192090799)))) (node (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218878664867) (lf 3539301) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 999919527894007962)) (node (node (lf 86871620378770) (lf 69826438225983) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695688745) (lf 139648178307096) (lf 62125695688745) (lf 62125695688745)) (lf 4899528773) (lf 140202699612319)) (node (node (lf 4228112411) (lf 3211529) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 196819964149830)) (node (node (lf 10773348923201055662114) (lf 3506485) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570810909) (lf 51132995624981) (lf 110016382146554406048989228))) (node (node (node (lf 647215) (lf 8892402629997261095088) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 3441009) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 828746454143238280) (lf 140203773386943) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030833321) (lf 102266661453876) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 53330676293663) (lf 3227925) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184537) (lf 128657491050586) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 1117024664621449416)) (node (node (lf 1368103) (lf 3522881) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 16577716423) (lf 139104396091565))) (node (node (node (lf 12013723795) (lf 2040055) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 3506553) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 141304224751857) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170915) (lf 1785946) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 811075)) (node (node (lf 1008911880453079196) (lf 3227941) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11584825526706189451290) (lf 131957099724906) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085573321) (lf 13355938164155175485482)) (node (node (lf 10920724715757726105608) (lf 3457357) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11732417495893935505438) (lf 6510157849) (lf 7584210991))) (node (node (node (lf 117108525670547) (lf 208915598770268) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 3506559) (lf 7449600047) (lf 7449600047)) (lf 954875284611965122) (lf 69825364451359)) (node (node (lf 85837127663781805736280084) (lf 3162371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996995749) (lf 136351925076026) (lf 103915996995749) (lf 103915996995749)) (lf 6241787981) (lf 130307766132963)) (node (node (lf 11476983971) (lf 3309867) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 6107586627) (lf 62129722712165)) (node (node (lf 128104984289417) (lf 3490139) (lf 128104984289417) (lf 128104984289417)) (lf 35738356162593) (lf 12765570287955624935450) (lf 140203773485231)))) (node (node (node (node (lf 13423018121) (lf 141303419363537) (lf 13423018121) (lf 13423018121)) (node (lf 129204227498147) (lf 3457383) (lf 129204227498147) (lf 129204227498147)) (lf 106115288670369) (lf 68725987057755)) (node (node (lf 84626873552489231146975240) (lf 1720444884026638398) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62126769446957) (lf 105564391079976) (lf 62126769446957) (lf 62126769446957)) (lf 44535120437257) (lf 1843297)) (node (node (lf 10805829783) (lf 3244301) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 196819963920422)) (node (node (lf 99517413499043) (lf 3391803) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 5704818709) (lf 139104396091627))) (node (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 3539313) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 1153061708313116862) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080961229026328744) (lf 119858847760436) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1663051) (lf 1153045214564942032)) (node (node (lf 10625612834976808796184) (lf 3162395) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1116998273120764056) (lf 139652607492186) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16040845519) (lf 1117024664621220008)) (node (node (lf 1324083581899038754) (lf 3227973) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9298023808194401697948) (lf 122059885166742) (lf 9298240007368016167084))) (node (node (node (lf 1220629) (lf 141303956300009) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 3375485) (lf 15906349229) (lf 15906349229)) (lf 11953868503918762827842) (lf 8265136760400524181660)) (node (node (lf 981886983952629915) (lf 141304224686273) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 837768498751226002) (lf 1966192) (lf 837768498751226002) (lf 837768498751226002)) (lf 129207314800843) (lf 15772459235)) (node (node (lf 2885984291) (lf 3227943) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648939) (lf 136355548954736) (lf 103916399648939) (lf 103916399648939)) (lf 132505178579145) (lf 130307900334251)) (node (node (lf 101716705222823) (lf 3162451) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 1549304248150851608) (lf 7449960527))) (node (node (node (lf 117110136316053) (lf 1711436585126035516) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 1245208) (lf 16040468655) (lf 16040468655)) (lf 1026937276964864197) (lf 123710025195727)) (node (node (lf 14832345243) (lf 3227907) (lf 14832345243) (lf 14832345243)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 130307497681061)) (node (node (lf 15235113123) (lf 3178801) (lf 15235113123) (lf 15235113123)) (lf 68723839311931) (lf 14698586323) (lf 68726792478821)) (node (node (lf 8560081976655523119240) (lf 3318163) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 122610379350219) (lf 1144046262788145326))))) (node (node (node (node (node (lf 548899) (lf 1657386792662171728) (lf 548899) (lf 548899)) (node (lf 58827026571307) (lf 3490145) (lf 58827026571307) (lf 58827026571307)) (lf 106115691389105) (lf 122610245066955)) (node (node (lf 954862087519248530) (lf 139104127525053) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 119856968712216) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 15101321375)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (node (lf 828761849185206420) (lf 131954281152576) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 55528357404707) (lf 3162419) (lf 55528357404707) (lf 55528357404707)) (lf 68723570860061) (lf 1728659) (lf 68727060930661))) (node (node (node (lf 147339658756124) (lf 141303419347121) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167022243) (lf 3178861) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 68725718605901)) (node (node (lf 101715631349911) (lf 141304358953151) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524526761) (lf 125355600674856) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614601) (lf 6510321745)) (node (node (lf 14966579355) (lf 3211535) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 128657088397396) (lf 106115288703129) (lf 106115288703129)) (lf 6375989319) (lf 136904835899593)) (node (node (lf 125906229469349) (lf 3277119) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 121510330671253) (lf 130307900350637))) (node (node (node (lf 3422773267) (lf 2023635) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 3539315) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 141304359002305) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 1153045214430625952)) (node (node (lf 123708011454623) (lf 3178785) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399003) (lf 138553498501216) (lf 34638710399003) (lf 34638710399003)) (lf 62127843418185) (lf 59930565173291)) (node (node (lf 11678310562) (lf 3227975) (lf 11678310562) (lf 11678310562)) (lf 35738356244527) (lf 6510256201) (lf 1957999))) (node (node (node (lf 46732801187861) (lf 1153058410315186360) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 3506557) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 1826911)) (node (node (lf 4093878299) (lf 141303419248833) (lf 4093878299) (lf 4093878299)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 1053967672365564066)) (node (node (lf 3422904355) (lf 3424553) (lf 3422904355) (lf 3422904355)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (lf 1080987069898670284) (lf 129207851638955)) (node (node (lf 97318121808009) (lf 3490133) (lf 97318121808009) (lf 97318121808009)) (lf 864796144299262110) (lf 52233044189259) (lf 8523735087)))) (node (node (node (node (lf 1597603) (lf 1657386792527724592) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 3424613) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 999920078253867162)) (node (node (lf 10268893331) (lf 139104060407996) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 131951596797976) (lf 26941189365801) (lf 26941189365801)) (lf 113263121064130) (lf 17114587355)) (node (node (lf 2214846491) (lf 3547567) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311917) (lf 6241820755) (lf 68727060930605))) (node (node (node (lf 13691617436) (lf 132506789224625) (lf 13691617436) (lf 13691617436)) (node (lf 1053944578930204834) (lf 3285391) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 140204310388959) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 123710025212065)) (node (node (lf 8191210140627843104918) (lf 3326223) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 136905372803241)) (node (node (lf 1026919682362613922) (lf 3408193) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139101174472885) (lf 117112082825364) (lf 132507057823949))) (node (node (node (lf 12013707411) (lf 1728691) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 3424633) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 139103322218709)) (node (node (lf 120409073885339) (lf 141304358904033) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840787) (lf 1572928) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 123708011454617) (lf 3457315) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584834534455804051498) (lf 136354743648356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12396716465226540220488) (lf 13355938164705535475754)) (node (node (lf 31339370061863) (lf 3244363) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956063) (lf 5704851481) (lf 62129856929839))) (node (node (node (lf 99516071190675) (lf 140754200363192) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 3408255) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 4093878293) (lf 9482770506746634698944) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 1603340847750594596)) (node (node (lf 11476967587) (lf 3195179) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 128104447385737) (lf 3359067) (lf 128104447385737) (lf 128104447385737)) (lf 1144019871287591070) (lf 52232909905947) (lf 140203907735759)))) (node (node (node (node (lf 145140366901257) (lf 141303419363561) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082665643) (lf 3359079) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 1810525)) (node (node (lf 1253401) (lf 210015244632158) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 98967321215016) (lf 62126769446959) (lf 62126769446959)) (lf 5436416071) (lf 17114587343)) (node (node (lf 6375596059) (lf 3227913) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 128656283091016) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 196819964149798)) (node (node (lf 95119098552483) (lf 3522869) (lf 95119098552483) (lf 95119098552483)) (lf 95507501207548606221221916) (lf 46734814781461) (lf 110016824881924623630434348))) (node (node (node (lf 148439304618014) (lf 9445818464107209818288) (lf 148439304618014) (lf 148439304618014)) (node (lf 3020251173) (lf 3457393) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 828750302635278472) (lf 1153061708850118878) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607917) (lf 105565196386356) (lf 132504104607917) (lf 132504104607917)) (lf 1044945627757707400) (lf 141302345474257)) (node (node (lf 35736342732825) (lf 3277077) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 1117024664621449384)) (node (node (lf 2751782947) (lf 3547567) (lf 2751782947) (lf 2751782947)) (lf 139100905971869) (lf 14966907031) (lf 139104127590605))) (node (node (node (lf 12013756563) (lf 2089207) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 3539321) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 120409073868947) (lf 141304224751841) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148170899) (lf 1835104) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 811043)) (node (node (lf 1008911880453079192) (lf 3309861) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105016045559987) (lf 136355146301546) (lf 105016045559987) (lf 105016045559987)) (lf 132505178595529) (lf 131407546245323)) (node (node (lf 10920724719606218145800) (lf 3178833) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11732696719070832476190) (lf 8120967193) (lf 69826572574799))) (node (node (node (lf 117110136283283) (lf 208915598770236) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 3539327) (lf 11879702699) (lf 11879702699)) (lf 1026932878649893058) (lf 12913153249393756454942)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (node (lf 103915996995733) (lf 138550948364346) (lf 103915996995733) (lf 103915996995733)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 12013854883) (lf 3326251) (lf 12013854883) (lf 12013854883)) (lf 35738222026805) (lf 6107586579) (lf 68727060930667)) (node (node (lf 128105521160329) (lf 3277149) (lf 128105521160329) (lf 128105521160329)) (lf 35738222010417) (lf 12765561280206010400794) (lf 1144046262788374734)))) (node (node (node (node (lf 13423149193) (lf 141303419347177) (lf 13423149193) (lf 13423149193)) (node (lf 129205167038635) (lf 3359083) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695665) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 1720444884026638398) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 109962437656616) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 6510338141)) (node (node (lf 12819112095) (lf 3260685) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 1612349146315407398)) (node (node (lf 125905692565667) (lf 3440955) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 51132995510293) (lf 132507057873101))) (node (node (node (lf 13825851550) (lf 811059) (lf 13825851550) (lf 13825851550)) (node (lf 4094042157) (lf 3359091) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 1148553160883421374) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564880044) (lf 123157382692916) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 50032947060803) (lf 1013431976714698912)) (node (node (lf 10625756950164884652056) (lf 3195163) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1116994424494424216) (lf 125359358771296) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 96218610196643) (lf 3293509) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 135254830104726) (lf 8855504637150434525356))) (node (node (node (lf 29138736029715) (lf 141303956299961) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 3391869) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512800755778) (lf 9298167940976811344028)) (node (node (lf 981886983818403986) (lf 141304224555201) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 2031736) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 15369789635)) (node (node (lf 3422855203) (lf 3309863) (lf 3422855203) (lf 3422855203)) (node (lf 103916399648923) (lf 138554572243056) (lf 103916399648923) (lf 103916399648923)) (lf 132506252353741) (lf 130307900137643)) (node (node (lf 128104984289447) (lf 3277139) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117039) (lf 1549304248956157976) (lf 7449960495))) (node (node (node (lf 117110136348821) (lf 1711436585126035516) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 140202833862875)) (node (node (lf 10805813397) (lf 3260675) (lf 10805813397) (lf 10805813397)) (node (lf 101716973625493) (lf 119859653066816) (lf 101716973625493) (lf 101716973625493)) (lf 100344827939109294114947140) (lf 125909316706469)) (node (node (lf 8338730055520019054755) (lf 3211569) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 14295916739) (lf 59930565189709)) (node (node (lf 8560118005452542083208) (lf 3342687) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 122610379350171) (lf 1144045712696787118))))) (node (node (node (node (node (lf 141841429446674) (lf 1657386792662171696) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827831877675) (lf 3514795) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 954862087519273109) (lf 140754468831452) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 123155503644696) (lf 16040583343) (lf 16040583343)) (lf 13490512067) (lf 140202833862863)) (node (node (lf 14832607389) (lf 3449251) (lf 14832607389) (lf 14832607389)) (node (lf 846776247694688404) (lf 136352327729216) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 1062977070778040516)) (node (node (lf 55528894275619) (lf 3195187) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977645) (lf 14698569923) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 132507057660081) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 3195245) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 68725718605853)) (node (node (lf 101715094462601) (lf 141304358887647) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 12986944728738600452128)) (node (node (lf 12819095703) (lf 3244303) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 125906229502117) (lf 3309887) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 120960574963908) (lf 139104127639757))) (node (node (node (lf 5570256915) (lf 2023603) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 3252619) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161633475) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 141304358969585) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 1859683)) (node (node (lf 106113677893785) (lf 3211553) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064487979) (lf 139653010145376) (lf 33539064487979) (lf 33539064487979)) (lf 62128917192781) (lf 61030076801099)) (node (node (lf 1384489) (lf 3342663) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 8120967253) (lf 7584211051))) (node (node (node (lf 10182836931263069331474) (lf 140754200477880) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449485359) (lf 3539325) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 6241361947) (lf 9482770506747171700960) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 1876069)) (node (node (lf 6644129827) (lf 3457321) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 1080987069898670280) (lf 1071986469458690250)) (node (node (lf 128104984289445) (lf 3178841) (lf 128104984289445) (lf 128104984289445)) (lf 1144019871287689390) (lf 52233044189211) (lf 140203907735787)))) (node (node (node (node (lf 13020446866) (lf 132507192107241) (lf 13020446866) (lf 13020446866)) (node (lf 10994736874783114616866) (lf 3457381) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 10671562903) (lf 1153060608667254972) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688749) (lf 136349643374616) (lf 62125695688749) (lf 62125695688749)) (lf 1646665) (lf 14967070879)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542169) (lf 119860189937736) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 55528894341157) (lf 3424565) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311901) (lf 5704933397) (lf 68726792429645))) (node (node (node (lf 385055) (lf 9445818464107210014928) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 3375473) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 720660063086346376) (lf 140204310388927) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132504104607919) (lf 139649252048936) (lf 132504104607919) (lf 132504104607919)) (lf 1044949476249747652) (lf 141302345490641)) (node (node (lf 1318945) (lf 3178773) (lf 1318945) (lf 1318945)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 132506789159081)) (node (node (lf 1026919682631049378) (lf 3440961) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472877) (lf 990909030104334484) (lf 132507057823917))) (node (node (node (lf 14161191059) (lf 135255098540210) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 3449251) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 141304358904001) (lf 102815008776339) (lf 102815008776339)) (node (lf 11289668610479358230546) (lf 1638472) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 864779649745649816) (lf 3178789) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11584834534455804051482) (lf 138553766936676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 114912858317001) (lf 13355938164705535279146)) (node (node (lf 31339370061861) (lf 3293515) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705583) (lf 8120868889) (lf 8523751535))) (node (node (node (lf 117108257235091) (lf 2072701) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 3441023) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 6241361941) (lf 9482770504547611443392) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 1603336999258325028)) (node (node (lf 12013838499) (lf 3244331) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 101716705222793) (lf 3391835) (lf 101716705222793) (lf 101716705222793)) (lf 1144019321196232862) (lf 12765570287955625001034) (lf 140203907735727)))) (node (node (node (node (lf 110512261243017) (lf 132507192074449) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 3408231) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 53332555817045)) (node (node (lf 2214797333) (lf 210015244632126) (lf 2214797333) (lf 2214797333)) (node (lf 35737416605737) (lf 1376296) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453641) (lf 17114587295)) (node (node (lf 6375858207) (lf 3178765) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 5436465227) (lf 1612349146315407398)) (node (node (lf 99517145063587) (lf 3277113) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 6241820741) (lf 110016824868412175078228012))) (node (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 3482023) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 828750302635262088) (lf 1153061708850118846) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132504104607913) (lf 109963242962996) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249747592) (lf 123709890896033)) (node (node (lf 53330676293661) (lf 3293461) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845361676440) (lf 136354072559706) (lf 864792845361676440) (lf 864792845361676440)) (lf 14966972615) (lf 1080992018976014504)) (node (node (lf 3154452519) (lf 3178821) (lf 3154452519) (lf 3154452519)) (lf 7084401006900703232156) (lf 16577716375) (lf 139104127590573))) (node (node (node (lf 14161240211) (lf 2039929) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 3187075) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 837756402579759250) (lf 141304224751809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 1867876) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 1335331) (lf 3326245) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 138554169589866) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 131407546245291)) (node (node (lf 10920724719606218129416) (lf 3211601) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405487) (lf 8120770585) (lf 69826572574767))) (node (node (node (lf 99516339658901) (lf 208915598639164) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 1026937276696404162) (lf 12913288357932668928030)) (node (node (lf 10537361557) (lf 3195139) (lf 10537361557) (lf 10537361557)) (node (lf 99517816152213) (lf 139650460008506) (lf 99517816152213) (lf 99517816152213)) (lf 6241755205) (lf 128108474425509)) (node (node (lf 15235080355) (lf 3457325) (lf 15235080355) (lf 15235080355)) (lf 35738222026797) (lf 12470404363979179180050) (lf 62129722712141)) (node (node (lf 6789194545579406164104) (lf 3342685) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 12765570287405265141786) (lf 1144046262788374702)))) (node (node (node (node (lf 368669) (lf 132507057856721) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 3391851) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 51133398294605)) (node (node (lf 84122774184073) (lf 1720444884026638398) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215908654132681343016) (lf 116559507521576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128106595147973) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3293453) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 119860995244116) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 125906229436579) (lf 3522875) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 12544200348022960848916) (lf 132507057873069))) (node (node (node (lf 1204243) (lf 679987) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 3391859) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 141304359002361) (lf 50031738707987) (lf 50031738707987)) (node (lf 1080969475564880040) (lf 125356405981236) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 58829040083011) (lf 1153045214564941984)) (node (node (lf 106113677910173) (lf 3244315) (lf 106113677910173) (lf 106113677910173)) (node (lf 1116998273120665752) (lf 128657893703776) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1712209) (lf 61030211084387)) (node (node (lf 95668787273890) (lf 3342661) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 135254024700054) (lf 9298240007368015970476))) (node (node (node (lf 46732801122323) (lf 136905775456441) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 3416479) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 1286173) (lf 141303956250849) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 2064508) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 15369789603)) (node (node (lf 6644080675) (lf 3326247) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 139654083887216) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353737) (lf 131407411962059)) (node (node (lf 128105521160359) (lf 3391829) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 12691900407449651839000) (lf 69826438324303))) (node (node (node (lf 810733705035423890) (lf 141304224653533) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 105563317338136) (lf 12819226795) (lf 12819226795)) (lf 4899528771) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3293443) (lf 12684894365) (lf 12684894365)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 1351717) (lf 3244337) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 14295916691) (lf 59930565189677)) (node (node (lf 8560118009301034123400) (lf 3375457) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 121510733439179) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e647c8453177125d65d38034920725d4263890313a1353e3a9874d09de131a6a6c06105d1352e0d9871497070c44162837505cd245e48b8024949b2e0c5264b9d859223d647a8b9c9a930f0c1b984249a8f1dec4394d45871621da6a1c06305d1350622b8d3f8dd62e0c5064c6d8b0231b269ec207041617c42f780bb017e13142608b9891370f2444d49c994ae27221ddc43d0a0211e21dcc3bb004e0ee269dc57b0c19318e46d8d3918821ec46314d399116222469bc6571951330e2ae8cc29a6b014c0494c4187623102699c50b0a0e1c1a697cd2f0ca21ed44434d2f98ce34ba698c14b0ca61afa697c8871112194c6204d2d97ba137a695c8b511720f7c5f94d298a2200b432987c09a4f14342394d258a1a11e2690cd1d0f6a1edc6904d239a3a1ecc3d88d21976a00b468fc3b1111534764438889075e2ed268dc11b024e10925dac64917693466245844a9a2f14d42948836943b243c50e8a3d0e9617ac4204d158fda155441b4d13865e053405a4d11875a0c0a677c8490b592636677898c9a1f1a0435d4d0d94a22162685c4630e1534260de81fc9a0334044c64d078c9a341623785b09a07095c0164d01920a33fe525885899fb22243248b9299f70cb44334cf790a633da67cca090f9e243c534889e99ef0c2c4334cf590e633ce61b8a5a98971f3c6254be58fce2f92678ca6110e533be52f896299db0e2c6174ceb98162822484c897121229c24d2c03507a624a451689a499d30694391870899cf1b6c4274ce58db61e64384451d8a361472671c32318f931361918c4c99c30b441cb830099bf0c8c15b841e925b00d4481892c99bb0e041a74cdb90961da266cc0d50c2532ae2c08caa99af214c4334cd58cca2262669c43b091933463d6802c999f0eb44454969921a25a2666c7e3112925965278964999730dc5044cc985de331e6608876998b11bc3834cc38f5a20e2654c7b1195133065c0898e997f1f3c65ec6c90e2532ee364871899731b243e7871493ff225461b89fe988b22dc62288b8996f0a0c01e4cb58e3e218a659ccaf1359147628e889499630c9c43349e593ca2162657ca5f131932b664a8894995719e42de4a0b94be282a654c7b30059329e4298bfc994b21643e78c3a9947308444b4ca18f9e225a64fcc951131327639588628e3b1f6438e4c9b88d6169a64cc907149924ee52b893a992f225c64aca69121e324e52488589923293452789ae991f241c5268858991b1cc461f4c8b82560fb2644c8990a4e225a643c0350186249449eca59127932163c28c04990731fc4c54c819872226263fc90f14d2226263ec2b7084d31ee1d1836a98f30bfc3864c7794d2243c517880698eb1fb42ab883498e711c40164c7186f621da4b3c90912cd31be420898b14d628f2636c68b09b6184a635c6790c1931a623285a698cf1edc0164c5190aa3142632c33110c9318e32a888698c3297c52e4c5f8c36241452e887698bb214c62dc8e310c5316642988c90d061b0c2de85c10b0614ac43184a30919315e193886498ab0f6c5c74c538cd22262628c579189f1a0c2de4c4d856e10a2623c57b188d312e4878a69112d312626e8612988f18e43064995921a2652622c69718871fbc01e4c41875e00b24f2ca4b14be2634175490b92162792507c8d710cd278e5078a3713c5277e52f89de987f0cac4344c3d977a264261dc8971873292461bca6b14d130d66058a48986729345278a3298631a342e14c2f8c3621da616c4810e2530ae36486ee92b7291c4ad4c29869a26664878998984f23144434c258e4211bc25c4c238f422222610ca4f14dd307e34286c2938b291c4e24c1d8da2210260dc47d0e2530662bc85be982f234434186c2979f2f3c4c64c1591be218a609c8c518230eb44444c0f928225c65168970981b0b141c082e6981729ac50a4c098a1a00b2603c4570ddd301636486ec980701d42d54c01875200b25ffc56d10812f762818bdc97fb15e42de4bfb84c208325fcc9c914ae26da5fbc70b0e12143c3d7802c97eb1c2c384850f08e52fce29c8be697e308943b74bef8d961dcc3a64bed8d961dec3a54beb94b62fa65358a1c97cf0a1c01e4be590a2231c45a4be38d961d4a5f0c505049e00b25efc5050c212f76282888697b721341ae860c97b308541b64bd787c60f8401e4bd58dbe213a5e9c7ed118222d25e8ca0b179f297c5254bcd946e286a5e5c17f0e192f2642a83e30d2e22f25e3c05b05d52f16083836a97870dac095860c978303543064bbf8dd62ef64848a0e9777210c3b34bb991ee001a5dbc70d0e0e1c9c0d44b97800e063c5cb4bb58c8e00b25d9c3a717252ec616b8baf85b2003a5d6c7690ede096c5d5c50500592ea626a802c974f24945d2c025174723e448c4ba18f8e1c525cfc8f500be2e76479800697371b8426e876c9733001c5cbc02511e6295c48b4b95806a152c4918a5713a92e4e3d487a700592e4626d86910c152e3e168839706d52e363c28b8b871621d25c4c8591685121624284d708952e1e003803511ee29644924b85924a00d25c1c8731703241c5304b7f9082216451e8a6b14912df6220843d0ecd2dee03a85ac96f311a42d64b77832e0c125bac07b0b592dc65b88b6896e70c445664b7196d606945b7cacd16db0c6c54b4b6b86160c045b4cacd06222ac25b3c0f70059) (ReplayFast.packedGroup 6 0x280e51a8a37140539ee73d88049d9333cc6f74ec78e4e3a7a762c7cf164d23de47b8006937b27ec4de4ba3804a2e8c4be4cdb99b60da24ddca4713753b0e1118368937329644dc4ec1873a222275fc77316493af602580f701093aee0ba817306d13ae600b80b49d6f186c4394eb599e621d2759c37314bb297c52e88749d63092c1b44eaf8ab21af2756c6691d571f6444a4ea9844a0da2753c8450b753a9624385be9d47199444a4e8590a63a12750c2d106d13a7e42988689d3b06946704e1185b2384274dc4870b713a660a380b69d2f1a3445e4e95851606cc0fb4e938b02213a741c8531d053a3e23e8e8e9d23046407a81509d1f14fc2584e8d8e5a2192745c72710c93a263c288749d0f1e1473e4dcd900a28566e68a149d0b1cc44354e838e6221a2740c4d9089539fe472855f106d39f64038e7b90ea39e66308a309b4f11b43834cd186e20da407c8bac8f771ebc66847b98f7200ac3dd405780ae369a4e0ca57138139de37686f10d9a116a73ac8971ce70f245664e718052009c3de4e6f8af6190c4458d3b1947182c12d8bfd81f22f7401643e9824e04ac5fe43e787d200dc1f34a1999462862736c281045139ae32b86550059398e3288653005907a60f581e909713966014802b076d393e2a487c70eea201261ac859186a1c6262cc3050602040c0404c4595de0dec581480f90a631644638c45118e39244298c59101e398c3f782791bee1a0c72c8e4f106a2ac45678ad519520ed469c8e698b8a2b42733ca3f1081398e4298c59118e392401e8697024e398c2c1848d0b8139960cc87089cc7214c34b81270b79203e4298c59118e203c72dce471ca71fbc1f088b698b31a545e94bbf855a1fbc41b480f918e392462c8d710f561dc442988630e5a203c6fb88b70d1a1a0c34a86971a7200f41ee8e551ca62efc72d837515f62bfc730c5c515f1396e5738e5795ca17145754e5395da2c041ba82c51ca539264298c9c98b3395c3f787ed0fce231c4298e4918b21a342c08647117200f409181270c26170c22184e098b3392408388c71cae1fb43f78e5b0056214c01e8697117204740938c5917fa196a72dce49020e395c3f787ed05ba0edc72d8e5f8d2e00f272ec71f0e1d396e42988c711720ffc4334e4990a6231c72b8e491add395e46388531cae218a72cc831106e1ec42b04e57918e214c45b8df70d2a1a5c72686830d1a1c7c395872d1c9e0dcc1f28279106a1dc44428e3f17fe394c72ac2c51595394e56b8bbf977e30f4728c30d15992efe3648a9d15422efc54f4bff8af216aa5dfc457177e2ffa727c81f0ac214244434e4d87ba00f2725c5091069392640788629c8f00f45eb8697117130f60c68c3d1b49391609385c29c871834307844709c1248e52b8922977f2efc5214c3d987a0b9a720c43d09c133ae3898ceb0dd538fe0818ca89c7b040c2d54e3b917a22d41ed88f09c730a6c4064e37858a0b9a715c8bf1c5538d642888c710c538ce3b888729c630a744064e2f8d923782716c2fd0e1538ae42888b493c3293c4f04a0d949e2832484ca230792242250dca1b14e138a646588669c4f23846584e258eca184a711c1710dc9243e3c2890f197d388653788969c3f002c0288d749a93352444b4e1d8eca0dc270dc1a503ed386602a80d69c2f1f143b44e15865e107a709c3c3112d3846028836a9c1f0b6c42749b19c0a26c2610c841112a30845204e0d997e365c44c4e0b8f9e1c4a704cdbf18e1381e538880b1c0b28dc51a449b8936075a701c8550b71380616a884e9bff1c846624dfd90aa37ee2bc85b89bf30f2444b4df790aa22d26fac7731aed37ce3908838924f249c01a4a1b946e286c3894df18f8a20d2502ca07140937be3ba88729bdb002c06a8d749bd7215445e4de990aa213a5f5cbeb0e99379e6df8d449bcb11843994de3909a13745cd83670c2537863c286ea9bbf21542de4ddd8c2a37526edc38110ed37661888858915b22b43b34905920a29746a2490f942a243c52d88729baf21643c28a4c9bab36fc43b4dd39816296a6e8c83d0e29373e533899505cd29a65348dcd94d628ba6e5c2d106d5372603d80b69b8f33cc43b4dc590e6370e67988949b83293442c4dbf991e29826dec5a5096136ee3e38db98da21c4a5f8c6e317e136de1b98db58ee222226d9c3c3116d360e23e8d829b53016c6d44db18786201c6d7c7c5116d36b603a83069b570ce403d833e9b5311342d64da79b1e213a6d2c18d18091d863b083709b47214c4314da18f9e2252483ca19120e367e53788949b3b1fec3b34d9b8ee21baa6ccc06305d5365e5378d95949e286251ec841147a243c4c58a0905d6166c3774d9386ea0d3a6c8c90f147a21026c7c00900161b926c6c37310ed362e0c68c2a9b1311f42584d87865a02da6c2c29d100d360e3e287129b031f2444a4d7f8b12035a6becbd10dd935ee31e888a9af31ef44464d778d961bb26bac4e10c2535ce1e48c529ae323044444c3190aa30c26b7c8c1110d35b6372884e936729d41fc890d921a26ca6b5ca090dd935a63ec87129acf2e046a84d658392201a5c0cb811419358e2a488049ac315244064d5f8fb21c526aec7c50e29356e22a86ea9ab318ac4394d5791b2223a6aac7711119354e365877d08b21baa6a8c77b10e92ee63658ba78ee61baa47bca5911ed)) (q (ReplayFast.packedGroup 6 0x4a434c85151fde0f241ba82e91c6e0d341a783f702b209841fc8043086e04345c34ff18aea15cc05e8b869fdf219c56785d31fdb29ec1998acc9fd70a744054fe996a6152458a4fe78f6e1b6c4448257049a1c343b4876d08d214d46964fe592ee17bc2f88c210da613a428b80bb1fc713247f0c9c9122d3f7e42988670616218c2bc8bff0b4e016c37f82e906e6223a7e4c899112a0f243ec8fc89fbb1b6c3d08767110e22245ee8fdb820e196a7ecc90d14e93f5e38f87089fab0a7418683f69fa70ccc4364fd185d20d3c78883f901c201040868fcf818601a47e6c933127d308636887d918413f2e7d58b149f931f3c5a98fab16093f1e14e8d609f8b15f4234844a9f773eec44a4fc38da22d227e0c7d916913efe44c88950fbe1df43bf837f1f7b0f441e789749f772c1c3ec8fb69f730c5442c4fb79f562d527daca3713163ece3648d909253062c1bb8297040e24a27d8c0bf17313ebe6c08aa89f5b39cc56c8fab9f3a195c32a8fa9972631044444fa788ba001c4df4fa5858a267a7d1c33310cd3e8642888b89f3f261c5f48d3d0e9924a63bf89289f3b221c4458f9b87622e4a7ccc99f14d93e5e00389c69f2b23ec4e64f938d92267a641c3c9190628da7c8c93d17093e3e7c7831b06222a527c7ca9b062a2ad27c6ca6f19323e2e42c8f89952e0c545584a3786ea28da7c3c2170ed53e162d6843b0b7d3e0e5a1861b166d397e34a8e5e9f0314b429b84b69eff003c22285be9efb08946684f7b8a8e150c4ba4f7980fa0eac1814f77952e0c7c53d4f7595b21dec56b4f739546174454e4f71824a03627b7c11f02a13db63dd802d1ed711c43864f6985020a140be4f67844a3b943b44f659dca1d9a7b1c03b0a663d863b78a03044d3d7e29b85330895159e29685669ebb04e43534f5b951a38c453b4d5f8da2357a7accb3f0c362cca7abcacb1eab39cc44c4f499e923d4e5ac877b16a13d4656d8d8115b13d3e5ac8b5f1e9b1f1c3a54f4b824a035a7a4cb591e8a2d427a3c6c90ef61baa7a2c6cb0dd53ca67948b530ef62d2a7a1ca93168e174c58e4f418a761a6479fc0370ff53cf63718f3b85a6213a79cc815103a1d9a79bc57d0dc2213a799cf331e6b3cd42e885d7150d3cd658885d515013cce5a18a8f0ba62c62798c46109613cbe169884f02e20c02796c30306120b4c0d54f2b952e0c6453d4f298eea1e145a44f2795562bcc5628a6b16993c9659e85d515113c8e56b8a4515613c6e006817909be1dba4f6c9ed1e3621ca790cf1f0cbe169a78fc5ad020a169a78ec2d50afe213a78dc87507022af430d8aba9e330aec12a8f1384921da2733c43d08ca295a521c00905aa290a697cddb10e61e1455f4a6b87021e145228a5f998221d252cc02901ad295e3b38a030f85293e3b48a478e1a27ce0b689f2948b06346064a4380ea2906182830304ae06aa4f6c9ed10e528de162830d145b06341734a2789ba112a503c72510d1280e3b3824f0edd27ee09c831907f927ce12581a893df2df436d847109be1d9a4f6caeb0c362ba24f5c18b180927763538a031019276e46e8d2e935309d4789402593520092003c9a9000d260e4d4898292af26a44ab495f9352257a01ac9fb006923fe4fd88fe93a727ec4f549cf93f6273a49bc9fb126d2476516891c920328b448048fd945a23f247dca4711f5254e52389529267291c4994915948e24524a1ca591285272e52c8a26936b29644e5496d94b225b24a8ca5912a124c652c89309297295c4a5492b94ae24aa4b5ca5712d525de5278976933f297c733499b94be27ba4c4ca5f133524865358920930f29ac4f64247936a091a4c2c9b5133d03ce50380f292f3281c4f944fd946e13f2494ca37125105a651b8168908329144204977948221024a6ca43108115de4ee85769297276c2bb44fd93a613f2167c989059d250e4c382ce92572614167424792f2091a494c977048d05a64a681689243252c0b440f3928603ca01ac92b006924764948034804b2484012491b92360092480c91d0049001e480800691ff23fc00348fd91fa001a47dc8fb000d33ae3648cea80af015402b4e1f8b12387a6f6c5891bd9348e46d8d22986b1b2461a4eeb8db63baa38ec6d10e3931963938c6498f70b4463d4d3191ba34c278bc7251d3d0fa642983e89d83235c7604f15864e338274ec3231d392fee1198bfa9c83140472048f3800e064c4798a57129d3c4e12482bc9e2304e418783f89e1f041c3318f0d80560f02710c7c91c413c2e26d860a9e13136c3b64f078a9e12c2782c68b0c153c0e470872d10d93c060a686c4983b29a444b4a3f94be28fc60e4eff89b61d9a77ec14708513bee29d852d106d3be6418852f10713bde24888049deb136c29e4ef38b0216e2778c72710d1288e51b8a229dab005c05b4a1f8eba18424c7ca4f131d249652f8a1e92333b643ef8035124a296448c8ed50f061e040124eef8fb22c92776c21505113bae3d187670a021c1a52eca5d14953ba6092836a9dcf15743604ee58f3a1e7c0164ee397262222770c21d06d1248e49180349dbf093c1144edd90aa1a0c45c4edb8ba22c3276cc6311daf0e4c43b4ed590ea21cc1c983910c5e0092769c66f11310186030839305d13b4607782e8923f00944fd891e9d9f21341b54ecd8eea21d2765c61b163d28d6418850b106d) (ReplayFast.packedGroup 6 0x25b410783530082030a825c6db0f4a1c32824c7870a8e2012822c6cb0efa1d3280fc18d0d9236943f2901e9f5f04ec3534e3d9f5e190c4458373068238f482290471a423eac6918b491b022d2a823c18d1a0238da822cfb71a4636045ad4e3d8c86222c443825b0af638f41db5043831a1bc281bd04314dd3ebe321888b06e6221c2bd82c506822aac6518faf14de410c7c783b118822f742878611206e16ba7d7c6430af6328c332889907922a6c7d58d231f5e2a9a821c98f20830ba481fc05b0b5540ee086903b15bd3f4653a890d14da2624537898f058a0f241ba8fd0a07740ec5684c8784da321a81ec933124d328e4458887194618327e7c0411f9d3ea67ce86470c923ea281dc3411cdd40e62998e40a05b40b41a74e6f8c86222c443825b0af639bc81a8103005a2f74308903780963d2a81ac57b0c8616aa086c10d156140c636c88f720622e12819c315192940c61e787e1112d04360868ad4a05b261453a410d821a2b82815c5c716c518662e48a92851b0a2c405410d821a2a5c14686190cd2171c58f46298c5a18a45d24ff7862a3f761628ff68c33171c30c4fbf85d63bbe41d85950ddd186654b8315163e2cac42c8a4b1492282c657899b186e226444a8eef0c322c8a777c7c51fba3bba30cc3c915f60c540c68e371f7e0dcc1a28b251f3a222430a87710be220ec376428d95be0a348088618a05310cc22e47438f9e39d230ccadd11320f244299028851b29cc5028a6d133629bc16283410c322ca459b856d0c2e19a44bb85c90be217bc36380bb017e02f425d9025169a091c5aa8fdd0f422224443876d020e0934140865b044e14340b6870c848f10e4536899b14ea34f436c84c109861d0c47b88f5122e2e141be8189051a091a812c43919061b2c36788f7000e251c4e8813b0d4e13a428b84c88c3329c470282c50c3219a4337866d163e40945988da30e3e1c948158b35161e2ccc3e78549100a202c3d0823f053a0a4c4448afd1246310451284e70f2d40ae5378d9514da1c9458786d11ad2357c4cf847f0ae2402a812c85314de263c51b90248c33186458f902b1662214c816502f8ade15c447a502d90c61c942e28b0ea057214c641902595fa17247d18a848c33214c812861920532b442e48fed9fda219a813c33314f5186653a890d14da266c4c48a6f131e0b141e48375061a3c441a78e3705d20d341fb80bb017e06040c48291041e25cc4b78937123e01a430c856d0bde25dc21c88faa04b0b1456890238ada3082810c1c91abd3eb62e38aaa821b2b540868ab09b6b15d447d494b87920c6c64f410d95c204344a58a971f5a0c546da8b4f16622d243348fab160240761e48c9e9b6b0c5442c8a4b195e28dc6da866916722ccc7d58afc9b6b063418a82c510b2292c65782e7149230dc2bc8899068a36d480e8b38a03f1bbc5c284f91749407665782eb00b6266c2d586670c2a20ec2f84db5831a0c5465782e706e615e46da501b96063fee444888b0cae2e4a6daccaf05d6016c50585ad089a36d43784fad95ae404456f8c831ff61b240c682c50af2214c433830b0cce29b47d68898a02b3e3c42c494b952e2b84086894a9f7f0634365831510b2292c5248a0b195e30dc3768fbf1c6d252e162857912964054332866916622cdc365818d10a616e4433847d0616199c50b8d68a02b40545368eaaa0330a8c0eb5015a02a2b5a80bc5790ccd40560c686cb14161bb43be86ef058a267c2c587d9112a29bc6ca8d5f0e2606d456984310aea23d44db849308b5252e162858b062a40543348b310d96063442c8a4b141632bc4cf86ed0dde0b9c17580430efa1dfc218837f1296245a80ac3151ff9404e5248c371d553eee2e88b129b5321645258667941632bc3778da905d504360868fbb0cce2d1c5a28aa3165e2d0c55e8fe7062a19c43398169167d199e7dd8667202319a456946679f7604345b18aaf16ca2cec5648fe7062a199c3358b5902d32164525816914a1082e36b8573133d05a65e682c50da2267c2ba857320161c543ee892711f6082c0c08168a01706dc0da8b869f7704342bc8fbb16c62d1c5578b6515920c541628859149632bc2e88b1d08de402c2d68b0b00b6403e1ba82e8a01b174458e4fbb821a3eec5a28aa316862af47f38315167e3ff63ec8cac9f7704347dd8ac7155a2d8418a8859149230dc44a87cf0fb22d745ab86db0f3237fc2e88b1a9f773eec5628fe715823f263ec8f8d11293eee7dd8fc914de32647fe8adca01715e423785a7200f19547358c410f6e22227fec5791ffa11bc2d38e6b0f6e1c3c12b88889f93226444a8fc907921f6463190069f773eec804ca6f19323f2e7c58adc9f77226444a8fc907921f643908fbb0ba23f2a803cfe716054016385870704b206a2801cd330ac140065558fd516b53ffe14e83f69f973f2c57c4ffd90b20c547b94ffb9f6e2c1a7fcc5a7111e11c46204ff786fa3fd60c482e6821b043456f4f43853a27ea086c85310c61c9438f8867021a19946fd847d1fe62d1c5578b5f163a3f9c2a48b590da21f1c3898c0b145e3d0c4058333053a2c2a7f9cad31fdf19a456a4fe78f423f9c7efce6b110d04365588ad515c20b1442988670616218c392871f0af23f245378a6d14ea263c6ca8989121a3f7c7358fe715b21f6461086d11abe1c4c23e85b90b7e))) (q (q (ReplayFast.packedGroup 6 0xf4402380c31282333448e4fad95c204347d6907315a91d261628a6114b6263c4bb8999069e0d340b38749041e007c0c480c300be0bb2851c2c5070242846448a6f14da263c630898920b23f746ed834f0c66427449d8916a1430b141c0891d124625048508ddb10ea18cc31a891718533f7411c8c29131542861628a6114b6263c4cc909d069d1d0655182c507022d0c18a9047167a2e245258a4918c2262461b8875069a225c3b8874104061f1483f8769167d41ce2f082c5070218ac6ed8a6114b6263c4cc8c37069e0d3444b889904da19bc336905f0b8a17248398a9d123a214c4a0909d061621ac3e7872b155141ce53085e1070242841869072a14309b44c782c51c6e3f74174909d0302163c4a0897712e21d24107509f80ca0bb284ec2c520b20ba402f80c29f5b04347d68ad5152e39cc84e831320fa29ea84ec62b1bb629844c782c507020ba4031909b94f641f47394fada1363eb4551509b879e0f442f0905f1686426618a8859212b0c541628381149629246308caf1312376c43a8ff71c6e416417484fb0302017c2c98917123623ec6c8893b12d61b5c0619091841e0d4a086c10d1561423e2e48a78a11b1f3c5615087911622243db8bb4a107171c55e48f9a102364437782cb11f1420636786cd11ed04360868ad4a0ff1b6c3ec8b3ea0eb24b44fe8674a0e32d043e48b3e821b043456f503b8b922a422b7c56f0ae223da7c8c6db0e11043681d810d1f222b82830c37520c135ae6c88d6aa0df0c5456e506b81721832138c26704e20742834cd2116993e467c8905f8b8e2b727d9c37311153e4654b8f91061a3ecc56650218ad636427d9c2c5152e3ecc1898d1d20ca348c5c990210f9241f45464fb3a0ca0c4c1858d1d1f661994838818d20be282461b889707862e4c81086cb1b2215ac651888520fd3ece44a8a711c0a29bc6ca8a0d1a3a3ecc838905f8ee23012810d07d15153ece832818d20413e4654b8f9120d23ecc835866511263474162834120be222c1b98e3713162664846505fa0ca348c2e48bb50c8e1f1484787c90c8e2ed45c9905f151541ae68e9083152e3474835889907864202835c771058a29bc506898f20e93ece54b8f9120d20b14843866511263ecc835899d20de222c1b9908d869e02e4845c5810c1941be8378771058a192484a837518793ece1a087c5058a222444383731cb2192471b83b7131632bc1298999135a0d3c05c9091211a3ecc5808f11211542463e290931e220fdc14e908e9f6720c441a872b0ac214a4309856b1f65421e54b9069212241ac5378899079242543249099210e2c0284cc88b06e62a5c3b89097858a30f284acca9172641b2835ca0d131e38dc1b9837520d6222a848c34111120dcc71b898b210b30dc7ab5069831a4214834818d1eaa1994337909120df41bc3db8bb520f541be2c08ca30c9232a48375091831a1f141a08889110e396432483b704a64244580908d21271f3c58250919112094c443864906e6224c332818d0f8a0d048488caf135a3c441fb908b053a423484750919112094c443864906e606240c0818d0f8a0b142f0834120b20ba402f806321164234847829d0f921f5c1fb89ad13120d3c1a680c3181e083a847d05f1519423638f8830a117417c54450898b9229fa843c7a10f5641e65818d81160941a60c6908520d20f4483c50859a3a420e8328d211a4641be5c98b4b0f922d22834c5e114ea2434536898914de41a4566506d96061f245824f91952e41bc3378f9120da225c1e18e7520e23474840c771210226445de8da4a1030b1471b82eb06e6018c445902720ff108412a8bb4a0ef1c94431506d94de29c4506898f1c0a41647ee8e3706e60dd444588890c9241ac8368a6f131e38dc1b988890ee228341629075a0ea0baa7c8ca97031a3e448388e749f232a5c0c4818d20de19b4337866514de29c44c78e0520b23e4468e906d20cb192468f4f9194de263c82c8a6d131228340c48181058a17847c883cf0792249c5c28581194641ac444837305d2017c832904c9f2329bc4c79059141a178483b8f9120d641ee2c08ca2a0ef29bc4c7905914da262416285e111120dcc174834f00be030c49e8acd14ea24341fb8291170941be54b82c5112a29bc53a898f121a3f7483783d1026641ec83b82eaa0fb0ccc66b507b87a222540c6907120f1408669087711a462e4c5a58b492042201a83cca75121a04cc566506f8bc22a5c44a8a6f14da262453a890d20d2263c162906f06e60ba483bc06320e7214c7f6506f8bc22a5c44a8a6f14da262453a890d20d2263c82c82c5141a222c444864920d641cc175877114de283483790758b361bc2839ca6f131e41640c6906ea0e3348456b506f94e23814836c771195234845a58807100a0a4c7bd506b8ee219245da8b930f6e2c0c58086cb031a1bb2834c98f20b20b141e4837507ee38dc174834f069a0a4414b818100be030c833c93f128225c4107906591f6418e2b786d712ed41860318f1119660ba282fc8530b0216f42dc808f011a035c309853108861384007905d9726416e371821b0ed104ce1ba813307f14166162837f20af01941744f9194ea2434536898914de263c16283c906ea0d3c1a682e907ee010406182611f21415608f8424a0a70ba4071834ea0a31754548504f8e9a13bc3a9504d927a) (ReplayFast.packedGroup 6 0x443e8878ad4a2471b8c4275121a23216aa6aac3731aa9447e05d85f0a23b17c427685f6a21f443c56f511ba2321842889c1250c213ebe7bd8faea21f444c44c810d1b42443a88cc0f7009601fa889d11315b9445e16283751e220d3c4c489aca22b2b3446d8adaa22743fc56f86690cca0b141a0911515423e246809112a22b0c5442c8665058a0d045258caf15a6444e2bd86430b4e16ac69d860b00b603dc02580d7087a1404174803906e61384888cb931119443e56d88db1ce53b461628ed0a1ff43fc56a4c87858a0ba41a7834d00be0454643510d9b422c9a885c7a111193b461bf8ed0a21313ec5d25107970a44164b6820ea207110c298848ca203171c56850ffa0be2b4287ec18105d543ee3d0870c9a9b0b141bf8d4ca0c30b1483050f986a6080c3b450f7870621d411c834ca1eb0f441e78b84a1e71e444f550f1879243aa877c5d514f104360868ab0a1db13fc2b050eb86f604e41fc410d821a2b82874c4bd0bdd439e3928da2821b2a5c086830b19ae41bc0864ecb8c563b2a086ca97021a2b52870c61517fd434e5978b431b7e0e041628ddb10b2292c5248989186e0d3c2f38898a1732d0c6808b431b7e0e0471b8181058a0ba47ee8b43208e2cbc1e783d1068227b46ed84fb0c4e2e9448f8b8512e628a43388cff0e2242a410587930faa32b2388c98921a510e631090da821b1c4408684390e8e2b4a21cc439132a299c7f6cddb1fcb186c5694439887242e41e483cf07a20b141c08e371fba0ba40c08ad30c3619a46ed8a6114b629944c38c37140a3fb402e80970d4e14745c288f70ae63f927f6cddb14b630dc02d886f068229ec7f68f571e46211481390e0a1732b4c30d90b91bb5439623790e38af216b2870c5ab0b5a1434237865f003a437e08080b688730b141c084390e8e2c7c3158ddb14b6266461b834d112e2264644826d0cde42823a3c61b0cd2376c679889888732b441e483cf07a20b141c0862b1bb6298452d8a65131e261c61b8a0520b23f74174806315a619a42b688950bde25dc291874708723f8c27486a7027704ec4a2c92312892e1e5c38b1f1652437630d90db9b7e376a5c3c3cf07a20b141c0862b1bb6171c5308a5b166e263c4c38c370cd215b471b82e9112a17bc4bb818100be148c21c8b86a1b3376c30a85aa8e231c4457050d784ca075286ac113214941061629040a1a701040218353133e09ac85d47118e222b52614c2c50702376c43a84fb1852434407380ef069e0ba44c7899ca1a318dc48089f4931b06247ee823f131a075a7d6cdbf07020b146ed88751f5a433607790cb9a020ba27d6c4fb0c6e27dc0128d011fb91c467d685e1021a1c4486590cd06163e2466b8aaaa19b0b141c09053219a22645378a6d131e31844c48e3705d2376c1a7834d046a056c020862f1236247c480895312e625040c980c31aa200bc10750cda0a60b141c0866f0cda43145308a5b131e266461b82e9069e0d3444b8041190d432e865830b062a4332867c17d006e070a866ccd715b9432e568857b0bc20b141c09053206e298452d898f133230dc71b8fdd05d20d3c1a6889711320604020826d0cde030c4a089710fb2083a81bc2c50702376c30a90c5206e2262829c2c50702414a863c5e1058a0e0486382c50702376c43a862f1852431444c8a6f14da263c4c482e9069e246c020893300d243262ea8adca18f298452d898f133230dc174834f1132010433780c3127e24cc8608068a18b1a746ed50539db2298452d898f1332414a861ced919820182860c66d0cde0b141c090c114c2296c4c78999186e0ba41a7834d112e017464350c18cda19bc16283811bb621d43178c29174a247c5c28a292182225c5378a6d131e2624852834ea1830b141c087e104da1f5c1a68793133a263c5224c29858a30a285fcb29062a21641628381149629246308caf131230dc6ed8ed9069e2264317866f21491c4654b8fad021a1c441858cd7021a3eb48378710a1371b6c386503fa07e0bb248cc18905d91c4663783cf07a2178416283810e22263c71b8fdd05d2060402d909b00c2025c02e8ad10af616ac30a8ddb14c6296c5328a23133230dc50284bf0d4e225428e8b850fb24132388c5e1133a298453789191bb626444c5869d12ce1c4285ec05b17fd1c4644a85e1199a1c4225fc3cf07a20b141c0866d1126249c5c288fb174a413425f87810dae1d2a85dc745041d1c461e783d1123a2e144a08ddb0c5e0e0443a8ed907a20b145d28189047208fc1a980c3008e1c446c8491994c22462637cc6f2173298485bcc99216b216456e50b388de1c3a637c2c50702376c30a8c6f131e3264174805b10b242c659490af8af616aa48cca6f133a376c3178ed9079e0f4416283811c6e3f748528181174a247c1a98b8512e619b41078919112942b679a90ab88de169a854ce371fba429e0c08b98a0e711a42d34c6f94de26746ed862f070221d476c83cf07a2178416290730d3a225448c90a706a608e45d2891f170a25cc51487d5041e1e4c0b38c6f1489429e44a83cf07a20b141c090a51322262c4b38d91214e062411f87118e220742853cba5199a2e12852c2c51fba0ba448080411282030a839ca6f133a376c317838110ea3b641e783d1058a1a7444a891920e60d4c11c891f120225cc1078577800200142bb5073879e)) (q (ReplayFast.packedGroup 6 0x26641c083d100ca19b487a893d0cd2017c061835314c2298c51184bf02ce163c4bb502985da073c351902790162b6a7f6c2c5070219a460682e91fba41640c0805f097d3f3e66082e88c533f3c7f68a65140a296c61b889507920f3c1e88629003e008c8138ec50b8a1f8c496813b13b21a9c3e7854ca04f18ac76246299fda29945028a5b186e2254162838114c2263c813910d0c52008403282ed030206342e290290fc643d2814c9e1137215bc4bb90290b3d18a644a83c9079e0f443f1862915b5409e318862f0c563ef43ea8b269fdb376c7e8c62b15a13f3e1c082c506263f3c5308a5b131e30dc174889500c63b127e7c2c50626430c1e783811bb621d4317862b0c362c9c3ba878d1f7a247c3ea8973112a29bc536898f131227a660690d521b903861238381058a162c07089e90cd219bc73985791fa23944829903714c2296c4c7899905d23f3c1a74fd1858a0c4c8618669218127a62c58e730e8e3f4444c497180b615ac2d645db88de16b2070c741048e0434070866915a623844b885db15b619b4337866907020b1434e8ddb14c2296c4c78999186e0d3c1a688970fae1f2401a891d12e6250448c80c3003e038c107818105d9246600080411232083a2edc57b0cda19bc33283411126409c56d85db1bb629845318a0d1c0a3f944f480df1fda1dd43c288531bf6329c53d8ad915ae023c0468a0701ae31b430984dd09193fb64028549159e3c5c6d28ad69fcb0a643c6880693d30f3c7bd8fbd0f1620122edc69f0c6218bc449866d21ea3ef42ed90d292e319bc33488e107020b1418990c315b627a48628a6114b6263c4cc82e9181a3f741a7834d00ba0604061894112e230dc44b87d70f92083a4f4c313058a430c1c0869d1bb629845318a5b131e288c4cc82e9181a3f7402e81810cd212fa2edc2990f1a2644702880881c3091c86380e114da31847f640e1a26622543ea8899079e0f446c08741048e431c086913107e2162c1c08857226e298452d8a65131e26645028fe5123a43d44f4896d0bb6038409d51378682376c76c89ed0c5e44d63c68fbca26704343a088e115b544c64708381058a0c4c56d8da114de29b44c78c6105d2376c895c05b21c1445e30d8ddaa18f1d040868247070215ec8638a6f14da29c44c78d9518c238146ed8ed910ea185431791170702376c30a857b058a44ac81b85ab00b60bb40e787cf0d4a202a895c38110ea1e342bd8ddb0c2a3b6416283d1079e16ac7bd805b05d20bb40e787cf1015445e16285ab00b6246417482ed123e072c0c68a291abe1e4a070c01f058a03a407082ed21bb0d4c0c0820e8bb71a9c2a485daa1a7185431785ab00b624645d250c791c2427644a90618f9e2b6a808c30f20c1091e54b8741021a40441238adea0cf171458d5025836632e27d7c5490f9e2012123c2c511ae234c7d79067048e0f241ba830d053a0fdc4d789ad1356263c4c48c3705d238dc7ee834f1132225c64480e30302045433487d70f9241345c24247858a2bec57e86690ada185c85f8a6f14da29cc4bb899b140a1724363911f0bde17c42e284bb017e02f457c8247204a2c0c58087a10e4a44ac3b65067858a2c9c59a8b05218e19a42b6861707920dd45368c83133e26244cd8b4b0d8e0d3469e85ef04062d4c25d87a10ed93ebe2f090d314de29b453a8989121a419c8898acc9293270c2414629970a247431489491f5d419e4c782c5164e2c141e48375061a04cc1fb82e91c6e0d3c1a68fdd052201040c090672139434e3a18adaa06715244055011a066404456f5017862635347ee8ba4a023162c3a0810d11ae234c80b901114de29b453a898f121a434c86e911387923f561ba8fd4a1bb235c56650d393120b1459a8b0507920dd418683f907ee0ba471b834f069a3f7409b829100820604034892f12d623d4105820ea023434c1e490111131434e086874111ae234c86390bf15f9431e59a8d73160942e61e48898a02f04343a088d311ae02548638a75121a44a458280190f9e29d44869129202e174c57c501794ea24348948a6d06260b1485c8725202d42e653a890d22522c145388e0514de36545068a6d06260b1485c877121a6405e580818d0d92405a869c46f0e0e12d43638c1aa173201429f84b9089a11bc85c50c78626234c46b90c7058a226444b8c890cd219bc57e8b3506ea44a488b87d7135e24744c789411a9a0ba402e80c2a18f234c46b83c915fa2c1485fc6691b4140ce8198adea0bb27042415033a06617843a0858b021a235c82e8fd1112d42e68218b00a0bb04343a088d70bc2162c1a087c520ba3f467e88acca0bb15ec32188990cca182c69d85ab0b4e140421e911900f201bc5b380d70072003c82e8e40a12b3d2c3084919858a0df448c5033821a1d0456f88d71ce53eb65ff91191a7531be889860a8e831d0456e4b898f321c1a5c3c24d0ed11d068198b8715460c547d685e118de2c845c4874107a20f3c84a4fada172434a637c58b062a17847d64b879f12325454b90330b8e431c5c38747217d2e1e5c3905f18dd431e81990dd0cd22b4c2c58c6f20a6162c63790c6a1bb162c44c8c6f21ba2b4a897c70d225b27cc3b6512b93e61c2288fc61d223d44a61e4912786ea3c42887cfb916c140ce887903315b944962d390ab089a362c5a64fd1861a3f42819d033152d) (q (ReplayFast.packedGroup 6 0x261c2f750db930a299a793c381058a0d044c58995133230dc5338a55113222546c08ddb10ea450442c87c50faa2d543b8878b1e4e1b6c7de80e721f1350e05f80bb00d134061c082c50af23404174805b1a8616aa680c3151a01350e30a90da81d303a454b4a1d829a1afa123c30f1a8503a607482c5206e457450e915116ba2c241e48375061a091a8a8cadb11aa33dc56683c922a2312c4d5517984b60eda50eca1d15bd21ae471814d06661afc361886b0a12128c2958562a2ef127c21d8474a2eb2e1487a9136a2e715ec31c85aa943b287456d516393222ef46fa4f9d94120d0c5f48bee943b238c1628f9d0cca2b5c8b18b9f15b21f2436587731bea28745045171973e35ec599516395a618f468e888b0d76142c620515da2ba458a8b7c6531115458e8b18adaa2cb1afc362852d0ac5458e5669157861a455a8aec0e9206e2b6c8ae8ade9beb06346fa515d91c63e7456b818d173e36843648a6f141a1bb43b98ad89f3b238c683c9db0ca6347a074c0e9152d2e7e7ce865322dd1d0e5dc826d99963602074c0e920020b141364247848e4542074c0e90e862b6c56f90371a0e2e7c56e4fb3977a2532648ce0510092e7e18a8859149230dc6488b9f0f92225c7d98ad6a2a72c4c2e58b229f670c5442c8a4b124a411c1a18bee973f0c5442c8c9114963ecc88782c5195e282c5898b9f16193ece18a864d1f66454a648cc9122ab2b3c887c5cb15a132463328c909ff32c542e58b249f6f0f3c6c5c7d7112d32466488d3118cf1ed46334d6b88ae2ee2683d15d15b9324632685791ff123e62e58b268bef19345ff40e9a06e17dc80080e916ba2c2488783c919224542074d00101d245522fbc743058a40dc2fb866511f2341c5b08d311b162d340c6907b166e3edc594856d22de2d5436587731ad53ede3268fb722c61aec3e48773141614fc51888049a0f2b7c18a8859149632bc1628a0b206e341c8b29171173f06348b082eb1dde267c36686cf173d45c618a88591496341c16286651a6241ec598856d133e3f0c8b7cf9d1dc645b61d78e62a0f718f483d5165a2ca40da683c31510b2292c50586651a0e0634823837322d634c47718df5164945ae326888a9a0f45943328d07164545963328d8aa2b71f2444b4fb39f66411a683c64d0d761564620888a91f319945ad8b5d062a33fc18a83f1091e0b145058caf1fee341c5938d8b16960634175885900c63bbc02f8a51149223e44b3891312fa00540eb81d304c60a8a6c5cd3113b5341e3268d0720a62d2c2268d8a8bef1d0c56d85f722b6443a2fbc2c5206e17dc8ae8a8f029a36845378a0d22c62ca48b48b370ada25dc8b2906918422d528b4c63d0cf21afa8b3c54b004a27628b2c6c916992e7e1628fdd20b20bac5cf8916a2c311643c39042a2bb0c548ae50699846408e1d889da8bef0b1481b831322c217dc44c8a6f141a263c8b18b2900c618a41758373031a2d348348c23166e408c5aa45f7a2c20c4c16287cf112a29bc5368a0d131e266c7ee8d4d22c62ca4031862905d60dcc1a28343031a2d348348c23166e2d542b685f70be213b42618fbca2c7193468390531f6e2d342268bb8a2c30c4c8ae51539f562d228a7c5cf164d1d0e1629037229e4004136d15504da1d0c58383c922a51d0e42c8a49186e1d0a8afc5d715f109b680082c516b62c141e4837510b2292c5248caf131230dc7ee8b8305d20d3c1a68c89112e060408a804101c609b401a891d170a23dc4b98941041e082c0615155a00245548ab8b0722bb21648adca4922b330dc6d05157879245447ec8898a2ab2d6c4a58b04a0030c541868b0681d303a473987cf112e29bc53a8c99121a21648005153a0020dd4123c9af135a26ac4c78989186e3f7471b834f048e0d328a8c3751ffd341e326909e928b28dc59840e9858a1a6c5ad8b05062a0f241ba8d0710b2292c5248a55195e262461b890d05d20d3c1a68c89112e0fe4074811504da2512683cb5b062a2c141ba904716960b1442c8a4b195e0ba4314805b1a0e2c9a8a7c8dd15bd45360b0820ea29718e42bd90aaa0032c1c1ba9000a2930c6487851378fae0a4c89b51478c5e1e2c43951458c62450e1c28876a2830e0c89fc78d10e9359665c87851aca301289ec24310e944ee151823f070621d289cc78310e944de7038896a26b0c6409c83faa267171c55c51318daa06d438a510d8b4e441621e90dd8a0211d281bd037156143562e88ab699df1c942378cef0e15434e32185a6a18f04e403450c58b8e2cb2861c54709f22012860c0b906a542ee36b88faa13f11bc829c5790b4d40de0708ae0a05300b47f6c0790b5527a62ea8b468bef24944cd85f710761d4a4a2c94502791d260b390ba8e8f263c17440e181c22b523a0c91f12e60e0416289e8897f0e044c58995186e299c44a8ddb10ea1f5431986352269091e644889703020454136810d970a1f2488240e1952e091c1c08741058a043407084bf0e8e2b443158ddb14b6266461b834f1132322444b8115058a296c4cc834d04da0d3c530898f006a24745c2897312821d242b8856f0186060484f4cc18e121c343928472901333046ed44bf897e39ca314c3131a8512fe47086291fa22b4456d82c50702376c530898f14b626645318a231c0a224c7f69029097e1e3414c86a3101112fe1628ddb14b6) (ReplayFast.packedGroup 6 0x30846c889770ce2262c4f88a2121ea33dc7ee9059174a187c260904f069617d21bfc671112905a611a903702d22b741bf8adf062a0dcc2e79047079221ac46c8b0115120ebc620814d1cc624662ae86c490d72364162831507920d043d5886b0ca218f40838c4115fa0edc2b6824d04ae21645258a3f133e2c0c363904b0eda1da429a843d1a5921ae3d5871191b2221a1bfc31506fe411c56f871115ad0dfe1bf8ade8a8323942a087ba86ff21ac1bf454182961502435c315058a063442c8a4b141632bc1758eef1f250dfe46c83c906fe19943888b011a6232a444447418b9e2a22388c8d90f5622222a2c2b508490dfe18a885911b20d141e483c31496266c44586150c7a10cc59887ab06fd10ce2b685f086ff21ac57e4169879208d40b48b611652318c583437d809201fa0b4c235206e0c54219854516560df4823816916450df6595831506fe0df41a1816916462164525892511b20f2457d88931a462e7c58f8b250ce241147de416991b20f2457d831507a241a46908b25163e19c40b44545862a0f242a290470e2115161b9854488670c541e483c3046a40dc21990470e822cac57d8b230f56408c435c8d9111e398c15a84250d6e20d4413c7c519591d0618a9047079208d481b871195be2364326888718c61eac58045458a8a2b7a314c2b5106917762af8c2488670c5464784328a8b23648b54541884a209c3624433862a21642198a6f112a27c41a2837d06fe0c541628a4b195e15043f190f51f7a24c488e85750ae601a487e88f68a8329bc44a87d906e60f242ee854515bd10ce18a885914de27c41a1834506fa0dfc1e882c5149210cc2a090f51f7a447441d85750ae623dc0c0900b124115065378ccc88670dcc2ee85410bba10cc5258caf06e60c5416282eb031a175c31488d9111e38f43d58b308c532ce45a7914b1635150602d85408bbb2cac58f88d90cf241ea2a2c8d922e2406a2a0c43322e62ce427ec8d9111510ce3268639167108d60188a9682cf2f3c174415f82b608d4107410d9922298a074c15f032500c607490371e4e059c56d843300620c3418984fd159900c62a08381058a00c408685410bba262c2a245dd9bb6188485045458a8241bc6ed4031806200cc33890a28a830e04162869b0a821514086ca6114b6263c4cc8c37181a3f741a6834f1f6e225c0c081150219176601a89728a8b44dc61445418ce232246798c288867059c56d84330a820c4c27e8e728a83224c1e7885707020b1434d8a6b0a8229845318a5b131e38144cc8c370c5241647ee8545100a1e2c3ba8fbd0ce21d022a2c3cf07a214744918fbd13ce15142ee45418cca0e046ed88750c2a18843ba8e7311c6287447186bf028a2b4c56b8ad910a632ac2c086db1a6a213a219c16708660c4c4498a7b0a82296c61b85d88a8319946ed86151ce6238c50e443382ce224c1e783d115b6215c1c082c50d362b442a08a6114c6296c4c78e05186e3034174818100b645cc3888ad30ce243d449189e70bb2405c3c584328bb339d427eca7b097b238c83e443380ba23dc25e857312ee1764219854509f91c467ee88931da212fc3c584f310091506568866507021a6c6ed8875228218543c584bf01be15022efc8e31f4515064298bff194e37ec024807f10d639ca25fd0d10ce23ef20b3c381058a1a6c56d84bf113229bc536898f1b2a31844c48ddb10ea45041a6834f0f161dd40738901123e2e944a0897313ae150431085df02ce083c01787d704d21c6c8ba84950a95059e4c7818102ce0bb42c989768bbf00c401989190185150607389171b2a0b1434d90d10f9e44c42a044bf95b612fc8ac8a5a897f0f3c1c082c51bb621d48a0878b0eea12fc3139151123e245c3ea8973112a29bc5368d95131244c410783530a8302fc2f4917b11e912fe1c088750eea1e2c8a08ddb0e220f3c1e885410c6a457425f8901123e25044b987d5112a29c47028a6d131229bc6ca82c52262083c1a980c300be0bb40e581cf0e3614644054541858a1a6c86880ef01ce1f3c44a8a6f14da263c6ca898905da44c41a99107039e06041898857058a1a6c3ea889514da29c44c48e0506a6202c107854112e6274c2ef4711879e0f441c082c50e22298452d898f1332261c61b8c0d05d23f7444a8d8103021f545c2896d041e0d4c0718041174a413447b86251fe243a2388c38110ea1dd43c58ddb22820f3c16290911f7a246c48f87d512e622545378a6d131e262460682e90e82060438888fb0ae645ee3698976a1233b448ac898a9e4f03a48488f26a26f19cc3388381058a376c8a085e70c4a189c1a78ba5130a2e1453a8fb6a1430e041628999186e0d3c7db8c89022a4282848cadb21222b72852c785100942461c082c5062a21645258a4918c232bc4c48c371bb621d48a082e71f6e1e2c3ba818119423b441628381122e1d044b585e7212141be16283810b320ba2793c0e907020b1481b869b15b63c9c44c8a6f14da25944c78c611312376c43a9141069a0d3c3c5877520de039c1628381181a0ba40c08ba5122e24044eb896b126a083c0178033052644dc13490a50a96075431080131a853c9e83783cf07020b1479382e91fba016c6d08a6f14da3264630898910b2376c43a86151da21e2c3ba87410c422ffc594515d8c6a18cc7de51518c4a189c7de50f994b6))))) (q (q (q (ReplayFast.packedGroup 6 0x47ee1c583f6a14f062485350578712415a8fcc899191241d28f9c38b00c618ac8f951f78e5a0cda8fac86710c61c9c19b51f385d2263c8f8ca611a8947be4218862a3db14c42e151eb91c21cac43647df8fbe248a8f4c78f2086479e27b8872a3cb0104060513f872244fa8f1c7711b81478632191df8af616ba8eec669113217c41e180b906d5476e319887287ff0c141ff8306a3b310bc26351d7908a22d24d0c77110f90e5648089a107294756349860aa3a71a2445c51d18e2634365e68d0ca39f0e741b451cd900a125438951cb872e0da28e4c855117104ce1e381329da70f447694d2b918a34aa8e3c7d50cda22528e2c32f1edd470e33e88b8a383237444551bf831e0e1c17351bd84461da28ddc6651ead46e60a68426a36f06346becd7d10b146d6095812506d946ce0478152a3631b3436788f4a35f0cd443351ad853a07428d5cd35235300e424651a79a6a16fa7b0c847109a1a0c7b051a58f9e39f28d1c12f0d79297e52f82e8a343238c658519f816e02cc08d8152a33b462c057519b87b6232c45c51998246184a8cbc065232b11642298b98a327364452d5191909a054c08c918b0c19463e2998610a31b048c1f2518b823e054a8c4c18f1aed461e3d287a300594616196918380f60c0a8c0c72b097145fe1d983b500593026444888707660ed46044d039112221c38481071a0545f61d283a71cd600b428788869cdf39bc321888b110e0e941d3917b8a1e00b28a6c257229945d60668610a2e3298443a515d94c2456650686eaa29b03e41e0513b81f60dba89bc24f06dd4496423836b06e209341e0511d86d609341b84c33900a30cc42c510782321af287ac26902c20832874cdcb06de09fc76f50bd834a1c22851c38b061a063482650a18d8e21244e986eaa1331b2c3e486eb21233614837ca0b146141a643a8873071e0e342799166a09b28344c790478dda40c641e82e6a037047c0a74fb389d6116a77bcfb30dd535963d287a306020c145cbc103005928560c38b9692930e44487c79110e91a7e36782c7133d12663c286c90f9e359444a89490e2633ac4878a171b2a13dc5058c611466301443a880501e20904012851d0d3e276424c854a92931f3c6b288950d921e1477b8525142a28cc5188a0d18c21bac439842d129213dc4dc859708b528563e78d65112a149477b8897142a045c3648785100a248c49689d5138e406c3758bbd14c621cc811c4f30d3e152a80dc5251fe310b42414d658f9e1b243c28a6f14da29c45068d9518c2381460286eb197235944398875100e09040ac84f704c603c45d2891f12fa255414f8b8b03213bde3e786c90f0a3fc444a8a6f14e228347028ef70dd53fc63e787851fe2405e24a88049fe31f3c3648785146628c45178a0d18c230dc60286eb10e621d444b824108aa03c450a8fdd974a34027c9c61520a528563e7878504de099465c8a15100d3d8669585b89e4f0c946704eef919641f271ec8d11db9343e09080929a031494648c1171709323e02e8c2985920ba2612c5ab0b5a041c6394ba19ef230024f3c72913af005c25a498d96b21cfe3688ba08a831c0438185128873212c7b041d388d6414a0b4c169070210e456b8add02d2074c39f85e3062a0d04437854107711cfe18a81691a022b4236bc14d016d12fe3388ccc887312fc56e41d383a610e456e45e38b962b3a21cc31502d20f3c1e88439213115066df9037046a23942af83811bb621d430a87710d8a053400c89d6897f0c5482341d39ce608d481b88e502d20e041e184bf03a62b5c2f1904715b9074e11a816907020f241e787ff06261cfc2a086d706260e041628991131626544b3899914ce29546ed887509f6216458c8b4d002606346a8879103a6075c89d897b12fa25ac5d280e7229a0d4a36bc313148a2d342eb8b128a83150436b861514c2376a39fcb29208e2c8a36bc313131e32645228859169915061898541132226545de8a5510b215e489245418626150225fc235206e23940b483c3097e2b442f18add10b2292c6308caf1bb618542a045e386160c54211814d151d15061628381217a0ba225fd037046a025400c8169070215044ca8a671bb621d430a877113ae1b5c81b8235012a00640b48541132a299c6ed8615070221d43b889d714aa262c18982c50d36178c6c889e70af216ac88c8c6b00260e044ca8a6710ea376c4c58c3706261b9c3ff85d7166e189c4c684fb123e12fc51488950e7e1e4a2f1c169132a299c6ed8615070221d452a898b186e0c4c04a90370ad616ac88c885913ce004c4c68c6b166e178c6669150979f155c6874a6b8b7e14dc66949e790b22c624ebc8e50abe1c8425b86c5107220bc29c814510d70abc01e4541a06e08d4472809500320c4c0b4838107860b1460682e902fe060402d805d0a821b5c43585ab0c9e192c01682b5067a1082435c5790daf2ca42eec5d71619150647283d10786157c39085dd096e275c3b887990f7615044358875164a18fc0a5861514c2296c58f86c312ee261c61b86650dae17bc44a85232061275e41c882f0e120abc29c86db0ff921ae47283c30ee21e643dd854110ea2c9431f814b14b62c7c3618c370ae6199447b88950fbe43d20b4c235206e05a456f886b15a2318c73949d3889a169a435ce7311be0b146918b9f15a62b642b686d10fb2) (ReplayFast.packedGroup 6 0xf029d5c69527531fc445a53a78fe622da9d2c2870ff14e8e25a84b70a0e11e29d0d2cf16914e7e0938bf2a73b05fc64252f9802e0802961c01703fd4aee142803ca3133b2c439416985ba05a2018c1c7006142663b99098846b224411a40e185ba0382265c6e109953dfe2bc92f88fef1dfc8c447f590863dfa32ec7f500761fda32cc659005219720b4c1c702d100c64488030846b0b7411a40e191220382265c4cb257546de18a91b69ccf11047334f1b90963c6a7c2c57d1f094ad636592b4a12f0c3484b51f3861e47ca7fac30d1fe93d8e29d8f629ad31b446b44f7f90923dfa956c6e325593ece2178fb28e9308e43a44fc58dba3f1237cc6f92585494e0b692529a1f0144687539b896a14ac25c539980de01629cbc1a90e194e561ce888aa72700240cf8c58a72310fc2bc8472a71f0b5c427538d90a2218a9a8c8cb26a14e2e42a8579109d4e268a28fbca70f0b24034538580ba0baa98ccd8b26314e0e45f8862888f111c26f5381801201fa9bfc7c710094df638f8e34a6f70e0452f5379865a3a7a9bbc66d19994dd603d937386520c129b8c38110e94dbe0d2832306014db65ff8049194d4dae19a8e9ea6d3232c431536791c23f4a9b2cc61171535063648d40a6c705b40d55361874622329afcc1b09614d761128768a6b701ec5ff535980f60c1a618c5811861428e1c590a322e14d5e0048084a6ab0ca403d8ed485430fe41fe826505414d4e36486eb089a414a9a8c85119614d3e4628ccea69b11842d3534b88ae4d263158d3ea68f0e3443a53458d9e056437653438fca225c1379328921f0e0c4875341889a1baa99fca0b0dd54cf62d885ab0afa11d299dc00b00fd4ce683e8092a66f238472453359b8e225a999c72d10d14cc665782eea65f08fc12283fc847b08f4150532d8cde4cae1e68898a6531b2438a5327836205f2992c77b0d963544376837302fe0c02991c31b10b14c863c48916983b1f2460e8d84a63f214c427531d8b0a213a6a5cd4b02f94c6e3cd8886a6331f5c4054bcb8ee22f2a98bc0eb07f14c5606a8d3aa627189c3128ba49ccf11a47335311871e4c3e31a8876a61b24341fe530b816e02d40248084a4c30a5493053098d061af2983c7070e1a07ac39d53058b0e213a981c06305dd4c063c68875047a201a5e0c58917814bfe0cf8306a5fb0f2c3f28896a5bf4b7c52552fb86f621d297cc84d0b0a4bde0408306a5eb146c2938804a5e713743054db19b620fda978c29d07f94bbe21f884ea5db111424652eb847e0fda974c8c311154b9e3b98ceaa5cb03541b752e38ef61bb2970c38b05d134fe3c28d3ea5bf318496ec62110e54b6e1b982eea5b32ef45318b8ca5af488c1fc52d58d3216f2969c44108f14b4606a8610a59f393c31592cd94624b2e6308deea593152422b8805258f41bc3754d418c563502962c44108e94b0e220925ca5833aec0df50fd858e43f2167c8fd059d4afe03d85aaa57b1bbc41e82eaa5771e8c23387670a72112a95cc37b15954ade15b88309d430e8c75052b58ee61d2a86ecb7d21b94ace14e8ad915c21f1c1e48897256329d448683f6a55f0414693800b01014ab6112876ca54f0c141808103254d4aae168830107430e7c1d0802ca5530b4c36f830506021c2438581030a1e4a9e12d802ca54b0f8411187f3117a4a8e4218768a543088c1b482870ed1362e1328d8aa53f21cc43b878b070a245a94ec84706d60dc4083824d00594a6e195832d00314a660668108a52f25e453952958dbe1c32949c5890b0e003a948c511020e00b26dac5731b694a3e1689182a51b03d406c528ba50e194c7318ca925130e9444452879116221c1d38ca8a50b2e4c1da888aa50716bc3828306a50328344c790310ddd49fe2af86ba9ab71e3c6ad527d87be22e293dc3dd116d49e636e86df001d49de46d82b7107149d6169927385aa003a938c897191248ac1338b84a4df157c47286c4a4db00945158792a4d71ba4818526990b22f445dc518f8af6463c69d5267820601fa932c7c71581498e182804f18b1498614d8974a4bf041c07d836ca4bb143c23a525b81ee16aa92cc8471831495e28084dea4ab03e406b4dbd820a36f432d52538496089a928c7b31111493e0808150a49b03ec06c4e1b8646386a648c51b1921492e1818307065606aa50ac8c3110d07461c5887c831711642298a1483071b240c5818304e207420c1cc0513d6060a0e8d00b170a074411f8ba484e306dc1388714973f23745cf418b8316060e0c18b98a493061c16382eaa48f1cb460a480990123032922c12101b1204e40986c0a48723544315241870e063c177523f8d1e16f284bc375212d48f63398898a477051421352398846107c41588e6a46f1f6444b444f889e1b343775235879a25d2919c6d30daa23ea918c60b245f14ec3b3522d8fe21a4445e522b821e044444c522984f20af2913c8bd102a22e2912c29d071639f2911cc61135948860a6841ea43f0b244cf521d822e269290dc61510e5297652e8858a42f09bc90b521982c60564173521784c60fda87dc6db21f548561d18306a427188443b5211853a40ca7fac3871fe9483e1f08368a41b0e1c173823b07ed482e3158ddaa4131f9c47852078b6a12c2902c9530325480e2928712920b24144d6520184461dba8ffc28707d947f611183e106e1)) (q (ReplayFast.packedGroup 6 0xe43fc55358a1a3002a99c55f0d8554c639190bcaa5f0b346c8552da4ea213aa1ec549287954ae4258304aa5306645fa5527aa3e01ec2d5850d1cd645fca92c1a10611548e047803caa432b44a8fc07b21c53ec605d8fb0aa3b0c6c7ff551b91824c4aa8cc08d00b1545e3ba9224aa2b37d43b99090a1b70e049b890db069d544e613888b0762319aa88c3811d99543e2d68f1f00fd543630a85a6aa170aac0fb4edf82f63b7aa84c5cf0b962a02a83c38b07f154163408562aa07158c362550184f220d2a7fc53b02562f9aa7ec837105e095415c54fb92a6246aa7cc4dd285143ae14e8e7c86f30de47bd4c5f86f643ac62f89aca9ef502c36154f58fe222f2a79c02d29e311c42d354ef96262c6c6a88b1498b331640408027035553b66308eb6a9d7094415d54e9a85e16aaa73c19f0609539618283031482150460054e3834e4a9c38654e189121702a0ac67f2829537e3f582ad106527fe4ff86a6a9bb05d40b781faa9b70b4c00754d984ee0aeaa6bc51111ae535c212842102020ccc016824f06da0da4748811905b218f406c54d78a22095401680fb24be0dac13a82d705761e6c11447e18662108421182b1020200b23efc7e10fbd3a9e03b83028b833a9c2e054d58c4217d2a69c03b007200b406c84db23f60afc3dc825ca3f720ac40e825c98030eac600517b97fe414c081917a97532ea430651098af634ec5d4c60b019a2ea211fc38b135e298453791fb07f22e2c6a2823f24e203ac88454d190a637eaa67c3a51dc14ba632692e8a99b230c76e54cb94f60c74566501b8d8a406c35d53139a724c4ca6354c98e5638d2a63c889110e19548bf54c5849a08aaa61c3ad108e0c044448ccf04b214443de54c183321c2a483c7d9120e357aa5fc8d71f5552f63278ee4a97731846385135853a44d2a5cc197060152de445888726271ec48bf5151833e1c321a3ca6f14da24944bb83470e990dfe5258a4918c230dc7db931322a21f541bf515187a245048a88923253d4c4e5248c371f6e292c6309141113232243398923170a4c4c94f54b58fda00f28e9c8cf108a39343f787ed007a0f7c8e954b3844200f2726c84523ae22dc09586871c9952c6426819b07660c1aa54c6d116fd51ae368946a9ed752a41d983b51ed552a642683072952168ca57cc67111952b635e88290d7d52ae1b7812301b152a6426807d060d529e3fc88bca94b053c35e54a387360e6401645a190921c3423885a129432234a4fc3a7293b0e94016549b9116221c1d38c66a93313044ba4f6b909200b46338f6aa92f00e479f54959182524c69c83a51cd5524e4609286a9230c046d58306a517236494552eb848a4baaa47c0d9005a048c1d2948d84320da2a45c859187237e2a12c3652849522618583051f11521e3f494858fd600f2a41c6e129031b8c007547f8fd200f2a3ec06f0b5551ee1228394a49b0dbc1b48123249951e60c78c05048a0b9aa3bc79b0ed551d63228641005951ce426857d0afe51c6182946f832e003aa36c07b01fe04048c1884d0b5551ae162831116fd51a603d8ba0a5c71b2c971546784ae06baa32c0f901b1323e1878c8ea8c7233476e5461a2fe2224a2fc259060d517634886930079516e73587bea17b069485e870b0a1e4a9aa2cc6df0381515e4218845283d515635f86c30a12158aa29c6831dba37dc14383e5279604742e084a30d8551463418edd1bee0f8c5f98e030b82513e2c28092a89b237c7244ba1a3060c145d0944b84ae512608383bca88f096c12c83089e5b01dc1928f2c928f24c44a354458c56351aa21c6dd001d51065c98768a87f161c0168bb51027134430548119022204aa1ec775021a37baa1dc535287316043098c310c1650de07d93c0a0bf417c56a5435a86616f42bc8585010150ce0248092a8630f841b4828111793ba60958ee8a85f192c327802ca85b22746cb9328a857190430854298eda1d9c1408226a84f1d9c3b586e3284b09fc11354238c8e19248bf8ee2a50b4a14443542191ae3ea2a0fc46f21561c1c3858f1f0a22507612c802c9c5321447144f0386623c0aa0dc7070e1e12e436f801703515066298844309bd505e00684d90451505626a802d0c7e031c306541385ae003a9e0c1212781504635f88230d79503e0bf825ca81b0274a05c0fd029d5026066836ea80f08743b45405891216e2a01c4891bf550065618abf09322b1a961c72f25854ffe1bd9212a7fb1b443a553fb829a1b0a9fcd0f512d6245a8f2c5f50bde04548f253f78d0e4fd63f688b4a7e71cbc41c53f1855220d29f7c3df1c994fb615a8428a7d7024400753e9824e01620f7c1ef003143b629490eca7cf158c35d53e5828a1afa9f1d03715654f863f987eb1592126456146b18d62052c7728834a7bf37e467992faa7bb370c6a353db8a6e32da9ecc25706d105960b2820ea7af1f6456053d599e642e29e9c50309c14f468c98872a79f2bb40c68a989e473c8c54b53cd861a2a5a9e5c12707c94f26309860b01f6035a9e3c0270cc54f16578878515d94f0e031937aa783014406b539f91724e7c45a53bf957e351458053bd95ce018c53e53bb8d921baa932d26515854ee67658b210c422cba9dbc4a1094a144a9dad3b30c26182c07d85090cc54ece29484ff0ac94ec61dd86130c1603ec2868662a75f023c2de53ad8206) (ReplayFast.packedGroup 6 0x4d84afe9326ac0b1994b01cfc315c22b5c44c8a6f141a1bac79495ff96ae1dcc5ae55fb825600f413c83e107ae087c65b82d72bf64d84afe817d03621cbcaff5601a9962162affc5810cf218444778359111d57f6424888d06b21842afdd2ad1f8619941e195a52bf61cbca698ae1113229bc64c88590b8e0c2c0fb867902fe578c59e55fba9fe5782afcc30b0601568e5b295a32bb157ae5a88b5916c61b2caf155c79f862b5c37795eb1412571c5ab55eb8dde282461b8499246e2d4aaeccaaf26462c2aaeac00d0012575442486f508f20eec01490950c1557560ee95d9093e57ac38187290e4a1c84aea8e412bda00f409595f7abda00f4afac1270b8157ce81b8f8b15e557c65798ae70b9e29f2af6c28704fe1da2aeac3c32baa57b4332812b007a32dc13f817d05a61a34570889914de32647c58aab15e657be0188ac4abdb183c063803d196e09fc0be884d0c1557ae00684790776575c014800901ae57a62c086109d0f2abc5b28b5115ee2d645858b5f053a1f1c1bd8e86abcf239441a55e58b8e2cf2af1c6650dde282461b88992aa3554459655a5ab4a2d8aaf0c7352bbf20d4aeec67911d5576e5048bbd186e294444c885916c55766006847708e61b7c38180290a025756aea95d78256048c30755d5801200f465b80d704fe1844426817caba7572c2d555a981c22bd454c8aed2b522bbaae8d5c9206e573e57b8aed09322bc2ae6c19b0059572e07b80d6ab9340dc57a55c7986e48daadbc2c519b907760ee803b007256dc29885332b7a0fbaae2caab160e2d545b095c3853a1f1c3ba8e7cab8302cc05a80fd010956fe3688714ab7b160470155b783ba00e401d95b707dd56ee620888cab73127c2dc55b78d2255caadad051168956ce37588732aef55dc5915585911a100c443557b8d22183a0eec03b05ae0774abd918f06ca561436f87030e4655faac2d57b0af6077400695850e5611d42808f04ab633f0cad7c6ef1e8e2b040c68aa6ab0b1a2cac255ad96aa2d347a38b60ab5710242028834ab430c948c1558583ba55ec8c783592b0a0d942bd800d0c16133429884db08ea1cbcad0559f9f86564cad28f8f1f86567aad4c77b236d56860068475111a0b5c22695a0ab4f48dc5ab55a596aa2d345b0923719963d1aad1cbd11e9156867e1803b007200241e194050b8216ac4218093038601ec0be959302fe56845aa8b4d0dde332c91b55a19f863e24acfc859149629245058c370dde56767e08896ab0b15ec0068691281614c4701557b8d165614abd559b96c65666aa98b2cab2f241c5aa5593ab262d92a05c6910fda502aacac2b911d620d2ac9cb63155e2d447a991b71591077634581dcab230caca5c558f86560c02aadcb47163a2d647a4906f1c9d0776aad81dd0af6182c29894d083bb07743459584ab1b3f6489a558996be241c5a941dd83ba003423c83bb08ee141c24f868b2b0d3f0e3648fc2aaff070c0be555b83ba0b5c01c957f0dbe1c0cac4918f08de11c41b28359019a05f4016955b04ba562e158873aab131a2cac2957eab0f4ab432e853cab0b1c0c36f82d7007600342c0860b0c1a13341b284732b0305f439481c2aaff0774abd918f06ca0d64abf84cd019a560401655838d9646daac0c03b00721cd41f6819505620972abfd57b0af63c12abecccb0dd555ee1dd85811e0955e64468887073a23baabbc62b167955d6180830706520202ab6cb5d16ca2d5c3a18b4ea9a72c8c5968b250e862c9a850c5c71681077616b803b001a1a4485081dd10a2534c36f87250e061c9c42781c30af605f423983650a02183aa69c6912142077442883db05ae0024ab6918f0af60d941ac80cd0c16213c266853502e24b1445a873129a555b634883bb2ae5428685084cd2941428630783591119077616b90a10dbe1c0cab6918f08de11c41b28359019a1cec0be802d03ba0972ab6d0a10e061b7c34882d7007655b4aba8729038605f41b2860f0c1a14d48eb5575801a11cc28095738b02182aab8cacf15b62b647278ad4aadf2af486a8ac4aadb1b7c16b956b914a3a4aab3cafb0b9e29fa850c69121420d64307918f0775428634890a10e6a1ccc254956b0d76559aab5c69105ae463c2bd846b06ca0334305802d0a6a065445a825d108607740be55678b024ec2850c691001a22a4850940b8c1615ec23c84770a0e127c29e50a1914a0f6c478869105ae00e422684cd09b614a41dd918f0af645cc1b2884f0d7a502c5b3807b02e20974145956715624284ab4cb5d16122d5c5a7831124d142867949569177a428456b556994c62e2c5665567958a2d545a68b5b16c22c1c1c587c71d0d5596066810306dd558e06685810c1a5586347803caabf00b426a8f64a8130e84a04555d824e04841b8555b85060fb2aacc02900560efaaabc0b71de20072aaac8e527f534366869328aaa7171c5a355518b8e19e45a352f38b0e4bca8b7c1a506460c224edc8dd22de276aaa7c8490b7e16f429b92ecaa9b06dc3eec7dd0e29552e3428681007924664728918aa93141c28686c4a4a30ecc928521585a24852aa3c57b231e39043085545a4ea0c1aaa1c6430af6421c44387a118ce03e4081918f0c2239042d75541906a20bc13a82490e460ae2259c45f096613fc225553f805a3004753553d8a0e158aa9dc3112a7336fc5c65537806e))) (q (q (ReplayFast.packedGroup 6 0x4a4c3058f630a764b4c0159426aceb00aca145663850e3e1ca1355d381aa003a658cd97246d29660ee8a590e0632c4ae996630b025784b2bcbc12ca6182aae9c03b04fe09e49498e4125a218440078359019a119cb385585807a14cc968c58925a132c6b2b95852cc6591c658551195e62d545b08b5b2a222b1279ad47d1e69386e6008dad85aa36b2658d6752cae296438186f503ba386c38f87270e4a214cae98cb10cf25982658d66307de00ec7209293064e5a1c2018cb0ad275a2c44c8a6d18c25a4656a8adf2d1f21dc315968d964a3b34593568b96b22d945968b1d16be4b3c5a355d3a52656ca70dd6752cc60fbc01d8e4103ba4a4cb2b8a590e060f0c70d88470c161844332959307fe574ab3dcf8b2bdd59e65258a4918c230dc44c8af72cf22d9270dd67514b207741e1967b0cca386cae9d5d30cf25836b0687292d135a1444c8a711c0a5a24b35cb2916aa59ac5b05689aae2585aae9c6650e4619e4b064e1b83ba2964b2b96752cf6598c1f7803b1c824a4cae99689252609e414187030e760c8c70d968700363004233800f05aa01b41ff56898e06127c231800f0b7e0b5402483feaba759d4b3183ef007639040ee9293050e595c52c87032ba65a1cad586792c6d5a1e18495930c215a165b19683963a5a062e88b46acf74a4cb3d55ef95e62d8caf78aaaacff140421e8472acfb1f3c578567b8dea56cab3ccb5916be5444564567594b2077437a858110aa59d2b3bcc01060d59d634695b2acaf595c1f3567395e62b14162834eace30974016566f95ea2d9411a8ac6acdb585c5b0566b96322d0c9678b5aacd32bbc3ba8af0accf2d643ba8b5eacaf1a34b2b5665960a4b3c57f566380723904aeb4d93858a364a7ccc6d11f3248dab30d5c92cba597c11a8ae715de2b9457892cf15d5597e5618ab7157a2b049678ab8acbb40dc57b565ba46e2c0ab2ccb2d1526173c5b1565783ba4a4c306860b02463904b1ac03b07c956ce427860d0c160154b294a5983ba29642bd960b2c6a551c06a96530c1656ccb2ac3d72bc156ce52c857b2c6a0774aa380d52ca6182c1ac888d06c6582cad983ed23fe00ec13c800f08c211042bd86792c6e4c7c47588350e6556ce1f095b2aca710f40075651ab2640d2aadcb652ab62d7ab27c0a90b5559369e78ab2ac972c4cb24c5d11679591e2bd96458b56590eac99546ac832bb45808b51154a2cf45448fd99fb242e2b1fd5930b5558f63ec8b56ac433ca45a98af116962c14b1092e2ac772bbc5768af324d22bc2b1cc329060558de25485070ac158d652c9547024658ceac990aeac5f06b412e4a5994b258bab18cf05007958be1dd95d72ae65786345803cab6758ac01e4a5994b20eec0ee83c3050e0f5c1f082792526184430580d506b20d8c007888d2b652dce5b98adcabb740ac5a355b38882583c22695b32c0a1cac39795e0ab67576c33286792b65576e41a962d2bb956b6aed9615113229bc64c88592b5958b642d884e94b3077452c83bb2bae00f49498f04ac571a44949860aac53171c57555a996a22cb45ac8b1d16ca2d7c5a386cb2695296652c95a91a3a100c4465627a4aa2232ad4c3bb03ba4a4c52c860b2b520f9ab01c0f9278157565a88b5917722d7aad4c8ab110d29661dd81dd2526184430586650786113452c868d2c05564e02595ca94b300dc52c84ad252609e4143960f18fe0f0c226883511561cbc3958fc32b4a589caf395ab081a100cb1285bf108e5754ac990372b522acab12c0512c4a343ab13c8ab2bc15896ae580b6ab673f0cb0d889914de29b45068c61174e3ca4ad94ba7969e2d5c5d38b5cac473ca443a4f5396ca2c2c7a996152c432e0497d561f95ce2bacb0ec5c914f9586e5a88b2d163a2d947a98d41168d586624c8b5aac2f2cac2e38b44ac2b3d245b2561395ea2b1c5848a371559296623b847b00162962b07c4a90a0e11eaaeacfc30786113439c84a92b560c040bf95e315ad574e13c82871802100cacfc50710694c9e014802b077931fe24f843b08ed07760ee93272c1600f4ae9957d2baa31faabec6df0e0657f263fd5d303ba4c9cb05803d07c2551c1ac888d0af639043058665019a0b5c1eb827904fe0a1c1e1844d18fe567c96ccfc32c1e1cb496c8b4f16ca2d5c5ae88990ee655f296ccf2925b222645378a6d141a318437588752c232c041c58abea5b32d445648b5f16164b647a4560f95be2b8444c8ad714de2834ad8559f801a503cacf95910e6e11ac01695df83360972acfc72b106a141c23a540f90c2216c7974c7faba64c9caa38359111a15ec0ee8e410c161994066960b007a0f841eb827904fe0a1c00683c3089a569463f92bf2c06577c226846b0e5e00b4a07959eabbf11d428395de98ff31fc6408b6498ff532cb0095db149231fc7a44c8199025802ae9c1dd264e582cae9803cab872b345658ad9152e0decae1560d95c2226461c95f2ac1704ac0918d3aac130a745805607968e45262ea8a929fb33f648a455ff9e5257fc5a755d3aba6575637195ecaba700dc993857b0012574caa3532783ba0034aea93270dbe1c0c5eb95fd007a034c095860f1c82135411284730ed21c843fd55fd85ae0a0cafdc21f02f94c9eaea82d703ba00341e1844d08f20eec23b802b0a0e4ab42569573025600f465b821f07c257ec398872b2c0a) (ReplayFast.packedGroup 6 0x57b4b5a800d2a223d8cb5cc12b00795ad6b5a83eb19f21bd4af696b902560fbab6fc5fb0ece14ec3fd56b9ad6a0fac67c86f52bda0774b5c846f2d8e0fbc09396dd891a1702b5ccd27093e57d41f756b587d633e437a81dd2d6a17ec4598766ad6f0c0418482d5010154462c39510a4e7213c79e9272ad6b0fac67c86f52bda07742c08855109e544464b94750b7a049c0298f09001d544600584dd2d6d325eb5c8d2687d733e438186f503ba1434a8883eb0876118c23496df2d6a325a690c8d71a415ad609585f90cf25ad4b6e56e38ba62a0a72bd0371cad18665a3861916595b76393871f0cc60414083966106120c9c1f3567b8cf61aac3549679aa0200f264bd6df19f2544409581dd0e061434b3d8c96ac1b2ca458c95ab8b8a2d0a64bd5110cf25b7c67c83eb08d219941e195ab192e1c8cb0655ab83ba33e41f584690a1a544433c8663020e0414095868b007a0a1cb1b96df08c61c0c18483e7064656ac39d4e798c7e00b21f5d51103ba17e467c86f52cf211bc2d296df07d604ac429868b109e12342df8d3507ce0ccc83e840d2aad0faeb6f81dd2cf218e432194750b4a33e4237951102561994381850d0c2a0f0c345963707d61cec1f383ef2dba0ac413f8e7904ba2b841b9889914da318443b8e1b96360ffe2e88b4487d704ac1e1872307d6325c70d94db07fd5b7e3469510acd35b7cb348872acf3544409581dd19f21c0c37a850d1a4e330439487210d1a59e4b3dcbb507ce0fbc6908c41081609fc12e56798cca0f0cb5e96792cf55af633c866324ea5b22a88c1dd2a22002c2c396bcadc32c9491b8b2cadbf376cb6ccac31bde2b02b6bc3ff180202041928300ad9304140838306aa2333e40ee96d72a221914237857b2d8e1234b6456c780725b1a64bd03715de2bcc54c8af715661f6418a8c96aa230774b6b864519f211bc2bd86f52c165b64ade4e7996aa2d845a18b1916b6544473c8e4eadbb30048b756d98af6440c9c58e190c255b5e0ee8d27093e56f4b6b86492db15b6e20384090d855b5eb6b863f2db31604b6456d78a1a198c07d85810b82049c30983ef00763902b6ac17d001d5b4e5738b2d046a2ae2b67c8c51a415b361bd8b06a7f723449fd4f09843600f43718f08ad970e041bd8ab4ad770164007569995da31c45804cf983ba14348bb858119f2215434685b899f333e40ee9699025617ecb3183eead33160467c81dd0a1a45dc2dc85c11086049caf683ee99f35a640ee96bb19f251d432185a50c7215ec286861507861134b6583e72d9a118439896cf24ea0c9c6008302ad9b214c9628475109e002c006873705b60cc40d08c0106115b2eb66868b0256077467c9699007a0a1c31c96372d7651d4b6583e6ad335b3433296bb03ba33e4321861507861134b4c95ff2ada21cc5308a5b141a30dc44c9614ada30c240cd800ead3311341e196bb03ba33e432196cd0cca18e4095868b1f8658dc1f59475007a0a1c13f8629080647ec0bf969887d70fac4759501850e5402b67d03715de2bb457a877b2b395b360ee850d22ee33e42bd86452d765b22b65c8e10c515b26b6285c11c82049cb63c03b07dd5b162e093c10c255aee34696baad8757fc4398a612d832834b5fc6eb15ad5aee67c857b03ba5aec00596bd887a5adab5dc1dd0a1a11d4b5cc49f2b794376aff90dcad6f2964309560b8072048c7208612abd72d345b08d3f16b533e60ee850d089a0eec63f8d2525a6002c2c38a5919f2184c095960b2bd65ad642985bf109e34d41f396b391ae41f2af5d60b025657845da86651f8609e413f83c307ce310412e817f2bd62264b56d69714dd582e2c3800d001622ac45888892baf45fc7074cf983ba143423d84ad1a4a0eec22695d72d5a199430a83c32bc61cac5708fc32c162d7467c8ba6abc719941e196b3169e2d5c5b28b612ada1b2c3978aad120e56b40e595e2ad67199430a83c30cf2198c08281012b3a5694ad68f2906161cbc05b8f76ad5b07741dd8d25001629642c38612ac1757fc1e1959d9f8621cc5308a5b141a30dcb0a86eb2b39575e0058a590b0e1a3430950dd941631844398ba694b303ec09180d683bb077452c90dd2bae1bd4af696ad08d2582cb5b96aeaac7558c01656ad94b2575c37a95ed21ba0774b59812b2d5a118cb5b56adad6604ac86e8a592bae1bd4af6967f2d595a961d08306abaf575cb0590dd2d665a9452c81dd2d6a1184b5bd585001d5ad6b0591052d595a96aeb960b0af6437452c81dd050e57b4b5296a71086441424f947d0b5650cc60c56b3a1ba29640ee96b1a5e65abe5e0800ead4722bc42755d7a1ba29640ee83bb2bae4b44b5196a52d5b5a9cb55c53b00795aa639587faad4f1d9c3b5884906ca1842b52c28716fa003ab51c60b0c1e21241b2876ca1bb296486e86f52bda5a8c095868d07dd5a8e52c90dd0dea57b40ee92f32d2b5a540078f0b8b123c2c01e56958246003c2c4860caceb59fcb3a8472a1bb43740ee8a592d2a582c1f781dd14b25a54b0590dd0af62e4401e56a18af658fc30650dd83ba2964b4a857b050e57b4b318b7d21ba210c007849f0b56012460c569f95e62d8c5838ac521720b14b4ec74714dd327e64f969b95ee2b240b3c859058a059ab0ccb4d16c658645b05699ad2e29bc44c8ae0ad2f28343778ad6ad2b0eecaeb9663007a)) (q (ReplayFast.packedGroup 6 0x5a8c8d4962c9deb0f0c5da802d019a58143094e238b0e5c5c42897189bcb102c1f581dd0a1a22a46f28ef50dea1c0c3938cc10af651d471196ee9deb37940ee850d081622a41f5917708f211d42bd94750952087477a96ef0dc656742fd94d0ab3b1dac14396a90a76336666c800e9deb0f841f18ef5007937960ee850d08160fac6f286f50e0633042bd8bb1263d562eaf094d09c470f841ed8851057e0d544274de583ba143420588a907d61854226847908ea15ec32194750e6257fc7118de527332b7c25d887326173f0c5308a63141a288c3758b491e9a2d2a711d5ff0786567456f4de587c20f6c42882bf1bca46a4711884ea3530b44b7e4de586aa213c372821917ae097434883590c2522a638f872b08e9102e1f581dd0a1a46a42c3843d0876578cb058de50e06118c9858bb50c7a0e9484396a3007a4e642b488a911de102c12e83650d16184a454d717115214f29ccd1a907d6161caf1960b1bca1c0c0ee930b176a0e94b51803d087610f43459398a61746a46f2846908c61c0c1f585872bc6582c220843d03ba143498595a70c7e00b4b44958aad4709fc13c825cab1719e4309836506b2097413c958b07d95a262c397170c260d8c6f4567b8eea2c12ad3c5870786198c06686130cca5c5cb44530b9bca1c0c1f591a90b0e578cb05843b087a0774286930b0c7e00b4b3d93998b0e184c1b2835904ba20b4b79530b9bca077428683eb235210f421d85872bc6582c234930b0cc6033430996552dc14c2e2c383e1261600f429685570c2603ec3314de587d646a4af193991bca569aaf1c441087a161c3b695ed16fa0d94309812b2d55569e0ee960f273246a421d843d0b0e0facb0595a72b7a1974af183d7007a1a2c29e55e3976a0e9431e88ef1111569e1f591a90b0e582c0ee850d08f612b4b079399088210ec21e861507861134aff95e32d46569aaf5cb4d16aa1b2caf556a38b0e184c1b183e1007a5a8c29e571b8dd62ef45058a631462201c5ae8d4716a5578eaf1971787c21a4401e5399a352110421e83eb03ba4e64a3a96f523524e6423081dd08761134ade9716ae33184c1b1884eae2f0f0c32186392b4a5c3e56796ff8ba22b52b70c8eb2e060fb29ccd1a9088210f41f581dd27322ed4b7096f5843a1db2b70d39907d607745da863d0a1a11ec397960f235210ec21e844d1a460e9498596f5078609fc13c825d02fe2b747e1959915ae1bbc5048bbd186e2944b70965b264651fe2e38aa2a7330774286847b07d646a421e843b2c1e4c2c39785870c2a11349cc93b10c2618fc1b2802d173651fab79d1fb04ba540440c957d8a7a00f2a3fc35906ca51fcaaa9700a8ff0f0cad295a31f860f0cb7a8ad704f209740bf86ef14122ef461b8a5114c6596c56f93231a8e2a9a9ccc3eb235210f421d960f26160774286847b095a1104226812b2bc657b4a3f8b7ca6170f841f1803d0d221fb429e51a987d60774286930b0af618e42d2864328ea5bccb7f970711ce5c3c37a870308de5bbcabe91a907b20e64158825d06aa0d9410c81c527320cbc7995399885207dc92780a32732003ab8acb470ba22d8aabec7030dea0fac0ee850d007609e4abe800f06aa035402c8ded0b6e213ab87c1dd26165bcc28696ff2e0e16941f5844d22ee5c3ca3a83990c8618541e19713043a5bbc371884b2e155c4eaff95a79f862b8486e959d14da569ab87c64328ea18541e1970d2e1e5bbc42197129bc32d445af8de116c95c4ea3a96f5050e3e1c2fd8dfaae1f57fcad28ab12b3a55a2b83c7230e5e11d2b7fd6ff26165c1cb87571187da582e095960aae1f5bfc39a570d85a20e84afb824b03365c2eae9836eae0f11bc39d56ff83ba4c2cb7994750b4a0fac28683c32dfe1c0cafb970707320ad412e821d15c22b747c59709949230dc91b8ad8ae0f077498586432dfe11bc31c96f311d65c0c8d4d6f523520fb2b81c03b2c6e5402b7fc1dd2616190cb7994750b4a0fac28683c3089a45dcb7f83d707b20e6415a970315be5c1c10e8f092c5d5c1ead28f8b15ae5c1652595b1941656c2b81d47507320b44afb95a104960dbc2fe97019a1e1702b7fc1dd0a1a11d425491772de64c2c321863911d65404b7a56fd85ae06b2b7dc84b0dc65aeab7cc4db00795bd61f6812702561702b79c1dd2616190c31c83eb07b60f8cb7996f50e4623c4b7bc68d2b7a2fcc6fb56f587d6077498583e32de611bc00e863907b619140a985a50a1a1c0cafb8339016e3ccab79c1dd2dd31434b52d1772b793bd634887f11de956f634695bcabef0b44b52530b83ba0fac2868d251a4e1bd438184ad093e12a439487212dd257dc31f802d26165bbeaf6821d0ed21db4b5ac4db0ff54c2e31e863f0c2a0f0cb5a8add15be3e2cb778a4b1492318461b88732dc2599c44c86652db65bb40a6930aaddb173c53d56e7adce2d82b5ac63d05a20e8495596bd060e5b6c47496b5067d57deb7685812de657b4b6f95f709b61db41b28612ade70f0c56e8f8b149230dc56a85c72dc15bc656c877515b55bbeb738f8b149629246308c372db221cc6a2965b2ccd5bb628682d12d924aac3318c09081223bab75cbb5074a421ab74cc9703b95b9e5aa8aab16b62c1c56296e58eea1f1c912435586c20d5412e56b581561b0a67cc8a5109d325e3468c9687d7077467c86f507d6) (q (ReplayFast.packedGroup 6 0x21dcbd1caf51cea2d92bd0c0af01660cbc0a95749806e1fecba84f3f8c16136c2d596a11e7e5d22bcfc08b2f3b4b643994e2f94163184717979b95e2376c56157998fe6085c3b4579781a2003abcac2b102f206540ba825d082607dabc9c78526e12e862c08ba0af23183c35e811901ad5dfe5c09370a73322f4bb4860a9743022caff844d17425dfc30a850d1a4a1914b9691771f86581486e8a6d112a19949cc96c4aeff5aacbbf578f83420c02bc6c6791bf537966f295a4af172b5cbc4c49915b55e1e24c8b049997332cb94578586163dbca6582ab084d5e0e9b88abcaf030c0c0f58306aeff2e8422683bb0c1619e4bbec66529a655b4b708add0b8e2cf4bbdc49916815de656896e98b8e2b525d0d6e917425dde63f95bcad575aacaa395ad0b555da629a8e40aea70934183574381161cd25d0d6ab2a8e16ac349959281172e8404597132ea65d0cb83872f0a0211dcbb3d74f20695d4e424857b26360eec79c574397421ce424f808b2e264c6c691888d102a5d0c235903522fe040c1db905b049a5da4a205743ae265d9a045c58101155cfe73a90b714dd022e5d081dd089a5cfc04597430a1a34942d294752de645dcb8382b52eb63004ba99777102a109468d811f0b815ddebad975120b6003c16a977381220162ba9c50d18023494a3a82b52de62e840ee9753102a5db62128421064a493aba9c50d08ea3494a3a85a520b65d4c26d85fb2eae1da442195b8aea73e1c3b5843924a659daba1c08b2e7e2e84226974318de13541dd91052e0e5d4c40c87632ee65d6cbb685aaaee70514937576d80fa01d4600802d2bbe003aba9cba12e8631bc26a970707765cfc22697511a7616ac33f97532eb740dc5798aed1532593455983152eb55d0ebb69742aedf0e041a9576990865d762df974d8092003a939c6e329661da2045d73f17421134bb4850d1a4a1694a3a96f308ea5c1c254976f006e5d343e297730c061d7c3b1975d24e65dd4423800f00b22904045833eaeeb0b4c0cd957eaee75dc400780d10c261994094976305aa0162bb8c6e304361db2ba6c8eb106a092412882530ed2212c183903715be5d34579576f91d6521c41a824905525be43b55769aed25db6b83872f0a0211dcbb5d74f0b555d4606380d12ea15da639c849f2e8631bc1dd85ab0d1e183407b9759a7821702ba1cba1290e2e8439c849f03ba5d9c23585ab2e9e136cbac86e30eca5d0c01e81c1005a0aa4144576788f20eec01486110ece4f04bb2c8430b7d5d8e81b8af315ee5d867c78cacaebf365c6fc575da06e2bcc576964d1f1e5d6e42c8bd118555d663b494b32eaa5d5e10b803caeab5d04016575380fa01d4ba8d74700595d3e30595ad0c215d367c48f8b1496282c6578f2315da5d2eb268c2aae9318345b3804b2e8f416c0075745ab260c1aba1c02908f216acba0c073001d5cfe96c868d2e415cbe1a996cb15bd578e72a8ab0974316045d054db831a2a5a5d0cba12e265c9ca6d95f308f200ac1dd861100523d2c004822d0e5e07740e081250d1600f444388152bc55b86aa88b62abe7551c81a95ad824a564aa6dcba12e265c9c882847508ee18440148f4b2027012c81a4ba1adc219e45d04f359bca0c2c1848f8e9bcb56b442c90132e312e86b708de5089a3cd4256872f2e7a5cfc2358add2e5e57cc42c92bf00f60c2c5d08a4329b55cfe226973d1a4a11e41dd80290c222b74b978f4b27822164025830b01653cd6882847508ee00a4286942b1e963cd456e573d95ba5cbcb9dcf7710b15ce65a18a8f2e6f1724594573596e62ac2b99cae50ba22baab70d6e12e421cbcb9988e52de65caab99d72127625aac56e844d0b4a11acadc88472e620c2c7bb8ba11f115cc642c972f9496282cb948adeae5b2d445ac8b652c2a2e046a3572b89521aeab94cad715b23dd47a256e1adc25bccb93c60b2d560eeab92c1c1045a0a22b91caed07922c02b70cde527625c843978adf1f861134adc88472d5618542d2840b14c2296c5068c99186e585456596e11f8239d2b90d10508ea1434305571f95ea0f24584571d8fb237e2ad2caf3160e0f24ad2571995de0f245814de58b023792b8bc18d158d5c4e3218d24ae070abc41a56fd9d221092b79c6391a495b867a386ef16aa05fca448858ad57182cb5096a980723902af1c82b051137966f292d9893e56f277acb250b8e2cfa6f2d10508ea11dc39c80290a0e1434a15940b23aa182c06b803d0fde0ab441a8cd79146015a205d69910ee351c62243eb95ea2d145848ac7224e2a420eec1dd0a1a0fac2058de50b0e10f422095e32c16335c381846308d21c7c7118ef5004e4b6401e83ed1d82198c33d861306c64c7ab02c7cf0fb22d4a96cc27906aa4c7a77ac5870c2a0f0c5da802d019a041431f86132bee5a2c332889914da318456a8adf2db23514b2a8e619cc22bea66bc3eb1bca578c2c3960b088210ec21e840b03ba14342268ef50c721694321947508c25814711958b07ae23b439b92d903d6335a96cc3d7078657dcb5192d906b219943095689864e0c0ab02c1dd1dea51d41f5840b1bca161c22095e32c1610ec31c958b0e5a09e4b81962d2b3b46a41aa4ef587d63794af185872c16110421e840b03ba1434226847b0e561cc42c38e231dea18541e1959d2e25569e33d853cab3b3b041d283ed1112) (ReplayFast.packedGroup 6 0x211c30696032e895efe2eb8a92af3f581465655c58cca5b84b028cad2b8a2d6ab66caf1046a2b0ab3ecaef046a2b02b3ac051001d58a681b8aeaab8b571457996cd16c1521657a8aeb0c562b9a92cc3bd00723904b3e4763a06e58a21dec76301161bd4b3a948507791d8e04586f52cea11c41de87230e421c0c3b197512f3d1d8e01b81c30af631bc78c848d0ec65e7c0688121001e49640be579f8d1e34eabb1c5b700b152162bd8f19290a16acbcf803caceb022c1de87210dea59fcb3a87670eda1fa4a59967d8b0231bab1fc235156140a681b8aca9e0b19fc30781190d810ef666b83bd01161c0c37a81dd1e0a1cecba1857b08e23c6481497d12cfa239c0f8857b2c7e34ec2d580fd005a3dbc158832f084107c691c81f1084959f6be896330cf234eab04c381156140a6be8848d2c12211c93a902900a63062814c57b05b600f40bc817524e609ec12e90292f7d58262bd97c7007a16acbc280732f3e00b43b1827b04b948c603c94e89e0b022c37a85811e0a3c6626d92309e0b077404586f50e06335c1de87291e0a5d8c473846d1e32160424f967d0cca582442385bf1a6a023400782d324e65974af78f89104d582642785b72f8e00f4bc2860700b25f5c016960900d603f419e9238afaf085cba4c2a704b93c6601c80372e921fec78c8425023e422abb1c5810cf25f24b3ec08b19ae5f6a782c5812cfa136c782567d99ae022c23687292fae5f441de87030dea5f6c33297dd2cba40dcb3e9762afbb49d41808307067e01dc036802d007a085cbe257db88da5f442c0849f0e061bd430695b90b82211c02897c6afb352ccbe257d799ae23a4be7522f89b648babeacac906222c2abe9c8e90cf21aea79fc253077d0ef61de8cd701161c0c37a81dd2fa61cecba1857b08e23004bea88e71e7e3ccc2d597d10d160cbc0378103091a5f1c1df884704a616fc04e84269e7f15ec79f57d58af65f242468c02ae8759fc23996750ece1db4bc2802900125d0c01c87faafa70ef466b808b093e5f34601c6792c050ef61dc932719ae022c38186f5077a11cc93a857b07724c9cbe88c0324aa463cbe343bd87724c9c66b88e901161c0c37a849f08de1ca4be797d12c062b7493a868b0cca16041dc884f2f8e16dc01e97850c0e0164081806d077a5f4c1268e16afa73ddc5688cad2aa5580e2c0860d2c061702be8c58100725d24347860caf9f19e4b9557cd88de1ca42368c012da640dcb1495eeaf975f2433f97490c195f2626d867b0c155f1ebe294b3001d5f163b492bb2da95f0e30686110d223902be0c34d0226030abdfc01b067607da854c6d32151335e2c08cd6a61b0a749868a54841f0d4c1a7826b041d5a6e063802c99af5a6c349860d0116048401c8cd708de123461851d58d2600e40ee9227108a475430685011c821f9cba857bd807a032cbddd79900595a7e1c58ae2ad372154b4d969f03ba1a342bd8b91117a5ee63f9803caf6b1a3445c569fac8e5a6e2c08cd6ad231cfc59f560980e259da883c0cb001d22b6456860a9d231084212832f1d2137861b9969099af1a3442a860b2b7259fa64fd4fb03212e86b048aa4811716045d097130116327c01c8c6f1c821354882888d188212a44438cd711de19fc883860c99af2e84b898c9f18de00e472084d52d49327e5d097130116335cbda8de12f722234b508b9f06e6199433d917300b65d3c08184d5220a00b48bf84ad04a6095c39a969f24e6578c64f8af316c62b147aa8b732d39327e007947d29965eec64f969b1ce659f2b4fc7c5257607dc185969f2f7732b4b4d57b9af6a2e84b8983bb2f6f19e430557b599ae2e84b89808b0e66127cbda846b110e5a84add868d11dd5ed6b8983bb2eca182ab93c33f1481335e5d097132e4e022c22695f308f20eec014861119ae1994bd9d7b115c1335e06b8cd7110d5ec656b8ad90e862b6a5d0c58117415eb633f9790ae87035ca59853b0c1d2e865d096f32e8619fcb90860d0952441aba1cba10cf25d0abcfd78509aa49cc3b482172ea95e163b382810ed95d0e5d096f30c165a841dd4e2f862e29ea6f0d6f30cfa5c84305860d09520eec35e81192d412e86717868f01162e84ba187331c5e5e7cb0c88e71bc14f86b9a88589bc31a2c01e849f2eca11ac33284ad03ba11349f085ab0c8a51d42fd85fd042e5dc47c3876d001e1f14363884b00b20234bc28859195a292c5058de0a7c31a2c01e97ad27c2009cbd882a5042e1da414297b3108e01342df975d00fe02840ca81f6af675eb40138665042e1da43e282852f52003c037978510b2292c5058cad16a21b246f057b180ea068401e800f05a65ebe10b97a7001d4f86bd6802d00f201f4081807301fa4f82bd6c8430dc65d729f0c05b007a4f8442394330b7d4f86af1800f24e609ec7b4842502fe532cb008a4b195e0bac56393e1157d5d966928479077600a4015861127823d2c004976528515eae3f98f86af4f06f40be57a5a4e6003a717c08b17425d0cbcf961911ce1ccc9d8846b093e07742268f3f0c2a19142d294751bf65b142e08843108e136cbd297a7007a085c3b482852f52003c0468e2f2b695ea60ca817c9c5f38bc79257a7806e02443fd97469c5f00f40a882a51c5e292c42c96010616109abd2c1a1060e0c14b3b8373049a0ca4b008769149629243e28c61186e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5394bd6d1052e9d539604597ef0e625394bb2d5c715c15396743846b011645cc0ee807d005a53941938c0111c64684210884704a20c02a72c08b1d0e45cc03a807d0af6591cb7992bf0952406c42d980330193a1eb2397ef011611dc39587311d0e5394ae855c7ac7e2b2aa72d64707763494bdb4e878116591c23b87310e5611e40148c7f07763494bf794e51d0e210c424860b0c225d9402b8f4a9d0f113401483bb1d0e0c9c64b95c730020c0aae3c3732b8e5e46aff8adf10ea5cae5308a0d2e51571e2c09808a6932d445b28b5f165a2d1c36493489d0f00ac01493272fee05fc0d5816d0eda3f0c7438adf2b8e5b0c7399484a9cb022cb2384770e621cac23c802b00520eecb078d252fde0774a7293272f225fdc0b881aaa9cb1cc419388e323425cac42288472e9e1844a7280091e955e4669283bb08f200ac014932705825e42665cccb1ea15e46bfb81ab02da05ac004876d2f5a5e4432e867b302b0a2401e5813921a604656d97ff952e3f54566564781161c0c37a97ef2ffe591c2d298110e3e18e43938ab12cba08d45655811b01e15eca96580f908e217c1825647affe15ec04587250e4e1bd4bf796472d5615ec78c848d10a65e34814551795be2b84b1f9516b01b15ecba795471c82601e01c9592aa2f2a6457b8af115662b8c57787cf2a2d591ebff857b01161c7c37a97ef300e6024b23580b891a16fab23c57b18de591ac04d7851e323672c03c08b0dea5ffcc038e410072591ac03c57b10a6601678e98039e7a003abffc08b0e061bd466087252cfe349c37a97feb0031604ba757ff8052325cbfec581263d5fde64b8f09060e1624ba757efafde5fdc96c97fb8af6441423a850d2ed55fe60b88a40afef022c0ee87252ca15fbebf79776afeb1e1484b57f39462201abf7c08b0e4a214437a8d272cfe1c0c6608029192e3a4a8e1cb5d0c562d02784c30706020cb40404c97909a18446378e18877b214446491c28117022c37a8703077a3c243218d27093e1ca43908c9715ba18f432197ef0ec71d8cb6957ef8c7a19245da86430a1a30241d988ef24ea5fbc180830b064a020402485c10d161a3c2fd803d2f0a5fc6332979f2aa15f364868fd49e13325c1de850d01161c0c78487210e46349c2d297cd15b94f569ea8c70af9b18e4be697ef206e5ccabf7d2752ced5f3630a97cd206e4f8457a97eb94963184b1857cd8c2a49d4183830506e60c2c42c8a4b18c25e8e43b8ade9e133c2456e56bd98e233cc6fc4f09992e0ef430a808b0e061bd40ee96bd1a4e1cec32285a528ea18e447397a305625f341b9824d1c361cec158887714c2298c52d8c991c0a30dc42c8f330616109c0a08ae11e125fa6332909c9e133c242e091030eda55c2784c0a3011a07dc00781bd1e1255c2be6c1f108420cbc0a88f6f0072346cb6e57a3af464f845258a4918c230dcb188af516ca2d7458487cf1bf15e8e93a830726e60934b008c992f9a298453787691b1a1f14bd156bd8a1a1854381849f08de1ca42c097e92fde5af460097eb2b721704082884700920c040508080afdf59bc7c58a4b18c22b2c6ed963f15915fae2c0850d2d7a59dc42395b8afd312a424f850d0c2a23a4bf596bd2fd2170408280490cc6020404e86c2afd73e3c42c8a4b18c258c4b3757e98b0212a424f850d2d7a56e42e088472d920c14331833f014a1b0a64bc1dd077a022c64b846f2ca32154ade8e970a721232b18c87724b35b2cb4f8ab29bc321dc4398c450eea335e5788c7116090ef666b8de101160ef4443888d24b20dccb288af316aa2d8c3ec963116865fa4238954722fe310405c8ac5160e0b14bf557e9963217145945631af6e3904b3f80392c61594666b808b077a221c44696512fd211c48bf8c4111de5fb63919028afd70f248168df8afd3496476d565199ae378404583bd110e223492c97e90af6551caf9860b1c8200e4b2857e9acfe5edaba1cf8f2d9a216452a890d159608d455a8a9507925472ad9ce75159537860458cd7077a221c44692590dea56cc39197430af611c478c8c41091a3782bf3d0b921262252ad9c887111a496438186f50e76205479c87692cfe09347b681032069496624f846d0e4231046f0cc0311dd0ef666b808b077a49646f087210e465f9cb1895b320515f9e0458de10e422b74b3f97e5af6e3b6e56a85c71db55c76575971d15fd5f8e33286beafc31f646b48d5f112a09bc292811720e95f7e07583fcafb71f6477a564591321f64b8c4de1a4b20ef466b808b03ba1604b228de0ac8714dc2465631ac8645caad9d35b1e6537862c08de10e0659fc23980292b661cecbdb88e72d0a59acbed955903e205441978421055658c2bedd67f0b020c8cbed96870cca0dcc7a88a6d18c2585c7fc968f1d9a2d02bdbc5812f6d5f767668adaafb759fcab957cf8eea201aad9c5072cfe160438186f5264e5f4cb42966b2b665cd442c97cd94a25f1e702957115bd56ceb43830b10b2292461b8f570cca183cba2884705a656cab01c30b06113786381872915c2581456e8de12f8e5f34be7960320515f3e2c086650d1632b4720830b2d0e3e22be3c5810952127c33c86bd0b82052cae2d3c10c19378639488e92f9e40a447497cf0b021ca42378ae10e06580c332868b2b8a3d5c720830b14da5a1c6308de0ac07160424f87032b72) (ReplayFast.packedGroup 6 0x6094a058a5d207231bc7a486792af13d2633282d7089a55b47a4962306e6565e1b4821f2bc13d265308a5b141a30dc7a88f4894bb0b5c226958904320da41b983a507325864558973514b9502ec1291d50b02022c0ee97c301a6565cb81872f220a502c01e87ef043e06f41568288ae07475496c8738abf71fbc4679702ab2f4754bce556996aa2d846b38b4c94bb57fc52e9568a6174c2cb1151d58b02022c66b86f50e06609400482d72fa61c8c390801d23aa57ec691928b111a0e941d38f6d2b12462cb3f80850c220d7c0be81b30cca0ce405b96592b2e3e2c5288bcd1abe2c942e78a8aabf71bd438198252fa61c8c8ea87210116160416b884f19ae0774c1390390c2231bcafd821906d20e6416b97b70d1658dc475980eabf7033481c8f6d005a141c33282d70d1657ec0d98ebb30622d544838b62b0633af4066801d0782199416b94892f6e16dc345980f0832104c05a982f2fb75f6c656582f965a60b62e78a92a3ab022c2c082d7109e4754c1386910cfa228cc14d637301d609e16b860b2b12390410c803b2afd5f4e0458581304a335c0ee98272fa655e444683a50cf25622be9c6f505ae1c0cbe9898d2b1240e4637982930571a2cafd5829837a5782ac4c60b0c1a1404066802c931b0b5c10c981906d206cc1cc8add2e6a5b4442c958914a229245e68c371b422632b68d73510b2292c5288c9918c22f34b6896052b7e2b62b68cac916b22d94b6895beafa71bd416b87030e7611b4c14866520721844066802d04320da41b983992fa65814bb096e6b0530b5c305860d1c82033401d802d03866062c13c08b0b021bd4c1282d71bd160962c0808b2cae608e81c9821a5a2003ac0fcbaf109d6076016981b874a223263bcd810f9231dac0cc21902f9370eb028dc297d71dd45f58eccaccb1c9438f838b15f2599457d50019ed21fe26cfc18d20021f649408d9eb00b07641445717ae2e2ab2bf9d0bb124d5b46b688b5f28562c2ab68c7c9112608fc58251c3a3862c9aacac9250e9950ae1c58ecc9deb21344248ef4a5e32d4c58192f1154d3ac6112837099af022c0ee82d119ae50ac28685a528ea0e8475895f6a857335c2bd85ab257e022caca97f303ba5b4488284752e4250ac429868b091a5fe668785beafe70b4437a870308e2213c42f92aaaeef0b441cb95a0ad8711c4afb55958116335c2bd81dd257e16ac03e80752d8656542358f32ab2b0b44aca56c399ae022c0ee857b0b565b0cbbb91052f6d5dde2bd85ab2da301d403e82d108d65652b61c07500fa0b442389595874200b4b61836899af022c0ee8cd70a1a349469383a11b960354b684ef5807a06f4afd4cd78116077466b92d126c21134aca847908ee583c63f802900563bd439587312eee003c95697f906e60e5c7e195ff2fe61bac5de8a0b14c628c4b118aad16ba2d5c58497fb8f8e3612bfcc2d106d205b478457f78c562c92bf9cfc32bfe2d3c5a58aa516022d24abb87c7053a4374bf95777a5a24d8416883bd2fee003c9568fc30cba569c01e821f06d20dcc1cb97d30582581414481b30e2a2b7c50b95a398c2588a77ad59501164d8423b81dd19ae4b44168844d2ff66014397800f255a5ddc2c0860b18de1994345803d043e0da41b983972b46605c77a97f91acf359c7a357f996c22ab458487d92ff13bd677a8b54b02f2d345528b011f825fe2c07c03d2bf63da413b8834aeef5654bbb5805ab2a022c63f81dd19ae4b44226800f255a56f42c0860b0cca5ec4b7057fda68625d2ad1d5a316c55fde069867f0c1d565604582d10dea5ff4aca57d396ca2d7c5578b0b16b2599c875c7c721d55dae3e48adaabf757ec01e55958e061bd404581dd19ae4b449b082d12ed61c843918473005200ac28392f72fee5fecc0085810c161a2caca87fd1ed2003aacac8eb2a82565441a97d3001d600696897eeaff7022c0ee8cd72f6d5fe618d8cacafef1c840ee9650a5ef0b441cb8f2725ed5f4e13b817caabf1f9caaf576b81164d8438186f503ba335c96882d12da21cec2398e9d0052141caba976b2fa65fbcb4296052cd61604427860b0c2216dc332918b06be32b418594cb016a0784b6a57efa55a003abd6c7672f0a1feabb5c08b03ba335c96896d12ca15d9e5b0971396565bce2e58b1aada31c0c168846d074257dc1b48dcb16ce5b0e10c800e99af0b4428083bb07421c0c1b48dcb2bee03545b382192ca5022e04597ef2c8e335cb898887111a235446b96c31cb211d43989028ad87335cb239713111a45fc28096c30af65d9ab61ccd72c8e5c4c045888d076a45fc2808c97110e218423b87310b0258b4ba797f92a553a1e81b967d2d9a2bb454c8ab315c61f24a8a4cd781163a1cb238cd70e5622a4286910529c9335e743964719ae5feab20c09d083d53962bd976a99af5394b2397ef01161cc4ae88cd71d0e11ac04587312c8e0c9c6008a432de61694b68947499af022c39897ef29ca591cae897ef29ca022c7439647089a5bcc30a85a528ea590456f8cd71f865b0a66bc73115be15ec22697ad19ad5906423885f301e095c1814cd795c23d5c5368c6111da33ecc0286c72c8234fc66b56f39d0e15ec2d596f330195eb633295b8ade73a1c045857b0b56127c4298f3d2eb953960458e8722e6591cb79857b29ca1cacbd654e59d0e45ccb2396f30af6)) (q (ReplayFast.packedGroup 6 0x11045ed961508be1194b27839d2516583433295992e6a3ff67fe8ff8ac9f223478c561582a210f42c38611019a607478c55dd88ce607278cc68d1e314c2e98591faab3f0e841b4530ba3520da2136cb55169a2d6c1368f44a24b0854ba44f199e32054421e844117b6199422691251f8657fcb608a6f1ea22b82892c151087a11045ed8f190cba161c30880cd18de19940ee846308d2119c39d868b005a00f415296af0742528c56e97352f6e5f6cb454f1982a210f42208bdb0b0e31bc3088f19019a4494985959f072e5772acfc44d06e6567ca51845f2f39567e332959ea617119ca5195dca24b0774226930b224a0b441b4964f16c658545de8a5110b2554418584650602092c016564f85a20da4101930b1f861134b278b6116aa2d347a3877b0fb228245f4874cac9f0b441b4964f08be1194aee88e51db5593eb27802ca24b4c2c415881503ba4494397868b007a5abc016979d88ca57744728ad10bc62d845aa8b1916862d343bd8d40af2318ac6e256af842a601412e5125a616003439c81ad08be4492b27c2152bc14c2e3818467224b1a2c016803d042a47ea78cc151087a161c3088c6f08822f6c78c80cd03ba4494168930b08be00b41d08369042a0924b2c803ca6170b4433281dd089a1ce4345803d055a4c2c1b48373074255a4c13850708ca20d43e2889514da3184a778ff90b962c8c6b38b2aa24b054421e85870c2231bc2208bdb1e320334332844d224a12a422f84610e5e00b4b70964f001a06b4b57803d042a0aa412e56af8cca14ec314979d15b9449633c8151087a161c3088c6f08822f6c78c8665089a1ce4b42912506e655a4345803d2c6e0ab441a87c5112a29b463096af08ca585c7fc88771ace55dab57c373089a4b1ea51959ea24b3c64b428739019a19940ee92c7005a141c345803d055a20d43e28e9122494b1e33282b32cb200f410a92c704b95966296853b1069593e1b994a33061567ec1395692e6a5236656931f8fb22b62985c2150502567c01652c783b207ac14484210f8a449656e973519593c6606686650b0e002c381846308d21c8c233801d005a1a2c01e8215055209741d0835d07320214acb86792c6e462c41a85b7015e1f14b2c976115b92f6e2c38c6f1e325e1401e415182a21604045844d224a52341b992c70c161834b2b958917b612ec2808e4106be0e9412b88a900764c7caff930b15bd4c7e37a87272afd4b1ea46912502a2160404581dd089a199481c92d10c2231bc1ae835f263e3b041d28887117e216c46988d52c5a565c363800f02ee1974345803d05120a2c16087311c0e593c58e8b4716a22d7c2a487730f8e4b1c405564f9c0e581444a8a711c0a2b6c63b880b0ee62c4c2a48b3c9c0f2d6459f8fe916a658147038894a63f022ca468581224a40e4308835d18de054498f88510d2200f4acb956306e61134bc855978dea213aab1c851118e394a98fc08b0b020544a469125207218441ae83730cca1134ab1931f2b0b3f0cc139605112a29bc5368a0d18c2588c5d3531f8dea4c7aab1d1250116335c2c08151291a608c81c861106ba033463792d10e3e1cac39688a908ee00ac28383c103621a2c470980f10863e8cac2548da24a160404581dd2ac6595cac482d72919561603f85aaaac740e4637982105ae565a8eaceab154d44962c0808b23aa44945e0860b0c1a2ea45ed80d304ae136c00786e32fb144968ea808b03ba5f1489283a7074a56140165125a3aa077404597c53042558c0ee808b2f8a160466b85010c0e38741dd94a30b562ebc0819125109d558e0ee808b2f8a05442c08cd70dea1c94ab1967f175e1404303837119ce528c10e9125020630928eac08b03ba3aa4b5781dd01163aa4b2798209b3f1db41b3884e82a305442c0808b03ba367cbe298172f864752c0bc1dd011605446cf97c5304205440ee808b1b3e593cbe2d2ad0c0e3ac2be1d8211c3b212c3038e1cab0b1404c104ea985ae3aa28ead5630a02558c3038eb1175e0dc410e8223005a040c00791d52b095a5e5d8836aac9f181c5d7836aaac718441af876ca9035eb430394811d630b5c75854819e32607c4238371043a088cab151d5825201628bec69305b203548fe95849b3f05442c0808b03ba182c3068ba909b608746cf8bb106d1367e10e80d317822f6c12b94812f89297615c883482a32974c1291d50b02022c0ee97c32072184463781511b3e1cbc23b888d22fa0d7c40a882b2bc2502e0de82889b3f054404585812f8640e430880cd2816475466b8739111a19942268373074a0e74016846b2dc23aec5628b551556367c5a64ebba02a292c5058fc32ec2605c9eb86ef031a1f6455341518b02022cbe1903918de609416b81dd2b2e297475d97070056475439784772816335c04585812f8640e430880cd18de1994c128fc303ba11341b9835f07820adcc1395692f6e1a2c01e81bd05121f1440a8895195a29bc185842702a25a5c0bf964f03ed609e5a88b591ace2d9275dd1d519ae022c2c097c3207231bcc1282d703ba609c1b48ebb13e605ecc155831b02e5e745aa8d6716c1609e226970386e65c0abe9cad91ace2b5abe1c08b304a0b5c8ea858103ba1134ac4821906d20dcc1d29702af3b40545258a0b1f86605cad797170ddd5c0e56b8adf1e93359c56c4a5d811616040ee8cd723aa) (ReplayFast.packedGroup 6 0x51d40ef88530bfa17e40ee959708d2022c6658bae9d0f3a1cb2e4e5791ae34726c3ce572da530262128861083d22a67a890dd14d90ffe0ef81510bfa17ec2fc850d03ba113438f872b0e5a22a48bb92c508f60074005800d0c8a1694a3a86430c72214c347958b1f0a213cbc283ff05b6389c049918b1b0d0ffe10a8adf06da0dccbe941dfab521a340a881df212a302431e83ff089a3ff488ac66529a644541368b62a22b19942e39551167a2d043a18b3e9ffb118c7a4cedb2c1923e647c8b169d770ac46f2cc41084a47142104c09ab5237940ee81510bfa077c5da956117b21ffc1ff850d1e9211ec3978d2315ba1994aa8844d1d76302488a8a9712962b2a7a4c15103be425431e83ff08c658340ef909508c6054431e83ff1db52f661d28bd89bcb05440ef863d176a1a4434988c12c6e00f43f793f083bf0ffcad4909502a217f4332850d0c2a077422686790cc6009c08081071bca1a34ab081df29a657fcaf5956d2e5a21cc52d8c370b8e41c444a41df91ce003423196851e9208b4b42865d2cd61cec7a881df14da31846f096169e930db46e582752ade10945b9979f2cd537960a8850d07fe19e433181070202041401395a9212a10ec006800b0bfa17e4332861503ba1134346868f1e9211ecb9684ad0e5e06ac7fe92392eb6580c6f24ffd8c2a4a746e585bf01262b7c05b830b1ffa2d545a687d927b93ff67c58cad149656c47e04f498cf21a2cb1b95a90d1a4254ab081510a1a0ffc33181070202009c00685fd0cca07742318f49045a524cb0a96e09e931a341b68275050220d4475841f06162b743328ffd2aa10ffe96381510c72190ca3a85a5212a118423495a9087619942868615089a56f47a4968515ba5cc4185873903420c241b98c012bba29b4630840b07fe53ba7a4c665089a5a1456e8ad72e66386c7a493d727ba2b027a4c3811e914b1e0ee81510bfa51d488e82d10a1a190c84a84692b5210ec332844d2b7a558410a836d06e64b1aad4d095088205442fd97852ac142560a881dd011614342fe929d0bf2425423c93499762565a84ac5fd28ea381e6658baf2239332e16b821906e107c6a09959682a305440058587087a11040f8835d1996182a1aec88d110e1844637962d06ba4952665c68d1c0e42543328151087a11045ed81f1089a558401b95a90cf2597c9a48ccb15bd5986aff974916b9597e21e85870e06118c233965f2cc25a2c56f8f5114e2381456a8acb1ce65a4c622837b160a393c57c5661864e3004b43565f8e4e5982ad4c5872d5555863459560ab0b1a3cac54e078d1a381a8d4c2d1109d4566595903ba0762d12703d1590cf2054421e85870c22033484a866508822f6c0f881dd23525614429973d001a118c39395970cba5a2c0e082d106ce0a247a8828b14da381c6308adf15aa597cb32968ea35310f42c38c6f2bc14566346867902a210f42c38611019a31bc84a866508822f6c0f8844d2e8a5784ad295ff23521cc4b458fc32efa3684ba48a6f22b25e228d4c8532b4a57fc220844d109e0b448d4912508be56a4bbe97c32e915f167e88ad4ae932d5c58d8b2b169e5d245a257c3af1259145048bbd186e298c6c088732f3b5fdc59f5789969255dc3e48dc4aefb2c5c59385c516815d160a8843d0b0e18440668c6f212a19942208bdb03ba5614af05645ac8a3d14560573d95c2593e56b978915bd5616226846908c211940168737054a1974b5783732b0959167a29043154d589e1b48275084156963818467224b528c892802ca63f0abc212509582a210f498f81f10b0e002c395871f29ca11ec0149094a63f07c498f88d3110d4c7e0f8871f263e05442c3843d0c2211045ed86790e5a10ec22688530b7e343c56895a505a258b467d55a595ae3f0c56f95af15aa2ef43158a631a8e2b6298fc151087a161c30880cd08ca00b422081f118de1cb438f843b10a6562c42782a9042a3d4e1ae91a904b93d2e42383689e6b4c7c44a41f182a210f42c381f10c153c6692a974483e3054421e858700163c640f8861118de589a0f8c68d02a210f42c386111e32002c7a580f508822f6c63781dd089a591479a81f111d21ccc25484610d8a5df20f8c00b1e9603d492a844d0e6a3d4c47381f09ea719ec01e82ab2c9d3cd60ee81511e3210f42208bdb2c8a161c308800b1e9603d40138c6f24aa5d3c332800d089a48e4b9e872f1ea606ac79a95a4ae7b07740a88f190b0e10f42208bdb0c22002c7a5964500525aac23d4f539ea62bda91cd7c324725e74397975b064a5cf2be1c8e50cf621ac212579d8e720adcb27c41f06165cc456e5645801a002c21e85870c223d2c013822d01ea00a463792550e06118c23496450cca161c32e873b0d1600f42b181df2c9e5a2cb359605195a0c2cb439734ac9f23a436241df8556107c0ef8288ac8b11a4231800d001610f42c386111e96009c11680f518de4954332868b007a524cbdb959b2c2b3b6c5798b6116522c1c5a1862b27a95776b228894a9271c8c1578425102a07041444f1982a210f42c38611019a3c64aee8c6f03ba5854348803d29261ccc39a845f005a0e94152888f114e5abab0ac151087a161c30880cd1e325774b0a845f2c9e1ccaba4c6cb0f924b22b60cab9031a2a7a136cb55169a2d6c3b9826ca93b2234232949cac9f054421e8f1926c2))) (q (q (ReplayFast.packedGroup 6 0x170c8818cd88bf3022c39187210c7618fc01681f10c2a3bcc23e910321ba2984537898d1b720f0c2fc4db9a5a611f486e8a6110ee0dcc4c685810c2603541b4884b05ae1c3400781c129de094424581dd05121f146dc52d38b02184c06a8219042a003c960c48b03b943766ca8c99202a0ef45b145ff84ae0db20f8c6151086211c386819d034e27cc12b836f06d2035430183c303e22d5c5b08b65258240522fcd2371592351458541f1908a210c007844b08fa07c21decd6916a907c6a778ae12aa235a44c641df864e29020eec58702a300f40698612811707740ef808b02a214342ff847b08f2161cacb41dd8bfe054428691772b7a022c2ff83bb02a2143423c858703be07c432491772d8a022c2ff83bb02a2143423c858703be07c43098bb52c1e4b4c8bb81dd074a5bd406983bd0e6a197429e803d054a5aba1dec08b0bfe0eec0a8850d08f2161c0ef81f10c26034c5da83a508f6583c8bb81dd0e5e222440a93f1261507c60a8850d011617fc23c858703be07740f885f9077a4ec22fcd0dd0116054428685ff03e217e423c85870016583c96983bb03be185422693b10c2618fc06b803902325eb436188e315be5cac205559790a656e286ec08b02a214342ff81f10bf211e42c3960f25a60eec8bb81df0c2a077422693b10c2618fc069802d2dea197429e803d042a1974aff8fc32e5a4374b028a1714621c540d9828905165c6c4038b4a83e317fc0a8850d22ee56f40a8850d011617fc23c858703be4ec431f83bb22ee07c4b625585960e0e2c56241f182a2143404585ff25a60eec23c858703be4ec431f802d2dea3f0c30980d308f6583c8bb861503ba11342e081f12c321cd432e90dd0a7a292c01e8859054a5abc1cf94a32e6907c62c386131a1e003439781c115ba2b5c0f888152a6602747488adf2e0a3e2aabec0390236515296cce7315c14b063ec8c3a8bff17fcb23843d0b0e077c0a8843b0c2603ecbac45ff8bfe4b642ff808b02a21434239843b2b7917fe38186f50116077c0a8850d0bfe33042c3843b19ad3bb61d082d11e11335e42985b88bff3bb438186f50116077c0a8850d03ba335c5da86490c7a0e9484388ef224a55f424f84a908c6381c32e85ff1bda1ca423187030dea1604adc800f108e4b04c0c557dacfe11cc2b496f50b0e10ec32e86130a7a556e069803c99af077c0a8850d03ba335c01680cd020e0dac42682d705b2594c309523989ba003a66bceed0dea077c0a881dd2ab6127c25484631c0e197466b85ff8a7a17fc301923899af07740a886f52ab6118c7038cd703be143430a8ded0e52118c2c095b9001e211c56f821906d20dcca51955110ed556e0ee815103be022c28680270cc659fc2398eed0e761bd4b7a865d0b0e48e40699585001610ecaad869b0c2a1784abe55858876009c28694a32b4a0ac401e853d0d6a1adc212557d8e765d9cabe960515c155f632e956d14c6296c7028c3715c23d4456d957d007a0854152828903665b4456e557d912e045c28a853d0a7e202c33a8d8b2adf24b44fe556d90ee21ccb6c898d071659ea776c71f0e06022c0ef81510a1a1c84b3f84730016161c21d861301f6034c016955b1dda0e948438829102a4fc48fd555b8e0657dc955808101421702776c08b02a21434390967f03be11cc2c3861301f6198c37a802d2dea034c21d800d0e461c0c30a81dd0bc20704a6981f10f8a206456f955110ee0dcc776825caaa3298464c901515b93bb6a77842b040608547768515007953be50b8bcd18c2294480a8ac51a8a2c1a776cadd1f16292c6308925131a1b4482787130ea6131c4e689c515a2172c241498d9582351458141f18b0e184c06981f1131a3bb401e54d391ca0ad4a5184250842053419e498d8aae569a0f8c82d055255f2045c98d03be05442869349131a0544a3a857b03be0774234808b2472035442981f0a69345dca684e91abee0b44125959e931b0544286898d1d225a9284ac7e716f93a464c681dd08de11a4b28498d82a251d42bd81df0a1a0774748898d22ee1ccc39a84a908c2022c84a865d2472035430180d30b72003c29e8843108e00f410c81bd2f514256a3a8e0710961b8cae9911c931b3a440a8864328ea15ec0ef81dd0dea1c0c234808b19ae381c4c695d32471381eb7a86031c0d3a460a886390c8651d42d286450af6077c286861503ba42548bb85b91086211c9a4843d08c2184cb6296f50e72034c74894d3034257daa69cadd27c2292c6308adf10e6524c3bd964aa9272c542e88b3e9d230acca518e9106d220a440a93f1842a55f29a4c57b03be0544286909522ee16e442388430c8651d40ee844d01164a7406a8603001e5bd410c970306d142560a886390c8651d42bd81df0a1a077437a870308de1c8c234808b258e184c06a80d32692211c007821902fa42540e188eb007660a2963c60322064a742dc52398c26332c88e82d92ca54716a51821d1d5206b484ac2b5294609722fcc71f0e5611ea1ffc24d0ed9077e0ef81510bf61994286844d07fe1a3434585f9212a1c9496997ad2f6542562fc86791f093ff6b718b0c9f0b2b3c454ce6915a917e60a885fd03ba51d42fc84611c0e022a2fcc1510c86077c346867907fe17ec2868615089a17e48bb92c52b0a5e144544bafa9460db2454d55b1f86199445445f982a2) (ReplayFast.packedGroup 6 0x3b34a15913f1e9e1d3407884ed123e25cc4c090f50e7e2f346ca8a5114662164403831504c20a7a6c6ca171462292c389880510b2125418a8b1d0e522aba274cb590da2599c5af8c61124a37bcb818f4e852707c42f09605052636343638ec90cca3d445378a6d14e236544928e052e8a2d6c5b08b5524f20ef44838775007e1d2c3a688050a2e13a421a84c702c23e52ba2c6651ea229bc64c86f705a25814656830b19c20c14b0090dd80da49e2764c84905a2581486e8ec8a3db33d444b50dd8dee1b7c42482d121ba0c2c955802b2cbe49e286ec8492c0a21645248c3724f2225c1e195869b1b0a4c0f896050682022c2f0870d034a47b43328f5114de29b45388d9518c224947028d8d15562d6c5b08b55077a44c43ba86d118ee1d2c3a6880517f6145c2748435120536362c081f101161c340d2873b033e069c168884f1b1a437406a8ef305fe5d8a86ec2d12e8a3bcc30890dd07415d1604580cd0c0e00b428984a30896003a6c6c2d10c2a17f4a3a8e791de63634b0b51ed8526022c38681f1034a1cec0cf81a70b02597c8f65709a8ea16bab2fc2d101aa534c5e051eda3da0b44a698603001e204e243844a852707c404582930e52204c42188490dba1b7cb2f86651ea229c47028d1917d6553cb82d74d0b593b265ad8b6116aa49e4ac38bc1078618547648896acbf2124421927901aa184c983d1030b71204e149872903e25814045930710260f0c44b8a6d18c22494b2f8b5b16c22d5436887751bde1604b81874aacbf5c1438681990b0259945e091ed8c1a182c06691eca60f19947a88a711c0a34645f5857b0b4e1c340d194749a332c645ad8b6116aa393c33c8b4297d719e476d481385261ca40f8808b1026213416b82d9260e1c340d181e703b22fac007965f2d0d2fae4268d190c1a184ca3a8e790a06239c016925f020e080c2108beb2ecd346616c82d7109a197406680d306ce00b41448d19001d204e149872903e2022c40997090e1a0664b2f973197825cb600785872d0f183430580cd09a200b2b2fd4751cf259aa409c2930e525c24b4381992526213cac388130c1a184c281929c9027003c94980cd2cbe00b4a3a88129a33134468c803cacbf0334016800f09a2597c305571b96ae36ec5ae57098526022cb82c1a30e195c0e30a96d98976182a5f5d6052e6a2164525892515b62b6436887750e990a4e0f89605082a0a4c3638849109649e406a958706e20dac332820306e63d445378c991f162d6c5b08beb16a9561e06a8bc1223a0dac30994751cf2041c2818662852707c420a873b01160a4c38689f32db2034cac356d98cca1c344f98f5114e2381420a96050cba5b640d482d702d60dc41b480cd0bfa181c2fc94a30a2614fc296803d0512409e1459026ad1f080c1b4429383e21054045829301a61c344f995878bfe0b5c1b84415ac0a291c56e4293ad0e022c0f8873b2db206a416b815713e658141a0836906e20dcc07c85f9005a5b8c20a8aab16b62d845aa8ecd0eea1b445308a5b1cfa2fac6ca8c3705320a4c10683bd1ea2225c4b68d00882b0dcc0d4816b13e61cec32e9587007a0a2420b84152d1d5b8e2bd94750b4d5a3eb478adeadc339e435f568f9f16292c63088772d1e185435f8ad4adb327ccb02865d04a2095c0ce96ab15b95b460e09814ad57291c1b4884d05b25a960e082892d2700f4242c485001d5a1e045870cad031aec20c86bcab0f153c26684892b0d291e1e18f8d112d17fe4f985ff035107c652381f10d1e1b6c8de8fc9007959ee192953e948f291c56e565b824e596a523c1f10db61c840458a470e1a069c2c08ba92ccb51d4b2fce791db5596e0828058948f291c0f856479cf22ea2523c6db0e421c8c0458a470b023f245cd8769091a16e42e088472aba521a8dec7eb237939e631d8e78ac6f0f0c1b653d9a7b206a27e4c4db0fd21d9a0f8cfc90e422c740f88b630cf25a0298fc3d7263d44e61c89138ac0722543ec8ff89f9307c433287210e46022c33c8fc92c061c840f88f498cf23d227e4cadd1f92524ab16c7e512455856168857b001203545e0807529a61904b06c1a72bed580ea8f8f3283e32b7439081f12e1d57ae2e88aceab634474a3a41f183e2569e2bd808b124318e42d3418183020b1c0da892083e307c439095a72c1956a642385b8ab4f07c43908edaab4b135c007559f89ae00f2aa8c0d506d54f1e01593c69cdb39b4aa052c19f1e40545248c99186e4b02a69c6130a060e84779cdcb06de09fc11441f19de607c439093f129a553bebf09236a9a7160430680d32f6e440c5e080930b814fc60a694aca583596c44b93d7246e08fc5ab4ef383e22f0404585812f6e18340668ef305a24b04985d279109d4b06421870d034e067c8f6c02d21bb13440074ef383e2160430680cd0e425edc8818723011616e442188470e1a27cc2fc836907862b7457097351b735c2442c45f984ae0f020f8c5f903e133662ab96da8bf318ec31f802d0e46022c2c085f919b20b440d3967725ee03546f6804923da184a66cc5810c7618fc01687210e4616e4881861301aa49e4427836329a517e62c0863b294618fc0168843108e1c340ce81a713e6534c1b783d701aa180c00792c1089507c6390976701161c8c390863b0c7e00b40f885810bf20e8416881a7109e0c1c36e86df2e9a)) (q (ReplayFast.packedGroup 6 0x105632e8ae1082a2fac3df85050a221604305866520123d425f5c02b0732095412792e506d22ebc42682d701a65a92457c57b0b4d229641088a517d607c437f8771115d2fae3328b5b16c62d546c08a711c0a3462457cadf17d615ec45785a6914b20840f888a50f7e14142889572914b229456e4d8d9c0a393a67cc9250e9522960f888210dfe1dc4452857b0b4e22bc56f4c818a9230ca457c6150c7221cc5318e052ae1229656896f303e2093c12a84e910421dc41a08c8115a20e64013802b2c0a2294b0285810c1612ec88188af0786225c536892527fa3fe2457d5a906d1229630a866310e6298452d8c99186e216444b950906160f0c91044e983e21bcc37f8821114a1ca43b88341115e13a43328cf92e6a21645248c371ea22d94640cd8d159113a64578c810af613a467ccb5b16c22d54ac28ecc89d313a456f4c81915e5d9c43a95850b0213a6457956d0c2a182c25d973510b2292c49284e92c0a4ff456c48af94c232649f08adc914b0d0439d88af2c0a22943df85050a225b9c7c78cad0cca55ca452c255049e096c45248af96c62d9455797d51e9e2162452c65d15c21054b028add06da0da406982d72d5520860f887010ee21e6439187210f5e1eb43dd881d1042033445294a3190222bc1688b8f1dd25952457d4a3019a22bc09583d71e9251d48c7803c9903528c066908b0c2a0404214830b216a292c630887315bd22be2108425028e0cf2452c8a5115e57dc9558077067d22be332877115ba3e3c42c8bd514962d9458593651591229606688a505a25b2484548a5914a0f0c4574c75a8ea34ea457cae125822b72452c0cd21160334083836b109a4b1c30945418dbe1b7442487210a822f5c348800f01aa18263098551a20656f22a0c8430d1a489a1afc08b0e1a0d7c0cf81f105a24a4c6f4435f81161c341af872303e227cc2a081a905ae154430488cf0bf20334ab583708c1306a44f9860907c20f6c1ac8bd7057255ec3f68529106918260b582d706e2033406985f90c1200f43488e068c131fbc15782888aa30b5c045855106d20dbc41488a5019a213c01686090a25150639189f303e2095c0ce92e5115e2f5c2a048afab4a58aa2a0c9f30d1a1502300c69127e917fe1b585fd244d0d7e0f8808b0e1a22bc40a85ff05a2069c0cf860106be55ac16883710bfa37aa1afc2d106be4a4c42788a329a518061688ef30c0237a22ffc8cf119a1c8c4f985ff035251d416b8f0f06de0da43008cf88bff1c8c4f988cd04ae06749e385ff25ca15ec45288ab07c20f8c007884f007a0d8c26b8612915f022c386872303e231d40d3819f115e0e841cb85091cda32041f083e3057200f4709c7ed1069320664081f09c0f1fb445d4c8185a20dc42fe8a5d90aa489a457c2d11de603342fe8601005a213c2848c8107c20f6c4578a5c99030da445d87ef045131d639181f113e631d464081a928ea0b5c2a881071e1e00b41ed850906e257ec2fe80d3296a22ea2a8c2d706de0da406683e107b62f5c01682b90fda154441a4c818e4627cc0f8825104ae06749e392e50bfe0f841f1800f007a1fb426b88350a563f122ffc9f30bfe17f42a04c758e4627cc33e8e7904a2095c2a083e107c631d401e454186d2211c91341f1811607c42a086db0e1a48bc3578c810526381c5da910b074e00b426a98009c0f1b6c12b96ef1c0e442a640c6db0e462054415c9f30ed11abeb7588868b6f172c596454195c22b742db81f110561ca42a094812af115062a081f10c7a1abc93c482b8a821bdc36f86dd109616dc0f8882b2af22ed41d2908711de32040078ce101aa102488e4c81ac0a291c425955124f120ae31e888726c22374640882a8a832b740f8808b0e1a16dc709819903462ed44439579111a0e9c0168541001e1abe33c8bc08a83161cb4384d10d5e1502709c1f101161c3491785b72c0a197439d89f3213606740b58bb5110e55e444688dd074e3e3c160802d10b215645248513186e133470996d0a1371c3491789f30cba06a412b888d210e4b9431e88ef001e27cc0d4825725ca161c242909b2b830f64302c3d7007916de0f8872125165a1456e81f125161c842db948126c116de2db81f12516348c39087230c0a32063328bd59f1e5232302c6df0dba1812415cbc124f118160079481178116de2db81f125162d8c39096828b6f2b74391808b03e21c3491789f32516348c390801d2cb6002416b819d02d62ed4443888d1052205441583a7005a144c26696d107860d64ba486650c0a2f542db83390b4e570464057499a763b6ab68c2d706e20a24aad565b8e4607c4045870d245e4a2c39081a904ae2234a40c6431db54b9616c92e4a45f4d840d38bb4a13706a412889f30bfe034cb6842938b0e5d120f8c2930db607c484d922f290257b4b5c5481a45e5eb426e86050bf61354a40509b85261b6c0f8909b0b0e1624bf784db0c124a4c1128eb10ed257b43fd509b811607c4149909b0db65d14b2d97ef2e92135426d8225033a1da45d4802d0ff657b492f565b85b20354ac38bc10c265bbcaf684d509b600b4b2d803cae93022c007974589ba112c3b38f958a725eb2149c29315c13d3e5ac8b5f0f8e1b44b338a4b14a231844928e05179a37bc7668f4f0e9a3f9438a8ec981e213b49fc4d8d96b22d7c3e386d12cce363463089251bde) (q (ReplayFast.packedGroup 6 0x2d4c59f8fe91009107656e8c810de610743948de8a02f2234843863d11dd1076379871103e20d1c640841d18ce1c043db83b5216a421c80b88dd21fd405eb0295b314de326442c9601061639b220ed605083a22341b983ad159656cc7398a751c672434527cadb152e5474566441d8c8e2ed431e864322fe069c843870d11de212442586dd0dbe59dc180800f06161074025825d045e00ec27097f10c251bce38881f11902435c37949db8e523b6a379d6051f162b2c5248c37149d07c6388834703e21e843798c670f6a1c040668649074e421c4ed82d1255631ec87484092bfa23bc71983ec9c9f2a9c6c28b029c6700e433f8e4293b70d1c0f88c67074e192406687110f421dc46408e4f0e52421cb028e3316b62c645aa86d1202e276c5a18549100a28c45178925186e1d3444b82032c6d405e477858118d538ce719973513b6426c2bd8eda9c6738cc42c4e4f868e07c463383a70c92033438887a11c9e2b72767ca2314e1393e7c48f8b1c67292461b9605195a13a433283c31d9e1832388c34719021eac0f887111c661b6c38681a7033e2ed4a14910b09aa45fa719cadd068e1eac0f887111a461c843918c8115962b643ec8e4f2e7d1c461a385bb0f5607c4bf645bb8f5618f4388458d94c2298c6ca8e05202e36ea1a3c34715c113ce31a8633122d12062c086790b75105630980fb230d0d1e56e918f082a120464092210e520d1c36d8acb09e621641858f7716ea4fd45368c6115be2a5c568831b20be2b3433c85811c6649d42c68d658e0235922c6c6db0e1a16340d3819f09b650a29fac8591eee0c2c8308c8116ea178444b88951cea2b441e783d125ee14542c687010f46461c6008e6d80ee0c222c6c6db05261c34bd69275034e1354a9f44f3868e2b7c8308a49186e29445e68e051496318444b8895152e2b6c1e78fe52262163443a8873100a4bd41c284f31f79163656d86db0ee21e2c149870d034e067ca14800f09aa00fc01680df12363f7447d86d30e250d1e2f0960515be2b2c73688591eee2dd49fa8a6d18c25bc443a887315b22b44368858d068d4fd67a884e9079e0f4456c8adb2de22b4496392f696eb15ec5ba52f78b8e41d2963d2f50a4a28cc6ca8d689cdb58145258a51149231844928e05186e3d442748ad915b65bc43688ecd25ea39b2910d18f190237a2804d6f115bd37a65678de92011463e20a8481231e1ca4ae34bcb995e31849b88bcb181938ce97997450c2a38ca8c7cc81216d435e39490b7959e172c568857b21372b3c2e885cb15a2169c31c8ad49043173c53c448195c22b74640882109021e6436d870d034e10540cf87210e46426a85ac57b216d426ea1484d5005a160485b909b153e172c54e509ba852137426a909b06163ddc18d800f159a0b54a9f509ba852135426e8acb213642d285bc07d2e1142d62c0942909aa00b426e90b714de226433291072cca183284dc02d1ce63004567800f05aa01c418183252013175c53d482190422b7270bc57b124126764ce8a6f069a225c1018e169043105424087990e4632044104fcb87020b141a64f4f8bae29e27a4c5d714f93ace0db90d690433e2c5248c3715961b6c4108a4f912e2a5c0b48ab090431f14527448189022b8209ac13512e9120641084150e421c8c64084809cdb0e0c1c28343209e3ef2240cadd09022164727cde91eed37ae31c935a9bd32b3c2e59520890317845288a49179a30dc5658a9715b21f643688d69246e2b3c44a954d09020f444fec92d13fa174433a4c818dfe022a410c4150e4617844108b6315ee59745b28b59155e2b2416283810d360c548658859149631846578a3f1bb64dc47fb85931da213ec86848218bc220845b08b57155a2b1cae483150d36320442c4821904222945aa8aab158a2bcc0b49037070248dc2c0867914da18344c480b92ce532065288a49179a30dca7748a59f16292461b8acb15622b6491b8169152d208630a8adf1f96292c63088772c122b2a20ac1f10e0210543d191871042033416883a12d920dbc3ae95e8904307c420a91870f4a1e8c41086f3114a1ca456e87711f16292461b8c811bd22b8261dd4a3187537a684e86650b022ea2640c6150c8a39e47c58a4b18c221ccb0b48a595ba033445294a32cca30eeaf4875d09ba0dbc972941296e32ea4307884d0eba0dba452c7712e6a21645258c61114a2d945858b8b159122963b8973516e221645248c3711d2033464087550eba136c2b1909d0cca442442c80cd17522134668836f078603fc61d86c1114a1f3c8e14c81afd2183a5b8c8591496318430a8e79114a2d9458581d11591229642c8a4b18c221cc58d8b5d168a1f3c6404415882a20840f887010dfe1bcc45287291bd22dc456e4de99bd21efc01485050a224b4445792f69bd30e5c168802b004e093c5f592e52dae0f641eb857b03866064b494b7185a21dc46f487bf0a0a144456f8ae12c0a55cc3328f51195a29b47598b709bd30b4401594e3073e093c1858369078634665708c3990b230e427448a5882a20840f887010dfe1bcc39d88a50f7e141428888af2fca5edcb3548a59d3a0b44015802729c60e7c12795f706524b941b4836f0102034c1f6803b0ac622942bd85fd0b4d229647494f71e6513a6b028896882b20840f886ff0de613a4452872908292fae1cc824f06d1) (ReplayFast.packedGroup 6 0x1e5436481591496282c6cd856f05ba000c56f5479836e1f9499452db87865c7c16883a106d23aa41b5821d03562d9c183504594aa24345258a0b208948d627d86ea8e33173c54840038abe4c5c5688a4b203e292461b8a51179a4d0c34d86650bc248d444b8c890f8a41d49158ff700060c6c56640038cca292c5288bcd14aa243400187189fef157c4728ff70f3e18a27fbc02d02965b82495c21d00591c6633292db1599000e50590f30d923184247931107f60fe45d2891706f6270c7fb902f133e24ac01f800309061c640e486ed0ee216045659647043a416c5cd800ea62f1e7426a863b0a25479e52a890d149631841c7931710ed407e6308a0b0f1e479c9dd456f8d92199439e87ff203e2b1c595856f03061f1496d8b08a03f51e45248c370bc21a6c91a88970f8a199496d8f8f203d487e3648a4b14163f848798a51179a31840c692f70dde2e9448b891b08a6270c7fb902f243e23ea80fca49186e29445e6934314963264364901f159a08fc55852358d92292461b8a51179a4d0c4499234a8f3292461b8a51179a4d0c5258a0b18c232643648665091e2ae4b60831523d21bbc4dc87c5112608fc96d8afaa7bb2ed45d453258c7a236498d530f89aa144a97bc393261d4b6e472855f25ee1aec3cf8e78a46b045c389852520e9366e2268d9b011515365d2854d0c6204dc35350fd84964d8a80fc679203d413e988923482b3056456c5045a5d627aa80fc8e50abe318480f877124361aea7fbc005036a120c38c4fe188b21e3c3754f47903a2f8e0459052869314848ec415982b207c439c879506922a5a512c89514da24946308a6f141a4f749718f471aa22fb427b824101e2147c7f091d8929b1f6442c8d0d149629445248bcd186e35a491b85250796045c01a892712ba27140dd8b9d02c6267a452ca25109a240a1a4cfc3091e229418d83491a462b321a4c3490fb222544838a6f039628347fb434986361f647e1848f0bc2253450b8a6d1ad248dc8228a09177a2fa41a4494d8bc2282c6308adf1e8e43cc6a38d5109ee1a742cb84c781e243421a4c525069209ac5f1904f086a120c26389b513850d262928117006a249c4d389c507a62e74241894d086a0d243a950459abe072c7fbd2e315bd28965058c61264922963ec82dd0bc221646868cad149629445248bcd186e35a491b81170a4a24940da81b70fb234044938a2512da27146fc8b9d114a267a512c1170a4a24940db8035124e269c4e283d3173a28944cf48a5914a008c1069044973b149421b8482944b0b341a4900b086a2f8a452c9b512da22923cac1f115ad1df60a6953282b307c47e187ff02b221bc3be8b4915822a9c8db818d062a1dc442c808b1496282c65786ef25b613e4592845303062c0c46d879504623fdc5da8aef073a223a3cac3150f2a2894514891f00ca43f45ce82ea8307063418a88591496282c3778453236e13e45288bcd12ce09c452a890d149230dc657856f0fc6060c1e694d283070c544918a250f2a007ca3c82c90305534e9758795144a28a4491891f24560e241fc456f831a0c5442c8a4b14161bbc2298a51179a259c138831510b229445e691310e261c545248c37149632b444b8525022e3404805856f243d4b6e32191df111a016c96d54b58232520607a814e8efb0564691877ca82700d482c89a707a51df63ec815903e25d84332877d0af6190c65193f5903a250e04585a68efb40545288bcd1abe292461b923704de1f64bb08d690a4a292c4928caf14163e3c7e185e115ae1df454a8ab51572340489883c91aa625b44da856f133e22964a18003098e1d2c3a9877f21e91df613781170a4a1fdc3be8a9f124600d46a9891712ba019492481ba8efb1fdc137852502d246dc0c6877c82b307c40ac83f1114a2d3c5ab8aad2c7a2b1c18a8859195a34345288a49036e2f3461b93f51ad122960f888a515b14ff631c927e937321645248c3714a22f346568713112e340421689b908b50a8e48f891b1302245415181d70baa00529fad2370a4a045c0b489a4a03f178497b87c5203d4bde472855f0cf218a4960ce790d75407e42c8a49186e29445e68cad0e26225c292811725ed2f563f1901e948f157caaa48a5914a3e2c525892518c23e247e187d9195a291c3328ad71aa21dec48183730e9a2134b47477d9a021bbc3be896d136a10b487a84c717c5240e4928c611a8e5c0c5f6415983e2178480a8a49186e29445e68a4b124a318450592c11f862b5c5ea8e7315b22b7cad7934325c6224c3bd8d5f1ad2351c6a8842d09ee09040ac8bed0e9a1494481820c8b1b1f1c2c65221890e003a8c7cd5f16a5435e18d831d14ed42d63ec8aeea0bf2bec80bc5cb15f13fa603a91de8e2316dc58e441d91ee25640dd41f183e22b821a3cfe921ad07c61a38c810e2207c420e86db0f420a4c386905f16b61f3c85a8af31556405c5cf918f206d405e5798b5b0f422c1c80b8df907923fa453a97cd1589417e6408347083a1e8436d870d0e220a4c0f8905f216b06640d19429176a135488588872b7623bc26a802d01f22ed4007858918d5417e6408347083a1e8436d870d0e2207c482f90b5231f0eb486bc1a7176a442a85acb9f0f421b6c4f9876d09aa56ec3218762a0bf1e8480b83732e863fa612b87a10db6067c8bf84d5285137a62bd90d28de7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3cad38b3d10262afc81b831515da21645258a4914aa31846578c37121a3b643508cad178e333444c87e516020f345c28b8b0716351449889cb0c5e1e4c0c482971fea0bbc4fd93868d4307c41518aa510262afc18a8859149230dc0ac80032b4e40dc576808b0e72206433286a129c61f1444b83c3238a1fa6a3a91088d4307c41518aa510262afc18a885914aa24345248c371496318400195a7206e2bb459e8b4f16024c545c58d4507961a84317932f0fd1204e15181f10006569c0458b751e491e5610d95de8a9b1b8426e881285470564001857b0546190c3cd8942854707c439c8159000620643ff87950a9a1e7c40e881f1dca51d44a581f10e72406481b94750ee21b248228c3b054640545e88d9aa08b2acc8db8a989877033461d5019a8ea3e362bd8bd580fa16aa4a5c6c501fa45ca2a6c1f10ffe1ce40ac800310321e5404595a705461534551894b206e2a647c68bc7912a1f1480c494b96ea175453b454d83e21ffc39c8159000620643ca808b2b4e252c7c590370ffe206415183f1091e292c5248caf186e225444c87c507862f1c80c964d1566572418a8a51179a51e45258a0b12ce318480f90f30a9a3b6404a891f17aa246a80cc819208a414a5e3cabd15d6063418a94a32a4241141618bc723bd252e04582a316ea5cecada8a49186e22641e1921f15aa153698b95a485470a8c5568aa31536175453b8b75202a3e3cbb08a95149632643f187e5047e318480f83cd268e3b644ba42a3891e252c80a8f8f2ec2292c5288a4914a61f8c3f28a0b18c2259c61b8a050a9a2bfc55a8b09031a3b648f4894905452f564c08915002a40622a6c899079a2e1449189d515be32bc6308a0b203e43cc5d2854d071e2af443b818d01de0bba4a5cb7512964c8c5ce8afe9297292c5248a0b18c230dc666889907864b6ca9f901f21e6252c57f938915c5252e4a589b9ab4a2baa3cac1f10e720564001879510331e7426a855b08d61904289479582b2000c332857b0f2a1e7ca3a8c7516ce16aa3cac08b03e21ce40ac80030cca1e5440c89b9155a2a8c5ea866f0cda15ec5258a511492318480f8bcd186e4d0c5c28035134e55cc54c9145174a3c7c118802caae730dc1f8834129c61f141e9889697ab2a6c5ea85d5202a2dd453b4bd5949629445248c61203e2f3461b934726861fa240cc08b000620645378c99137321645ea8f8a9033022c0f8873902b2000c332879513724c8c42c830b062a2b3440c93e317ab2dd47bb48198116528ca7187c5102a206444b83c3084126e604586c903e21ce40ac80030cca1e542f08a4b14a2282c6308bcd28f226e41f8959d17aa224c3898adf21e6407c2928117006a269c1e9938920e92f565258a0b18c2225cab990372b922acc57590f31db219bc5ea5573912e1f145288bcd28f2292c3328b752ae651d41188adf1912318480f8ad50cde2e145d291452b4b175453e559d8cca528ca7187c5112e0f0ca908de31761538ea5186652ae2411488482b5043a416cb175045a94651d4a7191c5056a56724dcca51179a51e45258a0b18c2022c0f8873902b2000c332879513722c2457f90f3203e19b43378b85174a3b6455a8b75173b175453f49b9811607c439c8159000619943ca89b9173a0f245654b9d8636326444b90450f8a2e7481b95c9047e2aca5cec66516ea55cc30a8b9caae734ec9798fe923be5d44ae54b9d94a22f34a3c8a4b2b6a318480f8c710fd22baa4dcc31b14a22f34a3c86c91496282c6308a4903e21ce40ac80030cca1e542c5848f262a0f0c44981170e26149449389c5173a3644161952107422b7c879901f13721fa4615818d15794c560ac80030cca225c3e2957325e64c54ba39108aae71854a3a821d0ed2212ca7183732f4555c61d082d120a6538ea3a821d29c61daa3cac57b0c72311c93f94ad2f924bcc40e881511ca03d408c808b029e49cc2d4818380de003a001c00303e205643ca818316464c94af2556ba93e1e6c446547fa06e2bb20c1d32528fe4c940c155518a321c4a0c1c18315a1538e301836e8307538c9918a49186e060aa69c79b09aa156c323851283072264364879b10de1cf43ff818329a553de26a855b0a2553be8bf888c8f2b07c456b8a970f2a2b4298bca4b1492282c630901f186e43cc8a28ccd1f7a22623cac7952dd1450e31a9142904f171c57f479583e2056439c8827063619e42af93170f2a2b32413c679104d487e60082d129ee2e3a7fbc7eb055e0f5c3588424904f07c40ac87390abe4c5c00194ef243e2bec4138ff6a43f21642af9317195a1f147fb8b09149230dc44c83c3199a157c98b848f243e3d5c55a953f87420b44a90c36b29ef0da4066892aa9df2b441f886c910b2292c505855f262e1cf43ff94ef21e653dc82254ef90b2157c98b87ff07e229445e694790d92292c5248c370e7a333444c94ef29ef4b6c0c18ac6a9df318480f904e80070564a778002a8ff51fc54f54efa9de2b42a71c5c729c5534e2e394d3157953be99296e8a9c7348c57f54d387860f2457582d126c2533c5da53178f3a022c98b400380062a5a9a3c791268d000e0019778944f1b8451347e98cda19bc5c28ba50c620e3c43b40038cca07c40ac87390abe000c9918acd11ca1e5431d86ba8f2b157c4728ff70d861fa43f5856f828a00f2001c1f10e72) (ReplayFast.packedGroup 6 0x1604651888711161a3c73883a322fe054c5ee974f016d5a9600b83290b02191c5da917f03420c0442582d505a649d424284870aca12c2a11d42325094a9e2c0863d0cf218349538deb1c2e127c240cd0f09014a9e2c086790c7a1834bdb83bb254e5954b5285810cf24cbc31e860d2f6e153426a917f29de1ea45c98b67019651bc1835655acaa2c9ab5ac94d1d554a9e2c086790c7a1834bdb92a72d4a2b6ab55c1a100595a96b0284bb15b24ad45118a71112e56cc1e18ea126c203345f052a78652160433c932f0c7a1834bdb84d522fe4a9c5b39638ad27280c3f44d978af6035416c8d96ad1f511ca3a5649ac922b82b01c57b257e01ec5ba960328e954d6a8f953508c249d2b43cb410baa2a32a9ad51f257e54d4ad047418e822c8ab35c53f1009599629f86bc89531af42548e16aa1706f4a85565b986e4272b2ac5cf15195936112817cac93000c0f8964eac6f03f407f8302a65f211c74d9274a54f06842c0854d24ea4cbc95380090dc65dc482d97af2d6958be5938499165538fe71f8886ac13010c0345603a88e022aa97d02f2a5e23d2afdc2d7303157cebb8800e8007000c57055ab84464b92ad2c2d706dd41560959054aa1b09fc1b553f5858a3642358c2af0fd61ac26bfc60b1afe183a9f8c21506d14e263218d392636221c6548e3f01f2551c8ef5331a662292a7dfcee50fd63e1a61dd4a307ae109223dca0b195e3efc4cf43bd864606840fb4003877a11ec9c48643000630ecaf988aea64b363c16c884e80070ef49c486430af6000c39781f10c1644146f450b792d643d261dc57b0c864fd4943447b877a000c397879b0116543423d8b19216e4c9457993f1187629bc4c795ab158a0b14ad28b2918c622348ef837300b62dcc17455ab8f36022ca77928510524c3aad2c6792b5530ee9928c3aa7e3190c9f853258f36022cac39325261e20a444353258f36561ca5050b780061cbc23d83bd216e2ca458c85c5264a2d0a61dcaf3217230eaac3cbb50bf617f4a8c556ba93e223aa8cc3a5043a5bd4425836eaa1b11ec1de86650f36000c39785812a1a4bcc306860b09aa136c881931b102a5d44ad7803d001e032c028956b005954363978b190cca42dc9f8cb290c7a56aa23dc3bd08f6000a869c37506220fda23dc79b01161cbc23d50b78f36022c2bd86431a76182c44692f3110e477c26a881516ce5d441d29592944b2bac1628abc88f7160499290d31db50ef60f885e108f64fc45128b4d077a2d82075c0eb054128969f8847b00061cbc0f890b72c5a592c0f8962d1c361784a868a6f1b2a524c3ec8a251ad1543644a87d9292542de8a997130b02580c5368edb1ff219e485b53f195ba4e240f880030e5e4fc4589962d2c914fc69c4857b00061cbca8c960927e229bc5368a0d18c21744ad28b450d92366cafd950d2b0d56960f8962ca7e35694b04847b2a324e2431c93f0ac5b18e4bdb91051c2d4fc62eb867914f64fc47ab5609aa325bfc9c481f100061cbc2bd8639115e022c88291751dc957ee5068d9b12415466001872f159d4e2656e80030e5e4552960c2b706462394600842097031fdc5c089489b2f01bca8c4d4fa782440c2e0447b88f62b72680c79f1b2d27f6336866f228a4e2448b962d112d0a8e151861288f719940f880030e5e1784960847b1a022c4c5a489fd10b217442eb8b3d1a9e2a224feca5114922f3461b8d5f1ad248dc1378525022e27f2680c47b258207c47e1866500061cbc0e385e12bf62d5c58d963d1a0221642e885d7168a2a446a7c63927e237acb9a4d01949629445248925179a30dc6af8d69246e09bc2928d0108fe045c49389b512b6353c0b081baabf711ec96081f12bf651d4457808b0a1e1f02afdc57b03e23f0c33280030e5e00ac01395fb011649748bb8d9b220a1dc40068bbd14c621cc30a96572d8957ee2bd872f213555ce0a19592924315ec4909572a8130e7c0d082d1060142de3ec890288f707c433280030e5e502440e881f1db61aec31d847b216d4b06a048ee50f3e207c40e866503e2000c39792c10af651d463a860b01ee44148ef52c18cca4b0476d55e9a8ea31d430584d516ce477aaefc949122d56be3718fc92b5d53e600686e129f1572e00795af807a1fac9394c4d91ca3132ad4c8e527d23132ad2c0032b3b1cbcb87558795d6376c55e557396ea3ccaab5c2170ed2210c2e1553f956e172c55c54e3832a086c12e54098116000c39790b6a7d3051435b94872bcd4e1e197814d08514d1e37084dd14054cbe007927500da4dca98bcae518e22be298ac4d525594b6e082802ca43f0f0c1b851c585b2561c9f4803ca2131b8426e8fc9237a0772879c0cd0c25413e1689409005941160d997351a19365e1cf82b31b2d3df6112800e9b2f08740d0825c9877348c5834bd1938a120a1decb550fb2289444a8d9707792f1e2c080d505b2561c636837113f71a3c4e5c2230079252e37182d71ef9250e16c95869027298411f86a18796413a001c00315b90d46972800e85474ab4ae94165a1e62e049a3415986a205941a7400383e21ce40ac800310320a8c55286a10ee21e6c3cf8ee5169e51d480c8abf062a21645258c6117164dc45808c3b15d91a8615181f10e72056400188190d42190c99294ef2ad651fa350c08b03e20a8c55280030b16056439e87390ffe)) (q (ReplayFast.packedGroup 6 0x5ad459250838baa173c590448194fe2a2c18896b4810f021c04584192c9207c400187330b021204add84d5261e602430884a310865fe2240c1f100061cccb24808708321204812c8ef110d2dc62c0860d0b7a014492a4481811616042a692a70cf25f2c30694810d7a128c240494da76615942978766810f59243238b71188207c40018735176a0ac4a718733011616042a68643093e106432480870c7a253434585fd0bf61a3c2b297ad1096003c02c803d0b6a5f5c0f684b0929b59243238b71188207c40018735176a0ac4a718733011616042a6863d0c92106424f800f2d0e321c812894d094e07b42e096c52fae0244b7c502590b238bc7cdd0ef1579321e10e92e496e3000cb2486430c7a23bc4ce973f0f9e1064b008a492be230dc73a499d8c8e527c4444827976a21fc1588420883b09f40b981c488332b740f880030e6a1cccb24841d0832267464386c9104e0cbc00b8ad516e2171c568905308d6366c3de8a0905620964605902503ed321eb24841d0116209c56a8b7120a644025b8c643220126760f880030e66592420e899d073a31041d88f9b0c8e135404585130946153cbd68843109218449e085be933b07c400187350e66592420e8827065e005c4ce8b710f4e2e4c0a380b7016a01e407b8c6d0b021594308860d0776481a5b8c99d111a59224ced6490c86592420e882721fd25362c08a4b14a2282c5e68cbf190e11f49d985650a5a184cae996c48833000c0f887350e66592420e841916a61b2441390a1164e15ec321947d0b56169c03c846b08c260346cd800f14120b5c61b9237011600b41e18bea88330cbc4a6839d18823e6c32384d50116144c2a797ad1092221cba784191da925364138b41065e005c4a6888d1726051c05b80792e2525363219712904f23740a69168883b2b740019673133a07c439a81c70e66123c24f841d1f86253400b964921061dc412d8e71005a143c5b896e3104d420e001967311de26740f88735038e1ccc247849f083a3f0c4a680172c925c2458187732106221ab84c1c7002e5814247894d01162dc46ec8a49186e37e444386472106527c3b98aee96e32b043b98b71210622bab39c1f100061ccc4ce8735038e123c24f841d1f862534b0280172c925c243b98b03158237645258a511492282c5e68c37190e37e42ac949f15dd267600181f10e6a1cccb24849f083a3f0c4ce88ef11121dc40e3848f129a005c44590838c862dc4413d083104e2bea841d35f1bb12dc68418ab8933b2dc43b881f100061ccc39a81c7091e127c20e8fc32e122536b028b0515862d4c188894c883b267456e42698f9e1b245628af307920b146fc8a6f14da36544bb8989197232fc21b9673069a011c0b0826908395d0ea4f906b8c8e221a822c8892c9133f65378a71141a3654702904496e3592431e888c933b2674ba1800316e223bc67e88872c91300e12b825303ed2dc64ce974303e2000c399899d16e233f424f964901164a9ca4f93e114a22f3465f847d180526765b88cfd093e59240f880030e662c1456186c9062221645258a491932282c4c48c371b36267447788871726040c8ef973e933b26744408b931766052457886bf0cca5f9a4cecb0506e64a9ca4f8af1133a0f2416297e7069e2124332906a96e333f4b24800316e223bc4454b7199fa127cb24800316e22234ba1c7712e1307c400187330e6a005c24f935f27c15ade03c9172a6bf1f3c5258a51141638145e69045900a14fc643c6c90f9e366c9af4b718bc22c14561831110b2292c5248caf131230dc88880df111a2dc457883c906ea0b146fc97e719120d3c64386650172311c5934b71804e033433c8b7099fb127cb2481f100061ccc39a8643176a18f4b5b8cfd074a094c822830b10b2292461b97432e11411600b81f7208a5d0e3e7973f96825c4e2e38b2699fb000cb24863d11de33f2b84ce752dd72bac2e38ae6adb31ea44d482a528821db429a87fa933b0f241ba82c513395ade00196490c7a23bc5da864904ae3b8a24fc49f15b9469e59485b38b922d0a24fd64903e2000c3998735093e0eb48d396d92d6e223473883230b663384180830905aa325c16980812ca6414a2d9c1ed0b655b661d696d7002e5b644468e71002e0c8c9ad85b31e4e0c0464b927527660eec22184b08b6716040d08197005a142c28785050962184430584870b66015c00756d986460eb45da81a105620ef418082d3038a0a0c13e842110fe09728d3d649093e07c400187350e665b64b5b83230b02469c1d6830106120b4cb7551a78b025adc19181972dd634444239275265e121c34791a6add70eb444687a717261ea450f80712dcf48e4ba74a1f819a287c82756b786460eb43218bb50c920684b5b56d986460eb400b96d9111a2e4c74cc0771d315b66a1183ad176a21fc0d082b1077a5f5ca7181c4adaf23746bd56c1adb24ad2b52c32900ee052476a52a78ab24c3a24fd64903e2000c39987350b024a9c4779423093e190c82985ab11160e8cc06449fac92000c477849f284658142c096a519461994a658cacad4b508cb028647176a45fc444824f2c02292461b84e92b660f0c7505115ac0a2c145468b53063a25364a68cac893f592400188ef284616040f887330e6a0ca400b96c10c8e2ed432496a50342113424f83bb25564454b6256c1a846) (q (ReplayFast.packedGroup 6 0x2e1ca3a8ba922fa2f6c5c886932b95228e45188ac97b71b8426e8bda97ab303455844ad895a1cbc00187e7215e233476d48b19092035471292e4895b000c25685ff919e1f9c85744ad8b66000c25685ff115b2ed46b745ff80061f9c85780030b661ce42ff88ad202a292c63084ad011653dc016885529f226243f388cd1162003cad786e30d261da4913820307862b7caf19631290a5b2c1a648b18b12032c45849cb8c2a272a456c6150b6640545258c610bfe22b24e5d01514963184456d63115bd17fe2d984ad0e72022c00185ff1182534c5da956a8bff16cc25680030fce17fc83180cd10aa22b45ea869117c6000c4568bd50d261a443f388ab13961da44258370915b56bc1f18eb08c03272c66d45ff80061f9c73c8f0f115a17fc3008be397ae22da2ffc003115a1f9c70e802909aa4c54aaf876b1092212c5f185fe9c3b000c456802d019a38749138bd507c656ba70ec8ab0bf654844258f3897ab000c9138bd709b64a4c30948ad8fce210c4238fc90ece2f5c2819520895b000c3f38b87095a23044518601116a22dc34988ad0bf635ba456d6630079228e01387e7108651041268d70895b000c39c8bd5170e1f9c82d81ad07724f1c45184ad0c0222d445b86932d4600f2256c7e70056210c42288ad1f921da4bcc84dd095a41ec01e48a380061ce45ea93c7170e0ee43f3905b035a00ac8fd8217114651749799695244d228e3f38843108a228c7e492f30c1a5d4401e4bd58fce19f4466855f116a20d44218f12970f000c3f3821d0ed21dac26d8bd71086387491345b38b6615ec5c38ee50c8a2f525c3c5b301162e1c3978920970f16cc00187e70e7220648b48b87119e42ba8b4d01900592e1e00185b30e72022c40c87e72ae22e1c82991a7116a18049534b8790862e1c8b451a780061f9c82d808b234e48b491392a78d26481e2fd97ab0079469e2bd8003115654445bd800ea2d3210c42387690496524288ac81d215d43be4238302a15f1a346fb50a187be41ee34988ba944f161c51348b18d1a18322d9c5b315a112b642288b1095a1832831c08b0fce557c016884309aa4c3cb538829116d417698b8b1a83db07b405b4fb7811a003a7cbcaff18e22baa751c06d001d16ce2d996e897c722aca12861293671a34007808d0b7916ce00188cd0fce19f46fb44adaea20d941f2449f8c862f8a20cc079215d09b65e68e050fa64ca413188068007000c57042698c8615ec4458887074645fc287850503e35d3c8ef400383e2000c56b4087822e0f2c83a4003ac9207c40018733093e10640438b5b151e09a45aa877304da26cc2d984ac93673a8c5a144819f2e120a136c2690832127cb24863d22d2000c0438b5b04d22d543b987cf093e2b140f88735038e1784594848107e226cc13689071d5631dc22c8a6f14da29c41318a0d124a38143fb92b5100a0a7c28b91d919fb273c4c049b3ac92120446e866520f5120620c80872c9218f400181f104d233f47388b5b16aa1f3c2404909936648da240cb072f6e120425d8af312124ad267ec003010e2d6c1348419151e127c562964903e21ccc0458cfd16863a8c2d988af16513a8e321973699fb2d543b987cf0d9218f470b8b2919fa23744478c41073a15642898af309760b1495a8a2114462494506897720c629c45188c050ae23edc44a8897100a061c47b8c9099fb2a3c70b8b2900c61f3c583830f19fa2bcc16283752d3a37e267ec63d16aa1f3c2c086790902033430644818ee61604bdb86790976183495a80d3124a053c518966b0d7909a6043800316b61064547849f2c9207c43998481168609a43b88b930c921724256cb290af61f3c82985ab095a446467e8ea31a7534c63648d30a08b2e4c32488219766222a134c4812c92000c0458269104215ec32191df2af256ec26a974e9a6330140c586ea904310640438a8f0902469a134c4810006021c5ad849f2c9207c439a81c711de2c1c82283732e8609a2240c08700062d6c24f964903e21cd40e3848117261ea456285810cf24f746988af3160e0dd41344481ac9218f4043800316b6127c0f88735038e1ccc04592a7111a2e7c1b9949f04d22c1a043d649093e106485090ef010e420c216c57b0b56453c4574087800607c43999649093e106439a848f010e4284877960510421dc40e3869b222a481c5258a510902282c7028bcd00424eec4028cbf0a32152c216905d13a94456364848f222a595446e91731c2e4e54c06482190423e6c8b4d1731c2e453e88c9546a1df07c40018733091e592424f8419010e1dc45c980df21de453c8b492079c5e21628b4c7cf149629442408a0b1c0a2f3460293bb100a430c65f818f0a86009421689c70905453e8a7800308325a1a8a7c00303e21cccb24849f0832021c3b88b9301be43bc247869b229e120442c8dd9062e29fc33c8d3089031f3c5258a51141638145e68c052776201465f818f09e212028a7c6c9151a0c5c42c8a4b1416366c70b914ea1df2b0c53c8f9b0b9e2ae470b8b9f095a2ad49af831d10b1120628c9166810f106424f964903e2000c39a81c70e66022c0438fc321de120482990828903123c70b88210902237468e4481890221646ec831714fd20864108ab8a1df1064b2490a18c8618f4841d0a121062a0a850c5cf0b8e2a1a240ca49186e120418b85cf15f6) (ReplayFast.packedGroup 6 0xdcb4e873b0952320400185a92ae32154ab856a790e61dc4386819f2cd15a7625487291db64144039966b2d2a1fe401b84a9000632042d486410c8a15ec39488552d3a213c304ce190c115a7636e92ed09c250e2b4ad051000650ee29c943aacd7000c42a84a92cd6414400187f30fe25a4e6409692882b4bcc9e38414ad271b6c2c0854d0b7a213c01e81210122003c309816f0eaa1c32b43c24b173559ce2bd88550a9a16f49c585ad1e3e49d401e808f00a601fab35c4a9190201cc39d95e91db5105626e92f3082a53e2af4c57b2bd2597e0d1904aa0a3414456f509b89763d32828c0732136000cb2490508def212c37b8300ac931224ade5051a0a23b6a9afc6db26bd588e93997bd001d426e00185811bee534c4785051800601cc2548c81213623c445d88b527ba210c30a96231bc2298464c9050a137426c2bd94d300053d363688f4cac471914a3a91872096092c3b454d390aa534c74b4a0389b6280ab10d187277d426e00184a9190215ec7e4909aac0742bc913c855244e22e2ae5c47d2b7955ee1ba90caa0a32164b00830b2c065cd2254c4a920a1489e14385811c4a2fcca1d803c89532b7c00184a9244e01ccabd95ff10aa000c03987350e662344ae5885906163f0cb2488bd0f8a1fe413d82852b7a11f4253871303ee285c0bf8a0b18c25884642962315da0dec58056498006234442c830b0006160471295bd0b7a592465b84a7094609e4a7b81f72e6a068473c55cb9f86292c622cc61188a378425d86152f6d55ee00184a911a2489cabd87f31142572cb24c5810b7a00f40479600ab971f145288bcd2b7a11f465e8ad6aaf7000c42a80030952234491388bd00e61ccc39a80030b0256e42a68e250b7a56f465b803d094e128c13c94f70c2a55ec42c960106165cd44d9819703ed55ee5258c61254b4a94b4c54f78c1a1af49e081491a1d4a964398877278a1e141bd8b04895312a4952961699fb33f414f52a580e653dc3dc808b1f8612a491387330e6a000c42a957b0f8a1604aff93b5254a288453088730c2a470cabb96c120f54a966ca8713254a420aa7bd2270952000ca7b87f31142572aaf8c5810c1a04842de55cba1061604ad8d5230b7956761918197061155ee478800327de22f2254c07309521ee40458e1700e612a49138733000653dc3fc88a1006e5a84ab8c57b0c8a19046bac5bd2b7a4f042438d74a9ef01cc478800329ee0f7c98354f780e623c49138003007a0f7498344a980e61ccca7b8639188e55ac08c84a8aad718e4b5054f7a44e01cc3998735000653dc478555f8562107aa7bc57b10aa16f4adc95bd0a9a129ca698e970fe600f40488121001e184c63a86e30eaa5e549c554d387ba389401e54818aa600e4abd8d7f01ea1af2622cc61124a21d4622874b0f8e2bc497d8b04a54b005c6c4522780e61ccc00191998b023f2642a94048b7723049c445418fde0f7445d407380e62b721afc85507ca3a5a039c073000616ec2a0868d06bd1abe78f87ba8a831eac2a0435f800601cc2dd86af00063c4c40e835e8d5f1f9c3cc92a511461aba52ec3e3001e250e2c489428d5f2f2401e454191821aba1afc54106bd24863d787bb019a31d2451c6db1f9116ee001868d00e61c84640800312421eac2dd88c111465b3c6b78d7120c62ed4323825304ae158438688351086212436e87ef244e00f427091989243000c4908a5ca8bb046401e54258a06184a5f1c7e70f324efa490c0031e2601cc3908003119a3b6c00188cd00e61c8470d807319024f7430a87211242000c46788cd2fd62f8a9eecd3b23be048cac953bf8db657b49afc76924a61c32994cbb50f664a2298bc50f0b4d4c3e26d9692914723043f3879b114622d2983c8551d2d01ce56e800300e6233c78952a7878622ea903c315148901ce00180731e271a34789407380061a340394e1d8bfa56c2039c003102a38740398581179247ee42a8e9707c2501401e51a7a78e597a039c003103a022c4668073115e3b6a8bec58122d3215488ad3070c1541eebce8b5680e7000c4668edb103a022c40a800311823874039864128ea191430a873900062f2442a907b2a3e0684a1a95f6a0f75cd442c8a4b18c22b6456f8d47277d3c4e2c08f12a0c700e401d87ed07ca22ea707c00b001a1124707505dab3e138270ece1d20a3000c7a3d5bd0b021a3442a939f0b793c4e42a92272dee389634681271bbd38760018e251e8e000c70e8e25919a5de270ec0730006230430a8e1d1c4a292c630840b119a2d1440e808b2a3e4142712c81d011621645ba94ca9c3b000c460881d011623340398be31496318470e88af2c2e102ca4295770b661dec5608b3f24162c9270eccaf18c218542058b4f16122bd45638b45146e2ab439785d120b92f8eace90149397052c36048ad865e109a2ffc3e11296003a256ca4b18c212b42d9d6cb10e912b65258c6115662e2c571407380061f9c88a84ad00e516a62bd860d2b2616ba256c5ff000501ce00187e7215e01cc00188cd2e1d01ce00188c10b6622b41dc84ad01161cbc4e586910d2656bc0d68be317b600f440c857b001e387401680730b51387610b91fa97c71a4c348920728e9272e2568819115a15ec04580030fce272c979860d2ea2564c8ef49cb800623042d988ad0e5e272a5c3c04b0b5922b6256857b0006)))) (q (q (ReplayFast.packedGroup 6 0x5b8657096cd15be126456b4f3b8dbe3cea601c2d31e5e213c0bb8c029f533ea402a56d5ac0a1f1c5ac41dfad26077ab67c05510a255fab62c7252afd5b062e68a908ebf01543af96b58e4a58d29c9c2d32725414619680770292555a700c6db0e1a0a4c0cf92931c02003a3afcadf20a21d7c56b505180aa214c828940f8e6255fa828c58100aa214cb4987370b7a380c99793270912121c9cf884f11962184b5386e320a2503ab53d74d14815a86b4584992c5e2c5c6a08b409f531cc4b1a475fad260b0656d849915c1077e39b858100aa214c2dc848709124cbc2de95971e7a213c9938fa903825d343af876503be0f9c14482c12d3b09441298306ad2b00a401584d50c7659ac6bf410d821a21cab49c0550e5658d6429957f8b0255fc2de56218b02335aaf8cb492e4648daaf4cb2b163617145a255cb8016024aacfc8530b0232acabfc5b922064c9aa8ec531264d534e58a87d91639522659287d9165952061288257084950de2bd8643194541ae3da906aa6bf32ac993c60b286e184a8ccc1a304b93d1e48688409d2f4bccbcb860c9a632fa4517405580aa2b724edc7b7033a1c322a8cbb510fe12a60d3870c80ab160402a435f9b0a2ad202ac07300aa154400184a906be3d1c39d44ad95e22a646c28ae2895301cc1af873b000612a402a8d310aa10d7e00184a900e60154256835f19021544a9b8e2513b535d629a84e09a3b0034b92959e96e32cfc09c8a8a8aa301cc254805506be000cb6788551d2e2dc4306860b213634742a84b718006215474b96cf0c8e19245b8873b213635d25b8cdf711062ed4b6781a316e1389632185a8895b230c31e84ad2a6e466442285891af622e492a8e252749466631e88c319450d7e2c0835e9c4b14d4307435f80e601541af8733000638947a3c60d0c1614d468ec8551a393896039805506be1ccc25480031a63191c324943b1ae934762de93c1005216e424384e096e32ed442a8df71d2e389443f8d3086bf01cc02a84a900060d7c30688550b7a38949e08b711ce222321afc4a900060d7c43f8f4686bf12a4001835f118a34721afc4a90c92191c03980550e66000c1af803b1aeb21546ba435f80060d7c01e8e2590aa389474b435f800600e41af44d78072002c26b80d70c2501562c084a900e6015439a87a10db63204386834713e61db426a91992617442c306825701f200b28ccc4a900e6015439a80030db61e8477f8c810e1a0d1c4f987690fe61cec5da8257033a421c4508fa880ab12a4001805519021e8439495e92cbe2ed450a8eda80ab12a40018055118618f435f84ad0fe21fcca2e860f0eaa2852256c63d1186475c65140558b02000c25684a92332328c306860b11421d7c3aa884f111a0154af892549f5316f47d49235812200f2607cc0f0185466625486432ef13ea62a6800e9c672b5456889b38b9229ea256c4a9000612b44628fa8895b160425644f789ee48d23acc6c9157d12b600184a900e61ccc3ac8003095201cc3998e33149632bc50584ad2e6a578c4d98aca9c6721643ac97349a635a8c1f24759a8462154adc854d0b7a3a5c79e93cb001e0b540288e930c1a184c3ac8bb511060684b5149b390aa56e42a685bd1d2e38949e583c300762b5456b8ad115622b34808905706ea29ec86589b300be49cc3b88d308c132c141ba8ac2895b15ec321860d2d424bcc30580c709aa2e4cba844a995be12a403986090e7612b40018e330b0221548cc5051a64e1382719ce3320a201cc30484ad00062b2c98588d1244d4c2e80a8a4b18c25bc42d94e338b02000c42a800300e612a482884ad0c121cec7199199a33216f49978e1f261538ce6408acb1c6621248eb88d12d963e3c80a8a4b18c22f2c5608ecd158538ce56588552332534c74b96cb202a0f0c7198a548c13000c42a8608a2d3572c6dd46098b02000c03984ad22d254dc9af884f095241443948608a6bf12b42548729000645a493c943b290145a60018855000622d445e91690b023894001516989521ca4828800311a24d7ca448cb722d221341f2827f252606640be516989521ca4828800326be52244278609a2d218fc3045489895212b4424927929034bb470f85c2a6bf000c82888d1213700e4b1a4f1991a249f2256c00310aa000c25687f320a212a436d807321361ceca409692895b4144254909b1e3212b456f4f198db6320401b935f0e02461c3d2863f018e59ac979860f109a16243ae957f001d12b6001905109521b6c039909b0e7652046408f19108a211ca8e87710e02461c3d2863f0c1a564c07a80f929125b84183885911a212b2a8ec6db0e1a1d9c3b484d509ba092cb118e790c193c66001905109521b6c039909b0e76520464088b5117a23441e193bf2c4232dc3b887010c7e4bcca8e9695109a162478c860f0eba5b52b4ad2f3109e183402a9802aa3b40545258a5518c224342d98af115322acc571838b2a3952063f884db140639e4a404eff8fe23bfab35ce79282a182a84dc00320a212a4640965f0e5239e4979909b091a56f284dc5812f91414682880732cd65a54b4e873b09523204001858110aa16f470f9279109e5a9c525909b2c2d5a9e2c0932f1f15426e2c08c61124a5a9c30a91c320f6182c3ba909aad4f1604b538e9b001d387e0288e1f0c26140c3065051a0a201ccb3596950ff2) (ReplayFast.packedGroup 6 0x1d645659605159a5bc49ef4759965a2b2457b8a932cce4f0a20ad181082a0c9c198902910a601549b44415a3021604429815900aa1d6494d96730b7a16e420a88ed1e5255fc99384b9265e12246738e40882b2b7c02a815910a64604b398415118e1d64196830b244510562c084152d9d488e5688acb15c22b3456a862b2d8a43c6638922321e11d7e3af93268eb3214cabf858110a6056402a88630b7a16e424484870eb223b4993875f0db6213c029800f02de05d4385870909421dc43d28755117a0f0c91481fb15be2ac456585b33026299a3afce1f1c82138493c96608eb3160442985b9090e056402a88632302231cb67875915ea2cac5a28b09158e2d94ae4971f0ebd5b3e2c085bd0db61e64427870900a605bc0074759a3021d6419a90288eb3578cb4a8ad12d9e2bac3ac8a86ad9f18ac2e496c514f95a56b4a8b2cad974aa40d2820103fa0aac0e256c594fe2a2c3ec96bcad2b2c2c5648b6515ee2d1cb678a92acc3141438352a9833e4aa2896c6db0f321c1c384967f225958be19a886cabe329ec3a3c3c90e8d573e36d87990e0e1c24b3f81a7033e50a28c9c6d1232557160cf8bf4a8935e14929876c8eb35b2c57f8abd0eb22d1a9b1c32d140d3ca69da88491a661594297909b117927f636e87068b2b042408e815485830cd4503415980aa16540ac8c5d279e160442985b908fa2d3c57a8055182a2c245b28b5d2e4a5d7c65f41598b2a015462e8595279e27f442985810b7216f49b182c116962c8c580837b16a25c4cb9196bd27be37e430a86350c661dc479487750f1a29b497997c92d2a247c4c497d1007a18344b9825f017205629e7c58110a64d2e2de934b0b714d8eae7934b91924e7a160c59513fa59cc46482c09fa7238c7e9474786f60b143a351f390a2232443149fd93fa1652877c05510c527f646f96728eb30f243a3459580aa1d64428936915be2b5c56a86c913fa16548778ad1253601542c093b1276a12e456d934b159d16564fe90ef15a247cc2ca8a8915da2c0459e96cf157d1656568830b0b2a2bac5a08a25157a2a1c3c293c2a3e727f487783352cc116561858ab12bc618ac2ca8ae323e629f22cad5e30d925b2c6ed8adb14c21e144bb8a5f0b2a34fa877c0550eb23ea6428886893fb1d6402a8e348eb31d648c08adf2022436cae78cdd2dc20cd4af18adb1f5212644fe4cdd86160cb466e8ad0a1b72d1459e977b168d404619383312ba12616b178b228eb32b543ac8ade8ebf404419a8a908eb316048c0875f0eb2436c4c2862b21de2ac24c2c9851659436e2c08853065a1834844cd0f0b793376570862b211231c4533890d21e229ea3a3c30f00c61d1c11f49fd965a2c2c9e78ac8930b2b9c5918afb15720b141e4860d0172337486d8989130a1e3c3c88a6d14ce27f485c518180aa3a7a3afc75f23020cc419995c515a9460647096c48ebf23843af5059809603dc04047598eb22b525eac33510d11d66565885300aa21a4185967311c218542f09181206e4164877833515921d645ea518190a6015443485810b724f1cb3988e128921854195929b2afe4cbc2438d252302208c40d85090cc60414b64924b02fe4d8c0b8876915be102c5308a5b141a30dc56c92e32be15b3e16291f2a79f47cc54950ef8616178482c90ef15ea2b8cb18838b14c2263c2e48a7d066a578c9e782e6a1df41641859037066a3ea43648bd515c1416657390ef066a5b3a607caf90b9a29fa5eace7317aa2a445849011158d2f5673995e32c625b2c5308a5b131e25dc61b89990ae248dc7698897069a0d3c5588bd50fca057c82c8c0ead9f2cac5968a8315f62ae4b18922322515ad6b4996b50cc55a4e2889692ad8b015443656b5820e040421456938a1220e2b39c0551b45571687790372c3943be81b8ae68ebf0154193886c83bf0eac08290ee80ab01543af81df244f22fc9138e2aab2f2afc3b98ac0a81f015c832435f86be2a52832c00b0b1235d430941df80aa5ad40ef4f058f4238022a8cd7f0aa2220c37b4d7fa10e41ac8bf41df80aa1d7c0ef940f11aa18f46bd888704b635fc1db80ff0d7d35fe6bd863d20ca31045ee850b1e0a35faa07c05510a6503c0ef90289f532c045768abf16a22c8c59e8a89079240420efcfa903bd530e58e8b2d25922d1a0efc0550ebe077c42985810b7a4c9c2dc84430a62138401486472b89333eab88e5711ae0c9c83283ad199e530c5da8cfb280b0964a239405060130763b98c1caae3234c9288bb5296d50160268080a34714fc8d14e51862629ea3afc05510a65b143af80552d2615ec4298ca729a25b8cb67939f2bc61cc4acb9405090e232c2d385ad2ae25d34558947500b61b8c56f967315965e643b8937b1ca22a5ab49c75f2d260154b7188510b025b3c39885bd1c064e7c46488cb15be598656b8ab1159659843c285b314c228346d28a96aeb70f94bacc11d28a959865788aa923862b0c582818d061a2022af8d5f116a136366c6968b2386598424c9576ae9f1b2424c8b2d163a4d2c5a3574994b621eaba3c853222b160488a5743ad9a2d7ab50c489090e13849934d8dabfe5a2cb3088732d42298c5a58b13167a36345a456e39f525b8ab9bc28303895c965ae87cf16c95c4e5a587cf16a15c2657a8b2b16ca2d145488b09158e5c7c80856f98a221f0ab71d6930ebe)) (q (ReplayFast.packedGroup 6 0x378e5ed95871bc53a2eb7788ed10a63a2c8fa858110a6339c16c82d70db641dc00e8863001e320426e844b05265f348c38101019a041430985b5015d3a2eb7788ed10a63a2c8fa57d190a647d2be6c6db30125f3430856ef85461b6c3d0949f2dde223298ac42907b2493a7e7cfcf10ed1f863f0888485474c5415157cd819a461a151d29305455f2e1998a06a62b1e8c98a57c38c16184c0668662a5e30694ac74b7196062dc497850eb96022a945a790eb16914e865a58b3d169e4e8458957bd986e13a244ed60511393bb61688ef306de00ac01390fd1dd95d1606a884911625d14309533386564ccabd9d761190f5dbc01e4a1f8746287c643800e943f2ed49b087a7143d5d1626a83a097bf1f0cb7c8bdeadbf161c26e98092e8a5e14b6f93b0af5f1eb46d357a38052009c3df57a18db60b440cf964caf3b009c0d38bf6af2f1eb42368e5cae230a7463b522f865a390a151c6db0f461354bc297ad30125b7c26582a2a09f1c9c19590bc9c870b441d092ab0606069c03b802c9aff0b446bf83a320d65e54721887f0c8e19245da922f1e124aac2c480d525ca218463d82152e221c3a721c3a326c2319c3da87b7019a413c63d86b3043e0fb409580391c855e5636d87a1245e5e26386808b0e115bbe5da821d2dea5bbc301836caf0f5d8491697670079506e88e822886a3506c383870f04ae092c4ed86dd06a15df638f8b88aef71a4c1f188b89363201c4d883fca0d722fc843906b293d1e5e48f8917145223d43cb82c9184142468488da4aeeb0a54403499d933a221abb7c3e32ecd5d86bb082d901aa47f2bb3c0d31d62297601b86932ec629725eac73117a95d8e26e81dcaec31fcc11185ff0dc213743b7562b8d2248b426d87f117e24a4cb158613278e5be41b2876aaebf4f1cb7c532991a64ca4943572f913222541e187c512954c1637093049efb00dc069860d0c26140c78793c70cc60dbc08291c51efa138400682289efb13747be4985930a2cb2b7dd78716015b8e0d292a904ef08040fe827703892e2636d8b88adc30c040d3967a999f3484a108cceadab0cac77856cf850a22daae1c38b17164c446a2913f09f6570a742c3311d09032e0658108ac5f1cb4b1753a787ba4e9a8f5c33323d55b1646387ef116d348e3e38d22ad430c3c53d4e8b866a3a2ab39c7c71649598636d87992bd9589e005800d05b558962858564a3af14bc8eb55d78562068c6ba55c988da00b2ae1c917123623d44a9805f05d20bb41868192ab3f1e240c78c04a8a72154a29529fa2824a7aac8c0172f413bfe0688efe81bb002406e55578d360382442c8851d813cb61d58f2caa331ea4a8c54fd8dc253f2a73c32929cd53562b694d4aa9f1ffcb6a517b9d0e45ea9d5c85527553f9eaa18fe6a96f23649288e63296d341e46e8d06aa9b527caeb4a1f943e00b28e2c0d5238954d642197749dff3bfcbde548f90de5cba711c3e31c450376a4780dc82d322440b452278c7a489a413ce87104d549e1eb96269de70b4477954d782425892a30ca072aad221644294d6a8a300aca3050e990aa5142796c0271e591ace16890e880630b7401841b98daa06e2358c6b30d61545e4609062890b4a4c2424e9180563a42a88c5a5301953f642496faa9ef1b44aa654e78af2549aa1cc68d28714dee162937aa65f213499744198c8a10627dfc0271f7d51f62bc95348bff1fcc2ff4f198d123c621dec2b1077915362c3854c83031b540c0545b858a5dbaa0bd51125e54f3e16995909c9b2344726517b84b645ea9e1c57f28f94da6421954ea5f31444a2d4c4f90a6313a7b0c8d11ec13d9e3718f66a55f19e49e74541919e15024edc6df13b50d262758348a5230b4ca73528d8076505a8ecc4eb23b1495e2d292ae9f2304649464f29887a495a743c25b252135d619792f899471e847c841b98fa606e438a48a38fa6485c38a47658fa22e1220ac799114507be020820e82b301540ac8ca3082a35d442981ef0ebe55fc2c088530b7a21a4993929b27660eec25c41ef80aa0564651841510a655fc2c088531aea50842de85b910d2218c99384872766135474383bb0972029c19b8d0f03de07a43068bb5110621fca71825d001e1d940298e929d0f214c36d87a119823a4c029816f05b535d646a863d1e511d7e36d87a1068e1c2220acca3082a056402a967311ae23546ba88530b023a7c2de85b92afe0cd4196848709121d7c74352299f86267a844c8530b7935d66ba85810c1a16044299088a44714143de4d7582b2191c42985810b7a16e4b50957e9a471dcc9644ca382b201544698ca3263618f46ba4ca382b2348cab888d3194618f46bd88871cb232a407f80f90d82155c7214ca382b2234c02a9223194635d672492269947348c46988871946222c65487b1108a161c07c88650c1e390c19a8d75007614a4a7e52278c8e19245da8ca91112094c8c0522382b2348cab888d300aa214c2c08e4910ca328c19b86470c922ed41598ca9230320e477c85609e53328c42288628eb30ba49fa898a882b489c0acc05502b2214c2c0841518ba218c43488df0eb20cac79486db2b3e4cbc4274f2995be570c56d47598b02214c20a85bd02b2015443188df10d231749e785b90eb21b6cacf884f00a60b6c0b7870b0e1212743d28e7929ed1d661858759066a545a3accadf2bc6) (q (ReplayFast.packedGroup 6 0x6404181590d1e1a2c33288530b0240a456d8ad1159639cc56b84991c1a2b7c23e85c5159e16fc5138093286634d40048e931482363c43094228acf2b84a1f85510032020c0ac868b0cca214c7ab8a711c0a159c56d88b10e4a218c476875f2c3e39cc56c8a2708fa2272513c4b7096a141c2b248b1810650fc0ac86651eae29c470287cf159e2b548198acd053a2a5a2b3d743116258a419b8f170f9e35622a8cae1287e020c0ac866510a61544814832d10d22b6c7ab8a6f1b2a283456b856715b21dcc94c45678b023cf42c08ad7197e1b24513455181061544a1f885326c640a22a8cae1287e020c0ac86650aa21cdc9bc8f5714de2b3c5068ad128fe115c81b974a8aa3020ca1f81590cca3d5c5678a711c0a00742b383e70d1e214c2c08e6919f60cb44768e9f19023cec782855115b61974b028ad50a922014405877105162234a7783b50766144c0a98d1d016e5d3405a4e69810650fc5678e692c5150fe7c28ffd1c65469e5758b2115fe2a1c55e8375048d163e2c782e89ffb1cc49b54eed8e4e0cacb714d9b93663ff2513c47d0b7e02340078d9b144d356681b8ae524222a62458d03715c507ce2c091a72e8d05ee57f8b41168a2cfca158abc8107020c47688b102f657fc86d89851b1a3bb456f8d5910a616042dc85bd0912121c0f993d39a1e464630993d30c1907ce56b885319f607ca776c8b1010605ec6c688ed1d17214cbec417b9162020c476885310c61c94b45817b0cca18667a897c714e105ee429886319021c942c085b90b7a445488193c70c26033406a8d0f005a49e467d8511109e0b5c5db40839162214c2c08083264a05ea0f0c1e115a105ee458808310a616040bd8cb10cca1a3c04985bf08fa18626bfd6051ea229bc691cd951979186630c8f5114de3654b028fc30e2532c62c085bd17be343c04986130c1a00e49e94bd9896a11049d1489d996235a20bdcad11162020c2c0817b15ae078444e8ae110a616046918d7f05a20e8c5ec83011dda06ac2fe825926c135feb0281ed15ad348eb028ad7065a07b244ec8530b72121c007889d03e62f661d18f2e913b0cb40f9c1f315922c2c5af8aaf16b20d66aa7951483e758140f6cab115b22b3456d9515152d07867e18bd915b105ee45880831f86214c2c083351d3e1cc4745960502f60b441d18f2f2c72563c007807703422ed4a1f93610cca1dc47a88a711c0a348a0bdc8b101063f0c19a8e9f0e623a2cb028853235e19742c081e1109605ec2248441088a16e433295610ace3d445388e0503e635fc0f641f3976a17f4441821506dd07b64468513293d05ee4258e8b2c0a19742c086e502e205ec0f686650d161a3c7a8803d14e2381444e81f3176a17f4441887f2d4644720f9cfc30c223af40668153016e07cca058359111a35fe3b88d238de62f6656b8ad515b6348c567489d8cca3f0c25d83551afd0d76acb8ac286ab2b5c56c877315b507b62c085b90b7a4454246808f110600ec1f6836883c3581419a8e9f0e62214c8d78fc30b02213c16b800f113a199434795611ea229b453889251c0a07b43b88e7110fe35fc3798085232212ec3a680b70c22080c0f981e106c60a220f6c33506ba19245da85fd010a054c5ec82a503da0d52745cfc316a22d1c5af8b1d1a462d626bfd6051ea229b453889251c0a1d2c379489d8b020b5c00785b90b7a4454221848b011e00f43238bb52a9a21fc30982a506c65aba041c08315a10d460d1870e8107020c458888110a61b742c086df001e03541a8868b0d1e00f4425808d26d2016478b872520ee02b444e92d11c824ecc25c489d976a220c10a92e4910326cc56a43518b0216e42de8e1f0a62184a041cad101061604429884f05b20b5c1618d7f11623a2c3329561110219245da85fd18ce2f641a883c304f20d540bf8ae1113a29bc4c78ab1159a29ec9e68d9886a322c40418d7f0b02214c42782d705b23a2c332868b1102192463386470aca003c843872508c60d42440c58110a6213c16c82d7001e22043b88ae125332b645668adb2e222a5a843cad51efb1714567488191020d761ae888d09a2527a745c8530b02003c2dc85bd17be10ec221808f200a182c30986470c92553475e8153210e2184a3040839afe020a440c707111a119ca4f40838e4e1604429884f05b20b5c7788863001e0cd40418bdf0d1e055404985bf08761c1c633888110fe4a625efc5810b7216f422189fb9a1e184a458c8530b0222c41688f3d19ce213c9828a1f001e2f1c06a974518da1a3c01e91ff04464b941d0839f09aa2f7c3b548b19d1622c4be9898491633a2c4fd886f21b618ac7be86e10dc6003c570948311623c3c5e0548381aa31b4332868f2cb600f41b995aa9efb3a2c4fd886f10a63df4a41800f0b024e3a7bec2d91ef9520e74589fb10de436cb6f87712ebe4bcc6accae10cca35627bec581178e03546368f7d0d1e520c01e4f7d81aa31b42c08bc11efa3c3cbaf92a10079596e6e3909cab0f096c1e05483844657b4972825b17bd35666ac965b14b527ee56f9587208a212ca4180d52dde31b41b789fb1161561eac39044afb31cc443157d3afa64116822899cafa7561c42586e10dc6003c06a96ef25ca22c41b582230d1e0fb2b77c883293e1354968558790a616044278de38b020b5c16c800f09ba378c5c9887f22e9) (ReplayFast.packedGroup 6 0x14cc0548858b024c14427848d0dc64f4a178c1770106214c4428e8d05e21c7c89648858b02214c36d884f010605dc6cf8d87064e3cf416a8885190238048c3870107560c2408296e6910b020c0bb88531b3e361c1b3c32710d10a8e26e96df2ebe325c0eec029004e1f0a0bbc1770d1e1a2c33281dd05462214041933706ce209e4c290db2bfe2b7c3158ae10cc7370c439436790a6160478b938f2f961c94752886305b2035401e84132a1905de0ee82a30106214c2c08bdf0b7216f419991eb011e12242438e1f007a197400783d7043e0b5c1b488530b02219c427841702ee5b420eec083104e221415181dd0cca1864470907d0d1e16044298663264a024c3458adf178e0704ab083d7055e2ed41448367249e30ec2888e4a86cf214c2c08cb106ce184488185be9963160442993250fea213a5dac3d70f8a0a045da83732dfa0db25e3c2d7007a213c1eb82af043e05dc14483690f8a0dcc5dad61b1ab22252331c083110a0a8c0ee86650c3223844298cb48c331864b4544059ba635a20eec083176a221415181dd15be350456841dd91c241f4ba388530b021c7c43281dd080a0f641eb9693007a198c68b90f2976b2214ba393c70546209c04188530b0236349c785670bfa1b7400780d51286184c1eb85030452528c97245fd8b02214c9c7884f05a206a43848c81176d159e28887be8547020c15193370106221415185670bfa1a3c33288530b0239a40078ea52ac21b8426e97cb04465e143b7898521b61dc43e28adf2f222b822b3c8530b0216e42de8489090e39a42c0800f2e9a2f1c1eb91c48547221404185810546159cabb85fd10a61816734800e8bfb1a3c3458605178d159e42985811cae39a45da879d2212003a151c8850546020c4298581130a159c332868b0d1e39a476345678546221442985811cd23472151c8850106214c2c08ce7271e159c15182d9176a1a2c3478605110a1604429938f0ace0a8c67382d9176a1a3c3458083294600f4111800f06da13742fe97cc976b16045da9746910b209c04188530b02235ca108d2105f241f499283d907ae578465848278106214c1988827110a0e5c74e93cf1d063a346c68fd11a39221604188270662214c74188851d1a3f447788d8c9fa3214c0418e8d0d1e1a2c33283311d06209c56885811cd2367c7634e8d866223847464ec7a1b600f41eb8223178e003c37084dd17361dbc3b887c51ce618ac6e28b5f16a21b24a614e73969e2d7458d86c92591367e429808319bb0cc4778488581060cc474188272e8e221466e8d8d11c20adc39696b499bb0cc476341dd8b02214c9c793c712860774049908883bb00e401b80d3001e07741148503175d2216041882706623a0cba393c710a61604734888519ba006c68e872d1b3d34762c093b101065d1cbaf8d1d001e395e5e380d507b20f5c636803c9a3b51141494cdd8b02214c7348083104e0cc46328ce71e2e238416c974705462ed633180cd2472184a442c58110a639a4041882706623c1477885bd2a9a4ec4046800f2e8e5114baf8292904f0cc446b8e57073a4e5483e8bb5104e0ac498a42f991ae22149ca408385f2020c68e957119ba1cac7c24cdd90a64de44348ad120762b5466e961c85e3214c2c0871f0db61e64ae7884f0e120bc45034d1d85f2056434586650106214c73988d31a3a39247e892270e5a40a27e8c5811116221c72c8ca901f21844270800b001a112416d8e929ce739cc8148f058e5a4daa739d6952e122b547ab8a6d18c23f44b184d1d85f20564347868b0106234c98d8bb50bf63efc01e4bd99b3658a22fccb25167e172454542f981063e1439588530b024ca443485f905a24a6c196884f05f22f64244848700b22f7c9928adf0dca1994347803d02e234741b983a10ab612e4226912316b2359c5a84d5999e63c1268ec2d11e120334a8640598b020b444278e69001e0354ba2868f0b6a00f402c82fb2a190be619682d110a6160436d8f3b0dba2f7c007868b0d1e035401e950d07420be4bcb45f99f0a020c429872b10d24ca46ac83371a3a17e456f8ad515c2565c3328f3514da3184568862b1ce5565e429872b10d24ca42c093b10b7a16e40538489090e12e42ad84e12f8517e6994872b10a6160494c868b0d1e17e49c7800f0dba563e2319004a71f1b7c9c745f98b020b6406a808d007a016403587bb2a1a3c3c2fc92d11c823972a86d50d06dd4a662de85b9011a121c93c938f001d34767c2885301061cac4348d59066e4ca42c08d1d1cd25534332868b0d1e55dc0078ae125322b7aabbc6e109ba55843f59200aa9b16049d885bd0a9a3edaa41cd9b168d51fe41c882f04f60ae2a22c4452c4107ce36f86dd03e6003aa1fd43f1b361734543543f9b362c42a11c5c515a94f4e007808d0b7d4a665e382d901aa00f41e1827f06de22641b98a6d18c25f1443b4ea5801e024c75251239e0a296c819cc371e693c1643b887520f61decabb4d4195ae2b545678f751a8139ce4c694451b1f363c5804e6985ae448a6cfc1af04ed363e4398d45131a1dec55f4d5981061cb49b58e3297bf16042dc85bd17be12249e94d1d90a65df4673846317612a066cd8ad493f7172454048b18b0216e42de910313f5159e42985810db65df43cc967f237a367cab086128aa31eec383408395c250fc2b38ad50aa2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dee5aa8b4d0ef62d827e8c38b2195388ea5183689c1f2d6c5a58b531586560c5544d97a2c628da68bd32709c2464401493c08d2704dc1fc45b385a257dc1cf824b06dd078670788bf15be16cc70788c7117e1a4c428857b0d1a5344151847d1ffe388c5ef8fc92532121c7678bd51b2e00f4aff800f03c20f8410f82d7260e0da43e283731bda138430586151a2e21f2711c5b30d1a383c45f88c705463ffca6888c90d2621442bd88b1222a440c7678d970c2a3f449c781f324f2003c42784691c460b0c871930700b61f148088b0515fe2be4a1e8b02a0232ac41c593cd1f9d3ffe428857b2ec239a47fec69100793f46aff8fd1160a2bfc57c8b030a921f1c0864fd195b62b545678ab115b215241c58ebc8d2315ec34841e1ac220782787ca0d19091a4634887f109b64c3c30986e12ba53b1e2e98ace9d7b1f1c73d45b39c1e231c45f869310a21a3402a85b31d9e21a419a8ab115be329cb1a80a121c611bc7878acc8b671a3402a8e0f118e22fc464869310a215ec65396351a1e4c9c5ef860d0c2a3ad42d98ade9d6b1b6ca0f45b3a7662144434830b0b662c1458086c90f0a34fc22685ad0972016c94d8ebc8b672144434830b1fa232342d98a611d6a283402d85ad089a3b1c9e293bb15d93b1e56d8ec70f0a2b5a7e8d3b310a221a400c833709724cbc226884f0d8e2b6c69f8ad69d8f2b5c3648ec69ea715ec63a947522413c4e005800d05b63cda787cadb15962b5cbfa8a969e1b01bc2d64ecf8af64afc03d832d2d1e0cb45ba808b10d13b1e97d8a611d6a283402d85ad089a5afa2d9d6992f361e142d94ebd9d7a2b8c9bd8ab49d7b16cc75ad5e314c2263c9708ab09c1f21447078eb5208a5e1c75e868d11693af63f88bd69d6b1a34b0146f9a20a1be43b545b38b66074455946f9a20a1be43b74e0f90a2383c01c803b0d223e8445a8bf32b153a1619594089c1f3a1470787f9215d383e7898da291670f9445981230c26383c8c84e85a15e214414397b49cdf39bc6f44693919621443498691233643ba349c8510d26232c01e83dd2f6939ce83788048d27232c34983df1f412fd65fa9005035200ac2394c5998b2290272bc6130c1603ec26b4e4bac6e054a705c3ed1c1538ae01b800f05b2382a6e3cdc71129382ea0d83709c0308743cf87689b8703546e18bc09bdb00a47864dd384320dba6e1d4251bd9367e5858fff155d3636a8691c483db5dac0f64d7b8e963b3c44b4d5991ae4e526a0d071168d029e236949e8147028c95780a6903f14ac361440591be58ba1b1c7c52669056629884ae814f028c33c8159014e214c33c85810b7a335c46f944d10c6219c88a91030e3e1cb473c861325a622c405286c30aae207c41692ed1ea6213a053c0a30cf20564053973d0b0219e466b8853271e101494c848717be0d8c00744058b02214c33c80a719ae11f488a91030c2a18fc73c8a5d15be10145704d23904e2a42690cb531a3b1b443a64d179a462982667d7a32b0d32d61b98cb19d6a2262636cb2b2d822c6a0d7c259035d2f66422929d0c192f1e5e0821f042a5cb25d5caed15ee2bc424c8af494bb1b6c10e91870ed926768d7873710c522962b38bab0e0d209e5468499151118663ba898c880b2b6c56c84051bdd17f691583f88acf1c2c12c870686c70b6467342f18502034c4a18eb1001d0a0601b80392ec507ce19a8ef0814f235431e8d7b133a527c28586ba8147160442980830d1a05648cd80a32b7a16f423e8489090e4e7c45f88c7276a0a8c01e83e12ec24c1c4a187c50502003c16b938f28620dc49d895ff06e603340a980931ffa029c2538861016e3af40f08cbd142e318456f887d114a41ea0f0d5ff21d62d2a053c869014e12e20bdc8610971028e42980830d1a05648cd80a3118e3c4c431417787b622e2051c0a301061a340ac817710a605ecb1581e082f7020c346815902ee0a8c05188530b0200f41f09761260e57fc7e181f30f8a588423e92ed0e26213c50b8d9505a23184519817b0de6240c7398b2a854700e45e483e32ece54da0f9d3a1164505de3468853117e38ac45c977b17e65882051c0830d1a0564429858120d64e3cba393c7014605dc0f982a314ba00f20f9c0830d1a05648359747278e05dc2b382290bfa49e40f98f0f25c90a8e2c08ce7245a0d8c6364177a0d61a341f097611286159c93c85fc8147020c34688530e4e4dac458408382ee0564332808301460a8c99b82f1104e020c151817711ae333c742902885e3020c1518177178d0a8e0bb808310a60bc405180830546363446b907d15010a8e0bb80a302b219940418d210c31028e0bb81590cca020c42985812842028c99b8bc7130a436c8088e832ba23cf41519305109e290400786c72eba01b423e8ae1213a29bc2e48d951c162a325e3cf17064e0cc481440a3810605dc42980a305e32384746907d1c4e2f62051c08328420bc486d80a31b3522165af878516a10a8e42582d50546003a051c0a305e2020ca10817702b21a2c429888510960a8c93a40a385e2020ca1090db0146366a5dad4011591028e041817702b21a3c345942105e200f4ae882ab2022436c4c2866510a61604442884b176a0b6c006817502de12340fb85bf0146419c3158cb1083e57b43b88bc710e532c61b98877178f296c61b909d15ae5d3c5af4bb58016) (ReplayFast.packedGroup 6 0x2d2c5768d2f169d395e34688af20d6015c32186410af641bc88485651cad448e42a93aea21300e426d93c8a0df015c643c691190d41ae02b864303c21fcc42a9065a0d622f272bc055054615ec2d684b9013e377a71dc0372ec2035a52bc029004e295c3e184dd2f492e1e39494c089af38bc558419d809a003a02bc2a30af6015c31c867d188e452c822860b0f720674720808b0072154c29886bb0d7a12dc46880f5029e02a48b9419d9c2e015e71d819d0d1a2e1c42a82a308de11ac72b857b00ae191426b97692a6e503c9e44057854611bc2bd860b0c1a41bc9cc9769090a015c1f288b52ca649542048f2e9caf54442bd86430c1a182cb548e56a0bb2f1c2dc44d783c215ec45a88bd11e2102420183dd07be3cbc01e84d7001e1b9478e4fff96ae3d345ae4e3b85462e1c237844d033a38ec7ff86151f8657fc56f8ad722ba59a27ffc2a3170e1a3475cc57b1ffd38ee5c3819d1b87544481a4cf1a76612ba5c3c8af033a1a34151857b00aa2e1c9d98603095e2f1e298844323212e1e346857b0c262e1c2bd819d0d1a07844578643279254dc7fe4485aa6e048c45e41db865e3ae20cec68d090a076cb0a8bc705a251d41cf8cf11206067401e4bc78d1a076c24282a308de5854168857b0c1618348ef80d3178e00ac1cf8903033a41725e3cb670a0a5cc415fc19f2529076e242868d05462f1c230846b1b861ee40ed94750b4a5c320edc2a308d60e8423082d103c215ec30596572b121fe427085350432066c71d836904ba4aac42183db03b60afa6e1c2a3178e11ac230868d0af6190c3058fc909c12f1e24282d120a651d41cf890319e21a341518a4d8af63f2401e490387c24fc20edc1db2f511fe65e3920e890b078456e868d0ff20a8c23788af28ea15ec2d68485033a03540378613276614c425784b10e520062242c2a30ff211bc45789032de2121243ec70d02fe2792242c7f9054611bc457890328ea1854242884728ae33c43948f8b17ae292c630887d06e60da410a803c890b15ec3468dc30ff20a8c23788af120651d430a938f001e1b742b38729149a3e2a0cec03b054611bc93c84850ace067410c82d72b01240e3218ade8ff31a34151848f03c215ec2c585e10ff22d545ad8b43169a1b2c3b9906516c21f1c4818a31100a150c88486150c1612ec5f68a21141a4d0445751098d9637bc69f8a6314462fe45f65065854615ec3218de91fff3ffc3054cf187c6034c88e47f999e20a8c346857b1f92078480186430d1a1fe442a8e3a99e3400c30a86450c82190c7e195ff0f722b7c6788a0d1932216456b8b690dda05fc89250038af61a3430582a3115e3ffe7e48e409caf53bc73887bd1c321fa25fccfb317f247623f4d4ef22fe517a20ace5911190bc61ee87f311750a8e20a82a30d1a0bc431c92f3188e15ec3f480551cae59ac06887a52242003a72bc68d0fd255ac17847e98d1a0bc415186390af62e4462397612ab51056b1682f18d1a0a8c0f082f10fce01cc8018e570fd21b6c3cc841517125e7477590952c4631d272bc57b007242bc32294750c823b9482d8561106609241298251173636b400747e9a0060bc43f481e100e60a8c3f3868d20ca1914a3a8ee51ffe10e682d857b0076136c72b800f0ed610e403a92532ea5400e17887e903c201cc15187e70d1a400c9839417221212347ff8127186144263f3857b1722136c322947528723b9429589209fff0a8c34687e7260e3ffc01e50afa5e6182c30684d5018e3b94ba850038db61e6420a90030e121da44199253055a27ca832c57b25e65c842d44fff8af6505c13c972127ba19143208ee51ffd1fa6151868d0fce1fa43488e0110862f5c45e504b834e412a7fed3071bee0f7c47846918fe2136c5f8869085e31a3417888552afd386e9b88ddb0ee218543b392f30c1a1354ba842f19c361a3415187e91c4a41941ed839905e23aa47fe506585461a343f48e251c3641943f88c86a0cb0784151868d0fd238944788e3b1176210c9878bd69c4b190c3d4981a9c371a34151976100aa1fcc01b81e1215e4c1c1ee88f10af6190c71292f32e4211c49858ca29b1f23147d549218ed6092441942a38d1a15ec15186390c16440c42a978c8547078456e868d10aa0a8cabf42a78a924dfa151c2a710aa4424321864128ea191434681e112420f6c89197771d220a8ca1a4921854e0b449c591090c82215432194750d1a07848b1807312424b14a8f88b0854f2154346957f1b1e0784884864310aa1904a3a868d0af60f6c1cc9123260e0a8c7998e030b7a594429c843b007a0a9c2d680a12c81363e42a868d2afe0784884864310aa1904a3a86150d1a458c0398e1b16d22484a498dbf1b1d24862bd8921271e419400786dd08d2159a6c7cd471b1d386e88486431c35458e42a81e111e20a8cb7b88b8a25b0acc0d08200a2470f6c03988cf056a22ec45c87ed108e15845f58838a0cb03546e190650c2614a4419824904a64b92890c6df033a1c22884c68d22f943ce633802d111a095c38450ef80f60c227e8c3111fa143ae16b803d043e2f5c1b44f3f88463cfc21350899ce245e283dd5a3149541c60689190a0df15ec305803b006e39042d4506b916a0f744785045918650da205ccaf18c2102cb098b4ea0775e0c575501187320a9c20f4e15828238527ffc5611065)) (q (ReplayFast.packedGroup 6 0x21641688b688ff30aa433e8def1d9a18541b987f8915b050445648afad923c22452cfcd00cd1f0606991908ef7160409381230f8630c2113c4db10862114501876f2212002411344f3a28213cc94f4779917a482445c41bf82e606fa348cd7502d60712346c0c306a516ee12582288b530a6c3bc880688731de414c88068553015c05182a88673417430942a995ba2b5402b910085472b349088ace83c32fdc0d1802c82b34bec57341538842109ca518c0104b603fc1df4151871a25d206bcdf51601032e56b8ab11b2e2a5a039c88b2112221a02bc2a300ae01cc33e88cd27f901ce0a8947500ae032c3f386451dca416c9a3868d0af601cc0078855012216f2039c0cb03c20a8c02b807301ae05443f394750c8a3b9401e855509b624820a8c57b01962e4406b868d00ae1f9c857803c81af1a340f082a300ae01cc06588190fce15ec01b81510c8a51d477280d7268e0aa4ad788431066380c2de849d2e0905462bd868d0c1a032cbb080372c65035e77297ba81a3109405584208197015c2dd82a303c215ec039868d019603442a088cf01ae11bc230846b02a230040ac860b0c2651d415a8d15115e517452c842481a31a3421c868d0196400ca3a86410546035c23085a52e1a015c2bd80d12ed21fbc3f68613264e517405784a12871034634680cb200651d432082a301ae11842d2970d03c2015c03980d10aaa426c45e8847224a5a7441940d18d1a032c80194750c820a8c06b84610b4a5c340f0805700e615ec8c88153006e582c0688119001e22f49aa82d3033654d4a62830682a715ec2308d1723221694a3a864502a6386401e80af224a0aa4255883281af032c5ba88a481971a340f082a300ae01cc2dd857b01ae11bc23580cb0a82233c0ac860b28ea0ad468a803d2c1647220acc8cf2ed239042aa8d15105e0ad43e0415180ae233c1ed91c8819722940ac80d70c8a18540a8951105461184237868d03c2015c03985bb0af60ce400b85a900721554065951d096d16a62bd91911a2e032c08c80ae82a3035c34680570af616a4bb487ef0fda05422d4c2a301ae11ac34681590ef60a8c2bd91fa82b31a341518eb901af1a340f0805700e6035c3488159119e16a43f6803d07be47222d4c057119e0a8c85085a928ea0ad468a803c915f41c401e415982b22296346843882b322bca3a864503c2015c039857b02b21eec890856710373c34a214159854622bc30a869101ae1a340f0805700e616ec2bd81590fda0ce400b84b91036215445988b882b30a8c45786150d22035c34681e100ae01cc2dd857b02b20ce44eb930702461f0e5e3861282b30a8c02b857b007a056478693c88d23035c34681e10546015c039857b0d2219043e180d307c61dec309929d11722f1c40d84ae8f871a3415180d714991dee06983e3253a22f2348c57b0c161834069803d02b315540ac40d783c2015c34682a30af600ec01b8541115e191434880d70016387c8c89593019610e6151885517bd032e0a980ca81af1a4445786410c8a00dc01d868d03c2015c039857b2792138422488a503c20a8c02b8073115e00dc346857b0d224f2432280d7178e18542a085bb0672275c0498c3086730ce421c469180ae1fbc1f0930688731dec5628af3169a2c1c84b8aaa88170f846654339a02a102c52540cbab220ce40584057819619f46238057009645ca02bc0570af6032c33e86390c1613540f082a32296411462392f317221a446f58e17089a10e400781191e7a1afc45088d12ea21dc456e96011496282c3aad3bb15ad10e621c803c8d23015c065867d188e0a8c8a590450af618e45c892f308721a44226803d001e046435e84ab019619f4822857b00ae18e45c8976f0546311c08c86bf11a20ee435e853f03c2452c72b81212cd6182c2d5911916d202d442c8339149629445058c611c0a386c3e28755204e538a348ce17019510e601b87f31c76003c3718a568197015c151857b16f611bc23586910d1a3bfc16a80750196321c3e18d2f08720344bb94439807a3c2c3f8843928e934be1518b7b08de11ac3488eff00ae1a3406587c303c21fcc712884320c91f0e69787c2819700242bd86431d2e032a77fc2a316f61a4423080570af6003c42a8f3c9a5f096c12c8dac819701d43218d8f29de45fc9e1815501962e4a348c68d0d22015c15181e10af634bc42a8fc90b7a02448374e259dfe5e6463a4c87aec2321a697c68d0d2215ec32190130c191a4602b868d1a5e15ec34891089a5f07841518b7b08de1a342358461089a015c2bd8e2522ba5dbc00780550dc645e40138e57224601fc7018ffd271616ac23e84a10f8a05d430a917d1a5e3e2a891c57b22ba1a348914e5796b62d345b087851cad45f60ca81fb03fa0ac419d5179ad3631d270dc6e320b61dc49dd8abf15da386c5a75163867a107a8aece250d1a015c0f0885520df00f43f990649c4b0a8c5bd868d08d6118402b857b0c8650dc3068e25018e04845c9975111423d4e2bd85bc9c4b15ec34686430c1a2dec151846b00ae389401384191ea538960168e2501ad395e5628af3169a2d84bbf93ba96f715ec72b8b7b20dd4496743945ea0df395c02b82a30af621542a69802a0d732f45a74e578d1a22bc83582a30af6395c42a8fc9246a16f272bc57b1cae543a697ca4b14a231845e687130d92) (ReplayFast.packedGroup 6 0x12ccb55422b83b2076c0a08017065e02cc036807b171e344c1d6905b001e100c243822d005a06841588d752aea1cc41dd884d20e208ac34c44038806076400b832f016601b403d8b8f20b64882201c1d90b8108b622f84b509621cbc2a796250a1222320ecc32f002e409c394873120e251f40468b8f03b20eb482d800f090e160c201932f0b7234441808843013a06840f3802d083e117c11684410961100e813873120e251f45c781d9011a416c00784870b0608ac1d6808f002e0eec01e8699055623749c343bb807614b40e284b1077a117c016422b875a23149a78e0311121a0c288865a83b30764115822d811e0234813873120e22e3c06c832f002e0eec201853d05560a0c0fb83bd032e00b4007845f09a6121c116844a8a7b00f41f78489072e0b441b7821d044a00b4007845f1e0d100e047808d065e160c00781972a163c9c1f743bb87ba00f424486951daa4eac9978583080652e4007422b83b22e3c81387310e5251f4047808d20e21cbc19780171f861ee475e9275001e42240cb844d2c1e31fc1dd84792a1600ac01e865d07b61a5476a822b27f614f4aba87c506e62e9c50b88491a9519764c296190cba14f434090a09dab1a547014ebd971e51f4813873120e21ca400b800d090e160c11684410962117c600802d03420ef4b5181c4971f0cbc03b8a01828e3b52220d60f089613fc29484e2845b160c243808f204e1cc483880171086212c2208e9b096214b401e8cb707ba0ef434c85592cf5076681387310e5251f4047808d20e21cbc197801720de422400684870b0612c429f90af005200ac2ac854f09fe036401e844b0556210c3708e9b171e57fc116866503b23b5420f837305fe07dc0d9966d20ba29846ca8a011d7a171cb488b409d7b2d6c39f8b5494032c9c75e8b2483b3212c363812f013a54ac181817f03b20dcc14487c51402282c63086ed20ba2d3a500ca01146220148e186a716812e9e5058c6120ba2e9a857c32f215e3b540a39012a15f0cbc03b809d20c9422693a800f032e542c01e84890962153c6008300a0df023c046832f002e41bc04e8147211200f4809845f001e065ca85508980764224006845f038a0ef40165089a4ea51c2837d47d204e1ca463f960f089a1cc404790710e5e0cbc00b8ed500ee419422f92752e9a065ca85803d21122614b0c906f2143171c86d506f8d0241ba844d47d182e215434a94f506020dccab496172e564172838c057000541be2ac84b11a4a1af282dc19705a60eb4aba5027811e416c813906f091200f2837d027055635d40cb808d2441416e197801700f601dc04e90692e9a416c24384b4a0d300340cb92a91a1200f424493a2a0b75d3422f8c01005a0ac482d50659802557c016505da77221da82dd045038a07fa822c03b006e0aac0ff8cb7083d409e19780171daa12dc25a81470a0e404e60095250059400e1978ed49ffb0c5c16493849a8f282c97181870fee31843658d471aa213dc1708393133e246c6da90d09f9b221c28586c49f1714bc29d86c29e17067c75c4eff8ba62d1a75cc57d0afe003a74bc3271ef1395e39294569c7701f4196946d016d389646a8889110e387e328917e9c3715e475a4e1985a20c0c955807d283937ae7ab8cf32c6134be2c580a29a2f21348394ccb908e2134341934a9957313c9cf8cd6920b0e2c14e890507ed321e70185bf0d2a1a5c029800f007a1fcc78d4c478fe21232622c6db230e1c340d3819f2852140c0164af38c861934527cae90cd22baa526d68729f1255e04f85c08cfb005c39496e2867308343a842a9a6b62a4a113c54b0322255c4ec405780ae028c56e8339055219f45268af300761fc4527822711692bce5268af296eb069c3844af3855219f442a8edd14ae00f40938caa949b0ce452684db149e0aa433e803b0fe2089c154867d0b024d7a527c4db0fe20aa433e8bf12526591c30993472ba5293619c82a9119a234446197b30cfa01542c08a4d264e137456f8acd15960dec5ba803d0fe64c1c1e18cb704f2293c6308c7125f618543b8860d24e659d2527c9ad1496293c579885896eb1604154867d011e0484b00860d14961854a5d4af386162da4a6581f9011a51ba526c85519560aa219cc339149a00e462282a8949b16045798b550552230c5b088cd16b656f423e8a4d142e36ea3fcc2031a391dee4b9820c86731fe4154867d007a0ce43bd8edc86731fe401e82a90cfa233442a848506712bce154867d15e62dd4623943b1bed311e57987f9055219f476e877b00792dd657982a916ea3116b7b8edc98631e043c1891a95e72b6419c8855055223343fc867d15e6121401e8855055219f4b24957e95e70aa43fc833901a600f4ade848915e6233402b88f9055256f423e85312f6e1854459c8b31bdd2f1e54d831f14fd2e463c591da96f741a47184af3855219f45798edd0ef65bda5bac2a90cfa0f8c069977b17b2211431d860c95e70aa44618ade94b3067c38447f9855219f43fc8a579dba0a1c6fb4a4d8eea0aa433e8c61124a37bcb818f4c9407152c490c29f130627623fcc7f915b90ce642a8581055219f419c48b394c236546dd47f98552230c46888cd0ff22b7c56d8ad90eea1b444598a1722d122ce62282a88ff32b6415488cd15b60aa446888c32b7a11f456f8dbb142e2f346308a510ff2))) (q (q (ReplayFast.packedGroup 6 0x414c2d58a6b13fe50cc88dc68f1bf542fe85f8ae0a213320470b50af8af2214c71d8ecf2a3e4afc286865ea01f41348b84c5981462b4a520ca41009231627b8d7c515bd3c36a1f8b209c232b3495c8ade9c1b0dbc1b4812323fd382e1e183691bd74b645654de39eea2b7a6e6cb090c422bea52fc03b0571286e34186ba93ff29ac6698039286527769bd969f14bd1a7688e93ad06d5124e1d0846b2a3d1056439887709de0394a3d40918122199420a96310c2a3eb47f94415882a299a048c5790122016c2d586151bd50fae5678a7b057b174c56a4091abc602444d7898f15622b348078aca81233d5c537898f01225c7c1f54091abc62ac4174838b07022b8a037c5790b7e16e40949108809b214c0378c3f26d6457446a88d7117e42bc02682bd08de11a4535809117fe0d4689194328123343c735888310fe068c89087091946003c425809106a25434705435195c2581424995b2857b01bc8ae90531cd621fc1a8404d90a601bc61f936b22ba235c45f90af0af20af482985ad1bd2543c32a8e6b00b64464004800b00920134bae8ca7109e11f4a0c86650dca54644ee42bd80de4dac4298c3f045e457445f88d511ae42bc230846b057a3064653847d0912199434e869907d204944ff8fc3180646142268b5f16a22d64aa792e693ff08bc4298c19091222fc65388d508fa1a7434c80370ff604941f4846b2832118446b857913fe016c50d8c03a93e5a5a50dcca70cca214c60c847d13b927fe2d594fd10fe1d9a34ec665045e11ac46b88bf0af240d488d868f00b6446481c869d13bb2b847ab8a6f1b2a27fc96c89dd157e383456149ff95e232fc57649dda3923d5c537898f2bc64b648b48b011c1a2c1234ecde3293e5484a8683ec857b214c0378c3f26d60af481a86431f5a0f9e0949432857b01bc9b58853187e08bc230915d11ae42bc2bc869d29a212841f380270cae2ffc9b692672e9a50cc01b82bd29ba195c446884f0dc639c21f3c22f08d61a74a68941908fa214ca018d0f08c2235c45f802d13fe4db40488053007a2774441950d07cd27fe68788bf11ae15e4007807f0b56220c43f97711ba6466a4eed4d108fa214ca0188bf11ae15e4004936d0122014c01e887f223a213c57086c70dca3e1c3e291908d3b22fc46a88d70af21994094943301261a642d5803b11060fb47088ae11eae124e53a8415921a0fce56a8ab114f62b348948aca845f452c844406fa2ba42bc3938731045e539c46a88d7117e15e442984931cd6414c5ff844d00f201bc016850f08ca022c007841507e62d7c5a38b51163a2d642a4954f0ee639cc9dd44159cd210521f9cadb2c0a2b3c56a8a1b145e30dc7a8869d07e5124e45f88d50af2214c4ff85bf0b720234047866513ba124cb028f5114e238145678adb15aa286e1aa8d6289272d7c5a38b5109262c724eec0271726127c0138b931ee21a64299951913b9124e364854916b2553c3b98805146628346ca8f4509261c4a4ffc02b117e235446b847d220645dc78690531bd2185443f8c0314363f0c4ff8b5f168e2d4458e8b590a92553c38987731b99286ebb896f5088a003a4ffcfc32c0a286c1f9c895112e0fcc57f866915f90fce56d8ad915a62b3c1aa8ad50cd2152463b83f313fd374e16b8dd2980700ac8bb905310fe440c23e88bf11ae214c57089dd2c0a45f47e18c02a2fb2b8c8e18b029807286c44a8df915e5277678995f2845f457443087310e4e235446b88bf215e15e4429801b22fa414c8448de90c2a39ac441887f1d0a300c0d0978f1096471465385bf0cca14dc7a0847d22061a643b380371f8608bc12e828b239246145af8b0b168e2d4458e8b59027215243b989dca30b58148c251c995262a245468a7d25b238328e2d17d20a639ac398908922ba2184441978f109606842bc88530036300c7428f1f0e4e235c45f90af1a6a00dc09481c529a207dc23e96d923373f0c8cd51c3a5b222728cdcae12c0a46468c28af3143639d28c2ca1b1ead45f639887272297452c5355179af1e00b28b4c30f201d446e81a8643223529ae2bc885314d545762bc88532fb2368c43391af0e4e0cac844914b14d729ac653514b8af24424891c0390252334ca685109a866024c2d5800b0caa11d2857c72d2143234c6d150898af2214c2d6950f0092002c65396430b7d41be470907ca0bb11349dd4f0d8afe3c323c3c7872641416e3b893baa04f222c3d48e629e0f06343c2904c9d7b12d425c852b0aca34cc2848849215535d64708c9c9a9728349a941c9980a201c9a2823b0392327a154cb470baa0aa263fd3b916722d1430b8b2a974f1a04a704b8f91aa1fd64448887074a398a348ccaf133e1a7c17782c911ea0e2448b465d8d3e0b1c3c986d9133d153e74394c68a7b461403d888322fe12ce23585b0888336145348e7488070fdc1fc829102690eeeaeb95c8845b00b46338da68457212c426844a83b30cbc00b869103fd000e0ec832f002e02cc0ed806d0282000c11583bb24421702115c00303b25382001c22b03b2005c19780b300f6344c0018f810e521cbc39886952c3242844c2400383b2076c0a08017065e02cc03683bb2442005c19781d903b605041dd8d13016601b45c7800304590eee0cb950b007908b600b832f03b23a8c0594003801a160c3fa85bf10aa214c34c800304ee) (ReplayFast.packedGroup 6 0x11842575329a85e53ca993c11b0d7931ce3848707034e31ca992c07d2643193c2d55315824e22f2841d0832e714c3e12c81aaa4c72134931530b8cd22c82979c84706014bc61ec836883cf079c21452ef95a6185c56a4e458256391262bc8d718ad45e61918f79180245e2973c0c70c214b56a5183d908494b465948621166d4a6e46e8c4108454a3e03e802ca497233434188baa44f174457f5221802e489a8bed17d0d7541a68318cd29fd3174457c4f098a1a041c32f4ef3890e41a2771c98714b519f6194867c83e351d40f84273912a09cc44c4c7d865e31f2742c7291989393e2a4861b021938b64288f1911924e9c6d6c03d0d0e4ea26cec8d51b4623546908acb15c22b6c3e795b314ea24346f58acd0e4e2a5cbff844115621dc47124d318d0a024a52bcd21299a1a0c52b8d0721365d6a690c7f518ce194c1d3888a97832b845668e111bd64ac4ad94a438e4a483c2378e5720ee4a6c25c86b5215616c44248e2c943f1b6c3d089fd910e1c1c2868d02928b20041fe48af8d92488242ec88b0ca63b8a3adcafd128a2a8237dc5cd15c905c6b398b268103426c45b853b117101b673585a3296101461938a0e809301443ad8048809f00ec1f6404980a205c46ce8081117e235c03682d10746217482c804f0092543442983ed1dd216f2028c06d07460b4497880190df605ec04080091b3a23544298585109e339c45780c900a2012c6338303242a4d8443086fd0cb6142425c9368915f0b441d1836f1de6009c015824f0cb64d8242ec17b010200246ce88d505a20e8c925802b004e196c3f4475b82e202042c2885302f6367445f88d711aa0b441d18dad009a0fa487e83ed06de00ec02892d48df702041d1857f00ea36b40d38e6b0b5505ee040800b0012028c2bd930f17824b447f48a1f207105c6040800905a20e8c63d804b1d22492a040cd9d11a622fc46b806d05a20e8c457936102f61bec0b8830301024164738836f2a1a372c112800f07da3ba409388530b0616f20b8cd9d0df605ec05188af26c2234c45f88d700da0b441d1832b10ba05c41838f0920b200a40138e7106de1d6c11289fc82e30b441d1825921fa06ac750836f1c1a4c140068171024600a473883ed0ede00ec26f46fb8df622bc9b087a107460b44978817b0ee2367446988bf11ae01b482c836f1b96080c1e18a4316162d7c5ac8aaf2a9e347469897fa9487581444b8a6d14e224947028d1d1c9e348237dc3a305a222bc9b08d9d0606485442e819f0df627f60078583109d05ee457936102f6319c03e92150e0a16c20bdc9fd115e4d846ce88d305a20e8c742928f02f600b43de807d044a492a0bdcd9d00da143c2858de925e600640bd8a42a51f36749b088d3251e1ef42879052a51f2e4c3d3807d2679493603e8b929d0b27f4457936107460b441b785791aff169c2d5850f16cd27f645793611b3a234c45f88d711aa01b416883a30056009c3d4824f0f6e3a1470c8ea106de4c1400c886110ba034c687857b1bd20fb442792c50076289c56b8ca708fa19946bf8ae0915f367445f88d700da0b441d1887f261e49344578e6b0cae092c10c8301060e003c42e85a32616213c774844529a122be457816d0496003c4fe8105251e0c0c36e886110ba4bbc38349fd801e020401683032496143443089fc9b3b0e8c44592e71b3a4c3e32180a2a5cf0e8c444888b0a224b9c1688009251e3b8c01686b300965142947c027020a492a6cec3a31112222c28892e705a249341278e6b005a22bc082816d249501b616883a3065a4a3c1808303014601dc0369305049600b46ce88890a22222a6cec2d107460cb41818077251e028c0369305060205b412588d7117e4c2c01b82291726003c370802d0072234c2698d9ca6170b4406c950d07da372a982c2d107464c12983c07d17fd290e16883a306020c0c52190fd00fa4c16a558ea0a5e70b441d1832b279e5e3c1818e1900ea01f43d386b301b200dc09182291d414bb67c08a26a3bb30dc4c391dca5cf0b441d188891116308c63387b701f65b240cf8ef2a5cb1c0473652e390a6232c9d393ab007a0f7c34b8fa0a5c31e1475b52d38d06295a964c3b311114ae6589877316293afe75f8b22a55f18cc3c08872a53f33343f185250e35402e41e82c7059223ec80589270fca1c5294ac8c3142a387c444512f8f421b6c8975283830e49e66da899ea04f409c3fa52678bea13bc4395255862208fa91cc7c50ed548d66ea8615123148b63108dd4a44f157c39784b69cff0adc3978e7e9b6f36dc17350279766409a7dac2c51f6948862b68d90a423193498d520f9cae281a904c64d0b5547ee32690aaa3bf009c10e9440a3b7210c3d29406975351d45d445fb8b4e17ec22548b18a6e122445851c98b5a14345ff51b3820e1982757c64b1d5d42be654807d0bed41a600b8329011e0234834800e9dbf214c67d4e3b865a38ec03d90af016602dc46b91b28eb7212c1d095f716ce0dbca86875b1dbd47160d287052387006425c519b908e211403e9282a323143418396c90b4a196a8c2c6bb0d8645f6080814ea2e3130c3ed874a87ff3a1c08386e107fd45a674381070dc21c341ffc50d087a0ffc016515d8afa11a42d78e870e19452e1919408988b15e478e8f3b109e46a40078469188a345a072c13701ca0ff2894c58110a6)) (q (ReplayFast.packedGroup 6 0x426cb6e49fb8af216140b88b0d1e8e2f5c34a8df707c6024c4fd4f478af235ac2b581710786578c8fb943f15f62c845418ab915ce449c7a386c915122c4c2e98b3ca3ef15e46b58b0d2fa1469e43191f710cd456634a87ed1bed2c364648e3282e31614429817100721a5404988bd13f714e42e041719ad615e42c085850b064ee4429848d02e23e8445e88bf118e232463f85c10126343ca9b8eb12bc62b7cb188a61131e366c8d341719ad64ee4426884910a61a5c01e96c502e222dc43188671ed207ac19b41718d0615e42c08697117e229c850915913f62c9c5908b0d164a2c7c0b887751c9d27ee56a89fb0b922a349678a8aa1434ee4a598f149e1b1fc4bdc4e4d967a2cfc3b98b409ad715e45f98f0c95872b0c6b58abe97e7232c2c288531e3238f43418e4d26722fca7dacfb50f6e319c3da8f41045e2354731888b01fe45927dac8490af2160c7a088d5279222243288e6304ae33027a0c5791e1b366c2bc8f0c9ddb16e42df81291e821a6429987669d4b160c006800b10a6121c2dc85bf02523a9271fc6df2a51320e393936b1dda0cac9d448d3818a3ba4afa836a90cb130ca4c480fa06e2a62117c22f10ca203a117d6b3045d21961178579241108be11788d32626203e4078ad0845f203c56890a10e562194117480fa1421caca2e96b3101d22a64448e591fb5203e40788a9296e320c2c588d31c91320e45488d31dbd22a6566886511522b5c8508c831c7e1cb454b8ab115c23fcc9458fb51595320e71f8c830ada2b4a641cc8315a14a1e9858b1e990715ac6318c832413428443288d310a63b7c43388a90cca329c6fd80a10b5616b432a91769907234c850872b10ca4c4c117406f8b7216fc0378129286616b2454c86515ae203c850872d0e562b3c4548c83159522a69459287115138fe4699389014534e669c864d1c7e4822a2fcad128bb29ec2e68acea50f234c9438d3899072b345588a9719062b821f9c3f315c147be1ef84249a6703ec92f836b02f208a2681caf7058a2b22516c479095d27f65588ad7145a2a5a432c8d30e3e1eac68189fd108621944438889020e094c207802d0a1a142472e81e328fd27f63d5871f11a627f2681c7ab0e3e234c41c91ef1a66340a8f7c71f11a647ba07bc2d1074648541b7804b01ee4c12a28d515156135ae55b8d6b1571273e290820d12e6273c01a867306914f9ea2a802902024f9aa27c14d11ca10a2a22c7212f5d4fb615783dd084d4dfe2888e8726fd355e73183af27d90de63268d5686ef0f141e3837706f1505e16994169cdb0ca4736544391ba223a9d0c3b527413896942885d1d0e389252bc8bf10a6490c3928a56a5cb4b948c350df80ee437a976caff168e37e45754a27a5da289c2dc85c10072513aa1ec00d0dbe571294bd2970bdd50ee383846700593a9e39293631086211ca0e822d076a3a9aa1cc8d51c4a50941da8c669fb7221c7ed8888a86f1b7c0d45429857220ca50ad42907660ed46338a14a853230ca124a159cc628528c8d19111195096444888b0f6e398a038c071001d50763db8b74a8131a1ca044bf397e61702a0dc853277246a2a0bc2d105aa594ca144ea7865a3a9a7ebc6db0f323f5aa07c423085209e415d4a6994d22252116c72504595026344803ca80f237c6d154018dfa16ba9fec6db0e0e1c24a2489f327ef3ca429a8768a7bb089436d87070c0a3ca495653cf81f23ac216cc6db1cd2339c80282d908d2003a924c86910ce1cac476411f902e2054362811f0d75490692082eb24920bbc164838923291a46186818d0d92282c6578da50dde490417584f908a620fc34853c991aa221a9e3d0f910e51f463e895511009013e01c804ea78b214c9dc85bca78723dc2288ba4a7830b441b75365870230f27c3d36514d9181642483ed8ed214d43b6405987da214c168803b044654341b482871a1e1814183830300b23c5642485830b0222c63b4876f0a0a137a02cc03b05a239a442785bf03564c3c37080590056137c7c3460585a25434429804b20b215e479b860487db22c442982d11e2a43f411283072772213c370800f2e9a012c1b583ed007a04ac2de43ed90a600e41f686950b793c56429836906de4e8c0918d0f007a1a543f885bd0b822124298876e9163214c1688f15072e0c9c87e830306d24bc41b783d7007a012c07b90591a1e03642bc88b10b7d4ee62c28583001d3926724943ea6070e2c98151c9a2320daa17dc84907420bec8e453b58a1a16b29d9c079020e16aa943d49f11a6195494353b186663a7a69ec32b1d05228e46a8da28c471b2422984591b2a15b465c87cf197e25dc44a816314da266c49284330bde011428f88fb12de2734264877318ee2fbc69e8bfa8c3f058c364861f0c46072448d919512b61bbc64f82e111450726acf87890391228e0b18c9f05be228c0dd4e1fa50a387c42e531d85b24c729d6cb171636126458953a99d06006a603ca0d13c225dc60382e50b3d4e8e1b7836902460fb29d0ce7111114e663f98e5e8fc3528c46b87e09b8b19a46e253858c8a028a9bfc36b17d603ec016536da65216ac8399740a6bf528c1b55245805237b4922836a9893070cb2645878b0e31229aac2252b494d4e3f283cf112d4d2e30d90f91d6d272e47289caa683233442293f68aff15fc2be800f10924cf62378b86a66f) (q (ReplayFast.packedGroup 6 0x447a02ac0a310d215ec0bd80572212281c38f8c810b4e185402a8b5916ca2c745a38b5f0eea1524aa7810c80ab028c434817b00ae219c884871f11da281c15380a30af632042d385ad1e3e2b6438f9605014651d430a817b0bf61bcc5e6825704a229c47a888970cca0f0c02a89431812198c03f46f38e3e581464080a30af605ec2fd8bcd14e23d4444b8665078601544a18399271e01fc00786dd0e1a09546048663813a329a2fdc0a302f62b7c6b4847d0bf62b6c3ba86628bf71994a6842a7814615ec4348c810b4e51d42d6817b00ae219c153871f11da30fc03a83a9034e581437b830119c21c3416980550ee2003c33285fb1ea211f45378a711b2a38146b486f2987f028c767805715262c7443488671dfe0a9e0519109054e237c39b4bf98af651d42d385ab2a8e11ac5b3486d80f6467a153c2a70e5a237c43680a3066a0cac63642a7814605ec3dc8c3f0e62022c02b817b1c2e436caff8bf920a618544398a6114c6296c6ca8e05186e36645ac8b5f054e2c726ccd5ff2c0a1bcc68dceab1a3635a2636cc6d22e530fe61f817b00ae349a5fcc05702f6436caff8fc317f130fe051863910a619e49b58c3f1f59349e4298da310d20cc44764bf9969e05ec02b8b650b1617846938b5d2c7a2d5c6d0874314de29b45388d95124a38143e88bf89a4f05ec5ae805716ca58f45ab858b0bc2199496394d108fa32fc6758a171b2a24945198bf99ffe20142a48bf89a37199423e94d0998329ec558830f159931b670b8639229d30862c0808f247d2dde5c5838b2d42373a420c42908420474927442da33a16f20bdc17b01450d661958b7683db040c12b82ff076d05ee0bd8dc31bd105ee3218d5900ae0d645858b03045e05ec026905317fe10b403c8c2103da2c021accad906b22102216c64308590d661ac86431ab205ec2bd822f0b4e551c0668c21009a07b456b435982f6190c2bd80571592169caa380cd18422d440268359155d30862388c6729412c3673780a28fc322fc9ca8ec107b614443f0422986de54341144a57a93639ac3db92888507235469041eb8506070a039c07303d641f44718ad483d707ac0398841159a2b3c5588adb1e0a2a5c9e68ad50af22b442c08ad315be18841c58853182a1c7c56b8457031a4a048f84841845e2b6a0f5c07310a61ffc0f58ad5152e295c46a88411b3a267252bcacd053a2ac4186858115a615e45688adf0c4224141e18a5711923b7252bc57915a216045698adf0c422b34558838b0ffe2b846f591a52cb61dc4b788665161907ae2bc85832772214c8d781eb15aa265646a88c92e7921064299243045e295c39b482d8fce16163418df688230c345c6838b1e0e29820f5c7271c7d01ce0398f4083633b8c2f84171abc64f8c81b93bd1f9d01ce2bc85810b0a160c9dc884d0ad6214c0398c5d11c6219c185833102e208bc38f8c6d082212344168685007a07acaf18995036200ac26f8fbf10812656af1803d277221342b588491ed24284420cfc310822b2c4ca8f22905b08bc4718c5d0af216042c285c12672046ca5686c30aba20b48d98d1a882315e42c0858500721a042ab80930b821b0c35d85390836052c3308511106905c6039885311c6219c1988c5d02e2341c39b417180e6238c610885310ce0cc462e81710821308601c81450d0a5152208c7370b020c2c2bc85850b062134424809318421704881848d0a565b6c36186bb0822052c7c886151a4e19841b585112bc61c34a24817f15a259bcb34912714c2263c6cc8ab098431cdc2c085790b0a4ee4426856b10921994340803d03d6578c61090a10f8a3da40bf8ad32cde5b4c893862119821c042f784bb289133064f8899b131e29b46cc889515913086af18ae1184259f237dd559082246cca8141eb843e0f5c1b8946506d101ce4298073182a490c43483370af2160c9dc8e3f22f901ce66086810d0a00f49dc884d1092214c37d87270e5a06f48be88d510ce07ac0be8ef52966084c73180728df7214c37d8fb591be469a37dccc10d021a1439b8fb502e200f433285790b024ee4426856b0df645342c0858527724284a7f8eb128ca3aa28a6c6fb043e1bec5708adf1e6a2b4c5368c61133645341b9836f017217c46e6862107162ae28a6cadf1a67484c5684cc182e215e42c085850b064ee4426884910a64b3c985833710ce237c46a87370df649142e09103091a14ac01c803b0a72013c0e18bf1198205f48a693a2998327cc10c8cc106d63e4406c8d330d7933066f68cc0a48b024c68781272aba0dac758924513e633066678cc0a6174b3c2c285830e4e1cb48be88d513f61704abe8092a2fb05c4570857922f94b3e0b885790b064ee44298c15248621a419b8e3f22fa2b8278ad6fb161133469dc884d109213a444b82250f8a3c540278cd0a2fb26148fb8d229ad735ac7c5852f22f94826bac8d6aa22726b488951f78b9a4eb2691cd2315252c362c085850b064ee44268849044a4ab43b486052206137c3fd8287248a17023a3c78d071a469237dd66f2da62c3489387472c62298452d898f186e1bec5648ab3211a37e237dc38b048e0b1437d514da29a0dc2893ca7915263d1e11a8a7c9ad751549f3814e8e8f188455d8b3b0e8e2ba2586cc0f15f527ee246852b007246120b8c5790b0635ac0b88b0d13f64b4c34190e92796) (ReplayFast.packedGroup 6 0x16c8c380df0f461b6c01d803704be137c850876f109e080c110827f190e0b6c45e84a1011a2b2c33280af1f96523c09781130d4e200c1fe8a9b03123dea256d5e324b20a9c0bf877113ba016c56d80df0e7a39ec25688070a8e150c11d8ba5123e25cc3ab825f02be3f2ca47811317091d5e42881c31cbe1d5c45e83e5231a0474084475790a21fc43ab803d275e213447345ff84f22de43928f8483a31e84041827916f207c43cc87710bfe4b8c3928c7f15b657a456a8e611aca07422ffc27910a207c436d8bf51b1a31ac38584630bfd07460e88eb7157517fe427931d277217fc6244c6b8f4a461c3cc8705035231ac3f8848919e22fc2635c009001a17fc01e8bd718d5363636d885117ea213c3cc81f110c6232c56d87a101062de43b8807315a22b4c56690671d6e35965318e05152e3f1c5674bf583e221445bc86db109a0b5c5d890050876118c5fa8cf59cbe16e25fac0830f461b6c01d87f31e362fd48029627087a4802665c8511c8d31ae0628eb096f32de4623c7251c352de64288083230e1e8c36d938b0af23c7c535846900a6003c64381792832311c3b74879a4b221e216ac6150b6109e62238e2d119221448c38799010241dc34193e683e307c413c8ccb05a91c06327936c85ab07c442896d504f20b4c16a800f109a461c380807d16f11c060f888510e024d8c00e832d230e01dc74f80b701fe4b92380c27905a60b5400782d103e221443d1879900324b8c3808c6b07d6118c25c4c6b8e4a2a02573cf2b159909e60f888510f461b6c827884f04f20e8457393b918bf1b6c0cf97a1129657f40e14ae78fe61fc43ab803d07c60da2223c85111921d8c1f183e11b5909e636d904f03e2214413c8d6510c20c9c3d180830db6213c040844715ce2ba445b88b50ede04aca5942798db607c4428884f04f22ba42bc943c95d34ee44274ae78db6213c3f9875703864ee453cc19f02f91d8e46488511f4222dc3f9940884f307c48f98763064e0c2c36d827903e2020c3d08a7907864e2c4408b2b163e2b9c5418afb18be2c8253cc7990f4607c44288763064e1c0436d904f04f200644278a79271a3e044538697214129e636d904f04f207c4428884f117a1fcc3ab91c50386239e0be93b88ec73ea40f847018aca14b484d94f488833c7479b800e84f307c4428832d088107c613c86db03e21e8c1d0941b05a21b6c112819f1d5257f49d1427983e20b441938d651d3d07c68c387a303e201f413c8e97064e300442683090e0a3c7a1b3ccf5213909e60f891870f421e6413c88ed0af2368c37f8f1e84f301f43278bfe83e3214c3d080830f321dc41b38deb04f21c9c0f845898c422b4213cd6d504f221a21b3c8e70f46300419388530f42020c3d291870f321dc41b387250e4e1c04972830901fa503c471948318fe21cc52d8c37213a50fc94344cb950e19a454244419aca21a213cc3271bd607c65708adf03e22b443108b3515422ba457e87cf088107c683091ec81ab10a413c84228107461c02b84cb0ec6035404193851f1903563b180570f421e6426580d50f4a461c3d1877111ce2b740f888470b1221cc52d8c372032420cb3d8adb15c21f3cad945898c2a4c1c7b841f18db63a4c0f892751db61536231854c83e31b6c2bd81f11e3a1622473c7a115bd161eb37858706272bdc5968a93155e2b24189806326f5161eb6985c90b0d1d8e02b87a10f32132c06a87a5230e1e8c53c8c6b2e7e215c84195992c2e215c47387711b8a373c1e18d8d065e1d8a6e7c7cf112e47b4536948518c24dc4899903a9b8b1f3c92c88751cf6296c61b88950d464bb26c6c771028e054c211828b06e64692635d4750af610648564a79a30e31ac20c8a7898d7132c3d28a790af651d485591291e6529e60518adc8b133cec00744cb8f4a39e48c385812f6e19e4265860d09ba441a265c4cb0f4a39e406a8057230e1e8c3d087990ee21b6c2c097b70cf25f24a0a875d0c1a00f45b380f901ea1afc4748a79108e2ffc6358d8d1b8a067cb3285889b8b05f4b3b81eb29b2458a6c6c1992f4d31ae5ff86bf11d259ec35e853f0ac6400c2c4d66f2bde3e242c44a798b0219e430680571e7616f468791150b721af429f84a529ae0c2c197966f2bde42ac2c4d6d32e86162457b8ac907024dec2cc8dd48b131f3c61945879e8e29e20f8c57b09ba11a40f844cb89961e943d18b6722e6028a265c4cb0af6028a265c7a51cf231aa06ac0d50996028a06ac0d50cf243fc265d187019a1e942bd94750c2213743ae8bb106de559461240d5a30e033406a9355020e422a06ad187019a161c5d887a50f425ac406a800f1d0e04142c48d8c81ab5ac494984db0c2603ec06a802d0996003a6e1c14d0d7936863348f509b3b0414735864300ea092c9824591907621cc2c886ea9b3314442118421020209540164d69a69e1444444427984f253aa663c07b269e0c94a6394471cd532ae0398caa8bf700742bc85fb1dbd30fe8828c3e98db186c6e24c3f9cce49743b34bfb8cbe140c28887671f2a3bb25d9c05711922cd430d8b40928700dc9d1449385a2124c8c146f7a32e0bba379c5f10bde038c2178b988cd73fec1d28bb31fbd198e0bd8643206a01e488845fb865a4afc71d86b91b910a9e66382e684a30134693407f936e26fc4b5892311ea00945fd866b0aea))))) (q (q (q (ReplayFast.packedGroup 6 0x121c99b45398a721ff27a0c50d258917f61e685fc93ff4b5c43b43e78af218545ff905313fe29ac1f38cd69997231cab1915919953ceea68843b13f5389e4298e2693af121c23089d69e3b239415b8f1c9e5750bc93f4f1d8abe4fca76bc6271dad18a6314942e9e37155c7094e53919a394ca0488b49e17349435d4e13919e384a783c8311df21ff277fc2b5285d3bd677a812100113bd6b3a812101b13bb656892dd15a53b060a291ee9d6b010c8634e9b8a1a11d2666cccd0fc6480a74bc8d924213a4e339932a9d1b1b245058c61133e321417088749ccf05344728c7c9cc30e2c90948b9a7de397c45c4e4982fe0a9a723cf3d001d38fe38f8c149c7711bcb128565198a1c3c0159436988b1b6c6224e2b9cae41da70dc6dd001d373e9cf94d08a9f3fec2a792849b8b1cdc6d1409190a608bc78293331d1a1cb46608c15012136b620c833502f6198c3218de9206a53945c981ed076e022c1298ca30402005c882447b830e11ec34f4d8d8e5e2efa6c3c50b2035359632195bb20492f9e29382671245272e15b855f0e5e39fc41c879b0f561ecc6548d291396052c29d905517ce10926b1c1a31cc534c67858f6a8fbf4c4495789170d421f7c44b4d05a03e5ff267ac789070e063c8234cf18fae0f2c44b4cd1a5c22bc2643d2591ba920ee164805f05d511ee41d883f08f531ae84086ed0dd6061c9e14c49a30e31ca5facbf500591f2e3a787510f9a1f2cbf94c478db21d32604c8d11e012fd6890818296f316ac067818296ef1dd43e48e4e9673158c29586811bf52c3e0f596cf0385100e75c884e86330c6420141c9804607223e8c6c90fa10a4e02b82929577162c72442a985522d8a482c30d12092a8642b8168890b04942424a81a4ea5a9a53cc58319e91c0675c870094d30c3c9814a4f8da245c24f6c5831d3525460428e2a90f34ee4bae485b85a629e21acc2d306b1200e2bc8fc8819f15f48394075a84205ea007c075001d0326064800e810b033c007406b80d6003a029c053001d012e025800e807f00fc007400b8016021206cc00b01b1002600480d881270024049475795062a149098a908df72a843108a9e8daf373457e4605a30e18122ffc8550b8216fc34b86952141161e52a890d14a2381414e8e3123460fea239c19f27710d9e2bf90aa83e301e43278d0483a30744046872726d622041288ad083a30234393936b04a2071c0f88083230e1e843cc87710dce47cc62e8e9f06162b841b3884d2772055c56f8ab108e608940e885ff1f0e3342239cab12bc637ac92c85ff10ea2ddc5308a5b14ce263c61b890d241a0fe41fb819312a249c21b3c7a115be07c404688530e4e4dac1b38ea5095a09448f987a10f32317457080830ee211ca256cbb119cd11ce5588deb0bfe2b2caf88ad086cf023439382510f4231749b5885303e21e8c3b886db06ce1c2c0bf8adf1562339c1618b7715990d9e4298473001610ec66b8d310b7d0946046872703e2020c8c387a30f321b6c15d857910a64dac844846914d60d9c128864f17fe27fca19868529a10d9e9c591ab190d0c4e2e98a7a85771c9c0b8c57f1d6903d607f80f526a902360b88c470ee21e640f887a1011a12b40b882bb0e4a40dc4298f172f96218c204858708263aa49dc89ec85771c9462e417182e212b404687a1230e1e8c3cc877105762b8456f906111c647b430a880285771e8456f808d0f421e640b8808303e21dc481b8ae105760c4c44c8a6d14e231847028ad51d6e2cd47d78b0e8627020c8c3857910a63c7c37f82d9149d0aee63f887314b630dc7f9889882e31d5c43c86d7150205c462e84ac82e31b5c43c8757078612b404681f101061e948c387a30f421e643b8817129462a040a58c09057609d4471925f100505c61e18abb02e2361c0a58c09057600ec2b193e70d8a199430a8adf06ce0c4a0b8cabb06e646cc07f885b084e0c2c37d8c7f02e22b7a37dc6fb0d8a14b435f485b85160aec01d85630d8a5974ba191a515bd1b5e3cc8879003a1d5c1e184ad011a07c43d291870f461e843b88adb028e0ccc534885b1576054c211828b06e6040c36b965d234a59ba55dc8e31b0d216e19994a3083e503c15d827510b60db45b3946094d34ec42564879895a21e442997ca90f321e43ab83c3095a02340f8885313db1c943d087990ee21b6c50388630826238c81b85871d52339cac78bb090f31c943ab83c3095a02340f887a10f321dc442297cb18ba3c5c9dc903710c6104c75485878b0e2baa3abcc47095a02343d0808303e2461c3d187990ee221e43ab965d15be27b452d8c3711cf3fcc84e47578f321e8c8c384ad10f20f0c04680830f421dc436d94a31d521d5a43cc8e30c9e200e0a591648eaf1d5c5ae8b6516725c9458d880316891d5e3ab8ae0900719a45348d628eaf2b6c56a8757161e1f3c63647578eae1854429931d0af241cc00747578a921f3c08645ffa1262bf46e691ec895b1e6404687a103e20ee63b882db95b62b7c5588ae1159a1f3c13cd225152d07461e193cf1c1502360e888510bfe218c465879903e221a419b8adb04f21e845588adf24b21dc40418b7918fe21e41858ad115aa1b6caf182a702fe1c2c52d899914c638144ee805b077219648c38757095a1f1492c8771010621e4533890d0b8a2b3c2318a65140a296c4cc95e313ba) (ReplayFast.packedGroup 6 0x21bc6a686170cd215b47a88a6d14e229d44cd8e05121a17c42f78a3f159a13042628d85058e0a74186843901ca1e5a728cda30e4a2b3a724c8e318c938ae72b8e2b1c925f2c4764e499c56483c4768327066200645db4e3b801e0c0a716c57917fe3d042d64131879a04c4a83429985321e346b040cb95b2032c56648419cd63a1c12a88409c372d243e38b4a9bbb2bf430d8b089ad71f1c58a4d6792f61bd42d64d4d95b61f1c56c4d1796ba1f1c5ab4cabaa9e2d7a635c8d5204d317e56d8dbb15b12f0e2c1885319ae16fc34295ca8e9f114c37746078c0e543430686110a6600f2303c0d31785161e02b85870c7a554a2c3c05708b21ffc1f8885706e6222c47797b70dce1cf43ff8373111a39c402b83f110ae222c477858b0ee62bdc25d850517c2488c11882590e9e2b24955921527823a8418590590c0e0f0c42c83290b0e2aba3a7c73d00ae0e24188891712d61dcc42c8a4b124a553c68690f50e9d313e3e492b487230e4489e9030984b0eb45f9c0d506011a7688c869c92fb0c240d38c250b5a0c0c234927486130c144be830883df01a400081ee976f11bc39284b9096a14ac71d4b818faa19c46564b698af24afc5b4499586e637724bec84b22ba49d24b0c961125339ac1d9892892c334c44b08c6700fa0ed42d7870508d255124b0cd3112c2169a4bdc6df1c35258623894ee9253195c7358c67034e24a4183884b24ea24e6234870c925339ac0d3865718ce169449448c994ae0b444648e6b0c8621fc0d39191060e24a638689db1c3523261688d3126c2319c3da807d233657dca00884e85470a8c54b48bb80561ed49cb481f90aa37dc45b83e11cbd1d8e53786ad99325802302c70b0e1e1b7c36e87bb0f5e0e6c0648228897b4cec9c08878877350ccae584750b590a0e429828319f60cb49bc83b90af24afca8f807b0d721aac325946126910ee6141885319f6235425e8adb05220ee482880a30c0a2b843e78adf2b6629b46308ad11c22484c56946198c422b4a302c85303e633ec46a8adb0522028c302832b15bd181616888530db6339c9dc819f044a317c7b486050ff50cae195842b959a2a5c56c96f1259a5fea1dcc28310a6265467d428390a60a0c1dc88d513390ee6141833985225cf216dc44d21c50a0e42981f315b60a4414188d511c60ee434d807305b60a445588853159a2b7cbb2838b279a2a5cb728ad90db612b46738d1708d20b0c30a8e490e190b6e1488adf0d3601cc42982db2eca40242568ce708560b0c558878b01462b3454b8ad315a20e2c9e686211f9e0a9c032805f214d0a0e42981f3003a1a6c039829120fa0a0c2de85bf26d21994340910319a6123400683390c32052435687630e1a2edc12b888f05b65d94b7a90088ec71dc463382da8c332b6c14880af0d8a1854082800b0c9a50bcbb283b92dea2b7c5708f5114da0b6c63086188673158c285802b176d0a0e42988670d3601cc05282830cca5154361852b19ad0a0e558829120fa2b6c42981f310ce028419c82830d3601cc3738853159a2a5c56f8ae10f9e5b941c5909d15b2596c5378a6d19ce12b430a898f1b2a3184161842b17fe2b4489895c286735d94148c69b10a223241488e3f23e6219c392833919f601cc62780a5080d111e313891a880f1a0c701881f28a90ce619c86831c5a2324428829110ce38fc45a8fa1274a101c7c54339852247cc39288c910a238fc19c84470ec6074436d909b2bda50249044339852247cc39288c910a238fc34188bb067254dc6b548bb919243a23b2c7d30ec9217e016942f0d76141c2d3481781b22ec2195c58915a50a4614888c910a21a0c433832b102e00e42448553174e3e2c70180a517e6461240bc32b0d0647cc4648817189e3e845f98bd728a5205e8f988c90522205c42f92d30079217ea9b81270ec50cae464829123e6205c42888670d061a6c39b832b1955205e34187ef0fda205c01e86c3023a3b72148c8c910a20a4222ac78525f50ce645d909b24110a4634188b484cb1dd4bfd41359ca22ac2044c2351569004e7ba8ad715b2004c044811f9e062a5a044c089023e026c570411f91c221446658e2710ce2b2caf18ab106164d92009cad715b21b2c7c28a7b1eea3e1c1328013057a2b3ca648ae10522026e5368a171a350226365829080272a5c46f830b159a1b2c53d886f280e1cac42f8acf002615e408f82911272285c5368d1b15c2015c6658c510d062b4c56590631c220224a688f3b25f612346b385ad14c6572c22a805b144624a4085809b149e04d2148ca0b18c21bac43981d5889a3e4a08fcacd036e0a440ea896312c2047c605947915c1047e4378a0b18c21bac4398875089a18541b98e110b4e394c75c9341023e43aa132cf8706162b347c28a7b15b22b5c3ff8f75038e1cb41958ab104ca501c56a426587161b2c09c8b81171629845318a67141a263c8268a23121a1bac64781871e220a841fe897b12fa09944b588f518d610bc6a683389f0f3e1453d8f87159e214c43388df05793e1e3958e9e9f0b3dd456b8f870e5647ac5668e9f066a2a5c1968f849f0f2b5c7ba906f159a3c142fd8a971f0b428c5584f818af2233442a868318a23dae9cf85b89e8f215472f88032b6121b6194886c9de70e3c3188dd49a13121c24480171de602cc05a8ea30286065c684803c8ffb)) (q (ReplayFast.packedGroup 6 0x247c5c682e498531b245cbc5e9133d2cee84a847495d316ac529c05b05da05fcbc4870f0db65442526ccaf208103a637480e8934311bc2d685b1109218544d0870c85ab0b546a249a78c4e37524b8c8dd1f5523ce15788e5029a513c2138e872a01208601580270cc11f2e8f2859e8f7f18546e0477b8df226d2316d4751c3a44746878ca68c3b118499d85ac8b3b3cdc007458780ae2b822b8c84d25fe4ee2287ceb92a3e414c2d68f1f0032003c01684871f21124e38385670f7d09a65af82692e2a2c745b28b63168e17542e38a93165a15e42878b510b0e11ac230857124ea4afc30a8dd70616124ca3445718ae22c2a2c3cb0b2a3e15c656497d52a71143e2bc8b0b08de42aca8f861515925f546f3445b885e1172134cb4716c6403413488ef16c62d1c22d8b51218a34c423789290b5e25ec03e8c6718f2223a22dc26911de2d8c5a395db165a153c22d8bbd14a257642ea94e71525116e59686e716c62d1caea844d0baa547c54944518906147c29285ee87ab0b2c6c8426984d22bdc58588ef16c62d1c564965d2faa340c1ba902b165a21645258a0b195e2e0c17483d500b63fec7f38e5916a25a1422891e11aca113482d445196c62c2c42c8a4b195e0dd4174857900b62d8c5a385d50b5616b454983ff1cd6195c7438017049a1e5c76e8fb7108610b21eacb5904d22d1c4778ac92cba2d8cbea8d0320562cb457b8b0b06ea2d7c1ea8b5110b249a436590cb149611344b8899e87ab071c373954316762d641ba954f1bb251ac5258a510aea15cc6578e05179a16a4adf921911e50b964aa819284d323bc1348b590cd6566a134cb4711de143c5b1826916a2295c86242698e7a2c2c5af86e705ca2b2416883a3274222244458511005a0964892824f255603dc750836f061609a41e1885924d2416452a8451065224346cf42e58d961dcc188885924d235f45258a5114a629544928e05121a0b941ea445186820dcc2c3845116590f561888859149632bc52486cb068236441ea80430aea15c41748b3b165a0dcc228c64311150f5618892690d9621645248d91086229447028a4b124a32bc3b98d7d030e063c47f800712e626fc1ea8ae920ae174422d43d5a18613ac52642e5830e063c365877306820b0c16482e505c20f5457490c308a213ac3e688ff0ef61d421eac6cb0ee60d0409b83f907fa03cc1e182950172044c1b883d50406269c3e5874d0a4600d2287c34116c62d7c30a949b16a22084443888b16b21dc41b9949f07461b2c273850f15925f546be885924d2063c0c38a4b149232bc492859d165a18b41648ae90c3a37a459d4ae98d96247c48d897311f610bc95a8a4d8ea21f34106462da042169a2cec62d0b3a30a40c548219042221a50cd293020e040c97384dd2d7526d60c185ac8f2f00343718edc8ebf095c5cb46178db65e2452688530af6015c427816f033a40d42d688ed0116218a265d4790fca0f2c50c432b80e25cf2046c5f10f0a21cc52d8c3714c2278444a889904e61f540898b85136a023427584530991023669f859f00824202038c0a3045a2b7c116832b21ce238c63f80710c2e2b84b02808d164e2c9458f879716410236b02808d112a132c2fcc5c915a902365368c610bf237bc56d407181460cac37d86db0e4a0c9c954808d0e121c1c0d3846d08c6505c600807100590cae195875f15d133ce67992dc8df71c9421cc1d10db610e2195c0a30df608b41958ea715be394459a432b95be0cac5934ea795be18842158ada96672ccc3108b249783156423684b88df71b6c04687250e121c1c0d3819f178211b40168463009e1bec1d080c91b951bee3af822d0df52f060518f292f591bee56580a315c22b9c56f8acd15b62f0437d8c578f9e5af25e0c29d0f9e2f023afc22d0e4a185c36d875f011a028c384870708da118c9178edd2892494c01d8f2898371284057475f845a185c36d8725011a028c21cc7090e0e27cc23684631db908b6392822d01461d7c4518ab1152e2b6c2478ad108722b62574c3371e2d228e36d8ca30f4227cc38393f70ed91d7e39288a2845b1c94024822d0ebe05ea116c0491d4e1c947c9822d0d8e210c62b943915c2581400c95b314de365460d8a26845b1c94a0e822d076a2ba4024870b08c649d418083270e121dc45708f932c0a56cc5388e0515b62b645668f95aff62a5a574cae928721c94753801910a6121c5134ae9a4ea067c4298ae89f271b6c65187a128921c1c794846d08c600ec9298edc9e1f3c3c97046f7831a0c341c58d4521460a9c530879105920b1c4c786f725010bee5d8884e80b315e4429805905f646a27c8c50909613c3e7878a609f1b15f42d585a700f22e4ca4e497d80f625f27c3d05317fe0284535407180e25a22713ce2721110ee62bc885329a216fc09483b89e77157479d47fba5421fea7b4c1830b553d060a292d49e77192c80d412382460022788c2d10dc60bec007830688830b442208225175a4d5276ec7690eda14d426f4e579ed21fea729c02b0a2251fa521c8531c7d185e521858b0c2e3162728c0a30655290e56f8e511ca62b4456c920f066a290c56d87251fa62a5c56696e51561394e7158b209ca32b8456d8d4d0d3638ac0518b2b163e2c943cbc77518d9185e56f862110a62b6c5ea97cb085510e60bd8ad31ca2235c56a8ae10dce) (ReplayFast.packedGroup 6 0xf232ec247195e0e041628c610cba1a1c174805b00ae226a3abccaf07020b1463082470cba1a1c174805b00ae1d5c44dc8770c2a2ffc5994757807632bc1c082c518c2091c34382e911a21fcc9d38843108a21dc2cc811b00ae26246308381058a4dc443b87710c2a1d5c79485a717961b66593878516451a1e46882dd06163e2443b868728120f741558427029a38ba343c61511a22874717465d823631841c097dc841731841c0937110ee189c1058c308237091c02b8caf18c20e0416287ff26e221dc3b884fb0236226c39e87831eea26ac36c8c0d05d23b44618802514561a1c32e82c504162c7c2c9805f2176267a32ec78309f619741058593163d1a1e1238c6126e21dc408d889b0e7a3dd44d586d923a61a1a36cc8cd05ba0c2c7c482b70e463c6c41887ef007a0f7c91d468798c20e0443b86151499082e27d898907020b14105875b133d0e469f69408823726ac343811b18c20e0443b937109f61ffc65782c50622267c768839124d61a2651f926c8d0f046c630838110ee4dc427d8771048e233402b8989058a2bf44cf86c713ee082c581876904061a1c953834c8d0f0b141c08989048e233463093710ee2046c4fb887709f6015c57e899f04162c0c3ab886f0dae1854343868924e63ca475c85a684171b643c1820a93ef1f9c51f8b02823731841c088770c2a091c4668057131221bc16289f70dae2bf42f4834f0d0631441e18a1b0d7e492c2ab811b188527de630838110ee4dc427d82470d36015c0448989195e0b144fb92d106222e0c1748ed10486164c868875b123527de630838110ee185412388cd0d06314435f811b281a2ffa4d5c08915b9226e56c8247119a26243f38e3d07860f747e5940904064a8c45a48518db61f9c3b4480f8e460adc3878ef9107211c42378560848f091c172c05715a5082e4c4820b0e8a0b923adc5e91b6a056ca2d47578ed61d9c10188431b660d32172cfb106a5091e6308381185e2b5209accaf07020b141888b8324d64a0a044c089023e31849b88f75048e0a444c482e5070221dc30a86f5026a1e1459e911716611be612194fb01d11bd642888c729921f9c45b83c31f96080c37c90528113022457042478112161a09acb41222e2cd208fc089195e31841c0886f058a047c09a8da310d20c2c9b88877181a0ba43b8861502fe016c38488490db616ac0518b3318fe1dd414888df16bd04d609a8089131232bc630838110de0b1438f872715c2161c9b8887705221dc427d824717663b3489f86f505d24f346ee8afe8deb21dc7ac86db10de31fc30a80cf00b603bc2d885ab123e24042388eb912e6250476e8157041e080c020834d15aa044c61780c2848f02242c3886f15c20a446308381026a1c7c43b8c7f0b164dc427d811f131232bc16282dd10ce47d41858adb012a0ba47688ecd227e247c4808973126a07ba09accaf07020b14044811f19ba2b84714830b05d2016c606817f1196368c148805713123184437937110ee090c30a84fb18fe3b4448f85b10b56255437a856b109a3ae44cf8b0f01d205f41018353008242a208fc08910a22b82044ccaf18c20e0416282e5048e0ba402d8089108a4362044c11f0112238c3ab813505ba3194b1f4757826a5e2a123c11f0112238c67b4089826a0b941238caf18c20e0416e8b0526e221dc76687850ee218545818b01019e1b6c044830b046a1c9c7788709108a33040cc8f6881130b74606817f0e121c9c0444135848e04d4566440591be1cb46d14135823e0b9446f8caf07020b1416e8f0320fa04d460682e902fe016c791871f1c7e210c422932117ed04d616e8135152d047e56a840505ca091c4c48c61070221bc1628ed926e221dc3b884fb0c2a047c373875702fe090c72e8fd7123e255407081c71e06064c6ee815b2182551a3abc405023e1c7c1c08caf1c6e0c2c74f411f95ae31841c08c2f15a631841c088770c2a10141728caf058a15ec81f8247031a047c566440598c21014bc98ada8bcf00bc061440595ae21bc44880e10e4e349a172c0a315a62b4463083812425091e4c48c61058a0f246a295b705ca179c3738247080a028c3648b97163d10161628c611a8a2e2c4c483c905ca179c3738247195e28dcadb80e709f643dc44882dd06821d5c2f0840521a21a6c407475798c235144c483c90bce56dc1f884050dce32bc1628c290eb5101617283410121091e1f88caf18c20e04162858b2416091c90980a3195e31841c0886f0eb62cbc20287568bcf0b943ff8c611a8a26241e495b701ce2e2c27d82c521ee32bc1c085e705d2247c51487931136164c7cc489b98c22e2c17287ff058a26241e490f71a8a13ecadb80e7195e179c48f8a290f2630347e5874512aa056c0c981c7004a27dc31bcc611a8a26241e495b701ce2e2c27d82c501c2267c34d85e90c6d179e9e68c611a8a2e2c3b882e50bce0c3c1858615058a32bc1c083410e5a29ec2028ad115ae2b544349117108a2ba456945e7861e21bc2c593cd14f610140518c7e85cb31846a28989079256dc0738b8b09f63f2c16290f7195e0e041728041123e246c48b895512e624cc49d8adb171a179c71b830f00d24ffc2c980c3005e1d244cf45e782b6064c6a280e707920b741a081c72d9a50ac7ea815f135600bc3eb8c370186179c44d42e585d20bb4186815b15b6))) (q (q (ReplayFast.packedGroup 6 0x31849b8838110ee13ec1218061008e030c4808997126a022404a83f1195e0b140b486f906420ba44cf85932c11030e044813516b62624657838110de0b1416e834101be18c40738ed116860d3c18588e5029a0f0c79f404787e226246578c6107020b1443b865d008e18c40738ed1069e0f0c04c404798c24dc41c0887709f6010c1218989058a24044a081ef01c2071c37c8001933e111c017800102b60d341a983d1018500be0218c6126e2090c1c0887709f6247c4b9891b12a624044a08989058a064c6a8820f008e030c017811302bd07be0218c6126e20e0443b84fb0486245c32e806113120b1416e869b11ca053411c86f9093a267c7c48c7d07863f2cadb815b0bd240bc8684061826a02240f78b5b151a00c422385cf00c107be34389ab01c2071c0f78447150a175459741ef8d0e02244d580e1056e31841c088770c2a4dc43b8804302fe178483881ef0e1e1d243468689101e42cc23484710e12006c36f81fb0402551c20981c5220e09f4b3841ef8bc226ac63083810d0e21dc0f7868d0e9318ac2e78a868d1b018454141ef98c24dc47ba873d0bc226ac1c0887709f6010c1218989195e0b142c58e2f05d23b44480891f126a25cc0f7806198c24dc41c0887709f6010c1218caf058a0c5c03085d521a11a263cc868c8d0f022456e869b195e31841c08877047238bc2f3ced1093b0b140218c61070221dc9b884fb0df2267c121869b195e0ba42c9844721a108e60218c6126e2090c1c0887709f604d44c48caf058a481c55083152b6e0ba4768926d093a164c11c4447808631849b88243070221dc27d811b088d16660a6805d289d08e62f490d080bb155c77c88371df63a1c4084043858a010c09a8c61070221dc9b884fb195e0bb402e86e701de08e4344449d98c24dc40448989058a267c0b487451f9508e665782c507020bb463088770b3208e204cc2dd01323e2211cccaf058a0e04176898918c24dc411c8353008243dc08983c310ee03bc32e8e3705ba26ac5c183171f1201a4497893b018630bc04ccad5159a399c7174043995e0b141c082ed18c221dc077861526e2016c71b80891312164c0218099047243dc1a981130bd2030c49f893300d20c5c8588b368133010c2c9856b01de185427d805b120224d403483170b562ca202eccaf058a0e041768c6110ee03bc71b805d0b26010c24e809900d11276630838110ee4dc427d809713120b144978935127624044a4823921ee2d441a983d10bd2030a02eccaf058a0e041768c6110ee03bc9b884fb1c6e02244cf849d062e01745a691b12bbd1276162899f18c24dc47ba873d195e0e04176887701de13ec09a8097131212745a8926d047243dc1a980410daa1b4c47e88ff128224d44b985e7242601a224ecc61070221dc077937109f6262416289490d3e240448f8941126a25cc0f7820f0c42127232ecadb026b26246578c6107020b149b888771d9a44fc27d81350b16197431386871c6e0bb4480891f126a25cc04c81ee8d0f19744c48c610702025c3ff8ecd227e21dc9b884fb0c4e247c4b9889b0bd22554162899f01d200c4570465d826a162c6308381012e21dc9b884fb227e32bc16e86870cba071c18a90371da21b5e34d90d08cbb1a1c32e8c6126e21e141c08877227e3b344c486d68d1b1b6cbc446878682318404493710ee21e141c088770c2a04d42c58caf058a2cdc5a6907114a642c209acc6101121a3404b87ff165213cc4b5893b25ee2d8c09a838110ee4dc44c48caf058a00c434382ed0b26017c24e899f0bce0d3a346c13518c2025c3ff93710f0a44fc1c08ecd10ee262432e868d165a00c436bc68701ce516c44d815b240a25ba343cc6126e21e141c0887709f644fc7668989058a240448f86f9128225544b9899f0326226c02386868d1b197463093710f0a0e0443b84fb227e3b344c48caf058a4bdc279891f127625ac4aa889b093a0ba418a819300021a1e0ad97c0893b318497b838110ee4dc44c482c50b26017c4cf80c30226127232ecc61070221dc9b884fb227e3b344c48caf058a38dc176831701de240448f891b126a25cc0f7859300be48cc4cf45e7879e0f443a4868c893b3f2cadb85e70e9104d663083810112025c3ff887726e213ec89f8ecd131232bc16285e12426189c9688b2d1202247c48d893512e600c408d8e3705da0c5c0f7411b98c20e0443b862726e213ec4c482c50eb6197204bc989195e31841c0886f058a015c08d849d26e221dc27d89ab0d0e30341748ed10486240448f894112aa25cc04b86d7026a3b3444d80410eae030c2f4899f215203a23abc02f078e057e0af8fca826b2cd49098b26812f32bc6308057048e046c24e89ab0d0e0e0443b8ed126e213ec6068243004a28ac48d869b0b16434404b8b05041604d43c9409798c20e0424e8877195e015c12389ab0d0e3b44162937109f63034121869b0b16434448f897312aa240449a82e900b605fc4c48ecd0f0a07bc44d85e9133e175c04b80e90eae4c3442c489b87020b141a7945b04d6057a3abcb0113422be2343c38110ee18544378311062e1b5c5b48a7e8cbb1be44cf449d8112046c32e824718c20e045ad88d100ae1a0c1788b550eea21ec30a92d10af2380c50d85a7093a14aca9e42f18d06234417886868cbb091c3ab865d0d0f234442a93ab1e32) (ReplayFast.packedGroup 6 0xbcc9978a4709cd0236569808d265e1342046c2f304722b7c04684a71baa0dcc2a68ad10ada21645248c371496266c63082dd07e2199434185ef0be22b841a2841489a32b4c179823915be0c9404684a71baa0dcc2a6814d0006159c41086192aaa2b6c6eb84d115ad18662af86b5281d159e25382f3029a08e456f808d064a216493786bf1b862b6c46885591bae2b8456b837f1c862b2a2a6c15f2b41129e11c8adf094e2b4c310947d15a1129e179814d0c2a49bc02b8679265e139a179c23915be2b5417986150c363dc4249d2bf072315ec56942f395aa08e456f808d1baa0dcc24982f284730eb41c895a115a2171c11c8ad487230e44046815f15a2216452596e915a6057c568856d05860eb446e8b9f284a48a21c8c3ad2dae2b541c8849382be44021c8c3ad2dae0bce56a95a122010236a3e977905e60534253808d2b423abc600408d894e124c47282f30722023456984e7829a139c600823909a25cf2273c5590c761af2046c08d15a2124c47282f304722b7c1c88ae10c4219c4339973d094e265c24988e515b60bcc11c8adf07222b8434d848f09a20dcc600839710ee139c5658a6114c6296c6ca8e05186e26649a987cf125a00d45c291311fca27644b98ba50a96201405d880b0eea07346e8820e89a3053419283010606069c0cf8ea32cf64ee436e845f090e156422585030d790236568849311ca0bcc11c8adf07222b842688ad30ada0232268c4a70926239456d82f304722b7c1c88ae1064a215cb9e90710f9e4aa444a8a6d18c2134430a8dc30ab22682268cdc710e60dccb7883030a9a3a8a046c08d15b5129e24988e515b60bcc11c8adf07222b84332947d15a219e4569856d011b18840468ad7094e0dcc26844a7864a0c0418181a7033e59ec9dc8ea308da1b74243844b0976134cb7893c6811b18842b68785278e21cc52d8c37130e36040464493864a0534a3e849312d62b6a249c7ff092619941c88ae1064a0bcc11c8adf029a000c253837318021564362861509a31f3c6e344a793ea0354a0784232d4604ac01e852d0cf62084362449385e6053400183250d861df42ac8c0117e50e461798239029a000c192805711a20e4434193fb0d7e156460095a113550e46468814d07221df2179c15f15a25ba4192814d12d627dc43782f31ec25cf2179c49315b605340af8ad124ea212c001832510ae118c386870705e60bdc06a9071016e234456984a715c215b4310822b0f9e12ec9978665252e2252249c14d10de49d4426884b064a124c60082f305ea3a1c2ac845f0a0a02dc604844b2e7a129c38544938ee22b6c0a6886f02be49d416882c300060c9442b89f511a22b842b3973d0f9e118c30c8a2915a6124c73c84d10052325a514cad10c42043429f8487095d18663b88ad110ae41c49728ad31dda2b642b691928acf0c94001814d13ea2344437815f15a249d44258255083e0f0c2b384632e79159e570877115b621bc42b973d0f9e159c838861923d927de0af8ad100060c9456f83ad0b8e2b540a688dd296e22244fac42904aa503a4e5c14d12d725ac937415fa4ea213403d815e93572084a07449388c6212c83887070106124a4d0cc012dc1265e0018a9692d7157caaa88f32a9508e60a68003064a237411c8c24928350cc69a83068a83150401e493f916e37dcaf68e5e92771a5470343ab90aa0e5c16881772a4e397a054c1a506460adc39192a9040207e41d5916f0d125cdc00d80a919bd0eae1918723034a0adc10092a918020eac3d68bf70e1e1b74a95846d1d46006a44dd0b3034639aa41bc80f283d206e46a8b0c90232124407c6df10350d161a288988fb31f6444e84351af50316112821d010a0314269802c8f2708bc56e475b8e5e4ada3abc7c718651d265258a4918c230dc6a4887483b30a140ec474588de15fc78f470190924ee40b587088df3192c48c440791a2101a374c9290b5e11c4234917f2a891b5e397855f177e502473f8f1d056e1fb401e81451d823a1c360468d92f616ba31bc2b70c6d1a2639481a50602212c68592748d0f25ec385465d9e3a272c3d88c408c6f0cbc96145e9873a211c9ca937f1111179e39494568b270324016449da9d201e49944321868e0c82223c6150a2237c499a44138e46330a1a3d375032e3ae2190c07b26ea0684a7442399aae49ba105c6e1235107be65181ef283a1e8438394491f261404b3f8e6b29dd07bebca834682d30934731415f88c216b209ac6db16e9046e00785aa81cf49d48bc40c38646338204bc2b100590226016942f193501860e88708808f1c1c38484710332068c380802c808713745d8402f8f761ebc9184001812e2b84000802f18c20e040238877195e0b74aab8f8f01c208e42f3400198c20e04044804710ee32bc0e3800116e63b42000cc6126e20e0443b84fb0086090c4c482c512021be44a08000805f3184044804726e20e0443b84fb0086090c09a8989058a2c1c1e48fcb2b6e056c073891f1202245c51489f500c2267c2f4902f005e071c31b406184861ba43a28792808f04d4023806100862624630838126e221dc12184fb0186057c7e5815b0236071c0c6926d0e8a010c6309371070221dc27d8243122e025c16282dd0416267c81b902f0dad046e6309371070221dc27d80430486246c16286f9023600bc4cf415f8086)) (q (ReplayFast.packedGroup 6 0x3de403e91790812485487e8ea0808715ec3219111019a45d40218606881b25c4a5f8c631e6605ce2bc8fab1b1e25c4a5f89f5081a28ac20b8e6b0caa190c44187fb02e640dcb9995ee8ff70874b7a91df1dba506426c8afd1bf6211c3fd440d9f5615e44fa8d8f12e252fc5149579073a39ac32a8643184a08744a68bb103063edc1b4840d081202c24a6c57908c2121c3708c6f21c6253457e8957096128a66328aca882f3eac2bc89f51b1e25c4a5f9579205205ce197857914563eaca5f8a29111a169c2d5841718821194238850103061db4a2481730e6607e2514c32f0af228ac6248d8f12e23eaca5f86571cd619546128883056228a42d2818318de31d401e86992bda5e14aaf9419013a170263ac08f1c2a04ac5c685c098df122c7404a2985620cbc2bc90e30282036c6378469087a1db4a248733145131be7db8edd2d76085c423803d1ec616f2515c6db0dc21b8c0c18a2b136931961a08c4912e23194197801714022e4c63a8c2518de1b84059c1831f6e02ca63ad11103a63102637c655184a253463790e3016611847db4c6f8306121c6de4c659b1e25c481b4a0180f22802624c6430832539488884d5188127065a88b5924d22d7a2d1c9c100b621242d1870d111a05fc1b98c31a662216206ec6551cd6190ca4f80dd1ba530a623788111bfd309e377844d1369309632a8e6b0c86086c3cb49af862a26ba606d26916813026397855b097128061978a0097f73ae42d5486d802e0ca4001886d13052fce00b832910db437c4364a45a4f2246a4d7c18d13c9048608c812101690b561c582ef2062016c377844d05a911063e38f4d1a3a4124403807f1f650e3682689af146636c2091c2d11e6e162c1b9838d071e246c4dd8e7702fe0c041838f1100fa003c22081231d510eae19388cb07551bd6186818d148a20244c586151d96266437a4631abce155c2ae8f41007918be878866d0cde18bc31889748fab1f545c24be790a636ba1a8c35120a52f662bc8f20971b110c5c64bcb8db615e442984ad019e11a45fd810521c52efe42982d91d7209449ee4bb393e64f625cbc579125242aa5c6c48b2f592dd642988871112041c72c83b71fb609347898edc845708ac5d8481785a2472a2f4c0570bd22ebc1b48485102d2dce08283b506052da6493895b03752d8e80d814f261223a259bcbe7122d2cd6620944286f342bc1bc435197fe0d4453545378a6e50d2599c12b27b52cbe8918a6a877314348bb83b8963f0cb44be4b0d8ee62c0229ec85319f6057c29e4afda36a1a62574c2a315b52a864298dcf194d226e394889a950f1ca484f889b8e8a319c44d4445888a1ff40fa8f30950b01ec7358883140501b60368eb890071a544014a5f80761fb4a144a538db63122515d2c50caa16aa501c3292a4925f603d897d25223ae24fac87f1fda2e4a4edc3ad23812766b5193f0938316c42d68e6b13b63ae24c1c07b065251cc95f4347909a0d1a483c07b065206941844561a8fe460452f8560913b11c451541e988de144428481e921651f667db80ae895301f44bd84a900591a9642491511d7113b60d28729216512560f6870c87eb1c84859429f984e222432a8c4084c704a469a4237801a06aa0e6c6e30ed9058611b86d10f9e07341318d8102c228844928d9514624732131ca6f14e2365470291cc846f1b443e792c7112a29bc5368d95124a1c4c28f8f4c839b1f3c14f84951b020584511892514c628c443990231009058613183f5022e249c4ad8b850f9e3d3468e823714c2298c6ca8c991c0a357c42c880702c207340dd423790ea21cc078823709da2e9224aca6d14e231844928e0510e63d3440284ed0d4a152a14fc3f504c61f3c4ea89d90fb2248c4c18895195a241c63b83cd14da07346308925053e21d411b8d1c87eb098c36887cf112e47b444e8ca51af629bc5368a7109da147c6ca8c61124a38146af88751a3a201c40286a5046e0fd40e6849514051f6636889c11246045c44e87d90905098e36887cf04c629c48ad8d8b04d627d4be742638f9e38145e6880704c6357a526c7cf14a229247028c371b16201a515c7ad0e1d1fe60cb80c28f870e84a8647c1a3da2b643fc8e0a85030a0406980370af6558469d87c30c82446cafa8bd885031f042bd828109ba1b846379475043a5bd412d91b4945310740fc4a199eea21ca3e0c7c101a6286463a821d1a76015c5d8911d07b2250c7438a2910861da43e2864306e60f0c30a8adf266a2b82514c0d314322ec463a911d024e3d4a50cc7c1176215ec09581291c3a286463747c18af62ec401c87c1025638742bd80d32a8e169a50cc0d306d6447426a8eb1143200b24a8d38f095a25424fbc57b08d212b4aa347d38fa65dd23c1d3eb2d751e063c18781122d27d6aca8a3093573e2456e46078af6181a2f4c8c507b617a24d0c847108a4afcbbb807b276a51a24cbce2b00e11a4e1c4869292d72114a1793170059215e32194ef249a40d2410caa509322aa21f9cacb00ea4b641178ab107e636b4c08477d872e4bc235acb6d1c111a26a17928f0b551866a178bfe8b7f1cbc25745678ede14cc458454186461a22273c8cf27d905060a0808f0161134646791590a81129e77a85be882b3a8c1a2cfb701610bce1d6940f13ea4b2211cc3ad2222442c796408d85e6023433c808d00ae) (q (ReplayFast.packedGroup 6 0x21bc19c806184f2018456d406783a2019a030cad500c23df2033c6db28360894bd08769050a070a030c18b08724d44566818b08724d440338665265e214c6468ad504f218ac09d887714c6299c702890d02fa4d8c3928ae700c22dc43ba8f9480c3214c36d806108e6213a0becad50276062c0338853191a18ac43b8a631c0a1a8c56b87851c622a5a09dc18b00ce19949978853191a2b5421c805715a609e4437837306f62b2ca18813b030a4b843c28a631c0a172435190a502fa3d6a0c2c439031609e4033866506f62b2c997885306e650c456b813b90a632349b185830e4a00645138489007a082c9f593c480cf2b542e4806714f504369ee93b880cf062c0338ad504f210e402b8ad310a621bc086813b0b8a0614970878514c638145678bd502fa361454b417d865a0eac42987c502fa35320c2cad70277062c56a885326c63df2086c18b00ce10e41d58acc80cf2b5413c818b05ba10e402b8ad30c56214c56585c50b924d4408687850f1a1e2c53d806727fe4a949b18af880cf15b45308a5b13c2261c2f785f1223e02fc480891b126a26ec033845b0b3d043621c805715a62b2c2b68ad50c56162c8c48a5b130e17c405e80bf223e29945028a631c0a29844f0934b0b9217140c582dd047604341028185214a1a9c406926104ce04ea086c62b047613ac2a3859f021a20340338267207908ee28b8523021908160c5843900ae2b4c56a858b2312298c5118a6113c20b742b6862b040a167c033892f126a24c44918901051e0e0c3b28e7c830b2b5421c805715a615b49a585170a8e2b2c315858b2312296c4c385f1017a02fc88f85c9030a245c7bd89c9236234fc21784c90f9a3e7a0c2c43900ae2b4c56a858b2312298450689e104f2062c16e856d0c560e0c13f892f00ce167c2178c050476061473e88fb1a9a273439e84c884ff46c469f86ed085e061447a4205885e11747d389b7137e2724491802509921f34102878d188d09e621c818b118e3b7c55d418b9562062c21c8ad50b1609fc0c5843926fa2b547be818b0872162c719885315b60b042608d4d159a5bc413c427f91963bbc8738d9a83172b5421c805715a62ac413f889f11962b5c315858b0d9222047be8731132e0b2456d8f0f1a7e05fc719818b066a005c06f827726ae467a4cbc43900ae2b4c2b68ad50c564f443c28ada913f2b547be8e8b156209fc56b88818872015c5698ad515b6536c787427f956210e402b8ad30ada2b54315827f1102332c72a427f918e015c56988530d8e3f0c9718be50fce199472f881f127e22dc13f92590ee21dbc43d84bb21f1220621c805715a615b456a862b12ee29846a28ccb15960e0443d85c51eea4b8ca648af88df719a461b8987113209cc9bb85f10226269237bc04101c6030221cd08715aa1bec44f872b15c2162c0518ad30cd221bc37b827d11024de44cb84391e69265e3158a6d18c225c65588d4515991bde56a86fb1366227c39591eb26f22b5c3158ab1152e1bdc566495787162b3244fc58b10de0caa37dcad515c2227c37d862b12ae29b463085c91a8a25c47818acc92e3214c5ea882692af2b54570858b01462b4c334909d1e0a26ca44fc85317aa2b5469e908e8df72b5442982c11365130602b86fa85f354bc4ea427195be09c417c84c128bd206e2e68b1489830be4326835088a32fa46c8874b0e9a0b2c26284c1040e2e6217cc2f911aa214c148822f235e33ec5708d212b8d0be646a8853045e2672138cadf11aa08bc429924310ce1c94398827119f60ccc56d8ad715622a5c566829115c208bc11a8acb18d62e3c6a68771212109c656f88d510a6219c18592430e621c94117895700a22e7c6a6827107860be456595e315b62b641aa8ab115ae2a5c6d28f9d187909c61178adb12ae2e7c56c885324861cc44ab8a9710a6490c3928ad7045e206c148885324861c9446a8867061601445cf8d4d1f862b4c2478ae10ee62ac46fa818d1412284c61b8c0b17d2261c4b4889f197a09c46278a4f0ce624b42f585e5098a271c228495785222354429886724861cc43928ae1045e0cdc0248e25159a2b6c6f58ad715b2307454b4085810a0daa4a6ce9304e62e121dcc85311c2389c1dc8862852746c4377408390a615e44278bb108d22f2c0418292916315e42378836915b1eec614427d8e4a31744298d7519ba265a105c2d110a61b7c0cf8bd700c2400445e41dd8522015c4298ea50af2200c5e48bb11cd200f41f0822323fa0da402580c91bda197c5ff41bf84fa06fa0bec05717920b44725820b001a1b8c112894b17e222c43b481eb099e0774ae6817c84174ee410584148ff7015c1f0822324be1dac281865e8c2f185c71686e10dc6060a30bc617187e2cbc78646178522015c5ec90530056140cb7c87672f0a1fc472f803d011e329a2c1c6dd0b0621548d446078dba10f438342d385a64bfa030c6db00c1105e02f806517311036041861684970f7c45640f7a97e3eac4b8840d01ee21fc79994e7047103de20683ad12e252fc4468e6b01ee092c7998409864a43ba07bc40d075a22340368e6b1b1e318c07b884b24ea1da43b69497087a14d401e97d705ee16b207bc40d075a25c4a5f95a11e65010e1d68d8f12e23eaca5f8c6305a2010c20b95791cd60874a6780f708123674688441785a23eac3d08b930f4e) (ReplayFast.packedGroup 6 0xcb446f8ae115622b547f9861b12e2298452d898f186e261c06080e3031a2b5a071c17f1fae3cd2060c38b054e2024177883f058e17c42f78dc701c6148c0604403845e2b7c9b38acd10a621a41968ab10716218c46f8ad51c6a2b841858f05152e063480787910f1e100c5698ff30c3625c41538a6114b620fc16382c9131e4a044c386f305dd100e1178adf00c22b4471a885310d20c2c9b38acd065a2ac41c588631e0a2a5c0c6900f0ee21b9c00988df0af640dc5658c211cd2521c2008b9b0ef510062bd8223043a55845d443e98dce2b3c0308ad110de1ffc3c2973d00ae2b4c7278d4d0ba6185c53d406780ae2b4c1488ad515ae0184a648adb25c2296c4c38a63144638145308d95141a1e142478acd14f6214c3e98f0f0d924eec2268123152e32343988ab10716063c0c381dd15b2019c3e287f30fe239ec01e853f0a86042c2578b6908fa1c5a0eecf4d149e1314220406790a601845688c8d19822ac4437857903ba16b4af180668247015c569829115aa018456894c915b64b84533890d14c638145308a0d0f0a123c566885310de10446c28f431c622ac43e28d4d1c22151c09142db80c22b444298ad715aa21bc5ea8a9707d22b3416d805729922b4c56d841125c22ac4530832d00f6057c506939d06090b6e437806115a20fa4566885317aa2a5c56b924906160cb45588971071606345308a0d131e0bbc02d818d05b630aa1f4c8531aea3bbcb9e43abacb2545a1c1c3e307c200f43f6879b07562f4c29983830ed50eae3cd88430ed20e0e1ab8888867321548ac8e5a8657435c5e3430d93e22984933410f90021d941fb810f07f90b061c797de8577069485e870b24ea118c00d96ca855b4374a954047808e09c2147c3dd07be00f42008e871c250a16390846f0abe0a0c25c81a300310a0e390846f0abe50bc1b391c285030a0403c8ee5103256bca43802d268e060a139d49f2216358c6514251865e3bf20f9c5cb29a5070615b93868183351452d898711320f34139838b129a249c49e8db50be21bdc7e782c90181024603080910af22b42048c06115a2024409883ea812321bc09888530e62218c4768ae1159a0e2c16e809103e62b8443788530e62218c47680911d4a2ec40e083c3009e0fa41288bf917be199465887711eea09fe0d190b284a300f434c85bd2866343c2d585ad1e1254320f9cea51762214c398886311da0aec73481c12e6e013c1f4803d290e0ab411181f30e62214ca33917b03f620cc25284ab10f216b20f9d70b2a1a2bf4b3a85bc838315e434e85ab0b5a18b4286865f01f62f120c5c8530e3e0b62098c0471599019e02d89dc808f0704023818b289a019c42988df10ce04c41488ae105ba04ec0f98ad300e618547c34073871635145678ad7152e063403941f390a6237c43195a72d6e3b920c5c04703150706148804710de1014b9e4131808e214c4378131248e0ce2098c29115c2011c7ba8b8b14b630dc5308d95141a019c0988da51a362a9a098cd1b1691011e03381c102621c9c12886db008d04c65218adb05222b841c580671486070442981f315b21b44b0282dd19821dd4a1593df14c2298c52d8a6714f62b2c4c78a23186e2434647813103a23d347a88cf115a6131426185eb0bca2e149e882c711ed09e61c58a6114de351443a810d0c4e1e0208fc11f222507060338a4305222b8411a8acb0382074642986391c2e15ec4fb80cf271e574a0e0c29115c2019c521823515960e2c42981c10c2a192c327942f2cb619946fd941915b6297421541c195c208d456582dd10a621bc0678bb115b62a5c3e796e5244a2b643b886db080608943cb87691bda3832086ce93097e248a039c30d0d92298452d8a0d131e365461b844f05ce3334749900a80cf0184568406385361d1a030c07300c2214c8d0806303820184141806700c607040e8406780c60704030828300c60704607810d00c20a442c580a315a6188403981c119062b84215806718ae2b2a11dc223243d0706429806100e6237c67d81c0841700f42ab86812aa908160058fb683a301841488ae110de47dc413407380c2214c03988e31f460702039cab100e6018c2c580a315ae2b4c364856d0c42255c43b8acf14c2115c60341c180c651720c2cac3158104ee4298fb480e7018c030829115c21a6c4298d2f15a618840398e3f030a392456d813b0382296c61b8f350cca2b6466b847d116504ee031806110a638fc14181851c923304393869b00e634bc56986210db6074409d8709159605fc4048ab0838337bc4c6418580c601844298e3f05061a6c0398d2f15a618841488ae12b8e04ec0c28a612de221ca0c2c0610d36018c039885305222b846978ad31c7e0a0cae3813b030a199466b847d1b2a317a0c2c6211ea22b6c5368c611bde206c545413b90a638fc14886db03a20bec5c68bc2821b2a342e68b1680c7162c62c886f00c20a4409d827d10a638fc2c5818500e22b6c5ea87250bc2188475280632c6221cc6f78771131a0434256406380c20a44429813b1c7e162c0388bd515c221bc13e81851d4a2b6c3928621156229844c781c11bd62ec45318a2313c215b45668a7b00c629a42cf817f089a1c2c38786db0ee2353466787c08383312c52d418b90de0ce20c2c853191a0caa09dc061289a04ea0bec1c1038607ac142894a8277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c29e8adb060a2b7cb9e817f05223c3c56a4047802a2c7c56b807b00be01c4396835915b63ae436492bf0b5a1854542844d1a7e2b7a008c3f100be01c4430801500221c9c3968e8315ae2b6c0238ad507d2013456f401187e2017c0388861002a214c0088a070e3e2b6c0238ad500e622fc57087cf054628bc61b90bf15a632046f4407395b62b3c56a8549279a2a5c1f88adf11da0e2c02b8ad30c3635145318a671c0a243457482991c622514087878b026e2e92008ca9705ba01c402f801510a62b5c0088adf214610443b88de315b6231c46f872b15c201cc56a4071802a214c0388868802308bc39b805f152e2b5c0c6822f15b60a7445f8ae111aa2b549e680150f9e42443b88011217e127c56940118d921f3c5378a71141a25946ca8e050dde075c65f880b089a0044747405f802a214c7d191af19f6218c5668a971562028c567872b20ee2b6c56b843908222b7c33580151cde028c567885320ee2b5c3648cfb156246bc54b818d1f462b34431872b15b6017c56580cb212e28dc78987711322221c5ba8bbd184a212461340a380be2b5400a88531f4633ec55891af10ce0c2c43180a315be39bc5698a97159a08bc56d829d091e1cdc7f38ad91a9a1b441518a31145e28ec4cd8925186e243485f8a5715422b2c332981106ea0f141e383fd026e02b482986ff110d02b630a8e6b046221943a9834b0be5028e247805f15aa00544298cfb156246bc54b8fa3159a218c43780a30e3e2b6cb728ad90db602b4448811f01062b2a056c71f15b62a5c5668ae10b0e2b4c30d8d45120a298c1e18e0517ce2ba2051c48f00be2b5400a885310c633ec55891af152e3e8c5668ad70e6e3e140518ae100ae1bd419c8aca81472b5c00a885310c633ec5588fa3159a46bc54b90a30ee2123c39b8f8500be2b544488073a06e2b2c2bc8e6900e62b4c0458401173626d2039c61b00e5017e4298cfb15623e8c0238acc802b214c00a8867015a2b5c568806115be08bc56d827115aa214c46b88bf159a2b84051805f0f9e1b2456992ef1fe62b3c2b690bf17aa29bc5368a7114ea2a5c5068d950c46266c702890d053a42649dd86ef197232fc2f885ef2092202c3c481cb0a3210d40728fe2815b00544298a07159e017e568806108550056568806115be09c456a8853015a22fc00a8ad720ee3df200acad100c22b7c05688bf01460ccc566822f15b60cd454b829d04e20cb4558830b10a6063400a8acb06ea0e343b888a8802b1b9c568806115be02b445f8335045e3714568806115be08bc56d8335152e0cb4558818d015a22fc0518ad30ada09c49778333159a0a741858ad5012a123c36480c100be1bbc5088a131416242c4b48a31103e167c0eb87c500ca0054403904912261e245d2405f831a0a74229845901c6258c4d681d7002a244448a88f51076017c4c88993177a567c48d80e5026e0e2407940e388b2114c50586912b3e105a060c6c9031a0b1c0da91ad12c6282c6578db70dd902b656880a315a615b4030827125de0ccc5668adf045e0cd454b832d15620c2c5708ff3085e2b3c1168ad7031a02b406083870712038c175859b15a2018456f822f066a0cb4051842f159e08b456b81ad0d9e2a5c558818d03161bba0d6c30b065a2ac45708335152e2b440308adf045e09c419980a31fe610bc567822d15ae063405692ef15a615b456d8acd01820e1c1c480e305d620ec8ca818b22c21bbc366841683172b4c568806104e22b7c1178adb15aa282461b90be81c720ec16382e3232a167c4f192bc81832ac454b8ad100c22b7c117822d15ae063441d8adb04e22b544fe82ef058e42fc0c6856d14de29b45069281209a266c8b087890de502b6568806104e2028c56f898b186e038a038c335152e0ccc566832d1562214c431807115be02b402b80c111da0a0430a818b15ae0b6c201418b86662b341968ab1071621dc630805715c215ec19a90371596062c04d8ad88183015c57088df15b6104456b811f03a22b2a056c32d15620ccc5668047066a2a5c1968ab106662b340388adf01822b6c2088ad7053a2b4c1c5830b15aa186c43b8a6114c6259470281ad176e00440568cef02fe075a0d6cacd152e2b6c14e8acf054635846a68771177e4ff2038c85310c6490c153807103590a9e32183f2835b214c431822f065a2ac41998acd066a2a5c56b8439083206b4429886311060dcc19a8a97065a2ac40c6938315c2490c1859053089a4a0453780e2835b214c9c18ae124863fcc569832d15620ccc5668335152e08bc56b843915b6063456a830b111a39ac61281ad1d7242fc15386c914da2b2c333821d058627649d1443995b62b646a69514883315e44fa4071818201c43d087b718ce4be403c8bfe80e3214c9c180c1066a01c4429938315c23fcc0608adb06662b5419a832d114635341519033145d103606785ab0b4e060c03c84710dbe43ca140c85310c60ccc02b857b083216ac2d383f315be23b414080cf0f7611c45fa428180ae0cd41968ad71f0a100c140902887e715ec2d58057066a0ccc196830b10a608bc0bd866313ea0dcc5ed81831cd2578c1f9840d196627f2217c86f085709c4a11407180e233142378810854f08bc56d885326f24e0c558915715c1038e11788e6818308bc56f8f05152e2b4c429936710d2218c71a8acd0616) (ReplayFast.packedGroup 6 0x1e64674432d8f321b6c3b48dff0ece43b4aa043278dc64d7218cc97b0dfa5b0a189cfb718310c36424892908e21a32171c07b2c710b6e36e8938857719ac43f82ba857b223415dccdb043a39aa153c8b717ba2eea151c7e711821e6c6b88383116e527c1d3884317ba3d9214cc2c911f50a46631839d1b1e23141ed9395111239ac32a8657049e17a2140c8c510aa4eac9d388b884ff2314803827d918a544a13dc9ed1f6d09c61cb82d1060e0c0c19181aa845f2154467822f1cbe1fbc93d422f919e215493e84d081bb195c06e422d843a398a0ebcf7525f507462af9184839b0a74821818d093638c20e5c47d1bf9013675c934d009906b6394827e83173ae49a6804882f73e340c1417990b2292c505959f14a22f3470289251bea1dcc934874b100e1f441368cfd23b105c64958edc827723947738b3482630adc2094129822e09bc83a41238abe1c84417411fa9ee1b446669237243a3aaa062c223043a031401e84cf251a164a04bc8dd18824a6c210814b012d046e15b83230841044646e8b9f1822276c12c8d28821f192c015884512d6169c28081cc81e701ec190884d29d20ea450140e59d7231a402440e3832e0bfc5fd40cb829a1be46e48c01189a153400e40c18d92333468240ad97e6260a051c2b7289d026e466833881231ca40b8408b86223252041c00119fd01d61ed8e3c80e72cc402b8b5080e30b5cb26406795ba0186b768ad080bf44643af836e80b30c8c15d40538dbe4cf2028c129264d013675c85a70b5611acbaa40499d72046a023c99f059a114200ad38b10aa22f43b483610af21da43b393bf02f2440c23480530b85004e312830c8023011c56f807100262b841488ad500ae2b4c56b8015152e004453d804926a22ac40c68f0f15b65324763404980262b841488ad5008e2b7c0388015152e2b5c0088a7b02463b1a023c01315c20a4456a8015152e01c4023801114f6214c11788bf15b6219c1858aa10cca01345668337053a04e4024854f298e2b2c6a6835522f636144d8888b147228ec30a8a05121a3d741bb9134809b004c57088bf008e2a8472f869700ce200c4298867061608bc148807115ae005454b80111b1e01443f093ef06aa2ac4af188b7187a09ec1b98425249e222a009c015152e01c456b801315be08bc56d827115aa22440268ad3217e29bc6ca947914ea24345398a051fe6011c0088a7b00b21854735823100be2b3403091351e863d7402483cd1ef60e24558405f80262b7c1178adb04e22b54448804d15a642fc5378a0d00e22b5c0238015152e214ca5f805115b237d45584059802609c456f8891002a214c02c80511ab240a202cc01315be08bc56d827115aa22440268ad3217e29d44868a711c0a1f3c00a8a97002229ec5668d851aaa3d0a026c01315be08bc56d87cf00e22b5c0238015152e0044429807502f62b340268de908d6215c5588337212221a43b8808a809b0134009c85300be01c4437964f11be3274008804700b20f9c009405990a6017c038886f2c9e237c64e804700220ee41a8401390a6017c038886f2c9e237c64e8acf008e219c185801315ae224400a8a970d92004453d8acd0276059402c857d0dc246a45658deb27aa5af47088c7113fe1f8c5308a67022228344868d5b0631016602f807110de593c008804710a6237c64e80590cca27ec6fd4059802a01c4566805f10de593c00880470276214c46f886700264f5402c405f80e2011c437964f00262b5c00a8a97002229ec4298ad500be2b3c3958d7510d22b34573833702ca132c039805980b22b2a039c62f1fb101c60398ae100e2011c00a8a970022214c2bc80910e3e2b6c3e7809b1ace46a40418acd15ce56cc7088deb053a4ac2041c047013601c4008801500e6020c5678a7b10a6468415e409b80e22b7c048871f15b6011c008801500e6020c1a886150af22b8442990892b8e11a42568ad92596026a048c04700220054038807301062b3c53d885310d2024419b8c5b057902460238011002a01c4039808301222cbc5358d3506a2495c238885310d20c2c5708a9714f60c9c56680a3034e449418395f7026a0dcc5658deb15b24acc4848adb0272305456a40a380220054023807100e6020c5678a7b285e0af2048c85310d215e484485ad05fa1a1a041c01910a61c94503846f04fa12d419b8579090e54b44bd85da80e7011c008801500320a440398acf0e4a11bca648ebc80e70a4402fc05f15a901c60238011002a0064033886f04e208bc5cb8bb680cf21bc026c271009901865668ae1002a2a5c0088a7b159637acac68f54809b00441f5401590a6005456a827105221014437973d19ba5b540988ab0802b1a6c026801500c2011c2bc8adf0022214c7418731191a2ac4048805700ce42ac23781e917b100561988853002a21a2030cacf00bf0044189405580b6176a026c04d008f2b440088a7b00c209c42fc40158e5a1c9c42983311c52283cb9e401190a6017c0388861008e2ac40088acd141e3bbc47080150e4e5cf200ac853002a011c5588011159a177c02f88e11dde2b840388861141e5cf411a8acb00aa1b6c041405580be01c44308853008e2ac40088acd1dde2384507973d140e2b3c2ef8ad515b62b8456f8ad900aa2ddc569404780be01c4430801510a601ec7678b1f15a62b5c02385fb0e56)) (q (ReplayFast.packedGroup 6 0x2c22033cfb708710046008806689370044b9a448b802226aa23bc0112e4d11ce0088b6284d3004413442a980220aa222ec0110ef1116e0088e0e88af0044b1d444f8022524221ec0111b550cfe008833e8827004447443e180222aaa1dcc01116850ebe0088b0687570044477438d80222d5219dc01106750cf6008833c86cb00445ad4361802223aa1abc01116c10cc600888f0861f004458c42a380222ca2124c0111589091e008873a83c70044399417180222d320aac0110e6904260088738820f282c82e85a680af065cbd340499d72003c02440158022055408381090fce091c1ab801506620d84799401586ae1f9c0aa8247064e4ee419c82a7049205c4083810900ae0054370909518dd015e02b8c7f05a22f2442a8bd7007a22f48fe866501720a8c22789f119320c3a00ac7e702aa091c19393b90d2a00542958e02802b1f9c0848155048e0d5c1248057020e196434a83272772215400a8ed50b7a1224298974d08ee144c1d082d12bee0c0cbc081e3106501260248e9b0b590d865e483271006062c3fd803c86af00441538107021205c41f8973515be33fc02b8ad318c209d65588ced15a9091e1538107021205c413a8adf00220fc4b9a824700ae2b4c30d801107e25cd46434247968a091c67f427582120d5c13a8ad486af041c56f4275821205c412482a700ae2b4c1878a4b18c2186c63896eb021205c41f88249054e015c569830f1496318430d8c71066209d453e433184920554084801526b621b4a8f850d16750c3e1f896012ef22b5443695ea8547015c5698e5f0546088c8fe83730ed602e443b84bb1dc617ca124c01110aa0554083810902e20fc400a87e700ae2b4c124803b006e4284939830f117a1994198822319b61da43b5837310961b8425d84df23fa00ac6f680b9009606ac1c6952b18fe0c2c2f989f112f23264532885910ee2d82198c171020e042402b8ad315be0cc430d8ad486630a9c35a8aca861f0044124803b02aa1f9c01b927321422154084805707c257b4b3186e11e52137c28184ff2a0222ac2de90531f6e420a124c855020e04240b887e700ae397c45e830f04922f5c01e812715be16f42bc8c7f054e1ad4b754249802205540b883f1002a1f9c24485310a561ce43b588330492297a187c7e702aa05c41f8830f064e215472f88bd279617fa187ce5f2772380a123cc6100ae2b4c92c8c2f15d6091c55e4155802205543b88107021205c400a833115ba5de402b8ad315be0c3c5308c99141a0d5ca8f844d0ea90d5e00883f127c10cc6084801115aa432453d430fa5f63adc57541558f3a3b9408480150fce0a9c5e48339103a2094411830f17ae00f40aa894b0446212c37080c906e10c3e00888550d2a0c3c2bc94031bf616f4799910309162fc47db430f9db612244f68a2c82ab1f9c5e48855020e042402b8bd7007a428445e82230512159c3b7817d088610f42df8154854f004456e42a39cbe22ac76141078fce0a8c460879b263635c408383af054e3102083c8c126360c3c3cd82a30fce015c08383b704a609341d594410dc234b4a3b430f8f36230415187e724a22224942917f054f0a9c28194268573104c9ad4171845e2b3209cc01129962b7200ac01502132334416401582721b6c3f387990ece115c02b8855127e230400a8473021200ec01b8f29214205561dc8eda82131f9c3cc84570db61d9c084885500ae397c45e81551e522f8a0aac8550fce22f43cc84570db61d9c084822f2135042642a8bc9064e088c01e93b91cbe116a00ac7990fce1b6c42a893f118208bc3b3845700ae0ae445e9661002a0f8c193836506ae0d8401e815527724e2c26c8531099e170c32c81712866042200ac8550fce0ae445e96610f321b6c3b3845724a61c243868721002a59fa15cc7990fce1b6c3b380570d2a3ca41f58721171109d62ea8f968273004436d87e70f321d9c02b8b4308ba2a3c42a822f127e2c1c460813916c23e0c24d827510661c84799427580221e643f386db10aa24fc4608b61045e2c1c22b82750492397c15c88bd06620f0c5629585061e27fa24dc05709fe14a4414849a88bb1b6c3f387990ece115c22e84738e42015c117847309fe14a424dc60709bd11ce419827504920ae400b84b709721224794445d80222d0c36d87e70f321d9c02b8b190f2617145948579077227bc2988ed488b713642988fb70b85115e3cc885088a33f0c42c8a4b124a1d345538b49236e2b02227c05715a62cac63f84328883113499f408597620212062c769018a1d9a21cc06b2d7510be46686c088570c745494419a49624ec6214413aa3e1434171937529ce0e84a25441180b601e4633888d0b4a203c43e44059252222a201ca6d21390bde95c8b1684c749d4997848704c630620f3c2f70b3905b60b685ba81ab079c06a44018bb208321f9d0b70e390fa67db936881af2a6c06b8b0287cf14ec29786bc85f72ec43b082fa878f08741b4836d10962ec4b7a8b9b0886129a1e2c511262d0f063b38b7d09a63c7c01643b98b4e3c8428885030ecd0e3626f8f290a0616ba1c3cf0d23fd0e0e08383c080e31b8c0384377874238621acd34503b90d464bd8332809b39ac026417b82f62ffa1a5d2a127450cde18891be866b1f34bba40ed831a46dc4d782e701da1e1a199c5af0dd211c438294ee8663) (ReplayFast.packedGroup 6 0x3492251c48b002e0c2c24d814d1a26049c24384890b6a3edc01e8cb727de0aaca858ae103fe0664251964f11ba1b0a35ac4d70916126c35a8a4724422ccc31b46c791b60adc93b87b11952310412844c3819a18421c1c639072242aa18ac2dd062a130a1abc7290afe11bc15388371c5d07a6543872908de414c30a85bb109643944bd80530dba012c2f3887908fa12242bf974d0b7a19941c1877d10221b1c1ab82a70f1a499465587290b7611bc4088e2f0afe179c02990e50e5216ec36e974d0b7a21e42448a8708de2044829861500b61d1417293ef18a2397c2f08f6f055614440f4870f083e05fc1b98cc88f1b2a1c39485bb0d8e43944bd846f1022014c2f386dd10f211f4829861515b60d5c3898a1718c21e266f78ad886af0d5c5638a911a2e0c5c8e8477dac0a22545378a6d1b2a3184b8d8dc72cd20dccae0836a870715fc2f3805321ca1ca42dd86dd2e9a16f43328a8712f611bc82986150706581444a8a6d18c255b43bdc357087232b21c1ca870bce014c87287290b761b74ba6887908fa012c237881112f6212c829805b0e8a0e0c3bd8c5115c11dee394826905ca2ac42f0802b0a2237b409c82290e1e578c0bf82eb13ba26445ab8b5d179a36ea1c1ca8700a6439439485bb0dba25ec025884b00b611bc8298771054e06b4387838302fe126c55882292bc627923bcd54b091a158c01e93270b81148e00793250a46084c994476f9fd606ea1eac3d52a5d1d9601580270cc11d862468cd305b616b40d3933a8eb318ec31f802c8eab17a448c8b3482632394098474b91ca19e49f247478c7a4d8239dd74d0b791ce62af8df28e6f30042ae955487731994306430f911a07b42d742a385460c3c1dc4735aa3e11a493a85792a3e4afc28685e12d9203ec0cf80668e670c0c18381a5067d1cc639184008dbf57045d944018dbe3992135c26b08011cb636e84690e0d1cae494872a8e071c8c381471f8c2a1caa381c1a519d20c6438747018c921c7a34ac57908de414c15f8f1f1252143c01585e08ac311c4afb8703034e1582272c07b27160c64871421f90aa087c6ef81eb1092296210fc58310aa0b944558e5f0d2a1394380821f0a451c069dc93d31d463a44b5d80c9005a4edc216427ba552390c20a81eb0052462a0f5d3b904f616f20dfc33910aa0b94a2c81bf23524ee438082bf0e4220549c881eb179200a400483708e5738cc84f83ea8e4f12ec305472581f600240cd871f8c8e00b20b6d3c12a1a05b238bc03702da17e2385c67b0b0200f22e2c889110e191c620430f8b8a0c3a092c12501b51c162d586f787221bf437b85a68dfb182cad686108def40e472098070c191bd66da891a8de72c145868b028dd33afc59344ad90aa15e425646d78906270c4e388f7037224b2256c803048639a45eb949f009a1ea415e42858da2485c3ee42838da21f6c61641f1850607c44564283850a0a0c3d783f4888716e425680cf0886197ca1740479496011c52446cd8e521c3a262c49b10b1129e383870d0e5227ca03fcdbb19d6285c6ca8a0b1336249451986ed0e962fbc5279049100e13147d9815b00fd092655e82490a26171c2e884a68d6b135c733848a8d5f15e420346a7891623441ee82ab0d3b0c2c8dc84d68d332db41534691858a1d6227ac80709ea202a347c1490c7e1af2130c3910c72182a03fc26100fd072600f81c880df15e403743c18dc20f020f4c72903d1188e32686228c0f009c303468d80561fa2062c32701890cce698833282c31dd40b0429f918a0a7a2c3c8c50b0d197e0138a5c8bc3178432f468b8bc21a62330c5e10cc1196e2f0865a8013178400440d98bc2036232cc5e10cb1138e2f084e289bf178426f44e58bc2139206dc5e101b518463088ad28c17182c569460d8c1a2b4a343d5d315a519fe8838ad28c83190456946458c8a2b4a324c64915a5180e3018ad2818f031c56940cd819a2b4a069c0d315a5190e3218ad28c8f191c569467b8d1e2b4a33cc67f15a5199e33d8ad28cc719e4569463f8c7e2b4a31ec63d15a518ee31d8ad28c7318e456944db89b62b4a2c0c68b15a513362668ad289bb137456944d589aa2b4a2bed29315a5111e2c08ad284671424223407f846601fa1e0c57d078119761948d088c5f1b845c6460597121812316c7c928a1098e0af826283d307a41b3462390fe21022ccc8e50b3118762be861c8c2f00a479d4569967215a2188c31119e9184e46c8d388c1f19447e6460784b65012033d3b900cd078639181e0866724a419945ff864a268204cc311013117ee75c89b48bf34bc44a145f18a12394a2f5c3a3119117a646e8d5687771ca41dd45df864641922d9c02b0b65176634a8fc881970c9406545d38dc231ba0f7c6db03dd1736168877c8b93233c36b45bb8af2507a2cec5791e8d164e4688ec08b0f0eb46b4457b9d0e36622b3c85514f1153646e865c8a93231466345439096505a29ec7292bad14ee19190128a631b7c5c3452b87ae404216bd5b506ad090e32a81d281bb0b5c06e40e9848603a209ac7a50269148e36f885a8a3359541b245139f360922280d493071913ae7fc838c89a33c940b844cf9ee60f82261cf8907c1130623189e6896b489c57c44af8c1e2b4a255c61315a5129e55c8c29156d129686a8abc893f30a4237857f0d5d10e656383570622))) (q (q (ReplayFast.packedGroup 6 0x5bfc56f83c30ffe02c408a41fd8eb215f40d1c4db0cce182a08ac2a709ae126c0a6805d00162b3c558848b0616172c5688579080e1274570802b2abe528c5658001080502c615384d70936053456f83c300162b3c3ff805d0dce2ac418b848b038e0c2c33281170b962b442bc840715c21274118802b0346557c1b994a304b60934af18acb05b60f3c0b08ad92cbe045430a86390b4a376c33880b114c2296c01a891d1f6e263c4cc895512e624d40ab8193041e350c17641158d7a158c29483e70ed501ae1cc839b2651017615384d70936072c0a6805d091601ac46e938705620aac731807e80d70454035973c83970a9c005970e80d70a9c0058acf2dfe01ac56f82a700ba002c56792e9221d01ae153811515b6017456b800b159e135c558848b09360c2c43785d115aa053446886a7270e108c14583db00d60e04565411580ba002c56782a709ae122c24d830b056e513cb7f40b389aa182a02ec2a715ae2ac426b848b09360dcc02e80b315b60adc36481db15aa02640a688e5078607f4570813b15be072c30a823310ee4cd4a518a5b0fca578c5658c371332364444c834f022a17b48fc41cb91ca053455881cb0cca52b20e5c3c3113201fc53683d7039504ee4728c4107620e74654916d0aba5b1ca8096b9027507f626b849b029a1a9ca0493ef0aae0a3c21740b380ba002c3ff81e280bb0dcc0058acf054e2b5c24d805d15b607f456f973d0f0a02cc2c68ad90ba20bc456a41fd80162b3c153849b188207f48b696fe83fb002c56782a709ae126c2e585d115a22b54829814d11ba552202ec00b159e0a9c26b849b091601743638c410aba5bfa02ec48b09360adc1538ab109ae0c2c56f81db15aa02640a688e500ba0f0c9f795c115c2035656580d5000229b4bf1889883b7002c567816b8ba20a9a06ac3730c2a17a47438adf06c620c2059ce8915bd01feaa586be80d7002c56782a715be1e1443a8a631c0a17444068ad50a7e552c361400b80160a9c05984d700d62b5406a848b093601fc56b87291162440203fcad5054e1b9cb9e8c410b8e090c568400b854e135c0358ad52202076c22681fd054e135c245806b15aa02cc56d849b0016051c06a8ae10f9e05ac56b86c92e7a005c247858b02e6414c1218ad906aa190c2b28d8900fd076e05980d5054e135c0358ad515b6126c005814715c21f3c0b5973d03b62b5a0fec2a709ae122c0358ad50016005c24481fd096214b42e0809d21c644020fec0b301aa0a9c26b806b15aa2b6c24d800b028e2b843e7816b2e7a2b5c22681db83b605cc56c83552f622ee43518e7283b70a9c26b806b2ef105ae26b848b002e126c29e8729077600b425c8509213e4402005c0b301aa07f4b9e816b054e135c245801709360c2c0ed80b7001608148298e6b0462557c1e1827c840b4d5c102427d95ae0a9c0598adb01aa2b843e784d700d62b54247849b0b1605cc8298ad906aa190c8ad8669285a29bc5368a710e8628344cd89251c0a09b41ac400b86160a9c26b848b002e02dc24d81db016603540fe973d15ae05ac56d8ae104fa00b4aaf83c3001605cc2d28ad906aa352c710400b801611e213ec46b08be4d5c7db41fd82d60a9c26b848b002e126c1858729077641140ed939b2a4505ae15384d700d62b5424d848b14024402059c49b09160a9c26b830b00d61cbc31b8017056e08040b580b283b318dc39782b703b102ce56a8017054e171c56889d70165072e0008aca81ab0a9c26b848b002e126c18580d5056e1cbc31b88cf0496345410092bb146a32dc0b592b702a61eac0d740d585ca0a9c26b806b15aa122c00b848f1562126c1858adb01aa2b7c30d85c715a20d5c2ce8ad705561e149708f0f0d922984531817f030e0b7c6ca8e0503ee4f443e881b30ae615d42408cba81ab126c15384d701aa051c56d806b15aa122c24781fd15ae09f45688d8f15b20d540e588c50b3a090c15583dd1bc9072e3658ad105ca2b543e381cb00fd09f62e382a683fb051c00b853d0e5209f41dd802d0a1212e206ac2a700d62b5488080d50916126c185859d04860aac1ee8c41083d0356172806b15aa2b6c2458017091e2ac424d830b15be03542c58a0106ae076c56b878525c229845318a5b011e16744018a0d1c0a288c4c3825f05560f74642959f2776107c0bf81872a1607dc0ee8fb7083a4aec56c86e11759035656a9101054d01ae2458017054e126c185814d0d6a01ac05b80d50ab2025c0fe8ae111a21a7421182b10206528c1df41fd854e01ac2a986b501aa122c00b849b1a260534185889103fa023c01e82ab094507f624580170936344c153806b0aa60c2c35a80d50ab2025ca9181bd2e7a13047db406b89ae1ad406a848b002e126c689814d061607f4570806b0d020aac0de84271f6e2374b2784c1890e1302340d54b002e053405b8dc30d86041446e81c52e7a014c9ab41fd89ae126c353940927f501ae00b814d016e128c15885b52c9e1ca45e084b703fa12e40168199087601aa2dac8dd1cc61b12251c1ff084e1ca446e964e81ab0c2c24580170936053405b8d13024e128c3af8c17096e12c42da8ae10e521a04aa5964f196e0aac46e954901a91d7e245849b061615642a9803d27de0aac5708cb701ab07fc0fb87290ebe593c46e80d48b6b005c6e184b7096204142d287290016) (ReplayFast.packedGroup 6 0x10bc23b8379054a0a9c01b819d0c9a414c22689c11bd61d8c27444778432374c2fc8008885f19348298243005a15e433186f71ba6182c6878ba71c8110162028479075510b61e7826884b710bc9b0419d9a6247ea01bc0371cd61954494819d0f52096c25a8476876720fc2fa425b806e39ac0ce87a90a9e24a403686550cae190c32683ab08ee01ec12d801d0966547c962910508ea51241d99359011e211c21644b385a2533c10e85b30bf2013c06c84df08790ece37094871eca510426c9756833b00dc494864d054e0a941d9951b08ee547c226819d10b2292c50585d1037912467268490876700dc49486550cae39ac321864d054e0a9423b807b2a3e11d41d98ad510b237ac5248c3718a62b821d9c2d12bee0ecc2d94477806e19341f543e7860e066c18381a108ed00de01b911100fa223488583e6806f00dc97484b28923067459f8b11168236ec248875688af19a4aee409795d635046fc403b88ae325485c9078806f0a9c152857909660de42d3844d09822704153935b098215e42d385f700fa0de400d82a5111a0f1492e8167001a10ec12c825500de211c22781e303f60714bcf803b006e199404b94a4898317dc03e94ae89674d6c1f5449580f612ca21fd30722210c368bf83a31a621ed4238830d092a16ba1f3c5b10b5610fc92e42f5860e0c0c0cb833e829f0bd40f685790b4e039488286e30ece395ca4b814f07cd12d6a8f910508ea10ecbd5856689633cdc723830689471e6c612854f110639ac1688d01089e367423b44819ed6377a22fc80312062f5c72f94a686a3117c8bf4155911615e442a818b02aa0cfc7974155aa360552199c9291a62285419983510bd601f463394ef111a11c424a44798f5624a469894ef06660d44446802900560bfc7b6445f84860faa21ed48728ed10be445840b99520eaa201c8d90c2d0ece38b80d886cb039401642a58272539c109425b8766280a129c4b5075d084e34c8b6f075d08060a686f883ef19a465641f58e1a05fc61841bd96260bdc9dd419d967e303459e419596021bcc3754039807214da0aac57910aa090c131816722fe0684183809f82aa027a0b3c7bd0845055634188030486159446288550af206540aa843d0ffa06f40ce81f504b6220c0b341f580162ac402d8697100643ac1538213159506f6007917f1e5d06561218855032a08048bf81a104c61ff42438f3103ea0c0204fc0270486230c40188c10aca21542bc85bd013e065443694352a6e4c5204fc2a7118221542bc85bd0b72121cba682431186200c2b288c5013e4cbc8bf819b089d027e0aa88550af216f42dc84872e9a009c02d82e51562126c1be8213011e027c2ce80090972102c2268456832b009c42a857904a608042de837d2e9a005c2ce80a1032a06f415281f684a7121c30e80171e61084e16290152196292c1ba86091416035a100ce5f10aa15e4152842f042606720b3c5790486108c14f880305ca427c2d38d6f0b562234a77844d08c2016c1b9949f1562137c20182010936059c22b42018af2090c21185ab0b4e1184172880309be100c446825304ae0934a4f94ef1ade221c84f8027053e0ebc1b282011595100e42a85792ee2100c39d420182e22ac423088550af20e346cb83e1085e16f42dc95b906fa12840508200885f21542bc8e5f1156229ca05819d833a35b2211c02d1cd616ac081888c88071a5c72f88032f564e64939804c879f314c1c88643079e100c6208899112e199430584d52c09100e201889886db18445f0836c8807314c332864307221834274925b22210f3e321839111220eac66a83bf910e222c12d860b17fa18321ddc4db0c1503d62ab800d17623d9c5f8822501ea0e6c299913b0d810ec631d875918020ad43cf93e9085107e60fb81f90e5e006a1b1d2752972003a1acc84b0dc61b8471d435789aa1db21a2c0cd062e3d9c343431789ba1b843b341cb8e46072a176c4d52f590b7e15583ed04f90aae42586e10d0e0dba147c8dd02d645b47808559188109f610e96f52b82180c5d7425189b65702125c2b1073208748cc4205af0a4ab401e857d0cf2182a0fec4db0cbe4ab40fe41db806619d20ecc7d70fa9072e396840103060d120b5c8dd270e223c1588e6282771d9c70084d50059024604881e8822b07643ad40d58dd61bc43678241193d017615b8ca911b6017204cc14d0f72237403f87bd0a1616d204bc50b0ac501fe158825b270d01761d882508017126c245830b054e135c0058acf00ba01fc56d82b70e46025c57088cf049602643d587ad02a60f7401e816b0b322b5204cc8cf056e4adc77c8c42812f076c153809715be122c02e807f15b61c8c24d82b71562135c1858ad501320534472944f02620f0ca5180d4812f2244245807f15b6126c15b800b159e0a9c55884d7061605ac56a8099029a04eca27407f854e002c56796ff054e135c24d814d00162b3c3ff807f15c2172c3578ad080ff01fc04b8ca0816300b4066860c812f025c56f82a709ae126c0a6800b159e0174558848b061629b400085cb15962b442bc806b093a557c29595c12a96058456c84430cbe14d48ed4097854e135c24d814d00162b3c3ff805d11ba172c568864d20a6287436284712a0901fe15384d70916126c18583c30162072c0a688dd012e109c32882ab00fd02c60058acf054e)) (q (ReplayFast.packedGroup 6 0x16ac081809f048600dc026860d0172564c0258b67018e1b8c10d840b2bc637aca2083730f8a2b2c8168e74820715e40818ae082ab226444a83c30f8a0af2081c2a7020629bc64c80370989040e0aa82530cd20674121949f009a00dc629889507861f1479a82bb05c6040a129c04d15a905560ce804d006e190c12982e320a605542d542e3993616aca4f80790815094e321866b07561e6c446824d293d06762bc8ae1054e01341298037009a067417a849b017e0b8c1998ae5192a35ca199c037009a067417a849b017e174417140bf893619a45128aff167a2bac55e811906ea21645258a4914aa262461b890d069e434c1fc80bf0bda49c48408fa485eb06743218bff20a6441437e42e395fe4074575419d95c20a9c171804d0cd60eac3cd819d006e126c17a8fef0cd621646568a490f8a30dc193889902f60f0c44182ba861b061c6da42e3854e00dc24d8c9505c63cd217ac04d07d50b8e0268fef033b2b840268643033a19ec38582f505c60a9a17ac6430cd6088c1d5843d0f361354a5042e3806e126c321819d0cca523208cc11915fd0a9688c933b180509de37084d30ecd093626a8611032b0d14069948683073d3c55b414f819a319a026c04d1186043e2bc88550d061202026c64d009a043c0a788d90abe1b140a48ca9110d053e087804d029e0654153414f8c9a2ffc8298461030601e4121802d0af2053c5c986e304361db43b483ed09be198c30694972b25053e3358c9b13ea5282087c14f054e013432680370af22ffc8298079032a44445c9810f1cb20edc12681e3019e1b6c3b683ed09be158c33186bd2ae618320f1d105258a1db20cac64d17fe016c01b800b03c6578c0ca81e31bd600dc135c00b1871078e326804d20a611342bc8037001601bc56c8adb24d22b5a0e6c663033b0e44886860a821f1934888949f0af205ec112810f1cd101be2d3840d08e21bfca50404d8c9a01bc02688d90abe406c36280ff09f90136153806f006e002c32685f700b644640ce804d2bc61ab453781952bc6002cad9908d212606be86583751595067601b909f20a6118422682430af2002c4e0819d1bd630e20ced49f1762059c89b888c82072ffc026d119033a040c1d29381009906768889355004e01320aad11906f101be037814f8af2184a092c391077d01be153864d024a053c2bc85f70b4e01bc88586db0f42033c2388103005a09343b683ed09bd01be02d801b006e0cec0059601149629445248a0b195e38144b38c3700de0dcc081938128ce078c13b8ab105de536c56b406f806e15e42d3801b0676002c888888d0ee24974006843b035e01bc42381e304ee2ac40aa8b0b16a22c745af81cd155d055684e82350cca2b2c2e088d32865053e01b800b0c9a053c2bc85f700b6169c238815506e6527caf18deb2c02432c52497bd159105560a780370bee44640aa8deb006e578c2fb805b00161d8c274819595922c2cabd8af682ab19342bc85a708e2033c6018bb1009e54343bc414f8c9a58045258a0b0af2169c2268ad715b20d547a24125806e0492097c391020603e41bc85ae824b0e4432685f70cc64464306403b84d62fba01bc03722fe19549ad803a82332d1c1e48aea81b7463c5af403b80760d4401b403b807600dc8bf8655076a230c6c39294807700dc8bf824307d600dc8bf8243006e00ec74b917f0f4e195418683b50746053c2fb403b806e45fc121803b07d5027e1c88704807700dc8bf8403006e0e8c6f5917f0caa0c341b982a7054a3f0c2bc85a7089a141c570803b09d219945378a750d7a2834486812f07f2065201bc037013e153c0ce807b01b60b940aa8e6b0caa01b443f85ad08c217642ce84df2f55036e0ce803702be027c03d83070a9e055432686431cd6195c32a806d0756066c2d684b308c23edcb5d812501b6170408c8c1a833b05544948e6b006e0b8c04f81550a9e21fc6128037001e1b840ce885504c64e2a0cec09f02aa153c49486430c9a0a9c15283ab094637ac42c8a49186e2b54629914882ab10fc04fc037033a546c199809f00f6057c9ac81551cd601b40cd85ad08c21b949c5415582be01ec24a888d0d1a1ef204fc09f033a0ccca8d8037096a0552171c3e704b3211c131415584b222340aa85ae84b3213417a8eb882ab11ac23084790f79027e0ce92e90666546c1728037091e0a9c15282dd0b16055430a8e6b0caa01b41188fc31006215404f856504c6213c24094c70cca1dc412c844f060221640e384451496003c505899b02ae134437686eb032225544de8fb30bde15d42b988fe82ab06741998155006d096e5808b4b154a386c6c2419d806e096c03d815f033a0b8c9ac840521fa05fc23b864300da16b422684c115aa2b847e196ad18a513061e18ea11bd511de9ad825b806e096c0ce840508ee12d6735806d0b5a118423cd27507cd11de12d8bfe86f3184481c860c833b19340ce818b0b5616c4a58846b296e35e212dc03706f2096c3218477054e0a9423c9607192a115a23ccd370b4a190c03e8243005a15e416880dd1b3a2764227800f0e5e121c3fe855509c600f42258ee9108637ea23bc2a7054a09a4b0281f715a9096e1bc807d054e0a9412d86f710b2292461b82a908af115cb8e8b3e885f19a4bcf440b9116102c446437980fa00dc121802d0c9a414c0c5846124ea) (q (ReplayFast.packedGroup 6 0x114c24181bb12be271a099d6051f8604cc5808abf093637646198cad194a292c5288a4d192224947028bcd12da1d342d490f50e2904ceb02815509362ad40bc88590ada04ca0aac69b02aa29bc64c84c482ab581444b8cf1079a126c61992690a3a11645ca414f8f921dcc3bb915b19e22e841e6880b0a3a2e52032ccaf14162d4c5a58aa90efe1b2c0c6847b10761bbc8ca80652481035e22d80d7075e0e340b8862d07c1035e80a8f8f009a292c5288a49141632bc7028c3701ae2c0c5a48ac1154e591418891b7031a4584229883d0d9e105c17540d7924a282c3e4835f100e035c14d8ba108f600c209bc3552c0a2b6c1538fc315b22b5c1d182d1026e456c5378a0d19321bb442c817f2bf104de1d182d107863a841018d1d1442283464c8c0510b205fc5b54133949629445248a0b124a1a7c7028c370fee00c2026c04d164903e64ea80f8825f0b441d19361045a0d2a045c63d01161354a7741258cfe183208cd167101503e63c3854b24c22032070c0cd26a903760d28246812f1b6c3d081fd0c7a025c10284d5293d02e6331863d088e022c30684d5019a527c88840978c7a2232045c6630c7a017e223860a807700ec15340558a963faa026cebf16462ae4365849b10b235f45258a511492063c0c389251c0a30dc018403b8bc6001c5684037829e1d1a018cd8122b61f2497a81170075001e1538acd000e013401880371562126c872805b2bc606ba026c04d2e1d00c601b80311562126c003805f08de022c3d085a308de43ec0bf8ab110b2295c04b88a1149632bc67382c300aa0baa045c579000e00c402f8a57006e126c0458e6b0cae1954441949515622154872880308be2f5c16184110549022e855800680bf001c01b80310936022c02f40978db61e8419391df1d7239ac04b405f84a600c4a4a80370936001c02f80b910923ae42d080dd03322234123949f08e21c1a05cc037009a001c24d803104a6017ca4a8ab105ca02e458b8b151bb229445e681251b76195406e847d10aa0fac76a831309c63f1205cc5d104a5017ea4a8341156217443b88b17162a37646b586d10eae292c5288547124a38145e685a900be1cfa045c5790db6295ca4a8ab1012e39ac04591df048e228416c40978db61e844468373293e11c42d7805b03e9022e36d87a105ca39ac32a821d0cbe597c1f6846909bd017e3b88c670e9a037c9fc4031806e01340038031156a2c2c0458ae301c2017c5438af8811701340188aff000e295c1d587ab00be2be46148b9c80bf00c402692268063001c026803700621eac02f808b08de37fc61483f510920c3c44d90371371022e02f8097006201340459683006e126c6498037009a001c05c8669210902e624d8a2515d60dd407088590e46292c5248caf186e0b9c22b817f1945022e02f8097000e00c43d58037009a126c3738643072222341b98e59011621645258a5114aa03e46578989179a243458e8af72cba340c5c18133038e1c8c2d3817f194604bc1bc8b59005a02e4142828304620d4c493815b240903e601b805f0c860e4400380310f56223472c8a49186e03e4332867b0e165774a4386db0ed2085c21140f98722183430580f91a9d022e01b805f000e00c43d58643111a39641c88097009a2d1c57581190b4e0384045889708d25c1c85c907f21e6199407c860c80bf001c01887ab006e04dc6ff8c2907ea212c8728243150e27cc02f413784a6403401b8007093600c409b825310b2292461b87ab0cd2226444a81dd07861f1436d81552e5e1da4700949f074e0d6c0de41dd84a604dc0268ead0a0106f67b68eeb0e462eca0b3c2c7053104de00380310f56190c1c88125911a53c4a4f4097800e00c43d58037009a0922018c037009a126c0038269075600c47f38a5703d25814558823515d632b40fb866515e60492018c037009a126c00386e70b1609a41d58fe714ae04dc1e48167058a0dd40188097085a29bc5368a75131e26244868b8305d248342ea8d93069a1a4c0ad81930082255449b8068812f325404b4167806e0134252413795d62bbc57887c903ee32b432186650249001e153800715ad02fe2e88482800f2b340b380372bc6013424d80bf15620b942c580070e7a21645258caf13120cdc56a86c9133e15d42b981dd1595001e2bc8167006e578c026849b017e2ac47e18ad5041a21645258caf066e0b942b985750b1629544868acb06ea2e0c51b82e9030e36d400388fd12de25fc4df8935026e0a8456c85d1037904de09b8eb4841b3f0c5bf41dd86ea2e0c86581871b6a23d44b7892f041e17546a141bd90b229447028a4b124a36a40c3818f0b1649a43b9844d1f660cd42d6875100b655ec10641678af2059a0bdcfb71bbd059e15380bf10aa05ec1218803293e2f5c0b3866b095a39a4453819d9e1a380c243808482cf090ca4f880310aa5254172816709c6117c5d88461090e08aa0bdc037009a126c05f949515620b942c5885914962944505899b124a38145e6819d07d605ec7e1850109221fdc2e88fe9162e0bdc0de86ed066a061c0ee419d809a592a0bdc8550cd639a44fa817b1cd6195c32a8883043a0f1c0f18bd70ba617ea081d56f0ced031e1c48786817f2b842bc82a7006e126c64a8037009a040c06380bf1ead031e06380370936040c64a91ba818f0674321905308c2) (ReplayFast.packedGroup 6 0x35047268abd0fee2fbc6bb815b0061010e0708011000a010c04c80e1002221645248c3715aa0464008800502e65de208cc005073a3cb411c8f27172643f440b85cd27820f0cae0872518a60aac1f64099800a038400880990087002c04680431db50266008809910b2292461b90bf15a903fe223870b017103b60b9800481c30044069cad50baa29ea05ec6150c1902ee26e84aa81730eec30680d30079029e223860b0c1a440cb804099814e00141ce8099222203842be40a7800a0e743248647172600b410e82b129c60b7a04cc005073a223488884c309ba136c3ae8bb12b82473a045c00b10b2292461b80990c86022a04cc011012f3fbc84e408b87222ffc84e91190771020607b800480232b840028d07002101560408004802300145cf800511ba581402a801100162b6c42c8a511492381461b8061029a2b6465680970cca45b435f40118022015400288dd01160182040c32505e5004602a8fc3000a029c00588591496282c05c809901020a3c1b9839d030a578c0088ad08173015403040a780aa001446e83ad064602040538e630c0e3042053c9db0009025e3e48d8122b619941e186c3084a14fc146408b864a05341794081800a02640b540558c9a001446e916b110e31042bc83c48013360462786650e4d001e5cf8005854e001c00288c305ca002442a8683299a16149d58481070e4ee408e860f10ba003435f84df1cc63a1cbb84009800a230c00488550d0653342c292d3010212049d283e527964ee408e85c1001a1b0c2af848c8013001446182e52516215434194cd0b0a0154874848117ae4ee42978f8b0fea286c0a48e631d0e00246e94055aa6e2f22026d2751d460c12002c2a7000a001e003977880771d3c8054011995e163c4cf4005854e00140088055011652dc3cd88d925161b6c6118887007639640268e628117001402a94b7000e4a2caf1808b15ae22bc568408b8016324a01dc8d9263605a442e401195c200140088deb007636e202ac8d90c7a111c33183be809b095c1f6876d22d2137a01dd4b7001500de3328f348043034c33c860c80234a2c002c2a7000a37ac02680112e862b840058ca480230134002803b004200dc36d87a1000e1ca420080b91946287c3838e59110607b423190f301fe004400b87d8809b00ec0108005006e37ac0f7872904262b846528ada806f00146f5804d006e09ac570404d9bd62b841098c38806f00ec01080051bd619f409c8d18800b008401d80050f421b6c0978055292e0e1c04580970f4200dc8858ea91cc6194c9dc94cf108e0f1a01bc6db293e0e9c23688bb00123ac2002c03b0042001400580a70425001657080050076123c34d8adb159a581442c8a51149238145e68c371ea22b6454b8c5f29ee456c7f5829d0a4a0f3427a8b94800b2b845668adb038e00dc34d800715a221645288a49179a30dc7a88ad918be1cfc8ad852519e20f3483a8b690ada001402640b9911a358c38440378076008424783a3006e0b445708acd2c0a2b6c42c8ca5149629445c08ad91c160f341e58925179a1b446dd8203124e1d4c21a8bd0814f0b441d180070e5219f40d2873320b231ec9e0950d009e322c4d4841d007a07ec09385c1094214c4359870e81171b6c3d087291b4e09ca02ac6db0f42477c3b48e63094e029c885404d90b2292461b8cf115b22ac44938167295100de31e82d1074600dc3a3836b2a1a1acc3da8c8b009e003427084ae80473a4c25f8cf116d100861538acd00420c6c0268ad706162b6c01d848f0d36001c570800b0d322b4402a8b9301161f3c364856d004656cc5658a6f14da29c453a8a0d1b2a25dc4cd8e05121a32fc65c82cd0c3e072405d80b90ce602f421940bb8ce2147c2f740b9859a0b2c5b486d7052a10d406d80bb0765008e16883a326c203b41804021959a2b840108adb1bd63292010cae1009a02e401d8adb091e1a6c56b800710b2292461b8a4b141633c45c08e9312462754493895b14a22f3470287cf15a21b2465c856d004600844cf40f987f608f41fc40239246035c01180f881db0684731405582725a9434c4021818e008402a40db89ea046206bcb8512462e943c384592775031e0b181ba80cb21645258caf1416248c0768b69268a031c90c404d800e00ec02682a715c2019406b8b4b2e46126c65240d7891e1a6c06b8afb20da2c0c58286f309362ad457186cb1afa30cc42c8cad24d2061c28d8a4909e2114c17c854a81af2b44b0280db01ae2bba06dc0db091e1dcc0aa40db95e2581406bc49b2915019656b848f0d36019457d906d16062c143798ae32b6629bc5368a71141a32644928e051aa635dc42c8c4f17de201440385170412081c2a581cf12410196247869b15a22b6c56c82dd0f921dcc0328a6f14da29c45068c99124a38146a98d772646313c5f788050b52145c0ad822680cb1f24ad9404d95c200ec247869b000e04dc7e19605009a0a9c37986e906ba126c0328ad910b2292c5248c3714a22f347028cad112e053c67883cd038e1c546669075124e2da42b68a3f000a059a032c2a710b2292461b8a51179a292cb028fc31696019406d889708f64bf40e38ccd079a2da2026c007007604dc1a0848f15b60a9c06b81c72c0a3f0c026813316062d24560849b1bb235f46868a4b14a2061c5058e05179a09b43758cbf0fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x282c6308925186e4eec4f5887517da225c1a189ce81db01b4a17864b0f3e0ad407693e925aa521a077c06d297a03b62af862900d9036e3c586251b81035e41790ed0ecd027632280fe810b0274a564069810a00f200fc01f03120a5c7fa82ef07fa0b2409e894700d101964728ff72a9500ee07780f105dd001e0a58006801300241534023970a076428e90a480130014004802300762c845918b2b164e2614172861b0016375a01dc02301da5792011cad1000a002406d8023169e2afc5a58b012c22126c6ea88590c66188431a8a4b14a2292464c82e500e631847028bcd186e08fcb8992fd00c61a845d28ccd0a3a4a7c4ac86d50edd008e00480db0d36008c1728ab1093621645258c61013e18847308dd71609008e0028bb5093621645258a51149232645e68c37004600eca9d8f15161500ee6308949160a2d7c80f86c9199a204a011c005176a126c42c8a4b1416292461b8a51179a11ecb928b5d16ca035c3bd8d0d112e1b2497e8ccd079a41d40328023038e00ea06dc0db01da002c0028b4f05ca18846e082f11ee903b6005800901b6027c17286211bae2b6a06dc00901c100ce0198d8b01b50386002973c81af001442c8a4b1416292461b8a51179a32bcb928b5d16ca225c83588952b3e4d0c08b85252826035a004c2a72ef2002415340bd81062b2a045c0df1dae0e4c7728663088e37540ca80bc801300245684043872643346ea400995ae002400a8fc305ca15b44668ab1008601fc7ba83390016578c5658ef70702166c3484043800a002400a808b1eea0b94310855f1f8615b44668ab10b9e1a0c19c927f0d861d946948043148e050c83196790831010e0218a7c811700142af800905ca233400a8ab116ae0384341833924fe1b0c57a8101058a173c330808b152214345568017181103860028ab10872172418a40a5819a3b940ca400980122b5a049c4470cc6157c93f86bd0c1a2394a5a40098012178a03fc0052de50026558807f013e2b840498859149629445248c6108f62f3461b894925ee002480f9343123e25740dd8c3508fa488454b409f800a2b7a049c49b062a291c91086371666399a01dc0050d922ab4b8b803a80ff2ac4005807f305a21645258a5114923264630847b179a30dc4a492f70012173c53b86c9199a407c9a1891f1026257453f81bb1aba39fa03fc0050e3101b62af927f0d8a1ac4aa5405d8b2e1baa02ac8e51e3a0adc73f87711dca1f14a43813f0e91010e1c093f52e9100260c68fb91496282c6308caf08f6252497b91e91076245c8ca8292800f0e6c02a4005800a024c68382a70126001ca5b8008800f0a9c021807f000d010e021800501262e7c036805d152e2b5c049928b15b2002c5588ad12bc6022a049c2a701260014631800881270a9c002809300df01bc719409381260a9a04cc707286e1c3a049c007000a318cbbc408b8ada06343658a3c80db001446d806c80ff318c002405d800a010c63180050086236c045805d022a01fc76d808b000a010c46d805d022a01fc151408b9c6601fe00280430116318c03f408b800a053402e832f0ea901fe02180050a9a517a036c5c50f6632a43808d1e80ab57042124043854e00260028043000e0eb40048c13269e398c12a85931a0e044432988c51c3e38f442a86830b0a34ac9d2852f27f63dfc4a085c28087010c0028009000e161c9a788c505ca01b432d810100aa38ca036c007000a0024609934f1cd6095403683ad118a21542408e5f0d2e0f74bb64043800a0024003858718264d3c46282e50646010c045865b005a01fc303408b800a0024003934f118a304c191857b07ba0f7c01e83db075a077c5b98105109645bcace8e711ec63c3445a4043800a304c9a785490c45001e0028009000e341c13f9778800f00240218007000a2314049404380120014bbc829f01163f0c5588043062a231442a8579161e0f142408c410f7a397c4458255049e0f74144857b084a1f1419e80a5183211f48e8408b81160022021c005001223140219779000e024e71e88550d0616141ef8d2b090217049d28f8b27720534049408b85020012021c009000a23140878009000a363c14895e31f86002c56a88591496267c2b595eb000a363c14f8e71118a2154401824327de120475d87bc80630c9474c4011881256840b7930e80132b84004804300622584008800500df023476d40318116440404c8643001200c4021809f0c860e4403740318c860014018910b188211c426a912e81330264005808b0b8e3b140fb409980160264217808a813303b4021408b80222b52021c011008638ca040c6db04fa136c32f404380120044395808a80631b6c3d080051d0a03da004c00900222cf40708005006202347dd400981c200440028031011a3b6c040800501c200c404683ad00120044204817f15aa010c5378a0d0ba2140417b8d7680873d443348042810300140708031011a00440408eda80630024008800b10b2292461b8ad500623d4433491010087190c04f403180222b5488080ed01c1002656d8ad701c200440028009011a5ddc76d40098086002c008834110b2292c505892514a238145248c37006202648808005073a00443218391079e223400483c30ba239c41b68b150b4e35fc2308bb117d5026642c8a4b141624945288e05149230dc6d08031967e) (ReplayFast.packedGroup 6 0x40dc004408390b229445248bcd186e047a004c19907e22b2c004806710b2292461b8a51179a140408f84ce8013002456a8199192a19a43cc86db18a62254b9783c30f8a380406281a905b63db45d8839b06d5019e2bc846f0e42439402985bb28ae3c7c9c784bd1096122436f8604807300e409f8199036a12940cc8039027e06d403381bd01ed019e0cc8039027e06d4b418199007204fc0da8083159606bc56a81b508e211a406b857900ce1dc43dd81c90cd253b45368f3480cf06d4238846917621c8c2009181056600b4064806707d5035e5d885790e461b6c3cc80d703c21004a4380c92e821e0a0dac72308de427c3a287bb035a42cc0168c0903ca5a4a01cc039157a43540cc849f0a2500e601c81990e4603dc0da846f037b174407541b580a617540894039807206640da847108d206f41f541c9819a19141bc41bd865e06f40e0c7230f76078420083e8837b01e40a38bff039606ee30a91e2836b066401c81af8e460fac029c57910223c7c2a84039833206bc029857f093e1c8c2dd909f0e8a43942f386dd0f760df443c81ad0b7a00e401695c10c82254434541af835e020cb9941af9caa15fc24f819d070226e20cec5db06ce016c30a8fce82cf21549d5881f17ae4e640b3419980020a9a002c0050ec906560028734831f00142f0418d800a19820c3c0050cb106160028baa8307001416b4181800a17fa0bcc00508e505de0028c3e82e700146914171800a3c520b7c005275905ae0028dcc82d300147084153800a054a0b3c00508b9058e0028dec82b700144c24155800a436a0a4c005082504fe0028360827b00141984113800a2a42083c005165503de0028b4481d7001458d40c7800a2ab2004c57900120294ae08581020d02fe7548eb9100602fc9cc819c817f2f24300408b8c72098405c84dd09aa088c0454055800a2d3c75b8b3c807721646568dc11496179467c402591ca03da004c14f014a528c5d7836b043a2ec401684dd0c8a1842000cad7013e01540128001156200242c5803b01d62d0201dc2e510b2292c63092e115b50096000801515620b9402a80090b162164525809f18c23dd475b8d47167d0006070800100aa2b840028859149230dc5288bcd1496318450586c9004a2b1c55e8ab5026e4cb477980c0804b027c3ff802510b2292c6578c611db20e4c57f8dd5006a063401d402590b2292c63086c9141604dc5248c3714a22f3464c80c1004a2bfc1e69254804b21645258c610d92282c09b8a49186e29445e680c1265a2b32000c09f15622b8442c8a4b00021b245058c61026e292461b8a51179a266c65780550012162c80f8ccd26862b5476c80c11236247c0128901122e19bc499895b138a25cc4e888991d56084408980c7027a04fc2bb81bb186a10dc05f413f8ae6186c26485f2827b20fc4d7813d2c11031e004805510b2292c50586c918c204dc000901f149230dc5288bcd199a4d0c56a8ed9018219bc44c85790786246c4e2895b07e2267c1618167027e05240e380c7186a11fc7f893bb1eea0554af14149858600242bc88990786578c0a48155814a4d7c0a7c6410f3a09320a4cf75236e475209fc61b0df504f60c6818118563ff421888f4825f02941b5950d2b821c2c083c4db09550156004858b0d3601541728ab1020e04f442c8a4b14163184657809f1dae03ac4a48b0517161e3c48d82d5061a04ba09ec10700120154558869b0b16234404f88550d0605dc67f800101d62bc2097cadb0f0a3a32083c055119a043c00440f9829a0cbc73384e727de50242ab93fa80ab015407040eb8d9221645258c611292282c3c28dd71d1a321443a84f7030e03c437a84c681172ec47114055813e022c004805515c221645248c3714961ffc0e3869b0b16041c1c88639006a2ad40008d4715c62c0c01080a50c1a1844332866709ba226401e8bb1047500d642c8a49186e29445e693431496407c3648a0b18c204dc52a890d006a48ac1e691e7174603e201ac6c9199a4d0c0608035071e26040758dd4820f21645248c3714a22f3436493431496407c5058c61026e0434566405595c2041c04588e5013e002407b86c910b2292c5058c61026e292461b8a51179a333402a82b711ca04cc09e8ed71a0a042c339948711320f0c09f812f2bce18c42ae82232946336a09fce671e922b9209ec13310b201545598119030504de3c8887504821bb2099c859149230dc5288bcd149604cc1c289a68267318448786c9199a407c6828fbd247904be772864f02960e6c03294108233239408c41278abe39fc6c185be8233070410094a2820f027c7ba80090af2370442c8615020e292a07bc6390cc6287493f80a68117022c57040ef82120452045c09f01ee2ac40708859149631844a48a55121a292461b8a51179a000400480ef02322a6454d808b071617f4060411998c232bc505818d05aa2b32077c859149631844a48a0b149230dc5288bcd0d36162c47286c9199a407c08c948701de042408a87711dca3704602887501be43440c382e1148904666308949021605143428d050d7e3b5c31c411591ca521c41788310aae21aa086c859149230dc086891702230e3c4d340ef91ca03ba07bc09f0d3600242c580f71eea3f0c42c91b71496351c55340f79eea2b245608a9527ae21646868cad08a2292c52481b7036a)) (q (ReplayFast.packedGroup 6 0x58465283c3022e022c5684117994a1f3c65688591496318408b408b8cc6111c0458ad8822f045c89f8b9125ee2e9208bc117134627e40ed83d2820f1f3c6528cad0ce60f4c98c81b700663acc24b871a820b00840d1803c81d7009c10e87a51e960f1a05fc91f123625540c98ffd11f502ce22380b2815f027c56a80af09160fc40758ab105ca186c06b8dd507020dcc6e087750ee22b2c1ed85d115b25de405f8ace81d740dc5708ad501ae122c42c87cf194a29445248cad1c0a30dc336866f0d464c644d240d7800a2b6a057cad50016000400285c70ba22b440488ace813318840d8887281072bb46688aea80f317442808161162d00160058004805f31848a28ed3018100161538005013d007e2af81d1183e0474a314005800a007c46683390179007e0178183005e007c719406b8c362c8200fc02f000a0b940cc801f00b70064029c3eb0e424394237909f020a12e42ad818e803f00bc00f83eb033215e40028855156200541728acd21ca427c3a2838b22321eec0c7819d035a058c02d402f813e00bc00f800505ca40545258c6104ea2b32017c199005e03dc01b849f037900bebbc81990e46001442a801f002a15e424f805308e211a40e0802700f24ecc5ff861501f6321c5d8802e80b70b0c72a802fa71e08a200fc22f000900266798894800b0a9c5708005001254fc004800500d6020c03f88591496318482f8e6115a10026558819900d6020c37387ff0012027c42c8a4b149232646308caf186e3b5c566838b1a8a2e2c97e86150c4a09e45ff926d152e016c0c482ee801300240028199005e0452002c09f156200240cc81f10e42157c00f806b010600141c58085a45a2b42002c68502d62bec2e78a7f0286023c35e85c1000a021400b84a123c60262042cbc125b602ba00fcae1156203ac042806b01ae020c0048199013e007ca2f8859149230dc64c8119020e4bf413c8ad8823315e43cc948702320c9c30c932907825d0200fc69b012a04b400f86211bce405a096c579093a08c4566838b10b237545248625186e4bf408641198db6521c70040eb810a0024075811594f6175c5674107a2be29fa075c19922aa00be3918579005e014c325864f08d20702068c10d170a13e4277893d0f950216558800903320214b7681f115a1021604f81990012020c0358085012a07c406b869b003e21643108341149629445248c61179a30dc6a292dd15361dc408f898d0db60454a43882a803f2bec54f838b264637545258a4914aa18946578c37121a4bf4749801f021902160f887210abe071c910847d091200f412f8085013e2b442b68acd1cc22b645308a5b0da236544bb8c370e3a0b1c25f8e9316d102163cc94de80d7021406b8083001201ac1ec80fd020e60ba035c0850332002404180d7000e2c742db8b1d0af20464068806b285e0ad40d497be810b021406b8083001203ac1ec80fd28be041e342814511ca023caaa86bf025a157407d818c81fb1a140a288e50df21afc77f92d481d7021406b8009033204c4075810701d615e408c806b01a250bc15a81a901f904c604280d7001204c4a2f88e5029a082c157931f18760dcc91a4131801223940cc857900d60464068864f285e1eec15a8859149230dc0d4813b0d6e579c3e28897078604c20d4c8e5029a513c98f8425007a552c66c40d18af201ac4728bcf17fe00f4ae082af01a204c619e8420823315e403588e50e4604640d48bcf019e2ffcae08bb123910216004819901ae020c003c1af0e4223940428131000e00644e581b52946103cb494007810a07c4390855f11ca12dc5e08489031a00f41578006836b2394523814d263e552a098c08503e2239409882b71cfe06340a58f8b000d06be0a288e50abe307a0d4d42f056a193c3dd80bb107220c477c8f0703521adc95d82870036109ca4081fb067906a6a17805322421cb441c8ef91f6e1aa466985c082770cf421441158e423392064cc61186e243406492fa820f172c08340fd8bae044a042c55f11ca49bc35d814b2a961eec157873881070a9c5708ab1013e2164004808501ae03f40418ad106821a6c5258c6125ee29544868a49186e29445e689251e6a2b341c58b8b25fa17f48fc907515b2224c29085250da244e43c083f30ea5020e07e80d7001206643cc80a50db6198c223860d0956185431f875909ba04ec10e8bb10f8a0d2c1b8837307864cd404f4081953e020c59240398db61e6405281fd2b8200e475894870afa008431d80810eb103f606b808500120664062945f0cc623940a695550d7e15742ab8759294657042a240d7854e02f404f40c9a5d648dc93640bd817a2ac2062c8e50cc649fc062863f0f7501fe03f8106818b2394331927f0e720ad43ac40858012066431c81f107222ffc33180a7018a182c064849d2206448404285c0814f18e433180a6805f00bc3988b7881931eec07e9410818b18e4331839116f2029a05dc799022901a608f8a7680130a9c56a8009220100e60528eb10ed21d9c09d83170446136c1cd8068806f171c0834009854e2b8456a8039206e0024565819910b215e409f8a49186e02ecaf5857908de1c84872805328ae3c7c1be80370b7902ee19687c50fd6225444b86650cd20f0c05c814f014a4a7405d82fa80cf19140164009807206640048b472cba019c80640098072) (q (ReplayFast.packedGroup 6 0x2fe00582e51eea21646e08a4b0c36318457f81d715d5029e117800a805f274cb94400b813e2b84017800b014e2b2a005c00b1599029e42c83c91496292452a810718c230dc48692fb18e212fc05f935325d613ec4ba402f95c2029c0058deb159a00bc3738ca5022e2bc2053cae1014e1a6c06e80a7001637ac01786db0f32325433184470d3656cc7ab8c890f8a1f9418b87690ece41d426a84db021600f4a5982170eb2049401640dd801600bc373885914a229245e68c372bba03743688d5f246e333409440ddae32037457740a7aef200040178391014e002c08a800115ee2c2c7048615055104560058deb027e00bc3738859149230dc91b88970f8a0cb485a80dd822e2c0a005c00b013d016e0008579264a294c02d811d048d002e0058ae0814f0e0c31c92bf014d031609683ea80b70004238802b0db61e8c02d86a5011102ee00081a50d99016e0008c7301ba1c3201fc0010b7625ec872400b95962164005803f06fe2b6a01fc0010016016c42c8a4b18c200bc054803f018a006456892dd01761dc4a2f88e50e42157c39c8123096e0abc29c40bba8be1c840d780ba818b000419289cb22a900fe03780008017000402d8859149230dc5288bcd1c0a292c6308acb005e111c08a8663018a427456d8ad126a61f3c0b08ca522822e44279914315b22e947de86db1922145466692f510161b4c36a8771051623d4bd684dd09aa00fc60082d30f2a2d9c00540c5822a016c01780c522a90456000806f00b7000442c802f0af204f402d9325265200ac08e813302290476000846f213e04748724097800215e4992932900560ea40d388e50f760ad416d825d24ea1074b3b852312f612a4aa58bf70b4a2f3c2b794ac80b7292461b805b012d050e000909f0a221a5202dc001005e04cc054805a827b00bc099813b825a029c1f5413380020c944be41318f9e4c02096c00108de427c87280e9023b06ec254411982be0c8208bcca510b238245258a4914aa041c6308c37121a4bec91b92eb09f649b2083c3c923cd03260c5800080e700041918663011a49fc78e86070eb100be017809f00e637ac0838b5116020324576410795c2027c0398acb1bd600bc5688107159901ce56b8ae1022e00bc24c8acb15b61a6c42c8a4b203e04cc0398f750232517c000866311ca053419283b10d7d046600086631eea23942af81af00da1b0c059841b0761045e000802f00dd03265918ca510b238245258a4914aa479c31980c8820f0dec42c8e091496292452a91e70c66318461b890d121e42e46fc85fd166e0fda071ce09202d02ce3b88f75290e20d2039c8591496282c3648c61026e29246e0887527760e142638453122e16441ea402f813e2b840398859005e02cc0838aca816700045258a0b0af218e43318bff0b4e1134b94826101664414306868903164cbcac9819b04361b8c867407380e6027a065c0010342065ca178364810b000415b80cb064615e4960811b19c6157432583c501c605145e795e7257607e2039cae10af200bc0428073020f04cc56b40858002071c0c28af715da1ffc01a8ae310b2032c15b8a4b18c202142d38615285e370450c83a90ee256a2042c00110b2292c50582b706461b2422693bb0dde1dc47ba817f1e3a07e488281b3083a48e46864073838e00bc04280010af218e42d3844d257e198c42c8a4b149229545058c37121a041c03993bb0f0a09845af80932209041e2bc86390b4e113434d9729020e0dec85c85fd1bf20f241fb852704ce41d2083c0010af218e42d392bf0cc60984059910509ba039c04996fa810b00bc0c28085004a2b8a017c09f005e2b2a074c64103a500be5708ad710b2292c630890f149230dc5288bcd005e2b5206bc00100f64d6c32286410a7502f6320870b016502160c28af715da1ffc01a404385ba0002005c7590c190016678803280030a9c04f80431562041c1c580010016126c04282e48003027c005849b017a00040218ab1020e035c6ec8a4b18c250ac0028ad8817b578c55881070716002c24d8dd522563f42002c8550af200143418442800b002c0028063827a059a021c2a715c2041c06b809f156202f434d838b0016126c3e78dd900c632940218cad1baa292c52883cb0c6618d46308caf1c0a2f3448d8ba51fba2e2c4a98c910e263fac074903080870e2c005849b1bb2018c6ea8a4b14a2292452a8c61179a30dc48680430f162e2a083c00b1599010e1c585fd19e21f3c086804321a20a741604043821a4344021883d058e1c546668b68817b0a9c04f800515c2002c24d8ab115b621645258a4918c230dc89f909d15aa3b6433780bd19e22b32075c3991dc1036e05880db04a2197a06dc44701620e6407540b1888e198c3ac80b30161002e00582a6817f0f4491e40bda38e2e148a38ba480672e0406d89748017027c0058033156102be082808b843a1d62019c0af017a01d4045834101ae1a6c1f8803315c221645258c611dae44fc06d8859149230dc5288bcd12ce381454b8ba51346041a019c07500022b840e388591496318476b913f149230dc5288bcd1c0a32bc06d83410dce1a6c1f881610f9e32945c088950cca19cc56c89a5017e293498c8033029a1dc429f85cb0d7a092ca178ad0817f29ec4d281b904de02fc3698714811702bc05e82e501ae2b841a0869b07e2) (ReplayFast.packedGroup 6 0xc740b9404d800201cc070801d920e19f48aa4011953e0c7c5414009801600440048f76802300040048073011a0074005809f15c20164008830b009a091c0378001029a04d495486db006210548c3943a80df0004008806e80b30024039800b00b2012e025808480b30004008807302b6023407340118012002c0088f7680af15e4994404b815a209c18f882080230024005830b0096007402b81330021015e000814d1b910046000807315c20024025935b2a3e44142868c01258a027c56a80110812512403c404ba8fa0002004c0b500e6002c04880f3001201fca2f8073001602d404880f300120c2c0258711009b01cc47c816109d5012e00081a5055a0534025802b0f461c34283850d08ce150c35e804d2a96088402b404b80023004025884d26dd012e00081a518024dbc73692f324ea461c01685df0c5e5f5c72283ee801300040d2830b011a1ca42a08ae1013e4e4c9318ad100b2300436e86db2a5611b42ac804b2c0a02ec3b885051d0e184400486652d0103ce03980e081cf172c067c16f1639024605a807300160c2c07980e10122006c00081a5061201f42bc932900560ac41d483bd22f2039c0948175019e5cdc0a986b92abd03ce0798000818f173c0ad40b580e62b84005830b016a027c56a80e107d600040d287290a82016460088490db654ac236960501761dc4282851118da1bf205ac001016a241c03740b5800201cc0018ae102aa17440b740ad818e0c7c089407380e637ac570800b015a2dbc09c809f016a050e09c8b6f22aa035e00092210e5e197205ac00106420d1c483807b26b6547c42392750c3210ec2dc82b31406199434286ab0d5202cc65a40adaef20004005813916de02b4b8740a995120c7458040a388562c2a047c2b9000101ce04f800101ae2394005830b00e63ddc570808d029a007405a808f04160abc214842706e630041e1823312310216557831f152501ce00080d700160c2c054807301462b840428ad12a1204ae31082b711ca157c73f81af1e3a02cc3e2800923da19941e1857b24fd021600080a3056e23942bc9325019602140fc96c72e6e32dc00681450df2039a051c001029a399c051814302560fbc600855d11e62462039c0d700160c2c3318143004a517c47280728287000439b80a2828300048bc92bf0a1a547a06bc0010016035c7bb80e9811a5c3a06bc00100de15e4005830b01d20fac0c080d7257e01eca8f81410a1a3004073818f087651b46fd8cdf2d8e1a2a074c001056e15e4185872f15c2050c8bc80e90ab611ac1e287fd1066414c2d687c50c2a0d8c1b98fef1b8d050e12c8000803f007c43940339d2600ca028c05128bd04f631088712d19045e47c877509d504060008391209612a403385ae80d71884035408395b6375c56b4047805645e200fc16b0c420562005c09f003e011c00582e510b2292c6308acb15a24ffc566401f8106002c178801f0016011c17288591496318456886210f11007e00f80470a32002c041801f022a01460a688d10d06101c9fd91d728a9011e041801f0016040408b804710b2292c630813d000221546288579264a4ca401585690286378430a805102f1050e0008855188904f60008117120e007c080885914963184041935b00b618546f04047822e007c080808300160b94237813d10b2292c630815f008e050a0afc0010c2a50bc8258de0808f00045258c6108de42ac2d8856b0d4a01f43b891871b824bec58186270f8e1b440234143803e04040418117012204f442c8a511c0a2b8c54c826500b62bba09ec001022e11bc00f810115e22c1442c8e091496185463090ab25f61dc43524117803e040442c8a4b18c22b5c56d878502d221d2087d35b000104060058101010502de000807b064a05347b080b706420072080c8d1021d02fe83d8858810702fc0c180bf0106045c71940838106040405f8aff15d61c7c7044117817e0fac08b80838202007c00582e51b7e020a080c0bf02020faa094c00122de069419182db06c5040605f8e330202007c00582e5023b02440a1811c822f2164525800100160b946308eb70ee213b434a4101817e38cc1f5800b003e21645258a0b02022d0459e87851bae07549dd410198c20b9430d8c2f14320dcc00082e510aa15e413184b1109e3cf41ac818b03ce0c8c2d681ab08d6009c0c740bf813e002c05f81011db600040ca82e4820302fc071d77901bb0004237807b0bb616c475c86a51d0e0b4a05fc01f00160b9442c8a4b18c2020c08a8edb0002002c00f8859149631841728083022a0c9405f4083a54a020c30d8b4115fe115459e40bf800201ec9ad951f028218542868a19258a3c340bb40a780020ca4466855f0e5e488400b8d8d097210ec89694091e563c2a00fc09f0002037405380bf0016215407188cd0d06007c08085791bf64c9483187bb0ec24ca2080c00b014e037408380e381ba02fc1f58721007e38ca06ec1170202029c00580dd00160b945658ad10c42038a092c1951db5048ea9880008203000405380bf00161c8433e811703e2157c46682e50d06286ca9985f10202063208bc0bf0002002c17281952ef104560468000820f517c00fc683119a007a05fccff017e002c00a80a71eea0b946308acb1b824bec0b540bf801600540538f81017d037600088cd10aa1a0ca8f90691bf5)))) (q (q (ReplayFast.packedGroup 6 0xda018c00d0006026c018404380860352000c16d0001061615f800083071c0c000418189ca00020bcc4b1000105de1ac800082eb0d8c00041718e6600020b7c195000105a618c800082cf0ab400040e581ca000208dc11b0001059633e800082c7391c000415f84e200020adc583000105663fc800082a7241c000414da1ba00020a3c8170001051628780008287390c00041418ae2000209fc043059d030e0618000826b1734000413392f60002097d1a9000104a662a8000801f003c00041259d460002091d3250001047e6398000823350f40004115a7820002089d1790001043e8a58000821b14ec000410994820002083c377000104160218c9e81f75a7400040f98b660002079c043072903a6540800081cf340400040e3989a000206bd3730001034eafb800081a3113c00040bb808651ea05bc3a1000102d69558000815f3de400040ad9d3a0002053cdcb000101f603e800080f701ec000407780ee0002051c30100010256183800081230c0c000408d85a20002045c39f0001021e1cb800080ff0bfc000407985fa0002039c1a7000101760cf800080a306940004049832e0002023c3230001010619480008063000400682e50006009c16884e500d6007c0208b6f1b8237543b883730002000c16880270082003400a81bf05ca13940c385830672215400f8edb0e4209ec10f80a105a63eda013c003001a026c04f800d002a3dd4bbc800100f6007c00182d1011e2ffc5b787be801b027c001800d004e00c458e80470b96013c5964047804e5a0c018c001008e000c168800d00821b9c3ff8049009e007c5b78030809f000403d951f0af21274238960c8093011c013800d024a0002023c0010006009c168800d0082007c5b78859149230dc023804f0092225c3e2805103e65222028c6db1c0202c2024c69b16de21645248c3714a22f3400183c300922b6479a8acd159e0a0c043404980020b44052911d0161011e00f800d004e04fc76d800100060b44020801f00f6547c9ad85610c8a1eea020c001065206941568122804f2b84000801f001a19f45b7802701ba1b9c3ff803195a2004e0218859149230dc525899b18c2277c64c801f012a000c1a0856d0c424b749098245159a3a4c988803119121f7c936801309f213bc2cf91e500822292018c859149631849888a49186e3a4c96e9213048a15b431089df1336000c1a083cb097e0342013c02700060034000855f0e42198c223868f2532210ca22979d0059009e071800d813e011c02487110092007c018804716de21645248c3714a22f34525800d004e16246ea8dc1048a454c00f807320bd009e000801f16de21645258c61000601440138dd480a3007c001861500a22dbc42c8a4b14160172024c001003e00c40238b6f10b2292c630800d000601ec087800105a21854a178a19073e4494b4e821d0f2a4e8c1a5804908923efa027c0010c72124a023c031008e013c570801f16de21642c48a4b14a229246e08bcd186e2b5c00f8b6f1baa091456680739d2601fa027c0010062007c023800d00f600045b7800305a221645258c6117fe1854a17864f0c9628641cf821d06d24e8c2fc836f009e3efc06c84de80df0594265810c804f28641b980a5004e014600082d100a1011e0068031003e000c037800116de000c16888591496282c630807310ee28641b980a5008e54349e0857d015d01ce00082d10c2a0174028c0a5008e014202ecad71eea3f0c02e8ad0804f022c9e0400d80e63b6c0188073001a000403d800317fe547c286818f2bee11d40138236801b01cc76d8001006201cc00f813f00f600041c8800305a216ac2d686450c8211d4afb802d001a4c3cb4e8109230101ce018807300f25de203fc38f018101e600f8b6f000621645258c61000201ec5ff951f0c2a11ac50c83a1031e57dc01380fb26aa06aa039c0032ef201be000807b07224afc2d686450c82118401695f703361a1c2d94031813e000400182d100620c8403787110002000c1688321038e1ffc00f814320be00d48a9406f8002000c16880310642035a018c0311db60004001801f05a2023a02fc00105a2340405280470eb201462be8611020a13543e1404d8cc6017a023c001014a08949aa86e307421e741ab401f8002000c046977722a9002e5248c3714a22f340018341163a2a7408f8b1480130004223839705a204ba001c00b0006002409c401d820e38ca004c00b00062dbc000801d0006002c5b7800922aa0004004970f00f60d1c190801f29d216ac2d6927507fe280a00fc0010012027c7ba970f00f60d1ca7485ab0b5a280c30a844d06e65cac43d40098006027c0e3800905ca123c0238adb15ae1e14018869b009a007c5308a6314b628346ca8e0510aa1a0c56881eb0ada055c56580430f0a321436493bb0fa23f8422983d5159a253c4ea81910a9638e2026c119000100c60188000808f000400480a7006321b4bbc40038016000c7bb8031022a4552018c0010012023405b80e90001000e001803100c1000e0008003008e00c400480511db5011e00080030062002407c8eda806300c400080090af2034c46886831ec24c94023885e806300041a3807b0012002c185935b2a3e05042869275180214ec21d8409028e00c42b381e507ba107a004c00b00122dbc0058009009a04e202cc0a302e2) (ReplayFast.packedGroup 6 0x6e002973a8013000c043800d001e5de403288e50012009c002808d14963184439801b035e157ca43803d01661b0c07a8ba70836042200dc00f22a900260018009000a1854310806b1506239403685dc80273a4c060400f8026000c006808d0af2006c0918ee502fa00a430a8bff0b4e003c3718071044a46f403f93a28037000c00d8013001a001419580290c36189457f8b3d154601bc5a34029801a001419f832b000602346e08dd50ee20dcc0bb92a1274643f4068401b8af202340a780a5016e543408a80ff043a019a009c003001200340028f7707e20d0400986151b8237543b8801b09a200a43c780df0175006e07e801b01dd00a6002800307d6063c01585030a1a4ab40a2401b91ca03b2009c5790006169c5ff807d1dca003c7b38225026a521a007c0e5019200b410e81e2801b0014006800f05ca004c00d8f75027216246e0401b801a003c00982e5002a006c31080050a32173c09c8dd71511006e0068ad08027000c002808d010e011c09490590121003e0068005001e031c0b9400f801e00340e380050ffe04e400980052ace173c54980351511004e0028a8315f62cb40098b22801f00345688047000a003c719945f0b9e2a4c0958172801f0034568801b000a003c7e18f75001a001456b802910e629845068d950dd61134719812728bd00a6223800315a2011c0438005011a18543158ad511ca038c331804d0e96549c0a5860d007a4164266810c8037000c0068ad1008e021c002808d003600a4310856d10e6296c0708ae123ba2b54095945e8053000c00480e0804f0f5c11181468037003456880050ee2173c00d88271525006e7198f1d28bd003e2e78172801b003c001800d0036009c00281390af258046e08a4b0c2a282c017402790aa000c046938b0af20014370813902c643846e0401b90aa02349c582e5010e011c0ac822f015e04a40bb86e5090a036200bcb4b16a205845a4400d81c215e40078005002e00347e1801b004e04e401040279f8600145a88b491f8202a401d40219b82216430a8a4b0882169a00dcfc3002e003c2c581c7000a580409c8a4b1b822b5c630887501e2282c376813709ee0414480857702ba267a006c017001e071c0028003001a580409c8a4b149237045058c61186e1894313887500362d4458084bf1d264bf40a8401b9b82189c31286150af2274c0214017801e000c04681590226030c0bf80171f862b5c3768bbd01ca298c90d401780060234089879d002d003e00787ff1eea006c070400f9eea003c00dc003000a02342bc938b10aa1b8437181630036007c30c8c511a1e03e200fc01500c5006e087815e801f003c56d4013863a00d2007cf750ee2003c00280170271003e7ba80130ee2005c0018f750af221645288bcd01ce1dc40e38005011a2b3400d8b5115261b2400f8029004237541b985d5001e2d1a010c0290af23dd43b886150c362d1c04480e50b4e4414956401f800a2a4c016807d0c3227a200dc03515ad003e30c80cb0146000c046807902f2210c1a58225001e119426982771b06112a00bc5790006039c002808d010e011c15b81590226057c0bb8175237a1194269844b038a174c24395c10036046c79c81fe80273dd43b881c7000a000c0098b4b110a005c02c80351609005e1c8808d010e011c0ac8113021e057c0bb864102ea0bb495080b908ca3d7a009c39100060014046805f01ce053c05280b7022600b41b5807d0c8a1652006c391011a039c0a780a5016e00b4a86809c800b027c001800d0062005c002804f003e004c5b78dc110b218545258c6110ea0dcc2c4808d05ca198c2238021009a18340a486bf0a0a03340a1802d015601cc04a4013800600c400b804f02ca4552002c027000600c400b804f001a004c1238119277200140ad868302f5004e0018031002e013c006801f0ee20084013858916de37541b9808d000a21543419431253207ac0e18849028201740c295fb00ee5722002c003003e003401880170ee20084027802716de16246ea8ad1048a0014009403390b2292461b8032800b007c42c8a49186e2b34570838f1d260012009c00d002e1b9c0098b5e804f000c0068031002e1dc4027808d008201440b2814302ce035c38684672cfe049495681168043023417286630292008431d8759016e050c03989d901a64e8c050814d04321704386843b024900862238663011a013430680210d7e1aec06684ff0a5202dc0a1802d007a02ac039821501f6097200bc08f004e020c00b858900f5005e0138ad10b962b3c047802701061624568803101aa1a0c42a801703d601240ab856d001a21cc5308a0d14b6261c5318e051b2a2b6c020889100621a6c001834115ae1b2413693bb0fa24f44229813f008a535404c84bb0206042c06e8ad90f8e56fc74a97ce81bb3c345f84083801a023c013801f0db2188406e8b6f01050376013800d01ee0d543b880310006035434180dc81ef003447c878522a5037642a8041002e07ac19387f11e1a2f5c0908eb081ab0034070408f801a0b94070407b803e2dbc6e040378c8219140698073005900c6bbc8031003e0034001815300f603740b78bff21c62dbc12386450c2a05a46e08771023d00c6bbc8027803e0034001808d00f6023c5ff8b6f0c2a020a006c003001a026c01880f700060234013800d0302)) (q (ReplayFast.packedGroup 5 0xc0568009000e001402d800b823a0faa004c00900162b4400086db000a000c046800d0446003c05b8171254201f48c3400f8db61e8c1ab400b8006000406d800a801b000c07f86151b821dc40008005025a02f401b92570201002e0008005018a38ca003c0070013173c0028a7a800f001c000800500062b44005800d00320cfc00780090af2048c02b400f805601cc05a400d8002001409d400b80a21c8c0c1889d0f7601f40694009800a014a003c8590002000c1f880ad0016001c2e78008800f001c000400b8002216400180ad07e2001c00880090bae002c390803e8013292461b8a51179a00140018341152601a45454007800a000c0048e3328be001c01c40098db61e640028dff012e0faa000c09f00120b94006800500060234000800f1eea3f0c7bb80bf10b237041b98a4b14a218845058e0515a2004c068817f0dda096a009c00d001e000c00482e51eea00147bb8dc10c3601d456a400f80020024172800d000a003c009832b10b2292c5288c611c0a2f3400a8dc11d6e18840b58b2715062c8c54f87d10bae2dea00ac0050a321e14014401380060014046808702520f6c82c80eb1d52057a007c00d0012003c0018005011a4e2c00f86e10dc6314419f80e8801f000c046808707b63aa40758eb9035621540bc400180120b940068005000600547ba8f771b82000404d806a8003002400a8f75001a00140018f7710b2292c630887506e6282c1728fc3011a08bc068817f00021bb46878c5100a900260068003068200247ba8fc3001e005c00d80bf1b8221640788a4b14a229245058c61124a38145e68c37026e1bac27b8ba501e6245c4e480212c0a3d44274801306920f341e58bed00462d4a010caaf16be5fec5ac401b800a012a007c021001e00247ba800d005a0fc400892df003500860048fc31eea00340028579004a2d440428020804b15e400780091f863dd400680051eee00845a48fc10075003e0048f75001a003c0124011800a000c1a0801101022cb2012c0051c66517c04986151eee3702007c39100123f0c7ba800d000a0094195800f0c72024c0e64025872200247e18f75001a00147bb8025001f001401084d0801300140048173018e0024006800f0af200140b98003011a17542eb8155019e048c044802b0116087419f93a306d205dc08395ec801f00242bc8003010e00140b9808d0baa175c0aa80cf02460224075821d2b820dbc6878ba68013003c0048027005b0034002832b0b1237546e0824510b2292c5248c3714a22f34ab3838f0052004cc174029800a1d02013c003014a009c058808b043a0452013c005001e38ca004c00d0012) (q (ReplayFast.packedGroup 3 0x3e0048005000e002c00e400d8016002400180070002001404686db001a05c482c935510aa4ee4097400d8012001c00296011496318400582e506e634ca005c009000a04e40018007000202349c5857902d204cc2d7899502e10026001800700ea5de40028001000602b400380091eee0b9403a800a801308bc003c09f000e001409c80070002001400180ad1eed001e0068009000e21645288bcd1c0a292c4928c6100060d04b338b5916be32ac6e088750e7e34747a693011d910036003800915b2058456d400995c200240038859149230dc0068a511c0a292c6308adb159a044467881310065003600280610002) (ReplayFast.packedGroup 1 0x2a7013e000c00382e500020014046800900160034007960114963184008837302e2416405383e317ae50cc7198ba728bd004643b813d10e9))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h64 h91 h107 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z3759,Z1003,Z1003⟩,Z1615,Z2309⟩,⟨⟨(R Z469 u66 66),Z3199,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4020,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1752 51),(R u107 Z2413 107)⟩,⟨⟨(R u70 Z674 70),Z3327,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1317 u122 122),Z4095,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨Z847,Z3550,Z847,Z847⟩,Z1488,(R u121 (R u107 Z2102 107) 121),Z2761⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2898,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1043,Z3805,Z1043,Z1043⟩,Z1635,Z2335⟩,⟨⟨Z556,Z3242,Z556,Z556⟩,⟨(R Z1186 u8 8),Z4039,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1829,Z2439⟩,⟨⟨(R u71 Z723 71),Z3380,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1400 u27 27),Z4115,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1973 7),Z2685⟩,⟨⟨Z882,Z3602,Z882,Z882⟩,Z1513,Z2148,Z2784⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3837,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),Z2360⟩,⟨⟨(R Z601 u5 5),Z3292,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1215 u72 72),Z4058,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1860,Z2485⟩,⟨⟨Z771,Z3446,Z771,Z771⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,Z2017,Z2704⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z3642,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1533,(R (R u107 Z2221 107) u108 108),Z2804⟩⟩,⟨⟨⟨Z433,Z3096,Z433,Z433⟩,⟨(R u7 Z1113 7),Z3876,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2380⟩,⟨⟨(R u6 Z635 6),Z3308,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1274,(R (R Z4076 u27 27) u91 91),Z1274,Z1274⟩,(R Z1901 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z804 1),Z3508,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1465,Z4165,Z1465,Z1465⟩,(R Z2059 u72 72),Z2739⟩,⟨⟨Z987,Z3710,Z987,Z987⟩,Z1575,Z2276,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2883 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z3775,Z1019,Z1019⟩,Z1620,Z2320⟩,⟨⟨Z474,(R (R Z3206 u122 122) u125 125),Z474,Z474⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,(R u107 Z1777 107),Z2418⟩,⟨⟨Z682,Z3335,Z682,Z682⟩,⟨(R Z1321 u122 122),Z4100,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),(R Z2589 u122 122)⟩,⟨⟨Z856,Z3559,Z856,Z856⟩,Z1493,(R u121 Z2109 121),Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z3816,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2340⟩,⟨⟨Z564,Z3246,Z564,Z564⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,Z1837,Z2463⟩,⟨⟨(R u71 Z730 71),Z3386,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,(R u71 Z1988 71),Z2689⟩,⟨⟨(R Z892 u66 66),Z3613,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1518,(R Z2165 u108 108),Z2788⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z2942 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3858,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2365⟩,⟨⟨Z612,Z3296,Z612,Z612⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z778,Z3472,Z778,Z778⟩,⟨Z1439,Z4148,Z1439,Z1439⟩,Z2028,Z2713⟩,⟨⟨Z952,Z3661,Z952,Z952⟩,Z1538,(R u44 Z2236 44),Z2808⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3102 u108 108) u122 122),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1122 7),Z3880,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,Z2385⟩,⟨⟨(R u6 Z644 6),Z3312,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1292 u58 58),Z4081,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2548⟩,⟨⟨Z814,Z3515,Z814,Z814⟩,(R Z1476 u125 125),(R Z2063 u72 72),(R Z2748 u125 125)⟩,⟨⟨Z991,Z3729,Z991,Z991⟩,(R Z1583 u91 91),Z2283,Z2835⟩⟩⟩,⟨⟨⟨⟨Z141,Z2887,Z141,Z141⟩,⟨(R Z1028 u5 5),Z3782,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1625,(R Z2327 u125 125)⟩,⟨⟨(R u107 Z513 107),Z3211,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1168,Z4030,Z1168,Z1168⟩,Z1800,Z2422⟩,⟨⟨(R u7 Z695 7),Z3351,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,(R u70 Z1951 70),(R u51 Z2607 51)⟩,⟨⟨(R Z866 u2 2),Z3568,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1499,Z2122,Z2771⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2907,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3827,Z1057,Z1057⟩,(R u1 Z1649 1),Z2345⟩,⟨⟨(R Z576 u108 108),Z3256,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1200,(R (R Z4048 u27 27) u91 91),Z1200,Z1200⟩,(R Z1847 u108 108),Z2470⟩,⟨⟨Z745,Z3413,Z745,Z745⟩,⟨Z1419,Z4133,Z1419,Z1419⟩,(R u71 Z1997 71),Z2693⟩,⟨⟨(R Z897 u66 66),Z3617,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1523,(R (R Z2169 u108 108) u122 122),Z2793⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z3026 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3862,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,Z2369⟩,⟨⟨Z619,Z3300,Z619,Z619⟩,⟨(R u121 Z1249 121),(R (R Z4066 u27 27) u91 91),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z787 u72 72),Z3489,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R Z1452 u61 61),Z4152,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2040,(R Z2725 u61 61)⟩,⟨⟨(R Z973 u52 52),Z3670,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1550,(R u44 Z2240 44),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z453,Z3178,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3884,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2396⟩,⟨⟨(R u6 Z653 6),Z3316,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1297,Z4086,Z1297,Z1297⟩,(R u6 Z1918 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z828 65),Z3522,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R u57 Z2074 57),Z2753⟩,⟨⟨Z995,Z3737,Z995,Z995⟩,Z1587,(R Z2299 u61 61),Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2892,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1035,Z3787,Z1035,Z1035⟩,Z1629,Z2331⟩,⟨⟨(R u44 Z543 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1176,Z4034,Z1176,Z1176⟩,(R u44 Z1810 44),Z2432⟩,⟨⟨(R u71 Z714 71),Z3373,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,(R u7 Z1965 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z875,Z3589,Z875,Z875⟩,Z1509,(R u44 Z2130 44),Z2780⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2911,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z3831,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2356⟩,⟨⟨Z580,(R Z3260 u125 125),Z580,Z580⟩,⟨(R Z1210 u72 72),Z4052,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1851 u108 108),Z2477⟩,⟨⟨Z758,Z3433,Z758,Z758⟩,⟨(R Z1423 u91 91),Z4138,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z2003 71),(R Z2697 u115 115)⟩,⟨⟨(R u51 Z911 51),Z3633,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1529,(R (R u107 Z2217 107) u108 108),Z2800⟩⟩,⟨⟨⟨Z417,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z417,Z417⟩,⟨(R u70 Z1102 70),Z3868,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2376⟩,⟨⟨(R Z628 u69 69),Z3304,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),(R (R Z4072 u27 27) u91 91),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z795 1),Z3500,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,Z4161,Z1457,Z1457⟩,Z2048,Z2732⟩,⟨⟨Z981,Z3696,Z981,Z981⟩,Z1563,(R u44 (R Z2244 u43 43) 44),(R u51 Z2817 51)⟩⟩,⟨⟨⟨Z460,(R (R Z3182 u61 61) u64 64),Z460,Z460⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1744 u66 66),(R u107 Z2409 107)⟩,⟨⟨(R u70 Z667 70),Z3320,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1306,Z4090,Z1306,Z1306⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨(R u65 Z835 65),Z3534,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1484,(R u121 (R u107 Z2093 107) 121),Z2757⟩,⟨⟨Z999,Z3752,Z999,Z999⟩,(R Z1610 u64 64),Z2303,(R Z2855 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z3761,Z1004,Z1004⟩,Z1617,Z2311⟩,⟨⟨(R Z471 u66 66),Z3200,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1153 71),Z4021,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1768 u3 3) u43 43),(R u107 Z2414 107)⟩,⟨⟨(R u70 Z676 70),Z3328,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1318 u122 122),Z4097,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨Z849,Z3551,Z849,Z849⟩,Z1490,(R u121 (R u107 Z2104 107) 121),Z2762⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2899,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z3806,Z1045,Z1045⟩,Z1636,Z2336⟩,⟨⟨Z558,Z3243,Z558,Z558⟩,⟨(R Z1187 u8 8),Z4040,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1831,(R u44 Z2440 44)⟩,⟨⟨(R u71 Z726 71),Z3382,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4116,Z1412,Z1412⟩,(R u7 Z1974 7),Z2686⟩,⟨⟨Z884,Z3608,Z884,Z884⟩,Z1514,Z2150,Z2785⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z2936 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3839,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨(R Z602 u5 5),Z3293,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1216,Z4059,Z1216,Z1216⟩,Z1866,(R Z2486 u108 108)⟩,⟨⟨Z772,Z3456,Z772,Z772⟩,⟨Z1430,Z4144,Z1430,Z1430⟩,Z2019,Z2706⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z3644,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1534,(R u107 Z2222 107),Z2805⟩⟩,⟨⟨⟨Z437,(R (R Z3099 u108 108) u122 122),Z437,Z437⟩,⟨(R u7 Z1116 7),Z3877,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2381⟩,⟨⟨(R u6 Z638 6),Z3309,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1275,Z4077,Z1275,Z1275⟩,(R Z1902 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z806 1),Z3509,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1466,Z4166,Z1466,Z1466⟩,(R Z2060 u72 72),Z2742⟩,⟨⟨Z988,Z3712,Z988,Z988⟩,Z1576,Z2277,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2884 u52 52) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z3776,Z1022,Z1022⟩,Z1622,(R Z2323 u125 125)⟩,⟨⟨Z501,(R (R Z3207 u122 122) u125 125),Z501,Z501⟩,⟨Z1163,Z4027,Z1163,Z1163⟩,(R u107 Z1783 107),(R u107 Z2419 107)⟩,⟨⟨Z686,Z3337,Z686,Z686⟩,⟨Z1375,Z4101,Z1375,Z1375⟩,(R u70 Z1947 70),(R Z2591 u122 122)⟩,⟨⟨Z858,Z3563,Z858,Z858⟩,Z1494,Z2117,Z2767⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z3817,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2341⟩,⟨⟨Z565,Z3247,Z565,Z565⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,Z1838,Z2464⟩,⟨⟨(R u71 Z732 71),Z3388,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨(R Z894 u66 66),Z3614,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1519,(R (R Z2166 u108 108) u122 122),Z2790⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z2943 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3859,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,Z2366⟩,⟨⟨Z613,Z3297,Z613,Z613⟩,⟨(R u57 Z1234 57),(R (R Z4063 u27 27) u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z781,Z3477,Z781,Z781⟩,⟨Z1442,Z4149,Z1442,Z1442⟩,(R Z2033 u8 8),(R Z2721 u61 61)⟩,⟨⟨Z953,Z3663,Z953,Z953⟩,Z1543,(R u44 Z2237 44),Z2809⟩⟩,⟨⟨⟨Z448,(R Z3103 u108 108),Z448,Z448⟩,⟨(R u7 Z1124 7),Z3881,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,Z2386⟩,⟨⟨(R u6 Z648 6),Z3313,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z4082,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3517,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2064,(R Z2750 u125 125)⟩,⟨⟨Z992,Z3730,Z992,Z992⟩,Z1584,Z2287,Z2836⟩⟩⟩,⟨⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z1031,Z3783,Z1031,Z1031⟩,Z1626,(R Z2328 u125 125)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3231,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1170,Z4031,Z1170,Z1170⟩,(R u44 Z1801 44),Z2424⟩,⟨⟨(R u7 Z700 7),Z3352,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,Z1952,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z868 u2 2),Z3569,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1500,Z2124,Z2776⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2908,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z3828,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨(R Z577 u108 108),Z3257,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1202,Z4049,Z1202,Z1202⟩,Z1848,Z2471⟩,⟨⟨Z749,Z3415,Z749,Z749⟩,⟨Z1420,Z4135,Z1420,Z1420⟩,(R u71 Z1999 71),(R Z2694 u115 115)⟩,⟨⟨Z898,Z3619,Z898,Z898⟩,Z1525,(R u107 Z2213 107),Z2794⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u121 (R u107 Z3028 107) 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z3863,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2371⟩,⟨⟨Z622,Z3301,Z622,Z622⟩,⟨(R u121 Z1251 121),(R (R Z4068 u27 27) u91 91),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z789 u72 72),Z3491,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨(R Z1453 u61 61),Z4158,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2042,(R Z2726 u61 61)⟩,⟨⟨(R Z975 u52 52),Z3675,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1555 u27 27),(R u44 Z2241 44),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z454,(R (R (R Z3179 u58 58) u61 61) u64 64),Z454,Z454⟩,⟨(R u7 Z1130 7),Z3885,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u66 66),Z2398⟩,⟨⟨Z656,Z3317,Z656,Z656⟩,⟨Z1300,Z4087,Z1300,Z1300⟩,(R u6 Z1920 6),Z2568⟩,⟨⟨(R u65 Z830 65),Z3524,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R u57 Z2081 57),Z2754⟩,⟨⟨Z996,Z3739,Z996,Z996⟩,Z1595,(R Z2300 u61 61),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2893,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1037,Z3789,Z1037,Z1037⟩,Z1630,Z2332⟩,⟨⟨Z548,(R (R Z3235 u61 61) u64 64),Z548,Z548⟩,⟨Z1178,Z4035,Z1178,Z1178⟩,Z1812,Z2435⟩,⟨⟨(R u71 Z717 71),Z3375,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4111,Z1393,Z1393⟩,(R u7 Z1967 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z876,Z3591,Z876,Z876⟩,Z1510,(R u44 Z2132 44),Z2781⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z3832,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z590,(R Z3261 u125 125),Z590,Z590⟩,⟨(R Z1212 u72 72),Z4054,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1852,(R Z2482 u108 108)⟩,⟨⟨(R Z760 u8 8),Z3441,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨(R Z1424 u91 91),Z4139,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z2004 71),(R Z2698 u115 115)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3635,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1530,(R (R u107 Z2218 107) u108 108),Z2801⟩⟩,⟨⟨⟨Z421,Z3083,Z421,Z421⟩,⟨(R u70 Z1103 70),Z3873,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u2 2),Z2377⟩,⟨⟨(R Z630 u69 69),Z3305,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1263 u91 91),(R (R Z4073 u27 27) u91 91),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1892,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z798 1),Z3501,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1459,Z4162,Z1459,Z1459⟩,Z2049,Z2733⟩,⟨⟨Z982,Z3697,Z982,Z982⟩,Z1564,(R u44 (R Z2247 u43 43) 44),(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z463,(R (R Z3183 u58 58) u61 61),Z463,Z463⟩,⟨(R u71 Z1146 71),(R (R Z4017 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u66 66),Z2410⟩,⟨⟨(R u70 Z668 70),Z3321,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1307,Z4091,Z1307,Z1307⟩,(R u6 Z1925 6),Z2574⟩,⟨⟨(R u65 Z837 65),Z3545,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1485,(R u121 Z2096 121),Z2758⟩,⟨⟨Z1000,Z3756,Z1000,Z1000⟩,(R Z1612 u64 64),Z2304,(R Z2857 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2880 u52 52) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1008,Z3762,Z1008,Z1008⟩,Z1618,Z2313⟩,⟨⟨(R Z472 u66 66),Z3204,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),Z4023,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R u107 Z2415 107)⟩,⟨⟨(R u70 Z677 70),Z3331,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1319 u122 122),Z4098,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨Z852,Z3553,Z852,Z852⟩,Z1491,(R u121 (R u107 Z2106 107) 121),Z2764⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2900,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1048,Z3810,Z1048,Z1048⟩,Z1637,Z2337⟩,⟨⟨Z559,Z3244,Z559,Z559⟩,⟨Z1190,Z4041,Z1190,Z1190⟩,Z1832,(R u44 Z2446 44)⟩,⟨⟨(R u71 Z727 71),Z3384,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1413,Z4118,Z1413,Z1413⟩,(R u7 Z1976 7),Z2687⟩,⟨⟨Z886,Z3610,Z886,Z886⟩,Z1516,Z2161,Z2786⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u121 Z2937 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z3841,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),Z2362⟩,⟨⟨Z609,Z3294,Z609,Z609⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R Z2487 u108 108)⟩,⟨⟨Z775,Z3469,Z775,Z775⟩,⟨Z1431,Z4145,Z1431,Z1431⟩,Z2023,Z2707⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z3645,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,Z1536,(R u44 Z2234 44),Z2806⟩⟩,⟨⟨⟨Z440,(R Z3100 u122 122),Z440,Z440⟩,⟨(R u7 Z1118 7),Z3878,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2382⟩,⟨⟨(R u6 Z641 6),Z3310,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1277,Z4078,Z1277,Z1277⟩,(R Z1904 u69 69),(R Z2537 u115 115)⟩,⟨⟨(R u1 Z809 1),Z3510,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1468,Z4167,Z1468,Z1468⟩,(R Z2061 u72 72),Z2745⟩,⟨⟨Z989,Z3713,Z989,Z989⟩,(R Z1581 u91 91),Z2278,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2885 u52 52) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z3778,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,(R Z2325 u125 125)⟩,⟨⟨(R u107 Z504 107),(R (R Z3209 u122 122) u125 125),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1164,Z4028,Z1164,Z1164⟩,(R (R Z1795 u67 67) u115 115),(R u107 Z2420 107)⟩,⟨⟨(R u7 Z688 7),Z3339,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4102,Z1386,Z1386⟩,(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨Z860,Z3564,Z860,Z860⟩,Z1496,(R u44 Z2118 44),Z2768⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2904,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1055 u69 69),Z3823,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨Z567,Z3254,Z567,Z567⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,Z1841,Z2465⟩,⟨⟨Z735,Z3390,Z735,Z735⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,(R u71 Z1993 71),Z2691⟩,⟨⟨(R Z895 u66 66),Z3615,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1520,(R (R Z2167 u108 108) u122 122),Z2791⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z2944 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z3860,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2367⟩,⟨⟨Z616,Z3298,Z616,Z616⟩,⟨(R u57 Z1235 57),(R (R Z4064 u27 27) u91 91),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨Z784,Z3483,Z784,Z784⟩,⟨(R Z1450 u61 61),Z4150,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2034 u8 8),(R Z2722 u61 61)⟩,⟨⟨Z956,Z3665,Z956,Z956⟩,Z1544,(R u44 Z2238 44),Z2810⟩⟩,⟨⟨⟨Z450,(R (R Z3104 u108 108) u122 122),Z450,Z450⟩,⟨(R u7 Z1126 7),Z3882,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,Z2390⟩,⟨⟨(R u6 Z650 6),Z3314,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3519,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨Z993,Z3733,Z993,Z993⟩,(R Z1585 u91 91),Z2289,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2890,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1032,Z3784,Z1032,Z1032⟩,Z1627,Z2329⟩,⟨⟨Z527,(R (R (R Z3232 u59 59) u61 61) u64 64),Z527,Z527⟩,⟨Z1172,Z4032,Z1172,Z1172⟩,(R u44 Z1804 44),(R u107 Z2425 107)⟩,⟨⟨(R u7 Z701 7),Z3353,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,Z4108,Z1390,Z1390⟩,Z1958,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z872,Z3570,Z872,Z872⟩,Z1502,Z2126,Z2777⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2909,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1063 6),Z3829,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨(R Z578 u108 108),(R Z3258 u125 125),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1204,Z4050,Z1204,Z1204⟩,(R Z1849 u108 108),Z2475⟩,⟨⟨Z751,Z3417,Z751,Z751⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,(R u71 Z2000 71),(R Z2695 u115 115)⟩,⟨⟨(R u51 Z902 51),Z3620,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1526,(R u107 Z2214 107),Z2796⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 (R u107 Z3037 107) 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z3864,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,Z2372⟩,⟨⟨Z625,Z3302,Z625,Z625⟩,⟨(R u121 Z1252 121),(R (R Z4069 u27 27) u91 91),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z790 u72 72),Z3495,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1455,Z4159,Z1455,Z1455⟩,Z2043,Z2729⟩,⟨⟨(R Z976 u52 52),Z3689,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1560 u27 27),(R u44 Z2242 44),Z2814⟩⟩,⟨⟨⟨Z457,(R (R (R Z3180 u58 58) u61 61) u64 64),Z457,Z457⟩,⟨(R u71 Z1139 71),Z3886,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u66 66),(R Z2404 u43 43)⟩,⟨⟨(R u70 Z661 70),Z3318,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1301,Z4088,Z1301,Z1301⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨(R u65 Z832 65),Z3525,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1482,(R u57 Z2083 57),Z2755⟩,⟨⟨Z997,Z3746,Z997,Z997⟩,Z1598,(R Z2301 u61 61),(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2896,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1039,Z3801,Z1039,Z1039⟩,Z1631,Z2333⟩,⟨⟨Z554,(R (R Z3236 u59 59) u64 64),Z554,Z554⟩,⟨Z1181,Z4036,Z1181,Z1181⟩,Z1826,(R u44 Z2436 44)⟩,⟨⟨(R u71 Z720 71),Z3376,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,(R u7 Z1968 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z878,Z3593,Z878,Z878⟩,Z1511,Z2135,Z2782⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2927 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1071 6),Z3833,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z596,(R Z3263 u125 125),Z596,Z596⟩,⟨(R Z1213 u72 72),Z4055,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1857,(R Z2483 u108 108)⟩,⟨⟨(R Z761 u8 8),Z3443,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨(R Z1425 u91 91),Z4140,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2005,Z2700⟩,⟨⟨Z925,Z3639,Z925,Z925⟩,Z1531,(R (R u107 Z2219 107) u108 108),Z2802⟩⟩,⟨⟨⟨Z424,Z3085,Z424,Z424⟩,⟨Z1105,Z3874,Z1105,Z1105⟩,(R Z1716 u2 2),Z2378⟩,⟨⟨(R Z631 u69 69),Z3306,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1269,(R (R Z4074 u27 27) u91 91),Z1269,Z1269⟩,Z1895,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z800 1),Z3505,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1460,Z4163,Z1460,Z1460⟩,Z2051,Z2736⟩,⟨⟨Z984,Z3703,Z984,Z984⟩,Z1569,(R u44 (R Z2248 u43 43) 44),(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z466,(R (R Z3184 u58 58) u64 64),Z466,Z466⟩,⟨(R u71 Z1148 71),Z4018,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2411⟩,⟨⟨(R u70 Z670 70),Z3323,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1309,Z4093,Z1309,Z1309⟩,Z1926,Z2577⟩,⟨⟨Z840,Z3546,Z840,Z840⟩,Z1486,(R u121 Z2098 121),Z2759⟩,⟨⟨Z1001,Z3757,Z1001,Z1001⟩,(R Z1613 u64 64),Z2306,(R Z2858 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2881 u52 52) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1013,Z3763,Z1013,Z1013⟩,Z1619,Z2317⟩,⟨⟨(R Z473 u66 66),(R (R Z3205 u122 122) u125 125),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z4024,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1774 107),Z2416⟩,⟨⟨(R u70 Z679 70),Z3333,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1320 u122 122),Z4099,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),(R Z2588 u122 122)⟩,⟨⟨Z854,Z3555,Z854,Z854⟩,Z1492,(R u121 Z2107 121),Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2901,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z3811,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2339⟩,⟨⟨Z561,Z3245,Z561,Z561⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,Z1835,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3385,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨Z889,Z3611,Z889,Z889⟩,Z1517,(R (R Z2164 u108 108) u122 122),Z2787⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u121 Z2938 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,Z3854,Z1079,Z1079⟩,(R u65 Z1684 65),Z2363⟩,⟨⟨Z610,Z3295,Z610,Z610⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2488⟩,⟨⟨Z777,Z3470,Z777,Z777⟩,⟨Z1433,Z4146,Z1433,Z1433⟩,Z2025,Z2712⟩,⟨⟨Z951,Z3651,Z951,Z951⟩,Z1537,(R u44 Z2235 44),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3101 u108 108) u122 122),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1120 7),Z3879,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2384⟩,⟨⟨(R u6 Z642 6),Z3311,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2541⟩,⟨⟨(R u1 Z811 1),Z3512,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,(R Z2062 u72 72),(R Z2747 u125 125)⟩,⟨⟨Z990,Z3725,Z990,Z990⟩,(R Z1582 u91 91),Z2280,Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2886,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1027 u5 5),Z3780,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,(R Z2326 u125 125)⟩,⟨⟨(R u107 Z507 107),(R Z3210 u122 122),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1167,Z4029,Z1167,Z1167⟩,Z1799,(R u107 Z2421 107)⟩,⟨⟨(R u7 Z694 7),Z3341,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1387,Z4104,Z1387,Z1387⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨Z863,Z3566,Z863,Z863⟩,Z1497,(R u44 Z2121 44),Z2770⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2906,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z3826,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨(R Z575 u108 108),Z3255,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1198,Z4047,Z1198,Z1198⟩,(R Z1846 u108 108),Z2469⟩,⟨⟨Z739,Z3412,Z739,Z739⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,(R u71 Z1994 71),Z2692⟩,⟨⟨(R Z896 u66 66),Z3616,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1522,(R Z2168 u122 122),Z2792⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z3861,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2368⟩,⟨⟨Z618,Z3299,Z618,Z618⟩,⟨(R Z1237 u27 27),(R (R Z4065 u27 27) u91 91),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R Z786 u72 72),Z3488,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R Z1451 u61 61),Z4151,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2038,(R Z2724 u61 61)⟩,⟨⟨Z962,Z3668,Z962,Z962⟩,Z1549,(R u44 Z2239 44),(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z451,Z3158,Z451,Z451⟩,⟨(R u7 Z1127 7),Z3883,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,Z2392⟩,⟨⟨(R u6 Z651 6),Z3315,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3521,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨Z994,Z3735,Z994,Z994⟩,(R Z1586 u91 91),(R Z2297 u61 61),Z2841⟩⟩⟩,⟨⟨⟨⟨Z187,Z2891,Z187,Z187⟩,⟨Z1034,Z3786,Z1034,Z1034⟩,Z1628,Z2330⟩,⟨⟨(R u44 Z540 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1174,(R (R Z4033 u27 27) u91 91),Z1174,Z1174⟩,Z1806,(R u107 Z2427 107)⟩,⟨⟨(R u7 Z706 7),Z3372,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,(R u7 Z1962 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z873,Z3585,Z873,Z873⟩,Z1508,(R u44 Z2128 44),Z2778⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z3830,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨(R Z579 u108 108),(R Z3259 u125 125),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1207,Z4051,Z1207,Z1207⟩,(R Z1850 u108 108),Z2476⟩,⟨⟨Z755,Z3418,Z755,Z755⟩,⟨(R Z1422 u91 91),Z4137,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2002 71),(R Z2696 u115 115)⟩,⟨⟨(R u51 Z905 51),Z3632,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1528,(R u107 Z2215 107),Z2797⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3052,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z3866,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2374⟩,⟨⟨(R Z627 u69 69),Z3303,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),(R (R Z4070 u27 27) u91 91),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨Z792,Z3496,Z792,Z792⟩,⟨Z1456,Z4160,Z1456,Z1456⟩,Z2045,Z2730⟩,⟨⟨(R Z977 u52 52),Z3690,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1562,(R u44 Z2243 44),Z2815⟩⟩,⟨⟨⟨Z459,(R (R (R Z3181 u58 58) u61 61) u64 64),Z459,Z459⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u66 66),(R Z2407 u43 43)⟩,⟨⟨(R u70 Z664 70),Z3319,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1303,Z4089,Z1303,Z1303⟩,(R u6 Z1923 6),Z2571⟩,⟨⟨(R u65 Z834 65),Z3531,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1483,(R Z2086 u43 43),Z2756⟩,⟨⟨Z998,Z3749,Z998,Z998⟩,(R Z1609 u64 64),(R Z2302 u61 61),(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2897,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,Z3803,Z1041,Z1041⟩,Z1634,Z2334⟩,⟨⟨Z555,(R (R Z3237 u59 59) u61 61),Z555,Z555⟩,⟨(R Z1184 u8 8),Z4037,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1828,Z2437⟩,⟨⟨(R u71 Z721 71),Z3378,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4114,Z1395,Z1395⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨Z880,Z3596,Z880,Z880⟩,Z1512,(R Z2142 u58 58),Z2783⟩⟩,⟨⟨⟨Z368,(R u57 Z2928 57),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3835,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),Z2359⟩,⟨⟨Z599,Z3291,Z599,Z599⟩,⟨(R Z1214 u72 72),Z4056,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1858,(R Z2484 u108 108)⟩,⟨⟨Z768,Z3445,Z768,Z768⟩,⟨(R Z1426 u91 91),Z4142,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2011,Z2701⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3641,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1532,(R (R u107 Z2220 107) u108 108),Z2803⟩⟩,⟨⟨⟨Z431,Z3087,Z431,Z431⟩,⟨Z1110,Z3875,Z1110,Z1110⟩,Z1720,Z2379⟩,⟨⟨Z633,Z3307,Z633,Z633⟩,⟨Z1271,(R (R Z4075 u27 27) u91 91),Z1271,Z1271⟩,(R Z1900 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z802 1),Z3506,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4164,Z1462,Z1462⟩,Z2054,Z2738⟩,⟨⟨Z986,Z3708,Z986,Z986⟩,Z1570,(R u44 Z2249 44),Z2820⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3198,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4019,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1749 51),Z2412⟩,⟨⟨(R u70 Z673 70),Z3325,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1312,Z4094,Z1312,Z1312⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z845,Z3547,Z845,Z845⟩,Z1487,(R u121 Z2100 121),Z2760⟩,⟨⟨Z1002,Z3758,Z1002,Z1002⟩,Z1614,Z2307,Z2859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
