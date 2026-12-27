import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057856721) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 3416479) (lf 15235080355) (lf 15235080355)) (lf 12953559227) (lf 119311441748119)) (node (node (lf 647215) (lf 141304358969569) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 14362001415) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595480224) (lf 53332690001999)) (node (node (lf 47832447000599) (lf 3522847) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 1477224663142154308) (lf 195720318328900)) (node (node (lf 981886983952621714) (lf 3162443) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 16107700336) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 62129722662989))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148511) (lf 119311441764505)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 123710025162959)) (node (node (lf 118209782145171) (lf 3309863) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 139649252048936) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906121) (lf 1044961022799544484)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 125358553464916) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192781) (lf 16175177933))) (node (node (node (lf 1630343) (lf 1040491) (lf 1630343) (lf 1630343)) (node (lf 25841275035683) (lf 15033475168) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309487) (lf 136903761928345)) (node (node (lf 14161240211) (lf 3227913) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 14228267092) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 9371954918370892693662)) (node (node (lf 88520954929289) (lf 3359031) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638464533) (lf 12886392886) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3506533) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594024) (lf 14630568026) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14698586323) (lf 61030076833871))) (node (node (node (lf 630829) (lf 8523735103) (lf 630829) (lf 630829)) (node (lf 819750800968704134) (lf 10200743943) (lf 819750800968704134) (lf 819750800968704134)) (lf 141300197744829) (lf 999919527894007962)) (node (node (lf 99516339626131) (lf 3391763) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 141302345441489)) (node (node (lf 32437673615379) (lf 3490115) (lf 32437673615379) (lf 32437673615379)) (node (lf 828761849185206420) (lf 119859250413626) (lf 828761849185206420) (lf 828761849185206420)) (lf 100344827939109294114947140) (lf 131407411962059)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276715) (lf 15704342630) (lf 105015911276715) (lf 105015911276715)) (lf 119311307530389) (lf 1144045712696787118)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 12685107373) (lf 122609976631447)) (node (node (lf 1695889) (lf 141304358772929) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 15033491552) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 47832447049751) (lf 3359011) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (node (lf 31339772715033) (lf 117661166649416) (lf 31339772715033) (lf 31339772715033)) (lf 14966972619) (lf 132507057873125))) (node (node (node (lf 1122437) (lf 25233924152) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 11732412989545260630046) (lf 136903762043081)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 140202833862815)) (node (node (lf 7896026205551422750854) (lf 3522857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827363070096) (lf 109963242962996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262138234951729288) (lf 196819964190790)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297241) (lf 136353669906516) (lf 136901614297241) (lf 136901614297241)) (lf 123709085573321) (lf 8855504637150434525356))) (node (node (node (lf 79791760533807327459983364) (lf 876603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 1089638) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 9150562459341049888920)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 101715631349909) (lf 3506487) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136010772) (lf 119858981978166) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129207314768067) (lf 1117024664621449384)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (node (lf 9150449853405299277976) (lf 139652607492186) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14430134467) (lf 110621361574202983892762670))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 12080021511) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744801) (lf 51133398294605)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 1153045214564909216)) (node (node (lf 120407194837147) (lf 3293509) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 8265006124671624741008) (lf 3408249) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221098) (lf 131957099724906) (lf 855787295844221098) (lf 855787295844221098)) (lf 118761551708308) (lf 62129856716849)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1187845) (lf 55528357404707) (lf 55528357404707)) (lf 12953559221) (lf 8191327264458147414166)) (node (node (lf 1433759) (lf 17248952545) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 1106022) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 117659019165736) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147913) (lf 130307497681093)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 13422608456) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 15906726117))) (node (node (node (lf 1105927) (lf 141303956054201) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 13422862408) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 136904298930389)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 12215001142) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3244337) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (lf 12175256455500821782594) (lf 1612349146650951718)) (node (node (lf 86441664369572614550798358) (lf 3408225) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101716973658265) (lf 125358687682646) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 62129856929871))) (node (node (node (lf 7379382255801213173892) (lf 2097388) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 16107217008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 12765570287955624935450)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 1585320401457348640)) (node (node (lf 6789122479188201341064) (lf 3195197) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 128655075131446) (lf 103915996995749) (lf 103915996995749)) (lf 1679437) (lf 1925227)) (node (node (lf 10625473221738958618640) (lf 3391851) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228341803) (lf 131956428636256) (lf 4228341803) (lf 4228341803)) (lf 8043744303020015894674) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 140754602934462) (lf 1417373) (lf 1417373)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728433) (lf 12839366271999406669852)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 109961363914776) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 13423345736) (lf 105015777091763) (lf 105015777091763)) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (node (lf 855786745484361882) (lf 139654083887216) (lf 855786745484361882) (lf 855786745484361882)) (lf 1761367) (lf 1657386792661942320)))) (node (node (node (node (lf 1597587) (lf 1859795) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 12685058205) (lf 999917328870719638)) (node (node (lf 1187857) (lf 141303956250817) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 123710025195735)) (node (node (lf 118208171548823) (lf 3326245) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 11275124776) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 128108474179749)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 139651399532616) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 15906726061))) (node (node (node (lf 581639) (lf 140754200232120) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 14362386518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 136903762026649)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 1573009) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 9371954918371161194702)) (node (node (lf 10330428900450345582600) (lf 3391797) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184553) (lf 136353804124246) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 62129856897071))) (node (node (node (lf 630801) (lf 1933500) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 17046741118) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 122060489244874)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 12886425658) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 131407546245291)) (node (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 128658162139236) (lf 105016045559963) (lf 105016045559963)) (lf 186923151433748) (lf 1144046262788374734))) (node (node (node (lf 253969) (lf 17249067249) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 13422362631) (lf 92919941079177) (lf 92919941079177)) (lf 141300197630113) (lf 53332690034775)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 125354526933016) (lf 11879702695) (lf 11879702695)) (lf 963883583311200390) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3424585) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 15033958496) (lf 855785096552530070) (lf 855785096552530070)) (lf 6375989319) (lf 62129722712141)) (node (node (lf 12013838499) (lf 3195259) (lf 12013838499) (lf 12013838499)) (lf 1423171021246398492) (lf 188022327394326) (lf 132507192107185))))) (node (node (node (node (node (lf 286739) (lf 132507057856689) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3359103) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 122610110881991)) (node (node (lf 9961593105864873607174) (lf 141304358969537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 14362402902) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 30238650327059) (lf 3211553) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 139648178307096) (lf 16040452267) (lf 16040452267)) (lf 1477220814650114056) (lf 195720318328868)) (node (node (lf 1286173) (lf 3244363) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 16644571256) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 62129722662957))) (node (node (node (lf 172037) (lf 3080313) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 123709622509769)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 140202833862871)) (node (node (lf 118209782210711) (lf 3408169) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 100067638165556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 1062975421309026468)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 14227914836) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192777) (lf 16175177901))) (node (node (node (lf 1122313) (lf 1040475) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 9150593986187843240136)) (node (node (lf 7748434236364146507923) (lf 3293449) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020251173) (lf 14362001425) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 9371950412022486253726)) (node (node (lf 119307817394327) (lf 3408183) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387141674337476644) (lf 109963377180726) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433594008) (lf 128657491050586) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14295916739) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 8523604031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 10201653272) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197744825) (lf 53332555817045)) (node (node (lf 117108525670547) (lf 3522835) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 141302345441441)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 123157785346106) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 131407411962027)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276699) (lf 16107044966) (lf 105015911276699) (lf 105015911276699)) (lf 117112149942421) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 141303419314353) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 1105925) (lf 29139809902627) (lf 29139809902627)) (lf 12685107357) (lf 118211661586583)) (node (node (lf 1302663) (lf 17249018097) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 15301640199) (lf 128104447385737) (lf 128104447385737)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 84022336846697872777953286) (lf 3391779) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 12886278184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035271) (lf 130307766132963)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136297) (lf 119860189937736) (lf 66524279136297) (lf 66524279136297)) (lf 16040714443) (lf 16175177963))) (node (node (node (lf 1220741) (lf 25233924152) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 1572869) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070832476190) (lf 119311441666201)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (lf 8560262142083443769480) (lf 196819964190758)) (node (node (lf 4228112407) (lf 3211615) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703145) (lf 139652204838996) (lf 106115288703145) (lf 106115288703145)) (lf 132505178595529) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 745531) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 15704342533) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 9150593986187843141784)) (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 119307817394325) (lf 3522871) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 123157516910646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 1080992018976014504)) (node (node (lf 53328528793629) (lf 3457383) (lf 53328528793629) (lf 53328528793629)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 14430134419) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 12080701492) (lf 26940786663433) (lf 26940786663433)) (lf 106115557171361) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 1153045214564843680)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973103861798) (lf 131953878499386) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 1071986469458690218)) (node (node (lf 8265006124671490523280) (lf 3424633) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221082) (lf 136355146301546) (lf 855787295844221082) (lf 855787295844221082)) (lf 972894631594852500) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 12953559213) (lf 999917878962176150)) (node (node (lf 1695903) (lf 17248952513) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 15704342535) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 69825364418591)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 119858042454056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311039013061) (lf 125909316706469)) (node (node (lf 10537361557) (lf 3473749) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 73735) (lf 136904835801273) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 123709622493337)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 12482723857) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550856883) (lf 125356405981236) (lf 12550856883) (lf 12550856883)) (lf 12175328519692063703115) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3440993) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 14362132566) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 62129856929839))) (node (node (node (lf 7379454313395251101828) (lf 17181802684) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 16643981317) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548574) (lf 122610245066955)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 835601) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 13355938164705535279146)) (node (node (lf 10625756950164884652048) (lf 3309933) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11584834534455803985946) (lf 136354475212896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728417) (lf 12839366271999406604316)) (node (node (lf 7822230220957683957892) (lf 3375385) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 116558433779736) (lf 7449468967) (lf 7449468967)) (lf 927851487757353094) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3342663) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 14228652116) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 1306066984232058915) (lf 3539321) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 1657386792527724592)))) (node (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 123709622509781)) (node (node (lf 139273) (lf 141303956119745) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 123710025195727)) (node (node (lf 118209782161559) (lf 3162407) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 128654135607336) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 117661971955796) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192783) (lf 16175177957))) (node (node (node (lf 1122439) (lf 136904768684216) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 14630469637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 136904298930377)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 8265145767599913156766)) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 136351522422836) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184537) (lf 139652339056726) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906966672) (lf 69826572574799))) (node (node (node (lf 368645) (lf 17181802684) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 1187847) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 122060489244826)) (node (node (lf 86321931657363) (lf 3293455) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 141302345490641)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 109963645616186) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 130307900334283)) (node (node (lf 106113677893785) (lf 3375473) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648939) (lf 131956697071716) (lf 103916399648939) (lf 103916399648939)) (lf 186922681532436) (lf 1144046262788374702))) (node (node (node (lf 385041) (lf 17249067233) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 13422878792) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 10201382936) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 1053967672365564066)) (node (node (lf 981871590655615122) (lf 3457353) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 15302393956) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449731143) (lf 62129722712109)) (node (node (lf 15235063971) (lf 3219847) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 1540282755446259734) (lf 141303419363561))))) (node (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3383707) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 122610110881943)) (node (node (lf 1302673) (lf 141304358904033) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 14630838362) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 53332690001951)) (node (node (lf 47830836371475) (lf 3244321) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154248) (lf 195719848296484)) (node (node (lf 2214830101) (lf 3342667) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 17047224446) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 13429734148749316948012))) (node (node (node (lf 303109) (lf 25233924152) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 12214902838) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 136904298930391)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 96218878664867) (lf 10201735192) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 6715326495144419672198) (lf 3424553) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 102266661453876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (node (lf 101717107875993) (lf 128657088397396) (lf 101717107875993) (lf 101717107875993)) (lf 101553310987325458780586000) (lf 15906676941))) (node (node (node (lf 40134926082057) (lf 1040443) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 15301910628) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 3326217) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 1843297)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674337476628) (lf 116560447045686) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (node (lf 9150418326558640242840) (lf 131956025983066) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14295916691) (lf 69826438291535))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 53332555817037)) (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 1153045214564909264)) (node (node (lf 10404369013426501156891) (lf 3195205) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163456660) (lf 125356808634426) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911211163) (lf 16643981414) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 62129856946257)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 1089543) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 122609976533143)) (node (node (lf 1433735) (lf 17249018081) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 15301927012) (lf 128105521225897) (lf 128105521225897)) (lf 1450199766641705027) (lf 69825364451415)) (node (node (lf 84023517438318590189256710) (lf 3457315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 128108474425541)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136281) (lf 123158724870216) (lf 66524279136281) (lf 66524279136281)) (lf 14966972615) (lf 132507057873101))) (node (node (node (lf 1351813) (lf 141303956185305) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 1572997) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070564040734) (lf 136903762043033)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 46734412161093) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 119861129461846) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353743) (lf 62129856929895))) (node (node (node (lf 110512261243017) (lf 1702429935492874298) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 9150593986187708924056)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447603) (lf 125356540198966) (lf 103916265447603) (lf 103916265447603)) (lf 1053955576194228418) (lf 1117020815994978472)) (node (node (lf 53328528793625) (lf 3506535) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228358203) (lf 15033221216) (lf 4228358203) (lf 4228358203)) (lf 14698569923) (lf 132507192090831))) (node (node (node (lf 1417349) (lf 140754603065566) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 12214255623) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 3211543) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3162439) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103861782) (lf 136351925076026) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 8781713157805590528170)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 139653681234026) (lf 855787295844155546) (lf 855787295844155546)) (lf 117112082825364) (lf 1657386792662171728)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 12953559197) (lf 972895731106496662)) (node (node (lf 1695919) (lf 17248821441) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 15704580202) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 105785658228184424664121374)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 123156577386536) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 12684861595) (lf 3490133) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 131954818023496) (lf 66524279021593) (lf 66524279021593)) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 188423) (lf 140754200363224) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 14228168788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 136903762026697)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 12483436602) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 140202699579599)) (node (node (lf 10330428896601853558792) (lf 3326257) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12282388643) (lf 12080431156) (lf 12282388643) (lf 12282388643)) (lf 12175328519692063694914) (lf 132506789388489)) (node (node (lf 10805829783) (lf 3490145) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 128657222615126) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353737) (lf 69826572574823))) (node (node (node (lf 237585) (lf 2097340) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 16644087928) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 122610245066907)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 1187942) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 1585320401323032608)) (node (node (lf 7969822190145161576596) (lf 3309885) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99517816152213) (lf 136351656640566) (lf 99517816152213) (lf 99517816152213)) (lf 5436448837) (lf 131407546245347)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 140203706269886) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218129416) (lf 1572871) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197695665) (lf 12839352759550854397980)) (node (node (lf 7822230220957885309060) (lf 3424537) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 119856968712216) (lf 7449600047) (lf 7449600047)) (lf 963880284776317062) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3375433) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 14362869846) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 1941613)) (node (node (lf 11208532131) (lf 3162491) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 188022797295686) (lf 132507192107241)))) (node (node (node (node (lf 873787397950718084) (lf 1728691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 119311441764553)) (node (node (lf 270353) (lf 141303419248833) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 140202833862875)) (node (node (lf 100615985488019) (lf 3211559) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 131952670539816) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 1062977070778040516)) (node (node (lf 846764701413228692) (lf 3424599) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136901614297269) (lf 119860995244116) (lf 136901614297269) (lf 136901614297269)) (lf 53331750395977) (lf 132507057823949))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 14630821978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 123709622395033)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 13422960712) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 9371954918371161194654)) (node (node (lf 101715094462613) (lf 3506485) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 139650057355316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 136901614182553) (lf 123159932829786) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906933904) (lf 69826572574767))) (node (node (node (lf 368669) (lf 2089087) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421873) (lf 122060489179290)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 123710025113761)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 116560715481146) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 130307900334251)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545656852) (lf 1080995317913600174))) (node (node (node (lf 647185) (lf 17249067201) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 14227767303) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 128653061865496) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 1876069)) (node (node (lf 981886983952629915) (lf 3490121) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552431766) (lf 1572966) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 59930565189709)) (node (node (lf 11476983971) (lf 3309947) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 122610110882003) (lf 132507192074449))))) (node (node (node (node (node (lf 548899) (lf 141303419347121) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107381) (lf 122609976631495)) (node (node (lf 1433745) (lf 141304358904001) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 15033171975) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 69825498701903)) (node (node (lf 47832446984211) (lf 3277089) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (lf 1477224663142137864) (lf 1603340847750348836)) (node (node (lf 4093911069) (lf 3457357) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 116561655005256) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 25233924152) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 123709622509721)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 7895918115861830975622) (lf 3457321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 12886376500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 6375612447) (lf 3244381) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 131955623329876) (lf 136901614297257) (lf 136901614297257)) (lf 114912858317001) (lf 15906676909))) (node (node (node (lf 79790579942186610048679940) (lf 876635) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 835589) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 9150593986187843240088)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 88520954912905) (lf 3473719) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387139475112755220) (lf 117659958689846) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129207314800843) (lf 1117024664621449416)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405433495704) (lf 136354072559706) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14698602707) (lf 69826438291503))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 53332555816989)) (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 1013431976446263456)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 12483084346) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 129207851638955)) (node (node (lf 8265006124671624773776) (lf 3375481) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 102816351084699) (lf 17046683750) (lf 102816351084699) (lf 102816351084699)) (lf 118761551708356) (lf 62129856946225)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 1106053) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138589) (lf 999917878962176198)) (node (node (lf 1695879) (lf 17249018049) (lf 1695879) (lf 1695879)) (node (lf 128105521160329) (lf 835591) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 84023517546408279781031942) (lf 3522851) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125705) (lf 128108474425509)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 132507057873069))) (node (node (node (lf 1613957) (lf 141303956185273) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 13422362629) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 123709622493385)) (node (node (lf 1234000593027235859) (lf 3350935) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167038635) (lf 12214255633) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 3211569) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (lf 1663051) (lf 196819494158374)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 123159664394326) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 69826572574827))) (node (node (node (lf 6198790635083801870468) (lf 17248919741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 1794139)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 1585320401457348688)) (node (node (lf 119309428007061) (lf 3178813) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740197) (lf 12214648886) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398221003) (lf 1117024664621220008)) (node (node (lf 53328528777241) (lf 3539303) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094124075) (lf 128657893703776) (lf 4094124075) (lf 4094124075)) (lf 14698569875) (lf 132507192090799))) (node (node (node (lf 1679493) (lf 140754603065534) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145828) (lf 12214919222) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 6641530511650192507012) (lf 3227927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 12886147096) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 1153045214162190496)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396146674501730326) (lf 139650460008506) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1062963875027697860) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (node (lf 846779546229620890) (lf 136355548954736) (lf 846779546229620890) (lf 846779546229620890)) (lf 118761551593620) (lf 1657386792662171696)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 12685058221) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 141303956250849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 16107044871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 105785658223678075989245982)) (node (node (lf 100615985504407) (lf 3309861) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 130307766132901)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719541) (lf 136352864600136) (lf 106115288719541) (lf 106115288719541)) (lf 53331750412365) (lf 15906726093))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 14362001413) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 119311307448473)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 1572881) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 140202699579551)) (node (node (lf 10330428900450345598984) (lf 3375413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12282388627) (lf 128654940913716) (lf 12282388627) (lf 12282388627)) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (node (lf 106115288604825) (lf 131955757547606) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360) (lf 62129856897103))) (node (node (node (lf 368657) (lf 17181802684) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 17046683653) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 15704342545) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3211583) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 131407546245323)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 15301656676) (lf 105016045559979) (lf 105016045559979)) (lf 186923151433796) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 17249067257) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 1572999) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695649) (lf 1826911)) (node (node (lf 1237015) (lf 3473689) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 123155503644696) (lf 11879702699) (lf 11879702699)) (lf 963883583378350214) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3408201) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 14631305306) (lf 855785096552530086) (lf 855785096552530086)) (lf 5302214727) (lf 62129722712165)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 188022797295638) (lf 132507192107217)))) (node (node (node (node (lf 1089541) (lf 15168323762) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 136903762043093)) (node (node (lf 401425) (lf 9482770504547611443392) (lf 401425) (lf 401425)) (node (lf 32438747488291) (lf 17046683655) (lf 32438747488291) (lf 32438747488291)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 118208171532435) (lf 3227943) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 136350717116456) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035209) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 123159530176596) (lf 106115288719529) (lf 106115288719529)) (lf 62127843418185) (lf 132507057823917))) (node (node (node (lf 1368199) (lf 1153058409375531192) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15033171973) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 136904298930329)) (node (node (lf 12013756563) (lf 3211529) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747289283) (lf 9371954918371161129118)) (node (node (lf 119307280507029) (lf 3522869) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 7084382990303170461848) (lf 125358956118106) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14430150867) (lf 69826438324327))) (node (node (node (lf 630813) (lf 8523735135) (lf 630813) (lf 630813)) (node (lf 819747502366670982) (lf 1187975) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691421857) (lf 120410617757850)) (node (node (lf 117108257235091) (lf 3358995) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 141302345490593)) (node (node (lf 32437539397651) (lf 3547567) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571348) (lf 117660227125306) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 130307900137643)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (lf 119311307530437) (lf 1144046262788145326))) (node (node (node (lf 647199) (lf 141304358969585) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 14228185172) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3326235) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 981886983818403986) (lf 3539273) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855784546461073558) (lf 15705047146) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448523) (lf 59930565189677)) (node (node (lf 12013854883) (lf 3342715) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 119311441748167) (lf 141303419347177))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c449182709a2b189444086a30dda184c30b85c90b0220d428584f29a27009c01185da9a230ebc41b4d0f8b7e1852686c32b072e0de2685ccbd04e1342635786189a0f170432d4d05994e0d0a681c8b9127d34061dc8321053133fe35b87d3012d33ee67d898e99fb33dc50f4cfb916227a44134cf9882601da67bc82919eb27a45008939068d33ce195839906f533c62ed8cef916e2652676c8b113761c12675c88f107133a62ed8ce7937e278c4c94ce5868e2654671c9b712793386500898e99bf319c49d4cdd908a295a66dc3ab04620a4a66cca051405335e3948cd5993a279a669c9eb13da277a668c6ad0c31333e26f8728999b25ec4f189ee923f279448f4ccb874620da664c837198f0ebc1a38a1e9983330450f4cc593ce20a2661c87d10a133060128023068d32fe1d18838997b249c45a8cb8997713242964cb993de20a265bc9f10a0625f645b897c996b1e444294cb389ca17d42be872899630ebc44c883692e327944b84caf8d1613942fa4cad872e3292655c4d70e5132a62df861d0c29329e4148c7398e624e2652c4110909328e195839d06f532861c18249068e1cbc64fc937193b28144e24c9b89621c1264cc8810c7e20e264bc5bf0c3e184a64ac7210e3e15b42664c8d8b1e3232649c2b70ee532464c789bb0bb61c140628c8f84120d8a646c309012d322e43f886c991305bc0bb81751912007415582b100ee14e404b4c8982de05d429e854300ee0a9c04b4c4b8a920adc00e4c278ace0b5c03b43e187c22f3c4208bd51896309a643c2b107e132161ec88549907159c4284c81903a0f7432d4c7f854e0fb263ec449088e025a63dc6f5103d31e63e88c7790f221b263ac9bb18e728044f44c718212041c6094c6f928e31b64f189ca91bf03142ec43e19896237c1f0875f10b131ae0628346988f0fac0e2865a985705dc32d498988660faa1f0c8df056e2a245208c4b07c220746238bbd10862f544c48c2b07d531a64f7870118cf22d44df4c6582020db2631c4b10bad3186124836a98ab040406985f70bb2314662a89989313290454488df056e0f846238bbd103231843b4878b17a21e445e58acd1836060c3ba884317aa301c5d7881d18960ad45658a87147e0f940608167032621d400e8c51012e19dc24385c317a615c45cf882313ce27a44f588bb116222cc4cc89bb13be17d42fb87010e0612c4259820906c62cc4109821b00c6231c46488a3114e2284469896d1312002427485a5020a1fb43dc808298c3237c625875910b130963b485910cb10f8646f83e107ce312c63043e191be312c6128661177a210c5ea83e110b21d6443a43e187c2318642c875d103d3096625865f177a210c5ea8c2510d62152612c8df0cbe2ef4625884317aa317c612886e98bf1d64433885298bb1acc358809698b303342ec4c5591762632626c7230e3a1cec11a4c1d91763072624c24f181d30d6004821b1869311e2e785cd0039237e46f8c47103231246268bd51086197c5de4c4d9892237c623881b07de0fc45668a89148211246228c5b0edd312646f8c4710360fbc1f88acd151229046248bd50892111c04b853b18a9311e46f8acd151229046238bd518b231143b98c5d07de0fb419c833b189a007262eca89159a311c5ea8c59188a1dac5208c5a98b3311c5ea88df159a2a24520844907da0fc419c833b003a31643b88c5b8816306a62ccacd148214fc62ac40b081201da623c8df159a2a245208843177a311c2a48c4907de314e19c833b003931262058c48988f1dc460d840b07de207432f4c2d8ed61dcc171856700ed237e6258acd1482237c0b58c5691bf2b345448a411872237c0b78c55003a0ce41f48c4718361daa46fca4115122ef44218bd511be007419c8c2c91bf31640bd81930306314c5e98a41151230e40ae88df07d2311c626877291bf121c5658a87147e2074199832d10b22d2c59887750f220e1c5e5882513ce27a445d88b111be26ec38187010426086c25085ed173e12cc2588063171a231c45188a10012033405780f7020e03e45d78af709da18ac30a4c5994822b340b38c5798362162629ca411512314c19c801d18a231565668a4102de306c61d4c5394822a2461c8acd07d206f4623876b0ee6159c626801d18a205bc2a38077012e0b84182820698a32ef44218bd5189f21dc42a4c4d959a2a242a48545177a025c421844717a9311e0de8acd1512290418480970faa162c5ea8c4710862ef40b78c1a989710045bc4c49959a29044218bbd0812150403b4c47959a2a2452087710ede1bdc37c801d02ee05c45de884317aa31163eb87d5012d235646a8c4380c6310645388c8987f1eb43954c3d9142002261dc6f70a921dc261cc6f70df2007261bc009186b018c45089f7118d30ce414836b1863279c617ca05128130b61f48c2b886a2de2614c87710d9309e42a8c2590fa2de2611c999184322ec60fc9e7104530764e2872898371e643cb80769833151c3588658982f0cb41fd83ea982b13ac2a1849e982709341278c118012020c45289fb11a9303e46a8082981b212c5b14c0b892a12443b44c09874a0562603c5c90b960072602c11b0c29300e07585ea980308c43904bff97f62d045fe838b04622c2a5fec38106ba2fee5a08bf9870e2c9a5fbc179001601da5fac02b0166064c0bc808500ed) (q (ReplayFast.packedGroup 6 0xcfc1e1836d0c4231c45624e0790de11146f74e018e521cac27084ff09be2b143108aa51c023816558839f157138067018e01155a0eac55c4e0394b6284404c80f901fa304a700ca5b142202641b68137026a06940638c128e5b02a405380a30c3e18e43a08ac5154a205414a829b09c21eac11f8381074e1cb455889cb020222d44a3836e9bff02a405380a30112021c52f8743102a0a54293829b0f5608fc26b83810e5a271445d89e710522b841d386291bfb098c00d84f89bf708fc3954df9841237de3ba87029beb1eac3d6886f10f22b726f9c84115b137c63bb8ddc9bdf212455a4ded8fc2204a6f5c8c700c537a610c8c9a9b8b21044248dc515c9379e4208ae49baf19dc33e8dd69bcb029c0528381070e378e23d842f1561378621a84809bbf034c2ec4ddd89621c026edcd990e0137661c988269baf19645644dd599d21c0261ec8a31879374e45d89991ba32b546e7c4e10be937366e38ab09b93208c0698dc913e1372e40b8adc9b9333bc2ec4dc78876120a6e2c4351569370e069834499cf12c43808ce70bad349e2e38d26930327dc4c04dc1892215942694dbf91261e8a6dec7a110a136ee05d812499f3105467c4db9873e0dda6dbc7a510a136d6641854a9b6721b4438843f191936c66d88b8d0c4a2e226d8c6290c762eba6d7c03d008218645414dad90a21e943d38dac8f4721443d187a11b5b01dc6d5c41510a936a61c780450271369e2e386589b4b10ec4384da3876e07840ac4da18c7a1bb26cfc41106bd343e3108d0e9b3b0c8423e4d9b897a1c826cccc751045286e1c38a1a9b2f0c1c14c4d958446364e12a82969b23095c1bd4d8f9466009c0118d8d8bb6362e4c78d73916227a44114d4f9a9e208a4bdc9e312f535864bd88b513de208a6a6c6790da135264138d131a8f33844f44d45876a20e26a0c23f06f534fe45d89990be934d621d837899171f2c645499d93da2672698ca05133133f664e89b899eb18b40758c578b7e17a251bc1c902b1249e07b8a11003e249c5298a370202288c67a8393143e28ac6be8a571a8a21144218841144e28ec525840702de315a67aca370202288c4938a5301ee209c67e8a5719ea28aa67ec025004621144208a27149633f40138025080e209c4f488b1137621643ba87910e0e290a692c0830852256646c89d712b134362ca86ea99eb10ec6868a1f004a008c67a495193f625424bbc419082e25da676c4e10e513376378881e946f249c52980f7146e33b41c08393071a287c5118a2b1a7234345138d2519b933b607b892714a6209c51b8a2b004e009401189e9116224e44c783470bb6287c51985bf19da358c52b4ced9416007c42288431082289c51d8a4b065a207c61c80e502ee030a50dc025004633da4bbc7a100ed237619683fb06b922be04188af11b9249e07b89270202288c6a68d31143e25dc1c0838f19da286a4bbca231a62287c6a6802500460d1c49c893d116222dc4bb899514560e8c6a04d319a560e745158d3908763522676c027004a20dc698873b12ee33b45214d158b461b4a664c9c5140a25d2493c0f7146e249c6a68d3e924f35344938a3f0c4a345452b88431476171c6b049279a9a009c0128023124e187c3148a33145e176c4c78995116222dc49e8347143e28ac1d78d35199234945118a571a72351a493cd4d124e28aa6a6c88f1455352e6bf8a429a7f34fc3148a2f0c4a28fc1c08027004220dc6a68a1f071e352c50d4d4d925228aa6a5c7410e76293c52185a31afe357c2834d3f870220e269acd13131e265445888b7127a33245118d2b198133c6217847e999333244bb8923004e00940108d4b04e2141c50d85a31a7d331e3668506924f359c50f8027004a008c4938a33068e33c449e4927924e22d449d8cc69a2b284450586a30c2e21c44368c8d036e3452493c8350b7e185426b80270042249c4bd8503145e35cc69a8d4d144536262d185069b0f123c2794d85880e21626c1c17707e11e763ce80769253104442a48b9917224a2492c9ed124936066748c9a9aff009c01287049ab71e846ad4d7d887634326bdc7b50e5135e6270872e9a63009c01087451a6135de3da872a9a7310bc69c4d75866611141f54d7390720e8c5154d719842280a67fc86f19fe21c26b7c305012d35b645989b29ad70e7441c4d69916e27c4413494f929e0fe269ac02500421d1469a4d67875e20e2663c0250046331a6b2ca011271358e2088d20999300940118cc89a97009c0108d4b0a0e168c5274d618d32184a663ccc7107135363148d4d1069357e4bb8d5d940226ea6adc7a300ed356641381391aaf27c46aac9b711f1354e39f88349aa313142f34d4f916627aa6a5c7411a96291a6a6ca470e8a352e1248a1a9a8b351421d842f1a93295c6a3c845144d35165088a0b1a86289c42288491096295c5258a3b10fa21bc43887d718b9350e199840107d5350601380211a2620e451986351a6334c45174d3f8e82293a69ec321090534ee20383ea9a730ccc1bc4d3786b61c8a69ac271143534ce636872e9a63140c2708a469a5f27bc696cc6d0e5534ae195839d06f134a645a89269a4f1aac2a386609a4b28445058435087a10fc513809710921ad4525887d188a21b2691c6990cb5348643e88549a3f1e9c03b4d1d8c4a346e44d88349a33187c41c4d179272) (ReplayFast.packedGroup 6 0x19c6f68dcb105a1cfc737c7a910a1372e72888771bda18d456084a515b21bf405480a7014601a40338dcb0e0626e44df88bb116a27144c985db0942149c26b88510f52205456a8e6d8f561ca249bcd31126d39962e781789bdb2af456c84a51cca2b0437e806900ce374c3d48e151bcd374e3188acd094a39b457286831bda1c0c6e989b89bdb2b6405480a70112021c3ba8e3b105a37b2736c4a515aa39a445d89b90e0639ae3ba8e4a9cd3138443f8999138a17d439486770f5621b2733c3a3156139861d3837a9c77222c6e548b1894a2b640628e3b154a398456088b10c822af4732c4b11b01398e6cc8c9a91632b8456c84a51161398631c8ae11163208c4f488b113761c0c3ba877715ba397e7258de69cbb0fcc42c4e5b876620da72cc7ad15a9395e6cc87029c77394471d8e5590fa2ae2729c82b18ea1c0a71dce3b10a939466f38ad89c9f12943814e4d90f2214a725c87910a13926653834a9c8f37742588ce89c8b1bec40f4e3b82562b64044806900ca28544248847156a2b2420380f501de178400c80b30a9a197a501ca03117626e43814e398fc2205271bc4d309f2149a713c7bf0e5112962528ab89bdf101c1b144a59ae62b8425283b9075e2aa410c8aac894b2b6410484a51162271c6b98ae11c4e2aa410c8aad11ba37ba713c0a701460a4414d823f0e822b7461f8ad49c472b3470dc5a30fd9386605380a3074e0a6a6b9cd730949263e20e84230902100455a48b78f7e1caa42dc397090913f63d5872a894b2b6427e8aa91c3213f4554885b04322ab41048ad9094a2a940758e44894b13f45548219155a082456c8e451c462b8425284fd1552386c1c0882913e222dc47c89e71176250410c8aad018a263c0808e38992312bc380498f870204d41348ab9072e0dbc55848c786de09a409a48a391222142450c0a50146021452f80eb06c20544198832b0251216e27e8aa904322ab41048ad91c2e216c71a835c90b72b644c784fd1552085c1068219155a26ec560877d1c2e082452d8a11013202240348065142a216c5528e371c4e0d8c64880f10956006405580b7016600242a688a11146231c031866b0cbe2b2271bc77d0bae17642558e249c4f2b6427e8aa91c33086470c8aac90b7053c71344a589fa2aa410c8aad13762b6456284a51c6e1dd470c8858894b08244dd84fd1552086410b820d1c462b1470d84a515822ab44c78ad900ca285471d80c506b203c40558e47159a188c55e8ddd0eea1ddc56e889110b5391e3be8a5b1422026471f84ab0012228445188c700c619bc2ec4e3f9c821c0271dce2309fa2aa410482191c362ab437e8e3500d2019c1b1832b10aa21641e388930f5112965528ac515522b845568e3f078e186c566861d157a01142df8ad90822391c2f284a511661c0456e87751126216a252c4af094a38ea723cad91c8b385c1b14e43894217b2720c77510b138fe5568397157138f6124872e9c770e0452d8a11013217b4062882b13e222dc47c81391c76073c61b4e3b870204d407c8e3995720e5c5584e378c56188455e8ddd158130c64148c3106d9386e27e8aa904322ab41048e1a9c6b104455c4e33865e0cc400e477d8efa38c625987009c5f2af4716c4b10bb538ae0328a1506ba0d9419880f091e7250450288f29b9702a405387750eee372a714c4e115a9389e70c83629c4b296c50880990192034461b4e2389fa2aa410c8aad0412386c710c3af1571386e56c8e171c35387e1bd881f0402097270ec88b10a1386e1ae8e19880e37ba70bc32d1bdd385643b885089fb13f456a4e138c52187c55e84b1158137f605480a70eea2356449881691930e041b748b38eee1c02452c9fb114922ae46a80828e5b04042fc44fd95b21cb456e87770f5a13f2453ccc90a0113f613289bb0412296c50880a7014602643808dfd15c2208c4f389eb13e222ec45988b7138a277c47c872b0e521fb43f7823f03de12242aa84fd0ae60b1414888c907022ab410e83b1073224444898917154a2ac445188a71156380c45088bf12d2002402584b51c23032409a4dfd894237f455e84b11582187c3188ac5159a383627085a30fda30744ed4dfd8152029c0518089010e297c3148745052a0a6c29383a71bf92326132898f1272296c50880a70146026441189e713d622ec45989c513be1cac39487ed0fde08fc244855509fa0a441c08e0d114e229446489650012018c25a80cb1c1f0d140c785d89c1b0ba404c892f06253826084836c8e5b2b64396884110f22b92703c3b305351cb63968e058eea2142700c23f1c09373605380a5070e373455c4dff819e0d123e0c0d30bb51cb64dd8209014e028c38084a11bfe2af42588ac10e5a2b843e08381052208fc7008e058e56308661089c49c030e0456c80a7014a1eac3df8ae51c022ac41c38ab9194a2ab2700cdf510dd1f0656c8209094237fc55e84b115821cb457080a7014620a44f388bb128227143e08291047e1cac3d587bf15ca21bc20e836b156237d621d8ab88f832b6410484a11bfe2af42588ac10e5a2b8441489f1116e23e44f388bb138a25042528e010f561efc57287c110de10741b58e048f831efc57287c10f56381c5588df5083a38241db8aa51c060db26fac7bf1bea2b92704c087010a10742278e09155a382e20388549c132ac452d8a110132))) (q (q (ReplayFast.packedGroup 6 0xd0c55683b3073a2aa476c8ab09edb21fc42a8401157136c604b8c7d1b613a7e2268db18d6e21c262ec8791c961fd441b8381106a1fe43ba83f3127e12c474f8701137226fc50289e312760d141a180d30412298c50c8ae700a20e9c14a8aeb047e3b2a49fce4b0f420fcc3e987d10f9628c46d88a7b15e2356c0698195068a317449f8b8b12be198c4cb85d896331f443e9887916323db47258f711f061fd441a861f1472356c2058b5f0f963e1e4248bb499bf086466f8ebe9f072a745dc80970b7e17a47c185ec9f0b2a7404b4f838116187435b8d8710e2070430c4f6d8f963e0a797cf2f0c312c663e58f6d16323e0e5d28a351c96356c2058f8190922d7262ecc5d1efb196c32e849d0a992c663e587d11632392c7b887a10b8217b40178f771ab63dae0ca865e96331eac3e58e4b1ee22c642f78f6b14922f846ad840b1eeb21245b34f6b9f0218d43188f75146229047b58a3c9eeb18c431a8d5b08163dd45e1884916c13dd67be84e11dfe19e44238bce96331eac3e58e4b0f421fd43ba83f310f212840178d5b08162c647bc8f75106a3e065f58847178d3dfe4fb88d29eeb3dd47be8635108e2faa7bec84717252c6601784a1067e2f9441a88370c6a177c1c084cf0032006c24a881f067a0e9c58c8f7b84321c0466fccdf06853de62708f729eef12442a64f75978e18d45c54f738e5233f43804f718056066c6ad4f6d8f9629145ec8e4b1ab6102c4248b649ed7138433c8efe92ef392c42a8f6b12ee16fc7b68d5b1edf00ac01785ec9edb16fc0cd84190bd2187c59d4977947225dc5964f6b965628d44bb410b8106042c46c89d711e13da620e88749d3321f474c4f679b8e2ac27b2c44506fd22d645a87309ec71cfc7984f61847e1cba77bc0a90146135c2708ef69ebf3a3c40f4f5d90da2b927adc33306fd38ce50a8a5f1c653cae31a8f2a932327b44c849bd93da26f247ac9ed11e93d6644188389eaf1d9c330497993da25e27aac41d1de53d4e3df8ea89ea30fac7a7c8451569329605380a507020e1c55c8aad112632924a5c95f12953d363b383f09e97100423d4f49817e05e27a3c823199a14027a2c5c7103d3d0e195881e9e830ccc40f4f3f8eea1eac3b54e6d9cda1daa79ec3b708f53cee46f815a9e7304946dd8f3781720faa79acc39103d3cce636899e9e6302a40518a5f011214ac29684bb09f13cbe27980190036126c19e881e9e5b02a405387ab0f7e204c3c58ad89ccf101c227498f814e029420e898f1cce120a4c7c0a7014a263a76cc249008a09c274bced91d2e2ac2795c73919753ca66b485f4997702a40518cba9e4f278c4f04f2589c23c8e2d185009e430cb440f4f17810e022478b4d479046351c2eb48bb8cf222ea78fc331103d3c760448069003607dc2a587709e371e6c05480a711163c66399881699c716fc3074995932a338c1a24f178de21f7278ace8d06d93c4e05380a5075e3292788c3f310a535ce6b98ad89e1f0db4638836a9d330e046e68e991559235e46b80829e1b0404785c4e10bf13c262708f0799ae208a656c38d07262ae45588cad15593c1607b81509e072b54780c4e11dff17d44cf89e313961ca277ec10115893bee4218ae49df32ae46d2c87d1b4926d64db89b49def149455e4d739ae63bd63bb87029de703dc1b64ef1814a028c1da86391dad3bbe07b85fa9ddb08243814d339a66267a775c883014e029421d83a309053ba607b85f69dcf11144374ee5883a22d2771c08514be04f405881249dc328144ed4edf865a0faa76ec41d1db70fcc23d4ed9814a028c1c08387071a2ab455286211daf03ac0ad4ed5814a028c08d83a902b1371e05380a510fa371a769cad91da31eb43944c938df2324a767c77510a53b3626b8e6c9d9725044e2836b0e561074764c7ab10dd3b1e08d8d0e9d8b03ac5524ec3878203ac1e34ec19d16207a75fc2190e0522d64e588b5128e0daa75ec84715b13aee25085249d7318b46a24eb78fbe1da275ac7750e013ace7538eb19ada208a757c62910753ab606983469d571d145548ea984921caa753c5a30d9d25164f689449d4b1cac751ca071d4327b44e44e9f84320d0c66f8c9a9d3b046c1d081589d2f0294051838107263a5a74dc7b515a93a6605380a50702329455c4e97954a3a5608d8158995b029c0528cac9d2706143684e91849a1caa45dc4e10b4617d44cc88bb135e1b3a747c067142a07e411a4e8d934226dc4a44e8b802e006437d4e8984922aa2628c4e1096217d462885d69d0f126c24a85269c6f02a4051808914be01a450a8e369adb35b44f54e8584320d2a741c2190e093a0669889e699f733ec2ec4e7f810a0194060817a9cfb04042fb4e7b8bee35a66b489a09cf3019450a80b701e539de4c68e75820239ce45d89990bed24de08080d30bee24dc1a24e719072116c0438085080e35ac2274e3b8152029c3e58e178f16204a6e9cad9094a374c71d8703137222ec4e28e511b961bf405480a7014601a450a887f102a2b543d5872909ae138455e86350c82149c5608aa509a6124c0698495155a385c40f4e3b8eee38ec56e4e6f87e60d0a6e9cad91ba6379a734c69d0dd5374e2528ad91cd21c0c3bb8add0e7e2af464d8dd3158139a64dc88bb1cde1cfc55e8e6915a939be41686fd00d2019c7374ded8cf21b3a6e5c6fd00d2) (ReplayFast.packedGroup 6 0x271279bc34304120a4a625c1b508e63ce24e2cbab080238044e28c3986763cda4e2c843173a171c53f81250d5e06ec62583ec8edb2e847d98bab1c022e6c53f8a350c56013408a8c39174e0c843a1829b0532082411f81f5003a098c27682ff060e14a429584a11b82125440287050eda26e45d28a050f7e27143954c4b94fe28d44208843174a2e74625865898733ecc5d58b9b1f2a2ea408a804d0c5604645d08e0118722d127dac4ed0c1d30e63da8a7f158228d44208843174a2e7461c85c7103e0cb46298b2b09da0e1c30788250d563eb404b8775056a30ea7d9cb9b14fe2b0443e8c4590de21c435b86ad188a2e744238ba49f5b27a44f78a0113c626ec4f089cb0e061fbc39582091f593ec635688749f5f1cac7d6c30d1f5708fc1484f9597361d143148f949f5306cc0c881e49f4f01340f0863d02b13e96610872e9f47224c5d34fa1912a2e7a7cfc7ef04120c341484f9d8e7620da700c39f1c022ea44478837073e0ccc1bb827d1f37100423e4f998fda3b8677089c49f2f1aac4218b9c9f2b223c41e4f3587f60ffc0794e019c022e6c41189ef13c6272c1cf833306ee08fc5d18d39024629fc5608259012e3e545d5872b14fe28d41cf833306ee095c69c8121180e2e8c3df8f3517493e5635a8f949f2321bc43885910386025a700ce0117560e7c1998377174608fc69c80f7104627bc4f389e3140a272c4cc8f911f2b13f443a4f918cee17da700c39f06660ddc5d1823f104627bc4f189cb1c0235e45c34e01873e34e470087ab17461ed45d3832101ee1d0c7c98f91173d3e4e44e85b510293e464f38a0513323e3e34185f69c030e7c7008ba29ce739cc4f34f8b897a14a2700c3331c020dda7c4c4c70e3930b61f883e9032a30b23cfc3fb08f51e763cf879c9d8303047604f6d8626020c7bf892c9e5f139c76cc92d12db27dc4b64e718f6a2e8a733c07300e21ea2726c5c110aa341c229c65905c60654641807688a3114c04884509b5f13844118e810bf5357e34086d30ae617d267fc46d08c20dda66ac07300ea106a64ac87f106925de4128cd50e5d248e1b0835d033603c23fbc439022e0de2383cc95077f00bc39043238e0e36bc1df803d007e022c0468a6b19460c8c3028e4d0f163b62302c4111ccd0c8e1df870714d621fc43783230fea39342088a76864721fc43787ab077e2a4401e803f0e0e29ac6518a6f17ee248c53387cb152a092439589c7140226ec30287f7011a36bc41b8835075e187c1918a7f0eea1e6c6af8a8c92471d0472d43bf9eda181443f8cff1eda21fc5fb8605077e1f4c17d886d0d463e2c3a083bf05f61f4c43f860510da1a8c7b68bf71f16248c409870712ee292459a8d5b1917106442a497790fe18145fb8f6d1b5e0efc3e982fb089621b43518f8b1246204c3c5897718fb2d444238b4892ef21fc3028bf71eda36bc63e83bf0fa60bec43686a31f16322c49188130f1639c45b48977161139c643f860517ee3db46d78c7d077e1f4c17d886d0d463e2c645892310261e2c73889771d97212c5e14e718f1639c24bbc3bf087a21fc4bb8381071220e43168aee92ef09241df82fb0fa621fc302886d0d463db45fb8f8b1246204c3ba8daf0e0e20842f88ecb140a26e44bb8d5f908e1c042588b8a99171ccc5df884b16c922d6112871e877f3db430280970d6e21fc6458c7d0e0e0efc3a0883707662cdc4248b24877f3db430280970d6e070443f8bf7116a172427986170c5a113421f860510fe36bc7b680970d6e21b464583be8647393440b841706450efe43f8e4b10aa1fd441b83bf0832356c5268847147922d643f86b710da070464b8c8b089a18147b68c7d083a36bc5fb8f2f0c26186431684d710a21eac3ba879b0fea20dc1c083b31f1239c47c788b517462e446af8afa9f1f2d145a18aeb1abf12c402287011abe140a7c4cb4d17ae2c5c45ac249116936be7b6860510fe17c435685c710e221b46d787d3012e36d60de865a8e0f3db443f8bf70c0a17c419f87070d5a171c438886d1b5e31f43e98097089a0704797493f8f362142383c707127d35be01f8d6e8e0f3db4302887f0f161f2c726886f0e0e0f5c63e876f002a36d249fcf6d10fe181449f8f891f1b1f4c223886e9f133b646d84f6d8d6a31e276cca85108e2a5249fc87f17ee24fc42a4c5d805600bc2f54bf78c52354a58cc7330e4924fe43f86050e0e17c472582e30f361e843fa8837106a0e043168625127e1ab42e388710cb606f40ca8bf6927f208458c87cb127e3db41f984b118ba2f045e68afb0cc6034c4ca85d68fef1fdc42847078c0a21fc436886f0d461ad435b87071db220dc41a862d0c523e241d3844f05f63e2e40788150f4216da7c4c33f1f120efa76cc87f0c0a21bc43686b50d6e1c1c35687330e82248c76c8f8988963e0e53b80969db30fcc22782fb10261dd43c58ed91edb2f644238bbe9db339c466f8383168139c65898e1f908e2c6a4dfc5bf0c3e17a2491c80110a11c1e21e8415012e283c6ad88508c0b21fc0328067014e02a478d8e3b1c962154568877507e63db4383886d10de20543a08aa90c0a2ab420d8eeb19be0e0c558460590aa021c0428a5f1e2639c422788330c0a17f41958e1e8e0f1dd443f87f515aa20dc41a83810c5a18a470984a5154a2af438389bb137e28044f189231276)) (q (ReplayFast.packedGroup 6 0x1bc43c88fb319b93b3e33b86189d5f166c3f84d2f9a5e2092644c141077238045a283b715e6365c6444c418626018c620892e991332247d1496793ca259a644cb9b02820e041dc8ba91c022d141d58b2b104a27bc4f189cb13c227a450089bb08da13ec1328abf14fa21f45d58e71112a2e7c6298ba3133335dc12789991af5314e4218b9d0b8e29fc5608a350eea1ddc5d28c53056a3e2c32c8c890cb5314e1f48c3b18a530e617582e906d5271615a83e893331c0c38087ef0fda086c24483130b363cba4b2c3f3018a0d1249cc9fb12c9050661c8141138a24e41868321062e2e9c75789991745312e200885693332ea47008b4514fe2b044cc8fbb175621bc43886a918953abe61c8eae927338045a28141138a2bcc0808c3908fa120c1f983fb03922cac1c28eaf175220a44f489e713e2280450289b71272250447c834306de3cd41048faa9d5f1d1441b49c5987238045a281411d5e0c341908317174e20f47678fa7174626665d48b9f1046279c502899913de278c4e589e1157e28cc53e8f91175635dc6bd84e509c631c44e24f91957e28cc53e886f10e21eac33b87f10e561ca42cd84e318e217da767cc39107a01340a08a7f158228d407b8f911756271431e81e102b63b3c23f483d8e8a190441e4eaf809a30e47008b4502820f2c55f8a7d08fa0fcc1fd8b2b1d5e2ea41c3882313d227bc4f38a0113c6281449c89cb12820d0c104829b05221d0c11f8ba3174e0dbc6bb836b02123e6a757c7451d5d3f16059819301e53f0e0fb823a9f7301340a84db183fe07f41f44c399c022d140a0888f18722bcc6cbc1011b2d30e60a08db11f72223c1908ba71f4e2e7c5d4882318722e8a7e0c04d0c82056261cc9eb13da281c4f789e3139638045a2887d17561a0c61c87b51aee0da44324fbf809a2bca7dcc4011f7238045a2814108f607244478ba9104627c44db88f91e6a0a6443e8bab1f4608fc41189ef13c6272c6bb8ba29f7338045a281410e8a2ea441189ef13c6272c3a18ba717462afc5198a7d10fa2eac6bd8d7709ca138c6388c389e6b010c0268af302020e3409b4db190fa36c45d54ecf81623cd2757c641107536c607b8141111e30e26cbcc3910fa2eaa61cc895138b2ea45cf86830edb39cc411414197462e6c7008b4514fe2b040a0876d0e7a3ce47578b2b17520e1c4e28c39175620944f789e313c2100423e830d06422e9c3da8ece987321bc4388fb90d6a01346d883171b2d271639e8eaf175238045a28f3916560e1c41289ef13c627844e2830d064211c45d3887d17561ed47db49c58e7a3ce45958e01168a3abc5d48387104a27a45008939138a21f45d58a7f158228d42008895187211ec40d881d18a63ea425e84ed093e0fb438e875f1f7b21045d24f9b8e5625663db87b90857020c4ac842a938b18ac026815702b2031423c834704120a6a3b6cb9b14fe2b043b689c51f2e2ea47dc8bab1f762e9c1908f9a9f772bcc7008b45071a1ed441289ef13c62784200847d061a3b3e76787ee9f7321bc43885910d6e1a8c6d8831708fa120c1ff81e49f2f1d14314883c938b1db40a08b9b111e2ea44e2887d17563e8c7008b4515e60e3441289ef13c6272c4f089e9140226ec3da8d77047e3e5c18684711f6f39043f74f9797422b0451a829304121c0c3bb8ba50802225461c847b065a0ce47d4823b055e0fb24e2cba91c022d14579838d104a27bc4f189cb17421d0c5d3887d17561ed46bd84d7138a14847d68f95880239027c5ca7f15823e5c42180970d5e2e72603c81d180e3cde15b83e8938b1d0c5d38ba915e638045a2838d104a27bc4f189e1174229fc5608a35080222544e28c3907d20c343f78777174a0adc60386149897164404b4c3987d63ea423d49c5903a314c27686148edb2e840a08b9b0c5601340ac81d5138a18ac02681591c022d1453f847908e61db45d48c390e860a6414d823f03ea098c10482ff18960e1c5958c6b865a0fa2625c82512ee27a426b8a010a5226ec2508704987328d4315804d02ae05640cb84730eda2ea423c8e01168a29fc55f8a3315822e9c43e8bab126220941c38b2b065a03741f488dd03ee0b4c00e807710b213b425c856b0a4924c63da84fb04ca27a44f78fad1402278c3c08783137627844e58d771af608fc12784d70522082438284a1091212d429289670b2a27943f8893106251db63a2883a828338045a28b9b14fe2b0451a80f70eda1cf479c8b2b1d5e2ea40a08387104a279c502894106de08fc7ca873d023218ac026811505320a5c18b8225012e00742778f8a82831cf47578ba902822eac7008b451e722cac07b8c6b15e60e1441289e913de279c4f88a0113c628144db893913c2250447c836f047e3cdc61c8ba706420a6423d8043039204da61cca7f146a1ed46258c3908f6049418681bb0fde0fac3ba881b1f6531ae79c8b2b0e7a18ac026883b17520e1c41289e913ce2804502893912820dbc11f8299052e11e41048c6b02b5050639e8a7f158221f443788710d6e1a8c35a8db1062e0c1c23e848305320ffc0a081e49f67314c25e871c9e6f0fcc2388f369e7308c446e476d9c0229fc3b68f391f2b100423f8c39036a049279cc76d173604644e2c04d0c5629fc5608a35080211f423f8317063a076c04b807709de169c292856d10ad1db67d98b9b0eda) (ReplayFast.packedGroup 6 0x724feca77003927ee537801c93f32a2400e49f7953a00724facaa10039279654a801c93c729ec00e49d794d600724dbca63003926b6548801c934b2a3400e49a194ce00724c3ca7300392586542801c92bf297c00e495d94ba0072046c08d0039022e045801c8083010400e403f807e007201dc03b003900c6018801c929b282c00e408f811e007201ec03d0039018e4ae806280132574004493592ba24d248cc95d123123164ae88c491ff257447f4083935a020a461c9ad118523364eb88cc915b275c45648a993ca22a248ac9e5122923be4f288ee91d3279447448c193ca2302426c9fb1099244e4fd891291cf27ec473490993ee2422495c9f71255246e4fb891a91c3280447040af940202ba487ca0113492436500894c91b3281446c48db92be236a0d8c95f036123464af88d091f7257c47d448d936e1232485c9b7134115864f1856083e7278c0f9484d93f22132484c9f5109924064ff884c91c727f44264561930e1582246c961091907ce48681f291c3242c0f948db921e07ca46cc90903e506c648081b0815f238405748d191c602ba041c8db0105233646c808280c7234403148cb9196018a456c8cd00c500264568008915322a400449598f6a2562638c03518e1304e01b8c129d8302fc7604db3808236ca738c6f11ce13c760fd8f1c9ec718d47b14fad8f5a33b241ec3bd10793cd639d8f349f530ef47e047f787421fda69dc32d1a7537361c08dcc821b00d408641d1813a074206cc02301b10c4e04f8312843b009410e421f804a087a087c035021d094e01b825284a300dc12844e78072139a274c03909d112de01384b6896b009c25a45a581421692024c0210091011e01080468097008402540d78046035a7d3c2d31f853e8e4478c4a9f17029c7c54f3987563ce2789c88f1e253b563168ed49b0f01046c34e3b90f238ea6ddc03d1b7516f605485bc89f3010427c44f5808213d227bc04109ed13ce02084f289a300bc26840538076014a2dbc0a90b6d16ee05485ba8b7302a42dc40ef805603ba078c02b01e103ce01580f2864b029c1924329814e0ca20f1c0a503c507a605281e8809f00ec02741eb814a07aa028c03b00a1079605281e4991b01046464125807a0492093c03d024d098601f8260825300f409444cd805e133207ac02b01e90c9e0538326847b00b411e41e7814a079a12fc03f04bd098e01f826284bb00fc12e44d3805e134a267c02f099d135601784d4847700b411d4237805a08da11cc02d047108d601682349f4302947d44f9b80563f127bbc5651eed37060178dc09f23088c11682ba9f170b441934eed809a05624f6c5470cb127ae2d3852493c31e2c42949cb8a8e1da24e4ceed11b9144622d88548283074c0a08461086a2eac2888ba110822e944a0c79110b1144644985109263013429545119746223c5d48141085e2d1421a8bab14fe2b042188433012e15c420e8265157e29f45d38511170e3e843da85a3104627bc4f589e313da27844e58a070fe21fb46bb88650592093c3448f6c8a232e8c0a0843517562e9c3da8463111e2ea4233842f168a29fc56084310866025c20e8895173e14444a089ed140e21044328931174a210c33b8683173a2e6c2e3862b09de349c30c80b9024925064e489eb1aee209411f838d1f7e0a62498c865108619dc3418b9d173613bc290c5c70c1d144644a8b9f1746050421a8bab0f6a223c5d4846308c2144429088231c823eb2288cba3028210d45d587b5111e2ea42318467085e2d1420e8abf14663e2c5958387104a27ac4f3893113da28142888a07128221941b686770d0603dc30b8b9a9f172e8c4478ba90282118c233842f168a10d45d58abf14662374145893110453dfe1c28c649e6b0ee441b4f2f809a056a746c75f0cbd274650089d09ce31e4c3b485650e3938060df83ea828305040e9478f8f1a1e3c03b4d978eea1fba66ecc1b10a5322615783e898a73dfc0414c4585ae0aea603c6a310e126ee2ca86d2828305047d1499985ea0bcc1b548f9831a0d120a0c7a3175205045c3887d1756100444a8b9f0b46208c4f789e313c239c472087ec919f018c4d688ce91a706e424147a3911e074a215c101070a0dbc74685fa83a7100442a41419c022d141328abf146629f427d814107020ee41db83ab17522bcc5958c8908562eac3d181011052279c4f88a05136e250447c836d084a109c73986830d22020c46c88d313ae27dc48388bd009604d409b80cf03a51e8e5d18c8913322e9c5608a350f4526665cd8c4504ca38045a284fb02820e041dc8ba9076e2bcc1d58b2b191210ac5d5882513de278c4e584011332188c603499995e610ac5d58b9f104a27a450089ef13c6272c4f089bb158228d44cc8dad174126665cd8abf14fa314c4cc4c078e52135c53f8a351082210c5d28b9d180e1a643074c4584ca38045a284fb02820e041dc8ba9076e2bcc1d58b2b191210ac5d58ba30f561efc3da8ba5174e0c843a1878b101d10ae1e58abf146629f442e8ec9188a040441489ef13ce27c44f18a05136e272c4a088f906de0db41788ba31d221ca427284e319ba06942154cdd826e04cc02580c7117e2296452800892d326b44b44c4594fe2b046228b9a991338045a2814107720edc5798d9719122e8439e887d17562e6c5d08a7f146a210c5ce85c71f7a)))) (q (q (ReplayFast.packedGroup 6 0x168c75381890da543862af8674a1bf1b4c2d08674a1bb167c3bc87eca1b70cd486cc6f9103d435e1c89051209a43561f98e408a07011428150d3837e197a822c621208943460e888cd120d433e36985570da143362ad86cea197064c05980ee91f32d044498b5287ef0fdc47c50c9892e161c27950c78f221c8a6ffc3f71bfd43161358730a18708fc4f78c6d0e6143062e39038a17f0e444138c7320bd42661c89098a06f3fac81b50bd8c6e4272619c249186542ee5568011002a004c4eb50b9a06a1caa822c5bf02360df41bc8335066e411453f50b78b7e17aa85ac2f121670bac13950b18356069409b4ca7994e0d12857c013134142b600989f69437286c51150a78c42429a855c0ad0bed42a64818c0f03a2166436950a782360de4687837d066a0cdc2f3848f007d008e48381d08043008c01089270269429653a8a7d20222982851c82515bd428608d8156a13f141c55d509d8992179a84dc4c30bcd42666539046a12f03341a450958b8e18b481c5093908a2cf27b5c85110aa17047b58452a1230fcc42a508f96721ed459a508d98a6303c8248cfb0bae12cc2558deb01962292845c4b10a0542262588d46a10f085c253cc53181e412467d80d1019237ac25388a4998f41246ef493d927a3554677893b12f6034c02284b118c6331c6d450858de21c7a841c1fd057142064228849202d41fe121804904e1419e3209066a0fb0dac1248be6a0f718b41d45079866a0cdc4fa50778136027c13a507585da0bcc1375071904e27a46709070a0e7314c6078deb209212cc2ee507198a6235c6078deb2092129c454906f819a33ea253c4a70bad40261b689992012043276acab1154a3b54562506d8f6a2922835cb810f6a2df2834ca450f221e6c52687af14a1419e39c8834a0cb28e450c904b8776412a831c7ef0fda0c3c7f550618df20ab43b5505f87ee03541a2505d8372120282dc015002200fa82cc6f10f2a1c8a82bc0450a0d41563c085a10fd9414e3c88df2a0a30864682504d84321c227b5c41519f2320c2b6865f209a17b233ac063135219d2229c85510a2114c32d4e4d90aa214417185c11ede39347b587910f4a01dc0ca819b0cbe17b4827c5891eed3dae42a885105c617047b78e4d1ed6066c03b8c830cbe41360598fcc9ed70b8c2e08f6f0bd217b431a856d099e01dc2488f6aa09718b441c50498cde19b4621504787220852822c6150c2613c435f809104b933960698ce51bbd1676336859ca0871e1403189d4a0833fe4412503f8c3e20d281ecad3151e22aa81dc5bf0c4240e608d8612a06f074436a5035848e090c608496398a6258a819c6210bcd40c6332859d8b3a1b3a817c7210e3a0b8411a43f582360de210ac3f5042a0d0a816c96d12c540ae5f485a3172540a63c88850a04f108c63050259cfa2d4a811c4c91731408631b8522a03f2f643df8bd6a03b206c1bc501b8722209280cca5515c2402c5f543a9875220e2808c639202123a647488caa02f29645728bed20162e1280ac0a1013a1b4a564cac9002a00440098960a02712dc004896aa0230eec41c500f908a40364258bc8a017214442a84151835402647788d6a00f0cd412e50059906127c2b68850a0070744800c8ad120d3ffe33684b30bad3ff64f782491a593fee33185d89ff32c2c1c88b269fef2094583cb0707160e445914b07960a0e1c5834ff5908a210c5b04ff39fe63fd45de868d175d3fd633e868317593fce5ea8bbb0cf22f227f8c2a90edd3fbe35a86b700293fb62c1858d0a5530b615b8c2c9fd716842cd88aa9fd303b4207835e8bf704042fd4fe79fce2c1c1ca8aea9fcf0e341c58ae69fcb022404286be9fc706e40f2479d8f3a01dc7f0c4cb0e453f7e1818307040d1e3e15b878f0ed53f763c787689fb702542c48fd98ee6297415c4fd78b1a162424f4fd58116023c35d4fd3808200f430a45bd8b0616f27e8c58d09f13f3e2118b409f9b06fc0bc4fcb8e022f7a7e4c8b115a13f1e38089a4877f00b41df4fc58b4601142824fc396422f9c71e8b569f8302443ef4fbf8b221f7c7ddc0910d813ece016802b06c11af637c832f103d1ae635e80930d713e9e047808b0d813e2e3fd87ff0ed1350e2e186f7103d2a860e18126953b13142924a998976149254ac1c302512a46197881f03f60d72546c35f06ca0cbc11b40538146014a544c5c10bd2179c0768f7702f2197a542c00b001a0cf2541c12106f129ce00b833114e529fe19e803d007e0df253dc07302f129de016802b06c928f60fb8a3c94e70394537c36106be0b7c11b4a6b899e179a533cb43066a0cdc4f14a638a92127a52fc739107529763b482d70ee528f61698234803b294400e4a01947228024ffca3513fd27f651689fc93f728944fd49f9948227e24fbca5513ed27d652c89f493cb29344f249e39462278a4ebca2113ad26de50c89b6935b29244d649a5948a26924d0ca1d1341261e514898692c328f44b04a0f885e350a04bca15012d257e50a895e92bb284c4ae403b805200ea018ca0d0061253600f894c941700b47d34a0585ee3e2a029c02900a5013e014804e80a300a4028404981360122023c09b008d012e04d804a809300cc02440478066011a025c0330095025e5078096802b005404b40138026025a008c011012d007654c801c94032a0c00e49ff94fe) (q (ReplayFast.packedGroup 6 0x17ea8a8c2d707dd453e1f582d507e145363f6914b99a620928a4c1b30dcd451e76f83ef060231128a2c2310e3d447e40c911f0e0127766ae89dca28706e40f15141888a0fa2606c3e1181944fe11887950f260d741b0819b00ed44f61f08b62a2772b34009801113f130d61098c34a27317c4397823f06ee0dec2268126a26f0e741bb5135875a2372899c1bb024944c61b682f106dd44be0638344a25b1cf402685289fb3206c7ec512b8026005401e512983c2056a893c4dd0be94496015802f0bdd448e30a858d1b0d44863188cbea23f12842f3509f8142026c84f5063816203ba639c0c5194d167e34c90628587224442a42a381a63764639834483e307c416182a28ac3167c2b0511d913632fa88bc199220f0b8c20d510384323bd2876c6a50d42416a872cf270fd9438601980371516086413850df8142441a86bc0a501521baa68fc7a51a3d42fe83b8219159d42d63788791005a00bc3915099814a02a4377507d83c2189c74e50638b8e114a826c039006a17e2822c6990dd140de2d280631315406e25987812099390e1c88b829b87132438e4a378092424a483c5c711e318ac81c48d984861caa466d0ed0ed51fae2f384d989220f3e2b284ce84eb432c2f64049908a4204024888f17090906270850082ab168c27085f50263440c2804049908a2c845718a9f14ae2f548408bf3072204c45d5901b13d227bc4f389f1213242fc6ae8d651a5226d40aa8bdf043241441a383cf170a034c0668c9b0e061c14449855d095617545f888cb115a230445489070092236413a82410fd640dc36781a70da90556422908109b22114098815517aa2c845f9901b13de3c9c4f4890d17564204466889e91bf16842ae87ec919b2c845f886770dfa42fc84c8ae515c62a7c52b8a591092403c5f687910de225041f98cf90aa2150446787710ed219744e9829d0f5605743c383d3035e418a0aac845210213645ea8b2117e62eac80d89e713d233846b289f1136a233461790bf21320e445728a590796227c5f888f102aa198c7218bc9109e104c67c85c710922fb437885410ee21da432c865f060606fc3558013057105565818ae314ae3a9c80086d10d9e2e640e485a10c5622b448381d1034a0db45ab83a10236237c0aa48f1913e2fc45ea8b2117e62eac80d89e713d235944f889b5119a2c0c698839115ca29645dd85f701ee21245f687910de225041f98cf908da0d0c51b82091732131c39148cda16a370a098c845210204c426cc893170909a626c85f4826321145908bf3026209a488588f1119a2f7a478c677108a2fcc590839117e220944f38c2f2102227c8228b0311e23fcc81d907d16ad41164228bf317e221145ea8b21072220944f7897b208a442c4f48d650bda03141a290b587e6390e4a0842d90922fb2134c84517e62c841c8882513d235946ae9081113e09a4216884516062c845f888f1201d256e26482f491e30e4441289ef18da27a46b28ae514b2256c42c87a50f4e01dc074911b0c4223c45dd495b8b820fcc67c8345099603142f648f195ca29644a0885917da1e943d3807701d2446c31b8b991f5a2f9a134c84516422fcc1c8882513d235946ae8269085b2f7c10c8347018a10b480748cd872220944f48d6504320d1c0628d5d1c8510b62e08e4284d321145ea8bf316420e445f8882513de25ec4f48d652102411413483f3109e0d0c1a28209018a1c8c40c85ec84d321145908bf117e60e4441289ef13d235946ff904713e226d4793884b04d10bd62df861d0bcd09a65ea85d315c6295c4a0885917da1dd413481cd21be1b42134cb2115c62a7c52b8bd5222e418a098c84517e62c841c88bf1104a279c61789ef12f63c9c4f48d652102227c5718a9f17aa04c40d783cd20a20d0c1a28bdf018a42d425084c91732168c2838501208a09b413485790fe20bd404188cd12b623c4216836f0be602b408650b5a21617b2822c4a1099243945cc4e439c86435a1fbc6210bd104c64228b21072220944f889b513de34a44f48d65153e295c5ea83cd20a20d145ef80c507ee3acc5cc84c902622c0c811c6370bdd04c682383911bfe1b4436781cd026242d488243f7908a2c841c8882513d235941e6905117be411c4f889b513ce34c44f7897b1e4e0fdc811884b0ba62b945718a5714b2438433a85510aae33e482287eca0473594590839107ee0d1406290471096174c5718a57179219d42e0855b0aae17b482b9022a23717042f451198b824272822c2f5160610745718a9f14ae2f5452c83cb12822fb43d891190c9e19946218c0f084206ac5ab83a1208a17dc5dd5119960610742e98ae515c62a7c52b8a5921c219d42a8855710b21fcc3d3830d00ee076c23d83a1220210845ab51178f5a2f9a88ac0c502ad297e3208a5ea227159432f51118b462c32887c93306261fc2886c71f0e461ce42664dc3871e370a885c5bf0b823fca884d03b1585441e04f87f0a20b02847f551039a6225d2880d01521a21b4a81eca47207943fe0ab8159032e079a87ec23f1aed43ee2d187b50fd943e64b784e6a1ef168c3f850f59f9a197a879c635213943c62c3854ca1a7434c32c50ef8e4628f43b850ed947a1c7a875c66f21d303542ec4a3789f6168c0298643146e1b4a873c5cf066e207a872c5a320ad400636886cf034607442d09000a1c7) (ReplayFast.packedGroup 6 0x21643ba800f001a002c8e78f3f13de31b47938371003a206c017802d148a41a439089410fda29342d189e32343468445b89aca303003c006800b23014766006800b001e476452c91dd2303108c4c3832d13ae109c2128371003a0d344fb91cf1e7e21044f2836713fa45f44a08a4510b21dd440e8f6f146a460444a8a4113de3c9c4f48ce11aba284c506801f10c21c0c3f6821b0426166c84651dd801e0034005867706e200748e78f3f13ce33648ec8a5920da21928edc3db0571473e1b3800f001a002c1a691cf13ed47668e49180a3af0c342ca87f2a3ab1a7443851d3912a21528e8c259086e0df28e7c381070e27f4510917d14ed47368dc89a0a343003c006800b0e7a46844d651cb90fa27f28e4c87d1459471e62181ad181d47165108a1923870eb453b51c18ebe0fb21b8c371112628b28dfc02f005a0efa618c2b50ed50dc61b88a2c91a7003c006800b0e5226b21eac3d508350efe3cd872286e30efc007800d001646fc52c83710fa61f443e58097149a10fc469887086e3003c006800b10da21bc0e2841d06e2200c21e8a25075a025c4db86b5186228e28dfc00f001a002c420884513ca261c3c58c4aa37b0d1c37f85dca377073c36a4f3f801e0034005834d104e27da542c02f005620742f643bf805e00ac40e800b001e00341df85ed13fd234e35986d9908e25821dfc6d9145a0efc52c8851100621bc43887d30fa21fe44698096900710d421d8a848f13078424143bf801e0034005834d13ee28b436c89d7103601b4014802d236e27a44f78d5d18da0efc1c88387143a27ec19091910e860ccc1488737146226b411f8259148a12c445b872b05721c0479f89e4877f0034005800f145a46dc4f78c6d13d2357440d806d005200b41df87890e6e0c843a18a45052228c44d6823f096222dc395870113ca1eac3ba876b05fe0ae419982628f130034005800f0db2275c8db89e91aca206c017802d1342200c1f98343043229143918789210321045264803945a0034005800f0db2275c8db89e9077e2684401847d083a279c617885d2375200e6b2881b005e00b44018723148a0864788cf1106850efe006800b001e1b644eb8a2d236e279c61789ef1a5227a46b2881b077e29148c889a104320d0c1f991bd061a09bc007800d0016268442e9081130e0ccc8dc8a24a37b003c006800b2322268442e847d083a46ee8408987066628941b591b9849229228c8c029005a46428dbc00f001a002c1a6882313ed46d64208a58a35b0864729519f838a06fc1f651938d4e31e28c6d18d13f54646190829a8db31b648c88a589e2b17dc51c46d98db23c5435a86b7012e1f4c437843d14593c56438886d0fa61f4404b843f14591b661968a290db2464c43646d99472467c1958a2514ee01ac015802900162a5478a8c311432055c0a886d922e2117c43787d30fa2025a618c00f001a002c1a689f702020e346184f158cee28e4007800d00160d344fb802b005206e40a889b71cfa04041c68f14a33f0cac512832d145210742118a5910de464e3e5919ea2f3226c6b3434d869a2884195919322f1469e8c58a58a3270d3451083af14590d361a69183911e28b249ec219127a0d1a8bdc06d005200b414b829b05f20c9a49dc34507e638fa1a6c93b069a20d4007800b001a18b44db883722f628d440d83bf148a18a41c080d3235a460c8d38a1c869b28b449d800f069a291440d802d00de45ec8868791149a464c1999065909228a21a6c34d146224ec8bd8a350be212c4516906501a621443ba8dd4a36719dc8d8cda514b146be7028700a35b270c68191a9a1220d121a6c00b001a003c49d86290e721d1441c8a45134208648d489c31d7e1dd41a68852a3530e0449d917b146a17c4681834701a6419451650a1805600a485051839bd228c249dd18314722074007800d001622347b7885110aa28d43ba83f3235220dc41c863f0c7626dc518918113f60cac4eb80d312760e3c50e8f9d1c8e291249dc0d3001e00340058995068a12c449d8a4518da1ccc3c889ad003a3eb45265181a30221528bcc32d22f146ae4228a58a3030d9c8c051a9a306223442a834da3020d34036806b06660e8c20d51a7877228b28d2c15b02ae06d40f351a3908625828d0c2491341467e4248a4ca33b1ac48cdc84b12c1466662c821b0426465e06a9195896612ac61b5183a30628b44479193a2fa21528c8c32d2315463e0dd865aa307460c52c918d8666462e4228a28a313162432f5185805600a40ea811702a1460e40e8f6f00da01ac43b885110aa460c1958333083636941d1843b199632fc43787f50b2246148c381170286025c17e8482a30f00ac014837d02a20c1c0ea8096a30b0e8c036806b00162a847f1864506fa120c3a283070649460e43b8855230345f4516517f865a261a8bec00d00161044200833ca2f7207430f8c5ca2f32a148bbca77082228b28bac4f30c3145ce0f581e30db206dc43851718372079a8b7c61b18ad45b610d87028f2b1e543c98076a2d703ac1af4d339a6617e2664c4e1008a1cbc6648504a2d312642c084f8a2cf138c2728c10a2cb105c20c8076a2c7211c5f651619c9a21548afc8510812102c2b68076a2bb198c6ef515b81a633842ed515982de197a8abc0c50bd1265606989950bb545562da852aa2a7123c27c45fb8d02))) (q (q (ReplayFast.packedGroup 6 0xd0a348c691224d47e641491f79d02373a8fac87b10a947ce0da8128a3e3186c85b51ef8cf239f28f6c61f18b939de09981c90dd114c66ef868d1ced01be298840100de29548dcc88f10a924f6069893c91e704d4479836ea36f18fc8db51a191321cfc41f50818e824642037c06f144b3cfc510406f944a01bc52c853123720e1c007800d001626848f68821104a27bc6368a45080247bc840889323414206522879121014686017802d0e4a1c8c3788a4d23421d3a8f7ca45196a42028f6c3cb04320e1c41289e91aba35948d683470686062c509801f059e0fe44aa88cf0aba1c128f5c2ff057547a621380fd06d9155e25785570a01473e74085f8a3732894298806f14b2003c006800b237226dc005800d001e0f2c8e789ff2346479e017802b23cb17042f651cf870e20944f48d6519c2473a8f1c6d50272168c02551cf81a60a8c1a382cb239b034c509801f1b92176c0c7855b238b0fe48e1c8ad12a546e65128387104a003c006800b076e471400e806f14b246e45208531080228941c38821048a284c036802b0052007c01689ef13ce31b46178d31238605440ab81d5239a119418b847907d20aec04b8cb50ae2473c14b89ad0e8e1ed46bb87290c5628e434184e323b331c42fb51cf801a098a8e6c00d0a6210045128245005200b4148823f06d610741f482ff04c5471629884010052003401683211b3a0a4421882629b3b224c6ce51c393ce30bc1db8531080228941c3824500da01ac014800d001600b407b836d06de107411f83eb07d20a440dd82f7025205ec15d80970b8e1aac4f651b98a6210040158029001622540f0912908fe05443138433025131762df8c5ca36f0eec894519d801e0034005863f0c7626dc51884b1132944a60158029225114c603791a68917122c298519b92960dba8c6cd691cf901be8c6806f001a002c007887d10de10d421e843f1452467404b518d80de21f44364c9987763262832c4e50e5129de08485f680df2894832806f14ed3c568cd882894ef2884007800d001629dc4fb918d14720914015800f001a002c0168f1506c226b41d583ad134226dc41382490202466e4f38c2f06dd4636510843f0d6e21c4122802b005a0d84236836280df003c006800b20ca10fc0378a010d6e46aa8c3c6190c3a13ca037ca2520ca46342f89187236e21f4006800f0016024c4288855080228a4037919b0d661962037c00f00de1d5c2a651b7887e003c00585d10d6646ae43e8870a30f003c006800b14ee27dc1c3882913ce34c4520819f0f5600ac01491ab0b82258433c8e7d0bee286407b81d5230e054a8d5c7ab18ba461e524800f001a002c4fb8387105227bc6368e912356286431b9186a35727c46aa89e71a6230bc006800f001627dc2f88a41070e284c506801f0256040473e864b22620dbc2fc868109f609248b38c53018e22f40258134a31b4194836c43f11121aa44384a77887e003c006800b110621c433b86b7038606e451c906d136e39f44cf89a318da252c08087ab0052003c006800b005a29dc4eb838506de08fc8dc8a1d07720a5c4d68745230f1ca48c0c4e1146141b601580290776054253bc245005600b453b5065a0da0c0c3eb9064a2fb09241c58d2ea0db01b400680970faa0aec832ca4d048a4194834c4351f6710041f44f3f848a00ac016841106c53c561228381070e36ce7d98a2094ef0ebc1b04a1587f60fa2401c38105210d3617e8324848b0d3450c91b713ce34c4005800f001a09144fd832b142a296453b8a851b6628b41d08da5100616448c34db38016003c006824513f60cac516887d100621ba542c0f702363c5253bca1514b20034005800f048a27ec33b8da514592856007800d001609148c6434d903a3dbc51a91b713d23594007800d00160d344fb824513f60cac4eb833314520e4c069834507e621544fe88d390fa46aa1b8c39305450916007800d0016473c79f89e7185e46041b68a1523b227f407b881d048a280430c88d306e22962469c87d1b650dc6007800d00160dc400e906d001e003400591cf1e7e279c617918106da03dc8ec881d048a280430c84d713de31b4469424594ee0d9c006800f001627f48be91cf1e7e279c617918106da03dc1b591d919b20dc400e8109020228648e191e314b241a45428a19001a003c00589fd142628340158029039243440a88245076e2872834c7bb0d222192542d1d9001a003c00589fd06ce45f48e78f3f13ce30bc8c0836d020228648e191e314b2275c0848a7713e226d46988cd913d233846ae881d1426283400f8a851ede216442a8a350eea22545208d5f20d21a0c380870310ca175410d899920e52a168ec800d001e002c4fe836722fa0d344fb91cf1e7e279c617918106da040450c91c323c6296407b89f1136a2a1451a8d47238a278c8e68a410d061b428f1c87d100621c28e6c02b0052078431e8152a38b003c006800b239e3cfc4f78c6d06e2007440d802f005a12c452287230f2229347d68a4894ef473c79f89e919c229dc0c7818b150a176451a4a7786ce0034007800b13fa45f48e78f3f13ce30bc8c0836b13d235945428a35238a0d145108a77075647328e2c0d501a247128f0c87b10d9477e2aa85570bad47760c7818b0bb147263158612a303460452c91d9083a472443851a1801e003400591a0a0d3) (ReplayFast.packedGroup 6 0x48962ca8526a0a341444d052238d1a17da406c5ad101948867c78a38a43f0efc6f48a44a43712c48d7520b8c62220441c4f6f8b7e3dba8c0c87910e13d8633c85f69b6728b4007800d001626b4007800d001636cc4ff921b13ee0e048bb89d7072628641c88a1d005200b441189ef18da482c31b86211ec228c451c832109c24602905c00b001e00346d9920a9ec30efc014802d0c6e18845188747147213847b08296a4370e04037800f001a002c8bb89d7224a26dc1c78a1d13fa42044d6801d111e448489cd1ed14724494006800b001e01bc1228a41243618d451884e123ce258433c8eff0bea1ed44cf8a5918da44e290dc06f111e32fa892c63922494286850806ea42f21142178986a14318b4850521394b201bc83ec42f231536ce006800b001e0e0483e8a5522ee275c0378245242629644fe843b11060de46d989b7071e287490b81c310e136ce0378381048a0034007800b13fa10ec1bb8883230a485c437800d1b65485e0378381048a0034007800b13fa10ec1bb888304b221c443792158b22025a909c00d0016003c83e8a5513fa21143d18986a363223c41b517b8a8e1f343b45129805200b414b823f00de003c006800b003a45ec6bb9214a0fb208c516907d148244a450c89e71a620e0403790b500de484c08d8a85147219dc34191b0a42701bc1228378a253003c006800b072628944fe507d93ce34c4524907d145928861b08a20a0fb20842e98381001e00340058f05136e0e4c5124f0580de00a483e91290c7a3c128dfc63d225146d63ea86b110e9469e17d8326a3071ed44d650b5887610bc8d34f3390ea1fec4384b198742294608d8d38941b111443a48f784ba024409343bf805e00b41df8a5511ee29443cd8b1891ef0efc52a88f7141a37ee8c18836941b0efc52a8a0d00dd23de1df8a5500de23dc506c3a3145923de00683bf14aa37ec39d8ee10e7228c4007800b216a29344d6806f048a0dec8c1800b038246d407b87ad141a20e447b862d147213847688f330bf123de52085a3038203dc007800d001626844eb806f136e049c1c7804523da28d4069813511ee3c9c3f6877513fa3e8c21d8a37145146d644688390c4a18fc0934ee1860a09726fdcdfb145939be77087f09bf701bc1df8a55048a01ac006800b0746223c1bb83791f3a20e412e809105f2120c0a181270c4a07926d9c30704b928360378245005600b41ce8360877f0efc52446098ca6152a1dfca2d001e00340058609134236cc037802f005a37ec4128a5113de27c46368d55077e39bc40c86f10e521cac526879b0e4a1cd451884e109b6137c5008a0d1f5f10ec8da4a0d847e0034005800f1e7e275c037824514262834017802b003e0ddc1bf83a101ee26dc0228135026e031c069903513fe07342f5861b148139be6fd91bf14a10efe6fd8a51005e00b41df87ab00de1bc452687bf14b2221c90c4dfb801e00340058609134236cc79f89d7104a27bc636806f048a37ec52c843b242639bc394872b0b2a08fc1bb837f07423ebc3788a4d108e25846d286ad15413ebe007800b001a26dc07b86091342091c26b8db3104a27bc63688d913e2355479387e3104209145098a0d005e00a400f802d0e461c8440f87750e9e1fbc292826b0c0204d451c8127018e3eba909c06f1bf6296421d87ab242321f44374faf833e459a737c00f001a002c30489a11b663cfc4eb882513de31b479389e91aca45343f8877510fa1cac42982671cdd36ce1228381072236ca6fdc00f001a002c4208dfa8c1301bc017800f001a002c01689ad13fa0e7c910801d104627bc7938c6d24261cf451886091f5e28e42708fad13ca1bc4391877500de0e7c014802d242e46067b082909f5f3c9c909873d1462003c005800d135a091462e85bf0c3629042d18faf103d1826037800d001e002c4fe839f244200744d6882313de3c9c909873d13ce34c441082450c123c148c0811b23af0de469c843b234d46060378821001e002c00689ad13fa0e7c910801d104627bc79392130e7a1824636921b0c993c16518802b005228e4324864309c2078478285f88c130034005800f135a27f4910801d1046279c69889ef1e4e01bc1cf802b0052182450c90a102ae28e407b91d7230217e2304c00f001a002c4fe9221003a01bc1cf921113ae26b46ec89ef1e4e31b48eb8a310c1228e47d68dfba16a2792304c06f001a003c00589fd073e48444eb89ad1bb227bc7939221003a475c518921318da0914017802d243e29042d18faf0e461dd46fd87ab0f6a296421d881f10ea18241bc4faf98da3c9c014802d0de229343d68faf0fe14886037839f0e6e464290fc00d001e002c4fe921113ae26b46ec89ef18da3c9c037839f2426486e90d8dfb0eea487644a88509bf701bc1cf8029005a485c6fd8290a43701bc3d587b514b2222490cc43b10dd485e0378245061a09f43f78db90f6a485621d8a58a427003c005800d135a00bc014802d0e4a1c8414d87750de20c3452687ad0fdd475e0178029005a1cf4392829b0a5a1dd48eb521180de0914015802d07320d82863c6f1218d483e2af85d680df01bc516520d90ca0dac39385f4a41744944ff5209888e0fa2903c0cd11a148168f38960a16f188485b5203856a0fc2900c60d0a4947fe17f876aa3fb0ad422383f0a3f70aec1f75127a122)) (q (ReplayFast.packedGroup 6 0x2074522877512be272460d89d719d217a42f380e9094226dc6348dd89b6735743804ce98016257c5228c1b030627244eb803d103a010430c8a010eea00c44ae894d0c6e18bc41189b713f227a44f789e713e20e4c6ae8d651e4e34c46aa8c5d0bda03140c986dd05460d1c32d821b12c219e47b085f501f626b42719167187a1ee482a8dea98bb12843804c5780161bf43f18a4512be215461b900b13f930de171881d0f52399c26285e70bda18dc61ac35301dd2a1631b81529493002c40e8a4894b315942a54a5585aa476a526c2db064d29164288859148a27f2524c61f1fa52916005841108c211b42008a7e948306540bc4a39a34627d251ac2d3057128c6494887d13ea1044514ca2910b128b61c38d04945328744e4c00b12be306c20c87750f221e6442a89fd10fa2722512c84b130d19163a28644939310644fa89c9237227da510c32d08b1272641189e91aba272442289869393106419689c9075608dc1b1819310aa118c69d49c993922692347c00b0d1d287642089e494331a0c3674a1390f621424ddc4b3095630d247bc5c110b225942f648d39966138c299848c89ff0efc27f880d206a303c13782c91885203612390750e551b7607f85f7034e04ca347c895201513fe38183bf842e083461b42a384260d1a13ec43b048b0e7c1be4097820204ca037cee106f100b6069802c80db21e4437406b8376049a016c4b119d237a2015c4e1003f19e42fa400f93761492006c0ff0d1e17da005ca2d077e291400f8db300de003c006800b07460e5c1d0839f13ee275c4db89a1104608648d689e91aba33846b2802b005a2962017c12306fd00ae43e802a805b36cc007800d001621144218d0512c20b3c8e6802c80570efc52282191d7e1dd47884029943a097200fca2d005e29648c5800f001a002c516801f236227dc6d9802f14b2209c4f38d3109fe27c46aa89ef18da01bc122842f1a72283c2008377037608fc0148fa108fe224c00e8d771359007e516802f14b20034005800f003e01bc0158a550e8a223c41c86290c822114509898711ee34e2015ca2d005e296400f8db300de20ac4f38d3109fe00ac520809720fa01ac0f2802f001e002c00689b71e7e275c037824506f20ddc093806d14520a8c4ff861d18b901b6122806d08020fa423f847b05fe224c13e8324854728dc151827d1db5025e516802f14b201bc122843906f203dc0919220805f01bc122843b1b4a20340e18378805728b444a8db31056279c69884ff13e235541df8a45001a002c0078f3f13ae01bc1228029087207641bb847f09060fcc13e90508053002c516801f00de00a431181271a72462a014ca2d112a003c005800d136e3cfc4eb801f1b6601bc122802b005200bc1bc80f7024e315c51a80d31ced00be44a806f086e025c2d486e4805301bc83e806f048a00bc014800b06f20ddc093860d0d42149404b86dd05f2120a27fc01f145a01bc8c2880d237e13fa406c06f048a10ec6d2887d06ee21bc183921489ff2904516806f048a2964909837901ee046c910402da3ce27fa00fca2d1b6601bc0158029001e00340058a3109fe27dc41589e71a62007c51a880d1472234c5208643005a28640ab80f7150a3e3c8d948d3803e003c006800b09fe27dc6d9882b13ce34c451688d31e0a2922469c01f146a0efc5228a310962003c006800b09fe27dc6d9882b13d233842ed8a2d136e034c512480d9462007c51a800f001a002c27f89f700de09144068379023626dc016c245005600b44698a20943b0c1c8ff48d3877e29142588db31056456c4f4480d945a42d4037401f9ede28b40378245003e03dc8eb401f945a003c006800b09fe27dc51c8db3003e20ac4f38d3111a62964007800d001627dc518880d0cee36bc524480d80de10ec1df880c91a7002c006800f24464812406c871110e1d1a27fca31145a36cc0378245001e0034005917713ae13fc40689ff23da44944698a1311ee34e41bc8a290876012247bc00d001623da509c06f048a002c1bb837b0872049a469c00f001a002c84089ad22720072406c3bf148a0034005800f22ee275c40689a10432487c4e18d03111e449a406c3bf148a12c4520800d0016003c84089ad003a223c2d191af077e2914258800d0016003c8bb89d7138233bc4be850109c2280485087c1136d13fe1df8a45001a002c007917713ae28c403791b7113626dc8908a350962034c674800f001600348bb89d700de226c8908a35077e291425887010eea20e442983f32339007e00f8dfb14a9007e5188a2d1b6601bc1228029001e0034005802d105627bc636801f143a0a5c12c9191047e26b400e8d7712ee44a452c84e10e560de450087ab0246025c35a8874803f28b4512801f1b660efc522882b13de34a44f48d5d145a08644698703077e291410c833f14621dd44068a4d149201bc12284ff047e3ebc1bb480d8016003c0068a3104ca01bc12289ad101a0ddc11f84ff92ee13fc138480d80de10bc21b8439087628a404b8a370f9a227440648d3877e3a0c522401f9b660efc522882b13d23594516800f001a002c00e917713ae086491387750f021e0c005800f001a275c00f834703160d0a00fc00b001a003c4eb8a13003e22b44a9834307e60fe44698852a44f003c006800b077e29146d9882b13d235748bb8ebf13ad) (ReplayFast.packedGroup 6 0x1284798870504322aa41d2897718e22ac2774c0a501463ba40a951a3a31642625facad11046279c69889e919c221742f8808501122b3436091b323462fd42508ef70be92fd6095882313d23574043808501121c043ba88431592019c03488591a0e2fd420390caa367021c042808900d22b042fa8ef70942134c6e085d70926198c8d4c6591591468e2f4919d810e021404485c12333210c564519181d617a28a9c52b22a614b28c5c895157125de412897713de13846368abd1aee1d0c56e479f814e02943cf480f8642203a8c4c415183546161d3883698d7101c63543cf98160f3a037c06f06f545fe00c80f0a2ef0adc3b8516186c20d740cd9160a2d30cb41ae84058806101403b5165865e1bd41b0835d0e3e1c840cd856d22c30b8c03b49d9915e27628afc339067627ea89fc3ff02de067289cc5bf0c3e179a895c5cf0b9a27ea894c32d22d5449e0c8817aa24b2154428840b19f1322e6458c1aa24310fc43850f3887a21ba876cab10026004400a89faa1cb16d444e86eea16b009c0128708a14f209463a88b2a14317048c48d06a10302f4550507d954a004c00a8011136d28662d0866d143141d640e837706f607040934e238a5a45a42944609833603ba2f0c7ad166d17464388aa106fd02de11f873b15a22b543a28abd0e822b744198e23105a1d0403380690e761ea442a827b15a21d1455e8833010e0224614886f016e1274131801b03fe1be40fe87730c12207a24ec06700ca10ec222841a816f1dd4043808500ce101c302825706560ae41b080c5016e1bdc4af80e51c8e2b0205bc773103e127405b85e10ca617f42e84e238eea1eac711505b86c202dc4914e238e56271c7508d5d13be1c042588ac12416388a828c0a701460a5441982909f570fcc20e80a701460d0c22d843b041208645588aa91f560daa522c87b1489402e24485f49fbb021c04280890b8217d433c8ac88017002c8b04fd58016457a7e9c00b22c93e9e00590ec9edf002c8954d1f8016347a3cac00b0f2933760058cdc8b3f002c2cf4f6b801644fa229c00b08a53c1600590a69cef002c82d4e6980163daa3cec00b0f3937ee005900a8f1f002c3c74c2d801630b2046c00b011936fe0058fa69b5b002c7ee408b8016022a01ec00b007929fe0058a7e811f002c047403f801600fa6adc00b1fa5010600580409247002c4914cf98016356a634c00b1b59316e0058cf898af002c6df4c278016309a626c00b189901de00580769837002c60d4c358016316a524c20f188528e684c863d14722a92522c0a9014a39a251cc0d31b9a201e41489e91aca46a236cd1990bb111d6005881d008200ec4af8a450eea1b644d28e77186a11d431a89f7100e007441189e91aba31742f685271ee2201442a480780161b644d28041186a39dc23a863513ee29143ba803b18ae208c4f48d5d18ba149c2b58a4888eb3c1442a8c6900163c1442a881d148a1b647d785ed007e30d44d28775011a00ec41189e91aba1c0c1048a3900e203b44eb8ebf13420a5414b880708ea0c9a51cc00b135a39dc78288550db2269441189ef1e4e278c522877512be356c60d801d13ca28e43d686d71bf61fb2782c00b103a291436c8faf0bda278c02089ad1cee00f44af8f6f03360d4c00e8c1b01de27946878639140227dc61bcc211f5930d673b86d9148a207461b86350c7220b47d78c3510a930de0058e770db2291440e895f1e0a21547ea85170bda3dc40cd8c1b186d3f5678288550db229144af8f6f0e8d30d62f6819b18693ebe2b684ce9edf20743d08f711e7f133c2f64f11a1ca27ba782c00b0db2291401e80410ffe3c145008ca90e8d3c160058e7713ee1b644d28a450ffe007451c86d70be2472c7d34e7780161b644d28a45103a010401d895f0bd2179c250856d099e39dc6ad8c1b003a30dc4f28855149214ac78289f71b3222ca782c00b011600f401d888f10ee223441781e713ea0564422917f01dd39de522881d0bce1b6425085e9134a1dd40cd88550e02319c4f7882318d327dc44789fc9493002c36c89a5148a023c402801d0b76223436d8a3913ed1b660058a45103a023c4af879b0f22347c3d2801d13ca153436c89f7149243cc50089e30b7231a42f48e77032e1964373896113f226b433c8edb8f5a3c02634c00b103a1b644fb90f313c629245008a450f2227943cd801d12be347c3d3803f011a00ec31889f90b4631a42f684a1135a3a0e27088a71da131a640d85e501da066c42a888f106220b41938299205d1b66005808f148a1e443d2854d12be347c40e803d00821b6473b8c691952132431785ed1faa064c32f4e778016023c52287910f4a15344af8d1f103a022c7e985e90326066c32f88551faa21ec3614c6993c629143cd801d0f2227943ba882313de3c9c6368c69135a3eb43d68a010fda45bc6fdc5a313f131a60058a450f4a1b6404787910a9a257c68f881d0116064c0cd865f10aa1b5c8e586be8db3002c52287a5011e1e442a689e5103a196436c4a3980161bf440e8a4512be31a46fd8c1b0f2e133c2f685e7001600f440e80410c3220840cd80e903262154325865b10f628e26fdc00b103a023c4f2884712c219646f4c5670a9931a637e881d0fc629143ba8c6913ca399c41189e91aba3f1c42484a1130e179c2f6832d19d318dc0774c698016))))) (q (q (q (ReplayFast.packedGroup 6 0x3d45708089010e021407290bb0726208c4f48d650166197c3ad88f69b8b02a405184c90a4d1f863788ad91cbe1f8478b8e2115ca2ae443e8dc510dd1f8605480a7010e02243cd8811102e21e43f04e5f8e163bd456e86f11cbe2b628d4c8d918793bd656a80f515c2208c4f78c6d0de22b643d6872b047e1c3c38580a70146214442c8ef5230f2aa41488efb88da2ae277ac70b10b2214456a80f515c2208c4f78c6d0de22b643d6872b047e206c8be8e9b956233fe67f8ab89c73208c5704e3782ee0fba6c5cd8b0bb138b625080a901461bcc24d8ad10a4a12c455e4e19903218ac08a91749c2f1bdc40c91869c0b206452d809914221ca439584d70c322b142708caf09c62af436e8743206a2aa26e5c819185533f640d839f06f132868fb8822912f19dc33c91a881eb3284572889701ea2b4478b887710a221bc42a870b23ce20da650c0f51c422b4244bc0f51e362b4207accfd1036021c042808900d21bf407a8add15aa225c30f86351c5a2b1455e80c51f92138437c86f712be039405890bb1c0a372c4198741155201bc10c8ca1156138160448087010a225c0348cfd0dfa38b47e486f90dee257c07290bb01662b5431a8abd0c3e2b142708631159a47fc40c875b1c0a197c4dc8ac91a62007a6e5c0a9014e38da44bc0f515ba1bf467e80a9014601a490f8897157a18a439f8dca912f03d456e8cfd112e374c5628ad901ea2b741918de6912f03d456e889719fa20b405480a71c2e03d456e889719fa20b43fa8850912f2b5407a8add19fa02a40538e19158a374c2708e390f561f2c3aa8eff15ca205c3418897159938e605480a71d35386607a8add0152029c70c8e391d371e2c4084e3981ea2b7405480a70eaa38de44588169c3303d456e80a9014e021c044888b064638e26e5ce370936149a322c7610cb103d656a8dcb01ea2ab43f186fd19fa206c40c80a50146021c0428067011201a47898e1910a221543ba87a90eb61d5420386f90dee272474d8ae5185221bc33b844f23b60e7435d88370cbe02e4059815100de38b43224e9b81ea2ab470c88551c53101c7a74e199b962b1456a86fd19fa02a40518069105a223443b8acd15ca3a6c3418ee9140e3a846bd8ced09ae2af431a921f0a4d372e56a8cfd0c522af430f8ac101ea2ab46e5922712522ae26e5c77510a2216443b84071e9e2b9207ac6fd19fa029c0518067067e03d470c86f91b9608ec70987010e0a1dd410c8aa910a220c4416829a9c332b642528ef49b972b1456a80f5067e1bf403486f71b962af48ff84e11c0a019c032885110b2223443b888f159a2b9420d8e9b1af61a0c75191ec9c0b1be4033833f0dfa08ec67e8819010e021404487750eb61c0475f84b115522b0482886390bda098c8658e190cbe02dc77d8ac89b971bf467e86351c6e1d144168aa91c0a3afa07ac6fd19fa296c04c8a1100d227044e18cef1a0603d47168ac11c522af431486410c762b145528acd1bbe034c33785db1b961be437b895f1c6e02ac3a2882d13762aa442a838f24530fcc1a54e2980d233f437e80f51c5a2b044e0897d096248a4552862d0c7e2b1456685a31c521402914c06919fa1bf407a8e2d158212c44e08cef0f8138b640c863523fe17b207ac9c112fa33bc4dc8c9d067e1bf467e806700ca3f2437c8ad5047603d455e8e2d0c3e18e43188ac5154a2b3427085a30e5e141411f804520a22aa2716c065067e03d455e80c51c5a2b0207ac6410c6a03d2913d227111a2b32913d2150f6a488643b8ae4a43f12542694ee99d36210456c884523da2ad26ebc819015202940438085011201a433b8ee90dce2b14566860f0c2619f46eb849b1592153432d86f90172257a67eccfd2427223c55c51ed8df21bdc4af881b1032021c042808910ca210c20e8ac902ee3d3432f4dd79032375a742c1770cbd38863788df299fb20d467e870b10a133f641c8381106a2064043808500ce02240348ad12426215442883f30eea1ea437b8e21217633f456085e70bd2447c26780c513861d146818e85155133f65688089010e021441a883924262b74428877523da2b9474d806700d21ea471090bb15aa1bdc84c8acd0152028c2e984d3242a2af43a285251552135c75f8cfd1af548562d184b10fda27764ee8700a42747b457288510f1637ca8f6c835103201a48f68add0e661cfc56a8ad1157a47fc2f38ac10962214419187750fea2b14380886d137219dc8d95205818a04e28ffc495099d378605380a51bc147b642a883910a2019c3f18069106a1c2c3d4875510de479e22d8ab8a3b718c431d90d71582473655e84e12399475e1918ac51e36374c56851cd896217d43808d5d1335472e24a8faea1af2b1435190d6a37f02f409451b7814a028c1cd8158a34710943de8864a17334c43484ef782b60564058812897eb2b5452d80a9014602645088ee9104627a44f789e719c231b466c8d3117ea46cc55e91a3158217dc2fa84d709c6139477b852b09421cf439a85db15522b7485587b510ca06ac85c51b39a62373a8d1c5f11e621cd42648add1dee1ed460e4ee98d062b34052867701521b9a5fad1a3159a1a0c56891a3159a208c4f38d3113d233846ae85f110ba022404286c1014a028c04c808714222fd455291b31dd203ac85d876d01ee05641c08d3f09c613842728ef7157a) (q (ReplayFast.packedGroup 6 0x2b0441189e919c2483c2be8ca50fc22b4437f877501ea2b843228ac1104627c44da89ef18da27a467086770aae17c440c8a5b013223bc39784d70c1e188c3028acd1356204460787c70bae198c34b4ca589f61f8456880f515c21914560882313e226d44f78c6d0cee155c2f888191c42395c25984ab194a1cbc39584d70af2139c307860512dd32963f080f515c22b4472b877510b221443228ac11c4212ac25984fb104627c44da89ef18da19dc2ab85f11036206452d8099047e23bc39484d70af2139c30789710c462b3440888d7049e3a6a408c8510d122042477c2f311de38145728dd70d12188c56648ef8afa1dd44288a5b0132303c3028dd71023395457246058eea21443158623154a2b343028add11262ae2302c64515821f84568809914221f943c190492376310a087c7e115a203d457086451582208c4f78c6d13d233846ae86770aae17c440c8a5b0152029c04c808901ee06b4309861909ae126c279850d0e521cbc31586230f5615f41798aa5159a235c47786051c42395c25587751c0620440878add015635cc37c895e8c0b08fc3228ac101ea2b843f08ad114b6029c0518099142208240f7829515520e5484345578fc22b4407a8ae10c8a2b0452d809914222b1441189e913de279c6ae8ce112f631b46988cb30c0a2af464d8ddd096213846e782cd0bae176c394872f0bf2155c0c682f3238d181604488030fc22b4407a8ae10c8a2b1441189e71a6227a46ae8069243e206405480a3010e021429385250c0a03dc2fb8677194a2b746b986f91bea1bdc4af8ac91bfb02e432d4df58bee19dc05480a50cf2488c5668ae510f61baa652c7e115a203d4570882313d235746528dc790a21dd43c58e4e994b21e44488ae50d062b32514c893125125de043823f04021cac12e82630f561d0c1ba8add10ea35dc5724803893613e2302c0f515c2208c4f78c6d103618141c0880306f60de411f82011dc21d0c56e8d7712772b94469cdc71571200e1c089e91aba03d457087e115a202940518ab1194a0e341c38add154a2ae45568d7302a23a6420886f90dee03745148ae48c0b2b1440186050eea216446988f79c6a2ab2469c77510b20fcc07a8ae11a0a1f8456880f515c21914560882313ce34c44f78c6d13d233844f88a5b0132284425286ff059a084c3a885d70bb6157c06980d5019a2a944658deb0c7a22a44c08acd0cc6234a302c7e115a203d457086451582208c4f48d6519c2357452d8099010e021450880890e021c0c25286f90dee257c0558605127623dc85d493b95721f8407a80a7014a1044494847b11260eac3a446058fc22b4425286f90dee257c055820901ea24ec55686050e921e2c428885908c22ae2302c0a70146021c042829107320eac30284569277191456087e115a2296c04c8a1111ef1b644dd85d5031e0d12302c64501ea021c0428399076218148fa8646900703d4570881b010e08fc100825d04c609fc4bb83791bea2b92322c0f515c21f845688819010e021404488f70942125432285e9018a200c37c895f01be039455290bb072620944f48d5d1aca24ea40ac37f04fe0de2401cad90c8a01a43f088f723fe128456880a90146200c29584d715aa205456e87ad15131ddc7b948158fc22b4403488f723fe191405480a30a562b5426b84a1102a271c6ae87011bfa2ae240ac0a9014e389c3948ae50f5621e440a48039dea2b1456c88190fc219142f4806911ee47fc24a84a101ea2b842848ca90c1e02c44af81fb0402200c3a18aa91512319c4f7882507220e547628aac9513191447b84a10fc22b4404280890e021c143ba821910a221647258aad11221afc2038a889deb2b6432288f7092a128407a8ae10fc22b445fa8ae51dea1bec0fd82011006392c3ba8dda90071f8456880f515c2029c0518add0e92200c8534ef58c8a17c403487e111ee3cc48ff46458fc223dc25080f515c22b4432284a51c43208c63a87048c8b03d457080690fc223dc8ff861d158a18bc566851709422b4440c80a9014e021c0428089104627a44f38d5d19b21c043ba8e2115ca1b043418ee910862b745648645102138863f08ad101ea2b8447b84a1104627a46ae87011c0b1dd472a885091ef1f8456888190152028c04485ed0bce22c437b8e0511ee149c70bc2f509f123de71088f70fc220642f68ad10bce22c437c86f712be037c55280f515c20224043808501ca42ec1c9882313ce30bc4f48d650162192c70b8fe5157221f442888550eaa397e7d5886e9c4338140428087011223dc56487e115a203d457088190bce17b44588ad51046279c69889ef18da019c37c86f712be039411d80df154a02c440d80a7014618bc30d8abd158a138439785f50e5a08fc3468ab1052a0dfc1bd8ae508760f22702c7e115a220642f685e7116203d4702862f0e8e228e3c588a29c0b0214043808911ee2b243f088190bda2b442f388b10df21bdc4af80e52176037c55280f515c20e4c0628ad5104627a46b282a313e235544f38d3113de31b405880ab14b602645088acd1c42385c56286dd1ec219e408085f51562459c72f8e3b1c0a1f1c5724e5f81ea2b8441189e719b22b747748ef915c9388647b87e115a220642f685e7116203d404280891fca1aec71d82f50e8d23de3f088190bda2b442f388b10df21bdc4af80df154a) (ReplayFast.packedGroup 6 0x1f861bc900706f91b0e3ba87688ce3138469f89748c93328c22b46458b9a207a2b0c5cf185514d62ba857d0fd9043e8c5810e84d3152432c410fa13221443228ae10c922b940878cad154a18f43198abd1582208c3ba89e91aba37748298ad0821f192457280a9014a1bac0438085011214d4134810e8a6b1924572905310a109a6324885515ca09a47148aac84d319145708ad1015202943758649011202142f886c310aa0fcc3278ae510a21dd433b90990d8a33143f08ac10c6618bc2e08aa5157a20a44f489ef1aba3594381912f1a6209a43ba8a5b14221294109821b0ea21e2c4548add130642e429a8345134e2b0404c8a11018a033c2f688cb0ce212842b047e18c8a2b8441480a9014a1bac33b90991a6217dc42a83f310a21dd44f48d5d1bba27c46aa89e91aca338452d809914222af431e8aa501f6034c6ef85db06960a8c25589bb043222940c488bf0eab012c09c464990a202140438089148a2b243248ad10f223af2324c64515c22b5486b80a9014a1bac33b90990c9218cc3178aa5157a32b48fc464995aa435c428877501520294375867721322b04324863d23991926560864515c21bf486b80a9014a1bac35188510eea19dc84c80f501462a943248cad105227a44f38a391aba34c455687010e0639f42fa84a10412129455884d71c760cac2938749103e0e6482d464590a21dd405480a50dd619dc84c86250c762b1455e864515aa373c4cf8c6d0eaa476c568475589c23c6c3c88ed315b9191684c863115821894562863f154a18ec55e88510eea02a405286eb0cee21543228ad109621c040438085137227046988cef0bee39f42ed80f71562034c5568f13080e1154695464595ca2af45628f1b0f222b7456c87af1e0515e66e88abc8aaf2ad419988431e8a2b22087cac50d32466207acad5021e2b9470287e115a203d45708557104627a46ae8703094a2ae40878ae50fc22b4407a8ae11046279c61789e91aca021c04280891d3221f4428885512521d5472f90ba821f1f8456880f515c2155c41189e719b227a46ae810f1dd22b7455c88931b8d155e087855701ea2b842bc8645159a4264351889115ca2b746b88ee88c8b155c3f08ad101ea2b843228ac11032029405180650112208c4f48d5d10222af43028ddd0c2a1dd4428885911ee045471a80f31df6056a4bbce4b15c923de1f980f515c219145608aa506e223da464c3610162248a408c0f515c219143f0882313de31b42bc855700d2487c40d80a9014e028c29284d70c1a1cbc11f881110a221641f98efb06f62ac41248aa90522082451688f690231f8407a8ae10c8a208c4f78c6d00d2487c05480a30a4a135c39787290af2155c306849b0a5a02944088aa502b2054c46486fb0f161d24477c3b71571232632287e100ce019403480170df203cc3d483590ffe2152408c7e115a203d457086451582208c4f48d5d0eea1c0c0f78701095612cc27d8ce10aae021c0428067011201a440886f915b21ea43df874315ca2aa43568217159238947fd48118fc22b4407a8ae10c8a2b0441189e91aba1dd438181ef04121c0425582f3047e27c46aa8a5b014e028c04c8a110df6257c3c580ab15ba1d2445287b704ca0a4445f891d181e0e04025825101fa073409b4579821e155c3f08ad101ea2b840348645243e2b0440c80a9014a028c04c8087010a284404486e70c1e184c56684d709361814411852d13d227bc4f88d5d18da26d4394872f12ee1eac4088aa50af21dd438084ab11921be43c5875b12be2b7432c80ab02421edc5648ab11826198c0e686d091931eac3f0806700d22b643d487bf0ffe3d72408c7e101ea2b842ab88190c1e135c32280a9104627bc636872f0e5201a490f80a301121814296849b0c2640e408a8ab112be092437c8aa915b21d0c3d68adc8af31f8442c8819010e019c04480691022005c74580b90af2196c11d854b080e28d43b7481190b2214440d808519fe04922bcc85910a2155c05380a302422ac41249186821f19dc2ab87e115a203d4570864515822064044882313d235740878abd193637743ba88510c0a183c8c585788c0b126c27945798aae19143f08ad101ea0224252864d0df21bdc70c895e821f043c3f08ad101ea2b843228ac11046279c61789ef18da27a46ae86770aae01a490f88190152029c05184fb194a08243028701095615e447784a510221be437b820d03de257c554872f09ae149c30c897702420a444648ab091df15f43d5864515821f8456884ab0cee155c07a8069243e206405480a7014a028c04c8087010a2844044852d0a4a375c37386131c5a135c5728acd12ee1cbc436887510fa21e456e87490f5a0a4456c83730df22ac4227895f1b9602ac564867f182520464f78c6d09f615e42be86770aae17c43f08ad11032296c04c8087010a28440448623094a2b3437c86f712be02ac45288a912de139c39782f311ae19fc4088ac90d2f1d6c32c45798cee155c2f887e115a2206452d8a110e521cac26b857909ce07bc307896f094a229437c86f70156257a302cca50fc22b4407a8ae10c8a2b0441189ef18da27a467086770aae206452d809914221dd416686050e521cac26b857903de1864307862b0c4612945528acd0df21bdc408895f02422ac41c6824f094d18163f08ca515a21bfc07a8ae10c8a))) (q (q (ReplayFast.packedGroup 6 0x166c17486c29c0b39741b84cff8bfe1eac2158ae5067e381456a810f159a208c4f78c6d0e52135c3958ac11e4e208409580a901461c0c6ee87010fda1fbc4ec8abd094212ac2cd82c504ce087429289110c8e25b42f884e68bff10ac57285ff19f72ab4663ce351caa2152510c0f5010e019c044806910b21dac3b484070572006c35e85c70a95181e2158e0515c917fe560882313d233840698e2f021e2b3456080d30bfe20842158ae5025602a40518087010a0224303870109422ae4292887d0c8e21b43568ac90eab198c67d46079046279c61789e91aca10ac5728775157221f472f88568bff2b0456a882313ce34c44f78c6d104210ac57287e301ea021c042808900d2135c3978729047e0bcc3db87ad15b2225c30384fb09da17fc85d86c30eea1dac3b4854b0d5a171c51046c3821e2b3441189e91aca034c15189f11aaa338452d809914223afc381821b198e129c45f81cd0ea9181e07a8089157a33fc3618ddc8bff10ac57286fd01ea02a405180690c0e13b43a484d31c6614b42ff881e8c0f03d40438085011201a42768e33103e171c2e5860b0c0e152c4af8cf310da21d46498e18912f135c0878acd010e02140448ac509f217d424c8497112d38fe2e585c912bd38ae2e184bb1bc9386643e844e9bcb179c7e485ec9bc71aec4364d3f94b6026450880fd01f2304264fc10f159a16fc7ee8ac4944334fc32d49d983de1c0a3e4c9d90f9125a621d8db892cb1ddc72b442b8112021c04289692176043c42e842b00922ad45548a2113d2357455c8f951d7d15e620088588857211455a82650112021c0428969217610ac5708579154a0e4c51089f1136a279c61789ef1e4e27a46b2810f159a2ae437e80a7014a019c034840112ca2ac48f48c9f1bc612044498add1c3203140698ac11c8221643dd87a91c561fbc6f2821b058e0d0a715ca2113d235743d589a718ba17b270cca2113ce30bc0448087010a25a485d842b15c215e4552839323d2043c56689f1136a35544f78f2713d2359452d809914220d1c1a2821b1c821eec6f287ef0fe626647f588d7030e063c46091e29bcb296c04c8c391ed91eee2cd87bb2299378e55c846310a9327e0448087010a42ec20089651562029c05280a300ce0194034847b083a31941b6836b158a08fc14882090476282c1a38ead002e006c19c83ef018a04b4560817b1c32446c30e8f3e92cb029c052839f085e11ea2bccab9014e02944228ab5080215e455483b712ca378a2bcc089010e02144b490bb08562b844228ab5157210046f28579158228844f48d650132284410c91ad06860d1c71082cf01aa2fd62ae91c492cb10ac5708089010e02144b490bb070e2ae451089e7185e27a46b280a7014a028c64f820904322aa4148823f06d60dbc20e80f708f625940a841f983f208ea2bcc10f159a2fd43108ac50d0628844f38d310c6e15e264fc0a7014a028c516834707e6031423d8f5502a12fd651089e7185e27a46b28089010e02144b490bb08562b8455c80a501462fd456285bf1d3a3a5c5588c9f076e2aa410c9157068d327e05380a5014605640ad80f714723b741b64a21885638e23cfc3970f3d25a655c841110b225a455c8411193e28840328e2b1c7e0d8c07880b31ea138fe1968f4e9c571dd42158a2915c1327e510842b15c225a455c8411193e1dd44948463145238aa64fcab9148b104442c4a298412395a510cab90822217405380a5075a11ec510835d041239042158e5715c128860438085065628824b4c10f159a10ac5708ab9082239042e98a2915ba208c4f489ef1aba3c9c6368a4515aa1ed43818d7b0e561fbc3f6905509120ba416282670626168c25a8969126529162158ae11572208c4f48d5d082238fa4c7c5ef0bd2170c267442b931e327c5608ab90dfa03d403492131d5610ac00c85c5099e29142f6442b9e26467431c8ea3010a049c56a8ac5021e2b343418abd09c22a94044808700ce019403490bb01de17b4267801b047610ac1d18d391e9d10ae56a80871562098c21590511d113aae4c786fd1572327c56092131d46043c42e8089010a1b04043806500d229ac75584cf0b86124432c91989d5717bc8088d6701dd29ae00c85c514d53a8e0328069137e187c89c904b1ace133c5fbc01901dd263e64f8ac1157218d456a8bf715ba1ed4447898f197e2ac4751903f137e44e441c8ee30a1232a2751cad50c6a043c5668ac51e621a0c7558e9b9d4621925fbc89917ee3d8a64fcc9f15a9372e1c78ed4993f2ae404380850112372c78990bb1d360e041d183b907762ac45548aa50492086464f4e9b9572223c05380a5090a393e2008f4e993f3ab464f872a9c5b12cc6a34e2984323882713c23d040d389607a8087010a0224421881f0b822b2270cc10f159a021c04280890b8e16fc5648ac10cfa380e33186d08aaf03d40438085011221142ab4df586663d126ebc1f5046d37463c18dea9b971ed456e888b1e59371e14c8263014e028c14d81f5053135ce14d829903ea08ea69fc08500ca34fc00b82b702f134fe043806712be05dc15c4cff892e13ca662c88b195b1e2c4284ca59de61862615d049117d291605a881e947303141a280eb1559269e04480690b8217142e1854b1926257a4c1c0f5103d1e7e217879e91ef029405180651023056c0ac80b101e5) (ReplayFast.packedGroup 6 0x2b0405b8ad101ea019c6268723002e082447a8aa5077623da47ac0451a2e3ab22abcab115723bac2ab8ae48093127457080b715a21cec89c83530091232619589231192005c03743539e262ae2024c94511ea2b0456a8aa90be213ec05280a3010e0214032808921762884024824906a60dbc55280f70c5a054c73c80f30c2a00642794049955202240438085217628840878ab11daa034c0228135157203dc77583a31a72012455a4a218706372a24ecd4f021e20843f18a210eea33ec24e8dcd913e214224eca2119f61dd405b8ad101ea021c042806700ca022442c872307e608246e6881d0b8e38fc73f822b03ee42ec20d8a2d07e212745584dcd84120fcc07a8087010a019c0328089103e0d4485d8dcd083533ee510877519f537365168f41156133ee3f180870112330c6e687df19f537366618e509443277c0878acd0b461fb43d58a211a8a33ee05b8ad101ea021c03387910ed6250439181f708020ae2510c0b715a21eac07a806700ca2b543d68ad90f221dac4a08723144207dc20d83db19f5351672c8ad89a7f21f42008de099f738fc40f497981ee3e3a492c0d3070a0d1247bc06501e60294051808511ee37340a8483b816e2b4439d80a7014620ea458c0eb11430ec41b0483b8462381a2ffc23107560d72252c3bd107510ae8cd89ce86a709240878acd0b460114492894512f209cc138836f20ae1414187820b0912137c69f41f99106404205bc42b15ca129443b842b15ca12942ff8aa5016e38ec0fc91d71a8907e6252842b15ca02dc1918ac51c7607e407a881f0bfe2a9405280a3010a0d4c6e983a9237e054a1a9c4a508562b9405b83231c7621440fc80f5103e043c0428089116239e441a85c10fea378a05bc4a503f203d440f85ff154a228405b8e7920222ae205bc4a50bfe2a9405b83bb157102de45080b7094a1bf42ff8aa5107220dc320874a816f10ac57284a510a207e407a881f10aa17fc55280a5014602141de8839106e054431680b7017a04a424e837683f307e467d83531c8207e42158ae5094a17fc5528de510ee35126f2c1f919f603142ff8aa5094a3bc456086411c8e2af267dc5ff154a12940fc83b5066233ec05280a3010a05440ad8dcd8c5a04a20fcccfb156210ac57284a50bfe2a9437e8087010a019c04490bb10ee214442a877507e62ae480883bb158223dc3208abd0962373455481f91c6937361c18f7a99f712942158ae500ce0194775832b0666106c42a84a50856488266fc1f7046d334641189e91aba101c6fb8858894b10ac5728e55094932ae6558524998f44143f94a6b8c6e17a2477c0c506c9201e07583628c0f171c66844a595c2129455e8089010e021445090bb100e2aa442887750c0d201e2ff8aa511de201a49dcce10bad201e2158ae50112021c04288a121763734403893a9473095c1bb4807818a02240438085100e42ea4d3c01701e524ee2158ae50112021c04288a1217637340878acd0bfe2a9405280a31f72056c07b862b10562b144f38d310bee3d8433b8ac9127604a42e78dfc927710ac49d48a18856331c5724897876218dc0758f2e894b2b842158ae510a21dd42528aa919f6181e2158ae51b9a46b2252c42b15ca1bf4570885507e6019c252806910a21ea43ba810f159a2b742d185ff154a021c04280650112225c56088a12176373441589e913de279c6ae8d651e4e30bc3f687ab0e021284303841b134e28e42f648a1912e2b0442887750bfe2a9405280a3076203ac0ad86211452228244bcd992435129656a842b15ca38ec2ff8aa50152028c41189e913de279c6ae8c6d1a6229ac55e88510eea1c0438184a1094a149429684d7112e1d0c3978aa91d7e09245568ab1023646da535c42b15ca38ec41189e71a6227a46ae86fd10a21dd43808ddd09422b046f28c9f0b7e138456245ff8bfe319c4f7882315c22ae42158ae514d6214442a8e2f07e61dd42ff89c31a06021c0428089082242ec1a18cdf04122aa41dc8e3494d717fc63389ef08562b9443b8e388bf7314c27285fa8bff29ac2ff8add15aa10ac57286fd021e2b340438085011238ec43c88510eea384c55e8701094237942df85c1158a2b2435d867910da1eac7804e138dfa10ac5728e3b1c5621e442887750152028c04487030e0212942508e170a4929ae2ff8add08562b9471d80a9014629ac55e8e130e061c0425284a10a5a1d0c5548ebf19f5384e2158e6b15c929ae56085ff15ba10ac5728e6b1bb9263e128872e8bff10ac57285ff15c221dc4288cc70eea04ac2158ae5010e021404490bb1d7e1c0c3808aa9041238d44c783a71c25263e37e80a701460194034829520a21d1455e84b11582263c53580ee9c272ac42508ad50152028c0438089047e098c13f801b106a384c56284f90202149c69984e1157938d605380a3106e20e405b82909c5f2ae4043808501123bac2088ab1070a42ea2ffc42b15ca17fc702ce99157117fe2158ae5198e02240438085217617fc3d5882313ce30bc4f48d651572181e2158ae510fa397c42a45ff8bfe174c0878acd15aa208c4f78c6d1e4e1cac39490550c0e3afc38187010fda1fbc10d84890b460ba467fc4b5126b25ac361c935062517fe043808501122b042ff87ab19fe42ec36187751c091b0e56a810f159a208c4f78c6d0e563c9c6ee87ed0fde)) (q (ReplayFast.packedGroup 6 0x3149148854814702dc5688049157a0264554873d1572029c05180a915ba12741c08e9905322b9411f8ad5078b0f14411449d957202dc5688049157a0264554873d0112021c042879f217603d405380a3104e27a46708d65093a082414d8721076e12843e08aa4893b022404380850f3e42ec05b8ad106860fcc42a894110fa39421e2c9ef0f6a34b210ac0b715a2012455e873d014e028c0438dc6814b012455e80b715a203d46e1409981322ae40548add014a2ad4132810f1986234c4248ad8821f1e7c0878a36815302a4053849d11a9029655c8d3f0fc62b9404c82650f3e02dc56880f5010e02243ef884115b2234c46640998f3e099455c80b715a2043c04c8ae5146e2ad420085fc8133276c0248abd0112021c042879f21760e4456a810f159a20944f38d31185e27a46b2826510422ae452d80a7014a028c04c8a1114422ac41e2824906de0dac07b841d035621f469f8481156a0fcc10a841f145a0d1410580c5015a054c542862b15822b1406a907122ce2ab634085f4944310ec05b8ad100922af439a8087011221f4428886f11a61f72504c4c90bd9276e55c89db1ece2ae44ed8089010e02143cf90bb07222b5441289e7185e029c052824906d6107443e848293b702dc5688049157a1cd456e879f15aa043c1328ae5146e1ed455a8a09085e276a504c0a7014a3d2a3cfcab91ac61e7a4edd17d1561260e1cb843b06ed1e7e3cf8ae492bf108c1b548f7802e08ac49143d587e628b20fcc4e10a0230744ba40698672207a024c0491571019e2708f46809307e44c183d5016e2b4405480a700921ccc44c8816809307e45728df311ee07e407a808700ce02243ef80490ed6080c4af833b0571012602481f911ee01a427d84cd1c4a2b924d7c88f10a123de47b81f91307234c72848f787aa223c0fc83d50092021c04488f713061f7c605498383f2394247bc0b715a202a40538f1883f30f5402480f503f2006400d8493103e3bac6b18d3f067907e61ea80b715a2220c79a8aa91dd62ac402484fb00d213340fc8aa511ee260c74789af0e2a330a4d7c10f159a012403484fb099a02dc56880f5207e1c7c562849d15ba2b542d182491991260e024806909f613341ea888301ea260c41a85df103d260e1ea8eeb1562012403484fb099a02dc56888831e6a2aa40fc8aa50712043c56684a101ea1ccc56e8ad50b46092482b8975185e0dbc41d8efc91ef220c05b8ad1075e359c71988370bca1c641b0483b8b7e207a3cfc0b715a210442fec9411be50f5657083d515ca17f45728e4f10b117f60878acd0eea12744698add15b2168c41187af1e210f5674c8cc3093a0f5456e88d31a890f560878acd0eea127456e85a322990196063834680932b5407a80b715a2012438e849d15ba0194570810f159a168c4698ad90eea1eb41abc7ed06a7353c4ef406581ea02dc56880490e3a12744698ad90e420d4c562808701121f740328de701ea21dc614883510aa20dc2fe83571ebd019656280b715a203d403380651076089471f8de710ee207c42a8f3507aa21ba1a9cad5009202dc568810f159a03d438e8775093a234c56e8ad9069f168c3d68f991f5901261a78ae106a60d3c5708049158a02dc568873315ba1cec5548ad50f3e2b9427080f5010e022447b872311a62b643ee87ad185219dc77f48f7816e2b443998add0e762b5427080f50e2e28f447b8c9d1f5a39b456c48f7821e2b3405b8ad115aa13843998add0e762aa40448087010a3a3c38b8067046a005c51e85a301ea0294051806512ea14140228aa511ee273448585f50bf219e407b8ac9103e170407981511066054a47bc10f159a13842d189750a0a276c07a8fad15b21dac3d590c50fe11e7e270810f159a168c52d809914221a0c3da8c1d135e276c4ba90e30da61fc43f685050a020c3c188855d008a09ac6218731215231b40d28a0910c90d3e0248ac5016e2b4407a8ad5069e2b743cf8c1f193a3eb456c872311a702dc3c88ad08f3f043c5668ad500922b1441189e70f3e3814572868323651e7e0248ac515aa0d3c56e80b715a2208427d874f046230dc56c828904121e7c57288f711a62ac24bbc333088a0dda47bc089010e021485d8a2d07e602dc4a08ad0869f01245628ad509c202dc5688737069e2ac4554838b105227bc6368e3c869f127405b8ad10e6e01245628ad5069e1e7c4bb48f587e634123cfc10f159a1a0c8fc434f955202dc56880f5010e0e041c88aad15720cac3cf8723156a08ac12e8377087621145724049816e2b4407a804915ba1ccc39b8ae1155212741a7838107220e541c58aad154a2ac4195811b128a1c8c0fa806e869f012456e849d016e2b443998ae115aa1cdc55480f5010e23d455687230456097447b8945156209241a780f71e290d3e05b8ad101ea1274391822b1c7e0294051881f06aa0d3c0a849458656046c1cd837a91ef02dc56880f5093a1c8c1158e3f04122b8455280451a16092455880f51e8523d60248add093a02dc5688737067e02dc56880f5010e021403380890e463a3c11a89830b8e2b2478e8ebc8aaf005c077449d816e1e6c56840498be202dc5688087010a022424e8ae10e7644e4554804913be0d4c85d8a210aae2ae456a824906ce043c56685a3016e2b4447a87750f222b643d687ec91eb022404380852176) (ReplayFast.packedGroup 6 0x3f9609085cb0c313f8621c808706560e5c21b8ad506f5032606483be922b24544654fdd8a9238127edc19903c53f5600a80110026280245ecc53117a012a7e9c299052e0b641934fc986560e645624fc180ee132c2f34d57872a01144158d5702693eae16c83249f4f18cc2f44f9984560d827cac44b06ed3a3e74785c90c313e16198832f13e93e0e1c388289ef72f6c5eb8bb117be1ed477f4f718ede1da410282b89edf0e8469c4f6b8f7e3c027b3d1cf10453d8e073835e881b103c20680769ebb3d7432d4f5f8b82341c7aec65902de150403b4f558b9a173c4d64c8988123222603c87b180d3d461cc832b1d793d3e577838d16813d2e37791430dc93d1e424884716c13cfe83a8257007d325631a873f19293cc616a82bc9e5b08943904f2b84460d72791c85510a21e863d08e9a85670acc0094f1d903a089c20b83629deb16fc2e08bad1dea212c5af4f1b84ae1d3a77dcf1b082e106477d4f1b9e2e3c6668f88589e2f207407683629e2b1f7443a43ff87fe0ff403b4f1390321c8c2658f1190b23c162058f03881201da77ec85510a2102c68f4efb903201dc68f8fe09deb16fc2e08bad1dea210c5dd4ef981263f0277ac5bf1dea20748348b749deb16fc2e285c3140217045d682b7108e2ed2779c8791d493bc61ae8ec306c53bae4488ea49dd310bc1bb4edd8c6e179c26285e90fb63b74074817f02f23f3404986591eee306c42c8413164d3b8e20482ab07d1379e6f38b369dbb03047694ed58f9a1f3c0084ed381be29aa762cbd30cc62f1a024c04923113af602491609d5701248b44ea580924492751c04922c91a3e024868e801701240054e9d80923f5274dc0491fa53a660248fa69d2f01247b74d1f8092347a3cac0490f2933760248cdc8b3f01242cf4e9580923daa229c04908a539360248e4c9cd30124734479d80921e726fdc0491bf51e3e024878e985b01246164dad809236b2009c049002500460248010802b012400a4e8f80923fba744c0491ee133e60248cf898d301246344c5b8092316a62bc04918ad309e0248c26809f0124027405180920142646c049191901de02480769837012460d4c35809230d273fc21b0e060b3c1a14e79874a3a5273bc81d0b8617141b08223007939b6075819922d620742f44e6b85be08ea72fc3a507e9396617083629cab012400a90ac9ca3012435886b31f09393e4378a1106fd391e40c856d0bd938fe0248231228a1c842b69160880b01242024e3d85c60b841b24a8d81ce0eb45464e3b8092306c3b54e398c1e186431581249c6b01242e680770a7a1962719c049081610241ec80770a821972717c049002a42ba700c58b1b4d253e4a786130b7e172c078494f81620492406c44707d20c0c43a4599838a38022bdc4df0b321412137c3830492086438289b91386327461788b91a061cac397836b06de20341378343068e15ec0d582c70316314c4a74131826217e2715c5e90bda18bc2674e259d4a219270bc7b51d3635da709cbc710862fca703c049002200544e44e058ee21da418182b89bfb01240098011002a261a6fbc7690ede1be46f9c3010571322e0248c8b10a12346024888f1bf515164e6890b0d06373a0afc01b0a8a0aea065cc43114a032c0af88d095bb06ec56e4de790822cf26f2c1c51b69378e4218b3c9bc312c42804dd382de0fba6e5c4ef0c1d371e4208b3694431d0c5104dc5871a2c8a6b7c847166d35162cd87ec9a7f212459b4d2d8492093410e4d17809a191a685c7d110d933ee21f843d2175332e0e286ea877b0ef47974cc982022ba265dca371649327e2c68086983f0b7c1f44ae589623de2570cb6504322c2256ec0b902f12956024887114aa21b256cc4b11e452b5602480111edd178659c85e116692b4608a80f302b52b362bf85630b752b1612c83769583079c0f48197009a055a55ec44b15611f9e13787e70e552ae635a8ab58faa21b2558c7d710dd2aa627084b10b4604c46e74aa586121f72541c4f914bf14a4295856909a5296e17d829894ab07046464a35809a0a6a510c04d05312846183808493b7048c30940858092021249ec38f12791dfe3bf916c93770cdc54147db8092064c03b47d98fb202543ed4937a02a40021dfc025077d235601289ba91a700e48b348cd806e40d23cfc391235917f61c289368b030274868449d8b7e3c1222dc5911fb5085637c917684070e7c8e8410f8666450207ac2ff210502de38891ca8153080c52a40a783ee28d2052c0b92265028e29485810a5902660248013002200544d6408980923e0a035c0b900d5021e0248d6e810b004c73b40498112021c042879f2176012455e80b715a22ae404c8ae10e72028c0538aa5070a029455840a781460e0405b8ad100922af404c8a5f15c1028e0448087010a1e7c85d809915c22ae405383a315620eec55280a3016e2b440248abd1e562b0439c888f03a62ad405483f308b6043c43888350cee18a449b8ac48153026457091b91571029e05b8ad100922af404c8ae10e7246c455c40a3816e2b440248abd01322b8439c8ab9014602964478cca814702645708ab90772085204ccab90112021c042879f2176012455e80b715a203d404c8aa90e7a028c56084c91976371431b80a50e42135c55288d304120e4c56c882313d2279c6b28d311082327c57285ed10fa)))) (q (q (ReplayFast.packedGroup 6 0x2fc45ab8387214d1cd639a8e278df249d239ac09104c2170400d801722c205e4931807324be133a130c2bd0036098471386f50e32407c938801302ea071432e8f770a820adc266876b0e6a1f7a938c339060a46ce1588206a03f111c22480129c4f098419c82bd003612842698dc109a201cc03a85170a3647440e28013010e0ac480f87451b0a45e4713501f838a004c220844708620ac40438677042a0ce400b841d1b0a03cc8bc8207041208f41448743236604a40ab8b85203e2e0c935cf4f1049407e4f489e71aba3364382901f10c946ce2e386990cbe227c1ec8856a2f320648fb50f590822fa2130c01b002e098440c870d09a6370403990f50cb1098615e926b0a2a142428d8517094245e438c873d098e1ce439a92711eee49d400991b3038a49d400981bd0382185c32d826124f24954228527988723732130c81d24ea004c0db81c1083a499421f8261040e0ab403b88591d360fcc0cd8b2702a647346708d6524f22ea43e08b00a4f33fe41a28b7d24f2034c5a28c33161d49e65738c3315d549de5b68b5d06e22bb293ac30906021daa938d26724e2071400980870602081c40e92430cbd49c632e81690026021c1808207103a19628bcc2bd24d6145c00d84d31b8249a4039926700ea005c0bc865d24e2197c2e386c124ea1d1411e917908a222346b5527590b2214444888950e92088c66a5273a4722fca938c01702f249be32e926d90d62142935c01b09a2133437a871900e61594933d26724d307140de865ca4cf005c009808702f20c0432f881d040d4996226844b0025498e0c98178a4c31bd419a881e9c2f088c1034d7997762f9c6bc8b98857b0af470b8093002e4914850525f8a2e17a2927c70116c93a0e2d18e82a4832cd45968b371f5a2ca215ece17012a024c00d92410dea1c6415e85390a8e4434266873d0e6a493c92a8454a4bb3e1c5af525b96da21245f5524f90b23a6c661844f066a3cc4103823f249d49660ab8159032e03ca927cb81249e495e8208b82a49f27bc6368b7d187e2dfa925c7ad22f9491e5d38b390f822bfa15ece17012a024c9238455135e385c9208093012a491c22c84550e321bd4925924f0b221da415e84c724ab316c42c5253881a49461cb835c857b0cd400d84cd1e360af2927c093002e491432e524d8a2e142430742bd840e01d415e524b8126385c04a924718ae1152924cdcf1769491e70b8093002e47e4922c1792487065442c52419c2e02540498dc1002e006c269807302f247e422a923f90b2118442851f98d6219728e7c2191635385e8fc8e16a3970eb48b54e179c2e006c8e5873f0e6613428e5ce170036472c39a84cd0aca08548e7923d98ae48ee91b8b84a427208c5f251cf8e6a1ac43e89213239d472e70b801b0942134c6e084d100ea08543a191f71032472c91d8d85047948ee04a885906720f5c1038261085e3614714d2371c5148e64208beaa46f21045bf4e299c522cf28e5c6b10fa2472a91ace2117bd38a65f98b211c522f7a70bd1f91c2d48ce1d98f2aa45b0ecc1ae521b849238928f3d1e71761475e5e68683176546fe5f88bb70d062f4270bd1bf23ae0ce400d841d1c2e1bd439c8719099a486c2b286770d56085442c83d7040e08fc916923124461ed44328a071d4222dc3988b9309c22ed2911d223177548c65f3922f90822f82916cbb717e22f8c5f492270f7e3bfa913cbe309c22e52911cb9917e22fb476d8be69c2f46fc8eb8339003610742698dc109a201d42b482150a121d14911867723ee20647d18d8510b208f41eb8207047e2e1470b9226a45721045ec4e179c2e2df2913cbe317d21efc71251f7a372197a8dfd1d723ee46fa911c21524431f642c9521ba426475c00d84cd239e159410a87d8a4271c6437a8339012a006c2e38f410cb2196c29c83e5099a081c39e8260a41f2ee43418bd2a3f346e485051f78d3647b642c88510802227a8f3c6831795478e1ae8363076203c28edcbb1176e22cc5da51d78d6246fe8df91d1a37219728e7c01b099a15942b484f50b2547364a189e910462d545808f7f1771471e8e38b3aa39719642e084d309a215a42848592a38f2c8c59c8b3716662fe485351bf8a723c428dcc3d910b146de2058076a3671a7c0db86e68a27144c2b484cca35b0e041c3837b21d94676609836aa33701dc2a08dac9ba710146e9518b838206ec1f85189837602e409442698b9a09a220fc41f0842303a8c3c23107560d928bbc2470f861caa7f5c0131fd545a62b486eea2cf0c5c8b2c437090537be1968deea2c317048508f770cbd3e167c2836298e731cc2f651578b82215442887911a3e06540cd90a10cbe3ddc2f645638972149c2b1849e9ec701dc2068f62a28b024404987dc9b4316d46d05143844a1c1a8a0cef50c42464289cc22d06c944ce45f8046a16f03ac85b5125832a05f286bcdc10a4d431635b90c4a1a321e479150c58d6a0212857c113079142b608b83c8a1530cd4045509982ea0262843c11b21070e841be406d8fa601b26e5c61d1b95415e12c837ea0a7112c2268014a0a309641be503f8bda04fc2f350358dae179a803c6a723c13f967f286b7200d13c600a84f11d1d0476226811d06fd401e7f286b5002100be226802ea00310bc1f54ffb98b6215a7f7c19703c91e8642887a105853fae008801513e9) (q (ReplayFast.packedGroup 6 0x21145b3532185524c84046532589a6370403980750cbe434c56e8fcd002e18547df86c126471dbc04a82b8a64309541034a85950a055c1db81e6a63f02443ef92f8a63b1f5c154876aa63705cc04550a9866e42a2937d06100ed3a5e74b825906ee0dfc1d2926ea63321d498a8658a62f08b41ae53158b163dda989ce4b18ae4c465c2930f908a2d62986c8190b8232b46e08f8aa6173a6c984ca3716b14c1e4228b6ca60b1be4159876aa6071be41568770a5f305a40b992f900ed4c060dd817306fe07f404550af86fe0ddc857803ca5ff092469752fd8c2a207c09086f900794bee32c92ef0cbd4be6830808aa5ef389c1b152f59b8229ec3b7865f05fe2b741bf5081903a0dfc1bb839b21014bce1bc8377007a096c56a52f1a2c2446c977c1bf1c4d4ba627185f4a3e719649748dc09d2f004474b808506fd29ce0ad8a7323e6055a976c4d90cb14bae0088178a5d319641e792e781263dda971d2e30f6a1ebc5f052e597c62e546768bb6a5c72f8c3df8be8a3f71a6c2c943e588820ccc8fd43d787ae0f945d08ba711662e921f2c3d707ca351c5f588b317dd4b8622386b100294b7e5a6838716654b7639b8743099d4b6e5da8683179d140e939882313de25ec4208502a5b3029430b52d78d5a1482605c32d18154b5693a82af25a71dac3b892d18a8e1f7a967c1c115a94b362c887dea5972e5c5f28bef17722f4c2d181f8a593220c6b34c33871630ca963c5090a414b164478c68a5870cbc1988d5aa58321145ad52bf86c60d741cd80f0a2f3024c8bc52bd87324a4a920d24116714aee2069186a4a70cac92952b996ba21145d552b790fa31a2959c39b25254a6e0e081bd01160cdc06152798d7a022a936cff917054916206835ea2f3025422c5113866a0cdc04744c1911e412a1f2cba11a8e2f721ebc9c118ce33bc4f788230bae2ea211cc4c104720f9438689410812102c1eb80770aca1dc2605c40506c50f9611c83e50b822164204840b07b2444c03b43e5847213046e091790ee20f5c42c42618ed21dbc40c83e50cbd08e626082390e1a49d413092790996302c93a8d0724be4912130c4c104721c3493a826124da071422d80151fe2131c605c85124aa302a936c4c104721c3493a826104d23fc4263910d24be49544fe525f8b9e27b4008510d837a022c2e7865a9fe34a9c7f884cc84731304130910d24f208e442c8851079e1184605c86b08a9117e4228fea879f170432c865b09b2389c92f423984c2130488692790b820254184830105f649d46cc8c0b079e206c2a0808d0a2e142428a8ed30bd2389c07280b101c6341c654807724da1b0494d874504720b9422f888d1e95117e44d845ea53717042f480b101ca0314182885924aa0fcc228837b243f0e0495591d1a37220944f48d65108a0d1459251b9994e2cf2886cdc124d2366453d92810cb2116c2c8921f00ea37da53dcdc114f6005432f84d310323fc603a8e049b330c247f88df6898309846cc8719253644348dc885110b20f64204840b0802458403b8565098e13048e8867710d64acc22b52978ac24a5c32c51b9812a0c0417d87351eee3a1432f808d07b205bc26091b8a56b00442c48e84a5671c346fa92a725663a162e78e84a56727d450089e513c63dac4d6510da47e4432958cbf325122092957cbed17322fc45f38c37177532de5f98b9916422cf45f38bbb160613846ec8045196d140e5c98b1b17c22ed42818afca55b1864307862d01494aae5b692a9908a2fca953c56509221332952cb670f6a2daa951cbd1179a2f3c5a5928716294a862068362a21b443493d51b985ca01da50bc84516bd140e27085028043008450b510d9b321c34130910d0b8246e44359156a21b49b4886529f96be39f4576529d96ea2dc45be8fad17014a6e0498f7724d14a6651b8b6ea21b098488692990b9a173c39a808b089d4a6632d8659037a3ddc94ac095089d44366cc87190e1a098422691b9103a17342e7803f007600f494b837b0cba389c0bc8073032a0644266910d06c6145c39e8153079146e640f865b0cb202fc94b4d999b3246e494a52979eee124404752959b3249e42e0916110a2389c88d851709b21964435927aa5270cac1b04ae195c22c92944cb57070e2cf2942cb65108a2f7a937c0b9024d47de1d8835e9b3309846e0926f23a221444358d99111a47da6ccd26f1b824a1413084a1252615e48e8885110d649a444f869b25123662949d26f1b824744428886b04c222448fbd2930b9a47da924cd3110822e4c9248be0a527370426885172522171c2e78dbea523197c0bb928f9ab636fa946c01100394a2e01e806ea51300540088a1ca50f092461f5285a4de3704130873523ed49fe5fd8b82a4df098493f926f24f5204e1958d9e88bb224c409845d10ad49be6e09269250629ec93752838d621964940c5cd0b9e023a53dc015002229ec269445f88be1bba409c893102549fe6e082610e6a1964936927a9b332fcc6cc9266a4f749ec93ec84510822da293dc42d16dd499e5ef8bed11662fc2931c2090521490e5f992711679389e05992628e6b17342e7808c89ab14542b484d4857b142424784d084c30af413092790026389c39a8261237346e48b04735857a098493c801306020c2439a86f50e321dac7bb91612486499a93cc1c5037a341a938cbdf17da) (ReplayFast.packedGroup 6 0x2da2999c0b9007934262e38d08a603070c980532b908a2d7298fd2af17e54c060dd865ca5cb067403b52cb8d3e19740d986eaa44f03a42f44c258a8e3092122c03d007e09128e8cb630d062d7a7f8c32b07320d726b4c9ad0f6a0072475c6c70fe123961c38ca68ca74a9c2668ff10ed21dc49988073002e4ccc04987de87830f0434f931f0cb50f062a3869b0cb102a636f870d0472216472583c101524d2405d8195267109065b5815590922fa205dc65b0cbe1ac47bb40a987821b7c42c83f310a2284c72592b70e321c342508c1911d619dc35986ad10ce207c98287690ed6159450282d501523a6c03b80f505ce02340c1819b033202ac19b80bb0ca613343a785d323a204ac0aa8be3172a2fbc5db8dcf24fe35a20aac241172e2f4c5f281551771090693f882b13de25ec1208b75105627bc4bd909f13ce34c4913904d0bee17d4653810901b2239462984e509ba2e42329c5170a36132432948eb8782306436f885907e6284c72592b70e321c3437e84a10cb619640ca856515ba01dc74d82c1263a0b5416d92eb1c76067c0d981730f56022c40f81ed215207fc475874f09e6099430391d102564b2c93f882b13de31b4972882b16ea27a44f789e71aca3c9c4bd8c6d1a62437c1208bf9244e0d0c10f89171186011c98093131b122e42989d04d0e5632cc1278082a6032f346768b8ca44f2ca45988f251669474602883c3052123ae28b851b09923e6c329cb2702a62dcc5c1837115dd0f0636f8e4b10b24adc38c8239094220742e085c70b9e23ac3298a4113aa19dc35883c1099a1d3c66a91d1244e2fac5cb8be517723b6c5f752279046279c69892f31b1a4d0406288a1199221243e04af1976639f457d47c1976a39f457e43c18942145c28d873d098e3a6c92d904113d2279c6708d3115e204a459383c124b233243e08b7295e32bc457980f70bee3c364248b5e95e720741bf8085262600fa578cbb513ca17dc995801293ab21d498a865c8ca71b7c95b87190e1a08e48da89d50ed2194c43a49d5a43e0222475c6df1426171c2e085cf103a216472592b70e321c3437e82390942024435993490116293443a87510f564d2c266874f254e154466a87710cba07f49808b83104627bc4f389f11e4e25ec6988d5516f223ac45083b1018a0a446c68043170e36245d348eb867e3d3c0108b7511d62bfc5a992270e5923ae84f824111d62e1c5d18f0d15e523ae6a388eb0592168c3638e7d15e123ae6c691f3115a27544758e7d2156035a9a5c7ab103a216438c870d0e7a131c74d8765040e08fc5c1904113de31b43958b7c85931fc416487ec93ab437c8f98d470cda1b1c03187ed13aa1e1a3b2c765055a19740b48076914f2e5c5e98be517722fbc2d184e10e63229c39853498d6602440498f14a68f00440b6931d00ed4d065a18b53169e2d4461b8b4684832d0c5a58b470b46090266bc4e119ad09065a18241169d4ce67a4881ea65703dc989c81d04b60dfa979cba31736373c5c3521f903a3f7c39a51db81a636328a4d01515951b7e98986df103217046e09149012602448ed8769243e1f7a93bd2771649487e8a480910dbe20642e08dc123b61dc405385cf011607f43b484d309a207b428d855110b24c4c2508cc30e9233545268265067e0a441c083b11706208c4f88d5500421eac41189ef1e4e27a46ae8b7323e62e0486f8b7b1c421c043c18915922a08728f9cd8d031a351a8edd149262649ec048809304721acc78a51498dbe1704269807500e637042e7881922921da43b893331c09452636f85c11b82173c269807302f219749a09148a3a30e649795149a4f61b7c2e08dc10b9e134c03981790cba19dc268851b0a2e21642e3881d262608e425086b11986079c66a925b229203c41ac92f31ded45263a4882313d2279c6ae8d3123b617dc07b8153102a33245a08e7d26711b7e98986df0126434c7bb854109b2216462d85170a2a21448e8889f0d3e452432d51d18dbe434c6e084d90a2e446c06280931eee150442c83f30a36316c74d86b30cb606cc0dd90cb1dba05641c08a7b994e2e0a36fd313047247cc53d932b0dbe216442883cf0d1e0fcc36b869b2236031497d819b0a82136403b8e9b0a360b6c16f82d50e92487c9828e3b25ea206c40a92ab13fa3b4c7a791d0a43f284490f82908dbf47cc53d932b262608e426984d11b8201cc28b851b0cb2197c97d87491e922b7433b869b0d3221443478e970dbe054c992cb83264a4d164f3926aa64b34c4664884517764a7e5ab8e7d1605332694f8b3e94f747cc98982390e8e1d2428b851b0a1229ec42c84c5223621441e783f324aa3a6c0628e270336227c20d90a10d5a219c16d82d5260a38ec40d92f5102a2e0c4fe8ed300223d3c185882b047e27a44f38d65185e3d3c5a0834506de332459652f5816200f253dc4d31b8201cc32c865f25f63d240bc8add0cee4c9400b86b10d5a29ec3eb92f51986079c0a993439706208c4f38d3116822dd473e8aeea6831a7493d51f3a3e64c4c3a3851725e2134c6e080730cbe4cfe7608178a67b17f4580533b9742429c5d247c18f824ce64248afca66f21045a8533587560d82999c1790566164432e53318ed20c0c3b8532f870e0e4c575532d908a2d92995c69d25da196432d85170a2a370437381b3079d4ca64228b6aa64f))) (q (q (ReplayFast.packedGroup 6 0x159494840bb817609bc054823902a644ac38688591dc63d34742865f011a023c1ef876f0fbe219c428470d815202ec13788590e1a4b742b2865f07be1dbc3fd88508e1b216411c80a90176054c895870d04de4d94834512b842a195c398506987e63b8c40d8f4d1d0a27dc4eb803f007a26844d2837f043228b44fd4f4d9036195c7a64f3786723cda386c0bb12821c3405d826f01523b8e65b8e298aca3c1265bc65f10170f7c3b8473186724dc215ec6b3067605dc8fe92b482a7190c05dc15301760af413780a9047232dc33b904f0cbe434c398874310b2315c74e83df0ff6202c6a480130d562e1493988232492279a6a4c25506151cc605480bb0e624d9442c84a1080238a265bc0a9057a0ce41378239196d054e42c80a904de08e49b28731057a02ec6a4904f0cbe05bc3a390d3081201dc262840107be0fcc28d85170fb21d2419c84a102a647b270ac25706ee0a241034153802e03cc33b869b0d32004c74b825523120c2c146925903c6054a6a4c339196f3b8c4ea40bb9c9602a413780bb02de05d415e8339002e1cc49b2823909421d243a385170a36142496b93190cee1ac434e801305620fa41f9840920d201dc0f384c501e63a5c0a9d189238e49fc0a98cb717522d5499e8bb8996f20944f48ce1248e4cec1b88afd214e2be215ec26f01524a5c8278e8513ca0af4054826f0e6208e494b904f1d0a27dc9b289d7132a392c94b904f1d0a27dc4f289a50942429c00e473184de02a438680690e61275632c865b0aca05bc03b473184de02a494b904f1d0a27943988ef305791cc6054826f252e413c74289e50e620af24cac03d007e0e041c3837d13f51cc613780a9252e02ec356817702de28044fb801d135a279461b89e3098e135403b464384de02a47ae84d58812216215ec84113e90a06155820684df02a41e593650472128440c881d0b82173c14082bd09a237043a284d5042a4cc44eb803f007a2694018895d011e022c7aa89a106fe09bc87644d5857a17042699365050213443a2851b0a2e01cc6e085cf0b8e207405483cb0472128426a8fa310a220bc44687312602190a398c0f303ce056c093864386f248c4281922b10822cdc56b8a93163609bc5a8450395c62a7c5ef8b21167a09bc5ab44d59c2a0a0215ec5c10502173c2e3881d103202a411c84a10e661cec39c92a7057a08543b4935d007e278c01e8f55140200744d087ab23aa0dfc27089f92256168c1248730857b0a042e387390e6602a42508fa310a221dc44682bd17262f845da8bed179e40ac97181f8857b21045c242818b8202a49b284a10502134442c8401057a392c98687431c510af6054885910a217041408dc10b9e206415e87690ee24d7443391b2857b0a043a480a90b820af46e084d50b9e20749b282390942190c4ca91ed0fb24d848fd85030026282c143827b061526562509365103a173c14080a90c861d2442c840107e61704269807301e6134428b8dc1103208e4509935f13aa079c1f8865510ea1eac65b820704120a244bb8f2f238e49fc4ca8e21145a2d3265bc749047e09fc12b8f2f238e49fc65b8995975226545804cb7904627a44f78ce118da491c3958bd7214e2f82321c9f713ae00fc01e808d134a023c045801d13ca46b485345139a9228ca140c0a90b820a0428b92a70b8e190c28987190b8e13d49b085cf10323bac5098cb6a3670f7c32e42818b824dd426685690b8e13d495387190b9e206405482811dd6284c9b08cb78e9e4d743ec91fb0a0627dc4f193691ea9229e9b3801c8a07207440c91b2850302a442c84010b824d942e79375099a01cc07984a1050227dc01d89ff13ae00f40458d8d01a6079c0a989b68503171c2e080a910b2100442893650b9e4dd4266807301e615a49538719094208541408e4b0e6e1fec02988a70cee45c4281815301ee32dc4f3904124262e5c5dc8bf31ed62faa65bc6771a6217dc5da88411775140e2818cb6914f014c2e385c10b9e03cc27a881d103219742c9817526c6079c09481530b8e48dc65b42818b824a9c05482150b8e216420083f326ca173c266807301e6207440c823909421d3c8f689d526be079c1f882070caa08fc13f828110ea056c3d588a7104627bc63692410e562e8c1b88afaa6eb02a49b9c4c71e214dc615b83f0a6df1c3440f536d865a0fec8e5536b86c6053c1ae5369803a28049b3cc3713c946ce009825523654d966c280a893ab05d435989d4a6c7004c12d91b29ceb39d44f3536182ea1a7c32e535f87be0ac44ea91f926bd46ce8d98012a6bf1acc009535d842a023c991c76926621f7a7ddc0951f753f3632c865f21a63efc7e686c1002e4c8c760535b8b824bec2f45353a5ea01ba054d353015226bc9885359960a3aa459153578b824bec8b08f7726ab024c7134eb7a662309475b53539c2a02a2949c32b073a4a4c40f81fb14dd4d461b1835d076a03c2985c81d0cbe434c7a451d5910247527c5c849174932e66a38b728dbf25ec65c465396122d9c8be8b3e815302a493d86df015221649a9870d1f161cdc32984cb26a221627c5c85110b24d4c386874f18ae22447c5856526154d4e263935198b64c429a7c5c70d3219629a6c84516c54d2e1bb813d06fd4d263199190a683021456a837ca4972fc45f98bed17ce2c849258b5695e7173c5795339908a) (ReplayFast.packedGroup 6 0x171c4839397908a2c22483c78b1eba0abc2048c3b1c6e268437c833922f64a441f781751c5d001e4518907000e2092483c38b072a315c4834007800e25c662b8b72800f001c62b8ab6800f27bc636939f272a27a46ae88a309f6001c10b870509564e5c34186870d12235c4b884e727394e5e62b8b78800f228c27d8007227b211489e4a638f1a02a49cb49078cee2de45a08aef0d06241c5ba42438dee298a003c9ef18da4e7c9ca89e91aba35fc67086830d0e1a24121800711ad4e7e12387c70e554e7642f8728a737157c3805399855e01da9cbc78d271d4e5601c80370e5d4e4e1ea8c5716f54e463c58f5d055e102461d8e37134a1be419c8f3722f630c41f781bd00254e3e2a0856e800f25c4003455d8aba210479187ff108a36145b4538d8b8218bc2f3538b89423ad40544cdf85a6337a121c6892119001e003824309ce1cba3d0c8910f4148a62b680a89b4322740f08da08abb0f543f1884115ae292c5ec8b3716361e7c10c83910eea209405489e91aba359438292290aba2e945bf88930f0a411c6258b688f0b0e443c289d3119e03541a35229a3ca21640629228a71306440f1537fa3ca18dc865524b92d612d247acb670f7e2da21eac8f526be4e24634889524961bc43c883d50e464e0494c822f044a4e1c702524b91ea4e24634889517aa315c5f88bf317ce4d7c5f687ad27161044925873d075608c45cc835d0b46206c391877506ad492e47a938927164dfc62b924aa71749ec47a8bf32712315c5f88be717da1eb4634889517aa0f543ba8d1f02de283c92592890e7a45342d18b98a71323d45c2538381ca47929c0d383128123d69af93810f221bc439188f5271208941178e050a8249549875389a6be4e043c886f10e4623d49879385147a1dc49c3c54124a94e162088940a7070b7c3c886f104563a6c2a08e04a70323d493d537f86560e5c208835d0e2e2162781cbe9179e40ac3f64df5908a3c0a47ac3d50f22347c3d2871702de102c42a88f51d5634ec23192369a47024c34f8f7c91eb0f5468f816f11ea1e44971870b0eea4dfc39e8d231bea49cc4208be11726208c66b8bb49a4748e491792e310822fa45c98b3716a20e1c412914d13de168c63683e119da2ed42e38d22a6ff0f5468f816f11ea1e4491c937d141e48da9bed2e31fee27bc636884126f72c6c5a88ea917c123d69af879b07aa23d49bd86f10e4608cc1158e051282150474d537b8f360f5493d48f58f360f549af927b0f361bc439188f510a118462e386990c461842601c63718053a5611886f11d2a1c8a9bcc11300794d4e195872306c21bcc37a9352a6d3039c1b252d398662f8a601c5c1180500a6014936904b64b4a9bbc6190a1a184a9bacb29070e2d0a9b8cb2b070e2d129b7c5c101da17b2466c16d0cb5031e06388cca6d307f4014536787220e5457450b3848e42ca9b2c5c126914d8e584838b167d4d7e38a80a8a6bb0e3c09a531987fe400297bc7b522f948f67ae865d103a1d7c1f743fd87fa0b5c1f4500186664002918d2b50ac1488e9189282a3d71ac468543d581520f5437887231b0a214447a92dd23d6250420580770a823a149ae51eb85be250247ac6f10e6e1fec51e876a87ab48f498c83d50de61bd44fa88f50e7a47b42b086770d32488a47ac3d50dea4c6437989f502ee206c91e885123da361442c8561112a102434d869f24964bdc8f543d5a6322fcc91e80a90e4608246c28b3d11ea1cf498f8df510b20f545ab48f5a6322fcc05487231642361459e8391041223d442c533d8b9e207a99dc84117694c6691e885123da225491b530d98ae48da8f5c3f123d642ba97bc4411fd54b6e4f39249a492210496d4e37867638da96ec5cd0a92127c3b4858f26454afe276849ea53b173432d865902de14f403b4ce98b8217b467485e6982b305404752978dd614743744f63875a3d8a72ac0111ca9457e199915e98631f3c6185291a4ea271260fcc1f04694a3e8648618a2eb005456a9174a10710bc84152478bce17b4075864aa463150c04752138a8600528fdd1d50c313b7e76f83ef06020aea8eac6f30dea00f2537c3af14dd46ce2e6801502ea19828b8d22b17bd277642089dca0d33a6c95f4f0396d221045b74ee396222ecc7548b469db72e7c2d18b868b271014196935089eb1f6427a85931fd6004c04c913b1faa4b8c38689e298ff010401e861693bb1a0c5da47af87fe0fb2321c40918fd0f7619592be815302a400c85cd0922125442c865f21a6207c1ee8a408a371aac35780148a074a745bf44d194824bda137c7770f5e485211cc859097e3c0a0a9c84117e502ee2e690d3184a4cc400a40a984de02a442c80bb0812275205dc85902a602ec13780a926ca08e42508677209e3a1432f90d302de0f741ef8fa30812214443b882d105e222c446881f26de45c494782010fb20ddc26886ab00260c2c18683290e8a0f845bf884117ce2e645ef8bf10b461ddc3d689dd0fe11346204807707e60f2c25081291db61344079851b0e8a055c918850316e621043218b369db7128488d84c50c123bdc0218ee320d221045cc8bbb1db62fc2834cbe317ce2f345c885a3249225d42834ee397c22fb45c98bb5179e4b8c386c54519d9190e5a88bb50bfa2bf20a9c64310b202ec13780a9047244ac205840910a201dc43b882d111a)) (q (ReplayFast.packedGroup 6 0x1dd47338e57041237d419691e3002e05dc8a341fb87aa07ec00387490e8e228476a807325221dd47668a2900e64a4420c8ff1264a19dc134827f06620cbc4e4427f84d201cc948841906ba0d8c13f80e10326272432e86f90ebe081a766c07325221064038832d02de46dc6e9923d06020adc34d869f1c0d22861d88f451daa464474d92291d3616bc2038f45009a18f4292919b0ade1dd44278a291d9a3f442e6930b25f622828cdc5390a7a13e28c8c8590eea28a41ae832d1be93b5660d80a91daa21627a2c63d0762039c0ee8f2e9dab322c74d884f191f16bc9c746118c222162491c32d080e3614308d1f701ce306a0fdc3d5000e1d1c3a481fb000e148644f8c8b1c1649ea0fdc1fb0c461a64963938c83f7171c31186991f6a196c9a78dc11daa323c8c881fb24d602944f78611108231b426b8d7b17c107ee7a283990a423a2c24d86fb03f6248a8c8c5c70c461a647da865b269e15742a08e9b25221e6460d87db02da0d8c1118c7e991f43d42a08e9b25221dd43cc8e570fb6323a76ac5c70c461a647da865b269e0ec476a927b080e36140b7835d0ace08b403b4ed58762171c31186991f6a196c9a785411d363b543ed91f6a2770cec0bb8e3707d60c042199230a21f020c882910e9353018c339c9a90ce53cfe2e685cf1e7d44ae1c3836ca0c31be410345158c5e17049b2911b0bce03b428a8f4aa0bb142c2904fb59f6a4b0a76ac22d0b8e157496193a71d7a005c37c930320c24c849684ecd8b5e1b92744cc57170939964498857090a076c67c400798ae001a719c40124f536b631b919098630e4c5814907846e07ec0fb93a0800f001c5c247ff90aa1ffc42c428186720a02404c33907dd200640093a519f11fee0b7865f0b121fea3fec1c520b91fee3a683ea8b6f0c041f545b38cb2399432e459d854e0fa22afc855195a214467c8e89032a45848f2451b802a44ea22ec3ab045a0a4218fce8b0676207a003c007261909864208b92800f001c983878b01524e649c7880910a1001e9c9800707aa0c7c130932d0f1602a49cc807300ea15049c78e85042a1ff44d286f72335098613083db98ae2df2130c78b0152098462b885910a24794404819b271e01dc204930e84c31d443a187e304c221145138ab316b62d7441184b11cc627a48f98d471aba157c6ee42618f1602a42ce882313d227bc4f389f11aba33846368cd91a6226d48a4845d25e6171c3578ecd07b609843e78ed50a3627fa1edc0730a8236b474289fe84c30f6c8db82610a9227fc95a82b51e0a38da22ec59d227a35fc3c587510fc63ffc2d9845d10ca107489585b70ff632b22dbc78b07b646dc64480730a8216dc8cd445d8f56117403980750a82466c64985b79d0a1bdc4f1445d8f160f6c8db82610a8e16dc22e8b708b67318c6ee8c9b0cde30c21edc81b0ed60f6c42c459d8f1622442d98f0510ad0c7e9c980070e860f5418f8bd7171e208c4f38d311b9e4e445d8431f863e4c9c3c5890710323d5442882b70ff61daa18fc74327761d443f188a3104627a44f389f11aba34c44da8d7f2292211489e831f16b62d742588ddd1cc616749dc431f8e864eec3c5885110b21fec7198269063e158461685c71402373c4f15393a7264e74451920ea73b4e4c33b878b000e1d0c2e382690cb619642a090c9195a1fec97c8ecd13ee02e430c539387aa001c9c993bd23ce16cc9ce53bd8cee4e462e3939126594e4e33b939327771e2c05485c11a0e196442c826910a247942a087fb0fb64be42048e26a7271d0c3c580a927264eec45191d6a777208c4f78c6d12f627a46708d5d0ea21d0c3f18d7f11464eb49db885f227a33b45cd84b11cc637747ff93b9a3e630c29d6cb890d062e329c9c6770f16171c9c98d070cb2179c8f285410c424a4486553938cee208c4f48ce11aba171c3a887e31afe0c7c4228b5b16ba2acc2588e6318c637748f9855f8abe30c61669042863f1e2c6188f5d08120c7c15793ad272638dc4ff4a39866a28e29dbc0a101362b0c2708504a76b0ccc21793b387fe4262531c5c10bcd16ce2d98a62a763075c7134403880608b4196835ca75f023c2a64ecd8df245ec766801291df08244774fdd80361bdc7ee4ecd8f9e4c126d6c6f70a92127c7668daca75b088415682e4a757011c28353a9876e078424253a798fe4b0c06e88a0a74b066437553a38a8208529d0cdd30a821dc2618c6f70a9245ec61891b29ba70cb46e98076a7270b9471b82090442398c4f1400798ae001c5c152bf8d5e0ad40084c2d8df20ce461650658f8a41923c2c25d06f91d3621884331ca9157637b8549257d001e1ea874d0aba001c3c28c570f1632b4054885925224794448819b00ee1024984478d865a101484c47858f1a15042d884c50add001e00383d50aba1d343c580a927261e149cec84516ca4e66782878b10b138be51b8b648f0b1e1462b8b0a92e30044717478591461e2c054939312e244f43c58751104627a44f88d5d19c235944da8fff22921f8c94893991afe3fe45938e7f04321e143cf53938f1615049c9539991263fea9c9c5b10add46de84c8c89236d4a4674d8858a1330fac1f4816f2731001e1ea855d0e9a19dc9c988a3000e475c2e39327120f1e2c7ae82af081230ec71b89ad0df20ce48bd929121320fba003c6771146001c58a86831622) (ReplayFast.packedGroup 6 0x25ac4b9892111521a2425a84e704a203340574a4f9c66001c1ea87470e920994070800f07821dd460d818319562bfc6ec89e91aba4e2c3808a4f0b82479417a90cb0336341c850865f0d821d7c8cf9328949f1dd457f8e57043637644f48d6507262a5c5278adb1836060c5d39329096623541e588cf225e25541fc4e33800e0f543a3874904ca038400783c10eea306c0c18cab09f61b147198823183b1ed44f489ef1aba3c9c6368d7f0e061c0486f87ed1af6086c2aa8c1c9c671b143278adb149e2a5c57f8393104a27a46ae8ce127161c0c380938d04362e9c339c4b311aa018c3398c5899572ce48478aab143e32ac59888231cae27a44f78d5d1e4e31b43f790551aee0b144ec891499571a3c5934c1d8ae640da1e0c00f01c20f540038747015205941e091ed24f50f069c68dc710b20fcc1e083711f79188e6e383c11b923ef21e0c84115f9059605483d5000e1d1c1e0816500e601d42a08c8f271e169c991881923da3f320b2c3d5000e1d1c070800f015249540b28c8f1b9905966e6938d10b20fcc7828164878302a400783d5000e1d1c2e3855d078249542a0938f1d6e197c285851d1036185497e80a487830f540038747001e373405485c70aba323c34c86230782196c9c4905d0dcd23f6592839315d91f1e1578e3682cb211493b400f801e059491c46db85fe07f41314165801e2f940038bef0f6a038459d8adf1536294c1ea87490e8e1b6c8228bd30c9e1f1c9078bb9183a1dd43cb8c1b0306076c655863717523bfc42284e309ca2db40b7913f263203145aa8dd5015e266c4e385f718e235da057c4b3108a3574381821b11aa22b408380af11fa3e3c0b2899d0352281c4324cab8db6003c5f287c7183a306c0ed879900921dd45dc83d5000e1d243a39045241e2fbc3da83b7009a056c0ac80c501d2064c4228ba91dfe2db46ea84d7247a1284292858303861b0260ec3d5000e1d243a3904523da4c1a3e3c3d5000e1d243a386db208a0edc02685c70c5630741ea80070e8e18ac2e3874919561b6a007c3d5000e1d243a386db01c21f1c59a922f208a0edc007851d0c6e145c31588231746475c5d989e913ce34c42fb80f723ee1dd43cb8c1b0306076c7dc80c5032636346ae8a8f15a621143818b6711aa4c640838b4e801f41145e683b7009a38cc8eb8bb3104627a44f389f11aba34c44da938b0bee03dc2fa815909ae07240074e33a08a0edc02685c71c6630763cb8c1b03b6056c0ac80e90326349c60e4e338b8e32ae1db804d10b2100462d84150a82197c97d8add02ad1f1e1ea80070e921b6c1db8747009a1f1c6558775104627bc7938c6d21fa3e7a655ccab0db638cc42c520190822f3a655c7c707aa001c3a487470db60edc0268cab0a3a145c41189ef1e4e31b46bb823f1f3e1dd48fbc859271e316a7cfc7b51f3e395a655c3d5000e1d243a386db208a32ac2008c5b082610540248541015215bc28585a7264620647e6865f15ba1852655c7c707aa001c3a48747009a21643ba8caa983b16ec32f865b1b8248023e3c3d5000e1d243a386db01c243d41db87c70802316c0248541015215bc28e85a72646206442892fb08e63cba3e3ca4f15b641143e391f70c56208c8df8bb713de279c3b68c1d09c613944228c6d01ee2dac395823f18e2420c5a951f78f8e41145e883b7009a21643cb8c1b03b6056c0ac819301ee208c4f489ef13ce35746368d3127161ca47c784d7176e149469385ba8f8f41145e88b39152e293c56d87c50f8e47dc31b862b10462e9c5db89e913ce35746708d311ffe3e3c42c87751836395c3808183043623546218105181d47de8228bd116720edc02688591836076c0ac80f71046279c6178d311f1e2edc73c886122562d4a822c3b7009a22540f0863d1b464a5c822869b0d3e3bdc8b38ad48db71b6c91b519b8c6e179a76ac77716fd3b3612b82908db70f5400387470db63b3476a889f260e30d44284ed59daa30d49834ed58152323c78293069d9b001c36d8ed510b2306c3cc930703ba05bc91e819d0d361a7c06d8e55056a0fbc40e83390cbe152404646db8db63b3461a930ea32317045354ecd800e37348c886db23361dd461a8ecca3370f5400387470db602a46478f05261d46460038b80a133150478246db800e1b6c76ac89f10a91b6e1ea80070e8e1d245c08a2910b21dd436d8ecda64e0f5400387470c7a1d240268cab9956208a6fac0e9223532ae3da89e913de35747938c6d0fda165465546db83ba01c4039863d009a05bc91e86990d361a7c42a86db1bea0e0441289e913de35746368b7d19571ed49c58caa9beb056477b8ad50666110484c4a29983621620fdd1d710c903861ea80070e9207ec51492390756104407082231bea17342e78a309beb104442c879918361e5c28a930698cf171c79f4a2983f648e40fd800707aa1d1c645889f1daa3b3498341fb87aa001c3a481fb08220eac514852190b2148446e927a945307ec20883d5000e1d24450c3ab10b21dd472b820901c30d7440e841106ba0d9419780e08a431dd451440e1882221643cb8c1b0f32145407092fb0a9228c228ac16f1d1a374a0fdc0070a420f5400387470e9207ec31793650a2a446c9c680ed0152131476a884f0f5208b49c58ff118ce27bc93541fb87aa001c3a481fb1142101c93d48a190b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170432d83cf04d219640b4854118364be2822c39b024d40de5b38b6b16b62d7c61b8b6893971f544e54c3b85a630ea7fdc22f20b13f3627792d68ca7194c5b38b6b0f5a2da2655c6f119553ef698293470119032e0658c0e9f3f4d0408b832b102906de0db81c102b1032e06587831cae0b143f74f6d81a646f27abc5c70cb606ec9bb4f338756088c1b24e17865e385a787c3ab24891b6625586d9070e34141e68f0e9d6f0c7423d4e5d80e616ca725c8790abd38de3e9843d10e538ce3cd8e4a9b8f06cc0c892ea99571dac0538722991f111c036462390f2188a28ecc570a3930c656993b7157530766598109115524860098015134914760038ef30a390f5635683d51241263e4c78b8e8a3b147454bcb59149f21245bf43d58b8e0f549bb91eb1e661f4c967498f97ae373c5d8498b97462e6c6768b868feb21b43fa8e4a9243171c35683d523d63ccc3e9892122e924de225886e92431ab40e081bd0cc24ddc947451d8f1614723e5c447185a02321e7c3cf0e9b170432d8e270bd9188e3e5886c81771bdc2a480ba8a4320640bb8f571c6d1476725800687ab1ab44364243887e1acc43940cf8b9a090a007c1150079001e003800f17e20f545ef8bf317ce1d241328747019e2f543a6851d17da188c5d585c10a422cf44908e67126e2c0c1c990a7094217b486580ef2142197c00c8de8926f170431b91910bce12842b6935724e21ea4199842f07f924860078521167a0f54003874904ca2f9c0678bd50a3a188c5d585c117e61d1c054885914c617b41f98637018a30c48dc4521801e0f5400387490e9a14745ef8bf308220eac290462397e22fb43d68bdf0eee2fcc54f8a5715c6208c4f489ef12ca35746708f2718da19cc93387ef187e12ac162831303de24b44978c3d1226412462c821c8a3b003c0678bd507aa2f7c5f3800717e22fcc54f8a5715c61d1c27d874904ca193c3a88623167a14743ba8c1b030620445d585c111422c0c1c98dd91cae27a44f7821b1aba3c9c339938b05ea17b48658d0721421b040cf9105229a1fcc3db8f6c914303a48c84811904627a44f789f31cae35747938c6d0426086c38083c1096612ac6218063123a24bc4b789010ce60c4c3f787f30f6e44140b09207020a040c273898e8ff701341db862b24b119ce6368f270f721cac17487ee8a3b1d340678007015214742e085ed23da19ca28ec00f0c462cf45f98bab0a3a2c0c06983930ff51476311874d07aa001c3a387491bf60edc02680a924aa2164039938f08e6147440847fb9cba46e23d7c3470dfe176a125c24b0e551b7649b85f68c471d3400783d517be2fcc0038749082222822cfc0cd11a9033e1ea800f17be2f9c0038bf117e62a7c52b8ae30e8e1d2432786c50e9a411444a89291606167c59e8bbb072620944f489ef13ce27c46ae8ce11aca3c9c6368d311aaa4e2c9c68bab01a6377c36e82a3019e2fb43bb87ad1da230fc31187ef031e0ba489788d2819f1b1432780cf0eea306c0c186228e9b003c5c241fb83a639a2070c5c110aa21442038e9b0ada159c97d91e4801f0f5400780e12455059616382c51459038600783d5000e1d1c5ee80e117ae2f6c3da816503f635c460d87990f2e1d344328845083a2d948db816f103a3a343d7474d8cee479c2e38f5d265907ee1ea80070e8e003c070884523da2d920b2c89f108a2d9446291ec81c348ac5bd8895019e231499640cf912a02a46478ffa801f033c0079238815f14bc32f400f819e2f940038bef001e2c040708b3b03f62f4c0b28c1b0f32248402480af17524c1c2e08f5f02de44ec3fd865f0672152423a40af8f6a4c1c06981830eea2b7c54d8a530c9e05bc91e90010cee2d543a68bb91baa39f4057899a8e9b171c693865f0e9a4702490c89f260e231661a88548ce74954253c54125f50f0638188d50e0107ee067868f1705033e067922f01c2033c59a800f15f60e4c41289e7185e33644f48d6519c2001c5f183d50e8e0f043ba8c1b030619cc5e687bb094e2e8c4908b3515f60e4c41289ef1e4e1fbc4f38cd913d235749c588c505ea0bac0fd4921819e001c1e083d50e8e03840078b3515f60e4c41289e919c235944f38cd9185e2f8c3398775179a1eec2538ba31836060c3de88c5966a2bec1c98bcd0f7620944f889b513d235745238a8f1ca64e2c380821b05ea47948eb90cb1a0e4284360819f220a433481e44a7979a1e6460d839317c6291c5478ad301a60a8c4228b67186a05bc42a923d113e19dc8008b4f234647a41b88ead0596129a339cc1b03062cd457d8393104a27a46ae8a47151e2b4c3ba864f0d8a188c5d185c10c5e446c9c6911f01c612ec99380691359188e1c985a5904a27a46708d5d1ca61c0410d8672819f0f5400387490e8e13ec070800f07821dd4132864f149e4b8c6e390f50c46174c411864f13d227bc4f889210b4a21046ae8c6d1aaa017c57e87011af60e4c0e780cf091204e425a804b118a25aa311c82325c6099449085a50c4619bc7de46c3a19617a22d2c9ef183a3c9c636805d00be1fbc3f68d7b1aee0ba42b985a50d86262a527c3d5000e1d243a384fb01c20f043ba82650c9e306c0c18cab149e208c490c7b513d227bc60e8d5d1e4e31b46bf87030e02437c3f787ed11be4e546bd8d770426086c174859b00c6233c4658489220a) (q (ReplayFast.packedGroup 6 0x2c245ad8b63127a2bb272ec0bf023e34ae39f8f1e823f02fc3a5888b023e0b0c4008850823f02fc3a5888b00524a6451b8b5f16b62d8c65684e10d0623d477f4029817e3974695811f00521d1489b91b9225e1c32014c029237134ae69591b8a27f21145f34e5d911a21544288e9b0ace15ac9658e5c8e1b2e143da884516be2d6c3868b62a26f02fc79fc745226d34ae695927a9b0344fc79f84529a57047c01491f7250a02fc645888d07661d14695884516be2d745ad8b630d062aa2695cc8b111a0cac5dd8b9917562f5425884e10b4604c46c080f71d361064695854123cd486e9c79290a41f1ed45b88b750e1a2de28fbc0bf0e8a47a62e3910f105a114a8f3d2690b6544be44789289c7b0b8471e91e706b900a6014927a905f2ed47c78bce823f02fc7918f1e805302fc791811f19162344417888d00523af65ac8ebd16f141d64228b209f9f21145ab4ebd970a2dd45a08b0b20d63f3c341921a805323446458f23065644bc40c85cf0b9a00a44e487971836213c75e835f03ea039c83a4f2391163c8a385c73b073a1c2c7a151e7816a03c28e0d093164944de2e3865b0cb243249564f1fa6522fc2655c30504c5328e438886d0db22a92387d2e30f5a2fb2385c70f0e164d4a537c0132519115619788f688a31bc439192dd046608ac702854708a21cd478f808c88a31f7c6554329807a328a12fc4b11731047e3a585c7017e18a430784ed09de3ed49bb924d225e1af440f8659023e097c97a87610ece29bc228830b06520b6416d8362831b12c46768f79138e1e0c3c0818c80530cac0148ca3226e070493a84549243004449051b9a64e2f9a539c0eb076a18e4539513f8c7e0ea26c0c4b106be0d7406282091b0144ee0fa803ea25f0e7435e832b2526207c03786f725e90636670818d0bad049600c8124831b06342ed511f8c4a443e2e3860f2192196287ec5c108a54236436908d10e106360c689a8a19b11340444243a28a090a850c383167542367008aa4a0bb0e241b75059a56e2e0a05fc0bf24b6416460e8006a0b302fc5c14ffb84d24c6c32d4f9f8bb2167e06a859e9eaf162c2a64d37a3ca4dbc68f8d3710b1385668f88590e460b7c20d4c49989220aa703c2312579371e4118c4993de31b4281451d90f647848a2851d0b9e21544388a4118922a9228ec87b08a502fe28e80bf000e2a5c43e8dab10da21c48a28aa50b1616ca624c58b0cb920565c0896516f51d964248b588db3024c94a451f889621d205fc51d017e1d243c886f1000e4d7c3919381256e3fe4104894120820fcc4f48d65082f0d0c59342b99282196c16f819500ed02fe00380bf26be1e443788ffb256e1c8c7ee8231044a250420d81950cb6173c4fe40bf8a3a001c3a380bf10f64a5c8f087d50fae371c32e827f8eae284a05fc007183a001c15c87d70faa1eac28e87470ea2193c05f8819103a17342e085c70b9e208c4f789e713e231b46988d550db2322c4348765102a31240cf808b03da088c13f8c1b23c602a494883f3082e29342a0938f0cba1dc42ca851f02ba0a7407a829116f20e041d880211046279c69889ef18da3c9c4f4890d19c20f4c5b98b8121be1fc416482eb16f62df453a8b7519664232624c0131c0e216494884190a8216ca40ac7ab10ba2d9c5598dfd16be2cfc0cf931311c51d962e383991f3e3cfa36cc00705721f543eb80bf0b82171c2e785cd103a206428e826516b21b6493f8089033e1eac41189e91aca33044f38d3113de31b47938d5d17022dec5be8a75156e2d045b98b79164e2dd43958e7f049e417c659910e8db31f5436c8c1b0eae19740b481951d2e21a442a46d98fae1f54428885910d2335440a8ad5007a1d9470a40bf85721eac28e87470cb609a432c87610a821d5c40f80a910b24a4405f8a41032a067c7ab90a900ee32e45ac927f104a27a46b28cc113ce34c44f78c6d05821b645be8a75156e2d045b98b7916ea1cac8248cb3189132e69bf8a62823f4ddc65c811f15a91b6693f882313d2359466086d89973157401e93768db3208c4f38d31185e27bc63689e919c21b6215cc0070572307643e8dfa8573001c82c851d0e8e307440c881d0b9a173c43a82b91022306c4e4822304fd204694885410ed10ae627d8265197249fc2e3881905721dd44088c1a8573208c4f48d651982279c6988c2f13de31b46708d5d083a21643b5927505720b546f9819f03da2dec5be8a75156e2d045b98b79164e2dd473f836b1966093c8464e178ab64e6a65cc8190896113415c877518361e648d38183104627a46ae85cf0b8e173427d82650ea22174327881107023cfc0268e1717022dec5be8a75156e28ac65c4e179666275c381825724c520460c1882313d235943a8885d0c9e33045c08b7b16fa29d455b8b7316f2204459342b990b21dac4e582b305aa0ae260ecc1d104532e65b9881116f13076003905d183a196c1348c190cb215049488c1b0eb61d7c0b4816d1392004c12a8e16983b279c617800720b214743a3927f214227a46b2927f16b2279c6988c2f13de31b46708d5d10ea30746f2844e983b107466082e716f62df453a8ab716822dcc5bc8b2716ea39fc1b6905f1ffe307236ccb7b16fa29d455b8b4116e62c9c5ba8cb919661b62850d3771f6203dc20e836d168141760038875089a112c60c8088a0b3) (ReplayFast.packedGroup 6 0x5b40ce423d9d4608f434e91b91d4608f434e8a3f16be2d745b78b5911364b1446889af23a62d9447a877518b62b942b5846b16b528fe751823d0d3a28fc717446b8c761bbc235883895531d1441a48138f1649ea3f3c7911d7a029c3b5423d9d4608f45b3913f0d621acc04c8b7d110610f443787d707b508f675187e7147e1acc3588c570cee3e2c4098b5f16d62d8c6fe823d07764b147ac8b650c822aa45ad423d91060cfc11e8dab03c9204e62b86b10d663e2c441867710263b047ea843d10de1f5c7c34ec18776220c9628f590c8246bc7f18ec10a353f8e1dd8f590c822344441843d10de1eac77f84e124493b060088015002648a455489a4956310f4558481391061acc3588677067e23446d58fe3047a1f74437843b23423f5211ec9af11a24b14441843d10de0bf424184810772316c209823d0ace204c520c65f1d8229028d0d07d212243b27c5c88316ba331421e886f0fae3e2a833c3bb0c8246827d4cddf16053316008801524291f9e3f38b58928f0424426c84d181d1f9e3f38e2e9287190402687451fda1b040e181b91f511f9e7518cc516e619dc35886b3243e1f9c5ba457f8f5a15fa3f3cb791702022443b87e720ce2dc42708eff0f5a21443c88b7e8fcf2dec5548b710c820ea441e883916822c2c4248381043209245bf87d710de10741b58943128e35746948c6d0fce3afa914c011002a004c4f151af97b62e542588dcf235e266a912c8491725487e75186b30d622dcc33b8b7510ee2bbc044909116822af45275091a12217f290ac01313fd46163a29184998b33145ac51af9aba46ba662d215198a49ea90ac87f195a293a8fdcc59078147de2b585baa3d70c741178a34a3d3131c03b49318c7a16d44984ea382622db47cc8ea2a3cf3ffc8b691e198864124874516d8f0645b2542c04d150941a61959068a35b2b548d64a8d881e2a32387c7e30e1d047619b811c9b6f22548e98db718b546761b68109020e467228ac51500ed2a1631b8a84a35b02148d64edd9b5a3b7276fc32d1dbd45d69788a62951b01c45465147865a451a60ad281182944360e2910c95e717345794ded8cc637b27dac81d1f69459e2df8dac8f971f5c3e5445d863a117215ec2bd0ac115762e6855ca28320648fd5137838a4b82893c32f24653b4e2e28ed2a23f16fc6e55117873e459a84ac5f122811e3e37c878e9c6f221c71b50858d3a478283cc33f24fd204e40c921e8aa70e5c409415f812a057a245c553091540960d9912694b3124452c4f9990922fac4228c1d17e53d5e6218deb181e092c61e4a35876e28d279fcdeb20e230f434292e89e3f237c25b4ebd8f224212751c1311705092e3dc824a9cbb19cc83945338f6e303a246c90b091a17d434085329c5f21145c24de99ffe39fc6598deb18a61f0e3e18d81849e1caa47bce7f20860f02228c6f10f221c7447b871e826304c422888d1261d35e6378879127021c7a098c13108a223445c24d4189ae4892695cbb715fe46fc8124af195e22d3a65fcca310b2065420d4ca38ace1ea22d9cb7916fe2dc42bfc77724291446445893e88a349ec098cc2910ee21c41848511089a04c43ea8855002229042bf413190ee21c46148cbf154a11440988c288a2321dc61488710612144446885b28a2300a443b8cbf106e21c42888ca29317262c6fe4cbf98ae188c54b41f990da21c48f587d303f132ee5c3823105360a5c18b8262970f08ac75143bd8c820ef24c5c84913c923de9538801a662029c3b847f58de61c72386c101049234ca229c6ff069107e62e3862922ea06f40e0928f0cc103c616f8076817f02cc0c980f0805302fc01485c11c9a20b42f48d070bce064c0548c1b26ad00a605f802903f21ccc228c8771b6e21544388c2908a621442e687911a3e3d5c552819523f10f6e5b3884917c107e605f8029185221dc438830907b611440fc8ca30b67113c0de857f90ee30a442887570cb907e62288029017e30a443b83db10e207e4438844d06121f54044445187b600a405f887710e230a46fd81f887b702fc01488770fe907e655281318b1621dc43888511cce479a014c0bf005204c444688551b6e21443c88d1f032a06647be865d0afe1baa098c0bf00524b1439d93090e664d7c93d879108a1047e39d935f073a0cac38585cf0b9a4a2c195822b11ee3e649a980e71a3d00a605f8029023e223442a885110020b8c0988cd508361ea40ca81990cba1bac2a392970b7104c642a8dab18b6320c2b592cb0b65047e09880bf023e3cfc08f85c7017e00a40fc86290cb2183c24b8587261226bc4478dfb1bd107e605f811f0052443c3168cba823f02fc08f87450e8246e478f8a3f0e19047e0988029017e047c39f8e2f24f6234475e411f823e46e2098c0bf197e1d141d38d2b017e32fc3a291e9250a02fc65f8745074e0f6c8dc864f03f22eec5cc8bab17aa138425885a315b204c44ba927b01ee32741348d7920f235020fcc7b51316063496084b10b4607e450b4a3f911e37ec93d418d947e2b2c5c6818d175d262e5c38b9b173e15144c54cbf87b61f8c01480bf0e963604446863b10aa4a5c65f911710a138be51b8b669b0349ec4689308875319041d443db817e0f6c3a08f1e9a57223488f8d8087b734ac1ed8be29a5702fc72e8d2b017e4254014911f197738bc51b8cbb16ba))) (q (q (ReplayFast.packedGroup 6 0x290c5458acf115526de020803d0c3124f64ff89a113c626944fc89b7127a275a50eca1d1fd52b161c28eac95531e8c25243198632281e12c829880d31bd403445b78b6e0fba501c6130c1e045427691d500d2356a4fac5c7255a19824e0c33921b119562e3860f0c26432432a49a38a5614a42b485ba933b2f2c5e88b8d1be22f3a4c8c0851fa512962529310931f0e9c7ce48db91b62eaa2bfc57f168925263948bd6892b14a424a8a5e92870ccc2208ac48aff15fc5a8492390b215bc782457f969a2d3c5a58b530afe2d0a2d9cb810b662dea483cb4d16a21ddc5a948db97ce2f7c5ea8bf1173215fc5f644a5894a48ea40bc53d1e091956052866085fb0bf414c452182363642252c11f094a206c32a817709ea349c1f792bf0a41195637c86f713f912962e3881f094a0cec19c89fc8c9318a45544515918a214227acf050a823a1201fc03d007e0dea252c5490176456460d43299106074a08fc11f10421e8c52741878f82210494f411f9042293c0c384a5023e2eec99d811f030e20845278f230752145419486f709e914561d48f230df2241a27aca010b9e145208fc1871e4620845278187023e12962038c4e823f2e1408f84a5030e2084527840716f219248b88017065a36143ba8e6726a208240fb8c6b083a280c40b44a58c92047c4108a4f030e0cb420384a51d16195427a48178d06164a32ac649023e129437d8821149e061c203832d076648b41af8209045a3b7c6c2929d017e1dd433b8fbb12863e445c28c6b25c610744329249140e26e44ce8703131d12964108a4f030e0cb499e8821149e061c2038649023e0cb425284f589ea05bc9a8823705c236122c9d2e310c913d61968edf07de01d40388cdf0b2512964108a4f080e0cb41d9922d06be08b446d8edf1b0a15b42b38175017e15ac2528659102e36fa252c821149e05d42e687350caa129427a4649830e3c8c0c3864910ee322a324c821149e061c49188190dee1be428ac32d080e14543e38c89007e0234045803d0c9114566c287970a29248e08f8821149e061c4918907856e005c196840718d6449c1f7816f18364d4496a8906924720845278329030d205e7eb86c086530cb41948407124637bc1ae83b5017e207c32288171a75248e1968329124608dc17092d51911248e203832d076608b41af89231b0a02fc3cb85151a76173440bc735221a115a194d0e70c8a00fc194411f9042293c08f81868b6316c440b48f5869e2dc246dc40500ee05bc76f45fd9d0a27d22c2d28715cd06a619684051d560d7c11980e700ed047e0d483a9023e101c6c28d1f0f4a1e9c0b78dd31a76451c1588457038a024c7be411f8752101c1ce811f170e361468f816f228d0ea63c88d84830f2084527818703520ea45dd81871042293c99d8791128202ec4a48f0487532df44108a4f030e0ea42c24511810a005456a90ed22be3d921d4c7ab0a2206a42fe8bf125c61bc43c883a88bfb06a43d586fd0f5a1ed438788f50de20ea61d487690ed64a9c15782b7189916160c38821149e2de40d48b8510821a0c5bf83a91e022dc21d4c7910de21ce49b9871c8693453c15d42ef89c23f12175c4e30e51091e359844910e106a643b8efc830f2c9c5bd8b731b560ea44108a4f07962df45ba8b8516f228ac53a8ab7170241ac3418585161608642fe89b313be281c50c886505d61e0c0d480d50cde43ac3688997030e0d220d4c2190d063bfc27184e51886233c6f5895507f206a4607939f048e0bbc4e389cf11b6359484b8c3c835306ac0d48f8f133e268c636920723510bae75f87ed0fde26e44e082eb062234c46778f8f21d606ac88245fd8d063bfc27184e5137a26444ce8ea122da406c8f390eb1f1e4e7c46c88cb181e0414454458596ea2df46d58b8116e62de41d48b8520d61a0c77f84e309ca483c55b8a2b1042293c1e582650b0a26cc4ef8a07143221044328b7f083a129457780d31baa2b643f78783119e25541fc85fd16820ccc1d391b718ce0de42a08f8695b30bac56c8c409bab19bc572c1cf0da12b6610d916d058e270c1a4cd030691161655b8a2b133a3a847c78d7701ee31c411f8585168125262a093a31d0a280241ec4e115b117466ae8ce123cd16161998e6087532dec5938821149e21dc42888c50eea36ac5b98b7d16ea2e045bf87ad15ca2dc42c28b0b220626e464e872b1c5e08fc19984450752174474590e68b0b2df45c08b7f0f5a2b945b888770e8a461441e883716822bbc1c0810101a642446ea8677094230a44389145191a1074552836d0b0a25242938d55008604d27ccc039006a00dc69947cb8f960cec0bb91fc894b19043a284a49d4715248d947cb8fae0ad43e586f70a921dca6fecced0e52415427184b49b572084527888b1d49191637b86449af318fc77b4cfb99f635e45924cfb99f635e6098869d111a322c93d4cfb82621a748494a4f949e2db49548cfb149e3a8c5b64d3f8f224e046d58d7885f30a6c14b82f904c533ee5c18a4f9bfa293c8978b25212604c459286b10d66220c67d90bb10de1f5c69f4a4f949e2d627c5ce3b24f53e1e035865e9c5f2c2c9438b40949f37f47178877164e322c5274ec198e230fa6fec23d16da3e646fe4ea390fa212480c4dfd847a2e0a6d5c0a90e4528fe1d29050935f0ee43a2883e91eb2f7c3c88bec88d7) (ReplayFast.packedGroup 6 0x5a40b980770f2a03bc4fb44538abe28045f28bdd114e024c5cb8bef17a6168c1ef80670b8219646e392ed1772491c2708b3b1c9a1eac3ab8e0d19da271c4e68d6512fa479442c8501018a0fcc2294e4d87be17046e9865a914f278c1ef8029114e019a717c3df1d45374e0de887494030f7c03385c11402278c01486bd0b823fec45345fb82020e3489885fa9403278c5004dc784d2196c27981bb0c0d053e2e0814f0cb531ee6768bae94030f7c01480670b82196c32b8659114e15040b48ffb00ee306c42c80ef07e6136486d8bfb18e62c9a4f1c06707be26b67af84d58f321352453c5c10e9a4bb426582b91d790f7e0338c1d07bd19c6871910087bf392c2af86ad0d3a1ac427b867700ce0f7c5cb8e5117a62f945dc8bef0f961f5c27085a30ce2140425085c123ca298c06792fb0c96150406f80e9011a306c937471f87360de21efc6770d5a0f665b88b7d19422dd20a6c86710d61acc2e087cb246227046c88475103e46dc7a687970ede197c1ef885880cf05347518067029a091e2af8657170508a62e086590cb605bc40b8a0d088a31ac98a814fa1964792033ce4b00cd03be37a82290e3d019e07785c1029a1964864865b00ce443c30c8621017206ec56a80a52446484c2c59113141a31ec26c874c80cf053432b855f029a0f64014814f00ce091a321cd1f00ee216416f871e87b3053407785c10cb619642b0816f02ea484c74588170c860f6442c877511e9190e90983e91e0a14e404c86431fa9205e1ef8c2710b103be0a680ef0caf21f487e40ef9c9602542e0814d0cb23ddc048865b23ca298c3a681930166111c5a18c6b01de18846e3414d9c9605322dec0eb06c9091e2e091e50bce4bec32580e901be091c37986f513f914f6358816f0336197c2db8d910a990f9e19c80130562407c1f4434f999a141a0a6c34f029a157c356869d22ea4adc32583e7094214f45cb8bb917d62f4c5f78e8317c914f62af86ad0d3a05341a792b722ea192c1f38067894240dc4248be1176a2e4c5e7902b00cd0f9e2e0924723ca4bec07480df1c2a347c37986f510b233549d7434f829a1a742de86ad0abe17048ab886b00d20d3c250904f09863a144f2801d13f228044f18e8313590d3e2e091e50bce192c07480df1a3e205c4918e8b011a195c1a442fd9cce441a0a6c14d0d3a1ab42af814f040b21f4734414d8abe0f9c0a680b70d5a1a74661814f9b8e0d3a0a6c3e70abe229c34e86ad0d661ac42e091e50bce0314325814f029a179c325903f10360de49238747040a21bc0e988510f560bf43ba8dd2840b21f4102834f97d62fbc5ee8777069d0816923881b0e8e208c5fd89e913de35946369241068a0d1c1f9820910b20fa43ba820505f239321f3c55f114e0f9c433853d17b73a7442a453d8abe14f4453c6b30d621ab489b8447203e394404c8fd50022229c91443e78a7a45840b7904f1d0a12842af86ad0d3a170440f8e8b04720f9c6c884bf0eea1ea416e830b047e2f6c1a7cb9717722fac5e98bef069e2f925edc82313d227bc6ae8c6d0e022f5c5ed8c3f17b1190e9148013114d14f635686b109ee1a742af85c1103e4794531831f0c963a2c0748d91093e195c29e864300ed374e717925713d227bc6ae8f271ba53a8e43d90fc9d43159c42c43578eee0d5a745c33908e9205e68f8859102e248a730c1d51e7939367178b8316f62dfc5858b2704322592717cbef17b62ce43cf8b1c9ba73c0c3f68b2716f6440c8888b148abf21dc2af4dbf80d60dfa6d5c6b10d6621ac9a0825906fa0ddc19b8aa09b231ac435980149323004400a803a8d8717043618d0685fb264450882fc94b71b64227808714b50aa615483150615349e06f85ea8abf157c28a8e4c99df1c1c83e455f8abe1ac487e48f5970223d45bf455f99de157c3ee886d0d6636440088d2699df33bc43784471c9933be6778d918c72360e0058a6299df0c0c1848cef1a4d35e630483ec9a4f17040708855001618242f64cef98ce393247acb7d16f223d45ba46fb8026220c00a86fb1e6a25c400a907d01321f74876801d13ca4a1c437824907123b92386c43b07461f82383c4e10e191336383902f046a01d4266434986920fc2640cbbb167a2d5c7bf8b0290ff3ea45d5480b85560fba1f1c015002626da0f1c1e3103a46dc3cb854110b2202c32e41e3903e3d7464081318f32216208fc1e3023e1a74098423d8cc205dc1f18c15103d078e08f823d0d3204c60f18130847b047c410823d023e21fc6774a1d802a004c50e4cfb85ee0fa2677c11f111a145491d4c8d8de61bd40464c158de61bd404748b5916a305425e808e98cf0cec6c14c4fa0fa3f549148099217643b44b8810101a60e14022824911e5313683e8971124248a4662802d21752d0e2b082b1054e4a740464aa5954a3faa50ec01114392aa64208fea954b005400880131faa48a404c8f6b13c908f611e8cfa90ff226c0e943d5877607846bc4247848e1c742b38076848f1c84170871c83f302440498ea283c7223442a885103a6102c782856b19061bac37293610c7e078a08fc11f094a1ab4123887f07aa07e441a49f5886a21c2123c11f094a1ab409886ad10ee30a428a8871048e11145528c8d0b1627d2520c8550826328c52044a5955249ec46884a495b30c1c3b94a4394962a4c56b88aa93af)) (q (ReplayFast.packedGroup 6 0x1d4427d85c1104627a44f78d5d1aca31b406c8ff9079242bc1bc823f01ee01ac32f875b10b20fcc5be93950e562d645bd870503422c9c10c8dff15cd068641189f11aaa3fe401089b5229227a44868d5d1bb61c14593821915ce068458e40d980ce053426480b102f21ac435980110fae1ab476990e7157a112c19b8367183a1f2c173867701561314250875109f617042e9826505623a5c6d5825901ee197c1c082a90eb601dc42c818307e62df45ac8b7b104627bc636939513e2355401089b5229227a44868d651aba376c38282cd164e084c06c872b04a2247462188a50f020bac5db40d9859a00841a280d91702068616687810f6e37ac465892b18a623040f8804b026e42c40d083d281b32bfc06c878111d106561e18b8317f60d243ba885907e639ac17c853d164d05e62af8067029a132422984c5097602c42e0865b0cae05e40ba8169011600a403b8c1b0df2436c42c83f305b60b7c40f81ff032a0f0c149926d164e2e0c29ec82313d235941a18b7b04322c2a0cac5c10cb6464476e80c520f229ea0bcc5c108a6196432b865b029a019c26284bb09921284058855f02f222840ca86c310b21dd43ab861d0a9a0d2459d8bdd1ed214f20bcc07709aa05e2229c55f00ce02c40a686b30d62307422987d70111114e25d84c90942114a2a6cc1d21b627f2229c453170514f66d991cc88a7022404693050eea0d266ed8b7a829b053405885c1183209a432c865b0a820d249b7938308a614f493c874c8a7b02c40ba878d086a0222229c0910f9605e21a4c14d0452019a19ec73d1e590ac62259056851b4cbc6e28ae8829b1acc35886ad0162019c2af85c114c6479431b814d25f615242a0828d26de306c948428d983a0a343788e1503362502146c53d159a307433b82b12686307486d828d103e1d843ad885910a2066c304841b10d6004412c82a8851b02d423a414d829a1452141c69d1d4503867d0847a8163019c14184c90162038414684c526ae170432d865925ce15da141c0e10162170432d82830e990a36033828d0992038405885c10cb6195c32c8f77197e024c038933e851b019c0588228850745146e94247876e3bb2114c5c12336053a070c06705060384264936f1a3e3612070c0e10162091a070c28300ce0a34262840509420cb405885c10cae36146d689d50eea0b841148bfd01c220aa15fc4470b390a9e5a19208851b157c058828300ce300c2e0832d067e0f2c27d865b0cae101c6c282f523ca08a432c81751e9e1dd465182d705c20314297882b05820fa477889e913de27c4223826513a235549098b7d16f62dfc1468e5703da087448889171256230c0258b41054e2edc48c8afe854f1eb433982a10ea50a362e08d850cb24e0c2b393ae850702c4033828309920a9a141c0b105060a32153c5c10cb615840b78ce8851b157c5ee8b3b17d62fbc3bb8adf14a6019c2e0865b0cae32e432c8561054e05bc25084bb1eee4c5440b8f051d1615c46e58a0d07d22ee45aa9079083a2f9438087ad13723dcc61784e323390a0e05885c10cb2019c2b0865b02de33a498a8a0d09420a9c32b8f0517f62164412877501c327a46ae870116f502c605880e10abe4162058c0e10162019c26493830d661ac495b8d37191a0222058c5c101c2019c26491e5213a18dc865865f0d5a1ac42af92b722ae21ac43380b1051a153400c801b0de6207c19e8b7d17022dfc6c8828304b21eb411f8ff91a5d0a363d284528507170426491e5213a18dc865865f103602d470a82a7154201c42a6801b067a0afc1be830b07920a341418720816303848ab886b00ce13248f285c1213a18dc86586b30d6201a40588d9100223a2c1a440b181c24adc5c08b7f00ce03848ab886b0992229c17b82ff0d5a17048f2909d0c6e432c95b80c50cee157c4fb833b016216dc1bf83f317f60f0c93589e913de279c4c58d6518da34c42c289e31dc60d1473e8b22931713248f280c50b82427431b898a93ef17040708067213a18dc26491e52196197c297915710d6229c14e92b70c1221646ba877517f620ac4f489d10ea6278e3d68b7c8b0b2bec2c28aea931727c46aa89e91aca2fec39e8293053208240218b41068e2cb45748919820204d2453cc67114d15de9488e670f523d2410240ef839a4412070c0ef0abe019c070887d1705122e2bb848a914f17042f391e50c6e432c6bc40e181c2214442a83df05c61ea23cac013131508169488e9b1cb103be0778205152d14f624b8fd08a03156c2aa86ce88a7081466a885885631d240278526854f01cc2628ce881df1acc35886ad0cee019c2e080ef1b2200440098fd51242144400e89e50eee208c4f489e71aba34c47e382a71b5a39f483e42a789421acc35880111b22019c2e08e8b23ca33a4039853c81df03bc03385c11b0a2164782840b098a0c7c67440ef888e1ab403384fb0b82174c3ba8e6701de0cfc6d6832d1ac631ac69d806b054e0ac417f817700ee0dfc0468551090e2dfc5bd8b7d1e9e20ac4f78c6d1e4e27a46ae87011cae12d44b5891916822e041f3c7ad187e1fbc1628d2c81df1acc358806701de0f7c2a68f051d0a0f9c04643df8b8213142b38cb90cbd03be00c84bb19d1019e03383df0c4603ba0b9c43d0fae21ca077ce2f0abe28044f183df0052019c2e088a708a609a432c865b0a82) (ReplayFast.packedGroup 6 0x30fc17590df03de2dec2bb85f71b4a4b7c5a68369233907be41189ef1e4e437c4f48ce11aba25943bb877d03de1fbc13382c50626310449790eb12260872150c82313ce34c482689e919c2344c6ae8ad317c22f5c59a84950541195e04880950fae1bc43c88e71260a4c747ee8fbd0e6a196a322c04d14b51236255848c8b3b0cac1bb904506fd16161968407054d15de34288af181e25ac78f8d470d8e0b24824455f95ae2f3c5f48bd9166e1a148f38c0e892b2b4c5f08bd70efa125227fc0cf10e912565f08bcd17ae2cd434286810efe43ac455448b80ce0b9c5d48b9f17462dcc60e8c57256e2e942408ba687a31f4c63b42bd959a435a108c8cd1c75033e033811f019d083e4118eb313d227bc4f389f11a8e33846368d31136a402c28085d90bee17d473e90ab0da2042427281850b0205341259012819f033c35886b300263644008820f003a315c044420f819e1ac4359851b1ca2026410780131b220044020803b15aa02143568fd500ce19dc3f1882313ce34c46e7922901124adc21d827d26821d241d086471345083e03386b10d6633143568fd500263644008895d129a00c433b90ed041e007486890bb070e209c4f489ef13ce35746708d6518da34c487585f7020e042404492b712423ffc6f488f6841f019c35886b3198a1ab47ea80131b2200444ae894d006219dc41189e913ce338469885f70bea022495b8a31124242ec875814d820e139427181091826208c4f78c6d13d233847ff82110f721caa067c067023e033a085c0350215033e15e8c1d019d035e41189e71a6217d427189ef18da32cc2fb821101ad033e15e853d057a1f2c3568067149e1ac433b854d019e206c37886f70df2200c411808d13d227bc4f389f1015635746708d2918da34c44da9149029a112c5bc8b7516b22df45bd85f50bee373c27284e301ee2dc41bc82b107022c2c3a483d1041e2c9a1e8cfff145629d4875859d09fd083e1cd8647009e12520a6c0670cee0af43e586ad149e208c4f889b52292279c69889ef18da27a467082e716f22dd453a8a2b17022d045be8b7b0bea17dc272855e819f153415e87cb0d5a019c52782e70cee208c4f489e713e2359469889b522920f441b3844b091615dc5bc8b7514ea28ac5be8b270bea17dc27284d701ee05342c280cf0b3a303c08588d31b923ab410790488b3b208c4f38d310bee03dc4f48ce121d617d42728dcf145629d44f889b513de34a46b282e7034603fc8678aef147e2c2c8238c431e7e22fc105907e8b0b0e048288ff8819f208c4f38d31015642ac0468d8d0942033a2bbc2bd0f962d621e8c0670cee0af43e586ad149e208c4f889b52292279c6988c2f13de31b44f48ce10fae1d44173885d0c9e15dc2c2803916f22dd45158b8116822df42fb8e7d020e042427284e311a631c41e88d3f16f620447ff8c1b030608421e8cc0f168228ac6708bfb164e467487583d10b0223848678a488b0b019c33b86ad057a1f2c527882313ce34c42fa8b748aef29c45b38b5f167e17d42fb84e5128d15360338b728917112c3eb86ad10220cac24590e70c8a096c4e4453d90f232b2245d0811e850af615e86ad00ce122c28c8a4e89171ab42458bb5057a1464786448b857a315c15e851904820af433b82e709164adc41189e71a6217dc07b853d13e226d48a485f5209a27a46708d1313de31b42a68bcf17c22f645a88cb30abf3ffc108866f1d2617622a6c2bd01ee14f428c83d28a7b146495b887d087a1acc3588af3148221421e9cd3110922d9c27183d28a3321f40e9448b80ce2e7c5d28ba717464adc240c7ad1742208c3bb896513d227bc6ae8f2718da22cc3f78c3f1bfa0b141338934857b2dfc15e876488d721245b142bd991e019c08f82bc88a7440c5bd40d7904627c44da89e71a6239f40848107181e239c49c80d71b1a140425b421189c604240838f5711a61e0c1088e5687a72d9c59f8cb31d810af65c182bd17010f3e8ef86ce857b2a5c5bf86ad16ea19dc15e882313e226d48a489e71a6227bc63689e919c2111c68985f50bee0d2607b8b7d187e1394271823f18e23d6c5a042bd80ce19dc41189f1136a45244f38d3113de31b422386ad14662e6c5d187ad187e3b4427282eb047e17dc07b8c711eb62d12150c9650426208c4f48d5d0eee42d43be877f11660f2c4f38d3113a2338482685f50bee167c1f090eb11aa37ac082892b130241cc15087b105790bf642a82fd10a10c6607b8e72857b1d4c2458700855326745cf4283838221d20ffc38d231907c61598772834304dc55141958902052423e40679c96019a0bcc44910e90536225825b066a0dfa058c3a5009a0c62035caab217e2a9a033c2830162019c0a684c500d606840bc80170b823fec0ca41a180d6019c0a684c501621acc0bc819581ca019c60e92911d363b4c0f4846b183505e60358067029a131425d80b10b824a4435e89c880d701ac0bc801700ce053426484a10162157c2e0865b0cae3fec15e8ed3079e02cc92f911b0fae146428f819481b301348a9406b816205e400b814d00ce157c60e8ed300d62e0c26484a117f649ac1a489e90eea359442c80a907e606545938519068a031488d406b8abe02c460e8b8302f2439c35886b30022112c19b855f0d5a02c40a6806709923b4c60e87cb05ce19dc00b84bb0942)))) (q (q (ReplayFast.packedGroup 6 0x2e045be8b7b107a2dc4619848d16150f6e124827283f305340f1cc1d0a9905e60a680d7019e11ac1ed8e5503f211240f1817888d7053406b80cf09ea0f6c2358fd5089215da1edc7d507b515de8da88751faa07e40f1c1750e62078c045876318cd13d61b38445066646d48db85110a8205d432e446b829a15dc3ea87ab01ae0f2c3a8885d0c9e208c24589ef13ce31b4698846b0892161404c446b819e035c1e5875110ba193c27a846b0b0b146c8768011002a004c1f3815512ba1cac127884c89eb02640fc81750e623d540458f5d09ea1f1a2bbc0cf02f2053406b851307b60222235c1f902ea1cc42b0808a87b7151c6499282848728d40fa8262843b2d1c1c38b2c83df2d4c1c38b38829b033c0a6851303de315c12041ef819e0534289925d00ce035c067814d1b4a4adc43e87e30486144c527882313de31b410e857113ce30bc1ed81ef10e210746d28b5115ae292c43e886d0f560bac8ce83871ac62cda0f7c82313de31b49ca89e919c21f8c3d68c3f08d612046898369120e2d3433981ee8903208c4f78c6d168a1f0c240451390fa27d210ecfd521da0264662851b0026004400a939506d227920a6cb83029a035c067821d0a072e048c08c7921990f4e5e8851b089a46021a4d1810fb9087654b8b7500ce035c0a684450fc6033c50691450a261f742b887ab16fa208c4f789e71e4e31b469890df05d60f845b98a7514562dfc2818c371da20d242fb821d0dfa0f4c2bb91771615087641189ef043a2dec3bb86728a27101c6358d3b02de05dc2ce83dd03fa125616982ba87a71cf42c2414d97062dfc0a683d3176e3bcc78643d38eca05341e98ef316a50f4e0a683d317f643445c043d3829a16cc28983e1104e279c6988495104e279c69883e702aa27a46708d1313de31b46ae87c317022adc8688e33181e2c9c1e98b7a8b673bcc5f1451380ce2e9c7798f80829b05345bf43e789ca2ab20a6c067029a3c345b9848b08d63dd41b48849167d0da641189ef1e4e1eb486f89e71a6231b465982eb187e30dc4f48ce11a2605541278c71181e17dc48985770eee25942e883e6829b2dd40a68407065a019c2d986fd17fe20ac28989ef13ce3c9c6368d3106d22dca2d9c06716e6208c1f089e913de33846368d1316fa2d045bd87ad187e093c0f7414d97f6209c4f489ef13ce33847938c6d1a62053437e854d1a260da624a83e116fa2adc5a08c370f5a0bac61f8cb3049e31c41b4458590ea162c2b0865d182a22d40b78d1e829b019c5fd882713de31b43f180cf0c9e2dcc5be814d16821eb46c0455f889a4994829928c8a1f44143f844b38656045c38f4495807200d42fc8a8086231dec18887ee891700e401a8f6715010f0e00880150f290a9e59491c709622cca150c4b11b1908465d48ba51db60d5c5d040d780ce047c067855f1706033c1e880d7183a2e04067809505420f4406b8c1d0fae147c24a8fb1083a0c1417d854d0b8e0a9c24582110d2e36642a084b30b8e033c014882313ce30bc5be8b4118662c2c9488bfb06da03dc30383c30c2512ce0338605221e193408a8606854f033c3eb8fb1060210742e380290cae147c60e8091012a193c37c93051c761dd40c186bd17f620944f48d6519822df41538bfb104a27a46b28cc113ce30bc4f78f271aba0b9c53a8ab716822dec593836d18661c048b683c1096631040818cc6854f2b2c15343c38c56143c14c92910785125606783d101ae307424a448d9b822b3415e8d170a4508463eb887506020842245c26901190a9e5438bcb0b4a2cc206bc0d7019e423443e8b7f0542035c067908d10fa1d9206bc2a101ae4972150c447019e035c1738091012a161415083d1091612342d98367141a0ccc3d58a1106060a9c4bb837f18ce102c20483811c6a02340f683e1104e27a44f789f11e4e31b46aa8b750b8e046c034802117020f2439590df04ca094448e8b7b0ba22c9a2d9c48d0916033c2c283d105422fec41389ef18da17cc2e385610b6601a4046929d00ea1e9c78845b3888e3ec43d580cf0f96171c2b080910e52135c71c85b28be7033c150849581ae2dd2246c0cf05422df2245c067019e0a845b943d38efa1dfc8f041558d0a29da06bc0cf092a00a406b92b70cae2a5a06bc495019e0f4406b8b8116d630740aa40d780ce17c42458495149e033c41189e71a6241344f48ce11a2630bc4f78c6d12f627c401482e70122193c1e987510fae307428f8b7d16b22de455b8b7b168220f47ff8cb316e21ab419f8875083a30cc58580d70d0a22bc4c2848d06da0e043228f4e891b1a142f981070e5e123460940d793ce34c482689e919c2344c06b866f041d1ab65a08ab719c2344c5938bfb0ba2303c20f8e0887a7033c1e9855f16fd0f4e2f88067149e208c4f38d31209a27a46708d1313de31b479382e7019e11ac7ba8cb30f5a30dc7688c3f21be0bac0f7857716f617dc6d283d28abf10f48d54495819e0f4424582e70c9e1f2c223858505422df45bc8ab714ea28ac5c18b8116fe053441187ad186e1bf44f789e71e4e31b46988cb31da20bac1a483698aee17da150c4472355053641189e913de279c6ae8ce118da34c4689904d054232cc1f0821d15ae2f645bf8b370abe369487585f70bea05345a8421d9046279c698904d13d233846898c2f13de31b479387ad186e) (q (ReplayFast.packedGroup 6 0xcb469d847b0532367c0a38fa0878341548b690eb1882143a18fc06717ce2a7c5ab8bed17aa236c5d5870f22fa1ddc41184fb1e0e0da44b2835713d227bc2cd8d5d1e4e19cc93387ef09560b141898ed909cd0a9e0338211054e48ac15392e300ce1f6433b884114962b5c5a88be122fa2c6c1738bb50d5e1aac0ae8317063e1044411885913d227bc3ba8d5d1e4e3c0c1a4c70109420bd218fc067166e0e1c4128d2f13de08fc93d8f27086247b4185877505ae3c0c1ef87a8854f19dc0338be716ae2fb45ef8bd5054e1c3c5718a5717760b9e4118f0713de279c27284e318da34c48ec872a857b019c10881f903f6225449486c5057a22540e9927c857b019c3278a57153e2b8c5f68bdf17564a2459e92430eee208c4b285a513d2167c67091dd194d07ee44a81fa85734cdc15c838d070e49f44208afd26da2cda15cc067104a27a44f389f11aba336469889b524fa21048f68bcf17b22ed43ba87bb02aa210415c8c5d14c50ae68d187c1179e2a4c095863704c240ac33842a78d5e1aac7f582e704fe4a241c69095160509fe3bb806715c62a7c52b8825214e394c4f789f109423c9c4da82f514c62e6431085a3095e2c0c36983570fe6073c0e687b1058a22aa12fc06716ae208c4f48d5d1166128453191e504be4a241c680eb1605097e5dd89e71a6227a46ae8bd513e226d461789ef1e4e2d5c12f8b3d01d639d4581425f9166402c280877716ae174c3bf910304be0d5c3f785a3187233fa12fc50116ae2b8c52b899904be2e6431b929e84bf168c8718c410fe508f60339272842343d45f841f9a46e019c5c2411da4fa2fb206bcbab04be2f7a067c3f318e5019e06b80670d3a033c55a80d7019e019c34e811d10e207e4347808883f3019c842827f24d1078e00a8a6e833f1f5c28f418d95da24945924179888a21c20aec0150022004c4f2414596160e5457740d7819e051406b80670d3a057428e919307850576033908502ba3bcc3ee415d80ce1a7443890850b1632148fc414580ce1a7443881bd24d2320c691411d80ce1a74842830910e1035e06b80670d3a0f4428e40d7819e019c34e844710e1033e43d8066814f0e1c7c189e913ce35746708d651a6239fc8758fff07ce055445540698fa624da033c067023e029c0348c1d1705029e034925b00d2033c2898b8280d3047405385c7019e27b406780a7023a051403485c724c2035c0ae8da71fca14e42a193ae82bb033c053819f023901a60a292b7023a029c06780691c021b647d84069828a047405380cf0126171c0bc80690ac238e2034c0a7019e171c08e814502f2181c034815d022a488a0bcc5c70b1e161c11e8fb0828b047405385c71832033c0a28da5152e033c0a2811d014e171c0bc8a0c828b047405380cf18f2024c06b81451c02423470c8fb0828b047404980a70b8e033c0a2815d09de0c7c71c415d80ce193432a4145823a029c0a2862b1f9905160678513023a029c63c80670b8e15fc41189e7185e05740c6841d03c6181c30780f7028a04fc89582a7080e0cb41af41e3819e067e2e385870cb1063608e80a7019e171c7d881798b1619620aecba517462e9c3d68210823b033c06b80a70b8e05346f280cf014e171c06b814d023a463c684411d823a029c7d887ab183a135c0ae4169823247220aecf0716f9047605380cf01ae171c0a6811d0b8e36d20a6c01107c5047605380d7019e0d247d840a780ce05e40538a4e81971ee46c040a7829a032c05386f10f22272a053c14d02f2032c60e806716e62dd441189ef13d233846ae89f30916033c06b80a70faa307443a86d91a262de455b850316fa2dec59385d121d604742a3857113961dd48fc8673078205746078105240d047640c89ec814f1f5460e88750db209a488980a710323062053c5470faa024c3b990e7014e13448fc40cb8196053460e8b7481970534067817901ae032c0f1811d0f22214443480671b4a1bc469f80291d7a1e44228871d098e439c25e913b1282190c15c808902d2066440e8417038e0ddc11290ac823b032c06780d71b4a43340a680cf0c46032c41181f913de31b44bd817903c600a4227811d04d213e40c690a90f563694311806719da1cac11f837f022e191c9808acd1b82148c5b8418d86ce035c067806715aa0044042801312422bcc1bf8991003a20f432c82bd14cd0476033814d019e035c065882313de31b40bc81e30f5627a467081f90916344c22782eb13e235544f38d310052217432783d31796146c0c6872b033e1ca4659823f09ae047413489f9215207b41bf837701ee045c1c085f70c8e2bdc34a8a5f1356010c70888a4889f033c6d28b7c882f439c04541f980ce033c0658da516e5078e06780d70052188c033887504d2157c932844d09f2026441189ef12f6078c235851b002233144c889a5057a20f491441e38cb220643b98a5d1be5032e0a680cf02f200a406592b70de234fc75e8bfb0412209c4f48d6512820fcc20b40cb829a30740a680cf0c4607e40bc81e309161eac5a0882313d2338468989e71a6227bc6368f2713e62de40aa8b59156e2e045be8b7b07ce3a44175872b049e31c47ff80ca83f305e40a680d7019e13fc13481f9005213e4227846b8de21f9a227c14d183a2d04033814d019e188c41189ef12f605e40148c1d01ae113c934841d16f2) (ReplayFast.packedGroup 6 0x3ac1e182bd1462126c24c813f06aa207a09fc04d076e00f40ab80dd01d60f0c15e8a31048e07542758015062e10440ca887d204a34ec24d849705220c1c17f877324f500a602683b7007a055c06e80eb07860af451884111b46185c08a8077045a11748f1913510360c749298a3504c60c1c17f830500521d0c1728875009a098c18382ff012a38ec8fb8ebb018a28d439e8745023a0f441eb8d8d1d89045625c85290a4a1d0c2d38111a3ee216201ec13f0222459c08a811b02320f0c15e803d09da172471c813f054e1d141de811122ce0f0c08a82bd007a13b46b184110232046c02683df15aa1afc18b889527510f7e04a858304c6149422e84b900ed0f0e1db80e70277076c7974111854e04fc1db804d0222044c1e183df01ce04ec20882bd07ba4bd4116828700ee11ec25c8fe109d627aa1efc55302210f0e1db83c282230edc08883c381d639dc6d64111827e0edc02681111dee04a409d83c2877b019c0034111854e04fc1db804d012604440ea8f2f01ce0ef4284850b09f2125c0e08349231215bc6b18d3b183649ea1e8cb9b17522e8c5d38481173d0ef60e08349057a4bd425c852506af15ac52242bd84460cbc20891e2854f04fc1db804d054e024c08c811703aa32ec44b82bd00362a0a15ec13f076e0a9c0ea8f2f01ce046408b804d0126454c17c822d06b601dc2b58858854f04fc1db804d077a0d5c1538ad509de13ac1e182bc854f04fc1ab83b7009a0c5c51a829904460964153811509da182c30689b6877b04fc1db804d01d60374073813b07a24bd41de852909d613b456a8129062e281a1e8c01b04462e1c6c98013057a13bc52f43bda5ea12e42068077063a0ef21a4c40d1d6e01da0a1c5a70a4d04fe1a483b7027e18ac0a1841110fa0f42107c679041d0f4e331829d8cf20a721e8c47f087e10ec094833106bd0d261db813f069210441b24349876e04fc1e983490aa60f421e9c81b1b3d0d2611183d3007a18ac09f83b7009a10446cf8553103a04a40e08e61050e0d242b143d3827e0edc1e143d18c564624116813f0286103497243c38662367a1dec369053211ec1ba826286d3025404883170532021c23d4357876e0134797852b0a52076c2b48351881a44e403b4349876e01341a4811509de13b408c803d1b2a2b521a4c3b7009a0d2414c8a3503ea0d4415387f70226096456a84eb05790a9e131809501220a9a1a8c3310656098c04881288693135c1db8321062e0d44238847906ca461c79983bd1e5e08241a4863d103a0cc4195832d152a010424b84eb0cb21f7c7f98fd9023a3dec0a9824192ca09021a8c3b7009a0d24198832b065e0be409483510382075423f4349876e367a15ec03d02520ae61118257052d0a9e27c8019025101961c98064853b27a44f389f119c234c44da85d7003e1b3c2508d4084ff21442b586ee80174dbc076807300163a6c418835e84db03b41da86391cda056a12fc32d06be3aac07682e100ed08464338869038d07ee3ea84f283f317940c990cb1836486a0c3cc3b1fb9025e04b818682cb1dd492a409780ce059405785c10cb207e40fd809704222f3c5ec882313d227bc6ae8f2704da1a0c5da825f05ea12842b28eb524a9097e0fd85c10cb213645318621029e104412f885884db2f640fc81fb00ce49f48f6877504da0d240fd82b884db07e40fd806723da097e3ba823da5c63c0a108c841012f07e40fd8067153e2b8c5f68bdf17aa1ddc411896513d227bc4f88d5d1e4e355493384a114c6479406282110a6a08f427d82f50c6e2eec5818685071a040404b81350d960d5c3f987b304da22f211ec06717da2f545cc85a3063e0d5a108c06717be208c4f48d5d24ce12844f889b517da07e40fd8bd50a0208445cc82f504bd0846033882313e226d44f78f2717da25943bb81fb17aa2b8c52b85d30c9e3acc2d182bd0da61fcc3d98189058a097c620838b04fd02be11e80af030f019c10840af854e07e46db8187054e07e403380af02cb4cdc5ab40af815e059493e88411e722c6c971917d17c105960578067153e2fb45ea8bab104627bc6368165000e2f9c8be872b06d22c8411f8bbb19b61abc35583171fd50596033831e815f02bc33b8067104627a44f789e719c23c9c66c927d1082468c5d28a4b15262f3c59b92e30b26109c87591ed0eea1fb43f78165220902be0338a9f17da2f545d592b113d227bc4e88c6d063e1f645f3917d0e560da4590823f1776171c35786ab1fd60c5c033927b086247b418587751a3e0a740b780af0ea50f060aa8bba863f1c3c5f342e7834a068c1b64187854e0b9c0c342bd8b463a9c3f686d303120af2173c677266e4b8c033913d063e208c4f78f2721be21041308a4b17c24464173861d17690c7e2d1882313de3c9c3f6927d0eea47b20c3c2a70cee019c5ea806717ce2fb45ab882313de279c4f88f2718da34c44da87c300ce2d5c5f68be70e1e45f45718a57030e0c7c5cc861d22310c7e75985a321ee437436982c9031231020c3c06716ae4abc5dd91190c6e061a15ec7790ef619d2153c06724e607e403382bd0422019c8b882a700ce001c33b831f25c621045d28a4b15262b5c5e78b51023a2f84411840122fa0b9c4f489ef13ce2c6c5da8d5d19c23c9c6368cd90d5e1aac065872b0b26057411f841d084e0c5c1e08b370756))) (q (q (ReplayFast.packedGroup 6 0xb400e8ad5010a145c876809909c21cb44cf8c6d1f5a0be6347815c81fb004c00a8011008a146c31889ff0c7618fc44d8ad5010a082c28e80fc84173fac022851b0c620be207ec03f002a004c008803b010a34446278f3507720472022c045007e1b1409f802d10ee30a43ee8dfb0111011601f8feb0d8a04fc00a80130022210c420884512c205744c389ad023d00fe19184cd105a00fc87686250a36004c00880150c5248a4316907d0a3e27fc08f8ac90cc601144d0873b134a12c467385d70eea265c681885301120fcc20889252175011619186250a36004c00a80110a3e27fc08f8ac90cc600fc87680990c5a41f43149229005a00744ae894d006201141c48249011228c485d80d322ba3394479898d1326082c64e8c2f1a5225ec1b58273216603f2266c4cd23620222266c089064620cc01f86250c5a18a40088013002a147c016804107720ebc49e84cd023e1bc48a086fb0d7d14761d1851788760df201fcad5010a0c8c3128013002a004428f8517007e0df440e814d011210ec08f86be8a2f0e8c04443238112005400880131ab6171c564851f13fe010456a861706461a8c28d86630cee00b400e88832096359c7ac883520fa42ec1c083b922ba33944b88ce1043226c449087391d4e48a2191c0150022004c6ad85c70a390be608f9198805b022401682f906463f5217cc02d0a8a32c485d8067159215348768013002a0044020803b05f248a428b8c9520ce146c4ff907d0cc619e462a42f98a8a15348768099010a0054009801100760be44b888990e0e41f41dd88368a8b021400a8013002200ec17c89710a9a43b401680990492019c564873f245215147ea84e10e5e34cc4e68101121641f401583d50a351516191802d810a0054009801100760be40168531946242ea17cc7411a0100b619f8feb0026005417c811f159214c40168fd50d1a15144908733154a1bc426645459faa48a40098015002227fc2a6833f00761bf462683d50a36198c6288098805b14c49148013002a004417c89ff023e25c419f803b15aa15144d2802d20fa0eec31692588a8b004c00a801100821ccc2668d1d0a8914c67f582f9023e2b240098015002227fc2a690ed008200ec28b90670a361afc83e86630a623f543148c7e85f325c42a690ed1132005400980110a3e40447ea907d05f248a4383809885f318d417c454d95aa00540098085002202241d18d3906fa261c21d845e8a3f187c28f45458d7e450228bc63b0a2d14de5128ac88a3f16fc6ad451d8a062b2228bc73f22a9144e8fa82e31425143e2d78a9c8a1b4a1c0ae450984622482281c8431fd513fe317909c89eb224c4f044f38b8e26da275c7c50131139627085451af5137e319909a89b7282c502829089a30cac71f40d181a21762257c0c501d617645d544a59dea17a224dcbc922364d5c531448d913618ec4d744038756100a245c0bb0bf91206563806715c511ae341867908d32d5c0338b4888bb210c5ab42ef86920bba22cc8fb026d113e12c8968860b3c1418283ea882f2dac6bd8b6687c721044218bc287bf0ce440543dd9fea40345b743d7a62e01da1e8c61f0b7e448c64b43c38b7e179a1abc6390b8a349a1a8c7811ba10d264ba8d3100550c1619d8e8a81fb03f407c83050a0a136c26f8c10860b1fa4395412f9372270c61788b91a060dbc138812f068d0be644c8d5285cb199c57242bd8e061fbc4ec82c504ce245213bcc8b10b2104444f4243981a2ef2120c0f515b106560e1813e82a747ac8f441438bb62eaa08ec299052e0c7411d403d80ee347c7c44029848600a431586370c7a190401e83b7009a104417281430e7a145c286811d06a201dc06e814b045a117415e83491fe232aa08ec411076e04746cf8f33066228c47508354823b10441db80dd02960af45188153062e11ec1828309060210c421e82910412047437b8e3a82a7037415e8a3102960ef420883b7032a098c13b82f90d72054c46e835d052205fc40d881d038e119c802415385f2024c3ef807504120a1c23d8433023a306c29f8f70823b04740a98241250909de06e82bd1462052c03a8411076e00540bd853706aa4dac143827708f50d5640d881d093d09de20883b7050e0d54242887d08b2184476f419587ba09ec6794143848600a431b83b7009a065418e831700ee050c06e82bd14620d5c25c8e870a4e126413b881e85f321f421f847e84ef0cac1aa82f88287104401e83b7009a367c7dc8f33066207540a18a30832b090c01e83b7009a0a640ca85531b3e3ee408a881b065a075413b830705fe3e2a0cac243146a08b403b8223076e013414c8411005203740a5913b06d206540a142e588220edc153c3211cc9050e25c801509d6050a13bc0290c5618f401e8d7d022a02541838305027e21d20cac277032a098a121c03d076e039c0ed8fb8832b10e47304115876e01341218298805300f412381d5009a0edc0ab80dd01d60f0c6d18411057a28c40148195022a01dc116831d146a41a43a283df077a358c35f419589da13ac09fc6bb00ce1b02014c04d076e00f40ab80dd01d60f0c15e8a31048e07546d1802909d60054101813f00ce129471a8007045a0be209fc03d009a0edc0ab80dd01d60f0c15e8a31048e07542758015082204fc21e84690862337493d413f807a01341db815701ba) (ReplayFast.packedGroup 6 0x224003c01d1fd6001c4b8802d1caa00540098011146242ec1c8882913de279c6368c2f007643b4754886118c100ee0088013002a00747f5884312c2010401d8987080203f49da4041803a287201dc01d08bd00c61c59026803b00b472a8031105200744f44031800e25c40168e5515aa00540098085002200c4044401d9aca357400a8013002200744d2802d1caa001c4b8803b21760e4410c8ebf06861dd41f9885310fa022201dc0150026004401d401d802a004c008801d007728c4044401d80260054008803b13fe019c5648007005a395400e851b0cc6351c250884702ba1e44378803f0e46152c03a8234807f1e4437890ee803b00fc2888013002a00440168e55000e25c441189ef18da21ec77585150a1a007201fc013002a004403385368077022400a8011002611d40038971005a395456a887d18ae307400e815d0f5a45f44fd843b1c9d00c61c0838b0a2e27ea003c089002200540098a31005a395400a8013002242ec0038387007e27ea003c0411fd600540098011108a261c20080150022004c0208feb0296001c422898712c200c401d815d005a39540208feb104e279c66c803f21da30bc0578c6510ca3f5433b85c709aa3d72057c03f005a107407e91b7015e05bc51440fd8f2e216201dc041155100c60208feb002a004c0088030800f42ec0168e55104e00fc8768011002600544f48d6500762b54042907d000e0edc1f98343068a0824062829108de054201fc0411fd600540098011242e0912003c013002a004401f907d076e42ec0a58961005a01047f5803b010a001c422898707d203f415d8941077a0472003c01100260054080851b005a39540208feb104e279c66c841d000e1a24432803198ae35a2003c041083a0044009801502962584080851b005a39547f5882713ce336400388650cee1a0c2798fd4800f01047f5802d1caa209c4f38c2f06d641f41db8011002600540a589611a6227a46b2895d007600c4042885f029a001c2fa87270131053602084eb1fd5001e1b69009015a0d1c1048007052d03f618e82d3052100fe83e83b70022004c00a814b12c200b472a80411fd6209c4f48d65007e29fc0a6816f145203f201fc02d00823fac00a8013002221040ae84751bf627fc23383bd007d053683e83b70022004c00a814b12c200b41228a7f015f0fb440e8c57029a02bc7468858829b207432d414b8a0601060168e55104602644f48d6515aa021413e90ed020200b472a8013002a0044020803b029a48a4107820b032e00a41db81db03c642ec062814b01e60e1c1a383450bc608241f985290a4a0a443a191f708f2214a0cbc81d13ce34c44f48ce115aa021413e90ed00ce2b24080851b002a004c008907d03ca47bc03981971dea3c3c4ff915d2175083e0a6922913ce34c44f48ce115aa021413e90ed00ce2b24080851b002600540088041041e41f48f78fd5195227fc8ae8530841f2b54042827d21da019c56481010a3600b472a80150026004401d8029048e0edc0a890bb0c6e03141c3875513fd082e0a6922913ce34c44f78c6d13d2359456a808504fa43b40338ac90202146c0168e55002a004c008895d007625340e4820f20fa00a41db90bb070e078c062814b068e356c1048fd5027e0a4400f8f61195e119423c84e318e213f443941e3802a004c008814d245200a485d81db13de31b456a808504fa43b4080851b005a39544ae894d0062082c4d28a8503c61fec4ff87431faa029c065801c841f27c44da89e71a6243b40338ac90a36004c00a801100822b548f78fd51c7232a433b8e0313fd082e4f38d3113d2338456a808504fa43b40338ac90202146c00980150022010439e81e320fa07948f780731faa4aec85d8ca922ba27fa0f1cad5010a09f487680671592040428d802d1caa0054009801112ba25340188029022a076c54287fb064227fc7ea801d0cc6083a0a6c9e71a6227a46b28ce100ce2b24080851b005a395400980150022010401d8ad500563f54105907d1a1e0edc4ff86630bb2175c06284a10962054449081db052a053433b8eb303c60c8439b803e852b00b472a8819103a0a5485d91ad05f20d0c1048d1f0e450be61f9887d1a3e214a14ac81d04624cd2105c9e71a62019c56481010a3600ac7ea84fb13d23384016801500260044095820b13fe1934331915d1ab617642eb90bb103a031425885092669082e09589e71a62019c56481010a3600ac7ea801500260044518887d08ea330c42a883b18b618247234101820200540098011108221140ae8987112a10044628856825f16d43a1852a82033fac0338ac9108e0be207ec84102b9011619087431f2500fe00a8013002200ec0428299052a0e041d583b7041242ec756907c805b0224022851b01fa040468d803f1faa026401687390e76447464c922912e233bc876402d807e026496490bb0026004400a802d003a00ec56a89a5041612344b8870d043243b41ea8383049241f4097910305f1082e00a80130022269404c92c91a3600fc7ea90bb005a00ec56a808524521d2c2708da3077209f483e920b21da1cb44ff899b0962456a080c03f1faa3fac07e801300220054016801d230633ac1c083b907460eec4b890ed20fa040404c824908561caa07ec20b01fa20cc01f8fd50026005400880450a3618ec914863f20fa)) (q (ReplayFast.packedGroup 6 0x602072c33501e5022e072808a82d705ac045417182e2022a090c1210115036e06d808a81bf037c04540dd81ba022a0bbc177011502d605a808a8303171404540f3866e022a05ec0bd011502ae055808a80330064079417b803205ea0bfc0190301005e00b817e8cd3005c0bd4657802e0602093c017024d19561a98e1a881f0eac20746478cd215546a34645812a024409f819e8c7f13242f7463b809a302231acbc9178a2f045de90fb171518b606280f702ad18960ee833083172af4226818a8c4709145ac461191021844224844703151846440887110de1f5c09a460b8f6a3aa21b0c48506c211fa304c9bb1472022a0b6c16d01150cee19c833a8c0f078431e86e6884b10944cc88648a07206c1bd820100dd0d8617d8faa86af2e541ab8bef17c61b142f8882313ce34c40158bc500ce46fc6e74357836a2e02198c6e90dde1a9c2dc41b5911e37ec1f8412987e628a2078c0eb076a18e4029826d1dae140c0da835719ea04a45398331099645ac078836086af140c1da86391dae06d41ab90b70251181607592b28c0337e410340098012492a2fec37902b2055c0db80e903cd103e207847a8bf303ac8d2446b969611ac5a3426f97122ec45d78bb504de2eda2f9c19b05be0d6c20d43f187e2019c93d87a32475178e224801c87e30fc418d808906522dfa1f8c08906360ca44238b7682f30ccc222817910de16448a287dd0173393c181810f07e2102c05c817a8b9f1ef416445cb8d6a342a288cb731bbe2bba159c50d056614422e4c7d50fae007216dcb3905b62cca27ec4fd175516ce37a91428b5b212c5ae45a58f161daa2cec84317bd162e59f884b16910d361a6927a80db464c03680690299030e061808a8b0b38744458ea51026222c7528e1d0f160d36033831a80db01b409a9180831b2cfc0c68b5c864b21bc0e2886c86373d1c7658b6885b72ca46f88b2a8227078444e8484816702cc589811310962c22089cff9160e0ccc2178fb301662c4c16d8113056e387a089cb0701660e0408942db856a387a089cb1304ba25dc2c540b386362c141c98ae71ff22c1c1c08067146e2c2421780b3002e044c633832506f902ce18d8067160e3fe45828a37161210bc059834d200205bc67c82db0b490d3618d80671ff228dc2ce40b386362c141c98ae71ff22c1c1c085850166019c51b8b090802283c0b78177069a16960338b2110822c6a1a6cc1b05b73cdc05d89948183208c6b68d1481671614059811b210e3dbc5848a370fc20c1c90840b381660ccc5848a370b0a21f46d2886f0b2204fc0ea82da81672c5458885851a9e26cc0608a371612100405940c190fa36943fb853110dd02ce5898679163a283c16881c9204a1b4468a80c10166198c5868a6b161d0c6e58283931ff22c1c1c0889506350c9617f825c85a30ccc23d832505a20fa2192c33319f60c9218dcae703c20c6c2c282db890611fc2c282db069a16944378b208b4b21142cec4011611161621d842f272e2c8218dcae703c20c6c2c2801d0b5a1bac34d86a71626162e4218b208b0b078421c8dbd05750c6e18d91648aff078431e86ee883310644a0457787624da2077c6d101de1b3a2b7c411112a215a2b4cab9157a3a7c00e456396c221145e445618e76396a2afc50d1e8115361978331011515168fa84191a3e284a28fc0e707360d7a09ac6a70a3d031e1c78137026a0734063453790de4514298c591027d148e23f848505f60c9228fc6a900390cee19d808a86971c4c2f642a394b2162c3b5418f8f9a1f3c00e40659bb227a46b280d30f063634069839305461bfc032834b031e465228ec32d07dd146e40c85178ed6162c3b84511903217242e3876b0ee6159c2a5450d8b96172404545098882480a281c639076a03ac0ab43bb877633aa27ec66317910af68b6878305790f961f283ea88af0fbc1f481bd08ad13ce4208be689d7210c5c244d59aba33848fd44cd98be467a246c449088e007223ac6b7003911be4238b7e88cb21045e140e381c6022a22fc5e70bd2131486583ff07d511561348561011510fe31688330c3e115419588c900de1c64300870a88670adc4044007887e10f4003442b8b8a170c0458819067b132419e440d836a06721ebc4bb0a450f5617082368773207482d43af88660fa21b6c43300390a1e14384848647173c2e6808a83b3399c71e87a8811b22540ec8ccb08fd022e045808c811f0eac7f4840d07ad0236047808d00390be62f785ed0b7e192a169c3bb0c5a20fa15dc89518b611fa14acdf710e904be31e804d025d09f67a98c6f00610916422884b046b2e140338b76841f013481c811b1cf206e456040118d6e1ad4008420b806a00dc102c36f14d907961db8d3c83c71cf46e14197a0da2204558818b803a1a9c55a415d908a2cfa0a6c44d0039052e36c886f0b2221c208ec1e9033904061d78cea81fb15b42f340af80ea081204cc86510861ed45e2408987c6458c5e440418bce17a42b687da8017382c4478877170a0104447888d10ee2e1444580891b0a1dd419680af0132002c31a8c1b11e902666c2888f10ee2e1404c911a815f36144478877170a26fc04cc0ed183648da044c11f0083210c5bb403b96a237c45a6402d971e1ddc5c9401d8022026200ac3470686062c16791c4802734143818e21068e062c1678bf48023) (ReplayFast.packedGroup 6 0x8244f889b513de3c9c37e8ae3153e1f2c3f682ed01f20624333866f0da62f245d5867714c6025c59e814f043218841898bbb125a1a142be4097882209a4514809681f3208c4f78f270fda1f2c176805d13d23574381820913e226d46708ae3153e1b5436781cf039614d4581808312660c4c3cf8b3d082203261d684af06c9012e5f88bf3104627a46ae870304121c044f889b513ce30bc4f78f27170a2f545718a57153e012c03085510ab612a42aa90550a021b543e58535034e0bb42c088d7010624cc189879f041a0e541338b3d1152494c5ab80f906dd012e5f98bf1104627a46ae87010e06279c69889ef1e4e33844f98bd515c6295c54f80c90432084c10d87451bd6232c62185a30b3625b4460804b03b22eac255859f11aa176433186c70d9a04142738be7123631b43398ed10e5e314c484825102c2107c08181b0820b17d42fb81051cba13a20ecc5a31732295c57188cb12ce128441189e71a62174c25a8489042e03140ec8b030c6e298c5e485e7003e3bd20ecc82313e235544f7839303b1085e8f28bc9003e2eec77a861d0bd5076652b8a9f027207343ed40c997e22fcc41189e91aba1c0c104870113de31b45c28bd5167a1044064826903b2121c244854d06ba0eac7e141d9841210441348b570ba6208c4f38c2f13de3c9c5718a57153e07641c083ab075a2c845818217077e232c07c896706de12d413382c58b461f2a0ecc209082209a45ab85d315c6295c54f8365018a03ac0ec8b031196259c25a85a30e8a0efc07c8d5684d30cac92841d98822082416282170fde2c841d5831f06ca03b451440c9967a2e142088bf117e6208c4f48d5d0e06082438086fd01ae032410b8b21075600a446e836506ba0ee45b7854d22fe01cc94881d9201e152497d40c9904627a46ae8701175612ac6ee86fd01ae2cf4250870315c6295c46588c108222eac0648209104627c46aa89ef1e4e27a46708bd515c6295c2ec84fd04d2116c5908745009600a47f886cd16061c7c5ab445b88222eac4f48ce10192176442c82090dfa2b8c54f8265077e116c5819135151a306c1a6445b89fa08244f88d5513ce30bc0958395017e116c5dd85c70cbe159c9298b5701f2231a22dc0fb1cf61b2409942699bde3e141a6801b0dee09a42e685490aba116a064c20915c62a7c062836507560eb459080c916051f6e882867317cd1f6621893310a824eca3e7cce121d5008e45681a700451f36869813f0cb11f2e41187c799a61fca3e2c0ed1a3d1eee274902d09691ece2e08088868b17541a247b18a821e5c65b42df85be066c03b4739864605dc32f90990eb517e62d784c70a590a8e39c85f9023e0fc43788ebd0f2228f438e82a30ee117e63bf800b0bf11e9e37887390f22370a3d1c33b103d1e562e185e90bce03a460d82388f1b1284863477f836a2e123bec68f17091dee16a876e8ef3360c08f45f9908a19021f4c3e90886110400e43b5a50e2f9a07fc0ff01f63042136c3b50c7209b42fc4763863e2fc23b0c0e90bdd1d6e3ad85b70cb6197c2c4801c8eb705d4623435786ae2f423abc81d0bcd1d4e208836106b91d3662283ec8e8b1fb43f982c505da310211ac6790d0608d239dc4e116e11b0e37a86c28d2f130c391434b865a1a546c28d1f0f4a03b4605834b103d04b633c8f61025a1b422cbc67b0cca165c367444790da21bc22384748bc704d42f146118a421a5a299c7b90a650c96437886d088e04d218dd007064a24dc00e41978c221904033831b1096065c5bb46118c220fc239acaf501a62e722f1c5e310e105a623a911f02d20072399c04d057216d431e89310a5a123c06e937902ad0f5e27683d68e5b1a944ed42f38e5e0bcc3944727873645aa38fc38d027111d635a84748e3322147c6813510d91c4e35786ab003910de21b843900391c3e09a88728e1b1c340dd86688e1b4ccc0dd817a8e172c943208b6d11ca2cfa313c627180907960f0889d03c91c1e3838b588023001c00888708e0f0d9c3208b6d070e0e349b18b2500522bb237dc5d90bae31648cb41278382049a36cc6bd0115116e22d90d3027d1b0e379808a8d8312841e14641836a2d621ddc64107751afe7fa8b6e8d7707841d084828d631ac41a646b79c2e38b213bc0d51c1d07e6072881e8153211442e927b01521ac45b140a99fea17044228a271566217493d88210d8a1adc05491e514c6031497d8541159a07e468386770d661dd43c88c1b0d7e2d940c1936f1cae2c9447e8823194e086c4f889b507f214048e140a9a4f6208425086bf04ee216442880a90d762c9447e83f3113e341462d847104121314265805105362b8235fc7750f22376c5b246b78d8a3fd42e08b6b10ba49ec41086b70bda46442f484a116b6188441185a316be27a44f789e713e21a0c6ae897b1a6226d468a85070bee072402180f702a21aec3ba8791249d1aee42c885108da227a35bc5c101d24bec60d85410d6749546e646b18d1e2d622bec57d05da314a356c54d06c51a7629f8e048d2f14344a2868d04b23a6234acefb045603ca107c3a50c56083a0c5c87b03162af409a88708d1b189c81c4675a72a3d5a15ec061057905e603381788917019c245467180ce4b722e2c0e525f916ce00d85b28a430cd4290451f8656147a284c5c11b590cde19985088303170c84d40f38b86))))) (q (q (q (ReplayFast.packedGroup 6 0x99419f81a113de34a4035826d11262ada136c053108a3bf455941a18016428a029cab700a6315c56d419781ee0682080c32b1305014e571800b15be027c0508ab710fa358c5558391104a27bc7938d290fe20f343d59219155d002e55b800b00a62b8a005c00b023e2b1c19480f190962aca029c00b023e0ffa005c00b159622343188779158e065c1e0400b80a62b1c24083f10b82002c4228acf1566250437887b11e09014e36282a3157601e403d805700fa015402c903d0b0a2b6c132834900a62a8c1778ac30c3e040455b405380a618e413680f1111e35aa1a4caab06922a8c1c783c286930a8c55d807900f6015c03e805500b240f41e88ac3069230c21e8c4c1156d0f0e1518abb00f201ec02b807d00aa016481e858515b6026c04e8aa305de2b0c30f83c307ea0f444bf80f708b10a8e1518ae307e2307455b42a384ca21740058acf05461e9c1f8400b80f201ec02b807d00aa016481e858515b61ed486f89df137a002c55588451d7e2acc3ba8fa3156d002e005841f908a2aca1ffc843158d0fd684f86c118610f6e0698da8879b01e403d805700fa015402c903d013e026c1c183da8783210c57143bf8976179a1dcc39107162aac1958aae86df2b1c33e8ae2863f0e04134835c863b1f1c41242e59d7a1e4438e88010aca4a4214fc3a9270109a62088ab684cf12ec2f542538136028436f8504845315340474113875a044a0f9c3ab11b9017e02f81f30dee1be40bb881b0ece15041ff83ee80bf08a43ec81f30a82151c1ff805f003908a619d83390a92122a10bc31d00ed08366a8807683e7085424541d98a920cea0e5c6a5003906c61de8bc682e71a8c444817311122ae4836801c82c321bc436843d0269053e39b880e820b3334618410393de25ec84f40fb87220e1c1c98aa7155e2a8c190843b0d7503e619589451dc20fd206bc4d71ecd032641189e919c2316407c8d46815712ec5fb85ea80bf05d44c4404b8b3619ec3674023970a008c20888590eea0022011cbf317e22eac59e804b00be2b8c52b8a9f0012008c0328b0280bf2eac37e80d71b19012e59e8bab17aa2fcc5f8882313de25ec4f48d5d15c6295c06985d51606002438287830432412445f8047004636245cc4023804600245c28bf317e213ec02f80aa804700243ba8b85148a2eac0048bf317e2208c4f48d6519c22b8c52b8a9f167a008c581806507263db2011cb3d17562fc4004878317e6208c4f7897b13d21bf45ea8ae314ae04ac0118b9901ae168c73185070432011c615893a80472e141d0812b167a2eac5f880090eee2fb43c087830eea2fcc5ea84fb00be03245dd8103004613f407d85470df20cd43b881fd06f5008e41189e919c22f545dd90eb13e226d44f38d3115c6295c36e80230095040e52b8bf10f062b8c3c0882313d233845d590eb00c60d441d0812b0eee2fb43ba89f1136a279c69889ef153e10dc1be823f0206351c36e86fb0dfe19e4342868103e6314c14f890082070e8421b901d09fa4e1c991404b9046279c6988bd5177627c44da8d5f13d2338487589ef18da2b8c52b8c591a8e1b442558685009503ee27e8323184a48fc80e40c9874218ac5289299040618ec29081d50a1a0074602858d207102ae5d58b3d0f02208c4f48d6519c22b8c52b9289015618ac07d80150432032459040fb967a28dc064c3b7009a44543d740ab967a2d5c0958bab0f021e0c41189f1136a279c69889ef18da27a46708bd515c6295c54f8bbb078243ac1a890031abe314c0658be6812f0b9407d867480bf2e6402f8bf100121ddc5f6877517e6208c4f38d31170a2f5407b809710b247b420a8c5b15ba131417a8bbb1ec22f242e085410cbd025e07b8b3d17e21ddc3c087831046279c61789ef1e4e27a46ae8ae314ae2a7c5d580970c9e02ac3828219042624ec032866f20922c0c1a888cf123a36340668341187a238c0648b5706de44ac8988253083e108462085331d5d032607b811b17763d9c2718be681572fc43c18097175603dc59e877717da1e043ba882313ce34c461789ef18da3c9c4f48ce115c6295c54f86ff095602ac06485d500ca19bc8248b0312de046c5dd85f70d023d9c363868520e613a43dc872b05d21fc2064c4a117562b8c52b8a9f18b203240f680f9a1d64652064c0c926f221fa064c6f70ce102ae59e8d6515c6295c5ab9289145a44ac1e68014812f2eac07b8b3d1046279c69889e91aca33846ae8ae314ae2f2427e915d1ec2175c5818bbb0dfe046c944900f0025017e0048775148a2e12025c67517cd00265f98bf1104627c44da89e919c2357437e8b8517aa1c0c38082090942012c0c180f90b2a168c2cd8b990012017c59e841101922c0c0e786d10cee040c05580971fe502ae30e80aa82072fcc4118b8513d2338420880c9160603445d540ab9f6a0d741d5804f0e9214b202fcbf3104627a46708ae3153e3e7c19f8b990942208c4f889b517aa2eac05582f50c9e017c41189f1136a279c69889ef17aa2b8c54f8bbb1fe6007c80586d10f7612d40e5867312c502ae5e48a63045218dc33b8ae5160500265f885a31732060c02f84a104122fcc41189e71a621bf452b8a9f0d8e199c3378bc917564794531809705ea18dc59e8bf71776155c109900b0156002207cc18300ba2fcc5f8882313d2357438084a10e06) (q (ReplayFast.packedGroup 6 0x1f402a8059207a044c56d8045105627bc4bd89f11aaa03ec5618103159620840058aa7077a2b1c39b89d7026e065a089c045105627bc79380fb1586040c56590df04da1eb45718ad702e62ada07dc3b901f5040e081811284d317b426584c31d361ab2089c3b91576011404d80a1104e27bc4bd811309ae1412089c3b9022619dc022882713de25ec4f88d55032e2b3c050809d136a1b54561882100162a9c03e807b00f2016402a8057207a427c2508269157e198c5638481077a171c136865b0c322b6c2d993330f361fd2134cac3008a026c04e8ce31dea18842f692051545065e56183b91576011404d809d014209a42828abf09ae338c77a8621032e18621dccad307722ada1e0c8850e323e343e885e28773011404f80a107722acc62b8adb104a27bc79387f10f561ed4571843524210d3e190834e87730f0c1dc8c5b082a0f021e1c89310fa2b6c1368ae28783002c55383c115b61d0c1908cf90b610f06022882513de3c9c86f87b5109612021dcc8451a422b8a1b7c73d04620d7440d8d9b0a9903c60788480869f0edc510426d808a09b2177cf0523e90a8e0b5807681af035c55b425385ae010209bc6a30781040e1dc811281f72aec569804509c2094a06bc0fb1596011441389f1136a040c06b8ada81f736dc03e807b00f2016402a805701f60ccc559813715961a3c4248a42826f011441489f1136a04dc56182ef090219e480a413781f6039440e805700b201e403d807d00aa275c1a782a315460394022800b154e026c04e882913e2355409b82ef01ee2b8c1018e8e8547046c7638615157e18ac151434f808a135c2768253157503ee1a78ae318ae03ea1a7c34f1596002c553844f026a36921a7c0451052011404d809d0142279c4f88d311aaa26d41a780f7026e2a8c08d8ac31ec2120434186d2869f002c553839f05de34d457142ef93e227bc177810315b5041608d8e5f195240ec2c6843681af027405080d70da62b8c33b8da4820726d404e80a11126040c55181050da5040e4da8d5502062aac022809b013a028409c86d301a619dc55f8da521fa0dba081c00b154e01f403d807900b2015402b83990656040c55b802915760d3c4eb8269157e10448b5434f8136002c553839902062adc0148abb069e27bc4bd80a10a0e12841958f391d2a0d321dcc6790d0612021a7c045104d09a6022809b014212c41a7882882072a8c195800b154e0e64022809b013a20a44f88d5502720314134835e808b2adc0818adb008a21f406b8ae2863f08c40d04045808a2b2c1dc841115560e4c1c38aa3063e2aba1dcc10315b6027c05088530eea1f2a177cf2705dd040e0228acb02062aac1c98aa3070e2abc449831f820a044e04e80a1063d041603e807b00f2016402a80a100ae19dc6d28ae30d0619f40828ac3158e2afc08d85c7218231a430c862b13ae135c55d8d611bc1041633b86832211040e08188871251040e0058aa7070201140818aa3071a2abc19085530822224c6ce848508723fba081cae3083e002c5538029157601f403d807900b2015402b8f3926da275c0818abe808b002c5538045155e0e1c1c68aab15462adc08283210822044a1cac1350dd5041656d81051b6e2b3a082c09f01421f2c3bb868f15ad03ee56d80d781f60ca2022c38101ae2a8c1c98aab156e01140828adb0653027c05083530fe104160058395154d01160058aa706522b6c3d5804515760cac0828ae3013601f403d807900b201540508057104627bc4bd909f0a0a128481e8c310f7e138456b8e9513ae12c455f8ef50c36179a1cac89d0642104442d81df19f215ba194c00b154e0cac3d5810501f62b8a082c8890876113c38740d780162a9c55b81e101ae2b6c41189ef1e4e437c3d580fb15c6222421d91170e1d03ee3da8ad281af0e0406b8aab156e002c553889d03ca03ec217841f15c5035e0058aa70c220cac410809f00fa01ec03c805900aa028402b832910320d2406b81050c7a0ee44eb83c30e862b6c1de87cb158e1ddc42183948787013415c80dd0926126429443b98e7a13421a4c8b1044603ca194c00b154e18441948105820a208a194c00b154e4d2406b80c5157e027c03e807b00f2016402a80a100ae18f402688231b1a27bc2508f270652275c1a4874315b640f43e590df0f6a1ddc1cacae303162b5a1a4c00b154e18f4026809f01421ccc2968adb0b5e1f2c3ba929086531cf42fc82311ea21c9206bc00b154e1844561807d00f601e402c805500ae381c4eb832901ae4aca194cabf05472aec081c8230962040a06bc22d044618f40268f4502ae01dc07b93790b5e12e406b852480d73f44287405381ca12ec3ab400b85462b0c0058adf00a60274050806b15961a0c18fceb10da501ae0058adf00d62adc1ca8aa303c20e2c557839115560e0441189ef1e4e0c7c56d889d06520fec6784329883e014a18fc05305df01e403d805700fa015402c903d013e02843da87f08547002c56f806b072a2a8c1c58aaf07222aac1dc838104ca251407c81f5063d09ce1998ee880d701ac029807900f6015c03e805500b240f40058adf15b609b63da914b21bd01ae0058adf197a01ac555826900f201ec02b807d00aa016481e809f0136002c56f827304922abc1959077041202741ae8363073603146ac8aa283430cac208925080d7) (ReplayFast.packedGroup 6 0x1be072812100dd122e2648e23213912163bd8df6890305744e9878688b70ba413644598d6a447a1fbc5bf07ed115e2df8f42889f1bcc9bc85028893088c95e443f86561c9a1d8c3b1227110ee2228dbf1ae910e604585e8883f489c60d43ff81d60ec431b804d1b5a39dc0ab4349903a0d220a6c44b02990fd637888010e450f462f98722879b03a40ce43c3838636ea1ddc4c505e90ee67a1901d06fe0e6412e43b5885628221d9c22303e50e9e5f58b37070e2d421d1c2b720c10e765838b1f21422d52064c5c10eb500ce421877e800f00cc00380c8812f001c04b438f800e400a07fc033000e03fa1c4c00700661bea1c1c033000e349215ec00705790196019800700c9031e00380c686a3001c1a8436f8066001c26a40ef806603ba009c00700250cbe00380330f91005600380148653001c01985fa863b001c48a4307800e1742053c033000e029a169c0072339042e003810a853f001c8f342718066404a136c0071881099e00390428493001c4d442358066001c46a4233800e234a105c00720910816019800720e1072e0198580832f00cc8824187806622920b9c033000e303a0b8c033000e235a0b6c0070066314a041c033000e020a0b3c0071159057600388ce80c7001c0314137800e310a093c033000e2562089c00718e103c65bc823516e9039e1bd812706ed00260048bde80f301e45b68b3f16de2d9c5b58b090f6a4bfa03cc079105627a46ae88451f9501e65f78be5163e2fcc5aa87b50492108c712403787560dba014c8870b9600da011cd630226142401480230073104451489411519008e01c811301e2104403c8023075a04dc4228b69065a44d46cf820901ce3c645ec885902731dd472941378072044c07880791082008e4108029104a27a44f78ce118da008c09b8bec8047315c20883ad004612bc6cf8365065a0cbc2a6829f07aa061a011c02312822f7a09bcc5717e200a408ac3b51641044e1d6841107ba0cb46cf80e714520222082c84b16dd03c644a80f0820727bc63683b481e3104401483ad03c2040a03cc41100720eb40788b49020a367c8e580c5168a1d5403c8b4a820b03c4196858a81e3019c5ab8105065a057201cc039071603c4082c41118ae2d4c1d68d9f06ba039c1048f19169a25945148b5080f318f403c41038f42040a07dc54d103a18dc07d40f180720e2c014832d26c6358c7e74039805200e41968b0901e22c84033884b162503c601480f08207214c24282dd0a4503ee075826681e30cb49cb407b8d42072a03cc1e100520eb444a90e50ea5016644a857e80730eb46cf80e7005200e420883ad06ba082458b8e5718ae2c743bb8a29163500e60148411075a0d741af822b0466039c06e8f6300724d8c02c87171b090166379803c807341d41e580671626387c37987930a7e200201bce37003900d6319887b0a2647d49a485e7244e3a7420d4033951e01e403d8f9915024e544e389cf1aba22e407880350066299402c90e1071e29d41698a6080674e540788a8b139e252c4e6897d00f201ec7cc8a81006e3e5c0198a78806f0e041d3820a80673e64540807900f600cc01c8036806b4e540788a8b139a25f47cc8a8100f201ec019803914d200d432483b314f200de68c908b14f900d603c8a69272a03c454589c71aba273c03d8f991502299401a8a6d073a35ac0818d190c52082453e8c9b14f100d603d8f99150201e475c8a61129600dc01a905c81e3273c4a588b91f322a0403c807b006e00cc01a80f114d2158453280fb04e2082410281039d720e7468c88c881f701ec7cc8a8100f23ae4530856114ca0e041c48837107210fc53640f1939e252c4e68d5500f201ec0788a7d01f629b4105838107063e7453240fb80f201ec7cc8a81006600d483d898f14c22994069935c81e3252c03c807b1f322a0468c838104160e8c53a406980d211d206bc6a10d1902861d28520813f1bcc7a1407b80f601e203ecec7020a13b4072407b911e29d203cca9b006e00e47d2405980b229943a590e1071e29d41dd8a6080b32a2c39f874114f22994870838f043229d464d88992149015e191816d0185015622483eb02ce28a2022c2b7055e05c40b3853f00ed002e048809307d2115a003cab7000e06d456f4007800e08fc022805700b201e403d807d00aa20944f78c6d013e290c00588b715a5002e0058adb013e0d3455b8ae300ae016403c807b00fa0154003823f008a221c21a903d1d9234ba04fc045104a279c6178007047e035c557809f1566257c078409f956e002c56d840109e9002e022805700b201e403d807d00aa002c4eb882513de31b4793809f01421fcc3ba877715ae2b4c19487ab000e08fc06b8d7715c61b6c3b586f9195621bc43e8ab68017001c06b804500162b6c07d810315ae1bc441289ef1e4e437c3d586db0ed5040e0058adb00f201ec02b807d00aa016481e8007047e027c05087ad1cde30fa07dc77500162b6c022809f01420c7204ec7ad2299026e183811480172adc449893e800f01e403d805700fa015402c903d026e040c565811315b6026c5718ab70016464c003409b82262b6c0818acb108a3bac358400b8772011441589ef12f6427c250809b13e2355407d8ac302062b2c0058aa7013a07941908aa300a204e414c80c507562aac06991f1157d04de03c807b00ae))) (q (q (ReplayFast.packedGroup 6 0x82c89940a7904627bc63680cb014d004643e8ab915620042139cf470a522f0a03ec1b5178e04045978dd9104a2bd41c3839100fa2d220ecc1d901e508de1fd832d06c60d7c1d582368203103c5e181b5178e09cc5e28477179211f4080823f078a2f0223ecb4908ee2f242078bc304e62f140da8bc717821ed423e917d162511f623b8bc908fa2efc79c8ff488fb0eac23b8bc9036a2f1c7fa88dd0412334223bc40f095e2f0a014c887005211d43e990f28053221c8908028881f210423b4273882213d2080c39704e604042b1407d80fa2c4a1c5c50d056e146a0ecc38b03b10f7660d884f1e2d07661ee82b7179211f420e8bc10df2057c0da8515081e279c66c8c2f1a62129c5a481d909223bd4885920c894f10bc221889f031e1692248c01b07ba1be43d1447d871611f45e28c5716ed11f65e487e31fea30b479b87311df2102c334438b983a2dda0ecc1b5178e0e341c5838716ee2bd45898b2f0822088c0ec415f82be2dda23cc40723e90f8e1f98940835f06ac0d785f6877f1ed466b42db85b61a321d1cd470e0a086c124436580e618cc07485ef0f2a133a176c0f3077e0e8a15dc0f3077e0d92157c39b1a760a8e05f8dee82c31e5406f415f912a057c0e983dc82bf05840af8889026a1f5c5e1885508023d1a0b0c1611792057c62b888903be17244fa834c83bf1a3c8a24161912a21440da8bc7104605840ef8c1b07c505863ba889518ae2f140af87ab13de3c9c176415f912a1a3c0b08088808b0ad41578045003a14ec0af82a2842f225462d82bb08fa077c10b436d88620db223bcd631791041e083823288db11b43f887290ae605ca0bcc87b031605e2236c7f10fde0b342ac81368873460463c814c881f06d44118bc6867b1bd419e43a381e6179c2f484c501c601da1b2c0f3087102ee28a80bb06761ce21abc69504d21794361872281930324120c06718f906061648136819330745a040bb8192213c05d4005830217a42f380df01d2132c37a864280030014000824085db34343f640838fae11d2030c0610b2e41543c085a10cca1f2c36782ed0cfe0c4c041893285c71d8468f420f841e0b6e050850c850b0a143bf401983ae045c0ac400f8032003a142c8430369098e16d8b36848312a425b422984ae0e8a047c1f504b901e62228c2c80bf207440c8ced09c21eac397876b047e180201ccc5711a237ec3478c1d00be10440d882e30f22306c3cb879901da154c03c8039239615dc1d6909503b60f34114881d231217b40a88491050a103c8bc81bd0f9a05fa03cc0ed0e8e1dd4028807905f202dc267848f0922006c2e183d50bd20eac047864b06ae11e414c824104c50d5e0ce8369014a3f64966861880f303b478b92a106ca17b42f4854d07020eac23b84a1091e192c0ce8079014a3b3a171ca4500bd07661d685bc8363307434788d118ae47b41968dfb0f22306c3cb8fe901da023c2318def19be31aa02fcc1d11a206c420080c91c26315c347805f0362100441189ef1e4e032460e88d123da1dd4421863481931704514816f22b2076406441b180be234462b80a9260d017e0d88051183a1a3c4688c5700be14a417187750f220022171c8d1183a315c34791ec80bf234460e8dfb0d1e315c1de82e300121dd442c805f082611c42368d73253106c660e868f11a2315c24e835703622fcc5ea8b9917ce2eec41189ef13ce25ec6988f25005612845e491e50b8203a460d805f094e1aca1abc357176d06c662b849d11a206c459d8b29166a423c7848b2c8363315c24e812b11a2134427281b1171e210c17183bd171506c6468853317ba210c0d882e28a671ed462b8f0901522ec4200894089cb307434788d118ae2f945eb879123da14ca268c8d10d1e13945238bcd17ca2e448eb8bb30b46208c75980c113ce062469890b909a21ef40e581a30bed134641189ef1e4e1db4164905509a1139634788d10f6a13945cb93ad171228bc411876d13de279c4228c6d19b234c46598d7705d62194089853585e206ac1c144e58f6a1a3c46884e518f630845e944e58f6a3074468868f18ae13945dc882313de3c9c70d877523da02a2299cdfb11a2315c378879105c625043a783f3082a11842368c5b0996431c1048801044a09ec29f80f30bda031406f906306fa0a347244529983a0f72290c4cb18e51276310849d0b7e188420f8c1d0d1e23448f686210a52307429086be893b37ec2df841f183a1a3c46888590bd247b41f9846108da0314299849d146e1c2a299c3b70b7e14cc6fd88d110b2179c2f4847118b612fc265856501be1dc440081fd0e8e0a4a299c6f70df2037c2f445298a52148c51483bb18b514a660e868f146d148e074813a8a4337d49ad8a290a82316a171c6f10f221c740dcc4cb18b62502035c84f03360b8c03b827f0ad61b940dc856d0bce170c079806b1fb6358c2ab406b8dca066c03b814700d514265ef8bed214e2fc2281c9e91aba1c0494244fd8bde031440c872310b208241f98e488487019c12144e9903217a209dc3b7027513564128c750e1106ce0d981bb02b10b6614b82d9053104fe7f68195027e06e40ac44d183460e3a0dac1b516ed113e37a844e898328f460f435586aa0cea25cc32d142912d604a8091027d12be43e8c8a82e305c448f82508953018c4b54499838a327a073c33501cd) (ReplayFast.packedGroup 6 0x27bc636823b170a019c01480bb053902c60428b271ff215dc02b82570b560e4c577820f16ea01341c0809321fe18dc5b980f1104627a44f38ce11a6209142fa8b5909ae0ccc29384a10bae176c05d80c50052054419181e7032206643ad408580ae3fe42bb8259010a2c9c1c98aef041e03c41c080b11046279c66c81c506f20b661998622847741ac39541c58aee10740a68443022f15fc5c240b1822e2c9a02bcb271ff215dc1c98aef070207140588057022e007202bc3810aee3fe4593839315de162c0e2804d05b20a5c10780f116ea024c2d590ff0c6e08ec112882316e627a44f38ce11a6217d426b8527094212f426385d70bb6039403b80bb018a015c014423b964e0e4c57783810aee3fe42c5804d052e0b6411d833506f5162e107831981ee0c2661180f10bee2dd20e2c04d05b20a6410780f116ea3f4c8d38823063228fa0dbc1c50b1a02120d9cff90aee096408d80a10a1a1864862871306d62e1209fc6610051045e08b8067005214f423741178aee0e4c577811701220e045c28843005221145ac884108862dfc80e830881b31d0c058804d0b162de41078b75027e03c441189e713e234c44da80d90b2a16ac369801d0392045c0db81b3038d0366026874301b214ac04984d71dde43fa2c5c7430162013400c85b51262224400e858d0dc90c26199878b22f6007422183788603046c050850d0d1a189c03d8259147e161418083091036039424b87728b0b046c1d2837a8b03210427a457f908a4a94432457d908a0b321d3c11b147d00ce01983a68aef00cc93f439d80660e7217cc03305f100260198008877b00cc1de45738066491a2b7c0332561158e01992768ac300cc778455d80664aaa2adc033263d156601991ec8aab00cc8e3455180663c6a29fc0331c8514de0198ec2878f00cc1e343c980660f22299c033163d14a60198a528a4300cc5c1451b8066227a27ac03317d513960198b5489c300cc5f744d180662e5a267c0330c9513360198bb8896300cc32644af80662ea2254c0331675129e0198b00892b00cc3a7449180662f92245c0330e8d11f60198bdc88ef00cc3a444658b7e1af403383990656350c09086d901860de41af81bd2249117e2f485ed0c3a3eba144c47510d6271206cc74301b109ee0198f4f170502e60488095088a0ccc03380b91dcd093e13d828912ed08ce39587291d22093c11944538c6e122a094c1291d122fc2094cb030c4209a43f1845308be4a240948bdf170a100424e8bed08ca446c236c847005111960748f1888bf4db45c2445382363dbc5c24129967a1bf43f18b030c4216fc13483f70bce031407484a1194e04a4284402d805a2e52207c06700510f0e2a68fb509da0f0c6544211842217221fdced516f500ce0198641104221141fd8268880b019c425802887f7019c0148033109619021b0c1f709290a1e143836087e32c2c2298b7e87072dd48f78aee806700cc1f840bb96e6198c5bc40338a2a02ec019428590360e0a05dc0bb10ee145205dc2850b82270405d43e78b7e0ccc6a189c10241097e202825e823f0ad412e4033823e00a443b803287071bdc3ae816b07dd0dae4218028859b19045b642738d86070a134c77f17e505860b084a484cf0824863424da1d63ffc6ee84b11cc6318c16691db0432082c13388bf0b464eaa102c85907e61484782402980522dda0ecc4071d361e5c1a641c38bda09a4265871b252106d63db8d4482bf147c78c4133865a0e6c222851f1aea1c341bc411389de0072067c0cf10b104063798696805300a45e04099a1d61b72044c219002501f60cb838f0da500a60da8bc702022cbc0af8bbd147609cc200807d173a00a420e8435085e0db45e48b490ae20e1c41389e913ce35746708d6519b230bc420836b1786093412780890d1243ac1028e7f0385022620e840109ea0262014c273011201f45ce815f177a06d45e38029178a208c4f38cd913de31b479389e919c23574089827308020f2c0808b2f1476004479b8bc90a1a1ed409980990e5643ac1788941177e45b482a815d12aa0fe41b88af516322d242138ea9145a09b4236413397922f1409981c392822efa099c6770f6a2e740af8bbd036a2f1c41189f11aaa27bc6368f2713d235946708a3b078a35ec5c584d70c1e186431580f715ea1cd41c981330d921b2c8de87ec8053044c139802903b1044e0af82730226070c0eccbc9080213d423241c39126100421a918110de14c43fe87f91895044e139815f02262f0c4208bc910fa10d429b89f48227057c0da8bc7178a208c4f38cd904e6044c0928bc91fe60262092c40110fa10d44fa886f099a14c2089c1b5178e01f45ce8bad02be2ef441189e71a620f9c4f78c6d13d209cc20083cb02022cbc51d81af024e044c5e4887d196a2efc395830705e205ca089cbad02be2ef40da8bc7104627bc63689e71a6206bc13983cb024e0bac1f38a3b1f1e1cac1788113070501f60da8bc7184209cc62b8bc50a322f243da81b5178e0f2c0af8a3b0e561ca426b807d175a3fcc271906510461db44f3811319b214d404c407d87f6076401c82730a322f2462b8101093a187403e89e719b2103c04c841d08be0cec3078ca903860ccc092440f8cee338a1fdc2730113146404443c58962208c2d18e631bb627a44f78219043625ec49d850700ca)) (q (ReplayFast.packedGroup 6 0x15a400b85bf1a86436c36c812101860ee430c81bd029a1114434858702fa01c414a4017831615a423a8da50656103c06c87d50b9221a401784b302460de41cc808f04ba0abc00d86f903fa1dc426f807303d6005c10840d9831611d443a814d01b220643b4853b2521036643a814d141a0cac86d881f0dee048430c861309de161c2588485052a03e406e83b0817b3cc410340b981ce02f41bd40859dea0eec30e89c11e0a04c4176406990f201a421c40838a1a0e2c2468f3680af1c74391873d1479006659384a91046015c00c8b3880bb0a340f2839c80af103c29e8d6e803321f42028b25086a21bc43885910032283c05c81bf003900662028b25086a21f4438886f081e00644238b370106049200cc019086a1a3c1a6401993de31b43f18c0700ae2cb400c8b3526b21a3c2f04057881e222443981df0b9235ba00ccb23026a10f4444867709520c5c00c805d076e015a02ec135087a222433b848303c2015e5748e7d121627c441384a880330e043c4828c80072c9c02385771ff20e4c577800316ea0c0416d8b7f108e0fa2001c0470aee3fe4593839315de00641c0800316e218f406c4003808e15dc7fc8b7d164e0e4c577801900ae14fc5fc882313de279c6368d3100ba2e146e78f0b0d2206b439782f302e2000c085405d8a7a0f0454b405789ae015c097873b16e9006600c8b7116fa2c9c1c98aef1ff215dc023805d012a02145ba83a70602053491d4085964e011c2bb8ff907262df400c8b7100ba2e040588823194219dc0cf83bf170901765c08aef022e2dd441189ef18da33b43d587b504510066593839315de3fe42bb804707020174042801916ea045e03d82da803318f40268019003a0bbc250811709922dcc7b3862d1b19045e11d811717090e8e421843a84772df45c08b7b04761eac3ea8a8916fd0bbe2d485250b1e08ee08b822983a22e1208bcb7d170230846bd405d80ba2c9c1c98aef1ff2013402384d7047618f41228b5905de3c145c288591082210c5bf82bd083d01762bb8047164e0e4c577863d07023fe40268b7d09ae208c4f78c6d13d235745b9805d048a2d640bc8b85247641ac395823f022e12846c680c50682055c382937916f6089411441178c7a0134292912d0b5e16a426d8f0505f5017602385771ff22c9c1c98aef0c7a135c08b8b7b00ba2dcc41189e91aba006c3628a2b048a1adc5ac8179170a48ec42186f706460ebc24f84a123e60e8a02ec01b097603cc2f3405b80ba016a035c06b14250b4621782d08637187418d41c38d2a070a00bc64f002d141632786688a03193c32b417b8c9e05ea0bfc64f02fd13de327854e89bf193c2a5417d8c9e05f225ec64f0d7100a632f8028895f196c014417782ee00a224dc543005105be0b7802882eb05d4014446d8d5e00a222ac69f005110ee34d802887d31a6401443d78a8e00a21e1c6ab00510ef629c8028875f1524014436b8a8200a2191c32300510ce62e38028857b1704014405b80b60af219ac7e31e050c763158a0280d701ac8fa42d187420b4218dc0fb0785041e0848106841b0ccc21d40ab8b8602aa099c62f0419019e033813281f30e6c07c400b875e002a07fc92701fd054e39e815284e3103c24d4025804a0c72013c02704e108a619c822882f33bac0bc43198c6e148a172c6f105c90bee19983e882d316fc0b442d98c3a0f5a15cc39905710a7639e91ea847718bc287421d8cc6318a107c5c309bd011615b804483cf286c29441d190f60c6a0e2cd8f0a5101b643c806c836f087426641b3a6ea13420d3d2df08f906469b884ae83034a2413440b3816614ca08bc4bd225902162bb82d90aee3fe4593839315de011c042830116ea096402683811f2a2e1408b837d01ee3d9a08bc2fb05320ef41b540b196fe48ec049c06708d902162bb8ff916fe09641c08841170a25dc3b2405781421434313404796fa15dc023805716ea0b64593839315de3fe42bb81b30b09015e042805719422dc2023cb2700ae0e4c5778ff90aee0e0486480470b1a13dc31183331286397c0db8584808f011c2bb8439170a188c4208b7f0f16085442184550051021602b8677164e03c42bb839315de046c7fc80a10a1a1864864804716f210e45c2867d0131011e5938b7900ae2dc441189f1136a27bc4bd89e907262bbc7fc82650aee2e042d180850236028428680930cee40ec30c8b7309ae432428280471182241405886d5034e1f3c0e840b18176026632c8028812715dc593839315de015c5b88b81010a046c5bc85a3104627c44da89ef12f63fe41c08d151d4e072404984d7219214140218e7902a218843018f9b017619740144093964e015c5b88b791702208c4f889b51a2a3fe41328393145627bc793897b1d4e062404981a5010a279c66c8aef0aee3b1c0d980bb0b0a00a41998067022d024e2d181d11206241446080470af6141c0e585010f720602042cb79104627c44da89ef18da2dd40788daf19da438c68a87b90f6e068c0e54057964e0e4c5778ff90aee0e04107804d16ea03c402b83bd0e861cf40148b8116f6208c4f489e713e235746708d31136a45b42fb80f7010a18dc02985fc810b2de45158b730176026202bcff90aee2c9c1c98aef041e0c6402b823f164e3fe42bb839315de083c5ba804d16f20e04042809321fe18dc5b980b11046) (ReplayFast.packedGroup 6 0x3c3f1811101aa060442080330f2221142ac8b3e822f250404c836b18b504462bb8db7001d028e0b784ae811b0c8c1eb805988760262007c4e5051a15dc00781e1014607bc06a818100b20e741c0889527520c3418b88570eea1f2c2ca808d0dd60e8c00e409b883a0442007c4e5001e06cc05181ef16462d2c41189ef12f627a46708d5d01aa060402c81a7051a288c2bb88410066026c235849d049a064204dc4e51046210442189f1136a27bc4bd89e919c235745118d15108a07241268b3f168a026c5144111904627c44da89ef1e4e168c4318eb31a2a07240c481a508f60c343e587f10f061e043de807c81ab0164690857681471394146838100b215dc153839c813705bc1e6409586d60262031cb3f10962114234403d882a00f2007c00f00b301ec0c08577108a100459f400f89ca026c0f7828d00b201ec0c0839d009a03543158b4f0f6a018c00784a11e0e135c0888524801f026c03d84e5051a03542bb8181001e02545a2400f89ca0a3406a8b4f013607bc2bb800f03aa076c03d81810f6a028c0d38b231c420d046c64063813601ec272828d073a035402c81810c56013427780630a4a2b342c1884306720262031c09b00f6139414680d50aee06040318095893a4cda031c57709ca0a3400781db00b22d2c03d818101aa2d3c04d81ef03aa1ed4051809500ee0b042b881a70be213ec511819109a6018c105848721f23c1a04ac4ef012a0a34315839d009a169c54e85251b82210c19c819f0131028e146862b073a01342bb83810e7a054c89680a309ae007418b82992186208a06ac4e5051a016423581b7001e072404d81ef169601ec0c0882313de279c4f88c6d19b226d4369859b169e13943da8d77108a03543b6400f89ca026c0f7828d00b201ec0c08b4f0f6a003c0db846b10461db44f789e7108a31b466c8d7720ca035629a8864801f0354272828d073a01342bb83810c56091c0ad8117134e003a08bc4e5013601ec0c0828d0aee1274420803281ab035403d84e5051a01645a58577073a0c6404d81ef0302069c41189f1136a279c66c89ef18da3c9c4f48d5d03060134591839314460e045a7845d0f6a45b46bd8d7720aa135c08b81b708d61db443281ab05e201f208bc62b0672056c7cd80291b822b3429240d580f6060442089410065026e272828d073a03542bb879b0136224c0a740d58aee0e74272828d07021d0c1a7804d06420a6c0fa8e6b01a9026e1a787430642026a06ac34f009a0c843a181170535021e3318d8a80f7103c2bb8c1d00bb211c0194059873a13942bb838100ba016403d85af042d016614680590aed01ee31e8381073a01342bb81e102b6368c0e08ef701aa06d429286070d4201ec0438317112a45a409741b5873a15dc1c085af0b52007418b8087025f0a6414882df112a0a1a06ac39d009a18f41c0857703c2368c0e08ef709de183400e8087062e0a6428588950dd90176146839d0aee01746d0812f09320d3a031c28d036e18ac1ce804d09f6288c5918381104627a44f789f11aba338463689b522da07140da86d50aea16842ec80d506820dbc0318e210fca25cc25584e70e5106d641189e919c20a341c081b4838b1b440dac1c91e75045e0fa8cab1b39031e0b780288183286434188230b46438c06089ef13ce07147938d31217217dc0d1838f0b9e072a010c33f012600843ba8db7018e1dd442080ff8ab24a6204bc679012d031e5f685592671008604981711b6e038c41389ef1e4e31b40108bed17d22ed45f08afd179e2c6c971868305d606d446c87ef0eda0c3c07f402189e6038c063802081c70cfc1c880b2818f1efc3b14021904a27c46aa802113de31b4793884117aa2c845f88bbb160606d446c872b05d61fbc8bb80ff04d6031a049c4c908561cf427f83b501c6078c39087a505be0bbc27a8093256e045a049c09305e7146c42a42ef85de0ed407184c90e7a1c841048c01018a33dc17942ef92b60bbc1da873d0992038c60090cb085613fc181828d0602011a181c95b05de0ed439e84c901c6300486584a9094e0e1429084e50603283c1a640e3876a10ac27f895b05de0cf440d86f304e6038c97a8d1f10a2216418083030952129c1c2852109ca118467e430387020a34023846106f10c0619e83b50de6038c68f885907e61cf42648725041210ac13980c503be3924179c0191bcd0bbe39e804d08a50b6e78880a88567125438e42b182ee12ba157c84305790a561c284a684f3125c878423b81ca048415884750c3108a642384f48423024c1344207864602620fec5bf206507ae05f81be817303cc789801b013f07d411283c9017101be04f806e83cb0af486585ed098605dc37a8f4083bf13d40858116837f14742db8360837b02441b0800a835b101c6358d3b017e0d7c1b1839919bd067e23683c30039034633780d082e31604134415181324bbc0144131a09e3ddc9aa84ae824718dc6a84117908209a2085c09309e903761cd832b13d2279c6708d310bb217dc06280f725660dec0a88279011d01a603487750032037422580f902160c0c635834c82171dd407c844b10de21f406c40f988963f2404880950656103c3eb93050566207c37b812100de0dfc17f8c6b0ede137c039817d10b20d6406140dd80d2006423a87751b4a005c06cc3fb1701005e23a832b081e)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc04886f708ad05fe05b91f5081e02c44a088590eea322c29080b5212a20ac4f489ef13ce35746368d3102fe15cc0798ef507ba07dc10481c11cae05f20e0cb8d1796017c5e6417f8162250442c87750a4202d405b91f5212a20ac4f48d5d13ce34c420784a104021c040becb8f176200ac5eb4091a3ea103c51480ed10b225040fa817d03de0be437b848f10760704747809103d205fc0ce40b78162250442c878b0eea28a407680731916148428d80b706560d8c1af820907320f5400d8e2b057a395c2ce40b78162250442c8c8b0f16146c0f08a2901da1dd429080b503b203cc2f680b71e421284281882a8453082472b8b7a844f11bc2074059893601620f0c0eb0c664d240f085ee84431f140e1420d9cae48aa0f7c4cf03dd082e6ed8bde8403376c5e540c390aa030c28d40f981d6082a00bc0f9002d07d642c8a291f5e03b417c414d841a043c2228db105fe3112034c32b0776116441d861d0f52053427482bb05ae0b74034820110ce0c2c23a41ef85f217a40f0c4931f5d076600d854d145203b40eac363038b0d7c11183c6838302942068dba82fb101c1968d8500aa28a43cc879704be07a407683c7033a302c11180f3050a05ac02085ed107612ec26741458c262954307413d88b20afc24684751e29048642a85bf0c3a0aec09083c715210486868813c81cf1a540e18273069603b468f929110b2132c1e840c38f361a5494881c304e62164039807506b61e7205ac381038a0cac29081f5038205140ea8221081e02d40ec80e70116350c23740b583de0e040e28521038205140ea82210656207c13990d100ea0eec05a86091f92350c1938b7f03c2082440a40b58a4207040a281c503de0eec028822121a20e040ea832b103e09cc24582b9081e1114226844b08ca030c7e980b506ea13c2061c1d500e60cac22485ed097e048430480c3253605f2110c62303de07d403984071b0a215467c851a83b3076426785e88417131481141f583de07143d081f5080e082c30280eb0c664d2484a84e90bde0af42b2856d098a200450982179086156a105c1f5080e14840e28381028a075410582090be608c42f684a11c422dea105c1ef00e601d41c081c50a4205140ea813303ea1e8410587a506ae3f02105c0510916078414b8259149907d63d081ef00e614840e2832b070210fc1ae8a2904122dfc0a28231102907be29081c506560e0474d843f06be0d740768077045a05120f0c05109160a6a0ecc35f0bda131474d41d58b7e03cc1a480e784ae039a0e2c27b03830e043118407225106de40e82571b7106d642382bc83671df45f641ab8f6e333a0d3c2bd034a432c01484af0aca40d20d2c2bd0bd217b436b85650131067e3ba921d18ae21743ba85590699064e39182091c9106063ba885907e6329c0ef413d8b7e18741dd831b02d23a6c1168363027a01a20b4c7a9030104f63518459077616ec43e85bf027a11dc29b82d902d20064207819f045105a60458e9b152104f61dd861d027a064c74d822d06360b642768a99051e0d72034c071077621ec22c88790b7618742df86130c1e13b497a8069027a08841ff8e9b1fe2253c8a2828280d3103c114887908ee18742df86130c1e13b497a84d7077621ec22c85bb10fa05a419f8fb501d63a6c1138a91009e15841c083730a5a01a443a84a10f5620944f489ef1aba31b4380894882d3067c00c413d80e216fc0d281930c26418c97a804d02d204f41108255062a0a420d2c4ed0156013454c419fa08227a45c08d5d07e1064e23a85bf062a064c15280b4832716fc23a886b10ce352405ac0b51c89060603b85e9033621620b3cc5b024620741d0837908c210dc6fd8c830b4e488207ec84302ce03f420080a881fb210c0b380fd030202a40c48592832300a461383ec8313216415e8a290f2e05bc0638589075e0db418240fd9086216415e86770d060264257818903264cec07e81911a3d03f615e84af0132059c73384d9184e179c2f6862101fa432c63580a883270af45148941032613642f6418990b20af42578099031228a40c8c16f015106262b3827910822ed430e8ce28303210c15e84af10ca02a40b78a2925c5059e15e885d0a36215442883f303b202a40238bdb0a2a31cc6f340fd90ba02a415e855906da10c40e9846302ce133c2f480fd04be432c25785890051059e15e819f013212bc1de849b02de097c1588d1f0aae117a0adc3d7013104be40e8f2b01e503561b5877080f705bc03d878f02ed003e2bb8c57001d01ee1d786f70ed101260ea80d4806718ac0268ad10065003e03d8181001e01242bb812f112a21142ac82cc82a719bc33683f902ce254a0a7c66d11be1772097c00f00f606042bb812f080215f2097c04910a5044615a87d70ed5036e9988215003a0c8c22a8098811b0f5c10a808c80bb1da41b58076801f003c1c38019167a01242bb88450af22c92024c049001e0a3414a84a880231244423801109e9012606d840f00ba04441c0857701b6103c43e8c1b0092076c23f84350233212c16640db830204442bb8841108a210c27a82cd183601240ed80da8223003c1c380191bce003c1c38577183601240ed81110232036c59241198032424a088c0191bc5036e0b78433033a0c8c06d83af0051035608c80338c56091a007c00f00662d4c47c893e8067) (ReplayFast.packedGroup 6 0x14c2ae804f006a002c05a80538c5e179c25d84c50bd213fc0298f0510b201640d280e901be05340b4812903d20b8416e85a90876026437382790292051c2958ecd08ed01662f384bb098a04cc865814c8017016413482af009e016413480350afa09a400580ed108603aa005c4cd09c209a4268847d001618cc7d385e701d212845ed84910f6a3de43ba81df1086216411c81811e09002e134884301ce01a442c8e670015016605a80b90c6601d40798059006a013c0858ff9055e2cf42ad87911282085471484fc821703cc40e8819074a095c11283771e260a048d382e30e2a0a4a05cc075057a016401a810b057a207402780b90f22085a03acb850152016403a80ed8c66001203ac03500b2013c07582170f2225042048f050816132c7e080750bd903ae77e80e712822164075816f1a3d016602c82bd104627a44f78d5d18da042c77a80f3057a03b43d9405980b218cc7d385e709b204d42758150826b016431985e709b23e9c09a8217083e1e540bf413580b218cc2f38bdb006a13640e18029087604a4782884f097e060491d412990b2094c17d410b8152041202cc059016903b615b884317322f7c02f8be680b3013c02c84eb00d101d628a86e30dc21b5c42c840b1e0a432c2f29063066e248c29d801d0886071a034c51501ce03b45144059869a013c3d9806900b22162034ce67006a013c005805989d6039a005c333001601d42b685ed2196155c1f2400b866601dc16b83ef05f6002c8658e2b02f6016201ac06910f601ac07d803480d716fc30d86a3028900d6034887b1426144c8fa840f006a18bc176806b0bde13a400d84c9098a3a740a580770f52137c0cc86e90d5217240f8403580d2284c8fa840f006a042c61a8118806b01a450991f5081e00d461a80c990961ac201ac06910f6284c0648633006a347c3d28624806b00d4079881d0c6621ec5098513081e013c3d482fd1cce15ac13f86e503ae1a9c09a8505091a321a064c06910f6032407ccefd0699032603491f507e621ec02780191426144c00787a905fa399c2b6856b1e9603245168c730412206440e80f3064a45cc7ef839480d303e43198069025222442da86ef03ba33e4428417187ee0bd425d80df01d20eec03b85bf0c66069460d86f9055a1dc43b5851709be0fa42578ef91c4d04a60b8812904d20abc134806901f218cc0d2857c82e305c4094c12917090696091841f1e2104a607c8069246e210c15e8fa7024603a460d82da80d303ec03480f904d216042be8633034e0abc002406981f218cc02780690be216fc1fb81fd01d204a45148c1b034a335420d82d5038a083c37887710a2e137c2dc83e90dce4ec425741c589b247fc3b84129869a03e403485bf0c6604ac002812910860fa40e1406980d21d440d980f90c6601a40e280a90f221bc44a080051e0a03cc78984cb044a0aca0e2cb8500d203e40d380a883870af43f58098834f18cc1b287950a2a28a460d8f05108606020d2c6331dea05864e0816083030dac0d2817f842a037a034c0f90c6605fc2ad82af000a210c03440058bce001426587151e2105fe027800f104a27a46ae8b85009e03e4319800f10860af47d385e7018a12842aa884117b2060438040f981f218bc09088910b6a3d2c3778199058504860908520829b3c1419d816922a22162090cb8510860482099d0cb0266066c204855705d904ce5148433026301c41764121824203e4317804f057a179c2f484bb219600a425783d708aa007405a80e7067616da090c0f90c5e013c0bf82bd0bce17a486581ee81f303e407dc8a31dd60d3207cc52109d6013c91d80f901f6250207cc04f01f203ee07380b481f348ec42a8a29016a03b615e80c702de136481a84ae81d70af425781ef2069039e15e8f05034e320c74e82750051030e4258b58816b02a45c240af9056279c698884317322eec26e868b0be902465a08b79104e3a041c1404f809e101c3114069857a04c42f4404f809e03ac0e1809101f60d8c10486370a4202d442c85ef0eea1284034404f809e148442c8a2912821dd407680af065608a41b140af809e28a407688590eea25040488521016a030c2f684a1097615341b1820900d313545bd404f8122013c86880e700d203ec07580f910b202bc3d440c3903a07540794069809e039c868809110aa216406180690241030e42c804f018605341a640c3809e47d42908241268a34c420783831819013e027809101f6201c10480eb03b2030c31b85211b5a17bc15e84a1108648d2027c091026607640fa81f70186148405a885510b207843ff8775100a0714195835f0732013c25088430415013e02785ed0a4e3bd488584d71e5107160e285ed097615341b1835f078e088c72241c5903a03cc0e28f1683ef076417941f5812204cc0ec80c30a420af442c85ed0eea128425d854d06c60824106820a83df00a482784ae83b318bc0ec82bb0bd217bc78e84c50f421ea442c41e985560f7c0058504826703b409981e185e633e442c41d98d2a13fa099c133069904c615e81510262179a099c0b50a4236141108eeb012218bc15d80ed03b204cc27582bc83b3006c2a682ab07be002c28282bd0bce128491b850881b32dc45bf8b8101b22df43d6865482ff210c8b140b78cf219f45dd4091816228a44a0885901da02dc8fa817f03ea)) (q (ReplayFast.packedGroup 6 0x33846b280db1a26023c5bc80bb16f63ffc62c85d706de08d4122801480cf266419740558036103c05880c910f61452017c4070866088c15140178a42006c00b840f01621e443788055005e030a02ac01b081e036c00b80b10f22151429e86fd00aa0b9441189e913ce27c44878d31136a303433180871a8e12841fa90c70a5e08c424a8b7509f6007c7b08ded0cf2353424481a3015a191c3288185096e212c0b188ff12d5015600b83a9016100be20380831e41005e02a80670656036400d80b1081e0394048882313d233842ec80c501ba15a400b884f0f32306c1af83630a3e0e646eb83d5005e140408e40dd81d2024400d840f01ca02c402a80d91046019c322884b13d233842ec89f1136a279c6988b5f0cf2353409681c901ba2bb2072c0d90036103c07280918016006c207805500ce16b202ac62316f602c400d8407065a01542e480d9081e036c073908916f22d045b88823010e279c0628c2f1bde0d7c10483810122111c144880d10ea007420e8e5709de1dd40418ca481230cb420380db01b22de400d80b10a7a103c5c08087018a0d7c1c080e7104627c44da804b13ce34c44f78c6d168202440788b7502561b440aa8b7d030a032c0e540e981b2090c00d40e781b6006c06c840f01cb198c60640db80162dca033c32b0036002c203844500ce06b206cc01b10f6322c00d8479069901ae1e98bba803713ac988801b24761e2c035923b2732006a035c36b00d6085419140d78cda0f3a00dc0d70aba48ec00d851b0a29035e00d851b247640a491d801b0a362e140058a2b16e62de45c08b7b20d62df441189e913de279c6458d5d19c235947938c6d19b2011c5938d7722da02f4422886500260bc487583070426086448e892f062609443f88427032d02f641189e91aba45b44f78c6d1aee3c9c6b28ce10d0e1a24422801321d6084c05a800705d223aa05cc7910ed61da451e92a7218d01ee0f38a1e803701ec451801a811f19ac874407b869a3bac00dcb85011e2e1491d807b170a023c00d8520816b05cc0b6813706a238c200dc3cb24761b140058a2b16e62e045bd882313d235746708d651086006c0018b2722da004c13b86b7042609241c4401b880e361400d8a290eb205bc28e401b880e0cb46c28a290f3205bc00d85b70b3210ec00e409f8a3e28a2047c8450d61021650b8693021239ea02ecc1b00b9006e042836b075e3c1403b801b011b05bc21940859926081a03dc8430de21e44046885901b60dac782405f82de3c62027c7031cc600b200dc3230561002e290801b0016013c023805f00f61324412809f0f2240a437890c703c6015c585876b0f5617243eb8869011e02d45a080850c4502d67fe8b7c813f089c02f407b809e006c005804700be103c5bc8b71104e279c6988b7d00563bd404f8b7f00f6188a04fc76516fa013c02f80190016011c5bc8b71104e103c4f38d3100563bd400d8ef31702168c04e877504090216199918b06fd01ee00c80798de21e4442c83f31e0a132c2f680c50325017e5c2930f170a210c03c801b00be1e6c027800b008e0af4102407980f2013c8e04079809e2cf4421800b009e0af403d8de680bf002c00d851b205203e200dc6230a42039402f808501e616fc40e809f001602d415b801b1de6013c2228079021e1cc42e487d51e0a30d40dd84f9098a08541bf8379159a095c1e48477204102d604f800b010a3bd40278047104e279c698840f016a007c60640b5809e0214079800b013e3bd42df8047104e27a46ae8ef31a9627bc63681ed17022df418480e71681017e290808501e602d415b800b0b7e027c027840f008e3bd441289e913de279c6ae8c6d1a6202e40be8b7100be2df205cc2b7038102d6290800b010a16fc04f8ef3009e011c62440858a42027c05a85f1017202141dd8f0508b21874779840f02d213dc09e833b097613b41aa40b996f6027c779804f0016011c41289e91aba352c4f889b513de31b405a8019081e2dc45bc8b8116fa03642d181ab22da035c05c8aef017a2d0406580df026e05cc33f81cd1a29037e33391ba81af18842f88160817b11147a0833313820f9c6a1901d06fe0f2412c823b08ea07ec50640b58a422dd45bd809f009e002c023882713d2359466080df003202f4121840f13ce34c47b080f70bea27c44da89ef18da3c9c6ae80e5016a0ccc222837f0c8a436c1bc825d04ca0e945be8caf22da138c577800d00c2025a05ac0e5013e013c0058047104e27a46b28cc101be279c698840f017a17d400c80d704863d844f78c6d1aba0f2c05a80131682084c073c0cb020d02d605a8af081cb089c04f40df813e3bcc5c040d78a420f6405ec00b01e102e63c08c90813f2e149878b85055e027c5c240b58c6e069204fc843001648ec03dc5150a361e2c42c806b1e0901d626c815080db328c2ac406b86d600a403d8175031d01a696d882680a7133c86581ef0bcd00d60b781ef0bda179c07484ce8017013c01a800b00da47d40bc85131426074443d818b00d6335403b87a90336066402980690c5e18fa034c0f30036207440c8cd5066218cc2ef809f0e423f7c2a880bc80a717b4261871103f1002e07d80350016048430d85bf0bce301424780e50e5a035c00e916f01be096c9a584411b0e05c41a6400b80160af442181b50365002e01a800b009e) (ReplayFast.packedGroup 6 0x2a4022c843003900ce003800b0066013c5e58af916662e8406983930eaa21145b2922b003b000c200842f141e0ccc79b8c891f660ad4022801c809f002c41189e91aba359402d8063003628dc02740638016016c41189ef1e4e001c971834d00060e7c200842f141e3e8423d830d1f6d00760ba816f02ee0c8c00e8c1b00ee1bdc3b485910129016e0058033104627a46708d5d227a352c01788450ac62bb45928b5d1bbe45b40a940338066016c9154025941e432c012405b908601640544033806602a2020c0030b7e010430e90db086e0bb4277807101561712020c003073e18743048a39026202aa019c0070016000c50790cb1f420094020801b06a600ca020c00b000e000c50790cb004a3e8441289ef1e4e00cc41289e91aca35741e5804e8067000c2178401073e11ec971830d1b2e1562012c003141e10bc2008f3701e628a42f68039097605aa003c0412652001c020932c800f001c020927c800f000c0128007075a008c2088041010621145ae8b5b1cc623bc150400780820d34020806300160104007882513d235746b28d7f000e28dc57080131649001e0058041001e2094012812b13d2279c66c8c2f1aba35946bf913d00b61d444f889b513de25ec6708003076e21145928b5d049a004c35b90eb16b6084c10d800702a637ec1a287010eea216420a84730066022c042842500f9016e0548041808200bc87a4041805e48ac01780250006010402d8023226a4db410489651726398c5d2405b8796003c7fb89e91aba3594027cd7f1082379c8e78012808300bc01280030082008c89a936d104608240a089e91aba013a020c02f004a003c99b800b079620944f48d5d13ce336489e80031aca35fc4218041028227c44da8ce1025621046f386b721d6004c10d806d104a27a467090eb13ce33644f78c6d1aba4b8c5f080b300b5010600183b7080204ac00582bd01fa2164420841d0136399c0c88b930c6e179c02084bb06760ff2036c07f01021a1c03e405b819602d4213886480ab002c89e4017802e2daa012c055004a016c5a98b1d16d6108c969405b80aa018c01280551fce20944f78c6d108a2c2430591b880ab00bc0128fe7104a27bc636884125c64dea016c003065a305c64480bf046d00960569329001602b40128055104627bc6368f2713d233846ae934d0d0e1a2499588451a962d9459f8aed16ce1ed4065872b00b6034405a4025815a4ca401680ad004a21143838b3e804b02b4005805510464d344f889b513de31b479389e919c23574036800308224cac19f8265108a035c5b28b3f15da37548dc87b51d221cac02d8859004a04e2056c00300da0eac02a802f007501b6036927d00da43d40058055001e209c4f48d6513ce336461789f1136a01b41e58003028244f4056807b1082379c42f80b397b202f45f040ada1ea029603d800f10822d4457e8b37084a0dc47568dd50596054c077408b96ca2dac5928b670f6a02f2036c02f00aa002c007882713d235946708d5d00f64d344228b65164a2d74576818d0026377c1658152805f210c02c402d80aa000c017802d075649f401dc00308220cb446e81eb1b3d00b6017834d0006002c02a8843005e208c4f48d5d00f60aa425881410076098c036808b0cee00b201dc82313d2357415489f1136a279c6988d2b04c209bc01d86831cfa0302016c02d21ea21047598bd900ca2bf2045c84117b237745c9402f805e000c045841100aa208c4f48d5d10b21dd44228b6516ba37745ad402f8006022c1d5805500a20cb40178d9f017e24a460b8467091632ac14c4099908a4744664408d814a04fa045c00b00aa210c02c807b269a21145b28b6b164a2d741e28b5a80db0ce404c84af21924b6202cc00308020164514808d06450166001840110b228a406383af07ae1d7c19d836d1f65015605480550016000c2008059075606c420181f307660cb40978d9f00da08240df81bd01160bb47f4855902f618743ba80991cae19dc5a68af903fe2ec202cc0550016003c41389e719b234c4051805907c2210407e8b5110c61f0202cc5bf0c3a17c402c84a48147000c2008843057a06240518a2880ab000c01c805480eb0af42f380750bd1020e01c800280ab0154007927d104e27bc793800b0ab21dd4420823c80ab0154411800b24fa27bc79385590eea4b8c420833480ab000c1d5841100162d4c5e8882313ce336407e841d08462dac0f984b91a760d8417b80e080374d9c0594019800610442ff401796a62fa45f1827d1639005634780028017000c347889503a60d32001c52100060054719801a8007005c00d801900060054207800b00aa1b1441389e919c235945b980bb0bae12840418b41108e2dfc3c886f1218e1c74104834307e602b406140838016005c00d801900060154362882713d233842078b730176175c25089f1136a2e04025851120de2df44f38c2f1aca00544238b7f0f22431c10483430122020c0614047830e011a041c82713d2103c4238b7f0de204441e583f319c243ac8ae8a2b13ce34c461789ef18da03245ba8047010611d44a8831d07f22dc416782c70589032600f84e305a6049c11940b187c60d0a056c333088a093c79b84c080ab006c20780551819024633f82e70da1011e4768173021a44c200ac521002e0154023801b0032103c005882713d2))) (q (q (ReplayFast.packedGroup 6 0x3d8407b8023063218dc026815908e628a2011cbbb02aa02dc52b8b99015e168c01590e31a2a40c403382c9071d005e005800716062fc45ef8b3d0ade27a46b28ce1001e295c00b8bab0033002406980652379005e0038b3d17e22f7c005856f13d235940078b03002e01645b78dff17aa279c6988c2f16ae295c0418019177632042108be700120ca41a8401980060eec0b28008802f001c0058009020a1dd42bc8002800f000c0038019005210440af8007003200a40058003004600d401e882313de3c9c0228017008a000c208920125c64b047208e1a808b000c1d681a90f4a156201ec035000600a40038f39069900d60148007270a000a014c843005243d402c9328805335c402a803510860064003800b000600a40298045146e2c94071882513de279c6368d31007a015c993403d8cee00f48e840578f6a0e84432841d0e5608fc843837d12f22d7a01ec33911e100a601a80291086001c0228051007a0d32022c00b006a210c003805f0087000c3c8885100b21bc44a0804518b6104c20a846106d6017470293231df214c40db815a806b010c01a90f48087010c01a937c808700d493e88430032000c0038043009a1cf41db8035001e002c2008efd0ab2347c41381db02de27a41b4819d1aca03144208b37068e082414d829708ce36c43a64043806a49f40018029028210041e5800f0016209c4f48ce100f6015413280351086006400385590eea347c420818303b605bc59b8b932056067432a87cb018a329c3de82c704da054c25685dc806b210c02c9329000e210c02c800f005200640058035146e2c2459f92f7264d00fe00183f318b60d0c2638266807b016424a8450806b1bc400183b7006a0a7439e803c806b01643c888510de2114441389ef12f64b049a680318b46015c021828b0f1a141a014c019000e210c15e90bd1086001c00d800b003249f4002c2bd0ab2001468f86210069006e001806d1282316c265836b007d006600d8019000e210c028932880370064003800b000600c400d831f0aa606841cb80bf0456210c191806f005212bc2c48195096a10dc3c2405f869a014e0018053141d006e421801b0032001c1a680518006100402f8a0e8037002c0188019000e1e443788843003a014400d8a372572209c5928b6315da034c4f489ef13e233847938d5500c6250400183f318b6131c0c9406396122c940698a270de21d4437e80b916b61eac1ed85a31c36053c0e782c90901014600e86f100060e7c028873d1d7a08bc01e40518f222144378805100af2504027c00318b6104c23880d506d603d44008290808b1bc40228003073e1e446fd894118b6104c230860914721a72022c003080210bc79b855e8063001c0208019000e210c054800303ca283a010c0030372431a00cc01921ea008400c8b5315fe0e3441389e7185e27a46b28ba7000e00ec59c804f163a210c02c8b6b00622f8a01dc3e31249008600c90f501464ca200cc0070016008400c804510860d3400184111c1600ec196846307d6014e0b78d1f0ab1011600180190822250400340198016008400c8fe7104e27c44da89e7185e33644f48d65146e0114029805713ba014c005802100323f9c41389e91aca279c66c8c2f13e226d451b804500ae19dc4218007067201c43294057908202945d24053808a002c00c8fe7104e27bc63692a2808b0064010800b146e001c4218fe7104e27a46b2894100b20fcc0c64021800e0084020c0030822088442c4021800e000c020804500a600846f34053808a010400584cf10860af402985e8808b010400c8fe7000e002c97180628083001c00580030f221bc402080390992015c3b58fbf10860af408b4041808a001a00cc0070016000c0208411003208c48c38f39006e153402792e300d245fc0399291269a4b043ba865480d30884080404f803215340018411230e01b420c917e8083002c020807700d244f44ee804e80d301dc0058041001e001c049806880ef002c020800f104e279c698884300b2026201ec03d128101b637887910006078c01c404180820154036804f0cee210c003834d067201c6001840100be12ba027c00f104e27c44da89e7185e33644f48d65009e000a036c04125c6003c003800b00c7256c41389ef1e4e2104001819f1e05013e93e8845014a0502020c041009e08240314041908a0102031c00f104e27a46b280b1000d013e00380450de21e4400590c71d7a1cf425892a726461da42c8858f1086185c19c808c808b000c4ad80388083210c02c8b24805b28dc0444007805a43d40168007108a01145b540338006010401c402d805a013c915402d800e000c01981a10656013c0168cdf00b64cb2016c03300c6013c00380030342088c016932c80c7001c0018411013d013e0038003009e00ca02dc003085e3eca027c1a1041210447208e56805b000c21781b1005900ce027834d009e00cc003800b00062c6441189ef13ce31b4698884117c220bc6bb80f7047e420a027c04f265a0114003404f908a013a024c11b00b601241018112809f013c0058007006601540228a27164a208c4f48d5d1aca018c0718ae10025018e5ae882313ce34c466c89ef18da27a46708d5d144e0d9c20b8b6709ae1ed41e28d7716b60a7c4ab805b23a22d7c43281af05e210a202dc0a10c561434602404f800e) (ReplayFast.packedGroup 5 0x99400d8bab124a034c56282cb17ce1d8c748814f043e245c875815c80370994005800717aa2cf45818dd913de31b479389e91aca004c5f6800f16ae00345f88a5701262e642d18be70ec61f0c04e90f7059243743ba826d0ab237fc5b74017800e458c009c00d000e002c3c880ff002604ac00686f10f22001c59e8b57001e002c5ea800300da0edc5d5882713d227bc6b2897b002e006401f894080331e4442880590016001c03686f117aa2fc45cc803108a1005e41389f1136a279c61789ef18da27a46708bf114ae023c3aa86630bae0334025809109421c745f3873d1732168c25188bb0daa011c12581ca80270034007800716ae2cf40058bd5160637644f489e71aca34c401d8bab003601b48f792991dea01e2006c00700162fc45ef8017000e2f7c005882313d235946ae8b3d14ae00345908a3701c60222006c00717e22f7c0058bd500322eac41189f1136a279c69889e919c235740018013001a2cf400f8023173201340048775003a000c1d0885110b2118402786f70df24de467e402394ae0f1200fc12b14ae08740478663173201245dd80b722da1b7200cc00717e22f7c0058017001a004c003800b0006006415e801d00450066003800b0006003424e882313ce34c45dd801317aa12f400f8f6109ae03dc00c9299080210bc199805b21063cdc08f4019800600e418c8167145100360058007167a2c0c6ec89e919c200345d58d6507262fc45ef8a5700310036005800717e22f7c00b8007167a2c0c1c9800b17aa004c5ef8bf10006009494c8033001a0af401480090eea216406784c518b500a62678074804b0094001400d967a2c0c6ec89f1136a279c69889ef18da3c9c4f48d651aba0e4c52b8265006601845dd800d003e3d845f38e7f1966138c04b4013800e2fc45ef800b0026005e5f687770011004e0038bdf167a002c2b789e91aca35740078a57002600b459040138016001c5ef801700522eac009875117e22cf42b789f1136a279c61789ef18da25ec4f48d6519c235745ab800f17aa295c0018059049a2e6401a8bbb014e2f9a01acb6f20be2fc45ef8bd514ae0ce43158be7001239fc0658781007a031401a403d868e1bfc6c64035809a0edc0958157027603dc56e912b095e108433b807c8053004c003800b0006016415e8023a532020c18c812318b628a2009c00b000e2cf40118b21001e15bc4f48d65043228dc6ae8a570025008e0038b3d001615bc4f48d6519c235740078bd514ae008c5d5808f010e198c0668d47046a212c009402380060edc0958751000e002c2b789f1136a279c6988c2f13de3c9c5ab800f17aa2fc480b849d1776)) (q (ReplayFast.packedGroup 4 0x2eac0048003000a10440058bd5006e461c79c83ab018a208c04389ef12f600641a6400d801201040024009800e000c0028411001621643ba8008800b001c005800d000a003c94c8051001e0014003800b25320ccc02d8a3d167a038c41289e919c2000c200800d17aa004c5d5866322ba351c58184a10742113c168872303b6347a009c00f000a001c00592990666016c51e800d0042458a007c005001a001c005800f00a62dbc021842c801f001c001800b17aa2cf40068005001e2e6439e80131756198c4118dc916060134024806a802701b4049400f800e000c0058bd5167a00340028be7104627a44f789e713e233847938c6d1a6226d40158bbb001e2c0c58c8104801f2fc42d18be704ca295c8ae80df175601b45f68763187e0b243f890dd08b500160038bf116ae003c0098bed003a006c003801317da003c5ab800d167a002c5ea8bf114ae000c13283b7000a2eac41389e913de33847938c6d17ce1d8c3e18c3f047e005c5cc873d009a0a5c14c8209061a28b486a87ee802f168c87b90dd059243ac13640058036005c009800d000e002c049800504e218842ad401d9642040c412401b800e004c5f68b57167a2fc45818dd913de31b408a800b000e2f5459e8b031bb227bc6368f2713d23594670801316ae003437e8bf114ae) (ReplayFast.packedGroup 3 0x90002000c27a821100021604001c001000a000c0038269081e00540928118800f217400080068013315c00140058006315c0008003000a00442074005800209a40028580800f00bc2ae4005800209a442180590af900060008003183a14641a640018006002c0038bf117aa001420880090dfa00345d5800f1642208c4f489ef19c23c9c63680130aa606841cb80c50456021c191806f128221645dd814317da1d8c68f8be71da2122461b8311029e23640c18001004d004e0038bf1001e2c8441189ef18da0024001800508222d5c5f3928712822fb2007c007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2897,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3875,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u126 Z1511 126),Z2200⟩,⟨⟨(R u7 Z297 7),Z3296,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3959,Z987,Z987⟩,Z1637,Z2387⟩,⟨⟨Z484,Z3467,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3661,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1375,(R Z4098 u32 32),Z1375,Z1375⟩,(R u71 Z1991 71),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3908,Z872,Z872⟩,Z1546,Z2253⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2413⟩,⟨⟨Z516,Z3505,Z516,Z516⟩,⟨Z1207,Z4047,Z1207,Z1207⟩,Z1845,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1407,Z4116,Z1407,Z1407⟩,Z2025,(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 (R u57 Z3116 57) 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z3924,Z899,Z899⟩,Z1571,Z2269⟩,⟨⟨(R u65 Z412 65),Z3353,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1057,Z3994,Z1057,Z1057⟩,Z1725,Z2433⟩,⟨⟨Z558,Z3572,Z558,Z558⟩,⟨Z1283,(R Z4064 u32 32),Z1283,Z1283⟩,Z1886,Z2691⟩,⟨⟨(R u71 Z729 71),Z3782,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1423,(R Z4134 u115 115),Z1423,Z1423⟩,(R u121 Z2096 121),Z2818⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 Z3226 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z949 u115 115),Z3943,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1617,(R Z2328 u125 125)⟩,⟨⟨Z453,Z3403,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2478⟩,⟨⟨Z592,Z3629,Z592,Z592⟩,⟨(R Z1319 u122 122),Z4081,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1926,Z2738⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,⟨Z1465,(R Z4153 u115 115),Z1465,Z1465⟩,Z2147,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3884,Z845,Z845⟩,(R u126 Z1516 126),Z2209⟩,⟨⟨(R u71 Z303 71),Z3300,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3964,Z992,Z992⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨Z493,Z3477,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1383,Z4103,Z1383,Z1383⟩,(R u71 Z1999 71),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3912,Z878,Z878⟩,(R Z1555 u32 32),Z2257⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,Z1699,Z2418⟩,⟨⟨Z526,Z3515,Z526,Z526⟩,⟨Z1215,Z4051,Z1215,Z1215⟩,Z1849,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1411,Z4120,Z1411,Z1411⟩,Z2042,Z2802⟩⟩,⟨⟨⟨Z163,(R u61 (R u57 Z3123 57) 61),Z163,Z163⟩,⟨Z907,(R Z3928 u115 115),Z907,Z907⟩,Z1576,Z2273⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2439⟩,⟨⟨Z565,Z3578,Z565,Z565⟩,⟨(R (R Z1294 u25 25) u58 58),Z4068,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1895,(R Z2695 u115 115)⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,⟨Z1427,Z4139,Z1427,Z1427⟩,(R u121 Z2104 121),Z2832⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3947,Z954,Z954⟩,Z1623,Z2334⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,(R Z2484 u110 110)⟩,⟨⟨Z610,Z3639,Z610,Z610⟩,⟨Z1339,Z4085,Z1339,Z1339⟩,(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨Z790,Z3859,Z790,Z790⟩,⟨(R Z1476 u125 125),Z4158,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2166 u110 110) u122 122),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z3900,Z852,Z852⟩,(R u126 Z1520 126),Z2218⟩,⟨⟨(R u71 Z311 71),(R u126 Z3304 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,(R Z3968 u115 115),Z998,Z998⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,⟨Z1176,Z4038,Z1176,Z1176⟩,Z1835,Z2573⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,(R Z4107 u115 115),Z1390,Z1390⟩,(R u71 Z2004 71),(R u126 Z2784 126)⟩⟩,⟨⟨⟨Z88,Z3097,Z88,Z88⟩,⟨Z886,Z3916,Z886,Z886⟩,Z1562,Z2261⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3986,Z1041,Z1041⟩,Z1707,Z2422⟩,⟨⟨Z538,Z3547,Z538,Z538⟩,⟨(R u121 Z1252 121),Z4055,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1874 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z709,Z3759,Z709,Z709⟩,⟨Z1415,Z4125,Z1415,Z1415⟩,Z2049,Z2809⟩⟩,⟨⟨⟨Z189,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z189,Z189⟩,⟨Z919,Z3932,Z919,Z919⟩,Z1582,(R Z2298 u41 41)⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z574,Z3599,Z574,Z574⟩,⟨Z1300,Z4072,Z1300,Z1300⟩,Z1905,Z2700⟩,⟨⟨(R Z760 u32 32),Z3803,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u61 Z1443 61),Z4143,(R u61 Z1443 61),(R u61 Z1443 61)⟩,Z2112,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3260 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1628,(R Z2352 u62 62)⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4020,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨Z1349,(R Z4090 u32 32),Z1349,Z1349⟩,Z1958,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1480 u125 125),Z4164,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2170,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2942 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3904,Z860,Z860⟩,(R u126 Z1526 126),(R Z2222 u123 123)⟩,⟨⟨Z315,Z3308,Z315,Z315⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,(R u65 Z1681 65),Z2409⟩,⟨⟨Z507,Z3496,Z507,Z507⟩,⟨Z1196,(R Z4042 u115 115),Z1196,Z1196⟩,Z1840,Z2583⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,Z4112,Z1403,Z1403⟩,Z2016,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3920,Z895,Z895⟩,Z1566,Z2265⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),(R Z3990 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,Z2429⟩,⟨⟨(R Z553 u44 44),Z3564,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1260 121),Z4059,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2687⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1419,Z4129,Z1419,Z1419⟩,Z2060,Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3938,Z929,Z929⟩,Z1586,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2468⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,⟨Z1307,(R Z4077 u32 32),Z1307,Z1307⟩,(R u6 Z1921 6),Z2730⟩,⟨⟨Z775,Z3825,Z775,Z775⟩,⟨Z1457,Z4148,Z1457,Z1457⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u126 Z3292 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3955,Z980,Z980⟩,Z1633,Z2383⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4025,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u115 115),(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3654,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),(R Z4094 u32 32),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1976 7),Z2756⟩,⟨⟨(R u65 Z826 65),Z3867,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1505 u32 32) u62 62),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2898,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3880,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2201⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3297,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3960,Z988,Z988⟩,Z1638,Z2388⟩,⟨⟨Z486,Z3470,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4031,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z633,Z3665,Z633,Z633⟩,⟨Z1377,(R Z4099 u32 32),Z1377,Z1377⟩,(R u71 Z1993 71),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3909,Z873,Z873⟩,Z1547,Z2254⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2414⟩,⟨⟨Z519,Z3509,Z519,Z519⟩,⟨Z1210,Z4048,Z1210,Z1210⟩,Z1846,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1408,(R Z4117 u115 115),Z1408,Z1408⟩,Z2028,(R u126 Z2794 126)⟩⟩,⟨⟨⟨Z141,(R u61 (R u57 Z3117 57) 61),Z141,Z141⟩,⟨Z902,Z3925,Z902,Z902⟩,Z1572,Z2270⟩,⟨⟨Z417,Z3357,Z417,Z417⟩,⟨(R u6 Z1063 6),Z3995,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2434⟩,⟨⟨Z560,Z3574,Z560,Z560⟩,⟨(R (R Z1291 u25 25) u58 58),Z4065,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1889,Z2692⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1424,Z4135,Z1424,Z1424⟩,(R u121 Z2098 121),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 Z3227 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u115 115),Z3944,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1620,Z2330⟩,⟨⟨Z454,Z3410,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2480⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1320 u122 122),Z4082,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2739⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,⟨Z1466,(R Z4154 u115 115),Z1466,Z1466⟩,Z2152,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3896,Z847,Z847⟩,(R u126 Z1517 126),Z2211⟩,⟨⟨(R u71 Z308 71),(R u126 Z3301 126),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3965,Z993,Z993⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨Z495,Z3479,Z495,Z495⟩,⟨Z1158,(R Z4035 u32 32),Z1158,Z1158⟩,Z1831,Z2568⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1384,Z4104,Z1384,Z1384⟩,(R u71 Z2000 71),(R u126 Z2781 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,(R Z3913 u32 32),Z880,Z880⟩,(R Z1558 u32 32),Z2258⟩,⟨⟨Z368,Z3326,Z368,Z368⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1701,Z2419⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u121 Z1246 121),Z4052,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1850,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3752,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1412,Z4122,Z1412,Z1412⟩,Z2043,Z2806⟩⟩,⟨⟨⟨Z164,(R u61 (R u57 Z3124 57) 61),Z164,Z164⟩,⟨Z911,Z3929,Z911,Z911⟩,Z1578,Z2274⟩,⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2444⟩,⟨⟨Z566,Z3579,Z566,Z566⟩,⟨(R Z1295 u58 58),Z4069,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R Z2696 u115 115)⟩,⟨⟨Z743,Z3789,Z743,Z743⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,(R u121 Z2106 121),Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z3948,Z957,Z957⟩,Z1625,Z2336⟩,⟨⟨Z463,Z3417,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,(R Z2485 u110 110)⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,⟨(R (R Z1344 u25 25) u59 59),Z4086,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),(R Z2748 u125 125)⟩,⟨⟨Z791,Z3860,Z791,Z791⟩,⟨(R Z1477 u125 125),Z4159,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2167 u122 122),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3901,Z854,Z854⟩,(R u126 Z1522 126),(R Z2219 u123 123)⟩,⟨⟨(R u71 Z312 71),(R u126 Z3305 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3969,Z999,Z999⟩,(R u65 Z1675 65),Z2401⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,⟨(R Z1184 u32 32),Z4039,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1836,Z2577⟩,⟨⟨(R u70 Z664 70),Z3712,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,Z2005,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3098,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3917,Z889,Z889⟩,Z1563,Z2262⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3987,Z1043,Z1043⟩,Z1710,Z2424⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1255 121),Z4056,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1876 u5 5),Z2684⟩,⟨⟨(R u71 Z714 71),Z3760,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,(R Z4126 u115 115),Z1416,Z1416⟩,Z2051,Z2810⟩⟩,⟨⟨⟨Z190,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z190,Z190⟩,⟨Z921,Z3933,Z921,Z921⟩,Z1583,Z2313⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u70 Z1089 70),(R Z4003 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,⟨Z1301,Z4073,Z1301,Z1301⟩,(R u6 Z1912 6),(R Z2723 u49 49)⟩,⟨⟨(R Z763 u32 32),Z3816,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1449 u25 25),Z4144,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2117,Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3261 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1629,(R Z2353 u62 62)⟩,⟨⟨Z472,Z3432,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4021,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u115 115),(R u121 Z2522 121)⟩,⟨⟨Z619,Z3651,Z619,Z619⟩,⟨Z1354,(R Z4091 u32 32),Z1354,Z1354⟩,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3864,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,Z2188,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3905,Z863,Z863⟩,Z1528,Z2250⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3309,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,(R u65 Z1682 65),Z2410⟩,⟨⟨Z510,Z3498,Z510,Z510⟩,⟨Z1198,Z4043,Z1198,Z1198⟩,Z1841,Z2586⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4113,Z1404,Z1404⟩,Z2019,(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3921,Z896,Z896⟩,Z1567,Z2266⟩,⟨⟨(R u65 Z408 65),Z3341,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2430⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨(R u121 Z1261 121),Z4060,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,Z2688⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1420,Z4131,Z1420,Z1420⟩,Z2061,Z2814⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3940,Z935,Z935⟩,Z1614,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z448,Z3388,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2469⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,⟨Z1312,Z4078,Z1312,Z1312⟩,(R u6 Z1923 6),Z2732⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,⟨Z1459,Z4149,Z1459,Z1459⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u126 Z3293 126),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3956,Z981,Z981⟩,Z1634,Z2384⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨(R u71 Z1144 71),(R Z4026 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,(R Z2537 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3656,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),(R Z4095 u32 32),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1977 7),Z2757⟩,⟨⟨(R u65 Z828 65),Z3868,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,(R (R Z2195 u44 44) u59 59),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3881,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2203⟩,⟨⟨(R u71 Z301 71),Z3298,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3962,Z989,Z989⟩,Z1639,Z2389⟩,⟨⟨Z487,Z3471,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4032,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3670,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,(R Z4101 u32 32),Z1378,Z1378⟩,(R u71 Z1994 71),(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3910,Z875,Z875⟩,Z1552,Z2255⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1031,Z3980,Z1031,Z1031⟩,Z1696,Z2415⟩,⟨⟨Z521,Z3510,Z521,Z521⟩,⟨Z1212,Z4049,Z1212,Z1212⟩,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1409,Z4118,Z1409,Z1409⟩,Z2033,(R u126 Z2796 126)⟩⟩,⟨⟨⟨Z161,(R u61 (R u57 Z3118 57) 61),Z161,Z161⟩,⟨Z903,Z3926,Z903,Z903⟩,Z1573,Z2271⟩,⟨⟨Z421,Z3359,Z421,Z421⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2435⟩,⟨⟨Z563,Z3575,Z563,Z563⟩,⟨(R (R Z1292 u25 25) u58 58),Z4066,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1890,Z2693⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1425,Z4136,Z1425,Z1425⟩,(R u121 Z2100 121),Z2823⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3236 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3945,Z951,Z951⟩,Z1621,Z2331⟩,⟨⟨Z457,Z3412,Z457,Z457⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,Z1763,(R Z2482 u110 110)⟩,⟨⟨(R Z604 u5 5),Z3633,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1321 u122 122),Z4083,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,⟨Z1468,(R Z4155 u115 115),Z1468,Z1468⟩,Z2158,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3897,Z849,Z849⟩,Z1518,Z2214⟩,⟨⟨(R u71 Z309 71),(R u126 Z3302 126),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3966,Z995,Z995⟩,(R (R Z1661 u41 41) u49 49),Z2394⟩,⟨⟨Z496,Z3483,Z496,Z496⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1833,Z2570⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1385,Z4105,Z1385,Z1385⟩,(R u71 Z2002 71),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3095,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,(R Z3914 u32 32),Z882,Z882⟩,(R Z1559 u32 32),Z2259⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,Z1704,Z2420⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,⟨(R u121 Z1249 121),Z4053,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1851,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1413,Z4123,Z1413,Z1413⟩,Z2045,Z2807⟩⟩,⟨⟨⟨Z187,(R (R u61 Z3129 61) u62 62),Z187,Z187⟩,⟨Z913,Z3930,Z913,Z913⟩,Z1579,Z2275⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,Z2450⟩,⟨⟨Z568,Z3591,Z568,Z568⟩,⟨Z1296,Z4070,Z1296,Z1296⟩,(R Z1901 u69 69),(R Z2697 u115 115)⟩,⟨⟨Z746,Z3791,Z746,Z746⟩,⟨(R u61 Z1432 61),(R Z4141 u115 115),(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R u121 Z2107 121),Z2835⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3258 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3949,Z963,Z963⟩,Z1626,Z2340⟩,⟨⟨Z466,Z3424,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,Z2486⟩,⟨⟨Z613,Z3642,Z613,Z613⟩,⟨(R (R Z1345 u25 25) u59 59),Z4087,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2749⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4161,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2168 u110 110) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3902,Z856,Z856⟩,(R u126 Z1523 126),(R Z2220 u123 123)⟩,⟨⟨(R u71 Z313 71),(R u126 Z3306 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3970,Z1000,Z1000⟩,(R u65 Z1676 65),Z2406⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨Z1190,Z4040,Z1190,Z1190⟩,Z1837,Z2579⟩,⟨⟨(R u70 Z667 70),Z3713,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4109,Z1395,Z1395⟩,Z2011,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3918,Z892,Z892⟩,Z1564,Z2263⟩,⟨⟨(R u65 Z402 65),Z3335,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z3988,Z1045,Z1045⟩,Z1715,Z2425⟩,⟨⟨(R Z551 u44 44),Z3551,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1257 121),(R Z4057 u115 115),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1878 u5 5),Z2685⟩,⟨⟨(R u71 Z717 71),Z3762,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4127,Z1417,Z1417⟩,Z2054,Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3934,Z925,Z925⟩,Z1584,Z2315⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u70 Z1091 70),(R Z4004 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z576,Z3603,Z576,Z576⟩,⟨Z1303,Z4074,Z1303,Z1303⟩,(R u6 Z1918 6),Z2727⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,⟨Z1455,Z4146,Z1455,Z1455⟩,Z2135,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3263 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u52 52),(R Z3953 u32 32),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1631,(R Z2354 u62 62)⟩,⟨⟨Z473,Z3434,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4023,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1796 u115 115),(R u121 Z2523 121)⟩,⟨⟨Z622,Z3652,Z622,Z622⟩,⟨Z1365,(R Z4092 u32 32),Z1365,Z1365⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨(R u65 Z821 65),Z3865,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2944 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3906,Z866,Z866⟩,Z1534,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3310,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,(R u65 Z1684 65),Z2411⟩,⟨⟨Z512,Z3500,Z512,Z512⟩,⟨Z1200,Z4044,Z1200,Z1200⟩,Z1842,(R Z2588 u122 122)⟩,⟨⟨(R Z682 u110 110),Z3719,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1405,Z4114,Z1405,Z1405⟩,Z2022,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3922,Z897,Z897⟩,Z1569,Z2267⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),Z3992,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2431⟩,⟨⟨Z556,Z3569,Z556,Z556⟩,⟨Z1263,Z4062,Z1263,Z1263⟩,Z1883,Z2689⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1421,Z4132,Z1421,Z1421⟩,Z2062,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3211,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z947 u115 115),Z3941,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1615,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2470⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4079,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2733⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,⟨Z1460,Z4150,Z1460,Z1460⟩,(R (R Z2143 u44 44) u58 58),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u126 Z3294 126),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3957,Z984,Z984⟩,Z1635,Z2385⟩,⟨⟨Z480,Z3446,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4027,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2541⟩,⟨⟨(R Z630 u69 69),Z3658,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1373 u123 123),(R (R Z4096 u32 32) u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),Z2759⟩,⟨⟨(R u65 Z830 65),Z3871,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2197,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2900,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3883,Z840,Z840⟩,(R u126 Z1514 126),Z2207⟩,⟨⟨(R u71 Z302 71),Z3299,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z3963,Z990,Z990⟩,Z1640,Z2390⟩,⟨⟨Z490,Z3472,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4033,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3675,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,Z4102,Z1379,Z1379⟩,(R u71 Z1997 71),(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3911,Z876,Z876⟩,Z1553,Z2256⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,Z1698,Z2416⟩,⟨⟨Z522,Z3512,Z522,Z522⟩,⟨Z1213,(R Z4050 u32 32),Z1213,Z1213⟩,Z1848,Z2613⟩,⟨⟨(R u7 Z695 7),Z3745,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4119,Z1410,Z1410⟩,Z2038,(R u126 Z2797 126)⟩⟩,⟨⟨⟨Z162,(R u61 (R u57 Z3122 57) 61),Z162,Z162⟩,⟨Z905,(R Z3927 u115 115),Z905,Z905⟩,Z1575,Z2272⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,Z2437⟩,⟨⟨Z564,Z3577,Z564,Z564⟩,⟨(R (R Z1293 u25 25) u58 58),Z4067,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1892,(R Z2694 u115 115)⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,⟨Z1426,Z4137,Z1426,Z1426⟩,(R u121 Z2102 121),Z2824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3946,Z952,Z952⟩,Z1622,Z2333⟩,⟨⟨Z459,Z3413,Z459,Z459⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,Z1768,(R Z2483 u110 110)⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,⟨Z1322,(R Z4084 u115 115),Z1322,Z1322⟩,(R u70 Z1941 70),Z2745⟩,⟨⟨Z789,Z3858,Z789,Z789⟩,⟨Z1471,(R Z4157 u115 115),Z1471,Z1471⟩,(R (R Z2164 u110 110) u122 122),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3898,Z850,Z850⟩,Z1519,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z310 71),(R u126 Z3303 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z997,(R Z3967 u115 115),Z997,Z997⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z500,Z3486,Z500,Z500⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,Z1834,Z2571⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,(R u71 Z2003 71),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3096,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3915,Z884,Z884⟩,Z1561,Z2260⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3328,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1039,Z3985,Z1039,Z1039⟩,Z1705,Z2421⟩,⟨⟨Z529,Z3546,Z529,Z529⟩,⟨(R u121 Z1251 121),Z4054,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1852,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1414,Z4124,Z1414,Z1414⟩,Z2048,Z2808⟩⟩,⟨⟨⟨Z188,(R u126 Z3199 126),Z188,Z188⟩,⟨Z916,Z3931,Z916,Z916⟩,Z1581,Z2276⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z569,Z3598,Z569,Z569⟩,⟨Z1297,(R Z4071 u115 115),Z1297,Z1297⟩,(R Z1902 u69 69),(R Z2698 u115 115)⟩,⟨⟨Z752,Z3792,Z752,Z752⟩,⟨(R u61 Z1437 61),Z4142,(R u61 Z1437 61),(R u61 Z1437 61)⟩,(R u121 Z2109 121),Z2836⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3259 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u52 52),Z3950,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1627,Z2342⟩,⟨⟨Z468,Z3425,Z468,Z468⟩,⟨(R u7 Z1124 7),(R Z4019 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,(R Z2487 u110 110)⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,⟨(R (R Z1346 u25 25) u59 59),Z4089,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1952 u110 110),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1479 u125 125),Z4162,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2169 u110 110) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3903,Z858,Z858⟩,(R u126 Z1525 126),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3307,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3971,Z1001,Z1001⟩,(R u65 Z1679 65),Z2408⟩,⟨⟨Z506,Z3495,Z506,Z506⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,Z1839,Z2580⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1402,Z4110,Z1402,Z1402⟩,Z2013,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3919,Z894,Z894⟩,Z1565,Z2264⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,(R Z3989 u32 32),Z1048,Z1048⟩,Z1716,Z2427⟩,⟨⟨(R Z552 u44 44),Z3563,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1258 121),Z4058,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1879,Z2686⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1418,Z4128,Z1418,Z1418⟩,Z2059,Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z3937,Z926,Z926⟩,Z1585,Z2317⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4005,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2467⟩,⟨⟨Z577,Z3608,Z577,Z577⟩,⟨Z1306,Z4076,Z1306,Z1306⟩,(R u6 Z1920 6),Z2729⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,⟨Z1456,(R Z4147 u115 115),Z1456,Z1456⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u126 Z3291 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,(R Z3954 u32 32),Z978,Z978⟩,Z1632,Z2382⟩,⟨⟨Z474,Z3436,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4024,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u115 115),(R u121 Z2531 121)⟩,⟨⟨Z625,Z3653,Z625,Z625⟩,⟨(R Z1370 u123 123),(R Z4093 u32 32),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1971 7),Z2754⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2888⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z35,Z35⟩,⟨Z868,Z3907,Z868,Z868⟩,Z1545,Z2252⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3315,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1015,Z3977,Z1015,Z1015⟩,Z1687,Z2412⟩,⟨⟨Z513,Z3501,Z513,Z513⟩,⟨Z1202,Z4045,Z1202,Z1202⟩,Z1844,(R Z2589 u122 122)⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1406,Z4115,Z1406,Z1406⟩,Z2023,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3923,Z898,Z898⟩,Z1570,Z2268⟩,⟨⟨(R u65 Z411 65),Z3352,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1724,Z2432⟩,⟨⟨Z557,Z3570,Z557,Z557⟩,⟨Z1269,Z4063,Z1269,Z1269⟩,Z1884,Z2690⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1422,Z4133,Z1422,Z1422⟩,(R u121 Z2093 121),Z2817⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u61 Z3225 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u115 115),Z3942,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1616,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z451,Z3401,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2471⟩,⟨⟨Z586,Z3620,Z586,Z586⟩,⟨(R Z1318 u122 122),Z4080,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2736⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,⟨Z1462,Z4152,Z1462,Z1462⟩,Z2145,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3295,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3958,Z986,Z986⟩,Z1636,Z2386⟩,⟨⟨Z481,Z3449,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4028,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,Z2560⟩,⟨⟨(R Z631 u69 69),Z3660,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1374 u123 123),(R Z4097 u32 32),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1988 71),Z2760⟩,⟨⟨(R u65 Z832 65),Z3872,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2198,Z2896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)
