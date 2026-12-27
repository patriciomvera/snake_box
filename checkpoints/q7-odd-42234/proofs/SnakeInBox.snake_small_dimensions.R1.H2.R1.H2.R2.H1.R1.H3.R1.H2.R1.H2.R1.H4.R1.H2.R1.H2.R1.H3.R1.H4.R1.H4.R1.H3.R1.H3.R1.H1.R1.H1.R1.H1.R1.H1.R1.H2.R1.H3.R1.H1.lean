import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2477929 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8255135803) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 12214501430) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 138553297830044)) (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 139653278580836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 129757741613220)) (node (node (lf 7896026202252887867526) (lf 1089620) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2213861519564692815892) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 1187912) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 122610110881991) (lf 7449747505))) (node (node (node (lf 303109) (lf 139104060407996) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 122610245099727)) (node (node (lf 225194276496244755) (lf 3162407) (lf 225194276496244755) (lf 225194276496244755)) (lf 12684992677) (lf 55531042021443) (lf 131407143297191)) (node (node (lf 88520954912905) (lf 17046741118) (lf 88520954912905) (lf 88520954912905)) (lf 65425170161703) (lf 1695823) (lf 8389500973)) (node (node (lf 106113677910169) (lf 16912621692) (lf 106113677910169) (lf 106113677910169)) (lf 4501284810151336230954) (lf 48934106505241) (lf 1007667))) (node (node (node (lf 79790579942186610048679940) (lf 140754603065566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 14630469704) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 6376005665)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 56630687883331) (lf 57731273269289)) (node (node (lf 120407194820755) (lf 1105992) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 1712209) (lf 7449960551)) (node (node (lf 29139809902627) (lf 138548666662936) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 1794139) (lf 8121147447))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 58826892337187) (lf 125358687682646) (lf 58826892337187) (lf 58826892337187)) (lf 292768064666468384) (lf 7181459491)) (node (node (lf 47832447049751) (lf 1187973) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 3837319124235667931144) (lf 136355080093924)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 522468140216131652) (lf 131407411994831)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 8389369947) (lf 141303956054201)))) (node (node (node (node (lf 1335429) (lf 563017031416119356) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 126456051843126) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 8523604059)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 139653412798566) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 61029808365639)) (node (node (lf 18143619768329) (lf 14630821978) (lf 18143619768329) (lf 18143619768329)) (lf 4279914870218672078868) (lf 5436448837) (lf 7315742821)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 14430036119) (lf 495455339618631728))) (node (node (node (lf 1351813) (lf 69826975227999) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 12885491776) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405495) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4353683833214512447510) (lf 6375989319) (lf 130307900350669)) (node (node (lf 864779649745617040) (lf 98966247473176) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559963) (lf 5973385241) (lf 8121131109))) (node (node (node (lf 684626317392527492) (lf 140203706269886) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104984289445) (lf 16643981384) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 51683221241888)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 127007486173379) (lf 66527500738633)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 5436448841) (lf 8523735143)) (node (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 122610379350219) (lf 7986798679))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421873) (lf 4280131071041755430980)) (node (node (lf 84023517546408279781031942) (lf 11275378728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 864788446778294416) (lf 58829979623499) (lf 136355080077480)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 1761367) (lf 140203773452495)) (node (node (lf 6641602578041397330052) (lf 12080283700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 6241820749) (lf 140754200232120)))) (node (node (node (node (lf 1597575) (lf 563013732344234044) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 6376054815)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 3984766962290204688420) (lf 138555109113976) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13624713411) (lf 4353927054535982596134)) (node (node (lf 3246879172297385738248) (lf 15436128358) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103366442524836) (lf 14832738507) (lf 68726792478821)) (node (node (lf 1318945) (lf 15302008932) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 5973401685) (lf 974965))) (node (node (node (lf 319495) (lf 572024230804963390) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 125357211287616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372719) (lf 1004422578034032798)) (node (node (lf 29138736029715) (lf 3309887) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 125357547602052) (lf 66527500755045)) (node (node (lf 7969822190145161560200) (lf 12080701492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 16040730831) (lf 139104127590605)) (node (node (lf 2885984291) (lf 10201137176) (lf 2885984291) (lf 2885984291)) (lf 104466222637210) (lf 8120901705) (lf 8389566549))) (node (node (node (lf 630801) (lf 141304224751809) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 14630469716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 6913040483)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 1035941177349128326) (lf 8121032745)) (node (node (lf 6241394717) (lf 15301927012) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 14027423888) (lf 8523735087)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311925) (lf 121510733373595) (lf 545000433883349080))) (node (node (node (lf 1302673) (lf 3326217) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 4280131069392286416932)) (node (node (lf 118208171548823) (lf 12214902838) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 120410416455883) (lf 4501501009324950700074)) (node (node (lf 4228128799) (lf 12080783412) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 423386749323493398) (lf 1076488969238724782)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 8389369885) (lf 8389615723)))) (node (node (node (node (lf 873787397950718084) (lf 139104127525053) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 117660227125306) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148527) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 1663171) (lf 4353927053985891008550)) (node (node (lf 119307280507029) (lf 16644087928) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 14832738501) (lf 8389501029)) (node (node (lf 4362346525) (lf 15704662122) (lf 4362346525) (lf 4362346525)) (lf 9150418326558640242840) (lf 5973401673) (lf 1007735))) (node (node (node (lf 1368199) (lf 141304358887647) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 138551351017536) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117023) (lf 6376104025)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 56629748359235) (lf 7047274569)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 14966972615) (lf 1067481769849749676)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 136903762043033) (lf 7852433461))) (node (node (node (lf 1679505) (lf 141304157634752) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 16643981396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260897) (lf 7181492323)) (node (node (lf 47830836387863) (lf 1089543) (lf 47830836387863) (lf 47830836387863)) (lf 4362477613) (lf 57729259987013) (lf 136904835916005)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 1794243) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 999920078253801626) (lf 545000433077911608))) (node (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 12885991488) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 531476438915268630) (lf 7449976913)) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 139103053766813) (lf 8523833435))))) (node (node (node (node (node (lf 286739) (lf 114248139091603012690067514) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 1062977070777794724)) (node (node (lf 7896026205551489900678) (lf 14362001413) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4279914871868140961828) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 10671579287) (lf 688145) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 122610110881943) (lf 7315529777))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 46734412161093) (lf 130857454854342)) (node (node (lf 119307817394325) (lf 1187847) (lf 119307817394325) (lf 119307817394325)) (lf 2287648496959042666518) (lf 5436465223) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 17046683665) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336165402) (lf 66526426882073) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 140754603065534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 15301640264) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 5973352481)) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 56630687948871) (lf 8121032805)) (node (node (lf 120409073901723) (lf 688135) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 5436465225) (lf 8523735147)) (node (node (lf 55528088969251) (lf 139648178307096) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 52233044189259) (lf 8523800679))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (lf 292768064398032928) (lf 1876069)) (node (node (lf 84022336846697872777953286) (lf 10200743941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766697) (lf 3837319128084159971336) (lf 1117020816129425576)) (node (node (lf 14832378013) (lf 17046683655) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 414379549934518292) (lf 131407411994799)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 6241869853) (lf 136904835801273)))) (node (node (node (node (lf 1597573) (lf 563017031415988284) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 128655075131446) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 6376087583)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 136355146301546) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 56631493189671)) (node (node (lf 31338296188951) (lf 15301640197) (lf 31338296188951) (lf 31338296188951)) (lf 4279914871868140847124) (lf 6241787981) (lf 8389501035)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 122609976533143) (lf 60480387940400))) (node (node (node (lf 1613957) (lf 69826438225983) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 12885590080) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405487) (lf 140202699579599)) (node (node (lf 1237139) (lf 3178809) (lf 1237139) (lf 1237139)) (lf 3288719399) (lf 97926681079912863791333380) (lf 130857387475110)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4353710855362368028694) (lf 7449862223) (lf 130307900350637)) (node (node (lf 864779649611399312) (lf 100065759117336) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399583387) (lf 66526426865737) (lf 8121131093))) (node (node (node (lf 756683911430455428) (lf 141304359002361) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160357) (lf 16912449608) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548590) (lf 51683221176352)) (node (node (lf 702645114753925252) (lf 3342703) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715651750) (lf 127008023044291) (lf 66527500738601)) (node (node (lf 1286173) (lf 14630469639) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 663629) (lf 7449927759)) (node (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 122610379350171) (lf 7986798647))) (node (node (node (lf 385041) (lf 3178761) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 139652339056726) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 4280131071041755430948)) (node (node (lf 87421443301523) (lf 12080021509) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 58829979639883) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 11274616849) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641405253634983526424) (lf 48934106488855) (lf 140203773452463)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 8389369941) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 8523604047)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139654620758136) (lf 11879686315) (lf 11879686315)) (lf 1614019) (lf 4058752127208773959718)) (node (node (lf 3246879176145877778440) (lf 15704342533) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103366442524820) (lf 15906480331) (lf 59930565189677)) (node (node (lf 2214846489) (lf 15435874321) (lf 2214846489) (lf 2214846489)) (lf 136901614182553) (lf 48934106603593) (lf 1007733))) (node (node (node (lf 581639) (lf 572024230268092478) (lf 581639) (lf 581639)) (node (lf 3837138962656239321096) (lf 126456722931776) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691372703) (lf 1144036915530088606)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 1026932878448541828) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 12214255623) (lf 32437539397651) (lf 32437539397651)) (lf 101717107859607) (lf 13893198023) (lf 139104127590573)) (node (node (lf 3422871587) (lf 10201235480) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 5973286937) (lf 8389566517))) (node (node (node (lf 9887797121271134814212) (lf 141304291885304) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 15301640276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 7181475939)) (node (node (lf 30238247673875) (lf 3342715) (lf 30238247673875) (lf 30238247673875)) (lf 4362477615) (lf 1035945575395639430) (lf 7047028777)) (node (node (lf 4093878293) (lf 15435874311) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 1794263) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 119858042454056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311917) (lf 14967070923) (lf 545000433883349048))) (node (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 136354072559706) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 4280131071041755185188)) (node (node (lf 118209782161559) (lf 12482723845) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 129206509478091) (lf 4501492001575335968810)) (node (node (lf 6375612447) (lf 12214255633) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 531476438982516758) (lf 1144045712696787118)) (node (node (lf 30239321546787) (lf 128654940913716) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472885) (lf 68725718556749) (lf 8389615707)))) (node (node (node (node (lf 1089541) (lf 140754468831452) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 119859250413626) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 1613893) (lf 131407277777095)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 15906480325) (lf 7315693645)) (node (node (lf 4362346521) (lf 16643981329) (lf 4362346521) (lf 4362346521)) (lf 9150449853405433495704) (lf 8120901719) (lf 974947))) (node (node (node (lf 1630343) (lf 141304358887615) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 139650862661696) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 6376104017)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 47834058006599) (lf 7047274537)) (node (node (lf 102814874558611) (lf 12885426183) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 16040714439) (lf 1135037413930401964)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 16644776150) (lf 8523817079))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 16912449620) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35737953509409) (lf 6913024067)) (node (node (lf 47832447000599) (lf 1106053) (lf 47832447000599) (lf 47832447000599)) (lf 4362477609) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 1794195) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 136350717116456) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 1810525) (lf 544999333566283832))) (node (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 128658162139236) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 129757943210180)) (node (node (lf 118209782210711) (lf 589829) (lf 118209782210711) (lf 118209782210711)) (lf 33538930286613) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 14967054551) (lf 7449976881)) (node (node (lf 56628540153895) (lf 102266795671606) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 138553297944780) (lf 8523833403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 6376087639)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 136354877866086) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 1892455)) (node (node (lf 7896026205551422750854) (lf 14362386518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4279914871868140961812) (lf 1053962173398212802) (lf 130857655943338)) (node (node (lf 12819095707) (lf 1187924) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 14967038151) (lf 60480388137040))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 55530505183301) (lf 130857454854310)) (node (node (lf 119307280490633) (lf 1187975) (lf 119307280490633) (lf 119307280490633)) (lf 4353710855362368127014) (lf 6376005711) (lf 110016824868412175078228012)) (node (node (lf 725166411895472272) (lf 17046839422) (lf 725166411895472272) (lf 725166411895472272)) (lf 4501275802401721630746) (lf 5973385289) (lf 549504033510670386))) (node (node (node (lf 79791760605864921497911300) (lf 140754602934462) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 15435874376) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 51683221241936)) (node (node (lf 99516071190675) (lf 3211625) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 98530627489893313900199942) (lf 7047258185)) (node (node (lf 120409073868947) (lf 1106004) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 663631) (lf 7449960527)) (node (node (lf 29140078338083) (lf 98967321215016) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504349) (lf 52233044189211) (lf 8523800663))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (lf 292766964886405152) (lf 57731139018789)) (node (node (lf 84023517438318590189256710) (lf 10201636888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 797232803100295312) (lf 3837319128084159954952) (lf 128108541542568)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 522468140216131604) (lf 140203773485263)) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 68725718605909) (lf 140754200363224)))) (node (node (node (node (lf 1204359) (lf 563017030879117372) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 6376054863)) (node (node (lf 663569) (lf 3277077) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 441393450110713923) (lf 61029808136231)) (node (node (lf 48930482233367) (lf 15301910628) (lf 48930482233367) (lf 48930482233367)) (lf 103916265447589) (lf 7315497029) (lf 7315742797)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 999917878962077846) (lf 60480119504944))) (node (node (node (lf 73735) (lf 572024230805094494) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 117660629778496) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405471) (lf 140202699579551)) (node (node (lf 1269907) (lf 3309885) (lf 1269907) (lf 1269907)) (lf 4228259887) (lf 125907840311491) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 11275395112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4353710854812276670486) (lf 14027448519) (lf 139104127639757)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 48933972287513) (lf 8121131061))) (node (node (node (lf 237585) (lf 141304359002305) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 17046683720) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548574) (lf 51682952740896)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 1450033) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 2214830101) (lf 14630838362) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 663625) (lf 7449927727)) (node (node (lf 55528894308389) (lf 11274879016) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 14832853195) (lf 7986667575))) (node (node (node (lf 647185) (lf 3211529) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 3984965149814424109092)) (node (node (lf 100615582834835) (lf 12080685108) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 1302559) (lf 11275477032) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 52232641372183) (lf 1144045712696983758)) (node (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 6241820701) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 141304224653501) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 12482838586) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 8523603999)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 4353900032388126785574)) (node (node (lf 3246879176145877762056) (lf 15704563818) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101167217803412) (lf 14027432133) (lf 68726792478797)) (node (node (lf 4362346527) (lf 15436226662) (lf 4362346527) (lf 4362346527)) (lf 7084382990303170461848) (lf 66526426882133) (lf 958563))) (node (node (node (lf 1122439) (lf 572022031244836926) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 128655746220096) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117047) (lf 1144036915530023070)) (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 1630279) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 12214919222) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 14966972619) (lf 1135037413930598604)) (node (node (lf 3615787041520735256611) (lf 117657945423896) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103366643761306) (lf 8120901657) (lf 7852564565))) (node (node (node (lf 1286289) (lf 141304291885248) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 15435874388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 6778806339)) (node (node (lf 47830433718291) (lf 57349) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 6241624093) (lf 15436144742) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 1761475) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 14967070875) (lf 545000433883217976))) (node (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 138553095848026) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 12483338298) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 4228112407) (lf 12215001142) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 531473140380385302) (lf 1144045712428351662)) (node (node (lf 56627600613411) (lf 136351522422836) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 68725718556701) (lf 8389615675)))) (node (node (node (node (lf 73733) (lf 140754468831420) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 125356808634426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 69825364418639)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 46734143692867) (lf 131407277777063)) (node (node (lf 119307280507017) (lf 16912523388) (lf 119307280507017) (lf 119307280507017)) (lf 31339772796951) (lf 15906611405) (lf 7315693613)) (node (node (lf 87045020344130017658339344) (lf 16644186232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405299277976) (lf 5973401625) (lf 974899))) (node (node (node (lf 1122313) (lf 141304358756543) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 688200) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 6376103969)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 93469629776035) (lf 128653061865496) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026797) (lf 14564376728) (lf 8121147495))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 17046683732) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 6913024035)) (node (node (lf 47830836371475) (lf 1187845) (lf 47830836371475) (lf 47830836371475)) (lf 91880723694654925561987088) (lf 48933703852103) (lf 136904835915945)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 119861130313874) (lf 110621361574202983892762670)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 6241869909) (lf 141303956185305))) (node (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 129757943210148)) (node (node (lf 6715326495144419672198) (lf 1089608) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638464533) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 14564384967) (lf 7449944145)) (node (node (lf 30239724199971) (lf 105565330604086) (lf 30239724199971) (lf 30239724199971)) (lf 7084401006900703232156) (lf 121510666272924) (lf 8255266907))))) (node (node (node (node (node (lf 1204357) (lf 563017031416119388) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 125356540198966) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 6376087631)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 57731273252903)) (node (node (lf 1253401) (lf 14630469637) (lf 1253401) (lf 1253401)) (lf 4279896855820162596884) (lf 1679437) (lf 1941613)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 14967038103) (lf 60480388137008))) (node (node (node (lf 1220741) (lf 69827243532351) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 139650460008506) (lf 22542605918217) (lf 22542605918217)) (lf 96114251522628260181950494) (lf 140202699612367)) (node (node (lf 1220755) (lf 3211569) (lf 1220755) (lf 1220755)) (lf 8707709976289488486564) (lf 55531042054213) (lf 127558852591782)) (node (node (lf 119307817394313) (lf 10200743943) (lf 119307817394313) (lf 119307817394313)) (lf 4353710855362368126998) (lf 7449747535) (lf 139104127639781)) (node (node (lf 864779649745649808) (lf 92369177608216) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559979) (lf 8120901717) (lf 8389599349))) (node (node (node (lf 6198790635083801870468) (lf 1153061708313116862) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 15704342600) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833759) (lf 423388948413939744)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 98531217785703672605851654) (lf 7047258153)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 5436448841) (lf 7449960495)) (node (node (lf 55528894275619) (lf 100066832859176) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 14967087323) (lf 8523800631))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 59930162274341)) (node (node (lf 84023517546404981246148614) (lf 11274616837) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 864788446912544912) (lf 1663051) (lf 136355080093864)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 522465940991410196) (lf 140203773485231)) (node (node (lf 125906229502117) (lf 12080185396) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 51133398294557) (lf 140754200363192)))) (node (node (node (node (lf 1335431) (lf 4612235521360850026556) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 138550679928886) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 8523604055)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 4353927054535982596166)) (node (node (lf 3246879176145877778452) (lf 15435874309) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103915996881045) (lf 13758980293) (lf 7315742765)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 1777753) (lf 59380607877168))) (node (node (node (lf 188423) (lf 572024230805094462) (lf 188423) (lf 188423)) (node (lf 31338833158153) (lf 119859653066816) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117051) (lf 1144036915530088654)) (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 112163408068740) (lf 7047274597)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 14966989007) (lf 139104127639725)) (node (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 104466222637226) (lf 66526426865689) (lf 8389566565))) (node (node (node (lf 368657) (lf 141304358969537) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 14362001492) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751483038) (lf 50583441113120)) (node (node (lf 810733705035423876) (lf 3187075) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737416622121) (lf 963883583311200390) (lf 8121032777)) (node (node (lf 4093911069) (lf 15301640199) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 14027440272) (lf 8523735119)) (node (node (lf 55528894341157) (lf 11274977320) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 14832853147) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 4280113054993776934948)) (node (node (lf 100615985504407) (lf 12214255621) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 12175328519692063703115) (lf 4501501009324950700106)) (node (node (lf 2214846487) (lf 12080021521) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 531476438982516806) (lf 1144045712696983726)) (node (node (lf 8412526040113757855876) (lf 125356405981236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138605) (lf 8389369933) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 141304224522429) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 12482936890) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 52232909938767)) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 1630403) (lf 4353927054535982366758)) (node (node (lf 84122774184073) (lf 16643981317) (lf 84122774184073) (lf 84122774184073)) (lf 103366241058964) (lf 15906513101) (lf 68726792478765)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 9150449853405433594024) (lf 48934106603545) (lf 958515))) (node (node (node (lf 1237127) (lf 4686022498755334094910) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 136352327729216) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117039) (lf 1144036915261587614)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 47833655337027) (lf 8121032807)) (node (node (lf 102815008792731) (lf 12482723847) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 16040714443) (lf 1135037413930598572)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 66526426767385) (lf 7852564533))) (node (node (node (lf 1417361) (lf 141304291852480) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 15704342612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260921) (lf 6778806307)) (node (node (lf 30238650343447) (lf 1105925) (lf 30238650343447) (lf 30238650343447)) (lf 3288703017) (lf 48933166964805) (lf 108807751456828358694338600)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 1761427) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 126455112319016) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 14698504347) (lf 4464643554372395663416))) (node (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 139652607492186) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 130307766132901)) (node (node (lf 118208171532435) (lf 12885426181) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 4353854988144777674774) (lf 7449976937)) (node (node (lf 30239724216359) (lf 138550545711156) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 139103053766861) (lf 8523833451)))) (node (node (node (node (lf 172037) (lf 140754468700348) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 126456320278586) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705567) (lf 69825364418591)) (node (node (lf 3422740499) (lf 3227941) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 46734412128323) (lf 128108608413863)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 30239992635415) (lf 8707854109071898132676) (lf 8389501005)) (node (node (lf 88521357631641) (lf 16912449553) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 66526426882121) (lf 1007715))) (node (node (node (lf 40134926082057) (lf 140203773386943) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 14362001480) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866551) (lf 6376071201)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 102815008776339) (lf 589831) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 16644776088) (lf 8121147479))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 58827026571307) (lf 119861129461846) (lf 58827026571307) (lf 58827026571307)) (lf 292768064666533920) (lf 7181459523)) (node (node (lf 47832446984211) (lf 1089553) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 3837319128084159971396) (lf 136904835899561)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 125906229436579) (lf 139649252048936) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 6241869901) (lf 141303956185273))) (node (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 138553766936676) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 127558718357668)) (node (node (lf 7895918115861830975622) (lf 688133) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661720085) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 12819112095) (lf 589841) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 14564384919) (lf 7449944113)) (node (node (lf 56628003266595) (lf 12214403126) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 138553297944732) (lf 8255266875))))))
set_option maxRecDepth 524288 in
private def p2477929 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e843c98021003e2d0c47b867311d60d64183467391ae006c5b98b2906e62dfc48d884b123e1fec3fc88f3120e0fa418881b715e1042e5b480db11de2e640688b95021619cc1a08021003e2f84475835911ee21445dd891b11e61ecc5e4c2ed17912fd62a6864c97c32fe45b98b29080a2fd41a0810706c6239c108890f080a2fec48d884b17c12fee20287dd11ba235c00d8bfb11e60f0402488fb097e008c00e846109c20b34359825b03ca242a5fdc405087e2f825fcc3410fd61ab45fc88eb06b20d7447b88e710a21b7436f891b121e242c3d98b4497f30d043f58b73165210145df88e706c62fd647b884f17c32e2c48f4bbf8dba2efa5cacb9901a22da406d88ef172a2f8447b83790fce1ab4011801d16a12f9e2028b8a972b23bc5ca819b11ee214442783791236247c5dd87c50c1e23cc5fa8be711d52fd60108b218f662c825f3c84f123e2d6c5d1c40510612da64818b9901a22f9c5d18b6911ee23fc1a087e70d5a2fd4475835d0f72239c5b686df17ef243c5a2890a97eb2da447b88ff0046007c2b185db0bd62f6c48d4b6991fe0d041a6836311de239c5b487e7121e1ab436f890b0f6a2d125f4c023003e2fa25f9c90f17e3008c00e854d17df1ae42724ba38046007c5d188d700360d341ac836311de23ac4738b2917db08245624be797322f9c47f8be111ee2dee011801f0ac6008400f85db0bd6246c40f83b907e62dea5f5c48f09a12fa64288ba112352f9e5cc8023003e2f8c5d1c8f710a22e8c48d47598f861d625f2c3730fd52f8e5cc8be1803e00740cd811497bf0fa44104bdd828a0eda5edc3f3103d1d663ac882c97b31f0c5ebc74910592f5616d823297a70f4422f4bd185b6118a5e7c60f10692d2e47587a100421e4c5a54bcd8c2620d25a2c02300422d125e5c43516b52f261e3830897870d041ac836311d6239c59482110fce2efe48787c9178519ce5df867311ed2f1e3a48bc58ca21a3a5e1c6ad03e2084436f890f11f6242c25f8bc18ca21a52339c3410ce623ac1ae87838f06239a596cb6511fd1e0e5e087e68ce7008c010801d165207c43f386ad1782239c1198b2d121e1b6447d890b09ca1e0c336c66d0f2a19ca596c023003a2cb25e0c6ad004600745b68b2d121d2efe1a08023003a0d641b188eb11ce2ca410887e7121e1ab45964bbd8c1e20c25ddc42906712ee610886a496eb008c010801d16520dcc0f887e70d5a08d45ba88fa976f10fc1d84bb585b608e25d9c62b17631da44204baf8d7a23ea5d6c21116a92eae162808297531ee458c4ba786e61fa2293c52710592e961c287e8974723fc5d0c5eb0ac52e7e3a4882e973b0ee422f4b9b85e60c925ccc5b311f52e5e3018830972b007c00e811497271f045c4452b906214ac4174b918f5a1f525c7c91f0ff623ca5c6c3e307612e2e30787c510612e263d387d4970f0ce45c2c47507612e0e3a7882c97030fcc1b6847e96ff1fd43f788f3087e247a5bec3e907612dee18088ea96f31efc3ea4b778c3220c25bac4e111ce12fc108890e96e70dcc19c4b718782202a5b7c73300cd2db636e8b6b871e1f9a5b4c37d16cf084419d4b658046007c2b34b63870a1f9a5b0c2eb060d2d7e2178ada96bb18244184b5b86da0ce25acc1e506212d5e1fa806696ab0dbc19d4b5390a21fa25a1c84f10a22d0a5a8c8fb169f15342724b4d80422d2e00f830696930e243f54b478bc2202a5a2c6510cdd2d0e48f87ef12352d064288b3f86f21f9a185c7b9060d0c06180879706152cf63ce83069677213440d4b3990a22cde1bc87e8966b1b643f24b338e4e2072598c4c30ade14ac3474b2f896a15ba596c8fb097e138230bc7c90c2e130c2b74b2b87e61212594c37306752c9e4268b2587e62072591c7ad0fad2c8617683c706052c7e28c8066963b1ed4253866e963719443354b198ffa1e92583c511160d2c5e33f867d0a3612ba585c53b16152c563b5853b01052c4e13d870496231eac3e84b0f84161b743534b0d8f7620ba585c2c901052b563d98ad4961307ec3484b078a26206a135c26b07652c1638486689607038406f8b018402080c568cad100092bfe057856495fb110c316884895f7036c1934af983f60c9257bc0db0ae52bd637b883910392bce340867b0dbe07a2570c005039e2b82578c55b0ab20062577c5f700cd2bb61f68adc95d71bfc38282a50a26019a440c88110eb014c430c86110e92ba63a0869095cf217405b885b90b60012572c4ff0e052b8e0028ae180a6216c467887295bf212c4204add8e5e1cb40334adb87ba0ec256cc7c7083620ba56bc71915ab0f444044ad38f921a3a568c06f10be23444404acf910201ba566c2f30f492b2e24886fc95931f04563c6b70fa11f6e3ed87910fb12b162aa855700312b0e10586a695831adc3de87d2957f08443534abd8f521b0c3e94abb8f561f5255cc1d706292ade55b8a330d6e1f443d58a2a956f2adc1a78a090d6e1f443d58a00956f1f6455ac6b715671b3c5224ab183ca19fa557c6b713e12a965528aa2954f0d6c4fe4aa5954a2a9c0f28aad93fa2aae1b289c695531adc52a4aa7954a0d4c1a781e513952a961a0831115472a844fe835b13c12a861a4834f13c92a7e54e8a7d0d5e2a1254ec6c30d6e29e254cca991537169c2cd8a4e953329642c88a66952f1f443d487ab14a5) (ReplayFast.packedGroup 6 0x213c4d287090e861e142a68980845b26640df8653189226746408c8f12da07344b8888912f21ffc04980910fba121424183f3080a26843888981045a1d0c4d2843512ea0bcc1178325044a3222117c58f045e26142538b4e845b1014649822d12ea10d441789a4845b0bcc192822d0f0d32561798326992708943c34c8f8126023c128825b03e21ab436e8ae91329320664089990ca61c246474c9186e60c42647c791191b31b43344c8b85b632262a6878e990f024c047837d04b53206362898098f31ea43de8c809893163c624897d0f5206fc6438c79132a320635887d098f31ea463c87d706820d3c1b28c8112e931e63d48093011e1ab43658c7912d9321e6418c858d861f6a641c7c112ea1ef44ca834106ca32064b68c7f8126023c108825098f7101420d848107c625e263ac7530d2131260df8c49131231ec4b681cd0d9631d44b887bb0f8226944ba8bcb01e625a463ec3690fb531ee049808f18f61ef43e0899512ea08441ba825098f71ea4049808f0fa21ab463cc25b18ef0d043ea4c498f52024c04787bf18ea25b43e886ad1892096a63ac7a90d961f42639c7f10e222022638c92311ba021405980bb15c531be3ff8acc98db2604253898498d71ea432987090d8619a242fc8d110bd2206440806e98d312d42ba4c6781b60ca2632c54d0f09318e175832698c31fdc3a984131619317e0ca841108c530e6049809106b60d2461c897c817302e41824c5d817a159a62dc19b0c9931661dd845e98af1ef43eb4c558bba1582439c87300a5314e0e68b1c98a30d243c14c4f812602441a0834908f610a44ba4c4d8772202a625c3c7101531261a08b78988f10bc2404c4584b208444ba4c43817a1592620c6c9186130fe1b387d4987b10141d7485d86c21f5242dc85d10b530ee25f856e987325d461bc435090530d605e830498671c2c4034c31894e19a2610c4991842173440d4c2f881a20ca616c79d0f2230ae05e81cd06ba0c1a460c8cf118112ce248850f09650cce0db8333062930a63f7880a984f084412c4b5787ee2d5a612c375066d308e53e86c5149130865838500983f210442284391615307628c84ae983714642594c19983227343638a4298331b4c36289d4982f29843578a629827303c39887331825305633f890c98272bbc0338c1187ee207a607c81b103a0fd45774c0d86ba00fc08a4c0b9816291436689d698171acc35a89cc95df17e45774c09886a2112603c3f3062530161b287da9807101c22f4c018ff220c25ffc7ad06b62de25fec7f917292fde104833a97e71ef45f8c6bd0fa12fa63fd883097c71c1c33d4bd58e7e20b25e4c6bd0fa52f0e2c787da977f07c43554baf842e0cea5d0c7c10fa52e6625a86aa971f1b543ed4b6183e20c925a8c41b17152cb6150806691df163c3ea48d78d961f4a46ac413105d22be36887d291570e2c3f3410b8e9220d2073c0e70f26008c00f88ff11f616942b340e7922e2d840738341004600743f387e90d5a163c5a840e796c2245c073810b11fe1ed448586d911f6243c2d28bf082170d0408588e301a21fac2dc88ff12061ee43d888eb1236212c428891f11ee2e845c540e796c2245c073834101a2008400f88ab115e23dc428891b11aa23bc5dd8bc911e523561a28b8f11cd22be3568357115d22ae1a08b2c86d716e43f540e791d62d8448b80e706d60d0459686ad01a2008400e8b9911de2ca40f88bbf17aa239a073c91701ce0dae47b88fb11fe16945f440e7922e2d841a088eb165a042c068800111aa11545cc88ef01ce2dcc447885d11560dac11187dd0216238c06888dd11ae006c025812f025a057c0bf81a697331ab41a588af915e239a596cb2d0fd52dee209832496c3245c5bd88eb16c21ee447f4b6197322d82596c58f16592e665f98b2c96c3245c08588e3120616e45b08b99004600743f586ad16a12d8608588e316f623ac010801f06fe2d844774b958f8e2f0a5bdc10b11c60e2c5fb8b9517c62dec47f88f70f6a242c3f386df0db2239c5d7890e97f7104c5c54b9597ee1e445ca80d111fe1ec448d884b10a2247c47b860f174220c25fcc38b0fd52dee5bd88fe97ef2cb45ca8bf38b3223ea5f1c58f17c30e2c3f44bc3882620c25d7c021003a1aec5da4b958216238c1c589030b721fac5cc8b9511fe1ed448586d917e623ea5d0c40508262dcc4774b959732240c08588e3071616e43f48b9511ee214448d8b4311fd2e56481810b11c60e2c2dc8b950fd52e6647f85a511f52e563568021003a2e3c5da88e6971f1ab4457c6df0dba2fda212c06f084a221446488ae96eb10344184b3d8f7e196435b87d9897e1a3a085c10b122e2e643ec83610f5a2da4010801f16792da61b08b908fb3042c48b87d90f5623fa3ecc10b122e1f644778b7511ee03444758b5b086a247c1b6833b17322da41b488e70422243c5d78b7f8f761f425b4c10b122e1f644778b7511ee03444758b5b086a2da448f4b758216245c1b38be296d32e64293c7bb0fa9149629285268fb3042c48b8b990fb12d2e35b87da8fb30d543e087d90d9e23ea5a1c023003e2e82444c3dd062121a636787da8f071f043ea467380de21a4444410b973203445b480db11de042c3398b4311d62d2c1a0835906ba1e0c47b4b4b91de2d2c5a1c67316e60dcc5ba8bc311ee2eec21a8b8e8ce7)) (q (ReplayFast.packedGroup 6 0x34342ed8e05109637dc659897d1656352c4b889750f72310c4b4839113021f9c2a684bf19d21ae44c886df12da37560fd869699d31abc6ea4cb3845a26546ef89850b221f246748d5d1bbe183422a8d0d045a2654702884b1bee26147038981109621142c887c91246021402b805511ba153425f86b91966137c2ba86971322127406881f116061c9c4ba881d087e2ca41fe4e07932a1f24039807513321dc43a08adf134a1fdc6404e05930a377c2c8822d132a2694672c60f19c9380e1758afa9c031fbc6404dff8fde201a6fec2db0f1d37ee25f89809bf31abc3344df78e7e1d2442089a4845b08b46f8cddf0bb626444c287b50b2236f66608980845b37c4116805500b218046de88e100b21c9c33d8559095d37d633d859119cd37ce3d88d429be3260436c89911bbe176c4c28def8b3236326f6c9a50c1e341a116c999045a1ab436c89911302194c38489851bd71ed46184d5b8b3a338a116c999045a356c6ae4de98f62201a6adcddf1bd21f92116c0591ab6377c4cc822d1bd3212c6f3c9a5196b183c3a187f70f8a20b2116cddf130a08b42b487e7196a1ee44b88de1871616f265acddf130a08b465a89910fce163c2b48de1103a1c1c2de8391072626046f2c97d12da378e3698c8a9bc326142ed881919ce19ea65ac7b5196908b636c89910f6a08b26efcdbd1bbb154c4c44ddb8336117a6ecc7fb15b1375e2a685a51bab129c26f4dd3909e1fa26e8c3950fd5373e3f78d3a9b9b25a46e5c0f312e937263fb882e958f1ef45634dc78ebe21026e2c7bd0fa1370e3288dc18e3230c26dfc38d08f536f602a80590bf936ee4c08db98b621f6a6dbc5b10fa132b61f4844898f7024c048840518f632b42414c7b8126024463d4db585b611926d9c6af0f862f1a6d8c5991a0936be3048c009b5b101419b4dab8db21a926d4c5b70fb5369e3a48b0c9b4b18142cd856e9af716646bd4da3897e36862a684de998b12642804c2180ae015403a884b103a1fa44228467198a0ff41d38c210e05367e039807510261c9c59a87709b3b1b3c2d58b109b371fe46ca4d998ff220b26cbc7bb1b2b18244164d9383ca364636d867e9b1f10344174d8d8f6a3302659c7b510821cfc65989951b171f2425f86af178932ce3af8cb29657024c04883851655362600980170ab9361e329866a9b0b1b6c33d4d83864e2c0c1924cf1868230e467889709107220c0374d81897e15d26bfc6cf0fa135f620288369af718146824d798ea620b26bbc41b106135d63d4866a988b0da4622896c9ae721346044d718f9a15ca6b7c6050ae535b61dc88109ad71c2c3f88ca49ad31c1c6b3c3d10f6620426b2c7a71ac71fc46194d61954a1f4a6afc5a70fa9357602c8d5b80aa18026acc7f11015355e0df866a9aab16644c04d538fe6202a6a8c7191021353e3f988069a9b335c4b44d4b909e024c048843506f2120a625c7f5189535261a78b9296e31fd45b84d478fea0f1c4074d45839a08d26a1c719100d350638388069a7f1ebc6584d3d885225e269dc3d11a731ecc4054d378b66341269ac091011e03cc699c37f025d34c636e896c986f024c048884d186d34be3a08d2d8cb21a3a695c54d0b621912694c2ed07760c0a693c2eb060534960fd82309a4716cc3274d21880a1e1c68fc73f108534760f286e69a3716c44c04c3f8b6a30fa68cc7b7039a2c6a68bc1cd0cdd34562dc8be09a27169c5884d0d930a180c2ed8d0c99731fdc65c4d118e921f0c3fb882c9a1f1b643ba4d0d9a0e2602563c7ab0b4e2b1a685c5a919c5342605e83069a0f1694682c54d0c89340e05e85ad094e158a680c2eb0f4933fe3da8cfd839a0c0a67dc2db08b933e6253866c99ef07343364cf58ca21e92679c0f312d133c6049809106820d3c595897c99df1eac2d78c3e99db015447080f301f2032a675c1290b7908b6356822c99d330ec4c04ce789361582672cce11301338e0cd864899c31f2461d4cdf8122023c1a08367025e25a266ec1cd060d336e2c9856499b300fc0e68bb499af1f3457b4cd58d5a1b644ca81fb19a70b6c11b4cd18b22310a667c5950f7e15ca663c597198d33360568148999701c449280ab01fd332602a88e1014e0332663c7b9188533163f4846700e601c41f48ba70891330e16d87869983129c2b04cbf8e7e1a3a65ec093011e0df46134cbb8bb6159265cc743105932de2ad8146996b32cc4c0422d933208b4658c653196132ce4cc822d0ca61b14658c7090cd532be39f8840995b0de44ba4cab86fa0cea654c5eb100d329e1c487e6994b1ebc4034c458126023c1a083551889328e10b86aa9943085c3534c9f83362fd264ec5dd0ac9326e2068b5c98831ea46204c97881a2e2a647c7530d1d3206307882c98e71ebc6394c498bd61592116c99918922674640822d0ca606fc647896d039a25c42c78c97015e26144c087b51933129c2b34c97837e0c52649c4b50d4d31b66448980845f066c087422d933231244ce8c81045a25f41178971071625a41c4896d0b1e31b44c08ba98d9a2d3e01f8b4e845f1f8c3f08341037e194c049808f039a25b41be839304aa25d44b481f105d60ca419280db080a104c4c489a5130a21143118ba9131908b6624899d045a0e3c1c2896d039a25c2116cc81189226740df89990ca6323c4b686c7133231244ce822d0fce) (ReplayFast.packedGroup 6 0x3a264288a5b109e2974562838f17da28043e386ad0fd63afc4c28ee5071e16e47444c9383e2324a65fcac5197e28f477b8a5516da3be63678a589def1ae45624ef58c3220b274dc38f1d0932fe5628cbf08ee3a6c5628a551dc71ae451e4cbf958a32fc7714e7386820d247394ef38b6a2da2778c61914a139d60f1867c997f2b14356898512020e3c427885114ba296c65f87ef147a1ae43628a5514a639d41dc83e107be019c7758eef9d96295a772ce01149d3afe5628ee51d7e3b8a776c15708fd3ba62da87d49dcb1cfc5628ee908ee3b9452e874914aa3a6e356894512021a943518ea7047628f43628a531d36123c33f4ee9958a1ddc77483b907ba0f8c4f48a5b0f663b9475d8a5c9dd71ca437e850f0cf53ba639f8ee514ba1d2452a8ac51cea3b8a773c15d076139d656286ad128a2614480838f08f61a943518ea7041e1fac74d84cb099239d2772cac5109e3b8e52c86cf14793b860c383b09dbf1c1c3c34ed584e60eba43fc87f00dd3b4614c827e958b2fb45008ac514b21f0451e8ed51da134b625f8d2c9da32b1452c8e771da13b760c8864e9db717c41ec880a85670ad415983249db3108c76bc61510613b561c68381136627a42db8b6890f7014c461887a9da718642b74ed197da28043e08ecf9b6e28f2766c7f11d971c2c4044ec78bc2294274ec9b300920d1c74e4e75810606842de4cbf8f5e1ecc73a4bc78936137a5b5c2cd04b52b165628ec716d52b167638bed14022b1452787cd147a1b7c36e8a5314aa12fc65f8bc714b932fe25f86510f9a32fc4214ec797da28045628a4f0f9a213c4288a5d14b638044278a5d158a293c51e8bed14021f3439f874914aa1b7435184b51d8d3a8e17587cd01b63a8a763c84f14ba3b0630785990add3a6e00c80ad07612b164c28901147a2b1474d838f1d8e296c7428a530a9a3b02763c3e3103a207c23e847f053e14740b180669d8716e43f44e9b958a0e3c51e8bed1402214452d854d1d8627a43d98ec70b721f744d983471d353b263048cb89d3725144c2890100922fb450089e905d63b241dc84771d353b264c28a3d0a9a3a24166878c9d8f3b045298ec58dbe1faa761c85114b60e3c7388a531d831c643c24ac5958a3afe39f884314ba1d2475ecb6d14a92b1639f89451202213c52e874914aa1b74352820b15893a0e1dc8e829d771fbc4044eb98ca2294a42fc85f0009229e2f08d6290c30b740298861114d22de46688b69d6f0ab415583249d6b09e41d74eb3815e0c12758c7070e32296c757c3e310393ab63848a569d5702940ac80cc9d5306e40f64ea783760eba752c27f075d3a8e1a383289d431fcc74fc5e1100d3a761758e9b84b606fc1814e9981b626ca74bccb914ad3a561dc88089d270a541d74e918e7e1a8a561cac315893a3e3e582010cba1a42746cac51d1709ec1d74e89876239f423d4e8787ba11fa740c623109139fe1a487d29cfb05ec0ab81a497e3167c5f84e7b95321f42732c88913d12fb61ba83370422295473d8a591cfe2fb47428a530d6628f25f6cbed149e0dd419b821114aa26144a28bbb041a39ec52c8e7d14ba1f0c7324e7f97da293c1ba8bbb1cf629644c28945066e083473e8a5d042229547408e7f1d0b1b7c3f34e7f86ea2eec19b81f10422295473d8a59130a25141068e7d1cfe2972741c71910113a063e183751cc92fb64a2890106ea2fb419b4e7f9cce294a73ec84f1cf939ee1ba8bbb0f9e39ec54c80f30b6a26ca73ec843108a14f40c580829cf70dd473b8337042239e652a8dc58d6e371273bc7a90f5a39d65298e7393d239c60f288889cdf034419e4e6d876e0ebc0ad8aea9cd70f7423d47378e4e1bfa39ac73500ca1cda734c35b069228ac2148a009177233c45d4e678ca21f0c3a486909ccb21444278a5b14ba1fbc7008b8b0e92101452a8e6384220cda730c6c719852b6656c882f1cbf10344fe4e5d9cba1f1c3e68a6a9cbb280c3e28a109cb71efc3e08a029cb32a243e28a629caf085c19f444d80c6018439c444b889a01f42254e558c3e20c2729c0db0b4215d2666c3af076a10f46664e51887a2c2a727c2c304fd33be3dd8cee9c9b11d423683369c97018c03283fc9c9306342274e478a9a1d0435c870b0f0939162c885609c870c5418881650195390621980ef067138fe3e58e3d8cb21e9271dca21078228d258bcb17005619fa71cc651186132b61f98cac9c6f19643484e35880e0c9226bc4d709aa1912719c4a7148138c60df82349c5f076433e4e2d894e1774715c7b50ac138a61798e278f962be2712c03f09c1388e6f58a44975700e45d54e21942e285470fc5a51981387617682eb13f5386e3dc87b714a53866223862d1089385e4ae80829c2b176424c85029c2719443298a829c231f346374e0f839a19aa43fc8cf10fd383617687a49c1712442814e09897e381e3028cb29c0b16545884dfb909221046fbc42f10b137b63d487d09bbf1b0c4ce4d9f930a35763df8d129a1b01bc071888511922252678c2ed060530de426834119e230dc4ba4ce581a215d2610c43f067d08b611689951842377c6ae8d0d13221abc32889850f9233944d2884b1bee37ec3474ce58b223392659c7c90add30866ef89850bb626046f68cb31aba08b4686807300ea2b7c3b88d9f184132ce6ef8d5d130a164411689950f92))) (q (q (ReplayFast.packedGroup 6 0x1b1c3688a7c8097023c0254f17809604c278acf15138e0d344d34f1586c60d2c4d54f138e161c6453d4f11923226740334f0f8b6a26e2786c9b701b62812785c0f906713c263f987f514353c1e2cd85b513693c162cd80189e071fd462588070e3227ba780ca670b3a26fa77fc03b00721aaa77dc6fd17e21cf2754ca0d124a06ec19b496183722582738c9a906fe278271cc1cd1641370e18a8313054207aa67ec2ed06ae33f2624c407069611725f8c6fd05321c125c6c7cb12b925960cd836308c9258614a81e892bb0bcc203834b15f125661a581fb046e010c4aac59d19ad25460e58b1a929b1ed477d49498f7a2fc24a2c7b51c7125062c88c4892731ec46e149358b26338200cc905003124c64808938925b23e449a492991e224c248ec91d1259249648c89289213248449248d3922a234a468c8fd11a1233e47688ce919b239446648c992222322461c90d118522ce47488b2914b23d445248a192122282470c4291719020e4708082913f238444f4035804a00d249ec0291d51236e15b8e70809700940254047804a011a024c0250091010e04380428083021c0204045810e0112021c02d008501060168040808b00b4022408391b6020a008c0110105003e0078082801b003404140199292006249cc945003124d649e8018926324d400c492d92c20062494c95d003124964b2801891a7256400c48d192820062467c9310031233649480189193255400c48c392a20062459c92d0031229649c80189143253400c489f924a006203cc079003101de03b8018807700ec00c40398072006201ac035003101ee03d8018806f00dc00c40539166014a002c8b3000921c6459887080df230c0374879919221e2433c8c910cd2196464886490c723344314893919a227a447c8cd112521be466886e911723444454887919e2292442c8cf114121f6467888e9007234c401406f910e01ba43cc88500dd014e43e805290ef21dc029486790f2014a002c86700092196432800490c7218c0024d838f96360a77ec7cb0d2d3bee3298b189df31f242ba4ca58e32329271cc6b31c7133561a58cd498931ec46244b318f922cc2581c02f16052c060188b009b871ae46e14c1f8076307a56bc7af15ad3b663e38ed89def1ecc76d4e538f9a394a700c7c51c0130be3fd8c2e96a31fec5a84b3d8e822cf25c3c43f170d3b963dd87d29ccf1abc7334e5180763942767c3771c81312e3d98c4a9a331ad468c4c39868230e25ffc59b17fd2c5601d8b1481cb00bc072419d81120672061c01f01850b7604582dc83a300840e841d38042074a074c02f01d1038e01780e2840b00c410244c580661312263c033098d12ae01184aa808700740214041803a0102022c01d0089030600f80c09d831fbc56a4ea9852a3aa275fc8511d5d3ac61c288889ce3024c7584d35870239c2595c851165532f62dc8d3497d700ec5f54c1d8056307260dc6dd1979153e0158c1a812b02542a744cf8076133a269c03b09a5134601d84d0896300ac258404b806a012a2a8c0950aa1032e01380ca819b009c06642e581260b92174c09305d106a604881a8808f00d402341ab812206aa024c0350091069604881a4961700ec58540fd806e03f207fc03701fd040e01b8102820300dc080421f8072087a10dc0390435041601b8104895f00ac25740cf804e033a173c09305cd07be01481ee834f02440d342218072088210ec039043907b601481ec83d700a40f541e9805207a273ec0911cf93aae0138eaa9c17143c70544b3805612ca758c29305cd3a76394867c9d13066c1ac845e9cef05a43008e7380ca100a734c6c30fa132fe27e8702979310144174af1899a1aaa561cbc9158610a4500842f14ba1f1c4a28985085610b40418cbf080a2514480882f1b921fe452b8a510ec22bc265fc7c7128a240439f874314ae2bc452887f9197d2bc627e8b1315e1399627e86fc997f10145c58831149e18247444bc994aa32fc52c8aa917920d041c689b30b6a1f6a5e4ca55197e29645548ac3179239dc7398a530ca23ac43358ac1037e39a47324e739cee2b0c2178a5d085228047398e9c997f28f45e4838f1d0a294c5618eb10d5e10bc52e874918c92f26561846f197e296473b8bc9085e25144c2842b085a020c2148a01080a3afc36d8e711ce627a41758a5914ba1f1c76084cd147a2a646bf4ec18f8e2d843534ebf94a632fc52c86c3158611bc73b8429140210bc52e87c71d9d3af627e87610df932fe561842f14ba214452d842914021f1c3f78bc90dba25144c2842b085a020c2028a3d105e3a4425a84cd1d82293a5f6cb8b149d2f26561846f085228042178a5d0f8e29545f68a591cee32fc5298e73179228f274ec7c715521f4a744c55314a136de27e853e997f29545f68a59158611bc73b8429140210bc52e8a3d0d621f1c6db4bed94aa2b0c2148a01085e29743e3840510a2296c3a48ac58fde20ba561cac50d5a2fb45008945130a240475f8cbf147a3bdc52a8e8905c21b3c3628a5914a60e3c742847710a2213c52d8a5d0f8e2b0c7724e8d891e1a9a561cac300fe3a343b94ac3810614ec5614e89947a2b1477c8e89147a3bdc75e4e89947a2b1477c8a3d158a1b145298ebf0d5a2fb4500838f10a2213c7388a5b14ba27a43d987c71d120ee477287eb128a261448085b91d39) (ReplayFast.packedGroup 6 0x2f5c36c8a551f9e3f5e2ee8d069fab1b645eb8a869fa71b645448c3b14993f4616d835708b93f3e36c8a449f9b0d1457c4fcb88360c9a7e4c53b099d3f1e2b784b517aa3f1636c86a29f8732e44ec40e78c5e0e7c0734fc185a21e327dfccb914f53ef620f841d11013eee67e8a2e9f733cac5074fb78fd20de41bf89ae9f6b0dfc3f44fb1997227ca7d7c0d106713e9e5c58a949eef217c44880e29ea706442414e218a9a138a4c6ccfd1475135e04680890c9907ce32987a482132b745ab881c81cf04242028e2101ce287450d8a190c0a285c2c885dd0ade285426b8e2a81cf039c63b867103e62a647c28fa70c0a299c7b889d08ce329843028a6c83e73e147d8867105da101430289071296262c4e98a75039a07ca073c0e710021ffc52889d313da29d452f8a710b223d4c56f82c90ebe1d9453785270872111c5178b8d1409149e4c68011001a003c45040e78a4e2a640738a7d13aa3dc44f740e79532039c4e789e91ee22962073c0e714ce27447b889ea81cf039c4e28f7713e9039e0738fa793a63d4e7b88a7281cf0bb43d280e71ea62102073cf7101cd149e2938fa714a616445304fa78b1e3ec44e78a4f13d216744d987e9072233f451545278a4e294c4f78a611f4e29b27d5c4ab000b001445c4fa785da15bc3d285dd0c8a253c48588bb8916148c2b28561016e135428488ba8a4f149c4f48a5b05da2b7c3d286510ca629543af8a568a4f149c338cfab14bd149e2028527120e252c4c589d313da29d40e682ed03e72b7c7d38cfd0ce228bc2b08435094207cc5024fa78ca2194c537875f14e1149e2938f8b8bba158425389e69ea7194432989d70ebe27620f9c345064a07cc7c546718bb6206c40f8707077219c42af83089c433cbc7d38f831c4220c47a94fa79e5e289c7b688309c433cbc7c18e2110622972710cf831e5e38844188a6a9c433e0c710883114ed38867108831150138862c88527106227e2293c7cf01cd042629388450212287450b8a1b0bba3882084c1091f5a3ebc7d38fb394ba1f145274fa79f4e3ec62c885a5147d3ebe53b87c514bd3eb654087c514c13e9e7d38fab8bba3ea62b084a7147d3e9e3e285dd0ac23e962538a4c9f3b0dfc3f341099f063cbc08489f913da27a44f585910bba25bc49785730c9220c4795816f083a10344f08f811f3a27927c1c7fb100229da084cf2f0212297452989cf149e33f45158f830b1e16747cc89b29f47206c40f83f715b93e0e2b98f2b01a23e5c50041099e5e3e0c4ea8a8114c2042453648bb895622d445d885b0cba131a7d0c41d1a193e7e4478882821316442ee898f129e15cc32488311e5603440c8816f083a10345038a311f020de4241835d02121f9c19e82cd0d5a3e3e0f882369f073cbc7c78f8313be27442c885dd125625ac2b9864910623cac0b7841d081a271c7c089cb1f3b0de40838f9b8b7a1fa27c1cf830b1e164467e85a9145a26d47ccc3910fd13e0e79787cf01ce3e0a7cbc37906713e5633685db0e0e206a7c5c2ed060e33c405f80b707720f0c431881f10ee176c7c540e78bba15bc2b9864501ce148c7068f918cae195432880330ac2159425380b71f213e4e433889a9f23131c00288be9f0707345358987128e33f42ee8a2d1e5620c4501841f083a0de47c14f8f9e5e29dc4a5898b13a6297c67e85911f1e0d74520856f106212ec20f841d10f2226c2a68d070c9a17b40ce4f8f99fa28bc0e685910ae63cac41680d1140a0de43f3833d0d5a07c411882cd090606443c0864c9f1b17a47c5c4a90ac1149e42285269f0b27b430289ea98ef29443028a4e8a4f2a647978f531eda149c52c89db14fa29cc53389f5144633f451b82ed039a266c4ad8f4b1f0a0d041bb8d09137d149e7a987bb1e5e2a6463b85269f13249c4b38f81136d3d4e5498a6b1ea6357452e452795323db42938a5913b6256c4cd8a7d14e6288c53389f519fa3e1451b4f87913206727c2c7c519fa17740e68831083e10747c1cf7d06ba3e062ee86450c92149443c889b033a3dfe0a685649efb19240c8847f1ef30ee467845278a4e3de44ea8f7b8f7639a27bcc7bb06be27a44f78f778d96344a7bacf7506ca0d6c4e24f7593960d7c4f24f739ee60d4c1af89e09ee727141a489c69ee30d7c3ea4f6f9eda397a67ec3bb19f93db63fd87f914353dae3fd8e5e9e5f3cbc7b4c6090c1e297a797ca6b0c0a29da72fce5f1e5d09b613687009ecf17845394f658c5618b40084f63880e0f0422e4f6184f639b27afc54b0a8a22027aec0db0aed3d6e7ad89c706d226aa7adc35506a6269a7acc7d10f761f045084f57830e05227aac5e114ed3d4e54086cb13bd3d460c081a49e9f0b0c16381bc9e9b08543554f4b941a288c7958a929e9329f46398a8a9e8f020429a870517e209f27a2c7f50fe228827a1ce5b0fa1040e0c581029e8326b479fcf2b13553cf629780949e771fcc3f88a7098eb19643e18c749e7317845384f379e5e397c79587c314113cd6206841b13f9397e4188f2b1cbd3cce7958f319972282a797ca13172a27ea796c6530cd13cae3e38d769e53153401f84e29e4f14f43ba8f2580fa18da319c029004e0c52317c63300fe18ba791c07b00ee18da790c7f50fde289a78fc18b01fd3c7678e85b10b6a26c278ec9bf0b662922780cf071e013c6e0c581049e33)) (q (ReplayFast.packedGroup 6 0x41247db50318e0e304481a866d0cd6129c32988fd15ba291a7caca651f3226f27c8c81d10360fd41168aef000e002400588e51f32320400c4f7993fa40e47db87e7145a163c514860f0d5a23dc3d2856f097612fc7e181cd094e3e547c84e5fa016411472f90311ef2183c82a8ddd05da41644828f991a12239282ccc1115ba416282ac2ed20813de67bc903798f620c27bcd0371ef2207a81bd0551062101479585db103240dc2c89011209611fc0c88648a06f20c42028f2b08aa40da818d045073e416c8058e5f2062415282ec8f915ba411a818ccf107720eec818881ea0ab3de440e4e5f837e073472f9051103a206c1fa822d15de00ac486868320a71b643a489109cbf073472f860f20aa414a82dc05500ae08b41fe881ea0ab415439390598aa61d0c53250558aa62982829c1cd037e415451890530cf9415e3a48a32a0ab20ac40e83b919f5397e176839f1cbe20c42068a3120a61f9c1bf89af20aa1c9c65c8a34a0ab20741dc8c34a0a71d247e15051a0a641444c887270e862662829c90d0e4e1d0c48a50519822304c56e904f8e8629ea823c74314694116416860f208a20bc6ec8405081a411c63d82ed206e4102826c65314c940de1768cf1060e0ee405e881f209611f414f8aef120a23c481b88e4a0970e441bc89aaa08f20bc20682ed15b228b46849038a08b20b4307900b05da07344178dd9080a411463d903306f21fa48209047103e0ee461a9049a07a304c48285b911c9411e608881908fe11f414f82e515de01f448285b903494116417840d2087154c5164c118bf23042820c81d10360ee41fa822d060a2bbc05e903f920a3e64472503d93723e64530503b878607246785039935e40de2dc8fb6a06b198c60c5033940e23c460950318e0e17e447c8aef15ba1ccc51a8a310ca60734817c6c70cd5402e805860f2053154c4e8500b905a402c474896d0e8640a2816c3bb032a117a815c0db134d40a608489d8a04f0bb41e29025817e0c125bacb750ff62972811c18109014086008800d0071407e01f8236a03b1cac340501b807e13927f6c54b0f092dd60738b7514b53e2e3a48a8696eb29744e78b750c1e3e262a98a4e96eb24044c28f8914a6304c5ba8a2a9f1324044c281cd19fa28ac3638cb114ae04267d185f70bf204224c6cadd1039039e7c180e713f227a44e289f7131a27d464dcd130daa279a4c6c9ed0c1227a44c689e913da3e2c4f789ed0c1232e47f6882c931b163c2d487e9135239c41c88b9513c91d5e3a18dd881cf039c3ab89df14ba29dc4c68fe91525263652e85dd13be26345408c9b2022270a64dc5b90fca1fa436c837f07223fac544498da022270c2dc87e9072226323abc0e71f06326c7c48756a02f17b42f488749f13326c1af8d5f1f113fa61af8d5e9f13326c761c35f0fa630ae36a8a3c8eaf3e0c3ab8a5b14ea2a4430488311e56103480a8a0f147227041bc8ec28eaf3e0c61586090c2a184c52889071296262c5398f8914da1d5c43f8fe9136e405c80850198e92376280bc0bd06ba17b42f48873078607241804fe98b721f943f486d906fe0e44537874915b11d5e20e882f0e7e1d5c7f48a709f7703440874f898c123e2480889b70b721fa41c88fba9f13182431e8f89136e16e43f4834106fe0e445178f3518b13e260e68f3f85da0d746844c2b85da3e0c4188f2b105a103439f8f3f14a229cc5028a2f06f232e43f48a710b723fa44db8c2b14d93df605e8cdc9e7f3e0c418840d080a0e7c79f8a591e9628dc80a8ff7137d3cfe7c18831081a107420f8f7d202a3cfc2c785b91f1140562ee90109efb20b439f8831081a3cac4c28901145628041bc87e90b1e16e44d9835d1972295c7d185db1efa3fa45294f7d906210140e68f7ca0271b6433f4f998b723e62807c6cd16393cfe3f48fb7201e0e4479f500f9e5627f27e1ca310db228ca7bdc5a51451326e4ee89cf13a6182464d89db105a1cfc7bd89d51fd23f0a7bdc5a71ef5326e4e989cf0bba326c4e5900f0fd20e444d390118b52310a807c58f0b72159405e89a6a01b16c44f3500b96ea272a804c54d0e861e12803c1cd1961401636a8a42a007066c089500192ca31244e1837f14213ffe1af87d29ffb07e40fa8ad09ff70d7c52686d50fa5151e2a386449ff319fc33d82a303d13fde1bb8ff581e60ce27f9c60917ad3fc616d89649fdf07ec63a4feb94222e3451d4fd994520de44ff48958a9a291a073cf831e5e039c44a8a5b14ea27dc53489dd152a16444188f2b081a283c51c8fd91ee22a427eccfd9167d225644a8a991fd62a4c4ef8f7113f13fae44a8a991e5e3e0c7f58fdf1f623e0c797889515323fac7ef8cb913b23dc45454fed93e61cfc7f44feb9fd61ab43e88a729fd720b439f8fe91d2e17743a18d07148d3fa639386fd1fcf206c40e8b071f8d2256797889514d6297453b89f90b223f4c5358a5d0bba16443f38fe71886270a7f3c341072228ec1dd85611fca33c244acf2f112a293c52f85dd1fb7341c51f48959e5e3e0c7ed8fdd11293f9624d8d79837e19fa44acfdf1e5e3e0c44a8d791e56282c59f8c9714693f7e393881b103a19ec28c8fc782d217f244acf2f1f063f1c7ef486590ca22527f1c21b1fc3005c0db8b169fbf20c4795840d14122cfc5194fdd8b22166451e4fdb8db23f645eb8a6e9fb3) (q (ReplayFast.packedGroup 6 0x193a1e2c60f0c2618547f4891712b6283420d83451bb240dc1dd83c507861d4443f8f5f11320674824864e9ee342047b850838e4e1a02840d01120633bcc52c40b985da0f1405c422984521a5a7b8cf7113b640c44e74c99993215ca818cd9d13993dc68188f7120a329641af86d11dc93dc683d84d70ff620b4418831b1ee2256c3a7905b1932154c8285031a06241f283fc08d0112193a83ecf711e2141ee2d390489f971d447e04c9b883e107456740e785e63f2a04dc09b01ce0e7c7908c9b13f1403680689f49937326c4f443c9879241d639088089f0f3dcc3ea4c9b993627d47c390751061326e64d89c4a0f30f046ed507792e20034008800f119d41d630986150bd6201c40583cb079225bc49788eb0e3e21d456790718ea220ba7c3c40d13ca106c4f08379083a107c20285eb12de24bc475880b100e0ee41e483cb08fe06447c385a90e3e21d456786130c913e1e20689e50bd626a47cc89eb0c1e16443244ec78bd63b1a04dc09b20e2039a0a6c4d70a4a192443f814d1f0d41ce0b18130a0e3417c52890638bc2312a04dd06301362972157c1790c1a2b3a04dd06301ce026c15789cea0df00440068ec3801e22ca157c39f1e420aba5f6c00f12490abe44382af06ae0d7451589b31f322fb2157c943130623fc77b88310c26185462585ef207621d41578ace910f3b0c52c409ba0c6026c4e745478bde151a134c60f1705026e831839f01ce3c84134809b06ba103451589b31f32221c52748978e322c6a443c60f130623fc4a1841d083e0f1c6258ef7101217bc390887517062b3a376c753150909a6073839f1e42418c134809a874b150c326426986be296204dc9830b820f1c67881c105da40ec5a6841d083e312c77b88090bde026c43988870f4a0e943768268874303cc09641358b6225fa04dc2ed20760c14433809b112e04d20b8c1710c910abe41782ed078e0abc1d0506d816e0c22831d05f01cd187630e8758a0bf17ac62545258c2614925bac87f16ea2b3a113c5a71711039e073822713f227dc83187fb20be20c2835c74913e141a63a189f2a0cf1cfc6ec5065903e20743998aeea0c71fec4b888ed081a279408489f30e8620b482fc60f20b3154c4f54f3f894e13825bac873093e217a17dc6570caa217a113cb75044e277454a82fb13823cfc51c8fd5881a397a79fcfa1152202f41ae82ed1e7e0c127c5d01720213cfe05e85a90ff60ee479f8fd520b2073453f905f037e1fec417873f1f1641867e284cb162d417e3fd86d9173e2a1a7eac4050836283c1bc847f032230345254fb990fe2b3c441886310e6405c24f4fa18b522da2572c1bb04f90bee4ee8ae506820d141af8357152228e417d8a0f020e1fec4cf895f05da3e643f48b3f14d2163c3078a4b1faa29fc0e68309016e15bc2b984bb1716326620f8fa085f72774572835f15220d14507835714720d0417d87fb1f321fa459f8a690b1e183c5258fd5193229fa572c7fb13ba357c5488ae51472103467e8a7f1f7241665c58a689f7316e482287e5141e1b645c68a8695cb27746af8a910ff62b940e68a7f1f3229a43078fd5167e3ee2572ccf113ba357c5728a90a06b1fec5c54fb781a215ca572c3b90ff63e64534860f10620e4422a8107080a106c23e847f141e0b347db8b3f02361ab419e81f10461089e5ba80e7044e1fec3ff8a8f13be2694490810914760d5c49089a5021228ec1dd82ed073e24844d2810919fe2a0459987271c96206c577829705422b9417ec4af0d01089e17e89df044e0d5c81a8a3a9fa728ec72fc3bb1d11089e11389df206a28ec694c3bb19f5089e4ef8fe915260bb411385910b5229ac4e18e5f208a337651d84071421089e4ef82ed044e270c05e8cdd14760eec1824cdd934a24846098cdd1501089e4ef8fe91526416453589a312c6247c81a8a3b080e10242058a1106fe1f9c3568a4d1a5207340e081c915023f4c36c860d151215344418acf097e405c113865b10c6416e05b8564844f138c1138694a06b277c4d28921182630446078a810e0e2b740e690351b0e2a3a82cc2ed1cbe28ec1dd840714224114829cc35138541162dc8fb49cbf26944908c131f322a047be89c285fb0bf472f904513b6414c7ba50558c1e15ca829c96d11d2304c4ea85a70d862a5a822ce5f05fa0d7c1ab8a371e22411441650518ae6299a822c99d123230446078add1ef31d0c5454f118c1e3e4272fc2fd1ef2397c6af8f10a017021c04582389e234114202841f083610748059051105a1d3c805899b12b621fc7888a0ca0a328344cd895b0c2621fc788c99b133a246448b82ed204e40ec678830710e60ee405e8507137e0ddc23f847d03463c4414f8c0ea0931694524504597163e42805c1cd1abe24644ce8c1314f9127e24f85609ef30bf47bc860f201540de1768305016e256c4cd9033864e0acc7cf80e4a017402c818c5531531402e3ea8f918aa6299a7bcc831081a357c51b45258a4a191272fcd5f13b50bf6176900b1cbe0d041a2835706ba3de47c890370c1e40e481f903305fa40c46075037a06e402c7c8834505fa41148189050a08b207440d83f50bb62bbc47888fd167e387c829890c85fb0d741ab8345039a0bf482890331036164465d4f9186ba0d5c1a28f91105a183c81c9033039a40c281cc97512d232f44c45033a066) (ReplayFast.packedGroup 6 0x2112868c84b0fd2009c012800721a216e478d812921a706040d350d195be21141648449031205fc09450cf8c1e3daa866c74115a5361e0e78d86a1971cac3948066a1871f2486150c9897e394a863c4c109862b42862c3f907f6019a58fc81d10360fe41fd8b1e965b207440d867d02d22cb2861c4bf21831b0434a50bf8b2e317285ec3b1052e0eda85dc3b1076a0b0476850b983ca19f285bc7af07a20d5c0e690b4a00f1edc80350b58cd642ce3d183029b5b10fc1d74ae183ca1cac3948311062a059403348bf838e2b8226ac7c31cce20bc0f88dac82f3194435787c30e9205e434744c586e60cda0bcc7ef0e921f0c416852909aa00cc41790b302f21abc32887190f5e416433988bf0cd214a4243860f098913563a486af0ca21c643d7878509aa19a2859c2b11ccd42c63dc83c7060942be1c18888a15b18ac855c769109142a64278f98a14f060c07e50a5864e0ac419450a384220df412b50a181620bc41824ae98cb22ba284fc6770cf2147a84ec00f002200da5f5c53b17d5426e046808709ca25fa84cc6c313a9425e05e8110a12b0a74172509385a61172848c3591869423e15283fca11b125429984cea1171b6459f5089905a32e43a48a82a10f02bc2b350858e121e126a2c02d006235144a75059811a022c3c6441d8ff610748384b6f8e622dba828d00b039a263a824ccb91515410e393802900561a02647c659191d40ee019802f0ae940a6254871b19ed2c163298b04a04f0d7c1ab8a36a01b1c1c4104c3b8b3230ea04dd00d02e627e43fd896f125e23ac04d86150c2640a48389026a053184c30a87fb12de24bc475841d204f21fc5ccc3c9094a21cc2f7871f100d12962f883cb1015026e0b989f90ff620c40b989f90ff620b40b989f90836278420289c5201a2e6404d880510aa279c81389eb205212944d4502986f23fd2252c5b30949409e2cc892f12de1d3c3a489f10e7e1fec47583c90ade12d47e28f030bde409a252c7fb07921d244f8874f0e7e1534369896f125e23ac01f901b09c612d47e289ef1e061294813c5f11f7940360b989f9013627dc5cc885120021824307905913d9400629589e49ff71b6433e4f8986c6066c2314f7b8cba07d43484d339eea1f4a5ccc17313ea40340b989c50da21f420b9c0b902e6417c52e41738172026c54a8d3313be214451d82db06ae0eec1768305015e3dec4ef885114760d5c1dd8cf103820bb418280af20762e6452e9027113602dc0b989c29e2f12fc26f417393be0b6c4d18963123e119422e8f1702e618f420485b914d618345ba4f8190de21da5ccc9df10a228ec16d835707760bb418280af17323dee2c78f169733214451d8a5d13be0b6c5cc8d0714992e664ef8357077633c40e082ed060a02dc057889b1386409c81d89a312c6247c2f488731e2e16e45268b9914d53c5e4ef89a512ca119480089c303223c5a7afc64502e6193a77bc54b0a1a1e12699c0b913be3fec5494b9990b612de25b856e9707026407248998a9a273205cc0b91132417c5f4860f20c62e0a44dc35d1869226644c860f1136312a5c1cf8914a1226e2f58f891d8d22663fd8ef7078e312c40485ef0bd623fc4c189430e422e0c7de43c3811a3d7a0cec6d90fd502e61e1809b017227740ce86090c1e40a44e94879825a04bc0af81a6833b214429589ca81730f0c04d80b914b6067451c852b0c12183c8248a748a5710345f4419d833a29d43048455133e257c3fd8831083e107480a852b1f010676828819c8a571694525419d88aa246c4cf895f0ff620c4416841f083a1d3c43c889b149616948448553033a29a205cc851017242045158a2f0c1224ec4bd87fb1062107c20e90151ef63e0205cc0b90a55131e07985b91a65122e24584c68a5714ac3079081208514ae3fd8831105a107c20e840d0e9e28ac4bd893b145221fc2d28553113228b40cec54d0c9a2e640ce40b986ba1fec1769085106220bc29586150ea240ec05c8b4d1cbe28ac4bd893b145216a443f88731ebe1b4c8435085881a28ac47b897b127628a42d4854d0da642243099084a1131b4c2a685a90ff620b43a7908599364214843c4a3203542161ae80b9207621d2840c40d1fa30eec7e8507d8b6600fc2a686d309c5414630790498aa629a281bd05f139d40c63408fe992c21c0a7c9c5ed1f0f02fc2b24f718a9619127a5ca8b0ca629f20b7c6490c8a05bc0ce854b1f252e662a68db102a219325b4c0d1064d15262a4870d0f09221e0f88b9890bb067443c889a8efb0864355463984260cda1e2c033005a388449f43c38ff60f0c1e28831083e1074206863912d624ac4e989db139e169c42e8f808c7318e481890151f4229ca31cd0510ff620c4206841d083e3fa4539895b133641247c043c58c12274c5288fe914e50f0e1e286390786276c4e785a70bda2da43fd882d12d620c420e841f12561d3c43c889b0b4e10340ce8b110efa19321e1c3c3110e40c264cc7271041221e1ae87fb1062107420f882d1f42245c4ad899b0e9e221a1e1d0510ff620b4418841d083e3cac1768fe9122e256c4cd907b0e9e2b3c80b8553078607245338309016e326231cc60f0c7240a2443cacf2076405a31cc63920f90f163fd839f1ee20f147958f4b138e3fa450043c5878a276c4e785a71f0d0f168408887078a0234044899b0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c40c8916391fa45862a6864ea2bf1fbc8aec719195132ee4778027005232ec47683dd062d456e10d86aaa2af157c26f50df805600a4356867ea0eb1f1c211832702ee20c2774c3d720e932ee47883490f5a11a44908c151dc923be478846911ea3ba465d90df11ca002c0048007124a247400480070016455c46783490f5a248420d82f30f8e009c01280b9071a0c9c06888ef0259437e0058009000e249448e89210f8e002c004800722ae3bcc467503f8f72405265dc8f108d22484003800900163ba448e9157119e214447a87fb05e61f1c48087b919760d144748b6d11921e9474d8651121932ee003800900163ba448e885111e211a4490890122ae233c47a87fb083632ec05e8b8b207d37be40f85db0fce183c6f790dea2ab0bcc57d5121804e009400383911f3204c409681a1020932ee00480070016455c46787b905e64484428915b0012001c0059157119e1ee465d881ea2a3243459a8910a29717cc4034b25964a2402774c8f5001600240038ee9119e312c8a2c00b0012001c888c5eb12613ba6234892111e21f1c013800b0012001c0149145062a24941a083830f4e3ba4466446991e2009c0058009000e00a4234914b222224748a88405107a10bc21b843901064554476831508ce0c5a8aac0070016002431589050f9a14e447a87f50f6645748aa8f4711a5455617987a5064a19640f886ab1221454600380090016444448e846911e2457c49287c122aa1e9c8a8515f909e210a888c46922964444003884d0016210c21b84390106189c2ae5111909a44428a5c469229623c28aec349068a24644748e9b120243c4486514ba29621028adc5910b5240fa8a5c009000e002c8a588cf109a213c48e89250f661f048aa915082e318440b8515381c215ca8a5c02700520c5418b915b08ce211a234c8f108d2454c476800b0012001c8a5892522ba3c143e0800b0012001c8aa9157171224728aec8ed087218b4422915b804e00a418a8475062d454e478800b0012001c234914b124a1f041a487ad22a31f4c60ac6ad005600a43618c14a29710e40058009000e213c42286030c5a062c0c0890522962554466514f8d8e401a8a5c027004a0e440945149817a42c28a2c0270052453a234c8f108d20b0c3b3876b22a6002c00380091192452c48a915b22921cfc02e802b00be00a48a287cb0cb200ac0058009000e00a48ab867f119e1ab48ae89191d3645428aec7cb0f5a38f28a9c8f108d20b0c3b58767122a456c8a49152a2b7002c00480070fe21ffc48e915b1149454e486800b000e002446488f112621f2c3da8e3c964b16bc466456b8f960d4c457446991e2017400480830a7a14ec3b48765044209fc592800b0012001c4649153122a1cfc02e805f22964524234873b22ae15ac46751538016002400386b911a115ae00580070012232432c88450f961cfc0058009000e10148a988e91d3624948aa87ad064e1a3c3eb80d10ad6163c2c68018a2a71f2c0fd91530649456e217915987c60eba8abc02700520fcc18b515586820d248a6515386820d148a6c63311d911a63e58659005600940058009000e00a434186ad229a247440e884508d2119c1289151961222ca8a6c7cb0cb2009c01487f1229a246471e87b311da453e1c28314a29b1f2c3d387a4a293002c004800705e6452421788a4a2971f2c48a865900160024003884d109e20ec48e892522921e9c3f887a4a28f10bc42251458e761a02592c0830eca245400487690016001c464853d11e2017402f890d0e72451448c884f001600240038845085e23d417987ff1c7e1ebc3db891d164a23b28a2c0830eca24540058009000e24343b488c900be017439c88f104fe451c8a588f1001600240039149228a1fc43ff891d1d5e22928a4c00b0012001c8a4514b80160024003884d123a1fc48a2914985e60bac45288ed07ba0eba8a3c0830eca1da40058009121a245400388c911e210bc47a82f30ffe45163d48e3ea2870af4172502d880a180c4244bcd881640b220fc7fb083e3b5a285c74f17991426231814f08b90556284850b0ac105460a9845f02a23dfa0a9c15502a615928a0c73f106944fe426881ca27b1dac04150e7805600a4873513b84f21bfa086c19101a2009c012858f021a04ac47251398d92234289bc7fb1b1d44d60c681870765435686990d5034d44ce02d8027004a43fa898c34f0f0544be3fa90f2a25b1b7480c88c8a257101c894c2db1f11237e0e688df11b2006c814910d1639195632a865710b5449e02e80250052449612b825b05720b9a88dce890772446c40f51238e0e1e12185c1cd061544861dc8304a23f07ec88ec7cb0d21446e2ed8562a23316e488bc3930fd1445616d91138e921e1a888c8430c5a18ac21b80828743009c01283a0a21f0f44182510d8caa195c571510b85b63122884c7cd19e9441e05e91058f720c12881c4bf0cb24332880c1cd0d8e42d287fc131025a05f40d350fd899e1aaa87dc19b0c9d43e6217884f10892b4e25f8ad2a1ef1cfc70050f5897e3ca2879c5eb101543c62f58df2a1df1ec4876c5eb16e143ae1e88810a1d312a42508ae2a1cf1c1c38c90e58d022432871c59119ad43863fc8bfaa1bf002c0048007121a1b6486ecce11191436e0138025034203bc09450d999ae233286bc34d15f71f3457d50d582fe) (ReplayFast.packedGroup 6 0x3542086c10d010623b41a0863284571ec42f28d52821b020c476814d11f2009c0058009000e00a40868919062a0c5c1c583b91bb62332086c8f1064e0c9404188ed029a23e40138029062e0ee422f845d021a08ac3ed47838bca1592041c78311e2053447c80831242104c8bd4783829a016c86a802711de239401288f105d61e0c48287cd11f20d0c041892108260c9c0689151025143562c78783120a053447c88f10f9a0d0c0058009000e463486a8783120a020c490860f029a23e447884130f9a23bc47282eb0686002c004800707261f8c459832503f624448a086a4a1ab1e0c48280831242053447c88f108261f34868c2eb06862d8262cc2db16d315343c64083829a0be4003800b0012316445290d121aa1e0c48288ef11ca23c417588f90686009c0129177025604a42c787e10fc60e4c48088fd1166462c041891d07a20bac015802916d1020e3e6805b00be437440f84050882110c2fe83250106189c0fd88410ed224428c5c14d05f2001c005800918b2229486890d5004e23bc472802522ee04a40958393116624043f188f111f20bac1a1802b00520ee45b450dd801600240038843108a180c8c5913d21b9462e02e805b0012017c03e8629030e17f41db881b0dee09fa8bbd0d1000e1e0c48282f9029a017402d81051e3606248bb91911089435602e805b034e05fc0bd919321a945ee4788783120a1f3447788e505d6053447c834300b6009c012832701a245440955175879a07241815173879a0c0c143845ca1a323c43c189050f9a002c0048007124a166c0a688f90f5a43428a8c191034e05fc0bd917498b3002c00480071262002c004800718b2417c48e4c598016002400388ef11ca1e0c62c91730f7224142c8917b12320e4c459814d05f2017402d839f07fa23e41dd88f10686212c40e8707171a44048a8517b829a23e44788783120a1f34868c3430fa9316647788e50f0624140a688f917fe24641dd88f1073e0bac1a1805b0056002c00480070052417c48e90d10fc60e4c4598b698cfe33fc486478391de23940a688f911e20d0c0058009000e24043dc8b690b1e16e43c1892496d3053447788e516d203c448087b900fa23e4478834305f2016c013802500160024003812b0322434c0bf817b22f62484422884918b2229402e805b0016002400383b7076209fc201875f1096462c4645175829a23e4478834300160024003845f18b20ee48ba517b829a001c00580090aa6228447888f91bdf1fe43048b9496d3002c00480071262053447c88f11bde2484477834322f6053447c88f11bde248420987c700b6069c47788e505d60d0c013802516d204aa8bdc7b90f8e23940058009000e163c2dc87d5124937be47788e5029a016c0d3917b1bdd464e1d891919096100a8c7c279076d462e5608924a2f7009c012857b0b0e04aa7c0cf81008137be478917b2316053402d81a711f20d0c0058009000e463c2028def1092249489e87ad158223228c7c8ef11ca23c4175814d11f20d0c013802500160024003832701a204ac2c785b9231b2e44492518b8f821f2c48c8911227a2b7a8bdc14d00b6069c47788e511e223e417c805d00160024003891d080645ec8c5858f0b723524492518b91de23940138025025603440a688f911e20bac1a189010bd634ec3cc8326a31317ac69d513d8ed244f28bdc14d11f223c402e800b0012001c2028407114a0ebc8bd8848a30f0afc37f5185859211428c1c27908820eda8c0c3d108b945fe13f83b4a2fb1f3417583430822038419350258f720f3c812422b859a07c401280290d5a08ac12a88e898b30d0c2038c58a2f70b0c041876504fd45e63a18dc8a2ef23c43e6856905d6053447c83430016002400380d1020a060c1938189080e45d61d888a4a2e7009c0128007025a04c40be8104a2d71b743f54ef38fe634ea477c00b0012001c477892511e21f0477948ef91e20bac0a688f90686002c004800711de2474498911b87a21ecc61a48ef800e002c00488ef0032446c47e8def120216a405e814d11f2066c74483b922d6207c2ed9160a2d7002c00480070fba1f848938c0d1165446e0a688f9000e002c00488ef0032240488d884b124216a40cd917322d619228b9c00b0012001c890c5dd22d1446e003800b001223bc00c8def120216a405e814d11f2041c17c8469121a23f4253911a9bdf053447c88f100b6002c0048007080a101c20988a51242212c42188450c4618ac3168f57010632ee16183b691df002c0048007126223c406d859d029a23e40cd8343017a043a234c7e90fca1b7c1ca414d91de001c004800b029a24741f18cbb1232214440f8469124223c46f7912122e6233257bc59d15ed45ce02d800b0012017c00389010bfa45942a980189bdf0f8c428881f0012001c005805b00be37bc00c91718aa617f28b7c0bd061537be2c783e310a22bdc4728391120237bc47e4af78c1e1f1c57b414d8012001c0058931029a002c003800922db1694468414d8012001c005814d119a23c4234892122ca00648b6916711a145b6234892100160024003916b8c1245a62a988a0a2cf17ac68351658c1e438a0a6c009000e002c01488ef1976246475888cf0f6611a449087ef11e21f1c22a88d9020e17ac8b285b9120a183c76c8b8b084205342b25165997624641c88027004a)) (q (ReplayFast.packedGroup 6 0xac48680291e09009635687da80370024003800b010600ac48689010f6a009c012801b1242236447283a12266046c48288fd0252129c07785c7123a17ac72245c7920218cc015890d00ba016c02f884b1f760ff440e881f0e0e17f44a28911227a171c4204fbb9096020c21f90dc91b3006c4908009000e002c31988cf0106240447c8029017a066c46c8fbb067133462f5901091b3020c202843f1cbe23d200dc027004a4394482801b11ca44cc08d812901a2415200dd0e5120a183c480800b0012001c31988cf005624343da88f9005202f40cd8cd10bda1934087800b000e002431988cf010600a406880d9067210140cd88d900363a2423183cd05a60f0a872c8f90016001c00483a1119a066c8b180070012002c8908900a1b710fc4214b778ff22dda086c02902193c1636487da8237020c02d811b034e05fc19c48e9805631e4486402980160024003802912611356015890d001600240038851109e24740bc892087430e840414029868200ac4868083001600240038f05123218cc46790db124200a4466835d06b223a449691271192399c3a481f109aa0cdc3fd8429114900a686d89211e0a24641a080830016002400390e5080a00a421488f50ff62e2c00c83a18b720e82014c009000e002c1a08633119e020c02d8027004a23e41ab88e9232e00a2872c34101060ce406880f320aa241286dc009000e002c1a08f05123218cc46790db11f20d5c1ac88e911ca449c464918b21ca23428c5c08300b6009c012844700520cd40d38128805301740128029203e0942872c08306720344079918aa1b70d047828919010610d4427833901a2439486d80f3120a464c2b987c9122244f442150e581060d0421a83370672213c0048007001618cc467805b119a0d7447490e50486120c0be81a4a337213c3f351998bd615828cbc335025205fc0d3519590a21f9a872c34121ca1f9a8c9c603108941563e29054a32317ac6e751278106009401490a38dba428a782c34100562434041805d004a00a463c891123223c14474821104a2095c15d86ad05ce449c5884f05a32200ac48680830016002400386cb06ca2c4449687bb1e094646041802b121a31e44888341001600240038e63067222cc3658369162223943df80f3003146364188b8b0c1245a400c512781061ef43dd89111242437e21a8e62a19b14f437e50438eca189c424501f85760b9a809c3c710112de61ad87d2922b0ddc0798bba91e316545bc468386ee03fa015c00b000e002447889192026232486f9043122a00ac0148741203e1a0c38390cd0fce214447c912723194336014802b203e1a0c38390df208624540058007001223c448c901311921d04041837d06f222cc8a888f8a03f23c448c901321be410c48a800b000e0024464874101061ab436f88b311fa407c1bc8c5911f1407e00488f11232404c80f86df229a23f4005800711661ab486f9043122a23243a0808306761534866885111f245de16d878ca19b19648bb87e90b1e46442dc90cca32303440058009000e22cc46788cd06ba00fc84b8900a29b0b1410e5013805600a4809501fa29a23e486f9043122a23c448c8083005600a480f86830e0e46441be9126a323002c003800911921d048c6c8b322a30b6c35d8786a03f437c82189150016001c00488c9229a23c448c86df203e22ca866c905097e433280fc8f90012001c0059177119e0d5c47e86ad0106407c19b833f06fe0344466803f120216b484b501f8012001c0059177119e0d5c16d808303e246348a8837f203d45460419151067146364258c751241454606887e90b1e45448c5c90522f712fc77c51518012001c0059177119e0d5c0419045203f407c466514da1be020c478891900b600241bc8851066e0ce474287e90fce1b6410e807d0572120c873c11b0349437e0048007001623c448c9177119e020c02e802b00be00a448e87b321be24848a890e70d5a1b7c36c88b311921f0c3a4809b19862294496837908520cdc10e8081058e0afc340873b0e0a0edc2eb8500a1bf437c4788919005600a48a68680a2ef020c013802906e60c528a6d1510db24534041805d00be001c39d9177066e0cfc1bf87df108a161c78f51778016002402f821d01020b1c15f8849164b2c943825151805600a433f514d81060df474286df21cb213c89350df800e0024005891d21ce020c02e805b004e00a421a843f11f20ffc47a83170fea2b544674b258ba61402478c8fd0016002400388f11166437c5928db89b2307c419f4c158fea2022592c34106be4532478c00b0012001c47888c91b221ef446787ad21ca24b45928c150fa13c1621a8920964b020c1ba800b0012001c2c78f0507422c92782c00b0012001c78250e58012001c0058d91119e1eb447888c921ab0d6c5604d918106009c0148d5386de0c52158c2b11aa506ce0d981af0605354e155845c91e300ac0148d90829b1274571410d982a1f6a041c10d11e21f0448c80070016002404188ed004e00a418a838911660e2c4668317077205347f888f8821b001c004800b010623b4478810d05e622946a9891d0f2e1e840138029062e45146264d53804e00a4477c3e9062d043604188ed029a23e4478802b004e002c00480070052043420388a5062e0ee41f4891d228a24043d8881111de1c1c87248ef8772) (ReplayFast.packedGroup 6 0x278a592ca631c522862349c24103e21b7c4c886dd132a19444c087e30fba1ab4116805700b21cf440f8b250e7e1a4c4be8d4b223a25d2592c22d0fba015c02c86df0e721cf440f82410dba1f8c039807515be210c89691330442005c0dd8b24a267015c02a8435087e0ff2896c07300e2015c1f48cad041209f418a87050932029c2e9857b0ab91a4e328873f0d2625c434887cb0f9225d44c49045224f0c540538e428d271154328805700aa0be41fe86930d2212fc3e5898912ea10fc2bd8844a243024c04782550fc60942865c2d911012c7e243856e800f001c58f50c5800e431284ec00721392dbe0038b6ea0cb001c865498d800e2632570c00715c12cb60038b2ca043001c8324109800e0422607c007181d3e8e00390209f17001c7d14f61800e3d8203cc00700f13c8e0038f2280ef001c03b4037800e00da03dc00700f500e600380388077001c01d4eff800e3bfa736c0071cd9390e0038e429827001c6094b57800e2d5a577c00715dd2bce0038af280cf001c0334aeb800e2baa56ec00715b92bb60038aec91d302f40cd88e9022a3e2c4368044a1cb05a40ae83b2a1bb12fc6d950678d72440a77ac7f91de933f63fc8609106533be287850091eb0a74173488982b6051a294c6d10d8622cc0f288c28743001c01c80370a520cec0038cef109a242403b807912520e844528453111233f478288f51212419c37f4f05852a09f248cc007123133f61f98529062123d63ab88d2911314a41f98311000e14a4677884d1212214449283f300f2227c45f82a3062623d446181e516de0b940af847a874314a4677884d1212214449283f311120c4c00387bb00ee227c1d0882102ce33f4202918d000e1eec44f87930ff2228457781e1126222cc2d38f0499fb001c5be83af02920a5457743a1917e0e843a188d28a5333bc428852899df001c1f9807919de33f41c082e5053e207267ec00719de0fcc03c889f17b6207445f829f0a3a0b94033873902ce079418c48f58f5223d2677c3f3103e001c1f98cfd113e33bc4c6881d16de1474820c7391f770a8c1884f0586a61f5267ec00707e6227c6778341070a0db44928929103a2dbc46187c1157933be1f98ca5090a0e14294c38106da249445989290f821b442944ca587e6058c40f4ae382c6069249cc15d029124861a48ba091eb198c36187351dca001c46987f70e862c3420287bb007200dc1a0833d1252106c20988a5125a0f8c1d048bf800e227c393872f15ba0fec47a89251242242445f8ae3125a059c4988313062e33bc0f58387119924860038727118623d449287a9113e2b741fd80390076329440f8921125a24e456088c919b31d7c3554ca5800e1c9c46188f5124a1b0c44f8add07f6059c49883130b4e30f61a087da95c7001c44f8add07f623d44928727103e24844968939118624243dd8abc92730d041b3831301922332490c84d117d246639f87491dfe232247ac007113e2b741fd87270e5e23d4425881f1223059c47c490d8ca21abc6f588d091f30c4c18b838903d523d6003803700722ca4494889f15ba0fec397872700ee01e401a8909117e114449682e7082623d4189831102b207ac5be8259225a229247ac38b0712233489488b2917f0fec48488bf124a0e1442888e5903e059c18948bf91861b0c3dd85288b8f11bc5be45299a2624c21d0c00700f2234c7688c3d1b910c1e30f841710690c063078644838712a425088be82a715d429485728107072c0e18ae28053159c0e6802909420c1c18087a305e2054c3358863051e21da015c3750852398a014c1c705de0c1a00dc3750679002e06d810e801302f408640078036002c004800722da171a00dc02b121a020c0058009000e00a400d83a111ca0dfc1bd88f491db1d8c89d43a18106006c014802b121a002c0048007074223b41b9836f11e913563af88428743001c0058009005624341d08911005223e426a800700160024015890d224e22cc3638cd911a124160c180fe9203186465c44d589aa249247ec6c7216d23e6003800b001200ac4868083003600a4496837906ea23d649288b30d961f6a086c6cd0219135689c87da8743006c015890d0106002c004800709aa0df41d048e9879a073c18048df81a20cfa2e3c00b0012001c49844d58106002c00480071166135447c801b0b8e233c474891906fe2334480819b017a303446848d99b221a42319c7b719f9171e003800b0012006c015890d01060dcc1d044d58056243400d8083001600240038379074331e4492430b81f60cfa02ec2c71085016e02d821c803700a40058009000e0174356801b0fb6249202dc2c7230d006e02e88fd003600a40058009000e016c498405f886603fa02dc009000e002c31988cf0d5a016c459802b121a129c356810d19ee02fc05b871d11bd016e015890d094e0024003800b0c66233c3db805b00be449c464865109aa153449c8669123a1c1c75f88f505da206c2fe9041097e33a2086c1cd06161e8c58e405d821a246400380090016006c8ca891d010618cc467802b121a171c45980291c7222945dd842900ba0e84488833704320b9446c884f12421fbc8a28ca491b3016c3f6848302fa439a2e3c00b0012001c89388c9074313543f3401b8012001c005801b11a1046e0f88256804f18642b9401b80160024003801b124a))) (q (q (ReplayFast.packedGroup 6 0x3df60a889a51aaa26043648da89aab0d041b4836712da437c4be4d3d8e121e1a666c34d06a20d544be896d233a2672658c5b5190931ee36187a919612f3e2f68872969f344c4c2415182a226744c285a70f761ea47344151930a1ed40a8915f134105465a7899502a225f44288b6d12da01d40398071165641dc3da8825012602445e78483090a34f41dc83e312f2114c04d831b0f8a33fc613c35d20712f3e0e687b506820de41c8897512d20bac6844b4f8f6a05444be807300e201d40bc89a1165641dc5e7834106f20e3c1c88b4e979f05444be81791342214463d87490f86024c048848507c625e43fd882e969f25d44b6896905d63df20f6c7ef012602445e4848282a305445e78c27246a25b44c281510636309c666903903da35544c084a7169d48d660d8749132933366138981199a25a430781511aaa327a919c7e1067133364c28ccd134237363f790f0999b209422a8151179e309c3e28dcd132a306c6aa837f0e862664307866300e601c4919857301a22dcc22783e9199948ce048808f199247fe7db81289b9b183c4c28935130135566aa831b207216cc4c04c27933a1ea43dd8c27132a1ac466f4c27933a1eec3d48bcf0e7e05446138cde874b184c1d24c8790da010a613c6ad0d9637325e7c151179e07b6356866300ae309c361899d2466265435a896d06fa321c8ff81eca4671b0c4ce8c1b0d8e25b2613c6ad0126023c919899d0d961ac44b6899506de309a919c9810d661b344ca8c1b12d92f3e0a8831b179e1eec3e2923913392f3e5e79232a28b19443484bcf979e10344bc8151080a198c039807100ea48f44c491450aa648d291ec82500e601c402b80750c1e380441689a10ff21fdc2938999243e09ec1db91c90bae2c4c3ba8c1b042e48ee0f781bca473262481c819b247148d66ca8526979f48d45e7523980e601c403a85530a4e261491bc6090b521774324514580e601c403a9144a46b01cc0388075228a20ba919c99d0f52337e3e987d10b1e166c66f4ccd80ae015418881eb036e09ec19d8ccd01a2154c4c2898920ab164482a48d786ca235a915c71d10e537763e386510d6a2c220a8c15112da1b1c0a8896d05b63774331922b1be225d41a5841308ba0ee476f8820a45f1ed44c24ddd92ea01cc03880751bde149c917879f1bb948be038807300ea25d46f7852724561cfc412845508a21d0c4cc9233245e1fec4bc9235239148ce4ba815112da1f1c039882500e201d483b87b7013607344bc92330dfe48d613d921ea46725b436392318e0e19aa46bc7a911ad48be038807300ea37bc6ee8526a45b1d0c730522b80e201cc03a8975134237bc29387ef1bbb2fec6ee521f8ab6156444f51ff8126023c12d81b704b1353624a84d0979f2f3c4c4415182a225d4039807100ea47fc3048d4ca3ff01cc0388075172a45163fc8d4d8aa6149a0a8c98512ea262430785911a9a26144c485910c1e1ed411189750826021446e81071302153436284a702a2158432684e523fe010438e901710d905462a685910c1e248c04281510c9a451427284df032a010425d886b243e21fc3a8878ca4531e9c3e852278e16330a0bac83102ea15ca2fac5f5101517ce3d885f3244b128c2b052238fde20c2910c091011e0154098812f0146033290fc923010a2374865c2d3219548763d88560a43702bc09452198db21f9a90bc451242b06ec1db40d981b2187c2b9521386ea398a908c55b0ab2032c44f920f83be0c5a906c6d3176b00fc1b18bb497c7126c5f1520b8fea0f0440452098aae481e06583169aff1eec6bf520584fa1c1255fc6db157d3486690845ca4070c34900c67f09262c5a890c07300e201d460d912112ea32b40f88ea320ed37365dc896c99bf0d3c66f83671b9a26228ffc45b191147f618a80a31c8547ee0c98648a3f30cfc1228338a3ef05141da51f58b3e33826f4c70b1bd147ce2f28806a3e31ec465451ef8c0633828f6c707128947ae4ca8945130147a63e19136a3cf206c4d051e58f6a1b148d751e3882620d28f0c6b918c9477e2f58dfea3bb17ac6b14c478126024462351db890610bc2004d3d85d60bb469e8974a3b33a9c10d51d78122023c039807100ea04bc1c38ad520ed4756098812f014604128e9c20b04a939ae04980911cd5474621491cf02b22b6a8e7c36d0625473636d873ca3970fdc56e51c987d20eba8e3c7090ddd47164fd8a271fde28828e1c33b229a0ce28e0c7c31b9146fe00a80caa37b09ec38151b5862a0c440b291b4a3770c448dcc3e507ce019a8dbc315062219f433f81650a3646d61528066919719cc46551b38d863d62156c2ad20e146c636e8b48a0970e148258cc713c116862d08ce0a35f1c2461851ad8ab6156449451ab8a3a05a403351a995ba0fec40f50b3a16619ba2a1c20f0d49053e2a386450c92150c0a78880a34f21345d991a1232e469631691a3887221128d0c84d233f1dac21b8842a33b213c5b6519792ea003c0068011125119b601180210cd9463620d8dd9064a1cfc5df518b8b2244f278fc0ab1e3d461e4b4800f00220034466516d85d61f343db8cf4a2c70bac1a18324a28b152c2f48300a27b06642f68648a2770cdc19d818901fd42ce3ca90b2a273279c67089eaa25b1d044f9511d964a1f34192832703f6036c4dd4e29938a27c44f089e5171a) (ReplayFast.packedGroup 6 0x1c483b899d06b625f44c287b10bd6312c40889790772313a61ccc390f3247c44c24c39930a30e42d485911b7a262261ccd4712f2377c4ce807500e601c483b89850f6217ac6f88989188615947228969015e126c7be898900ea01cc0389077130a1ec44028091011e015c02a921f0ab635e461c812901a241544d28d4b087e100c75383369af305444c88091011e01c41c8837f12fa25d408283d105d604ac18187e31af13df64c4815113220244047807300e201d42938d6f01a204a409583930fc636247fc4df180ea01cc0389077130a1ec42f590111b7b377c4ce807500e601c483b89850f6217ac4b485b91b7a48826a3c07500e601c483b89850f6217ac6a34ddf930a1ec42f58807130a1e641134dcb8fea1a4a68dc0bd068e0c12636c7f5100d30f61e0910a987301540668091011e01c49108c3902511d663098758969f0e1c18a48cb8b6221a2049c15113221b6c049808f03b2474a349c7b320250b460f281c187020c42042c7cb03f60bac2a685b3007e08dc11a83292036138c16881c1090e12f4042422d8e9238020a8c151134a2d3c116884b13421a4c61e88cb12d2261468d838b0fd631b44b686dd23d531b668d8b4f02a22694116884f12fa0b6c42589a10d26232c4b4838b0fd61ab461e8c6c9a3705444d28b4f045a212c4d089850bd6213c4be8c3d245e01cc038807521d641da116c22d13422d3c349807500e601c468d9077187a48bc4658969130a48842f58dbd872236ee875897c8d2748bc2c789850bd636f2116cd1b199201d403980711a3641dc5a7822d103e0ee461e922f0d2625b40e686c71b760d0485a4dbb9a361a4c02b8151134a2d3c116881b00b2198c39c881f119625a4048808f00e21fa43f381290b7202ac372810522661352349c151134a2d3c116881b103e232c4b48091011e01c41c987e90fce04a42dc86930156041489983369a372d3c61e88cb12d20e2c45589850d5a260468d8315037e33e268dcb4f119625a45f08981130a129c2c7922f210d30f65a7822d0e0e30f438c91e6987b2d3c0a889a510961c644d04c398b7204125a7c99d1a36377c61e88cb12d226745a787c112ea1efc4c480f30f7a265461c8151134a198c048808f025e0ce419d883b04221ba466fc57d0d4531e62cd8d6e988f06e40f54b4f9bbe2d3c4ce4c45815e0c62620c27b0dfd30e64ce86c3133a48bc465896902a2269404980911882268438c8c3918f2311c1c18c4498f3346c4be8c79180a25b263cc8cb12d20e1c68d8dbb069e25d491788cb12d21f4463c87bf132a26241088c8d81e60cea61cc9a10e3205444d2807300e201d483b8c39191a25f491790b712da232c4b487db19be2ffc2c787990f8226246e591d6991b05444d2807500e601c483b8c39245e232c4b48d3106ee3232698c0930122015c02a91db090931066208980992b082419b4c8d974225d2642c013019931fe2038c94988326740a889a50cc637c42a685b110361c1c620896d190a25c46668dfd12f931064ce8985119625a40a889a50cc637c440d8707191a25c41c3805700b21ce440f807300e2310467c8651037e265426a8c7f195932362d88c8582a2269461c8c84988f0f746234c03885e210a465c8cb132a194460189a10e321abc3d78c8c99971b943f34c45890a25e41dc8c149807232c4ca86af02a226943318df1188a2674425881b19963334601897c99971c1c46589950ca201cc038807520ee1edc6464c03833605444d286631be2212c40d881f1a620ee41f489791996300c4ba4ccb82a2269446581070cc60dcc5d387e719962ca434986e49837004c60d4d319096041c1a087e70fd234c44be835906c60d344b8896d12ea1a4c5948ccb8afe332a698c07300e201d46a583f312ea0d1c83b4ccd909a2f6a622c8cb132a16d463c48cb9196260260dc1b71c85227e2ab8555113d248e17583289197232c3318151134a015c02c86c51246267460d897d188a25b436e8ccd13421cf469889990ca626146e0c7af1b8134c603a80590ebe1bf43518495099e154c2804ccd9246267446586c5183625f4622896d0dba198c6f88151134a015c02c884b103e1f943f3881b0e721d7c26a88410d4a1a8c2c0823d22422622622c363007e334a60dc923133a1b140a889a5188a10bc66689790e32306c4d04c45988a25b40a889a5109e024c048807300e201d426a848313320e148039076999b248c4ce8c4512da05444d28d4b12ea333442786631be2024c048842f12f2306c4d087af0fea457c4b883851d2a1212622c151233a269260dc151134a248c4ce8d4b12ea33343318df100e601c403a8b2b233a41dc4b687b722bd248e3628151134a248c60d897d186e36a260dc6c511b9248e36289230cc61f3c60d86e902a226946228975196310d49094c45934216cc0a889a5199a2e4a60dc6c5188a36a2491c97d11bb0d9c6d448cb93021b1460d40859246021446e80d701a62b423aec8cb0eb9306e4c0854d03e205444d28f7d0d5612d43528c1b12ea33342d984e3196200fc698899c9efb05444d289810e7e1d7c4cc854d2109388600b84ce983726040a889a51efa26746a58c1b12fa25b43668e21246b1cfc62c4e2193023df44ce8c1b12da00fc36685b303e21aac25a8e20a2bf07340a889a51c7233c44d083b9109a207a86fc4351849)) (q (ReplayFast.packedGroup 6 0x47ae0c48448a3cf018430051e58e3228728efc0a9028d476e1a691d7880e41e26ebc6c51bad474e02a800d2139471e3288df8a25b44b44f851c19a5e2a328c6c6111dd145d62c8916f8d5e368625f84a71b41457e1068336845f02f41ac822ea29320048b651338316416a890c1f12289446e22290eaa20318ac3b28840a1d71d9c42150cf85921dc26ddc3431b75431e1a38afaa17f01540078011001a247285bce4714f542d638386fd1e2542c66e08a44a14f06245855087837e225a830c5eb0e32359a82dc2c7133301544cc503980aa18b47b2800f001a465c01c8037067d40a676388069ffb0bcc7fe50138e3234625ccc7f517313df63db8f7c9ed7088c7b5501186ba45ba782c4551e0902e617c80b8a0131ee466850078db241826a5c3471b75225e3578896991f1c4c6a5476f8f86323a3b6c05502b2019a2ffc76d01021dba2fdc5fb00c617fa0b7c4d702dd3ff63e3918c91771e5445d4fa38d8a31927bec35722013dae412809a9ebb1fc46f44dc18d8a3702041c0210105070e01081c29e8f1f2461d4f338066431a795c2ed21613c163e290ce8173209405c4ee980623ff2735c7fb1e65380e17691489be31edc85a4de78f7242fa42ec08910b937961cf8f6a95b31fec56c4ddf8f7620b26dec653238d03663e280d896f71f1c5bd4dbb8f9a380a6cfc3592235361e3d98ee892431eb44904d798f5e354244bc7af112d35561ab9174894b1fd42524d4d8d8e40a21e4c7f50791352e3db8d869a8f1ee4808489b8f72226a4a8c6b512a134c629e8f469a4f1f347ae4d098ca64792679c75323812dde3e28b768f071ec43c140278f8a009a478c7ab11e133b63dc905a99ab1fec7954ae5857e2b92664c5331a9932f60dc8f04990702a48534c7180aa003c00680111191313e38c920a986f0d5c71c4c2780aa003c006801112592eae1ab8cfe9657015410886dd17722c543534905815224124d2c055001a00440078efe9343276c1088a84933b01545d54999801e3e8a4cac1e90d0126461f1881e93130db421a8336930b066c005498183e22e6a02ac055130125f646f857492f3004c0ef8e4292e30d0c693496d8826227e0fd916283eb182461741ed8c0634aa02cc5991e2d015602a805902a3124c257409390a2206a03ac60900e7178432240718b6235fa02bc70718c901560fa8989012626743678c4f02a2264402a867b0126267402b805903da1cec039807100ea41dc3d686cf0b6225c43ed8d7f12fa30dc4d242298f5a41da049c1511322015433d854d03da26643838093132a1ae43a08784812707d44c48055045225b4049889e92db015c02c8151132219ec0f6873b0cfe01cc03a8ff9036e1a9c3528773109625a62be87e48453015c02c81511322015433d81ed0e761c1c6c98b2b1bc907d602a81511322015c02c85690cf607b44cc873b045207d46f3884b0fca22ac2de41f580aa15a40fa899502a2264433f822912d2015c02c867b03da1cec03a8ff912da25d624b84ce92db05444c8807300ea1a9c7e2823d0ee6212c742496980ea005c0db84cf0d4d08a64ce86cf1b3e26720fac05502a2264433d81ed20ce266202ac15113221ab402a89890b3207d44ce86d9132a1f2425f822912d21a040ef856f00e601c403a8605243e149a114c1f5133a1ab402a898902a2264436c899504521a044b4c1ed22062662114c15113221b644ca86ad0dbe25b433b89610b3212fc2a684e30f92440c4cc86ff0e7e08a43c641f580aa1ab44c487bf0b322c444c241ed82a2264438387271905024621f8336811f03cc1b8833a810b1ee4684405599e626744c285a502a2264436c86df12da1ab4048808f010a01541a081ed06960d444be8969165616e44d081310bd61ec457f41ed868226544b68151132215a40398975207232f41b1817312fa077c5958d4b043a470c4d089a519da1f0c3a483131c9a07b202ac6ad19e626740a889910dbe1b642b48085130a16944ca896d0a9a01544ba903906e632f401f901b094612740b981bf03be08e411a91c305ae07d40688c71022105ce72191fd0026470a02ac98502a2264436c89950dbe25b435681fb02e625a401f8cd5046a25f40df8b2b0d022684383805482e705444c886df12da1b644ca81fb0f9616943568091011e0e2c2dc8131025e02bc068832906561e5c3d182f3080a1a542b3897909b639ac66a897c810b26144ca896d0ad20244047807300e201d483b8c2702e60bac3e581fb010a0ca44b480d10b723324095417392da01d4039807120ee309c3dc85a512ea40e405e8c0d007e066c088897d01a2352c1bc8bbb134a25e43e18172984f0d146134cf38d5a05444c8807300e201d42d887db189e41dc3d6835f0fa225b43de86db1329313e6278984990701544d04c4f8b6225c44be87db0f562c445638d7f0f8226544d289751aaa33cc5e549718fb605444c8835b06ca26144b8896d162207946414c438f62477a61cc6d32011089e3f78bfa80ab313c61c89850f6217ac02a8151132201cc0388075100e3a8440887990a4e0ee46218227133a0e2c9084c4382a2310c4c84c4f987226143d885eb02a22644039807100ea0d0475088110a4e0ee4621c31103be487a61cc9850f6217ac039807100ea41dc61c8dbb18860d044c287b10bd620146ff89a5109e34c2621c07500e6) (q (ReplayFast.packedGroup 6 0x19a983c37717754c1621c8842910b032418944578f561fbc2f5880b11e2115c5c542b187e20fbc033422589f2019a0e9c3d1056211743d9830322e60894102888503a54c0e3d2865b1b054c063828bf115c94bfe2ac855b11914bf637288aa9dab0fac76a52fb8f7a1f0450452f986de46d297bd2f7135e0d3c4d552f786ce0d544fe52f58c0a2552979c7ff0ffa286a978d13b041200e2917c5dd245d4bbe0de831116570a5c14048db86824bb419d91d30d56132400c80ff147e1a943568533066e10d451688db14ce2cac36c8adf13a229a416d90b51911236e516834106b60d944f589d103ae06f446d8315022e0942976c44524ed4bae39486d91f8a1a9493f81bb0e094ba60eb8310a5cf077c34052e584ee003a971c29910394b860ed83f9062d4b7e0dd828101023d3c87e52dd8ed6210a96dca9b0fb54b6610b82090dcd4b5e1da818502914b561f083df00cd4b4e41092d187da0fac03352cf903e206c1f68b6ea59b13a444052cb96261bfc57682a52593144c39e4fc98d4a3f2435352c78ed2212429c86aaa58b0f4476552c388520cda960c9d106ca28b295fc4bf0c32290295ec7c5226d4aee3d787b313dd4ae61d68e68968f17047848b46a56f4adc4ea86bf14f14ade35886cb13ad472e2ee8a7280ab01548e551ab80aa46aa8dac055236946ee02a91baa35301548d451b780aa46da003c055000d431602a90c4a13b015484e4b6f80aa2dba832c05520c9263602a898c95c301545704b2d80aa2cb2810c0552041417602a905c821301540844c0f80aa303a7c5c0551f153d8602a8f60801f0154007400d80aa0032008c0550021394602a8e509cdb01547364c1380aa304a60fc055183d2d5e02a8b5695df01545774b1580aa2c52023c055008d012602a804896170154585406780aa019a575c05515d52b7602a8adc95db015457652b5876a0ebc49cc18512713abe4268eaea56701544cc800d0022003c01d86a8a563167c6c050d58f5a4352944c05525114abe0ad8148a55b0dec7fa50a186b24282955c055218a2074151831697db01540088bec9c2f015431386291c2d3d9602a8f650c5a18ac00652a990be21d41778d549ecb0154316862b001e3d9449252a79086416c19f52a580aa079485c867f0a3646d2951c7910f262e7a950c7b301712e861a787a7174146e602a91b8a53f05a41ff529d81920e0c189529b880a2122837c055108621045d9818d088a41ba94cc05515ba1bfa94bc05507da0fac1d4806715de13e42ec4ec380aa004476150a780aa0cec35390a70d494a561b387daa52728245638a0ca52311041d782c310913b860c68ee09a2f1edc68b502f858e086a80fc1bf0461376e3e188349aeb30fc2ad8559123a1fbc4844c3f987e2a543f98a76987f1fbc3fc8a7491cb01549428ddb0e4e206456e872f02ba059c6ba88e5076a0c5c37b827b037e07ac47c8381070e08f412587270e0e30fc3528a9e987f1e7c3cc87930cd629f45188c3f137135d602a8d75250a376c3938a1d15ba059c40c87070f3e1e4c80f8317037e075c81789c8a03f35d46ed8727143a407c3628a14a03f01546ba92851bb62b743978a17203e1c9c0b38819252223e451152918f321e4c3e8528f928a28526edc055250a20741fc90c507d214446ed928d8e061bf4161827c9bb701546ed8d75103a0fa494292871eda289c86285110e061bf416187651f0621143168d889bb701546ba881d07d24a149438f6d144e285c862851107e6284c1dc85db080a1bf416487650ebe287c7c1844713f61c0c65e8ddb203f163c2d385a914462f844d64ddb8f26159405783150682376c4d6838b070e288c2b589c89f070154007800d002222926bac055250a4a1c7c188011aea431440c851114a2407c53986fd0ebe2b1c537488b9116224280fc055250a4a1c7c188011aea0fe440c83f3218a1444528901f108a135442186030a7a29bc3b385270c5a297c945c59119c2290280fc055145e0e7c80f87030dfa0b0c5728e690eca1d7c65e8013001e29bc2238a05171a274c1c48251062a1fa40928e42a51301241284e69858209f26bac05510024a14943898d14a220740b38b3314da1c1c2ed8d75140a39a453992890fd2163c719ce331c554a26400838507160e2451789b72256274a734c7990f26169c7344d758f3e0c5c18981bf06de0dcc4e98a730da235d2943c0550bee17e4862898ca50b01548d4881a91cb01541f488e513194a0e02a885102114a063078bd6a18307ec860527f8a6612542804133802e13ec13f40b58dba1a92050c87510be02d409980a0a4fb03e419f527b83b23d3a93cc01501fd49de3b58848a3bf060c8ef52758e1627ca939c615159d49c609e83b4a4df085c03d489d86aa2782442c885113949b6223844520ed49ae1e982d908b92e4e5508b92a4d312d466c5267887210dc83b52659e5a27ca07bc0f700ed498e2ed8dfea4c325144f340eb81d601da92fc62920ed49761068c24a4b716942b0525984ba1bc292bc2190d4949562f58d6aa4a70a841d7525196e22792927c5e51bfd49361bc8336a4971fbc41652498f9a15ba923c4ff099d491625f8bc4a48727c471f89f2a4831fc4403523f9ac627ca91ec9e305e6278291ccea113d948be2c886050c894886518915d1455487e50e81cd139148461a18357138d) (ReplayFast.packedGroup 6 0x32361088cb1191a26ba9b2c5af06c20d6c2db87bd0f7e298c51989bb086a4ab22d7c7bd0b5e4d74522536384120c2a9b0c3bb186916be2d787bf147e4d762d58868a65b111c829c0ef067916be2d79052a63f234c98bc7091f4546be07d9328a0a708442db879b0f220c2c5e1844520de2afc66c85570d4e1aac35687690022234446191af11a52f0e185833f24fa4ca49a980368b5f08442db830b173a1114956876b0d4a1ab43ed85af0b5626c2185c447061516de01287bd0f761efc3ce879114d62a244fc931514ba085c98b833b067e0d045e1931f26ba28ec51383bb0b6e277c1bd90528b6f1eec3df8a6b0f7a2a2498a8217262e0cec1a085b714ba4cb45264bc38f761ef454487bf14d64c5410b931706760d0419f86a70d561ab49448bc2a62f1eec52687bb0f7a2a243df8a6b262a085c2c486a70d5a297407989c30b5e1aac98b8a81157e31f44ef535f8daa36e29aec4cd1ca210ec21e89a4a513236c944535ba0b61a9a9acc6db0d4d4d5e07d8433067d4c7e266843308624c7a9aac35f26954d4e26586aaa6a310a41d8534f8db64d360ec8b16a62f03ec5ac8d09151d4c4e36a934ca513063429e82c9153b0034008890891b714f40c682c9001d16de36a8a4c804b1eec3de8a9d15121efc53588db004a4c4c2668a4d0b6e4a244ef86d5153a1eec3de8a890f7e29ac9898a4d11b6270c01284cd2692237451d5289842e0dbc5d681d70312474c15d92888b6f1eec46d8a9d138600943df8a6b0f7a2a2498984cd269228ec1b38a4d0b6e132c48480f9175a2e3c4ef53138f762a743df8a6b0aae4c5c9894bc39786163298bc7bb0f7a2a745448ca10d5a236c4e1931714760d9c6d48a4ca62f1eec54e88db13864c5c3688a4d269b16dc63e5317953a1eec3df8a6b0f7a2a24012836d086610a49a4843111b6277c1088bad01f21aac5ac931700f6075c94481bd05c60a029a4c433133a0db421891d306754c7e007906e804b1eec3de8a9d15121efc53588db13864c7c9a480f924de277c1b4855514ba24242d7802519414d2672b9314a63f132c2c48e570aae24225acc7630ec2474a54eca9d263e236c3de8b589127224c43b4b59888e03ec19c836f06822d649a0c0fb088e395c2aa855700ed4cf627f928ca66b49641d7526f86de398a837c4cb099a003401d4b9d842e003c3b48af0953b2a7446d87bd173a2f2c51989bb06ce16d44348a44973b2e742028a9d1796236c3df906f136a28b45d6912913a142ae008800d001e0062837cb9d088a41bc41d89a5099a15542ab926f0d5541be54e8bcb173a111420288db21562d5483788410ed2003461393351d8541be54e8b9d21562d545e58445080a236c41f862b20de309c99ad129230d42ae5d9899c973b2a7419c836f06820cfc46d87bd0f7e2e745ac87cf0432266431589d11e024d2a5ceca9d06720dbc1a0833f11b62e7410c90ab13312e763de8b59937616d49a64a9d8f7a4cd45ce88db13764c7c07c8a9d06820d9c1b483371466275c9a49337150e4274315934e953b4cd43de88db268228cc1b689bb0b6a4cf43ed8a9d0da22d644eb534f8f22212482d93390aa62a0c4538a6ea67b1ef499a88db173a4d04519836d26922a1c4dd85b507724cf49a6c9d726971b443ed533d8f7a4cd45ce931f01f21e443cc9337213a18ac99c933ca6930fcc666884d15c611fa9a3c5db20194d063de933511b626ec2da819b01a24d043ed836f268b1b444eb534390b221129a0c10f0fb602bc54e86d1062a07944eb4b9d8f7a4cd446d89bb01a2101421a83311466066c1b385b5173a0c4c057810e973b28cc1b38b9ca67f059c065533d9d962a0a99dc25904ae0a6c17353398eca212299bc36f22bd4cd698f9329266a1aac266858b25da474a99ad31f01f20cd410c90ad21394cce72180cb266301840f5532796e22862991c29b05c94c7e46d87bf0f7a298c4da87cf26464c7c5168435242627441b4931ca64728fc35686c90daa29844e8836f25494c7e3df88db136a0d9c3e7931d9e021f6a98cc52d099d236e3df837126324c7498f932301de03cc994932b213a4c9c03d82170d4a1aac3568539147e236c9968a4ea65f077c18a532d8b561f6a993d32301de4c741b89319263e4cac84e932901e6132499386ab015e0cd442487bf149e1f3c3c886271532327452f532b8432111419b5327a63e4c6499180ef26521aac1089326a6531da43b591d2a64f4c7c99193190d560cd4424837126324c7c99180ef01e61a8c3558219263a427499386270a6a14bc60380170bf60c541898dc3213e0ac2993c6ad0f7e2744516836525b54c8e98f931d06e20cec5b382170072155499187cf26354c9642c8840a6474c7c1b8833b263a085c01c855526461f3c2dd5323a6324c7c1b88b670672111c5e5804b0192069c097532183ce46d4340531fa63a0dc43de87bf14c6023c52a8555007206dc18a80af0f7a1efc531855314de1e442d38c9ca63b1ef43df931d0aae298a98ec37101da0cec06287cf0422155c98dc04b0b7604b298cc7bd0f761efc5358a89011e085c98b855700714c5e3dd87bf0aaa29aa98ac557262715544845311887e2122987c7c50f494c3615c82e4a6171474428930b090211f40b1839100ce0a6473e83b2a617147414f806721ca0adc1725309871e11f423f82e302c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c031850f0c0618848de8f1b1d7e2f7c40d90d3019a1f743ef8131275e4eb472c810aa76b12fc53253ada75a29aa9d7ca8914c64e0665a8a829e37180c36f804b0db2004c9d78f1b0b1e4e049d9ca4b14d22a348338a86a7034e1c36c840527264e0441893b1949a338454453afa75e292c5348a870b4227029d7c405270e4e4c9c08831275b293454485a1138539663e18e58a757384c53d865914f13c6e040807f2756114478d8eb10722033409653ab885221547da53a594ba164453553878fde1fc45475381a7424e4a9b5d3991bee01fc35693a50c4214e429a853d237a4e6c9cf85bb0c06101435686db0096175435581bb042e4dac1da846b08ce0f741f191d5270e4e049d4ca6914b64e9e50790e313814e0654c9380a74b4e149cc539f95324e9454a8a9114b64e7c54353a595324e4c9d0922927472a2c9c88a58a7431f2472c539f8f862c429c2c5530cf237dc00b84af270a143c8de85d90bfe0eb434e81bca73b183c533539b9042206c1f18856a7170c4418b8387019537de0408017087e189c9c58df7273219e436c86df043e06f425783ad0a1e17629ccc01709614e5e3d787b114a54e569ca85910b3a26ca9caca4f0b5226d29c9ca4f14ca4e462f58f5ca71f4e3c3e687cb14c54e3e50187c914114e2e9c184f125a54e0e2ec83a9104137de9c1862700fe37dc5d88679085e10fc00b8013080a1ab425786e700c6143c8de85d90aa60eb41d48105037a09141238311019a4e2a9c6ca67097e34ba9c5c5bb153204b49c393811472283c5348dbb13814e063d99380a71327fc5058e4714114e1e4fb89f513e627a42f58d64a70b19e400b84af0a1e14542ec853f075a134c34f81bca707189c6fb8bb10dc14e067a18a0d137e352c533537f95aa201c2f58a2aa6fb009450687cd14cd4dee1f68066a6f32c04192537782f2230a9bad1b924e14dce0c48183076d4dae1628450a5f72a1c2f28a6ea4d3018c03284009d0304c4762804a9cb7009435891449abf00946af4db983ca0e0418c4a9d801e2a7262bc2e10862120a458caef07ea17e44708429028611f4240837703491f063da8668823f1ea462b4025804a1f0408f47bb80ce0ac444245bf8a2246f20f6c75f1091047e72d87bb142207b42df811f140116fe315862d232d047e3dd8a111cb64bec0f6811f099a465c2df8439116116fe97d87bb14221e442df8a0f24d221222dfc7bb1422396c97d91a71161047e3dd8a111cb64bec45891a7141e047c2c685550aae00dc2df80f126522104355884908de11cc10581b7085e11b44fd831113c23dcc0258f2b015e04c22dfce5b0f76284497d88b1234e283c08f8553140a17942ab858d0f2236e407e411f9cb61eec50892fb1162469c507879b023e281c6e089fe823f163c97d88b10b7e047c9b58e8126df082c9ac536b83da4bec3dd8a111cb6469c507879118d649a63af8f81a3ba282a740c9c71eb64d2a635c6a30d561b6c10d411fa5f6163c3dd8a111cb607b408f80f102324ca44ff86a30d561b3c36d821b265e3dcc3ed45bfa5f6396c3dd8a111162469c50781ed0f221f3c2a98555140a155c49485e50b7e4d3c0258c6b232e36e621c88490ebe3a02635ce5b0aae1eec508855512524bec45891a7141e1f3c3b48bb3215a1aac6fd846f08da11cc0db89fb062204a44f08f73015e3caa458c7c1004a27fc3e0802513fa396c97d86cf0b6222c450385570aaa24a49a78c05138d2f8e3c28be309bd22c601287c11cb622c450085dd0aa62812458c0250f8216c46dc8a008f7b06640cd8f8083db1f0401287bb14224bec3b581ed041e4db450389ff0b6215349b586c318d6137c9348a0a83db1eec3e0802514224bec72d87bd13fa469c50781ed13fd1ef63e080250f79109e45884269d03358c50541ed804a1f043dd8a111cb64bec3b5936f1d0228142f081ed10914dc638c8ea0a6df1eec3e08025142210dc4fe936f0f7b271c1b286d10f794dbe3e0802513fe00943e087bb14224bec3b582c526da281c160936f0f820094361879b0f2219a463587070dfe282a9b7c7c1004a4daa9b6c6db0d494dae2538a00a5b70b1410d526d940e1b244ff47bf8c5a1efa6dcc79119811efe31589988f7b36e44ff45b78bc234ea2d7c79b0f22383a012c5b70f7e16bc4e886d1004a1ef44f54ee1a29e29825e1c187076e3b8414b827e8f7b0d7c96d45b78f7a16bc2db80250f822f0a794cf2913812f0e936862b26d620f441c90390b17086419f8bc30b163d329b5d26d0c5618b49b58843088a26929b5d26d0c561dac41f9038a4db155c936936b109246bc72b855500720cfa9b5c445088e20ec5ce89a50aaa01ea9b4c3350d5549b65d98c09108a4d9c7ba8405087e1114223926d1f062e740068c271a5222ca9afcd3b14652cee59d881f07ee2dba646c0f306ee0cf23dec7bd004a27c42d789d706be4d7c52245af8f7a16bc6468a54a6cf111422380109b5326ec6d48a44a6cb083419e4c8d8b5e16dc3df8c8d149d36a636783611b5141be1bd932c991b08441858c8d173a11143b58e570d56162c93b4c8d84220c2c5e1844520de1aac22285570ed2004449845af8b6e1efc01285af13d61ef44f88c8d06824d769ae89e6991b08441858b67265646bc5ce906f0d5516be2db87bf0b5e0d041ad836126ca084464690df1459) (ReplayFast.packedGroup 6 0x1f7c8fa4b97972e24220e9c10b28823ed4a10946f0d5a074c36c86df0ab652a49138559282224a446988b3287a2322913c4290ab24bfc496891d1212234c4598753244d52a62ad843f286e465c0088c711d86234ca53c7cb2879074e08581d31f6950fe4188908a7a724c4702801883a71ab40e993d2a3eb154c2ad892500f6526c00c88d123ea23229e9c55b0ab2154c4928931287e00629e6cb111261074e21f844128de156c2a9937d286e00445f690ab1c0a24c20d9c1b303a53ed69e993cd1f6952965478a4d15122cf45354e25948e27645418a651c4a26f2a51c80b0bd63bbaa4eca8f152a29347238a88a917522c52d87b913ed522e3d987b113d1520ea418e1d017228844fd8e3f143d520e4f189e113e650944f854659516520c5484fb58216522c7da946f2842114a8e2ca1f238a27229e3c025280e2a4a7dad3d30862522ca3794410cf2042ca4e86d90dbe0874a4994a328ca4f1c1bc8b29062205cc18a846d02323ed2a32c4310c422a7485f934918e21f0ca3254a38db20de433c85d927d60c54a50c553278d527e2a8853ea93b522ca4bc6ad0aa6525aa4dc773134952665118a931ed6276aa4bd42915324e8c9148b1114b552565128a95017227da834d06913f1524e2878491095d52463a48a1ea91f4f7c1b6850f062a4fac2ec548ba7a651040858437086a51bca454b2594062c944e8548d85620c5aa45d4270ab2154c2ad9437235a42ac48e88d3114a24c43e682f30f62522c36c8e3f18e1522e85586ad1c0a2fb290ec5910bd648729e9d46f02164f4ca10844ea913286495089eaa90f27dc72f89c0a90b506c54854839492391c5425481804a1f4aa3fc7ab0f4e296a712c4bf1c4951f68fe833aa8f71c2c54753d382164f4c41e881b28ed51e652b8a4f147a419c52a54778ab2156c48e88d3272224c2a3aca2d1452419c51954738ab2156ca38c93116222492a37c07f1c164fc2a36c025274551ae52d88f114d151a69d093faa8cf1ee404d5465a8c2518c9508a21142a391c50f546393e2279c72389f2a8c3297451387b10135517e54a87c3150d4f4e08593d30ab2156ca108077089151760408448a7a7042c22385590ab6516c9e950c383f6430aa2dce0b092201eaa2cc09b28a74aeca29521fa43e278aa2bca11069227e2a2acafb14d1514e53f87b713ed2e260128b88a8a328c42958a80a89f123c267544d815203faa25ca8d0ea62a1aa24ca4314f629e48338a60a88f0e1c189544599c2299a8adc6dd22b5510e01b91c2a8831564258543fa8523812a1ec1fb15d12a9e5538a0d068628da553caa1154d50ee515834f140150e670285ab147d50de2ac855b00f550d65408a5d28672a3c5268a950ca63702a18c7b50f5629f2a17d42f0ff61fdc510542f944e1ffc5475429804a50a4549542d804a2a143e18a92a857453c4fb53eb814a4faaa14c7c514cd509e7a28a250ffe2a32a12c2f31c7d4e8e9d18a90a84702a407f93eb026150862ac855b00f1507e52e8a4d151224d4535541d8f3a1f0c52a89d714f227c480889baa83700946898a5aa833296c7028a68a82f381452b541580c601941ff541394620f444f75411a7e628443e58a88a81b50343d387b313e9503e2c084cea81b2a443d689f6a8170b6c51854098f6e19ba9ffcf1327fe29faa03c0250f8e2832a02c2c5280709d40de54018882110c00753ff8e122a329f7d0e3137d4f0e53c8cf314f54e1e9c393c28217042c9f753fd9e421fec51253fb906220bc3a48df6a7f3288c50b8fa113594fde16482c10dfd4fd63d387b114b14f0e9e18a94a7e71f0c3e38a08a7834f045495397a72e29fc3da8a5aa7df005c25884af0cf2143c9f793f1831a06142ec53ef801e267416081bca7db111c222800ea7d705640a353c7a7421ab436f93b327c61ecc04d8a15144e286450f93c714414fa65488a2513ee00943d6809aa7cf00943e853e5950a2924545906714cd4f8e4f889eb13e6419c4f3410b802e042c27884aea7b7275c50f8a331fa227c29ecca5714aa273c52d8a2b27af0b6c3a0870b0f0d04b6096812f02be03329eaca63145a43544f553d1804a4f44533539994ae196452a45a18f4e3d0a235c4352649042e9cc86790216020403f801700264f54229844f27b24f5c17e837900c601940a385d90c06188429e86fd050206f40f8833501264e8403186df0096004c20286ad27663c842358311019a1684096858f27c516869d0939527624f6c3d8809b142a286450f85a1135911ae9d98f21080a11ac2c793a127c720c49d853db94ae31d452a53b1a76229aa9ebc10b273201fc04093d508a619e49ed853d0dfa4f5a9f0cb5710414f7e15893dd86da0c429ebc017095e4b649eb53db80fe005c00993d3a7a617629ecc6790102005c75e8217095e4f5e0de8065050111ae934846b025e25e29eac10b00fe005c00993cb27a7051c03184aea7a300943e48a84a79f17ac52953cd904211b440d53cb8c4e17629e4ca7b14c229e452193c7897e1dba9d0d3a11cb229aa9e2c7a70f5229fa9e1c7ef0fee2a329e0ca8b19e62a129dfc02524511bb63768a8aa77b2a4c5888a5ca7773dd44784ded804a37b29dcc38925d14ede72c9088a70b0e24188536b952a183c5344f1b8c1e29826fbc60f14c5042e9b58df7002e004c20293990cf21b6436f84af270a)) (q (ReplayFast.packedGroup 6 0x55be524849b14b216945428a490d5a153478b8f90aadb16840a0881b104250b442b83f32962154c3568e7aaad750ec3ed55698e9244da550d42d1541559e3fd852b20ae20b2ab2d4b11a653ffe4e48fff13c5558e50a840d14511d4e418875329f155864cc91d306791d4e3a993bc9cd739ac65c8a208283154c0a054db944202e44f941418b420504a6d5545815200daa6dd3f528521ab4a6d4cdd99ba289aa52ca250bd6285a9deca1f081a28ca7dac18b1f694e769ce8a92a76b52945494fb5830617626bbc3b91d953586a98882c83032a4c3d38a9482831ab425885a11aee05049da86db1d7a042ca498fb52a8e1bf4a87873f228635844298481030205ec2ec4d618aa64fd49e38a99277a3584a6cca231bb228320a0c141276949a601b8039003505060858ebd29263ed4aa387031cae05040c585d8a19b13f48664f5986de0c426bbc5a10d5a49a42a993c715324ef49fe93f51eb235da9dac5a1028f524c2578fb50dfa1c0ca9a80630026051c03f8774a4d3042c9da94d924d20ac41b6850f066e1a7437e54d9a76a042c37394d924d349a425754d985620fbc28794458e064a340dd8c248d075414341954aa76b505425752df9456466451c4ab79506291c44a93b509bd168625885a110362084a57810b0aa6156c54c92df29b22224a8b86030c4e20e4a27954127a212bc3738e4b2a8a2adc52494451509557e5318cd71375552e19f89992aa600e2a8bc8492a2e1762a6cc10b2086551a96fc4b10b42154c54c94af0216126c356862925be07b49e894930e0617640a08ab729b10a2e3c6828b0f09547e4d989cf1fe228aa2d0c4b10216547c31492df0aa616826daca331b6a275aa42c6fb04e2176409c80668b434fd4085849b0d5a524c38185d90282521454c85a12a95557650c95491895556e5248a8514ce12fc34b52df8c5201f403f86790aa6156c42480770ee21a7425781bd00ca4b7aaacc3d11425553e4ff8a030a9a553aaabd2a9159d3bb60ad8eec972300945c84b259432280c5168407164955564ff8ce11411553e4ff8f171411547e08586ad0aa6156c54c954f2086513ca8f93d1279a1d9ca88d51128414f365f6800f2799554e109833eaaa329545278f471479553e2a98a9927ea1ab4a36d3a328da1f429fcd3f9142d55367a79420aa97466452c53f5a7ea51fc54855498bd6293aaa3d4931f6a54d400753f9878e27a2449d3f913c5074644981d0aa7354e4500540ba8162752aa2c36f2a09550e1798a0caa8326947a68efeaa7f1edc182553d8406037c799553b8f52294aa9cc407145554de3ff916c9aef288c9ce8d771419051e0a392e50a7a1762a8cca532a32296aa9ac6fd05861c0aa99c34906c226aaa98c7492a5f287c66a8a0895432a843e95377801a42fc638800f26ee2a72136c76704d954b652d89f718ba2702a95ca2514d22a1c54a95298ff64a02a93c1d50379549603e8774aa47204440587f523c9548638c8dcaaa3f07b475e84d50c5220e466c86ff057e269284ed09d289b083419b833f06f65132a8ec1e10621546e0bc8a06aa3305e452a54db9532536aa8bc5371c1553fe9ce94feaa2b284c20989faaa27288c5068cd51525544697286feaa1f09c438141418306050419f81bb00ed5436572833ea7d74fac18b550b94d22a1c91ecce11495387670e923caa130cfc19b83711e3d541e53294f91715541619c8337006e084c8e9550388362802a80c4c10add53fe5118cd514194276006909d13320cfa550caa1154e2782a7eca250836283aa7dca1d081a28c2a7cca21081a28d2a7bc1cd13ed53d6a37880b1ad638eaa79c82f29e31d243a18a82a9df341c51454ed870a0c4a8bfc43b22fd53ae5438b9f152953a6503834913dd539e1398702a09b41345304db78c4e1d946db54e5a7ee09cca71c6ff0e0613f43ba53d7a7ae2a42a70c18923a5537e3858a0aa7af2a2c4ed8a8527ae28daa6ec7411985536e3e893a2a913522453554d994922a146d18a66a9af380450c54d5806a0942a69c84f174953462e4883f0df9533e5118c4b13e9304e4288c12a99b34dc4d95467944e2974a3389f8a99729744fc94c99a8e270aa63d4b10fa1531651f8a651c8e298a085c5590215530e50b8a5d017227a2951ca5d25462952a60cc4b247d52fe18b831106e2032aa5ec0bd0ac552ee2c98b10a973059c0b4831688a701fc22954b79ac62882a5aca1901b626b2a59c2c91081042e60e810aa9631eb43d589e8a95f213460954ad86e20c5265fc271197e003aa55c3c707822792a37ca1d28832dc451853c590aa2e9a229c08108a54a265128a0f14722a1c5c689dc9a1f1aac9d54b978b3629a2565d3c514fa1ebc54843a790a23e620e9d3ff100d042e0e994411596042c64c83eb07da0e9c033850f0e05042ea37818d03a62b2c9fb94ab02161014a4986fd0a7a4a2400890bf0fde343c5cb54ab83a651bc41f85d30df951bea2081d3292651baa54d1b9062d2b2ea2081d3021612cc9f8855b28de2b2c37e853d002212c2565c2c9159601e2a37c5d9075a1c0a5cbc00d17da00945cb544183a6042c2ac8fb4a707156c03b4fb5a9263ed425752278f5a1ea44f751f5940e0d544dc4fb580ca4a320e9c10b288251bc7da942103a6206c41083eb07da0f8c033850f095a156c9c18039006e180c41e84510676) (ReplayFast.packedGroup 6 0x56766cf8930a8b7248449453d787561c0a9d8c209066e092c0de53af9416104c51a4d339a664f5a7dac143076d345e3298d169a2714e429e86aa956f08540074093812612c2259c2eb0217453c4e34093a8b656442ad85530126042c35686df292612cc8de86fd0072234401b92ff003222cc39f833f097e1f246ea91ac8967516c33c82fd00c6154cac894930dbe156c04984b30216126c3568d131d7e206c42587dd0fbe561455b93a1019a012c9d781431f6a176409683390c0632e4a3b53afab0a4e840d38e8101fe0ce4a3b93b1275d51de5448a4d14d6284486489c29a27516c33c82fd00c6564404984b302161ab4a7b8d1328ed556e5088e2585d638fa689d48b0ab6033436f86790aa6126c3568d132b0a556c3ee87df109e069c7408da31c4a5674a314e25ab0a3892acececd0cc60f447e18e471451556e42288430c4e3d3c3b854f78ab6154c46892ff0032440c469545ba8b612c2a5dd4f713b951c603c807b00ee526aa36ca3308262822a2dc55b0aa61ab4a5d84b328b651c4a498093237a50342a986ad153251b29c9d39314d151c62ad85530d5a51c4a5dc9251262234400c8025297551c60498821292619e408591bd273656741db81bd0baa1a74424545b8aa64f442ad86ad153251c42a984b32ab65034a4980930d5a46f454c93d128b556961038925167b234459e92feaab7156c2a993d10d5a2a64a3886792ab5568eaaa8a02aab7524c04991bd0aa62a6441084b327a2042c356939b2b3a0edc0de85d503e2212439f94c72ab5568613d83b69d2746e474994a8a787281c5188413278512ce60e84b2967b006459e88d2840f003c1039402896712cc2585517a7564ffc9cb86692a2d567e2f58a56aa2f4ffc53c89d51462537453d4d13828618a4a8b48c9804a344a28ac5d5076d12ce049810b0966156c5ef86790a2a1b6436f82fd00c655ec464959b28ef154c9d993931b034ecca4e94f11c0123265ef849b0aa6561446494772b3a06f4acf8b731b020344ad08a8714d245ec52555a1ab0a1ec49c98a5522f628f2acec3ab04ea545c9e5959cab3f087c0dd8f4f076e17544244d81ab3e2dcc1b980d1062a02bc6c0559fab3e2a1c3e48a68ab3f4e4c3e491ef94aa2a0cac18f5c9b0356148f78a8714d2360452551efab0a4e4c2b38a551b0228f2464d5850ab646f438188d1119200641d591ef0bb1525e50087b1141d51ce54a87b114b9481e25f8efc8a2b19e4049810b0966156c5ef8515095e018c903959f292e1ab48de89251262234401285a528e5500ea01800eab3f216426a8843108a4b74a3b87692b3b18a4007539f941a28dc20993c0a40f0f7485792068a2b024c5ef810b0966156c35685152b36154c9cf559ba37a01ec9e65465a9e24e1c41653cd8dfa54d43ba45158126042c259855b17be12bc28a93f50d5a154c26993d115324f34a2dc7d128c94f3654c8db72a6a46f403b93cc8967143c25991b90cf20ebc1d894a9028a1db4139826f28b5553ea7d93c2a9b7271c50389e1229e282a9bbc09b29b628744e4914f13c5477e7da80fe9e4b020479251c580f201ec03b93769bbb2a1c53f89dd141e153e3a48ddc88f305e450e414784320cda049c093096105064e38fd113f9024e23c81410dbe1b6433c854f02161ab417e8c1d2926018c0328093028e20841fe85532b0a4e848ef8feb2b2a47129d8cab70ede31d4aa7958103f612fc4e851dfa74250bc5b991df0bb2180c84493b0ab3312fc0fd87490d2d565e3a488d4ab2b53c456c4b09938a2c244f0559397ae27c2a50ca3514162a0c5c689d89fd7289c5448feb13bd11e60a086d90cf2153c08582fd183a051c23c548f878e226a23cc06500c6307433c95932942524c36f804b0db219e41c2950d062a154c2ad80cb291e11e43ee812309060b9415b82b9037a508223cc38517c211e48ea8fb5025d523e9d094271d9e523c30190892939564e03194152a1a528636c94a0aa1b156cabd454f8282153ca8695918db212c22a7c1411096206c40e85190a9e2bbc15082fcab1f287490f8897143d56364ea8a31171a281aac0ca47287a2732abeca33080e2822a86d50d0961551e80989e8aa1b050408586792a1a213c42288430c52189caa695470ee15436356849b02160504a49867905fa154c36f855b2afa522c8cc80652b0254328ccd585144a466450b550dab0a522ca86856114aa1f2452755859fba28fc2d28a4eaa1b522c96f856114aa273ca869584ab03154cac594a52b021f24ac4d58314a956060a085532b163f7436f95812b11562eaa48a68ab134a242f58a552b0f273c5159585971a2802ac0c67905fa042ca49855300ca1ab4ac0950d947a295452784bf1a5e15d452b80d12a1a1c0aac1c5eb150d560624d85eb1b4555fe1bf8338aafb0194031957b282a213c1c28ba510860c5472181232286120aabdc31706220e2c065556d87f255b2602cc050b41050660e81409acb359446955799e42202ca558a2713c6373c50955778fa60d942d05575945638145165573901652ac4f18d3b1425368e5438a691b46292aaacd4ab2ab2278aab7c80b100e1c2c71d556d8ab652fa2d0c9d11c0a273a0a0c4b10d5a16840a0881b104255b436d885707e655bc5118a5913ea1ee404d8553285155be0128fffa962026c7ff556daada55baab8d137146d))) (q (q (ReplayFast.packedGroup 6 0xfb409e8727285a1ab42a983b1080a4f044a487f7282d25265868405076108962068cf2840f081c526818115262a242a9894914d5081e33a962b2c5e58c4103836f2c51081ea1f9631150a50b433a8a91040e288c3a4962f281a27d42a98a671336256c48b93fd105e187464d8225078e3aea112c7070e421c7c340887503b2078c0a58225251958c6b15962f287e2a44a16820714464a844fa8a850e924ff44179137080a28dc1b695d129c60cdab17d43f150a2a2c52490671f2158b606a8f32ac5750fc5428749040e5362a1fd47f287d58a60f28ae10d01587e0768036a82f505c53255d18cee1ca48da55a581920c62a7bc65b0d1d538e02d92590426538aa1fd42d0d5a50faa26c553153550fe2a987d0a873279c1a489fea7a727a41a48a00a76b3b2c560432986a20ca29cfc0b11dd149660dd805a8fa32a6c3e84ecb86be0da44d446758cea024a614c3c71851081ea168bc90cee081c394906524b23b2a931d2d526a1496609e91b929724962765cbc9040e4194394940d027a1c1ca168ecb15262a444fa9263273e4b5492c539f95263b0451b5259a092180c2ad8559076a0ec413d84051aea50fa824c5d90df20ed2765d40d285a389635695d0967b13743f78a87141e28e43a491e289bb20c4416874928d9081e5e4867709ba2cf42a985ff270e50b435686e7276a4be4289851d0a2e156c1038ecb27825134202855927622492103d61f040d2cf626e8bc90cee19d43738d351c4a1cec289851d0a2e52749cf949d0bfe081c3019387285a56aa103c55b0bb2050c2ac855309a614fc1038b3c9c4b0194030932107ca0a64a54838723ee032a586d4f1161934ce1ef8299075d2a867128a0c89bb2a849c38bc9285a1b9c26e8553085258a49da873b0a26147428b962b0d5a51342ac93b129ed137669984dd1d97180ca168e7fa0922a4a26ed40d285a1ab426e89f71cfe283a26ed40d285a496426e4d338dce17fc5e486771a661cec289851d0a2e156c2ec81430ab2154c269853f2b4934ce5508bc907be0a6469993d3075d34ce55086e715865034a1686ad0aa650e47a14aa1a70e2f24a1686ad1a662a842a993b52c521cec03185130a3a145c2018ecb289a58ae30193b6a89b156c2ec81430ab20eb4a268d2cac530a641528eca95431ab45504ecba70e50b42a983af276a1014a794aa1a81a4e1c5508a91151658147654aa1a81a2a82699d40d285a1ab469955b1ab622a4ab13ca4b2c4b17ac51e5623949612fc534562192c21bfab0bcd9d14b9582621e843b001d2f265e480930d021b9c0f19608a8b701ec03b8079119e5584a2d560995de4e6a9e9c405278135de5ef81e715dd2f265e496091aee4f4ab04d1bd04f649a427c84fd0dfe07740338775027a4fdcad053d38ab243362ad89249aef50b404986ad219a1a040ef8d76a19b2f249e990cd0ba64f329e9d40d179250b435687d10ab2156cacd84fd0bae4f4c2c7807700f257b4b0b53d384f6568437f93f70ee949a68de827b037a13f437f82c70ee92f265e48a95030250b426e8a929a3b15642ad890889bb2a3c54487410cb251ec356868f0f0a1f4426e8a4c97932f240498d1d0d0135de2ac85530ab64f4a5e4d4f1270e50b45e48d76a4b34e1cb0f4d77a4d22a14545865915221c2ca0694f1270e49646bb83aea4d31b9c35696212c3a0764b1183b7075e051409e96090ab2233c934945aac47508413f56218dce024c0f18680ac3f180c844561d81261a02b0dc3830f752fb60068becac3315649c15617801e004400690ab0b3e2342300d0e50c0158569fb8eb4a4a7494c0f456138fa21f6c3d389dd06d22702b08c3d71015479e03291e6ac1f28dc69d89f4ac1b0ec41da82c104fd582e1a282eb010958261508402ac0f12fc52455fbabf62bbaaa7d54f1501581651b83d113e9580e3078a4eac03293c3ec8a3cabff3cd466e4c619442289c50f8a1318c227eaafec9d114c6299450181fb1c6d57ee2e790bcabf301e43b855f7804a2a143e58a0cabeb153451e55f3a37255ea049c0930a32156425755f1939e07ec50055ef9c6e1a5c25f8a469bab12fc6ea4d2d8bfe134c29f8a9d001e31c485594f111a234b446955ed807600dc2c655eb852e1c0aa1ed41128795336a668a3ca87b2a244ef8a8f287a2842af4d2d50765579e4e78a5714a6453c4f455e5a27227c2af1ca4719c22a0aaf0ca1519c2287a9bbd46726ee577e70d89e90f6a27baaeec851181d576e24087df08f5576650a89cd148a27fc4ae8a28abaf341c52455d5a9625742ae9c857000d57463e895b98b4e56e2a9dc6270c524b74008426b87d609aaa18d4312a762962049c5590125573e1bf91deab87570c4fb55cd909e1204ae5d143108556d69ff95b4ab93289454a8a692b8f1f1404d55c58a7a1dcaae1ca5b13ba29fc80889c0a8eb51d451a55c18bd62802adaca8d149656d453f55bf87ba0e14ade542ba85629fa932d2651e5a33dc4ec55bd875e0adc23e545f948e27644f98a57001226f29f5ca2528be026a444c88927d53d267a48a90ab770d4c50055b98b6228f2633ca0118ce26ca3a9c753105956de38495b58e863e8aad9c9e9039a273aad5ccb92b5556c65068413146d56be5ca8a06955b2ab41a78353139556b610d8d12ab5728d45ca8a0aa7934f2454055a994162994ad3d0e31379) (ReplayFast.packedGroup 6 0x1b8c2ac855b124a4fd45118a910fea1b8433a820703b21a046db87650ece5b045f64db78dc219d437185590ab624940ec86810e0e4fd45118207298e134c6db52e38412549c59592e2aa1f2bbc2e6872f2a1d59e605f9678ac57037c19354c7ac562a42977c43708722fb2712d3d10f491b8e71286e30dc219d497796c52baa5b7c57794c72d8e077caa68770adbf1ccc0ee8680a5df389410386e30dc219d4a6386e710823184424855b0ab252bc97781e528ba1a0439888152dbe3852630caef10263182a63c5531532009435694c6adcb28ac4f28085135d5b8e29b8502adbf20845b786772dbd5b865b788210d020a841fe56df82b20c5ab6eca6515f626f2b6dc19b137957e60f28d52abab156c2ac94372bf14bbe9d892ef006e00e45aa52ef86de075c10492eeaacb2a64a1893e6a90b1d04531545d80fe51729d8c44510911b8e71293b10dc61c9c10386750d021f4ca5780250d5a55929d8ce25004a1ab437086750e4e1a040f295d4a13b1d949d88add0dea176409c815b213a20ec40f53b18ece1d9440d88211076392c8fc91d3006e52149d856d98d5a520254bc025152d5b5e50096d593c2351c4d556d3909a0422b68cfff2d9f13e437e56cd93de19444f856cb95de17345f856c986e203fab63c55b0a6e50dc2ec81df11115b1603f807d0ee139963b28e64ad871ab49f34e7b804a39eab60c70720ca1bd440381390bb61762b5fc1e320395af632d865d10be3ccc157856e9c4b3894356941a9c4b1e9c0128e24ad77589cac5958920ce5a426dbc841109210e421b847108de5a844ce800f001a19dca6a44d3810213f4b5c87050dfa09f439480170aa236dc2a984d2a96f5304a5b56b989fa2fc2235c46b10915a2642282c92d115ade27e8efaad6b558407791f8ad672bac14b83fe974328c45d08a06ad6305fc0c4812e9a87350ca3756af801a003c38c88c2ad5b29e450f958918db1c6463656ab886e10e485f5419804a5062b54c0630a3a32dab53ca5b14d2331c4fb56a594aa560cb1a56a395364efa914c0250d5a48a2b50d3f72d3f1bfc65e8680ad3b34644ed569b8ffe1e92b4cc61116015a5e4c9964312fd5a56527925514d15a4e007801111855a3eb478a42ad23567c54649859472283c534898513815a3e53c8ce114c15a3652a8a4f248a28f2b45c44510855a2622390bea9eb509ca7a94a5279e567c388920b24aa28aab43c38d09055a162208f6100f13056a558c14ac7f0094b1f56838c462102b40c4390c52211a993ca692b164c9c516567f923a44444528b71125959f622194010022003449842ab8e9a45141558786acf705bc2b94f5f8e9a1de47af8aceacf302dc0e156738ca259cab3bcadd0bf259d6576881eace72c6c0e1866890e321c445c56718b6a26a2b37c5f725a22072b36caef10260b8c23e566b8ff620b2b34c5f7103555d627c92d09c0b381486a95749c0b27a470289eaaccf2b74410566594660d6c4f85663946644dc50f52f18aa64bc2b30c38107e654745775447a88e2082b2fc3e917be511ea2380c915b94a1e9439284840f081c370565d8b6a2702978c5590ab64bc2b2dc27b037955a651c9569144959660af81610625595e0bc8a5aacab05e4534565383d606e4b175023831a408ab28c2c10761593e049851eac9b139c2ec4cb7996e1762b25c1bf1639592600980caac8f14ac51656458c1e28fa800d00113c5590e0468087130e12fc2715641a5aa326ab1fc6ad2ba91c8e2f787231bfd58f639f9136ac7728a42d58a2aac73201c6e594a4988b06fc622533d802e4cf2138c1d504e20a9ab1bc04109c958d650f963396e228cab18c4f9237958be9ba84f90e054dd69ba8066ac57482c51b562984e62bbab0bd1bd1d1613e496a5571922a278aa6cc0430471516e044808b08c550fe0068ec2a6f7326c76a937a9fff43144104c9b87620ebc09e8c9a9e8707e43ad9144993709cc0334695806600c434a4c4789f2147a2fac3d90be92de614a8c46961b12a4391866892934d2419c489386ca0d9c4d34207840e2a4ca16961714991f4e5868f42840f081c33a942d12921f4c393868111262a14511874916f207640f1928d15de13e49f0957096f3288c5bc943f013627d43dc8a5896f355c451148938cea081c3e987270d0215644a4942d0d5a326c0f281d903c60934125928d15de13e464c93e100ce05940b0945b29622de47ff87fb114a224c076812896f341ac5bc90569fff20bc2028ffea8b7112c7ffc55b28b5326e33a82070fa61c9c3408949285a1ab464d8fff287f0fcc7a1c1e715de326264dc72719360a845778f42a63b3ccc3474b0d85421c9c0ef90c509f24a323e9c9490fa650bca1690890aa64e723e9c7d3040e2c3498e836d07e60c4433b81e7282f2bbc410531d8fa62c3410386ad282e1cc433b8553236a0d041b8931ca82f2c341038c9b218a17dc7a1c85710352f2650b913714552c36356942d289a531a3e9d4f1129253644a482070cea50b45e487d303ca3d0c3988b0d070246d27a1c1e50d01326e42b90208fa72f244a482070cea50b43568c9b16de19dc1fd93c10fa61eac7a18a16a7830d04ad28f5a9e8753c46ec929314012c36a788b0c993753c4a168c9b10420fcc5864c9b95de31860f38680979352c435695b90aa63d0a586cad918c125261038bc916de)) (q (ReplayFast.packedGroup 6 0x53c47d14da1ab0a4e8437082af0d5a5c646d08f17ab0a1d24922968d2e0e129c2a68f17226e2862b8cc6512742577442881090e0e5604b8c8a6b0fb22932b8ccfa32e0f2854b22966aadeb026c50f56ed93be453c54755fdabfa026c50b8d8d14295b0650e89ef1502386c05c55fd8f6e1ed44f45489abfa5984a4493c8acc32144b308bdaabfb50449419489143a2a0478d959d8ff62f5aa44d585282252246d0ca6b149a368452e54898e925bd49c4c74915b14af67d18a4c988f311c7ff52458e9228a49228a2ca45b4fc465b4f35abba21441c28f34a4433eec57751c18e1248b279acbdb0a3a46d41518aee9c771d2495e4ddb947628b482b8f350c1e376a157c2af1c7627c481bca87206e287a71dc2af1c762a1cac4867514aa1ec450f87f5100e1c1c34081df25fd443605b910ca06f56246254ec383ae390a71dc2af1bab2a1c52a87b12d59134e9c795fc855f1b8491094890aa61b7c35684d3271e0abc5258a69097e4a24a3791c0855f1b8491094890aa6134c9c78dd52b0a522c36f86ad271238ec76190372e0e23cc4bb8a19126e27244fd8a152332529450995e103f6128c24e8565016e02fc8b1840f25520aba81bc553271e1b843568ec320be5c1a71dc553271e1b843568ec31c51134e2a986ad09a6292c53484bf0f92470435686e1244252242a9958509a6292c36f89dd14d212fc6ea8f292e3a21043b2968889a71b84a4496eb1baa522c910971909a6285c50a8e47144238ecb8e9009135938ee42288412236111cb7644d39baa1b8491086df29125baca4597190d5a38ec81b86e11baa4884a44855329165bacb8c82ed0fea19d4b8d971d0fbe134c3b3883b0eca0ce4ab080f50ab244ec01b81b72d821a02269c6e12dd621242698445088e4d9c9f69187184e0034ace571d8dc21f741bf971d0ece20ec3b2971f867203bcab0571d8dc20dfc36f804b1092134c222844723a60034096571badd62114420911b080a111c3b28fd1184d5c664f189e9292b43b44f254898aa64e8437092210dbe3754a4594951baa1b8491086df28c1481e0fd9206a8c3522c9d0958528c2026ca4497178c1e5782b8ad38f16115c4e6e589f8ae23003446156f38d5a5bcca29944128a65bc438c928f0e323052b78d6f1142d4a8695089eeae1f37fcada570d8e922a52b85c7491501549603f9524ae13147439e57059be62a02b53d6a713815c062a993a0abb35764afe567f908a2104a2e90ceab0353c43a08a8ea9af1d043ec4dd58dc24884a6b8dd5144a56042a993b2ab031b7c4ee946f147253145c68a0ea98b1b7c1b997009bab535c91097051baa154c9c4c6e10dbe1ab49c4884f1c754e2637086ad0dbe4e3c420873f298a57bc9c481fb2b02419c4ec54a394ae528c51e4dd58aa6535c91097052e121cfc37086750dbe4e3c3568ec32e0e59fc50c89c913f6375450a57098dc221043ef9708acff15643fa87b10bd6201c383868103be156cb3f57098cea2124ae896a0ae0f561c50b4ec3909e21144208559087210dc39f8765001e003485591971d8637544685705a9ae1b8491086df0d5a0dccb7597011c7738ec3a0870b1c8e2734b81ccc31451528e8338a4e9c77509c52b8e3b0f62528ab80c6752ba21a042ad85592dff077ca2154d78aa6535c9d994d72d755bf667291c2ad77509ca4e959929e25aec3d88e01149d5aeeb5d8d62ab334e849408a64a9af1b8491086df0d5a538ca08855329ae29a452589dd152a566450754d7a4421b8433a96fb0cee419439494e30dbe535c5358a4d14223fac1c282b121920c6406489c2a9af1b8479087490cea5beca6b874929c6504489b94e32ba20e145168f3517155bee34081e703be4a3427e94210eea5a7ab7cca4f0c1e3d1aa71c6df0cea0dccae8855b0ab21a04a7181df2def00dc59452218aa64882b7aca19248a285223cc479144d488635692212de729fcb008a5aaddf330c51c560194d2164452584a71b4554161b993ed16e61314a8281b701de05caa37c84f108a21043b296aaa7fb2a549b593fd17ad4886910946f1442285c92a8a1ca8df4884a3790b7a16e290aa37c6e12d02457491093ff2756509c9cb86ad28de32a4b78546f909e5bac420938f0e7e32a4b005221ad024e5c3709221142e285450e84a7233148869cb915d24424f3ca37884f108a210421b84390eca5a4e0069692a4434e5cb779220ade3313c51556ef909e2114420843708721d94006800f00225abc4688945126145769cb915d15015bb63b28f82a4431c6490587f524415bae4278c08a2bb1fd48ae8a5cadd306fc0578314ad0356140bc968114855b9e1b992fd0ab615640b9913b036e4712b6fc7fb0f49523e176948ead8f38743d24c45894e2c746228566ac97592c1885669836e00e2a20ca1d279e5102b12ca292c4a2dc2897d669078210345c5912f149d59a6515966914595afe9a49504ad03298478d8ce0acd3183c49a495d9456257450b5503aa06285aaecc7d92bb12576500895d139d028617986510cd212a4250868f0d223a3c26182031606028456754c78e6259a29c6c0250f494cf6b629680a19b0d144fa432981b60ca26dbca5919522a42153c1e3054d1b8e6db8a848dc31b8c52486e115162a1435685531b6f4f449c646e18dc219d43718db70dce1c9c34096bf03b24cf48664db78dce) (q (ReplayFast.packedGroup 6 0x27ac6148a6a9f3f524c7f44f7787261fb26b4c347220d1f6686b834d13510c2623c8309055e5bfc6b48a8708f20c241578a0f0fb20e2c95292888fb3292c53490c913810c266b48a39144a27dc1dd82ed2916296c5348a870b22267c4af891b08f20abcb9f831b149612fc2a686b90fb2156458b81bf22ae0c223ecd12b0b220abc670860d0c223ddc3cf86b9097e1f2467685750fb2038c3a68f9e9eef44ac1dd82ed0b223ddc7f28e44a2570eec895573f88f20abc6b48a39291628944fb8559141e0eecb9f4d839c8a12746c1573fae922c5ab1ac559162d35a66b48a552b121ec4b1a41e38cf619f4a4981e303b24a326b4c479055e5d346b496ff86e64666952855b0ab25bfc58b4d69855e11e4b9f87b12e8e529450989e32332126c6b4867a9eef12fc3e487a5061233842ba865b0cba02dc0bb8f7690cb038c32e8864ae9f3e742de574dae7e1ec423c82af2e9a5d3c5098a150a9a1ae48cc849b0cfe19ec0f287071bfa2722ba7d74d2e7e11e4ba7838b2b0a0abcba98a03145a2e3495289d0aea717ac3fa938f0f6243bc47b897b127628a44fe84bf19c21ae4179860d0c225d463d285650aea196c32e80991606217c34b874d159d5d3eba78a2d135e28a486489fcae9f43bcb9f574dae7e1ec423c82af2e8e284c4f189fb07a2466424d974b8cfe5d260df8970ae8f5cfc3fa87b12e755cfe23c82af2e7e156c2ac89312e8b077c58b573f88f20abc4f48a2b142e1564b9f8b16ae87524cba0d535197a1c0ab9fc1bf16420d5c4e781d90ab624c2b8ac3930fcd325e50b8a4f1456325c52e56f1945629744f48fd513655baea2e8848ad5b05fc0d4558f935e101c4d554bbaa72280451589b3069a51565159079136547961b987e6a2570bb4848400986ba002208dc1bf023530d62038c34a1af0d0c1a389ae98db28ac4d995391402293c61ac2f321ad11e61578479186a213cb7588410e7e31b45128a8714b629fc50786510d5e1f9c3f294410aa60bcc1a08385071e2704b8a94bb010931b661a8c6d06820e141c7958f272e42742f58f032b1d427652989e91c72273a636c479186a213c84e4c35a72e31b45128a5b1472479461a89f706e60e241c58a0f13ba44ac4e04c359472289461a89c107260dfc9444c3587760bb41a08c34a3cb31b451c8a7f14b6289415787eb288227048f2855328aa44ec5075455869a101c1799454a8832a1c35785b92c01479651289f707760bb452d9397212131b69cb9441272e5ab4b788c6d23ca4a3a636d6f10bd64e5c63656f1a72e5bc2b12ca2b2a725894500573d8fea32a2b80cd6713c511e69cb84792d5a2a1a23cd70108f14ff654a936b2cd511e62a993fd08f24576b40915cacaf595c529573b8bd655cab52d6a5150d5ce61508066a277156c2ac913b2cd2390ab9bc0a502b2032ab9ac1670aae032ab99cf330add494692889f6ae632bfc1895661a6d658ce49a8a4aac4b0d3483c52e396e228aa930ca1f2c662a1a897d12f2c49427615787e69b431f9c1c88cbf8b7a1f92370c6c113a90abe15786e11b4232fc84e884b298e40844228adf103615643938b6f2dc6433c0ad93caa13b1b8465f8da1055e212c810867515de206415086809c3728645168e5f136932feb3082af0dc2368456f884b108a0b24202873f0d5a1b942a99261197e3874b3f844923d605b40bf81852e5e176c2fc898d213a386c9718a5514f2387c52252e39c360ee4b98839325c628745188e5f13715cc670d97311c3656145218a5314c212fc2a68565015e33ac01e84e2ae630ee4971d38f2b0a4b8ca6a8fa92e4f19448b788fb12fe27fc1a1962b263b424c747931ca9ab28a48b78a2ca5c74e3cb46509dab0a27c44f489ef13d645bc4f34cbf8dc2154c157884b15be32fc40d881f0ab6156472582a5213a1ce265fc6e106fa0abc4258845088e2b7c1648aef197e4b8caea4cbf95de17e416487650ab22b744c68cbf1332003447a82a129a9498637086e51b42154cac29661055e212c4228adf0e7e1ab46b995dd071e04249c787070fd24eac86785bd0a6e5c9c2ed8aef10320b8c1518485024e09440f892611c361a4452a8a7919822912930c9f113d249844f7572f90962b7c40d86f50bb15cb6518914f13955cae53089eb13a2453c532572993de1c244f94ceb99d61fa2b30cda1055e1b84425884515be4a1c86785372e4e17dcb7d90c52e5259847ac967eae530abc3708da110964a1c56f8845219e14dcb9396fb25fa3cd4b3f837302e55c9e42588451036113491656fb8bee2bbc86282a31039368615786e11b42154ca94559981f2470aa94cc130dbe1ab49d095992a5229544f887b92de954a6a3387492a52272450a8c59142554a604d952913d61ee452755d9947a1ee44f35599a742304c36f86750d5a510cb7d942f287a5664a3694f2ab3353c4a1793a12b321964aec56fb8e4e5bea630cc612e4b4084a6390c4a8871b7c33a83730ab61564a2181df12f24cbcb91c68101922dbab60c48508a605fc4ce55fd8b1e57f4b60572193f2277c80889c29b43154c6d0571d946228744f78a811faa26e2b8dc9f9149a29744e19719894e52f29e4ca1513ce558c4d88e5f1451368637082af0d5a368450e8a81279229843fd928329f62e2a6d0c6e127420abc6d08a1f151237dc5229567248b577442881090e0e) (ReplayFast.packedGroup 6 0x135c0a749599e8e2562b5fc7b90ac159ce3db9672aadb0184ab6562b8f9a58aab5ac7c517ad22ee01988ba88ef0db423b56af8f2e5cc2b42c7b90ac955a63e19568aaef0e1cb5a53b7904a4edaa96d48b2a5930160128c04aadf0094abb4f459e8a55ba9bfc7b326fd584e1a58cd284d31f1413455ef8b223e4aadec36d2d7d0aae35782aaa8471f24af7530b804a584a962c7f125894b2e21595bc8f7b060ca1145a1804a168200ec01d0f79162e3b5858aa57709ec9654bc380fa2f0a40cc81926154aae03292aaa07318ac81c50b38f6e42ca8d9c7a92365412e1bc904a9ed70be47b54abb804a2aea781d2bb1e0536760128d9c8eb71f0c3ad50918f724242adfc0112d5d3d0e21595be8d6b1ad47a14b0d8f5e2c322fac7b30be93e363da8f8ca7834f047b94e9380ca3a4a9a7c017269d43063e590c0845f16a4117524f8f62493a958c0252561478e3e391e2860f1f1418348af804a22ba782c39f1e0956063b396849f431a14ac04da5804a36926afc7ab1abd315e0128fa08d630dd462b411f8d62047a704c5991c11039e3e380e691af009446b4ca588e63292591c02516451f5e01287d68fab00943ea4b11804a2c4255ec025157957fe1cf95fe8fb311543ec4aa785f22a9ab97c36d180d503e29c940e826702040994e59904a396278fc5871e3d33be2488ceea3570a948d541ff90ea21cc56781ff10b54fee77b84aaa77b02240458464a4e71c9c33e4f938f723e4a320c1950c825cca460c61109df065432441ff8e9a07fc348448d90e6230442d84c1091a2cc42774e2983c638a452c475b882a1d6c41a4e2993ea1ee45428a8b0cb21ffc9e88e0c97ff293c5158bff13d1078e2a981e2861328ac4d995f521f5089680b927283c70c2411292831c52078c157972727423c5c50f93bd0ff64fea78bc7491e2e3c6cb358a1cae4f1c9cb90c67b2e375d0c33e56ff8c1e478a0f1ce29044a0c2415793a503c63f4cacac7270fa619f20f1ce29061208949d082af28ce565439381e2ab2b38a4aca42258aa60892b31d31714890896714822506122144b7f94f12742598c18482251c522144b7f94f1274251d489b8a191442419c50a57178ab61564b1a966903b200dc19d56ff94d62a24b7f8a8eae2b2a24a1e86bb13bd5bfe8338a4cade3103470d555faabe2822883ca1f220e2862b3fc5130e7159b608c91c2abfb1ed42b25595a74a3f4aab1c1e70cf954aeb8b8a1ca9072a045448a8f2b021c2495e541d949e45be65a8a569e2f1abc78b4fd3a2de29726f0ca35262e28a24aed42f0f4908967148309055e257459f91e51f3a1f9c3f2837d1bc2206c40f855b0aa60a9472583fd2742056ca338e1500fe020422780ff067e08940f88a1f1392288435d8c749bc3176c2fb85f92ac63782112d3a101365bc43dc89f113ca08944f94de18b1e5c749bb941d2e3525767149411285e0c24157952b0aa61f9c6f08c132e4a3f4c1c993e328ce520c3dc895c9fa75044b3f95ff2b2a270c7e989f89bc30c2415787e50fce206c40f82a50aa61ce4b7f8de11c9554ae18482af0bee17e4a95956396de2cb2a95ce29055e54ac45594112e2a4dda8b7ca8114d62a248b78a4caa9f294c357968caa570c242fb8e29055e54ac6538f35218a20743839411285e3064aa7943d29e220bc7d19562aa57176c714941106120abca95966d2bfa1f92b60d721150159b657795dd053e0a8c2fb8b57071e59b4b608252aa5738a4157971d0fca163cb8d94f12a565c5e5109317142954aea788e292a5559fe50b8a19144e26b48b289fa9c530c24157884b0fce38a4943838506e659fa714c309109638a41578f9d0fca53562a985bca63b3f444d350c7880a5d4a714c309055e212c3f285530b1e1f9c1a08adf108a0b24202873f2e9a4a0c224816d030a5cbc2fb85f9131a2b741dc8b2d218e0e4c7149747183238749c793db29aa4c7467d89d0a9ab5354518531d99f65c9c4ea50c7abbe38749c7931d1c36278c86389faa63b577c70e938f1c364c74b8b89fca63b431c4d48c3513c9431e5a690c72c5626ec4d7896713721944357931c9c37386c4f55753945627a472f89b2ae9b0c24157884b0fca154c3f396ff2cfd5d2653d8cff13b15d1e9c7895d92ba2952b8bc9e11cbe26aa74cce99149d54aea088ad88613154c184447783ca3d6423b825aa8df1ae435d89cc9a3b21543f34c29882633ca5b5c1e516d511e6289867a86130abc6148309070a466c9d0952b055e11e41848c29070a4ff468e855b0ab20062990cd6314c934761578479061230a41c28d1d28de1eeeb8b8e010e7e53c477585590f7612bc9905717870a44eaa37d5311a3b0abc23c830918520e148cd93fd1a3951860f28f58a7fb077c8db4c2986120abc6148b3f109e4e84a9593fd2aba27aa9fec309055e30a459f884f1e424e849fe89f1250227e29fec309055e11e46148b3f109e51841bc87eb0b1e4ff4b8b82af0ab6312c2ac8b1703b244429fed749144d30a670e938f29160c246148a25150e283ca37970d27f951bea3794271c7e2a32614d74718522864a988a2698535d1ca458c292e8e5d24a98c60f2a623802ba4ca5d20be27e2883d107144151eea3d8ca8ae8f0c241578da1909e3682b9fc7e72dff0e442de44d394c6274435d84d2a2af26f471f89baa20f183c6884c29ab16))))) (q (q (q (ReplayFast.packedGroup 6 0x5a446255107801a004400790bf2222312a873c6290c4e196432886032ee6439c42594d1220e287451091771f0553465308a6522ee42aa883d10710961964328977f29a2553cbba9177112a2764a3782db2f0a5282aa7c651261f24d45215107909619643289107261e534651a917714614c3e32c86512ef645dcba389bca2ef1c9c3b393f71085441e6139747230d439ebb986030f2a4c9ca9b895d8f2a1e7c17c973a824f38a40938a55143e1ee4176895d15124e84b6f495d92ba189c314884f18e210dc421905b057a441c9c78379166e0cf423e848302c2439a883c6270c5231c44ae884f086e210c3b38a8314aa287cbad848d150e304c53c495d943e180c519895d207b2a249d0852a92bb28cc50f8a6314aa189c3148c7112ba4e3c222903d220e212c7ce911b10861ab4541873f148a153498b8a792eea45dc4eb51078f72560c5b88a86a07b287c51983bb05da295484889ba92bb18a43138c71143e295482f8a871096257481e8a830ece1c9c42194d1103540f617687b92d35257650f8a332e8e26ec82f8a87109631c42c882f914f21234541911b0ece28244218407133a0aec9ed83930fce2914356854d094e50240df977c891b342452241279c52180c24681272742257450c959d14d52576093895d144e39bc94191069cdf289c3a48e011449257673787b9024e4e84176895d0f724c3a4aed28312b939be09393a10c06285cace8a5c824f189c314884f024e4e3c1bc84351086416c19b41278c52189c301954f024e5d8450c4c319442509c51294a51865049e31386292a9e1ee442786031cde041c1c88127215610dc42182bd0ece11f41dc97651826577481e8c170e0e30c451f576594ca1ffc3dc8a692b161c2c407412787221ee4bb88c13232a1b94bbf83911ba6163c8ca86ad2bba1c1c609884f05f210dcbb282e11086049c82d8251196606fc25f8b1b14855dfe49a9632aee31644bad923cad5710dc8754e6f909e18a4313860305f239bc9418c111ea25d943b88843086a5aac85557659826213c21b8843057a120c240838f07ea07bcaa656aba30e438c8cb4e6fa72a39bc534958b189539be3dc884f20be42fcb55884320b61d9c5468e11141e15cc1bc8e6eaa9f213c50b889b086e210c39f87672eca304caa7576594ae0be4a458a5b078e3b32987c2ed2eb64c3c54a555daaba29a2bb1c9c311c7335c508489b801a0044bb8448d9c5212343c8879d27424e3c3e486270c5228645278a2d21560eec222889b264e212cbbf88431f3a5dd439f8a3f0d5a31644e8489b945a238c527448d9c525d8c71497730c06123444d956714d5226eab389351499123671497732eca180c3138629113612345348a2d2156212cbbf9775147e2744a37854d05b62e345019785888a210c39f878caeff212c8558a61182e5dfc501911b2f072994bc0d779147d5dfe42590ab171a27441c99585147e15342539409037e5de453287671086267415d977d84a200f427257798e824c5a246c48d2de724d4514448d8b821234bbc837f2b0a5df442589352c661114421905b2de55df6ac2950aaef354dc42597752b0a33844ff8b8d139954de2c8950a891b0be4246837f2a6e212c7ce95850dca3384b198445041a5bce7db833cac670034008800f11a154de1bf8a7f2de651043f5448dac66212ca9b9211091a465c50389c71fa23464202870910861d9ca50448da31616441768407171a58ac4b588e7125627548b686af0ffe1232a9bc3930fce5614356958f2a6e1bacb478343080e0bb4b15918b126a23ec4bf893f091b3e341dd87b905da0c141819679038e073c246558f926a27faa9bc7b905da54dc53d87ff2e6154de49a9537148d226e71497650c52189cbb982ed0c065ddc425958f20420ee444d8a2d11c742444da489b90960bb447189af21c627f4bb6889b1395238eac7884b05da5df4bb690910f720bb449388e3230e269cbbc918b05521aec16d87411fa2102c3c68d5507855df617c85bd08d1563e42582f92b1e28b470d90ab080a101c4218a030ece5db4b95558f9096563c4d78c2721c627f4bb6911b2e5a28d2ac7c84b2b1e5db4bb4977bae8e26e2bbcd187223626f2ac7d3952b1e0d0c1ac89aaab1f1ee41768b4d2e8e259cac789ab19660bb426184c126f15dde51c974713815dd61c98e84aee7180caa85771801e24c2842c6af0e824212bb7c74114ad5db61be8f9aa61f1fec987576b87764242932c4a724c95da61dd82ed212218cc4d35767aa725d4abb2d75b2ec72864af0ca170b22180caf05761926a2852bafc8052b162dc4516575d8a562972badc7f505da1ecc3d25759a5de2112babc7b91f1a5d5443a90171f0d5d5638e81cf163538a60f18a591446417c0f18a8514ce288c17c8a49097e29641578e291bae5d36548972714f923a63dc88e881431ed405040298f7200a2320c7c90c815d1e3dc912aa8d32094a345577a66e55daba1c5b3193d44ee2a9913aab33004cacc401d811200722c5c4450b152f0e0c68bc29033206475f529d87e24a7235ac7c30d695cce35d94a6a3a30f9c8e856838ebe5a0c26a8bb3108218b44ce86ab134a0b0438293f70a2649fa9bcc7c9064e038406f937891d30d6447440a18f9a0282014cb65005159ee2c8967aae631f343d2464181121902b5ec79b2d794c0e3e69302829f) (ReplayFast.packedGroup 6 0x180c30882af0792276c35d81fb065226fc252832d0aea10641c193fc8833288c4cd891708323ccc04b856d8ab22492252c6110c1a17ac3fa856d2ea10ca60fd832887930e04952428392b6266c48b865d0cb615cc06f885b173104265428109141a2f2c06896070ae9042652c8a23014252bc54885eb0fea4fd4542895b1336245c2b0849b0aca02bc8f8880b07921294383871f077219ec43a8db90d5a276c5988f5f223d028652c8a7d014228341b68109109a33341f996fb0621042654887f51ba902865428a7d14b2256c4cd891718de21346668109181e2a7c5778a8b0e0e0a0c3a080a10c22454a637ca7d0ca250c46378a909bab43c45484bc783ca4ff44ae48a38e4e1f4cb0e95948f77017409389f50f762a445e388a2986320f499b4bc7978e1ab4157867514923cf463086e315161c9c6234bc7ab2a4f924aec25b04ae0ae411045c9986a26fa136c5c915de204c13648a380ba29f45428a6714b245d452447bb80ba296451190ef146d0176093805d1145078e0f3961a80bb078c301805d14aa298c50f89f11e6a2a1c3fa895d27422a24a978dd50f76538c844495d8fea189c314884f18e210dc421876723e21c2c541405d978e3cd402e895d1cde28624aecf3500ba4e840f1860312ba30c40f193a10c061fd46ed8bd714d5376e79a81e30c06376ca0f930f0f770e143dd4ddb9e6a45724aecf3500ba4e840f1860312ba30c654a970d2cd5257602e81e30c06257402e81e30c0654c4a0f495d92ba29aa02ecf3503c6180c3138629109e376c02e8f83144a1bac3d88c3080bb017442794d31bb640f4a688a692b161ffc6f4503d8b1e213ca8587b10fea24d44ff963305e638fc21b90eb2bc501764278385086a131402e95609bb7213c44d843710861d9ca514c6f8fea2b325e3c1e313d644e44f448a383c6180c0938c6f0f362f1c52a8a1f1466228c4f887952712560c9304bc7978e376a777c84b25092f1e63786590ca21e6c3cf81e30c06049c5e391771dde40f4a9495950ea62a3a81ec60328a13bbe328879510aa466481e8eef2766494451d953114714ece8f2930fa9c65aec9d95251a61e55a454a517793d24944b6689f32a525c9a5e3c1e30c4e18a48bb8bc72713212c943972527552f1e0f187950c064c9c3ca9389178e5bcc2c8930f2a152f1e5e38a5aa71319445298a7f261e28c28bbc65913d22794b6689f320ee4c3c4fb884b22ed4c3e3ca879f078243ca81ed75f14d13bbe53f90ed1461388e328958c98df078c301812718de287c519903d14aa27c45198a1f03c6180c313862918e2388c1b984450c724bfa711ca630b2227c45048cd721de26ec543884b250e5c944558a8314f21ab43848e2298df31bc6edca192bc2078a637c1e30c06049c7778c6f2742376c987964714d54c3e63781e31e4a39249d0930f16e603449d08603206b16442b94ddb824e3bbc63793a103c6180c6ed94c514d538ee4e5973313f9376e81a81271dde31bc6ed8e3b1fd540d609381e31dde31bca4a903527120e240f18f252a5207949fe822104a623d41885389824e078c7778c6f292a40d49d094890d724e2452654c58ff61372a4ad3a1261f180ca62503598de4e8481a4c6f83c6180c3138629292a212c637930f109627ac85595372a9f111499b530f8c06189c314884b18de44e49879537ae4a0dcc97e913aa61f212c8f2976d2aee1114bbf51398c06164489c4c6f98de27ac943972514ca5e045304c6fa71e54dc943972518de1ed49874c6f926a563c6378a46aa6f24d44f3549583c618a431386032a6e525453489f7217e1f242c8954ea92b078c30195370f624c9c0f186290c4e180c3e494950b2243bc613954f888a3edc5b954958f625252a9bd54f2a6e29a2aa7d38f0f624c9c3d887f50f4a0bccac754c5a00227e281ad5ff298a29a481a8a94a98b1fd43d887a505e627f4ae08b70a4a327dca4585eb24a14f6e10e936583ca47f28ccca2b14ba078c3018a4f0f9214aa842ca5714a657d48424eefaee6078a5e3ceef178e44be1b994c523312f1e52795870dbe0794ac28a3d2bea19fc25f86b9178d3bbe51583c10fea3bba714c37b26c9049e0938a5914ce38a4542860321cf24d4524503795021c9c5474f178d722b4a4aeccd51405081651890911371049e7148603024e1e6c4ae8a63143e3c5caa78a33040a228e2958a88840b287caa78a3314aa180c3138629109631c4ba389bb040a29e4bba89d7148a0b6c369854d1b62176c40d86578e0e1e3a102c90f1466254c3cd82a90f460be432b8e130ece446c4218a09080a0d0cb1593db05f6088c451820522c53c5e81b895d8f361e7c30190e712ba553c78b955d0f3e1e6c873912f0c06417c940c79f2d6a2a52002c4ab01aa0012897c60317ae2972883d5852d1d3e9e53f93cf18952576873879b0f3e180c4ae8f1797ae289a4aed0e71e4a1964328879b0f2a0be4793809b12ba5d7c5308a6514d21b7c64bc72724e632f437f495da1ce0be43ca879b01361e7c32c865112ba325c36f972725022a3a64bcf171501257617c87950f36026c3cf8c970ca2215489791070dbe3e74aff879f12ba3e9a897c95d2eed441e53f912f1501439e32c86270c52439c4278f83220e553e609928327553e0e51096ab1f05534653296ab2155441e4278659220e10dc4218767151a)) (q (ReplayFast.packedGroup 6 0x1a5c58181f10122283a0bbc9c1017a0d64117898501a210fc1be833881b300a411087cf00ba17ac90e849b01b21ab435c946f0386522c432839302ee2c06b8b89fe90cb070ca458b0102ef0f44ba540d98b2217ac67687c9207648748048b431f260f443e7805d0386522c3318c5301b2319c6378c87097e590c0bb869710ca07c41bf8090990f198c7d58f7b139931be63387c9134e259c7bd885b1f5621cc56987a31aa9319e3e484c109121a3a629c49b0b2233b43e7805d0386522c36f8c5307265d2cb8b88658f92164481d955513fe1844569917b093a2192629c6df0386522cba58b0196625b5a30eca1103e232aa0bbc7c90ade18342ba817719da40ec5b282eb06862c046c1861d0d312bee3e48f7b03f645f434b9163081e3cca487c629096f110c4224221805229544f4890f1dc61f3c02e8a550e9229740e184b704421a3651589cf05b6322451e42218f9e01747ee86df14aa1d2452e874114ae37a4515868d072628f4afa84bf09c6137c01e849b267619fc0db971704411a3639f89b306b22cc4500868d05d640b457d468d93661f2450082eb1a4e1a34633490f80521f3c02e8a55121e2974b7c8a3c968b273c1ab8a012be20bac5bd490f9456070c25b8ee3121e1b7cac28a3d2bea12fc5f14b3186fa4bc24c9c54b0bde1912487ccc3139d12de52d87070e1612da35ac1990be2192225bca571bd239940e3cc6f1e6a226a0e1c84b01bb4084a6392d081b31c7c7f6402983864e8401489f113d627a44f789f90b2241ac3078cb30982130c2c886af11d625bc82a8e6701a207c458189e119560cec4e28e710d6a3dec06c962c8053070c9d095df21ce00a45408a791216253c4c78a6114623c6cb8580dd13aa05c635d85910ade3dec2618591060e1d6c4168f33159e1e846768d55202d03765308591131e242c53c90550ade034426184c120c2281c1be8339080a20d2014d0e703864e84aef8029146628b451d88f7127625ec82b817113961abc2c8860f1966130426197551a9a5d5c7c990550d6a3dec43b8acf01ba218a0b8c029145a28cc8738591038628ec3078cb30982130c0b84197832e19220b8c97b11ee415473380d1160607c465589fc8053439c0e181712bbe00a44818987128e298c53586510d5e1d2425b8fa30e0e1c6c38e8c530b4a129c2a686af0ca22c746eb84e5038e12e4b5f85db0bda405c410887310da0ee442d90a1008112de0148a3e80334decb18855b003100a687381c3274205c4aef8b310b2212dc4eb83570d8e00a425381cd2166363467c83b9268d00a64eb8a890c1e462c2c8899312a6243c0144487832a1932014c6c705b607341ab8d4d005208e42b780b7017a010c435886d0caa4aa42439408896f2a24307859112a6243c9d095df044629142a686c5094e379c2b384e5096e02dc020886b0caa216c0e38b1c9663439c0e195df166236cc30789350d5e2d14643896b06ae4142643ce6703e2415406885910c1e32cc26084c320c2321c47489c7134e43ae1bf833a990f0d5c16d81cd0d5e16442468d4d00525d5c11c80bd190d2cc687381c32bbe2cc26d9d17514992cc62c886af0ca22d14b4b8b3122ea293482a8db31cce034426081f1160632ac4ff50e783864e8452a8a5314ba1abc3a4968ca0c30bac209834326f1070e0b887cf00ba212c44b9677289205c43e7805d1096225cb3b81c313d627c48968d8b13cd3be60cd80db0b221f24334800b21c6054c8a284a101665a620e1c1710f9e017442588972cee1c1c0e18a2d146628d43a08d8b1451070e0e1978314c5070ea3c95df038537e66fe87850e822762246c033005e3be20e1d3ab0386123454141c38b223e4c5b2884b0f9234646fc86af2076129c33581c30bb6157c40f83b912fe291c4e6967311d22ba417889b103e20c141c98343012227fa0e1cced2d2e070a44bd66f103505c6aef87cf00ba05c44f889e913de27dc0bc89f9112e37a46ed8f5f20ed225e2f5923e82e3577c3e7805d073e225c0b89060912f225c830ca8714b629fc3579600a07b16447c983c29f07376c6f490bf1ebf110c79a48978f9e017444b8a31279e2b347898d66959b376c5668f352d2637a66f4814523053cd60a18d51ab425862566c4412802110c0089710912f577c6a88897146656245664e6f8882110c61348978e32194444b8df920c228b449d897b0b2217acb3c85649aa31f3c02e8a2b14a62b5c3f88a571bb635426f4c76704f2560427f87049aa32b5c3f88d5114ad376e27e87651bab2c4ca1b4d518f9e017463797731092156c3b3889b02861564ad0893098df1104b3e417198de54642f581711b9e28c20b8c5eb02e2373c519417182e25952637ca5d14762a042f58acd87a2354230ec40f2d7910968f3970882e316442f587ef084a05c45c544258fde464430e893b12f62e2c70082b522da1092492cf610ab2233a3ddc34322fa458c193953d0add1a0e418882d080a1cfc7b0465d9b9e29a2252d44b26d620b220cd65514c10cb6a8d8a0e8653595c52e42838ca22b32093c6df217104263fa87fb152902860bc8a3080bb01740508a67273a29648738a8481431eec02e8a99024e27d454293d114ce042432c8a8b0142283421a836d0ab6410c2ac86831d9e44ea050ca23014252bc54281090cba1e8c54893f514b2256c4cd89170506) (q (ReplayFast.packedGroup 6 0x1dbe8dc8067027a58323a5c5590ab643648d6463b86e61a1c2ad91c30ab200da113c2270f9e017400281c31b01089e00287cf00ba070c244863b044d1a661c5865c8d0f1b7c1c492a48cbb46e48dd831303ce032403342278ab2156c8d6892d123a089c484463b83be09ec934872b0e524dd2244c37322762154a7188aa83875c941f481c30052122431d88130bf235dca86463b87d22f7c5b787310e6604f49ba8b7d217609d4228818d00fe3852244c02907d20dcca2193fd062235dc5b7813d217500a63938d7700331a04049867c800b1f3c02e8029000a293c51689eb0f7200640e1958b14d20f4424480e99bd203a42218ddb215512266ac8a6481d337a48218f352155006600289eb145a29ac00c958b0cb900660028a6b005228b453187cf00ba03a4209801919e62992117c5d1076503a600280290f9e0174531868714d627ac516958509120064532863b01d1088635c8b6881d3293c5168a031a22184c30a8947130e240c5678883111e33b4074822f136a0dfc51f86b918ea1dbc0f884b9066e0cec42f843b087a474c0d6943680331c9c2ac822100325394577448994d6298c5278947130e240c3e7805d0bb617a42f6822114ca344430a861321961224567863b882a33ca244c63b130e240c80b870f0f15088639385591932156caba959a800b00a43e7805d0442001451989f10f7212240e18a872b120f443398d59150519ce6f485cd088631c43b284fd16264bfa2e6cde920863cd4638448994661f3c02e8a890b9a122454395891b9d122639f94f10e4e1bf437f84f904e612222e6ca890b9a380454345cd951219cc2ff87270ab2156cacd85cd09f24b4a339d3810e4e1bfc13d92fe800b1f3c02e80050ce61a6430e874114691a6682b8a3a8ce71f3c02e8029000a1a1c11086990e9619ca3bbc99923a630848cb474b8f9e0174343948b0e7e198c3a087770e9627cc6f487bb0c4e497a3ddcde91092110c32d90768e971d2c3a6873f07a20d0c9de87c90b2240ec8be921d0bd60d0cb4280b7003e57bc44188b70f76180c424840522c608049358b748f7716443e48935163e264c25547778e821f3c02e873f0eee27cc4f0843f0ab624923bbc5eb0b22402467687bb1ace1ddcb4b47bb8f9240ec3a5874d0e7e1eec2b985750c0612fc98889fe8f772304686467392be267c48d89f7104a1644a45873f0f920e7c2e087410e9a1d2c54687bb141e0bac1a1917d0ce6200c98187a50d125af406f85748f7710fc2ad85591ec2247234cc2210f9e017401480050d0e522c3a6874b0e922154b8689f92012270c2c885eb19da48747c989a312c6247c52689350be61274bba86112aae277a343c1c30e7e198c3a087491f4240dc37e86ff292609cc13d8af28c3b18746ed8e6e8cb713f46ea461d9bd2410c79a8c2689134b44a0b4177a17a09fa0b8c7b9152a33444e140d587a23fc2022c40f05a6118a021c67b09364872005c54d21961e32002c22100521f3c02e800500161ae4514400b801628ec3078f471451002e438859113ca1ee44bd893b11ee1f240e18a3925be17ac6638ced135e002c4e58f7b10b622d402184bf126a1a5c306918c808721c433193fa801721c42c8897b11ee1f241c98a29097e24d48bd86970c1a07c4581809113f90016002800b13f2183c7a389e68017002c35c86bb139a088400586b90d5a0014014804507262c042c882eb0686010c52640458442164400586b90d7600143e480290cc603540bb80bd06b2066c663822f1bce04542f480d1008a13042448b1f0d32183c30e40d58f92164481d82eb0686010c4d188651385010e3e4860f16f61a1c2b7400b90e208843dc80050f9200a4331859116ca002c06a8171008612fc49a917b2c861a5c306860f01a207c458190eb1421010e33180d50f92164481d87b916ca3e4c43889cd0cb65a5c1ab82db1ef617a43dd804315ce159a438c7c9098253da021c86b10e6010c0e482388f771f243318c670956321c45c82f11aaa014a32dc7c90b2240ec3dc8b650ac233b46338ef7190d03563e4859120761ee45b280bd06b2066c663822f1bce04542f480d518ce196c49a8c0d0c1e277a32dc0451ef63eaa0b8c7c90b2240ec3dc8b651386259c4d3860f02e1002e11087b90b222d9400287c9001612fc49a8ad322f6590c34b860d0c1e196c06881f1160632ac508400b80520884002800b07261b7cb8b8221000a27fc3e485910f722d941758e8f2d2e293430784130f75002e11185910cc6261405e83590336331c6f3800b022a17a46338045126a183c5988a10808b011443884aa930b1ee42c88b650f92270c4b3860f0ade130c260906102ef2cc44d54005844200a43e7805d0386522c00281770d72279a432c19b0b221f243ec80db21c615d40a981130c221a1c022832b10d6103c43f4177838627dc90e85910bd61594475896f0f92319c0bb89c513ce12fc49a917b0d2e183430880991dd105de0e189f7243a126c2f586df13ce2b4c3cf80d99a8219ea002c7cf00ba00a40e1822101b2001435c8a4a800b16444cf891b0f92198c0bb89dd06ae00144328a0f15f607ec06f892290cb10fc1bf8339149603448bd40058f923dec2c8895f12362704b53952d017a066c11785e918ce303400241778b22267c48d87c902ee0e4c525950b1b4612fc8bd860d18ce) (ReplayFast.packedGroup 6 0x21143018591247a4e44252455f86f20242252c5912bc50cce07480050f9e017425283331586295c4e78a5d0d7631d40f895f108524932252d38115110cce0028c1301d24e849c3948b0ede51ec54a40e9800a1f3c02e80e90387213c2178de90ce6243c82188451326226c008800d0c0624d446840e9800a304c0748a5514b608b452e40e9800a304c0748a892b1237dc08ccd07148903a600287cf00ba089c96a8c9b023200149d087cf00ba03a420281c313f228444ef82eb1f99070e20281c328d1089e19984a482331f3c02e8005044e129496a8c9b085a10ac08c9437153904661168118844f09ec0ec8333044e49a2252c72909f250dc9e64489a74220b20e1c7cf00ba00140e1827b06664b5464d83b5027a4194a72806686671ca4b184227a0ca4b5493841c3982635d208cc00518265982074c42906f215642ad8bbb066e00dc753961707c24192002c7cf00ba001408c8227038629840748a65124a5a520e1c1190f9e01741138005038603a49c942278232293c199958b044e1222246c1e52709122653487b126410cce08c8a63044e29945358a2d149e1f3c02e80050386298460b87b5066630a450143338e120fa432c83731aae0c42113c11914d6298c00287cf00ba089c20c811914d61f3c02e8005044e29a43f78a2d0912280c2099468844f00a4401802910e105ce9c393a1094a2a5208cc22710ca1f3c02e80050bfe24949ff88b5023229545158a5314ae2b9c4e74119916a219411387cf00ba00142ff892502322cc49cb855f27fe4eac2c881730716123419941738abe05cc5808b0d0772421c1884b0da72e157c4088b008c1b1fc48f8448d96022d940b98d630d5e123451a89bd132e276450583d307aa335c730860d0c221d345678b0d10e92c0651c8a8d13ba2b9e3a08e608abf281c4ea973314f50cce9cb833315062a1cac48d6286674e5c9ff8ae706664eac35795170abe2c02573ca791462275453d874b8d765372199d397116e1d2c2c8856502e75a442f58741147239844ee4119916a219411387cf00ba00142ff89250e6a0dcc21f809116e62b9c0098017037606dc1999505076e46ec0b9862709e2173c08c93110fd614c4b274ae7800a1f3c02e85ff087e2dcc0688373012222d44328227124a370c10e80af058e4c4430190350f921d2a45bc94114fd22d645a886528f122d6002838910ca089c3e7805d0bfe24949cb93ab116a2b9cac28313015e1594ac196270d5e592a45ac7cf00ba001443282270bfe24949cb93ff077222dc45a8b31a3de2a1a580cb010e8220445464b01902216443578b65160122d64a288b524aa291a580ca39133e283c4e0834d1df122de9ff88b714fd2b9e53c90b714fd24961f4884b103a207c2268aef2df60a648fb957a8bff219411393a10bfe0ca49c3876f28662a023b7d4f1190117fe3b7822710ca1f3c02e800507d24ee42ff8ae715f62f7c4928707151228ec4ef8fa11cc12bee00985f915de076cabd4925844e1dbc00287cf00ba0fa4432801327422f7c226957b03724724484c40515f517fe3b780050f9e01741f493b910ca17fc9d0822706e60c440ed81b9036e2bbc9ba91c9076a2ca45ef85132c1217540688517130a14fc2c88c688edf219411380050f9e01743b7939727fe21541949387124a2c04654890896030dcc8e18dc325fa47f44828b79061e0ed2492c3290b2221549d5892495f7183c56649859456294c52e8a572382273a3b7c55b0f9e017400283e910ca089c3b78985027a55ec0f582a30b9e2f7a573d3c315012b36a788834930b58341da806500c22de4af9476f8f9e01741f4938503c22bbc3b7960d17be144c28b87cf00ba050c9d0855928424bfc2ea88c30d5e34b2486c43d01ea2dca432c2270f9e017400288651bd215644c28f83159a376c4c99619001a56fc44d890d18e1264e6f4800f28023cd24c2c84b250d249619483890fd216f44968fd32d0242c453c4865844e1f3c02e800510ca004c13d887110aa24940de89852dce087c16282c71cd926161948389062a390c057898517c10ca61948a54930b2504496d44114fd24963e7805d000a089c432887110aa4e5c13d81d703b65b9cb2993750e0e5c242898b131e4e17640a191851d160ee44848ebb102217ac52e49099bba2a52438c27b00260fa48e493b9076a04f456e957b29ca594a432c7cf00ba001440185590ab64712401c80307d221c4477831107162192438c80310e207ac15194e51da921c61f4838903c20c4c577965f10cb5cdc5be855928424e0c22848038ab6156401c96f68c77295452b8a010c3b5ccc4e742278c761f3c02e8005044e18740e186870ab6200c0ef88710cea1a04383947910ca55ec48488b5150d21960318864921317ac3d88d6c916f17ac40848b59496419c54648718cfa19fc28d95f310cb018439d48038ab6156446991ad11665ccc97f463b800a1f3c02e822706e602440f8861d03861a1c2ad863b0ab254149fe932f0c4e1ab405793110e7e51e4a11874b92822a1a30ecde90c3a19cc2ac86870ab644bc10f87bb235a50dc03b88b30e961aec46890c9230e0e2c34c95d109f248d437e47bb83be596a3a5c55b0d0e15648d688b31262164435d82db069607ec3dd874b0c0608c40df867d1d3a41948dc94b9027a41223ddc68711661a64775923511a1)))) (q (q (ReplayFast.packedGroup 6 0x3aac38381a72272207c3ee812b1b66318c3d087a3125944e61f583ab247544be306807f0ab6001485b807b1942041472e88b5161e012c79386ab1d4e0ee496883ed09e2069c066853f0a2e206c3ee812b1b6640d478a90eb1bc329745268de113f143ae3a190e69943085c6518e57066e14dcae748b5800a156c306807b161e012c79384b1216e01fc77c8f430d46328475385d90e7e14c472e810507720fa41f688b11d56069c40a8ceb068222d4873c89721b2042c2098d57105d436678d8fbea16f156c3b085591ec201ea843c011001e00ec843460d9e4e18346b684250bb64e5c85b90bda7fe5c3ca1a50b78ab63c9c0028f3511da00446e650b38d4e1a8c16387729adb35b4858c559099d35b604a860d1e4e42c439a855b0ab20014a3884b11fde1dcc6c08d6d2a9a04f42eb83af0a3e5ce2858c55b1e4e001479a85591b99421e9ad95409b9b133caa0876311362a7485f8dcd2d251836afd860ca0c31d0c52b4fed948e375c53d4fb58d4a08540dd8fb525651836002902d0ab63fb479380950ab2133c25894711fde1dcc6c08d6d2a9a175c45891c90c193fbe355954103763ed2631cc631b663fbc3a18a5c9b6728d478a8db29fdf1d0cb604c63abce318c78a8db32d821fdcb958bfb1fdd03a62fb92d115de17e456e827301d1412e4f590499a8e26d281aca2b145a28ec4fe9165135d40b69bd872d09f220849eb85d89fdb3fb40025011adfe29727f7c9ff1f46281a7f6c55b0ab237da7e9c6a720b61a8a6fbc6dd099e2c3c6fb4f278aa6001436c8fd31df2001436c8f269fa7156c7e6c0051f3f1b642ac8f9b899e3b8c58b4f839e4e3be27a1c5370a661a8a793c55b0ab259a4b1a4ef98d4a14ec3534ee9a69e50da771d6690d4d11e62ec8e150a1e11e274ec72724e63e7c33d4df7899e00e43534de7a7fe20426f0ca8113be00244e14cab9baa32aa6eec905067132ae8e98caa9bab0df44844d2d94762a0456b8a94981734b44e0489f951228ec50889f9113e277a4b6c96d15291b8660586e1148536cea2f8a7a9b4746e41d491ab0a2617626c1c3b1075e04f40a28b792af51b863708a789b0335b41db4d4b94d628446a589f89aef005c7fc4d6d8ab609d42ac807887df0ac41f784f90e524a326b4c27320ca1c0a6abc7a10fee295cba489f299570df4655899d0671352e6a589c29aab2a3caad89f8883310645314d4185d635a2696c9bb02f226e2050c0a11465349e2ac9437006e552a196ca11065a2822679c3931d89334679088089937018c030873c932f0b1c38249139226255c4cb8880990f242c4a7898f1101233e28e873a919b24c445988c31252233462988ce98eb27dc50782eb13ee283c4e08c6f868e0212634d2bd15011c461dc87109033214440c899098cf59441da496d950e27dc51c89dd12da283a3b7ca330ede27f2631c9fd135e272c51889e518a70bac8084c2994b627044fb8a7f13ba00245254c2181f6474a388d39710163aecb488711279d2f8650389b917c227ba5fbcbf7147a16a44d84bf78b4a16cc4d94be185d6367a5dec38b06d52dee1c9836a96eb28ac4d9834d14012d0e36f8389178d21c6515887113d12cc600e864c961b266499d4b018ff62f62002c55300092b9ea3789d70da62912566ca291c8e28d24c9c37d1d0922d645a8a80925b1c1c40a9334924b291cba189bc921310ec8af48d186860d2c4e248b5adda27e2085c9e10216282a458c8210a3e4b4244bcde1146121c61a18c6290cb281c3848a0a90072b34a368acd1a224eba3b7c9cb1fde28d2339c5f915de2dbc73a463b854207ba306c2a303dd157e15e825888070a9420144a581e62fda117d677112d089e01b8039067503a611794e6800b1f3c02e800501d2293c113884f085e2114199890f0c4e562c5348f5d29a10f860b081a4844f03a41138a6114d6298c0029655248a28fa113c0e9000a304c527958b0f9e01746098a690f624c845358c1314d21fbc113964102e71014a344123928a2932074c0050f9e01740748eb107ba0e14091884f085e466c7a1847d04924c8a074c0e9000a1f3c02e81730246213c2178845267a210c313905b0ee2157c15e833307c2295456189e914a6296c80989ce87c34ffc427842f108a180c1f08a830c1a2a1a1f0d5df07c20e449d384a523ba569a252c5eb20950f862c893ff109e10bc6e9847d09060f840d28ce1125a18345234333885e213c1f189910bee070e9848818824703a40b981c327fe0ca4091938723e1070e00287cf00ba21444c895dd15de0a7c458817301d2070c52a8ac314a6295c52e95f10d5e31d20e1c0050f9e017442889912bba2bbc14f817301d216447e9885113224e840e1838f121220620e1c85107c64e84484847c82e700143e7805d038603a400292830652048c2c88fd3045a373453c412381d20ca4b308a8681d3001407483850f9e01741ee83131d62079c69a8173109e534c21795cd02463e6a0b9c00501d21f3c02e8eb103be304c1999479000a304c3e7805d01d23ac40ef838507ba0c4c1998173015e2502199d3a107ba089c64d8405085a10aca1b90bf153a1fbc5de40e9800a1f3c02e80e90666213c217933d1d362114421862720b6157c252863a8bff295430e8a56894b00140748c13094a2a0c9c88a86894b001460980e90666213c3e7805d085e) (ReplayFast.packedGroup 6 0x3c8a47ed3ff272e012c09688fc87534ffc9cb804b027a0ea40d3812f2e6e0c4c47ecc291b6623f45298be197c228c247ed0b71456273c47e89e8a16f490468496269cef001436c855b000a14546bc94371ba300444d296932c661cfc3af931e9af3110493b48b5800a39cc0078ef9036e58d4739800f000a14543b486a3099a561425a88491df206ec0db820b15be35b47a18dd11cee17641da85db077242dc1c58315015e35e445a8a529af322dc6bc8a5aa16f30649ff939710223c8e4ee8f29149539de09e83a92af53746739800f000a14543b486a3099a041477c820b009606ec56f8f431762374473b813d1d563c8c0d387e1025139de2ec8e7707693c8e09e8eab034e04aa6e8c5bd1ba139ce28a80050c0238544ce9277002138563b484c90d4537064d895b7137935466e08a068c4b01f40bb4515845e14540a1818d1aa2189268bca6b119f36c45264625845e14540c681430c4a01f4739800502ee01fc00b84cf1c29145611780050a2a15642ad85531e4635b431b45159ce608bc00285151f063284214842b0b96526cae28d170a72456c7f74515845e001428a86d90ab2156c2a985d528e242dc68981bb119e0ed228ac22f000a3fbca4d899d1fda1452873ca390826283a7f7c5390a7a1a8a739c22f000a39cc2ad90e7002e154c2ea90b700fa0634ad08773099e3fba873c55b045e15642a98f22a1b32a043628a4ca16f003c13a83b70592133c7a6505d90161c64a09417782ee0eda827c2bd05721a9281aca811a1229327f6c2bf05861a92739c22f000a344c040807f286e175410b92169c2b005c009807d085a1dcc7f74d3f9a7e4172634c743148d1c468278a808a5b453c4e644259cee38540318e72845f08bc2128405000a1c4400b8c691fda10a42a98d6d216e1b64ac88735119e40d475881db036e06e41da93750bae173c29650b7800a35b42a98ef9036e3ac4b1a90359cba50d481a91792d2135b627e8d6ca06b4ffc9c3948b286a201cada4fed98d21c44117808100fe10940028451042e368c77c86dd0db24e5c6b6938727fe50d44c28ca92b6935b63b08b1298d31c446348ca10b9e345a634c4250e2200146b68553045e020403f840508a2085c77c86ad0dba1b646d18dcd075a0ea42e781bd103e20843ef870705461ce40f7851718d21cfc29f84b5130a3fb45268a8f1502129c32987c09fdb1d0c7f64c6998d240d43cd8fb30f8a3eb4b258a3ea06b261486c882f0f3e1fdcb258a469b9b345c2ec4da38a6e14cc6514d178bee2bbc968826f84de0ed2388d437045f08bc00290350db2109468b80170026368c9c39139286a56d42a984cf2a821aac0a181bb0e220ed26d1c005206a1b6436e8d17002e004c117842504f6154c6e68143076a4aec34e81bd054207bc6d1962ea06b109468b8017045e00142a990b7000a26740a1842d2c12101413d83b5206a4fc48d58702a06b00142a98e5d002e13e48dc903525761cfc26786a703e2439c41787ef141e28e48b189f6a06b005c0098f9a9a2f001468b85590ab651c268bc22f0ab2156c2a980771a2d352e2ac855b0c0126767e9899d16161a92117c425080a00142ad822f002e58242a98e5d1ada44e489786dd0db2012c26795410d5610b40a1818902fe06ec1da83b907da0fa496880cd0bee176458387dd025636cc81a8f1521d6352a89cc2c90ee544be0028425045e154c00b8d6d216d439e51d89f922c6284277fc7f70ddd35b694b950f04f620841da813d15b908be2ad8d6d0ab2508401b9471007201dc941822f08a21f7c19d4d6d8ab2180245bd3972b0a22d42b28567094e589a45ac8b714c1183608081ab031d180601c803b0d4d10962a98005116a3e0c2ad8d6d0c1a180421288cf0b9e0ec2467d38721ce50d2300c08123ce1b6477c8eff119e19f433d81b70a3209fc3004eff8ec23d847e284c91dfd42de26790b29f072064793c85116d935b645a80050ab635b485b855928e23c9c7c185d9027a328439a9387286a12c48738ea7075e09bc033852d8a3e14c429686aaa1cf1c44ada50bd947e32d45234f83810214dc7a184f10a66328c36e92d523b21aaa793c0050db23e0a6c1c5590ab61b647cd4d178ab2001401c803b0d4e1b646e64ca190a2264245ac5531169318e9c88a94916b18347938005116a176c21295fb272e42f2212cebd01d2109245ac60d1e4e00142ad90b70ab201ec25888b50e6a318c65093190a66147c8dc8d16994350d4ada9387000a2c3c3888d8298c73c9c002860d216e50d4ada8735270e1564258855b00f6318c98c85330a3e176409e806704de1c441d74c63a86a56d49ff9387000a328472e8c6326fe41a282eccf9148d318e79888d5112d22d6002860d216e156c793807b096222d498c85331162176463183e91a2f4ee46c14c6380fe11340d387071d56345c36e869f009644e440f87dd0fbe04c419b8db318c639746ab905d05d63cc4508505d93ce41a498b4f319406183c7984d5793de0bac5034d179df2082c753821718320ee440a87e70682355c52e8a4d13f22a3c4ef8a81094e345a6abce5d089a1c1c873906920ba355c89790eb1efa2762897cf1b2b5d22d62ad860d00f63c9c0028b0f116a0fa46c148b58c1a01fc2ad8005216e01ec6508105116a2c3c0258f27096244bc39f869d0a6e14c42ec88b1027a)) (q (ReplayFast.packedGroup 6 0x512c02e8e0595322c42136c7272c3a49ca109c26b1bd2188ca25805d27a22a6452a8aa90c4655ac702911b04da11143b386232da254242ad8559042622fa73dd0ed152139ce16282c119b2491c3824d81a416285a296d0b10d55100673d86ad0da23c8c4e7426b8a5a09ac002884f233d09ae29686231b02100402e826b274510063118e73149e3604a20416188fa120c96a82b1054a0584200426b909a10dc1f1826b103d4eee52a8aa9152e52bc9fa8dc49ce736043118a990c0639cc981c7ab1b8a36745224e7394aa338451e4d818c4614b48d093f51ce636045324e738a5a46849d18e7328e23572739c52d23424fd43118a9914b238469818a3c8bab285ca5d8a5a8a874eec516452d8baa001473985430a59221e4e7884b194d150e2a18c188a5b175473985d50a5a28d453d833314420014523854313b20b6c44389f319121c1c9ff884b103620741fc8aee910f0b6c1dd83571c721174546840510964b72296c6232b0a17540028623066652242968603110d31262029128910f52543b585431f4e221c5308d09147d221e4438a291462129c3da8b04910f221c9cb87b51096290c4ea940b140e3224383881d07723122443ce1113aa281c1a5840705e61f3419288870add38467088d0913fd38463298e10a9370bccb984fa7a936285261bc591143114b62a18c37109646342964c379f4e279c5218a29142a273461b8a4a9f4f526c6848fa713dd14b6a5189e70a5a290aa51d4a32e5a2792a51d49b1a1227bc4ea8a07080e3f42a4dcd09143952262ea800514ae5224739c0050c461b642ac8e72a913294c3849488a92b0dcc9955489945628f42a68543290f37f44e74c318f9a458a2a1c6dd0a851756311944b1862175402e4c318c46512c618947b94c62b1c5274d81ab16358c5344c318c46512c6c08a9918622aa43d586b70da228cc4eb954f22622822618cd5d28f6188ca258d81153228ac52a8c051b8a1f6c9fa834f2e4a30c4500547b8c46512ca3cca9928a151c635686cf0da2150c4e6546d94020d3c3ed45d588821752a2fd3d119661304261899b122e15cc57480d103e22c0c95d5441958e298a73dc6231cf5423e40f908f103536063118a9928964f942e5cab5288109ae57785cb04d517562ea8d80a47752c491d5451953e2a5aa25c6270c4618a4a24cbdd2841440e5278a3d22062952a21ca49151629f46848a58a88352c49f3543380fa02044ce81eca84709fc6d65417888621229fdd2b729014f5e2229552a0a325bc828896aa79f29fc5e28a86a47f48fc42453cd954e2a8c4fa53c3972227c244ed533113a26a29d9c9f51446372c548533dad8a4cf23f8c7f10ddd24864fb8921141d4e9e1dc880ca7275ccc54253899ee61f529c1ca8d0ca629fa9c0c6c313dd4dfe7258820a6f71ea49bac6c327cd4d6e54f93e6a68f21644214d8b8e7e362a99ec18510913d7e7af8beca66b1b249f3501d83ce4072999cdc518e14c86076930ea6331e9c6e2527198e249c488d8a08a61f0dc419c53038d9e4f9a97fc6bd0fb54bc635b8920a5bf012c09441dd83ba19f2962cab527cd4af65b7806710420a8433e52bb867e2832954c387254949c65198d49150d423e226908ea4d70a94b3f526988722692930d2f70fa9497e3678a42a4a33dd43ea524d8d8629fa922d6ef13b949063b59277247f210421b88588a871dac2a1523d9912279a598cb3109c536fe0d08dbea4772a8c3ea52358d921b2c4e65217841e4db2897d12f147139ce31386291ce547de3628784a3df28e48ecca4b191627728e2c19908bd468e24a86a2a3331da4b75518d888a4b728c1c211267545ee1dd845ca2ef0d5c4d3516d8c4e18a4008515f8f664b128aec40522c52e66a2e9042961b21fc5cc455f961a416c2af512f944a283c203912ea2a701245a1512f944a521c51c4c15982a284c6e589e4982b3054b8050f599862732875c627176142de3858c649f6b167435d90f49f2f10d47cb4f2d909e18a48d14f238ec6150a73bc7612d6d39ce2678fd29ba32c5c7fc81e900ca12ba6bcc21106fa429c7314c739e8612547e9490fa666370a45bca17142a287451084a71e591a36383867b27fd10963b187048667001428a833300fe18a42218143121e43e40f6884b0ab61a3400b83b1076e154c1dc8425037206ec1f384c50c1a0e2c26783150d4e02bc36c88b714ae296c6398a528d1b050c1d4c4430c490cce28a800506660ea46bc855b0d1935e621f8e57042e4ca404886a50fbe210a346c51506660ea421f831b000a1a3473b86270eee4cac3ef92dc8d1b0ccc1d4831b0a2a001473986270eee1dac92b43338a2a0014427842f066643e496e953b09aa189c44d800f001a234c9c890be8753145400283a90c46189c5ee855b0d1934fe4928a3497bb005c00784cf0ed63d32346c5150752001434686d90c4e50846e848b5945628f4ba189b28d1b14541d486270c46001445a868d002a00343b5844117ba0afc26786a8916b003ca00876b1f691a3628a83a90c4e0014a1080110c010ea628a80051af2156c45a86ad0dba1b640258e77001e1da45d88d6d15be21243ee87df272e4ffc2a981052b0a0ea447e8db3025e390c0db81b90d560ed425a83b90d1a3c8c7668a7a8d1b34fc3464db3acb2069a69fc0051ada14543b48e43037e06dc35584b51a7e) (q (ReplayFast.packedGroup 6 0x45e08b81d7286d045e5d682111aa63d641b791fd022e23d412841f381c21b8c0af919903e63f347058a37141a14b4553834b13ea3e6c4ed452d9c16057c5118a37141a0384371919903e63f348888f9b0a5a276c16d89810a9a29224c0c78d0da62922296c40726fa1cfc4c0852ca223288c51b840713ea04e47e889da9c170384371815f233207cc7e68e0b15463e6c5564e0b9c161eac7bf415390fe216c06f81529f371b6c33990b9222211e209cc6db0ce611e409c8b6f26fe4af2705c1f302be03848cc8a990dc6226c5158a01069e3e6ca5887db0d5a1b444e78d930ce642e470585d9222304e45b74f9b945628041a78f7e9d1b1b6c7468d9283e750c40af937d1f362a2c5068a7d14460bcc0f94f9ba8622a647cd937514613e6ea188a99072e0d3c9ba8a069eff2a643ea4ee99f4e2882312cf7f1469057e07086e302be0c6c988843f0e7e1da4422877702862edc1db817725a220540dc81bb1b9a143c0488681068244441cbca990c45057e3718625080a110c8b680dd107626947749293072e057c9288f9a82bf012c2dd91d5034e057c2ad810526354a4e1f48559286e077c58b88ef062219d4b91839aa4a32a64a589250a4bf1b3c36889cca483066c4d8523f801a40f200ec01d09c945b6a218c232ac942661058ef89f37299c51b8a0d13ea36ec4df4f199e3242644ed46258ab6156407088490ed22114371916d1f3619d47e681430c4a0edc1d881b9102a1a028b6c0e110921da42ac84cf0ab61cfc371903d028618941db81bb0d4e1ab4ab291119516292498b8a7c9f9b2fb444d8d9d2c65308e7e68c22a1ab29242538a7c9bdb29646f68a52a07b00440079633263e5a4a371c5530dc6001403e808128913e46a52880697bb2f7452c4e39896a375a371ce390dc63e4281dc5a7142d38e6070903b0ece38e491f503b9c724fd40709241289a39e673c8dc516a938e62a98e389f9b1b0c92f4f7f945234245184e73945621a65008a3d069e21a271cc6e301c22a645279441149e1eac93b91a1088a28b48988a029c2f15ac4e74c0594aa27a486a8a2a96ab2a1c8ee8a8295570d3c55546e38ad22a645aa8c050dc64c0c02e4de984d628226b2d66511e1343619b96c9067d1b8e5aa8d0d150a1b8c35c8a488dc737a42b48a8b0dc62922308ca850e82256c48b8a9f14fa1c246b286110f0a1e1c16c903c9acb2a7c542856928bd34365aa8ab5180a15a470245498a92002a602ca590ad22d5454c8c05277628aa602cb5514b215a454c8455155243b42228bff266e30125aac5590ab62d525eecd0914912d56040856900fa2f7403c4b2fa8b6432c43a83bd08b907ce3ff81f291a7281c314c6c31621189e1a78d5e8c4750c43ea42df85b65362070c6270c52038444d916d13320034007803b05be001466c88d3199e5a4c3da8623217e44446b146238c52189c070800f22da003401d82df000a333cb49899919b2234c3118c270742467483b914f287d188e16f884b0c4e18a4070800f22da003401d8005199e266466c8333006a474c31190ab08aa2cbc5948b55211d333e36c8fd296ab474c4cc8b2920ee1154006889b0bb617e466390d3019a461c1bf8128965f115416f884b01c245b43148627001a003c4cc803b000a336446983330c461124421873f2c663f3498b969285bf038431386291c2e0b7c3fa8c70955f41dc5aa943e8feb2b1c44d42df81c2385c3138629001e45b4006803b1332336416f90bf22221006006800f1ac90fbe2c88d4885bf385c16f86290c4e474c1f78839107e4a9a1f7c6290c4e226c31190ab0b224acc3568b1085bf45b431486271c2e226c31190ab232e084c613826b869e23c2109c00f001a226c1d09077069223c2070c62304d60384109958505bd084e002821309aa1d9c10c86a50fbe4caa16fc2df04d60384002821309aa212c4278de90c460fbc3d8932707de180c311826b1bd21d9c070800504261354427884b05be10043fa90ef13fa17ac3e68b2f1f8a18e66f98a308a4700bc6864401943252946d88a1487df09ac07080050426135442586230c0629a450787cd165e00143b38f4d28410b7e13580e1000a0aa410984d51096213c3b38de9142e28ac52d89cf05be0864a4a86a513d21b641ab8e3914a50b7e070800504d6084c26a884f14560aa44e78de9142e212c52d83c122162802154c6dd1e45084e00287670c4e188c73940e1842609ac0708de90c46100402e96d327ea10dc54c87d5068218e4a1040e19efe09ac6f4862308020174a208f7f04d637a4311840100ba084cb6993f5086e2a643b3860327a2115415492470bd62c443ea92930d5a2a7c1a0834906aa2abc9fe8eeb07de15bc667903b0c8a192407085230322217423d814b05be019a923cac7150d3dfe1358de90c46100402e82132da64fd454c8e78880309ac10996d327ea10dc22a8623153237a42008a59152217ac7bf82192a12533a7bfca590bd6188c533895b0552180c9be8a0d0ae6335c322864901c215147bf885c88031004135862315321d9c58886ad1fda174c382440184d6084cb6993f50801084e311826b1bd218a4313944b00ba084c9235471a0be2792938ca2b14b6352450052479532216488d927121da1adc58850ed955255aa109c26b28961d9c314862704262a7c39395108427084c1358de90c46) (ReplayFast.packedGroup 6 0x45c06e80e914b2017451181ed0ebe07cc27e8ebd2d721c143838ae50d5612d452481c727ea5cf454841c794b2375c0e341f3822e037407080e900ba288c52c86e30c2228dc0f993f51cf507ce3088a37027228340f68bed030a05fc2ac875f1446299c0f984f904a6084c4fa4253a18a5b2cb688add02d603242e44213941a28dc9be8aa70425071e0e38a7c84270bcc71a81f121f903a608b80e101d2084c3b290431082094c21a885884a7038408b80dd01d2084c5cc87650dc62104821847108de188c15784fd27ea2a6431496b90e0a32f45728e6904a64ff49c4462995325144311c0e1022e03740748213173213f43b2807f27ea2a6437181ed1d7a43acb5c87052d5211b465e8ae52d6e019c9b693c10fa9084e07481170dc60384109813915324fd496242139532045c07493f50426038437192c50c2307b43af92688427184407493f501ba2a640708623055e5a941098ac913f9188e08b80e901c21d7c99246118c2251e20afc74d02bd184607481170dc603840f6875f134a210421c88588b9b06ec10d40e9822e03a42e687271cc91736a3c811701d21d9407080dd09fa210403f86e31d7a5ae43828813197a2b942ad93cb111258fc35240e9822e038454c86e301d2293c3d585cd0272371453145cd81d2293c3d58a9914061734a579131145917360748a991aa62982074c11701c2037437180e902720abcb93811701d203843719479027307b43af8447134903a608b80dd153203a4a5788a3247503a608b80e90ebe51e2074c0dd022e1b8c0748727192e19d4b4f40e9822e03a454c88d32da609ac3148a3081d3045c07496d30dc6037454c813883e75b2c9f841398272071e39396a10cea325a09cca0114560d3c31140e981c2212206ec1170dc603746ed8f5e81bb045c37180dd063610fc8218f350eed037606e811701c203a43b28dfa81d303a4221842f01ba1b8c54c90bf232e352473740e981c2045c79a86e30272173482187f481bb045c0e387ab01c2045c30881f301ba20ec074902c8c23038408b81f310921c9c94b86ff2c5232620f9c0e1022e2a64371813926b5071e37181f30eca071a0f9c0e10dc6505c32d889a827307b43af8443134a35b4a1b411783e604e408b93f5153239e2200c025151a1adc71b4139822e1b8c09c861101c2302423587691546259445893f50bd61004a5b843506da260489d4aa386362a8c3bb4611822e4fd445889650c222acc5ff8f7f1f020d4c1aa91dd13b226f436d92a897ff509c5eed3ff23e12ace2f594b68c23259445880e10272045c9fa8a990dc637ec3b48bdd07ba18440088ab297bb4e445058c5113e5100600884009697292c98b8a7e954710d40a1861102ee085c7264965822e2594458415390ee21cc431815301be42924b2cd9d149522c608b8a9927ea384209cc13903e7296408b8a8b15224fd48ee4139969622c40708aa3055e25940f9811727ea2a6437187d5068204e45ff80e1055e2f749fe943697ff2ffca388a1297ff1f541ad89e313e652ac2f58d5882734fd454c87d50682509c5ee973b27fa2ffc09c8981066e4f6c19c4bff888e4d9c006822697bb4fd4a7a4b4b9546259408b92469547259408b81f30dc603845518859176221149b38447156717ac2004aa3822e07cc070885908d62ec4b444965822e22c40f993f5153203845158965055e2a8c3ea836706b60d944d989e92552273a551d4f514b5259637180e110b22ec45a58844916307cc08b80e1087e4d0a308c14308860ec2298c1df1a9507ce08b93f5153249c40f98e050d5a14c45468a351a92282a298d27104264e4451c42138faa0d04551834f27fa46b20f9d3e7249a1b0c5038d491461045e54c80e1022e07cca57821328a20172109c84d228d07ce55986e303e6045c02e80e126225b1421f896513ea084c298853714b2299c5428a3727a22a6430895d51b9a04f42e78b6f116219d433e81b714920cfc25f8ce48c2310fc5428a8b14ce4f4453e86110e120aaa5a5c44711352ace08b8a9915662b1c54c811717ba2acc07082af0d6e28ac5ff8a9716960d944e78d0d83ca58d2559cab3162229525eec1f3022e1b8c0709311087e5b144b293d50dc607cc21f811701c24c44b62896529622a646e28d6514a925961f491c916fa04f40a28d0d297e06ec2b6c29504fd07ce08b81f327c9150e0f283870621084e3b8941717d907ce08b8a9928f643b458886b71bd228ca0aad05916ca1e1c3c281552195057e1019144822f1b8c0708117109a35cc4228bb1087242ac97791970022084a09cc00d1332343208bc1f302be03843718117151628dc51185431c1627d409c89db0ada2fb43b4929b1fa115b64fa89db0ab628dc22383bb05b625944df80ef1cae15b22a1cbdd14f9045e0f9815f01c22a6408b8a2b1e32382c09c85429f371d1c7e04139957e0e5c29d813916293c665188d538d862a5a08bc1f3022e382c6a9836706b63dd429689a89c1707cc2ad815f0dc61564705943700ee3f32705c21703be06f4ab682809aa72a642d0d4b10fa914b655f8211072e41bc58a439784224db208bc1f315321b8c070839706ce0d6c1b2852d088e50c46a981171e32168208bcbad022e474a6a9d38127cd14b61a088490ed25584296926f067203bc4d3452d9eea14b44d4498181de4c3a296c21120dd))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3fc8a709f7f15343254c15aa3a019a01eca8114ba00f460a8a929f1b1c6c9154c158b561edc99a403d982a234c54090d914ba1edc4d18963123e15347df84e5151200f467c8b1d0e361c747c9910d0acd00f601e87b71346258c48f81bf039a073c4ef90a314223f043348f930ace3e348864fc19346247c3838719152a5afc2ed9017104221b41dc8d4100813efe52e8685000a29dc2ee96be9f4b1c1c8e342ff87721edc2b3856105fe176c8068cf89f03382453b4f7f81e604b2239c4c708e63fd27afc1e700cd3cd625c84bd15a1065e2f181969e5b472c52c4f1994a617745364ebd8aaa59a41884e979d8e29d42ee8a5a9cff27bc81f8a6c9cf71b743f34e79877208aa73bc6dd1af139be8b5821116ce1b7408e933a9ccb4ffc7504c458f6a3112726ca1913f6278c75189ac8a073d0c281499795ca265a721c18b0c61384628c85fc9c1710e44ce4e0597722afc2198b0a9bf72a4ca2b87d49bef29648e585648c6318c402e86369bd320746edc51d0bf937365428ae91515081e02e82069ab335642b24dbd83ae0fcc9c54d83841e0b8412c423b84761a9a6b6cec72a4535963f991f09ab33b1c2ee8a74883310645354d5395222c4452d4d4980ba18c44234c7b9d8e074a167c2cf08123e22636cad51475137e52e80c913be2a3c6a48d531502345c26f85eb152a2dbc63644df871628ec06489df000a1b643f3885518f62dbc24d84de9a2f297453b85dd1e5e345a6a9ca5d0cc6194c38486c711a61f026a4ca3b14ba277c54987ab0da255ba686c1df000a2a245268a5d262a325a672c34b1a49325e5358f2f126931ee00286d90a6219fa636ca5d0bba29dcb928857000a1b64298867c89bf088c26f4c31815e158a26fca5d149a31b44ef86d30a9a30c46838c5909be1cfc25a8fc5151200147d08f2f0dfa524c973931498db36745494c3587e6214440e4c31949a30562d28a5c97ff2ffc8b5800497ff0df41c78bff0a2a28ec1c489f914220bac52e839313865dac5134bff87120e4c5eeca7713f2270c81f8a5c973348bc53b4b4b942228ec4e18515186a289a57dc3d119f52b261e884550f660be45a3957900ba286a563c9fb1b9627820c7c8391076063a559d0650d02079c0ef928d0a22019a553caa714aa275c557c6d111912a9e563861c92cb180c02e93c712ca39fa310c05d0c421604859496580ba259455387ab14ba4f1c3018e96954f037455386ad1a1a497a553c0dd0d9e56e4a1c87d492cb180c02e93c71cfe180c02e93c712ca2a9c02e8603278e32e447e4aa780ba2a8e4648a5c92cb1b0c4b249a5945a165451549659f7e2a0247eca5711922a2a469ca5d1f4a2a02458d0d514b1228e63d8cb91525226e1a689be91130a7c152848090e3474c4cc8aae8fff1d9c9d8413983da111409c47bd8db642e23bbc43f10891b8e4e58369135d18a638f914a89cf0d045c4447183be0062109d425144507be3b58840825f0684b43410b8cb2526a070cd47135d017607086e300ba00140f7810b08e204e42a9805d000a07bc3af810b1f8a03842ac8213099d042e2a9805d06661b8c070800503de042c273812e8bab427450b44e783da04e422384fd1d7a5aa473b412f82164e5c02e80e1000a07bc3af8841109e0ccc0f685590dc6084c8f58449099e05fc66c86a30dba1f743ef915b009604bc00981bb036e175437f8e430e0e3874ae185eb182907be2a981ee84a7296c50b8a01187a273a0f7c1ef00ba094c238c0050db2385477c8b170ab659a2129c05d000a360c0f7421386660014875884f233107be2a9805d0666042c0f78f2d01c2084c422800510824ffc39f807f04a6176c9f884e70ab2156c2388df7183218a2129c05d000a0384109884102164ffc0f7873f06663cb403f94270c2215642ad8df71832094a32dc6dd194d18a62f59244892b52e4abd42af892a133a109c2130e7e042c02e81ef1e5a0ccc157862929490abe02e810b27fe084c39f81ef1e5a0ccca138611055e18a644b93ff272e482c311cb4b151918469cb847884a74ffca138bdd2489084e02e81ef1e5a01fc085800501c2212422381890ab2156c6fb84cf00961aac35196690fba1f7cb588e4311f907be109855303dd084e02e80050dc603845d888410e7e48fa0f7c05d06661b8c109884f089220ec085800501c215642ad89a500f6085c6d18ef9016a1f743ef804b067618448f38281253e06f40f78313015e176cac293970aca094a308c5d9245a055c3de4479900e296a157ca1d1be62892129d3971e8a296a109c05d000a1b8c07088490e7e1da491f410b80ba0014070884b15be21145d8875f055e061410985530215084e36c9021298e11e48d58b2c82170abc02e800501c22b7c3af884b108a15642ad80770426042c57783f915f5042e02e800501c22b7c3af884b108a0abc223873f1e5a156c2ac807704a62c3c199952b112e012c0bf8189080a3874847972b0bf203346758341072a04ac3f186a703e2042c5038c3113dd042eb95810b0f9a38d22e4c7cd13fd11c652b8a1714a61ffc6de42af84a6017400280e115be1d7c39f884b17621b8c0068ccf2079094e02e800501c2212c5d885532161084e40d881f24d64fc20f9cc6d142d01762a9805c838f0f1c69c41179466291462c89d681d321c450040ddab724f9a02ec6e301c2) (ReplayFast.packedGroup 6 0x197424681df03ce2dbc1138bdf095a144433d86d91cb2470c0778149076245fc20291410df909365de841f049a012a756c84b10a228ec1998a2b1d4b28bc2ee860929dd348e96b91c8999f09fc8e44c7196f20c42613c5dd1a6d30361f4881d103e2ccc5b7873302ba52e40ef960c97db3f2424b86a696cf28fc4d88a3d21c627fa498c84b070a30d41f98ccd12620fcc61a838510964bf454ecb6f133319dcad24931926211fc42281631ea124c621c843715c6121414f82e49253213cb559101234a149a466c7af26e1230e0cd8d2290e32ef420f808f048e012a3fac6090a550e865218709148d00ee7568a52806b149c7e640118a4e1fd45f6400d87420034a1f852717da1afc466400f8e4e40c2006c999001e0044006803b11865a4c9ac8c71006a149c5f68b6725fe58ca01ac035184e088c2938bed0022003c006834f10e1230e2938bed0f522d9c46193e692330a7c17346a996de1ccc39383ed1d4914a639696ce8453149c5f68035184e2d9c0078011001a00ec4cc89190e7e08a41a787db0d5a1aa42948c70923b0a4c12a4919806a246448e4229a3a600440078999001a24a419d852717da2d9c1a0836f04521f5248ec52717da309c01291d30022003c4cc800d106a1014209833f12512466008800f001a183c3049169215500d62938bed07422d9c01a852717da0e845b387d4919b2d9c9f343a18a4e2fb4008800f001a1e9c3d6891d074241da461c52717da003c008800d0076266435686b70d4e31c2459c7c90d2d22963fc926a8a4f149cb1948a18e922b4c3cf96b48a4f003c008800d1262003c00680110a9a149c855922f1142017428a8a9d114a183c3e289192cd5149e007800d00222d9c01d8931271216e4b1991870a9a23343568527199e1b74461943f094e406a293c8cd001e0034008963312622d9c00285270bba303445986df1b1a230a606d389001e00440068931000a149c2ee85b9230e58cc5b390fb184e303448e83a1270130369c485b9230e58cc0078011001a24c400285270bba34dc0089389001e00344988c7116ce58cc2a68c0d232e1f2c002852700ea2a742dc918706a2177487d8c2703f623343ee86032326451c2028b9b114923364668c0d232e4e242dc91872c66003c008800d12622d9c8438c71000a1f2c29385dd21f6309c8ca90bf0fe6466c54e89191b2923369c4800f001a0044b19854d0b72461c4988b670fc62334613819b210e001429385dd0c9d421e0069086919b4e243f18c0d0b7200340078011071e0e146e888cca7630de49c5c435067930360078011001a089c9c485b9230e003c008800d1262474c4cc8b2920ee02f4b198b6706f20df4613943f033630329c4c00f0022003401d91d30b1a154c29389310bba180c6839632a70340fc83b53758c0a335a9b6c73f223d4d56302893496cf003c008800d16ce24c2999c1cd04612d9e2d296328a531af4b194035a7ce4ccc35683410022003c006803523a626649aa88b304ae14a483b834916ce24a29aac011001e00349aa835320ee56f4494487186b621c449443a580c209cc94c42898b624f9a112c3a50826117c2318289008a153432682250c9d45b68b68a6895531eac554536794ba17ac54a535ba1aa158299bc9e713624d0c02e9336a68729344f389b12792145499bd03f14814cd66a389b0a64f333461a8ddb889a376a0cbc5dd1a2a196c0cb8a43150226e43048d369d0f02ec2b241978bba1ed468a8bf7198230642ee8d1517ee26c452688fb127e27343fc86090c9219140cb8193033628a41c28e8713fe49f420287b5106220cc3cd87510ef20f0c0e5866aa4fb0e142628b5b22c3085c4874e87833628a40c886090ff21f1c66a8831142a1014743450b8c12341a20fc38b098e3fd40bf8db2883b262c4a5890707121b743f3836b0fd626dc2c78a410092294473b8a05083e29c4154850b14ee1f1c92a9195145e4cec0cd91610bda17a420e8a1b07d2155c75e525594a229d474b8c3f1be5142e36e83890fce29043f58a51083e29c43af8cde883f4c5c92a874314ea212c53b441d881a142c20f841d219621fc43983bd08c149ee7e2902fa05e1a9a300cabf0996084436d8ef9072e49f43008e5724f63082992c519297217f298fca1114d6297487189c2a63716cc87d530f86fa3b12962d1ab02d21a0428c84912bd6019a959c98b00ba268a94dc7f325354a7e30786052537284402e8a04a52f27fc4d585b321f61774500529394122844a0892718e92366a87dc54d21f549ae30c96b4a4d33f1426586d9200e06dc11e8dd0a4a31a8c925c73f249549365188a6d1bde281a923ca950c1229d291fcce3136548eeb6d8a34a45749fc37e516da2da27028fec7af1d4147ae3e28576822b5ba408a516da2da283a8f3cf551529477653485e114bd47562ac8d4b042e3f22487cdc30146243a8e5c5351c8546b654a936b19a946662ac855b0c02082c7e4516d95ee2a528a5c9c12263283c53a92f514d144465008a5d1bde2942886ca610f6a293a876c3b5075e06148c250eb8782296a66eccdd2bfe5452195cb9b296a0caa86fcf0d14bd435652584a714fd42c625386cd0f81428e5028413145d42764da8ce3145941beaff8b9aa0870e2c6d992dea07b1f1c417502d8a32019a810c20d21bd40363048a0495b32b64a8a882e9f83)) (q (ReplayFast.packedGroup 6 0xd41c083110342031405793970702075c03b85591aea155472e823b08f636e4353823f2d62163c74b85650c2136e620286dd1b7108ee124823a885b10b41d75441a82e47d2a1fc6a304821aaa8faca7d1ece37ca6dec42d006936e641788fd9526228e52e8d9d14990486031806107e203246dc873c80bf017c090872d0e5e586a090c38107e60c4c090884d0702017c9a483f3019203145b78dbd00ee47d49e388fd0aaa466418895851e5e06fca0b8a7d11462a2a47ec05f019203146de80770aaa0fcc9a4805f0702048442680c916de03146de86ad00ee47d49e395850ab20c4479781bf11fa2a5c4518a7ca843083c1218dbf006947d61c08211175a49bc03c80f301a2429cac294370d5a2a5c5498a67004e29ca45fc2490909048609086db07020fcc18882a3117d048602f81210546079445fc8bf0e7104861f98381063203245ed851d00ce0b8c12d8121090937de3528ef90ee5017e6fb805f07e60e045ed933f062537de02f83f30702301c18880c70546019c45fc51d17b5017e02f855707e60e0418881d70147155403b405f917e2eb4937972f0146017a45fc84d269222fc36d83f3070247d418980af1bed47d61f983810622075c787c55b1e03156403b4df7a8623c047878df6a08317745024f0fa3663c3a45fd041117e5082787cf0f23e950861c08557254a301c22680ca917f0fcc1c08add2842031c18881d70aaa22faa13cf6d105950861f993db87020c4a820c3f30702410418951f5a3ea1f52820d04115ba031c0ac87272692213478083f307020c440eb8d4b117e125c35186a70dee08441da93db282f308c54b5041a82e0fcc1c092a52081505e0318381180e4f9605380caa6931b748f3c85116c501e69a4926e80ef01dc03c407b9e5e29348f38db114d501e603d807900694f6e5498a73141a288c533861919a93c1e78393e6a7ab1bd435147ed872216e43f653cb8cc629dc2ee925b949a234c92d53c18ff6200453593bb80ba297a9d6c9b513a228fc527800914c14e964278b3ea71329b436389d2a703178477953718d86294a149c29305c94d6600b80650a364a3298ac3711fe94bfe3d39480a5af182476c9187029d4ad60db821aa55728ec02e8a2ea4d72b943824b0b872e18041088abf1616062419d51d38d920a228d2c05d234a1bfc37e8e6900ca49fa8d2c05d0e521cac93f8e690e090046316862b0021465e36f8d78924700bc01889231265461e41682b5106145fe36e80b8a2d31b7c8cd5141885e206285fc93116c542ae5088a031cba3bd2649c6d319a6324c270509d8e4e206c33d8b2d8a322cb2843c4470069081617c95df07760c0c10297692b6541de17c8a31039a5b927e6c619126908161028a529d5b5174421853d108932ae1c28b5291c702042284803936e43ec520424d894e26c2113c3e9076a58340308226814b09342ab80a4844f019414c85fd17bd029665580a510962144113880314be3cbc4714d0d86e60c4a471d395149e177484e480387d2093440180a70625200e1f48227014a212c1268cab1e5e238c1b98803080a02b45be48e393861674053831306e6238a655c0a510961452401cb77136e29448b28a0489bf26f44aa8a0a849b0294425822707d209345ef833310063ab426f83110626032cb9b8063089a0ed41d886f704f61be45bc8d0d1f9a10f46558555092e18bca4f4fcd880a0ccc2aa8fcd14be280c818cdef14d53f3679793952ec63f345288a011d32009a7e6cfcd16ee28127e6d16516ee26da26fc0a510060ccc1268bdf1096214411383e907120dcc3ef84df062e55ecb9b844d076a319c1d886f704f6086c20286a51a1a1554a3b8fcd1376298c52a916514113f367978d238e9220d226fc3e905462de40f591c9076a43b426f8017030a018c22684510e0a02042804803900609345ef87330e4e0fa405282272e6e583400b897903be1f7c58b4803844e0fa4246824d17be1c9c19980a51096214418988ef06e61f7c0ef8d0d0aaa125c7978e5d24f6200c9d646359376327c52242958d5e1a42126c0a51096089c1f488130a2a4ad424a81b9052a343412681670c6a0c4c3ef8911892619ea126c0cb00ce0c4c47c85190fbe19ea052c0a506660932052c3e9103a207c28e8c0d002618d44c6806721760294955463580c22442126c3e9103a207c28e8c0d256a0a64033849502ce06e447c422787d20e2c18883130666032406284df052a019c113881d0a3a207a113c3e907160c4c06283110666032426f81b91a1a0a5403388511096089c12686351e5e3974691807d04fe2b7427b86fd0e7e20b441a87f92145348e0a48c6708a20ec2686c07b00f201dc293463587160c4c06283330b72155403d80770c6a57b2126c84b07d20e2c18883330626032406284df03724c5412644df87d2348a126c84b07160fa41998a7714ba177418980af274a093424695fd15010936428884b07d20e2c18980c501920ccc18884df15ba2f7c95a85fd0a322de433d86d91a19089e425885107d20e2c1998311049a089c68b4f518a9a48ba113c3e907160c4c0648311066603147e6829500ce06e4113884b10a209347978f5116f2375413f8add288e13dc37e873f20620ec42028835906a1e644195031927226040a44fcd87d247241da843d02913d461f4838b0626031406483330622) (ReplayFast.packedGroup 6 0x50fc82487c51dea2ddc2028e6f0636104c9e54e6f9a8e5b541be8e630e9226ea6ead3951352338e67189e4919f233c19985fb03fe212c79788330bb63754737903114bd39be6d88901920228a26eaca031b6227fa480ca4113fe37bc5264451876a0ebc0c28450919f233c19985fb03fe212c41985db1baa39bc9ea93a11e5e24049d086eb1e5e297c53587fd2111240648090ab14dd240649a8a4112022932467c3330bf607fc42588330bb6233c6ea93d51cde4442945ca2d145224d45194e6f872639ba888cf2f274244447ed928b126a29343a48ef4a22329bc53190ab9af62912467c3330bf607fc425883322220ccc2fd81ff1096204c4678a0514164a4c85586dd0e7e1bf4351851124fd233e19985db03fe17ec4258f2f119e297c6d88a40919f0ccc2ed883303fe17ec4258f2f206253bc6f788cea06340c451653cb945a27f487189aea223444451553a993ca4cd6517903f135d33f681f8a7683ff0ccc2fd81ff22324f2c67e80a50bb6341c99a89e69cff341c9a14c019cfe26e20ffc1ff0dba39ec3f283930b7907fe9e5833303fe29bc5318f51148907feac2833318024f2c67e88330bf602942ed8d0712fe24fc47d8a41145227fcaec89e7147e0df44c987e714861ab48c5922f0a8a23042a5865119da158425097550f9207fa600d3cb19fa20cc19985fb014a176c60094492232561422c93a913e1116688c831b271e0e4c175944b12fe24fc47d8a45148228a451f8def068629348c597750fce290c356917d245e19242a58545219644d40af845907861c74690544b8f723a146608a61126a29e2a24d3cb19fa20cc19985fb014a176ca218d4725d1511e517931b1481510e68389b0a6f324d44d85135aa024de257acaf52269300636e8e7b0fca0e4c60085bca883113440e4c01866617ec73d8393279633f441980a50bb65084a6587c71802104ca774c01980250fe4f68d47136d50865d992dd27cb110c2208034a5bb2ecc42292dd27b718b401a53cb8666176c9e593d5947a29446bd8a4ea79733f42ed9119299933f641983330bb633f45158a510c0a293c88c9309947a36be98d89b299fb180c41983330bf602942ed8cfd10821ddc422873f0592110c01a85210ed21d946d78f850f72351c98489b70c0a26d2984d7752b0a19c42b084a71482181451f4daf9b5e4464984533ba63626da984d6d7169a4ba64d489e52636279a5a6c7b905d6435c6a38f93169a26bc4db89b1137626f44b389270c161ae42a44cfd866617ec0528f2f19fa29dc4fc9119249b40fc4e15117a63628ea67ec3330bf620cc05285db0c1233f26d7c58f222e2fda67ecf2f13da29042d28cfd208a264c4db9719047d33f65208a2f0a9a33f41c988c3136d33f652085a50fd23a142dc924d2e3226da419c3330bf60e3c1f18ebf10a21c1c28e930916da1014214842f282236bc4198a770e92348c5208e851f4608fa419c3330bf6029456188511d7e14741f19309085e0e3c419860913f21ee49e58e85047d20ce5618cfd066617ec052885116da3afc28e83e326121014217903f13f241ac3fc883299fb0ccc2fd885116da3afc28e83e3261210142178429282236bc97489c30e9233f2974cac3066617ec4288b6d1d7e14741f19309080a10bc21494111b5e3e64ac28f2f2822029419995a325d24cec9d4c9e7126a27aa99dcebf05d61ee43d287f90ffa4f2c81b52e990a2194432c968f16663e547048a469b5f29bc6d78a8883874b5442881c29a670ec4699920582ba019a637c2eb18dd2c3630a8b0c9e173c2c05151f5ab0a3564aa8407b94ba01ec52850d586e64ff40f2907b23862f942bf80fea0f70dcc8e1807d0312087426245f38b721f8c4bc86d90afe470a0a6d659034902ee3d885ad0f0615842f980bb0166053248ec27b0769003621c84370019157e99d807d0abd07560ea891d2a4d3d0601a821525ca1d8c1654ec3842a3d3c3524ded93861d0c4de4db9ab5a00d26bacb590dfa23b427980349aa70a8c0f54cd18db64a92570c75f24d6336247cc0810ec2481203cc51324fe4f5201cc03900f22b84394806500c64ee49f288f895c301e402f838106222b8439ec2a30e79107654a9473100d01eeafa807480f31b7401c805f07021c1c1f8906500f2156c7618d4a80f34e5c36e8b6308da49bc1ee83b907021fac2c7884f1d2e01e403d823f083a19b466087c18c122972336c609149908fe540860914d901ee61f807b138629dc52e8c27149901ee9cb8f41047e292c53a8c2714b501e6797823f275100e602f8707024241949cb803907720f7403c86dd16c62dec427846d24de39741238f2f187e01ec418823f29f9091e36e919880f300e41ee83b900be0484832870700f2091c83d95b914b11846336890a848f091ca0b8a90848f1c1c02e939719a101e61ee83b9272e01e45288a5b0fe6202203cc079272e091c11f8a90848f4e5c2d58a4b047f3c244044079984608fc6118078847f1e7c7848a7f14b643543e0403987024f6c062803925d201da11dd25514d901e603c8d528073125c01c420fabea191203cd441282e296201cc38100721d84a1f831080734f6c062805f024241941c080790d461aac35686dd041e082c1238039284200d4b5885590872163c6f68d53187e2a5c8fa407980f24f6c02f812120ca1c1c39f875f0ec6))) (q (q (ReplayFast.packedGroup 6 0x1d7c35186a524fe4c0261ec1272916016412982b114b6273c51591b9187a285aa66ca55139e5334093948b00b2094c1588a2b2372285c9cb81510146077c34091b5171a0dcca4b54cd800a049c74b93d4a9970e2476254c79ebe0c42624c6d3037e2ed2129c059024e522c9cb8c4903ce019c0ef81e5295226cc12986d92995094e093948b00b24e5c62481e700ce52a44d981df03ca531c50b82532996067405185bca997273c51e8a551f6a028c52754c7824e4e5ca458c4903ca01640f380672952077c19985fb298a01dc4d98127272e522ca638555092e16f45f2927aa98f28f44e78a551f6a155452754c5a952031c09d8313076205ac1c296aca9530e2c4424c499892531450b4c49824e4e5ca4580591d621a648dd94a9145626ccb9b8389076231244e754c5824e522c188825386e60e14129548788fe121415d82e484a728ac1cf838904a54a8e1298a2a824f049c02c8e9d2bbe4a14862898d02ce53b409380591d3a577c862881d14a628f436295f50e0e28aca43812700b23a74aef90c5250a26340b3838906253a763938b33103605a403382a1258a0bf26d7c7032e82258496881ff1931049e02c8791024e3a74aef8daf14a24a8c6d78a5110a228ac02c81271d3a577c8628a3d14a61b14afa8707290e1b749dc8d4aa547029450b88511456212c52e8fff2c7a5b2a6d7c059024e36bc74ec6d92e4e49cc39380a525a219ec410949303fe3fa26d7c7c110a228ac4258a5d0f22577c052852b142d24365de8e9d2bbd0a0e36e8b7a824f212c52e87910f26001452a8daf14a10166093890d000a294452a82832bbe01649b1884b254629729b1c72d10362c1c28c800ea5471e443c98daf8f822f5a02cca3d0e5a1b7c33d867d093612b40ec80772bea155c35c8059149d0a0e093872d121a00145288793014a30d49519363139e0a0c52e86091e6d0a0e1c48a2b147a1e4c425881b194e3a143f485db050644342dc8daea6c74a8c50081270e5a30d451580a5142e24345c68a54a547049c3968c35014a24340028a5100c64a8c9b1884b000e206c8f28ab30dc94d8e5158a170f221fd452e52a3824e1cb40528c351456285c486800525461cb4032884b160e1bf4381928d0eca36249b192e4a547297420692a2a183005c24c928c824f4e5ca458729121a00145288a5500ca018c3c8879321821a0428784ad1d2e049c7f98a5c824f049c002870324b253141c58311062a029c03b855d0f7624a41ff54c5947a26cc5fb9127070a43ec51550c1a72e522c0ef8a3d0e52049c4e7890d14aa1e54a62873f00b61bf427b8077014602ac5278b29097e430450054c5a72e522c4868729147a077c52a8127139e1b043ca80a315a6293a6c7c609284d24366c7948b272e1ca436c81270cf619f428784ad03be01dc77597412a6a155c3b080351f92243495a4d8f8f221e4c39694c50db23bac33d867d213a1cfc3af850f10a229743818d8f1456258473b88d51401531639687912bbe029461a8a171456363c27c8b0714a2212c3e0975c9b1f1cb461a8a2b014a285c3c887930dfa1cfc3af8d8f14b9414e1bd9052a97f005c7e454af99de14dc37f4d779df21a9c7e4944f1aed52ae0028a77151221c45358e091499528e6098a770ad2214452694891c122a22a44c6d92e7e2cd2a3dc1df07e6079c41085db15de19140518f2e91c701fc4715479ae26289aa3bce97100d20de3048836a8e71bfc29b870295e31d845784f0d9e1a020413c83af059251c62aa855328bf1bfc38285130a013c36a2f8f0d0621517ea2f837328e209ec0515471875e0ed42288185190600d4315876522021f842c685330e09517e75883dd070a3c365bc83132e6e0ed2051c557014515d62b785750c0a3c32a2dc3751775463e21d918e880706f410f86d9033a19f41c58b6f0805514669d8a3aa89b5ccc544544ba63e51261b9913aa88f01fc040844ea63f29ac98f8b4b1e5d49567a88a6aa2eb001464b51078bba29da785cd0714851f0642587c08507176c36e86df0ad202941418671220d0a0e2b486dd271e3c2c51e8a15148a27fc3da82829e171b747858a551ea229ba785c56922ea4f520afc7cb02bd348e7858d23066627b44f789f924aa23344fb525583fe212ca10881b13ce47b44f84f0b8dbe2dec785838f07124ba2785c6df16f6348c785868725d13c2e69a916913f1348e1998d2324aa34d478589eca4ab07fc650833322222904926ca4b247f233452151119a0e42ae41286092155348e41283331a4618244f680a50712215474290aba4aa08fa691c8251a4602941c488551d0a39ec818cd071067292c5218179148907fe19985db0bf602940ff884b106627a44f689f91e171824691cd0713cd20ce19985db0bf620cc0ff90311a46212c8248f0b2113351ca215049a49a29da785c609136e1824a234d23a062233c19985fb03fe212c41985db072616e4762916b1a4608fc82486091e162902824c7b91c3e2932691c3331a4600f601e8a4c9a47348c5208a6d1e17169425396be9a471fe408c87c31a46422426e84050d063c2a818c8cf066617ec0ff884b14a229743fc860920620e4c2dc916b17b22952818c33314a217ec0ff884b14ba176c30494cc9cdf37bc50048cf866617ec0ff884b106602942ed8f2f119e4e54a658dd51cde48fc5154e6f9e5e) (ReplayFast.packedGroup 6 0x264c4259294a5f3001402c92f92643212c5448c9714994be6ac28373000a1e4444391e50d5a36248e180d125f235bc53887950f2235bca6b8a6ea5f31e446b78a40a52b3cbca0f520587f62dba7e3c84b1a292f5e36f8ca695532114164855d06e63ab43b887db8db253322aec9790145089e7c28cd68327206c7e3881c80b301641138a5d03261f3c3ed820714a2182452a87910f262f5a113c55d032601643e787db0d5a50c4a3f94b1044e2aa40f28f59154a3a32554c0590f9e064c37387da91bb207440f8b6f0cee52e2113c84d110e20743988677044d157602c95b928fe52c41f98a2b03261f3c3ed86ad0dce51b402c94b10f9e50c451e947f07e628ac1fd8b6f03261f6c10386ad0aba23744d9455d86de57e40f280c50d02124c2ae84a500ed2a9e06493248fb72a9c51580590f9e50c4a3f92050e4e295c383819314aa1f6c3a589ce8fb72a9c02c87cf286251fc90294b10e6243140c98aa903ca4be48da8aa5070e1f6a902c0590f9e50c433d8aa7240a0164a3f94b10f9e574a902caa714560164a5887cf286242e44e783650326295433e81df0cf61e5c3c89205225226cc94a8af914014a5602e83710146124c8e180ed0ab9481602c947f29621f3ca18811100ba064c52a90b9139e1afc33e81df0cf62a9c20292050146124c94a855ca40b101402c819314aa1afc3e7943128fe52c43ca8a012a72447c50b873f2ede0fa45ef83b11dd6481294ac05929624c8451587cf13663c7494a5375a23e273a9a4c0c5264b0dc418950c7a64a208263ec05d0bf92a9e02c87cf286252c4a3f819314aa2a9c1f9881d109a29743a488210f2604445778d9714a12a9e02c94b128fe1f3ca1887330e62586c4d9872703262aa478e822703ca31f44e7422794ae0fcc9ef831114020e04553419380b21f3ca18947f2962089c51590c700be1cc439989cf0da2273cb0d8192a18f0164a5887cf286251fc1138a2b218e56e434095f507e62074426947aa18f0164a58947f044e431c51541938f9e064a863c3f3218e20823edcf1d0fb5431e2498c1c844f016411389cf0da20d94746d5b90fb538d62478b1696d7031c18b422796d6297402e80590f9e50c4a3f94b10db61ef40f287271d1a082c71a8a17044e23bc95497369c6b0164a5887cf286251fc74681f10f7a1cc40f292f914020d3c3cb87911c693a360f286db1d1a2c5a5b5c45500b21f3ca18947f29621e444128857181a5c9450b87f514a1221e6068727250a2ccc0038169156507ce063807683273c7463e89b282231cccab1405996d629740c98a5902224d24443948b10961f9402c942125ba16e48638a1680b32dac52e88872916296442581112bbe4d2402e805903e64dd46c4947d0eee3fbc5e18630a8fb3fe493d8dd10992513a9bac8872916577c5b58a5d14b2212c52793490fca163c02e8a512eea264c4d99375140107ce52c8b6b14ba221ca45884b2bbe064c50b947d139e5dd44c981f2a8fb064c515888713d20eec5b58a5d14b2522c4259349044651f47ce951ea8fb28ac4f481112bbe1e44500953922c607c46bb4887a6922dac52e805d14a229644438a17014a3a5ca3e8bbd149e53466bd8a3ca8fb29644438a17014a4e5c3438b6b14ba4d240c9947d299b028c2aa9744a8fb26cc02e8a51149e4e543028cd72a3e28041dc8373176e43aeb9b8312910f4d245b58a5d0326044452c947d136628ac4438e7723ca547c42590ea910f28acb12953914b644a4443547da6922dac52e805d14a229645de88ab149e212c51e939f9d2e35ea9a4c1931456044452c80590d5a1b6436e8a3d0076322c4e7510380763982705c37328f930f63698c5896d7064c5158a5900b2295c3a18791226e32e450b8333097b182452841938326293c52c805914ae12f465a8a5c8327296402c8a57097a29740888193272e577c01d9349139e30e451e419394b2016452b84bd14ba044436c81932916296c1c28bbd0e16012451e95f50e8630e43c58b6b139d2ba63c88cb8832712f452e8a5900b2295c3c88c13032512f652c811100b2213c3e086d9097a4b745d98e0a897b044425e8a588f8301749cb93272bbd12f6427948883273b24528411194b2533402c8a3d0222295452b88511c8e296a088ca5914aa1f0402c94cd29a228f44e786bb14ae23fc4c187910fce1fa4372858f1a5e2ba488184bd097207c4af88f990be626cc4f4803f022203449d88c3c82230d74089811103264e7aa68c9cf00b2295c1bc97331401533652c8a2b14aa1f044e7805905b61aecbb795f50f194e9e4259301908a210cb6290858a7a18c261eca5d00b230f23e0c0590f82421452a4c3d800a294452b87911d911f0602c8c3d132600145288a570f224c0442587c119722972980cc3d000a016452b87932916296c74b81e50e164e9c7ac50118c12344261ecc3d2916295402c90112ede2fdc2ef8edf90a23a6a2efca2b147a295435c89b3000a2944afa819b2602297442589b31456066c47f898312864c6c32685db0bc6177c30586071036432c76f53018c121932808cc3d2916280452a86df07260dac52780590f223a148ca884b14565dbc8084c3d8dbe0e245e386df00922ef4129ca4f147a049e0028a511c12295202cc12729164e5c3438059024e522c12991b905624e5ca6686d9187a525c8f2885500ba)) (q (ReplayFast.packedGroup 6 0x1ed400387912bbe4e5c0528a1d044e2a0451887f50aa629b23e0c005047e3c647854227800e01643da93972bbe089c518884b1a2a26e402e8a6d248201622cbd1012236386401a4227800e24a43e0400780b21ee4003948b044e165c425890d1d3627147088bd5153a2784671cc09166e0de421a862d0c56160c19e905b10852f5696e8bb324cd2a7602c87b913e65ccc4f8490d800e01643dc89e50b2e01744f685dd121a26a454e90fb2bb12436003948b0b2e212c11380590f7216e41d39775166a2794aec89c51c2244b461e4597921a089c02c87b9000e165c4d485b913f21e443c98bd5105e06741c88e7108262792486c22700b21ee40038597135216e467989f9291641a483586d912192f5602c87b90f221e4c002906b1b2a27b22cbca9d00b21ee400389f9044e165c304855313d92a762d480588b2f01643dc800713f2522c3c8859713da145460990008b2f01642ee80590f72001c4fc948b0f22165c4288e9b1c223ec22cbc00700b21ee46714227800e522c02c87b9153a26a411389c51d3a165c708885110963e144f685dd1ba9165e02c87b9000e3f3402e89ed0bba3a745ea89eb153a26a42cb92f513c24e946714fcd80b21ee400389f313d632d44fc4f8593f2145460989e313ca3af616d840d1f113a764f58f850c1e01744fc4bd580b21ee400389eb153a26a42cb8e9c844f01643dc800713d62a744d48bd513262784a4586df213a27cc2cb8cb513f201741134bd580b21ee400389eb153a26a4a4587910f26212c4fc91650c1e27848cb9592953b001ca4580590f722a744e28fcd109627e45ea8ebc9f9b1b7c1c98e7b213a4f8a75ec0590f7227ac00289ed0c3227c43c996b497ab01643dc800713f22a744e283930dbe27aca458793232a27948cb8bfb13c12a7602c87b9000e27ac3c8879304462a744f08ebd13f2183cb5a89f10db235dc10b8dd11ff2123c5ea86a29d7b01643dc8007153a2784a45958500ba212c7c28f9d1d3b1b64af24e11a6c63a7254ec22300b21ee4003831b2bb22a744fc805d1c2227c436c8d8928f938463dc89eb0f2a430a54ec00700b21ee44f595d9153a27c40028fcd13d92a7602c87b9000e27aca4586d90c1e2a744f28e0b8722465254ec793172904468358b08800f001c0888a9d080723746a5400780b2001c3d88a4b080629a49cf8a74953b01643d88007080629a452580590f62001453a9355150d26661c481e50f7a096c14f912488075334088c00700b21ec452586d90dbe2a1c4ee81110806266454e83851ba617cca4b973312522a3254ec0590f62001c36f89dd0db22a1c3568a9d1471381e7b080a2953b01643d889c106c600fc5da8cd3037e07c40fd8e0b292d266600280590f622aca201c059000e1ec45258111138216b436f89dd0db22a1c3ca879114d2430c25f949706e625e4b7e411180b21ec400386d9150e292c0888a690b2612fc02c87b1000a29d47038a8682231b7c02586d9000a001c02c87b1149604444cc8a9d292e100c8548ab39d2e491c68344038b720e2c36f89dd0db22a1c51c8b8d144a0f9cae880a303be09ec3dd8403058e1bfa54ecd1507162a724cccd150716266454ec473083d04461c586df000e1b6408889992b323af4047499980b21ec454689dd150e5ccca4b41118716044433c899920c919e69978680822319e41884007814a044499086d90dbe001c002804b071634542dc88511096107c54e9325193241cc7088ab2a0e7032483953258e4e43147f593250a1e420c997c1df01454c963c887930dfa1cfc56c5321a99a0442892c1e5224918d631a8a32a52f1824ad54db393a61d0c61e4a9d95ce2a74a1e4aa9910e02945548ade91bb005cba240079b66077c4bc87df11ba0fec5b780070d0149564e692418bba4c6a821d297140936ce051811097a3284c4d690fb14292a764128cdd0f221e4ca79430fa48228a2088d25506e604444bc830f0db21b7c488d07b238602ac07f430fa4aa04442de8be4822349549908373061e4ff448880c9018a2dbc03b81110cf612b4033491186e64ff48f295f90626012c40a875316e604a40bf90428ea703b44888076861f49545e8882526420dcc05287910f261b6436f80051e5e0c3c997907b1b663a043ee88870ea50c3e0528bd124aa0dcc99086d9000a2a741fd8b6f218a0c3c0628681095a362403b4a9d904a3cbc3c8879306224d2454e81e703be01dc8608752a6430dcc1f98851167e5cbc59b8e9b06221b640ef966d0b794c7e1f9885123ce2a7440e525597a22094052879324aa4c7c66e8b8aa63f2f4405288511826221c4128f2f0f2239aa92aca03014a28645e8841b0f2651a40528a1908361b6492a8a650e4e49ccaca867b25f35d047a18ceea4ab1e448bc4bd1814a49545358a191096221c5eb89d125f2280c98f88ab16c61f9c4da8a2d0682066c2038bd0a63f212c5eb8a650db2134ea4284d2a5f34954535884b17ae27444438a6523ca1ab436c8931290a28fc62c8a2ca4ab016497c931f0db247944258a4d24aa475453b531fa5f21b6402c932110a2212c98f838b27fa293492a8d4b14ed4c8697c86d91156196cac297251b1249ec25a87910ae94be6052805925f24c844439325274e2f5c85f8ead28db433c56f941f831a18c2992d4a32e2a5dd498f5321800a4c8297cc00525f2) (q (ReplayFast.packedGroup 6 0x40fc4f950c7937629bc81f89f0a187212ca105077a5d217744f65073aece285a817d34f014530c66188a1a8f7f1efcae2500194761fdc4fe87c719722b643048515145d2aa62dc89af145601745178aa9207e2792554c5b910962aa2275c4eb25993f5651d87c514590b06160877d055e10927e6c4d50ebe371c0c686311d5a34c429c8ca29f631f243d24faf8b6626b27c2ca790f922982706c7b71c193d669d587a49c83390401a4f57903a392c0c94f2d800e177470f4f11945a280c4e88a63171a286277fd50314b938ae25385a51c5538664f089c7140226ac00489fe9bd3363c5024dd5800e530a6c7ca6d13a627b44db8c5314a131864f48a2b18c2273a699c60919a9349e9d689ea9a0b001c04d4ccf93ca272c50982ed20ed31863198a169863278c50b903f1359303e517840d1435300e74489b698034eacb634bd5a09229725c0c843031a21025b5cc0114a503d651382ed13f100de07a8036965b272c4e289c91faa269a574d6c114b925969798a21100229c2496ca0b146a37bc538490da5be16f23e0cb2d10351ee616d89e70da648f23d5c84f180519d64f38d0913d1166e8cf8bb30b364b722e3c8450b3710e401a42cf86722e040be814c838314748d58d3281db0d047b98f75138a0d844d382cf00ba00943d681c1013627247fa89d10b3637144eb8ecf260e0cdc07682171a4d0b3e01289c50f5a07047fa89d313a200944e287ad03820b3a205c84d1ae63b3c1dfd08510850b3e2cd80251f5e35ba126d30d066d070621a842913be02e44e44093849a26ca02cca1d142a2ea44e4400780b21ee43d5800727ea27d448682cf07e64f7400393f5121a50c404987310d02001ca1893f501261cc40e080590f561ee44fa82cf07e6243433a90c68127001c9fa80590f561ee44fa82cf07e62434a18948d06220e0cb9b826d0816024a136c727210609b48634093859e01643d587b9000e27d4486948d27ea0fcc18883832e6e50c454580930e0e2dbca5c83be8127001c9fa80590f561ee44fa82cf07e644fc0e082cf00b21eac3dc800713ea4fd4a188a930e8624b453993e1012631820e0c00727ea01643d587b913ea0b3c48681c12861102e2e38c0c877f001c02c87ab15161ee44fa93f5059e333454987430f2a24b45398eff12ca59320e0d27315160fcc46e867d0e622dbc5b580770cfe123c9ef81c113b628341119393077b40bc35141c187e60702167c00700b21eaca1893f50f7227d4574890d059e0fec5b783e907f243141de8a37077226fc7f889db06de449a1dec371295a0314340867d095a01dc96c87c1037a0cdc1608280859f01643d587b9000e27d4574943127ea2f547968a37121a256c48b8f59062e0c444ed834106e20b6c4df8f1d2e6e066c6078a2322521194167840b077a0efc1e1864e981f30345db885695d3001ca1893f500b21eac3dc89f517aa24345748b6f181e431c3404c0f80b21eac0038a0d146e1ee44fa93f507d2288c1dc9431121a2f547968ae916de1a0424d8a49263626fc607910b13b5303e02c80070f561694a1893f50f7227d45ea8f2d121a30c45a74ae980b21eac3dc800713ea24349fa83fb15d20e1c4df800700b21eac6078a48870f0e1cad24c0f80b21eac003943127ea1ee44fa8bd51e5a4c6c51b4ae9981e001c02c87ab146e276c16d87b913ea24340318ae91419303e00393f500b21eac3dc89f5121a0fec064831697ab017442b972495d326fc1cd91bb1446101c7c4490d80b21eac003890d00ba29cc5748a671e5a35ec5244ae9800e50c402c87ab0f724cbc4fa49398ffe028ca84490d921a001ca1880590f561ee44fa93f5152624e43a18a8b0fa629cc79686092bad24e600380590f562a4c48687b913ea4fd4a18879112722a2c3e98d8f14e524e600380590f562a4c00380590f5624344968a731e222ba2496c7910b82363a486c007286201643d587b913ea077c0f393f50f2a1e4c60683e9121a1c9c39890bb15161db4189893910ae2a4c237874312592a7635d911e9273001c02c87ab27ea1ee44fa9431181a213451b81e703be24343938c0f07d242ec5b7813b00ee2a2c33b870703ca276c24b86a30e962a12486c0590f561ee400389f527ea0fa4a188c0d03ca077c0f3879517be2bbc4868857153a057403385190a2219ec3568bd5181e02b449c8f571091303e1f4883910764a446674bd593b6585438186fd25721cfc3af8765150a496401a911f03064aea54ec00727ea01643d587b913ea50c4606890d10ae28dc0f38bdf15de29cc1f481e513b6077c48b899b0f2e1e445be8bb72c1a319c202883b0886283495a80350dfa0d2c29080a30a2249fc5338a9919b2181489a8a84921b01643d5800728624fd43dc89f5181a079c5ef8aef14e61e443c9884d152618244868ba316f9243600380590f564fd43dc89f517be2bbc53986090f221e4c0ae80670a2220b465c873f0dfa2a2a3e0c1df25b209b40478d888b2737a440f422787f65102003c0590f6a001c5218059000e089c88685930f6a1f04540805d0ce23c6468247c1800e4e5c02c87b52bbe02943e094fb0f26089c5c5910c8f83001c11395df272e21445d280590f6a4e5caef83f3221a16f494e8cb5131a29ea113c0072bbe4e5c02c87b5044e24341c283f310a21f040cb8a6d181e488440f490d80b2) (ReplayFast.packedGroup 6 0x5c666f817114b9337e74b8c3f17ee36cc66f8d3b01c136ce74b8d23897a083a641c5dd0c1239fa605c609184d2aa66d780fd227e154c5ea8bf715524cd45154aa995524184601cc3d139d2aa655480bd134e37b461e4aa9800e159492c85dd1b65246661e89d291333b1c69d409397ee001c6a38561012626e22cdc2750856157e1db92af075d02860508a388663302c4e1425584aa26bc8bb89a884ab09541ae8359139509564f28363138907560038a5d14aa1f0ca6140fd8146154c2cd81d504aa157c268916501fa4fb421f85970c563d5c42087070e7e14ec173849115ce0cc45548803a2a222646fc462d9cbe4c72198c58d06621fa2173cddb211d03f62cd81d50aa613448b280a304aa157c17394010c564404420873f01fa24643d193ab0cb2124491e8a0a81fb0754268859b0aa6028c12a855f05ce5004880862b10821cfc316840501fa348c24881ff224a225c40f87fd0772300a07ec55309a2028c2ab859b03aa09542af82e72802440422180fd0c56210429d858d0b1e0e543f386e5259e2aa42ed8c830ffa200a641c9bd21f6291a48cc1d509a2166c2a991650146155c12a855f05ce5004880862b10821cfc316844301fa14ec2c6891909222aa45738b092085246648c89e713de4c5c4f94919a4b2499c5208735a62e29b2316c55314a228044f48a5705d61ff4910446980761e12173c59b03aa154c26891650146155412a855f080a51747ab82e70e0e11a43168a2b136627a472f8a168c5b4594316865114623c644dc931b148518b68b2862d275111a62a9859b03aa09542af8daf08d2433c2bd88408c5b18b439a8e5f20ed1cd64d88deb137118b69478a1c89a3166c2a984d08abf212c268ce9725d23a5c17484d11a761fcc4db8d4714a1134628289c086171ff453a42e981c228aa173c6ad0d7251bc357934d148509560ea85530aae0954173807f0c5603f442288492672212c29d8e970b1a163c3ee96d722ca1f2c74b800724b2196417489c113ee296c8cf935a85d3001ca318f3b1a010b9e12a81d50b36001c2a985570aaa028c268830b108a21244258e9705ce163407e8c832d8a568486b912e85cf212c024858f0fc21f7417487710c5a157cb3481bb04b62464173870300ca1402316ce97043e18b451591bb135d18b674b87350c5a3a7c0df81bd04f6443274fcef3257118b64d490fb13cd0ba64258e970ece1cd42c791651d2e518c1748308861709542cd80a30af618b401a830b10861f943f48f4f04960e52185c59b03aa154c8b2862d000e212c41c8e970616337ca318f3b05d2295c5288ce38e163a7a66fc9c113ee14166a38a5a85d34cdc6a382cb9c8e26f214dc2cb037a0a6c174430b81464b94a3842558aae155412a862d0c563c7caa5425583aa166c2a988451092212c74b825506161cd4282893d8eca1d9c01a4255908a166c0ea855310963a5c42482550eca141439aca391382296c52585a921f514168b294631e7634ec56642558aaa134482d80fb246616320eac0a319be4b74856850524ee00d40ea82170615075666f92dd215a14140ea884b0b36154c2ab8555072a095436c819d162e15f477145058aae15542c2862d1072550212acde918521fcc74b800703da074a0eaccdf25ba154c42585fb1d2e42b404a859b0092155405186dd269e2c3c10581d50962161405a927703da1cfc58a82e70a0a1cd412a851f127a019c3118137076d188e0038f450c45337e0518ce310764aec66f92cd841602d295dd3ed099a328a66fcce31076337c2a9884b1d2e20f42cd855701460e540ce8c29221a500422184cd01fa1632886c00721af3c24ab94cdf8fba337a671c0a317664fb42cd96832842154c4b483950fce1b646f4896519c63d668478ddb1ead338e0038c2927fe3a7a4b4c0a30dba25a4587459b909e166c671884f0aa6028c7ac857b0c5a18ac3f28dd3006a1ab41c796ab086e210c39f8f4f037e4ae486b8a57221a26f295cc9b714a227b4502960b13a5435e00387fd21ae27c44f389e11c7e391c70e914113ed435e3fe90d714020bac91050d78bba431cb6b865916113d6667185531eb2435c5004f59909e338c4228439086e00d48808841228e1cfc2a9916512ca387442780070f9648f474d8f588ceb19d44f75267a07e26e468489b0a4b3449452b523d95ce4884584865922492c263e5911f1612269c81f89d299c7213c6715107a20e2972910c00714ae295471f8a00a377351c4f25049a09226ca89fd343147941264db89c31fd317742854daf89221c9c5a686d9000a36bc708884b10a2028c2aa85571992524c841896128e61bfc280877500c6144403e82c902925684b704cc98aaa028c393800f237a054460e8e4b19312fae3938cc9001e2fac37e4daf969a221c3ef855c969b12442efc7270cf649ccb939493014a3fa2248c6df227e177c343872724e619ec25684911b5d177e81780051dbe1b7c5bd868722ca177c36f8b7b17ee3b7c81780050d0e44948b2800720ee467c4db87410bba41244c994432dae181c5a6519fa07e02f452085670e82153435c849b224619ea8b2d0c714a9435e50289ab207e27823ecc7d921ae27928a9c6df16f6454a2efd76f17ee177a824c0050bba40fc82486092885348e4f685dd1a4541264259048a27f1b7c2ab934d00ed44964de8a71221b))))) (q (q (q (ReplayFast.packedGroup 6 0x32c0028553008e207c18983170fbe06ae0db94be808f032c14d855323be001400b805d0a2a4b8403382a52b22154c02381ab289213c472e8cdd1656512c2e9851f102a3cc46758341061a06f40f8832a8ba7025479e807f196d13c602e807d1e4a32da152c00500ba14542a9944919ba512c2de87eb06820c347618b2b037a07c472e84591716280c5cd8a188537001402e8515054a2084aee87370a06018c27a8e4b019601dc14d844b87122ae214dc05d000a1cdc28184f109ea01dc15288210a2a577472585530bae174c031845928923974225860d006a3fb410a892505351cde152882107720174aee80050a2a1b7436c8737168a5c749bb82552e521e7463087092e912d16152881b0fbe0014410805d2bba145422c8b448e6f0a9440d87df000a1b6436e86ad10420174aee851508b21cdc5a2cfff07f613d427880cb00ee0c542a981b72276133c3558e5d124b1cfc56c944a854b001402e87070a26140c35686dd0db21ce4152881f0fbe3eec428873780ba1454003971d1bc2318493293c88a071cdc8d185029233132c35147378a6e1dccb71807d18e51aa651a87f71475116622c805d066650ba22cc965168a0c2c425899108b207bc301873714e228bc35486dd17d61f944db858f033619342a68a408e6f259418587fd168a264451a8737109611640f7860312491cde4b28b450616212c22c891913221ff451a88430e7e1cdc5f5c3931cf524664b28b450616116486189190ffa299444a922f14ad24664b28b450616212c22c81ef087e180c8618a7114be28143548e7b0dba0e4c3f290df0b1e35c20f7c845176207bc22180348d53274c05289ed0d52453c53646a9a186212c05286d91b1251f47fc918d087e1aa43e0430b9e760c2c5464459968a25943cc80a5109626440548beb1506282c51a8459119e24626d9d35514c911665f58b451506259442580a91416264451a80a513e629ec66489d917d62d144b2884b0152295c4c88a71014a116453291192249332616d81fb0d760d0c9994beb92ca2d143fe884b015228145378beb119e29b4bbc8a409323212c4c88ebf085e14740e144598ffa282c4b280a513e62d1442585dd0b22181422c84de919f124446792ce815310fc3bb88430a7a5b143b892a7058636b41db83ed015205225f5c7fd2e66274a5a2cfc1151e1ff453b49198d0a2b9c0028fc10f3e24644ec89f3151e07ec4258b45223d2466342800512312d1639f915d10852be64f282eb1cfd24663fe8741120324645204737948e30f44ec403d82e20e9c60585b90aa6155c2aa80a3109600f44808737145629744f48b4514a91cde05185550aae154c0b885b918160e9c425803d1b661cdc88385dd14de281457c8dda8e6f154c0b883a71096028c2aa85570b72302c01e94111b660bfc5738beb0f3e2be43fc92930ffa277c5449467151e09ec9b6873695f31e84a0889ed14ee29bc4e98a052146484457c4beb8aa605c41d3884b014615542ab85b9181600f46d98beb14ee29bc6ed8a0497d7212c60580a30aaa155c2a981710b720e9c01e94110cc6001c9498d070c0618244ef8a8928ce51346aa903719922fac13d94730a02163439b806301e246140a495a09b6728bc7f48a3a97c70b1410f403d90aa00f436c819d162e0d04b348dab0d4e1cfc25a8db313be297452686d30b4a15345f14db38db22c5cb348dab0e7e177c6d99001146936ce36c8b172cd236ac39f8e6f0db22c5cb348dab0e7e36cc7f489189b67001c4e689ff05b61f1c209845d01360ee46d98a149cdf28ac601cc03147900f601e82ff145639bc52842ff807a3a9401e8c191d3e177478c8a4113da274c85185a5094e484416d82ff08b93a7e60c8e9f13fe40346834e9f9d3e37bc5364e9f91a23dfc74f8def13d93dfe6f789d29d3f3a7c520866d17f93a7e16d87350b4a129c17f403d807a27e22cdc1710aa60e9c1c890a91d2e0dac61f859b1d3e1b647bf8f0b14b93dfe7bf8a5114b6410e4668a529eff3dfc11d4d518f361f1c4ff8d51141d3dfe9268e9722213a7e74b8a6f14aa2a2430481188b37154c0b883a7215230fc74b855501461a142cd8b6b06523a7c785d70515293a7e3428e97000e20cc85585a519823c2a2cdc1712152302c342941107220dac2a983a71d2e16e42ab80a300961b9409680f11dc6166c10f80351d3e52747bf8609248e29047238a709eff1a14a0894649d3f09ec74f4ee3800e026c342946703aa28542858a1a9d3f06f433b9472981705c4051837f181612940254e7f9c7e28d26edc7cb2b2d23563e5868513ca27e483588d49b671b6458b9669037243b46d54d2388260b6c1a29180981716e42ab837f1efd1cd6209845c82e303f42a98c0b17aa154c5fb81710e6a36cc8308d230bb63a5c4288f8a9b6712f4afa8a3d17ee083c2ed8e9710a2207c40d8b570e0e1cc48fb8a528e6b154c07e8c0b02e236cc4db8a411a8e176c74b88511f16207c40d8a7116ae1d0c39887349b67154c07e8c0b0c1217748444c83a07e26c262dc1bf162d2c3e0518b0f0afa45aa605c9a913da27a44f38c0b13f12dae36f934c82e3154c0b88aa993ca26a44f689e92482279a0b8c0fd000e154c5fb913f1b6605c45b58aa9145626ccafa84bd18b52aa664184a718ba26da0b8c55301fa05c42488aa89b67270c66fd107222d) (ReplayFast.packedGroup 6 0x1c9c003822f02121c1cb1c4aa380ba1c9c1178729168a1f3ca068aa31e3a37144dd89f106c24f0a551c707154629545438c4315112a8e35b8aa317b61adc3e7940d10a604243838c131b4e1014608838d18860752609d559101130463838161059a444a5edc6b728352ebe2da8dc497532a4c542822d14cd2e4e7d78a14968b1c9c1178707000a4eca596d36b150e5c345348a4b25023c5a582ca27045a2862408ca5d1aba29aa084c1091e42289231bca1714ba3bfc52a8109173d09ae00396c2845f0ccc135805d0e4e2c14a06822f20ca1c1c408813d0772247402e8b2d031a50dc2a98636965b0ee41d848119d764d9c40848dbab42236c589426b960a1c9c83287291522296c13589f696573144507426b827a3c3c48e92d514720d6c6af422f960a419409e805d0e521c9c1178f0f2b42247420292d502d217642a984fd2c122cac5078a3914b629a41358a9096572a640038dfb2852488c9ce8b9303b92c16832813d0e5246e4577c91d1e1d2ba61c1865c95c7147423f847d02c60a7c0334ae197e22b82569d36f18d5017e1f9805f10392ae6666851d10392616064972e92830aec99149258db6017c85c412d81e60dfc0259599083e04b2474c73f116522de2f08dfe8fb30e446e9477387f60c4a339c1cd0f6e25c231dc75f09aa371c7e68b81088236e431885351625188e36c8f9d0c1918863af96ab19b21c1435181bb22b51836bba86d9115614c6a3e8fe11aed145642587e48a072d3402344f5802e132c93d445386fe03cc5d780a288970d8c80142bd831a2672152c0cb0dc90a665238ad314c90a061c7885484b31f644d589e106b227f20f0c9e5082627e20eed29f1405050602e88548197032c0028283000a116402e80470a2a0774a1a95b527fe05020eec6dd042215647e44141a3e20a92065c55b03ba1554023805d000a032c28a8459286a16f4ada84f102824ffc8f893f883bb01dc023805d000a1b7484c820b0d4a1dcc15e873f01961454a1a80492b6a09646bc838f20e6188cb8e85312b3d032e00286dd2362032c31085bc8197156c06582810bb24cfc30640cb800a1b7402e850303ba018c06581e08503156cb9b860c83c3112c03b41dd80ba13d42814141a7fe001c0a08a9526ce201a0a0ce5d27fe39ac003880926d502d652e8a6b12822a52023c04715de077414083f9016a07849c240b583ba017405a8141116d07760238aef000a1b6439981dd1a950a060a080470bb60a0414c805d17fe29744e189f911a6163ca5e42998502088c05a814100ba1454b8e8453053228844bb8a17135a23cc4f187430b524c5c474429988a602d40a0805d0a2a5c7414c84952ea614c668493c8892b26f472f89f288a702d48238896853353e42068743112d0a0605a814100ba1454298971c816b050402385f715de001402e8515000e304caee885116ae0a7c5b6824706f20e1405a4247890a11f40bf8ae28283011c2fb8aef000a017428a8141048e577442883a716ae0a64151829f090a11f40d0805d0ab2156c03b863b037a085c2294247808e2bbc12383f90501100e51f8a612b6e2992140c5590ab612540ed8076848f001402e851508b2091c2a982810db24752140c32b2a0e0cac1408743112e100c50e8f1b0a55100e3a193172e0d0a067d687c52b6e28fa123c141008e001402e851508b2091c14186dd0ce60cac02e8984848f33741238e5d0b72067420187c70502282a201c403151d0506083805d0a2a0d041c8839306fe0e2c66e8247028228ec51389df1a5227e20a0c7c713f605047384247800e026c55c9466808f011c123855306fe001402e85150ab2156c03b821706760cdc077863b1b46511c6898851182248b231dc4cf22725502123c553048d100e20182a5854a285a312ca3b13be322c5264403a06a189460c863b0e8634244924281940e56dc4ff4247800a091c02e8e5d0a2a001c2018c132bba214460c870717b60a02201c05d0a2a11644c28402957345e451049859cba33744c2440380ba001c54789df149a1b4c2018a8111a62c12201c05d0a2a3974a3380050db2100a4c2d1792a0d22de195863b130a2fdc60c88b714621c44492cc5913a922de6e087372b6e276239bc4a7175118ee5148a43148e47044e6432b86562972298d3770f3a2ba463093c917ee37042538ba9165913c61be916a865740d454742a594ba28048308dd8808f156c02340b59c3a2ba405a829b813628847d38a16816b1f1c70c8a06808f001402e8515000e011c60995dd10a22db43838bdb0aa602d43568d271bc21f14140cd05116d02d6002805d0a2a011c609855900ee214440f855307ea2db45ed863b000e2cfc7618e5d050206f40f8809b1c99011e002805d0a2a011c36c80b516de4af4410867d0a62392a05ac005008e1b6414d805d0a2a001c05a82a5002e13c47f78ef90bb207c410b96690aa605640ad8e5d19ba0c5c04d8255065627ea278c553000a3e7c02342a58db2352a05ac0050db2352c36c80172699011e002829b00ba145402380b5089a20840ad85d91e3e154c2ac8f2500ee57147248e571cba4b349bb40b580ba145402380050536154c05a91df09e215649bb80771cba395c9f8844e816b001436e805d0a2a154c2788d4b2132082c3b980b4808f0a9406580470c1b112c78042a580c611347ff40479e02)) (q (ReplayFast.packedGroup 6 0x2774b8693eb0d7649141bc842924c64b540ab824d08f507863838727033e03f434941bd9362156c6834111837a03f4a088727033e30fca7580fd15ce504406381e10f2a1ecc4fc811113e1078607e8727033e30fc3839476837b06f407e94110e4e067c0638729080a119c0f092d51d160412233c405037a03f4063819f0e564194394872708ce4b5440695db02ae0ec2406c2e5056e0eba233d41103c3001c74b8ee32de906f6393819f01fa30fc063870715ce07840b081bd18da1c9c07e8707033e031c57381e1037a05843d988b721450786a088c3f12da119c0f08467101a271c88a8a08901b3b0446a89f088cf504444f41e1a0ae20ba0ded0e7152905860f089e081fb031c0cf87270e0e3a5c0b080fd037a119c3f2884f10192cae0bf816a88cf06f407e81610e4e067c063872b0e0e1ab4608884f2d56374c62c892905ca0e443018c512b0a119c421873f16562a8c5964c119d2e20320dec727033e031c3838c11037a24a43568e9723de304e0038c131d4228ba0dec0c7033e1cac39487270e0e06f2639cd672471304606380fd0fca213c393819f1d2e001c3838ae7182231864f68a751ace28ba608cc111d4228e2608cea123b104166e884931ff103f606381050b7203f225bc011096e149a082c161018e067c39590650e521c9c3838105037b06f442796ab05ca30424cbc997150d041674b8105101b203494441058b7a213cb5581a30722316417294870906059421c890d006a04140098d3098b3213cb558841108a1d9421c852698a35aac81180351b1234c2608c84f21f21eac96a9023210905860638c0b1822031c0cf872b0e521c9c38385bd06fe06f442796ab086a0b940b04c118e4e067c0638707175230440dec1bd150e296c4cbca7514d24d5452541bd800e06f44cb8e971827304c6b389ec9827001c7504997945e265c5154c11818e302a5f1c43f1ec12ea64278b36968b3194b81480d9e125564406410181560402596ca5f13d61ecc7504b2b950e283c4ee8a69240e292a551d38f2abe55542b98ce101b626c24cbc605251524e678a89af13960d444fe42298b7a534a0decea114bd06a60ef87bb1ec2501410f40c7837a031c39491b9132e1eac49c8229033e1c9c0d48e8b1092028c30193951d2e1544aaf939519c226d487d8a2c8aa328fc4d88cd713fd06a60d48729018e06f42a891b9132e08a4343819f20ca1c9c5f18443088220f43dd80350bf6531403b8497093214fa0d4c0c7037a1c9c39491b9132e1eac49c82290d0e067c832884310822f8c22184410c061eec0d48035014614d400385fb0e0a0eb40b580af23e9265e3b387650dee149c22183ae837b24e41148687018e2a8cae887df070a1ca40cf8ead198a1c9c38381bd132e210c4208705031a4b92551c9390452067c393870711ba265a0dec19f0e4e1c1c3b386f7043e06f44cbc0a3000e3a5c29d914a837b077c0de494194b6515450b493984521a1c0cf872b0e521c9c38386992c36001c74b92890a773c244034229818e1a1c395872906e657448da93fd20f6470c05590d500ee1a6424c8229088a265c49c422984fa149c3b28704818f4194394853b23721a6411483731922574418980c721a91db630c8a03082628b220ec6bb1bf908a629d8729237208a420e80a30d32067c393916d187e1c1c37cc00728ed107613d81df1d16501422842298a761ca434c91b90e4e067c3958707070a0c4c3b683b1080a3a5c4bc8c3f014608a420e4693800e30fca3b455b8c1226da29dc0070e4e067c61f872b20ca1ca438386870a7657448da855b0562586c1898e97018e43544039411152a2a1ca7e970d105d18de54a8a69150e229453a455b8d0e347429dc007187e0e141b98feb2512201c212855b0bca274c35d853a8ab7504431b453b93a644545174425a5f62952154c485128211fa114cc3f28d1067e0cf8005033e02d436c8229070a4ff46a5428182ce04a2114c19f0db2154c02e872710aa188c65f419f816a08bc02e90650e52067c2a982290ab6156403b81df042e4f7ca5c91b5037a0dc437c86f723be43f4a23833e8453154c393805d165a081c05a8553153208a478784e727f908a602e8ba8833f067c02e822f0aa62a6411494ff152508a63d3805d0e4e08bc08487070452201c02e872726cd08a63d38d7f0e0e310c51e419f80ba1c9c1178a95144a283c66a855326d502d602e8727045e04243838229016a2a44511869313e902d6003805d0e4e08bc05a819f0aa657220cfc7070e4e0174117800702123e44383805d045e51e46e5853a816b1c9c02e8aa3016a53548b58281166902d6114800700ba1c9c11781090e0e36dc1548aa30e4e08bc39590650e0e1b6405a819f133a149c7f6904f084a3d0427f8dd0833f13f43b0926b1df102d6025805d033e154c59594671cba0dfc077921b01692cae00395c902122cacac588069657001c3e2860f0136530ca528d0714290aa61148aa300ba1c9c11781090e561c1c5958b45152a2a442a9934f26d629a415487c51826149c60894fd1061304e27e88f896570174595422980ba1c9c3838229165727e44fb853b988627a2114c05d0e4e1f3c0038aa3045e04243958729168a2a5452d93e90b4e47345958abf17723c8c29d82291822315c4e04c1184220dec5858a69171610148294b4580ba) (q (ReplayFast.packedGroup 6 0x2c26a668ac9135a285c4f18b09240130de67b8ac980b22b244f18bbd11560e2c50c87eb142a163c2a68c371982212c7204cc1942e215402e8f51143530de2a687eb0b1e01644278e4095932b245128e0b186e2b2451285b90fca212c5138a131bde154c50d4c37942e001c02c8c37142a38646608a1c9c33284c5648a25063623ccb93860d008e212c50d8def144d2b2650b805915920e4450a919b06d616942a68e189c9349a46d54ac99426016456443018a9a0c0270cce19144d33de50989ad00b233da720c301144d38661808a1896530dcc10b83371652062407f405980b2285a5a6cb4d1aed379e3698dfc992706dc0f4405991e617742f594a51436011c6188058890f1854243400b8d8a1534865800b0f1e1d4443f8f8c98631b64b934bcfa46220824e4c363007e324c7f2920c92cb1aec71387a3223d23ce0028a1b142e17744e48965142628540028a1b142e287c9aa8a19172623cc096c5b90259288666389e29393259450989fb1442285450b85a5000a286c2ee8a1f000e2f3c35c854d18621584479849b1392379c16d80fd0f1a1a0439f96209443285450b85a5000a286c2ee8a1f000e2f3c2a68a2126aa2864707c5b917a31594057838b160b3b747404a2192ca285c0028a1b0bba2f424b2ca1f1442259458285bd175227ec50f8a151442286425f8e5313592c260df8c6e9443285450f86b9142e001450d8bcf12ca3fa4513884f1252288432c8e470e8228947078e9b217e0de458489fa9c1f287c50b8e47144a001450d8fe9144e213c5e7896522d242fc6184b93935a2e4c87d44c78322131a6f3ca1f13921aeca538a2099ef4c6c50a4bcf800a286c50b8a1d142a2f3c2ee8d8d142d2f3e2d28a1492cb287c50b80051436259451390a914324d5450a496594361f0c4b24019ae820062582ca2714322c1451288a50276286a4b2c609126f1d24a1348f3800a286c49b88f31096446450a8a191ea2285a49bc005143628942f08a1f126e287450a8e2b142d24de36f8b7b142a382450c48f3944e001450d8a1f1eda18240abc7c302ad1c6e38d8964839f2894084805d1e11016650d8a25142a287436288f312ee01644f18cf71446379c67c81cf0bd22f3c2ed89369bcf176c50e88f312ee17b449b8f8c99ef379c50a40598bb6286c7748a2500b21c1c2ac84b10ba501667748a251436176c50a8a1d0d8a33e40df855909624a1c50a8a1d094e16942e98add102a0c5c0648b11135a288c9c28058926f001450a8a1d0d8a129c4f189370e0e33dc62389c8926f278c50a8a1d0d8a129c00388f3126e20841dc8e0f28121e8c83686549c1f001490f8c478dba30122e9cfff188e018c27c85d29bf71b1438e81cb19f1379e2d58c6c9ba31b2c9f34c5f886a0dd423e4881882e395220ac751082a20ba3bdc61523f51c6e02e942e8a131c7438d877b18be1424440473b8a361cea6dbc0071b4f3d9c6b14d9f9096210a0a9c7cd02a535b63e591349acf20146f34bd197262f42667c255199d35863d9910e83a71e9c0e9412d88a604b26aec7b71c1d02a602e80a8840b11541024d4b800e35b22abcae70aad2a8e2b48aa29a531ecc1814ceb8b3a193239ac3430e69335e4129464996f183c8f54c73a7e63582636c7cf282d2bee1ab8afa852b194414a4c57863641ba628c18726792b860039028854b1d7c5704207854a081a5b5c01716d52ffe02e8bfe98271f147694c118aa64752602c553233118a63d88628976b1abcbaa41c3838632825cec7a923a52cb63e28ef482bf1abc0af45678ebe1bf20a4d50f1e1d04ee941804680ef04ec03b413f827e01da07cc0f900ed03160628076828b051403b40ad815a01da053c0a700ed02ae0558076812f025c03b4015802a0522009c013029103fe00980fe8abf007c00380230acd155e4eb89bb148a2ed451941a7938227749898a4a819b155c05185550abe0cec19c82092cd210d406691270096107c59640cd8146157c19d8339173a111c2ab84350412302c06681a725be01746028a7314b227d481f89be980b3c7412a8bdb800e1f525d7d06528e52e762af85570676028c2aa9669175e0c445ce4baf8abe0cec05185570aaa59a40b28315173b302c596d2d9162d157e2af80a301e625e460580fb01e63c7c0518007173a212464a932917b62cb45d789f0965b001c5ed836115822cb25edc9bb276a269a5cec0a3086a11145ce8bdb135226bc1ad8d5f13652f6e6028c5713ca0d9c9ae455f814603cc4bc8c0b1e3e03ec00385550aae26fc52c89f50abe288c05e912b146e35cc21a8a91192a3cac1ae89da8abf017418d843f1d52157a596c9f11b522a124cbc36506ce0d3c1ad89dd1382283c4fb80c92bf113be2ee84ee8c6f1c9c23c8637152125b61bb8e4091ab020403e86310ffd18de5ed8a8688f31c1c393819f018e03f42338e97000e18dc23c880d11aa29d46398a2e91ab1fcc4cb480d94b61fcc52844799d2e001c4068478913f29d43028a68901b3a5c0038807132d1a4e51f87c9148918de74b8007071e45a461f88070c6d119e07e86df018e067c3938b7b08ce1a4a0dec1bd13851a4e4fb8a7514b640fc4e044678e4e067c74b80c70e0e1a4c4948c12849b28bc6cf89b683c329dc537822d14bd055e4169567292103f600381110e4e03f4063872b20ca1ca438381e1150e) (ReplayFast.packedGroup 6 0x367c56f884b155218ac02c84371e6216142488f2b0966161410384911dba1cfc6cf8adf0c5610dc798884b1552016420289d71fa244b468a9129137516162598edd040e1cfc6cf8adf0c5610dc798884b155201642198ef50b0a446468a912d16c23862798ca350e8228ca795c74113b22e345054b618e8252822c2c2070e7e3b746cf8adf0c560aec162843710962aa425986ad00921b945b0838904a206fc2c28f25aede29522c2cf011dea4eac58e44b3840e1cfc76e8adf096618ac2c28f4d01452d8642580471eb112ce36c86dd0866081c39f8edd10962e0456f86ad0c622d842598bbf948e273452183a11e4a279a5b0c84b008e2d82259cedd0e7e081c4258b8115be18c436c8433008e12cc5b0c0a5264e3ab2259c4330dba1b64a6d82071dba1cfc6cf884b17022b7c21986dd0db218c47958539080a12cc4ea8d5713de0d143e68bbf064912ce35682071dba1cfc6cf884b17022b7c36e86d90c623cac3e684590a72101479889d913e60d1417584b316c2343a259c7b70f9a10cc22c84b29e631f343298f31138a3cee3db8d009e63194c38490b11aba27a2792c6531ab93c8e4f989d914160d1417596dc88671cfc76e820710962e046cf8adf008e5a2c21a843f0c5600d402c853908660dfc31a86dd0db2328c7928f231e5728fc53289d1209a2984527870921613c965388a4114da34245284f23ab0a18d436e86d9000e3c8c4e68a43145228f431985dd13ce2bfc6e14f238c6a1b6436e86ad0a9a48bc01d89cf1bfa28aa31ac207008e3c042a686351b671d04bb78db314e118d65378a63245e2952219c73f040e212cb458d9f15be18ac21a860308661b741be87e90b1e3c0431a874119c22992219c2070e7e367c21f805915be212cb45862b086a10142198f231e4a44b47808f2b0e8227645328fb513793cae3168a329e4b016434286d91f8618b44f74f2395be212cb45862b0b7a2e9a77aca790e8229ea219c2070e7e198c56f884b2d16367c21f862b086a212c02385bd174e3d62167c2cf1d5210cc0a64edd951e3c5c36c87110ca61c2452686dd13be42c452e42079e2a017476e87431e2a017410386d90e222a349ff959f0f5e3bd278ac2070db24ffc36e8f1514fe4e0c4ee8a4b2162296a78ac2070db24ffc22c8ae09dff001c45348818f8a2202707ceff1519378e6f1942b0bc229b48a789ec9bc7514c6b1942a8d131a244ee89d3119a2752344d3ff08b22b845258de31471081e22c94f11dc63c041038f1700ba1a2478a854d08b21d045388a351e724c6c4de8d3b13e6001c52b85a526aa383c5324f179f422a22344c2071dc611643448f1595061c2c57046898dbe3c04356873f08b21d047d089d914e21eac42780590a9a001c52b85a526aa29947ca90a9007e3304a6985f314161f2c17987a50d12138a774cc4b2259081e77182071e2a3ba453c4f158e823bfa780ca450e82291a77fca7b119a29c277ac459100d3ba64668a6e9dc72a1c3a08a8c9dbb2a3c7d08a890db21c4454a8ed71eaa35aa76bc05d008e50d227ac6d909e93b4e02e8005135a154c06c4ecd8db219ea2adc70b187103662ad80d914a1156e76085b90b1e3b3476989c30ab6341c4d94ed38b1e16e47608ecd1d863b4c4698a5d0b7240fc4fc83730ab93b4e2a680749d9b28f44d8903f0f06279c0578e791a193b0e003856100f5036676085b9037a163c4e98a410da6153480d88050476126c6058805187e3b0400385f301b13b062a98ec69d530fcc15483109d4b26f474fd31b148d39c6302860f255539be39f87811f1e1aaa735ccdd207939562f096109ca7271c4ff8c3d13f92656032873113292aa64208843088218aa0b0caa902c227e2726c7c701352ebe1998058955301745544161935227944128161225227123bac3d1000e3b341e88a57045629c20d4c0a303be09ec0d48f4f175e1dd2725c1591429330e4f389e5138a1b4c66144d389a62992259c7a509660bac5054e418592538270cc63313ad38466e19127014e4cc48df4e0b9362331c4f34d03910e3842212c805000e2a0c2128d6299ef3f8c6bb4cc194ae26f44f9948f13b102ee2f280ba997f514c02c88252b9232fca90861f13d532fe4128fad254130de36e8bb8972720944f28fd501712b5656a89e0882f105c76b462b8c564f6a5a3c5a3023d2c261a38e028a83150403a4ac98722466a513c7b3168d187e3e2945882eb187c0ba4a258ce25a3a50ec431086600d250cc0d114d22e5c6b74a15942a060c0094a15aa8a060c00a49e394ae493c538461b8c36105c4184011801a004442249ad86fa2c2a479d68309aa10d47e64059942e01644798a1d1c562852479c9e3144e26b44fd88f30db24e9450a8a2514322b2431189ad13f623cc36c89e3144e4e9450a8a25143232fc564c84b198128964f18a27135a27ec47986d9274a284c02c84531725278e4f18a1d11e61b644d689fb159218245124ac993c6287450a8a1711e61b644d689fb1fae28966088a1a93c7285450b800713c526b647989ad000e285c50a86d9143a278e25385a513c5288629a941e93c701642b049ad986e26b45128b62935b285c56489ad13c6286402c8a20944b2b244f194b5143230dc50b884f20aa289a4f1cb09143a30dc56489ad142e016450a8a251a06278a512ca1700b2479c51281cf1be5)))) (q (q (ReplayFast.packedGroup 6 0x2a3c44a8a810e121b740918a8893c7277c8588a4c912b001c22c86d90dbe2a24a4e8005220e4a5444a89f91aaa24b44288f99299124b68838a4d147604b449648958db2001494a9107149a52745448007151e11640528059284a284444a8a3b295624b698d9048912b1b7c2f98caa8e233b1c6b1443780ba011c54a442595be0af46cf432b94d2293c6f98a60840f0cac02e84370e7e081c212871115be367c0c68fef0c611ee62c78a41136e327c51747119d2e1c443dc8a711af629923dcce97000e358c5348d7b14e91c465238a3d1eba292a17fc6d305fd0cae06a8a4d065610dc2128d17008e1c44a1a477b94d61dd653b91071af51c4651d936710aa4c6c31189c2865710dc06a8207000e36845478a6b0656528c388432b81aa081c21b8da10655138633f81b71ff1125629c8ade886f109421b87750722081c1bc8495071e0e1406a873f000e3b5c1958de909c21eac6148059114e33023bac207086e465424a80d5233650d2344c39106d5125639f8207084a10dc24a86a501aa001c344919b151e1c463888a948d130e1493444958d4a46548f39268886f1094103873f086e12522becea514691256351857d0fd510de21282070e7e125421b805d01461a9410581b7200e1a2221bc495086e035454a80070e234d9c6b14495840e109439f849509c3212c56f8d9f17660af224ac73f01aa109424a84371386138438887090ca6293486c8deb14b913862488fc513be293425a907c892b081c1c9838b0b72125401e87e4892b16e41c5842501aa116424a89f91a5a12ce42a8b34892b1cfc2128393071610dc103805d092a272c2598de2892b1cfc2128393071610dc103849513ee27748a78a7f096749a43524495886e1c2c1c58393084a114c1a084b32ab2125467d915f138912ce39f8425040e2bf43bd449580b2101c563443781aa081c5478a3500ba29c421b838b0b7214542598a8c886f03545478a35084a1cfc22c89bd086e27cc24a8a8d1b3e430c2028e5f00b1125602e8f3909c110de4de80d5151e017451a84250e7e0e244ec82db1f1210146cf87db1c1d109606a82070e7e3c5c2128ee310962b7c6cf87e7080a1dd43a087b9112a2aa43158059086e5a2c7988f2b0712125244ac7b90eea1d0406a8f170e7e10947718d9f080a081c42587e714ca22548f38b41071e3c8a44ac0d51e2e1dd43a087b9247626f439f84251dc62b7c301889519d51ee63ba80d51e2e10941038ee310961f9402e85b91b663c023bac0d51e2e1cfc2128ee315be180c02e8a6f1e4a3f5c7804425884a035478b805d0f72081c49680070eea0f64a5b47758e823cc410380d51e2e278c02e8775161244b2496c0d51e2e01743dc873f08b21eac798892d01aa3c5c3a0805d040e2adc4de8b09977a36cc5234ab78e7e035478b87ab1e6201743a087b91d3d278e3a089bd01aa3c5c02e87b913c63a7c79849e381aa3c5c02e87b9040e1cfc3d583d91dd20162212ca8301aa3c5c02e8741084924b669d912c8f733ce42f0874114dd16de69d915f1e7112ce22c85b709651dee05186a30d4a133455b44b3896644b44d489e524ea0a0c3dc89c48967178408392e908b2178425984e193e634ec51a44b38f66358a1ecc38523350c06584805881ab0354830429b8722215206ac743040e12cc53283010fd61d0c14d8a8d07b212cc53280d5060213844ec839106fe411c9d78afa89c320941038bf920d112ce3a183d913b2035414d8a8d29e220941038459177a16e422990691416348c82383912d2206746f9871087b30354103839306d603543a1829b151a29941808cf327fe032c4f143018e860a6c2c78c692d220c0206ac74305362a3441280d520d237b43a7875108b24184b4885a90ef634e425983d907ae1c7c48944b3a49e372c5d78a7081ab20946f680d5208e1d0c14d8a8d29e2081c39f83850fd6163c44a84b313b201d453880cb1b263f140f28e34896720946f68c690da600fc25942d78da60b5c3908c8889671d0c44a8c69040e53c44128ded01aa411c1c287eb0b1e1cfc17fc4e3096a1a8a06ac74305362094103845510aa0bfc4ec80d520d247949d7912881ab1d0c17f89d90536035454642ff904a0a6c22a88550e862a34a78865b20d24644830429b808e0a6c3a190610bba0bfc5328d7b18d10bfe02394f109c212cc3a182fe89c3011c14d90610966411c3a188251bda5b6c91b44b3808e0a6c4128207232a479c1c890691bda40fc830443388523e0a17fc45312590a6e3a18a70840f10cc830829b08662094a788207008e1f1c41487c50e8629945388a471416114c6138dec853710cc8308825053641a4259843329e21b744ec8a4705fe26f401f85ad104a1b6438884a7040e1ab439f84e509c21e043bc84b51bd6343c73781f106a20d8c1198a0b208e06fc1f98c9089671d0c21942ff840e029402c8433008e1d0c53882ff0fea411a17fc4330e86081c0238a71020e21442598f948537001c10382f905362d8442882fe853710cca7886d90dba209414d4b61886653c436c8207008e0bfc75f83e30c6b11342c942ff886653c436e86d920c21d0c4ec88250e22291c00489bd05f2081c023863508a60bfa31ac43320c2081c023874314e22994259c895245d10ce25984330c691616425804712622f5c9934433896610cc103873f1dba) (ReplayFast.packedGroup 6 0x6040a4899b0ba625ec363808b0112199c052897708c64ef420683b92566022c046865701120234410881d0bb6212c07a86090c95199e3638663044641422e9d1950276479c1c88983131625bc81f896682931b1c3d488d712f60524a40836906a60d7c4b3897312de26141f9898c8293235c4bd86630446174c1a0836906a60d7c4b3897312de26141f98add2cce0c440a48b790bfa144438145d391ae25ec42689a30f521b1c77241818302174c4cd41818302199c1a0870104460d941b4835306be25ec4b3897312de0fccb97929d06222b747678b791022234c34d92988ba70604333834111f225bc0528a4d12e62bf42ac913b02924a1cac885d315ba20545534afd811a262c544897b06c6259c2298983245e261a544c3f3186a2144b97859302ce46a2526c3510696259c4bd929d15ba30d247cc1810cce02341a2835d06ae25cc4b3897b08a604ec4c38983245e262a0c0c04f00a201a4035806d009a1c0464386ad0116267c0c0897e8ccf25fc33387758b4a260a333c6ad0116021c7c7804f00a201a4035806d009a1c0464386ad201625fc0458087011a426c2718667096a1aac39f87888e031b644cd86ad0e0225bc1af8b2312fe16c44cd47018db2266c4bf87010b621dd2380c6d913360da438089668eeb2e3c4cd47018eea1b644cd834106ca0d4c4bd89732ba23b3c469869d042e08644088035062a0c4c0f383dd056209f4279870091a71aac5ac833a90231a7410b8219018a00d427d86fc8eeb25fc36c86ad096a266c2d88087011a138a16ec0a3092e133c2998bf111f107ce15682dc8247154c40840f5824603d452e8bff220e1dd467981f28eeb270c3ba8a5d024603d45ff8cfc8eeb29742d48007024603d44fc91b12996001446991070ac1060638c8c8882471dd409185b91511048e3ba8a4d14ba03d40918edf15f9048e02480f50eea0e3c52e8a95123e4d9c78586df03023a144fc812308ee2f1c01c90b88eeb29345ea85b914d61dd407a8c33988e00125eaca4d138616f42a98cde8303201444a936703022a24a284181900a4d9c36f8b7b03022f525fcc65114c12b464ad891715a12f76710821a857b3fbc15e4bd190863e5c3b28e42975f1f2451942e589020b948a1808100fa35225ccc38f1d892d86047914d1fe92d2e73b80048303017454a81810666071a584c5450c0e1912582d20f014506060c08a93149a0a26367828889df182c27748ad8e4e2ccc841881b258a30721edd67510350b7e43d8877115a21bc16f83da95d3051cb8f4a1b93a627b47b58a1a8a6f005c29b45098a1220b2563c33315b129de1138592923f30fc19981088edb101493e4625986629c2284c82f0eda428a238c19f08e23c3a25dcef1149d0446939872712c219eca57870281eb044454480f51386293451d8ac7147612ec4fc80f5138629340888a6b0a125d0c7978ae9156e2d2a284c4bb13f202940888123149a30c457444bb949a03d44e1811114d6166417c800714ba378405e8565220e4d9c19980051862011a07aca5d022203d472e8a11149a29ac58281230a9a2ba458485df150248bc53b833300b2337452689df0da628ec1a589a3123e258c62b8dd70c4a30f40fb84bb0a112c265268ae914ba2a549b38855112a18347854b0582222a2652e8a6b149a048c2a68b05152a4d9c44a8f0b15d21b646838f2f0666067cb8d8ecc81eb04445268a5d01ea2a2452e8a6b149a15345828a9526ce225478586d91a0e30447974895912a3c82582c13b17312bf609d8a81220e38aa07aca5d0222293407a8a89a2ea2a2207aca4d14761534091837f13be2bf454a85df15022c142ed91070666379c3838559096229744ef88210ba60ee44fc80f51755177e36c85de960b04445358a5d000e234c7224afd949a15343698a3b100a215490c8a810e3237f2574ca6b151200147c0411182222972180ccdd22f504460888301152a4d9c57e8a3b15d20ccc61f8d3b13f2215468a4ae995fa28ec1809367152a001c5b88058835316e41c8819d15d2018c0d44afd95fa04441c88a4d0a9a0c049b38a950b4a16e40ce800514ee1e0c0578b0495fb0c049b381f286030c042a9910686030444526854d0246001c2d285b903e6340c5e8803c83e7001c92d4111949a297457e81110276214409191071a0638ac540411194ba270c54a8b0914220444180833317a904464fc8553187e2bf41c28b0926ce2a5452e8a4d138616cc0918ec31e16126c4bc811109ea3b343949065056207cca7641118246277c3698a1106a200fc544811103f638c43404b0995fa0de458488d316c215744fc4b6185f205c20e3c0590212071a584d36714ba001c52689c30b66158257ec9df138628ec52685b302461b4c2a68ac71b5e234c80d4ac7a6ce4c6a55bc373165238420c2c185002514de37f87030a6e1402547caf91465278e39f80d524561a8a496c3af087a10ec01a4895866630fa3bdcb8b14bd12165148def13fd10de209903c8247048c52e417f90a20e141f9847d090a05fc65281a482472a3c091843718c62a3c3bd8a890cb2001c1038a4d2906325c35c849113be2254496911f1421225622c885116c62d046aa477ba20e081c526877b112a270c98d8a3b10a22d8c5ee4895949a0a0c1d389df187a28ea21bca8f272210da091ca8f112a2a04329870913c6)) (q (ReplayFast.packedGroup 6 0x24a445389568af31c042a9894b0fe615e434ac5770fb6254a33fc67f0aa6252a33fc57712a6067436c836b124e250c003858f127e19fc2ee857712a640fc2b0892f0936364c369892a8cff15dc4a9819d0b1e0f122bcc67f127515de2bb89470af21e5434a87cb126641144938697132624fc49585b30d820f1234bc94f0f2a1a542bc8577128e1f2c499904500662fdc49f854d19d2250a34ac6950d2e20444a746978aee251c3ca85790d2a1ab44a1802d005e1f9c3f2893f0682163c2dc86c1124e24ac5eb9097125d1a562bb89470f2a15e4342803100661a5432c865112ae253c23386970e7e20543a48962902b210c42093f70c551e564ad8025102a1e5449f86bd0d2920564ad8289127d1f4e1ee9147259618aa252c37b094915e63e9857912b624fc2d883c48fa715e44ad86bd127d15e63e989630f8615e44a7803100662f04408c6b3127d1f4e2bc894f00ba212c4a588cd12bd1ea6575827b2d651c0602e85e1129515e62bc892b0d7624fc4a185a507891b563f78ff28d9737bc49d45798aee251c248895f0af2258c3428943000a252c2f286091a0e24fa2bcc577128e12444af868500ba213c4a5893b0fe617842bc867f9a7624ba2bcd153071203322bbc57712961f2401780330c0a15e22bbc05d12c6183c3e4802f006615dc2cc893e8caf2e5c3eb42138e362a141098a8a8b930dcc55b890f2385167e2ee8a4e8aeb50fc5284509a8d62a42160d447089e0b2416044d7842249bc1b790a6892b3c244008a74884b09ec139813f026e13dc03342dd80fa01fc4968450830337cc4dc406980d2283a045d05d1bfd01b65638508809f013c36e875f0d4a082c16e86a2809f013c36e875f0726467461b86a50416028c028805d1d2e1a8c25a958500da3bac32e927f0ace1c1c045818118c108ce71a867e83031b7402e875f186e1a9410580a300a23a5c0368eeb0d4649fc2b38707000e353a044c6051af617242b7406d80ba3a5c3af86a3096a0234044805d00da5344528406dab0a01b4003875f0d4612d402e856f0ce2158425381358c0a2902046d585011729a444f9249141d022652f87f3065501b63cc87cd140201a66f98a06809f1b743af8051186e1a9410580a300ba01a489880690dba1d7c61b86a3096a1a940f8820b0146014402e804f00da297c5028ea313da1a1c570871914d901b603486dd0ebe467461b86a50416028c03681dd13fa280c2f08d5a80db01a436e875f233a1a9410580a300da4bd4516406d80d21b743af86a50416028c2f092f500d74c6c51f40698dba1d7c8ce8c370d4612d4352820b0146014402e804f135e26d44db89c10bc201a469d89a880d326ac3e684b52362163c2ba404f809e26dc3f989c0809f013c89840518d461254212404f8f321fcc52f89b70b3a15d2026c06515c900a601481350466266a014c181104a00a44b5813513361b74026899f009e25bc26b8b48809f04d44cd802912d6013c4b984f1030201344cf882509ad013e026899f03022094014896b026a266c027897b071e135c8b5404f830201344cf808908260d0c5e9404d930600a44b581351336022c8b5858f0112023402689870b3e1932026c02912d604d44cd916b0b1e01b4035806900a201340278491190e25fc25386c52135022e0c0802912d604d44cd808b01120d041c7837d12f6195c4b94181805225ac09a899b0dba268c95986cb133e212c5f58ca712ce06044b746cb92fe4acc2f08983011202342d2864e8caf104c2314135800e04d20e0c1c1103901de03b80668b3f181430792b289cf07942714135826a4f9c367897e805300a432b44e387e64f72014c029046725fc4c18005131616942ee907e8303001c80a89828293324426281b7043a020415f892c810f212c3e0402989ce00a44cd804f00a201a4035806d009a321c36587a90e0100a6027805100d201ac036804d09ce321c0a481bf005206048054029809e01b4028806b009a01a4014891309ce321c045808d010e1ab410387090f11021e027805100d201ac036804d09ce321c0c08149037e022c043823303e20d043f5858f010e023435384b509c625fa273c02912fe139c4cd82070da64162273c97f0daa3a3427389a312fe05241a0835f06a60d941b4896f12e625ec4b381df17964cac21a8ecf01e6587c01a89871c2a167c914840b133d139e4bf86d5009e01b4028806b009a01a401489130e8641620a4c4e712de1f4c4cd87ad0291139e273899b0fa700a4027806d00a201ac02680691226081c045808d0f16416438387090d5a19f44c744e7809e0144034806b00da01342738c870fa6267c3d381351ba1139e3e9899f026a48a427391b68fa7204409a87d290230d041b2831107e625ea3e9cb8f12fd1dd678988068e0304d49f344d78b1e268c26b907f0c1e3b044c34029930600a44cf897f0eea17ac83f469b8e0e1e2a333ceed14290606366897e82930d7c4574029830205244c7909d005225ec428865793361b444648982805305244c781810e4e19ec939822308aa174c4cd83650cae00a4b9383e917be14644c185fd11e2059c5828986805300a43e94657844606040a4898f0ba64274088805d10ad174e2e987270cf649cc052959525f1174e9398111169a06dc7874149830205244cd85d312f6195c1ab834b12de25cc6088afc8caf) (q (ReplayFast.packedGroup 6 0x10a450280a507c60a1c4c6872f03fe058ca4383911b1d084e5398459050e29b447289ed042628141c683db0bb629446a389b7208a5614719438d94e6084c50284591eda03d42cb88f314be29bc172860306333d1c52042e5a236210443d8844842729cc22c88e513da28bc3cf8793050e084c53683db14a207fc4e99389039a0b941dc923110390b961a187a119fd084e5398459145e0c6c4728f6d00b203d42038ead04260a963838f56842729cc22c88e513da0eec1438a6d1efa274c0278a6f1cbe26dc88c8a5f15fa29046c58b808087010c52f405f810201f4318400d909a207440f805f23420a944c38a67063200345b7873302c629641098a0d094220fc57182e5071a4fba250c05d260a18c429c8d8918d5084e21a8ae306ea0b92006c84d001a084a016c74700590c665d89758854b2ecc7b29758853f001c3d2405f909a207440f800d00bd084e02e81a480bf017c2178435141a001c10941a58c6a207202fc84d15c62a2c54287410cb2017c4fa836d0702283454e89da80bf2134571805d14e62a2c3fe851d00be29f40038b6f0e66058c24081a506ea572a0d2caa11509017e54287070cc6113439c829f1112017c0d2838d2d39017eb629023108d0036426881f0bb620743838b33131a29f40a5816300be27d41528a9f150a2964250800d22020c62250c47f150a19446ae8d4713b60e344df4319953233b44a142a5909a02ce6e384d5085e4bbc041c5350a720a9202fc05d109a207c4c6816702962ccc53e85db103a1c1c8e796ab01062a1402f875f2d06371c9828d891b71020e52c80070ca21abc33484a109522c6c0df831907060e0478e89bf13b6159405980828ee7059c3b94bd3871e45a2167d0b715050926ab3805882ff0dcc271885102fe09241674aa397a62a8c2cc89b090f721ec3b28a76913f2a1c5258a69113e3382615c3b7057e05da5ffcc6514892fe6103911e97ab49d46614bd38b3a2a8a463c73f0e92367c07a487baa4a113a392c87b118e1c925e2d46d274d2f060cc81950a912e3e39686fc969b176c87d4019833e00625a4ca430f6e279a597cb7701e92c8e3b08704961b27543db89c480d701ac4da4b0393fa26ac0ee974313fd015e39f805695fb18c401a94b310892b9657b92f501ea01745364ad18da628fa567ca7f0d8a292a563cf5f27bd29de22290868b6b27042da930a949b277488f8a0e942f5d0434049a3840e3de24cfc73f072e53c24cdc035087a05da4c7ca8b13e60d24505498b8e2e1c54439498794ce4e74302805d14e526167b989db219a28324c1c1df215d25fe747893f178925ee63886fe86a30f3c8e242879fbe1b7c68142379d72295211acbf914c502ee0fd803f06a208d411b8e8f050e02ea4bbc85b10e50a364d98a4f219228f20e8c4a7163a19a414681d092e721fc439496f92de297c3fc8dda92df25bc3a481fb1dfa4afc8f1496f96ee274a275d2d508f900a60148ad085bf00a416f402d805200b4275400b805a00a4005496b80523e324b4c02d25ad259e0148d6c92c700b40148b0c92bf00b40148f34817700b401480ba8ebb00a4016875c844b00b4014822492b700b401490e883a300a40e84153805a00a40a94957805a2cba4a9c02d00523ee20aac02d02a9152601680290a91148e0148522929f00b47d54861805221824a5c02d0052432a4a3c029005a59e24a1c029005a59ca32ac02d0ca9053e016814e810700b40148082927f00a4799493b8052405a17dc02d05f524ce014802d1f792176016885c878700b41e1492f805a00a4819485f805a217a431c02d10c5216e016885a925700b40148ace910700b4014888290ff00a4016887e80df00b4014806e90cf00a4433487b805221ea029c02900a521de014887690eb00a443a4873805221ca493c0291605248e7388a2c9227335402c48f987ba10b246bd235200a275229bd1bd0a2214da408c18721091e5622c88e5039d1c06aa18a228d971c1429a945e8d2f01741f9884d14ed12565008a17097a33520e7c495039d0ade062831285270adc149467f87ba0c4a2bcc3f3253a599a2bbc7cf15322f6a2b8c0070ae222bc4e84571800e23c4a408c2b139d112e3f7929a878b1c1c750402d805a256c49f85b10d9e0f12019c375161500be426805e805b24fc0168947005e00cc2cc844b12c601744a586050ae1112e01689470b3200bc0198cb680631b64954402d8d2e24ec33f89270aee24ac1b1893f0896253c3668031005a334a2bbc57712a615e44b446978aee254c2bc8b6d127e112c4a7802d006624ac36686970b1e3cfc4a146978af224fc225894f0d9a19fc4938ba5125e0d746a2467f8aee254c2bc893f0896253c22985b91a2a24cc497869712560d1433f46978dba3dda33fc6cd1a8915e6225894f0aee254c018802d0af2214449d893f0d8a19fc22982831266584c495467f8896253c49f86c50cfe249a34ac5eb123e37ca2bcc5791276213c4b1895f0896253c38c8c43128519fe2d983c48af3112c4a7895f0e321ebc22a885500ba3a844a5444b8cfe15e41bc893b0aee254c2298927135a24ac49f802d005e16cc22545798aee254c817892b0af22cd449f858f0da60f122bcc57912be154c4a589331096214436589628af324cc33f83410d2a24bc2bc89630f8e248a2bcc55312961a5449787b30af2) (ReplayFast.packedGroup 6 0x28bc537824d070a0e44397424d81fa02140218a2f10a229d44278a4114de391c538814903c2166c0d4c1a90ab905260428043145e213c0f080fd10a229d41bc842901b206742cd83dd029103f60428043145e03f40f0824d00730e1442886df03ca2dec024847704b62f1c1718d93217200e439d424d810a010c517884f01ea09343098a410a9a0164428800714ea241c4e986d31f96258a126ca51010a010c5178a4110a23a5c68341e1810a010c517884f1e5e214474b8a511a0e290207ec059010a010c51788511d2e29d462589ec80f3274c31a8a408087290404281e101ea212c74b933b010a078407a84551096010c4f6812513a60b6c53a8e97000e1b4c6b18a71071601e436c8a6f01fa0934a498681203a06fc0ef805b097e1bfc13e8ce5140909f6270809111aa09f2126c455010a078407a884b008627b409289d314ea3a5c0038d6314e201e436c80fd097e1bf203cc08503c203d4425804313da29d474b80071ac629c45288bbd14be37d41c580c70e561ca403c875f1b561974935412596d60794a658213009204945a74043810a078407a884b14ea115418c87a108b2294412685ad0dbe013c5bd8479008516b64e985ad010a078407a884b14ea115418c87a114a2093417c87330b721dee6c481048e6702140f080f5109629d43d983d106321e8452889d30b5a115412684590fd60dfc5028971037e19f458b823301fa005c93d45ad86ae02140f080f5109629d422a83190f4229441268e9707a21ecc3ee87df148215342d2864f03223acc74044e18b724c3c09643198632294225fc73f18790c6604281e101ea212c8c48a74857b1f1c8b141e183c2209422a88550109095e4b092528427079436f838904ae096c15c899911ea32444ae41e188aa07840528f6d181e1dec24889d3148230f410387490bbe29ba0f0c1e10922274c2d682070e9229bc36c811083c3078453786d904261cfc1038eeb0e4e278a109c1e114de20947978213232e478c502421383c229bc36c8a5f0f8a209479785d308b220b20f0ca5f104a3cbc18c40858f9e021451782bd01ea07843e38413097e29bc2708213173d138615e80f5010a28bc61f84bf14de376c0f044bf897e26dc0f082bd01ea138457b8a5e89c32cd42c786d9097e26dc0428a2f148240bc4e489d2897f138425f8a6e89c32904bba89d3010a28bc15e80f503c2104c3e386c103f6458c4f68d1512dd07860f08a051326138453786d923ca35dc10b810489c30af407a8a051326274c5208085145e1d2461e41e1940a0af40f08a7501ea021451790451b5e081c2708373014a486402c91e914dd13864f68a0513260af482280f5010a28bc4e984e121020162270c9b703c229d45208085145e4b3c5fb8b4c83c328144c982bd03c2411406c8ba702e1078650282bd09c20dcc90c81e089c30af407a8085145e20144f68e971b9d12fe59a85b90c450af615e8085145e211420284e114de12fc4db88150e661ee45024815810a28bc25f89b7057a21142028a5f102a281489489d317ae36ec4f64815897e26dc15e8845080a021451787b9932644a44e944bf897e081c0428a2f2eea2402270c2bd108a2cd45d88a7709c216e430644e1857a21145d88a77140a07bc02c9219068210140428a2f136e455452f8e5f0fb627b215ec4e1166a1b6415e8603010a4b7431187b88e733a5c40544e189c229bc502873314be12fc538906714811cce25f820714e2196452086b9223e274c24887328b5b30f452044e19326274c0428a2f05b629bc35d84bf040e138225fc085145e151c5378479097e264c2cb89d305ca0e3439f86bb05b613865b48a4085cb1ddc17244bf8a8e11e45378085145e0a1c50284bf102a44043b38a41096e016474b931b09c1151e36c85ad1b8d12fe0428a2f050e29d453784bf108221143b28afd088601648ed84e1971a26dcbba89d2897f11e45378a5f010a28bc1438a750c060e3439f8a410b321ae425f854d16d20b6c16c854716610e364218a210df9021674d89d309c229040428a6f0d821ce41c680fd1252297c25f887b140a07ec47493050dfa14d4318487b925210d45e8438d810a29bc52084e114e20e3450284a10e651ce60428a6f1482138462c8a71071a28146b987339c8e29d21c6ca7114823a6c4e9808514de1b04270838d03f61f2c4f683d912623c5471b463594e2081c36990b68b5b0af426a438d9482138453787cb071a316449486031876297a1c6ca71071a29bc53a8e4714810e3617c84e11d361f3c043838c89c31f3c270863514dd13865208a7301ea138474d87390e660e144bc80a3070a25e452889b70b5a1a1452f84bf21925bf450247399d36274c36080f51f32297c79788a08e67290453989b70e66297c8648a050b7a2cda399ca731d36001c07a84e10e66026c02c473394e63a6c0e18a750e5e036459b472f948228144db90c902e2297a31aca73010b3a6c36c8b63167e48641a0839113da281417589b714a2522427a8b17037e0212270c7c30f8e29bc8458a04871b29bc4e98a73050e29c41c684a1886a35cc59b8d9f260218ac2c182c727610e36b998a04810f1b648d093a5071a138410d8087002e1cc4257438d8db235dc353862b183d070e53989911d7e328407a851d038610142148a050f8e0e348bc8a70871b328475f851d0386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a74a908f1a8283180c0638c591e5e001c07a87ef08e23c6c38c8e9500ba03d478d80c7070a050435683112c8a06fc67c9602828300141c2831103563c3a063c141003a181406344638db21d7c0f694331f8a36ac775927f0dfa2fc438292eb1cd24c4410d40c78086031c39f89230866118661e8a3e818f05042db85751e5e010c21989230c0621242028afb1d3a031c1dc83c10b5a118c02c81dd2522110c1a58965006a12fc36c8dab1e862c4c96d40c782823cbc4918043086620148ee85b70c0621242028afb1d3a15d416d845d08c20d2c31f81dd000e293c6c493110ac2469424d8fc5018e5a82231c1411e5e248c0218433003a20142db86031092101457d8e9d0c0e182c37582db104a0ee42d681dd0696170c231863f033626d41c58313149e02bc6ac45c38f221e5c1598e270eb915d60a0801d0fe619c43d78719100e05047634043828200743028042867b056c50a4043867a050402186710dbe00743f98923100a47742db8479217215d22dbc141003a001c45382de8b37166c68645ad87720f0468680590b3710fc5db8e4b16e5010e0a0801d0c0a0cf4331880500850cf60a0833d024a19c40a0801d0b36170c797804f1ad60b7a2cdc33d02823cbc02782df040e2014092867127fe194c3f8433d82823cbc027801d0fe6248c2db8e9c83a302dc05f8976823b1b741be92ed042213c48c18049023a30dc41d833c8283074440281408aeb34ec74e44bf84fa298a219c27d13a10746219805903a2248c003920a88670ccc3018f2f03de2114420844315fa1d9416f827d14c6391c51f42df84fa29920e8c9230e1609f40e88059000e55245b8427d8c1e181407a805d003907463018a6506663cbc422884108861d9457e412f887204ba03ccb4518ca2732021ca6914c2106446693ba803b010c536801d13a610cc13e8a2f05b601e453882071a7901e600e89d304fa28bc16d81d100f229d442584bf103e164c0b382df13da0294686831300b228141c584071f1226da16fc07914ea074442584bf103e164c0ae814b103a1c1c528801d13a609f45178433008629b448381cd06ae37c41dd83cd00b22edc5028d4d19f231bc16f44bf803a274c13e8a2f00f229d4219804314da0ee425f87070e5a43144f681cd06ae37c225fc01d13a609f451781d100f229d4425804303262c1c2b38a6f097e27b405292fd00b22e3450285971b12172225fc04314da074403c8a751096064c583856714de194440d85db077209f45178433003a274c17c84bf140a15d43728f9c897f0d5c16d911f08ba10144634487849a1a5a03cc1d1008629b440287af0e32121c74b807913da11dc29d4079900a3a5c528804314da01e40e78df280f301e40e88487003a274c0218a6d0f561d7c8098a6e890f28bc00e89d3008629b416d8719086632245204079803a01e223bc385109e2d7c8a387d310221eaa219c043003a4e2218cc379177610a4333935084770c4c1888b79076a0b74b9b81590026005406241d1801229420e1c7af0e4502163a7892a801303d400e89d3001228140e880850bb6070c0528059083608ec1268a2f2252442c4db83b907162214b33425b8f8e105a0e1c04314da1ed42ed825b003a28143e389d313da286c1a281c3145e428c16d8b950c7a118a12dc043003a4e2450289d314da1e7c7b680a5038627b451781cd05b61cd41dc8bce849b21441c283f31d524a140b185928477010c5368a71040e4c5c52042259c723ff20e1c7cf10a2070a0e8ca75112a3a5c0218df314d900260048043047506be06c93c4821b31347864009821a03d400481af074e21c20d7c0a500b20dcc0d78a2f02fe46520d7c9b7003a3af44e941a98b521cda004c10d13da290400e89d3008629b400489b7074e04b2086c04314da1ed407a801d13a6241c52f8f2f0f8a290425386cd035243742a68cb914de29c40d789ed143607342198a2f06ae462c08680b71bfa25ac32a866e835f010c5368a5f21ba29bc00e89d306e62adc5448d89145e370c61e80c9014e1cfc56e84990df906a60218a6d094e487453a401d9482096c0d781a90bb6010c536801d1096013c12682071f45007613e8a2f01ea29440d485e90bda010c5368907003a002e30986150015007613e8a2f035e1b7400e8b7b136e066c52885a517e9007607a8a510b4a096c2a6804314da1b14253827d145e06a42f485ed000e088c4838a5f03a200744f680a5090e002c7b6826883a339dc0d7401d8b4a15345178907140a428c1758343044a45cc00e41af84b6010c5368a6f0d5e194413e8a2f14a2001c0d485db0446241c52084a70a9a17b42f485a50632212c07a87491f461c1c38e896b104221dc1dc886f163a375c2728e67035e12e402081d12142216a18cc25b008629b452884a7000e06a42ed8fa5103509f612d8a510352176c0218a6d10a23e2c5388d091481096e74b81a8849b010c53687070e32206c53a41e1840e4c5a0d4c08514a103f63e2852a810b010c53687b51c3e2902021c043145e03f40428d350b3607820a4c42120e1021607e8085008628bc4288e97000e29d44278c3f03c2052412d824d03521892126c24d0db2078412d836b136e052427a8b17037e28145288c6f13d9096e12686d9008628bc0a481e109ea2c5c0df8a0514a20e141c889ed18de26da126c1490086) (ReplayFast.packedGroup 6 0x417c69d83b900b2415c1d78e8b06f22eec13980ab09262bca20cc0f5100a11cc20c448581ea00240458805123e05ca045c0d50012031c14785eb0f62201424284c901161b646bb832f066a1f9c42a8bbb00b212cc04d408b899217ac07a828f001203542428805123e1ec465f842901151326264828f100a00242f580f501aa121436c8cbf09ae0de4961869d042e2eec199801d0f6202ac24c90b51d41135e07a86d9100a17ac06a891f0f62022a264c28f0012201426488552e9e1f92264c28f01ea002406a85eb018e12141bc8337042e1fac3d885bd0966026c02c930715d2587c2649250890b20141be82111cf62154612802b00b21b747028f0281ab0a3c29d80d50dba135a06ac009100a561429d828f06e6031c07a891f0bd612142598831105a101439f80d516e6131457482171e1e587c00e862f09f613242a0853e896703d42f587c51fb512161b98b290b7a06744878b73080a2e2c19544738bd6201441989350231002614780f5100a17ac2428009000a007430480d92062264c01c812481b300141b9880501b2012c5f28ba70dca2154239855c80130a3c24280f5100a17ac73b845317ee00242a9801d01b212cc5d388550c8a49f420288350ef2493a004c0f50c12154c00445f393ce02f44d844b3900a17cc259453b800a007429d80f4890b302c147c28f090a002400c87b1066601642f594c101ea0a3c24280090032081c19980590d0e37644ff8a0b29be30e44e3401980320012242c0f50c120a3c402891f0bd61ec42429411105a1a243c18561015e126c07a9411105a1cfc59e8cd718e611e433d86810dfe1b7c4b083850cfd1a262d287491489121614780f50bd61ec436c8d650e0e3b3424d85610b4a56145fb868909090a3e34a828f00391c464ff8e2b140d0a3e07a88051aa2233407a85eb0f62201448f880b1bfe0a3c521890b140e16944b446958e22201434a471181ea281c199805919aa154c06346cd919a281a33ac9a90cdf27ac87189e0833f16b411540198666067c00c94931d9919563d5884f06f21ddc9618bbb0a7a44ca2f9c6d906f24e940ce8ed301b102ee02e8ec7109e534c05d85bc87970f2c499453b8bca182408c86090fe62f6205dcf99070a1f9c5d285f32432001c2c7892908ee2d941038005003a1ab440280070a76358c5aa94df137a291c05d89d8869b101c22a8049069a41e402b865525ea397c5b58491042627aa32ac34d080e41e402b8e5f0c6a49045218655148a196c42586679bde03d232ac2f31002001c282406b8bba01ac2ee827d1a0e2d9a31ec5671e2518d64f389e91e5a27ba30fcbf70c3e279c4f48e2d13dd187e30f862597ee26c44d98e2d1371187e1dd839f1c3a4244839431986660f8c18c45b78cea27ca0f0c13f0761015e0f08a4b00ae16da30dc61b230e24aa307c37d224d015e00281e100ae183c5a586250666016454a8c2908a6187c53446258c1e0dcc00281e1123e2a542a98f0f14d2085c5f383368c1f283c3078a75066601640f085532359183e0f08a4b0b8216da2e6c751207917262ed8d368537238ca2f411b90aa3e7202bc5c9000a1b6402b89f711ba3c3a02bc057000a078419980590db2001c54a8a690f8a301405c405794960a6c36c8057135a2dec2e4833302360494897411b94960a6c02b89ad03c22a542e4833329fa016450787c70db22dec0248a5b16da00e41c789c1141e27dc1a38c7502362e6a2e4ca4b03c216da14dc1e114b60014559405783c21b6402b85b906d60a6c59a4057949627743698a5b0b4a15344e0803f1e52139425a849b1f8a015c76645b79566296a2bad5f92385156e25a93ce8a0b1f2c67a43ff857e173218ac87b18b1059602e850519220c541ff8165087e02445b9821d142a5682282cb790a0a131441d87050dfe144c39e4505836e08721ffc05d19220c540b294152d660ffc8da8765052e33143814467a12a11fa0f0ca4b03c214144e085b300ba001c74b935b14b50786525805d03c228e44278391000e3a5c52d85a508ce2a1c90c935a88cf01740f08a3914b6292c2d2884f0d0a3e6444f41e1949601740038e9714b616949ad85b70e7e15d40f08a871496017400e8a5b26aa29a435c84550ab6138423389dd141e1bf416d834b03f6524c2e1d01f0d0116de525805d14b63a5c00385b70ab630f44ee45b7949616949ad457583c22a1c525805d003a296c9aa8a690d72115454682070cb25de453f855b09c229320f0ca4b0aea27742ad804f14fe078454645759496296c2d2805d1d2e001c9ad8a4b0a9a017474b8a5b0b4a1914301864f033200742778b090da6088c48d8463151a081c2a445059382141451c8a4b0b66017474b90fa8a0b27042ad89dd14960174427850513ee0f642ba847729a61e5454380591f6a29a449485f3151a001ca128a0e8a0b14144e045758db20f6451c8a4b00ba007474b931b13822ef46bd8a688ab72f4c2ad812513ed156e36f855b16f6270402e801d207e296a2adca6900ba00749cf8a4a8a0b017474b850488e3005c2648c6a83572ab42b8414180be2122063c1411e5e0ccc02c8005016a03d416f875703ba39dc0638141800e02d416f805d0e21031e21980f5016a0b7c2ad9644816b180c0638c591e5e0ccc0028141035602d436c97208357031c3018c5901ea3cbc19980590282)) (q (ReplayFast.packedGroup 6 0x29ec494910114622e3402c8aa90ece12da20cc00900ba0dae466801c86570224004805d0656007218ac0890012017400e83150657233453c43158012022c02e801d0f961b32165c5eb13de38ac4f342c59c5628fa08ec11d0283031c2f58fda823b022406385eb0232050408e808b01124e3c063800900ba007470481070012017400e82c511f616442f587b10aca17ac05f967b07ae08aa162c7f311310506044800900ba00744f88e0913cd047604580c7023a19bc08e800900ba40fc00e411d936a02244dd80c726f10226165811d058a02240a080c70116002402e801d0fe617ac4028d2700d2438c0c0c5eb03010b2e0a08089001208a408e80890282022c004805d003a1fcc2f5880516060cac6f98ae51371047616281410116002402e86d905961d7c2a38463107a0472165c0090db202240a0939500ba00743f985eb0f62339c40285eb0f621a3440342c581120504063808b0012017400e87f30bd60b145e98125279634ec33a42c58012013c20c4141828200240278419028205ee5b580a28283050436c817a828300240a0892908e505ee0048141109e508402c892901120f649c88cc08283002402e801d02820b2c36c82c4828305ec004805d003a1d7c0a087df0db20c520a0c0090ebe022c0a089190d46503c2ae81ec858b0504004805d058a1d7c23185810d450b1604485eb272215f2147c8a7146905ee00485eb0f625a0ca108f448283050426584cd001201740bd875f28be1a940dd80a282f7002404580890fd60e5402e801d0fb60b2a0a0c7e5011602243f583950012017400e87f30f621a8c35383bd0ebe1da441c905b037623742c693731e2613449058058823b01740a086a51b12086a044c00900ba00743f985eb0f620a3c42780890db21b743ef811d0ebe0c52044c0090112022c02e817b009e1d7c0f686a30d4a3fbc16289190c563fb436542c582822f720bdc009051e213c02e801d0fe617ac0bd8b7b018e0b2c0928d07145234ec4f3417b8012022402e801d0f6205ec1628bbd06d639242af42c5811600240a084731f8a36ac95a823282f70024147884f0bd61da43b58839006a0b140c8817d02f6129406395850c911296044800900ba00743d885b9177a0dac2c68341094a08cc2af44a5840e06fc4b083b700b22c845ea42c580121dac3b4803500960a3c16285b9177a03c40958eab031d0b16004876b011611cc67b838b27fa086c5f6428f8112022c004805d003a1fcc2f587b109aa2fac96e8d1f023a18344558f1318320a3a14ec391090611fc14e9142851f31945df40939b124b6a044c009012620ec427808b00ba00743f985eb094a0b145bd80c72b0a1a8c25a857b024a0224004884f145a27ac1e8828e8af75614402806924920caa162c4a50012024c41d86a50012024c045883b094a157402e801d0f624b6c16292b51b12401c2afcf131d41157602e86a30d4a4b6c6c481bb099a51c2252c009012620ec427805d003a1fcc2f587b10db21b743ef811d062b1fcc2f587b10456201c0b283b90e0e25ea08ec6d90ee9024e004805d003a1fcc2f587b1012604748548c5929121dd208ec00917d6024c0f785eb0f621292049c009031a022c02e801d0fe617ac3d880932152522457e85390a6a18843ba4093831a2fac045800901261104a1080350c1a14d408e87070c790476004805d003a1fcc5704093831a517431885b92d062cd47898207183201e2045c00900ba00743f987b10126022c1bf811d062a10fc21a883d00b24864479855c862b024c0458009023a0c541bf805d003a1fcc57485390a6a3f1485a8ae0862b114c1bf8839210a3e7434e932c823b024c045837f001204743b48a7715d104760498009062a29dc08e8bb08abb3c4c90584d0823b002418a84352622024c2f587b1023a129218ac8490011022e0498009062a150429d808b0966213c42345418b1618aa045c00901260c5426b805d0a764c44045453b8ed246bc53b8e570145135e26b84fb94ee1da425944d786e639dc5b984c5019a4582264c75f03da12ce95d80a2894b017400e87f31e8a118c6a143158126002402e801d0fe617ac3d884a50456201c1dc8707062a5254648859b197a3d143af86fe862b1ec42f580090126129402e801d0fe6201c383822b07720c5486b88cd06fa36b4a0989611ff512962de8ba8862b01743d8822b21ae0ee421f8ddd176d024e0048093051e1294514884f27220c5452344a580ba16b41e889e68127024c0639166851f002402e822b003908365d78a2c833f16442b7855f117648ba0b2c7f320ba3a82049c00902ca2ea4252828f00ba00743f985eb09a2067c049863482cb1294147800900ba00743f985eb0f622014264884f0fc2083425984d10b5a359c0b2857b0ffd13462f586388967002402e801d096618d2106c0090992213c147805d003a1fcc2f587b1041a10fc6a1420d89921f84004828f00ba00743f985eb0f620ce419b80fb0b06083401a93390ee9132614780090b2e1062259c5eb0125129600485b90fb204b4242c4a5014511ce004841980ba0074165c7f30bd61ec43ba428f80120a3c85484e0851f002440284d106e603320cfc00900ba067c00e40d5859626c2045c5eb0f62435a004c28f0012031c06a808b090a106407a8e59100a247c2f587b1276e20b423c906b1016) (ReplayFast.packedGroup 6 0x8445788a1d2425160e1f1884d085e451c4218af52109004642691012d5600422c0c84d167515f61ee831706260e040f5457b800e4f9a0a6c36d262a2d6c23d80fb0299158e26693688abf0db419b455d814609eca39401d800e0072009c15b00250ea60c383a88aa310d4426938b03160efa2a3c0a3042e09ec578892c8a63010442f886c89c3364472d433d925a0af619e83b683670f4415e82eb036510961bb8ae882670b240c6853d006901de13c8273084a00d4279813300ed10ae2158dbc89a310a4262cb5b23a2285456d417d86da287423d814d02fa252200eca41003a0a2453944b78b622fca252ca9b1711127654d87d688e71044495442785860b1c8c783af067a0cfa20cc33d075d0f96536805d15010ece004805687273fb413f432d99c62a2a180ca9b0fa901be0378426854b27843d6828883bb3ab45e241a9835210640d481dd14020024507830113fa21441528005208242fcb6b430194020a944d585a90352001482090fb13fd0bfe14983b283530a944d581a914020024507813b208216a417f91a713fe28442a6839285ff28040048a0f03520a9417f89e10b7a32aa17fca031402002415289ab0352283c09d9041198d06a650082ff140e07744e382a5135606a44ff42ff8db2077417f8a0f0ba6081c0ee8e5285ff077415289c713560cb436c89ff007e16cc2a682ff0e7e394a0eec9ff054a26ac1808473141e3c9c4fe819b07ca280c2ce81dd17e90f961f28a0f08e7002450043e586020f94508804f040e27fc5058491262e281a1f2c3011402002450783e51e4e27f21f2c82506020f944f0846387122c3a1f2c2a5135611545008009141e124450385a9017a27fc253856320820ccc4fd8cdd1cbd0cb61968a06860327fc500800520820c044fe82a5263626aa180ca01054a00245078a09071e3b7c5a98a07083227fc2de894512522192152ca01054a0c043f485b913fe0774501893514122fac5008009141e1534501922f003a011c1f2928713c11066002929314090c065008009141e212c50889ff0a9a1694180904107274034322430194020024507885113fa212c19989fb0aa628447828a02854b28040048a0f07220e4c231884b054a281c68182071ca50a965008009141e118c4258301072227f41c989c7071627841a081cd0d8e10644fd83bb054a37c220cc66314020024507846310960c04502839313fe153420c922f0dca430c501446394020c041c8839307160d04508900d08c627fa180c39113fa0e4c4e382db071627841a0805d0601118e4fe89c705b62784683904106030ccc18089fa88330e4c1c589e10fca16e45008a0307ca28148208d7a87cb001c02e83331422397405c89fa865b198c40283e5065a01744668a0487cb27fc362871913fa112c40288cd003a017442a8c8b138e196c56a43bf877e30221c6c00710110cae0f28b6f218a0e1a18ac341254a0bf644986e2859f274c02e89de8583080c2078324855f1154157800514aa29bc0048609150e02942958a1e855f396427093f2845301745378a550452177425f8118845329540048a871096087c88c85b90dca145210fca3300ba29540048a8710960a1c103821f13765dd44eb8c3d1489087e02e8a6f0bba4c6c522418185d64292092c06f115104367a182ae81ab0b0478782170989026604c8326817714342b0408b8db214c2044c7c51faa27ac84089d080d3454c23c821e80130494004805d003a035403487f30bd61ec40518c4d277101a60928009017624a406a80890116017400e87f30bd61ec4402822909a21b945de8939030201a48eb810d00b108a64948479043e028c00b81df05fa018ca0a920907160c4210fc0a304f61eec37f82c7043d02ee09280d50112022c004805d003a1fcc2f582072722291c5418df314f6454c4ec80bb187a2b3205dc089024a03540459153001242a405d4165ae6e24720a0c185076904960a0800900ba0074045808901aa031c0b280590452049478882cf22ce2912167c93521de28a2114c7f321de13420a0c00900ba00743f98089018e17ac0a08229023224d48788a428453050406a800904520f6435687b100ba00743f9808b0112059402c86df04de081c1659355059d0b2e4ff8a45284a291a137c84f18b211e41c69085107e068414e422981aa08a4004416581aa002423b80c701124a2c06380890bd605945318db114890596063916701120594573958501aa002404580c700ba00743f98a3f13fe23ec4e6855105b609bc34c850705961c8457042cb92b244f4437887684df1064521416581aa002423b80c700ba00742f581251a0e48fa08ec06107ca061413740d5811203544f8808b13c2059408e80090bd61ec416585b9215233cc4f289c511a207ec16d86bb13ce518c23c85c30b4a339a165c0d5023a022400485eb28c624a497440d5823a002402e801d05960c548548929207e035218ac11d0012017400e87f30bd61ec469d8e550c5228a447b85a50ac2159424e81d1035b06b405142cb8112002402e801d0fe617ac9af811d0112002402e90a9218d0596004805d003a0b2c42785eb0f620592165c2cb023a022c004805d003a0c54195846308e6290c7238a7b125244645f044738fe617ac3d886510f4a0bac388446386560474045800900ba00743f987b10832281c6ab89d51c7e))) (q (q (ReplayFast.packedGroup 6 0x29c083814b145a272c2c88d191ae257bc38e816e82970bac3e583430ce627442c895ef058245f430b887f129625ac69040a783520bac0038259060a4f2c05e8cc9134d008601180212811000605383db03fe1c9c052828115da2b74013815d06661a5405183b50dee10943d5863b0dc24e3c18c852115be180c202814b0e0e001c0d484890002118423c865105ee1e92000c7a108761234000849713d227ac2c880df1ae1125e68c89cf13a2272c2c8834312cd10ee3d08a31087627ba246c7a1091a27944e288d11c4d123668c8943139d11e69c7847908c1122652a8a630452438c4dd4479800e19443d28611238e2c6c17582f52b6627144a8895a88c3355c51889ef14f210ee4ea83431c4d10961998027003a03d43fc8f2f1cba2e8a201c7650631029e428884b15da009c05386f721d9029e14080a310a2212c3938333004e029c040843a814f204c56e872715da0a0420182790a4e04dc21283b1014e2caa212c85110960ccc013843b084a132c14d4425803a03d43048425003910ee07a801d084e0a6c25a958518260b12213cf2f003a03d4212c7f903521f1c26e44038666517c24c87048537456c35142818666009c00b827b08062bb456e8e8b123a057409b83db1942212c140829a88070ccc13d801d0a6e206c42580f50c120ccc00e827b0a6e206c42580f50ff2009c0d487c70d050eb602e8ea100390ea64f289e7187a271218cc4430882149a140c93d230906f60bb8a1502e701840ad942282d706ec15e8ea6823711844e84105a76e03d2054c2071659009e199802700ae00240b580a9037a27a2054c10502360ccc0548d8902e60dcc488423ba4f202aa0dec057003a3a5c7794105823606f4013816b066602a46c48173003a015c3f9823b06e6041211dc0570fe608ec22a8d1c84771b6455b8104823706f4013805702d6115419980a91b1200240b9801d0fe6001c1bf8281020a046c36c8a531d0608ea082c00913d22b5c52986d902090a060de802700ae0ccc0548009149e007402b800914aa229407a416b866605ac0548d89037a009c02b800902e628ac1bc92c30502016c23c832885030ccc0b580a91b12009c02b800914560de45dd82812c3e125c24c8ecf085206f42128b591f8a1bf477d85170c5e14fa140c02700ae0024515837917760ccc054801d0fe6001c482935107721ce2054c02700ae002419980a9145610a448a84c502e102a622a802700ae06f407a800906663a5c0548027037a05cc19981af835e015a0dec02700ae002419986551d2e28ac004801d0fe6001c69d880b0b5a27a20b5c02700ae0446199800914ae3bfc00e40a99b9e27a2013c675004e081c22c80a502e60ccc05495e71b1204441998c7701ea18f424440a98cea009c1038459066605ac05480f51e5e12220b5c0270cea0ccc028816b0223212c21f884302220ea4842416b880603d2088c84b0eed01461998d88804f0ccc33a8111004e36240288333003a05ac202843f01ea2ddc162416b814a0ccc6cf80f51e5e4e840b58281037a0cda140c173066608740408279067a0ce40dec37f0e9245920b5cd990039014619986751b12009c14081730e7e05ac10e8051067e0cdc1bf85bd0a2a02aca92927880a30ccc028416b8876109a028c405087e03d47978834804f0a04088867502d6014401380f480a31d7c0284027ab0a0ccc6c48319014a05cc00e88251e5e18bc1628027037a0dfc1bec5dd116906f62468338804f083c412801d0c8a15344f38d47004e06f4068957e858b2984527859f058905ae19986751b120a0400e8405087a10fc4ce80f51e5e1d8477c8f430d460cbc37e8705092e1f9c56e8aed10260eb4053816b03222ddc2cf8fbf147d0a0608883330cea02940b9801d06fa3624025865b07b619bc1bf869f087a10ec21f803501ea18bc3b0848d0d12164c0b182808d3f0f6c19b86950d3a1a22337c67502220df432d83db2b0a0ccc0528173003a349c33784d501ea1a54344869d11be009a34acee70b251a269688aed160e1bf233fc4970d3e02ac19f466f86660074202843f165d196e0b9804b0666362418c80a5003a212c3ef87dd01ea18bc2468339080a10f443c8b771a4d1236ac280ab092e126424680ef11a62d6419a86fd15d21cb4a4f448d81a2009c693437d822205cc37241118cea02940b983331b120a1c08887270fbe1b6402d833b01561264249800e82e712340ff8e770cde196c19980f50cea3cbcac2817301a200742ee8d07004e28fa0b9c01d0ff20df40b983388ceb0294605466f90960f6c054465b9cee2954199801d01ea1fe425e8bd8891b015c004848d14a61c64199801d0fe61be2246c05700122b0c5158333003a1fcc003873900120ee41e8848d13d1100e00480570c7a029400e840308a618d432d903f0039196e6e089b88807081c00e8b2d080518f605286d91af2302c3bd46398bba046218cc851063105060a083ae8153212c05443a3a59e0e8c1328609003a0ccc2a98986874716044258a3685ab252c1a18465008a0f344b9429180b2288a132c0f51525072e132892b10ea1c4c13181cb05aa0a42132c40904ca0e8a274c4ed09d225da310cbc10c9d027619d8c1b2385026604e80988c1b43145538c148ba70dc48628aa7298d170e21781ec8b534684315459b909a46845d885c68b17) (ReplayFast.packedGroup 6 0xbac4b34117804211543e7806904ca044400080270352295c52981171096233c30e411780ba000452b8007003a116467180568223087c53c403d828200041038111007a00840138117029e002402b80a5072a332c425814a829f273c52991031455045e199801d000e000422c811700ae00246718a56822f04440138021000211640528007007a050410393ab0352052c1148af9022e2714b948e6113dd052e199801d0042044401e86e10282000401381a901ea18245fe876e828300f40008141008e0f8c42881a48283044401e802100ae00241948a55139e294c23b95468223044401e8a530042295451e86b30002081c08ed5f508d104460038021000200f49d58459004e06a40048057014a044454189f3022f1f2c68041118002081c01e80210222598c53c41118012015c0ff80a50666007401e8027035204444259119103e0ee431a801d1a821892088c333003a029e80880f4807b05ec01e8333003a00840008459004e081c053800900ae450440c80f52822101441b40a78042000401385ff035100f6053803d06660074010800108b2009c0d48207019e02940b082eb15ce001c081903f22ad033e5fb80571d2e002418440a78666001c010800108b2009c248915300ae00244f48a2b07a21ce201ec0cf0b7233cc0538057014a045c3988519007a206a067c11100c6033c08bc6990b7233cc00380210002116401381a9074e0474547802115ce00041038459004e06a408b812b800e0ea461e82eb1c7e291a08ec001040e33cc199801d0042009c0d487cf1396275c6f78265109614540c986ad0e0e200a088c5b919e60ccc0038663004e06a406780a516de3afc05186810cf632140dc81bf0d5a050402583b921fe0d0408e811112e2271208ec00108b2009c0d48af91f850446010802703520b6c69289f104521cd407a410394aa4e649ba40cf80ae029e2dc8cf30012273c51e80210012295436080012732009c5fc81a880a31914324854d061d0086010800900ae029c861884b2b0a07bc301805103fe233c73d8beb103e206c1a083b90e0e002402b80a50666001c0008027035200742ee904b12aa033c4d489b905d615843328302819f00742ee895509be26a44dc86532d0a15844a3866a80a3029c010800900ae212c0f7860321865614028899100020294199801d000e009c0d480b5034a0fb486980cf1832012c5df85dd193a02bc081812b02521f8c07487cd0ade12d41de41038bba180c0688d7101d338ac53040cfa1a60e5408180cf121a1fa2053c0210012015c05283330002029c42883e3034a1b64a4487ed02e1029e01381a901ea1f1c199801d0002116494b4069800211641038027086e06a2010c333003a009c0d480211456199c000806900ae008405280272186212c05395e7016b188c1ca9218814f009c0d4806900ae430c52787cd109656141998c7717d63a642b9406980020442010c021014e01a407a40a7885e213c96e40698002081c1998459004e06a43e380b48043009c0d48a4f0f9a0ccc0008a57004211dc07a84bb197100860138ac3139e000452b89e90116453c52940018002015c00480211586273c05380e914a601a4aa340e9814e047407a874901d1047601381a9014e1a14000805700120084561892904de0a32074c00100ae002401380a703521f2c199801d0fe602d625e882c814f000402b800900422b0c19980270352295405a80f50f8e12f405386d924a2492c36c8dab1dd60ffc93f8704814f000402b800914aa008405380b58ebe1eaa053c00100ae0024529802700422b0c07480b50666273c0d4806913d20d1417595b3003a3a5c07a8d2907ae029a074c0210002015c199801d000e24a407a8719116d029e52788ff147a561405384210846053a053c7cd0fe620c2034c00100ae00240108ac306660f7475894ed16f20ed41d788f92e6e056400a818501890086000805700120ccc01080a701d201a452a875f1c0e028c6208b13023a1f6c964406981d2000402b8009014e0ccc00e80270d0a01a482140e98002015c0048a2b066600743f98e970295030e51589e9068603a41a880991d12030c44580e4814f000402b800914560ccc00e87f31d2e029c0a5cd3b13d1029e000805706663a5c00e87f3000e3134000805700120ccc05a80270352293c4aa89b307163624a548313018a124c24c80210002015c19985fb003a001c750870729ce1bf40338765012a147a010c00100ae00245158333003a009c33381a88003000414080a28003000475f8333003a009c0d4814b0042176c1ed884b01ea1fe45ca806d8bba28aa010c14b0666000475f801d004e00840ff882107b64b4442580f51cba1fe403684dd0e7e1bf436e87f909ee13cc03684cf1d2100860a580011d7e0ccc01381a90042029c42584891fce159a053c14b0666007401381a901ea2ff4199801d01ea1fe40138e5d0042000475f8281145628b4519859111da304c03684b50e7e0a6a010c14b0666000475f80a5003a009c01089e913d64d544f34021814e212c40e81930772141c010414b8666180c7978adf1096100c42240218352029c4258287004228ac5298673139d029e342842680431a1400e82870dc2109c0d487cb0042242c5188a6113aa16440fd968522c602dc2028411081e347c4598f7b127d00860d486510042)) (q (ReplayFast.packedGroup 6 0x27406a8daf1686340c425803c80d700c4002801d02ae17740c68bf700d608065148d8d146101ae018818d000a007404e823b02ae001c100806a8477189400e42018352000402c82f310020d3405281ff8f96388c3d24157831a00c4002809d035200743e78a2b136628f46f7826502ae4c6a06ac05701aa00245ba41dd8c1203d204ec373000201640188005003a2004003818d013a033c0ab81cb1096350c02b41cb8fd2165c2de41578bb63bbc74b40cf800a007407a81cb02ad02761b98031000a06344bc8687013a41ec0678daf0475072e304837c82af001400e80f50c12000402c88010396055c08c41cb94aa28ac3e1852a835f001c00081ff00b100f607a800119ba24e401e418d800e06bc02e81cb1096345414392852b0a176c9ea818d04fa3ea4338418d835e072c425838b0fce1ab468a958500ba0a1c01892fd0002007411482c51c121f2447d8a43040232cc26184c103ba06346cf893d130206a42b989270529077647d87c910960b9442081a9127a05b42b9815f01be25fa0c6c05f031a20fc0ee8034840306bc02e884b050e00c497e8d150716000439f88c7195e2e0402f8afd03bb112429a8b8f0c19072e003800100b201740ff41af8002016407a87fb0062001400e860900f23cda028c051003901e60188005003a21c4028d3a101ea18240008248806300040d7803100a23454229884b0aa606a407a801d0f8e18247b74051835e00c403c82071b5e014203cc0310fb601e2054c01d0c120004a134079806206bc000805900f2345422980a880f306bc000805903ba116402382591832096c0d283b9218a141c44b807903964c241008047003a49044dc93171379072e00e860b0c0e17742f18f190b8a23fc4e781cb14ad096e023801d00020164425889703eb07d407a425988c600c2054c84b015206a20eec031035e01465fb8553003a077442580f50c1201420eec0310aa60074b4180f5032e182445a4079983201e41d0854d0f1a502c3848d3e8153376407a4031835e02a400087cf145a00c40ee826510960574103811a83bb02a401889d1145a000402c840d03ba44a44da41dd84b200c405481af145a27445688a3f00020b6c08d8c890e7e081c3838c310dfe2de40ee8c911b1214a48624259800201640548a2d081a06bc01889d12782240c0d4825b0b9a28fc0038a4f2b0a30f4103874f186224ac53084a71bf624ec2b04031815246c436e85bd00620b14602801c835f02a402b8009149e096436e804b0502107c26b82590dba0a042a981ae8503096436e805700120004951425980ae00240008059177a52ec5de91e509ae215206ac0570012000402c9539128102a60008059000e035405481ff80ae3a5c00492e2815315a4054939501aa007413e8051916a177402840a98ad2035400e80010f9e02a43e287cd04ca06a44258f9d17d6188c0ae86ad040e096444b40a981aa00740548a291ea228aa054c5690152188c5f580d5003a07fc60c820704b3300c10fcf5104030e8487a41ff815209f4000805902ba07be29580f4815309f40008059109603d46f2884b01ea15a406a801d1b1202a40eece77071600042ef8dc30192031456e849921825d041fc8c9081ab15a4000805d03ba07bc0ff8201008e4a1c73b8c1101aa012c3ee96b113010806003800100b2015c42a80090c4628ac6278a5283ff017407a81fb8f8a000402c827d1bc907be02e81dd01ea1f1413e800100b244ec6f241dd81ea1f1413e800100b20dcc6f2419396a203d20bdcd6f003905e62a0853b096621220b7ccd503510576b418fcc82b3571c07a414f9c9a03d20a5c84b050d0506831805682570eec7f8411580023d5a082d03f1455039e51580051fd2007206bc37310961fa42bf809c814b012c05280e701ae27c2073c9d71466000402c83bb06ae3fc46da84c71375035e0528a4513ae28cc025841f06e626ec2ab8363033616cc01f8114814b275c519800100b21f3cabe80a504ca087c37282db000201647e88f8913e22ef44dd40a593ae28cc00080592afa0b6c8408f8913e226ec15786e5177901a6004800100b2001c51580051d8e2dc201ec00100b206a4179911d01ce40ac59240278002212c0ee40218402080c35c87cb01a6035c4af8d2e800300f40138057018e01a4010800108b20292013c069020a009c010803d271e000422c80471322206410380f51e5e35f2034c105004e01a40108001146a38ec519410580d2008401e800128ea07fc5618ca1076502960528104822f06e42b64111917e0aa2052c03d00420004427842f260101a60348663000204ac0658141003a02948fe8056814b0294034866300020504103811108b2009c0d491e11692045c4f3414180d2000410381110042384c01e87090d5e0a62095c001004201a47098663004e00f49c78459035204ac9ff80a51e765ca2095c001040e04440348e610256015c0bc88cd059d04ae00080690222009c0d48e610cc6116405289c5161a045e175850482230084034800115061c2452286c5004200041038bfe80d31f3c034826508aa00f4010800108b2009c0d480070222045c0048057014a04ac9d58a611aae5cc2095c00900ae0294013803d000200849d38405178a1484425820708aa11640d488cf11a204ac0048057014a009c01e81a9086627444e288e70b22) (q (ReplayFast.packedGroup 6 0xa1c08a82070e0e2004003880315f1013e0058685008e00c402780a5109601ac66586e5072a16e428a406b814a013c035800b0d0a001400e8bf701c228ac036820081c300c4000804700b2002c34280050c3e0072052c00100161a14002803100ae55646a5406b90964462027c00100b2002c3428005003a2004023806a801700c4005800514aa459400e85dd0452077408c400b800e00c4005804f0b7203f402e801d014a1b640ce85151c92015c3af80e1051d03f602381a9006200040a78058814b002c05296831096039e02b80c38012038451540a580ba0074018800101ce0292027c0310016011c0b080010352016402784070c59022627a8c5a809f00c4005804702c206a451589af13960024629805714623f0c044400b800e00c4000804700b2013c66e80c300ae12441418bf72e3a5d4c00589e5145226bc2538c5c8017000402c8031008e06a402780f519ba030c02b82832ea61244b8e87fb01fa23ac4f389a926362e542f685e9001503f600080590062011c02780f519ba030c02b82832ea61244b8e86dd1cbe26c402381a90f8e000402c91371c723a42061c047035203d43e3800100b21fec66e856900623874004955913d228ac1a18d6120ea030a027c047009e03f414180d481fb017401880010922039e4258f5881c3011c0d4800100b2101c018800913d22bec4e740cf90825a2c31540cb803a017413240898a0600742ee86d900624ba42ee803104aa000402c82e917ee03f2023c0470062302a023c08904a6011c1bf8089000a00c4004805701964e84106822910961f243f381150d5a28fc383854d128a3e144c982871bf1032e0448047000201640658a33097e08a40f740cb8012015c0448005003a17740658a3f0b4a15346c68a61019e264c4258f2f1a0d033e0008059145a002402b80070062026c4e8884b05b60a1c08a82070d35032e00480570112001400e85dd0002016407382ed000e00c43e7827d0b224d54514918b2ace0994425811511f61c1c065828714860aac460922f176a0f0a065ca470cb22c62023c00100b20224002804701ea4e847979566808f022400280e7008e032c4c9884b035d032e0448005003a039c0658105135d032e07380070002016406589b5149e0d6408140cb800201640738089000a007440082ed000e032c52a82371f61032e0738089000a00742ee8d470c49011e0008059000a007401880cb0bba033c6678d47008d033e065800900ae212c0008059000a00742ee8287274e101431680e0819728ac4d980cb139d02260448a4f04fa22d404480e70002046c0678beb0c46273c529914f11e6295a08dc089149e09f4515800100b203d47d9852a8113001c08d837f023a39dc07a803100020164044809a823b002402b80310002017400e884b02ba1f9c5f58623040e5cac356821f112d046e2de84f10b7a002402b80310002046c02e801d109605742ee8b352e563d44705411b800e00c4000805901ea026c5c987c52de1040e17689b526c228b207ec3bb05da001c2b082051fca0c0a073c03101af27a44f580d700ba00742ee8d7b13cd035e0188e9d13d62794000805901fa03d2067c00100b2017400e884b0281032e000812b00b101464e88ee114c9011e4d38633137100f6789880e806300f40238031000a007402885dd1d2e295452b80cb1a2a212c05340cb947a01e6ac28a4f18ee3382028c031000a011c03c8bbd11564f5400480571096014203cc03d00621ab403c80cb00ae00249ec40cb806201e40028007007a011c1c584590002016406582cb025a1a4c51f958504fa36247db91c2819700c403c86e50d5a001400e803d040e011c06580d7019e3454096884b035203d4285810281af011c0188229055e03d2067c031000a4f540658079003a00f410393550235032e0188005003a011c3e78a331456039c9aa82651f8e28b203cc6ad0dbe01e401e8031000a007405282070002016444b81f50062001400e8047007a212c1148d1527aa4d54532977914c101e601e80470062001400e80a5000e081c51e8a29074201e44258d15178a561451f852104fa230489e815480f300c4002801d008e000402c80f500f219b40b740a5800e399402b4047814a00f402380cb003a00c4103811d01ae181c30580cf0bba3c642f18a55147a295c47f86b30a91033e018803d008e047498480a5007a011c065803117ee047406b8603000e033c9d582070012015c4258adf2326329c0d296c505921ab4656860f037e06341d08d8d263626e20c6cc650cd6290a08eca33145228ac51a8a310e12251206bc0a50062011c067803d01962fdc06b884b194e1ab400e8207023a176c2ee881b2bea448a08ec03d040e011c5fb80a50062033c06580d71096329c356811d031a341c1d0418d98ca342c4d840d780ae3a5c004820e808f02941c480490dbe4ff4109404380863da402380568153017400e40a5814a015c004803d00622b9c9ec40a5807a1164018800100b202a40d4893905e6035c01380a5000e39fc000805905e6101c7138047003a273c92a89a681af000405481a9007a081c22c8e6b01e902a601e8207008e00c40c68ba70b7a035c05280f50f8602a20c6c84b01ea02a43e180a51cb1055e2ee8d0a813b000402c81a905e620040ff406b81ea3374a088b5c807b01ac0c680490062) (ReplayFast.packedGroup 6 0x15c00489e9004e3b040e340278042002c0008059233a01e40d4802700ae00244f489cf068a011c59086d90112022a013c07903520084005919d0076166c045860301320e4404995e7004e16da049c00b0042166c01d8079233a213c02e875f09aa2e040498d1315f9026600580210b36468401d8079233a213c02e8dd30b7a026421c809315fa14e466c800b0042166c427803b233a46840278dd30b7a026421c8afd0a7204cc03c805d0126022c0008e1d03520074003806b1a1e579c2ee973101d10266005884f1b3e021c0d0908480f3002c427805d00420de421a921909aa026402b803b00f10266003806b100a31ea043c467090501e60058b41086a166c6cf869d0aa1010e000815900b100f61238822807716a42cd4021800a002c3e7801d008601e401d80210c12099485481708077010c03c800b0b1e2fdc01d8b99215202d201dc00b0b1e2fdc1c88b531d2e015c02189e900f200ec49483288077000402c83c7000e01ac01e4021808627a403c8007001601ac0008059010e008402b8e97078e00ec494803c8077010c03d8056804301e4027800b10a20e9c4d980210b923e2a010ca55003a295c053803b040e295c03c800b074e26cc02795f510a2295452986b3046e23fc00384a103521f2c68c89cf071e0084697804f0d66136c3344021868e1f2c02786b300020164176800b1c6e1e2401082cd064e044c2028f52810f010c4f4807914aa002c04c809d00ae214476f8087016a128405240b5808600040ea40a5939e2b9c1038a55223e06a204ec04f0016000402c807b125242a45e98e471981026600080592732021c02b8e971895021e043800a80f3295403c804e810f214414340438012015c043800b10a2001c02180990f3a027449490a9094206940d483b90f9608ec68d89f0813b002402b800b10a24e3c1bc8435168235cc25081cb0aa20efc3728243025d0266021808700160264494804f0b4a00742ee8e2b14490266043800b0012015c428800700d600042508c008087013c2a6800900ae021c0058851000e00740008bd31a0612840d48e1d0132027402180a500160e44003804f009616942ee84d30aca02bc323819123fd02960d4800700d6455c87184d2813b002402b800b010e2f4c4288d03000e007400084a11c3a01ac0d492430bba42a46a391568133002402b800b010e2f4c4288d03094206a49c787cb21524592043c01d0bba013c28580f480d3341c027c00b0002016451e800900ae04ec00e804f01ea19b40348b01148901a6000805900d2279c51e800900ae013c07a800b0276007442880071e4e026c3e28a3f1f32320a034c00b147a002402b813b10a2479c1f98069148a3f3c36e8083849a0692034c00b147a002402b804f01ea04ec00e866d00021f0c49b404f801628f4004805710a2020c494804f070a0f6434b92190b09013e0058083125228f400480691362000402c804f05e60c6c02b813b10a2001c03589e70be60d1c18283b9034a2f4c04382ca810701a44d8804f147a002402b800b027628fc09a90e280d328f400480570016214409d800121522b24356806908722bf404c94890dba166c2438083177d026600590a9147e000402c804f05e60c6c003806b148a44245218bd304de0b2a034ca3d0012015c00590a92b0a0e44564813b003a177442880071b3e211429e90851c860684241829d049e2bfc094404f947a002402b800b08aa06a47ec84351ae6367c29e804f215201467218338809f002c51e800900ae06a459c843508aa3f6442881cb0b7a4b7425040438002016417980430015011e000805700121752021c60318b2010a013c31b2b52014487180268087002c035860305be166c71f84be80630174466801c804f269c8a789b88017010c0058a2d004e26bc2ce80470352036c3e68923000201643e78cd504ca01740bd40278016010c51680470352000402c8193008628a402e8043004e00c40d7884b17d65dd408a8a33145647b4518404380161f3c0218265009e01a4083809900ae00245274069809e00c4005800100b2011c0d484071c35013e023827d013a2a8c04e800100b2011c0d4840700d20d0c3e68b9b0f9e010c13280311c3a01ac05280070f4a1a2c02740a5808e06a43e6827d004e00c40008e1d00d615bc2c785910b3233cc11b8b490f4902760008059008e06a4203806906861f345cd81f104fa009c36e86a7096a3f742b74099801626d4018800b00ba009c4258beb2eea045451f8a4f182e298411a87071bd5010e03480470352000402c83bb080e002c04e80431d1226d2021c0a50c2a184c04e80470352000402c840700d20d0c3e380311c3a010c1dd953f0132041c4979136814b011c0d480011225010e02180470352000402c800b16a22982021c0470352000402c8cd5001620940138f2f0032010a04ec04703f501ae00080590f9e20043fd80ca80d300c400580d6804f01a400380fd004e013a034c00701fa030c02b884b0016011c01880b5000e03f402e800b008e00c4000884b022a18ec173404f8016011c0d484bf0911009e00380fd00ba0074023868501ce027402e800b008e052c013400b808e06a4018800100b2001c00587cb009e01a404d404f809e011c36f849116f60352034c04f00161a14002801d0062000402381a900b22b9c03480571096))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa023c005039e30fc005893d088600f4ad080eb01ee00dc080403d800a073c61f800b127a060c09f8001000a30fc0058765039e00743f9875f127a110c00c8a7f0c6e46f46778a8715221adc34081b703be0cfc4904019800200f4002801d0fe630fc005875f150e2a4435b81cf127a110c3c980190dee0ebc9b983b7030e011c507804300b2127200cc03d0031010e0008043152100f60008663000a00743f98c3f00161d7c5438a910d6e1cfc3cc855a8033001461f81cf001624f4221804f00323a2c0f040198002013c01e8005039e00743f98c3f00161d7c543893d08862a4400c8047141e010e1a7834914720f744fb4019809e00f4002801d0fe630fc005875f150e24f400c8057030e0164b11804280b300040028c3f001600743f9875f150e2a442c6858f023d015e00281cf187e002c49e84432b42025c0518001000a00743f98c3f00161d7c5438a910d6e24f40b6873f12361e6402b8a68807b000400281cf003a1fcc61f800b0ebe2a1c548893d26e6060c13d803d01d603dc4e08b4714d1015e0af897e809f00140e784990e06013c1d5803d0002001400e87f3187e002c3af8a87152200e635b80388033001400e87f3187e002c3af8a87039e24f42218a0f008e001461f801d0fe6283c005893d01f6006201ec001000a00743f98c3f00161d7c5438a910d6e073c39f8799068200f45079121012100f6000803d1521013e002801d0fe630fc005875f150e073c49e84430762060c2aa80472c460232023c0010e7e138454840438002001400e87f30cc630fc005875f150e2a4435b873f0f324f3a01fc6ff00ee1bf201ec34f069228e45af89f68033000400e87f315221e4c5cb87d48017002c0518001000a073c01e8019003a1fcc5348a39152230fc9888a0f069e23c44064019807a00140e780190dfe09e437e8c3f0a6a18ac3188443004d00f600281cf00321bfc13c8c3f007a18ac01f403d8002001400e87f3187e073c00c86fd0dfe09e40058077007a283c5af89f71522170c9788a86807f0004002801d0fe62a440e78c3f00321bfc00586fd00ee2d7c4fb8279007a283c1a48793060100f6217831b2622436c5c39039239500660008005003a1fcc54881cf187e006431b803d0b86180c5258e971a5500f6002801d0fe600f40008a910d9e292a01ec001000a00743f9801920ca2a4451c899700731e4ca40402780024d1a010c00110b2135200cc001000a00743f98a7f15222e74525400b800a073c13d8c41001624745758c9b000a005c0e7827b28be2c4c61f8f61085e002c48e801d0fe6310428991b913ee28e4299840517c6283c3cc863721a23362005c001000a00743f981cf187e2f8c5078a911ec210bc51c834f1626005c13d945f0a6611046208793001618dc56988af13b9002e0028c9b03090016005805d021200140a28019045e175c8de401980ba006400082650fde2a4200cc5530b82006436180210fde5062010c5c1003201743618122800b002c00b8004803329fc3f783e4801701740848aef00ba0084005810900320f9c3d48f0e8043002c02e810925aa13e45898f0e8033002c02e810900323c3c58995a109fa5822005c05d0212002c27c84fd0df61bd41db83b527ee10ac8dc8035087a006600093cd00ba154c28487ef0896099452e8a6b07de28ea005c05d0212002c2ec8f0f04f61c0c8d5891c8017017408488db1e1d00261b389c2800b0174084855902890006013800b00420e1402780010276479c65583f3074e0074356858f0012006479780390dba001462286510c71001600580010276009c1d380091e5e00640028f1900d100e6005802100020fcc428813b000a020a00cc00901ea009c005802100020e9c09d8005009e294c52790dd14aa3c9c126916e8013002c010800107e6479c428813b000a009c1c284870b26068c08883868003013c3e7805700120064527800104ca01749cf801c8003015c0048019149e013c0028a530e3223fc003806b00020164700874f007230cc4e782d71d76070c1e58b8a8073015c002800906d6294a00cc057000a0024529871900d6154c5704005804e00840058001007a015c004803f109e03d400c8bbd00721b6400280d9092900660058027007a015c004803f109e03d4afa9585149e01d400e801922dd00fe02b8009004e002c0108385009e345490c8127149d00f60058021070a4c7a013c00b00420e14013800900ae479c1f9803d062219dc61a403d80160084013800900ae32ac2de803d12521a5a01ec00b004e002402b813b007a3c6411f8068807b008400580270012015c8f380f5027600740278cab0b7a1ab41f9885117ee0e1462286510c1217740cb8118804f001c010800b0f9e009c132805d003a534c1ec85bd1252295c453805700761612013c0210016000401380570276479c0bf8494804f20945fb807b000a154c412800b00420e14035800100b2031c7d985bd19aa20c48d8819d0eda06a2010c0070042013c005800100b2009c07a804702762144793801d00860e9c04d87c703520de45a092190d5a3fa44f489cf14a626ccad9835d007e1e742d7823906061c1c16683b90079010e005804710a20084a44813b004e0074793800700860b12023c02701ea001c010800100b2015c00489e9008e56147d9807b1baa45fc60240478002) (ReplayFast.packedGroup 6 0x2ed20b5d65d011905869b8808282bb2694052415ba0760a420acd67100fd0556a1c808a829f53a403a414ba7a6020a0a2d45704c903b607680b4828323940024135826a0d6c3d68289145104ee2ec801c826b279c09a89eb1d3a2a6c4f2836713523dd409482890f26489c09d89f90a5a3384b32413b9eea04a46ef873f072e41aa09ac9e506ce26a47ba8485025104ce03b82210115045603b80b50d760452097c0f31c5104b6adc8c6c80030004376412b8002263a094c0012799049e0008984824700044c3400d80020032059c0010165047e00088fc823b00043804029800200a208dc0012a2504660008f4a822b00046e64113800222c2088c00118450436000974c821300047124105800211aa081c0012bed040600095b081ff0004b0240fd8002501a07dc001278d03de00093a281eb0004a1640eb800250a2074c001299d039e000949881c300049be40dd80024f4206dc0012735036600092d881af00044d040d58002409a065c0010b75031e000839a818700041ce40b58002276a053c001122d02960008a36813f000442b409d80022a2a04cc0010731025e0008a0c81270004429408d80022a42045c001149102260008a668107000452c407f800227d203dc001137d01e600086e680ef00045424075800229f2035c0010dd1017e0008a9e80bb105c8c3887e80b315cc04f87a480af0434351404f8c5620f475a404794621b24514403d80024bdc506889b146d009e0008a4914b2251453e4019800e0372009c0051015002e21f805d001601f4009833f27ae0afc1d78059076d004e0058081087e017419e82750146002c02e8081087e0cf4161805e801710fc01383b10772002c02b805d087e004c01e816b01220d04027800b003200d407d8d8880334b1c00c402780ba10fc009803d02d602441a08047009e06e40c19403258e00040058acb00ba00749fd802680af00047a4404f800210fc64a837b1e3e1ddc02e816b184a216201ec17700ae1062009c43f00ba0cfc0098211041205dc62880ad02e60052013c001159600141968a908027000421f833906820cfc0058013043a3a9c1dc8f490033000456593fa802710fc19c834100ba395c0518571000201d4548400b887e00f419f800b1d4e36b45db82bf1da2045c34084930159002e21f803d067e002c0dd82bf075605da005c00700261c1c1dc800b000a2022009c03d009e004c21f8339067e1a7401390da8027000401e843f009e47e41db8339067e01746288013043a020400c404f887e0edc0ad803d067e01740358211041231440274075800201e2035c43f076e00f419f807500ee01ac628905b0c624c42035c43f007a0ce472b806b0cf901e66db8a8a80ef10fc02e807f0102004c10e87691fde4c4203ac43f076e0cfc02e8077002601d404090ad043901de9a08c5080eb000421f833900330064953406b861a095a02fc05f262100f621f805d007a0af41d7403d807a10fc02e805705864c442c3805e80d3124c340405782ee09fc0308a14807b10fc02e804704ea00f2023d373002500f6000805d087e05ac0488341001600f43bb804701e62164268940d00ae000478e8b8880af00046d38a8a808f000421f805d02d60244005803d26221ddc02b958527a2011a02bc001265221640c18b84808f017421f816b01220d040688b890002299c4c38572807b000402e843f02d602441a08005031618ac07f837706e212947b3960e8017000421f805d003a2a44012800b007a4c44023801304ea06ec3158a19067d011e21f8047067e30ac21f8047067e002c02e8057057e0ebc02cc15b009d015e21f8047067200f486d8057075e009e23a802680af002c02e827f00c2013e00a80ac808f10fc02e81bd087e0174040833d057e02441a080011522357c52d403d801610fc01e8047009e32ec0bb404f80ba2854030815b1c9e36b2023c0010e7e2a4421f833f03e2416c3b48401150d00f6005843f00ba004c0dd803d067d004e1d78013076d00f6000805d087e05ac048800b26522a1c16180350a7a1ddc01e804701fe0ddc42c404780022a4435b80f30b69010e0008858807b0004548805d087e05ac048834106de5034560400b887e017403f807d0016062c0c180ef01f64c444cd801702d60244b62803d099e4dba01ec00106822a4453489c10b464d2c4ee400b887e0cfc00593111786061c90a400b887e0cfcb6286a1157e4d0400589dc803311d442c400b80022a44368800128322a42002c005061601749c3400580021e7c3cc8005003a30fc0e787f31522002c39f893d0ebe110c54386b7003223640008005003a1fcc61f800b127a1d7c00c8a91150e034407d8a692562292a01cc2410496024200cc001007a001400e87f3187e002c3af81cf127a110c00c8a7f0c6e2a1c5488793141e010c01c83b1075e04dc1398067095a1a040f2856b13b900e60008005003a1fcc5488a0f13ee0d2461f800b0ebe00e454340438002001400e87f3141e00f400b8c3f00161d7c0e78a8715221adc3c980430146195a01ec005003a1fcc61f800b0ebe073c49e8443003229fc31b8767007a56840238057141e028c0274057867e0ce410e8245047a19f2027c001000a00743f98a69039e30fc005893d088600f4ad080970ebe2a1c54886b702da1cfc48d879f0f321a443478e8f0406)) (q (ReplayFast.packedGroup 6 0x1ec03180a5024601660ab80828047020c11781e3027201640118063013a03040c64199981a0664148418d8f3a45e413240c1811a099405280750e0e10142068101255a0a440799315067e027c06d881d07d64b4464985190d01016609c80230f3a078c03a8707011a016403f82ed05d60a4404b843f01e64ab40c6833f03e2045202cc059023a01761b880cc80b302a45ef855500b2032406281ff0a324b9a02cc3e91609008e03180a50f3a1e8c3cb87a103c601d438380890246017404680c100fe074c13280a90bba15942b0856f0ae60164057849b0a1a2c7c06892e70406025c08e82f5063a0c7c1f480230a86136426d8cd30169080e1b8804d0ae9074e02e80c100fe078c0318825011a01d40e98123014a1e74295829083a7027c60640c18246022403180a5013a029c8c580c1033b1c3c386887281830bc4177809d014e216c09180890f3a0304054807c81831e743cb85dd163e158203ec1231972099202ec1230112018c05287970f42027405387170e2a1ad44c58867111a01741e890f280bb17ac3cb86b5020e017404b82f70182159202ed0ef052220143ce87a1013a002c1328e010eaa0172031c1e300ea074c031807d04a905d6117808280fb047414882ed00fe0ddc04183f32e5e138c05781df056e080cac281c30f2e3272031c1d303c601d43838175012e0bac03f90af07ba0e0c4c1865d056e018c12a8eaf104201f4124818482eb074c04e8915024605d405482650f3a32e20bac1d3122a05d40ce8265134609320bac0830bba074c48a95850246022418d81070f3a1e8c3cb87a10016099402c8573230e14940ba852283a7074c04b82eb00fe0474383825b17be095212dc07b03a6025c0f18075023a0bac03f83dd0e0e096c5938265134609bc59680892e6a2c1213ac1672c9109be00e81c32c92483a12dc08303f606f412b4259996a022212bc0890246438a0e9c1d304ab04e4046425382463442127d0090105074e38381d305220bb403f836d07e620842ed808317ee5aba0e9c3e3103a213413289a3049a0f8c41081d311c109363ce87a11b29078e33181e2849707440334185876a319c08b407d80fa045c0c24249802a0742123c3e923922df4b9b8313062e0dbc5bc4245880a10349379315014a0db45ad91610abd090e0e6900f011508ee2ee823a848340fc03d423f903a206c0e88b56847b029472f863300f6121405a423b9c56022a11cc7f70f4908de89b80a4846b06f40914199814a0bb403f879d103a431440d87f503a106560cc819512e508be2d2808a8433351c03d40cba4be4f9a026c0cb041a013410c84350e0e08bc51a82350f7a27645238365119508d610c84fb15364dec53d422f841a01340658219004a29dc3b480a90e1208bc5d68397074203442d88d6f0ac62982117c0cb043229dc3b484b30453561410dd25f0af5086653b8769015212cc0f7c08b034b020c0918fd68197013406581a503c702743848074834b032c106818d24de03de54d8c190af5032e106818d01961c1c05481f52b0a03dc2e9837113020ce4994961f0ea6212424c80690d5a3cf484f85db0af6041207bc18d2b0a02a400380f71092180c78f833906821f5403d8083184e022a07bc20d0e0e032c0c680a903ea03dc3b58769006a1a7419b833f068200dc034830d1042176c2bb8105811235ec04540f78cf6124c60e80ab1042480c19c40cb809a083408280cb108a210c0c68769210a390c4c08339272a0d0400380f681971c1c21a8a77088e1da45d98bb10a724ffc3de8d13034a012c065832f066a21e2082c105086a010a0d2cbf70d561a8c10886ad000e06949f38138820b04140c6c541215a49dc9a08034820b0834026818d042e086438380a927fe07bc41c8043020a07ec5e580ab1c863c7c70a80690a5e427c0f141ef831a085c42487690d3a416c3468493006e2f2c021418d866e0dc493781a5066e0d04937857102731c2c04e404d8e0e08343af86ff009a495c222877d04ee19fa026c7070ace1d7c02690db087e00fc5be8104809b1d7c37f8567015223cc082818d0932086c53b813903de0134a84421b8ebe1bfc2b38535267213cc6d18e691ffe018463e4105808604145e5862b2395005e1ff821b0dfe1c1400b872d0a6a07ba10fc1350fa9084e0128c78841f028c2ae93e51d15083603f80070512279a06fc5dd004a197c330820d1ade22f406f885e841b3694584848a840f0bcc9c641c19c3a0f8c0e042059556025c1a580b481ef1f5407b419f8c0a067a101c017014500fe620803e83171da40c54183a42e060a0b9c84d02e508060308d6883ff17042fe40158b8200520fdc5c10bf507d62e08d8883df1704280401d8bf200720eec5d1003904f609e801c8287050c00e41d58bae00720e9c5cf003907462fb801c839f13f400e41cb89fe00720e3c4f90039070e787801c837b154c00e41bb900a001456b41b98f6620140028eda80272014009419f8bba067a0dbc6430c8106be40281d283531fe430d41758f8a05d20d3c435077d06960d3808c833b10d4205419781fa2b620c9cba100e906463e582c0831b1504264418b810211c200fc01f03a1061e1b88b60830b10b416e4183872e2b4a0bfcda900ed008e011894e82f710c492e417786da25220b9c3f3157105c616387be82df143c9ac416d8f6e) (q (ReplayFast.packedGroup 6 0x15e09481b904fa10bc02a8011024e095436d824900021d7c2b381ed0c56015a124c249037109f60dc8055011a01fc14883c7144e02a20ecc1d90416596a101c2e307be09cc15341b981f6051402a800503d201fc0118129040609f430a86130372052449541b980aa01fc0468005014e06e42f885ef04fd06e602a807f011a522c00280a7100e1c7c39081b910e909f6045854d011a001405381b90c9617bc13e827f9b0e21d213ec005047102163a880848473052476c80851059080e04681b9011a041c22a82030c2a184c42e875108422b12101c005020e11540fcc1491db220b43a7885c82ab1d840fc41138dfa071c03340558472052a008c011004707a444e802300fd0046008815502e900461018155029e09fc0aa808b0252049c0f482030022051407d854d0222041c383822300aa09f46328ed90e9e21fc43581132c6d09fe002808d21e2020a13ec0550291009e0468005100d00460aa80a90022009c046808b024656142a68072804f04a4426801101c202a4101815503d201fc175814f0e0e052c4a6809d0166009c03b40118152080c0aa81e900fe0bac0a78129029609f401d810300ee2534008809c84fb0014878808c84ef1ff4680427596a2022202ac7f70ff61fe404e829115ba0154137c13d123a070a0aac2032bbe0a240aa425b8fee1d5c41683a3052109563b5921684071c1c0f48129040608341a48235049307a41068349011a001c1d6423596de0fdc00642038492022c12481450e0e080c393948b046a0232126c123049718240de42359bfe17ac0414203849207a403f834701f6051409483410256268c0038203011a32e43838145116e092411a42038fee153403d80fb16de068c41787310e0e080c166878a84931c1c0f4834902aa1b3c2a682490e4e41a43c24249a9160a2211ccd9d02a9080e202841b08f64b5414841f9839e1bf20f9c1d90d01049630a8613104e20ac3c6828b055a04940f941e982aa0a9404b41e385f20d7c07641d3813a048c65c419d957e1b6ca27867a8333028c044411d998e01ea084c3710cb900de1f18e0d0521006e108801a80470d1c03d4001813a00dc03b87410e1a1c3c09c808d0cb2008c13280a90ffa000405387070106177403e808b0d721694084811d014a05c62a68b090c41047603b86b90106001c04e8741164e01fc0678097020634bc25c85651d1e007a067c84d1ae610d4067817119190426054808300f6042403d854d0152020c2ee88c30149042659380b9a07e01fa03ec0070211018e1b893fd030d00de03181e300ea008c1328139011a01f405c87070d0200dc054817903ea26540f48061054207fc41040b9815202e40bc81f48173126c05480a32b0a001c62a8082806f1b6c717839704222afc33d8769091e2c5453b8037067d01f6011826502720234031807f03c601d4000870700fa1b6c71780590cf60e4c3e0884d025202e424987070db619ec3e0884d095e30749bf40b98db619ec33e81bf00b202e44108c1d0a32062c03393e521c902e61dc8007060501f6031802304ca04e404681e300ea027404580b50152020c0ba807d0b02003401d8b570a3202060fa899480fb1c3438780a7014a1774369854d187a3e6c3a281950c9d018e011826503c601d405480830bba05d403180a30209018e04180070e0e339c973402383c601d404e8081016a01f403f80b90522008c0ef813913460234045806309c630f40524023810601f403f8023023a0632011c8250e0e176c2f5808d10420fcc01140b980fa01fc38381e300ea209404e8139011a0fa46068bdf013e09640518b05130609d203ec09d104a1c1c05c82910272023406d8199037a03ac03e41998bb6066205cc0810106001c41280b901d606742ee81bc833b001c0408825017203ac0de81998c12020c0c6cd070115026e701807a8103078c03a809b104a1c1c36d8139011a19ec040809f0f81020604d882503c601d404080eb006700cc07d408183c6026c3838139011a02740409178822f08446fb408180ea016436d867d0cf62094202818d0102045c0cc82910836025c1088ef88333036c872902c831b101403a86db0cf620940c6848f289e307430080db012e106c148418d904a01d436d90b2820303ec0808dc880471c1c2ed8022818f4b3c40e81d125a1026e04e8001000e01dc32c882501ea08e2031c757012d016636d8e748047027c40d4001804601ec031800100b21e743cb8083031a01fc04d8265014a464404682910e0e031a0c6c05904ca018c0f180750e0e04e404f8199011904760518122800304e4046805900461c1c000807f05da04741484185803a092a08ec07f010601ec063cd470bb6036a000c02317ee020c0f1808d00b2099403180a50f3a1e5c03a87070f7a079400080c7022b44dc14840c797be23bc2ed8afe80b3008c0f180750e0e016404b811d05d601fc06381e5027202345ef83e911de52e463e97372c920194b0640c780b2025c175807f023a018c01180c704aa03061f4831306225cdc0c24059831a02a402c86070c160304011807b00c6078c0418bf703a6013403b80a90bba02d43cb809d014e04540fc887f1d0e067208ac79d0229074e03a82f9018603320c6c0c10152008c03d81e3010640fc03a807f02af0dbc06640598152018c052802300b201ea060c0a90046) (ReplayFast.packedGroup 6 0x37c103411598da39cc00387d524c2189c0d5836504fa1ef2089c3e9154a357a07ec0590152177402c80a910d201b2063c0c7069e58ea06bc00700d5031e2d38a00813f189c50484b713fd0216041823b00e901aeadc87d480b3047c04f806b010a03d406b80591b36031a02cc059013e035c393881b166605a4443828b07f9035e04280f500d6047c06b8d9904fe021407a806b014a047c08a8059013e0a0a06bc0d70496047a06bc27f010a01dc03a806b010602940538059013e047c00395850112048c4528cb30256130c03f918b02da0c1c3ad820a810b01ac13f80a500b2027c042909d0db60822035c059013e1cfc143806a810b09fc02c806b00ea029404f811f010a30bc148808304760a0a042c08500b201ac13f8075014a027c08f86030c1203f406b87fb02820a44140813a81fb09fc08f8609014a016404f840d05060a4206bc6090246020c41780fd050601fc1488e5f00f61214102408580d609fc08f809f00b204ac30480a5165a30bc0448203052101ae13f80750106047c39f874900d6021403f8077014a004406a8359011602d406b807b0b4a1aac24284b501d60224091856e810b047c04f805904fe1cfc0a0807f010602940038085022505063fc87fb02860a42089c05904fe047c39f8083014a0504202840d052208ec1d2811307da06220a0c27f014a047c5ca8097010620c4075823b04fe016404f8283047a0a42042c07f0ea21d3c0538609105218544158283010a21fc148886b0776397c7b5804108ba117c1a889570efe1e0431f84a909ca022a035c05904fe047c052809f025618240a0874900ee1cfc6f7809700d603ac0fa88310fea1014148926f048e3b5413c837103d61cb48da406b8146085c65186a50b122eb4035428b854222b2143c72710362ccc0b486ff0dfa0a5c583806685070f6c140c01d03a24b444c6427f80b2027c003812d110e427409a96d884e31c9c37f86fd12c2524c8414143874a044c00e83da82574a1400e81d1218a2632080ca9b0af5016604f811f0256029404e89a3020203d403b80590285096e89e88730bd23dc202cc059226e031c14841018286047c09589a3013a029465a8101011207ec104c0b5187a022a0a1c12b013a047c4d18075262e022a095c0250256050c08f90470e3609c4125882c8287082408f825b1abe232431385a7026a0d94356831504fa050a12dc00704b509f65b7873107f62a9c19589c6841304ac08f82090b4e31b2095c09f0256303410f425b851228f2095c09f025609e410f412b84b6113410f812b0a3a45c210fc0072b72087a12dc09f000e2a6c12d8c0d043d096e54d809f000e096c10f827987d2207212dc279089a147412d40c7a59e031c00e8b6e84b7096c54d8007043e019c15191b506822aea13cca9b000e04ac10f4271823e411c35489231059096ea0e811e84ab179c7c34251869e2842110c34f24d9082e495887f10ea25ac25491c6841300948308bc8840b0a4403f83bb05da2eac05a420387d2081410180a304f643b2071c87d10fe103c071420587d2151a0a1c0071afe15ec3ea86ad24be0d6c85c89e682771d8c3b08035028604ec0e386f525a5080e70380a311c609eca38411395ba044a0fdc6db072e180416481168187028c30082171cae0cdc07980c283e75924b9b90ba83d3268c41a410f84a60272069cab5290102c605880d3021d077654d8b9083af102484941b999b21d7c105806b0d4506560ca864f0c9a178c43a80f0831f19243228b090a960652048c20d068200441ab80d7012105be075816e831304f41d841378002268c09b416f824614aa0afc50f25a1052e6d18b22828b1cfc6ca413f84ca03ac65c413781160444632412983ae04a2095c3e9013e207a094c209192a0cec12881890576113a093c205155a0292078c60b12550256207847280b3404413240378ffa32e413280370019015ea39810680ab35bc044403196a20a42008c0550022020a011c7570521004602b814500aa008c018808b0022049c7f48095003a074403380f10256268c98b805900e9041e13994e708560774af440f180aa022c7f48127025207445ab801d00ce004405fc2e304e2070a04ac02300ae00c40088127025202540188057028a015407d808b03d204a422a812b13464c5c12d8074812b036c0aa809510422d5c1fa81c70a3e4a340b7934f0961008e02b814500620154045801100ee04dc14880070296036c402805500fe029c011810703d2049c111812908aa176c0a787490d721534145822102be169409f8ced1d1e02fc0788ef7093e14c4272415f8e9247820a7c7490d721bac0008c64827f16942b2413780aa01dc80c81e881e321840af872480af00c402a8011025203c403b8eaf00ad03c60088129029621340548055024e00ec05980e1025603c436d87c11b0903c602a81e900fe0bac4a6814e80af02a402a8291100200c400881290296177404585a5109a001c0f4807f05d61f2c6c680750b0200345ab8b070a32285c71e812a806301540468057029e00c40dc4057837209f40948055011a022c0088023024e015c03b80f11c8e04aa078c249040610bc054808d011617846bd80890c56451c4249339127a02540d080f1031e04dc033825503f613dc0f9813e83f702a40fd851e84ab143c25691bd027d092613c87670dfd)))) (q (q (ReplayFast.packedGroup 6 0x2c615c932280cb2de406281eb00ca1c0c0ff81ca813f027c50e8ae881570db404f8a1d02fa051c991409f96f251cc0a58d52812b000c2149158810b009424287d0803708443fd8be9105a101439f801b0d56034425a85731bae28fa03ec00307c610a474581c280df2b7400180db02aa0744083806680d3000c1f1826e80b3000c1f18e8b00b1016e00183e30256015400e81d100ce09cc76a83b508de43aa02cc00315b63b54b9b857c80af2fdc5ed4045808a015600183e304de599a022c003003a074456e806704e6015a020cecb01d900e600183f305a100b64928003800604540ba40298cb201f2001c0df014a201402c809f010a198c0018029016200b401c80a9010608341488077000e01041a080cd01be05a2020c2d907760bb488281d708ba119405e80b7080a01ec02081c519e1010616c80a70082022407992ad067e02d4a3781f1039208c2020c1b7245d00e600380a9041a020c12a86eb0bba029c01c80bb0e4900e600380a501060a4412a84ef00ee1774053804100720f0c327845b0f1e1ab408640418bba2c2405284ef07760bb4053910503ae02f41e1887f032a107443580410116128c5f7403980ee0294169874d026500b60588077010a1c9c02c8083015200b433d9493011646f49aa8198805b0164058805b007201e2014c0590152037c04180030bba02940538085013e0834003809d00520a4417683bb09de00b41318055161244140eb892b016e011442f81c506050116054809d0ffa000432f84ed0de500b602c809f041a037c05280290522027400080a90106000c0538085000e02ac02a80450cc2099c01640558152177405280a7041a03541ac80ed00f614b403b874101161ae40b840458bba2c241dd82ed014e44140eb80b712a500a602c80a901be027404180030bba0c6c05280850cc6027c1068825073e01a42778b0900aa00a416c845d00de0ad412f8045015202743fe80010f361bc2022c0a9013a1ff400080450de1015621f80a5041a02a41a0809101aa0d6407683390d0a01ec95680d101ca0152014c029000e0164054809f041a037c05280830006021427785dd1612198c03480ab01c6027400080a70129039604e800100ee03743a592ad01690256330802d03620c0a014c00700b202a404f820d01be029404184ef0bba2c240558ced013a00a432f809481c71e8c17882ef012902ae12a80a8812b027400085dd014e04d2034c0a9013a000405383b9079e0f346d6825d09de01a43cd802c80d302a404e8001014e00b4022c65900ee05e4055402d8ffa1bc401686f28007037c02c80a901060294053809f041a025c00882eb0bba000c071804505220eec20391051d1231fc5e681d708ba2c24441887f05b2223c12d86051705011600180e3010a1c9c02c809f041a037c041809705d602940088249012a441405e80b7008a0b6422e8405028202c431588490e7e04ca022c0df014a016405480830bba2c2427786eb013e08341759025014e02143318805008a15a407888750a0e4b4403440958006038c04f801101be025404b40e38162040a04ac0df014a016405480830bba027c10683cd077233b4034c0df014a01640548083010a1c9c375809f041a0bac8128663100a083c022c5dd161213bc0538089024625546b78d7b245e096c0c780e30a963adc1598191064a21d4392878703ee231436b400381be02740008059013e08340548083012e0bac05280110bba029c0428007008a1e6c3e68095220a02dc2778b0900060b6422e840f0642220c03484ed10c6071413081b480d31ff44b882850de5000e17585dd204a029c0348003244a022a04ac00700b202a404f820d010a037c0528083002213bc05280a90bba2c241e68097008a03843cd81ad00d1000e00182eb10ea0b5444880951256066c07281fd064501a604e800105d6177481280a700d204d62748029093e1ff443a892b0e8e1bba034c5dd19d900a604e8001014e218c014887705a61d1c2a5878a808b027417585dd014e198c0229105017a02dc034865f0cc2217c2778b0901e215a4055c19f011101a61758b19013901162ee80a7079a09dc32f8661015615a42778b09008a33b403440ab85d64094053808909de0bac0a9854b245d01a642f80f080b7021493990830e4e016421f806900b63a2c0af91bc80b702ac19f91f900b503c6448892b01ca0602058c085013e0164393875f0ace524c6c28270808b066c058804510c6217c44180f10a8a1932042c059010a0456adc80df813e04d45ed409f81be027c0ba40df813e01640c480a90106177406f8114834b1a8c35284cd07fe51c20c4c09f00b2021604280a881e3181c078416d815e336c045416980b2050e0418141811202a47a8808a82770a44400949a822b027c045809f00b20694054410b800e385c52a409fab72027c981809f000e295425b8a3c813f027c636810b0226497c588411386de3342085cc6d000e28ac3ea834106ca33444e7409f98da027c089826b2e4d03f63af85670f7a1bfc1ff8cd9292619e4846409f813e39cc07e8c6d01bf001c2b08565093602bc051920f240a4b9a04fc0df000e044c38d809f146a27f45098a2d021628ca04fc0df1ce6001c04f41139ce6044c63640df80b202a473980fd18da001c34281130e36045447b8a3513fa284c4918a2d1a56) (ReplayFast.packedGroup 6 0x20c003807f003602d4007809704ca007c05c812301ce00bc034806f026500be17585dd19da00c200fc0ab00fe006c04e80b5229e01d2007c02d001e0314132802f013a3b24007801f0006138c0ef81c2805f00b4007801f0006138c0f381df2e5e02bc1b683f31932176c0c280070106042c07695850ac9003e00f802d0036000c03f802f109a160400680830bb62d5c5838519001e00dc0678218806f000c2c0802d001a2d5c28c8d73109a10d4421853d0036038c7218e57132900be0168265005e027401b80891d9206f201bc02d04ca00bc65a809c805f00b400f801b006600bc01682650ff2007c393800311c2051401f4033805a006c06f802f800e039a00fc02d003602d460c8075003e0314aef807f039a00ac00081190cd500ae0018d73109a10d4421853d0152446c4b682410105007e016801b0006099400f83f309c600ac4d1809d196a37240448405029a02c42af402b805a099400f801b0006138c5bc809505221fec1f9808500ee1d2464081310111007e0168075003602d403f801f011200a605c8028803f00b403f8075003602d400f8029a29e027200fd5df005a006c073807d011615349178082803700cc00d80e101d6036c06e401b8066000c016801b003e09940548581046a03140068051022e2d5c1f185110a320a446c28a17100201dc014809c803f00b401b802d0106006c3318805003e01dc36d808b021a3fa4022401f806600b4015401b805a007c00d805104c9006e016801b00ee00cc0878033005a022400d80770e92048c45280452cd60a4200fc02d00ea006c02f8033011200bc000809d017e09940168097018a01fc175801100ee1d043288003000e020c6978669098212a47478c8f003e54fc1dc800c818b00b400183f3001902fe016801b00ee00bc04e803304a500be016809700ea006c03b865100660224001802f04ca02a42c18007027500be412802d003601dc019808902462294022811a805702240458083024624d200dc033005e000cac2802d00a209940158291024601d400d8082806f02740198258806300b405387f90f4a1fe417d8238805f00b4019812300ea000c018809d023204fc054802f006e0832018c02d012e02fc132802d011600cc04480831fd201140184033818a00cc07a8051020500ce09a80c5000600ec0194135818a0094001813501ea03ec132858b026d04d6062800300a200ec08140c5805a000c04180c507e60034072c26501163fa40de40c5805a000c062803b00ee2134064809d01521ff432c807f00a2025c175829e818b03140168265017240bc03b808b005a053c04e40c5805a099409b80b9805a000c40280e5018a198c09a80ed000e039c07a80b904e204343b0869d143a323205cc02d010601ec0de802d017104d6062802d01ca099407d80070106039c09780de818b0394016807f2bbe031404181350f3600b404180b5048601d209ac02d00fe000c0738915048201f2062c02d01ca02d403a8265012e04cc016826501ca577c07d80e7010604bc06241338a9e01da072c02d04ca000c072858b00ee03d4098d2710379039601680fb012e0394016826500ee49c402290190521039600880e50e4e1b6c71780a2825f3fa404540e5805a025c041826500ea022c7f48045044a0a42016c0e5000600b4055817307e6333442680a903fe01840b19487068215c40558003005a21346668173015207fc0b383f301922c1434b40e5800600b40558173199a02a40ff8003005a02ac66683810ee5038e001884d086a069c42196c5017701e484e40ab841a001c07281e30602000c016884d0192083407281e3000e02ac06780ba8157083407281e30156357c07141178006213470e842f03810396adc802d00a200445ed40ab805a000c106803b015601440f18570802f000c2cd91a1109a02a43af8b81002e344c01a4051800635cc4268435108614f406d80512d8a1dc4842812f05c21ac41f08c5e80a3000c4268375086a35cc421853d0b2e014206dc00306ea35cc01d82110aa1032688096ab0c56171a05fc0030b3600ec8d0884d0ebe160c5c080350a7206e469840ab802200b410680030076077204fc38303460324098402d805a228a042c36d013e02aa016c02d24be006201cc0030706197439881d101b500b601c812d005a03c201cd5b90436045400380e5007204b405f80f103f642f43678084817f000c393823f022e061440b80be822f000c393823f01be32645ab83f508da071ca2240df8e4e000c02a818503a2037a072c0e5000e56e492f8b7e81cb1fe409680e5022a267c6cb40e5825a000c393811501ca03c6adc80f0822b004406b4057a4be520201cc039025a000c02b84e303be070c01c800300ae5cbcb9b88e1025a138c0f381df06da139c01287f902161824416874320c22abc4ec410b80060fcc3938c99251a1dcc28881fe80af2fdc0038115025a00e40858bf70006012402b80f082172fdc003810b022b01043ea410b800604b401c872701ca041e5fb80f1956a15ea076c00307c610a474580a281cb0e5c2c587610339015e1ba86db1b06045a01cc0391eb6015a060c00307e63034060846f07625cdc09e8e9316de061406d40e38216280206fc107039e0802062c055003a01ba05eca9b0b4100e6096803900222fdc2d040bb97ee1f5205bc11127cd)) (q (ReplayFast.packedGroup 6 0xd401c8003014a002c03f40358006087a019c39704222afc72884b512f9004e1cb8abf1ca21802005c1bb00e900160198039000603fc032800c8007010400180050286002c0bc80108007010400180390152178408280030016004400983410199004e02080390006000600080a88017001405480410072019402a8005001602a402080390bc2020c02285c30c060632005c041000a02a401c806500aa01040028053020610d406e803900ca037c02b80830026026c1dc800b1d16013c9489339043a4d5c01a4057886a3fda029c00f0cc6010400280a900fe00e403285e100ae016c0448d7b2b0a048c044808300721784053921d1f26353c38f872100a622e458f84aa80af00e4032805680b7010401c8083008a00140548065078a39e408d40578272007202ac8a70139011600280a90082038c01c4043a49e020a013c05b12550016020807f0072001407580fb004e0a4448a824f00f5009e0858038800b000c007803f0082099403f80a700720194041800501ce0114044812303a63804021809700b6009a021c429008200e42f5807f0e7e39b4149811d06ee4c1c767810d0e5235d2009c5eb002500160208039010617ac001800f04ca01fc22a80450112048cac28043012e095c00280c50c91011602080e50105010e01c90f7072d000e0208265007201dc3a4804500ca010407a804301ce099403b8749007e01fc01c8003010617ac02a831b0132021404083b9080a11fc23e8e7d05fd015601c85eb007e025c06d83b90109000e032804101ea010c073807704ca01fc0538039122a025c0018082808b3804044400380b6015400180bb1255010e020807701161ae42a6822304ca1d2407a8455008a04940214041822a00cc020820d086a015c90981e280af00cc020817901790106020811f00ca01c44f3404180ae004401981e30422010454d806527ce1ab45f64057817a0106012806b1a0a015c00881e32ae2010202bc06b00ca015a035c03300ca01ac1a08011090a2c2c5fb80b680d70194035405b80b6023400288748067019401980d3005603046e2400b86ea24240058435019e18ac99c40d38066019406989f102b23712069c03301a60d844dd8bf72631034e019811902fd00ce03280d3021e00cc01581e31581046e124842f1d1618ac424893d0aaa078208cc0651581043e069820d03c60462069c10f0022034a08ccab525fd045e02f8a96821f121454d85ca81a70194069410d885213aa085d05f010503b65dc8abf06f63944731409b80fe0a44041809b007103a635f86bd1399038e2f080e8801b003404140e18e0e007206fd6830b2e040a000c0750e3201a42f0800081b710a448a9351075e39f41498480819f516c0bd8c208007000c0a440c9800647ca062c00303f1009e00182388003000401340c1800205aa005c001001500860008020817f000c1c640bb80061d6205cc0011dc502c60018880815f000c20a40ab80020cc2050c0010141025600081208127000c0cb408d800618a2043c003035d02160018d388103000c81e407d80022b3a037c001261501a6000939680cb0004a45405b8006361a02cc00304d101560018ed880a3000c5fd4045800620b2021c003105d00fe00080928077000450740398002023201bc001147100ce00089f680630004021402f80022702016c00114b500ae0008a86805300045254023800229a200fc00114fd00760018806803700044ee4017882606ca007c001000604b403a808d0e32020c9cb8ca8801b000400190f3011900162fa8003800a0006001800d0002031407d80eb09c64cbc00680250002031407d801b0006138c5bc8095052203ac13280f5048a0fcc0078085001a009400080c503d20992007c00d004a0004062824d04c90006006802500fe000c041800101ea040c06e80a9109a0324067824080030004007800d000600ec01b80e080030034012801b016a03ac13280b9000200bc04e400f801a009403f800f00f6005c0068025000603d408180dd0056033a00bc00d004a003c03d801b0006005c426803b234203841bb8435034e06840434017801a009403a807f003602d401480ea801f00340128083001a009403f801b016a30b403a400d8006005c1f9800d001e326400e818503ce09b200ec02d0106005c062812f04c9003e0168017018a09940078097013a008c016809d001a005c01982651d9200e4060400d805a003c04b8003002e0fcc0068265003a0a4469981bd0246003c00b802d00060fcc006811b003b007c00b801b000600c4095805500b6204c0c2801d070642bc0ed8065180d00c600b802d0006007c04180070036177401880af0aca2fdc2bc929d215e2b740ff85bf00c900c600183f3001a099430487f9180e0e0c5d18058803f005c062802d023202740008075001e025c00b82650046006c60c800700060fcc33581bf215e0c4418b973716fa11bc11381f304f1005e0558083045e02ac007801b0006007c018884d007e027400b80ba807f02ac01880a9003e000c2c0800700fe003c04b82eb00361ff40068e3f16ae01dc28c803b010100ce00183e3001900c600f80ab01060994018812f006500c60558265013a006c05a8001005f30e4045401f815601fc00d800f012e000c03a802f0152213400f80170192160c03b808922920a42017c0ab00ea) (q (ReplayFast.packedGroup 6 0x39e4228400d800a000c0058025001a022400a80970022186400380830bca438c03d801302da009a008c01d0022002a00ac01d001a002c012800f002e00a401b842926a22eec74580ad002a03bc482400d8016009400780a300aa016c0b2400b8006002c05481ef003a000c0028001016a003405282db00160a440bc8097024e3d8a006c003001602a40f78003003a003c005808b0a9a02cc000804b0ebe02a40bc81a5001a1ca483286770082007c30181ed08de00ba00fc0730009003600e800f008a002e001800b012e09941488d330006002c04b8265052206f413a400b800600141328291007e002c05283c1000e0032005c003003a022c007800b00ae00cc7f480828003007400f875f00021b6c0158eeb0306123c257400180060014000801f803a000c002802304ca003c0168043003d00b600e8003000a003c02780a505220f0405f8023800a007400187070e32013403a401d8006008c05481ef005a007403c805301450076011802d0006022c00e80a90006001404185a5000e3a8400285e50e0e339c340402d800600140008023800a000c03b802301ea1b541324023800a000c1328077037a08b4044401ba1c2025a00cc003000a310c04140098006029a002c0390007001400480190d5a000c03e86d117ee006c016805f17b5000e00c925f0f4e03c40048005025a2fdc016800324c1007e0ec81c2802f070c10b803a802300940e1827b123a3a2c0ea8b230855002601180090f4e3a8400f812d0e0e013492f8063002e007c0968707009a0042004c031037a018c054811f006a1ab4368803d001100d60de96a2806306f400b8063153600d40238a96802f007c0318031000a005c0328049023e0024368801f00ca040200bc01f002e01740964049887e1ddc86d80492109007eadc801e8007044c00140618212000a02fc31500050176668800280b7260c0014057958e000a02acb050005014e46e8002809b1ef400140499302000a01ed2a9000500ee3dd8002806f4744001402fa36a000a016cd35000500ae6c9800280530db400140278626000a012c3dd000500760f28002802f0dc400140138706000a008caad25fd002602b89d0800b001406b8013002e0024556805b0f4e02a40128011009a0072012c01701ae0d040968013155a00240668026802f005c011c02d1b3a00a200bc01301ae008c00b857b0d9e27fc1a78a28802f005c00980d70b5658ec1a789fe8047000c09680090226055c55a96a2803f2ad49df4017802650ec06b40138026035c00b802f0f4e2fdc06540178006004c00480a901ae007c012803b1796005c0688022804b035c009802500e21e9c1444025803e004c00480170451008e1098022803f004c06b801f00da235c464401f800600240098bcb01e603da009c0d70026001c00f812d009e01545fb8dc4803f0024009812d0032000c0f286ad156a2ac433e8233162e025428d818b0562019c7e982e3087236fa009c0030012035c1a08bcb00264d94009801f272a00246588116803f000c0048cb100be26240f88435204200943158049267200dc00f802b0172451201bc009204210d4024862b267202a42f080868027000c0048bcb196203cc55a81008013035c035800905fa2ab4009925f00ca009a009c0d700d600240088013004f01742bd401381ae01ac004805b00a62ab2004c00300d6035c009803d0012044c08340098006035c0358013007a01a4004926f175a511c7208111004e3c1a004c00901420d9c0554013800601ac06b806f00c203c401b81e50db608cc0098182806f035c035806f006e04440c980c7236501be001806b01e21214108926f175a511c72089750d5501ae035806317ee497c037406380d6035c031806d1b3a01c64e6835313fd01b6add89ce80c7018c0358065045100ce394803280c704b40358063153600442bd40638006023c0c380d900c501ae078804f0259011e11080468077006c1a9803a80cb000c0478217014500be00d8369005d00de01b834f007501861288a3a80bb4b042ca815d06ca273a004c0091475016e01b83650035015e4e58457139d014e00180d705fa06f402b80532452018a029c05300af17843d3815b16e258ea02ac9bb06aa2822029c7a7256e4f9a024c003184205da013c00306de08445d6848526a6012409480f8803b009c00e404f80061b6c1e4404581fa000a020c0030b1e027c5fb40358f4e2e24a408161157a165453040338006055450e855f042e070a013c06d0bca360200bc05d0005004e39f8092802303a49a2400b80060db403083f12cb25184a43400585f2000e00180050d0a00d401c807f014a004c00880d506b202d403d8485004e024413280170015009e01a800300fe004c06a80b500220014052835900f600e414880270a5a002a013c03500fe000c00980d5016a0044052835900f612140b78264802700d400982650152000c052807f270200e2009c003006a029401c8013104a03ac041807f0112029c0588059015e009a00bc005006a022441280eb0db62ee439f8017052203b49ca8032802f000c01a8236802700d400180a500fe00e4002868500ca004c04b800f0cc6005a009c0350072000c052807f0082004c05a82db230210140224013800a000c01a80a500721214300801300f6101483c8290808b000c06180048083) (ReplayFast.packedGroup 3 0x1c00080051ac600142f080a90012000c00c826480030004001809c80130004002800302710006002801d0006003c00080a9000e020c2f2800901c20112004c01d0002002c21f8015004100060018265001a029400880890026006c00180050026001c04180010e0e0322000c003000a002400980110112099430c80eb001a029402c801707a60f54000850710ea06a2000c0030116002c0078001016a01840a8807b18921a0200bc003000a004c115808280270074001800f0016005c04b801104ca0034052800300a20222008c01d00060014132800d0016003c0de80a3007609ec0418217042a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477929 : (runProg 6 (evenMask 217) (s2477929,get4 s2477929 0) p2477929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h48 h56 h64 h100 h105 h106 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2477929 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3124 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R Z4066 u106 106),Z913,Z913⟩,Z1532,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z4152,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z524,(R Z3918 u106 106),Z524,Z524⟩,(R Z1290 u154 154),(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z3992 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2201,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4085,Z950,Z950⟩,Z1552,Z2419⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3498,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u70 Z1100 70),Z1701,Z2639⟩,⟨⟨Z564,Z3938,Z564,Z564⟩,Z1340,Z1958,(R u56 Z2768 56)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,(R Z1450 u157 157),Z2232,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z162,(R (R Z3258 u123 123) u125 125),Z162,Z162⟩,⟨Z981,(R Z4104 u100 100),Z981,Z981⟩,Z1575,(R u48 Z2444 48)⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,(R u71 Z1150 71),Z1760,Z2657⟩,⟨⟨Z619,(R Z3956 u100 100),Z619,Z619⟩,Z1375,Z2011,(R u56 Z2807 56)⟩,⟨⟨Z847,Z4030,Z847,Z847⟩,Z1485,Z2276,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1011,Z4125,Z1011,Z1011⟩,(R (R Z1611 u64 64) u160 160),(R u57 Z2506 57)⟩,⟨⟨Z493,Z3902,Z493,Z493⟩,Z1194,(R Z1823 u164 164),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R (R Z2138 u41 41) u170 170),Z2844⟩,⟨⟨Z882,Z4048,Z882,Z882⟩,Z1510,(R u48 Z2332 48),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3180 u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4071,Z926,Z926⟩,Z1536,(R u48 Z2385 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4157,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),Z2606⟩,⟨⟨Z532,Z3922,Z532,Z532⟩,(R Z1294 u154 154),(R u6 Z1918 6),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R u105 Z2211 105),(R (R u56 Z2882 56) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3228,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,(R Z4090 u100 100),Z957,Z957⟩,Z1561,Z2424⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,Z1710,(R Z2645 u123 123)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R Z1346 u155 155),(R u7 Z1976 7),Z2785⟩,⟨⟨(R Z790 u112 112),Z4016,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1457,(R u48 Z2236 48),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3263 u123 123) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z990,(R Z4110 u100 100),Z990,Z990⟩,Z1581,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R u71 Z1156 71),Z1784,Z2661⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,(R u56 Z2023 56),(R u56 Z2811 56)⟩,⟨⟨Z856,Z4034,Z856,Z856⟩,Z1490,Z2304,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4130,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1615,(R Z2562 u178 178)⟩,⟨⟨Z500,Z3906,Z500,Z500⟩,(R Z1215 u120 120),Z1860,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,Z2170,Z2849⟩,⟨⟨Z892,(R Z4052 u106 106),Z892,Z892⟩,Z1514,(R u48 Z2340 48),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3184 u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4076,Z933,Z933⟩,Z1540,(R u48 Z2389 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1079 u150 150),Z4165,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1673 65),(R Z2616 u179 179)⟩,⟨⟨(R Z551 u140 140),Z3928,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1940 70),Z2758⟩,⟨⟨Z739,Z4002,Z739,Z739⟩,Z1420,(R u48 Z2224 48),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3234 u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4095,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1565,(R Z2430 u112 112)⟩,⟨⟨Z424,Z3611,Z424,Z424⟩,(R u7 Z1127 7),(R (R Z1743 u100 100) u106 106),Z2649⟩,⟨⟨Z579,Z3948,Z579,Z579⟩,Z1354,(R u71 Z1994 71),Z2796⟩,⟨⟨(R u1 Z798 1),(R Z4020 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2240 48),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3303,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,(R Z4114 u106 106),Z998,Z998⟩,Z1585,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u56 Z1170 56),(R Z1795 u100 100),(R u56 Z2665 56)⟩,⟨⟨(R u6 Z648 6),Z3966,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2815 56)⟩,⟨⟨Z866,Z4038,Z866,Z866⟩,Z1494,Z2311,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3359,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4135,Z1037,Z1037⟩,Z1622,(R Z2566 u178 178)⟩,⟨⟨Z507,Z3910,Z507,Z507⟩,(R u57 Z1226 57),Z1880,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z694 7),Z3984,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R (R Z2192 u41 41) u171 171),(R Z2855 u120 120)⟩,⟨⟨Z898,Z4057,Z898,Z898⟩,Z1519,(R u48 Z2345 48),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3204,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z4080,Z942,Z942⟩,Z1545,Z2394⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R u105 (R u65 Z1684 65) 105),(R Z2620 u179 179)⟩,⟨⟨Z557,Z3934,Z557,Z557⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R u56 Z2764 56)⟩,⟨⟨(R u48 Z755 48),Z4006,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1425,(R u48 Z2228 48),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3245,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),Z4100,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1570,(R u48 Z2436 48)⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,(R u71 Z1142 71),Z1749,(R u56 Z2653 56)⟩,⟨⟨Z610,Z3952,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2002 71),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2259,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3316 u112 112) u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,(R Z4120 u106 106),Z1002,Z1002⟩,Z1590,(R u57 Z2499 57)⟩,⟨⟨Z481,Z3897,Z481,Z481⟩,(R u56 Z1178 56),Z1802,Z2675⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u121 (R u105 Z2107 105) 121),Z2823⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1500,(R Z2326 u125 125),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4147,Z1045,Z1045⟩,Z1629,Z2583⟩,⟨⟨Z516,Z3914,Z516,Z516⟩,Z1269,Z1886,Z2736⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R (R Z2196 u41 41) u171 171),(R u56 Z2862 56)⟩,⟨⟨Z905,Z4062,Z905,Z905⟩,Z1525,Z2365,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3129,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4067,Z916,Z916⟩,Z1533,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4153,Z1057,Z1057⟩,Z1638,(R Z2593 u122 122)⟩,⟨⟨Z525,Z3919,Z525,Z525⟩,(R Z1291 u154 154),(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z3993 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2203,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4087,Z951,Z951⟩,Z1553,Z2420⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1704,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z566,Z3940,Z566,Z566⟩,(R Z1343 u155 155),(R u7 Z1965 7),Z2770⟩,⟨⟨Z777,Z4013,Z777,Z777⟩,(R Z1452 u157 157),Z2233,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z163,(R (R Z3259 u123 123) u125 125),Z163,Z163⟩,⟨Z984,(R Z4106 u100 100),Z984,Z984⟩,Z1576,(R u48 Z2453 48)⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,(R u71 Z1152 71),Z1763,(R u56 Z2658 56)⟩,⟨⟨Z622,(R Z3957 u106 106),Z622,Z622⟩,Z1376,(R u48 Z2016 48),(R u56 Z2808 56)⟩,⟨⟨Z849,Z4031,Z849,Z849⟩,Z1486,Z2278,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4126,Z1013,Z1013⟩,(R (R Z1612 u64 64) u160 160),Z2541⟩,⟨⟨Z495,Z3903,Z495,Z495⟩,Z1200,(R Z1824 u164 164),(R Z2695 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3977,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R (R Z2139 u41 41) u170 170),Z2845⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,Z1511,(R u48 Z2333 48),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3181 u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4072,Z928,Z928⟩,Z1537,(R u48 Z2386 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4159,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),Z2610⟩,⟨⟨Z533,Z3925,Z533,Z533⟩,(R Z1295 u154 154),(R u6 Z1920 6),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,Z2214,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3231,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,(R Z4091 u106 106),Z958,Z958⟩,Z1562,Z2425⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3581,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1116 7),Z1716,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,(R Z1347 u155 155),(R u7 Z1978 7),Z2786⟩,⟨⟨(R Z791 u112 112),Z4017,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1462,Z2237,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3291,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z992,(R Z4111 u100 100),Z992,Z992⟩,Z1582,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R Z469 u106 106),Z3825,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1158,Z1786,Z2662⟩,⟨⟨Z633,Z3961,Z633,Z633⟩,Z1380,(R u56 (R u48 Z2025 48) 56),(R u56 Z2812 56)⟩,⟨⟨Z858,Z4035,Z858,Z858⟩,Z1491,Z2306,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3351,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4131,Z1032,Z1032⟩,Z1616,(R Z2563 u178 178)⟩,⟨⟨Z501,Z3907,Z501,Z501⟩,(R u57 Z1220 57),Z1866,Z2700⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1399,Z2179,Z2850⟩,⟨⟨Z894,Z4053,Z894,Z894⟩,Z1516,(R u48 Z2341 48),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4077,Z935,Z935⟩,Z1541,(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4166,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u105 (R u65 Z1675 65) 105),(R Z2617 u179 179)⟩,⟨⟨(R Z552 u140 140),Z3929,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1941 70),Z2760⟩,⟨⟨(R u48 Z746 48),Z4003,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1421,Z2225,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3235 u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u148 148),Z4096,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1566,(R Z2431 u112 112)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,(R u7 Z1129 7),(R Z1744 u106 106),Z2650⟩,⟨⟨Z586,Z3949,Z586,Z586⟩,Z1356,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u1 Z806 1),(R Z4021 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),(R u48 Z2241 48),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3311 u112 112) u120 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,(R Z4116 u106 106),Z999,Z999⟩,Z1586,(R u57 Z2493 57)⟩,⟨⟨Z477,Z3872,Z477,Z477⟩,(R u56 Z1172 56),(R Z1796 u100 100),(R u56 Z2666 56)⟩,⟨⟨(R u6 Z650 6),Z3967,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u121 (R u105 Z2102 105) 121),Z2817⟩,⟨⟨Z868,Z4039,Z868,Z868⟩,Z1496,(R u105 Z2313 105),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4137,Z1039,Z1039⟩,Z1623,(R Z2567 u178 178)⟩,⟨⟨Z510,Z3911,Z510,Z510⟩,(R u57 Z1229 57),Z1881,(R Z2725 u181 181)⟩,⟨⟨(R u7 Z695 7),Z3985,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R (R Z2193 u41 41) u171 171),(R Z2856 u120 120)⟩,⟨⟨Z900,Z4058,Z900,Z900⟩,Z1520,Z2346,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3205 u122 122) u125 125),Z35,Z35⟩,⟨Z945,Z4081,Z945,Z945⟩,Z1547,Z2398⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),Z1693,Z2626⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,Z1322,(R u70 Z1950 70),(R u56 Z2765 56)⟩,⟨⟨(R u48 Z758 48),Z4009,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1426,(R u48 Z2229 48),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4101,Z978,Z978⟩,Z1571,(R u48 Z2437 48)⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,(R u71 Z1144 71),Z1751,(R u56 Z2654 56)⟩,⟨⟨Z612,Z3953,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2003 71),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,(R (R (R Z2270 u100 100) u106 106) u112 112),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,(R Z4121 u106 106),Z1003,Z1003⟩,Z1604,(R u57 Z2502 57)⟩,⟨⟨Z484,Z3898,Z484,Z484⟩,(R u56 Z1181 56),Z1803,Z2677⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u121 (R u105 Z2109 105) 121),Z2824⟩,⟨⟨Z876,Z4045,Z876,Z876⟩,Z1505,Z2329,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4148,Z1048,Z1048⟩,Z1634,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z519,(R Z3915 u100 100),Z519,Z519⟩,Z1281,Z1890,Z2742⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,(R u105 Z2197 105),(R u56 Z2863 56)⟩,⟨⟨Z907,Z4063,Z907,Z907⟩,Z1526,(R (R Z2376 u106 106) u112 112),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4068,Z921,Z921⟩,Z1534,(R u48 Z2383 48)⟩,⟨⟨Z315,Z3386,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4155,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2594⟩,⟨⟨Z526,Z3920,Z526,Z526⟩,(R Z1292 u154 154),(R Z1904 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z3994 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,(R u105 Z2207 105),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4088,Z952,Z952⟩,Z1555,Z2421⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1705,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z568,Z3942,Z568,Z568⟩,(R Z1344 u155 155),(R u7 Z1967 7),Z2778⟩,⟨⟨(R Z787 u112 112),Z4014,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1453 u157 157),(R u48 Z2234 48),(R (R u57 (R Z2929 u41 41) 57) u185 185)⟩⟩,⟨⟨⟨Z164,(R (R Z3260 u123 123) u125 125),Z164,Z164⟩,⟨Z986,(R Z4107 u100 100),Z986,Z986⟩,Z1578,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z450,Z3794,Z450,Z450⟩,(R u71 Z1153 71),Z1768,(R u56 Z2659 56)⟩,⟨⟨Z625,(R Z3958 u106 106),Z625,Z625⟩,Z1377,(R u56 (R u48 Z2019 48) 56),(R u56 Z2809 56)⟩,⟨⟨Z850,Z4032,Z850,Z850⟩,Z1487,Z2280,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4127,Z1019,Z1019⟩,(R (R Z1613 u64 64) u160 160),Z2557⟩,⟨⟨Z496,Z3904,Z496,Z496⟩,(R Z1212 u120 120),(R Z1825 u164 164),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,(R (R Z2140 u41 41) u170 170),Z2846⟩,⟨⟨Z886,Z4050,Z886,Z886⟩,Z1512,Z2335,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3182 u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4074,Z929,Z929⟩,Z1538,(R u48 Z2387 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3417,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1661 u41 41) u161 161),Z2613⟩,⟨⟨Z534,Z3926,Z534,Z534⟩,Z1306,(R u6 Z1924 6),(R u56 Z2756 56)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,(R Z2221 u123 123),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3232 u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z4092,Z962,Z962⟩,Z1563,Z2427⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3603,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1118 7),Z1725,Z2647⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,(R Z1348 u155 155),(R u71 Z1991 71),Z2787⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1468,Z2238,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3294,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,(R Z4112 u100 100),Z993,Z993⟩,Z1583,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R Z472 u106 106),Z3854,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1163,Z1789,Z2663⟩,⟨⟨(R u6 Z644 6),Z3962,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u56 (R u48 Z2028 48) 56),(R u56 Z2813 56)⟩,⟨⟨Z860,(R Z4036 u100 100),Z860,Z860⟩,Z1492,(R u105 Z2307 105),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3352,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4133,Z1034,Z1034⟩,Z1617,(R Z2564 u178 178)⟩,⟨⟨Z503,Z3908,Z503,Z503⟩,(R u57 Z1223 57),Z1869,Z2707⟩,⟨⟨Z686,Z3982,Z686,Z686⟩,Z1402,Z2188,(R Z2853 u120 120)⟩,⟨⟨Z896,Z4054,Z896,Z896⟩,Z1517,(R u48 Z2342 48),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,(R Z4078 u100 100),Z937,Z937⟩,Z1543,(R u48 Z2392 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),(R Z2618 u179 179)⟩,⟨⟨(R Z553 u140 140),Z3930,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1944 70),Z2761⟩,⟨⟨(R u48 Z749 48),Z4004,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1422,Z2226,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3236 u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4097,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1567,(R Z2432 u112 112)⟩,⟨⟨Z428,Z3632,Z428,Z428⟩,(R u7 Z1130 7),Z1746,Z2651⟩,⟨⟨(R Z602 u5 5),Z3950,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u71 Z1999 71),(R Z2800 u120 120)⟩,⟨⟨(R Z814 u145 145),Z4022,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2242 48),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3314 u112 112) u120 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,(R Z4117 u106 106),Z1000,Z1000⟩,Z1587,(R u57 Z2496 57)⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,Z1174,Z1800,Z2667⟩,⟨⟨(R u6 Z653 6),Z3968,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u121 (R u105 Z2104 105) 121),Z2820⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1497,(R u105 Z2315 105),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,Z1626,Z2579⟩,⟨⟨Z512,Z3912,Z512,Z512⟩,(R u57 Z1231 57),Z1883,Z2729⟩,⟨⟨(R u7 Z703 7),Z3986,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R (R Z2194 u41 41) u171 171),(R Z2857 u120 120)⟩,⟨⟨Z902,Z4060,Z902,Z902⟩,Z1522,Z2348,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z4083,Z947,Z947⟩,Z1549,Z2399⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),Z1695,Z2627⟩,⟨⟨Z562,Z3936,Z562,Z562⟩,Z1325,(R u70 Z1951 70),(R u56 Z2766 56)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,Z1427,(R u48 Z2230 48),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z141,Z3247,Z141,Z141⟩,⟨Z979,(R (R Z4102 u100 100) u106 106),Z979,Z979⟩,Z1572,(R u48 Z2439 48)⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,(R u71 Z1146 71),Z1752,Z2655⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,(R Z1373 u123 123),(R u71 Z2004 71),(R Z2805 u120 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4027,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1483,(R (R (R Z2271 u100 100) u106 106) u112 112),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,(R Z4122 u106 106),Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨Z487,Z3900,Z487,Z487⟩,Z1184,Z1804,Z2682⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R (R u105 Z2112 105) u106 106),Z2832⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,Z1508,(R u48 Z2330 48),Z3095⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4150,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z521,(R Z3916 u100 100),Z521,Z521⟩,Z1283,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,(R u105 Z2198 105),(R u56 Z2865 56)⟩,⟨⟨Z909,Z4064,Z909,Z909⟩,Z1528,(R (R Z2377 u106 106) u112 112),(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3179 u64 64) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4070,Z925,Z925⟩,Z1535,(R u48 Z2384 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4156,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2604⟩,⟨⟨Z527,Z3921,Z527,Z527⟩,(R Z1293 u154 154),Z1905,Z2753⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R u105 Z2209 105),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3227,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z4089,Z954,Z954⟩,Z1560,Z2422⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3546,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1105,Z1707,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z571,Z3943,Z571,Z571⟩,(R Z1345 u155 155),(R u7 Z1968 7),Z2784⟩,⟨⟨(R Z789 u112 112),Z4015,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1456,(R u48 Z2235 48),(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z188,(R Z3262 u123 123),Z188,Z188⟩,⟨Z987,(R Z4108 u100 100),Z987,Z987⟩,Z1579,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,(R u71 Z1155 71),Z1769,(R u56 Z2660 56)⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R u48 Z2022 48),(R u56 Z2810 56)⟩,⟨⟨Z854,Z4033,Z854,Z854⟩,Z1488,(R u105 Z2303 105),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4129,Z1022,Z1022⟩,Z1614,Z2560⟩,⟨⟨Z498,Z3905,Z498,Z498⟩,(R Z1213 u120 120),Z1852,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R (R Z2141 u41 41) u170 170),Z2847⟩,⟨⟨Z889,(R Z4051 u100 100),Z889,Z889⟩,Z1513,Z2336,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3183 u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4075,Z931,Z931⟩,Z1539,(R u48 Z2388 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R Z2615 u179 179)⟩,⟨⟨(R Z550 u140 140),Z3927,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1312,(R u70 Z1938 70),(R u56 Z2757 56)⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,Z1419,Z2223,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3233 u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z965,Z4093,Z965,Z965⟩,Z1564,(R Z2429 u112 112)⟩,⟨⟨Z421,Z3610,Z421,Z421⟩,(R u7 Z1126 7),(R (R Z1741 u100 100) u106 106),(R u56 Z2648 56)⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,Z1353,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1476 u89 89) u125 125),Z2239,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3297,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,(R Z4113 u106 106),Z996,Z996⟩,Z1584,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R Z473 u106 106),Z3866,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1168,(R Z1794 u100 100),(R u56 Z2664 56)⟩,⟨⟨(R u6 Z647 6),Z3965,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R (R (R Z2062 u100 100) u112 112) u120 120),(R u56 Z2814 56)⟩,⟨⟨Z863,(R Z4037 u106 106),Z863,Z863⟩,Z1493,(R u105 Z2309 105),Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4134,Z1035,Z1035⟩,Z1620,(R Z2565 u178 178)⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,(R u57 Z1225 57),(R Z1876 u5 5),(R Z2721 u181 181)⟩,⟨⟨(R u7 Z691 7),Z3983,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R (R Z2191 u41 41) u171 171),(R Z2854 u120 120)⟩,⟨⟨Z897,Z4056,Z897,Z897⟩,Z1518,(R u48 Z2343 48),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,(R Z4079 u106 106),Z939,Z939⟩,Z1544,Z2393⟩,⟨⟨Z368,Z3446,Z368,Z368⟩,(R u70 Z1091 70),(R u105 (R u65 Z1681 65) 105),(R Z2619 u179 179)⟩,⟨⟨Z555,Z3933,Z555,Z555⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1947 70),Z2762⟩,⟨⟨(R u48 Z752 48),Z4005,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1423,Z2227,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3237 u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4099,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1569,(R Z2433 u112 112)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,(R u71 Z1139 71),Z1748,(R u56 Z2652 56)⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2000 71),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),Z2243,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3315 u112 112) u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,(R Z4118 u106 106),Z1001,Z1001⟩,Z1588,(R u57 Z2497 57)⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,(R u56 Z1176 56),Z1801,Z2671⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u121 (R u105 Z2106 105) 121),Z2821⟩,⟨⟨Z873,Z4042,Z873,Z873⟩,Z1499,(R u105 Z2320 105),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4139,Z1043,Z1043⟩,Z1628,Z2580⟩,⟨⟨Z513,Z3913,Z513,Z513⟩,(R u57 Z1232 57),Z1884,Z2730⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R Z2195 u171 171),(R u56 Z2860 56)⟩,⟨⟨Z903,Z4061,Z903,Z903⟩,Z1523,Z2363,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z4084,Z949,Z949⟩,Z1550,Z2401⟩,⟨⟨(R u1 Z382 1),Z3491,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1099 70),Z1698,Z2630⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,Z1336,Z1952,(R u56 Z2767 56)⟩,⟨⟨Z766,Z4011,Z766,Z766⟩,Z1428,Z2231,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z161,Z3257,Z161,Z161⟩,⟨Z980,(R Z4103 u100 100),Z980,Z980⟩,Z1573,(R u48 Z2442 48)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R u71 Z1148 71),Z1754,Z2656⟩,⟨⟨Z618,(R Z3955 u100 100),Z618,Z618⟩,(R (R Z1374 u89 89) u123 123),Z2005,Z2806⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,Z1484,(R (R (R Z2275 u100 100) u106 106) u112 112),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1008,Z4123,Z1008,Z1008⟩,(R (R Z1610 u64 64) u160 160),(R u57 Z2505 57)⟩,⟨⟨Z490,Z3901,Z490,Z490⟩,Z1191,(R Z1820 u164 164),Z2688⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2135,Z2843⟩,⟨⟨Z880,Z4047,Z880,Z880⟩,Z1509,(R u48 Z2331 48),Z3096⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4151,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z522,(R Z3917 u106 106),Z522,Z522⟩,Z1286,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z3991 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,(R u105 Z2200 105),(R u56 Z2866 56)⟩,⟨⟨Z911,(R Z4065 u100 100),Z911,Z911⟩,Z1531,(R (R Z2378 u106 106) u112 112),(R u57 Z3123 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477929 ok2477929)
