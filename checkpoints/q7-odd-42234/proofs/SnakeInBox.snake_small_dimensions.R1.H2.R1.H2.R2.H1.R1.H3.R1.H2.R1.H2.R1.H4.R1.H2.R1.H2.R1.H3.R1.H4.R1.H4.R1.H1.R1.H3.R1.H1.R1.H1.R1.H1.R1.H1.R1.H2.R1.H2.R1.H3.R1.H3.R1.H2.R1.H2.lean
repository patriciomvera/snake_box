import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2458209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906709681) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 14227767313) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96114251527134608856825886) (lf 423388398255423514)) (node (node (lf 253969) (lf 141304358953183) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 138551887888456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3277089) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 8560262142083443769480) (lf 9076870068535266394278)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 2287666513556575436826) (lf 5436465229) (lf 59930565189709))) (node (node (node (lf 1597603) (lf 2023651) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 92369177608216) (lf 15369347237) (lf 15369347237)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 15772442819)) (node (node (lf 119307280507029) (lf 3195197) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 129207314768067) (lf 15638257893)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 51132995625029) (lf 139104127639725))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 119858042454056) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728417) (lf 1135028616763703500)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 15503843527) (lf 130307497681093)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 12684927125) (lf 14832738507) (lf 16712016073)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 990910679573102740) (lf 69826438291503))) (node (node (node (lf 237573) (lf 141304224653533) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 14967070879)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 119311039013063) (lf 495453140528414758)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526425) (lf 7449731147) (lf 131407546245323)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 16711885013) (lf 140203773485263)))) (node (node (node (node (lf 286739) (lf 17248886961) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 122060556427466)) (node (node (lf 647175) (lf 141304358756543) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 7181492323)) (node (node (lf 711652314142883974) (lf 3211559) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783081) (lf 58829979639883) (lf 9076870067985174806694)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 270248416591036442) (lf 114912858317001) (lf 68726792429645))) (node (node (node (lf 172037) (lf 17114800375) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 35738289045536) (lf 6241820701)) (node (node (lf 270353) (lf 17249050873) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 128658296356966) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 119307280507017) (lf 3350935) (lf 119307280507017) (lf 119307280507017)) (lf 1466515) (lf 1679437) (lf 16712016103)) (node (node (lf 6375858207) (lf 16912449541) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 50583239802900) (lf 16980484301))) (node (node (node (lf 1122313) (lf 1153058410315186360) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 1135028616360984732)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 10404368998033204142098) (lf 3162451) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366039732372) (lf 15906513101) (lf 9150634525732254580904)) (node (node (lf 35736342732825) (lf 13422362631) (lf 35736342732825) (lf 35736342732825)) (lf 16980091067) (lf 16577667271) (lf 16040943847))) (node (node (node (lf 630829) (lf 140754468831452) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 17114587295)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 128106595147913) (lf 495452590436827174)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 16711622809) (lf 14027448523) (lf 130307900137643)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 4362592303) (lf 16711884953) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204357) (lf 1071986469257216176) (lf 1204357) (lf 1204357)) (node (lf 11342749859) (lf 15704342545) (lf 11342749859) (lf 11342749859)) (lf 864796144299262110) (lf 122060489179290)) (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (lf 11879686313) (lf 120410416455883) (lf 57731273498665)) (node (node (lf 14832607389) (lf 14227767301) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 941365585509941392) (lf 15906726117))) (node (node (node (lf 1220741) (lf 2089207) (lf 1220741) (lf 1220741)) (node (lf 3154436131) (lf 128653061865496) (lf 3154436131) (lf 3154436131)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 1319057) (lf 1157564759124410560) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 136355146301546) (lf 4094009381) (lf 4094009381)) (lf 13490512067) (lf 486445941139456068)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (lf 12416606373) (lf 5436448837) (lf 136904835915945)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 121510599237829) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 2072701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 6376087583)) (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 360328107062231048) (lf 1044961022799544484)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 87045020344130017658339344) (lf 14630469639) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953559197) (lf 14966907031) (lf 17114718439))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 138551351017536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 6376005665)) (node (node (lf 14295441557) (lf 3162391) (lf 14295441557) (lf 14295441557)) (lf 16040452267) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 13893198023) (lf 129207851638955)) (node (node (lf 11476967587) (lf 11274616849) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 136903761928345) (lf 16040960177)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 16912449553) (lf 15369281699) (lf 15369281699)) (lf 1144019871287591070) (lf 8389369947)) (node (node (lf 1433735) (lf 1153061708313116862) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 17593863929864) (lf 3211569) (lf 17593863929864) (lf 17593863929864)) (lf 1466419) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 73735) (lf 136905775456473) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 139654620758136) (lf 11879686315) (lf 11879686315)) (lf 15503794375) (lf 486445941139210276)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12013838485) (lf 7315497029) (lf 15638241449)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 11658630518499585654812) (lf 120960776315076) (lf 61030076833839))) (node (node (node (lf 7379454313395251101828) (lf 8389361724) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 468400752277372936) (lf 126456320278586) (lf 468400752277372936) (lf 468400752277372936)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 3355754518) (lf 6376005711) (lf 495455339820105770)) (node (node (lf 725166411895472272) (lf 15435874311) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091053) (lf 135254830153878) (lf 17114718383))) (node (node (node (lf 1417373) (lf 8523726910) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 51683221176352)) (node (node (lf 1677910035) (lf 3162395) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 135805726941351)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 12885426193) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 423388948615282762) (lf 17248936145))))) (node (node (node (node (node (lf 286725) (lf 17248919761) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 122610379350219)) (node (node (lf 385041) (lf 141304358953151) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 10268893331) (lf 3178789) (lf 10268893331) (lf 10268893331)) (lf 11215908654132681342992) (lf 8560262142083443753096) (lf 8781695141208057757862)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 279256166205636650) (lf 5436465225) (lf 59930565189677))) (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 68725718605853)) (node (node (lf 927837191354318982) (lf 17249067257) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 136354743648356) (lf 3288703019) (lf 3288703019)) (lf 8412670172896167501956) (lf 15772442787)) (node (node (lf 88520954929289) (lf 3244349) (lf 88520954929289) (lf 88520954929289)) (lf 3959840787) (lf 981897982156300482) (lf 136904835916005)) (node (node (lf 6375596059) (lf 15704563818) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 46734814781461) (lf 16980484325))) (node (node (node (lf 1237127) (lf 141303956054201) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 125355600674856) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7121298999747529801888) (lf 995415378645057692)) (node (node (lf 3422740499) (lf 3318163) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 8486430125394151096454) (lf 125909316706469)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (lf 103366442500260) (lf 15906480331) (lf 16712016041)) (node (node (lf 35736342749209) (lf 12483354682) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 14967054535) (lf 13503516619794991923246))) (node (node (node (lf 368645) (lf 141304224653501) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 10268876947) (lf 3293455) (lf 10268876947) (lf 10268876947)) (lf 7449600047) (lf 128107132035271) (lf 4058752127208773959718)) (node (node (lf 981886983952629915) (lf 3309935) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711688377) (lf 6375989319) (lf 131407546245291)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 35738356244527) (lf 14564368537) (lf 140203773485231)))) (node (node (node (node (lf 548883) (lf 15638077617) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 15302008932) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 385055) (lf 140204310388959) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 6913024067)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 58829979607107) (lf 1908841)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 279255615845777434) (lf 14027448525) (lf 68726792429613))) (node (node (node (lf 303109) (lf 16712130791) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 119856968712216) (lf 3154452519) (lf 3154452519)) (lf 35738154827808) (lf 8389369933)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 55531981545509)) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 5167996997) (lf 15638257865)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 46734747664404) (lf 16980484269))) (node (node (node (lf 40134926082057) (lf 1153058410315055288) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 44535120453641) (lf 130307497435301)) (node (node (lf 87421711769747) (lf 3277139) (lf 87421711769747) (lf 87421711769747)) (lf 103366442385556) (lf 14832738501) (lf 1925227)) (node (node (lf 2214830105) (lf 13422878792) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 14564253847) (lf 17114718443))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 126456722931776) (lf 128104447385737) (lf 128104447385737)) (lf 15235375299) (lf 1144036915530023070)) (node (node (lf 14295408787) (lf 3227925) (lf 14295408787) (lf 14295408787)) (lf 16040468655) (lf 119311039013061) (lf 128108608643271)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 14027448519) (lf 131407411962059)) (node (node (lf 6644097059) (lf 17046757502) (lf 6644097059) (lf 6644097059)) (lf 4362592287) (lf 136903762026697) (lf 16040960233)))) (node (node (node (node (lf 1335429) (lf 1153052362329948336) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15704662122) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 1810525)) (node (node (lf 1433745) (lf 1153061708850118878) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 15504023779)) (node (node (lf 17593863946260) (lf 3309867) (lf 17593863946260) (lf 17593863946260)) (lf 12953460909) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 14228168788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 6107603027) (lf 16980484331))) (node (node (node (lf 1351813) (lf 2023655) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 136349643374616) (lf 6912532515) (lf 6912532515)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 486445941139456036)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606357) (lf 6241787981) (lf 128108608430249)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 121510599237781) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 68726792364093) (lf 110512261243017) (lf 110512261243017)) (node (lf 216195324652584968) (lf 116560715481146) (lf 216195324652584968) (lf 216195324652584968)) (lf 5033730115) (lf 8523604047)) (node (node (lf 801725406134829203) (lf 3244301) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719399) (lf 468414498119122952) (lf 1062975421309026468)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 34088216215574) (lf 1695823) (lf 59930564976683)) (node (node (lf 106113677910173) (lf 14630838362) (lf 106113677910173) (lf 106113677910173)) (lf 16980123837) (lf 16577519767) (lf 16040911055))) (node (node (node (lf 1286277) (lf 2089087) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 139650862661696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 6241787937)) (node (node (lf 14295474325) (lf 3211543) (lf 14295474325) (lf 14295474325)) (lf 12819226791) (lf 119310502109321) (lf 131407143526599)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 1116998273120665752) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 11275477032) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 1117012018828214424) (lf 17248936169)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 11611218085) (lf 16912621692) (lf 11611218085) (lf 11611218085)) (lf 1144019321196232862) (lf 6241869853)) (node (node (lf 1695879) (lf 9445881518900173848766) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 15772475619)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (lf 483379) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 188423) (lf 136905775456441) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 105564391079976) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 130307766132963)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685090981) (lf 7315628109) (lf 136904835899593)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 120960776315028) (lf 69826438324303))) (node (node (node (lf 237585) (lf 68726725247036) (lf 237585) (lf 237585)) (node (lf 468400752277356552) (lf 128655343566906) (lf 468400752277356552) (lf 468400752277356552)) (lf 5570617411) (lf 12913288357382577569822)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 119310502125765) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 4161060886) (lf 7449747535) (lf 486447590205374506)) (node (node (lf 864779649745649808) (lf 15436144742) (lf 864779649745649808) (lf 864779649745649808)) (lf 16980091037) (lf 135254427353238) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 8523595838) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 6308888608)) (node (node (lf 2080579607) (lf 3195163) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 12886089792) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 423388948615282714) (lf 17248936113))))) (node (node (node (node (node (lf 548869) (lf 17248919729) (lf 548869) (lf 548869)) (node (lf 24741763391523) (lf 14630469649) (lf 24741763391523) (lf 24741763391523)) (lf 106115691405471) (lf 122610379350171)) (node (node (lf 647185) (lf 141304358887647) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 6778806339)) (node (node (lf 10671562903) (lf 3195173) (lf 10671562903) (lf 10671562903)) (lf 106114751783085) (lf 1663051) (lf 9076843046387410583718)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 279256166205636634) (lf 5436448841) (lf 68726792478797))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (lf 35738289143856) (lf 6241820749)) (node (node (lf 1187857) (lf 141304358969537) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 8634112179769926238370)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (lf 1532083) (lf 1053955576194228418) (lf 128108608659657)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 51132995510293) (lf 15906676941))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 126455112319016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545776) (lf 1135028616763703452)) (node (node (lf 5570224147) (lf 3326211) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 1646665) (lf 130307766132933)) (node (node (lf 50031738707987) (lf 3244369) (lf 50031738707987) (lf 50031738707987)) (lf 103366442500244) (lf 14027432133) (lf 15638012073)) (node (node (lf 2214846489) (lf 12885426183) (lf 2214846489) (lf 2214846489)) (lf 12685107373) (lf 16577716441) (lf 13503584176538449985582))) (node (node (node (lf 368669) (lf 141304224522429) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 116561118134336) (lf 101716705222821) (lf 101716705222821)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 128107668906183) (lf 468430992672604198)) (node (node (lf 981886983818403986) (lf 3342703) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416524441) (lf 7449731143) (lf 130307900334283)) (node (node (lf 2885984291) (lf 16912449543) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 16711885001) (lf 140203773452495)))) (node (node (node (node (lf 548899) (lf 1153052362330144976) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 15435874321) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 647199) (lf 140204310388927) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (lf 12953460911) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 14027448521) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 2040055) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 8389369885)) (node (node (lf 663569) (lf 17249050817) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 12027628456416746422278) (lf 59930430971973)) (node (node (lf 88520954912905) (lf 3195205) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 6241755211) (lf 15638257833)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 414377900465750036) (lf 139104127590605))) (node (node (node (lf 79790579942186610048679940) (lf 1121531562716496056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 6376087631)) (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 44535120437257) (lf 1062977070778040516)) (node (node (lf 102815008792731) (lf 3211615) (lf 102815008792731) (lf 102815008792731)) (lf 4228276263) (lf 15906480325) (lf 61030211084363)) (node (node (lf 4362346525) (lf 14227767303) (lf 4362346525) (lf 4362346525)) (lf 139100906021021) (lf 16577667223) (lf 16040943823))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 128655746220096) (lf 128105521225897) (lf 128105521225897)) (lf 1017924579749298371) (lf 6376104017)) (node (node (lf 10537345173) (lf 3277077) (lf 10537345173) (lf 10537345173)) (lf 11745452199) (lf 128107132035269) (lf 128108608643239)) (node (node (lf 4093878299) (lf 57349) (lf 4093878299) (lf 4093878299)) (lf 136902151184553) (lf 14966989007) (lf 131407411962027)) (node (node (lf 3615787041520735256611) (lf 10200743953) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8523358271) (lf 119311307448473) (lf 17248936173)))) (node (node (node (node (lf 1597573) (lf 1153052362061512880) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 16643981329) (lf 11611185315) (lf 11611185315)) (lf 1144019871287689374) (lf 6241869909)) (node (node (lf 1695889) (lf 1153061708850118846) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 15772459235)) (node (node (lf 13745371906056) (lf 3326251) (lf 13745371906056) (lf 13745371906056)) (lf 12953460905) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 5704933443) (lf 15906726093))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 138548666662936) (lf 6912598055) (lf 6912598055)) (lf 141300197744817) (lf 139103053766869)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 13893181639) (lf 468429893160960036)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685041829) (lf 7315529805) (lf 16712016101)) (node (node (lf 12819095707) (lf 1105937) (lf 12819095707) (lf 12819095707)) (lf 68723839311917) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 6198790635083801870468) (lf 8389492828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 468400752277372964) (lf 119859250413626) (lf 468400752277372964) (lf 468400752277372964)) (lf 5570601027) (lf 8523603999)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 468418346611163144) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 3195245) (lf 120409073885339) (lf 120409073885339)) (lf 4161159206) (lf 5436465227) (lf 61030076801067)) (node (node (lf 106113677910169) (lf 15301640199) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 135254830153926) (lf 16040911023))) (node (node (node (lf 1417349) (lf 69826438225983) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 6308986960)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 128106595131529) (lf 131407143526567)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 12482723857) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 1794139) (lf 16040927441)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 51133398294605)) (node (node (lf 1433759) (lf 1148553160883421374) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 15504007363)) (node (node (lf 84122774184073) (lf 3309873) (lf 84122774184073) (lf 84122774184073)) (lf 417827) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 12470404363979179180050) (lf 130307900350637))) (node (node (node (lf 319495) (lf 136905775325369) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 139103053717709)) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685090965) (lf 14027432139) (lf 136904835899561)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 12953559227) (lf 118761551593620) (lf 69826438324271))) (node (node (node (lf 368657) (lf 68726725247036) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 14967070927)) (node (node (lf 10182728842672787832836) (lf 3211535) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468971) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 120409073868947) (lf 3211631) (lf 120409073868947) (lf 120409073868947)) (lf 34088216215574) (lf 5302214727) (lf 495454789460115498)) (node (node (lf 864779649745617040) (lf 15704342535) (lf 864779649745617040) (lf 864779649745617040)) (lf 9298023808194401632412) (lf 135254830006422) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 69826371108926) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 6174670880)) (node (node (lf 2080563219) (lf 3244315) (lf 2080563219) (lf 2080563219)) (lf 35737416622121) (lf 8560226109437932765320) (lf 135805189808295)) (node (node (lf 3394471143134332141588) (lf 10200743941) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 33539064422427) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 12013887651) (lf 13422362641) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 423388948615217178) (lf 17248919785))))) (node (node (node (node (node (lf 286727) (lf 17248886993) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 14630920282) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117051) (lf 121510733373595)) (node (node (lf 385031) (lf 141304358887615) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 10671546515) (lf 3227941) (lf 10671546515) (lf 10671546515)) (lf 11879702701) (lf 58829979623499) (lf 9076870068535266164902)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 279256166205571098) (lf 12396576851988690042896) (lf 68726792478765))) (node (node (node (lf 73733) (lf 16510632114) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 109961363914776) (lf 2751782947) (lf 2751782947)) (lf 35738289143840) (lf 8389369941)) (node (node (lf 139273) (lf 17249067201) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 139653278580836) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 1876069)) (node (node (lf 101715094462601) (lf 3309887) (lf 101715094462601) (lf 101715094462601)) (lf 1466531) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 6375596055) (lf 16644087928) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 50583239802948) (lf 15906676909))) (node (node (node (lf 1630343) (lf 1153058410315186392) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 128654135607336) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545760) (lf 1135028616763637916)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167016476820) (lf 14832771277) (lf 136904835670185)) (node (node (lf 4362346527) (lf 12886007872) (lf 4362346527) (lf 4362346527)) (lf 12685107357) (lf 14967054487) (lf 13503584176538181550126))) (node (node (node (lf 630813) (lf 139104127525053) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 119859653066816) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 17114587343)) (node (node (lf 10537312403) (lf 3178773) (lf 10537312403) (lf 10537312403)) (lf 11879702695) (lf 119310502125705) (lf 495453140528185382)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 7449862223) (lf 130307900334251)) (node (node (lf 3422855203) (lf 16912539772) (lf 3422855203) (lf 3422855203)) (lf 69823350956091) (lf 14564270233) (lf 140203773452463)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153052362330144944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 15436226662) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 120960977551514)) (node (node (lf 9961593105864873607174) (lf 140204310257855) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 18143619768329) (lf 3195179) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766697) (lf 12175328513094859710530) (lf 57731273498697)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 14027432137) (lf 13429788191944845393964))) (node (node (node (lf 1122437) (lf 17114783975) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 126454038577176) (lf 6912548903) (lf 6912548903)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 1187977) (lf 17249018049) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 12027736546106338197510) (lf 59930162274341)) (node (node (lf 119307817394325) (lf 3227973) (lf 119307817394325) (lf 119307817394325)) (lf 12685090995) (lf 7315497035) (lf 136904835915977)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 50583239688212) (lf 139104127590573))) (node (node (node (lf 79791760533807327459983364) (lf 1153058409375531192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 8523604059)) (node (node (lf 12013723795) (lf 3178765) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 468418346611163204) (lf 1062977070778040484)) (node (node (lf 120407194837147) (lf 3277151) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 15906611405) (lf 61030211084331)) (node (node (lf 4362346521) (lf 14228185172) (lf 4362346521) (lf 4362346521)) (lf 12953559213) (lf 16577716423) (lf 16040943791))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 136352327729216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 6376103969)) (node (node (lf 117108525703317) (lf 3326229) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 114912455598217) (lf 131407277777063)) (node (node (lf 6241361947) (lf 1105925) (lf 6241361947) (lf 6241361947)) (lf 136902151184537) (lf 16040730831) (lf 131407411765419)) (node (node (lf 11208532131) (lf 10201735192) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 136903762026649) (lf 16040960209)))) (node (node (node (node (lf 1204359) (lf 1153051262549885104) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751483038) (lf 6241869901)) (node (node (lf 1302663) (lf 1153061708849987774) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 15369789635)) (node (node (lf 17593863946248) (lf 3178801) (lf 17593863946248) (lf 17593863946248)) (lf 7084346957107568115856) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 5704933395) (lf 15906726061))) (node (node (node (lf 1105927) (lf 141303956300009) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 139648178307096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 121510733455517)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 3984766962290204688420) (lf 138555109113976) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127007486189767) (lf 486444291670442020)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685041813) (lf 6241755205) (lf 15638241481)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 68723839311901) (lf 121510330671253) (lf 61030076833871))) (node (node (node (lf 7379382255801213173892) (lf 8389492796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 468396903785332744) (lf 125356808634426) (lf 468396903785332744) (lf 468396903785332744)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 468418346611146760) (lf 1892455)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 4161159190) (lf 5436465223) (lf 495455339820105802)) (node (node (lf 106113677893785) (lf 15301927012) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 122060287819926) (lf 17114718415))) (node (node (node (lf 1679493) (lf 8523726942) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 119860189937736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 6308986912)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 128107668971721) (lf 127008828350631)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 52233044189259) (lf 16040927409)))) (node (node (node (node (lf 1597587) (lf 6577340466) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 17046839422) (lf 15369314469) (lf 15369314469)) (lf 35738356260913) (lf 68725718605909)) (node (node (lf 1695903) (lf 17249067261) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670170696942895236) (lf 15504007331)) (node (node (lf 101715094462613) (lf 3178813) (lf 101715094462613) (lf 101715094462613)) (lf 417811) (lf 129207314800843) (lf 66527500509225)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 1744981) (lf 139104127639757))) (node (node (node (lf 581639) (lf 141303956185305) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 116559507521576) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728433) (lf 139103053717661)) (node (node (lf 5570207763) (lf 3260675) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 15503777987) (lf 128108474425509)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (lf 12416491669) (lf 13758980293) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 120960574849172) (lf 69826438291535))) (node (node (node (lf 630801) (lf 68726725247036) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 3615931174303144902723) (lf 17114587355)) (node (node (lf 10182981046450943836164) (lf 3244303) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228243495) (lf 110514274869385) (lf 495453140528414790)) (node (node (lf 837756402579759250) (lf 3244399) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526441) (lf 6375989323) (lf 131407546245347)) (node (node (lf 864779649611399312) (lf 15704580202) (lf 864779649611399312) (lf 864779649611399312)) (lf 1564735) (lf 14564368585) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 69826371108926) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 55531042086981) (lf 1859683)) (node (node (lf 10256524826167014998022) (lf 3277083) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416605737) (lf 8560262138234951729288) (lf 9076870068535266394310)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 1712209) (lf 68726792478821)) (node (node (lf 15235113123) (lf 13422960712) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 414381199000682522) (lf 15906709713))))))
set_option maxRecDepth 524288 in
private def p2458209 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22945a989810056009c5cd825696a707041b68b5295cb00041be8ba5133a073c41989a507be070409f80f712ee25bc572898117161c2c38d871f1332263434984b90dfe1ecc3ea87d30fa2028c4d681bf1753192c43b4ae590662b925d3c7d111292e961be89a5171a260407b81cf13120f7c09f8ae510622e825d1c63d10d12b964c483df027e2b945d0c9ad07ee2e82572c3df038204fc572899516ca0de45d0cacd13092b964bb896f0cbe182c30885dd037e227423385410ae22b942924b6586be07045b28b53862a112a000c001134a0df45a94b9f8bc221325a4c02d00522d225cac729108d2d4e4168b951302073c4c4836317161c2c5a94b9d905a00ac0138257039e1c2c4c488a506c621225cdc82d0e161c5c4c688a3173317944234b97915e26225cac1cf13122dd61b6874316e92e4e2038acc97231d0c5b9400186fa067c07b8000971f193c43d4b578c961762000c00113022d5c419899d171b1c545c54b57800226045c5870b0e2a1c6c38f899d1332263434984b916ae1bfa5c5c02b004e095a5bec6610bb90006030800116fa20cc418899d135a0d5418d814711f622e446e86db92ea25b443d88790ace1b6a5bec02d00520d5418c881b103a0c6c4c28b89133a073c4c4835f077a2df44b7802506860d1410f821101d626640118b6b097e1c645a3898c9713073c4c4835f077a2e244cc821f06852e263868b6a96f30f244354937862a113244dc97712de226c33386690145226e4bb896f0bba130437d80a30816226a36dc7c1011d0df61be8937130203dc1a886db16f226925c3c36d16cd2de6416870b039e26241b68b528db7260436d883316f226725c2c65f112d2e0e3e88892970319a45bfc7d901452df62d589908db71c2c4c0822516f226740e789890db6266438c898d09721c1c3d987d10bba26b45bdc64b10fd1b6e38586da96f31c2c112870d1332073c4c486db862a1b6a5bbc3d500fd0df649b819f01ee0d3c1a8837c96eb20b45a94b7386ce21325a2c54f0c8d0df608581cf130208944c4837d106626744858999062a1ce436dc35f043e09c21bec989130208940308975000225b41be8985028e23ec45c88dd0db622f44ce82351216023c4cc8b3b131a0d7c1de88c08db708944ba896d168a1cb4047823513390df64c48981044a25dc4b7802506fa1b6c45e899d07060ea41af890b1332087c460805704e9242e3408b6a918325bc012821f0686209419483270da2122c01148bd805a009c5a1898d09a61294382867f0d262dac4cc46db930200b4013872d133a1d144c684d30db62dac39c899886fb26244c0822500c625d4001896d05b20df41af88c1011e237446f88b9117a243c4858283046e1a245b58999043e1ce45b8c31504e12dae016802b0d692446412834291830b644c4822500c60184001800112222cec4c68b43133a2dac4604b6d8cbe17725b5c64d10f626b45b2c8a116e124464c4898106be0b64112806300c2000c0008b4516d62d94460c995029223fc460891105061a243db86df094a158c2ee887f0cbe26b25b2cb6513422db45b8c9a916df186442c4b6d80560f4c435877d0f322cc44cc4b6b93122604112897712de00944ce8b4300ae2d9e18a8276968b2d145b3899c96d312a436f4b67805a00ac59d898d0e7e266434086b4968b2d0c5a24b658f6e1a2436f84a5095226345a38b2f13212d664b3890a926f24dc1128b51134a20b438580f706a208bc5ac899c96a31c545a8899c96c726345b0c4b9168d2d7e24b850296bb1c8c423493781ee067c112822b045e26745a1898d167600164ba802d004e00144b6808f11be22f449b84af09a52d6e3cc886a968720cc016802b005212e45a389910b56206435a8b4296b32ce44c6871d13321a4c3808b578f661f4443c89ac96ab0d8c5a9c8af10912d4638588330e361c7c4cc898d0d262d3e25c8704969b259c49b4b4b8d12207a5a4c5930b552d1e2ef85da968b2cec4c64b4393321a4c392870496831f4440a4b3b805a009c59d4b3f8b26264259ec3d308992cee269855709ad2ce641984b90bca176a59bc8ff12c2244259ac54b00fd2cce23e86b496631a043594b2f8b26207a588c54116212cb62f085d896571b44367854d0f4e01fa594c6d10d9e153424d4b1d8af22c72593c2950ef52c963e980a296471f243bd4b219056209a58fc6830efe1d5a58ec2f701452c6e41488a311252c6634f8022962f05540ae815b162e008c144828f00fe14440514b1782aa056c28a851b00fe0a140514b158a420a540114b138d061d72588c54310d12c3e14283a2961b103c20680a296171f5c584c89f11252c1e1198235160b2b140074b0381aa16a2580c2030da52bfe418840f0cd2227257ec15d0c152bee20283a095f311f42d34af7845e0d5257ac54f0ee52bce3b3882695e320bc577c69b104d2bb6410877295d718e403f4ae986560cb40114ae78eea1dec165854300fd2b963f187e101452b8e46e8ae180d622e44684adf847a0be256ec8b3001d2b6e35085210ef12b663bd8ad78d421a8c0114ad5801e01ac4598969119d2b4e46d896912811e7e3d0879f00fd2b4628f8acf8cc61822566c325077a0e82565c3f710f12b2625c85d4958f146c2364ac5811e22dc4b588dc958723740474ac188ca118c3b94abf81d616f255ec0f10b79) (ReplayFast.packedGroup 6 0x178c2ed4b258faa2c925a1c72b0e010d4645e898101ee00ac0138351181a26745a1822504ad0d46000897d0bce22f44c08b7f01ee1c2c1a8871b0e2a26444cc899d0d2612e437f87d517fd303645e89810056009c11782569183124401148bd800225f445e85e31322018c0168029171a16bc4d486131181302e3258b8497eb2d244c848bd981622f25e5c18b0a9e2f2a45ecb7f17ea03dc45e85da9817302c000897d01ee25dc01280f1026e16ec2de85d90316152c0d8807f03b6086c1e7834a981700041b2897c9813122c3684c07861e09e25fac00112fa03dc2f385db180e00044be80f700a60d942f3813901e2264407184b9133a2ffc485809d13321cfc5fa4c07800225f407b85e70bb61c2c000897d01ee014c1b285e70272038c09d8bf5036217625fac97712de009425a84b10146008c1088b8b847209d25b5c1ef068522f64c684a516d6267425f88bd131a0094385871913321a4c10f8b2896d71c4c45ec02d004e134a129c7d30dfd018e12988bd17ea1c2c5bf800112fa00b401383651302018c5c5899d044a1fcc390872b133226345b584d30cfe129438448bd84a622f2602c9a10efe2662129c00112fa179c2f1898d04a626425fccbf90bb9300616b842884a703dc0168029004e16bc5c689a9115a227c4c489ad170a192c33682530bb92ffe4bb896f169226542ed85d90cc215dc05148bd917a2fd607b802d00522fd44c88b490b5e265431385d90cbe26a432589ad170a22b44c44bf5800225f407b80f1026e16ec2ec81c10c262f66325867696a30b1c03f48bd96fe00044be836513022d44031899d16fe00044be85e7117a1c7c4c64b5196fe00044be83651302018c5a8899c97a30fb443c4bbf8cfe08943804b5196fe03dc45e8b51044a30042ed48bd81ee2e2c11288bc976b0da44254ba586d221225cbc7cb16352dfe5bf89a4970b0fb443d4b838056009c117871704ad2dfe416800112fa0da42f48b7f10990186030899c96ff1d0c4c0870b0056009c5df825696cb20845b1c21f0e721b3a490c96b12412b963d583d910d523064bb802510da21a444dc3db07b22e9236dc695104d134610f87390d2a1e4436743518e2a1c7c5b14253894a1342002c55917a1000e36985b7069100065cb89a500062fd44c489770052009c0128001104620cc418899d135a018c4c0811906be070400289a907a621ac436844d068a153c187818f00fd00160e08b97134a018c4c0898904a621ec49b83a90cde2162000c0f7172e269407d800317ea26240008351135a00144d483d310da184c36d899d12ee25bc5bf840908162ed45c146db87a600b401488c1121626645728bfe800b009c0148bf5131204640e0810b171a264400280630db626041ef835f088e0ea45b28b84800b07044bb896f004a26745b0898d000a015c4c0835f062a1cb422582770812226a002c71f16762e2c11580048db7070403186db130224dc1d483bd070a26121a8c00306a124de1af893686a3009c01480f717ea262408c81c104a62f6443d42538056009c1ef835107ee26141de8449088e0bec1af8252974b1ea403f48c180c626041af88c080072fd44c48003115a26a25b1cb631339000e4c48003114e26b25c6c02d00522e925c4c325077a0d0a36dc06313020c6440d831b17122612031c22f1719000e0138029172e269408c898901f60004602882310662674001835107ee2e344c28981077a0d7c1a188c1043e018648589988007018c030800310f221ec36d87c10f6a236c46e88b51172247c48782830cde21641dc831b071530164c4802700522e5c4d28119038203dc0158bd910f621dc1ef835107ee1ecc4c283bd180626045c6825718022674385871b0dfe1a4c4cc4c0386be0c542214c018056009c5c68257133a1c7c25c898c97b300b401480270c9619c433785af132217642ee85df094a2f62472c08f118e23925ffc5af13212ff64128774975b05743084b97972e2eb42f0899117ea26240168029178316bc309862717d226a25c2cb8513292eb607b8b97105a211c38585db094a00b401384d3131a2f045d64bfb88c2130a5fcc6f7104d2fde3df8876972f2e5c5fac029004e2fce0e7811897e3192c33d4bef879221ba5f6c15d074d2fae3d2807e97d30f4c4364be78c9621ea5f2c79110212f8e24b86cc97c31ea45e54bdf8d021b7a5eec6810dc92f6e33387e511252f66268898c97af12e437f48c18e161c4c38688c0970322545c0889697ab0bcc0514b7f92ee25bc5bf4bd38ca619ec5e8c55b10ed2eb601580270e161d1c5d64bcf86c6212a5e0c82d0bca2f025e6c74310912f2e3d5807e979320b45964bc78e82211a5e2c7b50dd12f064238b3917812f0e4b488f8977f1ca43a18bbf13392f064ce8747177f08bc4c04bbd8e8e2dca000c0010052009c08c4bbb837a10625dcc87b0ace21e25dbc65f0c152ed633380a297670c941d048fb92d623ea5bfc895112e19a43338b7e84a7094c4c04bb187920e825d7c3410da52eb612b89809757126403f4ba1875e21625cec65d0a3e18425a9c48d0b712b964bb8025114221b4435863d0c7e0df63d7807e8003000457281cf13120f7c1be813f16a626745ce8ba0974b189c2d74b9d974a2e744c04ba5914a20b45cdc73106da21225a9c98907be04fc5a98ba091832634460899896a7)) (q (ReplayFast.packedGroup 6 0xc9c194802308da129425f8a0f191f08bc3724c8d936625dc05285bf01aa046464681cb15a9323607c8114990726cc4bb80a5191931ee37189f318f2285c38d82070412080c5098683136625dc0528c8314361dfc358846f190e27bc63d85df13fe012c23d8473191b31bc42a806b0c26233c2df88b501aa22cc08a80f9001d31ee6438a0318f60ea4645c62710b9321e2f385e313fe312c5014c838dc627cc63c8a170e36081c1048203142626cc4bb80a5190627bc2f385e313fe280c23e8c7f190e03542d785ab0c5232262ca859715a9321e05880af02660d2c1a380f707a60f2418c89fb13ee32161f0835699071b8c4f98c79142e080c5098c83190a0ea41e983c913f627dc0e783e1084d32165098093136e0d0c1a58823104a0c9c2d9886d048221bc3f687fd113e22b43808a1f13f631845074c7d87520f4c63e89fa9907042c38d82070412080c5018c7b07520f4c4fd8c7f18fa26dc4bd80d518e20d1c2278c81864e0ca40114c7f8d061e0423f86b098fb073c2158251023131ee036897b06860d2c19480f498ef1a0c35885af0b4e1e0463b4c798dc627cc103820914261a0c63485e50bd217844ff89ef14061c74358877d0efe1e0450d8c6d0c2616bc2d38c778b2a31c263ac72911522122623c0b50166311a639cc65141d31c64d98977014a035c06d8ad498df18b442a4c6d915221a2635c31b103d230e0e789fa8dc7080c05980af0dc6283c4618a170e620d9c13c4c698bca17844ff847d1405318e1f6835491871b8c5078203016602bc049806f11861cb4139822504760a6413c8a130d4e1cb46328a1f016a02cc049809100e201bc6318c6913f610641f6835510f20c6418d87b313ee204440a87b110c60e7a634c0f70e5a1a0c353807112f620cc63486b10e3227fc2ef84b915c61774250864b08ca21dc3d986fe98d302d4059877d0efe205c4568a1a98c70d6c1f68c6297f325ac45b4ae3816a02bc39984b909f924560e688c795c6023a461c2030dc6283c05980af0e5a09cc50986a718ca287c11286af0d0602d405988c3118e1ecc40a88ad13f60fb45c2835506b6192c18c80f710662fe2463c7590eae21dc43c8acb054a079416d828108a614ac329864f122a1434463893e9187284c35786830d4e25dc05a80b3014a01c40378a1b0f62215442b862d102214dc15887b300d61d6443c8acb11ae079416d82811186244a632c0b5016601c403787d1168231763d8881098af0ac4155842a8dc7080c63286e318ad316e3ae87590a5e1432371ca1318b61a0c35380b5016602bc038806f06be27ec6308a1f113e286c3d8877f18ba1ac44ff846f0e8a13f413986e3102131863da8bd098bb0d7c4fd8843142e092434189b312ee02943bf885510ae1ac46258537076e0ed42398a0300d6318446788d10f721edc45a88b911b624640478301038e0fac2144c5b8d0602cc057826f04f208943f986e10f6a287c44f88a71062286c4fd877f10aa186442b8613140e0ea41d7865f0c1627dc44e83990685315e36b820314261a0c05a80b3015e02540498c6518b61df43bf87831026205c50d87b30fd21d0c3a2886b10d2315c62e826e98af27fc63282490d061b8436f81e3094e315c31a8a0718d2207c1e4831b13ed31a64d989770b36003c45988b51206082a62bc9ff106212945018c570bba319e09585f298cb1c343878a1718bf17944ff4c5b94261a0c3588a130d06080c2378c5f13fe11f45018473016602bc62d826f044a1b843d987b50f721edc6328a1e98b7284c341820308de317c4ff847d140611cc35380b5016601c40378c610f66204c62d87b098cb178c41889ef112a0f7c4d98977014a0d541ad81e7063e03ec5824c5b8406316c1af8c6498b71ed450f883118b53196049809108220f24192886d0b660d22630c6df0dc2132425485e313de318408b81cf18c70d7c4fd4c61936625dc05280f901f62c1a62fc0b5016602bc3a2881504e613f4371c7b3044a12943714c5d844a1b8262dc7b3113e22525a0c0b50166227c5a04c59873e27da62bc47d0cbe281c62ac59318a718542d34c51919e01aa627c6df141d3126325864f18913136203844898971c646214c498c12281a56ec8b515b9311e3be8816988b13f44ff4c4388fa1ac2620c87910f6159c32a8c3f811e1f0c471895112c530f61c2881f018e052249dc969127530ee231853f09412e8e4568c3916ee1ea45d14c3990da21ac31f8be0986f033c0844b7787ae2dda61ac5490a8a1b32619c7d5047e1c02618cb110a45094e2608252985f152c24d4c2d906630ae01084bf0dfe1c143ea82409853152c2504c278faa2052612c7d1141d308e02180470bb930860378071016a1ec440b4c1995061c745534c15982a1eb43d78c18983f1c2c0198035131e1c5c38e899f1336307634986d0983730543d587a918332bac03f8c1787ae21b260ac86910d60f545754c1380960462608c5e11521303e6078a7b0e3a2912607c70f0e2228f2606c5d909c217725e0c1ad03721122575c63b15d52dfe2ba8569102922f63eb858d10290d461e9834480c70d444c68b7f117a260438f8c0d1312018c000897d01ee00b4014802709a612945ff8bc1132130365bf88bd13020d444c6871f000225f407b802d004e134c2528bff13222d244ca85dd0c96197c5c289ac97ff) (ReplayFast.packedGroup 6 0x178c6804ccd8efa2152660c0b5015e1c2c38c8cc0996f33a404a80910c6a19aa648c44913f531ce2528cb6916b03ac1a4411f80da01c432f86470c96184c05a80b3113e32ec08f881710261ecc3e88c91141e284c45a89fa919f1d0c67548b58d121c2c4d98977014a1b8436f86750cee155c0e681c7045e08d44f9808f0e8a1ce446d89ff141622d42638585119e3334358411f99d201b4038865f0c8e227c65d877d0f46282c67b8a1718e6192c30980b1015e32444fd811f198e27bc680c0f1027931ce3718c72823f324403680710cbe191c3d18a0b19ee285c44f8cbb14261a0c3be8ce91062192c30980b5015e34046738b410f66283c38686df0d62129423785010bb616f44ff80f7023e0354264811513dd34064fd877d0e161ac423785bd198e33fe07889ee99fb03c41b94cf780da01c432f8647113e32ec67488310bc2211c3f58a131062211c3948a0f0d121d0c4f9870b112a0f7c1178cf70bb633ee07b835a99f3334c4134cf7941e12943724c91812a01c432f806d0c8e227c65d8527142620c405a80b3016233dc6738813112a1c2c3be88670f460f7c203844d141627dc341831b19f2283c39689f306ae1acc35880f70dc611bc2ed86eb1922209a67cc31b06be2bdc4f94cf78cbe01b40388647113e02cc058889107a61122675c94d13e533a6038806d19d2197c3214ce999aa280c325807100da287c32186030c0a33a43c980b5016633ac67accb5102533ce3b683a699e317a45da4ceb99d61e4c049806f10ca1fcc3bb877303fe209414b83a119df0f7c43d4ceb8f2602d40598ce70f66205c4568ceb13f533b610f827899d70fb443e4ce99426287c30989b312ee029443b887b0f660b8c3dd87b5141e339450b86770336023c46d88b5119e339c38587210e56282c4ff868318fe11f45998c4b0b5e0acc0b8806a99cf02d4059881510c22042672c0b5016622a4671c729102933863be86b099bf12e439785e50a0133762f2884c99b71a044a64b95905a2e5266cc7930fd1335e34d877295e7024c03781f115e60a6266ac07100da1922669c01d003e1a92668cc7b0dc9333e234846509f933363c1806a963326dc4bd869d1631332e40a88170fa21e8c507870d141533264338448998f073c33b4cc587522162661c3690279330628189fe997f212c2168093012232f61e48410997702d405987cb0f26204a65cc1f5104d32de3d986de996b1ecc43b4cb38c6a1822623c77f188e22a450d4c83990627bc2f48a1714261b8c64189ef0bc6280c34185e7196327fc657c719166532b61d4886e99570d9c4244c698dc631a2639ca130d061a9c359870b0e1a31ca654c831104d311605a80af0e161c746224ca780e201b46544c8394261a0c3718c83194e285c634cc690d6d32a62d98642994f320c3718a130d061acc35b871b0e1a1c6423789f3141e2b8c4ff4ca18a4a1822641cc830216284c04a807100da25ec3be877f1436328445689fb039e21bc30985b30c8619dc07a864b003e032c652c5250c21328e1f38b8e9943320c3be8a130efe21ac50d4c9381921772643c89f10d5320e08580d514261a0c05a80b300da25ec1d48c83142e324c3be877f14360d0419e83c907a6321c4fb89fb1936287c44f8c951026184c2d987b30fa2280c07a8a0f0b52032436f8593094a281c5b6c83116d9326e1f38c99839e109a64ac89f10d1324e6418a170dc6284c3418341067a1acc643c0b3015e1c2c38d827913e5320e08586e314261a0c036897b105a178463480f5066e007400f86b70d4e284c05a80b30efa1dfc50d88a9102e1ca4352882698f708bc4f94c798f6a1b7a63bc31b06ad30f63d9894d845e1b8247cc3df07ee11241e189f691731ed437048b788f61ac2459c64b0c111b8e37189f318f2285c103820914261a0c4bb80a518f631dc2f385e306c2321c4ff8a0313f61df43bf87810d5e286c45986130c2a18a403588cf10de21a445a83a90792227c47c89f7143e0c6c1f08b850caa30f2459c9b312ee02942d785a7017e16542c9800f116622dc45a88b9119e253403581cd02ee19f433b84270b060fb41f5865a98ef31ec63c86e313e6081c10482031426320c5018c77143632363bf8c7d8c4e215263bc2030dc627cc104820718f231ec6418a0313de285c38d8a13012a01c4036897b18fa035419e80f5003e02dc065852518fe26cc4bb80a518ee11dc00788b3116a233c0358629039616a42c98a0717b2184263bc6830d6231dc3be861310dd31f65098c79142e1b8c4f9871b040608241038c7b1906280c63f89ef0d4e01c44bd8c8d08de128463b844f0c2631c463e8c94991b31e437189f3040608241038c7b190632346498c9590da22b41b94c8d8dc627cc63c8a170e3631ec5098a0318fe27bc103820904061a0c04a8091136e01c403686130c86325463b86030a4a119c23b8c7118fa0d244118c370bb9320e4f789f3142e0dcc38d85df13fe012c50986831932326c2da85b31906286c64686b10efa22b44384c8d88f611cc6464c838d061dfc42a86b10a6e11cc6414c9b8e36284c34183491936286c3bf88550d62327e3098c9d88de16fa64dc71b14261a0c64d846f0b621ac43be886e9937025403885bf192218d42934c9987520f4c50d8c978efe215a64ac9f319220d24649c3d306e532464db897b104a))) (q (q (ReplayFast.packedGroup 6 0x177407b8d611a2a1b5c4d980a5012a01c443c835b06ae1ecc17082250636310438489f70e96346c58c4d158006287c579811f19b217542ee80f71ac2024c048806f12f626dc5078ce710ca218445689fb0832318443c835714261ecc18d8d4113ee2b5c0818d2a99cf283c50f8d5d10f133660018d6f15e6287c08f8093012a339c3d987e90f26345466c88ad1ae32f444fd4d15941e12944db80950e161b7c33f8cb71596209c2618d1513ed339e50784a515e6339c3858d7110c21e8c6ae8bdf141535c63858a0f094a02d4059809300de25ec4db8095102622b44fd8c611426350433f86a10dca130c683c22f1a0d350641387730eea14840fe8d409adf2bcc08f809300de25ec4db809500e212fc6b7882715d2357c30885250f261f243ba81fd052d35be37586f319cd000e579811f012a01c43098831000618d444f8cbb1996313c50188971a62283c1ef87b319d61b7c37084a50baa17746b580f7044a02cc0578091136e042411783570bce04ac4f9881d13fe09dc57c8739141535a607b85dc800720c4579811f012201b44db809500e219246b480030f661f4467587cb141e1b7c25285d50bba178c6b6c1091ad7007c0668ca48007047c50d86131a62229c4fd8ba1000627da6b4cd491ad2283a6a4c70d0e26282c4ff85df1a9135a6418811f012602443e8889d1a62229c6b3c003082135963b883a69ac707fc56b82989ac30f7c05980b107ee0fb44fb89fb0786110c0958d2a991f047c64788969abf02440368d5981a2057a6a9c833003e12fc08485dc9a8f25ec4db8c81104d34ae04889b7021230dc67fc0cd074133260e7867c95e701b40388af30c8532fe4198ac895e734ac6a98af3140e047c4bd8071197e313c50f864f1066175425f84b9093a16f46648cfe989f227c3e88c4e997f354c5038d47197e20c46ac8a1e9a8f354c6a38a06997f283c6a98a07023e357c50f88930f6632fc50b8d2b14161a043868af3023e1b7c25285d49abf193c43b8d5d816a02cc3d987b510261e4c5094d598c9e21ec5c288f913f532fe6a98af3023e35646ae8a1f1052225c42388930fd632fc4354d5d9aa6281c3278d591aba21da66cc0b50166024c04a8ce719b2205a467c70b119d357605a80b30f66204c67287931ab7283c3da8a1291f302cc05888f89ab322a46a94d57816a02cc3be877f10221f245094d5584761c026a9c06d00e2191a577c83315dd34ae03680711a56191a6a8c22f1a9f012c12b4d498e161c4c6a44d4d8f6621e26a5c3250db52d7e39d8b5e9a932d7c4ff4d2b940e34ac6a3c89f115a287c4fd8d3d8c9e2e12695cd3d1a552d7e05a80af16bd34ae05a80b31a55350657482969a7b1ecc5038d3d0f9635025f1c73717c535163d180b5016622a46a1c735102d34f63d98a071a7a1f446a0ca1f1a7f193c43b4d3d94261e8c3d98af3023e02d40598093012a283c3f48689113e205c38586df1a77129469cc8310ba932f61e98cbc9a6f1a4c10f87270da134d623785a69a670f9c43c4d319062224a59ec0b301620d8c59e4d298d061aca46fc8df011d329e3858ca69a4f1c843664ca7902a1c4c6124ac5801e08ac5624af3940e01b403886430c8e329c2f18af2989f20bc4494af395e6313c2f08a169a431e8c6434ccb816a02cc3858cca989f349c50f811f113e177c41889ff0bba224c69084a50f661f446758c4e9a4f27bc3278cc9816a02cc05886130cee21dc43d81cf0f660f7c4fd88ad19912bce2f185cd15e6287c32789ef0c26349c4568d289a4f02444db86131a4e34be61b8826999333244094d2b8f46204a693ca1f13de02444db8109003a03346938d2b13ee34b61fb887a9a5720941d083c31a53331c4fd4d27904a024c048806f0832106c1e183a510d61d9c14c4af3823e2bcc4fb85cd113e225c1ef8d2581ee31da691c3df06ad348638587131682283a579c091136e178c2e68109186e03341e48349074a2bcc6434d1f812226dc07880eb0211000e038806d0006191a689cd13141d000e64788830006347619288268007286c412806d00e2192430989b712f63474509885510b21dfc1d48a0b00061a6434b83a502ba008a68ec8251436047c30989b712f62b5c0ae86110ee233141d24d1b803e05746524c8f9146323a688cd1515d1323e688811f016602bc04989b700e201b44bd8a17113e286c32386491a361f2c44e8821104620bc1cf83a1141e0a54303815d0046091c3b9877d0ffa1e44505870d0d021acc358820308de09cc23689f3094a323a68dc0031a330c941cf40039426184c049806f053207fc0fe81f110aa1df43bf80031415345e1a28349043e0dca68ac52115b60e743084d138d26282a688c8651436343e1d48d0d8c262162680c0b1015e0da42f78d009117222c3b94d0b81ee034a684c773104a0e82683c74513e53416117835899ef284c3e5881299d71f443e58a0f0d12284a65bc72b0e6e283c3408a0a823f33ac08f8cb71436287c325861319ed340e3408c8e99ef02cc058887b170a0f7c4fd8cc5089133ae08f864b19d6285c4578a1f170a27ea675c11f012a024433586050c0632dc50d8a1f0c96184c41a88b119d610cc21d809300de21dc43d88550f660fdc3be89f707420e8c412832b0ee60a62675c11f196e286c50f864b0c2602cc058887b10b20f7c1d4844299d3) (ReplayFast.packedGroup 6 0x368c1ed831910da30e46cb4d7991462cf46c1882d1b1e365461183df161a2cb43ec82e91afa36843ff88130636368c3c989831af22f841ed8c389b4708bc1ef8354965b2cf44168d8f165a028a6d0c735153e295c6cc8a429b3f084c3674d9d88fa314a6cdca3f1b330c6c57b4d979ac61df443387a90c86063c1a48d8184061aca596c8a3105a19a444987b303722cb45cb8d8f184636546c185dd094a2fec2618469104e365c6438335065e35fc424870b0e86360443486131ac61b7c5448a951b0a29ea6cbc7b30efa1e8c3f5884906ce36046b18c0f0dbe2a246218a7a9b032a7c53c8aa114861a2438b86de984720b46c78b3d1146197c44b8893172e308c3ec80a3036a06e430586110bba18e46c04d95905a363c59e88a30fa2313c5ca8729112a19a42e1870717ab01145ea4d938b26169a6c8c7d9081a22526c7c667161536266b18d889b1b0c2c3ec88149b17011417982409b13274c59789ce9b0f00c401a85bc9b0b164c57c4d83905a17945e34d8188ce14926bfc7350da935f640788150f5216426bdc689165d35e66b18a41165e28fa6bbc5e10b751ffe3ff85911aeb151c4344c698a8e204a59ec8a3105a000c6a28cbb192a282c6ba8c69112a024c0488b3d082131a63be8a130d06228c4168c689aeb228c0018d73879221b2634c7eb18d2211a6b7c669112d35b64f180a29ad7225c6b3c1b90bb9358e34086831551236e4b488da9ac3118c2924d5d806206345f0489b9336226a6a0c031006a16fa4adc96912b534be6278a1e991f20a4451884699030ea442e4c4192f626dc6404be5816a02cc3e48be496bf17ac5af4af3873a209a574c7db1125000e08f8091136e000c50b882d1a8217a457485dd1a5e047c0018a1715e62ba46a08d5d023e2bcc6208003142e20b457485dd191e283c412867f1a8217944ff8635140625ec4db8ad70d2a03340648a0b0c221c3c3b28b330406000c50b8d41188202d40598349068e219442288169abb20b42ee85e9012226dc04a80711ad9323e04a807116321a6c6b54ae98006285c6a085e5188220b44db809515d211a46ae4ae98006285c6208af3105a047c4bd89b7104e35843088d5f07320e745748393191e12fc5078d630f262b6a6b1ca1f0006285c62080b30162284c3da88a9089235c26b0cc410006285c4168d410bca26dc04a84671abb35bc2614d418006285c62088a9023e000c50b882d188217642ea884b108e35bc04889b71a820da40844d41936e025400f8741098534564558b3c988331040018a1700da01c42f086489a2322944254cd587ee0d5a668ca0b19231dfc42a4c4195e633540018a17023e20b42ec8093012226dc04a80711a0227bc0848c37019a310450f88271ad618443b5889d1a6222946b34c41905a1764066809500e232441ef83f7188227da648c82d0bb2033450d8c91197f22bc5e74c9190e6024c048809500e227ec20c81cf188227dc1d784269883346c1d3882711f31dc4308400391f2000a58ac5df197d2306049806f12f626dc6b140038006287c50d8613118202d405980b110aa21643be83a910261ecc43c83df07da3242468c0b501661df440988170f921c8458a8a129183286c0368071118219240018a1f0c26215462088d113ed31063be86d7136602d405980a507ee0c6c56583550f660b844088c410e422c563bf8a0a91a31df44198af3012601bc4bd89b711a2282c3bf8d5714261fcc34d8d4091a325ec4db86930e42209c366849115d123060018a1f14362bcc08f806d12f626dc0388613141e2c541ef83ed07ee27ec4fb86491a92215442c877d075223044688a0b1a2a334433f8689104e34445094d15812601bc4bd89b70f661ed450986951a81234615a83a907ee27dc1f689fb07fa0ffc1ef89b3014a25dc340878919a21efc43a808f11ba25ac468806b19cf05cc33b4cd1816602c422186e10dbe08bc25289f30bba0dac69548c18efa2bcc50780b11042208c1d0839f0c0e05744608a0b0d021dfc50987730f661b841178c0313e523065078a1f012625ec4db809519a21fa43f9829511821b32668c0b5016620443b98739142627cc65bc6890f6a253258acb1501ee286c036807119ce19244108a0f0006287c579811f016a02cc4db80950c26352442a885910f21df41d487b30f6a204450987730eea181c2908d150b66175c25284c30e8a32dc6684d158a42208c4bd89b701a6008c0f8834899cf283c0018a1f14362bcc08f809300de01b44bd89b7012a01c430985dd0bb219242ef84c308d2215443c877d0f661ed46a08a12962b283c0018835162a22c40018a1f14362bcc049806f00da25ec4db80710c26192442a885910f20d6c1ab877d07521ecc3da822f0632284c4f9835f1a820d140758ad6962b208c4108003143e286c41a8af300da25ec4db80710c261924458885510b221e41ad83570efa0ea43d987b5045e0c6c50989f313ee1dcc3ba835f162a3366075834491f3000c50f8af30126024431a8a0319b220844118833141e23e44fd841907da3184509879319ce219468a835710f20c6c3d989f70ee6181c5d84d1595e626cc052897710f21ecc3df87730eea181c13d83a113ee0c6c1c5887b06aa068c06086d9160e165440f4ce7943e23e44fd83ed19cd23e650f88ad11f2339a66ccaf30006287c08f8cd90baa)) (q (ReplayFast.packedGroup 6 0x8a4a5c9d3004525264db8022927b26d401140998132008a04bc0970045011e0238022808b011401140418082008a01bc037004524a64b780228137026c01140438086008a035c92900d5003e494800e91df24a4477408f92a2023a46ac96111a923164b088c4917f258445f48bb92ce22ea483c967120d23d64b388f491d7259c47548cd92ce2332487c96b12a924364b5893c920b25ac48748f192d62412474c96b11d123664b488d891c725a448648e192d223c22cec94b0b3923664a4859c811f238c04748d591c2023a035c8d900d5234e469806a918b2354035400f918a003a45fc8bf001d22ee45d800e964f1a8c5934b3d8e1e2cf2616c01b185930ae00d8c2a960f00f45834bcb81622f2a67cc0d119f1354e00d8d52983722b460d4d958d0236526fcc6951bf1226e3d1889a984302cc6104bc58d122f125d3c82f174d2ec61928bb09997227c6654c338d3e30ca07fc03b01fd0c0e055830296471a6c591430181560c020e8c0a903a1037e01480de841b00ac106420b8056082a11bc03d046d12b601f84ac895f00fc2574483805a120a240c02d0901013e013804e809b009c0264587815a161a028c02700a1037601480dc9c371cec66e4e1986c62e226e0c35f1b81308e05a8c2297cb1c845f24bfb808e2fea65dc89f197530be01a8c2e985300d46144c37808630da5b0c83316c1130e02384c2893f00d424f4059808201622c8c0b50b2103d601880f4862f02cc18b41dd8162077202ac04100a9077e05881de80af010402b41d98162076258ec047163904260218108848b01141224241808a090224dc0350935076e05881da848701141214247808a091a250c0350941127601a849c894700d425142238066088a6dcc0b11b71358629f8d60987700d461d48dd8e7a2132129c25311ba20cc5444ad980a604ea46ecad911b9383e28f86089737147c3bc4b258cba1822129c8dd139e280c20184050146264c1298e0f062a2c9439688150b1a15ac2b687070dfe08ec34e8b9b004617742ea81030be5385e26087089c2b1e4c4354e138a3e1dca708c80f0ade205a129c2531c222a1a129c8dd1c1e1cb44e78a0308061014051869304a5384646e88ad151e383c3968a03139e101421988af151a10bc21a84030146094c46e872d1406273c2028b25132619fc412869b0d3e1a7454580230efe384453a87190d66080c5c44e1191ba101c54889cf1406100c20280a307be16344088ad7074a05745c78a849c1f23745448ad9880e2a444e78a030806101405183df132621e443d87b30f6a193c5458a850a3e2e741cd815d15b138360ad8acc9c1712e42ee4e0987fa21e2703c05302793816419825297af20cc5eb4e039066209a700c17f088d37fe41788949bfb20a444a4dfb892a1b526fcc79b0ee614fc3664df7836e0e8246ec35f11b92f2e4358bcb10d937d63ca879700fd37ce146839e9b7f13042be48dd91ba36fa46dc8db011d37c6289877295af0afc14c48dd86be229c54888ad151e37c443b8653062a273c50183bd064a300c6e08ad7159a0e7c54382f1035623743bf80a30f9a2a2a6f8c8a7152222b454787b315ad121626a84d708a212126e3c2e305c20d526d7c3ff162f195443d4ad7862a273c5018993077a0c946018dc103822a1c5e988dd0efa1dfc5458bfd1b8e2b341468295052607540518daf0ee62b5c065834491bb0c941de89cf14022734501899310aa184c3158619150a371c566839f03aa2c5c0ae827b0c12192c32e887b01460ff41ff8293051e023c545802311ba1a0c227896b0eb624f428648d780d6254446b4def90321ac26f6c619150937ae4078549102937a63408a8697f32fe40074de7906222525fecbfd073d24be4b3892e9bcb0b5416983549bc70a4c1cf4de1928624b64b5892c9bbf0f0c4354ddd80a604ca6edc1f903ee0e7a6ecc8250d2a1a646ebc299073d375630c88549ba717c44264dd185760e7a6e7c7b317513736119868d0dc1372e3da887695a7161c569808e9b930a541cf4dc7874236e42214cdd905a33726e2c82d1099370e24586cc9b83087c5c44dbf862a0ef42224cff865a33fa6dec4b10ba936ee32f889c9b7306ac0bf81d89b6f15fc27d4bcd915e2f326dac3a910ad36ce28e846c9b63163c4084daf8a26147403f8023078205441d04dad892a1b326d5c3a7073e060c5734da9877a110a5f5c7a717d524ce4b489329b4f0c6c1fb8384882b182c30482cb03062c4403f4413882a02742094ce78c5a339c42c4da585e20a626d0c63f0c7a01fa6cbc6150c9e331a6cac70d0dc9363e1a38343031a03d26c4ca5b075e29b2594cb29197b00d43684c238a92164259ec68118851ffe451882d167a365461187ff012e02644b98b0d1b1e32f44368c8718721e4c3d58be1031e1e8c4b9801913ae088c1a483191b11363e6ca87ff13b620b44518b0d137e08bc6c189cb0e2e22543d987cb13be35f634486e09af30c6c5c0c3e106a92cb618c8826961b1d0c65547ff905a363c59e88a3170220b46c788a31b062cf459687d905d235f43a18b2d05d21f644518b3d105a363c6c18d7d0ffe204c3c9877d0e162c341ef8d951b42358c6bc899f14f62f841ed8c3918862a226bcc8a3167a360c4168d8f1b2a308c1ef8b0d165a1f641748d7d1b421ffc40987930e1635e44c38a3917c2) (ReplayFast.packedGroup 6 0xfec1fc8ac29f1b00142b284d49f171e2c4e14cd5863633527c4c3e71f053e1e43d83f907f6216442a86751e4e0ec429a88c6870f0e0c1c3832302913e1629e85909f070ebc64c4f818d363d427bfcf3308fa1e241038c890b4d37b63138dec9efb062c09e400f8a1e24fc03589b1001d3dee46288ff06ae3de60cf80c102913dde02581169eeb06940cd81169ee71a0438886b49ee300644aa4f6f8032265a763c62b1d8d3a665708e9915853db63da8aaa9ed7160c33d4f6983aa04ca7b3c0d51aed3a663298f27000a18ac74c867a800300a4013800102293d9624b86d49ec7125c2dc4f61892216e27afc8ff02911676004800d0b393d763aa82829e4f194c7934f4991b63d245614f5b8f662b2a7acc0db02313d5e436886b0f5e2baa7aac2e11d19036646d8ac31dde3d142d485a708fe11dc62880d917f13d4e23e84d29ea31cac5eb4f4f9e8a169a7a6c2091e97236c5618eef1e963d142d44f4b81b6035c7a4cc5108ea2fe27a3c90d15853d162ca859717f13d0e33984d69e831a543674eb78d263adc25f8b289e7f236c56188df1176314477784749e7b07dc14b4b5781ee2d5a79dc9590f1d3ce650f89af1835269e4d38a6e9e6f179c25c85da9e6b029c055825a934f285c4d38c1a9e6711f438e8f318b4e20645994f2f85ae0b8412a4f2d88ae207a795c5a90b5e3ba423f8c509e53236c5618c511dde11fc2d744758b2a11d42d34e9b86ae371c74d80fe9e4f001433a4f25827e182a791c47d0d713a962f28ea4966f052459b82829e4311f42d74b99905a2e6278fc8f51dc93bae1b7882d1dd53c763d1899a9e3717942814f198d460a2c3ba4f17838e109a78ac1b108913c4e00d801700893c4602582589e1f1d64297875c9e0b1a4c3c88f049e1b1a543ce86d29e171614784c04b09ad3c1e3498f058e421b3a757c6830f7a3aba20ac86d082a21a2781c79f10d53c062b98d609dff25042c34efd8d161a345824efb8f7a21e277cc61d1d293bde3e486fe9deb1e8c3674ef38f2621a2778c7a30da53bbe314862515c13bb640c85a30d693bae2f4884a9dd316542cb8adc9dcf18947634d9d8b263672772c0ff06ad3b8e347881f1dc3166c45d4edf8f1e01ac4ac4edd8c9e34b276dc5e11db320b44234ed7941a27644634ed58e3e29e2769c7b515951a3e3478ed18b32207a767c22d04522c12766c1cd0ced3b2e2bf88129257071446d892a9d93185c763c5850ce93b161f3887a9d8730d42c84ec18bc220b439a88469d7f15fc33a4ebd87ee3a3275dc6150b513ae617e88c6909f0dbc4274eb78d261c8c41586fe9d6b12442364eb38d261b32758c56b0b213abe3598ac30f022b82756c3fb07f2231a755c8bf11d93aa639488489d4b20ac75242b784120eac17f827d056d05160a28ad49d4f258c3e14ea58e5e211a751c0ad015219ea1ebc3d70c7e18f43cf8b7710d5281e503801b002e00644a54ea18906003c4984e9f8d021a0c54a87db152d3a7641488969d233a440a342b78f060ada1ebc86910da0f5c3cf4e9b91ea237a74cc1d1118a240274bc6251d2b11fc2d34e938d02207a748c8fb15853a3e33b8bd30c4a231a746c31b06a93a2e14387769d1316f423085da9d0f186454c4e858cce19a400d4e838ada15dc2804e819cb211a42ed4e7f87c20ebc2124e7d852a36aa73dc3e1070939e64b08c9712dd39de07983d1068939d6231860e9ce7012c12d4e71812a02443354e6f954e1c6c5264e6d83620762735cbeb00fe12643694e6985e20bd41004e67847e1c22732c2951bea1dd2731cdf50ee5398605085731cbf1dec4e982969cbb1cac37f4e5b80ee01cc3238d409cb3011c02185da9caf073c33c48b98d1222e272ac619152d391e6968e469c9f393c729cab50efe2a9a728c1b702bd393e55a8e43154d39366418a0a9c97358c724c77f0d61391e5c28a4e9c8b25bc4b08e438d061ac265ec0331979390652c831b07ee0e0a681caa7149a340c5574e3f8d4638f619388269c771fcc3fe87729c731a844134e378d3a1bfa71ac327104e07d41a14e33868a0d2c193822280b302bc02c4e318636089c1ac4e2f8b7616e40798d611c5b057c3074e2b8c322a4a714c02103fa148c3bd4e279c4a191c2dc4e258b7a063c2dc4c2b8652209a08fc11f0c6630aa711c2b90ee9388630c894a93d7007419489ea9c3f01ec0af4e1d806600c41a54c2d808e01143844c2b8c0618dc4e9807e93d703ac4f3c347068a0b1c11149e38332236a4efc52108d9276e2f589d78e7621324e9c773057e1dea4e7c1cf0855272e18d89c787c22bda4e1c209166126fe34e8c2c93771a7461549b78e1a242a011c993004526d64c589be935726ac4dd4997934e26da4b9c9af136925be4d1896e92d7263c4b5496992fe25a24b3c99f12cd25864cd896092ab260c4aa4951930e25424a5c9971295028e4bd80a2929325ec4a4493d92f224f2020c02f008100de4b88036925300944944059805e016202ac02f00a9015e0178056809f029c027404d814e0132028c0a700a1013e01c804e809b00e4026405180720142051c9730145006e00d80a2803300640514017802e028a011c9cf004526fe4e380229377279c01149b793c6008a4dac9eb004525be4ef802292d7272c01149699376008a4b3c9db004525864eb802292ab26fc01149519386)))) (q (q (q (ReplayFast.packedGroup 6 0x268c4aa896711721a243da86df045a08a440f887910ee3d1480a505d802a004c00889ab0efa215c42a807500ee1a9c3d8874b06be25544aec17b0c5e0c644bc8025064a261c1d88d2d07ee2b2c57085671d1a371c4ae822f0f851fbe5f484f780e601dc27b87ef0c913c7640f86a90b4d1fbe70e84f71326417430980150026004460f8997131e266c4128035005e1df43c989a30d06312c4b58f1d0e161c344cf8f5109721fbc27e4f1d802a004c0088c1f132e3c9c18c898f1336268c341881f0b2a165c6258e450d6631fc2d18f1d20d30d7c4c14f1d92f225c400a8013004a004410382091e562fe41b0894312d2396e2c381cb0cf9263e4128035002a004c00880330da61df43d18855135513de6c38613002a004c0088c1f132e0c644bc8971004a13dc72d89ab0c6a41ac4a5887b10ee0b8c82e877d10ce3c743c989a30d061eec40f868f0b3619dc0e0819b0bbe1124561898f062a2fe438c8955040e1aca72dc613002a004c0088825006a00cc428885510b21df415a86d313361dfc3c4896f20d241bc43b864b104a00d401986d31336361c00a80130022307c4cb882312f2009472d87c90f9a259c2ef85e30d021c3437084c312d21b7c16f85dd203e03dc0b98177022541be309897912e2009443a82e30cee3c9c673906d8336231a834c8790f66396e41287750ee6361c009807500ee396c28f85df0b22204c1868e13864a0a5a27bcd870c26005400980111c3a209401a807700660f7c218887b10f241ac3d989ab10aa1df43698813101e266c27b877f1cb61644709896ea0c3215c4d55049837a06dc1d14e1d80ea01cc1928e1d130e0ea48249061135e41a44c583dd1c8e41ac4c98169863225e44b880251b4e0e0c43c8bb91d1a0d5c213842503460b740f480c102d20a8c5618ae11e9223ec30e8f78a0d700d40188015002600442df86350c9e252a834d061135e41a400a8013002238741d48325130e0f4c4d580150026004442c8da70c2604fc6a0860b1326187c4a55069864a261c3258d2ca0c3412470e83a9104601cc018802f20d2199c33480a30fb22254204898b207a32644bf81330b8e4182834c0150026004460f89971046209444b88930f661f443ec87d70f96259c05189a303721a242ec85dd094a130c2728cbd13361c3436f50638fb21f5c0515049864a261c4119068983f208c1928987183e3874831904920d30f7c1fb89af112a225c3ec87d70cd2028a831c07500e622a445783dca093307c192898710460054009801110922c34394906312a940fe77489039206082a60fd0490bca263c81f8993104a211465e899b08fa0054009801106ce25541b489690096307c192898706c6262c1f08d99133e41a425284d2a0d3208c41290678dfe419638287d504814126192898706c6262c1f08015002600441b3895520921ca4831cd9912cd412681f89931046211c1b1898b002a004c00888a91356189c824506180e600c401781aca0bf04140ed505d87a621aa82dc22f04a9416644a90578cd2199c20480a2a0ab20642d55053862a09e20d6c13d027206b40ed50518f261dca827c0a1082141360da8610a09711fc23b8ad4a09300540098011208f2e84820504583b606ac81e860aa08715cc3075041864a254281fc5e11b0d40f60d881da90bf1e2c1da885e8f371e743cd807ea07703c41a2503980f601e43d8503787520d2281ac7410a0540ce1ec83db00fd2cd6435886907b20f6c59a4b5190d621a4367819116a140c60aa860ea05f06141d2502d94e60f84530502b87420af41d3502985b207a41404ad797660e941778ad6a04f087c36750258cfe401c358501186ae40441f588daa04714ac2405021843e1e743cd8343068e063403f4ef78d363bda80fc03f15c2405280ec81f06ae0d5434580f901f62c1a80dc361171140660d98108a02f1a7434f896ea02b158c809c1a9158540461ab82df06b12eae2dd85bd03222eaa72fc8251cbd403e2498fc6a01b006400d80428caf195c5fb500b8f921c022e0c031006a1702804c5db0aee2fea803c46f0b71401624c8d26a00702b405384d713f9400632b88769fff164c2fd4ffd8626204a7fdc30304a93fe60f282a505053fde1c1874f10f13fd626e846109392d764158b5c86fb1eb41be4ff38d06207a7f8c25b04ae0b4c1814fef80d6251a7d1c6931f453fb617d84429fd720ac394884c9e2f3c5c5614fe98c5a3f9e1d988589fcb339c7638c509fc70ec442b4fe184b2095c15583029fbf184c6564fdd839e10a27cfc31b06ae3a6c2cb80b901823e7c2d44fdb8d1a08a43704fd988c63f5e29f849c9fab0ea46d34fd3838219e27e8c6130b753f3e2f58fbc9f9b23344694fcb88de364a7e4c4971f8f177c2dc4fc5817203fa7e1c5e30b753f0616a82589f7f18d42dd45f18be2275a7dec4970b793eee2f48dc4959317945644fb99ca2183a480c9010c113ede3c886cc9f6b0af43ba4ef58e421a4c77a4fb395621a0c5514fb18d46209a7d7c04b09a524060db860e83a3074446a89009f5b19ec29986769f1b1c7c0258f8c9f57177c2ec4fa9915a298a7d3c3f71b313e9653b8b1515293e8e3928bd69f431e644374f9f87160e1415382dd1f3b3bbc5614f9b915a27e27ccc4a509a93e5e3cc86d29f2b09ec3ba4f93815a02a433e4f918762215c15483829f1f) (ReplayFast.packedGroup 6 0xcc1a3836912d20d241d482d91932262a2e0c01100260054849831b12a242844d58c1f0c2617043138992a14301cc0188033213f0f241a44c1f80e600c40198c1ea13b11dc2d3509385b2262c0398031002a004c008803321260f844a8834907520f24197c32f1355426e30f8858a13322a45ca5097868e0d241b483a9212b32644b4509386ae03dc16c898b00e600c401780150026004401983490752109c0e081351b4542462c9861f0b51423e1158354a11b0aac212508b8bc616f2844c72d0e010cbe1978858809b3f340264d878bc6361a843c3df20f142162b186dea1070a4c3bd508185ee106283fc293081a0e9a83ec68112cd41ee4189079913e225a83bc1cf02250b6616c8073006200cc1de8348a0eb3d14561507384821c22838c7bb11b541be3908c1c9a8300d4019870b0e2a3502836c8ad10d541ae1ff835720d3069c43d505d8a6e215282cc0bb028d415e1ff80fb06ad14ce23d8533099d411e01a80330e721b52822c64f10f617ec1ef813f074125fe462892485b30b640088013002a25fc4d54ef1905a209a4c7c4790b5d0b664c789af130e0fdc18d807312f225c4018802500660d241d488591fd23e441c18daf17720d543158c5105b2236a4c7cef120ae263a216c347085a0d22820c4530a19263e453898f1bcd3bc64c788311dc7229c4494e1d918a24941dc4d41983a267a65ec6650c11307e6628348931f418c41886690816229c44b497f80e600c401987fb87a60d223f7c3bd073d14b62f1810882d30fec58b40a3885205cc21240778bce1762039c0150026004418c8073006200bc03b80a3135e14b44d588ad13161fbc4c98169131e266c1f6835701ee32f43fd8c1f0b2e02e407c85ab0b5225fc23e861512d6252c2f3904502691fee05189af00ee004400980150a5a26ac456898b07da0c641aa8225104620940178033044e08cc4c1899f0e5a09cc3fd8700997b263c4cd87ef13260c642ca8685103d307e05189af00ee004400980150a5a26ac456898b07da0c644bc8971004a2fe46d788791772371c561498f8022004c00a852d1356209401a80331de105a60088013002a410441280350066004400980150a5a26ac03b88610da6266c30980a3135e3c9c03b80110026005429689ab115a262c05189af1a661ecc60f83e710f619543f78993063225e44b880251d1a05a47cf8dc707560eb47a58f290d0e078c776881e8fdf0054009801100ee14b44d588ad014626bc83583251c8d14b619780a3135e0c644bc8971004a216442a898f056a266c3c48f270a5a195419289871fd22b8475687ef1585268e1fe87ef9b8e21e2296cf2710ee21ec4bc8971004a21d41718ce720da19da051c0770022004c00a889f13560cbc05144f785261dd2197c0150026004430986271a82008a051c077114e262c0088013002a227c82389aa80ef14b44d780150026004403b89ab0fde208c44a8893037a13dc4c580150026004432f86671c42028c5d08d9112a101de70e87ef104614b44d788930c9613dc4c5807300ee197c197886d0c26190c6638d870bc625fa296c7ef09ee262c00a8013002220944bc8035004a00cc60f8cbd13361b4436987390e421df43c887a312aa259c4d189ab11721a243da875710ae21541da8877045a31e443c83b70a5a407a65ece1d09ee262c00a801300220c644bc8971006a00c465e83ed06ae0c944c38e4715962ee40d38dc7158623944b28ee3004616fc8358613174226aa771cdc706aa25c400a8013004a00447718955045e089c3e18f451fe53b8e4bc8971002a004c01280110e5a0d944b3896904663d1480e4cbd802a004400988230fde209470e84f7131632f43808967063200bc01983ed06aa08bc4c1827305f610a41b2898b002a004c0088da3839e25a26b7c64b1c8d32f618c8d6e983f00540098011183e265c4118319104a1c2c65e899b0e1a267c3808d6f844a318a3f7c4f713161fbc4d7895d8f662f423f7c7b3002a004c0088c1f132e208c412803500661f443ec87d70f96259c05189a30d121fbc369899b0e1a1b7c25286691ad51fbe3ec87d7014606543e589a3002a004400987d112ce307c4cb87b3104a1df43f58cbd13361c3472280150026004460f8997104a32f44cd870d0d121b8459881e30dbe0c644bc8971004a1aa43ac875708aa0b642ae852b1586237c4868ee30a191aa618c881e8b47102c6b744f789ee26bc00a80130022208c18c8825006a00cc2d189550d52266c36886d30e421fac4b38da311291aa600a80130022168c4aa8c1f132e13dc4d788230e361aa482c88928d53005400980110f661f443e589671ac625322d1c35f1c3913de70e8015002600444128035006613dc6a089930fde26ac82e86d320d2266c00a80130022307c4cb83190e3641bc3a585a3103e3cac354895d10ad1aa6318862f0d0e1a144bc8971004a1e2c3548c510b562b7406b836112fd3cae78e88548b4700540098011183e265c38d897912e20094839885510b21e2c3c490710b460c944c383b307ee3cac1138e8ca0e320644bc8971004a16bc35a817720e141ce40c897912e2009431786310b421ac435a878b20e3081c644506f93360054009801113461dfc34188551c8a168440f505d802a004c0088319104a25e44b88035004a00cc82e899b0da21e4438587390e42)) (q (ReplayFast.packedGroup 6 0x5be30085f9034205bc74850cd8b7e1b2c1a450cb8e5a432611e8700916f1e2445b50c79d8e19d433b858302e6231a862c40b112d430e2048894a1832c545b081bb021142fe4568315102d42f642c90bb8cde109a84bc3270652425a85cc879177200c416b8ac2970329c45c08a5ea16f0ca434d8823064e30b41928e5f08ce1bfc38490b58e5a090235cc02d00561ae2859c10f063a22ea858c06b12b21e32856c0eb01e60582821d0430c1542ae4f780190036005c4b450a9839a429e3148676a12b13c46174b3588de16fc06a81191f8e13244ff401180222cd2819c01120654036008900c86fb00441be479b80221e6a781c0111e050f5e00883d6a04300448104b5180222d425d5c0111755105600884149eaf00447ab4f1380223c4a735c0111cd539960088e649cfb004473e409980220262731c0111cc5047e008811e812f004404b40438022010a04dc0110135011600880449cb3004472c40478022011a616c01118593a060088e80979700445e54da1802236825f5c01117d536ae0088daa9beb00446fa4d8f8022363a61cc01118712f860088be0974700445d14c15802230525bbc01116ed306e0088c1a95d700445754b2b80222caa03fc01100fd2b9e0088ae68f3f00443cf507d8f661d5a831c191030a0e8a7a1c0111046209402280470082252484a877d20c6429c4b090a921561c144b38f430bd6265c386907d0b7e13f46ae880310d93d0e8319095214e42bc2df80f300223d0c84a50aba152418c84a8949215621b485684f11aba16fa856d063215621b48539095129242b2857c54d093942b63d48d5d093a16fa855c7fd212942a6008909512922f84008909520c616e42a690a7093a16ec0238041031a21b485487fd0a0142a64019094a14f1e8c84a507d8022208c4128045008e11bc27886b10e0a41f2852c5ed0269425e0088823212d428e29f8522a1430bec13950978bc2396284ac0111046010c0238949174626d4831886f192a0ea44b983ed17fe4252849c18302bd418e00889490c262e8c4da88230086011c2ee8bff0c96331c4b4504785760a5a354c3d3115a1aa43d5886a8d5322b41e9886d0022411c1af89491836252c45683d31b42008c2c9886b0f262f843d1896f031e258411186830d520d22830c18b03b141560c28160a08f252445683d3208e0c54189886b00222f843d18e33031e21b2823c011115a0f4c5e5844ca0270f4c4568b5a9f2f15648094f4392922f82791c69b105e1c22767c34506920d9c1114da3864a106a6c3c8330e1135060088045008e1c2c38689670d361f243814b598d02264c4c5899f16b1262e59889c313152d667678ac304aa0abc570499f845a3cbc370499b833a044a4c9c2091317081c56a49878d361f7c27b49838fb622524bdc6610bb125e626185dc92e30bfc104825491370edc2e0c62310b10cbe32c887a85b3111c404844282e31ed443c407588e61a1435a407387e2231a01ac6090af61dca019c7e10cc62272018c19b033a21ea017c89d0fe6225a012c61310a9005616f82d30849004e34a8f96802301cc4bd8031002a004c0088033005e266c1a483a9004a260c823877d11364182012c0150022004c01a896700e600c4019802f13360d241d4832f00ea265c16c898b12f225c40128d41084a109c17f82fd045e0d5440d835b0dca1b840cc9093130e15940ba853b118d00d6017899b006a00cc837402f802a004c008832f05b2262c82a8427005e25ac2e082d91316005400980110bce368a087c31f0b2e207a017c2d913160cbc00a8013002201d44cb9055084a1c64087898705a600bc0b8847b0d721ac40f1824b0d0208dc1808b59123500be00a8013002201d44cb9055021e261c112871905b2262c197842505f600bc01982ab05fe2cc44c1899f0e5a09ca0b8c2d913160cbc00a8013002201d44cb9055084a043c4c382d30e32109c4bc802502e205d457089191b0e0c044c9824b1e45261e00a801300220cbc746895110ae418a087c0150026004403a89970e320b644c5832f20aa109c212897912e20094157810f02ea14ec4698c51120e261c1ad83550332206c18f831d117611cc35a820b04a20bf426b84d30aae236a4c3c979021e14ec01282d913160cbc00a8013002201d44cb9055084a0abc213817515c2246438c82d31b0e0c044c9824f08fa3d0a087c2d913160cbc00a8013002201d44cb9055084a0abc38c842700e600c4019909302e211ec29a878909ae26ac12790a113060d1c4c38365063625a4087835682e30054009801120aa424c16c898b065e109c21281711b0e008a849c015002600441978e8d12a22164831d0a11355361e83182d31b0d418e16c81cd1315361e039803100660d1c03a82d912f200945708919060209246c3837282e30054009801100ea265c38c82d913160cbc82a842712f225c4012847d0b5e169c0b8881d0b2e165477688d306aa078c45d505580e600c401990369bfb078c1aa4c1f839e331c4d7c67d0ab2161a41ec47d20aa312a197c073006200cc81b80150026004416c898b07c22544850832e80eb01d44d782d913160fb400a8011002601cc0188033212d01d62e08073006200cc1a38843107a0b644c58075002a004c0088c1f07be0f844a88dfd1b22225c83187cb053206dc1d34c1f802a004400980730062) (ReplayFast.packedGroup 6 0x177c883443b8d421a8c4a48a0b0d36283c6ad8d2b1182214441280b50166024c048806f00da02540388a032226359411183490752426c503860915fa1d943b583dd0876204a6b2cd5b118221444128093012201bc036809506be3594101834907520f7457e909b140d359633f80b5016602bc3598b330efa3592695ca0b0d36283c35086a31292209433f80b5016602bc6958d5b068e080c35986b50efa11bc2df8a03166635964ff874509fa31cc4084d5b9182024c048809501aa032c075860b140642445034d2b918220940498091012a27ac4f38a0301aa032c848910099ff091c1374c4590a21bd4505867f14261b8c571c77f0d651bd6505875f142e02d405980af0e161c3438d8a0f13e61a6c6228c5d1842204437a827706be22c2460c75f142e19fc03888c119fe34ac5058d5b0d36284c371877f0d661c6438d89ff13e6177c8898ae29ab7230450f864b104a283c43b887b0f6a0f7c50986a30d4225247388d2d1aca27da695ca1f0c96344e6ad887699ff1d7c50b8cff13fe34ac38987191a2534ae67f89ff0ebe285c4608a1f0c96208433f80b5016602bc049809510ee21ec3d983df1e9216e45018d5b1416312c599877d0efe080c409881114261a6c35186a109861d244a485db0206091c5c28d2d04de27ec4fb843b1a55356e34986951ab53d2605a80b300e2441c35e86c1102133fe7a488c1016a02cc0498095204a282c349873719fe4452812cf491426214403780710d4e1dfc3d886f3204a311a379c75f142e02d405980af0e161c3440885010de6283a88cc5f90e9a21da88bcc0b143d3d264608a1f0d421a8c4a4864b104202d40598e711e9216e42dd80cb0192183c5a387650ed613744084f498d36283c34a8a0b0d421a8c4a480b70ebe285c386867f136602d405780a512ee01c450191130c4e13ec28184a50e8a339c36f86e513e62fdc43d86770f8208a47c5819b1e9133fe05a80af0e6e1b0427e85c30a05317603780710d361a4c3d848c191821df46a28854988b1a6c3498c649183311462e8d45222e229c44489fb1182283c34d869319a3334450948c1898a192c36b8cc713de2e844fb88590ebe209405880af012601bc1d48dd907420e7c3a488c106ca032c67f8132a22f02d405980b1012601bc40987cb1122284c42a88590efe0ea450584491bb227ec5d089f698bb351462e8c4513fe1cac507874513e61cdc505870b0c9602d40599117140616e42df85ed1c9a27bc3e58cc71026229c4fd51178c96024c04880951f16445c32f8a069fdf3fbc2c351178cea02944bb859310aa339c2d385f90a722b842aa910f9286161a6a2c0930122025432f8619140d3176232846f0cfe01c462e8a0b22261274622870b09e216ec358877f142633963518c5f81d6252262ec6bd188b02d40598811110a205a467c61f10a91d7e3af8a0b0d261a5439a8c450efa351450d88cf0bc2311e63e8a02988b02d40598093012a204440b88a30fd11d7e46785e1119e280c62f8c45119e19fc3af86e316651d7e3af88cf107e311433f80b50166311c62e8812988f000c3d987cb0ed6287c62488768ebf3114467867f016a02cc2f489ef188e1d7c4088c5d8efa310a3afc003016a02cc3e5875f0ed6287c40b8c49115222bc50d89fb0c4e331a623cc450cfe284c6238c42988b1a9c467807118ba17ac4ff91070e1e31145074c5d8d4e233c0389113188a283c3878c5e988b1c2c35388cf104202cc057869b18ba1bd43798c4513e62c34421827698bb02d4059806f00e2339462e48cf8006443c50185b9119e02d40598093012a228c88b8a0b0d261a5435e86c12229445e001910f140616ec88b80eb1631445e0388003221e280c2dc84650d4e12743a088cf114622a42dd80b50166024c037809501d6252435187b1222b1fa4408510f919e000c410867f016a02bc04a80710b3e443c5059113115222bc4519035143627ec50f89ff0c4e444488a8a0f0e1e310c3bf8a130d461a844a484c30bb6040c66389eea22b286c505869b0e52284c6238854a227119425051119042024c048809500e2192c2ea85d90c9e31242348a070a4a182c35180cd129135960ae8d650c1d443e34a8693119e02d40598093012a22a4451873514361fa4408877d18f944360ae860e919f2084423873514162084423870b000619fc05a80b300e22e543a08a0f13fe441c2dc8a0318861df440987b3119d33de05a80b30efa1dfc67b510b8f96284a884c0d50231441e232849c989b02cc0588c4ca15f11948574ddb9bb60902882cddb1b820902383c8210e0d440e3be8810a203182c50350ff81e216ea6d4c0b3016236a287ec315101d43ee1e48d18930720bc4c14fd795823f5a87cca61196e296a87bc18f185e007c07a50f5852a1de2876c3470686063487650f3864a0d0c878c3c5078e01fa877c3270d320d1c1a186cf0da206342a690ed859601fa875c6190c9e17f2874c40d05261f8c873c89d10421dd2872c293073e0bdc3ba50e38e622dca870c82307420e9c0c882bd00fd437e1b3836900a9437634c86d2a1b719840ac860aa1b317842dc50d78a9e064403f4ee18b323b8286ac3252075434e41984b916c23d443838e3702061a7c02250d182fe0582867c321103d3a463278d3f0b4e11fc23e8fff10f63c9c33a81a105c62b4a300c3cb10d5))) (q (q (ReplayFast.packedGroup 6 0x1df46da4ca7816a02cc6535111816a02cc058885510b21df41d488131d1e1122880c3df10f140961db863110b13d3631784790b4d338e05a80b30fa2338a79dcf2b09053a3e1ef8d4c9c5f08641a44d6587de1f0443c4d2f8c3e364a683c8190d0a1a1c63885aa8b4b14842d24cc18876182c41383251abd32c6101825698bb0ebc42b4b1981ea0d22460c3b508491d9619283488ebf148430446bb8eea284a2d2c1e1129110ee4608a030d76282c62e89ff08fa2c643af8a1700e2444c3b28cc10b4a283c34d8a130876286c001867f136602944bb8c7f0d621df43c18869192a22b450f89fb215221ec43b8c5107de0fc48384c5d8eca169450780710d76230488980b5015e140c37584fa96331d942d28a0f0876286c001864b222234ba3b2c76513de1aec2d28a0f0d362c6450586e31182280c3af8a17104219fc79b8cb096331694507810316311d962d28a0f00e21aec46091130ebe02d4057810b0be612e439584fc8b4b10ec50d800318ba287c69586bb14161d7c50b870d1182280c68387650cfe26cc05289770d62312c598847f08ee27fc37185e70d461a844f78949016e35944fd90a9039e331c4c58c570b4a234c08c88cd00a1359662e8a1f0876286c689c003190722845f44c5d8d76282c3af8a170e1a341c21d8a1b000631744fd88ad1905317635d8a0b0ebe285c38688c11406341c3b2867f136602944bb90a918ba27fc2f389ef039e331c3128d130d622cc423b85a50dc6315c08c86a30d42234c4a488cd016e262c0284d139a0e10ec50d80031182280c3b290a918ba27fc2f389ef039e26cc05289770efa21bc1d4842708560fbc1f882af1d1d317635d8a0b0ebe285c38688c11406341c3b2843b0cfe02944bb8b3318963b9c37182b318b9341e35d8a0b0ebe285c36b88c1140610ec50d8003104219fc04a8d0713fe334462585db0efa03dc437843b14360f241e989f713f6321618d8c849a0f1d7c50b88c10d76282c3868071222619fc05a80af19cb140c27d84a51a0e1b92584c1c50ced1d9632586bb14161d7c50b870d0dae230450188210cfe02543b289ff1666334458485d499a311a42614b098dae230435d8a0b0ebe025437185f30d461a846b289488ecb334435d8a0b0ebe285c38688c1140619fc2628ce51a261ac423b8f3b16121d940f181e706b12c263d9864b0876286c001882122222c2450f4765898a3cec2b3864b0d76282c3af8a170e1a000c33f89b3014a024c0488977012a1b8c35186a1129202dc5fc88bb126a12b437282e111be19447178a070eca182279dc64b0d76282c3af8a170e1a208433f89b312ee1b7c37084a50ac612b40f185d5126a1b8c5fc86a30d4239c605b89489a27339435d8a0b0ebe285c38688c11406192c410867f136602944bb877d0566344c36f86e1094a158c0f185d50bce27bc71782351e95339635d8a0b0ebe285c386864b104219fc3598e710dca1b842528ce50ba939c635d867f0ebe285c505870d0d661df44608a030d6a11dc26289b3014a344c36f8563095a2d34717823511bd38be21d8a1b000621bc1d488690352067432a8a1f1142109c4fd4d2b8efa3252689c43b1436000c3be8ce52222325450f4ce58876286c001877d10de0ea443485e713de32544568a1f13f621d464c4cd18d76282c3af8a170e1a192c36b88210cfe02d4059809501ee069c2ec85dd094a11a426184e50dbe1b942f387b30ace0b844f78cd122061aca668c2251182280c35d8a0b136602cc05780a512ee080c0f182731e9a27ca641c8690efa1e4c3718b3098bf22b45f44c5d80d61d2c79d4c49855e1092460c0031182119462485bb19ca284c62e86bb00e223048838c49016a02bc28084b9141e129435d8a0b0ebe285c386843b143619fc05a80b318f21b7c50f87b3113e205262ec6bb000631242dd80711182441c410870b09ba2d1c2ea80c91892230423786bb141610ec50d80030cfe024404a86b10efa21bc64a866b079238ba624c0710d7634ac460c6bb000616fc50585b919061a8c3508c5e8deb02d4057849709f91aee34986950876286c35d80b50166024c04a87a31022205c44f87e88d771aec0018071012a1a5434b85250876286c64a8a1f1892344a21dc00308751bce0ae83a488771bd4460875f142e2144038843b140616e48128a0b220e33443868a0f18ba1bca668c6f50876280c2dc88c1204a282c232846f19a2208433f86b10efe284c3518e70a04b16e42328821012a1a4c7b184c30ba910ee66886f51182208421d86970d3239c64a480c90bb110ee3af8a170dea189c038859f2226282c66088550efe10ea668c82111821bd42ea84690bb240944f785bb1406189c0498091012a33444a480cd0c16281c2c98e7110aa169c505877f0d5a10ee21d8a12a04b230405886f50b76280c3138821015e04d408185d508d22524668c6990d4633427a4c8eb01b91bd60488093012a230403886f50d2a1a5c2928609140e1a4c34c8949104a20846b289ef1ce2280c2ef84c30c32177442c80c9075216fc36183489ce3164c30f875f142e1a4c50788250cfe02d405985a901aa169c84d88550a720ea415a877d06921afc10f881113e61ecc38a8fdb0dbe11446384d659042179c08189789ab718bc622c78910a91bd662286a10d46252442886f500e2356c21d85bf1a57) (ReplayFast.packedGroup 6 0x21a43be8a0f0d02310e38586b108de3f1a461c00314061aec50f8c430802283c3408da3142e1c3465d8a1318fe02d40578def13fe393459886b10dc611bc23b850309f61d1425289f30dca270c103824d18e2046464188c29c9b1aec6958a1e9bdf280c35d8a1f1886100450786811b46285c6958c4a9b471aec3ff8a1e9887280c2008a0f0d021aec50f8a1b1b46228c67b8c4318431aec50f86a7016a02cc40a87cb1841368e50186270802042c35d8a1f087602944bb80951922284c3e58c7d0efa1e2c3c48cf70ee6229c4fd8cc70c9640945708943183e131489385f31a71330623786130c4e3f1c5014401880227fc3958cc09a2b37bc2d34cc1880227fc35d8a1f0fa23302671c0210941330621d8bd6968716e472685be92e303ec08b44018d76287c35380930fa210044f9872d18ca42dc5784927876a215a200cb43124e1aec50f88a713f6073c44f8a1b0802012c4b88117023202e46608ce3174232444fb8a131a0f0c945784ce3814a25dc315862d118a23b406f4cc1936602944bb80db0c4e3dfc42a49278d76287c4938a170fa22d0c2628401105e1a9c21d80b50166024c038881510261cb43be89f30096338c3848241004207e424e8257041233045018c4b08fa3c2c6834cc180061aec50f8cc10b71338e252804b1686100400186bb143e095c269846f08fa280c25f85b91882330657886e296871aec50f8719142e249e4518ce288031aec50f882f08760894200870b0fa21c02200c6bb143e2d0c4ff8225105e10ec66087090e02129439689f3044e08ac02584d509a6160c2c28473124e100408b4927936602944bb80fb01f22c12200c04b0d7626cc0528977039e07140e58ac3011e2b845fc8927041203e418f8e73022a0d5c15682a301760e242004cdb8d0e078c3594cc18d761f4450f4b4388761aec50f8225105e1f445a14c598f8221e416f91348d77451c50d8d15142e33044fd88730d4e10ec05a80b3016202bc037807118b2284c3d88c9707521aec385871b0e1a27cc507835f04ee300c40886f91b46209a35dd1471436284c3bf8683226e280c35d86130d661ac4371900698b3345450b843b18b21c2c3868719141e27fc3e48bd698b333044fd8c590f66336c43c8acb13e60f7c4fb835f1b51316666089fb226e280c0488093012a451c50d86bb0c32281c309843b016602c403690eb0efa215c1d48c590ef6183c30491290c96007c43d815f07be0c94221882706c217142e785b9228611bc3584c59a28e286c3be8857075236bc0488093012a1aec30c8a070c5a18ac21d85210ed23104413911107be0fdc62c5111936602944bb8879177220cc5078b310f820ac446350eb88761dcc3ba90eb227e21ec69683df159a27da35dccc113f6345450b9147143610ec42a885919221df43c4878b0752284c8888f270d7610cc1af89f30e3645244fb8acd19b60c941cf90eb0ee545266d789b3014a25dc7f48acb063631446e388da8d7733044fd91371406451c50d8873016602c4049809100da025422183df1b4621ec1a280030c96193c07586bb140e057c30551379a2a285c8a38a1b0c4e01c4036859f0c9233044fd843b016245241de83250d76300c4f9871b10aa32443be8a13073e2b34875877319b71ecc3e48cdb141d43ae09f80930122025428290eb226e281a35dc093012202541ef887910f61ecc325864f140e182c1cd843b10aa32443be86baa293451c50d89f702d22b2c696865307ee0c6c31389b3014a25dc42a8fe91f22371c3c488c69b47024c0488da2a28f33044fd800318bd450e0488681141e20cc8a08c370bb5345668a8a03198227ec8a1882d228b17845e75143998222bc4fd4d57915e360a68ad143141e345450d8d5718f934566608d1513f5450e8a18cc113f622bc1b180b30162440422551438d0233044fd80b501661ecc4578813102a1df4621c70b0e82310c4ff51418876209a89fc09301220254325864f140e44dc305513d855e0ad4215513b8a7614d433e5139855a0c027b5c6531ed544de2909128a26b1a0437051338c2a19da6abc7291aad44c63bf8683192e44be35983a904060d0a896c619192144ae0f78222a24b1a0475cc711129933065e88eb9141e000c66051238f2621ba660c0910126025469e8a07170a192c4198cc09d73024404980951a7a281c75c87b3224627cc1f68873083a106421d87b5045e284c3c987730eea14848948e8d176227da75cc3ed083a21cc05a80b30126024404a8eb91a9a204440988b1107e000c39488370e8234f45c28a070c96182489385d49d73286c89189f307da26cc05289770efa215442b8daf170a2ee40bd862b0cde0ed475c8428a2471a9c21d80b5016602bc049806f00e22f443d99123142e1d0c40a881111521ec41b38277224a091c85b8b20a24b02cc057827903de09da891cbd10f6620d41f6841d10e626cc05289770006448c50786810e1a1efc3e087b5142644943a289ff2256286c45b8daf170a236c85e83b5076e3142895c0910126025469e8a0708761e4c3b987750a4244a4605860aa25302440369129003a0a540af5129812601bc4a4815d052d449e23384c2a24b02d4059881510221e4c4585123887620cc3968701044a2cb4631512182ea109a88fcc130601447605a80b30efa1dfc40887211415446e00e815ea22b)) (q (ReplayFast.packedGroup 6 0x1954327866d140e216430482b5227e1e343ba89530f66382446d40b1942e1c4c20e8b2d08de131405880af0126024404a8071099e3c2425489ef06c239345038f0b0c9618242318ce909353c2e4d980a510ee19ec67387c100620742726c64f1bdf186433a4db5943e06943be8b2d0802282c21d80b50166024c04880950e7220443d988771a7e000c3258a070c12182c23186cf042625240ae8acb13ed36a66b08608965b2cb46a2c401141610ec6d186cc99cb1004505877d0f323512596cda30802282c3908a0f0e7227cc001870b08761b4c1018db5045e095c5968831143e339440d835518c60f7c1fb89fb13ee0d846d44ce59172284c2008a0b08761b4c10c809300de1b8437287b309961dd43b98297227e19d46728a1b07923e82596c43b1bde03dc59683589bdf1004505843b1b461b4c05880af104e0ce419881329b6b1004505843b1b461b4c1018d5113dd368e2008a0b0efa1e8c6a24d5f8f6633ac3704d45834a286a68fc01f02bd34064168c478e6a2d520d2c1a5188d32ee1b48fba9943194c5fb4b5f81e21bd61b28346834b2d7c0d280250b7106962008a0b034a087c6508c4116be1bd465d843b012a125c5fd885707520d0c1af8d1f13f6351c2eb8831222d32ee2dd83490c2632025afcca11882100450581a5043e2d7c2da8db506912d7e2008a0b034a087c21d8b5e994306942008a0b0876124410f8b5f8e721b4237ac6f5034a10045058c41092234da4ddc35f06851bd621d8e028d7717bc1b88dc4834b100450589f3034a1c2c4dd8a0f0d76285c38f89ff09721bd259ac82f104d26ee2008a0b0e2a1c5c50b8b5f13fd06964f980a512ee26ec507822f166a32ec37286e710ae215440d8c650c5618b41ac835515c206946508831143d32ee11789b3014a25dc4188a1f10aa36bc42b862b0c5a31945708ca110ee21e41fe9014994326cc05287c10f7e2b0a632c2b1055a095259ac9bb141e27cc117843b0126024404a8855104e184c30c8319140e0d541ef8b3514261a2445c86e1143e1ecc6a2889c966b10ec4138325166926ee4dd8a1f0fa2024c4dd8a1f105e10ec2008a0b104e07e45aec7210e0107e60fc8240966b357c6d1860e93771aec42a88570122024c04a8619140e0ea430989f30802282c21d872117ca284c4dd87b316ba27bc59a8f5113fd26ee2008a0b17ca1c8404a807110ee192c41989bb19412d7643988510802282c05a80b30f66205440888b101e233941b086cb06952cd6316862b1b5e26cc052897700962cd43de87bb15862b8415882ad1ce52cd630988770cda19bc26a8b3509ad213e0fc88268dc707bc12046bb8bc2100450587351a02100450580b50166024c04a8c8f0d7627ec4578b5d102e20543c887e88d7727cc2008a0b16be27fc4f7804b039e000c7b381188b4b22bc42744018d76287c2d288a30d76287c2d28829080233c44f745a58d76287c371889f0b4930860f8822292ff25fc1dd45a594363084371840113de10ec35d8a1f18ca1dfc5098cbb1c761e243c587f30ffa229c4fd86a70b4a37bc309862719ca280c7eb8e138bda16ea6f7c6e30d76287c45389fb18ca1e2c3c4877f142610ec65d8e3b0b4a1fcc3fe87750d4e01bc42c8ba1075227dc14a832504460d222d2c40113de26cc0528093012225dc04a80d501e2038c5018627204a16a48488c511dd216945034c21880227bc21d86e30d76287c50d8c650efe284c65d8e3b0fe61ff445389fb18421a9c396874506ca283c4ff8fd70d02339442c8ba1075227dc86a8a03166633de23e82030b5e03541a54ce58c26189c50180f10b7d332e14a87749977319435d8a1f016a02cc3be877f22162042632c6bb143e1b8c45389fb184231744fb83251975308650b86bb143e1a9c385870d0e32283c4ff882f18ca12e477b46e3942e1aec50f86e30e16332c61046e3880227bc05980b10dc6286c67b8ce506c236d42264ce593f633dc62e89f7064a1aec50f8cbb9976283c4179140997710044f78b310406215c42a83a90c4e280c5a1c0f106911b8e3718a1696830d942f680f11c0d1b8e5a18a0f0d76287c5a0872b13fe02cc05a87d110261df465d8a130d06000c3588c4b0d6611bc50186e30b712d0e35d8a1f1976284c3418003016a02bc5a189ff10d21df435886b308de1b8c6724b438d76287c65d8a130d061a9c00188690efa1ac4625846f1686280a67bc6bb19ee287a638c3e11f05230e1928ca8880331c450d86bb143e230c4fd88a7189a27dc2008a0f19ee02cc05888570752112449b83df1b3227ca626c3bd1899230e35d8a1f106231c450d843b1186209c1928c5d13ed230e35d8a1f11861f2c21d809300de0254038877d0eea1dcc6d185230042384c71c4da3887614846a34cc1884e10ac16a830098871f2c45384071129230e0018c711436284c3bf88c30802283c3408da313fe33046218c20998331c450d877f0802283c34086bb143e228c50b870d0d62330442a4da398e2286c509877f0d4e230c2008a0f0d02368a638c8c30802283c34086bb143e1a9c0018cbb113e21a43be8c7113fe368e38786b108de2d0a638c6bb143e227c00188690efa32ec5078c710dc617ac50b8d498e1a2cc2638cc710d76287c44f800310d21df45078681016a02bc6478503142e11bc6a486b098e3000c35d8a1f113e) (ReplayFast.packedGroup 6 0x2e8e0018ba2982b000c60a4b7780062dda60dc00318352bae0018aea9657000c59540558006015202bc00300ad2c760018b1c80ff000c03f4ae780062b9a3cfc0030f3d45de15a8e1ca2eb0e941cf9055836a41528b9c5950b2e2c1a8b8c0030162005c00d8019008e19128b7c6810e1a1ac28b6c7930eed45ae00186370c6601fa8b4c0f122cf062c2dd4ae38d062b8a8b2c003206621ac8b1c2c906913dbe001801b1edd35b600186630cca35b28b0c77f1679457e2a6854f0b7d4576001821f204e1b442a690eca2b7206c1ac51598d321a4c121515790423d8a878c00321e14556163915383220f728a8c2cb05920d2a8a7c0ed06c238ca8a6c0030f3e1dd28a5c5d50bba179c0845149800601fc57585150c113dc6001801b1ee1451e2ba91438c222db43049141830a36d289fc5d9226f03240845129881a0e7c178889c9bef06f46fb492b890a24ac33d51278952160c26a511d904620943828e3705ea090288bc6330c1d44463bc877305e20a5a885c0030032005c00d8950a1d71dcc8758776a1eb000c3e58e630eee2254875c6a321ab0bbc14b50cb800618e431d90331e0542ce0c783449ec7000c24b8f630d9a1b44712854f059201fa688c8291a2142be11787170dc941662b884670a45411e010851d0531408e0a7860aa03320ac3988700969f1ccc5a750178fce2272748c6150b263a426dac1b31b6940563408c4a899f1c6423e84cea02705dc570500d8d06325c3bf8c910f7a1acc45b817b05622b8432a8ac2a00f05541d25005896a1752653c745194d3e5e117823304153e2e2ff85f9034641627bfc7d711253d9e18388129e7b041c04b4f378372034a791c5691f090d761fb831b06b93c4e08080969daf0ae418b4eb78efa2cf275ac5e512913a0611d82749ce7314447182809ce31ed48924e6790f621dc2fc82e30ac230fa724c6831c9139862a085249c971844304818502bd38a603c86489b6b03340af4ceb8006225c67588929b47000c00b900c9ae330ec3088609030a152c3244d5f8cce1f844494d478fc622526a2c0030032006c00b89aa9a8713fc2808545094133ae0dc8b1c99cb014c13c4ca780a609da63dc2f50163000c0584c418e46310263cc74b1c951c1e4108e808e07000c0c0807e8c8b1c1c38146418c8201ec3224c4d903642ca4c9c02b1325074605481d098833e8c75b4c2d904a38a2612c99d1dad2f961ba8e4697b71e9480249c38e22270a5eac57b1cc12cb638f8e72943f1a2463c4a1b8e223e2a50bc83117b5284e3ea90ca941f02b47cb4a0b807e4052501c8331e6d27fe34f8e6693f71a8c87a49f78fb63c8a4f9c453204526ce34b8eb492ef0bb479e49498ae2449a360c6c1215d23460f89046910b033480c443b8d36405a200c0030032005c00d8966834b000c00c8017003626d205ac003002e006c00c8c2c8167000c5ea40b180323c4a057c62710b102461e1886c80db11bc36a40038802282c03689ff012227ec00183631c35000e2008a0b00da27fc39b8002812b0c6c1ac4003942e02444fd8401141601b44ff843b016a02cc0018a031a8a11bc2458c41104e20c44198a1f141e368c81389f30e2a08bc45c8a131022404c3d98a1b0dc2189c40c85a68007000c03689ff08023f2450540918802282c03689ff0e6e01b44ff843b016a02bc048850309fa17242588d46812301b44ff8401141610ec2458c41228220c44198a1f141e31845098ce5204e27cc0488a1b000620c4419886f143e283c1e483ed045e3a344fb40918802282c03689ff087606943be8091204e1b344f9846f092e122c5018c410c4e209c2d388311066207450f8a0f045e318a048c401141601b439b89fe80df007410c8d8e80db024450b8da300de228c50f80b3016a1004505873510221ecc0368d70812703542d740918162368c03680b5016620d4048870b11a222c440b409180da27ec4bb88311b461004505843b016a02cc41383190122204439c872113e6283c117835507c20c944fb409192ee20c421d84c5165a209c18c80031b4610045058093012202543d987d119d61f2c5078bfb0dc2358440f89b30fe6221436785dd0c1207cc0678a071292164c2488a029367368c2008a0b016a02cc40b873918f525de03689fb016220d46d180b50166287c458895d102524564878ac291a3368c05a80b30e161c4c61288108163368c0588a1f00063252058c06d13f6368c596843b0126024404a800310de0f244fb8ec51a66192c32787b3140e18243058d6108c644a43ba40a58656209a038c1c7122901b66d1806d115e01b4037c401141602d40598d4280db10045058b2d00da12446208be5143606943be8a17016210ec4d980b501660294049806f12ee229c4098817194e313446887b319d61f2c364873913ee0a6c5078a1313e61e143c38fe90dbe357c7ed8c51094e089456e82011ce101b65f28a1b01622cb423784c501260244036809500e2280c24d86490c4e118c2d38593140e344e32f860897cb344c058cda3016227be1e9906c8163287c59680930122025450d80b11426358400189ef10ee192c3278609140d27be0d287b30f6a447450740b1943e36d44f980030802282c5f28a0f016227bc43b87b321d53c2e42c8677056a33a601890c693df00140d285350e96100421d89b3014a024c04880950c96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d4305529b803a16ec9399220a52f4a5c94cc6a325054a5e04e8e2d00420074910815f24e601ec946d279093938b659280211c5a4a3434c86c9252600640ad81bd0c1a358428c92958e6e126a949c32b05e64a461478200a51f10342078018a51b38b4592846f187618240de8019081a4a3c946487da4aa1ad4932887ca51f21bc1c7860ea51b1c2c1ef89fb2517192c944c87b24d54a1e553924f156949f654f8171154138b693e87371c594a160dc85d6a5070bdc1778774a503293457b8aae9c5b00842508c3b24f601ec716527fa4aa499e35a9267154d49f6010849b00f614fc716927b837a06d43064e2d803a38b293bc21500fd49ce0c0815e964b027c59280a1083649cc592809f003a198c30490430a2215c40af818124ee49e627885baa4ef008424e869924ee16ea427c82f109e1c2293bcb6d1952178c61b5273964a028404f802124e614442b88573093613c469c841aa4eb2a2c3448a88a4e72c94050809f159e106a938c4f109ba1752937c627150d2c96050832b20860e6c59286990d921ce43909256a4db028404f8418964b19745924433886610c4409526986c240ea592cb25004218242888571093a13c4934526b9c9e2aea934c09f003a175c2dd80f10211499e92a88790d6a49927b6cf6d1561499655087b5153d2c9632e8b24a4b32aec9298a90964b2c940108737093614fc39087390d921a6419580a124b21832592cc3b1649498e35a8aa6a4c30c5c92fc8b1102549761b38342a4b71a7c59052598736495e1228200a4ab358c5508689153d494e31385a6a4a30d0c1a4836501e9493e34186b4a49b18341c7886ea49721543138a64a4930f3403f524789d6151424d52459066176a920c873002e006c41188210f661ed44b78dab247e0a3403f916b24813bf680e881f07fa3bf2490c18f0322184c00b801b104624844a8831b174226d41a2835f12aa49141fb9246a48b005c00d8af72489248649092479062477a490c079104606440c283a5053201ec87083df0c26006c410885510f221ec3be87b30c961dcc291887300f2059c03d801b002e00dc49e837502aa182c3098aeb0c6e43846a2802307be106420e887b0ca6195443c8c7d10b20ad449092459066259a490c7c1158624841dc524182aa208c305864b0cc243c492083a0a4871e2415a88c6a48333bc8ef523f851a208403d923d80fe1464731523b864a1dd43ca8df5200f43c4803523985e6106291bc13d11ba016291ac70d226948ce1f983f5158548c610f922f86be0d2a916c6930bb617642bb8cd0a457071433b81a7022d48a611692278f721b828efc01923bd489618a872d04ed427e192909ea4470c6418d834907922982910d0431ac2183a90fd1bf06914876409880d05ca0ae439c8316a437121c27e853d08d9486603f91b323793a061088e80a42f152c8d952158e724572909c323103d48463ed889ca41f209c1938329008d48364128346a4171a4c37f87090e4e0902904c69b0fb62f5a903c6930e4e48161098b28a407178c87f52018bc647f407885bb0a96368481991ff84360d2a026c1cd039e01328fec0f1211547ee08185dca3f31a4c3938700828b05040a251c9897247228fac66923e9434e39590d2a3ef227c8d351f58cce02c28f9c15b080140162ef9004a3e3247466051ef861209ba8e2c01b09764712844c7d1211147b62908772a3d712fc02351e98d3e1c243e987d50031479e25f8708a3cb2ddc43851e385d2204a8f0cda110e1477e00b801b12e53d6656e847101bd07260e48f58a3bb1f4c3ea8da2858b205440682c5062d476e48388d2a3b31f444538898a3af148488851d5897e130400b8046a3a745c405a86eb0bb93c965d083850c263c928e8c18f01e9473e34f869d008547366c780f500f2088a8e5c04b022947263998644a38f08641a350ed844243b436951c59d0a17728e1c4b50bad47063e7830b102146fe194832712e541c63de9070a373102c44a486790ce46e28dec0ed068946ee1e48bef23730d140768be0a36f187c2ff51b590121ff416651b387a20f3c03f4ebb8b263aea8d8cd7721b206342a6807ea35f182c3048155235b146403f51ab93a625da8d4c82d0bc217526f9c3cb1be5469e61c919b234546962f58741191d468e43588690c7a40ca14dc2bd0535468645583d6a33f08441a1519d90da21a48cdc7a9206546661f0838285230a4400c51978fce22528cac3a5036a05828c9c3c1077e01fa8c8c86f231f0f341e5807ea31b21b443483cd06f9462e44f918918720f2c6d05189913e35ca67ec34319fa0d228c3d0ad0691461643c8bb9187d312615a8c48a11b0ac48465183863a089c631518182c201fc0da83cb05120e7a8bfc39b21a945f63e687cf002d384e0728e12a2f745e45218715153d45e6386871b1489435e552871b1495000e00190d6a1bf000c86f50e180064382876c00321d943ce00190f2a1df000c877401180060042819c00320650df6001837c8f37000c3cd4f0380063c0a1ebc00307ad4086001902096a3000c5a84bab80062eaa20ac00308293d5e0018f569cd7000c7354e658006399273ec0031cf9398e0018e628033000c00c40178006005a00dc00300353a160018e849b43000c6d04beb80062faa6d5c0031b5537d60018df49abb000c6ae4c39800630e25f0c00317c1) (ReplayFast.packedGroup 6 0x223c96585d71ac206e470952cb8bae36d4308488f8cbe223a722c01b0032005c722529d8cfe1c2492a488f885e223c943c01f08c627fa447c87d222610bc8b5854b093a13b444792870822229c3eb8ffca50f444c6b0801713fd444e04f81b51ac21842447c42f10fa13b431b80a1013a0bdc1748d610c22057c447872b19f1223e441881290fb10bc2a5846f18762c949518c292226007c446888f10fa1842709c0a1083521f670981bd15d621f400d84170af63f5e18992ac90fb2bac385864b05ee0bcc6c382e905de0f7c2098b77059a080c43e92869c272224819886a911f10bc6148c3b08de223c7098e2d8c960f7c7164e13885e30ec614801f13ff2234308488f803e223432f8610911b06140da815e885f0f7c4ff842f1fae384c35e86c925064b2c248929d111a223c963809b25a5223e8d7860b051a0e3c3ba87f7059922364468891111e1dd41cb8826911b46bc305828d07321dd444686daa59710bc70986bd25063f5c4ff83df25ba4b2c0de92c725b6122c82752dba59606f47eb842f1c261af494192dd13fe0f7c95e92daa597384c9658608a5bb384c35e8fd7085e4b74448888f0eea0e5c36d52dd9fae10bc4ff875f15fa4b5e02192cf808e2db2964d0f10691384e96792d7253a3f5c9648e13258e10bc4ff83df25ba122482752dda53a0f7c7ec92dba5aa15ec00d92d2a59f197c9644e13a5ae4a747eb842f13fe0bdc94192cf25aa20847ec84f109ba384c2dd9137168d4b2696b929d1fae10bc4ff83df08de1d7c57e91af0c16182404c8961013601f4146838f1fb213c427692dd25be1dd433f85bb25b64b2296fce8f12e54b764ff842f1fae2bf43af809901364a74305838f008e46bc14680450c1211bc4fb84010d024b64410876b11264b6e38586b5040646d296cc7cb0ee94b5e7eb842f13fe0f7c61d927b221a182496792d5112215ec00d904ea5ab1ddc1cd860ea59f0bdc56080989faf3f5c94e842f0d7a4a0c967841aa5a7005c82752cfa53a10bc7eb86bd250627fc9678bd5111222443ba928b052e0ae440952cfa506182c707815f00f243543ba87cb0835383e7078016a58b4af4962849aa5971cdc95e4fd7a59e4a7420d89ff085e4b2c94e92cf15a2006c1ef92d1112222249458fd709e2124c2dd92c98036005c40982fb21fe03cc4b4807f1fba3ff40d24fd79fae4b2424e52d18c12182c7ec92a124f14b3e4ff842f25960bdc94192b715823f5c410809909e213742dd80c9168d4b3635a8a571a5a2a9a965cc3b24f64adc70f860917aa15ec88992c980fa43aa70fcc3b1c3d4b1603e9110a56f0bdc74590eaa09f2f9c4b9442f93fe10bc364904f25924adc1ef92c525964b0c32592c709ea4b34247860f07360e3c0aa807f06260b32966c87b12e54b2e96292b708314b2605082ef05d23584886860f01320e3c0aa848f25714b1e00b857322194b1632f92c395fa13d430452c19aee20b42f080c90bb54afe8d988b5865222d294dcab3155a32dc525524d8bba17542f48884a09f493495b841b0142358417b904f085e1b2494d92bf251610ca95fc34b2542183a87cca5921f228e295ec53f08c6126a306cdb50c19493621789ff0d7a20c492652bba3660d22926c65f2499413e8278412a5730b3403f497d800225f2827c65f209d4ade04f8d6124f54ad6536817114d5413e3058609036a413c6b0524d904e182c30480d109e910be4ff83df253a10bc910815d09ea18249268403080e4ac6325865d10f6477a926c42f13fe48840ae84f5071e21bc1cc929d08de493420c908101420ba404c846525163bc492f524d8e161034567801b256113d66b08463013510be95c924d09ea4a741ef846f0e16106c05082f705e60ba495a928b0866204c45792b709e216d42e185e3085e015c4128d870e9209bc93fc20324fd4ade94e92b6a573493420952b78b764a8491052b5814236a2217d28b102610cc2178344a5672acc957c7b5155920fe9458813107e22c2926c65f24994a361b28344a51713b42a28590a49b13d491081b52542182429f8463251913d627a8c3b251649344348889255e49ec4568418a51727fc95792b307be11bc385928b18761822959cc3b24f611bc3858acf0036005c958cd451c8b25bc4b0877f1c894abe27a8c3b13fe0bdc201840d05d2183c0ae838f0732026443784652546204c4588837906e209a27ac4f5187649ec20d8c3b159e387e307801b002e387c25052ad915a204a955d09310dd4aa60c18db489eb30ec30784f50c114a96101826ea543032c93944f5813a4a9427a84f105d20bdc9518b251026222439587450e824aac2198437085e4aa42ed882325414aa606692a911094aae4448412a55349cc09e52a7954e2a445418abb155e394c59e52a5893e128c00f8e1ea54713b42a284a2a54349541ef846f0e161d2427684330686499e1019266a5370ba417b91b3085e4a662a28812a52701ec03e83dc964b1374230849e93ff2c9494e801913fe4a4c94c929aa5271a643649292a53f0854166529b93fe48841c7886f164a3584304864b253a0064206929787be11bc716c70b251127fe5928e2d253a006417782f7252e1a64364849709321dd494d8d610c1202cc00c82ef0d32080441182f70b8627fc18c83df253e192c39c887b25014a7e17482f711121644409529d837a)) (q (ReplayFast.packedGroup 6 0x127c987860f262e2404728801d22fa1ddc14b85bb01420c2c41f5329829e0564981d30300fd4c76376931509ba13c498e8901187616ec330860b030236d42eb531d8dda4c54395931d0f661f3c8be87cd00323dc42008f6f12c24c9e1179234a63b1bb498a8cf909ba13c499284930b764b44325931ca64b128461d807b0c1e1dcc6da88210bb54c8e3e791df22163b140d2532180fe0a5c0748098a63b03cc075807f1e3225cc4da8ec512a14c5e3048e7b0c1d4c567ec87490f92335a981cf19012d33e69818cf8938f259c4da8955138e254267cc65f261d1bb698b9305262a1bb4278931d094201f461d860f00f6394400e829d0e561d141b78243036e197496d88690fe633e298fca1d135a27a45538a61155e2934548831b045e207c35a85951a0644d41aa820717f21594919531da4423efc73dc1b725411bb698b9305262a192c3768fd9093e183c4378ba3027e0ea47238a6114e60c6c73d52af98f24abc43b5317a62e1bb498dc64b08de3926385926b2512392498cc3f714bd39261fb8e48a62f1bb4987872b0e8a4c3c385846f24d6137427885d701ee335487c4e4994ae392452d53158c12499c61d531394ae0f9c5345311a4ca2b2a987cfd9093a152c304530d94be0f9c538530b8f6a34ca984ca5b07ce29b2983c37306894c1631a8c288ddb1bb4981c4f109ba48da978c30d10254b6e00b815ea4ff297c53883e125b9499e30492d1013e358267cc80905f132f60578a8a8ddb0dbc3768fd9093a127c3a4807b0a8a152c88b8acf197a18240af80170fb20c2c409888119f11bb6395882f0fa23f6424e849f112a227403d807d222e2024332866302be356400e8017053a0be4376882697ab0f845344837a52e21646488d8886df2f5439a836e885f0d8c1a2436f885e4c0c1b78bd524fe119496d911308c220dc2d89266906f4bc41928836a6072f54217854b25ef1d04251527f97aa10bc2a58e2ca4cf46a441692f70bb538b639a87410939221e93388870af92f565ea836f25b6444c71686c9085e49fc57583cb25f6306c6438418a5f70bbc17482cca4ff38b4217854b06de2f54231846125b6444c24892fb0c920554308927f08064c0632e801aa5f7103497d801b0ada4b8630881850c914b6e23284630ef24a0c560839b0c2206f497052b190661752933c40d0cc6006a716cbd508ca118c1b7842f1c5a45ac97f8bd51c5a1224217916b0b621184231836f08de1c2c889923725b61d24188930122d60efc20183df24aa4ac4308839b24ce0b32980c42f1c5a2f5423085b10c6a444c91b927ea5b710bc716863506de2f5423085b1222648dc010854b0e5a49fc201824125b549fe45892f1083138b65ea846508c60dbc2178e2d15d649fc97fc28d0ef149fe716836f085e2bac2a584a30e564a8c5ea846108c611bc8898c1b07964bec385841907be0bbc174927f059938b67168d70a5fb15f400d4e2d86de2f54231846125464bec232846f037a38b49418ac10f9a006a97dc40d081e006c33187d70af94be639c874509394bde32e8da2a22706f488952c99066209c1969287865639625eac42f17aa16dc1b7854b25924a1a97ac7bd18494bc6050928b23c54a1e2178bd50b6e30541b7854b1fea4bc494352f38d6a2582978d16b077e0c9484a926905760e9430292e9910a175a943c42f0a9612742768ff5250e2f5431a8c151162478c97452df904a1a8c96f52e9883206e40de85d6a50f0dbc2178bd5250e16dc2a592c98d924252943c42f182a152c942cff5246f197c69c5095864a4b225eac42f10fb4b9c614442d8372368a20bcaeb07963d5a1b7c42f10fa1af41b79283082e008421a8bd5037a006a20bc41706de21f435e9283085a06f420d4c158b624252216c41706de21f435e92830d9210bc60a85b70826106c4ff882308593056617909509ba4a1420d441786de21f435e842f082e224630188910ee52e6e5d08a6493ff209c71f8329012d105e1b7887d0d7a4a0c2178831104e10d420b85b122d617640dc80cf1736010a21ac01f0a4227fa20bcc2f212a137469c436f982a21f494381bd085e1b242a58435085e21f41b784910a964a1c3248191031e06f432e801b05ee4a2c60a86c9069610cc209436fa50e10bc43e86bd25d2125c2db85b1182a105c39181bd105a197441384c30bb630dc209836f1dd610dc91b4417982a10bc97486350b6e21f494386c90a96197494581bd082e4afc21683270132106a60ac65f250d10d65758413083630545bb843505de0b32977c65d00314b8e411832706523962943c42f250e4b8a976ca8b152205c454452eb831e06441a44e13813e384a971d2eb085e4ba42db887d0d92152c20992bf085a223419392e2a5d710bc43e86bd25d2444c2d88637092e1c8469c89491952356430852e990fa10bc973c737185d4b964508c14a5c713d430852e18af6006a5cdc28b00321a8c5cd52df81a6025a96eca5f155a3664525529794ae2e84534487d885e152c7fa887d1062197c2ea84f1252d21f643e842f25ba06f430192b708354b7643e842f0a963fd494b84f10baa175c41081b925a74a0c20d52978a96128c7ec86370b624b2a447d1b3068921f6969864b111e10bc43e8635252d4b6e7fa92450e5647748838d86882f105c45891e385ee478a969c42f10fa152c7fa86370b62) (ReplayFast.packedGroup 6 0x24f44d5809b012e1a0431393490d6a16542cb89930b5e05dc42c536f98b2231a948ca89147e39c45454ef181aa16aa459c107064a1af4778810711661af49644d13a5220062459c6c90d7a041c1b784f5221a2fbc19287370e72126c03d807d0a8a2c6468988b30c1219749b787e91cd202629b7c8b1243a4984409936f013122ce886923d13f61ecc4b988b310ed2c6619283bd20362c629b7c2e704014dae3e5923c89eb0c9429f8c3b21e21b241cf8bb3212a0574381828d051213d29b3c31b21f1041e083936726aa1d047168fd926d54db69329334a6d7152c2f09369a62e16ea9b3c10726aa1d0424f5365a5362aea306c60d0bb14d861f08a6aa6ab1cd408352e78c4e2ab2911c34906860da407a42918c1e24046ac4107820e0a44911863525cd4c8e4e58a3ea447041c3908291182a152c08386c90e6e1ce461785b724454c165d08a6ea447488c97192baa447184c97183490752216493f4f098f664c124e3c329138d220641892371b7615e42614291820e1c844408f09020e0a444379223093240ca911c7370d924af439c8c1b26c22abc5269317205a488c57b52f58b8a209a784c107052221a443786bd1c7614fc81942919102041c38582910e6e1c8439c935508de4d94901932314b22ab45548a7b148a28bc1fb831b1fd23e447848acb20d62ee42c292f4a64711bc9b2935d0f6a4c8a9b2ca1d135a27a45308abb155e29345419203045e0c6c51b8af70096353c1fa83f3224e096426b8ac31fd20aac2c28ae0a6c73b4c9ae5355820e1ce43908737052222043649355257a4d86459935fa666372c9aeca5b1f4e291a9aac46f237e2aec54886270b5e4d5442c535b94a20f9c5314cbd997a2aca984c87b26121ed495c5357959633e443c49bba36626ea9aac3a9269f03541a45323959643e2990c0cd00854b1652f862714a54ae652c83e714d50a4644081070d921af439087390522126401a92b9258a4c8c3ba883f26ae182c01a93230eea4c842e28827257e4d3a991c7cf22fa006499152c5a572041c35e803511024a2c9aa52b9820e1af4148803509322204364928b258a4ae4994935ca57324043fb935d23664ae2962c7390e420274122890111624b143b7935b26bb1984305535b82b2025c1938200a6ab4d549acc8b125894d5e9a18e6b050e4b6a9aac7b30f9e06948858d3323bd4b1690e87748523041c39b86bd257a4b143b987790f9a240414852b9a652053c3b792b8a6a705fc6ac534f9c7e4d3c8df40358a3e00d29a8c287060a0b329a7c95107ee413a9a6c1831ab14aa630592a90bad49c6305860f0cc635826d4c389070a0b6c141488191021994305836f020e36a40d99211013e49c424b84c316d936a6332809f1b514d2e00b8153268b4be403f52678f962262440d27124ce2b4494581070d921af43e5883f0eea4d2c9a2860b1102204c90e8313061a0a5a9a2c7cb0eea20fc9a193451cd54d2e93387cb06de36ea700c1831c01499e1b7865f24cd271e18c8327138d499e4189266a69300646a2925300454d1e07392baa68b4be496d534380f2054c04c82969117222c3045341888a11241b58db8a67f35843768663113149c632f88310c1249c495e51dba3b6082a0bcc5ab02f2169a064c0c900854cf61f08a64a6770dcc4f3533986be0d1a99bc77305e21de299acacb14ad4cce6968a58a6631ddc0508296a65f1f8c745532d84720802992c20f04014c1652f8acb15754be63f182870ee94b360ac8096a42320bc9085267913a1bb43044fbf84360d0a70fc34504d20d225f2d267244239ec2dd46ed8aea3582276c2bd0691041e3768107260a325427692f90e8a01ec29f849f261e183c98b890110de2e8c325813f1ca23efc1d4917d0eee09ec2f18e1f17ca293c51181cf07da109a70fca6114e60c6c1f0838089db1bb498a84dd09e2041c9828ef310de1fcc2768493206533e61f68a4e89db4c1499241078dda0dbc67c84ed1c3e152c60a8c290b6e45ac7fa831323664b3408387f308922f040d885d6820f4ca478c80970652041c06952cd8a9646cc24e872b185245ac18992f90dda0dbc96687f326071124222836120c14b362a5849d185245ac2db8f19259a147c30193030eea20849385303850e0aec00b91df0802442c95d895506324c72966ce8b0eee397c46892ba9c3f13b43768e1f1202146461d8fd909e24b343fb876f0b764b4607980eb236601fc94f8096a59b1bb470f89011fb213c428c8c3b0b7603cc07593029c3f13b467c86ed08de1c2c70f92f90e8a0c5403d807d0a7e127c987860f262e192c72885bb003a45f488887770cfe25dc2f18057259a080c1af826e9c3f33e4376932d0f661f3c3e691df1c3e2ea4968532d8dda4c5439584dd09e233e499284930b764c5c28f883f26421dd441085db01923962990c5bb262e147c41f9321050e005c991d1df0802442c7d38954a63b0fdc57b483f8d460a443ba44ed99f21bb441f854b185216dc8b5849d25f213b43959323013a4c7499686070ed61dbc4ff92571046025c06989e702020dca92bc327042a495a996d32b012e056430881bb0652034a995c6a305161de298ec8b126394c8e458931d0f9e45f43e6801912e626ac4da895126460ebc1f390bca63b204c15c82c105861dd44128348907f33e4376931d25f21d1403d807d0a7e))) (q (q (ReplayFast.packedGroup 6 0x3a2465f8109207a330a60ac2f127052c3e7dc8e4906de00d43028cf515d630546368b0f24e2152c309870b252a128c395874518364c6a98fcaa31ce2292298dd2550c9611bc9848a910b4e165c98f52958e4233d439c8c151f720dbc01a860515d631b4587864b26be39243908cf518361ce41b780350c0a2bac60a8c6d161e4a2e5268aaf1ecf29cc4e58a60961f0f2c5874e49806a33d45758c150cc6199444f928b00361f647b34cf5806a152c938864903223ee4302836f08de197c67a8bb31c9133d67dc865f182a31b401a854b24e219240c8818b00f20084302864b0c260dbc39c872117660a749c3935f14c233d455d52878336431a938d271006a18d42d88c1509223ee42309237263549c61b780350c0a45ac2a590e10c6a16c460a84911f721184325846f0e1648dc63682850746464c9bf88b127093ee660a8465006a180c99b8c6c99eb2e845394c15806a0dbc083854b182a4a542504c158a9618148708c1522d63ee467a902a9f730cac14483a69ca34a1c9bc4cf5865a396201ac4f508c600d43044c6d8cba198400d4be5873e0b94222403599ea31b427a846308ca00d49c98cf50e821ca439a864b003e0dbc7dc8be5094601ec728927126124a9a5f2ccf50bc233d427a846308ca00d49c9873517c93ee63a08735115e4da4251807b1f714da69b488450c1e3804728539389ea119467a92ab905a347267ac4f508c6182427a8463003e33d49c9860f12024aaa9c2c46508c21974330928b270a006a9c9c65f2725465e417919697ab2f5452b539388de0dbc27a8cf508c6119401a93931c93192c724539588920c3400d53938922008400f84630c1e394403c829d02fe2404849864b0e421ce432e801b270e4d7c9c8ca6115764e3e548938da71229ca9c5ca5d156e2a3453793898c4e2e82984d30910ed4e1e39c8721061a11243f992aea70b1f5440982e70e1133d65f78cf4a53321dc43d87b5107133d632f8cf4a51343c41cf4cf589ea118c23280351202183c67a92892532118c307839308ca380a94cd2890fe60554232846100420dbc192839f253201f414c938385da361a9bec3ed14dd4c565c28a68a513055494483bd11614abe12182f8a5130dbc237870b251249ac192839f251211bc3859299090e12343a488b10c96094c60181c11cd24abc55986270ced4a6694c807ea603214c2d75299850a4c02944c6c9091e197403f801b050a46d267ac4f508c6119401a860f02aa2404325836f08de1c2c9be8cf50e5a0c9494c83a9077a49ac944931525e32e14538529988ca0e7c97882e525314bc6010829900364e0415c839f104607e441d4cf589ea118c307890108ca00d49be815506de0c9467a848700fe43c41cf828505724e0400d4cf5864a192c1b7846f0e161d2432e801b06164a641cf90f125e2151467a53818ada15ec409537fa5e24a2443b88390f6a4b0a94cc28505e24a6403f537d82aa1b24247807f0cba006c142830721e20b3201ac901006a4cdc00d537b929a290a9bcc6bd104d4dde41488a31b214dd66e58a46a6e70e743bc4af395e61de29b8d36b247a32d48ef4dc9865637222dac32b0b69439e3e590e6a6730c5c40952f3948a1ed452352f1954e2ad463c8abaa4fb1f6445392f09a274a2c6894e798c12182c29f815500fd37461f68a6c91670cb4413483b8aee15ec384483987da29aa2dac295074d13d6083836f064a13d42da854b0b6e45ac8788dd1212916d627a8107064a22cc41d8e7909e216d44228839093a0d1c413807d03ea1d0c1114e7991661ca427a90ff020e22cc41d87411fb212749879117105a197426188850bb539ae53483ed24f920ee19286bd0d921264413883b21e522ce0838bef09ea0c941b7846f116613c42da8e6b1fb212749879117221a01f42a292f326724dc404c89ab05320e7c1d48e78a6e30c9434f8cbca6930c941de9268a6731a6c65e52f38c960c9438587492692495499c820304224bca99cc7490c961c2c1a3933904da197c92f8cb524d54d2619289fb008e010c4b089670d021ad41018349072a1ddc5b687b310ee25ca98ac85725eb0fb4920ca690efe29b2735c6c913c7126484a48b3820e2fbc27a836f08de1c2c2dd80f301d622cc3908e6b1fb22404396931525921a7c04c89e29cd70c94237849321e201fc1cf8bb305120a34142815b13c726ac04d8e44916713d42dd80eb01e6035487f810717de0dbc237870b13c639ac29f84931202182432588b30132026c4b3888123be396492088769167041c27a870b08de0dbc5f790ff0b7603cc07580d513c639ac29f86090926015c3a489010cba22ca961cb8514d939ae19290f100fe0e7c144828d12c226ac63c896e93c70c9438586bd0d92125c24c87391cd643c4150839f05120a344b58037125224f44d592c312d2259c4aa896f0c961a2402591cb1fca449c91489e3023122ce192821100320a3c11c830b073e0cf4137487d8c96372a27ac87d06de041c27a8325116613c424f86bd197b4bd43044131869204c41a14b258c4e2a2a459c8b3093e1cac45984a10a52041c5f7849f06de13d4886832508de1c2c3a2934913f62c9430489010c96197400c828f073e0ea49358e69255e32f2734d26510ed344e00c8d131cd20b9c40947e98fd24982592c8b3164a48da9a4c02312aa259c04c8961006e) (ReplayFast.packedGroup 6 0x56c19286d30442086430586db0c221464290807f21c23c2c4b94b019602131c34a80350da6088410c86610c961a5427b85c90036005c82783df26e205541e38bb2a4330d8490c4f0b83723c2a7b7c0171edd2c0626386950e6e1ce401a870b0da6080c1108219064a1a5427b85c9235e2c045568a4b150235140ad822f0c22353c28c8521146a01fc04b81051e17063c06944f78f9e13da580d1af0c260c9436d86950b921a9c42a8859056a0ea48728b0102b618445d983a50a3210143b7859126b12c068b586130e96006c00b8921127a00dc7938daf0c9248f429487b30f1a21e44a983fd11b525e64a485dc9257006c6d189788b93147c3e68772898f172439b8a830e722ad426380350e162c042cf8aaf0d122aec52689e9135a287432586a70cba19848ef82cf19ce3b1c11790af1afa15943d991fd146e012c6a7892b04b215fc17d82ab10262b844588919083a0c0a674c61322d6216433b82a1250d2c06557870b149a1a245489229157627a44d68a1d0c960dd46738ec70c4e216442a86770f0e33a486345c9898e1cdc39c80350e160c942e491fd0b3e192c353887710f63a8c1718f0b0f761ed44ec899d155a291453d8a2f19ce3b1c0258b011eea24ac2df8c2501aa1e1c08c867310a93c2e3258ea313ba26845598a7d160216e42df85c501d6209c34b869912dd172639b84c70c960dd443b887b1d46172417187bb0f6a26745568a7b1512339c9738c7d1dce216433b8787184a33a60e39176960321ec43b82e30c2645ac42c8677054233a22e4c87b10ee0b8c75189dd13422acc53e8a8b0c4e3c2c63e44c78e6e1ce401a870b098e17245578a4d156a1a24541822f215e12948fe92cb146e1fa45808d4e8d7b1f0446d45c9898e1cdc01a92cb0b921af2965c325003a057457e80eb254618cc58cc22121291af635e860b0c1216fc4a487e90da6088410c87030a2a259a35ec3250c6645ac878822106921b4c2d988210d79172639b84c7006a47f438587390b9229f45238a31045e353c10186d30d2e1a644b78afd01d62b1631990948b930c943858a1f02e212941ef85c9003a057457e902b25451726263803523fa1ce43f486d3044245ac30586090b7e05546dc85c9067e0d0416c46bd8d7a176248ad02b22d513d646d89170605131e27a841d0e6e1ce41ba80350e16245450e89ad155e2a4455a8a4d15062aec11786270d12216442a86e50f0a45dc0bb81730b5e131c33e4915883a0dd494d8915141a27644ce8a4514f62aa454492e718fa36bc42c8f270f0a45dc0bb81730b5216bc33e85950b2e133408c8a2f2036080c12b82271589245648a8afd0c12182c0aa8b190442086403f851512aa354665b896e922b4a6c353861310b2215479382b5122a0f7c43c92ed10f605c43e086551422277453e8a47158608bc1aa890f103a3d343c649159bb20ef419286a7159a0e7c0ae81550c0e2c646a88649043214a414c82cf013211b42528a1f142227743c68daf12293ff628d809a9c53146c00d4dd980fa38a26a8c6970d3202646ec44f58e6e1ce401a84f515fa1824305894902aa172436987e990421af42ee45c98442086403f85110a2a14f404c87e889eb1cdc39c80350e1613d419288270d2e1a6435f92eb0c9201f4951815d0d7a011c2ee44f580b2208441184f50da6080c10c92a30b923ff46a852a38c22150487885d397660e9417782988b9320840ae81850c0e056c03f81db0a8e174c2e4846d0132026c3f445d390424a5423685d3026a0cfc09d4ffd8c260dcc94d885907520d140c7807f01ea15045d64d51955e29345418d51146d39467fe807e961f057456646bd8d2e1a6402144f59042128e11086d286df46cc16641078036056c3084035806a041c31a8131161e152c2518ff506dd128e3908130820f00d42a581071fea04c458784a30b624ac2251c107006a152c7fa8131161e0dbe25184f12561041e09880350d7a4b842d884912592041a098c4f5026230ec01a854b161e4d5431d84a309e23fd496584f5026230ec01a854b09422c3c9aa861102b62bac1e592a31fea0dbc43587f31ca234629aac4f502622c3c6b84f57905a1772098c0350a9613d472480350a961b247ab935508c6122c9af863b161e18446da846109ea17749658823026217ca9c3d383070a4e161fb902ca707296c5308a5918c2293a098d03302614dfe9758648a6f308bc6be5369a60a29727abc6c909ea2c3c01a854b0e6e4af424d84610c2206140ad807f26be0f2c7ab88070fe639448da535f89ea4b8601a854b0e6e4af458792e0a5ef32dc5585289845e28fa27ac4f5161e00d42a587351fea46a2942d095064a0aec94444f589ea00d42d8854b25ee4a1298dc3e114bd4bf63e58ac0a5ef00d4248849706de13d42d888809a271a2437244f5806a45ac2db86370b622c3c2a58d131fea13d4231848925961d2410d9094a53329c45568c61156549c694c92c29ca30a1497e4d13806a18d48b585b1161e152c1b786bd0d92125c39c8491020e49c4308815d02b639444119295051208047dc8245116202846895295808e010c2eb52718c0e252487085d49f730c4c8c982cc9ca3394419693789d131c8c39784a29c931cd497b4cf5845e291a661d19307452c3e58780350a961cd43a087431c5a128c02c801f0b6218dc2db882d0cc2)) (q (ReplayFast.packedGroup 6 0x4f8601f803d0dc93d3e32584c701b21d2454f8a431e9e4f7c52b8c1b139629a29efc79320260a341e58adb0de62584351832b1b92172427b83a5036a0062809caeb235d3d3e5528a8713aa28244cc8f4f10324f7493786530caa31f442c85a70b522b0c15a853920254f763e08e089e9f2a1c4ea8a0913321d2c262870b24de194c32a8c7d10b20ad44a687c1011e237c5618957169a1e349e785391e9d4f5628c855091830bfc46053bf969a4f3a06cc4c70e921c2c9df8aa1148e03649ea93dd0c6a2e8c8d38a6d0ffa3b145f78a5aa7bb2acc55488770f822fdc4d089dd1422131450d8ce727b631163158c44a7b701ac57089471586161c018867a99c31c2c2378ce102614f6657085870c5a073433c53d5948e2aa4550925527aa306c9614f1795c225fc78b53d7857630829eaca8b156621ec43b87c117ee26844ee8a1114364f1c4e78ffb98fa189c6738f8722ee21624e7d02500e503669df8a471552131c55089a113ba284492a8749098a1c2c7fd8c1b14da273c06c8a8a939f18d48d38fc70ffa04c206cc6550ca6273c43c87c111be2d349e780d9278331244e149cf8caa194c43a83ef1fb64f1446f89c304120abc15a88cd04b6273c0274ffb9566291c3858ffb0c96291c9e08a470e164f4e2ef93d1845e1b941ad84a501ee175a9e0c70b277721d44a64ffb9516316450d89a113ba28449e093bb177219549e2808f040e08a448e8ffaa777286c9dd53c19516316450d89a113ba28449dd8bb927814f3e0068229095a1b929e3c47f0f121ac29e0c22f23060d6c0d380d8a7772a2c4d089dd142221d49dd53bf898e1d2438593bf148a2a7c9e093c7155a4f369e1887aa78f26744ec8a0d15c631e46488c97041214dc0bd8925918a2494628887710f61eec8388ead07e20ee29e0ca9f0e1617d49e08aad279a495454f8c1b14d64f0c5449183278d4f3631a91a70ffa4f2e01a8fc6a78f21e43de810f278e2ee44ce89d9141a390c23b88bb2793195446f53c790f21ef45dc899d13b228343c193c58caa03629e1cc1b10714f064ce89d9141a2b8c63c8c91192e0ac429b817b00d6314449f9041163e195483850418abe41029dfc70b0f6a4efc9e088772786306c6308a3aa78727c44c08a4b1e1f2b8c63c8c91192e287c62c8171056214dc0bd901e926b3c3c22c84ad0a1a243449a53c18f6a4c9a22dc56308b612b29dfc4c714861c2c65b53bda0521d729ddc8770dbe3f6c43c8563035203629dbcc91209e2c7a876c0f7022d3d2e25880469e7301f48764d0594b21ed452d44c79e96341479c84c69ecf03ac2df44c79e9634143d184c71ecd3e869db8fa09ecf2abc39c8f6714993e861108aeb1f414ede16387990d2a0864819851922214ed65298d3314c94d8e56593829e9734149dc87a3098e3d2c34a86d30442086457591111f4214648194f4b9a0a1e8c2638c1b0e721c2c87c83f726c628344ec899d148a2aa4535831b1d8a2b2c32586550ca61ef48c18f4b10de182c1d4813f270d3d2e575863505424bb47a58f9ea76318440c2879aa5df17b455e5021843e1a5481086d29a1703b41a544e58bba13942ec4d05a5de4ee439c93b10d2a1e446858a61149a1b4c110821922221464290807f237e25cc0a980e701a603dc557831b1a09342e9dc93b10f221a54369822125de086439b87390e16080c88885210a3201fc9da93b71a1625529dbd1110a3201fc2908203276a4edc4b38d0b99aa0ca40a980e71a154ede888851900fe14841018fa727694d660799358a76b294452c8a3912a20ca40a980e7045e034c08182570096288a0cec1a703393f061168fc0833b067408b53b1a5de1cdc39c870b276229845578ab50d122a0c52689e9135a287418d822f15ee0fd41f983e1169635f485783590f6e129c0629233011e237c5fc891d11ea09fc0f6820501fe0c0c78853b18e721c2c94d92ef0e721c2c9d8437787620ecc1bb8f0f1d594ec687c93b727762aa418d83f727623fdc42b53b195522b2c4ec8a0d063641ac83883f71f2226741d993b518a218ac9d853bb996e4d729dcc6c502614ede5228ed3148d4ed650689d9133a2aa43c2831b20d62b2c8388c50a7670e943b4860ea75f0fb453853ad8c0a17142dc43bf877e0afc1cf52ef898e1b1c3c887390f4e1e945f58155275e464c9d68325159a174c6fb840325dd4ec642a929aa75f425487980ed06e54df69be8ab8a75b055419293aba5d6182a9d4d16b0c154e9e9d08a80a74b08bc1ad53a39042197c01753a18c4e29d2963d2c715f94e7e46184c6a73b006c967cda3259d3ff63ec830d05f12b3e7fe8ace9eff198c7bf539b87421814017539980360e6428d8610a72f1f5c4095393906200ba263c035098e4e5c34a9392882f105c4345397898e1cdc9cb88210d2e1a6435f939912e62fbc84f86350192038c2f9922ca7334e5c35f8825098e306c39b873917de0f2484f83432732192c3028cef17614e6634c86972732026c0718372a733334431c8d1b0fd14e5e263803527274dc436946f3865a1bca9b8cbef04422baa9afd0f107414d668b585bea5470c940ae92a315f94d56258846ca5c303242de52878c1618240aa851500fd413e30985050c113c2e0ae8afd20560e84308916b03222c062a08648898f00d426386950b9213dc58091df0cc21a542e484f723be) (ReplayFast.packedGroup 6 0x36403280350e924bbc5168aa5281629a47c48a57278a0f7c7a74981898e1d2406c8065130218d43c993ca9303131c3a480d900ca26047aac7971bea3ab68b5935901e649e24c0cead098e1d2406c80652816260443d83df278a4cca4c0c70b098e1d2406c806528163ab401a8f55149627c44de8981098a339c82e8c5917ee4f6c15090e1a6b201fa7aac4c70e920364032940b1d5a1c2c01a8f55098a1a04385890b27c208b443d83df277e4c647518a1b20ba2fdc67393da9eab13148708981137a27c45258a3b1eaa4bbc51050e1898a4bbc340890b27c22fdc43d83df27d24f1482e8a1b21c227e49e88a4ea1c33b144fa8a231eab331c43b862d0c561efc3e093f927b53ab6263874901b20194a05864b0bbe3ab43cb916b27521c0c2dd4ead898e1d2406c806528164eec2ef86550ca62ab44ce89d9141a00d4a0690e114b23fa471285b900fe184c15088550f1230947568f5510f1438601a864b0bbe502c65691930f661fcc3fb87cd0f9e21e420083df1782056c2ec90e10b715036263874901b20194a0593bb155a29aca068a5925720ebc85e540d898e1d2406c806528164eec41c8f4ea8171e5428c858f092618cc2a853bb81b2019432593bb0f2e45ac9d487030d0233842df53bb806a131c3a480d900ca1c2c9dd8a4b0bbe195432989f1137a260482e8c591586237c5a6940b14723fa45708e25054201faa05c681098a32b43d9913510f21b7ca04c45b280b0d3440f53d3a0ba4fe462c93eea7771a04263874900ca1c2c9dd86810c964f4aa01c0a9015610a2939c60b0ebe3d9c2df932924e53d3e01a84c70e92036403288790f6632b687883251f8e45ac14694030eed0196263874900ca32b454f93cd155a2a244ce89d9141a13149738ce718fa21dc43d8f270f121e2c17193da995b019426380d90e923d3c6569404a80f463c891540598364c527b8c0171ee132b63c980350e1632b29ffc5570dbd32b69ff8b851959500e30383a4a7ff50042628ea30d0221dc3e093e127fd50063c985190b1e18e42a853ff97ee1a043c993fd0c264f628f2c8ad23c94ff633b86750062236c4a0858708fe14d435853fb8a32163c2a85249a78237cc92453d9a06621ba7a7c065098e1d242628f4f133228244ea8a87154a49bc6738c7d10b221dc5fb8675056a1f0429a93da9e9f01942638749098a1c2c7a78981137a27c451f8a4b19ce417463e8c5917ee1e2c9ed4f4f80ca3a8c03284c70e9213143858f4f139a2a3c4c8905d19ce286c1168bf727b54f467f48eac9e9f3d3c3408065098e03643a484c50e1621dc3df87c119c24f849ec93d10a521e5428c858f0aa2184c33b867500622b4a9e8c87b0e164f429fac80709f54fce0658348a7a34f441ef93bf26314f4634093e112164f427f3c6311fcd4f66340890b27c229c49e8d05d1ff53d3e3408065098e03643a484c50e16242c9f0822d1d463d3c54793f920ba2fdc43d83f11586236c4a093d89e9f107445888771e9e1ecc03e87950a32163c930d26110260b943bb4e519bea39429dfd1b3064a4efc5664f4f883a21ec7a78a1b27d14f16878832527830e849dfc39f02aa4f8a7a7c41d045a1a049f0890b17ee21ec9f480a3a0ba273a032c4c701b21d24262870b0c963d3c9df8065148a2a248f98a5901463cbe60d8a6a814719544ce89d9141a1d2c20e88391a66028c8c282091e5d47ce3c99013051a0f2c56d86f312ce1a8c19585c921ca47cc1d240a38caa461443c82fd1e5e0b8405184291fba081c12c866f009e23244658ee91d2a2b82032c64b0e1601944c089bd13e228fc9e08a39183628ec1f68d330f821a04794908d18921aca794c6550ca62b0c474824b278a3bbc0338009055e037479453c18f26404c14683cb15b61bcc4aa86a30656172487283a502b63dc2125c8790f822b0c46d8ae1122e0c0405140658e1601941258cad98362992125ca010f2621443a584c507da4f0412585290d02192c819886f0c260abc51485e727a10abe0e7913b0cfa14c48b7424b8caa08b434093e10ca62b0c487892d12161e3c570916f1662073424084510dbe1b9443a824b085101963c98065015a02a40558c1b0cfa27e43098cad08550196385822d0d024f8448584c527e6019403489c304120abc7b9825b08ee194c32a8b5911b6165c464804f01ae16a4337881f0186044a9dfcf4f098e1d24262870b277e28344ec899d148a2a2455692e718fa194c32a88590f121e2c9fa8c8927ef3cbc43c82d505be0952644c2070d5e16bc2d3817719114fd64ec8a0d11b64fd461253bf9e9e131c3a484c50e164efc4c089bd13e228fc52586530caa189c82e8c7d18b21e2c56188db27de4fdc5708e5b9282396a9fcc78b124d4efe7a784c7277e1d229fbc6530caa189c46d8e9910b24fd64a0817327e3161c33e53bf8e1613149f88a19151e4efc4e18209055e416a9f8d3f114364174385822d0d024f8448584c50ca6195456188db15c22504316858710b205cc33e53f38e1613149df49df8d42277a9dfc22d0d024f8448586530caa4f149df88dea7e302b40548a010c4e19f29f7c6530caa2b0c57093ed8c5a4fae1db8858845b08b43e09134a7d30f7c986832521e20e7c6e483a1051a088c3818348a7cf14ec35853e5845e09629f1c28d00fd44861db912110b141763c4905d22dd)))) (q (q (q (ReplayFast.packedGroup 6 0x79489a88750f820e2c1c188d502da3d7a8d6d16b2752182428c87030b7d408e1b7826d0c960194a1290230c1618240a991aca0471c2c3a292bf23ae192c32986552046189c79b8a89139a28044c88cff27a6182c3048a65036a06ac28c91b31805408e38591d71fd2216442a83a9056a1e249689351204633fe35185c919fe006295fca5114a64b1452c8b3d257e2162a12c06504da0dbc8eb864b0c26509442c8329075250aea15851900fe09a60c7826925d550ae19486110196387a134c2690689475e01086a123ad5096136861310b21c2c032874510aa4afc1d98789056a0ea4329865525a2084419392eb26a30c9c1089250a5a3259c01b893d12524dba95fc78914a2294c4c289c113ea296423e93d30b5e497e0bb91769e1326d40d28cff8f9e20fa1b7c03504da192c26380650e8a0c447848aa50ca60dbc52b89d51412266403e82a123fa015c67f86130c5649cc9e88d4c99ff086c6629297284e4d441af8cfe86df131c1b78aa49e1301e401a826d00ca1c2c92f92d1155a1a04639807d043647f451a8f0913560ca407592bf069229c498683a9193131ce350852108da31cc7314f099e123c62968c64b04da497c01a80650e8a1c2ca1586090a3e182c3af831100f201f4939821b0f661f3c3b785bf23fa4b6c166833d00ae4b44a12826ea857192c136925f00ca184c10d8cc5116a184c1888079006a1c2c662942b0d42148421a846d1c76184473184a526821ecc5ef9420a4bf01e4136864b00ca1d146ec836f13ca28645568a8f14be1a0432986550c1618246da89490bae17cc98c810b06362b2c0878e9a86df37643af8065062201f43a2821b285a182c30481590a3e45f47078591050e0dbc92f542da8564b1479b8f5b1e3150ae10d8cc5284e02649e55429850e1dd441085dca84f083c14582cca84b089443c91352571508e350852113a5508652c8ba114d5507e5cd8a52a83b29445d08a62a7e70ca49f953cb92a2025c04d8041008a2e84137835f034909b632584c700ca1d14136877d0f2e3d3c9e59411a02a2a929e5c77d10aa184c8d75015955a2a0480a8a8e84db192c03293cb098e09b4a088064a83714644fd5411954a192c8598cef24de21641d491af28220a54149896102ba18445ce8f0b283314640c7807e84db192c032826d279733bc7a7426d80ca1d14385826d14f62a2455692e708fa21642d385af07520354776876584061d9279bc62700453c2e1968f0b1e6e005a136c0650c9633bc859826d235d4ece80385190ef142ce35085210b9213dc083426d864a1c2c032868127c2242c3258cef2166099c18a826d27964a9428c8343072a1842952c07f21e2063c1a550b38d0201943a2864b19de4ecc1af8253077a504414a90b30a322eb44b58041008a4a9465750b3877a0c94859807ea8230c94803839f0a320f7c6a68776a7671c2c032868127c2242c67793cb05260a54458870b00ca1d1434093e11216192c67794110a32151c30888130f9a4ecaa08c07f2822505e0aa8610a823147c3b7859124bd4f2e32590070a3227ec3bb87cd0f9e18449d9c15d02b6351449e93d31369401e192900700fd4c7e41c8878a5ef089491a4f89859a1bcc101820f195e25aa677c3c506220a3410d82cc80cb4bdc677879300ca131c7c452f780ca4bdc0328cef098e1d243cb8df51d5a2adc3be8c7d1519498619290f127653e265248aa328222aaa2abd0a90cea2b842ab89430cf133be2638065155633bc98f8ab099df33bc60d8065098e1d245558cef1f1229bc9e59260a803331c51953cb80ca33bc2638749006a500481993d910d62bac3f9828d1e322b6c9e554158c6a3f1a7c4cc1b0c9600d47c48a4914de50544e58a5ca82b404c1e5828d0de6265c6e4832b1e320e940ad908099df019467792f6a827184c64852f794921c2c97b8aaaa82339c4558540f9ede056c81593a8a3db39f44cb86a123d950360ae832d1e162e741d386610526005a73ec6a3065639f29f4c32d1e153d561f789ce99df0194263803515462aac524874919de3d5452e93e91d8a29bca0591b30bbe3e247e385bd22d603ac1899279132d4fa632585df1f123f1c97185bd22d603ac94a86a30516085478c82010f9e09127aad40b195a1ecc8924cef80ca2adc2638aa3155629243a4870b151a33bc7aa8a5d27d22fdc50d8681278e28544f089a527a221ea9f4c0651556131c5518a49156e2a343a4868119de286c7aa8a5d0e164f1c50a89e1134a194c32a822d27b72b0c7f48ae09eab0c941de8f55278a2b341cf851926aa056c14986a10b92006a7aacf550a3e1f344fd92d50eee37648bf8b9c9eab100c2028f6e99df29245378f5519de49867628a5c99df33bc9e2807d0a32163c65a88b124c119e65618587038e19e29e5c6f3132d3d5655b80350c963d5428c858f0aa2184c7c4861101b24d564fd815d132d3d563258ab714362a3401a86810e16189c32986551f124f1c06c8981a78a440450a89e1134a1ecc3e08ac315c2059c03f86491e322bf44cb40d997422972032c4c70e9203640328f55098e1d2406c80652816260431a93d89e9f45ac8d749819302131c06c8065006a1d24a058f4f26aa21ec1ef93c5277734b452b5355a81646cc32585df1f8e16f48b580eb06263e2494a927985164a7a7c4c6a10a424d527a7c4c71302) (ReplayFast.packedGroup 6 0x28444ee89a114fa0fec65ec78b0d662e36158885682634acc43b40a384da131c05181312775028e098826d171a028c0328cbd2666391c43d83df10ee1ecc3408ce1240616fc07993171bea146493991b31cda300a65ecea310ee21ec171870b197a27644ce8ce9155932f643b887b05c61a0448593e126323a8c67449cf8a4231cc0aa86370c1d0fee1fd8fe48263028c13680650e8a131c19289bb1d6e273c8b5807b0f2a146488b813113f6443448093ad0aa2480c0ec8e390fea1ddc96a839518062e144da413182623f648188df4939f26ec4e74b8d84da01943a28a81171a1d145288a7b13fa27244c6900d17ee21ec7f493d10c563e1a5c6c06501461d1419289bb22d6273c3ca8519006a27ec88685b912d61a8465e49cfa2d64f14803807f07364d649308130814709b4263806501462aac5518ab7151a273c546868114ba1c2c3a28a7f08fa2ccc1018627174221642d78a6f161f0ea406a922e939f2adc385874514fe1a045fb847d16664f1c35882b30efa28544f089a510ee21ec3d987c107be273c8f68b0f14dd144645b88191e990fee1ff88da81471d2c13684c700ca1d1428880a313ca28645568aa515022a3c80a8a5f0d022fdc65782b310f63e3c4878ee70f1d028e288826d098e01943a28b8d014628344ec899d14f62a2452c900d10ee21ec17183fb25ce431c42c4b8d8e8a266450489d514f22a1c52b8ec51dce3fea051c51104da1c2c3408b8d17ee41744858c5927c221ec75180a314a631e680693d0814721ec82e86810146312a5c6c6810a2209b403287450e16294453a89fd139226349d38ba1278e3fea288c4c700ca1d142888a81151e2a9480a8aad0d0232bc1598a1913ca26a43a5826d17ee21dc3e08ee70f1e254c4ab88db11ae00c4853451180ca26ec13684c7171a144443b887b0f660f7c73e93c500f648f4350940d12cd2e3643b887b0f660f7c73e93c500f648f4350940d12c1144613680650e161a042888bf720ba21ec43b82e31d46242c9f08b8d04a6299467393f900e52e36385868117ee32bc015905d189631649f0887b01471e2c0518ffa8a230194136874514ea27f44e486810e1631645fb93a727f909b626380650e8a1c2c1368aa3156e14445c68ab08d7b11f463c45118a22192c0328745098e1af48b5875f0c124c3c28c90e08d7b09b4032864b0a223adc52e8ab7098e2a8c55582a1188a28544f089a50d793ade4dd8f4e8a2309b42888a5d151a2adc032874514fe131c5518aab142a27844d2870b19df1a049e38b3d0f161af2288c26d151a01943a28a7f098e2a8c5558eb700ca1d141368a7f098e2a8c5468ab715561a0438593c7167a1e2c28849bb8f2e33ba35ec6530caa3fa49e88c510d7a21e24c0c28d0de6509c4cb45118c9642cc3298655130214641bbd3550c2109b626380650e8a1c2c2fa826d24aa0ddc5048a9f24ca29e45508aa51172287c0b882df0ac6282c2538905121a316c1fb90290f0e0a9c42b437784da131c92a80650e8a1c2c2fa837714322ab45598a8125660a9645c8a1f02e20b7c2b18a0b094e24144868c5b07ee40a43c182a50d650dde1bb826d098e1444032499b878a086c19283428a23495432587450e1614443be88550c26266c3d885430c11266e3be88570d660ac4101807d04923c3c84a90f301aa03c41af8b8d1335144667087450e1614443a2870b171a296c4dd900d8f163f8a4ddc70b13753c3e1508b8d137728444ee89a11552296c82e8c590ca619549ed45118c962e344dd916b27522bf4304928702aa056c4b7807f0a2200641858239049208442df80d501e2015c137835f14da4fe44cd49bb862226ea5c6c64b0efe4edc35c87b50f7628344ec900d14f526ee03e82a10c9609241e2821b064a425416689bb01aa03c413d899b0efe3244827875a933728444ee89a1155237445368a3120ba2ee412581a713350dde13684c724aa01943a2870b0bea2e344cc8a0913aa2a7c9328a7915422a9454388b9143e05c416f8563094e282c482890d0c4e31f442c87870f0a0ddc28693bc971b131c136925500ca1d14385925f171a26a44f28a19155a2acc5408a8f14be405445c8a1f02e232bc23e8c7f0f06408a5c6d2551e1e4f1c95f86530caa3fa46468c7d171a28444ee8aa90f164dba92fc26d098e495403287450e16497c4d489e514322ab45598a81151e405445c8a1f02e232bc23e8c7f0f064b4292fcf0f278e0dd4646862718fa2e3450889dd155229f442c93d308fa497c980502385be078c2b1901f20463e3a787ca89151628044c88f0ea5a30b7c0f1901f1416408e7a2817886df086c928426d8c9601943a284c706de1df43cb8df504da4b445528c7d150d09b61b78df50f2e1df4136864b098e01943a282490e16408c968d16b275218240c08fd90b7d408e0b386b925a24afc42b88550762194c32a86270c562a244e68a0126dd0dbe136864b098e0dbc8eb902326a245aca1293a8a6a3408c136836f23ae192c26393510c165096304851900fe053c0a98cff12c14d4603284c7154a49bc94b835f10b20ea49a8832928554d468eb896104220d2c0c79350a0470dbc01a826d0c9601943a282490e1646b481192d1951e2a045568681195e4054159847d14be28644f289a90e9617d432986551ebe3a5c0bc8ede9ebf20742cb903f03c6)) (q (ReplayFast.packedGroup 6 0x2eb2580c15b16024ea414686f3074a0cac4b94b0182b60c945d983a503720a544b980d30c22063c5804cd399fe477c4b982930de5317e19583a498b70a348598f190de625ca61cc2e5102526360de8f14921f0bbc1d047f5850a0e7a154c63518720a96779886917c235740c192210b7d09b66da85dc8497464c20184488223007407a40a389960462039ccd311650196051807300ca2ac4555817118364df2032c4c700e6028c032824b0c9639a432587450e1609b40888ba326110446325811118be4c22088d2550c262bac150811084db1d14385826d0c6a09f64878d7284db4954136864b279a192c13e8dcb1d6e2a2a13ec13114f509b62fa86130c722bac15087f4849701cc05180650e8a131c385826d04964db43858375154229e49328a9f141249542fa88b9143e372c0b882df0ac6129c5058905121a182462d850520520aa43ab424b8e16131c0328745014601cc1368ce9049609f452c424b80e633a438584c700ca1d140519255049626343da82a517464d8a152c5f50f6a0a946e5498d80e633a438584c700ca1d14051826d14b609f63058415027e1ff47ea886e849701cc674870b098e01943a280a304da29f413e824b1b9509f6032874500e629f467480a317464d6c0b8424b94fa1ed452889c9131a49543048505049609f43ae4eb798961df45f74ce981461c2c26380650e8a01cc1368415121f1ff45f742a5854a2804485c47d200509b692a85f50c2618e4575863505421fd49b6811190a209242fa890b27c209b47518dcb10f62fdc53e8a8b14b604447c7490b849227644ce8a7b151211f465785a7207e20749e181e31836318c95a426d92164f84125890f08fa32bc80185a704da4f844858a5b0ca619547af47f5a4aa0dd43fa8a09153e499453c8aa110f235f436f8dcb0ca60b7c2538a0b134f24144868925a052316a3fac9a70fea372c53e89251515269e53d8a89124b11f465785af0406035484a47f592164f8412587f5121f2a2c500826c8feb11f465785af08b7080c16ec0d5213d09b63da82a4849727f453e8a7502e2287c45c86530caa31fc16f88e511b6314449c84ad08b611dc0bc40738146092c03982dd04d90fee3c980351d6e4f6216ec3fb0f2600d416e8eb70f260b748c8426d80ca01cc12580a304da0fee52e8ec5134d09b61fd901280e7092c0518065098e09b403989250f2600d416e940700f601f428c93d5221a27ec3fa89610d4248f216ecaeb0c0618144c040738e8a1c2c487807319d20b72039c70b0e8a243c3c9803500e62e8c43788690b7e201c0c693d500fe0f2c72340738e8a3c3c385890f0f2600d475b879300e6294c76291e514c901ce3c9865d0cc201ca787c70b121e33a63c9803510ee21ec3d983df19d2492475bc5190aa2201c4344ce9904a1dd41c8886e921f1e4c57586350c0618144c0887710f61ecc60d89d3257219fc48593e1121d26061e5828d25fe20941d2426d8496028c03284c704da4f7c492ca571d8a2492136c26d23e60b7652c8ec51e5d09b6385874505ba260443b87b304da1d7c3c9860b0c12146428f932900e634b452940738b2221ec43b87c10f662fdc34093e1121634b4528910b189632bc18582b3255a01ca136c68104d926063c9861315d6260433a887710f615fc3d98fd710712606340890b27c209b4487cea315d60a84309874b10a221dc43d8bf70f82306c9ad80731d8a3e3c532811191d2243c08840739d46294c5278ee7215201ca125c24b1556028c325879300ca1d144c0875f0c16182428c851f12923bcc3f9932919fe3dbc4cb8153019a50a403f49818c962bac1fd8a5d1596192c57586550ca618e450a89e10f261ecc43a87c11e32235447f83fb14ba17d48198ae50436306c8da8a6f04f60a1c18d838b070604fc1d68b9d0c2205247b78521016e025a1fdc3110f2642cc1e589808497131c051864b05ba01941258a87153e192c9ef8a57266a1954329887507f5249660d8a6887f727545048999183629a418d8c6322e640747cf42dd8f2600d431a860b0c1221bc3af88690b7e14643f9870326520f2c950424b8e161d143c980350c961e4c12586351249092e3258793049629ec544847d05ba20642d3861312490b7632a847d0c9647cc52c8793195e0b749e1887885bb2764506864b0e961ecc43a9185059e0b741fd875f0c16182428c851f265210021fdc2030c262bac2d385af1e32207406a838b070604fc1d48b9d0c221004290809706520d22125c24b0c96182428c879327b1092e1fd864b0d0209b49f0890b0c2618ec639824b10f21b7c89a81a905be158c674847d195e400c2d381e320e933a65658a5284972bac30987930e961ecc43a85670f823c6432a8f9315d60a84309868127c2242c42888d511ca23b44ac811100462bac15086390c260924819821b0652306c1a18a6506ca092c1578a2882231a0423e8c4b0b4e16bc3c7859700ce161489d84d7022203721fdc64b0d0209b43c98a7507f62496304851927b10fee5288aeb15961a049f0890b0f8221d415089fd04922b947948fa884db1e4c859901307960c4414694271f121bcc011417582ea3302098cdcb14f9028e051826d00ca1d142638e690e16131c098925507f628344ec899d14f62aa467388b7197a249464b43fb8e16131c098925510ee21ec5fb87b50f82) (ReplayFast.packedGroup 6 0x192c53985570dea29845d08c5d0c261df4729845f8b7e3d9c33080f308bd1bd603284c7154e09b41bd8aaf0d02338437a47f790263e143bb46f58e161d145398aa70c962a0c55d8681116e155c8fe8a37198e073c309867b0b7216fc7b385c501aa0464266926b139e38fc4b94557957626b450e8a910c4e42a423e8cc710be234c92c85af11d60e262cb80dc86f7019455d84c7154e2abc340874907120dec2ab8b010fed155e5308a910c4e1bd442c4389898e1d240328abb06f6155c1c448718cba19846694557954e2abc3408325077a155c3fbcce11f8d0e2613684c700ca2a9c55786810e162a443138ce119222ad419283bd1bee0e240aa815d1bea117e6398cff12e50e2619283bd1bee2ecc201865d23bd0dee2638749098a01945268abb04da192c5538aaf0d0226b450e870b14e6338450d837b06424bbc51b4321998e073c315862d064219ea1bdc64b0d0226b450e8a91278e189c854867506432b844a185870ab64ffa136c321183609b2148c8ad10e211340eb8be084db131c0328aa7155e1a04385837b0e8a338422f838915760c841af89f30b7e03cc1369131156a1fdc1e791ac84db208c148860b129209b24f9c35f0d02184c31b916b19220f3c7df8ab518e646fa1bdc06508be167c1c48a6115760c842638aa7155e1a043858749149a13145808ce1143616fc079837b281646cc3fb437b95763fa44d68a1d1ca62ad4935885710aa18ac469892f13e612043ad845506f6207a3fbcdf50fed316e2f690fe9603131c032874915762a9c55786810e16184c31b916b06260f3c6708c9110aa2ad43be8c73160249e44b94b0181d6177c2de445f80ca0e245308abb0642131c5538aaf0d022ae4548862710b20ea437a874506be117a37aca910e163fa45538aaf0d024f1c4d68a1d07623144499885513d21d2452684c51912498c23b86f50ed708a47ed8bdd0aca12b237acee924262b7233cc79528350e261ba806515760c8420e84c7154e2abc34089ad143a1c2c19283bd0712155c6748e53156a215c35982b124d6324429b862d1c39155e55786810e16184c31b916b19c2324455a89cf1bea0a3473983a487130c841de837500ca2aec20e84c7154e2abc34089ad143a1c2c548838919d2394c55a93c70d66324464b82b10c6238721c4c06515222aec6ec838888bf2a0c67b8cae8713019430984c7154e1c2c6488ab5155e1a049e38321083a117c3a28a83167a1e2c1c480ae88bf0c8426380650e162abc5538a4d1436184c6488ab50d024f1c20e838910b10f9611181f503e24eca1c4c375135a287470e81671bea42cc0b3807f0a82506c580432180ca0e2433c876b18b60ea453990330f5200d419085bf01e228dc0e7902d084d0c8633c8389206601942638aa7155e1a043b58c5b0f5200d443488070aa214141ed83d9229246fc29483fb156a29841d48a7315722a4415b87491506252423e8caf04064aa430585f3027e1bd406a85ab103a4e1a15bc70b15222a9c34089e9135a28743a28a4d056e48a42ab86291dde314446988eb0642498c1038ee90b56207c191899301ba117c0e784ab084e0f94561432188ee168440f832306422b7262dc63920651dae1c483c90cf30e2433c876506df0dbc436476580ca131c31a876b15d5155e38589e9135a28742628745149a48a42ab8ad3039a0eb433e8765084d2b4e6288ae111b6250c0e393f08ed72ae454882a10c2629845398aa7155e1a044f489ad1aba1d24541824908fa32bc2d3902d207e078c746476587ca2b4a33cc38900ca1d940d4827c86df1ff443741a980ca2ad453986130c6a18e4575863b00ca2a442638aa710a20c940d48bb3074a0f7c15d909501aa16a42d7881d08fa2a0c3a292808353019455784c7154e0dd454882a10e1631fc3b583250d0204fc0ae81a906de1d220d4c70b05420dd44f489ad143a13143a28a4d2452155c0d481cd02fa109c06a83df250906a66288ae11e2e236c4a181a90cf1155e3db86df0ac6155a5d6c289042a46d23b5c68113d226b450e870b12fe42a40bb81cd0b5216bc33e847d0ab2161c54189410e8a24cc77493cf14991d963c98ce915d6316c3f9886a871301942638aa715722abc55d87650752325c55a8bad25260e2442c88570c261df43af8609006a46fc93985bf1ece1ecc3b7876b068225cc97b8200975b2aec1d48c97156a2eb47a78797216639a46868aba9ce7181c0ae932b12e52eb655d83a915222eb4739877d191539ce55d83a9192e2ad43af8e6995fa25cc67f815b0c152eb66878aba96032eb44b9476580ca2aec53984c7154e2abc34087651602298462e877d1ca60e243fbc6090a32182c3af803524e61fdc3b785bf1ece1c0c94f89728713131c0328aa7157629cc5308c5d0f161e241d78aaf0d022ae44d68a1d0bea2a448128c5111a62f0c4838e690e922a0c1248caf04160796004832103ca0e0c1c483e5029139a65398d5d8e8a272c5264b01898e01945538aaf0d021d9467484c700ca2c0455d8e5310ae05ec53983b5156a0dd45538aaf0d0226b450e870b0c12141458f875b0d6618ac3dc81e51ce533a657e875f12e60a541958dc9074a06d40aa8df519fd1d9655d8a73154e1c2c3098b0117421d945304b019576394c42a476596021df46fa818f0eca1aca580d0b3160233fc66989730a3e))) (q (q (ReplayFast.packedGroup 6 0x224607880eb00ae2edc13783331c710c8641088230ee60d2429080eb176d047e13380650f961d24a058321023e229c13543219d5a01fa08fc06504d2099c3a4803528161f2c38582a11e3232b44f983210c26047c44a88931efe22443328c8886434bbca0584c504d21f2c2df8ad11ece49cc98b864b0cca14847518f0912d226ac494896712c21a0419049f390423ed44f9411f8c2601943e58f19006a09a46398033005e199408f8c898c061a849978017176d31ce309874925de01944448435176e0dcc4f54bb78eca26aa4f9c82110461dd415d8cfc84cf01943e58267139f1ff4135488b90460d12271c4091ff90fee54093a7283909ae32f8d3084cf01943e5826704d6229c4058cff09c61d1418a881307f601ec568859087f71f2c453880b07f622041e789f303b224da440d36b18e601fa405c40b0cca2262271c06504d209ac01a82670e924fec8d984e307f601e48eb87cb0446202c3ba90d5052e322404c8823268d202e4538821104a0d0c44a8f7f086615fc4e744e384d600d4133874927f646cc03283fb114e09a43e58e5100fe15fc405858d09c63c64445888113be273a440c07f23661f2c41088230eea4be415d888101ea4aea4e7c8a72372225444983df0812192c96e80171e6e19d2445c361089a11140e081d50812351400d80171e6e19f21fdc40718864efc4108519111509ae1fd807900ca1f2c4e7877504d6475c03d8267176e33fc33293290c152ede9a18bb6939f09ac1fd807923ae099c03282690d46271c0a98bb687f709ac133803500ca0fec9b5807f104214649ea880721e90fee03283fb04d6099c4e78cd315a21d1466885f3246d273e3e58f1904d2273a669c0650f963c64134826b04ce209435089c706e6279c0658bb6991336ec03243fb84d6099c032826907f627cc9b5807f07ba209428c9317251927ce13487cb1e32086c1888c890b921dd43b992f9057a148444089f3135532261b286a1241a038c4d5809913e73cdc9e543fb80ca1f2c01a82670e924fec03f8f1904d609a41fd89cf8b921dd43b992f9057a0aec2908881138f26ac79b876491034fcc00b86650c151d964a88ba113690fee032874910421a844e7426b84ce01943e5832504d601ec03c8155278a401c83f840f25aa0a54963852125ad09ae192826700ca0f944dd83c50eca09ac07a930687cb00d43e5936b00fe208428c93d525aa201c44a426b84ce00d43a493fb00fe01943a487cb1e320a3491d8adb1042273a133c06504d21f2c1338dd9114e09ac1f28191031624dc67087750ee6180c44c90d5081633fa1f2cdd926d631cc324426b880e22643028acc84d3227c1fd42679bb201943e583e50e92099c2f9826b23ae22040c889c70eea27cc19382689843507454049f383220a5c04c832904d1271e0c8882504d122066ec87cb26d61924410851921d636ea135c32504d60644134426b9bb2184c3e5936b0c92208435185190eee0a4c135840f22fe27cc3088f7f0c9642ac66381a484d74dac350888084cf37641b2826723ae271c0c7819103160d2c108826b02662c3e0818042938f37648eb83650f964dac32483dd104a1a8c28c8343251a1ddc64488d084cf0c94133818f03224a32133c32506ca37643e5936b0c92208435185190a8e1ddc1338343071a36ea133c267161e204a1f2cdd900ca1f2c3a289c707ca334c0c7819119c21dd461083730695334e6ec806526d619246698c739042146487a43e58e8a376403283e518e6334c03d83732549334e6ec80650f964dac32488210d4614643bb8b0f93e636ea4e3c74500ca2c3c6ec91d70f96334c0c7819119c21dd461089c70691338641286a304464baa669cdd923ae1f2c9b5864907ba2094351851904461ddc1a482971913038c04c4b0f80ca1d146ec83e5161e31ce19292eb1bb21f2c9b586491042163c6c89338961f1d146ec83e5064a184c03287cb25d64dac32488210d4614643bb829313e600cc017939b0cca2c061d488591a8927ce444917f0c21273e32f85e7252a040c2724981a62e16fa3b2c28d0de51bd617681f7048d155e0ae809a898f20742d4445f8efa36021fdd0cb1de50dee10d807e86df274c7a742b7a2a245aa152c5e723fa0a9424492e2854b47f462d921724d108e611c91ee84fb0a541004189830e06241a2426d904636f497141a9944628945d08a3480cb0dec60d837b04fa18d41b782a50ffa00d42df8809056e1d14136806503520d047b393d901e20cf498b865d0cc2015c137851523be08e402242a58c6a0a9213ec4c700ca2a9c5578681056e1d145418ab9152209b41bd8c4b0c963b9c65782b3135a287453990a911a6241c6288bc3049217d40d4820b14c209f40f283a906dd0ade1bd8c1b00ca131c1bd8749154e2abc3408ce1282a131c0328aa7155e1a04539870b06f61d246708a910352298413e83fb06de2ad41d4903318fe0adc3d4858f0a0a154213ec76506f506a61bd826d079209f457586030c0a06a43d5898086f709b42638065154e2abc3408ab90e162aec1bd8745150633842ab86f515220c54553868106be27cc8fe85bf0cba198402b80f31cda117c72986b310ae080c1d4826f0166300a22fc5bf01e637d422f46f58c4e11f465788590b5e080c587455780ca0dec3a28a83098e2a9c3858abb155e1a0445b8ce104da) (ReplayFast.packedGroup 6 0x36f641f934b013136ee1af902095cf147c4e942bd95ce0af41ee4d9b835e06e409d4d8188a21b7a6aec35f04220d2a686c35f111d2bd628c8af499ef10242058d44938f0c3c2214979906240123f5c89d0d8f028404f8410882f272c55542a9913e0aa2045c7d908122262017c08b00ca00bc20b865f0d8d105e3d184168d8f022c01780650e6e271c3638cf712f24e7c3d28beb0fd6055444c8893251e208c8788ad692f333dc03288210d2e1a646c88c9312f133de03287fd273e1a5c34c93a3192610344bcc01727391b1e032808b0e6e00bc4e389791efe2084411939f0d8e2fac0aa93aa92f325e43fe939f0d2e1a64674cc670135271e3e5879121d217244e34c93881e4fa404b49c790622bfc4954417913e105a4bcc065184225e49cf86992746271c965840d081e4e72610c7a717d605549d449c780ca25e434b86992596026a4bcc6950f961e443ba828d1e9d172634a85c8805f019432f802e819b2a249739420805f022c39b93b900ca03343d1889f04ce4b9464a8c8718422bac31c863b05860b1c2c886d31026208434b87d9005e27cc292904c819b0194066939282ff06ac0bf92da819b0194066880891071504308480b9b36294a14fc7cb0f220b32066c08b0e720194453927f00ca022c39c88a7053e1cdc44183df192603340508979258a0c6c1aa8627101525e642c83a90c12271c4bc882701ee0c641ab4c93853e019404588a70e6e220c3098859019a02841d483df138e209c18c8329111a0d5c30880f712f1271e41286970d321afc66889c719260d22066c065114e01940668410853f0194453808b0e720a7c93f4ce194e2297c48ac9cb14950a7e04593b90a5a45ac30987fd053e088466292fa853f022c9dc852d0ffa1fcc166829e8a5b182c2df81b525410a7e3fe861322d6216411083a90da646d434c829e859b1a54941877511a21b4a045c065059a2454045437795d61eac300408b80ca197c032939300ca022c404436f8a3e0dba045c06501160b34206840f1ede2adc55187fd0a5a2a341bb8c73991a2ac2296c7fd00ca220c04582cd081a103c7b78ab715460ddc2968ab0975b0f145d6452d80ca4014a098afd0a5a18221bbc51f21660dda166c065059a227c4044267913e1f2c3c9826711250b360328c730599334e6fa85c8859b022c166938a994b20c46dd42cd859a022c55b8aa314ba29bc1d78c96859b0194166880899130ebc62e83830efa3e52166c06501162ac43fe8035100e1f2c52e8ab714de2e8430993d50599022e032808b18e7229c404408b80ca022c40449cf8032006c4b04915a3122bac3d583cb190d202632f8c73139d022e032865f011504a63c189c2823f181448a408b80ca227c3f9808b023e04a44048aff106236ec272840d1b4612d48a5801d18cf2bf44f5cdd9254520263a287f30ffa00d4977837313d62bfc418810909c90d3e372834f103d04a6633874900ca022c3f9880915fa2bfc4188dbb0c1618242068399129225e449588270baa0424567812b025207d40fd826e98ef2c94559452d929220c44bc852d0ba9319e3a4824900ca227c3f9808b023e4954385861318ce376463b88311b760f7c64489991412275454f8a79154a2a1c5348859204a043c42a82b50f0a314446988eb194a20747748cad84660d52652c81f0b52169c18e8f58991332444d489e5151e2a04a088b3308fa1e0c2d3881d1bfa40fa63bc32515422acc50889dd134229b45458a7d10be4f1c812847d10b2314446985a70b5e0ea477488eb15fe20c42cb81e101ba44a495185d312de042c44291c498cf1ff401a87f3011618cc8b5874900ca2bfc41891fd043642542d9913e8117019432f8c6700ca022c639c83104d613947bf802f0fb210b2633c0650116273a610c09f01421f5c208889893e74b6c00d8ca4939f197c418826b1efe00bc3ec892b019b197c0dc81b512f21842045c0650cbe047c032889f139e2edc04592551062182c304802f12f206d406692a1212627cc5478aa50e161d2454089491666175410185f306ca0d2a5dbc837258a49bc592877f18ba323453249cf811601943fe80350642182c3048db512f1022e08f8065113e184c045883715664954418802f07be273c4f9c74524fd273e5478a5f154a2ab44f289a90e161d246109411049211f459987830b5e169c10180d5103a40fc0f1827f0dca0e0c25283a90bba1754633834a81170194418811f00ca227c309883714be29c45528aad22d60a843fe803510e617d401783df143226a48fe8a35198e073c1578427085219f41d68559118a2b844a789191286196c2c3808b033b06744c0c04b060125e641884e512f125a613d91989243006449048f9881a39f404c43e587ca182a448c01700362eda1f2d2a10b7d099e13383e49103057447c86f290174a2454443e595d63252134c1fd104d099e03c87cb1042453415e8c86823f01943e589cf00ca099c3e58035023e0c8413488a7101622448b583e5110122461af832104360f3c49b834b01e20762190c07926b109a63a2803500ca09a403e85190c660f944c042698f9601fc4dd8269059b197c9394269862226ec3e58f1904d2184c16683a9057a2b6c5738777176e2094301860701d6034c87380f707be216463b8a5e859b086c78c82cd050e091c190889106920ca472f8521176d)) (q (ReplayFast.packedGroup 6 0x221e28d888682cb00740b2404d815201326a7c71f1a9d474e41991d2a29f0f448a7522d8d424b7a900c365240146de2c991b6a363000c8d84d5f9062357a4c1c7db04d61a6c4c18a171062224c33480b505de1dec9418543016641643844b598e222d627c3cea31f0d431e75190c69d5f1eec757498b8d72262a438c65f10e13c2e0ae8f0a910f103c44351819042495a85cc0ab217105968c0816489eb02ac27a503f805640fa5f2c40317c948a619285d2809b009c026484f8d3e213a8e9cda323a546ee19291baa2cb01f48b2514f80f2453a910c70d18b12b5e1928ad6845b1c441164fb980fa3ee290bc07d2509484e416924ca40f008490351f38d1248a288ec0212239450e32f914291f31f8c47c51ef82aa4d0a21ac4350ebd46c616591b0a11320bc84451ed904248b280bc82f202d2d3e4198b4e9ccb1a8c73251e586ea4e12045c8a701153c5e34c8f16a08314ac82051c7864e471a823c0a1208d43de2db90f697b71a4c5ed51d787264d328e2c1ab26a543460d590d0a147118c85140038596000a672c36b19c946d605480ab08553d063cc8f40a35b071c33b519b8f7208d46be45c98f2217227abd255103d3ad641685d91d6a3d5a431c8631bf640ca853c46b0d493eee1b88fba985330a445483dd214e360c80e50a79152105280ec6390c762bac5f0886b05863f5e40b8e110b213c3e5e1814898533c3c1b18c289da71a246fec717129930a67878ed3108620b461483dd114637f47eb83dd185220b47878ed3108637f4451836706d240740664dfd9bfa464280ed0a7203a293c5308c6114b540768cc938907ee4ad2769cc2907ba20b442385e51e1e0d9c8a4901d1da62ab454093650e2e292a769c3dd18523c3c41688470bca452480e938306d20334769919994e628dc8168f82a03b20b46988e9d1efe1f6480e51918bb21a543c888270d9e033c0f992949e1f20b41ee8849115e3c3a870d0ef043e09e413a8309048d3c3e8c88c2907ba386c8a48f0f1faf297c5388abb256634ca787c3dd1852386c8c8914927060f746148e1b232245247eb862721c20f746148dc50bd2386c8a491991da7015c8c48ed31e1d46661ee8c291c3646448a4938d1faf294c5448fd714c946461ee882d11462122877c21921dd462610f836722ff43bc8a9c27904ea0c2c12351498d2a1e4436686cf257a088410c9110a28f08645945141a66e23443bc45f186d217c288bc6970d99439e0c981af03b94356532933d1f0530a6614882907ba228c81acb1b1d3a3dfc3ec8c8f203b20a42f2892b036a06e480e8610819b03345564c29a06a30a441683692052182c2f288850bb1429e86a8a52a06b30a41ee882d109a17948144cef905a2d5265cc0cb030203d2614d0a7115e30a430990e0985320b41ee8cef109a17546ec90a7115e454c86f8fa904da12c461490350a8e19240c792eb19723b3a865c71115c5408666a8a4c99df376485388af22a6210c2f28cef14a6297c52b8a5122c22cf452d877d23ae20b471f895106520d1441380c9203a4082677d0a7115e432c87390a7115e184c6779297154933be85388af0bca17a43098cef1352279450c8a71150228d487ac1cf07ee326c2148f270cfa05a456583ab075a0b5c2c288c699df429c45785e52196184c5d08ceea1d30c6440e8b03068933be4c489f9138a298c3878cef1a59432e85388af0c262e6c54750a78c260f7486590a721c3508455650a78c26429c6c1882d1bb243845298a5f14ae29448b08b3d14b61df48eb836714ae376451c91251c7e1ecc1118951101a0ca42a3937ea1c30d9c86a90e121cf4e3455d50e1a1c23e9c52550e197423e9c51d50d5a67a202a865c3632195424e2a79092a1970f74853c82d1091424e2a38816a0eb1c5c521504f803e3c5430843dd805e0f74826c8a915ca2bac8ce5031a33621b2814c82d0c1618244a4924ca0470bcc12350218d463d347ab8cd10af24cc280ec9491ead38f634c8e3ca02b025c04d809913e534461b18d109ffb4cd4553406f864e01ba7cfc0c913cd3d7e23e8a82939f0b0416183489223005c4e743dd805e1d047af83dc8d7b07bc02243dd805e1cd435e87430e8220b47fe8fa9108a20b471f8f9f1292184430481851bb237d41ee8223122244427d4cfa90bb13ff601787350d7a1d0c3a0882d06c638fc7cf89490c2218240c28dd91bea088c8eb9111008e032c9064f9f905a38fc6b88f57249a277c7a6860b019214646ec8649032238ca35ec6bd005e1d047afcbc91f3e46a235ec02f0e6a1af454f8aa91512323455646bd9ebe00bc3a186bd1ff7297c5258fa715751af601787351ebe1af49b68aa68d7b1c2c01787431ebe1d0435e8a3d14fa32dc54146bd8e1600bc39a87431ebe3fec23e8ffd0d7a4d727fec02f0e6a3d7c3858e4e9ff72a2c5438f89276d3f5e5488f891a653f5600f81089f6b0fdc5294fa98baa3e7e4a48f4c9f2b29f43da8a829f1f49945534f8995161ed45484f5f805e228c4044f5996163dba7a6c60922821842797c36106893ca6204840b1edd3c5e3d782170da53c562ba8524975f2ebc4374f0f955229b44e58a469e13073c5184ee7813e007c28d815f0c212cde212842705a2065c59b4eb78a6e4f9a756c3e1034939ce2bc91469cd312c48a54e519bb2182a6fec75f1bb214843af93b123ad) (q (ReplayFast.packedGroup 6 0x3d46ab844b03f630a432580f5105a306c1b6896b16aa1c2c42292a720524ccc9b6813122c24d72225c0f51aae03d40fd8c290cc2197441687e9115e0db477583631c7e2d5465f85c313ae112c4128329013214844ef93370a9a3922225ce3913ce1f3c186809901ce37d473687f705de112a4ebd10b23be3dc47d38400908b3fec55647e983f6275a1cac2f50ef507ee0fd8d5701e9092e7c48a8883f703d45e692c70fd22dfc32588af1dd61984416896b00e6042432e81fb0486259c6368403061a420c17c925f072a4184125854f18d10e56201882d072a0e441ce84450c1e21144a485da872b20b40398827072a1c1c4228be483f70cac00c882708060c3414781fb05f2420e3d98877254d25ae68080f492cf25cc4b5895512de4b6c4b3502995124cac5454eb59342277450888c6998726644ea8a09118d2dfe07a92c7205237643f4882d16fe01cc661832b104e07d470c4cf58dca287c67a4cc3915e3bac4168af322fa209c661840508064e62661c82d15e622bc661906102123ad42ee86110976475c9ca4b7f915e3bac814882d0e6a21248cc8431080a100c849892b0c922dfca0b4af3808e010c2ee47e981ea355c9638bcd01ea2bcc84187e9216620b47d8802312aa25ac4b0896708fa38641018f72a167198432e940d0806005a841c82d22923ec484185190f2a484c8598046a107420c81452c7983603d25e6cb7501e90db61b68bcca523091c13b5199905a02946ec93e91986042475a85dd0c22011c0aa917d08c219242a786cc9987027c04e815b012e041c14c854119854526a06815d080a100c5ce892aa10719240aa86111d6a1484021501d845e28ea803d19914c1363e3138cc70351275e41687350d2a1e448a488270d9e179419889d681eb413407a8c290c96391c9c841ff8e863eea07ac1ff0e82179407a882d06ee213419290df06d2209c6c7934d096a12c4440933900e64b743528661003207d480383a926b5401e192922302aa243a440c325104e3ec4023815d110219842e8801701a60cf44874d8f86d20c942f2882d0d2a38f434b93391cb21974330815d002e243c878833b258d029634c80a4921f243c1d247e98d42148463687cf210507fe4168377064a209c948901d03fe2a445398abb146e4a9c31381cf17b21fa24f5c3a9243d07fe1bb901d252203d44168325104e27ac9a1882d00e60c944138377205230bc6ec917d0d4a07d40ff8d8f200e210c422854f0a8e49e640b880d05d60c5a8bec46b08d2484a4f5d3430fd31a6434b89eb008e1fa26fecaad14962a049598dfca03b20b41928af31f6238e493c864b0cba198480e8aaf15222a0c4b98aa722fa477a80ed01d170a29ac5318a69136a06948becb3d22fa0a4c3be86f325aa1dda971ccc7144d4a4607a882d064a209c33f83770bd20da4426870b0e6a4d9496e92a71cd64a449a38e6b25c6323455452e39cd64dac59e93c70efe1e2c4d089dd14224b8c9a5536b94f63e548928a3ca6cb0c947d88e3913ce038c72c536395122a2c51f8a7525b71ed476952998c762f8280ecb8514c921c641685c78e86171a07ac82d0e8603d42e3c5e516e503d69a98743105a407407a8aaf15224a9c5538a83167a1df41928b7306ce38fc7dd92791c72171c02b897310e2454c0ae834101a503d63a1901d26a620b41928b7306ce3eec96d80731b1e086c10892cb00f603d41a283a925324d6e42c885718ee1dfc9375213a426184296dc057064a38fc71c915324f2192c32e86610b8e2e1419289b5034a0574069829325b549e61928e391c7e209c44092790132025c4954fb186563ec280ec8a920394d4e3a1882d1f762dcc8c485e500ad4d0e3259270a67317542ec9343096a4d4a617c5d50bb2252499c4af3905a1a549518791257a13dc57986110c1e31b4617535997d61b329aac35719aa33e24f5c9eb20514d4e4428e618c2239843055351a1da17729a6c4ff08ca350a9a5caa9224a291a9a3ca6b147632dc53653438baa17642339339910a184299ac5d5129218223a3c5e50e8e211a998c865231e1464886532ba51222e2980c1550c91497610f925ca5ef4fbc5c252e587da21e4971cb850f824fba96ecabb25664b72853c82911462c321cac3950c1e429c41352df863e22ea96dc341074919e619286a3052a4b6c91d87cd0032056c1d2867921e122060ae888125aa184296ecaad154a449452552db8f9e0a4c91d52d7a7ae088c16386f2a5ab1464878406d8efa01b26d6c7a51b5909f634a8325043209f2968c07904422caa965d0f100fe055491452c78f4a12546bf52bf864a43c48798345044203b403f52ad8d2a1e649b892a98da600d436752a5a0560a6280ed01d1ae54a8e39a8fb6a53f1994947c40f112d4a1e0e586769927103c64948f991f20cb40ae907e9927056c2da809d0cca324c942c521020d23e63f1829311f21a84940c5210ef50dde45483771ae549e628f87cd1c722c9c04d527390f621dc1ef87b31cf9374e3a08dd2a49b147ca0b8cd29e53148414a80969adb229c9398f7f1ada3ca49265273914e225c7bf8f28a2ff087c8bf5031a06232527dbc6951f6d498e0e781cd01b9498640f8cc521d1497e40a8c239846203a6a3c4091a8d4966414840924af228c926c7d9112948de00b801b003225aa917c6950f224a0a4c5c7111315) (ReplayFast.packedGroup 6 0x4e1c4f953998cbe4e5297cd2f90c214e560ce88310bbe4ce29c9c4d910214e46395802ea71b1f4439586449feb02cc58e8ff50e11458e0019162a7172a945ef8aaca707080c84a45578aae324c00b5351825a13ea97cc57108ce398256cc36b15b1057e03d8515012e057a86ec21921b944367e3819ca0e7103c0ad902aa09f1a4c59a4bed8d062fb4886827b0a0a1d6a7bfc325023d3b9e29b85310ce936f65598683154914b6259846c89db1a7434f809887cb324c7b7426ba2923d3a0cec65f033a09ac40487cb005e3dfc27683e50d2a1e442e48fb725a237e4367877525fa4ea46de88d089db027c80a863722d618cc6fa8f190b22204415c82c305822b6c45a809687cb3dfc0ce87cb0cbe0f9431b916b1bea14b478c80a10a3e3b9c04d87771cbe03ac46884eca02b1d7c304860b0a32053c6fa93288a5b3dfc1358809005e067432f82670f960f94309863722d618cc6fa8f190a5a164444888a7101914b60ce87cb0cbe14b444e882125f10f963af930f07c914b621a82e9261e14b431b86331bea4e0a7bfc26b101200bc0ce865f0f963d3c2ab807d0f2e452482785911022209416182c1062233f2786c2211e19155e3f0851f164e155a4efc8a107ad1bce3bb82b910210676404819d106235b44188809033a0aa455b865f04d629bc3798fa914ba178c6388a328f7320246b68823114e022c20388990fae503a0cec65f04d620c44ef826b1062197c3798fa90bc641cc1ee916b054218d4309901510622ab44d48a1913ca2a045598a5f146a29c43448713039e331c33e85590b0a308436f87b30f7232941ef842708520eb45708919033a2b0a610c4a509964d42379d0730c6645ac32f826b1012413c1928ca920e618cc878883122d6197c1358809005e1bcc88391fd185e16cc84a834504360dca4efc08b114e225c7bf840b12551bce61080a50de62bcc34b849113bd416e20f905aa6870c4410d8278a02b18cc8b586370c2620dc42c92d104421a6434b83a9116a4052827c407005e229c1898899112e1f5c4118591077e205a379c15d1106413c308856910220ae416186f2a66b25943e250738cbe09ac304860b129241ca10bc699042e1b3a8c8c70d0e2629e2839c831266a17742f188848d8b03c41a5436f86ca4572135c82f0cbe09ac908836f086a41cc3628721053e16c48c8507384d61a6c32f921106de10d43ed882f261e41cc31b916b1bea3c646158af2a0e714b490846c5a4221a6c4178ad10c1614b40da86c516390dbe3ed869b0cbe319c1b78aff23a509ae32f882f04d61a4c3e88721194a38149a38b1c84d7197c3e88ca504d602749a3872d20e509ae32f938b0fa232949c6863322d609ac453882f2686474c2c8939127260ba481a881105920b2c45a53438cbe20bc9a153938c664e4434e86eb0a4a450a9c8cca5016618dc32f882f0e1212fc7308d5919514e369c587d1194a197c3048fd90a594e2e3e8865f105e319c57f91d3098217742ea85e3110a44dc30593a90c664d729c3c1591cc14d1e417809f268d4e1634e869f012d1b163628034a0e720bc04f81b51cc21844010869d08ce41ca953c8a7254d2b1e34e8ac700354e0e2c88810a6ff2ac4551877f156d4dc638c871b14792026414865f179220248d4536f9e9a1494730807b1b694dae11e8644a6cb0734213535d864a42541e282bb07494d2e0e78a2ca68f22740da8e610c22119c71b53438fca1faa995c82911463aa296dc7d11635198e0e78a2286e317bc1b845578cc61f8428f836f0c221a842ab52c7802e006c020516783b6061c8b34ead8d2a3d8a55ecead22150ade2f790ff01e20da415b85ef06d22af401a884c977b17ac5de46c19fb21ddc7ec86c10ef54a9e2049196a1930ca459047df8fbe4322564c82b15914a967ca84671ff53a263f48e89006947368e689e6a0eb148472550178fbe1dea773c6110c12061477346658fd20ddc80b8665081e484483a90b382b6103c04e832522f9405e1bb87e910561ca445193771efe1f448b84c67881a405a1bbc7e918ce42cc34e869f0d360ddc0ad81bd25090dde3f4872910562d541bb87e90e5242cc34d869f104a319c41592c702ba4a9c05087d5121e4b6c32280b325494b6e2e885c301a60cf442652d58d2620ac25c85e5269a176c426812700a94b1e349869f0d3a10ec0118961191a26aa953c41922f94a961768beca50b027404b832d22f9484e6198018a3af4f5c1d251998aee15ec37f4e898a9a3a228bed2a5074d458617582e70e010bc617682f10e01452614687970ee9319e3f4882b06ee42cc34f869b18ce40d2441c15d11062bf268dc2890749220e4418d1a963b3fec0598b1d0e01447602280470e0942ce84187e8958f12f45635083864a2c8283ac32b24b5418600d801915e540d634e869f15e538a6050809f1c521822814c4b322393fee3828c7b0dfd3e562ba85710dfd33ae308815d073233ac4134f899f2a29ea736c6890eb1392634b8699013133ae34b869901352fb61968bec981f303c53c9075153d31b63c8869509ed31a60c3844c9853015c13c4be593be1b345e6c54300fd2dfe018842693bf1b4416486cc92d723740ad93e90b6a025a46ec09d013e4a12422c22106910dc61b888dc9013228c67547e9905a04c432f88a3101240d2225c407112d07ee65c83488263))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e42b884bb0ad632943048611080e00bc6ec815502ba0e641c787e70c92153c4088317104e07d492848838086056432f8d71019a027c12684c10fca2b1c42787e78cbe010c67444359ce61b1c65241598cbe20c458580cd9062197c1268e49019a05646d58c93008606d430586110a3219240c784348ddb08948508428886b06d40dc922d086a27fa1eec23b211101de082807685530d9413841598cbe099c066c65f049a20c47248e69194a225c5a087f90fda229c44183dd1c1e010c2fa82a9019a450c5be85d50dda03dc08281b326de17cc305846b09fa184c02480550352045c81381cf0fcd0336021865f049a20c47248e691c1e225c6528b41114e220c3f683dd0f6612940668ee3096239840ac8e3d008d3b8e25280cd19a22fec36640cd819a495436f870d154a49bc94b4b418cbe09344188e49168239a60dc81b525f22db2724c01720c1220e418824d0cbe220c8308e4582b642cc0108e609c1f197c83d4ae78a3e1a6c5918ae71c7625dc3804dab8f962272692c8a724cd333618d8e9295eb07dc120492192d6351441188211b560a348d7892115ea1922639c82f0fa23b8a5a0c82f0fa2227247cc69f13cd223610f86d48553294c99e82a8901315fc40847e794e229b46468a688cc70aec14c44efa53e3d62273c21f06ca0d0a270c36522fd116e23e8caf08b616aa22fc47d0b55105653f847d1545093632f8043049a1fa43f38b1a849b09344188d6d049a29bc0218415151a2adc313865f1062117c20680d888bf1f6444e4381803e39a2126c24d0fc63294917865f16821054021824d0fc6022c65283df09de34c41c080cd07ba0ba441880a10cc6117c63e877d256e20447c28d251819117e3f18ca51a620e041ee843505d20bcc1ef883101160284552927f06361a04386835701ee2db42ec84c309ce1384139845f2381198e32f87e301163294698838100860f744188a5f258a293c66682e9013a028467f92b7102231cc7c2857f181a19f4081866289df010c5478a5314ca0c6c72243818d3622343fe9282849b2d0432f824d07ba1f640218415194a0ba404585f501420f7c15482cf019a23e41798381101231f43be881106362bdc7228a3b043e409c36a82731c9213bc7074e45875e3c92404c3dd10620274050927f06360d5c07b8b6d0bb2202426184e7043e09ca47cc985138227d452f92c514b6293c81288550d12043c3be87850f0e204446288d718a215fc47b89130cfa19d40e381cf11b603fc3db855f277a0d6a1c0c0430cbe02841c092550bea0aa40668831013a2edc50c89a915662a9418d870d103e2e041ab80f716da176425288090986179c36f8a350f6e03ec8b94381976e297a154c99114022a3c5298a8b14ca0ebc18d912110ae1e143c38f7b07090936021865f168210543ec8ca505e60f7c04580a11062027447c936f1cc22db409f84a509722d74154824d176e0fec38c8aa4849b39145db83fb13ca2a945388dbd08fa0c6c1c08caf103e134c5c081e3049a40fa722ca5f14b6323452b4b5d8d262d7220ac65f0829383e418804319a23ea42f9810316d9322610d834898e7027483a8098882b313c20a4809803e20225a0c40d0fb2329258ec05322fd2b46595821d00fd0aa65478a5314ca0ebc18d82a90d36322220ac7d9005e227c56882e9101e4a6420a4ad18fb2227c44c438187561094151838093e70eac57048f9803e1a74384880988ce392a402c7230d263fea3dcc8bb12bd1bce8d984448aaf464453d84658e322a7a15ecc73156d0aa65458a87192e2a3a0cec73326d505fe232849e808705fc3e5819d10124e4447c863722d637d402188a71009010e47c916b02fe1f2c31b8df51e32508c3dc865f033a502c15480430aae025c994832901d6034c0dc889d10420af43ba88d11169155e021819d02fe1f2c404939111f245ac31b8df50de6184c3dc82a9034a35145d0910a808706740bf87cb10124e4447c916b0c6e37d43798f1928461ee4a0582a91926155c02192c7008e16dc2d984fe8de7163428f86f291f305fc32f87cb202a1ee45688e0f00321d7c96747b98cbe20240ce939102fe502c3e5809d11f218dc8b58df50f72508c1838cff104220442ef8d390bb2136497048f982fe23e404e865f0c164a840ce88bd8bbe16ea446c09d014220bc908869b16392016189880e8f7337d49a247b1900a0b943ba41db822e27b20bfc2a9033a20249c8865f03b6022c453910d092e122424987b923661ec430486110c6e45ac18988bd270e05fc446844883b7197c9ca865f1c8a18dc8b58633033a443424485b70086076c37687d90fae18447a6817f214a137c8a141db8cbe391431b916b0c66067488684890b6e010c404939103b61634363889d1046458c4e7881083b7197c722863722d618cc0ce910d091216dc0218809272239840ed809d22264d1c0ac81ab012e22745a08327042a460414d834883b712249b78e610b6e18cc8b5863703b635644f990a522c60c1c277881080870674404832521e242549ae9073068a086c10a815d03b60dcc0208043214944360ce92ef273139160ce865f0c124e6c88647b1914e1bb46b0858d117a203418987b08f73229c045819d0926125c23782a923261ee420391d911324cfc3eb86090c2245ac0ad831312223514722934122f14e6e4bc8d60a70f) (ReplayFast.packedGroup 6 0x2dcc2f085cd0cca4b1418d90a716aa33e47dd85e500ae184c5388abb170a21e432587b31e9608941aa4f4b8e5220ac13b90190c8a0c2c81a84c121b6474a792c8a31db53c6634e8f189d03184c7408f250e5220ac4df90971aee03ac92d8e589e4b178474049b5864a2c8492d869d13693c6623090669d03184c74081a911524672740c6130066228c81885cc9cd306a484c85e5165239a48268729197620ac5aa8e8114d229945338d8514c53a0678c8e81146d3c6678c8e7315213c6678c8a9d13a226545028a5521ea29da78cc5931a7a0fee44185a683531ca4594882b16aa06a42e683e307f629cc5d0885514c2392c771c69b21050fee2e68b290e5220ac5aa83fb14d2299453385931dc63bdc6468a6c9dc712e457c8a6287f71ca465d83fb1d0334f451543fb8e5232ec2e68b2900aa0fec739cd3d15090fee0e78d3d170a2a4c520867d0c96073c415857f19be29dc025871d08fa308426943e394e22aec69e8a9a83531ca44158b55165232ec4df866507c639140d48837143226a44f28a711576297c5c2864b21ea2b241fd4e458e5220ac77b869b1c7e432402343e38e5220ac5aa866519764b1467c8e73151e2aec51a8a4b14e20f8c4f289a9143239146d783ab17723e72739c62721aa28a2734c325115235cc1e4886b17c24bac0c291d69ca70e941cf81b5210133e681691e519f1392e7298aba9c1f2a4c54d877f152d381e540847d154931061f68a66965320ac620838f0e52381c349802104323c1c3f68edb1b062ca2620cc410d261ca470382190da220ac010884709b63b6c5944c419c0e086478387290d262cac19392eb0fda31040798d769c0f383c25f86930e5220ac1c78e071c9539868f28e8c984f45846134e4b8d2641941c74e45946a29c464d8a5e9c47028418b480590560e3c3e988049c1f1ca4349882b2192447242dc3af10b5381e58687ed204d2fee6748bfb013e44da6b8c85510b214bc0b69176994b176c2ea81bb1949339667291369adb184c86c4d1b8656346a675cfbf00fd33a62f0882d20122f22672c09f03762fec8d44ca5a26e04242dd801f0c7a1272616c22100fd2f1e25384a916092b664578bc6938f186c94345cd9bda2a6c30a8a8e872b1a4440f42398006468a092c97707290406412846c808b179c080836b00a604e456c80e303aa011409282390bae12c494a4125808a04048e1404580a601143a28e82808b040456c81d500a60dac09c80e304723d2c029836b02022b640ea82390272038c09285cd008908e6108823900310116029836b020204e407180f10e0e01145a7874521c2350a2e6c0210e0e49142ed8831105a19ac032915324360dea25bc54f0c850c263338d38824b0dac07681d71c0d04063a281050bce04042e68125096a368a092c5e70b9a04941848ce50422040c25885d115e5040608085e706d6014c07880ed0236271c06484b7171712c427f49c7804208448778b8b003212d46a144b78192121c8d9807f061e30b2080c5e706d6014c3998e81194a04046d184b70b9a140427f80f1019215bc245934d17ad0406399836b00a63a042f381010372075404b8e07096603b428084ff0a8a46cc4e3807e994b08f418482769927229c49b4c2da522028404e830904ee02cc22145cd86d6014c703850109fe075c2a2843da36647fc03f412586d6014c445812504ee10f42c4c5e71c0d04962e6836b10460d1c12e82111116343402981d5088204942f38138824b014c0928c2d047a1bf405885890a0130b612382f51bd517361b580530266173470343e385fa0f8c7ee4ad58406450433f86b492e702f40bb8ad486e303cc7e7882d01e62a0c1b88a371a0229cc6168c7519260d2492e8219149a012c2dd8185039e3894248897321da034a649c0f3032235da63ac59f182130b62cf91bf092230447124bbf8e7617ac8ab437186e201645b6c0f306d217bc8b4813c9683164c54e4ae98206473c8f58d86959f20ac63a49ff83fa209461687750a861dea4cbc03314a925be34a879b0da6088410c91110a8201fa0cdc6931c0506660cd819906ad221e140875a91072a447af8aa68fcf1054546465f8f2e388c407457984421b3a28dc82f15d113be3939026886b1c4c53143e58f0a1e1c46942bd8036005c00c896e84cf207c5df8354849b1a4c907415f90424aa2095c27f0705010e39b85908067197c019804325b61fa2090d2eb244501ce00b8e611c96005c0af8524806701cc0198a5d00862a340908ab70c4e20c46b693048243197c133865f024220c4585412180e6197c418824d1ede39a483c403380e6093421a8033024217241f24121806610d409084ee806710d40398831049a0af41f287e10a3e2e740198b2702aa05741cd812b132d0af60398043151a10d415e8aa289df01cc126865f1c8a3dba21ac0731062093432f889f09dd05660ad8e60819b1e9c40840738cbe03340398e731a62229c21a4073819a01cc2e4807302b20334090c1211062197c67580a50a361f9a1c7c6930e421bfa039c0cd106201cc3f0851f173a00cc593815502ba0e6c04d812b9bea2b6a090c7d7194901ce06687d70cbe20c41c785d516da033404f888300e60424090812b02b2329469885790656209c0fa83468af3010c04d8acf0a36221c308858b26010e3e441804302b20334418824d0cbe)) (q (ReplayFast.packedGroup 6 0x275c02380b100661fa41bb91df1056191477b8abd0f662dec03942c58032006c00b84c513ae011c02088050e6a10048c4833b25460af424d86891ee21c5c2628c3d0589126e00d8019002e228c4b3433b8032006c00b8023008e20143f48a0713ae1cd402091890676351430f8fca86771cd445487a30676126c2a2807d24f10cee36686d51042212419d886a93af275c4148b5513ae006c00c80170e6a25843a092370066281c41487ff177e35140118b878b26187c57c49d78162006c00c801700822e1c4578363029233bc39a882d11562efc4eb832523992e1e3a18b86977f178472c49db977e276a383c0190036005c0238da30b761c1c92292950b723964200864b0932208c41891df1a5a372c4a882bd1d5a464c43b887b0f660f7c8a4870307413ab68ef8e99970a069264ac7a31929350600d8019002e350271ec079051a453270ac8ad1c2937f64198401077a0e7c410801b002e1ecc3da82bd12aa48fc9e04955959a0ef40b090d100f606046018523212a4f5c3c8877292433d3c49048b58e32006400d801712aa144445a8e3d127a24a401b8daf1bfa18ac3168ac3011e2b844b1878b10ae0ac45988ae30f8522d691088b49c7b1efc45ac8b5080137f66d780190036005c4aa8511127a24a401b8c9110aa216479382bd056a1e2445a840124424b9456190c7034a2b84325864f1fd2252c4a8899b1e9d144638c80170032006c49e8929006e008c79b847d0a2231f442c85a70b5e0ad41d4881d0b2a165c06a81771dda31441018add03c60d2c1af8c63034922d600b8019003624f44948037008e368c05888b510662d8457992370c963b1c43d887719ce0b8c3d986451b0e1cb421d8f7115c6325c3dd820918f24bdc70e4cdf9d8e339c7f28e991f1a236a45acda30e322d8491b4333802e006400d893d125200dc0118f3710f636bc1fe8ce718fa21647939242835320b419983e30fd2438c19983e303521fa2199cdfd116a1ca47f58cdf066616ea6fec82d172130be39a92a31d5a33a255fc577096a30ba45ac5e1105a22d455f86950db6425c71e84911c492afe55685e115762acc3448735157e37f245acaad0bc220b496e8ce1064a3ec471c88b5135603ac72bc5bd0a9635da55fcf630d2e1a6424b8abf135522d62f0882d21e23ec445a89aa99bf20b42f0884d146a184c5388367066601544df85bd1652152c24e8b1519be192c2bf8e56866703ac199869d0d3e26aa199c82b0666209a5e4ca910c4e2aea5c0cb810636297a162d25f17920b12613c8330dfe47ec81a4c23984e45843ea8c22a01320cc2e881bb1ff53f3e06d85a899e30ea484d4b6d9d0239a2455c82d19e104e62f0836916da03c45f68139027a22ac82f4fbf86ce05227ddca031ea23ea608291dc9f3b208c07990cc9f0b0f4c3d1906c9eff152c1a492eb0b6e190a7bbc82326bd3c6e70d90df1e353d8624885bf00061b4a7acc71b15c5266e1af899a9e9b28140198a1c9e77164c84d88550b4e0ad40bb8539118a01ac476893112b23d3406e800b017a3cea7a6c5930b4e14e423e878d01ba02f405d881f0ea246da771c00b017646dc7ff8ebf8abe143a722cd770b7a12643234e3d985638f468e8e59092225bc7b04bed905a17bc5b682b723fa43fc2a5864689db391432592db09d92f262c8807d062d13b65f68e450c9613b4428814906ce1ca44158b55035229cc52681cf162a2f2454180f71eed39162768e810e5220ac5aa8bed1c8a331c5394e459d022ca401988a31c8a2a4c4c18c91152d39163948e810fa2228c6ea877d1d7e20325f6c14906d213b451b8729191e2ca45168e81105632445188b970b863bda567ce4b0066383a562c64b162922d6192801d01d622d42de85bb1d9e152c3fcc0790c8d13b60a4836710a221cc0d484ed0bd62e5486f83690e52337c58a84b916c243042c687f90c8a06ec96080b30cd63dfc7df44ed8e5220ac5aa8b291d0205241b3885110e606a47df84ed1dc626d44288ac51c1e2152562c64f19224b0a4daca691a7a2a4a45ad2d7116913b6841869b064a496c42884ed07be0fb497a8dd114d226d49f48f7f17d913b634e887b10f2192c3d9930f09da03ac96b8ac51ecd0526740872910562d549958acf1eb23e140a48f9d1c8a193c5338fbb14a939165398ba114c10526394882b16aa2ca4740932b159e3e1472281491c9629cc55d885b14c10526722872910562d547408acf1e9a2ca47c28feb1eb232ec2f28fa91f9e381c559814914be34cc538414993ca286432986550f7a2b0c0a485ae93e70eb44f9414991f628d452f930d13ca26a42fa80d701b605242d3881d1e8a09fc1c54fcf9f0a3efe722872910562d547408b29106d3916394882b1c893eee7408ba09f53507c5474f859eb23d34567932b1d022ca43328ee31f0a21547cecabb0c9e2a6a7c2ce4b1ef7193c7074f599e9a1ca44158e8116aa3d645328cbb198e28a27acc72910562d54740932b1eb229cc65d8f5f998e28da784cf0914d93d66394882b16aa2ca47408feb1e9a32ec2f28f591ebe11f45348cc714593d7e9718a629eb3169c2c9887b1c8e19946204f4d8bc23faa7a5c5f90bf63e1c6b844ed8d3e4e14276809b22e13a06594872910562d54740836716e62b3c2f085cd0cca3d2c5db8e459dee12fc7224f4b9d020d9c567882b0e52) (ReplayFast.packedGroup 6 0x2d2c3c6419f833e351422b8333114e115c0208073034a0b141d4841f04060c9467e441f876e01047b8822f00e63dbc38a8c650066281c00d8019002e24f4494803704aa095c17e841f08462bdc40d8e21129a1b946ea867d0aca44ec2658ad288af006c00b801912a200cc50386d700823dc40238929006e368c1178e8d07ea0fcc4188b471256388491b864b16de0ec4863433386661a54019801b002e1e443e587750ee6148c29e921d080e2552199c0411ee208bc0398f6f033e35140198715057a35f43d982c50666101c6f34333875201040398019002e14bc1928cfd044248a48569055068a480c1b942c58066006c00c80170463388442c419f80823dc400d8019002e2e8c0d289cb23162542020c19f12221ce40cf8911043e006400d80170eca0b140d28041016209d4139836505f63f7485541eb8e4e1a4c382419f8666477c0198a07033e35146ea82c5034a1d940398f6f033e351419991df0066281c89080170032006c1248047127a24a401b80b10f1231243bf88d318a22b8415e891913ee3504200868103d6214c118831d195908c6340895b120e082c77086b5103e0c7c56e845108a61b9436f85f9046a159c3e241eb884a0c0400a82d70dc1067e00c801b002e067c011833323ee477a0cfc33323be00cc50386150036005c00c819f12a20c6c19991df0066281c16282310b261d9449e8929006e207c2d388910bf617e433f849b08ae3a34282852b080207ac3408689028a244415e82a10f3244420cfc2c5034a08c419991df0066281c2c982490036006400b8929006e0dd445a831f063a16a406a85a70ea217ec2fc896102d6114c23e8c4d117e2b7447e88ed1192051c06e80510386067c08b48b580360c9416281a504620ccc8ef8033140e164c00c80170b5203543a88961116a26ac1e4928d198e42aa45ac5931e551d46192821f213e2c041a442318032006c00b833323be00cc50385930eca0b140d2893d125216a42d3823112a2321418d8e8d034e02e440f849b08ae10043268b0684630b140d2833323be00cc50385930b52035400c801b002e1d444d587650462109c19283c9124108c61ba833323be00cc50385930b5203544a5833323be00cc50385930b5205dc3a887650036006400b893d125200dc45a864d0461252e1d48765058a069415683250852248694681cf215508c62c985a708ea14ac2ff8f8b0176068c47e88fb11762b0c626823106a922d62d48177127a24a44bf47518666477c0198a070b260b140d2801b0032005c49e8929006e42442d390251742215442c82b50a7231444698bc312763e2c229855f189a143c3a8881e8ecb0ccc8ef8033140e0b140d2801b0032005c49e8929006e0f7c45a8d451242008c2c9861f213640943b288550b4e0ea41da8539176631441f483eb027e236c7ff855f236d248645a8d450666477c4188033058a069400c801b002e011c6d18bff1c423924855864b198d22d619991df006624841ef88b492430b1455e48b5802e14bc5d8879302c206145f7452f8032005c192917d02c201e41e38dd6867717fc297885486670b140d28b85058a0ccc19d87b300e60694439801b0032005c02080b10c96193c43a894b12ce474c03284191c9210046308821057a1e4c3b987750a32492414b88d10a230ae4139433b8f6601cc0d288730036006400b8d4511623a64325864f10ea252c8e98065083239242008c61104242f415e83af0cbe24844a84333858a2f440d242c58036006400b82c523be0ccc325864f12963924419833a8667006c00c8017116a25446e08961064a0ef428882c523be1aa46a2835f10f60ccc1ef8e7703b2300a45ac073058a477c00b801b00320d7c02080b115960fdc69687b3171e192c4a591d300ca2d9a288c0731ede0b148ef8017003600643548d4506be09240208045246e14444a88acb07ee34b44eb87b3116a2e3c4b3864b057a24444a591d31b764ee48704511808a48dc00b801b00321aa46a282c523be01cc7b78dc1269214444b049d7959634b43d987b50c96474c200433b858a01cc03283150675259e411801b0032005c43d864b15e50f5e79381d10ced0b1600c801b002e010405883d70e160c5416243d78162006400d8017008e0f5c2008315271a229c39687d124bd201600d8019002e0c6c5c9895087af20141eb92371b4600cc50380190036005c0238831168e008c3548d4521360ea4649480587ae48dc0e08033140e006400d8017008e368c418914b168e192c899802287af00cc50380190036005c0238da310620f5c8558bff004618542c985a708fa244418a873906750f5e41884c500e6006c00c801702160f5c2f98e5887af00cc50388311c92192c00d8019002e24a401b831507ae0af48cd8ba31a8a18646ea88590cee0ad40e2c1c5218d0f5e4538033140e1f2c1eb8d450c32375433a877d1d95126e417867f0032006c00b8047016227dc38282bd0e4e1a0c4b0433b8036006400b804101620b161af827680e7006c00c8017058a01cc91b87410032006c00b80471b462ce42f287e90bae323c33540738036006400b8073058b20b45df40738032006c00b802300e61ca43f48a07058a258420087431ee2275c0d28b87135622a46c286131ae6272c4a8407380e6281c00d8019002e0b144b08d9d004501ce00c801b002e))) (q (q (ReplayFast.packedGroup 6 0x447201bc6690cce00da171c87705c621ea162c8690d9a152c5a842bf8a9a16e215ec5d90bca3342102c32507920e94914807900fa0afc3218bee808322a402041218b7216ec2a6870280830f244368121008200cc31a837682430f24435886d0a9e006c192801d02423c0c03f8ad701964592090c079031e3b3a020c3c910d621b42a7801b064a45d415f8da100fe04840c781f11d9d008e19283c9232a43ea00dc325079221ac4368b5b06fa1ebc0c292eb043248a200cc82d114a351c6af8073081619a474e40178082477c0198a070032006c00b8047006e1004058882f271a1f4491b838f12c208144d5889f233a469c3098d8500450816058804123be006400d8017008e00dc200882f0fa20e3c4b089f70066281c89682bc80830b1402041a58c5e02d63c28854808300dc2008205006e100441983d51a8a02d43d988770c960f7c20f803708021f243d980170032006c1ba8037080201047b88047127a24a415e81a520ce1c2c390872b12c248dc64b8c9115c61a0c45b817b041238720d2c2bd006e100400d8019002e1a4c29793b712c102d600b801900360f7c0d2841f077a0c941ba83d51a8a00dc2008047127a24a405886450e16115c05a920b0cfe10ec34d8961073e0a6464b8c91054205ec75b8e1c88af00dc4198400883f006c00c801712a20fdc01b8401040b081443c43d5802e006c00c82c50d520692162c03708020fb45e882058f6621ec32591d2833f3b9c2d3403780e63dbc0208f7100ca069438a819f23be006400d8017008e24f449480371b4608bc1f6918306b6318c40d881d063e2e141bc88790dca192c0d387c1158623542eb8bf911ee129c22880ff246e177c01185a71fba0bfc7774065858a006400d801700ca26ac102895107230f0c70a42c58036005c00c80731ede01047b88715033e35448ef420580823dc40cf8fa723bd019616280190036005c032802300e63dbc0208f710e2a067c8ef8929006e081443d822f15ee0d6c14b881b189a0d3c2289252840b01cc7b7819f23be01047b8871507222fdc43b87c10036006400b893d006e0ffc561822f058a2d3447a80650046107449483d50dca043c20f881d1e8a16541ac84ad01fe012c6a78259040a13d220fc0731ede01047b887150032006c00b8023045e1b944948037103e31342288f370b4d0f560118929006e206440d868d0d160d6445d80b91e6e16a21c8c2c50032006c00b8065004601cc7b780411ee21c540cf91df125200dc43a8fdb045e0a5c4a6881b0d160d6445d80b90c4e16a2162c2c5033e477c0208f7100e63dbc38a801b0032005c49e8037045e0ff41ff837911bd0b160cf91df0036006400b893d006e21e443d8bb90f824f22032c0731ede01047b88715033e477c00d8019002e24f44948037045e0de4032881b06360c7c18e894d12a21f049a490ab058a22ec46f83ff01f60d6a162c01b002e0064032831b12a201cc7b780411ee208bc38a819f23be206c372894d0632011c6d184a7246e2d1c2ef8dfd252a0f7c5f3406580e63dbc0208f710e2a067c8ef822f06f2019400d8019002e24f44948037103e2bdc83586810d1a1a2c1fe891111be0b1445d437997ee1efc2b186e6858b01047b8819f23be006c00b801915ee0fdc4a883df045e0d640238da301f242ac5ff85e310461c1c94a811f0cd501960328823033e477c00d8019002e0b1443b887b07be34b46fe8950858b01cc7b780411ee2067c8ef8297903a206438a894d10ea2bda032c0731ede067c8ef80411ee20b1415e841d0dae006400d8017008e24f449480371b462d1c5ff8af3246e42ac325866b009621dc43d80650f661f041ef8f7519be0a8450d89111bf21a543c8807f0eea209c8f7829707222eca162c19f23be01047b880731ede08c638a8cb6833f1b5c00d8019002e00cc503819f12c208c42c9802310620b141bc8d45225a115c62182bc86f33d0c41389df0d490b166d18033140e01047b8801b0032005c0cf89610462164c0118831008e2d1c36b892b0c962ffc85592370b32166c49e8037034a331c76489c70c2638844c58d2b135508c600d8019002e01cc7b7819f12c21a041628d45103e21cc0208f71125200dc11890cb1ee61a0438a822f129a0c7c18e899f17ba159422887b90f8908c600d8019002e01cc7b7819f12c21a040198a07058a351440f831900823dc450d8715127a24a401b8203040e0de401183d519fa0ea411843d58036005c00c831b12a20c640198805077a461a1bcc61f21224f1c2d384770d5e25cc42e42c580e63dbc00d8019002e067c4b080411ee21c54162877d0f262cc415e820316960c6444f919d25d62f82162c2c500e601047b880170036006435481a5139625441e48325213e2fbc67e80d50c2616a401142c58032067c020822307b2321a0cfc01b0032005c16289ab033e0cce1e48d20833f00cc503801b002e00644a882c5135601047b8819f0046164c4e5831b034a207c450867f0d1230c415e879916b60f5488842c580823dc400c801b002e067c0118033140e164c49e8929006e187c848909b10aa169c0bb82b50a722b841628951045e3a341bc9233236e157c2fd42c58032006c00b819f004600cc503909b212205dc30f8855056a24a449e85930b4e14e446b895718a22f0c46986a7006e0dd47c58453189a) (ReplayFast.packedGroup 6 0x21ac84981911fae01fc27582c71afd2d4661a8b5085cf0bd4173880e9887179439784b9159215ec4884c3d8e6e36b2618cf85229e2f8221fc811087e2032614ca470efe290a4a8c4910da5000e2a7800312a12b9e1938ae6983b0d94685414182820e1225bc86d096e21aa608c0ed1ef9301e25f824c97cf2bdc5204bbf80421a648a34bb1891e1b4a5bdc3db06f92dc639e8caa90030f4c5f087ab100231a47194b67845e09644a682fb0f66497c3338b1a96b71a4c6934b57862e204259cc3270652025a590cf7f10dd2c06019864292df006c3cc8ef316b600440c8896e81cf039c04b4afd8f5e15e2579cc3524f12b9e19283292222118c04b432d865a025a569c6c30b7d2afe3a0884c8ddf045c08c80b901bd1af6010801d0d7a1bbc3674abd8f9a1f3c00b484390563aa23b0c7cb0f921e4c3b087cf0f9a005c42181af0fda0f7c7478aaf157a104c530831b126e2bdc5264abd8f261f3c3b187cb0f9a005c0da87611086275e19283a490871ecc3be800324f6210a440c5931db62a3a421c3a910ae2aec69f8a9a8d4b1f7470b42bd864a1a9415e869b16411a96416832501420a4c487839f05ee22143528349068a3ec441388430446232435085e100fa3a2c33285228a871dd43bd85430a45210e05083251f62209c2ed822311921a84440807d0a463a2a352c325121e20b40658cb90bc238e47d88e58857b0c9415e8343068a4f5c1cf83a5036a275c00b42bd8d4a20b41928abd27ae0a541a488270d42025c06480cb0742210c00b81bd057a0c3a421c82d013e210c20c4abd905a0e7c1d2899f036a221400b88438cce357c42185d893bf15c43bd49d7905a032c0c08cb902c2178432e913e8d4b20b41928e19077a0d8c9eb8345073e0ce41d28403002e032c0c08cb9110a05842f085db0d4a2afa19ed0f1067a16ec2a585bc9357185454e499f874a0e7c0da84189317103c206801692cf285c74e919712c319a400b4955899216ba3a3c82d0e8d25461d083bf030a01fa074c0e9012d0ade15b83c5064a22144138611074a1dc497c475f8ebe252e57e8096927b391c94541d989221b420c4c18903b124ae14a8c5e8d171a542e4879118da45243b98775002e48f47948afd2026063c78543f98f820fe443c45118d163b42032c40b08120192107c20f0a224c92494c48909f124869b48ab69223491480492b091ef1b3c3668221093201fa464c2c904451c9e8cc8ffa81371c9c04d48b5a3d6130400b83bd080a055c5d9452f8d36150c82c852e9167193c541483b8d7226623efc101068514b64118342867310141cf4291880a005a0c5c33907a60d7c18a88ad17c224dc0c5829086730ce43968833115a0f4c04c835f17d2153c8e8834b068a357421e882523d6062c382825d08990ce645683d306be0ca41a8834301ce0b2403f854f17d10c862ee85d9097217ca187c1bd1acd026e349915c8133026c0a5854d0a9e3d9c04c869f1c0509d63968b708133026c0a5854d0a86025c34e830e812f025c04c414b86be39dc8d98cea81370d7c4128823064e0ca4396911d02962e8c04d84910a9a40e421e80f106720c8204dc72d10460ca41938825223a0d7c18a809b0a86153c29685bf01e20ce4614409b97461cb40a58d37062a40e44118329064e209488e835f236610f403f80f12686015c259852d0dfe4a943f682748133026c04c8016861f47ac2364275889a06bc379414b82960ce4193882301e603c4075869b06be4474190827500fe0c3c13c8057096614b4297c7610dfd0c862a6848900fe015c603427590461a6c3ef8543216e11b429686fb00ae09d20a5c69b0e5a0c8441187df22be052a190c35f068a3434001854d0b7d052e68687c9216d011e34d87c9008e14bc3be87910f261e546fa8abb0296298462e8dd510ae21545398a9d07522f2418a893706be111473b832103a6384c4118ff4829714bc023883b0e5a1f2418a88150f262aec6fa877d0d36375454e815502962aec6ea8a9d1122184c307489190aa2aea41dc52f0f262aec6fa87950efa1f2434d8dd5153a055441d877b05264f1420c81bd0c2120ee34d87c90f262aec3be87692476375454e452f8f921cb4023880d0d361dcc0a5cf511e45011e39687c90d3614bc3c987750ee620cc2af86ff0476119c023814b00fa22cc4bb414b8e5a14bc3c9869b0f921dd43b988330abe1bfc11d8a131f2a005c0a58225115a29cc03f8e3d1af229820a5c467008e01ec03c814b20b225dc31d93310c160cb46fb452f90662aec458883b0efa1cb43e4869b1426157c37f823b1baa2a74448852f249a2b9a448cdd5153a005c8f5802521b521763e48f8090771cb418a88050f921a6c40888330dfe15ac7a88590900b1f2434d8795102214f43b9414f829e183a3dcce05002d1d9630f8a908ea312fc2364131905a22bc0988c11179d04c641688af0b3e04c454e85930c2a360c6238a8315f22a9a383c7d50fa6005a354c22f1b291a965ce851f0cba18240c2869b19a5146e34d87d3114e20bc28d8c430ae620ec8d58b228abf1a6c805452f814220ec85a91988a571a6c731449b8cce19a425c819d002d115e5358715147510ee3e88f50883f0c7418f88bb0a1605ba200cb5719a90f563d18b6286ef2fe47a284510b550dbe1b280530e7e087c1b790ef22fe307441183290916)) (q (ReplayFast.packedGroup 6 0x2cc3224c798efe1e244ee8a11134231e452d4465a32211927bec6190c9e339c171867700623d2a7bac8a7272d3dc6330865d002d3dbe54f877f15513a964578ea49ecf187c7544f6388164762393c707002e0c344074395863a0e5213ac21104e9040e41992450baa041408187269eab0c544084f4b9e862a843c58eb49e871e1c3bf8cc29e771dfc3c58a11118e2aa2792ca8b0efe2a1a53cca7d0efe29e278cca310efe28b2760c31300fd37fe18d8ff298e7229c3e8880d0ada31ca6e2c8a70fa2101c6ff4d8f9b1e06cc00e4d8fa64206cc00f40718cea19dc29a80709a1b152c24e4bf797ee1efc8424cfb8f7e2da2621c72d062a30be7918810974b19641f8887a96cf11bc26b484b90960b0c2768a5e95b338fc04b493b8e5e310a425cc2f0fd22954425893b1e321cec2f28d57191e2b6249dccfb14c220a45288c2f14a61fa452a8a5910961cd445190a7174a28e45118717009624ec3258b9714b61a245b34cfb99f6293c61787e91a7a295267dcd01109530be42587351e4a334c51c8a6110961cd452c822f185e17ac4ed849721be4a8c27f8a5b094a2f12617ccd3147234344578cf914b208bc4258a510e2e178487c8cfb185d3436760884a97b317846e248a58d2e025a425cd8f1052212c45188a50bde2ed2452cd8f006629541618a5f0c3222945278a23039e2f646864f3799d216f2686cb97106d08e668682391de522966c7884b114a20a48a24d8f94ae212c52c8cd314721c444258a5914ae08bc6c7864b235212945ee4d8f909617844168cbf15b3391c530484b8fd229544258a6114a618543278e47083a164c4c289f513820b0c52f8ce71e95212e79b884b0bca20a456c484b9e6e20a46c788a30bca212a6c7c2c31e6e1fa452a8a53149e297c1b48f191b1d3cde52b87e914aa294c1618a5f0c3e36145284197832e297a426c5ef109936363a28d8c932f194c326899714c13ca62b382d711b53c2e59c8348832f26142c986150b5221640bb85a710aa14e44fa82b518a22f0c2fd80bb028e065c33b493b8b2618542d3893b14a211f452b8735105a32ec5aa8a23198e293a49dc2c30e8224ec7854de1890637842c34f0b94ae297c2c986190b4e11bc848898513ea216442a81770efa14e48bb86cd083a20842f88d8e92770b0c52f85930c32169c848859f130a27d47858e9708ee293c648902510be31445e1893b1dc7164c2fd85f91dc6051c046850e9e33193c53088a31b053c2e52984ed0fd2295420e861f0b2626144fa885910aa1e248bb81770b513c0e38c8e429ddb18c47e74ee781aa034a768d025034a31447aa907110f1231e82e9221118d3b2e1f788789d931c645714ec78caa00c433b4b098caa2c22756c1770b5d3aa679d90909d3f1a7434f80c89d33177c7b142b7856e19926ccc8511b312ede4288bb692e700a44b94e8f80423c62734cfbf1cd13a2e59c8f9e9153008445447b185d61ec266bc1572509080619382008a571f242954b6d9f7e2db207ac03301e905863ed8cd681d700cc74f409781d6025a0a8c151012d055e0ab809681c3038404b40e581ca025a071c0e3012d05760ae809681a3034404b40cf819e025a065c0cb012d02de05b8096803f007c0b0401d803a0582084c01d02113a165258d4f1501396630a91ac9c7b0cb436d4e3381aa4242710d3af1575385e533859314c937f674285d49baf20644a642f985260be26ddc829006e4a3c0394dad94e2073c51a4201843208026d1ca8f14a628a47c18a64985730ac71c80969b334b1462e924a82a7054c04b4d73a1de039c1a248458b6e21148b5432d86560cb2011c18f1b4218d407582bb0045359e40c88550b421ac20c5c3d3031621aa6a8c09909dd351e07786370b75351602c8139827222aa6a0c62b10a934ae04e899e9a4f0ebc5b74d0d90da18fc7814d0b880e111a081c103239d33be23e871d0d6133ae39a884c835b03c40d64cd98bd62afa669c82d0bc22e42634c82519b231a2655c7070c8925ee2f4810512f5310e6218bd6994b2094194c327065131b62ec903d026931a634e869f012d317e25f8e368f5f103c00b4601a31a36843d78600989b0bcc1224c35965e28aa3f1c6670fae34c23f0c7e10fc6005a4b3c8a312cd2d3e0a683a6961b1f5c03249ab93562a42454c699240920063278dca8fff08ec5a74329865247ac83342c59f1e4dea161c2c30ffe1d0c16288a910011ffe3ff8b0d209a010416187290e8624f2586c04119f20b0c3948743161a010416187290e8634f451d8a6b1f4e293a400c36307a620044354be78c9e2a125a8c5d50bb632940dd91370b792d067da8a90961b29845268d99155d26d669e8a4e927b2a745208a551f4e2a52161c8a905864672424cc991455034e069809689d732dc52042c3905a0b0a163c18520c60e840fe8298858722a442382c30f56368457582c50f262f843be8b5500822c343ff8b6d0bca0b1c18c92eb040613ac18d8a6089d7303c92a86b3136910e65a08a90858f33e4945893d0c9e2f9c54a42c3905a22a4434886b0322211c163807f058617947eb42c79152212403e90930a8e10e45869278858b22a439a87a3058e0b14410884910d221ac0c882c3087201fc2a585471afe099493c42c58f461cd445482c4858f1e8c39a88a9102e2d443d187351152205c410884710d2) (ReplayFast.packedGroup 6 0x214472584c50842003c92a93e119421c9c5508a091b9622e40b88a1f0caa0b7c472893928111c9e42885611c96108465084c5180a3ed43bf878b14221c9c01888c70c5a05cc42c4727a44232843938655118e236c316894127e11c9e6738fef0cf515863be800f114e1c9c2b088510066383c30c92550b461f5c7ba897911323c94218859324c1168e41888a70b461082393c8310ac2229c210858d0b47019444b456190a200cc7078619114e108432585550afe15b403284d7061a21641d48fd3089115563be927d09af199c4b0445d8f0e372c0b8901f143d10860078f6e881729e4428800f24aa3014707909b0c3e164c848881f0b4e05dc05e847d01ba2a8450488eb07c901ce41492590fc6168c039414386d22132007c851001e13b49bf40fd860210a2031c71909ad003e007924110a23ed407e814300c6392c97a8daf170a448443c8bb90c963d2c41982cf05c2005c1ad84c11ad1018e007924110a200cc707861910b20edc07e882f02861c1c7da877d0842192c3268651113a3d2c1ef8063039e10a433e82fb05fa15fc408872d1851018e7da88510066383c2108651001e490430c8859076e19347a580fd02861c1c1d48325105e192c89491d3098222741ef88931f263c64613872d0e56201c6148dbf04563f641ad91fd00c6102a210c0fd10a200cc00792411c1e18641928859076e0ea40a187071f6a19d433b8cc70afe071c2108f1908ba005c7cf8553098215f47a58c270a0a1cb42fc8c29103a423a22ecfb5059e243c7a5813f0aaa17f207ec851001e20dc07e843f8c322b3a0a1c851001e10fc78c81051066027c92080351c96050c5c28e0f0c962df425f8158887f2144007819524823ed463881cf1fb600d472592f517a64484214887905ae3d2a01ac7d115fd003e428800f0fa2392c3d9803510a2050c7078acb10f23f6c1ef8e0c801f00d4007877d10a210fc7258033114e3d8c7078cdf101910fe01a88510286383c21f861301fa02740ad8f710c1510fe42881431c1e00d4007885901fa0ea4202815b0742208c62f832c88173aa479241438c9e18646738f27028100d620580170aa61df400788510286392c01a8e0f1f6a3df2205c7070efa003c42881431c9600d4707830d102205162bf8e4c8287229c6398726806b00d442880331c9603f67ed831b07ee1b5c4d18dee8113163400b40358efa003c0448403002e1c1c01a8f710982381430886450d3e15a47aa824081131df400787071066317c01a832d0742464c21f858f1e46151c30740358e0e20cc62f815d0d3e3814909400f90a21b5c3be870b0e5a1cac6148089001e050c01980351c9603f40a28a111542117400b8ac70aa636bc59d8c7910661304205445d828a2844428870b0e561cb461481430066392c07e800f0dae065459d83f71c1a3f6a0a2c14510a21c2c395872d1852050c0198e4b01fa003c7da845d032a15843298f4a8ac321440198e4b1c1a3f6c1fb831b07663fda22ec8510e161cac3968c290112050c0198e4b01fa1df401a800f1f6a005c56385531b5e3d2c7f4883309823f6c205c3bd064a0e846ed91e902b90516428870b0e561cb461481430066392c07e8fb510ee21ec1ff81450f0e1dfc3dd8ce71985051642881430066392c385872d18521cac044887b07fe21dc07e86d713ba28440a280170aa630fa0a2c14310a200cc7258d2d1fb6003c7064143801e21440448145002e050c725866923b1050e2058089028a005c0ca88511c1e1cb4614872b14f23ed417188771a5a3f6c22e8f4b000a15947c687bb1e322a84267814288bb016c311885902da17f42fd845d0ac21d3428789dd1e8d102e4288e0f001e102a07ec9a307fa0c6c43c8fdb0f7a03f20a2c8511c1e003c0a2840b8c96193c8ec8e4a828b21442a9800f19ce0504725866723b105067da8daf1f29003e4288089001e37147258405002e154c0a083df10f636bc7da88790f7a3d0c325862d1066130442c85dd02e605dc07b811306ae3c642638143a6923c920a0c70b0e5a30a4428872b001e371472583df1b5e21e436b8a11167603f65508a79134608ac9fb82d7103a096410186af00960ef478c836126920d2c7788f24801f0f7c3968c2910a2022436b8fdb063605144ee8a11001e3a3411580fd230a392a07ecaa10f160f7c7da88510066102c70780170aa63ad41d98140801f2a843c589a11fb60f7c4288fb5032a106c0198e0f0286023418d838507163a341ab8853076607a407e81a70bfa17ec22e800e828b21447ed831b07be3ed47e58e4b0066102c70780170aa605140a18357070a0e2c0d388530ea617f20a2c77f141226644ea878706361a3c746822b044e3d0c0a283b307093f2e18d83df10e6106c0ca8ff71772268c1d98f428113214436b8fb5059e02241ef84030812392c5dc8fdb063641ac7a5805b07663fdc59d4def977221ec7da86551e96016c7f48fcb167502264288def0112392a6f7c8510efa00cc8ec927d1c1e337e325857f1bdd02266d7883310a21cb438582cf0e5629e4614841d1f6a02247a58ce70c5a3fa432788591c1e0ea466f8fdb94b63f2e3bf8a5699bf0c945d9839f104e0a3c34e815c967727748c24089810a02243298b3b10ee337c3dd878b15413ed63c4878515413e7e3258851002e199c43d8e4a9f2b0b8c7a54f818e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1efa300c601064a1ebc6d0863510c2088459083490f7f1b4c78b88a48f5f0c945f7837d0f5a03cc7ce909515a6209a2c0c64d0c2e160433a47a78d3e209a3bfc8311a62225420684d6822f073c08b475d8bca2afa3a9c6d10daa1a6434b8beb0f4e0f040a885d2841f08ec10746eb8dd612fc59c88268e4f44dc7ea849d0b79168e5388915155910b617b842c8ac31f5c3d78e9c838b1ac442a846f1ad905163a08cba8147168c2b081c510a2051472580331c1e301478c8f6701463c920e2cfb50102020c0428f4a8147214405181451c9600cc70781c514f2186442c883707520c94370920323fa243c2a581850c8d1b8641884d712f201dc00b45a390a2051472580331c1e18640519241198e194442881451c9600cc70786190ac2028c92081c5180a3ed40e78cc70c9a3d2c041867d227a3fba2b0c851028a392c0198e0f0146226c92041ad86ca06b2210c4b1125107160e288511c96028c920842108cb0fc458b44218842028c920885103464dfc0e28e4b1aca1314007846524aa33ec7da93ed1e95102e3168858838b21440198e0f038a131400780a3248249546028619103e0c6442c8f9310620edc2058f191d523c942aad20323fa32a4254c54b220d102e051924110a2068c9bf84c5001e119430c842124aa3ed40e78cc9198e160c325865109510716262800f10a2068c9bf84650146490421092551f6a07142058e4b006620c470785931e4a178c78c86191992331c32681cf10b2192c32883b7095330847a5844b8dca0b8436f443f87e22dfa0e2c851038a10fc205c0a3248221440d1937f098a003c232881d084249547da92f519f6318483589a32242312475a41c5903a1314007885103464dfc23280a32482108492a8c0510b20edc9f081c51c1e00cc7258c6117ee41ac79d8aa0838b028c920885103464dfc262800f08ca216441b8325103a108492a8c050b263c942258f19081607144188e4a8897028c92083a910a2068c9bf84c5001e1194210903b01e20d941a48c290406416c57b440b801e4954210885103464dfc2628465014649049f08859076e0ad46028fb51e3220740e786771f26192c3268c510bb203dc80841c58b36166440e8c6118c62fdc82b8a11160d068e42881c51c1e003c92a840b0bc23c940d18ded0b260d9c930440b905a2e442058851038a383c30c80a324824fac225440b985221440519241084220742058421185208bc0518c632481112e42884211852028c92081c51c1e003c92a8fb508962a843c584a905b6392c89287c10f7e2e9475a44a998d6212a225c00f18522144051924108421dfc735840b9c960b6c16fc9cb10950b6e45193770fc636ea0d1c851038a383c792861f0842164c16d8f191f6a30a402580a32482072457c800f24aa2a842628c0f215e25348f984a90e9a3d2c2fc81a30bfd0b6e42881c51c1e20b405192410bd22ed44518d3d1c95071642880331c9605160519241084230147da92f502e221e44ee8a110f82312497b40a390a202349bf814110a202349bf80a300e6392a051cf2510a202349bf800f0fd2383c2c9861f014610840a2874114f22be46e58aa0828b2144046937f001e1fa470780a3115e1df443b87b3028a2032051c851011a4dfc00780a31c9607143f48f7a838b2144046937f028320b42f08cbe81472144046937f00e722bc039408d8842028c32581410f66023445388990fc60192046c0a30282159c0468f1908420b6c4288a79001e3ed47258f8f244219547a5862d1fd221647ed817726923c8479241418146192c0468f19001e495421082db2322214453c86e10dbe129425481411c960b7c91088790efe1e2c63c8a11141623c47cb9349195e3c920a0cf19006620c42058f250bc61752051c08d1e32108416d9191001e49540a080330146102c3d987d91e4a1b7c26b85e31a75050621082db2322214453c800f24aa392c67d842105b646444288a7919ce392c16f800f24aa4f846028daf1e75028e16d8851106a003c3be8033114e383c30c86750afe203440983150e91023621082db2322214453c808d0efe07142258e4b0146339c0a040a388420b6c8c8885114f202342258e4b0efe0714007925527c220d4602877d0c9e19547078f3b005e18b40e588590cfa05dc2bf80a30f66204418a8c131851028e05186de88970b6c53c842123222144046877f038a1e2c7da8033114e383c41885550c9619442258fdb1fd2168c75a87d711320f7c11a8e8c8aab003c01982db1caa21641d488a7106a1df433b8675038215fc2aa85a319261f5c3a4880c838b1084007925510a233ec25485831c961b7c01985671caa19d2046c00f24aa108416d919110a229e49f08c0515421e1c16f8e4b0066383c30c88590ac20714046864d218d1586550842105b646448cd41c59542108416d919110a229e416f8e4b0066383c30c88590f0e003c92a93e1180a15840e286768ac3214416d8a790842464416f8e4b1f6a00cc7078831114e192c328844b1e963fa47ed42df95421e1c5048421001e49546028fb519f6499445c8a1f1b9605c469f82df094e407c5058fe9134d0b6e210800f24aa214426285611c961c9c3868aa113aa28247c78ca11b9605c432786550ea63c6441482df05b62f1449a875c90533ed47a588db0c5a396a3a9c727001e01148bd47278ac2) (ReplayFast.packedGroup 6 0x22b4618886a81bf0df406f8a191f360d3419289f5015602a44bac3e10851037e27680df13d924a624485b886fb24a44f68afd069a0c6402e808500be020c02d80811d6a092406f8a19234e2b948ce8a0115d628142c98ff3194a1c8450440df942a39341a68b39089e2bf418c805d010a017c041805b01023ad412489b10156029c4ba8f3504b2078c65287210e56330c4fe8683103e0df405f8f4318963aac06f4ca590463292726c34d04921c2c38f882913f90d3672d8929142a0d34101805d00be0204041808500b639346614e5b9cb62ca450a4e5b9cb627f438f834d04063cd272dc83304920d3425c87250d26397438287d50dc539660ac92f92426057272ac0a7015a1352726c71b1e6939161618a189c1b189c7c9434d869a2854494c2c312512cbe50a836902910df605380a902310d3602e805f0102020c042805b165e330c57e834d1432393475a8c9707520d0c06a80a701520df408c89f913da500c0788a0121223912597ce4d01aa029c05486930e422cac08c80ed13d90df605380a906c238321a6ce4d01aa0174042805f0106016c0408afd1d6a02ac05380a906fa330c38d868304b204644f680f1140239541a1836113f2500c1a683ed165e3d3272ac3a907a646d44fc437d8d26035405380a9023227b4076837d0da61b3c237870b0e4a400a726ce4d14321fec1a489f9075246d2726cafd06920ea442b877d1e0e028a722c3ed1e9938f6051885495fb20cc57e4e0d823227b257ece0d15fa1a6c05580a70f921c0411282589c530ca47c94afd9c522bf450a4e298e3e21744fe4afd9c5224a62768a188f331e4449441459e8238f457e87990d9a45040a2853f257a36849ec4e3da55a3e82714ce0d049238a444f88ad143a27e4716c0ab01520fb42144e298d361f243c987750ee6203c406865f05ca14f418b8b771c293836419870b0156029c12c82250e161a6c05380ad0f921cac3848f9913f937be24485bc9bb703c45004ad58b7e11bc56a45798d2a15e26dfcb39029526be4d7867698eb147c63a84f7002d36ee1af8b8898eb1a84351815d104a1dc428c9193074926ae4d586230c42235a4d5c85910aa0edc3c488d6820320b40808b9118ea17942f48a8300ae0fec080836715222a744d5874316da45fc6c28aa69aff4c842ee4b0593c226945824d6d8d2a4b62494c69b125135a697e849c88ab11547964d3b95222aec30f8a1d135a3aa266fc7b71299324e237809298f31c545264c73865a0e9261fd03301260d22616cdd91c512bee0ad8afa985320cc1904c2781f20d6260cc5e709f6140c25c802e88f3177c8fe8fc70b7a389402a809700fe12c423c4c05961e034a5fdd1c7161d2ed66fb81be975f194472c46878d0e433a0a7c191031a053c29080d2975705cc0bb8118973303942de4b3b80421a8c590445d8f0a117255fc7cf0eea0a1c91e49db89be04d21b8c73b1731051634a8f410f32450436690a3092a122c05088d11641040608081450e762afc2f5849713b60dc486f8beb0a0635fc2c78c2c957f0514080873b197604040a28d5716521fa421c82c315762f24548873b00aa401c2f285a90b4e03542378fb71e3613fc2c784b121e24254110821900fe054491448458e8222bc76c4843865a209a0a2c145058613b455d4829a0522ce20a2c8290202051442190071675210e4218101154e2abc52681450bca20b43888041157e211419ec33d0579211655d8aa70d02028c0e2484382022a9c5578681028a2a443f48439153a31ac42580411576323484d8ab507520af2414cd57020111e62a384fa8273124471e413181e220a2080c0590262040409c8a90820304c4080873519750ade5d0884a82032a9c2cf82c317922a0c08087e9056d04065268c190b3e0b0c5e4888324d62a9c5418101056f361454e4131856e0d8c457884302610fee5b687e8856f0adc1618bc9157629cc5488a83105a28744f48b6d155e1fa454e8439200e16a419283fb0db62ad42d3847108f22d2c84d831d076a25ca1fdc3fb15210ade2f08bab056e16f471288370e6a4d6215bcbaf108a0adc5fd8d76975f2ca45d542b79756126424888450bc220b487b82c31c5a2aec42388af16520dc42618ce91c8a01fc8038577056d21165d585e1105a176c8d481bb226e16f424c8d7702123f5406782c31c5a2aec42388af200e0dc487888451c892eae2f0882d17562ebc8d485db037644dc72b4baf949a306451b85e11506012c5d785bd01aa05045f98a72975f1294541846f09a52eae5d587278bc220b48d485db03761c9a5d5c4a5149a30641618abb09da340a5bfc0e50b752df60da801c96770b0c55d4b218eea1de42ba8522962f01f42a7927895a71a4c8134acf812e0d12563c8250d3e1a7404b88f894f317846bb84a90b79269e24d8b1492c31a7434f8096926b299c30c8a708e471c8c75943298bc237b474087e8820320b434d882716720ca429084bf1d120402494c7c90ee9245607380d2914b1a9c41a8e6f0e1a011c557484d974a236c838900090531efc1108bab0b7a0d142488b388f7f0d1c1a588251ec22ce2365c6cb0f5f36841ec87ae8d971efc1be80f307b616fc36584911e151efe41487bf175e20de34c88a4905316fc3dfc49927b11ebe31f8da106fa08843d78349104a254459c47af9b42088431f837d0b6e)) (q (ReplayFast.packedGroup 6 0x28043f4837d1409016e06f89f100062854398882b16e6016c4398003142a17845b6405b943a000c50a932b0006285406f836713e1000e02e805f0102020c042805b015a330c001870d141a1c644fe80a7015220cc25c8ea30c9617542ee85e703b5000e03180df13e2089402e805f0102020c042805b03a63ad400188b9141a08ec11e8e2d13f207ac05583df06b621ec07b864b106622d42ee40ab81be27c4031822500ba017c0408083010a016c0e98eb5000622e4506823b047a38b44fc81eb01560d5418c917d077a300c1a68db88157074c0f5815f01be27c40e980031c5a27e418a81eb0156286445683c317961122055c06301be27c4112805d00be0204041808500b602b466181d31d6a000c45c8a0d047608f40f58c9101561ecc3e9870710ee2c7c66b864b0a0a17dc0838a048157017402f80810106021402d80ad1986324430980df13e21cb4031823b047a02ac5028c5f1ee2252a055c05d00be0204041808500b602b48968cc28007074c0f58a1d000627e4a0183df04261f44055421380c646d41d486f51a31000e50e805d00be0204041808500b602b46618063044a229c6e28407184a48d43d98003112907ae02e805f0102020c042805b015a330c75a868300c608944fa831b1af23af440f89f91e9a164c5008ba3225a28620e9c05d00be0204041808500b602b46618063044a074c61292350f6607ac4fc821313ea3af47468a1d07be229c6f3421383d627e402e805f0102020c042805b015a330c031822503a6309491a87b30dea037c4f88213204639941e089d703023572109c1eb13f20e4450c81eb13f20ef402e805f0102020c042805b015a330c031822503a6309491a87b30d021bd41d1839f17fa209418c832d0efa1e546fa87970ef6207c231870320c6359c2df8a0083d7018c11281d30dea35e48da940313ea0ea41ef8d1883a71f2441981d313f238b40558a1c83a7018c11281d313ea3af47468a1d07be229c5d341d381be27c43968315100a3bdc3e4869b00c608ec11e9149232601fc62f91d5065a054420281d31e7a2ed2055c06301be27c411e8225015602a441781eb07be10a474689f9080e27d20f5c06323ea2272056c0ad13f238b47a68a1d10621b72056c0ad114e287406f89f100c6089475e8dc113e902b606f89f1062a1ce40568a1903d6084c3be8beb1c1a280410e8ea310ae0ea46ea8855140a3d3430988a90c9620543d9887907be4d0430548a981be27c42c88f230ad626cc6df421d8bbe125c712421381be27c418a80ad143207ac39c80631c2243f417388171fae31ec454821d10421be43678213048d22a67b8898d140a0dae1d48b6e843b30348d98bc083d7037c4f887390f4a205c2a2888c815b037c4f887390f4642fc6ba8b7710d5018e1b589fd043a037c4f880a7015a3a8c3258063141207ac25284d50e161c4c50684c10d2647e425f855f21121ecc50e8acb0c9e27d472c8a0483d70dac4fe8ea30c96018c50480ad015219f4309821d106a037c4f880850106020402f805b00ba07ac6128713200611bc4858a010c2a189c5028a19005e182c2ee88a926421e8c88b490b814e02a42ea85e30b7e44244f6406386d627f410e80a7015202b438c806309aa280425285d50bc6076c2ee436b86d627e410e8e2d1e9a287436ec0ab015210a41ef8ea31216192c83c8a1886fb02a4056837c8db320dc2df436b815202b41b58a19115a19f43098be886d7037c4f8836b13da029c05490ed043a02a4056867b0cfa192c3138fab14010dae18a836a84d71cfc10f8343104a302459c421d843a09ac4fa83f712ea09ac4fa808101060174042805b00be20cc61286dd13fa26c450083f706362b2c74686d9103e164c7c98a050c4e306c50c49b181be27c41fb87451046500c4fc8315159605c43d98a1102961e546d846dd8102020c02e808500b6017c6128831143a0fdc3898acb1d1a1b7472a426b80060f7ca0189f9080e28742028821010a020c040805f00b601744198c2502e2284455e91491d4609ac5c7864b136228621b5c36b194d000e0af80029363404c5024003800625d6a0189f8800709ac50c88ad0786208c048800310d509ae41080850106020402f805b00ba3a8c325883310623e4c6128a1d0c32189c0b88879140a280450887b304d50efe0a8807e82bf057c10ec8311439057e4118835015202b41f689f90cf63e4c325864f10ea184c5028833005e182c0aa860902be0efc5e6415f8c12182c0aa815b1042037c4f889751412057c5f2821d1cf125d628280850106020402f805b00ba306c63a8a19163e3ad2031c0a7015a11f4031490b8c323e4a1a6c0df13e201144fe80850106020402f805b00ba37049a48cc314021c6448540df869a2854040808300ba021402d805f01be309438a80ab014e4f920edc0f703b50d361a68e4486fb185433e434d869a27e4457882d1c522f3a1a6c08101060174042805b00be037c61291b528060ebc4fa83ed05b6287206fc0df165e0d3419289f5015602a41be897513f10df606f8361049226c41be8a189363393406f8afd069a0c6402e808500be020c02d80811d6a3cd410189b11e0e330c7a18e3d0d061ac464b881f075216846ed834a93630214041808100be016c02e877d10ae0ea41a580f101da28045f58cc30d06359c40f437d87a6) (ReplayFast.packedGroup 6 0x2c3c73a84fe87a3179c096811b09fe176c41092d118764c5a1e1c5e704da175c08d8344851f07541ae828f069b3dc400b858d06990a3e19283bd06c2100c4878d19050a0a4c14792cb068a05742c7812d199e486a1aec325077a12c425a80170806243c68c828f02b90d362f392b10bae00bc0918500832f306c1e982a5008a065a181c1f501c61a5c111419d914e00cc1b083bd064a2e4c203819d1c02075400f801d03a7038c1a2419d877a342a0cbc8ad1f0a453c25b4117800e0b8c67383d6822b29540cb8a5281570e0c1c5816d1ef102362018d1905ca110a043c21501c501b659c85ed01e237ba01fc69f106612e45b58704807b20cc833403b8c262fba01cc6971879001e01c8007069a045c4f28115138a074c4f0806d13b221740464039800602ac03689d9000e2c54325834d13aa12e40e989e1022e279408a803d12da37544e880331ee227a442a885710ee21ec673862b0f6606744de871b18ca0fdc70e40078006074c4f089c900da276401f8115138a02ac04c89bd0e3e1df408b89e5010e00f401c8007007625b412b825905560c0c48c88f1041a0d6440d88b718de2b8201fc9c906ba00fa045c08b002d00fe4ea811713ca04544e2806d13b200fc4f48033114e260c4e880df8146375201fc1d313c2045c4f28719007200fc26a857f09a611bc1ea83d1078626f4254861310aa1abc06f44a9815600ec2dc85bf0bc603548e589b887ab045c4f2806d13b21ecc3e4887713ba19b464843d1822a271401e803910220bec18a825913790df659c8d7286bb01b44ec87211e0e080c4e4806d13b2037c56989bc869b02ac03689d903d71a4c3928e98822f04544e28ba301550456055803d00760d6408b89b901e20d6c1f689e9063201b44ec87d12406422c0cd8ca921a612a206fc1d313c200f401c871f04ad02ae1a689e901be271401e803b0155037e03689d901be26f408a89d5139a07ac4e4885d13ba32344f288ad031507ae0e989e1007200fc0f5411580760d344f4803d06ba270406f8dc11379037e0e989e1069a27a408a89c501be1c6c4ea871f139201b44ec895d1f45045606f870b03a6278438f89c90e362754124837d137201b44ec8693187a00e401d8115106612e47d180d50e0a1f5441486e325750df603689d90492037c38581d313c21c7c4e4871b13aa1a4c4148c3d25a2486206fc039007a095c1a689e900760d741ac835b06320fb410189c1138a0ef401c803b0692406c06f434d939a074c4f0806d13b200f401c803b006627442c9834d137a0df41e889c90e3e095c10185a70b520d64237847d01aa0c6418d89d513821a4c369909f06921df464089e487a301b44ec83d113aa1a4c21d43d1939a074c4f0834d137a0df401989d10b2600f401c803b0e36095c10185a70b520d6435780d50636270484f885513c90f0e036872d13b10d3603689d9078611bc69b89d5069a0e444dc87332412277401989d1022e27141e8912d13c90f46450818a878727341be80331b2627421c8c733020712e42f38102869b27341be803313a2164c4e4834d0b4d0df6019861513a10d3603689d908de11f469b89d483d71c647a941d38586279403684ed13b101b60f5806d03a60d344ea870f0e2227243a389bc869b07ac03681d3105a0dc44e4871716e226f2109c8951a624a0c26b41eb83d626e44f0803d007e36544ea86d703a61c2c3898715139226f402984e083d727840f589c5022f00e401d811683d701b40f589e9042627743448831007a00ec1a6837d09ae364404a89c086fb07ac4f4806d007a00fc44c87b30dd10d3601e803b043b0f7c1ad421390621f2c6af8065112907ae0f58213137907ae01f803d1b2a275436b803b06b60fb40f542138e2a01b401e8039007e09645e28bdd0dce0bec4ee89d50f661e4440788130e6e27242bf84d483d7057c4e2406d80da074a0edc6d10daa209434c869717d6039c1a4415f843e0d7c18a873921de09e413880a9246209ac8118057025a300a054c35f0e72087c18a827921de46cc1e887a516561b5434b920d092a038c02b406d80da02a44f0870b0e261c5438689c9137a275410f835f04d646cc3d28dfa80db02a44f0803d007e01b44f28d9513aa074c38587130e2a27244de83d50f46087c4128f650daa218c4e6846f092a21bc3098c3e80db02a44f0803d007e36544ea815f139a271401e803b03a601b405589e883a700f401d915b27c101b601989d10c3e164c05489e10e161c544de821f0b4e01b442a415f815227844e2803d007600fc6ca89d506b632141ac83ed1382206c4f486e51062347438988371392041e2ef8fbc81bf035408a89b8815b125c41b85bc815302a44ea882d007a00fc5ee870f0e2227242e389bc815302a445189e8815320b436b80a913a21fa42f080ad108233aa056c03d00762f641b189c501570fb41ad40a98e6a193c01c803b197626e40548363022e2712054c0a9137a20b401e8e1b13921c5c45c89dd115e1a5468e89c51d8a2702054c6d726a5029e34c869717310216392869309722f5c27c856f1221020e18e92de8103294c52f909b14a9018e14a828d02ae053428b807e80bf1d1487e405b85862a62028c62f1d29009e00180271f9a0142001c0df13e2000c50a83670006285441680df13e2016c02ec743173d016e02d8003142a))) (q (q (ReplayFast.packedGroup 6 0x23e0038003011d098e00188c484bf000c46b406b800601aa0fcc00311a507d60018ae083df000c62841d380062c1a0cbc82310421de43bd8df50ec22d3c55e413d877a0ce209bcd9910a904b69b88ed51485003e007885482472b8c5528a8f1b7a381c35a411d93f6150459d411b879240bc25b408d86362972044cb390e12317c0fc826304be0d2a043d333155d02163bd85730a85020634e869f1e7900be69f8acb14a900762f382a5008a13140cb802f003a0ea48d983bd0a5202043538495010a001c2e68859153626a45478a5f155a3aec2c9831b0a22207c2d380870d1a02e475040818752020439583d68103173442c8081153600e65478aad154a0c6c01c408790b20d64525822f155900e62c98e92803b0d8400e80390962022201cc361003a14b41a580870bce176c08e803901132ce41a14039890e13ec29e87de803b021c03e804506c200741118039007f2ce40e9401d8406021c1528197005e01141b08327043207c40f781f5003a0224701803f0b9e209a01fd17b0c96179c085808d0236048c01f858f26a1048e2c784f8823711bc2a6853f0ef2495493586b51f1e21da046c4e309ad02261938f2e803b0c9c1b0834503ea07c410c83271952065c19381e10042021c03d802f054a01141b0810b1c6a0224419801d074a02341e884a50785022e45387e3011502362f3810b09520f4425285d7023a350c16c879525a502262f3810b020a0ce42eb84a509720f42043c02f0bce0d84044813d010e023408d81d50cd63a0c091812d1116176a08dc08d010e00bc09e85e706c20b2409b85db01da208c296807f05820aec10a8443088206f400f811b0cd50b260468087005e022409e8197054a19042f3804506c204143358e830ada15ec08e84f906960b2403f835d032643bc245932085930d841a582c122a2204208dc3a51c2502360438197005e022409e82a50bce01141b0826d07864ac42eb8105068a0d0c90c80ed023a080c15d82c904420b046c784ff22f6110c1d2846f1876106c95b925524d61ad49b64087805e022409e85e7008a0d8425284b9096212d4182808d03ae01fc08d85d91116021c296411b82362c3c10a834a811b0d84085844121de0f441898105011a005a189c1370bb203b493b852c860b0d8433585d103aa06f409b844301da3b0209ec361027a135c20483d503ae01fc182831287ab135c2048361114e111a1aecce3044504f641885e71a7201dc1ea40898bce02240eb81d500fe04f41ae8d3907ab12d4045435d83ae01fc1b084d7060a1024189c8a7088904f60ea802f008a0d84085872b0e6e0c4c09e844506ba19ac00b83c3080612941e8435d8bce12d41e1835d05924e0209ec3130e6e1cac152870b005e07542f3804506c2042c3fe84370fe604f41e1864b0cd615cc1ae82bb0eee49541ea8d1921f10f5618d8d2d0872207a1aec34b0a5a046c2ed428f9b1e176a09ec7f30e6e1cac25284b507a2005c5d68285255d02262f38361011212c425a84e9088204ec09e810501da005c03f8305042a110c22687fd25f50226385802f032e0a942f3804506c202241368d392562175c2ea80f7068a0d0c90c882101da0aec16482c11b1e110c22683a507be1fcc1ab877526cd02261b0810b0c9600fc26b840905b100fe16c83df10f634ec54e402f906a4e442f38197051e0f548d9802f09c20d8401f84410112005c1ae83191046176c07b830d1a46110a1aec361051e0f548d985e7032e00bc270803f0882022400b808d054a1284325830d08860f7c17b835d237a01fa1aec03300f23764a118d1f0c1e35842358f3910f60d72250c4e123660d841a2921925423942044c5e7054a19741368c2d243100fe2f3819700660a3c1ea91b3005e1384152804506c2042c01081e1064e43bc01f84a109f20224254858d09a5138608286610bad134e00b8cff061a200c22644a9a2f643e41a6835d9c962f24448408995f60234044402f8066179c0228361021620d425284b9096200bc59c844121de0f4457d835c87ab0a3c1ea444181c62c3c09b43d580fa179c1b088352722163c1ea83bd064a2bec046835d1ee213e42a58e7887ab011441a939107aa0f5e2f38fbb097226fc922869f161d0f562c78835272200cc2f3804506c2042c1ea813707ae13e425284b117f60f421ebc07b1b6a14fc2a5860e87ab163c41a93910066179c08583d507a2129427c853f0a964c5a1eac07d00f62fac61e849506061b521e8c003000e45ec68183d106362b2c69683f7069a41ac2b380091d350f4652c8a570d5228e21a6c003000e0c6c5658d2d07ee33544d1906b0ace3a6c04780c50182244c40f8da707160a9c7ae428f832e20d4019804506c2075c0ea9391051e0d3425284b9096212d459c8017061a0f4409680e321de45ec68183d50b1e30642a68cff10223d6c87c43d5a36601fc10a834287a312c459c8361111e075425a8017061a12c459c883527220a3c0eb85e7008a0d842c783d107aa192c2ec8123183214fc2a5860c87ab0d1401983a90882205c6f5877d0f6621dc42b8aba87a312d400b830d09622ce4410888b0b9e30f44f384412236424c305434da7220a3c0ea85e706c20d3418683d10b1e140427c8123025a15342ed88170882222a1e8c1d70bce0a941b091b30c9201fc1e8834b111608542ed81231b6a) (ReplayFast.packedGroup 6 0x1cc0d48143151e01cc3f4805b0b2603d45528a810b9a2be20d4cb6d0287050c2f08073028206a2002c00513610db63d3809682871aec0a187411a89050e416814281eb2ca41b68a4b105a1cd42d18a8100e62aec55687170be217a42d28a71196e34f45598a9b0d2a1e442e480f51a8e25ec55f80168be320b439a8b550e6a0f8a1b6c82d0e6a07fc1b68b2907c701cc4b685e10fd20f8a2d1c73b0bca21144b6882d0be101ce03985e50b46323a440c2ed15e9168e3a08073914601cc2e189670fae1f6400b84d71d3a103c42588810e86168a440c84b00e6170c5568a71114600cc15e8edb1102173454789cb149627a470385a692cf01cc2e18aad114620b458d87e3112a1dfc26b82e924be1d0c67045c391461ca43e88b9512ce2c6c3f186690b863e024f6c033081a0a4c83187770a82191a4f4cb2926a5279e34b88c293cb1a5c23186cc93bb0c9c71749d185b2236a44bc897161a224a362c3610d89273655c8a83155e28dc526822f1a9d24f625d8db28deb18fc5f041658c7a368431a918f02ca346a053c497014e2f8a36ec63d1b4218d41458b3a8ac3091c37a87cf0ee906b60298365182206b21b8c25f123906ce0d581b302750cf61da913d10ad0af602d807314ce0af442582c31536016c4518c71115628aa15ec05b03b3228c41683751b22135c2b0405b82020764549883500b62a6c2768a95057a212c1b88a41132a0cf45338ec5143608b45d086530caa18ac316888e867b068c0a08a84857b04040d18a85106a016c54d81d909da2a5436e8a9706e220b415e85eb19b20da419e42bd820220d402d8a9b09da2a5436e82bd152d1b761b88a4103b239c454942bd864a07640d18a85105a38e44218e3f012e29e20d1c83500b6040454d859f0b9a07645498371148226540d18a671cd22a543408711143608b49e386dc83472a6c2cf85cd06e207645498d57115e29dc7758e69152a24f459e83bd057a068a1b8c83500b627342e68370939b273451586bb8e861aea4e6c82d177a042c1b886131f7e24c686c89311aed0dc61b88cd31509211e1db81f48b8f0e4453b43718e860dc465d8a2a86e30dc44e88a9a86e320b41b885c714ed0dc60ec8a93105a26541b690a71f7e299c0808a95167a1e2c3878681278e073c23e8b091ed616bc06d81ef1aca0b620ecc37103b222bc53341d986e207644518100866308943d98b5c83b32ca44238a95083a1cd44168c41173e27344128b39066207624e6c82d13c9211e4e888730b9a2db454a89d115362e844258325083a20b462089e48e7b1cf41b38cdc86e320d402d882d0e6a2734533837102022a6c42389dd152a0fb41948ba110960c944f2c17113c31b6c54b49dd906a016c2768a9a86e32734533837105861cd454d8561075e3b6c2e688588ac320b442593770ac2224a1b8c82d0e6a0dc426b86670fb2495c4ecc2e924bd27561ae88da93a320d402d49cd906a340454c49c985924cd23f7c3250fdd27160d58162938320a40f749bd9ea22c545b0872b0fa64022498cce519d1243603589308a1f243428749b9a09219aa4bcc66712f126ce05087d716ad26c616c8efe8ff301f43fc47a7864e1e9a4d5c36523fd1bae41986ea9343025c2dd49939e26034a3fad2fb0fe925fe325864f19662a62486c90d062525d60788365043e1efa2c8d2791fae388c2c849738b96034a480c499120125b664781a8894703cc41b84a300fd06ee0dd8c36929710a415684f8926f43ec52a49118d2e1a6407149018f4a1b52259c9ad133a1ed44d042cb842236ea162c2c5153d047e04e815b023e0084165832522fa06f40dc860b27524be4319935d0b66175a165c11f11ba1484350890122d60a3497f82cb209105664118825096639720a7cab9154e48d4557411f82b2056c08f93a9051a00cc196902b080a0f14695411f82b20cb40de81bb023e053c4804159813e19840ac414f82b60e8481585190b6a053c03f490b889e025a472c15d0c1d237e046881e91b71e1c3c281ee91af2c3c2ec48d58432406a469c1cd038e3c3c0f748c7979624da462c3c3060922fe6f48a8884b3095c12c82ab09e922ee65c8acc8e6317ec2fc8d2d0e6122a61ae81ee911f0b640f74083a1ca267a003c0070105000e00189aa90c7000c582484d800642c2420c0031ecd1176001845c80e3001c00180709057001c001884c9053000c0038f28902f000c00388c69007000c75447f3800e000c7684377800e0dda20fc003000e107a3efc00313e51d860038003178d1d1e003800312e51cce003800320951cc60018d708e4b000c8ed4703800e000c79f43e580060f92374c0071d411b8e0018ede8dbb001c00192f68d53000c70e44f5800e13d2346c007207d19b6001800727dd18360018007230917460018007246515be003800320e1153600380031df9150e00191768a03000c8b944fb800e000c73344f9800625fa274c003000e3a420b7c007000605ba270c0071dc1134e00390b88953001c00189928943000c0038b58890f001c507446b8006282a226c0071e89111e0038ee88887000c77744378006001c75741d1800e074220dc0071f0d0f5e00380031d350f5600388be87a3001c5fc43c3800e22ea1aec00715b90c4e003800315850c16003800311bd0b66001800711b50b26003800311c90b06003800311a9)) (q (ReplayFast.packedGroup 6 0x13542c184f490930f4c64188a126051f6e3cd8a95044a1294689479b857a2a6454a870d0e2a1dfe5028a928d4b0f4c70a45b581f632120fec77f1112135c14989ed20c62d1205fca11132a1a0c721846f08e60d748fe831f1456207c07c80bf2395059610c8ef4823b18fc0b240858f3602141ef81fd152a1a8c15e8a99132a2a7408e82950b6a2a6c43c927317721ecc32a8e650eea059c3be879110ae2a4c386881705622cc208ec1fd152a02141ef8a9d14aa1a94549811d15362e8c209411d857a2a644ca887b0caa194c7f48268810b07f454a82bd153226540428a93023a2a6c3cd8a9d19421f6c52a900d02d23fa440b47db953a39f414a87b30fde310443c479b906238fa08ec11d0b6b16d454e86a317461e4c5338c410dba1de43ba886f0aea428c1d485b90bc621222dac11d04f60a541458a551b421f6c54e879310de0ea41f3831b0705047644f8238810b02140fe8a950d4604742da8a55064e08644278a9b127634945b18a67139629022dac11d0f9639f208ec6a30d4a295414a8dc90b6a060c3cd811d157d1a963528a9c909f1e4436e821927b2126400947db9746299a352c1fd152a1a8c3c88b631f4e2902134d00d102d021604287b30c961f2c50a40859cfa2954042864b106234b454e40858d460084134808483fb1a943ed86a315e2213c0fe89df13fd1a9654e86a3004220cc4218a550f921a8c75e822510661a944ff882695c30c6c1fb8add9a5a19544d1860c95a72a4c54b80a31c852b2644f8ba69587070c07d8112957f43c424c83418da60d042df492980961bba074c92901d129e649489a0943b0af454c871b0e1a1c645208a95239229da50cd3e31641285643b8a9c877f335482b80f903a5018e149828d00c6005c2899047077d0a46201829094230af454c871f0e2a1c6c53b8a9503d62a4a222c31506be1112507c151074128361568b2c94171e240fa4a0986be09aa502c15f1481102e5d5840a94032d4c4d049fd8c26480a4fcc68117ee205a4fac045035b17b40d68c5a86df087c394836e93e70fac18949f199b60c741aa473f86ca1cfc58e49e982ee1aa24f0c1cf14550ace4ca82b303de1abc2cf84471bda169a355c62f17422954192841d0d562a746ad8855034a2a4c3be8539152e169c34a8b63103a29040cd8a9518822bda355c62f10e620c419288550f121e144f0897a8b57356c1db82b10d4e167c4ca81ef11c216ac40e8597088e078c1aa835918c60f7c1f58a9d01fe20c46f68e3d198e192c6d545ab932a0ac41db81f9075e295419283a904061aac9a785aa8d5711dc3558007103d26c65578033152925ee5498033154d25b62d5817901b90bc617882988e5f0d7c39749498f922042074c5b90b76124c074807e822f3b1c08b4159862a1f24402814b02b236fa166d22b13a1033e6548831113a1dd41cb87750ee60b340fe89490922033c2ee4967967230aa49dc77d0f36215c07990368677188419d473b905e2d72056c055105a1cec2f5849709fe12c4056920e8837339c33a885510b2106c29a854291f31a6c68e40a78bda029a433c40f081a005c3eb879311f22c2c2b988670eed23e63c988210eea219e1c6886a840b20c43f18d91002e135c947411b87920c9425b811b25d606140f8820480374674019801b07920c9464384b710ce046c975836527ad22be25c938c915735ec5464845948200cc5264813967e13823afc23507d20d5239ac3eb0332109a398c3ed177235949d28af7060a0c7c47a80fe8e5f087c8ae86d11672122c02b90528e53244490647238b0a19c43ef84268e3b0fb485d8b848e0703b44888b2a8d7719e43af461d8a0e18742fc45fb9d7a089c1a645f18e1a31248468b308bd34dd452245e58fd239ca05ac62b016916b65d2865705b1168e34f869d01c623e21abc0b906ad0bd63ba8ed71025091623e871d1c85090e1218245189a0bd473e43fb8d2a4aaa173c02d005216b20d4c1a31146360c0d188a305ce00cc15e882d03b222ac42583fb00322e5c3e584d7112a0f7c91781a90b4628ba0d4c31b0b26167c0d48c6b1f061a0453443fb8c4e38f40d181d91096228c45582e7105a311c1fd85a5945e4d842d1cf8314d50fee0d181d9109600cc15e859307f619fc63543fb8e6a20b462381a3114622ac0ec884b214e00cc15e85930c4e0fec1018d350da10fee2d183fb144e31c453145a3944231c451d43fb8e2e08bc12b8b8300962102173c5c30347167c17383fb03450b9e080864f0b260b9c313882d0b46169c23792a3188e49c22d1c2e70b26189c6ea877d1a6a1c8a1f1c0bb02d6051a173c3e30b460af417381010c9e34b442588770f6621ec1ef85930c4e16942fc85fb10aa2164282813f0efa0ea468445a59f12361493242e78b4a0f8c31388af0e5220b442a8e3d0efa2dd43e4855f101a0b9c791824103ee1dda2d2c3e30b4a168c0d145c991f60c4a2d2c1010c4e193c98a8d851a7a298a2d1c59f07f50f8e1f185e50202167c3f482bd0c9e164c313882d197e34f44c4873087c71cbc438859f25aa24ea135c26b1a6e12548d941df81f20eac1d68702835328a451686811869061e0c381de80e70b0c02dc0730352016c3258ac880e70f8c03992f115750f8e0d48ea500b506a602d85e50e8220b465f8cbb07c5050e0ab83a081eb2a3c2e68d8480b7) (ReplayFast.packedGroup 6 0x167c353802114ce265453b89f51456073c638833d14aa23e471e862d0c5607e401388eb0ddd021654e82bd15320214508870d14822a5414dc69f07b90216353826b010a383c54b832703c22a6c15e8021132a215405a86130c5a44c47218ae310ae11bc15885bf0e4a03c4124837284d747dc54e42698042299c06a80f120ee28aa100c69712a1075e52a8133913e081208dc89516222bb205fc7cb113e1e4c6438867112a463c1e688211622398a048c65b0582253a032c0f90a99008602f811b077a0dd4048879b152a01940108a97083a265454e8daf19424f7416c8313060a075c0429349145602fc3d987cd157a37341488acd1b72055c601844f14820f44003822f184d02fe0108a97010a046c05f8821026645241008df50f2203cc0d84201877a20843b987750ad214740318097159a10cc44541d795362a142e68c7d10b204ee15a891f1282254c1dc806702ee05cc058878c8237024454a8a5500be2a746d78ca1023502fe0488a9500422a5c02f8a9d1b5e328408d8a55064a0ef405f8abd06721db468e40bf80be2a740328a9b1b5e024454a8ca10236295409983bd0f36008454b813b0d2a1a84351816503160a340d88097150a173405f885883630ef41928349068a0d7c111418b93ae1ddc0a88df482cb1a8c35087710ae615c46bf89d68277347452a4133877a008454b82911b921fbc566829300c6281c0ab814d0d42398a08dc091152a019454d82bd153226547f48fa704d21dfa05fc2bd153231f415a8325132a347436d867f15264f1c910881705b205dc0b98941016316bc23e89ae8123008454b87c9012220bc95388a70a3646e4503409180422a5c0328a9b153a1b5c5708a55064a1a6c41980910efa21542e6808518550246419885d0f921a6c4c387750ee60a546218241116a1c22032c0210d4a2a5a01bc787171900be3c38fe2804300dc54d80650042107402f8a9d012202c441986930e420e3c3d987d30faa1c1401783bd05224412058c41d00ca00dc54d8091152a057c27540919b5e02d43a58995152638f464b8ae30c5a0ac40f786a9011715bc565405f9062229c02f84d70fb2430a02fc8a710624314045403780ca1d2c02f8a550042024452080b1006e32dc66a8a9501ee20cc2ee4037915a2a7401b8831161635ac72440b18c9634b454e803709ad024645683d3118d0196010874b057a2a64385879b1066019454d80911482284438d8a85152631f41c786930efa1c1435e906681230244058874b00421e6c419806515360d7c1358a931c7a325c2e683a918d226f2058c70b057a2a6453b80570e3e1c645208a9306be0c5467640918e160af454c801d14ee1c7c38c8a41152602a4918821f0e0501963cd805f14aa01943e88f5b15390196456879b0e160af454c838f0c8a0194549823d0e362902032c6450dfe1a7c0c5824080bf22b40488ba3023500de04e8a9d1062102402f402180ca2a6c0108a9d006e02d43a580b1094a265409d8a1f152a20cc25f84b90faa2d7459c8a771526383c71e8133192e2b8c2e6862d06be0ac452081ef040e02fa09dc79b10661f545ae8a1d1525019601b80650806295417b82e907be008454e80a1016212940b88a95115a20cc25c8b5d14ee497c549870b0e5a29042fd81d71f5d019601b830d115a0f4c04e930310d9017e450884905d62252010c0370812129401084b9152a1e6c3448d130dbe08bc3d9830d114e290402f835f1b1a15243794021806e102441880a1016212943a584e3114e4a9c3cd8d91152a130c6898021045e0a7452083cf088900de252813b096a12e454a879b0d12287c36f8a9d0f6600dc4538065113104ee09d8a950f36129450f8a9d106200dc4538896827729dc05884c1140e04ec0b28a4106be09d20b2c69f03c212fc59c82bd153202c4252874b132a1c7c0d883611456012c7d784d508de14c40b28a9b081608045498e0f1c7a3d642e68209017e07ba100c21920dd05960eb81651525075e23e8ba3150906c615e8a990e9606c454981330d060f4c1a18203042a32bc3598a85115a1df48f041b1843208041a18b89053504ee25f8a770e963cf409d8a4100b206c41b080e31ed106c615e8a99094a12fc38f81b115363cf459c8833083a28ac0258faf09aa11bc0eb80d3036e30a42df824d047f184c71e41d794560af454d8f3d1066265406a809718260c842e686710cd2106c54e41b1857a2a6438f8f3d16720f4c0d8836114563ebc45681d70ff63bd404b8a9308fa2a120ebcb3904060cfc59680d305f606d40d5844883630f4c79e8b3910660af454c83510686025c0718203064228ac59681bd03623fb209dcb3906be026c54981330d06075a099c2bd15322a6c5498719226102c625282bd15321f6c26084bf0df612e437b86f1167229dc09980b1027629041af823b22ba2a4c38c868303ae44c454d41d796720af454c83d306a20d0c04b8203195e2a1209dca77044a09241208059057a2a6438f8195083a04ec5158f110096160c17d84d505ae3794168857f1036440c3ac413b857a2a641b081d5020a43bc09d8a930bc62a146468245099e2a6c3be857f115a2032099c2bd153229dc59c8225083a0b3c11e82ed047e0bcc52080590fde295418d8e8d06b20fd407b858314560d84071813301a6075c4e245838e3e353c788804b0556))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc7e4920314ee28ac0e78cc908521c8c16b831280ef0084533801b07ce21ec0108a67057a2a6403b83ad0756184c1f389950c961954329866f1a6610a416b882906260c14473891703de110c5a6853b0a6e2a149018a2b0dde09a4549916f152a2c5453b87191d6e14cc34284ae84d33f244c08a7680ef0f9c85d8ec4804f0ebc85e887a8037009c52a83250035009e0138a9b009f00845338995075e215c060853b1741006e00d8ca91539006e0138a9b00362a4c0108a67132a19fc41286930d2a1a6434b8a95152e02dc03b8a850b9a40945d0885910aa29541d483e511b62334475804f01aa244465c84c70b522ecc22383df1959013e15e8a9900420d141a48203043e29041b98715045e042c372825701ba255402740778d262a5434b8699104a208433f82bd0042299c41b8077145631c452a825b0b7e184c42c83a91a2d096e41b86c313c507860e78cc70cfa192c610407792ea2904508822f0dca12945878bfe804f006c549802114ce26540138a5500ee0ea481985290181075e3d784990db1030618d83e1190a0e0c1c28427084a0a8c06088d281d7209459c8335176101de6908a9c804f006c54983331539006e03b8027150a0af454c802114ce006c51581cf153a265454d85cd204a0cf442c885504d201ac4a389af0b5611f438c8f3080ef0084533801b1456073c4288077064a29541f08d79190a109c21482d301f60784663867d0123156404840778042299c00d8a2b039e01dc1d483c9084e0f8452a4077953a0af454c80770e321c3438d8a77152a29043e8849b189d01de54e81d7004e2a7444f8c87233a12dc3c992eb152e080c694401b804e2a1454e807701d6322c54d825b14aa227c00d425b80ee009c54280eb04b60084533899506360f846428427084a0e141c189f1039a03041518b3718fe234a12dc2bd15321c64386871b14ee2a541c88a4081d72a74134877d00ee009c542802114ce096c33f881910361a0c0758f1d152e184c2e68bef0eea25a452a42698efa14a43c48a9b2066321a12dca9d004e2a1403b802114ce096c418826b0b2a165c40e810b132a09a42138c49038e3c7c0fc426982160af454c802114ce265439a83e114aa09a40fc88f5078603fc1ac8233044e078c54a8a41195e171a135c02114ce40940e690a91536109c325908684b7009c0108a67150a01dc0858a9d132a3a5c40f831b021e0c7452a825b07d209a405c81cd215218a40bc867d08ee0f4424342698efa1e2c54d83c9190d096e74b84271892073405cc1f90e6623ac4b64077804e014c54d83a9153a02e403b41e1953a2a6c1d480b98c26227c4364085850602aa03bc027150a0af454c805315360ea40858a9d132a01dc04280690a523a5c23f88190b2e16bc41880dd11ce23ac223892303c20eec05c8a771896075e3be8c8681732a142d780d504b62ce45878c3f251a280c1018a411ee62a5203bc3a9150a008453383ad02ee42a452a85af0c960c9423e8831225229dc2f380770baa12d400b40858042299c0138a8500a60ea40858a9d132a021423e847703ae13e40fc81ef11d62d3413480dd01723212134ca77150a0af454c86a7132a16a4223883103c2096c59c80e3161e4a345018a41152a45ec3b5425b8bce008453384b10bb603dc64241d78042299c013805315362a741d581d6810b169c2d788190b2e0374476826305620ad435b405382162a140108a67132a37b41da83b710aa1e240fc88eb00a6169c1c485ae80a7042c0108a6710aa02145208365076a26541db878900d6251c0f7846f08fa11dc53b89af00a61d140e0825b03c2179c5c5844084b721543c484471e561d1c2d440858042299c1da8995076e1e24035894703f2233415e8a990e36013410382b2809b3ccc4d7804f0846096a013c2bd15321a9c0108a6704d62a6c042802714821c6c02680f104d20ea41d78a55064a0bac1a48a950406088c7b987f9193909a6026826b153627f442c404d8042299c1358a9b004e2904042859f132a28ac0e7833d009a2164309862d0c5607e447586ef009629dc2ef8a78809b0084533826b15360af454c80271482073c19e871b010a167c54e899507520ebc1db8a55064a0bac54a8681009a184c315885303f22cc4358892f040609a41a4890b090101360e7833d198e0abc33e81f900d6156447589471252161a013c26b1536167c15e8a990042299c4ca82d1152a1c34340804d14aa0c940138c9110aa216442f878907520edc0fc81ef00d623ac4ad894705e628ac0e78cc70dde19f44d785590996112c3e28bde85e703c4946402784d62a6c15e8a9905a22a54386804d14aa0c940108a670492021454e86130c5a18ac179846f04d216fc06a80f11456073c08c833d004d0bce15e8a9922de1e2c17942698042299c23785bf01aa03c41348097106232a451580f708d2073c08c85dd099a2fc2179c9950c5a18ac0fa8919057a2a64386804d14aa0c940108a670d0209248b786b510a6080c6608b5f13c101360108a67049226547f48ba118ba0ebc309862b0f1607d448c8cc1039e01343398a2b01e227d42df8b6714ed0b46124826b15360af454c8a9d0042299c4ca882f05a21c641758a5507c20c6c7f48e7f1f222e846f283010c560dc2175ca9d105e09ac54d86a7064a23e459a8e3d15a6258464f42d18492) (ReplayFast.packedGroup 6 0x1044258c710312071402581a31a2229b20e2c5e11a22298a0d1c1a3045e4de43db825883470104425831b07e62bda0c4c31b01f60d62097c1f10cc501ee09781888083010403d81a303b204041938e6b064e0b6c2f0807b0346076408082bf008220b41a88a6b038a1c2c6078cbb1a7a006c6059338838b01ec02082c30346016c16d80a324aa07121a8c2bf00f60764080804106ae4bcc16d81a30586016c051925506a10d5e19382db00f6068c161805b01460afc020925506ae0e1c1a88a3a870f07645e8810086af0c9c02081d9263e0402193c14105b701ec0d182c300b606a402081d9057e49541258a89147e3ae454342bf99a606041298a650cca006c0ec8d3d0201068e15f82db0346060412941a385b60afc020807b058607646ab805b0202068c9b142db857e010441a82c300b606a45448a650bca0b6c17d42bf857e1a5c95542bf905a029415f832d0bc201ec19380c90b760d5c03c81910ba50d5e19380c9071a2c6403f4327857e0cb404b80d2857f178402082bf01964c840838f36857f20b4052404180820a3e276805a830306a4039407b87f601ea09cc69b0526261c297901680f70b0c02d81a900f604e41298665064a0ef470c842f27ae275c1cf813d1972060400f8b7d01c504e60ec82c300b606a403d866514ca39cc080411f8c2a2992077c825064d01ee0778387105a3ec408f813900f605441ab407b8bc2389403d882d0d421224248846308c21c9c99b85db0baa351c6fe81050af619aa09cc11f105a3ec40778387027201fc1c6828f057e0d5e1968cf310850afe41683251c710a3e0658e390d42145c9b94139823e20b47d885e1070e0a3409c85b91aee0e24412832d08c64bfa09cc82d070e178408f813907960a3403e828f20560cb456d8646851f20b41c385e1023e04e41e5828d00fa3ec41c983a70c8d04e6146839f0746209419692ff15b6119c147411f8bc203bc1c3876323620e8c6fa807920c60482077c387105a39f409c828d023e006c1ab8825065a17841d5877d057e01fc71284890922118439380ef1f8636846ea805a857f153c15f43ab8ee62b0428b8e2500fd0e762dc8e270a9e15043b94357905a0e1c73e8139051a38e4413869b073a0d5c2f080e912610e761c3839d074204e4146819100fe0e344168e3915b10e7609c882d070e39f471c828d02a2032c1c6807e823f0a4c146811f1e9e45ac00b8573208623941ce8e3882730e1c73e882d02720e9c412928106590e9e71c815d074d04e61c38e7d105a04e419283899c72032c1d3413982720e241ccc54f0a821dda1c4c3870272418c1c44139905a16ec2df85eb02721b021c4c07f22920e1c03f88250d2a37cc32385bb0b7e17ac360438787720e1c1cd882d073238e41d5815d019605440da83891bea1ddc1dd83cd8a46428c2a085be877749b42b98b1a877320b41c38399075638e40ae8151019646846bb838d0c8d0eae4168fb0871b178472b4387905a0c9471c8387077a2b642174387905a0c9471c8fb11a3a352c56c80d303720e1c1c483ab051a0e3476743ab93ae1ddc8af90f087131f8484043878ee2275c87885410a7e16fa1abc5ef16fd0d4638881c4866b37c403f43278d421d9c0a883a48643212c52e42fb82022ae217bc50b0a0e22a2175c68312be07e42c087810a0e1f1c3ab4135883a29342fa831b190a1a3c40f80f70b26166c21c83d107aa2d8447988ed1506016409a804b039e32641d686ee826b03dc51b80ff01e2178c09a819522cd0b460fa910e857b3d240fc42b38f221a543ba8be300cf1dcc791921c80a71a8c665404f8a721b8a010cce71f5a07ba00dc021003631040108a67003611940298a2b009e21ec43c8bb90566019c54d42b38042299c0e7801b132a42f41da842905ae19b4156d13b1a81019e0108a67039e2144214842705ae20a41568917123e25041dd806702ee05ec33e911f0b0d014e0278a55064a006c43982bd0042299c0858c4100a621441e482b30c020bcc67e93d7148224dc7298d2b24da48e44dc84650e622a542f188330f4e2ba42ec42b38042299c027801b132a2a142328b8510f22ee403b82b10b5218a4337862512961c72158c2b111ce0acc06e817726c90ace05e83568563238416c8fc505c20d6a03bc81d00ed09a62d484c700ef165c1eb40538042299c00d8c41132a2a6c1348a850b9a31f43558ec72242014c42c83b5177201da134c02114ce006c6208a9b0216013c52a8325132a03c490191fd0c26152c878909505e6080c5208a1110f6216432a83b50e624fdc54a866d106602d447c8a9680ef1fcc4264053953617340298858809f01dc0108a67009e2a6c00d83e71d8e34cc7628269056209aa151c3e709a6108c47d81f505460e1a158c7b30042299c1f38995039e326c214867d07560eb417d88290afe07bc2c287a314ee1cdc4084269857a2a6400d802114ce09a47628d3300ee3b1c54283e7132a2a4c15881cf193610a41d583ad05ae20a40f7891708fe44ec180871b1a290ac600d802114ce0f9c69980771d8e09ae5dc831b069a00241eb426980ee013c54d802114ce006c1f38ec71a663b145dc8269152609ac51592010bf62902135c2bd153200845338ec50c9634cc1f38995039e326c214867d07560eb416b8829062607bc39182af1f4909a60108a67132a)) (q (ReplayFast.packedGroup 6 0x2094350850520fe04fc06583cd0b9a17f20fbc8310f9604e444e864b022a03bc03a80bf019e00cc00d82cf083a49fc30c8165174221544c28a5714b228e43c5822f1b2a48d42b2807082cb006406c41398032045405080390f96027441f883101de01d420e80bf019e00cc206928305d24adc41286a10a464a4c29e91e3102222243a484e5161e03249834115803220c407780cf0f96135c44e81150272005c0dc816509ca1d220b2c8310f96135c44e81150272005c0dc803900ea1074019816520b201f429e8b5682cb20c43e5889d131603bc01c87730eee43ac66882b9181a204209cc01901de00e403a841d019e1f2c25a85710ad61d243bb8811057226ca08ac01910621f2c26b889d007201d420e80cf022a04e4029898b0bba059441286a101922c3c99d4165807201d420e87cb0ee645240b2413990621f2c26b889d00ea107409c41658ad226ca08ac7cb09ae34c40778039017e01d420e80cf100e0454029883109ae227409cc30f0821045600c87491062135c44e83df083a00cc2728d39061e03dc2f385df03ba005c2e686410afa147499080c90822045455693a51495045628e851310b20ea40b2811481df00e43e58033105e03bc029898715fe475409c872d048227da0b0c0e31bb903be01c81610f961a6c3ba882f006603bc4bb82ed03ee01f482c90b51ded03be01c81610d3627dc2338b39195100e6019879701de00e441789830ffa14bc2af8977164500e600c80ef0efa02fc0678033003609b401c8dd5156d00e6019801b1baa2a94556803922de11bc8fe40398072297a136c0ef0efa02fc03a80cf042700cc00d82131baa4c6a109c41d042637544be8a5f154a2ab45c085f10e1a1a04119831b03fe2cc2109c019156e29747c18a3282731a6c09c40ef81de230a0ffc81f0a222bdc2cd835d120503be6fa87950d4643c4077416d8efa375209cc1390f71046e26b88891bc501d600c80bf00ea017c53740bf8f26227c05f87cb15ca21ac779903302361504875407580be033c534816d0f9601d46838a6a80eb00cc538893500ea21520d4c05d240501d6019801b06ea29c449a88310e1a0c944c4877d0f121e2c029885907521aa40bb817319ce192c3268651212219f444e8a650afe262c71c8c2b12f202dc56c816514c60d242be8203094a01d40e98bdc82db017c0b641a3955a3334552416d819e05b45358a710d3620bc01987cb003637543be877515e21e9c59c8c5f097e479c3968c15048105b65348681149e00cc00d88730636207c5348a4f126a29c44c4874b0b32166c18d870d10b20ecc1d88dd50f1207bc4ad835d046637345ee85651b8e1f1208ac1931431033e34a87cb0f221dcc28281a3006620c402f8213113e033c0b681a901420bbc851889d0c9604542f1839c822b00cc00d85cd022a17e42c98e1717422a3a0d4c7cb0f22068c34a877302da20c401984d7113a06a4851829e835320c43e5889d0f22068c34a877302da017c363416d90622bfc0298293002e135c0d440cf8f961a5441881a302da227406783971951033e41887cb02da227491787910d2a1dcc0d188d10d9e1b4c7828737019e4af20b6c7910f961a544188213113e017c3b981a30066006c3a5864b09ae199c14987b105da428c39d816d0e6e3eda0b6c5051e46204439c816d146a07165118d27144905b693f86a70c32216442a85fd198e0ad40b686751312298c2c2884c835314742b88b0f0bb9068e3c88d6c8317028c42b41898066006c54785cd1ffd050e196814280c71dd4031877281c303840694181837a06e4308941901a505267b88b9d249a1a840ae41418b4e16a406d873282030f1414289d680bb47f42a582f316be4804878915480b72aec51b8041154e2e8c17d8325240647f41e482f301e2047431a863d1b4218fc2378f7f1cde4f5c9ae92170406394c695926d003e428c35a849d031619fc7a88d6280830f243004019803205040c0801906c610744c882c30292016c3f48ded008204045f3841a8083017c00cc82d038a01041b48dd303fe0062020c05d0082212c41682c31722334c02d832903522e6a056c0330035017602e81c500310176056873d00b902b602e82c3015a0a3a02ec1c50082212c02e8a6b145e0b0c638805a80bb01740c4801a80bb01740e28041109620b401987e905862ef402d80a319f20c6c1aa8c5d2039062643885f505860a3c0d1826c80bb062402e82c3051d0ade9a58a6880bb01742f5882d177a06240dd81a3020209b471c8e3f13422b648b585bd0f2e273c3a080411096391c565864b0f664e4c8d4426d8082040400d864f1c8d06ee59c826d096206ec5a3405d838a0adc02e8018856f07141b38018831307fc1b481c503110a3e02d81a90082212c99e8da283b320942d141c585860a3a0d1d1a50b8600620c4c82d0eba006202ec82d00b90066161805b03520104425801914ca1fa46f68ba080330b0c02d80590082212c5f685a5003204046a289310c26010442583f70636062457b8a3a83130b0c02d8041056d006600c85e10082212c019801b0586323c02d81410e8601ce6938a3a803301cc00c882d172e228c3e58d5f056622542f084d705de0ba436087f71c4a37d200cc01900e701cc020884b034631c40c487170389068e12481a30282351451241a380820b7a0c4c5e1045e) (ReplayFast.packedGroup 6 0x6041098c988a3f07340e3888e8a37081428cc213171e0bea102c6a704da227c10291a701dd081605686a70b2605fc136889f0d060814174451581ae0eea289c61f17411446309886521d1141e3f2838f0aee15ac8ec835d0e424b444d944ef858e28d20ffc355046642340ff40158d12005491344ed8d121edc5b444eb876a07d2081c72b0205076634981d8847b08f4655441586361052006c71100190226411808882471d2c09144e58c5a3b320ddc5df0375064603c819080c7014c031439790660e5a271c5f50c8d136e2fa8642803f17d400f44d38bea1902263c5f50a4d13062fa852282c717d40b1401b8c1e006a25bc60b003512d6966801a82bb057400d415382a6006a257c6030035127e319801a88d318dc00d44678c76006a231c6070035112e302801a82ab055400d415b82b6006a224c6350035110628a801a887b18e400d44398cc2006a217c51f0035108e32e801a8843148400d441f8a32006a20bc61f1dc5105640e841e801b00343b54089904a0222091c6a7024510467db875281430284611440d90a24d6a0ddc06d037505663a2815881eb17d407a42c79d0a046a0c8c191058d10261ac8d0287f720cc60343dd8e722b421e9c5311bc10f3e2c9861c879b1c7c7884339867234aa1e5c547162d0f0e34f86bc877700b439943b980561c921d5c07d26b90e9e01686e883ef199c0fb439d8d4224f21cdc6931aa1051634a8144872f1a748f3413d864a04f21c9c5df08410e363498ac687132094573438786be10f21b7c36506dd0e063e8873a865718f4807411d865604721b9c79d0af10da645282fa86cf1a7c3ff43639066317a023c003008d0d7634984ee86b7435c08d43599cde0bea1abc9b703110d46304801a8653184400d4327814e125c2f68e2517d507a60f48b36861f2044406830d0291038658780e0803300647b64309803222aa0a7c019029d0bb600c897e85d3006446f42df80324cea16dc0191399023600c808c8587006461442bf8032218a15bc0191f650a7e00c8920808f0064023428f80321f9a142c019082909b600c937e84cb006420b421380324df2108c01919f907f600c837283bb00645244189803226920c0c01914dd05fe00c8ab082930064458411b80322ada08ac01914fd03f600c85f281df006454640d9803228ca067c019155502fe00c8aa2816f00643a4407584224cb2027c019156e2a34313800305f61074027864b0c9e006c03a87b3157a2484880896a80eb013c00c800305f6193c00d864b156e2a3431389a51742216419083b5064a1aec33c868b1bb22a8c622866d059e052400b896b02b623740c0404f80062e1417d40398996112a019c09704d9000e0778039017e01d43e58033003620c408a80fd064a013c0ee80031c722b645178aad039e186442c83a91c3e0d141a4867d04ca2022027c7cb007203f410280bf016e013c35092fd127902de01985cd064a2bfc418898b002e227483f864b027e046c0c4404f80321f2c01c80fd00a620c4333804f0b1a15ac69c85dd161e17ca027c7cb007203f408a8033017e190433380531062033c02783090bb212d42b880c9093e154405b404f8cce00cc05f8641022a03f44dd87cb0072014c41880cf1086013c03f80e7016f43c41929095068a387c1328810809f144c2a8857d09b605fa001c0fd064a1f2c01c805315fe20c405f80cf1c722b64109826d000616fc24e8fd90d82151414984d7002e013c44e400381fa033c3e5803900a60c944188e3915b202fc109826d01b24644077807503ba0184615867f022a26ec57f8033003621cc3a5861303fa27b444e801707be154c00185410a8e0e64027c57d073625ca001c0b7064a1074878807f212a0d1470f816702a2080c13280d3102203dc2bf835b046608d414286b5000617c40278b308007216442a83b50f12000c0fc896307861f146c04285856e19f2136c9a11a1a16f2109caff00a6177c4bc8a7913da005a09cc2331b9a36542b287c481fb09b406780bf00ea1074077811501b200cc00d813903261c3403086810492297c98d831b06aa207c3af82330b261384547891b03ba084c6d68c4901f909b606780bf00ea107407780d90066006c09c81930e1a01846ea861916de1e2c3c48ba1076e07d44a1826d14a6164c57c8c1f100509b606780bf00ea107407780d90066006c09c81930e1a01846ea878916de0edc3c5826311da07d44a1861917421a042cf81dd1446331c0e786ef132e19444d7867d0996112c18941dd822a00e4067920313ea47f42a58d6883272ab430c942082732a9452b8e2b1741036600c8033017e2adc743807501b2006408a8831007201d420e80bf0f9600cc0298aff137604e4325889d131609b453f84b5200a16341c081f70bba19042be81dd01924c84289807f21e2064a136c019006602fc55b8e87019e2a8c00d826d1b0a2a32136c019017e2adc03a8033022a3a1c3e58039106221641d483251c722b6417983491c3e0d145198265102215fc664413980321f2c05f80cf00ea2adc0198e87040a0c9408d8831113a262c55181150036216442a885f07520edc3c48139003226942a98a8d0b262be4168867483ef12d42f38d388273006417994008237331408d4115906200e405f87cb0066006c08a80a1013a20fc09c889d0c9607dc14987750eee))) (q (q (ReplayFast.packedGroup 6 0x10602082fb00be010417d80e5007e1df405240a7a3fa124459c85e323fa43fc2a584e325d6061410c80e0814b02b405f91f7023618640c08309014e05942f18831014a279c1968b0f23da32a2184d1f70236060406c8c710642279c056818101b231c41908831014a18641968097198a04461a28349043e07f201fc17f00820bec0568309007e0442184c0e5017e010417d82178efa07c61ae8693105e1c8478383810fa21b3410c8d8b04820e3c2839161102213647614041842e039402080bf03e21df44118b39049b1a4c3908e8f0d99085e0728041033602fa0f8c04101ca02fc3be835c8083010400c887309a5053643e812f8e721694066815502ba1a5c4f286cd07ba152c1a840cd8e7212dc1948467087a27942928f1500fe15a418880cc8083039405f80411b820064565832082230c240674041819e00fc02081dd10e615aa020c1dd02fe033c11788b90222033c0ee8717022a1c2c01f814d07be1074190817f10e6010407780e5017e06243be83bd064a07c410b89dd069208843f78bb31f0a04bc6d2811b061e1e142c7807f02ce05542a1909a842f0d8445d41f186420c941de804101ca02fc5c483450b324afc4888c3c829b077457b80ce82230774067803f2639010601f80e5017e1df4020811106420534067815f02af4c740ee414d97b61c8415f8dbf1e0e0864390869310660afc12690668223044402080e5017e21cc3be85810d2607ac5ed87211e0e464c15f88331c0a0a4476185ab02ae3c1c390821703e2484c03f814d0745055e41990670b8e02740ab812f0745171e383830f23a916ae19687210d260f742d28a0e8b03010407280bf02fe00642c080cf0efa16ac0ee8ed3022a2f8c2e1c837020d16ae067877d0e720afc19685a502ba21dc0b8864b07be12dc1d0849f2325169634c8d9e8b03200406742bf8d2e1244366411197460106088811b01ca02fc0bf877d00821ebc19082bf019e2f6c9ec42bfa6160602088c0e5017e21cc0bf877d10a2052408882be8ad7084c57b42898e720a22088c1eb06ba04422a8c04b135d04467838bdb0e42160201fc0e5017e00fc18c819a807f044417d817f019e05c408882fb007e1542144c21f16c6096c36a426d88ce15aa088c26d0632039405f877d011a0a2410f85a5023601045f783c9213e4bac5808cb9022201f491445a581ca02fc144821f011a02b440e877d0c321ce45b186d508de096c2d380ee85130394046803f04da02b406c8319017e1df40ee81fd0b4a046c1448381019e08bc2d58ca90b0a20dc08a87bf00961c5c65845ab8c32207440d926101dd169602083c90b470d141a18599997214f22c2c5df092e3f1c86e8e250f5e11e403e84e284db09b4077803f0632039405f877d011a25d40788041014e15fc0a491fd0b07126484a86c90b0308842c8457f81e232a412d908a84db00fc18c80e5017e05fc13682fb03360afe15f80ce8afb0064269c21310f10afe109817084db09b4056810b03122102144c83122b23472136c0e5017e046c199808c807f023407280bf0512406c1108361077a0c641a28dc106061df446a803f257e123c36681dd02fe067413682fa85131df407280bf011a0afc269857d093e11a403f82211f720a2484a85278402025a269c2bf01ca02fc0468dc103ba05fc3be84d3015a0bec29380ad05f6192c25b835104da05544f288f70d320572293c17f01ca0c6405f819b0a4d134e072857d017d09b6385872104d90afe04684d301ca02fc1de82bf0afb0c6402f819b05f6006469f42bf82fe039418f831d063202fc05682fb0336033c6e5864b0caa194c0b884b707fa0afa2bdc64f0835134e04683bd0efa134c4f7811a89a7039418f831d063202fc0bf885109a602b417d819b019e372c32a865302e20f7c1fe8bb3057f0afc65c844f13ba05722bcc50506a115de43c87bd040915ae21e807e8a7b275c487812e84db32dc067420588ca2ee418941a1813a04bc19c40e5840a0bec07280cf0d4e09b429e817f0efa05c417d8321034215461f68180834322b46ef40e58a7a03940bf82050aa218542c982fb0c9e1e0c3c081890b523ffc0b5826311fe164c2fc8fff0e9a02ec0a381a110fd1546353826d0a7a0c84072859f0efa04064198bef064a1e9c4138467087a1a7403f815d075604040718e9f0a8a0b0a2a4c4650ade21e229ec6a701ca05fc102826d0f021df429e82fb02fe27bc0c083e70a660bec0c083e70c9e194c32a864b0d4e20cc3d38549167212fc2ee80f71a9a153625f844f10661a0c71b83970e5a09040ee8c6b059e38c42cb82be8a9320cc3d381810b3e0624413869d0a8e0b0c2ee80e301a604fc25a91d5059e0c4c3ef8da68a8f20cc413869d0f4e2c3c9908e9f096e0b7c233843d2066322403f453d840a14f22a2c4390846005a29fc86b10d210f45bb453d9a5a0bea290c6291f9d0396353826d01de2e8c072451b836e058a072c6a704da03bc102877d0a36039429082fb03020c841f3817f0a6705c40674521889221bc290818d0a6612dc6da836d9066177425f836c8a6735bc17d453186a239ec00d452185f6060422485bf0a5e0c841f385208a5f14fc9ec452185da21ea072c44910de0ea40bf918f0a42036422482fb0d4e178c1958fc30b723f6424682ed01ca148c293cdcb019d148e34f92c88a43) (ReplayFast.packedGroup 6 0xa762149139084d08e641988f88437164c77c420f8f3e13620a1c295028507de11082dc83c726d453041d7913e313c3e8872d142e135c24d830b24bd06ee2b884c082df002c22c816e836f023c75341ab8c2e0aba0cac8332562176425f8523161d063620f801b030717ac0ad8abc82c716fc7ec801a82273f648838778809306340c1809f0b7d008e01190330c7a480c024408992fa10942138089039e28da044c031039e07341518a22809347dc01183c919f20ea4024838f02250126024802320660f2467c863d0752107c1a8864b10f6044a024c023079233e41d480490c1e2e3c64c8a728093008c1e490330c7a075c3d484130a520f6c1ec83a9011220cc036829d009216fc297809f091a06dc1a884b505be1514383830b15bd02264be8cf90112044e5398c99146d02269388879256a19546828425084e0734151406d90661e9a024c3370571008e04480230472012407885ed00da02b40f18da10c7a21842de848903ee1b84260932e80db0124044806d004603c41a485ed03c611246d0863f0c7a08542de811309122c3c069851b02c6175c0d589da8093078c3d78da10112065401181e30472218436e8089012e1a840248831037632a2024c02303c608e443086dd012e16cc2db80d50f5e112404486110962083c02493f509fd083e67c8b8f14e62fcc51b41e3a246008e8fb8022823b208c0dd405b815a131c2b985750fd5008e04488510046042c07885ed00da0bcc5a186cb27ae04742248da1042a16f424481d3161e2d845c7805b2515074e1ef90fb19f1047690180238112008c365811d1b4206562ef85bd09122ce410d411d804622f404441058e1a2a9a04fc01b1e0212da011c0890d96027c3098449020a49540118cf9023a26b45398ab5146e29845578cc706361944326881f0d1e166c0e98354823b16d4082c9611379008e37a85b7089203cc195807f0bbe0c9408e80230fea084404b874509620e4c2c684c7002e11b46fb88210ba9027e0798be110dd02268fb83411b42027c3d087af0c7a18fc224808901e2181c02c811323fa178c8838fd9093a45040f18b43020a208c6364113864a37cc14683ab067249b400f84c10c1502261a0809f022618fc3d78da10892184c319821b19f20c6459c81e3013a06540448b8f12fa2a0c5398a37155e29846638cc90ebe1934391831281132ce43e484bf0111044e1a0809f1b421e8436e8097089e16cc06a87af0892184c1768611041e33e40898b8f0c69078e3508abd1cc6453428e8287002d027e8fb809e826b103c00f409f86821ebc31e863f1b421124176809f01e2181c8fe846f093a118467c812d171e26b45398ab5154e298494586831cc204d40f1924e88c30c9484a860907550ae64b08826813f0d043d7863d1b42027c2d885b7093a086c230882316a1027e1a087af0c7a368422482ed057218cc67c821b1672027c299421b8692085410d409f8612131c04f85731aa518ce3d7863d1b42047431942b985da0d0422487af1b4216cc15c8cf9041e14ce29992b514e5083e02b883312c22d4425f8b39012e0854108872d041d0ae606a834105da11243d780570c26047415c8097089e044c93886359ebe29ca089c97d0c9e194432688b314e62a9c51b8aaf039e3324089811901f2132c0e98d948437086c1a44633864a425410dc21b05bd0ae61928961104e1bd46d0811d0572008c04b82110e5a09cc37e86f9185e11b230ec325212a0bcc4644341a24647dc1a045b58c9e4c22169c2d305d613844f882270f020dc4180453392fa0e3c5538a371506298455a8aaf1af21c6418d85b5233613b41198b4b09c20c121c7ccf9171d0d0617686cb10da21bc3be834117c21ea43fe87ed08de3f6424e83630c3a0e3c67c9309171e14ca1c7c36d071d1876553916f155d0db63279270868316fc0798be083af40cc3d6849903ae0d02176c18123ee0bec176861d24050bb68fb82fb05da1e4c0c080d906da187669e84488c231e4c36e823910ca368419289bb0422008c16f436d97de21bc19083a919350bb617691f705f50bb617684491a7a0602176c61103021b2c90183ed02fe21ec69e817105da12dc067888516c23f641b685be8c23302c0c0460f971e28da305cabd22d918260d0801e8c0f0f644d5460580e2180e328831287d30fa44f94601885e0d4217fc22f0e2e42bc8f9825704aa132c17f851f0cf917f639c888c8a1b028c63e42718eb61d643dd850c84df09bc138874500ad17ee59c919f012d17d641286a30d422b3a2f9c41f0ef106de00d8351036e35622f7c063159917ae0aa85e11cca05722f2cc430ee5178621086a10ee5173618a872d0b8f20cc77b88051d6225222d5c69f1aa9160641286a102ba0e922b5cdcd0ec21b9a2b4c9870d36014c3b9842f0842107c14880172326050a241c69b0fba120a299c64b06a1136626c877283a30b244ac82d90c4e31f415a813b0f1a3fa40e8913a8a4b399428388210d42235a283c7732292136620f807e890710bc3b943e18d26381208bc64f0c32045a0eac41f06a106ce08281d51b3606cc21c81be871f055400d430f85220e82184c69d0ea10c1e0bf853305f50ae615c8307133d09960bf80cf07c205c417d416582ca05ae59c819a82cb1c844df40e584ca0772070c46f16b502962c985f91ffe142c241816b1219)) (q (ReplayFast.packedGroup 6 0x24400a80cd000902f63d1872116b6066c41983e11ac202f2066ccf90d221a2440d867f0f462d8c9ab8bb90f7a1d540b28a6b133a390452c8465069a077c9aa40c18122206400a80050f462fbc3098467087a16a40fb807e812300540608091000a033453987a30a8a03fc530928b1af2321439c821f16ca17f4185822501ee09cc154805709e6137c2ed40ff864a0f245f7844b121d033600287a301a229849458cf906361ce45b1821f0b4a033434b813f019627ac1c240d1800a1e8c19283c917de04bc3098467087a01fc110909f068630fc0fe846f12221b4a060c091018229ac3da9357000a1e8c0a682311475030604892710122001400a87a30caa194c1f68c61021e21e42a48577133a1ef448b80c1103a11341eb9183039e0a72060c7bd133a043c32a8653072a207c1e8831b1a0a2fbc3098467087a16a42d3847500fe11c406e82a1184902460488004817b3bd40f986930f460d441948467087a03441ee824c81231e8c390835d194a066a01fc83316b900560118a9114ca00141f692ed10f21c843d9819b06c62ce2002c0050a32001417d857d000a008c15b817f007e0bec0c0810106422e14325802301de01b441980bf002a040c08a8285048a390c35b81dd0e16080c1b28091097e0d8c7d485dc81232ce40718346802b0bec32a86530c96008c077806d017e0b0c07b8547110a2ce4194854d0a0a41f2002c023000a2a445538ab50d0600542c986151b3a086c40f85a70b5211dc05e8a73175e18542c980912152331c2fc83410ce9024605e8aa714e619340608aaf0e1a035454189ad01ba12840488a4d0382073c51b83650b1103065538a7301fe0d6406e80c081ff2a0c4d68391146e001c0e78945135d03760e68177135e10ac213894105aa0b62060ca83135a02440e78103146d0246341867d05a200ee3c18c570d6500560118005152229cc01d90a9154e2ad44d68091155e1c3463f801514c237fc67c8e610be208cc179401595222a9c3868c7f21521a0c4d6885106ea03042768c4b08b61e0c17684f90172005428f40c186ea2a44553870d18fe42a434189ad0182071c0e78a37024e293409491f303de0b6447189330f6e003436f82810aba2c4a060c37515222a9c3868c7f21521a0c4d688510cf6116405c8cdf05a1024601d8023000a2a9c53980910e160d6438c8a83020212e41c88a61190a398407b8225058610e46554091952242a45538ab50d0626b463f810114c2024451b81031506220c6578c4b0efa1e0c0f78263178623b40608597088e03740f28fdf0b5d030640f832312d902460808a6115222ad45538c7f215226b40e78cc70c2602442ca85970b42493c7218c5709521df40f7868d10de2f0c1d481e481232ad4553868307c6207a01dc005156a11240118a91154e2abc3868c7f14e626b401d8597012229840bc8c850182069c07f87df11e505e60028ab50892008c539803b0122298440e8a91154e2abc3868c7f0d0626b40e7845902f229348f982ed0c520eb40e480db0cfa10ac213817d049e0944243837f03da1132176c5970b2a07bc2548933088e2ccc0064179804600145398ab5154e1124557870d039e00ec0488a9118fe09245308a73135a33e48cd80c1053a1f7c48c4091903a2a9c557868300462a4453989ad012228dc0938409149a158c57b822f07d2074c226827b040e07b2093c32507920d9494691bb068603b421e837a81230dd45488851154e2abc38681cf08b231fc4d6919b012202e40fa824915ee11ac2044091839e18a406d867d1586024205cc4f904be47c201dc33715222ad45538683103e2abc3868c7f0c9626b4087839523360c6c530845b150600ec51b83cf0bce102452684a50ac604a42eb82ed0172147c5f7862902f2144433e846f024e36da01dc70d0d06073c01d84598f06315c598403b85da00ec0a042098d061e0c1044449804600145488aa7156a1a0c087883314e6192c0118a91135a04045308cf9190a03dc0d385dd0586382c252810b1506133c07f872311e50f8e18d810114c10f3e1b2851123750d06284858701ba23bc4a3432b8b520f8c7ff400588920cac01182e3068229945368a69023e0f3c6ce86751d8e0012224c449065649c2224c32b00460404723420984121aca1a0cb850657193c01186530caa0d0492a832b131229945368a6914d61ed43868d7d256a103e280940486570d04011885107760cac5e843d9811e147c48e829c865749542598f8f10ea1954329832b15521f0418985f108860f6408582b104d10f662f886530caa0b244a3808f12ae28c478482af135e1e3c59e432b90ea195432987bd0ade0c4c473891706550eee1258bd0868319543258341004604045278cf906aa2b2a1a0c6550c960d04011810114ae4c4c1aa8ffc86832f4432a86530c9621d41dd432b86561c6c14e81cd039e19bc1a043bb804604041dd835514b50eee3de83130ade008c1dd87b306aa1a0c419898506561c2c38c836314a22ce42a38e0a8777294c1aaccd504d603dc08582c28683043c06e82688657250463f8339088607bc195851f0b0e109c23e8eac86731e0c84686b2820301b408083c917c2055456b4337a33a2b941364331887a0752195c51f088619f2179c44703dd0bb63be8be10d62059c1dd42dda6ae0cc41aa42b98e5a0bd2151c5931bfd) (ReplayFast.packedGroup 6 0x2a9c5488ab5054629820e6c64f171e34b40e68b41130a02ea097c0050d4a22b4097419983322a9a0ebc6530f7621da0e9d255058902ee32788770f760b8c30a85931d763ffc2fc8ec7072a02ec28588c4839b34b452d41c1974600120dfc05f000906f65e0898d0585067e69686550239066676e8a5682fb0014456853f0f562f841368c1682571514095414d8b261854822414592c2380a099c613096d04ae30084b702b6005a08ecd2d15960fdc3258354820304740a540eb99aa03e41a640d18e2629d2011c651033219da008c0c901a10016008812b019e001405681010642008c07780eb0c2a164c0c089cb0b4e077423787a30bf904ae002813301d7004405f80eb019e1a0400280ad004603bc2c9810105d103ae0028003002202fc01180ef000a010415b889f0fc62b2462781bd03ae02cc0ee88af19de0452064c64d0c0502f619281fd0b45016e44280c9075648a2008c0050006053402d8005106202b40088593025602f42d385a908de03540a2889f1a4232543d187e30bfa0f6c81980eb0796209c39b86bf0d2e130c1a381fd161e034c28d85dc829b001419980bc80b70044095805b017904ce3d181f080b704cc0028831015a164c2d3846f03362ce4184805b0f5a1504075886e828b27745bd90dc8023001405e802314ca0514544889f0f4604040088a530bfa4c8a0a2c005004629940998a531af208941c041338d2600141928b348257001405e8613192902f60028003000a02b4011889f025e02f45ea8a5714d22a1c2c9831b103e49546bc882f0fa2089413386eb253902f6002889f025e467430980ad004602f45458a5b0b262be418d8a7d103e19fc21d9254817b00140568683113e4674309812b0b2602f46358a4e817b001405680bd054602b205ec59315f21a0c4c280bd0b5104be8ce83c9064a2de45f092eb030a14f2095c005015a1a0c44f887300462644532810114a64cf46bc831b02f2089440f8133067204bc3be878110d607e41d4812b09c104ce38c870d14ea22bc544412f8d06207c2cd83390d6627c417b81ff10261d5c17082ea820304cc00240cd8a42145205ec395021e207c10d85a7024e11dc4a283d5135e23b493140158c2a004e32785931d8e13ec05e85a70bf20b8c32b84530a1d001600280cd09a200543c9874b004604045398a91149a164c30a85a7175e11bc0098b5b1f6e080c557870b0e6e08bc541825704aa132426682fd0dce061c33a4101802a008c097810114ca047c527859307920c94822412f802a47945c741019a7a0052070c31308a20f42066c015000a008c06680dd15222a9c2c9861506362be440f8a830d02217455740dd8c9e0372066c0150a3200540f18015000a1e4c01183c917de0c9430980cd01c229cc5488593198e16a451b80d5213e4a349eb83a51ca606141cc84da81c3033400a802301bb02442749314819b00143c98bef0c260c941e480150e96008c42880cd135a29cc5488aa70b26193432885a70b522be411c847f01aa2abc84f834501ba080c6a486e30be244f40e981cf27ae0d9451b40cd8c9e00560118005002a0334070403f8f9200fa070c6950f2625bc0a287371c76107c95e93d91e1a0402066c0050f2605f400287930306463c49580cd01c22eec1498581250503868c783a3051a040443740cd8f26060c8c7814d06520a342108c72802b033417d821310f6033417d800501c20c8405f8015019e084c01180ef030206243c9864b0ca6195419893d90c26119c03f82a102f204bc3e08d32825f0b640f7847f025e169a0c3c567139105f621e818c829b0cc425b810188ce01fa066c0050e96008c42880cd135a29cc5488aa706d2005455780e119f229842f88e61139608cc0bc81011d2e05320bcc1cd075a109a0a6c3b90dc63522080c681088e1a344a98d490d6a11fc3c740cd800a008c00a80e1019a33e4080898914d2293c5358681063621ec40f86530caa04be2808ebc8253194c32a83d8820300140708e470046005400280e1019a33e43a5810102524d5c3c9864b06360cc49ec846700fe0a84097413f801a081c657412f8caa194c6b282d9122e2bdc1808429039e09aa094ca57130a1a049ee887b0ca6195410285f1060a110c093881f0a02318a093c81d213a001a080ca5906362b72066ca6515120fb452993b51a5a272c1fc81690ace09ac16c80cc81c31e4c0c183c917de275c233843d27c5005600287930f921a6c24190510bc21dd420f8b3920664f6423384af08c6083c283828b05760a1c2098349002e038c0648187037d001600a8519000902f6312819e800b005417d8181000a134c5c280190c9602f2068c5930655005600a80050f46008c068838f15222ad453085930c2a0c6c5a58aaf01c2169a07fc83305b9034600a80d1156a34f453640d1800a00543d186a7004603fc4d68a731522164c0688615072a2abc2d385a90d122d2c23780d5021e0c641e48bef0bfa427c29e8185149a080c09f84db0bfe14a4285850905fe0e9a07fc015004602441b680d18b2600143d18b5b08de314a048cd3d14c9005600a8a6d156a37440488a5b26ae2ee4232831b1b8e09ac16c81b715ee03360e780c1922e0a72048c01500462a2c00287a301a203fc2a2401581221a2440d8819000a030467c8015155e1c8441980bd08721c1c13340158182)))) (q (q (q (ReplayFast.packedGroup 6 0x416082884082730d341198ebc8203426c4f4909080cb10740048101153e2a9c52b89991ffa2a1c93783f91b5e328418d8ebd19aa1ed442c81d10a020192080c00902022abc54889ad14c21a043868c8d1fd2311418d8cbd00d607bc0a7881f12ca04e422341018012040452c8a89201a189c7f48daf188a3c9c18d847c82030024340870d06ae32f41f88100822f0ebc5d091210c5e40347628d33087e270421241058b26187c848868701ae0502080ca5914a60cac52b922118fa328442c8c9102763b1c16c40c7820a2aba004c089001245ec0308101018e29645308a3914ae195c50d8daf03be205a080d17b00c2040408b8aaf12f629342048681063631147f48a1b129a2bdc0fa81218aca174208bd17b00c2045c54f8fa71485045e806842b010e31147f481690636268c329888e820345ec0308a5914c228e452b90f927ba08bc50d8c451b5e328491a881705b21ecc0b3862d128237d442c85e107520edc0b981771672293c9348a23182626ba044c2f705c60aec17082c506121c34340831b27ba2e3c43c8bb902e205a475e8cd5011e0b0413583bf122623fc22a80ab1ff21ad2004c249001211241d78b6f075e107467c8ba10c26480c62e853b01110026233843d0012031c0cc870d022e2aba063c0c71dba2a9a063c06116de0ec41d980c7155e1a0418d8c45225a053c40f81f904be13844b18138818f0a043278086801300242ab80858202006e24f900e80130d7c1248009010a2084411814b00fa127c20f846303aa006c99b85c50241002603080a324aa38f40049311154d002642b83b10766167c22586b10d663adc18c8455077207bc40f800911b10216030835f0492167c3a58085155e25ec340831b188a3fa465e881f04c607e412f81ef0b3a241c489820b16621ad43be845504de23641d480c71b5102163a5806108e22a7c1fc8ca102d20c6c75e8cd507ee0c4c1198f9111f6241404244718e96403423883a9076617d4413831908ea021c62281690ca611f64d18c2488eb403483589f888e3403442c88570a763fa41f8825f010e258c329831b13461f0c565438781e2480c234849f070d119e5278a59130a298452b86810e1a32f45fb8daf102e059c31688591c7a0ea46fa81df04df0d7c2fa826f104614b40a5841f228109be1af85f5062a209c71f8b390ac210848a086c504dd118e24f854503a9008633682d900411186553845b8c3215ea225d13115522ad465e83f0889329644c28a6102ea295a21eca6b131229a45278a730e1a10ae80683f08837192c1e74031806225c220bcebf082d104e317898e880311741e74023a33613b401143f19fd205a44fc418f8e6e177c08384971f92063c281858f07310fbe5f58dfb00fd0f8e26b91d8859b012c16643dd8a720ed442643db947608c453643d994b21c4c52843d790aa21641d983f908b90f5634483cf90aa1d5c309857887770eec53243cb947e08c454543c98e2a1c4c51e43c19f4e0b0a1d6c11b074f01046ea430f8f920912186c8db03de188442a42f985ca185405d8012832320cc50985450321045e30c864f022e000420d41919c0a0a4400b815b065212dc0c8854105a90a2e0be82f90782464c283841f0f9e0a2a17cc2f9061e0c342a2432d8462288217cc17d061e24ac21185450ac20a443e782f8861f05f41948421085e0cb418743a588d201fa166c619059a3752141c233050500be01780b503e9008e6ea86190046274219ac469093e01fa15cd1490669086e3e4869b130e1dcc10d8f23057108162b78e0905b1029e18a872d0409001600280a6874700142774399800a138a027c005009d064e0028192871f001498d41a3800a068a07ac00501e9048e0028122858f0014163437f800a36b21bdc0051c410a7e002829e86db00144484369800a381a1adc00517910d560028dbc868300149c54337800a33da199c00518ed0cc600292b2865f001494d432b800a4b12191c00524fd0c2e002926a8613001498c4301800a4b9a17fc00506b50bf60028b8085ef00144d442f5800a2aca0a4c0050291046e002811a85e7001453842e9800a28d2172c005151d0b8e0028aac85c3001455d42dd800a2a0216ac0050c910b160028aa48587001452542bb800a297a15bc78b141508d643b88550bee1d5a0a7cdc7046a053a154c49f0f2a0632151c17d0742243c1488545085e0ca2145c545065105d63868c5920ba1a0465e817500620fc4890828786e20a720bac70d0d022fdc62c89f9011e0edc48e817510b10a1632c83ff10f50a0614083b30b810a06806870d0d022fdc40b827387ee0cba136c5ad113607ba133c1ef05ee238c4434257815a000c06f425587ee100443d425189c2207a10dc21b1019093e1f78efa849b1df4051869b0f921dd43b982450e563c8c61c82f4848b1dd432f880f05ca0c5a11ec4690255020639689bd162a12e45b08081047a151211bc4210ef5086e7918772841f21744de85df16c238f474f8fd0840b1df42e380a283ef00147108b8e83e700146ea8aa483cb2e942b78ecb1055078e0fa86a912120c6c1fb8ebd134627c411b41df8c9e339a0e6c72d105e1f44453831524be20542b6889283831f242b441bf90ba1432012c77d0049060e05188ce82fb05546fa8182825f1c6453a4005838206fc0028f85000a04bc352817d039a) (ReplayFast.packedGroup 6 0x20cc34d806d0eea259c440839681f3027c00440a58f921a6c04c85e4813f20cc3e4869b1c7e259c1cb836308421cb44408b2281131a4c968405d82a6027a017c009005e02b40018dd50efa07c4051403183fa0e32017c02f006200243958833097221745db86931f461c143d9822526ae39845304031805e002400e872b106612e442e80310d263e8c50483e1187a1c147fd906723660f0c3f687f1037900c60048e3d01460d6c1958cd5006203ec08e403198fa28a2017c009004707ac1074009801200c401183228013008c01882f305c60024017837f00ba087c39c808900ae0e3c37682fc81131ce400182f5057602b418d81e900e735ec172405d804600bc018837f05d20924179800900060bd417180ad058a1c340d5845905760bdc1c7919b02f20a1a017c023001202b41b2802f043e1ce44ba87290da20b942378c54805f008c01882f305c6002400182f50d120aec17b80ad058a1c3401782dd01ea480c8fe805d08de0c64927838f03fd00be4fa82e50b26068a011c02300620024056802f07b218640c98ba1086900be004803101f2008c3858089015a02940178072814b02b40f481c5026e1df40ea40738012064c056402f8e2a01cc51c402381f200c40448009000602b40c9802f12fa00240568193014a186442c8ba11fd236240118a62814b293c52d8a511baa466c05a87870c322dbc27688470c0900be3538003015a131439b81e9026e25f43be817703aa07ec0c3861f0b2616a4776909b1742169c15a8d89147614e401791f3019202920fdc137149e296c51c832b14a6409466380b50f0e47cc0fa80c883ab02b42fe846f03aa34bc86a41d58656364c52941879a4e299207cc08900620024056810b000a186407c8ba1131221045324177908228a2090c4ed23e60b32011c31b004504365a4884081f326144208a52812b215462e811e81130024001800900cf037c056403180be0022013ca57197a1aa2004c02705c200c4004832309a20cc49ab4027812a00c4013938f14c1009e0188095004e019c38a8089147e28ec9c48a38811300c40a48009026e4d5c3be80f880cf00c400480950292009c67c813726ae05c43be87b3011203e40ea862710b2362434a80670ee903e63d984d10e72409c5b285fd1a0a203434b924704a902260188009012a052401393570f6604dc3be8cf902e21cdc04481d50c4e21646c4869504890226018802700121a9c268873f026e25f407c808914da299431383d681f3293c52d8a531aca409422e408987ce022204ac031001202545578a6114e633e418d8c7115ee28dc4ba8a4c812b00c40138cf902920024353817110f21ecc1598d0509660224536402794b229ac95c8026806300c417082bb05c600240af83c080d30b941708801002900c60188a61155e0024353815f149a0434018800900d22984557815f149a08bc18d841d022e01540c78af707e60fd407c809480d300c45308aaf00121a9c0af8a4d00d2043207cca83155e29341178715135a28dc16d83cd01f2012c15584f50ad615942ad84d4821b2a44117831b0e2a26b41ad8af710b221541f983f507660ec4086884d0a6a14e433a85a7030e375a086c02f1a2604846be406982be2abc526831b15ee0fcc1fa8aaf149a1c54117841d022e009451b8a8305b60f3402582ab224e13d2018c17700d21c2c01880090d4e057c0ef801d03d207544be8fe719aa03dc0fd816918fa189c42c820b034a14e41568a31021a16ba105c3b103de022c42641fb8d2a1e441b98fb7187a1b3c245838902720864073815301a507a62e18e9883bf0f2453d871f148901a6034817782ee00c20eaca891682202a0bbc41d02ee000422d417784e60752043c07f05aa0dcc78684b709ba13c4974406980d200c40bb899d1512021c7f4816918fa194c18d8acb13460b6446d81b682ef0024018815f03be25f41fc8fe902ed077e018810b02d207561fb826b159505de0b48ca1062623ec482802f1f4e05da0ccc737092a30f42c78fb70cfe13f42528cf482732fac8d9807f05aa08841b992d10daa20940fd809e80d304e4034414f9f92153c2c241398012045c20e897d08b501a6018806902d23fa4043865306360fdc56589a31f2206dc05a8c2480d300240188117004a25f42cf841d0d4e057c09c814f07f23fa40b48ca106260b6447d88e911e22414496802f122e05dc0258fe10dde08a40cc8069076212143398858833308347f84177a0423de418d83f71d7a0e2c7c88282829f3e9c51e4031801200c452c871502be28e2018c0090062294c1958c7d10b23b1c52c8ca1083a057c51c823102764f7416c40318012261420e845b14b2328408b8a23083a0094528803110f221ec3e0865502be0b6451c89170263012c1178fe08063045c0188a22822f0d842f1813080632964650841d02be28e402580311f82041e1178258804b125c7e481070036009425140899742022462e8171189214ec426408987ce4482032c49f083e14c456a8346801302240328cf900122a9c5348a57075e29a485e9314801302240328cf90012045c5578a9114c229cc340870d075e0c6c84d9121021e32f464b8383070a07a474641178112019467c8009029e05dc4ce8a6b022e2a220bbc08900ca053c38680610855053e67c8a59130a293c386844914364e94890906913f1)) (q (ReplayFast.packedGroup 6 0x67614a892b0d4643c43ca85f282c300240be801d035a0d941928045121e2ecc5dd8419035e0ca40dc842102c1063600e81ad049229944c88a8702ea0e445444179a4de1c341804177801243c42c7800902fa1e5420f880d1b9e0ca2022c009075243c442c840d0f2a184c0c6401d801206740bb800926920b941b08325077a0d1406a8ebb00120ef4192804509ce00741b092bf068a2354071848f0f4a2d6c0ef817705c204dc197417786c2002419283bd068a03549a4841d021605e40bb9091132105e60228009077a0c94273801d06c24afc1a288d501c6123c3d28b5b00fa0d0c181934902161104413846d094a04dc2e784bb03420d4414880170c261fbc167827b001204dc0ef8325077a0d1406a834304061a9c20e817910b216bc87485a9005a20640c9819f136242bc526419f90323b1c793831303a2113450f81ed044e29120c9ca83147a29ec1188a7c82f3002451f8a91151208c409b8a8a8247164c00483bd064a4114023404580124d241b0804502f20b0c16282ff05ca00741b482dd05ca00241de80f5029e0bd40918c7f04060d2c06a845f0b5e16542cb8629095105e60048045033a4d24085801d025a107400483750126053c5fa8177908205ae22d8a908127028c71e840d107649bc9d0817b164a1a0c65e88b70d510116004934906c20ef4085804504a605b40b582f705c20b1416e83690e3203d46d7813705ea075c7218c7f02461e0c102820303de0d2c314809282db0c541de8b93080e229c9a0416b8012094c286810d029f002409bc3bd064a0a8a092ca890e1a2a1a08bc5a7005a210207fd12f10ad03ae0a7801a81571f4c2c5881081431c1c71b409b847609d2021c7730eea091420f842f0086487202cc059022e178c87f91fd229e06cc309849f1fb2441c03f8e3d157a274a04ac061155e2a9c1ad888315221a0465e810f0b5e4f1c15e403f9672108441283151cbe08dc3b989d3024a0bbc3ca86f30ffa09da019c7371b8500c62c687cd102100be16c813a804f0d7c04d40098012009c017803100661a4c41783810e42089470282fd01420cdc61983e2806700240188693087600ba018c02705760024017831b058a02b443982f70dae000c17a835500620b7438c881f00660b0c104805f05e60bf41c7822b044e13840bc82ea806702b4001835505760c6c40f859305ca0bd43e882c510e60bdc36b872d053607341b182f305fa00cc1c783390bc605e4169837f085100c60018355103e1f44056859305ca434c4d3805f00623d42017c02705c200bc1848b8e805f009c004802f007e0bd417082bb06120c6c07f831b05ee02a404a82c305ca2ee456589a320d63af466a82c10626089c47f844d01561d5440f40d3937a040c0408030805f009c15d8009005e067c17040138b26193c30a9119002500be01382e10576002401782dd06122e3c06982e1058a2ee443c82f702d2027c17a83551e061ef423d847305920c4c49f827104fe03ac1e840d3804e0b8415d80090dae05a4184831b15962b8466a8bb913461d3c2e480aa805f009c15d800905c22b1469640278012009c0178217005e03166ea80ac805f031401780d3026d00be013802f00121c8404480d30d261df41ae815382922bcc2c840c582a6375400480270e421df406241538012009c3908089007e2f6c03f80f308d216fc248805d0432277488a8f06820b293438f8a82814302a43908693105e229c05040d3801200bc013872101a62efc01ec0a90e421a4c1fd803c81f321644f485ae81531c84349835d0e5e087c0548c1d17d502861c080a10481034e004802717b646cc390808900fe03cc4ee839b0d26034c3be88550c2616fc7ce8491241e419a069c721018b0afc0b5409597b646cc390808900fe03cc4ee839b0d2611a42df85bb09222ce40a980d30b9600f201fc72101121e644bb803e804f009c07c80ac804f009c04a80a3005e03140828c5d023b298c38c8a68818b009c04a80a310aa20ec42b8d89018a009c04a80a310ae215462e816d14e503165308a4f14ae4d5c72393f90c561ef43364027801200bc04a80c502ee10740968027001e028c42b83b1076620ec1ad926f023a0cca0bbc0c5012a00bc0bb81879c7a49bc38c93a082ef002412480c5083a0254051802f0dae009c42b83b30762028c42b883b10aa0ccc1ad926f2742390c23d81e2818b031407cc09501bd031620e8095014600bc71e88570c2605ec90180f9025a009c0b68aa71506211455a8a371c9e2b8c341831b08de14dc239881f0b7e12a406a80c5239505b61d88095014620ec0bd80090dae2b840b68ffd1b5e1eec3de862b198505b61d8817b023b1a0c75b808b82d2022c0f74027814620ec71e885702f6296c52b86831d6e009a07cc02f00ae0254004835f0e5a0c549128279044a080c07c8aa715063b2455a40f9812a00bc07c8ebd020b294438c8a5681f33af452d8ae314ad02560b6800301f200bc08e8177012a29cc2898a90812b03e40b6802f023a05dc04a874b00121b5c0c39297174240344c4810514c9061e139861f023e214c9da83e71d8a10942b382d7036d05de5288a53170e295a08ec16d01f2002401781770f9237543be811c82ef20cc00187c90d361cb4702855f0b560d8c0a4925f1672025c130825d068d05b607c816d00121f2401785cd023b) (ReplayFast.packedGroup 6 0x91c1ce84b10522015c2228e3b04ed01c605180438012001419289bb055205f4878814b00fe0e84079846921cd00be19289bb055205f4878807f121e08f200ec1e70771004607888331f8623e411f400f87560cd40b14005802200740048325001e038c161800500060bd417980ad0afe0b942c98615072a364c5d7801303360b8a009c2f70e2a01cc344919b045e253418f86e50f6e0382008c005001e02b400882171ba90046004800f000a0c942bf80e3015a042c008810d0129004600280ad0012003c192857f0c32007400180e30216215442c82b5022e29944c88a3f24ea2a2c1db80b503ea2a248f9894d0f6e1812007c00f000a000c1aa800905ea0b14056832500220b8c08182dd0aaa03d2008c01d05e60bdc00483750e1a466c00982e50b26185408785a7103e0e545d78477024e0f4447e801080270074004832501e206a47e1908b058611bc2a593831ee5003e12b8005800a00740c58009064a003c071801d0026055401786930e4202240a9402f80120c9400780e3003a0014161801305ba1c7c0aa814905c20dec19788790d2a1ecc0214005803a0024192800f01c6024400286930e4202240a9877d1baa0552002c02f001e26b40858071108200145484071805e26b45578091150600740048325001e038c0828a4d045e0524539815502662a441ad902510aa21641d482b500ee2ad405a91f309da0f9468981f500e20c4c253846b034e001c1a9407782920c9434a817d09ee010c04185450ede0ca2017c02f001e001400e8076805f02440048325001e038c00e802f0d261c84968815302ab1e445f583c702aa03b44ee8ad6805f00740048325001e038c04886a702160524099802f177221e43d9819504964ad497984b31f12409463e846511821fcc42682b1082506563c88695008500be41c818d07da00241ba8a3b046231f43138ec71e4e0ff40178858831b0fb4532413380120c94071801d01e247f4901858308d22faa071c365043e1ca490a4095947e1c545444091801e007400483270216004c099800f064e002400e801300ef186408581170121004e0a4836f064a004c3c88695033a05f4019804301c6264c55e4013864a004c34b86991222057460240138e6e30f496890f100fe055407689dd2451003e00782c50026025417282dd05c20074179810b08ca0dec5dc8879056201dc22f4095801e004c172801d058a0b8417982f7021600241ba846506f62ee443c82b104d2040c314871d0c4a0c042f884f88027003c04a80f1003a004c17082ff00120dec5c7887910f61ecc32591fd2406178c0ca8fd908d2127c1978b270a4a43c430e40958012025400e800f031707dc17040b795122e940d740798c3e047c3108991147e2a1c5448a1b045a09b2026ca3f0e362a1a007c01d021600240a48079001e013430c8dd5022e1df4051818b1521013603c801d0292002402689fd10aa38f43be821a809b004c03c80b7003a0524004832513fa21641d48b4327ae0e7c4cf8e5324da2762007c01300f204b400e8149031a0134097819f049a003c2068b2502c30584937404d803a042c5538a4d009a29ca0c6c00901e2480c3098469093e38f403f817d075501e6009801d021600240c68aa706b22934539804d00f20252026cc45135a0d6c548836d10be216481282b703de232c4a1804d0d5e081c22385a6831b00740a48013031a06b40d9872b1baa1df4051869b061d06ce00e810b22f601844208090835f0edc4fc41ad801201e60788fc323fa184c2498e3d21e20e6484a8079030a24ac111418d803a05240098009012a04bc126872b10ae05dc42a926f164a058438d8c7d147d0586341885502f600241ba86b91c863adc65e806b04be1aa449f891307da2e145e8904113e21ef4443412fa2f604bc0cf850c825f01845328a3f150e2a24232822d143631140d789f8812b03c42f68c5b0b7a11a424f848900fe425410a815d0755004e00982e1012a00740fb409383ca0c32009c09506ca042c00483250026186442c8117075240ec5484013825e02540b08093015e004c63e4093825e02540b08619003a0524124810b0012375404981170efa062e10d81b282c300740048325035104be04a801d021606b40978133935a2104548412f8c32042c0c681178b26045a04ac095058a0b8400e82f305ee042c004832506ea04bc16e846506f621e45dc82b103520b9441e82690a76312431484f90e3904be170801d05e6002408581ad05ca0dec5c28daf10f22ee41c8864b05620cc4134817d026502be0978a86812b092400e810b02c2062c0db8883154e2a445398a830e320c2c0578047076e02520dbc19f030e024e051800906ea215c0498e3d076e0ed4937833307da27c43418ae31d6e0ee20cfc009008a06760be819c808b00240be8325008a275c4878bb307be2eec20c8879065206e43d9819e83170d94004832520760ea487882a9031506ce2ab806114ca2a1c53a88bf15124fe46228cfb08ca316440b81af8cda13920b0c009003a042c26281ad02c226b4553835b152229cc1b6902510be216471e8789056e07e41d4817d11e6250c0938bb3135e3cac1ef81c70b2e3b920d1c1791c7905de004817d033a00240be832502ee275c4878bb31776106419481b90ede067e3b884210ed224542834161831a1434004817d02c2))) (q (q (ReplayFast.packedGroup 6 0x1c41798079105e1f441bf8ca9006a05143d3869d05be092401d80810c96319c44e91d507be177421383a900b5020617b89c71f5a02e203cc00b00c2062c038c0610056002c006835505ea00246e2802d0586002c17082c5000a0ba417b8d3f0c9e2e3c0eb89c704121ef41ff8305086e1054103825080c300ac006801a8057002c006835505ea0b14002800905c600ac03082f300e220c41bf807908b20b0c0fe822f129a36543d987b7094a2bfc040864b0bba04247ea8e8a8103001400582e9058a06ac17b800906ea271c0fa84f907d2326203cc00b00120034015806100e20b8c17a800505d20bcc8cd8249058a0bdc1ba837f035620c422c80b90c36271c32586510c9a0b6448b8941053a26bc1ef81e1113a1ecc1a0407180160bcc170833117a1018602f802b00160034170802f866234fa015c00b001a02b4170833100562f44179402b8016003405682e106620b8c162802b264e0b0a015c009077a002c00680ad05c20cc4192835f0596052c1a2849f012e11045d48350801b00241928aef00160034001818b00550036005808305860b8c004822f000a1074015800305c20b1417482f706ea4f746ca8379050a0c1416c8b4d122e3f84025864f171e003425684e102dd00ae02880088017095c005401b80120014419800f00da34745b0801b0d3a43c402d400b805e00ac051800b10ae20ec71e817b00c2188408f861f076a2a44545806b83ca07ba030c02b01460264005c02b014600bc002806110ae0ea40058009064a07f40a2834480c3018401580de80c3002c004800f0102002a021c009008601aa017c00906ea10740308071014638f442b883b02f601e405280e30c422a1c545802f147d029603080710146026642b8e3d066605841ad4079800a002c05188571c7a05ec41d8009077a10741ba872d06be094c04d80e30c5e1aa415092291972056c0ae888b0e0e1a7471b82f10e0212f405987ee80e31d2c030841d01e20022030c00b0056028c004820f1baa003a017c2090d51003e41983251a3a0514036869d02ba003a016c009077a0014192872d02960c5404c80ab052201c41d0402b801208e4005401d82b20292005c257005a028c00e80ff001600ac20e807910a900ae03080fe801703fc0169255014600740028009064a0dd42cf80b701c200bc42a88570d66188431183a9076a080c01581ef03f20d24358892f01aa035c5268aaf146e2ad410391f309c2099c7ab800b0186472c24040d781ae07945544061805a4954051800906ea215c0308e3d0c42188c080410395220f2c54440ff801200b492a80a3003a001419280b701fe49540518a9f154e2a84932841b1b9503fe0fe80fe805f00bc53440b7805a007420e81d3005f018492a80a300120dd442a8857197a3adc0bd86a880430ab4010402d805e1d2c00e810300c2041403c885510b20ad40168a65152202dc543407980f21d92082c103003a0014030802f020a2a445268aa7155e28dc539835b10be1a0466381cf055e4094176867d15f215641684105805e0074097410380121d2c017841d01e304dc016899102d5035e5d289f880d70c94154817d21e201ac4eb402f801201440178619003a00140fe8009064a215442c877d075217d4872899f00d74f5c1084051864a0aa40be90f1121e275c095828d074901161de813d080a050a017c01d0012018420e8375026e014442a88590efa11843c4854302ce01ac2ef8045005d01ae002800906ea215423087890a8605cc22d867d081228dc54184cb1755019e22d8a4c80a3002430c8136808b0e6403e85410a9627ec23c402f801216e42dd80f31bea00bc7328295027a2af2017ca0114f201fc1468112803b00740178066805b164c30f800906ea038c42c85a7076e0ed4016909110aa14e40358263127e23fc7c58453082d00be001801d808a495405180f1005e092442a806110ae00e4081817b1ace014465e86b3003a207a022c74b01e200bc124804500c2040c30f85932136215415a884101c642446c9902501ae14e44268141063a3caa081ca6515222a1c0ba8a88808b0024078802f04920014192817d033a01840228a91154e2abc51b8a7306b6217c34093c7204a21640e781f904be0ea4093891d07421d7c1ef829c81c7187c071885481e31074004802f04a603c492a80a300120dd442a86310c5e018442b81018d5232f41538a9f154e2a849328e6c81e30024017825301e2233c0a740f588060a4c3f740f1801200bc129841d029e038e2c9861f00120dd442c85a7056a00b4048c539020100e654f80e3154d00be01c802f1baa0242070d255154e2a8493282348123495404880390b3e092442a806101c22a7c4bd80e394d2318455040e190ae05ec3598cbd1d6e0ee4131859d03ce207a017c039001237540174091807200241de835f059636ec04882030bf6020c92a80e10d6607ca070c00913360c940a582cb077a001424f8441245236e41a880c99806108c148408380120c940a58795010500e60518003007102464cd81b080e336e4601403980c2028c038877d010600e45358d3d155d00e62cf8005012234f45538a370f161e24340861910b20edc15b81f911d6250c0e78cc70dde26bc33e80390191024622d8a72810700244dd8005064a0ef41af83150596052c0d885f50bf613dc246851708da) (ReplayFast.packedGroup 6 0x54179800b00aa18546c9846f002617f4161401f805e0024029801505c6002c002803b0586007c0fe822f21e212643d290dd000a0ba4003800b0012279c0758097058e080c3df402f802a0014004800700a600bc056800b064a25f4031811101aa32e48488bb3151228a45328a8b1316466c44d80550aa60b6403540638752001c5b780ac80a7000c003402f802a00ba00fc0090016001c00281fd00ce02b41928111042203cc10c801f0a7a04d4065401f815a0c941cf83a10532032c04e801e805f0014004800700160c94654825b106e16fc6878110802b017c003c00b006e001400a82e9005e0b9417182e105ee002c004832500d20bcc1bd8d6518c22e1402a887917720c1418982f50f661a543c884d100c6014c161918315ee4e9414b881b063e001c07b834f06ee113c7734069802a00bc17182e1001600246e0832f00d204da017c00b006e00bc00a82e100160014004803b03fa0cbc171800900760b0c11780050d2a1e441218be304fa0e8c10185270f7d00be00a800b05c201bc01782e300123704161822f077a001419286950f22090c5f1827d0746080c293834880df005400580091b820b84028832e804b01bc0128a8a80df0794035c30d11b6249a00ac00b006e0052030c6930e4213443c88149061d009e19280270d261e6439087910f9222047db81c10ee619146fc8ac1037500de00483250335009630f909b119e0f746c94021893e11041a84015804a00540058005006e00844d68aaf146e2ad45398689204a466c087805500c21edc36f8dcd0aba12ac4ea875680c30b6418988db10aa215c31784ea80ab0014004832503860fac5618077084d0086002805524e2192c030902500d625f4037824f00f220e45dc824f18fa11940e78787004101e634487b5080101be002897d00d601bc5544077875201c606a811080d700145178c6114610186535898914da4ad434488b917ee0ffc207405580161a9c30f85932136233c17382b501c640946c9853900d6213201bc00500120c9401a909b075238cc08840358f221a5427b84d102fa01dc0958545065215048784025806a005400580050012012c01d802500aa063c030897d006d019e03e822121e50186004800b00760182025c3bb1521009600a800b000a0024012803b03fa018451b8a4d14e62a0c16d81cf0096080c08c80d50f7d0186002897d24e20184232865300ce28bc41c8a451552073c460824f0041019e002897d00ce01be6b28ca1039e119419e802080cf28c465b8a2080c30f6c535403b843e1ce4144890117d603cc84a4037955e28dc5268ab514e62a0c44d8120806b002c34a879109a200540028009064a0dd401b897d006a2a245488a29147e35940fe9289031a01bc8c18b8518c60de443c912111824e94325829710360c7c3d980f701f60d3c03182c1060a0c4c3b088ff000e07d453a8147089e14a419d8915010d00d600586950f22134400a800500122f8c028824304fa00ec1b58034807705244ae82b2806f002c34a879109a20054002800914e629ac51d8a2514ca2f8c0288a630cae012c14293dd020d0056002800b0012370400a841d00760034071897d0d4e0dd4313803710aa216426282b500c22abc5268ab5045e02d46be8d130a8603e43db845103960f4c33e4061898a189c004841d06ea3b1c79380611552069410285431282072c4d740618c4e3c9c763800b0e6e00140048dc10b3e015420e837503324f7409c82d902ce236c09d403b802a002420e80e3026d005620e800b0012370400a800d020600144be80550076019c0c78193009600144be845b08162abc0908ab48077002c0128037801600246e0841d03260034002897d00762abc5268ab505b6012c11791f3016a00dc20583711fc100ee002897d001600246e0803b148a2aa402580b503ae36bc205820511b607bc42b8037141900ee004800b1b8210741ba8ca127ba36bc16c808f0592245c489893f0262291c2f492f30d1222e450f864b079e129c3c38924802b00144be80151522002420e845b026d005600587910d2a2f8c002897d001237041de824304fa005401ac2db04060804293921e802b1a543c88009083a116c145400d800a28dc517832d1461002e002800b05d200341728015000602b42c982f5072a0d54162805f05e60dfc75d8615007603346c9402b86f621e200ac00b05c200ac179800d05ca0014174801505ea093c1628c7f06aa0bdc1bf846503ae00ec01a82c305b20c4c4a081ef088615440e4403585e60b8417b824906f621e443d87bd02510056004874b00160034172800500560bcc170837f002a11940be803505c601841ef8bb321e20f1c20f852a80c321e4600860c806b002c170800d05ca0014174802b05e60dfc5e98465058a0bdc3408c5905b20b241898917127200d4161813f089a148474b81ef227a270a01ac2f304920dec14e402b801600ac17a82e1001a0b9417b80bb00160b1400682e500560bd463f803505c2001417482f7001236bc0eb820512820184161820903de18a40e580db016101861de83250e5a0d7c0c8809b0d3a2e240ae853c806b002c171802b05ea0b84198800b058a1a04170800d05ca0bdc5fb91351b9605c432a840e80571d2c00582e1001a0b9400a814e801b002c162800505d200241928375001a0bd41aa802b00c2)) (q (ReplayFast.packedGroup 6 0x5c17d864f196a0c943b985ef1e460a442198e770571004e00082fb002606041908ca3002f000417d80090032005c01a857c802f000400c81810642005c000801903020c8400484d101c9006600082fb019e004c09b817f008200640028dcb0c960f52009c0010012057c0ee80cf045e0bec75e832080130004004818105f634f400080090302004c109801b00a2013a00dc001060d004e000800903020c8400b8013009d005e00082648027004c000800501b20604638832080270004006d2030c260a7a004c00100120bec0028007083a116a004c001000a002400680ef0c4e04dc71e8004801b000400480bf05f6033c00681dd0e22014465b817e801b00241de832506be0b2c6dd814b068a127c1548a010bf6068403d80c90041002600080cf05f60c84004800101de0fdc0b48ca110f21f0416c8001000a02fc6228001000a001c05f8fe7201a07ba004c001011a0c8417d80cf0012055a005c00506c20a9402c400980020bec19083f7019e00240b8817e8013000406780bf010a0454387838700ae0d7c0048823167238fc210803f157a1f3c21c8463065246cc8e281b518050026000835f017e052c3ca8064800f00040c4400582360006002800d00020024192800b002602b4003801703e2014c1724007801a004c00087d1105e001c17f82c50e320b74457849b1c16089444e80f70439005e0068001000e00240f5803b05ba1c7c1614013800200dc0058001001a001c17f82c50e320b741bd824905c20014179837f10ba0bd42a4824f0181002e0038001001600340048dc105861c7c16e801305ee07ac1728dc505c2009c05d82f48017004c00680090002371417082f7000e0bfc00582f88027000401b800d000e0bfc005801a801b003401b8000801b003400380130146005c63e804c802f0034003812d00460002009c00d000e007c096400d801a000434980070e16087c595800906ba1e9484a803b000a32e41e384d10112004c903922880270024006800106ba087c3d290950d26001c3858b2b1a6e122c1b380e6801b095c0098025001a005c0518e3d10ae187c08f8623076a264454880931515005e00680250002004c003804710ba04740578d97002d003600980070052061c01480a3004a38f442b861307520004003870b001220cc1b384b9001a056c050815c8053009400982490002001c3858047036e05240bb402580260024129801b0c3e38f430f81230001006e1af801a803f2174000401b829e00241de8005064a2e242cc8344802f001c0028a2d0e32289a009c0131c7a000411c800880271864000800b0086006a006c325121e2ecc5dd84b6801700b4000c0070012002c00080ad001a0b8c38a871305860b7401d82e50c2a004a006c009000202b40038005001a000c00b801f012a33c405e401f800e005c0028009000202b4005870b064a00541b58110802f017c000400d800202b4006861f0b26002c0048dc1000a0c940224013800202b42c9800b0012087c192801f16060d22006c0090002000c005803b000a087c003870b064a00e400f834919722ecc4c587d70b1a003442a877d0b4a204418885d2801b186405640018016001c004800105c60b8438a82c31b821344198802a80030004009800b0d4e001c00b81df012a115c01785930c3e00c400685a910b200a41db8024801b00340034031800e1c2c00280090d2a0dcc3c88c3d006643c403f81fd06f900be0008007002e004c0ef800b009601540048007012a077c005832510b221541d4877d005e00c4003870b000a002419280d5197216bc29e846f03b5015600480070e160c9434a83730f2205f40ce8d4b187a00cc27b81491eee01fc18b8245122a3844216404b800e189c04a40458b52035467881108073001c0688a88803f001c3858009078a0f1c1f740178026002c268821f0002001c3858009064a012c00b885907520d2464981da802f000400986270095003663c8aae8003002c0098017000e00246e0809503be10741ba8627001a000442c8855056a1df4017801f0122364a00fc009077a0c9400f803193ba0d240ae82212451007e00483bd000a0c9465c801f0a7a2e22017c6970065007e003870b00120c9406a833f0b5e11bc2084017800e002c0048dc103be0ef4385869501ea0dcc1218791187a09f4019807f06fa01140a88017159a10c401840138016001c38580090076004a00ac0f3106e2fac47b401383d2077a005c0070026002c0928015015a000c0c140158026001c005812502f238f400f8015000e004c00585570e16052406e8176802b001c8bd800902da005200fc0c7000d005600a80070026002c0d18124802b004c0058009000e04940bc841d026e164c1738d931baa1ab42304013800e0b1438682e28017095c0058013000e00e4386899d155e2aa45359271049e31149fc866c8017004c003855722f600244dd832500161a8c7d8829500ea065c4cf90f1092615047e3400b8bbe001c3858009064a03a400590f100fe0614712890f1766122420c81b91229002e2ef84930b1e002c2de4013800e155c8bd870b00120c944cd82cb029606c42c7800b8726025a003c00700160024192904f005e007c1728007015a002c0028009064a0054009805397d63aec1e380708027001401782e9003e0b94003800305ea0b8c0568073063a) (q (ReplayFast.packedGroup 4 0xc07780070c3e010442e828f1b25001e0028001000e060400180ef009e1432003c001000a001c001800b01fa03bc05682fb017e00244198c8d02fe04dc12a8320801700140008361000602fc07780091066002c0ec8c8d02fe1f240068d870dd61c02006c0090f920d840ec88810ef61dd420f8df50f2e46cc076912b0695002e0028001000603bc0038009014e31f2003c0050002002400181bf01dd000e00480030e42002c0038ca5209d001e00280010012000c0038181001602b410b86190076004c190400b8002001c0c082fb1a7a00240018bdb0e42022403f801508d216fc248800b00ba01244ee400b800e00240308002800f00240018721002a2f6c8d989dd0079000e00280010006000400382fb0012002c0c08d3d01a6003a005c0050002001c1de800b001220cc47c80411baa20cc47c800f1a3a01b45b0869d00b5001e000832105f63b740008005064202fc004809f02fe3114002900d1fd2001c045400b800a002c008800880170004006805f00024d2419082fb1dba002c0008005001200740208dd5070d004e42d80048007000c02080c48013000400480ad00060eb2004c0010032005c009800900020ef40778325029a0bea004c001001200660c080171a7a0bea004c0050002005c1d380010026002434a879117c6) (ReplayFast.packedGroup 1 0xa000400381810006013c0208c7d01dd001e004800701520592003c0050002000c07780070c3e215400280010012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458209 : (runProg 6 (evenMask 217) (s2458209,get4 s2458209 0) p2458209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h44 h48 h56 h58 h59 h61 h64 h90 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2898 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3993,Z840,Z840⟩,Z1558,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 Z285 7),Z3243,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4111,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,(R Z1186 u56 56),Z1850,Z2642⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1449 u157 157),(R u48 Z2013 48),Z2759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2936 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z889 90),Z4015,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1590,Z2337⟩,⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1744,(R u121 Z2531 121)⟩,⟨⟨Z557,Z3599,Z557,Z557⟩,(R u57 Z1234 57),Z1895,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2122,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z4039,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1629,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3324,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),(R u107 Z1789 107),Z2573⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,(R u90 Z1312 90),(R u70 Z1940 70),(R u120 Z2690 120)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1510,(R Z2169 u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3198,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z4089,Z982,Z982⟩,(R u65 Z1670 65),(R u107 Z2421 107)⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,(R u7 Z1129 7),Z1830,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1413 90),(R u7 Z1974 7),Z2729⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,(R u27 Z1535 27),(R u107 Z2252 107),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2903 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z4001,Z858,Z858⟩,Z1569,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),Z3247,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,Z1721,(R u57 Z2499 57)⟩,⟨⟨(R Z521 u91 91),Z3500,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1194,Z1866,Z2646⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u61 61) u157 157),Z2038,Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4021,Z902,Z902⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),(R u48 Z2342 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z3301 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4153,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2547⟩,⟨⟨Z562,Z3613,Z562,Z562⟩,(R u121 (R u90 Z1252 90) 121),Z1905,(R u120 Z2678 120)⟩,⟨⟨(R u7 Z706 7),Z3935,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z141,(R Z3100 u122 122),Z141,Z141⟩,⟨Z951,Z4045,Z951,Z951⟩,Z1637,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1803,Z2583⟩,⟨⟨(R Z602 u5 5),Z3697,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u90 Z1320 90) u122 122),(R u70 Z1947 70),Z2697⟩,⟨⟨Z751,Z3955,Z751,Z751⟩,(R u90 Z1514 90),(R u107 Z2204 107),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3205 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4095,Z992,Z992⟩,(R u65 Z1682 65),(R u107 Z2427 107)⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,(R u71 Z1144 71),Z1835,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1417 90),(R u71 Z1988 71),Z2736⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1539 27),(R u107 Z2259 107),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2908 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z873 90),Z4005,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1581 u91 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,(R u120 Z1202 120),Z1880,Z2651⟩,⟨⟨(R u70 Z679 70),Z3917,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R Z2059 u112 112),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u107 Z3037 107) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z909 27),Z4027,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1618,Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3313 u112 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4159,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 Z1774 107),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,(R u90 Z1297 90),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2154,Z2804⟩⟩,⟨⟨⟨Z164,Z3158,Z164,Z164⟩,⟨Z963,Z4078,Z963,Z963⟩,(R u1 Z1644 1),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z411 65),Z3373,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1113 7),(R (R Z1821 u44 44) u164 164),(R Z2591 u122 122)⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,(R u27 Z1339 27),Z1952,Z2706⟩,⟨⟨Z760,Z3961,Z760,Z760⟩,(R u90 Z1519 90),(R u107 Z2214 107),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3210 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4100,Z999,Z999⟩,Z1695,(R u48 Z2444 48)⟩,⟨⟨(R u90 Z463 90),Z3422,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u71 Z1152 71),Z1839,Z2630⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u65 Z824 65),Z3981,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2269,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z880 90),Z4011,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1585 u91 91),(R u48 Z2332 48)⟩,⟨⟨(R u71 Z309 71),(R Z3261 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,(R u121 Z2523 121)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3546,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1216,Z1886,Z2661⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1624,Z2363⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4166,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1780 107),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,(R u90 Z1303 90),(R u6 Z1924 6),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u26 26),(R (R Z2164 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z190,Z190⟩,⟨(R (R Z976 u28 28) u148 148),Z4084,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z428,Z3380,Z428,Z428⟩,(R u7 Z1122 7),Z1826,Z2607⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u7 Z1967 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z787 u112 112),Z3967,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u90 Z1525 90),(R u107 (R Z2219 u105 105) 107),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1704,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R u27 Z477 27),Z3441,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,Z1846,Z2638⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3989,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R (R Z2297 u61 61) u173 173),(R u120 Z2893 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2899 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3994,Z845,Z845⟩,Z1562,Z2304⟩,⟨⟨(R u7 Z286 7),Z3244,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨(R u107 Z504 107),Z3488,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1187 u56 56),Z1851,Z2643⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u61 61) u157 157),(R u48 Z2016 48),Z2760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4018,Z894,Z894⟩,Z1601,Z2339⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z3295 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4150,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1745,(R u121 Z2532 121)⟩,⟨⟨Z558,Z3601,Z558,Z558⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2675⟩,⟨⟨(R u7 Z701 7),Z3930,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2126,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3097,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z4041,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1634,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3326,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1097 70),Z1795,Z2577⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,(R (R u90 Z1317 90) u122 122),(R u70 Z1941 70),(R u120 Z2691 120)⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1511,(R u107 Z2201 107),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3199,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4090,Z986,Z986⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u90 Z450 90),Z3388,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u7 Z1130 7),Z1831,(R Z2617 u179 179)⟩,⟨⟨(R Z630 u69 69),Z3824,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1414 90),(R u7 Z1976 7),Z2730⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1536,(R u107 Z2253 107),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2904 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z866 u26 26),Z4002,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3254,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,Z1722,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,(R u120 Z1196 120),Z1869,Z2647⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1454 u61 61) u157 157),(R u120 Z2040 120),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z4023,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),(R u48 Z2343 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4155,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2551⟩,⟨⟨Z563,Z3632,Z563,Z563⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z161,(R Z3101 u122 122),Z161,Z161⟩,⟨Z952,Z4046,Z952,Z952⟩,Z1638,Z2382⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1806,Z2586⟩,⟨⟨Z607,Z3703,Z607,Z607⟩,(R (R u90 Z1321 90) u122 122),(R u70 Z1949 70),Z2700⟩,⟨⟨(R u48 Z752 48),Z3956,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1516,(R u107 Z2205 107),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z4096,Z993,Z993⟩,(R u65 Z1685 65),(R Z2432 u112 112)⟩,⟨⟨(R u90 Z457 90),Z3415,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u71 Z1146 71),Z1836,Z2623⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1418,(R u71 Z1991 71),Z2738⟩,⟨⟨(R u1 Z808 1),Z3978,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1540 27),Z2263,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2909 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4006,Z875,Z875⟩,(R Z1582 u91 91),Z2329⟩,⟨⟨(R u71 Z302 71),(R Z3258 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,Z1730,(R u121 Z2516 121)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3524,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u120 Z1204 120),Z1881,Z2655⟩,⟨⟨Z682,Z3918,Z682,Z682⟩,Z1460,(R u57 Z2070 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 (R u107 Z3039 107) 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4029,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1620,Z2360⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,(R u90 Z1298 90),(R u6 Z1920 6),Z2683⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2156,Z2806⟩⟩,⟨⟨⟨Z187,Z3178,Z187,Z187⟩,⟨(R (R Z972 u28 28) u148 148),Z4079,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,(R u1 Z1647 1),(R u48 Z2390 48)⟩,⟨⟨(R Z417 u105 105),Z3375,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1116 7),(R (R Z1823 u44 44) u164 164),(R Z2592 u122 122)⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,(R (R (R u27 Z1343 27) u28 28) u155 155),Z1958,Z2710⟩,⟨⟨Z768,Z3962,Z768,Z768⟩,(R u90 Z1520 90),(R u107 Z2216 107),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3211,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4101,Z1000,Z1000⟩,Z1696,(R u48 Z2450 48)⟩,⟨⟨(R u90 Z466 90),Z3424,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u71 Z1153 71),Z1840,Z2632⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1426 u91 91),(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3982,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1545 27),(R Z2275 u112 112),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z882 90),Z4012,(R u90 Z882 90),(R u90 Z882 90)⟩,(R Z1586 u91 91),(R u48 Z2333 48)⟩,⟨⟨(R u71 Z310 71),Z3262,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,(R u121 Z2525 121)⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,(R u57 (R u27 Z1229 27) 57),Z1889,Z2662⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4035,Z928,Z928⟩,Z1626,Z2365⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),Z2568⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,(R u90 Z1306 90),(R u6 Z1925 6),Z2687⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1506 u26 26),(R (R Z2166 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u148 148),Z4085,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,(R u1 Z1655 1),(R Z2408 u43 43)⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,(R u7 Z1124 7),Z1827,Z2610⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u7 Z1968 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z789 u112 112),Z3968,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u90 Z1526 90),(R u107 (R Z2220 u105 105) 107),Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,Z1705,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u27 Z480 27),Z3443,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,Z1847,Z2639⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3990,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,(R (R Z2299 u61 61) u173 173),(R u120 Z2894 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2900 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z846,Z3997,Z846,Z846⟩,Z1563,Z2306⟩,⟨⟨(R u7 Z287 7),Z3245,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,Z1718,(R u57 Z2496 57)⟩,⟨⟨(R u107 Z507 107),Z3489,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1191,Z1852,Z2644⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u61 61) u157 157),(R u48 Z2022 48),Z2761⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z898,Z4019,Z898,Z898⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),(R u48 Z2340 48)⟩,⟨⟨Z315,Z3297,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4151,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2537⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,(R u121 (R u90 Z1249 90) 121),(R Z1901 u69 69),Z2676⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2135,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z4042,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1635,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3327,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1099 70),Z1799,Z2579⟩,⟨⟨Z599,Z3691,Z599,Z599⟩,(R (R u90 Z1318 90) u122 122),(R u70 Z1944 70),(R u120 Z2692 120)⟩,⟨⟨(R u48 Z746 48),Z3953,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u90 Z1512 90),(R u107 Z2202 107),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3200,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z4091,Z988,Z988⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,(R u71 Z1139 71),Z1833,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z631 u69 69),Z3825,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1415 90),(R u7 Z1977 7),Z2732⟩,⟨⟨(R u1 Z798 1),Z3975,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,(R u107 Z2257 107),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2906 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z870 u26 26),Z4003,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z296 7),Z3255,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4120,Z1039,Z1039⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,(R u120 Z1198 120),(R Z1874 u5 5),Z2649⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R u120 Z2043 120),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u107 Z3028 107) 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z4025,Z905,Z905⟩,Z1614,(R u48 Z2345 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z3305 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4156,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1768 u43 43),Z2553⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,(R (R Z2142 u58 58) u170 170),Z2796⟩⟩,⟨⟨⟨Z162,(R Z3102 u122 122),Z162,Z162⟩,⟨Z954,Z4047,Z954,Z954⟩,Z1639,(R u48 Z2384 48)⟩,⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,Z1812,(R Z2588 u122 122)⟩,⟨⟨Z609,Z3752,Z609,Z609⟩,(R u27 Z1333 27),(R u70 Z1950 70),Z2703⟩,⟨⟨(R u48 Z755 48),Z3957,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1517,(R u107 Z2206 107),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3207 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z4097,Z995,Z995⟩,(R Z1687 u105 105),(R u48 Z2437 48)⟩,⟨⟨(R u90 Z459 90),Z3417,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u71 Z1148 71),Z1837,Z2624⟩,⟨⟨(R u6 Z641 6),Z3895,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1419,(R u71 Z1993 71),Z2739⟩,⟨⟨(R Z814 u145 145),Z3979,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u27 Z1541 27),Z2264,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2910 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z876 90),Z4009,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1583 u91 91),(R u48 Z2330 48)⟩,⟨⟨(R u71 Z303 71),(R Z3259 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,Z1731,(R u121 Z2519 121)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3525,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u120 Z1207 120),Z1883,Z2656⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,Z1462,(R u57 Z2072 57),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z4030,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1622,Z2361⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1777 107),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,(R u90 Z1300 90),(R u6 Z1921 6),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z726 71),Z3941,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1496,Z2158,Z2817⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨(R (R Z973 u28 28) u148 148),Z4081,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,(R u1 Z1649 1),(R u48 Z2392 48)⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,(R u7 Z1118 7),(R (R Z1824 u44 44) u164 164),(R Z2593 u122 122)⟩,⟨⟨Z616,Z3811,Z616,Z616⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u7 Z1962 7),Z2713⟩,⟨⟨Z771,Z3965,Z771,Z771⟩,Z1522,(R u107 (R Z2217 u105 105) 107),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3231,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4102,Z1001,Z1001⟩,Z1698,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,(R u71 Z1155 71),Z1841,Z2633⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3987,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1546 27),Z2276,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4013,Z884,Z884⟩,Z1587,Z2334⟩,⟨⟨(R u71 Z311 71),(R Z3263 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,(R u121 Z2528 121)⟩,⟨⟨Z555,Z3550,Z555,Z555⟩,(R u57 (R u27 Z1231 27) 57),Z1890,Z2663⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R Z2086 u43 43),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4036,Z931,Z931⟩,Z1627,Z2372⟩,⟨⟨(R u1 Z376 1),Z3322,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),Z1784,Z2570⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,(R u90 Z1307 90),(R u70 Z1935 70),Z2688⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1508 90),(R (R Z2167 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4087,Z978,Z978⟩,(R u1 Z1658 1),(R u107 Z2419 107)⟩,⟨⟨(R Z442 u26 26),Z3384,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u7 Z1126 7),Z1828,Z2613⟩,⟨⟨Z625,Z3820,Z625,Z625⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1971 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z790 u112 112),Z3969,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1531,(R u107 (R Z2222 u105 105) 107),Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1707,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u27 Z486 27),Z3445,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1168,Z1848,Z2640⟩,⟨⟨(R Z656 u142 142),Z3903,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1436,Z2005,Z2753⟩,⟨⟨(R u65 Z835 65),Z3991,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1552 27),(R (R Z2300 u61 61) u173 173),(R u120 Z2896 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2902 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3998,Z849,Z849⟩,Z1564,Z2311⟩,⟨⟨(R u7 Z293 7),Z3246,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨(R u107 Z513 107),Z3491,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u120 Z1193 120),Z1860,Z2645⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u61 61) u157 157),(R Z2034 u56 56),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z4020,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u48 Z2341 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3299 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4152,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,Z2541⟩,⟨⟨Z561,Z3611,Z561,Z561⟩,(R u121 (R u90 Z1251 90) 121),(R Z1902 u69 69),Z2677⟩,⟨⟨(R u7 Z704 7),Z3934,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3099 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4043,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1636,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),Z1800,Z2580⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u90 Z1319 90) u122 122),(R u70 Z1946 70),Z2693⟩,⟨⟨(R u48 Z749 48),Z3954,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u90 Z1513 90),(R u107 Z2203 107),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3204,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z4093,Z990,Z990⟩,(R u65 Z1679 65),(R u107 Z2425 107)⟩,⟨⟨(R u90 Z453 90),Z3412,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u71 Z1142 71),Z1834,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R u90 Z1416 90),(R u7 Z1978 7),Z2733⟩,⟨⟨(R u1 Z800 1),Z3976,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1538,(R u107 Z2258 107),Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2907 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4004,Z872,Z872⟩,Z1576,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3256,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨Z532,Z3519,Z532,Z532⟩,Z1200,(R Z1875 u5 5),Z2650⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R u120 Z2049 120),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3036 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z4026,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1617,Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3308 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4157,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1772 u43 43),Z2560⟩,⟨⟨Z566,Z3635,Z566,Z566⟩,(R u90 Z1296 90),(R u6 Z1915 6),Z2681⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨Z163,(R Z3104 u122 122),Z163,Z163⟩,⟨Z957,Z4077,Z957,Z957⟩,Z1640,(R u48 Z2385 48)⟩,⟨⟨(R u65 Z408 65),Z3372,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1110,(R (R Z1820 u44 44) u164 164),(R Z2589 u122 122)⟩,⟨⟨Z610,Z3754,Z610,Z610⟩,(R u27 Z1336 27),(R u70 Z1951 70),Z2704⟩,⟨⟨(R u48 Z758 48),Z3958,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u90 Z1518 90),(R u107 Z2213 107),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3209 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4099,Z998,Z998⟩,Z1693,(R u48 Z2439 48)⟩,⟨⟨Z460,Z3420,Z460,Z460⟩,(R u71 Z1150 71),Z1838,Z2627⟩,⟨⟨(R u6 Z642 6),Z3896,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1420,(R u71 Z1994 71),Z2742⟩,⟨⟨(R u65 Z821 65),Z3980,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2265,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2911 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z4010,Z878,Z878⟩,Z1584,(R u48 Z2331 48)⟩,⟨⟨(R u71 Z308 71),(R Z3260 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,(R u121 Z2522 121)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3545,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1210,Z1884,Z2657⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R u57 Z2074 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z88,Z3083,Z88,Z88⟩,⟨Z921,Z4031,Z921,Z921⟩,Z1623,Z2362⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R Z1079 u150 150),Z4165,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1778,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,(R u90 Z1301 90),(R u6 Z1923 6),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1497,Z2161,Z2818⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z189,Z189⟩,⟨(R (R Z975 u28 28) u148 148),Z4083,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,(R u7 Z1120 7),(R (R Z1825 u44 44) u164 164),Z2594⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u7 Z1965 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z777,Z3966,Z777,Z777⟩,Z1523,(R u107 (R Z2218 u105 105) 107),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4104,Z1002,Z1002⟩,Z1701,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,(R u71 Z1156 71),Z1842,Z2636⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2278,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z886 90),Z4014,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1589,Z2335⟩,⟨⟨(R u71 Z312 71),(R u120 Z3292 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4147,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1743,(R u121 Z2529 121)⟩,⟨⟨Z556,Z3598,Z556,Z556⟩,(R u57 (R u27 Z1232 27) 57),Z1892,Z2667⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2117,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4037,Z937,Z937⟩,Z1628,Z2374⟩,⟨⟨(R u1 Z377 1),Z3323,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1093 70),(R u107 Z1786 107),Z2571⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,(R u90 Z1309 90),(R u70 Z1938 70),Z2689⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,Z1509,(R (R Z2168 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4088,Z981,Z981⟩,(R Z1661 u161 161),(R u107 Z2420 107)⟩,⟨⟨(R Z446 u26 26),Z3385,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u7 Z1127 7),Z1829,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3821,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1412 90),(R u7 Z1973 7),Z2727⟩,⟨⟨(R Z791 u112 112),Z3970,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1534,(R u107 Z2251 107),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4110,Z1022,Z1022⟩,Z1710,Z2488⟩,⟨⟨(R Z496 u43 43),Z3446,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1174,Z1849,Z2641⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1442,Z2011,Z2758⟩,⟨⟨(R u65 Z837 65),Z3992,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1553 27),(R (R Z2301 u61 61) u173 173),(R u120 Z2897 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458209 ok2458209)
