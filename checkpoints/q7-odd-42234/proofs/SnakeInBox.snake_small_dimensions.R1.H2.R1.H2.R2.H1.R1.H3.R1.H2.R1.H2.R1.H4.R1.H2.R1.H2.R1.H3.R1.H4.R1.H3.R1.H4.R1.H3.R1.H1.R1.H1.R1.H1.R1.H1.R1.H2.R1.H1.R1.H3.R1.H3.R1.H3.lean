import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2447202 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754468831452) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 13422878792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911276715) (lf 119311307448473)) (node (node (lf 1695903) (lf 3424537) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 12819243169) (lf 1603336999258325028)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686313) (lf 136355548954736) (lf 11879686313) (lf 11879686313)) (lf 4899528771) (lf 68727060930667)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 11437260579666835849238) (lf 15906611405) (lf 1657386792527724592))) (node (node (node (lf 73733) (lf 141304358969585) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 2080903) (lf 100617059360931) (lf 100617059360931)) (lf 68723570810909) (lf 1810525)) (node (node (lf 1812127763) (lf 3326247) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 7449894983)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 128107668906183) (lf 110016824868412175078228012)) (node (node (lf 2214830105) (lf 3539325) (lf 2214830105) (lf 2214830105)) (lf 9076653868811560468630) (lf 132505178595533) (lf 9445818464106941382832))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 15302008932) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16980091053) (lf 995415378645057692)) (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 138550948364346) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 136904835670185)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 181426532745291) (lf 139104127590573)) (node (node (lf 15235063971) (lf 12482723845) (lf 15235063971) (lf 15235063971)) (lf 136901614297269) (lf 14698569923) (lf 139654621749430))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325167) (lf 811043)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 17047388244) (lf 16040452267) (lf 16040452267)) (lf 117111478853827) (lf 131407546245347)) (node (node (lf 981886983952629915) (lf 3211631) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447573) (lf 6241755211) (lf 140203907735759)) (node (node (lf 88253503491431971867082756) (lf 16912449541) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 136901614182553) (lf 121510330785941) (lf 1153058410315186392)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358953199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 1785991) (lf 30239321546787) (lf 30239321546787)) (lf 855787295844221098) (lf 119311240331416)) (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (lf 17248526521) (lf 128108474425509)) (node (node (lf 819738705199775878) (lf 3490121) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8855234388183685070992) (lf 17047683192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 109964519030918) (lf 59930565189709)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 105015642841255) (lf 16040730831) (lf 132507191877809))) (node (node (node (lf 1122437) (lf 17249050873) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 12080783412) (lf 819750800901554310) (lf 819750800901554310)) (lf 12685107381) (lf 8389369933)) (node (node (lf 10134659219) (lf 3522857) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 1612349146315407398)) (node (node (lf 119307280507017) (lf 3424599) (lf 119307280507017) (lf 119307280507017)) (lf 12282388643) (lf 119310502109321) (lf 132507057873069)) (node (node (lf 10805813401) (lf 1106053) (lf 10805813401) (lf 10805813401)) (lf 66524279136309) (lf 1080978823360118928) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 16107315312) (lf 128104447402149) (lf 128104447402149)) (lf 9298010295745849426076) (lf 761937)) (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 1117020815994978472)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 120410282221763) (lf 9298240007368015970476)) (node (node (lf 12013887651) (lf 14227767301) (lf 12013887651) (lf 12013887651)) (lf 101717107875993) (lf 51132995625029) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 15369789635)) (node (node (lf 117110136348821) (lf 3162431) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 16644784248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377182403) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3375473) (lf 2214830107) (lf 2214830107)) (lf 846777897163571364) (lf 6241755205) (lf 1144046262788374734)) (node (node (lf 95119098552483) (lf 1187847) (lf 95119098552483) (lf 95119098552483)) (lf 33539064487979) (lf 121510330671253) (lf 1153058409375531192)))) (node (node (node (node (lf 1204359) (lf 140754603131118) (lf 1204359) (lf 1204359)) (node (lf 3691323431) (lf 15704580202) (lf 3691323431) (lf 3691323431)) (lf 855786745484361882) (lf 121510733439131)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 14631206964) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 17248493729) (lf 130307766132901)) (node (node (lf 18143619768329) (lf 3293515) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 44535120453701) (lf 68727060930661)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 135802505322663) (lf 1071971074416656582) (lf 141303419347121))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 12483436602) (lf 22542605918217) (lf 22542605918217)) (lf 103916399665325) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 17047142454) (lf 11879686309) (lf 11879686309)) (lf 97322144410151951708749891) (lf 132506789388489)) (node (node (lf 119307817394325) (lf 3318163) (lf 119307817394325) (lf 119307817394325)) (lf 6863008549520194945170) (lf 8560262142083443769540) (lf 139104127639757)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 31339638497305) (lf 696403) (lf 2023603))) (node (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 16912621692) (lf 128105521160359) (lf 128105521160359)) (lf 174826577117230) (lf 193520221159456)) (node (node (lf 83417800140907063963435012) (lf 3506487) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 46734412161093) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 3506535) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 129206509461699) (lf 7584211051)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 12416622745) (lf 1531274456545771588) (lf 141303956299993))) (node (node (node (lf 148437156888582) (lf 3178773) (lf 148437156888582) (lf 148437156888582)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 1053967672365564066)) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215841098488869093392) (lf 131956697071716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125908377247941) (lf 129207851638955)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 208915598770236)))) (node (node (node (node (lf 1597587) (lf 140204243271870) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 16644104312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860085) (lf 120960977617050)) (node (node (lf 1204243) (lf 3178789) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 1153025970829459616) (lf 1062977070778040484)) (node (node (lf 10330428900450345598984) (lf 3375445) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3691405331) (lf 1477224663142154248) (lf 68727060930605)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651925158) (lf 7583965261) (lf 9445818464107210014928))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 14228267092) (lf 31338833158153) (lf 31338833158153)) (lf 139100906021021) (lf 139103053766813)) (node (node (lf 14161240211) (lf 3309873) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 15235326147) (lf 128108474212521)) (node (node (lf 119307817394313) (lf 3490145) (lf 119307817394313) (lf 119307817394313)) (lf 31339638579221) (lf 8560262142083443769480) (lf 132507057823917)) (node (node (lf 87650737709102135901454371) (lf 12080021509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11511025036863824265240) (lf 679955) (lf 135255098540210))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (lf 17114325179) (lf 6778806339)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 97926090784102505085681668) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3441003) (lf 120409073901723) (lf 120409073901723)) (lf 103915996995749) (lf 1053955576194228418) (lf 1648379043718709294)) (node (node (lf 29140078370853) (lf 16107044869) (lf 29140078370853) (lf 29140078370853)) (lf 136901614280857) (lf 121510599237843) (lf 141303956185305))) (node (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 116559507521576) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12819341473) (lf 55531981545509)) (node (node (lf 3691192343) (lf 3195205) (lf 3691192343) (lf 3691192343)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 8412670172895966150788) (lf 1062978719843958954)) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (lf 34638307581975) (lf 14832771277) (lf 1657386792662171728)) (node (node (lf 125906229469349) (lf 12214919222) (lf 125906229469349) (lf 125906229469349)) (lf 105016045559963) (lf 5570617367) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286725) (lf 140754468831420) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911276699) (lf 136903762026649)) (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 17248542897) (lf 1603340847750348836)) (node (node (lf 100615985504407) (lf 3408201) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 598087) (lf 62129722712141)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 11437260579116744491030) (lf 8707854109071898132676) (lf 132507192107241))) (node (node (node (lf 172037) (lf 17249067257) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 10201735192) (lf 783718705347707014) (lf 783718705347707014)) (lf 11658617006051033448476) (lf 6241820749)) (node (node (lf 5570224147) (lf 3424553) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 7449665575)) (node (node (lf 119307280507029) (lf 3539285) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 119311039013061) (lf 132507057873125)) (node (node (lf 1297054836503805968) (lf 3383707) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1515577) (lf 132505178595529) (lf 9445818463007429755056))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 15704342545) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 16980091037) (lf 1135028616763703452)) (node (node (lf 29139004465171) (lf 3473717) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 17047175226) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 1117024664621449416)) (node (node (lf 7969822186296669536392) (lf 3457381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286613) (lf 113813212455107) (lf 9298240007368016167116)) (node (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 12416639145) (lf 14698569875) (lf 2039929))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 14630977560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325151) (lf 7181459523)) (node (node (lf 99516339658901) (lf 3244349) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15302606948) (lf 12819226791) (lf 12819226791)) (lf 125907571876035) (lf 131407546245323)) (node (node (lf 981886983818403986) (lf 3244399) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973625493) (lf 5436448837) (lf 140203907735727)) (node (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9150418326558640242840) (lf 121510599237829) (lf 1153058410315186360)))) (node (node (node (node (lf 1204357) (lf 141304358953151) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 15301640199) (lf 2751782947) (lf 2751782947)) (lf 855787295844221082) (lf 136354006204568)) (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 12685025441) (lf 130307497681093)) (node (node (lf 819742003801809030) (lf 3162443) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1466419) (lf 17047715964) (lf 1466419) (lf 1466419)) (lf 113263121064070) (lf 59930565189677)) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (lf 105015642841239) (lf 13893198023) (lf 141303419347177))) (node (node (node (lf 1220741) (lf 17249050865) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 12214255633) (lf 1384489) (lf 1384489)) (lf 12685107373) (lf 8389369885)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 196819158614054)) (node (node (lf 119309428007063) (lf 3473751) (lf 119309428007063) (lf 119309428007063)) (lf 12282388627) (lf 128106595131529) (lf 139104127639781)) (node (node (lf 725166411895472272) (lf 1187845) (lf 725166411895472272) (lf 725166411895472272)) (lf 31339772715033) (lf 1080978823360086160) (lf 203416228479026))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 16643981329) (lf 101716705222823) (lf 101716705222823)) (lf 1564735) (lf 761889)) (node (node (lf 46731190542357) (lf 3408183) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 46734412128323) (lf 1117024664621220008)) (node (node (lf 32437539397651) (lf 3408231) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608782356) (lf 129206375243971) (lf 9298226494919463764140)) (node (node (lf 15235113123) (lf 14228168788) (lf 15235113123) (lf 15235113123)) (lf 136901614297257) (lf 51132995624981) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 15369789603)) (node (node (lf 6641530511650192507012) (lf 3277119) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16913219708) (lf 1450033) (lf 1450033)) (lf 117111747322053) (lf 131407411962059)) (node (node (lf 1946378261) (lf 3408241) (lf 1946378261) (lf 1946378261)) (lf 846777897163571348) (lf 7315497029) (lf 1144046262788374702)) (node (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 11584834534455804051498) (lf 990910679573217476) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 1153061708850118846) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 16107044871) (lf 3154436131) (lf 3154436131)) (lf 1548349) (lf 121510733373595)) (node (node (lf 1319057) (lf 3359011) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 17248428193) (lf 128108474179749)) (node (node (lf 18143619751945) (lf 3342667) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 1477224663142154308) (lf 62129722662989)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 135802505322647) (lf 1712209) (lf 141303419314385))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 31339370061863) (lf 13422362641) (lf 31339370061863) (lf 31339370061863)) (lf 103916399665309) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3178801) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 109963645616186) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 132506789388457)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 7969930299079227113608) (lf 139104127639725)) (node (node (lf 6644080675) (lf 10201636888) (lf 6644080675) (lf 6644080675)) (lf 66524279119913) (lf 5704933443) (lf 1859795))) (node (node (node (lf 7379454313395251101828) (lf 3227913) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 2080785) (lf 128104447402121) (lf 128104447402121)) (lf 12819325111) (lf 1859683)) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 17047289928) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 59930564976683)) (node (node (lf 120407060603027) (lf 3539303) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 129207314800843) (lf 62129856929839)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 16711622837) (lf 1531274456545771540) (lf 136905775456473))) (node (node (node (lf 1302673) (lf 3195157) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 1876069)) (node (node (lf 1237015) (lf 3457347) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7822338331541218279556) (lf 1071986469458690250)) (node (node (lf 6241394717) (lf 3506545) (lf 6241394717) (lf 6241394717)) (lf 1499191) (lf 14832738507) (lf 1974385)) (node (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 208915598639164)))) (node (node (node (node (lf 1597603) (lf 141304359002361) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 68723570860077) (lf 120960977551514)) (node (node (lf 1543675923) (lf 3195173) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 1153025970829394080) (lf 1044961022799544484)) (node (node (lf 10330428900450345582600) (lf 3391829) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840803) (lf 1477224663142137864) (lf 68726792429645)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 9076653869361651925142) (lf 7583965257) (lf 9445818464107210014896))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 1785873) (lf 31339370061833) (lf 31339370061833)) (lf 12685058221) (lf 139103053717709)) (node (node (lf 7748434236364146507923) (lf 3326257) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 128655343566906) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 136905372803273)) (node (node (lf 119309428072601) (lf 3514795) (lf 119309428072601) (lf 119309428072601)) (lf 33538661834789) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 12416639157) (lf 14698586323) (lf 17114800375))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 100065759117336) (lf 128104447385737) (lf 128104447385737)) (lf 12819292335) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 97926681079912863791333380) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3457387) (lf 120409073868947) (lf 120409073868947)) (lf 103915996995733) (lf 1679437) (lf 140203907735787)) (node (node (lf 55528357437477) (lf 16107217008) (lf 55528357437477) (lf 55528357437477)) (lf 12416524441) (lf 119311307530437) (lf 141303956185273))) (node (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14631108648) (lf 102816082665643) (lf 102816082665643)) (lf 17248542909) (lf 59930162274341)) (node (node (lf 3691175955) (lf 3227973) (lf 3691175955) (lf 3691175955)) (node (lf 11879702697) (lf 136355146301546) (lf 11879702697) (lf 11879702697)) (lf 8412670172896167501956) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 11437260579666835947558) (lf 15906513101) (lf 1657386792662171696)) (node (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 103916399648939) (lf 581655) (lf 141304224653533))))) (node (node (node (node (node (lf 286739) (lf 140754468700348) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911211163) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 17248542881) (lf 130307766132963)) (node (node (lf 100615985488019) (lf 3424585) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 17047617648) (lf 16174686381) (lf 16174686381)) (lf 581699) (lf 62129722712109)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 105015777091735) (lf 14027448523) (lf 141303419363561))) (node (node (node (lf 303109) (lf 17249067249) (lf 303109) (lf 303109)) (node (lf 819747502366670982) (lf 11274616849) (lf 819747502366670982) (lf 819747502366670982)) (lf 11658900734477227884572) (lf 8389369941)) (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 14631223350) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 196819964149830)) (node (node (lf 119307817394327) (lf 3359063) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 128107132035269) (lf 139104396091627)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 31339772813353) (lf 132505178579145) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 15704662122) (lf 97318121824421) (lf 97318121824421)) (lf 139100905971885) (lf 1135028616763637916)) (node (node (lf 46731190509587) (lf 3506485) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 1117024664621449384)) (node (node (lf 7969822190145161576584) (lf 3506533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 120410416455883) (lf 9298240007368016167084)) (node (node (lf 12013854883) (lf 13422362629) (lf 12013854883) (lf 12013854883)) (lf 12416639129) (lf 981901281160872082) (lf 3080313))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 7181459491)) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 15705260138) (lf 16040452263) (lf 16040452263)) (lf 117111747289283) (lf 131407546245291)) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996881045) (lf 6241787981) (lf 140203773485263)) (node (node (lf 88255274414894044026257412) (lf 2080773) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1531963) (lf 121510599237781) (lf 1153058410315055288)))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 15301927012) (lf 30239724216359) (lf 30239724216359)) (lf 855787295844155546) (lf 136354006106264)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248526513) (lf 125909316706469)) (node (node (lf 819742003734659206) (lf 3195211) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691421747) (lf 113263053914246) (lf 68726792478797)) (node (node (lf 14832607389) (lf 3506553) (lf 14832607389) (lf 14832607389)) (lf 100617327796375) (lf 16040714443) (lf 132507057856721))) (node (node (node (lf 1351813) (lf 17249018097) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 12215001142) (lf 26940786663461) (lf 26940786663461)) (lf 12685107357) (lf 68725718556749)) (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 196819963920422)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 128107668971721) (lf 130307900350669)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 66524279136297) (lf 1080978823225868432) (lf 2023651))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 16644186232) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148527) (lf 663585)) (node (node (lf 46732801155093) (lf 3424567) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (lf 55530505150531) (lf 1925227)) (node (node (lf 155033018785810) (lf 3424615) (lf 155033018785810) (lf 155033018785810)) (lf 11363446580124630417428) (lf 129207314784459) (lf 9298240007367613317292)) (node (node (lf 8338730055520019054755) (lf 1785861) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136901614297241) (lf 46734814781461) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3358995) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 15772442819)) (node (node (lf 7822122132367603810436) (lf 3309887) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 2080986) (lf 62125695688745) (lf 62125695688745)) (lf 125907840344261) (lf 131407411962027)) (node (node (lf 6241361947) (lf 3441009) (lf 6241361947) (lf 6241361947)) (lf 828761849185206420) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 11584834534455804051482) (lf 990910679573217428) (lf 68726792364093)))) (node (node (node (node (lf 1597575) (lf 140754603131070) (lf 1597575) (lf 1597575)) (node (lf 3691307043) (lf 16107233392) (lf 3691307043) (lf 3691307043)) (lf 33539064504365) (lf 120410684874907)) (node (node (lf 1450129) (lf 3457315) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (lf 855787295642878112) (lf 130307497435301)) (node (node (lf 10330428900450345598996) (lf 3178833) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959873587) (lf 12101424440460528091144) (lf 62129722662957)) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (lf 135801968320663) (lf 5436448841) (lf 141303419314353))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 13422960712) (lf 26940786663433) (lf 26940786663433)) (lf 139100906021045) (lf 121510733455517)) (node (node (lf 14161207443) (lf 3211569) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 136904835899593)) (node (node (lf 119307280490633) (lf 3408225) (lf 119307280490633) (lf 119307280490633)) (lf 33538930286643) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 2886000675) (lf 11274616837) (lf 2886000675) (lf 2886000675)) (lf 66524279119897) (lf 5704933395) (lf 1859763))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 2080913) (lf 97318121808009) (lf 97318121808009)) (lf 12819325103) (lf 827491)) (node (node (lf 83418980840616371454885892) (lf 3211577) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 14631469140) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 3359083) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740197) (lf 129207314768067) (lf 7584210991)) (node (node (lf 55528357404707) (lf 15704342533) (lf 55528357404707) (lf 55528357404707)) (lf 101716973658265) (lf 1531270608053633044) (lf 136905775456441))) (node (node (node (lf 1433745) (lf 3227925) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12819341497) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3490115) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318524526761) (lf 138553766936676) (lf 97318524526761) (lf 97318524526761)) (lf 8412634141899923931268) (lf 1071986469458690218)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 31339772796951) (lf 15906480331) (lf 62129856946225)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 105016045559987) (lf 680007) (lf 1711436585126035516)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 68723570860061) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 17047126068) (lf 3288703013) (lf 3288703013)) (lf 1153025970560958624) (lf 1062975421309026468)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 128106595147973) (lf 68726792429613)) (node (node (lf 855771900802187414) (lf 3473789) (lf 855771900802187414) (lf 855771900802187414)) (lf 9076626847213796245654) (lf 12396716465226405969936) (lf 8892402629997261095088))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 1786001) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12685058205) (lf 139103053717661)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161600707) (lf 136905372803241)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 1663051) (lf 139104396091565)) (node (node (lf 11476967587) (lf 12214255621) (lf 11476967587) (lf 11476967587)) (lf 101717107974313) (lf 14295916739) (lf 16712130743))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 102264782405656) (lf 128105521225897) (lf 128105521225897)) (lf 12819292319) (lf 876643)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 97926681115943859833552900) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517816152213) (lf 5436448843) (lf 132507192090831)) (node (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 16711622825) (lf 119311307530389) (lf 141303956054201))) (node (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 12819308721) (lf 1603340847750594628)) (node (node (lf 10256632912558071889926) (lf 3293509) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 1941613)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 11437260579666835947542) (lf 14832738501) (lf 13577312605488510795824)) (node (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399648923) (lf 188021991850006) (lf 141304224522429))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1785863) (lf 1368103) (lf 1368103)) (lf 102816351084699) (lf 136354006204616)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 17047027752) (lf 129204361715875) (lf 129204361715875)) (lf 12685090993) (lf 128108474425541)) (node (node (lf 711652314142883974) (lf 3457353) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686377) (lf 138555109113976) (lf 16174686377) (lf 16174686377)) (lf 113812943986883) (lf 68726792478821)) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (lf 135802505339063) (lf 14027448519) (lf 132507192074417))) (node (node (node (lf 565253) (lf 141304224751857) (lf 565253) (lf 565253)) (node (lf 819750800968704134) (lf 11275477032) (lf 819750800968704134) (lf 819750800968704134)) (lf 11658900734476825231388) (lf 6241820701)) (node (node (lf 82814444134824463330082835) (lf 3506473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 196819964149798)) (node (node (lf 101715094462601) (lf 3408215) (lf 101715094462601) (lf 101715094462601)) (lf 12550856883) (lf 128107668906181) (lf 132507057873101)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 31339772813337) (lf 941365585509941392) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 16107044881) (lf 92919941079177) (lf 92919941079177)) (lf 139100905971869) (lf 1135028616360984732)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 14631370824) (lf 7449485359) (lf 7449485359)) (lf 46734143692867) (lf 1080992018976014504)) (node (node (lf 7969822190145161560200) (lf 3539301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 15235080355) (lf 13422862408) (lf 15235080355) (lf 15235080355)) (lf 16711622839) (lf 1744981) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 128653061865496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 15772459235)) (node (node (lf 117110136316053) (lf 3309885) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 16107913328) (lf 16040583343) (lf 16040583343)) (lf 125907840311491) (lf 130307900334283)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 6936804533563976614036) (lf 7315529805) (lf 140203773485231)) (node (node (lf 88255274414894044227608580) (lf 2080901) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 34638710399027) (lf 119311307415701) (lf 1121531562716496056)))) (node (node (node (node (lf 1597573) (lf 140204310388927) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 15704342535) (lf 3154452519) (lf 3154452519)) (lf 846779546229620890) (lf 121510733439179)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 17248526497) (lf 130307766132933)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 1646665) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642742935) (lf 16040714439) (lf 132507057856689))) (node (node (node (lf 1613957) (lf 1157564759124410608) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 12482723857) (lf 31338833174565) (lf 31338833174565)) (lf 16980091067) (lf 68725718556701)) (node (node (lf 14161191059) (lf 3244331) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 136905372803301)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (lf 12550824083) (lf 128107668906121) (lf 130307900350637)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 66524279136281) (lf 1728595) (lf 2023635))) (node (node (node (lf 6198790635083801870468) (lf 3178761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 16912449553) (lf 101716168335497) (lf 101716168335497)) (lf 174826577149998) (lf 6241787937)) (node (node (lf 46732801187861) (lf 3473719) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 55531042021443) (lf 61030211084331)) (node (node (lf 120407194837147) (lf 3457383) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 120410416439491) (lf 1957999)) (node (node (lf 1351717) (lf 1785989) (lf 1351717) (lf 1351717)) (lf 12416622761) (lf 51132995510293) (lf 141303956300009))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 17046896664) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 15772442787)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 125908377215173) (lf 131407411765419)) (node (node (lf 2214830101) (lf 3457393) (lf 2214830101) (lf 2214830101)) (lf 846776247694688404) (lf 14027432139) (lf 1144046262788145326)) (node (node (lf 99517413499043) (lf 10201653272) (lf 99517413499043) (lf 99517413499043)) (lf 11584834534455803985946) (lf 972894631594852500) (lf 208915598770268)))) (node (node (node (node (lf 1335443) (lf 140754603065534) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 16643981319) (lf 3691372583) (lf 3691372583)) (lf 33539064504349) (lf 120960977617098)) (node (node (lf 1712273) (lf 3522851) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 1153025970829459632) (lf 1062977070778040516)) (node (node (lf 10330428896601853558792) (lf 3211601) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691405347) (lf 1477220814650114056) (lf 68727060930637)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 7010591510958326464662) (lf 62127843418185) (lf 132506789224625))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 139100906021037) (lf 139103053766861)) (node (node (lf 12013756563) (lf 3244337) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 14631256122) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 136904835899561)) (node (node (lf 119309428007061) (lf 3440993) (lf 119309428007061) (lf 119309428007061)) (lf 31339638579237) (lf 8560262138234951729288) (lf 132507057823949)) (node (node (lf 6644129827) (lf 11275378728) (lf 6644129827) (lf 6644129827)) (lf 66524279021593) (lf 680003) (lf 1728691))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (lf 12819325087) (lf 7181475939)) (node (node (lf 86321931657363) (lf 3277113) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (lf 101716973740181) (lf 981897982156300482) (lf 7449960495)) (node (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 136901614280873) (lf 1531274456545656852) (lf 136905775325369))) (node (node (node (lf 1695889) (lf 3277077) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 109962437656616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819341489) (lf 59930162520101)) (node (node (lf 1677910035) (lf 3178821) (lf 1677910035) (lf 1677910035)) (node (lf 11879702701) (lf 17047519332) (lf 11879702701) (lf 11879702701)) (lf 8412670170696942895236) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 3391859) (lf 6241361941) (lf 6241361941)) (lf 30239992635415) (lf 14027432133) (lf 62129722499121)) (node (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 105016045559979) (lf 679959) (lf 1711436585126035516)))) (node (node (node (node (lf 1089541) (lf 17249067261) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 2080775) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810925) (lf 120410617757850)) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 1153024871049330848) (lf 1062977070777794724)) (node (node (lf 84122774184073) (lf 3473749) (lf 84122774184073) (lf 84122774184073)) (lf 12282405043) (lf 128107132035271) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 9076653869361651826838) (lf 114912858317001) (lf 9445818464107209818288))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 15301640209) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16980091061) (lf 1135028616763703500)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 132506789159081)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 181424519471170) (lf 139104127590605)) (node (node (lf 12013838499) (lf 12214902838) (lf 12013838499) (lf 12013838499)) (lf 101717107974297) (lf 14295916691) (lf 17114783927))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (node (lf 128104984289417) (lf 109961363914776) (lf 128104984289417) (lf 128104984289417)) (lf 17114325175) (lf 811075)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 112713432342723) (lf 13355938164155175485482)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447589) (lf 5167996997) (lf 132507192090799)) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 16711622809) (lf 121510330785989) (lf 136904835801273))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 17248542905) (lf 1603340847750594596)) (node (node (lf 87421443301523) (lf 3342661) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 17047568490) (lf 16174686383) (lf 16174686383)) (lf 4899528771) (lf 62129722712165)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 11437233557518980268054) (lf 15906480325) (lf 1657386792661942320)) (node (node (lf 8412490009117514285188) (lf 13422362631) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399583387) (lf 136903762026697) (lf 139104127525053))))))
set_option maxRecDepth 524288 in
private def p2447202 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec60b4ce3900a200c31e8c5499c30d341a783a30826127a5fbc44317ed337e2bd85770d2d33761e1839899b72dec2ab4b81902220542318b8099b315f42794cd78afa13e266ac05f00c2025c3a587a299a3333439f874119a1334e666873d0e7633465a8806f199f110c4024ccd9002200c2208b5099970ec4664c0450235331e0c9819b09352d4631c8b50998b16342c287a099871d842d187a09983117c40a4cbf887e0daa65ec7b30bdd32ee18384969973138c34d4cb796e61f1261cc3a9187132d62d78cb38baa32c648d8caf908632b64c287c49957312c3e24ca992e2241a653c517120e211c4c587c4994b1bf434b4ca38f9230bc650cbe11309327e15b806e993b0f643f24c9b87b21f8a64ccbe10bad325e16e8228992b1d6c5bf4c9393361fba648c9a3127924a64c4892898e7268c49249b5973a24f2452c0f3136a277407c89bd18e622925ffc86712ca23aa452c0f9114a2ffc4de4c3183f21acc34c48a581f226f44da89dd01e627943e4845f180e26e40128023004226144c58843108e22fc452834d06160e6c1d083c3040e30c2647c65d18c7140c3524c418cce1ee261cc02500460c345fa4c19879e30e2602c3cf18092fc6013802118fd2ece013802318312eae190842906d121ae1e7830709292106038884110d526d607c89bd0f7a31041d18c63176626e41d889b5004e00943f18bab0d6e240c4e888430caa2fc2646c41907d9322e4a489a31201310607980f9137a318c5d989b9078e1ef461a89c1061e0094011834d117e23144218849120624846204bb381f226f407987bd176532263da86f4990f056c30f4c8598ee2742641c7a90ba9193e327851a99030c341a64c7f8b36146a63ec15b082131ee39b806e915310fc402484b909622a2451c989114531e65f68b9898ef009c0128bce98eb13bc34b4c73876a26e45ff8bb39766301a62ac73b18a931c63df845f180d31be58d88c098db2c6c48e4c6b8caa1a92634c50318cf19543554bab804e00843608baa986b114c61a4c65864e11a42054c63904627925dfc7bd177d3186171808498bf24843f98849133d31761e087e491c323842124c5b87a61f9262cc999117d315e4cc893e98ab1cf40374c53931a314649d8882989f1aec3f04c4d89d617aa625c845130d221e4c8888698932114623c9870f8d2f7e3608bde988b104c4024c438642102a61dc327187531060138021185e1f944e485ff175530fe3888b96987b19a42de84e90a86130a61dc42f081530e6183849c986f10d42054c35864e0e6a619c3650d3930c611f89b4985f009c0118c26985b262c615cb690d4d30a6278806e984f16c42ea4c258f7a0c7c1e0839a9847211c4524c218aa6187a60fc4e50bd530763a0806e98370f743f14c198c4a175a60bc63b100130563e587f318272614608c999132d303e1e987e2981b2ccc45e4c0b88b22c9a604c8431295301e18f83bb07352eee5dd823e980b0c1c24f4c0397520d22600c5550c3d231e42588c697ff1efc4f24bfd87ba0c1c1344bfb9236210c5fcc9850f912fde220806e97eb1f2c4c28999117e0d325f9c84912412fc649f868097df20a43f24bed8baa2fae4a18971123d2fa61a68be792422f9649d88c497c7240c5f0c99912352f7e1eb87e697bb2d6c4614bdb879e07e41314bd98d7e1ae44ec871113a12f5e3528bd5973a260a5e9cb730f952f464c3898912d92f3e32a8680979b241c4b8898a97970cac194801c97930f1c3f148d9909a23625e3c30b0f552f1642689830f952f0e40f880097830094011834c977f0f1c3f24bbb914a211c5dd4bbd89de14ea5ddc98b0f952ee64248908976f1cac4014bb58bfe1f825d9c45f13c92ec61e98baf905a1f8a5d6c65d0f552eae4e285030a2d2ea63e58b7196e222fa5d3c43f093d2e9618f87bd07820e725d1c43f10052e86187841906912e7e18683a504220d3435588bd173b268c4a44b9b8afa01ba5ccc4d50d012e5e32a867e972b13c42f3836f087a2e4e21d806e96f715cc5bd4b91894a157c29f84db171f242c4c888f6971b1a6c34c857f0e7201ba5c5c69b0d3215fc2794b818b1e2e025c4c28b0df52e1e32b86ff0db12e1632b87070dad2e0e4ca8955934625525c0c2e701092dfe3dd882110212df62ba82af00dd2dee2ba880096f31edc1fe861896ef19ac3dc4b758ec220744084b73927e2dc64cc898496df03ec5914b6d86f61a9c5b5c8cf16d325c44a74b6790c201c25b2c0bd0ba52d8e0e7869c96c302f41a64b5f82b618625aec45708152d6e423894296b303e41be4b5784220dea5aac5d1109a24625a9c69d0d2e1adc0fe4b2d909a2cb259bc00903be2cda5a8c63700dd2d3e21c8b2a969b0cb4197801c96971bd437d82bb0aea01ba5a4c7670eca0212431c863168f016c5a2c83710ad2d0e3a886a6968320c40044b3f8cda155437c4b3d8cda19bc00e4b3b819e2ce60048b3780b620c44c88854966b1f2c1bd89831667268c4644b31909a2cbe4c187c4965b25243524b2b8e661cc40374b298aa6185a593c3210852102a592c5070a9e130a591c215042e2c860048071106a264c4314b1f90c601c258ec7ef163721144cd4b198f561f1c4ba89a313052c5e25c84b50de52c561e48144962707cc192835d003a13a42f74b1181ce17ba587c1f90d352c360ae800b00dd) (ReplayFast.packedGroup 6 0x21244418983109a23240ee8a29148a02f468f80f91ad93606269867c9aff132427f85169afb16dc5a04d1f874602540498117022a08c41dd8a2d0702112c24d864b14aa207c68f8a509ac71fd42ee8a4d0d52289c0ee8a29039e357451183b70f96260c4c6884d109223244418d6306d20dc4185831f017a28b407c837f0462045a6bdc43f1451358e20986a9144e077451489971ab310fc6ac4d5d8126024403989ed01ce0db409e8325063e04326accd5d14891fd6522891b127e265c3548a2703b6074c0ee8a290bba25dc51c8d610cae28e42d88bc7039e182c6b185d10ba619ec05e836d06de356420987f514a1358e32b85b1178e27a44d580870c4a189c528805b10aa20cc4188d591ac60da42678435001228c418e87aa9ab304dc1df836f1ab228b26bcc6250fdd35de3108d75898a17c26b9c6fd100d35c621f836e9adf08443554d6d877628b26b5c5d50c4e35a62d985b51671359e19183250039358632b870909ae19f22eec6a9144e07745148977127e246c0e785dd1ac229146b18a39148a195c33e86fd0e0e1bfc5288a491aa635963198a3c9ac7195c2d88bc70baa02f41b64d61948a195c3ee87df0cfa33fe04b80950dfa1bfc67f4d5f8a0617f26aeca5111031c1c3f845dd8d52289c0ee8a2903a6076c4bb891b039e291432b89e91356021c02e89af0bba28d42ff86051472288c26b84cf0b6222042e9862700b621544198831001202640768bc706da0f0451683190f5522064f489ab010e03040658b388bbb19ec26286a9144e077451481d303b6265c4bb81cf09aa134c2648a39110229241e985dc9aab08441bf45dd8ce601cc030805f00ba17742d78d55147a1d2c3198827100a17c421a80e11ab705746724d4f8f761ee22eec6730c06291432b807500e627b4030805f1a9e2f1c3a5836d06d217740708435020e28c43d58315145a1ef41ce87b9038e088a6aac9e91356021c2dc8009147a20c4419885500b6355452886331aa5355631587ee9a9f2f1c1b683690bca104c6a78d53904e2002440c6a9144e135451c86031446011426484d30cf6077451481d303b6265c4bb81cf148a195c339806100be1dcc2cd87471102354c5168bc707a635541b48a511ab310d45188d57862a1eaa6aac7ab0fe20c2c20983689aa70f0418f8369082610fc6a7c7f114a122063018a23039e27a44d580870f5216e400488311066215402d81a107a6353c4408a2d063e0db41b485e508261fc46a8c80114a1353e51181cf00e627b44408a2d063e0db41b480e1020e11ec6124881875603e408c887f1102213442288c912da0dfc11687809a9b195c69cc6ff0cf920d64c98834930f1d3c40c486390c601c247cc0f90bf9215e43880d4906f03e41bf46a9948a195c3548a490dfe1d4441b483d9916144a41bc22b127e073c4f489ab012a0244043867d11f229343e28983130e26344268845109225244b688830d4e1a943bc877b040e06bc25185630a220a741308857074628a40f083d5077a226444d889f144628b44198837107a34e4418885111fa002402584d90182045a47cc4c511f228d4699c503165b166c3bc8b2d12d123e604b8095012201dc03a89ed0d8209941358d330a69215e115891b117e27a44d580950122021c3e28983130e2134422894912da1a9c35287790ef6081c25185630a2209841d18d4d106e20d442b88f90012016c26c8313018a16d41a581790ba535361618087116a0bc26a5c30d06f91aa6354882514a9351e1eb826a8d53073c5228657012e025404886a90dfa1e7c3d1874f0d7a1afc5268d4704c2081c5984d49812a024c1d48d049a8f293451a865707461f2c4c1884d1292318a69fc0c9069534d60668c268d5324fc0e78a450cae19cc04a80910cfa131469a8a3509aa28e43548a4d1a7e0e8c13082071a8e2cc63538b311291351e1d18097012a024c030805f0e9e1e7c52a874b1a8a28b41d48ba7145135163df8d4388be204a69fca450cae073c2628d35146a135451c86a9149a025404887cb130621344a48d3f04c2081c6a04d3f948a195c0e784c51a6a28d426a8a390d5229343e58983109a252446484c918c634fc6a0c5030d5534fe1e18a2d1a7e112c1e783db1452288c1868d3906f934fe52a8d3d8e9e205a69dc5e506dd34e64f489ab010e03d459146a9812e025404886030d7a288c3d0826504d6140c3a7820707460f2c1eb86a9145a28a469bc94f061a03e442388cf06fd34d604b8095012201dc03a89ed0d7e1e84132853504d61d3c10384fd07461aa44a4884d13061f2c5268d33879608a400d850c9a6309943a78d2f840e1a9a696cb6f145934ae3b8879e9a53215402d4d27812a024c1d183a9092a114c5164d258826348e67687f29a43304c3e44d1f812a024c24d8495104a0e8c5248d1d8f92346e3808d19963a261a68bc459093534563e28a4c9a27343451a4d118b62343e06685d29a1b135433e4d0b89aa32dc33e4d09876a1f225f6cbed0cf92d064198b409a0f1c1c3f74d0599f228b2681cb1d123934063e280cd19fb33f44c64cff8f46292267ecbf30ba533ee6778a4c99f3117c24e4cf7819a0d2a67ac4d519e719f458e894099e31c04677c7ef19db32bc4cb4ceb89aa19f45f585d099d32f7433f490b9322242a673c4b50ae213e2672c5bb0c31305e4158ce317ee)) (q (ReplayFast.packedGroup 6 0x382607381469c0f34643e34e0588a628c2701c3c70fcd37ee49f8b9699f30254049881f19f12d9e3a8865d0d4920ce419821716cd2e263378b88992319541d1881b078e11d4516880304220c3437e8dfb192237ca700c327081137fe37e88029bfb112c4094db189fa36c26fbc0bd1bed37ee464894906f61a9c225874f102537e6070836e9bef13142f74df59b9e1ee26f9c1dd172d37c626285329bdf1bf433e4ded819a0d326f5c2110d4d37a61ee8a269bcf0f345114de58422378e3d586a7181330244bb4de1931223326efc989129937761d487c699fb33f43e54ddb812a024c1d18ba69bb3017c4d781bf03f9375e4968dd5927623426e9c137025602ea6e8c84d12ea1eaa6e7c017003219c26e6c4bf097214d26c6c097012201dc4f68061135e36326e5c5331b93140c51a4d05812a024c1d183af1a09371e05e8db89b8b104c3f94dc3885211ca6e0c1dd179d36fe27e85329b7b0f4c5144c5d8f7a31726ddcc73130536e65fd8da29b6f01cc02e80b902bd36d603989ed016a041a6d9c05d135e02bc0774da988ea1f92695c097012a1d6c392879e978f291432b82311a5636a433f893d109a25d44a48a550f7619cc04b8095012201844d788210f421d3c35284fd0a0628d42ff8535147213e425b85b109722f1c3dc4daf898a17743f74da98dfe36a45244d2b9a5629526bccd79147134ae1188a450cae34ac33f86ff14921aec51a8b991b5e28e2695c93d109a34ac35d8dad1469367e2d885d09a571f4c3ec807700ea33fe3b68810928707043dc48478462291432b867300c2017c69585ff147233fc3ec86bb14921d1c37f867f1286211c48f8da30c4218946a84cff948a295467f881b14a21c1c6cf4cff9a5617fc51c85b10462291432b8673012e0254048806100be33fc33f893d128621344238949123e368c2ea86210c4a1314528853509fa20043a387a11b631d3c3524d2b946a29141188d2b1472195c6d78a490dfe166c33f893f108625ac52a87bb148a1bfc6cf87791b1236aa6d7ca55046229146d6884d127a2e5c37e870714a235946ac4dad8a0620843dd8a450cae25243528dab8e9e20426d4c70719fe209c5284d2b8cae36aa1b0c231148a195c05e8361144636a451c8d2b0c0a28d46d5c5b109aa31e26d3ccb7173134ae5268a4504620d845118da9017a34ac5288a390cae1f144c28843123624fc6d1867f0c42369a6d4c0bd1a56294432b86030bca29343e28985108624fc33f8da78dfa1bfc5248d5914a9367620988069a57195c3838d2b1472180c6cd8a4c9a5718943f788459336211448e8da286c308c469583611b3a367c5264da587ae1f8a6d1c5b10ba5367e52286570462294433f893d127e25044268843108a25244b5899b0fde189451c85ff146a35dc5228d9f1492166c6d0c7510ef1367e030805f0ce61d2c5228657012e02543cf874f18c5215602d853f121621526ceca450cae366e65b867e9b331f345b9867e9b2f16c458c43619b2e0d846cd880500c201746cc4d9b821e0d846cb807700c201744d788050bca03b400c80af0156361a6ccc5e50c81365e6cb88291499365e65b8d2b1b2b08c45228d938cae19fa695ca450e0e1bfc5288a49105634aa6c3c5590c3d34ae1b086fd148a1c1c52886ff149233a404b809500ee01d46954ce9903a200a1b0ca4519d21c1c528843f06c1356640e880086c30d845268413017a08c451483b51aa72ea41a84ce986c2293420980bd0462291432b8d5314520ed467483509aa7104c52286570cfe2504422899b1ab10d86209810f0ce6291404b809500ba26bc6c383610dfa1bfc52488270f46354c3e985e501e203b41ad8017003202bc33887b886c3104c6c3810f1b120d826c7c93d0cfd0d861188a450cae0d843e9867f127a21344a48d8f146a140c3528d918e9e204452a4d8f8fa61f7c03a89ed00ba26bc2ff86c10d7603c40768a2714920d6c00b80a90ea21a9c1118211073a28b26c6c4f90a1a14d21b0c231148a195c33f8943108e230c1b087e31b171eec52a4361882602f41d1836106a228a26c4c81b14a9361e1188a450cae294438388811b0b266c42289410cfd360e63687f69ac70c545ab4d1f96362202118c831149a08c41ee83d3144e07745144231948a073c32b82311086252c4188a4d1a3e289c0ee8a291756358c6b68d77904629526b6c095012601d403987e3093a1ef43dd84729ac729140e786570462210c4a58831149a347c51381dd145219cc04a809300c2017c3ec849f093a10fc528874b106229343ec8a270462210c4b5894b148a195c04b809500ee01d46b18a490f3e1d3c3b886a708be08445164d638e0e289c32b87510d4e08b43bd4d1f812a0244130826b040e1af45a18a4896372c6c4a04caf87820c7c1b448578b361de2424c59b0f0120c665782308feb10bc51846a98776127a118ca450cae24fc4bb89970d52289c0ee8a290fea358c118841306c20eec21f8429145a294451887071aae19f43fb85af1aed177631085f084631aa45138d6303ba28a411883d1144508c62ee8a4d0d52289c6b183a30f96263442488831306213446487f50b8e077451481d312ee073c522865713d226ac6b6836f06160c7c5e38a2d0b6e16e407c837f0012347c1188831023220cc0b788569adb177452686a9144e358c1d187cb131a) (ReplayFast.packedGroup 6 0x36b23eec7dd14923a8c3108b130bfe28d44a686af14822f1c64a8a54929b29545288097012a20845bf87a30dfa2c744a68e3a96271f745248ea30c422c4c3578a551cb71eec41087e09627294452086551cc228d42818b131cb61a92730c6bb1cd5396e4a58999132e29545bf875b1b97341c5224c5d8dfa1fba589c74f16fe29523eec7dd125735dc7504909840e1aaa3eecea30fba294451e85bb135e27b43108e61146a166c2818e5b148224244a589491332268c49f899712d22404426877918ba291437e866714aa1a5c34e87bb0d6e2c4c3dc49099cc228d42818e5b148218845288ea3147a1f742dd89af13da1a943298dcb1332265c49587ef12123aac3e786fd0d6e1ee434e8b13962637626e5c9271b9539863108a511d461f7474e8a410caa1c4472d8d2d098a33ca72dca510e2219543108e239c461a926e5c9e90126024404389ab0d5a1a943d2865f0caa29047308a350b363a9c2fe8a2301e62dbc73d81449a5b025c04884fd1b9531762628e5b148224ce32a8e38925718845288ea3147a1f747508933121327a404389ab0fde1c445208e611cb628d448489070a0624ec4b8895112561a9435687a50cbe17f452a8e291a5924ce7468e970b7621343f78a450dfa1c4452086b50cce1adc51a869d144e140c49986ad042228b43de8c5d1bb21ee2499c59b1266288c7178dd91d4b362c3dc4e97812a024c3d287ef0fe61c442098a410d6a1adc51a8a270b36140c35289491346240428c804514460f7c24f47dd94a23a8c04a80930c42178c30185ff144628d42cd85031d4a1e943ee8ea10d4a252c4cc89970fe63a342098ea88fbb025404887dd0fb23a344cd8989120a253428c86ab008a081c74b4e8d8fde213437e87111d1a2912752cea30bfe28d4281859b0c06288c2f18a510c423a9c4cc8997126635dc7524ead863e0daa755c6530caa1fbc6528a409d4b140c7508eab0d4924ce4a4894f134625c4499890112563a92755c0950126194c32a8a410fde1fcc37e84130d2e3aa63ef849e9d4f240c49389351d4b14642fe811182221942751c05d00c2191a422c0cd10893a863a78a551d3f1eec4084d67935e27b46b34e9d8bfe398274dc71109aa31b63f78c6d0ba124764c4891c9d3336243f04e9784d2289a6c2cd850fdd25064c489409cf70f345164bcb9cf62f2c25d861e9bab37544844e9590462052749c8230fc93a464cd8e8f93122412709c44b1c25234e47888d297af2f5c3e24e8d9482199c34b4bd78caa2f5a745c0190162361a744c81f10293a1e0fc82609d0b01cc02e8e83816e0572740c7510d4939fe06685d69cfb1ee45e5c9af13da2f2a73dc07300ba0c9c195815c9cf319543888d0c9cef1c443f74e75864e1ee2739c3db092939c6058840a9cdf1d445224e6d96d224aa735c097012227b403b85390a7613842864bc5978a2522648c7bb102a1eec3f087e5148239ac3608a2707a632445144e6b87ba1b1a734c71119dd399e09f8a229ccb11ec1b44e6386423102730c6b51779397e2628e54977b025c0488bbc9cbb25c44b74e5b898a13bc51a8e598a06166c2894e5790361eec40187e508ea2052722c07500ee3912725c07500ee392a72ac7c519421742729c3250f7139463588c749c9f1cd404b8095104e393635787a297cb1f2c4c58971129e38ea490c92117ca0d2a725c6670ed939262818c6a9c8f1bfc6c94e43874e390a5d3c09501260f4c5d34e458e561db2721c0f9019a0c346d1837d1c832ccc48c4831948a1bfc4188d9286f30de43564e3f86fa2dbc1bd486590ca01c271dc74f1c36318a6edc3a31a92376c5144e3180e2219c4b28891034536de18f87b8969b1efc40f8cc0927324ec49c43fd88b20ff2426c7010fdd210e00c815b1b0d0ff64118825149a0ff43108097012201dc03a89ed00be29245a687ad0f622024204840b04da36dc7188a45051e1d4432e801b037a143471d8a510ff618cc51c85b10f8a260c4c2884d1086252448d893f191e174451a84c50d3a14cc52088311c7b1bfc33f4e3b8e021fbc71acb830db138c65a683fd0f62102c52687ad101210246db8613012a024c3798e310f8e0e8c24a4e318ff6294437e86211a3136de03b807500e6018402f805d02be005c00c828f0aae1bcc3fd8644969b0ff403a807300be017440c8b4d0812102c71a815f1b6e005c71887b89c6b18440ad8e350f7138de60987f8969b293440c881f1699384e079837c880f1edc2aa8b3f080e187a5a6c32114520c9c51683a913da26bc5a687b70c42018402e8a510c8a38dc2aa861f0f8e101c4c28b3f10861bf47094e3780ee01d43b643fd80ee01d44f6806100ba26bc3fe8e370f621edc5a683fd10322094322861f0aaa1db271bc7fd00ee018402e8429145220944118a4d0c8e19142dd8e370ffa294420986210f7e28b41d48c149c731c4433e4e3790321ee471a801902b6187c20886ef0ab138d603b807513da26bc59e876c9c6734bc1cc4e318dda0a3a717c09301220f643018e089c5b16bc3dc4e2b8dfa1a62714c823012a024c22f83c70939389e20c87f29c4b1f1437e8d189c47252442689950fdd388635f8a269c3f03e46aa4e1d948a1d6c3cf4e1b8eb6386632e8a449c2f1bf47034e159086384e4cb87ee9c231f1c3888d189c1f19546b74e0d973a2652705c9a312d1))) (q (q (ReplayFast.packedGroup 6 0xdfa76ccb3d154623347768a8f061a1ae451b89c91472272c24a819f1dfe2b741d487c5130a260c4c68999134624ec45f88c911063c0c1358269039e07dc1038349069a0dfc0ba80f901f6298406981a910ea01bc4c0855b10b2016c20f8adf103e2b82466cb3d15462b5c76c8efd082610a4217848f151e2b7c18688cd1d7f2b7475f87c5130a260c4cc89a3117e23241a48eeb039e081c135837f009a03e453048cd967a2a8c1868ad7105a3c2456d8a610e2203e41d387f11336262446088cd06923c161bf81cf040e098a77ecad7167a2a8c24a819f1dfe2b743e2898d1276220c7818ae1104a3bf456d4ed98d821afc56e8adb0f8a26144cc89971db22cf455186c115ba1f144c6893b11061afc56d8495033e3c0c5708efd903e3bf456f4f038086013453080f9075e046277ec7111df93af659e8a051d7a3c143d88f0d091a39c47814f0d8f5a2cf45518eed151e0c3435c8a051472272c7868adf1e16104c216842b00de13b466f86970d361bf40e787f113362624460834907520e9c56e8a610fa2013429d4f05967a2a8c75e8eed151e0c3435c80f3140a272c78282fb06021234738810d0212065c0268f0915ba0ea43e38983134623241bf820704ce07b400e866909c62b8440c840d051e1b9434b4f05967a2a8c75e8eed151e0c3435c80f3140a3bfc56e83a90f8e26144c18999134622fc464837f040e09a4775804d092a064c0854eff90462b8275ecb3d140a3c142468e71021a065c75e87b108153af6782848d140a2cf47388109009a0c1c56d8ad71d7a3c2477f8ae09e0b3c145704f0f9332265c3f84f0d885e3c2e24a8e7103260432784c6050fcd3c1e15584089e0b2b5c75e80f3167a2a8c4118825103e2b7456d8adf0e221f144c289831332268c49f88c9172e073c1318bab040e2a3c18683a906fd3c0e086819708153c063888ade9dff2b7440f8adf0e221f1477ec9871dd13af63608add0caa1afc56d80f3167a2a8c1f2822b146e280c570881f15be1c443e289851316260c4cc8971134624fc4b788c90cfe073c5d58a8f061a0ea41bf837d042e3bdc75e4efb842a19843534ef98dfa1a7a77bc75517ff01c45ff844e9deb0a2c2044ef388163b9424a4ef186421022777c413039e0d22775c413091a3baa776c1f917553bae1a481cf04c539c61978e709dd319544c2898b133225c449f896f129e19fc3bd86a7039e0bac773c20704c13b960c8817b03553b2e76586a4967b2cf43df8ae09dc71314770c5930a652cf659e8add1d2a2b8276fc6bd0fc53b7635b87e29db7104c3f84ed9882610bc56f87110fe13b5e32e8eaf1c161a9a76ac7791c17382c4a44ed3849a1272768c6c10fcd3b3e2a884c2967b2b841e183270732081c59e8ac50a061f144c58819169325c43a7894f0d592cf657083c3064e0e6410e821f040e30d45028a3913961f144c2898b133225c44cb894f1692065c0828c65082230ec40a801d082610b42158adf104a1fc4037828f15b61bf438884df167a2b5c35c86969693281451c88190e9e2d243538ecd8cba2b62765c7a50bf93b263bd8ec78fe23b16608896a9d8713b434b4ec1882210240bf8b4a9d7f0e8c1d48a8f1beb10a424a4c7b854a2d1a3a2c73918f51d0e3a1806d0e8902e605c8df49d7b1c443bd8b97053a3aee178807110c222ca75cc67f0d06196426c4eb780d601a43a34eb58b7618cc4028ce5073f185c15d817f16f601ba1cbc39f0f620e5a759c63d0c7601ba758c48908f60e62757c59b0ea21c043bc4eab8f8e2f543554ea986da0da40c480ec9d4f1174081839a97172e2c017869a9d4715ec2d34ceb8caa33aa750c6bd1b493a664bb87aa9aaf07b434c4975934625d46ab4b5584222d543524c61807e318274bc76308d6204a746c02b005e17ba73dc1dd09aa3242730c6af0d3d395e187830d153d393e21788049c8b07747228df298130c3c28187ab18121a92430c99110c139165ee83489c8712d42ac4e3b95d217fc56349b58d4a26d433e4bcb805600bc2f8491b88b2206243eca3d0c6628e42d887dd149a29044f480871356188432a8bcb0c16043c71d87c51caa26144c58983099e26644b889a31236253c49285d30d4a1aac2fe82d116de026c03880fd10ce259443e4dfb933237ea71dc4fd147a18cc3ee8621149a2f2c303860b147216c452a8a410caa293404b80950126024440f8dad0f9626144c18999134624fc48d88bf1192174c71d85d1017a131429a86c507b6127c24e813d19f210fc22580f3145a352c5144e3b903e34ac118867f0dfa33a4209843f085e28a45188ddb861e0d226d6c81f1bb532462e88beb0d012f2e5208a3914aa19542d889e9012e0244043807300ba27b44d580770f8a39544c58983098a13542678971134634b451a894f124a14cc35585fd0a1a081c0798b6f0032170425d8a2d0c3e2f2c3df815d129b11a41d047dd929a38ec6d687dd14aa206c6484e3b94aa36b44a687dd1626391472b4dad929a292451e87dd0c6628e42d8862114aa206c3dd88151d42112c5d38e2908b228a45168a31061e390c511860507be28d46b6859b0a062c7452086b7144e08441d286ad16ab2dac1bd4b1d89aa144c5f185d09627206c74f494d8fba393c4138a4114aa34ac5e38a3d0fba18cc51c8e4f148216c431087bb1d321aec51a84d516aa) (ReplayFast.packedGroup 6 0x1bcc2b8869c92df220c5628b2d15ba2cf45518f1b151e0ea43e3898b12e225bc4c28999132e232478e8adb060e3b6c24b4f1d8b3634f43bc4f1b965a2b744648883158a10a4789c49705d60c1c56d859b0f8a262c4b8896f1a7a1dfa464c8c915b620945704f11833e1942785c5190a36128c26e4f038c5610843f94eff85a60b441bd4907819210841a548c9965a2b7448383db14c22cf455183cf151e34244c189a311920c341d183e5146e280c7894907920e2b82777c1770695241e7778b2d15ba2cf45518883158a281451c89cb103e2b7c2cd87c51316260c4b889a312de241c4a789251dd220643d687b10a063abc28c851315b2010c2628ec105120a2c114826905d6212437e87110d2e2b5a777ceef15c1217602d893110b93bce3d2867c988f26241d48c469ddf2cb456e8773167a2a8c4418ac5140a28e44e5881f15be166c3e289851316260c4cc8971134622fc4b78907129e24943038ee910321eb43d886c30a063abc77685130a322b6454784c500863b0418683a905120a2c1148eef05d6095c42486fd0d393bbe13081cf06920d3420980bd1e16050c7794ee9946e2724501874f0a061ab43528ecb0cbe2dba773c7010fe12cb65968ae09d8f185c2ba87a29d7f1e6c2bd87a0965b2cb477f83dd0f761f8a596c3dd1dfe220c56286b70d7a2b5c56d8ae10a0619544e58a391d7e2b7c38887bb10261d3c59649499292268c4b48856920b262448285189d7f10bc4018805092e126415a8581030e01ba715cec70ef12ffe079837e91072cf4551888307460f741ed83cf15ba2984547830d07ca28dc50180f90f96260c4d188c917fd20d641a800891fb24c447e4c8985e22d1602d8b45116930366448408927f016c26c885911f7260447d48cd858a0b0c1bd4883967a2a8c51c89cb11061ae47768a8f061a24fc53083a7181a0c0471587ad1d7e2b743e58985133222fc4668413085a0d2403781cf09da1a6a466cb3d154624fc53080f911063bb454783a7061a233435c8c0d060238ac75f8add0f96260c4d188c906fe081c3d887ad05f628e44e58499081610240cf817b1dce01bc13384ed03da1a5c396828e981b2cf455188831dda2a3c49f8a61074e03e435c88cd1472272c24b849d082610b4215819f00de13b46068ee715ba3b743d687b10d2e1a6c77281ab0e5a07b4208807f051d3b9e3e58c531e0524fe59e8aa311063bb4547830d0d72233451c89cb009a38ac3d687b11dd62b741d487cb130a266445f893f05f60c04773806f09da1a5c34d872d039e07b4147834908261022773c42d0352126264bc413017a0d2a49fc4971dde09aa441c8cd15ae38ac59e8aa3127e298407c8c9715ba0ebc3e58985133222fc4c189a31192263449d88831dce0c1c56d8f1105d6262c4b8896f0ef634f43e04ee7967a2a8c24b849d082610a40cf8a8f1e060c341a48ee706fd325e75f8e2a927f38ac3d887ad15ae233459e804d1dd62b7464b830705f62b6c7888f1b140a28e44e587c51dd226143a7875113322b6449f8ec1172e0a2c0e7822904cd3c6e4668e2b1dd62b5c64b830715b63c441758add167a2a8c12b87c117562a3c1d487cb131625c44b78d3d0ef53c4637e871115be3c362178802992f23347758add009a2b5c59e8aa307ca28dc5018497082610a4547830d192d3bae36086050fd13b9e0e78ee69d7b1b043f14e2b919a20545704c9787521f144c2898b130626644b889a3117e253c4648349039e09ac13086bf040e2b6c1bd86551dee1a9a466cb3d15460f944e58ebd119a1ec47868add0f8a262c4c18971134625bc4a788c9124a325c249848d08163bac7768a8f061a0ea478a8f0114c203e41be86b9060e2b6c17587ad146e280c3058f111dee0954715877a9e2b02ac0be80ee9dd723343d88c97091a0c1c56d849305d62cf45518f0d15ba3af43e28983134623244c5897112de0f9456b8eeb06d62a3c18683a91e02298407c837d1e2a1f0278cc1bd04053c5651b8a03103e2b7c3888ef70ef53c06026813c9dd723343d88c97091a102c1838adb167a3c3456e87c5130a266449f89cb015605f40778bab039e1f045cb881f1e01325e59e8aa31e1a2b7475e87c5131a24ec4418983134623244c28999117e23343d887ad1472272c64b8ad70d723bb4547830d07523c5453080f906fe081c1348eeb1e063c5e0cf84949e2b1ae4026826b04d2073c0f681f7069a0d2405e8413027a10240d482dd051e01bc3968ec2992f2cf478688cd0f82325c7868add0f8a26144cc8997119a1ec451c8825103e2b6c56f8ef30e223b6a64bcb3d1e1a2b743e288cd009a1f044c28999127e1ec43d68b3d140a28e44e58825103e202456d8adf0e222e5c77481cf0ea2098456c8ec10516325a786c8cd1d7f1eec57048cd967a2a8c75e88cd1d7e2b5c17d848d1dfe2b743e28983134623244c28999117e3bb454783a9061a124c1f28a3714063c345308f1381f22ffe1bf837d059e2ffa476c8ed10d324c443480709e233bdc3bf8ecb0b2613f429c4f0d95462a3c18686b9140a013409e80bd069a073c13382291db307140e184089d7f233477f830715b60bac56e87c515c2262c4b8896f103e2b7c38889870ef5233659e8aa3119a1ae47768a8f061a3b64209848f1dfe3afa77ec6a306fd3036186826b04d2073c1038349181a)) (q (ReplayFast.packedGroup 6 0x3dfe1458ec09efb16644314f7b81d210f41b54f799ef229cc1db8a5a9ef30ebc1d68a569eef2aa43838aa69eeb0edc02282429ee71d140378f7189e21a727b7c2e105ca07327b6c28b132e1bd27b5c9970de53da637d89cf05193d867b08f6795fe1c1c57b4f6595fe2c147b1c7510dad3d8657f8f5915ed3d7e1b08a409ebb1954383867c9eb725f44b28f598cae19f27a1cf4315f21c1c5784f5794de2a1c5698f558b36011428c4e0f95ee2a1c7078ab09ea701fc3b74f51805a00ac1b64f4f8cde3d3619187b89e971e143c586f29e9316f433687b89e8f0c8c3dc81c106d13d161b58371064607fa029c09100a53d0e380871115dd3d06005800d06613cfe00b82dd051a017c0084f3d954e27f45444f3b94c603e45524f398cda19bc00e4e999d322ada79bc5ef031617aa78cc3250b7e1ee274cc7f108322a4261dc309056a0aa437a49f9802e0c944fc4a219c4e1fbc3888a92943b106438889fd143331bc3f84a15866200f401f8396942301ac0ae4a0d805a00ac1b84a098caa0844502c8f10d5617e62fc837e94031bcc4e7874c935306f44d449fd83ba2e824fcc0e113eb0db41b582b703fd27c627a85ea93df199c2dd84e913db155426149eb8bfe278e35a87e6939f1bcc15786fa93530aac0fe49a583b62e5a00ec9db0039264e4e58992932326fc4c8498993c626224c0c9df130125fe4f3897e92fb275c4be497b938e25ea4bcc9bb12f125c64d9897092cb274c4b2493b936e24ea498c9c3126124b64e7892c9347114c61d4085935e0212488c9af122124364d6890c807700a401d4031934e00c2477c01f11dd26660168f1880a700a4029404f8052013a028c02900a101260448048808f0224023404b8112012a024c0330091011e0198046809700cc02540859352021200ac0150109004e009808480230044042401d942a00724c9ca05003926464fc801c9313287400e4981943200724bfca21003925f6508801c92f7280400e497993ea00724b8c9ef00392596506801c927727c400e493193fa0072496ca09003924464f6801c921b27ac00e407b80f6007203cc07900390106020801c807f00fc00e403b80760072018c031003923be4d2801c80fb01f400e403d807a007202dc8ef00b500264778008917723bc45d48a191de228241dc931107523d6498891080e32594038483f92ca20fa41cc981107122764c0889c90f7260443d4875930221d2429c98110a523ce4c9890c915b264c456489b9326226a439c99310e523a64c888e89157264445548939312224a478c9991d31236e4cc88da90bf268c42f485b9346216a433c8f110cd029e47880a691bf23c446f488591e22212436c93b10d9225e49d892c896325c425841b992e206e23d5c97f0f5522564be87aa912725e43d5486f92f61eaa258c8f3096121b647a84b0837322540dc4867912e06e242fc8930371029e43780a690b721b4053407190ce01c202dc85f00b5216642c805a907f216c02d4009907e002241dc83b001120e641c80089e6b16040374b95805e2e526c2c7111b0926d632a89b496df00d45b74b23806e2c8a05cc0b701713a2e2e18e8a9087170c4214b8180822e02669c82b19a53aae32a8eaa967b199c59e4cd5812a3352799c751191d3bae1f08eea98371adc60d4ea7878a3a9a61bc321186d35261d18d4885e7023417941a38116068a069c02301a5035601180d485e3023417841e5804a07920f0c02503c1079e01281e683c700940f140fd806a03f210cc0370431136e01384da9723009c5c844d9804e136226ec02709b901260108048808f0084023459d811e1672025c0210095034601180d09e330aac78c4f3190523c32797c3d317553bb61e78eec974f20a45d34ea3812e3a8a695c81d1a5533660178cd899af00bc66b45ab812e16aa286c0410a19142602085088a17010428544f7805e13da029c03b00a516b604b85ac8b4f025c2d345a9812e16a2075c02b01d503b601580ec81df00ac0774309812a0c22027c03b009d014601d80508357024c0d54107807a041a085c03d0215042601e8108844f00fc113410d807a0432279c02f09e503c601580f0840b00b41024225807e0892114c03f0451088e01f822289f300bc27c44f5805e13d227dc02f09f5080e016820283ff00b40ff4201805a08020fec02d03f93b960498ee49e2b00ac78a4e438ae2390a673c02f19cd3cb635b87e69e5707ac0fa828e9e5301340a24883910611645704f278aa61be25d6c59f0a6525de4cc897717593c962a986f29e471e6c2c487a29e43154c2c84f1f874e2d624adc97112b53c7659687c89e3701340a34f138dd21872460c9891181255e4cc89569e1f05ec24c4ee98f76204a76dc4e309852cf639686f30ae21a5a596cf0f1309265e393872900dd253e5958802924b0a0c20448c982ee1fca430c86100e122fe157828e91072cb456e8883158a2b8445f83db14c20f3c5478b3d154634244c189a3124a262c4b8894f119234f407c896f8a063b2a45fcb2d15ba2cf45518f1b151e0ea43e3898b12e2253c4648883158a22fc56d88170e9e1d6c6478ad8917f220c5628b2d15ba2cf455188c91e2610bc56f896f0dfa3c6c547830d07521f1c4c28999117e104c1a481cf085628e44e5842d00de260c4d18925131625c44a787110e022b5c56c8ee90cce) (ReplayFast.packedGroup 6 0x412c7f888eca09702745d4c0d310e2221c0a6451588320c3c1a580bd02d6294c50f89e51c4e188431485ed0be2180c2ff84c514de2b4c05f8045206e13fc28a830f209523765d488dd1893348471348dd88320c3c0b58a5313ca18a462488dd209723b41f648a5836e2b842dd8a87061e363c20c90531612415c4cd89951182378474788d9069627f405e8af720b229bc7f8904b061e23041a58a6f017e2a1c6ed81d11f9e294c50f89e511da217481b83f111620b2c13b866311493fc605e8ae11fe217fc56980450b2a416e28185189fe317bc26284ef1fe22b4a82cca870c0617bc7db84ef1562014c1ef814301e6355282bcae1150e16ec8298b090832389c78187f10c521bf436888c3118a2d6c6118ca916d2314482b82950e1e1c6438e8aff160a2bdc33386af0d321a5c4d481fd037e13bc37a87b915a61d3c3de8ab10a060844356505795c2294c50f89e5168e415c537864f0bfe2b4c0228b1f0da70b3c16282408c9f18842f685eb0da602f42628ad3008a193a82bca53143e180c7db8ab120ab113458f46d38bd6131481c8dc115ed1b463108a53143e27941878ddb1f9e0d2c0e8885d017a22c42f685f10c0617fc2628a6f15a602fc02290370b6e13fc36888ed07e2145646e8e8f0c921452368c2cb04ee1b44369886d1129414e69084191c4e3c0c3f886210c522ea420c8ae11fd62bdc1878c4911ba294c50f89e51bb63f3c1a581d110b2217405e8875116217c426284ef0f922b4c4c2898b1952414c0699037008a145c25784ad11e1414e04e809f07e223c416586d0a0a32ea41a5504f802624ea826c013130105ae187841902d526f661c89bc82d73c0c4cd8995118223640b5504b9e0631bc4834fb59f6a034a824c711172e411e58d87f0a08b1abc5e448a58b6e224a368c6d104ed00860118021114a045a821c54d0b4d4106277869ea07f2b7481ec5bb0bd940ee28d8a32a07313bc2f550379bb63f3c0e88b38a06b13a42f548ed861e3f3c1a5883f013a222c0a6487b97523f820dbc30f1b1e10644f28a1f14a62a1c3128e27133626544cf891d1252236449c9035074a0ec42d88d9f1b4640bc44984a9019e03f41f683eb036e20e4444814c81fb368c0678d9f095240bc2d8830f11da0b2c1f8814d1112221c43d8839111a03f432d81a30bfa3e6c32848ed91da114281ac6251c4e266c62588c1123a294c50f89e5061e10643e48ddb1ff23f3c1a589fd1612073c0e880c715ee16c46cf8893098a12a4329869b16821ad4694903389a22b4a36ac30f13362654460889311b20fb41f581b70daa09dc02a81d9029a031c1a75031819e0d3a817c5b5018e174a816cb6910dd40ae3f286b50c11132e43084cb163d363e6c78a9ca0532014401874116a1409e4308b1f1fc6409c6658cfca04f032c06084cb9a52132c41a50258d621e6a6c7cd8f1615332e2d985b51069193e3278ccaa047199c34c4fe783860a326c7cfe71b1e2bb2810c0cf018e34a442c8b4110a6082c024823e9cbf188472f501f8cba2bfa801c6052005363e2d8830f1b1d40764908da29b1f2a1c52a89e719a240046668af70dfa2cac0ee8aff0cae37446c7501b86520cac4bf50198c92144a7d4c5b11f51405e0a48618a02b0b1c168823ca01f1f244c28be1201d404e25488f0a023218458f8d291fc6135c2eb500f90c2219458f8d291fc6132c80688389f1f316462b830f03ba3f7c7c7500d8b6a031c67e44cb8b66132c2e8500b98962372804c7790b362b221a2c3451b45401e1ef83c714b5401626a85d6a0071ad43f050018c72333a7ffc77b0ef20bb47be4ffd8cde0a0437a4ffb8b62224a7fcc30f082e033c1a54ff7802a004401f416b869605ac1f64ff5813a05327f9c6670e5e1a727f8c5951fdf011428d4fed8e2616643bc4feb83ba2ea46ed4fe983ba1a0a7f3caed1616295475a8ae0873f2014400839f0c313ebe7ce86370c723eba75ac633100216ec5e58eb49fcb19746e84fe38c4e188c5a34fe187663f3e1878fce9fbf0d342e6c7a50b9a1a027eec4a909b53f6e0e881d91ad12f9e5f385d697d303345f48d0e9fb316cc2da8b409bef315c62c86811bee0d327ebc20f04162c827eac74110053f4e0cf849a9fa3337c2d34fcf882a07641a44cdb8e56336c75988009f9b00dc1878bc1041608b441c8ddb082e21627e5caf90b362b2a66dc7410cce200c15b82ad0d3a1bd437c84e90b1a336a7e4c6670e56200440186970afa06343204fc787be1fa25e4c7bd17913f162de84e909853f0e4788cac9f8319745774fbf85da1dfa7dec7b507353eee1d987c6968b2d141794fb78f7a3eda7dcc7bd0c063ede1e687e490f320d443c80fc9f47180c7d14fb590ea21627d9c59b0a313ec67ce863d0c763ebe5958bf710053eb651e80150022004c4964fab89b6002447f4f9b895e174c2e880c70a22158c7cd4fa98caa37427d3c8d306f53e9618788f09f470f7c3f24fa18f7620527cfc70b13493e76400880508862caa7cdc4db11ee3e663308b409f2f0ca41114f958dfa20027c9c1a31f2320fc4484f8f861e2f8462c88f1069a376c32c865b019e031c20a8b411a523e363118f8b89ae1742504c3151411243e41c890e9857262c1088c2a9f1316c432a88f09f0f1f1c7c2cf85075a0ecc5444f8594e20ea45394f83862a0dea7c0c27d0ded)))) (q (q (q (ReplayFast.packedGroup 6 0x126a856c0a901d542ae05e9050a1530c143cf50a7819a34245b8cb71069542960d8829704ed40ce819899ca14706cc0f1508b925217f283fc7110ef141a646f89a0912b2fcc44a50538a3a12cc27a504b8cca20e2723c1dd1c8d40f65ad886ea06739743bc4c1d811e422a39fc73f183940c6333872b005a00bc34e5019807200d42fe4fe590c23efe4278048882f0c3c20b90309f1f03342ea4f5785d612526d0c95d1aea34a431487170fdd35d63158cbd883a1fca4aec41b11bb1c643f84515854a1fc207ec0fd153912be330820b0d4d0b3625a857109e908e630c816ba0ce17c207ec16b150e12bc20c88dd161220b458280fd15ee1c443f8899b128237ca07eca8711ba2c2428a882d160a0e9455887bd076229bc1d189e300a62b4c07e8ae10c0608e446188c71cba26847138eaf0c422bb457f85bb0cce17ac3dc84e9203503f62cd841914a6287c4f2830f0c4a389c4cd899d132a267c48e89291cba236449c86510b62368c44980cf01fa38c41668fbe847320b458283a515621ef41d183b114de180c3f389e315a6166c20c830f12ba389c4cd90931d1e35d405e8503069e08e428c495d874a2ac43108aed0b7617ac27486870da3406c3dc4515950e2374584851515ee28744ae4515950e237458484190a2a230c46288c7195231444d08e270fe218843128ae115da16ec83e8ad30dfa29544f386d114de180c65e85eb01b6039426284e909e225fc037866b03e21a643578e5916091b46310862515c22bb42dd907d15a62a1c022810f105a192c58281190bf63d5a28aca8711ba2c2428a8ae10c4a389c4cf893913360c3c20c8a87212e3fe45d081cf14a6287c4f286d11b4225764168b048da32474187834b018e3fe45298a1f13ca174444984c50ca612a434d90370d6a40ca28aca8711ba2c245d081cf08320c3c1a580bd12ba014c84988dd16122e840e78419061e0d2c05e895d15a620b4582859b1aea180c53780450a2a389c4cd8e8f20b5145618789071742073c20c834b017a25745698a53143e279431086290be241fc8348b1f12062ee41768c1112e6212436885149aeb32f42f78e271336267c747893920d21944537819f07be051a65ec621207a2bb24aec5ff0d6a13bc65e869a91bb0ecc6248ae115da16ec82988dc895f05ac5858829095d21ee28185128e430c3c7f244af950e294c50f89e516120ecc6ba8ae11f7626142578f8f15ed12be585816b10562c2c6ba8a8716123eec4c689391306262c6548e5d130a255c62c8be115c2412c43d830f02d612bc31087fb160a40643398a5313ca2bfc33385b11ba2174425484c50d3a26a437a874f20e6216442e88fb12ba136c3908856a0e716642b587789b4307447ed8fd90b32223484e44af96162a1c825887b07660c3c6d084af15fe40662d88fe4895f0ecc52a8a53143e27944f3830f0cce41942098bf706920d2c2ad81cf018e3f6c81b869d1ba212bc26284ed0ba240645694da1960a2a1c5298a1f13ca0c3c37e872b15fe368406680c720e616c46e886650cc620d441c888f10b2166484ec1a30ca141ce2e5909d0cca37426d0caff160a294c50f89e5069a41cc6d085d30f4a3f6c2af8f649b4319246d0509d8c46172c42c8dd10cc620e26bacb0b02d620ac5858a871612424c84e8af720de35d284ecb09150e2c148518a6f213a2bb2851cb09160a41bc54383b30f8e262c6549069021e424c2f890670c322bb284ec3b30f8e262c5b4898518b229544f3830f213a18cc2dd841317ee0d2c27890a1817a17c284ec63314aa279c832880715fe1cfc3a0806f01ca42743008f3315a535d61d987c7130a316418781dd069a02f462b8d74a0df18cc5765069898a13bc8378ad29aeb35d48344b61839e2d8284fc7511ffd42762dd86330bd9278e30289e2a1373044465508f91721b56178877e859b0c3c4ca88d907d60b341f6899b1182423c4348071163e22c444586d50b6a332c0a681d12061426634c869d0d6a13ca637cc6f1c4d425e1d88cf6a12b31bc1a550938b762bb2848c2ef0e321dea847c023004a0d3a846c7170ef1422e046877e9efb023c7be508998e62402843c5b111e142162cd877ea1070114840c59b20b541fe1d88d3f1f9e2d1a6b9c4131ae61dea83ec5ff207141ee39186969893189462450798d3a41de4d486f8a0eb189c0678da2a0e7175c2ea86231fb541c62e1832b0f7141be2cd8fee8e07165c3818778a0db0ca433787b8a0d713bc3064b7786522dda834c3b31fd63fa42098d72a0cf05f405580ea9f67166c3bc877f05420bc2019c03900663ecc4ff5063861e418a832c72b100d418e20b8eeea0c33f8c58f505f8f8e260c82ecb331ac54166395869c9a7f0c3c20b8d3ea0af08d4356504b87661f245b88ff890f70ecc43d4ff193162da4356416b82d62a7259ac2111669363e2b785a6914b28a40088015002625e2327c1db0e3a2e5a0b5c16b15d906de3128ad482d706dc5438ae102d60e941d983b115622c247dc8a6e82d706dc57085bb150e294c4f2830f1b1e1064452816b11ba2c247f888c3117a23144638b5b19522ccc46c8c5113420fb41f58e270fe20a6c314883f111602841be8ab11f7229bc32785ff15a601147fa8116814302840a64ff195c22374584816b14a627941878419069627f457b85151336265474788d907da) (ReplayFast.packedGroup 6 0x3abc89c897aa26f0d4c0328063005e019c005802d226e057422c881508121eb421787490d3926be042876513ae0034114800f00161d8400e858d0e9e26fc03189d3135e277c3dd8823229e205489b845902b9453e41187bb102a11644e183150a231bfc32e8029005a379444988f1218e26dc4b6894b07ba1a9413386c104c2271c17585110ef926be042876513ae003c006800b0ec200744e98065137e0a3c114858d0e9e26bc58689bf225645361a9800f001a002c18a830d126226ec8a5c42908114526007800d001618848a3c61712592c362d7835300c600bc015800f001a002c2d88993125a17c4319861f0c4226240ae8e1108120ea421489ba935f02143b2876100ce0194007800d13a6275c114800b003a16343a789bf135e018c22c89c3161a0c5489591378b5e003c006800b0c3e24b2895c6ff0cba00a401688931ba237944b68983136e1dec3e382eb22470e8c1304de58ea219746f250f985b60c221a9c9e7001a002c007835313222d348914f41876a429a744c81f17010d4e891837321f20c2c1a9912b13062ccc744837d01f226cc89b89e722461ec440f8f40a28b05e40ba8da29d13279c89187b108963a228a1c3fb0519283640f880286a70dcc891800f001a002c1a9898107460ea44dd90f91419448e007800d0016448c4c4514181f20452899c2fb05d1448e891800f001a002c1a98981226633ba89fc4191e3944f610f845b072d44ee67687f0a273003c006800b0d7243ea891c00f001a002c891801d0f6a4406017802d220144de1e88a0ca247448c4f3513585121bd2899c7b72263003c006800b0c4218945e58992a2472094891512f98221fbc5f088f10cea1742896c34d0cf6175a895c00f001a002c1a991298f9226027a0c81508b2117c7a05127805200b48934d9983ba3662891d12313cd449e183826aa24b1c8c34e51238f62205440887630ec2118c04251218cb2196c5a0511f9242175a882c3e10fc943fe108823c9c2b38544b54a1994320d2a322c4d50caa2fb21a9c00b001a003c3228353131143ee108893a86a70d4c4f350f78b1a187a1a9c7b11036205422c845f1e820d4c87d4645a1ee18843d887b700c6003c006806700161fac32286471d1a17fc30189c712e243fc4e989e7220a0074388859b0fde267472e8779223b1d3c88dc823102144164109104a2331ec488bc4591d2944163d887b7001e019c5bf8c95102a1d8c3b08559010a066430f50ff8f621ed4017800f001a002c016869b0d3a1adc35787d90dfa24ec00e8503008a166c28c8e8f12da1de43a7881113cd43de3d887b70f6a00bc007800d001600b45e589cb21ee262487f831f064e270c88289d30d361adc07e910790463302882c00d0016003c18f8979064e270c20c86250b62441c889893b03ba44144e384d50caa324288ac711003944161859104a2271894007800d00161af4360801d1d36271a883c3c70f62441c3f15111a05e077c0eb910f819e443626b910b899e2ce287fd0ff220f208c4f351018dfa1c4434e89d2a1ff26fc3db8bcb1396002c006800f21ee262431285b10f620c2c87f8413220226ec1e987e3220a271c884899b220e279a884c6250fe5441e2d887b1001e0034005891d1bbe174426a89d30d6e24ec28182111b561ab2882c6b513a619543f991039ba22652880c00b001a43fc3d8833306620fd440a89e6a1ff1ec4006800b21f60cc44f390fd88b2205287dc3d3141943de4f38b4d103643e440243539e820d4c87b50f9801a002c21f842f066143de7a0843f14193cd63d8836b06d2200c40280e305723cd26c9c1df1b2543d6397872d00dd43ce108865f06fe03ec41c50f181ce0daa877c41306dd39b62fe8e6d0d5543b628180450d5643ae6458518a113140c02288f921121462874c4bd0b0e1432873c50516414366222844700dd2e6e4018801088a111c5cd4c9f9006200434c818d193d39064a586aa9bab17f44788926979f2f3c569850321b213143de8ab1061a0e8c1ef83dd14de2a1c07c8211008a0dfc6ea8516979f2f3c57b90d9098a1ef4558830d074613bc57085b107be0f745378a8701f20334108837f1c821752872c5b1019a24842ea4bcfa1b213143de83a307ba2f3a871c4b30a193f964cd89410cf92f3e32a867315620c345298a1f150e08440ee8bcf127a251c5ce8b331096383c353837f047e140c77f80f91fc943661ef90d8a1c303e453750df92961a9a86ec181081d43663d787d714de43643de8ab101f20c341d190dd117a2ccc1bf821107ba2a1a86ec7bd15620c343ea87ad07460d340e7869b15ee0f740ee8a86a1b7102c1568410a1b302f406685ef15c1435e18686551be6084449e8b9d16661a9c77b837aa1ab1de45e887c6836b0b240da8274917f310c20782df117d434e0fc8698a1a3315c4b5503d8cae40f472350cf8cfe43363d38348a19711a420450c98abe1362863d03d0cf943160fc872f0e5a0da41b6818900dd2cde0eb8b36a187107c38e87f0a183196c18888f0a17f0f041cc50bd916a0bc285dce0b0ef542e61e88baa859f0df4167837e89ff16dc27f85fca16f02fc189834aa08b20b48224c298bda17bc0c68c2897273dec5c94b438cba2d0a7b4c7b51ed142d6009801500793fae1d98feaa16700ac01785f2a077023c044903aa16325dc5fc50af860a)) (q (ReplayFast.packedGroup 6 0x3c006800b0dfa44044c4881f1e1945ce007800d0016449c49d914f22da25e43e3898b16d239744c28c59005e00b486a877f0dfa440434e89890ca6207c3538803045a104c2178ddb138545c6031916f8f7e279a8b6c06306a600ac01683bb06d9453e1a983a30766453a8b3ccab12d9449e031802f001e0034005802d0786449c00e87c5130a262c6088e5d16d2459c35c89c71e6645ae4be866720621a744c486fd11d945a631087ee91db23b43f7512780c60f0c3599126a2cf00bc014802d0d3e1a6c13586fd0cce0bac4eb87510ef545964ab89ad003e34a4455890b036a14fc36f50598cce41628b1c31922c316d4478515f8caa19f22cec59d0ca1457626a8d0d0f4a1752892c02f005a4492880c00f001a002c880515b886a0dba880c7010e2244044be866713a545662358408a2af21648a9c89d03c5452616e86f4a28f0a242358410899708542655139899e20e2490c0cd124234427cac65509aa3e5433e50df8422437a89bc4d5226318946cf512b905a1aec3f451139056200a46ec41f11b9159626985650a2543ee3e48dbb9b7617f2476c00f001a002c476892c9d3f2ccc41b4e8d8c6634862dd85f0997720ac65d4bcb8286069c08649cb8e3626fe31687ee93771ebc3f2406380c6279a476c00f001a002c31291310b76264a288c36d08ea0dba042c3a91891019e252853e80cb234c1bf406380ca26fc0158029001e0034005802d0a2225e41868063102e112c230846300ce26245898981021a454c11487cb13062ccc1bd837d042203e44db89b307b60984240813c80cf018c006800b001e14444bc808500cd17163d78810810b0e8c1d483a7074a277c4d989b70f761f8c7d18c1b1396274c2d8911280cf018c40b845913860034005800f0a2225e40338e9f13bd019e69088ec80c70034005800f0a2225e41868353135a269c0158029103e208c4128989130200748a987c7130a260c4c68c1118b2236c59989390b8a23b449888190f5a1ebc898884d12fa26ec14480631d1a44ac07980f9136618044e3859b0bee194489c819f1dee04f41bd83db21f5018e005800d001e262403180671396191c8ac8085165224b24ddc4090dea104c37e87f891db003c006800b1892389c4c98621125a16ec5e545c5801e0034005881f13120c344d68029003e00b4225845908fe120c1bd89c3040e10647138d7504c20fb431488ed127514461a9802b005a0db41b785c508ea205a032c9bf00ca14444dd800f001a002c894898106a600ac007800d001600b48a9836d06de0f3c1e88429127625c44e187c9042203e418a898316660dfa472c6251cd1108e41f88e5084517161a9802b005a0db4244836e8a2326fc0328511001a003c005912913020ea418684630e9e26b44d38063003e019c3e589851316260c5f08c1116d22ccc6399149139617148ab91470c421904680902f1366069c77d915b226e06728adcefb034e26b44d3802b0052003c006801f0016065c0ac813d13860f6c49d82110d5a3e0c22690e6a28f0034007800b010245644c48801228e003c03386e30ab14566007800d00163124498915902b218628acc00d001e002c496515786a620243dc91518ca623c22e2c9cb08c60d4c031800f001a019c00587af0b8a205440f88251312191c00e862518922134498897d02b2186c3778410a293003c006800b225245242dd892ca2931d3c7469139801e0034005898107521f2c4c18c7313162da44d6801f1df644e44d98601138e140c2fe86a50d5a197c5b75139931a31444c18c7316660034007800b13020ea418689ad134e007c08780f90c1a0b3c1bf85fd0a1e08448738861017e213c0258116a26f03cc16790e70bf944ae4d689a7003e0b3c1be807110c223ac6d0844ea253118c5b6c7bb1d29233628189c68a2326fc3a78065119a16bc231807f01020d4c007800d00162054412801d04521db42888c4113a523363d289ad001e003400f800b0f7626048a985b90b6e1f244c58b6916461a9a288c7a90f4a269c007800d003e002c40f8823131226043888b0d136e14444bc83a90f8e384486a89851316260c3158c111cba2ccc861877b119a3df2288c353005600a401683cf06ce123413040658e9e26fc03280830ec60b843b3851116da003c0338559226d26be6e889828a2326fc032876305c21184172800f0ece019c041855913ae003433889af22921d3c4e9800f0016003400e89bf225614444ef49af93a6003c005800d003a0d4c2d789af0f712c3610883ad185a1f1a4d7c00f001a002c3dd8b0d130101963a789bf00ca003404287610b1a1d9414789af226e2db64eb91392292003c005800d0cba00743a7802f005a2db440a87ad0d3644a435c89c711e2252c7994b6d8e9e003c006800b0896203c5b689b7183626048a98b1896db08448a88b6ca2ab10bc2044d7186a600ac0168d70a2a70d4c1d183a9229d44a6007800b001a24ec10886a712a62da4469898b22a20dec22588150f7644a28a8c35307460e948a7cf51137545365b58f82a293003c006800b062a453422c8930a273275c32e800f001a002c00e8065005e019c016881f101a26243a4914d0d3e379444989b712da1ae475789c6a26f26fc4eb865d001e0034005801d00ca00bc033802d0b5e44dc40f89890e92452434f884d133626746ef8e5d0d4e) (ReplayFast.packedGroup 6 0x3db27bfc00b1efd01ee005807a9ed7002c7b54079801601e201ec00b007928560058a1480fb002c03e403f801600fa020c00b00813ace0058eb28e8b002c3a24ec180163b024cbc00b132d3aa60058ea899c7002c6714c558016315260bc00b182d33460058cd097ef002c5fb4cd38016334a5a8c00b16a12df60058b7c971b002c5c64b5380162d4a037c00b00dd2d2e0058b4a9657002c5954b4f80162d3a8b6c18d030210328b5c7b10f6e17c47d180eaa1af0e9486b5111a222368a49fcc1111e21fbc78184a70c52189449f51658afe13d2740c65d0a0620f4740514f92fa45263e2898b16d23cca8a1c9771309449e32b8fc2a24b18040755107930a315c8af51019fda34a2859c4c522bd3f86300813e9ea3026c5a04f358ae2155a6dcc2ad228535c60bf815c992f0a4c15e40a39ae2028a496c2ab0519028e0058f51087e01ec051892d079e0c2415a8802925b002c0518f51087e01ec48888a91006325c15a8581061201bc3a3818b03f20dc2051c43f100a002c496843f00f200fc01e89110146127c6dc831f073a3cd40d54db9801610fc051849f0c422444496894f1ea201e401f803b1322200c39f85810e8e0ae4130836906e224ec3d880bd035604c40738c5b132626041d68db88147002c21f8911125a253c4be8fe1089600c448688ef07460f4c1e783bb130224ec4c888030dfa1cfc4b2897f08b224c418a86570f8e26144c18c5711e22ccc33f867d094e3e0c1be81d3041a028c590492da00224b2818c43f20613f8621f849709360f447f09031830e20127f0c00b00f206aa7c4c73d10053d46005891119a624b2788c18703553b861d4830d18053a1e1e78e86992f002c4888b2b088e325c4028d71903e25fa64bc00b12221ccc5a8892c966f135c2678b3698df18cc2dd8807192e17c24efc50510db150443649a5972e26944ef4c45841e405435349e783b6277e0e98b3893a7075c188834c86a70f0c1cb423589560e6a031c6bd0fd1007e6378ba0801f065c083400d8b263c42005c23513a6003c006800b06a6018c1e389810caa0eec4bc801f078624ec6cc89e700c6117c3df823513a6003c006800b169a20544c488252229271e21080c906a10d4e031916f06a5261e172881286a7018c4f3845f06a63a544ef4353846a274c1a9806313ce117c32a8399040e1f144c58b69130e1a9a4dbc22305ca45224d9c499092a1e5441745dd8bba1fca4d6c399073a242622e8106919b31141a5433789921964340402f8a1a14d2016c7a91a1d00ae32a86a68053207440a401f801e0034005801f132626b44c083a3066e25e41da89b3076626dc11a89d3005200b432a87c5138e262c5b4890904c2081c355802b0c022332015c23513a6003c006800b003e264c4d689810f8a262c5b483a3066e25e41d989b70caa00a401683b51366271c4848261040e1aac27e898d127200bc01581472166067c31085030ca23b844bd4909805600a418384931212051a4e3c06313ce270e3df8cc0921308d44e98655005200b430089c70d86140c4848266803f007c4cd8c4b0f8a270a65dc58f102d007e00f89c393be26b64f38063134f1ef4883436790461f8a19bc3531ea1007e3e2898513860e8c006800b001e00b41a9802b06ce25e41d989b717c2315c11a89d3135a269c00f8d711f121e9c3d4831306220cdc19c8b970d02174c2b684cf0c4a189c41c898910b232ec38a801c9ae3018c22f89e69387003c006800b1ae225e47e68989085e270c1878f89846a3e244e94d718826003c006800b1ae244244c44fcd88264422786c5b10bf93b7632f8661107135163b288189a8720643c2881493b70e844ebc3c5020d157641487e289570b8c111423593ce12ac006823513be157403187bd06a60f1c4118399102623b617282228abb018c3de83cb10463b72255c45f00c508d6007800d0016449c49d914f005e00b48b68979046a1f1c4ed898513162da42ae8d430ca6199c35286a713ae12ac34f86b1119912ae4ab8c11001e003400586fd0e6a26243f78f1d08321b5c20f8421095623b26a1c00f001a002c893893b229e45b44bc87c713162da42ae823513b626144ab8c11005e00b434e869b224a1bf439a86b113ae26244e3865d0fde3c7420c86a50d4e1b5c20f84210a0223b62b091648abb08d44ed8063005e00b43a7855d0d3a1a6c3c58d4513cd15763a780630f5a279c256c8251a8508d6007800d0016449c49d914f0f8e2614608802f005a08d43a8916a846b018c4f3845f001e003400591271276453c8b689790f8e2634628898b16d239744c2895718b245c41a989ad22e623b47f0830f1e1a194c33386a50d4e23c44eb8207095a0e641d083c501e625c411a9101169a262211ac77b0dae08d42ae8117013e3f32786c8ed001e003400591271276453c8b689790f8e262c5b484af1cba26148b88353005e00b434e86fd0ef60bb489f89892062275c3dc865d22ed23b64f3800f001a002c893893b229e45b44bc87c713162da4257806308be26346288e5d130a255c608917106a624c4786877b05de0bb48ba87b922ee19744be903111da26228bbc5af135a269c00f86a511e20c4c8735175895e018c1a989a7001e003400f800b0ca6199c35286a713ae081c11a86d90dae0e641d081b509560f1407988af107225c405f81169e1b))) (q (q (ReplayFast.packedGroup 6 0x1c6c38e8a4923c6289c11183b313fa07743408c45098a232443384a3099e1aac51c82110be228b4054839c90cf26ac043885913d2219c105883891933164608842111920d42433c9e9010e26ac42c8d29107222ac188827910cd478e3298095012209ac13086bf040e350451a51e1908e29343e2898b16d226146088c570cda19bc48880990f66194c4f480950122021c03a8073135601dc3f78d9b0cfa37cc0ef81d7098a15a45138261040e1aac2518b411a5218bc51c91df9f5a47762f880ab0c3147665208847149a194c52282310e0e366a8eac7b50f5a0f0c1cd4e3d812e025403091d30d0e1a2c3ce4e0d8f8a189468c4da981b618326c6c84719562932679c71119e536263128c6c908f211c52086670cd201dc3ee87b300c2156403a8073237531b63808c6c984f3abc4b68ddf1e652e7e4148800908f36a43ee87b50f5a194c03a807300ee018433988471492309c2ff91d5146a02f47af85030cde19b448880e1015222946c68d890fbe1af4513823503ba2e7c5164d8d80ee01d40398c2700c21f746d4867323aa3d7c337866d122202ac3d986e723b1362604b80951b121e72613c847149219cc04b809100c228e48e68c27146a1aec6c64c27908e29246d48bc7108e29246138da90fb2194c04b80951c1a1e7c37e872519ea2942706c8471b122922613c847149236a45e385b1184e36263ad8a54984f025c04a879d0dfa1c94675862514a1211e3b986731b521f743d98061108e28a452a8d8923a6309c51c85f11ebe0384337866d1221309e3b98c2714a21c4452a8d89146a194c67a4d898ce636a404b809100c217fc8e68d891b1b363425f85349b1336a43ee87b30f5a01d403980770fb220447d6876d0dd6185a613c847174e28a2423cda90ca6211c6138a45046238f2613c847066619cc6d4865313d2021c02f89ab00c219bc3368203122202646138a3523a6140c8ee8d8914a21c446c08c3f0cfa37cc0ef81d70992289c41c917510b2081c31584210d5638343fc4d898fba362440051dd866636a43ee87b30ca601d403980770dfa1b9c33e84d51472180c2f8906723b318747d64c278ce636a43ee85ff1b1a1b043ec8a271be61bf43888d50908f19cc6d487dd13d2021c4d58061128a251c5f988c7184e475451c91d9146a181451185b11a22033431386250baa211c528866f0cda24446c680990d821f6459b8a27100a0ec48edc41306a1476603087dd1b5219cc61391d5147225145dc91d789aa39628eac7b30bfe474c2f84c27928a2ee45f9893d173a0ccc3398da90ca6017c02e8f5f0cde080c8ea8a35184e180c51185030b361aac28c8207008a45d45134c2780ba0ccc8ea8a35017a28e426a8c26a3ab18142ff80f09b5335dc6d451d18c4a21328e6c4b909f1392e0ad861c9c3b3abc312896b182221326f4c59b09aa1de4868867c9b5336a452a49b58a0626d26d4c7ad0fc21f743d980611b52292435786bb148228d48e985eb147237a452888010f0620426f4c6531b7a33d63128cf49b7b025c04a86fd0e0e38726d4c7ad0ee636a472588109b531eb43f28dbd148236a48e68a510f5a1f941d191d11bd1474e25c84f4a3a328748e7ca311a2f02540498d169b53473452887730f5a1f944f4808700ea01cc02f805d00ee36a44098e4b14821c441e988a5089238a41ee83e5145a435c5134da98f5a36a28e6c7dd100a1eb43f2880100be1dcc03087e10d0a1d1c37084751025472e1d28e44a39312e48b251c7893a11642244e05861a0c3c7028a2ca38b18647d651c3816a04328e0c093012201cc8de51bf87b60512733c093012216c42ea80bd019a399a8dec147028a02a408651bb8c2e3eb2169c2d321cd46e607385eca36f14e4871853a9a5b13146964df5812a024c6fa51b58e5a139c379858f098546ce22991b102fa2c9a8d8c3bb06d546be183879aa35b1ef435e83cb0fc53bc621a8ef0a3571bfc36b45f98f5217e211ac235073946a600c80eca3430a2c37c418986da0da40c491a0a34f0c841b491a5886210cc03751a3864619ac1b683690d321a6c0c4857f23430aec037519f865a0cbc4c8519d88d60a243b3881923371eb437a51998fde1fcc38b841d1a51257e3d8840b08220634156806e8e3f0a9419f805b1a5223c44af867703661c7c3318b40a32f18240278534a32b19ac34e51938b8617044c851918b020634037518f82f6057a8c6c805100210e462a518b9656111c4024d818e3636028c4ca2d0026004400a8990a30f19a43358990a30b009c0128682a307458c18b8838a303016c4af871ea2ff1f1c5b98d4ca2fb288c0098015002225c24d6c7b70f5e26b2874c53b21d214da8bdc18901d545e63a88a94a2ef149c66c4949840e1adc52086c1146a1af452489490d7a017c03086b716261d324a4c6fd0caa1d3c4a440af86da02bc754494992921a9a8bac095012209943ef8260a2e7104c2258095012210bc23a845f146228b472b8ddb06f6073c0ee9171840e0984513516f80ea01cc03b8b9b8b763eb2005c00b17352e4e0058b92a1b3002c86c50b5801642d239fc00b0e7d43d600590f4929f002c4a74fb180163ec2862c00b2189327e0058c9e9853002c614439f80160e7a814c00b20513ebe0058fae999b002c6664ff780163fda7b9c00b1ee53e760058f9c99b7002c66d4f6d8016) (ReplayFast.packedGroup 6 0x2da438f8a351732343426a8503054a367c2ea86a50d5615940bb82d110c51c7e03b8d7b10ce29044238a4d0dce1f144c28c5700c2473438f8a5110fa1ecc04b809100ea01cc29a85330fea365452488310cde19b44888fad1d0f02c430c4d9590ce29044238a4d0f8a261462b871f14a221f474388010dfa1c946ca4e87903a29526bdc4bf0a191fd66bd87f49c0b33e452a4d7b908e293438f8a5113bf36b452a47f590ce1c7c528887d1d0e381437e88071af61c7c528886710fa1bf44038413108e29343e2898518b2277c6ed87f493bf219c5208847149a1b9c51c87c5130a2f844c685b10ca627a404389ab046219ec15281d70d9a367c2ea856d019e031c42c8d291072242c4ef4e0590ce29044238a4d0dce28e43e2898518b22f8462b87b50f5a194c4f4808700ea01cc4d580770cfa2e5c118866f0cda244404c8e05074228b488588a522222cdc18685cf02f20d2a885c71f14a2219c43e8847012a024c21f88a9092a20ac1e786c49c0b219c52082310cde19b44888099039e211c38f8a5110fa3814514910b0d8a1c948e2c80108f6201a885c095012240861e782609c0b1b9c51c8867148227a404389ab22222cdc2e781791c0a0d2a743c7b50f5a01d40e3822304520944637839a9cd70e84128839a9c431f145b986808dcf295438f8a5110ce21f45208847149a1b9c26286530f8a261462b867d1b1b1bf45e14c6f88be2952373c07300ea01dc7d6871f14a2219c43e87b30be229042f583610cde19b448880db1446211c526807700ea01cc07088a5076a1f144c28c59015618743738c6f100e0c3c3fa486780c201dc33386690ab21ecc03a807310ce18848dd48678cd201dc286871f14a2199c4338d8d1492211c5268a45012e02443e2898513162f845b48f33146a14d426284ef1b3e28e26c6c097012a01d403b87350f3a1e8c40e877090cf211c526871f14a2194c04b80950d0a1f144c58b6910ce29243588a350a061a943a78a55103a1e7a433c847149a36343e2898b16d226145f0896d0cd619a448880990cce2914339871f14a2194c4f489ab0ea21a944338a3d1e6614143198a351472367c35c907309b6289c47b84af1681219e3298847149a1f144c58b690cce29143a886a7040e1a24342871f14a202540488801100e219c5138d1b89120982433c71f14a21a1440388010ca6211c52687c513162da43338a450ea21a9c10387b50f5a2c347588a2c8e3f1c7c433806100ba1fac32348678e3e28f44238a4d0c421ed43d9807700c2388452086670cd219ac2ac89110c3e210c0558a311a361f144c2898b18222da43f98e2710ce104c51485ef06d60f443064d1b8e3e01dc7108a410cd214343338a45108e29343108097012213bc29a86b10f8a346c5244e21908e293438f86210f8a29544c28c111c421fba71ec15b081d38863888a491a6320946de471f908e293465b80610f661c7c71e8a390bd63a1c8e98a4109721314698865300ea01cc03b86810cfa1c443838a49148a19bc48880e1114a39ac0ee8e209d0f1ecc2f58847149a1f144c58b6910cd38f63d9807500e601dc0308e3d108e293469886250b8e2904655899b0f6601d403980770fde3eb43838619148a471478a4d318e3e211c52687b50f66194c2f68a390c4a3a1c5118d3107460ed41db8a29144e0dac1b68413039e07e452087f3238a266c52289411b971c1c33f4d319d0e288c38f87b30bda28e43128847149a01d4039807700c216c43e48cfd130a03345f08c11145217446e590212216199c698510b8e3e28e481091c50ce140862628097012219a425f8a410a66135451a4e8781261c7c3d985ed147218940488147027e0e8c0798e869b9719ac3378dcb14813a1e4238a4d0f9226145f085b121f634b46cf471f8f6601d4039807700c21c7c71ec6670cd234c62ac91ba93970254049809100ea0e8c09e8101145a08a41d683a9144e3a1c51448678cce291432984ef146a140c79986a514921d3c71e471f908e293403a807300be01dc52091d90cde19b448887c50132261460888670746479445282031a62477c51c89cb108e29343e289851822430c62c8be1221603344238a4d0f8a26145f08c591822430c88580cf0b62262c61189e9010e26ac38f84d5099e2cdc8f09021144d1c7e0678c570ca627a404389ab0cfa1a04388871ea21716c44f480871356274c6d185d50c5e18b488551df80ee01d403991e5114a017c8ec866f040634c433689110f66477a698ca41108e29343e2898b16d2261462b8653012e02540488061098a474c33e86810a4e1bf438881dd1492289c698879ca3cb47648e2c66d0cde24445208847149a1f144c291c510ce30443da87b3012e025403a807300be01dc1e781ff06de104c7d686170dce1bac24487f10f3e478e3888a48a3c3211c52687c513162da44c28c570ca6025c04a8091187e366c5cc8a490dfa478a433ca41108e29343e2898b16d2261462b866d0cde24443da87b30ca6025c04a809110ce47848e2836d039e30fc6cd868114921bf426285f114722e648f1ca350d7e14d46d8879ca38b1ecc03a807300ee47128f0c7b50f6601d4039807713ea471605591c490cf29044238a4d0f8a262c5b48c23130a316462b898f0cda19bc48880990d9a1ed43d987ad0ca601d4039805f00ee229410191e10e22)) (q (ReplayFast.packedGroup 6 0x3a12698c6e71736294468990470229344e52a87111b7a2922682c71121ad2e6e08a8b5b13161f145268a550dce19cc43e8801100a35ac20986fd022a251c463807500e601dc21f842f1c5222945188e571bb639140e78a2707ba3632373c11516b6262c52a87c510462932117c07500e601dc3128b9b1471045632a8a55022a2924698822f104a294452a8dbd0cfd08be6988a51022a292452a807500e601dc4128dbd13e208bc45281dd144e1af46898a4c845f04545248a55104a1b9c64a8a4d1a0a34c45288a55022a29244128dc9146236f404a8093045e29343e289851306304459987f10826127c24d8c050776112c5138d63145937262148d1699f71d6c412845910251b9e6988a51148a33ec3734d13876a44fc78e8a310826209468b4cfb8e0e18843ee8cfa8dcf34c45288a450e0e19cc373865500ea01cc03b8d129a631b9c08a8a490caa2954339807500e601dc43e8d2b103a200437e8d138cfa13145cd8f5e99ab143429946e78ce61b9c43e81151492295437386551a56025c0488d13146a33545cb867d0462131429d86bf144e37cc9194cd599aa2952689ca39022a292452a86e70caa343466ac6fd1ab11b9e51c81151492195452a8a510dce20846de89f10d76344a4f8ca550ce6025c04a87a10eb63352373ca39022a292452a8a4d1a62383208ac9f10dce294452a8823149a39a44f88a551046293432a86e714a21c4433e84c5021e01d403980770c4218943148a391f5a16ec2f585f1017a183428790271452038408a8107075e47924f8c6550dce2944388867d098a295403a807300ee27c45268dc91a0a39a4310862514723eb42dd85f1017a038408ac7c5131a31440878073020e31c451680f90c9604526e4c07700ea01cc45286e714a21f144c28c11076a3c0c3888df32186262c72e86550cfa29543398dc9204e15a451087f922e728c42098d16a04f1b9c52887c5130a30441da8f032186262c5b486550e2219f404389ab00b623fc8b990270d4a45d625184d8a2e71b9c52887c5130a304478189ab010e430c69489e922e31d544304dc98e22195404389ab1b02166c4248b4721aa22d43aa82f093e319543738a510e2219f42628c3f039e043c52a856500ea01cc02e80770fba1eec8b888a51be6289c4f88dc90fc61f94360860922de1ee42f880ad22d545c63738a510e2230fc117ca55039e025404980911c520f4c797849d145a127c518844b062a104c3f880f9133637841be8383045e45c2373ca550ce621f43738a4d1036200491786fd0caa043c52a807500e601dc4528df3172e19f451381cf1b1a27c46e4c3cb1b9127c6339809501220174030826522ea1b0451a84d51472484c4f880ea9b9328b42628a550f7619542b28097012201d403b82070452094400d81c50f7216bc28680f90a6a37247364d8d8f76025404887e3129209826b5c07500e601dc714843f145a0e9c45246e794aa36b452a867310fa48bc52a867310fa363403b807500e62294373874f1ad61f144c18b33130a3164850c6550cfa131452a867310fa207c4028413085e45cc5188813061e1ebc85046e79ad6171c3e2898b16d2397432a802b0d4a3fb43738df3172e19f43bc877b03be128c2cd82c309b222ee47f88bb05e1409e3e2898b16d200ac72e877b0586409a6b5cd6b0e9e2954339887d1b1a1f144c58b690caa1a9427e8a390f86043c04b80911a1a19f49188a349ad72954339887d1ad648ce514922f887e207c40246e794aa19cc3734d6b94721f144c28c5917c219544f48087135603344e9922f146a343426a90050e261c546b5522fa45e1f0c32a810f012e0244919867d2463131491852338f8619cc0878565012e024437e86ff148a1bcc67392318c1614ca917c67310fa46ea813c7c5130a316406689d317c227a404389ab172e077c81351bb80ea01cc03b850d097a12ec8dd4ef39de61742916c30d06fd48ae186899b1bc20dfa7afc5eb1ebe17c2914c62519e5489e4f48087135603d459052258cb606bc33f522388be3372910c6570dfe366a90fc42f100d487604a80930786114c24a4203837e080a90dc30d012a024c0488ee1069a104c05e84951c2604f290cc4c50cf9485e0e78dfaa42b073c6cd4dfb8f8a37ec4c248fd91fa22e2883d1070f89484e2f985ed0b7a13d26e1c095012601d4039849d1b86127a78fc30d1e3d48467d18c5b01d527c600c85bf13e1483e18f90bea41b1c1c32b88810cfe104c0e78368a41706ec0ff52098e2a34a2903c5bb1471481613492010451480e2e185c11221480604a809104d606ec13451ff84d609a40dd8202a3fb3f8c42851fb8dfa2d8a73ec5650bb613a473e51f982b633928fbc07700c216ec2df85bd0aae2e2448850a1a1420d2a8fac28d10cd47ce31787f2a3e318b426885d0a3df1ef48e051ed8126024402e91eb828e051405480ee9f2f0e6c7cb8396a3d316c472a51e78d2e1a7412c86caa3cb31c451651e18b821ee28efc6b514692d7e2e18b5ea3b3131434b510b8fde32962628ca49d0b159430c87b906423a12853c5550c2d386632a8d0c9b2b1cac70c4c83896e1ee2433c76f0de9211e32e86d890630db40548ea88feb0ed485380cd19051c7e04c89108dcf21f46c6456590ce29044238a4d0dce28e432989e9010e26ac2d887c5130a262c62b8be11952) (q (ReplayFast.packedGroup 6 0x4dc51a850b0a061f144c2898b182231645b490a10d6629247998a4513de3eb2850c645022a29042b2809501221a6c13481cf040e1aac3d387f11d360d34823c4131a4e28c27e3d1691336312c6844f958c4233ba6a3c1f91a8d3a6e20c87f09c5f07e46c8c3cf06d1241630183e113e1191651389e9010e26ac3228a4d120a28b410883ad0f8e26144c589831822308c5b48b331b221aac3f887ef0f4e198469886290c5636ce87988589b23241451683ad0f8e260c599898b16d208441694d3185460a7c11e42d389fa045452089e9012e024404389ab0a0628d427785330c02288c07c837f07021e9c18b831905a61a9a482cc8111462412640c7bf14a924162b287b900ea01cc03b8327063e28c445283b3227d228e1178cee8c8b289c451811514823a7451a8645144601142818c811492166c482892a990304545208e9d146a140c3228a23012e025403a807300ee1abc640882d208a1f8c3d08a2d07460f4c3a7821101f222943568d2d861a33d603289529903045452086af012e025403a80770f761f4464048a3822a290451388a319ea2924357882d0fd133d608a8a411d3a28d43228a23008a166c4958e8f1fde34b428c492b8b3625b449587789147289c3228a23022a290474e8a3500ea01cc03b83a319ea1abc3ed87d51492166c1e983c7114a28b4451896d1b221de2451c211061a166c02288a31bc23a3c120823f06fe3fbc28c82ed03a2128c9134cf594aa1eec41187e099031e8c3d087230ee127c68f787e6929320b47e3464594aa08c63dd88231f45045652a823110460452101c65519e904563228231022a288c03a807300ee080c5288949114a34c44f886bd0d76289c51a8df3128a2fcc6408603226e28e2640c2311a62195410189f10d7628d45288645190233d451c4c818c8a01dc03a8073129222941018d3113e208c435e8a2714aa37cc4a388c703ba1aec3dd87dd022a288c33980611f72484c3f28a2d017a0e8c6404d3194aa08c43dd811514463e8c1018a51149208c46988949022a288c1ef91ec9a6308c408a8a230c06181451c8a351a5718945e3c5b11d3525261018a510c8a295411887bb022a288c7178c9d147218143128a3506c316c46754203846229544a48d2b04061eec2b287b9022a288c049809100e60d845e38fb7238604fa1b0c23114aa252469587dd1002080c3dd85650f720d843f087830b8925261188a5504061eec2b287b9022a288c69889491f4636ca4a4c231022a288c1ef894914aa08c433987bb022a288c3f287e31aa31814363494994aa08c43ee880104061eec2b287b9022a288c049809100e60f843f1813d129202d40868d1388be0e62322c2310fba1bf43228d131aa119161188a55103620848f18a50840708c43ee8a5504063e541ad86450dfa201c52887111a26208452446458406295411887bb022a288c3228823193919161018f95017a045451182311c5e28e43028a350b6219127cac115144608c410183d9064a3e546c6c093012201cc5eec10d0279080e7ca8a2d14aa08c43dd87dd022a288c339807500e6017c03b88a5208e206c40088050dfa104c7d183df085e28e48f68a310c0a28d426a8bdd144e080c6c64bdd874a07747f48bdd1bb5411e1188a55104608c408a8a2314aa0f7c43e4f9584623bce7148a549a2b1954888867e965b06f40ff48cd886a201a118ca550462207c08a8a2313d2021c03a807300ee29447798711119a229459683a307b60f145138a2d143a435a596cef314a21c4452a809501263e5422c849508262cb468a50278c0214ca7cac07700ea01cc46688a51de629443888a4d14aa0254049805f00ba28c42248419092a1fc422f899b188e28b2466cef314a21c445268115144601d4039807707a21f144c28c111cd22334310822f0f623a147d64f5f88b237d2779c23114aa20945244e878c0217b2373c4d5039e175c05e837087fb0ff42f84231949a04545118095012608c45288d130dce0f4424f84132275233608a8a230fe21fbc209862521e228e2373ca5500ee01d403988a51a92294408a8a2310fa0f6c51386e717f121f604a809300be01748e3849e8dcf31646088d1314aa27f48b987f0846329341188a3500ee01d40398d31114a2334513867310fa200440286fd08261b9a466c11514460f6c4664d5d97c2315c77948cd94aa01dc03a80731a6222946a4867310fa357470288cc9b7b08741cc48cd817a01dc03a8073114a28b418687c7130a31644664d6b802e03ba6aec07700ea01cc339887d022a288c0498f011f5a381408685c31d0d34c652a867310fa48ba5cdc3d50c02039c78d4231949a2954339887d1002201437e84130462289c91986e794aa35240ee87cd130a315c62c90ce84632954339887d149a08c440086fd1492166c03a807300ee1b9c51c8b9b114a35243e689851316260c62b8c591cba2ccc3bc874f21412e6e3738a390ce621f440086fd022a288c1ea92171ab91b9e65b867310fa3e52118ca551a56291432b867310fa025c04887c5130a315c3738a3510021bf433e867f098a08c48dd85328dcf295469587c5130a315c52286570ce621f440086fd0cfa34342628a3922de3d7a08ac6e717362944689811516b6262c3e28a4d133a295403a807300ee34c420987ef045e3eb46b588a50832473a6b5c7bb0fba) (ReplayFast.packedGroup 6 0x1d40398dd912c61a4402f81fd002e26a42cd85650126024402e89010a3201145118cc112a2225c2fe80f31f5a1ee42dd80ef027a1f7c09f4cc18a06166c480851912d215947998a450dea1d3c82b877e92c71594716438b822a29042b2896314920e2c5978b9d1e66291434e883b822a290437e872b10750e2e4b187c30a1e1b2c08a8a4103f2092412c838b14aa01dc03a8073114a0ea451680950126017c02e8dad18df117c51e8d4e8717140c4b18a490b3601dc03a8073022a29043e1850f0d9607e445287c5131632a428c898518b24524522825904921a440e78a55071628b451e8a31174233e45284a3d8f7e0c9c2348398871701dc03a8073114a1f144c68939130a31643e1809501263b841868413069a0e2c5288ba11462116424a438b822a29048328621147a18cc328838b0226288a4b1c503022a29042b287730d662f745138c6f145a0eb434e81cf0f9a08444f489ab1316260c6118b6916661aac35687a70cba198480a875921e6258a637cbdd022a2904359856500ea01cc03b8c6f14aa1efc6bb88a50f9626146088c590d3a073c6ec89a91af2294440e8cc09af31efc2b28ba11462432c3dc8413045e1fca6bbc11514822f7452a856500ea01cc03b869d03e63eb46a3c7bf0aca480c6db4c6f944e0454520856500ea0e8c1d98a29063e1a740f98223190231bc1cc4bdd822a290437e8735107524ae3a78e1b0d4d24463aa9060920b0c7c7548831002e08d241dc16f14a1191600c815c841b29540b78a5100ee01d4039820d11490e363a781151482159434e89a90dea39ba1c5c1151482159434b869d0d72096430391ec841b26145f08d9f1a22288c2d8902f13062ccc62c8115148227a404a8093010e26ac40f824114620c3c47884a90716104c5db849f093629141ed83c5089619945138a2d1f0620d41068b1e87170c3c2628115148215941a481cf1b2a1a72120c81f085e345a0b7c38d1076045452083d302de2924822882d110a1eec6e1416f9b1609040b78a34848320ec1e9811514821ad41c5416f8c8a28e43128c930b3620ec6a38a2707a6191451c85b1048218944f48087135624742e991f1017a0dac20987f9133a267c72e893910921de432882ef058e05bc43148858d5e2ec241dc83b110a01dc03a8073114a1fac7798a2d074a289c4828a54910b01dc03a8073114a293467686451472189471390470ff120ee41d891d133619146bc483b9076293403b807500e622941208645147218942b28d111446221475285c307be3bcc451488580ea01cc03b8fac9077191451c86251c0d0906120838d949a19147068a3884830c2c3228a390c4a01d403980770482005c00c80ad065e02cc192832b1462229451684190fee266c460838d1446134606683a706950e3608a8a410aca024c048805f027a04fc1f087df0c0a07f45c542418f62191451c8625022a29043f7899d1cba090435786b5149228d42cd87790e9e446c52a424184821ec41e9838b9aee1f8a120c38d144e191451c8625022a29042b2807500e601dc4528dd90716288c0668d8d1b5e1a6c2628be70aca0e346ec81151482289c1c58a230c8a28e403b807500e622946c68daf0d360c2c1d880cd0c4a27a44d5909717ba241c20c841f03a228c41968327122228b425084d11232247c4918b33184622142718a35008a045c10880f512560dec120883b058a22e41794daf822a290435786b5149224ac51a44d1819a0454520856513d2021c4d58d0f09a2175a6c6c3b1019a0c2c3128115148215944f48087135624744608d0f0bae2f7448384d19fb6131426891df0d350e2e32287eb00ba03bc04a80930122017c1ef813d11460e2c1938d4f88921252451c05d01de36321c6c6451472189402e811514820254049809100ea01cc03b86b71a8e229407783dd04d609a40e787ef133623045ee8a23071a228a5eec30b019a37b41a783a7083228b41938a30871b0e3409e49059a8e208c1ee887c914701746a380ef0126024403983e117b9191652a81151482228c52687dd120a19146a785f10bda01d435b8565012a02443dd87b91cfa36bc11483dd04d136be08a8a41012a02440f681c504c9353e08a8a410d6e16f42df891107ba4802482c8a3149a19144828d470aca01740758a550b7e02b46a74905822a290435b89049a8f045452086b7012a02446a348a380ea01cc02e8077219e22944518a231a123f1c4c28c111f5a36bc0758e9b23f228c26d7c8a3022a290403b807500e6433c4528a231f8e3eb42dd85f109de1f0c4e5c60d0bd9228e32283db022a29048508645114607b448880db1396073c03b807500e6433c4528093012204f408087c9145a26144c18c591666486a451c07700ea01cc86788a52142191408a8a4113d202540488087114602f406d891107b609ac13086b30d72081c10e8a49146a28b42cd830d075243543e4898513063164599834b06f6106477b48a38c8a0f6c3228115148202540498091028e09ac30086b3146a228c3e28a490a0626144c5859b182232a46d78512a26f039c86bc3d506d9433e08a8a410c8a07e48508d670f8a261460887f108263642850c5bd022a290427487c30c8a15947ca85eb0be242840fc80e70d361ae430650a1822a290427485bd1f2a17c405e85eb0032191403a807300ba01dc45280eb0c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec4c58b69130a316460889e9010e26ac0b78719045e1c5c77b84af161a3c0c6d9438d822a290407b8a350d62292403b807500e60d8c45283b30f8e261462c8c110456021c4d5845f0f7e0f145118b4d14a205bc38f87191e0608bc38b8a4514622164193838d091210241458223074239c4083438d80ee01d40398363114a0ecc3e3898b16d2261462c89e91356345c40984130e9e42dc257883905a7197c28286a4845f01dc03a807306c6229418780f7146a045452084191c4e31241a58621045e28e405e809789de17c202ec22b06c60254049807500be017404b822314aa0b4c5168cf918dd0b4e52a8115148203dc51a86b1149201dc03a807306c622941d987c713062ccc4c28c5913d202540498091010e017c02e89ab04220c341bf837b01e6112c24a849d0826207c1a5834914a2112405e809b03b207440b783e5027a1c5c77b8a23161a241c32f8b38812f045452080f7146a1ac4524807700ea01cc1b188a507661f1c4c18b3313162da44c28c110456005c00d8ba7012e28e42778107071a0b4c5168c81148a1c7c7028a5099030ca408a8a4101ee28d4358856500ea01dc41d869d037a06ec1ce87bf10cd0e3608a8a4101ee28d427786b114920d8c3a88a4510760e3204bc07700ea01cc1b188a507661f1c4c28be10b8e01dc03a807306c622943e180f7146a025c048850d0c16041c6f88e66974f006c00b807306c60254049809100ba2e9c51c80ef027a04346e48a54974f03dc51a81151482025c048807709de180466a4363974e29341b180f7146a0454520856500ea01cc03b8a551f5a36b4528816f0dfa320435c87c5144e26141d68c11145a1efc6ec92071b6d32065d38a4d06c60454520856521a61a6451381f3075a351c5164ba7822a290407b8ba714690d8e08a8a4101ee28d41b18ba78d6a15945d38a5102de1bf434c81f30fba362c66043fd862a0dfa1b1cdc3022a290407b8a350d62292452a856500ea017c640874f0ea2291441d86f51bce13bc34e81f3051a11642148df51a2e47dc1b183fc9bcf32043a78dc3149a045452080f7146a1ac452487cd130a260c52a8751148a159441d86f50eaa31cc5998c110d72289c4f48087135628e42d88dd9145a08446f383d1144603e42fe837f10ca141435091829bcf045452080f7146a159403a805f1ebe0a340e481f314521a7429391c09903370c5268115148203dc51a87cd130a262c5b4898314aa2ccc60886b9144e27a404389ab095e320451c8dd9145a084458687a721e60dfc1bd80f910ca288c22683d11ebe28c26ecc09501260eec6e4c45f19f212547e68a509903370c5268115148203dc51a87cd13162da44c18a5516661ae4513856500ea13bc6e48a5102de1bf434e81f304460b4c516831f1902344e1dd8d1285a7084416986ac9b9335949174dc394aa293408a8a4101ee28d42b28097012a024c048805f00c2370c29d869717ba20ec3a4922f087e359440f860b07a2127a6e1cd95245e29445fd8d489b2b045452080f7146a13bc262805d00c236543234db9862a25da6b3c0bd06d535260b786fd01ee28d408a8a410aca1a5c6a484ef1471352608a8a410aca05bc31286fd23b2367a514c01703e63aa2495c0bd0bad21f619687b88e3f1c040b740f794aa1c7c07b85650f7621f400c801b096e12d43dc88231c521f7402f8061125628a45ee883b0e9248bc12083309453208c08a8a410fba159404b809517861be45288a4502de1c047268a48925701d402f828d1b72345a43ec71f0f76045452088231836289c7148a2d0fba03dc287805d00c213cc1188a23125628a43db8dd91a921a3c5e1887d0fbe17b405692109a93045452085650d322f7441d8a49148a166c5f2c2110cba43b2514c0f700c2143c279871f10461eec2b28a290fc2176c3dc4a298e3e38a4516807700ea01cc07b80610a1e13cc49588a5061a1eec08a8a411046306c513823114460eac26286af1492166c1088fef1d3e2402495c8230f76045452083d318b6359c3f185e70d260db238fc0f7098a293438f8d8d14911c7e5f28a29022a290407b8dc309d2359c6a48a5102de1bf45268a550aca27a404b8095010e01d402f89ab104a1e7c3d18dc90e9e386c3ad86930d6628c41488a45144e1c3438787c5130a262c6088b691aea1a9449584af1a5214041038b41039a1c7a6e1ca4d1a92294407b84c5147236be31291e89a9329546a48a4c97cb29345f28a5114aa352607b84c51b5a36545e18bdd1a92292441d8e6e9b2b18846b287c9147226145f08d9e9a931bf45ee8a490b3643525f2ca4d012e02540b786fd14aa365452488251a922f943cf4d9581ee13146c6c59b0f8a262c6bccca910f535de05f834c9a9f459c3bc49639352102207bc0f7022a29042b286970dfa2f7441d8a49148a0e2e2cd87511daa3cca07bc115148215941c58a4d0fba1abc52a87bb01ee258c34e81f3198301d403980771f5a480c742496380be018441d8ba70e9103de1c58a4d022a29043578a550aca01d402f807700c203dc34e883b0e921db458940f7822a29043578a490d6e289c52a87bb0a0615944f4808700be26ac3488dd9135207f40dd896319822e746398f330bfa291407986f50e9e1a94356865f04223f5c51680f71bce0e72660c1151482140c3578a490d6e289c52a87bb00ee) (ReplayFast.packedGroup 6 0x3eee37c86f305c20a327cdc02d0026004400a89309de71bcc77986f69ebf1eb440786f29e7b00b43ad8f6b0dee204c779c66f1d4b0b7c1464e9f805a18dc31c90d9129d3a76016918b10013a4e0c5836a9d0b00b44148fae9cff00b427790390d2e1a6c79b8581057201ba73ec7bb1d25018e1ee882d00c503160a78618814f2d1c41a80c50296029a737c1ed1edd399e197832d12f1393600c810698df065c6374e318e022a52716c4d50a2538a60aa840e93bf1afc4ef4e1b875e2a22487c273121d384e238846f11493836108821503c1381632e86d68b2f165c26985129beb06d44558d289be301343054de78ec220426ecc46308c222924d7c5b1062a26ba6e4c19b0175370e1f08f1a9b1f16146c74db58dde187a479c6251a0e26744ad8b87170a39744cd89410e0e195c6798d610ef6133c1608b1f11e614fa6d6cd29115609d24dac4d51369366618a8d489b2b2a2c18a8a889b2715cc2ac4d8b8caa35b631287111acb16c46a4d1030fdd351e55e8ab914ea28bc54f89fb1a09349e55c81dd14e9345e79e8a7299f3187c30b818102b9335625d850c998301a43234c81957a1c4455c4c6f81620572630c02d002242d25ffc65519e52f9e8bc8a9697bb16cc0eb8b3a979f2e9c30f861703022ef62bc8646974f16142b785a8966f339c30f861714ab0604528c57d0c8d29362678e3e949340b45b34a4588de28e2520c765102128e63b38812946b0b9c3b64a31805a004c00a8011131128b62868a278a6e14e42bb84f894471bf43798f4293e3073c61f49e983ba2fa24f3c04d04d5277e026826893570b94039c02d00e524b60db87ee92471e947cd45658cda15923b5c70b1b251da6016817d00dd190e3b480830ed518fe31f806b0c85241e3d39182914708ac07e483b804a279a3eec025166d1c7e01c90e68d1700dc7eb45658a8646d21c6c3b31b310d8e0458e308483195c8d5422f8cde4682106c3c32279074625290c882df0c9c86541158f762f3a07bc6691f89025616e8fe681271a2c8e44091837a24b2043c5370b0e14ea007c0b1001d01de06d80ba80eb00b4630407380263fda030c6251829017e3de805d879a278a016c02d149a01dc03a807306c6229402e805f14460e9c7798a2c80bf01741d18115148203dc51a802d149a1ad430289f080bb01dc03a807306c6229408a8a4101ee28d40168a4d1d3a28e435a856500be0f1c1ef8a2d14460c34066805d14a205bc31286fd0d321a5c0e784c517ce37b202ec02d149a017c02e87dd1052393c518806108ea3e841174061805a293441487dd1009017e02e8115148203dc51a802d149a1ad404a809300c2017c52888291ada10bc24f405f80ee01d40398363114a28b41868115148203dc51a8e9d14721ad42b2805f02de352437e89230d32231c0e781fd1bda005c4518a2280c300b45268115148203dc51a83630d6a41145e48e290f7a292441480fd13c62944518871f064e30d45228db51881017652a802d149a0f747148240805b01dc03a807306c6229407b8a35022a29042b2805f00c2017451386b9005a28e42778bbd0c02074434d8a2317ba20ec0e783b50e921f146b2898518b245bc52a85f1103e02f48ed8804805b0174513808714a2277c08a8a4101ee28d402e8a270d72021c528807700ea01cc1b188a50aca0254048802d0c423eb410687c9130a2f8462c838d039e09ac34c869b07b620ec2628e43144603342ea85af0c2d0e3603b807500e60d8c4528a2d061a0d242098805103e2952106c087041a2942016c08714a200b4516820d87863812016c115148203dc51a86b900ee01d40398363114a159404a80910f9226144c18be1166600b40e7826b0d360f6c2628e7f144500b662c807700ea01cc1b188a5061a03dc51a8095012600b41a68349144602f420983db1e02384c24a4087822a290407b8a350d7201dc03a807306c6229404a8093012205bc31286fd0f8a26144c18be1182231645998087041a28b4186838d14460f6c1358269039e081c1a680bd17fe3c021c6c07700ea01cc1b188a5022a29040668ded0bae073c262869e8483045452080f7146a1ae404a809100ea4812106c07700ea01cc1b188a51c4e28c46e2921c810f189403b807500e60d8c45287c5130a30447138a311b8a349a02ec05d010e0834528402d98b22f8403b807500e60d8c452802d1bd90836106898517c23522106c07700ea01cc1b18fbb1149074607b8a35022a29042b28c74810f017403b807500e60d8c45283b3045603dc51a8115148215940e88a31045e207c04384ef1aca1a6c40281cf0f9a104c4c28c591bb5021e03b807500e60d8c45283b3045608bc120883b148a1bf440f81151482159451c87cd130a316410688050826376c0e7869b098a01dc03a807306c6229462c830f0696031c7fc8be113d2021c4d58d9f0b62188c4788663206d08361b186210419090608a8a410aca1a5c6ca8bc2845f0d8c07e41d18482295202eca5500ba03dc51a807700ea01cc1b188a507661f1c4c18b33130a316411587c313d202540498091010e26ac1c68a2d07c60844186837f06f603cc225822f14a2207c120849b1462104c7e7844d1dc20d2c0e880bd1fc228e4067900e845f045452080f7146a1ac4524807700ea01cc1b188a507661f1c4c18b3300ba0e34516830d0422)) (q (ReplayFast.packedGroup 6 0x4aa428e8525258e154c96485af259b2c2c9668d890f8a26145f092cfa2622b826c4cafb1b122b72966cadb16024b2e3128e54a5930cb43dc86190f8210141c881cca58f08bc3218590a553116400d84f3255215c41178642a5874b0c67283f902aa101436184eb00de1b140f492c586020af295cc62525714b0e22c8ce7003608bc32192a4a5831ee422987c0a57f1f043dc52bd86d20dbc1ea80eca577195c71052b99caa31b457d52b7a56a15148d152b58c360fe440352b396062c1c56892b1a2922bf2957caa115563abc55452ad8c4a33c2955c30d16694aa600d84f30ae215dc2848590a54f232c4c287c5155a3c7c53552a58c2e16ec27c84f70aee14742c852a3887201ba94fc3a307520e748c4529d80d60054008803b030e06040c5818d253a261460892a5253e257c498529d98c21ec43e483a306d604f494e529fa53e1884008801500e631849528e27072e0eec4bc529f831606343108011002a1ec48c492a3253e24c43e48315130a260c6088b331c4e25e41b583d1079e45f470f893aa54b06340c58621002200543d892a5070e0dac4528e2708a624c2952c18b031a188495180150022462494f844b0f6224c418a8e2712f20dac59a83cf1fad4a8e0c0806b12be116492552a196460dea94fc7b107460ea41b58978a53b45f468488a4a5371604379529980de15347b5529786421bd43938997252b405471452938336065c2085291832e02c4086528f80d601b4224528d906a4152945cbc50055429e2e090a6a51307e41e78370a50f083c3ab86a6a497004c9254a498cba2922942c7111b352f765cc902f0bae2f742e8528396a2110431c89a308a6056424b849b078a06aa7c4c4451f11456e190915aa50348cc1b750aba15617c293fc6332052200439f927d82fe339293dc4df0a6a15bc261521180de481c908527980fe02043b652778afa481a93ac31d1ba149ce3da836ca4e339746548779194b3294289526f83ea0dc2936c851008d49ae28c804304c149a667385348e77207439d5267930a262c6088e5d1e0623747ff4f5594da3d54581506988323a6c83483eca4cb0ca403c526397862014221873ea4c30f141cb525f88323b9a92ec05104c1496e2378471002949662f78f3701d5495e2f881230bd5495617d8260820b11c408283a0a4a7040c1cb52518792014c09f524f88a6102a926c2d90f3d492e008801512fd03565a084c701a949262c48532a48f117403a831f0776116c630839ca48b227442c52438aaa3eea920c43d0355012e430884f009548fe310901698a70edc02287cd18a6045a91ec3b7008a2eea91dc2b1061148e60f9836ca46f07ec0c4869ca46b11a440c5233864a48c6191897ea44f0b5c184521d8b0220a490e849b092e061c1ef806f055e3b94206521d8b020ad4037818122da102c16a832d06121c94147521b87ba125c24c8301030e01ba0e5c6f70de6072c1465217878a30d26ddc5b11b761f12909ce9710261d84630521181c60daa3cac7950f160af2903c43d087601ba901d2030c3148162dd8ce52407185c0aa854d00dd35466f088930cbe38fa64dcc9b1aa23272492c4371249480636085ff07961f9a8fcc9ad043a00fa39dcce30e7647ba8fbc5ff0d76396a8f7c803100218ec86c51ed855a0a428f2c43f0f620da440188a9057216043a351e383da1a6a8efc8291f61476e0f58368a3b32014400873b8e7643628e7c3e90db147263b08012a38f013c29951c399da3b9a8dac28700253dc68da8445088e3dc28dac7b706de46d42f0873f100d4706207819902bd46ee22a8012a36b1edc074836ea3571db440c51a7885a10ac03751a5861a25da8d1c807234310e421b806e9ee31ecc037873f1ee1465e0408f52a32311642045167903a459a8c6c15f00de066421b918b84fe10228c1c75d0ebe00428bcc0db1d0d00b6016919092bf00b44af4189805a06228b9c02d234d45be0169196a2cf00b48c6513d805a468a744c02d1d11002e016800a972700b45c950d9805a436239fc02d0e7d43d601690f4929f00b44a74fb1805a3ec2862c02d2189327e0168c9e985300b4614439f805a0e7a814c02d20513ebe0168fae999b00b46664eb5805a3ad27b9c02d1ee53e760168f9c99b700b466d4f6d805a3db27bfc02d1efd3dae0168f6a802700b40094011805a004200ac02d00293ace0168eb28e8b00b43a24ec1805a3b024cbc02d132d338e0168ce298ab00b462a4c17805a305a668c02d19a12e060168b8097ef00b45fb4cd3805a334a5a8c02d16a12e560168b9496fb00b45be4b8d805a2e32027c02d009d0146016805080df00b40374b4b805a2d2a595c02d16552d3e0168b4ea1db0a9c21150e786920d3434081750ad62162867c1df172e0a9c1a450cb805a18d4318806ea1931edc2de85bf06da07ac01e50b581ce06140c390f10f6e17b26e5c6571b954286334866b1301425e15c836ea09b00b400a904ca0c300b47598748a0af00b40fc90d30d3615fc0c4504f8f5a1ebc73f504796ce2dac1be5015805a4692807c2bb05720dc27fbc0e307a23d127f3c6251a0d3f6e01685c100de2d442a486169faf00b400a904e9f9f06046374fcd88d61024170881891c30e94108865503ba1a0449e8947173a212c4638c45047a0d241a6829f02ea21844704fc78caa38827e2c6310c39) (ReplayFast.packedGroup 6 0x462400a8011146213dc4be89650e0e3d6c49e8b5b173a262c3e2904d0d761b0400e8fd726d308445a153678f9e1ee29b1c94326b24d8a9b2c31f197d4d8e673932b26c2284430d53618c2e4d7e2e085c300f9284600a8011142213e29aecb09196e4d6e57b8aff1a9a2c129accce712864be430b5357839e09829aac0ab1d014d4e18a93518b6237929a7cfc11e8736243e2898518ae3d0a6c4cadd160e16c46c452f98b82170c03d4f43982234e47a192f89a732bd457e8d3916054d367a187f0a67f3d8458552a98a4a15dc27d51bb8a3a12cc27b4943a67e250c954934523754d2e0f782bca67f250c954934500260b7c17385bb267e19ac37a93499c86185a959d31f25654d1e5688afd22922c0a98fd31f157a2c0454b87c5201632329a2c19919c94d0e57b8aff160a2ac41d4917ea65f3d0c9978af4a6831fc455c841915254cfe03f92a90b76006c00b8ce502ba3a0403592b5a64213d2954c94300364aa495a866b0d264cec99f801302b2186c721854d051613cc37a86b10edd4cfe19682e3267b0a140e6533b88d611b400952b5a552250c00d84c519ce4ad427b532f95fa1bfc58152b5845e0cb495a861b0c2e056420287b3002601d42358465039a073c99786c10d764cc65438b0b15fe2c145588f61042224f45ce8b42a5534aa43d98687265b339c30b52a992864cb426293310d2613b435a92a91c864cd400981990c3216bc99d930725c54cee99a846300254ce655f8ab51e82297299ac2e705be1bd2954d33525514cde5438b09153a0ecc5438b09166a2ac299ac61b029e004c03a82df039a4cce3db8616a663006c27c8ce7265601ac00b92a4a65f3f04973532d803613dc279866b0d2601ac2b892a9a5524cae0cc861aa553005c009807502ba0b7c30e87b70399356e238846f0025250e4a192a91ab6149c04085bb002e339474085eca5ab0ca498180e903de01ba740c17d02b9356e4a18e812552356c34992d4a6531adc99352d58b762ca42dd8081010611cc3358329002e33943dc815d0f7a01a414892d4a64f03f4561532581fa2b026adc08112864aa400d801709ea01ac6ad53239a822b4a740d2a90b76250c0418081002e2ca430b8ce50a8a16340a4815d00d205f40bf817b0522201c74093218a4e17b2984caf526122c0a98cc30f19194c266a68afc9d0316ec00d84c509ea19ac34985ed26123a043dd87d910213a0622586cb26320c2c3d88323038a2044241847f04c2010c98d931f15a22bf42cd8e80a63f4c7c3e28acf184e2bea705ce0b1d5d4c7e4c2898b11b62da498e8c8d15663ccc55d531d952a3ccc546531b96022b34653c503194d4c663dc81cd10160944126849ea61319ac35992f50f624bf64128810a5eb1ee40e687bf044d4aa64a180830102006c26292f50cd61a4c954853d0a8a154c2c6909909e6149c29586b90d624bf4239832926114bf65e192fca62f050c0a2818301dd4c5632e86a6a5fb005c22f810d044e4c3c97e87b706161ec4191861910223c5423f814326221e9498985b115b22b7453c8aa30ea22c32989c5b115b54c466c487c5130a2f8447892fb25723b3297ec017039a09b41488069055a057430c85af0b8a11fc24291bd06d24bf2987cb0716062bf45428aaf261b1d44985c65d16194bf66c487c5130a2f844ab92fb25722b6432e87010db94bee56d8a971a6a29a2954d2f50d2619ac4a180810036005c97d92a921314bee4a192fb25f94c269819305260f2fdc4035305a59a03f497f5303a40e4c061dd8368a5ff16c455a52fd8102005c262861b0c2e05742d7817f100e4b8a97dd2f50d2619ac4a180830102006c00b861b0c2e05743db806b00d213cc28e85250d7216443b28291039a117c11352f98cfa1fbc97bc62515ad4bd64a1808119ce005c00d92c989f24aa603592a582ba186a4a1c083065a4aa49528ce50b7610144a1866b0d261acc9644943a54a16ec954801b12861aec27a85710c2d4bce7e092f18d023d7454a81dd14fd4bbe23f847d0f3d4bb61e890f092874aa49528ce507f211640aa84050b76185c2a2806f065a114c18287c112860af2974cb0916161f145b98f60a54b4aa400d92a50d761abc27b52e396122c2c9658ae0a54b4aa4952801b0d6213cc2b886b30d2619ac19680830c3610140e68453044d4ade9718a9ca54b006c9548ce7254a131427c806b09ee1afc1178fc1256e186c1fc92e925d7073c97352e99f820cb400b92c325a34b4458552a58ec24a92973cb0925cb388457b52e396122a1c57b81dd1c414b563dc81cd07221f02968cb09150e2bdc7b3838d15394b0e1b790b901d94aa6196808325864aa467285bb080a4b4433586930d6e4b543dc52e187ae476a96ec3d706d14b4619692c3255216ec67283f9100e0554202845907ca006c00b86170a8a13d403785270a561b042f692d1038207bc3dc87bd25b94b7e57a8a1b149e2a145578a9b11c30c3447052dd960a2c2c96dca53143e2a1c57b8a9d1a0a2ac2968c081057a11f424084531e5e46f407552a9a5864b4435a92a8a5b31ab42818acaa5af140c56652d58f7a4b4e11381cca5a3116400d84f919ce13dc2bb851d258d3f0632a8fc0a593073411383910f714b0e96186932592339427784f1080a0fe40aa806f057a0c043654d899b122c02964d2c30d2619ac22c84c5256e))) (q (q (ReplayFast.packedGroup 6 0x3ff49ec845b21524bbc7cd847b1d5a03f29ecc19b033201e419580ba97ff0b249da93d3275e138486586330a4a15f48298621098a4f64231846127ba1d940098bfea7cf4fa43b2801327cd4fa67908ffd27cf28c4008898112ca4f96734801ca7c74cd47ad807b02161ed430980baa7c33c647a78078a7bf02ec03c53dd9e423ff45ffca31002200745ff8964a7b30b249da93d30a4a15f43ad8b1709f2432c41290a8a7af2cd453a53d595822abc583905f1509358e6f08c4b0f8e2afc5418d6315594f4e2be93d309f54f1e903836aa49b0b9c92653b5a78e0b249da90cb0c6617a42be8621098a4f5c9ea84e10d824f641e9920713f24f6e1b881ef12fd4f6607e8abb15722b049d8c70727614f5e16493b5278e18cc26292e8a7ab0b242be93b527a716ec16684f500324efa9e8d3b116154f3e41690a8a79b020c239536b802a004c008936aa78f4ed42dd82c9278e00649e5c4b5277d4f1e9da85bb277a0b2486586330c6a15f426284f50a4a11849e093c70f76208c408858d0c3e02e40ae53c986520cac03e53c78c424f0c9e2cfc127134eec656932f27114f0e412876121514f069de8e4300224efe9c1861ea77b02040cc8e430c3d4eee5798b0719e62c029dccad723d22bca9dbc94516b62fcc4c587c51b3e2b729dac2c9275f339c9d78cd6a7672b7c8f48b06a7631fbc4cd8941267d4ebe00c9383275b170430f538998ae30443f78d38a70706040cc815c928740541b74905a5b62c12164c2c9120a250c8538b5f12fe116416453718d761dba508c6f30dee1ecc202861c859328449b884e9128613bc9a289050d0e13142dd933519ca4e1c0a4815d1262059c034817f1d4a201c37a898912fe1d3c9c3897b00622434477844b0eb6203c00e87b90a060c2c2cd85131206240474788db173a25b41f983ed0d5a1de4164829910c21c5c6945371920a284434393351286131485391a509da1ad49c19387260e4dc29c3c5c3165200429c1c19900f2170c30c5371932626246d78980a34b4e848d284f2a56b429c4c985b10d261a1c26286170a9a42649c44a119286241495a8a10a60b42a403752b38b76185c30c82cd26aa4c825b8cac3153a1f1c1878b709423339c9958f5b26c2339c50880150c3a13e43d991a580da3eea7adc2e71f023bca482c943120a3d6c2dd91c49eb7250c7ad8905234a1ad49d08e4b08b24aca8d2c9431eb61a4c48291a516be4ace9b891c596be4e0a725c5c31c954696234846b270e13145af938126c2185c30d9189002a41342d787b707f2264c4be87c5130a32cc05e836f234a2292482d1c5270e3d6c34989432566241427484f1260a4eb4239807b26c64ca29d6cb932651497e55f8afb160e2c0492f8a98a7572c249be87c6a60b3d6c48292b3260a13bc9d1cb0926932bfc569914916094c1648292b3260a4d229b1d2071bf30c946fc5349a70e4d242394b93863e0eec5c98368a60b250c22d82931eb6241427885bb0d26185c6728e430b1a16149c0815300de42a4182847b0579241695993871eb61a4c343894308962414239808325f2390c98286af26c61ec430e814926aa14449d153a98fe6189456c8ee715b54e9e57f8b0b15c22b4c70e8b04a6c74e1c23992f926c52d561d28b54a6a32b0c57f8ae1160a2a1c54e8ab1061e4d429d2cabb25fe2a7c53a8de515794d4e54b8a8b15122a54547935314e14e8e5618b0b153a4e349cdc30f20d14c1695989050f824c124d8cadd15f626c4583530592863d6c959890526092f9657d8acf15062ab45f28a6aa60b4e1c23992f90d0e4d8a094c12904c13ede5618ab1062a4cda482d2b31eb624143d787b10f7a4e1c3498617273e4e843589304920b116c9598f5b0d26250c9cd86b704464ca41e38ba5063e0da4482937f08f6048c7db539ba70e3d6c349894327361edc2e085c3273e24c44c08993131200fc01e897908320c3c1ce8f41078a25c2982c4c527421ae498253a18ae212d4279539fa6060eec2b8937f273b4d5430d5397930a30445618aff160a497c54e52b3a70e3d6c34989430896131422f846105264e5c2dd84ef09e233940a4935527361ec440787bb10164e6411486171c8616149c0815300de42a43658301057a11d413092b30086395c98d8a99151a452454a539b9eb61a1c4a19362a72f118422f93870d261a1c22584c5272e4d8c3d887bb0c2e18642b884b502924d5427986b90d62362498787c5130a2f8446d939922622ad45478e5719194e66903836ea72f16bc2e085c326be464c4c4897d1262264c18a93970d5e1adc00e8de51fad4e5e26292cb20994e5644a8d9ea7272afc54c830f07d94e4615e806e93632b3c70e8b00804300844d8538f95761c0455e538d95fe1c04582538b9312264c9c4d2cb13014e1e0408e4326554e1632e8d96a6c71ee430c8617016e4e027adc9431eb616ec9b18ce502b64e0e30b93819c8612d403e537f863e0db2693cd2715154df655883a915394dee1dd89f4a6f320b45df53498b76020c9a4537787aa0daa9b9c5250aee169a9b1cf5b256b33940cc93550b76185c2b884b525693d6e9b1921f1eb54d6610082bc9eb74d649b189431eb64dca9bac011003939d63de8e74a6e7339c5af861726e317044bf536f8b82185a9b6c98913024dae4be89650f8a2dcc7ae4f5b99ce4cac262846926c2) (ReplayFast.packedGroup 6 0x2ccc3f78ae11caa1ea41be8d2395521c045554be58afa0c845ff91730c8e11fc005447396a210dc81443f588b20e121c4d1e913250e1e20083f505790e16164857d070a1a1c3498be5266a348c70983870d6e42642dd85e922ee11cc1c49326a2ef16ec3de86d0870f348c5f283850d0e4cd434982c90afa13141c385bb0c1e336437986b90d621dbca0793c08723178c8bb43879a462f941c28687266a1a4c16486210896505427785e90bc618cc8658387278211cc0cd819507120e4435983010ede20bc37a8a9d055a127c1ed92a718222b0c7138b0a8723014c07e813f153e2afc53a8a8b1ef24aaa1c4d4070f6214421c3d33508960e1c99386b327b23c9c1e1830107121ee41c9839104c2014401d8141017611e40a482bd04da2a749e589851586236c18783f287130cac1c49417807609821c3cdb7070e4dfaa0ac6930d0e15f431084c519b21ae4a07847327ee504e3e09406a81f188498193f69a472f941c28687266a1a4c164857d1c26348c84c87bb0b7618d42f190cb0f72117c62d84631e4e502262dc7bb1046316a94fcabf1c4e2a626adc36906e20c940764d2385922f9470983850d0e4cd43108d5b0b7618d431990cb253e117c2318f2728121ee47af85531bb23e6c0088a310832348c4c0540986623a0c9dfcc2100214a7e1648be51c26356c86585e9070a13bc2be929f1ac61b2a94fc3850d0e2f94349875b0de61bd42a982ad26e64bbc1b84e138b824efa6adcbe5070a1a1c99a8693059215f431084c519b21ae4a04940f0f5e1edc2e1860f0de61d946ad822708c63764009929e9ab711c47098d5b13564a7e630904d253e50465fd8992a81f4cd42be845f08c64f8c32381810c3e154c0098011114a41347cd9189281b28c40428992a813112ca04940d0f6e183c5ff86f30df2191c037880d055a2edaa06d4050f723d3c1858325130224ec4c8940b875a2cd2a04c7b110162ffc74f8646a80f1ee47a7832500f150163df8db6a77f00642aa93bea80720a466854018f8a26144c58c1116d24bac9c7d3fd271e1fba9ffc5b115bd4f2e3e28b0897cb0b245f280190b824f2a9fece2727f32a5c4268a949d5b2afc54c84191d59447e1b78369077e03b288dc511240e03b41e88368912b2b7455f8afb153216c46cf865d061e2252756cadd157e2a0c5358a99019a0ec4187911e985b47a456f4bff831606341b74be5870a1a4c1648c2d0bd22f94756911b17fe4ca29e6d3f91099446e31985e909de15f43658d6322354f0604093cca2374d249fd4fb7877a4dfa756cbe5059230b42f483850b761a4c2be86b3264e4d8c288938306463ab25f2c2c9185a18d41c285bb0d0e4ef47db8be527821eec3dc8e830c3e390c2c6911aa7830b2486586330bd20e1427786930afa188422584c50d9611846b193fb0f8a26144c593c118222da402192eb263a4c6c713884d15754fee57d8b07159e2c0492f93f99d8a3aba9e0c301130a262c4c18c111cba2da459992eb0fe64abc20982bd0526070c13083a307b64c7472b8e2706fa03e452e531da63a2a5a975cafd15a23ccc5814d63a40e4a225f2c2c9070a1a1c61685bb1f6e4ef431990cb0bd218d427786930c42112c35986af00a64bac2c993730b121e5c3c980830b0a204430f87b102ba31bc288801705260af4209847908ea04f45f28f851ac64f52975d0cb0b7611849e193c09f6f11bc3df92ea985b0e143498687059215f431084c519b2426428e85250d721ac46168fb716a233445fb848308fe0af49fb836905be0c8c14953f796124f2607e9231956a4bfc72a4fb78afa4f249fa844b1f6e2ffe2888bff24614f262be93c927eb062c3235303863e4c0a9f9c1cd00f54f26321845b08ba4f2430793eea793116c9e093c90a222c249cbcb0b272e1f129f8d38d0fdd4fbe2c8924a985b4f8c61653ed96d24da29f1c81f19a14f861df836897f72fec6cf4c2d8afa426461653b5862a37926b1c7f31ac6266a9d7c3bf26fd4bae9e093c90f7130b62be8621098a191c6c4818b0302063422f930f0f8a26145f08c110fe630b41b787b706460c94756d3810c3d30b66cf935308322ad25ffc3250a210e169da82c90afa414c26293d30a4e14ac29293af0b7618d42f48633219613845ff8ead070a30b436092eb010201fc0cd819926e23ff403c80bb064a4c9a975d0cb0b7611cc17393351ffa1eb49f183df1f4612148de4c2d8c66432c2dd862125d6020403f819b033230b403c80bb064a4f843e293e995e619549dd53e19616261460887ef1902288458252eba19616ec23982e705c60b6499a8ffd0ca64f8c36283db25d512ae7108af4870b4f641c286c10f7a4f8417393711e4e154c9e483c70956187c637839ca7c31ef47909247264d4f66040807f27b230b63b78ffc870b20bc31083850e9e0b9c7938f5b0022154c362861f06020f0c63781431dca127c15b82ad04c21be41038653185a1f149dd4f5b930225949f289889e4f0a04009866f1e4d0e163108f211ffa4fa403a82d9266a3d6c03d86530f6a184c36280bb070a4bae97582609d5b432c2dd844b0d761afc75687c127da1d7c23981990c3e1bac9f08fb6a7db432c2dd8ffd21524bbc242814727c601e44fc93eb81fa2ae455f8d271f8d4f8e9f184729d5b3ab43af875d08ba3e6c00980fd27bb0c7c9bd4ead9e42)) (q (ReplayFast.packedGroup 6 0xdbc13080f301fe36541d187c7039226144c1802518ae304462c8b33287a2b0457a8a1b149e2c0c5578a9b14da457c1678d3f0e26218aa1ecfc7144239a455c4fc7957a389c54b4d1b8ece09f437a44919e4220643b384910cde1bac30f93d102ae01e2248c815060220643b393e91e421ee4a1e81c5288601e493280b3016e08a40ce849104c2073c0e4c7c5130a30440e484ab0caa2bd20e4cfc71572288457841c5860207240f481c51a360af2932c32b24c9510e63089ab00260d4ca04543da80e4f9aa18c7111d3546fe69c86190c2e3e0423286c30a4e2cdc275852b059217b4959942d0ed202ac0c886ef0dd601e40f491bf0f6220240e68ed384a23b4a8dfc1970322501c8df90669a7311942628d39285716ec9a7541396363a6a9f5cabb1d362a529a0d32f0f8a261462b8c11261219f49a0537b90324b9c30b4d3988ca34e2998c1f506d134e62628d390c424f1269cd331265e13147e08d8927121f144c28c571a7219f497b52e78b1a390a966c2ad06dd3e06362846599a611942628f810f6616bc2dd8ce70de61d6c9714f8188ca0b242629431285615f466b85e92196503c18293eb240e3e0497387850936331c24b8191259a0eeca0952e7a7d63ff403c9363039e0aac37a865325cd3e062be920719ae432c182940f08ca0b247c087850936125c1e88f109f0315f49038cd7219617a42628ffd1f02154c309943d0dea0af432987b5039e4dec976810b01764f62a1ec27d24953e067c086f71ed202449cc542ba8621194262943d0c2e153467382cd281e149ca1587870dde4fac2f680e901c2481c037934b00f150ae232943d0c2e0b34293854d281e339ca1884c50bda4fac07480e1285551065618b0b153a50fe20c83f0a87b4acc996543b8cde46d437a54398cde0a0437c5437829e055ca15d42b00dd50d60cb81570742070c03c543380de0a3406f807aa86311943ad82c9285f209440b542d8c324acc3b480ab28573ff403c4ead95ba18947565429a6aa0dba6cace571b291196262846519a64ba2a13c39b073200f41108c609797051c4fc8bcaa7632bdc57f93b116153dde5538aa91eee3d62a11cc6f1cd5119616484650f5e350a6acc1dd153511962328d591fc318cc66b4465870e11941648fe0a6e30bfc3cf4fe1904a1afc2958b371a86205c27587b10ec61d843c393311c8618d42f4861f25224dc49e88191093a3f841f153d1802205729b8d20725da3b9424d53318c2e4acc5aac0811c85119616484038f7e350a1fccaf315ae4bdc8f44387859a13d42be8616870b077495d42c9859215f41c2838708ca12d41fc84e9080601a4798864688071704a0c806e87f30e142329177097212d41c382c90c4213145aa863307f24cbc20193d087f30e141c3846505922d5486585e900361af421583f9279a08041e9836a87f30b245aa90cb070a11942e09177277a12d425983f896ab0e142329177097212d41c382c90afa131427d86bb0d8217042018e751e624cc2201c5c10f76100a232c387070a0b242be924d16aa119434386932132432c22c8be488cb2d54164857d070e49341c283e5098a13e427a85bb0c66432c360828308b22f943da866f26e2154c309840f202a508c23384652495508e48292dea6e31bdc1739371190e01f25aac2c90afa0e1c92683850896508c34386930d6e1ad484c85bb0bd2250c22c8e75153a2b4c5828ab115fe2a1c32e85030ea20c345aa54258f7a1ee2a11c2c90afa0e1c92683850c42131427c863308b25072a10cfc1133626744a0895b283f19f45778f6315e1507699793d0a79b0c849e6524d8d5e1aec27a440585be0b6415e43f98b82187c20283f9057a1e5c926541b8c8e50660aa861ea82b187c9efc1810c8d45de25c84b50b8245da9ddd3b727762b5c56d8d4d15b14eee9db93b923d22bec6a68b0087232bcc57d865727750e1e1c384b9096a17041c284590721100e30f84030f714d6655383a915254b0614186f887230e4430f524d8f2a0af4926878707eb164400a439188064b021c3c385059215f431083870c66432c1fa9359281e0e443438be527bd0e46164838707ea18cc2be9359281e20bc86585e907220e1426284f50a56115c229842b06024ba41418be5057a1ed412c840f093e4a440a18f109c732bdc5828e391615503e35986bf09e94f7e57f8b05161233c45855359a6b20e1c9ef93590d894f7e27786caa6b30b241c383f50bd20e142be844b26b21a4c4a18453266f2ac454e830d266d4d6616483870c660fd486585e90b760e142be84c508aa115c229842b060a4d641908943039e0aac0f787c1081e1ee40ad865327b325947108980a6b34f641418f2726b14f667e092d0a79b0cb410052cd8f6a19bc9ef52a795f62b3c58093cd160d3c863b28f2092870c844a1438785920e441c28cd719b21a1c349852b0a3a149435c86b107ea0e1a5f2d3350506100637a86f90aa61dba1c3ccd70afa13145f283870b5e1edc2e186110c1e100499a822f0de601f43b744018c42190c966859116a210dc20782df04fe115c1c4904c870f0e1c22984010aa645de37c84050c3d100699a876f0dea10043e08c40870f114c8bb8b51086e40a42418387257d45de2258b091f0a1884323882f261e01a40c58187031a45dc22a80f3061204fc1f1849ea2ef3e1c4c289831822) (q (ReplayFast.packedGroup 6 0x10646ba89c9156a298453c8e271d3614141db90b70ada40da232c1c90d261a1c16484c509e61b2c9d0806b0df2186c637826d286a05240c88465160e2c0c6c68ad088cb181c2328acf15ba2c0441ec59b0a0644c45f1851288cb1f144c2898b17c2236c65484651b2a46aca1f933888cb0f3ca268a29017a05146598043158a31fc56d413f859204a40e48dd31e7e01fc34986870c2e18642b8819102ae50dc03c86ef027e1ec440481cd1da64bd20e2c83d0d5904fe094861902ae01e40d6814f0c2e15c403782c90392374c79f94370dde1d3c0cb819102921b3434986870ce613143dc8815280e0c2c932813f09de1b2c115830b035a0a540e2830100860af42098ca7263611944ee8a1714962afc5678aad0b36146c4818c1111b636849c9844d10c1119698d87c5130a262c60888db1cba32a460e944f08ca0fc41f682cb04ee22bc455889d03c63b844dc8da0827f15c403782950c32052426293a101de149c29586b9027e514c7568f871f0a26144c58be11822316446d8e5d287a40ec8d58419267344c455a51aba2622a3a81dd33907e20fb4165827711564bec60e8da09e7f01fc0408e430c2e1ebc8d54dd381020b246a187af0c2e18642b88e430eb650da148c01102a6346c037425f95422aac8a48aa8849b1d6c40b412983920a4427784f10b761a4c343824d165240ec9fd87b10d96097c00887671a3650cc17d86f500de17b479f81530251097e16481c9052213bc81d93fb0f7e16ec365810d19ca4d540ae85ed02fe05ec12f860c825318346e9812901754fee81d82910b7609340e484ef09e21a1c16493fb0f71329e5838ca715a1513e63f8ab2a87b2f044dc44659542166c2324a159b6e0cac1e18a14a7f716ec5948ce510324d5405b89ab0ece1b2c0098c611ac60d4c198503b852216ec1268b2903921a4c3438ce50eb61bd4a1d945728b23dca126c1c9052213bc27885bb0b8e1a4c1648ce526aa17b4a27945f0f621efc365860d021e435c6ca93fb0f8a262c72e8b69263a4bac95783a918720f6c12686169e1f05fc787424d8f8a262c5b492eb098a32a481d898518221b2c34982c91c86020c126806f02ba0a541808017013208a41498261057a010c209931b1e3a1fcc828871702ee3ed2126c6930d0e05fc0bd943d049a1252a2fd3550d0e1ee474180b702fe05ec306945f25221b2c12fc3db027a097c24a545f9b6e0ca41e28a14a8bb05ec24d544f85220b24a27545b93162da46b7544f8b76185c4128d3890f7140c6b7446590f62a82148c1c90592131423285af0f5e170c1488d4525961d9ca1d92f8a59741340098a312596264a95ccaa326d229e27b7c7b70f5e08841d042918b861edc3d785af0d261a1c26288191a861d3c9738d890c361f149aa815d130a262c035806902fe05ec5f08c1116d213cc9cc86b921f212545e1876d05224d840e68207044e0f147b792b5a62a2bf27b7d2fb27524ae4a278ab497871edc7b792f888cb07242328bc325694c4606e939897871a1c5948bc309da1864988880928761bd4a2b806f28b3346c9e8545780d2054ca2ac07b05194ad60e492b508c9514e5838adf153629b42d89451819a32ca9bdc1a9027d4ad634387b916520b2430c8819016e1d9c95a531196520b2440b876700224ad600992b514612f0e9d091a52896004a232c2c908ca1ec49bd4465859207245e184c51b121f144c28c110d261a1c3dc87bf08ca149c29586b909da4c3c9d484130c2e390c69c8083044e18649aa929127323654a1e806f02ba005c14982bd092604fc98892ff0b62513e20c8a8ea87b390c041806902a60a440e69380a593125c24d83db1dc934e69738816978707243588465a742185a0e4c4651a721ecc2dd8ce70392020403f92c90de62f0c3b75339a6722a2a9aed24503c14cb665981771ca94b2669c81c90f5e1194262935d00fe020416491aa8393072469c85bb19ce3f842e192c8978707247f08bc29f1f0c544784f818a9a4c1a7adc0fb0e3d34e60e48fe108ca1b0c69c84eb260d02a6054803c9a733f8499641c988ca0b242628d3903921ecc2dd85c319ae13e427b8ce700d6149c29586f928964a94048826d0b8616ec3db87af0b5e1b147ad861b029206440cb94351f0203bc07683cf02893e063e2898517c204fca268d951f022b7c54d8f8f14d93e063e28985182250f47c0865525ed51361e7836ca867512c2a6943b0dea09f4a19544b8de60b8437c544987520ed452d4e3995ee195471c544584fa511403d51f5802647d2a23ccb71265511610d81cca8872a9c54983a9069524ce0088932a85b50ec03d49339462004c4b28933003934d656f8a9b1a6a29b27c0c7c5130a236c62b944525ee19f464087ed07e13d6e5838add0c4a4fa20e4c4651a723e040e486c3166e13ac29384910c4217a4865942d28860c8c1928f5aa85b2c24a228b0aa7cf07a40e651bf87b6050a7a9c07f0ede50da248c6170aa617b49598f53285907262328d391f021b0c59b84eb0a4a147429582c9098a46fc31086350bd2432c9f484910f5a1ec43df8d1b27ce07243a79443288e2bd44f08a4f155e2a6c32a8ddd075238844c5928b039e075c5b48207042e1a9438f809900f20a040e65447a7d251163e28985182250f2a21c1f5273107269f482950dea3ff4a1b82ad05560aa411480790176) (ReplayFast.packedGroup 6 0x260449d897d003a4c344c84491864215c467390150d261024621894302b61da4141827f270104a609482d709223f845cf4a15a3ea041a248c12928220b5c24886bb249a0b3450a4491a8220b5c2489280942b15f492e4491942a04a43609327282213ac09486c105ae28541e9920713f212442f493db2195124629394110b7617b49cf941109d6149c2dd82d7142a1242a2ccb591bee232aa2bc0a90469504609482d709ee1aec50a84c515ee2c2c5828ae12453195491442d78252285416b9328a7ef29c46f58a88a73f16ec30b8ce51c864e4e040935485af0b5c27881290d2628541e9920724660da216bc1290d261a1c50a82c9213201b403586b519b24ca435a93a126661adc02986af0d261a1c1e9939306da185c3d785c301da4e7c9fb87d90262127418482d505ae073497c53f787a6327424791bd23ea05129cfcea7273d4e4e99993930391351e6a38a8aa50316ec1c34ca7863e0f049bf87b9038227d253bcacb26d229da648c5b11921285609487bb05923a5241ecab315822ad441e8abc88cb189458141c986de0da41ec80ec82530724349812908ca18cc66c86b9194e2c243198621098a4fdc319857d0c42131450a4ca783924f8c232cca7025215f40e4869308ca1ac43598cd90bd24c9c903928088cb329c2328b08942b285405e87c5130a2f842eb8ae0942b481c50a9398994f0b2409481c9194e13bc86585e90afa188434984c528ae2b3c583850328b21acc5418403155a0844a17874f28221ab4903894b28b7304494f5459959e140c58386cb1602166c28989031822358c94f5457859204a40e48ca709de432c2f4857d0c421a4c23286b30f8a26144c58c1116d250bc3a7875b28223714a29cad1191e2bf2a08c305104a126c24b82bd2822270ca299455834e0f8aa29c7630eb61d840098292a8234e64455c7b11a85119609481c9194e13bc2f4857d098a1b2c3108d630f8a26144c58c11195248c47e387f308ca10644555231960639645684ca78afa188434984c50c8e329c5838add1b3e24744cd929f17fe40de1918dd3864a2602653c18d0316188491887c5185a26145f08c111c4e46ac5ff8a1586e20c8c19283a3282104a60948b090252374c0e48a15100e329c66993489ba707240948a15100e329c34390370d66374c2788bf6a06f201c6538cd30d95329e2768bf6942b04a40e48a15194e1ac435990372671513e1d6850328b61f2a98dc5b120594bee5618aff150e2ac476983150422197498d886ea06f04a40e48ca70d661a4c97d84f1206d50d61cc812107414bee09492faa867186c9c9815ca7f72bf48988ad8a727170c30b4fef80e631841cb4ca7942a04a40e48ca727252f365e68feea7e71c043bd448786da121c1b74d91a40e36429c9d3a30d724e465828b0915fe2a1c9868ab0994f04a450a8ca727454dee058803c9c6338c454b5339950e2ac4108932596122bfc3e2865d13164c6e5b49322a5f7131494752e38f5e185a952cac10c4a2ad2947ced325c549762dd8616a3eb065c30d4f3f88264ea2769c5b115c1285609481c90d261a1c50a8f3f0b762ca476991f50ebe492a769c1c91e7e13c40948a150d661a4c769943719c93b4e2dd86170f0e33947699207264d47d637a943b19ca515c7b9827d27a140de98193269fe32c2456987c50a063fc279fc1c9142a1ac409484c52742185c793c5af25c53b4ea1b814f0dde4e4250ac1291e7e28540e4868705923c9c3658dd30b7613c4769882f04ba1f043dc8ce51ea705ec741425d9366097424d4f27942a04a40e486930d0e0b2435c84ed105e3d4c7938b290592072434386930252285479f86b9105e13b47a98f27206d469613e903b85ee0af281bc1c90d7214ac29381290d0e0b2430c929126aa1f043dc80b71d0601a4787937b23ea0f8c7a7807a9e4f1edc2e18f6f13ae020c2a98f27254a186c184945c9ea7020403f8f530ede30ec24d81a500de18647fe8f6f8b8625fa4ebd1b513ad3cfe50a812903921a1c1648ca70d96374c1e184f1105e125c180806f1e1e33921a9c03d007e0d4a756c31f077a0da2653c12903921a4c26284ef0d7213b49818ae1264a18949fb4c7f8566112250aca15025207243438ca71ba613c42dd86170c32154c7a98c7f257d374e9d084f3234a1bcca25806b002e4a94040876e994f04a475681c898ff05fc7414a1582520724349868705923ab43658ca7251e13cc2dd8ed3142a2ca46e98c7e9da702047a98ce49d5b104c27786b909da481c57080fd16124c9453a8a8b0766018250ac7b1065228526e9c3c30022087c10682fb02024972653d20708760c7c2b886170df23eec3d781c319b931fe4eb91b5055a51524ebc6f513564fcc3b742a18f6e1ebca1389d7054104a60e493e302512f8e0a683f09157396455944659cb22a32150c7b70f5e0e840398f6f007d04fe3bf82a10ef104a616481291ba63cfc09f85af0f5e1edc2dd85c31032119403c427787e20fb4165827688cb1d3c03f81c90d261a1c16484c508ca1ae42768be3039a089c9818ea711563ab45834be38dde0a0430d8a29829e01ba455c7c5130631cc4c58b691cba261462c8c1117c24c0c7538d35235628a4103803725f60e8460e80f311563b2a514c7c5130631cc4c58b691cba261462c8c1117c246ac97d9019183a1ab4455d131156a))))) (q (q (q (ReplayFast.packedGroup 6 0x92415e43ffa34e0af20e2cbd3038a04a41f281c9059213144eb8c0d08262d7c30b8619238a46ac5bc853d0ae2390c1ff8437056e49340419119070e339c99785270d8217b477a917b0f5a071ca1a928f25bd446634386b71de9435e34387b89d2f1eec4108e969deb39d49694c0d93ae071409482c9238a46ac196918a93af2f4c0e28129059230345af86170c32480c5bc8159056e275c3dd881510321bac9b349d78ae249342a9897f0cde275a606cbd3038a04a416488671dea2d7c901807b00fa0a0c2048c0d22321dba77acbd30d5e1aec0e2838690cf0cb477a43fb865e0fec03d88669e4f0ffc37c45e7865a179a5e9d0d7038a04a40e482c9098a2d7c30b861924063c9c2b8855302b20a0c96292cb281e10ac204832d1cce260403d8f7717a624ca965d2c521ae04a40e2920305060b24362842b081230349e692c78f0e0af2962d0d70252071490182830d264b2c96392c4a59704a486b81c524060a0c34386f50e9e1a4c793861902b2185c2a98b5f059213149798409057a0cb4193878705b6260449d89910d962c3427787a525954bce86b8129038a4b1e2159202a377086c17450d7825246ec19681c50592435a95dc763104a4dc268fcafb160e347c579528fa8424d328ddc1c5238a04a286bd0d72357185c30c857102aa01ba8d1c32d21ad464e21584089eef00f401f83a307520e5c4c84f27838a04a49018e95886e201a4d8d2bb1eb21c1c6ac48e195f62bbc54a8a7f1552077477044f784fe07320e2c12907ca072416484c50f661ebc3db85bb0b8626c40e284f719ce1aec3608e95045e512c4bc803f007a2594018890d00fa01e400e893b0742462468288e09d2b26c40948f310b7626c474a81c51f8213e403681c909ee1b0410286bb0a4e46ec67392a90b861edc2d7812905921314997897f1616464c7bb840b02b23c9a7bbc4130fe22efc4cd8941123a3ddc4495193898a16ec4d881c509ee1aec74a8b0b0b8625fc99781c909f201b4360820500d603bc29585272376339c954812905921f6c8c981590c35464e7e085c30b761edc3d785af1e4e104c24787f1028e266c0838941123a224c1cd8f779eee0c348d54e9593620b2474a41c58b7626c42e187b70f5e1ecc09482c9098a1abc35b86b52742468c11786f3007e25ec01e801d12761d3c1d085032326166c10881c4a34726c40948f3113621ad435782c91d2a16ec9d34f278f6e1ecc76c92c726793a563d78e949c6b1c0471a8ee69b5f48c4645cc8b25d526c6094921f13610e164c0897912ca24ec1c2897c849309241744b319f822cc24d8c5bb136213dc27c855b19ce170c09484c51b5e1afc793822f28c93c9e4d88daf0b76072427b86bf0b5e13147e083f928ce3564979893d128a37445f993fb23560cec68f4d599ab22a126d7c5bb136246ec67392a90b861ecc09484c51b5e4c349a74daf8b76339c2e187b3098a36bc117944b1e42511c4c04daf898a50aa651cca313912e7e2328ada93633c9c2e185bb0b5e13149c585bb1e4e2e7c9d08129098a08bc4d8928f0f5e0b246a149b193621f144c2898b17c232a49fd92311b5e2b6c8a48ac49e4f487c0944b9f8b7604a427691a302520b2427685c30b5e13149c584c5173e3c9a9ecc40b08220ab4216806e973f1edc3d7891b173e186c0aa922980de435e215918a9e0f09fc0374b9f8f6e4b9c30a85e7851610420e4c12905920c840e485e70afa17a486590151e0e250a2f3c1c90b7604a42f38b9f21ae149c1c350d7839216ec2f681290bce2e7c164838701c203a45cf832109d6435c80a806f0f7610243dc827f050619c286bc32109d64054037918b12fd2e7e19086870d2613c43dc87d522e5179e09481c9098a2e7c29385e724520b3472590d6a6db0c8421492eca1af0c8436490d71f824db40e781eb27b14db6a2686c8a1af0c84117898112ca195471081cf21ae1832914c6931ee713c44a14b9f825207242dd84c5059223348dc85ed01d203847b992290ae23f1477284eb0d922e7c214886aa4530c8480a806f081209fc141936c9ee72e7c2dd83210d0e1a4c2788f73202a102413f828323892e7e19084c5173e1b0c2759461202a462c0374b9f86421a4c27784f122e6405403783a308120a0c13f898112f6262400e897d0b361d4438090d4839304a416481c90afa335c66c90150d6a1ac4621815b173d453e1b7813706d112464bd914f0039072609482c90922392c46684c5282213e427b806b28be1aec9148429064210240de81c8a8c7189456c52299326259400e92291311517ea08812909ee0b2424894630d7e517a68fcd1f1eb9517e72584f900da01aca2f92c2a8cf0fe43408e21276e2b743128b0687f30fe457a54659302264c49d807b12ca00c4486898900fa01e432a87c50c4a4b2c4c28e210b6616d45f08c111076175c0ba87f2a8c7504427c806b0252233416484911c961314362946328c144ce10d9132a8c707ac72592c2a8c3260403d807d288f01e4a23545f864207fc0de914aa8bb02f4659541182521a4c7979410a67b4cf400954118d2604a416484911c96504435884f300d64b0e190842925854a663ad9298a82304a416484911c962e7c9edceed0d954c36117807d25031bcca25876e84bf097c5564b9f8d260c8435c84ed202a250c2048c4302aa1da488f828304fe) (ReplayFast.packedGroup 6 0x258e30f8573202a1e56621840f05be0a3a349ca7f1552084491e4643a1421ee434e85c103e6260227dc7ad0f621f0434e845303f6258a1fac9791322260449d8389875a4aaa17ac2b708190b5e334866b00790b261e989f48493170400a81590c3d07165699085160904a61c4911f02520b5c0e2857d09f20e245a88621098a092416493bb167e0ab450642c989f613e426290d7103a1afc0058692849304a416b8ce7038a15f427c85c10712187c31c8019239a1884262824902ba0204164928127750b2609482d719ce07142be84f90b820e2430f80190c7209240ae807f16a2473431082c9167e0ab4a1042c989f61afc27c801b098a3f0414993b70592002c86c8795039e1a049dc42c9a7922252124c12905ae339c0e2857d09f217041c4861f16a24aa48e69053059210dc960815907ea1b143218591002a0bd412443f582520b5c67381c50afa13e42e083890c3e05645a8843709f64aa482982c90d7e0fd440146939f824edc34993b923d24a3c340469395062bcc6e08a9887eb1e141fa8c0c871304a416b81c50afa13e42e08b3685af0e2488f82d6870b060430f42d785ae4f8c1c442d7870a0b5c00c81c5071218e425a85c10c3e057403f808116a2138c00d86930d0e15f46698bf70d964a041808c968a4b42bc0374389870a0b5c25a85c1025229540e243858d261a1c09481c50afa0b241c283890d6a42647d093a10b82206ca0a4389870a4f8c1c444b380f61db21c4c38516da04a40e2857d059213141c4864702aa06348b6895f081620643db8db4871318845e943858d261a1c09481c50afa0e1435a90992742170430f911f27bd0e165b686930d0e04a40e2857d0c420b241c48b510c72275c259851d0a4a138c1fd8643070a138c2628843205112ce9d084f30b5a4b042e084b30c86187c2c8815900290e2609481c50afa188416484c51e9601bc0aa818d22da102c3db832d065e187c9c085550aa60a2403c8388870b16443078613070940a61c48159282201e21c4d04d00260e227a5c129038a15f46604b6d8d2604a40e2857d0d624e8427985c10966187c0c0815900de2db421b90290f261e141fa87949a3f29e41088aa296db04a435893a1038a15f427985c114ab295430f4b1795f647a456c41c9a62a4b62094c2c903922db4094420183ea0db2094c1c5162e080431986350b7618842628d1f0252006425a84b90c3e057404092812839347e0e28b17040218cc31082c9098a4ec486592a705062cfa58bc1c9038a080486586350b7615f416486870d261ad427485ad02520fec1c2861302b2275c321850927dd08060e481c50afa1abc92680190d760b3486586350b760b2430f8201162e0574040807f26e61dc49e74bd592860c84155903a962f20b418291a70936125c1ef8ee48403072435786bb059a16ec30f81c50afa474c92690cb05922c5c59f944b0eba1e1c156801503221f6a0e4c1c50c6615f431082c9098a2f540e486c309c204a49e286332196468c3da866f21b6056ca3041c9840207145ea8633219617a431a85bb0c420b246a187b10392006425a84e10c3e1b247a5815d0322435c68f81f52899347e3648303098a2094a17849b0e9e104c7e08d1f0f8a26144c58c1116d21fcc6318ad0a1af1d6c58b4f4b859208040e2857d17aa414c0e484b5219613843648d430b76187c3d88f4a839308041648d430f7e1eb40e2857d17aa18cc86584c50252072427a940f07ca257c29292df02b6184c0ac92c125764f0c9b5904c97ab071431990cb0b7615f431082c9098a1a1c27784e902522f548d190d6a7170074678897ca347432c14192c10c2650aa5eac1c509d2072427782c9040204a43498687219618d42be8d430d661efc4af815b0c260564960942f07fe275c3a7876104fe41344bd897d0cba318c5ea8f868403071431986210592131410091a30d86138409492a727894b2610d93e6a54f432c1fd87b50cde4e2c86d51a38402071431990cb0b76188416484c50d0e13bc274812907f6435e8d1838502b600744be92a719e236ba1fdd2c10506184c2a9941121b60fec2064f4b82b20c0c8d392c908121e4c3c283f584f60fd21c2c61f2822436c19793808403071431990d7219616ec31082c9098a080425a84b909c2187c36493b1060a2cfc7a582ad2591080686b81c50c66432c31a857d0592131409481c9281e469c100944f081610240ad827f0709513e1f293cd065a0c9c19789d700fa4b7c03c936b130108068d3828310ce08041ff50d7838a432c2be82c90d2613a409490d707ff0c141ff50d789d21acc86585bb0afa09fc14190d712be4e2e0ad897ea1af4e2c19790d6a88f0ab437c511f905233323edc49b0fb61252616c31f223d2f4e6c48c2d17a61f144c28be1182221349fd4d1f95322c1c55f84191a3d50ae8d3840ca8433d2c4015411865a09fc208538b89de435c1968327233e25f44c0893b12f61974a2753718c0646e29b7c7bb1046126c87c8812a41f1ef4907533d83ea3642979c62515454b4e190842907a6102416a849693af469c4eb806e838b071425a936e9ae335c4a14523d959629fc91e8a66a5972a8c41b8a60a58b0bec24a825105d14a3e54781dd14f1462e07c922c981b30343ca511988260af281dd015081130369e6840897a72b6c5cf91e893af09ec81d424984f6)) (q (ReplayFast.packedGroup 6 0x2c460718370936f348c1d68a810e0229fa367c5bb1621100653a8abb26162a7a110c9b70d9e08842004f7598b2304474d91fb17410de6281837912dd05ae82990cb02d5300e54783a915452d8e5598abd22922aea0b9c1b509961ac40b986670e462c245698c030d3a07ec0f98fbb0a9a1554037923312fe325c2e1815301ba2d8c5704c0396162b0c35987230cce132c54e830f08321a745848a87153a0ecc0e78c02999348444b84b638a062d8c05d4c978b7603a49304b6381e636ea367c1c3136d0fbe20c830f07d50bce33090f284bb2d8c1a6417384ba06d435886b30ee6294c4f28a1f16122b0c5858aff150e2b4c99c9325041e1f144c2898b1306263460888db18462da46398c51191e05cc17987f30fe215b438786cf07de1a3e0b6886285e70c7c209841b083a0eec1b481cf03f6287c4f28a53163e21a45a388b90ab60bcc9088f7514dd05ce608820f040e2b0c50f89e514a6112c64b87f30fe215b4387868f01e60e5c58f83a3077e2d1c537817702e63322347c5030bfa13fc3474c9793ca294c1f389770b6e1a3e2dc868a89971a3c094425d836a1acc99341b585ea1a440da872d21ea1cbc0aa84cb04ba13de8d3924e89970554190901517fe132a12ec2f5036a43d4397872d192e097435c815509ee469c26544f7831a20bc99b844b239245b416a830884bb2c240aa86fd234e0974265d2030c361edc374840e84bb1b2c0b38621030e18d4441882f0f8a09744c2898308962f846088b3314a6279450f8b0b153a2ac49be87f9205e0c341bd841f042e132a0dac2f50d2206d427b83bb175513de0da8c9705ea1a44347868527621ae419084f70e9201ac2ba85811c964e0496144f788520c840368069055e4b7c71e911b08ae11542dd822709ee25fc5928014a76306d464b93daa70316ec95f537387420e641e28a14a5bf10ac96cc2af081106d60da8b08a557255c36b41b59616325c1f281b51539325e17a86910e461acc35887390e6e325c3a2524f864e493a64bcc9726064ce264bc15520a6325a8e4c497093606a41f15053a1963392208c41115a137d622c843896db11b4234846b00220e2221cc7ad1a8510463128ac487f70bd422c81290d3a0fec0f981fb08721ac421483210f2a10240ad8155051e2db403792f900f6152428584c287f704a434e84390d660bd41fd882503fa26a422c81bb065a10440ac8df5209b1d8c17f82e887f71acc4d482f5056e07c471e816f16da0fec1c4c44b08d611b41c44b6d96da4d821c4d189209a3f5c1c488a488730bd4412843891571d8440b443982521a7417a843903f607cc214832108b2102440b8763051d10e635982f5135210e40fe832d1156063403784590af2104495d81591beb472440b48ab865a46422d0c5a10f3d10e635989a905ea0ac415b81f1141a38f40b783fb089611ac23683f5002a1d842a7879f0b0e03da1fdc9a91156102217ac12905ea414c333869d1bea11cc95392a907f62d44832843900de1534725930c87f7199c15b8be507f64192953c6670d661e144d486f488e711cc4005053a0a64aac953866b0cd225fc0ad905305ea268c9c852a7a0a64a9c955c6b927454a9e17a81290d3a37d482989a927220c9c90f8b51056e114c204505399a60bd271ec32f1c7937d646681fb16a10bd609482f51bea199c95392a912fe170c82952a98b824a3a953c667065a08bc1458f6f0a9a154c37a81f100de1dbc0aa93350bcd414e197815b239a2d7c30f8be5266a15342a9806f20a60042947c55509861bcc2c792809edf08bc14581cd0aa61bd4172876e9beb0bd45848b0b1bea19a4335897f195a2bfc32e938d160a30444ab884d1eca188429e8e4a9beb0f9458481b5153a04a434e81f9150e1f1457f8b050ea219749c689e514a626144c58c1112ae39745b4884d1dce3d9436c90910d4e05e42b08df4858317047b741b595fe2c143a8865d271a27945298cad1822255c4268ee711ba3d9436c81790ac2217445888b9036a2d0c5b48ddf131625b43e3877b07660b041785261a19617c2248c66b0cd2124292bc5c10c32185c0aa854900dd493657e8b67160548f631091d38a7a185a8cfd19f214147360ad8b5f21b6102c30f90cb031a468e2b98646a33f19ac33487b50f5a194c16b803f12760e845869186964b2c9403e50af82521a7227dc42b1db213da17ac1290d6613ec33389b32052492c8578667136640a49258159233e179c17a519f8896119c99b42f58d3a26a417a81fca26b0f4490850af86421a740fd81f3215d414e0cd9052a1f7004482650afa15e17042e18078a15f056462092030c3e1f042a6846712bd414e0c580ba9abf16c46af503b864e467a814c75f226926ce2a9875d0de513ee35886b3025226cc5848b0b0f8a26146089339264a081c2dd84fb0bd617c4306813724ae114c1cb44fb864e16ec31090cb0fe6104c22984fb08161ee41d0815b05ad3d2e2f585f101ce18324b1c3210b76005c0ad8b5f01c2258c31881fb1285370643088b305e536d615b90ca93671ac43598c97267210a41908453077646cc593840917560dac4d9815b03f607cc076811d051e330616e8396992f2c2c5708b0926722a1c9928ad3153a3b4c31284530766081c28190fb1a0203cc9308a6e981b0c44105885e96db153c03e4a558a9e0052506c06d1981) (ReplayFast.packedGroup 6 0x341c32a8c57276e262c5b48c2313062a7450f89e514a6430c5ee8ad30d7e2a1c95b81dd099e311413c408f87ca2c2c0b98af70caa2c244f28a5306660c842148c8726da29bc04794a71ece2bfc9f786bf150e0edc3e28f1d130a366c62b8c1105464cfc68385690c56108a9f7caf70caa2c2436483cf242a0da2047c6550c4218d486587c5130a262c62b8c1116d237bc6838aff011e265c141934b081d321e214833307ca2c2c0b98af70caa2c244f28a5315c2321ca538f6715fe32b462b8c11276e19fc6838881054618bc2114c8795c210a4585817315ee19545848621141a1f144c28be11822341c57f93ef1562321c1d183ad150e1afc373cad30dce369a643c62102e62bdc58487c5130a30446838aff0caa315c9db833328721afc56982030e3a321c030543982e650e458453ef8852114c9f7924f10ce16040ad947912fd50e657b87c5130a315c543864f0c4230446838aff0caa4edc19987f3190f0f944f28a530846059c4cb94790c42059c0ba806f19fa15cca3d85af190d4d2e309815b287225fa643cc8712fd3a062dd86170a9a339485381291d021e1c3778d2127021da49a5897e9a171afc6858ad2a94f2d7c853897f05160cb4433840f033205544cb8f6aa94b32ac58454a39ece33baa50cf6b249625fc1448e3ca93f0cb420742df85be102aa4ec30f1ba1526e3c382ff060a43ec03785450b2149f613d840899c718cc671880124fa31520dac95503693f7e62b8c591fbe23c264ccc99130952661e781f504c1525e19f8cb2a0b706449e84dbd865236f2047c5bb0aaa36c40aa86350c390226047808920b5525619384532927469ca0e4b1b867e17523b5c76b1636430aa48c94b191d523e036933c936b1c1c4da4bdd89aa315c5f08bdc9ad3175c2e880cf1ad152362dd85eaa91701b40fa83211b21522603e8558a90f16eca42d0cb20a6185c2a687691a41520e8618d289ed719bc4d98f6b002509660c58bff04b20daa921c01b0cda490a8bdc32303d64af27b5c75f287536c63368555098636c47b5478599ca429c181806900da04a40ae9483286e06640c894810f0a12741ed917b1a41520e4bc807912620c3c0ae86551ba216bc30c548183d20a0415e547f9262389c4bc547d8cda15544e7542f864a50ba810c03b007e408270ccaf515a2386456f547b8a9a08ba8e6c6251325372619791cd1b920042a3cc66d0aaa26cc81482489d273a4c037529586424a54037547792ee252aa3ad0fb02b2436c8294f7f8cde0cb47bf5473845e219c2a691a6a8e30cbc8e65205a1964812a37c28126954c8686585bb192e03a4990546d992e01baa35c7270a9a169427586310b0551a618e871e8117023c04586509d03339485393811a4250dc740546780262592a32c0111fad517e2a6944f8b4a160a951d41d124a4a8aa20d0d9100d50be055836e997b18bc65e5305932e4c12a10d01506425076205840902aa4f7aa08c1d30cf6175c72a81751ad127b633689eca81f15b433e53efa40e0c7c22991b308124f7e141806ea7b700e401b86aaa79f2d4490153c98a9a160a8f9c42123e537be2628def02514f161558b2ca77318bc8a287f2a76f135c38d867ca76348343db923ca41b315c608920c981b3484300906684f30ecc3128f03201a217442c88b1107209e4606539183ba372a955ca7d1bd62a9a91ec9571822341c91e8b84a46f0ecc9d887c685eb01b491b41c599da3a6a0b9c17309960714333872b05ea1a7499b93b7264d07160b98cd3160a2c242658aff0ea2071421f92ab0d720f3c0fc8ad306d2166c3da869d0dfa353a955c173038a4aac6699390838b05cc6698b0515fe1d445848a1f14a64ee4993822b0d722b4c2cd87c5131639745b481c5027e2d0c1618ebaa7732c240b98cd3160a2bfc3a882f50dfa1cfc0aa89a327224df435c90d50b362b4a9c0c0e11a414cde99b9380a76f07b40fb8fbb16a23e029cbc43f270307ec5a89064a66f0adc395866703e643642a68fbaa5570c7c1dd843f06d21a440fd8b51100d470e29e92ab130938164c2898b12ae3974702901b95f23f2c3bc4ff187462c447bc468f887e201a0dac53d0dad05ce265817316122c2c5829337270206d40fc831f077a3ab4862841323862bfa0dad3810d724cdc58581b5158605cc5828b09143e279452984cb153a4e5c18786670f8a26144c589831822236c5b4895d1d36389c37e87170c42479c954901b1fe21d3c3aa86f504da1a3ca204ff198e62b4c7f8896f040e03cc1cb839d08961ebc80b9318a7034cdc0da817316124e0499383bb0cce0c7c265911b255245b40fd81f31f7625fc2a685c300de03740a9836b031a18629c0ca8716162b0c5828aff271a1d449c08c111dce213431093b6a7031d444a5938126294ede32e89570dae1b6429e83e90c2e16bc4bb538192d626149f982330f8d4cde0b98b0b036a2b0c58484cb266e4e0433393b703f20f3c34e90c50e5a43d43db92331ac615540c58616a76f2c2454e937d27564ec67ba8984a7031ae49a453399956256299bc1b515862ac418a817316122c2c5828a1f13ca294c54383ad0f8e2cd44c2844d264b3044985c8611b414a3e3338555251e429c930c61f030243d28fdc6010d9d43160fc8667218a1a728e4c101007945b618f869d06da1eb4334866b28ad446e348872d0311))) (q (q (ReplayFast.packedGroup 6 0x47343284f3d88b233eca1087af29513a7e6a1808e9c731d6c7fe81f5060638e437a86f3055a155450890209c730f54336927301b24082508c5c3285e18623c9c1290eb64a6403787ad0a9a4f245088793102505ce04789710eb628344128b711c7206340c38c0502e61bd440b8ea508c63daa71cca0d25321f743234b7188b2205a4b8c81d1d3d1f763d6854d1e7905ce3da866f03fe2ffa047c08f160a05cc57b8b091c721b1411586c30fba2bfc4b88ae10b7618cc8d28a9d16e2485453783b522fe131411c52158b76180474385eb098a15fc9cf93430e8e0c9c22992de96e3469454e8e3902e6023c362822b0fba25c457086330b762c243618129100e487ca4685f10826180405e8d0b16e1469671c8173011e1b1411587dd12e22b843198af7160a2bfc37f8655161210fc1e78807242a1f141b489852666255c29e8f6492e32c1457f875115ee1bfc5848a1f13ca294c3e289851316488462b8be11cba2da46ce935b0ef62d0c267829d05e206bc45988b51682226c7f1902f03c11f760b98af70caa023c5848a1f14a638e436191a5153a25c437e8b2b02ce18e43ee8ae10b7647ac5378d09130a315c6f78238a3d7039474347dd8caa1f144c28c570fb936765b48e5d0eaa00ac161877a92e338e4a5591a5153a023c0b98af7161238e43628ae10f8a26145f08c5923d629bc06683b512e2487c6ce8b709a031c4ca588d2892e32a7453783b515c203344e98a1f13ca294c310863716a234042eb8bf7052a25c47ec84d7158652be69f8d28a3d746940b98b091c72023c36186c51f5e52bc1ed804d02524c1c403806b2792123c29691eaa963274c1a68fd90cf61752a57cb0516a20a5457087c5130a2f8454e8621205e262c5b48af7143e27945298ed30ba2174c26780cf1f1a2d1c694946f16822c7c109802aa8df1d5458f5255850651bc59f897ea34b05cc57b8655161238e404786c5087e0f3c8d28d5b100e1bf492a8d9aa6731c4c6b451618a7a4ce412047dd8fba0c4c8b051a59c7205cc04786c3234a1b12a56c06711eb23d445c47dd8caa1f725a7cb2b0c722d3c40254ab8b7618cc98394a98a9a185a3eecb970fba19f2a53d0670bd925c61418b3f12e1528e5d385a90b121bca4b8c30129020a0c441946f057a25c44bc81cf076a34043d48deca90f2a2c1da8a5ca8df0a0c71e54398c6e4684401541196a21fec180849685bb0b740e18228a7df056c03e53cd8c0217aa9a5c7a90ba53a1e2dd8e86a67f0adc1598260a5d32dbc6a552e59656201a968c3cf087e18dc5a881f5060252649818369064608a417182dd092e1fec15e5255839e0da43db9254a52b13143415255887e0da41b8832324a9485637e9214a4ab10fc4038b2b01ba185c2aa80a29e27055478992949ab70f3c21f863316a218e40fa8d5aa34b0f3c21f804d234a201c92a8b2b063e038c0d4818f25223c028d2ce9f087e18dc5a887fb03ea0c04a4c91a52606520411451d3a3a6090295bc5450a92143292ac80726ee038c59551dd8b5214ca74fce9f1d3938e658487c502e6023c57b8b051616195436286c323ba2a7438889e514a6143c4c28c571c7230fc0ef893ea3f3273c902493f98221fc419d893ea3bb2c1457b8b0b0e2219544f28a531612143c1e788e50f8a4a144c281cf18ae30445d58e39158635d44ae8e690fe218a4209885906d223ec91984a109b1423e80790ca9eef21a47be908e9d03432c2f5421b843649526d8c5c10b8647e26a5c3a91a95321e33781cc8f0b060c0c2836a811f334c04743ff861a3f7a047c17315ee19545848b0b011e2b0c1ff85bb190e1f144c2898318ae30446f78db1153a3a6c71386fd1ece1884a4391dd0f0936c60b98af70caa2c2464386bf0f8a261462b8def13162da460883ff0b762c2c7a583cf0b76195431086352196341c21d933115fe36c49194c8787fe16ec2e3808f15862c2c0b98af70caa2c243648a8701fa143c6438dad14de1f141db898518ae37bc3278d2101d23ddca3592071d013dde5858c111aea255c58489e514a63d9c57f92e91e3a1fbc314885911f6074426c86dd094e0fa44784e81932e3a026d6c6012371321e0b980fd150e1b242dd8b0b15ee195458486210c6a432c182843b0f8a26144c5898318ae30445b48b331bde341c3f791fb15fe1bf45378db1076e321ca37897e990f2a1c57b89f90776282455843ff811e2b0c585817315ee19545848ae10c4a1f144c28be11822389c3f983ff15391dae13c8d288dcf2b84769939487ff104c1ff86bf079e1b9a1ffcae116121f144c28c111aea2bdc32a8c57276e2794529841b1a521fbc5f08983143e2a1ca0892e5099e09e418d85b1225d09e67ec92751681023e0b98af70caa023c54e8279190e4b441ff86bf15c216ec30b853d0ed5342e1da8a6e8ed72b4c57b8b0b15fe1dac7b383e50caa2c244f28a5325d2134c3e28d9b130a075c6088957247a3c0c36e87571b59321e5af94a7214e469c4bf8bdd8e4e51ea1ffcb0b15ee2c247b38d0b25a109e658581731612188413c8ae1219618c4a51842b0e520a0ca3c8e3d07fe4d2c4bf81e9279a103a13cc62116162c246928621011e2a741f28b0b02e62bdc32a8b090f8a26144c58c5718222da46f78d0715fe09e49be8453249e219c308818102b636c47bb427995ee2c243e289851822) (ReplayFast.packedGroup 6 0x459c55c8459234a2b2435f89c3102e1d3c95551a58f8a262c5b488252469459e3e2898b16d22614412916715921afc8d24a0593062ccc4c58b69130a0eb410883151409469653e89831666262c5b489c3154e4aac1d682110e9e3e0c2258816a2cf28fc4e88c8f0a061d3c35590e7154e12b63df84aca1cf0c544788d418b6e28ce2dc8b228e1332b4047870908b23504464882519c6024c7e08a33150a1f144c58b691f3f270c40b8aaf1a7b1d3c6f54a33811e11642dd8825141334f491e4709995a024c047882519c63504364850f1192171c7e08c571bde28cc5608a851f3e1f144c5898316d22ccc38491fb14da0edc50489b193862aba384ca85149e278462c8c5713622a6c6ac83b3071a0c3c873870911e223ec2db84d89467023c41280931f8228ca6a0c8c9011e209467185bb01263f0435f83070f8a26144c58c5718222da46f78d41234a11648b38ad1246b34f464751679a0e22043108413092e17ac1ed860c9a8316ec7a591670c42081c6838d4115a14696049808f104a338c35f87c5131632a4044898316662da44c288c91f8246945608ad11536323c281830f0e9e1aac47885b7242b27844e18817155e112c97451a5811e20940498fc10f8a2614519cc571bde23244b0cc111a0e18842dd923d0e9e28443cb48c98126023c4128ce315fa2bbc2e38fc10ee61f144c2898b1306315c5b48b331bde28cc364850f234a1164464842926da2c9c772849b0f0e205a464c7c5130a315c53f864f13162da461189d514862a5497883b303ba0e344648c450e362d1c02d896111fe136425187590d49469653f8c59104a338c57e8aef1576469454a91fb14ce0edc50489c3155146961d989fc9467023c4128ce301263f0457787c5130a315c6f7898b16d21afc56585031c921aac3a782071422459c54a8b7115fa28cc55d5167860e16ec1e78f4b219610ec0fa9499180a0dc409680509467304471386210f2d02260448a329c5b004c00a8964880711a42014437a2ce2d4439e843719d12c5e5778ad91596140c26a8e2d0c922c5a36ecd071eba22043838dcb004e15a4209817905461024694826d1216019c36e519b96461aaa0b9d04d082205cc7ae88811b964bcc6c0802709aa05e41518a3710b2140c44e8e0d0d550dde35583771ba1417ea318afca0bb1efc91a504d9a0e2b7c56884d52765410e3a787630026004400a897b1c9225926c3d3d1002a361a7afca550ab138663df8de70f7e20446a187630e4b11c4518470b968e1d5c58f417395be16c457a8d61149e286c4f08ad11c32140c63184d50e161aac168932d10c5024e047875b012605cc3c58725132e1c9c7af845919f6469c3d8941c9ebf023c37e8f5e9fd73fac5184ff187b612727f5cf9b038a22927afca110b8a204440b84610f8a26146088f3d16523e6c6ec8e9b14613cf60c0861f0aa628c4789c01325391f7631a87dc992f11ac7bf807a8fbb16ec30c814f08734acc3cb4173811e1d6c21c8825192e023c3ad882514223dac21c8c170b7604a40498173214e2ca43ee86bf1e7a3c4c5184f3da57614b42f54f1380223e6c4528fd712ca10647f547dd811e20943ad87dd0d911e5e2dd861926aa17c20b9c08f104a1e5c3ad8a111ed618d498287930d7e168c50889c3102e112c2308e1302e5325e90288110506466a21cc08f0eb610e435f88250fbb0c1c3c9879e8f2f01ac03687dc8f271d6c40888170f5a3d7c4d990428f1f1d6c4128b708873024c04786c90872334c3ad882514223dac3c792430f2612b46f38813089611840b94793904a1d6c5088f6b0f5a1bd475288168f1f1d6c4128a111ed642a42d1878f095a204c2258461002a05ca3c7c06d00d2191c3d687af0f7e185c68d91890aaa3e6c4528011281910e6047875b08b233ec21c87ad0f621bcc94c854d085a507221cc08f0eb63ff41418b3f0dea1bdc2a98439089611ac234846d02e700441fa4093811e1d6c0b985bb0f1e1e2c4cb87290e4e18d4074897126423c4c2f68093059a13d436486fb0c3a006c752817f10261e5c306478f811e05cc3ad81290f1e25c44128a11192e432c3c987dc992f0f3c4b881f5087630141b880e7035525c60348c968f1f04a40b985bb011e1d6c364946b23f6060c03488251422481c71c8305215206ac2d1852d093e126c35485ef0f8a0e8c2258461231203844c18fd720ba3e6a0c1d32100dd05ce047875b02e61bf43c5878f132e1ca439387c5130a304421e8971079e30140c18811165b1ec41b549719c721d6c50889711e7a3fc490581ff03822cb437d8553002611848264ff1887a28448d284ad1026379c7f8844b08c200447eb8f9b20be46228d2c7af0f624e640be86189e7b10f43108187093e126c35483a308961fbc9ea4e3988b250823cbc7b101c64dda0b9c08f0eb605cc4128a111ed61e5c35f83070f3e38e403585a71d3f4d7c5944e398eb620945088f3d0fba10ec71c81ab18091f7694c87dd00dd284623188168f2f023c09481730d92517c3cb8f3d00d2490c3ad81ff14221bd4752828d1d3e01ec3d8931094231eb497e4797825205cc364945f240e023c41289710eb64c1403785930f2e168c7fe87c5131a24e48d28a1125f927b62e089ec942301bc903875b0f5a1ec437a82ab142203b49cc51a587a2127c24b819f034e118451880150022)) (q (ReplayFast.packedGroup 6 0x2ab45be85031ade252c62c8b7121f6118c5088d430f061eb434e81cf135e2a641d28ba096e31d8c2308816917f1efc45f8d4308e243ea45fc7bf08de350a3eec0d5160e023c04984cb0f162bec32e85bb0d622b3c3598a8301022df46f387970f5a1efc31086350a062ab43a28d6f0d3a252c4d7945a8f1716ec35886670eb61c8c202869d102e26bc95340d58126023c06a878b08e71cd4239478b8126035404784030d621acc826878b16fa0e263ee83fb0e6e1d143c1884302aa205c408838926761ec480a88be8fbb37d4047478b811e024c35986b101aa100c826876116e2023c3c587dca09b199c3ad8723233a51e437a879305163dac00891890f8a2434018897b127623bc281901784220eb44c5898316d22ccc6b786ad0f4e19848798eff10c93dae23680791a7b170ca384473903a11ca3eecdf507f51e4e33389b28f0f199c3ad87230f261bd4a1d90a906bf4aec14640d58126023c9f180930d621acc265808f01aa350c3d687af0f7e2df440b87830ec61e1c3ad87610d3a1f7469e88170ec21d8c3df835e9c3306440bd93d086bf073c3d787c5130a304470c8ef3082610f41af87f3093a188482d86189de7126c24b83d11dca186430f8187234538663e2898518b230446ca8f8519c21fcc1a48a0899c3104c67088728fbb1f7469ec7c50d272b0457e869315091f7634e89af0f8a26146088d3d19ca34842f5935520ce06443ee4d3d8c4218d43188dc51b0e338624d9455092d26be0fd90cb1e95035604986b30996023c5be840501aa2b0457e8a850f8a3864349c65d140a2aba288c65d14090a4e4c18b33130a338469e8d1e81ab0a4c0478b7d0896024c35886b30996181c3e2898b16d21a4c20289c308c611844d787af0f623bcc30c861726aa295428881fb03e603548e681530022151403740d586661f144c28c110fe6035420983a316593bce3d887af06661f144c28c110c4228343f9841301aa0e8c7bc8b2d24224d54651c5730c3d03563e2898b1952022465187c5130a30443f787f3054e260c599898b16d22f84670870d0cba4f6c68f8bfb228a368c6cb88591a52108c18d8315063a21d406a8aa09a3f2ad468f8f83154533863848a7f15521e9c59a49af9bce20440088013002a1d3c4be8c8f12f51a4e35886b309961f144c18b33130a112c67089c31b2a3e1434992a525e626bc1bd821114e11a4e4e187c513062ccc7c28d9508c2118c20289851822014c3f787f30dfa21cc3b08de70b8a1eb430b869d0b0a073c3cf92ef090246f4349888f1a7b16c44bb4ce1880a1f144c18b33130a30440298621141a1fbc3f986fd1386118c2308d951f0a21cc3b08de70b8a1eb434e81cf03fa005c9c1861f0b0a1e7c9778481237a1a4c9c2888f9a3e4b2a439c8a508323e6a202c75b0e461b22149c08f16fa112c04986b10d66132c2e385bb12c218d486586310e8a34f41498ac115fa2a1456885030cba38645578211075a45346b74293811e024c26587451a7a188435886b30f8a26144c5898d18223164654893901121fcc209887303f61a7420287ad0cd6204414992c690e718843f984130fde1d1469e829513860c1423184611b2a3e146c3943d1bce4f0c3d685930b0a1a74328861f039e067c0b89383093e02641f1810f0346223c4398b4701a61c346708a949a7b1d6c3644b7d904a023a526d4290c3128263128a8e935f236c7ba93190f66405a4b0c9a119c9237e33582928d93199c99a84378dea024434e4093811e1b2421b80928fbb04dc24e409381262c1c3648af3011e209422c87dc8dbb315c60889570db90e162a989b1070a2ca2464c55323f11b2666986c8912b195456e85b1157e0c5447888cb1496285c4ee8a4d11291b260498af30caa023c58388250d922b742d888c90fbb350c3d787dc91932afc22f846308c22ab487d83150ec22c1c449899b15ba18947f38d4915f61bf446f46c98126023c5798b07104a16ec36487dd8caa205c464875b135e252a364ca0901262c1c579808f08c6118487d88250fba379c3d689b115f61c1c22f8aad157e19543648a8304222c5c54c8b7d09fa1474355896112952df687d86c90b46023c4128de70f5a26c43d887610b761644a4d8a550a8a1e7c3a58b7d05724bd49b1807c962f0c5420c91ca9413024c5838af3011e118c23090fb104a1f746f387ad13622bec3838abf08be2ab418a86551496277435f8acf0a0628243cb89610c42252c6a48d4118cd28269e992b29363265c4d949af94122bea4d0c1990f2d237e7b5855326be3bcc50686169193205c6a1874f0f7e318c3538aad159e084435f8a8282e7237c4d087f28127023c0498fc102e6459c577470995b21f1455d89af155105ce669808f02e6116438487c513162da44c28c1101263f0446489b1104a350c3d78a091f3e2a124d8c459104a1afc8269235082123263e2898b16d232a44128fc1162e1afc53f89c3102e34f4554417399a61c2404788250f8a26144c180931f8223240b98ac115be16c46e88315136105ce3e289851822262c5b48c57104a341c44092a5082610643128a8f02e629e450289c3154505ce41286bf060e0f3c0b9845f092d23266088be118ae290c50789d515b22bf482f93fb15764edc2d887ef099e35d4897871d06361daa384c08f01263f04464870922cf20943e2898b16d2) (q (ReplayFast.packedGroup 6 0x22fe95288bea10f0044009904d20b747343f744a9941a18843b3874f0a1e26144c58c1116d21fcc6fa841d08361fbc37e8bd9248641341fcd05b147e2bc41fc871710b223ec26d84a909461a9282dc6550e2200ac72082071b7d41360088013222a2592813c3cf03d60dc27f5c14b01aa023c7f58af50f8a266432a898310321efc2025021879e4f1a7f5c09302960354362808f0a5e1eb43d787b10f7e1f144c28c1104b2186430b854d1eee3c547c7d48f0ed13dde6088df51eee195457892f70fe6288420983cf06d53dde6fa8e411eee2a9c56b8315210d3dde60892851cd21c440e78f439d364e645044e41a6263e3c5554df5957237d455e42598c421fcc209878b0c8e09647e38a21157237d64728ab48f17153494d452f8d8a023c3c588188297024c0a58fc10b761b0c2978b0315ea2bf43a88df522c2185a6facafd15ea2c0c99785c70a1e18849c487c5130a262c4ab8e5d0dae3fb40e88b8f00cd14be049814b01aa14bc255c76d00fe12aa4bad32f1f2914be049814b0e8604a499785bb0d861b14047852f08c620643d887c5130a30449a687ef082618846728d210bd606443009067079e125442dc25706d114be049814b09574cbc7ca8438829716ec2e380d501261b0c28786c50456023c2978b0315ea2b0432a87c5130a262c62b8b691bde26640a590a719ca185c2a682530e9e1d9c404802b1462081c0a78dbf00de2abc14a80c284a716ec30b854d19ca429c40c87b1087234842f594370ed2180415c8d9120cd052e4cc8af50caa1f144c28c571bde263449c898318e62ccc4c58b6918b22b0458185bb0b8e143c11590cb0c620a5418085a904a61d3c3b38809005628c410380c3155e25d46df82bb055a2cfa061c7c513162da457a86550d4a141472e8fed0056260c5278a1b13c20c5477d821716de2c8c7bb88610b72052c44c88f710b6136406181e1095536fe1e192650731094e8658301052a18c431089991582286c4f088190f5a1ec43df89cf155e155428682531bea1bf415d82af057236746c88a9b075236fc24a819f034e19445368d3f1ef936fe52789e107b6094453693e71b7e02644c44df580fe432c4e786130aaa18c45608a4f13c216ec7fe86f51312024404c936315360ea46df8a6d01fe01da6dfc31501f20dfc16782150e3e350e2fe8b7d8b6e2c8a129d0cb060226645188d1b04fa0ba415d8253258926662308463146114be04780930d8a1b0c06a878b0a5d228618084948a5f16ec450874f0ece202447e8999214e339430b8157029e153437186ef00f201bc09481ad03d20c0415e8413091210ec6de852f040e1f146ca89851316260c6088c5916d22ccc01586a713a228fc5058af115722a9c54993592886197c6d08f51245914be99f852f0bd52666450876711fa18843e2898518223174310898518221fcc2098c5721960c042dd8129290226642aa86ef0dd601e415e8f19039e3f1c61f8a21157126664c28c110fe6104c4c58b690e9e187c0c88157092a01e41e7866d1f8e130c51084fd18d62ae24bac3c3092a064c0c8839b0c3e155493248fd802a00440098965003a39a43108438914320643d687b1114223f48538ce525c606440ab814f0a9a01e4037943705024f9c18082bb04a2125247ec621219618c44e7855519da31743f98413060201fca4086f500f202449b18fc7144222fe64087ee914320643d887ad0872188486589cf0aaa14344508ced18ba04a2450cced0c6216a486583010c421fcc20988a10dfa0abc15c8d911fd64b1417482539e22094c81348a1939e1554a1d86f51a360244008902110e51e2e2308463090611fc00a801100e6004c4b2803b003a19549ab928488e722844894389809a36fa06ac389012603549978fc10d8a023c7a187c5004e26144c5898318222da4239878b0e1210143f787f1173e4a9497b92f30ad2106c0bc841924422d0c3128e0d146e49123c5c0810f7e0f0c40c8dbd0b1a4d7c30f936103023a0ca1144738f8a260c4c28c111f824cbc22f847f0e1210143f787f1173e4a9497b84190c4a1d449d88a8e880b2b0456f8aaf0b6225d21fdcb0315ea488457e4389812603543a181290d861b140408fc10f2e171c997850f045618848659389052a32ac4ac896d13361fbc5818af515822bf43a886d90ef6090413882f111fa074206ac0810126023c3b2855301aa0fec2018a010e9a1ecc1c4440380d61604a1943fb812603542a9808f0eca020c37986f70f6619bc1468389941a2ca206ac553011e1d9404180810d861b142dd8b290c3e18d48658e8326aa05744e7801706021eb440c845f08fe11ec114836b01aa0ae4130852f0a5617ba06ac5bb02521bdc2f789990a5e0982049c08f0126101423980d50d66100c5be83fb071211cc333875b0e461e2a1fdc0930d620354567808f080a2df4281847308062ab458386b315061d846f385c50f5a0e1457d83fb0cba1bf43a28d6f02aa252c30c8c1122d11e2e8ce94790dea43ec1458f6a880b03543c58add157e024c3588acf0d662a0c265808f16fa140c2d88405117e2ab418a821116e243ec508874f0eb60724a3b8afa880b2afc3b08de7102e1efc2028aad15f60c54108865d12ee39023c5c08f0f161f7640e8ce28f170354047809309961e2c57d865d0b762afc3588acf0d662a0c58387dd117e) (ReplayFast.packedGroup 6 0x14f4702417b8fde1bf434e81f9271d031606184cb011e024c255850b13da09643e2898518221b2c2d687b10e4a03142318461121d031604780c30996024c36584ab0a1627b412c85ad0f5e1f144c28c1102f601fc21b86fd22d2031487a44378cce10da0bdc4cb01261b2c04784ab0a1627b42d687b10e4a1ebc333890f17b2185c30c854d1b7243d4374817b02fe4b126dcd43b052201ea5ecc6cb05f6199c265878b0c8e061c0c0818d258a125430f86e923cd243e0098011239a51fa392c3cf218916b6408881908c61184241847f0d9201d400980110d22505a255c6670106154c37786fb0de60a34396801b090f16b42848f2084b30964061808f012611cc26584ab090e20643d687c5130a3044392879711be23f2392c98d18a2261460886b90b76132c29688fd2072339430b8d210c02053c0ab853d1ef2419c010872500de15d42a4869d03e601e2392c3331ef2261460882950e4a07ec314862b0d3a1bf43f8890f13062ccc4c58e5d130a255c5e18bd9062a31dc5218a0f14fe21641798a0498ef19747b14bd994e627dc515909f15512f0e57c8aab0a222a02487ca2f084523f63108725219514b62dd88df2072339429685211065237e31a90cb21ea3fcc15586f4890f16ec4b0846308c218d431884871b0d12ae04782590186024c23984cb0d9616ac28587c5130a304425588190f5a237c31090cb03ee23d662e869c91bf1f144c58ca90112260c6398b69130a16ec7a58ce50f2e36540a4883304be4c7498f83a91eea27ec55e8ab310b73bdc1bc4833829e43d44f793c9286d0fe6265809307f112ae06184cb0126023c4b0846107f318841fc90ca84b3030c047809308e6132c04080830f2e188431a90cb04b2205c408844b090e1eb41fc86b919da1fbc37e89b71a4612ac34e4259811e030c26580810f2e432c31a86210106024c23983f90d7233b4041825910321eb437787258fde1bf434e81fb271d1bbe2a989ce84b3112c241847b090e1fbc37e89b71a460964255c1fb27fa36549eb4487a1ea1b22239c7bf08be20621fcc6cb03ee0c043e2898518221fcc3f784130dfa09667f9869d11be0af2128c40513050866173846301ab3e6c00a8013002246244c98965062a3ea2061c0d501261b14115808f04a22c0c4f08a1b149e2bd4560865501862b7c3e289851316260c4c78c5712ae39745b482590e9e3fb401586a50432121c63b421995ea19545b4874f00562c0c3b2932f15fa4c242028d9d244a1b5c1b9821908e6019a12cc7c51306195440b845f0809030e1288af50caa2b040498b0301aa1b1411586c3011e09643a783f9090e2abc3e285c715ea195428789851316315c72e8b691fda00ac3528505042e2bd45278a1b0186218438a88f709b2457a243c7bf102a0b9c39243f98e9e16ec5608af51436278458180810eca16349978afd0c3e185c0c0815d0c421f1404c9389130a262c4ab8e5d0dae1b647f68067094a243a12cc25115ea195406a8093011e205c40887ad0f8a26144c58c5712ae39745b48def12c218c44cc8af50caa2c0c5e1932f15fa1d4436b8b670ef214f427e85930b21094606a80930d861b1404783f90f5a1ebc3d887bf04a21f147f589851316315c5f08c1116d209643a7880f0eca1d9c6fa8db9090e18845cf92f7214e186430b8c3f0056055c37781cf040e073403c44878fe61fbc7138413083610745ec883315ae2a4c6d18ef3017a095c24342598126094404780d50f8a261460883f90f5e3fac3df87b10f5a1b1440b82590c32185c0cc93550a9a3dda128c08f07f21eb4049908711ea12ac3e2808f01260fe43d6908711ea1d9c47e880f0e9e1ec43d780d50d8a26144c58c571822216c31090a719ca185c0ab814f03221534377807900de0c049f382510939216e11587f30826216c7e38a212151216e1e7885b092d20ce3a7865500561c4438d93db148e2aac4198d28a153397455c89fb157a28bc6408d9d187e1dec1518eba91eb023c04983f90f5a421c06a881708c223d2843c081087218843188fef0eca2f0a7f7d32f19dd2f0e2a98a0087f30354049808f102a20443a782e707f21f144c28c1117861d942318db9802a421a5e1cc11265e1fbc4e190a9254a417c97985af1b710fe6047809301aa205440882e707f223d623188fc87f316ec3b2858d0c3e185c05c938282973fbc081831f1cd503560a580930d8a08ac1fc8fc1265e03545818af515822bf456f87c50ea226144c58c5712ae39746ce93091ac21b5c36c877b00ce09bc297c8f505e1035604983f91f82052c06a86c5011e3fac2978a350eda01fc3a790a90f6616bc2e085c305424be45e187090f8a07ac4c28d9512ed42a69978cab12b2266c3f78621173e4bdc8e9905e9fd74cbc7e087af0f7e1f14384898518221fbc5cf92f70ea248f21fcc09302960354362808f1fd61d3c3b3880d10121f144c2898b131e315c72e8b6907f22c0c4f08a1b149e2bd45608adf146219540158fed0d4a37bc10384fd13da36fc63bcaaf062a3bec10b85b10a0a2c7c5b780a70e2a366c45fc29d0ef512a632a840487f3024c36180d50296023c7f5876710121f144c58b691cba26146088c57101a1d3c36284a9214e421c45f83f9173e4bdc4ae865518ee1c449ed87f11b3a1de40bc8f7c87f3304428787f30fde106c20e8bd907f1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1c257946911e106964ab8c110b1a020c040874f099606940df85af26be0a1c5cf92a520be3b9c32e89770e02473a143c7ef0dfa1a740f9938e837f187c30b81810c4228340378e8302ba1fcc18485810f72005c209869d1012203c77981fc834b1ecc3da86890c3e185c9aa86210fe6104c1b7938e82f7132c2dd87970c3e18d40ae80990f8a26144c58c1116d205ec58189e1149e2a1457e8b670cba4a1c257871e82f718c431088fd0d124d8c9c741218166031406184cb0126023c35c81210eda0b940d287c5130a262c6088b6925d638143f9817b0fde104c32987ad0f6a488c6fa8709079e1c047e341a5818a024c05981210eda0b6c17282e100fe030c35c84cb0f2e188486581f7034a2c0c56892eb0b36140c4a88b691772262c28c87cd0086448a0d2c1f70f8a2614608817b0fe61a1488c412181861ae405980c50996024c2c681210f8a26144c58c1116d24bac702817b0f661ed434484910c3e02aca26938e8243020c04080c30d7202cc26580930f2e1f144c58b6907f24baa084c60b238d02ce06182870d720314047874f0212278450d8a4f15821f14542898b13062da459984af01661efc404880f155e3e7c18a83ad166a43cc2268864816703143a7810901860a1c35c8a8501661f144c58b69095e260c599808f0eca1d9c5188ac1149e27842658093181a2abc18a83ad04222cd41bf86ad089a3d6a084c0b301860a1c35c80c5011e1d9c3b286670e9e132c04981090f5e1ec43df8809101e1f144c2898b1306304472e8b69166623d47a1869d012248ec59f86f90a9a04840f981fb00f201bc0ab80dd0c3202ec0c68cc6824330447c2812119c1042605980c3050e1ae4062808f0ece1d94333874f0996024c3e289851316260c6088e5d16d22ccc47a8c0d1e861a74048923b167e1be42a681bf0b86183c30a807903e207cc0378f85021204869528f75141104263f98463034a104c0ce8495031e048408441bf8f72501c0df807903fa055c5068618981b199c2388c0d0f6e17042e18ea70a1a01e4305804f0a662e9c2d4872d0af21a740dd9372981b199c3dc9265121f429c5068b2091eb3e6c63080150026004448788ef239a3f5c4868031003a35d463887ef212212bc8c48717062a0eb46d98b0c8167030c14386b9018a023c3b387650cce1d3c26585bb1ec602cc4f08a1b149e2b045188a8511ea1efc557831504220eb43e6898b13062da45998deb06fe3e0c07d844d07cd23d65428ac1149e27843dc9407061649947c28f87155e4f544c5898304222c342268b6916661ab41bf86611eb502ce04780c30996199c06287650ece0a1c35c809311ea02cc3df8809101e1f144c28c111e861a7404886f90a9a48ec60681fb030530362dd8ce10c4240e46068ce499c333843f940b38eca1d9c47a8f630b76199c3a787b9280e0c2c93287c51f0a26144c5898d1822316472e8c2312723d0ca1e869d08c6073c0df81fd00f20a540ab80b319ca0674310819f1f8e1fbc3288c1d0eee30447bb8f75233229c454489f310c2085c11e4f7794ea43fc54f4f638b762c843978ff31e7b0aac59f48f58cce1e5c7cd801121963f5c7f9923703f62292143c08f0186132c04986cb0a5a1f144c18c7313162da411580c50ece1d943a7850b13da23d41438a3115a22abc4b7847124ca1efc0798e6a91eb132c04787650ece024c365852d0a1627b43e289851822199c47a8f430d3a07b403c85c302ae18643108f3c9e871bf487a86e30fde053c310861a9e7b023c23184cb01261b2c12c86670fe61fbc20986fd23ce1a740f682571f7612542a681a500dd23d60098011121e47340fc88f4964315548539261248514b62dd948504b307dc7f940c58186024c0478473018a096429686b9261d14b604980c516062b4412c92b0898f14f463b42598186132c04982590d960a4c062808f08e62abc12c8a85075a08445608315149e286c4f08adf0f8a2cd44c1844d166616c41bf80fb1ba20f9e32f866116410a4e33388df0a5a1e5a12cc0c5011e024c2398aaf0186132c11586b9095616ac2858259050f2b442818b030b36293c50d89e115be1f146dd898b01f203ec6548b692462146426380471646213c7cc86aa84b3199c46f8ce510661e5a062c08f012611cc0618259018a1ae414384010f8a26144c5898318222da45998f21275235d45e987ef0526106c013856b136e348c1f38bc3109a290c5078a7f0e120bcc42c4f21973e417c31292b8852710043f789b71a460c54149440188022af43a88aba87e71ed43448368850f023c061847304b2031435c87c5130a0fcc608866709963c8440c87af0f620a1c31092a50c2e1864853854d1e7a01fc9aa8db90dfa1a447a14f3d886e1bf434890f51d36053c0be939911490a1e33387ef0fe61bf420986f30dea10dc34e854d0aaa09f4143807f135236e4037807b01ba0dac05d83d102153c8623184610d92005400980110dfa416a1f9c6670102020c2a986fb0de609b437e90f507e6112c40c87af1e7a2ca21f9c8db18221fbc31092a525e6186c18a814907e50316062825901261b2c047847301861f144c28c1113162da470287f30826132c0bd87ad1bea204423f88189c0b2e7c2088f3320bd37d63e289851822194c3d987b50d121c246fa8369109a3f1a6fac621173e417c30b87010ea2) (ReplayFast.packedGroup 6 0x237c1a286cb0722225487d8c3b08c62f3c323890f031a061c0c0850d092a06740848127025614ca44ac4730cce237c56e878b0c420afc23088190f622f3c323890f031a062c28681090d860f441b546c3957e2ab418a85b115062c1c5258a1713ba2a6494f8419074a266c80e8893018e0f9a1c8c55328290d1605980090cce132c46f8add0f1618845838093011e1ae456785b10a0612ac1a290fb08c620643d886470e4a061c0c0929f033a266c079908a868b199c26588df011e11845ec414b930201bc0f88ff2801302cc55f8093011e1b14115814b00122c1c67085bb15ba18945838afb160221347628390801302cc57980931602052c57d86ff157e00243a786550d8a08ac047881f169a3ad45568add062a16c46e8889310de431c49e896912b2367426b8b970ef631dc14e8cc6829700240598af30caa024c3628abf1602023c3b2876721f6118c2638b07068a1c442dd8add116e0c541878aad02962a621a2c08f016600243b2876721f6118c3a78af30caa024c3628abf1602292c4ee8b070e22225485386190c2e055c0a781970a9a1b8c4c0834500de06b45568301062a520420987f1133626746ef86c3112522560598af301262c045838711157e00243a786550d8a292c4ee86210fde266c4ce8ddf16722a6444a8add1ff63674352831b28d122560498b010e2218843f7899b128230fc0e78ddf0c624c0c6c88aad06163bec44a4b3981262c0438887ef1336250461f830f03ae225638887ef1336377c4ce8655149627746a486c39b3a1a942dc871e868b1efc9328e6a801302cc579865501261b1455f8b01011e002457d86ff0d86207c5a68eb50b8a205c5568add08960c542d8839f167237443108a99112a24f448c8345172d1b0e5798b0115f61bfc55f8655160e1b0c670cb0715e62c0457d86ff0ea22afc115923d12d61dec17583910c42186430b853d170a25644ad8941133a30fc92f8ee7039e0f3c209837126aa118c0c8849487232c0457d875115e61bfc3bd8779160e0e444268563133626744a0895b187e31dc5c3829d19c1002604784c700113596a1b8db921f500260598af30caa024c55f8b01011e2c1c38880090d871ebc2dd881915ba117c129caad062a22da0c1c46108c643ea004c0b315e6024c5808b070e222afc32a86c30d8a023c00486190c2e05242a68473155a0c541298a99030622dc56e4183a40e0f3c21c818308c6064445048b78c4a3592129c0b315e6024c5808b070e222afc32a86c30d8a023c74d90691336112c4a08ffb1bde094c56e400981662bcc0498b01160e1c4455f86c5011e18843f793e91336250461f81cf00120f3c45b878b1402481c2aa903706d122de3d687b51022399440c4009960e2bcc0498b010e2218843f7899b128230fc54c81d703be0c3c4ce8e5d0caa1b0c28786c50456285c4ee8d9d1126129c2d885b91072002445b88ff05e213642cc87808c1f1d040f8869c816702cc04793e30c1d34569898af90e422a5a676c58d0ab130ce6198806988f2d645334b3583f23eda47ac6330f2d183e04986c30d8a183c059808f166a1ebc40f90011022205493c88f5146a1634a1944b38b8617049af84b2978736544784b3581261b0c362860f0166023c59a881f073e23d640f8eb5045618845a893bb088223d46ad804d25a123d614a87c5130a2f843a788f51bfe1f144c58e5d130a255c5f08c5713063f045e18c4715292f0e5e186d70db21dec2af8ce184e2331ea5682f0988f009c5778a43141e345456c43f9888a0fe25e1d313293a2a5a59ac0930d8a183c059808f166a2ce640f83cf23ca204259ac0b3011e2cd440f839e966b183c7e080930d861b14059808f0c4218cc5a8863916721bf43ff87fb05720ad440b88110f8a4eec22587bf130a260c6ca8c5717c2255c47a8a1108c22cd41d193591806127c33f8f11009a0984114801702ba187c29e8345152a31dc54b4b359666009c7e08b35293a129c6cb8a03146e38fc5514b398166023c40f8ccc966b365c5474a098e3e2d9a47ec7bf08de206247ac027157227ec55e8a2f156a2aec54591112441203e04080190a9e057430f4709a7c6023a30ad0650c320adc0bf806e8c1f02cc263808e82971ebc1de814b1b61131e40f8fae892315a4a0744018caa2a4a1fcc1f51d590b861df8106850f0c3c60888db271e48fc64641bf988e266a0bdc58f0b1a130c03e41218e2e2ce2062c7651e49030e9758e05271d02ce05980c50e9e030c2658093011e0484365850f037e28d43b682e502f61f144c1828715822b7c57e930f0b6219743df949d1ba22a6c18583bb07310a1e3e2898b16d22614608807f07f20b842e085c325f20a1c1508f2085c31f144c58e5d130a255c608867305c22f4c3f987ef271e009c2b582a7280a10045e1841d183a213442c88fb1fba1c221fcc7c513162da44c28c110ca61eb43d987b5233e02c41d084010e123c844268bc285c318845cf905f0c2e1c0426340b181623a2c30f85730c3105ee0628093016606fc3b6807f02421d3c06184cb011e16ec3cb863102f6156433482e116062b045428afd0cba2c343e28aaf1316260ca028b6915362d9c2fa949c85c333b447e41bf8126048405980c50e9e030c04780810b1a05ec3e2898513162da40d28b0313c2293c5608adf150a2bf45b3865d0b62)) (q (ReplayFast.packedGroup 6 0xf45d249b3815227d2488c4d515a5242623889ab18c22e9241ed0330fdd1b9e11980090dce2b045818af515be16c444a86c1150a20f45858afd134e4ed455748958b6219545818a4f1436278456884d50a06166c9188b1d1206240462b8b9d173219f472482a5122120f6373800916161e363dd88231f4220443b289988dcf08cc373878d145e2af455d8ab513f62ae43a888f28f1b1b9c1198009107a1b043c68ac915e22b5c70e8aee8f1b002441e86c107ae08cc28486e7265e3f043dd8823134e20443a7889504061e3445b489595b21b0c562483d801208cc28486e7265e3f0441e8ad7116e0c544d38aa6907b08cc00485090dce1eec9978fc110460f4c4d388110e9e20f2437ca811556390486f483d907a16c443788b7062a2aa451589f711e521be5cf8d99155520f656c8a7915464ec486f46e78466002437386c110de2ad45598ab909aa20f2437c5090f0620263dd88231f42204423084630eca1eae0088e2c8f1b0c5455047838f76208c7d0881108c2118c3b280110026005482691cd12f60d844c945098a122bda373c0090dce2b0c384c7bb10463e84408846108c61d947cd46e784661b1c00486e715ee1eec41183d3170239f47d088110a4e1184231876513da0044a3346e784661b1c00486550a121b9c3dd882307a62e0473e8fa11022149c23084630e9e1d944f680112312004c7eb83151bd64c6c4c946e7801208cc4d385098caa2c145708ed30e22189445b87ef062a266c5588941123a0f0461f85d3039e02f49bf42338466002464a86bb0d7a014c3578ad3158614242dd8503264e2a1c2968ab10dca383c18a821114de254c1d580f900c9142600486af0466325457b86bb15a62b8426a865516161af454386250a122a740ee8c908a1300241198c9515c22c2c31286bb15a61abc57b84d50caa2b0c416850915620c5437346e581ce0f643018bca8d9337dc4a5452d8f7a14b22d6c4d506d60da405e81cf18f116460dd803e8a130f4c35e86af0d761ef45df831f0a5a18243d985c30b823a9c28485ad0aa61d744d9878d0b2116b618f9247284d14b61e08f4f063e329c3dc82350cda02a2119c009105a08cc58585ad046600243578fc10d7a1aec57b8aff1ece2b0c56993270a5a0f044fc86c88a5b140c5298a1f13ca2a1c5588e0f0a5a0c544a58b6909a613244378c57182216e46ba89a48d930f4c3de8fb9063e48344a59323040e2e9448490be8d87318c9d8894a8c873ee45c986310c3628540ae8199184916b61198b0b00121abc11986bb15c22b4c57b84d5259e2fac7b0452d9eba24f45ce8e0e89572a9c18a8ab88467002441087bb1f42379c40887630f0604a411985bb12c218c431a84631b0d08ce00488210f7620443b1874f1bce3e8435786bb08c626640098011002a25ec4b2897d136a264a0a5c3150caa16c443787ab218e2da426b84cf0d4e3bec10b8b6f014e2c7a095c74f0ec2318c518899916d2262c3e583a3075e12740d38a6c824f49e450840b3a05a35ba004c093016600240938b0115f604ac0a586b9159e309c583414b812602cc093812b0012132c04786cb029649e411943918c2e3f3c30f423395062c0457d8abf07221e5c31890cb046647ec0fd8b9314d62ab407c83ab04224da418a8cf484672c0457d8b070e021d4455f865d24be2a644cd830f083223046ef8ec90d4e08b4119834887232a0c57d8b070e021d4432e8add157e189445b87ef07220c2c18a899b155a377c3df845f077638ca0a5c0b31506024c365812702560024265808f15f62afc580814b08e62ab41089369062a252c4a98c1111a6497c8fd834594d60a4e07c825387560dfa0a5cb01160e1c0432e8add160e11cc129412b8e120022093c009011e4f8c00486670996024c0598b01011e2c1c09387af0f6e17042dd85c315ba260409586cb1506052c3a787650ece43ec60686250722089c32181f30dca07320a5c0b302562a0c09385bb15ba1edc3d78b070012132c0498b01011e171440c847f08be1b2488d862507221d54361412b8166049c2e085c313021edc58380090cce132c04786b903da2b3c34e850302561d3c3b287670dca43ec0e68f43040e266c6ef86ac8257002426581270b821ae43d78093011e12ac2d6412781660024265808f024e429c59486190c2e1534095876721f6055c0a7814a8257024c09586cb011e049c30b854d0c322ca485380b3160e002433384cb08e6359434890f50526053c0a98add21f60afc23088190f6235c431286c28257023c09386170a9a186459490a701660024265812b0ece43ec0a7825900dd04ae2a686671aca43d4374814f02a643ec4c084612265049e05980090996024c047812702561b2c55f8b070eca1d9c87d846315060d1456e874f0c42199c5808bcf141a243c87c850d0212069c1c883d1280e202424e4391957e292c50b89dd15324a7c187899b133a24746ef8ffb1cba367c8178da3095e197c848907316750d1631090cb1fe6073c15b82b103f62a6400f83a3076212540d38a6a8257023c05981270eca1d9c87d874f0c422c1c00484cb01262c0435c852d159e2b7428589ed068a166c09543458cce1c943d89406825716c455f8a4b142e277454c929f061e266c4ce891d112639746d191f1205e198432f813f1675049e0048667099602cc049808f0f16) (ReplayFast.packedGroup 6 0x3e4344c3a7208d1a1632a84e58f76208c11883dd1f42204402884630e9e10e4788862121962884180899b093e377c697933e882300244d381888477030c0c480dd04662bc45668a2b152e2aac00487bb104608c47d0881114d2112c3a78f1f16d639220c4c189161508867248ad2831303740c4823315862bdc6ca8655160a1c444f28a53153a2ac474d899b1bbe224c6a0932283132bdc00480c304661b1c1e5822b01ba195456181890c42432c14a8b050e2233cc51089e5143e2a7456984c9133626741878d850b36224c72e8d9d03ae1e042dc8835217906263de85bb19ca10e430b845d029e055c0cb82cd073617ac3ec916a818703742088d95031208cc00480c30d8208845818af515be2a1454d85b10f1a40f457e422180121b046ca823b15e22b5c53e8aa70b623794110423b80121b046ca823b0e22362c55a8a8f14f22c5c551423b8caa1eec55e911d10dd030e119823b0466104406e8d95031200240618af115ae2b2428185b1149208864048aee818708cc06e8189001210446ca87bb104620443a782210caa1e0c56285b1112623c44cd894b01851046515818887e700444b242218caa2af49898acd152e3924187902c831308cc00481890d82088411d8411173e4bdc6958ae086b70b8c1144221844208ee57a889515bd08865828ae115ee2f1c56942018e222c5a0c4d32701bb002411085bb0312132c06e87bb0d1200241e982212196062400481fb0c62139406ec00907a6062426582210b76002406e87ad0f621f4c17a8e8081bb062411084cb001216ec23880dd270217ac690861912c21e5c3ec86031dca01e433487b906b6126206ec009044216ec0c484710466132c4b886b501ba08ec35b8b05161618c486581fb04020384903864307e6203c34e850b0dfa03dc29e8aff18ee25644ab8ddf12d64abc7578a7688e319ac7a6420183f649cc807869c81bb132c87a80dd1369062611085bb001208cc0c486c107ae08043dd84710d0a1a262f589610fb22052342c2210312080400483d70c62432c0fa84e48c8701e403e807b1b0d139673e92070bca0dc2238c5bb08e10806004818907ae1b04110823304023f0457b8aff16162c1456982ad0d85080600483d70d8216ec119820108e30b341c381290c2e13943a685e9201d080600486c107ae16ec4b88471040225fc1918f4f25c21f4c259c5eb0c62481a100d381064a038410090ca88e327b4407850a8313088400482330d8e17fc62d818886af010403e91dc8313088400482330d8e17fc2dd81890e8604a44b891fb0bd618c486583d3240e0d5c3d887cf06d20ac424b849f032a06aa1abc221001216ec11986c70bfe06243a181290bde03842f5863123f6013c4b8932f1f82481c7a3897f101e16a429984fd0976187c77293830fb60bac58282ad21761a92156c75115fd062611986c70b760024156812909d613843a682bb057237e44bf83231e9e1f540c442ad8466002436385ff0b7647ec2f585ef009e18c486580e106ae1eb43d887d508e20da40c482ad29464aa437c85330aa61432238c2b903de4aa44bf43578b7617bc07085eb21963d3c4bf866d1e92384c2aa92a906ae0d6c30f82b5086f3b9424a423b844216ec00483c1063e08ec26586b7086e0bd486585eb0fb216ec18f83c105ea432c2f58603270225c4037847103e61a742ba864288e30c7c1e087bd096510de344868522d908ee18f800907821ef411085bb046608ec3dc84370e86373c09489710dce19c40e381c1174a42fc9bf847101ce041a373c31f0f7a1ee440784c124b60e446124437863e1ef42dd8f4f0a5a3d243608387086e1f642f780e1015200fc5d244378f7a3e844088a450eca242211dc31f07821ef42dd823b0e8604a421b85ff240247ec2f585ef13f218c496a84b3846a041c18f87bd00fe117411190be886f08ec5858fc107822bdc57f8b0515a61d44361423b863e0f043de85bb1e9e14b47a486c1070e25fc9c080e1219607d49bf4221801208cc37384cb0d6a1adc11087bb086e2b045818ad1150a1e3457e92eb0cba1d4428189531bbe234c4b689a7155e0c54108882307a6049c7d08811089626642c6837b0b3627dc11d877d0dfa12cc3d986890c3e4d5493944b38b1a1a740f984b326c2187c3dc81811d0510de11086e716722f2c0d2c0091046002435a82330d6e1eec408874f086e3e8451a81a5129625ac0e492af042229dc7998a7e958b2b646138ac49797088411986e71672002426586b716761ad45c9c7bb10461c245c08fa1102227b423184610e9e1d94009801123123f5c48691cd132625ec47780310a060c5410885b10b361ab441e894b12a21c645f08c1111e2225c8cc8da30cbe19847a885fc96771eec4118b811f4220444f6846308c21d94009937496730884515c9a7001127de87586a48443088400486e70d6a08cc9d34437957a2be432e886e84431b9c1198009099603744da869121ea1cb411086b70d6a2c147698ad3150e2ac42cd83d3240e42241b880e314dd037600482210cce1adc35a805309961ebc3d887d50fa64a3c17a911b0d3a07cc7dd85530a9a10dc037807f00f61e1406e8153237a27d608580ba936b199c34e92a903f607cc7dd8553086e4be4729807a886f1dbc21b42218cce1adc26587bd07820c7c6db911b0b86170434e822103e6))) (q (q (ReplayFast.packedGroup 6 0x377c4498da30bfa197c330809b16de20d4a3786ac93f31d541b149f783f2415c8698b8b0f6e26d63978b20935b4e84484d44b01221be2437c3d913c520261f089e28d0b199c48794068a131ef41e087e2843319ec1a740c38012030c3dd82191046269c7d0881108961d3c4048ac115be2bd455786550fc61f84284831507460f4c1ee8a6d080a1a146ac88bd1bd9202606188231f42112c4d3821910120e8c1e983dd07be351c48486251a8e36544378a21133623046f08d171f0608445388a57083233da484cad7151e2b6c50e8a789013030c3dd882300121f8a284c6051129086606187bb001220845bf8fa11bce1d8c3f183a3134e0f4c1ee899908c6376410c8011002a3e6c00988bd1fae27f44b240c39616030c284880890df365454b8aab14d23f1c20c83a7019a4252404cac315c22c1457b8a9d0e22195418788b68fef013478487af166e2f3c29d45099616030c2848ac28fab0adc0374233863e170c2e089ad0b223aa2061c0c305b608cc1d183dd078e0f7c5708b0b0c4a1f523c1c6fd0f3108ce00480c305b620243d787bd0c32185c11984498fee2c2a119c82d0fd21e0c1198605060e3b94662849f093a05fc0cc844900ea0adc13147839b2a1e0c570480980122eba3fbc62515c10b6e416800917620f4c3d787e90c32185c3fb87e5240e15342ba856f05b51fde30480ed165a481c2a685750b4a0b6e2a287990f460b6c3b840ed815605f407647e5965a04c49aa81990931030e41680c28fbf0f843f347d986161ea45b2836a8f072bdc7698ad30caa1e0a061c62100122f2406183a307a60f743ec40c38012030c18387db85921f9432342c98b021f6a061c00901862f2431082c904664bea164c0090fc61ec43d780c30442191c2c085730af2187c3cc87a305b61dc4040935502ba005c16440c38012030c18383dd0fbe1f960c68187093d1f7e4cb86470fb715e43d147d987be1f566ca8ae101fa4bfc5458d2717d22972119cbc90fd218146ca8ae101fa4bfc53a8a8b1a4e297421c8be881874c9c0048a0d17620f4c3d687af0fd22cdc0618605009e08844cb86471362490c2d2802e844310f40c58b2c818700245d887b10f5e1eb41e98a0d0c42014c304921100d61c9c2b9878b1362512c30f83910e9e386409e80bd15c2368c48c8b9d04422bda004c009018604d42dd8eb50c661f642f68ce50bd605f40948b2b273d04d609a823327c6030a368ca7515662974281859b008a27da0d2c5b10273140c2cd8b1c826b002436886bd04661b0409a80c310363e84589874f0f762d3488f83dd1f5e118c6ca87e51f8228d4304858d034a100c5a887ff01720c0415c9383093e187c09c85af04c2081c6f1478389aa4e523bec3a517d102e605c86c28da31b4436382330186002440d8fa116261eec88f8b8120023ebc2318a350b1a16240d28b510ffe0ad438487df07be013c2998cd70b82203a384c7e5093e18140d546d199a6030a361c0190b8633b430f41a590363e844008eb70349104631b8b5121b20ae4401423381860024a018232850f127c9e0819500e908ce57b800904661b0414381350012030c32a88291f5e2a741568ac315a63b4c6044287801208cc35e8b04846704d49934189953a2b4c5438ed31cf504d6061800903123a1406ec3d701ba447c41488a91ab64b448f28b51193a04d480741a5a65650ca0c4c00901860624056c0dd223e20a41e99001087e22a48f28b5119360ae480780ad06d106260048e85018503764138f8916a24762056c0ad01d9030e119800901861ad435b8189034a03745688a850a0608c43c68c8b1ea9037606e84111b2a002406184cb034a08cc35a81890da21b9c14380090b761eec41181271f4220443cb844b146a18842c6861f029205cc54f86c3156505ce20c817319190a1e37385bb00122af45668af910460a1a373ca97151a4c747058a948da3002406181890822037426581a50b761eec33387b90b761eec4118fa11022258423084630eca18d40099408850f1eec7d0881108961d3c143949088730e941d88a5a834b0374119800901861ad40c484111b2a06945818adf15a216c4281878d08710696119800901861ad40c484110d6e132c0d28b3b1726002221cca4915f9104600489a7031108ee9d38667121e1b420c4c0dd00124ca4061c009018616ec06e8233031217fc360932704762b045818af5150a2a6c6ac8655061e269c55783a50f1a37dc57e894b26d108ee11980dd0012062436080c3264e1eec2ff823b104620245c082311f4220443a18a35009e04a4924423b8466037400481890d82030c99385ff04761c442088d471b2a195400487bb104608c473e8fa110220e8c22584390e9e188434284191c8a1fdc5398a571336378478f46859b2a29c454493f709cb2dac5ab4411801203740c486c1134e4c9a11dc6550b762af45408a9703ba0c3c41189a7046239f47d08aab14d20e8c22594588313030c06e82330012062411d8ac115360c3c2088aaf15a22bd45278a1b13c2208c3c682311f424cbc9758a6d08960e9c373423b8186062411986c701ba08ec3428ab9001220247e084e48d0b08ec00480c3031208cc36380dd082236543428a9f15662a2c361c5030d8510e69a284388dcf19544a5895318ae234c33e84c91c7d1b0e41182310e123e8452e8abb0896) (ReplayFast.packedGroup 6 0x18943f980a11336267c87a891d1272059c898902f10f32d0444688f71676158c2cd84da908b334c32a8af30cba2bec3918a171496277458380a18c4a1064330865f0caa0c3c2d887f3108a266c4ca899f123a24a446c89392262370481784c5168220e441a869f111a23dc44481cf1676158c49184db0bfa21e4050905526312d5e02e8add16ae2afa6e0c0cf0c4e174a5abc5b1149627745ab8b07293a24f448c8dc11f4a252c58493e315e6370c6eccf8d1b922d1c7f180cf0ba5370e50b8a4b1b862c7a6e4c71503be2e5a6e1c75516121a9c5a68217155937062d88b57160e334c5804dbf960e100c579493f804a24fa6dbc32d1de935f64ae91989ab701346be429182ae0a420b1c01702c51ffe3ff8f3097d710f46ad410586560412219c43317d5336e93f8cda9b670df407d92a09a031c5468040a79996029a4d2d185134936c660e8ffe9b331edca044933802a24ca3c3c76b0f0d26be2dd89ae9b17056c6e44d7d8c0246fa491c039124535968c28eb885830eec16047e587a21f921abc03b06ad0a46062829082c746340b1408d811a37023cac3210f2913ee19684fa8fff1ffc90e4d5b80d23fda3c9c6610f2534be00a904c91bf199c46f4d2b88ba36fa687c45525a52c969af8b2497ab01b45ea4cf78bd24e7a670c65d250d334692881409993336c7e44cc78c6a47aa64bc767192d329e1809498993b0c3ca1f4c8d9c26429a645c32325c104163df810498f316fc8bc4c6d8f7e488a61dc58120c130363358e6e80ef16fc03b4c098b763f125f5c31f23652f662429030979719bc7b64b71904a2dc2307c66b0c1d2ebe319948c973f0eec9b24b93864648e22afc7bd2401019e2af8066971706447a94b818642399a5bfc191231d2dae25a8f34805b0aec0164b65968e34a458f879316812d5e18786252206389a4f3c3db13cd2cee2d88d0f21392c4e83984da935b1cac81147938eaa084c353478d8eae085c98a476b8e461e4a143c09d04ed017602e8e85050d100e333872b0d2e26b434c42db8cce1cac99b8698850f0174414828682732b8409c8b04850f00245e4805d050e500c02e8009073e1ebc3f087e31002201415d85c105b63adc3a38b7b0afe15eca1980810a1a0f7c1ee916e850f0174a01828682732bdc769813915a50a1e02e863700120a1c20890d9015a0f5c96e87b10fc50a1e20182db00ba00249a88b51223e0ad415c863717ee0f74a08828704c5129637f8de888eb1e8c79185a688070174742805d00121eec40d87e105b61f8c7d08b13146a49e4668911f07ba0f7c5c084750b121634201804f0c12201429a80b927064eb47f042db99a60172160c1f91d5a1234135425385ea07e411dc26b04ce0bec114405d80121e341e9836700ba2c2a061cdc50fb1017600480c30f1a0b6c59d83d306ce0bd456182530f7a129402e82c1047512963128b0514a6287c4f285b1046629bc5228a7515fe4e3415687a706362134636899b133a265448e895b1b461b5c36c80cb0abe1294137876a96770f4c1b38ae0967316e46be4a458cce36da17ac1f32279094e00480c30f1a0f4c1b382db15863b4c5708b051562189418a8a750cce094c5378a4513c61ebc3d8890f1672266c48e9131098a0bd434b872d24212ce63d887f30fde104c37e8b2d06d21a5c06c81fb03e613b46644a45862a2b843128a53143e2794569859b0a062912129c31514a6287c4f280f914ee232c49385fd0a062b4c5248a870422094a53bc62517c230444788da31b42197c33080c1168129260fc90570d36138c91942db8012030c3c683d306ce2ec416d87ad04421d14323857d0d2d0d9e3dd83668f1b00243c68bc910462c2c004878d1792208c54e80090f1a2f244118ac30012030c3c68bc9104641141878a4915c121164228e2694932ce453a488f9ade295a3c6cd950186223c56f8aaf0b6229245818b0b0f76208c3c68c1b15fa37945424a49911e2c2c41687bb1f42379c4cc488f911e2b0c0618a49111e29dc6ca8009167303f411586671da6279450f8ae1153a2c143128e27133624747478893259e34446d1902f0cbe19842628a6f017a2d0434b884f21ea011c0d48b1d21022b4a58ec6051b8529de6ca8ae114eb4e3457f865d116d223e5248d95018600243dd88231f4220443f087e318362e04230846307460f7c304888f0eca29d2447c3df009e36543b693530b1214d4262888f08324e92447c3df0746223c2d890e5200e295c5338de514d1223e447909b275129266ca80c3001229dc58e8d950cce1c8c34b8699039e292459b852301fa297455a92a525fe2a2c54f83a717d1148e4168063060e148c3d14b378c0a252258ec0091b2a29dc56180090186365453b882d163a0f7c4a486050fc61eb43d78b21060e03f2590c7db0c2e18649d08cc50d2e3f443a287a11e1e0b9c3b84b1d958a03f258bc8cb1e3d2b164168c1b060e0f743d687af0fb6185c30c8cc51dca390c24f869702fe1d1253bc82d0f763e845b887e31bce118c1d183df14eb21cc00a8dd9002600448be91cd1242264a524ca4914e3199c39186970d324e8483b4a5b839e0dc24fbc66713ed292633387230d2e1a649d081f703da3eea43cc5030b6223044948893069e17f432f8661018e21e2522ca2b126e266c32887ef1aea25740d187171f2128ae2d8891d1252)) (q (ReplayFast.packedGroup 6 0xd4e61a84531b7a0d4c0808e7114de104c6c18d1082431f0c02e940302423cbc21483d303e607ec29186af110a20b41b387ad1a1e0fdc3ca8e3302b61cdc66f86970f32139c03e877087ef07ec0f9876b14ee1c8c735897f07ee5282291c12107a61f0c02e832108520dac79781fb1dda148c3dd882318b611649b781311c25148e57094030f8601740908f2f03e607ec1e9832108520dac2918b0b017a1df63128da3123a266c9f8452388520c84705941d00de1da422b84550316492c2a9935f0c3904863e1805d024220b46a8812128061f0c02e852313262b84585877d105a1abc5388de3153a18942d8830d158a194c6e889191b852b1618689f711962a1c53783a51c3d29c653887ad0fc61f8453ac3df0c1129c64fb894b15fe2a1c569865d10f5264e41686af28060c1c1ee8c1b0f5a1ebc5628b3716411df68228ab08a47411435794030cce1dac53b872320521a642918a711352378c72284e3234e38f45c8877d167629d44c9477d8b62199c3918699039e2ac43128a9d150e29bc186877c972328c44c48a7588ae51ca291c82d0d5e0c1c2918fd10f4504863e1805d1c522b84a018121153a2c1457f8b0b271a387453a8625061a1fbc5c8899b14de247468841218f8601740908e299046354622c8fa082432b843e1805d1c16469c090941d10ce1edc74541219c523a042d887c300ba39ec2258a9d13ca287c5298b0515622a1c312830d074a08441bd8d511196266c5f088f10fde47cc46e902f0cbe19840904e0b9d26382a714c7c300ba38a43db832d1d170cbc4bf8555080e506487a4e298f860174a018e291c16469ca0e845708aa3a2c9254e298cce0a2c0f68e931c523dba745c55326be3a2a705c6670e5a1534705935f2501278e1ef89e29d271cb4a3d4e29a1ea469c7144e8ba836185a740d403161539ee33387bd08a60c9c1e3814b20e230d41cc803d1db251cc21690f49cdf247444985d106320c5c89c4e6b89ce45dca104e678f7620847504e6596be495c4be4e4ba6d22a1a5eec3210cde0a2c72592970eba004c0ac840f17ba40521fbc0811cca0d941fb8e3c9ccb170c6c54e5381b203fc05d4e4b8ebe0a2494b4831868a004c99d883087ef056c2e18321240634f430f83f70a9a3a4a722c7371d8538fe03481fb171938ce80a806f02aa1e52716ce4b12fd384e81587e29c17199c396854d2502159430f815b2619381635b83d720ad37ae190901522e60dac0fd80e300dd374e34e81290d31373e309840c929b01cc00a8c61231240ec4a64c978f7a0c9c1cc4b9195a6017c5584a778d5e0372515cc5717c237624d8cdcf20e1249ea1c8800921f11b441843f387e620c43d58345868a0cbc0ad9146906305642f387de87e711ac99d846d002a0fca3efc07f0d0a3daa3c3c6050d821f7a342c55504910d163b38289192e19b42aa86fa8583195463186a51fda45d2150cb9118ed052e33691e0826b0cfc33f40a18aa650644d8405d80ba2c2402e80a115320b04329865d15f604d455687bf08be0c7c1dd940520e235142e082a11d4e08ca09acabf02964f8c160865d15f60d1458086610cbe1e9c3298b0715ba16c450b8a4b13ba04d43c38a83042220c4535883713ee232c49383830bfa1a141e882f48d0b27745258abf089a1c7c04c86850f5e243c4c049f78c4a2f84608910b22611a1655f8a4b13ba112c2268d4510321c7c3b3809921f626042e08684906f18942fd80fb14562d044cd8da0906308442d883ab01f229dc465837e8f0f0f3c4fb81f90d721a6c17a905709c6374a1a2c8250eb61dac508878721f50b0656e8abf02964f8c58386250b620d1455687bf08be0c7c63883bb073203cc06189270bfa140c09a89c308e62b3c17a82e5044607e4160804d10610d1656e8abf02964f8c58386250b62285c52589dd062a23c46e89395129624644ca84c50ba602f41a28b01116e1fcc4ae8d750e2e104c5a39289150651bc6f54345957e2b742d8831511e2232c0c187ad0f6204d434d869703f207ec39b8a83240e44d4108836b14d60e8c41b414b95ba16c4579865502962ab43df845f063e31c41dd8183073203cc1038e6d068a207c6b6d22f087e10441b443459602195452589dd160e18943888d6d0fde0c7418d899d1b3a1c7a0a5caf315ba285c52589dd068a207c669922f1f5e33345808b5115f61bf414a875102950d1618a8af30caa2b742d88b070c4a23c46e893951196252c49e891909aa174c56780bd1ada20940c187af0f62381454182110d4e1d3c1a287b10f5a2bcc1e88beb06da2cb40e793c51b962d2c57d4e0595ba2c1c31285b1062a374448c85d3017a0f3c35f830720421f6c2d28ec69adb2c1c6b68b008307209440a8de703050376333907a815b500c74280dd015937fe191807a9bef0f5c75e40c397c2304406188f08f0f1d9c41282ff0e4640943c34df58fc204543f44de98f423a8c3cd4a3988c228e26f1c3df0c0a44aa6e1cd1114dd36fe3dd84611b7d2cee0088015167536fe410876310252d5e0088015002625ea59dc013132524a62bd85a8924750dc0a790f4911b0c040fb89e6908b13b403740a180ba2b7455f813506662d5c32986550cba2bcc57d884501421fac9f1872b135a36fc07e869709da07dc5a8930681432c0432e8afb0caa2bcc330865f142e292c4ee8b070832) (ReplayFast.packedGroup 6 0x39fa370c0db0bdd1b4630185bb2372039c1ec908f0c060f6436781290fcd1b0e2ff8bde8663195469941858c0644120b9c5ff030902de3708bb10462208c3dd85bb016e194c19880170d86445c4e18fa110220024225874f0eca163460783670fc24d8430f8d9507ba17fc310814902e62a145688aaf19ea29b20b9cd950dce05cc5408a69159a33d4555417382e61b42361c3312252208c3dd8e930021153e35a8bb4866344a441187bb0b76153c88b83308a9f153c05b8bb1225208c441187bb134e3a4c00986c28dc3208c75a46c390461eec00a876d231219c44098c1b08b2254c18a89308a9f02dc41187bb10222ec479c866d0cde199c4b288231f622624388807d0ca61d3c370804100762ec42dd8d3312f617fc3be8129046234da05bd12910461eec2dd87b9016e005c1968ea300260cc6408858d19f102de3dd85bb0f7244a44118331016e153c67288110c621b0a2a7ca39277d0cc689487bb0b760cc403e854f222e33e2198c7bb0b761ee45d891291046269c67f8fb114720054518801d112e01cc01d893b07ba306c73e87ab1a5e17fc32a8b570b3623443a7881308b20cc47b48ca70a9a0b34a3648d19daa318a44bd189046245f407c830b075608441bf88cb119e234462b8b69112e25bc7548b571d7333d428187a511f13aa635a85ff0f5634bc62d8df3114925be8c4823122fa03e441187bb181e1f8419885ff08b2204c5ab874f12dd33fe5d888230f7633fc751c8230f763a4e23088149d17166c72390d10ef134de62d925892a7519400a917d0eda462400e897d26d2204c10883ab12a6112c7d34bb1a25208c441187bb0b76379c8fb8dbf13d2004ca328c61002a00445ab917d1a6e1ee41858bb10d5e2594745865519ea2642745c7bb08be0f1c7cb4cf58a0608441d580f919ea35ba5d8c8230f762f245d89117066134de6df87bb192a194c0088015002619c42818885208a461c6b7897904220eac69b4e858b82155467c4e818c3e185c0c0880e894b195c2524e7b8af216a2735c82d1791399e54e8ab11e3e29ba6e1cdc315c1210e0ad884316bd328e13f840e9087328c4214e3385be362a70fca93061a2a9a709cb5f0c2e4714020803b174e14d209ac63723422d4431c8b2b050604d2705ce0b0f6e4a8c398854d100e3c9c30d4e0b8f724f3c5bc8733100d05ee2c687f70c3e056c6c1817a9b9f162c2984dbd8642405496c87489b6f15242c145ad8b5a266a6c9c6690cd601ea6c1c6690cd601f26a8cb2509c601f2394c7bd0e5131f61978c7c94fb2b24553887b14f9343e0408b4f0ee1257e3d7895f0c31045608a8a9c99d71c8c333902899bf2d7c142827b24ae01ea5f9c667240e10ec2a6872d1f752fb6333828321ea1be25f4c05104d52f765c886970aea01ba268c30d09a12e4634d82b90d2d2d3e34281591a7a179c03c468580fe02043424b3783f60dba590c3e11e592b164f38a6e82430bfc22d812094ef27545078a4310c529c61d38dec93d30f744168ede932708a413447ff90521ffc727492785fa21f610f82688fef19ac43e42df85be103a3f1c63918a91f6e02d88ff09b51df629c85370aee16a2394c3cb1da11c2630f8d930c3116b66ef8c6a897314dc25c8a268a572a9c55486ff1555148e31c8b510e7e07dc34c4205856e08120c2c6c10fc1052e5a78926826b373c9604121893a125c0c281aa815b42543f940a18f86017409080ad026a0c8479784290142116473393c50811028657085b1026a0f4c3e1805d064210a41b580ad105a343c79781210142062420780ed1bc62bdc0a58ad283133cac9e240a188523cbc5ee80a103fe1ca492a414b8caa16b209ac0ad105a1f0c02e8d51026a02b4669812102962b842d88fc11616189457b8a9d15623d9c1868ceb1ba22b4c48c8de31b85052e57087c300ba0c9c3de8453078e0e6c0798c97040e02b409a81211f8220b45e485b10d7639b42818ad2826b2b842d880ad026a048466987c300ba2c2c31280a115ee195454e8a87156207741d2830d03122fa46f18a6e8143334c41683070d7a0f743f187db214e1eb43d780a124061864394842b02b2528209ac7c300ba0c9c22994930e4e51ec3de83c70736325c41691ad17922efc0a582230d7601ec0808608815b1f0c02e81351e5e10a41e980ad104611641b38d0f092e095c91d40ad824204d457083d30f860174190842906d602f479781cf015a18946d1891f16b60fde57b8c3f160902b609a80ad161504d63e1805d1c5204d21a9c30d116d04e690d87fe826b04841a98fc102724cbc5708b0b116e1df431287ef1336250454e813515ed04e657087c300ba20a4727911f16a20ad49418621024216c454e8af7156204e418683f707460f741ef8a8713d229ba1fbc8291c9e447c5a882b5250610bc1578e3d0572400424b849f08ae11540868f110e12492c3028eeb0f5a1ebc3f493171b6e14ac59243538f86017471481211d0a2b8458586250b621f0c02e83e506a62a7457b890513ca287c5298b0502722ac418686550e220f741fb8a6f019a0e9c6888bed203a247c26b8421083e367443143f78d8218143fb43538c4a16c43de8453064e0f1c61a8c970296524c07982070ab62a7457b89e5143e294c58286550e2239b42828353150e37cc49e894516b62e745f9899d1b8240bc3fc841f16c9)))) (q (q (q (ReplayFast.packedGroup 6 0x32a45b4870b0fde2b42385c07f001218543f7870a8fcb03dc3b3846110321eb41a2807f010616ec85386170c321e5c2a687e51b710bde07b8345057e1f144c2898b182232a40448c2105ee27145668ad113fe4c2c55942f781ee1d9c2308c2108e61f144c58ca901122da44c28c11068a0afc38582f71426276455e8a971f8e2aac6ba84191d3618a458f8c7b1dc10bde07b876708c220643d6834510f6188486582f71a3609f439782e91442081c6348ab890f703dc1a2807f0f2e131472c470b80fe48c428184c50f2e432c46f82f704fa2bd438582e88c2b16ec31988f5214e0e1c2788615135913764ae8e9b10b21c4447d84dc90b7207c7d847e58afe459487a869501d24d8c6ff93988f4318842628f4a8f0709b45f1470b840e319a373c94d0f7e462236ec2a90f3913ee2dd8d371a4104ae1df839a81ef308405b80f715f619745678edf0126060c41287b10f7e2ab40df8abf02560c5427d90cb0c620c1421d847525da0ae45358d9119ea2a0a27dc5bb0c2e18647a58cf70ae217b43f2860c825703dc05b8c211dbe06fc0c187bf155a20940498acf15f62c1c32e8a4b13ba2a6418684fb0c4218d48658631253e0c144cd84751bbe224c3a285b70b7204ac57944fb816e03dc6108edf037e2afc4128b7101262c1c2dd86170c322e2c0a48d3925ce390c22585850f064e6a0dfc0b703061ec44128b7108b2205c3b094748257140c5918c6681ef04ac0df8631240e18cc07b8009219618d431085bb09f62dc4412830508ea1bf415c93630dba1d3c3b08d8708c6125c1d187c9130a262c6088b690fde514a36ec8250f4237a4508858519f113ee9a38cef0dfa4cbc0fd93630e161a62137c30303ea09aa12fcdf90c8504ae0df863301ee002431890cb0c42097c4128305138636540958e2508e904ae41289c316e2293c5688afd155e2a6c281865d07521f3409589851316260c4788b69166616dc90a86aa84bf06fc31980f70c42500207bc0b7037e18cc31890cb08b210ac23e80f71b7a0c849b68b2717aa102400785e9055631c46c886cb0f8a1a7c4c2898b1f8232a45b48a7d268e097c04486dd10f503de05b81bf219618c423e863308b234f42158621268e09bc3df8473064e05bc27b8fcd0eda09fc309858f00fa03dc7f7447d88b2024c4128305102e20543b087b10b4e4b7c3d1426f88560f9412f826f268e1b9c23e870b172213a44bd81f109f51c2e335866912f511f61d487c9131a24e44c18b33130a0c3414a86cb060211f46a5870b1f96311c32883db1e2d1c2e2fb897688fb0ea43e4898b195202244c18c7316d226146088c3908fa283c565885b15f111f63f9884d0fde10845098acd0e1a1c2c647426fa65e1f144c2898b18222da43f792ea837f02dc0df809316f216ec30c861704de20944e19291171633dc7218d39198a17b423e830709021834029813c971716ec30c80b71e9626864d088250fba16ec30c88170ec238643cb8d210bd6053c833813718fd09be05b81bf01261f745bc85bb0c32185c5af815502b229545c5882508b2205c40a826f0f5a2f725c5c5bb059a47148d5874516c719ac0f8869884df1d3c3b0904300261eac518894b247a25f20dfcb790b7618640a48617016e30846068be7098a33dc16692e70ae211cc2f692910c1a06fc9038d6325da0f440298b8b027906fe5b1825f1af2291c50989d915f22c0c77a81bf0c5209bc138862b10c52f9e2dd86170c322de46108c0d001214f405b8f4b17ce1e5c93c814f17ba1eb44b0881897cf2d8c99787c51d4626144c58be718222da474d92ea981b11645af815502b229544bd832d002615149144b798b76185c0418e4300fe1e5c2dd86170106390c05b8f4b184211845b886191086055466f8f211b2634842f58bdd20ce1b2c09b813105f636a424a925716f225ec60691ba9e432dc42dd86170106390c05b8f4b18421f144c58b6925d6261460886191086118403f8d210bd6419c09b81311b52495c4bd828508264d32610c81f1d690be617c8c209de7039c1b84b778f7e2dda6d7c7bf074121ee565887b14fd0a161968013050a4cec20441bf8dce06fc9c747e5a40e1f926bcc3151de636bc3e2875113162b2c7e58d789e130f5482b4daf8f8a36bc4c2898b1306304446d8b6918e63b9c1f6837915953bd65818a970f8a402c64e4ef39b5e10643734c7f893231fc24e497b92fa00744bd8c2713113b7e57d8b01160e1c045678afb07162c0276acfc10f8a26144c58c5716d219f45788b4315dd3b4657a8a9b071a2a12763c1570e113b16609938e9d7b2c045798d85160d3aa65818afd04822bd2751d32f1d461f145678b01160e2afc54c859b083238aa751c9851316255c72e901b0dae195c8048af084032bcc5838a83157e2ab41008a989d2715d44034d4f8dfe353a739c0e1176936a621582f7092934de6d485ea99ff069c7394c218b4e1e72607cafb15e61c1c5834bb58642250c21882ab081d2ec62dd8019065e056c7b5810b16be2c862f280ba94d3438c3be4979801e0e820b5c5bb02d525be3018b20926303e4591922c919316ec3b285531192187c33693ee8fbf1f7c1a285bb1262229433687651191254e0088015007524ee0c385ec8fbf02043ef46c98caa0c346b781dd0d9124c61a28f6b12f222940ad8c20912f48344a547e18cce) (ReplayFast.packedGroup 6 0x41605b803305ee2afc00480f70b760acc03f81690cce053c3108635219618cc87a8b6317222c1c34c84e9039e07ec0fb898115322a0c1118105003e0e94556414fa14e185c30c854d029e055c03790f516c626020b4c0b700662b3c580859b05ee2afc5258a1713ba03dc3668af30caa086431090cb0c660a54583871119e63af43f7883d09a626544cf874f0eaa236449c8473163e2ab44568b470ca20c54852841d02d20fc210cc0b700662bcc32a82b3159e2c042cd82f7157e03dc2dd90a70c2e0e1c7a5850315320c3c17e874f0dc634cc7248711129625445838c5917723a344038513017a104c10c42fd81ee00cc85380b70b7618640ab89810cde185c2a6814f00de0a040408f4b00fe0bdc70c8199286e20645a582b505721ec424a823907b64bd2159c0f70b760bf433382b316521d9437790ca856703dc17e8667016e00cc5678b010b3643ec285850313de0acc31a90cb21ea346a159c2f7001203dc05b803321f61d9c59e8615160e199c55f8acf0b7618643cb8db9098a0acc37e851315323a4474d42fd85ee121c17e46dd8e224e6a17ec0b700662bcc32a8acf16020bdc55f80091496277407b90fb0ece140c30a8451160e11cc3108711155a33cc3f783150992266c6a48ddf0b72466a17bc03301ee02dc902834509ba1c2c16dc90f21f50ace3338db921ea1a540a98dff1ae100ce07b80b700661d6c04982db05fa0acc17b86670e461dac06e8e3f167a1a6437a90d720a636e404842b38b7602042ca8635219618c44cb8ffd0b4e1e7415482b305622cfc6fc807889f73ff42dd80830aa63a0403e86f71ed2038404892cc85fb03dc019875b016e024c16d82fd0b760bdc04084fb10321eb42ca8635219618c44cb85a70dba1bd22cad0a70c2e18642a6814f132e50da27dc0f700661d6c05b809305b60bf423182f685fb199c391876b1fa21a6437a879d01220bf44d442f781ee00cc2dd82f700660b6c05b809301ee1d6c228847d8c6a18c44cb85a7104a1e62228c5bb214e0e1c3cb42f7870a1eb44128de685b702dc07b920500da11f2044c1fb1fe500ce22880b701ee13ec00482f7090e0b6c3f288530a1616ec3e289851316260c62b8c1119522ccc0448033138a2b344ff8ab31542368418a85951592199c4f794070f621e8452f83d125da0bd45f947a181f20ebc16788608b2b1c448af87a11cd100ce36685bb0066199c2ca84c5135e1a6a2cac6730f8a262c6548089130a30446c689d9157a4b5c6ba85130c9216543f987ef08364602429c0f70b761efc239831f20da3d24a0380790dd620ce0ab861e80671f144c58ca901122da44c2803313b22af496b8af1129a2aaa019c7c513162da46548985182220cc5f88da10b3600cc2818513098a3d2c3108e69154e21843aa82170d5920ce3e2898b16d239744c28c57066627ec6408ab9153e140c4248d9d172e319c432829d113a38323f2c00916ae004400980150a0600742cd87c5130a262c6088ca90a2613143cb862121961fbc69785978cce2e4216dc0b701ee114427d800905b616ec4f08a4f14362b44581859b0a061f144c5898d19522da44398939246214643a78755098a11cc43288611e962abc42986212196237c328829515ea19542cb8d6f1a52068402342db8b7618cc16d90a7070e3d2a27dc45101ee4814218806d06421164a0e44dd8eca154c5c488c8847316ec11c44518fca308400482f701ee16ec24384fb0e9e20cc3e289851316304446d8ca9011221cc26e89c5159a2a345598da108323a6c71388e90dfa1c443108ac90c32199c34c8149039e4c6464e8ee10596114226ec7c5131632a45b4898518221d3c00485c710f61f144c58ca901122da44c28c1109ba2a5c7e392d718c6392474d865315e2192465244dd8f8a26146088d7513162da46548e5d0b362fc43bc87110e2e137433388f58b36140c93844dd9526140c16984dd0a2521ee3a78abd0a06318c724859b0a26194c55c84c51e861a5a439cb6915a22c0c2818c631c92166c329927115e920ce3a780090b762d5c0088013002a28c467c801d10e6140c3e286eb0b3638ac4c592711a5d13ee3f28487016e308400482f701ee16ec23987c5130a304443d846310321eb44bd84fb151a283c55944fb8f8a262c6548089130a30446ca850b0b5616ec47a8a0f152e26e42cd8da10a06144c26284fb0c42237c51044fb93da26e44f985bb0c3213ec4198079080206b459c88f0941f3a6c71386fd0c421bcc85386190a9a50da47ac7c5131632a40448e5d130a30446ca850b13822af45458a9f0a06166c1d48513098a27b447a86212196237c14a87f31a8e320455c8421045621246ce84d3191125ee00487c5130a304443d898b195202245b48d950a162a6c4f08ad1158248c45578503098a0ea44f688f511be2bd44a6c65521ce319a47ac5bb0c2e18648558d210bd613ec2a68e19029e104c3b480eb026e50dc15a849490f73e6c51888a5231221cc74d8ee10dfa34bc0e79022890f03dc2dd8b290aa63a0431884868fcb0bdc07b920500da1c2c22c842b169e34f4433941d11921f7c3d880150dce2d5c1d4891b121a23bc3e4874f0a06262c4c18b6918e60b4c3568b6f1d951c2e31987331d290bde07b807f068a1d9c00482f70c2a118440c87ad0fca18848658d1b0dfa1f144c2898b1822)) (q (ReplayFast.packedGroup 6 0x187c2ac8709174e14c404086010bca27d2288c099172219ac3d686530c4202ac2f786011dca14440fb869f005a0ad42c4874f0b160e8c24f880d0929162e6ca87c9130a262c6088c5911e22da49c7943d149e2abc5be86a68b13204440c847f08c208a413145119f0a1f244c28c11271e1a4a1c2c1f704c50bde019850f016e171c23e86210c660bdc57d8b0115e62c1c3a8838885ef11f43198621020a00cc28785bb0b8e002417b8ba70c2615642988511070a1d3c23945598b1612ec38442f788fa18cc3108105006616ec30f82f7015615643df89b0870b3f043e29341130a07441c245598a2217ba17bc5bb020a0e4430f847d0c6618840198cf924f2064423982f70a220be492c45118a1e171c30087c51d8a1852243d32f1822255c3f78ea885ef4cbc17b447d82de00ca218d2790332206217cc3db1e5105ee035854900f205720b7c5bb279a08e2082c033016e16ec082816f09de258c4b882f902f60d5c30b847d0a7a2bec58090a1090e2c1a1abc03309de0c84865863103f610c4102824b0e16250c14280150bca0d5a23ec16f020a00cc277897105f205ec4b183210b76185c30c8d2102b211f4036843104961c2c7af447d82b21da42a2857508fa12fe0f9919488fb495c732899100f60074709865d0ea21ae4586946485f318cc39f88cc82df02dc0b78afb15e62c0437f8a4b13ba16ec0828fc106660f94019850f0b8e30845838751247a25ac3bd8fed0712188431586170a7a144414f842282df04147e0803302de13842758c21265e0be486585e9176a250c0ad81cf03de366c4b242f9806613ac80a83210b76471423e91aa82df04140b790cb0c6212fc17c815b1ce512fe190843108fb09fc8c842f9820a0c840b790cb0862092c10286310c4202dc610803323f60af4592807d0f5a12fc48d8589267a05a215ec01505f1092e235927c82df30843a180b7020a00cc8fd83210b76185c30c9381174e05643e2898512ae05bc036843105fa2954a448ced0ab209fc0f7891b0b1645cc15e87ad02d2092c9f342fd99be45620b7c5bb0c32056430b853d1a424e0499787690a8a05bc214828482df495c7328c770039041601980b70b76041427782fd0c42432c319817b02de2bec5808b07155a1c04426865d0ea2266c4ce8ddf12b64da436b8a830a7a1ae430f8b9102b642820bdc03309de16ec3df8473064e11a43dc817b0eda34f46c9416f820a00cc27782fd219616ec23e85ef02de1c2c0ad80db0c3e2e9c2c585310a661ae4027416f8066041427785bb08fa17bc05e82fd02de18c442186c50dfa348c71883a9061a1fdc335866906ad1fde34e81cf17e91b162dd884308fa041401984ef05fa02dc0b786312196188436287b1209e081435c8f8716da261460887f908261024142827b0fcb00541ab46c58b76210c23e8105006613bc17e816f0c62432c31087f706ae19a45c886b91a323e1a23ec105006613bc17e8633219618d431080b70c021d1c38586c508fa1bf43d687b118ea1a7435c89a9056e2db420447478066180400b8bb08e17020c01984ef0b76360c5928b9103e209fc19686b925e91b16019810509de0bf47ca816e88fb246c93c876d146a11f40d58b910d720f8c6d4416f8c66432c01984ef0b762bf4581865d0ea205bc5428b0d155e1efc193846916ee1ee469e8669131105be0fb86b917221a7c3358669005a0abc71e8988820b00cc28780b70b76171c0b78afb16022bcc32b86ff18422c1c3a883890c42185c30c8b5f0a7a05545c289591282486408243898cae2134679899d12b607445c242fd8b7618645af815502090816236815921b505be10286330c4205bc26282fc82df081431890cb0b760e2436287bf08e60c9c23489b124f21ee48d381071f9a05bc1d091d504fe088a362c389040a18cc99786210066143c2e38cef0c2b4cbc57e8b03149e286c57a8a9b14da2abc3a894491a124a2c86a917f1316085c2cc8b69249a128c26c886111ed0e2601985bb0c0217bc30a8033040a18cc30086c507111b8e48d87b123251b16102863312e90e267e0932f1da201341c484730eda163c924438996062bf43a88a9b265e0e2455785930752435230ac46b0c2a1efc239832705ca50d230ac033040a188431a86310c66180404185a91f824cbc3a183891926250462587c726b2185433f438995362abc1c483a9178918560e789d687133f049978ed107124932288c6d717064d32102c5bb0c32055430b8b5f0066041426291c52356390c973827f065a020c610891b265e1eb410293e7040e3b52102c32d25ea08148c8448797ba1c0455686b918ee2a0c4ac8ddf26d111f6334866b27162622228caaf150a144456042d5a8823adc3a38e8305a907460e88b8f00cd0e1e31082fd85fa32b21c2c95718224cbc36b93eb1d510bf69978c5718221fbc98442f98f564f9451842f79f0a1f244c28c110fde0acc76842d5a882436484b42b395fa195c57a42199f824d020b4c6c5009e14d20a7c489091e46f2082c5bb0bd6449469040f78ea22d0c3bd829d1c1900ce07b81050eb60bdc00480330cce1c8c3b58fd10dea1a643ce82d5012100ce07b81050eb60bdc00485bb0066020423e8594806702dc01980f7020a1d6c17b80090b76053c31a90cb0c62265c0b483850f5a060a0b4c2f921f5053e07b82f708a1) (ReplayFast.packedGroup 6 0x30445b48b33070d093e2cb89ed0a6a05a403c81f50cde0c8c140836d049e07321c3c3570d5a1a9401b87ef0f4e19546408af113a228fc1c3435798d62bd20f7d0cb0c6a51f403c850d0cde0c8c0f782810a622d2c69d421980fe3a14286821902d1097e3198631017202dc1a284dd1062243c23e8357002a1eac87d8a310bca195400e9285039e250a08fc15d086e02e431990cb023e190c0048597006602e40ae811f003216ec2008633086e190c004825f0b5a1f8212fc5bb0bca419c30f8553174e097a2d6c0b7017205742dd8033023e100431984370c86026486582950c421d3c3b285ad002200e40ab861f0dd61f943ef89dd14962a645838a6b253e2ab4282899b074e03e459186928fcb1efc83847e1816e02e40ae85bb0066047c2008633086e190c04c90cb052a18d431084731b2a042c0ab86dd13ba292c54c8af3160e29ac94f8aad0caa266c4ca83a71ba237842db89308dbb11cc04c87c50b161f844c28983006e112c6088c730fbe20643d880bb01e61b747e38a21145e3bda36ec6a313c2293c6a18aae821702e43218017016e16ec008810b1b321bbc05d87ad0292206422587e116022a6455f8af30dba2c1a3f0cd950f8a26144c18c1116661f847e38a211516297478f8a9e8fc329b454d8aaf076a2d62321c4dd121e0042200c6010dc1047e05c815d2196047c20080090b2e057431885bb0172047c0198401026616a405b84370c66432c14a8621057a190c3a785ad007213f44f6816900f208ac38587df13ba292c5808a99157e2bcc5838a6b253e2ab420c86550e22266c4ce83a719e620f47648d9d118234fc2b18c888fbf1f144c2898b1306304462c8e5d16661b8a385c7bf20d91b8e6ca86d51f8e1fcc5108c1d13822a2c52e8a9f15721e8421091008dab365458189e1149e2bd45608a6d15362abc3d08fed076a52ba2d6c6d50f8a2bcc58385ad253d1b564c2898b18222da435286550d8b2bc455c8a2115e9190e05b815d0c4218cc21b84010b7602e409982bd0c6216a4865803308e651f4286807902d219bc14081e90c86081c2c58a99160e2ab4535929f074e03e491546939bc248b22c5c7c5130a260c6088b330b15190e0e686158f62118c40c458b8b123f1c5108a8b14ba2a7ca43918a8b1329b454d8aaf076a462a15ed0fb00260af2200c0b70172057421b90cb052a18cc26e8831121e0a0c8be87df21f628c400a86e71a120ed418688ef0062007448680f9130a262c4c18c111cba2ccc7818b59245a0b3c22582110dc61e847be874f11661b5208fc15d086e02e43198631219600cc05b85bb0c0217bc23e80090fc2047c099c0810aa633e208fc009017a16a48db8531023e013409984fd0a1a35ec00d8555191a088c4e783970e9e1004100c201160110066ca87c5130a262c62c8b690d4a31ac200851195722bd420c944288fb02e401984dd1062243c3f24437817218c486580330b76020c03f83450ece16a4004847311be10dc23e801909821eb43d889cf021614343098b210a611306230881888fb02e4041807f068a10dc13e8767006602dc742807b2876143415a816908c246ea21bc009006616ec30085ef0a62036c742850c82bb02e42dd90a70c2e18642a6847d12e24e04037815d086e1e5c03c84878cde0c8c0f782811b224bd221bce390171057603f834502b90e2655c838794ca0bde55382d58f42368212fc50d0a61086603d827d0cde0c8c96441b5843e31b2035c06b00d228043a68555285905ee35c91e2820b512470d8a58817300cc05b85bb020a086405c8afb1602097c26284ef09d62bcc7e0817b0dfe2c1c3a88cf31eba188449e81b50c2d097e05b810501722bec58082190066143c2e3875105aa1efc12f82f715e618843198389160d0b5605b80b916022bec3a88105001200cc10c91fb0a1e16ec2e38aad18422c1c243932f15e648f44a5896b16864da43bd820715060bac1c483cf0c42098c30c89611a420d9421b40b9806602e42778105043213ac0bd84c5070e3f0499785bb0c2e14f43e2898518ae255ca0f417b99ee16ec31986190c2e2d5416a40b9843204142dd848701721efc239831f0f7205ec4d892790c6233e42608cec890f25c42dd800904be1eb45ee8b910863432c30b425f801225c42dd847105ee432c31881fb17221a7c334802d04bd0bde2dd861908621e5a05cc10518420864997817b0c4218c405c87b10f8a261460887ef15fa0fec22881cf1b2102e60bd86310c423084082821912e216ec17b874f24f202e467c853d090e32b217bc5bb1022206423f847b08c2118c7a38d87101e01f43388f1882f702dc610932f020a00cc10c91fb0b76185c30c93810f2e348429e8ba7010210c43d887c5130a30444ab82f7269a104c0bd8cd502d105ee1e78f8f06d207ac0bd42f795fa31dc5814219820a00cc05b82f7098a13bc10c8afb16022bcc32b86ff18423f9492f4219820a308401982f709de131410c42f7820a00cc05b85bb05ee05bc31a90cb0c6218cc0048b910ca619ac3348643013214444ee8a4b15f62c0454c8b07157e497c3a88419133638d46ef827104e62822288c03305ee05bc31890cb020a00245c8866b0b7619a43da87ad0a2211cc676839108be0e848ea88ec8a2300cc17b816f0c62432c0828009172219ac31a85bb0cd2190c3da86330a22))) (q (q (ReplayFast.packedGroup 6 0x3601b87dd006602dc2dd8093001a2dc4412802f09de1384275806b240e02b430b861f0c6a432c1828cc3023e38649c1849a805f00dc4128b71001a02dc01980930fba16ec4b891fb005e18848658631060a10ec661803b0276361c3a78463102a126c24b87ad033e06441d183cf1722187c02785590a6a164c05c8afb15e62c1c328923d126902e63e4898d1272194201dc43b064211641028f11093500be01b8825006600348fd8971016e024c2dd86170c323b9401789610076481c292403b8b4a15d495b87a30a6a0c1c027402f806647ec01b882516e21164214815910d6205c24d8a55009e1d843c4802e801b02dc019803701261f742dd803b09de13842758b71104a270c03580ad0c2e187c310863521960c1466193d11c32047c9de8a1100f2127440a849b0e9e0e8c7e087ad0f6247b415b92f5039a0f6c103800d15f62a645798b0714d62ab491e80f9119648b2056c82525ce390c2d18cc30f320c143a5406b806e20945b8803309de13143ee85bb037e116440b8d390ec2187c0ac80b8807702dc019803701261f742dd80eb021620944e1813b0e9e1d840ab86210c6a432c31883051b0e118c40a87ad1722365404985bb1f8200ec00689dd14962bec54c8af3160e303c5358aad247a35241d388cb0b6e16e4498400d9b2a01ac3e28985131a304449c87ef0fe61bf420987a3001a126a035c9e1149e2bd454d8aaf28921f149458217042a26144c588f116d216e438f83568077365430081a70bde127424d80bd07460f6c209803b00d63f0405687c911c21c1c2284157806e16ec4d08618827700dc41280330b7628443cb8635219618c41828cc31b0d047e7638d86821703ac05b8033006e024c41289c308b2042c40b88150ec21ec40b7863521960c14215820509360a1424b801512a606ac020813b0a6d042e01b87dd006616ec3a3884302b6187c2d18dce81d72dc401b40b9a6d628c2056cf871a323b4203bc3c9009a249a035ca99160e303c50c403b952602b457a4037817200cc2dd811f09de13ac01b806b064a216c0b48009007601dc075808102ae186472985e314d20af402740eb80224e1c3b284fb219501de019811f09de13ac01b806b0172216c01d8767049e1eb4260403b80761d32035c033023e00dc27584e1017216ec03b806b00f2121c100406b823e00dc03b80b7006613bc05c8c2100d6131487d8cb7126501de05c803309c213ac610806b09de16ec03f83450ece01eca1d83230e9a0aec15c8d7106de17a430c403b85760ae46fc4037807602e42dd80eb006e11cc3f287650dd620cc008403781d602dc08f84c5006613bc61080b9007605a40f7800909d616ec03b874f0eca00440ab82010c320a5431085e314d2042c026858b006e1f7a085cf87130a262c62b8c1116d2086203bc0eb184200cc08f84ef007602e403b815d270e188431a90cb0bd2042a0aec0b7023e131401984ef017200ec0b481ef09d616ec0ab82010c320a5431085e90db901de05c8169006613ac2dd8601198e31e406d806f00ee1eb440c881108c611fc24280110282154c1c84077806613ac27780b90dde2804008861301fe185403b40eb816e047c262803309de308405c803b02d207bc2758767098211cc3d68d95044a1f144c2898318222ccc075824f0dfa441c51f815c849f0a4468d9052844b00cc08f80b90ece13ac61084c10f5a11cc04185a9007605a400480170c02331c8db806f009a09f468d8225056a11841744169868a190a0aecaf113a2282c53282f715e903ae55e8ac102ba2ae201dc0b9007601ae2dd84dd026500ee05b8033023e13bc27584e1098a02e42dd8c210076243c03c870b040201a40f7816901d601aa0b4c5bb017200cc08f84e1007601e43858c21121e02dc0b441ef96022bcc583871103dd01ae2758201052a002427784c50b761f144c2898b1306315c6088c591cba2da4599806b0e9e0e1c10380370daa1b8c16a8621049e14a42f642d5806e36547bc8d471a2e50f41088a2514ae0b54540424f83d2093a1c3cd950056162457889d1147e282c1c4424f86020992100ca2920a505a600484ef09d613142dd8601198e29a4037804d04023e1c4c2898b18ae30445b4806b0e9e05a405e8e870c420866362865527ee1a040ee8d271ab2288454041699f0e261462c8d9502d2144454941699f0e262c5b4898518ae3e146ca865527ee1a048288d2708323562035c66f1ffa1bf48af8a931572283c57a403b8076308405b8033023e13bc27584e1098a02e42dd94610cde004c38591b50ece130403586f516961ec403781ab056a0ae40e6944500ea0f8c24a403b8066047c2758cc700de180405b84ef1842138426280b90b7605a40048a690076013433780130e16080468d8f871f0a1bf44c28c5722be2a4c55c913f15e905a61a2883107e605a487d41ef95322afc5798b072826457a0b4ca31003a05763889106823f02e401980b702ba432c3188633023e47ec0f78019064a038410c80090b2e093c15e81690eca13ea0b4c5a90a1a05a215ec0e104bf0c94810424f805a425a10cc5bb068a13746c541ef8066047c8fd80b902ba18cc31890cb0c4202dc2dd825f001204cc2cb85a904320af40f7874f070e14c42f2824e870f13f46bd9405070e2c045798b0708031c4432a8e22870f1f144c2898b1306) (ReplayFast.packedGroup 6 0x3b7442c43898c4a1dcc99787c5277626144c58c5717c230446d191d10ff22bbc0ba8d9d187e135c1518a7681ef11640588a1b15fa03dc5818825102a205c3d7876114620e1e0ac895f0e12152430f434588b23b345518883016e29e441283ad102e1f243a78c2a85fb0c543e48d97130a260c331866518222ccc3f987ef1aea106c38682d485ef18942d887c919fa26144c1898d00463044639893923a24fe43f7803501162aac186900d019e1c343878d9705d32164331904a85ab2164694883910c203ec16742a1a0a20d3420a915682d31f244c28be120ea263449c900d10f2367a093ce1d0e020a8208fc4c503f21a7a05bc0b715bd03de3e289851822474407b8aae806700349f18b4d05c201740198cd3006f3f0401b8cac806700340588b4d27c63f0440f8773024e0b8402e87c513162da416a8983166632a44c28be118ae00249ed803315b227545218aa915de2aec8eb8315159605a4225940b14fe0ba43d787b1199a0e7c37e862116a236746d182b9023e02f4a2642e9969a2aa41708abb062a290c4ea93e3103e0034744881102161d3c16986a7164636cc04c83a3075233e454a87b71ad905a640a88170f5e1d3c2c68cf905a61a9c04c8b2280671f144c58b691f824f6c4c28be10ee61d445a18033185e03dc2958aa71b3a05a2019c7c513162da4551878d00650b8640f8459085e205440187b125be2d4472742d5a3122cec0098011002a4f6c07b897c85831ed4194832b1aa10af6155828e857707e41ea836881ef1f144c58e5d0ea230742d88b6905a62d0c8a4898517c230bc10b8b1f113604bc37f9221145603da148c15908da20643d7895f0c6e1862095c217005500e618f8103025500d601c80351e190a1638282ef0ef509f601c80351b7502c600680a10161078655a8ac115764ab455e410b99ce2e9c0758df10a6102c615f800d0162042c02e834516e205720c8cb0715f619742d886251496285c4ee8af31fce266c737886482bb2c1c57d8add1496285c5808d8923a21c044ce884112b6244c0338c7682172dc400680b1021607840c8800902ba1d9c33388fd040a19cc15f8b03149e278450d8aaf0f8a262c4c18e5d18e62c7c10c840484a30eb41d483af150a2a6c7848a6c849f3bf46dd42198cbe198441a80fb1abe36ec350812e82bb0034058810b001206440f08673057e08643a7822502ba1f144c2898b17c2304472e824b27f62aec6ba907312ba29da125cc1123a1089657e8b03149e278450d91490f8a262c72e8b6905a604ba10cc8fd09821eb4100820593ee32b2100cafd0cba09443e241e195be2ad45b88a03146e272415f8adb0f8a4c944c2419196e207842d8810b001a02c415f87c5130a260c5f08c1118e630bc80c81910ece23f40f7862504022bc455c8a3f10c235f2100c7c5130a1954472803683df1f144c184a915e906463e289851822255c2d88fc1265e23c40c8934d0fde119482f92a525ee1d441f48b8683230afc0c88afc83c3003456b8b71001a1f144c28c1118ae042c55a80b115be01fc56d80b70e2230fc73487670fe23a6c0e786210982104c54787af0f622932085cb71021506fe3a2873702aa257a085c00d01620d1408581bf0ce60afc3e2898517c230440f0905f15fa2be43f787f30e2e1c648a28a7683c31f144c28c1117c230bc2d883e503c2291c581846512ee1fcc6d187ef228a0cf438690ec83c31f144c58b690ea2452416985b10f8a260c6399019130a2f84617898b1cba307409741bf857e064457e8af911ca2bba0c8c7c5130a30440c88b031fce2bc20c8c7c5130a2f84617898b16d230443a88b4323a205a457a410b81620d140068adf16e202da05ccb8d03ee01ba05bcad9146e272456d87c50e021d444c2898b1822255c72e8b69109a4ea463b877b05a618a4315829f10a902c69f1800d0172017405b87c502162af426380b08217042c05c80b7098e06420abc6550b6217ec07d86ab02ae2c8a0c8c00d00ba3f040c881bf08c2207c5a68815102e2aa48f2874f161a0f3c53f41bf8b62003402e87c5130631cc80c898517c230bc4c58b691cba0afc3a89149168630741698169025d06467e0800d00ba16c43e28985169a2f0a05cc46b103e10bc40a87b1017105a63e2898b1cba30744c28be118ae488437f8d61035e1dec116829d05e2322445a90751136078205bc763012602da0aecabd0f8a02c657c865d00fe020c00689851306390468a87bf11fa11bc18f89ab02760e842e180b082af133c436413b863e0e6417083a0825f210458f88ff162647a4324813f1fc5047e2d88a4315f22bbc54a8dd9163d042e00682bf15ba131c66993e315b200cc56d40b7903a02dc2e282d90f361f8c1cf40eb974e49a205cc2fd04962d4205bc763103a205a056c72b215e26b2035c60b009e289a01dc4131fa500de7208abc80671d4456b87c50dfe48844c2898b18ae39745b48d4d0ef62d0c160829d045a22ea006c037001a1d6c05b8093006618d48658997104a00ea019c0eb016e00cc01b800d28d61d6c2dd8b290c32165487d806b1b5a3b9441284ad240e301440b918928ca112c22c940b062a3e6a035c5bb001a2ca405b80eb006e1d6c2ca87dd1462004c30c814901264e1c85388a5104a12b440b844b08b20fd47cd91af0dfa4e6a01dc3050f3500be24d812f092d)) (q (ReplayFast.packedGroup 6 0x42dc5d08b4101ab05340d883f081170034019801d006a00dc04580b100d6199c0048204811702c43338009001a01ac3398aaf1462266405b80d50f620944045874f167a03da045c7c513062ccc4c58b6915822abc18a89e1149e0b4c0458db281ef2c0c3e2898318e62ccc4c58b691cba2b0455783151436278452786730eaa093c58f80f301f217ec10c8a6d0d56069c5b7819d0942248a06ac0090f8a260c599898b16d22b04557831513c2293c333867310321d3c169808b281636cc54283a904a22a6c3db90d3136a501a045cb030f8a262c5b482d3130631cc72e8aaf1582286c4f08a4f089a0de4097406b939228dc5018adf156a2a8c59d8463016e2b6c3e289851316260c6088b69166636848b883151df60b4c4308b41042e113407d8382806f00d400e8033001a02c401b87bf08be02dc40c874f0f8a261462b8c11131639745b480d504fa263449c898318e62f8400482d3185e16c4049806b0c4a44c46ba808b1c4e1fcc3f7841b0ad62d1c02d8d29163e23fc07b8a9309b6301c0798d5e81ef1954015821304f101ae3e2898b16d228c457a8357112a00ac27e8207006234ac9328ea700d503564e48a3714062b7c55a8ad715b635d40158fed12ba1c4461f92251d3636c49ae4037801a0074058803708c603545974037801a00d4019801d016e1f144c28c11131a24e44c18b3313162da45f0803704fa30bc04980f70c4a44c43f98d7501161fbc20d856b168e2c7c0848af1154e51bc3c9831520aa085c16988370705042632a8e691c8103de006801d006a07ba053c3151df6029c38a88bf172d03163aa812a8127024c56040b7904a0932049cab911ca2af201bc00d139228dc55a8aa315ae0c5432a87c5130a262c4788b691a8217d43554035898e00ca018d0a71cbe27b200ec0330162003400e803105b61d942a98b8926be4d8430f8a0d02aa056c03780b7130100c601b803521f61a1423680930521007601980b105c200c400e40b78cda1e2a018c3730f7e11a46a28b4f0dcd007622c8033023e1eb43d787b1003a1d940628b29005a1e2ca0e401d823e1ec43d787ad05c234f40198b4f001a02c459d8a3123120054009850d11de00c48e681270e9e1d6c5e7801d0f8a26144c591e917c22da42628da305a63bec05e80b70ce603dca4988a50e5a1c94214836b0d2e1b2c1e88108824f2d3c51887b10f5e1eb4760828324063c4c3c58646823f0b8469e8033169e00340588d4510322cec5189189002a004c3a7875b11de00c400e91cd0f8a47a44c2898b098a2f8472e8b691b4641cc1698efb017a02dc339866701ee2e04452949308520dac39683d123ce45f428780c11f5503de1d48168816f003459d8a3111ca0fca01ac0370eca00d4408409382b2179c04980790dda31f2049c1351c1500de3d787b102964f3c4058924806b154c5c4935f26c24f3c3fd82830ded00ce006803500ba00d401980b1001a116401b8183104a1ebc40b8761070e43ea01bcb0715f62b745808d8902ba1c048e8899d12b636740934035801a00cc05880350f7e117c4e18819104a1d3c3b692790b1a02dc01b85b101261f1400689c3104a078405b85b1130a262c4c18be118222da407b811f20be4ea49c78da3082606fe1dd831f1acd047e32e824b08ca34541dd80c281ef19cc00689c3104a02dc058845f0f7e20643b6874f15fa4d1c95a82250582081c6708cdd1509024e7e08b310f8a081c4c288f106160e641d083c50722170c0834037806a270c412845f0f7e206493c80331a7a00dc103874f16621f1469e80b110321db46c182070e9e00344c2898b18222da495a81c91aa23cfc76c4037864e117c3df89db147900d6049800900660034058803701ee16c4100811f006a2aa455d8315010a2a540df8a7f075a1f246cb89850ca627da01ac0350f890bf64f382f7837608a201ac5b1130a260c4c68be11822255c6398939185e44c4312808b006a368c3f787f30e1a1c3c0ba8b4700b6244c32e89771cae019c58f90ed04e21d5c36f411f9f821f144c288f1023e2aa418a8aba823f30444788fe7095503de00480b1001a2b7c56c8ecd15462ad407b8ad7023e06fc53c8a05075a1f220dfc307079e2f6c17a8228823f00345518315104a2a3c60184190f9244fc4c28a050dfa304462c88f114f246bc3f98ba10b5e18840e7861725ce1a7a07bc00d156a0c5441280b10e0e1f144c28a05182223c453c87ef0fe23a6c2d783070c42104c54786170c3230146628e18806f02dc0f085b1040203dc555803708ca291c57c8a1313b2197418a82f705fa35249ca86fd023e26da07bc2010b6207841c492ad15520c543e2898522a227da049c00d00660d1422c8d3d016203dc1cf83e30126209440a88170f5a1ebc3b083f507d206fc34b43e988b2209440b874f102a1ec43d7800d07d210a4593840902aa062496143f5801a390c30f861702aa29421f4c6250b623f043e2898517c2368c60888f107d21fcc19e8a9487d323c491e8e1e87c7189422c800d05ee10a41908b27081205541f18fee85ef2be45558a9707520bda1cfc00d00660d1407b84591a7a02c41c4839f08520c84593840902aa0f8e96181f303f60a3a1cfc7c50c4a1dcc2d88985130626345f08c1118e624e45d98da323a24fe48f988dd0fde00d404580c715520ea418687171632) (q (ReplayFast.packedGroup 6 0x1264160c46308be0434192836a85432094602424b807a00343008605082610fc08581578f8a2ba2085c98518222bac0db87f2816b0f6c02689e704ce0bec7db822906460db201ec3db02461804302803d06e2104c21f80b481d72cd40ab40b595c22c243e2898518224424585403d87b61814091803d0496073c0fc80b50522481c65f8b9f064a04340cd8cff04ae042c075424b8f6a49cc65f81cf03f20a4201ec12502460f6c02683070d7e277c4f381bb03f209f4903843d016a16946e6803d0ce2092c4cb91830f3902d60f581f9039e048c30280b5007a0b0426f82a105210b060f580b5007a048c1ed804d087e32fc5cf87b7021a066c67f8257021649ea150c04d0d7e16940858534816b07e40e78601024618141ed804d064a32fc14886bf0b4a042c05a429196121f144c28c5707ee2c2a05ac1eb03f214d42628ce709be15f401e8325016a32fc5708b0923d2185c0e5c1b715d503ae94881eb03ea07e43028123024a18041ed804d240e01bc13a827d031e0c1c31080eb052214d426284f900320434040819b0ede126441793bb186e1fec0e542918b520204148825f02190a4618f902084fb09d41348495071e08a213ac08300fe0bec1348075092909461ed804d1e3614e429b81a90aee0806903926f00dd042e01a83db009a042c13489e7037608041278ea70202087c63085070115093e114808300fe093a100c325063e08a403f810c821713f40798201091a124c8138b1d02161edc1928321008212ec1c88aec840303cc01a83db009a36940858325063e0c8c11d810d06b2066c0d3849882172c246dd8ae125da122c5cd408b807a01ce08681eb043a099a01ac3db009a1eb43d787b1165a415c65f836d204207ac0398269060e0bec23b848d09163bac5cd813d006a318404587c1020200f4283927a811701341ed8b2d00e609a4245813d05f61ec43d69057197e40841b681eb060e11dc2468eeb173600d463087af280a043465d810a806b03cc3d787ad020603fc3e0803d001a205c93d874f09fa00d457a8bd7160d00d60db808b1b7600d2039c3db0f621eb482b807307b61ec41b681eb040101ce1ed87b106da09140f581cf165a10f421d8429204232fc3d69057009a069c23c848f1dd609446ad8073043e0b9440b87c080e702543d6822900e61efc2cf82750a6a163c5a58ebf16122b841fd86251fdd09d62628ce70afe3eec3d1934e84a3013409283950452020c1728ebf0efa093e2868019021908061ed8b2d087610a404a843d0f6232fc3d6804d163a2e6c09e83950f8208a400682bf05ca2d2c5b88191040206dc7f7419195ba0644556410b87b6092c596843b08521ec465f87ad20ae013418382fb091a122c0088eeb173604f42cf81010a6a042c3e084c50afe00347dd8d8917a606dc100424d96164124582424b81fe069c7804237876a0c4c6bb42338b7a16fc4bf422587a63dea10cc6b50bfe413a109c0e907b2180c85a8146840b10fc414880283df1b041eb8a4883c31ea418c83170e3e17f20e4c5c7014106765038a3b26162ada0c1c66721ea1a740fd81f31f7615cc03741699e7a490a025c04b02bb0034585404b8096045e0068b0480970034558800d143e294c57f8af70dfe1f1491089851316263462b8e5d18a24d6c2628baf1d1a02f40ae850f0c0229bc1d780f92282045c3268d4f0f021d4c11b804a82bb003457f8ad30b360ab46a741578d72094a0a5c6830f023fa414e8c8882832b844888af6826b07ec34c41338ece23f2097c8b104e904ae0fb8b8c824f1c343878858823f1efc234881481ef1c5c4df40b18ea24352053c7ad1ba5024e2d883a91bba261462b8be118b2433c83a8f8d10c500760d38ff0801b0034050801c81172c042008af2806f1ce43ce403595be2b6c7348ad6806713142eb4031957a2ae456092a51cd10076006801d00ba007401980b100621d9401b8d4508be00cc00e803500621d940588037102220946a2848308fe00242258553001a022c04986670dde1bec04880951d4a098c17a8f850f921a6c4c28983098a2f8459991311a3d024e0068033003a00d401880b10eca00dc6a2881108fe120c412808b0aa61f144c28c11014e16c404986250fde04247138a231526194c06140a7801a2ad45518ad715b60c5432a8e6911e218842d78b28811700240588765006e351422585530d9a003456f8ac1155e0c54a058a8501162bd433386ef0df6024404a8262811716c45578b030f8a260c599898b16d239744c28be118ae263c4c68ac1062a286c4f08a4f1f1a03144208b1f1226055c6dd83830a0a1a8c05340378aa61eb43d786ef0df604cc00b828c8063003401a801d006602c401b808b0f7e117c05b88190e9e03dc0048667040a00c201cc3c50206069c0a08f971e02181a018c5b1158228c458187c5130a262c5f08c5916d200c401c811e8063198425786a70d4a2a1410384fd006234aa08fc5b1153637041878e5d1436278452786670ce6047c3108623214e49947538a6d1a6a0ed40668f411bda13141508415039e3be46d8411f95362da41698e5d1436278433991e9205e41cc47a8faa81ef272451b8adf156a2cec56d87c5130a262c6088c5911b62da46ba8da105a603dc5478039948a0eec01c823281ef221c50189c9061e10647138621214e49947538a61076a) (ReplayFast.packedGroup 6 0x8ea01fc43f00620f6c0268cbf1e02409c19281a7007a028a01ac011087e0494009860107b6013413489e703d600d45cf8cbf165a0104192820d00f6023c5764035824a279c0fa806f03d60f6c0268269002210fc00980d90262164413a811d007900be21f85790af6201a008c0130c0a049401883db009a01cc01180bd01d63c040d3802f064a004401a830713be053c1b54035806a05745754035809a0f6c03980bd01d6004c3028601006a00345708b090f8a18944c28c110fde2bdc3888b04806b01341ed8073017a03ac0098605006204940118f01034e00bc0088035064a2ba43e28985131630445b4803f02c22bb422c8429186a3f3440a84930081004619286bf00d62ba43e28985131630445b48aeb007e0584576845908521024596837110323f340088765031100be01883db00e602f4780804d01d6008c0098605005e1afc0358b7f15d21f144c2898b18222da4575803f95da31c45718aa515ce0314605819c805f00c41ed8073017a3c040d381250402013407580130c0a02d40e781eb005e09a418382fb007a26244c0896500fa34bc6fd403d89be00f400a402f80620f6c03980bd1e02069c0928201009a00fc26f802f00ea00f6283803c805f00fc009860500620f6c03980bd006a02d4122814f041a0494100804d01d618046038497008220bc15f82e5005e16943ce84bd09761bf439385810c2e064457581b719dd08360188c7100820b941718818829f01cc05e80b5048a073c01a803107b63c040928201009a03ac2098479091e301c02082e51d7e205c1268af6823b091408e8228824b00c41ed80e303523c02039c0130c021814039411d88ba33fa039c24b001a2b8458487c50b6226145f085d30c4a2c2a020c3db009a0bf4134402f87b60134137806f07b6013418385a513be14d426f803e802700c41ed804d028601cc05e80e7005e04740098125014201ac0204125841a01068db85370efa15dc137806e802700c402683db0286036417c81a7023a004c01780e7017a01cc02084bd0976053c092820d8d82092a092c03105f201341ed814301b201cc073802f023a069c0098041097a12ec0a780bd024a092a0a7c0a100d6185c5de91b6823b01341ed80310286039c05e8073023a0034050806b029e0c04037859f0a8a14ec262857d0c2e2c2465a8ae0829f00c402683db0286039c050806b01b201cc13489e7037600fc0fc81f526be141c25c927b00dd0476041803105f2069c1ed804d023a1b043948eeb029e124c6458992823b00bc018804d07b6050c07380bd0495004e0f5821b002500be02683db0062050c06c80e700e6048c05182f9034e04742838015041a00bc047c00d01423f6c04781f5047500be018804d07b6050c06c80e700e6048c05182f9034e141c00a802f04931184576402f809a0f6c018814301b2039c039812301460be40d38507002a0bec21f808b005d047602683db0062050c06c80e700e6048c051843f023a01bc0fa8ca7257a42e43d883012606279c11482e505c6002440c8aec823b137c29b85330d7e167c4948579100d03fe2c0864080e70f6c071803983523c6a018c07300620f6c026803902020c7c12480ff01c60474127843f024630b405481f504ae01bc24a84df0726491c2838bac849f03fc05e8039063e092403986c100d6092a07fc039063e092403986c100d600c407983db009a3c6c5cf819f01fd092601883db01ce43242f790210afa36b201cc03107b600e45cd80e72192069c2f78dad021a15f412f403980e61b04035803101e60f6c0268039237a04340cf811d064a32fc07fcad515d21f144c68939130a2f846dd84fd15d606dc8988ee30ca101ae006808e807301cc36086b925221afc01883db009a020403f80ff0336069c78d80bd01c600e427e851d0a3e35ec28684bb003601ac1278249186e18fa127c0090c7e10fc24c808b903e2bb2035c19b021201b403f8081252247d42c186fd049e022c3a18b27051a1bec3a78251027601aa128c919123a2e744cd892d06ad093e9178aec8073066c08480bd0d8200e405484df0a6615e42bd856f23ea1a3c12540398336042436086b90d7e048c01c8533174e15e48fa824b95d21f144c28be115aa04ee2d881cb0ba500e6091801b19ce335c8fa917b082600e2035c06b15b9048e0f58323087e4af2045c82f161212643e28413021501ce01883db009a01cc0408103034e094c5cd808b003628b2045c03107b601cc0d38f1b01c62e6c081804d04a602048db8197033602a4091823b0a6e0d740fa83651af612ec037886b0af215ec8fa840b1212201c045812586ce2bb2045caeb036e3fbc574407380620f6c02680731e3600d412880eb17be049463085070b1e022c00b8325020232fc11d8229039e09a418384930902205c1484125806209441ed804d05f6279c13481eb043e093a039c03107b6013406c80e3023a01cc05481230a6e141c630810d05f621f2091c0a909be481c037830104f9042690388a100dd00f62cf85348073042c01c87c5160d00e60db8ae315ce39a45744031824a048c1ed803d04960dc4596803108b2310c24a8e712522065c122813a806300f41ed860502461804092804d01d6092c16d881f05422cb400682c1092a0bec57581b715d21f1401882e1130a318401c810915c50b866a28fee85b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ec5318cf5154913e64138ce3014102ee05d807889bf2b0c1878a9c8817102c16f845082fb0c8421a915b081e02ac0be8388824301fc09044dd8d623912263c29117d6315225dc06b0d2d124e2c0802d0925060e53d800d150d02b6395866720b202b40c144a98d321a7c3348cd9100d0c261918308871f0f5458840ff900a03fc40142d7888e12a2110c829087e3e74102894f0e66088212bc4bb04ad0a3611a810182020b5c1c7807883fb19ac0fe418d86460c9403c4183851a201a005c3870e563a745db800b031a060a09ac7410269130640d8fa0897b1eb43d88e0486130c841928fbb096a01e216cc499093e0b64184422183160f4c1108df71e89095e333872b176e20040c6806f056e095c84c44bb8e6220045bd857d06ad0cbe197807887ef0f249294351876a0e9c5848ab1057f20b48d6423795a62c142cd83331d1e140c28984c5047107c63ae875f05f9067e684898518b22f8406683b50e2a067c65987f50f520fda0cfc0cd076a274c33d823706a205e4886414b8dea163437c40eb9e7617f2047c60307b2039c0a1407595c2180c4a483df160a1f9c17b8ae10c062b4c28187eb0b36294c4f287af0f7a2ac4075896d011e3abc310862b0c52067c57f85eb237217b42628a9d01b6039428989031202315c5ce807515ee1c44062814a80eb17ac81a84f121ea01d44bf40eb8f7a2ac43d787ad0c06140c2cd87731d1e377c2898f33098a2bb457f86cf023a17ac54e90cb01d61cbc7f992a903e225fa0cfc62115da17ac26584bb15ed023e57083df021e2b4c4cd896d126e166c3b98a1f1d5e2bfc047865115da067c25e8af70d6e199c4b782bf153a389c5619205085622843978be4897b195438887f91a6605c44fc408f95c2014c569896d1d5e2bfc3f5860307be266c49b859b0ee61944576819f028e38240728a9d264e389c902806d292a24148de90f5011e01fc22b8d0e8977195428184c50a26240c62b8def15d912e62ff80a2895b14343be44ab9cf646da254ceb7100504e68d388290271127631a80a08927102c96f818100dd037e06f8078891f17ac2f684eb20ce4f62245c30d14e1121e8538b5f00f1120e3c281aa89031704600447d8516527a230c46308c20bf223cc5bf0b7a01e43d9817b89de05ea239c6990d2e07ec278806e88df0ae40ff40af8f6e02ba235c7ef161511963d8836888a3115c17e443794de0ebc55844158b86170403c410995c62b949108ae680f703842df85f080f301e403d407d879e3dec903810880f701f403d82fc880b18342f944018ade1bca1fdc141259d0fde0bc8d0085b71af430191ad00a20b6c13443f5a65e3a621f9c82317910fa68658dac87c7075c00289d3069205d47da43a18d7231d21cfc4590ffd0e56333872b10021a5c2be8c9e87270c8421a840f0f2a01a403682af0c8223321c8c3c106d50e2e5828aff07162b4a1c7cc830d2d0e26190843523823bc21c3c321086a200c4028bb70e7e1d040c08bff03e61e521c1c81b07a6081421f922f070610fc10283d310361eec64d873f0d222c421c1cfa108c61184788849f056a0c221bcc44510050d5e395866720f10d164c18b3304220eb44c58b690d4e1e9c1bf837b0cbe1ab42578c7318460de407c80fb0e3e2d047df86d285fb492c0068fac85f71af45fe42f984220e9418680f91d72375c916403d8bfe00f217bc21913d50b862db866311e10b6e17b826a85830c7c82b42bf8f621eb41e79056852310fc39a9112851b15f41b78bff0bd2190213ece370f8909d605e80e70ba62b8212fc7bd07963cb212bc02d031a19b434e857d096a511c03742538b7a13a42f8802d0d3909463e58b731b95093e416860307be378c3f4806315a61abc54385030d922bda126d0a71c59092e0068aa515ce2b943ad84ac849328ec0068a5284672ac40068aa4843728549958c24841b3b4c006814e83233d9c585418995c62bac3838ae482c32b4426a8af4829f16c456a41258dfe1de2091c32d19450426998806e81d70dcc07586031bbe042458280630a06383a084cb0b01d6180c57b89410e22042485990930bd504265858af70e220c3407586031bbe23044a08a5313ca188408486551be637248af80c51b0213142cd81230bde02f41a58421191238543c041238b5e352208ec6030b7e1b82084c62116162bdc3888ddf12820e9461f8dc9018a0d045298a1f0ff226742cd8e5d1d761e02075c0a3294902d6389920881470284576408f8cce1bcc37a828b05120a0c4d4830916a61a649d084f109d208cc8d3806f12fe037c19787b926ce1f4c49d849e80eb2d8c037407383f601ba01fc60321c100f64168c4e806b19944784031805a47ba017c88d108900565708ed30ba9004e037873f1d85004609280130c0218141ed804d002210fc01785270a420054100806f01b204c40fa8ca702460424756835a802b10fc1ed8015197e409c19280a3006a15cc749401580d610fc1ed8131002a0bec1248494802b04c4035843f07b60054035807515d9005606c8123014604c421f80150a8600d4018914e806b1ed43db84c2806310fc1ed82570116127a017c011087e049400986010c0a00c41ed804d006a0c0417d806f007e03640988123014600bc26f8dcd007a14d425e8073229e091403a92bf08ba0e5a03ac81f08c61262039c31f06ba) (ReplayFast.packedGroup 6 0x45c3a88aff001a2b92349c2ad16091a4624386312929121e2dd87bd20da121a28ac41f0a2a4332347c25303f630a42f7836b09d20632129c36d04a60dc22cac7790f020a741638c888b13166c4ce8e5d0ef21e0414e82c705e21654459428781a6001414341fd89de1ad42ff853b0a6e161c0fe4391863e0e42129c7b504a60632223c447088b3acc222868e888f1624348873f01d2111c2f8869509d2163a348c6930d2230cc292c66b0a491a4e2c485f10d2313c4a20468f8c7a3acc39f81fb0d1e0dbc3da818d09d21a72347ceb303f618f439f85e90d3a183c29244fd8d361a7c33586690e8a1ce4216815109f91a162098419081216b2338c50311f2223a12bc00b04ad10e621c8a5907562a22302c2330f7a27a44d38af7150e08cc4d38aff04663f041e386710f7a00f45378ad30a06181454e9391076224f44a38b9d118e1aac4fe82070b5a114c64b4605846639ac33887bd007a27a441683c702422b4c18f868308ba0c14302937f0d0a081c5d2819b020e01e2342c503112e319a341d20f044606ec797800915d911b63b0846d1f4119c63388231156119c6301937885a31aac16886a48c870efc878414381b6050a31fcf6703131fac0c4461b82b602ea30ac07d27ea40822d0c79b1e461dc201ac317006911de90384770b41116e22d845d05f9182e0c88189801a0622302c1ff2416041c5d24305905a0c7c21d830509061aa20cbc605032e005a302d37b032e057a2fdc7ad1f7917d626a87a51c4234340ee81df03ae3f644278d290ada159c2eb851b019a011a2e4c7c5182647ca2e2c30d075210847778c148b87195462b8c1111e230fc19d87f08b83368c2e8902f221d0f0623c8e7e83370f0418f8399174a066c72645a98336041a0fec4ef125216a463a869f00da07f22a7c2190a9d16fe301894885830b0459a82f50a4b19a403c40318a4a00c474e45ad9586003455b45ab83c20dfa2d2c5ff00c5168e30187e688e7075c23990c08b2f18cc98345958b36215c3c08591858e21822c7c18d06dd162e183882508be31c42c58c19032649022c5c45f0786125a2c4cf7103e603ba2bfcb4710b22c7c48382ce8aef18bc0658cfc867f0cfc47844738f4a1ea47ef42e3a1ea11ca113c2e3130e089a2b7d3db16c904ee2e3813a85e71e9c179424d801a09322acc00d24a9151600692a8886316ec218438380520e0a13ec62504f9101e0c689b2821b16ec08643e98b760fa2195c407065d03be2de832a81c30ca4077407981c201e20a8c15100f1035e06b807881b7036c03c40d981b201e20adc15b00f10cae2df8078815702ac03c40ef865601e204cc09900f1006600c80ee82bf00640af41658032059200bc01702bd041e00b81068a3f0f3c28f4543809a2c5229cc32f188114d61ee8f2c80bf017c6818dc2846f120411b453390462efa240c8231f421eec51c846314820bf2238cf191e9201e211bcaed00bb1cbc87a805d046e028424e85bb12e203a423886950bda1ec43eb836c846f1cac0068b0b046e1bf43e28985182207143f744718cce16ec2998f1908e108de0068b08838b003402e872f21ea1cac31084490b7614cc4b880e924661a545ca85ec80bb1cac24086fd00ba0034585800d158600340e28a9c80bb120487a823700ba00342dd810d0c062c2211bc2370902017211bc00d0e561c8c240872f0dfa432c58485bb20fa00345618b0b153a3a6c11b899a88e311c403c415382a601e2299c5bb0aaa10c2240d0f502aa1cb424091a708f9120687a815509020cbc397872b090e14cc03c802d0316170c7194533890e4d7c2a9861f0302056c037856500f114c62f48b3721950cbe196832e8713062c759863301c20aac1c44411887e22a4401818b08220ae4595858118761902295c7a50fde172433e43d9a45e160440143258f5a1ed41ce81c70469084e073922f07a247bc8078eb2823b1d3c774410d81ca18d42f6408f81ce0f643018053042638240478193023a0434372832509e243c43ea836c823b023c1ec86031c12064c08e810c8a53039c9d745278b760f7c1f486d101ce10ec5964117822e2b9a292c8050c7a253a290c4590931147e21e84948a3b4e341c545098d7a0f74031882d060e17fc16d80831bd108ee1eb85bb0da2180c07391b90f624ddc6da836c8437255c6088707241a341c36b86210a7a4cca03dc07b0d82086a03dc3dd0142143403d815d001a4cbc7e085c70436143c2ff823b0c421fbc4cd899d1282256c57b851d1ec908ee2dd85eb0bda13ac67284e10ed202ac8338079060201340f4c1e904d5086e006850d265e0e2a03dc50d0142147c645821b0fd2142430185ff00f5086e28f8c8b0a1a028429086c30da201ec657831f03ea0dac03e90cb01c201e42a48a15043630d49ce407b80a21d0c2dd823b03ea432c292807b0be225c403c806f0a9236dc2d592572726186a292c5bb059a185a290cc8b0b761ec43e88b2d00fa03843188c1f00f1147e209800d0a1a02842e3815d265e3f0457b87f1133626744a08ddf12b62bfc5828f651e6614760e8915e82bb14340ae4511893e125c0ca8f108a1b02844148eb488db11b417e41399036393c79884590b0204e227ec40f05be0a3a171c2e3044d13e63b2876705f900a627c8aed0f7636fc0148b7505f900a63dd8463005113ee3d487a5158e)) (q (ReplayFast.packedGroup 6 0x188457685bb0bd6348458586290c5618944178b09160a294c4f2859b0f8a26144c58c111cba32a442481fd058e1d3c127823f00da1fc4209829f1912216411588fb1e160114537813702620b6211fcaf70c420b5c853823e85af2bdc03582938d2e2e443a4424396122c141128aed089213a427884ef15a61f144c58e5d03fa090c127c6670559090e3a782ad047f18840e28dd30dea06f4155806f02a63392112cb0b19de2c22110c66901b1086632d81ef863637420f0cbe1267235720cdc0db0bdd05ae10c8ac28243006c33781aa823318cc40341078bca02ac672409181c25092047c1ed03ee01bc0a99052809f0b5c07f403f9bca2b9201dc667135a1cac484869716d613b42718083012206aa00fc01f007600fc02780a2807f007c01d803f153a0f4c17b80a2807f007c25c803c8077007c05185ff00762a7401e8129007e477c585403f803e00ec54e80a30bfe00f40948b05150e2bdc0ee8711187e2d6c576899d1d3616b434892da807b1aec4168df480772a1c01e8211007500f600f8af70caa00f46f1812904422c2c582808f173a1aac0158755007e00ee01d8ab0807f19545858de3160a1c440838c7314a6279401f837503c1041e45b8ae10a4e2bb201fca5313ca2ccc2fc8655007e03ec38f83171ba1023e388893d22be131457691fb014100f61e98af7150e007c52989e514de00ec55883ab01f2084405185ff007a44ac3d787b1160a04a41108b0b15da1c4401f893d187e457c0e784c509660da201fcb9d166631cc06285aa807b007c05185ff07a600f43f3812915da16ec7a78009240a10a4797846f0ab100ee57687bd003e02842dd803d0a5a04a200fca8715a6023c537801f153a0f4c01d8af70caa07bc3de803f12022e749918207174a483c0cd845d020e101a01fc01f153a2a1c569808f007629bc0f7831f07a6028c11283730a06011484185190a2e2c142c984c5005220b41278e6b16160484341860508b611744cb875d08ee0c141c8806f0bca151c2c1403b94de2b4c0f787bd208a04a457680a10b76291200fc0a3150e023c53783b115a6011400f812915fe00a4585803f15ee07749c8893d128a251c5998c511096231c12182eb105a181407c830d16b204641a4844b007500fe00f8129208a2a1c0478a6f15a60be4558401f803e199c543808f14de0ccc56981ef264e2bb42dd8e74803f2a1c0478a6f07622b4c0228a5313ca2bdc0ee91df16160cdc3b9801f128a229c4628243047e271c6f982c30e361c745a2401f95a62a1c0478a6f15ee07748ef850316160a4c1d88333008a31445dc85190a2e13141c586fd21262bb4324864d003e046c08c816b0b5a02f4079803f05060cac5588b3f0f7a41b430d438b95da2b4c543808f14de011457b8bb91afe140c1998a5313ca16ec6f981ef264e24f43de906d1cea2e743368c6701321a2a19bcb0b14a6279450f8b05066e2ee484143378e2207741d88945133e25cc46283370cfe3fa43518f030f4e196c2698859069a02fc41c4293950e2b4c0478a6f15ee0ec4199824f160a287496d86c70f7a380a127d37903dd023e54382931562028c0478a9d074a0e2c30183df049e20b44dd438b82520a4c051808f23be2c2c99383e5071624121e6c24d2582432a1c5c2930146171c0478b050252477c5858ab1153a2a1c1d2932707ca0f3428e8ad3061a180c11b82110a06424c333853909d20e2a28ec7cf00ea4b6a1e6c12905262ac4051808f153a2a1c1d291df264e0f945858ad3160a0c343018df51f461eb43d792db046e0844281838b09962bb21c5c5ef0d3a02f40e789a9069a1bd45a488c285270a4c0514353898a4162149cfb9105a1ef42d186c721263ee441681290cce180c1e68e75264e086e073868e8433389c54e41ef956207bc3d287a919e907be55880f90a06084447c8e6d125e1e9c469829283571bd437c858d0aad04a60d5805f95fe2c145858129133a397402f8eaf15a5017e02f8a8703de013c36241ef80be2a1c0f78a9d0252266c48e844904321b144048dc284332b8457f8b0516161c040f78a9d0f7a2ac432e835280bf07bc54e8aff160a04a44cd8ddf1282391c57b804f08922c2c582870100be4da4558404f8432278c02741ef825226744ad8e5d1336250457f8b050d4207bc57b86ff048206ac5858f6103fa086c2e381d084372c2c5298a1f11e62b820f7c6a115fe04a44cd8ddf03de323c56941fd90ae2c120f7c1ef10de013c05141ef8252266c6ef8aff160a1eb43de8ab11e664da45698a8703de1b120aec3d71e5904a60ae8ae1035604a410d804f15fe2c1458587010715013e17b83d307ba013c0fe421b95fe2c140ae81ab16161c0457086a115ee341c57686210b7601ec543821b15a617fc2f584c51eb224f44aa8b850a7a497210dc6570e02215c4b6896b1282391c54e83d3043504a658281ab16162bfc380838b02ba2b8409486b504321aa2094c51d02ba2b843018aff160a06ac585870115ee1d0c6838aed0c4216ec9b885eb153a04a474d83df0fce1ef4482451d82ba06ac5858ae107c2147417b86c580f62bb20d5c50d15d9065641483d3087e125c24f819517b206aa0aecaed15fe2c148e8815c8b470f342d146ad80f20daa354c3df0b450a4e1498ab08d4b0f4c1b346a385de1c6442445119d6600b415a85108d43) (ReplayFast.packedGroup 6 0x2614098800d161611245708be118221fcc0558137867a4d2a055c00d15c22c2c57f844918221fbc38789e504922f848178a1f041a02aa065c15916b902ae5f085d111e215ac1744059811e188402c843f100e1bf4025c6550095016632a805900962c240658b0480b32b84047804b0dfa2c243e2898517c219cc055843f00b22e7c4038141017a18842eb40ab95c2012c5848b050f8a261462c8be114a6279450f8a9d015629bc0cf83b5019a4d2c89640ab953a2b84582804b0e2a2c243e2898b195226143398a5313ca287c08780ab15a605042cd8da70a3607740eb804723fa0782055c3c5153a2b840478b0500961bfc57f87130e2a1bf4584850f015608340ea81c50c422bb409b85530cde0ca437c861703861ebc1ce41d593ca2c1438a8a530f8a26145f08ae10dfe2bfc37e8a1f03aa43042e041d5878a116c2fd862115da3e0494041c58f8a26145f0907513162da452989e5205e3954267856e826f188474f8aec81972a745588ae10f8a262c5b4898517c2294c4f28a1f20ea02d4062886081572b4c02c808f160a012c37f8aff0dfa2c24055906f100e487c2218bf718de2bb42dd854d0c3902ae54e8b050e2a1f144c28c5714a6279450f8ae101561a040eb81e10c4e02d47ec833f196502ae582871515da2b8454e86ff15fe1bf43e2898b16d239744c28c5917c2294c4f28a1f0cf602ac06585cf0c4e1924808875500560b0c3bf40cb898a2b8452989e5143e40bc06581ad221a370406784170f520d3c561841308a6219a065c0cb2392370a065c66d0a8902ae54e8ab126fa0ffa02cc08f160a012c02c8ae10dfa10fc403862116121f144c28be101562e7c05e81c481572c243e289831666261437f8aff0dfa10fc403862117c219cc0558a6f07a200441068aed04ea0dc41b593c5167e0632055c6fd087e201c3108ab115c21c4c38a8b0914a6279450f83af17c2368c6cf80f90196133c2bf4059811e012c37e843f02322bb202acb0d04220dfc1c083151ded012e5848b050f8a261462b8673011e19fc33e81cf00b2059c02a859b0c9202ac54e813715da18cc025413796121f14047898517c210fc09b8a6f15c2032c0e2c20d0ba504de1e8837101ce083413a40ab96121f144c28be120ea0ccc56984c515c22bb4319816e80ab059c02a8b09160a1f144c28c570cfe073c4c58e5d0ce6294c50f81370ef20b1c05586210c4e2bb4570804b153a077407ac2f10b2222ca025c7eb087e0894972804a81571f144c58e5d0ef204dc1638055130a315c33f81cf131a24e45f08a5313ca287c32881a114de21a458f88b905e20e340e98a9d087e0f441b880e704ea332c5704059960a2c243e2898518ae19fc0e7867d131a24e44c18b331316397452989e5143e02ac02c855b0ad213342b18fed0ca204dc163836310ca21a445c82f1071a074c1db822d153a20e49818ab1063203d41bf40ab96122c143e2898518ae19fc4c58e5d14a6279405581dd03be16543e2898b13ca287c0e240ab960a2c243e2898518ae19fc0e7867d13162da4339808f153a10fc055822503aa1284251818d06d20f3c70741d5839e10fc1128ab10b8e1f144c18b331316397452989e5143e07541d183cf07a22a1c53781db1076216418c80f511f60dfc26c822d0b3604da0eac1cf087e089455885c714a6279450f8371017a039c0ea8a6f10b223ec26c859b0b2a20ec07a8c52844b0c7c98041d5887e073c14a829d03b63acc3bd8a87079e0ab41b880e925c902ae0478a9d087e2c243e2898518ae19fc0e7867d14a6279450f8ae1099e02ac14b82a303aa076c54383cf1d5a2eac1b48ab115860c2c46d9163251a0faa055c7c5130a315c33e8ae1099e2a7421f867f039e236c3f58a5313ca287c694885910ba2d1c4738427015623c42da8fd9107606c454383cf1d5a2eac5588ac320aa0faa055c9e5143e0c2c483836907762ac2047cb0b160a023c9e589851822262c72e8b090caa1c4452989e5143e4a1473487f10c5618a41518d290156192443082ed026d07f6210862b0ff107166ce8f7c815718a43248594811f2c2c57b80ab271a023c0e286670dfa07f463a41c595ee2c2c055938d16121f144c28be1038a07f60358aec838b199c37e8697098a4b3a0d1c45528961534a494131982247ca047cb0915a62c143e2898b1952166c0558b0b271a04c4262851b131a24e44c28be115ee1c6438b86fd14a627940e287ed0ca205c441f8891034601140898a870bae2b8427484f115da199c0478dd2838b02ac585938d16121f144c28c1115ee199c37e8aed1ba6071422487f2838b073c58580ab271a2c145848ad30f8a26146088aed15ee04c4265898b1952166c262851b18b2199c38c87170dfa294c4f284e909e2089453781fd038a214454e8f03168d08960e78045150e434c0fb81ed153a01bc1da8ba11dc2054c56184f7156107f65848a6f008e08ac0e28a9d264e3b84a4a8ab0838b199c1e8818d05c610f4878413195ee199c37e84bb15d902ae0558224820f0e1454340ab95ee090c584862115da11242dd8d210bd601ac09880ab038a07f414986690cd6041a055c5bb1a421a5c32986690cd6199c0558aff0f8a470c30e41fd80da11245768575086104c62248af715da04c4569806b160a093c63a81c5055904de3e28bd10f0104c657b84490486))) (q (q (ReplayFast.packedGroup 6 0x2c1400c8af7014218cc585871121960a54318801f00f60024558822b0c42279450f824914de19541ee830101f200dc56985ff0d821f9c3d687b10c2a2a7418683a700ba25b44cd87f902d607f4209828329260184207844b0b32184c7338b471402233c45a874f1b3a0bc43bd40618ef21e043aa80f480bb25046f08f05187d00de2cd88d10eaa218445982f11c2a2122017c0a1001a007c2d2800d00322bdc32a8009003e432c18186bd156200bc01b805d153a16fc5378051074e03e413482071a5a4c8a02ec6bd047601441374037803e0f5c08a402f801a27a400f4009801a007c15f800d003e006403d802f014218c4a4a8008805f028400c800d003e2c143de83cb15ee188431990cb0b46157c5858051060209ac32a81cf1b090066006803700c2006400f825f208a04a4333805d0d2e178c050401980ea02040068b0900c22c2c01b80190c42023c053808d219607dc34f85e91f6e2a7460a8419005e2b0a046c00d16161f244c28c11011a05ac3f981f908263ab2046cc11001a2c2c3f98413015501d6006801901022c2c58487c7130a30440478061006e18843f98413011a2b8403a80ab82ea33ac3b5924b08ce2d3a03ad327063e0eec17a836b017a01d43d6866928ad023600680811616188400c8b09014e1f1c4c28c110fe6104c0308037219600bc993831f011900be03080a721962d8c318800d0102023c01b802f09ee19a40ad40a7810200345848b0b0032188470b408180c207145a8860f0c7200340a480a703f607dc15582b70f6a19a4993815b081d00de0068ab100c200dc585863316a218e40e2860f0292029c05081fb03ee1ed43348b09153a2a1c186940b264e112c0ad90da80c30034035822d003d00de00680610f5a19ac3338081003e127405081290e8a432c318896f03ee0c0c73084ef00a20994114808305ca169c01b4081801a006458487c713062ccc4c28c11001a188400c80610cce2bfc3f586531562279450f82490fde1fcc387870d082602048658ae102ea2b0c18a841d11e234a45a385b304f2085482a837a8103304431087eb001a018433387f30826317400c8aff01022c2433586690f6a2ac403680690c8e023454e816b061a056c86d840f05be112c1ad82a90b42502c23f8106811b07ec298869e810b1314495408196123474582406180c200340408085014204a4865805d03ee374a042c00d0fd6023a040c00d0fd6007c0474061801a2ac400c8621143e1dcc0408b09010a2a7471f90cb15c21f244c2898b17c230446118b6918ba30c46e98697150e073c2628211047a01842e88d310f4a31140464085801a02040428b088103003400f808101410216199800d010a2b84040802f264d02160068ab10fd6021456180ab19d61dac17e8457169d02ae3f585c70155029e5a881c5172102068658635025501d65858b090f9226145f08c112216175a017d0cb0c6a2e4439c842b171a13a45b182ab02b60cbc2074019801a057454e81db00322ac49be83a7161229bc35b850d1616072403a4019803202040ae80a7031608841d181531ad63c5407090f708b50066053818b001a057454e81db0f5a1ef4584806b02a6040407880190d2e00bc66c4081814e062c0ae83a302a635ac070845b02ba054c1d180a7031635ac07082210101054e006815d153a076c11680a70316432c2f481f702a61d1434f40e181e200648e480e1073508862dd8d6b0829054e006815d153a076c116822102a508b635b806a8443003431b86310142023a0a9c0a7031600340ae8a9d03b601bc0fb81490c8e023c2f2825e8293071439f869e8103029c040845326aa00340ae8a9d03b6062c30f80090ae6154c2c2806f060207dc01b812916120ed45629348814f0034053805d02922c24094849d0e89052605386fd001a057454e83a326fa0ed453781010f5a1ecc3da86690cd6472405d839b242e05240a9844b15861cfc9cd8b0a820300340ae8a9d03b61f0c03586fd0a463e5458540a7801a057454e81db0202374c0fb8b5121960284584806b014e1a5a080c00d02ba2a740ed83a30f5a199c0808b091e5a0284094860306a229ba080c66b0cd21ed43d987ad001a057454e83a30f864df41da806b14de040405d839b073a054c110869f038a029a110c00d02ba2a740ed83a303ee09141238b5100de04f404784850591076e00f8a8707662c220aec3a3001a05745c9822103f2007c5438b09075a0edc03581db045a2ac4537802d06b215f434b87ad051908869398371005a374a0aec00d04422c2400f84bd02ba17940504221831600343e1823f03e607ec0fc806f150e16042be83b700d629bc1108696847f062c1d18621001a08fc1b487b51ba6017439f874515fe2c2c6788b04847f1f0c016806b24ee1a7a116c00d240e076e1d1836b06e20c7c0fc81d595620eb454340a78afa132c3e183a3001a0ccc1da83b326fa29bc54381d515c213bc86584e90bd2178c31a81f70602038404782630e722e340e38475014e47241cd848519a10756262862123d107162628621001a18cc57080a123d22c220e1d0d906d20dbc1d180bd19321f220bac00d01562a74585844915fe0f944f2824917c230443f787f30dfa064438690ed0142003457081750bae1314035869f0d2e07cc0fd866902b61e52055c00d161602845848ae10f8a) (ReplayFast.packedGroup 6 0x123c56140638d820f84086804d01b607a40374041803e018c012c0a30bfe180c028801f07ba0094416830705f6142417282da804b028c301801f025201040128a9d15da00242dd90a70c2e06342a6807c8083028c094801f00822a7418f807d00da2bb42a684308083028c09491df161617fc5698b050b36140c00f804115ee1adc11b86670d2e13142ed85131cea240c046c00515850106051812923be2c2c2ff8ad3160a007c1158a1f14a61c445768009090e2b0c74d899b1282162461f402594de2ac44f28a530bfe2b4c01e8901004a073c2818333003e0104582859b0a26131457680090471009655880a30bfe2b4c53783a7003e0f7418689e514a6143c2818609007a22f4480834d0692104c046882d060e14240128496811b02f4582859b0a26131457680091a4100f628180f9074e2ccc639922d11f213fc519402585ce0b6a002c33300be03f404e822b007a009412488db182210641878e9b0fe60a942b6883f006e222c478808d000a035204ecc111ae9023601e8c111d360a9420c87f30ada0924012885d1162216444e883f1116236c18781e31102029413b403d861e00f41248091182210643f98e9b0ada31641a78023014e19cc0bb808d083230443f9862518b20c3c20c834f11b6304474d829b07e202743f981771bb603841da8ba8807b029c62c830f08320d3c60887f302ee188474d86fd017a376c01e824911b6172c04f80ab0e1e0a6c1f8814d111221d4069810f076a2bec56e8ae90cce01ac81f8c750c1902ae04f85cb0b5e05dc310856d017a008c41f887701a6043c1da8add0be241ac2f640a798b20c3c20c834f18221fcc0bb80231bb6017c01e80a70b96027c05580d3076a2c22055cc1108321fcc74d856d00be092443b883f21862bda053cc59061e10641a78c110fe605dc74d856d0046376c01e824911e2029c1da80bf142e2bcc8909482814f0c3c6088e9b0c7e1b3462c8419069e017c57b8c1108321fcc0bb8e9b0ada008c12488db061e430c860883f10ba222c43b88b1050e02ac13b409180be0ccc45180e1014e304474d871108321fcc46e8ee711b60242070c03d00be2c22048c0e102da327404881b122a622ba070c02518223a6c20c87f30ada2374773824911b60c3c41f885d006e222c45888f101220296052814c815730448f980c70299029e608841900be1fcc74d856d11ba3b9c12488db18b20c3c6ed834f076a008c0bb883f10ba216443b88b1050e172c06388f1143e3b72048c419061e0fb464e82cb214902364bb918081031acc18383c304d5017e02f800d007a092462c8c1108321fac1878e9b0fe61bf431081cb15c62ba404089cd1e060234380812715ce21d4048834b12ee028605e85c70b5e42ac04f84ef0bda034c087860c812300341d983a9076a060c5528a630d660c1c22f91af1e4600743b18fac811b30440068f03010200f420c87f315d2017c57187eb03962b94048808d0cce273460884190fe63a6c2b686fd0492236c62c830f17420d2c7ba82a5013e13c42748d290356221c3c1409180be003460884190fe62b8c57286671e062734040803d15d21fac0e585c71d3615b412488db18b20c3c478809117420d2c7ba8515006e1314277885d10b2460456388b110ea1f1c2cd8bcd050d0246006808d8752270c55240818fd6003460884190fe6072c2e3803d15d2017c5718e9b0ada1bf412489cd1e0602041d983b5030620945738ee70e322b945a388590f8a199c42888fb13160e840238ca9158e166c78540819822003478189cd0fd610643f981cb00be2b8c2e38e9b0ada1bf412488db18b20c3c5d0834b054a217442c8d29116221d4443882515ce3b9c57282870cce42dc7ba84f109d21e0c0d5405f801a017c412800d00be19cc6088e9b0c7e1d6c37e88db102e112c1f7826d0dea1eb440840758dee1bcc13687ad1bfa0faa02fcc111d361c44573403d80ea017c6088e9b0c7e00f464a8ae70e222b8a01bc2a5248a00da03acaed007b017c0068af70012304405085bb00ea17ac74d925d0e220b3401e8b0480eb017c57b8c59182201d4a188b0480eb180c5378091003d017e62c87eb00ea0204006801f0142180c537808d00be02461a88ba1039e0102046c00d0142180c537801f0d6e106411b86671ba61a5c04881cf15620e9c6ed40819822389c0408aa500ea2bb43dd87c30fd6072c3018e3b14c6208c60d82f914f502065768419011a0202048c4e90bb60242046cc111dce12045724081a08a2b9a03ac07504be14cc00f407b893643e440b407598b2106418780750a6a007c73e83a3069602f45d081cf1782208c6fa800d0492236c60887eb1d361fcc15286210ada072c831883f0be617b444586870f6e03bc11381cd04da3fd41f8407598b2304420c87eb061e1eb43d787bb003e1adc74d87f30dfa188434c81cf069e02f42f6844880c30ccc21c8a73074e295a02ed0451549010603186bd07ba0c1c30185ff17d100de33b90a2805f129c8094009801a006457b801f001200bc58280a10c66432c58580370c060f8432a805d12823a3c6ef8c3f039e0c04020932315a6081c2cd850324d50176006801915ee00bc582801f014200dc301863316161c448658295001209244b68301160a007c1158a1f00822b4c2cd806080831b040268041010612aa01bc00d005e)) (q (ReplayFast.packedGroup 6 0x298c35283f315222a94030830d065203f41ca803e86530c3456a812b15d6072c490841905d343f42d6425781fa29ec574839f04ae16b4572830f064a2a941d282e908963e82192c45f1f410c6e37f8e8a860b2ba409c800884af336c12b43038642452a154c7a9173a31cc15442ff8e4a13c403e42fb8376042a17cc8291f450bde02d88fe82170ca408542f589de14dc29d85871af643a473f42f392160532174c4e526d1065609588291f460652173c2c304bd043635c863d0e7e0432172c0ef0be10ad633491c9064906560ca88a9056a3aca171c31f0c850b7e1ea926e85b711a44bc8c648437039c10d8b9301dd0b66319861685af17cc2f78eb30c1e03ba053c7b7014d094e07383d503f2094a160c6b3077a0b02039c07326050b5633389090d39063e072818e859719a433580d8812f11e404b41d983b2107c77042c983d6007a15fc63f0fdd0ade103813501320a2c64342b38e1e1c340a6422183e642e2069c81f08b2034a0bbc7a713062ccc1d6829504423bfc0bb42ad930631cc4c58b6905530ddc2fe425799921adc12b42a58c763acc5fb8fd48493068c0a640b389f6140c12482f90166197453342498a06295c53f80f90cba3752032c503042203e41d588f91cda24bc3d38064807b092401e4037849200da083c24923010156083824900a90786124810703c10a7e08382490be90a7612485948537041c1249016833f041c124819e816b092405a429784920f8a14ac10704920d12149c10704924432146c249020e1e82143c24926b909e6083824905a9024e0838249012509d60838b3884df09242b74265820e3eaa12fc2491911093e0838278849b041c124946e848b09242114243849224fa11fc249020e0f9a11dc249020e35a211cc249020e415211bc107224108ce083824924cd08be124810711e508b608382491075089e12481071349088608382f283fb09246d041e984921c7a0edc107049234120e6c1071fb107261248fe2838b041c7be41c1820e20d20d8c1071071068e0838b408337041c1248b1e82ef041c124886482eb0924083886080e3041c124807082e3092441f416b8492217202dc24900b505a6124885882bf09245a3414d849234a20a4c10704923bda09ac249164504ae3dd8008825308bc2b9812082170e742d4839881c310d486e80fe8097012c57b404f801a10fc40f804e81a30f3c070409f8382036433481fe80b310fc16c812b06f1015e21f83d1026900b6119812900220f4402c800d005a015c21f813480af04a41198059005a00341e8810f0666143c0e587c90292005c085809f08962adc08382490ee61f244c6893913062ccc0a7850f062a3e0c1be80fb042e218448a80d100ae05c42ce40d18492041c430887101a233f456a409f801a042c20988250932125c0d382ff11560bf200bc825001a0f4421483211816116404f8f0f034e057c00b80d906d505263e4800d15ce05240068aeb0f9226146088be1001a072c1998ad50fe61fbc07b814c829309244c28c1117c2072c0a7831502162bac3f7895d083a1c5c56a8c2f00b623fc0b4409f88521482016c0e707a2180404f8cbf0292481c27585ef01de2e4c2f9802d0f660db49b68573121218842d784130f8e26146088175062a05aa0bacc1111e21fcc159405995da016430083e90876052202ccaed046604a402c416b882610a43f98ac082d32f842e8912f005e15ac26d415d887e4b948328bea80b31f0c008810f0a1e08340ae87c7130a262c5f08b6900b205ac57f405999a610fc1e8805904ea32fc1b88321064606349cb846f02d10166310805920ca2bda0b5ccd3160a0044725415d84922b844f287c3011e112458587c917f61dcc4c2898d17c2304449c87f308d64ee4153856b168e3e4c48b859c829b0924617814c82a74fb44c5414da28a43b20a4c09f25d904d640f80ff100606a4263812a825304a41d68232825b092431287c51caa2614608912f1aea1fbc3f9856b054e1f6a095c49f056a0b6204fc18d0f6e039c04f41298022060a093c7c5130a3044884411583f20f3c18386b305ea09ac131811525123ab4070835b00a204b44354115879e1acc0fc830704d60bd4903843d0e6e2e3434f866924e613b406c8050821b41040fb8eb2820f281c0068a1e82031ecc3358669033503f6573802915d103d63168f8a81e311142f884f109d243642c740d5860e0352070c6b903f20da43da8cb9031903561ed89de81a710bc3d88e4f0926200a065c3bd0d720b02055c1f90149029e89b81eb01dd029618f843f2601028e3df831f1a2500ee4d69397026a1cac34b8909007615c49d08eb32881027e27085ee813b19549424063863e46c2020c18d00f900960028cac803f0f3c5d54019803e19b4337815b004a006460490cb234e1562012c66d0cde056c3da86f10a9a469c207401f803e068c012854d0aa6469c06582fc804b08bc1e6401f865e0cb42aa83cc803308bc1264009814601040948025003e002457b86b7046e199c34c869703da07dc27484f101de01bc06f85ed00322bb2004c0a3008204a48ef8aed00822c1458587110caa028c012801f001216ec2f585ed098a19f449e894516b62ccc5dc899d1cb22b4c27084eb013a0434031830100dd027600f80a30abe00942f584eb0d820f743f387b100fa2a747338e9b0896) (q (ReplayFast.packedGroup 6 0xa45748c57182214ac5f081cf139a47c43f884d522ba343420982a3265a02f41a3865b0cb22a44143822d06e203041e88a62832b00340148ae9079e1c940fc82ff06da131456a820d28b904f6571800d15ed01c6227807111d5035e1ed80d7027905be57690cb02dd063e3e48f1d130a104c60884091d3105ee335817a8313149434e41818dfa43d478e80e921dd03860e28650819318040644007886a0c8407f80e117fe06040de83928003001c0008156830b15ac0834173859649ca0b2cd251d5901de02e807705f9058e24a8791093105760ee848a82af0bdc26d4143966a08d2095c1bb0445033e33484b50d2d031e06380cf0491048e004800d0051048640a88110ec2118208cc78d03d10076231801c82030a543e54041a3be3ec400c843f01ca04043fd872b16561cc40748b9f02320574976838f07a206a40c780410f6e4a442f8813d096a095428f819905b2059208cc0e9080a13d42de89ca822f0f447794101803210fc08c811c81cb10fc7d8832101ca040490f8eb3050624940be847f071232fa080c3211f621cac59587311ef603a403e847f22b64f1477840e58c664b940aa8ce4803303940288019023901ae0af824c8033477c42d8fb1182e01ac080804b0dfa046400c8441091a12248ff932681cb216c8ef8c17022e2c2456987c5131632a472c84c515da3a342dd863301ca2caca548596823b216c576403981ca00e2080c6670e5626b434b84f109d22fdc2cb81ab20ca0aac75940fd8c763acc31991a102c6048a064c4ef0202394205fc63b1d6618cc140812080730f6c01c40b384520b743af86f480cb01341e4805d05fa087c032806f09d614ec2bc85ea810f040c2a1405d809a0f2402e806f010e1384032821d2392050a032c267056209a202ec4eb0b3e14ea01fc02902ad00c60148ae915d6072c7344029801212040188a7b007e2b8c004802900ba2bac0328a9103ba02fc2d6881b15ce04ac5728e47127a251c5ce88c701660be453183b11bb6104c40188050a220f1c9b48aa48167002402e8aeb103600a401f80b30826200c75b80fe816700fc571802915ce00c4004805d15d601945488a7b15ca391c4a388c7017e16b418781dd10360d241d283251549019610281950192013a02ec009090200a43508ae515ce00fc571805d045e2b5202ec00900ba2a4471485ad18b600fc5718ae50cae00a43508ae70e221f0c4e68e3b0b3602cc715883d12da25ac20e841b0c5225044ab814d1eb21b5c485806680bb00a43508ae515ce00fc571871100121fac0188a7b02560ccc723831b127a2d6c4118ac712aa26745c383f51dce24b415f826d08b2104c34285ff1f46188420687b7294d00a60328a9100522bac00488210ee604ac07e8a6300ba2b941258cfb0eb616b4409805f08962c5a02ec065152200c453d80fd14c60ec401f8ae303ba00a4575800910424e444a388c71742017207ec03f15c6378c563800904622b5426a8029039600c453d80651522077432a8c9080cb00a45758009007e2b8c35286bb158e0194531823115aa072c1b084810311019600486a50d762b1c0188a7b021e269c27d806515490326014882907a610fc02c8e9d030e03fa05fc7c3060900c606480290f8603f405f8ad50062188401f8ae302560f74414855d1f3a1b0457286a1094a2b1a064c0bf039600c205fc009017e298c0958823030902fe01886210256095c0b98ac7017e3a845738009019236ac573803f06622b8a05fc03f15c61954095825702e62b1c0188621017e46b4573800908be047469980c9807e2b8c37e871110022baa05fc03f15222b8c095825702e62b1c32a80310c4208ac4e68aa5056a2b9c2cd803d127a25a445e887f120237242488e59098a13240d080bd017e03242f8814d01de06b40d141a1874e0c348a0834d034219ec14e413984ea0532018c1a515aa04ac12b8173158e0ad4573818514c600c45488503040600245758fb1098204e457283250896395c5528f3b0d110ad609589e88063095c09581a515aa1b0c563803f15c63a84573865504062bac0188ae50d421bfc6994203807e2b8c57380090caa04ac3888dab1a65069601f8ae302560ad453182031dd62b1c1748a911d42069457342e9801200fc57182b514c6080c7758ac709aa0ca4575812b1b3e24744cd8e2705d1080e101882d15cd080e1948aeb056a298c01f8ae302561c441018787158d0ca615a8a6302561e1c56387c301fa00fc0d28ae2856b0ad4548832915d61f0c07e803f15c604ac0d28ac7105237da194c2b515220f5c1948ac70d820d9c004432982560ca44f48ae6865300fc5e38ae2856b00fc57180cd056a2b1c802891f16b604ac4f48ae7065239e45754329856a04ac1ee810f0b8e18245f742b582561b0415a8aeb07ba157215acd11025624744cd89e9007e2b8c73b8ae6807f00fc12bc8230011018633582b480bb04ac2d68e9708da204201fc03f158e00242408ae500c22a9402e8b4d15ce309c575406195ca00fc563812b183629ec004806104222a44352888507061a845738ed715d502ce5728ae70d421c0442b406180121204572806115d60c341b9803f158e04ac60d82571f4602ca12bc03f158e002456a8e1d15ce1abc72d8a7506cd0186004812b18361f0c12b403f801204ac60d8a7b0f86153c80186b5029e) (ReplayFast.packedGroup 6 0x2b8c08e8aeb00621f1c4c28c110caa06b44e68ab7062a3f0c13a81fd02e504a60148ae901222b8c08e8aeb00621f1c4c28c1118ae2bb440c875b15ce02fe388915f03321fc2048c66f15da04a455b809115220c8c0f980bf02e205ce05b8ae6817f1cac05f417180522ba4575803103021f2434e898b098a13bc6548e59158d02460148ae910b602dc5758ae700620242094caed0cde006c0148ae9065a3dfc14588670bce1d9c27c841302fe4a4c87a8171025213c40b9869d1522073c0f6812b1dc236bc55240bf817e07cca2084f120b105ce80a84f10d3a07cc1b282e480cf1f1c4c28c571b92262c72e89571c8e1bfc8bf86d70ef63674297806682e34f7c0d541658db21b6c331856105e614fa09dc57b0801046e01881a481971154228409181222fe204ec2ad0f95021e18383cf092d021605e8c5280ff03b49274077980e10cc0cb8b2680eb00a45748031008a1f244c28c11029e01d46e2802915d200c40228ad50f9226145f08075037e174a03ac1b7008b0eec18f803100522ba47bd804514c6032c29492ed043607cc03984130c0203bc03f404580522ba40188a7b00ea2b1c0228077039e2eec103808680ff305431084f11e9501de022802915d200c43e4898d18a2261460883bb063e0da49bf8413017a1fcc325811a80eb00a457480310f92261460883bb063e01d41b4937f2606104c27587f10fe61bf4310807700f2062437e8ae30c7e1c442a5944f15cd01de0148ae900621f244c28c1107762eac55b8d752606156c4c18087035a1bf4018802915d2273410381c70d3a2b8c38e8eab0caa05340b4850504ea49d40d8407580522ba401887c9130a304408783bb00ea018c20992070fe613ac31085f10f5e0bec0774075813a0d9408783bb063e3dec03c80750a4a01cc0fd84dd00ee116c032923b244e01fc726839680ef141c61e407589c203bc0e7802915d2043c0188ae303fe09441588ae50cda01942838ece80cb0eec18f845b092a120c0c9807f02560e5a018c06500522ba43f5807514f60edc1d68a63154a021457180cb00622b9c03b801715d901de0428ae300ca01d40148ae914f60edc1d68aa501962b541d187eb03961f144c28c5717c2039c03b8cef0cea133c608871b0e3a260c4e68ab71aea0534127814f0431039e20981268197298c073852927ba02760dd808781462bb2042c02915d201d453d83b714c601941d180850826481c0938ad5007e039c27889851726304407785dc810b01940148ae900ea29ec1d68aa5063e0edc53183a30fd60dac32180bd15aa04ec650803e80eb00a403283a315d21fac03a8ad50396021c57181f9013a2a941d78a6302e600fc4c28be118221fcc3f784130dfa4a24042869c813b01940438ae303f200a457480750fd6072c0b24087805201d457487c5130a30443f581cb0fde1c44573802900ea2b5457487c5130a30445f08c570fd6072c03283a30fe6104c03b84d5158e004453183af013a2a9203bc5d10bae02f452d85cc80eb08ac014806507462ba44e68087158e01dc55283af14c6094c9b680e715c62adc3e2898518ae304446d80cb15ce0c1c0b886fd0c7e01d43f9841326ee0b7c81387b50f6e06341848fbb0be2152c100818705422bb203ac6fd26da2adc18a87ed15da20943ad80751b1e1e7a0b8c0e70fde1fc4310841326ee045c3db81cf252a17c2065c7c5130a30446ba898b1cba166c3888e6912ba41fc4248629058e097a03bc087158e0194115802915d2273418f80cb15ce1f144c2898b1822397403b8ab700fa35d44ae855b02d622e40b88ae305fe3abc57241718b361c4483f8849058e0bc2065c0cb00ca0b045718087158e00a457487c5130a315c1d1831f0caa3604608837304560ccc4e6810f26da43c41dc8ab70826235c6ba87f10e3a05c2065c09d00c9021e032802915d2004453183af154a021c573809d8b162bb2043c02915d201940088a63075e2a9418f807d0ab6032c571850f0b8e273403b8ab70f8a1c4473489850c56315c608895d0fe205a420988fb1d5a073c6b2407780ca0e8c0148ae91dda2eac57181cf013901961d1802915d22a441d983a9076a29ec531819d00522a945488ae9036a143c3008039010e01dc573805d0d722b8c0e287110f8a441c942898503be090a02ec6010072021c03b804d00ca01742de84ac80ef180435f8076810f069c04341b580522ba455287c5130a001455b81b515ce2bb419384530f7e209461a8ea7242506d6193845300522ba4563914915da2b943df81b51d4e351417e421f8cfe0d043f84205956e0014101c985007d067656a87eb039600a45748cab00522ba44cd87f3068632c46d141998caa00a45748413139a080c54887c5250a26144c58983039e30446ce8b330332067402aca6300522ba41128aa5075e007c53d8f3b00a906660e784130332045c56a42038caa00a45748d9b00522ba432a841f084227341a087c7130a262c72e8d9d04062124121420398ae0e3412f8d8104850716329865515c61ae41e041a580521f1c574419980522ba43e2898503322b1c0168413039e0c7c9f041a180522ba43e389850e22315c608852b0342170c54841a1854600a457487c7130a0664563871118ae30442958be106e62734199802d14c615dc07a814d048a0c5458c8679046e03042ea41998e22))))) (q (q (q (ReplayFast.packedGroup 6 0x65453d8177140901260058aeb00522ba401880450f9226146088c57154a001c57289cd009e2b9c02a8ab7062a02fc571866700f61bf402485af0f6e01c44788ad50396197c073812d19fa395428780bd098a479c1b54049939a002c575802915d200c402287c9130a30440278ae700aa2adc4ae8d75000e2b9462b80bf15c601ec38b815f10a21bf43338aa513062bb44c689391666262c6118be10f7206340428ad50396039c024869d0d32131427185d70d9602f494440498dfa199c55b831515ce00a457481cf121207e40678a7b0d96084411e8bbb0a1e0dfc3bb8111009102160c6800715ca199c0058aeb00522ba401880450f92262c6118aa509d2022416a869d0aa2152c0e7835506ba0d640fc846100de17c453d818704223d5c11e407b8cce1fbc4968621005601c4238818d09d217c41ae80e921ea1a7202cc19922bd01560058aeb00522ba401880450f92260c599898518ae2a940038ae5085201647318ae30caa30fc03b81cf15aa045c02a4077806200a45748711187e068413e4059800e2b94038805880eb073c61f8ae280e300ac07740598b5e10a4190800b15d600a45748031008a1f244c689391316308c55289cd15aa072c67e80bd06de0dac0e783d1079e298c53d8577042208f45dd82ed05de044c070404f809e2bb202bc42906420dbc1b583cf03fd013e0038ae50eb64bf2022caed00162bac08d89851822315c18f8373000e2b94125845f18e21efc03b80f3156e35d44ae804f005601147a482ff00f22b8c4f88fb6809f2bac08d898318e626146088be1006200a457489cd15aa072c89880f71b76357c70884a302ad002e576843f000e2b940148ae910b648bc40f8ad501fe18840058ba30f8a059c0c58ae30dfa26145cf8c571aba2a9426b84cf172e19540e7916306e2089c1e78a7a800f00a457486cd0666273402b8ae30f8a26144c18c5718222ccc0038aeb00620afc4408dcb02fe05c40e5862b0826073c08b8245044a3cec552831505c20dfc0d78084800f00a4574805715c6195c366843f000e02940e781091b361bf46748aec800f10fc0148ae900ae2b8c3e2898316661b344e68aa5000e04240e78aed245e207c02788031d66084c28882af1e760e8c1e7817d14f62adc07e81d3062a16dc2dc812106f9001e0148ae900ae2b8c32b86cd000e2adc18a8aed1f861cec0a7405780ae2a94576805915d602945cf881f0522104202cc057154a2bb405182070236262c5b48b4315ce045403a405780e22bac0458ab7062a10fc0148ae915da48bc40f83d90522200c22286410f8a1d040c5818713064a2402c8b3300f6015c1d1844b16b2298a045c07115d6022c1c340718ce600a45748333139a00c408d89851316260c6088b3302e201c41158eed156e0c546ba809105c205ac44f81e7010a199413982150371021618a818080e300a457480310236260c599898506e629ec0388ac7005a3cec0758035010903ae3d48d54810b0dcc0148ae900e22b1c016811b130631cc4c280eb12ee046c4c58b69139a0c6408c407194f6046c4c18c7313162da44c28031010a05940b980710f4e0c5455b81890ce101c6014811b13062ba40188171166626146088373139a0b840c08ab70312298c79d8b59059e01c20c4c429064200c43f5802915d20f449b6836b15aa072c6e341819aea024413c417380522ba401881710236261460889cd0f52053c2db85b904ea07040b9936d156e35d4048814c82e7046c4c18b3300620dcc79d82cf033505965998373062e0824332885f06fe23c41398180810b29ec08d89831666261401883730666073c0428173041206cc1bf88f102ca060679d814f26da2ada0b9c02915d200c40bf8673139a05cc0f28275113105fe38782a31e3902161b9802915d20c2c18a8ab7085242e41b78a631e7602120b9d143023505c6314870d1c0d0596014811b15d2281453d4121838208e2048c70f08363c72003c82b1c9e305c003405f95da00a4574809115d600c43e4898512ae304401587af15ca273402f8ab702ca2b9c412812082cb35d40fe895d109a1c040ba875304e2059202fc02b15ca1ebc3db809115d62bb402f802915d200c43e4898d18a22614608845900ee0c0c9b6842921fa2a940de8a6306de209405e8ae72282192c426405f80522ba401887c9130a255c60889cd1522017c7818ab708b243f440c88250e9e2b9c426870111ba063c136816481232bb40148ae90b5e00ac572803f1306305c40f8091156e05c457181090cae03f40e7949d154a02945484171825217842ec85df05ad04a640f926281231edc0488e4e81fb2b940148ae9156e0c5489340918c7a03f2015caed10b600a45748aeb00621f24575802915d22bb401581290b5e05c4571865501223f0c55b831508be2a920b8caeb15da00ac22c8ab708be05c2094caed005604a45718b7702e2116455b4171954a260c5998985006200a45748aed0056112c02f83151522502c1be832303e629ec89b8f3a8253260c5998985006200a45748aed0056112c337865501222adc02f8a91064650145528315140a0df453d8f3b03d644da048caed08b200ae57681290f6200a4574809115c6047457580310f8e262c5b4898518ae006c4e687bf154a05c47bf874f0eb600ac1698ae713e20ada0b8c1290f7e2a940148ae90122) (ReplayFast.packedGroup 6 0x6a406b41438cd23b6a09dc66b1aad04ce33484e90d2d04b6089812c825f138c03a412d81e601ba093c803100203cc5fb41258c023132060c0c1004d000e188800282471e9c15441218a060a6a018c669006101a60348bec800f1874003411f8c32001a08ec631000d046e31a8006822718e400341118c26001a084c155000d04060ac800681ff184400340fd8c66001a07bc549000d03ce31b800681e3154c00340eb8aaa001a073c54d000d038620a80068007000c14b40c781ba13f205cc6b30171008e01180c6804f009c14940d3804e0992045c7c5011500c60c680308073180401c403b8cce00ea067c6b9111903261e78200812726f404940c5a6fa002205fc617000d02de30f800681470324277860108f23cdc3a2408f8246023a025c123009502860918f4a813b048c9d5409b82464e8a04cc1230c0d024e09189dc8123048c556408b82462c1a043c1230c1902160918a9880f7048c535407782461f0203ac1230d9501c628282d305a21d62035c5030139019e33484b70d39017e3b182fc80bb180417a405980120036006800680ab06f415e40298b7600a2027c15b000d011e2928046801300245844049839e4162023c5f101e213c434a9440807f14943468f72806319ac3d682cb23920efc0a1402b8f4a19e4659402980be03ba00cc807082642aa005c3130361001e003800b15d62bb440f80d321f9001e0058aeb000e00ac57180310a1e00a456a801915ca00fc4c58e5d182e2b9c2cd8751024900a60148ae90f8a00ac571803109aa00a45748655156e001c54889cd130a315c5cc81df03ae011c4278851039a072472a40478caa261462b8b9903ba262c6548c5917c213540248047076a514469f829e809319544c28c571732075c0ef8d0d131632a45f084d50a36145c2b385010476031c313829f0ba9011626a86550f8a166c6d39107130a262c0ee81df03ae32a40f0851b033e072493640378f8a262c5b480c5012500c60038a91156e0c3c0158ae30caa00c40a780291f862ba2018c03115ca002c08e8aea80632b1c0148ae900562b8c0038a910062171c1018c5712ae00dc1d483b3076a2a9453d8a6300ba1afc5738751048207446a640378caa00a4574800b15d6001c5488c1715ce1d44033403180562b8c32a802915d2001c5488ab7061e00c2015c02b00162bac576881f025200dc572872b176e2fdc5bd857d05a900de0148ae9000e2a4455b830f0cba00c60a78fc28057002c5758aed103e0a94094400b800e2a44102800b15d9007e3798d8f0f39002e005802900622ba40038a91139a1f244c18b33003e00ac2dc85b70bee04d4916402b800e2a44005801f061a00a4574803115ce1f244c2845912ee02dc572401f95ce209408f8aa4801700a45748007152200c43e3898517c230440058ad50fd6072c00f89cd01ee23740a78be111e2174c330865f018d007e09b87f28017001c548802b0e9e2bb4005830d20ba2a92005c007152200a457480310f8e2614608800b045600ac7818c59139a237400f9051182a1fc41a486210c521c4401b816915c62c6443a80a0803f001c548802915d200c43e38985182223747818755139a007c38b806a803f001c548802915d200c43e3898518222374115801f1316397462c89cd1c0e0114310862915c6097c3338849158e1ae4277809716c21a6a022c03100522ba43e3898518ae0162015c00b0456007c0148ae9000e2a4401887c713062ccc4c58b691cba2614608804500922374781802a80931664846402b805600c44e6816904be0b0c3c982c50d4e1e9c32f8aed06f606c45528099064e1efc7a440458ef6421437e8711158e2b8c33383a0803f00a45748007152200c43e3898b16d239744c28c11139a2b945a1875102e24fcc46e8f0305cd002e0148ae9000e2a4401887c7131639744c2895718220f944e68a7b008a082c107800b15ca1d440b88701050a211c781816b025d002e1f28a7b00162a940158aed003e270a022c3e514f6002c552832700522ba401887c713162da45a18ae5005601c4022928b15c631043df8aec808b2a94229874f15da1efc409801f8f7e0c9c0998223147a3ac41e282da801700a45748007152200c43e389831666262c5b4898518b2273418693690422076c0ec837b06fe2b94571802b0cce052477d8b0d0cbe171411986fd0e2e05a40d88099013613a412e400780522ba40058aeb006201143e48983009e0f9402a8ae700ee4db40038a7b154a298c0148ae9139a3cec03d81490201001e03b805515ce013c02487b100162bac0148ae900621f244c28c57000e2b9417f8075003d01ee5998b5907021e9c18b83190552085c0f4407780aa2b9c02783e500162bac0148ae9006201143e489831666261462b8aa5139a2b5403b8ae31dda29ec108818902023cec0a4838080ab013c0038ae50f1e2bb2027caed009e01145528ab7062a00a4574800b15d600c43e48985182235d45f08007139a015456a81cb029e049c6cf87ef225e106c0c24055809e2b9c4128045154a2adc18a80490f621eb40058aeb00522ba401887c913062ccc0038ae5005601549768a631e762d641bf844b0422021c53d40558eb610f4903843b1696265c09d835e809f01145528ab7001601243d88aeb00522ba401887c9130a304462b800715ca273405f8ae315da)) (q (ReplayFast.packedGroup 6 0xeb43e3898b18462da40158ae1009619549b482110dfa2c3457f88070e9e1dd431080f3025208f40c681cf0cf6070a015caf71562006454383ad0f8e262c5b48b05002619549b48aff01ca28145614019802610fc01587c5130a2f8400c8ae1079e10fc310812d022603cc0fa80c906d202f40c685d7235200b40a0402b887e03f400cc8070dfa012a009c0190056004c993810500e9004e0158019153a00dc3e28983007203fc5618013019e04b4106807b0e422bfa009c01900562a74582803715c21f144c28be118b2262c72e8b69007203fc26f8ac313ca29bc00983b5019a37b47a08aff0d263fe485880df05462d0c0a681af039900e6041809a806f040404d818b008d00ae5828ab1010a00ac57f8039006e00ac57f80851562006454e8b0513ca08ac1ed804115c21f244c2898b17c239745b486930f1a2d0c77d820700862b4c06786b9009a04b41338269039e0bac6b98ee08087166c84287031f6604fc459825f039a3702020c02b0032011c04d403982322a1a01bc02b15fe2ac454e8b0514de34244c58b691c962a745378d0913162da472e898518b22f840158ab1003219cc58289e5045600dc57084d1019a122c15186931df6037c0f18899113e07346e0816a806f08ac54e8a6f1a12262c5b48e5d130a31640158aff010a2ac400c8b0513ca03f40238ad30b361a4c3c680b1210a04fc38186fd04be487c69f8ac2805700640158069264d00ae0158019153a2ac4186808507b61f244c2898b18b232a401980cf00920442019c72b024e01a40c58667160a2b4c201859b0086019a015c01915622a745378d09130a2f8462c803302022b8200ccb0515ee010401b801902a64c9a00ccb0515ee00ac570803700322a744f2803915a60134106804b0dfa01143108153078a049c403847b011219b433791c923a901163e2898518ae372432a8be11f1a41d44c58b69205e3954267826e80732794022402b960a2bdc0208019006e03f401481530071006657b8b0500822a745378d09130a2f8400c8ae118b20ed401b8b0515ee27940a984df016900665828af700822a7453783b5006e048c26f80fd005200ac02586fd100e00642758bf6805703f4043802a806f2c1457b8037008305ec57f403795ee02740208ae1160a2a74558830d13ca00da020c10d005203f401cd327008200e40928182813b2bdc54e809d130a31645588a6f015a2a1c993815d021a2b8205ac04b019a067c89640ad953a2c1457b809d130a31640428a6f01962b0c69f898316662ac418689e500960a3405a40838e56199c034812700f604b408987fd04b20c04a4093a119b20384056407b8e56049c034866720ca2fdc220847b01ce3eec940817d010501262098bf7069213b402440698e5601ec09680f300d1044609690648087010c12d83530a35041607e8029243e047c39f410181fa062c8328bf709e2039c1ab407580ea03fe4d1832703120424080873f243e04b408880ff04f609fc17e804f0a0e050a03ac42f13460c9c0c4810913521cfc03a84a88027054c33383c3020a1ae44d681f7025a004a082c72b024e199c028806781124194096811301e609640fb93a109e6019c056c6f3232e191405b408997ee1104246815b01ce0254484826080670334268848b082600ca01dc12d007602240fd80ad025e0632034c667020a03c40344033a0ca073c310803320b1004e00990648317199c39583a100810626229915483072fdc9724153885e114c4d1832710ce249408480e1031201ba091c9a320ce0c9c4d18453085e219c49280ef1d664b942f8804109c2054208cc1530f99043607e807a8197032c03dc42f00f64b940c180e0819710bc08980f3165601bc14183012902043203dc42f100e4b9403d80eb01e21ba419780cb22a900ae014817f0bd5008e011802b069900d632e898511e2262c5b489830246458c01a8118831303cc04841878626009c58d8680830b315c5f088f116362e620c1c10908f9002e188800a8303075c710417f859a02fa003c0e7000e055e0ab810103e1047e084811e821722cc7d940a78f5e03bc053821d021505f63db87af043a33720bdc6ff0095020e07880be8037006c0418565051d05de13082630d7e01420b9c18d23b601e20b2c7b50cde19b435641638f6e476c077415b81ce1be20abc10902522f2c027412981d619b4379410d821a052c082410d8f6a19b4027840e820b0a0c96080cb022250aa06fc62320e6175a062c04d0d7e47fc15c826a8153315c608821e812f1d140d4842d02c5017e4128307235e3c8c02f409181ce02fa009c4430025021600680c480f70424003405d8766060a023c05900f605ec0ab810d012e011c1d0873f01be12840b384ef0d721a6c0e786fd161e02f402e87eb02522a746a987c9130a263462c895718a20d3401087a7061e0c4418981b111c6109414c8aff0d261b6203dc05d02ae043435c84ef008e2c3c03d81291a162a7203dc157021a04a4004404782ae043404b847900ba05ec3d687b50cd2011c06f80a90e7e2004403815b020a021403d83a7012211ec8ea41058746041423d839a82b7055c086817b012e19a406f873f100e104c35c84ef0d3e073c23c8047017a01646a98159801a2a720abc00d011d017635c804d00b905560f7824e829f137471f9210829309cc10581b881af) (ReplayFast.packedGroup 6 0xc1c27585f1006e0d940bb821d006601e201bc003014e0c7c03e811d09d617c40b9803381ee02fa013c219063a009a018c00301c207ac057402f80060094016400b801a002a015c03b0489002e020801d1586002c0158003022a2a1c5588211062a27943e3940b1306113459983fd01f608fc502402b8006002c08a8a870ee62b0c339801f00062b841dd831f13ca008c3e38c151c0e26144c589830826107420d8be100c60da43ec80bd039e175c67e856b005e1e940a681070292093a009c0030072000c0398745063e004c07386f3097e07c42be80bf0f5e3a9a012c00307761ac418f8031029d007e00183bb063e00a47bd874500e613c408e85f101421494728401380da199c87a80e71f75002e0208af7000a004c4f28ac31562195418a87c71b2e26144c18a0515c2315c60888db11e22ccc543803b0b5e16e42db8043042a09d40d88899115e38345cb8dcb187e1bf431f871b160a002c0a684130fe605b413b401395ee2b0c32a87c7130a262c4c18c571822321401d8013041a2b8410c8dd1276e32f418e814d004e242c0aa8f5d0a821414258401380060c7c3e389850776483457f8f7b003a265c009920700fa4c0c03782e302ca4f14015401380520474048400b80060f3c0b2800b0f62119403e80e71211002e00183cf02ca0c1c3dc8f4f031a02cc0758909022e05da003c003063e0eec005800715ed002e001831f20da3d2403c93dc800f000c9068afe800b0ccc001c00d003a00340048a9d00060ed45378005000601740428013004a000c042805d000a004c00380990746002c39186670d660c1c229801f03e2040c0d383f7028a091c34c40078006021402e80050026001c012c04115c2008c1068aff006e19744498dd1133624643f983430ba5001e02e80d50d660c1c4f3804d019e199c3918007043a02540124007800e0372012c15b121201bc07591c901ad004e025800b8082009456140058006021400987c5130a2bdc0208655000a02a4561803d0015000e0068002800f13b427191a709ee01140848f07009d000e0048007000619cc570804113ca008c54e8c490f922b0c4c28be1182204c401987f3054e104c09b804915fe08344bb40498ee61b34083856b0ba216bc023c019016e03ac078832f0815001e004804700061f244c2898b18222da402089e5153a2a1c9938f03000e2bfc0b88ce102ea0acc0a6841f1e39001e4f286670e46394456981210052001c5584047953a01040018049008e014403b805b09d20cbc02c86b30e46310409d80ee80b7012402880030d66037402cc7c913162da40498aff15a62ac432e850300d61e3435585b90b6e08540e0819a80a3000c02486b309de028c06e80930f9226144c18b3314de2bfc558865d01f20c341bf88f105c216e409a404980061acc0238327009213bc06381f702dd0126025804908a60f0c18386b300a2021c1348927010206ec02a80ef00b21a3427884e9234e02e40a8840c80b31acc2f78f370e8a42b48ea869680970c9c22983c30d66025c09d813301de472406d91d501761a5c0a884f10171012635986670e46037409d813309e202e40a884f6808f1f1c0468984808b114c70040038006016201ec029000d0006000860a80670004235402380021122005c0010321000e006800315ed001e003801909ed000e0068001011e000400980410caa1f1c4c28c571822321401d8a9d000a2b0c7818045029a000c0c8867f0fe2075c011400382d6259c0a681690f8e260c4c58b69130a316432a87730b8e1b3400585af006609d400c8007000613dc01e8ab0801723c4038800a808b1c6c3148e06800f04743938006808717e4755403b8e3a1fc4151867e80470cec13a88f08027004c006801d8002023a00ac00d0081004e02c8023027a00540098158802b000400a801d151e2b7c02e8883004a2ad200ec01500862a4c02e83b50d7e0c1c532803b15ee209400e805e8087003400a8159008200dc32a820d1f8500de3128339066a317c9a54015802a008e0068ae0802b04f40ac800d0f9226145f08c1118b201048618037287a008c00a40378f9226143d387a9006d01060008b0a80471e9432d865901ea008a01dc30707b6031201bcc5717c2304423988f1218647cc0c340338b6e16e402d814d11fe068c26c8180803304244cb81568027006432a87c5130a315c64280130b62430200cc00127fe2b440b08655030a261404540158f96261423980138f8a261460890c318ae17249db814d039a3f0c1898027292e3882000c0011056004a000c00100b1004e093873d18aa04b46674001801a2c14009843f003219cc01b8ae100662a1c3e2898513162f8472e8b6900762e7c05280bd03f604b48328807002a2bfc349873f16ce128c8a4828501be12bc0b3800101a500ee5828033150e1f144c58b690032004c21f8ab126d22bfc034803b20c900e61e881a901c6051a019c03715c20064009843f160a279411580ab1c5e034477683cf156206345698ac309421f144c589831cba32a45b4803315fe1a4c32e878d1df6093c08540378032111c0094019802610fc5828af700322e7c05e803715c21f144c28be100961bf440386211b4500de05281cf07762e7c21f82e301d2488457f816516564b9475983f9055600ae158814b00c900665828af7002610fc5588019150e))) (q (q (ReplayFast.packedGroup 4 0xc84001401b8852000a00bc1fb0005004e1e780028023000c00580e11cc5002e0018019051611f433790150e4e056a000c00d003a000c000800708520c8415d802f07a237ac1b5822100da0da404f80e10f7201dc001822101c20f44190842906d60aec6f5806d06d2027c06c84e701ee130c022801b0a150006006801d0006001c00b80410006001c00b936d0016000c002800726da10a41f2802d0f8a261462b8c11190a493c00c8001057e3f04008913a8017002c3e24011a5ee12440bc802a801726145f083fa800f003400e80410016001c0ea8003000e0454008802d0f8a26144c58c5718222da45698c8515862ac457b85031aea0c5432a86ab1f8600ec6c082150271004621b800a800f000c00583a300222a1c1db8a6f0f8a2614003801f004a0184106802315c2014c04c8013203e030a003cac3150e1f144c28c111aea260c5f08c5700160edc5378af7000e1954327820d15c24b3c0138fc2800f000c6088029000e0b8c29487ad0826481c9e287f10dfa056c0004011800604541b9800b07462bdc56186550f8a26144c18c5717c230446ba803b002200dc537820d00462b8496782190182368a008c003000a2794115810f00220ee456988d51b02057a01bc003063e029c03e811d006e05fc050403780060c7c03e811d014e) (ReplayFast.packedGroup 3 0x10a001c0030062001c00080230036004c01e80ed004900c60018007110600c47e0863f000e0f943e2913b130a315c6088c85057e18bc31680328063000c00e80070002004c00d8031008d00ce002803b15ed00be22a82890095000e00980070036000c011804d007200bc028811d006500be01b804e802f047408d802f002e01ba029c02300521ee2001c163000501460b98002807f00fc001404f80ae000a026c2c90005012e18180028093018c0014043844a000a020c525000500f66058002807301f40014037a916000a002c005048900be4a18002805b3bb4001402b9756000a013c3bb000500961b580028047)) (q (ReplayFast.packedGroup 2 0x64008924f00ed002e001800715c200a400f807700a600fc02080170be10016003802f00360004021802708a6493c095800f072d000e00a800d000e002c001800100263de457b87cb130a315c6428c111f8218fc00383e51c0e44ec01d849102f20012005c01d000e002c070801b008d004e00d8045278a) (q (ReplayFast.packedGroup 1 0x114c9278045000a003c6608054801700743e3898d18a2000400585c7002200840098aff1562083401a4013800e006c000807f00910046003801b0006) (ReplayFast.packedGroup 0 0x34004800d0016000c00383a30002006c016802b1ef2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447202 : (runProg 6 (evenMask 217) (s2447202,get4 s2447202 0) p2447202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h47 h48 h51 h52 h58 h59 h61 h64 h96 h107 h112 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447202 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3205 u122 122) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z3956,Z895,Z895⟩,Z1465,Z2264⟩,⟨⟨(R u71 Z312 71),Z3434,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R u96 Z1621 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨(R u96 Z1200 96),Z4162,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u51 Z1749 51),Z2755⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1347 u59 59),(R u70 Z1951 70),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3295,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,(R Z3978 u63 63),Z935,Z935⟩,Z1500,Z2329⟩,⟨⟨(R u1 Z379 1),Z3506,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R u51 Z2606 51)⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,(R u121 Z1249 121),Z1833,Z2778⟩,⟨⟨(R u48 Z752 48),Z3879,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1374,Z2040,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),Z4002,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1522 96),(R Z2377 u112 112)⟩,⟨⟨Z425,Z3566,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4088,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),Z2693⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,Z1280,(R (R (R Z1876 u5 5) u39 39) u45 45),Z2797⟩,⟨⟨(R u65 Z828 65),Z3911,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1405,(R u121 Z2107 121),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4021,Z998,Z998⟩,(R u96 Z1569 96),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨(R u71 Z1152 71),(R Z4122 u63 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1721,Z2727⟩,⟨⟨(R Z630 u69 69),Z3820,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1307,(R u6 Z1914 6),Z2840⟩,⟨⟨Z866,Z3935,Z866,Z866⟩,Z1421,Z2150,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3242,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,(R Z3962 u45 45),Z900,Z900⟩,(R Z1476 u125 125),(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4048,Z1045,Z1045⟩,(R u96 Z1626 96),Z2571⟩,⟨⟨(R Z524 u107 107),Z3658,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1212,(R Z4166 u63 63),Z1212,Z1212⟩,(R (R Z1796 u107 107) u115 115),Z2759⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1359,(R u71 Z1994 71),Z2895⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z3303 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u115 115),Z3984,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1508 96),(R u48 Z2343 48)⟩,⟨⟨(R u65 Z396 65),Z3515,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z562,Z3719,Z562,Z562⟩,(R u121 Z1257 121),Z1840,Z2783⟩,⟨⟨(R u96 Z777 96),Z3898,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1379,(R Z2061 u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨Z981,Z4008,Z981,Z981⟩,Z1532,(R u48 (R u47 Z2437 47) 48)⟩,⟨⟨Z433,Z3572,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,(R Z2697 u115 115)⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,(R Z1291 u58 58),Z1883,Z2803⟩,⟨⟨(R u65 Z835 65),Z3917,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1409,Z2122,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,Z1573,(R u121 Z2522 121)⟩,⟨⟨Z466,Z3606,Z466,Z466⟩,⟨Z1158,(R Z4137 u45 45),Z1158,Z1158⟩,Z1727,Z2736⟩,⟨⟨(R u6 Z635 6),Z3826,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1317 u122 122),(R u6 Z1923 6),(R Z2853 u115 115)⟩,⟨⟨Z872,Z3940,Z872,Z872⟩,Z1433,Z2161,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3258 u111 111) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z907 51),Z3970,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1480 u125 125),Z2309⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4054 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u96 Z1632 96),Z2580⟩,⟨⟨Z532,Z3668,Z532,Z532⟩,(R u57 Z1225 57),Z1800,Z2764⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1366,(R Z2005 u111 111),Z2900⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z954,Z3988,Z954,Z954⟩,Z1512,Z2360⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),(R Z4076 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1661,Z2685⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,Z1263,Z1846,Z2787⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1389,(R u57 (R u43 Z2067 43) 57),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z189,Z3352,Z189,Z189⟩,⟨Z986,Z4012,Z986,Z986⟩,(R (R (R Z1559 u15 15) u32 32) u63 63),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z442,Z3578,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1704,Z2707⟩,⟨⟨Z612,Z3791,Z612,Z612⟩,(R Z1295 u58 58),Z1890,(R u51 Z2807 51)⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,(R u96 Z1413 96),(R (R Z2138 u44 44) u58 58),Z3084⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z3412,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,Z1579,(R Z2537 u115 115)⟩,⟨⟨Z473,Z3620,Z473,Z473⟩,⟨(R Z1184 u32 32),Z4149,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1736,Z2745⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1321 u122 122),(R u70 Z1938 70),(R Z2858 u115 115)⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,(R Z1453 u61 61),(R Z2168 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3263 u111 111) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3974,Z919,Z919⟩,Z1488,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z368,Z3488,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1636 96),(R Z2589 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3707,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1232 57),(R (R Z1824 u44 44) u52 52),Z2768⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1370,(R u48 Z2025 48),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z965,Z3994,Z965,Z965⟩,Z1517,Z2365⟩,⟨⟨(R u65 Z412 65),Z3550,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1676 65),Z2689⟩,⟨⟨Z571,Z3762,Z571,Z571⟩,Z1272,Z1850,Z2792⟩,⟨⟨Z814,Z3907,Z814,Z814⟩,(R Z1396 u32 32),(R u57 (R u43 Z2080 43) 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4016,Z992,Z992⟩,(R u96 Z1564 96),(R u57 Z2496 57)⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1715,(R Z2722 u61 61)⟩,⟨⟨Z622,Z3805,Z622,Z622⟩,Z1300,(R Z1901 u69 69),(R (R Z2830 u39 39) u63 63)⟩,⟨⟨Z856,Z3931,Z856,Z856⟩,Z1417,Z2144,Z3095⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4037,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1616 96),Z2551⟩,⟨⟨(R u43 Z484 43),Z3633,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,Z1744,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3837,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1339,(R u70 Z1946 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z886,Z3950,Z886,Z886⟩,Z1457,(R u43 Z2185 43),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z3957,Z896,Z896⟩,Z1466,Z2265⟩,⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,(R u96 Z1622 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z506,Z3653,Z506,Z506⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,(R u51 (R u43 Z1754 43) 51),Z2756⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1348 u59 59),Z1952,Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3297 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u115 115),Z3980,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1502 u32 32),(R u48 Z2340 48)⟩,⟨⟨(R u1 Z383 1),Z3510,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u51 Z2613 51)⟩,⟨⟨Z557,Z3715,Z557,Z557⟩,(R u121 Z1251 121),Z1836,Z2780⟩,⟨⟨(R (R Z760 u15 15) u32 32),Z3881,(R (R Z760 u15 15) u32 32),(R (R Z760 u15 15) u32 32)⟩,Z1375,Z2043,Z2911⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,⟨(R Z977 u52 52),Z4005,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1523 96),(R Z2378 u112 112)⟩,⟨⟨Z427,Z3568,Z427,Z427⟩,⟨(R u7 Z1116 7),(R Z4089 u63 63),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,(R Z2694 u115 115)⟩,⟨⟨Z577,Z3780,Z577,Z577⟩,Z1281,Z1879,Z2800⟩,⟨⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1406 96),(R u121 Z2109 121),Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,(R Z4023 u45 45),Z999,Z999⟩,(R u96 Z1570 96),(R u57 Z2505 57)⟩,⟨⟨Z459,Z3601,Z459,Z459⟩,⟨(R u71 Z1153 71),(R Z4133 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1722,Z2729⟩,⟨⟨(R Z631 u69 69),Z3821,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1309,(R u6 Z1918 6),Z2841⟩,⟨⟨Z868,Z3936,Z868,Z868⟩,Z1425,Z2154,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z902 51),Z3965,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1477 u125 125),(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,(R u96 Z1627 96),Z2573⟩,⟨⟨(R Z525 u107 107),Z3661,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1216,(R Z4167 u63 63),Z1216,Z1216⟩,(R (R Z1797 u107 107) u115 115),Z2760⟩,⟨⟨(R u70 Z677 70),Z3862,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1360,(R u71 Z1997 71),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z3305 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3985,Z951,Z951⟩,(R u96 Z1509 96),(R u48 Z2345 48)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z563,Z3721,Z563,Z563⟩,(R u121 Z1258 121),Z1841,Z2784⟩,⟨⟨(R Z787 u112 112),Z3900,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1383,(R Z2062 u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3339,Z164,Z164⟩,⟨Z982,Z4009,Z982,Z982⟩,Z1534,(R u48 (R u47 Z2439 47) 48)⟩,⟨⟨Z434,Z3574,Z434,Z434⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1698,(R Z2698 u115 115)⟩,⟨⟨Z586,Z3786,Z586,Z586⟩,(R Z1292 u58 58),Z1884,Z2804⟩,⟨⟨(R u65 Z837 65),Z3918,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1410,Z2124,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1575,(R u121 Z2523 121)⟩,⟨⟨Z468,Z3610,Z468,Z468⟩,⟨Z1163,(R Z4138 u45 45),Z1163,Z1163⟩,Z1730,Z2738⟩,⟨⟨(R u6 Z638 6),Z3827,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1318 u122 122),(R u6 Z1924 6),(R Z2854 u115 115)⟩,⟨⟨Z873,Z3941,Z873,Z873⟩,(R Z1450 u61 61),(R Z2164 u122 122),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3259 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z911 51),Z3971,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1481,Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3477,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1633 96),Z2583⟩,⟨⟨Z538,Z3670,Z538,Z538⟩,(R u57 Z1226 57),(R (R Z1820 u44 44) u52 52),Z2765⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1367,Z2011,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,Z3991,Z956,Z956⟩,Z1513,Z2361⟩,⟨⟨(R u65 Z408 65),Z3545,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4078,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),Z2686⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,Z1269,Z1847,Z2788⟩,⟨⟨(R u1 Z802 1),Z3904,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1390,(R u57 Z2072 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z190,Z3353,Z190,Z190⟩,⟨Z987,(R Z4013 u63 63),Z987,Z987⟩,(R u96 Z1561 96),Z2488⟩,⟨⟨Z443,Z3579,Z443,Z443⟩,⟨(R u7 Z1130 7),(R Z4112 u63 63),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1705,Z2710⟩,⟨⟨Z613,Z3792,Z613,Z613⟩,Z1296,Z1892,Z2810⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,(R u96 Z1414 96),(R (R Z2140 u44 44) u58 58),Z3086⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3413,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,Z1586,Z2541⟩,⟨⟨Z474,Z3627,Z474,Z474⟩,⟨(R Z1187 u32 32),Z4150,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1741,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3831,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1322,(R u70 Z1940 70),Z2859⟩,⟨⟨Z880,Z3947,Z880,Z880⟩,(R Z1454 u61 61),(R Z2169 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3975,Z925,Z925⟩,Z1490,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3489,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1637 96),(R Z2591 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3708,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1234 57),(R (R Z1825 u44 44) u52 52),Z2770⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1371,(R u48 Z2028 48),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z3997 u45 45),Z968,Z968⟩,(R u96 Z1518 96),Z2372⟩,⟨⟨Z417,Z3551,Z417,Z417⟩,⟨(R u70 Z1103 70),Z4085,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),Z2690⟩,⟨⟨Z572,Z3763,Z572,Z572⟩,Z1274,Z1851,Z2793⟩,⟨⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1402 96),(R u121 Z2096 121),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z4017,Z993,Z993⟩,(R u96 Z1565 96),(R u57 Z2497 57)⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1716,(R Z2724 u61 61)⟩,⟨⟨Z625,Z3806,Z625,Z625⟩,Z1301,Z1905,Z2834⟩,⟨⟨Z858,Z3932,Z858,Z858⟩,(R u96 Z1418 96),Z2145,Z3096⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z4039 u45 45),Z1032,Z1032⟩,(R u96 Z1617 96),Z2560⟩,⟨⟨(R u43 Z490 43),Z3635,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u96 Z1194 96),Z4159,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1745,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1344 u59 59),(R u70 Z1947 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z889,Z3951,Z889,Z889⟩,Z1459,(R u47 (R u43 Z2188 43) 47),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3207 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3958,Z897,Z897⟩,Z1468,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,(R u96 Z1623 96),Z2568⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,⟨(R u96 Z1204 96),(R Z4164 u63 63),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u51 (R u43 Z1760 43) 51),Z2757⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1354,(R u71 Z1988 71),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3299 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u115 115),Z3981,(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1505 u32 32),(R u48 Z2341 48)⟩,⟨⟨(R u1 Z386 1),Z3512,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),(R Z4068 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z560,Z3716,Z560,Z560⟩,(R u121 Z1252 121),Z1837,Z2781⟩,⟨⟨(R u96 Z768 96),Z3896,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1377,Z2049,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z978,Z4006,Z978,Z978⟩,Z1525,(R Z2379 u112 112)⟩,⟨⟨Z428,Z3569,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4102,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,(R Z2695 u115 115)⟩,⟨⟨Z578,Z3782,Z578,Z578⟩,Z1283,Z1880,Z2801⟩,⟨⟨(R u65 Z832 65),Z3915,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1407 96),(R Z2112 u107 107),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1571,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3602,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z4135 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1724,Z2730⟩,⟨⟨(R Z632 u69 69),Z3823,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1312,(R u6 Z1920 6),Z2846⟩,⟨⟨Z870,(R Z3937 u63 63),Z870,Z870⟩,Z1428,Z2156,(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3966,Z903,Z903⟩,(R Z1478 u125 125),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1628 96),Z2577⟩,⟨⟨(R Z526 u107 107),Z3663,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1220 57),(R (R Z1798 u107 107) u115 115),Z2761⟩,⟨⟨(R u70 Z679 70),Z3863,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1362,(R u71 Z2000 71),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z3308 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3986,Z952,Z952⟩,(R u96 Z1510 96),Z2346⟩,⟨⟨(R u65 Z402 65),Z3519,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,(R u121 Z1260 121),Z1842,Z2785⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,Z1384,(R Z2063 u112 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z187,Z3341,Z187,Z187⟩,⟨Z984,Z4010,Z984,Z984⟩,Z1545,(R u48 (R u47 Z2444 47) 48)⟩,⟨⟨Z437,Z3575,Z437,Z437⟩,⟨(R u7 Z1126 7),Z4109,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1699,Z2700⟩,⟨⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z3787,(R (R (R Z602 u5 5) u15 15) u45 45),(R (R (R Z602 u5 5) u15 15) u45 45)⟩,(R Z1293 u58 58),Z1886,Z2805⟩,⟨⟨Z840,(R Z3921 u45 45),Z840,Z840⟩,Z1411,Z2126,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3401,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,Z1576,(R u121 Z2531 121)⟩,⟨⟨Z469,Z3611,Z469,Z469⟩,⟨Z1170,(R (R Z4139 u45 45) u63 63),Z1170,Z1170⟩,Z1731,Z2739⟩,⟨⟨(R u6 Z642 6),Z3828,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1319 u122 122),(R u6 Z1925 6),(R Z2855 u115 115)⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,(R Z1451 u61 61),(R Z2166 u122 122),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3260 u111 111) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z913 51),Z3972,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1486,Z2320⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3483,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4058,Z1057,Z1057⟩,(R u96 Z1634 96),Z2586⟩,⟨⟨(R Z550 u44 44),Z3689,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1229 57),(R Z1821 u44 44),Z2766⟩,⟨⟨(R u71 Z720 71),Z3873,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1368,(R u48 Z2022 48),Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3992,Z957,Z957⟩,Z1514,Z2362⟩,⟨⟨(R u65 Z409 65),Z3546,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),Z2687⟩,⟨⟨Z568,Z3759,Z568,Z568⟩,Z1270,Z1848,Z2790⟩,⟨⟨(R u1 Z804 1),Z3905,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1391,(R u57 Z2074 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,(R Z4014 u63 63),Z989,Z989⟩,(R u96 Z1562 96),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z446,Z3582,Z446,Z446⟩,⟨(R u71 Z1139 71),(R Z4114 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,Z2713⟩,⟨⟨Z616,Z3801,Z616,Z616⟩,Z1297,Z1895,(R u51 Z2813 51)⟩,⟨⟨Z852,Z3929,Z852,Z852⟩,Z1415,(R (R Z2141 u44 44) u58 58),Z3087⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3415,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1614 96),Z2547⟩,⟨⟨Z477,Z3629,Z477,Z477⟩,⟨Z1190,Z4151,Z1190,Z1190⟩,Z1742,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1325,(R u70 Z1941 70),Z2863⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,Z1455,(R u47 (R u43 Z2181 43) 47),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3292,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3976,Z926,Z926⟩,Z1491,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3491,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R Z4062 u63 63),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1638 96),(R Z2592 u122 122)⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,(R u57 Z1235 57),Z1828,Z2771⟩,⟨⟨(R Z735 u111 111),Z3877,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1372,(R Z2034 u39 39),Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3326,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z973 u52 52),(R Z3998 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1519 96),Z2374⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨Z1105,Z4086,Z1105,Z1105⟩,(R u65 Z1681 65),Z2691⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,Z1275,Z1852,Z2794⟩,⟨⟨(R u65 Z824 65),Z3909,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1403,(R u121 Z2098 121),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z4018,Z995,Z995⟩,(R u96 Z1566 96),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1718,(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1303,(R u6 Z1909 6),Z2835⟩,⟨⟨Z860,Z3933,Z860,Z860⟩,(R u96 Z1419 96),Z2147,Z3097⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4041,Z1034,Z1034⟩,(R u96 Z1618 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z495 u15 15),Z3639,(R Z495 u15 15),(R Z495 u15 15)⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,Z1746,Z2753⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1345 u59 59),(R u70 Z1949 70),(R Z2882 u52 52)⟩,⟨⟨Z892,Z3952,Z892,Z892⟩,Z1460,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R Z3961 u45 45),Z898,Z898⟩,Z1471,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨Z1043,(R Z4047 u63 63),Z1043,Z1043⟩,(R u96 Z1624 96),Z2570⟩,⟨⟨(R Z522 u107 107),Z3656,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u96 Z1207 96),Z4165,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1773,Z2758⟩,⟨⟨(R u70 Z674 70),Z3860,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1355,(R u71 Z1991 71),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3301,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u115 115),Z3982,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1507 u32 32),(R u48 Z2342 48)⟩,⟨⟨Z391,Z3514,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z561,Z3718,Z561,Z561⟩,(R u121 Z1255 121),Z1839,Z2782⟩,⟨⟨(R u96 Z771 96),Z3897,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1378,(R Z2059 u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3335,Z162,Z162⟩,⟨Z980,Z4007,Z980,Z980⟩,Z1526,(R Z2381 u112 112)⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨(R u7 Z1120 7),(R Z4104 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1695,(R Z2696 u115 115)⟩,⟨⟨Z579,Z3783,Z579,Z579⟩,Z1286,Z1881,Z2802⟩,⟨⟨(R u65 Z834 65),Z3916,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1408 96),Z2117,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z4027,Z1001,Z1001⟩,Z1572,(R u121 Z2519 121)⟩,⟨⟨Z463,Z3603,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4136 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1725,Z2732⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,Z1316,(R u6 Z1921 6),Z2847⟩,⟨⟨Z871,(R Z3938 u63 63),Z871,Z871⟩,Z1429,Z2158,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3255,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z905 51),Z3969,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1479 u125 125),Z2307⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1629 96),Z2579⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,(R u57 Z1223 57),Z1799,Z2762⟩,⟨⟨Z682,Z3864,Z682,Z682⟩,Z1365,(R u71 Z2003 71),Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3311 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3987,Z953,Z953⟩,(R u96 Z1511 96),Z2348⟩,⟨⟨(R u65 Z403 65),Z3521,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2684⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,(R u121 Z1261 121),Z1845,Z2786⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1385,Z2064,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z188,Z3351,Z188,Z188⟩,⟨Z985,Z4011,Z985,Z985⟩,(R (R (R Z1558 u15 15) u32 32) u63 63),(R u48 Z2450 48)⟩,⟨⟨Z440,Z3577,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1701,Z2704⟩,⟨⟨Z610,Z3789,Z610,Z610⟩,(R Z1294 u58 58),Z1889,Z2806⟩,⟨⟨Z845,(R Z3922 u45 45),Z845,Z845⟩,(R u96 Z1412 96),Z2135,Z3083⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,(R Z4031 u63 63),Z1013,Z1013⟩,Z1578,(R u121 Z2532 121)⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,Z1733,Z2742⟩,⟨⟨(R u6 Z644 6),Z3829,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1320 u122 122),(R u70 Z1935 70),(R Z2857 u115 115)⟩,⟨⟨Z876,Z3944,Z876,Z876⟩,(R Z1452 u61 61),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3261 u111 111) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z916 51),Z3973,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1487,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3486,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1635 96),(R Z2588 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3690,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1231 57),(R (R Z1823 u44 44) u52 52),Z2767⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1369,Z2023,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z3993,Z963,Z963⟩,Z1516,Z2363⟩,⟨⟨(R u65 Z411 65),Z3547,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),(R Z4081 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),Z2688⟩,⟨⟨Z569,Z3760,Z569,Z569⟩,Z1271,Z1849,Z2791⟩,⟨⟨(R u1 Z811 1),Z3906,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1395,(R u57 (R u43 Z2078 43) 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z4015,Z990,Z990⟩,(R u96 Z1563 96),(R u57 Z2493 57)⟩,⟨⟨Z448,Z3585,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,(R Z2721 u61 61)⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,Z1298,(R Z1900 u69 69),(R u51 Z2819 51)⟩,⟨⟨Z854,Z3930,Z854,Z854⟩,Z1416,(R (R Z2143 u44 44) u58 58),Z3088⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3417,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4036,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1615 96),Z2548⟩,⟨⟨(R u43 Z478 43),Z3632,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u96 Z1191 96),(R Z4152 u63 63),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1743,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3835,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1336,(R u70 Z1944 70),Z2875⟩,⟨⟨Z884,Z3949,Z884,Z884⟩,Z1456,(R u47 (R u43 Z2183 43) 47),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u96 Z3294 96),Z35,Z35⟩,⟨Z929,(R Z3977 u63 63),Z929,Z929⟩,Z1499,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3495,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1639 96),(R Z2593 u122 122)⟩,⟨⟨Z555,Z3712,Z555,Z555⟩,(R u121 Z1246 121),Z1831,Z2776⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,Z1373,Z2038,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3327,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z4001,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1520 96),(R Z2376 u112 112)⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨Z1110,Z4087,Z1110,Z1110⟩,(R u65 Z1682 65),Z2692⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,Z1277,(R (R (R Z1874 u5 5) u39 39) u45 45),Z2796⟩,⟨⟨(R u65 Z826 65),Z3910,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1404,(R u121 Z2100 121),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z996,Z4020,Z996,Z996⟩,(R u96 Z1567 96),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1720,(R Z2726 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1306,(R u6 Z1912 6),Z2836⟩,⟨⟨Z863,Z3934,Z863,Z863⟩,(R u96 Z1420 96),Z2148,Z3098⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,(R u96 Z1620 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,⟨(R u96 Z1198 96),(R Z4161 u63 63),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u43 Z1748 43),Z2754⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1346 u59 59),(R u70 Z1950 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z894,Z3955,Z894,Z894⟩,Z1462,Z2263,Z3204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447202 ok2447202)
