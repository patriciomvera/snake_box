import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 125358956118106) (lf 11745419427) (lf 11745419427)) (lf 98531217785703672605851654) (lf 128108474179749)) (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 5436448837) (lf 129207851638955)) (node (node (lf 7895918115861830975622) (lf 14362386518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120639513) (lf 121510599237843) (lf 1859763)) (node (node (lf 12819112095) (lf 15704662122) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 139103053766861) (lf 3195149))) (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 138554169589866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729796874309) (lf 15504007335)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 5436465227) (lf 139104127639781)) (node (node (lf 6789122479188201341064) (lf 1187847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 88521290481808) (lf 136349643374616) (lf 88521290481808) (lf 88521290481808)) (lf 5033746499) (lf 1144036915530088654) (lf 3211543))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 119311039013061) (lf 136904835916005)) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825623077) (lf 5436448841) (lf 1892559)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 136903762043081) (lf 25636626494)) (node (node (lf 15235080355) (lf 117660227125306) (lf 15235080355) (lf 15235080355)) (lf 55530236715075) (lf 6913024067) (lf 3178789))) (node (node (node (lf 1286277) (lf 3391835) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 12175328513094859710530) (lf 16712016041)) (node (node (lf 954848892909928580) (lf 1089543) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819308695) (lf 14430150867) (lf 2105577)) (node (node (lf 10805813403) (lf 11275477032) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 190221619118106) (lf 3219847)) (node (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (lf 125908377215173) (lf 57731139264549) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 127007486189767) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 11142112670088899674150) (lf 14027432139) (lf 59930565189709)) (node (node (lf 10330428900450345598996) (lf 15301910628) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 121510330785941) (lf 25233924200)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 4228259873) (lf 1135028616763703500) (lf 3326221))) (node (node (node (lf 303109) (lf 3408201) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 139654889193596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023300) (lf 66527500755045)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14027448519) (lf 15906676941)) (node (node (lf 7969822190145161576584) (lf 10201653272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 122610110881943) (lf 208915598770236)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 13356277955) (lf 1144036915261587614) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 46731190509587) (lf 3473789) (lf 46731190509587) (lf 46731190509587)) (lf 3422855189) (lf 14027432137) (lf 17114685671)) (node (node (lf 120409073868947) (lf 15436144742) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 119311307448473) (lf 17249067231)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3309863))) (node (node (node (lf 1679517) (lf 3375457) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 129207314784459) (lf 1925227)) (node (node (lf 47830836387863) (lf 1187973) (lf 47830836387863) (lf 47830836387863)) (lf 12819161239) (lf 14698602707) (lf 2105521)) (node (node (lf 10805813397) (lf 13422960712) (lf 10805813397) (lf 10805813397)) (lf 8523341871) (lf 122610379350171) (lf 3326211)) (node (node (lf 1026915284114751620) (lf 126458065109076) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8412670170696942895236) (lf 59930430971973) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 136354743648356) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7896134315035445444742) (lf 1612345848116297766)) (node (node (lf 270353) (lf 3391851) (lf 270353) (lf 270353)) (lf 1433771) (lf 14027432133) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 15704563818) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 990910679573217476) (lf 206716307046456)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 1135028616360984732) (lf 3260687))) (node (node (node (lf 1351813) (lf 3539273) (lf 1351813) (lf 1351813)) (lf 58827831877675) (lf 12101532530700077006856) (lf 66527500754985)) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 14966972619) (lf 139104127590605)) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 999917878962176198) (lf 141304224522429)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 13624729795) (lf 23622975520) (lf 3522841))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 5704458261) (lf 3383707) (lf 5704458261) (lf 5704458261)) (lf 1387141674337452052) (lf 6107603027) (lf 17114685615)) (node (node (lf 981886983818403986) (lf 16644104312) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107757) (lf 977398781112287384) (lf 141304359002361)) (node (node (lf 6778298403) (lf 116561655005256) (lf 6778298403) (lf 6778298403)) (lf 97926681079912863791333380) (lf 15369789603) (lf 3457321))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 12685025453) (lf 981897982156300482) (lf 1630362445917470762)) (node (node (lf 10268893331) (lf 11275378728) (lf 10268893331) (lf 10268893331)) (lf 104465954029718) (lf 14698569875) (lf 17248886993)) (node (node (lf 14832607389) (lf 14362484822) (lf 14832607389) (lf 14832607389)) (lf 11732696719070832476190) (lf 999920078253867210) (lf 3514795)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 13134568226422340206628) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3391811) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 136354877866086) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453701) (lf 1612345298024710182)) (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 119309428007063) (lf 16912523388) (lf 119309428007063) (lf 119309428007063)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 140754200363224)) (node (node (lf 2214830105) (lf 119856968712216) (lf 2214830105) (lf 2214830105)) (lf 4765294659) (lf 140202699612367) (lf 3227925))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 119311039013063) (lf 57731139051561)) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 1827023) (lf 2089195)) (node (node (lf 10404368998033204142098) (lf 14228185172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 999917328870719638) (lf 140754468700348)) (node (node (lf 12013838499) (lf 138549740404776) (lf 12013838499) (lf 12013838499)) (lf 15235375299) (lf 7181475939) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3473751) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 58829174300739) (lf 136904835899593)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 12819308723) (lf 5839151171) (lf 1941737)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 103916332482716) (lf 1794139) (lf 141304291885304)) (node (node (lf 6778363941) (lf 126457259802696) (lf 6778363941) (lf 6778363941)) (lf 125907840311491) (lf 15772442819) (lf 3195179))) (node (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 1679437) (lf 130307900334283)) (node (node (lf 14429659287) (lf 13422862408) (lf 14429659287) (lf 14429659287)) (lf 466969) (lf 186922681647172) (lf 811059)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 999919527894007962) (lf 3211529)) (node (node (lf 11342766243) (lf 128657222615126) (lf 11342766243) (lf 11342766243)) (lf 56630687899719) (lf 130307766132963) (lf 3506485))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 126458467762266) (lf 15503515811) (lf 15503515811)) (lf 118210990497987) (lf 1062977070778040516)) (node (node (lf 1695879) (lf 3408231) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 1253401) (lf 14630469637) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 119311307530437) (lf 1728691)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 4228358201) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 139653681234026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120437257) (lf 15503777959)) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 5436465223) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 1105937) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 188022327394326) (lf 1153058409375531192)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 6644359235) (lf 1004422578034032798) (lf 3227927))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 3825623061) (lf 12396576851988690042896) (lf 1892527)) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (lf 4094124077) (lf 119311441666201) (lf 25636626494)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (lf 46734412128323) (lf 6913024035) (lf 3227941))) (node (node (node (lf 1417349) (lf 3440987) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 12175328519692063703115) (lf 15638012073)) (node (node (lf 954848893111279748) (lf 1106053) (lf 954848893111279748) (lf 954848893111279748)) (lf 12416508055) (lf 14698586323) (lf 1908945)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 4228341807) (lf 1558295504352788506) (lf 3227907)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 59930162520133) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3539303) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450159) (lf 13758980293) (lf 59930565189677)) (node (node (lf 10330428896601853558792) (lf 15435874309) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416524441) (lf 121510599237829) (lf 206716307046456)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 4094107681) (lf 995415378645057692) (lf 3162383))) (node (node (node (lf 565253) (lf 3424585) (lf 565253) (lf 565253)) (lf 1400875) (lf 12101424440460528091144) (lf 57731273498697)) (node (node (lf 3422740499) (lf 3539315) (lf 3422740499) (lf 3422740499)) (lf 483379) (lf 14966989007) (lf 15906676909)) (node (node (lf 7969822190145161560200) (lf 11274616839) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276699) (lf 119311441649815) (lf 25502392380)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 2883664) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 5704425491) (lf 3506557) (lf 5704425491) (lf 5704425491)) (lf 3825508373) (lf 941365585509941392) (lf 15772475599)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 499757) (lf 136903762026649) (lf 141304358756543)) (node (node (lf 2751766563) (lf 136351925076026) (lf 2751766563) (lf 2751766563)) (lf 55531042054213) (lf 15504023779) (lf 3375401))) (node (node (node (lf 1679533) (lf 3408225) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 120410416439491) (lf 59930565173323)) (node (node (lf 47830836371475) (lf 10200743941) (lf 47830836371475) (lf 47830836371475)) (lf 104465954128038) (lf 14430134467) (lf 17248919785)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 8523341855) (lf 121510733439131) (lf 3416479)) (node (node (lf 1026915284316102788) (lf 128657088397396) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412670172895966150788) (lf 57731139018789) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 138553766936676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 401425) (lf 3441003) (lf 401425) (lf 401425)) (lf 12819226791) (lf 14832771277) (lf 68726792429613)) (node (node (lf 119307280507029) (lf 16643981317) (lf 119307280507029) (lf 119307280507029)) (lf 136351858360472) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 1441185969377509408) (lf 122610245099727) (lf 3293455))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (lf 58827026554915) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 82814444134824463330082835) (lf 3424633) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 1695947) (lf 139104127590573)) (node (node (lf 50031738740763) (lf 13422362631) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 999917878962176150) (lf 139104127525053)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14161600707) (lf 23622975520) (lf 3162395))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 16712016101)) (node (node (lf 5704491029) (lf 3408255) (lf 5704491029) (lf 5704491029)) (lf 1387139474911428628) (lf 5704933443) (lf 17114652879)) (node (node (lf 1286173) (lf 16912449543) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 1117012018962530456) (lf 17249067261)) (node (node (lf 3020234789) (lf 117661166649416) (lf 3020234789) (lf 3020234789)) (lf 117111478853827) (lf 15772475619) (lf 3506473))) (node (node (node (lf 647199) (lf 3309923) (lf 647199) (lf 647199)) (lf 12684992677) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 118207768879251) (lf 12482723845) (lf 118207768879251) (lf 118207768879251)) (lf 104465551376534) (lf 8043744303020015894674) (lf 17248886961)) (node (node (lf 1302559) (lf 14630469649) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 999920078253867162) (lf 3547567)) (node (node (lf 10846892702916925472774) (lf 119861129461846) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 56629748359235) (lf 13134550210374361710628) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 138553901154406) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 128108608643271)) (node (node (lf 1450129) (lf 3342701) (lf 1450129) (lf 1450129)) (lf 26941189365801) (lf 15906611405) (lf 15906726117)) (node (node (lf 119307280490633) (lf 17046683653) (lf 119307280490633) (lf 119307280490633)) (lf 11584834534455804051482) (lf 1761367) (lf 140754200363192)) (node (node (lf 270365) (lf 125354526933016) (lf 270365) (lf 270365)) (lf 5033730115) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 319495) (lf 3490125) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 128107668906183) (lf 66527500509225)) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 1712209) (lf 1925327)) (node (node (lf 87421711769747) (lf 14362001415) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 119311441764553) (lf 139104060407996)) (node (node (lf 15235063971) (lf 139649252048936) (lf 15235063971) (lf 15235063971)) (lf 8338874188302428700867) (lf 6778806339) (lf 3359011))) (node (node (node (lf 1286289) (lf 3490135) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (lf 12416606375) (lf 5839151123) (lf 2105581)) (node (node (lf 2214830101) (lf 10200743953) (lf 2214830101) (lf 2214830101)) (lf 138551150198956) (lf 50033349713947) (lf 3162371)) (node (node (lf 88255274378863047984037892) (lf 128656283091016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182403) (lf 15772442787) (lf 3244331))) (node (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 5436448843) (lf 15772442827)) (node (node (lf 10671546515) (lf 14227767301) (lf 10671546515) (lf 10671546515)) (lf 991289) (lf 186922681647124) (lf 679987)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 121510733455565) (lf 3227913)) (node (node (lf 127004935774371) (lf 136353804124246) (lf 127004935774371) (lf 127004935774371)) (lf 47834057990211) (lf 128108474425541) (lf 3522869))))) (node (node (node (node (node (lf 286727) (lf 3277119) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 128657491050586) (lf 15503581351) (lf 15503581351)) (lf 127007083520195) (lf 1062977070778040484)) (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 7315497029) (lf 1941613)) (node (node (lf 18143619768341) (lf 14630821978) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 119311307530389) (lf 15168323762)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 4228358177) (lf 139103053717709) (lf 3260685))) (node (node (node (lf 73733) (lf 3342663) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 138555109113976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729259970569) (lf 1044962122311188646)) (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (lf 11879686313) (lf 5302214727) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 1187975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648939) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 6644392003) (lf 1144036915530088606) (lf 3277079))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 119310502109321) (lf 128108608659625)) (node (node (lf 1677893651) (lf 3416479) (lf 1677893651) (lf 1677893651)) (lf 4094058533) (lf 114912858317001) (lf 2089167)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 4094124061) (lf 136903762043033) (lf 25636626494)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (lf 55531042021443) (lf 7181459523) (lf 3211559))) (node (node (node (lf 1679493) (lf 3490139) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 1237015) (lf 1187845) (lf 1237015) (lf 1237015)) (lf 12819259543) (lf 14295916739) (lf 1908913)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 4228341791) (lf 122610379350227) (lf 3260675)) (node (node (lf 774711505958748292) (lf 119860995244116) (lf 774711505958748292) (lf 774711505958748292)) (lf 7822338331541218279556) (lf 59930162520101) (lf 3506479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 127008023044291) (lf 1892455)) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 14832738507) (lf 68726792478797)) (node (node (lf 10330428900450345598984) (lf 15436128358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16711622825) (lf 121510599237781) (lf 25233924152)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 1441185969646010416) (lf 1135028616763703452) (lf 3211535))) (node (node (node (lf 1122437) (lf 3457353) (lf 1122437) (lf 1122437)) (lf 25841543503907) (lf 12101532526851584983048) (lf 57731273498665)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 417827) (lf 1712335) (lf 16980484301)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 118211661586583) (lf 208915598770236)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (lf 14161584323) (lf 2883616) (lf 3473689))) (node (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 1946361877) (lf 3539325) (lf 1946361877) (lf 1946361877)) (lf 4093943829) (lf 1728595) (lf 15772475567)) (node (node (lf 981871590655615122) (lf 15704580202) (lf 981871590655615122) (lf 981871590655615122)) (lf 499741) (lf 136903761928345) (lf 17114587327)) (node (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 15772459235) (lf 3408169))) (node (node (node (lf 918828892453732484) (lf 3440993) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992683) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 10256524826167014998022) (lf 10201636888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465954128022) (lf 14430134419) (lf 17248919761)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 69823216705583) (lf 122610245066907) (lf 3449251)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 8412670172896167501956) (lf 59930162274341) (lf 3260721)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 139653278580836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 663569) (lf 3457387) (lf 663569) (lf 663569)) (lf 1433767) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 119307817394327) (lf 16644087928) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 972894631594852500) (lf 141303956054201)) (node (node (lf 2214846489) (lf 116558433779736) (lf 2214846489) (lf 2214846489)) (lf 1441184869865881632) (lf 140202699612375) (lf 3490067))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 1532083) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 50031738707987) (lf 13422878792) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 972895731106496662) (lf 140754468831452)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 15235342531) (lf 1859683) (lf 3195163))) (node (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 1663051) (lf 15638241481)) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141673934684180) (lf 5704933395) (lf 17114652847)) (node (node (lf 2214830107) (lf 16912539772) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 1117012018962432152) (lf 17249067257)) (node (node (lf 55528357437477) (lf 119860189937736) (lf 55528357437477) (lf 55528357437477)) (lf 125907571876035) (lf 15504007363) (lf 3522857))) (node (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (lf 15906218149) (lf 1053962173398221003) (lf 1630361895557480490)) (node (node (lf 10671562903) (lf 12483338298) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 1744981) (lf 1153051262549885104)) (node (node (lf 2214846491) (lf 14630920282) (lf 2214846491) (lf 2214846491)) (lf 12819325087) (lf 999920078253801626) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 125358687682646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 47834058006599) (lf 13134568224772871192612) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 139653412798566) (lf 101716705222821) (lf 101716705222821)) (lf 57729796874311) (lf 15638257863)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 3288719401) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 119309428007061) (lf 17046741118) (lf 119309428007061) (lf 119309428007061)) (lf 11584825526706189451290) (lf 188022327492678) (lf 140754200232120)) (node (node (lf 270361) (lf 126454038577176) (lf 270361) (lf 270361)) (lf 5570601027) (lf 140202699579599) (lf 3293461))) (node (node (node (lf 581639) (lf 3408207) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 119310502125705) (lf 13282196222757367775272)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 5436465229) (lf 1925295)) (node (node (lf 120407194837147) (lf 14362402902) (lf 120407194837147) (lf 120407194837147)) (lf 499771) (lf 136903762043093) (lf 2089087)) (node (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 6778806307) (lf 3391779))) (node (node (node (lf 1417361) (lf 3539287) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 702645114753925252) (lf 57349) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416606359) (lf 6107586627) (lf 1941713)) (node (node (lf 4093911069) (lf 10201735192) (lf 4093911069) (lf 4093911069)) (lf 138551150198940) (lf 190221619183690) (lf 3187075)) (node (node (lf 95119098552483) (lf 136352864600136) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 8634112179769926238370) (lf 3260715))) (node (node (node (lf 1695889) (lf 3506533) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 5167996997) (lf 15772442795)) (node (node (lf 14429642899) (lf 14228168788) (lf 14429642899) (lf 14429642899)) (lf 3825541145) (lf 1531270608053633044) (lf 203416228479026)) (node (node (lf 4228112407) (lf 15436226662) (lf 4228112407) (lf 4228112407)) (lf 17114325167) (lf 139103053766869) (lf 3326217)) (node (node (lf 11745435815) (lf 138552827412566) (lf 11745435815) (lf 11745435815)) (lf 56630687883331) (lf 130307497681093) (lf 3359035))))) (node (node (node (node (node (lf 548871) (lf 3309887) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 136354072559706) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 12249124497688531386436) (lf 68726792478821)) (node (node (lf 13745439023113) (lf 15301640197) (lf 13745439023113) (lf 13745439023113)) (lf 8120639513) (lf 121510330785989) (lf 2039929)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 4228325409) (lf 139103053717661) (lf 3293453))) (node (node (node (lf 172037) (lf 3375433) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 139654620758136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874249) (lf 1908841)) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (lf 797232803100295312) (lf 1504246261309063238) (lf 16980484325)) (node (node (lf 7969822186296669536392) (lf 10200743943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 122610110881991) (lf 25502392428)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 97322144410151951708749891) (lf 1144036915530023070) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 128106595131529) (lf 16712016103)) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 4094058517) (lf 14027448521) (lf 2089135)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 136903762026697) (lf 25636626494)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 7181459491) (lf 3227943))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 90673421238059478307651620) (lf 120410282221763) (lf 9150634525732254580904)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 12013854871) (lf 14295916691) (lf 2105553)) (node (node (lf 14832345243) (lf 13422362641) (lf 14832345243) (lf 14832345243)) (lf 8523341883) (lf 122610379350219) (lf 3293443)) (node (node (lf 1026913085091496068) (lf 125358553464916) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8412634141899923931268) (lf 55531981545509) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 128658162139236) (lf 57727649128485) (lf 57727649128485)) (lf 127008023109831) (lf 1612345848116297798)) (node (node (lf 139273) (lf 3359083) (lf 139273) (lf 139273)) (lf 12819226795) (lf 15906480331) (lf 68726792478765)) (node (node (lf 10330428900450345582600) (lf 15704342533) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622809) (lf 121510330671253) (lf 206716307046456)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 1441185969646010400) (lf 1135028616763637916) (lf 3244303))) (node (node (node (lf 1220741) (lf 3490121) (lf 1220741) (lf 1220741)) (lf 58827026571307) (lf 12101532530700077023240) (lf 66527500755017)) (node (node (lf 3422773267) (lf 3375481) (lf 3422773267) (lf 3422773267)) (lf 417811) (lf 13893198023) (lf 16980484269)) (node (node (lf 32437673631771) (lf 12482723847) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 122609976533143) (lf 208915598770236)) (node (node (lf 3422904355) (lf 119858042454056) (lf 3422904355) (lf 3422904355)) (lf 15235326147) (lf 23622975520) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337452068) (lf 5839167571) (lf 17114685647)) (node (node (lf 981886983952629915) (lf 16643981319) (lf 981886983952629915) (lf 981886983952629915)) (lf 1024061) (lf 1117012018962530504) (lf 140754602934462)) (node (node (lf 3020202019) (lf 139650460008506) (lf 3020202019) (lf 3020202019)) (lf 97926090784102505085681668) (lf 15369789635) (lf 3424553))) (node (node (node (lf 647175) (lf 3490145) (lf 647175) (lf 647175)) (lf 11879686309) (lf 129207314768067) (lf 1630362445917470794)) (node (node (lf 10256777031044682629126) (lf 11274616837) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 101167016493206) (lf 14698569923) (lf 17248919729)) (node (node (lf 14832345237) (lf 14362001425) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 122610245001371) (lf 3482023)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 13134568226422340206660) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 128658296356966) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1646665) (lf 1612345848116068390)) (node (node (lf 1187977) (lf 3178861) (lf 1187977) (lf 1187977)) (lf 1564847) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 119307280507017) (lf 16912449541) (lf 119307280507017) (lf 119307280507017)) (lf 33539064487963) (lf 990909030104334484) (lf 136904835801273)) (node (node (lf 270367) (lf 117657945423896) (lf 270367) (lf 270367)) (lf 1597507) (lf 122610245099679) (lf 3178773))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 110514274869385) (lf 66527500738601)) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (lf 1466531) (lf 1695943) (lf 1925351)) (node (node (lf 10404224882845128286226) (lf 14227767303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 999917878962077846) (lf 140754468831420)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 14161633475) (lf 6913040483) (lf 3244315))) (node (node (node (lf 630813) (lf 3424599) (lf 630813) (lf 630813)) (lf 3288703019) (lf 58829979623499) (lf 15638241449)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674337337364) (lf 6107619411) (lf 1144042963649282222)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 1117012018828214424) (lf 17249050873)) (node (node (lf 6778331173) (lf 125357748158536) (lf 6778331173) (lf 6778331173)) (lf 117111747289283) (lf 15504007331) (lf 3162411))) (node (node (node (lf 9961593105864873607174) (lf 3391845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 1053962173398212802) (lf 15906726059)) (node (node (lf 118208171548823) (lf 13422362629) (lf 118208171548823) (lf 118208171548823)) (lf 466985) (lf 46734814781461) (lf 811091)) (node (node (lf 2214846487) (lf 15301640209) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 990912328639266970) (lf 3178761)) (node (node (lf 96218610196643) (lf 126458199326806) (lf 96218610196643) (lf 96218610196643)) (lf 56630151028807) (lf 13134568226422339960868) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 136355146301546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 15504007367)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 1695823) (lf 15906726061)) (node (node (lf 119309428072601) (lf 139271) (lf 119309428072601) (lf 119309428072601)) (lf 11584834533905444192282) (lf 188022327492630) (lf 136904768684216)) (node (node (lf 88521290514576) (lf 128653061865496) (lf 88521290514576) (lf 88521290514576)) (lf 6644342851) (lf 140202699579551) (lf 3162391))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 128106595147913) (lf 15638257893)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (lf 4094107699) (lf 5436465225) (lf 2089191)) (node (node (lf 120407060603027) (lf 14630469639) (lf 120407060603027) (lf 120407060603027)) (lf 4094124077) (lf 119311441764505) (lf 3129471)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (lf 46734143692867) (lf 7181492323) (lf 3522851))) (node (node (node (lf 1679505) (lf 3359067) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 12175256455500821782594) (lf 16712016073)) (node (node (lf 7822122132367603810436) (lf 1105925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819308711) (lf 6107586579) (lf 1941681)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 138551150084252) (lf 190221619183642) (lf 3195139)) (node (node (lf 125905424130211) (lf 138551887888456) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 1876069) (lf 3309867))) (node (node (node (lf 1302663) (lf 3539301) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 7315497035) (lf 15772246187)) (node (node (lf 14429708439) (lf 14362001413) (lf 14429708439) (lf 14429708439)) (lf 8120639529) (lf 186922681532436) (lf 1859795)) (node (node (lf 10805829783) (lf 15704342545) (lf 10805829783) (lf 10805829783)) (lf 17114325151) (lf 121510733455517) (lf 3178765)) (node (node (lf 15503532199) (lf 139652339056726) (lf 15503532199) (lf 15503532199)) (lf 56630687948871) (lf 130307497681061) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x294a605c361066130261f783bd0899294e3ae8a52980f0fe428e4bff97fe22e2602c6850de9300e04d8bd4980303444658bff95e613ea5fec8c717f71db4459870c97f303441684bf7879617bc5faca3b10f12fce226896897e30f2c2f78aef09f12c5e2748b1697df08c411b855f0aba04c409a845d08ae292a5f6cae50be120ce45e883286bb0eac24583ea86b70d74033835a97d7138c2b94be98e721cdc5f3c587148d2f962db85b914321adc50f4be383fe089a24ac4950922180a5f0ca8508e12f7e24b83e497bb13ac20685390d861b0407f808a97b7125c1f54bd98d7e25f25ebc041008a14e449e4bd580ba017c04e86b50de92f4e4f0863914292f463138031006623e43198639121a24245e7c5cb0c0d2f3617e8047021d2f2e5e489d90c7226ca5e4c62b0c5a26a25e3c4e90af215c429c80bb0b06052a530c58314c12f1637f8514960314fc5804bc385f61c325e0ca770e112efe1b082ec977b22c43844bbb83f20bba5dcc8d5176f2cc4384482d913e20b25d7cbaf16492ed610182ee9767243c343890697632b9c4584baf909e1c2c3b888b8973709cc0364b5b909e17d43b8887c9657244c5ad8b2b16f623ac5a38b9b05ea1c725d6c1ed05dd2e6e2a5854511f62e6c47f4ba78eea2d66429851c968f0bd438d4b2b96b6244c5a382f716552d1e17a8b7b11d62e9c47f871f0a9623ec5ac834f168d2ea657088c0974f2dec4758b998a8a1c7a5adc91317522dec4758ba711fe0c3c38d871d1732152c5ad4ba796f623ac2a28ba70e392ea65d489129757197c38f4ba98eae245c1a78029004e2daa5d3cb7b061e23aa5d2c34f0e552e8e55d851c974322d442b4b9f94ca14725cec8d110a52e6e5928b99909a1dbc43d8b94972f2a9443a4b958c4e191c3298ad792162b5c48348058f2222744024b9383da185a5c8c3f90c1d2e3e2718704971b17343824b8b8b9a1a6c3024b898056009c27f4b878e86233c3ba8b8590d216b25c1c4d70abd2e060a4857896f70be45bd4b7f909223144354b7d8752104a5bdc027004a067408787ab16f31db443685ac96ef1dac42484fe96eb06740874b738d5201b23eac7730fa91f3e45a87ce96e32b8443a4b6f861a2db6330871e96d70b5c5b4cb650e552b5e015802915ad2d9e1f08602948f1ab45234b6594721fd25b1c2b506652d1e5a38b2496c328e44254b5f8b6e183a5aec5b70c292d6e59288fa96b31d5c48b4b57856a0ddc1994b55967a1f325a9c40715612d463d7877111721c325a7c5ad169b1cfc570886895f72bec3a74b4b8526022a5a4c76d10d92d1e427872b0ee2232a5a2c80d168723143f94b418c5e1c3a59fc6610e352cf64628876967721c43d74b39954a21a259bc65f0e312cd61f0860696670f742884b318eda22ca3d9c8bd0f652cbe45988b5101d2cb627485950ae51ed645f87b4965719844774b2995c61c32593c775119e1d0a592c02b004e2c7a591c8b714e61842590c6530e312c7e26784fc963b0d0439547d18ede1f4258dc6fd16331fc446888a0962f164c2368578962b1acc0364b13881a14e2588c72b161f22c4586c8c511852c2e57087f0961314f438f4b078a7a1c72559c02b004e2aca582c6470e312c0e29e8b0189c214d257fc5410e312be657c87f295fb1dcc3fd4afb8b3e1b1c0454af98ed62bde458870c95eb1a9c37a4af38ee2213a578c4fd15df21ec44f884c95db0b4c575c84f15d321c43fc4ae7918a2122572ca6d0fed2b8e3a088af15c323444674adf8c1e2b7655288ae95b7165429c4ad987ee183a56bc5b70be52b56457870c95a7237c0118ad185720adc01047c7915a1f1a567c6530e351ff63ba87fc959b0aac565c029004e0b4a564c40b15612b1e1f08452958b22e4216882f8ee220ba561c6a10e6d2b063ab8718957f151c38c4abd8a3a1d1c55dc857116a235255cc5bf0df92ade26b8ab587fe1472559c4d109f92ac6270853b0a692abe3ba88af0e1d2ab63878a7594ea1fca555c40b0c9a150431286ff0a692aa63dc87dd913a1f72553c2ab068e0b3a552c8d111012a8e1e585f2954316dc2f84a9f89a21bf2542c48d15092a76270853d0a652a6e13e823895330e6c23e845f07a220cc45e881a952f181c30284990d5601b254ac6070c0a12641f24a8d896e2a32549c1fb0c9e1892548c5b90d0e19ba547c8c1111f23444474a8d852e022a545c5d700412a262dc8674950f091c19c4a85891e1cd2541c703064e15ca540c23f066929fe1bd8379011529f63a9874e94f713e41f783bd077529e62e8870494ef21dc53ac8c5116129ce44f8886947f28fc0064a7182e20cca537c1490ae529b63b7887a94d70f2c27c4a6594ca214a534c59b0b32022a533c5d30e0929963ba8846949300340ec8a4894c713c4277802094c316040364a5f86ae1a8a52ec2bb057a008252dc7530e6d296634e873a94af07240e34a558ea61cd23c6c78d0ec301643b0878094a71d6c0064a518bb211bc3414a4f8bb2176c0104a4d81a6292e0068a4980b21d6c45e877e8d4b1a943c54a478d5e01b2352c8bd107d1a8e35286a300d929163808a2c94870d3c3944a41881614c251fc0770ebe22fc3c64a3d8f1a01da51dc72714731db44634a37914223444574a35861604a2519c1fb0c4928c607c8534945f102c516c1ff0c4928ae0a5800f00d9) (ReplayFast.packedGroup 6 0x1c5c60285f110ea1dd444088cf0e7e263435f8c88884b26046328b5b12da152c4ae85b90c4e18ac31c897d12c2143465387750f4e21d42fa842519520bd45ba4ca98136025c5f14ca790a6228428f86fd01ca0aa40ff8c9d861a0bba286c6870a192d6e2dc84cf079613f4426876f10f617d455186870c4e14366538988817331944c085b9018602e44ae8b5b131214344b68c9d0a8a15344b88969099e0f2c27e884d0ede21ec2fa8aa30c4e329e3ab8c04993b26144c08c6501722574286896d0b7232744b8854312d2329631a8bc1154532764c2898118ca02e44ae850d0186047404d8097193a189c31b862912c22f8c4be4c9d92da1c2464cc8b10ed6212464f450d81862d6c4c485b90a961524286898512d218d462988af11621dd43b588cf10ee17c463cc68518df295461e4c5385f61c3a5adc5b90d0e2d6c4b6854b0a9226144b486350e592d6e5ad89850e4e231c3b6884b10f2327c629897096b731bc2a6897112d20f2c5ad8c9e817331942ef809d0136017c02e8c7901721ad464c8985193a189c37a875519472634650c19d169d327e26784fa98df14f46208c6f12d932764c085b918ca26245fa85f0991b177c4c085b9013632345ea4c999932262264dc8b10e1d32664c085b90e5a189c31b862912c225f46498c9794761c3264ac76b11861c9a649c09b012e0bd45f14c91930216e4396862917b11cb65e085f0817302e43a9872c98db29dc2f8472d82061cb402d88e918d928de37e8a370e1d31b66368738991f189c646c64719132e444be40b999121cb405c80df0e71322e38489849903080c3124bf3813a025c313863917e5037e02f805b191502e64c085b918ca040c3968c791912030c03e807900be016c47487390a1a25b406f801d017202dc23985790b5232044c28c4118dd3226644898c991714342c54c898eae26141838c878e1a32164578c838eea233c39f4c81990221dc3b588b1183532063838c79020631944c085b9013a025c03e807900be17c42fa86270c6e18a431a83bd12c225f44b48c37089a154c2d484050a1a1414239857098f32604343898918f21d5c63fc98516f30c1c0ce870d16f222ca63ec4730af131ee1b3874298f31cb434289810d0e1cdc4c44c7786ce31d60ce838e8e5b1cb44c2833b018631941808c7395f20b5a638c3070e1d1cb6081805b11d21cb44b8853d01c531be2fa8c6790f61dbc42684fe8e5b0cec081805b11d21cb46338685188a31b628680e298d71774382481591b60e3c3b9c7731029319e19d872d02061d5c63289810b72319c46787750fe221d463485f10c4e1c6a633c33b018631944c085b918ce189c2f8887510f61dd43b788530fee197c4b48c6b0c8e25f2635c3f90a3a1bec16a4c6780b623a463389690a8e038a633cc65130216e463385f110f61dbc3fb871b18d30cec06182f505ad1cb60618c65130216e44c486870e5a25b42a3896918aa230446387750eda233c43c85f118cf18ac4be86bf18791cb6267872d09f531960e48c61130a319c6328c4c8e5b2d843964c6798c226140eb830d12c1319604d80970cc208a251cca3910f130a604d8097185131862f5876b11620724630897d18c718a43844c6198c21c3c17a830518c5318604d80970c4e18dc630896098c7258404d809703fe087a630c22918bf0bd43864c5d84160e3262dc3c107e210b262cc4d914a5315e0ce810898ab1a1c3944c538a8614fc4b48c1112d9314626984d51495313e2dc8689079a17ba2f5c5eb189b075c4b04c4b8c8e1d5c38d4c4991a21e9a602c09d01363012063c92111ca023406380cf1495311e23983b90e0931163ab873498870aa437e4c418a8214f44b483cb12d930fe46a87408bd717ac4be81c90136025c32581ff044530e645f875e986f027404b8651081611323c6c19b0c271e3403b426184c209741ca45eb918621240e489810bd6184c61b8715130a1c244578775119e30e461ec73f131930ee33a867108fe117a61bc5b90136025c10f822903da1c4c61b898498731d4c4c48c218d0e1c9a309c60d109207244c085b9013a026c04b807d00f617ac30986850d0e1a2c34485ed0dea262436b86610cc6261439b87351842087c0f68c378c222204619c775115e1c22610c33b130a25a442485eb11461fcc2dc82f504361c3c45787751102184430781a507f20fcc4b88c210afa14fc4ba895d18661bf461ac2a9055625941bb82f30a521d3a619c92111ca023437d84df001a1d6c3ae877f00b230ae06682d0984325a41fc897107de25b461084f9099a14e408c85568bd718a431585eb130a25a42a385410a9a25b44b8895d163f034458f461390ee07244c085b90bde30ac4c282fb0c2530c6183895c8c2726042dc81c9077a184c4b483cb12da30ac4c2870f11661db443688af0eea220430783f9083225c429f895d185f06742d84c2d833a0432615c09b012e1984614c30d0451184e04e809b012e198c111844d045207b41f782f50c2622043ba88af0e1e0c344c24c27844630960f6861098470bec155833d059d30861e583f912e216544ba84d109f1307e3bf8058983b16e404e809b0d0a1bd435f86270c1e25f260dc3010e1930661a782fb17fb2ff43954a3b947622ca60bc5410a9a25c44ae8c15899e304e06884fa982318d41e585ee981f2f042f74c0d855e)) (q (ReplayFast.packedGroup 6 0x1dc44be487781f22c023b8c9810b7e189c270807b00f2017402d8771130a14f432986610e3a25e463489608ee313845bc895d0a7e2de44ae85bf0c4e1c2445787751102183c20dc3ef1461044602d805f0b2a163c35c86850d4e25e468189850836026404b811116f232fa1c2c3850b59106e6328c9082230bd402d805f0b2a163c35389791a06261435c89810b721a142f584e1013a025c36c86bf12fa18a438588af116222e43ba876b0ee2220443b87af0c1e17bc1f783bd08a214d428a896901ca0444061841b02162572626c6631899340e02d805f0b2a163c3a985eb0a7a340636c871898d30d640eb8c690eea220430783ef0a6a0ad407e8705029a0ce40e2824e98d31fc443a85f318d233fe1de851499f7335c382475d83ae2a822f5c05f00b61d742f585950b1517ae53d875d12da017c02d898d0b1613a42b485eb0d6e25f467d8cff0eea233c3a2836106ce259415a87050cfa0ce267fc62710ea22bc38489850cbe1984329896912c225e41e585b719fb075c2f94cfb8d3a027404d86f50eae33e64c28cf78e7e331e66388ce99572d8c4b245eb9302263439f809d0136233c46987750ed621d44578bc3130a1d5c2f589790ca62bd22f5c66900fa01ec65585b90cd2143438c85eb188217d267acbe312c133ce34285ee99e3027404b8cef881619342a0845099db150438f4ceb833a16b2674c0d105a5339e330896099cb2354671c8b5110933860eb82cf15ca2a8a66fc69d0dad337657a897899b703445ff870e997f257464cc0f9025129ee02f805b0b211d7603e80790b52017c02d859100f201f42d1856712da25c464c8cbf0eba336c15b89850e02249447482b900422f0c26788af11621dd43b58853109229ec28e4cdb92da305c15b87510e361c044b8892511d2194c4bc8c090d9225f466a89690876110c1dd82b90041305e1878c1699631a9c30241b980ba23a40dc81e4982f25b44ae855105ea0aa460b80d1109e1dc43fc82d1056a32c23aeccbf00f201f42d185690eba326266cc11d0232030266bc01b003a1772669c855118a228a3aec70512e225b43ae89850ea2334c53385cb151625e405c84250182302438d81190ed930263138c0899a725b44b884cf00fa2494474897d19a6173c2e884150042335c4b4855107f214744298775108e327c06180f10181335e04e809b012e196422685fd0de9334e4be896d12e225e466a89690cbe334a66ac4cf14cb0fe41e5851d14ca13e2669c09d012e31841da83af0899318604e809700fa249402f88e9082a0fac226477f8ea2189c316871b12c21ae418884250edb03444ae475d92da25c4383854f1786133c04e809700f6249402e805b11d222bc45888b30eea1dac3b68853109221dc436851f0a3a327c27c85ab0b5a039405083ef01860ef41cc8481033603042268a4f0c4e2a2c4be875d049e00842e7897918c22a843428a5b06b20ddc19c475d93022484472808d0346174400689790eb631843ae8aa10efe1a2c02c4a8b924a23a42ea8a8a99a3172c3824ccf8132025c17a830702522572665c6270dea1afc353897d198718a44bc4c9992da25c466589851986026404b8b7912ba04a409182f5018632643864b49969222ca665c07d00f2017c02d8ccb0b521d442c84ccb99961c725cfcb9f193d33360eb82d6999725c403e807900be016c2d485910ea21c644b68ccb061e2572665c0d1193e21243b587a9061a25840ce8bcd0cbe25a2661c97112da01f403c805f00b603942d48591199626143a8871d19860bd44ae80d1193e21240ce876b0f520422665c97101ca133c28f8cc990a6331e3ba8cc5915e2f0a62fcc5f0255330e04c809700b623a4078830f01c204aa660c45312d132fe02f805b0aca162a65ecb9d115d32ee31d870e99630cf44b24cad80f2016c05f814c994f11444b44c8f82460b840954c43930216e46328c090a1a17c443a87751142220464685df013a025c02f88e90d7e25f430783ef07f225a42a3844d12da0fac1d684cf075e310c3824c8d931a26046048c650b72143465a4c0998ca26042dc8c090cbe32b44b485f110ea1dd44408c8e98131c4c63289810b7230244c486870be221d43ba8881183b197c646896898131c4c63289810b7230242f886850e6a197c4b48aa312da30742808cb109ae25d2604c8750eea197c323896912fa329c26684cf09ae25b465889748edf133c27c4425884a197c212854712da133c63289810b72027404b850d1976211c42687750ede214c43d851d181217d265dc547193e25b265ccc090a3932de1f7844c884b25a421286270c5618e44be896119530c346544425930231942dc8425131a32b465ac5f116b7320c43a442592d2109426b8975099a26046328b5b196225b2659cb710be132c62a5895d12d202e463285df130201e402f805d00b623a43aa8cb10d6a15f428b873907ce0eac1d7801d0aee1c14193814a996316e404e809b0dea1984323896112fa011c1fc860f11021dd44138875085a17c41de86870a2e15f44c44425884a307663289810b72301460e898d195a17c443a877510a62284467851f0dfa039415482ed195f0d843a14cad930201f403d850d1957191c36b4c1d980a31944c087550e36191c4be83f9194e1dd443a8aa1183a221c3b788590a39329e1fc8b58980b31944c085b90e2a) (q (ReplayFast.packedGroup 6 0xfbc3938d410a721a14343850b12f235d46bb85cf0e0a18243018657037135de474892500422b4453c4d75803a02ec63e4bd997b235ce314862f12f225a429d8d4e9abf1a0419c4d5b80f2016c6534ad191d224945684d2980f2016c15a8ca78572052a62fc4e90a7203f415a82b7178e11bc01040df80b6017c2c58c5f12f234a44c280df022223a402f8d5b194e25c42708d410a66103420583e719821c2445988b51a6603e44ae4ca79a5226146ad86bf131a35a4694898512ea135c6ad8c5f12f2037c04e80970d7e263439f88d5116a215c459851d0e120fbc31a8ca69ab734a44c28c5f12f2037c4ba897d0c5216dc6ad8d5f12e2135c6b589691ae30fe46b7c51d0c1e35b653988589ad7027404b892500fa114422983d30829357e694898512fa317c4bc85b70c52037c08884e10ee214c41f7860f155f2abc4404d5b9abe34a44c28d5b0ea626346b4cc851a59301660287429abf25f46af8d29130a317c4bc85b70c52037c088809d0132025c38488b7113e221c30783ef1a8225c41fc8d3d12d22574225850f02552ee65dc873e9abf34a44c28c5f12f218a417a8d5f131a359e642870a9acb235439f4d5f9ab6044402e805b1aca1d3a694cd5b01be044402e805b1abe34a44c6874f0e32359636c87371ac70ddc1ac4d299abe037c39f88cf11a221a4694871c99bf027404d807b00fa337c37a4d29861e34a26b0c31112c1357e3ab8d5a9abb339439f4d5b80b6017c2c74d59824625726abc6870d6e260262fc05b00be317c2c74d558bd61c2a6a7c6270c5e353a6a9c36105d5354632c8ac69a9f2b1c4b44cab86c20d9c6554d4d89ae301a563c09d012e2b1a6a5c7091a932ec427c4c8980fa017c00f81b708e21a0a62fc05b00be1a9c62f86b90d6e17344c6897d1a8a2614644858a9a8f19545b34d458d4e027404d87571a87194c37a4c898e7e235445a88b30e12189c317860307c225a262fc6a701be027404d8099012e016c02f8c890b9618fc35f86030dea26343ab89850b16143c39f88d5119e22d446888b310d216b40ce8c5f12b932264c086a701be044404e809b00f6016c03e805f12fa1b5c2df87530dea162c31386530caa195c4c2896912c20bfc38788b7113e221c644860f12e20fbc6a0c4e10a612ba64278ae905a12e8e5d1873e89e7006c00f84f29a7f16e42f8478f8f1e01da644c6bf1a4e322266eca3b0e112b7e56f870895eb18fc301441f81ca048206fc9750132025c02d805f0b16163c06f841f15ea048429f854905ea25c44b484d71a7e26343a98cdc9a7f152c4c2853f12e215244b484d71a7e1cfa3c8c0770f2222743d280ec9a7f235446788b511a2215c45988690a3a1c4420ec41d0b55301655788ce95eb2bd44c285470a7a25a44b884d71a7e30144be83f90a3a216c43888d9187930163ab809d0136191c35b871b0dea1a9c4bc86471952258431c8c049a7f14f44b8854712d21d4466ec09d01361afc693897d07f2147442c889f110e183c313862b19b934e63538a5a9997027404d8cca95eb34e44c6895d15ea34f645988b51a652bd63a9809d013634f435f897d18c625e432a8af49a7b1c1c4b485551a5e34ee3b887109a7332844ae4d3390da33aa20fc0e5083e2634699853f12e2135c28f8d3790b621c446c873e9a6703944ae8d3312e2135c28f8d3590a623444348cea9a6714f44c28d2596f2257220fc5010222349429d853f0a7a25a44c287710ea61d3c17287050b6a107c4be80fd1515107e697895d01ca067438888b7116622e444f88b510e2221c43687af0c1e16cc20f810c969306742d68b490e21324e1848c9312c134be3178bd89a4b25c426b897101ca147c42988d110d23494694cceb12b93496457854b17862612437c87110dd34162708a4096732ce44be4c1d803a052463e467d889625a233bc92511d219f433b8705183a2972618c34f17f92c3e54786708e5f2c3c3974c1d8e0611bc528832f0af11876301861d07752ce62e589788eeb1334382476b9a5e16b2088cd251a0a04443aa8985183226222f5cd131161044669289891a0a04444b885eb0ed6261459c86270ca625e4618872b11821dd444086b9183930c6692834f13112ce638c871b0a96151c18686bf1a4e25744b4896112fa06741fc86330b5a2ce4307476b9312027404d86bf0d72349c4be89811a521bd45ea86850e4e230c3b588b1186225a4698c62f0e1130c604e809707c2114c2a48c310e1934a63138d2d115e22c43ba876b1102230c307872707f234a2697cb9d10d134b631387089a571ae44c04d298d0e25a432a89789a4f1afc35c897d0b7e2602692c1110bd601f403c857d0b45347e04e809b1a3d348e1a78ba89a43027404b86270c6e114c1f0897897532ea43954d1f8dea34763428d1b8e4e34665d4873e9983027404b86270c6a330268bcd1112b934564358d138ed6230c5d24111822234164c68d05131201f403c805d00b60d7c1a7872b11821dd4467874306c20d9c4b282b50b4e15a41994d11833a343e1a78d0d8b5a1cac685cb0d10d5342604c809701f2341e18781289a0b17ac03e80790afa169a681c5bf0c1d33fe096855e997f0ad41984c9187de183a634c0c319fd1dc604c809705ea0c1c4ae80f90a7e04a2088c05b00be16542c785eb013a026c3a986b90222296c37a874d0d7e) (ReplayFast.packedGroup 6 0x283c4f385bf14aa1b64523871906ae059429e8547138a27d44eb82ab07f2212c26684d7140229a42b9484b8dfa334c28e484987f218ac6b748238ea61d5451247f3805e00cc28b475f92fa1d7c3c0c6bf13191d7e1168425130a2ee44c4873d0c4e1d6468f422d884a26144bc867701be027404b857d12da133c116897d0ebe189c31a89690d7e263439f88d5116a212c42b8cb909f11d7e212898501be25f433b857d12da133c28d809d012e352c3af83bd0796154c4b4864908a51d7e33b80df0afa25b42678425130a1c246a588b1116622bc1de83cd07960f1446288b511a221243f9886d10a613ec061896912fa248404e8099012e0234472851d0a3e16ac2d683ef01ca0284251815b089a0484200865105ea208c4b088bf0f021d7c02c800d03a60d2c15682ce845b19dc06f857d12da133c212898512f208b463188c3974e22ba116c425130a25e4314822d0f7b30cc429422d8cee0fbc06f857d084a146c4c288c30a9e25e4314896d099e027404b8c631a9622c41de83cd118a113442484fb130a25e463188b3116a21b445888c50f7a0ff41ff851f0b5616b405081970336105c2db8921011a239433184c312c220fc42088bd117e1d6c3c58781001a01dc02c81ef03a20ab411681b294f70aac1674a6589f22bbc2f948c392f2230c4b648cf86ee0bca461c629099e318c6a588af077a234433e8b58884b037c461857d12da10944be86771a8a25e453286b9119e1dfe3bf8c4294cb037c461857d12da35144bc87570cee10944be8cdf0cbe33544b448cf81be230c2be896d1a8a25e433b84cf084a25f4560865f14ca25a2461ca7b1186152c4ae8d111311230e53d84250cee230c32988cf131a298e3aa8718919f19dc2128a7b1186194c4be851b18be25a41fc89890132025c03d807d0e7a347436b873f0b9a23544678603116a2344287885710d2148c2d680e5033a3562461c9890a3625e4531897d0b6e317c4b483f91186183a62fc65f1ad5230e4418885118a22d446188d50e7e2634624c6b9182f30844c04c098d0a1c9a531c97d0c4e18ac5314bd583da1852531cd6b12d119f604e809707de0fe433e4a5d856a0bca212c6b70849293e2a38d5091032d8427c482b916a212a212c647084a2b044c487191a461db63aa8c3c8e2b0ad438244258cee146c06f8111013a025c474805f10561bfc62485d50b9625e405c8881149e15f41f584250e2a1c6c30f8c43089a2fcc6b085508e2b037c2be896d0132025c38a81210ed9293e440805f105619dc02d85910b9625e404d80970a8e25a45ea8c430e2a18e4310822712c1220641585cb12f2302433b482b9056262402d805f0b22152c68b4879916a21e2415c6770a36037c474892500be15f44158d450eae1afc4bc871b131a323460b870509de298c1f5888117e62a4c4b0488181be19dc2be896d099e0fbc5d1482b8c8230244bc467781be04444b884e90cee261452e8539149e1c14173882b12fa191c312482b81be20ac2be896d12e219dc4c288810a8a25742748a4f0e0a24940888a5d00f203444748c5f130216fc6bb897918ca34a26bbc82b0cee35d66a289849a5315044b48c410c56319c2f94a4f92e2044433b898501be13a452e8539110215044b4854512ba20ac2be896d0b6a31244be8a4f1aea173c6944a4f8222037c4b884e914ba14e4474892501fa293a6bac4e90a7231244be85b50a8225a42a2895d12da01f402f8d751aee34a64bc8c410c5631942f9887b113e213406884fe989301f402f8a8b0ba635d252ec9710cee26144408541124a01f462483b514b9312606f897109d20444694870494bb2974209488181be25c427481110cee261429883ef0a660394415857d12da342407e895d1a521c142da8a8b1afa25f438e871905ea189c30780d11102067462481089afb19dc4c2875710551eae45a87aa9a5334a46be8ad09aff349c46b4d7d876215e2682c6810af120ae4b88677130a037c274811100b6017c2c8853d153a14c407e882a988f194c38f482b931214f468484e900b623a4492807d188e20ac38f865f16fa037428a482b92fa016c474892500fa0c3406e8961174a145446383bd16fa22d46a8887912f21ebe2db862d19f91dc645a882a8cef25c402d805f0f5e1dc433b4bc78a7634123b8c7710b2119de5e386770e0e1d626bdc64b12c119de5e3898d1312037c274811100f601f438688b11166231445a88c311aa1c9c3958d7b06761b5c3a08361163a32ac4b28d290cee0cc26bdc09d01361a1437a86b70c7e260434389789ab705742d64cc395c61c2252ec0df09d20444474892500fa017c206861f0e0a29746ad85790d6e11ca3d7c0df12e213a408887af0a7214cc661840d15a2187c3824cc381be13a4088892500fa330c2a18413076a0ec43828d290af1330e4be83ef178e037c2be870709d201ec03e895d0aae306c20188b715a2227c38286d7110e16d42e68cc30c1d1ebe06f857d12da25c407280f912ba306c183819d117221c43d78d7981a20422693ca730c1d311e2748a8b081a2f665688704978f037c274811100f201f402f8bd90ea61ae466586bf0e9e25f46938709116e227c443860f07de14e41bb82e5188e2f1a5ecc98901be13a4088805b00fa017c2c88bd90e1222c445b88c5113e230c44386bf1a4e1ae44be89810c1e)))) (q (q (ReplayFast.packedGroup 6 0xcc26c5c6650e3d08860e482209b1313a43824d8587de36126c3c1470321361625d844a9b0708ac19c4d818cb61c6a6bec4d713c935de1ef860296e71aac5b94cfb817e33ea6b0c73b0dd61ce2410c8bd104135660ff82ea910b22d444286109aa3080c1794d2989c615f439c8beb1a4715c413b8165150a01b268fc5cb0812189268ec62f07f21c2465e85229a03231c4368d5b0e5532062eb8c80986b12dc2084bf186ea2a325ebc291049d2d2e2c3858500d92cde034806b06b12cb60c78380960718a43858add0c292bee1a089c8952b2a5454fc0330c0d29fe2db8bf09167228c37e487b8a7a2cb2427c4190b551fee0ef8604888b1b143aa88b30a3611142ca84e90e9e2f5c363837f0115111635f87550e661ae43fd884f002e006447189450ca61a9c38d87190e6a296c29e817117be11141aa858b110e124c0f2821d0de9213e36288b30eaa2bec35f86b90ff61b143aa8733116629fc59b84450a7a151452d86a7141a280450789c513ce266c26885bf0556034442784fa90a7010c5a547fb8d8a1d5439988b314ae21ec29e8719165a2cdc313866106761b1c3fd8b0310a521ee52b86c50eaa1ccc459887b0d0a296c22286c70ff6214c49a894112720f2c26884f9109f213c54f8871115121ee36287550e6622cc43d86c70ff630d4429487b8eaa21ec620c6611a2d30d652b8949126a250449c862b16a921ee59b853d0eaa1ccc2228a5b0d3a1a1445986bf0d8e1b143fd8bcb10f52cde3aa8733088a340452d487b94ae21ea596c4e117d22c6601780330a2921ee61a8c4103ae17c443d889f109a0cf4534c9bf137a270c411c4d114d51cce2a08b36888b1b1c36286b911661d5428d84450e66165427485810e9e2f5c0458187031615e429c83b108e51cce222873302e2208c3aa88b30d8a1b1c3fd86b90d7e0cec534806b00c609cc58c8019129225342df8b2d128a194c44387190a162f7a596cbc916052c66045859f0e9e062c54e858a960701040228935160624b2534c44502e20d62515c1d707962992443c6530c1511163aa88b30d8a1b1c3fd8a5504ee1a9c35686d90e361c6417a8545088a1654274874f0ae6061c0b28a2a90471d5445986c50d8e1fec330871b0e320bd4188854114d2337c13b87330d4e0d640b28b2d08891fee15482ab110d11163838725088a1ae435f833b0ff6208c5068a011336283c06885bf153e2c6416848238d7e0cec1e588231406267426880d115d213e266fc7350dea05c4669c27106b129a636e8a6896070bdc6708b031271310652b8c3505ee32344f48ce113b130d652b89a9135e2d544d54c3389c214f42894b5587962a7c2f78a6d114d29a626584930e6922ce3aa851b0cee1ce419d8a550d0a35144bc86b9130216e436c871b0e320bd429e85450a823104632896d12ba25a42fa80d1116621fc57e82d091670aac37c82a90d7e1b1436388870cee31146a28c3512fa1a144bc81ed079618ac4598610910f221c42980410086233a429c08b14fe214a443c93114d1214e2cf874e90471d4c52a86d90e360bd434286bf0d72295c19d87fb0c560f2c67085ef10f6227c3fb82d101a20c344c747fb94aa1ab419d86c70d8a1ae447c89351326291c068816505a2221c3fd89d5102e134442884fa888b208c36386c50d7e11145aa8a550db2215c61987190a7a27dc35f86c50d8e208c222885316aa295442b8c330db21c6429e8901148e0d5c4e082ab0a8e274c38d82f50d0a0cec3158c8d061a26b2646c1d7191a1d72619c95113f6022c27085131866145a65cc951011530ce03f853b0b3e2df43a78ba7831614e25aac6c70d8a278c49c8a6981161b7e2cf837f0e9d111635f86b910a6295c36386c5088a27ac49c88fd12d624dc47d89e9011629540b986850d5a291c0a9835702ca26fc155888713ca135c36f488794d20ede2b98575076e11ca222c6bf0d72295c3628445110e295252bc5b70b72285a443c8570d5a138c28b8033172e291c424c1650aed111635f86b90d8a295461988570db209dc34288230d8e111428b85190dfe1c0c27284e7109228644a4890d0e36152c2a38021148e0bd44ce89d906ae09441868bcb121a07ac4d981c703ae011c0f685f116aa0852424cba70e36151c443884911f1221e2a382770d0a291c1ab8251110e212466f4887914e227c43d88871972184430781ed07f224d40108a57154132e61868bca974f1a144a889151306253c4898a1f140e022c523817302a60d5c4e582ab0dbf1bf445388a3113e231444a88550cde19c455b84570462334a222c6bf0d721b1452a8c330dbe1b64342833b10461b1c1de8033148e054c1ab8cb9174e111438c89511306253c4898a1f140e272c04582ab02e61bf4453889f10f622542fa866f0ce2076422d845719a708d4309478b917a1e2a222c3bd19a6229c44f887b0bde17d431681c9088a27745e58d17861a1c6a222c5030a8e11141e989b70452088c0fc82db18d5334e66f854719a6272a66fc9bd19a70aac37e4cb9877a28644e387190e36151c15582f5061a26cc5e581d70bde323657282ce9867215c3568685099a135c28b83bd0066291c5cb851302ca15dc5ac8a03174f0fe43158ac0972f0eac2394b59940e151c4ea4ac18c1e22ce5cb85ee90af00bc0b68a4690a7208c36386b90d7e28444a28909141a) (q (ReplayFast.packedGroup 6 0x2096200800d104937ee6ed89fe9bf324ec4b788ff05562b9c40c8df309f216dc17a83cb13ee274c326871a9bef282c6facddb135d37ce1558ae7168620641698a7b0b7616f406980cb0686294c60f8df1879a13e26f0c74f1bc137be2308ded8ec620da6f5c2ab05fe18dc0eb870d175e352c45888af11720f341e28ae7168620645ce886f193e0b3c2de851d0b56034c0658343007a02545254de9903216dc4fb4de793f21b244fb4de19bbe37846f2c9b71422378e6ed89ca9bc3377c6f089a7138a18dc5dc4de19ba6377e5138a151236255c4c589bb139e27fc6e189f11416075c26b870905fe0aac4588d4b15ce2d0c40b8819079a0f1427d82cf0abe16f405181571bbb0d0c5254ddb86ce237c6eccb0b0e85375e3da8a3c9bab135c28f4dd385f637463868dcf915e37365708c7a91bf0cf446f4dcb8a2a0ea429a4dc98b3a167c00c44ab895612d42284dc79b760ed429a4dc580fa01e42d34dc3942a18dc4dd4dc196e601b41f186089b7f0a4414a81c69b7b01fc04185a29b77011402085349b3312d420a4cfb8b7e18424acc959191b288c3438a14953f06240a549599446251450a4955817225e24a8ca57129b1a1c2f74949913a21944a2c5b90bdd16960188a9e8b43169404385a09283020c03f85a8927b13942ec87049273025c02a493599d62642498c51502de1442496c4e70e0924a607e82ec924b01a40a549238c1222ce0db88b29233075c5534905861e266a474c54711c7193438f48df85560bdc468c1d7059d231615b82b910e522fe2a388bd8cb21c7a45ac19d06060e52459c26b03c922b60ea8aa0915718b464648a9884a3112010c9010041229e47e88a6914b246445248a1922a228244fc91d113d2276488889c90e723e4439487191da21c2433c90d10cd2196484886490c323c4430485f91ea217a42dc90510b5022e474808a908723a4421483d91ce20f201fc02d007d00d647080349013008c4044055805a0152028c02d00a1014e0168052804b023c0124049811e0122026c08f0099009601b8024809300dc024404d806e0132045c8e30115006600c808a802f005c0454015802a022a010c93d0041229e49c8020914b255401048a192a2008244fc959004122764a6802090e724d4010487192520082433c949004121964a2802090c324b4010485f9262008242dc9410041210e4928020907b248c01040818102008203fc07f0041011602280208087010c010403f807e008201ac0350041202646f80208107020c01040418082008202cc80900b10036404800c8efb20243be407790ce01da3b3c8670ecd1e76433879c8ed322743b44765913a1d9241dc89d10851fb644e87ec8ec722b43b147c3915a1f0a3d1c8ad0f451e6645687988ef722b43bd4835917e20d23ecc8bf0fb11f5e45e87d68f3f22f43cf47bb916a1eea40cc8c511650e9e46283a6902f231443047ff918a1ffa3cac8d10f291e1646887849007234442f4267902e099a0d9c81703651f9640b88028f63205c3d8448790e2121a059c87101651f8e43888648fc321c442d4789913e1e2237ec8ab0df91efe45486fc8f77229437e479591421bf23c9c8a70df9172643985c8894f20f425344879076121a1d3c819074d0a263f2828884cf1f8c13347898fc2099a0d9c7bf03651e163dd81b281671e5405940778f2601da02cc78900b11e0e3c180588ed31e1402c400d8ed200323b3c76700191d963b2800c8ec71d8c0064ce18c723382560c5b7158129fe3158a7e8c3b175430e4bdd80322f7261ac0451869336e05e8cfa99130c0466d4c1d89e230723adc0290eb52c0e2db8b02837706ec6444c5f8a8e317a6c9c5bf0c3135461888d9897e301145f84d1f8c86347a684c2b71aa1332e1888d928ebb18b43ae4a998ea6332a150c0930541035601380d483b700a40ed40ef807203ba076c03901d907ce01d81f283eb00ec0fa4401807a10021e8c02b07a12a4e0158a98879f00ac1e7404b8bae2a4a012c02500950126012804889870254261404d804a0132654c5451a112df60228b7c97bf00cc5ef4bdb8c9e32a254dc03317b510560228414882301142084413808a104a1f4c03307d1015601f80548997027426540dd805e0372070c02f01c10a9e04d82a6834302640d04051807e0142029c03f00a5095e12b8a9a951b01145464101808204021f2c03307c9038e01780e283d700c40f5419f8132067a103c043040d0fae01983ea87cf00cc1f343ed80660fb20f4c03103d1079e01881e683cb00c40f24d95805e36525cbc48b172d0d76019835c8f83196c38f475b8b6e17042e1800d03b61d6c45e87c09b73067417c838e9b6f05c42c88db580d60d7a55cc46d0d05228e46288a3157112b625686f4976f18d45db4895913e2252397c72f0e1936ce027812a8feb22d43fa4891918a22426d8c189066536be12283308f171e2c03b4dad87f2340a6d5c4bb0b6136a60c985b286a70d4c3954da7819a0d4c168478780b2219c3c34da589ae14726d1c6f70bdd36863958b0d10a9367e2db89e6900b201403b4c39987200326cec33b0661366e19d80c305a1207642088bf103936663328d978a9a1c8a6c8c6651b21365605b816301c106fe0df81bd0661364e027854d025136462a6871e9b1f0a3419c47218cca150439046a589861a9403b4d8d8496) (ReplayFast.packedGroup 6 0x16fc7054e1189ae0aac27a836705ee0cf43a188d511a6236c3fa8ba10f761ffc3b98a7b05a2147428f831b1b7200a40e580a1007a0e8c6fcc1311bdd17260be85c9144a26e46fd8a288b93177c1558df9144e246c4ab89bb13fe282c17f84d70e1a22c44578b4310322e742da851d0a3e0e8c19e8c2305a207240e580a10ece32c47088a230b921a841fc860907c2278270bc1790ac538462df863f143937e66fc8e0393f637ec4d64df99bee380c63d88d5166237e446a8b311bea236c3b98e070ffe2d0c15584f51226253c1b382f7067a36e4168831b063229ec1c68131026a069c0e9829d01aa1e5c3eb8a530b8a08ea706c4e507b60eea701c2ab1c0626bc26b8e0b9032384a701c2ab1c0e206426b8dfb140d179e2e5860282fb168418a85e702fa28547018a1118f6236c3b98367067a36e44cd854b120a1c72701c9b11bf7373c6fa417d8b420c542f3817d1bf6289c4dd88df14ea2f0a6fdcddb1bef374c4db417d82fa27fc6ed89ac82fb05f46fb4def81aa1d943cd433f83aa0cfc14f82311c2137b62a58dde90d304d4525417d89ae0aac0be89bb10d220647034869925623bc15584f50b7616f41b3833d0e86235446988db0fea1ffc3b9831b1b7204c409a898f14a6152c3cb871d01aa0bd4168417d8556135c38381d702fa21a4514874311aa37b43dd48698556135c70181d709ae1c1c2da85b910d2161c2128ded0e8624745118b4b11be1a8c3f88737100609b42ae84550d0537b62dc85bd0b7616dc26b88d511a621e45d088170a3a157c2ae803d165604d46f68dfa998b30e43d080ec82fb0aac26b817d1c0524d63cc878282fb37fc2de85bb09ae1c1c42a886b0a3a147c01e8b2b02fa02442d584a311be0d8c3f88a3d100630e4054855e812b151c32687188123025404885b090d316e46ed8a2310431a7439a45e78bce0d844108869137e23cc49789a7138a270c4e084d1126a272c17f86370e1a352c45888af07960f145738b9d09f6034c0658a69902e157c70b855c926b26fc4e184d1126a2b9c53484fb01a237844c84935998a270c4e089bf09a2075c42a886b0a3a24d4187871d0e36153431389bd109e299241dc7b91076130a662c5b70b72271c36489c892eb25d400c8015002e216a434c869198a279c50889071362250c4fa8deb85fe0aac267870d116222bc45c8ae710322e746f3c86f0a3a377620085aa998b33144d589e513c627b426b82ab05fe1c344588e0b1031331666289fb135a23fc4b7893b13e60bfc0eb84d11bb933162678cc5120624fc4b989af140e075c17f8ddd8e1a37cc4584cc58556133c6ee89b71bce1e546624de79c1a37762678deb1bb921a66f389e7120e250c4fa8a010556133c70e8ae7102e206427d84f90aba0e94065847d1c3e14745ce88690b5612846f74e2187a2003440f4e1f89f211f427d80cb074a250c48384a51bdd387626782ab10aa21ac28e851f0b5616b40bb8e1d0f2a211c27d84f901a2032c1cc841909020f4440d879f01d938762d584a31286241c1d18401108e200c2af855d026a11ec6f7ce1d0b8616fc6f74e1d8d7e2832200c3a3094613ec27c80cb083212042004de79bce26ac4f289e309ae0aac7018e0b8b6e16e44f486c913d5379e70589f309a20aac70e88470f2a16dc2dc8de69c3b13ec27c80d10796265c6f089d29c17133c70589af0556380c2db85b914061b245024e0b899e1c1c1558ddd1c1a1efc5798e0a9c1b16dc2dc89b30d9226d2705c4cf09f613e406883cb131e26a46f0c54d1bbf0c3c38e48219bc220846ef874311aa234c4158ba11662382c70e8e1f09ae147428f8e0d135637d44f64e0d902e2acc27d855d09f202841d083cb1c19387e4fd8df5135938765088df5136138367068e1b85562062705c9af1bf3281c6fac2ff0e1937864df89cf11e624bc4e289c313821d0c70984d111aa2b9c40b8ba114d21dbc64f855f0aba105c1e280d30196385a410ce0b104227d44ff89ad13e61d0c0eb84d11bf2234a410c821141637d45004821899e37844838943142a0aac3a188d511a623644158ba10f76205c43784f9193e14741d1855d0b5611f420c80cb104137863838de10e8637744dd4de18556133c46a88d310562e843dd8817156614742ae84a51049179e6f0874f0bcd3866401888f17de19c22f3c5e7137e273c479892f138a270c4e084d11c262b9c40b8a6909f2327c2af855d082e0f1406980cb1a6e385e28e851f1c1a05e440c8137055a38563b187b69c27234c39f4e118d161e22707c30f0e3538362db85bd1bf9179e2f38e0b93e2279c6ed89aa9bf712946fe84610c720f2423f85f68bcf0aac2f38907128625dc50a89f51402135c7038ae7102e206427c8c9f0abe15741cf80d1019604cc23e8e090a3a37ec410c4a508030f4440d882114a6170c2004e098fc2236463d4dfb8a3a147c25284190b5621a4570874306da1e422f3c2ab1bee13446fd89bb12be23bc4958e0715ce206427c85b70796179c4d989a91be619345a34e0791a631ea702c81911a537ee3838dfb1bbb13446ff885510d614742d58b2b05ee0254251803d03ae134470285bb0b7a2094423885110062bf42af855d14f604c409a847b1bb920962de85bb0b6e00f427c8c9f0796032c4124e0589a20aac701c6fd1c032bf446f4dff9686237a6fec03d094a))) (q (ReplayFast.packedGroup 6 0x1eec2af855d0b6a04c409a813308aa376c5088267143e1a8439b87350d0605c413682910b16093424b81b70c11099e1d288d3102e236c5f785c708ae116c3358c3914a6307c51e834303a60a6c1334421884227946ed8a011cae24145024e5792e624fc48188d910de23543fa882b05562c842a285411332275417e80d105a60b440e481cb03a60d1471c8c1f1ca6387427e8a03077a19045e74e5389a613545294e2d8c722a8a210cddb0842236c3b988d3102e1ffc46a87f505560d9c19e82f71b720c6c53d82d106320e345658131026a072c0e9829d04761f7c3ed879d01aa13442ae87bb074a1d8c4a1894b120b194c716442191b61dcc46988170ffe23543fa82ab06ce0cf417b8db906320e345658093084215144ca892709a22fba210c7190e3a194c4824125935626bc2688e53136e31ec46a88d910562cc443784fb09f21c243868c1b0b5616b4061842105ea263c0c989a90a8603e40924e5386ce0cf43a188db0ee636e44c78e3f8a8a377a6e7ce4910322f1e26f8762909f213c6e7810505562f1c72982ff06ce0cf43a188d511b61fd45988773059e38fc3854e558d2e016444d4e539bb6284429e8c7b0e3a236c3b98e5186ce0cf46dc8904978f213c6e7810513620d9c19e874311aa236c59887731b72263c29f8e51136e0bec5e3870a9ca3377c4c74e0184761f743cd4bc78c6a18a44d48bc7136537fe29e8718909f373c0828a0b055628a44dd898d12ae246c50a83151bfe289c29e8e0111be0cf43fb87f10ff229b4539886f160a1ccc50e884f13c121ee45a830f1349213e29e871d05ea1c6431381d70b6e22ac3ca85f30d0a121443d84df09ba1cd40b8835904aa213c34b8615112e07bc5294e018a7a1c64700865f13c13806270853d0e323804727c6471439380638c86270e3a0bd47278e0110fd393e0eb82ab0b72393c441886b0be6213c3074e4f967a2d0c2f98c6905a537fe50a89bb1b860bfc3858dff11613936270853f1c9703e42994e498b8a390626e88189bcf07c40f78a3e9b9f379c0828dcf123a289c4c689bb1452282c0be82ff0556288c7208a1d0c6216fc38588b11032137c26e8a2713760bfc50e86310e1622e443788b116862cc415582ff12ae246c27a833d184634cc16881cb14a61e5c06a8e47833616b2720c9bb05fe2f1c4f08cbb11622d0c31f8e409c8b14fc2884e418b961a9c3028e378392308a6e7cde7020a38dc4dc8a2505fe390450d86311b9e1c2a720cc7b11aa2cc4385863b178e277a71bce3718f6235446d87f519c62cc43b98bc3136e0d9c19e8e4105ee0e341078a7a9c8738e460f4e41867a0d9c48a8985136e05f417b8a1f071a29ec1058cfa9c7313042d54e379c720d9c3a188d511b61fd459887731c6e172c5e1833d136e0bdc3538a7b0392181271bc33d143226cc71b82fb184638fe107838c978f2f1c56484b9031a169a71ec6070c0638ee13a81e49c73189c1b3874311aa2cc431f8e37943226cc71ac2ff0e1538ce07c82ec9c070d0c6f5c1d3059d379e0828be18a7a2c820bec6a102fa2d2c39a428989be13740998a3e82fb1acc2e6873704e609b4304868307b612cc5f0410582fa177c144810513de254c48b89fd14520aac6eecc7b0f13133c46a88d910562e846f387ba820b177c0828789144e246c4ab89bb13fe37ac4f84789820a380c0828789135e281c17f8c868f130aac2ef8c7b09ae235446c882b17422cc43dd886f0a3a00f43c4870d05fe26ac4778ddc9c6321bc2d54789807a2cac6ee89ec820b1e244ff89f11416133c15586531c5a288c71885bf109620643ca83ef07f22154435884713c2147c2d585ad09f613e425d8105077a11242a689a49c630aac4ff89f1099e246c38c871b061e26942a880d1082e327c4238b9d10061e5428e851f0aba17142e380e71bf938be40088631c132fbc18c47899c12278c4d688ff12de24ec4f984d10556194c71689f91c3a27dc63d88d511a6235c41587bb102e13ec27c85c50b8e2fbc2ae80d301960ef452984570cd62f3c60f81c906860a7c3c44e098ca638b470482ab13ca28142678e1d14061c6c17a830f1332034463d88d510561fd427e82d3077a07245e74e2d8b9a1a8439a87370c06125c715c1710b1538a626b8e2787f22e8a704ce090e360bd426b82ab0e0e147428f803d16561cfc46a88db0fea1eec3b983a306ce0cf41c78a7b05a236e40cb81a9014233122e4c7650f490a260be85c9051228a432987190a960d9c19e89a31c231d0c6dc84878ee6236a144ce11137627fc50582ab09ae263448e8653051228742438a230b7e212c1fc8abf13c1121e2e686a10c0a1cd439b827316950a2626b82ab0ca60bdc19e898b12ae246c2e587190a96151c4d289e1033a011c7138a231a661eac3fa8ba10f7604345e68a7b0a3a17142e380e901ce03340e481d307de0fd461c8a530c0e181460f8625147a0ef43428457098207b41b1829d046a121c1444e278d42180c28587349c4b194c3024e119c2231ec46d877306ce0cf46dc89970a962c82708c2ab09ea38444d78e2386ce0bdc19e874311aa234c46d87f50ffe1dcc70fc2d1063636e41c78155014605d409c80d50f321eda708c2ab09ae3844477892b06ce0cf43a188d511a6236c5d087bb0ffe1dcc28e851f06320c6c6dc83a3036204cc09a8cc49c3b) (q (ReplayFast.packedGroup 6 0x231c46087f50ffa3a0c18d4e85974a2c9c4604e8385560d1416880cb02713a0626a80cb09f539fe2db8ce09cf721bc2d64acf8e721cdc3598a6081931e2c51e8e7b053613e41e683c5183e032461c47e5879610b212cc5bd0b7630e2082c1050fca09645678a289cfb304c73dc4d309aa30e273cc7f915e61fdc5368e5e9cef0ef43034e758b9a18126e8c78b0f1e1d8c1e18c1e959f26e417b89b90ab2374451283670e86235446988db0ffe1dcc5a38ace9ce713a42a28e4a84b31f9412c81049ce3034c0658c1f0f06294c3bd81ef004a08521fdc89b0d2d096612c89bb05ee0fea427c33d109d2f5646f8a148b93133c4ff43fb93760fec51382ab0b9227fc5ea89a501a20cf416887f915e6327a5eac9bb07f6289c187871d0e3615344f08bd503ae194c50a4bd5867a29ec3fb87f914da2bcc3298e5f14291726155833d1c7e2694068819d05a21fe459d8bcd0e6627821fdc98b12ae246c155855905fe1c3445888bb15ce2d0c3ff8773068a380c19e8c2305a2072c0658e6f07f62d1c09c831a87f70bfc38688b116860aac4c5895712360cf416880d10196308c0e58e03068a22bc5ce836306ca2f5456589ff099e147c28e80ed07f61722737c7b70f721d8c1e1876897ab13a417f870d11622d0c155898b12ae246c19e82d101a2269461181cb1c060d1445c886f116e29cc1b0836306ca2b2c5ea89e11cd712fc2d54bd581f239a42a18a1d0a6a18c41f7840305961c1417985b517a90b2e15b82b9113d096616582591cd60bec4db4e6d81f239a2735c2f704b139a62a1840b0a69024e101840f1c75023e0478093042d397e1e5863909f21bdc5514acb8e1a22c4573878b0f1e307c1e1876309aa032c14d43c389a60f0c27c425985962b2c12c4dd789f216d41de86089597156463d87dd91aa1fd4701834505562b2c46d877311a61ffc5988367067a2d1c1c6831b063229ec168829d041e069c06587090272253c3db87b90ec61f745a2823a84b30d9c12c874285970b2c17b8dd69953257465489709baf0b2c6eb8c7a955304e4554823a9baf397c1b78dd69cbf156472f4e678b7227e2732c3cb09fd398e2a288ec9cc307b467d4e5f91aa234c3ff88db0ee62b3a72ec6a71211393e2a08452959f1fd41a282ab15960d9c19e8ddb1b720e3453d82d106360c6414e829f0396032c09c87b70f721f7411d8b450ec6249c4a1830f159d2d1626985c50f75213e0688db9168a0b4212cc8db0ee6234c3ff88d50fea0cf41b3892b12be156453d8b4704b2213a165c2cb06de1cfc46987ff11aa2e8472782f505560cf417c831b131e05e438e8545135a396e267851e9c9f0b2c1b7873f1baf236c3b98b47867a065c1c742cb8e7e234c3ff88f112c20aac16582550686298439a8b4704621a744da425986860aac12c8b4786ce0c62165c73f0596189c5a3892b12be1564427c8d50fea0d1446d877311a61ffc1558367067a213c1c6831b05a201d43f6c0a302721ee43f682a085971cfc46c886f1c8e0b2a477c4cf0f750b2e6eb873f0ab20b2c17a88d910de234c3ff88d50fea23bc4af82ab06ce0cf417c831b05aa263c05181390e3a1ee42a687691c7226a2165cdd705ea1cfc46a882b05960be44c7871d0a8a327c4d64dd78e7e23543fa88f112c20d146eb8a7b06761ce439b8583148d0d1615583451be7034c1684dd791a61ffc46a87f510f224ac477895f055615641b3833d109e0b4418d831900ea032c0d381390f6e1ee43e187dd0ed2076c627823a909f236c3b988d30ffe23543fa82ab06ce0cf418d831905a20e34051813904fa375a3f2c1050fca213c6f98a289c77006400a80429c4719c423f86749be726e451285591be5387e3038603036a38ea6fbc5cb0c7e18126f9c2ff1be5213e18a8df7123a26344dd89f1144e138c2be82ff0e721cd45ff833b04ee2ab450a86a1109e0d62691c2ab06ce0cf46914df7964237da556c1d70c6e2ab453d45f783ae17da3f2c1050ab21f9451489b905ee37ce63d8d2991b61dcc46987ff11aa1fd41558367067a387a3f2c3150fca26341d289f08fcb1f9459089aa9a470b4418d838d1b720e3c0518155053a03543cc878e97ff1ce439a8d230ae52c8615585591c45241635187368fcb0c543f283a58afa1ce439a827709c61fcc69483a50d421ac4036884f82ca05b42bb8517109312c45cb47e58afa1ce439a8277062a016c1ac43a58afa1ce439a827709c61fcc69483a502da01b45428577016e2a7a1d2c27709c615f43f985130a2e151c24c83e700da0eac424429b97fe1c32092c7e511b50416155884f020a049448d8957131626ec51489f11416134414d8a2705fe1c344588ae71686206427c85b5074a285461183bd03921a9c30443a583ae37ca14dc9f109a226ec4c5895712360a6c50a8bef134a0bf41d2447b875214e21d2c4d10556108460981cb03a6211c57388030f2a21ac2af855d0b5604c409a83a508f6292a14dc2ab03ae24144d285450e32237c3f887950b6e393a092c84f020a0494590829a9cb30bfc701c2ab1c05395e16986f709ee17ca590cdfb02490a6e14d89ef1412289463d84d111aa20ac60989a30a8a376c5908a1285370a6c63d4bef8a8a2c82576c1cb03a63142482c2fd084303445768c128537234c40b88d505560c5421089ed1226253c4c18a0709a2) (ReplayFast.packedGroup 6 0x1ca2781c5bd055a2062780c34705a22bac27d4eff8baa175c44e4efd83fe0c341124efb818a0abc1684ef9869e0be43fa887905ae0b3c06680c50df20ab42f885f30d221a4c1e08a4a9def18dc3854ef587ba3b72779c01700320102556c2ff15593bc601780330a313bbe29a8eed896a2df2572cae51d413bae1f18af49dd313442af4ee78d4e2802772c0d1183629d653a82d09dc7133c28f8ee1997a1c3276fc0d102153aee57987be97f30be45fc4eaf886a0ea41f34eab99c62e847014e8795d613f23c9ca6d0f253a0e01b803b1286075c10a4b158d622c52047c08f03ae25da214c3c7085139be01e80390a41390e02c88449c070fe46fac60f0dee14726ebc6470e3d37461818eaa86930d243954bfb856e3aea5f7c86d1a02390a1c9c303033a0e4a5e2c5c303de184248fc511097b0eac24583e6820b190c48f405580ea26ec08282f71376015450a83899d4a246202acea513763a5c51384bd13e2246c4dd8aa703962e94463882b068a262c7018957068e0aac16880cb1cde23343b98ed3134a030c75e8d0f032e0e241c6805506c615346e884bf13c10e264608803118e20ac14e83891ba23a1c25084d10ab921ee68585b2897b26ec74b8a27154e07241a382ab05a2030c25e89e11c0621ec2a58d11134921ee06183471376262c4ab891b174a3af446588cd098212fc43787731c8e16b402a8761032e0a7451e44bd8a8e19641f08bc50c0d041603a810514521d5c25e40559376263445a839510f626940c9812b117a01525eac19d01a92bb61b18612897b01d44dd8a271bea22c45a18bd500ea28a45fd80751376289c6fa88b910de22c43ff8b4315ce22bc4f8891b05560bfc19e82d101963abc4c58bef12ae308c0e58e6f03921a9c2d685ab032e12f46eb8794897b308c0e5833d1d5e2fbc17f82ab09a22bb474184bd06360d8c5654def8b9a1f725fdc0751376289c17f8a290e1a22c45a184f512ae246c5bc89a517f63b7c5058def13fd3b7e29f84e11376289c17f833d155a285415582d101861c3428a88b907c221bc49c85ad032603e40914def867a0bfc1558bc309ae22c445787951686205c5ce8c2305a23b0c28e81cb1d2a0e8c6f74bfb934a0bfc19e82ab17f614fc76c80c305a229d46fa4bfb867a0bfc1558bfb10da269427a8957123627fc5e188b1115e2d0c5ce8c2305a2072c0618e951db215244f08e4701aa1e5c52983f187e23b3276ec4e10a76144276dc53f0a253b66271857d0a2522f62a688bc9b9b37344604ed785f231d4689880c9dab1814304865907c93b4e17e8bf896cb2d9416840759d0a01d26bfc3f71afe1cfa768c3e10a293b3626c851c9d7b2e9468585aa909f0be44274cc582d2067a11dcba10556133c28e8e591cb61eec1d181790362331203ac23b020a01d43ab89b89c03135c40c423b80ea041411d875713de0bdc1b3884f1346245c4a982ab1bb61d0c50986530f1227f4694c30f1731341e267851c91c715344714b2181f21514683423b855613d45908d2912a6245c5048367067a0bdc3a188d511a6236c3fa87ff0ee629ec1688e0306320c6c765838d039604c409a829d01aa1e5c3eb8a531c9208ea590c4f5164134a603a87570209348e75e857080eb041403a87250eb1331e34d860280eb31ec66389b705ee01d23cec60904cf22cc341407580ea041463d8cc713da260c4a78913144a26dc469881711aa1fd415583450f3a281c26888190aba157c2da8455026a04cc1338ddb143e2844350868311661f7637086048f3b31ec03a8cc713da26dc2ac87dc84170ae4382407598f634a43ce89b7144a281c7668ed114320bdc4c1894f09ea236c3b988d30ffe235467187f50556380c1b3833d168e348c18d8319071a29ec1688075026204d40e5820f0416035467d8e009da326dc46a87f5067a0bdc6ed8a7b14220724658c63f0b9632c2767ca1f0b722842766c8db0ee63b2e1b38dfb867a36e23cecc7b11aa2cc46948c1b09ea37ec4d788db0ee6234c3ff88d50fea0aac17d8367067a308c18d8319071a0b4412e8131026a09f415080d50f3a1fba694c55909ea31ec66389b705ee34a2764c2b71d8f176c3824ec5856e29e2761c1310abd3b06023842c9d7f06240604ebd831215da75dc20105d53ae60b180b701b93ade350873a9d6b0cf418d4eb383960b4a758c6a10c11213e155884e9d5f0bfc3868a7506892fbe17f8bee87eb12fc1fa842e9d5b1a4c4564eab86ce31d2754c3090e1931d61a08c749d4722c4744cb0d16390e7e72f83cb0d22073462884f8820b041474489bb073e27c475189bb073e27c45d288cb10de231c598870d144e37b4753cceb1349247e2e58b669073138428a446188c220e402c891f00193a8e17f82fd1d46289a752cafd119a2e92054c179015204e2751cded134910ae25f83f508553a862db862d0be53a7e57c82d09d3b152c38e4e9b802e218274cc017114124d649a80d49d2f0bfc6184e958142136c28f4e93897e16c2748c3e10c153a3e07c81269d1b0f842884e8b94f6380c0e58a4a9cb3136c054851e97df2be472c439f85ee2e944638b310fea20ac4c5895712360aac1a3870d14f60d1470182d11232289c0e481cb0196034450a89a517de27fc267876f0f760ef41cf85b50c0e294c32c8c1f078e2782744c1051d0b0d9c7424e878556))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9445248398a7e20e27bac24906713d3e29f8f4e9ee71f0c0ed4f7186c229f27b7c24906f20ce27b6c24f066d37ce1a68df2965f1c34597838e9ed71f9c15045e18bc21c2a7b4c5b710cd3d9e327871e9ecb0d3c0688ef09ec70a4419c4ae981a22ba460a4ef19d4a0b423f9c0d10fe501960308033005e019428a8ef109c6163a731c1d70c72398a5b2cb650e513d86486863f179d3d2e01980310c4e18c47a54c0b8456302a7afc81b0eee009406883ce9ebb1a443934f5b814604da7acc70d197a14827abc0330062195c3054f55806600bc2be8f5389c6145a7a8c53d1e9f138458c4f0189a23c027a6c5390a76104a7a5cbcf12193d0e2cd85709e0303447804f2f8f2a22ba5a3c365168d39fe07280f91cfd3806240876e9b9f373c1c7815b193d373e0af8c9e9727150c2994325864a093241ac3470e5d1b2e0ec85a586960b3a11dc23b1e5d0a0e1b38b9284770a0c007801100261d4c452823b183222821cec57d0a2d0a0e7a182f51e96004c008800f050624744578ae118f62e4a141cf4305ea004c008800f047622841548701006600c435f86c70d8a1ae4433808b122216fc1418609121218a438588b10d96004c008800f0b3e166c4808e0110b50a0e36386c5011605cc35c89110026003c00886bf10ce08ec45087010d0a1b642d289090c521c3c4588b3d1292004c008800f0476228438085a5121218a42df870f116e29cc30888b1167a2a840d2860f11220aa447388e100463d34338866f073a0a0c252847d147a1e3c41a8dcf08bd3d360098011001e08ec45087010b4a242431482a9146d178e586872715ce20642f184f89e97004c008800f04763d2638688a09e873d0c797cf2f12393d0e7a18f3f86fe1b1479f4f43805e003c009801104762284016874f0d8e1b140458183031a04847a0cb7910e131b631b81d718da1c2a79ec12101ca396a797c2b511ea0d9c0098011001e08ec4508b2985f62ca2743c0e50327064c0904e7f9cb6240273cc19d071e203c633cb31183523463638f3c8477004c008800f11a222943ab823a8b7716ec2de8a528fe7075c73c82d28477003c008801304763cbc47e87010fe6169438c871b121215042a282f511f221c41e580d118ce39fc18688f09cff23e415481d717a2398e1e58aa305a61bdc74347af8026004400786470cc2219c3d788608fe708ec79788fd001e004400982a91cc61fcc19e8b929cc708ec17a82f91cc61c72468c34f04763cbc47e8f4312123d0446882a91cfd3d0e32988d09e833d0417a823b05f223b4747c02f005a3a3a7a0c8d10476004c008800f0a8a21c417e8f3b8cc223c2468c23b0026004400788d105ea1c7c2a28f1585f221c2468cea511a139764638ba491a31c042d2890904763cbc47e82a9002600440078e5d01a223b42a2871f062221841a788d09cbb0aa478a4b93856a217a3f9c6531cfe2422365c2d90e9d08ee480870300c200cc017802d0d9608ec28a88fd1e8e23b40bfc12b024e05fc0cf423b8d962404007801100263cec452823b11fa1c043ab871b1cba197c4848f4311f108ee36587f3123a2404007801100263cec452823b0afa151c42d88f909ae312c71388668d972404007801100263cec452823b05521c0c3808f410afa2c642a3885b0e2e23e426b85a512123d2442a88190b6e16e4486889d17261b2c2084f49980e147448683ef17253d063ab8f409e8f067460a8f4596fe16b27a0c8fd099e0bd4154870100260044007830f10e23d0438b85a51212108418681d710c13d0647e87010026004400787191cba24247a08f4399aa3ce272ec01300ca00c42ef8e5d1da93d0632f88728fe71afc3f94b938e020b6c38b86248fe7003c00880131e7622943a88f41120208ec3f9870300c201944338f430b36063442d858b09ae2c642a388f9180e216453983f91e8a1c6c178862717253d1647c83f90e02004c008800f061a1c5c43085a517a224242db8d6e9e87240411d87f309721b1c0454f41920208ec3a687f29e7f0df404547f38d7e0aa4381806100260044032800f10ce1fcc42d858b09ae2c642a388f907f21ae448885bf10953cf6362808a8fe71d543f94f3b8476018403287250e06164458c8013001e00442a58d1110e136460748de68fe71c0c00980650d721d3c36386c508e6022c0c385788477240438180130022003c3f988fd099e08ec6c888a49e73191c4864d91856a23d4008800f002623f458e88c710561fd427c8c1311da0c3c79c890911be0f2c4788d9110e53ce638080330062194c3034e7f8026004400786470cc2197c43388611cfe23e279bc0d31e6b0f341e28a4a9e631e54460423b92023cc448e87030fe623f415488e100460ad447a833d06ce1d0c42788d511a61ffc18c823b06353cce25885769e63018c03087510e720ad41ac4f2f8e0614f458c4f2d8306067a69fc1d91a7d3cae2908d6d9ada1852794c65f08a53c9e1d984a908293c961fe83ff147d2e6e39b87350c0a05c45cd4f2386aa0d5c5a5806d09321cd2790c4d118253c7e3dd8f1d918e1ca278dc3a908293c6626b87ba9e2f0a841ca4f15869e0b42789c33304da0ce20d5c283035608e2788c34f05ee075c787c8790fea17c4786c6f9059d3c2e1bb83309e1311f41e74f078b7a3c1615687ba949307445244d5383da354a1a8c3510d26) (q (ReplayFast.packedGroup 6 0x24244738023090a08961e28061183d064e6c7820682ff03fc179410983ae398c37c8aa2815b018c48481d70026004400785f31d4216e4486808b8d6e2272030c8e100460abc1568a528063018447a8011001e004c19e82ab021222840318909015a23f4174823b032621cc045803102fe0bb417588b11686237c16888f101a207f479f88ec806323d4008800f00260cf479c81091142018c48482e9005a00c41b0870d155a22ec478877304520a641c6408b9e72004c008800f0212228405688fd05d200cc01684c7089a0fbc20384091202219c267870d197a3e12030cf39006600b40098011001e0184010819310e6089404584c7080e1132112c0130022003c08488a1015a23f4174823b02fe0bb445c8b3b11a1022e1ba83730115064e79c80130022003c08488a1015a23f41748063121200b4018863507961c4445888bb167a2b9c3b98e8711e208940ff822910ce0a642db8aa316ee034416688ed03263caa030c011001e004c0188f390212228405688fd05d200b4267870d116222bc59e8ae7173a018447c8e8711e208940ff886707f23e12030c0ad11fa004c008800f02122284174870d115e2e742678f39047601841f785211f0a039448682ed05de081420483750115018628d88fd006600bc016844f0aa6018473f81209f0b0ba40318909047614845818bad81ca2eb27b0c1ed044923460098011001e039407c88d110e13cfe07a808a9e730ba40098011001e042445086270e2222dc41687d111622d0c5738b3d00c6242405688fd11c2008c79c88f10cc6192c47c8867079616dc2f78aa304c607445bb80cb01a2034c79f8483078610c4529877700913cfe47388e100461d8460f87791e77294c02483f308593ce631380631212239c47080130022008c00781d71d0e21cc32488670eba3a841e683c51d1e0abc1568a530ec63c5416b834b069a1e0a78ac06312120f141e681d711ce238401180d11ebe39c412f82169d1f018c48481d711ce238401182d31bd603447384e8780c624240eb8e5e8f5f1dbc08ac82b1cb90426008800f002602b447e823b022a1c7438d87af10e2042417682ef1d0e21cc332864d18153a1e0318909033a03447438bcd1e753a1e06887a915ce3992084c19d01a2018c48482e90026004400780e502121ea43d38ae7173a396c01085411cca23e23d7c1150e361c740318909015a23f4017802d1d1e1534030890111f204841e580e51cb6215459e87ae9b23065c3094115801e004400981150eae229208ac011001e004c05688fd05d22e9446388cb10562e84437811500423a3c4388c5b9eca1bec6094115805e00b460a8e5b0b5a3a1c47640ad8026004400781151e7e21c4056819d0eae343c4524bbf81ca2efa056c013001e004479f88710e3a1c6c2a388f91ea224040ce862705d2018c48488e711c2004c0088023001e1984323886110ce075c02385ad10da1eac3e787711e2a043410a8c5b07ea02b46c84f159742301c79c41158026003c00888a1022a3d020bfc2e900c6242411d871118c618dc4868d5911e10456008800f00260ba4017802d02fe14fc4808bc3115e2e74030812101ca375442d8f5518622292030c23b00c204540cf818105d905fe030802f005a05fa174c0130022003c17488a71e2a0bec4504f1585ea004c008800f1e2a3cfe030802f005a152c0bf42e99ec2231c5d08b311e7e24547c282e91f0d3e16008800f00263c52747c5451d1d0ba617a8061005e00b417b88f105d23e127c3c2f5047639fc1764f85805a00c47c0c66104493cae03189090c5616dc11d82ed05d6039407c81ed1202133c1fc8f2a85d30ba40908181033d3d86008800f00263d8417b88609ec30bec48a866105ea3d827bbc7550e353d860098011001e1c6c3ab8f769eaf00b40188efd8c9e3bf279fc2f500c62424016803118c6243479f806312123d2e31b8708832700bc016836105d2064c1c84f3f91e2192c0ff82249af3133c2904c2d897215c2058c6e10e9d018e01980310162245403186a7110d302e14982069223004c008800f185a011c439854711fa23460ce8d7880c7234448e800f0022004c45280b1122a08ec0318061006600c4443865306be1a1434d8607148624442da88c9118222545708c7b0ce21d04605885e91a302c448a803300621d54329871b179e0c3479f88d0816300cc01880b11ec13176586880c8163004c008800f1eae218417f8f4b006600c405886090d0a1a9c4528a3b0e1502c60098011001e3d5c43082ff1e961c4445d877311621ffc5a18b0d0b6a183447388e1004631744808c85123a3e041b0837706fa0dfc47a808b067a308c155831b093e0c64597838d03962064058817504fa136451f4f818026004400788d10ea63e041a788a491a308ec008874f11a21b1c0c6820705e53e060098011001e1d4c39588a498bb004c008800f10c20bfc45b8a730026004400788610e0e08ec30881ed18ba3dfe17582f301f20c4a62ec8bb0ee622bc57088b116860d843a0891d06ee23d419e8c5d1845107e20f85209eaf0bec009800f00223dfc1a788a50d4e3d5a7bfcf7f0d0a3d5a143c2871f013e0e0d681a5059d3e0613f838c9d6317347584f7f802600440078f570d4e1cbc4524f7d8eaa1d3a7bdc75716093de626884fa9bd70d2c6f5425d86960b3c12e838c9eef) (ReplayFast.packedGroup 6 0x1ce414188f10086011438088f90c4a219c43288730c561a1401f8c6311622cf455081c90eba2184377822291fb239c47e48f991ea239c1418703108623e439c89010886215c28b490191ce23e439c88fd91e20a0c42188fc893312641f348fd8e061ab442b83e70a2d23e6375828291eb003c1418843148e003c141870311ce144424c88f107ce144c022803f02da1ce447a86eb08a123d6376828291e31a9c14148ed801e1c040218045077a110c2f786251ed1239e007828310862f9a470c54902450c96245847085d309b4192428385d21cd452a875705062282468c3071cf1216e0b2814a8507227c1418b2885d3003c42182e917d2296c3ab889f19ee2282174c00f010616142be847110b6210c5a582a90e061c0403f8041008a00d441e880906760d54136885f0d062274174889f0b4e0d9c29c802109ae1d0c46987ff102e3822174c00f010616142be84710e02210c5a5826d0d0622741aa885f0e620cec020804505d211145808ab1114221c426582fb1692189c66f42e9801e216c1548035107a20240108dbd09ae29f435f836110ce38bc13fc5bf0f750896135824c83ab0f341e28a48833315f4271873b1b36145a083c649089902b60f8861080c703a428f403383aa07345254031801e010c02082a90556233c42f402f83a20ab41694023976213f2009c0d1021100467528aa6801f003c009801100c62424018802311da0c2c430830f11420ba431b8711005e321448e402f805e1afc486402d96221c42011cd3316622e843fa87cf00c6242401181d9001e004c008802d114e00bc48682e900660d2c45588a5059e3d5437d885b0e1a24547ab8f5110c2240414f819d1baa22d40838813042e21bc73f8bd08047003c0098011005a229c017890d05d200cc4528d3310f21eac3e7877116623d2400780130022229c0ce80631212004c008800f1eae21840eb8f511202239c47080231ef6151c48888f917a203a40238bcd015a0fd410a8217019a0f2413f861281170d846dc4061830a0532019c02f121a00cc0308065918e290a030c02f121a00cc17480130022003c5988f490e4a018c48480130022003c7ab88611e222f442a380648067018c48480130022003c343808a805b0344031890905d2004c008800f005a0d2c4558b43101a22c40cc8861053e22d2016c0d100c62424081803105d2239c00980110046003c030820903ae0c4c016884d10a229b457e82d305ae1be419d834d069e22941128063121217d434287570e6d00b6174802f121a0344030803102060824189802d006613f2084c63907962bc4084402d80c624240eb80130022003c37d84cf05a600843fb802d14da398c47c403380c62424030803102060824189802f121a004c008800f079621cc0168c15120100b63268033005a102c2a0844e844b0f34112406185d223c40cc88b111722cec0304199802600440078031061a2284174870c80c30344031890911ce008c5738b4300c237cc5bb83cd07961d843bc804d16e9018606880631212239c01186fb09fa0f341e583c500c21ddc60f804d0332043a455c34b03b20b5a017c00f00260044018802f061621c41868b18905303fc2cb85328477104c29c402f801e004c00888fd0476229c01784cd11a22404019802d1052147460383ef10e6151c32f844e9053003c0098011006200bc1878d3510e108ee009800f002200c4017830f10e223f426688d11202018c484886105d2034411d882910aa21ac47a819d1cfe21ca017c8fd099a018c48480130022003c46889011142318c4578b9d117221bc019802f005a1474603851f07de21cc07288ab114e32f447685490896048c25d8da8997b004c008800f16332de445048ab8026003c00880631212228463188af173a234448088fd099a301c439851d07de22e443788b70fa222c459e8033005a13d445588710aa606746d5844a91fb234448080130022003c4308063121200cc0168b1909ea133c47e8cbd1142318c45888b7115e22e459e882d173a21bc45588710aa6067447a88730a3a36142d84e7f806200cc016851d0b620fbc25d844b0e2e113265ec8d11202004c007801100620c3c4388f471633234448080631212004c008800f10c218b401888a7197a0c3c4388b1903ae06742a388f907f239fc4528f5510b6135c3b5851c9cff004c007801100620c3c43880631212239c47080231b1f3be472e4cbd801e004c00888a711a2240443082e900c6242447380231142318c45888af167a2c345a18b9d197a216c7aa88a51b1e040c0eb875d069e1a4434982d7059e0d4c15789349b1f0c4c0184805900a0dc265ec0130022003c45084d7180e21cc58c85491e8123f603189090c5a00c417480130022003c3e687d1116e1c4448a830f10e2034411d48ab80c624240098011001e218431685b700620ba418788a118c631b40eb88b11d422a8c5a188aa91eb18b41fc83cb1d8123460098011001e218401882e9006600b44688915061e3d4443888fd033a034411d87a910d62f3443985411b563ca2468c0631212004c008800f10c2075c31685b700620ba43838c6318da0c4c45888b71e9e2cf45738b430fa223f47508e87115708ec24283c51e2a0184747423b80c624240eb8b3d16861d7475082d705a609941a6823a859b0cf415588aa853328ec631423b80c6))) (q (ReplayFast.packedGroup 6 0xe7c03d807d16b625e42e586d696b719ec4c080cf130a1a1c66e86b5819e261404e80970c4e18a4228861f12f919ee1cf85d90bb6210c37f8dc50d6a144c05b867b0aed1ad62e9897d0b9a25e406789850c5216d4293c09d012e017c7318709089622dc1f78d26873f0e7c39286b512fa2d6c4b48527019e26144bc86290d0a3372293c09d012e173c32a85fd089a114c2938d988d6b017402f85d30b961ad25f9c62f19b92d6e06789850c5e1c244588b0d18120e7e1cf80cf130a1d2631387178bd61c22310c15b0bff390c261450d9082130a1cfc09d01361d2437a40cf813a025c03e8cab019e25e42e585cd0b9e14344b485410cb2105422685fd073d143606789790b961734329839f0d0a35144c48cab0a1a25c429e854512da257439388c7118220ac570873f131a1d5438d82f518b5143606789790b9625f41fc85cd0ca60e7c2ff86851a8a262465585b51486231c671860f0c3218cc0f68716873f027404d807b00fa382437a40cf995610942da805f0bbe18845f9897d019e14f42a38e7912e225a44aa83f90d72183c6ae898c819f2fcc2ef8cab013a025c02f896d1cc6033c4b485410cbe3182067c621195616d4067898118ca310c551897110ea2b841cf88a913121a1c5fb439f8bbe017402f86b5088a30f2067c50d0cc22584655871307962fcc4be8621084a16d4490808d11ca1ae436c898d0e6a26245fb86930e7e33545ad88d512e220ac2a284ff073e033c4ae450d97e625f431085b50a1a25c4651c4cf1ae11436655854512ba143435c8ca28a1b2fcc31085b500f601f44c0850d17ee262422286d697e7188465585b50ba6191c4c08c650d7e143465a898c8c43177c655805f17e6151c4b48dc70c5618844be4bf38c4e177c655809d012e017c731862112fa18ac4b4854118c118862ef8cab0bae188430f8bf31b822582630cc61076a113273fc33b05ad39e637f85471b8e145a38bc71712c137d62a6854701c532ae6fa807b00fa1d5465589791c77172c2e686d6995737d43aa898d0eae262437f84251c7625b428883af0a26017c2ef83e70cbe1c7c17a8e791516355c6554e7980be1bfc2128e3b12da14441d785df07ce197c38f82f51bea1d544c687571312144c03d807d18be39e465588430bb61b5a655c98900ba016c05b80d712ba0d7c0ce834f148632ac73ecc5d071d39e637f807900fa1a1c4c0867b0bb6210c05b80b50aee169c2994e3b9bea1bfc2da809d012e01f402f84f51c7625e473187570eaa3ca44c4898d12d239e44be862b19aa2fdc4b886871302176c2ec8843082603f429a4e79931225e42e986471302143468d4e63875e0faa71dc5cd0b9637d403d807d1c131d5436b4e05829215da6fac7190ca625e46fa898d0e32189c21286ff0b6a017c330865f12c225a46e3851112da0f2c5ad8cfc9beb1c6431384250dfe16d402f8b050ca6197c4be897912d2371c288896d079637d44c48735088a1a144b885ef099e21d45ce8c069beb16d45fb8d2b8d0e34aa6e3c3af07cd1dfe35f897d088a25c46a2877f12f112661d784989b8301740f487169b7b135c6ddce050e8536ae04d809703fe0c2c1134ac78c862b1a6c2c70509ce210a6bdc2ad1d6533d66b48cf494d7133c5354d35877a180a67acd3512fa33d40728c870132025c6c24cf59b5625a469a897d0136025c6bd8c850e121c3431d82f519e935ee69a897d0c7e189c69a897d0e1222bc5ce851f1cb6133437b896d1af634d4384875f11622cf42888979077a33f26d5cd3512fa192469a897d013a025c22884530752321c04d8099012e0bd4649895d025204ac05a88430406089c6cdc2ff12c1361617a81291926257269ac51b013a025c6b18d85115e2e7469a8da912d2366c4b684cf0a3a0fbc32a84509b530fe45e64d9b8c1a146c32a8d6a9b0b146c3848d638c1a027404b807d0c4e18bc66f89688b63130c2d8467d92da133c28e867d077a13e269ac9791a6732146314cdf88a23c6c2294cbd877a19f25ffc63903ae2fb446f4be98e56231c4158b310f7613ec161870c97cf0bbc60582ec97a3092c3414bcd954a2e746fa45e584c60b2402c8c1f1032226c2f281a90d2a17145294bc78fc623625d8c49b02e201b25cdc4dd178d2dde1aa873696e71ce439a835711d92d2e2688a36969321e43fa8f0d0be5057671c85ab0b5a12fc0ae86129653016444d86949633138c7998bea962b034c7238b7f193d2c464ae8017003200544384af188a63c9c2274acf82da037254bc44317bd298602e805b1ac51c5e04d809704461c5c10f439987323b3252fc4cd0a39003e0078f229493003c7794a47801e2c52482c00f120925060078b9a923b003c5ff4915801e2b3a049c00f012524460078e3a921b003c6e0417d801e05f2040c00f01012426007894080ff003c03f4041801e0102041c00f0105010e00780429203003c6dd4045801e011247ec00f1b8d23e60078b4a91eb003c5b948f1801e2fa2476c00f148d239e0078a608ef3003c54b406d801e01b2351c00f0d451bbe0078a5e809b03440ce802f021e39f43bc804c8ddb05c40b383348507003c38187010086011401f884305061a1447388f110ca23d447c862510ce1bbc2a388a10c52318c4588b3d11da145c22688570dda1ce2377c8e711fa1ce4377875711411bbe00788e711fa) (q (ReplayFast.packedGroup 6 0x22c1de80cf130a06cc4bc8111131208b42da8cf5131a2a6452a8685181d0a6602f81b30116371c1de80cf130a25e408889890b6a110c2a4895d053231941cf862912fa324c38688af15c21cfc54c898c873f1c2453b85f28533033c4c281b312f2174c4be86b91a662632045c111131206cc11689790dfe027404b807d0a2e144405c85d30bb20a64045844d03333b7420a408b811604444c481b3045a1bfc28b89790a2202e42ed85d91086035c067807d016a15540cc8c36853301e403d807d011625d40888989036608b437f851712f2144405c85db0bb2210c06b895d019e26142e9897d18c622bc5ce88b714e602d404f862916b6022c0d989790222262411686ff0a2e144405c81998d723712045c111131206cc11686ff0a2e25e428880b90bb6176442180d712ba033c4c283010ba625f463188bb0ee622c45a180b70e0215dc33c868103321cec155833b12ca022c19c40df8afa037a0d9c5cb0b9a04444c481b3013a026c03d807d0d4e1bd43a986d6836706cc46a80cf130a172c4be85b50c4e17e438488b714e619544b48299172219da14cc11118de26220d9cb31019e261438485cb0b9a04444c480cf130a01ec03e8a990dad04460d982990222017c02d87250b210a6630685cb0ebd04460d980df019e2614088807d00be25f414c89790b9a173c2e88843183a25941cf89690c5e19ee7518708873f06cc33b851b00fa25f414c89790b9e105404e809707c219542264299819e26146998c63131a22c45868c48843f052419b41b383660e7c37f805f053225b4288867b12f2371c35a80cf130a2f0402f86ff03660a644b68511073e19ec6e38979075e0ef410f85b50be617bc34389810ba6176c42180b50a6631346b5467b8dfe14441d780cf130a01f42e58e8d12fa104c6a78d410e1225c445b8a730cf50a6610f80c303660e7c06789850dfe01ec03c807d00be0a642e585cd0b9e17444be884308e602d42b8853312ea358c59c8f78853306cc27a821f0186033c4c2805f12f2398c660829909f62ce65738bbc8533087c1cf84f50dfe01ec03c807d09a225d46ca8572843f033c4c2829912ba0c1c10f42bf8d0e17c210fc29912ba06cc37f851312da033c4c282bf12e2133c10f45e5879625a215fc0cf130a2bdc1cf81b30dfe14c41da853305322574289896d00f601e403e8ae7161a0afc42180bb0ae63c844ba4299873e02640d986ff0a2625b40678985012e04ac09182f501ca03c4545897d0e1a22c4586829912e214c41da8843057f17442ed8c1712f10a6606789850e1a22c457384cf1eb232f43b741b3873e033c4c286ff00f601e403e805f036617342e785d108e6210c2b889750bca25c414c895d057e25b406b8517123219ec56e870c857f257426b85cf0ba2210c2e68981019e26142e5897d057e2464386829b11622c3445182c70e55246604c809705ea03c409042bf819e26142da80c31ef20a6c4238be9057e1e5214cc0cf130a0c0403c807b00fa1bfc1cf805f036617342e784730ae225d42f2897109ae033c4c285cb12fa1744421805d049e2604392870100b61c3414c88b1116e25b44518a730cf6145c05b82ab12ca0d7c19b467b819e26142e5897d0b6a0f844b4862f1721179603e839f0366173c06789850b96174442185e512ba30c4067830113090a6626880cf130a087e068829a83670e7c06789850e4a01ec03c805d00fa25e433d8b390ba6176c2ec897d1086318c04f88b115ce2c345a181b305ea07a448c8c2712da3d7410f89710bca25740688f7912ea0a644b282ab068e0b422f2c6ff0a8603cc11d421f819e261463188b115ce327c06880cf130a318c4588ae7161a0d4464f80d3099e22dc3e88921011a23942f283cb078a075410f8e7112c117960698b3d0b6a248404688e50bde17942f94c2780fa01ec03c805d1672176c0f48919019e26144bc85d312fa318c4588b0d0e4a19ec0d982f506a222bc5ce8b430bb2210c04f839f0dfe145c06180b7016a00bc5f58975186e25c47ae8c26986f17642e986ff1e99309e58684d70a3a248404688e507fa294c1a98c1e96b71bfc2da8921011a2394307861107de14e44b883f909ae2adc1fe896900c6198c6f38960923325e406789851672174c4be8c63116e29cc4588b3d0e4a19ec2da809b012e017c1de8dc70be6110c0eb8c2712c10a6637f8a6e843f033c4c28c63116e29cc4588b3d0b6a027404b8aa312d2198c648844c836725e406789850ba625f463188b714e622c45a18b3d117617642ed8843013e19a41cf87010dfe16d403d805d03d20a643488693043e258410382ff1232075c2f980ad077a2d6c0d983c512da145c05a82ee836723940468783124206cc604c1ef0ec52d6e58683528367248404688e50f06307c3b187d7055a08f40d9421f92fa210c37f85b50136025c03e8229043e198c0f68969082618541fc897101fa14e214cc0cf130a174c14c897c96731c9433d8979019e26142da898118ca1a1c396467b92f2033c4c286270c5225f42e986bf0eb2300a1cfc0cf130a16d403c807d00be0e7c33d8b3912f22d6c2e9898118ca1a1c39686350c6e25a44b085a90a76398c61b4b5b819e26141cf898d167225e4699897c967301ec03e8e3a8cf7033c4c2867b12d22d6c317863516712d6e1cf898d190a033c645467b8cf6) (ReplayFast.packedGroup 6 0x1ce465a8359067602e44c685e5018e21fc57e8c4114c225840eb805f059e0b5c15480d10e0a25b427080788bcb031c53688b70f0225f405c898d18c61d544c2444b974a2622063c0c71312067462f80b9131a031c6958988882b0e3c1ca8281054107363f482a083332c3461040c7818e1e044be85b7017226342ef822d0d721d4c39a8685033225a431585ef077a255426684e11ae225c20ccc0b9131a1d4c2ef822d0e6a1a1435c897d033231942a389850c522a820ccc199017226343a985df045a1cd4342897d0b6e027404b8a6308a635ac4c283bd1ae617ba0ccc5df045a02e44c686b9195a1d4c39a868512fa16dc04e809700fa189c55085ef18ca0ef40cc844a818f177c63f822d12da02e44c68c7f0f0225f42db85e5130a0c1c314870f11722cec45b8a730d722604627809d012e1dfc4b48415154217bc63283bd078a114c225866307de258430a88ad039a08340638b74882b02e420a898c8eff25b405c898d18fe1e044be85b70bca261420a8c108bcb02e44c686b911521dfc34285e514c531fe4b6878112fa16dc05c898d131231fc3aa8d2b18061796313865f0bca17ba601c0b9131a177c35c8c02996b1d4417a871b0606339a659cda309f132b627283d312ab14444aa85169957138452f897099271cd44c4478181721e02645c01d01b931e65d4874098df017c3824c6181a2043a62fc5ad1a161c9a3e2c7c503e931262a58dd698532d0c16b4c178f160dac3a14a2f84be09941ca475f890616ca33ecd3d0e11154e2dc872c8173177c02f867d0c4e28bc4b88c17130a18dc314863519ea25844be875f12d236ac0ff895d0aa61adc312830701720fbc219870d0a2e22bc5ce8a5e982f19f460b8bdb12c218e44b48c2912da151c39f8f7b11a626245868c48985319f45178971182e2f6c4b0863912d23184474896d11c631ba60bc67d0c4e177c02e8c16945f189c2ef805d145e261462f8c1792fa18b44b0830d1852305c0f44c5f945e26145ed8cf112c218e44b44a2f8c4e017c31b86290c6a25844be8a2f12d119f633e8bb913092fa62db86108cfb19f41b38965056a0d845f4896d0e7e235446c8ba110de317c72d80e505da31861878c6e98bf33ac6544c2785f2316a5f4cbe9056a017c3828079856a01e427184e709ca32b44218339037a0bac179830f020119f6613897d1986261463089710e8a23544158ba119c6380c4b4897112fa19f462f896c8cfb25a427a867d0a9a31be7a3895c98c3330c4c2851b195206745c34c4d856a3622613cc2712c22f6c6618984984f1d044698b0d184e2624624cd570e4d309e3a088d516623d2c6138984986f23545d08e5a984f027404d86470eae3dec35b86f518ca260434285b919661d0260bc09b012e08a40da8226981f0ec42094bd986c22972281c05f0a060f6c5ec4be989c22d6e02f87149673006c0a54a8b899e352a537c3c709f129ae04c809700b604ac09480b501c128b6187871e8d6b36ac4b0461b8796352a2f1c5e307a1153e0de83388a4f13bc38243fb89e229ba0d9c3690e8104465b08f78820f072410a40cf86821ca2045c46f0ae101ee3228a2c80bf022c4b681b312f20fec4b483cb019e261402f8e63020e33040888989045a16d403d8711116222bc59e8ae118f217ba03dc10700f625f454580cf130a333c18380f112b90fee083807b12fa017c0d9808b1cc6027404b84530c36112a083c10712ba06cc03d897d0ba625541fd852712f23194045896d019e261437f85b50e1a22c459e854f1cd225a431a8aa28a9f033c4c281b300f625f42e98955020e25741fd870d115e2e7402f808b1cc625b404e809712e2153c2678649196e1472293c07b12fa2a2c045896d019e261407280f31dc625c21fdc07b12fa2464545410780f625f402f81b30116398c067809d012e040c2a985570816041a03dc1b312f2033c4c286290a4e1c2445c886f00f6391c1fd89690a8634921fdc1b312f2033c4c28629011625b42938709117221bc4588b3d022216d404688e51546304471c8c6504c60fea293c07b0c1a1bfc03e85270cf214d407c86b48a4f16d40d98979019e2614314808b0a4d1ad64ae80cf18fd19e61da8412882b1a1452a407b836625e406789850c52022c4b689710e1222c4573807b14d625a203dc07d0c1a0a640d98979019e2614314808b12da25c438488af173a133c02f8e63013a025c226844b00f6039428f4299876a105203dc60d0e0201ec17a82ef05da07043318c0a80f725c403d867905310fee02c866907f519e60888989036608b4342873b067625e406789850c52022c4b6870911761dcc4588b43099e1c042da8921011a239433c839f05ae0f341e28f0301a6032c3b182f30f060d84340c25f071919e60d98979019e2614314808b12da1c244588ae70bda1dba14cc1b312f2033c4c286290e1222ec3b988b115ce2cf438085b50bde2a8417981b312f231942ed85d91086027c4b88361011625b40d98979124202344728dcf03a901ee306807b0382198c103421b85e6086c176408b8cf225c434081b312f2033c4c2805f0116371c14c809d012e1144205897d0c520fbc35a8a73116e34ea35ac1b312f2033c4c286290b6a183a340c1b300be022c6e380cf130a189c33189610d0229b445b8e348d03022c1de81b312f216d467e46798532)))) (q (q (ReplayFast.packedGroup 6 0x34fa2c6c2b9125116262c480690b19257626b8a68806700a401941d580520752496c03d1e49248634d8dee80eb1cf403a49198076379a488c62f1ae123f61558f0091cb0bfc63648ad89ca372a166c2f7059922a617c8f6490a70bdc6f548438d523baa3c6c62d11591dd61d08dfc8edb1bfc47e46778c5a3ab22fec5db17a1140e1cd8f0889330ad4785444b8b9e3832212c4af181d0ba62fe84988387070c1744225836e089220fc5d31dfd0f1e22784a908a502e60258017002a0064433409d936e07fc50c409b8096214a03cc0171221016e4f78e5b13f9012e02d8969017225e432a804b05f60be44c2841f12b9012e0258989017225e46ba870d115e2b840258989013a026c03c86f50ea630f21cbc7b110a1017e463872a8097012c342839712da017c05c89790c0a07241e3895d083e30644c2441f80b625a405c8979083b0c3c45e43c7869e0be406882d715d6316a1cbc05b12d202e44bc805f16cd06e65a18a7a81bf34d43b7405b80b6037c469405b80b6261403c876d0371016e02d8079013a026c38383970c4e34bc3ac86f4872f1c2445880df961a112c02dc07900b60ef405c89791a8a26141cb898d14aa34bc33b80df151625b21cbc0b912f2351467c42e785761c120ddc1970f1906e605c8979013a026c6a1409995ce1dba04bc68d0c2502360238303042d016e02d80b912f2017c03c860280b702e44bc805b0ca6261202dc0b912f218fc02d405d856a0ddc175405b817225e432b805b12e225f43138d9b0e2236a4457405b817225e43298657130a258417f8079017225e4329863f0cae189c02d896d130a25f438788bb0ee622bc4588ae712c202e44bc805f1242023402e88e50c1206e40f281a3036a31bc26684e9037626047408c8909f613e42df895d01a60f1c1df879501f21d8c16382f30f060d8414f838c80b7146c33b80b912f2017c02e805b09c21824288851703ca14fc00d80dc80f302e44bc86850d4e012c4c44065803a052a025c04b12da026404b806505ea01e417b8a4305f22584463895d19522f6c4158ba114d615342678c9f12fa25a406183f9083d01e617d898480cb01e4415806480f3019464b8985009625b45d0807912e2305464f895d018625c44b68099012e0c3c79e407980f2012c4b6805f05ce1dd460942e78a36325c654898480fb194c531407980f20ad44b2407980f2261417d883480f30ae403c896100fa2574025896d05520bf47b2407d9486231c41587f5009601e44b0896d020602e44bc8921011a2394568830f056a32a41cb88bd12ca133c64f8969068e3a040698a6f05ee3a2a03cc04b00b6038405c89790cb60aa4025896d069e290c46387f500f20bd41888f6512b901e6154809b0132025c114822703920b54068895d05ce0482025c0b912f201f44c2842500f230cc4b8804b12fa293c4b483f9083a145c2818512883b297c116cd1310a901e603e898500f208b405c89790cb62b6a116c05b01ba0074568805f00b624b406e407d845a02e44bc807d00f210740ef884301ae246464b441d883a0bd464b441d80f202e44bc809b012e195c114407d817225e402d801d07b6139420e851b0cee144403e8516883b02e44bc804b00f2107432e88a91ad51076025897d17e625a203ec53f01b9012e530807900fa2cfc26684e509ce138420e88430822012c4c24b3f80f202e44bc864516b625940678bdb1b56231c4c28c6712b92b6e2a58ac786221c7a20ec97112d21c9c46388cb17422cc44378709083a1472530c0b912f2293c563898511531524116c95d018f28ec60d407992c2031c03c89850c7625a4690854912ba28ec754407992c2031c116897d0c4e02e44bc8a6100f222a2530c05f15b6080c5308ad11b09298605c897900be298256dc53d017225e4527805f00fa1894208801f14c30f6c71e422d817225e43188633130a293c4b440c7818e33744c240c7845a031c4be86bf1a362632063c53d12e202e44bc8a4f12d2031c530895c953332544414a61833a0fe45e68b84845b02e44bc822d188d22a6320871e845b02e44bc865300f3031c531898d12ba067417a80b912f2293c4b48961008e1094521834f118e23343d58773021e31dc1c780c312ca0d842898c3300f1031e05c89790a96194c51640b9817226341168755018d1ad62db8bf6818f02e44c6822d0d7e25f42db88a91806197c4b486611796262435a80c717ee25b2063c22d018e37b44ae48a9845a02e44c6844512e21afc4be86b9018e257445489610c5a310c6ef48a9845a031c4ae877f86222cfa35ac22d084a1a1435a877f19251ad611680b90eaa2632116c0b9131a08b43a98989130a0bec1a786b5005a261235ac985018e257431386290c6e1ad44be422d930a02e44c6822d0c4e2a64601422d930a08b4454898892ab13a456d48a98efe33723f4c34f1e223c72116c22d13091e065738b3d196517960fc82ea845b08b43c0897c845b02e44c686b9130216e42ef822d013a025c38488b1167a17944b487350d0a17bc2f883bd18ca114c331875d12c1179605c898d0d721c244578b9d11622cf44c085b90bbe08b439a86850bde30441de896d12aa32ac27083f912e1031e2f289890efe2fd4063477f817234ac4c645e5818e29b445b878112fa17944c2862918e1179605c898d0bbe08b42f2805d00b6) (q (ReplayFast.packedGroup 6 0xadc1414e8783120ad419c8c6f04da093a73cc2b9002a08146234e71856e01fa721c7b3026d38ee19c828d05e538de0fe82f29c6b0df41bf80189c1b145449880dc9c1307f417841138a2e044c2884dfd8ca210145224def8616379a6f5c37714f937a615b81f902fd379e1bf8dd781ea0bc26e6c40d008905fe1bf817e9b930d3c1c74dc19b8237226e5c9790c4901ee2e5807a95932b2407e8d989b93063c25c82971b8b005400c889e9b8312e40c78db1852e005a6d7c0fd09da14e26d5c6c10d862baa6d4c40d081e00540224da38032005400b80209b3b0814049853881df02840774d9b8d8a25e2524c6c70d8a29226ccc5d70baa01026cacb4d0b5d2446267884a88533804214438b8b7e24421c3c6c70d8a2baa1c2c1ff05dd0e0e1c3872b07061c3445788b915c221bc1c2874287070e0c1c58b86870f231c46088cb16622b84437870d0e860e1c2d6429b89a20a6a6bacd750ae536162718beb1aeb15c40a0846900d935ce187830d00a1350629e8d409ad70d546d74d63861a1c7a6abc5470cbe298a6a7c1df0c0d34ce6ae8cfa9637237c2db8b1a8bc330d43124061978622c458684e10bc227f40308bed963a270259ac18d031e34222f0c4e11a6627d42f0869d13f216e4357868500c2270427384e5004213341558bed166a353c58d8e3697db270419e82fb13f216e42668d571a9e07245f68c229a9f1c0c37f81c71b7e09422f0c4e11a6627d403089c109ce13940108703099a1bfc6a788f905f60cf42f089ff14b609b413981c7166a355e1558aad0e1626b445881fb1bd1353e2708d3313ea01844e084cd14aa27fc2f0c3670e86235459887f505560bec61185e10f7534ce27080611382139c27280211a9e077c0f088f90d4e34ca6a7cd4f0d4e1bfc39d85070c11353e270806113821bfc6a781710d4e295430289ff0cae01d26a7c4e100c2270437f8a470c12181428386571a67295402a4061978622bc57080611a6525a61b9801680c313845e188b1102e138c4f98703099a01841bb8cff0665018619d84e112d227d40308bc3116e29cc4588b0d09ce139427187030dfe353c1ab872b13f9353e01088f500da353c0f0826d13f218146fb81c70c4e39844fb406189c2139c272802109c61c0c37f806900d624340da81b706ee0bcc03083389a9f17f436784709a8b1bfc30483e30a0e350e39d8d3f86ae34f61aa806c9a771ce439a8357148d34d622b861292d325a45e188af15c234ce270873f13fd25a6270896913fa34be3a98d2711e234ae1aa88f892d334ac5e188b1161a138427384e500421c0c36286c712d2005c394837b1b3934ae5e188b1161a138427384e50042092c4fc8d2b184227f2695c4e119ee27fc27384e50042090447c8d278ea62dca587c5b918aa1a1c5874b3589c2349c4fb862709ce139401086ff036a07ec4d686370c7627d459a89d29a4f189c27084e709ca008437f862f0c6218a44e989ad13ea077c59a4d2587f2212a340c2650d0134860a6806d030e0d5412083309a371aec35e80149a17342c2ec85db10c1342e34182910d76322267eccfd136218c45064cfd8c5218dc4d94bb1942618dc4dc404b80962ec25b9c04b16e5003e025800e9493012c5244a478096291a482c04b120925060258940923b012c48e4915809624521d2c04b0749024e0258092921b012c486417d809605f200bc04b002d005602580148033012c00c48f9809623e247ac04b11e92fc60258bf090af012c42b4bdd80962f72478c04b11e123b602588ec91cf012c473477980961de2028c04b00a1014e0258052951b012c546406d809601b2351c04b0d451bbe02586ee99f3133c797870c99eb18a40ec8aa104ca0b3a678c5b70c5217ba64cc30b1931339e025857f0af601b2097c783025e1e3a15fc5b9057d337613981e8999f0c2c7194cc185f23bea65ec5cf0ba2228265cc04b00323a6265bc0c505a132d602585990b3632e2655c04b1956167c2ce8014996730e43b082ad10a532b634386b49957012c2cf859d002e37244504ca992f20bca649c04b0c9a1134224854d00a1322602580191d3525f602582ef12fa189263fc4b309d215e44aa857118e3059c59f4c6f831e36c2217c3f7097e10ba636c74519ca2fa2633c57b0aed09363418291049931960258017002a006442f4c5b80961a9c6bb894084eb012c1f08e8d0c06181c498849b04ea01b262bc7010dfe063475f4c4781fa0bca621c1df1b7d2cfe0c28b3e987b0a9411345ff99aa133c46a88d311b220ac5d08b0d10de1dbc64f851d0e4e1cac2d583cd02be0ffc34985fe97e70f2c5f94c339a323082607c4b50135300e139833095830fe45604bf79b9a033a4a6c5b912992fce3158ac097b712342394bd1899e2e16798872696eb27140eb89a696b7019c2c84b3f8176052a575c04b002a2922568c9e914d7309c4ce4a6989a607445264a6186ba15e42b88167092e164252fc19d1e8a304a527c1fd05d5263606882f918ad06860cf81a102d2013c093498982da0d7a4c2c30d067206f410349818096005c00c801511491146227845109220faa4bec18b151925e614a807892e303fc299496d9152265a03cc04b00f125a634386b913f12596021804105e5100637b8400904b133c41246b58c561ad23f9c2fd0fe525861808ee492a319a44a849298d16) (ReplayFast.packedGroup 6 0x3edc14b874d0972006431383e91f6b197c7da4fb78ae215d437f832d0d053d063298909802a3ed21c5c38b1eca048414b86b907010e2e09089090bf60a5c1498f41031e12e400c838a9f2b13a47ca4f9d802a32e400c88a70b2a3e5e54580209e83048448485fb0526022c1c5c6551daa0e2c1f24909852e0a4c09089091eca0e04149812112123d943a6892589c615c42b984bd1e9e3d02484c35d1eba0a5c4848f97185924261ae8925003215dc1f586ff071701ac1264121921204842fd838b09c63e7475f438b9212194c1498909071604827dac8a11986227a7d1c3fb1f4615c21c5c65507153ece00a84b11c090e2e2fd82b50a4e17ec6268ed51c0a228431f838a9f630ad42934e0589e238121c5c8a700422274439838b10cd2d06452871711412b1651389e1137628744ff89a507f22d040238ac49f5723ac38488b7166229cc61f8a2313c228746d689fe8717133c1c54ed589160eac1f24b7b89160eac58c420b8416052a4a4c9cb05560c6a090c1211f563dea475ca2713ba27ec7cf8a1882c32dec47541219f5624242fd829306c23b541ed84e31d7e04b47a789490e9616647598705055202f40a58081114a00fc020885f02c20d0416c831b02421ffc588880d1b713b5648486531daa3eac2cc874b0e6a0df44c08c1919693ebe26684ef09e23eb64538d4b11413eae0438b971eb93ad61558eb49f5327c44e78a2313fe287451382ab05f63e962df8cf89dff2b344794ed5921218042fd829306fe252438184ef09e2010c01f80411f460bbc2ba8f4f029601a40b083e51daa110c32e81230625252638285730ae202f47d149099292138c77f82931d7e05247d1857106461cec195862706ee138c7d28705075e24247d3c53d12013e961b08f93877a3e4a7d1cb970756020a560ca11143e28944ee89fb14321a1c5604f9f8e8e3aae75588d49f2b164c00c801512013bfe4a48f651dfe3dee14b838088230ea42084eff8e9a252475f81871e9e138c2b8848b07563d041f349499f2a0d744a48eff0e6a1d2c1498f9f09de3dea7d0ca15144616e478e4f9f86ba0fa42218f9f09d213c44844f9f8aee05247cdc901121125261498f951f3625241ae865f07d213bc1d785771f3b0cac382494992923e661b083bd0c4e3e4a4a4c35d1eba0ef43138f99003200544c083e9113a2194343894914da22dc384865f19713e6e1b98f9585260a5c1ae8f5d07020d747cc89251f293e662cc85711f2f13bc27880829f2b1d342ba49258032005449283ea92230fe44884f939e121d0c46a88d316622c343848a11143e30845124f9190b61cea7a7c0b71e9d3e3e27784f101013e3650a89f113c228a450e8c8d0d6925664ac8a289f172dc478682fb180a3c6a7c4c9cd1b63237c4dc4383886a0ea41f4429387060a4c6d88f65831e061c5f54f579192033a149c383003e3d5c7b285d10c020a4c00b8147031e15d45cb846916310a4e15d82931f0f091c0e34f8586f20dec00b4f7b8e760c8c2bb4f699e9626ea7abc3831eae19547b2c38306ba3d746d84b7196e2289a7abc01f07d20f942e8860100d2122c7ab8f5d831e061c2ba4f578036005c04d814b051e15dc38181c69eab0dfc1be80169ea302241c04f4f82c6052a7a4ca29144234cc50d4f418886144a011c0230e110386093812902d2038279fc9c71bf6267279ec9eb0b7e27a279cc4e90a613cce4e084cf137d3cbe3848a1e963319541f243838706022404386c507010e0e15d838309c629e41c1801f1632197c1f3848b09c630b2795c87919c63c9c794cf0d1e453c9e50789f5141a36b44eb4f238be625440eb89b496330e0c58c83230e763c8c25885fd0c4e0ef41bb8f0906c21d0c46a887916621cec31383bd0bfa25363848a1f142225345124f2387062c64191837709c6007c313857108ca11b41f38649077a1cec1b08f119e12330c5b8ca1f142228943a08b7112a13c265138a290e1229dc4ac4383803e0e0c32f865307d10e0e25c83829a87289c6a589f087073c8c362801f0caa0f9424585fd0c7e18042e882bb06c2189c6a18f090aea0cb41c181c69aab1c2450c438383da35547938a731e220e0a6aaca271aaa28a2791c4b9003e0d743628627077a0fa43248663185a1bfc2fe8f0d06c2350c2ba832d1e520724791874111aa21e459885f30e122842794cf0d05760d840e381ed1e363c9c539861107070e0c50d4f2791ae1d0278dcf1b14513c961cf8a129e47289c1cf8a149e3b289c4dd8a1503ae0e7a1c1c38314313c6e51389bb142a32344724f158bae1c12788ccfb0c2e276c1fc89f89e1b295c50785bf14193c2e4ff876f13e13c262e88c4c9e0316e41cf4d439dfe11946a14eff8aea0c8c39d4ef386ae01b2248c44109220f92775c8a712c22c42772c18b030a0ce2771c1d705ee085276ec629155e2fa26aac20303f228744dd863105fe3552045c4ef01152d061808b409d9b1bfc2e585350a6612d433c4195832a16b26e2c0171b893b061e58b3d15ce313c534caa31d0213fc53484f89d7f138c58c8b970aed3a7e28b80c31d3d3ace2be84e3122a1cd43508a4702ca05b458c8577172e145a756c6bb0d7a2baa754c76f09f213444f94e9b828e2faa74cc2b30f29201e0ef8a94881f14c4299840f01ee2baa1b8c80706e121a609888689d1f03c41894e8d8572))) (q (ReplayFast.packedGroup 6 0x1fc07d80c09a37048c7e48d890cc601a42458f650aee348c68d8a9e9d1f0bcc1758e8f00813f265b8812317f619241de86271f8b01544e589c5134e2dd44e382fb0e163f0e53b8ea09f8315c47e3857697f71adc3334b718d72048a2a9c9fd1436301c4ef41238c4e2fec09184e315360fac1f486631f86154a223cf250e8510d617682eb00820804575412396e23ed47e08fc5088619245fd8663086a111c09086271f6a3f241ae857707d601a454f80b70036062459f8fb90a6a16a4044820705e20bd439d8f2d06762ee409189cb134231de63d848718ed3f2675f8ed91f8f06247a74fc596e23ed41f38fc3966e1cea5b8cb7117f604843138fc30cc6154a7e1c3bd0c4e12f41f383e91e1201a46338a9f167e062405e8fc30c962b042c98e3702953f0e313855295832ee45604959942a288c5148959147230827e0c571124a0d727dfc68717fd3ef64e289c916ea16e42f94fbb86ce27127c7c367138d2dc67b2864917f625361de86271e1225345b84f65897a0f9c24b8570929b1c244a688b1161a04ac7a1c36713992dc64e5836716e13c961b389c897f704841de86271e86138c27480b115360fa452a86490cc63e9c7c78f0d17f60bd47b28a13144a3c944dc4fb58afa2a6a7d3c5990b363e9a0a5c015029524962b88925010e2e5a7c5c879166225447974f43824202c42cd85991e86198c1de86270d8e32d400b8015191222747b688649e4b075c7924f659f163d947d8ca1113ce2a2c4fa4f8b943e2bec0164f658d0e25447abca6d116e3d5c38489ca9e871afc25e83e707d201a424b8c671e863d927b6c1d71e0104ae5c7872b18422bea090c12b1cce04821c1c65f07d904861c18121092e3d72647c4e31a82323c29a4f5d8ca63ed279cc373056a3db2788c2450d050e0e09583831ccf0ebc7d843838242125c1c18d898cae198c1f34c8f8b262baa562c18f1b112ae638282bd05762402287ce6713e90e0e09083830256143c55c863f07c217ec79c857f152e0ef43138c4d12720d841ba819f191e2b1466188ea9573048424b83e70c92111c79c838319ce15f4287857f152e04ac1de8627052e2ae20f3c2bb03cd2ae61b08375056a067c64783131e222ae46058ead05dd32ee5468cba9e730ddc0954cbb8b2a3ce21c1c1211e822a6a196c18b15d50a4e4738355122904ae090829307060a5c196865302550cb619684b9031e006254bc50b152d04ae095829302423d041f0857d0cae01544e689cb134e26f417f85eb197504ae149874d0ca604841c1832d052617ec7c584e30afe143c2858ce7052e0d841bf819f15721c147ae82b905b232e4632803f02560cf44688b10865b13bc00e846f06593ee602a89ce87073eec7dc8383031e166414b80189f733ee47ddc383031e3dea7dcc1211f16142c287857f05260f841c185650bf61d2c2cc8fb90e3a0b643824fb9831e189c32b829712723cb400b80151972323c33e88709f6f27bc26789fc9f3b02047ce438b8e8227c21c1c38309de0eac1c581209f5727b44e58a1f13f62864267876f0b7e0aac75d4f99918e23045988ae10e121d045134383870604847c582930c4e18fc32983e10a160d847cc8f391f553e6620980871ef50e0e09082930bf63e2c271837d07053e2e14981211e8319545ef4bfd80aa24264df8f331a950e0e7a08f5d0e090a4e149818f052e0b940908293052e063c484857d092e0f9c0c7865f0cc60e042cc838292132a6c172c4b900310a4e149812105ca242428783d317fa3e2a55cc243002e176c55c4f8b89c63dec7648f518316061c03f82b901812ff635c8292971f2c744e2438386fe0df44c0801518ca32e46448341060a2ff2172c4971f6e0fb2149c3831f16063c1498f510b510a4e09084971d5e0a4c271850b1f3214d432f8dc705ca2e3a7ccc38302420a4c2be8f989f173e2c32f8fb89f170a4c7dc83830242189c1de857d0c92198c1b08f8a9f73048424b82931f6f138c25e838b07cd25363a088d510f22cc44a6455380aa27244e289cd13962dd434385528a6f14dc59f857887071d341c14fb58cbe0f9a7d3c981196a2f0600c8017002a22744328687178225121c1c29309c604841c1801d07560cb21c1c29309c6048424b83e707061b147a04f6599b6052a7aec2b70572020a7a0cd89172e00541964d89810e061c5cb857887070484149857f09c602240428b970af2052c3248cda8527048424b835d07062a6c73183ed003a13bc22182930af21d340c784ef0702063c04485a91b120b9429a4d8590fa29b457988b716f71c244f6876f13f5242654d84ef06ba0e2e00e832d852615e2195c9ef13fa2a2c512429382ce061c0a5412186c2189c149812107160cb4300829712120f6c7b2832b16f63ecc0418f4096f736145f5824506461b96372827886571d342718beb06562e32484c909031e0cb414b8b7b05260d8431384b900323d025bdc74d12130e2c090832d16f63eda196cfbd1eba3d941c58fb91f763ecc090829306c2189c19683d31f690cb67b28fb309c60d8425e85770972370419680190d0621cc48485b50ba602e43a388d519c62e447d38da29f7b1d347dc4fbb86e60e2a7dccf5d1eca138c1c581210526022c1fd8571097a3ee444f808101060d84313865f198632e27dcc37707153d761c5812105260d841ae8f5d1c0a) (q (ReplayFast.packedGroup 6 0x194c2ee871483cf003c01981e7091715c42458f5c83cf048405e867f03cd0fa645488a6865f1a0c197870483cf003c32980bd0cbe12f470288650cc221843238867077a075c750887515c2020c04080331a462432007c3e9024202f400781e70cfe00cc2b6467f8bfa15bc372456d8ada1c0433f8e0512c919fe380856f1abd15b6541856f056a19fc19c43e9801e00cc05e81210c4e15b41f48d890916381469188a10102020c7eb870b115e2b844864ac18e020bca486c6b90e7e37122b6c2bb1b190fa62b68ac103ce003c01980bd0242189c1de8b4107d224325a0c3bd168215bc19982bd12192d067028d231a162284462889e9583003c01980bd056a2e32541c57706521a0a372c2bb1fe90fa62cd82bd02923dbc7d941e7806615c42458d8907d2003c05e80331aea09142b981470ae211b42b68121077a189c541833103ce1b92541c3fb150609cc48685db1b7e005a486c8a110ca219c4308c5303ae3f0a2fdcb3d1d410fa605e800f006635d412286010dca003c05e80330ae211b42b981471aea17ec4bc86011f5a0fec3138a831e822d02007c90d017a2b04633866307d21cec370800e9e47066c20a4c6795823fec48686270e760ef419d8fa117723db2560c033017a3f8c4248d230ada3fec7ee82bb121a04841de862718ce198c7918331048e005c2c98ac11e113c8e6338d8900d602f40198fe310923e742bb4f1b942a288c7d78a2898cf3fec48680bd00663f8c42485770282348c2b68fdd05763c3409083bd0c4e199c78d8f23066206fc4598241038a2a1c036859307ba319c7d88c851fee3e2c38488c71842287a791cf0d1e360ef419d8f871e46287c7d78a249e47314c4588b3d1e1a3e1c7918ff70be53ff62678e1c9ff724343138fe314aa0ef47fcc6c71f4d3f8e0198d1a9fbb00cc05e81210c4e3e8c4248e0511423f5c7f180bd006624347d188491c0a02041de862714aa3e9a486c033017a17ec173890c9f3b05041af4c098ae215cc245814100d9243630085fb0ada00cc05e8121077a189c7d188491c0a15dc69188a110ce22740a08fd70cae195443088731fc622842df883d101200d4693859500622294010870d07f23e7445b88b91662212c4868a7310de340426d84d904aa185471c8c090f053f5e02080431fad15b62b6863f17f719243258bfa9f5b00cc05e8d7506aa1cea2b6c0330c7e02f432484bd0c4e192c702856d0bae0b9a2b6c3bd0ad93d0612081c68067138c0198f410ca600ce7f280329edb26dc50881d705ee2d246b2456d914221944308f6d113900ce7d684e30ada0fa41f5847906ba13c405e83bd0c4e198c7ee85fd00653f762b68fad09c60fa433184e9099a0ef43138f0d1f62319c7fb8f2910ea21f43ca8af31fba0b147d74ff783ae26e27d6c4e30ada19241f44baf975e23ea2b6c63f09e2138c26683bd0c4e3eb427484e30caa3b5405e83bd0c4e17f42b68d559aaa350a2b6c4e30caa3b54381856c9feb092c19c4ff38bf61c127f1cd67113d3f4e5128a1b13fa28844ef8add8e1216fc56e4faf92a228e462a4f87942223144d84c679f6236142f940339142229c43088670102219401a883d114a020c03f85b70e123f4c458839f09a613545738b0d006613fc0af872a950f3e1c00b48c5860a359a2b6c8c50bf602f47028121077a1c1431384cd1f5e02c42cc856d150e3f4a05ec0bd0c8e02f47f184e30246319c32f8f5d097a01a424b8ff30a7a15c42bb8d23153e16a435d8cda9fe7138c7e085129fe33f3c5f34fef89c63f0475f8b971fdb021c7a74c67824202f47f1812318cd3f9e50688df13652b960eb8ae511bd319e271865f1eba02c425e806918ce166c2cc86c702953f8e05e81231e83197c1f441238ca602f609180bd1fc615f47a04fe39fce3f8a7f5c0550e1217ac4e64fe7824202f40918f4109c617ec7f380b10e0a32d415b82b901013f9e05e81231e82138c2fd86271fcd3fa66d68a209fcf1c5c38282b705722292545c9f1151627fa746ce8d0e0902f605e8fe58dc21cd205ec0bd1fc7048c74bc65700aa272c4d38e9713993f864758a2695bb2b745c84fdf86ce26f26aacc851aaa1c2450f89dd13da27ec2df8ca29fbb27e43b789ea9fb701e457582f09fb312d42094fd785ea0bc27eac0bb008123ae4e5836711d5350e6a185c98b9227c2616c46d185934766328c7b1b89329e0b28ca6817b295405e4ad38ae615dc2cc8b96817b02f4462c59b086b048405840bd8d7202f2105ccb3147902f6091820b07c2138c75f8f4f0a2613d42fd84350b2a155408186570c7e189c3828ca7017a054c15482b715a62314452886710be008441e88a110c2227468e834705fe20d453a868f0d1a028449a443589c6346a105c1230242082c35c84349fa732e400b8d4b114d10d627484f10e0602c41de86270caa18fc2cc84351f393f464f489e3180e274221ac017086a080417982f501ca3f445128a1b13fa34744ef4fd198623eaa7cec5991f39082e09185fb0caa3b541f2857700d2082a53aca750e153f3e05a80409f9b0a443414b1f93fa27bc58f89a29f9707740e34fc9828a01fa738c2b91ce1346e1f38570924b249475f8fc70a250f9e2598b968247048c1de862707ce138c1f486490cc61ae47e24b71868e0c721f3cb71077a189c68d849707ce36243248fc49ecb) (ReplayFast.packedGroup 6 0x1cac39385ad0d1e065c0ae41e78caa189c245862703ce164c2cb8bb91432287c69981ed056a313465e8c4706e600520f3c627088619541f586271ad2079a1f5c65507da138c62685cf0ba20fac33dcdaf0a1518065f5833504e6339a2abc1cb055a07bc3c2446b88d6006229bc06b16b50fb632a862707da11ee7e9848b0e2e289a1f6c65509d20fb42b8842508f5142e090853888f714e429880f90aad0fb632b862707da110e51384358e2e28a21f6c3ed06c2330c5128f9917490fb615a8db706660cc40b3859100d60a4412781bf1efd0fae2128b8100890d7613983348243173c2e88040805b28646818a1e801f00cc323802d024202c400740bd89de00640a38578801f003c1f5857d0066125c05e835c87d700cc05e83eb17f62d021f5c3eb09c600cc0078497017a19246e3871487d702f4007849700660d7632483ec817b18fc019c033005a048405880bc82470d5452d40bd817a048c1ae800f092e0fac277802d086a160c23d8eaf07da110c29b88e70a1629441368a9a8a170fb433183bd0c4e2ff47d5447b801e10d44738355153510d605e8123001e125c1f584ef005a2982091c1230067003c24b80bd0065048e0168121016202f400784350a16048c1ea847b0c02239c33d892114a209b439b467b8cae0ef43138bfd11d63ea223dc00f0a16048c1d584350b0613bc0168579167e11ea21ac02d086a19ea195c72b065519ee2858123075613bc016800f017a0f541d486270cf524265138e85139519ee2bc83bd129a0cac7f0867b121125360b38925967e14e2285c0bd005a003c24b86551daa0f94277857902ce01b428583550dc22452285c0bd0caa3b54007849707ca02f40078497005a13bc2bc81670b2102f60168121016202f400784970ca6197c3308dc70afa138c1de8627124a02f4329865f097a003c24b86611b8e15f46738f110a1515962db8b908a17342c7dc83839a322e9205ec121017a00b405840bd817a003a019c653070500b6016800f0ace159424b83bd0c4e194c32f86611eba3abc6e383ed0a1615f44a680330b2e323c7e689258e2a34f44ac4033801e00b432984970cbe0fb42be86611b8e191c2b283bd0c4e00cc38a89648067003c0168653092e197c1f68ce70cc23d74323862714a209147dc80550e7e26f44e08eab138d00b64928a8b0242003c2b4802d11ce00cc54185f715022a7c1d48565092e0ef43138a9707da110c3318ad31a7a289a569cbb90cfa28c44d24a97924a2a2c007802d11ce00cc54185f704f6095431383d50c7e2a5c489894f1306287c5138a1913ba1cfc2df8d7f11b221bc71c8e471b2216b254bc62717722a2c01686570242003c2b488e700662a0c2fb8fb915030d545404a839516003c01688e7153e24940198569092e04845414a8b929a00ca541c3bd0c4e2a0c1f68649152e3eac38488af15c21cfc5454a838c4e0f5431f8a97150500b60078497153e16440b8856902420ef43138ad30b2a00b41f686490cc62d8c7e2402d95a6165401985f7001e125c54f859102e215a409086270cae00b4148833495a7003c24b8a9f0b2205c449280330ad20ef43138ad307da1924331832b1f6236147944ad395a60ef4313863f06562d5c38b8faa95a70ef43138d4306562b4c1f68fb11b0a19244a88c851e5d2b4e1de862707aa18fc6aa4a9f924a003c2be8a9f00660f6c1de86271ff20f6c5a04a9f8242003c2b48ce7152f0ad4789492580660ebc0078567077a189c25c8fcd0bee00644928a9695371b8439b4a978b36350c39f88d510562cc45bd49258066003c2b383af1f9a12e400c859b017b15f431380bd144a2ee451440bd974a231c4608b3115c21c2439f8a268067003c2b4856502420ef431380bd152e00cc4928fb511ce15f47f98a9f057a229c45089011f2d249624b892516320faa492c569152e15946738a9f1e260af41de8627124a2a6a54fc2bb04820ce254dc0811f4e3e6a492c2b51fe500ce0078121017a0ad42b4856506723fcc1228ce71535003e0078033075613bc2b845f78b26165c00c456d93be27bc4dc8a130fe6268a172c9450bee26d2019c2e5188a003c1d583af006615b4172865f0cc2191c32984ef003a0ef4313892507da01a454f8ad31f1a34f639f805511aa21e47de4925801e0eac17283af006615b432386610cbe194c1de8627124a14f44b2894d8b32166c4a6492585ca003c27783ab075e00cc2b686531249342e02a89cc92cb25946858f2b1ac9348e2cc894c9a17277c50d89fd1e863e7a633cd71141930b65398e6085cb003c1d584ef0ae2003c1d584ef003a15b417285771a463e425a0c627077a3c247c98fbb1e863c942dc86871eae17ba541ca83115e1c247f04a8395c22e7439f89e113fe28742e48c0685cb0b942cc800f09de0eac691894d8d8e0062172c00f0ada13bc1d58d23075e00cc74b894d0d860b924b2c9cf14520d0478d402d92ca273c5138a2913760d04182802c92cb2ee4486c9cb1d0a2892433c1d713551f1e39d83d71a7907ce3e381f28cff27ac4c6899e8bbb133c603456d9cce003a245cbb903cf1cfc50f89dd143227ec46a85bf19c62e42019c4ef1a4630b47e68018801f003c019848b001e31140f380bd0066003c2b688490aee05046da8f5c8adb079c0078033017a04842b682bb0662071438a456d8c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc3758cdb10b623c21aac4e30a2214fc76589a081bb15f42718b730dd6003c39d85111ea60d5c29f80dd0647335c15e870483ef09240d2857d09c635a4016866302ba189c5f58571123a12f421286eb1ea6058c0fb892511d507de2be8beb1ea602dc39d84e30a2215c40a383551a7e0c8c75c846708ca044c08e88a1091607dc17841a58c4e05740168663048635a44ee8a1113da0f2c50f8a191306253c4898f0d0e7e34cc46a88791056313c5518945034a1a2c5c04243849200b4331815d0c4e1a746b48a1113ba090c37189cb1fca15f430089ec848700b43318d6913ba05745088a190492189c48689ed0486272c300883311aa234c5d087ff0bba27ec2748573025a0d9c75a46018796260c48986690e4a239c12a8c7b11aa234c46c882b0f0221bc27f8e390b5a056c72a42438d3a090c30046e38d3a003c4908a590dc62a6a490c8e70ace15a41aa82451e221c0419b432b98f62712121c2a50d3a0cac1aa8242921b1a742be8fe48d3f0aac4e0424982ba09246b48a11124228922f2cc3313b509266b4824912190e9e15b85e4849335a4313802d0cc6277450c873f11aa2e8467182491c0627ea124c627074e35a450c815d142216dc39f88d519c621e454b8b0b0d3e092460688a08d3f00b40ae83a71ad2289439f88d3161a189c50c8a110b6e23546718879152e2c2c34f86bb0d7a122c0c78e9a8d3f339c395869f054a0cec1214c0d8dca051c0c94b0b89c62c2a1d3c66902ba00b433186270ab235a4489894f1306286450889dd144a27b42db8d7f074e384a419cc7b1395118e0fe8078874f0f2c2db8b3d161a2a8c541835106a6074460f87831066394c2318819055e1d8c1f983a698070b2427e4bfb9f1e1d0a534c3cb167a2b9c5344b8189fe13e40698c508487091410f82431141064e35d8192961717642378c910775090e0ee824304f1294658e89c6949b2c744de4443963a217a195c46f0d761af405e41938d7a005a016c193005a1abc47386eb1ad205745b98de4832735a4512802d0d0a26dc0ae832b142100b66b48193001e26dc0ae8a11005a075c17b873f16162942016cd691432110c50f89b702ba199c3138d330e7e07c446a88d910f2338c437802d13da28446278983129e244c20b89290b5f391c2d58761094615be42085ae888735a40ae89b71422378c6b4819302ba199c007849d056a110c57141939ad2064c2b749219866287a2b7c9b702ba28445128a1f0d0e0cae50c8bf50eb9064e0ae86671ad226dc5088193001e376c4e582b5065615bc35d85a9031e051c6378f1319ce0d7c0b68f528adf0ad422186bb0d7a122c0a38f131241110e1ba83730d76122a195c4e30656165c2c986bd09150cae21d80ff1d59064e0078192849313a40a482bd08862c5c19c8597049200520c9c15d1ad227b44db8a1103ae289450c85b70cce105c313834f05ee376c33b89cb056a0cac274856f189a176c5c08bfb11423a3c0a48192865727b451285b71306253c48989fb099e0cac2db8e5d0fea2d2478387bb05ae0f141578a4c97fb0af4221432b879a2a0c51c832a97f7260c4a7891306c21d0c46a88d311b2338c586886f16320d4c02c8761108a16bc24f8bb986ea0dcc24545af947a130c0cb85ae97031a445fa8a828cef19dc51c83508adf1764237856e96f723944d34b6396f2264252ccd3f14b12d6e00a8c888c4316dc47283051e9622c459e8b43059e214c750834d090a3952264c8e709f616b42d582550c41127634e84690992160424e4b4189921272571cae31ad63bca571c333066205045714b3f917221bc4588b3d033a1d7c2d9848119e12c660f88be8951722ec3b988b1167a2a2a571c24500d92b4e01e803b0c292a7e02a89c4953711a424e4a978c4e0ef4679803295171a043c64a83879a1a442f74a81833222c244ccb0d184227ba34bc2ff0d2e225c44c878701a635ec60682d294a315f47a9873b018639fa4b4c0590732248e40f83ce88f703f4201804482bb248c23d86570d4e05747dc4965925a183a46bc89511ad256667589a0924711ec353815d0cae189c02a8bb9139503c60788040887714e421d853288f711ec32b892308f6195c3138fea929b0d3c53a492380aa272a2fcc0d105fa042a23dc15d0bf21a6c32a847a9243339c5f5447b8c4e313423d48c59f660fea149c9df07f227f20aec15d0dc20a4c39a478586aa239a376c37512d118064738fe4843f0af410f456f88060eea233c5730ae20504233806c888705241fd8f13066615e4673817106bb12342c8415d801e195c0ae84430b9a1aec35e8dc5028e0dd4372835c888705742e686bd0d76195c00784430ade122c0a3818f0dca063c1aec60911660d740f2456f8886057432b800f0c4e173435e86bb12462944341856f0c02063c15a83388c03005c00a88c510c1110e0ae8657001e110c2e686bb0d7a122c30481471166294430081e506ea1b92300c27303c20cdc15e88a08917005465c444382ba1af435d8657001e189c2e687090c1222cc3418ae306c2110c24581470e060ce2245c4691166110c0a385730c021bb42c844439166005c0f28273197d0fb66db833487d7300c0f2423b884a14e20f3c01915d608ea0aec1e70caa278432b8a23143a189c4dd85bf144e1c2445b8a73015a22e443788b1161a28a44ab891b1316) (q (ReplayFast.packedGroup 6 0xc6c18c8157034e215a016c02d0c37008c2b780b10b5f1b1c65a456f86fe0df4105c6c50915032615a8377070e32a2016c023065a243478686270e5a00b438488b1116e22bc45c8ae7168629cc5ce886f0122186c20b8663019228344d889e713ea02b42678e5b156a14741fe820a8877005c00c88648417279c7238943120e3ec474085ad0b5605dc240820a81933c34064859b0b320bec38488b910de02444578b9d116e29cc4588b3d08762ebc2b7894713d202e44948c4f099e09ec2d7851c8adf0bec5d78709117221bc04888af173a22c45738b3d0ade313c2678c9f156a16b42d5815b0986210449487608adf219c4d585ad0b5624a4750819b090225a221dc9f713c623fc49d89ad189e02b421d86e281931c2445c886f012222bc5ce88b714e622c45a18ae7167a3c345078a171296243c4f589b513f203240eb8e47099e1c943108ea1015a2ad46f882af078a32cc2b7461b8c4e008c0168709116e29cc2cd8599065a2dea091cd2711ce1abc091432d8b2a0cb430d472d804600b42cd85990dc20bfc3a48ae2805b008c490802c88771a2c3c641a5988a275a064cd13144100b6011802d0192243439684170cc610ec2ca86270e1222c45a182ff1e1a0bec0d28709117221bc04888af173a22dc53988b1167a3c344e288f3125e271c4e489c1137e3ccc53489a71c8e313c55a868b015a1e020d2c2ab034a279c67c89f4834b0bec15581a519f22c2a0d2c2ab13c606944d64b0b91be26aa21dc023005a0324362872d065a243437988e704aa198c17f86270e123c3405886c706c22c2c17d870911761dcc4578b9d116e29cc4588ae711e624bc4e38963138231944df8f33134e373c0b98ab5015a2f14565432d89d210ec36280b10d8e0cb2396c0230c4e1c2445b8a730c361cb42cc859b16f5311650689e70bba27d2614c9d113a63036267835497db271c4e089bd1e66301a5bdc6c70172005c00a80191b4621cc2b288648e5b008c01680c905fe189c38488b1121a3c3437988e704aa1cb4585c6f3115e1b1405886c7161613341aa4b0b8b06160454bc37f10b7052c00c8c7c8e5b2714479892f12c627244de8ec1137d1bce36c8a548c3713a42ca86c501621b1c37981e6867f1b1454b40c9921a3c3401186270e5a1c2445888b7115e2b9c5868a73173a04ac48b8953130e286c50989cd144227bc42d88eb0c36133c3318795156a26e415880ad067e0c1436280c902e62b8e363898090b713a42ca80b10d8a1b1c37989808e5b189c42d8a13139a1c244588b430e5a198c6d84a9781622a2e363837f13011cb64868f0d10b6189c011872d13fa1c2445b8a7314362e444ef485b921a189c38488b1161a04aa396c4e30b2a1b1405886c70de632ec29d81e68de716540c58187151615e2016c023005a165448687531e1a34b445888b9161a21bc3798a2113fa2734509898712a6245c5a18b3d0c4e0aac46f8c23125220644dc81d109b2136c72386630ec61cb434487828de72434095461b93de133c509861b13bd00b601187530dd6003c379890d1e1a189c69688b1167a2c345a1885b152e04ac48b8953130e284c4e68a2113de237c627802d1372198c4ef4aa1939a2a6e19e82fb05563a7a54bcbeb1ea63d3c0c380b0951710ec11d485b8ffe2d0c5868b3d06b6189c095891712a6261c50989cd14420cf446f8c23055624a44dc81c90cc6216c76089ef19ce09e4115831906c202c2534c9c5138e16dc5bd472d8e1222c445788b9167a2d0c5ce886f012228ec48b89531436284c4e689df0aa627f42db872d19e20bec1558cf509b2136c0e883c91495296627185731e9e145a526ca1b0bba27ba492c6ff0292341410f492186ee02c2486c6b9004523ae5f689fc91430dec7c28019002a229a42dca4d13bd20ce06581d4902b20543a0477b8df637ca333c5b70ccd1bc635185830ddf1bbc39c4667954207542f7449d9c36384a1aec5490a2109261b38c3e82bb176c0e340dd93222c744d1402d967a2a8c0ec8a68804700b424e866313c20d740ae8a27143a189c01184e30afa358419d82490dd61bc40078709115e2e7417d8e9f0df60aac60389cf13fe34fc54d80dc849315f41244023805a127433189e10412057450a8a1d0b6e289c4ab891b1316189c4f883cb194a1c2445888b711722cf4416886f1822391c71c8263183e1e0c3bd81d11ca6008c06580d11e751276016815d144e0d7433389bb142a28742db8627060a1c2c45888b9167a21bc54b849d09c615f428886978a923a9a24ec02d1f7200b40ae8a2706ba199c4dd83050c4e1c2c4f88a15143a16dc4588b3d152e2d0c39289571236262c78e81d711ca12141e282b5106619a424e869706c22a2a419ca2713760c14419449d893a2b8a42bcc1f1ca63a645294833944e288c313870b11622cf450a8c4f125222e443788b714e616dc4ab891b13163b044f08663137602b437147818ec215ba371c5af0c1d10d60f68edc86bb00b45138627086905be2bc816f06b9180615d833688cf00cc441428f851e0cca1aac2ab0f290bfe2be88f10493208439a88ed10ae059475f8f5284873ae47a941f7985222c20d2c1d705fe326c019cb3d1686395c40c402d82ba189c01686630492090c7868d69143227740d2857d03ee1cfc46a88db19c61dcc5c889fb0b2e03744e583550066) (ReplayFast.packedGroup 6 0x34b2126c3e91abe35843518163049935865d288c717422fb2126ca5b174a2304570824d0b6a1cfc2e48354849b0934534ce8513fd09365d288c115c2231c41584cf0ede0ef4301869b0e7e29a451141df8b9a1a6c30186051daa078c0ef824c9abf0fa40b18a630eaa383c2a84d558b7e3cc26a1ced5044b3f34112868287d31a8c1f48d41937e27047a3841d13210fa61f486a302c6015454c854d158d09fe46388c115c21cfc2e4827f14452a6669e8d411532173434d86f70c060ef44404d41974a2a6446085bf15c2111c5114d3d93e22654699c3671d96121c3a14d2d802222040e48e76910322045d248bd862222f21f4c16314c61d5436386c50a9a1d3c1f48d0586fe31921f4c7550e9e1b143638f551c6a0dfc588801505560fa2679c3ef09761122670c9f7136626744ec84cf00270bf40094cc383923d82351c6a30eaa1b1449086a30eaa1d3c36286c702c61c6c35c8f0d198604aa11dc4e90a82079c0c3818b047615e266dc37f1b45330e1b088c71056330c187837f184e2c42661c8c10ffa232444a89bf19863ad41aa8455025a13342bc4cc393ce2a444f54cbd939a27bc5148f431a16213c18889a298bb133c24e46a38d461bca5f5c545158d1a8e351816317d6317438f4beb8d46151465245ff94b623cc4b189c1139e27344e285ff0e7d1a8e3518a5b02c632f438f830d00aa2faa65ec6a302c628b2351ca5b0d4632f45f5cbeb138132f652d8c7d0b6e2a6265dc9a5055622a254cc2ab12da326a351c54d0d4615341558a9898bb317465d89cd174a231c4158c271ce6264265dc30d00a931764df83a50622317252dca5b137d329665289bf139a32e64c88ca9974a2d865b08c26994b31745fa82ab11523a144d24c9b93fa3d1c4d1496d974a231c3dd84cf12d92a6652d8a9919363a145094c9b94b63a144fe8cd513bd31764f789f1132a2e9462e8eca992301544e089bf17d73d1c4c84a99942a17244f085b7079631fa52dc9ef0e273a144f846f3938e286c7428a1c8d472a644e2449b8936124c37a43a580aa26fa195c6331361058e011832b0492138c1d2857d0e26144c5f5851102c6003c3518fee8493008c32980230cc2092236cccdb19350926195802304921d443a782970cbe1ae436c86c50de6296c2c085830676324264dc01d09e22ebc2bc4c919e1a0dfc71a8f5510b62bac6328015114e1c0c5f382ab10ca21cc43082f519c1092601186530491323e07e8be6991327844dd87f3134931f64e28a1513ce266c5c7c367109d09260118661171e271c50e8fe70fea09225c7c023171e197c0118e730c4e31f454f4c7f9d7613e263ec5b700aa26fc4d389bd16ea26441e587f30df629925c7c0230cbe2e3c54f4a8383a22a0a045c08b09d215c438284250bb614e46d78040984327344f78bf594522dae4d1872d9e86213a30dc61b13451bae03f80830102216a21dc3cb13c10cfe00a843a86570cac50d80230ca619844e38ea51fcd0cae19580230d7219847dc833f0046273419586b90cc2015219fc32b00461ae43308653067e2a7c33086530cbe189c02a88f312c6269c49789bd16ea0bdc1a7872d09c6152c6f686eb001e14540618b6a972b26b417b82ab19c125460da8042867f0cfc011832b0d72198432f8951171f015454c4afb87f22af254cc9c1137e2a5e66a89bc92a3008c329832b0d72198432f86270bca151402a88f312c624bc4de8b750e5b363c4c846219df2231a2f2c4e90e5a14ca19fc0230ca6198432f89d7067e34dc622433f936227140118b8f119a1dcc6e88e7313350cae01186610ca6197c786832b138e26cc5068a1713b23efc50d432b867e008c3308d0b067e008c3308fb90046198419f89510c4e008c32f86530cc20cfc1958a9f1e1a18842f2868717ee270451ccd5d172118866a083ef0c42254602a89c88c431a1c54c8d028657008c329865f0c4e0cac5068a1713d2276450d86870796308451c89448657008c19f86611a16008c329833f0cbe3e3454b8f0d0c4e04ac46388c110f2338c5708b9515a60cac3108fdf0e8118864a889c912fe2bec792862092a30f2c3438bf512a131c6155833d19c12a5e4f789bf13d6279c4f8868717ed1cb6298842518a10cfe01187550e9e1b1436386d9001e0cfc271872d0af615fc54b4a8f938e283450b8a1b0d0e2a4454780ce867f008c3aa86c70e9e0d8436286530cbe189c19f837f1eaa38d405c8c65002a0d044398865006a20f44048621114d31be271857d12391ac635885810e6931462b88c710af120ce069883291df23bc4fd4c0d8d6607843044bfd936626d42df89ab181a26b25d7c4b308e52ad6523873b0c122aa613983589517308c6324a83871a0e3c13e8175155129a62df835492d312dc63f492195161d3a0c0c181031604a230dc9ef182a27f2011c0230c3524363a982fe8f1b166c064474986f601fc016c4f117f9008e01686550046189c3a485990b36165438488b7115e29cc5ce878c90af1b1c7ed478d8d8e368c00a80b9002e006470188728f032f344574749804602c4011802d0c4e0cb432a8709116e29cc35c837f06fa1d22246c48d0af11d263628da3002a02e400b8019113a36b4439472d97d63d4c0c38f4e8dc7239c3578b768c4316dc39588c710f22a0c46087fd10560f2c55186b509f213fc34986fb09a6))) (q (ReplayFast.packedGroup 6 0xd944f785ff0f8512463ab865309221c623e1c757188201522ffc5ff0ca6124453145ff93c6279c2ff871313a20fe4315877f1356237c5e687f08eff1d5c3bf47138cbe153453145ff8eae26540ce8c411356237c73d87f886cb1c941b287131ac235042ff47138b32166c3638c6486cb0d94389885714d10d9635c82ab0e4a0d9413f88eb10ae1c9452d43658b32166c3aa83650ca60aac3e18e0f12d9215e26783448f87194c7078d11132915be26c83fd10950d963aa82ab0256231c46088cd0fea338c3dd877306ca133c4fc89f50d0e25b446f86b517fa35444e943658eaa0d044f189e711be2ff41b28d510aca30a21b2c995061a36e41b0885683b7307c3c18a530f86032c16882d505ee076a124c3651d6900860808a190ade16fc50f85b7139609240108c0d0e4a245a621c0d309f515be08089fb13da133c4e58345020215bc5124c0d944a1b64508456f8ab204044e5856f0691054600d8150965f006c5974ba38b2e3e5258cc18f16311596315856497170ae4623417d9d6605f2026c2f90099100601e840082a334840a84b7187fe2e8a597c2b9191d2c660428e86959b18b458c4a8785762a1a056c5bf0159155e2e185568cf71bfc33d450b8dfe142a421c2ab16e120d62e88c4281270814049474d8ba2303227bc5cb10850c9e1938ca6864b1d346e0427787560c92025c27700950d161558c90839b0d940cb8b2e81d71a8473a40df832e16b2010c10102c6073401086b90d3a0d144798963138e272c4df89c11e66273c5e182fb116222bc45c8b3d15ce2d0c5708b9d10de396c28e8e4707fe06cc06f82ad055e1d0c1b5892c81bf24bc4b188f30cd21c9407589c50b9a037a075cd5519ea00240758aca868b04040e680210d721a740b18559069213dc334872505560cf417d870d116222bc59e8ae716862b846118acd05a20d140e480cb1cea31ec50e8957131617246aa8a1489ef374c4f843499226253c50c89ed13f6289c26782ab067a0d9c63d88d511a623645d087bb0ffe21bc72d85c10b86252472380a91cb23852010c1cd020200844e58bc3115e2b8439f89cf0d8a29f43638d04804307341a4883505560cf417d870d116222bc5a18ae118460b4463d81c902021c344588b43159a2b9c59e82ab02c6316c4fb896f127627e44ff85bf0ea6206436284cd09ee350c4fa86a716d6182c2e785d114fa2e2c0104d438c5233d40e88c4f1701316e1558cf91f5216d4786875316d520d60808a1913f6287c26782ab0b7e2064469856f18f6289a2b7c101071715bc53e4349839a04040b189ed13d23cf45e182ab116222bc40c8ae1069227c41b3838a8693278c5e188b11686308c0e484cd05560cf417d82d1126e23ec3a986c50692040c41a89e70d4e316c30585cf0ba229f44538b8b8d8e2b1400a483589b62f0c4588b43184622ec3b98b3d067a0aac17d8aad19ea074413387970fce3c8c06a4349932a3dc446841cd820220d448b8101106a07340818348922f0404696866902c60aac19e8d4305f61c3461888b11436245c4a9898713fa2cf45738b43099e308c1688df30392032c6aa8b8b142535563148df119ea39543334d438556058c50c89fb144a133c5d28881118e0ef447785b50b6e331c5084d2d93da32de60c89ee906b272c60c89cc869320d41a44c919e622e9241ac2ab106a0bec6188a1b13fa3e945104835855628644fd8a25143e133c6aa8ba4869327b44f789e911f625ac4f189eb05f62f0c41a8341055622c4346868f161a2d0c451834905a2136c49a41cd839a324469641cd93da27bc47d896b126e278c4ca89eb1e7a0bec60d8835068223440ce82ab116222ec346868f06c62c345a188190ee60d2465b84d9072a1d8474581cc99230aac6484d2d934230644d14c9191520cf44b08a2499133f7c4278992923b3b2c4c946d98b9a1a843018d430c0904961b38c7b024a3ad22bacf0d103111ee2a0853308f614c2126cc8914290406696824d02c61d5c08088211ad21ccc6208e0f19210406126875702c61c64248810109d21ccc6b4891c89231d5c48a86a716d61cd42e788e704e609c444384910de90406696824d0eae058c38d82f51c1e31042ba85810b06239c4768737067609c425686d70db2021414b829502020bcc1548055137e270457489909ad316042c188e711da1cdc6afc27109971bd425684ca8aeb1d5c39a873911da1ab40b2857509660eda696c24d0ea21d3c14b8163088a1ae4362871b05ea383c71a837f1eaa368c588801518ca02e401888a7099e034444e833d0b7e0b4465dc3550fe12dae35886a712811aae3d98138847708ec38c424d8d5632ec0b186ab05ea093438c854504761bcc65e89cd16d627ba65ec6f318b226fc4ca834118ed08ee3a786c50d8e08ea65dc755197a1aac1268e73061a1c8e379807518b226fa379c72313e11aae12681630e3e151437986ab0e4631645b589cc98b31c8c5d288c710563a1461389908e4728a465d89ce8de709340b1871f0a8a27bc4df89950682067417c86ab13e20d9c40a46ab82c63dda133c4db18b1077e0ef85cd0d36180c3028ed504cd1a8e188872287d31aac301424d849a27bc4fe8953122e273435185df05560fa46ee8a2887d309343aa86c51241093612689e914a2230437989f7099e271c35181630eaa1c6c1aa82f50b6a) (q (ReplayFast.packedGroup 6 0x2cbe59780e0964b0c346c54b1f939e27c4155824c88c714a42318f7b05e12c5e127833495c70c346c04ac78af22f6c2b947858b26165c29480790f0914ae2a0852b0cf20ed43c281f901051db63b681c105e5114622783af08a12a662c98597002e2e8a527c2b506e6293a071c14909d21bc407e837301820ccc0b680e2952f0af407e837306ea01e41774a6b81f22eea52dc5451ce638cc1b98ba28de30ad473980f9061e38cc2c986ed17cd1b8e37886e2930b0ad4626830d0a4e176c4ad858d029203f41ba8b1712db026c177495b8082010c177491787b2180a488cebb182521ce61b873e8e93220446746b18a0617d21bcc4cf173d0d962cd8748823f1aa46bb405b8e0e008402d811f0d8e1d5436288811b45047e02d89ff10e60e0c4fe405b86ca1c1c010837900b624443588a1b069e1cac463882b14d6194c53186c70eaa1c6c3628119023e02e42cd837b1b0d244650e84910706286a467c07915d60ad446748bd877e32ca3c6cf13049d016e02d870700420ddc3aa86c50f1a1d3a02dc05b10e62354463873f11432e94514487389220d9230dcd6916e5181e15a82ea8a430ef4216405b8c0e016c1bc83650a4221cc1b2861b06f121ce1a7882b11421cac4608ae10e7e26ec319841d13c11486303837906ca1c1c01085210c37133c4b684911056186a290c82b0ede22841de88bd122a0d3c6718ba1099e1cac4608ae10e7e278451183f90b7e148443986188c0f016c1bc83650e0e008435888570c0e1b1c3aa86c51302166c49046079056133c613876f077a24443138a630eaa1b1438d86070b6a1bfc38085cf0ba21eec4ad803092231b1c3aa86c511022c4202dc379122e133c1b2805b122225b62488ba112d92446415876f077a244448ac65306912446671841d1229016e1bc84cf10562c9448b891106ca22842488ba11056261c02d89a3163e26e432980e901ce14741cc83bd07fe24641a48f48922f0d9448b89658ca61d54707495b82923362303c6070c0638f445988f51f0a0aec0a08338922f1c1c0108365122220ac1bc8b250d621eac48b89a30d8e263436280e513020ddc0a384aa922f338c4158c270ede3a044ad898f077a194c3638bc506921b144cf8b110b7e02b40b989649223215c1b28379122212445d084cf122e25b620e8552922f196c671882b0ede0ef445e8349122b2e944608ae10e7e27846d68a2292230de442b83650e0e0084248882b1142196c5d0882b00b62c7c07283bd06921e140f68f489143309c1c189a49103166c43dc37b0e9d0de61b2870706f200823a8c87b14851ac63a889150d6234fa1bcc37913e212441c189ee90e707b4072878486f31b1c3aa86c506f217fc2cd874e904b075c43c882b1cbd1e1615a8c9c8dc71cd43c287368d4715343328ac68b8711bc05e437986f222821b2c70700420d942d7c7570dc62dca255c2b505da2614179436586ca284c4f78a1b13fa326c66a830f0746277a1b2c365070612aa293c5d90a4d12ae50a89f1174a231c4158f0b184e0f2c4d289e108030c3c1d1c54d17550d9638380210d8e1b141b2859b1a46005405c85ff002e368c432803119aa21cc389885c86cb1d54363874f06f626043aa86c70e9e1ae47c2837b1e1a00542ff80191b4600c4432889d099e1a1c5c243498b9a331a050c5c30b8216dc37b83410e56231c465882b174221bc3b78b25193e17747378e5b0b5602847008e2081530c2c70440218152272c01085590b5e0d2213fc6610d45077e5fc89a483632fe44cd40a9804215641b286f70df2077c4a389e9121627dc4e3827f067a244450e8f8f18f62c5446a88d317421ffc72d851d06360c641d18e59015206c470a427f83be27dc4f48a1b12161bdc5d288c71d7a10044158ba10a3a128c41241df8b7e16dc13f89c51392194c6a081de84ff245c2df85b70df21bdc13f84910eae310454f427f91020154330896d0956296c0ef827f14d32e945104a5b94263a1450a496d98fa2a645fa4881937e278c4f880551a7a0d9c2558afb13a1100637b8ba511023af4463802b10562e84200851c922f166c2cc85bf0d8e005400c80170d722272488c49111531ae47864873962222a44c0436580420d944fb89e9099e271c439849d143921ce2cd85990d8e02e22ffc015003217fa255c54d009e199425585a9031a060c665485d802a006400b88728bff005c45344c98cca345a1b2c02106ca13244e089cd137e1d5c24889c50bfe26446f08a968bff26fc7a389c0899300842ff836509920154330885d12221d5c707491193fa3174514485d8f862fd23bfc7571881132601083650b32166c264849115c5132601083650bfe0aac264871312221dfc42e89f513a60cf45ca485d8bfe16642cd82ab067a245c4a181a513ae241c4bb89b1162a215442c885d07f218cc17b8ae7168620b45398773059e214c2148615168e307c143820d085e1e2a48bcbcb19aa26a446f87f714e62dea488c9fd1222277a264c59b0b322b8c3aa82ab067a25b448b855114c6198459584c9034a266c42a8b4317f1132647584c90fe22e742ee496d8d8e368a48bc2ab0eaa2cac20b833d099e215c26489b1133632ec76944c9899e23ac3f887f9173a2bcc437851d01220ffc48b8df10991245e39a88210d0a0b345fe48eb867a0aac5fc88df131d215e3aa8c408bff) (ReplayFast.packedGroup 6 0x5c19f89811106066444e47818b36166419687810d8e122a3c0c6bf0b3616642ca86c70172368c3c0885c913328ec5e1487189c63d4c2888fc10aaa036c06b84630b9e174454d885e904b318c53b8cf08f030fe431787811785205650689d7138a18bc15582fb1299204e3638b7b067e18a405c40a986fa02a2407cdfb13991fce0a28ac68f5b17542eb807e8f1b2d0c586812b1f12284a3c2c2bb05051db62e583db02de1c1415e80428ebf287c508868714491d460cd838e865b1afc1964749856e3c52391c5b917fd0cb63aa832c8de30bdc4c746e38b32166c00c467f802a006401f4169833e05a40b5851284cf0744133462181ae1452196c6b90d8a0cb46f68620865b0cb46ff462185fe1b1c62087490c421d3c2cd8b111a222602310c36106fe38d47aa80b9002a2c444c08da318ca2d6c181889d101200d441e8c75033a0d042df880f101a204c15587f50f762c3443780cf1982369c26c875f1d15181e7f389c685d30ba400745f78cb22afa1f2ca951c7a079403583e48b8707fc186897d1ab116be25983b11b950d960a3837b0b360214043836509de15cc1db8537162d0fb601683238d7e016a016c05b005a0fb42ea85d70ba60c8c0a3818f0b210c8e2d7805b07da1c0401685c30b260c8c2fb801506e639e22fbc5d70baa229c3a888a48b8712e42d44591810a01fc15e821e88cb2ea439f43ed805a016c25c83ed0d862cd400b43ed80b61adc02d802d1632191c25c83ed00861b0c00a43ed8c8e12e400e85a91b9a372a10fc78d067100b602d85af005a1bfc2eb85d307da05241fd848d0af214dc0448465043d12360a4848d07f50ede6db83b700d301a46da402d80b61b04016805b0c8e0dd420f421f8b22093c0b8821e8adb090419b448d891a3072248c4ef09e2010a20fca8d1b9502f633788d70e8100b62d7802d00b60fb436080bc87db17542eb85cb083e227c4528c3310c902f62d7805b017a0aec36180170d6e051c789833306be01a40b883b6817b16bc016805b0c8e124402184ef0ada0fb41d886c30179010e02180450c4915b62b88573028e372c1d8804487db16bc29b805b0c8e18943618979049e051c1f645678032005c1d2452793e227844dd89a500262852248c02d04761b3400c8017008a372a247c5bf0ce10cae5e589d706562832244c01f1c7911ee6518ce11419118e1f48603091e01b211dc23b028e00b4372807e8477021404385c280b7016c04585950eaa0cb411d42d581a20b52228c85d0bfe2d6c58887f3067d0e9602280410a710e062a08d8a865f3ad45418318864703e4187896d1c650b9e1c08fda844f0a8c0fe8226854f294450d428f9436284c2db867e820319845f5408b8116016c173810106460a9c685828f02562e7c68c86f2854f1984153432385ce022c02d87570efe1ccc71f8fb918fa1cfc02a88d5137e26f441289a68203016c04581010b2e164c191832f1a160a3c5cf83a500aa32e2197c5970b26198418684630e3d0c8e3ab869d10421cdc473856704da1af4341838100f22bac56042e780b6022c3298491054e342c147841d0e450a3e0458d0b00b624e4147854517290a9e5f58ca4851f316465e82f9132905be2e882e681c70a3c19b408b80b6022c2a0865f0e3e16bc0b784e9056a31346b982a701c6114419184070806011437681c506621db46db852f0ae2298423984891c9d038e15a854109d2173c2e8890101c611ea153c2b500b61504274861b0a4e11ec7cd80e381c62a62145c6f505160a9a045c5af02de016c0458a2913e21bc44d28b611141022e371808b0b5e05bc02d82b5189a0cbc4f48995135627444f78303033a18cc1a7881506c217dc2b6814901fa038c25545f793de0d3c49b896b11f6279c39581d70c4115b62e785d1114d0cbe0b7832f00b616d46548ba5133a264c4c788c70f5a18cc67185cf0ba2183c3c283ef0cf50cbe15a805b1372277c2b689a305ee011c2e785d10bee22943d3814901fa038c5708caf0955022e0b7805b065e181c371856d011627a447d896b126e279c4ca89d110ce2f246c7408b80b60ad429384e90c36022c65487858b2e164c15a8b1101c621c2045c05b056a149c62684e90c36022c6db89250ea332a4438456d93de268c2b68a131372277c37d80128dc7016c0b786f08c0f1d5c371416f80b605bc2a08b248a5703fc575416f8cc2181c295816f1f1a261402d467f8c562a8a30dc2bb1d8d181e3ab861a8a57016c6268661061a1c7c4c2816f19ae14ac27487510a7203943bf8a5b0c0e27a44ce8a1b184e0e5c4c6460780b63134330830d0e3e26140b78cd70a5613a43a8853901ca1dfc52d860711aa234c3d58b0d0cfe1e1444c89e68f0b2e944c689a28ea30c3452787848c0f016c6268661061a1c7c4c2816f19ae14ac3bf8a5b09d214e4072860713ce27ac4ca89d113de18ac3438199033a0be41a787510f5204342118fae8c0f181c65487ad9326267c656899a8c0f268c50989df14421d044c6862b06c21eb4616860694b70c3415a8a6b14b505be02d849102dd17de4d1819d18c10cbe27485cd122a1a6c76a86bd065e15e42bb85f717bd231647a860282df13a415a830d189a293c2e785d112b6052407e858d01820dd454b88c50b2605ba5d1cc8913792e7e2a084e901f20c3c5cc8b95087e14d25cac0f9061e)))) (q (q (ReplayFast.packedGroup 6 0x8635c820b004206644b48267143e082c01084e90d8e0664245838b01fe255429986bf1432058c409813d14220e942018433158e39c4305814512a205fa09ec0bb0476099c4f68a250416272c58e88cb10de232444a834102e6260c4a7802109d206646568b0f1522277411a8455065a15c42bc89a10a6e04f40ce806d0b6611e425086a484771ae4362826700421b1c0cc848b071629f2105c6c503321b1c133820b0476099c01084e90d8e066405d83430915082e3a9820a84cf1b1435c8266865b03dc5c9426783321b1c01084e906ca0cb41c5874f0d7e058c36d80ff12aa14cc13383a5080610cc5638e710c1605144a882f284cf00840cc86c709d20d9407f895507de0e2c35f8267065a3c341db8403158e39c40a282ed008a0bd46f4870d19fa22c456f8b0d054d0ede786835b11f62b7a1d2c67916fa180a1c5c4e90316061c1ae895486cb00542b3432d804213a436381990176123419682670ace0d0e0a38365003e2b1a196c37b1f0a00641d24267833229f211dc3770d9e08ec46740218d7200820a5ca530ec6307c3db8231068604e418e4123899a2062010c1230d8e066405d82670d7e008415a86c50296122a133cc191786048c1c586bf13fa099c267832c8717048c05d8cb684cf02ec09186c703320ad436288cf0297051c1db814706f60cca091c19907161b1c0cc814b024629f43628cda829729f4362837f1eaa38d400a889c82471afc36281230b7e02ec0cc86c704ce133c6f58a7d06fe31940a58bc284cf29f4362837f0bfd048e05d89e90246133c3a9802304ce2f0a2bfc26b049d082e440820a8af70ffc6834575807a00e46bc893a8adf20645de44c793ba0f2c50844098ef2078c03643fb8b72212a0ccc0bb064606621f4c6410b96372a0ccc6c70b32166c35f80b9196a005c3718015107a202401a85951b4602ec2ff88cf18ca0aac58a8bc305f60cf445888af117222ec0e6896115ce2d0c5ce886f0ee60b4472d8d0701960ffc3c880ed06c61e8412e819886b7306450d432d916222bc58682a714d216fc5d2835a84cf22bc45889c705560d542ba85b516d5078631a8a0c83331d8470085aa82970d5445740bb8d7202ea06ec01d0331031e67e870a817702ec06e83dd07a60f84063890d065a138c0f086bf07ce1b1c36285710af231442bf814b0c42066456286eb1ce207e41794243809e23820f0c0dd018e138c1f383fb0ae1037633f86c7018e0cb405d878109c6090c2bf8ce70af6037447a81e107d2173c37586c503331fcc42d40dd8812090c67382550af615fc33f86c7018e243405d832d09c61afc362885b01ba14ec4b840dd8c42082406e8913129e287c4e58a11144a27ec1a789a1174a066417c819d11822034008841504ce1f9a06ecbc311622c345bc80dc8893289476b89a08813090c2bd8ce70afe19fc063832d01761e04271840911ea07841f4856f0b9e1baa204c0bb0a92090c2bd857f0cfe1b1c063832d0f0224342718e4d0812216c1bf874f0d7e1b9c2f286208813131c2298449009e1024310478d830e0d761ae85788cff0fec12146218c4219fa121c0c7048602ea33fc75f0cfd1e0632480228cff272c5088a19059a26da063c5990b36031c3638014818f166c2cc890d01760cb406383bd07c21b1c65a898117820cfc314844d8d7e02e2100c37d04020adc17940c78b36166448680bb065a1b1c65a86e31302005c44e80450cfe031c19f8655089e11342a484bb1622306c71888b8818f005c33f80450b721a1c47288610cc6113c2a480c71621089e185804f044d023e047895e8c4333f4629878d116117960278cde8adf152431044c18cba353a257c37d1c6d11ae32185cb07d10d7625783b1158d090e271835d0485099e2dc826706a9118e24085aa86b70d544e64253944216e450940bb8d7202ea121c4e3048615ca090c5c10add02ee129832d0242118c51289dd0f021afc23585e50a7e268405d8ce704aa06744e583411306253c4898ba505560be446588cd1de221bc3b980cd0b6637ec5a384bf09822bb205dc6bf09c615c42b984250175094e196812108d61afc231802313f6287c5128a190b7e27743c084e306b621c42bf8ce7174a210c463812d19c615e42b28a1111ea07846d68633136e0a940f1860b04f22e5c044825290e30cb4090846b08c6289435f89fb143e28642df89dd0f02138c2b9812d1087272c1558983129e244c5d28c911182232c26c84db0ffa21bc42180df046a08dc61c8e6b147911ae1fd8121065a1e042718573028e1b1c10544638f021d4c6374121824215f423587810d7e118c2f2853f183220565bc89a290271b6c3a7446b824215f435f8c19143627f44ef8a210c5e2b72231c12107f7339c1bb82b51e261b1c3628147119d04863c086bf09c615c42b98425024202ee29c80bb030a2922090c12109c61e0468d4121865a243427186bf0046048443887810ae211542b98a591ea614440618eb9023a2a8440a8f0d1bce07b45478c630c522c8a090c6bf065a008c27187810ae615c40a0812109c612f47d18c0911ea07862e881e10c09048627187810ae21b1c2b9814708d605041fd86bf065a008c40988f51ea61444231860b1d720474380812112a20bba409c90d09c61e042b886c70ae6051c23583fb0d7e204a47dc6290c5e275a409c6c51026) (q (ReplayFast.packedGroup 6 0x5e2f083b30c4900563758dc5089a006400a801700f200d41b08aeb00621ccc6e2403f88c613e201ac109091600d45ad83050c6200c46028dc480632bac01089750212122c01a8b5b0c62006400b801504461c3c458803109ae368c26888a7008a1e02018c019002e005401888650b6e0b9a018c0170032005401f88a7004225d4268803516b6042424586311a960ef405c88a50e1222c401888a302c61a842e680c50c1211c403581e4818b1a842e6879c81730424245803516b618c400b8019002a1e14384403f807e2604467810909162f0c4588b0d0032005c00a8442807f00d45ad8109091618c41828711115e2e7400c8017002a16cc42e8283004225d43068aeb00f2233c179885f17ce00fc3a58d4d1b4601840f3403f806a2d6c084848b0c620c1438888af02fa058c2df831301ce0d5201ac017003200540228079007e0cfc3a780b90ef2088c3758dc50032005c00a80310212122c38688bb0ee622c45a1825d0ffe00844ba8209006a031426b88cf10be2a2c19e8eb510320b44051875a818b042424580170032005406288a7008a2bac6d1878196021e023a7c6450b961892111c10905f6122a01fc109091600fc60c8980807f005c00c8015018a229c3758dc50212122c2ef8779004225d401f80790ea623c419d8cdd05f600c43a788f90b0a09c4111870d0c4e192c3318d89115e22ec53a80b910ba2e743b980c31a9a36e46d1883916211d3e3758dc50032005c00a80c5114e1d4c018810909160bec478833b0ef200844ba8809006a349c410885f02c616e438688b111762d0c3ff88191c921dcc16882cf0636137c6dc81d11bf103163758dc5004225d4268810909161de41048019002e005401a88cf10be0bec018833d0e1a22c445d8b4310321dcc54582d104ba0314065874e8ef31bac6e281090916006400b80150ef226045e1878591622c3446784428f032de458847798dd63714467810906c21bac6e2848b15d6006400b8079002a217c17882f3061600c419e82831dd51d3e3ad80b88e670d9c52e885e8dd7042424586eb178509a613482228dd722bc570873d15d601e468e8bd90e851b26268842081cf005c00c8015008a2bac26b84d11b462c0445340c58b6a005c00c8015008a01e4364862502c619142dc886481670aac26b813501ce031477d80b30ff1121e1558b1a85cf00c440c4109802a005c00c8109090e368c17386b900421afc0188d5702c625d405c885d0b7e114626b8d2485cf1d3c588819d002a005c00c810915d601e417c8dc505ce0c3422888a505060bcc285c361170d121e29e86ea88a301d442f82b505e60d843a184871b9104263a78b110032005c00a88a702121d5c65489808213005c00c8015114e1de4173830d0e9e2c4406882f90f02368c228805b0e66005c00c8015114e25d42688b5b008a2174084833f0ca60f942d3850a88a32d6c58880170032005445380d1008a2bac03c83e91556219442e81090df611423c0c01700320054453874f1e8e2c423bcc74f16220be400c8017002a0084064803112ea217c47e833d114a11145748da28e9f006400b8015061e0b9c35f87550e2602e438d8ded1c7e217432988a71b46335443242e78032005c00a895b056a0b9a375c4e1120119f63538a548b670f84022807f0106020401f86550b661a9c227860b0dfe172c2a385490172122c588867d0dd6145a33ec8f903c62d6c318867c8dd72b3c39d45c589b2171440c46e7960a15144c986a500422754790882b118e2e9422289de8dc714bc0c68dca8d4b278427a8993174600b42ca89d48a57014422942d985be0b643ff8b4306c2308c19e82ab03920c64168822b01863d442eb81c6808701ec20681ff0c8a172c3608b8b00860adc68488350a551a5603085128bc70c343e0448d95021c2a21dc45b0cdd002e5868ae709a21cac39384f904ca057c2428c1f00b2207c44d869500160b1c21d848d1031002e00580a50bc51a5657384d109f20efc21dcae709f21214740843b14a519fe71888d88133026442a4679833a317a2e4c7431576341a2e3c5c900420d962e3836513c518866468a288bff28045048687140917964ef83cb1425171e1b28d7c8b8733ac4cb43e98d820fa21cbc397021d16ee7898989066516a669f85a9066515b615d856c85ab14f42708eef153902d627085151c1a02d400e8a9d1fb214d2133ca1504ce2edc5134267882e082c4f88a1510560b540eb89bb09f227c42e484d11416099c2a289a501a2399216ac82b142a27c420b820b0b761fd443c8aa317a618ac4dd8a1d09f21bec2e484d114160fb413389cf0a8a269467482d505ea0d1c6258a288b771bdc27c40e181f203822d9c6a71a8d16a615e87848b471b9c229459b83920b5a1fbc7f5105627c45fc82ab139e00b47908a0a87e70fcc1fb8a3e8b3328042cac4d114bd10fe21f89388acf2d0c40c8f0305ae0abc29bca53069a307a246c5bb0b8a1a5221dcf03055a1a542e3881887f7174c1dbc64f0b850e960c6838a87270fec511438b8b4600842d4436589a2133c4f94343853a0d8c1c9432d89ca139c44f432389a2282a133c30d1ece016a11dc8f10db61cea105c9f1087628520ccc4c713d905fe1bb874e82c7006400a8017113905161de86270c1502ee318870e8043008405d8322827b39c46fe84051925) (ReplayFast.packedGroup 6 0x2d5c0f58251008a09344df4251808a2712126c045134e270c4c8875d15de3c82022c2ab008907ae786890b12f6251c5018a17138e181c70c87f082f31d5c09e84450e321c6c06e86af11f20c3c2a8413d81f6037434e821d1e1a1d5c38c871b05ea1abc47c88ed02ce239c02586851c1e04f42a0819106ca07ac0bc89ad131e3d1c4d541eb93d226747a389f682f31d74316887510fa21fc5528b9d10061e5443787d5159a0ab415781610b86023c28e851f125a018c0bc855f133104f609e84cd0df60a2c0c881eb088209344ec82cd137907ae15a8333066e1c540e28f38827b149c09e82b506660cdc1b0822b032207ac4f4827113d507ae3528a7f14be26720c8c59913cd04f654f8055138e26f453f89be81f71d5c38c80dd11da059c35788f9043a012c7078325027a1bec07d8541088a149c54f842108820aac4df8013132103ee09e86fb0552037434e86af11ce012c47681670eae1c6c1928e0f043a07ac38c816b11f21ab42a886bf0b420b6c16f8491080a1b0c0f386230c3e094407d819085bf15441b082df0dba1d1c46a88d9174221bc2e183930a390b6e15589ce827b037434e86af009623b40b387570e360c9470782f50e3205ac47c88e7043a1ab419186bf0aa20d940f585a1153e0b6c2488405087210cc36181e70c3e188c1288191027a03ee0e3804181f60102248c6dd03ce324c0c88e6305c6189216dc36105be1b7416d839387de324c731862485b70b6c1c989fe86471abc47c88e7043a1a743428757088a0c8a192c2b506660dd40f343238a82108463e824d849a110419183248883269c4c78b8f1355108637389d086471bdc2dc832313d50c9631c81d70be221f443f8af315fa00c44e18823137d0c8e19189b5131e16e4488432383ae10844cc899f132616e431c8b54849b09344f842db9b762af4287428b864627c2138c74711ae123a06ec0dd0eae1cd439b81710e361c64145806d04e21bd4265854708720c94010808b0c4a0b6c3828c81092103763ab87350e6e05c437f8719051601b469f8271095a132c2a38df5064a008404586b703ce1b0c3d68c5701b90a2e3ab817100d61614249828b09820d6210ec7570ca61a9c220871b0e6a1cdc0b8827100da125c2498887043a0a2a220c6a70ca61d5c37a87190e6a1cdc24d8171099601b42208273110d047e32a811e887b26d434389b0886f0f6c304441f805e22ac29b82d6803300644ca43b38cfe31ea1cec6cf0da20d7636f8014865b2f1c2af43258e6a38ac39b42d98b962bd2165c6c500290af644d869883bb0fbc03d418b89720e2a0c3c5cd0d363892091c2bd00fd033e32586b703fe033c165818b05ea0c3409182f3030e366407d8daa830f0b2c17980e5144e18941f781e701fe06140c689ff1eb2133426b835c8247033c165818b061a289c18582f5142a1adc51185b903fe192c1b082e1073a189436086c3083e2fc41928187139e0aac19e812305b20cb41d98c2305a2077c0e480c313e23d4406081c704a20774029843d086e38321d9c3ef144616e44c5895712361fdc3f888950ffa0c6c18c8237046208d41d9835d86ba282a1d9c28909ba156c2538869090619ba196c33d05560d843dd879510021fc418c8c2305a208ac0e480c3038e3d4216cc33d055613343dd879510021fc418c8c2303be08ac0e489f1038e0cb2091c2ab05ea048c16c439d86c2033c165818b061a289c18589a505ea285435b8a230b721bfc2eb839d0d820ecc00a8373139e0cf446843b39ea20dd40c3818f0186273c56382ab067a282c16887f106aa135c26889ff13e214ec520439d8dfe033c165818b061a289c17a8a1513c218d438788b103ce0dd416c89ce831735641c2818b1b55033e32581ff0baa1894206840513c2079c1d483b30d86007c35b8a15073a192c0ff85d503ce285431284050e9e0dd44e789e10d6e1dfc620830d0e3e28a431086e9019e2f8c46380530a96099a3a7c64b03fe1754312840d080a27840f383a907661b0c00f86b7091a26943a5839d944e18d41ce448d8616375a1cec9ff144616e417d848d0e1e28a445888af16861d3c4e782ab06aa0cf42e384d705a2282c061839c8e9f0ad45f882f3030a087a2f0c01f0bae17823a5c77f091306746878a2888231b0431285e108221222399c6bb0d7a0052169c8ab05a600bc16b82af069a3cd22b3c2f703ae18b42db8b3d16861d742f988ab05a612141e286fb0acd1c463328cd08dd71bfc371c4b30d05199627684eb00fd18061b98f748b8334fc3ab858516e513263ab84c88b6729141c245998b32266a2c4c0d1033a3d1427f44f194be2662277c59f002913061f6877f0b11122e3328afe81b3036403f444d84961802221c5c11c8109a627384e500fe1bfc1f084c083bb07741348fca86ff2424512433f8a6a1b8c29842e78b96190c141c4b91b95020e27884ef00fd02060c78ba680ff01fc04180810029088e28c851709c215520f3c6c30d8200520d8c997135a274c4f1801313e9045e08b805282bf13445c2400983a2002401782cf02be24d20d0c8031181058e0278e4b01f232640c181a08087010c0ff807b151a062c177840d1ce10426335855c81cf13446b840b9861a26d203cc37f002901162e387950fe200c619e82cf006223ac4334035935e237c50040318362279a00cc3cb1325))) (q (ReplayFast.packedGroup 6 0x1384276830f01c103360888ba480230334270866509d213ac26686ff0021023e5d280d1022100460128011132a34444f74011804a004452f89a2811b269460088a0803332a44cc4011811e068c278811500323c8474084f918862e245d28653011a2a5449383bf1182232c0c881c90ec6200c43780110f6e157c2d68197026d006660984f90032266a009c9a313de004c4ef41b18e061bfc1db419185f21bc2009c9b90026284a066c665019a1b147aa40fb9346304c4f740cd819a16747be40cd9efa167c138408b811627aa047c6a513a102362e888068117267c7908a04808b116c69a4025811e1d5c0468e3f004a022c022865f0c8e198410e80fb0a7a138438e80cd016903764e2899b142a0cf463b40b380aa269a047c757011a38fc2228025011e27c46508994811b009404580450cbe191c313821d011a023c4f389d113d202cc4f1408d811601143238627043a064404689c5138e2704059c5b71ae10236012808b008a191c330821d01f6022c06e80450c8e198410e808d140226bc2438a02811b06443ab8ded0116011432386610c4e087412681b1121628344a389b3133a3f9c02381d705fa1fdc57e833d05561f4437e80b31dc602342de8259053a1f120d8c21d008a1984323808b0322093431381b10f8507ae15587be83630fe435c8f0d1add05e61fc8d6d180d00960bc81eb004a111427a808b008a197c32386610c4e0874105847b036105e60128757041a07ac0128445011601143238661043a082c0bc824c84170114323821d115105e6313820b07f2212c0bc82ab1389082e50689b3138e0bdc63841eb804a022c022865f0c8e198410e820b03d61d5c106c17f061e0ad41bb82ed031a0e1a105c0450cbe08744eb864713b216dc06e89d512ce19844d488f71266022c31389930606075c79080d114ca214457e82d283230114323865f0116198410e81ea804b011432f81910d4a040c022865f01ba06444ea89e10c8e276410e89d70b6e259c33089a911ee24cc04586270eae07ac18a8e3f03ae274c5328b71162a0f141e68025098616ac436886b10562e84740895c804b0bdc42088450ec21df414f8025042e1f345738b431d0232ca0c8c4f501ba08743ab820b1c7e06443ab820b1c7e022c06e80450c8e1984128820d135e004c4cc42519366004c4ce420d808a19843ab820b1c7e0f2c1068589131d08361e581d71d4221f45798822841713d404580450cbe191c3308627043a083450a89bb143a082c0eb85b714c90836022864709ea022c06e86610c4e08741068907128625dc4d88a0d13ea31141fc885510b22bec5b88b1506f22b9c5a1882d06d20dac0658ea9085222f451e420d879613e40f7cc83108d05e6603885914e620b442a8b3d07f20f2c2db825116ba10b4551820d02f1022e06e808b0eae0d9471f81ef088a328414541ef932a13444cc408b811614f42668757043a0114323865f1bda02d4047871d019b0b5416e88f10e0a2cdc6e3408b8eae37b404786f701ba011432f86470cc2189c10e82cd11fe27d44f9896f1276274c4d689f71382265c17b804703ae237c0ce87f70ff229b43e88b3b0be63b8c046810f079207bc14f80cd01150b3626b84d909b628044ea89af120626644b989c314060bdc46f8047033a1fdc3fc87d1105a2cec0868ee3085e03a448c42518b6e3492126c9f5138226b424389f683d7275c4de89a9090e276207dc9e7137e26ac24389e881bb0114323875705fe016a047c7570b8223c2045cb9b0f05011610e875701f62dcc39c833b0efe1c6c38c82f5011e022c2a680450e7a01544df8b751322034416b8c830fe101163bf875701f61c6c06e8719011615342a0808f05ea2dcc34e8685043a011401086bf1e1a094478681eb137e09344e341eb855600c43fc8af303d6263c4d78f21135507ae15582cd03ae280c4ce86c913d1011650a8a23139e16e4022408b811e1d5c38c871b0efe03ec5b9808b061e154410e8445163d022e04787570e321dfc06e80fb0e720cec5b9869d0d0a087439e808b03d6151416f8c7d088218e417289eb0e4626fa172c3cb05ca21fc57e87731b7223ac4c842df974627420f5c7570e360c3c3ab808f0aa21c62045c08f0eae1c6406e88ed01f61ce40b28b730d5a1a74707808a82f30aac4d3408b8e7a15440bc81eb011613a42bb8573096211cc2cb85d50b5d05e61b38161937e16544c8408f8eae1c6438d82f50efe037407d873906762dcc34e8685043a0bfc2a3854b02f2023c7dd8367134e05846b241eb86ce270a0bcc77f0eae03ec06e87190a8e14f417f869d0d0a08740bc8a0113ea28544eb84d70d7e3c341958c6682f30bfc0f58179135e26ec4d489ad09ae1afc1958d71136505e617f8b7303ae05e44e789c1138626f416f85f110ea2e746a686bf138d07ae78685b90d7e288a0bcc2cd17fe278435f89d8811f023c3a141618fea075c53d82df1e1d023e17a88d511a6236c3ff877302c205e404781eb05bf269c31c89bc83d7247431c8ecb131d05e672889c4811f1f3c04787f510f23c3c5ba81d103b2075c17282ab0636247401a892b07920f04434413d936a26a46d689ac8183030403f40fb8eae1c6c18687570e36087406e80fb027a11140bc871303d509c6363801483d71abc47c873d0b8e1a7478682f511da059c473804b0d0a) (q (ReplayFast.packedGroup 6 0xc341fc8725006210f40b08621056a11ea21ec4eb07f21c94010822d0bfd0d460f8843d188107c620b8347065607c421884eb068e3c34392819d090e17fc0108350887b13ac1a38f0d0e4a1d541a8ca390c4107c621e84eb0a1e07c401d8347082e0cac39284a1069e146c7868bb309961a1c0eb897f0a4e37b43aa86211afe0d44297c7f517420b3c37d8c068a4f0d1c20b832b087a3c34260805b06ca28aa287c347082e0cac27583f91e1a185427fcd13110513be06b812682ef22c445788b9161a2e74437872b04ca05da18bc59d09dd05de40b84d70a3e356c2d680911032157c0bb80ab183e0c5c72144eb868e149a256c4d7146d0d1e39286bf07061882116c4d7045a14720f0c8fb03c1037625686d68063143c392852f0bfe10f41558347094209640eb872b118e1fd429b84eb0e4a1284155831509960374018875509fe37fc26c45378a1e10f415583470e4a128412c81d70c8e132c29acd11086114be287802100a9149e5068687142d143e392850f1d0a1882287c725004217fc1a382ab0a1e149c26c450f8202143c17c84308a4f1c9401085ff0e56231c26b87bb0d7e3c32287c661020210c447e84c10a7a358a27fc2ab09ae3c3464844ed8eaa0152275c6bf00a9132e265834f09d9132e18784cb0eaa09fc27544ed8e4a119431044cb941a3c34507868d0d1e25dc4a187250a8a152c2a684d90982016c25384cf07f217fc0d284cb06f2215442c80a515ce205c539876f05a606b430c44eb8eaa13ac3138d97065513ae27584c1141a3c3427685450a9a136465184a689db1d5438e44eb98922834786854b0e4a3a7422083a30eaa189c33084a70c4228e44fa805509cf0b340b044e580aa0582141c30b09c903ce27385350a6203dc079828289cf1bfc519866489cb03e42d98385081a04ea26cc9f90d0e27d2265c36518fe1efc1e587e1034913064f5868713cd129e4ed868713ad128625082f71371128617b843c8863267c343899a873f0e7c0c2801a873f3f540c2801c837716ac2d684830375029e0538bd485d725f41754049879618d437b839f1822075c0ec81d11ca61ddc60f848309fe10c40688048888b0c3c471426f861a010a0b0c4a7132209bc0b08647145909be137854d098109be0b089bd098215144e084a1138a09bc22287551182320c4e744a1894226fc1e5876f1056231c22244c19322129e01289cd094232a44df44a1804a12844c88d1113991116012844489430584249c30f18910f360da81e482c30f34250841d0926016c0b089c28647151419144a1937a124c4df805b138600944e683cd0ca6271c5d280cd118e03445d089911a9a0c3c5cc89c0892700944e684a10a96124a250c025139a0f34329871f061e124e6888990892303f416a447b8e7e23545d08ce30a462eb46c943cd88f6215c23d83cd0eaa37b423d802113860f346ab89bd134e271c4c88303033a011c24389c109c214f42d6886d0f56043408780e501860b5428a44878ed6353223dc47b1382271c4e783cd138a16dc2438547137a18ac51c4351918e0d4446a8c1717dd121e24989c7004a27344e2862d0cee124424389c289372bec6a981788923271c1e689cf004a273427189c50c5a08245ba834f05ee35943fa8b4918d20b5a23dc025138e0f3423d89c30a7a1244249cb6f134d12464e689c50c5a19dc243c209139a27144b1892f16ea0d3c5d287e905ee096446388c10d221bec15782ad0fea2d2440182d305ad11ee4e28025139a273c23d8c33139111ee1e6853d0d7a1ccc54c80ff153911ce32f871a879b00944e289cd00b6270c1e68ba4888b2e944e644418a961c7a019c1d100663c0a1e8c3d1103a130a1e6c9bf09a2231c46088cb1056200c4378f7909f20f2c1e6855f0aba028c0ab80df0b5604dc250883a80172b9c0058f78887f0c2c2a1816280671bdc37d8032887717542eb8fce80ff010403f80c08833106427c41798b6e05e21cbc39709f50b4e01382d28647094419143ad829a0eb221cc5bf087510a615b8a6a8843050c2c84405856a180215ccdfd0275053627282b882770adc0a6407f827601fa0a1c14300fd03f607e807e81af035c03f4149829201fa05fc0bf00fd0ae6273807e816f02dc03f414d857201fa04fc09f00fd007600e814c8037006c0a643e5809e28d21e4c12317190eb61f283ad1c790f060ce89a2827f04fc03f43bf899e230c38643b7899e0e4e6a4870c82470aec09143878e76182c19d859a864b1c0417781c117cd0c8e07c830f12722cba172c0f905a90b7e79b82d685a7157c2ae81570736292a166c4e101f20c3c15a8a31033e10fc5cc42718e72161c482419f85da04a4093818101b6067a137c6411c1d03ce0798d9884b32da41674251861e03e41288703176a1992128c30f0a8a392c51882590b1a094212cc5451462392c0c78a8c84a337342978d08843b151c5d542178a7a040405a41e98c9e0c340f4412b8c42290a016c12b00b6008401686c303ce0c44327802103fe06c407a848d0b662cb43c6412b80b604ac274864f061a0e043a4805303d33bf45f1826f03d104ae0128217004200b463e8c210256230457084470b721a1c10e8ca91a7a26fa10ec9951322265c1558bd0842f008401686f2841b0c347b3420b82da2aa2088cd3b11f21acc5bb40e18022040400889390a8a) (ReplayFast.packedGroup 6 0x22e400180059786253a001c03d0076008c49f84d70072149442c8a731b26215440b8b0d00de001c002800311ba00944a9855d0abe0994393872b0d261a440ac846084cb008c49f84d7007200f4292885914e600944a9803b1b26215440b8b0d11ba017c393872b0aba157c132847f02b22ca2011c023129e00f401c8cc90a45008e306805b00460d4c5d0886d06a233ac4934353807200f42914023807600e401e86270046250c5ae88890fc2148a011c0230ca6253a188cee31255008e3068707004624fc26b86270f7a39ba145c5d10b9e0a02133c4f113c902560128a0681230c5c207405f80be261c68a809080bf025402f40f78cca102c07b40178dfe005a0b4ca851a7d025617d80950e1904365a8810c812b025445c410589c2152c7268b21030605a204ac86f0121023604a86db0209017e01289828017017c005843d06222db2005c05f0016152c3a589a48017017c4f8800b0a82153426483528017002c46380251141002e4f0805f04ce0e8c39289f1072e196c186800b1732010c02d828b0119002e57189e10016172c03d81b1033e0ec436d83a90c390e5e39285470a8215344f883538b8e0232173c94f122628fa172c54b16dd0b7e3328e6c853b0f4c07e4271853a34ac138429d8dde1cd2140c0d70a290796139816d00d9067e09d870482571734302860311660f7c1ea8430820f1dbc1de85ab19e6341a04bc65915fd017e0128a2900be025c1a78107174a231c1fb841d1349041e45f83e10bee151c32c810680bf025c4dd8a15025628740cf865f06a2014432f802514520d3c2a3871905ee18b40eb85a3077a2d2402f419f825628544dd83a313e22874316898b1236255c0c9c1d705ee0d3c5d287e904b2231c34982af055a1fd416f8b48825726ec50a81d7012e105c48d860d05ee0094514834f025627c412c8ba51f721bec15782ad118e23041f6808d1742200c5058251080227fa095c025145226ec04b864d142a075c2a388e9012a1adc5118621025616e446388790bea0ef4083cd730b4503a60918704812f26ec4f08193134a011c17282fd012e27c42e380d1033a0e5a04bc193134a278417289ff085a00945148097001e041a04bc025032626944f082e513fe03a404b8685020f28a44dd82fd008e262c4ab819d069e290c46388cb119a1eac43787731d26372445a828100aa067a074c42d004a28a451189bb0326269417e89e1008e0b944ff898b1236255c3e687d30fa22c3459d886f102206741a78a4308820d4c7498dc9116a1a3434780e90502184a04bc42d0ca600945148a231376064c4d282fd13c2011c17289ff1316246c4ab8107119a222c41883ad143a172c17384111bee0ef41ed81ed036a072421581e50422095461a83e906a605cc521829d012d0eb6511848713fd041e0128a291376064c4d282fd13c2011c17289ff1316255c3d88afd0ee606741a783ad1b9222d41408107143a18cc02a83f5033d041e17e819d1b920d3c45a8281008e172c1738107077a083c2158aa7033d0eb64138aa515fa10b43298025145226ec0c989a505fa0b9424485cb05ce10446fb81b503920eb4553876d02c1122651189bb13c20b944ff8a1d090f18cc6d6442d885a0e8a083c641082218140f68106885b121c4dd89e10326269402382e513fe12844178489122a0ef42168633042d12863fc84870b9a26ec0c989a505fa1a6c0c38915039222cc1ed83e3154e058421884e30e29121e0128487145112261fc8216890f26ec50a81d717a6064c4d289e11316246c4ab8d8e833f0d3c2208db901d220120c9c19305ca27840128a290016191c1a7805f05ca278441582671e16172c1de8e1f0821002e0128a2913e227fc4c5891b12ae287402d8a0b1a9a002c42a4193861e24e42a58351004a194c514808f1f720ad449e819f01e203d40c942e5927210f42a2848713e2138412882e51642392c4988f2c890f10f427a832288830674181810c887b2694012848880d31c5415a893d029a092c21886eb00d110c634184b308e101a6034841b86620dd41b980148803341c1d7c7750ab90e8e0128a28813302646834351861e1102173c6410bcd0b8631482178d6e28720f0ceb90b7504f636d860281ef39a42a180f705ce14c205fc0bf18d504a650189e911fa2672093c5d3056a1c54366814d0bfa092c25986ed002a3b94684408f8a960c3c6f68c490e3e0e8c3aa86610a960c3c38f8627001e290c4638ce3011e283c5068f271a06038420d408f9486231c671854b061e1c7c31387e9136602cc166813c801f1c9400784a718321d7c04784010861023e04784c1033a003c253872518321d7c6ab8b4f0c41023e3928c190ebe0d1c27a805b011e17fa031c4d700c5003e20b83470e4a003c3af81e10e2d00c673e872a801f00c426c8417068e003c09380e10a6a392c7768a30801f1c9400785ff0062136429e85450982023c21841278062136420b80e1042e0404725830f01f224e409481270306331210bc725001e17fc01884d9082e0d1c21880b5011e1302007c03109b2105c1a3802100b6003c1a382170a7a015427380b483e314f40f842dd8a7a1c7c0f8c30f0169003e01884d9082e0d1c02d853d0d0a003c38f82d50e4a00842748b6f05ba0b8402a81610e2a0ebc6e380fd00d20714198403189d60d443158a0f03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x27542a680f3020d0eb62548a090702280c5d288c7105604544cc84eb14020f2c1288ea8870312a450484eb1402240c2db838113aa1ad431586930d220f2c5d288c710f220ac55181d107590e0608a86a31331041e08389f2822b03442758a010e0e0e044ea8e65022a113a1c0c707089e034408a8c1509f627cc37d838105ea0d3c77844eb89d613fc3aa800a820b10742a285e31272041419143eb91660faa278c4f1141113fe2548383141113c665489e489d71c1c22786531c1e34444cc44ab833a34320bfc17f02c103261bb84b90d8e03240c68189095512a63838094889f02545044303811202141c541f383e609da077c19d06061104077810e808b08d41188044853304ec07e8be684eb0f84227845309520a64578827489cf139c1ed81f089cf13840f88ec5092113661b180448997161447c87311abd001e32e8587148e001a264c8ed0e7513062708eda8977005c74644b38a32145447c874d029912262c286ad07ba2d0200bc14d09c2080c00b41fb83f605321bec3e3091107ee0fd85e085c704ec17180c0827b172c09e407986fa01e2253c20b0c1112864dd8c7b134d122e32a8e9085ff0bfc7734487856a121c00a44898d52182a243c375043d11fe5138a151dba2872230ca2518aa28421e4c16f07921082208c2ef05da07b420840a981f202a4655415d8496057221ecec3008910c60cd81970d56042a216c86f020d04ae34d812a88570c443dc4429869a1d4220fcd9f13d110461b08c6c85cf0afc085405f842a042a024c05f05cd000e001805f009106ee001805f0375064e02f80030325011602f800300890b4e001805f05a5002602f8008881f017c001841e8803000c02f856687e7000c02f83f287ef000c02f8f348297017c001814a83b7000c02f81da87eb000c71043e980be39521efc05f000620ca1d8c05f0006199a026c00300990eb602f800317010e8e001805f10d104be02f8003025d0e5e0018b9a83ab000c02f81d486f3017c49643538006394a1a4c00300be2b2a1a3c0030ecd0036001800c8623000c3b24309800630e2183c05f000638ba144c00300be0a22180c0030ec50afe0018a528507000c02f8a3c84ef000c02f878e842b017c001878a80ef000c02f8076830f017c3b4416380be1e1a02cc05f00b1056602f8782821b017c3b0410b80be307a07bc00312b9025e00187888123017c48c403d99ca159201dc3f906f100e63198b9080470afc50989ef04a617942f94005939627041df89be8007025c4a782fb0006025c4a784cd000a008c0304003812e253c17d8003127600e44ab8021127e135c04b894f00473b8473740038072255c04b894f0046000c4a380050a7e1b540484039812e33dc4a740378d6e0d1a011c159124d001604b894f126e001449383070e1a22e459d8038800b0014011892b126e000c4a388b7115e20b45ce857501e624cc01b89430c8a0a0a01bc097129e00dc01e810a800b025c0024023812e253c0b18ad50076025c4a780230c6e250c31d89330c4e24dc0018947173a15d42058c8101ed00ee04b894f02c604344934023812e253c1828097129e1c3c0018947007600dc45888b7161a1f4410a81c91d0632c40114039806e00e476f4163812e0c144a740f38ca2102c2a180f2821718d43f24097821624ec01c803d0a46025c42a410b804a042c29e8545124e254c65489368217254c08589430006251c01d8037174a231c46587cf10de0944106892700a224ac6178ee3097618e467789328217000c4a38251124e09bc4958037007211043d48097961a0094011cba512a5000e0858023000624ec0b18097128618ac3168933091624aa04bc0031276042c0118163012e24cc3198ae31255058e01d803d030e16dc4a181630c2d061e01d803715a6222c3ea816312860c44569816312862224417810b0046000c49d8037007a0c345838721126e1f94499416391122cec0b189370216008c001893b006e00e471f8ae3124e17e449541638216008c0018be11275042e085894e82b30c1c086c03700720674086410b821624cc317803b007a0564384410b800624ec08581630cca09940c3892a84cb0c2c21441638216000c49d8543030e24ac1858162830f0c140c3410b924e042c4958309030f18c401d803d0e1e056645b8a730c2d042e4938301007600dc01c803d1606306c4a188b7117220b45398b3b1b26042c4a580d10cae173434d89371a8e24cc1a4862f0a4101be29d8ed08047008c4a7806f12ae1d4c60c895280df1cf4011803d0076253c17d8b031286000c037893700c2056432b818712962e341a483db0275061e01d803d1aba364a0acc023129e24ac02a8631125e1c2c38a88b70b6a29cc569406f8e7a008c01e803b129e0bec58189430eb21a9c001893b00721c3445888b711722d0c5398b3b1b2626344a589270b9a01bc49586310c2d01be32b830b0852181433281c90e2a308c49740238046250c0128953007600f403784ff16b901be001893b0c4e18ac316893312560c34676402380de008c012873d000624ec01d803d0ca601540b081591b26252c34d8349030e22cc2e686830d760eac13b84e90791056627f895280df1d544ab4023800624ec0118937004a254c32d8beb1952249a011c53d0bc5001e74881e311f1000e011893f09ae00e401e85250fc2) (q (ReplayFast.packedGroup 6 0x15240bf413d827a272c0108a07067623e412a815d0d7e286435c8a1f0b7e1b143638a7d002a32ac0b989fb09ae0aac48981eb0f761f8c1838ec309b215720aec6c500f104f66958d2682572c642a782f282531b143638015062e21ea08ac51701860e1a05ac0b5044e0052080c4570ab903ee21f82650cc9039e0cd8d0c81c333ac06a408b83c2144c0458514819b0abc09b40a183c63a42045c4970b1e059c5384053860220da028c3cb0c72251200cc0190d7e00ea00cc03b0eaa00ec02980e109ea01442a88417004201a4073830d0142177c00c80cd09a213d446388c11056200c5c484fb09f22b44045855d0abe028c23e839b0b7e3c141fa40a1861a0bd401d805301c213d4010806909a2023c0b0824d025202841a240e780a6038427a805108e61542070c34f00a2153407089d90076008403484d112ca023c4eb81610b6e1cac46382ab0f750386028854d00a600ec27a80e101ce25946d081a481cf00ec047834102c1038601d802100d2208c41588c7019b023c58e816080a300ec047803b0eaa0584010806910ae298c6ef81910cbe0142029c03b0eaa00ec36386c506b9014615584d1174a0d3c52f80cd118e230412c898f1326032c415880303a6072c53782d309f100ee1c1800a805b18e451540238146055c09b4019804219640954011802200644d1854d068628a401d865f13de00b401189fc805b00644d182510059008e011873e803300ec4f783ad003100b601d805b068627bc02884d1145207bc008865f00760e0407d402391aa045446c401391a6205c46a882b09f6055c2af4011805a004435b80228023004415a813c8023004c187805312720044070854501f238cc5188e4b05de06046074011805a004401d89ef13be284c4fe8cd50d6e286a029c02d07f6008e50d801313be00ec4f780111426335408089fc802700b401d89ef0686008c02884d1002217944ef8a131346014c00980d109fa211c4268aa514da039c50d828f0b6e18ac0e48c25061a3e0208bc1f902b9039e1fd82b703d100b64ef803b13de0044509802d137218e41298343004601442688a2a805b00b44e682b500220c34073820d03620e1478a811703d1039e186802d139a0ad400882530686008c02889df007627bc5098a29143618ac07389fd050203e4208428193be00445098a1b0c560d0c186803b13de008c02884d10bca268c02980d109fa211c4268661154a29b45f48cc3051d00b601d89ef0686008c008825300a213442f282ab18fd008e4ef803b13de0044509805b07da0584155802d13723fdc31c82931442008c43f8afd050209444d182fd19d10a067db8280852700ec35b805a805b016c35b802c8503284c51082530f26008a01dc38905ca0c3c249813d056a00ec2718715064a03e44fe8a1b06a2152c1a18a290cbe0a4c174847b144224f47648280827b0d0c685403b89260c3c1a8854b007613847258a3101f238cc25a82ef0137063c04d403b8686014450d86270022284c51489fd09ae197c24d89de80230e2400889fd0686194c5148e0f06a227bc01d813d077a09be0f7876e80770d0c0088fb713de27f41d589df1452286c02d8a4d15f62dc4028885517420d9c1b583690076205c43682830abe1ed47238f5a80230eac13782dd0022268c19f83ad0a7a20a40f343ad868628a41d689ee867f0d0c16e89a300a20f1c1d5826f05ba004432985cb0d8214f419f840d033d0b76128826f8ca634a44d18653075609bc02d84e7161109be32983ab13be09bc4dc83431452107416e82d501ca0dec64187a6883b0d0c02883c78b2a27ba137c6530202268c137830d161227bc02d80198b2a00621d6c3ed0e5a05821d5c41d07130d0c51483c1169d0e062a68a2c86870d0c39e838913460e042a0854713de171c52f43818702298a1c4c71306850e0632f834390ae26e44ef834313fa008403484d70d7e286c2a9863310b229cc35c8fe886f7011c22043438eaa1b14363831712410b36042837b043d0a2e2e783ab0c05099e0b2839e81df032c06982e68193011c1a180c901dd087625980c30dfe1424304873b03920cec0fbc1f70e15064e37c82ad055e17cc006892282a3161447c857d1a7e05442b6417f87c2351c0b5c6ff0515049e18580f105dd041e1b38dbc81e7036c0b58db281931e8c13b40b5809e0c2c05a806d078e0f4c61e81f901e213ba05ac3dd098a114a034c06901e626bc2758a01004a282405a85ff0fd102d635c8050812b0bdc1c4408f8eaa0c54064817e80d313ac0798051135e280431c89d50e2626646ab8707012a13c2028c0f309ca1c1c04a8a0909d6280400c89e501e626bc0eb834f00d228142ff808f0b7231543f48051118e189c31c887913aa2d642fa8719077a168a034c707012a28241a7800b00322794034821d061e12ac4cc4069856a24f407989af05ee13ac50081d71412275431c87e90d0a049c0348a030bb6041c4f9853d059a124405a4107869e14bc6b2401989ea041c2548a09003203cc1878b990cbe0c8a083c70713e6041c4ea809509d628041e587af141104564158ba10859041e07989af09d628044818107140618b425481931411041e22284f506ca099a079c0f313ca00943308a09174a232c4378adb19d62662079c4a9141204544cc86610702280c5d288c7119620ac5d0886f075a) (ReplayFast.packedGroup 6 0x289450f8a110ebe28644d08729161e06744648031112a0a1421c817e80d7002c15a837705da0bd417981ed00ce1afc1038f0d037e0cec0358a1f142228644db84610c5a2214463406b9e1a031c67e88b714e618441ad4067831a0ad41bb82f3011606fc24c828d049e01ac03382b506ee0bcc050821b08121bfc2e783c90595022e15a8377031a0bcc04581bd051a0ca410f408b856a0ddc19c8165031a058447a808b056a0ddc17980b1052a0282058c2b506ee0ce417980210ba206d40ca81890161028635f82068117002c0b288f5025a0cec15a837705da0bcc01084af03fe086c18581f90432182c1af81a503b6053405085550115076e01080350e7a171c39588c11006157a0d2c3170cca14cc29c84330d8a2df20c6c377056a00840c681a5066106360c68377056a008414881d3843e093c033839e831b0ddc15a80210382091c0c641c19dca06520c6c18d01fe0b2a0c6c161056a00841bb827900ba0bd40d180e5031a1c344588b0d0e560cec5ab86c5030a00520c6c00b004200d44898a1f13f6135c6ea88551742205c64a855f0aba1a3c33588191a0202bc06a416182c20ddc15a818d0382074c7b1821e83a700841cf806702ca2f5c24c41c186ee0ad46cd82f2831b05841bb82b5004206340cac33103a60ce20c6c16105220b2a0bcc2af01a905861bb8021010e02140b0818d030a06c449084870526071436d87dc82c3002c15a837705da0bd417981ed144a28840b0842103f234244dc8a1b0c622abc67d41618d7e0ad400f837705da0bcc0428207061604c209ac00b144a0bb417982f5086904c600588151449041600589131396287c09a813101a902ce2a48274811f002c224407d89c21c5415a8047018205240a1801506e60bcc10285a71e9a14ca02dca2909c2269429f82b51c9a21dc07c8715096a0ed402380d701823b640a185a6808f0ad40e086ed05e500ee386820e804b18ac0bc401986ce3842008c3a30ac1002e00586bf0499002e012803b0022355c005853d0a96011a005c7550022355c5318661001637b40234011804a00440478161163a231c3fa87071d0a083c059808f02c200940088e8910aa016c00c807d0a8a15341b28fd080fb1d5401280110032023c0b0807d04fe2c2c4f340b9804200d2059c019011e058458e88cb10de33ac4ca40458ce2011433740958462076a023c047012a2672023c047132e02560ce80251a1e0042023c021006a011c1fc8025045a0042023c08f02c2264c012833d033a3434008400b811e00940088019012a011c4f4853d00fa002c7c7808f02c2041479f8e891019011e0128011008e025404781610a7a01f402a40478032146c0478161135627443198b1d118e232c46687ab0ee221bc3b98323132a011c21781950191025601280110032023c0b080b3135602544f340b3811e058405984ed160d02ce0478161004a004474487a906560c3c0f883bd05aa039405c80b3136626741bd89d8817326c44cd837b13ad02ce0128011011e0d3c0b08faf15ca02cc05c875507390a4e0db857e851f0a5410342818676119213ec17106bd09e60de81a5037d09a63d9810a84cf138415a893d0c3603f2128c2b514cd023e12686bf011d0936012803b80760042121c19706d60e3a113c1611395083e0058a2681ab117422b82e680531c344578ae1005207640e881d70942083c4578ae101aa1e542db8bfb1439035645d8773115e2b844588b4309a20e5c26e84df0fd60c443cd873f139e0cf420a82d1033a066c06a420f915e2b842ef873f019d08363708ac283df0bec36541eb854a09e20c8c10d0a1904ae1bc82af032100d609588af15c21cfc01a41e9856a1c5453385d70baa108407e8d9d05e5024e07c82b51c9614e42068bf11c660bcc684811d05c6050c04941e188c60f3a034c73b06763a7a01ac0691412282c01a81e08253173c21b405380a6117a01ac669006a270c1bb875314fa04a404641e194161ae45024181855e0c02034c069030105462c38150816302c430241d382ca006a0c0ca07030230c2050c65d0141072e06b831283630ad420d81a584ce0ce20c8c4db1031063e14b818f097200520c0c06905f6281a05ac5490cc602d20bbc267066105d663d815b867a0aac17d88d511a6236c3fa8b310ffe1dcc61182d10e160c6475a838f04ba0e34107815b04fa05d43f64035862a00d2095c0691786281a01ac069140e0bec38689c3116222bc7448ae1141231ec50589c300d2281c363815d062e27cc35f8a030d721b140c58a05074a060c2df82ab05f60cf45e18cf9116222e409589e51686206443783f905a213344ea80c319d626642a482431da200d20aec15d14f904ae4588b4300d2281c61181c91d1228244578b9d116e29cc4f9812b0a3a0d940348a070d7e280c5e681770c4e18a44ea8a0105fe3a42095c069140e1d4c5048ea3178502361bb82b50d8a062c1d281890255012e2e5808d00960ae4382408d8c86172c1f0808d056e38f2046c5cb0e0a012e0c8826907c211ac3218bcf079a347c45987030b962d9c34281810d4e023435f81a50a32012c02a841b139622644e641a58a920c4a0c8c2690c86172c5b3850507c223d436e80db0a55060632185cb05d60f842358643179e07fc1e6417f80ee0dc20bbc62f1b5904264588817161a1c9c084817682cf))) (q (ReplayFast.packedGroup 6 0x52c08280f30a2205e417e84b1039614fc76580c683970c0c36b4179867604b40d240cd85c21cec0a580cd020a03cc288816d041e089c0bc811b023a334c02a864b17c505e619d8019018d041617f8fc7006903ce4248b971fda0bf2066c20f05c21cec19d814b0a2e0f9c170814b006a04b411383670e86234c3ff81a480630b8439d833b0296083c2ef8d3f0062031c0438131014a058401e80b50a2e12f401a814703cd02d638a85d70baa035a01ec0b1007a1cfa052c5491665021e170814b0bbe14fc13c84c10a2212f41eb82ff01ae0aec0398b7d10ed01ce2eb8ab88063083c018836106d60da439f88d5056a0be408182e102961fd46718cc100e604c404387150bae17540a4821f06060bf2043c1850b7202c439f856511a60584448848907ba115428b86751d72360a039c14b165609e40b0806b016218ac5f48b5f1f060fca035c71503d2175c0e585d50576052424340319c22083a008c5df037e0614048820f0d161a24342801100620da43a288d910de01cc675820f06d21d14469881711b61dcc44888d5018e09ec00a8227030a2cac15a81bd01ea01ac17a82f71c660bc40c6813103f2135c67f848680e7083c1b4874511a6205c46d877311b221bc44888d519c6089c08c8b2b010e33ac06382b500d60bd417b818d03ce02c403881610a9202d41ab80f30e7501c62b2862b02622fa40f6821a80d71fd42dc80010852061c0ac87b9072e01ac0bc87ba80d701c433a8233072e158406687ba8063177c0df81190022024410781850d161a242dc80a5030a1cfc469881708b601cc1138b2b0aba158401884df033601aa018c18508b6127c39f8d9511a612fc40b889102c215742b08675099a135c096822b026209e469f830f066e1c0409184030061017e0cd819700bd0296048820f030a1a2c5958b4d03750046048820f1c0e02441078367062a061434585b90ffe205c008866d014a0412008cb2b030a1a243458891102e16e400841058abe04146dd40a58df6156c18f40118cea157411b84dd002102462ef81bf0d0a1d4c048811911e204f452a40918bbe06fc048833f0261024605c81850d161a242dc8b2b0d8e1afc36280b1002a05cc052885511060d446d28085156e06341fe862d01221842052c0b909ae06145958ae7102e20641a18c9f09f23ba41548227014a0b4c09681a305990d4636386c5002a02e426b81850d1616e4595885510d602141a885e90ede31fc42382a910061574774812d020a0b340d18e4701a9041611382b102090d4635f80b10172135c44186c70d8a00542dc861103da37bc52f80c68687205c1a1845d0ab902661fe83c501310d0e40b88191dd20ac41d142df8816320416f433f82ba1b1c18b432b8b7e0a1c30843298b7e2b62084c4d7116204243468c94864b1344798872a80030ab400043238ab2169a189c5590b15006e2ac801a861f156423a430d8ab211c2183c55908ed053e2ac814e806b15dc01a42ff8ae200d217ec57300690bae7e480348293052401a413f827e00d2174c58300690b962b480348283050401a4147828e00d2171c56b00690b862be803485bb160401a42d58b2e00d2165c46d00690aee2c98034856f11bc01a429588d200d2041c08300690a4e27480348297138c01a40098556052a000c0010011004e2688012850b195c204410189020f42077c4d10201009e01380ee824f04ec093407f827601fa015c02b07ed09fe7b4820e822f0aec08b41fb89c207ea13ec2b50835063e185818e80df138403742798b0a3bd20a8c2bb02a109d6170820e84d30bec058426585f6083a126cbb102ed091e6e1820e831f03e41328665031d026e667809b0435063e0ff838505e204ec206818f0a7109062bc8034845b0bec0bb4223896e25e436b829705e5086e07c821986160bba0e5c7010bae08142ea81ca840f173c2e880fc839703f4179400b8016072a09ec00b027908060058d2c83e3002c23f41db8016088a054c00b015101260058048800b002c00241d380163b3a0e2c00b06fd066600581988383002c26341bf80161d7a0dec00b177106c600588ee834b002c4a4409d801602720d0c00b17c906560058312831b002c4db41858016287a0bfc00b0eb105de0058a2482c3002c4ee413580161552098c00b13f5046600589ec818f002c4d040b180162862050c00b1421022e0058a250d7202261c1820e810b375426b80ab1cb21efc3f1855e80d709a409b4021801628944e5802103422c7202ec00b12b100860058021006a27ec26b855c80630f4c1dd401d80ce0ddc15a80210062021402e82f304020a341028331067202fc0b2801c80bb00c4010808906ee0a440d84031856a0ddc0458333067600c4010806b038208ac03380b100160ad40108377006201ac13c805d01160ccc17a81c1038a1c1405084cd036e090407280670b7609f418980f501f2046454384f30d2a1b4c06388af173a147a045c2b500420ddc018808b00d5028609880a116ad04c61bb83a706160bd415a8021038208ac033833b016204c4007872e8163002c5128a1f161e2842050c377056a0084045c279038207140db81850d8a2a1a035c21f03a605da018c06b056a0ddc176830b05e607fc17a8067062a1b1400a81730116003c39388c716621c341a780308117284c09a8a1a8063002c01080350e7a) (q (ReplayFast.packedGroup 6 0x234c448814f02460ba416e873100da078c11f81ea824700d422a828b0cea048c11582970671053e17281490e76173c48b8d3e828b195c0698139028205242e7828b0c060a1424b82fe8273195c17e824105ba0a2c5d74057844e004400d805901c603d41048185016216fc39e8119165631ec1b388d511a6236c5a287bb0ffe1dcc0e28725067a135418c831b046a096c11b835306021f9c44b87b705421a641c88057032e04e207ac1850162053c08c40e38162016408c8185003600440508075044e039c0a78293056a1c540b785cf040e052407182fd057602fc0de8e3a81c7009c07a8db6804f0a4c15a871502de009c0718487017e19ec12084070849044e69d873701eb0b7469f40e79ffa04c2069c5d10ff502462e783db0c050166008818500360e0c02c809101621cfc46c886f11a61ffc46a8ce3174216fc063817701421a140698227056a059c0b080e70e7634fc1f180ed0262389c1fc8039099a364c0c6811303da0862076c4e11c89039e0b082e102a235340a681310a7e1c5407c8ecc81a705dc050868506ce034c47c833d00ea0c6400381e3045607ac32b84ca81a70d9c0bb80a116561a1439d833b0632059c11a825b02c20ecc25f81ba81230e0c0bb80110142012c2e586850c7e180c1ed84ba80f30584595813107e238e41d14059833a0e0c0bb8185003600440508b2b05f234cc1138091145e01e46dc83610e7e0ad403888d511a602c43fa88910b7e034c615805881a711e40ab8e2280f30e0c008819d165601e42418d948123320c405402186760d3c39d81768037006c06380211942083a03cc34b069a0162038c04b00e101960a48034804302e400d80c70042165408c4021818e00846978090804306740bb8d0d0682028a00dc01101420614595868500ca046406980b900f2006c0bb801d0d1e089c01082b305620d0407380d480370aa404880b906ee03b4382814d1a8a05440da81b70e760bcc19c835701ea006a076c5cb0b9e174407882ed05e60c2c14740798552138429f88771c9a03e425a831700f20aac1798227051a007424c87151a7e0f8c0b540d3802202840328119055203b406984e10a7e03e4766870481db019408c801101421a140b340d38262019408c820f0df6004405081611c4e02c403880918556089a038c5cb0c7e005c38a40658022034c048820f00ca02840c2868500e203b412a825f04c605140b18b27108d05e61498cd082c71bec27d874111b61dcc1618680828b083c37d82a906c238cc66780f905ea063417981ed079a320c42387cb09f2051410940718df6120c242807109f1055e1158d3f066103b6076820f0df62cac3a1805911aa20ac62140ed841e2cac1b3836906d60abc15686fb0df21a6402c889718861f5c15f8215108e08e422c888f0ce9034e044809181221c9437d86f9068a028e00e82268123019419f817680cb040c032817702621bec1558227012220fc046820f0146034c39f88d510562e8428e84a30832130a069c2ab044e02341078b4d0b55028e24184850b562dfc3b740918556089c0988b15055e0ab40bb801116560afc048834b04be028c107808d811a0572051cc831016028c1b581970721028e3cf80ed10e50246595805909060f0c038cb7f0b55016602c82bc80cb1c941558227069e119400e820e80bf1bec017c32d0e7d009e0a482e30b9e1c12008c02f0df601941138011030a0244107868b0d1216e45958071055a0abc3a188d511a6236c4158ba119c622443b984fb058e0b0c06980d1004e090c1c6838f030e058c06387a50fbe03b412b8e5b0cea04c422e84590742024c02f80b1050e364a038c20f030a1bec59582ad055e0dac1b48071042a042c6218ae710d6391a038c73f11aa234c41588911886058c08587df057e08e422c8a88805f01941138011030a0244107868b0d1216e459580a30162055c267813100e20d8415a8179018e00bc709417981f2333c71982f3031a0bd40f6862d03ae119c5f440718022055c26984d5030a16e4048820f00ca028c058814f0d162cac3a088d511a620ac3fa8ce3112201c40c6862d178a2fa45af83010fb620dc0d58a89094a30ea038c065044e0ad40088157099e04c405180b102f203ec038816082f300440c2868b0d122cac0bc41578122028c10781851c3a02c20a7c4d11c39028e0328011030a02440a784d10b723aec268820f0d161a242dc8b2b09f61eec4318ee902ae061c3dc80a2826f192416f80d1018d028e26887bb10c6235477480a3026e05ec3a3414f80220614048820f0b72053c09884cf1c15053e0328227029e0d84149806a829f0044048820f030a053c61f402f95ce2d0c017414f85261a2c3448b2b10561fd40a78179818e00be06882f91be633a4017810b0bda0d4c27e414f90f216e47368161031e06340eb8e2c81270a4c049812f8d8602fe16a82bb002900b60c7818d005a058432482de80cb06142dc868b0122004434482ab1656061410780650e7e015424e8367067a049446a88d311b21354269884f086206c43ff886f018e03ec18c8161046a08dc7498301025d019626887bb1b76218c1b6836f087a1572018c189029d00462ef81bf02320244342801102960b8439d8031019a05e428b83e705fe00d40c481651672019419380be82f3083c11383670e82236c3b988d30ffe) (ReplayFast.packedGroup 6 0x89a043c18f018d01f66998c7b00aa031c46a853f1462063c67183ef016218ac5af407385c2130407684bd02090026004820f0002011e392801a807b1c542eb803c801300040048cf700b61c5412885d9012d0026004800119ee01cc29f87151c9a28c407c84b5076a0c8c02381bd084101ce67b805b9942031a01ec71503d217541b9837501fa36a429c400980021c94004820f00372de402d400980020b8400482d50e66006c050873f11b221bc02e82e10982036c26480871a7d00be21384231289006e00082e100120aec00d85130a2e14a425e804f11da1f1c03e401b80020b8400d853f01da036c2648d3f07ae035c039809680370b8400482fb0e1a22bc570874306c202fc15d8eb9025e00d42888529056a1c540358e37008e0ee4005400982c60bf417f853f1d7212f40ed40018002002400d8025841e099416d89cf142a2f0c19e88b1005206e200dc009000233dc09880a1044e0aac1b381a11b79002600082e1004a006c107891b04ca0b6c4e78a23142a27844ff8bc3067a16e431a81cd116222e474f856f167a2d0c3ff85c510de0ef426d8c230bde07443448e4700110096170800110421a7439d833b166e05941ac8cd304da09cc0b785170a22030c09a811b023a1b84114805516ea089c17d8c7280370b8400080f3026a33dc0b081310142089c19e836718f600f446980cd0ffe23b40d280db025a053a000c00105c2006c012820f13c227fc5e188af173a353410b402591f20b8467b81610262135c15a8a671ad602c41b08afa8037000447c825505c2006c107891b04ca288c50a89e113fe2f0c2dc863509ae12b445888b9055a0abc40b886f170615742d6815501a9006e00081510b0a161c1708cf702c204c405084d7007a0ad438a85d51b8e006c28a813501e20304096802e803702d4063801b033a142a00dceb9191616a2000c0010d3a1cec19d8d3f01b2040c0b0820f0262028426b81230186145c1de86b70162353457d85b716e2009400d885506d60da40d681f3059217ea091c13109ae058415a8a670162353457d85b716e2009400d885506d60da40d681f316860bdc666410381b20bec38688af173a33dc4f089ff1a9a094450e40d9852a00d405bc1470e6500060008161041e04c4050803d056a1c542ea85d7016e144c09a80f10182050c0f340b78e2a175c2ea82b5016a10ec06c80b7018e23b40108e1106c20bcc102821e80030bec38688b1115e22e459e8b9d10de33dc48d8a23142a27844ff85b90c6a24a40008e391baa135c25683f101563c0c091400199ee288c17d870d11622cf450a89e10c6a24a44ff891b117221bc4578b9d168613d40a084c9067634fc23c816d0186144c09a810300020fc47238e9505cd05b650a82d1199a1bec4dd80cf180e28720a0c141025e145c28880db0269041e1078131044e074c155810682cb05b40b28517097a00d2030c061144505be25e8dc70d05058e0a5891f05fd055e0a5816d02ca053e097851681e7052c0798512825f00d442482fc81e7052c08280f30a21049e50a882514390396253851680c3099450a85b9041e133438588b110320abc59e8929117221bc4578b9d11222c34334814d0346018448d812701ca26ec47281d70d1217cc1cc81239c8e0b9a072c2db055e28542dc820f00c2052c27a891b01ca07242f885f30d12033c50e83991a9a064a072c14d03f22854494814b041e018438186ff038e08ac091832105e603946ea41278c42290c51441238b72052c0a681a31236054439d86850ce603540a988ec822f083c53a82d7199a0b6c0e481171375048630186090c4e07240fb410180da23e4289816d0e7502a61b387470152234c1188891091d03d631f894081df16dc05840b3852a0bfa027c1410069012e32e804b009e02ca074c01d1399038e0a482fc81bb18ac0b040a989a20d9c3a388d3102e03bc1a1408f825a0cda005c13b00163fc202bc73b0416145a020c0a91c99006e0b08451026100460c28057016216fc020820f0172006c00880a100b2024c0bb808f0262135c648408f8082083c00880590036015c34280a1012605dc00e808f0cae0244069813b01fa12bc18b8e4d02dd023e0bb8227163a231c3d58341031a0bdc12c81c9091604a40b0813b012e031c0478195177e0dea04bc8771fb23932049c67d027a34e202cc18500ae02c42df8041041e02e400d801100b205dc19f8075823213440588131036231fc090886d109616ac1fc83ff0201016600d8041041e015c05c8119030a02c42df834f0649015e02086bf041d010602b80110142172c0c2801b00b2010411380750232024c26684d101d204bc5ee409380ea320c423873f11aa234c3dd88170cd60464609855d0126031a03ac119165604c404b873e8083010403a407b8e223344640852d1a11010634280110142016402b86450b9604640f380d30c0607fc03d83a90276010409382f3018e0d845f8884f044d015e02c81190e7a006c00880a1030a1a1405880e301ea015c073812302ee05fc06e82a30502053a06ec1190e7a061405880e7014203d4091817702c6195c0bf80dd054a093c0ab833b18f20d8415a8ccf02df344406341638142195c0694157869e31e41b08cbe829f195c37a80dd052e0a4419a833102821c0424a828482470a4c2df81130cae034c0a280bf0e7e)))) (q (q (ReplayFast.packedGroup 6 0x1c05885bf00020634319860f07de0ad443b844b14f2065414c401f800e083c000801701620584353873f11b221bc00586570122025c02e400b830a16fc00881310e7e389c46a88d3099a135c671889105c22e4401c866f0c4e063422a809101a60192003c0070002002c33e8d390d4e23e4139848a8017001c023800100160084270867d1a721b1447c82730252104c3638317002a020453e400b800e007c02380b905f6000433e8d390d4e057447c8587099609cc094803109720e2c313865700161404283821c801704ec762800b1ec9011e00085cb000e00843a984f701e900863538000803f34bc003401b856a3b94179400780021a9c00f801b07c2351c0b3848b0dfe015c003805516c5006e00f80010d4e006c17d84f5008e33dc48d89e1139e3ee416d8a1d0c5e0cf4104865701a634c453a8091013e22c445b88bb16861ffc2218a730ee6308c01481c901d6288c451832b065209dc03b879906021fbc01081cf1e2d011e00f80010d4e006c17d85df05c2052c39d833b166e1c3445888b7117632145a187ff14e61dcc4f089cf1f720b6c50e862f18462d1c104865700d207240758157025e288c036812d06560ca412a831d04ee069c7b9401f80021a9c00d82fb0222007c1f08d470caa059c24586ff0e02173c2e8870d11622d0c08a88f9000e1cc4135819507d60cdc6058fd505dd007e17d801b003e018c67b804680c71c344578b9d15c2018c39f89e11a9a27fa031c70d115e2b8439f8a1c80c30ab40c0403b89c21c5200fc0010d4e006c17d82e102961cec19d8d3f07c6145c0618c73024207242e785d106fa195c005401b85f6000465881c9002e006c57c8c2280370bec64389ce802f01c4000c0010172005c00f8b2b0142089c155801b016216dc3a986b9067e23c40088185026204f426b8a550f7623b4400889302a60114014c1330491007e00086b9000200a400b82fb017213d419f801e8053006c17d801700021ae4786870d11622d0c77f8029067a2ab415580b909ea2d0c40c81ef18460b4426f84dd03a20e5c188879b00421c343f5833d11761dcc20a40299e1a02e44e386290e1622c4014881909ae0cfc4e04029939218a438588b1167a24a445d8773117221bc4578b9d116e29cc40b80b90df60ab41578753067e23c44e0833b1b4a3754723832b01aa385c095402583a20e5c18887eb0f361054010c19b014d007e38688b116863bfc45c886f115e2e744fa89c5141e391c26b82ab18460cf41aa85c505a206a474a82bf0f2e038200dc6bf0001005e69780018002005c00d820f04ca0b6c4e78a15007622c45a18c23003e00a40a5401f85b609944e7833d007622c45a182d10186083c61188b910de00a417086970a25006e00b801b0296138467b80a1044e041c0988367055636f42db86b70161006e00b800119ee0284113836700361d0c46a88db0fea1dcc46f8ecb031a03ec063401b99ee005c113833d06ce0aac05080010262015463d8e1111a6031c3ff81a5025a006c0838dbd0b6e02c415c8a668037152417080f3006a0bf4165838b074a060c1f240178002105c27a8017029613840a681a302a2006c107891b04ca28544ff8bc3116222bc45c88bb16862e7443787731b4a018c51182750d3a1cec19d86b70e66045c0f88a1d02e63a5414383788037005c0a6814b099a1bfc00d873f0496234c34e88170bfa1b8c22a86ed0ac604b4372401b8002105c00b8cf701422cac0a5814d03461c0c26686ff09ea00440c281d3003602c439f8e1d11aa234c157887911221d74338866f031a08ac22e81f9038e0afc0e4881b0d61006e0008017029605340a8801f0d820c1c2448d3f0475005e3928021041e006c0108265142a00ec45c886f115e2e744588001082e13d44ff802509ae36940318a23056a094450e8ab707fa16dc132803b117221bc4588817115e083c48d84171e061e5403082af002e0c244d28841033a2cfc2d84063841e369426b8817142a246c2dc8f0310320abc0318a1d156e0ff418482bf1082206c2d581e109861a240934063923618341d7402585c2005c75340218002008413c853b1a7e009434e8101048a09f41338b52804b000401082791a7e14ec67b80a1002206140e9873f11aa234c43c8891056a1c5456480b10eba19c40c6822b01f60cdc13e8eb9080e144c28a8ab102a20a72010ccf701422cac0008131004a002426b869d0e7e235446988db17423c1c40b8773056a094405885b700c2005c01080c700c636e46d283690255018613888f90e62157c122808e804b33dc09880a1000206140e9873f11aa234c40b802509ae3c1c3dd82af00c20da41b5855d08ba116c02440618e7e23540c28131004a135c3dd82af1e0e236c3b988d3112221e40088b2b062a105c27a86710cde117418082bf0fb6206c12b85030bea0b14160838c804b236443782e100ba005e2a480a50a2634fc06d84c880130b8434e873b01b234fa000c0010296002401284e1099a33dc0b08131044e0d9c02a8afb0162192c0fd4009800213842668009041e28544f089ff178618d44578061173a301c10b400999ee0004270813102c205340a884cd16e61cfc46a8ba1180e02c4370801680030004004807d041e099416d89cf142a00ec45888b9168621bc611802900e63a9a03ec009000233dc050816100fa) (q (ReplayFast.packedGroup 6 0x5840e08e390c56391c2f980310bdd00560068227067a0aac10783670cd21adc05887430b6e235446988db10561fd43dd87ff0ee600e412e82cf09aa0cba001c007001a19a4000872519ee246c4f88a15139e09d435b8709143a22c445b8b3d15ce2d0c41682fb1f720b6c0f78df3067a0b440ef80cb07620fa46f885c7000603ec4f0400d8d3a02dc00682dd052a03642fe8082801b101415a8d3f089a0ccc19b808306ea091400a806d05960ba4027400b80760bf4174806c800f00340c280010232083c595800709a2002c058873f00423874469802b11b1006643780de801700340008119000e1344107800b0d4e297c0638cb10c7e0b640e483bd04de04c4360818f031a0bdc00f8227056a06f403d4007801a0614107800102322cac00585df000e089c1b382ab067a213c0638019016201543a080e711aa234c46c80fb0fea2d143ff886f02c20c647238e39046e025200cc20f003604c402a81dd0b91001e0068185041e000402c81190016177c00c80b1000e16fc098873f099e23544698e2716e220ac448866f15261dba006c00d00161a9c000802319ee27c45118bc309a222c457384f9077a0b6450e82db1145008e5e18cf700462874006800113e21344511891b062a22c445c88a3005721bc06f8027902e13442ae801308ba01843db4023801a000467b89f109a200b4005401389a22b9c011400d801a288c0098f25088e056c4e440138016004c00d800680270c54006800113d6288c487800b13f2006450b82fb0e1a0efc58a88b1115e22e41ff83fd07f22d0c570886f13b606cc06f8013050609dc4da87d900c2214c11e85570691003601580270b7e0034005802f143a271c7c78174805f1bdc016c6a705b20ef417d83928057009c2df800b003233dc50e4019803232c2013c00d001633dc015801b000e273c17d82db1f72009c386833d0cae02fc4588961054607f45a189a518460c2c110402b99ee00344ff802b19ee00340168a1d13fe246c00582fb0e1a22c445b88af11722b9c5a18a73173a21bc01c857b077e17741fe89e1002626ec31880ad01be0a0c13b806110a6043423183b68027195435380d300262c640c5402d93fe002c658801900570b6c17d8cf8804f0a4c00586a70cae009c380813b0c060f64145828505d20bfa013c29300161a9c09c801b1d8a1c142e782070cf60bac111400785263b1415a87150b9e081c0a48027000e02fc1b98e3a804f00d4398802680370a4c0bc81e702760b5407f8b128033172c31f87150106080c0db8c8103ce2fc400d40138d4e051432b80d3010500360008cf713e1002e00580010232003410780a103a6016400c84d1030a2cac058873f1c3a29fc02f88d511a6236400980af105622444378df109f210e424780df0b560f140c881af045e012200cc00102320284268820f1656183452f80c7005a04c469b8d07010a1cfc46a88d310563c1c40b8823075d0036005820f001a02c405081850002016408c80190df61354073802b018e1cfc46a88d910f221bc3ae8e47031a0ec407d80dc80572cac0ce82f901a21cfc6ca88d511a621e441587ab0fea1004087802f00990066005820f001a02c405081d3030a000402c811900560a4c00c80c700660aec39f8e1d11aa0aa443c809b0eba0632019c0f91c9614e42a183ef17e6058200ccb2b01a21cfc46a88d310561eac3fa801908020f2c026402b965604c407388730e7e2dc405588d511a620ac5d088911be2341c247866f07fa06bc029400d8016000408c800d099a133c098802b044e00f415d81bd00d500ae107836700aa213c043400d8016074c0c2800100b2083c00682930056234c63d87430086089a015c0a102322cf45738b4310323c0c00c803318860abc0cc802b018e04dc17c88aa801b183410780a1000204647098131162a2cac59e8ae71686224440c8f03003237c415783c507960754015800d068e0afc2f8888d0f9218f433882f7053e08bc20781f51ebe084464187ca806739b40c7816100a20632005ccf7142a002c13f8c630065002e0008cf713e22854511891b11622b9c5a182fb0072002c12386290067033c50e400b967a002c4948ae70b7200cc1a98819055e00ac27e82c91e01008e40b84fb00463ba2021c36100d5002e627800a80770b7405940398ef6310a01acd3b02260ba4523403183b20fa2010c1850b7e004459580a880332cf45738819180617d200bc3050175002e494810a8013134462140078106038a000c001000e024c00380010012083c353816700b50026003820f0002002c350817d0b9a002411382ab067a0d9c00b8c7b11a61ffc18c822b0d061b8c37080910c060f8c18640178012000400585cd0d420b840a58eb701ca0f6c0cf40098002002c2e6803b000e083c0058009002e02c40b08e29026100260a580088017001c1078011030a002c11382ab06ce00640588c7b0b7e049405e88d50f7604b422a84cd0ab60b8401a4019800e002c113820f0002172c00c802105ea0bdc021818c804332c40e4801f86ce0cf41558dd9059d0066003820f0016089c1b3833d0556061400087430032235446988d9018e2e843ff886f034a0c640968231046e01e4170814b025e145c06d8ab48017001c10781850022058400086a7002e02c42df800b0e7e23544698ce3112219bc22a801f09c2) (ReplayFast.packedGroup 5 0x400c86b90b6e18a405c800f0e1622c445b88bb167a2d0c539877315ae344c510801312521bec001834d03360cac167839503ae074400a82a08007000405c86290e1616dc35c801311622cf4510892911761dcc45b8a731122205c5a180e90c520cf4611832b03a2000c1cb84390d12056200cc00f00322bdc0008d131435006600086290e1622c458688a10c52359a00ac3970fd5004e0008012801f1afc0074013915e0d54074400f801e321c067400f801e321c50a400f801e000451489bb0bd63bda007c013192e003a009c037001f00041268d668017000400581770232022c00881d3001e02e4003815e801f0004005808902ed002e17d800100160802006cc191425002e000870d11622c3400480b90d7213445d2825310320074005400998620022005c0010556273414d800f058e1cba004c001190e28a2003c0010556028a002c0010459000e26f828901aa1582000c005000634e433e81710d7202e4000833f0626023459b40058012000408c800301721ae40c280590142001c05885b7067e023400282268013000c05c82fb000e1c344588ae700162acc26888b910de22bc0048a0d01be1ae45078f0d06aa009c451400980160bec003870d115e2e74458800315ce02e40048ab309a21ae419f8a57011a206415582af0d3e271c411809901ed002e00080030e7a002c19f85c68017001c000841f05f61c3445780030d720cfc0468355137d001e35f8002800b0aac2688b2b03621e544008893108e00a4004804480070004003800300160464107800501421cfc2e684d10d3a2354469882b102e13e42ae83bd08aa180c32b80c4800b13441078b2b000a089c63d82ab0d6e234c0778818800b0c5439f88d311b200645738e810009002e17d8003000e1a74000870d11622b9c67b89f109a213e41de800b0b9a180c758865711663ee406286e30dc205a413e400b85f61c344588ae713e2134427c829b019622e443780df12362d0c50a83df1846001657384d109f20f14781842b0025000e0038001000600340058055000a089a005c015003600342e6869d0cae034c36c80eb0c06020c08f822503c60f5414282cb05d204fc39d800b03ca01fc1c540058002001c001800d05f6005400d870d117221bc4578b9d15c222c45a18ae7139e1adc06f81b30009006e1498b8c802b00342e6869d02760adc35e8683044a070c10680ea800b26fc01c89c711e63ccc4e0800517da00fc2bd83fd0caa0a0c13b806101d604340e485a48007001c33480010e4a000c595820f02320284006822706ce0aac42780c7002a0bdc0c686b701621d0c2db88d511b206c443c886f01f6))) (q (ReplayFast.packedGroup 4 0x135c78f40038012000435c80110006031c33c80228007002435c8001030a02c42df8023069e004400380b900060c945b2811901861384007853f0a2a0f6c04b400180121afc00486b90172000c000870d001a00b4018400d81720054013801b09ae16fc009400180121ae40018001186200ac00d802101721c3401385bf0026134400f88bb0ee622e459d88b714e622c45a186fb0a3600740068029067a2d1c611836305a20e5413080c300de00643178329042a03247b5400f8caa0092000c0090d7202e4001801d01f20004618802700360034007833d0b7e0aac3188017002629d426880c3003e14fc0378032804b0f84012400181f2002435c801d017203ec38688b1161a2d0c6898001004e003400c85bf067a0aac31782d11696030c00f853f006722b404b403191622d0c7448eff139204244e04009801200ba012c4e10a7e05ac49888c48007000c011803101720284595800b09ea1ae400881d3000e2e945c288cd09be13743b9834f16ca09640eb81d9004900c6001802f8112008a000c001054d0076000801c805b0004033402b80020f02014c001101d009e0008a20804700040bb40218002268a00fc00113dd006e0008a1a803300044ef4015800227f2007c0011371003600089cc800700040068001001e000c6188a1a8007) (q (ReplayFast.packedGroup 2 0x1413482f7069e001c0c28227031a0be42df8e89018e215400681611a9a04c40208325023100362ef80fb009601d2005c0090d7202e4000800b1e1a0bec00282f7174a001c0c682f9118e031c0208f1902610026017800385f6000600486bf0002008c1a780090d7200440c28007017202c42df80030262) (ReplayFast.packedGroup 1 0x80070c1a001400182f705f21adc35f81e7031a02740638011041e12341ba8bf7044d001e00080090d72007405c800b05f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h26 h32 h44 h46 h47 h48 h58 h59 h61 h64 h90 h91 h119 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z935 91),Z4133,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1769,Z2583⟩,⟨⟨(R u71 Z309 71),Z3784,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2745⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,(R u26 Z1391 26),Z2144,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),Z4006,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1584 u96 96),Z2363,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4160,Z999,Z999⟩,Z1811,(R u119 Z2633 119)⟩,⟨⟨(R u1 Z370 1),Z3833,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1186 u56 56),(R u7 Z1962 7),Z2784⟩,⟨⟨Z574,Z3940,Z574,Z574⟩,Z1456,(R (R Z2194 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4029,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1653 1),(R Z2429 u112 112),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,Z1836,Z2675⟩,⟨⟨Z417,Z3873,Z417,Z417⟩,(R u26 Z1271 26),(R u48 Z2022 48),(R u120 (R u119 Z2838 119) 120)⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,(R u32 Z1485 32),Z2257,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4080,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1696,(R u57 Z2502 57),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3735,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R Z1875 u5 5),(R u120 Z2691 120)⟩,⟨⟨(R Z472 u90 90),Z3897,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u91 Z1354 91),(R u121 Z2093 121),(R u120 (R u119 Z2890 119) 120)⟩,⟨⟨(R u70 Z661 70),Z3982,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3320⟩,⟨⟨Z878,Z4112,Z878,Z878⟩,Z1733,Z2545,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4138,Z951,Z951⟩,Z1778,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1132 u55 55),(R u70 Z1935 70),Z2759⟩,⟨⟨(R Z550 u44 44),Z3926,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,Z2150,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1595 32),(R Z2376 u112 112),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3653,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4167,Z1003,Z1003⟩,(R Z1820 u44 44),Z2649⟩,⟨⟨(R u1 Z379 1),Z3840,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1216,(R u71 Z1991 71),(R u120 Z2791 120)⟩,⟨⟨Z578,Z3944,Z578,Z578⟩,Z1462,Z2203,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1670 65),(R Z2433 u112 112),Z3433⟩⟩,⟨⟨⟨Z162,Z3708,Z162,Z162⟩,Z1045,Z1846,(R u120 Z2679 120)⟩,⟨⟨Z428,Z3877,Z428,Z428⟩,(R u26 Z1277 26),(R u120 Z2049 120),(R u119 Z2843 119)⟩,⟨⟨Z625,Z3968,Z625,Z625⟩,Z1491,Z2264,(R u119 Z3245 119)⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1705,Z2511,Z3505⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3758,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),Z1886,Z2700⟩,⟨⟨Z481,Z3902,Z481,Z481⟩,(R u91 Z1365 91),(R u121 Z2102 121),(R u120 (R u119 Z2894 119) 120)⟩,⟨⟨(R u70 Z670 70),Z3992,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1543 32),Z2306,Z3327⟩,⟨⟨(R Z896 u90 90),Z4117,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1743,Z2553,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4150,Z972,Z972⟩,Z1794,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3803,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u119 (R u71 Z1152 71) 119),(R u70 Z1944 70),Z2770⟩,⟨⟨Z556,Z3930,Z556,Z556⟩,Z1421,(R Z2164 u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,(R (R u32 Z1611 32) u64 64),(R Z2381 u112 112),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3660,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1013,(R Z1825 u44 44),Z2656⟩,⟨⟨(R u1 Z386 1),Z3859,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2796⟩,⟨⟨Z590,Z3952,Z590,Z590⟩,(R Z1476 u125 125),(R Z2217 u123 123),Z3200⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1679 65),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3439⟩⟩,⟨⟨⟨Z188,Z3715,Z188,Z188⟩,(R Z1054 u69 69),Z1850,Z2683⟩,⟨⟨(R u26 Z437 26),Z3881,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u26 Z1292 26) u58 58),(R u57 Z2070 57),(R u119 Z2847 119)⟩,⟨⟨(R Z631 u69 69),Z3974,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1499 26),(R Z2271 u112 112),Z3291⟩,⟨⟨(R u26 Z854 26),Z4102,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1716,(R u121 Z2523 121),Z3512⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u91 Z503 91),Z3906,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2109 121),(R u120 Z2902 120)⟩,⟨⟨(R u70 Z679 70),Z3996,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1560 u27 27),(R Z2323 u125 125),Z3337⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,Z1748,(R Z2563 u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4155,Z979,Z979⟩,Z1800,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3816,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u70 Z1950 70),(R Z2779 u56 56)⟩,⟨⟨Z563,Z3936,Z563,Z563⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z4023,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1644 1),Z2422,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1830,Z2663⟩,⟨⟨(R u65 Z403 65),Z3863,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u119 (R u71 Z2004 71) 119),(R u120 (R u119 Z2834 119) 120)⟩,⟨⟨(R Z602 u5 5),Z3958,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),(R Z2222 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4046,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1685 65),(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3721,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),Z1864,Z2687⟩,⟨⟨Z454,Z3885,Z454,Z454⟩,(R u91 Z1349 91),(R u57 Z2078 57),(R u120 (R u119 Z2886 119) 120)⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1528 u90 90) u96 96),Z2276,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u26 Z863 26),Z4107,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1725,(R u121 Z2531 121),Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3778,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,Z1905,Z2732⟩,⟨⟨(R u91 Z510 91),Z3916,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 (R u26 Z1387 26) 32),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1575,(R Z2328 u125 125),Z3352⟩,⟨⟨(R u91 Z926 91),Z4127,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1754,Z2568,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z939 91),Z4134,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1774,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3786,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R Z2751 u125 125)⟩,⟨⟨Z527,Z3921,Z527,Z527⟩,(R u32 Z1392 32),Z2145,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1588 32),Z2365,Z3375⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z1000,Z4161,Z1000,Z1000⟩,Z1812,(R u119 Z2639 119)⟩,⟨⟨(R u1 Z373 1),Z3835,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 Z1196 120),(R u7 Z1965 7),Z2787⟩,⟨⟨Z575,Z3941,Z575,Z575⟩,Z1457,(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,(R u1 Z1656 1),(R Z2430 u112 112),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,Z1839,Z2676⟩,⟨⟨Z421,Z3874,Z421,Z421⟩,(R u26 Z1272 26),(R Z2034 u56 56),(R u120 (R u119 Z2839 119) 120)⟩,⟨⟨Z618,Z3965,Z618,Z618⟩,(R u26 Z1486 26),Z2258,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4081,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1698,(R u57 Z2503 57),Z3491⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3737,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),(R Z1876 u5 5),(R u120 Z2692 120)⟩,⟨⟨(R Z473 u90 90),Z3898,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u91 Z1356 91),(R u121 Z2096 121),(R u120 (R u119 Z2891 119) 120)⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1536 32),(R (R Z2302 u47 47) u61 61),Z3321⟩,⟨⟨Z884,Z4113,Z884,Z884⟩,Z1736,Z2547,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4139,Z952,Z952⟩,Z1780,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3792,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u119 (R u71 Z1146 71) 119),(R u70 Z1938 70),Z2760⟩,⟨⟨(R Z551 u44 44),Z3927,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1409 91),Z2154,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1599 32),(R Z2377 u112 112),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3654,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,(R Z1821 u44 44),Z2650⟩,⟨⟨(R u1 Z382 1),Z3841,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z1993 71),(R u120 Z2792 120)⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,Z1466,Z2205,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3434⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,Z1048,Z1847,(R u120 Z2680 120)⟩,⟨⟨(R u26 Z431 26),Z3878,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u26 Z1283 26),(R Z2059 u112 112),(R u119 Z2844 119)⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u26 Z1492 26) 32),Z2265,Z3247⟩,⟨⟨(R u26 Z847 26),Z4087,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1707,(R u121 Z2516 121),Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3759,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),Z1889,Z2706⟩,⟨⟨Z487,Z3903,Z487,Z487⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2104 121),(R u120 Z2896 120)⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1544 32),Z2309,Z3331⟩,⟨⟨(R Z897 u90 90),Z4118,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1744,Z2557,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4151,Z973,Z973⟩,Z1795,(R Z2617 u55 55)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3805,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2771⟩,⟨⟨Z557,Z3933,Z557,Z557⟩,(R (R Z1427 u90 90) u96 96),(R Z2166 u122 122),Z3095⟩,⟨⟨Z739,Z4020,Z739,Z739⟩,(R (R u32 Z1612 32) u64 64),Z2419,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1017,Z1827,Z2657⟩,⟨⟨Z391,Z3860,Z391,Z391⟩,(R u57 Z1235 57),(R u119 (R u71 Z2000 71) 119),Z2797⟩,⟨⟨Z596,Z3955,Z596,Z596⟩,(R Z1477 u125 125),(R Z2219 u123 123),Z3204⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,(R u65 Z1681 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3441⟩⟩,⟨⟨⟨Z189,Z3716,Z189,Z189⟩,(R Z1056 u69 69),Z1851,(R u120 Z2684 120)⟩,⟨⟨(R u26 Z440 26),Z3882,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R u26 Z1293 26) u58 58),(R u57 Z2072 57),(R u119 Z2849 119)⟩,⟨⟨Z633,Z3975,Z633,Z633⟩,(R u26 Z1500 26),(R Z2272 u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u26 Z856 26),Z4103,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1721,(R u121 Z2525 121),Z3514⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3773,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z504,Z3911,Z504,Z504⟩,(R (R u91 Z1374 91) u123 123),Z2112,(R u120 Z2903 120)⟩,⟨⟨Z686,Z3997,Z686,Z686⟩,(R u91 Z1571 91),(R Z2325 u125 125),Z3339⟩,⟨⟨(R Z919 u27 27),Z4123,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1749,(R Z2565 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4156,Z986,Z986⟩,Z1803,Z2623⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3817,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1164,(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨Z568,Z3937,Z568,Z568⟩,(R Z1451 u61 61),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4025,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1647 1),Z2424,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1833,Z2667⟩,⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),Z2011,(R u120 (R u119 Z2835 119) 120)⟩,⟨⟨Z607,Z3959,Z607,Z607⟩,Z1481,Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4047,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1687,(R u57 Z2496 57),Z3477⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3722,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),Z1866,Z2688⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,(R u91 Z1350 91),(R u57 Z2080 57),(R u120 (R u119 Z2887 119) 120)⟩,⟨⟨(R u6 Z644 6),Z3979,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1529 u90 90) u96 96),Z2294,Z3317⟩,⟨⟨Z868,Z4108,Z868,Z868⟩,Z1727,(R u121 Z2532 121),Z3521⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3780,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u6 Z1909 6),(R u119 Z2738 119)⟩,⟨⟨(R u91 Z512 91),Z3917,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 (R u26 Z1388 26) 32),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1576,Z2360,Z3353⟩,⟨⟨Z928,Z4129,Z928,Z928⟩,Z1757,Z2570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3610,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z942 91),Z4135,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1775,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2753⟩,⟨⟨Z528,Z3922,Z528,Z528⟩,(R u32 Z1393 32),Z2147,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1590 32),Z2372,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3651,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4165,Z1001,Z1001⟩,Z1815,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3837,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u120 Z1202 120),(R u7 Z1971 7),Z2788⟩,⟨⟨Z576,Z3942,Z576,Z576⟩,Z1459,(R (R Z2196 u47 47) u59 59),Z3158⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1659 1),(R Z2431 u112 112),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,Z1840,Z2677⟩,⟨⟨(R u26 Z424 26),Z3875,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1274 26),Z2038,(R u120 (R u119 Z2840 119) 120)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,(R u26 Z1487 26),Z2259,(R (R (R (R Z3236 u47 47) u55 55) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4083,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1701,(R u57 Z2505 57),Z3500⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3739,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),Z1880,Z2693⟩,⟨⟨Z474,Z3900,Z474,Z474⟩,(R u91 Z1360 91),(R u121 Z2098 121),(R u120 (R u119 Z2892 119) 120)⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1537 32),Z2303,Z3323⟩,⟨⟨(R Z892 u90 90),Z4114,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1741,Z2548,Z3542⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4147,Z954,Z954⟩,Z1786,Z2594⟩,⟨⟨Z315,Z3800,Z315,Z315⟩,(R u71 Z1148 71),(R u70 Z1940 70),Z2761⟩,⟨⟨(R Z552 u44 44),Z3928,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1410 91),Z2156,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1609 32) u64 64),(R Z2378 u112 112),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3656,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1005,(R Z1823 u44 44),Z2651⟩,⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u26 Z1225 26) 57),(R u119 (R u71 Z1994 71) 119),(R u120 Z2793 120)⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,Z1468,Z2211,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u1 Z806 1),Z4038,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1675 65),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3436⟩⟩,⟨⟨⟨Z164,Z3712,Z164,Z164⟩,(R Z1051 u69 69),Z1848,Z2681⟩,⟨⟨(R u26 Z433 26),Z3879,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1286 26),Z2064,(R u119 Z2845 119)⟩,⟨⟨(R Z628 u69 69),Z3970,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u26 Z1493 26) 32),Z2269,(R u119 Z3257 119)⟩,⟨⟨Z849,Z4088,Z849,Z849⟩,Z1710,(R u121 Z2519 121),Z3509⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3760,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1091 70),Z1892,Z2710⟩,⟨⟨(R Z495 u27 27),Z3904,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2106 121),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1549,Z2315,Z3333⟩,⟨⟨Z898,Z4120,Z898,Z898⟩,Z1745,Z2560,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z4152,Z975,Z975⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3806,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u119 (R u71 Z1155 71) 119),(R u70 Z1947 70),(R Z2776 u56 56)⟩,⟨⟨Z560,Z3934,Z560,Z560⟩,Z1428,(R Z2167 u122 122),Z3097⟩,⟨⟨(R u48 Z746 48),Z4021,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 Z1613 32) u64 64),Z2420,Z3408⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,Z1019,Z1828,Z2661⟩,⟨⟨(R u65 Z396 65),Z3861,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2002 71),Z2804⟩,⟨⟨Z599,Z3956,Z599,Z599⟩,(R Z1478 u125 125),(R Z2220 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1682 65),Z2488,Z3443⟩⟩,⟨⟨⟨Z190,Z3718,Z190,Z190⟩,Z1057,Z1852,(R u120 Z2685 120)⟩,⟨⟨Z443,Z3883,Z443,Z443⟩,(R (R u26 Z1294 26) u58 58),(R u57 Z2074 57),(R u119 Z2850 119)⟩,⟨⟨(R u6 Z635 6),Z3976,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,(R Z2274 u112 112),(R u120 Z3295 120)⟩,⟨⟨Z858,Z4104,Z858,Z858⟩,Z1722,(R u121 Z2528 121),Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3775,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),(R Z1902 u69 69),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u91 Z506 91),Z3912,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1375,Z2117,(R u120 Z2911 120)⟩,⟨⟨(R u7 Z688 7),Z3998,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1572 91),(R Z2326 u125 125),Z3341⟩,⟨⟨(R Z924 u27 27),Z4125,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1751,(R Z2566 u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4157,Z988,Z988⟩,Z1805,(R u119 Z2626 119)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1168 32),Z1952,(R u120 Z2781 120)⟩,⟨⟨Z569,Z3938,Z569,Z569⟩,(R Z1453 u61 61),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4026,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1649 1),Z2425,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3682,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),Z1834,(R Z2672 u56 56)⟩,⟨⟨(R u65 Z411 65),Z3866,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u48 Z2013 48),(R u120 (R u119 Z2836 119) 120)⟩,⟨⟨Z610,Z3960,Z610,Z610⟩,(R u32 (R u26 Z1482 26) 32),Z2252,Z3211⟩,⟨⟨(R u65 Z830 65),Z4078,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u57 Z2497 57),Z3479⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3724,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),Z1869,Z2689⟩,⟨⟨(R Z468 u90 90),Z3895,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u91 Z1351 91),(R u57 Z2081 57),(R u120 (R u119 Z2888 119) 120)⟩,⟨⟨(R u6 Z647 6),Z3980,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1530 u90 90) u96 96),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3318⟩,⟨⟨Z872,Z4110,Z872,Z872⟩,Z1730,Z2537,Z3522⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3782,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),(R u6 Z1912 6),(R u119 Z2739 119)⟩,⟨⟨(R u91 Z516 91),Z3918,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u26 Z1389 26),(R (R Z2141 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4004,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1578 91),Z2361,Z3359⟩,⟨⟨(R u91 Z929 91),Z4130,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1760,Z2573,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3611,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,Z4137,Z947,Z947⟩,Z1777,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R Z1926 u46 46),Z2758⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,(R u32 Z1394 32),Z2148,Z3052⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1593 32),Z2374,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3652,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4166,Z1002,Z1002⟩,Z1818,Z2647⟩,⟨⟨(R u1 Z377 1),Z3839,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1210 u96 96),(R (R Z1979 u47 47) u55 55),(R u120 Z2790 120)⟩,⟨⟨Z577,Z3943,Z577,Z577⟩,Z1460,Z2201,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1661,(R Z2432 u112 112),Z3432⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,Z1041,Z1841,(R u120 Z2678 120)⟩,⟨⟨Z425,Z3876,Z425,Z425⟩,(R u26 Z1275 26),(R u120 Z2043 120),(R u120 (R u119 Z2841 119) 120)⟩,⟨⟨Z622,Z3967,Z622,Z622⟩,(R u26 Z1488 26),Z2263,(R (R (R (R Z3237 u47 47) u55 55) u59 59) u61 61)⟩,⟨⟨Z840,Z4084,Z840,Z840⟩,Z1704,(R u57 Z2506 57),Z3501⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1079,Z1883,Z2697⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,(R u91 Z1362 91),(R u121 Z2100 121),(R u120 (R u119 Z2893 119) 120)⟩,⟨⟨(R u70 Z668 70),Z3991,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1538 32),Z2304,Z3325⟩,⟨⟨(R Z895 u90 90),Z4116,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1742,Z2551,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z4148,Z964,Z964⟩,Z1789,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3801,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2762⟩,⟨⟨(R Z553 u44 44),Z3929,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1411 91),Z2161,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1610 32) u64 64),(R Z2379 u112 112),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3658,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1008,(R Z1824 u44 44),Z2655⟩,⟨⟨(R u1 Z385 1),Z3858,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1226 26) 57),(R u71 Z1997 71),(R u120 Z2794 120)⟩,⟨⟨Z583,Z3951,Z583,Z583⟩,Z1471,Z2214,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4039,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1676 65),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3437⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,(R Z1053 u69 69),Z1849,Z2682⟩,⟨⟨Z434,Z3880,Z434,Z434⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2067 57),(R u119 Z2846 119)⟩,⟨⟨(R Z630 u69 69),Z3973,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2270 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u26 Z850 26),Z4089,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1715,(R u121 Z2522 121),Z3510⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3762,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1095 70),Z1895,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z500 u27 27),Z3905,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2107 121),(R u120 Z2900 120)⟩,⟨⟨(R u70 Z677 70),Z3995,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1550,Z2317,Z3335⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1746,(R Z2562 u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4153,Z977,Z977⟩,Z1799,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3810,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u119 (R u71 Z1156 71) 119),(R u70 Z1949 70),(R Z2777 u56 56)⟩,⟨⟨Z562,Z3935,Z562,Z562⟩,Z1434,(R Z2168 u122 122),Z3098⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4022,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1640,Z2421,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z1829,Z2662⟩,⟨⟨(R u65 Z399 65),Z3862,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u119 (R u71 Z2003 71) 119),(R u120 (R u119 Z2833 119) 120)⟩,⟨⟨(R Z601 u5 5),Z3957,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),(R Z2221 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1684 65),(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3719,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1060 6),Z1860,(R u120 Z2686 120)⟩,⟨⟨Z451,Z3884,Z451,Z451⟩,(R (R u26 Z1295 26) u58 58),(R u57 Z2076 57),(R u119 Z2858 119)⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,(R Z2275 u112 112),(R u120 Z3301 120)⟩,⟨⟨(R u26 Z860 26),Z4106,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1724,(R u121 Z2529 121),Z3517⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3776,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R Z1904 u69 69),(R u119 Z2730 119)⟩,⟨⟨Z507,Z3915,Z507,Z507⟩,(R u32 (R u26 Z1386 26) 32),Z2126,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z691 7),Z4001,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1573 91),(R Z2327 u125 125),Z3351⟩,⟨⟨Z925,Z4126,Z925,Z925⟩,Z1752,(R Z2567 u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4159,Z998,Z998⟩,Z1806,(R u119 Z2632 119)⟩,⟨⟨Z368,Z3830,Z368,Z368⟩,(R u32 Z1174 32),Z1958,(R u120 Z2783 120)⟩,⟨⟨Z572,Z3939,Z572,Z572⟩,(R Z1454 u61 61),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4027,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1650 1),Z2427,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1835,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z412 65),Z3868,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u26 Z1270 26),(R u48 Z2016 48),(R u120 (R u119 Z2837 119) 120)⟩,⟨⟨Z613,Z3961,Z613,Z613⟩,(R u32 Z1483 32),Z2253,(R (R (R (R (R Z3232 u47 47) u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4079,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1695,(R u57 Z2499 57),Z3486⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3733,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),(R Z1874 u5 5),(R u120 Z2690 120)⟩,⟨⟨Z469,Z3896,Z469,Z469⟩,(R u91 Z1353 91),(R u57 Z2083 57),(R u120 (R u119 Z2889 119) 120)⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1533 u90 90) u96 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3319⟩,⟨⟨Z875,Z4111,Z875,Z875⟩,Z1731,Z2541,Z3524⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3783,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R u119 Z2742 119)⟩,⟨⟨(R u91 Z519 91),Z3919,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u26 Z1390 26),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z4005,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1579 91),Z2362,Z3372⟩,⟨⟨(R u91 Z933 91),Z4131,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1763,Z2574,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
