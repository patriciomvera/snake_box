import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2072701) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 4362592303) (lf 6241820701)) (node (node (lf 385055) (lf 3178785) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 97926681079912863791333380) (lf 15772442819)) (node (node (lf 5838675991) (lf 10201636888) (lf 5838675991) (lf 5838675991)) (lf 106114751783085) (lf 7315529805) (lf 15638257833)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 121510330671253) (lf 61030076833839))) (node (node (node (lf 873787397950718084) (lf 901214) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 15301640264) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 292766964886405152) (lf 1135028616763637916)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (lf 3288703019) (lf 56630687899719) (lf 128108474425541)) (node (node (lf 18143619751945) (lf 14630821978) (lf 18143619751945) (lf 18143619751945)) (lf 417827) (lf 5436465223) (lf 495455339819909162)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 122610110881943) (lf 16040960177))) (node (node (node (lf 1237127) (lf 3260675) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 136353804124246) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7121298999747529801888) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 44535120453641) (lf 495453140528414790)) (node (node (lf 7969822186296669536392) (lf 11274616839) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228325415) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 4362346527) (lf 128653061865496) (lf 4362346527) (lf 4362346527)) (lf 35738222026781) (lf 119311374647448) (lf 1153052362330144944))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 138555109113976) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 7181475939)) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702699) (lf 129207314784459) (lf 9076870067985174806694)) (node (node (lf 837756402579759250) (lf 15301640199) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 5839151123) (lf 15906726061)) (node (node (lf 6644080675) (lf 12885426228) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 122060556427466) (lf 136356019618006)))) (node (node (node (node (lf 548883) (lf 8389361724) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 12885491776) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 68725718556701)) (node (node (lf 1302673) (lf 3195173) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 125908377182403) (lf 57731139264549)) (node (node (lf 87421443301523) (lf 1089588) (lf 87421443301523) (lf 87421443301523)) (lf 12953460911) (lf 14027432139) (lf 136904835899561)) (node (node (lf 14832378013) (lf 589841) (lf 14832378013) (lf 14832378013)) (lf 105565532782744) (lf 120960574849172) (lf 7449927727))) (node (node (node (lf 303109) (lf 7382745150) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 16912449608) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 6376087631)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (lf 3288703013) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 252219172996677640) (lf 15436128358) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550824083) (lf 7449731147) (lf 131407546245291)) (node (node (lf 10805829783) (lf 16912449553) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 135804653068439) (lf 17248936145))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 122610177917086)) (node (node (lf 12013723795) (lf 3195219) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 468414498119122952) (lf 495452590436827174)) (node (node (lf 32437539397651) (lf 12482723847) (lf 32437539397651) (lf 32437539397651)) (lf 3422871575) (lf 5436465229) (lf 59930565189709)) (node (node (lf 4362346521) (lf 102265856147496) (lf 4362346521) (lf 4362346521)) (lf 68723570860085) (lf 52233044189267) (lf 1153051262549885104))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (lf 128105521225897) (lf 1017924579749298371) (lf 6913024067)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 2214830107) (lf 15704342535) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 1744981) (lf 139104127639757)) (node (node (lf 11208532131) (lf 14630469684) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 120960977551514) (lf 141303956299961)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 125357211287616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 121510733455517)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (lf 129204361715875) (lf 1026937276495052932) (lf 59930430971941)) (node (node (lf 711652314142883974) (lf 12885991488) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460905) (lf 14027432133) (lf 61030211084387)) (node (node (lf 8117414157133615939732) (lf 14362001425) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 47834326425623) (lf 16040943791))) (node (node (node (lf 1351813) (lf 17249050817) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 126458065109076) (lf 6912532515) (lf 6912532515)) (lf 141300197744801) (lf 6376054815)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 127008023044291) (lf 1062977070778040516)) (node (node (lf 119309428007063) (lf 16644087928) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 14027448523) (lf 131407411962059)) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 1108007568621101206) (lf 15906709681))) (node (node (node (lf 756683911430455428) (lf 3178765) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3837174995301750325284) (lf 128658162139236) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5033730115) (lf 6241787937)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 58829979607107) (lf 131407143526599)) (node (node (lf 120407194837147) (lf 589831) (lf 120407194837147) (lf 120407194837147)) (lf 30789681332246) (lf 14027448525) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 423388948615282714) (lf 6577340466))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (lf 8560118005452542083208) (lf 46734412128323) (lf 106993846205060452603936802)) (node (node (lf 7822122132367603810436) (lf 57349) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 1053962173263995074) (lf 66527500738633)) (node (node (lf 2214830101) (lf 16912449543) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 51132995510293) (lf 15906676909)) (node (node (lf 11476983971) (lf 16643981364) (lf 11476983971) (lf 11476983971)) (lf 1135012671898730668) (lf 6241869901) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260897) (lf 139103053717661)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 47833655337027) (lf 468429893160960036)) (node (node (lf 1253401) (lf 14228168788) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 15906480325) (lf 59930565173291)) (node (node (lf 6375612447) (lf 15301640209) (lf 6375612447) (lf 6375612447)) (lf 279256166205571098) (lf 47834259308566) (lf 131407411994799))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 119861129461846) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 6376087631)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 1035945575395639430) (lf 1062977070777794724)) (node (node (lf 119307817394313) (lf 1105937) (lf 119307817394313) (lf 119307817394313)) (lf 270246767524986900) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 117657945423896) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 119311441764505) (lf 17248886993))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 136354877866086) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570617411) (lf 6308888608)) (node (node (lf 29139004497941) (lf 3195245) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 120410416455883) (lf 9076870068535266394278)) (node (node (lf 102815008776339) (lf 14362001415) (lf 102815008776339) (lf 102815008776339)) (lf 4362543157) (lf 5704933443) (lf 13429788191944442740780)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 122610379350219) (lf 16510632114))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 55530505183301) (lf 15369789603)) (node (node (lf 1677910035) (lf 1187845) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 6241755211) (lf 15638257893)) (node (node (lf 6241361941) (lf 11274616849) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 50583239688212) (lf 139104127590573)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 4362592315) (lf 68725718605901) (lf 1153058410315186360))))) (node (node (node (node (node (lf 155655) (lf 68726792364093) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 128655343566906) (lf 55528088969251) (lf 55528088969251)) (lf 4362592287) (lf 8389369933)) (node (node (lf 647199) (lf 3211553) (lf 647199) (lf 647199)) (lf 10994736881380318609451) (lf 97926681115943859833552900) (lf 15772442787)) (node (node (lf 5838659603) (lf 11274616837) (lf 5838659603) (lf 5838659603)) (lf 11879702701) (lf 6241755205) (lf 136904835915945)) (node (node (lf 14832345243) (lf 12483436602) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 120960776315076) (lf 7449960527))) (node (node (node (lf 1089541) (lf 901182) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 15435874376) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691421881) (lf 1135028616360984732)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (lf 3020251173) (lf 56630687883331) (lf 128108474425509)) (node (node (lf 252219172996694036) (lf 15301640197) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 6376005711) (lf 486447590205374506)) (node (node (lf 6375596055) (lf 15704662122) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 135804250415303) (lf 17248936169))) (node (node (node (lf 1368199) (lf 3293443) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 138552827412566) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 57729796874309) (lf 495453140528414758)) (node (node (lf 7969822190145161576584) (lf 11275395112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228325399) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 136354006220952) (lf 1071986469257216176))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (lf 128104984289447) (lf 13624729795) (lf 6778806339)) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 120410416439491) (lf 1908841)) (node (node (lf 981871590655615122) (lf 15301927012) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543129) (lf 6107586627) (lf 139104127639781)) (node (node (lf 2886000675) (lf 589876) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 999920078253801626) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 141304224653533) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 116561118134336) (lf 55528894308389) (lf 55528894308389)) (lf 516143) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 118207768879251) (lf 12482723845) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 13758980293) (lf 16712016041)) (node (node (lf 12684861589) (lf 1187912) (lf 12684861589) (lf 12684861589)) (lf 136352328261800) (lf 990910679573102740) (lf 13503516619794991923246))) (node (node (node (lf 565253) (lf 7382745150) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 117661971955796) (lf 3154452519) (lf 3154452519)) (lf 141300197744825) (lf 778331)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (lf 4094042157) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 15704342533) (lf 84122774184073) (lf 84122774184073)) (lf 102266595197074) (lf 6375989319) (lf 130307900334283)) (node (node (lf 12819112095) (lf 16912621692) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 135804116066455) (lf 17248936113))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 136354072559706) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 122609909481630)) (node (node (lf 12013756563) (lf 3227987) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 468418346611163144) (lf 128108608643271)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228177943) (lf 5436465225) (lf 59930565189677)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 52233044189259) (lf 811091))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (lf 6789194545579406164104) (lf 1613893) (lf 6913024035)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 1946378261) (lf 15704580202) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 51132995625029) (lf 139104127639725)) (node (node (lf 11476967587) (lf 15301640244) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 122060489179290) (lf 136905775456473)))) (node (node (node (node (lf 1597573) (lf 140754468831452) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 126456722931776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105565935485086) (lf 139103053766861)) (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (lf 129205167055019) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 963853893275631750) (lf 589829) (lf 963853893275631750) (lf 963853893275631750)) (lf 7084346957107568115856) (lf 14832771277) (lf 61030211084363)) (node (node (lf 1302559) (lf 14362484822) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 52232641372183) (lf 16040911055))) (node (node (node (lf 1613957) (lf 17249018049) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 128657088397396) (lf 6912598055) (lf 6912598055)) (lf 106115557171377) (lf 778319)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 119307817394325) (lf 16912449541) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286629) (lf 14027448519) (lf 131407411962027)) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 1108004270018969750) (lf 17248919761))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 3837138962656239321096) (lf 136354743648356) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5570601027) (lf 6308986960)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 102814874558611) (lf 1105992) (lf 102814874558611) (lf 102814874558611)) (lf 34088618868758) (lf 114912791199888) (lf 68726792429613)) (node (node (lf 725166411895472272) (lf 119858042454056) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311925) (lf 423388948615217178) (lf 2023651))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034123400) (lf 55530505150531) (lf 15504023779)) (node (node (lf 954848892909928580) (lf 1105925) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040583343) (lf 1679437) (lf 66527500738601)) (node (node (lf 4093911069) (lf 16912539772) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 50583239802948) (lf 16980484301)) (node (node (lf 12013854883) (lf 16912449588) (lf 12013854883) (lf 12013854883)) (lf 1135012671898730652) (lf 8389369947) (lf 141303956054201)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 14227767368) (lf 125905692598437) (lf 125905692598437)) (lf 292768064666533936) (lf 1135028616763703500)) (node (node (lf 927837191354318982) (lf 3326251) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 56629748359235) (lf 486444291670442020)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 15906611405) (lf 61030076801067)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 270248416591036442) (lf 51682885550102) (lf 1076488969238724782))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 6376087583)) (node (node (lf 5570224147) (lf 3162443) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 1035945575865442438) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 119856968712216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 136903762043033) (lf 17248886961))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 3615931174303144902723) (lf 6174670880)) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 129206509478091) (lf 8781695141208057757862)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 5704933395) (lf 15906726117)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 122610379350171) (lf 16712130791))) (node (node (node (lf 253959) (lf 3195163) (lf 253959) (lf 253959)) (lf 58827831894059) (lf 55531042054213) (lf 15772475619)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 7315497035) (lf 136904835916005)) (node (node (lf 6241624093) (lf 11275477032) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592315) (lf 68725718605853) (lf 1153058410315055288))))) (node (node (node (node (node (lf 286727) (lf 8389492828) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (lf 516155) (lf 8389369885)) (node (node (lf 647215) (lf 3277089) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 117111747289283) (lf 8634112179769926238370)) (node (node (lf 5838725143) (lf 11275378728) (lf 5838725143) (lf 5838725143)) (lf 106114751783081) (lf 7315497029) (lf 16712016101)) (node (node (lf 10805813397) (lf 12885426193) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 120960776315028) (lf 7449960495))) (node (node (node (lf 73733) (lf 770110) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 15704342600) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 1826911)) (node (node (lf 663569) (lf 3195197) (lf 663569) (lf 663569)) (lf 4094009387) (lf 56630687948871) (lf 130307497681093)) (node (node (lf 252215324504653832) (lf 15301910628) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840787) (lf 7449747535) (lf 495454789460115498)) (node (node (lf 6375858207) (lf 16643981329) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 119311441649815) (lf 16040927441))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 125358956118106) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545760) (lf 122610177982670)) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 44535120437257) (lf 468430992672604198)) (node (node (lf 7969822190145161560200) (lf 425991) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228276263) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 136354006204568) (lf 1153052362329948336))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (lf 128105521160359) (lf 15235342531) (lf 6778806307)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819243183) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 981886983818403986) (lf 15435874311) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120705081) (lf 6107586579) (lf 130307900350669)) (node (node (lf 6644129827) (lf 14227767348) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 122060556427418) (lf 141303956300009)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653501) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (lf 516127) (lf 121510733455565)) (node (node (lf 1695889) (lf 3309861) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 954875284410613892) (lf 59930162520101)) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 14832738507) (lf 1117020816129425576)) (node (node (lf 14832345237) (lf 14227767313) (lf 14832345237) (lf 14832345237)) (lf 136352328261784) (lf 1761367) (lf 16040943847))) (node (node (node (lf 1122437) (lf 17249050873) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 119860995244116) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 6376054863)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (lf 7315267629) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 101715094462613) (lf 15704563818) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 7449731143) (lf 130307900334251)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 1108007568621101254) (lf 16040730801))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 138553095848026) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 6376104017)) (node (node (lf 801725406134829203) (lf 3277139) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719399) (lf 468418346611146760) (lf 135805726957799)) (node (node (lf 10404368998033204142098) (lf 12885426183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34088618967078) (lf 5436448841) (lf 68726792478797)) (node (node (lf 106113677910173) (lf 11274879016) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 51133398278171) (lf 811059))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (lf 8560118009301034123428) (lf 46734143692867) (lf 7181459523)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 51132995624981) (lf 16980484325)) (node (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 1810525) (lf 136905775325369)))) (node (node (node (node (lf 1204359) (lf 140754468831420) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 128655746220096) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 139103053766813)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 1026937276964839556) (lf 486445941139456068)) (node (node (lf 963857191877664902) (lf 1089608) (lf 963857191877664902) (lf 963857191877664902)) (lf 1466419) (lf 15906513101) (lf 61030211084331)) (node (node (lf 2214846487) (lf 14630469649) (lf 2214846487) (lf 2214846487)) (lf 279256166205636650) (lf 51682885648454) (lf 16040911023))) (node (node (node (lf 1105927) (lf 141304157634752) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171361) (lf 778271)) (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 963883583311200390) (lf 1044961022799544484)) (node (node (lf 119307280490633) (lf 16912523388) (lf 119307280490633) (lf 119307280490633)) (lf 33538661720085) (lf 14966989007) (lf 131407411765419)) (node (node (lf 12819095703) (lf 10201137176) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 1108007568553853078) (lf 17248919729))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 3837174991453258285064) (lf 138553766936676) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6644342851) (lf 6308986912)) (node (node (lf 46731190509587) (lf 3309923) (lf 46731190509587) (lf 46731190509587)) (lf 4228243499) (lf 12175328513094859710530) (lf 127008828350631)) (node (node (lf 120407060603027) (lf 14227767303) (lf 120407060603027) (lf 120407060603027)) (lf 34088216215574) (lf 5839167571) (lf 13429720636300764741676)) (node (node (lf 864779649745649808) (lf 125355600674856) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311917) (lf 414381199000682522) (lf 2023603))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 55531042021443) (lf 15772459235)) (node (node (lf 954848893111279748) (lf 1089543) (lf 954848893111279748) (lf 954848893111279748)) (lf 8781505959783715651750) (lf 5436448843) (lf 57731139051561)) (node (node (lf 6241394717) (lf 10200743953) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 50583239802900) (lf 16980484269)) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (lf 1135012671898615964) (lf 6241869853) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 14362001480) (lf 774711505958748292) (lf 774711505958748292)) (lf 292768064666533920) (lf 995415378645057692)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (lf 1053944578930204834) (lf 47834058006599) (lf 486445941139210276)) (node (node (lf 13745439023113) (lf 14362386518) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 8707854109071898132676) (lf 495455339820105802)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 279255615845777434) (lf 122610110881991) (lf 16040960233))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 6376054863)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (lf 11879686309) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 16040714443) (lf 8781713157805590528170)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 136903762026649) (lf 15638077617))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 136355146301546) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 1859683)) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 120410282221763) (lf 9076843046387410583718)) (node (node (lf 120409073901723) (lf 14630469639) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 6107619411) (lf 16980484331)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 16712130775))) (node (node (node (lf 385031) (lf 3244315) (lf 385031) (lf 385031)) (lf 58827831861283) (lf 55531042086981) (lf 15504007363)) (node (node (lf 2080579607) (lf 1187973) (lf 2080579607) (lf 2080579607)) (lf 11215841098488869093392) (lf 5436448837) (lf 128108608659625)) (node (node (lf 10805813403) (lf 426001) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 121510599237781) (lf 1957999)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 4362592303) (lf 6241820749) (lf 1121531562716496056))))) (node (node (node (node (node (lf 286739) (lf 8389492796) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 68725718556749)) (node (node (lf 9961593105864873607174) (lf 3178789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361732267) (lf 125907840311491) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 425989) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702697) (lf 7315628109) (lf 15638241449)) (node (node (lf 12684894365) (lf 12886089792) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 118761551593620) (lf 7449927759))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 16643981384) (lf 2751782947) (lf 2751782947)) (lf 141300197744829) (lf 6376087639)) (node (node (lf 1187977) (lf 3277117) (lf 1187977) (lf 1187977)) (lf 7315234859) (lf 98530627489893313900199942) (lf 130307497681061)) (node (node (lf 252219172996694024) (lf 15435874309) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824099) (lf 6375989323) (lf 131407546245323)) (node (node (lf 10805829787) (lf 16644186232) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 122609976533143) (lf 16040927409))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 122610177982622)) (node (node (lf 10403111059) (lf 3162451) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 468418346611163204) (lf 495453140528185382)) (node (node (lf 1269787) (lf 1105972) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 1712209) (lf 68726792478821)) (node (node (lf 4362346525) (lf 11274715176) (lf 4362346525) (lf 4362346525)) (lf 33539064504349) (lf 1794139) (lf 1153052362061512880))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (lf 101716705222821) (lf 15235375299) (lf 7181492323)) (node (node (lf 86321931657363) (lf 3309935) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 3615787041520735256611) (lf 14362001460) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021037) (lf 999920078253801626) (lf 141303956299993)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 119859653066816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 139103053766869)) (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 1026932878448541828) (lf 55531981545509)) (node (node (lf 118208171532435) (lf 12885426181) (lf 118208171532435) (lf 118208171532435)) (lf 12953460909) (lf 15906480331) (lf 1925227)) (node (node (lf 14832607389) (lf 14228267092) (lf 14832607389) (lf 14832607389)) (lf 136351858360472) (lf 52232641470535) (lf 16040943823))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 125358553464916) (lf 6912548903) (lf 6912548903)) (lf 141300197744817) (lf 778327)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 16643981317) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834773) (lf 7449862223) (lf 130307900137643)) (node (node (lf 10671579287) (lf 10200973336) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 999917878962077846) (lf 17248919785))) (node (node (node (lf 684626317392527492) (lf 3227913) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2066251531580122365960) (lf 126459138850916) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4765294659) (lf 6376103969)) (node (node (lf 1220629) (lf 3342675) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 1663051) (lf 135805324288167)) (node (node (lf 102815008792731) (lf 12886007872) (lf 102815008792731) (lf 102815008792731)) (lf 34088618967062) (lf 12396576851988690042896) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 423388948615282762) (lf 679987))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (lf 8560081976655523119240) (lf 55530236715075) (lf 7181459491)) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226791) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 6241361947) (lf 16644104312) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 46734814781461) (lf 15906676941)) (node (node (lf 15235063971) (lf 15704342580) (lf 15235063971) (lf 15235063971)) (lf 864795044787617948) (lf 6241869909) (lf 141303956185305)))) (node (node (node (node (lf 1335431) (lf 140754468700348) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 139103053717709)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 1630279) (lf 486445941139456036)) (node (node (lf 963857191810515078) (lf 14227767301) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 14832738501) (lf 59930565173323)) (node (node (lf 4228128799) (lf 14630920282) (lf 4228128799) (lf 4228128799)) (lf 279256166205636634) (lf 51682885648406) (lf 131407411994831))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 138552693194836) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 6376087639)) (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 1035941177349128326) (lf 1062975421309026468)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986916) (lf 16040730831) (lf 129207851638955)) (node (node (lf 14966579351) (lf 116558433779736) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 136903762043093) (lf 15906513073))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 3837174995301750325256) (lf 128658296356966) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033746499) (lf 51683221176352)) (node (node (lf 46732801122323) (lf 3178861) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 12175328519692063703115) (lf 9076870068535266394310)) (node (node (lf 120409073885339) (lf 14228185172) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 6107603027) (lf 13429788191944845393964)) (node (node (lf 864779649611399312) (lf 126455112319016) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723839311901) (lf 423388398255423514) (lf 1859763))) (node (node (node (lf 385041) (lf 3293463) (lf 385041) (lf 385041)) (lf 1400875) (lf 46734412161093) (lf 15369789635)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 5167996997) (lf 66527500509225)) (node (node (lf 4093878293) (lf 10201735192) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 46734747664404) (lf 139104127590605)) (node (node (lf 12013887651) (lf 12482838586) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 68725718605909) (lf 1153058410315186392)))) (node (node (node (node (lf 1597603) (lf 7449862207) (lf 1597603) (lf 1597603)) (node (lf 1026913085091496068) (lf 14630469704) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 292768064398032928) (lf 1135028616763703452)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (lf 1417261) (lf 56630151028807) (lf 130307766132963)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 483379) (lf 1695823) (lf 495455339820105770)) (node (node (lf 6375596059) (lf 15436226662) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 135804653084887) (lf 17248936173))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 128657222615126) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197695649) (lf 6376054815)) (node (node (lf 3025491222364862709779) (lf 3342667) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12685025453) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 7969822190145161576596) (lf 10201653272) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 126454038577176) (lf 2214846489) (lf 2214846489)) (lf 35738222026797) (lf 136354006221012) (lf 1153052362330144976))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 138554169589866) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 6913040483)) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (lf 4058562945784431853606) (lf 129206375243971) (lf 9076870068535266164902)) (node (node (lf 120409073868947) (lf 14630838362) (lf 120409073868947) (lf 120409073868947)) (lf 8120639541) (lf 5839151171) (lf 15906726093)) (node (node (lf 3422855203) (lf 12482723892) (lf 3422855203) (lf 3422855203)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 16577781975))) (node (node (node (lf 647175) (lf 3277083) (lf 647175) (lf 647175)) (lf 10994520702001000833058) (lf 97926090784102505085681668) (lf 15504007331)) (node (node (lf 47830836387863) (lf 10200743941) (lf 47830836387863) (lf 47830836387863)) (lf 11215908654132681342992) (lf 6241787981) (lf 16712016103)) (node (node (lf 10537361557) (lf 1187892) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 119311307415701) (lf 7449960551)) (node (node (lf 24741763391523) (lf 125356808634426) (lf 24741763391523) (lf 24741763391523)) (lf 532543) (lf 8389369941) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fde37a898a97eb02b405587450f912fce4d58bf18e8e201a5f7c9ab17cf02b4055808d011620b43e4883d8f8a1bfc3cd46d583fa02ac053883d133e1b544d3870304ea1fcc1c18be7130d2fb62db898b08f6263a5f3c0ad01562dbc3e346d5907a267c0fe80ab014e022c03186d50e0209bc1128239053209d44d186870e020d5c05680ab01160224032806317ce261c20983ff069a208c18a831f0efa260c3e187c70ef620341d84be78e0219845f3869517d71bc44c54be990421df436b4be7815a02ac3a287470f9220c44d54be586ae0d445f1c31712fd20ee477883a950b0ffc4c3489b838e212654280868dab07f441e899f0156029c380826f04ea0d5c36a484588f6262a36ac9a3044a1a4c33080ad01562114424877d0f8e20c44c383ff16b22da41a683530c4a264c18a80f70fbe1b52424c71f0e3a20844118a730546077416a827f08a213dc319862b1136134c42488be908b268c34986610d0e23e405680ab013a019403189ab0ef6201440386050f86140c157877d00be1c7c4118a7310b2077416a827f108a22625f0c77b0f852f7e18b834e907b268c3308bd712fe0814106877f126e23e404e86c30d82262c24d849f1042208c16c81a5010e217c41e883b112e22f4006831d080a1f4413f856517bb1c9438f84fb09a52f6e3bf8b6c97b3036419c4bd78dce262a5eac77f13452f4e3bf86c297a30ef420e4bcf926e23e404e80f901fa2a725e6c37106320ef419b4bcb8c4a17925e4c85100bd2f1e1fb8822977f18943158bbe978b15545e1c0dd0ae92f063788bb4977f17844cb4837907220da5dec3f70776111a5ddc4a10b292ee61e98808976f037419c4bb588f61a525d9c823104a14bc31a88bb810e1e2c43288d311cd0fce47688ba87e30fcc03683f0961b20c45d88aef0ee62c325d8c817102a18645a64baf81920442577c3ed15dd2eb628a85110d612eae3ca823d0db12ea655284ea96fb12cc5be4ba78a2e12325d2c7df1747007c25886d70dba1e5411f44938a2e124a5d0c7950f8d2e6e5cb87770ef22e6a5cfc6730d692e765cb87750ee62e6e546807317330fb440b4b97902620541f58a8c972b0dcc023812897272e4451186f513ad2e4637386e913992a3630a8a8c971f14f429887c6971b16e42d94b8b8c4a2e1a55ac79515692e263708b878efa20825c2c48900412e0e1fc841c96070d7c5814b398312146c59c4b818622110a5bfc2f104e52df63c986d696f71d143584b7988ba160a5bbc40516512dd6495874712451b562da86d50fb12dce312865496e30b0c0394b6f8efa2db61ff882296432c8448d4b6b87f62ca25b4c3ff16512d8e5b18926914b23bc4524b6789421b025b2c6750fb12c164838b05125e0ddc5814b3d8a462cf258ac02b004e2c525b1cae71245219e043884910cd2c160808b0496c30f241cb4b5d8fae1cea582c91b16ba2c141ab87dd0ff21c2c1b38902960b0d8c5824b5f8f9e15da5aecb03120d2d6e3128b5987fe20925abc45d096d2d560af83b896a71dbc0394b518eb61f0a5a7c78710412d363b98b389697197c3604b498cbe1b125a3c78910452d162a087c696870bbc04d4b418dfe1fda59fc6330cb22cf6292882095b700a40138ada96771c2c3fc4b398eea01ca59bc7dd157d1b263bf86c890f323b443c4b3587761072599c1b908252cc6412852f10452cbe043814d10be2cb6477887a96570fdc594c62f10492c9e1fb8824964b0c442244b238c6e2092590c02b004e15542bb4b1f8786202258ec64109ce17aa58dc77900e52c663818b1787061fe258ac5ff0af12c4e3c38b118c662082587c62510412c3630b8812961716dc3fe4b098b6e1fea583c78910552c16419890e960700a40138b01862e0cea57fc3830e162b3a57ec62b10492bee32185b495f318944124af78622112a57ac77d0db12bce1de839495e313a42f54aed87062bb2577c3eb00e52bb61888272959f1f745674aeb8cce2ba63bf86c095cf197c01580290d312b962f9880895c7127c360489191d62242570c5950a5a208256fc31915bb00a4013833a95b70cec4834ad98df61fda56bc76310292b5625285950a5e1b02569c77d10552b463be8822959f20cc3fc48b791d622da566c6670fa12b2e0158025099214842664ac986320f2419b4ac7862e0d6c19d4ac588f61a62561c65f0d2d2b062ab87d0954b14345524abf8b6e16c255ec6b50d6614643b8807295771ad4359851909192aae2a08aaa95730a543a14ab784721c0c36e4ab58f26026a559c78d0e852ac63ef84630a7212d2557c7db0fb12ab633087470e392aae179809a955319fc0104aa789d20a540104aa58a1e204a551c3a50bc92a8614283b4953f19e43ec4a9d846208cc536ca6d00192a6e19b8a9983fa1ada54bc0cf06752a561d981b90bc92a4e0af85e4952304041a74a8f845e0d3253bc00d041a29da546c61300e52a2e1f4876895130c9c1948020950f1cec3a182c70a1e01ca542c85f1507017c41e8852906f20dc0064a818d0213a43a04a7f8e8629f63408683004129ee06f8a79801a29de02f883711da214253ac85d11da23023b4c76b0ed201ca539c405104529c61e9880694df138c2344a6d810e20ec477885e94d7217c0434a6988c2117c39c4a6784721b72532c35f06ca2782531c02f018605fc0b0808900e5) (q (ReplayFast.packedGroup 6 0x18403284bd0c3921ee64f833a897b30c44cd8ccd134e331425e8997107223f40328c3310f618ac4c987df0b5a12c42478587019e20843be8c7b0e0225ec4bf8c91062e315e105833a90f733344d38cc51866265c618899b126e02742f6855d0c4e31f4380897b1042315c2e785d10caa20942cb85290172066c0b482dd010e217c43188ef11ca25fc43d88850416052c5e681ca98fb33144cb862718f930ce66a8c33198933564cf8cc519aa265a66bc32b0fb133563158821199f02b4055877d0efe1f143ae89a2999b33146678ccc98d702b4055808b011a31ec63587c896831f6c5a04cd3815a02ac3be87c518f21d745eacbd5133d33364cb862b199a261c668c825181f02ac0548c0e999f33144178987199b0ffc57e8996999704f44bb4cc9815a02ac3a287470f861e344d14cc784721b62618cc31198b0184032862099871bec36c4cc18e8a2012657c63716b130c64cb8c31195d32f63158b58995f32f405680ab195d32fe5448296997b1df4655899699771db405680ab105a32e638287c8996f1bac4c54cab8c56208261fc6610d2d0d2e1a586c690c321840434c2f8df21ac225ec99700c2019430e8621195616e44c9898b0bda157431385950942267c61780ad015630fc37186f91336194c4108595097a1df43e287450eba1b5434e4cb58e0e25ea62bc0ad015602a42f68655104220940e4877d07ee261c4188c56996715742cb4cab8c5625dc2f68cb3106232aa659c977015a02ac05485ed18aa261c41088250efa0fdc62bcc570f8932c63bf8820995f1db43e24cad880a2092655cc55130d3286650899e995300740af8c22994f328c5444ca581ee0d3a651c4e915020ebc2f54ca18ce6266a64fc20b12f532761e4880899371ce43eb83b2992b08bc1a84b098fba2c2241ccc95107226ac31285ed192d3266044893b025a03040884c97815602a44128b5907ee261c6298446992b189464a89a7185b20cc6164c95811a022432485db0bb220e44d586250bda1f8c41a8c95085610dc045806310422094402877d080a1d144c183b3076a1f5c19387390531325641c89ab0c4a17b405580a9104a2024649c3f707761102648c35f12fd20e641c808d0112183c3244c8f862e0cda621c4971885322e0678c8a991b106432a4c8b88d6161a644cc5f0fb1321e1058ac29903119425b483998ca263c312806500c218742ec85db10721d7405680ab190232165c387c499071ccc1dc4c8198fa1d740458063101e1e8c39f873903f21f5c14b8c7f964e0eca63ecb8718f520e64d185ed126e23e404e8821104a1df416e87830efe267c63c89a70caa065c043885d1072214463d86e30df2266c4c5866117f211ec5628bc10af20ac40b8805e98f702b405587c710161f0a63cc0ad015620b437f87c698ef2e1c39c4c758e8a1a52639c0dd067531c611786c298df082c19b4c6d880a20aa635c75d0f3531a633d873898cf0fec4124c6580ca01843114c638eda1aca630c1370262033262fc01b003a1a1241ec6e310793176117897a98b715545dd4aa9927623f433e8aa898b3050c4bb4c579022111a62ac1c90ca9314e1dd880898a312844c54c4f811a02243254c4d8dee262a625c47b0ae531260808596988f1df43e14c3f815a02ac61f4c458aaa15ca621c77d0d8130fe5c387c697eb262c41e86e30dce1bd44cf897b187e0e0c5fa483d93461b54330883d0d2d310630785e0907b268c05680ab011a022c3a2877b0fde20f261fc7db0ff230ee4198bf596d2261a3bdc74717ea20b44d540f18daa268c06780f112ee1dec4c78c3b0b76264c4c58555187b11ec2bb4c3b934e268c36a80f112ee1dec4c786611873262c61bc6f115891dee067877b1356198405680ab0b7a16e42be89a7132625fc4c586f10d2e1d1431788210efa1dfc3e187c5133e1c04418897b130e0dec615c33f17e70eec40d477b8cc21d1c601898f0b7a309c4d340f18daa2fcc078877a985302b40558c1a97db15542ba4be7837e19623bdc9ab00ca018c343877b1346198434b866111f202b4055809d0dc61f0c3be8aad0e3e208434d8bf1100a114427b82a50b96149c0bd805f09a60fcc42840f198562f9c0788bed102d2fbe5f589a697db01940308bee81e3268c33086d502322f9c5f98c2b011a0224032806111fa205c2be80f1003a030c27685eb0c9630a44d38bed0d3530d61fd88229867265c618c62b185f20c4616cb59130d30ae614882d134d30a65f986d513461984613cbeb0d2d309627685e097e72f9c08c89a3011a019403088fd0e8a1d1c4d58bf31062261c0e4881b0bda15f430e865501e2189400e80c3184713b42f54c2187f62bf25f9cbe70e8a268c3a3881513552fbe2be861c97cf2f9c4d383bb019e1b544bf8377067d2f9e36a89a30cc22f9c4c98bed0d362fbc4d14be787762fcc610874517cd30861dd8bf3105a1b544d18661183a1b8c34b4c1f89422ba260ec0ad015630643e34c1b8f8630663be8c178c5e208260ac31718270ffc1a64c11820225da607c3f7080a111c1f289828dab1b544bd8c0d841625fa605c5ed0b1109261a682490835302623c8694980f157c41b4bf397e6268a602c3ff0839300e2ff8804980317b440d4bff8e8a206a5fec22f0d892fee2ac855b14f12e0e0e48b8297f319843a4847d0d292fbe3a2874717dd) (ReplayFast.packedGroup 6 0x18ac62a4d1980de01c41f74d178dca1b1268aca030786285255dcabb1a2700cc35a4d118a2a154a687c65f1769343618f83f90699342e23d8a1e9a13085c3594b4380862d0a683c02f0066161a682c5571895340e38286b89a030afc1f74cff8b6e161267ec5130f8933ee00e801f19ad33e632f866114ad33de0c085e899eb23b442e4cf388be13b2678c02f03162d32677c02f00661622676cceb1356266c368809d11f217b43178809100a194c32a8c17165205cc15987470ea22cf416e805f0f162144470c8ed11c133ae4cd86d1097a183c4c785550bda21142b94c9786320cda41ec4bd192e183c4c786d1107a267c3178ce798b6262a64bc5ed192e1b42670c77f182d325e64b89aa99bb268c65fc7471009325e5b48987106618bc64b4bd797ae267a652c22f0d8d3196080859897c71f243e3875b0f3520f637f883d0cf612f43ed86d110721f645f1867b0b1a24ec04684b5183b1e3436b4be38cf613a42f58cd9075e2aca5a8c0ad01561e345a84a7d875e1f6241ec6ff107a1f6c3688c3b0fed20f641e86d118763074368483d8df620f44cd46d19072022449d899314fa269c3ee8be30b761b442da8c65175e1f62632c8391326319453e89a70fba1b442da80f717c616ec4bb8ce112fe0c5c1ae834e9903072420e46d1932629f44d38c650fba24ec0468c8108ca1b42640ca7d134e319425e89930fba20e447e893b0fb232042f58cd907560ebc54483a50962267c652875d1501329653e89a718ca02ac05489a30efe20b42238ce89903264c6328a7d134e1f7449d808d08c61b4636884b698471df45394be394fa269c632882d107212f44c98a7d134e1f74632860f131e16c4611898707fe1fec1ab80f717c5308e044893b011a019441787fb12fe0e141c1897702222ebc4bd80dd18461f6433a899b158f082c5634c6598ca29f44d3899300c201942db862298cb26ac2f68c6512fe32046528c9d130532962f684bd14fa269c41c89930fba16c42d680ab015223f449d8a8908c611742f58587074a0eac64c84411772261a640c4bd14fa269c41c89930fba16c42d6893b011a329408587d915523202653c833168132964bf83170fba16c407b8089127625dc088835d018e0d3c046806507ee10144c18ca907721f645d9c7370bd52a9e3e7857494fb264c53e89ab0bda2a9c05680ab01522014404874507761f143be8cdd10452e1605680ab0e8a1f143e4878d0df232944d14aa7935601840328c91154e188c2f6880517662e144c14bb38e8a1aec49b80ad01560274202831f14e60d343be82db0f862ecc37c8ca58e8e266a5c2c7450fbe12f4045806311fa24ec5c2899b0e8e33244d187a30cf632fa63dc3f719492e1647e893b0ce61be43ec86b109122a22553c9ab097a20e403088fd127601942f6899f154e0fdc1ff8405130e260c3118cb7100a20243a283bb170a339c4cd8ceb18f6197433387d9194e268a675c08b00c623f449d877d0efe268c33a8cbe99cf0acc1dd840513060ffc4c3840b081a0fdc49b809d11f2197c3a88c7b0f0e207c043885f11de214c02f8cdf82e6195263dc0ab0152110436186c1045e125c4bd85b5070230ca5c2c745097a267c05580a70116018c47e893b0fa61f541d983b10bba057c5c2899b0cbe1d1c4d18739052a1df43d182450d8608bc4bd822104dd2e164cf808b11fa24ec0468c7b0f361e8c14a8b850d6131ee05680ab0f861ce438389a312f631ae333877f18e12a9e63580f7135601840328c7b0c461f4c4cf84bd107224ec04685ed100a208c3a2877d0efe268c39c873b0bba13a4553857d096e16ba553c7d511fa24ec0668aa7199f260c64e897e98f7267c4d584bd1072022c03188fd127602342f685b5096e119440288230e8a1df43bf8cbf134531ae6488be294fb264c25e808b0112183c4c78a7d0fa61f543ef899f192231ac4c3841307fe2f6c4d1875d18f6203c6678be397c60d3a667c4bd126e027447c88230efa1e1c39c873b0bba09dc1d98983063e0e74412834d033e02e435e8a9d0ab21f4263dcc6b130e0ffc63d4c6b9062303c63d4a7d897a264c41c8c6b0b5a16d407b8cdf14fa324435d8937013a0234032882306a60d3c3be82db044a0c7c5d986e113061c3c6548aa894fb12f441c8c6b0b5a16d407b8cdf0116022403188fd1276267c63d880f101620c44c3841306ca2f6c411834f13461df418f8cbf130629f40858c3298f7267c667882298d71b4425e88390116023463d877d0f361d746738c6b106233a65b6898699cf267c24b893b011a1b8c360865d14e61f6425b8ca3130531ee4cf8497097a31ec3718ce710161db46678b4b1335339e4cf80ad0156022c03188fd127602343e28831130e2f6c4d18cbf0d0212da65fc7d90e721cec27481f7197d1b4625e88390116018c47e893b011a019425886d10fb22a2466c85eb09da1d743c6873b03ee0a5a368c6cb0da231ea672c0f70b69308e00e80c71845338e39b83b899c31f5c25e808b00c623f449d83f7080a0ffc4c1898707ca0ecc1d8815f03f229f414c4cdf87ee02ac054840507fe260c4c383e5088204c46194cdd87ee111c5424cdb880a0d3a66cc08900c233560658160999b03742bc4cc58efa1cea64fc47b0af131f61c0844098b30d5c1b58c589867022449d8111175e30c606383b2897b))) (q (q (ReplayFast.packedGroup 6 0x1b8c4ab898f1232214c42f8a350de228bc3c98ab50ce634c44f283171ae60eec1f183e1066e2d4c03981fd0f92144435c4d73931e246422381cd16a61f245d685529ad717142d8485f90a6286c69e8d6a90a7286c69e8a31151235144ab898d122e25544c7878d156a20c45198193146e208c410840b0c66021c42f88ef10a627946c58d8f1ae534f642886e3131e246437586e7146a28bc1888383106634f422187d307c60f840398b53175a1f226d4c40b10452a266a288510dc6263c5448a1b1b5228c46d08a350de228bc18887c10ce61f1c6bd8d111b571f7c5be4da990a21b8c4c789190dd61b9c51a8a2f06221f041c18b5307c6110a6bdcc1714552a266a288510dc6255c4c78919106628d450d86f10dd628bc51886731042305c312862b145628b43ef8b7d0db21b5c544823b047212c421e809b004205746bd4a8992ae263c48c8821182e18ac5158a2d0fbe2df436c86d7047612c404d8a8902ba0eca6d3c7df0fb1369610d86b29a8b0c446a24d8182fa11126a2cd450efa2144371898f123236041f183e10a2a01ca6d0c7db163136066a2877d10a21b8c4c789190886111c1c18a3514361bc451785150f821f1c3b68b530e8a28dc0c4817d0aa614c440285f30bd228b26a2c77d10a21b8c4c78919062220cc51a8d8107760f8c1f089e51a6201cc18b8a1b0de228bc5a987c30a2235126c0c831146e20cc51a83110efa2144371898d122e25544c78a1b0dd61bc45188a2f0ce636041ab89e5062e361c6c48da31b4228ca6d1cd8f0f06021c42f88ef10a635cc6c54da18eb61ce43e185310a12154a6c0c851106628d450d86eb106228dc188898d122e255422081bd13ca0c5c1af8d8f1b0e2cfc6c4808710be219447788d310a6239c6c5878b1ae71d3c3a6805e9a4b1d9439c850b0d6122b60d983b290bb157451548519a4a263c48c83111b4222b41888d73146a286c6c08381136e27941ab885d182e214451548ad862234944c78919115a368651b83e5088e2ce640a8b39102d22b61888d73146a286c6c08381136e27941ab88ad0776217440348ad862227946928d73146a286c22381bd1159367e3af876100e536763b488149b370a341d84d9782f220226c9c4b30a8936066b98a351a4a286c4c6891712aa263c48c8311088611241dd83e507c60f840de89e5146e01cc18b835f115a0cdc40384f30562361c6c78823167e360267accf5010d364615d82989a4b35cc51a8a1b082e263448b8955062220c451b8d9306ae0e044db89e51b1e21746c58851145618bc692485d9b1e0c5c6c38247131a245c4aa885d104620842058633010e217c4778853111236446cb880907b2017c28085050cb6133408f812106a20cec0ed821090bb0c5c6c388ad10ba18cc292852d0ca6132c40181210671217618b8d890efa1d146c7898d122e2554043885f10ca23bc469885311ce36446cb8a2f10121c1c1ec87c300be151c282874d0ca6131c3c5881f0d7e0d32428cd87131a245c4aa8d8b10a223b442e8d9b104620842058633010d366e48b898d1b162144476885d100a0c5c6c389550efa22b46c48651010e1e1c29687831462132c51987010fbe19ec08f8d4f0db1364e6b98a35106228dc6c38311131a245c4aa8d93104620842058633010e217c477885313ca0c5c1af8d8f1b16365c40483d900be0eec28084411b3306f432d4d978c06200c02f8d9585620cda6c9cd73146a20c451b8a1b1b0e0c4420b898d122e25544f2831706be36246c788ad037a11041dd880710120ce419b86030ca20ac402f885110ae23b4472885d110a021c0e5852d0242132a456cd8f062e0d7c6c4877d1b0e091c4c6891712aa2cfc043885f10ba23bc4768853115a212c6c587451b2228bc38387c30a8e196432d881f0c06200c241834f0672047402444838996133422784829b231d443a9805e9b1f18146c6c3db1011362e403880507b60f64301805e9b130b7416d834c9b0f10346c2c6351049360e06c83db0671360620588489a8b351435c4d7f82f20ce26bec1eb076135ee08781ba90b3017c46988589af318dc2ae85949aef1f2c34a4d758be628b26b9c98f12320e0c57f88330e160c4422183e307c201cc1888a2b183214563e085150f8d35c60d684489adf0c5c080835d06a12cee4198b3a9adb1f742dd87fa9ad72c64518483b907600325aecb5d076135a602f847f10aa22be47588ae9acf0b3c166834c9acb0a4c1d84d638776358606783389abf0f9440a4d5b8efa207c6ad4d5d818605fc0794d5b8b36125c36d4d5983d608826abc1f303e20ec26aac7d70cea19e414c83b09aa72e1c36c4d518be620126a7c22506a135361da83270531352e118866b0d8535263158cb094eb153c53a80869a8f0a541d84d4583fa0cda6a1c7dd0ff930c61948c309a83069c0be81d29a7f06f432c4d359a6a1b0269ec7090ff134ee1dd88069a7313942344d378aba28b269ac7cb0b3134ce1dc83b103022a1a698c35f13c92d4e3b88b52916723b44594d2f8d2e1a74331847e9a5b0c7c20283969a57183c40b8d298bca17841638181154a01ca55fc1b503722afa693c4a10b35349642b88e5110a2144476885d104a208416e840d010e2cfc29681cb1a4704042cd4cdf8c0a337c4044d21881a18fc4124d1f896a14cc2a087c29a3b186430b80729a37) (ReplayFast.packedGroup 6 0x16f470b4e2990da2152713c5071791389605280a10cb1388e70a86190c2e38863b48aef1029387e1fb8e189c3b265c00c8015002e233a70dc91f12ba26544e98a4b04160dd47074e199bfa209270bc3850ff53816702814a9c2b204c40b83ed0ed1384e43988609c23072c42388849c1f0c643e8833b192e198c33280df01ae0f1441b8bc91c1b17f4705c47d0ae5382632f87d09c0f37f46564e05965a29aa701c655167e17f44244e019c020dec1b889c69c03272c1ba89e09bff0da41af89c692cf0ef44b34dfd8c5618bc51c4dfb863e0d326fcc2870e7d37de2c3845d0b6537d62f98a4a9be7375c23285b29be30a546994def86d60da44d64ded86fe011c12c4deb811a02243244de9835a074a6f3cb5300e6122c35b4de585da0bc40fd4de3847a1b826f0ccad1409377e14a8d9f0e7537766cf87389bb7026429d874312c60a5a6ecc06b00ce18846774dd7808a01042d94dd5836e04526e9ccad14052f4e3338bd29b9332b46e44dd1836605826e7c0f11335373667c8dcb8e8e1a526e4cb5913e9371e33086949a2700c46894dc594020c7c20283948c8f025432546458c8e025c3224dc38126023c3254dc18f461ebc39c4dbf8d021f626dec67d0dad014605380509b770d841b189ac9b7324c44d380729b6f007c0fb84eb0e8536d66d986210b0536ce2c3818d0b0525ce41c860d12e535ee15a873a9ab3011402186e08b2316441a84ba58d6e256e0f5895a974719d439d86b303ee256a55bc20b159125ce2ec861112c601ca4b7c4e909c217644b5c48f0b05259e18c836d18dd258e39c82bb0e85257e0e483790841256e15b821c92af0c7c1fc8361151d254e1048ac2929f20c46bd494b8cfa2e924a1c67d1745008648e8020927f24644a1493b922224fa49ac935127524e6498893891e724b447948ef922a23ba476c90911d923ae48088ea91cb24a447248d9924a236246ac90511a9234e48688d2919f248446749478fb62ada04dc8fd0135233647e88cc919723ec465403f805a00fa01ac8f5006922a601188a891ef00c46ac4051805a0142027c02d009d012e04f804a8093027c024404d813e0132025c0370095012601b8048809b00dc026409b91ee026a00cc0190135005e00b809a802b005404d402192b600824a1c957004124fe4a78020927725cc010493992de0082479c96b004123be4a9802091db251c01048eb927e0082472c967004123664b1802091ab250c01048d392960082467c95f0041233649d8020919724e4010409181220082047c08f0041011602280208087010c010403f807e008201ac035004122a647980208127024c01040418082008202fc8a900bd0036454800c810f234c043484391a6210a43bc8d310ed215e4728856908f2394423484191ca210242dc8eb10b520fe475883e911723ac445487391d621ca436c8eb10d9213e475884e918f23bc46348c991de236245ec8ef1179225e4778896911323bc444486b91de21aa432c8ed10c9225647688948ce323543384567919a159a463c8c90acd2196463856690c7233c2b3485b9196159a043c865010d215e431808680bf216c02f485590aa017a423c85700bd0036423800c9087210c00648419082003241fc83f00192ae63418ab89b6319845604d0f8dce343a5d2c01917492e8e00c8ba2956301145584a9d80762a7259cc0a91671347e0228d1e9913032c6444b9d90622e7268bc65f1a2d349633a8d248d93199c3644b178e122c5a643c6e9190d2eae33f8baa820f00e408342ff81460bfa559c67b15650bf605182fc839702840e540e3804e038a072c02701c9084e0148212841f00a410742118052084211ac03b0469129e01e84a6895700f425544a9807a12a2240c02b090111fe015847e956f19fc55b404b804a012a024c0250091153e052854e809b009402640e1804e03826acc2b71ab12afe3ee8abe9b5f20bc6af4d11815a34425a8c6f916a12d5e0228b56974f00cc5d344938066124a5d7c041175d12d602284b48973011425c44bb808a12ea25bc045096d1246019849080a300fc0284553815a154a077c02f01dd03ce01780f2862702ac18941d78152075a027c03f009d074e05481d29557011455541118082044208ac0410229044e02081128487010c121423f808608fa08bc041022d1236019848c81eb00bc07a42238062088a0eac0a903a909060218240848b010c122448f8066123a24ac033092908860188220843f00c410f421d806208726a0c0a91a8135760178d5c99e7142c6794b7d8e121ff258cc1c906de107253fc18f0c46217e03883f490a329fc42f8a310fbe28ac595885090bf217c4284ab589ce178253fc85112ae263c207841101360fdc48c8b7d14fe0c4455a87010f8e14cc29a86df0dae08e433e8b1900422ca451585b50b5a042c2e24dad89661b826c5c75d102935ee1f28b39089535ce27387389a8b07442254d3d8a8614d43e345378f8214dc3e44b7d90a20fdc4118851106228dc53f8701131e255c208840f01360fdc69e8b7d151134f64c6891712aa19ec51987851b0e368c4f24a89965228aa53fc8511462217e4ab898f081e104404d83f71232208c59488250efa1dfc515862b146628b42738b1d075a057c53f485386ba2a42428c311143634f45188d4510a21f7c6bd4851943634f45188a8910a2)) (q (ReplayFast.packedGroup 6 0x284276dced919a62e7276cc76d12493b5e3308a3e9dab037464f4ed3972a23ba768c91d1ada2402767c9bd147635b61c28d6c9d9b1854765c91116993b2638287f89d8325ec4828ec10c4a18bc4e88d29151a1854309839114e61df440f8ebf13960ef47638b1913593b1e3ee85bb0b6216b4086810b02c217ac29c846309da375c762c7691d871a0c145873a9d833a0c75fc90512f62e7275ec5550b2d3ade0e0841c99a30c641e3876b81be0ce2125c92119a21dac1254e6780320054021424b94c22774656811d9cce27745308eb70c5e18cc31a83751d4a0c64539881f023a0f1c19c816b072d04763be8a4313ba29841ba8933135225c4125833b069e0d346c480b1044a08bc5358a5b10d62a0c33987df0dc2038c5148497023a3af2125c77d13ba29841ba8933135225c41a68d89044a08bc1258a6b14b62a0c33987df0dc228a424b8ebd8a9a132a75dc12104ad393e75d866d1c9d3aee38f84fb0e493ade319863513ba29841ba8ea5126626a44b8831914aa082c3798eb9078e29cc7178e8b1b1222ea72cc6b50d6207a472c4d2b8ce61d6c6954eb38cea1d9c35b4eaf808e1332755c6731a571be4359476b9a561dac51a4e8b8416197c64387891d1538be33087851c5d1dae4e7837512aa263448c898f1d56189431a86331a522a347588a0b07d62e6c40a8a2f0e8a1dac10586f31d5d3ac618c83fb077a3aca695c60f19de3ac4695837506da269c5ce8a169a573ac4307881710260b1c1dd8cef07223adc3128d2b0bca1784032808d14c63ae42c4899b0ec633ca75bceb10c1e205c1dd8813072220941fd8eb71d721db43078cef13362e7275cc20b192d36e63a2846b0a321a743798db89d6f183c40b8813058e33bc4c383ef1a5206040c585e90b1214ec3ae8cf29d6b082c34e4eb18c1e33bc4bd8d290c4a20941fd8b9d139533464908cd1146e277465686250c5e290c59b80f706b60c6466d4cd199a23ac2597c2d7165d3ace19c839708362c6420e80b302d20be4071886d10c13ac64c789191d5618943178a2b1a522a3430a8613169a1f7448c898f102a0eec57782bf14160fec58c8823136e1df42dd87c51c6216b2694c8171a52204a757cc3f14653aae48c898f18ce2e745054e219c2a184c30a8e2099a30e44307881710260b1c67b80651d5633fc6688a63179533de307881710260b1c6778d2b19ee1d8c3bb80730302062c2f485891d5b14ec6794eab8c1e205c40982c7072201844c983ef181e2ca267bc60f102e204c1638cef1a5633dc0c58073154a17a40618dd099ef0b1c3078cef0b121464247807308be33da668c2c719de16dc67f8583031614641f78cd100e524864908e849d531bdc4f14ea388f6278a744c6690cd629b2727c66f107629ac2038e1b8f0a208a703c20b1c1d248618c89211c0e3a047448cad0c5618d43198a2d123e25744ca8a4d1c3629147278a6b10c233d44408ea30fa23a947538bc30ae615d422a80df01ae2a0c41f84fd03c2196c5e681ca9d4f18042fe8a829d4b0dd472bc3191cad3a8e516899512ba247c1ba83190ab2156c41f8201179a0cec64b80df01ba15b41e281cb1506196c2a68a1e9c370dd43f1831904161bcc70d8ea186763a6e3e5856f0d313a2673f8cad0c5618d43198a2d123e25744ca8a4b1d1229147278a6b19ea39444dd8e9b178603741b986010bfa2f241e28207067d3a6e31585590ab63a6a728c7dd0b76394274dc95d123e20ec10083191d35393e20388230efa1e147278a489d3f08041038bfa9d131f7431583191d3a26ec2dd87fb070a3a2274ec20b1d370dcc6394e998bde3a5e2ab8bc29d2b15642ad88369d2717f47314e918dea2b12747c5571d1b17bc625492192423a1673e89e89cd3319c4f04ba98aca20fa490cba91cd224847424e8b8d3229ac2828a82932f1d5c02f88de9243248473e8a44924332b43158921132e29345248e231d13259c5074e87889e12aa742ce6913ba25ec48289d313b218ac7118e8398ce272a734ce691d0339f44e94e69975239a47034e7f949a39f63158cac9cd30c647348cad0c5629145258661041616dc3ee8e7b0ff61b8c1ab8c8a9cf716dc3ee87f69cf326744b288489cd30c642b4858d06ea32b43158a45123e2654330820b0de61f4434b8699066e0cec05b87490e96114c1e38865179139761058c8a9ca71bdc5104c8b8d32322c19d4ba9995a394c703862b13d229345258921132e2ea45248e77148e19cc3b686f91cba1acc7348a0e9cef1dfc5394e758cda39ce2b187d09ce3072c32d4e6f845a08a45364e6d837e33d44554e6b8b72160a734c1fd1799399e37b8a289ccb17c4731c54d0ca539860de84469cbf07f435c4e5d8ce6344c3b68dab0d622eb424587c915de0c3c68e881c9cb71ad43588e59858a08725d6cbad0aa5395e1e28e55840e0cda729ce070b6e1f74728c7050fed2ea63b18ba91a3a204a5d4c7790cea205416182b90d6e1cec3a084890a7a2ea2727c6750ec61ce44098815154a3922726ca31196228ca725c4051bf539260c7861c9c8f007c0f48aba9c8b03742f785749c870be44244e418e0a1aca71fc3850ffd38f61ad8a8e9c77150425a4e398ce61bec3ed86d69c6f12242344e358aa61f22719c6730d6138c629985529c5f1a5c5358749150538b62048407109138ae37f87f89c2f) (ReplayFast.packedGroup 6 0x3cc600b893895132a2478a8e57904a32742f68319079218bc56e8e571322358467f4e579b1e0c6472b8039069d3c562e38c9d0bda3c547878b03125d2a267968f2f06da0dcc50589b71ada2a22797cd8f104a25544c689171caf18cc31a8c9d0c06395c5418a6b10460c641e482d7072938a671480e29e5b263448b85c7146a0dd4787c319079232746c78397104a180c31a8f0e9cc7180c7314f2b816215842cb4f1f95063c7c5354f298efe2962793c0cf0b093c964418a6b03963c8e2a586589e4316dc2de89b89e3f18cc4908b3d0c06384432c4f1d8e320a02582c027004a2c140924f1b89c2154a78cc5090aa53c5e59e86569e2b0c641e489a5131a027c0528339019e162423589890dee1332789cc9d0c06363c203840906320f2464b8e571e1e08045418859073629ac44c86330502368c4104f118912160a787c3191cae0ce442380b31e1b21fc0a64f0b800e002c2b34f09832e1952783c0db1e0b17fc64e4f038e360a0277dc63d0b2d2b8631e8ae09d9b14b42ca4ecb8c7a2d3a763c7530ea229e2490c6331d95092667a8efb14d5036e1c88921049225fc4f980db19ee279206dc9f3138e036c4f884051d8e3b341b089e09d8f3b1c4124eff8cc227ba763c97f1212189431789e71a522a3476689e11d8e26bc0e48775166a2052763c97f121234a454686150c260e446118ec69dc714dc2a94671902e20543bc8a8c81b727cc4be8945120e271c1c880db1dc61bcc41188250a5e18d477f8e010ce2080c10480d51e030b6c6fd40d599ea29ac7538ef70aea15cc23e84751792035441d467192fa2514703808711ce19c44f14eff9d9a27ca77ec47b09913b8e4bf890913d62e6c41188250efa189477188151026346454682b9057e1f043e286f90aa627b4298877f0e7e27ba06dc9f307f63b344f040d399ea29ac75380d31dee15d2069c0db01a63bee5e4847110753b364bf89091739383e33286631075092e3178ebc84932484125824913ba383c76689c49df33a9c5e18ef78ab2156c41d4eef8cea1aca776c6731c7212c455d4edb99ea29ac430883f17923a9c2384ecd81ba0dcc4d489710632171c19d84051dcd39460f882969c1f27741ad89dd0b8e383c5308ecd14320fec4b38a551ca22ca45214ecd8b8e27747078a611ada3afe5bb8a429c1f26a44b88e0f14320fec727cee71799383e49989a9082e25c408c8e03080a093a701ce5719a208047738ecd0812101c40f884e8493092c124892099a70ef458c4b9785f62f22124ccd304922e5c6ff89da972f0924669837506da0e4e1c98a168ce31bd456286610cbe1e2a1c9c9a712622e72124ccd30632171c12484171d7e19c45cb8add19a2395c64b833b0776035c06e8e0f1dda3bbc1278409080e0e4c42786330c5e207c67a8a6b11022f2475381cb1c9e196c2a68a2115ae24b45cd86d1102d213e76d81cb1c05093e18c833b01ba035c72b8cd115ba208c41286350c66213c7608cf514d6212c440889d17922cb475381cb029a196c1ce854d03c6012c17f824e909f0b4416b82db049e0e74128814d0dee21f4427804a9c1f0c6456e86f31dea383c01b803b04a93bd604f80a304b12e5e3388b969de7051c2f24ee988f61bd42b987cb15892e5e18c8b970675381e16882db04a12e5e77489a512da269c498892f172e381a778c2d7109119c620b83190b8e00a41058201040e33447768eef1d9a3b9c40f8409080e380c76d81cb01ba3b0459e8b4f0f06194c2fe8e9f10b211563e8857708aa19c2777c8f5126e2e6c4b04ee7904a18cc31a882319a2080401483191dce081c100820b00520c642fe8ea71d3e216453587d10f0a1e2416b867108aa0e5419a85769ddb23ec04e8b9b13313b9e7708ee70ab215cc775c4550fa13b9e420883f10fe21840a68ee69dd324c44d38b9b14a52e5e3e5856f0d361d145cb4ee785ae0e72772c5750af23a5423e8bc8903320642f283bb028e0e5a766ccd11042208c31a8633080e3b0667a886114d62f2475384711dc220fa124ccd30b8e3b0476686250c6a18cc1248a17130e26144a6890f1dca207c7078ee31dcd383e18c820b0de63a847074ee799a20c6440a8813077617b41cb83951dc22cba772ce5719a2243c4a689850632208c2038cf510c229ac4408bc91d4e11c4770883f04020cec06e81cb0cb615345044ee18ab6035c2ba44718ab211c42b94249877a325c76083fb06320ef41244edf86320ce406b896d134a384e1a78d891c26041a766c319104a102420383fb130e26144a6890f19a2395c7018edb0396037476f83391d9a0eec40b4edb9102220c67a8ea71d972cf43294ec18632171c4bc894113960fec1de8823104a18d43198cd106720e5c1ca80d7165d334e760835b1d8229cc76d8ecb195a18bc6698319173a24746b68c7312013b2e7608a731db60e447728cad0c4a18bc40f8ee71d963b8440b4ecb9dc61d1430a8ecb077a2c646438b4d123a240449485bb16813b9e40a8ee18776325a76dc1fd04163b8476d881510260fac41e8a8d0066340c4924ee184160e4465686251dca3b8c7704ee580c2018c41e83ef102d3b8e76c8d290c2a2d32770c391102a204c68c861507de18bc3128815057e204c30a883d0776082c3be831907220ce406e8ee10e0a1f02770c06914763b1c4de4edf902a0eec5db4edd8e0a)))) (q (q (ReplayFast.packedGroup 6 0x3a1616b8e2f1d0a011c37b83770c5e18cc31a8a6b10c2021c54188b71142153417f84cb099a095c227822f095538be4188a08965f08bc6fd484f8c1e33bc2c185850bca1784067817f0186058422f850b0672025c04483bb09da1da440d47798c5e18cc31a807d06321de44b889a913ba0dd42028a731b12384c1a7834d010e02ec05c822f11ce1f441ce871b0f151de659786330c6a18ac2b480db0ef225744ca8f1b13a51de62f6862f0c4a0c641c885e50bc2051c7178375109e25d44c885b90b061614696850b019e298c1dd833b1036082c3bc89989c5f18942f281470bc233bc317839112f627444d685b90b061614696845f0a1603b407483bb02c2206c04b876909d9213e18c83751c5e0dd479f8adf1d4a18942f685e5028e18cc31a856906323ac42028823072e0eec4274f3f86323d02597c6330c6a18ac2b480db1c062cbc4ae89d3149a3c6e1ba8e4f9d62393a597c62f0c4a0c6459789dd138a290c1ba85b9080a37ec1a7822f01ee296c3ef85b0965f380c312860f0bca17840a38cef0c5e2cbc4bd89d1135a16e42c285831a5a03b428583bb00e63a7e3ba881a965f0c641ba8b2f1c5f00e401d8350965f0dd456f8ea50c6618d42b483191d621014411839707760f1c427c81b10621db43ae8a11142a0d5610586f31c5d093e18c8339072e0e5406b819f165d01f606d835500fa20941fd824f13ba115641889ca849f20941fd824f109e3a6478d8a4b0c0217f422a424f904a0fec127884f9d5e28da127c82507f63cfc712884e80fb18ac4ae899513a629345168a4b00fa093c1fd8e4f9062283a1aac0db1c9e0d546564a898ec6206a22ac0dd06e62094203840910420c647528adf0676389410582011512216403f8b4f0f063a7c22a4f41878e35fa1aac5ed063218941aa89cf0bca051c4a0890312f218cc31a840510463b7e1ce8397054a0b5c7538a6a86ab18cc31a835506e63d0476f4f438a0e2a0a7a0c3730c9e03747a0809f02513d062e38f4286ab18cc31a8f410c9e171c1aa80a3134a26a41ba8405083e20c44c24f45892e132a1aac62f0c6618d41aa4e4f81b632b418c86350c6618bc7278979120625044ed89cf1bfe10145398ee11c2637ec6c480dd178629ac19d81db1ded393e31986351c9e0dcc7a28edf946e26344aa8ede9e8b171c7018f4380fa29842028ee680fb18cc31a8a89080e01f2727c6330c6a393c7a0ca37131a255451a83751dbf3ac4757c8311415393e701862f0c6618d42e3835586aa2984202835b14e63b7c1de8eae86ab0c64202824f007200ec1aa424f86ea2b7c727824e9e3720941fd840708123c6c79fceaf14c13cf6100833a9e37380c4908a8897b30c641e38bd89dcf334c757c831142d01f606e83730c6618d418c8a8900fa3b9c19d4a8981ba0dcc18c8ea515be0cec10080d3007200dc092484f904a0fec203840906ea3a945448adf109e25c4742c8311299380e05280a10cb5093e1ba8e03049d2a261ba8cd081b72a2406d8e849d030f2c40382a707292e8e204840714d50c962a5849d0995036e54480db1d0227941928ba31d5e32b2780cb3d0a5a132a757c5ed0c4a18bc32789e70fba16dc59b8cff0ff603dc0678357025a048c4d749538ea6254a66dc31f19b52e8e5d18cac864b2a244f880db1e020c946564399904a101c2048809100a194c49083cb0a022122192c9c70b8e25f44a289070c6a18cc75786030c0a3cf44118ea914d62cb454183cb100e0a9c1ca8399064a0532754c37f1d523c6a79ec97d128a241c2038a6b15060f2c40382ad05623aa46f689e29d5f18cc31a89c706fe25f44a28907101220141e583cd1d5210144118f1b14d62a0c28085051d5e278a78dc2d105b6095c02389e29e0326bc4f88e8113ca32b44e386250c5e279c2dc8dff063e10141a78dfb01ee08bc2d887df13d93a0674289c71d020d9c74089c71e020d844f08405135e27c45948d6d13cd3c066ff8e81880a3a044124ebb92fe005400c801711d93a064e38e8113e217fc5d1c809079a0f2c4028405104618bc4f387dd0c6618d43a2897d128a241c3be8ebb14d62a0c3a8874d13d627bc382867517461f6275dc77d0f121e144f689ef0cf61bfc78d4e818bfe25f44a289071012201458f892107760f2c1e6874513c23a045948823104a279c3be86351e023cf475d87890f0a27b44f7867b0df23c6e39c87bf1b563c6a75dc5ff14d633d404380d315062274473800700161d34280850505fe1e2c32d85790dda39bc75d4f3d92fa251448389eb1e7a278a780c5ff100a248440483bb07960f3458f89e11d02209431a882312fa25144838f011ce3248467a8f1f110214047384f3d9dd211ec3a8820317f615ca740c7450bfe25f44a2890707220fdc204840714d62a0c23887510e9a140428289eb13de194c32d85730cea207c0de87cb0ab63bdc22381d9061e0c2414b873b0f1a27b43768e6f0d852a265448e8106b63cea6bac5ff1ae93cee5448e811512036c2028afd1e1f247c4ca8f0e9e2726544ae891f1e253cde0cd80b902993cd60d08197024d3c1e32f86e90d312a2678380db080a2a244e78f351e6e209279cc01711a93cde1ab862f13a237fc58489da9e6b209431986351b1e250448189791de30f2464e88070c060c6464b839510460ac47784a8986b62a22799c0b301c5) (q (ReplayFast.packedGroup 6 0x1f5c0098011001e1b641128d6f11d93fb67f686ff124a004c007801111ca245431788fb11ea008c5a78cdf0caa398c4028821104a06fc3a982dd10913fbe36280ff1cdd3fb63eb803300621c1435a4feb88f623ba7f4c0130022003c3858c6f11a93f8e23e8a7988ea29e27efcfe31fbd3f965b4891c9fc720cc6778919001e00440098fe3126a3f941dd8fe78bfe20227f2c0130022003c476891d0bfe0044007832b178a24041c28fe5022e06a420884449fcb18bc2ff802f005a0e1409d81bd0ca93f8e7ef882f1fc33f6440b4fdf923a3f765b489109fb714ec2f44fd98022003c1f2832a9faf16dc6834fd5835a075261fc62f1b911d9e1068c3e8ecb1d9c3b280729fa708bc3348351020620fa7e8c4a118c9128e25184a514d92dc640a88130d66063c5b84fcf87ce0fa468e80730a32204a7e6c1570bd118b63168d229f970ecc15c83b89f930b4c0f1827e9f8f1a5c7e2c7cd066d29de1028a76983b19ec60e4fc387b23f063a988069f7f199418d87d09f7b00f45418fb29f771f441a7834d0cd203e407e8a9c9f730f2419c4fb7835e04427dac67d0cfe23ca7d9c52b034a29aa7d8c34f05b20d4224cc55f093216627d7c017003201027d6c639169d3ae61ba8eb89f571e3436c4fa98b6614fc5ab4fa788d6160a7d2c48b185d3e8e052809f099a26227d0c63910413e7e2ab85d09f3b03040774f9b861e1f12793c20b1e4e0cea7ccc3951f2f077415182809f2b07841084715872a1c544114f9386de2eda7c8c45d091d3e3e5358f8d9c1e1f4256cc7db15b13e2e3bf88229f13035c7074f87806e00ec4b08f858416095258dc77716353e0e77a820b133137861c88de09f0319843e84f7f807a00e42cc4f7d9096012a78ac259059b095416682fe8bc7259c52242138722036c03e80e5042620cc4f08f7d0c4a18ac31789e913ce2c7c3ee85ed0bfe27942db8cff166e160c2d680c11e2a0434076812d02c23ddc2f1853916ad3df64198e689ef712847bcc6c10f9616527bbc7db0dfe1ff27bac6051ee70f344044f6f99be398c5e4421381ca200403e897d128a241c4e380db13e220d420b8405195a189431a86330c5e279c4f188231bfe0c7c1a78dfb1b123a0407b822f044e29ac67a89ed113a1f7c7b785b10b6a125c10989af1dbe16e44f2421391121bdc0238ded01f213241098f7188de20ea7b7c2ff055a3db61e588069ecf095c12a82a905fd3d7e3a7880681cb01f406d89f3105a01f44f9897d128a241c4e380db13e203944f28f671062278470083fb18ce2cc44118b290c6a3d7c76fc31f069e384c2ad80b101723b7c2ba4f5f87f607245c1841f07820efc17c8a6b1d4e2a0c2a6865a9ebb19ac11486c281cb01f44f88dff00fa27c44e38f5d1ece036c7af83fb18ce2cc44118b290c4a18ac31a89e713d2183c2f080e5135e16e47b5c5831ed3117c754c50b091d03962b4897d128a011c0e48b831d5204a409383c114d602c443580e49ecf01f44f14f5d80fa036c41889e118ce189431589e90c1e17947ae81471ecb0eec6964f638bca3d8608e85889ebf20c44f04f5d8eda206a7adc1c901c53d66534848c9eaf051c1cd4f5589323d2a7a9c0cf0b113cbe0588106952f07f454b4f1d8b72161272bc2cf04ad298e307858483cb079478e407d94c6395c03e8f05139d01f672b807d0632036c202883313962094594862513a22cdc07b8359069d395e5318e57080a3c141ad8f2e9ea3123435b4f4f8bfe380a7a6ce631e3d395e531807d080a0d6c72b4f4b8abe16527a4ca1319622852796c54d098d3a0e3e5869894c701f406d8a6313ba25e44a0882f13960fec1de8f49139e3a0c315863306b23cb27a4c07d14c627741c88f490c4a18ac31789d313a2183c2db8b370bca16140d780c7023a03b40b04f4994c6036c03e89dd1d0720bc7414a6380fa036c531882d12e226a451b883314320fec1de836d18ce18ac3198f2d99a2093c5394f218b76350a776c5550b2939fe37d8eec94c7298c73f80db105a01f2762c62b1b91298e03e840514c60c644128b290c4a290c59b80f706b60d3a531c405104601f41c8877d1e5a183c67788251652189479085e10bca16142c1850b08be047407680e914c605840318097011e3b146794f2d8c1e036c03e882f0232334c4128b290c4a283478accff1e1f04742f24ef18a7213b2727ce4f0bc101f603e8ef113b60d6c7874f138eb61ac2787cf0f1e0a28d2787c9db1e2a37d464e4ef19bfe01f47878941120625e42028825166218d46c78ef09e1f01f47828f0f080a2bf47968a2c9e1f01f4656862b1e2a3c4c7874f158ad2101478a4f478d6e3d064ad874098c71be43398c629e3729743308a529dcf0fec6694eb18d061f62752c3bb17fd01f603e8cac9d0b011c26443558f060d52727c1b30bd1213e0e5885711091de632c84ff0ca9115637b80471e0104760bf80c301dd01f603e831901b60e4408e89db14c21014773862b149618bc520862513860d6c2dc884e823b01f42b48455023a277222ac62b0c4a01f418c80db0ef2274c30785e5028e393c1cb83bd08a9393e1fd84548ef31de41bb86330c6a18ac03e856901b63a9420288231d0a25744ca8e4e9d0f011c2658e8709993a161bb8bd915be189418c860f0bca051c1ce8397077a3a14050809f02520cd44c486f71de9) (ReplayFast.packedGroup 6 0x401c3498579066a2422803c00f002600443e58fd9958a23ba79dc0130022003c7ee89390de223ba345c7d10d1615ca73ac33b0d2615e26ecc22b12323f642f680130022003c7ee89391ae624943a2875d203624b26b9c7d70066004c008800f00621adc3a2876d100a24d2115c5ed002600440078fdd12720c5447d88f5004608ac6b989350c1e404c467882510420b747ec874510223b643ae892d0cc21e0c3e88e750aca19540de8197088e29ac48a831110761bc446a82030d2d35ce2f680130022003c3eb80330062200440288090e8a0acc35b89250e8e1d444798dd91e76208431287d7006600c435b89251a0e004c008800f1fba24e404d83570faa23ec0118d730c5e1e343c7802111ca16e432f86e50d8612dc47586c105b216d47de80f702e605dc0914f3b8bda23ec47a8023103e0b7432a892119be3b4e0cb88489bb32094411877d1ae71f5c39c803300621adc4928d070136004c008800f1fba24e40358dd90c5e139c01085b9122a154c47586f10f8a1efc17b826911aa37b410588ec845717b40098011001e026c3eb803300d600c41fb8429104a208c809877d126a20143a286b70f8a24943a38dd90aa635cc479409b802600440078fdd12721f5c47d8033005e008c01888ed013624fc2c485ed0a8224ec8078ed3126a20144048c9d0e8a0acc1dd83db11a61adc49287470ea20d7c4798a8304560fdc1d48cc5998a208a115c5ed11f623d40098011001e110c17b831111aa082c4908d8704a208ac5354ed38022004c00788ed013624fc2a0893b006600bc2c485ed2026209432a83f7037a1124222831107ca036c4864541802600440078033005e16242f68bb9126a404c5ac409b802600440078fdd127223b41af8011001e004c80a900f0fae00b4018854101361c1c1888701124a09ac48a88e5044a11ec32f8bd30d861a54479877d0e8a1cec174824481370044007801311da0c543eb80330062235404d83bb066e082c49286b70e8a1db4403893481370044007801311da4054807854111aa401c22581bd013623ac06e8ed281374054008800f002623b48078fdd0a8223548038443089606ac1fb85690faa0c543eb802f005a3cec469840f047e026c1a6822f069e24a407b879302821b8425985bea00f004c008800f062a1f5c47d88f50066008c01882f70f621adc492820b066e0cec12c83bb01ba035c06f8e9b102a24d47e187d11f7e198c7078837109a2f2402586071dd11506008800f002623b480a900f062a1f5c68989251fbe2354105833706760eec06e8901203e0bdc1848251044a004c008800f11aa15a447687d50fae01a4033806b1e76234c1178929200e1b643be878d0a821e846558299013613b440a88cf202e188c2f0501f802600440078fdf11aa23b43ea83150fae110c22583f7039e3cec469840f013608fc1a6822f125240763c986d89fbf00b40188fdea01f004c008800f1fba24e43eb802d00621b8c68989250de6403a80ac0130022003c4768911202a0eec1e98935102a1d143ae876d125a24940098011001e3f7449c901b8cc22f0447750198de6082c34b5017837206cc1da50158026004400788ed1222004c008800f1fba24e41b88315176e240418a802f005a0ffc1a7841d01ee06f409d5013806600bc0098011001e40462c4860f0c56233a807cfdf120940363128cac9fbb3f74484500b86ce2cba804ce95110e083a803c7d50fae401636b8ffd8dba1e5411f4fe98cc6199441b4fdd802600440078fe9126a20b4007801100263fa449a8fdd1fae24643ea87d71ffa344c3fb87f9124a16ec1ab891511d611ec06e9005120a0e0c48883ff16320eec40b85ed0af1401618a8c569ffb40147fe4fd99fb22052802c9151fba3f5c48c847b001e004400986ff0e16400647288d51fff082c7834ff98b760e1c3fd4fed845e09427f4c0130022003c4778fff1fda3f747eb891900ce00bc0169001124a3fa43f885ff193e03744808145028206a441981d49fd33f747eb89192002249423d8fff1fda1b8c2c687d50026004400787fb1fd20f4c49d8ed10706037446a8c9f0416200c34e4fe9a00224947fc8fed062a3fa2801c097096d40063828fec9fff3fb47ee8fd71232004c008800f0b76245447580dd0bfe327c7fec70512493fe67fc83570faa004c008800f0ff60d64419893a9ff33f740098011001e3fe27f6cfdd0faa004c008800f1fda0d5c3fe8ff98b760d744754fed8fae344c4928fdd1fae24643ea8315002600440078fed01ba24042dd87fd070a0e1c48888d507a631ba7f6c7d71a26249418a802d00260044007803106720cec1e9820b127624141c18fdf862209d27eec91d0faa019c019802f005a004c008800f1fbe17b47f689351fba3fe43fd8587105e24644768bc512023fee0a28141035207527fccfdd123a003c00880131fda24d47fc89190c5e1f5441687f91fee24527fcc5bd123a003c00980111fbe3fb449a860f119e1574475862f18913f7648e800f0022004c7f689350c5e3f7c7ee860f1a0e16f446788eb0aba31227eec9190aaa18bc0098011001e3f7462488ea9fef316c37f89289fbb0e147ee4ff5845e23527f8c6fb0d693fb648e862f123a3f7c2f6806700d620043118d070026003c00885bd11d63fb448a8ff111ca3fce2508d229fe3247460c891d0faa))) (q (q (ReplayFast.packedGroup 6 0x406475a86650cc6140c41b80b11f623c7a134c2df04d2243205fc31711ea008c3e88fbf0cc620dc07c80d1017d344e20680fd069d13fe23c84ff098d243616f835f062e23ec47a8023101220146c78d8712420f643a2890d124a1d446894e61866a3a6a486c03300621c1c35c42df86be0c5c06d8391082e004c008800f126a0f9448688eb10620c44730891901ba205c2f68bb70aea15e419d8d8712420abc16f88a311820f7c02d81730cb604a4262854e9cc3004c008800f0456205c46785ed0c56209432a83f71cc108ae019802f0455389e31588250ba20fdc0a383b285bf23ec47a80231d2a33d40ed81dd0816359c6c482de97030f7c42388a6921b0e0406d83e5005a004401883111fbe23f41358701081e091247ec8311701036e486902101b623f448080130022003c49c88ed06be389c20288fb11ea008c5948d8510462cc476f4e278022003c00988ed06be101418f802f005a24fc03e8381069e03dc0a085b91652247247ec0130022003c49a8e2711fa24fa713c00f0022004c49a893906d623b4202831f006600c406e834d1c4e24943b68eab0d7223943838ff49c4f0cec11288fb11ea00b400980110046003c01881db041a082c482831104de1b8c380891511ca11ec32f85770af21a546688e951c4d23f6019802f0026004400790111959036e0078011002623b406d88fd06ba40940108e991fae24fa47ec00f0022004c810893501b620bc486831f12023b441c283c50aba16f448a891920563fdc3fc40db801e00440099021126a23b4417890d063e23f44678cf71232036c1ae835b12023b4448283c50aaa3684472902b0fa22c5c32f892481b7003c0088013204224d441788fd119e33dc48c88ed121a101406d80dd16523b42815c0330026004400780310fa61f6c3f586b511ca382449250298c5e004c008800f1fee1fe43ed902798b623927fbc62f1fed40964868fe1880a0c7c54843c5805e00b400783851ada05140a081cf022d036e41783c512023b441c2882f080a0c7c0168031069e0d3407b82251fc2409421c826b01b5409641788170bda2fb21e2c82f0022003c00988ed080a0c7c19c83bb102e17b45e1831f06720f1419d8cd1122a0c7c47d88f500460d340ed8e95179211dc2bc50238ea2181c4025021921a004c008800f11da09a464e501f88a2134a80dc6311e1140560828596a027211c45383dca00f12dc2da4feb973e24a27f0c02f005a0e1409d4fdd81ba3ee26c2c4091b093b961bb8bb69da7081477b4d7387460a5a414c23b060a0bd23d5c3c9100d15be1ff89108a832a0c0d18a6a8137004c008800f062a026c4148935106224446b98541123215bc49283ff069e3b943d58ed30ab602c47f585768f57026c0078011002620a449a883112220ffc6b98315069a08943ea87d7005a00c41138231120a24a4380826f0f561b62772c56f124a150448c83150ab2198c3e84ed38136003c0088013105224d4418891107fe35cc18a88fb11ea008c41d8d8710462cc46c48a6a8adf003c0088013105224d43eb8033006215ba6ecc20d079e0cda2a0c0130022003c04d8829126a20c44888541121135ce0098011001e3f741b28938905309a44028809056635cc4928751105218d449080130022003c7ee8939062a23ec47a802311da0d7c6c78d1395062ba6535892d88163624411482992422084412859391f623d4011881f05ba337c76986548ae30a4c39d42698026004400785ed0bfe33bc49f422b8c1e162204dc5930456244404d83570026004400787d711f600cc01180311a2609a449286b50d6e1c1c37c87450eb61db446a88e5125a24d45e986670efe1c74403880507aa20841168ae910460f5c27c8fbc84d3026c1ab822b1222164c689831510520ffc1a685930456244404d8357002600440078fdd11da0e2c2a082690e02246448a88e508f6197c34a87450f8a151c26386bf0ae120a6009800f00221f542c987d7013608ac48888290db223941ab8315005a00c41ff8bdb069a23cc117890504de0bdc20d83bb11da0f4c6c589349b0718946e4482986ae0c544144d13802600440078fdd12721f5418a87d70dc6344c49286e512521b64414c2251825164e1158b6f122115c624b80130022003c3ea831507fe0d3c41480f70c4a164c2da80208adf1db435b422b81360d5c0098011001e0c543eb88fb11ea00cc0118031045633bc48c8dd9126a401c35b89250ade24141c088ed11d63f0c06e8d8306763f8410286071dc915be49280130022003c7ee893906ae0c54379856f0fa2403c2b88357062a200c34683371211403e34588048adf004c008800f1fba24e437983152026201440487530ea2403c349856f06762422807c7cb11f623d401185790d3205dc80750138f9623ec47a80230c0e18242b586950d321d4c807c20317f5401e0098011001e0c543eb88fb11ea00cc0118031200e249435a875b0dc61c1c37c892d11aa23945e986670efe1b0411682290fa2208c4108ef71f65401e0098011001e3f7449c893506ae1d14403880502f6181c18a8fe111aa1bcc2b84fe186ae23ec47a80130022008c007838111da23ac7e180dd17920cec1028e950fa23cee34785768ae30c544848eb5041615c419d4dd99fc208ae2f680130022003c18a822b123235cc4928dd9126a2014404868b1e76) (ReplayFast.packedGroup 6 0x2a1a3b4c00f0ed12a2e0078a8a809b03740e48feb1da204a477c884d009935a60c78183076913d63e888051b1e114c30185ff1ad105a600781692072205c27a9033008601143ea87d7206e1b7447288d911de1b9c3a2803f158607f44768c8711aa1ed4137503982d240e281bc169206e205c81cd03309ea23343b98cf1206140de3d784f4a06b146424750338eda13d2818c48f0b11209e31588269ae7142c2754c81857235ca27ac00f0faa023c020804501262334586893b02d2204c40d882d077624e41ff84f52062192c5c688eb06fb0df464050318bca2a8c817c18102c113d600788cd161a24ec1ff8afd119d05a600788cd161a24ec3ea808f008201140498035119622a42f68d1d0c1e0a7c46786490c5616d4010855d0ba2173c41289210ca619540ce84f5080205a4424502d856e0a5a815c6371041074e0c481d2a0530d7c64750258fbe1b82810c39d03c608d253bc47d08ea29da808c60f1ac7206c6b185889fe319ec3c686da833308b470386c2824703fc2cb819902453fae102831b06753f9608081229fbf03746774fd98e161ffa7ebc67b0f3215c276cc75307aa201a677c6f519dd3b461e7820d067d3b1e31385949cab190c2d84d678aba18dc5dd4bbd808e2ef268dcdfd1041341e22287bb088133be1058c570f9a2b125e8c46f0cc61a625dec49b099124c62018848925318ac32a49258aba189c2cb491d8bfe311248cc5e1122b150c39c4911832e066441249098bda2012007c00f12112406191855b0fa1148e32d85230a9d23ee23a857291a317dc40442a9905a2d02017c5570bee15d2007c02f1222003c7f2402d879e3952011c3cf066e004e154841a802316e42c3400f805a24040098011001e008c468893e91eb17fc5dc4023805e24441ff802d062e0d6447d88f5004624546c3882510462cc43278d89083a29ac1e78ea6922b163418b88fb11ea3b846c38823120b2cc470948d18b72341a3b5c52b0d811a7e44882348c7b0a4c3a1460b85e6104a2c9c3d3083515be1e8876a849b18f424e859484570d641fc8bd081b7198c41f40678e061ff2018c7450e4500b60098011001e019c0178119071a0c5c4888359005a00c40e4856f126a036c1a6841f044a0bdc13588d5049a04a406e893f045633bc46785ed1a3515be017891107a60f161ff8b1880cf00bc48883ff00cd09a61e98bb680cf00bc488800f0022004c033893507a62c62033c00f002600440338021122a036c7eb891901ba00bc4888b19077620b440b88150bda1db42c940db805e15ba033c0130022003c033893f0456233c04dc55d0c4e3122033c101005e2444025c1c906b2037409140338bda2ee2017c0db001e00440098067126a0f940258931105e205c6d788ed006600bc13483c511d6161c1ae85ed062e026c0098011001e246406e8bc500421f743fd87f70fb20e0c34f88d518ae2492134c3e5105e205c2f68daf0022003c00988ed062e026c13480211da21f742db835d1232245406e87d90c161fe41c188d51db222ae06e8c568c171a7c2c9cc9f124909a61f2882f102e17b4008800f002623b41348901070a16f448c9029122909a631780130022003c0808bc5127e08ac65988ce80cf00440078013009624c4033893f19de0044007801311da341c2db891d0c5e24542f68e63124220245948c1707b2164a035c22f1add01a60de82f71779019e008800f0026036c025893111da182c4758269124a15a4400806700d617fc3118bc500421f74034804b12621f7404d8013002201ac00786250c56233c2f08b650bca13b47db85390b6901a62ff8821104a1df41fb856900d2004c01886530a8e20cc38287c715761fe421983091aa9182e13489250022003c009804b126223b418b860b0b76245448e85550c5e00cc01887d1177619747f889288c17012c4988833078909a6008800f0026012c49888ed04d224041c289151156182c48248ab88f60c5c47d88f500460d6c10586f5158a315c75a86650cc6037c06b8ec684d300440078013009624c4476831706ba037413489291156315c46a48ab87061c0c7ef426984d224141c1860b8e163f7a134c65f00260044007820b0dd23f62025c04b1211017677b8a6a8097036c0098011001e09a446a804b00ba2492262c78319e90176019803100ba24a437c8b9e80bb017401980130022003c018822f17a623cc33a80bf8eb61ada02ec03300621b8c3768fea80970e440098011001e02fc49a83e51ace2344451888104161bcc1af8317082e0cec19b817707be017415582b304b2406475a86631fee012c6f6847b098a072c32d86590c56182a025c8ab1096012c06e847e9acf003c0088013126a082c1af831711f623d4011833b1fee359c80c87cb0cca198c41b80b301ae02c449f8fb1045633d4467862b104214a42eb4d67801e004400989350e8a0b7e4188814817f082c379835f062e0e4420b88fb00463f0c19d833707b63fd45418bc910aa227c43c88af1fee0b7c06e80d1029602fc3e5869908a611fc6f68d6705fd3fde206834f034620927fac7511d6a2436281880485bf082c37982df12193b7e059814a921b0d7c7e18023062e0cdc1ed88fb100a1d4442a886d0676105c47a890d01c602c47d88e70921b3a6c34542df86be082c18b86f3066e0f6c19d8fc3082e23ec47a80231006)) (q (ReplayFast.packedGroup 6 0x19ec3418681096e1c3446685b3021609145ac8cad04d6261c4c1843718652f56339867517a92f8605680ab00ca30ac35086a50f852f5e2e787131041230e461854e8ef717dc40246d380ca0234369899b0cea19dc27689a30ce6267c41e877f17ad1b4e606883d0116022404680650d0e1b4c2db8f3d1326033c75d877b18521c2c563897a8ef7023404580890da6019441e8c0d0d0e3cf46e78ebb17c23e32369c98f13161b4c606865d0ef61b54562477b8ef630343f786d30cba02b40558bf718221f123bdc6d30cba02b4055877b17ee1f0c608c74517692fde41e877d0e622f5a3bdc6d30cba268c3bd8bb497c31a1c41e808d00ca19ec33e86ff17c213b43be8bd7977e2082369cbd70dc61a1c606867b0cfe2f843698bf7182225ea5f0c0ad0156018c0328c7917c13e364cf868300c61a1c1108c0d01161d14643897b048a3eba79ecc2b0b113c463cd87c2981b303441e8833130e2d646adc7d30116022404680650c4a18bc4c985ad0b6218ac5df84651c3a13b42f28683018e2332671c15f19c617a2673c15f0bd130363e987f70e0a266c3e987f70dc620f432e80650e1625ec4c58c2b0b06263c23d8c0d0d31332e0678128985711842474c1b88c240d2608c06304423eba5bccd57047d032606487d890f7163405480a70116022404685550bfe15d4067813d01ee045c2cb8925018e18940ef434386363cf207dc0fb133e2de437c8ce701ee02a4053808b011202344cd862f104a30443e7834302022d644bb8987028604f41c080cf10f63aea608c99b0c5e262c673882510420b740d08937013a0934535893711f2040c1a38f8c96f3262c07d899f015a02ac0328b790cba19cc33e899b19da123c31785831042263c3be8d5b17812de64c580fb133e339c2c6808d1836266c676862f1822263c410877d18562de425a4c2b8c5e03dc05480a70116019436d8583091e04045ac801f12ee261c11f83810285304607b80a9014e155423d8c109837262c07d899f19ce24dc04e88f9185626ac60d862f104a20841fb81a10efa0b746658745100e20141dd817b1e22263c2aa8607049a29ac54183d912fd3c46788862f0b1a023425a86db0b0a04046568977130603a46ab88cc999702b405587c2983730ac4d580ad015617b4402874518353166623882098571db467380f718b2022c044808d0d621acc23581fd1d76332c4c78fa7019e16046154ccb8152029c2aa8577019e03746654c118aee033c09e8c109f4f161453184bc98b302a40538c5896f711ac5bd88049ab71d143e14ce79f4e03ec4cf858d0c5e165c2cd8497104220946738d5b044a16426adc77d1ab61b7e3e986de9f4f03ec4cf86f90dc6262c07d899f0c5e208424c859b0b2e3af43e58561131e209416e8fa70e0225ea7d3c0fb19da160c4c5849d133624dc04e88f908d61a64101883b1a4229aa673c0a9014e02241ab836b12ee32de0a181450182045a07dccb70c5e03ec4c58cb5926e02b4055809d11f212845dd859b1ef21f2c2b0855f0efa1dfc3c388250d8a268c0d0875b1cde32d43e140fb933603ec2f68ceb20d226aa07dc62f1336023404486e50cbe02a4053808b01f625dc6738585019e3aec83680f702860d5c7f58fa6a0db31442cd4fa798a224dc04e88f90b2a166c3628f790ac2157c16d8787165220fc787c1a110c103ee4cd858d011202343258ce70b0a3e9c07d41df8bca387207dc1190dca197c0458089011a1a6407d8f0f1c3903fe2a7865881f7197c49b809d11f21574591892519561f442ca82dd01fe03ec0ef84a299cf339c4c7506b8bc23872834c62f126e027447c8cdf100a305c7658b290ea61d443c4901b1091419e34c87cd0675419618887c08b231f3c2c84ea994d23aa2831cc6b1405418614a8740a0bf0b74317824b0aaa06842ca852d117512a631788210b2a14b4254505d8be618ac2e9505b8fa61cea82cc7d507660ee40c782b900e53fbe7bc85950b361e1c3e5855f0ac23fba0f0c2b10662017c5e487d111be1a340f087550cda20da82bc5b70b05415628d818f00e52ea62b18ba894eb18ac655857308fa11ec7cf88251242194c0ce82dd14e938162eb85cf033a05bc7025053902e204c1f48b4ca0a31c04827c23b0db130263a88c08a09b398c32986550a9605cc424504b90620c443e450499012411e327841ca08b208c598891105a229aa821c02b00521a72820c901064220fa81fc05f11be1d527edcfdb0bc940f64bb801700320054475503b862e382281cc31706b20d3281bc1c70c021952819c18b01dd3f3e597834d069e08bc08089be965f28f459789fa9f5f02ac053826f0fea09aa7a5c44f1e95003e0078fce9df3003c7d74b1b801e2c6a3b2c00f0ec936760078d9c9c47003c7114b71801e2dc2694c00f1a5119c600786709c43003c7104e67801e399a6f3c00f1bcd38560078e149bbf003c6ef4df1801e37c2048c00f0121370e0078dc29bbb003c6ee4973801e25ca047c00f011d010600780408127003c0494043801e010a6ebc00f1bad011600780449ab3003c6ac4df3801e37ca59cc00f1671253e007894e9a3b003c68e4b53801e2d4a699c00f1a65367e0078d9e9763003c5d84b4d801e2d32586c00f16192e6e0078b9a95df003c5774b9d801e2e72546c00f15192af60078abc80e7003c0394a87801e) (ReplayFast.packedGroup 6 0x34d6538897e99c702ac053827503d209ca66ec27504e607a41104c5196d22db43be836507fe24dc04e88f913261b44628899f0cbe1b943c387890efe268c4c58cdd135630246c38b5919ea41241ea83d717913376044808b011a32f470e80f10eba1ce439d84e919b22d6c2f24cd98112018466c801b052a058266cc08b00c623340af8296999f118c25b4c5181e21f7c38086d9044a304c18a87d898731d744094c278c4a319a60fc17508393046067833912fd2fde18b833897df128469a4be1803605825eac7451a752efe0d08596976f02b405580a9100a20243a283bb0f8a1cac2234b5f87ae2b563048808956f181c23b857295530d941a94a858df61fe2395c3f715a11b562978ecc8da710045a34627819633642a0c327119913fe1e18806897b0f5420d443787fe2a420f0c4e90bc103c6078898f097a266c4c5847b09fe1b4c4d38beb086e267c33d89a303c226ac675865d126e027447c8bf90d2a1d143a588131062261c81b882510422f242008403098913fe2a08437133e19ec25e899b0daa03c44c786d3134e197461c4437897a266c36989a70dca10dc0f089ab19d613fc4c388310c4d13fe078898f0e5640dc4c584bd13361b4c4d386e501e2263c21b872b03c2197404e88f9158a2f0474986d505621c3c4cb443789fe12f44cd86d3134e1aec078898f03c226ac67587d30cba02a4053808b01120184046898b10722f0423d85b30e8a03dc409881b1552042c75d80f306be0c5c0a2834f086e2a12554c3bb0da6269c078898f12ee25fc43dc377176e03745af472b8c4a13fc25e899b0da6269c37286bb01e2263c3e9865d011a262c56288390e5616b241cc465096d1cae27f86bb01e212f44cd86d3011a1b542e286830d02309c4664541897a07844d58ceb1ab513fe25e899b0da6269c37280f1131e197449b809d11f2264c2aa8ad513162b145e0847b09422eec1588c450aee1b04362859909fe05e416d85408c4f204c3a2875d0daa2b0a091c2ad083503c625e806518560224045808d0e5638740f089ab097a33ac2c4899b0b0603c43418681119a3aec07489770da6269c1bb80cf0cf6267c7f580c1015e1b9449b809d11f220e46e789930aba048c313859509461e2467148399bd61cae0f089ab097a33ac2c4899b0b0603c43418681119a03a44bb86d3134e023404580891d760ddc06187d70bd21cac39b901110360c641dd898307ca0ee44c383f7163112f6339867503c226ac41c80ad0156022c04684bc907319cc4cf867513461974371898b1072307c368483980ca023433a867709da2efc5ea44bd8eda3c420f0c1e1097a1aec3398cec897b078425e88390bda0234032899f10f6266c33a86770cf223346548cce90f7078436885ed20d121160af83b683c307845fb8065108a263c2c18c2b0b0611843e9808d0ce612dc2d68be1132521162ff8845019e15d44228bf70ad2022c044808d0aae38746ae85e4908b21ec4bb8bf703c216144c785ff0116022404680651552264c2aa8573156e211433a8bef09da41aa422c845131d2ade33b8845908a266a554c7d317ee07842d684650b6221ec4bb8585131e17fc0458089011a314446680c70bca38742ab8ab690f72fdc05481e10b0a263c2ff87d3014e04f407b887b1552267c60889930b5a11944668c518cf21a0c66e899a98231554628859890f70784085887b13250786044808b011a2fdc03281e10cea19dc27685e11c3a30444c9855d0ce6267c4d18acd18530c5c75d4be18da6269c339899f0cba262c37584a10d821df45f04c118112022c0468bf700ca078433a867709da178470e86730cf2233403182990fae1f4c25b85f30b6a202406383bb076e260c64e8eba97df155c2fb8ab78aea03744bf41e197ee022c044808d13362fbc608867b0d061a0446680af156e0d5c75d8c29131e408c0f08993184e25dc06e802f1c3a2a4c4c18d9786323ee2613c7d30216401a53cc751100907867e18a7901be155449b809d11f2078453b8c2683c3037c32e8937013a23e434a81e10d3129e62aa8937013a23e47f58bed0aee18243038a7881eb04dc07a4c29811a022c0448c110d0630a433d899f0d0223345fb8589018603042f28e1d1b9e365c4c94dcf8d0219ec3e990069b2f15746288ec699c71f4c32e86c1092e16d46288992985301946154c278cba2b144c54ab793361b4c4d3867b133e1a0434188cd015e1c3c32e808b0112018c0468ebb0442309c3a88753185225ec1ba8ab704161a640cc8ca11866113c5fe4c3391f2027442a8937186608a441f4ca187b6365c19f4c33926e027447c8855179220fc44a831b0506079a614c0ab014e022c122826a984f19ec4cf86810d0623340578bf70cba24dc05580a7013a022c04488f9011a201434b8695190e0834102846b0a0625ec13582250d8a113c41b8bc90c1217ec4c78e1d0b12030c2f24c1197de266c32e89a30daa30363a3869697df266c3698bee97ef1b4c4d3865d17ee30344cd8c110cf6268c36a8747184d304631287d7133e2084412877f07ee268c3418681119a37ac6568ce3130530363128bd597aa20825fbc6d3134e262c5fb86eb0de232825fbc98b0da6269c07d89930c4a1f4c32e80ad0156029c045808d104220943be83f717c2160c4c78bd513362f0456287450e8e07f43e287c31346))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0468be5130e20cc56c8be297cb105c1c44bcf81b2266c0458089011a16f475d870515d229c44c34ae9906638fa4b5c2950e7522ae20e8421059e0bf2441cd770ae50b3618b835081b719940ed869681b322ac4d38beb011a022c0448ebb1156269c628809d11f2220c4bb837715d225ec10580db0f961f3c80c8699066e0cec63982b30a0a114c06c805f10b222c4450847f008e0b346f640db811a022c0448ebb15d225ec1058937013a23e44b589ab1b1e3f0c7fa8fbf10aa036c18e883f17a2262a06dc8f9013a22ac4d3808d0116022475d888312ee0ddc4b589ab1f86363c574897b1fea21547df820b126e0cec3e880d101b525ae3438bcf19da22ac4d3808d0116022475d8ae900fa260c4bd820b110625dc1bb8c51130e018c03083e512d60cec63980cf131e206c6dc858892d731444c388ab134e023404580891d762ba403e898307ca25ec3e6896b20312f3e046808b01123aec574807d130625ec62889870d0e321c3a28bcf135633ac1f2881a979f2f3c046808b01123aec574897b190e082c78385050cbe220c4bb8937013a23e46c78fc31f7e1f445e4805f063a20dc462844f17a21b043c38e8b0a9e06fc31a8658979f023404580891d762ba44bd8c87041622ac4d38f070a0a220c4bb83770cbe066403e87cf08a60cdc19d83bb056603640688c3312d61d1c4d54ae99156269c574808d0116022475d831917ea197c3e88be5110625dc1bb8bd91b0a24dc04e8405195a29cc1a78dfb0c5636243bf8bcf14d6114c59688970d323cdc7cb839c97eb22ac4d38ae917ca220c4bb808d0116022475d837717b2361418c8247126e02742028cad14e60d3c6fd862b1b1229ac4308b2d11223cdc8104be58c6632b2574c88312ee31444c380f1015602a44c18bf513562ba43198b31167e2d3c41083f7133e1df429687011992348c403899307761f7c22086d913160894780811f17c92ba645589a7011a022c0448ebb110625dc5fa89ab1f86363c04e88f918221d445418ae899271e2441182d91c852ba61bb8937013a2ba2608cd8f06ee24dc04e88f9100a180c5418ae9862e344c5744bf5811a022c0448ebb1156269c441897706ee31444c38687015602a41f28c1117ea1a1c6758c51130e10ac40b4c11811a022c0448ebb07ca0c5c67580ab0152029c031806508820fdc1a6822504d607f4110833b18e6007c0679031131d220e6288987011a022c0448ebb19263c9418b898f023222ac4d38937013a23e41af8d8718220e044bd820b0676037c06b8e9b0fa2383c4388883020e072c7d88b3f14d5304645589a7011a022c0448ebb06be3042792c98f0c5e3af459483470aaa18bc49b809d165220843e8865f0cc2417a649c08d0116022475d88ab134e0d7c6494f0f8c5e24dc04e88f90f9e0c7418d8b2910422b842cb883f05ba3c3a649cc93011a022c0448ebb1156269c608cc51130e02ac05480a7062e31ec0fe820b12f609ac112834d06a20fdc07b844102760eec6084c7b862e02ac05480a720520cec1dd80cf088231ec09d4c93992616e44c9862f1156269c4c58f550ad20464046808b01123aec6288987126e027447c838112f6082c18b9029067605dc79580e310d221ac41b8227069a102c2068f249927023404580891d7622ac4d38c51130e03ec3688c91062e324c1c08f2712f5324e05580a9014e050c0a280f71822324c1a74cd987963f0262ec1610bc92ffe0a3808b01120234267905d19b238725fac831088d25ae3438ceb17fd22ae455898f107a31444c3868700c2019462e87db17ea25ac2c288332021373e60c86d697eb31444c388331156263c2db899318ba2fd405680ab0dfe1e343e34c5d9156263c62889870d0e022c0448063011a267c6e78fb91326408c2de89771f5e006c62e8eba9f5f16f47dc8089132625dc046883d0116018c03080651d7603bc2c4848f003e3176110899f011609146b78faf18b9214e18b8852a0471a1c62889871156263c6e78fb913260234044864b107a022c0328583091e117c2f08e1d0aba40ec4bf50119c2e03ba4b5c01d12d53ee641e806100ca33fc82b8d6d091e3e9e00e80ee9b9f3144419898691573e9c4cf88ab1356373c60148ab9f4e267c3ed8c51130e022c044808d105e368475d897b0dfe1fe41ab838511553e9e7d38c51130e022c044808d10663ee41ab8383070a3aec4bd88ab92ee0c5c4554fb9815602a45e384489f4f197c6288987015a02ac3be88330f8a1f1c3a286e3176a262a7c6c08b01120234312862b1c3a33642f24f3d855a0acc2104f238a0e140432d4f1185560bf2766c6331e453b1e31a8ea58806209266cc4e919b1390e32f86c29bd7305c4c94dcf8dfe332263cc5f3197d31465b686871b9e33ac045808901e2023465e8e1d1bd6267c628866116d22d644d189930c4a1f7c2f085e509d2189c3ec4c519bd6267c6e7877d18f2269c628897b1b9e1a1c675808b0112023475d820b20323a948144deb98a225ec1ff822f207225fa6e7c3ff082e02b4055808b011202346e78ad10f861f1441a87ef107a1bfc3f28cbd16d22d6470e89930c4a178466785ac9b9f26ac628897b06c20ffc49b809d11f21d1440288071b0e2d64598817b0c06193c1ea8e43083d356e3f5858298a302b40558b6d0efa31444d3870b0f8e1f0c41687451356) (q (ReplayFast.packedGroup 6 0x105c61f443786c610da5f5c70f1b991d9e3a587668dbf1f4c6f946db80c205fc039461f8dbe1b6a30dc61b00de187a5f1c7cd208129de0148a76894700f42514bcb807639ba5dbc3191fb9213e050884e970b1f5c6db4b43924e39e2134c36f04d100b61b6802c952f1dbc7d249ab8a86376a4d3c6f71bd9254e374895293471e54828499f807a3eca4cdc67f1bc5264e341906083cb0a9c0f2498f8cee38da4c5c2e91ca1261e29c8cce93071a9460d497f83ee32024bdc1eb2059251e0638fb6928719ec7da493780c2005c00a801911c923360308017002a006449d489b80c2005400c80171ab11b4607480cc8c4f01845a1424b802e399a078ca370496290a06cc21d0d6d02b67a9833a81570f9440b406180c2262a046c3d301130d6464740618112269c4a180ab015a03644cd87050f861df40308ce8811301844c380890fc6250c05680ab106a2dbc3e2408b919229aa044c0d9133601844c3808b0112023475d80f10e0e1be44bd899f01f70ffc117903881e303644cd8cbb134e250c07886b303fa189c030898701b2266c65d89a706e2250c4a3858d0c5e03ec7aa8f0f0b7e15ec5f983368c4f1b4440d83bb2051077e19387d881cb070444d406192860184419806101b2266c05680ab19710186030897e81533dd4716409d90121954159807d92224132032c62b0be6194a030c061128626ac06c899b015a02ac045808d10621f143e487070df203943cd898307ca2b5a031c337067e0c740714061934e363c0308745082e251c06c899b01e202b405580a901160224046809d126e01f44c180630efa189c60b8823104232ac5db87c9170a1b441fb86251c3a17fc356879b088e17944c78aa30bc22ffc0af8489048607ec4664063934e01f44c1897b06ea01843a28801128e03644cd80f1015a02ac04680650f861be44cf8a9713261b445f1877f13461cec39c8a6917fe0a5424684eb119a077c03185e516ca20942d480cd062e361c5e580cf17cb200c19c4be380c21d14078808b011202344108cab0c4a38742f08cf31f1a1cea313c0610e8a251c06c899b01e2022c044808d0efa1e8c60b8823104232ac36883f70c4a38742f085e519e6117c7c6862707620eec3598b5183fa40a249bc0610e8a251c06c899b01e202b4055808b0112023438387c30efa305c4108cab0da2189470e85e10bca117c3598217119a057c539898291f333cc2f0409d80c21d1406c899b126e02b4055809d11f21b8c37587c3133e1df45a888231042268c20586330c6a1d3c3a68848928f03c406c899b128e250c3584bcf896a1b724a3c0d913361be44cf894713261b8c54bc0d9133618bc65a494781b2266c3828707134e25ec1b4894712fd299e00d80ee928f03644cd89430b1a1b440788317128e263c35b8a970b11251e06c899b0e0a1be44cf870712f608bc18b8351069a06844a3898714ce26ac2ff8bcb935601844c383f7126e02a404e88f90816363c40483bb0566341c7388119071d299e4188c0e928703644cd87450eda250a4a3c0d913361be44cf870712f608bc60a494380c226aa05fc0dd06ba0ce2030c0611806263a053c35d18e5018606c899b128e269c05f808b0e12018405580a7128609cc6718244928703644cd87090706261c4a18b5892ef18945934947928e01844cf808d0116022475d8977100e0f645898c10928f02fc4a38a67192207f4046808b01123aec69a8c7b130d299e05f8947017e03644cd80ab014e1c1c13a483d8b7203ba2a0c4b514cd018641e8541003a007c19580d9133620f42a08489003a2f2c1d283ab011a022c0448ebb017e02ac054806114e220144c385ed088216241c080ee979703644cd883d011a022c04485410912007403088050bda17cc2c185891c3a03bc2f285b9189d077e0458089011a1894317862b0da2077a2a0c6271796260c19485409797022c044808d080a2bf470e8b29104a1b445e5483d907a260c3d5897e907b02fc06c899b0dfa02ac05480a7011602240468bcf17d6264c41e89a701f6170c08b894704ea04ec0fe80cf1d760d7c580494781160224046838117c6201a41ec0d91336023441e8be50b12122446684b5128d2f960308be50b7a03ba5f2c0d9133601845f2838701dd2fae0788da6979f03c46d38089011a192c402808b011202342f685f31526387205fc97b017e2f3c62689a6979f02fc3718943015a02ac410877d185a1f1a4a1c83d0c4a18bc4c98cff0b6e350c64c8b3685570ffc81c40bf92f6027447c8bcf134e250c4cf822f06d22fac36286c7100e20143e680bf0c0618141a8834d150606841554beb86d208bc49b809d11f220146c388070c06181405f8a8305562084411840b1f650aae49b809d0f121e1c53540bf855e0aac128406381b2266c078806306520c9c466821d091202fa5f1c98707a63aea0f9c1f3047d250e4028089011602342f98e1d0bda361c06c899b16a2268c5f180d913362d4437c808d00ca305c41089930c4a1f7c4a18c2497c724dc04e88f90f0a368c4bf4bcf81b2266c4bd8be317d6267c37d87db01e22f3c24b86d70efa16dc6f54bcf97c616dc4c98bcf12ee18bc6914beb8b6e264c4c58bcf12ee128449b809d11f218bc7f74be381b2266c5f187051a861ffc61d899297cb1bec3ed87fc97c703644cd8705179e03644cd80ad0156) (ReplayFast.packedGroup 6 0x441e411910121fe00a45f589a112d2285415689eea20b29747c58a58a20743fc411510199f2208c34c90fe9e533ca452e50ff94a21dfc52750fd94ba32c452c50fb94b643e64b28a3113da28f46468f24a1ef1c2487450e3803e438c2f050f594aa296c4ee8fff13e543ce3178a42a1e318bc51d50ef8c5e28f2876c67f155d43ae5288cb1149d33e667c8a510cce293a874c24303f5439e52f8cb114b543962ff8572a1c7136424750e18c5e2902367c6cf03f5437e3308698a1bb0c5c54750db94e220142ff8a0aa1b30fa40394fbb8a221232744c7df0b6531fe0ab818b076d22967dd87d108163a22238c5ed002a006423888d3193a23b2238c06d0faa063c0c183b7053201bc81083f70bda00643e98805104620943a2877d0c4a1ce4275806d02ce01bc00c8015006a232c454839102ae17942f68a8d0c224084608893f07ee104c20b88250c6618d463f88231806202415984710c5e23943ef909488e31e2453588a515060f7423883171dc2435e54e834c98ff0d7c47645a982ae1f743ea85e50c4a190c2d4859f002a3cc463f8015007e0eec0c3818b1d76161409e8317127e3b9481e50d5926e00546088f3111b222a446580350dca20144048b311b0e324c3a882b31091434e14690d300e6055c2f585e90c4a2c9c81050d3851a1f4c03790cea1a3146c39c50cf80e613846ee50cd85de104a865c1af018e045a864ca73140d431e52d85f7148d0956105836d04a943163728e42a18719cc2d985b10a7e20e2860c1a3024d29ee5628ee10af229ec2b950bf9fb633cc2f44d619ac2162285ec78f0f2230ca85dc7c50f7e0b8415a8707062542e662285730aae28e285bc6730dfa42d610b8abaa167042c2da50b18ce61bf436c50af85de08fa856c15d126d42ae2c38db301dd42a62748738a14f12c402250a587a61072851cbff0db9428625886e09bd30c3c6f48446a13f0b943e2509d80260bec12c42c18f8e1efc1608312a137222c42a509989d23a6a84bc4b10966005402250958032005400b80208d973f0444d86cb0b693bce58f83970bda3bca849c67f0cfa0102848c37f211f011c092508d86fe422e0238254a11314cc25a50878f220c1c3e150858bd217840d9864aa107146c4179083088e110c0c4838500e60aec6a083b4a107146c1608073030635a41d982e1064e1d7414c50818e7e1ce40fc8296898b1e14262507f8e02412a646c62f0bfe20246468b28a0fb17dc2ea507b8f761ebc164504599fe415c0c5851900e53d0e2f285e102ae164e2708072855b0f4c2c9841d14e22ee4156904502ea3d0a83cc7dd0b6e16b26cdc3e71b3541de1b58365136541d65c3873aa0e732c451f5071905e388a148c291002d41be1af89e6a0db37f4633506b87c60f840395069903641861f4905f87ce01ca82ec81710260fa458d5059941a37f45ac505587ce347271dc6d91c761b7245dc823166222ea091c2b30245004e1578012a0a70d841908227182541460b1807303620f9c820c289076140c63c78791002940b652a86f313b9408e2f78a4a80c3018482a502180c24162808c06120a5003e030800e9637018458d476580c21d926cec0611b39388e0308e2296e301845b84d2980c234a2338c0610ce133de0308cf69bcf01846f34e1580c238526efc0611bbd37c60308df09bbb01846ee401780c2005a00ac061002900660308018929f01844a74d1d80c234725a9c06116a534ce0308d329b3f01846cf4cf180c233c25d8c06117612d360308b4c961b01845864b9b80c22e6a577c06115dd2e760308b9c951b01845464abd80c22af2027c061009d2aae0308aaa80e701840394a8780c22a1a3b4c0610ed12a2e0308a8a9fdf0acc8094fdd8ab2156c54e4fd98dca083456182b3066d3f06030824b002a006400b80450c3d3ee632f86e50d293ede3ae873e8e7b25a44b0875b0e793ed603086110c1a01ca7d9c1890b0930363308c0c9f5f0b0c1104fa58cee19e449c4f3180c20064798402d90762a0c18d802c9f1b1d1c6874f538a32146c2c44f399ca23c9e3e683509e4b18bc2aa85ff182e363c32a8bc31242209448882dd109d3c662ff8cbe953f1f5c3e98a9f0cee2352787c0610ed21cea780c06100323ce277cc183187539b60608110915b06e44564483890639b432c454b893e152c2654edf8c1a17a274dc7410e720bb414b4e8b822606ea73cc061002e005400c88d29cdf1ce439f86831ccf0bac14b4e2180c220bc71040678fb6019a728c22f0dde1b1271fc38310663f6271bc53908c613aa6f9c01f09ca0a626f6c7db0e061b626f5c329064e23b253ac5ef0aae29d261dc1af1875378e0fe82c89bb7197c5e04dcd8df21b626e5c6f108f6131a6dcc66117e21d1c65f87850d2e30240bd82af150618d45354db782ae0eda6bbc5d50b9e067c76f4d3581d60332676c2251c8533ae087808e99d306d40664ce38f8e151c3294ccf8a623c62084c109011d332610989de99770ad41894cb98efe27ba65ac2c30761326641288210b9e0b7429488ba992319846e54c8189422d2a63dc31f13bd314628684ec989f27fc10589c8989b01b43114c3b818e0582619c061002a3be253dc559040a29ea616c5170c4530960c583f4983715543e84c1180c2005c00c80151269303e13489ac97ff0bc4125c06104952fd6123821297e7))) (q (q (ReplayFast.packedGroup 6 0x474e039829701d602428e8c5e1238617a28e7cf690e1a1e3463451cd9d86023a8e5ca4314b62eec5144c7b862e31ea8e4ca0121de319c50951c7947e444459451c3836644928b8d1c3092645c43128491161a37228e2cb8705e9470e8c491c18dc611ac31291b7904a46dc8dfc405140d46de20291b6992332446f7ca0714c2290c4e2831f080a37bc5484c91a37e294c6488a5ca37f37bc7d188ff237a46de8db89fea37b0c7c2028d2d14e6336c7fb8e8116620f346c48039109146ee5028b77148146de6488a02a35b281c52d8e7714bd0fe61fc89fea3133da424785170bc12fce50c8bf3148545ae50383fb1431444650183fb1429399e10589f28927183c2494d15802a05824bbcfe7146523e610590de87f30fe450847bda302202465f8d14873f25dc3828977236e007c385821f11f245ac7da8e6712ee46dc230918922ea117c22e91ad08260c3c2bd918d0c22007c00e839f22221ef28d6c70b05ca46b489d91ab073d46de4bb88f90a2e400a8c6d0790fba46342d950038e0a123a4bbd0031cce46248ba89770d5a23e48dd8a8d07ce46dc5ce8412a36f0bac17282c88f7b17ac1d683a105921ef48db51bb92ee23e428b8e672006117c24483f70c46055c57c85eaa313118422f8741225229a41d685eb03724622880c7df0b5925de801846108be399c47c916b1f6a46e44bb4de386be27aa4bbc8f922d63ed480191bb0e1a0c342358e6708be0fdc37189770bd644041d683a11bc546ee47c916b0c1e399c801845f1f6a45d400f83f70e0246ec1f0830f15f217ac1d6913ea37720d48d68412a3730a343a051b7a0f60b2484f87a7236b151400c500391f2145c80191b38e0e123a8d8cb29212946be3178a3ea31b19046195175837245d28bec7df0fb20ca41938dd69daf3b5c51d500391f246343078fb5053e399c2f683f70dc645f435686f920060f8418782c9051a44148d4cdff22c6208c4128b31100a202465c83db233e18d48b9519f94ae43744ec51739f161d343c28b42a00723e48c6860f1cce45f435686f90d423ed48d08835235a400c20987e1012e05740dc91a922e5400e8cf9003082546b604c9141213d46ae193821ea30b1f5c3419184a3530a343ec873b0f4e0e7a8cfc413036a06e42d74853948627cc42989c4a2ff0ca46f58327177224ea88fc1b518653d4654683e70ce10e7e1d4839f0591399e47c851722fe1a84356911f2252399c8d0919f0df61c247a880510b0210540da81ab157e04f48d3c213234b27244ef8a0113f6468e03589b09ccf007c73389ab037200628d0c57b174d467e88f917f0d4244a447c83f708d61b8c5d385810af610540da81ab0e0e0144109813d140a27244ef89f71bde26c418b8a8f008e13245948a01092e3a244fd519d982e27ea8cdc2131cf146665028c9d13e1465e1b48a8e9ccf00742748e66973720bc5cd5195946e15545215191a32228ca8c9ccb914e546467c58a30a247025c891511fa2fe0fdc38386f9223d463e4fd8101136146365d388f8a317084c4fc51898a8600628c3c3c9078627828c2c0cd011d460e7008dbb142d46064ff8b1f142145fe4bb917ea13f0bcc84f517f91f2145c7b4848f003a399a7cdc8331f3545f647c917b8a2e123a8bcc5af187617aa8bbc019002e00544798c9111b1399e73385eaa2eb025c0d8917399e617aa8b5c8f922d3145c24a512f905e35b2737c30f2271399e0c181b102c123e61fb88f91cce39bc35086ad15f23d0c2f2828d07421cec871c7a7059139be4bb91709ccf39bc871912f11f21a844bb912907ee179455a816100da399c6624ab5956a0052754d15f22d61232737d16911f244bc8b88ea9003a00542a18e6e9d53438c47c912f1ed217a40b0806f00da30ac74d4e6f9d5239bc24751719ed217828b4c8f905e63aa48b4516f8d3245b665689fe9cdf01c4737516b80e23a6a8b4c2f31bf239ba8b3ca9322a217828b2c0150a76339a813c93f0042409c4775157944a276452b8a3f22ae27028b1ca5f14b631ac4ee51618b6a16b42dd8946a0c7280483189c8a2bf142c22f848c965f2cbc4e8515d940a27c418c8396a2b70b24039515999a627128abc4a11d0923fe58288fea2ab0c641de839695bf2b7c4855153942a3e2c509473d807a1cf45758964a223192c6e185430a6a1214230807322763e6a47cc8f921c642fc0af911122a333cc22f8092a29f313c4ef514ba296179a65cccb913d923e689788f9082945363bf882aa29744942c248f992ee026447c514988ba12d28a3ca5f228b1dfc52d5143a2821f143f78834a28314442a9513f843e0b2289eca6506b2285a89dc7e50fb144e641887c4a26b40bc40d512581864492896c5110f89438e871912f002e44b489a513794220f4c4f55135a1c633cc888513394b2281473b8a5ca263167425a512f837206c42f2512d8d0644a2895c28f03f544a617982eb0e75449e4ed8bf5140944960bf8160a1c7025c871912381321052890c213140d447e1098a011f16280a5b0c31916c105060a08143030a03ca88ec6670d85446e2aa8f0513cd446651986671461445e577881aa22b27ec2aa89f8a22717fc51750e381320c9c7ed83ad21c619e435687070df243a2888c9770bc1443e67c9108a21b294451d8a4f1442442e2508aeaa2131a645f589ef04162762871c97721c5) (ReplayFast.packedGroup 6 0x49ae36786a10d5a49843838291064e1f641cf926b1d5a17a4727926d05120ec41f087e1064e19048a08835246149b60ab846b1bce0c9c933912b24da355a933c62524cd49b61dd862512ef25dc410526b864e17849328cf3246a492a934d1412461499e3209208a4cb17842f2850b02ae01ca931c3ff14294986367829122ce1894756925f99ce49764728cb111e548e60ae83b8a39f1c048e746cf8d9e1be433d8f6924724622929c3290fb149365ac88cc8d9f0a4437186f90e023da424790bf19ce01c41119253064e19fc926881b0fb20e9c367524d8df20a448c48f691c9e1b8c3808ce724a6123c0388223064e493428f862509e611ac412925b13de26844b4892b14be4954206840b07b60f64424525b90423e8c92c840d24ad496686f8dc70e8e399a92bc785124625844f58da314a9495652e8a5113de27641059028a4a711ac47c52518a7e150c370524f864e493633f912b047a005a925c28903f523e647688d911aa23e4479426184c20bd2733ce6713b949261ff8a12a48f288c5ed8a08a48b0a541dc52439422440e1ff9102a4830e9c5c3873ea47f0ffc91eca110e8e285291dcb59142948e63128c76878b0f142f0523794b6290c52f910b145148d604c8242a46717fc5195231802e44ac6f282e30f8948be6498848a45328f45068bdb147d48965188a0b17b628ca895d12b002d322650b83ff22090a4614886ff0522489491190031ed201bc0388517244e16dc3f58c88a2b7456c5014c898bc217a47278dd10c96006c64480990f1e48a2916c9f516d227ea323c0990c8d48ae87f9184a4530a5c39f5227a3a21612912c49124471c14148522198e2271a90fd1d1217e33cc90ec0972249485e52789d71426259c4f651eb892628c25ded1eb1485124e2ff8a5a85230a44249860f174d124e24986f90522124c356846b0dc61c1c5d391270bda3ed490e858d053e15a42e39217082e0c3c109890b129226044fb89c9140e28044ef8375101220146c7892107760b2463d92110516361c54788d3081602bc5de8e70a42f17b490b521d853e3e8c109890b129227dc5038a0113f6486e4048c17165218bc3c49219a0364132864c77d2191485e89092139012461c4ef8bb913e9298e8c391f513bd0a4624986f90522124c3719212878b167c3ec429185221be4249429189260a44383881310360eec35686a108d61b8c5ce87a31b821cec273915f0572379c0c0818b0bca298c7d1821313ee272450089df13ea485c2dc83c51361485e48586250c9627ec0c98bbb1ef63d5425087cb0ac21e1c90acbcb0d890a4624986e305221be4909c7072423084c83151db9406476c4ec520f94ba276c6358a58a41b471c754877f2391482e4fb83fb1411482641092090efe296c51e891d1461482652f8a3f123a28ca4bbc9770efe296c7f38a3092ef25dc52f52078c4a47be410882522221dfc4bf51d38a7e12da8d2ca7322de208a8cec0c7008145ee8779170a2b733844fd4f4d940e17fc4fc497f94020fec509429189261ab4350846b0dc61be43838291091624644bf8f4d0e7647648f785e51232192c2c686251e9a476439d85690b8e474c2dc859f0fb20c54109832b121625244c08a0513ee27245008e79136202bc6ff88211b0e0b2c22a8bbd977a229442d88609e9b1e448188017126e39e478091db127125fe24986a10522246424586f90e0e1ab41cf8095032645048ad8417233a1cec8e685e50c4a06b432181b70fc21f6418a897f03ee084c683808f22f6242c4a4898113ee272450389df140246941ab829f02322a3c2058d8f1e99467604a82431c9e246425b877d0f4e1e8c39a919d161e17928cec15b035e069c047844903f60e3c10987d5171a46728adce4f106a481c3be87a722b617943218ea8a2b70fc48ad51efa3de379c1438d14a40f42ec39d52058efa3aa68ea8c3523390a4624986a122be3aa439c87410f1e393c14852039846234a900c21313be27d46e483d307fe41228add1cd02a21cd48ad491989ce2462180c3010591476e18f836923b524562738914a3ff18bc4fd4cd5830233528feca73140947ee027838d04d547e61cd839705aa0a028fbc15100e547d61e989f49b0306046c0426384c611028f9c38b027547c62508e50a3df01b40aa8091052d47b606e8576a3d717fc51551e98886111c1c08d40a3cf426c10751e58aee05e42b9499b9136266c6ac51e38206128a8f0c0c10081475e39c82ed0e81461653989fea2f70254039829701d6461439d5171995a28028a1c35f067141de10a81fa980b056c0474493a2e2450c24991d7236601bc038850b092246242f491d11c9e206c58686251ba2298c1dd90312102026432585b9195a28144fa89b120ee0724602516f87fe27d28a1d17b22863da47275143a28645c423586e323ae46cc380831100de01c42858491231217a48e886251ba2161400d90311d361cfc32e898b052e0264165864b0b72013c8b781fd005209ac1ab8c7b1f4620948df8cad129227fc4fb89df14023f0c5a78f6f1fee33d28efc3c9073547762d980c11bad474e2c291d109ce47648e982872335476e2028a8ea3b31a0c148873aa28745ec8b891d7236601bc038850b092246242f491d11c9e374400d90310e7e0a5c2c28099060e450a8e6c15102b6473403951d7a39e45c28eacc171419)) (q (ReplayFast.packedGroup 6 0x55c1f28fd50776014400e80f30c4a006432085bf2196495409e918310f6294c5138a3513b627c47ef89c290f7209492b90df24f221ec93dc3ff13c121ee105887b135949e64f2820b139d49ce3ca87c505c61b8282fc81b090a417a938c00f08be098423083c524e20f9493752719036098292dc821104a1dfc9244ac7890e417c40d430382020b32180c28506010986007845f08c20f1472785e90606098456383bb0e021be4312846b0dc6495492d8af8958f098438086f90f76055c1cf86e3158d49b61ff8a16a4af2d645084ac78d761894230846b12ee01c42798485158e02641659257125e25b44d289f114c2297452989db062e0d6c4128c6f081a0f641ed8bc9098a208292bc6251bfe209432587df0fb20c5456d925724b227bc4d0896914be289451992551f8617fc6c3904ca4af496c5284977803e087c312846b00e60a7c16482850032147c3208af91f46208416e897724b224ac52f8a250f1623847b749779042294451d8d2124ad09860ab839f04c20e9c93686e308d649bc835848512ee1c32937c625221d49b63dd87a3003e11ac244870724ce498600c923184820bd2642ccb114a1098664287bb0f460e7c23586e32462491400c826100e612144bbc9771069497e65c877f14b60f4c5095251a4a228928a2cbeb228949465198a5718b628fa4bbc62510a225dc67c882121fe32e434c8695066a451c401857884c30a1413082c8a48b33e4312846b0dc6190457c9237243249cc88688210d32081465c52318e1a321623586ad0912121c933807300320a1483d449196b22862181cc85001e117c72786e30bd2055c23083c509221c041cf830307761894235882524b64952181c01f043e118422e830300e6144456387950f8a0b8417183b10faa1b82563c01f00320a6411f83b10faa4942181c46124620c0c56382c8a463006489682b507621f540f99250990b003c22f85e91c9e11841e2849102ae1894386923100324504642523188d6499c8968485061a01ca642c307190944b629a85430f89443e4128821249243de3bf923a958f0a14176912d00e512460ab862508d6122437c848700e6499c00c8303228232121e2ce4f1232475c00c400f801e0a441e28ac7092217842f2916724ca2a8c67983a721da0b0c04c91890d4243da248c00f092243a64168812a08349244124a7d8d421f62248c3c50522003c56383bb14fa3ab42f483a7074a055c7278ce70c4a11ac37187050e161bfc801849100e214441fa82231066410404c864121d21f4c70b90f5100e208487f874722ad410641992310fa6385c0778cff0c9529f6756862514f92b1e1e2800f05220e7c40d8ac722ce49941939040958f3ab4727862508d61b8c382870b0dfe124453e832707620a3c0fc80170fb219043f58585019e443c56389eb13c6279c65c8c80958f2b1c65889d8958f208456390fe94fb1bfc92f43c5801e0f142f0850b20051b3e6eb8dc2878b0e7c14886cf078916a61d78740896f29f43a043c5801e1c141488f6919ce236438588d50dfe23942358fff11d9003e148800f078a189425b85a92366142c92085e88d9f264c2ef8de4896f12dc1e28625001e1b3c148839f08d61b8c63b85a9236613cc2858ce7103624e447688e5126a23641af865f0d2a1d4c800c317119622a401a8b4f19263fdc6a3ccf51b1e2f2263bc3271a8d16a6367870d096f1c1c35686a1078a003c3678291073e1b8c2d48a89096e0c9c14a8d5703f512de48c84b70c4a31dc2ef915f07661f541948deb1272010401a88a91196239446a88ef126a2be4117840d081620843c38cf51b862e344758f6f040e42322d4c6a1078a003c148839f2002142c2ef8de52002177c31290e3077216a414681b7011e01cc0c580cca1c70e8c83a45a9a002177c48c8b6507720a34149807322ca16a46e150018bd20e9c3a04de5864e49121e2c5e10a1646cc1e2800f05223d0c14685e502ba178427386cf073e11ac6f283b116ba46ac8714de595262a8c1618cc50d0637c46f28016998b23b480088d8878b0a440078f43051a1a8439d86ad21c6003c14885e109ce17940ae8f43051a1a8439d8bff0d5a2a4c55183e1249624ec35083ff1989003e3679261078a0a441cf846b0dc649b43128ead0bd2393c938880124de091c8d9849109e6206c586800f07760e9c3d187bb046e005c28f864121fa33e44128fa3221a1a6434a82b11042022e65c82dd24ee1dfc4b48a150eae100c045527792ca284c1b8840319ea2d0c44e81c7115508de11b82f4a4eb275c3bf89d8a4e30a449368ead1c9e18943679261064e07641e2839f08d61b8c93a83b1051e005c3208825246e49c490cccf91f46443441086950d322fac16e8753100600a44b48a3f2432289293ad26f236601c41e2829124da3ab42f481571c9e1894367926103b20e7c23586e307760e9c1fa831124e6190400b8237238949ce91b9271900e3e8c88687470ea625a452b892b147e28946938f5517763dbc05d8836a4df0f14367870ca4db0f148c4526b99f243ac8848e670d31443e52d910f149d48d692190f517d649521e2c6cf052211ac37186a10d5a498400d83270e0e01449358b9d10360eec1f383e91bce49947ea915f01e617a472783a703f6089491a8625064e192c1c583c5028a43f4412924917a627bc519887b1381) (ReplayFast.packedGroup 6 0x87e48a8f6917120a742f5815d04c2003c28b89151f2215ec880839f1f6a17b423586e3239e1c048c4801f043e400c835830f060200643c985450a8e1ee46cc8446a0073f5492c87f114bd3f568789256971324548b4800e922b1be413042858fbe2bea130c261001e145c24a800f04c20a1428b89148d5b1f742da4285850a488c356801f003a1a845c446ad801e0a14911845f0d5a007430a829d0bd605845ce81a71876117413091790b8a03cc3838de89f37280c5008bdb13e937a602891f2985b274451e8a3f045e4472356c2852446117c14e85eb001e060c1308c2c850b1ab4130829d001e145c8af848d08ba17ac0c1815d00e637a41f386710f721e8c142907a9bd30984007851722be0a742f581830c4537060bb8bc892ef08bc4e747f193de2ee450a47a793ce11865dc8a0c84c3098414e800f0a2e1c147c89079200600747b4860f1f6a18441cf846b0dc617ac23087a702c2025c04a91410f363e6c90647a78f4e48a431791448f4f20cc187906b088e110c1c28d4088c309843828f69053a17ac00785171f2241e461590031f6a0e7c5348a8123ae46e43be878f0f4e0ae400c81a70fe10986007860f1f6a18442bd829d0a2e17b41cf846b0dc611841308f910b5a1f4c3ea897708be17ac8bc91b90e1a05746e08c8914ca37a4738ca1914b62f6c52f4de9900a48fc8834dc1861a41ac8f483b10f721e8c142c285236925de230829d001e15ec28b82611f2216b43ea87d30c1e3ed41cf846b0dc60a448d9902102be177466291b905120ec41dd906b24690986230800f0c1e3ed42bd829d0a2e0e7c35086ad0e0e122414889770bd646e40af815d04c21f54662828903f62a841218835013249a2662c045008216ba4bbc5dd130e40842d64461801e183c4bb8fb50bda1b8c6e08cc508c248dc402910d0e8e28fc50a8c17177232e2230c46108be29a48dc9204998b003c30789770a2e0e7c23586e3052246cc6628cf924d644248784cc59f6a0a346f487d70d063f2c0af8cc49b83003c30789771f6a0a742f6839f08d61b8c738845f08c217ac3868dc1246e20148868747147e18bc8968b289b830c3c5408dc1057247a2738c977001e183c7da86110a2e0e7c23586e3052246cc8358e711faa0ecc1d8815f051223e27ead1ab064e0ca4918809321ea023c8bb4e71a0d60a3463b821f154125de007860f0af617b41cf86e30d421c1c244829112ee37a491b82610faa314c1d84de99f6a1d042ee92831f960ed419490e319af18bc0104aa1861e41ac164497789121c1c7da857b0a2e0a2414682612042057c472802119c223ca130c261065229f248ac705092921ee83583b48fe33aa422387f108810a760a2800f0bb6145c2f6839f08d61c1438586ff20063e446158495003a007c2bd8fb50c1e0a743ee8643231a1f64195828521ea314c1da429d801e05143828517092a183c7da86110e161bfc2ed839f08d61b8c14e887b042643a4890487b8c4a40848a2883320d6385c6f4429d801e05143828517092a3ed461590030bb20e7c5348a81122a37043be87a7051a0ae432581ad088e3aa20a2c00f12ee145c24a86f9053a2e748d09285073e003c2ed8a8d028a49fc90383e715410516007829d0c2a25dc94291a10a2e125400e862508d61b8c38386f9173a16fc7ea805101e60e2c0a2925b22ad0a76007851712ee125466b864122824a148d0927f001e145c4bb8623031e06240368167003e176c31285ed073e11ac37187070df239c414e887b23dd39c616583b507660b8417683150f8a20d420b844106ae0e3c08c862515b6458c404880505663e8c7384197832e4132738c8211ce21d343bf87831b0e2d0a738c9691b0e39c266bc00f0a2e25dc9428625092a11ac37c920897131f8466b497792ee003c30791a109124a148e04977873e003c2ed8fb50a2e408430791a1250a18944bb927f050a0ed4835910f106a460a4bbd1a1073e003c2ed85172042183c244928508c2117400f86250bda11ac3718af912ee02548968701171144b691b921910112e26386823f171125de007860f1f6a145c3258977057e41ac41a912c92ef003c307839f0bb63ed430891a109124a1428b86e3076a0ad492286bb0e0225da942d1a1171629a28d0c00f073e0a4428b848d0a2e176c81091a11f6a4a0c7e583290d9d4a0e19382890771098653e86f9064e23944798dd711aa23bc33391f10041003e007845f04c21782940ca07148628dc18f8c1aa4fb49f44f9527f8c82190c00c527d946e277452a8e9d138949ce9398dc713dd49ce6e38eb513b149c61d882e10885499e51289d913de28cc7ef89c0a46341ac1808072a36f0c2422350e994062fac4ff426184c243a48db5109a21243d28dbc2610dfe1c14007845f08c20f14385846b0dc618949355145a48620848a2923aa26b28bc60d8a3aa1ef43dc4104261801e098422f85e0958f28944ec908d13810986007845f003a098456385e91c9e44d28c1c46108ba1904321914124e60062563c46b073e003c130845f08c20f145638625205f1b8c8db4dd1888e0c2400c4ac78912007c00e845f0bd23744036829d02fa393c817846b0df2499c00c920710f71c1c37c8309088e1e8c9184261801e117c2f4815704c22b1c82f8461078a393c23586e324e21c0440d83a510f602646d3864a90f7)))) (q (q (q (ReplayFast.packedGroup 6 0x19d45d28b8b0e752f1e00a8f30954704bc33a85710b2e1c1c00786e3178e19d435b895b15021cec3a0877d10460fdc270895b192205742f28aa31ad2188a648c937002e005484a88d511de128465245718f2215c2618d1291ac92f1e383800f192219d42cb86b712b61cec3be8791178e256c551815d18613246383800f0cea1adc2cb895b0e761d043be879109c2208c1fb8c3102ba17941da887b14fd30c64ad8651002e1f54563ccb50439194600c8c33200d165e273878f0e71065e2f68fb51012195414f81968907103c8db412f890604bc383800f0dc618942cb92370ca226744b289271446295c4f68821104a0b741fb8da300fa064c20185830b12192c50985c3026e14d429d81330a3a41ac6834651904220945a7877f134224ac5128a3f13b23d542508d27158e2eea2cbc597104220949288a5b144628c44f68a3d05ba1e0c2aa8ebd156e06843288609168624561ec8f5e8ca32fb440480df07b22d0a2cbcc311041120e09786250e0e003c37186410c8643f41488483133a25944938a5b13ae288c52b89ed126e0b2c4108da3104a01f40d085830b1216e40679091137d120e14886870ad220844128b4f1c4a0b7465c877f12d224ac52f8a2513b2337c731807d0b0616242dc80cf138242440238b950342120c535865115060e7e1ec880880fb209441082dd0bda3ed44048655053e01f2148c821104a389416e8cb9013a1dfc4b2892714b628c46d184931e110276412882105ba38944b4892b14be289451985ff013a300a097c12f0e0e003c148839f192229621cfc6e3246e0e7c4ce8965124e275c52b89ed21de28f41ba882510420fdc3c28da30342406c20185970bda284c3e785830b1235842e18137077604cc683439f922a1784267839f134224ac5128a3f13b22ca431784a11d96349c5dd8f55158f06843e5856124290e7e333877f0e3a1d3c1cf49158bda3ed4402829f073e26844b4892b144a486c51f47a78f1233d21cfc77f15d62f4c7c5874d182e208416c89911236279c6c78fbc85231c1c371920f025e1c1c00786e31bfe0e7c52b89ed062e24542f28a930f4e0a4248acd8722c627b46c78a570bda3ed44028921053e1d3485291a88f4f00442dc80cf0b060cec2f681fd0f4e1adc14e85b085231b8c8b1800f071e245408e8d41092e16242f68fb510120a7c1dd829123520fdc683439f873e3e2c6db83f70652057c549854b9f963ed21cfcdff13b227bc8cf8317045e361c1ff840b06a203dc2a585b90b060e7c2d8454b93b228944b489a113822b1c02382070a96095c813ccf5113a0bfa6dbcaeb1f16125c1fb8c890d6e256c55189150b72160c1cf85ac954717941da82c31f69245608e89470b1216d41cfc5ed0f4d04be38386e3025e43ec1cf8a3f0c5e49421cfc77f15d62f4c60b88210a562ef44c8891b13a228ac50e89e70c6a08a6770849b17950766100831b0452079a097c7070dc6483c1cf8707001e1b8c0ec8a930bc217944c3812f19122452097c7d507562a8c2d685b50b8a04bc0988d06922b1b8c383800f0fb2458c3d391eb122a48ca0eccc4d0bda458c404880507760acc8d483f703b21f5c6aa815f0765076662685ed0f4e076419380d8989b01c462641d98bda458c4028809056646a41fb83bb0766060c311807109e60fdc2f6880907760ec44ad83b302ba17740af88050566409c0ec8d572256147c6db89ed07b6361c852c40b168536de2f6880510120acc6db89a112d224ac51989ef1b0e102c1ed8ec09b6f0fdc2f6880907760ec413b877f0cce2bac5e98725007a125c4bb84570b6a2c546db5027900a20241598299059602442348497204e27b41ed8d8712422d0a813c80510120acc57589a112d224ac51289d9146627bc7288d8712420f6c770866b0491355633b8679012235523d3c7d30faa1adc4ad9163101220141dd82b307620fdc8d4439f8dc61c1c1cf87a699af19dc33c8cd7204d1e9e6cc87a7246d324652e90e119611e9e87d87a7182e207c618c77f24a11e9e5de87a6873f1c1c371839f0bc2133c6184c898fa60a742da4c318722210e6448c912492458c887881f24c6199c9238aeb17a61c9438e803d093625dc16c81e3054e09fc58a88991202210a48acbd30bfe25da1cfc707001e1b8c1cf920f14fe17b47009163122a443c3f88809100a0fdc924881f0cce491c148874d17a600f424b849f093625dc2da8c31053a2c546db832722fe1adc10e846909ba31326dbcc310b8e0ecc1d885dd04ee11a4392804109a6076445f890100190e7e3e986b70faa29fc1cf895b1b6d41ee1ad902f862e31ca801cf8b144a28fc4ec8a1509420dec54787cd1ca137be5708b429b334414648ce01122b454c4118cb9122a3e2c4ce8965124e0ab452d4915934225a449582ad14bd0e7e3e987d50d6e256c1cf83b107ee2e2448a910514ca208c8a98cb9024629c25c4ca5b13ba298450c89f306f6437248ad10514ca208c8c89153166232e45af90a5233e29c44889172873f0b0c1fa429195d64924148430185860ed214ec6770cf20102148d25f1045003e13086ff001d087e00c815d0bd5003e007821f0c1e145c48a8494843f098414e800f122a087c14891cf0a2e3e4422f85eb030630ec00e8161050a069c0a385ed08d61b8c24a857b0b021c04028813d205e43c46488a791bdd) (ReplayFast.packedGroup 6 0x8544724aa38c4a44ac1468aa30d060c9c761917720ed2a8e312912b061a0a34038829f2306467c0af8329154608a42f583e10586139c41a8553213e33a4074824523f5467e47680351152232c49a86330c6a2434730cd8f245d035637180d51cc133b619a89ec81ab1b8c38680d30c4a33b406a8f42a31b17fc49f516990460fdc1dc40d58cbe42445738625230645a414a82931e4a188c27085eb02be23b449f88ef119624d43198635186e324c7e1820501a93c960c681570bda17ac273898719d223b449f8935011e01045dc8f2508e216d484a4ce986522a8c6748014a2d3197c8488ae70c4a460c86a862309c2264c39f87410f1e1e443e985eb02be05748b488ed127e24d43289095082e3c9286ac5ed02ce055c0c78d69076e08a41fb87d7064e165c2b8808f21a9460e34084e90b2e15c410f517f82ae17aa8b4c15f02ba30444659109127533b6626830d03c22a4c6768e61944628c452d849313da11ec2b988091cc215e2676c28d00e2197c8b4917f0d060c9c76190770efa33b28bfc8ed126a24fc47a893aa2f31cac39d51778efa089486251738d0615c400b5169a0d6455c4285165809214042665157859208a40fe8215186e23ba8a2cfcb19ad42a66f889390d0242a2899c15f06522a8c58e83b90c860a4c00a4df18d060c9c6f8512d86522a8a7d2c4011f492f9e02f8a83118a29ac2a78be68e1b034c386512b9f6a3d0a886c5ed1f6a202414683bb16b944264868ed91926438a883c0a10146107a882d0610eba206a87ec21313fd3c0600a8f0088fb1954329891119ea23042a7847d0a021a5286cd0fb1b3643627b9cb4f1c5a2092304ce2d0c123dca87dc3b30762055c85250e9921a3e92856cb9d142530c63ae901b051a0f9c540822911ca1a0c1938597186242b41db4e0783923c8c32d84fd1f710b3e7038823059e0b6412850e38c6618d45358a8307af18141eb8808a183141c34a50a5851a01ca60fc3d7183e2022486c751121a3ee2848c03d00761b12831c75d20360a341f38a8104522364341832718ee165c2b883b70362005a80dca8d1e8512f6270851c85f70bec25e50078a0a201256ac3db15a929e63018a78a007017c54188c514d6153c488865898eb1b8c2358c7504c13f4e60185ff19be0e647f788089f4b2d7c4984f9b88fa1d4434a4f5f908e229c5e48821104a1e0c2628e2d08060f727a8cb9d24913cc631789d09e1314ac2c78459094d395e1e8841c9c030c5c3e84db7841630325c5ccbf17162ab25f7ca010efe280a54fc9f9186a282a54cca731f350a463178a0c81a70a443b680d30e0e366437192110eda19d435b8a9f102619c41618a8c869712841a58bee9087335c7da8f608e2b0d7c4f1429185221c543ad87071b32210c54c8a0490870a4438a875b0e0e366437188429acb0f2418c83949a0f19ac7e94ba592224302116c22d1cad210e54c884314012a6633a8a9914e5210e63d8dff15b619d44a489811392277c1178a8f06a2102c4218a998efa2e9439d484390421b0c7ae86c7133e19a441d80b115320cea0e1c1c310911c5614891ad05221c1c371913320c635946db8a57063e10144218715100d210e52b8a7312ca267418f8d6506d23fdc26284051d02249c1e688431792180c6834db798d6476a6ccc6ab04c135964eb8e7713b1210e4ce8965124e295c3a6831f1fee29cc2628bc88e7b0f8415d83b08523034c3a286e30eb61c1c3b8876f16a61ebc3d8873d1aca41ac0ab88430372103c1488fb50bd23f6c00c84ec9acb055c2f285ed1a0f20148b148438886111c0e8838e8e7b210c3128d990e7a49b2148c6250521335e7da85e49087055c37185e502ae0e4430885eb099e210a652cca5145132d62768ce6994b17fc50d4839a2ca2a4a271ca290942290a097c0190756138c2f540d3801e04bc06986750d6e20e454fc6750e0e1e8c4ad873a90733d4440944bb87ce2a32069c0d30fae04bc25d8fa514ba296441c88458c4a32c241cc15f15262a3488283f71f9512ee069812f173a1c1c37184bb0c4a1cf6700925b24c6341a25dc6790cee1f5c25d873d15262a7c4798c6b11c91cf641c86130c1e32a46448cd68977025c04c809302be2a4c54684131f95034e38386e3241e1c1c007812f0d6e256c069821903d22a34409881b0f721e8c3dd83e900e6147426c84bb07ee0e8457c85e48b57209487785a39f1646ba25dc32707720bd40ae801681a71c1c097800f0d6e2e74700895b043a0b0c40d822901a618942ed830107ee496c683422986522112069c00f025e1adc5ce87070d0e1b8c10e806d0586206c33885ed0c1e1ee43d180f301a623cc47788e5119622a446a893b11da24fc5758bd31f16100c490822881a717b410e82c300da0a7c4ad81fd194a32d41fb919101a617741db83151c02443c4118b311972467c7708c730efe26744b290ef0b1a3fdc70940d387ee454c70085eb08d21cf410f815d075612ec16581d50fb216ac2d1838b027e23fc0694d07a33e27ba069c823166232e48cf877f133a275c4df83171fee40e411380d2996b087415e895b060205749304ca589c6151424b84ad194a295c877925a994b2bac9319002992317942f0815709ba01ca5c5c5ed099e1782551c15f15263f2c1d985eb1f6a063c28686228603256c180821c825f2a8c0978707001e)) (q (ReplayFast.packedGroup 6 0x236a304cb591275135e052809f13221284265426184c23da47e68d9e88b728a451180d513c624347e18d8f122626244a88b4f10421e2480143cb8e1e035406986e30b8e0f2c497896d134a29645298a2714c228d45a789f108f6197c5628f9b1f862b541028bc910aa0fcc74a84d70fa20c7441f849b08b50f2e38780d501a61c3412386e311060f2c8b6870f1106197c304893312e228a451b8aa1140e27cc61b82b1201118263878aa3169e18244aa898d122e27e44f283190792243464e8cd9104a2e8c716889702f205bc19e820523f1182632f8b4f08f630dc014890d17823e8c84888250ea6329430489de9547244c4a8898913ee286c4f1890d19b22b547b94883933a249c5118a4f1462296c4f68fc315aa208441282dd11062f24470878b0a5a14946e5488398121f2c55b43cb8796288452a8a2f104220943be83f71be2316c51d913311b21a0427489630e721d0c149927f15450f2e38782470dc6197c1e5893312e226a45148a37154227cc23d8c37041a081444185070eae235c46e8e9520650f2e32f86e3121a2b9c6499091169e209471283cb1b7221444f28a0b19be3f0c4984db9904a2d3c486865f08f630dc5e082b121d232947e943cb8796286a652cad5040a2f2474a87d10f4f0cc42bb447d881a33d2054ccd901510f2e652847c81ab034c37180d514a629843d383cb14b91e9e06a8a610c4a1c346dc89f11e1a28143d38fb519ae07842f084e100e605440aa8939156a1d143d547a794b20a7c50289a512da24bc8cc86030f4d3c364f88a61134a25b4497862522561d84186918302c20f8450b926d227a0ab2730c65f1f36343c3a987a69b73035451a8a61144e034c5298a59134a25b449786e313e2197c7cd85ff0cbe3f0c53dc47b14f52fee2bc857301be2fea3d3c6330c6a3dd40548bc90f4e208a0b0c28d0452085449c40d581a61b8c2e380d519f205844cc8a4f21fe28845288a5517a62bac7c582d90a56267c24d8897117a2f742028fc90e9e0a94403416181aa034c67c86e30b8e05844d48a5b14be28a48a38d4797a62bac7c582d90a56267c24d8897117a2f742028fc90e960a8c34b416181aa1b8c1e589a112d224ac52b890d192627bc7e18160879718943a38b8b20861dfc3c1899d12ca36e451141618c6618d46a340d58c4a034c0b087450ec2367c06a8e6114aa300c51740d582c2367c3b0874501aa1894069870d048e1b8c1e58e619f6a335c2f0817f0b273da42c443cb82ce0f2c55083f1900a1eac7a643cba0863c347968807100a0f2c31986350bfe180c5188955131a48ba0b0c0d50c4a034c0b090310b260fc47da8e6119ad0fc606a80d30b260fc2730c5e109c201cc0a88155156a23622c9c161001e035438786250e1a091c3718e610b2624cc4b88a5b145228dc503865f186e2a841588f0d20130c6410288830fa23a5428388d70ead3c3651b8a2914b6197c61b8aa1056211ec50389a912e224cc38785c70c6618d47868e0d23ca265a786c7cf0ab640240ed81dd1c86207c3c4839d072a215c0b68f0c9cc33ed466b85e109c21b6c2c4459381aa058481886250dc639842f68f4d0b26463455a81930c663dd42ff8603146225544c6891713ca324c67a90999f862f22730c809100a0acc73045938bca17840aa8592956b1a0c2cb8ab5002d40ce8f288589e5b27dc4fc8f4d1402343c7968808a063007c34090989e5b1d444fb89f9121625244c08a0108f644242bc81771fdd310e23d8a0a956b1e448ec416181aa1c3c069829f02c2248c4cc8a5513fe3dd44f58c9d0f56180c81f43f193fe29548898c9d13d50586036829f001e0354371816114b628a432f862f0c6618d446d89f307e224d40578a07063226a44b88933237e29cc1af834d1c261e245ec86bf153a29ac2378f2d1505236e34084e908d2310c6ee43f1a1923b0a0b0c62501aa2ad4007870d206217940b080c30b1105862f281e1061a01b4038800f02c2236c8e681b1034e08543d183f108920e048198588a063035414f86e30bda398640488050ea218cc31a8c5d193a0f344f6897d120e25149174c5d9216277c4a489811cc2280255ac06d053e0354312870d048e313455a893312e226a452d8a29146e43cc503865f186e18bc31986350bca17840a38c3b130e16bc2e291bf02320c7c5398901073a384c3e881dd06be402255ac70d189a07840368c5d11b617942f081471876056c4c39031156a0a1c39d865d0fa631ec3e885b5222a446c87c898d122e34c448691bc98bb0c3476182150efa0eec4048a731e99236e0478c5c842b085414582c8910724cc4b88a5b145228dc4f9865f08f630dc2b982050ab6156441f8e951106236c42585790eae03748b2507780921332792c68109d2258a6edca01163e284a06ac62501a603543a2876122562a8c5508a5495471d1440285ed1e852a8652d8a291bb628da06ac62501a61c348c180d514aa2a8c89589eb154217b454985e50bc2427c46c4aa381a6035452a870d12c218948c189eb222620241dd8aa11e862a8c14a829311b23c940af862309c217aa551d0d50452188c46c84e113252a86038828d1772202450883bb154208a410a88d881ab18948c1870d0dc60354895828d1546296c4f690770bda2a4c2f285e111ca427e0ae84e722e541de0388bb91012284c1dd8aa10452) (ReplayFast.packedGroup 6 0x31e37188e5018e24ec1e540c78dc623943ae800f018e2c3440d88130b121ee40c584bd00e60f9c6e440c795461b8c472875d001e2a843ae80c713f2319c88b8a0a818f1d74410877d0e1e2ad432380c709ce420439f82b91035031e41087890efa38945a788250cbe424440080c70aa6064c535886b1192220c905831122712ad63208643018d2a8e37188e512771d740078821104a1df41fb893b21b22a86270851d0f72204a49dc7d70e760e8c40d48e58eba2a3430785d90bb624c441088250efa2e744b1897f0cba2b9c84888e492630f9c14691b90fae0eda06ac05d00fa1c3406980d520c620e64ff8c671071035606a8c310797280463390ac81ab1b8c1e5893110421df406a81e10eba17942f084e109ce47340638cad13f1031e2a9882510421e243be8b4f0cbe42445738cad018d24e623d8818818f27dc73c8bc1186e0c1c1589139018d035632f80d492631d742f68a8d1262194c41088250a8e1df473792489263197c573909101aa23967128a8d053e17b43878801104220945a78789173a482c0638c671746282c23ec86b119211f2063ce2513f227d474990371261017602e90e101a601745298a5900fa18943ae870d11ca07842f285e109c2139c4c38c390f46473455a8bc71272055406380730b6a0a1c82d48e58c4a2a340b08a0514e6189454686350c66197c4d2896d0f1229ac0b08a05144e0f2c51a847b12da24bc37189f1063220663e88ed30d310586186875d23060f9c0b0405d81a601f4386805d1031236e0a391549033293c46d862520c627fc3ae89eb1032207c8c24819863217940a3881922aa20c450848db8c4a418c4ff9185151a0a7c31a863312c22664123881f0f12021c45082fd13d612ac41ccb9d142112ae1de837108350176312805d07971d74007860f0bca178440d81e11026162427087a30db647341f3912480bb1b8c3ae800f095643bc371805d07951b463178a1c87972b9c32f86250e1e200406a88db0796208c3608e4309ae320441c82d913ce30dc4cf820d10d62324368405d8eba003c371862f00b912ae31284ab0c1e17942c18589116b16e408e44ab8b1a23944b28927144628c423d863312761f2c33185770ae619346e584ab116a3e244f6493b8c6a11ec3128c3114021d7461b893b1ea2208a49dc965133a1894387877d103e22ec16582d7127607842f285e109c2139c8e68936927717b42b985790f9e33b41ca48e58c4a197c06a909115ce16341e5805d11b6208c3608e43034a0b6441c852b08f630dc5e08fa303b60ac45358ef71d4e15ca46dc6250eba0f2c32f80d521222b9c3878801103e14bc3c4863511b611ec61b8bc11f460ac442b886714d63a9c43788df08f9236e2f2814713f2279418c91551d5e2062441cae70cbe30dc5e082b10da33a9c23e405d8796189432f80d521222b9c2f6861511b61b4441186c11c86069416c852b107211ec61b8fa30ae6076c02e483994e627e2368ca8d0bda1d74387877d0a5e1e2476186351c062a3414f85ed0cbe424440085c710ae219c535886f11be11f44fc893f015e279418c87d10ace11bc24d8695098e15343ab447d8cbe4244573847b186e2f042b985790eae156c77b805b0a9a3c8c10284cd024203821e5c6250cbe0354848875d0e1e262450d89f70c6618d41e589e306321f4423e881f080e1b0443388b91e1111f618c85e5028e20648aa8e2e879727dc5468a73053e18d431989890cbe424457388010f12219c53588b911be278c18c87d11e123bdc5a481db01b6065e34c85050ead03563ae918320360f9c186828d042a455c114893e80fb035403e8197104220942028bee84c332c4512419780fa035406990eb0dc6034c873839119f2171c0cb899d12ca249c5118a570e8e1a5c66f8c0917d604cc5f888211ebe11bc7b787850f06081444a83f304fe134c39141978dc6034c8738cf9104220945a7877f0f1226844b4892b144a11f4099c7530d2e0abc403407d80fa04cc50280d51bc104ce03e83cb01aa034c41088250efa0fdc099815f065244b48998fcb0c8e3ed441c8261036e1b442e18582826737c485489390ec2367c2748fb51f9901f606a80d3032e45b4069819714aa03543868a21079620941fb8a4f10421e243be89611332248c03e8b4f04c227ac4418a3b02662eec508893b0f9e0f4c1b88d9514e1220e6f89133154623620cbc19701aa45c441286e3237e2d3c32f909115ce3894412890d0152277c7e1840d18b9116e73489de832f0f2c06a870d0dc6065c52d865f18ea116c41088250efa0fdc6f8893502be0ca489691331f960ecc3238fb5107204cc0db8d3507e9116e27488db02ae18442f4419788b60f2c06a80d30e1a1b8c41088250efa0fdc441826111ca04cc92488210efa20941fb88831c4a37c416e865f15ce42445a781971f8624ea099c3111542160c2e1838120d61104099858892773dbc67a84030342349c506419787ee065c4f3815f0652339c6938fcb09c203dc69a807291cb20843be882507ee220c6f8913312762394551c68109d2078431e927e927720941fb913310421df44418df105ba1b8c32f8ae7121a065c2c185b912752a863af84e11dbe147439f83a70f7247a249dcfc31be216241af811d0bd213a4800447d88fa3dba441cfb50ec244320cbd0911c4a23b40cb84e91f9a))) (q (q (ReplayFast.packedGroup 6 0x84c66489f9139227dc4d8847b1d3a1f3c2b9500b84263d92804cb291475400e25c8544a0031f742f285e1130e45827f2c2ef04893e2650389c5143227cc7afd16b19a539864c386ac986310147308824956f005461847e58fca3e2450047e58fca017455b8a068fcb0174385870521fa01743f290011fca3d7c4fb50018fba16dc7594fe58cbe01743858f8913f612847e9ce5113913e2602e8ab78e16084a3f2c05d156e1f943f788331d663dc67b28f711ee728243688c669ee33b3c1e183fb16523f9c5154ecf94163c245064ab79d9e2ada7b2c9fb13f23c244fb4f5f8da232b2759ceb30b613b3e02e870b0dc6084c4858981139227e44a48f4d13be27dc53dc9530cbe3e6c53d4ab780ba1c143858a2122263b3c8788ab69d9f01742c6918113aa27fc7868ece9ea3471c3bf8ea89e5b084c5014f0d880a402a784c62f18b53be65158ed39c5e305a750ce2f18692d9e5b38ea09d5f00740884ea1943a290c51f8a2b147611ec5f54b6799f23a845b38eae9d8710144fc4eb38b5a261c6f04eaf939a31ac5124ea19c861dfc749c4a11ca22762734c77f147d390e3bf8a249c5f1dfc51948838eee220a716c35b13e137862f08ef90bd5372e29e84ec9b730d9450a4d47830201ca69ac503218134564f5865f13d933b63088fb50eca3acc15b873a994b139c4b14143835606d40a14c9189c24342640c95714b1165e33a859682fb069c0be8d1498eb14342f54c5f9d760f2473c4c5d8ac218c454e4c379b3e165a26bc99d09ae2622618c01700322362604c3171ac12ece55b8a208a97176c2a54ba3953a1b121a4c6c506921f42573d23314bd2a8e5088a3b154626f255bca4f145e316c51d4ab5940227ec4fb911517751ef63de8f4d222648cc3a384ff1e32282a551c1c91fc911261c0844888e3005c2384aa1a30e201a1e2c68109d20f1254cc7d902be2ecc11449938216010249dd1d10b1115be3e7856e92731da430a8a8b102d24c617481f10489244e0db864a91cb057c04948838c26204a127cb31049d20f6270906090731da440d44f5900e0cb427a481990460d0472147b986be2f7a3d2c0b701c51c362ad80e0897b20c440e844b03a22d3223ec32724950fae19383b687270b843e242eb87ee20aa13cc2eb076508de18c87d082c3183c5d88c3910262d346788181217e162206ac77507d62072069cd9f0f2237e2063d06b081e111a045cea10fa101f662f925280bb01f402e808b14ba29647c58b9d24d9022e069805d00fa1c34063862521d61894371808b01aa2c348f740d58c4a33e406a882510422fbc16e8cb908120c640b0899d12ca249c52b8a310f0611ec40c8a6a82c30c644128cb115ce42445a789a1146624e45d1408b8c4a33e440082470dc605843078b0d20221ebc007881b0b120eec83080cf09e60354712808b14ae27b45098767104a2084200878324ed022e7128cb115ce424450a89ef06e235847f58ed1063a20944108b4f080610040458a6b1ee23ee20b0ccf90c4a12f431280d5100232c4573909113420e4a06ac2611445031e02e807d0e1a034c3718161018e48ac371839114a2288487f8a4f133233e42e38bd315d632c47c582d90a56126c4cf8897117a17845ee84cf1f920a9c38e40c78dc6034c386807d00ba058406a80c7046e2802063c05d01aa1b8c069807d19f2031c13c877f08fa2c3454c447d8b8e1dfc23e8cb084f3017406a86e301a61c3403e8161140608de2f28d29028e1ebc7b2881a818f017406a86e301a61c3403e8161144a08dc0638cb0846f017451280d500fa2c349058f8a818f28943bf89f712a2244c67c85e1099e031c13c872481ab1b8c069870d00fa01740b08cf9048e035452b8237097b3d44412423794462a4c37182370bca17840ab8f6921de160c41e8588846f249c4b2899d146211ec61b8bf917821d2c4f6820514f618043268ea7179213344268e9523da012206ac07d0dc6034c386805d02c22a4c06a85e50bc234a40ae87af0f461eec40d83e720c20e9c1d08c9109b232c44798237002d0e4e5198c3717820ac44f78e930eae29ec46e860110b1035603e86e301a61c3402e8161152633e42e380d50bca17840ab8f690b06162407785b90da216ac40f84d71902351c51f40d5848e1b8c2e3839301aa1dfc23ecd47131a11d623d8fa281ab2b9c40089a1146630dc5e082b101aa18042fe89968727244c4a88a250efe1784267871d0e96031a0b0ccf9048e171c2f68a8d0c1e0a7c1c9922b1002091c2e38161212203547128cb1104a2d3c5128a33140611f45d1439399f20e441c98999149e43fc5108a51104644743608cb10c660b6424d899f0797225c45e8fc917b90e4e0b08ae7212203547128cb1144a28cc7498a7b13dd05864ce8965124e288c52b8a3117f229ec4f640d595ce424406380d5146626340b040d5a1222b9c23d8fa30ae61f3c06a81618efe351a06ac47b0af227bc53d80dd103215344269076818f26245128a1b1f162bac5e9862f0c6618d45fc82d910ce33d45e488b9094e3c2423a91e480bb01f402e80c701aa05843ae800f07962a843ae83cb20d1035638680c700ba01f406a8161940a319c1c940d582c2406a063c05d00fa1c3406980d5018e20e43ae800f07964414037807109c212f467389930f4a236434090ce87972a342ec85db1261) (ReplayFast.packedGroup 6 0x3b4e7698a30a35b284c8778b58a2c32da450c4685874e17a434287d89eb30c8c41f4edd8d6e003c35944619dba283451e846116da1df473487051eb13b7676e8b6914253b762308c1702fe45845b48a190d0e1dfc76e8a150cea2dea7accd2523421d6c7ac51a99f960a62771cee32021469e51286ef13b146863828f12838b071432a5051862e0ffc1ac90508977204c25d8814a33f13a410f518b89d21d0a230c7e31eca11848c3c82d2022184c30a9061169a20528c2c329115a3f2c61280cca2ef2d64506446188c245964f38bbd96d22782230c46114aa296c32f917688c345945de8460a2cb45948c28a1122262ee28c2d17b142647ac5dc5181904a20841fb877d1be145ee2aa903a986f139c8bf8c36a2ef290c51b8c1b862e306a8b9c09502ba17942f5850d14fe313431183b7031a33a48b684ed003e0a628b6c4e9052a023a8b2ca2b22c32da4505515b820a478a7b2cf6523752dee2ff8b7b12393c4e33a8f129ecb05f43128f6522e1456652191bf16513d967b2900d02f9455e6c1817ca2631c2c7b9511f94223e4c4de4d7190660e0c1888d3d0c9606e46b8511b8f8e344668887c0a22f005400c911691df005400c801711dd445e00b893ea22b0afc3e2417f8e0a05fa759c82d0e163aca886c01d003e0caa86bc0df0c0215d227ac02909e9368e3c28da286971bac1a5416580360592846c6f721191b2e3ef86ca902320446d7507d8aae41f2822c061208941461a781050206435a1ccce25073101361b7804c97cf38945f3504d9c4a4132674c15f19d134be8218d2e82cb41440b250278146409a841c40f24e11b2e61986ca902320448414f39845e3ce2884c6e5192533b633a8ceca20b160490f50f98fba458285bc01f216d034e03680d283b319ac0ec4e6f8eea39ba875c31923bd41161639044a1871f4c861434386ea0d0a6efc6831bbd3dc620b8f7081ab20c406a501f8a7e44c26f9c0991be513de27b901e952f19cc54b4cd5874a33526b9c45f1ae5018616380608843028405184209ddf1d8c7774b0788022c1a3c0c78104664472874c76d1025165e3ad8596a1ab02cc8fc4ef98cea1d8c3588ef90d652e0e67c87d08d0b119c3424883942a28343178cb1142519c61c285c082ff20b4338876d1106204c33b8a8d05860afc6818fbb0f9105f60be882d02fe2e0c771c6130c2a2a345a688151d430afc694cee30f912e0e4168d289107220c3b68b7082fb3a845c1817d070605fc784cf092066084c50189f717de2724868c6670dde31c27a8c40522a52e0e7508f51140e28644f9912122d62e0a7a8d0c9122e26344aa8a0b13ca3b0c6694ea19ea21f740bf87f910663d440bf8d430b763a847c490c98bfe484a860cbff04e53a860be817f13f228c45058f091d41301e2b08c06a06333844e04fcf9f9e26b27a8c17d02fe3c248bd915b02fe05f47a8883320620e143fc87d3215242b61888212a15337842f085e522be2e3c3588bad16a61f1c6c0908185e61e6a818c21310662c5c18883830fa637842f085e5171e3504679844b0d6206045a94f099e123d027efc27504e20c1c1224f418cea1d6c35886b322be3d027b9c3870ffd3dc65f98363135d3d468e4817d02fe48b41098f511e1319d43ad8e9b8d621acc8af821b042e3a6a77cd15f1d9f475c4bd87409d670e1c3fc4ddb8cee1ac2669c359055930c61b98fde97e70d641ae89b29707334c1c389c4959f0dbc156417d959e05f45c1897f1652400451e4b8382fa40045678bf31ee22b3e5678383070a2c7e63d918b24fa17fc8184acf959e05fc4198b1f23d640cc51e90ef062230646714acf82fe2b3a58fc17f106605f42f08b83163e3dca5c1cf7317063c2464e8f64970727e464e89e4963f17fc8c58ef90622138427385530f921c9c3e3417d82fa20cc58f85ed1bb52c7e76787dd1d663b3c0be88330bda16ec58f908113bd2c7e0be88330bda2c7c8c08a54963f05f44198ecf0b7617b458f893312e226a450c8a29138a0d8c0e484051706107c490865b1b0a29cc1df83c105a215344244b1f82fa20cc85485ed163e243c4c2894d14121b9c61850a982fa20cc2f68a37163e282a767c17d106648b40be88331d9d3c264f38f0913c54206840909fa426281a840d213143245ac8ac500b94123b544d9417d82fe05f48054ddb9bb6296a805c5ed20161f743fb85bb210227e450389f5136231ec13489dea103101490989c51432334c4f9507793ba3c344e2500ba45a3b3e8e4900b1d9e3dce52a865f25013b3e7b98ecf07863f9a805ca2b16d6282a0bec5ed02fa0e0c1c2903082fb05fc0be83111bc32d9c83b862296cf146c6f0417d82fe1fe43ee817d19f231ec8198b67172644d20bec17f02fa0c441c1900b20ef063c0c4844aa017367c3118de18a261f220bec5ed02fa35b4818417d82fe01440be8385234d05f662687ff0ff217043e9900b0c4630dc867850d0f2217ac6f0817d1abb357409d500b83a2063c0c68445089604ec8918309223d33de37789d48fdf43cc8e5417f80ba1f948058cf70c1e1fbc2c285e50b0605fc0078769243d418e4f689e513d6343c4f1500b80ba1c1402e870b00ba402c3ee90011d6617b42dd9030a017017438587e520162e748e4505b942227fc4f58ee7137940de4fb89e3241626d46698a08a067084c5005031a1fa)) (q (ReplayFast.packedGroup 6 0x467a120c38716f905f641983831c7e0c4438585bb2236013c860412f84821184097817d0c4a02743ee8833173a2cec6b6829d051e39348b8922b176609847c68a031e1a276214ec461013a1f7459d812f0e0a3c22120c09d1c42118409787dd048220cc59d8d6d163d0a3e52d9077140d090604e84610fba2cec3828f4083a738bc518412f88c2027476a829d025e18944198d6d0c861f74243807d02221904147824124ba49fc2078309170e0bd488d868503a6031c28d8cfc8d0b103c3ee868507460ebc22185e90fea261c2d946858fba01f43ec86850dbe1fd4841428f864e005c3ec840f06120a3c0fa91c4890f118404e8ed5053a04bc31288331ada190c32087dd03be1c143fc87f70b4203d492e927f0cee103c1848e5b175a1f1c24382ed018e350443d40f58652057c00a80cd04f2062c07a4651925625a44d0884882ff248c4b08999109104be04e88331dc611848008c4d0bda0a7476a87dd1ada235403e812f064e1f640fc8deb02fe0fdc208840f0222194473085b50a6617ac55581570c46146c3df86e3232223ac52789d713da1fbc4df48eb9f1624ac4b489a114a227bc4ec8a7b144905fe6f583b107762b9a097c8331ada1f7425b817f0fb223ac208840f025d23ae3ee84b7106631bc0e981111cc216d42f584ad19aa374246ac461106635b480087dd0e0a1fe46aa84290822103c5b386510c462e3c8bf44b7808a01042da429d9dc63b5404e8461096e20cc54c829d11d623b2367c7dd0d9e16ec46a48ed8fba3ac46b688d491d7190c3209133081e005246ac93f11aa236447587ef11d92a6623087dd163a3ac42308a9909c21d7c5679183008912de25b84609533118454c90009dc72e7404e4ed588c22bfc04e4dbb93e60c5c4f980a713892cee1c18b3a9aab11843ee81df189a44b463781111cc216d42f5804502ae05fc22e86230a361ac2637c097012a0574047821f0532143443d4b1da266057c208840f163a194254cc62302ae17ac73084e9008118f641788110155027604e915688cb1c2c71a41df8cf2077a13cc279076d0d8e52d89f3143203ec4ee429d8d0213a493f87910c7909a63e487bf05ce0c4a0bfc46708ca2b3a04ed18702fe09a414e836318de05fc6aa8a1315321c1404e4d5587fe23d45c8ccb910450a76134817f17220a74637ca311466273c25d8a1a9723284c50489cb142a12ee3bf90d0853b09a4937817f230e09a423083630bfe16ec3ee90010b5a16c46268987021617ac0ab80730a36145c6aa8705053a1ac21b1ca5b13ba28a4377916284d305fc23084b709763b547718269122e26344aa8363141509a623084b709763b8c3ee8a99172218948008a7f04d12a664d989cb142227843f7c3171d3909a66dd82690fde27b44f18a991a1e1d148c147ef862e0f4c63787ee9dc728dc4e289f314aa27746188a289dab12ec23084b70fba3ac40bf8deb1daa18945c88b5914152e462ff8b591426243c4a689851412272c50889e1172229ea76ac4610b761f7480085ad0b6231344c3810b021a42f402085eb0d02055c8674deb946e2954514847b21e912ee41684ba9a9b1d1c4f74ae79012201c573874722252b3e87c85ea82ff05fc3858ee308c238d4567870b1dc6118471a8d4d122e26344aa8a0b146e0d8e4f2836307fe0ab26a6c4610e1638d47718deb0c4a12442ff8d4c9bd7118480085ed1a9a3b5254cceb11bd62a644764d4d9a9a284480589e09d630c9c7584ff984423f7a6a6c2690cbe35343738d0f1f361d4c5dc897d128a241c8da4269937a09a44f54ed5938a27cc52a8ed514513b8e4168ee29aab20145dc87f10e8e27aa6a6c5ff1772278a5d9c9b513823e344de417f88c21c2c71a817f17662b3e4938965133a284c92489bf13da2b3c52d4bb388c21c2c71a809d88c212dc04e4ba78b5a16c44c38bb2896f1f7433a91a10eb6457c2b884b70bd617a493f8ba684d30c5c134409d82fe0274312817f08c21f7480085ed189a29fc7fc83f7225a35546a687d90b6a398419380450bd611740ab8b530d613fe64118f8b0fe2451a04eccb101393b4e1a78cdb22dd38d61c38f2086c7282c1b189b69bc3282c5ef89e49a9b251c14e81110fb202540da8d4c98a317ac62885e49ae3284c4e58c6b142930de1ac8361138d2f7e1ac8bde981f03740924bb3928e17aa49cc7dd1ff1125628c8494897724e425d47ef981e272a230c7ef13ce1fbc2308b9d148628f45d98a3b145630dc8db8a3e986f1fbc2308a3d176628ec32f8a2b0fc63d9418b8c3713a2082c374835b011530de5ce883306221c2c1c18d711bc22a4c0f080210d0630da616c4870d612ece3f78461147a46f485489d117661bbc50e4bb3947a39a461647ef8fde11845ce8bb31da530de5ce883306221c2c1c18d711bc230dc7a180710ec238d2769ca3113da293c52d91eb0aaa0c5c8074bb38fde11843f18f651766214451789cf0cbe47c450d4bb38fde2ecc3178c5b22f6278a5d9c62f17652e6e27385e88fdf11845cd91bd0fde3b4a5bdcd211b451fbe3f788330e0a2dec3e987f90ce21fda854c46110661c145cd831107062c5c6b887d321511fbe2aa87eea37b1c1433a85970eb63d044198705062246ee5d687c8a36f1d1c8db50e3a1c62d628dbcd0f143946d61ff882316b246ce3c490e2a35b46b43178ce12475) (ReplayFast.packedGroup 6 0x46f63e98edc8893073c22451b782ba31428dac7710f8546a633986f90dad388600a8e209e8707c411f4c91845e095a238c28f18221f543e98d33051a3d0c2388c910c45467e0f482449df721545e4883f1df6040c7d85187856e0a6277dccf5106e040c77d5185944e11ec5294ef387863bca6e6c6731b99405655e821b00e518c6318901483df07bc11043bf877e2a0a7bfc6fb0ce633f2290c67b0e0612320cac5ff0aaa337c5f68eed1d7a3dfc32986550a4206528adc5550fa219ac776915b1d7906560ca811b109d460e7d98a2322ff1bc4527517b946628bc5f88a369d730ef475c51738f6a0b8439d517181d616228b1c12712e943b687685ea9f0725f47c18978a2af09bc138830b071944ce8fb8cd6a23f29545a58a5a8607290c4e289f306ee0c0a88bd13d14ca27c287cc35f06d626ba87ac21b04d943b629c846318a1430628184fd0ca542f652f866114a942a633e867f0121429e212912aa14707842f085e509c205446cf91cc894b129431650838cea0a727bccf69091e1cfc2888f78a0ef2eb43e14f7985c21f0a5d1c6eb0942349c7aa8bbb098e3de405d81050f9614945d14c478a8e311a827c04f04dd402e028813aa00319e410c86b29f671b943758a209f1b2c6c039881b05861aca7a0c30d04ea0b143e14e9394ae28fc7498a249e1b29544f9901913b93c260ad8c508a833b8c2a0808e9dc719f433f808e8d571aac0074ca99952187a537c67d14de00620b4c32702d13566339848903be35643ec4ed594ba294c65f8a609ab30ca46ac4c7d839e31f2745c5530f85370e52e8a530e8e29826abc6f10de627326aace67067532de11d90b0996b071c20e4ca98cfa12d2626cbcf196d09062de8240979f07540c28fb29307197c72847998b7a0e22367cf690e7e3da44c187428c13284c5068a0923e2272a2d0d217140112363cc904e885b2aec72d821d00e212320beccf708c633f207ac42d13d50086097802102fa19f433f867b01ea05740dc8baa81eb04bc37f817d00421f6c304883316761fe43fb83850d9e170432085a101e91b3e339867f0cfa1b3c6e14609a30e04bc0be867b0cfe19f43eb80210c4a18240af8b55013209e442f8a7f1969182633f867d0c112d562098c7482fb04bc11e817d0042190c5aa4bab812a023c1948c7496ab20cc37f87db168219c633887f882fb04bc3ed80210dfe35740be859d9756005a0bec23d025e1bfc41987db0042357467e864b0b3a2b640be84b115e232a45aa86ce847b0084312812f0fb61bfc6ae8bcf064e2eac00b81b9170e08f25e7c12f0fb6008437f8d5d230e1894626878d183a10948678157179e35546ac84e91c9e1ce42f687451aad39861ff8a189aaf20142484bcf95e22f3c7e04c4d825e1f6c37f91870042355c04a815d1aaa356473084631c9e313453f8299202d398609780210fb61bfc3128be89aaf1f6c37f8d5d15e2355c6ac801516ab23945aa4d578fb61bfc6ae801d1aad357629f85430dad355e32590a719f935560db81b9230932a6325909719f931d68d483b8979f1e64149874316aa13a40224acf85ce0b8c36c48e585d20bb436c44d984162732216ca2f1ba2447a212c28d0ec21cea010c12f0fb61bfc8c384250cfe19ec010815f152610b42f58c4d0132136463a40219bd60082216c15f179e2a4a212c12f0dfe2b3c3ed88e50036007c1938bab1952025c3c98dab203a1b5c11c81f121120144209811710661f1c2168429084a1ffc1db8d5d0b8132a609787db0dfe23941939187159e2bc4208917290bf01bc42f48e5825e1bfc3ed8ca90f2633dc36b85eb095e2392654d187159e04bc3ed86ff15e210440ae83f722e617ac194808f08c62b4436b4c758c460a640c7822885130a241db4bff8132025c2094bcf98ea32a2578ccfd0c4e2aac36c4acf825e1f6c37f9187225a2b3c6f58dab1c5e2bc45ff4acfa30e44b409786ff0fb600845e780990f26407436b84af0a66024c1938df1047207c46ab83b902ae2b3c41987c708661fe2567c3bb0dfe2b3c68f8b5315ce010e8b08a42804319f433f804300420114637c62f170e187a5e7d187225a04bc37f87db179e20cc57883271756005c0ae83b30ff20e1421a8e8a95e320cc8c3912d025e1bfc3ed8af11ab235546268c6f00320c243ca911a979f04bc37f87db17fe007c1938bab002e05741dc81f1179d2ffe8c3912d025e1bfc3ed8af11ab235545ff8463043e17ac3ca81570db2188c171851b0a261f0a6acc043008a1b726aac5e10bca057467e846300892bc68968d550f1a367c6ac815715e12ffe8c38c4d025e1bfc3ed86dd0dae1e545ff829902ba29fc1da4a6f895e29ba721c82f015538be19390ec9c43006400b84b69bd719f433f84b69ba30c5c4f54d55a25a0a3c7eb8019002e01146a0d0a3133508f636c823d03e248e47e04cfd8dba2ffc36b4cf78a7a14e436b4cd59c86288a5d9c6670e3d2e4e26e851c971f09e4114832701212d561948b54963f2e4c58f8a2096fb499c5284b1f99ee293a58ec7d50fa60a4c6994acf86260ad415f83b095332db44664a7b858a0882476c01f1cb523ae3ad86750ae1235688b909511de316c49b47f58cea0a343b287408d0b013c13a4487853a1ac4230c50f00e502fe18b80be853b1ad416286b0851f09840ae912d1bca023a130c095012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232c45480351d32026c0e2893f212a1b2c49b88ef1f5a399467a8bc9161a30447e8c5f3073d375e3808ff098df006400b8015007e092c139826f06ae0e040fe8ebb205e40f2576d1f10f963f420a0c015002e00645768c6f02824252637c7dd1bad05060a08b691199309618b843695db309437f8aec984b005c00c801502822334022824b197a233c09780212406187a576c12f1c3a050465e88cc8283092c00c8017002a00fc46a81411d7523563858aec8283005c00c8015008a466c63780211c3a050484a86371ffa2adc61288d49ffb23bc00b8019002a3a3c49f4c898bde15ca0a0c8ef002e006400a8c6f127e466c0108f01007e30cc64488d9186240f41c285bb0281322600b8019002a01143828c89085931be7808c6f0fb61f7449b909511de20cc250806b207a0e142de87ff13061c1455b4c6f9066385c81e8015002e00646eb90951e020114125806b126e1bfc6374f0f98d623ca6ebc5b71bad32263248c889ce30ffc66946df802e006400a8045186642542c286df1d1233142c18dd7126e189424587d5195a32c446988f3249a41ac41088250efa0fdc21286db076537ae036828d1e1d02a63f180150032005c022824b212a1f8430f8b69119a18bc41087010032005c00a8f01041602a481489350776362e4188d8a975f006400a80170fc61f843be80450496187c37c8ab6966b305c84a44718abe19b43e84203a25611c2054c8ef01522ebc84a40a986d2361c3be88ef0de2005400b8019119622a401a8b35015224dc32f890d22121e1c728822f10c233d4871849b1ede409c40f8251232e080c7ac4b35802a006400b8045049608244a98c0d126e250c81240a9802a005c00c88cb115200d4022824b166a37ac3ef84b711de189473188251042337c16e877d0c3e4094380865d12863c043a38c0d17e21e0c80c82090152438c8094deb802a006400b80450496425460b877d0c3e1c044778f01175f305c59482dd0c5e005400b8019119622a401a8b691b0e11547e18eba88ab398c66f8f6f1e3e115467a4b358de223ba062c0c5045348d40108f88818b03141b186ff1bd503161148a5b00ce0e1c062422984521f74021422984520e1c147c70b0ff908a635d8a19138a010c0e48f89246639c435d89f314320d641ff828f166a08a25d3cfa90b0d0a3e55f8643051d08a65d78ba718220a4c11490ab02223ea25d3c53f174d2ebe2d685b30c8619044a38c33175e09e271cc5870a2e33fa6f5c0430fba16dc3fe8389018b1bfc3ed8b3b1bd616dc06285871f1235640604deb8fb6344659d8042818b1bfc68887db167637ac7c485b70fb61f648be80c5215612240604deb9a221f6c59d86730182010a6aacd5514a9344606789dd06ae27141c488331cf6290c080908f14512e868cf82748583446c92e82c080830434085859d00811c5e3ef86d7216637aa2d3cba1159e1e5468844818fbe169c0db8cfc88db1f6c3398ffd1c710cbe2ab88d1100a15cc15981770a0a2f24423805f10de22c446f846d0902038419791f723f61f42240c009016a403c240446d8aae15cc282847b08da1d548fb80e1016a02cc3e8871720f947de2b985051dc247dc41b526799fe161c2458620a4c31c14574525f9c7212c433986fb1cfe07a412e842ca4bb154c0388312a4b701b431043c1942232f452243bf87820efa854c62b24513f062e785d1073206fa771c67f1dc642a40498fc0a4b3290c2f98a3889ff28fc3a384fea49719f4925525396d2283a928cdfd2489492e22e9004a48b3dfc4125239941648de65e8a2ca46b2864919ccbd149948be23d891ca4570fdc1d8916ea3c708fc30f4d379a6e478c515516f880a45ba914ca45149a1d1c52451f5945211ec52a4f7f87fe283a769cdfd1b9134de8f18d369bef26e462a8a0c9b2f2db45074ba1959e2e82612c7db23521e4c7bf41d59b2e47d419c41a79f9630941d94187830e069c0ea41bf900a202427d816d1fdd03be6e48625166e03dc76940c18b6e1f7406085850b0e145c247801d08ba37dc08881b70b5903062db81bf0c4a41e459b80c1215603bc22e806f091d06fe90885b70fba1ff41ab8383019e04749118b59143226cc18b833b06720abc91485b70fba1ff41c18a0924222864487894d0caa06fc412840b209948a62f685f320ae283c7b485e8a4472d644f05219a43239b20b4d06102d20eca769cc7b1da5487e13c8412a42f16dc90b920ea43717b482b4289864e0a2290bd2171f5316dc3ee8fa9166d485e2db92172433025c0db8b5796ae41e290bce6d0222161400e8617091d4846385882d1cf5483e3ee85872156030400e91d3966e474c2d9520d844a0b320b4c32902d1482624d849f14d907162fa81c4a40f113c25352059aea29342f78a3695830c5c56051fb9fd219b43aa51f79f7e0c6c3aa91f38cde1f428f5c7db0e061fe227fc9fb09fe28328f4c9fb13be35bc4d842f999ee13b20e1c41b083a0be40e151e58a3618728f1c5570aaa28e2182c23b060a09ca8efc01d022d476e1bb831d01a20cea8ecc31305c20b941d851d1a37602641738bad0f7d46ee29b91ba970b07dc3eb8b850e76143c3a151cf8a1a01ca6d3c6731b4d4736112861ea397461451a4d7b8ec235ec3e051c9829a47e28e3c9b1017e277a8e2c21b157947063758a0891e7006400a801711e5) (q (ReplayFast.packedGroup 6 0x1e2453581d9107503e61bf80170032005407c893503fe234c295c3e51b150dfe0a08bc7007e3c043768f0e83ff00fc10940f986fe005c00c801501f224fc0a08bc7007e3c0437688a9006a07fc4128369045e465c1a984b70f9a2f8c1a4844f21c907fe29588210f12005c00c801501f224fc46588a903fe3af41a3915a83ff05045e3803f1e021bb42958b4f10421e2400c8017002a232c01a840d14d608bc1b4837f116e21cc07c893f082e22a436f86c5120222943e78ef70ab20d442538107008e423412b81ff204d22960a08bc7007e3c0437680170032005449f822f0d8a22a401a87d103b22f8a36fc93f115200d43e587cd0cd619a41a8883f016246342ba452b86fe005c00c801501f224fc0a08bc7007e3c0437688a9006a207c7ae8369045e12dc63887cd0cd20d4441f80b10bfe15d21bfc37f007e3c040a08bc70dda006400b8015119600d4117840b081a0f0c430437f8032005c00a88cb006a208c4128b310f1218d443040f9985203e20ecc49b11dd03e60a08bc7007e3c04376822f07860da40ec8019002e005446588a9006a1f448cb8ff70cbe19ac334840b156e0dfc43080f9107d0f0e5a787870a561b1a07cd095007e3c040a08bc70032005400b9197080a234c1fb822f06d20d440228c3301f240f45c685b90faa1b7c662854b0c910dfe7fb8d071d9621820ecc141178e00fc78086ed0f960dfc0ec845917f90dfe3e7803f1e0205045e380bb06d232520ecc37f0faa1f4c0a08bc7007e3c041e188f30f9e006400b8015119622a401a88a510422d3c412877d0f120fdc1b48ff7195a2184469883f1a6609dc0ec8eba914b05045e3803f1e0212de3e787cb0dda31c440f919686ff1f2c0a08bc7007e3c043768019002e005446588a906fe425476585610abe12dc31f858f242912de0a08015002e00641bf90950abe15845e3803f1e023b2c3e588cb1152209447786ed0942349c36281a117950dfe0a08bc7007e3c041e188f3082e1aec00b8019002a011446588a9006a30cc5c684b711de40f43128649008e0dfc410882500ba1e2479a8455053e254c55b86750eb6087435943c3807e3c040a08bc706971bb4635432b8ec619d47a3422d845e0da437686c30f9a0d441a681a10cd21b1c7ae834b0202040c25188371efa08b2135c6fd0ce61b72101c371055900fe13588cd16b209ac19582030efa05044668019002e005401f824b0c4a18bc315881f212a233c83e86cb00ba104c710893717b61f4c479875d0e721cec27090d9052e25ec15a826e84071df40a08bc7119a006400b8015182220d492686250c5e18ac40f9095119e1b2c02e84131c4224dc1b28bdb0fa6412447983c31af6080c469432b953209ae0a08bc71d760d7c75d8019002e005446588a9006a3fc4467831704d6344c19588d3114a0f841f2906b077630442798337017e201c6c7893f0e8a0ac45e488fd11e6368c4118821081618cc67a48fd9f6a138489585e90c4a4902452c019002a005c75d8ff104d60cac46988cf008a092c45288fd11e6375c411882107ee050402e8019002e0054312862f212a38843ea83b1051a0c448958c6f127d23f675d826b114a006400a80171fe2050419588d3119e046401f824b0e1e208c41083f70c4a18bc84a8e210faa1f7c1d8805d05320adc8ab48a5802e006400a804504961df445288f30efe24dc380861e914b050418b8d890032005400b8ff10656234c4678d13008a232c01f88a9006a092c452881f0622375c5ce893700ba30443c3826f19ea07f419b83d91ede23ba452c77d152242541a780f9069a344c00c8017002a232c4548035104a2cc431286cb1c4224dc3e988a51fba429c49f432b862e344c00c8017002a232c01a8a7319b610146568bd916ee37ec3be8d891662189484a8a6b0d962cb444b89371e6e3e2c118839d1a5a0a94140426b9d760c5c00a8017003200fc619824b207a0cac1c083bb066e0ce40fe80cf04d610e409d432b802e006400a832b126a40f41c08ebb11fa361c1fb8317069a0d3c00c8017002a232c01a882316522094598877d212a189470986cb017624dc35e87d0865740f475d80170032005402288cb006a30cc19583f710462ca44128b310efa425431286350b5e1b2c18b834d1c2616e449b86bd120224fa195cebb0032005c00a88cb006a0c5c7fb832b11a6317c8178a73080a2ddc19c80b312090cae195903d0702006400b8015007e092c1d8894305320c2c15b826aa05f006400b801511a6317c69649438e1e005c00c8015065640f41c08ebb1fe2233c20b8141007e0ec487d828d09e613848178675128601747fc502f851a006400b8015205e44ac3ec8625170e434a817c3171fee363c46588a9006a24fc8c68c0310121d141ec87391e3e1df46d4432b802a005c00c8ebb1fe2233c20b88cb115200d43eb83150faa0cac8478d8f20fa3fdc205902f1c4242543178c17032a1df46d1893f214e23ca847c019002e00545ce8934a0fb1f5400c8017002a2ca441290950c4a12da817d03d002e006400a8045006a30cc312864b104220945c682dd231a3ff27f8c4170032005c00a80350b8e18ac57e864910420fdc16e83171fee32b44698ff1207a0e04817893507ca23f2817c62b0be6363c7fec921109e19527f8c3171fee2bf4315882105ba1df400b8019002a) (ReplayFast.packedGroup 6 0x20b43fb87f90eea34745a68189151a01842f687730e8a2c7c03e83850b7634dc6fe9063244a0c5c06383ff1ae1031e67c882b226a15cc23d8cd480fb1fe41c48447018e448c3fb807d0b81031e840911a80fb111c063893f002a34f403e81110b6a14cc55587c691e72c7c67c82f121fe23ca178c69705e249e255aca0113ee343c4fc42ed9396271c4e48ee713590bae14d882d0ff21fdc1348b4d0312060c3ba8d1d151a02a43ae80610bda0bac1c4844707ee1704176877d126a104463d8ab5104e28b255acab50aae27a452289bb0fde274a55ac2f111e72adc41542f185e20ca64f78db113d10bc65e189bb1b622702176d11b013212cc6d5861f0cfe08fa175c7f70ff216ec09882f10fae0bb47178329200a023c257911b0efa24d46fe864505d606ea178c2f10cfa1f62178c7d90cfe318404742ed8fae44345a28e3b0dae0bc40f9429b905a0a6c3e3877d04d21dd468e8a8d0fba02a43ae87db169a06240c180610ee61d1455a87db0faa23cc3cd82f305da2e8255acdfd0c3620ac2028ab4853709a43ba8d1d151a02a43ae87d5169a06240c180610ee61d144168553013223cc30d912305362e86223922b16cd23ce479844b174123ce3ed87dd20c637f4479838517432ffc8108b7da2de2d9a479c3570fba1f6c479838916fa111c1fb9123229a2e844df4b678fba37f43ed882b18661dfc5e5426996ce20b440988151d4201c430986170a2620b43df877d0fba34dc6fe80a904d236bc3ed908d18da2802846d08d18da27fa846cc7b1c11402e80585c084d3063c1344ea1905a204c40a818f00e60afc750507d947a18dc5234ea1905a34a25b3c82d102620540c78b671d4201ca5b3c82d0ff2063c0388b670c2e144c219826984d2186c1f740a9905a1c143b6907d01521f4c3fc8813102a063c15f843300e6145c2898d0304ce09a2054c76d0e0a20b4054507d8eda1c14416881316ce34a2827c2f105c61f027bed1bb1efa1aca21dc7c308761efa824c9d90e8e275281ec4890d6d2f1e28d8061178d006600c89b6a05f205c8f288149fe318bc4f34fab8372192a724c8131c9220527bed1d1057a0c4a617c673185d3dbe3398e5b08da10b425791489e8f150c3254f359a9228b2720c6750eb6390271ac7031c692a96552832b8a2e0caa5c7cb8f04f207dc787c329011d2d1625a908916893c0600f867f1c753b2e33a8eb116ca396c1948489011d3aee6ac8e5a91db407436e8e3b229223b2739c78f0f220052338c6fb0ce22b62715c7db1c5532be4f08caf13cd11ce41d8473150538a61c3904e9c431cec29e87409b5b1e5c6d64dd78e761d0c28784ea9a83145c2c34cfd81da063c2c24ce9a0c220b430b901095ef1f742598d5d20f1186e010861b105a2bda638ccbd141531be4f48c31997a2782608c3b7076206c42094af79862008457b8c11127231bc2f6802118e234dc5b489e7198b2f0c4dc4c71941a27845e289b298df30c40108af7182224e41c391eb18de28345048a0f1ace284a637ccbd143e28e462d8a46927348e449c8b5913c2283c74c89b298bf32f45044bcba4922f2a619ca49197a2852618c02115ee48e2608c021182230a63158a2c9823008430d8af70bda18ac5f1cdfd13d2287c50787dd1efe3acc4dd80dd16320eec40a876d193e0f0257bc0210c360e0c1f28daf105e146c30e818915ed2f2e57e8a46978f0ecc39e818300e503ae075808e975f41ac1d94ba1825e28c45e285ed1c86431a053c317014d07860f08a939526023a1f5c29507d523ae33a85970eb623ac21287390e760054867916d1526406c0c68ce8880f1e242038822971b19a473944819d1212048804b8189b600525b8c5430c912cd66ae8cfc964b39f44fc4ab78c56291254cd04312452a4620883b09337104400a40938fbe35aa048c701062209b2047c08f0126024400a49538f1a19ec3af87c30a121ce24a1c1510bd124fe8358411088d24ee1c285bb0ffd24de38585bd009e2e8413949358f2a1e4c00a4905938e08bc68b48fd94d6219c54188e9121a1e2a47cc67b1f5523ce4dc89d1143a28ac6188a3a91df19ec6ee48d9863e27ea469c01d2155233e0f4823e919b1bc450448cb8a2e063c31048a98c56443a452c205000e3fac19b81771c51226e7da893a8bc700e401d82cc8a33208416e882484970e0459241ff8c6e316a0d1c6750ec602a640986b10a2e2dc2022ca0f0bc6274a01fc5190b0500d62478586803311ec4da40178b06161428c86da802b05045e381a3182200fc7808ebb015223cc12586df156e07fc01a89370ce6005c00c8015008a1be46a046df8de636da125c0a911e63aec0d18c11006a24dc01f8f01002e006400a804504961df430f86e30df236dc46c46cb8c0e0dfe3a68804815300d449b867b01521e3444d40a9815207fe01a89370fbe2cd20ecc33b066e05dc1598b808347068c01a89371042189431790950fbe38820d1c0150032005c0d188cd006a24dc01f804504961df430f86e301521be447788d911f211ec586893e81531df40a08bc7002a006400b8ebb006a24dc022824b0cf640944cd80a9175d068e01a893707fe2db43be88250c4a1b2c8d840f9a18215ca01ac141178e00fc78080f9119a0dec37680170032005446588a9006a08bc1ff905306a6304c3e6832316b20f0c41186c50346))) (q (q (ReplayFast.packedGroup 6 0xf04063416180fa1bfc0b0907d05d5031e00c81f700fa1bfc17680c705c628c481d89e4818f00640fb816100fa1bfc054843913da28c490b907d018d163e1ad835089e347c44f3443985da197c63d81f70fa10bb600c807d0dfe1c2c05489eb13aa293c51789bd242e01ac51d401980fa0fe40fb8161105a0bb400c912f070a37f421c88130bda031c62589e2803302a403e870b0ad2058413485ef00310bb60b080a9156e0bb200cc0a900fa07dc385856902c209a42b980190c560bb200cc56908f6006450f8e9913c510e63b987b115de2ce422543f980fa1c2c37f816107f218ac17543f993a6291c50780fb13d107de0b0807d0dfe1c2c3e781f71a6e10e42cc83f90aae08bc278912f141e0d8460944f187f2155c03e816103ee1c2c054826887f301f40b081f7015213c43859237141649e40fb807d0e161bfc0b0859912ee163c21c8d370dc620b46b683f906ce422a2ccca470aae28c22c7ca1f0aae286a278ca450aae28ba21cc9d30aae273a1fcc9b70aae26ea06ac07100da187406a4397a0e628f20fbc2e302c201f438586ff01522c341cb83c103ee15741758a45143e274c523858f13050f062de80a9105a1f743fd82eb0c4a2cdc2d6812d0b0a161c30b8f90872f01f437f80a90e160b8c58681610306485c0fb42f19f1627620fbca0d13a228f44ab89fa83071f2c2ae8a1f13a647c452340c785d62c34175831700fa1bfc054882d018e17b470a8b82818f20b4054807d0dfe0bb418b82eb05e2060c385839703ee38540634183880a060a1cbc317072e273c71e8a30872f0c5c34541f7815201f438586ff02c20bb418b82eb05e217b41e0882d156a0e5c724851303ee10141fc835b139a343c4eb43f99b160c5c03e870b00a21bfc597834f178a2fb407b80cf1f9e0e1409d8439039e39cc89c43c18e8a1d7455a8397880a031e06381f685e3058403e86ff0e1602a47218daf102217b43a2875d0f620fdc4a7838511e50bb617580a913d63744054807d0dfe293c38589d506b608bc1a683f7080a18f44ff42eb82c202a41e0807d0dfe0bac509807d0dfe058465e8a4685d701f438586ff05d60bb45ac89cb045e0d6c72589f51ffe0b8c62142ed82c231ba175c9e3139a282407d8a2282c301f437f882d02c204ba171c82d19d22ec2169ccbd13650a8e65e89f484d329144e989e913761fbc51641179cfa277a087ccbd13f903d604b80950f3501f6151882d022e1fdc07a8269169a01f440b83ed20221d743a280a9021e16ec81b905b05da0b4c4d989e1141627d418c8e9c85a70bb437a82d313ca259c4fc42d388f649ca087c82d022e01f440b80f504d21d7405482a3169a06041f690110ee643f463d82d30fa2043c69b42d38cc23cb2154c6f5176905f633e817c854720b408b87f701ea09a45a6807d102e0fb41dd901102ce1d7405481610b6e16f470c8dfd07f207d415189e713a227ec4b38a0c85474444330920b0aba0a8c4f0823713e90a8e1fd84031302252448589c9136240ac4af8e65098a2e5a0faca0f07f627f20cdc9c90dea27da08bc269169a20b403e881707da40443ae80a922de045c0b08b66822f31ec3ed8cf90fba04bc15440f584d21d74416807d202203d40548775102e33c408b87db025e2d341f68b7c822f1f6c2c285890fda16f40279035003e3fe207ac82d04d201f440b8cf120221dcc054811701ea09a45a6882d00fa205c1f6901122de1d74759818107761dcc087819b05d6172450789e9163226ea0cdc82d00fa40441348b4d102e0fb46e440cd819a023a087c09d0bd2179429d84ed0cfa33ea07ac269169a20b403e881707da40443ae87f70ff20d5c7598c7b048e0eec0b38745015207d42e0858d021e0ca407a8661142a27047c98a32821f03d417886bb22de31ec087834f069a0e5c1ca80b90336078c1698235111e224c596888910ee3cdc08385c724720b8c74c82a3041d0bc68b78c7b025e23fc91c834f00720bc44f189b51312013450442f188f615cc34a85ef0dce291a171c69b192e3a8a0fac269105a01f440b901119e21dcc05481168307277c4ff903b1401045e2c49035185633ea087d1c713f101f603e82690eea3474546810f022e186c1888ed2822f02a4134875d0eea2a340878d1d00fa2d340c681890306018441681f5022e33e4154cd370fa1045e18a8c7b23b209e41d983b70852104414c87ff0036045c80541f5815209a43ae8775151a043c68e8d3700fa1e845a6818d030617b441687db1c560aa4178831305c62b3c30f87d70cfa3b8c24b80cd18c203dc2cc81f485e337f469b8429070a18f40fa8c7b18920bc2194ceff13d50bc64de8f8113810a6e24b91cc83eb279c6628a2a821f09a403e87b70f422d340c481830eea347454680a90eba17b43b98745105a1f743fc87f70b760a6c59d8309085218f4178894b021e407c30f86d703ea08fa178cc7b05e207de0fb89e485e30bc419489ea85e32c7c67c84f10aae2f0c17889bc89e329245238c6b13a5043e4a584f11b2600540dd85a5021e424c36b429b905a09a43ba8d1d151a2aac14d8938955720b43ee87f70b760e243fc429b8bda0baa03ec2690eea347454685ed105a0a6c03e861b16763b4c49c82eb905a18ac5f18a2c83ef28c45178c87139d04460c18d69076607dc14c407d84d21d7405482eb0536) (ReplayFast.packedGroup 6 0x463c906419b93be281c5e580d30fb627fc37f883316761fe473d819b13920d5c63d918f06a2089447c8db714052f2e06987db0dd225264198e168dd3277c0ffc10f13ea00645dc8a06821f043c4fc8019140e17cc302860313fa1ba40ff85b7179507fe00c8a0701a6277c37f87db121626044a487f7106607fa5e5c9fb13be034c37f87db0b7a26c461289f516762fb45018bcb11f12fb64d889df06ba463c4fd8c7b01a61f6c5f68bcb11d92fb64e489df121626044a489ff0cc2066c5f646e998f6277c06986ff121626044a4865d0ce619ec4ff827114062724374835b168239ec2de819b13f6463c5f6c7671c020d445e48227180d2f8e2de8fa6979708948f4496f83d20872087c56900323d32069c0d313ea25bc097810e81a7034c4b7812f13fa27e400c8a070bee155c5e58bed136125be4ef80d30e0a28044b789c9045e2f8c4198e7b13f6468c5f9c5bd15d12f8e4fa916f207125be4b780ef13f525be4b789df070e0e0c4d88c2513e925be069870912de2ec44fd8833187d2ec62db8d4292df034c38487ff1cf616f44fd804f16d247a44fa87e5844a2352374c90b1302252400c8833140e07fe4fa916f19a5034e4fb8a0113fe034c4fd865f182e1df431784a103fe372430d8fd281a727fc0ff8a0101de272437480d281df1f7423280ee81a7034c4fe862b140208bc0ff85b70fba27fc3f280f70b66125c5a447e5940207fc11785b70fba372441987fb18f60d5c1a840d383fe16dc4ff801914022ec44e486e9045e2f8c3f286250c82190c73c8cb1140625bc91380d31f692f8e2db87dd0fee20cc5a484971b0641e25d8c7dd176203be59d816101dd07fe09789fd03fe27e45f189b097db2f0c4ef4be38bde18ac6e484170aae242c4c089490032281c66f8bc31f8107fe09789f913fa280415189fd070a27dc0ff89fb0fba16ec41987fa97970e1450087e30e0a2ba479089f70b7a27ec7b28dfd18b627e25e2c5bd0ff92ec61c3812f0b7a2ec414787dd24592ec62de8e3e811708140458fbe975714bc1688cf497431bc46e34b978c0e401c62246cb96be1b2c5e48fa5098a208a5c9c90d221221225c1c40110452df648881ca96f718d44888654865f05dc2bc402f865e00ba239c31d01ae0cea045c7cb0f9e022a1bcce0f0d2e1a541028472833f067c0d2915c83870de40e1424f99a2093a5b3c7cd1a0d2d163c88f78965f007c92542e3803e0b8a173c2e722e523be0ac8baa82bf1e34477415399462aaa047c153011d05660ac808e81cf039c04740e981d2023a079c15f011d032e065808e8187030c04740af815e023a00ec01d01e5058e00e816282270074089401b8036058a567c31719292b365558b64815302a451842f585260bd2064c0c902252ade5bb89e682ab05540474ab58aaa2b82555c3271e1d15ae3e588050ad61a520cac51903292a361b4822d1e72394408287cb0f9a341c36a8d8910c12a2e2ae8acc950b03b4308858494f70c5c32f835b0dd239724dbc22f06b61ba47c249b586c20ab240bc81707ce2a2c68e8812902f205c30c8d9c81070204041878a93073dbc72388ec92bf16f43fd49398fb62a12085c10b212508f611e8af722fa23ce258848088db007c258846c90ef1df4655482d83722bc2408c7050ff91ede13890ff0032451c3a3877f0efa13fc30d8a1314e232e230dc70b070638fc4198311126e026488d42718fb62cec13844af982e28ea138c4ff0f36056c02785b70e061f6c00c84af1e0209c43f987b7009e09bc1838f01061a0a6430d47bd8cfa1784727901f0f5b24d430f461b809e09bc1868fb50f5a01cc30d86d91c761b7449a84631c9d186e30d8c2b22e11eb6027826f061a3ed418387ad0a1e3d4c08e8ede8f5b217c3d687d70cfa30448d2877d0c3e42243df47ad8db238ec3d6848517251ede133854194f608840388d2884e31c0c3ed8270895f056c27f879b044a16dc8b280190b6e010c0b084af062e2b7460a894d130a28545bd8a0c84e309cc1388f01061a0882257c5b716da47520adc4af0a821e543c9815a8a8312bc3be84ff0e061f6c3cd8793126a1ef42a086dd0f6e38ea2a0cb0f0472150431ec63d0bd64544855454182ba15020adc15b002912be38184ff0f7a12bc04c823b195237b23dec79b0e060302257c4ff0e061f6c033838300321e6c06284af0fae19f430d815b08261ef47b4848f0c1a339c91347bd8b06161c2f6811d034e484a0adc61b0cfe1f5c033838302b618f431281b918ea3722257c6d90dae08e42578097096a1ede8a488d2895f00548668d5d19ee12bc047912d229617b4909479b8b7a1a2e1c3806689ff0084097868b0f36006471a916f2012372459484ff21e5150604b863d0c3633ec2a047b18b76043472a468b825e1f6c59d868a8f3704bc3ed8b3a8d17008400c87bd1f1118f600e80971e11187604c91e283ef007c0fb461b8cfa19fc04745c9896236f22d2c18b05860fba2ccc3b704f20a6221cccbd13d10fe6614882087832cec10942ed937628b44f4907b13a5031e0638a3285d7078c5ee42e38e1207de33c90b482c33dc45f989e0818f27045248e9913dd02a64df8a471c8a27b203eca192192282a00cc3f902c2031c00c807d0e1602a48978b0d145e286c4e78a2b0cbe47c20b0c01900fa1bfc5188b0d003201f437f8a3102c2)) (q (ReplayFast.packedGroup 6 0x312c642443b90020f2c6e18325087604bc854443b90020f2c6e18833064a1d14315862f2452328c6b68e7b0b6e003c90743cb96de0f2c2978aa9064a33c421d90fe87972dbc1928cf915523ecc6368cf10d82127c1e5843ba21218d421d4b6f95523ecc636832519f22b8c5548fb318da337c1e5832519f242445ba8d8719510f2e528874f13322aa41928cf916ea33c457190ff17a62bac6588f8b19560b6424d8fbd133e3dd41e54345868a1f4259ec5fb1b192aa61928bb686df15743e8432586de2004192877d00fe370c37f8a731042208c069923f004220cc73d862f19450dbe4008325126a064c3be807f1b861bfc678922906de48f44198b4f1042208c81586390816328c6628e7b15aa32521b7cb6f064b200403f8dc3064a20cc91e8b7d100201fc6e186ff0fb60dbc1928833247a2aa45b48ca30b6e1ff413883889553200403f8dc306de0c94419923f247a1bfc3ed879b0426034c5b48cbd104a328c91486250b9241e471780f321d90dbe400807f1b860c94419923d167a2df2192c80100fe370c37f87450f7e151c19280d306de221459e9205100201fc6e18b4f1c560e145dc923c910b16f45a0436f900201fc6e18065245209c41b787bd871238aa1b7c80100fe370c37f80652452008473d88851c550c96400807f1b860dbc5a7407f80fe48f41b28cf1064a1ef491f8b691b0e2d6460f88231662328c3128cc50fbe0b2c16d8015155212cc672432580fe48f41b283248f7b200403f808d19461ef40b1810d0fbe025c91e845516b248a43128afb096246da3dec07f032648f41b28cf1039248fc59f8c1f083e208c1688cc4811b2da491e407f80fe1df4046819319e220844118633081610ee6628d8f169d01fe046874510021154914807f0bda1ef421d86e91c9d1ef604a841702ba17945a78c19182a328a03fc80108aa48a4046807f082e1ef44048325077610440ae83b3169e1f545558c150b92328a3dec08d012e01fc400874518c20c443e18ccf0aa6144c72744558c5617cc66f892119a1023622a80150a3e2004046922919e2334a22ac9350e8a01fc400808d24520c243e1854700c902363a2807f126a023467b8b77194610ec18886e90f8610ec3ef8cf7080a24d44128625064a0dac0b187170966010400a85530b62268c11d85130f790c9667b831f080a1aec192443b900233dc18f84050d763184192c92d08a902363a2807f0876103c00a808d126a2b2c60c84b31b5617ac30f867f0a620c9411f443b8e8a01fc49a8417169e305465187df0b922b2c55583b320d610ec66785130bd130561af8cf10c5e305c5818d2119be14642f18e25198a368c2968a511a461d4c78f408d811a328a565c9350fbe1724079867f1b56167203fc07f10021c046308acb19e233ec0c98c150c66331267dc8010e0231846838acb19e2005428f8d8719f501fe400870118c22b2c6788821104a103403f874f0e8e1e0c66f817e80ff20043718701209231846368825081a2b2c20b87e319e22d3c92a83db00fe3312668ccf119a12b2e4968317169d1156598882519e218d466280531eea2b2c22a4d079b0e1c0437182cb18da412420b8cf100fe33ee6628c15982a2d3a67bca0315971d1c4ff445592d222ea03fc07900fe18cc565882108aa1e0c3a98a50811b02346364cf18ea21d3452845398a7e14e42f04ce9926a189c30f4ce79f6645fa669c5f30c56337c28c86551222331227fc61b09fd3066321864100292ede527874714ad0dbe1098c1919462edc1b7923c976f3064651870b106639ec7828c9486df11945db836f02c53066317870b0e8a2084633877d247a20cc8324bb7872211940b18bb701de3252442c8330dfe1d1460c8935110a1efc3e080990a6610a42198b790c3d306665187db0dfe025c2088c19003e19fc25a8dce9833025437f87db047e23bc33e8c190db12df665e9228967b008427f892b8426034a442c935002a0c243e04693864247ca085c7df1d1216b4086810b166912762898552808312c425987df00810c9618887c2811b18bc66f8e63011a2484668408d8c5e141c71288210c0a334459e8783167e12744958a510b361d4c3788847064a131c442811f0d262df40468b4e99a31464412840d198b331452887530ca133163a7874702fd32a63a3875313422e4c52b4ca3947e1d1c51d4c6198c241241ad8b4e992b28cc3a38a2e98db28943a38a2098c327741ad89f2969f35344f5416393821d1c4de401b82c606bc00d4163a33a06bc0b140e58ca6195428080e48ed72d3c3c3876a988b11ec37887cb0d322f04105820d040a3a544258bc90a0e14042bc84cd01ba0122621c3d91b2a201a61fc6fd00b930ce1028698984b0d7c18b8ff695c71e1c5714c15862e0d7c5e5c3db1afe202256cc8f91af6262a374c701062218ee66787c283ff0ffc101419b8c763a92087c1a11049034e4ef81ff021e034c37f819b13f220cc71f89df0ffe2b644e4838513fe1fbc4d8410f81a6066c4fb810f0b7627ec5e589ff0dd22fb63ed88330ce12f2e00c8a07033648bc4fc410f9362043c4fb43f1a4be330a087c19b13f2034c37f89df01ba006450383f10e8a066c4fc810f01a615e464f846b1c6627fa0cdc01913be281c0cd89f5021e2ee20cdc01901a6066c33986fb1796277c3ed8833167638ac73d88ed06ae) (ReplayFast.packedGroup 6 0x363c572807d008a08ac7e1800f123e283c42c8847113221bc0b781fd04161a144e9416f8ad20f2418c8c9702de0cf2007c7ab011a0f2440485ed0e8a01f418c8391078a2b2419e80cf0b1233fc007848f1ed22d148c4806f00e2421476f8e4f0a862f8414b86ce95931eac1e488090bda3f0c38785071b1e08ac18c8029040a216444c91f9028e40342f245a1810205320b7c35d05f501f6782807d02de04bc3ed83c910020e443d587450b421a1c573867b0f1a20cc37f8ad90e7516861e487ab0e8a04bc51786fb0ce61acc0fe8c9706ae20cc49c407d808a20041c8807c82df20049028c9c808b0c6453883fb17721d146b28b6104ee05bc343808d1e0a1a440228a31025e197c61b8a2c808b0fec0228319184e3bca022cbb914e21d141fd8d6504ee05bc343808d0d222d8420b8ac90d0e0c641c8804518c21682564c39101de41b2348c67b077d05be538831907f63a045dc850704562d840b7835915ba21645648d65111a07745fa821084571a444c280a104551a46782898d0d2226944198c6d159207f43428979041626643828e7b17e626447f089748d0b38fc3858383062216f43424c6d842638fc2de835d12e91a461e483190d22033c8a14c618cbe30de2e687d098631c04832469180ae014c03b807900aa01d4618817f1e0a26341e487ab101217b42c4846b06be2b243488fa298631f8c782898d00f201dc03a805700a601541e48319072230c44ca87ab10121d142f68213187e30dc2c4846b06be2b244c481fd1dba3e8c33986eb168530de067833d03fa3b7435c8675220930c61e48ae48d1b1a347ca4c1588a63baa602cfb50a963f2c4a38b36979f03cc1db4bbd9f6a18448e24bb795560eda5d2d1671d5a17a2576c6f900b92b3e380805c9537264c06647fd8cea1ff476e4a95915a06ea532c7d7062a2a6a4a1c18f0316250c27480cc91fb03a42c348eb803e1a0c2a4483d8586062c03947fd842e086c039815519ad1dde07985e9107a0e32143c7910e760a1c86746c595561f62351c21900e51a862448acc8c5316142c180ed0ed2417a304c5b7194e483a01ac5b70fba41e42d981b70069166607485848a931cec3a0853d09d514962b9846b05c514861c28bc489fb2aac557443b8b6e33fc21d858688db16f45e780e9027910e650785f314310be637d846c85c71bec719425b8b6e35d45768d750042034c09785ed0e0610dc138867305c636ac5d68c230fba10dc138867313461c0c6d58015183237342e48e7f180a096c2f387c30ede0be221bc7030fba19ec290878d1b5630648518014877f1e3439d438d871a09e42f285e90a7600521c6c15d15290d4e2008e1a8647066c67a84c51f4107564f083170646285c33c86770ce619742c185871b66033c07491e1018605841a981d50d721c24861860883ab1f5c030851b163601cc50c82bb076e07521a9c7d30646285c33b86790b0e03a40b080c30b0636cc4f086750fae07f435187fd0712086c68e8a1907ea2b242cc80d2864719cc50991c10cf219dc19183530b0e478486143538fc629944f08673142619e433b86a90d42430c07b8993071a013c7ef8acf13950c8e5068675142a19cc509910b14110bee071800721a90b6e31485f10a92194a06cc0710eee03620e1cda70df2252c55540fd98de03f44f981c313da10e44f889e1186e271c5be8cb916fa1df44f0927b0dda08bc4d791970f9a31ec5ac86c506a6189424b80f70202279c2da901b0fa637aa07ec9c7087227c40e189ed0dda08bc4d789e1186e25f4483894512ae277c61889e924f62df463583c30da632e460f82fb06a61df45ac80fd0c4a23f447589ea8387278461b89c7038626bc0808b7d13c249ec4be8907128a10dc82983530f9e0c8c16d8ae11a4229ac41d849913c5070e4f387df087227c44e389e1186e2df493d89af174a19ec3ec89e3062a1df44be8907128a011c37b8c131b12344c84e8225204a125c25884cb09922aac29284fd13be29ac1df81c2974b27c435d8c37138e25f4483894513de1e143c189e3008e1bdc412909d174a131443388b903923a1c094841d0a9a370221cc439177a279c61889e907123ddc2db8aed842600840694439887204bc6374439938e27841c489ed135e278c57689e70fba16dc90787fd0ff61ebc007843896fb49ec4114b758d6a1ae433c867716a61dc41f1808f0b3100d67368eaf00692dbe61180d2969f062c1da4ae385760ed2554c5fb10a913c64f184f1138d12be4dd80dd1459127e6c38da288ab276467089d0864b43fc25741638d2a2014235921a805f17dc017408d98da058c91e8ec71552058c91e8801011a370c369832519ce33e45718cf107ae331221dc51718550f2e2018eb6811b2004046845524510236192812f011a328c1e590571f6a0a7c0b1923d15522dd4678923f21ee3e2c4118969134246ca1e5c745011a328c192812f02c648f455485b70fba2dd4678800f0ffa0d5c91f8f8b104625a44d087890246438a060c70b08ca0302046c08d02c72aa440083cb1b8610ec24f85b7194616f40278163169e01ac6b787e52091127e5a788010796370c21d883315520c9471f904918c208bc24f8ca31ada483c7d480f70599127e40083cb1b8638fc8248c6d15520c9467c91f08877325440083cb1b860c9409792290aae17dc21d8aa918da)))) (q (q (ReplayFast.packedGroup 6 0x26a402e85e50b6a07dc8ce876d1bb50e6e4c882fb013e02842d685b90b12332c4ba41299322262415382fb013e028405286f10252132c4c684970b5a16e41cd85b484570bec11542a788722604230898900ea01dc02a807900a6015c5a184050dd60bec5398dfb0d7e0a9a230c43913021f7c5bb8990887311841fb8409130a104423a8991164626545ce8439135111d63e9807900ee01d402b805300aa1f7c5a18f8b134239cc2128e2508722bf43128475135111861df846088eb406c4ca446185f61184883898488c310e44d4883107ca1f540558bc7102910e63e9807900ee01d402b805300aa3894312862f13221f7c7018b430be617fc7c58823132a26344d0877d214d102617d91068793023c03943bf8faa1f8c05080a507fe261432c8e030c4a18bc315881f0bda26444ca87df00ba17940ab85e1077e1cf423043bf8bc217940ab815d0fa6028c4bc83bf133246f4243821b24c90efe267807900ee01d402b805300aa2e740a689a9155a19421cdc0f722c50dee378898885f70d7c4be41298de211d2051c2fb134a0da403a807700aa01e4029805702522d0c051809f05f626943768c9086c33a644c642fb85f62614419807500ee015403c805300ae04a45a180a112fa26243778fa309ae11ac6b6860912ea263406e8b9485f70d8411541fb870a07964198e2a82530bec09489a503ca07f402a805700ea01dc03c805302fe1bcc0fd436d8bde155c2ba42fb85f626941bd897d06ae0db449c883313090dee00c89a9044625f400c89a9194e0cf64c2831387a6108217dc9890dee07940fe81fb86d23bd20f4c0a1014a18bc32c41e580aa01e402b807700a601d40f2865112fa04a44d281fb13521b7c0f48998858b46dc876859d01e50a9e04f80a5099507a609489a50df22e7c0f4846b1f4507ee4be8129134a0dd402a807900ae01dc029807518c605fc10586f31de904a60948019135104a64be809f01420a9c4c2835b03f61bfc419893b1cf625d44c680dd025107ee37f897d054e26144c88f4f131a0d6c3ed852112ea027c05081fa854f0f4c1b6842084b700644d24253811a2012111ce251c0618bc12d899083f7040409341e98dee26220f2c22303ca34ac4cc41e583d225f4123868703ca1f6c4d286f306ea3e0a0f2c1e50cf6091c47c88e51e8507a64be81e500f201dc03a805700a60154170817f0416094c0f483bb03f6089447c87db20522692129c05500ae01d403b807900a60794170817f0faa094c47c41e980aa015c03a807700f2014c170817f12fa07a4129c22503f7082c051809f04a61bd44c441e983ca1e3411181e9135225f433d861f03f61cec55987450ebe367c71b8463100a055400185ed071a2602111c67b048e256c1538223058a0efa170c75b0d210a9e123895b03ca3c4c357869083d307941238019134a07a4418898506f608ae05180a107fe107a0f4c67b0f1a1d7439d87390f821efc6bd82e10a120c4c5778d8a83cb07941b486ff134907960f286e30146027c12b82250dc619ec04f80a50f1a1b847a2898883cb1be437187db134a0da41238f82833f451c88f416f8a4619520a6c4e7029a15c400a414d8d021a0c07987d70e6e138483583b681a30e0c41983110e16235413a81e90a8102f62748aaa81031284080835d059a319424c8ff3094a317203dc7db1ab20b8c002c74514e1000e0cf83c91012000c1af8f3e80071eac1e488090a0e0344158802904560c64423885510b221fc44588990426091c21c87d1000605bc002800703ba0e541cd84090299001606887ab05620f244048507045600a442c889910aa222c423887f063208445f891f9017a0534040819d1119000e001807b000a08445728bf12391067e00787ab0792202428380d1005208ac18c8df50b8e363c5fa84390fa2034401487ab0792202428382b10456211c43f800f072234b405e814d033e32b20b7c0d10f560ac41e488090a0e00a411585fb1551034611583c910121eac2838319067a009c068868702f205bc81f81e50fa2101438c8d6482df0c640b741e586320f2419e880902f21eac64b822b0ada02dc0f282a71d020e6c0ce85cd029a21f443682fa83cb02dc2b681790a0e009c423886f05f5034618c83c9067a20240bc8027192e03442b680b703ca0bee1ae80e283cb0f2440487ab0a0e08ac18c886910de21e442382a71d020e6c20485cd0299034618c83c9067a20240bc87ab0a0e009c64b800f04561f440f2837701a225b45298fe92131079618c87ab011a1c3c1e4833d192e003c0f28de314a507961e4880902f21eac283802704560c647e18fbf108e216443f886f11320bec8fc85f703c9168633a8edc83cb2b541e488090f560c642b680d70fa205340ce8d6516c216840f245fb879220242fd87ab0a0e08ac18c8685105922367cb8d64905b10e43e8468d92da24bc53646858b9a2ea40ee90ea88730ac484d868c80fb122c69440459aba20b2007c07d008a08ac1e488010632363c3d588090e8a141c2f6800f0d0e2b240fe80290562340c7208859111a084c1238685042210e40ee8f57217d2b2600783c9101217b43d5874500fa0c6464b833d019e16242c2848b0b7a05843828833215a34a2007c3c910121eac2838d8f04560c64046870f001e248c81f816f880a3a02007c7ab011a1c3c1e488090a0e) (q (ReplayFast.packedGroup 6 0x1f743ed8a3d147e28ec5218e6904aa18945c542558fb61f741cb422b80321f6c31790e70c5e1f6c097822b04aa2c7a115c62f0fb604bc1158255a21e1c2c71f84ff07060c445f98937009e2dfa115c7dd0fb60c9431787db19f2208465c8053006e023434b8a990416127c4ec42238c3638fc1c183110f2224da10fc9ab003e40d20fdc7d50ffa086c10b89130bbe01cc07580cc83ef279c5068bb9148507366ab8e5313a9068e18f8a0482db073c086813e8037006c2d940b980a600dc18f8a73195a101466d892d1fee14bc7098087017602e444c87d11a5a0e741528f02829b00dc28c8cdf1ff9029646c8ff681470e541ce816d1e6d00f60e8844080770c4410e403990622a5c37c8aef1a5220741878d1c806f087c01b81a312d900de01e8959006e028c4b286ff0076053449e8d6f128900de01b893d0146259401c81fb129900e601e8b6912b100de01b835d128900de4aa8945006e00e4607403d806e00f4052896112a207dc4a086f5039a3bf44aa41cd814625940e685b7168107de11181f7127a028c4b281cd006e00e438189451cf6058460789548447028c4b281cd1b4225044a280a512a2258437a81f7127a0dcc7c341f7814625940e6803b007216ec4a2831703ee163c4a041f78e063dca0e6c019014a25c40518965106625344a28cbd12ba07344a08271006610da0e6c0a512c20734419894d014a25844a2803b006e09520e6c6f512a102960528357043d02964a280a312ca1bec3ed8b0b1e4224f44aa80dd006e00e41ae8124814702944ac81cd014607dc3718e7b12aa1f7401b80390ff21fdc1ab85bb127a303c4a241f7814a25640e687dd014600ec01e90910cba199c32f896912c21d6c363877d0e0a39043e087f904ce39ec35886b322be256c39f41cd92da087c0d1c35f1289028e0e6803b007a028c0d1822312a1068e029868703ee068c418897111e22bb44a8895d0c5617cc6588cdf100a202473282b3207d088e0e6803b006e00f426486c908d63c4c4b441a383ee25b40d1894d03ee25b41b28222839b07dc0e64223807600e4793909083ef088c4b0803b007a07dc5a44223844602944ac87dd007600f4382821301a61b244b4875b1e2639044ad86750e82117c5664223928a02944ac801912e21aec1118955025e25742fb822b10662532115c019177225c2111c70917620d5c2f1421f8bc625120fbc6e712a107a602985f31aa220242e785d1056613ec0b6903e839b25b40d1c6eb12a105362de8ae916d22532052c62f007200f42cd40a396922582050c3211eb1027e0298ebd02062ad44128519068e3e3a03cc295051a05640a784df00e501de04a8c1080eb01d43ae88310032294c4098ad703462bbc383850d065501d600c8a2700322e7403388311c4628d42ab847b204615ca033c0191495015e35a845d157501563038e0a804b014c01280371091014e04f89a500ce014c4ca812f014226440518979182e1df430d80a480a702844c8807500ee015403c805300ae019c5a18d67131102965b489848143019c04f89a5014625e4052838712fa25d405089a9242204bc1b08994814302944be835701420cf2052c09f134a1f740518979014a16dc14740a580ce027c4d2898d025e26542f78e028143028c4bc809f15fe2692033c97d014226a40518979013e269405289850706088c03340a5814226a41ac83128143096c04fc05500ae01d403b807900a602840bf837b013e089417d81cd013e089417d814d03ee0efc05189790456261418881f7014a26a441883e51672111a052c09f014625e4112805500ae01d403b807900a602840bf80a50ca22f4c4ce8239047607dc65f81e90efa1e4c49a8821155a23bc31284cf0b96087c4ca41e980aa015c03a807700f2014c050817f197e17b405189790e02027c11c823b04d626540f489910b923064549426b80aa015c03a807700f2014c0508c7902fd07de04f822505f607da052c2fb013e08940fb82fb013e089405281cd87ee05361a6831712f902960e689850a5626a402a805700ea01dc03c8053014205fc17d809f044a02945a190c50efa37c41228095013207344c2893104d60eec83588090ebe25f42f6873f029a0c5c6b989951ac223444c6426b80aa015c03a807700f2014c050817f013e08940528b43218a1df432f8931076a0ec45ae87d7062a2aac3a2875f1b3e1d843a187d108be1b6c6b4856b0b1226320e6c05500ae01d403b807900a602840bf82fb013e08940528b43218a1df44988d0d084210244c083bb07ee2d743ae897d062626a2052c461014a027c11282fb039a07de7258980839b028c4bc87010622254c60e878d0cf6027c11c823b084a41ac03981e91322172484b8aab011e10440e68ceb1529028605080a584562612050c98903d2264405189790e0e027c11282fb00f201dc03a80570142014c05280551c4a189431589950cb617b472589810bca07dc4be815d0bc22d4c18b8acb029a0d345a18651103e1bac88e41f782ae1792094c67f11f9027e0f4899113120a9c0518979013e02947128625025226640fb849709961b8c375899d096642c425888f90efa29cc3158981058a26520fbc9891c4a18940948999014a028432d85ed13220a9c3f180a312f201e403b807500ae014c02a826b16861bac7d1846b073626342f785ff132a) (ReplayFast.packedGroup 6 0x62c80b46cd83be2b3447746ab89122b3485f41ab83f605740d5848915562b348ba8fca835707ec0ef815d03563f2c3eb829d0e120a1618086b7058e2b8a0d5c1b90e0a1f920a1c15d0372335c0a186ab0fca01740dc815d19ae050c35587e5187e161c20881b503560a146f485c28d5705740dc8cd7036a1aac8ba84890eb62aac80080cc850b0a146d384b11555050e0ae84110372179466b857d0b021f9402e86cd187e01441c581428d9b057466b85e50b021f942be861114ce3e9c31e8acd0d9a33b23f2c097053a420c33b91b68fbb03cc2f447db99d603322ebc74f0e9a08aa2e0c5d70ba6128c2fa825a88eb37fc71689da86d3264c2d842238f9a0da411684751b120bea0c1c0190306088c8b081fb03061f6c50785c10232215411147db96d2088a2e0c183044607ec2e0818304462da44d945c1820224949294223830607ec3ee90588307088c1c287dd0032060c52181fb24b21f6c51e8dfd195a2094658882101a60fdc51f877d1066314c3ea87d31a660a3458e83b3088a36040e78ddd170201ca111c7dd0306279c3ee81fb030628e473e80d313721f6c51e8dfd0fa628746588821147e1df48c08425044638fc10e89d11c82011c4db8a3a84471f740fd8183003237f43ed8a3d24b226e450e88210efa32c451f835d0fce1fac2e0822319c6274417b822f008e1bbc12b418383f600643ee8dfd0fb6211c42b8a5b030621644e2804f106e1f946b748598b7a28dc2718eec8307006442b8183108e1f743ed8a5b0aba40ec52a92611c7e20da42bc1830aba07ec3ee8dfd1892060c20b81fb10ab1f746fe861b8be61574318814c830707ec3ee8dfd0fb6060c5168a4718b6287a0c1c1fb0fb6291c4238183148a1c145f989bb009e01ac6b787e513a5060e0fd87db148e211c81d8c170efa186c0c1484783f6211c4f4484f86560bea424c7451aa1211e2ae81fb0fba37f43ed89ed1776278a1b0c36110fd210e1e88cb49083279c2ae89e8837f17442e78cad037d20fe192822a90770b141154837813e2772050c91b14861a144f3409f9486271403589f2806f00dc0504081806e027a029c05301011a36029868c905b014c81f47fd80a638423fbc03700a631120ffc03700a607fa017c03700a600ba072c03700a60392191c03700a60c8a24fc03700a6127a1bcc053006e0de23f6c053006e2eaa3f4c053006e2e4a3b8c053006e26d239ec03700a62a32365c03700a61b2a39ac05311491c6601b8053241108b601b80530459080e029803704051b6e01b80531fc51a1601b80531ce106fe02981be83b3014c0ec465180a6456a323c05323cd17ee01b80531df5178e01b80531db5177e0298ba28b9b00dc60345cb80a6265a2d0c05320a1163e029901289eb014c27a404d806e014c0264571806e409a2b6c03717cd15ae029803717f51506029803711750ab602980370559148e01b8fe8898b00dc02984c48a13014c7f744ff80a63f7226bc03700a63262016c053006e00b2265c053006e29d2252c03700a63812251c0371751126601b904c890f00dc0298a7688eb00dc5b3446180a6267a223c053094510e60298fbc886f00dc77b4421806e3a5220ac0531d4d093e0298037049d102601b80531d810efe01b80531e3d0e6e01b884e849300dc0298248873300dc1cc437b806e014c709435580a600dc1aa400d806e00321b0c03710810cf601b883a865700dc41f4325806e20da189c03700a629aa17dc03700a62182162c053006e33d2153c03700a6219a147c03700a6215a043c03700a6021a135c053108d099e029885880bf014c02f425b80a6215212ac053150508ae0298bc8843f014c01b8da28433014c54e41f7a35a07da0fdc21f04aa1dc410f87d303f61c1435841fb8456095410f87d31dba086c0288219057a01c40fd87dd0fb604bc3ea86ab091215ec2c0825b019a34a43f482671baa18f408a42678fba04245f98c4c84b71f6c097821f091209543e98edd04360864079892a8457095410f87d31dba086415e81fb0fb604bc11586ab217e122406185850fce46ea12ac1fb043e1f6c09787d31f6a095476e822b0d5642fc245848900e61b6c0aa815702a2161410b87e70fda47447be84151b01095610f81fb0fba1f6c0978fb500321d1412a90bf0916005c03987e70fda055c12d8cf32109096e06984050fba1f6c8918d8100861eac5c84255843e07ec3ee87db025e3ed43ea87d30b12160c3f387eb0fda16f435a8f63023a189432385e91fb6005428784ed037206b441e801f18ea11148f7422b8fa6356c35841fb8fba1f6c097821f0eb61f4c1158fb51232421427083c50b4207ec039821d125644ac0ab8fab1bc908ae10f875b0b421f5410d82b704320b0c5408bcf1255087e3ed87d30456087c3c7825500e21d842a9825b23721d040698ecf12620ad4109870b0f921fa4136425b8456087c739877d0faa1cd412d815d22d1096e5b7821e84ab08ac10f8e730fb604bc3ea8fb51c9e138439a859300e644cc63f8625195a034a10fc22b0fba1f6c09787d304aa096c7da8267210a178439c821f1135099e3e9822b04b6433c3ed812f1f6a095406984051ed2164c0768af91085096e3ea87d30ec2258c39d8ccf056a1f1489d87c284ab1f6c09787d50fa6429c2128973219e055c2f4838d0316164a115c22b0032))) (q (q (ReplayFast.packedGroup 6 0x20fa03dc07b001f003c069407b83060a4401081e10b4643bc37f8ff106b201ec13843599fe20a447988359062e0f4c1ff8771004e0ce22d1c29107fe060c2d181e18c4a3ac40f085ed17723fc2007c00f1fe10e3633b80f32289054e03f912b1d6239cc3b0828d1e4a054c39f8bcf199e445205ec60f1072055c7e680bd071912b62568d38851318645a641658c2e3474307906102ca0a22355c6171a3a183c14588ea8d4b0dd462b463d848a24c43c8873a8b4b089415543d587aa3cf440344af84160c5c1ad833686e701c4187828d11d644fa092c6051075019e2d289e904d228b40c188331c2e26ec25789d306e60494522820b143e011c37a84170fc6019c526891f1f86363c53c8255113e3c522d2c7e300ce29344f48a0f095e274c48f8f7f0ee1152e0c18eb084d31f8c0338269147229340928a451a162472134ca4d0ad248142d28569095e04944198d6d04d112be257863d240a152a31ec63d137619c638583868c7b27a43388a470c7a287c48f870b1cf6014c51c46718c7a1c0c6d086a48923415c2488cfe8c7b27a4338891f242229344198685141d152e0c1854b145a18f43858b3b0d4b39ec928438783060e1c5e24671947220cc929454b824a29142a589bb0c7a287c23d91310b7642e22d2c5a5141d18f64198a0f095e29342d2cbb913d1152e4f480dd024a291464f8a1e89ab060c59d4125824a13544198a0e8a1f256c56344dd8cee19e45a986a501d6023c2c480610765135625784d4824b12bc0928a0f09ab29344f4891f0d0912be3f1806685db1314410412583061c143fc8385137627a426a8a47162e274c3f1812500d639ec51c4125824a13745234125949604940c183851d9104965258183162e287c4e986ef13d20d6c4dd84af05da01ac023812503fa28e407b850f0c4a1ab424b8e4115d62922287ccb11c82292226eca4b09ab060c58b86fb12720e144dd89e90ce6135473d8a3911da08946b744d583062c5c37d893906ae0e144f48317137619cc516867105f22aec0fe8c7280731db401c4491a4323ea2233c8b705f50f8602f88b08593145c7c8803483f707ec26a42bf87e608aa15dc64916ad0ad6038925a853b39ec9088b0b105e0e22142c81b059234720f9c0990fb207cc80e426189122aaa103c6250c56310452541fb917a0c4a0fbc4b1131d06b633a8738835301b48da82bd1579050e2d286b6825b278c3d589f681eb02ec08340a1840e0f64814407f835201fc00f815d0142183c72785e5174a137435590611d3d02860d4813100fe007c0a1815d012a03d40508625037231d43eb812c82b717b41298042825b07ec91d910f10421edc11f86ff15e9028604a815d035203d40a281fb0262050c03f801f012e17942f590ed0bda18446798467025a02842de81d703760fdc41185ab0efa1bfc6de40a1814207ec887815b0dfe4012096c1130b7a04b47bb81f6828b3064876907881eb06a4098814300fe007c0ae8095106a051460c85e519ae43b42f681ad0faa1f7c07a805d04c20edc6c882b50f8109860d48145028604c40ae8095183243b42f285ed035a1f7c02e80f519ae20d415f82c70f8106b657d80f7035a094c4f98e610f7106b65308a1703572ee44f841a980fe098427486811c9e3ed414691b9058e405a0a2c143026205740c981450c4a43cc2f285ed04a50516248808d104248ec412927b100e0f4c487821e826301fc00f814302ba025420881ab18ea1f540a285e521da17b43078131035216d40d641f994ba0d7c4f741ad837a094c8798654826310440a1815d028a1794306887b11ee335c15a81ab012e17ac67983e100fe007c04a8c75062a06ec49f844101ee0d5c096863d0fe6013c1c78acf1a9e09ba096c131025a161a0a2c1ab082201fc00f815d035a05147278ba509ba16242c186ab20d621ec03682b51f4e04dc22041458c8601fc00f81ab035a1894208815d012a31d43ea83150fae050c04b83910bda183c7da860d07c221ec15d82b5127e11040fc814503e609942a98c5883f317b43f98357082e170c1c08ed504a62b6c52f89f3217a29547868e67036f1d240ec4145835a11041ab8625036e20cc6a98145159e161c06782531aaa27ca0dbc09701ea20cc02e8e8a8357104403f815d09d2393c76f8fb5051a21ea03fc07f02ba06ac66b828d0bca2aac7e5841100ee01840db87d322f106de0ae81ab0bca183c5558cd71f9610440db883500fe0a3403b82bf00c217ac3ec867b0e6201743e041b782ba06ac2f2860f19ae2aac7e5841107ee2afc41280a185222da405041ab80fe2aac0dc81b70a960a74727407f9556057404b91b703720ee447781f900fe07ec3ec407f9556025c8db81b90a9605741dc88ef03f207c445686430fb22c3c3be84b50fc2187c312870102ba42fc1dd814308ea06ac1f29255050a143c52a807f100d143e5f88c0913e50a165308bf114a506ae23a8c092445050e0ae80970356050c1428aab0d9a3f2c1dc87d31f6a335c72781b7053a13b4477850f03d63b7214ec15d07663f2c2708de5128601ca142c2850eb62a041e2828d1f690a162448677003e06ac0a1815d050a1aac66b4285853a30fc14246ab803e02547da82991c9e162480b84dd20c2062c83583f48357057404a81fb03be06ac7da8cd71c9e06e435585890d9a137427480730532) (ReplayFast.packedGroup 6 0x21a419c824f22aa071c0e48f328787227417e4249948e0c5c621806714960c5c4968c2515aa15a448f83c304622c4c18983f11dc209221e1c91f00ce292c18b892d184a2b5416685210a2a0f0a290c569058a0c4c147822b07e221d45cb88051dc2141466681068a2b1bac50f44fd820a0d3c0d28ebc89970e04073813a897b28dc5dc8a0a88db24d46e644658f1a1f0a05ec8170c1e02f45558776888b2dec0a643c58cc20dba130c26114c9096612c8490817b183c05e880d078910b623786948733337c329880510120e64280850887fb08cc1fe834c87e30fc42fc85f7122e09521f8c91f145a181c12a438786ca0ffc8238b5887070c5c7d842df8702351202ec05d070e0e0c16f438787061df457783e50a262fbc856913880bb0064418877d085a1dfc222881d15de0fc418890650f8a01742a38a49070e18ac69f4445885a1dfc5a681d1070d10b600c8f29106210b493a83f115de20743a2876d21fe33e480c89ec87e320c41f8442d90620c441c084bd15de1dcc4094387803220c43be838724ea0c441c0824b097a0fdc577851500ba2bf4524438780323ca44188247070e0fc63b9881d07ca084c5f7438790622bbc40e87450eda43fc67c901913dd0e1622087b508890e0e00c8f290e8a1db45a6828921fe18541c1877f1462335423d8ba0870728cc2658a4886ff1b9409180131585054e050822f02a504be02980a9025e0dfc1ac803309210dfe5ac8052825f04bc91b42ef802a19242d88e6d128e16142c388cb04f10756301837e80a7282450980a91416014c2db8a0d06b216f47f989b280a7014c5098a0913961bbc509821301a6272c0548a0b1ae2075453d8a1083ab060c3828eca80a702a4505870b0706019c509805305de07545de858280a728240548a0b0e160e1c4d9890f0182014a177c0a91416282438583871366284c48782ef00a7014c50642ef89121c2c1c3804f030603bc2488fa915562b345de8fb5128e3014354830d028a0bbc13743838152282c0c1870b070e26cc315809b1b92283488780c10d42483a1b1c9ef01ba2702182cd21058902c6058834e85f31cec65d87c484d319cc37d81831305054e2b88256818f060c33983f0815315a405482690042034c2ff818304262cec90940a98c56155c2e381530ad217fc17c857308d646848878127070a02a465880c685f3054c2ab85ff1aa21d1429241f1816605ac0a5415382a6019c0f8862b195a034c410877d104a0fdc2ab85ff05f2173c2e888051012133c0a387450776326a17cccd51a0a43fa0f8c2f90bfe20cc37f8183100a094c3a284d50f1a23e43df904f199e08fc0f8873e82a70be42b4815285f317fc18282f904d10c162ff862b24ae341462f42f98ad220240108a6285932d9488742878cf62fa2093c18310663b22068c18503ad03160ac83b2813f3cac291409d83361464189406980d2031404e85bb024e0084143409d813a29540348a3701a2277404f89c4824f027452a8a2900d228dc03392051a09034604e8127009e0b240689234859301a4093802109aa3e22093c0c50b76049a062c0c505920be434589dc85f301a417c802100ce08a416480c5070a20cc37f87fe85f3091c49542c980d228dc09780670aae027452a8a29240a312a114ccbd143103164e2822901890a1e75f80d2845301a451b809d14aa38fc4ee809f8fde27ca034c09d145208a404f85b700d21244062825985921822114c09d14aa01a452d865f1486049c8f889dc824f060c6884069813a295409389dd00d21bd45144131898a08aa093c1831676049a034c12700d227ca093c09f018a16dc0214069813a2954105809f138a1bfc4198e7b1452011c4e28a4302020c5c1b3812704b20cdc0348852813f19c40c1894906c61bfc4ee85bd013a29540c18521178a2864730835713e6399c18b809f1486437452d8a290dea322c4b3865d140e1b1457b88f2813f060c2909160813b027c04e8042813f02740c1813114b61c1459d883313ba1fe41c2809e82631bec0988067013a290c5f68bf301362712098c229050e296c33981830e0a1484027809d21e60be41c18305195a281c55781311556356453742f9850e296c11486730e0a02740c188ed1cb2448424484fc850f08a40c187050a42027459d8836845300848ac809d8e0a08a404e8673050e329c17c85b7157610b40f68da6850f0a1c4e289f308da11943668a1888db0a1c4e289f300ce11b451b92051d2d11b614384658b6e0312143c09d045216ec6538a19050e32f4033428785f216ec65387050ce636ac02881830f6212042ce804108da10b204ec22913ba060c3828a2914b61bbc23285bb15d228646358cbd14be293433a875b0b2e027454287b1050e0052232c705138a11944198e7b13e628dc09792051d2e09a2232c0c50b6e04bc91a422983062cec23280c50b6e08a2366c0211ebe034a174c2e91e851ab6850917c871b19dc22f86b086b30d646fe807b09aa3fc400791af1e62084c069838d0b4643c436886f51b6d168e71781830ce61bec75d438d8c4a003c8d7821301a643bc3bf8b8b21e2208c1fb818303be0e343ec8aab09120f063828e5a871b1f5c1c6435980f637f40a9c02106b2034a007c153001d0d660c183c082a737f403d81830c4a0084419815284e3225c189407b80f637f20f0c0d701be)) (q (ReplayFast.packedGroup 6 0x367c176808515660a4c1328313077e150428f8b3f02320fdc1248015037a053c0dd83850226054c1c7426593d20ccc28a408581aa02ac5268a47012e1c3c4f48263123e363c01d880707b2099c47382ed05161d7c12d88b704ca48143c6867b1c6e0bac04285191bfa18bc32687df22021b5c50f85b90dc61c044dd8e8713a50bb631a808310410bae145872f01aa27a40558a4d000627f43af891f04c6363c01d880707b2095413292050bda1c3c20b8313077e150428f811907ee35cc7b0887a8517247c13180ab149a0ccc06a8a47012e27a400189fd1b1e00ec40383d904aa0eec132920505161e3433d870f1fae1ce439d807909f20c5c49683130a82147c59f83f71c3a09240de83b30376118c3ea80f7241a1b8201dc0ab04ca481414589e9149a0354523800313fa1e3433d84250e8a1ce41758fc3148a1be4667803a85d727a40558a4d066603545238097000627f433d878d0e8a1ce4132920505161cec27c80791fae200c1318d8f0e1e247c12d8255105a224417583130a82147c59f83f71c3a06f464781bb0416081407b823505990bae4f4806714960ccc06a8a470cf61e3439c8a1f0dd21bc44e9820b059d099613189e9015629341998d8f123e2dec402880912420acc12a85150625098e06a8a47015629343c6867b09e6180c53c8805148a1d1428086f90e72194c71b8dfd0fbe1b5a04bc62504c602ac13281930c4a29344f4891f012e29240d9c21f1041025e04b80d5148e1be43398265037206cc3ad8de50a4e1e3439c915f0dd20c0435c409784ca06e404b862500ce02ac526833301aa291c4f484171496247c52283c9000627f41758db70416292433d864514f20b3c7e18d8f10421f7c133877d11420bfc1289029044a0eec850824885d7274c4f480ab149a000c4fe8a4504ca06e40c980970c4a0354523891f14f219147e18d8f104208ac3ef877d05da0c4438089530b9241ac12442658c4a192428f8265148a02ac52689e9123e209441082dd1f8629e46c782551b0e0c4a132c6490a86191406a8a4709661f7c8d44263995a27f20a9c4b10fbe1b842e4826504c502ae0a98cad13fa20941fb8b0d0155054e1998b0d1bfa054c5248a2d13d218cc31a891f062e24b418982fb10e60bac3e5866f0cda435c204833d01ae11cc157833885d722f44f48317145a18cc31a862f0c4a247c48087d10ab210dc1bb8119020e0d3c166881f05d50dde51680d5148e1f7c4f48067137635ac05380f703b60b320a9cdfd13d20c5c06a870f0c4a054c31a89fd080a165a0a9c3e501aa291c0338a4b13d20c5c1af815306ee12cc258824886ef0d7c3ef867b0b6a03dc16682250f1a1b82124cc7715560ecc1d88159052638720a9c7df0cf60fdc2928dad044a0d3206ac153149a0ddc06a83f71f1614ac52440d582a6293412483770157035441883e5205e02ac6c58b3909060442266c6c30d8e19a4253437782a6293429e8629148a287c23d80671496197c37289fd13d2247c562820d040a0ddc425884d084210542b943778dca197c562820b08f61334024837723da2f643fb44cd8dca197c5628205041a2f0423d84cd0992140424d856b03c218043fb85768c5327f4109824902a6293473b8a490c0f1c1c77c424982a62c34526415393d2054c00189fc82a7019c52589e9123e363c5898153148a3f0c6c387e882a7181c31a8067049228b450f8b1313d2363c1998a4b082e247c1ee83130c52208c1fb815313a61c1c2938a4903aa245412a4527851619d43ad8f130912122c5558527011e2eba0a9c3130dd608bc05081530d8e095426080470c0618ee1cd865a80771acc01d87c28c5327a418b806714961df440f877f232e29244e986750eb60c4438386098c761ce2303ca1f162627a46c78333123e146473184f9062e0c4c621825484930ccc35d824913d10f762058b4682df0acc45188c111ae0f7402d817702e61d542bc847b02dd17e63188805100e181415785fa8bef1d3c7b643c98792291229ecb0d14590bb61768a4882cb18640b2428b8a7a0fdc2fb8a470d06019c525891f0bf20a541458a4d10464604598877d0c6a377c39d81670e8a1d6c4038a450dca1fa41578ac28bf317e44fe453d8bee291c3048a45051629344f4806714962c4c48f8fc30006363c4fe87e90c6a4602145c6071bfa0a2c341806714962c343ae8a0f1efe1aac3a0873b103614f46b983bb0b0616e41be89ba8c0f0a2c341875d20e90a2e13b829513fa0a2c68e86070eba206c1dd83fb063e0e52304c683003e019c52585f913fa31dc6f283bb03021d9429380711bce2d444f445f98bf229344f481f50c0f2c3450745f9800627a22fbc683003e0ccc2fb8a390fbe1b142fc45f7965617da2fcc9fd18461a0c5bb8e4b147208943ef8dad170a1f622fbc6bb0e1e17dc4fe878d1be117de18f8405066616ee65686350b2f24b42a045498c5203a2293d0a50a910bce17981b90a86005228ac31712590afe41182d5057d0f260338515149501e6149828d00f2005426d8df3079113e60338c2514950afe38f87210cda13e429382bf09a51496207899a8a43023c1d945158de2287a1f8c65f0ed61fa2199c06714960d7c4f443218d2e0ccc403424f8d3e0bea06dc0db06420d320fac3bd06320e440338a4b06e2105c0fa8c3518ce107420d89110fda) (ReplayFast.packedGroup 6 0x4047e58aab15021882080c183017a16dc00b801b07ce0a340388eb1074a0a54310401b851a0ec41da87d7155646e454084630035005e2db80c9017a1ca482283b51b3e01b46b48016819302f40c18df1022a0a34177800b02021f5c55580c90b6e06143a2803f00e636cc244845d006a03b478e8d1d03133544034403f8a3600fa0c2c73914d2137c6d980728193045408083af15561f5c0c180bd1be20bbc149828d037e1ce453484df09ca01cc0a08db30b7a032432281bb031206142c441bf822a060c05e8df105de069c424800a834f00640344101830602f46f8811505de0a4c6df87d916ca19ec39b82f307660ea423981010b061614615851123c2124425c81bf10be0dcc32281a6837f060c05e8df10fb219ec1d48dbf08e604540808491097216148f080eb16ca160c615851105e61cdc177829320e219140eb81a78a8a06ec0a04101803216dc034800f030602f46f8811505de002c6df82f307660eec5b283ab019a069c20b81bf0202279c51d8b3b07410406080861a837f16dc03481bf00150eae2db8069001e060c05e8df1022a0bbc00582f307660eec5b280f7075606fe2f981be875732cc8bb43a9817a0bcc1d983bb022a0a342f68d1d101201a20dfc069001e002c0c1841716760ea44838841037d0ea66598a3b074312bc4e84373830610d421e87fa85e704540c180bd1be21f6433d87371b7e0bbc149828d011e030c0ac8073002a13e41b9851305e50dce0c180bd1be21f6433d8dbf01860454146808f00e613e41498159002a1cdc17785890a220bce25c86450a890bbe149828d00fe44ac7da80150a763f6c3ee83af1b7d045605e8df10306045414a87d723162aaa14acdbf01e60ee208ac0bd1be2060c08a8295056b36fc06183b8852b0a5408a80bd0fae2aac3a1845f0b0616f47d3811d169d0a5608a80bd1ad20ad414a87690c410a566f88b5d0e76418483587d70d02030c0d34115852a045415ac51b0a1a1cfa08ac0bd052a35a408a42958306162435086ce822b01cc21280bd00e61f5c33a8d9b0c421b3c2c440bd822a02f41d68183075636fc2a580f30186023c0d8860b1b3e1cfc5ff84eb1ae614342c44115830602f41d5854b1b7e03cc5b2808f01860eb41d085250f1e2cec6cf86cf06e61cfc8e78588817b02f408a83eb052a1a0c00582b507c621dc54342b5822a02f414a8683003e2ffc3958dd6822b02f40c18115056a36fc34083a905de2afc305874308c61394324907885df02f470f42b5803204545ff8183155602f41fb8069056a0bcc2db8abf05dd0bce0078824856b2aac0748473019a0ad40da83f5243d045605e83f70306149420884830d8a10ec33d842720d6108c4af84db161204543228ad105e5120e29280bd0016060c6df868109ca0ea443b8742887702f483884110a4a060c5558acd0d8a0edc33d828d0e5a1cdc3998483019a1474247843b0229123e2de848f1b69147627c81150b7a350423944f98b6e38e2241c18301d6478403982f30a6a14fc27c857d090513e60c1851d0afe120e8ee864485e72cdc2a89002817b02f42928b9b09ce18347da85eb20d60a3417983b70fae329205ec1831d6201fc1fb8bff0826182c05e85e50bd213a436284730cf601fc248864a817b060c75880bd00d23ed479286c5171e19ec0308df90bb220941ac85b7130e16b21fac18f07e911ce2de85988807151400a43c981a628121bbc5490b090dc61b88dd88693172c3ab8843038e237420184011d9a021a175c89507e609fc27b87208557095446141f587a60dc45dc88070c0a180c3a782ad04aa3b1c2008084816b1d6c33a873b0e72333c85d403b8d0625aa005c03b141e27a4155800b03e9019e28285ca8017019c52580b5148e0bac372803b141e27a476386d316260c4c1b8862f0692001c0058fbf0116231a1a4c62f00ce292c05a8a4705d61b9432f803b141e27a476386d316260c4c1628371123e0ccc1bb8843104608ac35f8d351c0e0c5c5ef8349071f02ec1bd437780763dfa199c6e50cbe0dc47ec837f041a0c7440f8699067a113c5a542eb8076365c0fa862f00ce292c01d8a0f13d23b1c05a8a470da62c4c17d8873058a22744438371103e0c5c1558bdf151e008c11882fd0422107c19d81c91e5d07d601d924481b3349438380d8816b00ec7bf80b48097046402580f7012502d60338a4b0076283c4f488250c4a2ca451c8b3106e2210c76381f513fa247c18b851517be008c16280f7045602d44dd81c90fbe019c52585b5143e125c258854d1556196c6d38503148a1bc426340b580ce292c01d8a0f13d20aac1128371062e008c5ef8515165228e43ef88230efa2cc44218ec703ea27f448f811906f6001c05d84090fa228b432e85b90d5902c605a80b0851715d4553855b06f502e6598831f0172001c1bd41f58076283c0fa89e885030fec8238c6684cb1f2c79d40a38502028a131c5730af21f2c2ad80e110de09ac15782b30d35003600688628493430423f41538cee40f206ac81710160352089c81b01ab2d741468d1c81570c741954097900200ec5079205177100ee4f483330a2a02ac52689e90076363c48f8a4903aa245412a8d87010b06cc3198312807727a40558a4d00ce03545238097000627f420b891f0e1e19ec6c7878d04c600ec40383bb07b2099c12a88e70516))))) (q (q (q (ReplayFast.packedGroup 6 0x3e007804a85cb003c79441f9801e07e2171c00f222d0aee0078474856b003c8704207801e081a0d1c00f0345024e0078092853b003c3464295801e3c6a143c00f23f90a0e00791ca84e3003c8c2426f801e370a134c00f190109660078de8848b003c5c44241801e49b211fc00f227908f6007915c8443003c8cc41f3801e449a0f3c00f0b7d079600789da83af003c49741bf801e285a0d5c00f14b9069e007838a8313003c41a4183801e29820b1c00f144d056e00785c2828b003c5204141801e1712097c00f1469049e00789f0822b003c4e14101801e1f82077c00f14b1034e0078a52818b09bc1c0804e8187003c5308a350bfe06aa054c5f313e5025e0078a61140e295475c89dc80f7052c2e9407986de2832034caab0189018639d80790e71008607380cc80330a9c4744017948643cc2ca400f801e060c59d8016801f003c0698213003201a4054800f01a6008400189e48043003c00c806901de0d6401040538b8217c42e94021801e372200bc92b001f003c00b8061003201a41ac8397018620cc030801900d20d640548053002e060c01089d7139e385c4e68ff31359008600c80690202005c007802114ae249c035c49f182d0086080801900d202a418b800f00d6008404b8a8b146501ae0618833001e060c70b903100d60402029c10100f6005c0c1801900d22cec0294101802e0184007818301862cec4f789ed0cce13c2061c061003201a41ac807b002e003c7a440bd83d6461a03fc27104fd01ee0d38417002e01840078359221d018600b800f00f602f4921807b00c2005c58f800f002e006403d806900fe023467c8162817b01fc419807b002e35b412c406180c2005c007818316760322030c061242201a400b8183167619c40974061817a2144030407f8042005c007801900d202a46148e4c80f70064034807b002e02a4518800f1466008479a407b830601ec00f8677091201fc12083c080ff01ec24485b711a501ee0c181df00f616dc00b800f030601fc8f08ceb0b0e1614061806d0c22063c15d809905320ed420987051cf610ac58540c380fe478406185b70b0e264c555818314fa16dc0c1829d24cd032665c8b7c818701fc4c991e1009e16dc2c2858700f62aac00b800f030636644088c05028a1f6473d8fe508560b94354826f071101fe2db80170306474a03dc5b7002e01ec061919d174d01ee0c181de802f01ec3a2807f0ce6005c0c182e309121b1203fc07b001e01fa060c0511ff501fe04681a680f701fc03d85a3002d01fe37f807b002e003c0c180c1001601fc71780c9022a0404585864b024e03cc6284127802e0304005807f0306003c03d86ff1c5e032408a81011616192c00c8069178a2cbc4848f628203005c03d80c90202006437f800f03061fcc093894b165e056c2c1412780f603241c4801702021fcc03f8183001e1bfc7178115002a006455580f3171e23f4557885f1855045604c81f30fae19f40798b54820322143de40c9802e01fc49a8e2f0dfe01ec41980c90f8e446c299861c8193005c0f2807f0dfe01ec184830f085210cc5bc81411f6a14e43d640c18032062204dca0d013626ca03dc4d5003201ec00b87030b6e060c0608673152e08f46ac8db480f7005c3cd801900d205848b2807b001e0c5c56e923b093e2082063c08d1aa1005e00b80bd8152069a00bc0610042002c42889cf002e286c06386f50179031e00b801900d200844f28851139e003c519800b1b6e02f6517812710ee031a00bc0211a6e21440078a3313ca09a451786611c01003e00b802100161c3c1c8801900d202a448b80bd10a2273c0078977019228bc32f89e524f20c5c61484af07b60f645c687d114f215941158895064a079c28c82828193006403480a9002e02f442886750eb603243be873b00760a3410e8e408193006403480a9002e00841fc400f803201a40548017017a2144010800b030628c4614800f0df60a1c43b86fb0cf6060c6618d2505d238dc3a1400f802e008400c8069015230a48c08017003201a40548a31145e02f44288101012a08fc08a800f0042273c4f2835b062e49e4902833707b2032208ac67b002e008400581830d8a21dc8504101803201a40548017017a2144010800b020221247eb41018cf6060c00a823f0dfe4072064c91714362094205840d093102f600c80690152005c030ca0b004232f400540358bde282a00dc2e9215e0ed200bc1831d62005c03080c902b239ca00bc183002e3ac401a4017817a01840c18dbf075e005c6b4801a802f005c00dc7690035005e0648727002e1df47e68d1a80c3060c75880c9017a061408087290e4e0ed41638061022a1214244807310f608840c58ab30f221e7c3d0879d0b0a09143fc8e290f3104562c4858303162f8a00dc01700360322080c1831d6202f40648185006b00d41778a80806b005c6fe8b870191006e034800f170d005e06480bd03063ac400b801b011e061200dc5b71b6601bc0c1848908ba00d42d985ad150a04345b84017802e060c75880c9017a006c03984f9020204540c2caab19061b1208ac017003601cc27c80c90efa1a0424284df095a475c7d38015021a2c3c59b4101818636fc34084df0b51006e00b81831d6216dc05e828d0036160c67f82b50fae2aac22f91b88037060c05e85b7002e006c1f3828d00e2) (q (ReplayFast.packedGroup 6 0x14941d9446981e6136a231c51906450ee633e84b108d10dbe027827286cf011c1b3825684f7102c162425d86ba045210bc4631de1056631284da82930dbc0a2407d8e0e0c4403e86b0813319cc37c8b2f0d6100760ac8149035609ec04c801d042e09741e44359955600542ce88e50771097606986f90ce609743ef894b0d8909760978145056a15543e887111041085e00e821282830744265413b9556148200ec14901a605641ac8745013204bc298801d028a155406987450dfa19cc358846b027643940c1413b8dfa19cc2a1907f0f262eb200ec3f7060e1bf43398dab002a10141e482170d661bf411c83070ce636ac00a831104ba097c47784b10902050463e81cf021a0f8c00e813a842f1f7c37e86730dba12c4062821711dd031618880c5012114c629d831101a61d1437e86731b56208c3be907686b305640a480d3024e1bf433981bf06b2090429d87df0b4a1b621acc77d05390c1e37e86730f2a08ec183861f0f860d64358415982b20e72276c8450719123e24780f3103619dc6169060871b1c1c16a84ed02ae03cc33b838d0d62104c28b84dc89db1c1c26d82ef095a120c1c684ed1b9601cc298830d236905663a281ab01de056404c81ab025e03bc093818303ae3e2c5898d8708160b1456a85d683d7417440a848320c105666a4854a813305240698745013205641e481eb089b0b9453941eb879207cc18881eb0df219cc6d5827d975a308c3e141eb96ee05120acc27d030602640a480d30e8a11343398a970df23aac83583c70ad61f7c6d58525175a165405e814f9d561be480081eb0b3a01cc0a783b4817b1f7c8028599012a056405e83b48b3324d402590968b2b2aac37c867308260b54290456b8356075c0a2806b024d10be54b86f9078e41ac755856b0822103c49a88cf0f5a422468f842f0f7d15ae37c83c715563aac6be83c71556143a226c0990292034c0d582e5089a03bc2b581e521a2058a2b5c0ef0e8a1c1c1e38aab05aa03cc24ec8211f1618941fb84db0766135483542d58cf2342203fc2d500fd11366a480ee878f19dc24486b084fb052404c827d01de00e4069427d81321d142a58d490355081e33986fd1b4902660d581bf093a09f408a844d0306052406987450ce60f1c6318a970df24184358881b0912356468e8aab0fbe0af415b8c11040e0ec468f809919d10f1e0df83c9078e308424643c7837e0f241fd874510363464631883d1e3a14ea13ec127037e09f41208b1884fb11342b583c9035605240df81c903ae0f1c13e456b9dce06fa226c44d024d12765ed80ee889b06fc0eb868484fb0f3c1e8827c878f1d1427985010a0e1d340c19061103612343158656847f12b411f43b981e60ee21cec2e5053b0904411427d80be237c3ac427b862e049a137c8230f0a08f211fc48300e508f67638b310625081e04a80bd00ed05ae3c18b108293052410381ab047a17bc2ab862b0e961d240eb85751f3e05ac135887f0aae173c7cf87130166052c0ce882a847b1a1c1378745047a152c120423d8d0e09bc0d5874b0e921d142a581bf024e075c4118b31047a1e140e0822b047e395a11ecec7098a208a0d1c83107ca150c83f881d0f2612720a4c687040e06ac137874b0e9219843a281a3195a189431586350c6615ac09381ab03ae05241ca839d078e04c20a4c127072206ac0eb827b04fa0c4c12a816701be0f1c11e81470292136c177829d0906113403984ed1b9614c4737823f06710e761ce8725028e133c177457d88ea117c00a456b87f606fc2a5c8310a932054409848315dd150e4188c3089f313e40d541a38722068a285c6e702c5081e343826f025e2c34343826f025e1d14278850b040d14fe1fd81ab0a7b3e2c0774207837e0f241fd848d0d0e081c29c851b0b06360c26d88b50a772ca40a2453989ba470c005451b9d5a33cc90e84da840f06fc24685891ed2081c63383c88a17123440d81ab20c2142c08a851b0a570ad4293c2411049147633f867d01d1146e24686870b723c742c18f69090a081c07484f90a2b19fc8be450b8482046424688250c4a081c26d850b1ec113e665880ee8383071c0e0883a89e3090457e423f847e049a277c10306790426084801488db189c236410f8c7e043c6934001863600020b0c1611545065631781948223128439e406d80da0442030c03b00c104a633e8128875f1f7c1d743ad8fbe0eb2275c06d0fe913a62e3864889cf171c27744e58b8e13aa270c5c70c89002e2f4800a89bb178400544db8bca002a079c0f3001505560aa800a89ab183400544af8c22002a256c615001512462ee800a82a30544005448f8bb6002a0abc157001505760ae800a891b183c00544838c26002a23ac643001511ce273800a88bf1904005445d89d2002a21dc4e1001500060008734886b0d7c28a44339e262dd21bcd04306f110a604c85a6831f1f5c26e4111831e0442213c905024d0c0e181818288473c340c144138e0e40521fcc6e51585078601381e080ef2a4403b43f580561b6a1e0c0290c8d0ebe33e90a0875b19ec6d643278cf612320b2c32702c90eae3ef85c8875341bc0a243a19b7206aa1cbc71502c50e2e6f180d2871334c40974373a05a060a1adcb0303ad0d6622e8fba861f37fc0f242f38bce002a177c5eb0015012e3e187bf06120622010c9930041) (ReplayFast.packedGroup 6 0x34fc22041e786be05bc59589e682df0d7c0a689df009200fc08a82bb05c605bc208852509660c4438089350f8606f629a8716831b19ec3cb859882df0d7c15d810b13e6012408b83bb007e045408c82e3082e0d5c0b7844118fa06f449a87010f861ba42a3856b0cb619642f6862509b905be15d831105c505360a68389022e0d7c08589f3079a241c08a81190bfe0e5c0b7838b08f61bc462587cb1f36098a0b7c04905c604541af82bb062200fc380816f0ce609f20b7c7930f8614d42998717156d0536202811505760124380835f104a18947f885b904b9042e15d835f05c600fc1ab810a80930d7c4f680490dd60e5a024c35f13da01240fc8cb903ce4472024c2bb06be045c1ab811505c600fc08c8247082e1c3c0a6838b0e0e19d408589f30ad62c4c6c383dd058a212c024816f07120f1c78982d5072e03a4235848b0992104c25084af1e3a0ea20b7c2a711be0b142ff8c03056605bc3aa8f7507363c8a0a6c70f05760d7c08b835705c6241c01f8417029a0e2408589f3121a17fc60191091626361c3a982c504560f340b7414d86be045c08a82e3120e00fc08c8417161a27cc2b5890d22122c4c6c382c5031a05343be881883cf0d04411418d900a0fe430282af077d0536483811910061d4c0a6822b0c4a3fc40b383cd0b72277c6ef81250fa61a041b441258e72109421d8072822f0d7c48382e3022e06340f3838b04be27b43c48787161a27cc48688071012361c3a9812484bf079c1c5835f05760b8c01f818d0efa150c37489f317e231a40fc41e785761c1c08a8117007e0f1c15d82d501d206343be835f05c60d5c18887c10f8620c42a389f3101217b42c48f1d0916279c7f88d3f0b5906d61e382d508d1063608b835f007e0b8c53989df031a27cc1f2881b195612320c6c35f14e6277c483803f022a046417184171002201c40488231042361c28385ed0152181420586250c660b141df85d70ea6136c0fc838b02ba39cc33a806082db32ac2a44129956a3484189411787120aec1af803f05c60d5c0858fe713e5042e1888831129e045c2a440579042311c329403f807e0aec1af82e3022a05044f9890700ae0e2c1cb86f10e8a046412384170ad620144038a79180617b43028389021611ac23781291b3e07e460682af0782163c12d80070d262ddc42d412981da1622085c6950d3a199415783c0807f0b8c15d81150282060c3a2803f18060e2201fc2e305760454094835700ae0c4401f875f1b3e074407685a3104a189431584af09ba3da42c5403f85c60aec08a8141025200fc0c1835700ae0c440b1812707161d140fc8295021604aa09fc40b081a0efa085cdc70d361b8c37381fd01de09b40858239047612c484b80e902d904ae0eb806b028904a617182bb022a05040c18311024e075c3a28c03025e16e40a281e706ae1d7c6cf81d10b4614ea01fc35705c60aec08a805706220a0c0b1838b08d605040c1818d0f5e06d401f812b1b3e04fc2dc846b0dce130c07780650fbe04a44d1857d04b904ae03781d10b46209201fc05706ae0aec08a8283036a16e40c687af0f661e7c235816307161894315825d01de1b9c01f8987027e367c25784dc807f16e42d78db3007e0044039812b1e8109763ef810b008216c20dac14505c60aec08a81270282060c0eb81b503a2367c0f3c06b03f106d61718357056a06d45938384836b0b8c15d811502822f540c1418d85c60aec08a814103061d1469d835705c60aec08a805706220a0c235844b08860b7c0e783f71b3e07e429d853d0b721c043ef81291b562bc20a0c311169a20c41f6413f822a04fc0c18057052a049c1c58745064104fe1448e6a822b43e412e812681cf055c1f5819101ce117400540578eb616dc15d811506be43e42d3874505c60d5c65c83110e0e1db45a989f303a216cc1c48057028211041ae818b13be04fc20288251fe20104085414183a21c1c1fb8525028211b467487df156212d44f38b2323be04fc0c68538828306d40d881b9027e06343bd84da80af0d5c17182bb0b4e045487c835f0b6e32e43b689f30b662d4c0b3876f03f21e143c1836b082e16f400a81930736015c1c482bb05c60c4487c81e70bfe2dcc1634057a16e19cc5a987070efa06d40dc81e70fbe1c5c1d590b100ae097c0a045bd822a43e415d85a705c60d7c2db8cb906ae16cc3be8cb70fbe079a2d9cb5303a21dbc18885bd0b7216ca2decb5301da074409f8cfd1b660e1435781b50c4e02422dbc823022a0d7c1ab82e321f20fdc20289df06bb2d4c0e883e3070904562d382bb05c60d5c093835d0eda2d4c0c181150e8a16dc29285a88b6f0744188874508820f8c2d4c7ab079105460a884da858f073c63e810d058e351c0dd43ed87da0b7a2d3c7450eda2d4c3b7875b03f2059c15d870705c60c4420b85a721f20d7c1b589f30b6e16542d483968b6f0b8c0e883570b67279c2d6cb2916ee0fdc4ef906b088116a648389ed19721bac0ea880717661e046c382a5077d169e1ab812706ba04540e885a30a76165429e45a387ee1014220906b0791012e00a8707126a0c1c0258a970aa5166623987388b2b19cc6d5456b8c5611162f984448a6310ec26e4521839e24d2265c8310622412c3b98b4d15de0b7a233c15700150dd62ae902b0a3218c425486d508cd0c3e1ba830e8903))) (q (q (ReplayFast.packedGroup 6 0x40688f1d002217b42358b7b0d2a0bec2518bd681a31f7c2dc80cf0a3a03b48be87d9169a0ebc1d5831503721eec380833923560ba41dd8284819b01fc01882e311fe20844128519247649ec92b8c5f0f061bc4732876716b226cc0e2840d107501fe315803180f2123404d84750afa01fc31280310a4d01fe246829304961d7421d9068806301e4246809b08be11d431280310b0a16242cf8f690576119c1448b4d07ce0e9482f87d901e607bc927910e806301e4246809b0c4a488c01885b91cd603b41449061090a03a428a910e8063033c246809b0c4a0b8c08e82bb0016133c92b8feb247600c45ac8a0880630b8c41087830cc2209424683910de21d9c18b840d1ac601fc018409b8642136c26e85b9023a164a03cc09b00f23b1204dc09b091a01e461c875d10360eec68c818b07de340415c82c3068216242c180cf0a72056c22e8135026e03a43418a870f4609d4109914f13be0b8c19f409b80f21234136815b05be0b8c246826d0afe03b45a68dc9091a3fc48ff83191ac501e603c809b091a34741f38cab15fa1df41fb80d4813714ac03c848d1a3a0a7c2f680cd0136046457e8cab103e0b74657923b18be03441ad878316f6399432a831302e2095204dcafd1956207c16e839102b60a1c2c3855d0daa073c23585d106262cb40f8809a819b01e424685ed15fa0fdc68e829f0c2e186406780cd023203461718afd1956207c6578c5f06c60d6c5bd8e650caa10640b987fc819b04747d3816880f301e43ae881b20c20fa40b084e102c22bf465583f70efa37c40c38aab01a216142c4815b1ed21444367815f05260e9c25c80cd0a8a0422068cdf101d203420c3c68109be1ce2068c15b01a204747d38f9d0b0606ec7b485110d9e057c14984b90805058621d800b0097012c0ae8e7280f314ac0c381610b1211ac1718afd1956207c657923b24ae198462f86f10d32371c3a2881b07760d8c1988b5900f105860c3816101da0a241dd80cf05c62bf4655881f06c50586067818702b6160c235809b85c623fc57e8cab103e0b746578161013648ec768846318be39943c18ba1045617d4072418786ae2d34144835f0b0a16240ad8f690576417c26e818702ba03cc80f86251e8e432c12c910f0e020da21afc35705120eec067835f1ed2137431282e306c50d7e06782e306be0d8a1b4c2390c3d0d8e4128bf724f50d7e6048ff086af055c15d85890b0603b40ad418b831606042c48f6900150d067b48c2b0e810c867b584dc85e7062c0c082bb0b110b7e2c48f691b061372163d1ff23dd09b613685848577002c75684da85132d3440d42878c5637da136c5390a36160a0a1c1430b11097637a8162849739cc7db41f9828a2dac1e441cf834a2efa0dec6b703fa0cfa0dcc81320aa20520d8c3630aed05260398d1d0b0a062c40d412b88e61372037c01f1bbe2ae403784e4822b023460140718e461c7c3c184d28097055c0d68ddf01e501260e783110f9234a41258513037206c4179403f80920524024804b056a00fc15d82e300e207e427c81270a8604ac0c14071809200fc15d82e300e203bc3748c6880e3012417180750306012c15a8145024e075c01f81150232105c15d83570d7601c4383838b14f2337c7e1813f1651052602582b5170d0436024804b05c60aec08a803f021a060c03a81f9037a049c18b8148837b060c418807506220a54333870701de30bc26585372281043602582e30092045408c8417028a18dc222404b80920d5c17182bb022a00fc025813901de01d40c1812703ae0434038870707162c4c53c8d8f07ba361c1898fc304a906b622e86810e7105360c181d7167a18ac53c8b131fa2361c28c883a80e30c4403887c2821b1df4739878f14e6073c08683c90a4a2c3c0dd8cab02b901c61888ccf029a01bc0388551037a0f24539877d035906f61888525035a39cc3d48448835b1cfc6ee89310cea07bc136414d999e34a43d4873f126209b40d688f682730c4438080918fbe30744a98e3108c9012e01f811505760b8c1ab8287051204e4025877d126a1e54655810d082215f40a6404b86ae0b8c15d8115007e0a1c14481390fbe1c0418887c307560244292804b11de068e33f8cc6812312cc0de404b83461c04188804b0a4a167400a84411f5e08ec048413983461f7c3808311039e24d461887c3075610f42188aab027214d42ce84e901e60eca09cc701126a1f0c38b825d096638c409c804b00e23372144c2e30576045401f8287009200741e482c71862148414442c7824e20c43d58182851301241e4840505c60aec08a803f050e1c041888c310f9234a4125877d126a333c28981b90362209c179428780920b94143804905c60aec18883570512253c0c1428980920b94077801d03f2058c093803f05760a2406987070512034c6558cb10c4a20142f685ff036a04ba144c6670dce0c8213ec2631c42097a131c7d70d0203cc1db425f851a46e4292849110f508ce239852483cf18042fe83df04d6229a0b7cd4b0d861b041198718829b05740dd41179fae19ec01d873908e6117421d8525002a042e835806880930d7c0a689df0216012408b83bb057600fc08a82e306ae0c440b7852518fa24d400a804b047620a447b809082df0aec024870105c60c441af816f1fe2045c1dd803f06ae1e4c3e1854703ce) (ReplayFast.packedGroup 6 0x137417784ad0906032c209809881eb03d45068c1b13c103d61718b591d8e18bc3198ff107fe240418b80a706f6208a049c0070022282c04983ff06ca1f3488c8b6910460d34515877d044a026e3ef8dcc8127004450583ff23222d647638b6910462cc431280931455001e00382950356004400e809b024e090409780d3037e09c407a82050d3503d60eb843704dd026e00382951c02049a026c09b0ece198404584210fa20c741fa85770662437a015c6610e9600aa009c57503e23e7a003c0131422001c50a86610022282c48788210a32361c3c1831305c6278418b87d1086e2334045402b84121a5a009cb59000f18ac00886330c6a001c67c8013121e282c50a8a1114261dfc372911d22a600a627f83448027001c00882e3009a440c0868cf90026208c924927b0dca00aa009c10d1972004c52b86e50051038604381c111420322009c81f0c6a18cc3178785098a0c4c434889d06ca004a026c1d316d9001e02686350c6618bc0088007121e282c50a8a1105c6278407088230cc2102c18b828f054e0c4c3e88875117e156421b8bdd040a3fac0f180a71e5e0d42070ca0b13c2284450a86610c6a18cc3178625103e1e1414788750f72240407b8135020d001e026801101c229441718b6d145e27ac31a86330c5e189440f8785001e27ac08989231ba2008c1bd8007081103860708b6c81372fe404d40e18d76013431a86330c5e1894008881f05c603d40708019086a27ba070c81f0c6a18cc3178785098a09bc44e88690cc20434009c0130de603240e381c90c9e2404070831706f503d6519866101271e14147887513ca378407b831701261f4408c80f4826f336c05c80f7026b0464049404d8c5e28fc76b804c82132f6c877404d8c5e00445158a3b05222db414882e31fe218bc48d86350c661e1440f84c5051e0c4c44e887500261bc4379804d0192193c770810717bd038648080e10515004e4608bf90026105411581090382153c20e847b065d004e3a580130d2d04762418530822715bc86b402b8cbe1b0404588230da6118421b833321ae383421c40298f121e1c31a881f0116210c1bf8408804f00ac013802920ce241a086c35b120d04260e084150cb5041682e81eb095a2c6a07ec319077a3e645e640d9863a0fd43d3869881371d9c11540798e8a2d3434b869502ce121a03bcc7b007e46945988077141601e4506407798f600fc06c809b00ed03664fc8af313c9035638082f8819b28cc3308a2e8193107c788841c81831f443d38ac4814b0d9468640818aaa020204dc365014a18fc0828ebc80f313f403bcd89003300643c54011813606fc03c83c91842026c0df80790792004403b86750ec6123406a8a891a32050c24481f90182079413481be818319d43b1870708263bbc16a81551d9e136c66790870af901e603b809b037e32f403c4077813606fc03b83c90a7e026c03b83c9037e004406080c9021a18ac33981270eda2a5c37c8dab0aa60fec1de841b05ee2b4c3e140c981aa0042060c09b037e07e403bc09b0356058c008876d00ee03bc6a48011013603bc0d584ed0976079204dc0c11d8a026c06089f513c20b8c1098319002212343b6870701aa206c1dd833703fa3bbc7a840c18136282404d801100ee284c3b680c119562bf46a4877d07ee28546f881130cea418424580d88183026c008807714261bac3b689e1121e0b8c2468079103628548a9906116262f4c6588aeb05b2069424582fb0936042204dc09b1d8a0304064809b091a00443b6881b019a346440982e301fa047431284750afa117c63391ef1ce6154c33a82e70f861c1c4e48c7b22de2a3a08ecd190776136c26e8181130e30ec2da85af0fa616e4209916f04260df44d840fd940225fc8aa8c67028e0562066c2e315be03346338a0113ee27ec3758f7b1eaa1e1c2d0409b802203f43b6862b104a208409a83f70efa19d404d91810e76109483083e90746047209ac13501fa18ac6a4923a826b03f431580c1208104766f38d250e0e143a084cd6301570c6c05540fd819200443b680c105c6123440d83bb20c2122c6b18589062a033c0de87d30cee19e423486250591032606489df18420324008876d0182123440d83bb13be0fec1be89af08b618947f884db09ba16e478e9125035e261c2d740c9997a030403c80c88183004463181fd018201dc06a8bcd054501de00886f90eda0f1c6318a9720c22aac40d8d1d02ca081c15e82b71b4e143c03b8d1f17fe33a2060c0110eda30bc54b80c113be0fec57e80d58df21db41e38c63152e19cc246881b1f1a0b0c179818102921a443c684db203e262c30f40c18022418440d8d1d0c3215ec2c0820701fa069c06040cd8c4a3fc414891ff09b60fec46d409b904a20841fb877d022501fe0048457094901e624680318eba206c0b09060802300c40088ec48063004403c848d1b06026a008c03109e200443ae803100f201fc2dc862b102e20843be803b104a0ddc1fb880f01a901fe00888170eba1c3c018880100fe2094410918107ee1df408983bb20c2203c2798187015e0332068cce708590336171882511fe49ec92b8c5f05a61bc40e2831720523584106846b0456172c2918694802300c4278803100fe20843be88250a3201e417180cd023215a491d910f24f6495c62f87830cc21bc41ad87671cca)) (q (ReplayFast.packedGroup 6 0x24c01a8a32812700fc0868013000e105c400808913ca28bc4e780cd062e49e40db9018811318ac41087830a3217bc2ab836d1f3e173c5bd86930166134442740798552058a02ec0071062004c56b8c39154a2bba024c21317de32aa018cd5f000d004e00380130eda1c1c825831100b9004e0188049000e060403c8391161a022442880131dae38044f340138c6e17bc5bd851900262cb409440798302012403c8e7d13f501e60c0818718f600c42ae86371f02374a018c079009205940038b0d14621c3c8778cad140200d40184079800e2c3438780490302022403c803510a101e663d8e09030d0126003831100921db4383904b00bb001c418876d1a52144c8744049800e2c340038079028201240498007106201740b6409380f2029c003870f006a024a053c0070282152a03cc049000e05640a4816900f221445198a311d863e2a03cc049230633e45b1807913c627b465c89011b0e05ba03cc049230600fc5b18079149e29444de8dd121fe029c05f8d130f0229cc0a140798092460c67c800710621524480807882d333e40698163025e007407786e71769056600388310eba15240a4c049000e024c2ab81490fa237445608e8f13c5052668a81490cbe0562024c007161a001c01f804910a227e46568635019101260038701106205a40a084cb0a86333c3be8935195601220c3ce7d13fd05a60b281690303001c418818082d305a44de8e9913d505a62ab816915823a344f141818a921dd45a6823f173105a63308a2508f606c20b2c00710621e343ae8c3082bf055c43d4159945e39144de4149946239144df414788ea2cd20a1c2af01ba3a6400384171002079c5e18ee1124215e43e58559058a0bec15388a311ae0cac45f83df03ba13dc02d87590e4504de33a825f08e613aa09acb0d000d04ae21590f4823b15f407a40f988ba0bba07ac12b09b6057400a40e193fe27e474789f6819316346568a73080a189409b40318062001c1f284ad09061da4039828d0616085413e409390a22c92044c55710b901de19e88710626041c1c1403783c2099419d40358bde0046315855716f6135c04485730b9e14647d6845103f5001e01b80070e1e004403b890f141600d44f085570c563b8418b8cad16f61f4400984d70cd619a41b04077997a00de0038037002201dc04980c90791024e0088007006e01dc04980c98c0e084a052c2e1060e25ea049c2e318f645bc0038011121627d44fc8c13069e2ca411289fb012628048cb83fd16b2026e319863509fe0322049c78d013500de01b824101c2209203bc0070eba0294003875d009641841f5809300ee2ccc1498263225101de83083b5051a01dc40d40e1806e049c18b803f048206fc0038625056a18d407a80e101260f2413483bd072a106c61a82d705421fb41e140938eba012c830809305de0a3422e8bb681c3001c3ae878d0cf603843ef873b0e720f2466782130e02268c0d187c3061a0a5a07ac6250239029624181608127047426d8077895a01ca022c3bb04f100de003870f00220b8c086807701ea45bc63d8045006e28444f089f51426197c1a682371b0a2c4c27f403785c631ec08691a51d8e2cc40498037014a1f4427f834c81eb01dc00882e3021a001c07c8a0b14222784509831701ea102c20681098cbe1b94589808b0fa210dc18940c98c6618d4147808710ea228406481c90c9e3cbc2ba41058c4a18d426d8f2f0bda15d207cc00707fe03d63ae8823104a1df431281ad007611a4256848300e60494830828d04c501de00882e3000e1d7438786bb0f1a19ec39d827701c245bc8d28dc900ee03d4312858d13ea18d409b40f598f60b8c8d28ec71b121502070c0070eba1e3433d8739087606b40258fd700760494555906107662ccc2568468819718cc31a80e0814b1af4052403793fe242c1b2865f07ba20943198635047a0dfc17d8415006e1f4427f8c12806f1f3c47d8036812728041b2831f0b7501165058a3107fe0d944fc8a9f195a255c5bb84071b0a14bc05c82c50125001e02284f1000d02262fe80f8800f01140df8007053a2da45ac82e5028a189406540138aae004a022c045002231c44548557000e1db4617846b191101160228a1524c60e845948089140646945988ec7063e362405c82c50032465c049c1c9113a0322044c04524c628545948a3f000e024c52b89ef062e022404cd19713b1024e3b68da70fbe2aac4f780890131011604980f5008a199c00391a51b921c6c31280cb142627b46e283bd1401032e3b686f9185e369c3ef859519e6032a049c00701260114171810d01ea19bc33387cd020a443c50989ed24923b1c319892d1086008c20441058df2369c0828aab24f62b441d540f5808a199c049800701ea0b8c082916481eb03d450941058f961db46318c2f03fa11ac7e2857307763002044c1050eda0e3438382d50afa123c044881b04f212b424187d7082502261dd880f01120aec72f4045800e1db4022910f021227845099153062e45bc3e884ed096e272a084c04505c6443c31a8633021a024c084858d07fe24045ed882313da1e1418b90391086008c1bd85e303b6029a084c88301eb042488740458126001c3b68c630df219cc61781fd01ea369c3ef859503da33cc065862508ea15f40228dc9126a32dc24783008197318c0f686730eda) (ReplayFast.packedGroup 6 0x1bc45144077800e1d1431583170622105c380893319561df43e18c25195a151c5148e650ca607642fa820d0262172a024c02b009201dc0038d5114a901de0038a55011a19ec3a2878d0e72133c59e870f12461aec2f9862b19563f4457e85d30a3220b40ce82db003101260248d51000e0124015837313ba399c211869d0f961f34330846b0d4a033c35d80310c56309460584d6809300ac0248081039a1aec01381ff139610d403b4081800e0124015893306e6399c50c80970722022c0538081038e00e449440a7800e286473081228117016c282850709f61a6483387cb0cca198c6bb85d510fa02cc1954081800e066c49985cb045613145c18322809300ac0e6802700921d4c3a88b3d086a095461283130be6248203bc753167a1d4413388a105fe096c12a8747041609448148c25044e200c18984a30c72135a024c007004e105c35d8e67062e309410981d90c561d2428285071d06135a01cc17902f60cfa015c02b048e27ac01c807724f6012400389e113d6241c4f98c1f1db22d644118b310c4a1df4053880501b62a842f689df09b6055c05f8d3507821a5a03bc701048e27ac1888049000e105c4f5890713e61aec0458805100e17b40bd86031b0e01dc14f82af19b2303434b89df13de1f343c68953125a045c039854102ae119c1fb804d8e5e21ea01cc9eb009a278435d8038809b0134003808113e501de12a858f111e0c7c2028e4b125a036c11a404d800e00ac18884170e0227ac48389f30e8a02343a884650a8e02a43158809195a195c0b985088057001c4f589c70de6241c4f980770056278493d8ed916b2414c4118b31183e18943be80a7100a201c55085ed14c6136c0ab80bf1a6a095411e8ff1009a0b2c08e40bf8cba0ca46cf8060814f1df401886bb0e8a02343a387510cf608ac470878b059624b463d8125095e03d2015c00700ee27ac4e386f3120e27cc35d84170116201440385ed077605ec10989df0c06361c2c782af00560b3c4f785410f1a0fdc08b8d9f02ae119c39783b48117001c4f589f30d761d1404687470f1a045c4ef8c7b080a3fdc2cb407793d61aec03b803913c101de00389f300ee0206054880480ef001c20b89eb120e27cc3a880771012084c28480798c56337a03bc007015101d6149811c809b001c4f98ed914f2241c40286050456095476389ef24e605ac13784c508020baa01cc0071d8e27cc054862b19562bf463c88090a32006420c8f16806f1574591902b0c62093416e8018806300fc0188007006e030c0df4031800e00dc0978163030617fc09380d3006203bc3738d0f189615640a080748063001c01b812f0506060c2ff8127006200e40268cc1027101360038253030500e60038183123a0512018c007025e060c0b1828301a6079410980a70792013401c85570cf61e343ef803080eb001c0c185ff10120f6456a80d31fd604d2026c007022a060a01cc007062e060c2ff81450aaa403a01bc007006e279451b800313f20384003803713ca28dc5178a1b122e00e43878079000e28dc4f28fc31b1e245c53c825511c6227c12d800313f21bc420b8851139e49e478a82cf17a2011c1df80ab05da2dec19b8803190d00de01f8007006e248c52a911313d628845dc8ad504a62024402870f07b220b423b8f2316f624842bc80dd086a0e6a01bc007029201d402680d9230611ec013803714b6197c64980c10f9e1fdc084860116f501d603a80370de217fc5dc8a0880eb001c4998a2923ea2864378811301161fdc61e8e0d01821f34331837103c101360a4804d000600dc37885ff1e3227dc12988050022050a01bcfc3006e009c05f40378f9a00da026c007082e05244998a2923ea1bc4747807501161c046c380810b1a03245038159023201346258ee11242156403b404d800e1f7c49985ed0c02013452f8327023905660038317126627146dd80dd1dca08340f385788103001c6c3893321e602045214149800e27cc48389e30bfe300c23d8c4b16f61d4c3a888090f9e15e4490817704aa24b418940d9800e105c0a48fc315aa036456d8037017e1b942498c0314f22dec4908e75055603743fe865a81b3001c56a8fc30f9a1f3c18d831d01b20fd437284930ae50526003893314b61b9432f808b19260c5c08487d11fb218d44888b7b08421de4300822a806f1f2c332803682871d1402ac78d022d00de3318055006d05063a987510116078209ac55b07ea15e206cc08b0fa23f0c56a80d881c30b8c428830e819b157c2b0805f045622c4192847f1865012e0ab8d9f009502fe0458fc315aa3e6c115842101b21f42053c6f5014e082c6778e910cca198c02a81e0814f1d4c75a4093800e28dc48b885100f307fc5054075800e295451491f50116001c4ee8e6719de3ad45628ee917a23f1428382b303c1017602e81ff141901762aa8b97156a18c412a84350625012637889e28073001c51b808d145e033480c89cf22f61eac1e989f910a2282a018c1170d8a125422e83b88027080c4fa4007826a00e400981f30092001c418876d0061012601c800700ea00e40698295003a04bc009807903c900e600980071062024c3b6805d030200c405380390091029e003883101261db4018818100ba004c31582131ba6043404489f88127001c5868181000e20c4009821301261d746af80e08127)))) (q (q (q (ReplayFast.packedGroup 6 0x27c506405587220234403810d07a60f641ed80a9142a1bc46068a79174205ac18b892d093e0814175822a809b00ac009d16f021a000c0094043800e00b43808027006e00ac50c8a2900721f7c02185a511f1010e0038a191d8e1bc412380230722297c3b3804306a6031a021c007143224cc12387491cc22d6421a80ca8073001c0214023800e2864503916b06320ef461a8c6709560f2c16887ed113a008c17e402d800e009c015802d14aa2844538800714aa062401c402d800e009c01586bb031200b401c81cd100a201c301860507a60f6482189cb0456082c6db82cf2032238429182ed23b60efa01cc745011a19ec3c6873b0e72333c1c982f8805b001c01b8027042600c4015837313ba399c5038039005a108c75a87cd217a11ac19d80c1009100b600383730426281c50c8e6713ba24cc018802b0e8a28a45e8804914be1d247308b01086a02c411e88430059012633d878d1fae0494257811c8073001c0138a191d8e1aec52190f31042146401c84230f96198405f4039800e00ac01390f3145214644108a191d8e399c4ee89330d76029c01c80190692141c49040398a322084763816b06aa00e40724027800e00dc01580270092248c52a87010622013403b88070f560f641ed89ff100a361c21a85ed0c06038412a808514a101360038a551246105c35d8a3b21e2305c05688071a4201ac66f83d9100a2ca421a80190c0604fc296862c8093009c01b802b00921c04188804d00ee00c43ef858d0e0215a47e1880514f2363c2f683171b0e10d456d822b04aa0b14042863310421df41d581a3015e148c3e8886508a61a54378812d01c22892026c417021a000c7e180ad100a201c2f683db14f208ac12a8d87086a0efc16280850c662cc441083f70a5a18b44fd8a3f00aa1d7c6cf846702ae0132056c3110e021d140468953031a154c2324049800e00ac01b8027048e00c402480ad14521bc400384351b0e1aec05c8a07018e015407084af1b3d031e00390bd14be1a5c34a876702d6081423784790626225c45e827f00e102e62028e4b1662036c12740ad800e00dc013802b009228a43788007086a361c3a287df0b1a0c5c3808933048e105c35d80ad140e015452f874902d6076404381fd040a224c0628235047608e4166834d0afa03dc1fb85b5096223bc84b40ad886a29cc2028b310a8202e416287670e922f641154049800e00ac18b83110e0200c452190f3195a281c690843510421df4024808114523d5406386f10159031e02a875f1b3e41ac25781d101cd02b60038933217a297c34b87d102d608142b0884e8103001c52189c506060a6c6914049800e20843be8a0712661d1404080550f86015c1068a5f0a8e141c262865902ea08aa013c031006e00ac01389d5042627fc0e6800714aa011c20b8569100a17b43018605100e0f6402480e114a23094048c00714aa201c1ec88050c0a180c491816b0366087c15f817e8093248c135886f04ce22841158a3b21e2146417f80490b9a1584100834301c63c540908b3f134e15b2024c63115c205fa023c74500aa0232013c213006e00ac0238049039a00c404888050bda201c1ed83d90ad2009c53c826704b6017c44c88af117e031c06c869d0d2e11ac3e680ac81b3082c1028c4f01b2038602a811d0ebe367c207829302bd036693989d90d1e11bc0b5807109a609fc3c28aac818f136469740918fbe1d1404687530ea219ec02a914f12161f6418a8ca1066e10d412a8803012101260038213006200dc015837313ba399c503804908463ad43e690bd08d61a9402a80c1819e367c25785888093001c5038933082e1d1402a8048808f084c20b803700561aec018856901823f0c0638805100e05ec06c86f1004e29e41158267013e238445089d1041636dc78a82cf05da011c1df409f8de2201c402817b1f8608ac12d862f1eaa02ac0708697013e0cea070c2050b9a17e206cc807100a05ec7e180e10de6240c4e880d914f208ac45981090d361f2c33184a882130814344832d0b9a1f42070c807100a05ec7e1802701c227441058ff507c234ba070c807100a05ec7e180d90d3a1a54102832d0f96198c53c86310bf503660bd850304b618bc4578f4b0491031e7e184170d761d1404687470ea21e3408b89fb229e47fc4e48adf19be305c28c86f304ce22844738f1505da1e2c1df8b3f02422c02060c007042600dc01586bb1cce290c87988210a32020421187cb0cc218c405fcae100310206003877d140e24cc20b8745022e012652f8749062e076201bc007005600dc52a8049142217cc5dc4049800e012401b870114aa0c440294037800e00dc02480810e0206246a880c70e8a19ec3c680b38f7e333c39c40a983fe2822040c03701020122048cc2512420c4a040c3110e02014a03bc74501220232029ccab15fa207c6a885f30e8a015a01bc0070102001c024802b086a309418b80770e0224cc35d862b15fa32ac65683f7237e1df401b8a430fbe0eac0d180af1452399405480530bea19540b98171067102a600387010efa068c35d820d0ece3f1c52f801907760c9c28f807f80d20052029c37904d608ac189887f0a4614a40a58697040a014a01bcafd0c5615746bc803715c201fc1ba4037878a00da03bc007009200ac03b8228812f001c114408b8aba18dc5eb84d68103) (ReplayFast.packedGroup 6 0x36ac12e83ab0a4a01bc0f28311064e254c085909680770004093802b8006020a00dc00101a600c401580ef003600740d5803b0002034c0938083197e35442f68c0d0fbe07f410581e50e02031411d82390afa136c26e846902ba05f201dc001024e16a4041401b800200c4069802b01de020c05e80271aa2020c2f9878d0cf61d1403b803b1fae0184629867b0fbe006c37083ad075e425c2928068817b000400b407786221c0403b4007800e02f2061c0070185032e003909e818f001c25e40c1800e138a05fc0071cc102ee00391948173001c12240b1800e43ca056c007228d02ae00391be814f001c89040a3800e03c204fc00714fd02460038932811b001c52f4085800e0622041c007030501ee0038a1880f3001c4f94071800e2712033c007146d017e0038a5a80b7001c5214059800e188a024c00713b900de0038a068057001c0c186bb005606ac1728cab197e17b4658862509ba133c556402b824e005c01380070299009e012804b0a4a117c0384017800e049c0c180030791002e02580250466002a000c0070002295400b9137142227ac1c38bb8802f001c0008a55004e293c4f589230062005c8788a3b182e43fc3bf800313fe20941fb80250aba07a2012c055009641ac43d83b3051a2aac039845d095e002a00bc001004e293c7d98007000229540138a4f13d6248c6c780171aa23f446a4882d0a02019200bc007000229540138a4f162627ac00189ff00621634491802500aa012c83583eb1ba2005c1ee8ff70cba19a43358313067a02bc0418066804b001c52a90ff14a2023441086350121005e003800114aa009c52789eb006215a46e8801707b2201c1589028802f001c52a87d116260f747fb828f1e160c4c444886b1b1e05fc30188050a02005c1088b01016e038c2b384590ca63c8c05386c0802f12dc3294001804e000400b89ed000e296c50983d30085005e000802700621b945b180070dca197c00b89f313c204cc76383d707e1005e00386e51926197c3b5803714323b1c189802b004a290c00b8ce10abe1584024833c80571b94649865f0ed63b1c162889d0626232417d805900b60f440e388ab0416321c78383370eae02ac2278aea804b1b94649865f0ed63b1c189886b0ad200941e7820d1fb23b447e3831d1eb63cf2012c6e51926197c3b58ec70626095469a8e070b1a1b9432f876b1c021f3c1ff8823071e1ee2006c00722d63e2c0154001801a000401286e5004e2d8c01b405589aa1d7c0b040378dca197c0998317179600da012c00d00021b9432f8133004e2d8c20b80310ad21dac88480250f9e017c2c680551eea18144ef825310120eec03c804b07d63fdc189828f00f622247858247041e1a642298567015e0e64041c45d0c4a0bba03dc7cf138e109c117835108b202ec2b3405f8dca197c3b5890d02663fc44f38cdf07e2017c488810f118a03fa012c0010dca009c5b1865f001a1f4418a802500aa3dd430289df04a620241dd8e2700960ecc13c85250afa01c623982ee80ab1b9432f81330dca361c1f840258dca197c0998ff113ce337c31883f08003003402a80310ad2009c4f680012306163420b84351f86249c53c8d8f04d6000c12a88e3045621e403d8f0b07e622543e5827f004a0bb43a38beb181a01c406884f4804b3f0c4938a791b1e09ac001825511c608ac43c807b1e16223c44f8025046a21c43e787cb16860d4405d81070ace30544908b3f0d2a046c5f2407b8c5632ac63c85650be614643c58529010601ea012c7cb04161b7c78a901920520b3c17680251006248202ac0310ad2009c4f68001124e000c53c8d8f1f86280412a822b11c6015418b87d10cba33e4330852300960bb40338633086a2d0a033c82123021df4057845d0e860bbc149857c80ab18ac63c85f305da135a000c92721de28f466f8a791f86146412d822b115e01343e587cf0abe17341028001066e0154378856d08fe2484401869a80ab1f3c66f8fc314f208ac2e68205066e1f2c13388e70a32033404f8c0d05da200c24c404d8c6237ba006c007082e009c018856913e6296c372865f0ed6324c02a858d00ce1f3c7ec8085072201347fb828f054e021c78588bf113209fc051870f009600347dc84530ace02dc05d83390f720eec1fb83eb076a02bc149845d015315f4177400d800e1b9432f876b19261f3c7fb82a711be0a3c78588a710de3f64499875700b634d428083df067202dc3d2800d08b23c8c3298b4b014f046c40f87b88147001c52f9147033e11645ee404d8dca324c32f876b1a92361c0264085800e296c37280670f9e3f64649865f0ed6281c6c2828f010e21fc44c91bf1c96336c7c58afd00d708c4051404d8ac60132033c0072076296a02ac0070dca324c32f876b1266290c00b855f0ac2348410c85911a2d005e32f87d11f7e0c7400389331486005c3188446809b001c32f86e512660a9c17d88df01561f447ec84a3040a065c5614049800e197c3728933063608147f58371066e2b0c34c817700cd00de61283f0805b001c514402b800e2864503916b01f9009e0038037005600c4013802d14aa284489b8fd5100e2ee43a2808d050201244ff4043870e2022016c007005a009c01b802b00621c040218189009a015433d878d01661d146cf84af00d604743ef842880d704340548a7914e2)) (q (ReplayFast.packedGroup 6 0x1d6c78983c7091600ca002c0ef001a0014026c145017a04040274005801a03bc0eb8083000a06ac00dcb131b0e03146c781d5003500866c78068801b0f2422687070cea1d6c78982d5078e122c65684130c4a18ac257815509b5002e042802080130024109800b001a00040428021009a017c03d8bdb01190136887810d0086491c026806b13d901360ea86670efe3e2c37586c124f644746c7891505b210e2021c9ef24c6080c50a4021816a1df43c888211046189431583f701ea0154025902101f20612006c03714c6010c4fa400b801a00241098001004201340058016809b0024109800d0002105c010800b0b5601344f38cb9182d01360268b1308aa0d2c1ad8d871d26088c51f404d9b1e249c8778a23147a295c4eb85191cc624540d986f70456095402689110342173444f86590b3608042608f1480171d6c030800b00aa04dc25780728043242c50089fb139204444fb400d8012084c00689ed138e277c01386ed13de32e43339220801b0024109800d014e017c02486ed004e007e635808c801b105c0068027003e0d6c3a28d8f00d6201c4028b1307b2180c6c383dd1075007e0008417001a009c3438d8f06b601ac5898d8707ba0b1446b8021003e35447e880651a9214043aa4021858a2aac13083c702a60f6437181fd0ae208ac0ea8fed13b1007e0358b1307ba361c17d8317000216342b4801f0cba19dc33c87d101e602bc42d84590042469c5fe89d880d7363c52b8069922a0754037401f8002363c58983171b0e0f741628069003e054c28783f7232e0bc2034c31700021f6403486b70916011c9188de7048615f414f847d08d208ac079902103aa0fdc04c406983fa256c81483bb07b208ac1db84f301e6055c3514027804e0004030c62b0eb619d457e8821006346041fb877d084a018410e81531bce2aac1f183b2801b242c50089c90dda363c58989f7045e361c1ee80a1062609542b8854d0c060d9c31d400980020024042800d0062279c60b877d016a32e2018c00d001200e40068009010a0004001803102020d6c02785ab110607d4931404f8e0e1d6c5b283c7155500c675482c70efa02d200bc05f016232c4046400d801202140008707001a27b44f08013009e2f6c78989ee8027278403c89df14c60a04909400d8002002404287070026017c03d8b130da63b1c0438899001a02fc5ed8031011a1d6c0344013800200240428013002e013e2458489006601a40278b5280d3122c24480330e0e34a41868073009f22a4023403395561c1c33a875b0166104c16a8e73011e03ac3ed40178e0e3c4c88786250c56005c5a98157095e136a00bc2d5078e1ae455581fd043600ca004c0010e0e0c44004801713ce305c3be804f1971005e00489ed00f20c44000870713c61bac0298b1307ba361c04382a7051e226445f887f002e0e4401389ef1972199c5e98aeb03aa126c2698bdd0e3a1d3c7e4401793da01e44ef8c7b232610147258cdb0e1e3a04035400986220004383801700be00240588cb1104202343be875b1e261f0c2358547005a030437584c68013005c02f809106220004383831700d21014055840d081600b400286eb011a02b4333816b19561b0c3e8816f010e0a9c00480b7113222fc5ee8339054a3f22034cf8b104602343be804f8cea01163ad860880633c4c7c5808c802f0c440008707002e01140808031091612245558b6500d100c60228001002e0c443838f1300a616ac03b83f702b600c40c785830cee1354027407787021c1c7898101002e0c4402985ab07ee077c1ae83c7009e03a426a8588808b000400b8005008a1224245801706221c1c034c04f16a6014c023c157008d013e555906b06221c1c16a8d2900a603cc1db8279076624c40958298808f12bc15d404580021c1c00b831100621f5c33b8679086607f410d86a700a600ce0798033095e135403940338b1206d4067857d008a0cfa018c0010d621ad43a281fd100a17b42c480cf160100863bf849c800b0c4438386750eb63c4c00282d5078e122c31e8aab20d6104c04780210766013c2158272802f1c1c001890b140227dc0188f13002e11ac4fd91ff0bbd00c618b890b1402280c5f7882116262f2c0ea8635018a006e48a822a802f1c1c33a875b1e26001435982d5078e122c0fe841301d60c448148053077612bc0aa81910c7a3c7421f836e800b19d43ad807c8003000400d8085002e06fc093808300560f2401881bf01060014012c78d0cf63f5c39c80b3199e035200bc001010606fc09380d301de005c0128031803a29c2012c127037e020c0eb80250c4a18ac025803309b500967638b13160e0c4c7e18a791b1e095200dc0010036009403b82b5104200c40418145195a0f24093804700d206ac0eb8d21043d01de069850b01dd0096000801b028a0ad40698031004a32b41e4808301a629e40938031028a011c03481ab0ece075c03b404781061d1400e80470cf61e342f9855d00771ce426785ce804b049c04180ef002e00ec01280bd99c206aa012c82507ee35440124069900a35442f6800a8077020c3a8875303ae363c11583dd16260c1200dc0010062034c00d850b01de00ec1e48069035602f409340c5898a36a416240bd8106075c7e18a7900ef363c037c22b1b0e087c41088230c6609ea034c7df0dc619ec3c68c1d004e) (ReplayFast.packedGroup 6 0x944f74013900a2024159810d1772031c03080118042010a005d213002617fc00b40038002001454b8673082612bc1238007000601e403d802302ae2d6c26d40038002001454b8673082612bc00380110006002c1ab40038026000c916401180022a5c3398413095e1be400d4007800e024400f802d00ce17bc0448010805b001c00f862b0002001437c8673152e00b457e882107ee1df40188213009200dc37b906b0066016c6bc84970dae187c3ea82e9076100ce0288049005a2a5c37c86730fbe36ac6e691a9175a125c0d4807312de2e7c2358e8500e216e40e880ed008204f2018c3f7152e1be43398311082602ac835803101020e0401e4031952e19cc20986f90fbe0eac0d1813a803f001c03c80910002001437c86730056019c00f8213006e009c01a808d00b602c405d80a3156a146431882fb062e1a4c08184710655007e03380910df219cc014808d006200dc21a8317003e016c05d80a308e204a434984ee803f1f7c4d1857d003d00c66c280c916ee016a015c007000a00040158213004e00cc01b402b80022a5c37c86730622104c00484af0036016c5bb8357006d006e3ef8dab134615f40a88014800f105c00286bb00320004002801b0056009c00386f90ce600d420b803b0062279201dc41700760434010403b9466065451f40358fbe36ac4a5852506b2025423a801e800f006c00080050df219cc54b8027005641ac0198d510e8a10bc1e38eab0fbe36ac2928bad029e001a00cc5f30c5615ac410851916f62484582801903660e62019c1c3085e2d4c257835680570004002801b004e084c0158cc8804f0b844ad8d2a8037001401380010622105c37c867300a600a400d8851021a17fc60181950e8a0c1c02b8625003e28fc01089e6803f36ac292801502ba0bbc26d806d0a1a016200dc01b13be3dd400f401b95be006a014c78d0eb6045c0528d2a804f0c4400080050ce62a5c209816700022a5c37c867300a612bc004801f008e055c233858306ae136c10b859f028d007e086801b13be27bc6c28a730bee0754098401b8006006a004c6f90ce61e340224005800200140048213003e049c07781e5004e04bc041806f07921d6c33a80830bfe00cc01480748067155c31588210efa00ea014c04b00520f8c835812508761e44054402980d200cc184857c803f000434380050012007c02a8213005202fc05c40298bfe018c065401f800a002403280010052029c03c805f00921bb400f86ed1626024420b870f0cea1d6c01a804b062e08bc8cb8c25125a0b341fb82c506260a9c147804f113a22e443a877d1ece08b47ae88210d8e133421b84bf23da0412014c0050012019420b80010d0e17fc6018b1510120eec035802913da271c1cc834b0c4a18ac01989ee805317fc40483bb05662c543438d8f0052105c343804c80d717fc4048c03056624845bd8b150426272481989df0dda0d2c6c7882d0a0a3c8c2b985790f96037419a81990735019620b89e500ce245c51889cf0dda363c589897707ba309405082cd058a08ac2b888810c06095c4028f23023e072a004c0050012019406181be80cb04bc041812700020194035806f803a300a035c31101061c1c33a875b062e01bc0358075856a14ec41083f70efa013a037c62b0bfe015a035c75b0cea01a41dd906b066e05840fe85170d7101a6025803307d6117c2be863d0a4a1e4417a4065810617fc11040298e1e20b428085050ca615cc3128557006500260008005001200a4343805500c6017c03d8069048e0192034cb6900b5019603d86d300f202442c680bf104a0c5c1a6809b17bd018e00086870bfe300c58a8b7b10122484159806313da27845af86d30d960b1441688690a0a3c8c2b9857903921c32031c5ff10120eec1598b1511ea2b540ca8a0d00c200843f840618e1e00d4416804b0a0214141f586530af2189406780dd05de26cc22e8aab153501564f28067122e28c450580c721b6363c58983d303ea1b4c7638603058a20b443483d5056207240314029848e004c00b90c90045005e033800313f10026002802900122144188841700021c1c3438055002e065402689e680ab2c84387875b006a015402f805b0162028c5948519068e194202ac5ff1012015c1dd8625006500a6004800500522142027c04b1bca1cec39c8125035a0a4c23983e300fd00a62c6831100021c1c343804f012201e402f8b1300aa02343338cb11f1618d418b892d00521f441538bd30d92156445c86eb094d015638786750eb600d402580550c4a00cc26d82ef0a1a41aa02ac82100ae1df42f680750e75013e2c683910622105c0298c030bfe2c543a28b7b1012248402b83bb05661894019804d13de27b43338f8b03aa0f74014858f054e2f4c364817711721bac9038578809b300c2ff8809056624845bd8b1515aa01ac0108b150bfe20b42828f2307ba15e406e839a8067012c177845d08e62aac2404031832a279a004c009006227b44ef8e7713dd00c60188003015a29ca018c0370057242c00dc0211405002600280010eb619d43838e9a800b0004004812701de00140f2801b004f03ec0df401b80120004093800504260f24077801b028a0ad401580bc80370f2407780270356020c09381d7003500ae3ad8675104200c4412400581de001401583c9009a02141ce800d8e0e))) (q (q (ReplayFast.packedGroup 3 0x3722006c5f316f600646a88bb90116279a005c6f9152e19cc6d5800d09ce07dc5558da68007000c0038001000a002c1098037038600e2005c001000a000c0138007001604340089164801700040028003000e070c90040038006001c0428005001600e40028007010a000c0058079048e008c03d8ec700ce000437c86730b1a1f7c6d589a3002a15f40ae84db017e17b45988823062e3b84007837a8017000437c86730d0e002c009801713ca278464689e6802f002c6c78093021a17fc1cf805c80271f7c6d589a30afa00540c9815d021a136c17785ed013e143402c8805101224840b387450566004c4f289e10d96) (ReplayFast.packedGroup 2 0x1ba003c003024e075c041802b037e09041564003800e0014001800b0c56003403c807b00ce0db42f78b7b01be035c7cf8c211242052c596809c801b18ac35d85f300322ee462a8907005e2792005c003000e025c00080050006001c04286f90ce61aec00687df1b5610a400588770581002e31580850016)) (q (ReplayFast.packedGroup 1 0x20c1888009001700746a840078006049c0418007025e17fc005800d977206fa005c0030106001c0978001000a002c013806e8017020c09780010052) (ReplayFast.packedGroup 0 0x3f0006001c04185f3024e0004002800d01060024013800a8013)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h58 h59 h61 h63 h64 h90 h91 h100 h105 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3158,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z4084,Z847,Z847⟩,(R u63 Z1543 63),(R u48 Z2342 48)⟩,⟨⟨(R u7 Z295 7),Z3469,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1027 u5 5),Z1716,(R u121 Z2531 121)⟩,⟨⟨(R u27 Z484 27),Z3904,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1191,(R u6 Z1921 6),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,Z2161,Z2819⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z896 u90 90),(R Z4106 u100 100),(R Z896 u90 90),(R Z896 u90 90)⟩,(R (R Z1613 u64 64) u160 160),(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1060 6),Z1754,Z2570⟩,⟨⟨Z538,Z3922,Z538,Z538⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1965 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,Z2203,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3323,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z4129,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1634,Z2419⟩,⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),Z1806,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,(R u27 Z1327 27),(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨(R u48 Z749 48),Z4027,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1484,(R (R Z2271 u100 100) u112 112),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4165,Z981,Z981⟩,(R u65 Z1676 65),(R u57 Z2493 57)⟩,⟨⟨Z442,Z3818,Z442,Z442⟩,(R u71 Z1139 71),Z1886,Z2646⟩,⟨⟨(R Z627 u69 69),Z3965,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1380 27),(R u57 Z2080 57),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z802 1),(R Z4050 u90 90),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,(R (R Z2323 u105 105) u125 125),(R (R Z3050 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,(R Z4090 u100 100),Z858,Z858⟩,(R u63 Z1550 63),Z2348⟩,⟨⟨(R u71 Z301 71),Z3489,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1035,Z1727,Z2545⟩,⟨⟨Z501,(R Z3908 u90 90),Z501,Z501⟩,(R u120 Z1198 120),(R u70 Z1935 70),Z2688⟩,⟨⟨(R u70 Z674 70),(R Z3991 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2168 u105 105) u122 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,(R Z4111 u100 100),Z902,Z902⟩,Z1618,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3613,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1069 6),Z1769,Z2577⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3928,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u7 Z1974 7),Z2730⟩,⟨⟨(R u71 Z717 71),Z4011,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,Z2215,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨Z952,Z4135,Z952,Z952⟩,Z1638,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u65 Z408 65),Z3699,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,(R (R Z1823 u44 44) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z586,Z3951,Z586,Z586⟩,(R u27 Z1336 27),(R u48 Z2013 48),Z2759⟩,⟨⟨(R u48 Z758 48),Z4034,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1488,Z2277,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,Z995,(R Z1687 u105 105),(R u57 Z2502 57)⟩,⟨⟨Z451,Z3825,Z451,Z451⟩,(R u71 Z1148 71),Z1895,Z2651⟩,⟨⟨(R u6 Z635 6),Z3969,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),Z2117,Z2787⟩,⟨⟨(R u65 Z821 65),(R Z4054 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z4095,Z868,Z868⟩,Z1563,Z2362⟩,⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1043,(R Z1743 u100 100),Z2554⟩,⟨⟨(R Z521 u91 91),Z3914,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1207 120),(R u70 Z1944 70),Z2701⟩,⟨⟨Z682,Z3995,Z682,Z682⟩,Z1428,Z2185,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3305 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4117,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1623,(R u48 Z2389 48)⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),Z1786,(R Z2588 u122 122)⟩,⟨⟨Z563,Z3934,Z563,Z563⟩,Z1277,(R u71 Z1988 71),Z2738⟩,⟨⟨(R u71 Z726 71),Z4018,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),(R Z2219 u105 105),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3372,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z973 u148 148),Z4148,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1647 1),(R u48 Z2450 48)⟩,⟨⟨Z424,Z3742,Z424,Z424⟩,(R u7 Z1120 7),Z1869,Z2632⟩,⟨⟨Z610,(R Z3955 u100 100),Z610,Z610⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u120 Z2040 120),Z2770⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1493,(R (R Z2299 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1001,Z1698,Z2511⟩,⟨⟨Z469,Z3895,Z469,Z469⟩,(R u71 Z1155 71),(R Z1903 u69 69),Z2661⟩,⟨⟨(R u6 Z644 6),Z3975,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,Z2135,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z830 65),(R Z4060 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u90 90),(R u48 Z2331 48),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z4100,Z878,Z878⟩,Z1590,Z2374⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),Z1748,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z527,Z3918,Z527,Z527⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2707⟩,⟨⟨(R u7 Z695 7),Z4001,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4123,Z928,Z928⟩,Z1627,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R Z1796 u100 100),(R Z2593 u122 122)⟩,⟨⟨Z571,Z3941,Z571,Z571⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4022,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),Z2253,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),Z4155,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1655 1),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z433,Z3811,Z433,Z433⟩,(R u7 Z1127 7),Z1880,Z2642⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,(R u27 Z1376 27),(R u57 Z2072 57),(R Z2779 u56 56)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1499,Z2304,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1013,Z1705,(R u121 Z2523 121)⟩,⟨⟨(R u27 Z477 27),Z3900,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1168,(R u6 Z1914 6),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z651 6),Z3981,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2797⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1535 27),Z2337,(R Z3100 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z4085,Z849,Z849⟩,(R u63 Z1544 63),(R u48 Z2343 48)⟩,⟨⟨(R u7 Z296 7),Z3470,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1028 u5 5),Z1718,(R u121 Z2532 121)⟩,⟨⟨(R u27 Z490 27),Z3905,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u120 Z1193 120),(R u6 Z1923 6),Z2682⟩,⟨⟨(R u70 Z668 70),Z3988,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,(R (R Z2164 u105 105) u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z35,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨(R Z897 u90 90),(R Z4107 u100 100),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1614,(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1063 6),Z1760,Z2571⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3925,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1967 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z704 7),Z4006,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,Z2204,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z4130,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1635,Z2421⟩,⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1811,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z578,Z3946,Z578,Z578⟩,(R u27 Z1328 27),(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z751,Z4029,Z751,Z751⟩,Z1485,(R (R Z2274 u100 100) u112 112),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,Z984,(R u65 Z1679 65),(R u57 Z2496 57)⟩,⟨⟨Z443,Z3820,Z443,Z443⟩,(R u71 Z1142 71),Z1889,Z2647⟩,⟨⟨(R Z628 u69 69),Z3966,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1381 27),(R u57 Z2081 57),Z2784⟩,⟨⟨(R u1 Z804 1),(R (R Z4051 u90 90) u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,(R Z2324 u105 105),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3198,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z4091,Z860,Z860⟩,(R u63 (R u27 Z1552 27) 63),Z2354⟩,⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1037,Z1736,Z2547⟩,⟨⟨Z504,Z3911,Z504,Z504⟩,Z1200,(R u70 Z1938 70),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z676 70),(R Z3992 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1423 u90 90) u91 91),(R Z2169 u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z4113,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1620,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1071 6),Z1772,Z2579⟩,⟨⟨Z555,Z3929,Z555,Z555⟩,(R (R Z1263 u90 90) u91 91),(R u7 Z1976 7),Z2732⟩,⟨⟨(R u71 Z720 71),Z4012,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,Z2216,(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z954,Z4137,Z954,Z954⟩,Z1639,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u65 Z411 65),Z3701,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R (R Z1824 u44 44) u164 164),Z2623⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1339 27),(R u48 Z2016 48),Z2760⟩,⟨⟨Z760,Z4035,Z760,Z760⟩,Z1490,Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,Z998,Z1693,(R u57 Z2503 57)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,(R u71 Z1150 71),(R Z1900 u69 69),Z2655⟩,⟨⟨(R u6 Z638 6),Z3970,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),Z2122,Z2788⟩,⟨⟨(R u65 Z824 65),(R Z4056 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R (R Z2328 u105 105) u125 125),Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3205 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z4096,Z870,Z870⟩,(R (R Z1585 u91 91) u127 127),Z2363⟩,⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1045,Z1744,Z2560⟩,⟨⟨(R Z524 u91 91),(R Z3915 u100 100),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1210,(R u70 Z1946 70),Z2703⟩,⟨⟨Z686,Z3996,Z686,Z686⟩,Z1430,Z2188,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3308 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z4118,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1624,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1789,(R Z2589 u122 122)⟩,⟨⟨Z566,Z3935,Z566,Z566⟩,Z1280,(R u71 Z1991 71),Z2739⟩,⟨⟨(R u71 Z727 71),Z4019,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),(R Z2220 u105 105),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u148 148),Z4150,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1649 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z425,Z3756,Z425,Z425⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2633⟩,⟨⟨Z612,(R Z3956 u100 100),Z612,Z612⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R Z2059 u100 100) u112 112),Z2771⟩,⟨⟨(R Z787 u112 112),Z4039,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1494,(R (R Z2300 u61 61) u173 173),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1002,Z1699,(R u121 Z2516 121)⟩,⟨⟨(R Z472 u90 90),Z3896,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u71 Z1156 71),Z1905,Z2662⟩,⟨⟨(R u6 Z647 6),Z3976,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z832 65),(R Z4061 u90 90),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1530 u90 90),(R u48 Z2332 48),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R Z4102 u100 100),Z884,Z884⟩,(R (R Z1609 u64 64) u160 160),(R Z2376 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3525,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1054 u69 69),Z1749,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z2713⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4125,Z931,Z931⟩,Z1628,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z383 1),Z3661,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),(R Z1797 u100 100),Z2594⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z735,Z4023,Z735,Z735⟩,Z1481,Z2259,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z4156,Z978,Z978⟩,(R Z1661 u161 161),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z434,Z3813,Z434,Z434⟩,(R u7 Z1129 7),Z1881,Z2643⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,(R u27 Z1377 27),(R u57 Z2074 57),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2306,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3443,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1019,Z1707,(R u121 Z2525 121)⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,Z1174,(R u6 Z1915 6),Z2675⟩,⟨⟨(R u6 Z653 6),Z3982,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,Z2154,Z2804⟩,⟨⟨Z840,Z4080,Z840,Z840⟩,(R u63 Z1538 63),Z2339,(R Z3101 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z4087,Z854,Z854⟩,(R u63 (R u27 Z1547 27) 63),(R u48 Z2345 48)⟩,⟨⟨(R u7 Z297 7),Z3472,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1032,Z1724,Z2537⟩,⟨⟨(R u27 Z493 27),Z3906,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1194,(R u6 Z1924 6),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3989,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R (R Z2166 u105 105) u122 122),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,(R Z4108 u100 100),Z898,Z898⟩,Z1615,Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3599,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1065 6),Z1763,Z2573⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3926,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z706 7),Z4009,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2205,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3326,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4133,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1636,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u65 Z402 65),Z3696,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),Z1812,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z579,(R Z3947 u90 90),Z579,Z579⟩,(R u27 Z1333 27),Z2005,Z2753⟩,⟨⟨(R u48 Z752 48),Z4030,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R (R Z2275 u100 100) u112 112),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,Z986,(R u65 Z1682 65),(R u57 Z2497 57)⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,(R u71 Z1144 71),Z1890,Z2649⟩,⟨⟨(R Z631 u69 69),Z3967,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1382 27),(R u57 Z2083 57),Z2785⟩,⟨⟨(R u1 Z811 1),(R Z4052 u90 90),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,(R (R Z2325 u105 105) u125 125),Z3083⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3199,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z4092,Z863,Z863⟩,(R u63 (R u27 Z1553 27) 63),Z2360⟩,⟨⟨(R u71 Z303 71),Z3495,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1039,(R Z1741 u100 100),Z2548⟩,⟨⟨Z507,Z3912,Z507,Z507⟩,(R u120 Z1202 120),(R u70 Z1940 70),(R Z2697 u100 100)⟩,⟨⟨(R u70 Z677 70),Z3993,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1424 u90 90) u91 91),Z2170,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3301 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4114,Z905,Z905⟩,Z1621,(R u48 Z2387 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1073 6),Z1783,Z2583⟩,⟨⟨Z556,Z3930,Z556,Z556⟩,Z1274,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R Z2217 u105 105),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z957,Z4138,Z957,Z957⟩,Z1640,(R u48 Z2437 48)⟩,⟨⟨(R Z417 u105 105),Z3703,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1116 7),(R (R Z1825 u44 44) u164 164),Z2625⟩,⟨⟨(R Z602 u5 5),Z3953,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u48 Z2022 48),Z2761⟩,⟨⟨Z768,(R Z4036 u100 100),Z768,Z768⟩,Z1491,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,Z999,Z1695,(R u57 Z2505 57)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u71 Z1152 71),(R Z1901 u69 69),Z2656⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,Z2124,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z826 65),(R Z4057 u90 90),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,Z2329,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3206 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z4097,Z872,Z872⟩,(R (R Z1586 u91 91) u127 127),Z2365⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,(R Z1745 u100 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z525 u91 91),(R Z3916 u100 100),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1216,(R u70 Z1947 70),Z2704⟩,⟨⟨(R u7 Z691 7),Z3997,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3313 u112 112) u127 127),Z88,Z88⟩,⟨Z921,Z4120,Z921,Z921⟩,Z1625,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R u1 Z376 1),Z3644,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),(R Z1794 u100 100),(R Z2591 u122 122)⟩,⟨⟨Z568,Z3936,Z568,Z568⟩,Z1286,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u71 Z729 71),(R Z4020 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),(R Z2222 u105 105),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u148 148),Z4151,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1650 1),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z428,Z3773,Z428,Z428⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2636⟩,⟨⟨Z613,Z3957,Z613,Z613⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2067 57),(R Z2776 u56 56)⟩,⟨⟨(R Z789 u112 112),Z4041,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1496,(R (R Z2301 u61 61) u173 173),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1003,Z1701,(R u121 Z2519 121)⟩,⟨⟨(R Z473 u90 90),Z3897,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1158,(R u6 Z1909 6),Z2663⟩,⟨⟨(R u6 Z648 6),Z3979,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z834 65),Z4077,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1533 u90 90),(R u48 Z2333 48),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z892 u90 90),(R Z4103 u100 100),(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R Z1610 u64 64) u160 160),(R Z2377 u112 112)⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,(R Z1055 u69 69),Z1751,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,(R u57 Z1226 57),Z1952,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1454 u61 61) u157 157),Z2201,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4126,Z937,Z937⟩,Z1629,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1095 70),Z1800,Z2607⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),Z2749⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1482,Z2265,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z4159,Z979,Z979⟩,(R u65 Z1670 65),Z2488⟩,⟨⟨Z437,Z3816,Z437,Z437⟩,(R u7 Z1130 7),Z1883,Z2644⟩,⟨⟨Z622,Z3961,Z622,Z622⟩,(R u27 Z1378 27),(R u57 Z2076 57),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,Z2311,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3445,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1022,Z1710,(R u121 Z2528 121)⟩,⟨⟨(R u27 Z480 27),Z3902,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1186 u56 56),(R u6 Z1918 6),Z2677⟩,⟨⟨(R u70 Z661 70),(R Z3983 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2156,Z2806⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,(R u27 Z1539 27),(R u48 Z2340 48),(R Z3102 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z4088,Z856,Z856⟩,(R u63 Z1549 63),Z2346⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3488,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1034,Z1725,Z2541⟩,⟨⟨Z496,(R Z3907 u90 90),Z496,Z496⟩,(R u120 Z1196 120),(R u6 Z1925 6),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z673 70),Z3990,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R (R Z2167 u105 105) u122 122),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),(R Z4110 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1617,(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3602,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1067 6),Z1768,Z2574⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3927,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1973 7),Z2729⟩,⟨⟨(R u71 Z714 71),Z4010,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2214,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨Z951,Z4134,Z951,Z951⟩,Z1637,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3697,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),(R (R Z1820 u44 44) u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z580,(R Z3948 u90 90),Z580,Z580⟩,(R u27 Z1334 27),Z2011,Z2758⟩,⟨⟨(R u48 Z755 48),(R Z4032 u90 90),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1487,Z2276,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,Z988,(R u65 Z1685 65),(R u57 Z2499 57)⟩,⟨⟨Z448,Z3824,Z448,Z448⟩,(R u71 Z1146 71),Z1892,Z2650⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,(R u27 Z1383 27),Z2086,Z2786⟩,⟨⟨(R Z814 u145 145),(R Z4053 u90 90),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1516,(R Z2326 u125 125),Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z4093,Z866,Z866⟩,Z1562,Z2361⟩,⟨⟨(R u71 Z308 71),Z3500,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1041,(R Z1742 u100 100),Z2551⟩,⟨⟨Z513,Z3913,Z513,Z513⟩,(R u120 Z1204 120),(R u70 Z1941 70),Z2700⟩,⟨⟨(R u70 Z679 70),Z3994,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1425 u90 90) u91 91),Z2181,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z4116,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1622,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,(R u6 Z1074 6),Z1784,Z2586⟩,⟨⟨Z560,Z3933,Z560,Z560⟩,Z1275,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u71 Z723 71),(R Z4016 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R Z2218 u105 105),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3353,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z972 u148 148),Z4147,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1644 1),(R u48 Z2439 48)⟩,⟨⟨Z421,Z3706,Z421,Z421⟩,(R u7 Z1118 7),Z1852,Z2629⟩,⟨⟨Z609,Z3954,Z609,Z609⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R Z2034 u56 56),Z2762⟩,⟨⟨Z771,Z4037,Z771,Z771⟩,Z1492,(R (R Z2297 u61 61) u173 173),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1000,Z1696,(R u57 Z2506 57)⟩,⟨⟨(R Z468 u90 90),Z3868,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u71 Z1153 71),(R Z1902 u69 69),Z2657⟩,⟨⟨(R u6 Z642 6),Z3974,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,Z2126,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z828 65),(R Z4058 u90 90),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u90 90),(R u48 Z2330 48),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3207 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z4099,Z875,Z875⟩,Z1587,Z2372⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),Z1746,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z526 u91 91),Z3917,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1949 70),Z2706⟩,⟨⟨(R u7 Z694 7),Z3998,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4121,Z925,Z925⟩,Z1626,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),(R Z1795 u100 100),(R Z2592 u122 122)⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),Z2745⟩,⟨⟨(R u71 Z730 71),Z4021,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),Z2252,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u148 148),Z4153,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1653 1),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z431,Z3810,Z431,Z431⟩,(R u7 Z1126 7),(R Z1876 u5 5),Z2641⟩,⟨⟨Z616,Z3958,Z616,Z616⟩,Z1375,(R u57 Z2070 57),(R Z2777 u56 56)⟩,⟨⟨(R Z791 u112 112),Z4042,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1497,(R (R Z2302 u61 61) u173 173),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3428,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1004,Z1704,(R u121 Z2522 121)⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,Z1163,(R u6 Z1912 6),Z2667⟩,⟨⟨(R u6 Z650 6),Z3980,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2796⟩,⟨⟨(R u65 Z835 65),(R Z4078 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2335,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z3231 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u90 90),(R Z4104 u100 100),(R Z895 u90 90),(R Z895 u90 90)⟩,(R (R Z1612 u64 64) u160 160),(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1752,Z2568⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R u57 (R u27 Z1229 27) 57),Z1958,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z4004,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,Z2202,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z4127,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1632,(R u63 Z2401 63)⟩,⟨⟨(R Z391 u137 137),Z3670,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1097 70),Z1803,Z2613⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u48 Z746 48),Z4026,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1483,(R (R Z2270 u100 100) u112 112),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z4160,Z980,Z980⟩,(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨Z440,Z3817,Z440,Z440⟩,(R Z1132 u151 151),Z1884,Z2645⟩,⟨⟨Z625,Z3962,Z625,Z625⟩,(R u27 Z1379 27),(R u57 Z2078 57),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z800 1),(R Z4049 u90 90),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1505,Z2317,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3446,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1025 u5 5),Z1715,(R u121 Z2529 121)⟩,⟨⟨Z481,Z3903,Z481,Z481⟩,(R Z1187 u56 56),(R u6 Z1920 6),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z664 70),(R Z3984 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2158,(R u63 Z2817 63)⟩,⟨⟨Z846,Z4083,Z846,Z846⟩,(R u63 (R u27 Z1541 27) 63),(R u48 Z2341 48),(R Z3104 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
