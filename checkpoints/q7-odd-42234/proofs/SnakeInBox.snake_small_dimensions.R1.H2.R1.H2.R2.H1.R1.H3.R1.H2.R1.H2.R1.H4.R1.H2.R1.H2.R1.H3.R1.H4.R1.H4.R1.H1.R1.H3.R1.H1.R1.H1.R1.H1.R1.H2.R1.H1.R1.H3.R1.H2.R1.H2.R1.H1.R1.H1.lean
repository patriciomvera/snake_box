import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811091) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 16980091061) (lf 53332555817045)) (node (node (lf 253959) (lf 3195157) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 9371954918371161129118)) (node (node (lf 17044108140563) (lf 3309923) (lf 17044108140563) (lf 17044108140563)) (lf 11879702701) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 589831) (lf 10537361557) (lf 10537361557)) (lf 1405154423310975000) (lf 981902380672499858) (lf 68726792429645))) (node (node (node (lf 1597587) (lf 8389492828) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 12080185396) (lf 99517413499043) (lf 99517413499043)) (lf 2089151) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 136354743648356) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 18143619768329) (lf 1089543) (lf 18143619768329) (lf 18143619768329)) (lf 12148170915) (lf 8707854109071898132676) (lf 131407143526599)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 51682885550102) (lf 16980484301))) (node (node (node (lf 581639) (lf 69826371108926) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 125356808634426) (lf 11342766243) (lf 11342766243)) (lf 12685090993) (lf 53332690001999)) (node (node (lf 3422740499) (lf 3211577) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 1035945575865442438) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 688133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 16040730831) (lf 136904835899561)) (node (node (lf 53328528793625) (lf 688145) (lf 53328528793625) (lf 53328528793625)) (lf 270248416591036442) (lf 123709622509721) (lf 17114718443))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 216195324652584968) (lf 14362001492) (lf 216195324652584968) (lf 216195324652584968)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 46731190509587) (lf 3227975) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 113813212455107) (lf 1876069)) (node (node (lf 120409073901723) (lf 16912449541) (lf 120409073901723) (lf 120409073901723)) (lf 12416606375) (lf 1008921229322190992) (lf 130307900334283)) (node (node (lf 3422855203) (lf 16912449553) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 423388398255423514) (lf 16040960233)))) (node (node (node (node (lf 548871) (lf 1859795) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 11274879016) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 68725718605909)) (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 53332690051153)) (node (node (lf 10256777031044682629126) (lf 3309933) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11879686313) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 14362001415) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 51132995510293) (lf 15906726117))) (node (node (node (lf 73733) (lf 139104127525053) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 252215324504653832) (lf 1089553) (lf 252215324504653832) (lf 252215324504653832)) (lf 1466515) (lf 6376005711) (lf 1071984270166999206)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 16711622809) (lf 122610110881991) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 17114579134) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 138550948364346) (lf 15503532199) (lf 15503532199)) (lf 104466222612656) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3178813) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 43985364631620) (lf 7181459491)) (node (node (lf 50031738707987) (lf 14630469637) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 14966972615) (lf 61030211084387)) (node (node (lf 123705863954589) (lf 14630469649) (lf 123705863954589) (lf 123705863954589)) (lf 105015911276699) (lf 123159866687640) (lf 16040911055))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 15435874388) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 140202833862863)) (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 1286173) (lf 139271) (lf 1286173) (lf 1286173)) (lf 12013854871) (lf 5704933443) (lf 129207851638955)) (node (node (lf 6644097059) (lf 92369177608216) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 121510733439131) (lf 16040927409)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 53332555767885)) (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 125359358771296) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 53332622934048)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 14832738507) (lf 60480052543558)) (node (node (lf 14832607389) (lf 15033171975) (lf 14832607389) (lf 14832607389)) (lf 2039993) (lf 414377900465750036) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 139104060407996) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 136351522422836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325167) (lf 9298167940976811278492)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 138554169589866) (lf 7315234859) (lf 7315234859)) (lf 98531217821735768159698950) (lf 1013431976714698912)) (node (node (lf 119307280507029) (lf 11274616837) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579237) (lf 7449731147) (lf 15638257893)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 118211661586583) (lf 61030076833839))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 14630469704) (lf 15503581351) (lf 15503581351)) (lf 103366442483872) (lf 69825364451359)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 43985364615176) (lf 15369789635)) (node (node (lf 87421711769747) (lf 15301640197) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 1712209) (lf 59930565173291)) (node (node (lf 10805813401) (lf 15301640209) (lf 10805813401) (lf 10805813401)) (lf 855787295844221082) (lf 52233044189259) (lf 140203773485287))) (node (node (node (lf 1679493) (lf 3326221) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 17046683732) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 122610245099679)) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226795) (lf 129207314800843) (lf 486444291670442020)) (node (node (lf 6241361947) (lf 10200743943) (lf 6241361947) (lf 6241361947)) (lf 101167016493206) (lf 5839151123) (lf 1062978719843958954)) (node (node (lf 11208532131) (lf 10201235480) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 120410684874907) (lf 15906513073)))) (node (node (node (node (lf 1204359) (lf 136904768684216) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 136350717116456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819325087) (lf 68725987057693)) (node (node (lf 1695879) (lf 3211553) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 138553498501216) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878448541828) (lf 123710025212113)) (node (node (lf 14429708439) (lf 3187075) (lf 14429708439) (lf 14429708439)) (lf 3959840803) (lf 15906513101) (lf 495452590436827174)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 52232641372183) (lf 139104127639725))) (node (node (node (lf 1105927) (lf 69826438225983) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 12482936890) (lf 56627600613411) (lf 56627600613411)) (lf 12819341473) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 139654889193596) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 12482723845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 4058707078566841499718) (lf 15638257833)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 972895731106496662) (lf 69826438291503))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 15704342600) (lf 22542605918217) (lf 22542605918217)) (lf 5570601027) (lf 105785658228184424664121374)) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 58829979607107) (lf 15504007331)) (node (node (lf 120407060603027) (lf 15704342533) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 12396644407632502292496) (lf 495455339820105770)) (node (node (lf 8264866511433774596240) (lf 15704342545) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 423388948615282762) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 3260687) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 126458199326806) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 1679437) (lf 128108474425509)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 14430134467) (lf 59930565189709)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 999920078253801626) (lf 1071986469257216176))))) (node (node (node (node (node (lf 286725) (lf 811059) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091053) (lf 53332555817037)) (node (node (lf 385031) (lf 3227925) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 123159932829786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 9371954918370892693662)) (node (node (lf 47830433718291) (lf 3178861) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 1105992) (lf 12684861595) (lf 12684861595)) (lf 1405189058262794264) (lf 51132995625029) (lf 68726792429613))) (node (node (node (lf 1597603) (lf 8389492796) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 12080283700) (lf 125906229436579) (lf 125906229436579)) (lf 17114325167) (lf 139103322218715)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 123709890961617)) (node (node (lf 18143619751945) (lf 1106053) (lf 18143619751945) (lf 18143619751945)) (lf 12148170899) (lf 1695823) (lf 127008828350631)) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 423386199232135190) (lf 16980484269))) (node (node (node (lf 1122439) (lf 140203773386943) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 126456320278586) (lf 127004935774371) (lf 127004935774371)) (lf 12685090977) (lf 69825498701911)) (node (node (lf 5570224147) (lf 3227961) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 44535120453701) (lf 6913024067)) (node (node (lf 1269787) (lf 1089620) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 13893198023) (lf 16712016041)) (node (node (lf 53328528777241) (lf 1187924) (lf 53328528777241) (lf 53328528777241)) (lf 279255615845777434) (lf 136903762043033) (lf 16040943823))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 252224121671548936) (lf 14630469716) (lf 252224121671548936) (lf 252224121671548936)) (lf 3615931174303144902723) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 12819308711) (lf 1728595) (lf 130307900334251)) (node (node (lf 6644080675) (lf 16912621692) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 122610379350227) (lf 16040960209)))) (node (node (node (node (lf 286739) (lf 1859763) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 11274977320) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 51133398294557)) (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 136354072559706) (lf 58827831861283) (lf 58827831861283)) (lf 55531042086981) (lf 53332689952801)) (node (node (lf 10268893331) (lf 3342701) (lf 10268893331) (lf 10268893331)) (lf 11879686313) (lf 7315628109) (lf 1892455)) (node (node (lf 14832378013) (lf 14362402902) (lf 14832378013) (lf 14832378013)) (lf 16711622837) (lf 50583239802948) (lf 16980484331))) (node (node (node (lf 172037) (lf 16980476124) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 139103322218701)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 1013431976714764496)) (node (node (lf 252219172996694024) (lf 1187973) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824099) (lf 7449747535) (lf 1044962122311188646)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 122610110881943) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 140203706269886) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 139650460008506) (lf 11745419427) (lf 11745419427)) (lf 104466222612640) (lf 69825364451415)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 360328107062231048) (lf 106993846205060452603936802)) (node (node (lf 10404224882845128286226) (lf 14630821978) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 16040714439) (lf 61030211084363)) (node (node (lf 10805829785) (lf 14630920282) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 136354006220952) (lf 16040911023))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 15704342612) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 140202833862815)) (node (node (lf 46732801187861) (lf 3260747) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 129207314784459) (lf 59380406698052)) (node (node (lf 2214830107) (lf 1187847) (lf 2214830107) (lf 2214830107)) (lf 12819161239) (lf 5704933395) (lf 1071986469458690250)) (node (node (lf 3422904355) (lf 98966247473176) (lf 3422904355) (lf 3422904355)) (lf 11658900734477227884572) (lf 121510733373595) (lf 16040730801)))) (node (node (node (node (lf 1204357) (lf 16712007896) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 1432179320012783646) (lf 68725987057749)) (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 112163408068740) (lf 53332622835744)) (node (node (lf 14429659287) (lf 3309935) (lf 14429659287) (lf 14429659287)) (lf 3959857203) (lf 15906480331) (lf 60480052543526)) (node (node (lf 8117414157133615939732) (lf 15033491552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 50583239688212) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 139104060407996) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325151) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 1013431976446263456)) (node (node (lf 119307817394327) (lf 11275378728) (lf 119307817394327) (lf 119307817394327)) (lf 31339638579221) (lf 6375989319) (lf 136904835916005)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 122609976533143) (lf 69826438324303))) (node (node (node (lf 684626317392527492) (lf 3195139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 15033172040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 69825364418639)) (node (node (lf 14161207443) (lf 3309887) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 1663051) (lf 15369789603)) (node (node (lf 102815008792731) (lf 15301910628) (lf 102815008792731) (lf 102815008792731)) (lf 6936804533563976614036) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 123705863938201) (lf 15302008932) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 52233044189211) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 119861129461846) (lf 101716705222821) (lf 101716705222821)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 129207314768067) (lf 59380406452260)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 104465954029718) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 999920078253867210) (lf 15638077617)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 17114325179) (lf 68725718556749)) (node (node (lf 1433759) (lf 3244321) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 139653010145376) (lf 129205167038635) (lf 129205167038635)) (lf 125358017388676) (lf 123710025212065)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840787) (lf 14832738501) (lf 131407277777123)) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 51682885648454) (lf 16980484325))) (node (node (node (lf 73735) (lf 8523726942) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 117660227125306) (lf 56628003282983) (lf 56628003282983)) (lf 12819308721) (lf 53332690034767)) (node (node (lf 3422724115) (lf 3244337) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 963883583311200390) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 14027448523) (lf 136904835915945)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 999917878962077846) (lf 13503516619794991923246))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 16643981384) (lf 31338833174537) (lf 31338833174537)) (lf 6644342851) (lf 123710025195735)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 12175256455500821782594) (lf 15772442819)) (node (node (lf 120409073885339) (lf 15704563818) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 14027448525) (lf 495455339819909162)) (node (node (lf 1335331) (lf 15704662122) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 423388948615282714) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 128657222615126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734143692867) (lf 9371954918371161194702)) (node (node (lf 702645114753925252) (lf 3277151) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715651750) (lf 5167996997) (lf 130307766132933)) (node (node (lf 6241361941) (lf 12080701492) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 14430134419) (lf 59930565189677)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 990912328639266970) (lf 130857723101360))))) (node (node (node (node (node (lf 155655) (lf 679987) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 16980091037) (lf 68725987057755)) (node (node (lf 647175) (lf 3277077) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3195245) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 688135) (lf 14832345243) (lf 14832345243)) (lf 1515701) (lf 51132995624981) (lf 13429720636300764741676))) (node (node (node (lf 873787397950718084) (lf 8389361724) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 17114325151) (lf 123709890977949)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 123709890961569)) (node (node (lf 2066179465188917542920) (lf 139269) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 1532083) (lf 5436465227) (lf 131407143297191)) (node (node (lf 6375596055) (lf 16912449543) (lf 6375596055) (lf 6375596055)) (lf 12416524441) (lf 119311441748167) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 17114710238) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 128655343566906) (lf 11745435815) (lf 11745435815)) (lf 12685025441) (lf 69825498701903)) (node (node (lf 5570256915) (lf 3277113) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 44535120453641) (lf 6913024035)) (node (node (lf 50031738724379) (lf 14362001413) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 14966972619) (lf 1117020816129425576)) (node (node (lf 10625473221738958618640) (lf 14362001425) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399648923) (lf 136904298930329) (lf 16040943791))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589128) (lf 15033172052) (lf 252227970163589128) (lf 252227970163589128)) (lf 13356277955) (lf 140202833862871)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 129206509478091) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 17046683653) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416508055) (lf 5839167571) (lf 130307900137643)) (node (node (lf 2886000675) (lf 17046683665) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 122610379350219) (lf 16040960177)))) (node (node (node (node (lf 548883) (lf 1728691) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 68725718605901)) (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 138553095848026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 53332622934096)) (node (node (lf 118207768879251) (lf 3162479) (lf 118207768879251) (lf 118207768879251)) (lf 1450157) (lf 14027432139) (lf 61029808365639)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 1515689) (lf 50583239802900) (lf 15906726093))) (node (node (node (lf 303109) (lf 16980476092) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 126455917625396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 8302034753247350751392)) (node (node (lf 252219172996677640) (lf 10200743941) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550824083) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 119311441649815) (lf 69826438324327))) (node (node (node (lf 79790579942186610048679940) (lf 140203706269886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 688200) (lf 127005338427555) (lf 127005338427555)) (lf 104466222547104) (lf 52232909938719)) (node (node (lf 12013707411) (lf 3162431) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 40136872591368) (lf 15504023779)) (node (node (lf 10404368998033204142098) (lf 15033171973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 16040845519) (lf 61030211084331)) (node (node (lf 123705863954585) (lf 15033171985) (lf 123705863954585) (lf 123705863954585)) (lf 102816351084699) (lf 136354476007576) (lf 17114718415))) (node (node (node (lf 1286277) (lf 3260685) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 16643981396) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 120410416439491) (lf 59380406698020)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 104465954128038) (lf 6107619411) (lf 1071986469458690218)) (node (node (lf 6644129827) (lf 102264782405656) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 122610245066907) (lf 15906709713)))) (node (node (node (node (lf 1335429) (lf 16712007864) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 126455112319016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564859) (lf 53332555767837)) (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878448541828) (lf 53332488618016)) (node (node (lf 10671546515) (lf 3342703) (lf 10671546515) (lf 10671546515)) (lf 3557187619) (lf 14027432133) (lf 56631426072614)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 1761367) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 139104060407996) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 139650057355316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 1135030266232406172)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 1013430876934635680)) (node (node (lf 119307280507017) (lf 12080021509) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834789) (lf 7449731143) (lf 128108608659625)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 999917878962176198) (lf 69826438324271))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 15301640264) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 58829979623499) (lf 15772475619)) (node (node (lf 120407194837147) (lf 15435874309) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 15100813469) (lf 15435874321) (lf 15100813469) (lf 15100813469)) (lf 846779546229620890) (lf 51133398278171) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 123159664394326) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 981897982156300482) (lf 130307766132963)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 104465551376534) (lf 6107586579) (lf 1941613)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 8191345281055680184474) (lf 130857723298000)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 1564847) (lf 68725718556701)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 123710025179345)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 1482931) (lf 15906480325) (lf 128108608643271)) (node (node (lf 2080595991) (lf 15704342535) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 51682885648406) (lf 15906676941))) (node (node (node (lf 188423) (lf 8523726910) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 119859250413626) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819308705) (lf 69825498701915)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 589829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286613) (lf 14027448519) (lf 16712016101)) (node (node (lf 8191210140627843104918) (lf 589841) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 999917328870719638) (lf 13503584176538449985582))) (node (node (node (lf 237573) (lf 3293443) (lf 237573) (lf 237573)) (node (lf 2066251531580122365960) (lf 16912449608) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5033746499) (lf 123710025195727)) (node (node (lf 29138736029715) (lf 3162439) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 102815008776339) (lf 16643981317) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 15101206735) (lf 486447590205374506)) (node (node (lf 2617548835) (lf 16643981329) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 423388948615217178) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 8265145767599913156766)) (node (node (lf 810733704834072708) (lf 3318163) (lf 810733704834072708) (lf 810733704834072708)) (lf 1450033) (lf 6241755211) (lf 130307766132901)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 14698569923) (lf 68726792478797)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (lf 12685058221) (lf 999919527894007962) (lf 130857454665904))))) (node (node (node (node (node (lf 286727) (lf 6577340466) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 51133398294605)) (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 1843297)) (node (node (lf 10256524826167014998022) (lf 3244397) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450159) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 10805813397) (lf 1106004) (lf 10805813397) (lf 10805813397)) (lf 12416622761) (lf 46734814781461) (lf 13429788191944845393964))) (node (node (node (lf 1089541) (lf 68726725247036) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 123709890896033)) (node (node (lf 252219172996694036) (lf 1187845) (lf 252219172996694036) (lf 252219172996694036)) (lf 1466531) (lf 5436465223) (lf 1071984270166999238)) (node (node (lf 6375858207) (lf 16912539772) (lf 6375858207) (lf 6375858207)) (lf 16711622825) (lf 119311441748119) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 17114710206) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 855787295642878112) (lf 69825498701855)) (node (node (lf 3025491222364862709779) (lf 3309881) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906250925) (lf 44535120437257) (lf 7181459523)) (node (node (lf 50031738740763) (lf 14362386518) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 16040714443) (lf 1925227)) (node (node (lf 10625756950164884652048) (lf 14362484822) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399583387) (lf 136354476007638) (lf 17114718439))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 252227970163572744) (lf 15301640276) (lf 252227970163572744) (lf 252227970163572744)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 17046741118) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819259543) (lf 6107603027) (lf 131407411962059)) (node (node (lf 3422871587) (lf 17046839422) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 122610379350171) (lf 16040927441)))) (node (node (node (node (lf 548899) (lf 15168323762) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 139652607492186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 436900847076114464)) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (lf 1450153) (lf 13758980293) (lf 56631493189671)) (node (node (lf 14832345237) (lf 14630838362) (lf 14832345237) (lf 14832345237)) (lf 1515673) (lf 46734747664404) (lf 15906726061))) (node (node (node (lf 565253) (lf 16980345020) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 128654940913716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 1008927827197264028)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 136355146301546) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 1013431976714764448)) (node (node (lf 88520954929301) (lf 10201636888) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 122609976631447) (lf 61030076833871))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 14362001480) (lf 15503515811) (lf 15503515811)) (lf 104465954111648) (lf 69825364451407)) (node (node (lf 14161191059) (lf 3244351) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486564) (lf 43985364631560) (lf 15772459235)) (node (node (lf 10404369013426501156891) (lf 15033475168) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 15100813471) (lf 15033573472) (lf 15100813471) (lf 15100813471)) (lf 855787295844221098) (lf 1794139) (lf 17114718383))) (node (node (node (lf 1417349) (lf 3293453) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 16912449620) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 140202699612375)) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 129206509461699) (lf 55531914428452)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 104465954128022) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 3615787041520735256611) (lf 10201137176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107373) (lf 122610245001371) (lf 15906709681)))) (node (node (node (node (lf 1597573) (lf 16711876792) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325103) (lf 68725987057741)) (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (lf 125357547602052) (lf 123710025212121)) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (lf 3557187603) (lf 14832771277) (lf 60480052314150)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 52232641470535) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 12482838586) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 1826911)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 139654620758136) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 7449862223) (lf 16712016103)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 999917878962176150) (lf 69826438291535))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 15435874376) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 105784551419033653416149022)) (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 58829979639883) (lf 15504007363)) (node (node (lf 102814874558611) (lf 15436128358) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 12396576851988690042896) (lf 495455339820105802)) (node (node (lf 15100813465) (lf 15436226662) (lf 15100813465) (lf 15100813465)) (lf 855786745484361882) (lf 52232909905947) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 125358687682646) (lf 128105521160357) (lf 128105521160357)) (lf 8338874188302428700867) (lf 140202699579599)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 14698602707) (lf 68726792478821)) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 999920078253867162) (lf 130857723297968)))) (node (node (node (node (lf 1335443) (lf 68726792364093) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 1564831) (lf 105180088500219139439820828)) (node (node (lf 1695919) (lf 3293473) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 1105925) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 15906611405) (lf 128108608413863)) (node (node (lf 4228112411) (lf 15704580202) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 47834259308566) (lf 15906676909))) (node (node (node (lf 319495) (lf 8523595838) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 123157785346106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819243169) (lf 53332690034719)) (node (node (lf 1812127763) (lf 3178809) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 1035945575395639430) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 1089608) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 14966989007) (lf 15638241449)) (node (node (lf 1318945) (lf 1187912) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 136904298930391) (lf 16040943847))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 17046683720) (lf 252227970163589156) (lf 252227970163589156)) (lf 5570617411) (lf 140202833862875)) (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 12175328519692063703115) (lf 8634112179769926238370)) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (lf 12819308723) (lf 15101206733) (lf 495454789460115498)) (node (node (lf 2885984291) (lf 16644186232) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 414381199000682522) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412128323) (lf 9371954918371161194654)) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (lf 1369121227842879504) (lf 7315497035) (lf 128108474179749)) (node (node (lf 10805813403) (lf 12483354682) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 14698569875) (lf 68726792478765)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 12685058205) (lf 1810525) (lf 129757943038128))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9241414b53880a2d4a611c5190a2a1c02610c5770c65307e3e5824d0e5130761c6836c97032e0460cc62b0f4a20aa5c0cb811831306e0ea862d0d5d3066415882d0c5a2d4a5f6c4b917d9305e28d8492982b15e425b87270b7a1f2c3e481190141304e52985bf149d30463e587fc981f02bc05989c7139e16fc3594c0d808a01242de898a980f300c3d287a7180d302e36687049813300c3d187a1180f2ba403c8c05880a20ba601c82b105a100c5744c0186f22ffe025812c97fb15dc2fe85f30b7a0344314816495d318a45744bfb884221225fcc3a503ae04fa5fbc40106ad2ea60c5851f17512fd6187844897e709041b84bf1901a0dba5f7c31d06b12fb63e4872697d71dd43804be9849e0dc25f3c9590eee25425f2c2c900f12ebe1cb881687470e8c40b4b91846e0dc25adc37710292ce62e1881896631f044224b2996b6255202ec0ff1652257402e837f06fa24c449a8b6516722cc25adcb4b12a12ce65a88b65049210345d744cb811a104c43c891111a10176265810501fe01744b2842116ca24d4016802b00520d1c1a5812d06220f640df836f06ea0e3411b893104ba0bf4226405d805a00ac014812d00ba2ce449a405d80ba24940168029123a0c745b28385081a0dc441f883d173208dc32981c7112e21444398b5b011a255416c824917212f8e3d1840710592f86253871096c31b3c40744cb81fe2ca44ae84cb06fa00b40158b3996720d1c49c8311171e10541c68375126208dc5b044cb9652257407f893516ca10844b2831d070a0dc420684cb06fe24c41248baf92aa20f45a587ad12a22564114873f0d9e1e2438144cb81fe24d44a28b6508422594206805d124a00ac0148001123a20fc09681a5099604240e388871232225a5b1c529175d2d6e18e8b5b081a0dd41b78237070e2d8a5efc39916f12eae1cc8b5c96ff00bc0158b7e96eb0c7c1f683548d170e641878446899700bc01486370d1618f44a485770b7a1274265487d91fe2186046886110f92ca65ba8b2917552f762068b9897b70f7c1de4bab81fe2eac49a8391171e2f6659c8938975703fc1c88029005a2c8411b8bab04c624c25eac80b0ed92eb60b185fc973715dc5d64b7581fe2f541bb881516ea24d41bc8b9a96eb0ddc40a811d0e861cdc5ba4bd5928a2f5459a4bd7900a163a5eac5bf129a2504017802b0b2600b401585ff0c26258441783d908020d2c49a4bd388ca12f2391c723101d2f463db883a979f18dc41f4bcd8f3a01e25e5c401105d2f263c487f8978f1e743ff4bc5882a0f425e1c7a117512f062108b6496530ddc5944b9d8d721c42594c81516522e725dfc4a7177b1ae438a4bbb971a2502594c02f00522ca25c7c415171d2ee61248728976f0c9421583d0976b152c3fe44cb899624f25aac84716aa21225d9c2f501412ec63228693175f14ac41d4bad8cb616da5d5c74310292ea63d180788e331eb438c488f9232223a5d3c83f0a6e20f25d2c66510912e8e18f83d0974302340a68875173f246c4484b9d8e6e25525cdc74312612e66321883e972f103441f4b958b3614d441d4b93871a2de25c8c25d12612e3e192836e971b00bc0158b88971719a457d4b898aca163a5c3c31d07160dba5c2c66d09e217f25c1c3f3064a0f425c0c7a700f12dfe309859296fb0e9c40a4b7b8f8e211a5bcc30f089d2dde5b6894096eb0e4448f8027063a2c845b282f504a6007c0f88b7386aa0d641ff80fa96e30e2c40b4b6f86260d1a5b6c02f00562c9a5b5c5bf102d2da620d8acc96cf18f441f4b65863a0e141b74b6392622d86016802904c52d7e33885bc96b7249448e883f107a14dc5ad4b5d861e11425adc7b901192d661d3830f05052d5e3e3884496ab19e43e780a096a7100c03c4b51863a0e1c1b84b4f874220625a6c79b10592d2e35c802f005a1bba5a4c60510492d1e2528710968b1ae43774b43923e009c5a0c329064e009259fc91711512cf61c8881496770c444034b3986262cde016802b068d2cd61c8881696671e444164b3188422592597c4ab0b3614dc3884b2d873a2052470c91711c12cae3608806965324f425384cc8c9315b432484ab0b352c8e1c28b22964f159c2c74b258f8e1ff2591c40108a12c8618e838b06e12c7e39b8812963b100441648b3922222ca58dc31307be0d0a58cc4890ddd2c5e35c86ec962b159c4034b038a222c0a589c45709f6136c24788e51232235a588c7050e0614743cf8078961f1c14381851d09252c2e2a58b0a961b1aec3bb875696170be40504b098db20092583c6bb0ebd2c1614e83d69607144c41543c5901a0f142fb4b01885e10b40504aff8b16127423c847695fb1b4c4074afb8f9a211257cc9f701d228a2563cac700212bde06d858c95eb058c2fb4af38912162a578c78b0ed52bbe33a867301412bb636a880e95d7214c0084ad58022084c56a4ae98c4e01e2573c32b065a0092572c76d0ee60b3428980788faf1f643eb80a095c721d4570c06510aa21a256fc84f00212b7636d84f30ee12b6e36d86dd00492b660758ad780222b56032884f1232219a569c873123223ba568c71515252b3e3cc879700f12b3618f83ed07a12b2e2448a52959313b423b4ac7811a214c48d8874958b21d40464ac388d6119c3b54ac18af215ec0124abf822616e255ec2490e552aee0b2801300f1) (q (ReplayFast.packedGroup 6 0x840688c828ed31da41eb4d1b811e019c68a4d19871a11425a0c92b12de2d0268bc08f00ce0c9468ac32902c9344e2bb85bd022e0c941938bfd09e60092688c7751a1f1eac3b64c5f925625bc62f880e9a1b0e94223416d827202cc057806700d605b4359862e9a1708441a34d09816602c43d587ad0ff61e2c4ed4d07816202bc2068ce8999f02cc05887ab0ff6333c3c58d0593ae1eb44ed424384861ca2681c04b099934062b68c3689eb024c035802303e613d43b84cff8f3602cc058873d0ffd18c631e883a82db272c033806b0bfe18c40b689c70b82270c31989bf135e159c57989d30ace31a63cd882d187e31a2645caf313a52e762538b9c8b03007c011858098730e2c39e881482db272c09c816d0c96279c422845d137d21de43b808c9123129c2cf445d8f561f1c66e8c8a82db272c2b6896b014617fc61c89e70bb2176c41d883f0b36167417285350346117405f808d10ea246c44888e7138632342c5816d09f6052c26e83b90ea6201a67ec7310e0133ee07f81369873272c2b68139187226fa65dc6c9100d18c64e5806700d632ec3184cf9811a21e4488888d020d30e642287c7187132ee65d8ced13cd32ee4e7863d197533de39f89b299eb023443c8911113a0712679c56d0b3932ee05980b1015e20ec41f87ab081a32ec3fd4cf1863a203a677c7ad107533b609c8bfa99d700840b18c8299d30e442274ce787be2092672c42b108d338e4ed87c10ff533862268cdf87b2209266ec7c70f82275c36089da99b702c40578cd9972e113a66bc775104133563ba87fa99a710544dd4867815e02b40898397027d214636087108d2f0c941e745e384222c5a09cc06b00ce04e42f186650cde18ba2f1c5e3138618dc4f38697139e21443c580b3016232621d1c5c3074521464ed89e70bfe25ac49380a3107620fc3d582e50f661eb44eb869103320234439885110ce334439889d3137e1aec62e8489163230ac2c982b702e60192668c0b301621ff2667c0b301621cdc3fe4ccd8912332e3fd8cc98eea1baa591c0e9068d1c6e10883428d2f04e432d89cb1386159c34b871b136e17fc5918c3f135d2c8e05780ad15ff044c1c7813e8e37178c05880af1645178e09c806b00ce18d432d86328273024c04785e302721a0a2f1c08f012604e433e85e51386271c2f1871b064e202c31b85ff12de24ac19480250aca2bfc2cd4cc580d224ac0fa822c8e37178c38d8cc4998f0e4405880af186533164eb89c3138e18dc592ccc3137d1c6e4078b250e36312a661c565186d2c264b7892b0dae2c2209cc6970271330618e8cb38d9a203a09cc9c3138e32cc2ff8139135e02c40578c8d01d226dc1c2845107b2100441289e2997f32340748bc1136d32f605880af06ee30ca65dc829089904e605780ad027132de108834a996b08445a24cb3938618dc07f8cb9138d178e4e386370bfe024c047806b00ce178c31986850c5e32cc34b8cb5196e03fc4e18cb98aca167265bc9c3015e02b465b89af027332e409c4cb79386203465b882d191a036c07489b706b601a449583870f3608ba65bc0b1015e114265ac5e300d6019c31786970c66023c0498685196620344e189c70c6e17fc4148cb7196a26bc65d836f108e02444b78c41136e0dd41c387c704a532ee047896f01a6046a65ac9c3138e159405780ad197632d409c80ff0b3932ee4e380af015a32e41c481409973036c6464cb7816602c442187fa996b019c49580cf01f932ce011801f0bc601ac033862f0cca1602658c0b301621f043c587fa995f1eac3fc4cad87b20d0a655c5ff0d6132a645489db0d76329e4df8b19138532962b2858a99471eac41d4ca1894e276c35d859b0e2218dc3d58844986b30d43764c9f872a0dc264ecb19137d326e2ff8c64993320ec64bc7ab0ff5325635d8c938eee1bb2648cc2b137d323e309882087430e8440a4c8d8aca1632645cbe113ad3226127872e990f093c3954c858c4620ba641c4f70bf91b7e36f880e99031aec3764c7f8f5a1c4263ec643107531ee1c589b698c30e2c6304c79894e1c5263bc0b1015a092413d4c758f5a1c4a639c38508a131c624386ea98df15bc56f4c6d8eee209a634c401136d31963ba882a915322a44d9821118d23192635c777104531a61c289b698cb22a44d98211136e08144ed8c6513c61ddc41183d918c1319e2b4856b15ad319645489b3042226dc102840118c1318e06d8bee98c30c741aa4c5f86420c8c0124c5d8d761de424586ea98b71cdc40a4c35816602c461a4c5992d6249c05180df01ce2b5a23ac4f708ea203a62bc3d906a931564df8489138531363d5872695d710341ba48539236214a42ac85509062baa571cae3011922a61028c4d13ae02c40568739049209fa42cc08d10ee2164454823c98a71d7c3ac84ff09b531460728344989f03a45c44c4d93b61aec10280b1015a0e3413d82370e261eac3d689e7189710844234c4981fe16f2592c0b301622c92623c86700c930f631b863d1879311620a84469887106c2264c418aca30fe074858c987b17cc4e54adf90a22b7a61dc40d07b2113261cc9d7186f129c2cd4c358eea1ffa619c421089d30c60748344985f1aec616c777185712243754b858aee2e12614c08d0f7621ec47e891291cb2464472449988ce143c24c4bc78abe2f1a613c38d184b) (ReplayFast.packedGroup 6 0xfcc4164d69893a16826b3c1f3046535960fd81f9079d358e40586cf0da60a9c1e74d618c0a20826afc2ef07ad2b4e2ab8ad30119357615183ce9ab718dc41d4d5987b2355e10283429aab15dc4074d4f835205fc0ec4d4d9a9a1c425fec3d910452b0625985b48faf353c530838d064a0db411b824914d22e3c08c89871386091405087d714e2250c1208ac117fa1c4c35c86c114ce2d845354bfd930e0e34192836d171e045c4a182411582092453487ad17fa29aa3ebc987138619dc3eb4d53837221223ebc84d0f561f5c38986c114d535462b68a629a9f0e34192836d049229a411b8b8f01fe293425387151a9b20042cf4d4b846e03fc1b94ae587ae0f3c0c18ae4979b1e7c5e648dd923223726a4c24906d9351e12783749a8b17cc1668183160601e269fc4a70b412c2630c8b091049321e36c8c869a7712ec29e854b0ff134e617982a69a5718ac3168078981b107c087836e961f2c3c5aac0370e092c0628c85608b531ae4615436386c616a40228047164225ea577c743074116a669e8cc716aa10c46638d3d0b510d8e69e8cc70b2a0d8c33785771092211460687cf0b5310cc0504363865e16a469583631602006c00e8923132e1cf43cd8815102620ac41685bf0322305c57783f90c5e34d428b822d04e61ffa580cd3d198e2d542d48d2b06c634f46638b011a722bbc2e1882f105a17fc3cd8a8514ce27e4697c567187d16a669e8cc70f8e2d5c58f8737108e19e42d4872d1767011c5d94d2b8f161f04697882c9a47159c2c543639a7a331c1b18d23085b1f3c21688469a47348c69d8d2a9a7b19dc57d4d3b9a2e34ea1b1cd3915de20b43c58cc71a7a1f1c5ab8737108e16a440a83630e5934f668b8d431a7e212457d8d23086634f26a1c7cf1a8310c44234d3f8cf219dc68b8d231a7b028469dc98f162a261a69ccaef105a1e6c41785ff198e204c3f08845108e19bc33b8679086202844c1898f132e261c69bc56715e52bbe69787cf0f9a1f04663859515de34dc33785770c4e212460680a1036606dc2fe85bd08da13da69bc40315de20a42ff8d331a5e1f3c3e6832f198e2fec33c80a10036248c4c1898f045a2d4c28d89870ace34d457989969a6b1cf43844aef998e34bc3e687cf1a4620ac166879b0f421f8440985c315de19bc2bb88490bee06cc0c18aba9a671d0c5be4d258aee17da691c3110626348a577caef0f821f1c6928a9d150a2a7c698c6c1162934be6638847108a19dc33c84230806101421b80a112462f0c03c882b1a5b145c3fd4d239a4634ac022804708e934ae0508b011a55348e4bf8d229a5719e44244d2590561f8440a83770eea1f1c3e08d1718560f6461889ee95df2bbc6924d2993460282693c1b70b7934963e787cd14c2261c691c0a11a4319e4219884895df1f1c3e08a671a2e1f3c3e68987128620ac3d08bc307f6060c51c831315de298c68ec56d100d2bbe57784738bee17e423984f69a2f1ae435d8aa69a2708443764873923221ca67fc313100d336e23384f6995300cc0c68bc2994318e42cd490d92322432592c3690bfe2c92641c31306852c964e989c30aca162c24489be88eb10ac1ba41eb83d611d46588c8288eb05b40f589c306d2188c4e7847513ae279c3218b24990707ac4e18cff13a60da42b2847513ae32844df4c558e7a204a607c7ad18f92f263bb8820855f0e4466d41eb93c60da423a8139016602bc033806b0bfe270c31a86b30b8a26bc4df89d70aca2bcc4e980b301621cf43ff87fd0eea1e243d589db0d82162c2c688270eb2201c242847b03d60abc62c4b41864a0dd256dc0b301621efc5e4447586d204e423a816d0e6e1654048806912de024c3df86d50e4e12ec011857d09e61dcc2fe82a5079a203a390c7d1108916662cc84ce8e3b0c944074475967a1ccc65489d286d305b409c89c70aee11d44ef871d0b7a2b6c40783690e42275c39b872a8e4305b439089c70aee2b6c407896f02721c74047892b1a26276c3608b410e4211d467f89de95b7271c09c816d0e3a1adc56d8c0f0da22d0256dc13902da271c2bb871d0b7a24ac4b7811715b5303e2bb85bd0d6e024c0358c831a3a2d064e98c5511521bba38ec9c70e4225bc0498b4108e21c725a0c16d138e15dc09c8b41101d1c7638e84bc9683345c5a0846d0bf91c8623a89df0272347c3438c0e88eb271c390847513ce278c05980b1015e17fc668c821104a1dd41ec87fb0f5620f4206844c98d302cc05887750ff61ffc3df873113b61ddc4e94b0982ea1a42573c35b136d1c760b6857702720244034892b12de024c03584b70e3a203c5738d1b0bfa13dc3c587bf0eda07fc152472182da271c2bb8139161216f463484b71682203c38ec71d0e423342634c16d0aee04e44b78093097a11c4236880f1a2e17f2584c9c708ea045c08989af1a42127458489d71386279c2ff8d090e22200435c8c6913a52c260b68577161212dc5a0880e9a43271c089816d0c4620442bb8139185f17342da4bfd95b6203a23ac16d0aee04e4047809300d630bc6588b57109221144eb87ab19ba1c4424e85bd08560d9c23a8bfc989312746244c2f93c605b42bb8139012601ac4e18849108a1eac3e38cdd0f8226fc4eb89db185e274c388849d0b7a320c1b3880f0da2347268fc06700d618d268ec92b12de00945a08afc9907))) (q (ReplayFast.packedGroup 6 0x238c4a88995152229dc54284c38c0215b4403858b191a176422d80e309f6166c261852d091e235c46e8adf0d8a12ba6fec40f02d5130e2cd84c30d19238e6fe856711c62844300858b0912282264dc32704a5238e10885671bc238044718c9b1531380e58184770a3a146c4154c9b9936294a5b6c1c510be2272471c6010ace0c4c4038b6d0b1632342ec86b90d7a1afc24480e30022166a466c1c509ba233444e4011808214b4257801111c538062b38a750c02162c6ffc489149d37f65078a8d14e608442b28a51193712243798c9b0b1537ee1898807068e320c35e86bf01d6038c1ed8adf188e37e63088df78916162a6faca270c7228926f9ca6514c618e45304df18c0232326f7c971135a27dc4fa816b8ace1804346869116c621b444e81c502d6176a6f6c691037e112c6f5c3d9190537a64ba8931136220fc208840f1bcf1804403858d0bb6176435e86bf0d1a02e42928ac69bcb1a445d8861115c537866f08de31506192c53a4de38c7a190c5394de195362a0431c8a8e9bbf0a543b74ddd952e18145454ddb8cee19e400e4dd99b8a11c42dc4dd785462b926eac37f0096099a6e9c1af03b1374617982f704050936126872e9b9f0a8c6c8876c9b9b36443b54dcb813e15146e4c773132e0a926e3c5490a8a11da6e2c049008a16e263ac6c118e9370e54a8605151136f66de8dc195661ddc5524dbf836a05926decab31b6e2a926ddcd170eee1baa6dcc96d122236de35d86ea9b6b026c3404b55806a2d526d9c03500660d626d8c6dd0cff0c84407467b8cfe027433d4daf8372046a6d6c6d70e4d36ae1ab835d064208ba60ac0ad00a9263e4c78c151041359e08b836e982b208c1ef8a290c0a289a5c1c045008e0dca4d5c07502c9269e02480470e5d268e383899383e6264a4cfc2111635266e1ac8357059208ba4c7c98f1041265e3b582c10ee5264e15e822c931f28fc3028a3c9317083c58b49878dae3052012c947004925fe4a1897e92f7258c4bd4977929e25da4b9c95f12e525be4b3896e92db256c4b6491f927e247a48dc937123524664978918922f255c48b491192a62442482c9331209240649d890091fb252c47e4983882a2e0a050c92b014123ae49588ea91cf24a447340438062010a01cc9210071235601388d4924700d46b3405580620152029c03100a5013e052804e809b02940264051814a0142027c03b009d013601d804c80a300ec02840a19246028200ec01d0141006e00d80a0803300640504025931600924bfc987004925ee4d3802492ef264c0124973934600924b7c9ab004925b64cf8024923f260c012491b92f6009248cc9730049245e4cd80249223265c012490592ee0092480c97f004923f64c7802491d725bc01248e792da009204bc0970049025604a8024809301240124047808e0092021c043004900e601c802491ab247c012409981320092022c0450049019646a806480232354008408d91fa023242ec8fd10b9227e47e889e90db2444436485f9222217a42dc91110b5233648888ea90af245c42b48c3922e230a451c9171145222e48b888a9107245c44148af92362412456c91b11cd221e48d88ae9103246c440487b9232233243cc919115921c648c88868d972404365408d90f60232436c87901190196438806490d721ac032485f90da0192008c85f0021217642e801090b7216c008485790ae004269dc6bb1629305600e8c14975302bc5d44ceb809234ea5bec57f19d5213e016884e89eb07dc27a47198d821c623a0c74116f9351e1938d46981b0e3c6064c1f8db2307a17fc0a905fd071605381c4838f029c0e340ef805603ba078c02b01e108660168218842b00b410a4217805a085a084c03d0211041e01e8106847b00fc11e423f807e08fa256c041095912c602084b0895f0104257448f805e123a589c02f16251236017848c809f00a4027404d805201322acc0ab0ab1155e055855680a300a402840ed805603b26b3c2bd1acd2c060598b0090cf170c4334adb8e622b6a5e9c04917a5305e01b8c168977012425d44bf809212fa260c049098112f602484bc892f00dc24b4055808601522b0c0b30ac103ee01980fa81fb00cc07e40538086014a0ecc0af03b12c2e0248b0a8237011408d4493806e124a11ac0350469094e0238252892b00dc24a449b806e126a119c035046508be01a822e846300d4118422d806a08b26a7c0af1a9d336e2878cda893300dc24c484f8d721b0c3628011042e213c48c88a09b530c946a447d7882a1f5a6d3c4f10be5369625c872e9b471ac435581d70b9536863c5882c9b3f07442284d9d8a9a14fc3fe45418fee15043ff4d9b89e21b543e9876a9b33089c1424d8391ca136a43ac17f089521a66c387b3011a21d448d88691b061dfc3be80649b2f06d41e84d958ada29826c9c55f0d612ea64168ba9105d36463c6878f00f1363e14d83ce9b1b05ec412487390e602326c5c2c1054d35362538d4c90a3129c4284d898f5618dc4254d878c3236161f388249b07208c41083e707ca185c0324d818c8e20fa6bfc0e507ce0d126bec17b068921be03288fd10dd35ee3258d798ada166a6bbc8010dd535d63028a628d531aa43ff45198fee14643fe4d73835e113a6b8c1d5089935be35c8a6690a7214c0084bd597aa0f3a46cc91711b135b61ec83ce9ad7) (q (ReplayFast.packedGroup 6 0x2a0c5088e451c520dec4e6894d13222a6c1898e7b068a0f747124e7b94ca2a0c5088e451c5227344a68991153603ac712c5670b16176c2ec883f1076051c27d85311c4939165088e29139a25344c88a9b0bfe181c3058ae11c8a193c3288e0d158a2a54739c40f1cb71ed441e4e45939a264454d883f10763834208840f152a1ecc5624e1f86f6159c4e6894d13220c4c10888071c520d1c35e86bf01d6038c56f8c471c0f181c6fb45258f7e1c9a008c00914ca2a0c2b380110a4a37a671a8a90982711e42c74525939e2a644a783130a4a2a5470085ff0b2a0e4440b8af3182514965958e17152500261898011001225944d489e5143a2ae45388a8f0ace18046f48ab706f6201c61f858d0b1638a435b80eb01c6116c292863f1c0e2a9470f8c8307b22ccc55986c910b62b7c44e8e45188d387e23c82050f361c1a703c2111bf5149622d85d90d1a13ec2928c4711ca2b7c36484dc9bd329c430085671bd137b661f8a029bd330fc7358a02801300446f48ded001218f4323864514c625244c689c9151a381c5428e7b158a21dc43988971c3e38a47178c3f0b1616340758ae11c8b14047294e2f8c2a18445704e2986f6235e18988d69c3f298c4e4898d12920dec18985690ad6215c1038347190603ac074858507b6071457086950aaa2942004cde91c3e20ec0048e07150a2a343d58e4715121eb47178a869c0f0dec40883130422381c466c34702d720042c386ee801320fc20784111c1e20ec18985670c0239bc0b588070bb2162c2c68691001202143a984fb01d6233270fcde914c629bc41f883b1c52387c53348318ed6396c4184e298f56391c53587ad14d21cc47224e1f930a27044a0894313860dec1088c831c520f641d98a6b1c0220b42ff87750bb620043764ded9bda29bc5468ab51cde39ac5004ded9bda18f4323864514c625244c689c9151639cc5428e7b158a21cc73e89f51c3e30fc07483790c2a184462383db041a0d2a70fc63d0ad215ac70f4e7d8b86315270fc98d1292214c10383131c3d39ee207883d0f561ed47238a889cf3081c1068c669ce718f41898def1ce5387e1bc8b229bdb0c4c41d87ab1bda298c54583911c3e205c54485c31c8e27d45428def86f203a46854ded907e103c2088ded14da26844ee8e6f02d537b641f840f082237b47378b350b8637ba737c6011a5d37b641d87ab1386250c59e8391102e170c4f883791cde29ac70085ff1bda391c5334ded907e10341088dec9cdf1eb47374e778ad215ac56f4e758c223902739ce6b13e939c62b3860115e539be39b8a689bd30c4c50d8a0b141e159c31e883b0f5637a45098e47142e2cac50a8e2f8d9a1cc47174de98c7a159c6f44e6d822604ea735c5c3175d39a672b88071ccf15d442b4e5b89a6396a732c7751059398e3c3806512150a2e14581ee9cc3104441f4e2984221aec1bd86ed1c52320a72fc9d513322b8a72ec30d0ff5396e2ff85dc9cb3044c2db4e578d8e39562b988069ca7071434a4e5186261b0440385750ae6393c38987b110ee215c145820703dd393e11d8239158d39366778a929c971eb431846038c0639062aa868c9c5f1c9c25c8e2f1c8139263828701059608b2720c79b0fe938be61185609bfb044c1b748d787b608341a1470d84ce09940ee823e8987237446b40119bc200442618a6f151a2a6451989a513c229fc55c85651bf9130e3708de10e1a2a6c4b289a9150229c454784c314691c366f0870d14c227144c48a73144a29d42b38dfd8c0216342ed883f01d2051c6fe470d9bc21c347208e2f145e20ec3d587ad1c8a28b2717cde10e1a39041898e4b0ada38bc54a8b2b1c922a4a725c31314c62a242b28b2b150e3926366859b189b20ec24e8c4c9c5f0c4c41d87ab1c5e3916366879b0fee1ca4381830d049e08b2717ce450c021e6c3fa85510d191c363868a29144e38bc3188a2f0f56391a386c3131c9615b472488070b3620ec38687311525392e5318565100e166c41d870d0e622a1a724c3130ada20fc41d8e4b0822103c3d5870b1656391c722899d13b23922725c313107e20ec208840f0f56391c398856d1c8a27544cc8e498c0230fc0b54e478d9e1e443b5882b105a2c0c71f4e4594c6390e5348a6b0ada2caa720c6cf0f2220ac41687010a3638fe0c8862e9c7b03a471dc6010b1938e639e87029c6f0ea440d4e358e7a2cf2719c1f1190e1ca4718c54b097538be31887ad0e6228b2716c79b0e0538ae11b81ee9c5320fc41d87b30ef21dec1ee8e27882238962078ae29c47202c1b74e21823e1a4270fc83b0f5a0e4462d8a869c3b052456b4e1b8722112a70cc88310d5385e1c88c5a9c2b14d46144e1386f2320a708c9130f75383e05580a70d2538363c5882a9c171aec4034e09952229dc31c8a849397272c00e8019003623f2261c3130985381e4a4898d1392283c545821106f637ea474c83f151d238e1cb8814802337844718a23140a28a4515893512f226d45138a250c02159c2c585db0bb212242458483028a05242cd852d1c0a201c18c8857002223a443584dd0ef6262a702c6b90d7e0042471c3131bc2238c5338a0b14c229bc1088a630ada26144a089431386201c35c86bd0d7e1aec5358e010bfe176c2ec814910ae23a42cd852d0022137424384ff0de53806415882f080a2b3a471c3131bc2) (ReplayFast.packedGroup 6 0x391c6f4883f06260f7c0d083bc9bd337a416fc83d06260f7c16f83ba9bd337ec4c8894d139a0f7c5d3887319ce208c30d861d188e1e0c6f44dfb94220c4c1ef8a9706f63a045488823077620f43ba874d050e1eac6fd876d15293b1607583489d7f0024208840f1d7e391c5088ec506f227dc73583df1c6a2a44673861b0c3a29d44e6894d1322208c3c18c4710e62cf439b8ec315253b165088e35133e2a425cac65317293b0e3298bd09d831e0456b4ebf9d7e391c5084ebf881e10442e78e47132225344e68a971cf70dec18983df19ce208c7148c831d2a0d14285820701c61614623886b10ae201c44788790d8e053414783c09c8f184c673433f8c8a0cfa0f4c8731cf62b12004c00903d2391a75ec6bb145d1e9e417882d0f4e2ba2070c873158a38bc6a2858d0b16122c2418c4701c2214a754c48909993a8635c8b189c8f391c5194e9b90e62b147178e9b1a8a163274dc0e701be39ee623847f10a5391e4db89371811215671588070dde0c6442a4e2b8d7e1af442942af8c8632e20f4c00903d20abc54c4dfb8d9a1b3c5498de58f5a2a52601c5070b1d0abe4e7894f181107a60048e47055e286c55c81e9180628026a2c5690ad6214a5b7c0e916dd300e074837912c227844d283130b9e0eb46a28e9511ae0d141a38aa307b2081c7548e9b081a104420787ab107237ec6f28bd10f6606fc5558ab1089a1b3418683070f121cc43b6872910cf07e415241e9943607a41bd8ab5062639ac59e8a7f0aca1cf45518e7b100d09762bb85c31cb107a62e78a1b023a25844f089a51c56320c4b089e111ae269408e8e2b1d7e103c2088e9510ce19145628e2f10e6311c4318dfb071e103418983d91806201c22481e905fa09742c58485009d38ae46b8e95040e3aa474d8411081e20e44334c038aca29fc40088d71d2a04744b089e1134a0c4c75f840d0822103c1d888670c8a0e3c0898dfb1c560dca157ce47055e00222aacea1159e300a157c2af0aa939f62b28a808aab279c4b38c08855f39f42aa82af06f63ae2759c5771d62093c2de866d1d213ac612784b91d211b2e244858e8aab0c4c2e78e7d0d962cdc74a88d7068e03a475e8eb11d663afc208840f10ce19144398ac510c6225c45b8c471c5e071434a8555009e0bfc133486790ce07146f24ebf86260d1c07480e311ae3a5459b883d107e191c3228eb51bf621cc5628863112e22dc6238b9f1c5e07140a68695078615540f2804f05fe097275ec313166e3aec6a2803b007e098a75dc0a50152099a75cc9df12be302275bc4890b16200458c4eb585b20b8c12f46cb8626173c0168211040e083474a8eb11d663a6c75488390822103c6f28867038a03a46fd8b6317a21ecc34686111cf221bc403858f08b61b2a759c92112d6301c4ca4ea9907e1914323883d1d2a081c01683131d5208341038211005a0c4c3088e2f1cf221bc56288070f6a1ee416f86cb08b60eec1a0858e9d6324a40518c0713a13aa669a8ea90ad2162c757c45b100d3aa642d8857112a21dc0a682df07853a962c685931cee122c6234e9b9d2a20ec41e86470c8a103c6fdc87310ee2b146238e2f08fe34d442b4d45862608444668dfa9a6b15ac071858c88ff15a423f858a999f11e43834867912e22644398e2f067f2d8c34642af9cfa333c1bc82af0c86219c75442af855e39f469a8379067e3a6c6a28ea49d533a746044e9b905a20ac2018ae9127e3a746618ea8867f0de4108833f1d4a3a6c41585ff191934d61bc8d351076190c4338e9b04223512433c9af10ce271a6a2c7751d421bcc37684890d7624fc5678a589a6b20b4415840303d62ba40098015002e24bc7358c7d0049333e73e8d451a6a3abc3218ccf062630244a38e6b164624ba757ceaf1d4a0abc73e8eaf0eea178c754cea918113abe6f5882c9d5b12243794d35840a084469a8ea59d32333c6044d459076190c6a2883d081a341c7524eab8e7a254a752c3131d4a3a7a754ce1712ad3a9e35d8a7a9d4b0c4c641834707b203a4417839108920b1c74e8ae89d4712242c94d459076190c31b8e7d0626084441e840d1a0e0e4459e8e9f1d463a646038d450aee29da751c8290fde1122750c62918093a7e416882b07b2100c0f5834515d203a474e4e9b9d36301c74ec9471cd624ba74dc9f91cd629da69ac82b03d620b4415840315d200dc69a89529d331e6c4a94e978dba0a643b64e9586260f7407583449cfb24cc73e4e93835e1132748c01d0032011a747c04b04c9048e09182649d1b1d6427f875e9d0b1b343c48e849d171e243834e8980961342743c6cd1d0b1cc43814e838d761de43ac4e818422320a73fc2110de539f64d98c089c8f00247238a6e9cf71ae439b8aaa97430b7c5d04d45905e20ac6a285f69ce732045354e479286270c6044de7959e20b23a9c54519b500260048a35144628a449a8979136a28cc5138de71456288c5148a270c02159c31e85db0bb220fc41d83b90f56201c7238753145d379e30085670c7a176c41f8147081e0ee46f34e459c6a28aa6acc8ef0aad00465798a208013002454c80111ab22a5a70fc7ab1ab535665328a830ace2a6c7228e7b0b1a2a0c328864f14ca284470f8a9106f6159c07189cd129a264418988070b161adc23c845b1ce62a543c88b331ab21c1a739c6c910a639cc5624e7b94ca)))) (q (q (ReplayFast.packedGroup 6 0xf7c411850b06f63bf4208840f1c4e193c73d8ebe9cdb075c7364f738c1a183c7134e6d871e39b2798c56d19ce166c41d817b0c1a129c2518f309ee3075c3574f6f8aca282a7b6c0e90d9521f643e86569ed7254c6f38a9e971303a42448b889ed322640e34de79c0218b46f34f678cce198c7484f6581b6163a7b1c03b007e265410882629ec303a46004f5f815e02cc1b486b09ebb3aec10889d09eb727c47acc1d7071e112a7abc197038d3d5624284c89e8b3d143678791006a00dc3834f519ea202bc05981390d692bfe0eb85c115fd379e7008de7080634aa7a9c5670626038c0a480c69ea302bc05986b29e9f010401e859e9e9b14047134f4b84ce3d2613182d505fd3d1e2f085d9029205143038ad69d8b0c4c1ee8ec49e8b2ccc7a1c40517013d0644e81c68b3316640954f3f894e3cf638888010b353cee30c8f3987c62092781c3271e053cde5848e41188d0b6616c82e304c93cd615b88229e670f844114f31881e10444308e27122a0f843dd8f2f8efe208a796c6c504721c4a795c3470b263ca61028cce9e4f1b1c42b4edd893e3c9a438c87115be127c06141ed83da3b72778c86f116a0f7c1898ef09e470de46184ef196363bc47914f278ade166a792c02b005a0d22791c3c1040e0a3a790c73310313c7e2b2859a9d8f0de46288ec69e3b36fc2fd4f0b9e1617ca78dc7890e013c6642981229e2f1c1c78ac9930ee138b639886cd1c593c4e55786bb15413c4636e880e9e1f0c9c57e4f0d8bb613f42f04f0b836a17ea784c6930a061a42722c04b1c893c1e128872e9e0b03fc0944f0384960db277ec3131df92fc60898bf11cb13c0635f86bd0a162b5a5d0c313068a0ef41dd80e303422e8277fc79110653bf61ee8d7c9df3127426789bc9ddf081c1a34c5186260f746284ed18156029c34a4e9b86f63a5216fc3e110460ac41dd41238822103c562400985be002451a8123144539165b18535099d225e3c1898a88ff20fc2078411104a2084346833f07c2141457141238246289c2b38a290c7a184c41f88250766176a091ca29024628c4722847f107d048e0918a29140a0dfc74d89eb1452184c4da8979126a2e6441e883f144a1eac31b86470aee044c2de882510420f841f18775112e3b443dc87b5145a28bc25c86cd0e621fd43b58edb8a1a158274dc40f0822184c4da8979126a209441083e107c6225a729c9b70032007400d891a8247048c502447f9452190c51286450c8e184c4108775104a0f8c1f089b512f224d423f8ae1158a20f43d587b90f6a28b451786d50e6e3a6a722c391081e10442068613136a25e449a882510420f641f083e3089606fc23f8ae1158a1914348447f8f023912091ca290c2626d44bc8935104a208419f83d907c20f8c3ba847f173220f441f8a250f56191c7298ed102461ee43da8a2d145e1b543988e9b8ed61fd45f68eda8247184c5628873011a3a6c57088b71226002c007877d0a0a142417f87bb0d2a164c72781229da326d44bc893514563b445104e538c26208419f882507b20f841f1847f107e191c41e87ab136a25e449a889705a21ee43da8a2d145e1dd44da8979126a0eb45108ed114561cc43668729049e1db43fb82bb0549225e19f887316da225c2828e529da33adc24487810412319c2c5447f8eea184c4da8979126a0eb42068411081e2b14570847f0f021df42828509145628bc34686950b161b3c41c81bf100215ac6a2844d03b60c3418382a50eda1efc5168e4f0e250b7e16f80091da22a0c7678a649da30b7c77c80089aeb184c6ba498f85be00244c78a111bd2283a4c7c2df00123b444c78a831daf0f7c1898ce70ba70ef42e9883e9d9f1824673498f87be320c1038313068a235c7408a83139a25344c883ad131e339c285860f10de22d44848eef1d9e395c3c24ed185be00247688de91292272476b4ed19bd23b4277dc38f1bf93b464e4898d12923b4277cce4714c637a63028ce685bf37a416f8a70817f067405f814c9def0b5c1324ef58aa6128c2674ef3834606640954641834e19045624ef1833e3b2a777c0b9017a0f0440382dd1db90b7e6f482df14c93bb618983df19ce208c28588d71afe3bae30f885f11ed3afe285861f11f238a403242df9bd2002475f82df14153ba600d89049dcf006c4b94edf935a3b6607f812a85bf3b7c16f83791db10b7e4c289c11282361c41f86450c8e339c30b88d715c20b7c5624ed997323b62772ce1901dd3b6676c89f09dbf27044a085cf14da0dec76bc31307be339c6c383bd107e185c3238eca9d7f37a475f8a0a9c83185c72040c38b42166c06181069d7f37a40048edf1dae0de44f88e6b1d7e29825b6cae116da2b1275fc643138225044c2840f08220f7c6738d871046185c7728ae11d7d3b963c18ee39c6a299a770c7ad15513b7e0048de91dae0dec5364ed793823b5a5b6c645067e2d8c30b8b6d0d253b763a8828e9daf173c76b4029805600a402e81289db713ac2b04ed99cd6298276bc313166e26147684ed5822604f2769c4d113793b4667386171b0e103c208831307be320c46b8ecb040e2b8443783c1158a22d4322828f10d220ea767cc8311ae3b361038ad69d970c4c46b834510be02e4764c89502993b1e46b8ae09d7f22645628b63038a1a4a6f4c0091bd2391c54d4dfb83321a426f4c0091d7e) (q (ReplayFast.packedGroup 6 0x102403c4be5905a20ac381819117c93dae074858e85b70f4415f83d6851b0b6c0f2828c9eb708a43814f3190060d0a795c42b079d3c9611487950f260d541ac818d00f13c664e7801b003225da56ac20b15a9149636a85249de30f943c188229ddb1afc18a88069da70e2c1b64ecb80822b847214ebf87be0d1274dc39b16e939ee36b86d912d9390e29981a7158938062b7849f0b3d37261248395050121c606e831706890ece37e86ff0a4108fe4058dc880ab08fc004887107660152683c379133d0ece1d6881d081a0c4c1d98d0713fe17040eb838f182a113c162840b0322063409b80ff1c01389600d801d008938065368a7d0aca296c403859d0b3e1adc31b849d094e368c55487f30fd61c9a683c3df062620c67918a6c87670ecc700837b19ce3bf418983df068a3c944118e290d0e27c42e08a61138226145268ebf1cf63cc21d9c3df06260dec3438c310765015600483ad047e20744388f51081a20c4683805513fd341e11f8e01106200241d6823f103a21c42068c151a0d386e0eb81409a0f27c41c781d7089e0504162818d081520c611f83df06263c8c418494b8c9e2f42438c94b081a00246838871047e38061bd83df081e10441898e291d36339c4118f25068a182430d85850b12201c42a8ecb1de21d441e04d07929608fc60dc3df18070c4c7914b8989261c225c0c37b1d010ece4a08e290765258e3df87289297002420688311eb521c67ac89fe906300241bc823f07be0c4c3438f2511ae0ece1bc8a6d138226145268e7b1076339c7768e451ee509663ba8822847f0c4c00481e9047e29bc12c83d9166a17147918a0084b308fc5378391081a3df422581bf01d2300a11fc313076608fc59a85c507b2341c12c8f23125d096620284031a562f0c415423f87660c4c12c8b350b7e270c4a18a6118122cf4700823e87670c4c1d98b350b7e17142068d07169a20c44a9892f128e2e2449f48319062306c41a48319786075470d43b3966a16fc4e1894314c2302459e8de7047f298c39b8e4283d30c4c00483b3047e0f640f489a513c2258455a837b06860d1410380db14de30c40718a010b82075c1c78c1514ba29fc09b856501fe32e42cf8653093e3c620f4c31303d2101453688311542277c4af8c091bce2a2c69d8aae9063277c4af8b8083d30f64208831306f638a47408b3706860d1410388311d3603a407181e9132a254c4e889d313f2100c5a985c103ae34ac27c855f14aa29dc3588c470c6e21c20f4c8310f360dec18983d9068a038c74d8343040e2cdc714840f0822100c41585ff0c4605b469589211252252c712864f03d1215605580a51da520c61ec837b1d02299c1ee82598c56188c0b6894316a508fe2078411081a0c4c3438831134a27844b08ab51efa0dec7148c5114de03a4618823f068e0ec4551820710aa258c7b5820512c227844d28e8715562f443db85330e2e09647958a5c9ed71dd43c48f8315613d3617f870c9e57133c2668b631e9920c620683131e5620c45364f2b9ed63caa7c1c7b3107614bc3ad4f6b881e38a411f840d105e1a94311816d089a0c346958b4d12a5306e3528c1a9ce71dd43c58e729e57103441786a50c4605b44a18c1b889a0c3469545dd8c9629da1d9c40d062600242ee83b312be277c55a883107b22d4c315855f0d6a075c79189fe90633d644ff80e906f22d346858aa08767103418983ad06f60ecc1ec8c311062278c500805583ae0e3c22782c50816063402a814090630c4c1bd83d918623a0460d8f5112a627e4201883103ae34ac728c55f0d69306e7a8831306f60f6461883dd0c5620c65a98031006624bc0eb838f02810f763cd882a87670dec206831307663a046188f7d169a0f6e7ac89f887670dec2078411081a0c4c34383dd07b608fc1d989a512c22a8c7be80e9068e081c42a85ff1061258e71381230a0e35142c7485581d234d4620858d1a8a3dfa418c40d1efa03a41898347040e08144f1896310623a1c5558855107618dc35781bf1807300452e485592c227844d283130f5a1edc5588e2702461b3c6a28c031e5520c64188bcc8767103c1ed823f076520c60ea8830847f0dec18986e104222cdc1a38f6301c605ac42a8807114e22e435f86b9047d0ece7a883b307b60f747288637169a25444ca895313a23dac6048c1b17862a1441a85670c9e17fc71384d50bbd3d0e186844c9ca30ecc206882f0bfe188c7418a850f363942741c5670bb539464a58f828bbb29b4004837b0bba18dc53789c31286306c5e18e511d022e045334e5194de0f641ee83db076239445338943138625044c289c1107230246f38a6314d6193c7418e269ca3250c4e18941130a2704208840d1e8a301c5358a63106a193c695830d089a1a9c3ff87311ca229a22eec9c106f6103400485dd1d0229bc4e1894314ce1e6c7a18f83906a34ac186844d0d4e32627becf591401177618989850bba0dec59b4831889a1fc435a45dd90760ec41d983db07ba103c20883131efa20c40918e2710c2245478688010aea15cc429820703de393c3dd84d50eba142c2ee483190761eac1d983d90f6e1ecc5378a6914d61e2c36a8830847f08fc7c0c2ff04bd3dfe44488990212071c0934f7d94de270c4a18c0914c53dee0ef82ad051d3de60f182169eef03a40944f7587761d3441e4e7b99ce) (ReplayFast.packedGroup 6 0x1b943718c470686163c56f893701be0e6c4974b8b96aa20822c3c3111d82208441287830f023aac374858717153aae40089291242009c2c986ef02f23aaa760c80112522484013861b0c3a160c37586ef0f063aae1048c669a23005c00a80130622202c4948921006e009c01a8d1112a61c143c4873f0e62256c482891718ea1b043d68711047608e4403883d107635147214d11802e0054009897b06ee1dd4411882102fa186c1888c81069a2412640c3771252248400b8015004e004c1cc83a51236246477880e9188e0d1c1058e77100e2aee373858e869b0c4455d8e7f0422099e2c48346847f08fc00b80150026013c5e5882b12361dd43cd878b12a6256c1c68267120908fe2ff8017002a004c0278311125224840138943047e254c1a6897b1042209415c878116aa3204374859302f20d0462389371cee0e6410489049903013c1bb831102d62e2e1a38aba96ab201c371858a931f0d1c3748592869b005c00a8013009e0ddc4a18311131e20b41ec834d12360e3c755498f8bfe005c00a8013047e254c18887750f16256c35d88070ace23f4311894f002e0054009833f062208fc4a9895b0d76201c2b4856b185636e43768c5d0b0e263c1c68932931f24a44908017002a009c0098d130412083c49b8ea510a60e6c47889190aae070c34a423f901600dc00b8015002600d438387750f3620844bd404f802e0054009804f12fd01c633c8675128e347447e404f809e259c0388421108e21243e787cd0fca35cc0504071809e259c038823e86cf10845bd407180da01c44158b8b08422fec4238f930f9e18bc33a80a0847f0d9c4058037006a1c1c4a9804f12ce00540098017063a246c11f897300de01b44bd898f06f624cc18783250842102c224498f802e00540098311125224840188027006a0d0c1a282110416084c07180eb12660c3c7c8873904f624fc48b823709121ae438a86eb09423b021b3c04f12ce00540098017063a246c1ec882d12f60f7c480841b085a211c424844b0f9a06bc050426784223202027c017002a004c11f8973063a246c405806f006200d4027837b12660c3c7c88739064a09ec39f893f122e08dc122895309121ae463a8713054a1bac688896c809f00540098017101601bc018803506ce013c39f830f0e72254c13d893f122e08dc24486b918ea1c4c375896d0f561dd43b682ef064a0a92027c0150026005c18e891b0622202c01b8035120a013c1ec83430422254c38387750f36208c4bd404f802a004c00b831d12360d9c482804f08a206fc133891901d2300448f4267802a004c00b831d12360d9c482804f08a220dc7c6404f802e00540098311101624a44908037004e00d417e87ef0e0e254c1088343068e099c1ec80e901c603ac0b5882d12f63bc44038eed0d7a38ac56f8865188e013c30d8eb686cf00540098017063a246c188880b006600c45aa89531f2224141088343068e0f64074892f131e075c2258367026d263e00b8015002620dc4c7891a9f1b075c4c7c98f1f193e4601880351f213e5e0dd81b507a52e2e036807115f62e2c339862e9f27211c42487cf0f9a19ac0504eab9862246274eccb9128d08fe11f8aba96b716fc5b848a19cee228410a43c98d7a1afc56f423f8026005400b823f1286202c5ad8b55102620544a985c306ee246407483c896b73aac11f85951d3a3e4c5ad4f878ad615a456a4e9f8c6e2fec4b34b5b927e08fc4a185951d3a03a42448013002a005c5ad897b062201b40388347042224cc39d83a7122e205c35c85bf0dd61dd44158e9f0c5d32d600b801500261cdc3a18917196a24125adc017002a004c48f823f12863e6c4a984891f32165400b80150026205c5ad8e9d074e03a44828ea30422207c3794b5b9f36254c7cb8b5b06223e1a7cdc73d16b53e665ad823f1286005c00a80130b8616fc49f8919129e03a43098ea31d553e5e7cb8377102d3b5601980311da93e5e5ad823f002e005400985c312323e4e1bc874312652d6e5ad8f9287930c4400b801500260e541e44f959002163a7c9c23f12863e4c074892f0b8638da7c9c80b16aa254c1888031006a0d1c1088933074e3e4618782848793342c482423f847e251c00b80150026250c1c88815102e171448c893f063a0f2448d4f898d721baa1e4cc4f09123aaa11fc23f128e253c4a183c9102a24ac49f423f928e08fc4a185650bfe005c00a8013072e246418e8c3f12352aee18e89369257330c7c443c9901a005c00a80130c6e190c31c896711fa211442482f9125610bc1e48f91014124ae422884905f22034495806f00da01c421980a115763e462a385fc9f1f106c4244f8d864a24027c5c2e515c508fe4a78947002e00540098943047e25ec7c58e3512a53e2e309856515e624fa7c4c73712ad3e1e00b801500261d0c38d89049f07122c74cc48315ad08fe59a85c910561dd41c88f8312ce0c944068943002a004c00b894f128e190c2b28311101624ac037806d00e224fc7c28abb1f0e17dc47e86011f123a6469d85a9047e25b44ab84bb01421f54783423f813e0c4400b8015002634ec2d4896d12ae1f4c11f4f898026005c00a88fd09a617627c3c80d0cf61a0c2a285fa9f0b00cc01881cb021e04da7c1c82b08422cf43f088469efb084c64047958f2a1e4c03c4f73895212ac5634407880e))) (q (q (ReplayFast.packedGroup 6 0x12242b2858f002a004c00b891b01c632940bd806f00da0f642058823082a36a43c1890504223c0201ac943006e254c49f8489002e005400980a1128e15942c7804f006600d448c80e91fc9028649f89431f22005c00a8013009e00cc01a80a11daa24641378967004e3f944a78595006e254c2448017002a004c074895b0b1e03fc2b38fce804f00dc4a984891252248400b8015004e004c1a9897b1d82246c0748f950b26163c285861510023e1c58c426f809e01b4210836f06da04645d281d9108e113c137835e86a700dc4a9804f0066005c00a8013006a184c7f48ea306a603a448d4ba588422e92050c93f1286005c00a8013196a013c050836f01fe044c48c85cd0d0e36e45d289669b7316540278033006a3f944adc03712a612244958929004e03a47ca85930b1e049c28588010ad606640bb8b191efe084c57040a1806e254c49f89430912005c00a801300da103420a841d083e10840b280a112ce20fc31b8db912f63b0448d8ffd11fa15dc2fb862312b617327fec5670c7a163c4a780e90b8224ba6dcc037002e00540098db9170a23f42b38ffb8c12162a7f5c56d1fd532d665a8f909ff30db41b8841f023532d649f8017002600546d9891b128600dc4a9848919693fce1088d0b10062c627c8cff31f2224ca7f9c04f006600d47f2893f125600dc4a98017002a004c7f98ff7891225fa7fac7ad10793fce01b89530422005c00a80131cfe1bbc5a287750d6e1aec4ab896d0f7e1494394849d046e132412f8ff18aa20bf43fc4fed88fa1af43774b9181fe2e427f5c64b0b393e9e2ae87f49f0b2d8c2ac4ea589421332734c64b107d354e2b686390b3924ae00b8015002624ac4bf495b882a24ec4a7895b001124ae00a8013002e0ddc6d9891b009e24ac4b3842106de39a448c83791266354c7524e6986ee013c210836d1f0a3a94423835f802a0d7c7344ea586ee013c210836d048a2124423854d0141257e3098ca4925724ac752895f082a24ec41b80150026005c1bb8db3123620543a1890506f224bc7d3800892570054009801706ee3a944af8db31236013c1b78feb120a0de44978fa70226253c4a3892b127d3fae752895f0e860ddc7c84db3809e36ca6e4c73b1b913a96752894f1fd624bc7f68377002a004c00b8035009e00cc1a9891b06f624cc5fa895b9f0a013c0368017002a004c2068421082a10744b38165014220fc5cc883d0c7a009447e8113170a0dc44ad82490f5a245a7f6cfeb125e0ddc00b801500263fb448d837b12663fa44bd83f312760c4c7cecff1006200d421b8f9d06d609ea7f8c03712a6013c00b8015002635241b7891702261ae44a38fef8aca201a7f6c3d9002e00540098ec11fce25ea7f5c377009e00cc00b8015002600d41be89371d820d4c4bd8fe987b23f9e30988249d4b20441bb804f0066005c00a8013006a3a9448b8e1b12320df47f2c359126d3a961bb8ea512661ce47c84fd98aca167a70dc03115fe3f6470d4fe38be63f862a6876a833306640cd883e9fbf03a47e64fdd871e3f6e0898b8e9faf044c2e08b9a9f6f0bd41294037806e38d44af4e6985ee094a01bc037006a39a47db4e8b871e075c2234e69802e00540098fd7120a3a947ee8e690d6e1c4c49f8e8b081a108441e89669d1708dc00a8013002e3f6c48d804f06da0dd41c780ff1232012c09480e912fd39a600b801500263f5c4828fdb12363f747968037006a1c1c74587750f36256c4bd893f0d82208441183df0e221c4c3ab83e507ce128425284fd1cd13f763d58fdf1d163f727efc7ab0d9e3f764ad87ad1896259a7edc04f006600d41c283589d4b013c1bb837b1d493f664a1893f006600c44a385cb0b8e159425381d719f6167a7ebc38d0e7e3e42734c9291242009c4358c4710f22394146875f09b6215c18b8e689fab149c2ac45298d2a14a42ab4fd388f62b5a7cac4891f2a30aa745c037006a3a2a7e8c6091049386670c80ec9f9f2e6c47e4fcd8ace18242c640c781c6031a7e5c2a107ad3f26299871086bf1f6c1af4ecd841a3b327e3c6530946166a7e2c6bd10ad3c064948921004e32943798f010ddd3f0e39d88189f8320fc5d3887c9f7f0bcc1eb4fa78b8a3e9a6dcc953002e0054009895b0eee36e27dec3d91f7717fc4124fb98f6621ca7dbc9570e62302a7dac7811cfe3ece28388209f6302e40a54faf868205aa7d6c63d107e176c206814307a13eae0748929004e30fc2c7817d0a0e3ea61f5885f119524ae40a864312553e9e1d48e1a9f4b2e847754e1b806600c470d4fa38b8a386a21ac359086a0d6a7d0c5311f3f115c26d4f9d806600c421c8435026d3e6e42f88cb07d13e6625e85bc9f2703a475f4f8d87e60f3a760c04f006600d4755c40106b53a966d989369d3b0fb41e74d8181fe044c74e4d1188223602640c5670b191b8e28085031949161e0be817919190d7e3ee80a0869b0f7c411423f848a10741b9407185421db2027c04f002e00540098311047e259c1a687c70f9e1f343e089170142256c360842500e221221a6c35f108d08fe0278377002e00540098311101624a44908037004e00d44a1823f12f634443838953069a24cc1cc83a51236246477880e91afe0d1c640820b0c363a921a6c95306ee0c442c3880717160d3430e861b0d7e1af41bb831112522484013881f0f06) (ReplayFast.packedGroup 6 0x3a623b3c60d10411d863d486db0dba23ac6498c350ec6202c40480b30162024404780690126270c1cc822f06b60f647e889cb0be61d843b387fa994f202457a4c9d8d6e327261ac9d30db61b74475880b0d6e30d46498359040a329a649c76310120244047809301b6032c2fb89c31f9a272a61ac9d3186a277c36a89d70db61b7447580b50e8e1d8c35b8091011e01a40498e530466324c3c08783199626cc1bd899f04221bbc4a78d0519c2120c4e14ce1924e028c435896b19c208e442b4d0587ce36341a54ce192d6028c493886b188e215c43c8315052207ba665c9d711d6202435b80b1015a024c13d8237137e12f438a84a7138e045c2de4c938daa275c36d86dd11d602d435b896b016202b4051892710421bb437585e30426082c28389b304f608dc38a845515be311c30e89c28f53274c35b8c928ec71adc3d48ccb13a61d8c36a8c9393b622a464947638f52279c66589d30c6e02cc05889d7107620fc5e887ab0f5a276c3fd840d10161adc4b580a3124e1dd43b1882110461bac37683d902fa0ad428383cf1c4e26ea665c9e70c6e20ec36686cf1a0931ee2ec874b10751ea640e8ccb0f52275c63d89be8f5301a403586d50d9a1ea263dcccb19c21dd405980b10dea1ff43d5863710423cfc63d89c699c3332c3ba86b713a630ac4e14ccb999602cc05880af0ff6210c6704ccb9386331e048808f0126184c30489cf0cbe272a63dc091011e024c3378665139618144e74c3d8c12208261acc3513a61cf405980b10ffa30d44e986cd0d9e02440498cc70fbd30d64e189bf0d6e30d44548b18986b122435b80b30162332c63d8c3513ae07ac3d587c10ece279c81389cf187a20ea813c1eb016602bc2df86b1138e409631b8cc2a0471dd42d44c358d6e1b5439b88a9186930f64048c3ca043058c2fd4c7b90261cf44e98813102e1adc3a189b3137e270c24486ef042231ea80fc637186d338e05980b10eea1ddc671501d88d61252621c0b1015e310a7afc9c70cca3d7a669c31319a53bbe18a8eeea03703fc5b24beb88f22fac4104d0b86f6342a67bc96b016602c40518927094e30dc2d08f3d100215c42b787ab0f5a1edc41f871513b6068c3c48e4f19ee1fe280cc5570d25405e3778803068d1e4e3c984910ed6152c23b5015882a404c0c08acca0270e141ab5011861e1fda807c3711f6e0dba806c02101f5402e1518770a0070d641aa818d2005402618f8355200f0fd41fb8078a00b0c84369835906aa1c0c382818d0a3a400e16680789c2b0b9432182af0aca068c70a859aa0030adc19c8065188e201c48586e503c61e143638ade9fff1b4c3834e678a3e064403c45738ae6399a7fec7c90cc6153a569c63d0c62162c24584891d0620fc19f868d033e0b945694ff99ff218b46958bc307f220b27fcc82f10560fec5e14fe58e723f3e123872898e31e046384fab861a11227cec3df07ca21ee209887b188d3e46720868d0d22154c0ba8ae29f0f1f746a04f7f861e1ffa7b3c02f005a1bca7a4c06512161e12792c6e51e613c060698dae9dab26bc00d801d00322462760c6150d21101e4068ff8819f0d640678b728027004c2034eb380263d9a712c0131c491e5600987949d63004c7924be580262f923d3c0130f4d155600985549d4b004c7584e9180263a4274fc0131d65373e0098dce9baf004c6eb40978026025a6e6c0131b9902560098094808b004c0224b8380262e0a04cc0130131011e00980469b8b004c6e24049802601224d3c013134d37660098dd89753004c5d44bcd80262f32695c0131a552b960098ae49b23004c6c84b7380262dca5e1c0131785301e0098c0696a7004c5a94c0980263022574c01315d12c460098b1080f3004c03c4acf80262b3a70dc191030a0f4a6f3c64b107536e60c181649b670af41524da98802062c4174ca1880232843d1882c99431004650882e9b03061c2264ca1802632841cc88eb181223f4200897f0ace20b43c58bc30f3625b40c78911045e1aec59d835a996b062c0ec4ca191d61004650830f061a20b40098bc30f3636ac0c7882e9943004c2008ba908a1321636a872e95ab004c6f349678916120c56a495b965e255e254895389be118a4a7c23b1d6a1c4a4a3c20f04122b5a4a1c38d082a36a249fc013008e0114188831308ea240249dc20b062a0d1a49bc42112670e341b9492f81d23fca01bc11906dd009e3a1881a8027009c009838f125d005e3e888468027009c0098385126d00560258e891faa1332009c017002a004c01b897e925706c408d49298fc61ac2490c73917711236570886b11722364246804b1e92375201bc03712a6009c4958017002a004c074838d120a08441a3834b1006201418986ed0b1a0ae440f8faa86bf129c2b68ca086a7129c137c4891a0502860258ea480df194441f406d82320dd2027c4210c6e212201ac23b099500ce1f380e5069500c6174844e804f00cc018893f196a250c0508947006a253c2e38027125e04f407f8d81055e3a7a01ac943006e254c00b8015002632d449580a1128e00cc01880351c36075c4ab813701fe360431b8db31236013c4bd8bfb12ce3fac47e8c8507b20fcc49d83131d023e74499404f802a004c00b803712a624fc4958db312361594027806d12760c4c58d834d0dca201a036c4151eb1013e40e803712a6)) (q (ReplayFast.packedGroup 6 0x1bbc1a1834716460ae4284845901ca123243dc0930122023c6688e53015a26cc108816d139e25ac051892710f6278c6c38ef11f6a3bb443588d3062e215c7f689be91a7249c0518c9113be024c048808f19a2394c0b689cf019a26bc1be887b13c63bc46c380ad13663ed44358eed042225ac1a3880701ba3f1243dcc9113be024c048808f19a2394c05689b3042203344d7837d10f62c8c4e1487b812602440478cd11ca605b441b80ad001226ec1f980b1015e334c22644c787e620d2056c0930122023c6688e530dc2131c1d68313015a1ae44038563071a1c2c05880af19b22c940b689cf0122023c03380930c6e190c31e89c7139617dc2f98165022e40b42de40ad93ae02c40568739184d131e0498091011e3344729816d139e028c49389bb18ee278c6c38ef1098e02240458ba7067e185c43d48ab91a6104a263cc9113be024c048808f19a2394c0b689cf019a26bc1be8c7713c63bc46c3825512d6028c4938d090f0201944378ae111e622ac1c68415064a31146a483d913ae3c946bb8ac50382191c349883f0aae3bcc26384c50dde1c54105823c9aef1ee441e82e12079342641183d9188931de1f98c45816202bc1c68c44819b35dc4e389c319a205b44e788370dc202bc056806900ce0e3c0898137171e036c07e89bf1376007c0668489001208cc1b7859318ee103430989d7107a34244f14e158622334c77d4d779386024c048808f19a2394c0b689cf0c86159465c8b9910762e546bb81a305ca0c4c7a84d778aca05b44e7864312d6028c5cc883b100e1ae435d8e1499a3270c0b68d7713c6273c3098cd09aef1b845928bca992332444e14cc79aee162a648cc911c2e275a648cc91072202c40578cc7089d324635c80b301621eac3fd87751921411609c880ea087190c78f502f82da273c048808f012618dc31e89cb205e17da820c50b0a0a1a5281fc38906a940be279902ea07b1ae43894ed3863a3b4a81dc7770d7631ac37683d9207308141aa503783e208ba81ac9cb138e40ce1928d54a06315fc2be88eaa05f023c033902f003e0a8c0b2502f812201a44758163054940b623684bca05702cc05887750eee1fe439889d2a05315b4813c64b186d3d464b580a3099507ae00f816482db270c0b681eb016602bc048808f012615942b389c706d2272c2e0865b0d5905b681385ff02d92ff641f845d834616720b6c16d13c607ac7a885c5137e11744f385c1138e02cc05880af1b4618dc41f8c37081a275c2268c6917f9409e22e89e702da278c668c0b3016202bc6684f5f8f56331e206883c993718744124c8b8c362b9e242858a8dfb0dbc64d837288bb2b9c7af89bf0aca117437e89d70e62322a37ec45d15ce26fc7af816d13c6409c37e4ae782da278c05980af0bfe331c35846fd816202cc3fd87750aca16a44e987890dfa276c595858d104e0c4406d833707b22b9a813c9bf1ebe129c3d58cdd0e2111767af89bf016602c422e87fc997f1ccc40a41eb83d6279c0278cbe9c332e2c2474cbf83d6279c70c8565135e02cc057859d01fe409c35885ff197d409e0f589e7135e38640b689e3198e32fa0f5cf511c32165405980b1015e07ac358863710761eac3fe85cb1c3226bc39e87430e6e26fc4e989b306a6275a0f5cf511c3216540f585caa00307e41eb4f8b8afa203a32cc86111fe196275fc0e906953a6608286550b3938ee1c68d4895eb15fc57a4e199c3226ba68dc1390bee203c18f8d1a9c330da44e3816d13c625ac05980af01460244047892701261ac47af86370cb6279c4df89cb0c12159c2c680e70b163f444108e830bb220ec41f84850572067c2988f8a9b1b035468d832b11d5338607d835a986b0c7c1ad48a989e617ca0b6c16d0eea26fc4e1879b0f16274c4548eac957b1cd455e476188d2203a0b6c82b0c4605b209ccc3513ae1b543b089d311521adc376813913c61d845928c64986b1d844e9813913c62c9461a4ccb86b203245b94bd786fa30c40748bd6994f159c71d4c9783821a42649c471097930d641587750f162df64548b168f530e1c13d427186ea09c41b747618272278c3b080b301621e6c3ff47618d9a275c35b80b301621bd44df876106d2129c64b87108ec304e441589e282731ea436986d111d61d8409c816d101201ac04986cf09ee17f40658b7d137617fc40580b3016220944108ce707b21dd44db835b0df21ffa3d4cb250ec11d8e0b183d48ec31d8c4048091011e024c03587610d9e1b4427b85f3139630d44e387a9138615b436886d311d602d436789db0d9a275c05189270c1216345958ca51fa220842848587066e1dfc70c4c5981b63f323d4c08f0122024c404876300d61d8436786d109ee17cc3d489ca986b023c048809310121d8c03587610d9e1b4427b85f313961b3436988eb19c226bc3d4c9c30ace182436689d710161adc05980b10b1a036c07489b70b163f44410850907b20ae43ba835b0df208a43fc89b30f563cb4388845518b11d863b18091011e024c4e987a90daa1b7436d88eb016a30d41bb87611ca6270c6658c93138e33844d780e91f9a272c65389bb06263afa670c809021a3e62665c61b193b1e044104c939de2324c075856512d6028c4938ccb12ce3272665c0eb0d6e25ac05189270dd640043774c938aca25ac0518927127632342c7861d0c36) (ReplayFast.packedGroup 6 0x747734d2980ce19cc33a8d28a0a3211c66c83749eb7019c1148f5b0e0a1474801500780ce401a827c0f9073636aa826c6430aca184c63e8d870d2230fc19f883f03320b944ed504b8c262f22774c067003a3ba266ec06706e21cac66e8728a09306146e54d978376365a823c329003e2c841c580c9133541163b8876b05e60a9281ac0670036006400e8900a0631dac818876e9103220444450318dba0bc4152502f831e0d5a2aac0670aa9009e1d38026a05b008c27782a6a057019c27580790c4a05542fb500b822e0dd27fec21f1ba13f96010811a95a718042b38ad29b9706c46e54fc5897215747fe4fb18e621ca27cec48909913e4e0ad83d49efb1eb45174f7383ae1aca7a3c879188d3cae2ef85d903423ec277dc30d08a13b6e03387f70fea0c342af8d2b16a620d2748c1b701b114ee29d8eda9cf7002450f4e7980ce1a840ea8d910ff5397e1228c1c9c9f094439445a38caa20fc0d185a2985320fc41d85d905ca14c46144e4387220db2702ca410422281a6ecc0730c69372e06881649b77019c00c8e249aeb35d45328609150536ce24b852095b315a41058ad89acf146c31a4d1f848a0db268dc39519ef0f5c0fc825299eb1f34676c0670036007400c897a99bb06dc5854cd985ee02ce03380b299a7019c33c8ddb00360064662c047008a0dd20f4c32f03d10156197805498630df461849e7865e279a3c9c6db0f2532f63a38dba98ff1dec7be4c698652359a62fc067030201e2621c5671e8d07a641b81e897670f9c7ce405584aa01524a3c02d128d259e0168966964b01047b94adb805a39e24f3c8370011278e01f8e4e8f2713843c949df86263e4a4edc0a719e9275e4aa8e5e88c3118470249d38a9a372a4e7c6c118fd271e4048dd893871f2c7f249bf8082390a126c6d9049926ee36e900a8fa31f44642423f871a08fa4dbc3251e5507b615881ec90cf0bbc43349b38a8640b24d7c1f31b6525ae36a8e7a9257019c00d8019003a245a493c0d112550da60338019003a006c4d3416d94320924554413980ce2eca059c01b1d2102c61168706815f0fcc41740ad8c2630fa051c20508f21c22049c38508420db2048c0db06ad019e03389be811f007c1118b7280d70e2c1ab40698656203a033c16d139e02c44f180a300d211e4048808f00ce024c03589c3092618d4309846908ce162c2b28567138e272c33785f281473bec05789b7163a279c0b689cf00d20244047809313c6028c4ed8cdb015a02cc63e883b138e18dc31e89cb0aee17ca059ccd30f561eb481589d6815b05b468f40a382da273c4f380ad13a62b6c4eb80a31f8a0da2051c0ad13a62b6c4eb816d139e334c05789b700d225ac0518091011e249c04980b3107633dc3d587b9138e04e44e5860511a7209434882b903323e4209cc1390aee2b0c62f40b382da273c048808f012618dc321863d138e272c2bb8d1a815f02bc4f180b180d211e40588efb105502c62ff8369194a270a057c16d139e02b44e9896b016602c405780a30122249c669877511a632f43fd87ff18d21eac66e87c10e7e275c4ed89b30efe1df479687111b0e12842538c4715be271c21084f5089a310c4d748d382da279c19789df001226ec592832f13ce05b400489bb19a61dd403480ad13a604e405980b10ff21cc44eb9045138e0da466287ad13b61db415188d30e393316669877502da273c09c8091011e024c41d86310c6e272c2bb85f319b640bc3b64b2582da273c09c8091011e024c3d58c7d0c6240d24efc16d139e279c669877500d202b44e98139016602c4048808f01261cfc3fc87ab18fa20ec31889c706d218dc4e585770be617dc2338cd880d301a405689d302723bec3804069815a274c034873d13bd01a605689d30e6201a243dc32508560db2034cefb015a274c39f8069138e275c25381390122023c0498b25208a279c8188e530e0e0814662899310f6278c676882a90f72c6c4dd8f2b07b221ec412503180d2271c4eb816d139e02b44e98efb0272024404780930e0e088c81889cb0c72411a818c139206233c2823c139186e158c678504582da273c05689d31f8b190c67b4b259366271c05689d3027202441bb837b136e0c74383822304a605b44e7836d06e2108407f89e70c861682034c069164a26da70ac31d02260e241b84b25815a274c09c8efb0e0e088c4698b2480d33bec05689d30e621cfc03444f582260e3c37e4069865e270c0b689cf13ae02b44e981390122023c03480930e0e331411690450ac615dc4e584f50c02276c61f86c1135e38544034efb815a274c3ba879b1df53d4618e8b731996007c8074efb99a6278a6c6c64517a134261cf835899c70e641aa48198756206266ccd8d101d334e43d882099a307cc1174cb189120814648c59318ef036c1ae4c6585461db2622c24106d92df600f80fc964b04e4678487b82da273c30989c2815b21ec4f180ad13ce0244047809319c62df45928e5298870f644384b7d90f6278c05689e719c602c4057882307b231ca592c34d1886208a43dc87b0dc22c9405689e713ae32c46328b7c988726ec1ec8c4291d7007c0f88b7291a715ec2bc88ea802f108400b487b815a0d9c4f3448d88423072066c739050502b60498091011e33447298c9113be028c49380cd135e0df405689b3042221ec40088051a26))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc8878976a2d7027466d914aa2d3002452540d5901e17dc2f980d522cf336c23380989c0b381450f4f7d9efa28b28b2c3851335458e336801d003237128b0cdbb022e12cc024515f88ca12ea8aec0d1023544c655887ad155544be28a8560a25b1054831841d105644b25fbc31d17ed44b624c914b225e103423c913122ba26ac8ad912d0be5457624c85fb0afa125a898c49922ba11e44d59130a2bb19cc2f9915b8afa15fc04c5131a26217ec2fc801d003204e46768809108625b4488872f197926ae00e8019135612528acc3131fdd44b631b912ca2af36e44195155840a09ea8a3c0cb228d45262be857f012d44be232849697b720fc5258bdb1469418e89780232292418c36986ff22aa006c0b081bb0bf2336c2758492a2ab0cac17a9153853a080a831d149225e12648a981bb20c5454e2fc816120c545268979148a2a3291c51c8c3113d9453e17c82f10ed9448e8918ab6a29b0bac17c87faa293008c24b84930da61bfc03a850f2292452e0dd81b30bf1452600f801b0272059417885fb101a080a833c43320cd44964f38a49140e29048928a44a28f06040b251458012292263cca81155a31e452f514386262f6a897c023225e138c2495141827a04fc0c380fca27f1b04389513d94d61b04534513b8aee16d289ccc7514d144de8399135870a0d52899ca3b0aca28e22fac023003e15dc89985f4a25f027420a91350046007c20684791812124c03a81650bf217ec31b865d0ac644ba89ac415013a008c00f91312267059403a8492a207440c53351318ce617e2897c83f223944b641f9120a24f345c893512b953e29dc54e8a552253129c4e751278dde32f45178211142d44963bb8d12a2472abc7fa8aa8a24336f455c4ee19dc22aba88fca9f0f5a2a7288ecab914e2443c54d511b955626645498a69145a413453c511986aa0d6c1c480faa22f2ae453f8643153144168828a76a22b2a4c3218a78a2271c5c52c84a714f5345e68b8a9f0d822a72888ca811536257c538510f8c26162a886ca7d0c862a5a885c309059d442636c880ea20f090410151058c862a42881c613152144061aa835b073e03ea87fc6bb0ddd43f636c806887f70fec03c50fb8a2a124a87cc07909d637327c9d0071f2543de0db81b107ad43d65558609150d43ce25384c8a1e301d403b840a915315f445450ef87320d72876c8090d9a16e42db8549192543ae0e0869121d3069409547b184761ec43894f8184723e02858c01b2161439e20e844e819b0c3c0664ad9963234d42c98ad90b15439657484030c52188c4c1841502c21124226838f03b1438e652858b0ace29ca83bc07920e641da870cbd30b69437e18d8806a1bb202c1ac50db844a0d7286cc6cd0e6a1ca270ec1451c39435e33c8677016543560da832507ae365c15f82a680db19e433b90d504a201b440583270fb61cba036c25106ea01b42d9824ca1ab0ca400c82512015434e19380948297223c0a550d18226433e1c78372a19b1f3c42350cb886210cc00e50c9848a0dca6edc01d0966376a863c10f06e54316279876a8fb712dc024406d80da0dd480587db211a42f4022406d886601b2861ccd90e552af63668abca183046420f8374a15712e420f841d215542fe0df8692a17b12dc39750bb871a41d285cc249071a1ce485a50b7822e423285accdd1c7542ce0c381d8a163006400e896ea15f045c2bd85bca15b107c09c831d070a10746dd8370a157006c84e50a98faa1f4c6dd50a78f921f2c6dd50a5914621aa851c7c7109542862799044a13f0c741c38d48a13b12dc25c80190091426e00e80190036009284cc31d070e41d284bc2511d4a16f284ac4e10a9e145423b509387fe0762848c18f01f538963e787cd1c493f562668fd509a1423e18e83871a3d423636c86d70089422e5b980fb00e608ba844c37f009604a2843c37f0096098a842c53d0975420e11183588fb71f6c3ee8dba9bb7376c2bc85bca10310ac426502b8cc240aa83fc323064225ba163c51f058e1134224818b075201e416083d3079e353c0d4832d0c46059a163c51f058e01e40c28e1b07a20b9c195878b054d3ee63b7876b04020a927aac7b51f711b8e3718f54a0fb0e3c5c7507b8e723dfa83cc42d108e1f346dd507781f20d5a83ac24906e1177e30485dea0e70ffc1fe8078a0e317dc2f9815b20df13ac03c506d8afa15fc48b4d8f87f2363a835c4070482011a718c7291c621caa834c60f15c50a7e14f801aa0cf108c00d50658fba211a831c427003541861f883ef00f1417e1fd83f900f1399e3e187c50031019e0338e66a007019c801500980ce40227fcc0671ff14016033900495ab019c56a401380ce004a759c0671d6538960338e248f2b019c3ca4f4580ce3d12758c0671d612f960338be48f4f019c3d34ea580ce3a9274fc0671d3d373e0338dce9baf019c6eb4dcd80ce373200dc067003500660338018803b019c00e4ddb80ce376a5e6c067179934ae0338d2a95cb019c5724d9180ce3642654c0671951261e03389869787019c5e14c0780ce301a5a9c06716a530260338c0895d3019c5744b1180ce2c42029c06700a52c2e0338b0a80f3019c03c4acf80ce2b3a82ec2b91f35416e1098b1705720d0a82cc0670166006400e801b00921cb282bc78b0edd41561648232a0a70e4c6fe4ee780ce) (q (ReplayFast.packedGroup 6 0x125c14fc73d053d47ce8d38a68a39b474453f51a7a39a2aaa8ceca5314ea2a4c4288a949ba7374c5fd429f982e0a7a66dc10f1b750a7e604829e9933278c38a45f58aee196c2f9429fa33a125c398873f19b60a7c37f80d5193217d431b865b234e00248b48a4519de290a8d3c3851a2b0c746fe8f508beb124c03a91770aee17d42fc8dcb1a2a16f41ba84bd013e094a47dd1a711a31eb436089cf18ea20ec02082e10a66069c43688fb11a2195c2098be1141201545104c99a33a125c3988cdb053e11e48bb849300ea32648da91bf0c6e47c62fc91f102c946fe41d912d0f5a2aac53c8a6912be2a4a896cab114f62a544af8a6a9933125c249851522ee46743988cdb053e1bfc37b80d5237e368c31b865d193247ba891ca471432448c02a8a309933326400d8019225947c62bf85f2a3df292c5598aad1bbe28d48f6c313165546fe8df91470bf2197418e838523d60c1c3fd8cd91ba2473c1b951eb816636ec1b951bf863a461c2e591bea3d316dc2a484bca3c345c48f05189948a31d452140d181a2011273ec009147d336e14f919d092e0354398873f19b531e65598aad0d8231e266dc09d19b639f425e8b5f08f2124c28a918896bf15dc5af51899cfa47a45b28009231247965248a3f0c2628e28dacddf223939f60dc8e7ca21b443455b4e7d836217e26efce7d14e10a7e24b86f701aa45dc6ef876b0ee207e43e1829f03fe46d48f28374a3d319842fc81a90d613f8e2788fe2a3cf0a54180c301059d47960dc85f89fc313c47f051e3863a338a8f0cefd1dd5477e278865d0be54676415919ca3bb067c0a651d9901a0dd405991d9008d46768ed919c851f0f041de82dd051d476e33a80d51091474e59b893497070e345c14875830621d28cec0d5233a197c424519d81aa46748e9510f80363c64676910f12fd46762bf919d10914766406824b06e9467623c8673233a45f28ebca6914c230dc5264d81831a36028e9c4970dee474c40751d59c1e27328e9ccf1064e0ca448d897b12fe25dc7238900a3a329d43098a60a2fb19cc8be897aa2a3454450f49a7a14a08521b4c58f02f6162a126c369049a269a8e7c0c9008947363098a92a3970e641ac51c98ed60bcc3b851c794fe29bc5198c4f1401471610d8202a387057c04a50d38652434a8e0c35704ee0d6a8dfc35906b6110c35a51bd87be0f028ddc37706e546e62dc80c91b8946de36e829f0ed946d60d8815f06ea07e404a51b38f82312a8d8ca7f155630dc52e51af86de0db4022824b1b7546b60da914699330c1c64c51ab8f96468a8d4c23f234145fe1c2917ea34f28545218055145946961088a32a3470c1c3fd51a1803205928ced0cd0035466e10890fea32719742a7501d863e40728c6c29b0ee145ae235916aa31729c46528a80892b1cfc24a5063901e0cb41958dc49d4f3a9c53b40d5882a035280ec32b046126ae18f901c81ab03544d586f720c6453c8c580230796274c0dd801ca2eb291c6738a30879715f401084f30795418e8ce89ab2316418c06a86ff08f2466c8ba8c07004206ec206873f2326463432e8699229a00728c9c5ff063a46448c95175a33a45d28cfc62500f146768c590630376197c339801d225e45328bac9ab20c606ec8ba519b8e6226aa8bad175083a19b400d519994de159453f517d812e45f2831c0d5231600842be9062a32b29ac8ca8a70a327464c07d838906aa337c8cbca6f194a29fa8cacff514d1464e1ad8cdf15622aac7fa8ab8a323063c0c8835aa31f0e1c5f7518d801229145218ff51495462e60b80d4a313002451c91330b1544de18e9136a30f0e245f75165863a45928c2d07306ad460e124872ea2ff00245228a411492381464a514b8d6e1cbc68b506388ce0f2e1e585fc93570354421c51b09350f2e0c281b302c903568bf81bb1356035442186f7229e452c831840d22ee0f2a8bfc0d5135645dc8bf501da00e0d6a1e5c3cb0a9a007480e51818f5620f28a5c42b1355210e4d580d520c6103424c914b204245fc8c083cb1086153400e917a87971dac3b78809079617ea8c0c2f91586025a8bfc5f30bf220241e58770a03b00648bd419d833a2b8a4d5c0d513561bdc8a79063203a06ec4e9801d1bbd458e2bb9162a2fb006400e897f0cde197c012895f1e31407606a89ab0dee418c4548dde9b4f15fc6d380189bbf45dc8be84929357418c06a84992296377c4d5915b0be6274c2a6901d00ee40c24d5c499135600742fd8495101245f603b90449bbf0be46ef9030a2f72f3c4b740d5882a03528b9caf522ce17ca8b5c3251f1540862bf9020a25b25fc012891f1986245a06ac82b01a92f6e52c8a17154e29ec8b989fc82873fd4521831307be3dd41a640d5a25a1cf489686ff08420354831916b22ea45ec31b86f70e7e1cc40a185630afa15fc8368025186e247a0a1d1770c6e10748b5840d101e0c4419485fb0286059403a8493003a19740048bdb149145ee18e90ad070a0d548bcc54d0a7e10dc3fd5175883a196c33690b1003a006481a90ad12361cfc4f340d5a2d644b437f906301aa20342be857f22ea24044b9897f12f6011c022891b07be0c4c1b88c31071e246206ad12d0dee418c06a51778a1e119c2495175a26e0e142878bef228e17e28a4d14919e145ce2538d02a2e300a4496516f8ac615f42bf916d92f6) (ReplayFast.packedGroup 6 0xc942bb83d1079e058c2f5917d053a359427a83750b9a03fc8ae85b4a2fb0a9c177809706ea434423b80ff22bb12748ae89cf22f9376603b8dd89ac71b4436980971ac546d6012864312ed462e63e919c855317cc4d982a8a25f210c2de42a98b7a16d408985cc853f0a7c39f912f1b46157c2ae847302b60aa403c48d191a23fd28bed17d1459457652c8a1714d645745174f718b823dc2897c29f0aee17d44d98af5225e16f28aed15d13f945f650a8a5714d227ec8aec0e921113a2e0b18acc853f188431280790e7e0a7c154c415061a418422683251d16073c16d83cf22ba0a5c15e82a906e90a7e2bb829f0b6a2e6c4d985fd02c644ba14fc62120c2105414f515393662eb4024512f908640ca890c2c907a5210e36886d30089179e55489cf155d12561ce899a88cf41cc16743038afa00740b085fc86030c04421849486031cc406ac4950a36035424d42a98bce094a06acc0901a90a7e31286a51e8601e206ac301053e119c2be83030bfa008424a818502ca06a428d807908ca008c37f80d505522b0c56e87e9057e1132154c5fd030a05940d4809b0a3601e42ff847905524484186844f059e41cc1c78cdf238d44860c28dcb0b7944668908a7a87f31a9c22643018606035439e88490606125428d9177092600842be85fd030a01e488c830107f21e9a88cc6ff200e0c7c88c43018dee40cc37b9177092a146c18184930afa17f40c28079231a058406a85cf060144866528a6aa04344fc38b84a714b12f6e2ae91928603146c31a868700f2124c23291770e7e17fc23c830d20c20c04226801d0d4e075c2a7918b0f562f6c42a883d11a23f865348ca514f136fe36087149aab012402285ba91f70c3483082ce8bdf41841e943038606125428d873d0935179e17790208bcb0c746aa430398120c0c2f285ef2336125428d86350322062c06a92008bcb125428d83030bca17bc31b85e70ce619d48978dbe8bcf126c23c873122f90c0e24a851b0c4a01e434c85ef22a6179423c83030ff61eac2f3865f0c6e20ec89045e78bde454c24a86990a36189403c83030ff61f2c2f2865f0d36035423c873f11f6125428d862500f2179c06a832505b517962f7846b004612542f2851b08f22b0c56e8fe123921eac8a9919b003a46d48228073057e20b431a51b58cea18dc14d8ae9107646d22f7cc17092b12542be84670bde17ca8cdc66d0ce200728a9c65d0cc2007278ed153152936e66dc8db7145d36e66db8e7f142d0b9e1e782e708910c0637f849120c20c0403c45ef892a119c2f78db90afa008439e849b00ea3c728abca671fde29da6dcc49508ce15f42f9849508ce15f401085ef1b7217ec7859156a2ff29b42b28a7c91f7198432d86870c6e173c901907323de215441f88fb198936e66dc865f0ce644bc24a857d08ce3c2c6dfd1a5003936e606a84950bde15f42338f0b08d612642fd80211b7236fc0bf919b2406112c903873922fd480e32e9202a40f1d14902c30f071a111a8cdc02108ce15f42fd8dbf02fe3c2c6dc84790e62466c901c01d24030c1c22651f594460844505516b967e08f2662ccc514b1408617482cea03b0fbc180c29306013cde3dd890d1e6d3f8e88f883a998b29ac5538cc314f51da640f85928ea7084450c45efa2d6125228ac53f0a9a1fea24cc57d1e163f8c8e4801c892b125439e8496892b125406a91f50ea640742f78515093117be4dd85ef23b5126624c880b0ed240846624769901617bc3b44499a402143c90085ef064a0f5c14d83f100f1125680e86370ea614548fa80d51aba126424a807500ee143c8108f0b008e011404b809922ce45b64058374a2cf459c87c8ca3216135761958d5c893312648b68744a40317ec8ffc3c70ee1476e19591daa03b14542f9850f092a47fc3a991f50a2a41c414d80d507de0f3c5ea901d240147fe8fa87530a2a41c414d86f70eda1bfc8ff92018fd20b3a8ffc75323ea14541e28b60a38b28543d68a16a37f159459551bb848247123a9c753092d46963e791a28ea714548fa86f700d21d4a8cdc6370cda19748bed1bf236945ce41c87168ea7126428a91f508f245cc31b875320423c2c48b896d22fa33bc4b7517d815e45f287ec045008e46ea24cc515093247d44d5c6d50e39126628a916d23ea12644d58739204243f423c8dd0a2db47d428a86f70e39145624b873d0a29374648d8911120a466c4b645eda34a286a28ac4970afe203406a8cc523ea1bfc28a90fb22ee15dc2e38ce11ba1145639886ff0afe203406a85ed198a47d48bb8ce1092614542bb8dd1901a20246e88da28bdb47fc2bf856308f245b42bb89ab23fe45dc2b191f508f226ec2f691b5223644b43d6919d18fa29848e6858a8bdb47fc8bb880d0bd947fe26391f4a3b70a8c1eb49ab982e26aa8b7cab9155629fc558912914b9374632e8dd0a2a7184c53549ab9356125a6e8c01b160a374417487faa21f35dc5714ce182c219842fc4b05a2a6006a4d5c6ff23ea03544d59021092601d458245ed892614548ff85ec960b0c7c1f68e9b19c117b68ed86f723ea408406a8479101e158c8b788490ce617b4582910ea3ff197c35551678f8243e24d5c31f0a1e126480386ff079e2e8c4d5816318be0a6c14b9166a3fb09441b651fba39e403a8fcc5c516e147de18e838b17de203c0fb899aa3eb))) (q (ReplayFast.packedGroup 6 0x273c41d8851093a18dc45b8a0c88bf234418e873f08be295c55383850b2e29e447f87b30f6a195c41288230a161dfc3a688f9107e0efc32a817113ad23e63d989551332275447c8e268caf29e41ec83e107c60d541ab822b044641b432b883f0c6e195488a89d7227613e462f85f68caf0f8c1f089551332275420684111072389c7208657152523fe53c883d107610342078411222a194c32b88251046142c3bf89d711f31874534465787b20f841f183550896275c11581d509f201e22cbc31d0aee33c436886d30df247ec86e445f91a21b842e7845f13b226744ac8a590b2e29ec2538ec3223a190c32a88ff104a208c28586570f7220e443088f311f2242c7c287850992017c16f861f10060c6c23d8c988caf29641c2865691ff29644ac899d13b20c741ec83e107c60e141aa82050456195c3dc808d158a22f457082ff09f2375483b89fc8caf20f48108d4d081a352a2cbc31d0aee33c436886d312da045c1c2900e88bf173c3d686c1139e31d47fa87b11076010424e8533082218dc45b845f104a208c285877f0cae21442cb84a9127a26f4595831b13c5195e20889c5128a218471388ff0c32195a22fc53300821b043d683af07622cac3af8e8d0b2e117c26d89c5115a048a468ca37148629143d689cf10a220ec24e8a3b0c6e22de2bb88b719e11bee37d80d482870a7c39f85cf028627944b28aad156e292c8b48ab91566287451a831307be1a1c1bd83451656339c1a68e290b0a3bf42858eea8287173c0a189e115562ac48f791448287448c2e78143136a287c51792011459050e2e781430012339c1a686870a16480c8c489b111a2285a8c4c3df06260154714837b1fea20f441f8ba7166e3bf44ec899d1f49050e49c89b9146e290c5038a4523121eb40a189cf1076214424e8533094218dc0d38a3b13c615dc18b85bd165603fc08980bd211227b2901ca1524062a9a903cce71469480e02a8142a40300248f7c68711a11d9683885f9101a1d941ea42c187de0b041e7429f853e1e745e6815b238f41845e2c3251789467e8c58a5ca33b1eac4b68851123d462e526861314a545ee3398afaa2cf29742538a7ea2431f343fd4ee78ab61fea14fcc09053d1d8e19687629ac70c941ea4ba38bee17cc0ad84e700f124162ff84d30be50d3e0b18af505b60f442fe913b0322144431a429f86021cfc14f834f0d9e357c03890b1120a1b3c6af80712162058421491db0e0e168e4c9912104590d3e2d1829f0d9e01c439f83011ac60c7c383822b0446094c5d181bb0372365c1a78372974718dc36780711abe007400c917b081a459c0ad83f71745387e1cd90769ac71b3c4d18e1f0ed9241618f8707044624122f3c0191dcd168e14f86cf0e7e0c042f387070456088c18f8d630b4624165b0857d0afe02522d1c6cf00e2094c18f8d5f125600746dd80192136239c482891f0072129c7618b610ac630dc2d18aeb12fe190c3d587b90dc63c643b590f910c244ec2f883f711e63e14267804b1daa074c07c8192a2fb159444845e7853e1b3c0388d5f0e7e0c0436785e70e0d2bae575883c8bcf264c3b687710f5620f4206917d0bce058440683d68bcf13ac4c9917d02c2179c2fb8e1b0c6945f64c9801b045a0b2434b40718f8a01c289dc621233d433e2e08f729ac715dc6b15033936616f27ccc01d1b763e626afc4f10f861daa2f3c161224240aa14fc5e714be1cfc50e8ab3155a25944f2829f0c6e357c5408c79094e34fc11b80ff1e7a3b7461b87af0ae2278c0828a031bf710548674d5f8cda19c485883252066109c36886d312de058c6af900a8bcf0a7c39f85e7227637ea8a9c417240144ee1978637075a44ec32e8661223a29a453c892b0aca0b445ca883f1332275453c8cb90346132a6fdc5e7053e18dc6fd511d907620fc5e887ad13b2256452c8a7b142e3b742538d3f223a30da6fdcdfb107620fc6628aab14ae29a45168a7905ca1ecc2b28cb91916068c8a9861d13ae3cbe1f28f2ea2a7323441280eb07ca275a6fdc83b0f5a33122f3c29f0c6e196c6fd85770bcd44ee41d91d511a61eb44aa8aab14ae29a45498b09234e323c73a912fa0ba20926fdc83b107e47541728f7d11a61eb44cc8955155629a45498869234e37ea469c83f10760b948ea899d12b22ac452c8a6b152a184c4698c8ea23b068c40085711931446e3dc88729ac740cc36886d322a622de857912e855321cc45b82fe853f1cfc14f82a91ac60fb418f8415070a405456683cf16ea0d5c22581630456088c07d812f054e0bbc1b94d63a2de358c5568a71153631e452f8a81146a377c3098415046e129c2cf8c3f01fe433c5014d63a236358c53d8a950c8633126b1c7ad139e31d48ce918b107614cc8e689c5128a28345308a4f144a191c69a84a113c50aa62bb82a90bcf0e1467886f916e90aa614f873f055227944b289a9155a29c45598a9b143a297c55c8a350d82184c69a8d87104a20841ec82b90efa21ac6238325082a0f3c14381ef10ae39dc23d911c83df081c18a823903dd0aa614f82a9082a2abc55485e718ea127411b913b21a21732154c577053e1cfc1808d6305514576276801c9ac717fc6ec8325082a45f441283d907a245740b18d62a2fb25844f08a9914de2aac5588a1b14ba28cc19f87ad139e31d469a883b0942191c4f1515d882a) (q (ReplayFast.packedGroup 6 0x2b747d783990fae0fb483f82a3205e13ac908857f1759484648f8043008e45568aa8b18a05f0fb418f902f00f141fe18f8f93079e13ac20691810edd3e4e18f8f9300f13ebe6ec830b241e22a483f8a5714d22aac8d38a2d0912162c4128faf0b2541fe14d80770d7241fa56ec3010c6e482413c921715ba44ec03c88a915ea41c40ad8917220f202490c4add94d2295c555848905360c2c56e921115ea441c48b521185362b742ff858b1002484290bc30104f218dc90486b904ea485c89d807911522bd4838815b1012158c2bb8b4b20da486448d88e712f625fc0128ef11f6635dc5ca8efea4330a8c8ed8f5f0ed9485e35c827905360c2c56e907ea20f1b7410d832b220d485636e8071003541fe830907f0fad484e026850509a1484666f907f859e1d8c102821b1632247a13ac30104ea09e62af907e84eb484413a82792011483e1fa830b241d484618f9007241e01e489d815b11522bd41ea82a3008a011c5a8520f8536089416750e595d20c3487250c59bae25cc36d90c4a41b15dc0b1832d069e2e141eb8671054200626ebc6dd0656375a905c32d069d12ae3db84ab0e21482601a8744a407094c1b952018156029c34a89cca3f70c948574ee9a00e0c7c20690ae9b1f0064774448b8d221a340cc887311de155c24585050dd50fee8578d8f07f547be5e88e27107d478679d8e26a313032c1ad5149947e44be7138f398c3a3ce2891d007063e42be1e883cf02b642ba75aceb5107a0b5c170825e9f7b3ef4358511d8f1a0c0483f412781fe049a88ac50b0dd543a6839831d082a40541e790af853601e283fc78d09d641de31085209f671e047d98f88a0db010401f8714a0331ae47468d77169620e40d3903d0e2200fc2999018a04326d41bd8f5ca0333bfc43e4cd195d241c2664c5091041326e1f38c9a993b185c64e40d588f2332406a42bd857a33427d2cc8f0c262c2423f912e9dff19545628ae11def1874758c58710493a3624587810dd5355e42f88cb107620fc3d98e2707d1241681d880d1209353664a8cbd179231ac4e78d771fea0ad4283817d1d95352e18e903a9a1f0c741c2903a9933273c2998c7518fe31747fa81a705c23b2c0468e95115531e6146875e98bf23cc80c4b0d84223252482cbc9120a2c324d1c3850abe1fcc2ae9073215a112247fd0ad06dd23e62af807891af290c3d68a4491a323441158ae91dfd234616487910d9e088c00984eb208900d6604803490b31e6c311882a8bcb08a43678eb10e0d0ebe085804486b30c7438383590da21b4c8fd429f8d861c420a1c3df069a1dd41d74035853e1bec0a186cf0f1200d45568a5f10b21c1c1158223208a13ac279807920fe25bc2bf815901ee29c406c80ff0bca45f454048599572292c39f87890d9e1bec51a831307be1c1c55b8a1d146a0dec6ab40358df600d40a187890d9e1c1c14f8858916f1b3c67848598d9e08ac3c4822310b220f43d5876d229226ba42cc6cf0f1241142798d5f081a21642bf8cf090b3025404b838523d50efe0ac85f6806b0a7c0a187890e7e00d41df8ab4833b2184479819c877f28c4523831307be28643678055075f0eec41e82871a1d00d614f81430f121b3c6af873f0df600d20f4c1a5075d00d62e781e9006a002434383bf13aa26644aa8aab142a28b41ef8ce7069a01541bd88d70a1620f441f8ba71dfa3e921dfc6cf0b9e0efc4ba89b1143628245028a0d07be339c1898ec30b2e1eac3b682870cae0f0441c812302e234fc5cf80be8b2f129c41e8be10e2e103c20886c510b10efe36783bf0b2d195e1ef83130775165e41e840d082201544da8935144228942538be11d86353438b86c301fe08dc4f1837302060e3c4f540358d9e25f44dc8a371486281c51d83bf1d86129c6a6883d10761c5c0d2803483d3173c2ca8597134a27845558a4914362974519914503d20dec3438fd71402012c41e883f174e1ee443e819921d1165e2e7859713aa28545168a4307be0c4c1bd80090d0e3f5c4fd8c3119ce0d3446b850b23c1165e2bb85950d9e173c32b80090d0e196c7eb88b70b2e1eac3b584f3136642bc2de8119236e011245bca0513d20f7c1898c311415165e41e80550b2e28823a6c37b06fe27aa2cbc40f082201544da897913d6012c2cb883a8caf1b3c1df8a1f140e0dec51b89b912fa15dc41d883d0c6e103432b8a3f0e9a27b408985bd1366472427a474d8c8a069c1bd804b08be132a32bc1a7137225f42ca85cf0d0e3f5c4f6804b08be165e43e8b63094a133a22fc23b1ded0efe3d589a30ed90ebe0cd812a833b133426785010ab1050e0a1829f0e7e117c4f2896513522ab455b8a4b15722acc50e8a5f0b2e31e4540823b10a21ebc1d78657104a208c285877f0e9a0eec1df880502e2067444846579502129c18e83d907c20f8c1c28355040a08ac32b8a711bbe3f640d28c368caf26a44b289e5158a023457088bd09f20bfc83b8dd514050ebe540823b046e292c4d4896513ca10341d788251046142c3bf865701fe068c1b98ac506ee0e245708a0302f605dc5ff4657894e167c7008d3f0ae2069c4f143af875e377c59545978e7e195a22fc1430e7e117c1c2859722dd117e0a1829f0e7e117c5548aaf14b61eb432b885114f90ec61f083e307623a347134657870a165a22fc73f08be285450b8a090f5a) (ReplayFast.packedGroup 6 0x686189820b1a32201c73b850b12061e1a0b7ca6f14ba2aac35c8b19069e0adc2448a4913c226944b087470b9e068454c86450c8e05bc6fc83691cc505be402856b114207740ef903d10721ee41e183bb10da05bc76441a194de297455586b916320adc4f089610e8e173c3438279034201e428581691cc50096070815f1cce18dc90482550606009414a85ff23ca23546b186dd1d2e065434586451e76184c30b8a69130a27044a08a231aee21cc48ccef1188d1a2e2e78a9314ca27344bb83131de240640a14295904a208415c8294804b399c180863704f244ec03c83bf02d21a1c31b868b004a3a5c0e481550d5e17dc4068577181a172a012c63712fe246c48f802509120f7c7b88bd712311a2e2e78a39143e24e44be89b9148624047788fb31aee3a5c6239019032a2e9c439430382be038431b92090606342434588d58afe17dc2f9815920dd1a2e19787651cce18dc12a89770c86191432388d5239a358c2bb8e970bee17cc0d981a909d641cc34548d584aa399c19789771e76209441083d905721e0446a821d0642338a74bc6dd1abe086e10d801a92ef2a4c529894d14ca27344c889770d723ecc24481db18562c643c1821511422294748c36910dd1d9651b8a3923ca290c2d487651049342690480e102be399c31b85ff1a12209419183d904ef3a442758079031e09dc8c84e91864615fc2fe80cb238109de13b835698ef081463b4e6780461b6c8504d0981c217fc4129209065e057c18188210eca0f8c3c082b907b23424322864711aa087419091911b4f0c8410e910091ab245c01c88e711aa443a684ca53129a29944e6899112ee122462381db1cee162a3b2c781146e28e449c89b90ec712242c9846782f24172181c3010c6e09e489d807906060efe2bf83be860718dc89d88a9060209e403c8303004a119c3f386ab0d62074c2e544678dba357c190821d236e072435783cb8b9603e4684402592fe245c01c891f11ce235401284890d723ecc6bb86530dde3e2415b8efe860744ec2bb85f7030605fc5d5421b8f8a46da0afc0e10c6e00d4904815f15460c0c01a8a411546440c10d8ce714550c0e52089d112a20aac3a38a67053228ac673834d1936186c7a44299861601cc11287650bfe337c1cc8bab186a0d7473380fa852b2094410878105321914323829519ce0f8c51689b5126a25e4887429592720a5214cca3f19ce28a214aca1f12fa26e41818a4282bf01cc0708637079637640af911702cb15dc2fb85f31b9640ca0afd2091bb222a4039821b052a05942bf85f71b96057c11f8da6852b1b7414c8e971abe1f1400d90d32375086e6ec88a924120c2c03b8225043615fc2fb815f1b4e0a54233421b8436358c36e8299064246ea10dc22519be086c3b143cb879603849048e9100e618dc7c9857f0bee477c6e5815f23513e4e31b88a900e6059436e8e971abe1f9c3e286b1039e006a0b2c91b012a240448b831302ca1ae440385630bed086e10d8299059d3a4631b8765844a0c2c0398077073241cc3d48c3523ce0d746d380fa87970aac0708747241209542ff8765079634664b089a5155629745378a330d72122458c858b041615ac2b488571cee331c48388630b261e1c0749212970b013426843cb8bfe0c2c31b882507b22e1436d84f30796357c8e4844d039e00725c2c5ff061634640e786a71cce1fec5c287c30f8a006a68cc30b0bfe20941ec8d189ccf073c3538e670ff530d61d28bad83ae11425c2c90119ce246a3b2c5cf2412095407082ab0d0e0cbc0d082250616337c3b282cf0db60a546af87a9003906864b089a513c22aac52e8a6f14921ae42448b19194a162c40288a103ba077c81e88390a6e1ee41e181a110f91d96112830b0c6e337c1678299052a1d8c2bf87650bfa13c400c87a9839e2eaa3b2c32323111d8e02180470f51038631b803501c21dd43c78d9102b617c41a78aa28be31dd441088230bfe0f643b2434f955629742d48a6e84eb062435840e1806a03845519209132a18dc038830104ea17c48819105104a15dc1ec834f20e21d8c15182a112223a440b1863509d617f23b1cbad0ec618d44888add89d626ea1a7c07705360d3a2f8caa300e209e42f8913b00f22bd4838815b220e24422f8c071053617c41a785ff15ea17dc8ef891102c248521a7c82507b223ec3b1821b122109d6551863700e2483c13a9103220a20942bb83d920e241fc15182a11222058c2fe8b85069e13ac0c780788607361c88740e195ba038452b8a691556469c24488250b16164c1ec80db02d608141a08c3514590386904863715ba3ebc03886b920da0c0c07090710be20a8c7c94d6392fe184c4bb45f1901a20243b687710f5617c441e840d07ad038635c906d169618dc0388d6305460a847c98e910c6a13ac2fe8163123625fc4bb891f11ce25ec3228647163235dc778820b01c13e4e2bb857f222e009448d897f209a25da748c18f02b617f427889b3069e246c4bf897712f60254022904d0b7a426a1a7c32d069e3a4400c4d638d7241b431b8071175a18d427589bb0ede1dc43e187c5101217f40b18161123625fc4bb897b1f32413484d4bad82b606446b14303a41218dc56e8faf00e22eb457a9071101215dc18182a323690c0e7c984eb0ee101c636d84f31abe01c41814bada4120c3c35c92090c6e)))) (q (q (ReplayFast.packedGroup 6 0x2974537834f14921ae45e88b19056e20fc2068123067622bc54c8e750f0d09de06a8025006a48241fa827713aa26644aa8a5714d2290c0af883b107e103417284110676469c5498f9110490fd6197895113a2265452a8a67107e103419d8a911cea3e9219dc279053109de06a832f004a1ae413b8bd106763ecc5a5906d107e47541fa8a651472119e0af91e087eb20fc7d986b918561e0c7d291488677009419d920882cb0c2c0b242778d720cbc012920904ee0cee13c883f081a0a66187839920e6112213cc55f223909de52689bd130224f45298e8d1f4905961cc83fd0891035601a816514ba29bc551834f15561ae458c82b713c226944b08747004a2f4441d80d50f722a6473a878712062424439886f03323b020b2d2090676009401a827702ca295c5348489107620fc3d5840d1bae448c03a878d21f20c0436d8279122e469c9068fe084ef0cbc4a889d1132a299c41f840d224613e43c6830104f23e945484165a412059413b87d681ab035441f82791dd109de35c831f163208141f68ce282cb009452689bd13021ae406a8d7717a220fc206912304f203868cf848b14a5009601a802514b603840b28a6c83930c741b64165955e2a8455a8143891232f2070c025156a00d45508aa914b629b4070814314623bc452383df09121ae4412861b0dde27744ae87471342173c13b4143804a03845238a6d156a296c01a8aa1155227744d0895d0c6e0a6454b8143004a482401a895d134227745548aa114b62ad453680e1148e0a6454b863702ca399c0e442998d723a342d4878306050726180913b0391059601280e1156a18dc0398299221a37640b24299a41218dc14c41438fda1e3c0a18d908797122456c43bf8b26162c0758c6686771e3c90743038c8a191c79d91e1188e446c41e41c984f201e40e483bf12e509de24486b91936082c6238e7711ca201c18b8adf0942118c29784de842b144c2f9416f945e0f7c522415f8f063cca012c025006a345c2e7815f12a227444ca8a9d223e295454f8aa314ce31d44e788511fea0b8429984a1034e26fc43e8887115a184c64788250efe1df41d884db18f1057e01a80251a2e48242e7815f02de08544b089a513c22aac5588a5d14de29241a78c75139e3fd458c848918ba1dec18142159a2e095464882771a2e3244746832f06761d9410a86450c8e3cec8258c8f16fe27644ce8aa70f06443a19dc32f1922345c12a8687067632546358bc9056a25da19dc6871922345c52c8b191856081415b8d0882df009401a8d17241209540b78961134a27845558ab114ba29bc1a78c75139e3fd458c848918ba1dec46a416f992205bc13bc29504ee184c52c8a2f18563bc42cb416f99223a341d6832f02de08548258613191e2dfc4ec8a59104a12242338768842b2a4c54a894d139a35320b7c32f075a05bc30e821504ef1ddc7b38c2b137a353452b42159d1a18dc89d8af50d0e173c4ec899d12b22a9c52c8d77163230ac15b886b2032228c5d382151dfe076c53d896d0aee2e8a0afcd17055609dc0af8961134a27845558ab114ba29bc5248b190912317463a89cf1fea0c0e17081dd0a663b2c450812282bf0aac68b85cf0676057c3b18a93152a29944e6830282bf0aac19782250eca34241fa8f3b0c26057a19dc2ab1a2e09542e786871a4a0f2c14a85970dda3d9c1a688230676291451c897d137232645214d258d0e0aac2e782251a130cbc68b825507ea25dc648ca6914d627044a08d4c92ef25dc7b38c2b137a295c6a68a5892ef18747468777103e27644ac8aa714b22914623886b203235dc58c887911463dec10a831907750fd65e48cdf14b229ac1cc8489192109de1558d170c6e09dc3438dd907ea1d8c4b089a513c22aac5588a5d14de31d44e78ff518ba2c6424488d585c2077476589bf114335141b44763852a184c30c815f9282057a1facaf500e60c7c1fa8225220109de2e78277134a27845558ab122de165463a89cf1fea0b8429981a710f909de1558d1704aa173c13b82950796165c41186ed1ece1bac0be83350a0e201c2c1868b93823baa2cbc7770f02207c4ec895914b229ac244861d17ae2b8443288f1009a3f521e5ca2d145e288c4da8303a0323fd214acbc9104a29645358a2f163212241a0859284ef0eb40398637063e0fd4112816f0bfe2bd4880416f865e2f24410882513b2256452c8a6b0f021d8a012c637006a00943ba87ed0f1e36440b78aa314ce050c6478a9082df00943c68d910f1e1fb43ba80e1006a482412a81690c6e126c0a1816f069e20841a691e482df3d9c0b78765104620841f0919f02be2a4c2d48a6482bf191432386130c2e29a44c289c1221d050e89d86ab0d62074c0bf8d250b9500960708035004a2904551920914aa2a744ca89d102be0c0431b825514ce09dc515831307be339c61885ff220627e413c807903a61abc2e08a770ca6159440386b7028620e42cb4277804a03840af8e670c6e482401a8295220a15dc13b85f70be613ac03c815502b23a5c4884277a41200d45518e67052a440c1cc882507b20c0c19182768607399c488821d06ba063c6d34295860209e489d807903920efc48841c9843a0c8474b81c902aa1abc2fb8577079500960af830101c21d1c9048255004a25844d28aab14ba29bc52486b916320d3c15b816f065e) (q (ReplayFast.packedGroup 6 0x19d43e78dba92b73b243bb8c95179231ac7b391e507b20ad41ef895b14461d1418783990842112263cc9d9133a25645358a7b15622a54745912d148a3a342b2882109063cec5c58783063231e277fceff14ed3e4e5fd8f198ce619d4760c3251d813bfe52a88510f56312a774c9d5067626f2764ca6114ea412c53f4ec1885641e48284e97803600744884689953e2a9c54a8a6b14b229ec66284a709123e7434491189d272f2465e8c6b0eee3254017850707b205f415a83cf188e0a1c47287591f421d72748ce7514a93a2e78e8ab09cf32f245378a5d0912465a73aca9d14ce330c53b4e67949a293c8ac8a209b4f290c51d8a37226630da64cc91f173a24420d9c5770cde32648bd88490f9e06cc7cc4d578f9e10cc67641b38cde06dc0d990330bf935360ea86b09a4b0e942274d1987be2e02684c65f17f5126636d84f30931338e7c78024996346cc0124c998cde21124adc5651e9e440c8d3861323ca27344ad4c91821a0112622c3d907e60d141898a4a983b1ae458b89670dd52e8e50f837d13d92356574830908912336402858c840715dc2be857f20d501c61518202806b061c0c48356804b302401a8025154a2ab435c8ab92412297c0388a9b14e2184c2448b19104a164c10283d901b60d048778a348f5302f40774071804a4824038865d0cc242c452f8aad0cb62a04253863711aa1682038cc0900e1085641a845103a22f0a038c02500e2292c55c8035154a2ab435c8a71042a2a6c3098ce7104a2e8c51a4215988a00945388071157200d45528aad156e297c24482150f523dc454088cd1b451ea65258a3506260f7c5388c311405085601a8c450e8a0854839855f0d62368c0e784390aee0c742f98c1d211e138c059421587320c3c01287a9175611240ea841d216215746d1857723be085403c8225226d31e657a8c4692b71ae4403831906363a3430e8c4711ca31e456f8cbd12b53116012807114962ae42ff92070bfe00945388ab9006a2a9455686b9104a2e8e1ec87450732324257ace7721be2b7a4b7c4890ec922a624e8bbc80e3009401a8aa5155a1ae403888a9188a29c2454caf5174622a4830896f0f1a2b72622cab9154a37046224071804a29c42ff802500e22ae401a8aad154a1ae47468a35135225944f28ef10796297a038c3ed065e0eb40128ab9006a2a9455686b912ca27945388071174637045598e8d0dda2f2463582b50c3a3e6a038c025157200d455285ff179201c45594c9194be32c458c407187da10548748bc51aba147c0b1807112dd31e62418583100e0c6c18c8ade98cf08dc81e4c459856297a5d1caf5115225bc151832b1aba0f540d9815b1b223a5a5c2c32b07a909d63f6827517852b660dd8e92932f0bc41e84977860214824b9c3ef20c244ec6c94917860e1f1473c490d870a0c7403b91f10a8e1fec16590029213107422648d581fe08fa469c7a3080620d210ac577061e0e6422482150abe0c0429087fb229a138c3ef48cd8aa243ca457c01d1e312286830841708991da646688068ecb03a42c947638732089413d45f5910e22b41468c528be321945c24025981200922cbc38d0a270d3c6348b8282cb28ec1898a2481ab28fc1898a28804b00d4904802501aa05948b7912b1a2e144c4ea899912aa295c5538a790eee1bb463884df179231ac76e817d1aae311c105833515be14ce2b888068a27144c29984a71a7e03fc5de883f046e1034499453399de29ea289ccef14b1059606a8025241200d40b244df8f061bb414ac2b5104505967f182951a2e059426f8a57154e30b453444df9a2e173c41d883f17a21eac3d6840d13b226744ac8a5914d606844698c2b145e17d43ba830f053214343fd41658bfe0a540b28bc9154d0a56898883a82cb17fc68b883b107e1eb4206829511a6059489d434f864e311219dc0ab014a271425384ce81c3418485740d58e8e009401a92090b9e03544ae89a113ba2aa45508a5b156a29b45e880e11462068624486b916323a347788c9b0416311c43588e51cee137c403831710ae128423140e1956a29b40708a6d0d72291c5e88e8d02be27744d0895d107e10348f0833b152d038652d86b909121bac3ba883b107e1eac2068e8b218903563a38025006a482412a80d50a6603840d08a551546299c5208a2b07be0c4c61889f919ce330c8818fd714ed06863a385330d72144c4b089a514ba29bc1a78a4914662c6415b81a08a271d1c2cb8bd10a2626144e089411472288c18983df1f66339c0af883f0246389c443817b02e20d24105828e8a271ae45e88489163200b47d98c2b10aa41b441f87830a2644bc50f4597927a26044de8a37149a28847d9815f193647ba299c9d512aa295c54e8a69155628b47788c9b107620fc1728277188e24343dd852b8a6a14ac7ce427798e2200464540e181c229545518a67107620fc3d5840d1bae330c53b920d12221b6c27989971b9a1dac3b9815b0542466c2f840e18e8e095435c80e112c226944f08a5d14de0d3c51984891632084c1058d190a161e1c48189091cee3a42070c6b904ee2d2c6bb906d17a2475407087d71f661ae42448b1918560adc2898fa5145103860708a4c84ef09e413b883e8a27326c1058c47091739dc40383f58672163a13bc40d20c247ea06ac747004a00d490480d504ee26944f08aab1546) (ReplayFast.packedGroup 6 0x2fda841c321210540b604f902c9f3f13ec7cf4f018b5e3c02033c2cd00cd19be3c4866ea20f02e414751018d9e1e44850c70121421c0a87cc6cf0f22234438150f38262403a2b0c7ff0a821582637c57118dd40161119004a1df146c38050cba3e6339a78ad0cb1e2920662e28818a1d312a438c4f158d9e1e24380870322ee3c5286fc20506b9432e3678789218b1c043819177044e087c82250af84462c3a850d177211f47244d787709c6f171471b492f86f224ba838d0a114191aa61878283050a07c482a823308a20b2c3544e97859201e273ac39102862052733c2ed0fbd032e065818101f52bde188880515ee0d5a6a5c51f0a2e1ffa683c0091485318e40b81370b912e6e08b900e91ab2ba43148627072a2d4c18488d508a2107c0ec41439812050a598ca5f1bbe2bca37acbe315d22f2a33fc6d30cfd0d6637c86f506b1023e190808e8fdb473c4cd44078912297a13cc0ff0b3d097600c8e96834308146314143834206a40a18b3114861d0c12e82791736002213cca43145a06a439e8a9d14ae29a4244874314f20024627907113f509760d4873d02861d0c2038b9b04f106860d4873d02862cc40d08aa50d72292c3a1825d1736377c13c8cff146909760d4873d02862cc40d08aa514be29c42448ab914961d0c50e8a9b0c26101c51a83131bde3294501825d150106860d08a6f03521cf455186b91492050c3a187ed173629fc2b28279121b33fc51947ed834206a4524814316621d0c004840783521cf40a18743121a1fb20d0c1a90286352c5cd873d0e8606845338a411426101c515831307be3c8c83889f8880f1cf420341a1828606846a54baf8b8a2eba203c74304f32dc41c589050b8a15fc2be84071ea1068635c81a9173609e43a385cf1a0e24e44dc8a3b147244cc4be8a371d86399c0d08a1e9ccf0e748398b3a9a0f1ae40d48b9b04f21d0c39e8e751cce1d0c838908f141a27cc6838a24a1430de438d508f8d721d0c70984890aca423c1a98c4f1409423e67f89ea9c27282c51191f513e20f7c709507187221d0c60a81d70b8a04fc0a086af0216189407e4b3b96763ebe83883549ceb0e74482913723f215fc2be8407880e07c40234d4b9a9606a40a18b310e8639d47b780090352352c73a87ed02853dbe51d8a39146e3ebc51f4d5f9ede28323f6c39d0e861cf459a831d120a1724404857f0afa303425f907f09e21f0c6af87ed0a9d41fe18e90ad235d39d60d4873d02862cc43a1890d001224e44dc8a07147225f48f28a1f146e0f2e44b86b91d1a0f2a6a5c1a90e7a050c598874314aa29040048d4b220a39d26a5c1a9121b15dc482c39d1b620c748fb880f201e1b6c8e74303873a352a0a1c90d03521cf40a181b3953a2a4c5538a6920962aaa0a1c90d036606a439e8d170e86050c5248a6f14ba0c0c88b8cc314fd0c0e5518a5d20fe29ba0a1c1a90e7a24340d98743120a050c4a88995154a274454f8a411522323c3be8c8f0efe0c0c677414383521cf43a181b3121a24140a18a592096294a0a1c1a90e7a1d0c0d9890d20d6241468b8143148a41fe0048b71073a170c7a89071840a2c62482ca3914d6299c8178009073a2412835cc2d1932296452a918b1791326664c8aa514ee44146614c998912444464c8a7b152a3ebe3218cc299331ddc3d68b9d239a2082616ca6514c229c48178c7c921b06cc0d487430e7a2e6c4868c2d1a2e41ac64c83911a2e3ebc5268a370aca201c188831306de0db451091f9199640dc7d5c3fd1f553ebe68b8be1094e40bc81985650912167c07f8b87224d24360d48b9b0e7a2434616ca4f14fe29ec530814314ed24360d4873d1a2e41ac0d4873d036624346164b9b8b7e15dc5cd85b513663eba616cd17083a107c676801b003200744bf891f122230b44b6506f95021eb453d506b953a2a9c5348a57185a2aaa486c90d19332ae45588a5d22622142486cc990352103439e890d20d620f452f506b9a2e2f82486c1a90aba027439e8743205e1594819904909122bcc2ff86b103aa10fc03c890d224d41467be8a34a09329643d68a5ea067447c552502f94d61eb45384c99813a01d431084e323e106ce0d488450f9e1eac8bd81b310921cf42199067219624ac84d80191931406616182c908993f8e3d2862710553f862af90729f5f17cc82485fc859f089c1674fa58452463a7d0c18300f13e6608c8dba9e7f141c88a4f1994561ae451646418d861b144298b250c82166a6abcd5710913bfe1cc91849d930c242234ce38f9e108c42541a9804a06a478c8ce303511a262bf920a8cdf1b3c6af41a9804a06a433786750ce618dc3448c4a9a53113c225830d08151a263d587cf21360064495801b003a3cfc48f41a9804a1a24424417f8d6206a40bf91a08d13009434486fb036634a4219843122f6211484d80191256006c00e919c9cf3394c1ef90349a531f043c486cf229e1db44d787069963350c6944c799b22357a4adc433086245ec2f34689804a32c40d98689153a3bfc54f4689804a3424604802512b6106c0d98cb11a2e173c3448c7917f618dc339867523aa39e46a18cec9cf33a4c64a8cbd17920c4418f91f51b13160c4034c799d92106c3eb8e79234e467c6618d8910a1256e6048025036632c468b85cf18f23b244ad8a4914de1594403831314662fec5e08c4b22f6))) (q (q (ReplayFast.packedGroup 6 0x1a260d686b281fb1b043ac403181c2204401880e101fa0c7c1f6839d06ae10541f68acd0896075c06540fd882a03847fc8cf7013e026c07e83910d3e2e3c344811a9ceb35c45e64cf781c238d4354832507222ebc5c7836d124e33da354c7430d5220640294d6394de2a8c52e8a33143624bc500465f859608ca13cc0231c9100c613c8e750cba1984018865e9687061c228469f966a10541c8869f089e31e417491ea92371b3c14d87950ee123562be915b008a47621e5c2110ed103866048e3501c239ac69988d51cea19c43368391166a1bdc0a185ab0166466c48f801b19da453c6c7892b04ba3c541b88b4311ce246c01c8d63079540263688cf0a00f03a41a44143860e10740a14fe3a05e29a27c9c959133a27645714f8b92a226544e88ae297d7012402285bc91ab105446a8325072203846fe8c790aee1c740fe825305d20bbc1eb8d4f089d0b1e16380ae91ab03841c88b8f023210546348c79064a37f42bb8beb19620d3c0598b8309da17f42f9815b11aa18d428b851f061e1d0c3ff4add82260e5c56e8dfc9edf0c1412282829d432aac7508aa280d31b4c0344997932e0f5278dc777145d3c4641288231d161ddc8814d1f86563c425f5c3951962347c1ca8cb117d53c565908139170d3ae676c85bc97d719b433885ab01662faa68fc66d0ce2006c88d4cb1864a109c68f4bf382262fca64cc51d09352b7609c8370836732c48c64143889e11240c481d881c3050c6048a7f14f238d453b8a6101c229ec3bb85a9149d050e40881431f2638d460480e1036603844088143082a0e4463c823715ba29ac63a8a7095bb03846048e3515ba2a6464c8a5295bb20440a18325082a0e441b780ff01c215942cf84a714b2303c52f48d1922a1eea070c81102860c9420a80e10f1a2b741c8836f18f234cc59a88d104a6025c08585c89c2701cc1158b109a370c7c803900906ae08ac07c8078996317ac1e94475816636ec1928474993f0b6c1534c79864a0db214fc4a9053d30b623c84cc8f4f1e9c7f1905e97d70c9464f495b864a0dbc68d837491a31b6c7c54031873a2cd418e90ad06da1a7c01891ea8df736443fd465f9cea18dc5118a25145a330c51041438286197c5368a7d155228c454b88d1004a256c35b86b90d822a8455786fb120a2ad24adc65f14fa050c5188a971d7229b42b28ab50c260e146c048d18cbe2342482c61317d6257a468ccb112b51bee3c888d121f21bec38346f58d9e3c6a32fc1431cea197c5169163063a1bd45558a691c6a34cc59a8a9d14ae1724244904f181a32f43418905154d197e709865f0dea39d431b8c2d18f21a0c71a8b351a661724827890520d641c263ccf151ce930b632f8e751e2a1a0c71a8b351a661724616904f120b24144048c789e2b06ec0dc8b868cbf39d43398675073a1084769865f23d5384e73a8e13143d390e1888e429c27384c00487432311384e33986751a86394a6c0c807122f337c57b465f85ee211a0a1c14304f229b45548a47122e198432e865f0bce009489386b90d822a845578b9b860e1e243e287f6922f09e45cd45558726432213cc143065e3dbc13c855514861ae43608a41148a1cf478a45558cba198431b855512560c1c1c88e35083a345c48b844e8aab155419786b91c2638d453b8cc314a909e68bd81431ede19743308d81147240d48998a3b146e129c7f783110722107413c836e9b0330240a18f6f0cba198431b832f1c263604838ca7f198629726c0c6610cba0cbc709831301fa41c47f78e3514ed03f671b81d7075217143a18c15028204fc0858dbb01fa0c1c20e8d80a0e30f7c18990cb0e86456483889f2a1971b841ef8313065e45644f980530d5241c2709d14f14de3b8c1838e1303ae0ea48734e138dc2014c70987430d530e9c35480269edf050c7b78555229a290c8658aaaa29b1ae48a68e35148145368c2832f229946261d3830f1b3a1a0c0dd8d72a30b1ae48c24555980e155468b51858cea19cc6a18019003a006c71a891096031ff458087f69edf3dbc8bdca6914f2456452151638ce619d46a1892a9edf050c8b1917b1ede292a8bdc6730cea350c81a5163865e458c8a6516f9882280a8b1c6730cea350c1c8842123d5453e00c801d229d247e00c801d0036247a8a7c01b12fd45366998008a25b34d460e41439cea050c554912d0d721b045578aa1065e3c528a4c30f225f014c14251278626449a896ce75148e0c4c53691279fde29f24adc95b10912e6e5368b9b148d448e07586150b194476075858c97372a5c7238eb915691906400864090d31ed443448d58c46235237bc01f17350d6637b8358a23719c48b1406d886201b286ac68713cd20a60dd8828858f0b1c6b5504f87fe413a2efc5670bbd031e18b80c6a0170ca4805501587ee405283fcbe31a562f2a60ccb4d18322d4a23fce0f08fd2e8629b8ba09f23383c7c84055906e01525cdc32917350d6636683588fbb0e1483f427580ce09d2154c0a905510b9e20b82e680db1f74036482981364352163c829058d334e33b8cd2a09f01cc82748fb80ee23ea582c32b16091ec636087b0818f15ac0634e9f84a23a7a3b1c3090ec507be36281eea2331e8c72e5115862646f2644c6d9191139b62e08e6c9ffb1b4c7fe4eef86f63bba80ac31d20293a961288ea49b9f1b746e74bf7870a) (ReplayFast.packedGroup 6 0x6400e801b0fba25ec6508e5306f611d485890d5062622bc1e5896d00aa11d47fa90b087973d144bf89110d720f2a3eec475216200e600e801b003225fc47387dd0071239e6dd80b3138d00e690f85e71ca6326c0128d8f06f6007400d801911ce00e44808e7900aa3b5c41e8ba1107d2d062068bce938f10545a0493796ca002223ac01d0036006433989cb08ea159c4bf48fd9b7602cc47e4475803a006c00c847512221ae4403893f1ca636ec5e048f58f221b3c78b44758036007400c847512f625fc33989cb1b76007400d80b30032328460c92231ca622bc1c78e6f1da911d600d801d003225fc33989cb0c1211d400e8019003624046dd8ce711e923f61bb922291eb2f0472943c591ea142c623861f056e3afa126c6430c7a23f2012c025115e24dc858801d003600645c1840d2435070619f89db0d21010e0e08f90804b007402180252136006400d8beb101a158c6aa897f0b823b5448f824d12560c3c913873f12221ae42448b191ed6163c10291891ca5010e187804304ba1cfc9134043804a426c32d89cb123e095400e801b0032010c2e08ed512fe12242b383c48087009484d891f04aa007400d8019008636ec5fc8dc51daa158c4bf8489078b3dac5a8424d861e009484d801b003a006402480431b7602cc39c80cd138e093413f839910121b3411983c505961a743ff4025804a42c449bcdbb016624da012c0250036007400c8043184f1ce46134025923e24ac01290291395009641b921f004a0c3c913c01d0036006402180b3244b0e34141522388420dca5acc74316b1488639b8524a43f36ec00e801b016600645908e531c6a244459e8d330e6e363c48f892b04221ae458c897e938f271c395521d8ade1b1c403521b803a006c00c883f17322d9c31b88fda13623f42bb8beaa43329c43098ab8a42f0c747ad410d8222043460f8044a3d716cc0dc906aa16f039c2c650b587b23f42805c73b063a426485b90b49ffb20141be8344808f2af425b82490e6a1b34817915d2016011c1938d471ffa3e628f3c40116991e5e29f87969c3319cc8d98a889217272433989e48bbf159c7e888210b160ae40bc8509188e217c032888511b6242c2ef8e1901da0cdc8f391eb100d386600680bb1c31177e2b3858b0a12122423d878523ce03b405d80b9100e1d3c2ef51e78b16142469a91e715bd485655c863d1519484e0f8908aa42329d453f860514e5422e4cd80c92115483e4798fd4a41b2994565858aa41729d42b28a649bbf377c3398c11982246f45304dc19b822ae2904ca85151a1ddc54452079f9a163c6a8ca5d09122a8a07dc0fb031e20d2608d1bd1aa10bb61768c10a3ff1cdc5964b4f8e862d3a246c245091945060899140a3f708ac03c51f38942129456351f188aa12b28f7cd75151a2a643008a6ea3d70f243638784a3cf3bb418a8cbb0f09478639d90b4834306842c744f7a09213da8efc1b90cf947761418281061208ca8e5c6cd17722af420f8b0a984f0c3c6134683883e112a33ec67d0ce61a0a8e0c51f0c5d46ee8de91bb0b1946f62b3856514e546ee6ba86011519436e83990db00f115d62ba8806a36f32541058c7f0d762f246358f3f066a0f9c403886b0ae63baa8dac9670b1d460e4059182a35f28f41a68a26a353291c1a68a30880f29c42038aa4a06b40d45364b519b7602cc5a84d09829a0a3a339cd090ce546863be877f10d525b600e8019003625b2692c1cb1a490e8639d83a0992711b425d479f8f3e1fe25e9c6cd0e621c9a567cc9317a61c021e2c019159d06ce0d983c48ce719cc5fd4091870a0c74048519f829a0f028cec7c72101466e07a8fa4a32f041c2cf51918db2266a8c4c0db23950e7e114839f06a9453e18e914ea2bb092486c514f821e45728a6c041007a3f644c4503594b612245504acb94ca2b2c5484fb18d9a3ec233acb11044e01e2339c6750ce6350c8a68019115e453c6048ced08ea40d43ee8e471ca52d467298b511b1d33e601e8cf89e9f184c2b28b09191a3c7c65c8f4f0d1a1a442939188a31f1124227906120e60b340c4840aa313065c08f89daa30b457c724517b952629945298cc314e9092e218824b064e0dd27aec9b51eba26c27ffc22704f9141e1118ffe8a03141c280868ca2df2ac435d8aa2977f297453f8bbf1545458e8ee83c0a2bb0e241b74eb9893a131475c4d9986123662657c551195d0c2e185828505961fe2564c6d715920072686c1cb1a19456e5578aa10eee2ad28acc32722114536339867500393f3e21083910df91f563ea8fce89272c3c724822d00ee124a85ac249072a42d2845d08b1335449e04d8095065a327a60fcc1f0035446e15d82a6a1f315242a68726993f327c1eb42ed85da0ba439450cb85de0bcc39450c98912084450450c394e245bc540507185361e3c3b64799992a1e6282fd06b02722c2c39450439c2e00c2023c04700921caa564c4b5159133462a3854319112ba65358a95208629ea567c01d00362faa3cccead14b11e5e04f809d0afa45742f943fb94e2297c51a8a1d140624bc552424da18609320d9c62720be2ba43148acf053606ca1e2c3c5101a0fec3cb84eb106647fc2fc43c5901e33441e28799106541ae3958cd90e4d41262a385430e4d40be394854b0e5533de8248a5690331d0c40c403181c200c434fc5bf1669)) (q (ReplayFast.packedGroup 6 0x29c22eec5dd15093a4e39e879b1d262054220882c809301244154e938f361cf43ff881310561a8c6a585609cf30bdc17487f697670c7470a8113181a3a7a0a1c09b0285235618e842106da23546a490a31593094c0f88f5091ab10845e0831d060e338c8538f0308921a840c491a5179a0b2c66547979a86426a160cbb3140a0df44f483770582281c00484210f2e28346a1836709e91e5e210859517f6433484842c19766284420a8377140a0df44f483251bfa28341608a0f20fa03fc6a942c1976628141be89e906ee19cc0048a07064a105473c8bb3142219cc50e8a050012281c20a837706fa27a41928dfd141a190c2e790e5224a2f141e7815b02c20b048738a171d2647f48af830d052e00644e390fd11aa2b2418087970ff13a4e3398a1d19de2852160c415064a26c45e182c11b222f3450d8a1714261aec749915fa3fa0db412782a6a24b2ecc50886730012281c1ec83f3224a286a8a5ca170eee284a892cfe7141543965d98a050ce600245038325082a439450d837706fa27a46fe8a0d143a28444ba904d1415439e6ae849921f9434e5fd8c0d216340ac4234bb3940a0df41bb89e903ae2ecc77d90a7141642c400c855d21a6044c50690e700ee01cc186863308a2113c3398067081a28748c08e5ca1cf3bec50d913b141e439c85a844aa1cf10342108e6914393bee77d8d2aa1a727a40eb8bb30bfe281450d90d3089610546738a06a1a727a40eb90a7216200642ae8bb300ce434c2068421086e28748c087faa1a706444f481d721a6113a858c9e91766075c20f810f2162112c227819121a70b148734bb383ae429c50290d31766006420f810f0896113c1628c15026e0634873d07d08152ece50d81d7126226c42ae86b50d62170431b865d0cd228346af8a0b141e287430485db0bb220944108e690fa213fc0cf8bb2a1a7075c85390b11df600642ae86b50d62170433485450a9a357c50e8b41089625ac1f987a1140e3b6c7dc8313142e2cac4038a150d761cc45094efb88063bea863d179106942c60eb841f12d618ac857c7a11055429e18390e6a13735245fd509198961f1c3e691df0df942360eb839b08022eac228904f061a2f0c6958df49c7f1b1440381e70e2900e601c89f09beb100441a4dab905e47044164843944a37d432186731469042e01186d3215d03ee1a880fa803b042c421801d01292d0e2008bc30f461fbc5a18daa99fb20ac71f882c8193424401080c923d246e2191c6cd19f90c861908323012941a607c838906ad03de07b80949a9319a46a4502f81960d5a815c54d0cf9400e8fd83549c731b3c3c48e3891eb2c0c28d88f49a9319ac00c432d865a02525dac4bb210a2ed2185c54903720062140c2490e72352483a81b719ba429c84686d90e5a045c085908500a60c2c11982809fef014c0664fd38726431a718c0230db238c2078c12b025a02dc0784279a05e1cac718915f04f13f2e3e187c500313c2e8158f0a99673d6c659448190a612045704fa9883e00621eac31f07a93d9e40487718eda151c3b84da58fa636927adc57b0af2025278bc38d171d3b962138fca9dab19e400c4ebf9442330c5124e7982160dba72ac5a719e114763668c0b0e0614748014035806a0762729c5671f9a162c64580e701be3f4a6e8cfb3104620946bb878320d12e161518b849b8b1ee4207883c9b771b0c72a43cb884a108c1e54d8f8dae12dc6aac5b50cc616e48f585b485970b2c11740998e6a0262067c80d019d349e4108ab89a4318f45324ced954a2a4431e8a8499433d9c4a84bf988320f3a5f5c0f917ed2e863ed872f174204e22bfc0790c5e0c2461a457d8afe15f404a4be58b9a16da5d0c1bb1a4d02663668f5a812f42b484f4095812a026404b80189707101c8884b798f7e1b543c687f90a1a1daa5a8c78d0abe1fd255ed0610832113249fc2490e7224fa471c73711c5271e3e587c9003125fe2e586ae92f73acc2de496d8c962a324b5cb530895258e8929168927f1b544b1492b93e628345278a61125e29da48fc13500a511ae235802300ee14748224911871237f2480c20b001624ec1a181791dc911564298d4508aa163a473d15d008e092455e8b0b036e0dc425b90d2915f181440088210e9f1d3c2ec47d190760b9441f4761874a2de223ac567204d02ce367879110561c04024c51b17c900e624489ee803b1d84380401b9a42487a00cc025216219cc4e5801b003a006402483cb125602cc3e887c7123e2f4c8a58911007225ec23a8e53179617fc69b897e88eb24fc58a897e807302cc01290b10036007400c8049079624ac3e38bd312221f4433989cb12da2f24304897e804b009401c8cec849b186c0d9c77d104100960128d8f243e007400d80191942394c47381b31202015441e41b380320f2c495824d12d625b4473883d1076103431b8ad5036611d4457425d868e0d0c0bc82b91f51093647380251b1e487c00c801d00363284729883d1076015431b890107e6271c12e8c19049a22ba4e3c0251b1e006400e801b1942394c35d8e651a25239e00c801d003632841e5892b004a012405987ab0e5a239c398891f12223fdc6e848e78f560f2c49580190166006c00e804919091406280858a8fbb012c0ce45e787e6368223ac63113950f2e00e801900360f2c47389008797487c2f380251b1e) (ReplayFast.packedGroup 6 0x162c2c780e300c628da2f8ccdd06d9140e2458939137225f49178a368917478419780eb06d2164c4028567226618540be8a3d147e3f5c8a84481a3c2291c49c89b90916084c63f86ef0de6291435b86b90f061202245c939137225f4623848b1002455c1e4448b937224e4623897d0dde082c2454481948643d43df8921140d018e031850b0a06120473f85f0a45f122440086ef18560844109820b1cee218c623850b0a0a164c26880e9009948b60cc81c6a4571cd40d45229893a3e7255fc5c1157d489e3db8b46a0171ce480846e783ae1d82133c6e704cd33b68058cec91cf0e544735223881a011a90fc1b70235478670b91e0a43707c411651eb81be163a8f4c1170232307a8f0ce35148200c451e8a39007229243048d37146d47761058e2b1dd947660eb838f089d473e79f8df69d673d6c70a8f01048a3aca849c30f08422f048e08bdf0356424a8e0c42123370e342245189978e1e6c5a98e87106a089c69551598c3a42da664c61b19923292887cfb3221d455e071858ea283191c0cc8690992f191c64b51298e6a472c71d45df8bbe3f32893c37b1dde0d1c1a58f8310060ae468950f586f639fc37790ff1cc60ae479250d7862e038c1a34e2b900220143b444819c561bb4375820b090141a636b86d9239d3c062e08e5881933d6c064497b9eb625ea772c81100a91fb619087ec97e70c9c5f94d8f82ba449a488c31d20d115e62bc8d8e86530c947724167863a24420abc32702cd02560ab809482a3054404a415d82ba025208bc117012903ce079809481eb03d404a416382c6025206bc0d70129059e194809481a7034c04a40b5816a0252010c02102cd007e00f81668237007c08d4e2593e227d47e88a009bb7283c3048a0a8cff280450d908914b915ee18e857b1222044c70a84330862376c86b90970cfe094c8cd80948af720342bd842106dd15ee08c857b02263c042108e251099087e10f90e580a609ea573c5670c0e2b9a833ca8d153218e453f4493892611a4724505f82321bf23ecc849108e1f646a45047a1ea29a27e1c40d08953db690c8a9a9e9f1ce48e580469e1744ec785415982b202525b0c32d16c13a4e2b28b94865b0cac1964583900220842c186ea9c87202c1b881fd201d38c63e88f4e9bff05d40be86909bcb30547d14c698c2e2082571c14715c519a643d842b1092211c335866919b12e8607f8fea9617021c04487ba95bb106c22547db872e044c3ed880d17d23d6a3edc3970b86396455f84b90fb606ec585880b15b91f6e63487da9617170c55f84b91cb206ec56e8b0b064e0ca45d047db8fb616cc6a34dc98376417a6d7ca931bca2a6a696c2490cbf38c48ee42338cbe08cc03b8560996b1cec1ca8cb487570eac2e28fc299fb009c35485c899db1cec1ca915900a632d66e48c25058608ca654c451089206b465a4c63872a3f0a5a1c2490e592cde25b8dac8def1b4438e469f885e006207dc0fb1eb620341cb869f17e6305234fc5c30af60e5c8a040fb9c6a2cd42d38d330d3e03ec1c88b8f1cf6002437b4b31942224bc54846f7947227b451b8a07125e2902163c80d1012478207dcf5b01f634f483340fb8af615e442486790cee3c048ec403980720b1c51c80fb1d26299c59e8a230e6e29a459b86b919fd0b1e20a82c681f70e4459a9043167a1d0c7498bf708022d0c41a8c61097e2dcc81b8b21208e04c407d45ad9eda27a22a7c36f06da36bc00f8252897f1a9477d403987222cf4631882d105600e41b1c62b16a500e659e839118c620ac59a90430e6e1d0c25f8e6b028633f4581851700721bf42d581190b5a006465a854f0fd2113a01cce93167a2cdc25f8e6b06c61d0c1c887370dee03ec1fd904318c620ac2ff840d16621eac4208ced0b162b2c244803914a239bc5104c638f421fbc5a987e19752114225fd04316e60e4459a8363167a19ec2e487e118c604cc08790a7003212fc59887a10fde2d4c22844bf8722429c59e8737166e1d0c74982c70896113c5a987f30fde2c0c4158fb90a9e17fc68b84bf0046094c72191570b163fbc6ff4c638fc20e448218b3d0e6e1d0c631882b19fa2cc428b91a30df9318e59a85c91786074459e87ef07221d0c60a8c6319521142598d043105a20ac67e84371a591f8659a8b3d0b92410c1b18de10e6e0e443a18e930f561f843f4882b0bfe4394598918922521bf28c4c133089e44a62068840a1cb0be417b90a702660dca739c019021e107c37e4363967a1cdc3a183631a862fec62587971f9e1f348ef4def8b4e203a59bd043182239ac8948b3d0e86457c39b8e9322f220141c886f701f643941bc8b371bde410c531898513822cf43a1915f1d2645e410883790e6e46e48c48805100220742f186ef06860d1c2438e73057203946b58a39100a2004731886b0ae60a2e11c828a9bdf20146f74d219a42298a8dcca870ace29a28c4ca510ace29328bcca850ace299a8afca0f0ace282a894c9f10ace27d25b9c07700e618bc46940fb97ee0c745a180fb16e544962448a56a1fb345c40350e79412283461b8a14a1cb289c2b38a22925724ac512509b813a026c3ef5091940e0c4c5024ebd942e28248948a0c81b3036404a4e9f9a92212270dcebd1455338e00c867d19c507fe0c28e1b07a207fc153411594960c4c51a4045822a0112598caa51662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9478d86371d22148c33b8dc100c642ec1b78375229603841c8838f046e456c919804b210e08445848a9f0fa243ac1d8c6030761018e405918302ae0c946e3847921aa018c520465f84a245b4783450d8cce198c34e91ab003111ce3e489c708e604c408c850d1596199c32f85bd1eb62f6c6a3465f88e604c425b8157103a1f1c6e089c708e604c408c87ab0e4a2baa286c81d0f8e37044e3847302621eac32f811902ae12dc286465f903a271c239813102321f1c6e087ab21821c94286cb5f0c624822239ce17103a1f1c6e08595138e06543e587c90f563a44385915b0a1a1ddc3c1899d13b231f441e8de710762b2c20692090c6e194c2398a45081e21dc59f86ad0e7209247e9909f071a014c32f46ad881e103440e81952296038402a8f1b0552453c919804b0e19177620f8fd28a1b2044098883d1076103431b85dd220a194c2398c25039e284c3b0838d04923fda239c32502c20b6c64f913b1a8e3384239810f035614342e586ac984b103454f877d0efe27444a88995102229040e78e2707c601544128f1b0bfe453c4bf44678eee1e044ce89d912b2119c5224c1b903a48243188acb0b823ea491986090ace162c2448c24902f10840b390928cd33bfc0c786348b8719c433680188b4b1fdc2a087de84db2a743bb8aa684d309a439b85a484d33ea440e8031241218248bc85c324662a7474882691b8211d440b8a7684d30e447d492330eea09a43348d331e36306c8f0426988420c745e0838524620db466588d50abe09a413687fe984b3ea454e8d1722f220749048a9f0efa1dfc4e88951132a201c7298fcd03ce0c64073871310be1d2c44a8f2a902f2d6c61f8f1a8b870e5c40b85c50b8600c47044bbb938e3e9c5dd45a58b4a38dc9198fa923fe3c6c098881d0d52306c8f08fc9208637042ee8cb901fe0e445c74c1b9836452a2d2c775190e12e45dd8c250b4a25dc391c4b72156055c39183748b4b073c40e85a50aee16c435986af0abe18cc0c2841f0379321e6f78c871eb537be3ba8c250b7a046464389c7166e045a612c6630cce2eee4e38019060e1fda4bbc4b7097247a2086c4b70972043212bc0531849048612b8acb23aa2c247208121067e25da565cfab1521048612b850b23aa20ec30c897701121ecc5ca8bb10946256454f85710b421e0c4358ef511160484083497790761f4441f84e11a2206640d186930b4234fc2628977153e254454e8a410efe46845708943167e22e47a6914a92ef1ddc3c189591e6d13861d88a9f0f063e4a1d8c77f0eee3e2a097c55d2326197472e84e3025d095e2ca86431dcd088683b8e5d025f01e489d8d4c81c3095c1108def01c2059c098831d025e30341bb91fd0032271c5b2836d049e0ebc25a8dad01fe2eec1ec90730ab613841d88b7b1b810ec63ba88251fd617fc4bb920881c304bc11082571bde10342108dc1182a3ea40708bb315fe48246ba85670b162d9c56540e18eea37bc097822104ae038418e8c0d138e42b447e84211b8210341bb81311cd220fc5cc92090c6e0ec40eb8ee79f56441247ed073086e3b9a1d8cc7307620c342ae913b1b450ec67d481310aca30542e3814101b62e64565858e825f37bc070822106ee1dd40978e1502ce3edc0f88bbf063a0ec421b835487631d142a0412f8442095c6f7831d06ee303468b8131076219cc2108bc124120db42b68bbb07fa40dc09790a711fa1f348a88d751b023ea27d5c777152904be5e0812f230d2eee2258449025e0c347d543b184ae04c468b8def065e37047d48bbb229a159474984951f5e207c2c38ca517fa142454f89d1153a40cc82e83b11fe93ebe7d4914d02622eec412861d22562ff63bb878313b2443c55344958caa2ff2098ca7b0eee29da070cdef04420ddc73591ff166a2ebc07084950b023ebc09891f69f5f0c74721880e892b0c7487984949bdf095c8a583771e360dec8ad8c5b04ae08848a58f1b06f6456c7d48e911cd600c49048c110c122ebc6f74fa994d61ddc5334e9194b21ddc52a4e099c123a426f7c58b091229dc7048c371539095e8b78aa304ae17b452e8b1914dd2f6e20e8fa891ff0c7447f4bbfa15a059a12bc257177e0d9c55c4bbf84420ddc60a8257177e29fc18e8c0d138e45bc3ba8def23fa2d941b6801901fe093c1d784b514de2f6c1578a9897b70ddc91884e117b63fac9044def94ba29fc18e8c0d138e0ddc551840d215a37bc2ae87fb086e3ebc5374faba06e0d726f7cb9915312efe558816715fe2ecc2108a99241247bc90a8dc114de159c63d425784422ac4555825702ce10342108ff51b81095e50d8a6f155629745df82571d4108867d5923322960de478d837f22b60ddc1108fab229648cc1bf915b06f20ddc62d8f1b1bde48d278dcf1b145537be20f8c5b1bde2cd27d5c377143628041bc837f1466456c8ff8b711f56107c6f7c2211ea20c74117903703ee2c846f7811a844347fc18e8077226e0884845900e9f57280450d837914660ddc7d58a1b14020dfc8ad837914662e1c7698377063a40dc66552359da640dc7a8523393fa1ddc4fc5231a0e6112c22481d522af0c3403c51519a92212a7e4c7c719c9140e28181b1003d140e06881b10041122e5e887b71f9112064a58dd080c728e4245848100c603a47b5859310023cfa031c48b090224e44dc897d0a06) (q (ReplayFast.packedGroup 6 0x20940318043011218ec7c84063953e09b440e80e515963a442518dc10ce64824302882507b21ec48a5830f2381010e54f826d103a03945658e910946370433992090c0a20943bf805f1a2e41b45f3806300861a42031c81d01ca2b2c74884a31b8216e433992090c6e18fc7c784e11e76018a251ca9f0efe2744136805f1a2e2f9c2dc9227223e31d44e78cef1fea18c417084a11d9626fc79d85f489033cec26540c18c72181406043b584da0f2c42442998c6e0394565881d0ce64824302805f1a2e2f9c2dc8775234a052c09880c1904a0ae4060414b8cee3b52060c56d0b3a37fc3488ed1100e176c0cb80c1188e0ed40a540e585323a4424080e5061e0a6431b8e91103a12046e0883f081a20ec3d580e50eea1fec35082d6890318dc136881d0ce619949048d0102610a663cb829901ca3a42239c1a90fe90f6e3bf8cef1fea3b2c4e740e580be20740708d171b8209b4245906d22960f6c919868710222f9c2dc877500961d1407282fd061a0c1c6ea826503ba08ec23987f50f5620ec41e8be10e22069c270805723e621f4265831b0ae911ce15b85510abe1574744807900321ba40b481951f1503961ed923300be345c40e8dc104da122c2dc87750ffe1fdc2d2855f0f560b4417c883b107a069c27080e51e360e14918429988e6073c0ea8299081a0c3c40e8dc107b62044136805f1a2e2f9c3ba805320da20f441f8ff50f56447c4ec90110ff606a42af855d241201e400c81390ca2105c3b1816f09010a6623981d5039e0c3c40e8dc107b61a1c136805f1a2e2f9c2dc85430abe157403c82991d22014c00c82ab1e360b44836848b0b86276454f84a300be345c40e8dc104da122c836881117ce194c0d492091ba2180c0374653861e1dd473c92248c0720746e0826d17ce37442088063071a32c22e1c77719de1eb47fa89cf13a22f840d38ecb10fa16663078d8484db017c1364543861e20746e0881100be1dd43fd87ff0f5606a49048e911bce04c460d86ab0bfe2094251c3d9233511ce18782d7081a0c3c40e8dc10eea20f43d587fb082715745ed43db9f520f6c08e83010c6e204402f8775103a19cc0d486610cba370400c830719461fda1edc1d7023a204402f8775060219cc0d483db061a16943fb82f923b10f6e08e83010ce620746e0805f17ce44ec35886af0abe170403c8131229a44ac0b485651d2612545fe43019d22207402f8d1717ce48247e886090ace3f34403858b02f202ec19b848901da2a7c4e8888323410b5e1c6844e82ef1574890417389120ea42b38819182a3e8c06d85908037350c69e801a825f10b46a488448243073c3f5855f1579020e2b3806d89123fea031ca450eee290202fc81d00c604c40368dc11c2e456c02f84950aca3ea202fc083103a1dd4748847300c6170c8a5813100da37042dc805f1e36048409782d709c104be40884a30ca62e9c06180550826222c46741218b72012c07284e109462d8c26740e587ce039441281771801017e3ba8e9108e6018c2e1914b103a01b46e080e10262020c2dc838502e6138402f81212466012c1ed82051baa098c01f82a882430e1418e87751d2211cc03185c3103a01b46e080e10262048460681d71776429c4d18019025e18dc32e883f24120886206901b1fd504be0eb86b10bfe3ac47d44083903a1dd4748847300c6170c070914b026201b46e082d1010604843e88eb50c6e192c102920905ae3c6c18e838507b648cc6068019177604bc2ae8543060208821edc04b063a0d545f783d901b620940bb812c85af326c7d440838116020c03e81310b72207409085991e361f4431b864b24123ad401682b70422311c54f8f55107a103471382d705c22904132804b24660f6c0eb89728b871ce4490830f06ca1b5c675459982620e1418e808b010601f42dc85990efe1ddc3da8951107a389c16b82e11482097c1f690388b3320743e8864b2412048434382d100fa16e44ac8a9f0f062b8444c88f1038e3e142e19233009616622e1c31d0eea303400c8fa9245204ba2dcc7810efa2a7a0b9ce931f5101b62398c4a80c711cc40e8063096e055c2dc81731b8221340368cd282e7018c25b81570b7205cc08c83750492452c38f849d08e63a440ab811906ea08dc1b783770eea170c60692328b87012c1328ff1099d05ce2e185b900c612dc0ab84b9093a3a4440e8ea500320dd41b682d101fe25dc08983770e6e1ce4919915b2296012c84484cf02563bcc2828b6302e5170e2dc8063096e055c25c849d1d2220742e18ea500320dd41b682d101fe25dc08983770e6e1ce4919915b2296012c84484cf174e20fc095850503d205ce0b984e08b87018c2dc81191a8e3d6c39145b9a156018a286cc89022e0dac36b872e8763198c333801886cb1ce45a1406388e63224748881d00c603fc089811724661b5c490872f2296038411b836506d6012c132812b05fa06fc227406388e632247ad8775103a16f42dc850d1596018c2068bdb084219b46e08b672411018e3ba847319123d6c2de85b90a1a2b2c31b881d16ca3c6c32f85c32412018c00c86791b820ec48c1832521aa258c4578a44876306545b28f1b1d22207485d8c0d21820dbc8a59233046e0e448ad9087107608445848e45153e1f441d840638eea11cc6448f5b0b7a16e42868acb103a197c2e192090c0a) (ReplayFast.packedGroup 6 0x1d062ea857303be4452392ce1d0781130e15b90a509851c8e87c8dc88e3f021c0a642c586ee32fa013d0430722316c1ef8313004e0b145318a850aea1c7c4fa8f230e82283a38fc73d1c6d15d640e91ef19cd0b160138ecf1dc5009e1ef881d004e25545348999150e411c8dc88270eee1e043c183ab07be0c4c67f8eed0d7a1b9470e828f1d8a3d1a013c3df06261ae44038c11058a298c2ba915f004e16e46734575842205ac1a442c599ce159c60883df103a0c4c19783ad23de17542dc83bd004e10348fa8ddb058a320c1bc89f08a5b1b542ba43ab8756270227dc47910a912be1bd837d136226b4187842123b10eae67386130c1227344e484af13ba00c427d80db01d226b42e283ab18aa27421d5c3ab1362267c1bb8de489f700c403f807d00f6016c02b805907be0c4c1a2834906ee14b44d685c51e423e2c10884fa8a5b0de427dcd33136112be30489c90c2627341ef8313186226b425785651fae2712257c4af13620c4c1ef8609069a1dd440889c90bfe201c27d80e30692081437289d12456304c38444fb8626201c1a689c900fa01ec02b84fb112622c40a681ed222913ee189880713621dd44b4892509f6215c36486c51dda27644ea89d10932055c89444fb88a61af4361815713a244a44ea44c38dca3de2257c60912160d34408807d00f6015c1ef831306f601541a286572286038c2c2814d100e225445981ec88b3116475744618c1e209222dc45b0bb23c7c27d84610a5a123c26184ae8dbf0c7470a8fb71bf91ab64488c1519f51a7e18e901280d734cc035469d80a63662344c06b143a0dec55b46798e6206a233bc3371199199639c81a88cbf1b4407a46538d7e194618c88068c7f47f466d836e87b71df41ed463b865a203a249c5e3155901ae0358493007238d45c18ab880d739ac01c806b1c6a101a035c4931eda2ae45388a030b26036c074806b1469124e31d849318aa2ebc1fd463b96e2124e5388039157216fc2e28a811bbe280c2498031151e182431d8a35165a1cf4203858a8c7700e431d8ab8892717142df873723fe0fec3668cbf04f2093c1b08493101d01ae03588248c77182462043a9839e2af2162c3a903ae113c22590f1058a01e40c68de48c070f3c0ecc429084e0062082c10502062b1a0d6c44908a206b46d481d88beb152439641a183421bba2efc54f06de027c8ef45c397b647f400c45b98b7e16e2035c3d900d516e68218d748aeb1efc3b6455391ce33b22a1c3e51e6a3cc229bc0ef0016441a035c31d00d513868448b91210d128e31c8e211aa502c603b87a5016111ce5f98eb285c7183c435429985c60a64409847310920be43e687e70d120062239c2e308671f3c6a4443181ae1b7a171c8451a82352214cc299086210cc00c8d4915f50a6614c82e28603182472942e3a3c21f642e2803904da0b8c5588aa714b229ac4fe83010e7a20541bb89df165a28ba180c3b5153d0b8e13691e10b8a16fc1808473145a2bbc2518311165a0e2c7698b8705c63d42251c26d0b7e17148f08473145a1f645348673150e30e4240cd17162911ce4fd8a6900722aac19789df06f228543a08cfc86030e44180446793ea03a453143018e161b042df85c50fb20c0412a803923c220dc6ef88150e7a47b42338ed3063a2e1c9098f5088cf358c5118a2114560ed602185a8860347842e288370b7e377c1c88d3319fe281440a8f511da60c745c382e38e7a484a14cc42d1d3d09b68328e9e84d3105463c41c38d3e21220b7c6090bbd04f607a83af0279039638a82e30e21010e40e804322b603947d4839d00be00c490485670c12345c6c040e59f522074021915b00be00c490486091e3603946e0816f159605cc67391e082e710b46a48f8e82df2074021915b01ca370478d8fa900be1a1c72391e119ca10b420d8f8f0f9a006c67191df026306d44ad40e59f522074021915b00be00c490485670c12018c1368e9115e633bc54f4063903a010c8ad805f053237047d48031241218f43258609159604c41348b5b1d223c6c3548173229624bc919404384da017c68b8be70b7220740728acb00c618dc02187ab02de19cc904884b01820f2c69e813082df018c021853704da20740728acb1d22017c2dc8dc1206635dc32384e10c3220940bc8ea31f51010e031804300be345c136881d01ca2b2c748906d0b721c44252816f1b82128c6bb8647107a1ddc27089d90901018e021806302df19cc1808fa880c709b440e8e9100be345c6e0922704da20740728acb1d222c246e084a300be345c8368be717fa010c919826d01ca2b2c74884a3107e103423381a3064a34fc1c78dfd0261010e02f8d1704da20740728acb1d2241b44088be70eea010c3bb806302de37040e1883b16121eac5fe8199192e1a4c6e1855108e5070e136881d01ca2b2c748804302de37046bb877700c6276402f8d1720da20445f387750c7a191c9048bfd035218640e18f3b104a1a540bc8551076a1eac3fc830f229603845ff43b5a0da132c41e416f80861ddc0b782998c6e2bec1da416f80be039456586731b8620941ec88110eea1a4434681bf0aa20a647c7816f076a2eac3e687450fe9018e565826d00be345c40e9227094a154c6e087110ce614dc6e1868c8087017c68b826d103a03945658e9120da2f9c54f877f0946370433992090c0a))) (q (ReplayFast.packedGroup 6 0x201c0028147000e002c0ef83bb078210440a64007817a0d3415b83df104a142c1d5802d10de22d443588a310be2254189821718d60a3c062814d010e067c4574005800a02040038991042e2d246358d08810b02f4016834d07be209428582b70756217c44a8c47004a0c4c197868703ae03bc2618145100e0b043b0840d0cae450c0ef80c50baa3bac0a680811ced00960128575004a279c05e8205010a034602987a4810b173c04283df004a20941a680bd00861d1c88186e901a2184c5eb89f681a30f7c4f8837d10e20d341ef88250a1602f415b802d07560c4c1be8d7f10be21bc7758f49112a22d4105828f1a220532042c027004a0f7c41280bd040a1d8c6ee8679010a1f6450c4085865e09540044025804e0f7c1898203004a20c44ff4025804e080c04280d114320e340124203810a034434383df104a03bc1018efd0289080e1978377004a0b020a2c313075602f401683df104a0d3428584c3100e0adc34383450b0a3bac4c2814681df02f41a682b707be2094285802d07560c4c68c8ee506f6450c1a28efd1e92080c2c280ee810b1a1c05e802d07560f7c1898145069a209428582b7010a3464772837b1dfa3dd47a44085804e02144b889e9028e19944fa4147817a0d3415b83df104a142c01683ab0e820b8a042c0bd069a0adc1ef88250a1600b41d5831306fa30c46bf85d31dd621ac0428740828b02f4016802707560f7c18989a113fe19e4545814514321cfc39c8aa114b62aa4109820b1b761ae44038c710ae63874458886b051e183c6364145804e02f433c8a8b07560f7c189821106f22a846bf88710e62051452d8aa90c1a209c28284ff028e129432787b70a71051e01380bd0cf20c4c1ef821115422a2c1d583791afe21c40a2860d104e1df4106802d1342081c3988aa91b76215c458828f028e214c52d804b0246278c409865705a6099233cc6790cca1d4c5504145934200b41088ecd15421cc46dd8aa881a31574068885d004e2684291809d017a00b41d583df069a20943ba850b056e2064545860f1c4e05145578f491f9608443fd830f143121762918027069a206442e45d3817a0d3415b83df104a142c016802707560c4c1be8d7f1dd6174c20880551c4e103c261906d12ea1ce44eb485d817a0d3415b83df104a142c01683ab103a0c4c712837d186235fc4c28a631c4e174a40cc7750cf206a46cd804281a3157404e8687017a081401383df075a20641a688250eea17fc2a087f5061e0c343e1854d0a8e152c0218d4d0e1201e42488da310ba17e42bb81eb01a216f242ec0bd069a0adc1ef88250a1600b41d5881d062638946ed837d18623b946bf8ed71dd5206605e8205004e0f7c18989ff14da03a4791834514320ddc8a447d9861e1c7e1c6912e893300ac30d8585103221aa0bdcc15026d05b60eb80dd175903be2ea8eea804b0c3c5ed844f039e00940298f6e81bb15742a087fd1b3a019c49440bd86260f7c1a4802b19060eac1a688250a1605ec06e86e1017a03bc42f8f49112a22140b6837d100e1d441dd83c1033e02e438f814c82db0c4c01380bd07560f7c412834d0a160d2401580dd0dc205ec0778f490fb21c2c6418377093227fc1bc8a1902da3fda24cc11d0ec6009c55b83df104a0d342858313069200ac0bd83ab01de2b8446080dd0dc23d2405e8c830706080e1a680270626201c02a87510cad03be18983df069220940bd834d19061d8c01382b105be0f040cf80b901de1824803814d1126230c101885d156d080e18983df069220940bd834d05620f0405c82df033e03bc304814d173e401c309877f055603743ba8c8306ee1d8c1d5881d065e0dec160873f0932280c4fb89fd1c4a19bc1018b9b1e16009224cc40d0dce184c20685ff103a2a6c8f78a951322126449f812302ae469c8298ec323a103be18983df06920d3415883c101720b7c0cf840d104a05ec641881d065e22cc1bd837d058203bc43f888f029a173c4f886e723dd22ce0138a6c90bb01541c14537808a006205ec31307be0d24412817b069a320c01383ab0b0a02f442e82b105be0f040cf85d5029a224c441853690bb02f42c2817b0a1600ac42f88850a6d07b67b785a481bb0c4c1ef8349104a05ec0158c83004e03742c280bd03da14de077837d14d907b61ef8825069a142c3b183ab062621fc442888f10be3bc415882df154a0f0420885d50299037618983df069220940bd834d0a1600ac64180270756201c0f6837d01ba268455083c9123107b61898807069a010c3a383df069220940bd850b0056320c3b1802707560cbc29b8aa1132a2a947a4837b05620b7c160893f07822a7405c86c50d86216c42e8895110a22d40f6871f9fa203ba29bc3df104a05ec1a6850b00560eac1898ef11dda217c4378895110a22d429b828f0c121c7a426c6871dd51c7e64d83df104a0d34189858501c6201c0a6819f0e3d07b6207841103da467a38fc65722861c7c0f6474187be2094307834d0a160eac1898741109922be7bd8656909b130c403472587560f7c1a688250c1e1c948d048199e4e201a392c50b07560f7c18987250e82201a392c6c90efe1c923b1c7970ec5204e4d0895d158d0a2639f9010828b009c4ae89a10756195c8a18289028a2b8a3eccb2b15511e9639f830f071a0a123b1c6730ae91c9672b87510e49) (q (ReplayFast.packedGroup 6 0x7d4774823113ba02a41bf89ad06f626d41628377009e07d412a8e1502ce2efc36f840d03e212644f0883f0c6e0b4c2e08084815302a40fa8ee88153013c03d807d00b201fc02b805b03ea275c1ad87ad13b21eac05480a504c22784132823704aa04941c289b51eba001c3c486cf13720c9420a8dd715ca1dac8608375022e0a842778018824b0e9c4d680a9014a09844f08265046e3aec10280a704d226e400389b5063a0db41b880ff024a036c21a43a78152029413089e104ca08dc1c783a7138a38547ed89b5000e26e21d3c1f5074d0d6e0fa835b074f1654774435b809e20f420680a9014a099411b89c5138243444d680a9014a08c44ee8265046e029c256812b01d203fc4da831d06e9098613089b50802029418e8ebb040a029c1aa835b0712036c09689ac86770c74200913484c3095405480a5065e099475d8f5d040a013c12a8261139a43544dc87a7139218f48ea426184622774027807b00fa016403f805700b607d44eb88591ff227244dc8261138a0cec4d684ad01d2270219dc79b0b82044c42a90ed199d09862b68d7b0e1e33fa027c9e51382242c13089cd0c02029c055804f0d1d09863cb89e484670e1446a8bfb1a92075c8534093863a024a118c52503ea029c11889b5137a3ba473589ad1ec22702118c07b00fa016403f805700b607d44eb8b35137a0cec5ad85b9240107d61dd89b504c2016403f805b00fa015c03d82331f26095470b89dd074e3e2c58689e10a5207d411843a7877626d4130880d10160e9c3cd89e1000e1c744dc43a7874e14d474343bb863a09821d3c261058a27741bb8c5a858b0dec18e89b484c30b1413089dd20420e9c4f082c504c227741dd82051d760dfc4d68bf71812423406d89c9139a329c4e043a780b2016c03d807d00fe015c1628f8b077608141198c951f2509861dd82051d761cdc1bb82c50776081412a80a9014a098411b83a70db21b5c11887ed16410e9e05280ab1df21caa162c52d13ba47fc4da82c509fe14b44ee8539007227841d38b1e8a7300e44f080a7015620dc14c890b139a181434a452d8a5a0eec29ac2051d7514b639883bb0d9a0dec1bf89b5135a08ac6068e1f138e308c3ce87f489f7406411643bb80b201fc02d807d00ae01ec1198f93077626d429689e1161a274439884fb181514b61dd89b51c2e2774294c37b00b201fc02d807d00ae01ec7168f8b04223aea292c03913c113fe39b80a5014e38dc4d684c3938203a409644ad814a029c1bf812c8777016402d807b00fa01fc02b84c31f1608cc25689e107763e4c63583d906aa036c05280a706ee04b41c489ac89870eec06d80a5014e1b34398851d06ee2c4409680f9135912b624c83bb01b60294053812d135a100481f449986ee10041aa43bb87763aac4f043bb84660d6c1ec88230eea3a1c0214233846602940558ef90a490e9e4e689e523aa3b4432185b913890e0e43a850285c71e2429642d3939a0ab6768827d8c262702119c05900b601ec03e807f00ae1cc4106cf8b0407029405589bd13821224268414d8daa1cbc85483708293029405584ce828f208c58b858307c60f8432989a6828b3cb411c8bbd0a6a12b209dc5290d2103be0e786a7018b3f2c3fd40bd87362eb205cc30900f1009e3608ab2804b0e9c187874316b22bbc14281f10465001e3b18025000e1a240138e9514e1009e013832f0ec6009455b800700121a1c1ef83130d120d1405e8a1d040e38a468c89a9005a0eac1a688250a16217c7a488f70e4a187c0718498800f02e40a282550ec6009405e802d07560f7c1898a9b16920d3441282b70a16217c2618895100e03bc003800b03be458a05cc763004a0c3c0a28027156e02f41d5831301720ddc1be8a030dce2f6c206816d0cae450c33281df055a2a3c0a4814681731d8c01280bd040a02e455280d10ec6009405c8aa50e7e0f7c05e820506260d1452f80db061e051412a802d0756075c1d286e702da09f420681390cae06dc0ef82ad0276085c2e088a514e2377c645886e81731d8c01283df017a009c1898345029a02e418781450756084c10581470406280c1d280c50dcd080e18983ab004e1d8c05e8025028a082c1ef8345029a02e41098147040a0c3c08e871e829b0f7c18981450ec6009401380bd07560ef488a840d03be0ab43738a0310e2051c20686e7061e081438f414784aa26a401686650e7e1ce45478aa514be2ab44278dbb18e22b5a0a2c763004a009c55b83df0626209479d81711dfa2a6c1de837d081a1b9c50140ef87be209405e86572286077c2ea8006818b05b45ed40878b8245fa042c55d1ee5009601380051342009405e802d07560f7c1a68825056e142c04280870cae077c062825504223d243a880bd005a0d341ef88250a160adc1d58c470ec60c4c1978725100e002473b884c818b0d341ef88250a1602f415b802d075621ac01389a10626130c3a08007100d021e05e802d069a0f7c412850b056e0eac0128005010a217c4628885004e0474189805509860e0c1a288070b0a1ea2042c02707be2074189832f075a05a430c81711dfa2a5c1de837703ae10346944005804a0f7c189832f104a001430c8c9b02e23bf407783bd0582103418791d914c900161a683df104a142c05e82b7005a0eac189885f10d621bc44a88a3116a02144f382550986) (ReplayFast.packedGroup 6 0x1aca156cc9504f90a1613e805f80be208213ecaa314de45bc6a886ee84e70dc490f836c84db2a3453785671aa2162a132cb211da62ebc90f4261864209820fbc1f701ea1b4411742298ce60e6c1f6831f16d2106c11488750396008400f826181ea0d5a114c3ed15b9070601d87d116120702092c005171a0492106c023208904962c3905c807b010c6b0403b807600f44ba8985024a26647a7914c807726544c2803b130101061878739231100ee01d80411d5102063668739049224848e58fd3138d00fe7098e1e807b26148a68229135208344d08125133200f41bf837b12e225e40898bb3177e38540b3898d013e12e4127840d12f62d9c4c8403d930a00fc01d8263040a00f44bc8f6304c225c409289991fba25f40038e2d134900f6002803b007e098c1028265056626140928999010200f448e838506762694136898d176625c4094812b01ce036c1ae83d920e6209427c861310be3d02136c31d130a315c7e84229824a0d9c4cc4225884209b2106c20d12e204944718998841b04944cc820d06ee32fc1068377023a014c1128125133208a44bc837912ea1cec696420d930a04944cc820d04c300ec01e8f76844b04944cc826100a6089413983a1010909ce1308971024a26644c08225132a25d44c2892f0419098609287db133108961c8822520862632112c12513323c842df89910e662ce44b88225130908a609291ff1331089609289991cde08368ff8978824b049401f804120da1adc36086b9133a26543c487170f561cf471c87f7102a09cc61c87010e0645dc4c9876e83eb0e8c1c58f50824b2684092898903ea26a4101cbfb1a86052a0fac12513121c2c106811303ea20347ad825912ea3054101822906ee027c37e840d15fe09f44c841f5841a04944c481f5050a264413e840d044a0c9c12c8dfd12ea0ddc101422583ea04944c4820d050a264413e840d013e09844ba83931bfa0c9411242858cc63c0213ec03f0082273c4ce8bbd16ce2654337898c844b04944c48113007e202c0ab84b30b7a274c1124261841a04944c4870b04aa080c129837b1c2a25e20fac1f512ea080c114837b063a25e212cc39317e508a610681251312080c1bb8bdb1bf9089663a899c841b25c40fa897506fe080e01f803b0082099438c8bbd0e2e0bf44ce89950f561e243fd89810aa2133a0fac03f007601045de89950e32267439f8981185a1bd20a4c22923c60e6439f8229061e0a1480283ff16221b4486e80f500a504964c0803f007a010438a8801112104262cd8a72819b0c74124909f070e426466e906906ad03164218a2881530a8c14d815d02a613a403c40a780722a2a052cb010a7a1ff204ac96d14fd0216354802480ff1c142328b0e809f186c6fb4005809e26c40028d3313b901f64118c3b107901ee4048f5b03e21c0a02dc55d0031016604a807880af18246524005800a271402b82591399015e02b8005138a013c4d8838d137a014c02c89d50492033202bc005138a015c02789b1137a01644ea873523961b9a02cc4a70291001602789b1071a02144da8125014a029c00289e1075626e45c78fdb1dbd001600280a91399001602789b1071a02144da805913c2016c03d8325174a001203dc04f1362049405280a706de414c76f405b810a26d420a8421000b26e400289e480b3306402bc05900b601ec03e807f00ae0832055c775018a010a054c0a7015602a44d682030d2502a604289b5024a029405384c2810b01fc03e807b00b6015c02c89bd01523e2c04289c08153013c4d88387021202a44e6822923c60cec1ec89c11fce2782084c04f1362049405280a7135a08944d6832f024a029403d80a700ae26f40fa80850b2a04b409580f1016e220408442599c1e18e4321890a844b27447d280db025907d64d68125009e26c405280a71dd23b6484c416d829640aa092c125139a05b44da837d135a07d44f08e0f040701fc03e807b00b6015c05580590c6e2fec4f286430c7a27144e489c1022615dc60385bd1f1612747ce89bc83eb05b44da837d135a04944e6837703ea27941018643138a27047ed861319ce26e2101c12523a907d602789b1061e20dc8e0890b07b22d220b6c16d024a013c4d88817063a424c21090d282db013c4d88377024a05b40fa89e1139a09f4092920083eb0c3c5fb840117ea114420f90b282db279409289cd009e26c41878377063a0ab44f0833b08022fac5fa822517862f6c70f855b1022013c4d887fb0ffe1eac3328631139104961bb8125135a0df44da816d009e26c43cb81f513ca27840318202812f1f2404b4063861e20f441d840d17be48c422481cf07b23f2c411806304631cfc5e34203809e26c43cb89e503ea2784187816d107a103491884490abe0f6412c87fa82db013c4d887ab137a0c740b689e5014a01fc03e807b00b6015c055805910aa133c23c849d06ca275c3d689d90bca3e2c24489c083eb0c3c19d8401044a31cc69581d5178637d20b6c421091a4542092c377015226d4408804f136201fc03e807b00b6015c02c830f0dce2eb4257840d082a2f6c1ec89e5137205b4189873f0e7219947c589d713921ae467f83bd0bae20fa054c04f136211cc054820313a20494085865f242d049602789b10e6a3ba2054c04f136201fc03e807b00b6015c02c8fa5041902162448854809f)))) (q (q (ReplayFast.packedGroup 6 0x23ba012ce3500a627dc529802516610b1e032920e853329d41e58cc284fb0f8c29a426d8b5a28220fac039010903ee11b85f0812b05741e84085810a39ac07d904314de297414c8ab914fe02546618f1f1556127491040859c6a014c0fa80851ac507d68ff9043014e29bc5558e3515460e2c6a885670d72068207dca6f2086029c2b38e351aa22a8c8b781f501f6358c1c581a081f729bc14c9043014e29741368aab157211d453f80fb1fba2922136d1ff1c6a2a8c0fa8ab10bda0ab20fac0fb14920c9471a839503ea09b463182c720ea442448f8cb484db0e5407d8a49064a38d414c9043014e29745378aa315722aac898847514fe09b4089884c84db38d40fa8a3314de410c05385671aa23dac50041f5872a38d48b78a6f2086029c2b38d5103422a8a07dd04314de297414c8ab901f629fc04a81f523fe330c55541f594de410c71a916f014e159c48640fb83ea286c5379043014e159c71a826d146603ec189827d0fb643f213ece3514de3544500855301d22042136c1f51436410c71a826d23de16fc5a741f59c6a2a8c12a827d040a17b44458a7f23fe07d2445ca6f0532410c053856714ba2ae481391ff155509f671a827c90d329bc8f78d36902329bc0188b27014d1f3e5b188688e370194479459b9f4a403a0f8c1f104a50a6659e82990e3629fc33980a70ada419c39b8aab22ce166a38dcc4b0f9a1f3c0a58d568b3b3c0c845442f813610bc64f43d58f3a43ba1e5c3cb106e410c6f043cb80d618dc5ab83cb07a9105e0c1850287ef038c07587d887ab2a4c53c86430c7201ac33980a68797212442287cd079502961878739014a1c9a1a9c4251a490d260d184ca8607222c25641818736029c0eb8a63214e294460a848915fe438c5398c110bfe163c06d817b01fe043c2ce80190c6e15746d14131875a04c445840a7860622cc5418e35150a298c0538a2716b60e748ff8c11150e294435c8b3a814f06048f08811014e2a341ef83131a66283c71a8a8511662a0c38d8379175e27d2181ce35150a22cc541830314c629445ad8a7323f227d46998a0f23fe0d4c5434303944e22bc546818123c20c4c6998a0f1c6a2a1410883d911662a0c58d834906ee0de406d8de513e907361c591ff23f23d420c0c38307e241844598a830302289c1818d3307aa0fdc22081cd16a2373c39b830704a609a20e6cd33182a29445078e35150a3f2c0e689f5125e298a1fbc78d0abe1fec7e581cf19d10f56830878d0832105c21b8fcb07531fec2ae855f075200621c1c391171e10541c18bc483030e2c71a8d3311662a0c181831f0302266c6d88b6b0b01060671a8d33060606041fb835107aa4034067863b0daa3d421eac8b323f22a0a0c0c31f06ae0d5415e83d517f2032c0c0801f004203d2181c8c5144e2a244578303151923165448e35150a22bc5468d33161a283a459c8b314c5230e1ad88b91e950c0e71a8303150922ce4598e6b13ea38d45428d33141e0e4462d8a51150e12244978a271ea208145a248b3902229cc52880a71c6a2a14244895f151921ae36986cd10d522c67c791e0826310ac423854d1a863b040dc8130915f204405348a3863e3a72449c09f013619f2204c18f08120d5a440d16b095921fe89f911290fb1b34719870290ef2d4c41a487596a6442a439c6370bf23782437c06511b509ce19382728f3f055c08b900e89bb1e7c26e486d91ca0b4a435c6d1075e390a434c4991ab1218636a87d30ee51e7e45684ae858701cc3cf82c31621217e8fd913690bb1b3c847870690b72fb44e38e4f0031216636886d301e9215e4b289550f5a256242ac2b510a705f4345484f80862082034c06916c2363a426cc6706e120c63bf877d05a5206e54b8a7d221a18e43398a8a903332442db481784463a6a40acba91755204e26784ac8fdb2a1c61b8a508fbb35bc53447d989860b4a3d4c03914b91e9e24c82d2828f41842244005800a051a3d2c0051e9100ee01d8005245d05be01d800502dd041601d800502090f6e00283da8ea700ec0028fc08ea3001487a4743800a00ec89344cb807600142654741800a00ec88744558076115239dc03b000a44b2399c00512011cae002803b1d990c0601d800506011c9601d80051f051c7e002803b23690f1600283c48e33001401d91b684bb001412e470f807600143ee4705800a269a32cc03b000a196237ac00519f11aa601d8c6e8d2b0014731468f80762bd233cc00500763072337c0051f351906002803b0c810aa601d82a88ccb001401d887c833b001401d819c877f001401d83be8cbf00ec0028e1c879300ec1e44657807600147aa464f800a417230fc03b000a30a230cc03b20991796002803b15a5175e01d8005128d175601d800512cd174e01d8005188517160028b248b7300147654587807635122bac03b1ced15ce0028e2e8ab7001476341238076001409145398076001456d4535800a00ec713452d807600145b645298076276a23fc03b08fd149601d885a89ff00ec42944cf8076215a261c03b15bd12be01d8005158912b601d800510ed1266002803b10e510d601d800510c10eee01d800510d9023601d800501190eae002885e874f00144374065800a01921d0c00510d50d6e0028ae085a7001462342c5800a278a159c005007621a20e6c1cd0b8a04fc40d87e70372) (q (ReplayFast.packedGroup 6 0x2a0c46283d91fce298a462c349014e2a2c4628a0f063a0dfc4fa8a8306ee20741ab83551222036c42c822310be298c13084912376232e36f8113177e059c8558f5b1b8e16f2462c34902d6052454248b39c322a3a0b5ca63103a47bc1a48377104a0f640b5848914a105ae2c5859301b6437c0b548899a9e4812372c6b909161d021a4c377014e2a2c513837b06fa283c4fa86e5144e22245418a51000e28f47ed8a7311662a3c6f08b991b1a34fc3e8834891670c9420a8b8f181a41e2444ca87128612a2372c0a715160df44fa837b141e1b9c356c4150953001c51e4219861e2eb20e1c1c3151d0786197822d061e454c55e85410031077e0bc866e81a3149444e40bb90460adc4a483ab110a0d6c47886870aca077c06886e50b1e201c0f080bb0e0a1e9c00a8a5083bf0adc1d388a50f4a08640f086c91fdd03464a48823056e1ba41d387a5114a08640f08cba80a3001c51e8c9b07b20cd41a08415095235d430d853110ca22640288f5913e901464a480a71516326c1d088d9074e22941a0833500a2163c22c81de80a3001c51e853901a2283c0288f051e2d12a60038a3d193625244108d350d5a16342c9898f0ad214247ee83a113ea2364068848e83c7078c0038a3d21ae12a440f86ad1fba119c46683468d5b326c4a48a73237a438c6648c8d07420cdc40384590d8a133a254d0d703c62a3c64d8949104a0d2c1a18d750c3614c406d858501d2119c18a88891cda0fdc53984a9092a465a0f1c007147a326c1f28823104a0adc6ba834b01b616142338e6d03c6075c1c78a730d5a2942458ca850ce62a921f5c3ab0f4a232c41083ea8f4f163c1b480ec86572e5466487a680e30cac03848af863a0c9c724488b938e3ec2438d141067e132a0e0d14103811d3e3028d610e9e0302437c6b9177a0394440475d846e421a23fcb090d1a2084412847f0a0a193a38fc31d15d904ce8588bfa801b34c45364001801a000409945318a621834304894106b514c64a48a630c360d6a0f1c30f14c610541c686e7089227d423383d920c221c41a5871f04622a120efc0e906fa163430e861b015a163c19a880704ce078c247821718023d5c84440d19292298c0538a8b01d221bc542837d100220142b4856b1ffa35fc1a383e501a212140ef872b0e7e283a0efc205129211e42428709074201943ba8789099e23b454481df0eb21d742988f9e81a3029c545837d14c603a44a4858f0b2620142b4856b0c3618741a3872b141e03a40538a8b06fa0d1c102894910de2a1408e80d090df12242c78ea30c3a00ea2dfc5bf0c1218744a488308b7f25042df8a6290af288c0b38a60909b0dfc747475183ae0e241f6841508951d0e10886150ea216243a14811860e1f948a847db8dce172a3b0c30d15791ad626a86070bb114661d28d9e842b09647ad41a9870a157c2ae8bdb2461019e0d4821500ce20b210ac0670f5620dc2008b5307e63df428b862b11ae1fec6d7830f21a906a601c87ab106e08543d68761106a2d4c35a830f20221fec0d485510abe2a246d785190c7a42fa3b0c2150f5a20dc5e181d10a321f6c7f1421591a620dc10a91c50d6a2d4c03c88350eea1e6c8198d171a26413c51646b5906e1e8441a840107e63df446b90d51b5e075c35a8e50842b0c3c1d28215215e2d4a28cc039106e36bc3d58811238a0c3c1d28761042a10345a9851903522d9c5444811906e095440887a1106a10041f98f7d13ce235a408c25511a62d4c03c88350eea1e6c8198d171a26413c51747db906e075c35a8cf70fb6394443b87750f3640cc68b8c2a8fb7075c1c78efa8e6f446469546b58f561ad469586a322311ad62e081d700723b8441b88570f561ad427c87a10abe20d476d8df50ff61ac41ec83f303523df4187863711ae30448e2831306f633fc64183451c52078c89e8cc50d8e0fda35ac83716a621dc3ba879b2066345c8468f7d031e344c8e2418f861e30d2033c8370f362f0c81986290c5a36bc35a87ad031e019c4fd418f906e2f0c3168daf0c521e6c81986b50f5a29a48dc818f0bfe2fdc61f8f7c80cf2f0c31681850316019c39b898311ad1cde41b8beb071e2d7400446b594d6179454446918e7e0c3c73a90108367185c0d945db9de20b4a2dfc60f10610e2e51780e913f907368248c9280371b6436b80f5232100460088c390bb6006c00891f915de47fc34885bf039a0c741c581f116420994845469196e200422edc01100362d6c04d809f003600448fc8aef063a0e2c78a811b211516460c786b4870700642ae8663219d00460089043014e18246738fd123c20f641c14011a086029c30485671c6a00445154553891236da194c391082a0e0c1b7836d07e2140c8ed832904a510b6017802b0b210e5e8278dcc838710b469e814b038504ce437848e8037006c1b38552804b14342de401b966a006c2e48b350aa60e5c01283d908421124225830f060e04cc7e740259fce009200dc01b0aa734cc2ed80090aa5176e012806b167a1cdc01880a70c7a34cc1c886130d2206fc85385db03e22e5c76945db967a1cdc01880a7216a31822d6c63d107e1f446c685db033e132a2a9d1e12086029c85a83828797264c1e9429981d205ba012c3cb14a6009414c8a92804b238c01243cb9cd600960128a29187247fc01880a71aea159c90643958d1e) (ReplayFast.packedGroup 6 0x54e0a98a8900c61eac01f8a270d0e25240e18a870f8e1cc45dd8a8f032a073c41d8637000e3cbc51e841902421ac43ff85ff061e20844128a0f0efa0f641f38a6306b6112c44c81c71ec20e3c4fa41c38d82018c3d5803f144e1a1c0038a3d10a244fc3888a73094a070c41d883d034e0b8433241538dc2018c3d5803f144e25243a38f450f821b3c7e58a8d151e073c41d8637000e28f420c81210d6217fc41283d907ce0f941f5844d1aba13e43f4830d03c21c0a031c03f144e018c1318a8d05be0bac348815315121e243678007147a35745ea876b132601641e8832d15861c1a0a9c41302a62a1c03182df05d61a445078263151a00fc5138007147a0f2c547884b22a24694350915287971ec4360848b1fea33bc0d384ca82a7018c16f82eb0d22098c546803f144e1cc45dd87f50fee157c1868079000e28f40a983cb1d0d05de24a8657095e20ec41e82dd02ed104e1318a8d00c60b7c1758bcd03aa11344088a8f0fde1fc418387750e8e00fc5138007104228f42ff86b10c6e33bc5438325079e365c6c580191aca17d2175c263151a1a1c5428a5105d603ee07d8a8885d700fc5138263151a018c5428007147a0b7c00282eb17aa0d24150829b0aba157c00c807902a62f121a4cbd51aba2a1405387f50ff60bf41878a0f0e8a084412f86d5046e1dac02c83d1065a11b439742eb807e289c0318263151a294416f8ef10d0e25243ba8d91104620840ea844d061e283c1088fb51d5a214a16fc263151a00fc51382df0abe418425442df87b20b7c3ba826310462a3216fc3d904c62a340028063007e289c34389490fea1fec1878445060e283c8a88a8f104a001c2ff8a3d0d6241844118637076213e453982df150a08447788f250696341437785890d150b7e41f89490e62294454387ed1a7e3b745e884a7100215c40d182c50e29098e1318c191509098e031827505be0bac13186a10fe21132175c2df00c600fc5138737106a1dd43c58bc31512075435d844d061e344c50742df814e2a2c01f8a2707b20fcc5a98a3d0abe1e843fd830f1702283a13ac27516a618ac2af87a10d6211143fd42758152098c5e187f11ae1098e2af8edb10ee1fcc1fc40a98e6e20d46a68bc280b30a8414d80a900321394816805884733bbc2ba41778eb21d6c36384fd0a5e21b426d40b996a625ac22481d5017104ae3168d2b0c56100c2bf4063807e289c0958a8d00c615740ec84a880c704ac5468063007e1fec3ba8415235d04ae0958a8f00c6103420987fb0e6e2f0c5e78d4c8257018c20d84250846352451e8019025615740bb87fd0e6e09d4417412b807e289c3b18a8c80c7018c175803f144e15743f987f100323b6c20c84a91519018e175840d00c618dc6a488e880c710fc21d803f144e1acc35884bf0d5a2a3201fc063007d03ee35d8a8518e225245448043109e31ac1a48c9480c70b7c0d480fb061e018c3fd87fd08e61ce42988bab150e10340ea8ff51b222a2207dc2df000a1a1c50780bb14c627d407d8a87025629cc6088e991d26294402584a702d71c3c3dc845f107904ae16f838501761614542808f01f62a1c53189f5141e029c5458005063a1a1c4a4879f14a23d448078453009605ac10280ff04c64564270812b0472037c0cc80d1038d161616f86870b0903ee16f868701f62a142c2ca5114c602ec4fa8a0f129212240b582770b1e0da400a80df0a3b23bc47883c906b630ac15b86ee81f70b7c05d89f5141e029c5458385063a1cc4366851d040a294407d90868a630c3c1cc844880c70e64031447387b241cc411855f19a9111e3c0835a869330ac42a40cb81962f1216fd07f151907ce7ad8385019e023c475820503e62a141b8836d218232542d88bdb151205347b38a870eea2c5a154c81d12922a0c8f7847e83d32d9480a8503159905ae0538a8b055205ac2108a8e82d71034025800502d607a441f42a9870a0c741b68b65046e03fc8439089040a036c2c28cdf06b905ae02580a7151615ac2b48805000a25242068415174e20f451e82d905be12b415484cf1baa077442640bb863a02ec2b18801182238540898167046e30345e0840d151e20fc31b85bd212e127438a8a868177298c05d816b017630540538385103a17fc8f781d704662bfc54781a91b462d0422540bb814e00145318a511916283c60a832f12920f647f48823104a2a0c2ff861d04662bfc5478a731d26125405d81a91b463ad431b832b086a20ec661877f11a105ae048858c806b0e1418e8bdb088e00d40d588fe800b0014531403f8f2e2a3a002c349014e2a2c0028a85007e0dfc0a48a0e807f05ac1a4837713ea00fc2398181982a2bfa01fc9f5069200145428149182229cc528816b03ae0d240028a85063a231451e894904662a3c7498c8b1dee12540d4803f093210d4169891507c2209441185ff0b7e1ac431b8cc30f7620ea01fc0a71b8a1f4454386370d9a1cc46d183d5007d00160b58349014e2a2c0c0837f03521e5c5478a0f061e05ac4628a3d06920cbc1bb894900c61ff43fd8a510e721dd413b8005150d018e3d58062830305ac1a489f5030227d44628a3d02d60d24197837704aa11cc1c08a73182229444608489194a0da40af8530918b0d240b588c506ee0fb4467c41517e923160538a8b141e0dfc3a889f482d723140b58a84918b))) (q (q (ReplayFast.packedGroup 6 0xdec51e841907e60d2212fcf87029504d601f8051150e02bc2ca83670cf502be09a8a7300a22a1c5ab8a8f015e02ec513803f1506097c402831317321f4424a8b950995097e5318051150e04d45398b57151e02bc78f849d04be2a247f7883b0d761eac5e98a8484bf01445438b57017600fc36a893f0f7e1e2c578800919121db451e8059130504d60538a8b0176289c0288a8716ae2a3c057881d007e2a0c4a48135141e002451e8415064a3f747c689931c5a298c2338a851a16201418b88cd1bf21d0a09ac051150e0e34124883f04be10342178053026a2fc2057c051150e00fc31b8b571bc202bc0288a870176289c0538a8b06ee0dec1be8a0f13ea09240898bf321a23d6c85585bc84bf01446138a86815f02ec0288a870c6e00fc5ab8de104be2a2415482e9150a011c00480af14790ba653180bb144e0144543803f1506252435d82e9141e250c51e8a511d2a00ec67f42e98d76084471586ef21ae477463f91230e490aa605d8051150e2a3c01f840d107a1eac5ed84b9082a0d940048a3c84bf18dc0288a87007e097c3908de084bf18dc0288a870176289c01f8721151e097c51e89e70daa09246d28bdb1c7624cc0ab8119215242f212fc051150e00fc5418de307e610541928d5d1eb62bb20f1cd5d065a0f441e7815d0542272a028c1e3082a014454681e3007e02be5b983f31b5602bc6d08ba922a607fa0f9c3f308362124423902b15b21f946b541e394c6078c5428a51091200fc54180a715161ae451e80bb144e252458c8213041607a443188650aea15cc2c541e98d722c64108848903d201341be8f6b18a200ea0f4c6b91632082c1098c2b09121344266850509420efc1fb86150076163a0f1c051151a078c1ee81e915121e445998b531606146c42e41e98176289c51e83130d82201c1018c1083c7294405d803f147a00240288a8d03c62a2439f910083c700fc54186c1151e002491387ad18ea273c7fa8dc51a220954091888103ca12844568c5280a30144531417585c2132a0a6c76b0a761fe209dc7d110e101460f1803f150602ec51380050c2604ec4a48821104a0f940a68c11040601440ba41e3807e2a0c30980bb144e208441285090b26438c1a0820302eb001405d81e3144d0536403858d0d8a1b0c1fb413b8cee2092084c2b9119223bc48183e900c205e40ba87850b26122409d40bb83d20d9c547831d09522a340848a89065e00fc053893f01760aa431b8de1029a07cc2e6825f0b6907a62548a8d065e00fc0f482e9151e378415442e9821238620f4c10911660534543838509522a340f4840d082a107451e8417150a052405d8ac883d312a45468a87007e2a0c6c6814d070a25240b381e9147a3cec6888413150a05247a881f114c6027c1748fe9006912a6084843b151106b605b84fe8213042454281ad1a1e2a320d6c109150a1aec200833b040a399437641098212479c546410982122a3c049823706ce2a1c210831d070a06b401f913f0f56052442280bb0bbd04260d6803f1506378c5398c0f10762a1c3d587310d9a1c9c608849d021111ce3bf829488bf1dfc79944338802205217ec48914c506b60a68237035a127412f8dbf150d097e1c284b9096e093c128909d008a23fa0d6c14d0e8e10cc1278f5b035a00fc5468d751982213a0d6c03f029a0924507824f046e0cec0d689f5177e1f245b98bd3045d06b619d820508020e1401f80a7151604741bf825f05fa06b2219ca87029a08dc1c2803f086631d489f8a8f0f5621140a1814a8867044c0b38bc1081a3fd4547414d870a024c54781c917b6103418e8371107a1eac0a68a891fea2a1c25c850c829b024c547803f15060724206838504d2385441f8637147a34445ed831d21820dc40a68a87086610ec546831d007e029c0f98c2e887710046d044338a4627d424e84b3022e29440ed8a63011e2a14137886e829b12e40a641c9870a0722217c40d014e2a2c1ba893316ca0c945078a271dca28f2212cf5b05463d9a211ca890cae20ea20bc03f1506252441f86470c8a3cec209c15f0e810fae0c1801e866b06d421742eb9f9228f210ac2151e010b7e4d78e8684c714142848e8882570c9430180fb882e0f5a031c38f064a18fa01fc063007e289c343894901f61dd43f18231151a04ac2ff82630d6235340e78d91179a271c5448a851a2e208c3768a871f6631fc7c48853066a3622131c0630c6e098c2198a8e84c7328c03142318fc61f943d08bc316a618b40ea844d0d62054e17c81bb0a9a0062095ccd701f7294401f8a2702a62a141318a870d7203ec50782111632298a07dc15301f62a3416f8a85007e289c095883507b20fcc51e823106261b9c2338344825700fc51385ff0256298c4b789f48463054c07d8a8d05be2a14031803f144e2f6c3e1854d151208c441a843903850b7e01f8a27014e2a2c1bd837d141e27d437381d702562f6c86381c284c7018c01f8a27014e2a2c4e3826306f60df450789f5083e1b9a131c0630f7e2a240a980fb151a2a1401f8a27046220d443b83d907e6157c51e907b1d02283a118c9490bfe34ac53182ab0912477462e83be8387364c43b40fb950a018c3d5868703862a3c41d8231150e1efc07d4231907a069c35c8b9d1aee122c33241c380c61f1c3e08a8703862a220a9c15318322a320f0c30f0461) (ReplayFast.packedGroup 6 0x4454b427180222572132c011155d09460088ab48497004452d41f5802229f20e6c0110b9506d600885cc836300445364183802228c20b9c01113fd05b60088aa882970044550413180221d12097c23f083a24da095c11917d103ee0178941194a251206bc7811ac102160e6872680d31494446403d8ce6001431b814b19e629fa010c06908560c94339803d013602141ba824b05de09441e783d70862060c0104085807a19cc04f842b02560bcc625403d807a33947c781b91a9205b201ecf17064a10ac1ba803d101e07f47e48252807b0c942158375046e01a43398005010a094c0fc813107ae06d40b990810f56345c3898aab007a2a4a042c325085619cc6a38c9f01ae03ec15383cf0306021207dc42b1a8e0c943398073010b008419a919c80d30214192842b06ea04bc6b289b705de362c153807700e60aec192842b06ea03ec138867510121b4403480190f9a420429f87f8825f0c94215808506ea04bc0fc82ef078e327a097c0851e2e080c0b9832508560dd409780fb05ee224c840412f864a10ac1eb8673026206d442440fb84a61f1c5e98731210215244149058810b10ac1928673010a03ec1e74085810a10ac192867303620bcc840812f1126045c2d786f68363327c15380730a05021621583250ce606c414e8084836343dc0984085850e05cc0fa9081010a04643e68018810b02140fa90810ce6099490881b084cb1eac07f8673000a33cc6a98a95036217443af86c10f8e2a4a0d8c82507b22edc3e681b1003107d6192867308560d2c43d81b9029602561c7811a810b3394042842b064a02540fa82651f7e327a132c6730a0601cc0c18d39136d07d6215832506ea1f3466c4095810a10ac1928673012a04c61e783eb07ad025604282f319e9021604e80850372355c840408588560c941ba8085210220a40da9000810b0c942158375046e2ac43d580851b1e351c89f8aaa810b02741928023066a355a035c32d012901663b680590ed500e607980d88063162c2c680e70e490046098826500d600e48ff8085074600c400881f480d7106c1328131065e2504532803923fe02140188d75073a01ac690847e873b09940988b7104061722132c13123fe0994098831d1a6647e4596839d05521cf4845426582620c748fc8b5b073a23ac132442f995220d20faca69085e30445308df3186d04c620d813123c207d40038a22885f293400887a8884719cc002401b9016006a20dc01103e9105e36d904487d3147c288876e872317fc427434b83f203ec6b240718dba01c2194c6cd0e3904c6821813106960c9470b832882630e442158b7b02610e4601c808500d60044535839104d208dc62d9138869700e404280110fad0d26015802d06950bf68f08a4685d701ac55b42e989b213543ec42a9863a0dc4475900e85471b7463241e58b8a0c5c29941e3847a07940078c5283430c9438e8aed0db21b5c6c78117212e0dd209ad04118d1004e1c4831d0026244480140bb8da61b3442c83af0712166a053c801157502961d0872511061e9a044c1a100a3194c241868e807f0c5c267400580a22a1c053800516ae2a3a002c0a5151a04d454480bb144e00fc0288a87014e001c51e8837000a1ed43e8883d1bc210344a18a0f161a2a14366873110b6261c08c8d471b1d001601f8a83014a2a340028051150e02ec51381351b0e252454481b31e5e019447983a7117a0e8459f835b000e28f417f81e3032a02243238199107e1a4c0d189430aae283c586870d150a131436687310b42216c53941e384be191425741bb8c8e2c2c41d4135807e02948f78051150e02ec51380a5151a001c51e87bf0daa2084412877507b202be3b5876d054601645e240a7814a2a340288a870176289c05780a7151d02be09a80af037600fc0288a870176289c41b867b03c628f402389e683c700fc05280af032a18dc54680bb144e2a0c4a481e31512097e159883a83c704d40288a870e621b3405781bb036a02ec3c491db0f7e1dac8bb900b0b461c2209ac0af032a18dc01f80a5151a001405d8a2715062524542800703c6084409a8a8f193a20fc75a8ef11b0e0e9c45541e38176289c0528a8d000e28f40288a87141e078c7e48a8e83c702ec51380a5151a00fc0038a3d150a02bc0dd8195013a18dc0288a871506252441b8c9d0cf63bc46c3883b05a61eac211830f0e722de459b906103c502be31b803f026a2a3c3408523015e2a140288a87007e029454680bb144e2a0c4a4883f10760b940038ef1193a361c51e83a71226250c5078b0d0f7502be01f81350d0215340578051150e12e45e94135814a2a3405d8a27000e01441758a86815f00fc0528a8d00a22a1c05d8a270cf6029e00382ea814b0144543803f015e04d4539825f014a027c6da40a580a22a1c057813514e6029405381bb008e02bc05280a700a22a1c09a8a7304be02ec01f8009147a0fcc7cb89931c59029e0288a87015e04d4539825f007e1a0425c854d17a502960288a87015e04d4539825f0176289c01f8a85014a2a2435d80a70d020aa450782110dde0bf452842a9861e1ce46ce40a7815e06ec0d78b9300a22a1c057813514e6097c05d8a27007e283c0048d13147a1dd46b540a580a22a1c057813514e6097c0538a8b0176289c01f86d50f7e1e2c57880a50a76151450780091396)) (q (ReplayFast.packedGroup 6 0x1eac008873117761fdc3fa8195061a157c32b807902d220c2182c73f061e073c5e38abc848f1b241fb401390161b4436982030266350c1298304801b00341758423002615b4316401384ca004c1238b2b02d90c160228374848f00341b382ea801b19cc0a58775001a091c0c18503060a088c7434503848e0c740c143058ce606c4006824703060c143ba814b0d9a1cc438084790a05154608c850c8a0732cc1e6cca503e90c160a5829d0eea180474382230711091e006867302961cc436682650026091c17e83cd03620c142b1856707a618ea27bc3030bee144427b4145865a006460f90cb0289131631b85df0cea1a344e3855109890f4e4c385df10b50c160a587310d9a0f3414e83050c6e18f44c383c50c750f360d881f508621594182c8070e9220ea123c9e70ce6052c0068247244610c43ba8ca32015091e3ba814b048e1cd4366830517da00642818249023224ca182c431107d091e39a86cd0f96091c182872d0ff2136c38042278e7e1ffc2d287f705f20bcc1e983cf02b6202c611857e801b1dd4339814b002616c4006868504ca05b40d8865b078a1a441f988330bea17cc03c8227203a155433a8297079a10347fa43cd879a202c2f483d0879b203c38383cd22ee0c0a348c6730296004c2d8800d04ca06c40b6865b078a1a141928415071a0dbc658834f099a046408b8675193e0064276815b096613446b384768d0b19cc0a580130b6200340d8829d0d0a0944309814906691a163ba866c801b0994006816c8b6316c417e826502da06c40098673082a0c9432d8b2b18ea158c0a5823706ea19ee266880e8cb746fc0fa45b184ca19cc0a5883700120e140b6831d053a392c6778431078a2bf4350457b800e060a1c4c57719810cee2fa867a828b058c1eb401d871215ea009c6730296196c00e82fd00260512130c40d16cd051612881b1053a184c1898183071e245a009c2fd0626060c05d838f03620c4414e840117ee0cec009839f01b6088c1308491028a07d46f8857709ce17cc319401d8cb619cc0a5829d04ca1dd4342842305d63f740fa8415071e0c44607816d0e620dbc2d8801c8d0b1dd46b581b10cb60474138816f04a119fe31e847e8cb719cc0a5865b0cfe0e14348880904a20a740d8808f1eb607d421886850e622412342c08f1eb607d4342816c8d230e14660816d0292023c34886a1998240243cf469183ea10c4342c24b100a30da340c4d309a119fe32d818304a205cc402829d015a06c232dc7751ad6196c17e45e982c617a4368880e85cf10541e7826905ce11246b2911a8cf717cc03c46738dc20e7433981b08ceb177c2be80188ce70a743ba866d0ce3159c30086288cdb20b441585f316a519861bc81728cbb185485b465b86262c740c1463389a246b4002462f8db2418a316c20303e918a6579824a8947037c2924373896a2f4a00dc6d90dae0c741c483af20ea006a0fdc6c10f5e2d1a0d7c7971452108c5fd8203144628940d78601191a0e3c25189ea835f224c210846d0cfa477c0d7837306de113c0fd830f16f6094a236c42108d9189e2b6874f0efa3582312c32f06fa13840038a00827304e4445401b8d9a006a2f8c6d9049e17c217ace1505ea059a311c3b1042905160118144855b1d1c1564003862a000a310c6431c61099e40182668547159c90341ff80e607fa02cc2a300b1143e405850e81771b4405d41f3840607ca301c0731235173e2e786848bfb173c31945fb8b9e18ba00fc5cf003d16062e78580800b17ec00245f78bee00122fcd1c30009058e0b1800482b3056400244ed89da00122fac629000917ae2f5800482ab0554002415b82b600120b0c161000917a62f4800489cf139c00245f38c4e00122efc6710009174633080048b9b197400245cb8cb600122e4c6250009171e31180048b7f188400244f189e200122bec66d0009138e271800489e713cc00244eb89d600122bbc57d00090f162bb800486930d241e241458712232a007c00f02890ab637082ac8007000c39942798d9a09e22d8c02310f916be40e8f108b47173c434427d87c209f2099c42102650ed637083b48b4315ac8f5459b871e39ca2c2c67f04a107fe0c881fe80733d6c01c457f8e7e19d22b9c5670d69155e1bf8bfe8aab01dc43a43f780560fda082c3890dbd017602e81048a671e5c849452f805a1caa292c02f0e49143e3669190864f00b43824321883a397a095c327025502ee19080ba83e73fe40f9406397b6018a286c38511fd11ae287846a87330e6486d45038e6a472a1c9c6d50fa9054e1c9815289fb1f1c7d844e197460bf226dc46521f50b0616082ba8503271c1404153822609647ad815289ab46cc01044d18be60012238c5f9000911b63e6884682a7092483a83731016055c25b90bd02a616f2181c5fd0009030e2538f3d01861edc3dc830285e3044c12c8f5b1e022afc1d882450aaa134417882f91016055c236877285031ce4124836521b22ee4238880b05011346089839306e1133636886d3022d131618387f88073324401c44a986da0e141c6800880230044770446780221f6a006c011001910c6008881a885700445f240878022021a20dc0111e250fae008897e878f00448d443a3802240d21cec01122b50d2e0088da2866b00448ba405580220152177c0110b8d0aee0088a18853b) (ReplayFast.packedGroup 6 0x1228cc1cb1a1a04441668fa103791016202851889eb13c43b544678d9a2fb2232c2150aee110e27885cd09a111062e08578887b18f430281c087fb13ac26843b3865e0dec160439d804229221b7c1d907a10d8e305858a859317fc64085c6852f47f47cc836e8527058c2fb41c38032271c783412d9ff20bf208dc6510d1d032603b80730bf9011e366873110b500360d88297001a1dd402380c9106a094409686b1035215740c18bdb08960ddc1c781730236277c17e412d808e1dd400680c9106a0e7414b81d5039e075c08d82fd0d0a04b4210841d17b610fc21e85a50aba1fec2a3850303060c741aa83b310bd04b60968183035214c4232834a825b20d428140c9801a17fc06485c7025a075c0b98d2f20fe060a096c00d019234ac18685c70ace011c132844d18e610545ed818305fa15348f6816c819317fc0238297001a1dd41ce80c90a9a1cc45dd8bdb039e4814225838f070a05cc0c1812d188207d2096c1cf0e6204644c38d47182e13ec38440c9873a011c14b800d0eea092c0e18797019204b43ff85a50d4e2422096c0c9061e0c3460a821515fe05cc0968183070a042c0f640c98e7e305457f817301920c3410a812d03060e1418e8355044607b67ad86a0825b3f7c12840c98e7e0aec1258c1515fe05cc02580c901d20de428182fd082a11340df812c8193060c1c2831d18e60d54111869f0d4a03220e1c26502da1b040fa81ed0386211472e82eb205208562df85c900f107b62af855d0d4e2f6c226830d0fd601e442285c920520baa0e1c7ab17c1011e14b800d0eea0a4c0238363073a070c1b1825103da0fbc1fe857b05f907b610a819103da305457f817306c609442ff80790b7e0b242218f5108810b260f68c1515fe05cc12886f90592110e1c284419fbe060a164c56700f2157c0f68c1515fe0b2420a843908161acc72a82a88593305457f8173187e119210ac19103da1e5c1b184f508ca0cbc10a80790816146c6a583250e12110490d836c842b0d8c0c88077061a0b2461087ff0a821c2435190e083db08541c6873f03c2014c6cc8078838700341b1839d0eea1b34233404785260a5c00687750386169c0f686cd10b6107c0e78119008e1ac45b28d47130e157c27d8b8883db169c1498297001a1dd43cb84f5088608541c6830f00a607b227ac41d086e1692221c5a7052600343ba84430fea1fdc2ae83070882417c00c44438eea0034149846505761e5c1ec909b08860c1c17b91d90b5605cc60182fc8887070c1498297001a006427a811b0885169e0e1829307b20a5c00687750e621cfc15d8c1515fe05cc08d82fd08862f6c601846583060e140d48d1503921a440f8444385fa05cc15d83d9013e157435886ab0872110c37e84cd0b4e300c678818283870a4c14b800d0eea0e740a5840116a6070c0c1855f039e075c21c8443088a05cc13a87ff01d2271c125813100a60d3c36590551eb6159c13d867319b10a4e14b800d052615741a58775001a0a5c149809d08ca2bec17581f50a9a05b4008863b97c2092a2a6c00d0aba1dd43e487370fea1cc41ce446584ca106c360868502d90a4e14b800d04ca1dd45ed82930d6e106c360816d08ca119e0c887311d0e0f5474b44658e620d2c5dd81cf0d5e0fac23391d9181a1fac0ab88af08ca2f4a149c1f5036215941494503800e0942149c00d0f2e07d414b800d0eea140c0c18401035241cc1ce834b05d616fc28d864b06460a4c5e38e670fe9140e17581f5052e003467f82fd20c2140c0b9811b0bfe3102281c55f00c6075c0b686b1049611d42df4297801a1dd414b839d0a0620d4695869b0d321cdc186854d0c572f6c226450396a618ac4154297801a30640068797001a094414b873102da18ec20e830723b21dd428186c30d21140e12882970e6205b431d8503001a172c20e830723b205cc0e481830d6a17fc69781b08a070bac281824b04ca1b045f081f48c77092c0068d4907620bac0fa863b003240a42e6463ba052174214bc775001a196c5ed8251052e18ec00c830723b21ffc361c1a90d321ad60c1811b0cd7001c17e465b8aba15343fa463b82da19ac2e886670aff0bac0fa83d7a052092a14bc6cd17761c8c0e781b916ca351c14b84fb0e050a5e124893285271cc432d411b801a1dd41928415098e0e7431d811b0afe2f141e7815b07ae01e41868293052e0ea400c85770a9a19ce2a384d087af1054192811b079e2f142bf80770abe0bcc15380191aca173427183750d5613442d389268237131c0108415064a41842af811b07ae058433989270b960f142d584d10d22138c00c46738abe0dbc1ba844108861a4433986b08d5b00cc461463b8eea131c1ce84c70c76060c12881731fbe06c2348c30705ee1fea2d5d0610abe1054192826906ea110c72885ab0d61196e32d816c8d0b1cc45dd46738abe2f1c3fd85150e621f7a08dd0610abe0fbc20a832505e60a9c33981f904e60dd4221811b03721ac2179c30705e61fea339c3ef054e0ec40fc86b1088609a232dcc37049518ee20a838507da2dd4224822b04460c1c15388a28be716fc2e491570be518b62d880188be715043ff81d907f117a60b085d1039e17dc1e283ea8b6315742e686b08aff05842e883d1101a17da123c6c7048d15568a9801882bb05740de4503801a010c13282710eea))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c55282cd94be39c453842758f2202a405c828d0e8e0e94202830f04ea299431e8631107e1eac206851308921b7c5a9428d880a19b213acfdd09ba08c65488a9301aa1ae458a40b98f22080c05c82eb146a2a94538840714062ab47b5876506fa03a435c856b0bfe08c205cc0a9036a1e4413a80b9078a0e341a781430cea16dc2da89b309a20c0c2fa8dca817309d40548791040602e419c42758f1609d4336427b8f161f148e4853b234509d63c580a9061e0e342178b530172299431e8631107e1eac20686df0a2502e605c8a290bca28aa05cc5670f0a17945298af90d9502a605481d7080a0e942e08efb1ca221da054c79104062b540548d17017228d45528a71080e280c37b8f6b06fa03a42e3856b04631364622883481732e9417540a9817202a42e382cc815302e41c6879115aa19cc68b8053061e02a451187d714ce29ac534874f14720c4c32e8563139e31d424e82370b6a09ec25f82050dde1ba458b40a9861e0e343c9848106220c84118801904ea157439b80a908721ac2118c38d06220b243398231051a1d54270831306360c645158935144228b42d487790ef6159c4e784a109860b4c3058af285930fcc173428d8ace0e3468b8b29051a2a7454f8a2b18ea33fc11b826914810a362b3830f0d321e8c317856723ba33fc164828d098e290a34cc69914b11e8e5108a2d163231d4102823721c91d563aa8a2e87f30c3c11885a51efe0be42af8b5307f221da339c67304c91bde51a8a71080e1bdc5014793839e107c227433b8cda1e8c5e1833b18091e46187873904ad1e3e0ec844c8d33122434c4257871a054c12b434f871a0fcc20a8983064a32c41a78f8d1a9e3b2415347859522299c71e89f883a32a4c5348e3d13f505061cd81d101f205023bfc37d1eed1d8e4fb8a291a5e2992301cbdb052d0a6e367829b09e2180a3adc2f503e23852165c2cb0d6b2f6c31f42cb8daa0af43b886b505951d6620a8f8c8eab0df44fe474f93e20df451147498c6e18f41e285b48b670f1433a85b28e8b159c3008fac8cbf17fc2fb45d389e60c0a2d9c36d0bee058400c441d953e29641c58f9481730e341d8841d064208fc28980b9101620342d98e028ae71d3416044d7832e156c7b443c38626192c67f921d0e3638a42b986c90ba60d6c32f84d70eaa048c1e1426f93d628141378a208e871f5c505473d9446159451246e98eea1ba465688348e6b159c6ca40d18096155c09481c702060342399c56d1c15029e1fb80a7068d19763ee880681330c741c380988a03197425144dd8c02115e31e85672282187c280858b0bb21f444a5845709b9041e3df8fb080d301a408346118d7236348ee88070b0e12ba007c00f04122c62280c6110a010ce65328fe30c610afe15f8c7f0d76477419c4721878a1c8417a8674867315d440383170a4a163c19c90fe8d2715ac2b482d30bae23742ba8b19001d115635d877b0e650abe7268a94823f1f442b28495055e3c7c4038df9095e132c18d8319035a1bd422a87cf023e1a4a399c20f0dd91c8670a8113046e22a42de42bf98ba1c820c8cbcb17c60cea017c79110562ccc0c886cf0eda1dac15f8b0300f100b6017802b005a405c49a46f1971a2512166c3c505990fd640383f50de11cbe242847b0e5b046c169472b98ba31fc74a857505a51c9618b852507ea1bba375c77517861bac0b485248e4708442b386bb1c160c5418b8c7f0dde1c6c29242e9994a17fc6f58834851b1eb42b3880723ba31fc38d8723062e31d41748879051a2c1a391c71b0c5e1c8663f82d28e37159c305911c8bab29ec3258cc4859317fc69582c90b160aac24183f689b31dd45e186ed0dd605a42ea43b994d229848148a4c81cf039c38d43b78822103c35d85671c160c6418d83b90bc23a0c78683b70e96136430585d70dd91b5e36b8bb480931cc4366804906451c3653586bb14cd1c260b085d10bed05d60d381748e0b159441e849502e908f6284850b1949079e0f3823c8dfb120c40946f9900e0fd458c46f78ace3daa0d6c5651dba32e4365865303591b662e880188c5f159c703446388f6136424f8462852715dc14941e383c631d21afc35f150100fe18a803e896f40a453a408d811a38420d0c71d0db20682213c5b50b6e12dc3178c9083431c740d086d7084e10a408b909d0b791b7e36d84e90ed5169e2d381611f951b4e5108a25205228b2368ca0d21223472361c31b09fd0ede18d83b7160e136426b88128d6b334443046a79bce20ec31e8a748d4b18e431e8a808d472d9c7348a7484e70904139445d834e117234dc24f04e51a661c5858e8ce730640a58747001a0e8c6db465b907e1ecc1728651892a132a166c82b105e0b3426885f716063e821b6c4f109a10256011832d082a093c1b6809506e917be00682650496052c2a981b08bd7008c04f8793054d16ae6538a988b2301e470f8357039a1642228c5bf042a41cc186878f01de11422d3c15b07de373c0b144418b7e43c42d881d887df13cc36d876a84871b64121429b853646340ec85eb0bdd0c262e083b11eb6110440c42cf86120fbc14d82ce88cb13c430189bb08c913d636a87d309e915ee3b5907109d601e22bcc6310cd9153641d8caf0d190c9e37586f30d7e0ad419345478c1216c2202c30f080a2f0a2a0c15b170a064c2bb80f309e6) (q (ReplayFast.packedGroup 6 0x28945108a0504de09dc77b8489093a127c2d08c850bae1d72009c0010d0e014c6138d6300260fec02f810114ce282c5868a6a8203010c650857310460f9c1f2841d0c360afc1ad8a1313f229dc52a889901d2159474c81c70aad01464039159062a0c5c2924013800228cc5158e1b145e288c512873d0086000451989eb126a45646648823192a11cc169866f00a236da000c01318320002058c55f039a0d2c72881cf088a14542e74001802641fc0098ad50002106c19d81b10306159c0098cff02590006000833a80831aec8ee872b19fd00060098041000204040588a1d141607cc1128567212243f2080c00100261e5c55240e783b200640e7844a8003004c020800103ae039c5098a17140a282c35d838f1df6305457f8b150da20c5c26c84c681cf004c0008041016225445158a9f14ce0e3c2b38c1515fe29dc1e18a41064a0b22058c0131ff2004c0008041016229ac5178a45076608441898c1514b22bfc2448b151d4e0ba43ba8db88163004c00081d7008202c41bb83b3214e3bec5118a1f0ace288424483631a76122400981d706220c6418d8c0d0032157435885450d76115462e86ef0dd6175c43b84531b6502c600986bb03ae02c410887230dde1bb451c838f06263bec37440b18d7601045118a1f0ace3174705831b182a288457f8489163228942c584630c16175a000c013008200045098a1714161aec2b388071ff24242000c0410ae6004c7fc8001153e29ac5178a4513fa08445b74001800227c44f5872313f100060098ff9008215cc34380b112a228ac5338a41062603a42b38c3f0c16181c72b858f1c520d1c2ad852f11323d4c0008101038e3d82058c0130d0e02c205cc64b076e39a2058c0410ae6115401680b1144628842b38c5d0912012c7ea80e70b1d02c622a86bb04221c8c05886ef149a314424381648163115435d881d0e4608443778a4d0dda421c6ea848708fa0b5417f825d007e22ea054cd350a49019e89182be8093357c1088e2a805f19143d9883a803f18f43e88b670c0221c2009c013063a0e140c88bcb163a102428f85fa8027007c3cd8d6b0082004c0d78e7a8027007c017879b0092019c05c879b1ad60cec02080a908420f745a6801316a6146c05885811e1d019e05c879b1ad60cec53a80d5152a15b45958049152500be00f879b1ad601041018e7b005e007c10180b90f3635ac19d804100ce02a205cc0411666383447a8b52815302a4559811514e234c455640a9a1aa235c318402f803e0cec02080a90d9e00bc706806704f61f0c2ff859b0ec502a600f8a950f3635ac06a833b14ca159c0338b2b1525019e3cd8048803f010405482030172019c1f9841513060c943ac8fdd0676353c4919153089a0c3415382011aca4304582801f03fe131c3ba87ef17da04cc51a819f145104ce099819f154a124c50e419f8e8a0ce2099ca911422178c54940678152080c0208e7b067602e405482030082019c5528ab3143a1c8c538406780ce010419d80b90152080c0998e7c82cb0e9c02588bd1e9504ce02083b3103a435431e8a411272281c5228e050d7620ec68987b50f661d2c3bc8b6704ba132c402819f0bc102e62f380a90406019c020833b1cf602e45528a9b143a292c08a8a710c02159c7768b55198e1c6c69a8e290a4902e63a38e7d21aa137451c40a9815202e41f9841513060c943ac82c9071e249c6a7837522a611340fc911a81730cec0548041017210848668c4b035e04cc5bd87350f561f340ca8d170b361e140e88b4b100e05948488317053e40f459782c4817308c405c8aa515022acc08a873284632a4454a8a7501aa1cca05cc0410d4a00245228a3b0ada196c35340a9a3661e2c19d85e70e6a01040548aa51502259454d8a350d1229c450e8a4b022a18e4108860105d2323424480eb01c61da45aa873b08b502a60208e7d0082002451d82891471019e0a5829d067619c40d8404180823064020879b0e7e3dfc18780a8808308c4033879715aa0cec83f8041150215b413a8aad156602e408a8b2a8463019c1878041071a0a94540806700820c3c1c682a5154a09d419d856d0462345c1738a71051a297a173c0b90ada045440342a597f610846b9813284630c3c21d91b3046229c451a8a9b1f96180420f8d251bd90a263258601027639a2059c643189a3c7a033c041071a02e405982751a2e0cec39a83b900ce2a745218a57051a0a22033c0b304ea010419d83b90e6a345c05c838d00ce29dc51d8a4f19fe2894146c4011675019e05982750082019c19d83b9017211d451b907f05130ee436983130901019e13a804106761cd40338a9d152629a43008af314ad019e059833b04ea20dc0338daf206617947f14275871a0c3c39c827480cf010419d80670c6212da13ac7e116a61e846a5882a83d307a42c38864816702e43c582310f5602cc336423195aa1e2c05c830f0ff614ec578905710161b746d0832108060a9205cc38d07e6233a059cad5127e10ec318823114c9019e3188a5280830c3c101843300ce1e6c39f8f7f008202a63cd85610a2e0f72020c73f01661e6c144804107f1019e0548203017210140338a9b154a297c5388e710cd9019e05c840504ea02a43c88067051a15e4532428d815202e4202879104ea019c7ee866d046318c41184275817202a4101828d04ea) (ReplayFast.packedGroup 6 0x108c8d981af01f6159c3048c3f025a075c0e8830f074a30ca096c9ef076a27ea07dc0011a2e108c2b3812c81cf182407d816e801700040018153001625445518aa501ce04cc0c989f8826700045518a55000e290464d8a9d12a21a1c07482a30b960f140bb8133187e05542ff8d170bee056e0ad8d910b4d04ce00080e906fa2a8c4a888051ffa2c8c1f282d30aea076c0ee8c75153e1e9441085ff026505de30d84850ec905561be8c9b191630fc7b5880708f60c5418b803f09860e841f283491045039e52a8a9d14ee44ac3a3800112a22a8c2b28ec3094e38fc02e89f908ea001c52081d701ce1b9c0c7844120c1039e00089511546159476184a71c7e01744fc81d7092a018464580071482326c1d985430f4a01c4410882305a20e3c0aa83d901cd0186072806080bb1594645917d094e326c1be8f6b020611ec261805d05a6150c07240618aca201c18b831503ca1bd47ec400b8d0e000c0a981e700c21ae40718b2902ee326c00591dd1dda19e41d9837d0076010c17889ee80c3255452b848900c2200435f86bd0d9609dc77883f683cf0004343896114ba354455586b900c32c64108820b04261be4402803b0aea018443188ef077e3f540be8c310099038e0f380e30d72326c59481771dda159401d8a4e81c729e44aa8a570aca122464d8af30d96186c07186f90792176a0f3c001233229746a88aab03a71ae437c41a1a3ba05da0cfc00106fa477435c80e912c2201c8e7858f062e120c01f84ff120e229c46f91f1177a03940f38d13196e0ae43c341779de2326c74682d30aea1c9440341538002000c5198935145628d4516815302ee04740c9c16f02c905de5168a211e32489c5158b1902ee28842448f890eea08140c9805b0ae5064e0008a33144235dc2448f890f021dd415b82050326016e187838d0f2643947e5824500b61fea0c9c00113d628cc5108489126a1a1c502826f04123a2400a830111de172c1e2849903323ae20bbc001145628b45198d771f663c6449a80431efa213c58b8823107a20ec388861d056a16e20a9c001146624d4512873d1d863bdc24a87410f060a5458b405185fa004e1ef88268007004c00181530301000e00181b1002601441d1800103ea15941288f65127e30542b281d7071e429c09b810f0032162c0aac5ff0a8d0146001841b001a06c40fa85650306052c1d183f4800708940014041800245bc67f8a48800700040208a6f14e2288c53380130322001c51c8003033e2982001ca23034224fc08e8a4d000229bc5118ef11282282c8fa8fb51a0a3ad400182d30d523f1c24a84988083004c028804102aa0602075c001154629746a891dd01d505563df87390726090c18440eb8002286c2f68ff31cfe2c6475b8fed1e62142c15c83f680e31254195405181d6055402087bf0daa004c08e893f000e1bc40288a41135641c40b780710aed01460aa80eb0082001c009893f0de21efc08e816f00a21dd46c8882303a617241ec8541146e381475640eb800205540d0804114fe000455189610e8e24fc50d85ed14ba3fcc58c8ead01d63c9411e82b90d2905560008a33145624d40208013023a05bc0aa81658b960f1478041558e7a24fc5028001146628d451284951dee24d408e816f0002289451989350f7e288424486cb15e6036c2ff80510eea364441186f303a60f64107819306560554168862c80a313d41f784bb02ae32242bb8aec808301440d08013023a05942e08041008608044a8834d148205bc0bb4201802601440d081650082054c0e8404180022ac40a9804083e7172c1e285b68083000455189610b82286c0208723149205de2e583c5084d05960b2804300a2004c08e81f312a22a7c5528a770aca332441183e507ce05bc749835b05a605dc42741f382ca014408a81d180861e648648db882cb0004028916f233205920d0c115076505960008aa3025b354437c8a5c80a304b45104013844a01440d881730026092c0c1814b127e24bc15d401380a2003402881730362004c0c180e9000209441518165078d06460008a6f0086299c3868d1314160d343eb8a3882671344279829280a300040098687026601444a08a6714de1c640038a6b033e28e2028c051127e067c00081911482001c55141918322001c50389ed125e28da0cfc7bf0daa24fc4d590711eb601c611a824f00e106460008a0114ba24bc50d40518002014455189f9008603a41a682a3148205962e583c5034101460b2804300a227f42a989ee80a3010c1be882307ca0f9c20e824d109e45c402882d282cb00044b08ab1140235441be80e9008229242c782a30ac6172c0d041338002004c2ca870b0d0e28cc5158a2313d628842448277025a24fc36a87bf140a09bc7448015093a149c4778c851e0e322446e897b0962114c08b412d800228ac51980431c3630aa080c3f10f1d0146074893b0aea163c13380508027004c0c18101022b0c3c1c68793050104060d8817301d2052c15d83791fe6092a024c1610bd20b6c10a401380021a1c009893f0f7e15cc6b183fb22e204040248a67141627c48fa8a4d1de23ed402586ac809300042b98d6322e2326c0248a1313f229dc52a80e9189e159424a8eef08f60342024c0011ac6326c2b99171009209b4778804f125608441698495172a3ad424c41018002358c5158a2313d6))) (q (q (ReplayFast.packedGroup 6 0x6cc19840c1818235821a4ca17181e28321a1c17505010cee5498a9507962842199c26d054a33bc140413b96ce18f4302813a83c70a043608d111b8a078a198cf2f05a505d67fa8cef02ea31d218cc4150d2d03261928f1706423e62000c00101910c5e00085aa862b00042fe431180021352184c0010c4900f6000803c8043000401042ff8002168a178c00122cd0ab600082ac850b000414242e9800219a2070c00101c10b9e0008f6c85cb00042c242e18002349a151c00105450b6e0008d5085ab00048cc42d180024862164c001231d0afe0008ea0856f000474542a780023762152c001222d0a7e0009144852b0004898429380024732148c00123c90a3600090f0851300044b0428180022ac2128c00104a109ee0008a3284eb0004500426f800229ba136c0011555099e0008a9884bb000455c424980022972122c00114fd090e0008634847b0004205423580022a8a118c0011435084e0008a48842300040c1866b04a1083e3c18446832318f40c8420b8c0a46cc427420182b62f120f7c6370605031635c848b1f6628a426f80c5144a2c2437280650332064c62f41e982b60f444cb81d90cea13c418141e78c6e0c0c27591c683c70004555848b095a2cfc21a88ed156244c472581e283cb1fec1d4855f054241845ea41db83a2074e1f1846083a3057c35c848b1f661d0429a806e8377000453f864b0ada46c2028cfcb0fea1fdc2ae80508343201418d84950b8a10d42578d7b11da254c27f419f800233fc1ce41919ac218143ba854c82a715b43258de7172a12543e8808c80d701ac00c41338ada192c63d861e823f15b4071845d1cd103c60ea81008077012c01d40eb854216ca071c02d0cae379a06ac17d0dda3cfc15a868a80a30c1c00c404f8bf206f201dc35b07422264441922d01e100b62b68e691bce12547e382e50119000e000802d04a206c4001829d0c26060c01d91b300a100ee000802d04a206c4001829d0c26060c0a582eb007605b4125804f01aa05cc7ee833481ab0004128861312dd029e0008502809f0004128829d086207d42b28ec31c8e20fc026c7d10ca100ee01681b10296000c1d18001053a092c128818312be07d401d8041871a010201dc2eb0576279c49782fd1fba05ca019c889178900b6000802d144629bc0038a39009a00b45118a670006299452681910e8e46cc538800114de288c7788d87128232741ad890f11720e840038a390fae282c8fa8f4b1d6a3fb4025852d007e06ec8a08343103e178a016c001000600b40198951154628ac1be89f902de22c400380a71fba2902019c003005a0ddc01983b3009e01041be80e31936001c59480870c26019c5c5803b146e3f744f7408793ee3f7451f4041984e0104029404f800200b4001803306fa0ecc1bb8a010082000455586b914ba0df45008a9912c2038c7508fdd04160cc452481e9100d010612485dd050100ce00081af146624d45148a351442184c2448af3209645044008a2f198e3a342c988250f060cfc0bc866f0e82002449f8a2c805b0004001802d1546440c5488a2b1c8e2904427882510421d1c8d983d90eea2a9422b8132805b000c06a802d084646cc2b3803303a2010404390fc80831ce43e3830f16021ff429f88448067000452e8d5122de1be2016c00100060354020804f091200b40198ab915562a6435c8d770df2201401d86110c2a4502020c00301aa00cc00180d501d60004187873904ae24fc4a191990081035600081af146624d45148a351442184c647848915e6450402187830f022094400856b0ad22c642c9833f02f21d042eb8a2d127e2812054c0071471029e0008a771522186455140678c260ccc466404f809e108c8d98067008630f2043c001084646cc26a80a680cf00042b38a99156218047768c7f0e3602a42c5404f80ce00ce778803323a6013c0d040339006201401940678002258455c8aab15321ae48ee8d7700ce1844403905b0c8e06648a085751e121854169406780022ae454c8d8d100a0c4c033808714921d1c2ca8fdd033e2802053c001062603545248ca700860cdc411404f90021afc35e804f014d019e0008805100600b40198a9900ce2ac2043c0010de2201440180331572445c54c8a7f107e3a4c08f400b83ae2bfc85386231829000e005814b000606c40c1824b074600040b686b904a209c40e9856b0ad2021c58c820b099e076c10981530c360e820edc61d0b25021e0e985670aca07d42e5856301d205cc0438e5880a30034010805082a715ac292859281f7273c63a8ff505c21712019d1dd100e3bc464d87248017000c0058a2314ce1f740198152816b044c11f8622809b1f5c1d9403380021a1c4a08a2314de29a4526803314c2001c51c871914d635dc2458ef11f6603ec1d388b50522076c2b1871d1a3e1b6c05a804d03de1d0a0edc8071dda0c5c02640fb82d216641f38d910b960f1441285a70cbd013603282d311e6130c2ac847d09421322019cd7709163bc425380330ade15c45de880503261d0424c819d058a03ec431837d0099064e32a883f034634fa0a9ca7123660642099c5a7178904b62e2886e81f70f9c6be8824806735dc2458ef1100e3bb424a83170b8a1d042cf886f0dea08441bd8032801700040058423035e46cc07d8aa30c12010c41383df0042290207dc0030016) (ReplayFast.packedGroup 6 0xa246e281a3095e08c4714835a80c31a1c0018061126a288c5168a1f144a1cf45108ef71b8a33242538ec3092a22441dd84af086a01c471f889511e60f8405f855910461324158847b0d860f02030c687010e001c0548bd90d9e1e248998da7148628dc51d81011f8e224432a84a70e7e03fc71f8095071e01740eb817b00c2036c40183471e52163a02ac595003e1a1c02a807b145a287c5108f7d145e1b0438884a502fd01ee001801f00aa01ec144826d04de0924109829505021b041898cff0ad215ac3899227046e069c60a8231058a2bfc20882751082066c7b041a78b961cfc18781a703ae17041d286af1ffe08520d3c05304ea09fc0ccc205164505fe41d883d1b8a1044332407b80aa01ec0038a43140e03be1e58a4480f7007c001830f01de1dd45e681d500f503be18780030e7e007c80885a505f20bdc37380532449015600f800300aa09ec077810082d70f142e5844309a226cc27985bd0232086c08b40ef8f121b3c1e2816b101e17fc10a8157104a0c341f783d901de1f0c31540558006007c2ca868702fe09b41378249042637140d18c15046201543a98aff03323d8413a41a38f121cfc1879011009a1eac0e7883d081a0b5a0bfc003003e1d1c37081010e7e3054054800719362f6451b816b0bfe085441082ab0f4a05dc57f89ec82d71cfc3c486cf078a172c22184d10bee45dc38389930eda1f143f3817e82031e2436790a0816709b41248245052a214414040ad800e292a04ac007148628dc51d8a0713da3b0c2538193009605aa046c30f03c241841138bcd03aa16c40804087800e290c51b8a3b11ae2144522407b869a235c03e40518b622f6c227404d8f12014200fc0870006007c5148267129a2a6c0268041001228fc0ff8a9514ca01ec1508a7480f729942b382670c121cc461e877518f618dc19280471fba430408c807b08550206418876705a5013600f82671452000c04387310d9a001c51f804d03fe069c11c404d84ce001c4a18a3e803f021c001808d04ba09ec026826f194e03a413a801f0102279a026c08d04ba000c04387310d9a09bc04a8009042607fc0d38245054a0b54749804d1731025612e8731061e09bc366825701660912046c0870e1602340148a7112ca078c51a408d8006021c056808d03fe1cc436681a7012a29c41688a351566377c2c6882510421df419b82b9048e201a04ac09506f6288a04ac0950005058e535862114f5025639886cd064a10540d1882507b22f141e781612196271c04a801917a612d40b141a38c263c74149894118fa190c5cc87ab05662f4c0d18d6884731cc41948577049e09e20d3cbed07a607640a2809b0bbe069a046c0ad0012000c04387310d9a1c2c8b48a390522323c1ba80290eea0f4c1e284c5008e055c08c8c0d085500a6302863d087a20ec3e89141067e00a4046825f08fd07fe17189931d09069e5f683c503b200640b083030bee07fc2888242815b0104043c003010e002405682eb03620a7412882af05fa0a74128861302da03ac2b385ac815b021c00186e1015a2ab4538825d153625941688a35143a45a464d8821104a0ae41ec8677034e2acc0d98b2b0f6220c41ad85750a7222e47c040ad810e002400182cf015a28a4133894d147e0cec07581278c12159c61f816e815b021c00482cf000602b414f826d1b1a049c1a140ad810e002416780030dc2184c6478b7f0c4220941ec82e1015a28b4502847f144a0f2c31b863d145e0f1419640ad8c2620941ec82b90c422dfc3708d87034e0d0453c8aa7142a3f7441889fb01d208e405643419b0e184c41282b9067e18845bf83410b16164c1998fdd1abe0f2c53d43418dc214240ba87a4866703a41c583cb13d10b863098825191e0ae419f914116fe00245038d07143e0f2c6c387a50a1241042c58593100203a41a0894f0a510b3e001826f14ca29a451c8a0b079629ac09d80ea855f003464741e39cde05ba043c0030dc2021c5568a7104ba2a6c4b282d1146a391c5258c9b05c2209415c83d90cee069c5598b2b0066377a0d3c7470f4a1414284868d0b1618dc2b18567065902a6054826e810f000c0f183ad0fae021c37881a7152628a41338a752416326c6648e93054203ac6d78a951e5e2cac38283a121d200fa075c6cf0f1203aa150c609188205ba075c41501d5069e0f187d7010e0eb400181270666184c310833f14f205d453d4127882a1d1c367878909ba03ae035815b0f56471c8ed883b09d615dc0f7408783c61f5c07582a1152a36bc4a6826714520abc41e81a71936093479783ab113a071c1d68fdd1e2e021c57c812685430b3c001406b82b6476c3b6876b0af60fbc15084f107e201aa167c789059e1b3c20a80c90066165c21287710bd64182075c30f00061cfc1b1826d01d60a047258ff5081a079e1e28f17019200cc2cb84cd20c213b4259849108ed03ae3a386cf0f1213741e2815b03ce20ec2a687ab0bfe03ac3b643638c2620941ec8033882a3f74019432d82b60c0c27984f1065a0dba0f1c1e306c50dee3108a2486eb28e4109862114750d8e5148267000e28fa0f1c36303c624d4511827b145a287c5178613191e11fc22f877d0c8a3cec29a8ff483c709541ba800703c609b21bac291042624e45218a452282097c322817486c7000c1a7c7890d9e1cfc86243319b0e)) (q (ReplayFast.packedGroup 6 0x24d41d680b3007f288c4f585671fa230f457391590c9d00ae024802b0376022c01f9029127a0a84526403f928a049c530402b8002012400f868700061b840158195060a1064333804d00b209d41448249046209bc0748567187e3dac305847b1dde00fc7b0405980060c140e783ad0dc216648b8812714d203ac3a386cf0f1201ec02c8caa80f7293450589f1104a20841f282630f4901662af812100b2471a026c667039e170408890cf0d5e06f42af8185062900ae0008049003e1a1c00186e100560a24136824904de159c38d8fdd00a609d40748f6b08f601341188f6100963bbc3bf8197007f071c056803f1135013639f830f009a0a0463a8237244900ae0008049003e02cc01589fb1fbe29a2015c003005601ec3678fcb01a21e243b5805909ca471a068cfcb0032076418380f1179a079203dc3ad00f60ccc7e640b38b82075c1c1830722a622841ec8fbb1ca100ae3eb86090ace163401582988117255453482a114f101ee1d687d701d5000603d804900061b840008935011501461f083e30f49013e3048cc91cd23b0c13e88248003013c00f81cf032a0274024868700061b840288313000e0a24136826f0ace09248148b15048a1adc36286c10cce0a0438d8789015a09d42e081110d5e16ec00089b3041a12f2056c0e91ed62c8c1a28485056a0d6c1d38899114a071c7b0821681530e3c0bd405180a2084a027c04f04210216410882507c637141ed404f8092021402786d31469013e02781bb000e290c51d9029146d021602480030dc2021449a8a35011709ec5168a1f144237145118ae7187a3f441f083e307b61e92042c049003e1a1c0018085051209b41098249062609bc2b38b150d820a0438d804d0e7e30541188aff04ea03a47b5804b0aae121426b877e810b012402ac00700a324e40938a38809f02b412e4049803e000c02a80490116060c0018055009e17fc12882fd07be01740068826809f007c04285d100aa014402780b280a3007c02a80030d9a1cc405480508167073c1f5408580060154398801f010a17245e68bba810b01544e380030e621b3400f8e4f0032000c39886cd0aba2fb42e6872922ba0214393824f08e212d40ac82c3045a2c42045c055003e022c00180498166034420c83250091034639889c701a2075407e40b381661cc436681d701a204342df8761042904360b085d1069611c4090808481a31cc44e380d101fb2f343fa87f70abe455a068c5c907e216c42aa40c783c241840c740b38e621b342e583c517da0f4c05981610e1213dc2e487bf0f1215ea059c7310d9a04e40a2408b80f6015400f808b009e287c001805d145e289413d893514461cf422f8cc91d263bdc24a832b0a6a396a045c01f01160152054c3c50b82031a045c68700060174027808b05120914109828104de0b5412480b304ea02a40748313187e487477e8eef1d320342059c08b0006013c122805d042609bc12482d505021cc43668041046233fc71480b30bfe01460eb85b1071e429c36c8050816732346528485048d01461c781d70b6201443588bdb0c7e1fac406808509a102a602082308117013c001805d0d0e1b8400380a90de2326c5229133147609347978065075601c446d889d01161ed4916883d1076103416e8637022a281c07e89ed189e3d8405940fd822a1cc40eb838f23b209e4225830d24363ef43f88e86809f000c39886cd17da172c0238bdb07a6073c08c8d47009d031e6aa810d03e5017639882e30f122e6c16f405580ba05b4175818300aa007c001806b04ca004436080c70c7607d2063c06b001a09940d885cb078a05fc0b980e90d8203f43ab828709a613442ff85c9042a16345e688fb100a0662046c6c110421d5c2ff868080bb015400f800300ba28d45388aad0d0e01ac559808d0d8228740638a811bbe1ec45978a5f198619640d28890818f01ac559896514e21a1c0bf8a5f140603a40258eef0f6207ec7b08129032e067425784ad0942161c01f8b2a80bb015400f800300ba025651683ad00d628bc04683cb1409017602a83ad003e1a1c001806b011a01744aa826d154e2854534809514f215946648c9b1e5e12541ad82d30656226444781c7029e305452b8f611d6a27ec103815501fe380406384c281672c4c24786c70ebd02561368a6900d62a9c4aa868702fe295c4fd8c9b049a3cbc0d1405d8006007c02a806b011a02540598c15075a03ac3788ebd0796296453d8565094e45f47498e3f01fe055402e89fc82ab10540eb838f1bf6429c09b844b04a606345be40eb94160f2c535406b8d9e1e240ad846503b201ac8ed8fcb0aee1c242df829b0429025602a83ad003e1a1c00185cb078a0254075817f011a055414082750462092402589cf18921dfa0aacc9b22e20ccc0aa834507ca066c1e58a5913fa05dc0d1cf6106b62264916419b942e1b04245817482ab45c41e288050b1a17fc26889b30b7a03fc0aa83cb14b242244fe4155900a200c504815513d102360f0873f011a41842e48bcd0be505fe2e581d7219e1704357855f0aba085483081d91e8503ae1e285cb02b6471c2df85f6812b0eb43eb8a0b079603ac535405580aa01ee12e80ad1469015602a821080c31cfc18787930099015600f80550006018413d826d04de092412282d504260bc43718e950166330c7e386550426) (ReplayFast.packedGroup 6 0x290c51c8a3f052229046bb8c8f1b1a20945e4810922821262035c001063a40f441e8063846e1034254406180822a94548804d8c0a19fa001c003149501260af805480830cbc0004033882201ba010cef700e1004e6b088210c122992004c6551cc1001e1e283fc800704ec51f40018012001c00081150582000c3a686610305000e00380090092000a004c00706ce0024000800700820b040c1837902e60ddc001873100260bf4192806320fa17c43e48373075d004e00480070082060c4f382ea8013001c0008041076606bc000800700820ecc2b983770012287c031826920fa1f2412783af096a2f4c001400780261e5c00340138002001c8d98021035e108c01983b304a20a7400682fd0c0a004a019c00106ee10848d98021061e4704227828d03120b246e9830f04062fec1a985150cf9001e019806103ea0134001816d0496129c1758007139e0992003c1b1030609c41288007054201ac17e4061809a00041bb80a3146a28b403e8573061e000c03081e10e7e1d540438ff5081a113c22481d50d3a08f203ec11d014628d413d8033144a28b449a804d0d0e000403e82c100061cf4511816f1d863bdc04a8495143e37142578b9f014e28842538c8b22fa06741ad86f5017e096c1f0831b22e60ef2053c0a3145a00cc75f40a3809a00041d9807d061e0ddc00181e10612021e20a814680fb0c3c373818f03ae2f6c06e873f00050136019804d00cf10c40fa816d0496330c0d8404d806600041bb804d126a28d45148a2d108628940338a2b00fa15cc4f5830f0e7e014c5108283094e064c69f8237107e040c38a87d10c8101f65128a29108628d408e80371441019e13d893501890136019800106fa01344f989f7140627ec321803713dd01360008033010e019c1d9837d009a0c9420a87d700fe01f4152824504da022e12482d5186d01fe53a8a9314a62a546d7885080fb01f430c8a7880fb184c03e807f0de22094143833d191a16342c98a7b149e41bc4008569090a0cc43af8d8d1b05021e00083770766000c01982ef010e1e24367873f061e10540a68fcb021e072c7e9813f04d61c0a043c00300020d3c1d9406784ba2ab454d8a711bbe019c559407f9ada2092033c067165501f63788126809b021c01fc2a5048a09b401b8248807312dc52940378326030a019c033006e060c0008377001605cc1bc82bb061e1e4c001873f03c2014c0d88f6f1b3203a41d8801900f200fc2ae82151a9900de019800106ee002c2b9830f006e28d413d80030e7e01840f0905100a63dbc6cc85a500f21dd40ea807c806f00041bb8033001615cc187879306fa09d449680030e7e07843a780531ede36641d8801900f205bc2ae85c91a9900ce00080330306000c01b817306f20aec01c804d0fae03a401f404d80660a74001803700fe00e6000818302e60de415d804d014e138201bc0030066060c0008037053a09447ee8de905f900de1bb82eb1fba00e417e803713cd01fe1288605066900e60898fdd025e0bf2019c001000600e42b9873f061e01fc0198a3504f606445144033800200e4019407f80020ddc00180390ae60c3c03f873f078a014c0da8f6f0cea16d42db811922c101fe120821e809b10540f34039800600041bb81131fba013401c8a3504f628a473d873f061e064401b403980023f74089804d023a000c1bb83b3006e00e4133894d02de299201cc03904ba09b4137807b8c621eb426e4039800e04ec525403784b23d6c187873f022619d42de803717b6152c259853d02ae1fe45e68159007100de12c8f5b022619d42de89b3061e1cfc2cb8e230966134400c8acf07aa1462019c57306ee0df450189fb06120c9401b8415019209a42cb823718ea27f436d8fcb09de37341f8803280ab3cec68886e4809b08fc09783b3143d00ae3028a64800300040d78203009a46cc211802b04da0914140856d0d82067a026c003000210843e386cd0e6213f4851915d17a643e41279184805700043cb8001035e080c8d980210846001c5ec8a3f148a28ec00fc6390c4d00060158003003e0004024804d083e073c08a87310d9a09e412784fb1c923a1c587807f08d236b440787e506c21e4a026c7310d9a271c7278bd3039a006425a8549210a1aac35987f503162f32024c11503ae0e3c8538049013a107c0878793089605ec186818d00c608f2024c7310d9a271c00c872917a6157412784b50fea0ebc5e680f302f500de21480368057007c024800100061b84015893504f6288451186090ace1634412817902de162c64588210c9e0ae439783010d921e92015c0030056199c0e7873108ce01340ec89870232351c0ae404d800600ac398804d179a199c0e7841f0232261c6a3815103790136001802b0e620154137856704260c4c026827501d2163c0518b22809b1cc42338bdb009900ae39884670d9a00648358c1f05da270c26d8e4880030124015800103ea0bac1eb816c800300ac0c18251000201240d88fdd1fbe05ca01fcfcd04a100ae0008049003e000c0158a35007e2a042b6825d155a297c44880ff14e2182464690c301b6075c06380a880b31c3c025823b05b21c5a01fc02b0092000451a825d14e218242b38c3f1fba280a015c001009200ac516803f144a40a4510403f84f624d41d6801f1442016420c804d007d016613d801f1442)))) (q (q (ReplayFast.packedGroup 6 0x172491885b117b501c60008385001e052402d804f182a0bbc05a835901561e24059808f00e201cc1ff90450d3e13cc07b4071800201c442f40b38002050405d40ab81561bc405940bb8002217c5e6831d09d61dac6068fca816b000402d800f02920bbc60a804f015a45c408080ab016701fc310861302c6021453c40ad80020e1480280bb02822f3442f8701092204f2055ca6114ca3f8c63e40a98aee22da052c3e105a61e94051c27d0143195c41e4065816a060202dc05b001e019404ac00102920c741c2800b011e0aa47ad867a80cb000404a83391fa20f64032409580020e14009877502920254047879f014245c41ff804d0d3e316453240a1800245c4026900d14ca42d434f409580020e1418e8167177e1d6c3e188fd06a9022600081490b960e140b281a905523d44047879f045608546a6885f1b96139c238407180ee1b3c3ca84eb2089016e0078001078a0e140a4805b0f3a008c04786a08047000403a831d01760bd45df875b020a303433a84e30e0e008c0f58c1708e1016e0008385078a44dc11186a0809b0104026404f8082003c0278a3b1472332402d8c3d024a3f4202dca3b14723324010c001147228ec77b8375147e008415582151b4e18dc0d4834a809f24e451c804f0c123f4461e85670572016c284858a80df0004032cc590d3d013e027800e80ab33c4000404f8002013c5218149140e0f2c52287890095013e0208939147e0a4423f863d00020f145218149140e0f2c45b8a448043010400089390cde208c52186e102921e941e58a06801f008411a826d0d72003c122825d04260a2413782d5100e194c35c84ab063612548e78dc501f61bf40d040218002003c1c28021153a2a945208a7712a2299c310804f0aca2a4479c8dc500e20aac1f0845f042a208c54f81a90eea0154918807917b617346a64055842a13ac290846b092d00860008385001e01940108955155a29e45348cc90c4215945498b9502be3ce429a80711cd220fc41e87b50c6e2a9c0d48451069500860208065001e1ae459484df00422a046ef8a710ca6201c7468f3906360b4c2928b2f014a239408d8cbd0062255a010cb2900ca003c00086b909be35dc02a80211f66076c04a8043070a029c0d4830f060e0c34228806f1e721b940048a0d00021ae47d984df05a61a4c044406f83b63ecc35c84df00aa02543bb8775091635dc5308a0b00121d04257816907c6221c03c882509d605c42908fb908f21eac79681a1051d008653a8a6524160082035c40d17b620fc31b836c80cb003c52189391476292c35c84df1aee44cc0108a3880b701047e881df1f99012e000838500dd003e025826f0426003c12e8001070a002c13a826d046a1ae424582890d0e092416d82bf185608143ba805b04623a2405082090a0a0e542ac405b80020e14136830f00b6439414a8c668097003c0258aa51482299c0008a9d00d6284c6e28951070a1a1c00581a913f2028c4108c3d104617fc30d861d0b960f84358806514aa06fc47985570b120052051ca9d010e3f444a58567006618241f183e10b1614247c5406b80020c741908951070a0c3c3c980a70032208461e88230a4617fc30d83c504fa110c7fa8a9e8097003c0358a4314d2057c0518a15000225541c28687001627ec018808714ae2084025848904ee187416340318ace18247e6865301be00c2051c0a3061e029a051c04104aa2084411861b0c3a4494193406b80020e1400786870d722ca426f806b14e2292c05180870016159c3048a030ca6201c18d8030814f00040d483850f2602aa051c6b91d1a2084304809480d72ca400786871f6601ac05180010d720e1451c800b1ea2081458c8a3680d73ecc594800f0d0e01ac051c1db010e025635c84df1042208c7c483e310a6120c16985830235021e00083850eea010c037c45102d501ae00086b909160e1451c817503520c3c52287931f96333451b400f80de084c136825d046a099c1378dc51b1a344425688e1095e179435c82890b2a01ac3d5829500fa08c4048800f0eea36442c3898b02d237e41ad407d800209b411a826f063a0c840438255046a09b435c849d0e2a21bc12481dd057d01be020800100fa2ca40378aa5152229045339103191e11fc42787750c7a02447e587c30aa101be020807d165216540378aad14e22a6c5258a1d05ce225c35c8e8d1e760eac34988850ca6201c2c6858b06361404076406f80fa2ca4037815f012a2a4c5348c8f0c263cec19f8c9d209613743ba80430a6a4604048409582be3ecc35c806b00aa076c3d58daf14ca02443ba8d911f12160c0b484830e5902460008385063a0fbc3cf86dd0ed61db427881f917b612a203ec001063a0c84594807d155a29c454d8a4b154a0b9c79d904b0d72208426f820f121e02440438567194e05bc32985010b15021e00083c50e4219d404340918d72127438880e514be14ac3de407d800201bc594807d153a2a4453391031b8a323c79d8d111b1a209425783d907c20d6c28480910b2501f6000806f16520c74190838702be01f45498a69191e184c64e8f3b20961dd402184dd067e14d41e28675107a1eac1f7851317b60db427882a7206101f6000815f061e0c7419081db00aa0f14390867514ca01f4043c1b50b6901f600086b9070e127438a805314a608dc8aa406f8082) (q (ReplayFast.packedGroup 6 0xf60008f990a1900be0218f3b109e208c16886131e3a185c1f08d11128200ba019c92d13f6280c4fb8f3b03a100565258001147e290c00a8149140e04ec02a80ee802b000418e8a3f00060ddc09d83c500b2203c6d886db0f3e045c28983210a1a01ac3e184f1054e0ba43c68fb8801f075c137813701b60a8a001c00f06ce000c12e800f002a1cc401980010006003c3668cf102163d6c12282211cd100ce0078099002b000c11a825d0426003c137824900660bfc000823504920b6c2b38369054639c457382890e160c7400a801b00ca42e412282310172054a00ac2db049208d4144827500a6037c61382310a3a0052019c26f05b600cc0008385004a11442ff85bf050a164c8398c76806709bc12482db006600ee133823504ba0a2412282a5173206b47498122806700041c28249078a00a407f8113023209d402981b5184e08c41728d0301b6127428781c30afa16d2017c2d30a6a0282014c12f0cea00f2001c00f06ce0104000800f000600bc02e80a30052004c41088231ac2183c304860d07b229ac5268a71128228e4505803307c200ec04089f10cae0e6c0eb8fc3107900a6000800f0006028c398810b0d9a1c2c3ba870108f200a400fc685039e00041c2801f0d0500a60158d230051009601280628147003c001809980021cc40858388811706e4286401f80021cc4366870120e6308c24887f50f92007c4e3408380020e1418e802f182a1cc436680ad0d6a2fb4177402f81320002001c02f0846000c00782250086004a02fd08b007b00041c2831d06e22d942de841f1d4900be0018043001e1c2c02f8ca100b2208c1f183e1010600f401786090c1a00cc5268a6101c60b4a017c03d00060164007805f0bfe018c017406d80020e6c05e81d7060e0c342d8844b003206dc2e88137069603e447c406380020c741c281a9069617442e685c2807b000c01e805900863284007805f00da022c30280b100c5022e007800300b2017c2ff8025005d020e2038dbc804b00042e583c5063a0e140d486b1039e271c01282972462138c7e24025a1560092036c05f182a010c0368aff002501b62ff802f0b963dc2017c04310460f841f18ca105ce440c8c582b70d7630ac06a8f3f005e344405182d2807b003c39c80030086208c1ec803c80b3010c650884f104605f45228a410d763cfc02c4017946e28e40418a408007000c007801701161d1c385873500ae054c0168a4f00da29da02bca71080e015c540402d949a29c40168a608007000405a878d20e63644007801701161b541c2800303aa48c4639841f0fde216a05ac001001e02d400b87bf01160c741c280030352002c72e87fb235602fc1aa8ccb086e2d9205fc2bd045e1dbc0958cd1003102c602086090c1e18345268a711472299c0588a0a8007003c3858013000600ac41282b90052159c216816f00620182014ca7100522992015c609005502d63df900a8163057c01d408b801e022c05880b5016f00043c690731b221dd460a8423063a0e1405582ef170620840a085ff0d3615dc1ab806b030e112a05ac09b001d02c649f800e8117022c007409b80020e1418e804509ea1ad2045c3c50e3e0002042c6530636149203dc0010aee0874067404580020e1418e84f517b614340e491fd052e249c12780190aee01140dc85d280d300043668e1280b7073c2e883ea809f0004522903b148100f60668000803f0114286400f801e1e5c00f800f00022f041018bfb01fe224c01e401d803a000200fc00f0f2e013c00791b3154e25542118a93003e016c53c404f801e1e5c027406382de27c2027c063009e003c000814923660c741c284210126080c0a182370a9e21143d5887e80c7003c3cb804f001e00041cd81490846024c1018bfb0c6e224c129908301b61cd47e691d680b7080c007404f809e003a02cc0411482137c337404f800246cc0218423063a0e143cb88210c0a2a4481d8a94801f013c1368059001e016c12e80950375016e137825d00f6099a02cc001001e013c109805904da06a405580890492217c12282d500e101661368059048a0a94045405980020c7412e826d00aa0a54140883d00c631d202ac3c50d9e0152027c001010a013c53885670c122ab40078149143a292c4b286e100b61a1c04a8a8114be329464684a708f638fc3248d7922fa193405b805900d10216000804f001e052450e8a4b155a1b8402d8089035202ac5408ddf14be217c038c5bf203e0d2a02dc00114e20e1418e896505ce209441083d907c60f8434f835515ee036c10285930b1a142422c880105a61e94145868e80a302742e681eb08e1013e02d804f001e01c400080b5063a0e140d4805100eb000403a807303aa0ffc2c840518002010405a81a9070a0c745e6885f00a2146c1a58637107620fc3d5840d0fea1bfc5f7835501b602c47e6811d10ae29a401b8a4c80a3000442f8bcd017600cc05a81a902921b8428380510baa026c2ff8821010a04cc53c409b8e6a0d2c290863709a620ec2ec86091fc5014627c8747013617fc4128051104102ee3788940813700040d4838506961484274854517b6173c04d8045240502d635186a710721cd48bd91d716fe0132038c00100b6003c03881a901562f3442f85bf069618dc2e685d110762f6c00c87ab060e1a4417982fa815700041c2807503aa) (ReplayFast.packedGroup 6 0x425a8523063a000c1bb84ed08ee326424d809b09f2013c13e85ae8067000418e873921720c3c04b86d706c900a6002800306ee1e4402e87c9097232247ad803304ba25945258a1d00a229c41bf811302de00a2019c00500060ddc3c88033006e002202ec001063a180a01bc0050f22000c1bb803300b206d40108037081a42ac3a4883e806f000418e829703922d9402e824f022d00ce000831d1bfa303470a8113081a093c41f8f5b0c6e425a004c23106fe09d2002c00306ee0014004827506fe08c401b8032807f3f2c37d403780020524136825d049209bc1878793035208d401b828118ea08dc8728205057d00de7e590230ff500ce0008005049209b4001800904ea0dfc1188149046a097410982671b1a344413782ff00fa00ea004c00504da000c1bb824904ba0024032803920520912004c001000a09b408e825d04ce00fc70a8167177e08dc2068c7516ce20f414087ab0029001e000826704da047412e8149007e08d40b3840d16ce1c82002c0330012001c001800500a21cd401b837f141a192c8734005800200140d4831d00660024003800306ee04740eb806310d601d45e6885f006e2ab45408a5f14e201ac28d870700de0d440bd80ff22f901ae81286b080c7015c01bc0e714d22984526864b006d009e0008307061a009c10a806d1fc20d2a019c0010012001c002800306ee06a4055803900a2014c0198bcd10be1fec2df87ab1ab60d2a019c001035204c4053803280c3284c1bf89f880a7000401c80ab063a0c1c1868027042a01e41f5805b088a0064271902f08e100e600081a903ae429c01386b10b7e0854839830d0179009e2e686d88013000401c8149000a0c3c0538009004d00e600280070002052418780a70352208441185ff07b20d2c01c85308067208c1ec8032807317345ed40078002001c0028003035201940288039012a04c4004877501c2029c3fa83070f8600f2028ca1d06fe280a01cc0010112021c09885cb015606a400183771042208c2ff83d90d6200cc183830d087e00f403c81c909c6014412940338ffa3d7c2244007800205241878005014e001c013caad154a101c7c44007800200141878149014e001c004cb29104230f43078a3914ce0744534400780020c74190803d02920c3c05383c51042208c2ff83d9088614c468b840d107a46548198c2b19ed00160038003000a00240138a5f155a0d7c54d4027804200e45494021887a01341bf893080130004002800702920024556896515362a0455286b901ae0302004c001000e00140a4825500122a4c5488a3f129a29d435c856d0c96201c41f8ec30ca60c6c208840f02590026594804c800b0004003800306ee00140048aad143a0dfc501802110d6377c1738a71182a0bbc05980271b01008654d8a4b155a287479d8aa50d72225c6ef8a7122220214403400980020014003800306ee0024370802100b2023c1ba804902c606cc019837f06922852024c0a9000100860008007000a00241778c150dc2000c1bb811d10d60504059885f09f2008403f803381763cec68880330c8619148e880528067070441d86131fc50026002800700062ca4004805906ea00cc1bf8a150092284a004c007165200249058a6515262a4451f8a75092a3ce40af86e4801300140038b2900060ddc1ba8091001213ac000878d00ee0c746068fcb0dbe3ee404f80608013002427984f100c300045ed859b0a1a3c0c1d7400980020c746068fcb001220241cb4009800241cc031863300d613441ae81c9112607c2002c001000e05240028a9315222a6c51f894d14ea057c00486e51e722992002c0010292001c0018005155a2a945258a810d723cec26f80611406377c1738a712222194c2518c8c80c301044b28255023a0e0452f88c118e20d6a002c0010292001c001837700c20dd4048800500ee1e342758001063a0c8405087c31f71001603d80a30009028613984170141028e27984f10143000418e832104e614dc2864091808600bc6478d8d14d1001605d800500c701042ff8243030a07bc23f4005800201ac002892716c901860208255000604741c088bf1182231c44f8b2906ea344479d81c5176204d424c835b1b8a057c54e40539042029441240339a223cec4fd892d13f236342094023860613440c28dcc802b0f1404f857d09e20c0c1b682a7030a36447dc4007800200540018377000e008c019802b00a6023c0f6405380020c7400183770eb600d666f8354806700045948033023a059c0b7840d14e22d9c53240339652018402c8033009a0dfc50e40238002001c00a800306ee008c02c805300aa023c3cf81b500ba2f6c01e81c9060e08dc01a83d9104a0b9c78e8613227101761e2857d1581014e000831d00a60f14291857d005e1f0c278809106da0c0c0c28d9080b328441bf89f680a714345ed859d0079008e00083c5000e005417a8e1502262efc3ad81050cea08dc0fe81f90a4616f424e89b30a961dcc02991370f3a008a003c001002a0524594800700c2074c02c804d0599016654981d11535001e00081490006005418e8321007a0c3c1bb83c50cea001c0da85b50b6e12cc289811706d60874872400780020c741908675078a00f42918e150226096411b85bd093a12cc2a580f501b205641cc807710ce001c029cd17005e2b42003c3e9000d))) (q (q (ReplayFast.packedGroup 5 0x124427384771fba0c642f584c0800b0004001839b07da0014114800904ba08c411a826f182a0b6c00981d7017a454c225841907060914014802680270004124826f00060fb413382ff00260a041568c5d040a0d7406d86cb0b2615a42b586150bad004e000800307da0802004c00100060014114839b07da047460a800903ae02f48a9844b081a10641c180bb004e015c0b78e6914c1002600183ad002600245bb801782de013c53840138082010c42785af1942440c8c5817d1e3a1aec26f8c710cdd0026000800307da056c0038acd170a2e0c2068577107e18dc196400780020f141f6831f03d10016000800307da0e6c10c87d7023a3f744a18311000e039c5e2815b0086323c03f4003800a1e5c0018013002e0ddc00280090002024c0a1808f06ce094a004c0050f2e000c00b8013000a002402c820b0845004e0008017000a108c0098021178208cc00e80ff003100860008017000a08cc009801d084600ac049831d00060ddc0418bfb112607c401a40138002005c002842300262f0411980ff022600661338d530489004e0008017000a08cc0028017000646cc07080050026108a00bc001000a14cc0028001063a1234606846d0031003e000831d10be01cc70f400580020c74002800306ee00840d4800b001e1b34398806900ea01e45e683d50fea0d2c3e4808b138d003e002800306ee00840058033001e097402880570071003e002800306ee00840058033001e002403080bb004a008c00b837f02be00c45054025806600940318390801f001400183770042002c08e80390046000413782db00060ddc005824500721cd418e86b50f92027c0198c150352003c2c78ca501b617fc1a5830b19124592014cba1001d008e002870b002e02ec0e9816f14c22934533802d023e057c040400b80020c74005879100ba02743e484b90cc6011c6448f5b00bd00860028003005200cc010825d00a2020c5c1402180020014014803300060ddc010808300b20264660826100021cc48028b6501a611a42378fe506462f4c0d587e5089d00860148021042609bc01d824880430014014803300060ddc011869b00b20dd40108037174e00bc031c0b7013500de000831d081a422c5b24023800200140148033063a000c1bb811d00361ad41778c150f92050405d804f006e20fc88280230aee40ec6448cd1093a37345744023800218dc0198c1505de050418e86b50f92303400d806319a207ac43980230721018e0008141063a303435a801b22ca000431b80f5228e12d42769095048621ca01bc001063a000c1bb86b5003610340e48b65049e0ebc2bb8036809f05bc0268a64806f) (ReplayFast.packedGroup 4 0x1240078024800f001400183c505d605b4013800704ca0034008802b053a172c046402780060054013800d0056022414e402b8006001464781b0804f015400ac015000600140a581b10ace1824001862903610066026829c802b000c00a85ef0003008c01c8033015600046c8804b00b6014c01f401580060014175829d002a06c43098003004e056c003801917ba07d2013c84f00090056002800900060a7417581b10c2600bc0018005006a0a740d88613109e008c00b8015005a00f45ed802b1e06009a01ac0030362052c0b6824b0b52003401a81f50862330a01ac017064200f400ac7c3002900be21880348013000c138400584a2000e0018009000a032c017403b8daa002405740378046002a000c4510001006e00d8000806b010423f403383520002018c85f000100be34f8000805b2efc000402b8a1a0002014c10b0001009e8458000804b023c0004023870a0002010c3ff0001007607c800080332b340004017863a0002009c35d000100261f68000800b0004001822900020024001826f07360c7c1f6835701b600143a88316801300041cd8003063e0fb41ab80db023a00143a880171f9a2502002c001000a000c1f6831f0736346c1ab881701ea12443ce83230002205c2bb839b063e0fb41ab839f1a3601dc1aa81f701ea)) (q (ReplayFast.packedGroup 3 0x1a43ba800d05c61efc083803b10cd00260028003074606c40048609079a000c000824b029606c400480371ce20a72004c0030002008c00480ab001600cc0298793007e17ba004c003000a052c0d88001053a00248258265008a1dd46474009800a000c14e8023002e052c0d88001003642e4825826501363644165801d0042004a003c037000300043cb800300ce080c000c00302da000400380030afd001e00a80950012001400182eb003200060018001001a00ac14e8003000e07d40d88565002a05b40558033006201c412540018006003c3d5800705d6000400181f518fa0a72007c0150f121b3c3b584eb0046) (ReplayFast.packedGroup 1 0x14001800100121cc400b8023006600a403a8bcd003d00160038003800600140d8829d191e000c00080090e62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h100 h106 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2926 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1520 96),Z2330⟩,⟨⟨(R u7 Z292 7),Z3413,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1699,Z2432⟩,⟨⟨Z475,Z3773,Z475,Z475⟩,(R u96 Z1191 96),(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),(R Z3955 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1396 u27 27) u32 32),(R Z2112 u106 106),Z2770⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,(R Z4051 u100 100),Z876,Z876⟩,(R u96 (R u91 Z1567 91) 96),Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4150,Z1045,Z1045⟩,Z1749,Z2470⟩,⟨⟨Z532,Z3897,Z532,Z532⟩,(R u121 Z1251 121),Z1952,Z2632⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),Z4083,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1624 96),Z2387⟩,⟨⟨(R u1 Z382 1),Z3582,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),(R Z1797 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z579,(R Z3917 u106 106),Z579,Z579⟩,Z1286,(R u71 Z1994 71),Z2688⟩,⟨⟨Z746,(R Z3993 u106 106),Z746,Z746⟩,(R (R Z1453 u61 61) u157 157),Z2256,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z974 u52 52) u148 148),(R Z4113 u106 106),(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z428,Z3645,Z428,Z428⟩,(R u7 Z1127 7),Z1879,Z2541⟩,⟨⟨Z622,Z3935,Z622,Z622⟩,(R u91 Z1350 91),(R Z2059 u100 100),Z2732⟩,⟨⟨(R u1 Z800 1),Z4011,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,(R (R Z2302 u61 61) u173 173),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2942 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,(R Z4036 u100 100),Z849,Z849⟩,Z1526,Z2335⟩,⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4135,Z1019,Z1019⟩,Z1707,Z2437⟩,⟨⟨(R Z500 u27 27),Z3816,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u96 Z1200 96),(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3959,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1404 91),Z2135,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3204,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z4055,Z886,Z886⟩,(R u91 Z1572 91),Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2479⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3901,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1967 7),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1420 96),Z2201,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),Z4088,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R u96 Z1635 96) u128 128),Z2393⟩,⟨⟨(R u65 Z396 65),Z3598,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3921,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2002 71),Z2701⟩,⟨⟨Z769,Z3997,Z769,Z769⟩,Z1466,(R (R Z2271 u100 100) u106 106),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,(R Z4117 u106 106),Z978,Z978⟩,(R u65 Z1675 65),Z2416⟩,⟨⟨Z437,Z3665,Z437,Z437⟩,(R u71 Z1142 71),Z1884,Z2560⟩,⟨⟨Z633,Z3939,Z633,Z633⟩,(R u91 Z1362 91),(R u57 Z2072 57),Z2745⟩,⟨⟨(R u1 Z808 1),Z4015,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u32 32),Z2309,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4040,Z860,Z860⟩,Z1550,Z2340⟩,⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z4140,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,Z1216,(R u70 Z1940 70),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3963,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2142 u58 58) u170 170),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3208 u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z4060,Z895,Z895⟩,(R u91 Z1578 91),Z2379⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4160,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1772,(R Z2485 u128 128)⟩,⟨⟨Z557,Z3905,Z557,Z557⟩,Z1271,(R u7 Z1974 7),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,Z2211,Z2819⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨(R u91 Z942 91),(R Z4104 u100 100),(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R u96 Z1639 96) u128 128),Z2398⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2522 121)⟩,⟨⟨Z607,Z3925,Z607,Z607⟩,Z1312,Z2011,Z2707⟩,⟨⟨(R u96 Z777 96),Z4001,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1477 u125 125),Z2278,Z2843⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3380,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,(R Z4122 u106 106),Z986,Z986⟩,(R u65 Z1682 65),Z2421⟩,⟨⟨Z446,Z3690,Z446,Z446⟩,(R u71 Z1150 71),Z1892,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3943,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2080 57),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4021 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),Z2320,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z4045,Z870,Z870⟩,(R u96 Z1563 96),Z2345⟩,⟨⟨(R u71 Z310 71),Z3470,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4145,Z1037,Z1037⟩,(R Z1744 u106 106),Z2463⟩,⟨⟨(R u91 Z519 91),Z3866,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1234 57),(R u70 Z1947 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1412 96),Z2188,Z2788⟩⟩,⟨⟨⟨Z88,Z3231,Z88,Z88⟩,⟨Z902,(R Z4079 u106 106),Z902,Z902⟩,(R u96 Z1616 96),Z2383⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4167,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3911,Z575,Z575⟩,Z1277,(R Z1979 u167 167),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R Z2220 u123 123),Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3322,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,(R Z4108 u100 100),Z954,Z954⟩,(R u1 Z1649 1),Z2406⟩,⟨⟨Z417,Z3635,Z417,Z417⟩,(R u7 Z1120 7),Z1869,(R u121 Z2529 121)⟩,⟨⟨Z613,Z3929,Z613,Z613⟩,(R Z1319 u122 122),(R Z2035 u56 56),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z787,Z4005,Z787,Z787⟩,Z1481,(R (R Z2297 u61 61) u173 173),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3386,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4126,Z995,Z995⟩,Z1693,Z2427⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,(R u71 Z1156 71),Z1905,Z2571⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u121 Z2104 121),Z2759⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2326 u125 125),(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2927 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z4031,Z840,Z840⟩,(R u96 Z1522 96),Z2331⟩,⟨⟨(R u7 Z293 7),Z3415,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4132,Z1002,Z1002⟩,Z1701,Z2433⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,(R u120 Z1193 120),(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),(R Z3956 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1400 u27 27) u32 32),Z2122,Z2771⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z4052 u106 106),Z880,Z880⟩,(R u96 Z1569 96),Z2358⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨Z1048,Z4151,Z1048,Z1048⟩,Z1751,Z2472⟩,⟨⟨Z538,Z3898,Z538,Z538⟩,(R u121 Z1252 121),Z1958,Z2636⟩,⟨⟨(R u7 Z703 7),Z3974,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R (R Z2196 u59 59) u171 171),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4084,Z928,Z928⟩,(R u96 Z1625 96),Z2388⟩,⟨⟨(R u1 Z383 1),Z3583,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),Z1800,(R u57 Z2502 57)⟩,⟨⟨Z580,(R Z3918 u106 106),Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1997 71),(R u120 Z2691 120)⟩,⟨⟨Z752,(R Z3994 u106 106),Z752,Z752⟩,(R (R Z1454 u61 61) u157 157),Z2259,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4114 u106 106),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R Z1661 u161 161),Z2413⟩,⟨⟨Z431,Z3651,Z431,Z431⟩,(R u7 Z1129 7),Z1880,Z2547⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,(R u91 Z1353 91),Z2064,Z2733⟩,⟨⟨(R u1 Z802 1),Z4012,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2303,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2943 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,(R Z4037 u106 106),Z854,Z854⟩,Z1532,Z2336⟩,⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z4137,Z1022,Z1022⟩,Z1710,Z2444⟩,⟨⟨(R u91 Z503 91),Z3817,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u120 Z1202 120),(R u6 Z1925 6),Z2594⟩,⟨⟨(R u70 Z674 70),Z3960,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1405 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z4056,Z889,Z889⟩,(R u91 Z1573 91),Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4156,Z1057,Z1057⟩,Z1763,(R Z2482 u128 128)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3902,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1968 7),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2203,Z2806⟩⟩,⟨⟨⟨Z161,(R (R Z3261 u125 125) u128 128),Z161,Z161⟩,⟨(R u91 Z935 91),Z4089,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R u96 Z1636 96) u128 128),Z2394⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R (R Z1821 u44 44) u164 164),Z2511⟩,⟨⟨(R Z601 u5 5),Z3922,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2003 71),Z2703⟩,⟨⟨(R u96 Z771 96),Z3998,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,(R (R Z2273 u100 100) u106 106),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,(R Z4118 u106 106),Z980,Z980⟩,(R u65 Z1676 65),Z2418⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,(R u71 Z1144 71),Z1886,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3940,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1365 91),(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z809 1),Z4016,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1505 u32 32),Z2311,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z4041,Z863,Z863⟩,(R (R Z1555 u27 27) u32 32),Z2341⟩,⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4141,Z1032,Z1032⟩,(R (R Z1741 u100 100) u106 106),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u91 Z510 91),Z3824,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z682,Z3964,Z682,Z682⟩,(R u91 Z1409 91),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z4061,Z896,Z896⟩,(R u91 Z1579 91),(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,(R Z2486 u128 128)⟩,⟨⟨Z560,Z3906,Z560,Z560⟩,Z1272,(R u7 Z1976 7),Z2675⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,Z2214,Z2820⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3319,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z947,(R Z4105 u100 100),Z947,Z947⟩,Z1640,Z2399⟩,⟨⟨(R u65 Z409 65),Z3611,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1113 7),Z1852,(R u121 Z2523 121)⟩,⟨⟨Z609,Z3926,Z609,Z609⟩,Z1316,Z2016,Z2712⟩,⟨⟨Z778,Z4002,Z778,Z778⟩,(R Z1478 u125 125),Z2280,Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z4123,Z988,Z988⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨Z448,Z3696,Z448,Z448⟩,(R u71 Z1152 71),Z1895,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R Z2323 u125 125),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z4046,Z872,Z872⟩,(R u96 Z1564 96),Z2346⟩,⟨⟨(R u71 Z311 71),Z3471,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4146,Z1039,Z1039⟩,(R (R Z1745 u100 100) u106 106),Z2465⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2621⟩,⟨⟨(R u7 Z695 7),Z3968,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1413 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4080,Z905,Z905⟩,(R u96 Z1618 96),Z2384⟩,⟨⟨(R u1 Z376 1),Z3547,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),(R Z1794 u100 100),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3912,Z576,Z576⟩,Z1280,(R u71 Z1988 71),Z2682⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R Z2221 u123 123),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,(R Z4110 u100 100),Z959,Z959⟩,(R u1 Z1650 1),Z2409⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,(R u7 Z1122 7),(R Z1874 u5 5),(R u121 Z2531 121)⟩,⟨⟨Z616,Z3930,Z616,Z616⟩,(R Z1320 u122 122),(R u120 Z2040 120),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z792,Z4006,Z792,Z792⟩,Z1486,(R (R Z2299 u61 61) u173 173),Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4127,Z998,Z998⟩,Z1695,Z2429⟩,⟨⟨(R Z469 u106 106),Z3754,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1158,(R u6 Z1912 6),Z2579⟩,⟨⟨(R u6 Z651 6),Z3948,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u121 Z2106 121),Z2760⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R Z2327 u125 125),(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2928 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z4032,Z845,Z845⟩,(R u96 Z1523 96),Z2332⟩,⟨⟨(R u7 Z294 7),Z3417,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,Z1704,Z2434⟩,⟨⟨Z481,Z3811,Z481,Z481⟩,(R u120 Z1196 120),(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z668 70),(R Z3957 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 (R u91 Z1402 91) 96),Z2124,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z4053,Z882,Z882⟩,(R u96 Z1570 96),Z2359⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2474⟩,⟨⟨(R Z548 u140 140),Z3899,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1962 7),Z2639⟩,⟨⟨(R u7 Z704 7),Z3975,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1418 96),Z2198,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z4085,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1627 96),Z2390⟩,⟨⟨(R u1 Z386 1),Z3585,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1097 70),Z1806,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3919,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1999 71),(R Z2697 u100 100)⟩,⟨⟨(R Z760 u32 32),Z3995,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1460,Z2268,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4115 u106 106),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u65 Z1670 65),Z2414⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,(R u7 Z1130 7),Z1881,Z2548⟩,⟨⟨(R Z627 u69 69),Z3937,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1356 91),(R u57 Z2067 57),Z2736⟩,⟨⟨(R u1 Z804 1),Z4013,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2304,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2944 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4038,Z856,Z856⟩,Z1534,Z2337⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z4138,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z504,Z3818,Z504,Z504⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1935 70),Z2606⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1406 91) 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z4057,Z892,Z892⟩,Z1575,Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2483⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3903,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2205,Z2817⟩⟩,⟨⟨⟨Z162,(R (R Z3263 u123 123) u125 125),Z162,Z162⟩,⟨Z937,(R (R Z4102 u100 100) u106 106),Z937,Z937⟩,(R (R u96 Z1637 96) u128 128),Z2395⟩,⟨⟨(R u65 Z402 65),Z3606,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1103 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨(R Z602 u5 5),Z3923,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R u71 Z2004 71),Z2704⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,Z1471,(R (R Z2275 u100 100) u106 106),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3376,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,(R Z4120 u106 106),Z981,Z981⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨Z442,Z3670,Z442,Z442⟩,(R u71 Z1146 71),Z1889,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2076 57),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z811 1),Z4018,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),Z2315,(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4042,Z866,Z866⟩,(R u96 (R u91 Z1561 91) 96),Z2342⟩,⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4142,Z1034,Z1034⟩,(R Z1742 u100 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u91 Z512 91),Z3825,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z686,Z3965,Z686,Z686⟩,(R u91 Z1410 91),Z2170,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3210 u122 122) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z4062,Z897,Z897⟩,(R u96 Z1614 96),(R Z2381 u106 106)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4165,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R Z2487 u128 128)⟩,⟨⟨Z562,Z3907,Z562,Z562⟩,Z1274,(R u7 Z1977 7),Z2677⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R Z2217 u123 123),Z2821⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3320,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,(R Z4106 u100 100),Z951,Z951⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1116 7),Z1860,(R u121 Z2525 121)⟩,⟨⟨Z610,Z3927,Z610,Z610⟩,(R Z1317 u122 122),Z2022,Z2719⟩,⟨⟨(R u96 Z781 96),Z4003,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1479 u125 125),Z2283,Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4124,Z990,Z990⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨Z450,Z3742,Z450,Z450⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2568⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2083 57),Z2753⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2324,(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4047,Z873,Z873⟩,(R u96 (R u91 Z1565 91) 96),Z2348⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4147,Z1041,Z1041⟩,Z1746,Z2466⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1950 70),Z2623⟩,⟨⟨(R u7 Z697 7),Z3969,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1414 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z919 u27 27),Z4081,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1619 96),Z2385⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),(R Z1795 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z577,(R Z3915 u100 100),Z577,Z577⟩,Z1281,(R u71 Z1991 71),(R u120 Z2684 120)⟩,⟨⟨Z735,(R Z3991 u100 100),Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R Z2222 u123 123),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3325,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z972 u148 148),(R Z4111 u100 100),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1653 1),Z2410⟩,⟨⟨Z424,Z3642,Z424,Z424⟩,(R u7 Z1124 7),(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z618,Z3933,Z618,Z618⟩,(R Z1321 u122 122),(R u120 Z2045 120),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z4009,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R (R Z2300 u61 61) u173 173),Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4129,Z999,Z999⟩,Z1696,Z2430⟩,⟨⟨(R Z472 u106 106),Z3756,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1163,(R u6 Z1914 6),Z2580⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u121 Z2107 121),Z2761⟩,⟨⟨(R u65 Z834 65),Z4027,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1518 96),(R Z2328 u125 125),(R (R u120 Z2910 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4034,Z847,Z847⟩,Z1525,Z2334⟩,⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4134,Z1004,Z1004⟩,Z1705,Z2435⟩,⟨⟨(R Z495 u27 27),Z3813,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z670 70),(R Z3958 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1403 91),Z2126,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3183 u58 58) u61 61) u190 190),Z35,Z35⟩,⟨Z884,Z4054,Z884,Z884⟩,(R u91 Z1571 91),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2476⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3900,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1965 7),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3976,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1419 96),Z2200,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4087,Z931,Z931⟩,(R u96 Z1634 96),Z2392⟩,⟨⟨(R Z391 u137 137),Z3586,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1099 70),Z1812,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3920,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2000 71),Z2700⟩,⟨⟨(R Z763 u32 32),Z3996,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1462,(R (R Z2270 u100 100) u106 106),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4116 u106 106),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,(R u71 Z1139 71),Z1883,Z2551⟩,⟨⟨(R Z628 u69 69),Z3938,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1360 91),(R u57 Z2070 57),Z2738⟩,⟨⟨(R u1 Z806 1),Z4014,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2306,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4039,Z858,Z858⟩,Z1549,Z2339⟩,⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z4139,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u91 Z506 91),Z3820,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1938 70),Z2610⟩,⟨⟨(R u70 Z677 70),Z3962,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1407 91) 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z4058,Z894,Z894⟩,Z1576,(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4159,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,(R Z2484 u128 128)⟩,⟨⟨Z554,Z3904,Z554,Z554⟩,Z1269,(R u7 Z1973 7),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,Z2209,Z2818⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R u91 Z939 91),(R Z4103 u100 100),(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R u96 Z1638 96) u128 128),Z2396⟩,⟨⟨(R u65 Z403 65),Z3609,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1105,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2519 121)⟩,⟨⟨(R Z604 u5 5),Z3924,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,Z2005,Z2706⟩,⟨⟨(R u96 Z775 96),Z4000,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1476 u125 125),Z2276,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3378,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,(R Z4121 u106 106),Z984,Z984⟩,(R u65 Z1681 65),Z2420⟩,⟨⟨Z443,Z3689,Z443,Z443⟩,(R u71 Z1148 71),Z1890,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨⟨(R Z814 u145 145),(R Z4020 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1509 96),Z2317,(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4043,Z868,Z868⟩,(R u96 Z1562 96),Z2343⟩,⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4144,Z1035,Z1035⟩,(R (R Z1743 u100 100) u106 106),Z2462⟩,⟨⟨(R u91 Z516 91),Z3854,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u57 Z1226 57),(R u70 Z1946 70),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1411 91),Z2181,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,(R Z4078 u100 100),Z898,Z898⟩,(R u96 Z1615 96),Z2382⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4166,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2488⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,Z1275,(R u7 Z1978 7),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R Z2219 u123 123),Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,(R Z4107 u100 100),Z953,Z953⟩,(R u1 Z1647 1),Z2404⟩,⟨⟨(R u65 Z412 65),Z3632,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1118 7),Z1866,(R u121 Z2528 121)⟩,⟨⟨Z612,Z3928,Z612,Z612⟩,(R Z1318 u122 122),(R Z2034 u56 56),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u96 Z784 96),Z4004,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1480 u125 125),Z2289,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4125,Z992,Z992⟩,Z1687,Z2425⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2570⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u121 Z2102 121),Z2758⟩,⟨⟨(R u65 Z828 65),Z4024,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R Z2325 u125 125),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4049,Z875,Z875⟩,(R u96 (R u91 Z1566 91) 96),Z2351⟩,⟨⟨(R u71 Z313 71),Z3473,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,Z1748,Z2468⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,(R u121 Z1249 121),(R u70 Z1951 70),Z2630⟩,⟨⟨(R u7 Z700 7),Z3970,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z924 u27 27),Z4082,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1621 96),Z2386⟩,⟨⟨(R u1 Z379 1),Z3581,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R Z1796 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z578,(R Z3916 u100 100),Z578,Z578⟩,Z1283,(R u71 Z1993 71),(R u120 Z2686 120)⟩,⟨⟨Z739,(R Z3992 u100 100),Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),Z2255,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4112 u100 100),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2411⟩,⟨⟨Z425,Z3644,Z425,Z425⟩,(R u7 Z1126 7),(R Z1876 u5 5),Z2537⟩,⟨⟨Z619,Z3934,Z619,Z619⟩,(R u91 Z1349 91),(R u120 Z2051 120),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z4010,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R (R Z2301 u61 61) u173 173),Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,Z1698,Z2431⟩,⟨⟨Z474,Z3757,Z474,Z474⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1915 6),Z2583⟩,⟨⟨(R u70 Z661 70),Z3952,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u121 Z2109 121),Z2762⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1519 96),Z2329,(R (R u120 Z2911 120) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
